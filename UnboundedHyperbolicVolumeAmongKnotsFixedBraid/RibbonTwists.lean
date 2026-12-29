/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.HeckeHomfly

/-!
# Ribbon fusion categories: Vafa's theorem and the kernel (Lemma 3.3)

The twist scalars of the simple objects of a ribbon fusion category over `ℂ` are roots of unity (Vafa). So for
`n ≥ 3` the kernel of the action of `Bₙ` on the `n`-th tensor power of a simple object is not contained in
the centre. `rtBraid` agrees on two words of equal exponent sum whose braids differ by a kernel element.
-/

@[expose] public section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid

open CategoryTheory MeasureTheory
open scoped CategoryTheory.MonoidalCategory CategoryTheory.Limits Classical LaurentPolynomial BigOperators

/-! ## 1. Finite direct sum decompositions and determinants -/

section Decomposition

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C]

/-- A decomposition of `Y` as a finite direct sum of the objects `S p`, given by its inclusions and
projections. -/
private structure Decomp {J : Type} [Fintype J] (S : J → C) (Y : C) where
  inc : ∀ p, S p ⟶ Y
  prj : ∀ p, Y ⟶ S p
  inc_prj : ∀ p, inc p ≫ prj p = 𝟙 (S p)
  inc_prj_ne : ∀ p q, p ≠ q → inc p ≫ prj q = 0
  total : ∑ p, prj p ≫ inc p = 𝟙 Y

namespace Decomp

variable {J : Type} [Fintype J] {S : J → C} {Y : C}

/-- The decomposition carried along an isomorphism `Y' ≅ Y`. -/
private def ofIso (d : Decomp S Y) {Y' : C} (e : Y' ≅ Y) : Decomp S Y' where
  inc p := d.inc p ≫ e.inv
  prj p := e.hom ≫ d.prj p
  inc_prj p := by simp [d.inc_prj]
  inc_prj_ne _ _ h := by simp [d.inc_prj_ne _ _ h]
  total := by
    have h : ∑ p, (e.hom ≫ d.prj p) ≫ d.inc p ≫ e.inv = e.hom ≫ (∑ p, d.prj p ≫ d.inc p) ≫ e.inv := by
      simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    rw [h, d.total, Category.id_comp, Iso.hom_inv_id]

/-- The decomposition of a biproduct. -/
private noncomputable def ofBiproduct [Limits.HasFiniteBiproducts C] (S : J → C) :
    Decomp S (⨁ S) where
  inc p := Limits.biproduct.ι S p
  prj p := Limits.biproduct.π S p
  inc_prj p := Limits.biproduct.ι_π_self S p
  inc_prj_ne _ _ h := Limits.biproduct.ι_π_ne S h
  total := Limits.biproduct.total

/-- The decomposition of `Y ⊗ W` obtained from one of `Y`. -/
private def tensorRight [MonoidalCategory C] [MonoidalPreadditive C] (d : Decomp S Y) (W : C) :
    Decomp (fun p => S p ⊗ W) (Y ⊗ W) where
  inc p := d.inc p ▷ W
  prj p := d.prj p ▷ W
  inc_prj p := by rw [← MonoidalCategory.comp_whiskerRight, d.inc_prj, MonoidalCategory.id_whiskerRight]
  inc_prj_ne p q h := by
    rw [← MonoidalCategory.comp_whiskerRight, d.inc_prj_ne p q h, MonoidalPreadditive.zero_whiskerRight]
  total := by
    simp only [← MonoidalCategory.comp_whiskerRight]
    rw [← sum_whiskerRight, d.total, MonoidalCategory.id_whiskerRight]

/-- The decomposition of `W ⊗ Y` obtained from one of `Y`. -/
private def tensorLeft [MonoidalCategory C] [MonoidalPreadditive C] (d : Decomp S Y) (W : C) :
    Decomp (fun p => W ⊗ S p) (W ⊗ Y) where
  inc p := W ◁ d.inc p
  prj p := W ◁ d.prj p
  inc_prj p := by rw [← MonoidalCategory.whiskerLeft_comp, d.inc_prj, MonoidalCategory.whiskerLeft_id]
  inc_prj_ne p q h := by
    rw [← MonoidalCategory.whiskerLeft_comp, d.inc_prj_ne p q h, MonoidalPreadditive.whiskerLeft_zero]
  total := by
    simp only [← MonoidalCategory.whiskerLeft_comp]
    rw [← whiskerLeft_sum, d.total, MonoidalCategory.whiskerLeft_id]

/-- Two morphisms out of `Y` agree if they agree on every summand. -/
private lemma hom_ext (d : Decomp S Y) {Z : C} {f g : Y ⟶ Z} (h : ∀ p, d.inc p ≫ f = d.inc p ≫ g) :
    f = g := by
  rw [← Category.id_comp f, ← Category.id_comp g, ← d.total]
  simp only [Preadditive.sum_comp, Category.assoc, h]

variable [Linear ℂ C]

/-- `Hom(Z, Y)` is the product of the spaces `Hom(Z, S p)`. -/
private def homEquiv (d : Decomp S Y) (Z : C) : (Z ⟶ Y) ≃ₗ[ℂ] (∀ p, Z ⟶ S p) where
  toFun g p := g ≫ d.prj p
  invFun h := ∑ p, h p ≫ d.inc p
  map_add' g₁ g₂ := by funext p; simp
  map_smul' r g := by funext p; simp
  left_inv g := by
    simp only [Category.assoc]
    rw [← Preadditive.comp_sum, d.total, Category.comp_id]
  right_inv h := by
    funext p
    simp only [Preadditive.sum_comp, Category.assoc]
    rw [Finset.sum_eq_single p]
    · rw [d.inc_prj, Category.comp_id]
    · intro q _ hqp; rw [d.inc_prj_ne q p hqp, Limits.comp_zero]
    · intro hp; exact absurd (Finset.mem_univ p) hp

private lemma homEquiv_symm_single (d : Decomp S Y) (Z : C) (p : J) (x : Z ⟶ S p) :
    (d.homEquiv Z).symm (Pi.single p x) = x ≫ d.inc p := by
  change ∑ q, (Pi.single p x : ∀ q, Z ⟶ S q) q ≫ d.inc q = x ≫ d.inc p
  rw [Finset.sum_eq_single p]
  · rw [Pi.single_eq_same]
  · intro q _ hqp; rw [Pi.single_eq_of_ne hqp, Limits.zero_comp]
  · intro hp; exact absurd (Finset.mem_univ p) hp

variable [∀ X Y : C, Module.Finite ℂ (X ⟶ Y)]

private lemma finrank_hom (d : Decomp S Y) (Z : C) :
    Module.finrank ℂ (Z ⟶ Y) = ∑ p, Module.finrank ℂ (Z ⟶ S p) := by
  rw [(d.homEquiv Z).finrank_eq, Module.finrank_pi_fintype]

/-- The determinant of a linear map that is diagonal on a basis. -/
private lemma det_of_diagonal {E K : Type*} [AddCommGroup E] [Module ℂ E] [Fintype K]
    (B : Module.Basis K ℂ E) (f : E →ₗ[ℂ] E) (c : K → ℂ) (h : ∀ k, f (B k) = c k • B k) :
    LinearMap.det f = ∏ k, c k := by
  have hdiag : LinearMap.toMatrix B B f = Matrix.diagonal c := by
    ext a b
    rw [LinearMap.toMatrix_apply, h, map_smul, Module.Basis.repr_self, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp
    · simp [hab]
  rw [← LinearMap.det_toMatrix B, hdiag, Matrix.det_diagonal]

/-- If `f` acts on the summand `S p` as the scalar `c p`, composition with `f` on `Hom(Z, Y)` has
determinant `∏ c p ^ dim Hom(Z, S p)`. -/
private lemma det_rightComp (d : Decomp S Y) (Z : C) (f : Y ⟶ Y) (c : J → ℂ)
    (h : ∀ p, d.inc p ≫ f = c p • d.inc p) :
    LinearMap.det (Linear.rightComp ℂ Z f) = ∏ p, c p ^ Module.finrank ℂ (Z ⟶ S p) := by
  let B : Module.Basis (Σ p, Fin (Module.finrank ℂ (Z ⟶ S p))) ℂ (Z ⟶ Y) :=
    (Pi.basis fun p => Module.finBasis ℂ (Z ⟶ S p)).map (d.homEquiv Z).symm
  have hB : ∀ k, Linear.rightComp ℂ Z f (B k) = c k.1 • B k := by
    rintro ⟨p, j⟩
    have hBk : B ⟨p, j⟩ = Module.finBasis ℂ (Z ⟶ S p) j ≫ d.inc p := by
      simp only [B, Module.Basis.map_apply, Pi.basis_apply]
      exact d.homEquiv_symm_single Z p _
    rw [hBk, Linear.rightComp_apply, Category.assoc, h, Linear.comp_smul]
  rw [det_of_diagonal B _ (fun k => c k.1) hB, Fintype.prod_sigma]
  simp

end Decomp

end Decomposition

/-! ## 2. Lemma 3.3: Vafa's theorem and the Reshetikhin–Turaev kernel -/

section VafaRT

section Vafa

attribute [local instance] RibbonFusionCategory.cat RibbonFusionCategory.preadd RibbonFusionCategory.lin
  RibbonFusionCategory.finHom RibbonFusionCategory.biprod RibbonFusionCategory.mon
  RibbonFusionCategory.monPreadd RibbonFusionCategory.monLin RibbonFusionCategory.braided
  RibbonFusionCategory.rigid RibbonFusionCategory.finSimple

variable (D : RibbonFusionCategory)

/-- `𝟙 (simpleObj i) ≠ 0`, by `schur`. -/
lemma rfc_id_simple_ne_zero (i : D.SimpleIdx) : 𝟙 (D.simpleObj i) ≠ 0 := by
  intro h0
  have h1 : Module.finrank ℂ (D.simpleObj i ⟶ D.simpleObj i) = 1 := by
    simpa using D.schur i i
  have hsub : Subsingleton (D.simpleObj i ⟶ D.simpleObj i) := by
    refine ⟨fun f g => ?_⟩
    rw [← Category.comp_id f, ← Category.comp_id g, h0, Limits.comp_zero, Limits.comp_zero]
  have h0' : Module.finrank ℂ (D.simpleObj i ⟶ D.simpleObj i) = 0 :=
    Module.finrank_zero_of_subsingleton
  omega

/-- Every endomorphism of a simple object is its `rfcScalar` times the identity. -/
lemma rfc_endo_eq_scalar (i : D.SimpleIdx) (f : D.simpleObj i ⟶ D.simpleObj i) :
    f = rfcScalar D f • 𝟙 (D.simpleObj i) := by
  have h1 : Module.finrank ℂ (D.simpleObj i ⟶ D.simpleObj i) = 1 := by simpa using D.schur i i
  have hex : ∃ c : ℂ, f = c • 𝟙 (D.simpleObj i) := by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ (rfc_id_simple_ne_zero D i)).mp h1 f
    exact ⟨c, hc.symm⟩
  exact Classical.epsilon_spec hex

private lemma rfcScalar_unique (i : D.SimpleIdx) (f : D.simpleObj i ⟶ D.simpleObj i) (c : ℂ)
    (hfc : f = c • 𝟙 (D.simpleObj i)) : rfcScalar D f = c := by
  have h1 := rfc_endo_eq_scalar D i f
  have hsub : (rfcScalar D f - c) • 𝟙 (D.simpleObj i) = 0 := by
    rw [sub_smul, ← h1, ← hfc, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right (rfc_id_simple_ne_zero D i))

/-- The twist scalar of the simple object with index `i`. -/
private noncomputable def twistScalar (i : D.SimpleIdx) : ℂ := rfcScalar D (D.twist (D.simpleObj i)).hom

private lemma twist_simple (i : D.SimpleIdx) :
    (D.twist (D.simpleObj i)).hom = twistScalar D i • 𝟙 (D.simpleObj i) :=
  rfc_endo_eq_scalar D i _

private lemma twistScalar_ne_zero (i : D.SimpleIdx) : twistScalar D i ≠ 0 := by
  intro h0
  have h1 := twist_simple D i
  rw [h0, zero_smul] at h1
  apply rfc_id_simple_ne_zero D i
  rw [← (D.twist (D.simpleObj i)).hom_inv_id, h1, Limits.zero_comp]

/-- The coevaluation of a simple object stays nonzero after tensoring with the object. -/
private lemma coev_whisker_ne_zero (i : D.SimpleIdx) :
    ExactPairing.coevaluation (D.simpleObj i) (D.simpleObj i)ᘁ ▷ D.simpleObj i ≠ 0 := by
  intro h0
  have hz := ExactPairing.evaluation_coevaluation (D.simpleObj i) (D.simpleObj i)ᘁ
  rw [h0, Limits.zero_comp] at hz
  apply rfc_id_simple_ne_zero D i
  have h1 := congrArg (fun f => (λ_ (D.simpleObj i)).inv ≫ f ≫ (ρ_ (D.simpleObj i)).hom) hz
  simpa using h1.symm

/-- The twist scalars of a simple object and of its dual agree. -/
private lemma twistScalar_dualIdx (i : D.SimpleIdx) :
    twistScalar D (D.dualIdx i) = twistScalar D i := by
  have hd : (D.twist (D.simpleObj i)ᘁ).hom = twistScalar D (D.dualIdx i) • 𝟙 (D.simpleObj i)ᘁ := by
    have hnat := D.twist_natural (D.dualIso i).hom
    rw [twist_simple, Linear.comp_smul, Category.comp_id] at hnat
    rw [← cancel_mono (D.dualIso i).hom, ← hnat, Linear.smul_comp, Category.id_comp]
  have htd := D.twist_dual (D.simpleObj i)
  rw [twist_simple, hd, MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul,
    Linear.comp_smul, Linear.comp_smul, MonoidalCategory.id_whiskerRight,
    MonoidalCategory.whiskerLeft_id, Category.comp_id] at htd
  have hc : ExactPairing.coevaluation (D.simpleObj i) (D.simpleObj i)ᘁ ≠ 0 := fun h0 =>
    coev_whisker_ne_zero D i (by rw [h0, MonoidalPreadditive.zero_whiskerRight])
  exact (smul_left_injective ℂ hc htd).symm

/-- The space of morphisms used in Vafa's argument for `(i, i*, i; i)` is nonzero. -/
private lemma one_le_finrank_dual (i : D.SimpleIdx) :
    1 ≤ Module.finrank ℂ (D.simpleObj i ⟶
      (D.simpleObj i ⊗ D.simpleObj (D.dualIdx i)) ⊗ D.simpleObj i) := by
  have hne : (λ_ (D.simpleObj i)).inv ≫
      (ExactPairing.coevaluation (D.simpleObj i) (D.simpleObj i)ᘁ ▷ D.simpleObj i) ≫
        ((D.simpleObj i ◁ (D.dualIso i).hom) ▷ D.simpleObj i) ≠ 0 := by
    intro h0
    apply coev_whisker_ne_zero D i
    have h1 := congrArg (fun f => (λ_ (D.simpleObj i)).hom ≫ f ≫
      ((D.simpleObj i ◁ (D.dualIso i).inv) ▷ D.simpleObj i)) h0
    simpa [← MonoidalCategory.comp_whiskerRight, ← MonoidalCategory.whiskerLeft_comp] using h1
  exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hne⟩

/-- An integral power with a sum as exponent. -/
private lemma zpow_sum_exponent {ι : Type*} (s : Finset ι) {z : ℂ} (hz : z ≠ 0) (f : ι → ℤ) :
    z ^ ∑ i ∈ s, f i = ∏ i ∈ s, z ^ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, zpow_add₀ hz, ih]

/-- Strict diagonal dominance (Levy–Desplanques): an integer matrix with `Mᵢᵢ > ∑_{j≠i} |Mᵢⱼ|`
has nonzero determinant. -/
private lemma det_ne_zero_of_strict_diag_dom {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℤ)
    (hdom : ∀ i : ι, ∑ j ∈ Finset.univ.erase i, |M i j| < M i i) :
    M.det ≠ 0 := by
  intro hdet
  have hdetQ : (M.map (Int.cast : ℤ → ℚ)).det = 0 := by
    have h := (Int.castRingHom ℚ).map_det M
    rw [hdet, map_zero] at h
    exact h.symm
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdetQ with ⟨v, hv_ne, hMv⟩
  have hne_i : ∃ i : ι, v i ≠ 0 := by
    by_contra hall; push Not at hall; exact hv_ne (funext hall)
  have hU : (Finset.univ : Finset ι).Nonempty := by rcases hne_i with ⟨i, _⟩; exact ⟨i, Finset.mem_univ i⟩
  rcases Finset.exists_max_image Finset.univ (fun i => |v i|) hU with ⟨i₀, _, hmax⟩
  have hv0_pos : 0 < |v i₀| := by
    rcases hne_i with ⟨i, hi⟩
    exact lt_of_lt_of_le (abs_pos.mpr hi) (hmax i (Finset.mem_univ i))
  have hrow : (M.map (Int.cast : ℤ → ℚ)).mulVec v i₀ = 0 := congrFun hMv i₀
  rw [Matrix.mulVec, dotProduct, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hrow
  have heq : ((M i₀ i₀ : ℤ) : ℚ) * v i₀ =
      - ∑ j ∈ Finset.univ.erase i₀, ((M i₀ j : ℤ) : ℚ) * v j := by
    simp only [Matrix.map_apply] at hrow; linarith
  have hdomQ : (∑ j ∈ Finset.univ.erase i₀, |((M i₀ j : ℤ) : ℚ)|) < ((M i₀ i₀ : ℤ) : ℚ) := by
    have h1 : (∑ j ∈ Finset.univ.erase i₀, |(M i₀ j : ℤ)| : ℤ) < M i₀ i₀ := hdom i₀
    have h2 : ((∑ j ∈ Finset.univ.erase i₀, |(M i₀ j : ℤ)| : ℤ) : ℚ) < ((M i₀ i₀ : ℤ) : ℚ) := by
      exact_mod_cast h1
    simpa [Int.cast_sum, Int.cast_abs] using h2
  have hMpos : 0 < ((M i₀ i₀ : ℤ) : ℚ) := lt_of_le_of_lt (Finset.sum_nonneg fun _ _ => abs_nonneg _) hdomQ
  have hLHS : ((M i₀ i₀ : ℤ) : ℚ) * |v i₀| = |((M i₀ i₀ : ℤ) : ℚ) * v i₀| := by
    rw [abs_mul, abs_of_pos hMpos]
  have hRHS : |∑ j ∈ Finset.univ.erase i₀, ((M i₀ j : ℤ) : ℚ) * v j| ≤
      (∑ j ∈ Finset.univ.erase i₀, |((M i₀ j : ℤ) : ℚ)|) * |v i₀| := by
    calc |∑ j ∈ Finset.univ.erase i₀, ((M i₀ j : ℤ) : ℚ) * v j|
        ≤ ∑ j ∈ Finset.univ.erase i₀, |((M i₀ j : ℤ) : ℚ) * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j ∈ Finset.univ.erase i₀, |((M i₀ j : ℤ) : ℚ)| * |v j| := by
          refine Finset.sum_congr rfl fun j _ => abs_mul _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i₀, |((M i₀ j : ℤ) : ℚ)| * |v i₀| :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmax j (Finset.mem_univ j)) (abs_nonneg _)
      _ = (∑ j ∈ Finset.univ.erase i₀, |((M i₀ j : ℤ) : ℚ)|) * |v i₀| := (Finset.sum_mul _ _ _).symm
  rw [heq, abs_neg] at hLHS
  nlinarith

/-- The double braiding of `A` and `B`. -/
private def dbraid (A B : D.Obj) : A ⊗ B ⟶ A ⊗ B := (β_ A B).hom ≫ (β_ B A).hom

/-- On a tensor product of objects with scalar twists `a` and `b` the twist is `ab` times the double
braiding. -/
private lemma twist_tensor_scalar {A B : D.Obj} {a b : ℂ} (hA : (D.twist A).hom = a • 𝟙 A)
    (hB : (D.twist B).hom = b • 𝟙 B) : (D.twist (A ⊗ B)).hom = (a * b) • dbraid D A B := by
  rw [D.twist_tensor, hA, hB, MonoidalCategory.tensorHom_def, MonoidalLinear.smul_whiskerRight,
    MonoidalLinear.whiskerLeft_smul, MonoidalCategory.id_whiskerRight, MonoidalCategory.whiskerLeft_id,
    Linear.smul_comp, Category.id_comp, smul_smul, Linear.smul_comp, Category.id_comp]
  rfl

/-- The double braiding of two simple objects acts on a simple summand through the twist scalars. -/
private lemma comp_dbraid (i j r : D.SimpleIdx) (g : D.simpleObj r ⟶ D.simpleObj i ⊗ D.simpleObj j) :
    (twistScalar D i * twistScalar D j) • (g ≫ dbraid D (D.simpleObj i) (D.simpleObj j)) =
      twistScalar D r • g := by
  have h := D.twist_natural g
  rw [twist_tensor_scalar D (twist_simple D i) (twist_simple D j), twist_simple, Linear.comp_smul,
    Linear.smul_comp, Category.id_comp] at h
  exact h

/-- The isomorphism `(A ⊗ B) ⊗ C ≅ (A ⊗ C) ⊗ B` that braids the last two factors. -/
private def swapIso (A B C : D.Obj) : (A ⊗ B) ⊗ C ≅ (A ⊗ C) ⊗ B where
  hom := (α_ A B C).hom ≫ (A ◁ (β_ B C).hom) ≫ (α_ A C B).inv
  inv := (α_ A C B).hom ≫ (A ◁ (β_ B C).inv) ≫ (α_ A B C).inv
  hom_inv_id := by simp
  inv_hom_id := by simp

/-- The double braiding of `A ⊗ B` with `C` as a product of double braidings of two factors. -/
private lemma dbraid_tensor (A B C : D.Obj) :
    dbraid D (A ⊗ B) C =
      ((swapIso D A B C).hom ≫ (dbraid D A C ▷ B) ≫ (swapIso D A B C).inv) ≫
        ((α_ A B C).hom ≫ (A ◁ dbraid D B C) ≫ (α_ A B C).inv) := by
  simp [dbraid, swapIso]

/-- The twist of `(A ⊗ B) ⊗ C` for objects with scalar twists. -/
private lemma twist_tensor_tensor_scalar {A B C : D.Obj} {a b c : ℂ} (hA : (D.twist A).hom = a • 𝟙 A)
    (hB : (D.twist B).hom = b • 𝟙 B) (hC : (D.twist C).hom = c • 𝟙 C) :
    (D.twist ((A ⊗ B) ⊗ C)).hom = (a * b * c) • ((dbraid D A B ▷ C) ≫ dbraid D (A ⊗ B) C) := by
  rw [D.twist_tensor, twist_tensor_scalar D hA hB, hC, MonoidalCategory.tensorHom_def,
    MonoidalLinear.smul_whiskerRight, MonoidalLinear.whiskerLeft_smul, MonoidalCategory.whiskerLeft_id,
    Linear.comp_smul, Category.comp_id, smul_smul, Linear.smul_comp, mul_comm c]
  rfl

/-- One determinant in Vafa's argument: if `u • f` acts on each summand `F r` as the twist scalar of `r`,
then `u ^ d * det` is a product of powers of twist scalars whose exponents sum to `d`. -/
private lemma det_factor {Y : D.Obj} (Z : D.Obj) {m : D.SimpleIdx → ℕ} {F : D.SimpleIdx → D.Obj}
    (d : Decomp (fun p : Σ r : D.SimpleIdx, Fin (m r) => F p.1) Y) (f : Y ⟶ Y) (u : ℂ)
    (h : ∀ p, u • (d.inc p ≫ f) = twistScalar D p.1 • d.inc p) :
    ∃ a : D.SimpleIdx → ℕ, ∑ r, a r = Module.finrank ℂ (Z ⟶ Y) ∧
      u ^ Module.finrank ℂ (Z ⟶ Y) * LinearMap.det (Linear.rightComp ℂ Z f) =
        ∏ r, twistScalar D r ^ a r := by
  refine ⟨fun r => m r * Module.finrank ℂ (Z ⟶ F r), ?_, ?_⟩
  · rw [d.finrank_hom Z, Fintype.sum_sigma]
    exact Finset.sum_congr rfl fun r _ => by
      change _ = ∑ _y : Fin (m r), Module.finrank ℂ (Z ⟶ F r)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  · have h1 : Linear.rightComp ℂ Z (u • f) = u • Linear.rightComp ℂ Z f := by
      ext g; simp
    rw [← LinearMap.det_smul, ← h1, d.det_rightComp Z (u • f) (fun p => twistScalar D p.1)
      (fun p => by rw [Linear.comp_smul]; exact h p), Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun r _ => ?_
    change ∏ _y : Fin (m r), twistScalar D r ^ Module.finrank ℂ (Z ⟶ F r) = _
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]

/-- Vafa's relation for four simple objects: `(θᵢ θⱼ θₖ θₗ) ^ d` is a product of powers of twist scalars
whose exponents sum to `3 d`, where `d = dim Hom(Xₗ, (Xᵢ ⊗ Xⱼ) ⊗ Xₖ)`. -/
private lemma vafa_relation (i j k l : D.SimpleIdx) :
    ∃ a : D.SimpleIdx → ℕ,
      ∑ r, a r = 3 * Module.finrank ℂ
        (D.simpleObj l ⟶ (D.simpleObj i ⊗ D.simpleObj j) ⊗ D.simpleObj k) ∧
      (twistScalar D i * twistScalar D j * twistScalar D k * twistScalar D l) ^
        Module.finrank ℂ (D.simpleObj l ⟶ (D.simpleObj i ⊗ D.simpleObj j) ⊗ D.simpleObj k) =
        ∏ r, twistScalar D r ^ a r := by
  obtain ⟨m₁, ⟨e₁⟩⟩ := D.semisimple (D.simpleObj i ⊗ D.simpleObj j)
  obtain ⟨m₂, ⟨e₂⟩⟩ := D.semisimple (D.simpleObj i ⊗ D.simpleObj k)
  obtain ⟨m₃, ⟨e₃⟩⟩ := D.semisimple (D.simpleObj j ⊗ D.simpleObj k)
  have hθi := twist_simple D i
  have hθj := twist_simple D j
  have hθk := twist_simple D k
  have ha₁ := comp_dbraid D i j
  have ha₂ := comp_dbraid D i k
  have ha₃ := comp_dbraid D j k
  generalize D.simpleObj i = A at *
  generalize D.simpleObj j = B at *
  generalize D.simpleObj k = C at *
  obtain ⟨a₁, hs₁, hp₁⟩ := det_factor D (D.simpleObj l)
    (F := fun r => D.simpleObj r ⊗ C)
    (((Decomp.ofBiproduct _).ofIso e₁).tensorRight C) (dbraid D A B ▷ C)
    (twistScalar D i * twistScalar D j) (fun p => by
      change _ • ((_ ▷ C) ≫ _) = _ • (_ ▷ C)
      rw [← MonoidalCategory.comp_whiskerRight, ← MonoidalLinear.smul_whiskerRight, ha₁ p.1,
        MonoidalLinear.smul_whiskerRight])
  obtain ⟨a₂, hs₂, hp₂⟩ := det_factor D (D.simpleObj l)
    (F := fun r => D.simpleObj r ⊗ B)
    ((((Decomp.ofBiproduct _).ofIso e₂).tensorRight B).ofIso (swapIso D A B C))
    ((swapIso D A B C).hom ≫ (dbraid D A C ▷ B) ≫ (swapIso D A B C).inv)
    (twistScalar D i * twistScalar D k) (fun p => by
      change _ • (((_ ▷ B) ≫ _) ≫ _) = _ • ((_ ▷ B) ≫ _)
      rw [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc,
        ← Linear.smul_comp, ← MonoidalLinear.smul_whiskerRight, ha₂ p.1,
        MonoidalLinear.smul_whiskerRight, Linear.smul_comp])
  obtain ⟨a₃, hs₃, hp₃⟩ := det_factor D (D.simpleObj l)
    (F := fun r => A ⊗ D.simpleObj r)
    ((((Decomp.ofBiproduct _).ofIso e₃).tensorLeft A).ofIso (α_ A B C))
    ((α_ A B C).hom ≫ (A ◁ dbraid D B C) ≫ (α_ A B C).inv)
    (twistScalar D j * twistScalar D k) (fun p => by
      change _ • (((A ◁ _) ≫ _) ≫ _) = _ • ((A ◁ _) ≫ _)
      rw [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc,
        ← Linear.smul_comp, ← MonoidalLinear.whiskerLeft_smul, ha₃ p.1,
        MonoidalLinear.whiskerLeft_smul, Linear.smul_comp])
  have hcomp : ∀ f g : (A ⊗ B) ⊗ C ⟶ (A ⊗ B) ⊗ C,
      LinearMap.det (Linear.rightComp ℂ (D.simpleObj l) (f ≫ g)) =
        LinearMap.det (Linear.rightComp ℂ (D.simpleObj l) f) *
          LinearMap.det (Linear.rightComp ℂ (D.simpleObj l) g) := fun f g => by
    rw [mul_comm, ← LinearMap.det_comp]
    congr 1
    ext h; simp
  have hall : (twistScalar D i * twistScalar D j * twistScalar D k) ^
        Module.finrank ℂ (D.simpleObj l ⟶ (A ⊗ B) ⊗ C) *
      LinearMap.det (Linear.rightComp ℂ (D.simpleObj l) ((dbraid D A B ▷ C) ≫ dbraid D (A ⊗ B) C)) =
      twistScalar D l ^ Module.finrank ℂ (D.simpleObj l ⟶ (A ⊗ B) ⊗ C) := by
    have h1 : (twistScalar D i * twistScalar D j * twistScalar D k) •
        Linear.rightComp ℂ (D.simpleObj l) ((dbraid D A B ▷ C) ≫ dbraid D (A ⊗ B) C) =
        twistScalar D l • LinearMap.id := by
      ext g
      have h := D.twist_natural g
      rw [twist_tensor_tensor_scalar D hθi hθj hθk, twist_simple, Linear.comp_smul, Linear.smul_comp,
        Category.id_comp] at h
      exact h
    rw [← LinearMap.det_smul, h1, LinearMap.det_smul, LinearMap.det_id, mul_one]
  rw [dbraid_tensor, hcomp, hcomp] at hall
  refine ⟨fun r => a₁ r + a₂ r + a₃ r, ?_, ?_⟩
  · rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hs₁, hs₂, hs₃]; ring
  · simp only [pow_add, Finset.prod_mul_distrib]
    rw [← hp₁, ← hp₂, ← hp₃, mul_pow _ (twistScalar D l), ← hall]
    ring

end Vafa

/-- **Vafa's theorem for `RibbonFusionCategory`:** there is `m ≥ 1` such that the `m`-th power of the twist
scalar of every simple object is `1`. -/
lemma lemma_3_3_vafa (D : RibbonFusionCategory) :
    letI := D.cat
    ∃ m : ℕ, 1 ≤ m ∧ ∀ r : D.SimpleIdx,
      (rfcScalar D (D.twist (D.simpleObj r)).hom) ^ m = 1 := by
  let _ := D.cat
  let _ := D.preadd
  let _ := D.lin
  let _ := D.mon
  let _ := D.finSimple
  have hrel : ∀ i : D.SimpleIdx, ∃ (d : ℕ) (a : D.SimpleIdx → ℕ), 1 ≤ d ∧ ∑ r, a r = 3 * d ∧
      twistScalar D i ^ (4 * d) = ∏ r, twistScalar D r ^ a r := fun i => by
    obtain ⟨a, hs, hp⟩ := vafa_relation D i (D.dualIdx i) i i
    refine ⟨_, a, one_le_finrank_dual D i, hs, ?_⟩
    rw [← hp, twistScalar_dualIdx, pow_mul]
    congr 1; ring
  choose d A hd hsumA hprodA using hrel
  have hθ := twistScalar_ne_zero D
  let M : Matrix D.SimpleIdx D.SimpleIdx ℤ := fun i r =>
    (if i = r then (4 * d i : ℤ) else 0) - (A i r : ℤ)
  have hdom : ∀ i, ∑ r ∈ Finset.univ.erase i, |M i r| < M i i := fun i => by
    have hsum_erase : ∑ r ∈ Finset.univ.erase i, |M i r| =
        ∑ r ∈ Finset.univ.erase i, (A i r : ℤ) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      have hne : i ≠ r := (Finset.ne_of_mem_erase hr).symm
      simp [M, hne]
    have htotal : (A i i : ℤ) + ∑ r ∈ Finset.univ.erase i, (A i r : ℤ) = 3 * d i := by
      rw [Finset.add_sum_erase _ (fun r => (A i r : ℤ)) (Finset.mem_univ i)]
      exact_mod_cast hsumA i
    have hMii : M i i = (4 * d i : ℤ) - (A i i : ℤ) := by simp [M]
    have hdp := hd i
    rw [hsum_erase, hMii]
    omega
  have hdet_ne : M.det ≠ 0 := det_ne_zero_of_strict_diag_dom M hdom
  have hrow_rel : ∀ i, ∏ r, twistScalar D r ^ M i r = 1 := fun i => by
    have h1 : ∀ r, twistScalar D r ^ M i r =
        (if i = r then twistScalar D r ^ (4 * d i) else 1) * (twistScalar D r ^ A i r)⁻¹ := fun r => by
      simp only [M]
      rw [zpow_sub₀ (hθ r), zpow_natCast, div_eq_mul_inv]
      congr 1
      split_ifs
      · exact_mod_cast rfl
      · simp
    simp only [h1, Finset.prod_mul_distrib, Finset.prod_inv_distrib, Finset.prod_ite_eq, Finset.mem_univ,
      ite_true]
    rw [hprodA i]
    exact mul_inv_cancel₀ (Finset.prod_ne_zero_iff.mpr fun r _ => pow_ne_zero _ (hθ r))
  refine ⟨M.det.natAbs, Int.natAbs_pos.mpr hdet_ne, fun r => ?_⟩
  change twistScalar D r ^ M.det.natAbs = 1
  have hcr : ∀ s, ∑ i, M.adjugate r i * M i s = if r = s then M.det else 0 := fun s => by
    have h := congrFun (congrFun (Matrix.adjugate_mul M) r) s
    simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have h1 : twistScalar D r ^ M.det = 1 := by
    calc twistScalar D r ^ M.det
        = ∏ s, twistScalar D s ^ (if r = s then M.det else 0) := by
          rw [Finset.prod_eq_single r]
          · simp
          · intro s _ hsr; simp [Ne.symm hsr]
          · intro hr; exact absurd (Finset.mem_univ r) hr
      _ = ∏ s, ∏ i, (twistScalar D s ^ M i s) ^ M.adjugate r i := by
          refine Finset.prod_congr rfl fun s _ => ?_
          rw [← hcr s, zpow_sum_exponent _ (hθ s)]
          exact Finset.prod_congr rfl fun i _ => by rw [mul_comm, zpow_mul]
      _ = ∏ i, (∏ s, twistScalar D s ^ M i s) ^ M.adjugate r i := by
          rw [Finset.prod_comm]
          exact Finset.prod_congr rfl fun i _ => Finset.prod_zpow _ _ _
      _ = 1 := by simp [hrow_rel]
  rcases Int.natAbs_eq M.det with hpos | hneg
  · rw [← zpow_natCast, ← hpos]; exact h1
  · rw [hneg, zpow_neg, inv_eq_one, zpow_natCast] at h1; exact h1

/-! ## 3. The braid action on tensor powers -/

section Action

attribute [local instance] RibbonFusionCategory.cat RibbonFusionCategory.mon RibbonFusionCategory.braided

variable (D : RibbonFusionCategory) (V : D.Obj)

private lemma rfcGenAct_zero (n : ℕ) (h : 0 < n + 2 - 1) :
    rfcGenAct D V (n + 2) ⟨0, h⟩ true =
      (α_ V V (rfcTensorPow D V n)).inv ≫ ((β_ V V).hom ▷ rfcTensorPow D V n) ≫
        (α_ V V (rfcTensorPow D V n)).hom := rfl

private lemma rfcGenAct_zero_false (n : ℕ) (h : 0 < n + 2 - 1) :
    rfcGenAct D V (n + 2) ⟨0, h⟩ false =
      (α_ V V (rfcTensorPow D V n)).inv ≫ ((β_ V V).inv ▷ rfcTensorPow D V n) ≫
        (α_ V V (rfcTensorPow D V n)).hom := rfl

private lemma rfcGenAct_succ (n k : ℕ) (h : k + 1 < n + 2 - 1) (ε : Bool) :
    rfcGenAct D V (n + 2) ⟨k + 1, h⟩ ε =
      V ◁ rfcGenAct D V (n + 1) ⟨k, Nat.lt_of_succ_lt_succ h⟩ ε := rfl

/-- Composition of two endomorphisms of `V ⊗ (V ⊗ W)` that act on the first two factors. -/
private lemma conj_comp (W : D.Obj) (f g : V ⊗ V ⟶ V ⊗ V) :
    ((α_ V V W).inv ≫ (f ▷ W) ≫ (α_ V V W).hom) ≫ ((α_ V V W).inv ≫ (g ▷ W) ≫ (α_ V V W).hom) =
      (α_ V V W).inv ≫ ((f ≫ g) ▷ W) ≫ (α_ V V W).hom := by
  simp

/-- Endomorphisms acting on the first two factors of `V ⊗ (V ⊗ W)` are inverse if they are on `V ⊗ V`. -/
private lemma conj_comp_eq_id (W : D.Obj) {f g : V ⊗ V ⟶ V ⊗ V} (h : f ≫ g = 𝟙 _) :
    ((α_ V V W).inv ≫ (f ▷ W) ≫ (α_ V V W).hom) ≫ ((α_ V V W).inv ≫ (g ▷ W) ≫ (α_ V V W).hom) =
      𝟙 (V ⊗ (V ⊗ W)) := by
  rw [conj_comp, h, MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]

private lemma whiskerLeft_comp_eq_id {W : D.Obj} {f g : W ⟶ W} (h : f ≫ g = 𝟙 W) :
    (V ◁ f) ≫ (V ◁ g) = 𝟙 (V ⊗ W) := by
  rw [← MonoidalCategory.whiskerLeft_comp, h, MonoidalCategory.whiskerLeft_id]

private lemma whiskerLeft_braid {W : D.Obj} {f g : W ⟶ W} (h : f ≫ g ≫ f = g ≫ f ≫ g) :
    (V ◁ f) ≫ (V ◁ g) ≫ (V ◁ f) = (V ◁ g) ≫ (V ◁ f) ≫ (V ◁ g) := by
  simp only [← MonoidalCategory.whiskerLeft_comp, h]

private lemma whiskerLeft_comm {W : D.Obj} {f g : W ⟶ W} (h : f ≫ g = g ≫ f) :
    (V ◁ f) ≫ (V ◁ g) = (V ◁ g) ≫ (V ◁ f) := by
  simp only [← MonoidalCategory.whiskerLeft_comp, h]

/-- The letters `(i, true)` and `(i, false)` act by mutually inverse morphisms. -/
lemma rfcGenAct_inv : ∀ (n : ℕ) (i : Fin (n - 1)),
    rfcGenAct D V n i true ≫ rfcGenAct D V n i false = 𝟙 (rfcTensorPow D V n) ∧
      rfcGenAct D V n i false ≫ rfcGenAct D V n i true = 𝟙 (rfcTensorPow D V n)
  | 0, i => Fin.elim0 i
  | 1, i => Fin.elim0 i
  | n + 2, ⟨0, _⟩ =>
    ⟨conj_comp_eq_id D V (rfcTensorPow D V n) (β_ V V).hom_inv_id,
      conj_comp_eq_id D V (rfcTensorPow D V n) (β_ V V).inv_hom_id⟩
  | n + 2, ⟨k + 1, h⟩ =>
    ⟨whiskerLeft_comp_eq_id D V (rfcGenAct_inv (n + 1) ⟨k, Nat.lt_of_succ_lt_succ h⟩).1,
      whiskerLeft_comp_eq_id D V (rfcGenAct_inv (n + 1) ⟨k, Nat.lt_of_succ_lt_succ h⟩).2⟩

/-- The braid relation for the first two generators, from the Yang–Baxter equation. -/
private lemma braid_relation_zero (W : D.Obj) :
    ((α_ V V (V ⊗ W)).inv ≫ ((β_ V V).hom ▷ (V ⊗ W)) ≫ (α_ V V (V ⊗ W)).hom) ≫
      (V ◁ ((α_ V V W).inv ≫ ((β_ V V).hom ▷ W) ≫ (α_ V V W).hom)) ≫
      ((α_ V V (V ⊗ W)).inv ≫ ((β_ V V).hom ▷ (V ⊗ W)) ≫ (α_ V V (V ⊗ W)).hom) =
    (V ◁ ((α_ V V W).inv ≫ ((β_ V V).hom ▷ W) ≫ (α_ V V W).hom)) ≫
      ((α_ V V (V ⊗ W)).inv ≫ ((β_ V V).hom ▷ (V ⊗ W)) ≫ (α_ V V (V ⊗ W)).hom) ≫
      (V ◁ ((α_ V V W).inv ≫ ((β_ V V).hom ▷ W) ≫ (α_ V V W).hom)) := by
  let e : V ⊗ (V ⊗ (V ⊗ W)) ≅ (V ⊗ (V ⊗ V)) ⊗ W :=
    MonoidalCategory.whiskerLeftIso V (α_ V V W).symm ≪≫ (α_ V (V ⊗ V) W).symm
  have hs0 : (α_ V V (V ⊗ W)).inv ≫ ((β_ V V).hom ▷ (V ⊗ W)) ≫ (α_ V V (V ⊗ W)).hom =
      e.hom ≫ (((α_ V V V).inv ≫ ((β_ V V).hom ▷ V) ≫ (α_ V V V).hom) ▷ W) ≫ e.inv := by
    simp [e]
  have hs1 : V ◁ ((α_ V V W).inv ≫ ((β_ V V).hom ▷ W) ≫ (α_ V V W).hom) =
      e.hom ≫ ((V ◁ (β_ V V).hom) ▷ W) ≫ e.inv := by
    simp [e]
  have hyb := congrArg (fun f => e.hom ≫ (f ▷ W) ≫ e.inv) (BraidedCategory.yang_baxter V V V)
  rw [hs0, hs1]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalCategory.comp_whiskerRight_assoc]
  simpa only [Category.assoc] using hyb

lemma rfcGenAct_braid : ∀ (n : ℕ) (i j : Fin (n - 1)), i.val + 1 = j.val →
    rfcGenAct D V n i true ≫ rfcGenAct D V n j true ≫ rfcGenAct D V n i true =
      rfcGenAct D V n j true ≫ rfcGenAct D V n i true ≫ rfcGenAct D V n j true
  | 0, i, _, _ => Fin.elim0 i
  | 1, i, _, _ => Fin.elim0 i
  | 2, ⟨i, hi⟩, ⟨j, hj⟩, hij => by dsimp at hij; omega
  | n + 3, ⟨0, _⟩, ⟨1, _⟩, _ => braid_relation_zero D V (rfcTensorPow D V n)
  | n + 3, ⟨0, _⟩, ⟨0, _⟩, hij => by dsimp at hij; omega
  | n + 3, ⟨0, _⟩, ⟨j + 2, _⟩, hij => by dsimp at hij; omega
  | n + 3, ⟨i + 1, hi⟩, ⟨0, _⟩, hij => by dsimp at hij; omega
  | n + 3, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, hij =>
    whiskerLeft_braid D V (rfcGenAct_braid (n + 2) ⟨i, Nat.lt_of_succ_lt_succ hi⟩
      ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (Nat.succ.inj hij))

/-- A morphism of the first two factors commutes with one of the remaining factors. -/
private lemma comm_relation_zero {W : D.Obj} (g : W ⟶ W) :
    ((α_ V V W).inv ≫ ((β_ V V).hom ▷ W) ≫ (α_ V V W).hom) ≫ (V ◁ (V ◁ g)) =
      (V ◁ (V ◁ g)) ≫ ((α_ V V W).inv ≫ ((β_ V V).hom ▷ W) ≫ (α_ V V W).hom) := by
  simp only [Category.assoc]
  rw [← MonoidalCategory.associator_naturality_right, ← MonoidalCategory.whisker_exchange_assoc,
    MonoidalCategory.associator_inv_naturality_right_assoc]

lemma rfcGenAct_comm : ∀ (n : ℕ) (i j : Fin (n - 1)), i.val + 2 ≤ j.val →
    rfcGenAct D V n i true ≫ rfcGenAct D V n j true =
      rfcGenAct D V n j true ≫ rfcGenAct D V n i true
  | 0, i, _, _ => Fin.elim0 i
  | 1, i, _, _ => Fin.elim0 i
  | 2, ⟨i, hi⟩, ⟨j, hj⟩, hij => by dsimp at hij; omega
  | 3, ⟨i, hi⟩, ⟨j, hj⟩, hij => by dsimp at hij; omega
  | n + 4, ⟨0, _⟩, ⟨j + 2, hj⟩, _ =>
    comm_relation_zero D V (rfcGenAct D V (n + 2) ⟨j, by omega⟩ true)
  | n + 4, ⟨0, _⟩, ⟨0, _⟩, hij => by dsimp at hij; omega
  | n + 4, ⟨0, _⟩, ⟨1, _⟩, hij => absurd hij (by simp)
  | n + 4, ⟨i + 1, _⟩, ⟨0, _⟩, hij => by dsimp at hij; omega
  | n + 4, ⟨i + 1, hi⟩, ⟨j + 1, hj⟩, hij =>
    whiskerLeft_comm D V (rfcGenAct_comm (n + 3) ⟨i, Nat.lt_of_succ_lt_succ hi⟩
      ⟨j, Nat.lt_of_succ_lt_succ hj⟩ (by dsimp at hij ⊢; omega))

/-- The automorphism of `V^{⊗n}` given by the letter `(i, true)`, with inverse the letter `(i, false)`. -/
def rfcGenAut (n : ℕ) (i : Fin (n - 1)) : Aut (rfcTensorPow D V n) :=
  .of { hom := rfcGenAct D V n i true
        inv := rfcGenAct D V n i false
        hom_inv_id := (rfcGenAct_inv D V n i).1
        inv_hom_id := (rfcGenAct_inv D V n i).2 }

lemma rfcGenAut_braid {n : ℕ} {i j : Fin (n - 1)} (hij : i.val + 1 = j.val) :
    rfcGenAut D V n i * (rfcGenAut D V n j * rfcGenAut D V n i) =
      rfcGenAut D V n j * (rfcGenAut D V n i * rfcGenAut D V n j) := by
  apply Aut.ext
  apply Iso.ext
  have h := rfcGenAct_braid D V n i j hij
  change (rfcGenAct D V n i true ≫ rfcGenAct D V n j true) ≫ rfcGenAct D V n i true =
    (rfcGenAct D V n j true ≫ rfcGenAct D V n i true) ≫ rfcGenAct D V n j true
  rw [Category.assoc, Category.assoc, h]

lemma rfcGenAut_comm {n : ℕ} {i j : Fin (n - 1)} (hij : i.val + 2 ≤ j.val) :
    rfcGenAut D V n i * rfcGenAut D V n j = rfcGenAut D V n j * rfcGenAut D V n i := by
  apply Aut.ext
  apply Iso.ext
  exact (rfcGenAct_comm D V n i j hij).symm

end Action

/-- Group homomorphism `Bₙ →* (Aut (V^{⊗n}))ᵐᵒᵖ` realizing `rfcWordAct`. -/
noncomputable def rfcBraidHom (P : RibbonPair) (n : ℕ) :
    letI := P.cat.cat
    BraidGroup n →* (Aut (rfcTensorPow P.cat (P.cat.simpleObj P.idx) n))ᵐᵒᵖ :=
  letI := P.cat.cat
  PresentedGroup.toGroup (rels := braidRels n)
    (f := fun i => MulOpposite.op (rfcGenAut P.cat (P.cat.simpleObj P.idx) n i)) (by
    rintro r (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, ← MulOpposite.op_mul]
      rw [mul_inv_eq_one]
      exact congrArg MulOpposite.op (rfcGenAut_braid P.cat _ hij)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, ← MulOpposite.op_mul]
      rw [mul_inv_eq_one]
      exact congrArg MulOpposite.op (rfcGenAut_comm P.cat _ hij).symm)

section Kernel

attribute [local instance] RibbonFusionCategory.cat RibbonFusionCategory.preadd RibbonFusionCategory.lin
  RibbonFusionCategory.finHom RibbonFusionCategory.biprod RibbonFusionCategory.mon
  RibbonFusionCategory.monPreadd RibbonFusionCategory.monLin RibbonFusionCategory.braided
  RibbonFusionCategory.finSimple

private lemma rfcBraidHom_sigma (P : RibbonPair) {n : ℕ} (i : Fin (n - 1)) :
    rfcBraidHom P n (sigma i) = MulOpposite.op (rfcGenAut P.cat (P.cat.simpleObj P.idx) n i) :=
  PresentedGroup.toGroup.of _

private lemma foldl_rfcGenAct (P : RibbonPair) {n : ℕ} (w : BraidWord n) :
    ∀ f : rfcTensorPow P.cat (P.cat.simpleObj P.idx) n ⟶ rfcTensorPow P.cat (P.cat.simpleObj P.idx) n,
      w.foldl (fun acc x => acc ≫ rfcGenAct P.cat (P.cat.simpleObj P.idx) n x.1 x.2) f =
        f ≫ (MulOpposite.unop (rfcBraidHom P n (braidOf w))).asIso.hom := by
  induction w with
  | nil =>
    intro f
    have hb : braidOf ([] : BraidWord n) = 1 := rfl
    rw [hb, map_one]
    exact (Category.comp_id f).symm
  | cons x xs ih =>
    intro f
    have hb : braidOf (x :: xs) = (if x.2 then sigma x.1 else (sigma x.1)⁻¹) * braidOf xs := by
      simp [braidOf]
    rw [List.foldl_cons, ih, hb, map_mul, MulOpposite.unop_mul, Category.assoc]
    refine congrArg (fun g => f ≫ g) ?_
    obtain ⟨i, ε⟩ := x
    cases ε
    · simp only [Bool.false_eq_true, ↓reduceIte, map_inv, MulOpposite.unop_inv, rfcBraidHom_sigma,
        MulOpposite.unop_op]
      rfl
    · simp only [↓reduceIte, rfcBraidHom_sigma, MulOpposite.unop_op]
      rfl

/-- A power of the double braiding of a simple object with itself is the identity. -/
private lemma dbraid_pow_eq_one (D : RibbonFusionCategory) (i : D.SimpleIdx) :
    ∃ m : ℕ, 1 ≤ m ∧ (End.of (dbraid D (D.simpleObj i) (D.simpleObj i))) ^ m = 1 := by
  obtain ⟨m, hm1, hm⟩ := lemma_3_3_vafa D
  have hm' : ∀ r, twistScalar D r ^ m = 1 := hm
  refine ⟨m, hm1, ?_⟩
  obtain ⟨mult, ⟨e⟩⟩ := D.semisimple (D.simpleObj i ⊗ D.simpleObj i)
  have hne := mul_ne_zero (twistScalar_ne_zero D i) (twistScalar_ne_zero D i)
  have hact : ∀ (r : D.SimpleIdx) (g : D.simpleObj r ⟶ D.simpleObj i ⊗ D.simpleObj i),
      g ≫ dbraid D (D.simpleObj i) (D.simpleObj i) =
        ((twistScalar D i * twistScalar D i)⁻¹ * twistScalar D r) • g := fun r g => by
    rw [mul_smul, ← comp_dbraid D i i r g, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hpow : ∀ (k : ℕ) (r : D.SimpleIdx) (g : D.simpleObj r ⟶ D.simpleObj i ⊗ D.simpleObj i),
      g ≫ ((End.of (dbraid D (D.simpleObj i) (D.simpleObj i))) ^ k).asHom =
        ((twistScalar D i * twistScalar D i)⁻¹ * twistScalar D r) ^ k • g := by
    intro k
    induction k with
    | zero => intro r g; simp
    | succ k ih =>
      intro r g
      rw [pow_succ, End.mul_asHom, ← Category.assoc, hact, Linear.smul_comp, ih, smul_smul, pow_succ']
  apply End.ext
  refine ((Decomp.ofBiproduct _).ofIso e).hom_ext fun p => ?_
  rw [hpow m p.1, mul_pow, inv_pow, mul_pow, hm', hm']
  simp

/-- Powers of the square of the first generator act through powers of the double braiding. -/
private lemma rfcGenAut_sq_pow (D : RibbonFusionCategory) (V : D.Obj) (k : ℕ) (h : 0 < k + 2 - 1) (t : ℕ) :
    ((rfcGenAut D V (k + 2) ⟨0, h⟩ ^ 2) ^ t).asIso.hom =
      (α_ V V (rfcTensorPow D V k)).inv ≫
        (((End.of (dbraid D V V)) ^ t).asHom ▷ rfcTensorPow D V k) ≫
          (α_ V V (rfcTensorPow D V k)).hom := by
  have hsq : (rfcGenAut D V (k + 2) ⟨0, h⟩ ^ 2).asIso.hom =
      (α_ V V (rfcTensorPow D V k)).inv ≫ (dbraid D V V ▷ rfcTensorPow D V k) ≫
        (α_ V V (rfcTensorPow D V k)).hom := by
    rw [pow_two]
    exact conj_comp D V (rfcTensorPow D V k) (β_ V V).hom (β_ V V).hom
  induction t with
  | zero =>
    simp only [pow_zero, End.one_asHom, MonoidalCategory.id_whiskerRight, Category.id_comp, Iso.inv_hom_id]
    rfl
  | succ t ih =>
    rw [pow_succ, Aut.mul_asIso, Iso.trans_hom, ih, hsq, pow_succ, End.mul_asHom]
    exact conj_comp D V (rfcTensorPow D V k) (dbraid D V V) _

end Kernel

lemma rfcWordAct_eq_hom (P : RibbonPair) {n : ℕ} (w : BraidWord n) :
    letI := P.cat.cat
    rfcWordAct P.cat (P.cat.simpleObj P.idx) w =
      (MulOpposite.unop (rfcBraidHom P n (braidOf w))).asIso.hom := by
  let _ := P.cat.cat
  exact (foldl_rfcGenAct P w (𝟙 _)).trans (Category.id_comp _)

/-- **Kernel step for Lemma 3.3(b).** For `n ≥ 3` the kernel of `rfcBraidHom P n` is not contained in the centre
of `Bₙ`. -/
lemma lemma_3_3_rt_ker_noncentral (P : RibbonPair) {n : ℕ} (hn : 3 ≤ n) :
    ¬ ((rfcBraidHom P n).ker ≤ Subgroup.center (BraidGroup n)) := by
  let _ := P.cat.cat
  let _ := P.cat.mon
  obtain ⟨m, hm1, hm⟩ := dbraid_pow_eq_one P.cat P.idx
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  intro hle
  refine sigma_pow_not_mem_center hn (m := 2 * m) (by omega) (hle ?_)
  rw [MonoidHom.mem_ker, map_pow, rfcBraidHom_sigma, ← MulOpposite.op_pow, pow_mul]
  refine congrArg MulOpposite.op (Aut.ext (Iso.ext ?_))
  rw [rfcGenAut_sq_pow, hm, End.one_asHom, MonoidalCategory.id_whiskerRight, Category.id_comp,
    Iso.inv_hom_id]
  rfl

/-- **Lemma 3.3, second part.** `rtBraid P` agrees on words of equal exponent sum whose braids differ by an
element of the kernel of `rfcBraidHom P n`. -/
lemma lemma_3_3_rtBraid_inv (P : RibbonPair) {n : ℕ} {w₁ w₂ : BraidWord n}
    (hexp : wordExpSum w₁ = wordExpSum w₂)
    (hker : braidOf w₁ * (braidOf w₂)⁻¹ ∈ (rfcBraidHom P n).ker) :
    rtBraid P w₁ = rtBraid P w₂ := by
  let _ := P.cat.cat
  have heq : rfcBraidHom P n (braidOf w₁) = rfcBraidHom P n (braidOf w₂) := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hker; exact hker
  have hact : rfcWordAct P.cat (P.cat.simpleObj P.idx) w₁ =
      rfcWordAct P.cat (P.cat.simpleObj P.idx) w₂ := by
    rw [rfcWordAct_eq_hom, rfcWordAct_eq_hom, heq]
  unfold rtBraid
  simp only [hexp, hact]

end VafaRT

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid
