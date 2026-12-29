/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.Defs
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.Main
public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.Algebra.Category.FGModuleCat.Colimits
public import Mathlib.Algebra.Category.FGModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.ZMod.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Topology.Covering.FundamentalGroupCircle

/-!
# Sanity witnesses and definition tests (`UnboundedHyperbolicVolumeAmongKnotsFixedBraid.Sanity`)

Named public theorems only (no `example`), zero `sorry`, standard axioms only:
1. For each compared theorem, a witness that its hypotheses other than the published theorems of Section 5
   can be met.
2. For the definitions in Sections 1–4 of `Challenge.lean`, tests that hold and tests that fail (`¬ …`, `a ≠ b`,
   or `… → False` as the whole conclusion).
-/

@[expose] public section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid.Sanity

open CategoryTheory MeasureTheory UnboundedHyperbolicVolumeAmongKnotsFixedBraid
open scoped CategoryTheory.MonoidalCategory CategoryTheory.Limits Classical LaurentPolynomial Pointwise

/-! ## Helpers for the `expSumHom` and `braidPermHom` homomorphisms and the `FGModuleCat ℂ` ribbon fusion category -/

private noncomputable def expSumHom (n : ℕ) : BraidGroup n →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ : Fin (n - 1) => Multiplicative.ofAdd (1 : ℤ)) (by
    intro r hr
    rcases hr with ⟨i, j, _, rfl⟩ | ⟨i, j, _, rfl⟩ <;> simp)

private lemma expSumHom_braidOf {n : ℕ} (w : BraidWord n) :
    expSumHom n (braidOf w) = Multiplicative.ofAdd (wordExpSum w) := by
  induction w with
  | nil => simp [braidOf, wordExpSum]
  | cons x xs ih =>
    rcases x with ⟨i, b⟩
    cases b
    · change expSumHom n ((sigma i)⁻¹ * braidOf xs) = Multiplicative.ofAdd ((-1 : ℤ) + wordExpSum xs)
      rw [map_mul, map_inv, ih, ofAdd_add]
      simp [expSumHom, sigma]
    · change expSumHom n (sigma i * braidOf xs) = Multiplicative.ofAdd ((1 : ℤ) + wordExpSum xs)
      rw [map_mul, ih, ofAdd_add]
      simp [expSumHom, sigma]

private lemma adjSwap_braid {n : ℕ} (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    adjSwap i * adjSwap j * adjSwap i = adjSwap j * adjSwap i * adjSwap j := by
  let a : Fin n := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
  let b : Fin n := ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
  let c : Fin n := ⟨j.val + 1, Nat.succ_lt_of_lt_pred j.isLt⟩
  have hjb : (⟨j.val, Nat.lt_of_lt_pred j.isLt⟩ : Fin n) = b := Fin.ext h.symm
  have hab : a ≠ b := by intro e; have := congrArg Fin.val e; dsimp [a, b] at this; omega
  have hbc : b ≠ c := by intro e; have := congrArg Fin.val e; dsimp [b, c] at this; omega
  have hac : a ≠ c := by intro e; have := congrArg Fin.val e; dsimp [a, c] at this; omega
  have hsi : adjSwap i = Equiv.swap a b := rfl
  have hsj : adjSwap j = Equiv.swap b c := by simp only [adjSwap, hjb]; rfl
  rw [hsi, hsj]
  ext k
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hka : k = a
  · subst hka
    simp [hab, hac, hbc.symm, hac.symm, Equiv.swap_apply_of_ne_of_ne]
  · by_cases hkb : k = b
    · subst hkb
      simp [hab, hac, hbc.symm, hac.symm, Equiv.swap_apply_of_ne_of_ne]
    · by_cases hkc : k = c
      · subst hkc
        simp [hab, hac, hbc.symm, hac.symm, Equiv.swap_apply_of_ne_of_ne]
      · simp [hka, hkb, hkc, Equiv.swap_apply_of_ne_of_ne]

private lemma adjSwap_comm {n : ℕ} (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    adjSwap i * adjSwap j = adjSwap j * adjSwap i := by
  let a : Fin n := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
  let b : Fin n := ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
  let c : Fin n := ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩
  let d : Fin n := ⟨j.val + 1, Nat.succ_lt_of_lt_pred j.isLt⟩
  have hac : a ≠ c := by intro e; have := congrArg Fin.val e; dsimp [a, c] at this; omega
  have had : a ≠ d := by intro e; have := congrArg Fin.val e; dsimp [a, d] at this; omega
  have hbc : b ≠ c := by intro e; have := congrArg Fin.val e; dsimp [b, c] at this; omega
  have hbd : b ≠ d := by intro e; have := congrArg Fin.val e; dsimp [b, d] at this; omega
  change Equiv.swap a b * Equiv.swap c d = Equiv.swap c d * Equiv.swap a b
  ext k
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hka : k = a
  · subst hka
    simp [hac, had, hbc, hbd, Equiv.swap_apply_of_ne_of_ne]
  · by_cases hkb : k = b
    · subst hkb
      simp [hac, had, hbc, hbd, Equiv.swap_apply_of_ne_of_ne]
    · by_cases hkc : k = c
      · subst hkc
        simp [hac.symm, had.symm, hbc.symm, hbd.symm, Equiv.swap_apply_of_ne_of_ne]
      · by_cases hkd : k = d
        · subst hkd
          simp [hac.symm, had.symm, hbc.symm, hbd.symm, Equiv.swap_apply_of_ne_of_ne]
        · simp [hka, hkb, hkc, hkd, Equiv.swap_apply_of_ne_of_ne]

private noncomputable def braidPermHom (n : ℕ) : BraidGroup n →* Equiv.Perm (Fin n) :=
  PresentedGroup.toGroup (f := fun i : Fin (n - 1) => adjSwap i) (by
    intro r hr
    rcases hr with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
    · simp [adjSwap_braid i j hij]
    · simp [adjSwap_comm i j hij])

private lemma braidPermHom_braidOf {n : ℕ} (w : BraidWord n) :
    braidPermHom n (braidOf w) = wordPerm w := by
  induction w with
  | nil => simp [braidOf, wordPerm]
  | cons x xs ih =>
    rcases x with ⟨i, b⟩
    cases b
    · change braidPermHom n ((sigma i)⁻¹ * braidOf xs) = adjSwap i * wordPerm xs
      rw [map_mul, map_inv, ih]
      have h1 : braidPermHom n (sigma i) = adjSwap i := by simp [braidPermHom, sigma]
      rw [h1]
      exact congrArg (· * wordPerm xs) (Equiv.swap_inv _ _)
    · change braidPermHom n (sigma i * braidOf xs) = adjSwap i * wordPerm xs
      rw [map_mul, ih]
      have h1 : braidPermHom n (sigma i) = adjSwap i := by simp [braidPermHom, sigma]
      rw [h1]

private lemma sigma0_ne_sigma1_B3 :
    (sigma ⟨0, Nat.zero_lt_two⟩ : BraidGroup 3) ≠ sigma ⟨1, Nat.one_lt_two⟩ := by
  intro h
  have hp := congrArg (fun β => braidPermHom 3 β 0) h
  simp [sigma, braidPermHom, adjSwap] at hp
  exact absurd hp (by decide)

private lemma sigma0_not_mem_center_B3 :
    (sigma ⟨0, Nat.zero_lt_two⟩ : BraidGroup 3) ∉ Subgroup.center (BraidGroup 3) := by
  intro hmem
  have hcomm := Subgroup.mem_center_iff.mp hmem (sigma ⟨1, Nat.one_lt_two⟩)
  have hp := congrArg (fun β => braidPermHom 3 β 0) hcomm
  simp [sigma, braidPermHom, adjSwap] at hp
  exact absurd hp (by decide)

private lemma orientedAmbientIsotopic_refl (K : Circle → S3) : OrientedAmbientIsotopic K K :=
  ⟨fun _ => Homeomorph.refl S3, Homeomorph.refl Circle, continuous_snd, continuous_snd, rfl,
    ⟨fun _ => Homeomorph.refl Circle, continuous_snd, continuous_snd, rfl, rfl⟩, fun _ => rfl⟩

private lemma isSingleCycle_one_fin1 : IsSingleCycle (1 : Equiv.Perm (Fin 1)) :=
  ⟨le_rfl, fun i j => ⟨0, by simp [Subsingleton.elim i j]⟩⟩

private lemma isOrientedKnot_unknot : IsOrientedKnot unknot :=
  ⟨1, [], by simpa [wordPerm] using isSingleCycle_one_fin1, orientedAmbientIsotopic_refl unknot⟩

private lemma braidIndex_unknot_eq_one : braidIndex unknot = 1 := by
  apply le_antisymm
  · exact Nat.sInf_le ⟨[], by simpa [wordPerm] using isSingleCycle_one_fin1,
      orientedAmbientIsotopic_refl unknot⟩
  · apply le_csInf
    · exact ⟨1, [], by simpa [wordPerm] using isSingleCycle_one_fin1,
        orientedAmbientIsotopic_refl unknot⟩
    · rintro n ⟨w, hcyc, _⟩
      exact hcyc.1

/-- Trivial one-element finite group for witnesses and tests. -/
def trivGroup : FiniteGroup := ⟨PUnit, inferInstance, inferInstance⟩

/-- Finite biproducts instance on `FGModuleCat.{0} ℂ`. -/
noncomputable instance fgModHasFiniteBiproducts :
    Limits.HasFiniteBiproducts (FGModuleCat.{0} ℂ) :=
  Limits.HasFiniteBiproducts.of_hasFiniteProducts

/-- Symmetric braiding on `FGModuleCat.{0} ℂ`. -/
@[instance_reducible] noncomputable def vecBraided : BraidedCategory (FGModuleCat.{0} ℂ) where
  braiding X Y := (TensorProduct.comm ℂ X Y).toFGModuleCatIso
  braiding_naturality_right X {Y Z} f := by
    apply FGModuleCat.hom_ext; apply TensorProduct.ext'; intro x y; rfl
  braiding_naturality_left {X Y} f Z := by
    apply FGModuleCat.hom_ext; apply TensorProduct.ext'; intro x y; rfl
  hexagon_forward X Y Z := by
    apply FGModuleCat.hom_ext
    apply TensorProduct.ext'; intro xy z
    induction xy using TensorProduct.inductionOn with
    | tmul x y => rfl
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  hexagon_reverse X Y Z := by
    apply FGModuleCat.hom_ext
    apply TensorProduct.ext'; intro x yz
    induction yz using TensorProduct.inductionOn with
    | tmul y z => rfl
    | add a b ha hb => simp only [TensorProduct.tmul_add, map_add, ha, hb]

/-- Trivial ribbon fusion category `Vec_ℂ` built from `FGModuleCat.{0} ℂ`. -/
noncomputable abbrev vecRFC : RibbonFusionCategory where
  Obj := FGModuleCat.{0} ℂ
  cat := inferInstance
  preadd := inferInstance
  lin := inferInstance
  finHom := fun X Y => inferInstance
  biprod := fgModHasFiniteBiproducts
  mon := inferInstance
  monPreadd := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro X Y Z; apply FGModuleCat.hom_ext; apply TensorProduct.ext'; intro x y; simp
    · intro X Y Z; apply FGModuleCat.hom_ext; apply TensorProduct.ext'; intro x y; simp
    · intro X Y Z f g; apply FGModuleCat.hom_ext; apply TensorProduct.ext'; intro x y; simp
    · intro X Y Z f g; apply FGModuleCat.hom_ext; apply TensorProduct.ext'; intro x y; simp
  monLin := by
    refine ⟨?_, ?_⟩
    · intro X Y Z r f; apply FGModuleCat.hom_ext; apply TensorProduct.ext'; intro x y; simp
    · intro X Y Z r f; apply FGModuleCat.hom_ext; apply TensorProduct.ext'; intro x y; simp
  braided := vecBraided
  rigid := inferInstance
  twist := fun X => Iso.refl X
  twist_natural := fun f => by simp
  twist_unit := rfl
  twist_tensor := fun X Y => by
    apply FGModuleCat.hom_ext; apply TensorProduct.ext'; intro x y
    rfl
  twist_dual := fun X => by simp
  SimpleIdx := PUnit.{1}
  finSimple := inferInstance
  simpleObj := fun _ => 𝟙_ (FGModuleCat.{0} ℂ)
  unitIdx := PUnit.unit
  unitIso := Iso.refl _
  dualIdx := fun _ => PUnit.unit
  dualIso := fun _ =>
    let e : Module.Dual ℂ ℂ ≃ₗ[ℂ] ℂ :=
      { toFun := fun f => f (1 : ℂ)
        invFun := fun c => c • LinearMap.id
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun f => by
          apply LinearMap.ext; intro x
          change f (1 : ℂ) * x = f x
          rw [mul_comm, ← smul_eq_mul, ← f.map_smul, smul_eq_mul, mul_one]
        right_inv := fun c => by change c * (1 : ℂ) = c; exact mul_one c }
    LinearEquiv.toFGModuleCatIso e
  schur := fun i j => by
    have hij : i = j := Subsingleton.elim i j
    simp only [hij, ↓reduceIte]
    let e : (𝟙_ (FGModuleCat.{0} ℂ) ⟶ 𝟙_ (FGModuleCat.{0} ℂ)) ≃ₗ[ℂ] ℂ :=
      { toFun := fun f => (f.hom.hom : ℂ →ₗ[ℂ] ℂ) (1 : ℂ)
        invFun := fun c => FGModuleCat.ofHom (c • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun f => by
          apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
          let x' : ℂ := x
          let g : ℂ →ₗ[ℂ] ℂ := f.hom.hom
          have hsmul : g (x' • (1 : ℂ)) = x' • g (1 : ℂ) := g.map_smul x' (1 : ℂ)
          simp only [smul_eq_mul, mul_one] at hsmul
          change g (1 : ℂ) * x' = g x'
          rw [mul_comm, ← hsmul]
        right_inv := fun c => by change c * (1 : ℂ) = c; exact mul_one c }
    rw [e.finrank_eq, Module.finrank_self]
  semisimple := fun Y => by
    refine ⟨fun _ => Module.finrank ℂ Y, ⟨?_⟩⟩
    let d := Module.finrank ℂ Y
    let b := Module.finBasis ℂ Y
    let J : Type := Σ _ : PUnit.{1}, Fin d
    let F : J → FGModuleCat.{0} ℂ := fun _ => 𝟙_ (FGModuleCat.{0} ℂ)
    let bic : Limits.Bicone F :=
      { pt := Y
        π := fun p => FGModuleCat.ofHom (b.coord p.2)
        ι := fun p => FGModuleCat.ofHom (LinearMap.toSpanSingleton ℂ Y (b p.2))
        ι_π := fun p q => by
          apply FGModuleCat.hom_ext; apply LinearMap.ext; intro (c : ℂ)
          have h1 : p.1 = q.1 := Subsingleton.elim _ _
          by_cases hpq : p = q
          · subst hpq
            simp only [↓reduceDIte, eqToHom_refl, FGModuleCat.hom_hom_comp,
              FGModuleCat.hom_hom_id, LinearMap.comp_apply, LinearMap.id_apply]
            change (b.coord p.2) (c • b p.2) = c
            rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
              Finsupp.single_eq_same, smul_eq_mul, mul_one]
          · have h2 : p.2 ≠ q.2 := by
              intro h2; exact hpq (Sigma.ext h1 (heq_of_eq h2))
            simp only [hpq, ↓reduceDIte, FGModuleCat.hom_hom_comp, LinearMap.comp_apply]
            change (b.coord q.2) (c • b p.2) = (0 : ℂ)
            rw [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
              Finsupp.single_eq_of_ne h2.symm, smul_zero] }
    have htotal : ∑ p : J, bic.π p ≫ bic.ι p = 𝟙 bic.pt := by
      apply FGModuleCat.hom_ext; apply LinearMap.ext; intro y
      have hsum : ∀ (s : Finset J), (∑ p ∈ s, bic.π p ≫ bic.ι p).hom.hom y =
          ∑ p ∈ s, (bic.π p ≫ bic.ι p).hom.hom y := by
        intro s
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.sum_cons, Finset.sum_cons, ← ih]
          rfl
      rw [hsum Finset.univ, Fintype.sum_sigma, Finset.univ_unique, Finset.sum_singleton]
      change ∑ i : Fin d, (b.coord i y) • b i = y
      simpa only [Module.Basis.coord_apply] using b.sum_repr y
    exact Limits.biproduct.uniqueUpToIso F (Limits.isBilimitOfTotal bic htotal)

/-- Simple object pair `(Vec_ℂ, ℂ)` for witnesses and tests. -/
noncomputable def vecPair : RibbonPair := ⟨vecRFC, PUnit.unit⟩

/-! ## 0. Hypothesis-satisfiability witnesses for the five compared theorems -/

/-- Mathematical domain witness for `kernel_principle_A`: `n = 3`, `r = 1`, `N 0 = ⊤`, `β = 1`. -/
theorem kernel_principle_A_witness :
    ∃ (n : ℕ) (_ : 3 ≤ n) (r : ℕ) (N : Fin r → Subgroup (BraidGroup n))
      (_ : ∀ i, (N i).Normal) (_ : ∀ i, ¬ (N i ≤ Subgroup.center (BraidGroup n)))
      (_ : BraidGroup n), True :=
  ⟨3, le_rfl, 1, fun _ => ⊤, fun _ => inferInstance,
    fun _ h => sigma0_not_mem_center_B3 (h trivial), 1, trivial⟩

/-- Mathematical domain witness for `sharp_volume_dichotomy_B`: `Q = {i}`, `v = 0`, `R = {Vec_ℂ}`,
`F = {1}`, `b = 3`. -/
theorem sharp_volume_dichotomy_B_witness :
    ∃ (Q : Finset ℂ) (_ : ∀ q ∈ Q, IsRootOfUnity q ∧ q ≠ 1 ∧ q ≠ -1)
      (_v rR rF : ℕ) (_ : Fin rR → RibbonPair) (_ : Fin rF → FiniteGroup)
      (b : ℕ) (_ : 1 ≤ b), True := by
  refine ⟨{Complex.I}, ?_, 0, 1, 1, fun _ => vecPair, fun _ => trivGroup, 3, by decide, trivial⟩
  intro q hq
  rw [Finset.mem_singleton.mp hq]
  refine ⟨⟨4, by decide, by norm_num [Complex.I_sq]⟩, ?_, ?_⟩
  · intro h; have := congrArg Complex.im h; norm_num at this
  · intro h; have := congrArg Complex.im h; norm_num at this

/-- Mathematical domain witness for `positive_braid_witnesses_C`: `S = {1}`, `J = unknot`, `n = 3`. -/
theorem positive_braid_witnesses_C_witness :
    ∃ (S : Finset ℂ) (_ : ∀ z ∈ S, IsRootOfUnity z)
      (J : Circle → S3) (_ : IsOrientedKnot J) (n : ℕ) (_ : max 3 (braidIndex J) ≤ n)
      (_ : (-1 : ℂ) ∉ S ∨ (5 ≤ n ∧ Odd n) ∨ (n = 4 ∧ OrientedAmbientIsotopic J unknot)), True := by
  refine ⟨{1}, ?_, unknot, isOrientedKnot_unknot, 3, ?_, Or.inl ?_, trivial⟩
  · intro z hz; rw [Finset.mem_singleton.mp hz]; exact ⟨1, le_rfl, pow_one 1⟩
  · rw [braidIndex_unknot_eq_one]; decide
  · simp; norm_num

/-- Mathematical domain witness for `whole_alexander_dichotomy_D`: `b = 4`. -/
theorem whole_alexander_dichotomy_D_witness :
    ∃ (_b : ℕ), True :=
  ⟨4, trivial⟩

/-- Knot-in-fibre witness for `whole_alexander_dichotomy_D`: `b = 4`, `J = unknot`. -/
theorem whole_alexander_dichotomy_D_knot_witness :
    ∃ (b : ℕ) (J : Circle → S3) (_ : IsOrientedKnot J) (_ : braidIndex J ≤ b), True :=
  ⟨4, unknot, isOrientedKnot_unknot, by rw [braidIndex_unknot_eq_one]; decide, trivial⟩

/-- The conditions of the four parts of `braid_normal_subgroups_volume_dichotomy` can be met together: `n = 3`,
`N 0 = ⊤`, `β = 1`, `Q = S = ∅`, `v = 0`, empty families `R` and `F`, `J = unknot`, `b = 3`. -/
theorem braid_normal_subgroups_volume_dichotomy_witness :
    ∃ (n : ℕ) (_ : 3 ≤ n) (r : ℕ) (N : Fin r → Subgroup (BraidGroup n))
      (_ : ∀ i, (N i).Normal) (_ : ∀ i, ¬ (N i ≤ Subgroup.center (BraidGroup n))) (_ : BraidGroup n)
      (Q : Finset ℂ) (_ : ∀ q ∈ Q, IsRootOfUnity q ∧ q ≠ 1 ∧ q ≠ -1)
      (_v rR rF : ℕ) (_ : Fin rR → RibbonPair) (_ : Fin rF → FiniteGroup)
      (S : Finset ℂ) (_ : ∀ z ∈ S, IsRootOfUnity z) (J : Circle → S3) (_ : IsOrientedKnot J)
      (_ : max 3 (braidIndex J) ≤ n)
      (_ : (-1 : ℂ) ∉ S ∨ (5 ≤ n ∧ Odd n) ∨ (n = 4 ∧ OrientedAmbientIsotopic J unknot))
      (b : ℕ) (_ : 1 ≤ b), True :=
  ⟨3, le_rfl, 1, fun _ => ⊤, fun _ => inferInstance,
    fun _ h => sigma0_not_mem_center_B3 (h trivial), 1,
    ∅, fun _ h => False.elim (Finset.notMem_empty _ h), 0, 0, 0, Fin.elim0, Fin.elim0,
    ∅, fun _ h => False.elim (Finset.notMem_empty _ h), unknot, isOrientedKnot_unknot,
    by rw [braidIndex_unknot_eq_one]; decide, Or.inl (Finset.notMem_empty _), 3, by decide, trivial⟩

/-! ## 1. Tests of Section 1 definitions (Hyperbolic 3-space & cusps) -/

private lemma vOct_pos : 0 < vOct := by
  have hpi := Real.pi_pos
  have hint : IntervalIntegrable (fun t => Real.log 2 + Real.log (Real.sin t)) volume 0 (Real.pi / 4) :=
    intervalIntegrable_const.add intervalIntegrable_log_sin
  have hint2 : IntervalIntegrable (fun t => Real.log 2 + Real.log (Real.sin t)) volume (Real.pi / 4) (Real.pi / 2) :=
    intervalIntegrable_const.add intervalIntegrable_log_sin
  have heq : ∫ t in (0 : ℝ)..(Real.pi / 4), Real.log (2 * Real.sin t) =
      ∫ t in (0 : ℝ)..(Real.pi / 4), (Real.log 2 + Real.log (Real.sin t)) := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall fun t ht => ?_
    rw [Set.uIoc_of_le (by linarith)] at ht
    exact Real.log_mul two_ne_zero (Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])).ne'
  have hadd := intervalIntegral.integral_add_adjacent_intervals hint hint2
  have hzero : ∫ t in (0 : ℝ)..(Real.pi / 2), (Real.log 2 + Real.log (Real.sin t)) = 0 := by
    have ha := intervalIntegral.integral_add (μ := volume) (a := 0) (b := Real.pi / 2)
      (f := fun _ => Real.log 2) (g := fun t => Real.log (Real.sin t))
      intervalIntegrable_const intervalIntegrable_log_sin
    rw [ha, integral_log_sin_zero_pi_div_two, intervalIntegral.integral_const]
    simp only [smul_eq_mul]; ring
  have hpos : 0 < ∫ t in (Real.pi / 4)..(Real.pi / 2), (Real.log 2 + Real.log (Real.sin t)) := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on hint2 _ (by linarith)
    intro t ht
    have hs : 1 / 2 < Real.sin t := by
      rw [← Real.sin_pi_div_six]
      exact Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith) ht.2.le (by linarith [ht.1])
    rw [← Real.log_mul two_ne_zero (by linarith)]
    exact Real.log_pos (by linarith)
  unfold vOct; linarith

theorem vOct_pos_test : 0 < vOct := vOct_pos
theorem vOct_ne_zero : vOct ≠ 0 := vOct_pos.ne'

private abbrev h3Pt (t : ℝ) (h : 0 < t) : H3 := ⟨(0, t), h⟩

private lemma dist_h3Pt (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    hypDist (h3Pt a ha) (h3Pt b hb) = Real.arcosh (1 + (a - b) ^ 2 / (2 * a * b)) := by
  simp [hypDist]

theorem hypDist_self : hypDist ⟨(0, 1), one_pos⟩ ⟨(0, 1), one_pos⟩ = 0 := by
  simp [hypDist]

theorem hypDist_ne_zero : hypDist ⟨(0, 1), one_pos⟩ ⟨(0, 2), two_pos⟩ ≠ 0 := by
  have hlog : hypDist ⟨(0, 1), one_pos⟩ ⟨(0, 2), two_pos⟩ = Real.log 2 := by
    rw [dist_h3Pt 1 2 one_pos two_pos, Real.arcosh]
    have : √((1 + ((1 : ℝ) - 2) ^ 2 / (2 * 1 * 2)) ^ 2 - 1) = 3 / 4 := by
      rw [show (1 + ((1 : ℝ) - 2) ^ 2 / (2 * 1 * 2)) ^ 2 - 1 = (3 / 4) ^ 2 by norm_num]
      exact Real.sqrt_sq (by norm_num)
    rw [this]; norm_num
  rw [hlog]; exact (Real.log_pos one_lt_two).ne'

private lemma comap_singleton (p : H3) :
    ((volume : Measure (ℂ × ℝ)).comap Subtype.val) {p} = 0 := by
  rw [comap_subtype_coe_apply (measurableSet_lt measurable_const measurable_snd),
    Set.image_singleton, ← Prod.mk.eta (p := p.1), ← Set.singleton_prod_singleton,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]

private lemma hypVol_singleton (p : H3) : hypVol {p} = 0 :=
  withDensity_absolutelyContinuous _ _ (comap_singleton p)

theorem hypVol_empty : hypVol (∅ : Set H3) = 0 := by simp [hypVol]

theorem hypVol_univ_ne_zero : hypVol (Set.univ : Set H3) ≠ 0 := by
  intro h
  have hm : Measurable fun p : H3 => ENNReal.ofReal (1 / p.1.2 ^ 3) := by fun_prop
  rw [hypVol, withDensity_apply_eq_zero hm] at h
  have hs : {p : H3 | ENNReal.ofReal (1 / p.1.2 ^ 3) ≠ 0} ∩ Set.univ = Set.univ := by
    ext p
    have hp := p.2
    simp only [Set.inter_univ, Set.mem_univ, iff_true]
    show ENNReal.ofReal (1 / p.1.2 ^ 3) ≠ 0
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]
    positivity
  rw [hs, comap_subtype_coe_apply (measurableSet_lt measurable_const measurable_snd)] at h
  rw [Set.image_univ, Subtype.range_coe] at h
  have ho : IsOpen {p : ℂ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  exact (ho.measure_pos volume ⟨(0, 1), by simp⟩).ne' h

theorem isHypIsometry_one : IsHypIsometry 1 := fun _ _ => rfl

theorem not_isHypIsometry_swap :
    ¬ IsHypIsometry (Equiv.swap (⟨(0, 1), one_pos⟩ : H3) ⟨(0, 2), two_pos⟩) := by
  intro h
  have h4 : (0 : ℝ) < 4 := by norm_num
  have h1 : h3Pt 4 h4 ≠ h3Pt 1 one_pos := fun e => by
    have := congrArg (fun p : H3 => p.1.2) e; norm_num at this
  have h2 : h3Pt 4 h4 ≠ h3Pt 2 two_pos := fun e => by
    have := congrArg (fun p : H3 => p.1.2) e; norm_num at this
  have := h (h3Pt 1 one_pos) (h3Pt 4 h4)
  rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1 h2, dist_h3Pt, dist_h3Pt] at this
  have := Real.arcosh_injOn (by norm_num [Set.mem_Ici]) (by norm_num [Set.mem_Ici]) this
  norm_num at this

theorem isHyperbolicGroup_bot : IsHyperbolicGroup ⊥ := by
  refine ⟨fun g hg => by rw [Subgroup.mem_bot.mp hg]; exact isHypIsometry_one,
    fun g hg _ _ => Subgroup.mem_bot.mp hg, fun K _ => ?_⟩
  exact (Set.finite_singleton (1 : Equiv.Perm H3)).subset fun g hg => Subgroup.mem_bot.mp hg.1

theorem not_isHyperbolicGroup_top : ¬ IsHyperbolicGroup ⊤ := fun h =>
  not_isHypIsometry_swap (h.1 _ trivial)

theorem hasCovolume_top : HasCovolume ⊤ 0 := by
  refine ⟨{h3Pt 1 one_pos}, ⟨(measurableSet_singleton _).nullMeasurableSet, ?_, ?_⟩, ?_⟩
  · refine Filter.Eventually.of_forall fun x => ⟨⟨Equiv.swap x (h3Pt 1 one_pos), trivial⟩, ?_⟩
    show Equiv.swap x (h3Pt 1 one_pos) x ∈ _
    rw [Equiv.swap_apply_left]; rfl
  · intro g g' _
    refine measure_mono_null Set.inter_subset_left ?_
    show hypVol (g • {h3Pt 1 one_pos}) = 0
    rw [Set.smul_set_singleton]
    exact hypVol_singleton _
  · rw [hypVol_singleton, ENNReal.ofReal_zero]

theorem not_hasCovolume_bot : ¬ HasCovolume ⊥ 0 := by
  rintro ⟨F, hF, h0⟩
  rw [ENNReal.ofReal_zero] at h0
  apply hypVol_univ_ne_zero
  have hc : hypVol Fᶜ = 0 := by
    have := hF.ae_covers
    rw [ae_iff] at this
    refine measure_mono_null (fun x hx => ?_) this
    rintro ⟨g, hg⟩
    have : g = 1 := Subsingleton.elim _ _
    rw [this, one_smul] at hg
    exact hx hg
  rw [← Set.union_compl_self F]
  exact measure_union_null h0 hc

theorem hasHypVolume_witness (hPA : ThurstonPennerPseudoAnosov)
    (hHyp : ThurstonMappingTorusHyperbolic) :
    ∃ (f : {f : PuncturedSphere 3 ≃ₜ PuncturedSphere 3 // IsOrientPresFixInf f}) (v : ℝ),
      HasHypVolume (BraidMappingTorus f.1) v := by
  rcases hPA 3 le_rfl with ⟨g, hg⟩
  rcases Quot.exists_rep g with ⟨f, rfl⟩
  rcases hHyp 3 le_rfl f hg with ⟨v, hv⟩
  exact ⟨f, v, hv⟩

private lemma segment_compact :
    IsCompact {p : H3 | p.1.1 = 0 ∧ p.1.2 ∈ Set.Icc (1 : ℝ) 2} := by
  rw [Subtype.isCompact_iff]
  convert (isCompact_singleton (x := (0 : ℂ))).prod (isCompact_Icc (a := (1 : ℝ)) (b := 2)) using 1
  ext ⟨z, t⟩
  constructor
  · rintro ⟨p, hp, he⟩; rw [← he]; exact hp
  · rintro ⟨h1, h2⟩
    exact ⟨⟨(z, t), one_pos.trans_le h2.1⟩, ⟨h1, h2⟩, rfl⟩

theorem not_hasHypVolume_punit (v : ℝ) : ¬ HasHypVolume PUnit v := by
  rintro ⟨Γ, hΓ, -, ⟨e⟩⟩
  have hfin := hΓ.2.2 _ segment_compact
  have hex : ∀ t ∈ Set.Icc (1 : ℝ) 2, ∃ g ∈ Γ, ∀ ht : 0 < t, g (h3Pt 1 one_pos) = h3Pt t ht := by
    intro t ht
    have h0 : 0 < t := one_pos.trans_le ht.1
    have hq : (Quotient.mk (MulAction.orbitRel Γ H3) (h3Pt t h0)) = Quotient.mk _ (h3Pt 1 one_pos) :=
      e.symm.injective (Subsingleton.elim _ _)
    obtain ⟨g, hg⟩ := Quotient.exact hq
    exact ⟨g.1, g.2, fun _ => hg⟩
  choose! g hgΓ hg using hex
  have hinj : Set.InjOn g (Set.Icc (1 : ℝ) 2) := by
    intro a ha b hb hab
    have h1 := hg a ha (one_pos.trans_le ha.1)
    rw [hab, hg b hb (one_pos.trans_le hb.1)] at h1
    exact (congrArg (fun p : H3 => p.1.2) h1).symm
  refine Set.Icc_infinite (one_lt_two (α := ℝ)) (Set.Finite.of_finite_image (hfin.subset ?_) hinj)
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨hgΓ t ht, h3Pt t (one_pos.trans_le ht.1),
    ⟨h3Pt 1 one_pos, ⟨rfl, by norm_num⟩, hg t ht _⟩, ⟨rfl, ht⟩⟩

theorem isHyperbolic_witness (hPA : ThurstonPennerPseudoAnosov)
    (hHyp : ThurstonMappingTorusHyperbolic) :
    ∃ f : {f : PuncturedSphere 3 ≃ₜ PuncturedSphere 3 // IsOrientPresFixInf f},
      IsHyperbolic (BraidMappingTorus f.1) := by
  rcases hasHypVolume_witness hPA hHyp with ⟨f, v, hv⟩
  exact ⟨f, v, hv⟩

theorem not_isHyperbolic_punit : ¬ IsHyperbolic PUnit := fun ⟨v, hv⟩ => not_hasHypVolume_punit v hv

theorem vol_punit : vol PUnit = 0 := by
  have hempty : {v : ℝ | HasHypVolume PUnit v} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr not_hasHypVolume_punit
  simp [vol, hempty]

theorem vol_punit_ne_one : vol PUnit ≠ 1 := by rw [vol_punit]; norm_num

theorem hypTrans_zero : hypTrans 0 = 1 := by ext p <;> simp [hypTrans]

theorem hypTrans_one_ne_one : hypTrans 1 ≠ 1 := by
  intro h
  have := congrArg (fun g : Equiv.Perm H3 => (g ⟨(0, 1), one_pos⟩).1.1) h
  simp [hypTrans] at this

/-- Gaussian integer translation subgroup acting on `H³`. -/
def gaussLatticeGroup : Subgroup (Equiv.Perm H3) where
  carrier := {g | ∃ a b : ℤ, g = hypTrans ((a : ℂ) * 1 + (b : ℂ) * Complex.I)}
  mul_mem' := by
    rintro _ _ ⟨a₁, b₁, rfl⟩ ⟨a₂, b₂, rfl⟩
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩
    ext p
    · simp [hypTrans]; ring
    · rfl
  one_mem' := ⟨0, 0, by simp [hypTrans_zero]⟩
  inv_mem' := by
    rintro _ ⟨a, b, rfl⟩
    refine ⟨-a, -b, ?_⟩
    ext p
    · simp [hypTrans]; ring
    · rfl

theorem isEmbeddedHoroball_gauss : IsEmbeddedHoroball gaussLatticeGroup 1 Complex.I 1 := by
  refine ⟨one_pos, one_ne_zero, by norm_num, fun a b => ⟨a, b, rfl⟩, ?_⟩
  intro γ ⟨a, b, hγ⟩ hne
  exact False.elim (hne a b hγ)

theorem not_isEmbeddedHoroball_bot : ¬ IsEmbeddedHoroball ⊥ 1 Complex.I 1 := by
  intro h
  have h1 := h.2.2.2.1 1 0
  rw [Subgroup.mem_bot] at h1
  simp at h1
  exact hypTrans_one_ne_one h1

theorem cuspArea_unit : cuspArea 1 Complex.I 1 = 1 := by simp [cuspArea]
theorem cuspArea_unit_ne_zero : cuspArea 1 Complex.I 1 ≠ 0 := by rw [cuspArea_unit]; norm_num
theorem cuspSlopeLen_unit : cuspSlopeLen 1 1 = 1 := by simp [cuspSlopeLen]
theorem cuspSlopeLen_unit_ne_zero : cuspSlopeLen 1 1 ≠ 0 := by rw [cuspSlopeLen_unit]; norm_num
theorem cuspHeight_unit : cuspHeight 1 Complex.I 1 = 1 := by simp [cuspHeight, cuspArea, cuspSlopeLen]
theorem cuspHeight_unit_ne_zero : cuspHeight 1 Complex.I 1 ≠ 0 := by rw [cuspHeight_unit]; norm_num

/-! ## 2. Tests of Section 2 definitions (Braids, closed braids, knots, genus, unknotting) -/

theorem mem_braidRels_test :
    FreeGroup.of (⟨0, Nat.zero_lt_two⟩ : Fin (3 - 1)) * FreeGroup.of ⟨1, Nat.one_lt_two⟩ *
      FreeGroup.of ⟨0, Nat.zero_lt_two⟩ *
      (FreeGroup.of ⟨1, Nat.one_lt_two⟩ * FreeGroup.of ⟨0, Nat.zero_lt_two⟩ *
        FreeGroup.of ⟨1, Nat.one_lt_two⟩)⁻¹ ∈ braidRels 3 :=
  Or.inl ⟨⟨0, Nat.zero_lt_two⟩, ⟨1, Nat.one_lt_two⟩, rfl, rfl⟩

theorem not_mem_braidRels_test :
    FreeGroup.of (⟨0, Nat.zero_lt_two⟩ : Fin (3 - 1)) ∉ braidRels 3 := by
  intro h
  have h1 : FreeGroup.lift (fun _ : Fin (3 - 1) => Multiplicative.ofAdd (1 : ℤ))
      (FreeGroup.of (⟨0, Nat.zero_lt_two⟩ : Fin (3 - 1))) = 1 := by
    rcases h with ⟨i, j, _, heq⟩ | ⟨i, j, _, heq⟩ <;> rw [heq] <;> simp
  simp at h1

theorem sigma_braid_rel :
    (sigma ⟨0, Nat.zero_lt_two⟩ : BraidGroup 3) * sigma ⟨1, Nat.one_lt_two⟩ *
      sigma ⟨0, Nat.zero_lt_two⟩ =
    sigma ⟨1, Nat.one_lt_two⟩ * sigma ⟨0, Nat.zero_lt_two⟩ * sigma ⟨1, Nat.one_lt_two⟩ := by
  have hmem : FreeGroup.of (⟨0, Nat.zero_lt_two⟩ : Fin (3 - 1)) * FreeGroup.of ⟨1, Nat.one_lt_two⟩ *
      FreeGroup.of ⟨0, Nat.zero_lt_two⟩ *
      (FreeGroup.of ⟨1, Nat.one_lt_two⟩ * FreeGroup.of ⟨0, Nat.zero_lt_two⟩ *
        FreeGroup.of ⟨1, Nat.one_lt_two⟩)⁻¹ ∈ braidRels 3 := mem_braidRels_test
  have h1 : (PresentedGroup.mk (braidRels 3) _) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)
  simp only [map_mul, map_inv] at h1
  exact mul_inv_eq_one.mp h1

theorem sigma_ne_test : (sigma ⟨0, Nat.zero_lt_two⟩ : BraidGroup 3) ≠ sigma ⟨1, Nat.one_lt_two⟩ :=
  sigma0_ne_sigma1_B3

/-- Adding a strand with one crossing to the trivial braid on one strand is a Markov move. -/
theorem markovMove_test : MarkovMove ⟨1, []⟩ ⟨2, [(⟨0, Nat.zero_lt_one⟩, true)]⟩ :=
  Or.inr (Or.inr ⟨1, le_rfl, [], true, rfl, rfl⟩)

/-- On a fixed number of strands a Markov move keeps the exponent sum, so `1` and `σ₁` in `B₂` are not joined by one. -/
theorem not_markovMove_test : ¬ MarkovMove ⟨2, []⟩ ⟨2, [(⟨0, Nat.zero_lt_one⟩, true)]⟩ := by
  rintro (⟨n, w₁, w₂, hb, h₁, h₂⟩ | ⟨n, u, w, h₁, h₂⟩ | ⟨n, hn, w, ε, h₁, h₂⟩)
  · cases h₁; cases h₂
    have h := congrArg (expSumHom 2) hb
    rw [expSumHom_braidOf, expSumHom_braidOf] at h
    exact absurd (Multiplicative.ofAdd.injective h) (by decide)
  · obtain ⟨rfl, h₁⟩ := Sigma.mk.inj_iff.mp h₁
    obtain ⟨-, h₂⟩ := Sigma.mk.inj_iff.mp h₂
    have h₁ := congrArg List.length (eq_of_heq h₁)
    have h₂ := congrArg List.length (eq_of_heq h₂)
    simp only [List.length_append, List.length_cons, List.length_nil] at h₁ h₂
    omega
  · have h₁ := congrArg Sigma.fst h₁
    have h₂ := congrArg Sigma.fst h₂
    simp only at h₁ h₂
    omega

theorem braidOf_nil : braidOf ([] : BraidWord 3) = 1 := rfl

theorem braidOf_singleton_ne_one : braidOf ([(⟨0, Nat.zero_lt_two⟩, true)] : BraidWord 3) ≠ 1 := by
  intro h
  have h1 := congrArg (expSumHom 3) h
  rw [expSumHom_braidOf] at h1
  simp [wordExpSum] at h1

theorem wordLength_one : wordLength (1 : BraidGroup 3) = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨[], rfl, rfl⟩)

theorem wordLength_sigma_ne_zero : wordLength (sigma ⟨0, Nat.zero_lt_two⟩ : BraidGroup 3) ≠ 0 := by
  intro h
  have hmem := Nat.sInf_mem (s := {k : ℕ | ∃ w : BraidWord 3, braidOf w = sigma ⟨0, Nat.zero_lt_two⟩ ∧ w.length = k})
    ⟨1, [(⟨0, Nat.zero_lt_two⟩, true)], by simp [braidOf], rfl⟩
  rw [show sInf {k : ℕ | ∃ w : BraidWord 3, braidOf w = sigma ⟨0, Nat.zero_lt_two⟩ ∧ w.length = k} = 0 from h] at hmem
  rcases hmem with ⟨w, hw, hlen⟩
  rw [List.length_eq_zero_iff] at hlen
  subst hlen
  exact braidOf_singleton_ne_one (by simpa [braidOf] using hw.symm)

theorem wordExpSum_nil : wordExpSum ([] : BraidWord 3) = 0 := rfl
theorem wordExpSum_singleton_ne_zero : wordExpSum ([(⟨0, Nat.zero_lt_two⟩, true)] : BraidWord 3) ≠ 0 := by
  decide

theorem hasExpSum_one : HasExpSum (1 : BraidGroup 3) 0 := ⟨[], rfl, rfl⟩

theorem not_hasExpSum_one_one : ¬ HasExpSum (1 : BraidGroup 3) 1 := by
  rintro ⟨w, hw, he⟩
  have h1 := congrArg (expSumHom 3) hw
  rw [expSumHom_braidOf, map_one, he] at h1
  simp at h1

theorem adjSwap_apply_zero : adjSwap (n := 3) ⟨0, Nat.zero_lt_two⟩ 0 = 1 := by decide
theorem adjSwap_ne_one : adjSwap (n := 3) ⟨0, Nat.zero_lt_two⟩ ≠ 1 := by decide

theorem wordPerm_nil : wordPerm ([] : BraidWord 3) = 1 := rfl
theorem wordPerm_singleton_ne_one : wordPerm ([(⟨0, Nat.zero_lt_two⟩, true)] : BraidWord 3) ≠ 1 := by
  decide

theorem isPureBraid_one : IsPureBraid (1 : BraidGroup 3) := ⟨[], rfl, rfl⟩

theorem not_isPureBraid_sigma : ¬ IsPureBraid (sigma ⟨0, Nat.zero_lt_two⟩ : BraidGroup 3) := by
  rintro ⟨w, hw, hp⟩
  have h1 := congrArg (braidPermHom 3) hw
  rw [braidPermHom_braidOf, hp] at h1
  exact adjSwap_ne_one (by simpa [sigma, braidPermHom] using h1.symm)

theorem fullTwist_one : fullTwist 1 = 1 := by simp [fullTwist]

theorem fullTwist_two_ne_one : fullTwist 2 ≠ 1 := by
  intro h
  have h1 := congrArg (expSumHom 2) h
  have hft : fullTwist 2 = sigma ⟨0, Nat.zero_lt_one⟩ * sigma ⟨0, Nat.zero_lt_one⟩ := by
    simp [fullTwist, List.finRange_succ, pow_two]
  rw [hft, map_mul, map_one] at h1
  have hs : expSumHom 2 (sigma ⟨0, Nat.zero_lt_one⟩) = Multiplicative.ofAdd (1 : ℤ) := by
    simp [expSumHom, sigma]
  rw [hs, ← ofAdd_add] at h1
  simp at h1

theorem isPositiveWord_nil : IsPositiveWord ([] : BraidWord 2) := fun _ h => False.elim (List.not_mem_nil h)
theorem not_isPositiveWord_neg : ¬ IsPositiveWord ([(⟨0, Nat.zero_lt_one⟩, false)] : BraidWord 2) := by
  intro h; have := h (⟨0, Nat.zero_lt_one⟩, false) (by simp); simp at this

theorem torusBraid2_one : torusBraid2 1 = [(⟨0, Nat.zero_lt_one⟩, true)] := rfl
theorem torusBraid2_one_ne_nil : torusBraid2 1 ≠ [] := by decide

theorem isSingleCycle_fin1 : IsSingleCycle (1 : Equiv.Perm (Fin 1)) := isSingleCycle_one_fin1

theorem not_isSingleCycle_fin2_one : ¬ IsSingleCycle (1 : Equiv.Perm (Fin 2)) := by
  rintro ⟨_, h⟩
  rcases h 0 1 with ⟨k, hk⟩
  simp at hk

theorem mem_strandPoints_nil : (0 : ℂ) ∈ strandPoints ([] : BraidWord 1) 0 :=
  ⟨⟨0, one_pos⟩, by simp⟩
theorem not_mem_strandPoints_nil : (1 : ℂ) ∉ strandPoints ([] : BraidWord 1) 0 := by
  rintro ⟨j, hj⟩; fin_cases j; simp at hj

theorem mem_closedBraid_nil : toS3 0 0 ∈ closedBraid ([] : BraidWord 1) :=
  ⟨0, ⟨le_rfl, zero_le_one⟩, 0, mem_strandPoints_nil, 1, one_pos, by simp [toS3], by simp [toS3]⟩

theorem not_mem_closedBraid_axis :
    (⟨(1, 0), by norm_num⟩ : S3) ∉ closedBraid ([] : BraidWord 1) := by
  rintro ⟨t, _, _, _, r, hr, _, h2⟩
  have hne : (r : ℂ) * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.exp_ne_zero _)
  exact hne h2.symm

theorem mem_braidAxis_test : (⟨(1, 0), by norm_num⟩ : S3) ∈ braidAxis := rfl
theorem not_mem_braidAxis_test : toS3 0 0 ∉ braidAxis := by simp [braidAxis, toS3]

theorem stepPos_swap : stepPos (n := 2) (⟨0, Nat.zero_lt_one⟩, true) 0 = 1 := by decide
theorem stepPos_ne_self : stepPos (n := 2) (⟨0, Nat.zero_lt_one⟩, true) 0 ≠ 0 := by decide

theorem strandAt_nil : strandAt ([] : BraidWord 1) 0 0 = 0 := by simp [strandAt]
theorem strandAt_nil_ne_one : strandAt ([] : BraidWord 1) 0 0 ≠ 1 := by simp [strandAt]

theorem toS3_zero_zero : (toS3 0 0).1 = (0, 1) := by simp [toS3]
theorem toS3_ne_test : toS3 0 0 ≠ toS3 1 0 := by
  intro h
  have h1 := congrArg (fun p : S3 => p.1.1) h
  simp only [toS3, mul_zero, mul_one] at h1
  have hpos : (0 : ℝ) < (Real.sqrt (‖(1 : ℂ)‖ ^ 2 + 1))⁻¹ := by positivity
  exact hpos.ne' (Complex.ofReal_eq_zero.mp h1.symm)

theorem circleParam_one : circleParam 1 = 0 := by simp [circleParam]
theorem circleParam_neg_one_ne_zero : circleParam (-1 : Circle) ≠ 0 := by
  have hpi := Real.pi_pos
  simp only [circleParam, Circle.coe_neg, Circle.coe_one, Complex.arg_neg_one, hpi.le, ↓reduceIte]
  exact (div_pos hpi (by positivity)).ne'

theorem unitCirclePoint_zero : unitCirclePoint 0 = 1 := by ext; simp [unitCirclePoint]
theorem unitCirclePoint_half_ne_one :
    unitCirclePoint ⟨1 / 2, by norm_num, by norm_num⟩ ≠ 1 := by
  intro h
  have h1 := congrArg Subtype.val h
  simp only [unitCirclePoint, Circle.coe_one] at h1
  have h2 : ((2 * Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
    push_cast; ring
  rw [h2, Complex.exp_pi_mul_I] at h1
  norm_num at h1

theorem closedBraidKnotMap_nil_one : closedBraidKnotMap ([] : BraidWord 1) 1 = toS3 0 0 := by
  simp [closedBraidKnotMap, circleParam_one, strandAt]

theorem closedBraidKnotMap_nil_neg_one_ne :
    closedBraidKnotMap ([] : BraidWord 1) (-1 : Circle) ≠ toS3 0 0 := by
  have hpi := Real.pi_pos
  have hcp : circleParam (-1 : Circle) = 1 / 2 := by
    simp only [circleParam, Circle.coe_neg, Circle.coe_one, Complex.arg_neg_one, hpi.le, ↓reduceIte]
    field_simp
  intro h
  have h2 := congrArg (fun p : S3 => p.1.2) h
  simp only [closedBraidKnotMap, Nat.zero_lt_one, ↓reduceDIte, hcp, Nat.cast_one, mul_one] at h2
  have hfl : ⌊(1 / 2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
  rw [hfl] at h2
  simp only [Nat.cast_zero, sub_zero, strandAt, toS3, norm_zero, sq, zero_mul, zero_add,
    Real.sqrt_one, inv_one, Complex.ofReal_one, one_mul, mul_zero, Complex.ofReal_zero,
    Complex.exp_zero] at h2
  have h3 : ((2 * Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
    push_cast; ring
  rw [h3, Complex.exp_pi_mul_I] at h2
  norm_num at h2

theorem unknot_one : unknot 1 = toS3 0 0 := closedBraidKnotMap_nil_one
theorem unknot_neg_one_ne : unknot (-1 : Circle) ≠ toS3 0 0 := closedBraidKnotMap_nil_neg_one_ne

theorem isOrientPresCircle_refl : IsOrientPresCircle (Homeomorph.refl Circle) :=
  ⟨fun _ => Homeomorph.refl Circle, continuous_snd, continuous_snd, rfl, rfl⟩

/-- Complex conjugation on `S¹`, reversing orientation. -/
def conjCircle : Circle ≃ₜ Circle where
  toFun z := ⟨starRingEnd ℂ (z : ℂ), by
    show starRingEnd ℂ (z : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_conj]
    exact Circle.norm_coe z⟩
  invFun z := ⟨starRingEnd ℂ (z : ℂ), by
    show starRingEnd ℂ (z : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_conj]
    exact Circle.norm_coe z⟩
  left_inv z := by apply Subtype.ext; simp
  right_inv z := by apply Subtype.ext; simp
  continuous_toFun := Continuous.subtype_mk (Complex.continuous_conj.comp continuous_subtype_val) (fun z => by
    show starRingEnd ℂ (z : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_conj]
    exact Circle.norm_coe z)
  continuous_invFun := Continuous.subtype_mk (Complex.continuous_conj.comp continuous_subtype_val) (fun z => by
    show starRingEnd ℂ (z : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, Complex.norm_conj]
    exact Circle.norm_coe z)

theorem not_isOrientPresCircle_conj : ¬ IsOrientPresCircle conjCircle := by
  rintro ⟨H, hHcont, _, hH0, hH1⟩
  let e : AddCircle (1 : ℝ) ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  let f : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ)) := ContinuousMap.id _
  let g : C(AddCircle (1 : ℝ), AddCircle (1 : ℝ)) := ⟨fun x => -x, continuous_neg⟩
  have he_neg : ∀ x : AddCircle (1 : ℝ), e (-x) = conjCircle (e x) := by
    intro x
    apply Subtype.ext
    change ((AddCircle.homeomorphCircle one_ne_zero (-x) : Circle) : ℂ) =
      starRingEnd ℂ ((AddCircle.homeomorphCircle one_ne_zero x : Circle) : ℂ)
    rw [AddCircle.homeomorphCircle_apply, AddCircle.homeomorphCircle_apply,
      AddCircle.toCircle_neg, Circle.coe_inv_eq_conj]
  let homFG : ContinuousMap.Homotopy f g :=
    { toFun := fun p => e.symm (H p.1 (e p.2))
      continuous_toFun :=
        e.symm.continuous.comp (hHcont.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
      map_zero_left := fun x => by simp [f, hH0]
      map_one_left := fun x => by
        simp only [g, ContinuousMap.coe_mk, hH1]
        rw [← he_neg x, Homeomorph.symm_apply_apply] }
  let α : (FundamentalGroupoid.map f).obj (FundamentalGroupoid.mk (0 : AddCircle (1 : ℝ))) ⟶
      (FundamentalGroupoid.map g).obj (FundamentalGroupoid.mk (0 : AddCircle (1 : ℝ))) :=
    (FundamentalGroupoidFunctor.homotopicMapsNatIso homFG).app (FundamentalGroupoid.mk (0 : AddCircle (1 : ℝ)))
  let eIso : (FundamentalGroupoid.map g).obj (FundamentalGroupoid.mk (0 : AddCircle (1 : ℝ))) ≅
      FundamentalGroupoid.mk (0 : AddCircle (1 : ℝ)) :=
    eqToIso (congrArg FundamentalGroupoid.mk (neg_zero : g 0 = 0))
  let loop1 : FundamentalGroup (AddCircle (1 : ℝ)) 0 :=
    FundamentalGroup.fromPath ⟦AddCircle.zsmulLoop 1 0 1⟧
  have hnat : (FundamentalGroupoid.map f).map loop1.asHom ≫ α =
      α ≫ (FundamentalGroupoid.map g).map loop1.asHom :=
    (FundamentalGroupoidFunctor.homotopicMapsNatIso homFG).naturality loop1.asHom
  have hconj : loop1.asHom ≫ (α ≫ eIso.hom) =
      (α ≫ eIso.hom) ≫ (FundamentalGroup.mapOfEq g (neg_zero : g 0 = 0) loop1).asHom := by
    have hgmap : (FundamentalGroup.mapOfEq g (neg_zero : g 0 = 0) loop1).asHom =
        eIso.inv ≫ (FundamentalGroupoid.map g).map loop1.asHom ≫ eIso.hom := rfl
    have h2 : eIso.hom ≫ (FundamentalGroup.mapOfEq g (neg_zero : g 0 = 0) loop1).asHom =
        (FundamentalGroupoid.map g).map loop1.asHom ≫ eIso.hom := by
      rw [hgmap, ← Category.assoc, eIso.hom_inv_id, Category.id_comp]
    have h1 : ((FundamentalGroupoid.map f).map loop1.asHom ≫ α) ≫ eIso.hom =
        (α ≫ (FundamentalGroupoid.map g).map loop1.asHom) ≫ eIso.hom :=
      congrArg (· ≫ eIso.hom) hnat
    change (FundamentalGroupoid.map f).map loop1.asHom ≫ (α ≫ eIso.hom) = _
    rw [← Category.assoc, h1, Category.assoc, ← h2, ← Category.assoc]
  let β : FundamentalGroup (AddCircle (1 : ℝ)) 0 := FundamentalGroup.fromArrow (α ≫ eIso.hom)
  have hfg : β * loop1 =
      FundamentalGroup.mapOfEq g (neg_zero : g 0 = 0) loop1 * β :=
    congrArg FundamentalGroup.fromArrow hconj
  have hloopg : FundamentalGroup.mapOfEq g (neg_zero : g 0 = 0) loop1 =
      FundamentalGroup.fromPath ⟦AddCircle.zsmulLoop 1 0 (-1)⟧ := by
    rw [FundamentalGroup.mapOfEq_apply]
    apply congrArg FundamentalGroup.fromPath
    have hpath : ((AddCircle.zsmulLoop 1 0 1).map continuous_neg).cast
        (neg_zero : g 0 = 0).symm (neg_zero : g 0 = 0).symm = AddCircle.zsmulLoop 1 0 (-1) := by
      ext t
      simp [AddCircle.zsmulLoop]
    rw [← hpath]
    rfl
  have hmul : ∀ a b : FundamentalGroup (AddCircle (1 : ℝ)) 0,
      AddCircle.windingNumber (a * b) = AddCircle.windingNumber a + AddCircle.windingNumber b := by
    intro a b
    simp [AddCircle.windingNumber, map_mul]
  have hw := congrArg (AddCircle.windingNumber (p := (1 : ℝ)) (x := (0 : AddCircle (1 : ℝ)))) hfg
  rw [hmul, hmul, hloopg] at hw
  have hpos1 : AddCircle.windingNumber (p := (1 : ℝ)) (x := (0 : ℝ))
      (FundamentalGroup.fromPath ⟦AddCircle.zsmulLoop 1 0 1⟧) = 1 :=
    AddCircle.windingNumber_zsmulLoop 0 1
  have hneg1 : AddCircle.windingNumber (p := (1 : ℝ)) (x := (0 : ℝ))
      (FundamentalGroup.fromPath ⟦AddCircle.zsmulLoop 1 0 (-1)⟧) = -1 :=
    AddCircle.windingNumber_zsmulLoop 0 (-1)
  have hpos1' : AddCircle.windingNumber (p := (1 : ℝ)) (x := (0 : AddCircle (1 : ℝ))) loop1 = 1 := hpos1
  have hneg1' : AddCircle.windingNumber (p := (1 : ℝ)) (x := (0 : AddCircle (1 : ℝ)))
      (FundamentalGroup.fromPath ⟦AddCircle.zsmulLoop 1 0 (-1)⟧) = -1 := hneg1
  omega

theorem orientedAmbientIsotopic_refl_test : OrientedAmbientIsotopic unknot unknot :=
  orientedAmbientIsotopic_refl unknot

private lemma closedBraidKnotMap_nonconst {n : ℕ} (w : BraidWord n) :
    ∃ z₁ z₂ : Circle, closedBraidKnotMap w z₁ ≠ closedBraidKnotMap w z₂ := by
  by_cases hn : 0 < n
  · refine ⟨1, unitCirclePoint ⟨1 / (2 * n), by positivity, ?_⟩, ?_⟩
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [div_le_one (by positivity)]; linarith
    · intro h
      have h2 := congrArg (fun p : S3 => p.1.2) h
      have harg : Complex.arg (unitCirclePoint ⟨1 / (2 * n), by positivity, by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          rw [div_le_one (by positivity)]; linarith⟩).1 = Real.pi / n := by
        simp only [unitCirclePoint]
        have hmul : (2 * Real.pi * (1 / (2 * (n : ℝ))) : ℝ) = Real.pi / n := by
          have : (n : ℝ) ≠ 0 := by positivity
          field_simp
        rw [hmul, Complex.exp_mul_I]
        exact Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos (by positivity : (0 : ℝ) < n)],
          div_le_self Real.pi_pos.le (by exact_mod_cast hn)⟩
      have hcp : circleParam (unitCirclePoint ⟨1 / (2 * n), by positivity, by
          have : (1 : ℝ) ≤ n := by exact_mod_cast hn
          rw [div_le_one (by positivity)]; linarith⟩) = 1 / (2 * n) := by
        simp only [circleParam, harg, div_nonneg Real.pi_pos.le (Nat.cast_nonneg n), ↓reduceIte]
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp
      simp only [closedBraidKnotMap, hn, ↓reduceDIte, circleParam_one, hcp] at h2
      have hprod : (1 / (2 * (n : ℝ))) * n = 1 / 2 := by
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp
      rw [hprod] at h2
      have hfl : ⌊(1 / 2 : ℝ)⌋₊ = 0 := Nat.floor_eq_zero.mpr (by norm_num)
      simp only [zero_mul, Nat.floor_zero, Nat.cast_zero, sub_zero, hfl] at h2
      have him : ((toS3 (strandAt w (((wordPerm w)⁻¹ ^ 0) ⟨0, hn⟩) 0) 0).1.2).re > 0 := by
        simp only [toS3, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
          Complex.ofReal_re]
        positivity
      have him2 : ((toS3 (strandAt w (((wordPerm w)⁻¹ ^ 0) ⟨0, hn⟩) (1 / 2)) (1 / 2)).1.2).re < 0 := by
        simp only [toS3]
        have hpi2 : ((2 * Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
          push_cast; ring
        rw [hpi2, Complex.exp_pi_mul_I]
        simp only [mul_neg, mul_one, Complex.neg_re, Complex.ofReal_re, Left.neg_neg_iff]
        positivity
      rw [h2] at him
      linarith
  · exact ⟨1, -1, by
      intro h
      have h2 := congrArg (fun p : S3 => p.1.2) h
      simp only [closedBraidKnotMap, hn, ↓reduceDIte, circleParam_one] at h2
      have hpi := Real.pi_pos
      have hcp : circleParam (-1 : Circle) = 1 / 2 := by
        simp only [circleParam, Circle.coe_neg, Circle.coe_one, Complex.arg_neg_one, hpi.le, ↓reduceIte]
        field_simp
      rw [hcp] at h2
      simp only [toS3, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
        norm_zero, sq, zero_add, Real.sqrt_one, inv_one, Complex.ofReal_one, one_mul] at h2
      have hpi2 : ((2 * Real.pi * (1 / 2 : ℝ) : ℝ) : ℂ) * Complex.I = Real.pi * Complex.I := by
        push_cast; ring
      rw [hpi2, Complex.exp_pi_mul_I] at h2
      norm_num at h2⟩

theorem not_orientedAmbientIsotopic_const :
    ¬ OrientedAmbientIsotopic (fun _ => toS3 0 0) unknot := by
  rintro ⟨H, φ, _, _, _, _, hEq⟩
  rcases closedBraidKnotMap_nonconst ([] : BraidWord 1) with ⟨z₁, z₂, hne⟩
  have h1 := hEq (φ.symm z₁)
  have h2 := hEq (φ.symm z₂)
  simp only [Homeomorph.apply_symm_apply] at h1 h2
  exact hne (h1.symm.trans h2)

theorem isOrientedKnot_unknot_test : IsOrientedKnot unknot := isOrientedKnot_unknot

theorem not_isOrientedKnot_const : ¬ IsOrientedKnot (fun _ => toS3 0 0) := by
  rintro ⟨n, w, _, H, φ, _, _, _, _, hEq⟩
  rcases closedBraidKnotMap_nonconst w with ⟨z₁, z₂, hne⟩
  have h1 := hEq (φ.symm z₁)
  have h2 := hEq (φ.symm z₂)
  simp only [Homeomorph.apply_symm_apply] at h1 h2
  exact hne (h1.symm.trans h2)

theorem braidIndex_unknot_test : braidIndex unknot = 1 := braidIndex_unknot_eq_one
theorem braidIndex_unknot_ne_zero : braidIndex unknot ≠ 0 := by rw [braidIndex_unknot_eq_one]; decide

theorem crossingStrand_start : crossingStrand true true 0 = (1 / 2, 0) := by
  simp [crossingStrand]

theorem crossingStrand_start_ne : crossingStrand true true 0 ≠ crossingStrand true false 0 := by
  intro h
  have h1 := congrArg (fun p : ℂ × ℝ => p.1.re) h
  norm_num [crossingStrand] at h1

theorem zero_mem_crossingBox : ((0 : ℂ), (0 : ℝ)) ∈ crossingBox := by
  simp [crossingBox]

theorem not_mem_crossingBox : ¬ ((2 : ℂ), (0 : ℝ)) ∈ crossingBox := by
  simp [crossingBox]

theorem isResolvedSingularKnot_unknot : IsResolvedSingularKnot 0 (fun _ => unknot) :=
  ⟨fun _ => ⟨1, [], by simpa [wordPerm] using isSingleCycle_one_fin1, orientedAmbientIsotopic_refl unknot⟩,
    Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, fun j => Fin.elim0 j,
    fun _ => Or.inr fun _ => ⟨rfl, fun j => Fin.elim0 j⟩⟩

theorem not_isResolvedSingularKnot_const : ¬ IsResolvedSingularKnot 1 (fun _ => unknot) := by
  rintro ⟨_, ψ, hψ, _, hon, _⟩
  obtain ⟨z, hz⟩ := hon 0 true (1 / 2) ⟨by norm_num, by norm_num⟩
  have h := (hz fun _ => true).symm.trans (hz fun _ => false)
  have hmem : ∀ ε, crossingStrand ε true (1 / 2) ∈ {p : ℂ × ℝ | ‖p.1‖ < 2 ∧ -1 < p.2 ∧ p.2 < 2} := by
    intro ε
    refine ⟨?_, ?_, ?_⟩
    · simp only [crossingStrand, ↓reduceIte]
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I]
      norm_num
    · norm_num [crossingStrand]
    · norm_num [crossingStrand]
  have h2 := congrArg (fun p : ℂ × ℝ => p.1.im) ((hψ 0).2 (hmem true) (hmem false) h)
  have e1 : Complex.exp (((if true then 1 else -1) * Real.pi * (1 / 2) : ℝ) * Complex.I) = Complex.I := by
    simpa [div_eq_mul_inv] using Complex.exp_pi_div_two_mul_I
  have e2 : Complex.exp (((if false then 1 else -1) * Real.pi * (1 / 2) : ℝ) * Complex.I) = -Complex.I := by
    simpa [div_eq_mul_inv] using Complex.exp_neg_pi_div_two_mul_I
  have v1 : (crossingStrand true true (1 / 2)).1 = 1 / 2 * Complex.I := by
    unfold crossingStrand; rw [e1]; simp
  have v2 : (crossingStrand false true (1 / 2)).1 = 1 / 2 * -Complex.I := by
    unfold crossingStrand; rw [e2]; simp
  simp only [v1, v2] at h2
  norm_num at h2

theorem unknottingNumber_unknot : unknottingNumber unknot = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨fun _ => unknot, Fin.elim0, isResolvedSingularKnot_unknot,
    orientedAmbientIsotopic_refl unknot, orientedAmbientIsotopic_refl unknot⟩)

theorem unknottingNumber_unknot_ne_one : unknottingNumber unknot ≠ 1 := by
  rw [unknottingNumber_unknot]; decide

theorem seifertGlue_one_test :
    seifertGlue 1 (Sum.inr (0, false, 0, 0))
      (Sum.inl ⟨1, by norm_num⟩) :=
  ⟨0, false, 0, false, rfl, by simp⟩

theorem not_seifertGlue_zero (x y : SeifertPre 0) : ¬ seifertGlue 0 x y := by
  rintro ⟨k, _⟩; exact Fin.elim0 k

theorem mem_seifertBoundary_zero :
    Quot.mk (seifertGlue 0) (Sum.inl ⟨1, by norm_num⟩) ∈ seifertBoundary 0 :=
  Or.inl ⟨⟨1, by norm_num⟩, by norm_num, fun p => not_seifertGlue_zero p _, rfl⟩

theorem not_mem_seifertBoundary_zero_center :
    Quot.mk (seifertGlue 0) (Sum.inl ⟨0, by norm_num⟩) ∉ seifertBoundary 0 := by
  have hq : ∀ a b : SeifertPre 0, Quot.mk (seifertGlue 0) a = Quot.mk (seifertGlue 0) b → a = b := by
    intro a b h
    exact Quot.lift (fun x => x) (fun x y hxy => False.elim (not_seifertGlue_zero x y hxy)) |>
      fun f => congrArg f h
  rintro (⟨z, hz, _, heq⟩ | ⟨k, _⟩)
  · have := hq _ _ heq
    injection this with hz0
    rw [← hz0] at hz
    norm_num at hz
  · exact Fin.elim0 k

theorem hasSeifertSurface_unknot_zero : HasSeifertSurface unknot 0 := by
  -- Bijection `SeifertModel 0 ≃ₜ ClosedDisk` (no bands, trivial gluing)
  let qToDisk : SeifertModel 0 → ClosedDisk :=
    Quot.lift (Sum.elim id (fun p => Fin.elim0 p.1)) (fun x y h => False.elim (not_seifertGlue_zero x y h))
  let diskToQ : ClosedDisk → SeifertModel 0 := fun z => Quot.mk (seifertGlue 0) (Sum.inl z)
  have hqd_cont : Continuous qToDisk := by
    apply continuous_quot_lift
    exact Continuous.sumElim continuous_id (continuous_of_discreteTopology)
  let F : SeifertModel 0 × Set.Icc (-1 : ℝ) 1 → S3 := fun ⟨q, s⟩ =>
    let z := (qToDisk q).1
    let d := Real.sqrt (1 + (s.1 / 2) ^ 2)
    ⟨((Real.sqrt (1 - ‖z‖ ^ 2) + (s.1 / 2 : ℝ) * Complex.I) / d, z / d), by
      have hd : 0 < 1 + (s.1 / 2) ^ 2 := by positivity
      have hsq : Real.sqrt (1 + (s.1 / 2) ^ 2) ^ 2 = 1 + (s.1 / 2) ^ 2 := Real.sq_sqrt hd.le
      have h1z : 0 ≤ 1 - ‖z‖ ^ 2 := by
        have hle : ‖z‖ ≤ 1 := (qToDisk q).2
        nlinarith [norm_nonneg z]
      have hnorm : ‖(Real.sqrt (1 - ‖z‖ ^ 2) : ℂ) + (s.1 / 2 : ℝ) * Complex.I‖ ^ 2 =
          (1 - ‖z‖ ^ 2) + (s.1 / 2) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, sub_zero, add_zero, Complex.add_im, zero_add,
          Complex.mul_im, mul_one]
        rw [Real.mul_self_sqrt h1z, ← sq]
      rw [norm_div, norm_div, div_pow, div_pow, ← add_div, hnorm, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), hsq]
      have : (1 - ‖z‖ ^ 2) + (s.1 / 2) ^ 2 + ‖z‖ ^ 2 = 1 + (s.1 / 2) ^ 2 := by ring
      rw [this, div_self hd.ne']⟩
  have hFcont : Continuous F := by
    apply Continuous.subtype_mk
    refine Continuous.prodMk ?_ ?_
    · exact ((Complex.continuous_ofReal.comp ((continuous_const.sub
          ((continuous_norm.comp (continuous_subtype_val.comp (hqd_cont.comp continuous_fst))).pow 2)).sqrt)).add
        ((Complex.continuous_ofReal.comp ((continuous_subtype_val.comp continuous_snd).div_const 2)).mul
          continuous_const)).div
        (Complex.continuous_ofReal.comp ((continuous_const.add
          (((continuous_subtype_val.comp continuous_snd).div_const 2).pow 2)).sqrt))
        (fun p => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
    · exact (continuous_subtype_val.comp (hqd_cont.comp continuous_fst)).div
        (Complex.continuous_ofReal.comp ((continuous_const.add
          (((continuous_subtype_val.comp continuous_snd).div_const 2).pow 2)).sqrt))
        (fun p => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne')
  have hFinj : Function.Injective F := by
    intro ⟨q₁, s₁⟩ ⟨q₂, s₂⟩ h
    have h1 := congrArg (fun p : S3 => p.1.1.im) h
    have h2 := congrArg (fun p : S3 => p.1.2) h
    simp only [F, Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im, Complex.ofReal_re,
      zero_add, Complex.mul_im, Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero] at h1
    have hs : s₁ = s₂ := by
      apply Subtype.ext
      have hd1 : 0 < Real.sqrt (1 + (s₁.1 / 2) ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hd2 : 0 < Real.sqrt (1 + (s₂.1 / 2) ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hsq1 : Real.sqrt (1 + (s₁.1 / 2) ^ 2) ^ 2 = 1 + (s₁.1 / 2) ^ 2 := Real.sq_sqrt (by positivity)
      have hsq2 : Real.sqrt (1 + (s₂.1 / 2) ^ 2) ^ 2 = 1 + (s₂.1 / 2) ^ 2 := Real.sq_sqrt (by positivity)
      have hcross : (s₁.1 / 2) * Real.sqrt (1 + (s₂.1 / 2) ^ 2) =
          (s₂.1 / 2) * Real.sqrt (1 + (s₁.1 / 2) ^ 2) := (div_eq_div_iff hd1.ne' hd2.ne').mp h1
      have hsqeq : (s₁.1 / 2) ^ 2 * (1 + (s₂.1 / 2) ^ 2) = (s₂.1 / 2) ^ 2 * (1 + (s₁.1 / 2) ^ 2) := by
        have := congrArg (· ^ 2) hcross
        rw [mul_pow, mul_pow, hsq1, hsq2] at this
        exact this
      have hs2 : s₁.1 ^ 2 = s₂.1 ^ 2 := by nlinarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs2 with heq | hneg
      · exact heq
      · rw [hneg] at hcross
        have hsq_eq : (-s₂.1 / 2) ^ 2 = (s₂.1 / 2) ^ 2 := by ring
        rw [hsq_eq] at hcross
        nlinarith [hd2]
    subst hs
    have hd : (Real.sqrt (1 + (s₁.1 / 2) ^ 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
    have hz : (qToDisk q₁).1 = (qToDisk q₂).1 := (div_left_inj' hd).mp h2
    have hqeq : q₁ = q₂ := by
      rcases Quot.exists_rep q₁ with ⟨x₁, rfl⟩
      rcases Quot.exists_rep q₂ with ⟨x₂, rfl⟩
      rcases x₁ with z₁ | ⟨k, _⟩
      · rcases x₂ with z₂ | ⟨k, _⟩
        · exact congrArg (Quot.mk _ ∘ Sum.inl) (Subtype.ext hz)
        · exact Fin.elim0 k
      · exact Fin.elim0 k
    exact Prod.ext hqeq rfl
  have hcomp : CompactSpace (SeifertModel 0) := by
    have hsurj : Function.Surjective diskToQ := by
      intro q; rcases Quot.exists_rep q with ⟨x, rfl⟩
      rcases x with z | ⟨k, _⟩
      · exact ⟨z, rfl⟩
      · exact Fin.elim0 k
    have hcd : {z : ℂ | ‖z‖ ≤ 1} = Metric.closedBall (0 : ℂ) 1 := by
      ext z; simp [Metric.mem_closedBall, dist_zero_right]
    have hcompCD : IsCompact {z : ℂ | ‖z‖ ≤ 1} := hcd.symm ▸ isCompact_closedBall (0 : ℂ) 1
    have : CompactSpace ClosedDisk := isCompact_iff_compactSpace.mp hcompCD
    exact ⟨by
      have := isCompact_univ.image (f := diskToQ) (continuous_quot_mk.comp continuous_inl)
      rwa [Set.image_univ, hsurj.range_eq] at this⟩
  refine ⟨F, (hFcont.isClosedEmbedding hFinj).isEmbedding, ?_⟩
  ext p; constructor
  · rintro ⟨q, hq, rfl⟩
    rcases hq with ⟨z, hz, _, rfl⟩ | ⟨k, _⟩
    · refine ⟨⟨z.1, mem_sphere_zero_iff_norm.mpr hz⟩, ?_⟩
      apply Subtype.ext; apply Prod.ext
      · simp [unknot, closedBraidKnotMap, strandAt, toS3, F, qToDisk, hz]
      · have harg : Complex.exp ((2 * Real.pi * circleParam ⟨z.1, mem_sphere_zero_iff_norm.mpr hz⟩ : ℝ) * Complex.I) = z.1 := by
          simp only [circleParam]
          split_ifs with h
          · have h1 : (2 * Real.pi * (Complex.arg z.1 / (2 * Real.pi)) : ℝ) = Complex.arg z.1 := by
              field_simp [Real.pi_pos.ne']
            rw [h1]
            have := Complex.norm_mul_exp_arg_mul_I z.1
            rw [hz, Complex.ofReal_one, one_mul] at this
            exact this
          · have h1 : ((2 * Real.pi * ((Complex.arg z.1 + 2 * Real.pi) / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I =
                Complex.arg z.1 * Complex.I + 2 * Real.pi * Complex.I := by
              have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
              push_cast; field_simp [hpi]
            rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
            have := Complex.norm_mul_exp_arg_mul_I z.1
            rw [hz, Complex.ofReal_one, one_mul] at this
            exact this
        have hcp0 : ⌊circleParam ⟨z.1, mem_sphere_zero_iff_norm.mpr hz⟩⌋₊ = 0 := by
          apply Nat.floor_eq_zero.mpr
          simp only [circleParam]
          split_ifs with h
          · exact (div_lt_one (by positivity)).mpr (by linarith [Complex.arg_le_pi z.1, Real.pi_pos])
          · exact (div_lt_one (by positivity)).mpr (by linarith)
        simpa [unknot, closedBraidKnotMap, hcp0, strandAt, toS3, F, qToDisk] using harg
    · exact Fin.elim0 k
  · rintro ⟨z, rfl⟩
    have hnorm : ‖z.1‖ = 1 := Circle.norm_coe z
    refine ⟨Quot.mk (seifertGlue 0) (Sum.inl ⟨z.1, hnorm.le⟩),
      Or.inl ⟨⟨z.1, hnorm.le⟩, hnorm, fun p => not_seifertGlue_zero p _, rfl⟩, ?_⟩
    apply Subtype.ext; apply Prod.ext
    · simp [unknot, closedBraidKnotMap, strandAt, toS3, F, qToDisk, hnorm]
    · have harg : Complex.exp ((2 * Real.pi * circleParam z : ℝ) * Complex.I) = z.1 := by
        simp only [circleParam]
        split_ifs with h
        · have h1 : (2 * Real.pi * (Complex.arg z.1 / (2 * Real.pi)) : ℝ) = Complex.arg z.1 := by
            field_simp [Real.pi_pos.ne']
          rw [h1]
          have := Complex.norm_mul_exp_arg_mul_I z.1
          rw [hnorm, Complex.ofReal_one, one_mul] at this
          exact this
        · have h1 : ((2 * Real.pi * ((Complex.arg z.1 + 2 * Real.pi) / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I =
              Complex.arg z.1 * Complex.I + 2 * Real.pi * Complex.I := by
            have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
            push_cast; field_simp [hpi]
          rw [h1, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
          have := Complex.norm_mul_exp_arg_mul_I z.1
          rw [hnorm, Complex.ofReal_one, one_mul] at this
          exact this
      have hcp0 : ⌊circleParam z⌋₊ = 0 := by
        apply Nat.floor_eq_zero.mpr
        simp only [circleParam]
        split_ifs with h
        · exact (div_lt_one (by positivity)).mpr (by linarith [Complex.arg_le_pi z.1, Real.pi_pos])
        · exact (div_lt_one (by positivity)).mpr (by linarith)
      simpa [unknot, closedBraidKnotMap, hcp0, strandAt, toS3, F, qToDisk] using harg.symm

theorem not_hasSeifertSurface_const : ¬ HasSeifertSurface (fun _ => toS3 0 0) 0 := by
  rintro ⟨F, hF, hEq⟩
  have h1 : Quot.mk (seifertGlue 0) (Sum.inl ⟨1, by norm_num⟩) ∈ seifertBoundary 0 :=
    mem_seifertBoundary_zero
  have h2 : Quot.mk (seifertGlue 0) (Sum.inl ⟨-1, by norm_num⟩) ∈ seifertBoundary 0 :=
    Or.inl ⟨⟨-1, by norm_num⟩, by norm_num, fun p => not_seifertGlue_zero p _, rfl⟩
  have hne : (Quot.mk (seifertGlue 0) (Sum.inl ⟨1, by norm_num⟩) : SeifertModel 0) ≠
      Quot.mk (seifertGlue 0) (Sum.inl ⟨-1, by norm_num⟩) := by
    intro h
    have := congrArg (Quot.lift (Sum.elim (fun z : ClosedDisk => z.1) (fun p => Fin.elim0 p.1))
      (fun x y hxy => False.elim (not_seifertGlue_zero x y hxy))) h
    norm_num at this
  have hm1 : F (Quot.mk _ (Sum.inl ⟨1, by norm_num⟩), ⟨0, by norm_num, by norm_num⟩) = toS3 0 0 := by
    have : _ ∈ Set.range (fun _ : Circle => toS3 0 0) := hEq ▸ Set.mem_image_of_mem _ h1
    rcases this with ⟨_, hz⟩; exact hz.symm
  have hm2 : F (Quot.mk _ (Sum.inl ⟨-1, by norm_num⟩), ⟨0, by norm_num, by norm_num⟩) = toS3 0 0 := by
    have : _ ∈ Set.range (fun _ : Circle => toS3 0 0) := hEq ▸ Set.mem_image_of_mem _ h2
    rcases this with ⟨_, hz⟩; exact hz.symm
  have hinj := hF.injective (hm1.trans hm2.symm)
  exact hne (congrArg Prod.fst hinj)

theorem seifertGenus_unknot : seifertGenus unknot = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le hasSeifertSurface_unknot_zero)

theorem seifertGenus_unknot_ne_one : seifertGenus unknot ≠ 1 := by
  rw [seifertGenus_unknot]; decide

theorem hasBoundedVal_zero : HasBoundedVal (fun _ : ℕ => True) (fun _ => 0) Set.univ :=
  ⟨0, fun _ _ _ => le_rfl⟩

theorem not_hasBoundedVal_nat : ¬ HasBoundedVal (fun _ : ℕ => True) (fun n : ℕ => (n : ℝ)) Set.univ := by
  rintro ⟨B, hB⟩
  rcases exists_nat_gt B with ⟨n, hn⟩
  linarith [hB n trivial trivial]

/-! ## 3. Tests of Section 3 definitions (HOMFLY, Jones, Alexander, Vassiliev, RT, Artin, Burau, Fox) -/

theorem heckeStep_test :
    heckeStep (fun π : Equiv.Perm (Fin 2) => if π = 1 then (1 : HomflyRing) else 0)
      (⟨0, Nat.zero_lt_one⟩, true) (Equiv.swap 0 1) = 1 := by
  simp [heckeStep]

theorem heckeStep_ne_zero :
    heckeStep (fun π : Equiv.Perm (Fin 2) => if π = 1 then (1 : HomflyRing) else 0)
      (⟨0, Nat.zero_lt_one⟩, true) (Equiv.swap 0 1) ≠ 0 := by
  rw [heckeStep_test]; exact one_ne_zero

theorem heckeWord_nil :
    heckeWord (fun π : Equiv.Perm (Fin 1) => if π = 1 then (1 : HomflyRing) else 0) [] 1 = 1 := by
  simp [heckeWord]

theorem heckeWord_nil_ne_zero :
    heckeWord (fun π : Equiv.Perm (Fin 1) => if π = 1 then (1 : HomflyRing) else 0) [] 1 ≠ 0 := by
  rw [heckeWord_nil]; exact one_ne_zero

theorem descGens_zero : descGens 1 0 (Nat.zero_le 1) = [] := rfl
theorem descGens_one_ne_nil : descGens 1 1 le_rfl ≠ [] := by simp [descGens]

theorem ocneanuTrace_one :
    ocneanuTrace 1 (fun _ : Equiv.Perm (Fin 1) => (1 : HomflyRing)) = 1 := rfl

theorem ocneanuTrace_one_ne_zero :
    ocneanuTrace 1 (fun _ : Equiv.Perm (Fin 1) => (1 : HomflyRing)) ≠ 0 := by
  rw [ocneanuTrace_one]; exact one_ne_zero

theorem homflyBraid_unknot : homflyBraid ([] : BraidWord 1) = 1 := by
  simp [homflyBraid, wordExpSum, heckeWord, ocneanuTrace]

theorem homflyBraid_unknot_ne_zero : homflyBraid ([] : BraidWord 1) ≠ 0 := by
  rw [homflyBraid_unknot]; exact one_ne_zero

theorem homflyBraid_skein_step :
    LaurentPolynomial.C (LaurentPolynomial.T (-1 : ℤ)) * homflyBraid ([(⟨0, Nat.zero_lt_one⟩, true)] : BraidWord 2) -
    LaurentPolynomial.C (LaurentPolynomial.T (1 : ℤ)) * homflyBraid ([(⟨0, Nat.zero_lt_one⟩, false)] : BraidWord 2) =
    LaurentPolynomial.T (1 : ℤ) * homflyBraid ([] : BraidWord 2) := by
  have hstep : ∀ π : Equiv.Perm (Fin 2),
      heckeStep (fun τ : Equiv.Perm (Fin 2) => if τ = 1 then (1 : HomflyRing) else 0) (⟨0, Nat.zero_lt_one⟩, true) π -
      heckeStep (fun τ : Equiv.Perm (Fin 2) => if τ = 1 then (1 : HomflyRing) else 0) (⟨0, Nat.zero_lt_one⟩, false) π =
      LaurentPolynomial.T (1 : ℤ) * (if π = 1 then (1 : HomflyRing) else 0) := by
    intro π
    simp only [heckeStep, ↓reduceIte, Bool.false_eq_true]
    have h0 : (⟨0, Nat.lt_of_lt_pred Nat.zero_lt_one⟩ : Fin 2) = 0 := rfl
    have h1 : (⟨1, Nat.succ_lt_of_lt_pred Nat.zero_lt_one⟩ : Fin 2) = 1 := rfl
    rw [h0, h1]
    have hne : π 0 ≠ π 1 := fun h => by have := π.injective h; simp at this
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnot : ¬ (π 1 < π 0) := not_lt.mpr hlt.le
      simp only [hlt, hnot, ↓reduceIte, add_zero]
      ring
    · have hnot : ¬ (π 0 < π 1) := not_lt.mpr hgt.le
      simp only [hgt, hnot, ↓reduceIte, sub_zero, add_sub_cancel_left]
  have htr : ocneanuTrace 2 (heckeWord (fun τ => if τ = 1 then 1 else 0) [(⟨0, Nat.zero_lt_one⟩, true)]) -
      ocneanuTrace 2 (heckeWord (fun τ => if τ = 1 then 1 else 0) [(⟨0, Nat.zero_lt_one⟩, false)]) =
      LaurentPolynomial.T (1 : ℤ) * ocneanuTrace 2 (heckeWord (fun τ => if τ = 1 then 1 else 0) []) := by
    simp only [heckeWord, List.foldl_cons, List.foldl_nil, ocneanuTrace, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro π _
    rw [← sub_mul, hstep π, mul_assoc]
  have hpos : wordExpSum ([(⟨0, Nat.zero_lt_one⟩, true)] : BraidWord 2) = 1 := rfl
  have hneg : wordExpSum ([(⟨0, Nat.zero_lt_one⟩, false)] : BraidWord 2) = -1 := rfl
  have hnil : wordExpSum ([] : BraidWord 2) = 0 := rfl
  have h1 : LaurentPolynomial.C (LaurentPolynomial.T (-1 : ℤ)) * LaurentPolynomial.C (LaurentPolynomial.T (1 : ℤ)) = (1 : HomflyRing) := by
    rw [← map_mul, ← LaurentPolynomial.T_add]; norm_num
  have h2 : LaurentPolynomial.C (LaurentPolynomial.T (1 : ℤ)) * LaurentPolynomial.C (LaurentPolynomial.T (-1 : ℤ)) = (1 : HomflyRing) := by
    rw [← map_mul, ← LaurentPolynomial.T_add]; norm_num
  have h3 : LaurentPolynomial.C (LaurentPolynomial.T (0 : ℤ)) = (1 : HomflyRing) := by simp
  simp only [homflyBraid, hpos, hneg, hnil, ← mul_assoc, h1, h2, h3, one_mul]
  exact htr

private lemma homflySliceAt_zero_term (k : ℤ) (q : ℂ) :
    AddMonoidAlgebra.ofCoeff ((0 : LaurentPolynomial ℤ).coeff.mapRange (Int.cast : ℤ → ℂ) Int.cast_zero) *
      LaurentPolynomial.C ((q - q⁻¹) ^ k) = 0 := by
  have h0 : (0 : LaurentPolynomial ℤ).coeff = 0 := rfl
  rw [h0, Finsupp.mapRange_zero]
  change (0 : LaurentPolynomial ℂ) * _ = 0
  rw [zero_mul]

private lemma homflySliceAt_add (P Q : HomflyRing) (q : ℂ) :
    homflySliceAt (P + Q) q = homflySliceAt P q + homflySliceAt Q q := by
  have hcoeff : (P + Q).coeff = P.coeff + Q.coeff := rfl
  rw [homflySliceAt, homflySliceAt, homflySliceAt, hcoeff]
  apply Finsupp.sum_add_index'
  · intro k; exact homflySliceAt_zero_term k q
  · intro k a b
    have hadd : (a + b).coeff = a.coeff + b.coeff := rfl
    rw [hadd, Finsupp.mapRange_add (fun _ _ => Int.cast_add _ _)]
    change (AddMonoidAlgebra.ofCoeff (a.coeff.mapRange (Int.cast : ℤ → ℂ) Int.cast_zero) +
      AddMonoidAlgebra.ofCoeff (b.coeff.mapRange (Int.cast : ℤ → ℂ) Int.cast_zero)) * _ = _
    rw [add_mul]

private lemma homflySliceAt_single (k : ℤ) (p : LaurentPolynomial ℤ) (q : ℂ) :
    homflySliceAt (AddMonoidAlgebra.ofCoeff (Finsupp.single k p)) q =
      AddMonoidAlgebra.ofCoeff (p.coeff.mapRange (Int.cast : ℤ → ℂ) Int.cast_zero) *
        LaurentPolynomial.C ((q - q⁻¹) ^ k) := by
  rw [homflySliceAt]
  exact Finsupp.sum_single_index (homflySliceAt_zero_term k q)

theorem homflySliceAt_one : homflySliceAt 1 Complex.I = 1 := by
  have h1 : (1 : HomflyRing) = AddMonoidAlgebra.ofCoeff (Finsupp.single (0 : ℤ) (1 : LaurentPolynomial ℤ)) := rfl
  rw [h1, homflySliceAt_single, zpow_zero, map_one, mul_one]
  have h2 : (1 : LaurentPolynomial ℤ).coeff = Finsupp.single (0 : ℤ) (1 : ℤ) := rfl
  have h3 : (1 : LaurentPolynomial ℂ) = AddMonoidAlgebra.ofCoeff (Finsupp.single (0 : ℤ) (1 : ℂ)) := rfl
  rw [h2, h3, Finsupp.mapRange_single, Int.cast_one]

theorem homflySliceAt_one_ne_zero : homflySliceAt 1 Complex.I ≠ 0 := by
  rw [homflySliceAt_one]; exact one_ne_zero

theorem alexanderOfHOMFLY_one : alexanderOfHOMFLY 1 = 1 := by
  have h1 : (1 : HomflyRing).coeff = Finsupp.single (0 : ℤ) (1 : LaurentPolynomial ℤ) := rfl
  have h2 : (1 : LaurentPolynomial ℤ).coeff = Finsupp.single (0 : ℤ) (1 : ℤ) := rfl
  simp [alexanderOfHOMFLY, h1, h2]

theorem alexanderOfHOMFLY_one_ne_zero : alexanderOfHOMFLY 1 ≠ 0 := by
  rw [alexanderOfHOMFLY_one]; exact one_ne_zero

theorem jonesOfHOMFLY_one : jonesOfHOMFLY 1 = 1 := by
  have h1 : (1 : HomflyRing).coeff = Finsupp.single (0 : ℤ) (1 : LaurentPolynomial ℤ) := rfl
  simp [jonesOfHOMFLY, h1]

theorem jonesOfHOMFLY_one_ne_zero : jonesOfHOMFLY 1 ≠ 0 := by
  rw [jonesOfHOMFLY_one]; exact one_ne_zero

theorem laurentEvalC_one : laurentEvalC 1 1 = 1 := by
  have h1 : (1 : LaurentPolynomial ℤ).coeff = Finsupp.single (0 : ℤ) (1 : ℤ) := rfl
  simp [laurentEvalC, h1]

theorem laurentEvalC_one_ne_zero : laurentEvalC 1 1 ≠ 0 := by
  rw [laurentEvalC_one]; exact one_ne_zero

theorem laurentEvalNegOne_one : laurentEvalNegOne 1 = 1 := by
  have h1 : (1 : LaurentPolynomial ℤ).coeff = Finsupp.single (0 : ℤ) (1 : ℤ) := rfl
  simp [laurentEvalNegOne, h1]

theorem laurentEvalNegOne_one_ne_zero : laurentEvalNegOne 1 ≠ 0 := by
  rw [laurentEvalNegOne_one]; decide

private lemma homflyKnot_unknot_eq (hH : HOMFLYIsotopyInvariance) : homflyKnot unknot = 1 := by
  have hex : ∃ P, ∃ (n : ℕ) (w : BraidWord n), IsSingleCycle (wordPerm w) ∧
      OrientedAmbientIsotopic unknot (closedBraidKnotMap w) ∧ homflyBraid w = P :=
    ⟨1, 1, [], by simpa [wordPerm] using isSingleCycle_one_fin1, orientedAmbientIsotopic_refl unknot,
      homflyBraid_unknot⟩
  rcases Classical.epsilon_spec hex with ⟨n, w, hcyc, hiso, hw⟩
  unfold homflyKnot
  rw [← hw, ← homflyBraid_unknot]
  exact (hH 1 n [] w (by simpa [wordPerm] using isSingleCycle_one_fin1) hcyc hiso).symm

theorem homflyKnot_unknot (hH : HOMFLYIsotopyInvariance) : homflyKnot unknot = 1 :=
  homflyKnot_unknot_eq hH

theorem homflyKnot_unknot_ne_zero (hH : HOMFLYIsotopyInvariance) : homflyKnot unknot ≠ 0 := by
  rw [homflyKnot_unknot_eq hH]; exact one_ne_zero

theorem homflySliceKnot_unknot (hH : HOMFLYIsotopyInvariance) :
    homflySliceKnot unknot Complex.I = 1 := by
  rw [homflySliceKnot, homflyKnot_unknot_eq hH, homflySliceAt_one]

theorem homflySliceKnot_unknot_ne_zero (hH : HOMFLYIsotopyInvariance) :
    homflySliceKnot unknot Complex.I ≠ 0 := by
  rw [homflySliceKnot_unknot hH]; exact one_ne_zero

theorem alexanderPolyKnot_unknot (hH : HOMFLYIsotopyInvariance) :
    alexanderPolyKnot unknot = 1 := by
  rw [alexanderPolyKnot, homflyKnot_unknot_eq hH, alexanderOfHOMFLY_one]

theorem alexanderPolyKnot_unknot_ne_zero (hH : HOMFLYIsotopyInvariance) :
    alexanderPolyKnot unknot ≠ 0 := by
  rw [alexanderPolyKnot_unknot hH]; exact one_ne_zero

theorem jonesEvalKnot_unknot (hH : HOMFLYIsotopyInvariance) : jonesEvalKnot unknot 1 = 1 := by
  rw [jonesEvalKnot, homflyKnot_unknot_eq hH, jonesOfHOMFLY_one, laurentEvalC_one]

theorem jonesEvalKnot_unknot_ne_zero (hH : HOMFLYIsotopyInvariance) :
    jonesEvalKnot unknot 1 ≠ 0 := by
  rw [jonesEvalKnot_unknot hH]; exact one_ne_zero

theorem knotDet_unknot (hH : HOMFLYIsotopyInvariance) : knotDet unknot = 1 := by
  rw [knotDet, alexanderPolyKnot_unknot hH, laurentEvalNegOne_one]; rfl

theorem knotDet_unknot_ne_zero (hH : HOMFLYIsotopyInvariance) : knotDet unknot ≠ 0 := by
  rw [knotDet_unknot hH]; decide

theorem isVassilievOfOrder_zero : IsVassilievOfOrder 0 (fun _ => 0) :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => by simp⟩

theorem not_isVassilievOfOrder_indicator :
    ¬ IsVassilievOfOrder 0 (fun K => if K 1 = toS3 0 0 then 1 else 0) := by
  intro h
  -- Rotate the circle by `-1`: `φ z = -z` is orientation-preserving via `t ↦ exp(π t I) * z`
  let rotNeg : Circle ≃ₜ Circle :=
    { toFun := fun z => -z
      invFun := fun z => -z
      left_inv := neg_neg
      right_inv := neg_neg
      continuous_toFun := continuous_neg
      continuous_invFun := continuous_neg }
  have hrot : IsOrientPresCircle rotNeg := by
    have hmem1 : ∀ (t : unitInterval) (z : Circle),
        Complex.exp ((Real.pi * t.1 : ℝ) * Complex.I) * (z : ℂ) ∈ Submonoid.unitSphere ℂ := fun t z => by
      show Complex.exp ((Real.pi * t.1 : ℝ) * Complex.I) * (z : ℂ) ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_exp_ofReal_mul_I, Circle.norm_coe, one_mul]
    have hmem2 : ∀ (t : unitInterval) (z : Circle),
        Complex.exp (-(Real.pi * t.1 : ℝ) * Complex.I) * (z : ℂ) ∈ Submonoid.unitSphere ℂ := fun t z => by
      show Complex.exp (-(Real.pi * t.1 : ℝ) * Complex.I) * (z : ℂ) ∈ Metric.sphere (0 : ℂ) 1
      rw [mem_sphere_zero_iff_norm, norm_mul, ← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I,
        Circle.norm_coe, one_mul]
    let rotFamily (t : unitInterval) : Circle ≃ₜ Circle :=
      { toFun := fun z => ⟨Complex.exp ((Real.pi * t.1 : ℝ) * Complex.I) * z.1, hmem1 t z⟩
        invFun := fun z => ⟨Complex.exp (-(Real.pi * t.1 : ℝ) * Complex.I) * z.1, hmem2 t z⟩
        left_inv := fun z => by
          apply Subtype.ext; simp only [← mul_assoc, ← Complex.exp_add]; ring_nf; simp
        right_inv := fun z => by
          apply Subtype.ext; simp only [← mul_assoc, ← Complex.exp_add]; ring_nf; simp
        continuous_toFun := Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) (hmem1 t)
        continuous_invFun := Continuous.subtype_mk (continuous_const.mul continuous_subtype_val) (hmem2 t) }
    refine ⟨rotFamily, ?_, ?_, ?_, ?_⟩
    · exact Continuous.subtype_mk
        (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul continuous_const)).mul
          (continuous_subtype_val.comp continuous_snd))) (fun p => hmem1 p.1 p.2)
    · exact Continuous.subtype_mk
        (((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
          (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).neg.mul continuous_const)).mul
          (continuous_subtype_val.comp continuous_snd))) (fun p => hmem2 p.1 p.2)
    · apply Homeomorph.ext; intro z; apply Subtype.ext
      change Complex.exp ((Real.pi * (0 : ℝ) : ℝ) * Complex.I) * (z : ℂ) = z
      simp
    · apply Homeomorph.ext; intro z; apply Subtype.ext
      change Complex.exp ((Real.pi * (1 : ℝ) : ℝ) * Complex.I) * (z : ℂ) = -(z : ℂ)
      simp [Complex.exp_pi_mul_I]
  have hiso : OrientedAmbientIsotopic unknot (fun z => unknot (-z)) :=
    ⟨fun _ => Homeomorph.refl S3, rotNeg, continuous_snd, continuous_snd, rfl, hrot, fun z => by simp [rotNeg]⟩
  have heq := h.1 unknot (fun z => unknot (-z)) isOrientedKnot_unknot hiso
  simp only [unknot_one, ↓reduceIte, unknot_neg_one_ne] at heq
  norm_num at heq

theorem rfcTensorPow_zero : rfcTensorPow vecRFC (𝟙_ (FGModuleCat.{0} ℂ)) 0 = 𝟙_ (FGModuleCat.{0} ℂ) := rfl

theorem rfcTensorPow_zero_ne_zeroObj :
    rfcTensorPow vecRFC (𝟙_ (FGModuleCat.{0} ℂ)) 0 ≠ FGModuleCat.of ℂ PUnit := by
  intro h
  have h1 : Module.finrank ℂ (rfcTensorPow vecRFC (𝟙_ (FGModuleCat.{0} ℂ)) 0) =
      Module.finrank ℂ (FGModuleCat.of ℂ PUnit) := congrArg (fun X : FGModuleCat.{0} ℂ => Module.finrank ℂ X) h
  have h2 : Module.finrank ℂ (𝟙_ (FGModuleCat.{0} ℂ)) = 1 := Module.finrank_self ℂ
  have h3 : Module.finrank ℂ (FGModuleCat.of ℂ PUnit) = 0 := Module.finrank_zero_of_subsingleton
  change Module.finrank ℂ (𝟙_ (FGModuleCat.{0} ℂ)) = Module.finrank ℂ (FGModuleCat.of ℂ PUnit) at h1
  rw [h2, h3] at h1
  exact one_ne_zero h1

theorem rfcGenAct_id_test :
    rfcGenAct vecRFC (𝟙_ (FGModuleCat.{0} ℂ)) 2 ⟨0, Nat.zero_lt_one⟩ true ≠ 0 := by
  intro h
  have h1 : (rfcGenAct vecRFC (𝟙_ (FGModuleCat.{0} ℂ)) 2 ⟨0, Nat.zero_lt_one⟩ true).hom.hom
      ((1 : ℂ) ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) = 0 := by
    rw [h]; exact LinearMap.zero_apply _
  have hne : ((1 : ℂ) ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) ≠ 0 := by
    intro hz
    let f := (TensorProduct.lid ℂ (TensorProduct ℂ ℂ ℂ)).trans (TensorProduct.lid ℂ ℂ)
    have := congrArg f hz
    simp [f] at this
  have hval : (rfcGenAct vecRFC (𝟙_ (FGModuleCat.{0} ℂ)) 2 ⟨0, Nat.zero_lt_one⟩ true).hom.hom
      ((1 : ℂ) ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))) = (1 : ℂ) ⊗ₜ[ℂ] ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) := rfl
  exact hne (hval.symm.trans h1)

theorem rfcGenAct_self_eq :
    rfcGenAct vecRFC (𝟙_ (FGModuleCat.{0} ℂ)) 2 ⟨0, Nat.zero_lt_one⟩ true =
    rfcGenAct vecRFC (𝟙_ (FGModuleCat.{0} ℂ)) 2 ⟨0, Nat.zero_lt_one⟩ false := rfl

theorem rfcWordAct_nil :
    rfcWordAct vecRFC (𝟙_ (FGModuleCat.{0} ℂ)) ([] : BraidWord 1) =
    𝟙 (rfcTensorPow vecRFC (𝟙_ (FGModuleCat.{0} ℂ)) 1) := rfl

theorem rfcWordAct_nil_ne_zero :
    rfcWordAct vecRFC (𝟙_ (FGModuleCat.{0} ℂ)) ([] : BraidWord 1) ≠ 0 := by
  intro h
  have h1 : (rfcWordAct vecRFC (𝟙_ (FGModuleCat.{0} ℂ)) ([] : BraidWord 1)).hom.hom
      ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) = 0 := by
    rw [h]; exact LinearMap.zero_apply _
  have hne : ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ)) ≠ 0 := by
    intro hz
    have := congrArg (TensorProduct.lid ℂ ℂ) hz
    simp at this
  exact hne h1

private lemma rfcQtr_id_of_finrank_one (V : FGModuleCat.{0} ℂ) (hdim : Module.finrank ℂ V = 1) :
    rfcQtr vecRFC (𝟙 V) = 𝟙 (𝟙_ (FGModuleCat.{0} ℂ)) := by
  apply FGModuleCat.hom_ext; apply LinearMap.ext; intro x
  have h1 : (rfcQtr vecRFC (𝟙 V)).hom.hom (1 : ℂ) = (1 : ℂ) := by
    have hcoev := FGModuleCat.FGModuleCatCoevaluation_apply_one ℂ V
    have hsum : (rfcQtr vecRFC (𝟙 V)).hom.hom (1 : ℂ) =
        ∑ i : Module.Basis.ofVectorSpaceIndex ℂ V, (1 : ℂ) := by
      show ((FGModuleCat.FGModuleCatEvaluation ℂ V).hom.hom)
        ((vecBraided.braiding V (FGModuleCat.FGModuleCatDual ℂ V)).hom.hom
          (((𝟙 V ▷ FGModuleCat.FGModuleCatDual ℂ V).hom.hom)
            ((FGModuleCat.FGModuleCatCoevaluation ℂ V).hom.hom (1 : ℂ)))) = _
      rw [show (FGModuleCat.FGModuleCatCoevaluation ℂ V).hom.hom (1 : ℂ) =
        (FGModuleCat.FGModuleCatCoevaluation ℂ V).hom (1 : ℂ) from rfl, hcoev]
      rw [MonoidalCategory.id_whiskerRight, FGModuleCat.hom_hom_id]
      change ((FGModuleCat.FGModuleCatEvaluation ℂ V).hom.hom)
        ((vecBraided.braiding V (FGModuleCat.FGModuleCatDual ℂ V)).hom.hom
          (∑ i : Module.Basis.ofVectorSpaceIndex ℂ V,
            (Module.Basis.ofVectorSpace ℂ V) i ⊗ₜ[ℂ] (Module.Basis.ofVectorSpace ℂ V).coord i)) = _
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      let f_i : FGModuleCat.FGModuleCatDual ℂ V := (Module.Basis.ofVectorSpace ℂ V).coord i
      have hev : (FGModuleCat.FGModuleCatEvaluation ℂ V).hom (f_i ⊗ₜ[ℂ] (Module.Basis.ofVectorSpace ℂ V) i) =
          f_i.toFun ((Module.Basis.ofVectorSpace ℂ V) i) :=
        FGModuleCat.FGModuleCatEvaluation_apply ℂ V f_i ((Module.Basis.ofVectorSpace ℂ V) i)
      trans (f_i.toFun ((Module.Basis.ofVectorSpace ℂ V) i) : ℂ)
      · exact hev
      · change (Module.Basis.ofVectorSpace ℂ V).coord i ((Module.Basis.ofVectorSpace ℂ V) i) = (1 : ℂ)
        rw [Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_eq_same]
    rw [hsum, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      ← Module.finrank_eq_card_basis (Module.Basis.ofVectorSpace ℂ V), hdim, Nat.cast_one]
  let x' : ℂ := x
  have hsmul : (rfcQtr vecRFC (𝟙 V)).hom.hom (x' • (1 : ℂ)) =
      x' • (rfcQtr vecRFC (𝟙 V)).hom.hom (1 : ℂ) :=
    ((rfcQtr vecRFC (𝟙 V)).hom.hom : ℂ →ₗ[ℂ] ℂ).map_smul x' (1 : ℂ)
  simp only [smul_eq_mul, mul_one, h1] at hsmul
  exact hsmul

private lemma rfcQtr_id_unit :
    rfcQtr vecRFC (𝟙 (𝟙_ (FGModuleCat.{0} ℂ))) = 𝟙 (𝟙_ (FGModuleCat.{0} ℂ)) :=
  rfcQtr_id_of_finrank_one (𝟙_ (FGModuleCat.{0} ℂ)) (Module.finrank_self ℂ)

theorem rfcQtr_unit_test :
    rfcQtr vecRFC (𝟙 (𝟙_ (FGModuleCat.{0} ℂ))) = 𝟙 (𝟙_ (FGModuleCat.{0} ℂ)) := rfcQtr_id_unit

theorem rfcQtr_unit_ne_zero : rfcQtr vecRFC (𝟙 (𝟙_ (FGModuleCat.{0} ℂ))) ≠ 0 := by
  rw [rfcQtr_id_unit]
  intro h
  have h1 := congrArg (fun f : 𝟙_ (FGModuleCat.{0} ℂ) ⟶ 𝟙_ (FGModuleCat.{0} ℂ) =>
    (f.hom.hom : ℂ →ₗ[ℂ] ℂ) (1 : ℂ)) h
  change (1 : ℂ) = 0 at h1
  exact one_ne_zero h1

private lemma rfcScalar_id_unit :
    rfcScalar vecRFC (𝟙 (𝟙_ (FGModuleCat.{0} ℂ))) = 1 := by
  have hex : ∃ c : ℂ, 𝟙 (𝟙_ (FGModuleCat.{0} ℂ)) = c • 𝟙 (𝟙_ (FGModuleCat.{0} ℂ)) := ⟨1, by simp⟩
  have hspec := Classical.epsilon_spec hex
  have h1 := congrArg (fun f : 𝟙_ (FGModuleCat.{0} ℂ) ⟶ 𝟙_ (FGModuleCat.{0} ℂ) =>
    (f.hom.hom : ℂ →ₗ[ℂ] ℂ) (1 : ℂ)) hspec
  change (1 : ℂ) = rfcScalar vecRFC (𝟙 (𝟙_ (FGModuleCat.{0} ℂ))) * 1 at h1
  exact (mul_one _).symm.trans h1.symm

theorem rfcScalar_unit_test : rfcScalar vecRFC (𝟙 (𝟙_ (FGModuleCat.{0} ℂ))) = 1 := rfcScalar_id_unit
theorem rfcScalar_unit_ne_zero : rfcScalar vecRFC (𝟙 (𝟙_ (FGModuleCat.{0} ℂ))) ≠ 0 := by
  rw [rfcScalar_id_unit]; exact one_ne_zero

private lemma rtBraid_vec_nil : rtBraid vecPair ([] : BraidWord 1) = 1 := by
  have hdim : Module.finrank ℂ (rfcTensorPow vecRFC (𝟙_ (FGModuleCat.{0} ℂ)) 1) = 1 := by
    change Module.finrank ℂ (TensorProduct ℂ ℂ ℂ) = 1
    rw [(TensorProduct.lid ℂ ℂ).finrank_eq, Module.finrank_self]
  have hq : rfcQtr vecRFC (rfcWordAct vecRFC (𝟙_ (FGModuleCat.{0} ℂ)) ([] : BraidWord 1)) =
      𝟙 (𝟙_ (FGModuleCat.{0} ℂ)) :=
    rfcQtr_id_of_finrank_one (rfcTensorPow vecRFC (𝟙_ (FGModuleCat.{0} ℂ)) 1) hdim
  simp only [rtBraid, vecPair, wordExpSum, List.map_nil, List.sum_nil, neg_zero, zpow_zero, one_mul]
  change rfcScalar vecRFC (rfcQtr vecRFC (rfcWordAct vecRFC (𝟙_ (FGModuleCat.{0} ℂ)) ([] : BraidWord 1))) = 1
  rw [hq, rfcScalar_id_unit]

theorem rtBraid_nil_test : rtBraid vecPair ([] : BraidWord 1) = 1 := rtBraid_vec_nil
theorem rtBraid_nil_ne_zero : rtBraid vecPair ([] : BraidWord 1) ≠ 0 := by
  rw [rtBraid_vec_nil]; exact one_ne_zero

private lemma rtKnot_vec_unknot_eq (hMk : MarkovTheorem) : rtKnot vecPair unknot = 1 :=
  (rtKnot_eq_of_braid hMk vecPair [] (by simpa [wordPerm] using isSingleCycle_one_fin1)
    (orientedAmbientIsotopic_refl unknot)).trans rtBraid_vec_nil

theorem rtKnot_unknot_test (hMk : MarkovTheorem) : rtKnot vecPair unknot = 1 :=
  rtKnot_vec_unknot_eq hMk

theorem rtKnot_unknot_ne_zero (hMk : MarkovTheorem) : rtKnot vecPair unknot ≠ 0 := by
  rw [rtKnot_vec_unknot_eq hMk]; exact one_ne_zero

theorem homCountKnot_unknot (hA : ArtinBraidGroupPresentation) :
    homCountKnot unknot trivGroup = 1 := by
  rw [unknot, homCountKnot_closedBraid hA [] trivGroup (by simpa [wordPerm] using isSingleCycle_one_fin1)]
  have : Unique {f : Fin 1 → trivGroup.carrier // hurwitzWord trivGroup [] f = f} :=
    ⟨⟨⟨fun _ => PUnit.unit, rfl⟩⟩, fun ⟨f, _⟩ => Subtype.ext (funext fun _ => rfl)⟩
  exact Nat.card_unique

theorem homCountKnot_unknot_ne_zero (hA : ArtinBraidGroupPresentation) :
    homCountKnot unknot trivGroup ≠ 0 := by
  rw [homCountKnot_unknot hA]; decide

theorem artinLetter_test :
    artinLetter (n := 2) (⟨0, Nat.zero_lt_one⟩, true) (FreeGroup.of 1) = FreeGroup.of 0 := by
  simp [artinLetter]

theorem artinLetter_ne :
    artinLetter (n := 2) (⟨0, Nat.zero_lt_one⟩, true) (FreeGroup.of 1) ≠ FreeGroup.of 1 := by
  rw [artinLetter_test]; exact fun h => absurd (FreeGroup.of_injective h) (by decide)

theorem artinWord_nil : artinWord ([] : BraidWord 2) = MonoidHom.id _ := rfl

theorem artinWord_ne_id : artinWord ([(⟨0, Nat.zero_lt_one⟩, true)] : BraidWord 2) ≠ MonoidHom.id _ := fun h =>
  artinLetter_ne (DFunLike.congr_fun h (FreeGroup.of 1))

theorem mem_artinRels : (FreeGroup.of 0 * (FreeGroup.of 1)⁻¹ : FreeGroup (Fin 2)) ∈
    artinRels ([(⟨0, Nat.zero_lt_one⟩, true)] : BraidWord 2) :=
  ⟨1, congrArg (· * (FreeGroup.of 1)⁻¹) artinLetter_test⟩

theorem not_mem_artinRels_nil : (FreeGroup.of 0 : FreeGroup (Fin 1)) ∉ artinRels ([] : BraidWord 1) := by
  rintro ⟨j, hj⟩
  have h : (FreeGroup.of j * (FreeGroup.of j)⁻¹ : FreeGroup (Fin 1)) = FreeGroup.of 0 := hj
  rw [mul_inv_cancel] at h
  have h2 := congrArg (FreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ℤ)) h
  rw [map_one, FreeGroup.lift_apply_of] at h2
  exact absurd h2 (by decide)

theorem burauLetterMat_entry :
    burauLetterMat (n := 2) (⟨0, Nat.zero_lt_one⟩, true) 1 0 = 1 := by
  simp [burauLetterMat]

theorem burauLetterMat_ne_one :
    burauLetterMat (n := 2) (⟨0, Nat.zero_lt_one⟩, true) ≠ 1 := by
  intro h
  have h1 := congrFun (congrFun h 1) 0
  simp [burauLetterMat] at h1

theorem burauWordMat_nil : burauWordMat ([] : BraidWord 2) = 1 := rfl

theorem burauWordMat_singleton_ne_one :
    burauWordMat ([(⟨0, Nat.zero_lt_one⟩, true)] : BraidWord 2) ≠ 1 := by
  simpa [burauWordMat] using burauLetterMat_ne_one

theorem foxStep_test :
    foxStep (A := ℤ) (n := 2) (⟨0, Nat.zero_lt_one⟩, true) ![0, 1] 0 = -1 := by
  simp [foxStep]

theorem foxStep_ne_self :
    foxStep (A := ℤ) (n := 2) (⟨0, Nat.zero_lt_one⟩, true) ![0, 1] ≠ ![0, 1] := by
  intro h
  have h1 := congrFun h 0
  simp [foxStep] at h1

theorem foxWord_nil : foxWord (A := ℤ) ([] : BraidWord 2) ![0, 1] = ![0, 1] := rfl

theorem foxWord_singleton_ne :
    foxWord (A := ℤ) ([(⟨0, Nat.zero_lt_one⟩, true)] : BraidWord 2) ![0, 1] ≠ ![0, 1] :=
  foxStep_ne_self

theorem isRootOfUnity_one : IsRootOfUnity 1 := ⟨1, le_rfl, pow_one 1⟩

theorem not_isRootOfUnity_two : ¬ IsRootOfUnity 2 := by
  rintro ⟨d, hd, hpow⟩
  have hn := congrArg norm hpow
  rw [norm_pow, norm_one] at hn
  have h2 : (‖(2 : ℂ)‖) = 2 := by norm_num
  rw [h2] at hn
  have hgt : (1 : ℝ) < (2 : ℝ) ^ d := one_lt_pow₀ (by norm_num) (Nat.pos_iff_ne_zero.mp hd)
  linarith

theorem sameInvariant_refl :
    SameInvariant ∅ 0 Fin.elim0 Fin.elim0 unknot unknot :=
  ⟨fun _ h => False.elim (Finset.notMem_empty _ h), fun _ _ => rfl, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩

/-- Standard 2-strand braid word `σ₀³` closing to the trefoil knot. -/
def trefoilWord : BraidWord 2 :=
  [(⟨0, Nat.zero_lt_one⟩, true), (⟨0, Nat.zero_lt_one⟩, true), (⟨0, Nat.zero_lt_one⟩, true)]

private lemma trefoil_isSingleCycle : IsSingleCycle (wordPerm trefoilWord) := by
  refine ⟨by decide, fun i j => ?_⟩
  fin_cases i <;> fin_cases j
  · exact ⟨0, rfl⟩
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, rfl⟩

theorem isResolvedSingularKnot_one_crossing : IsResolvedSingularKnot 1 (fun ε => closedBraidKnotMap
    (resolveSingularBraid (n := 2) 1 (fun _ => [(⟨0, Nat.zero_lt_one⟩, true)]) (fun _ => ⟨0, Nat.zero_lt_one⟩) ε)) :=
  isResolvedSingularKnot_resolveSingularBraid _ _ (fun _ => List.cons_ne_nil _ _) trefoil_isSingleCycle

private lemma homflySlice_trefoil_ne_one : homflySliceAt (homflyBraid trefoilWord) Complex.I ≠ 1 := by
  -- Compute `homflyBraid trefoilWord` explicitly on `Fin 2` (`S_2 = {1, swap 0 1}`):
  -- `heckeWord` gives `v 1 = z`, `v (swap 0 1) = 1 + z^2`;
  -- `ocneanuTrace 2 v = z * (a⁻¹ - a) * z⁻¹ + (1 + z^2) * a⁻¹ = 2 a⁻¹ - a + a⁻¹ z^2`;
  -- `homflyBraid = a^3 * (2 a⁻¹ - a + a⁻¹ z^2) = (2 a^2 - a^4) + a^2 z^2`.
  -- Evaluating at `q = i` (`z = 2i`, `z^2 = -4`): `-2 a^2 - a^4`, whose `a^0` coeff is `0 ≠ 1`.
  have hv1 : heckeWord (fun π : Equiv.Perm (Fin 2) => if π = 1 then (1 : HomflyRing) else 0)
      trefoilWord 1 = LaurentPolynomial.T 1 := by
    simp [heckeWord, trefoilWord, heckeStep]
  have hvs : heckeWord (fun π : Equiv.Perm (Fin 2) => if π = 1 then (1 : HomflyRing) else 0)
      trefoilWord (Equiv.swap 0 1) = 1 + LaurentPolynomial.T 1 * LaurentPolynomial.T 1 := by
    simp [heckeWord, trefoilWord, heckeStep]
  have hS2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have h1ne : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1 := by decide
  have hdec1 : Equiv.Perm.decomposeFin' (1 : Equiv.Perm (Fin 2)) = (0, 1) := by
    apply Equiv.Perm.decomposeFin'.symm.injective
    simp only [Equiv.symm_apply_apply]
    decide
  have hdecs : Equiv.Perm.decomposeFin' (Equiv.swap (0 : Fin 2) 1) = (1, 1) := by
    apply Equiv.Perm.decomposeFin'.symm.injective
    simp only [Equiv.symm_apply_apply]
    decide
  have htr : ocneanuTrace 2
      (heckeWord (fun π : Equiv.Perm (Fin 2) => if π = 1 then (1 : HomflyRing) else 0) trefoilWord) =
      LaurentPolynomial.C (LaurentPolynomial.T (-1) + LaurentPolynomial.T (-1) - LaurentPolynomial.T 1) +
        LaurentPolynomial.T 2 * LaurentPolynomial.C (LaurentPolynomial.T (-1)) := by
    dsimp only [ocneanuTrace]
    rw [hS2, Finset.sum_pair h1ne, hv1, hvs]
    simp only [hdec1, hdecs, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero, Nat.sub_self,
      descGens, heckeWord, List.foldl_nil]
    have hTmul : (LaurentPolynomial.T (1 : ℤ) : HomflyRing) *
        ((LaurentPolynomial.C (LaurentPolynomial.T (-1)) - LaurentPolynomial.C (LaurentPolynomial.T 1)) *
          LaurentPolynomial.T (-1)) =
        LaurentPolynomial.C (LaurentPolynomial.T (-1)) - LaurentPolynomial.C (LaurentPolynomial.T 1) := by
      rw [← mul_assoc, mul_comm (LaurentPolynomial.T (1 : ℤ) : HomflyRing), mul_assoc,
        ← LaurentPolynomial.T_add]
      simp
    have hT2 : (LaurentPolynomial.T (1 : ℤ) : HomflyRing) * LaurentPolynomial.T 1 = LaurentPolynomial.T 2 := by
      rw [← LaurentPolynomial.T_add]; rfl
    rw [hT2, mul_one, mul_one, hTmul]
    simp only [map_add, map_sub]
    ring
  have hhb : homflyBraid trefoilWord =
      LaurentPolynomial.C (LaurentPolynomial.T 2 + LaurentPolynomial.T 2 - LaurentPolynomial.T 4) +
        LaurentPolynomial.T 2 * LaurentPolynomial.C (LaurentPolynomial.T 2) := by
    rw [homflyBraid, htr]
    have hexp : wordExpSum trefoilWord = 3 := by decide
    rw [hexp, mul_add]
    have hc1 : (LaurentPolynomial.C (LaurentPolynomial.T 3) : HomflyRing) *
        LaurentPolynomial.C (LaurentPolynomial.T (-1) + LaurentPolynomial.T (-1) - LaurentPolynomial.T 1) =
        LaurentPolynomial.C (LaurentPolynomial.T 2 + LaurentPolynomial.T 2 - LaurentPolynomial.T 4) := by
      rw [← map_mul]; congr 1
      rw [mul_sub, mul_add, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]
      rfl
    have hc2 : (LaurentPolynomial.C (LaurentPolynomial.T 3) : HomflyRing) *
        (LaurentPolynomial.T 2 * LaurentPolynomial.C (LaurentPolynomial.T (-1))) =
        LaurentPolynomial.T 2 * LaurentPolynomial.C (LaurentPolynomial.T 2) := by
      rw [← mul_assoc, mul_comm (LaurentPolynomial.C (LaurentPolynomial.T (3 : ℤ)) : HomflyRing),
        mul_assoc, ← map_mul]
      congr 2; rw [← LaurentPolynomial.T_add]; rfl
    rw [hc1, hc2]
  intro hEq
  have hc0 := congrArg (fun p : LaurentPolynomial ℂ => p.coeff 0) hEq
  rw [hhb] at hc0
  have h1c : ((1 : LaurentPolynomial ℂ).coeff 0) = 1 := by
    change (Finsupp.single (0 : ℤ) (1 : ℂ)) 0 = 1; simp
  rw [h1c] at hc0
  have hP0 : (homflySliceAt (LaurentPolynomial.C (LaurentPolynomial.T 2 + LaurentPolynomial.T 2 - LaurentPolynomial.T 4) +
      LaurentPolynomial.T 2 * LaurentPolynomial.C (LaurentPolynomial.T 2)) Complex.I).coeff 0 = 0 := by
    have hmul : (LaurentPolynomial.T (2 : ℤ) : HomflyRing) * LaurentPolynomial.C (LaurentPolynomial.T 2) =
        AddMonoidAlgebra.ofCoeff (Finsupp.single (2 : ℤ) (LaurentPolynomial.T (2 : ℤ))) := by
      rw [mul_comm, ← LaurentPolynomial.single_eq_C_mul_T]
      rfl
    have hCeq : (LaurentPolynomial.C (LaurentPolynomial.T 2 + LaurentPolynomial.T 2 - LaurentPolynomial.T 4) : HomflyRing) =
        AddMonoidAlgebra.ofCoeff (Finsupp.single (0 : ℤ) (LaurentPolynomial.T 2 + LaurentPolynomial.T 2 - LaurentPolynomial.T 4)) := rfl
    rw [homflySliceAt_add, hCeq, hmul, homflySliceAt_single, homflySliceAt_single]
    have hCmul : ∀ (p : LaurentPolynomial ℂ) (c : ℂ), (p * LaurentPolynomial.C c).coeff 0 = c * p.coeff 0 := by
      intro p c
      rw [mul_comm, ← LaurentPolynomial.smul_eq_C_mul]
      rfl
    have hadd0 : ∀ (p q : LaurentPolynomial ℂ), (p + q).coeff 0 = p.coeff 0 + q.coeff 0 := fun _ _ => rfl
    rw [hadd0, hCmul, hCmul]
    have hT0 : ∀ (k : ℤ), k ≠ 0 → (LaurentPolynomial.T k : LaurentPolynomial ℤ).coeff 0 = 0 := by
      intro k hk
      change (Finsupp.single k (1 : ℤ)) 0 = 0
      exact Finsupp.single_eq_of_ne hk.symm
    have hz1 : (AddMonoidAlgebra.ofCoeff ((LaurentPolynomial.T (2 : ℤ) + LaurentPolynomial.T 2 -
        LaurentPolynomial.T 4 : LaurentPolynomial ℤ).coeff.mapRange (Int.cast : ℤ → ℂ) Int.cast_zero)).coeff 0 = 0 := by
      change ((LaurentPolynomial.T (2 : ℤ) + LaurentPolynomial.T 2 - LaurentPolynomial.T 4 : LaurentPolynomial ℤ).coeff 0 : ℂ) = 0
      have h0 : (LaurentPolynomial.T (2 : ℤ) + LaurentPolynomial.T 2 - LaurentPolynomial.T 4 : LaurentPolynomial ℤ).coeff 0 = 0 := by
        change (LaurentPolynomial.T (2 : ℤ) : LaurentPolynomial ℤ).coeff 0 +
          (LaurentPolynomial.T (2 : ℤ) : LaurentPolynomial ℤ).coeff 0 -
          (LaurentPolynomial.T (4 : ℤ) : LaurentPolynomial ℤ).coeff 0 = 0
        rw [hT0 2 (by decide), hT0 4 (by decide)]
        norm_num
      rw [h0, Int.cast_zero]
    have hz2 : (AddMonoidAlgebra.ofCoeff ((LaurentPolynomial.T (2 : ℤ) : LaurentPolynomial ℤ).coeff.mapRange
        (Int.cast : ℤ → ℂ) Int.cast_zero)).coeff 0 = 0 := by
      change ((LaurentPolynomial.T (2 : ℤ) : LaurentPolynomial ℤ).coeff 0 : ℂ) = 0
      rw [hT0 2 (by decide), Int.cast_zero]
    rw [hz1, hz2, mul_zero, mul_zero, add_zero]
  rw [hP0] at hc0
  exact zero_ne_one hc0

theorem not_sameInvariant_trefoil (hH : HOMFLYIsotopyInvariance) :
    ¬ SameInvariant {Complex.I} 0 Fin.elim0 Fin.elim0 unknot (closedBraidKnotMap trefoilWord) := by
  intro h
  have hslice := h.1 Complex.I (Finset.mem_singleton_self _)
  rw [homflySliceKnot_unknot hH] at hslice
  have htref : homflyKnot (closedBraidKnotMap trefoilWord) = homflyBraid trefoilWord := by
    have hex : ∃ P, ∃ (n : ℕ) (w : BraidWord n), IsSingleCycle (wordPerm w) ∧
        OrientedAmbientIsotopic (closedBraidKnotMap trefoilWord) (closedBraidKnotMap w) ∧
        homflyBraid w = P :=
      ⟨homflyBraid trefoilWord, 2, trefoilWord, trefoil_isSingleCycle,
        orientedAmbientIsotopic_refl _, rfl⟩
    rcases Classical.epsilon_spec hex with ⟨n, w, hcyc, hiso, hw⟩
    unfold homflyKnot
    rw [← hw]
    exact (hH 2 n trefoilWord w trefoil_isSingleCycle hcyc hiso).symm
  rw [homflySliceKnot, htref] at hslice
  exact homflySlice_trefoil_ne_one hslice.symm

theorem mem_invariantFibre_unknot :
    unknot ∈ invariantFibre ∅ 0 Fin.elim0 Fin.elim0 1 unknot :=
  ⟨isOrientedKnot_unknot, by rw [braidIndex_unknot_eq_one], sameInvariant_refl⟩

theorem not_mem_invariantFibre_const :
    (fun _ => toS3 0 0) ∉ invariantFibre ∅ 0 Fin.elim0 Fin.elim0 1 unknot := fun h =>
  not_isOrientedKnot_const h.1

theorem mem_alexanderFibre_unknot : unknot ∈ alexanderFibre 1 unknot :=
  ⟨isOrientedKnot_unknot, by rw [braidIndex_unknot_eq_one], rfl⟩

theorem not_mem_alexanderFibre_const : (fun _ => toS3 0 0) ∉ alexanderFibre 1 unknot := fun h =>
  not_isOrientedKnot_const h.1

/-! ## 4. Tests of Section 4 definitions (Punctured sphere, MCG, curves, arcs, PMF, Farey, cusps) -/

theorem isOrientPresFixInf_refl : IsOrientPresFixInf (Homeomorph.refl (PuncturedSphere 3)) :=
  ⟨Homeomorph.refl ℂ, fun _ => rfl, fun _ => Homeomorph.refl ℂ, continuous_snd, continuous_snd, rfl, rfl⟩

/-- Inversion `z ↦ z⁻¹` on the once-punctured plane `ℂ \ {0}`, which swaps `0` and `∞`. -/
noncomputable def invPunctured1 : PuncturedSphere 1 ≃ₜ PuncturedSphere 1 where
  toFun z := ⟨z.1⁻¹, fun j => by
    fin_cases j; simp only [Nat.cast_zero]
    exact inv_ne_zero (by simpa using z.2 0)⟩
  invFun z := ⟨z.1⁻¹, fun j => by
    fin_cases j; simp only [Nat.cast_zero]
    exact inv_ne_zero (by simpa using z.2 0)⟩
  left_inv z := Subtype.ext (inv_inv z.1)
  right_inv z := Subtype.ext (inv_inv z.1)
  continuous_toFun :=
    (Continuous.inv₀ continuous_subtype_val fun z => by simpa using z.2 0).subtype_mk _
  continuous_invFun :=
    (Continuous.inv₀ continuous_subtype_val fun z => by simpa using z.2 0).subtype_mk _

theorem not_isOrientPresFixInf_inv : ¬ IsOrientPresFixInf invPunctured1 := by
  rintro ⟨fExt, hfExt, _⟩
  have hcont := Metric.continuousAt_iff.mp (fExt.continuous.continuousAt (x := (0 : ℂ))) 1 one_pos
  rcases hcont with ⟨δ, hδ, hball⟩
  rcases exists_nat_gt (max (1 / δ) (‖fExt 0‖ + 1)) with ⟨N, hN⟩
  have hNpos : (0 : ℝ) < (N + 1 : ℕ) := by positivity
  have hz : ∀ j : Fin 1, (((N + 1 : ℕ) : ℂ)⁻¹) ≠ (j.val : ℂ) := by
    intro j; fin_cases j; simp [Nat.cast_add_one_ne_zero]
  have hN1 : (N : ℝ) < (N + 1 : ℕ) := by push_cast; linarith
  have hdist : dist (((N + 1 : ℕ) : ℂ)⁻¹) 0 < δ := by
    rw [dist_zero_right, norm_inv, Complex.norm_natCast]
    have hlt : 1 / δ < ((N + 1 : ℕ) : ℝ) := lt_of_le_of_lt (le_max_left _ _) (lt_trans hN hN1)
    have hmul := (div_lt_iff₀ hδ).mp hlt
    rw [inv_lt_iff_one_lt_mul₀ hNpos]
    linarith
  have hlt1 := hball hdist
  have hval : fExt (((N + 1 : ℕ) : ℂ)⁻¹) = ((N + 1 : ℕ) : ℂ) := by
    have := hfExt ⟨((N + 1 : ℕ) : ℂ)⁻¹, hz⟩
    simpa [invPunctured1] using this
  rw [hval, dist_eq_norm] at hlt1
  have htri : ‖((N + 1 : ℕ) : ℂ)‖ - ‖fExt 0‖ ≤ ‖((N + 1 : ℕ) : ℂ) - fExt 0‖ := norm_sub_norm_le _ _
  have hgt : ‖fExt 0‖ + 1 < ((N + 1 : ℕ) : ℝ) := lt_of_le_of_lt (le_max_right _ _) (lt_trans hN hN1)
  rw [Complex.norm_natCast] at htri
  linarith

theorem isotopicFixInf_refl :
    IsotopicFixInf (Homeomorph.refl (PuncturedSphere 3)) (Homeomorph.refl (PuncturedSphere 3)) :=
  ⟨fun _ => Homeomorph.refl _, continuous_snd, continuous_snd, fun _ => isOrientPresFixInf_refl, rfl, rfl⟩

theorem not_isotopicFixInf_inv :
    ¬ IsotopicFixInf (Homeomorph.refl (PuncturedSphere 1)) invPunctured1 := by
  rintro ⟨H, _, _, hOP, _, h1⟩
  exact not_isOrientPresFixInf_inv (h1 ▸ hOP 1)

private lemma isOrientPresFixInf_symm {n : ℕ} {f : PuncturedSphere n ≃ₜ PuncturedSphere n}
    (hf : IsOrientPresFixInf f) : IsOrientPresFixInf f.symm := by
  rcases hf with ⟨fExt, hfExt, H, hH1, hH2, hH0, hH1'⟩
  refine ⟨fExt.symm, fun z => ?_, fun t => (H t).symm, hH2, hH1, by simp [hH0], by simp [hH1']⟩
  have := hfExt (f.symm z)
  rw [Homeomorph.apply_symm_apply] at this
  exact fExt.symm_apply_eq.mpr this.symm

private lemma isotopicFixInf_equiv (n : ℕ) :
    Equivalence (fun f g : {f : PuncturedSphere n ≃ₜ PuncturedSphere n // IsOrientPresFixInf f} =>
      IsotopicFixInf f.1 g.1) := by
  refine ⟨fun f => ⟨fun _ => f.1, f.1.continuous.comp continuous_snd,
      f.1.symm.continuous.comp continuous_snd, fun _ => f.2, rfl, rfl⟩,
    fun {f g} ⟨H, h1, h2, hOP, h0, h1'⟩ =>
      ⟨fun t => H (unitInterval.symm t),
        h1.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd),
        h2.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd),
        fun t => hOP _, by simp [h1'], by simp [h0]⟩,
    fun {f g k} ⟨H₁, h11, h12, hOP1, h10, h11'⟩ ⟨H₂, h21, h22, hOP2, h20, h21'⟩ => ?_⟩
  -- Concatenate `H₁` on `[0, 1/2]` and `H₂` on `[1/2, 1]`
  let step1 (t : unitInterval) : unitInterval :=
    ⟨min (2 * t.1) 1, le_min (by linarith [t.2.1]) zero_le_one, min_le_right _ _⟩
  let step2 (t : unitInterval) : unitInterval :=
    ⟨max (2 * t.1 - 1) 0, le_max_right _ _, max_le (by linarith [t.2.2]) zero_le_one⟩
  have hs1 : Continuous step1 :=
    ((continuous_const.mul continuous_subtype_val).min continuous_const).subtype_mk _
  have hs2 : Continuous step2 :=
    (((continuous_const.mul continuous_subtype_val).sub continuous_const).max continuous_const).subtype_mk _
  let K (t : unitInterval) : PuncturedSphere n ≃ₜ PuncturedSphere n :=
    if t.1 ≤ 1 / 2 then H₁ (step1 t) else H₂ (step2 t)
  have hKeq : ∀ (t : unitInterval), t.1 = 1 / 2 → H₁ (step1 t) = H₂ (step2 t) := by
    intro t ht
    have h1 : step1 t = 1 := Subtype.ext (by simp [step1, ht])
    have h2 : step2 t = 0 := Subtype.ext (by simp [step2, ht])
    rw [h1, h2, h11', h20]
  have hKcont : Continuous (fun p : unitInterval × PuncturedSphere n => K p.1 p.2) := by
    have hEq : (fun p : unitInterval × PuncturedSphere n => K p.1 p.2) =
        fun p => if p.1.1 ≤ (1 / 2 : ℝ) then H₁ (step1 p.1) p.2 else H₂ (step2 p.1) p.2 := by
      funext p; dsimp [K]; split_ifs <;> rfl
    rw [hEq]
    refine Continuous.if_le
      (h11.comp ((hs1.comp continuous_fst).prodMk continuous_snd))
      (h21.comp ((hs2.comp continuous_fst).prodMk continuous_snd))
      (continuous_subtype_val.comp continuous_fst) continuous_const ?_
    intro p hp; exact congrArg (fun e : PuncturedSphere n ≃ₜ PuncturedSphere n => e p.2) (hKeq p.1 hp)
  have hKsymm : Continuous (fun p : unitInterval × PuncturedSphere n => (K p.1).symm p.2) := by
    have hEq : (fun p : unitInterval × PuncturedSphere n => (K p.1).symm p.2) =
        fun p => if p.1.1 ≤ (1 / 2 : ℝ) then (H₁ (step1 p.1)).symm p.2 else (H₂ (step2 p.1)).symm p.2 := by
      funext p; dsimp [K]; split_ifs <;> rfl
    rw [hEq]
    refine Continuous.if_le
      (h12.comp ((hs1.comp continuous_fst).prodMk continuous_snd))
      (h22.comp ((hs2.comp continuous_fst).prodMk continuous_snd))
      (continuous_subtype_val.comp continuous_fst) continuous_const ?_
    intro p hp; exact congrArg (fun e : PuncturedSphere n ≃ₜ PuncturedSphere n => e.symm p.2) (hKeq p.1 hp)
  refine ⟨K, hKcont, hKsymm, fun t => by
      dsimp only [K]; split_ifs
      · exact hOP1 _
      · exact hOP2 _, ?_, ?_⟩
  · have h0le : (0 : unitInterval).1 ≤ (1 / 2 : ℝ) := by norm_num
    have hs0 : step1 0 = 0 := Subtype.ext (by simp [step1])
    simp only [K, h0le, ↓reduceIte, hs0, h10]
  · have hnot : ¬ ((1 : unitInterval).1 ≤ (1 / 2 : ℝ)) := by norm_num
    have hs1' : step2 1 = 1 := Subtype.ext (by simp [step2]; norm_num)
    simp only [K, hnot, ↓reduceIte, hs1', h21']

private lemma isOrientPresFixInf_trans {n : ℕ} {f g : PuncturedSphere n ≃ₜ PuncturedSphere n}
    (hf : IsOrientPresFixInf f) (hg : IsOrientPresFixInf g) : IsOrientPresFixInf (f.trans g) := by
  rcases hf with ⟨fExt, hfExt, H1, hH11, hH12, hH10, hH11'⟩
  rcases hg with ⟨gExt, hgExt, H2, hH21, hH22, hH20, hH21'⟩
  refine ⟨fExt.trans gExt, fun z => by dsimp; rw [hfExt, hgExt],
    fun t => (H1 t).trans (H2 t),
    hH21.comp (continuous_fst.prodMk hH11),
    hH12.comp (continuous_fst.prodMk hH22),
    by ext z; simp [hH10, hH20], by ext z; simp [hH11', hH21']⟩

private lemma isOrientPresFixInf_refl_n (n : ℕ) :
    IsOrientPresFixInf (Homeomorph.refl (PuncturedSphere n)) :=
  ⟨Homeomorph.refl ℂ, fun _ => rfl, fun _ => Homeomorph.refl ℂ, continuous_snd, continuous_snd, rfl, rfl⟩

private lemma fExt_perm_punctures {n : ℕ} {f : PuncturedSphere n ≃ₜ PuncturedSphere n}
    {fExt : ℂ ≃ₜ ℂ} (hfExt : ∀ z : PuncturedSphere n, fExt z.1 = (f z).1) :
    ∃ π : Equiv.Perm (Fin n), ∀ j : Fin n, fExt (j.val : ℂ) = ((π j).val : ℂ) := by
  have hmap : ∀ j : Fin n, ∃ k : Fin n, fExt (j.val : ℂ) = (k.val : ℂ) := by
    intro j
    by_contra h
    push Not at h
    let w : PuncturedSphere n := ⟨fExt (j.val : ℂ), h⟩
    have h1 : fExt (f.symm w).1 = fExt (j.val : ℂ) := by
      rw [hfExt (f.symm w), Homeomorph.apply_symm_apply]
    exact (f.symm w).2 j (fExt.injective h1)
  let g : Fin n → Fin n := fun j => (hmap j).choose
  have hg : ∀ j : Fin n, fExt (j.val : ℂ) = ((g j).val : ℂ) := fun j => (hmap j).choose_spec
  have hinj : Function.Injective g := fun j₁ j₂ heq => by
    have h1 : fExt (j₁.val : ℂ) = fExt (j₂.val : ℂ) := by rw [hg, hg, heq]
    have h2 : (j₁.val : ℂ) = (j₂.val : ℂ) := fExt.injective h1
    exact Fin.ext (Nat.cast_injective h2)
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hinj), hg⟩

private lemma homeo_complex_proper (fExt : ℂ ≃ₜ ℂ) (R : ℝ) :
    ∃ R' : ℝ, ∀ w : ℂ, R' < ‖w‖ → R < ‖fExt w‖ := by
  have hcomp : IsCompact (fExt.symm '' Metric.closedBall (0 : ℂ) R) :=
    (isCompact_closedBall (0 : ℂ) R).image fExt.symm.continuous
  rcases hcomp.isBounded.subset_closedBall (0 : ℂ) with ⟨R', hR'⟩
  refine ⟨R', fun w hw => ?_⟩
  by_contra hle
  push Not at hle
  have hmem : w ∈ fExt.symm '' Metric.closedBall (0 : ℂ) R :=
    ⟨fExt w, by simpa [Metric.mem_closedBall, dist_zero_right] using hle, fExt.symm_apply_apply w⟩
  have hle' : ‖w‖ ≤ R' := by simpa [Metric.mem_closedBall, dist_zero_right] using hR' hmem
  linarith

private lemma curveEncloses_comp {n : ℕ} {f : PuncturedSphere n ≃ₜ PuncturedSphere n}
    {fExt : ℂ ≃ₜ ℂ} (hfExt : ∀ z : PuncturedSphere n, fExt z.1 = (f z).1)
    {π : Equiv.Perm (Fin n)} (hπ : ∀ j : Fin n, fExt (j.val : ℂ) = ((π j).val : ℂ))
    (γ : Circle → PuncturedSphere n) (j : Fin n) :
    curveEncloses (f ∘ γ) (π j) ↔ curveEncloses γ j := by
  have hrange : Set.range (fun t => ((f ∘ γ) t).1) = fExt '' Set.range (fun t => (γ t).1) := by
    ext w; constructor
    · rintro ⟨t, rfl⟩; exact ⟨(γ t).1, ⟨t, rfl⟩, hfExt (γ t)⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, (hfExt (γ t)).symm⟩
  let eU : {z : ℂ // z ∉ Set.range (fun t => (γ t).1)} ≃ₜ {z : ℂ // z ∉ Set.range (fun t => ((f ∘ γ) t).1)} :=
    { toFun := fun z => ⟨fExt z.1, by rw [hrange]; rintro ⟨u, hu, heq⟩; exact z.2 (fExt.injective heq ▸ hu)⟩
      invFun := fun z => ⟨fExt.symm z.1, fun hu => z.2 (hrange.superset ⟨_, hu, fExt.apply_symm_apply _⟩)⟩
      left_inv := fun z => Subtype.ext (fExt.symm_apply_apply z.1)
      right_inv := fun z => Subtype.ext (fExt.apply_symm_apply z.1)
      continuous_toFun := by
        apply Continuous.subtype_mk
        exact fExt.continuous.comp continuous_subtype_val
      continuous_invFun := by
        apply Continuous.subtype_mk
        exact fExt.symm.continuous.comp continuous_subtype_val }
  constructor
  · intro h hj R
    rcases homeo_complex_proper fExt.symm R with ⟨R', hR'⟩
    have hπj : ((π j).val : ℂ) ∉ Set.range (fun t => ((f ∘ γ) t).1) := by
      rw [← hπ j, hrange]; rintro ⟨u, hu, heq⟩; exact hj (fExt.injective heq ▸ hu)
    rcases h hπj R' with ⟨w', hw', hno⟩
    refine ⟨fExt.symm w', hR' w' hw', fun hw hjoin => ?_⟩
    have hjoin' : JoinedIn Set.univ (eU ⟨(j.val : ℂ), hj⟩) (eU ⟨fExt.symm w', hw⟩) := by
      rcases hjoin with ⟨p, _⟩
      exact ⟨p.map eU.continuous, fun _ => trivial⟩
    have h1 : eU ⟨(j.val : ℂ), hj⟩ = ⟨((π j).val : ℂ), hπj⟩ := Subtype.ext (hπ j)
    have h2 : eU ⟨fExt.symm w', hw⟩ = ⟨w', by
        intro hmem; rw [hrange] at hmem; rcases hmem with ⟨u, hu, heq⟩
        exact hw (by rw [← heq, fExt.symm_apply_apply]; exact hu)⟩ := Subtype.ext (fExt.apply_symm_apply w')
    rw [h1, h2] at hjoin'
    exact hno _ hjoin'
  · intro h hπj R
    rcases homeo_complex_proper fExt R with ⟨R', hR'⟩
    have hj : (j.val : ℂ) ∉ Set.range (fun t => (γ t).1) := by
      intro hu; apply hπj; rw [← hπ j, hrange]; exact ⟨_, hu, rfl⟩
    rcases h hj R' with ⟨w, hw, hno⟩
    refine ⟨fExt w, hR' w hw, fun hfw hjoin => ?_⟩
    have hjoin' : JoinedIn Set.univ (eU.symm ⟨((π j).val : ℂ), hπj⟩) (eU.symm ⟨fExt w, hfw⟩) := by
      rcases hjoin with ⟨p, _⟩
      exact ⟨p.map eU.symm.continuous, fun _ => trivial⟩
    have h1 : eU.symm ⟨((π j).val : ℂ), hπj⟩ = ⟨(j.val : ℂ), hj⟩ :=
      Subtype.ext (fExt.symm_apply_eq.mpr (hπ j).symm)
    have h2 : eU.symm ⟨fExt w, hfw⟩ = ⟨w, fun hu => hfw (by rw [hrange]; exact ⟨_, hu, rfl⟩)⟩ :=
      Subtype.ext (fExt.symm_apply_apply w)
    rw [h1, h2] at hjoin'
    exact hno _ hjoin'

private lemma isEssentialCurve_comp {n : ℕ} {f : PuncturedSphere n ≃ₜ PuncturedSphere n}
    (hf : IsOrientPresFixInf f) {γ : Circle → PuncturedSphere n} (hγ : IsEssentialCurve γ) :
    IsEssentialCurve (f ∘ γ) := by
  rcases hf with ⟨fExt, hfExt, _⟩
  rcases fExt_perm_punctures hfExt with ⟨π, hπ⟩
  refine ⟨f.isEmbedding.comp hγ.1, ?_, ?_⟩
  · rcases hγ.2.1 with ⟨j₁, j₂, hne, h1, h2⟩
    exact ⟨π j₁, π j₂, fun h => hne (π.injective h),
      (curveEncloses_comp hfExt hπ γ j₁).mpr h1, (curveEncloses_comp hfExt hπ γ j₂).mpr h2⟩
  · rcases hγ.2.2 with ⟨j, hj⟩
    exact ⟨π j, mt (curveEncloses_comp hfExt hπ γ j).mp hj⟩

private lemma curveIsotopic_equiv (n : ℕ) :
    Equivalence (CurveIsotopic (n := n)) := by
  refine ⟨fun γ => ⟨Homeomorph.refl _, Homeomorph.refl Circle, (isotopicFixInf_equiv n).refl ⟨_, isOrientPresFixInf_refl_n n⟩, fun _ => rfl⟩,
    fun {γ₁ γ₂} ⟨f, φ, hiso, hact⟩ => ?_,
    fun {γ₁ γ₂ γ₃} ⟨f₁, φ₁, hiso₁, hact₁⟩ ⟨f₂, φ₂, hiso₂, hact₂⟩ => ?_⟩
  · rcases hiso with ⟨H, h1, h2, hOP, h0, h1'⟩
    refine ⟨f.symm, φ.symm, ⟨fun t => (H t).symm, h2, h1, fun t => isOrientPresFixInf_symm (hOP t),
      by simp [h0], by simp [h1']⟩, fun z => ?_⟩
    have := hact (φ.symm z); rw [Homeomorph.apply_symm_apply] at this
    exact f.symm_apply_eq.mpr this.symm
  · rcases hiso₁ with ⟨H₁, h11, h12, hOP1, h10, h11'⟩
    rcases hiso₂ with ⟨H₂, h21, h22, hOP2, h20, h21'⟩
    refine ⟨f₁.trans f₂, φ₁.trans φ₂, ⟨fun t => (H₁ t).trans (H₂ t),
      h21.comp (continuous_fst.prodMk h11), h12.comp (continuous_fst.prodMk h22),
      fun t => isOrientPresFixInf_trans (hOP1 t) (hOP2 t),
      by ext z; simp [h10, h20], by ext z; simp [h11', h21']⟩, fun z => by dsimp; rw [hact₁, hact₂]⟩

private abbrev modRel (n : ℕ) :=
  fun f g : {f : PuncturedSphere n ≃ₜ PuncturedSphere n // IsOrientPresFixInf f} => IsotopicFixInf f.1 g.1

private lemma modActCurve_mk {n : ℕ} (f : {f : PuncturedSphere n ≃ₜ PuncturedSphere n // IsOrientPresFixInf f})
    (γ : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ}) :
    modActCurve (Quot.mk (modRel n) f) (Quot.mk CurveIsotopic γ) =
      Quot.mk CurveIsotopic ⟨f.1 ∘ γ.1, isEssentialCurve_comp f.2 γ.2⟩ := by
  have hex : ∃ c', ∃ (f' : {f : PuncturedSphere n ≃ₜ PuncturedSphere n // IsOrientPresFixInf f})
      (γ₁ γ₂ : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ}),
      Quot.mk (modRel n) f' = Quot.mk (modRel n) f ∧ Quot.mk CurveIsotopic γ₁ = Quot.mk CurveIsotopic γ ∧
      Quot.mk CurveIsotopic γ₂ = c' ∧ ∀ z, f'.1 (γ₁.1 z) = γ₂.1 z :=
    ⟨Quot.mk CurveIsotopic ⟨f.1 ∘ γ.1, isEssentialCurve_comp f.2 γ.2⟩, f, γ,
      ⟨f.1 ∘ γ.1, isEssentialCurve_comp f.2 γ.2⟩, rfl, rfl, rfl, fun _ => rfl⟩
  simp only [modActCurve, hex, ↓reduceDIte]
  rcases Classical.choose_spec hex with ⟨f', γ₁, γ₂, hf', hγ₁, hγ₂, hact⟩
  rw [← hγ₂]
  have hisoF : IsotopicFixInf f'.1 f.1 := Quotient.exact (s := ⟨_, isotopicFixInf_equiv n⟩) hf'
  have hisoC : CurveIsotopic γ₁ γ := Quotient.exact (s := ⟨_, curveIsotopic_equiv n⟩) hγ₁
  rcases hisoF with ⟨Hf, hHf1, hHf2, hOPf, hHf0, hHf1'⟩
  rcases hisoC with ⟨h, φ, ⟨Hh, hHh1, hHh2, hOPh, hHh0, hHh1'⟩, hγact⟩
  apply Quot.sound
  refine ⟨f'.1.symm.trans (h.trans f.1), φ,
    ⟨fun t => f'.1.symm.trans ((Hh t).trans (Hf t)),
      hHf1.comp (continuous_fst.prodMk (hHh1.comp (continuous_fst.prodMk (f'.1.symm.continuous.comp continuous_snd)))),
      f'.1.continuous.comp (hHh2.comp (continuous_fst.prodMk hHf2)),
      fun t => isOrientPresFixInf_trans (isOrientPresFixInf_symm f'.2) (isOrientPresFixInf_trans (hOPh t) (hOPf t)),
      by ext z; simp [hHh0, hHf0], by ext z; simp [hHh1', hHf1']⟩,
    fun z => by dsimp; rw [← hact z, Homeomorph.symm_apply_apply, hγact z]⟩

private lemma modInv_mk {n : ℕ} (f : {f : PuncturedSphere n ≃ₜ PuncturedSphere n // IsOrientPresFixInf f}) :
    modInv (Quot.mk (modRel n) f) = Quot.mk (modRel n) ⟨f.1.symm, isOrientPresFixInf_symm f.2⟩ := by
  have hex : ∃ b : ModGroup n, ∃ f' g' : {f : PuncturedSphere n ≃ₜ PuncturedSphere n // IsOrientPresFixInf f},
      Quot.mk (modRel n) f' = Quot.mk (modRel n) f ∧ Quot.mk (modRel n) g' = b ∧ g'.1 = f'.1.symm :=
    ⟨Quot.mk (modRel n) ⟨f.1.symm, isOrientPresFixInf_symm f.2⟩, f, ⟨f.1.symm, isOrientPresFixInf_symm f.2⟩, rfl, rfl, rfl⟩
  simp only [modInv, hex, ↓reduceDIte]
  rcases Classical.choose_spec hex with ⟨f', g', hf', hg', hgf⟩
  rw [← hg']
  have hiso : IsotopicFixInf f'.1 f.1 := Quotient.exact (s := ⟨_, isotopicFixInf_equiv n⟩) hf'
  rcases hiso with ⟨H, h1, h2, hOP, h0, h1'⟩
  exact Quot.sound ⟨fun t => (H t).symm, h2, h1, fun t => isOrientPresFixInf_symm (hOP t),
    by dsimp; rw [h0, hgf], by dsimp; rw [h1']⟩

private lemma modActCurve_one_eq {n : ℕ} (a : Curve n) : modActCurve (modOne n) a = a := by
  rcases Quot.exists_rep a with ⟨γ, rfl⟩
  change modActCurve (Quot.mk _ ⟨Homeomorph.refl _, isOrientPresFixInf_refl_n n⟩) (Quot.mk _ γ) = Quot.mk _ γ
  rw [modActCurve_mk]
  rfl

private lemma modActCurve_inv_left {n : ℕ} (g : ModGroup n) (a : Curve n) :
    modActCurve (modInv g) (modActCurve g a) = a := by
  rcases Quot.exists_rep g with ⟨f, rfl⟩
  rcases Quot.exists_rep a with ⟨γ, rfl⟩
  rw [modInv_mk, modActCurve_mk, modActCurve_mk]
  congr 1; apply Subtype.ext; funext z; exact f.1.symm_apply_apply (γ.1 z)

private lemma modActCurve_inv_right {n : ℕ} (g : ModGroup n) (a : Curve n) :
    modActCurve g (modActCurve (modInv g) a) = a := by
  rcases Quot.exists_rep g with ⟨f, rfl⟩
  rcases Quot.exists_rep a with ⟨γ, rfl⟩
  rw [modInv_mk, modActCurve_mk, modActCurve_mk]
  congr 1; apply Subtype.ext; funext z; exact f.1.apply_symm_apply (γ.1 z)

private lemma geomInter_modActCurve {n : ℕ} (g : ModGroup n) (a b : Curve n) :
    geomInter (modActCurve g a) (modActCurve g b) = geomInter a b := by
  have hle : ∀ (g' : ModGroup n) (x y : Curve n), geomInter (modActCurve g' x) (modActCurve g' y) ≤ geomInter x y := by
    intro g' x y
    rcases Quot.exists_rep g' with ⟨f, rfl⟩
    unfold geomInter
    by_cases hne : {k : ℕ | ∃ (γ₁ γ₂ : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ}),
        Quot.mk _ γ₁ = x ∧ Quot.mk _ γ₂ = y ∧ (Set.range γ₁.1 ∩ Set.range γ₂.1).Finite ∧
        Nat.card (Set.range γ₁.1 ∩ Set.range γ₂.1 : Set (PuncturedSphere n)) = k}.Nonempty
    · apply le_csInf hne
      rintro k ⟨γ₁, γ₂, h1, h2, hfin, hcard⟩
      apply Nat.sInf_le
      refine ⟨⟨f.1 ∘ γ₁.1, isEssentialCurve_comp f.2 γ₁.2⟩, ⟨f.1 ∘ γ₂.1, isEssentialCurve_comp f.2 γ₂.2⟩,
        by rw [← h1, modActCurve_mk], by rw [← h2, modActCurve_mk], ?_, ?_⟩
      · have heq : Set.range (f.1 ∘ γ₁.1) ∩ Set.range (f.1 ∘ γ₂.1) = f.1 '' (Set.range γ₁.1 ∩ Set.range γ₂.1) := by
          rw [Set.range_comp, Set.range_comp, ← Set.image_inter f.1.injective]
        rw [heq]; exact hfin.image _
      · have heq : Set.range (f.1 ∘ γ₁.1) ∩ Set.range (f.1 ∘ γ₂.1) = f.1 '' (Set.range γ₁.1 ∩ Set.range γ₂.1) := by
          rw [Set.range_comp, Set.range_comp, ← Set.image_inter f.1.injective]
        rw [heq, Nat.card_image_of_injective f.1.injective, hcard]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty]
      -- If the RHS set is empty, so is the LHS set by applying `f.symm`:
      have hne' : ¬ {k : ℕ | ∃ (γ₁ γ₂ : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ}),
          Quot.mk _ γ₁ = modActCurve (Quot.mk _ f) x ∧ Quot.mk _ γ₂ = modActCurve (Quot.mk _ f) y ∧
          (Set.range γ₁.1 ∩ Set.range γ₂.1).Finite ∧
          Nat.card (Set.range γ₁.1 ∩ Set.range γ₂.1 : Set (PuncturedSphere n)) = k}.Nonempty := by
        rintro ⟨k, γ₁, γ₂, h1, h2, hfin, hcard⟩
        apply hne
        refine ⟨k, ⟨f.1.symm ∘ γ₁.1, isEssentialCurve_comp (isOrientPresFixInf_symm f.2) γ₁.2⟩,
          ⟨f.1.symm ∘ γ₂.1, isEssentialCurve_comp (isOrientPresFixInf_symm f.2) γ₂.2⟩, ?_, ?_, ?_, ?_⟩
        · have := modActCurve_mk ⟨f.1.symm, isOrientPresFixInf_symm f.2⟩ γ₁
          rw [← modInv_mk, h1, modActCurve_inv_left] at this; exact this.symm
        · have := modActCurve_mk ⟨f.1.symm, isOrientPresFixInf_symm f.2⟩ γ₂
          rw [← modInv_mk, h2, modActCurve_inv_left] at this; exact this.symm
        · have heq : Set.range (f.1.symm ∘ γ₁.1) ∩ Set.range (f.1.symm ∘ γ₂.1) =
              f.1.symm '' (Set.range γ₁.1 ∩ Set.range γ₂.1) := by
            rw [Set.range_comp, Set.range_comp, ← Set.image_inter f.1.symm.injective]
          rw [heq]; exact hfin.image _
        · have heq : Set.range (f.1.symm ∘ γ₁.1) ∩ Set.range (f.1.symm ∘ γ₂.1) =
              f.1.symm '' (Set.range γ₁.1 ∩ Set.range γ₂.1) := by
            rw [Set.range_comp, Set.range_comp, ← Set.image_inter f.1.symm.injective]
          rw [heq, Nat.card_image_of_injective f.1.symm.injective, hcard]
      rw [Set.not_nonempty_iff_eq_empty.mp hne', Nat.sInf_empty]
  exact le_antisymm (hle g a b) (by simpa [modActCurve_inv_left] using hle (modInv g) (modActCurve g a) (modActCurve g b))

private lemma modActCurve_dist {n : ℕ} (g : ModGroup n) (a b : Curve n) :
    (CurveGraph n).dist (modActCurve g a) (modActCurve g b) = (CurveGraph n).dist a b := by
  have hadj : ∀ (g' : ModGroup n) (u v : Curve n), (CurveGraph n).Adj u v →
      (CurveGraph n).Adj (modActCurve g' u) (modActCurve g' v) := by
    intro g' u v ⟨hne, h⟩
    refine ⟨fun heq => hne (by have := congrArg (modActCurve (modInv g')) heq; simpa [modActCurve_inv_left] using this), ?_⟩
    simpa [geomInter_modActCurve] using h
  have hmap : ∀ (g' : ModGroup n) (u v : Curve n),
      (CurveGraph n).dist (modActCurve g' u) (modActCurve g' v) ≤ (CurveGraph n).dist u v := by
    intro g' u v
    by_cases hr : (CurveGraph n).Reachable u v
    · rcases hr.exists_walk_length_eq_dist with ⟨p, hp⟩
      rw [← hp]
      let fHom : CurveGraph n →g CurveGraph n := ⟨modActCurve g', fun h => hadj g' _ _ h⟩
      simpa [fHom] using (CurveGraph n).dist_le (p.map fHom)
    · have hr' : ¬ (CurveGraph n).Reachable (modActCurve g' u) (modActCurve g' v) := by
        intro h'; apply hr
        rcases h' with ⟨p⟩
        let fHom : CurveGraph n →g CurveGraph n := ⟨modActCurve (modInv g'), fun h => hadj (modInv g') _ _ h⟩
        exact ⟨by simpa [fHom, modActCurve_inv_left] using p.map fHom⟩
      rw [SimpleGraph.dist_eq_zero_of_not_reachable hr, SimpleGraph.dist_eq_zero_of_not_reachable hr']
  exact le_antisymm (hmap g a b) (by simpa [modActCurve_inv_left] using hmap (modInv g) (modActCurve g a) (modActCurve g b))

private lemma projFuncRel_equiv (n : ℕ) : Equivalence (ProjFuncRel n) :=
  ⟨fun _ => ⟨1, one_pos, fun _ => by simp⟩,
   fun ⟨r, hr, h⟩ => ⟨r⁻¹, inv_pos.mpr hr, fun c => by rw [h c, inv_mul_cancel_left₀ hr.ne']⟩,
   fun ⟨r₁, hr₁, h₁⟩ ⟨r₂, hr₂, h₂⟩ => ⟨r₂ * r₁, mul_pos hr₂ hr₁, fun c => by rw [h₂ c, h₁ c, mul_assoc]⟩⟩

private lemma modActPMF_curveToProj {n : ℕ} (g : ModGroup n) (a : Curve n)
    (hne : curveToProj a ≠ zeroProjFunc n) (hne' : curveToProj (modActCurve g a) ≠ zeroProjFunc n) :
    (modActPMF g ⟨curveToProj a, hne, subset_closure (Set.mem_range_self a)⟩).1 =
      curveToProj (modActCurve g a) := by
  let Fa : PMF n := ⟨curveToProj a, hne, subset_closure (Set.mem_range_self a)⟩
  let Fga : PMF n := ⟨curveToProj (modActCurve g a), hne', subset_closure (Set.mem_range_self (modActCurve g a))⟩
  have hex : ∃ F' : PMF n, ∃ f f', Quot.mk _ f = Fa.1 ∧ Quot.mk _ f' = F'.1 ∧
      ∀ c, f'.1 c = f.1 (modActCurve (modInv g) c) := by
    refine ⟨Fga, ⟨fun b => (geomInter a b : ℝ), fun _ => Nat.cast_nonneg _⟩,
      ⟨fun b => (geomInter (modActCurve g a) b : ℝ), fun _ => Nat.cast_nonneg _⟩, rfl, rfl, fun c => ?_⟩
    have hgi := geomInter_modActCurve g a (modActCurve (modInv g) c)
    rw [modActCurve_inv_right] at hgi
    dsimp only; exact_mod_cast hgi
  change (modActPMF g Fa).1 = Fga.1
  simp only [modActPMF, hex, ↓reduceDIte]
  rcases Classical.choose_spec hex with ⟨f, f', hf, hf', hact⟩
  rw [← hf']
  have hrel : ProjFuncRel n ⟨fun b => (geomInter a b : ℝ), fun _ => Nat.cast_nonneg _⟩ f :=
    Quotient.exact (s := ⟨_, projFuncRel_equiv n⟩) hf.symm
  rcases hrel with ⟨r, hr, hrf⟩
  apply (Quot.sound (r := ProjFuncRel n) ?_).symm
  refine ⟨r, hr, fun c => ?_⟩
  rw [hact c, hrf (modActCurve (modInv g) c)]
  have hgi := geomInter_modActCurve g a (modActCurve (modInv g) c)
  rw [modActCurve_inv_right] at hgi
  simp [hgi]

private lemma modActPMF_one_eq {n : ℕ} (F : PMF n) : modActPMF (modOne n) F = F := by
  rcases Quot.exists_rep F.1 with ⟨f, hf⟩
  have hinv1 : modInv (modOne n) = modOne n := by
    change modInv (Quot.mk _ ⟨Homeomorph.refl _, isOrientPresFixInf_refl_n n⟩) = modOne n
    rw [modInv_mk]; rfl
  have hex : ∃ F' : PMF n, ∃ f₁ f₂, Quot.mk _ f₁ = F.1 ∧ Quot.mk _ f₂ = F'.1 ∧
      ∀ c, f₂.1 c = f₁.1 (modActCurve (modInv (modOne n)) c) :=
    ⟨F, f, f, hf, hf, fun c => by rw [hinv1, modActCurve_one_eq]⟩
  simp only [modActPMF, hex, ↓reduceDIte]
  rcases Classical.choose_spec hex with ⟨f₁, f₂, hf₁, hf₂, hact⟩
  apply Subtype.ext
  rw [← hf₂, ← hf₁]
  congr 1; apply Subtype.ext; funext c
  rw [hact c, hinv1, modActCurve_one_eq]

theorem modOne_eq_self : modOne 3 = modOne 3 := rfl

theorem not_forall_eq_modOne (hPA : ThurstonPennerPseudoAnosov) (hBr : BirmanBraidMappingClass) :
    ¬ ∀ g : ModGroup 3, modOne 3 = g := by
  intro hall
  rcases hPA 3 le_rfl with ⟨g, hg⟩
  rcases hBr 3 le_rfl with ⟨_, _, hnil, hcat, _, _⟩
  apply hg.1 ⟨1, le_rfl, ?_⟩
  rw [← hall g]
  have hm := hcat [] []
  simp only [List.append_nil, hnil] at hm
  simpa using hm.symm

theorem modMul_one_one (hBr : BirmanBraidMappingClass) :
    modMul (modOne 3) (modOne 3) = modOne 3 := by
  rcases hBr 3 le_rfl with ⟨_, _, hnil, hcat, _, _⟩
  have hm := hcat [] []
  simp only [List.append_nil, hnil] at hm
  exact hm.symm

theorem not_forall_modMul_eq_one (hPA : ThurstonPennerPseudoAnosov) (hBr : BirmanBraidMappingClass) :
    ¬ ∀ g : ModGroup 3, modMul (modOne 3) g = modOne 3 := by
  intro hall
  rcases hPA 3 le_rfl with ⟨g, hg⟩
  rcases hBr 3 le_rfl with ⟨_, _, hnil, hcat, hsurj, _⟩
  rcases hsurj g with ⟨w, rfl⟩
  have heq := hall (braidWordToMod w)
  have hm := hcat w []
  rw [List.append_nil, hnil] at hm
  rw [← hm] at heq
  exact hg.1 ⟨1, le_rfl, by
    rw [heq]
    have h11 := hcat [] []; simp only [List.append_nil, hnil] at h11; simpa using h11.symm⟩

theorem modInv_one : modInv (modOne 3) = modOne 3 := by
  change modInv (Quot.mk _ ⟨Homeomorph.refl _, isOrientPresFixInf_refl_n 3⟩) = modOne 3
  rw [modInv_mk]; rfl

theorem not_forall_modInv_eq_one (hPA : ThurstonPennerPseudoAnosov)
    (hPMF : ThurstonPMFCompactHausdorff) (hEmb : ThurstonCurveEmbeddingPMF)
    (hDyn : NielsenThurstonDynamics) (hMM : MasurMinskyHyperbolic) (hSlopes : FourPuncturedSphereSlopes) :
    ¬ ∀ g : ModGroup 3, modInv g = modOne 3 := by
  intro hall
  rcases hPA 3 le_rfl with ⟨g, hg⟩
  have hinv := hall g
  rcases (hMM 3 le_rfl).1 with ⟨a⟩
  rcases hDyn 3 le_rfl g hg with ⟨Fp, Fm, _, _, hmin, _, _, hlim⟩
  have hconst : ∀ k : ℕ, (modActCurve (modInv g))^[k] a = a := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, hinv, modActCurve_one_eq]
  have hlim' := (hlim a).2
  simp only [hconst] at hlim'
  have hT2 : T2Space (PMF 3) := (hPMF 3 le_rfl).2
  have hne : curveToProj a ≠ zeroProjFunc 3 := (hEmb 3 le_rfl a).1
  let Fa : PMF 3 := ⟨curveToProj a, hne, subset_closure (Set.mem_range_self a)⟩
  have hlim_sub : Filter.Tendsto (fun _ : ℕ => Fa) Filter.atTop (nhds Fm) :=
    tendsto_subtype_rng.mpr hlim'
  have hEq : Fa = Fm := tendsto_nhds_unique tendsto_const_nhds hlim_sub
  rw [← hEq] at hmin
  rcases hSlopes with ⟨_, hc, hgi⟩
  rcases (hc a).exists with ⟨p, hp⟩
  have h0 : geomInter a a = 0 := by
    rw [hgi p p a a hp hp]
    rcases Quot.exists_rep p with ⟨u, hu⟩
    have hfd : fareyDet p p = 0 :=
      Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨u, u, hu, hu, by ring_nf; rfl⟩)
    rw [hfd]
  have := hmin ⟨fun b => (geomInter a b : ℝ), fun _ => Nat.cast_nonneg _⟩ rfl a
  simp [h0] at this

theorem isBraidMonodromy_nil :
    IsBraidMonodromy ([] : BraidWord 3) (Homeomorph.refl (PuncturedSphere 3)) :=
  ⟨fun _ => Homeomorph.refl ℂ, continuous_snd, continuous_snd, rfl, fun _ => rfl,
    fun t => by ext z; simp [strandPoints]⟩

theorem not_isBraidMonodromy_inv :
    ¬ IsBraidMonodromy ([] : BraidWord 1) invPunctured1 := by
  rintro ⟨H, h1, h2, h0, h1', _⟩
  exact not_isOrientPresFixInf_inv ⟨H 1, h1', H, h1, h2, h0, rfl⟩

/-! ### Unconditional noncommuting generator check on `B₃` (independent of `BirmanBraidMappingClass`) -/

private noncomputable def halfTwistAngle (t r : ℝ) : ℝ :=
  Real.pi * t * max 0 (min 1 (3 - 4 * r))

private noncomputable def halfTwistFun (i : Fin 2) (t : ℝ) (z : ℂ) : ℂ :=
  let c : ℂ := (i.val : ℂ) + 1 / 2
  c + (z - c) * Complex.exp ((halfTwistAngle t ‖z - c‖ : ℝ) * Complex.I)

private lemma halfTwistFun_dist (i : Fin 2) (t : ℝ) (z : ℂ) :
    ‖halfTwistFun i t z - ((i.val : ℂ) + 1 / 2)‖ = ‖z - ((i.val : ℂ) + 1 / 2)‖ := by
  simp [halfTwistFun, Complex.norm_exp_ofReal_mul_I]

private lemma halfTwistFun_inv (i : Fin 2) (t : ℝ) (z : ℂ) :
    halfTwistFun i (-t) (halfTwistFun i t z) = z := by
  have hd := halfTwistFun_dist i t z
  dsimp only [halfTwistFun]
  rw [show ((i.val : ℂ) + 1 / 2 + (z - ((i.val : ℂ) + 1 / 2)) *
      Complex.exp ((halfTwistAngle t ‖z - ((i.val : ℂ) + 1 / 2)‖ : ℝ) * Complex.I)) -
      ((i.val : ℂ) + 1 / 2) =
      (z - ((i.val : ℂ) + 1 / 2)) *
      Complex.exp ((halfTwistAngle t ‖z - ((i.val : ℂ) + 1 / 2)‖ : ℝ) * Complex.I) by ring]
  have hd' : ‖(z - ((i.val : ℂ) + 1 / 2)) *
      Complex.exp ((halfTwistAngle t ‖z - ((i.val : ℂ) + 1 / 2)‖ : ℝ) * Complex.I)‖ =
      ‖z - ((i.val : ℂ) + 1 / 2)‖ := by
    simp [Complex.norm_exp_ofReal_mul_I]
  rw [hd', mul_assoc, ← Complex.exp_add]
  have hsum : (halfTwistAngle t ‖z - ((i.val : ℂ) + 1 / 2)‖ : ℂ) * Complex.I +
      (halfTwistAngle (-t) ‖z - ((i.val : ℂ) + 1 / 2)‖ : ℂ) * Complex.I = 0 := by
    simp only [halfTwistAngle]; push_cast; ring
  rw [hsum, Complex.exp_zero, mul_one]; ring

private lemma continuous_halfTwistFun (i : Fin 2) :
    Continuous (fun p : ℝ × ℂ => halfTwistFun i p.1 p.2) := by
  unfold halfTwistFun halfTwistAngle
  fun_prop

private noncomputable def halfTwistIso (i : Fin 2) (t : unitInterval) : ℂ ≃ₜ ℂ where
  toFun := halfTwistFun i t.1
  invFun := halfTwistFun i (-t.1)
  left_inv z := halfTwistFun_inv i t.1 z
  right_inv z := by simpa [neg_neg] using halfTwistFun_inv i (-t.1) z
  continuous_toFun := (continuous_halfTwistFun i).comp (continuous_const.prodMk continuous_id)
  continuous_invFun := (continuous_halfTwistFun i).comp (continuous_const.prodMk continuous_id)

private lemma halfTwistIso_zero (i : Fin 2) : halfTwistIso i 0 = Homeomorph.refl ℂ := by
  ext z; simp [halfTwistIso, halfTwistFun, halfTwistAngle]

private lemma halfTwistFun_at_puncture (i : Fin 2) (t : ℝ) (j : Fin 3) :
    halfTwistFun i t (j.val : ℂ) =
      if j.val = i.val then (i.val : ℂ) + 1 / 2 + (-1 / 2 : ℂ) * Complex.exp ((Real.pi * t : ℝ) * Complex.I)
      else if j.val = i.val + 1 then (i.val : ℂ) + 1 / 2 + (1 / 2 : ℂ) * Complex.exp ((Real.pi * t : ℝ) * Complex.I)
      else (j.val : ℂ) := by
  fin_cases i <;> fin_cases j <;> simp [halfTwistFun, halfTwistAngle]
  · norm_num
  · have h1 : ‖(1 : ℂ) - 2⁻¹‖ = 1 / 2 := by
      rw [show (1 : ℂ) - 2⁻¹ = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]; norm_num
    rw [h1]; norm_num
  · have h1 : ‖(2 : ℂ) - 2⁻¹‖ = 3 / 2 := by
      rw [show (2 : ℂ) - 2⁻¹ = ((3 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]; norm_num
    rw [h1]; norm_num
  · have h1 : ‖-(2⁻¹ : ℂ) + -1‖ = 3 / 2 := by
      rw [show -(2⁻¹ : ℂ) + -1 = -((3 / 2 : ℝ) : ℂ) by push_cast; ring, norm_neg, Complex.norm_real, Real.norm_eq_abs]; norm_num
    rw [h1]; norm_num
  · norm_num
  · have h1 : ‖(2 : ℂ) - (1 + 2⁻¹)‖ = 1 / 2 := by
      rw [show (2 : ℂ) - (1 + 2⁻¹) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real, Real.norm_eq_abs]; norm_num
    rw [h1]; norm_num

private lemma halfTwistIso_one_punctures (i : Fin 2) (j : Fin 3) :
    halfTwistIso i 1 (j.val : ℂ) =
      if j.val = i.val then ((i.val + 1 : ℕ) : ℂ)
      else if j.val = i.val + 1 then (i.val : ℂ) else (j.val : ℂ) := by
  change halfTwistFun i 1 (j.val : ℂ) = _
  rw [halfTwistFun_at_puncture]
  have hexp : Complex.exp ((Real.pi * 1 : ℝ) * Complex.I) = -1 := by
    rw [mul_one]; exact Complex.exp_pi_mul_I
  rw [hexp]
  fin_cases i <;> fin_cases j <;> norm_num

private lemma halfTwistIso_img (i : Fin 2) (t : unitInterval) :
    halfTwistIso i t '' {z : ℂ | ∃ j : Fin 3, z = (j.val : ℂ)} =
      strandPoints (n := 3) [(i, true)] t.1 := by
  ext ζ
  by_cases ht1 : t.1 < 1
  · have hfl : ⌊t.1⌋₊ = 0 := Nat.floor_eq_zero.mpr ht1
    simp only [strandPoints, List.length_singleton, Nat.cast_one, mul_one, hfl,
      Nat.cast_zero, sub_zero, List.getElem?_cons_zero, ↓reduceIte, one_mul, Set.mem_ofPred_eq,
      Set.mem_image]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      have hfun : halfTwistIso i t (j.val : ℂ) =
          if j.val = i.val then (i.val : ℂ) + 1 / 2 + (-1 / 2 : ℂ) * Complex.exp ((Real.pi * t.1 : ℝ) * Complex.I)
          else if j.val = i.val + 1 then (i.val : ℂ) + 1 / 2 + (1 / 2 : ℂ) * Complex.exp ((Real.pi * t.1 : ℝ) * Complex.I)
          else (j.val : ℂ) := halfTwistFun_at_puncture i t.1 j
      rw [hfun]
      by_cases hji : j.val = i.val
      · right; exact ⟨-1 / 2, Or.inr rfl, by simp [hji]⟩
      · by_cases hji1 : j.val = i.val + 1
        · right; exact ⟨1 / 2, Or.inl rfl, by simp [hji1]⟩
        · left; exact ⟨j, hji, hji1, by simp [hji, hji1]⟩
    · rintro (⟨j, hji, hji1, rfl⟩ | ⟨δ, rfl | rfl, rfl⟩)
      · refine ⟨(j.val : ℂ), ⟨j, rfl⟩, ?_⟩
        change halfTwistFun i t.1 (j.val : ℂ) = (j.val : ℂ)
        rw [halfTwistFun_at_puncture]; simp [hji, hji1]
      · refine ⟨((⟨i.val + 1, by omega⟩ : Fin 3).val : ℂ), ⟨⟨i.val + 1, by omega⟩, rfl⟩, ?_⟩
        change halfTwistFun i t.1 ((i.val + 1 : ℕ) : ℂ) = _
        rw [halfTwistFun_at_puncture i t.1 ⟨i.val + 1, by omega⟩]
        simp
      · refine ⟨((⟨i.val, by omega⟩ : Fin 3).val : ℂ), ⟨⟨i.val, by omega⟩, rfl⟩, ?_⟩
        change halfTwistFun i t.1 (i.val : ℂ) = _
        rw [halfTwistFun_at_puncture i t.1 ⟨i.val, by omega⟩]
        simp
  · have ht : t = 1 := Subtype.ext (le_antisymm t.2.2 (le_of_not_gt ht1))
    subst ht
    simp only [strandPoints, Set.Icc.coe_one, List.length_singleton, Nat.cast_one, mul_one,
      Nat.floor_one, List.getElem?_cons_succ, List.getElem?_nil, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      rw [halfTwistIso_one_punctures]
      fin_cases i <;> fin_cases j <;> simp
      · exact ⟨⟨1, by decide⟩, by simp⟩
      · exact ⟨⟨0, by decide⟩, by simp⟩
      · exact ⟨⟨2, by decide⟩, by simp⟩
      · exact ⟨⟨0, by decide⟩, by simp⟩
      · exact ⟨⟨2, by decide⟩, by simp⟩
      · exact ⟨⟨1, by decide⟩, by simp⟩
    · rintro ⟨j, rfl⟩
      fin_cases i <;> fin_cases j
      · exact ⟨(1 : ℂ), ⟨⟨1, by decide⟩, by simp⟩, by simpa using halfTwistIso_one_punctures ⟨0, by decide⟩ ⟨1, by decide⟩⟩
      · exact ⟨(0 : ℂ), ⟨⟨0, by decide⟩, by simp⟩, by simpa using halfTwistIso_one_punctures ⟨0, by decide⟩ ⟨0, by decide⟩⟩
      · exact ⟨(2 : ℂ), ⟨⟨2, by decide⟩, by simp⟩, by simpa using halfTwistIso_one_punctures ⟨0, by decide⟩ ⟨2, by decide⟩⟩
      · exact ⟨(0 : ℂ), ⟨⟨0, by decide⟩, by simp⟩, by simpa using halfTwistIso_one_punctures ⟨1, by decide⟩ ⟨0, by decide⟩⟩
      · exact ⟨(2 : ℂ), ⟨⟨2, by decide⟩, by simp⟩, by simpa using halfTwistIso_one_punctures ⟨1, by decide⟩ ⟨2, by decide⟩⟩
      · exact ⟨(1 : ℂ), ⟨⟨1, by decide⟩, by simp⟩, by simpa using halfTwistIso_one_punctures ⟨1, by decide⟩ ⟨1, by decide⟩⟩

private noncomputable def halfTwist (i : Fin 2) :
    {f : PuncturedSphere 3 ≃ₜ PuncturedSphere 3 // IsOrientPresFixInf f} := by
  have hmem : ∀ z : PuncturedSphere 3, ∀ j : Fin 3, halfTwistIso i 1 z.1 ≠ (j.val : ℂ) := by
    intro z j heq
    have hinv := congrArg (halfTwistIso i 1).symm heq
    rw [Homeomorph.symm_apply_apply] at hinv
    have hpre : ∃ k : Fin 3, halfTwistIso i 1 (k.val : ℂ) = (j.val : ℂ) := by
      have hsub := halfTwistIso_img i 1
      have h1 : (j.val : ℂ) ∈ strandPoints (n := 3) [(i, true)] (1 : unitInterval).1 := by
        simp [strandPoints]
      rw [← hsub] at h1
      rcases h1 with ⟨_, ⟨k, rfl⟩, hk⟩
      exact ⟨k, hk⟩
    rcases hpre with ⟨k, hk⟩
    have hkz : z.1 = (k.val : ℂ) := by
      rw [hinv, ← hk, Homeomorph.symm_apply_apply]
    exact z.2 k hkz
  have hmem_inv : ∀ z : PuncturedSphere 3, ∀ j : Fin 3, (halfTwistIso i 1).symm z.1 ≠ (j.val : ℂ) := by
    intro z j heq
    have hf := congrArg (halfTwistIso i 1) heq
    rw [Homeomorph.apply_symm_apply] at hf
    have hsub := halfTwistIso_img i 1
    have h1 : halfTwistIso i 1 (j.val : ℂ) ∈ strandPoints (n := 3) [(i, true)] (1 : unitInterval).1 := by
      rw [← hsub]; exact ⟨(j.val : ℂ), ⟨j, rfl⟩, rfl⟩
    simp only [strandPoints, Set.Icc.coe_one, List.length_singleton, Nat.cast_one, mul_one,
      Nat.floor_one, List.getElem?_cons_succ, List.getElem?_nil, Set.mem_ofPred_eq] at h1
    rcases h1 with ⟨k, hk⟩
    exact z.2 k (hf.trans hk)
  let f : PuncturedSphere 3 ≃ₜ PuncturedSphere 3 :=
    { toFun := fun z => ⟨halfTwistIso i 1 z.1, hmem z⟩
      invFun := fun z => ⟨(halfTwistIso i 1).symm z.1, hmem_inv z⟩
      left_inv := fun z => Subtype.ext ((halfTwistIso i 1).symm_apply_apply z.1)
      right_inv := fun z => Subtype.ext ((halfTwistIso i 1).apply_symm_apply z.1)
      continuous_toFun := Continuous.subtype_mk ((halfTwistIso i 1).continuous.comp continuous_subtype_val) _
      continuous_invFun := Continuous.subtype_mk ((halfTwistIso i 1).symm.continuous.comp continuous_subtype_val) _ }
  refine ⟨f, halfTwistIso i 1, fun _ => rfl, halfTwistIso i, ?_, ?_, halfTwistIso_zero i, rfl⟩
  · exact (continuous_halfTwistFun i).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · exact (continuous_halfTwistFun i).comp ((continuous_subtype_val.comp continuous_fst).neg.prodMk continuous_snd)

private lemma isBraidMonodromy_halfTwist (i : Fin 2) :
    IsBraidMonodromy (n := 3) [(i, true)] (halfTwist i).1 :=
  ⟨halfTwistIso i,
    (continuous_halfTwistFun i).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd),
    (continuous_halfTwistFun i).comp ((continuous_subtype_val.comp continuous_fst).neg.prodMk continuous_snd),
    halfTwistIso_zero i, fun _ => rfl, halfTwistIso_img i⟩

private noncomputable def clamp01 (x : ℝ) : unitInterval :=
  ⟨max 0 (min 1 x), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

private lemma clamp01_eq_zero {x : ℝ} (hx : x ≤ 0) : clamp01 x = 0 := by
  apply Subtype.ext; dsimp [clamp01]; rw [min_eq_right (by linarith), max_eq_left hx]

private lemma clamp01_eq_one {x : ℝ} (hx : 1 ≤ x) : clamp01 x = 1 := by
  apply Subtype.ext; dsimp [clamp01]; rw [min_eq_left hx, max_eq_right zero_le_one]

private noncomputable def gen01Iso (t : unitInterval) : ℂ ≃ₜ ℂ :=
  (halfTwistIso 0 (clamp01 (2 * t.1))).trans (halfTwistIso 1 (clamp01 (2 * t.1 - 1)))

private lemma gen01Iso_zero : gen01Iso 0 = Homeomorph.refl ℂ := by
  ext z
  have hc0 : clamp01 (2 * (0 : unitInterval).1) = 0 := clamp01_eq_zero (by norm_num)
  have hc1 : clamp01 (2 * (0 : unitInterval).1 - 1) = 0 := clamp01_eq_zero (by norm_num)
  change (halfTwistIso 1 (clamp01 (2 * (0 : unitInterval).1 - 1)))
    ((halfTwistIso 0 (clamp01 (2 * (0 : unitInterval).1))) z) = z
  rw [hc0, hc1, halfTwistIso_zero, halfTwistIso_zero]; rfl

private lemma gen01Iso_one : gen01Iso 1 = (halfTwistIso 0 1).trans (halfTwistIso 1 1) := by
  ext z
  have hc0 : clamp01 (2 * (1 : unitInterval).1) = 1 := clamp01_eq_one (by norm_num)
  have hc1 : clamp01 (2 * (1 : unitInterval).1 - 1) = 1 := clamp01_eq_one (by norm_num)
  change (halfTwistIso 1 (clamp01 (2 * (1 : unitInterval).1 - 1)))
    ((halfTwistIso 0 (clamp01 (2 * (1 : unitInterval).1))) z) = (halfTwistIso 1 1) ((halfTwistIso 0 1) z)
  rw [hc0, hc1]

private lemma continuous_gen01Iso :
    Continuous (fun p : unitInterval × ℂ => gen01Iso p.1 p.2) := by
  have hc0 : Continuous (fun t : unitInterval => (clamp01 (2 * t.1)).1) := by dsimp [clamp01]; fun_prop
  have hc1 : Continuous (fun t : unitInterval => (clamp01 (2 * t.1 - 1)).1) := by dsimp [clamp01]; fun_prop
  have hmid : Continuous (fun p : unitInterval × ℂ => halfTwistIso 0 (clamp01 (2 * p.1.1)) p.2) :=
    (continuous_halfTwistFun 0).comp ((hc0.comp continuous_fst).prodMk continuous_snd)
  exact (continuous_halfTwistFun 1).comp ((hc1.comp continuous_fst).prodMk hmid)

private lemma gen01Iso_img (t : unitInterval) :
    gen01Iso t '' {z : ℂ | ∃ j : Fin 3, z = (j.val : ℂ)} =
      strandPoints (n := 3) ([(0, true)] ++ [(1, true)]) t.1 := by
  by_cases h1 : t.1 < 1 / 2
  · have ht0 : 2 * t.1 ∈ unitInterval := ⟨by linarith [t.2.1], by linarith⟩
    have hc0 : clamp01 (2 * t.1) = ⟨2 * t.1, ht0⟩ := by
      apply Subtype.ext; dsimp [clamp01]; rw [min_eq_right (by linarith), max_eq_right (by linarith [t.2.1])]
    have hc1 : clamp01 (2 * t.1 - 1) = 0 := clamp01_eq_zero (by linarith)
    have hgen : gen01Iso t = halfTwistIso 0 ⟨2 * t.1, ht0⟩ := by
      ext z; change (halfTwistIso 1 (clamp01 (2 * t.1 - 1))) ((halfTwistIso 0 (clamp01 (2 * t.1))) z) = _
      rw [hc0, hc1, halfTwistIso_zero]; rfl
    rw [hgen, halfTwistIso_img]
    have hfl1 : ⌊2 * t.1⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    have hfl2 : ⌊t.1 * 2⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
    ext ζ
    simp only [strandPoints, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
      Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat, mul_one, hfl1, hfl2, List.getElem?_cons_zero,
      ↓reduceIte, one_mul, Nat.cast_zero, sub_zero, Set.mem_ofPred_eq]
    rw [show t.1 * 2 = 2 * t.1 by ring]
  · push Not at h1
    by_cases h2 : t.1 < 1
    · have ht1 : 2 * t.1 - 1 ∈ unitInterval := ⟨by linarith, by linarith⟩
      have hc0 : clamp01 (2 * t.1) = 1 := clamp01_eq_one (by linarith)
      have hc1 : clamp01 (2 * t.1 - 1) = ⟨2 * t.1 - 1, ht1⟩ := by
        apply Subtype.ext; dsimp [clamp01]; rw [min_eq_right (by linarith), max_eq_right (by linarith)]
      have hgen : (gen01Iso t : ℂ → ℂ) = (halfTwistIso 1 ⟨2 * t.1 - 1, ht1⟩) ∘ (halfTwistIso 0 1) := by
        funext z; change (halfTwistIso 1 (clamp01 (2 * t.1 - 1))) ((halfTwistIso 0 (clamp01 (2 * t.1))) z) = _
        rw [hc0, hc1]; rfl
      rw [hgen, Set.image_comp]
      have hP0 : halfTwistIso 0 1 '' {z : ℂ | ∃ j : Fin 3, z = (j.val : ℂ)} =
          {z : ℂ | ∃ j : Fin 3, z = (j.val : ℂ)} := by
        rw [halfTwistIso_img]; simp [strandPoints]
      rw [hP0, halfTwistIso_img]
      have hfl1 : ⌊2 * t.1 - 1⌋₊ = 0 := Nat.floor_eq_zero.mpr (by linarith)
      have hfl2 : ⌊t.1 * 2⌋₊ = 1 := (Nat.floor_eq_iff (by linarith [t.2.1])).mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
      ext ζ
      simp only [strandPoints, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
        Nat.reduceAdd, Nat.cast_one, Nat.cast_ofNat, mul_one, hfl1, hfl2, List.getElem?_cons_zero,
        List.getElem?_cons_succ, ↓reduceIte, one_mul, Nat.cast_zero, sub_zero, Set.mem_ofPred_eq]
      rw [show t.1 * 2 - 1 = 2 * t.1 - 1 by ring]
    · have ht : t = 1 := Subtype.ext (le_antisymm t.2.2 (le_of_not_gt h2))
      subst ht
      have hgen : (gen01Iso 1 : ℂ → ℂ) = (halfTwistIso 1 1) ∘ (halfTwistIso 0 1) := by
        funext z; rw [gen01Iso_one]; rfl
      rw [hgen, Set.image_comp]
      have hP0 : halfTwistIso 0 1 '' {z : ℂ | ∃ j : Fin 3, z = (j.val : ℂ)} =
          {z : ℂ | ∃ j : Fin 3, z = (j.val : ℂ)} := by
        rw [halfTwistIso_img]; simp [strandPoints]
      have hP1 : halfTwistIso 1 1 '' {z : ℂ | ∃ j : Fin 3, z = (j.val : ℂ)} =
          {z : ℂ | ∃ j : Fin 3, z = (j.val : ℂ)} := by
        rw [halfTwistIso_img]; simp [strandPoints]
      rw [hP0, hP1]
      ext ζ
      simp only [strandPoints, Set.Icc.coe_one, List.cons_append, List.nil_append, List.length_cons,
        List.length_nil, Nat.reduceAdd, Nat.cast_ofNat, one_mul, Nat.floor_ofNat,
        List.getElem?_cons_succ, List.getElem?_nil, Set.mem_ofPred_eq]

private lemma isBraidMonodromy_halfTwist_01 :
    IsBraidMonodromy (n := 3) ([(0, true)] ++ [(1, true)])
      ((halfTwist 0).1.trans (halfTwist 1).1) := by
  refine ⟨gen01Iso, continuous_gen01Iso, ?_, gen01Iso_zero, ?_, gen01Iso_img⟩
  · have hc0 : Continuous (fun t : unitInterval => -(clamp01 (2 * t.1)).1) := by dsimp [clamp01]; fun_prop
    have hc1 : Continuous (fun t : unitInterval => -(clamp01 (2 * t.1 - 1)).1) := by dsimp [clamp01]; fun_prop
    have hmid : Continuous (fun p : unitInterval × ℂ => (halfTwistIso 1 (clamp01 (2 * p.1.1 - 1))).symm p.2) :=
      (continuous_halfTwistFun 1).comp ((hc1.comp continuous_fst).prodMk continuous_snd)
    exact (continuous_halfTwistFun 0).comp ((hc0.comp continuous_fst).prodMk hmid)
  · intro z; rw [gen01Iso_one]; rfl

private lemma ext_unique_on_punctures {n : ℕ} {f : PuncturedSphere n ≃ₜ PuncturedSphere n}
    {e₁ e₂ : ℂ ≃ₜ ℂ} (he₁ : ∀ z : PuncturedSphere n, e₁ z.1 = (f z).1)
    (he₂ : ∀ z : PuncturedSphere n, e₂ z.1 = (f z).1) (j : Fin n) :
    e₁ (j.val : ℂ) = e₂ (j.val : ℂ) := by
  let seq : ℕ → PuncturedSphere n := fun m =>
    ⟨(j.val : ℂ) + ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I, fun k hk => by
      have him := congrArg Complex.im hk
      simp only [Complex.add_im, Complex.natCast_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_add, add_zero] at him
      have hpos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      linarith⟩
  have htend : Filter.Tendsto (fun m => (seq m).1) Filter.atTop (nhds (j.val : ℂ)) := by
    have h0 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Filter.Tendsto (fun m : ℕ => ((1 / ((m : ℝ) + 1) : ℝ) : ℂ) * Complex.I) Filter.atTop (nhds (0 * Complex.I)) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp h0).mul_const Complex.I
    simpa [seq] using tendsto_const_nhds.add h1
  have h1 : Filter.Tendsto (fun m => e₁ (seq m).1) Filter.atTop (nhds (e₁ (j.val : ℂ))) :=
    e₁.continuous.continuousAt.tendsto.comp htend
  have h2 : Filter.Tendsto (fun m => e₂ (seq m).1) Filter.atTop (nhds (e₂ (j.val : ℂ))) :=
    e₂.continuous.continuousAt.tendsto.comp htend
  have heq : (fun m => e₁ (seq m).1) = (fun m => e₂ (seq m).1) := by
    funext m; rw [he₁, he₂]
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

private lemma isBraidMonodromy_puncture_unique {n : ℕ} {w : BraidWord n}
    {H₀ : unitInterval → (ℂ ≃ₜ ℂ)}
    (hH₀_cont : Continuous fun p : unitInterval × ℂ => H₀ p.1 p.2)
    (hH₀_zero : H₀ 0 = Homeomorph.refl ℂ)
    (hH₀_img : ∀ t : unitInterval, H₀ t '' {z : ℂ | ∃ j : Fin n, z = (j.val : ℂ)} = strandPoints w t.1)
    {f : PuncturedSphere n ≃ₜ PuncturedSphere n} (hf : IsBraidMonodromy w f)
    {fExt : ℂ ≃ₜ ℂ} (hfExt : ∀ z : PuncturedSphere n, fExt z.1 = (f z).1)
    (j : Fin n) : fExt (j.val : ℂ) = H₀ 1 (j.val : ℂ) := by
  rcases hf with ⟨H, hH_cont, _, hH_zero, hH_one, hH_img⟩
  have hS : {t : unitInterval | H t (j.val : ℂ) = H₀ t (j.val : ℂ)} = Set.univ := by
    have hclopen : IsClopen {t : unitInterval | H t (j.val : ℂ) = H₀ t (j.val : ℂ)} := by
      refine ⟨isClosed_eq (hH_cont.comp (continuous_id.prodMk continuous_const))
        (hH₀_cont.comp (continuous_id.prodMk continuous_const)), ?_⟩
      rw [← isClosed_compl_iff]
      have hcompl : {t : unitInterval | H t (j.val : ℂ) = H₀ t (j.val : ℂ)}ᶜ =
          ⋃ (k : Fin n) (_ : k ≠ j), {t : unitInterval | H t (j.val : ℂ) = H₀ t (k.val : ℂ)} := by
        ext t; simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
        constructor
        · intro hne
          have hmem : H t (j.val : ℂ) ∈ strandPoints w t.1 := by
            rw [← hH_img t]; exact ⟨(j.val : ℂ), ⟨j, rfl⟩, rfl⟩
          rw [← hH₀_img t] at hmem
          rcases hmem with ⟨_, ⟨k, rfl⟩, hk⟩
          exact ⟨k, fun heq => hne (hk.symm.trans (by rw [heq])), hk.symm⟩
        · rintro ⟨k, hkj, htk⟩ htj
          have hval : (j.val : ℂ) = (k.val : ℂ) := (H₀ t).injective (htj.symm.trans htk)
          exact hkj (Fin.ext (Nat.cast_injective hval.symm))
      rw [hcompl]
      exact isClosed_iUnion_of_finite fun k => isClosed_iUnion_of_finite fun _ =>
        isClosed_eq (hH_cont.comp (continuous_id.prodMk continuous_const))
          (hH₀_cont.comp (continuous_id.prodMk continuous_const))
    rcases isClopen_iff.mp hclopen with hemp | huniv
    · exfalso
      have h0 : (0 : unitInterval) ∈ {t : unitInterval | H t (j.val : ℂ) = H₀ t (j.val : ℂ)} := by
        simp [hH_zero, hH₀_zero]
      rw [hemp] at h0; exact h0
    · exact huniv
  have h1 : H 1 (j.val : ℂ) = H₀ 1 (j.val : ℂ) := by
    have : (1 : unitInterval) ∈ {t : unitInterval | H t (j.val : ℂ) = H₀ t (j.val : ℂ)} := by
      rw [hS]; trivial
    exact this
  exact (ext_unique_on_punctures hfExt hH_one j).trans h1

private lemma isotopicFixInf_puncture_eq {n : ℕ}
    {f g : {f : PuncturedSphere n ≃ₜ PuncturedSphere n // IsOrientPresFixInf f}}
    (hiso : IsotopicFixInf f.1 g.1)
    {fExt gExt : ℂ ≃ₜ ℂ} (hfExt : ∀ z : PuncturedSphere n, fExt z.1 = (f.1 z).1)
    (hgExt : ∀ z : PuncturedSphere n, gExt z.1 = (g.1 z).1) (j : Fin n) :
    fExt (j.val : ℂ) = gExt (j.val : ℂ) := by
  rcases hiso with ⟨K, hK_cont, _, hK_op, hK0, hK1⟩
  let e : unitInterval → (ℂ ≃ₜ ℂ) := fun t => (hK_op t).choose
  have he : ∀ t (z : PuncturedSphere n), e t z.1 = (K t z).1 := fun t => (hK_op t).choose_spec.1
  have hloc : ∀ t₀ : unitInterval, ∀ᶠ t in nhds t₀, e t (j.val : ℂ) = e t₀ (j.val : ℂ) := by
    intro t₀
    rcases fExt_perm_punctures (he t₀) with ⟨π₀, hπ₀⟩
    set p₀ : ℂ := e t₀ (j.val : ℂ)
    have hp₀_eq : p₀ = ((π₀ j).val : ℂ) := hπ₀ j
    have hcont0 : ContinuousAt (e t₀) (j.val : ℂ) := (e t₀).continuous.continuousAt
    rw [Metric.continuousAt_iff] at hcont0
    rcases hcont0 (1 / 8) (by norm_num) with ⟨δ₀, hδ₀pos, hδ₀⟩
    let δ : ℝ := min (δ₀ / 2) (1 / 4)
    have hδpos : 0 < δ := lt_min (half_pos hδ₀pos) (by norm_num)
    have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₀pos)
    have hδ_le : δ ≤ 1 / 4 := min_le_right _ _
    let liftS : Metric.sphere (j.val : ℂ) δ → PuncturedSphere n := fun z =>
      ⟨z.1, fun k hk => by
        have hd : ‖z.1 - (j.val : ℂ)‖ = δ := by simpa [Metric.mem_sphere, dist_eq_norm] using z.2
        rw [hk] at hd
        by_cases hkj : k = j
        · subst hkj; simp at hd; linarith
        · have hdiff : (1 : ℝ) ≤ ‖((k.val : ℂ) - (j.val : ℂ))‖ := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
              Complex.norm_real, Real.norm_eq_abs]
            have hne : (k.val : ℤ) ≠ (j.val : ℤ) := fun h => hkj (Fin.ext (Int.ofNat.inj h))
            have h1 : (1 : ℤ) ≤ |(k.val : ℤ) - (j.val : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hne)
            have h2 : (1 : ℝ) ≤ ((|(k.val : ℤ) - (j.val : ℤ)| : ℤ) : ℝ) := by exact_mod_cast h1
            simpa using h2
          linarith⟩
    have hlift_cont : Continuous liftS := Continuous.subtype_mk continuous_subtype_val _
    have : CompactSpace (Metric.sphere (j.val : ℂ) δ) :=
      isCompact_iff_compactSpace.mp (isCompact_sphere (j.val : ℂ) δ)
    have hopen : IsOpen {p : unitInterval × Metric.sphere (j.val : ℂ) δ | ‖(K p.1 (liftS p.2)).1 - p₀‖ < 1 / 4} :=
      isOpen_lt ((continuous_subtype_val.comp (hK_cont.comp (continuous_fst.prodMk (hlift_cont.comp continuous_snd)))).sub continuous_const).norm continuous_const
    have hmem_t₀ : ∀ z : Metric.sphere (j.val : ℂ) δ, (t₀, z) ∈ {p : unitInterval × Metric.sphere (j.val : ℂ) δ | ‖(K p.1 (liftS p.2)).1 - p₀‖ < 1 / 4} := by
      intro z
      show ‖(K t₀ (liftS z)).1 - p₀‖ < 1 / 4
      rw [← he t₀ (liftS z)]
      have hdist : dist z.1 (j.val : ℂ) < δ₀ := by
        rw [Metric.mem_sphere.mp z.2]; exact hδ_lt_δ₀
      have hlt := hδ₀ hdist
      rw [dist_eq_norm] at hlt
      linarith
    have htube : ∃ U : Set unitInterval, IsOpen U ∧ t₀ ∈ U ∧
        ∀ t ∈ U, ∀ z : Metric.sphere (j.val : ℂ) δ, ‖(K t (liftS z)).1 - p₀‖ < 1 / 4 := by
      have hcov : ∀ z : Metric.sphere (j.val : ℂ) δ, ∃ U : Set unitInterval, ∃ V : Set (Metric.sphere (j.val : ℂ) δ),
          IsOpen U ∧ IsOpen V ∧ t₀ ∈ U ∧ z ∈ V ∧
          U ×ˢ V ⊆ {p : unitInterval × Metric.sphere (j.val : ℂ) δ | ‖(K p.1 (liftS p.2)).1 - p₀‖ < 1 / 4} := by
        intro z
        rcases isOpen_prod_iff.mp hopen t₀ z (hmem_t₀ z) with ⟨U, V, hUo, hVo, htU, hzV, hsub⟩
        exact ⟨U, V, hUo, hVo, htU, hzV, hsub⟩
      choose U V hUo hVo htU hzV hsub using hcov
      rcases isCompact_univ.elim_finite_subcover V hVo (fun z _ => Set.mem_iUnion.mpr ⟨z, hzV z⟩) with ⟨s, hs⟩
      refine ⟨⋂ z ∈ s, U z, isOpen_biInter_finset fun z _ => hUo z, Set.mem_iInter₂.mpr fun z _ => htU z, fun t ht z => ?_⟩
      have hz' := hs (Set.mem_univ z)
      simp only [Set.mem_iUnion, exists_prop] at hz'
      rcases hz' with ⟨z₀, hz₀s, hzV₀⟩
      exact hsub z₀ (show (t, z) ∈ U z₀ ×ˢ V z₀ from ⟨Set.mem_iInter₂.mp ht z₀ hz₀s, hzV₀⟩)
    rcases htube with ⟨U, hUo, ht₀U, hU⟩
    filter_upwards [hUo.mem_nhds ht₀U] with t ht
    let W : Set ℂ := {w : ℂ | 1 / 4 ≤ ‖w - p₀‖}
    have hW_conn : IsPreconnected W := by
      have himg : (fun q : ℝ × ℝ => p₀ + (q.1 : ℂ) * Complex.exp ((q.2 : ℝ) * Complex.I)) ''
          (Set.Ici (1 / 4 : ℝ) ×ˢ Set.univ) = W := by
        ext w; simp only [Set.mem_image, Set.mem_prod, Set.mem_Ici, Set.mem_univ, and_true, W, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨⟨r, θ⟩, hr, rfl⟩
          dsimp only at hr
          simp [Complex.norm_exp_ofReal_mul_I, abs_of_nonneg (by linarith : (0 : ℝ) ≤ r)]
          linarith
        · intro hw
          refine ⟨(‖w - p₀‖, Complex.arg (w - p₀)), hw, ?_⟩
          rw [Complex.norm_mul_exp_arg_mul_I]; ring
      rw [← himg]
      have hcontW : Continuous (fun q : ℝ × ℝ => p₀ + (q.1 : ℂ) * Complex.exp ((q.2 : ℝ) * Complex.I)) := by fun_prop
      exact (isPreconnected_Ici.prod isPreconnected_univ).image _ hcontW.continuousOn
    let A : Set ℂ := e t '' Metric.ball (j.val : ℂ) δ
    let B : Set ℂ := e t '' {z : ℂ | δ < ‖z - (j.val : ℂ)‖}
    have hAo : IsOpen A := (e t).isOpenMap _ Metric.isOpen_ball
    have hBo : IsOpen B := (e t).isOpenMap _ (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm)
    have hAB : Disjoint A B := by
      rw [Set.disjoint_left]
      rintro w ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, heq⟩
      have h12 : z₁ = z₂ := (e t).injective heq.symm
      subst h12
      simp only [Metric.mem_ball, dist_eq_norm, Set.mem_ofPred_eq] at hz₁ hz₂
      linarith
    have hW_sub : W ⊆ A ∪ B := by
      intro w hw
      let z := (e t).symm w
      rcases lt_trichotomy ‖z - (j.val : ℂ)‖ δ with hlt | heq | hgt
      · left; exact ⟨z, by simpa [Metric.mem_ball, dist_eq_norm] using hlt, (e t).apply_symm_apply w⟩
      · exfalso
        have hzS : z ∈ Metric.sphere (j.val : ℂ) δ := by simpa [Metric.mem_sphere, dist_eq_norm] using heq
        have hlt := hU t ht ⟨z, hzS⟩
        rw [← he t (liftS ⟨z, hzS⟩)] at hlt
        change ‖e t z - p₀‖ < 1 / 4 at hlt
        rw [(e t).apply_symm_apply w] at hlt
        exact not_lt_of_ge hw hlt
      · right; exact ⟨z, hgt, (e t).apply_symm_apply w⟩
    have hW_not_A : ¬ W ⊆ A := by
      intro hsub
      have hcomp : IsCompact (e t '' Metric.closedBall (j.val : ℂ) δ) :=
        (isCompact_closedBall (j.val : ℂ) δ).image (e t).continuous
      rcases hcomp.isBounded.subset_closedBall (0 : ℂ) with ⟨M, hM⟩
      let R : ℝ := max (1 / 4) (M + ‖p₀‖ + 1)
      have hRpos : 0 ≤ R := le_trans (by norm_num) (le_max_left _ _)
      let w : ℂ := p₀ + (R : ℂ)
      have hwW : w ∈ W := by
        show 1 / 4 ≤ ‖p₀ + (R : ℂ) - p₀‖
        rw [add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hRpos]
        exact le_max_left _ _
      rcases hsub hwW with ⟨z, hz, hzw⟩
      have hmem : w ∈ e t '' Metric.closedBall (j.val : ℂ) δ :=
        ⟨z, Metric.ball_subset_closedBall hz, hzw⟩
      have hle : ‖w‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM hmem
      have hlb : R - ‖p₀‖ ≤ ‖w‖ := by
        have htri : ‖(R : ℂ)‖ ≤ ‖p₀ + (R : ℂ)‖ + ‖p₀‖ := by
          calc ‖(R : ℂ)‖ = ‖(p₀ + (R : ℂ)) - p₀‖ := by ring_nf
            _ ≤ ‖p₀ + (R : ℂ)‖ + ‖p₀‖ := norm_sub_le _ _
        have hR : ‖(R : ℂ)‖ = R := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hRpos]
        linarith
      have hRM : M + ‖p₀‖ + 1 ≤ R := le_max_right _ _
      linarith
    have hW_B : W ⊆ B := by
      have hdisj : (W ∩ A).Nonempty → (W ∩ B).Nonempty → False := by
        intro h1 h2
        rcases hW_conn A B hAo hBo hW_sub h1 h2 with ⟨w, _, hwA, hwB⟩
        exact Set.disjoint_left.mp hAB hwA hwB
      intro w hw
      rcases hW_sub hw with hwA | hwB
      · exfalso
        have hnotB : ¬ (W ∩ B).Nonempty := fun h2 => hdisj ⟨w, hw, hwA⟩ h2
        apply hW_not_A
        intro w' hw'
        rcases hW_sub hw' with hw'A | hw'B
        · exact hw'A
        · exact absurd ⟨w', hw', hw'B⟩ hnotB
      · exact hwB
    have hej_A : e t (j.val : ℂ) ∈ A := ⟨(j.val : ℂ), Metric.mem_ball_self hδpos, rfl⟩
    have hej_lt : ‖e t (j.val : ℂ) - p₀‖ < 1 / 4 := by
      by_contra hge
      push Not at hge
      exact Set.disjoint_left.mp hAB hej_A (hW_B hge)
    rcases fExt_perm_punctures (he t) with ⟨πt, hπt⟩
    rw [hπt j, hp₀_eq] at hej_lt ⊢
    by_contra hne
    have hne_fin : πt j ≠ π₀ j := fun h => hne (by rw [h])
    have hdiff : (1 : ℝ) ≤ ‖(((πt j).val : ℂ) - ((π₀ j).val : ℂ))‖ := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      have hneZ : ((πt j).val : ℤ) ≠ ((π₀ j).val : ℤ) := fun h => hne_fin (Fin.ext (Int.ofNat.inj h))
      have h1 : (1 : ℤ) ≤ |((πt j).val : ℤ) - ((π₀ j).val : ℤ)| := Int.one_le_abs (sub_ne_zero.mpr hneZ)
      have h2 : (1 : ℝ) ≤ ((|((πt j).val : ℤ) - ((π₀ j).val : ℤ)| : ℤ) : ℝ) := by exact_mod_cast h1
      simpa using h2
    linarith
  have hconst : ∀ t : unitInterval, e t (j.val : ℂ) = e 0 (j.val : ℂ) := by
    have hclopen : IsClopen {t : unitInterval | e t (j.val : ℂ) = e 0 (j.val : ℂ)} := by
      constructor
      · rw [← isOpen_compl_iff, isOpen_iff_eventually]
        intro t ht
        filter_upwards [hloc t] with t' ht'
        exact fun h => ht (ht'.symm.trans h)
      · rw [isOpen_iff_eventually]
        intro t ht
        filter_upwards [hloc t] with t' ht'
        exact ht'.trans ht
    rcases isClopen_iff.mp hclopen with hemp | huniv
    · exfalso; have h0 : (0 : unitInterval) ∈ {t : unitInterval | e t (j.val : ℂ) = e 0 (j.val : ℂ)} := rfl
      rw [hemp] at h0; exact h0
    · intro t; have : t ∈ {t : unitInterval | e t (j.val : ℂ) = e 0 (j.val : ℂ)} := by rw [huniv]; trivial
      exact this
  have h0 : fExt (j.val : ℂ) = e 0 (j.val : ℂ) :=
    ext_unique_on_punctures hfExt (fun z => by rw [he 0 z, hK0]) j
  have h1 : gExt (j.val : ℂ) = e 1 (j.val : ℂ) :=
    ext_unique_on_punctures hgExt (fun z => by rw [he 1 z, hK1]) j
  rw [h0, h1, hconst 1]

private noncomputable def modPunctureAt (n : ℕ) (g : ModGroup n) (j : Fin n) : ℂ :=
  Quot.lift (fun f : {f : PuncturedSphere n ≃ₜ PuncturedSphere n // IsOrientPresFixInf f} => f.2.choose (j.val : ℂ))
    (fun f₁ f₂ hiso => isotopicFixInf_puncture_eq hiso f₁.2.choose_spec.1 f₂.2.choose_spec.1 j) g

private lemma modPunctureAt_mk {n : ℕ} (f : {f : PuncturedSphere n ≃ₜ PuncturedSphere n // IsOrientPresFixInf f})
    {fExt : ℂ ≃ₜ ℂ} (hfExt : ∀ z : PuncturedSphere n, fExt z.1 = (f.1 z).1) (j : Fin n) :
    modPunctureAt n (Quot.mk (modRel n) f) j = fExt (j.val : ℂ) :=
  ext_unique_on_punctures f.2.choose_spec.1 hfExt j

private lemma modPunctureAt_modMul {n : ℕ} (a b : ModGroup n) (j : Fin n) :
    ∃ k : Fin n, modPunctureAt n b j = (k.val : ℂ) ∧
      modPunctureAt n (modMul a b) j = modPunctureAt n a k := by
  rcases Quot.exists_rep a with ⟨f, rfl⟩
  rcases Quot.exists_rep b with ⟨g, rfl⟩
  have hex : ∃ c, ∃ f' g' h' : {f : PuncturedSphere n ≃ₜ PuncturedSphere n // IsOrientPresFixInf f},
      Quot.mk (modRel n) f' = Quot.mk (modRel n) f ∧ Quot.mk (modRel n) g' = Quot.mk (modRel n) g ∧
      Quot.mk (modRel n) h' = c ∧ h'.1 = g'.1.trans f'.1 :=
    ⟨Quot.mk (modRel n) ⟨g.1.trans f.1, isOrientPresFixInf_trans g.2 f.2⟩,
      f, g, ⟨g.1.trans f.1, isOrientPresFixInf_trans g.2 f.2⟩, rfl, rfl, rfl, rfl⟩
  simp only [modMul, hex, ↓reduceDIte]
  rcases Classical.choose_spec hex with ⟨f', g', h', hf', hg', hh', htrans⟩
  rcases fExt_perm_punctures g'.2.choose_spec.1 with ⟨πg, hπg⟩
  refine ⟨πg j, ?_, ?_⟩
  · rw [← hg', modPunctureAt_mk g' g'.2.choose_spec.1 j, hπg j]
  · have hcomp : ∀ z : PuncturedSphere n, (g'.2.choose.trans f'.2.choose) z.1 = (h'.1 z).1 := by
      intro z; rw [htrans, Homeomorph.trans_apply, Homeomorph.trans_apply, g'.2.choose_spec.1 z, f'.2.choose_spec.1 (g'.1 z)]
    rw [← hh', modPunctureAt_mk h' hcomp j, Homeomorph.trans_apply, hπg j, ← hf',
      modPunctureAt_mk f' f'.2.choose_spec.1 (πg j)]

theorem isBraidMonodromy_gen01_order :
    ∃ f₁ f₂ : PuncturedSphere 3 ≃ₜ PuncturedSphere 3,
      IsBraidMonodromy (n := 3) [(0, true)] f₁ ∧
      IsBraidMonodromy (n := 3) [(1, true)] f₂ ∧
      IsBraidMonodromy (n := 3) ([(0, true)] ++ [(1, true)]) (f₁.trans f₂) ∧
      ¬ IsBraidMonodromy (n := 3) ([(0, true)] ++ [(1, true)]) (f₂.trans f₁) := by
  refine ⟨(halfTwist 0).1, (halfTwist 1).1, isBraidMonodromy_halfTwist 0, isBraidMonodromy_halfTwist 1,
    isBraidMonodromy_halfTwist_01, fun hmon => ?_⟩
  have hcomp : ∀ z : PuncturedSphere 3,
      ((halfTwistIso 1 1).trans (halfTwistIso 0 1)) z.1 =
      (((halfTwist 1).1.trans (halfTwist 0).1) z).1 := fun _ => rfl
  have h0 := isBraidMonodromy_puncture_unique continuous_gen01Iso gen01Iso_zero gen01Iso_img hmon hcomp 0
  have hlhs : ((halfTwistIso 1 1).trans (halfTwistIso 0 1)) ((0 : Fin 3).val : ℂ) = 1 := by
    rw [Homeomorph.trans_apply]
    have h1 := halfTwistIso_one_punctures 1 0
    have h2 := halfTwistIso_one_punctures 0 0
    simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.reduceAdd, zero_ne_one, ↓reduceIte,
      OfNat.zero_ne_ofNat, zero_add, Nat.cast_one] at h1 h2 ⊢
    rw [h1, h2]
  have hrhs : gen01Iso 1 ((0 : Fin 3).val : ℂ) = 2 := by
    rw [gen01Iso_one, Homeomorph.trans_apply]
    have h1 := halfTwistIso_one_punctures 0 0
    have h2 := halfTwistIso_one_punctures 1 1
    simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one, ↓reduceIte, zero_add,
      Nat.reduceAdd, Nat.cast_ofNat] at h1 h2 ⊢
    rw [h1, h2]
  rw [hlhs, hrhs] at h0
  norm_num at h0

theorem braidWordToMod_gen01_ne_fwd :
    braidWordToMod (n := 3) ([(0, true)] ++ [(1, true)]) ≠
      modMul (braidWordToMod (n := 3) [(0, true)]) (braidWordToMod (n := 3) [(1, true)]) := by
  let w₁ : BraidWord 3 := [(0, true)]
  let w₂ : BraidWord 3 := [(1, true)]
  have hex1 : ∃ g, ∃ f : {f : PuncturedSphere 3 ≃ₜ PuncturedSphere 3 // IsOrientPresFixInf f},
      IsBraidMonodromy w₁ f.1 ∧ Quot.mk (modRel 3) f = g :=
    ⟨Quot.mk (modRel 3) (halfTwist 0), halfTwist 0, isBraidMonodromy_halfTwist 0, rfl⟩
  have hex2 : ∃ g, ∃ f : {f : PuncturedSphere 3 ≃ₜ PuncturedSphere 3 // IsOrientPresFixInf f},
      IsBraidMonodromy w₂ f.1 ∧ Quot.mk (modRel 3) f = g :=
    ⟨Quot.mk (modRel 3) (halfTwist 1), halfTwist 1, isBraidMonodromy_halfTwist 1, rfl⟩
  have hex12 : ∃ g, ∃ f : {f : PuncturedSphere 3 ≃ₜ PuncturedSphere 3 // IsOrientPresFixInf f},
      IsBraidMonodromy (w₁ ++ w₂) f.1 ∧ Quot.mk (modRel 3) f = g :=
    ⟨Quot.mk (modRel 3) ⟨(halfTwist 0).1.trans (halfTwist 1).1,
        isOrientPresFixInf_trans (halfTwist 0).2 (halfTwist 1).2⟩,
      ⟨(halfTwist 0).1.trans (halfTwist 1).1,
        isOrientPresFixInf_trans (halfTwist 0).2 (halfTwist 1).2⟩,
      isBraidMonodromy_halfTwist_01, rfl⟩
  have hp1 : modPunctureAt 3 (braidWordToMod w₁) 0 = 1 := by
    simp only [braidWordToMod, hex1, ↓reduceDIte]
    rcases Classical.choose_spec hex1 with ⟨f, hmon, hf⟩
    rw [← hf, modPunctureAt_mk f f.2.choose_spec.1 0]
    have hu := isBraidMonodromy_puncture_unique
      ((continuous_halfTwistFun 0).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      (halfTwistIso_zero 0) (halfTwistIso_img 0) hmon f.2.choose_spec.1 0
    have h1 := halfTwistIso_one_punctures 0 0
    simp only [Fin.val_zero, Nat.cast_zero, ↓reduceIte, zero_add, Nat.cast_one] at hu h1 ⊢
    rw [hu, h1]
  have hp2 : modPunctureAt 3 (braidWordToMod w₂) 0 = 0 := by
    simp only [braidWordToMod, hex2, ↓reduceDIte]
    rcases Classical.choose_spec hex2 with ⟨f, hmon, hf⟩
    rw [← hf, modPunctureAt_mk f f.2.choose_spec.1 0]
    have hu := isBraidMonodromy_puncture_unique
      ((continuous_halfTwistFun 1).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      (halfTwistIso_zero 1) (halfTwistIso_img 1) hmon f.2.choose_spec.1 0
    have h1 := halfTwistIso_one_punctures 1 0
    simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.reduceAdd, zero_ne_one, ↓reduceIte,
      OfNat.zero_ne_ofNat] at hu h1 ⊢
    rw [hu, h1]
  have hp12 : modPunctureAt 3 (braidWordToMod (w₁ ++ w₂)) 0 = 2 := by
    simp only [braidWordToMod, hex12, ↓reduceDIte]
    rcases Classical.choose_spec hex12 with ⟨f, hmon, hf⟩
    rw [← hf, modPunctureAt_mk f f.2.choose_spec.1 0]
    have hu := isBraidMonodromy_puncture_unique continuous_gen01Iso gen01Iso_zero gen01Iso_img hmon f.2.choose_spec.1 0
    rw [hu, gen01Iso_one, Homeomorph.trans_apply]
    have h1 := halfTwistIso_one_punctures 0 0
    have h2 := halfTwistIso_one_punctures 1 1
    simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.cast_one, ↓reduceIte, zero_add,
      Nat.reduceAdd, Nat.cast_ofNat] at h1 h2 ⊢
    rw [h1, h2]
  intro heq
  rcases modPunctureAt_modMul (braidWordToMod w₁) (braidWordToMod w₂) 0 with ⟨k, hk, hact⟩
  rw [hp2] at hk
  have hk0 : k = 0 := Fin.ext (Nat.cast_injective (R := ℂ) (by simpa using hk.symm))
  subst hk0
  rw [← heq, hp12, hp1] at hact
  norm_num at hact

theorem modMul_noncomm_gens :
    modMul (braidWordToMod (n := 3) [(1, true)]) (braidWordToMod (n := 3) [(0, true)]) ≠
    modMul (braidWordToMod (n := 3) [(0, true)]) (braidWordToMod (n := 3) [(1, true)]) := by
  let w₁ : BraidWord 3 := [(0, true)]
  let w₂ : BraidWord 3 := [(1, true)]
  have hex1 : ∃ g, ∃ f : {f : PuncturedSphere 3 ≃ₜ PuncturedSphere 3 // IsOrientPresFixInf f},
      IsBraidMonodromy w₁ f.1 ∧ Quot.mk (modRel 3) f = g :=
    ⟨Quot.mk (modRel 3) (halfTwist 0), halfTwist 0, isBraidMonodromy_halfTwist 0, rfl⟩
  have hex2 : ∃ g, ∃ f : {f : PuncturedSphere 3 ≃ₜ PuncturedSphere 3 // IsOrientPresFixInf f},
      IsBraidMonodromy w₂ f.1 ∧ Quot.mk (modRel 3) f = g :=
    ⟨Quot.mk (modRel 3) (halfTwist 1), halfTwist 1, isBraidMonodromy_halfTwist 1, rfl⟩
  have hp10 : modPunctureAt 3 (braidWordToMod w₁) 0 = 1 := by
    simp only [braidWordToMod, hex1, ↓reduceDIte]
    rcases Classical.choose_spec hex1 with ⟨f, hmon, hf⟩
    rw [← hf, modPunctureAt_mk f f.2.choose_spec.1 0]
    have hu := isBraidMonodromy_puncture_unique
      ((continuous_halfTwistFun 0).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      (halfTwistIso_zero 0) (halfTwistIso_img 0) hmon f.2.choose_spec.1 0
    have h1 := halfTwistIso_one_punctures 0 0
    simp only [Fin.val_zero, Nat.cast_zero, ↓reduceIte, zero_add, Nat.cast_one] at hu h1 ⊢
    rw [hu, h1]
  have hp20 : modPunctureAt 3 (braidWordToMod w₂) 0 = 0 := by
    simp only [braidWordToMod, hex2, ↓reduceDIte]
    rcases Classical.choose_spec hex2 with ⟨f, hmon, hf⟩
    rw [← hf, modPunctureAt_mk f f.2.choose_spec.1 0]
    have hu := isBraidMonodromy_puncture_unique
      ((continuous_halfTwistFun 1).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      (halfTwistIso_zero 1) (halfTwistIso_img 1) hmon f.2.choose_spec.1 0
    have h1 := halfTwistIso_one_punctures 1 0
    simp only [Fin.val_zero, Nat.cast_zero, Fin.val_one, Nat.reduceAdd, zero_ne_one, ↓reduceIte,
      OfNat.zero_ne_ofNat] at hu h1 ⊢
    rw [hu, h1]
  have hp21 : modPunctureAt 3 (braidWordToMod w₂) 1 = 2 := by
    simp only [braidWordToMod, hex2, ↓reduceDIte]
    rcases Classical.choose_spec hex2 with ⟨f, hmon, hf⟩
    rw [← hf, modPunctureAt_mk f f.2.choose_spec.1 1]
    have hu := isBraidMonodromy_puncture_unique
      ((continuous_halfTwistFun 1).comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
      (halfTwistIso_zero 1) (halfTwistIso_img 1) hmon f.2.choose_spec.1 1
    have h1 := halfTwistIso_one_punctures 1 1
    simp only [Fin.val_one, Nat.cast_one, ↓reduceIte, Nat.reduceAdd, Nat.cast_ofNat] at hu h1 ⊢
    rw [hu, h1]
  intro heq
  rcases modPunctureAt_modMul (braidWordToMod w₂) (braidWordToMod w₁) 0 with ⟨k₁, hk₁, hact₁⟩
  rcases modPunctureAt_modMul (braidWordToMod w₁) (braidWordToMod w₂) 0 with ⟨k₂, hk₂, hact₂⟩
  rw [hp10] at hk₁; rw [hp20] at hk₂
  have hk₁' : k₁ = 1 := Fin.ext (Nat.cast_injective (R := ℂ) (by simpa using hk₁.symm))
  have hk₂' : k₂ = 0 := Fin.ext (Nat.cast_injective (R := ℂ) (by simpa using hk₂.symm))
  subst hk₁'; subst hk₂'
  rw [heq, hact₂, hp10, hp21] at hact₁
  norm_num at hact₁

theorem braidWordToMod_nil (hBr : BirmanBraidMappingClass) :
    braidWordToMod ([] : BraidWord 3) = modOne 3 := (hBr 3 le_rfl).2.2.1

theorem not_forall_braidWordToMod_one (hPA : ThurstonPennerPseudoAnosov)
    (hBr : BirmanBraidMappingClass) :
    ¬ ∀ w : BraidWord 3, braidWordToMod w = modOne 3 := by
  intro hall
  rcases hPA 3 le_rfl with ⟨g, hg⟩
  rcases (hBr 3 le_rfl).2.2.2.2.1 g with ⟨w, rfl⟩
  rw [hall w] at hg
  exact hg.1 ⟨1, le_rfl, by
    have hm := (hBr 3 le_rfl).2.2.2.1 [] []
    simp only [List.append_nil, (hBr 3 le_rfl).2.2.1] at hm
    simpa using hm.symm⟩

theorem modActCurve_one (hMM : MasurMinskyHyperbolic) :
    ∃ a : Curve 3, modActCurve (modOne 3) a = a := by
  rcases (hMM 3 le_rfl).1 with ⟨a⟩
  exact ⟨a, modActCurve_one_eq a⟩

theorem not_forall_modActCurve_eq (hPA : ThurstonPennerPseudoAnosov) (hMM : MasurMinskyHyperbolic) :
    ¬ ∀ (g : ModGroup 3) (a : Curve 3), modActCurve g a = a := by
  intro hall
  rcases hPA 3 le_rfl with ⟨g, hg⟩
  rcases (hMM 3 le_rfl).1 with ⟨a⟩
  exact hg.2 ⟨{a}, Finset.singleton_nonempty a,
    fun x hx y hy hxy => by rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hxy; exact absurd rfl hxy,
    fun x hx => by rw [Finset.mem_singleton.mp hx]; simp [hall g a]⟩

theorem mapTorusGlue_test :
    mapTorusGlue (Homeomorph.refl (PuncturedSphere 3))
      (⟨Complex.I, fun j => by intro h; have := congrArg Complex.im h; simp at this⟩, 1)
      (⟨Complex.I, fun j => by intro h; have := congrArg Complex.im h; simp at this⟩, 0) :=
  ⟨rfl, rfl, rfl⟩

theorem not_mapTorusGlue_zero :
    ¬ mapTorusGlue (Homeomorph.refl (PuncturedSphere 3))
      (⟨Complex.I, fun j => by intro h; have := congrArg Complex.im h; simp at this⟩, 0)
      (⟨Complex.I, fun j => by intro h; have := congrArg Complex.im h; simp at this⟩, 0) := by
  rintro ⟨h, _, _⟩
  exact zero_ne_one (congrArg Subtype.val h)

theorem curveEncloses_witness (hMM : MasurMinskyHyperbolic) :
    ∃ (γ : Circle → PuncturedSphere 3) (j : Fin 3), curveEncloses γ j := by
  rcases (hMM 3 le_rfl).1 with ⟨c⟩
  rcases Quot.exists_rep c with ⟨γ, _⟩
  rcases γ.2.2.1 with ⟨j₁, _, _, h1, _⟩
  exact ⟨γ.1, j₁, h1⟩

theorem not_forall_curveEncloses (hMM : MasurMinskyHyperbolic) :
    ¬ ∀ (γ : Circle → PuncturedSphere 3) (j : Fin 3), curveEncloses γ j := by
  intro hall
  rcases (hMM 3 le_rfl).1 with ⟨c⟩
  rcases Quot.exists_rep c with ⟨γ, _⟩
  rcases γ.2.2.2 with ⟨j, hj⟩
  exact hj (hall γ.1 j)

theorem isEssentialCurve_test (hMM : MasurMinskyHyperbolic) :
    ∃ γ : Circle → PuncturedSphere 3, IsEssentialCurve γ := by
  rcases (hMM 3 le_rfl).1 with ⟨c⟩
  rcases Quot.exists_rep c with ⟨γ, _⟩
  exact ⟨γ.1, γ.2⟩

theorem not_isEssentialCurve_zero (γ : Circle → PuncturedSphere 0) : ¬ IsEssentialCurve γ := by
  rintro ⟨_, _, j, _⟩; exact Fin.elim0 j

theorem curveIsotopic_refl (hMM : MasurMinskyHyperbolic) :
    ∃ γ : {γ : Circle → PuncturedSphere 3 // IsEssentialCurve γ}, CurveIsotopic γ γ := by
  rcases (hMM 3 le_rfl).1 with ⟨c⟩
  rcases Quot.exists_rep c with ⟨γ, _⟩
  exact ⟨γ, Homeomorph.refl _, Homeomorph.refl Circle, isotopicFixInf_refl, fun _ => rfl⟩

theorem not_forall_curveIsotopic (hSlopes : FourPuncturedSphereSlopes) :
    ¬ ∀ γ₁ γ₂ : {γ : Circle → PuncturedSphere 3 // IsEssentialCurve γ}, CurveIsotopic γ₁ γ₂ := by
  intro hall
  rcases hSlopes with ⟨hp, hc, _⟩
  let s1 : FareySlope := Quot.mk _ ⟨(1, 0), by decide⟩
  let s2 : FareySlope := Quot.mk _ ⟨(0, 1), by decide⟩
  have hne : s1 ≠ s2 := by
    intro h
    let hf : FareySlope → Bool := Quot.lift (fun u => decide (u.1.1 = 0)) (by
      rintro u v (heq | hneg)
      · rw [heq]
      · simp [hneg])
    have hval := congrArg hf h
    simp [hf, s1, s2] at hval
  rcases (hp s1).exists with ⟨c₁, hc₁⟩
  rcases (hp s2).exists with ⟨c₂, hc₂⟩
  rcases Quot.exists_rep c₁ with ⟨γ₁, hγ₁⟩
  rcases Quot.exists_rep c₂ with ⟨γ₂, hγ₂⟩
  have hq : Quot.mk CurveIsotopic γ₁ = Quot.mk CurveIsotopic γ₂ := Quot.sound (hall γ₁ γ₂)
  rw [hγ₁, hγ₂] at hq
  rw [hq] at hc₁
  exact hne ((hc c₂).unique hc₁ hc₂)

theorem geomInter_pos_test (hSlopes : FourPuncturedSphereSlopes) :
    ∃ a b : Curve 3, geomInter a b = 2 := by
  rcases hSlopes with ⟨hp, _, hgi⟩
  let s1 : FareySlope := Quot.mk _ ⟨(1, 0), by decide⟩
  let s2 : FareySlope := Quot.mk _ ⟨(0, 1), by decide⟩
  rcases (hp s1).exists with ⟨a, ha⟩
  rcases (hp s2).exists with ⟨b, hb⟩
  refine ⟨a, b, ?_⟩
  rw [hgi s1 s2 a b ha hb]
  have hfd : fareyDet s1 s2 = 1 := by
    apply le_antisymm
    · exact Nat.sInf_le ⟨⟨(1, 0), by decide⟩, ⟨(0, 1), by decide⟩, rfl, rfl, by decide⟩
    · apply le_csInf (⟨1, show 1 ∈ {k : ℕ | ∃ u v, Quot.mk FareySlopeRel u = s1 ∧
          Quot.mk FareySlopeRel v = s2 ∧ (u.1.1 * v.1.2 - u.1.2 * v.1.1).natAbs = k} from
        ⟨⟨(1, 0), by decide⟩, ⟨(0, 1), by decide⟩, rfl, rfl, by decide⟩⟩)
      rintro k ⟨u, v, hu, hv, hk⟩
      have hrep : ∀ a b : {u : ℤ × ℤ // Int.gcd u.1 u.2 = 1},
          Quot.mk FareySlopeRel a = Quot.mk FareySlopeRel b → FareySlopeRel a b := by
        intro a b h
        have heqv : Equivalence FareySlopeRel :=
          ⟨fun _ => Or.inl rfl,
           fun h => Or.elim h (fun e => Or.inl e.symm) (fun e => Or.inr (by ext <;> simp [e])),
           fun h1 h2 => by
             rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2
             · exact Or.inl (e1.trans e2)
             · exact Or.inr (e1.trans e2)
             · exact Or.inr (by ext <;> simp [e1, e2])
             · exact Or.inl (by ext <;> simp [e1, e2])⟩
        exact Quotient.exact (s := ⟨FareySlopeRel, heqv⟩) h
      have hu' := hrep u ⟨(1, 0), by decide⟩ hu
      have hv' := hrep v ⟨(0, 1), by decide⟩ hv
      rcases hu' with hu1 | hu1 <;> rcases hv' with hv1 | hv1 <;>
        simp [hu1, hv1] at hk <;> omega
  rw [hfd]

theorem not_forall_geomInter_zero (hSlopes : FourPuncturedSphereSlopes) :
    ¬ ∀ a b : Curve 3, geomInter a b = 0 := by
  intro hall
  rcases geomInter_pos_test hSlopes with ⟨a, b, h⟩
  have := hall a b
  omega

theorem curveGraph_adj_test (hSlopes : FourPuncturedSphereSlopes) :
    ∃ a b : Curve 3, (CurveGraph 3).Adj a b := by
  rcases geomInter_pos_test hSlopes with ⟨a, b, hab⟩
  rcases hSlopes with ⟨_, hc, hgi⟩
  have hba : geomInter b a = 2 := by
    have hsym : ∀ x y : Curve 3, geomInter x y = geomInter y x := fun x y => by
      simp only [geomInter]
      congr 1; ext k; constructor <;> rintro ⟨γ₁, γ₂, h1, h2, hfin, hcard⟩ <;>
        exact ⟨γ₂, γ₁, h2, h1, by rwa [Set.inter_comm], by rwa [Set.inter_comm]⟩
    rw [hsym, hab]
  refine ⟨a, b, ?_, Or.inl ⟨rfl, hab.le, hba.le⟩⟩
  intro heq
  subst heq
  rcases (hc a).exists with ⟨p, hp⟩
  rw [hgi p p a a hp hp] at hab
  have h0 : fareyDet p p = 0 := by
    rcases Quot.exists_rep p with ⟨u, hu⟩
    exact Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨u, u, hu, hu, by ring_nf; rfl⟩)
  omega

theorem not_curveGraph_adj_self (a : Curve 3) : ¬ (CurveGraph 3).Adj a a :=
  (CurveGraph 3).loopless.irrefl a

theorem projFuncRel_refl :
    ProjFuncRel 3 ⟨fun _ => 0, fun _ => le_rfl⟩ ⟨fun _ => 0, fun _ => le_rfl⟩ :=
  ⟨1, one_pos, fun _ => by simp⟩

theorem not_projFuncRel_zero_one (hMM : MasurMinskyHyperbolic) :
    ¬ ProjFuncRel 3 ⟨fun _ => 0, fun _ => le_rfl⟩ ⟨fun _ => 1, fun _ => zero_le_one⟩ := by
  rintro ⟨r, _, h⟩
  rcases (hMM 3 le_rfl).1 with ⟨c⟩
  have := h c
  norm_num at this

theorem zeroProjFunc_eq : zeroProjFunc 3 = Quot.mk _ ⟨fun _ => 0, fun _ => le_rfl⟩ := rfl

theorem zeroProjFunc_ne_one (hMM : MasurMinskyHyperbolic) :
    zeroProjFunc 3 ≠ Quot.mk _ ⟨fun _ => 1, fun _ => zero_le_one⟩ := by
  intro h
  rcases (hMM 3 le_rfl).1 with ⟨c⟩
  let isZero : ProjCurveFunc 3 → Prop :=
    Quot.lift (fun f => f.1 c = 0) (by
      rintro f g ⟨r, hr, hfg⟩
      simp only [hfg c, mul_eq_zero, hr.ne', false_or])
  have h1 : isZero (zeroProjFunc 3) := rfl
  rw [h] at h1
  norm_num [isZero] at h1

theorem curveToProj_eq (a : Curve 3) :
    curveToProj a = Quot.mk _ ⟨fun b => (geomInter a b : ℝ), fun _ => Nat.cast_nonneg _⟩ := rfl

theorem not_forall_curveToProj_zero (hEmb : ThurstonCurveEmbeddingPMF) (hMM : MasurMinskyHyperbolic) :
    ¬ ∀ a : Curve 3, curveToProj a = zeroProjFunc 3 := by
  intro hall
  rcases (hMM 3 le_rfl).1 with ⟨a⟩
  exact (hEmb 3 le_rfl a).1 (hall a)

theorem modActPMF_one (hDyn : NielsenThurstonDynamics) (hPA : ThurstonPennerPseudoAnosov) :
    ∃ F : PMF 3, modActPMF (modOne 3) F = F := by
  rcases hPA 3 le_rfl with ⟨f, hf⟩
  rcases hDyn 3 le_rfl f hf with ⟨Fp, _⟩
  exact ⟨Fp, modActPMF_one_eq Fp⟩

theorem not_forall_modActPMF_eq (hEmb : ThurstonCurveEmbeddingPMF) (hPA : ThurstonPennerPseudoAnosov)
    (hMM : MasurMinskyHyperbolic) :
    ¬ ∀ (g : ModGroup 3) (F : PMF 3), modActPMF g F = F := by
  intro hall
  rcases hPA 3 le_rfl with ⟨g, hg⟩
  rcases (hMM 3 le_rfl).1 with ⟨a⟩
  have hne_a : modActCurve g a ≠ a := by
    intro hfix
    exact hg.2 ⟨{a}, Finset.singleton_nonempty a, fun x hx y hy hxy => by
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hxy; exact absurd rfl hxy,
      fun x hx => by rw [Finset.mem_singleton.mp hx]; simp [hfix]⟩
  have hne1 : curveToProj a ≠ zeroProjFunc 3 := (hEmb 3 le_rfl a).1
  have hne2 : curveToProj (modActCurve g a) ≠ zeroProjFunc 3 := (hEmb 3 le_rfl (modActCurve g a)).1
  let Fa : PMF 3 := ⟨curveToProj a, hne1, subset_closure (Set.mem_range_self a)⟩
  have h1 := congrArg Subtype.val (hall g Fa)
  rw [modActPMF_curveToProj g a hne1 hne2] at h1
  exact hne_a ((hEmb 3 le_rfl a).2 _ h1.symm).symm

theorem isMinimalPMF_witness (hDyn : NielsenThurstonDynamics) (hPA : ThurstonPennerPseudoAnosov) :
    ∃ F : PMF 3, IsMinimalPMF F := by
  rcases hPA 3 le_rfl with ⟨f, hf⟩
  rcases hDyn 3 le_rfl f hf with ⟨Fp, _, _, hmin, _⟩
  exact ⟨Fp, hmin⟩

theorem not_forall_isMinimalPMF (hEmb : ThurstonCurveEmbeddingPMF) (hMM : MasurMinskyHyperbolic)
    (hSlopes : FourPuncturedSphereSlopes) :
    ¬ ∀ F : PMF 3, IsMinimalPMF F := by
  intro hall
  rcases (hMM 3 le_rfl).1 with ⟨a⟩
  rcases hSlopes with ⟨_, hc, hgi⟩
  rcases (hc a).exists with ⟨p, hp⟩
  have hne : curveToProj a ≠ zeroProjFunc 3 := (hEmb 3 le_rfl a).1
  let Fa : PMF 3 := ⟨curveToProj a, hne, subset_closure (Set.mem_range_self a)⟩
  have h0 : geomInter a a = 0 := by
    rw [hgi p p a a hp hp]
    rcases Quot.exists_rep p with ⟨u, hu⟩
    have : fareyDet p p = 0 :=
      Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨u, u, hu, hu, by ring_nf; rfl⟩)
    rw [this]
  have hne0 := hall Fa ⟨fun b => (geomInter a b : ℝ), fun _ => Nat.cast_nonneg _⟩ rfl a
  simp [h0] at hne0

private lemma gromovProd_tendsto_of_pos_transLen {V : Type} (G : SimpleGraph V) (hConn : G.Connected)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (hhyp : ∀ x y z u : V, min (gromovProd G x y u) (gromovProd G x u z) - δ ≤ gromovProd G x y z)
    (hBH : BridsonHaefligerQuasiGeodesic)
    (T : V → V) (hT : ∀ u v : V, G.dist (T u) (T v) = G.dist u v) (x : V)
    (htau : 0 < stableTransLen G T x) :
    Filter.Tendsto (fun p : ℕ × ℕ => gromovProd G x (T^[p.1] x) (T^[p.2] x))
      Filter.atTop Filter.atTop := by
  let α : ℕ → V := fun k => T^[k] x
  let c₁ : ℝ := stableTransLen G T x
  let c₂ : ℝ := (G.dist x (T x) : ℝ)
  have hdist_shift : ∀ i j : ℕ, G.dist (α i) (α j) = G.dist x (α (max i j - min i j)) := by
    intro i j
    have hstep : ∀ a b : ℕ, G.dist (α a) (α (a + b)) = G.dist x (α b) := by
      intro a b
      induction a with
      | zero => simp [α]
      | succ a ih =>
        dsimp only [α]
        rw [Nat.succ_add, Function.iterate_succ_apply', Function.iterate_succ_apply', hT]
        exact ih
    rcases le_total i j with hij | hji
    · rw [max_eq_right hij, min_eq_left hij]
      have := hstep i (j - i); rwa [Nat.add_sub_cancel' hij] at this
    · rw [max_eq_left hji, min_eq_right hji, SimpleGraph.dist_comm]
      have := hstep j (i - j); rwa [Nat.add_sub_cancel' hji] at this
  have hdist_le : ∀ m : ℕ, G.dist x (α m) ≤ m * G.dist x (T x) := by
    intro m
    induction m with
    | zero => simp [α]
    | succ m ih =>
      have htri := hConn.dist_triangle (u := x) (v := α m) (w := α (m + 1))
      have h1 : G.dist (α m) (α (m + 1)) = G.dist x (T x) := by
        have := hdist_shift m (m + 1)
        simp [α] at this ⊢; exact this
      linarith
  have hqg : ∀ i j : ℕ, c₁ * |(i : ℝ) - j| ≤ (G.dist (α i) (α j) : ℝ) ∧
      (G.dist (α i) (α j) : ℝ) ≤ c₂ * |(i : ℝ) - j| := by
    intro i j
    rw [hdist_shift i j]
    set m : ℕ := max i j - min i j
    have hm_abs : |(i : ℝ) - j| = (m : ℝ) := by
      dsimp only [m]
      rcases le_total i j with hij | hji
      · rw [max_eq_right hij, min_eq_left hij, abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hij)),
          neg_sub, Nat.cast_sub hij]
      · rw [max_eq_left hji, min_eq_right hji, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hji)),
          Nat.cast_sub hji]
    rw [hm_abs]
    constructor
    · by_cases hm0 : m = 0
      · rw [hm0]; simp
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have hle : c₁ ≤ (G.dist x (α m) : ℝ) / m :=
          csInf_le ⟨0, by rintro r ⟨k, _, rfl⟩; positivity⟩ ⟨m, hm1, rfl⟩
        have hmpos : (0 : ℝ) < (m : ℝ) := by positivity
        exact (le_div_iff₀ hmpos).mp hle
    · have h1 := hdist_le m
      dsimp only [c₂]
      exact_mod_cast (by simpa [mul_comm] using h1 : G.dist x (α m) ≤ G.dist x (T x) * m)
  rcases hBH V G δ c₁ c₂ hConn hδ htau (Nat.cast_nonneg _) hhyp with ⟨R, _, hstab⟩
  have hgp_lb : ∀ j k : ℕ, j ≤ k → c₁ * (j : ℝ) - 2 * R ≤ gromovProd G x (α j) (α k) := by
    intro j k hjk
    rcases hstab α hqg j k hjk with ⟨q, hgeo, hqR⟩
    have htri1 : (G.dist x (α j) : ℝ) ≤ (G.dist x q : ℝ) + (G.dist q (α j) : ℝ) := by
      exact_mod_cast hConn.dist_triangle (u := x) (v := q) (w := α j)
    have htri2 : (G.dist (α j) (α k) : ℝ) ≤ (G.dist (α j) q : ℝ) + (G.dist q (α k) : ℝ) := by
      exact_mod_cast hConn.dist_triangle (u := α j) (v := q) (w := α k)
    have hgeo' : (G.dist x q : ℝ) + (G.dist q (α k) : ℝ) = (G.dist x (α k) : ℝ) := by
      exact_mod_cast hgeo
    have hsym : (G.dist q (α j) : ℝ) = (G.dist (α j) q : ℝ) := by
      rw [SimpleGraph.dist_comm]
    have hlb : c₁ * (j : ℝ) ≤ (G.dist x (α j) : ℝ) := by
      have := (hqg 0 j).1
      simp only [α, Function.iterate_zero, id_eq, Nat.cast_zero, zero_sub, abs_neg, Nat.abs_cast] at this
      exact this
    unfold gromovProd
    linarith
  have hgp_symm : ∀ i j : ℕ, gromovProd G x (α i) (α j) = gromovProd G x (α j) (α i) := by
    intro i j; unfold gromovProd; rw [SimpleGraph.dist_comm (u := α i) (v := α j)]; ring
  rw [Filter.tendsto_atTop]
  intro M
  rcases exists_nat_gt ((M + 2 * R) / c₁) with ⟨N, hN⟩
  rw [Filter.eventually_atTop]
  refine ⟨(N, N), fun p hp => ?_⟩
  have hmin : N ≤ min p.1 p.2 := le_min hp.1 hp.2
  have h1 : M + 2 * R < c₁ * (N : ℝ) := by
    have := (div_lt_iff₀ htau).mp hN; dsimp only [c₁]; linarith
  have h2 : c₁ * (N : ℝ) ≤ c₁ * ((min p.1 p.2 : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hmin) htau.le
  rcases le_total p.1 p.2 with hle | hle
  · have h3 := hgp_lb p.1 p.2 hle
    rw [min_eq_left hle] at h2; linarith
  · rw [hgp_symm]
    have h3 := hgp_lb p.2 p.1 hle
    rw [min_eq_right hle] at h2; linarith

theorem topEquivPMF_witness (hPA : ThurstonPennerPseudoAnosov) (hDyn : NielsenThurstonDynamics)
    (hMM1 : MasurMinskyHyperbolic) (hMM2 : MasurMinskyPositiveTranslation)
    (hBH : BridsonHaefligerQuasiGeodesic) (hKl : KlarreichBoundary) :
    ∃ F : PMF 4, TopEquivPMF F F := by
  rcases hPA 4 (by decide) with ⟨f, hf⟩
  rcases hMM1 4 (by decide) with ⟨⟨x⟩, hConn, δ, hδ, hhyp⟩
  rcases hDyn 4 (by decide) f hf with ⟨Fp, _, _, hmin, _, _, _, hlim⟩
  have htau : 0 < stableTransLen (CurveGraph 4) (modActCurve f) x := hMM2 4 le_rfl f x hf
  have htend_prod := gromovProd_tendsto_of_pos_transLen (CurveGraph 4) hConn δ hδ hhyp hBH
    (modActCurve f) (modActCurve_dist f) x htau
  have htend_diag : Filter.Tendsto (fun k : ℕ => gromovProd (CurveGraph 4) x ((modActCurve f)^[k] x) ((modActCurve f)^[k] x))
      Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    rcases (Filter.tendsto_atTop.mp htend_prod M).exists_forall_of_atTop with ⟨p, hp⟩
    rw [Filter.eventually_atTop]
    exact ⟨max p.1 p.2, fun k hk => hp (k, k) ⟨le_trans (le_max_left _ _) hk, le_trans (le_max_right _ _) hk⟩⟩
  exact ⟨Fp, hKl 4 (by decide) x (fun k => (modActCurve f)^[k] x) (fun k => (modActCurve f)^[k] x)
    Fp Fp hmin hmin htend_prod htend_prod htend_diag (hlim x).1 (hlim x).1⟩

theorem not_forall_topEquivPMF (hEmb : ThurstonCurveEmbeddingPMF) (hSlopes : FourPuncturedSphereSlopes) :
    ¬ ∀ F F' : PMF 3, TopEquivPMF F F' := by
  intro hall
  rcases geomInter_pos_test hSlopes with ⟨a, b, hab⟩
  let Fa : PMF 3 := ⟨curveToProj a, (hEmb 3 le_rfl a).1, subset_closure (Set.mem_range_self a)⟩
  let Fb : PMF 3 := ⟨curveToProj b, (hEmb 3 le_rfl b).1, subset_closure (Set.mem_range_self b)⟩
  have htop := hall Fa Fb
    ⟨fun c => (geomInter a c : ℝ), fun _ => Nat.cast_nonneg _⟩
    ⟨fun c => (geomInter b c : ℝ), fun _ => Nat.cast_nonneg _⟩
    (fun _ => a) (fun _ => b) (fun _ => 1) (fun _ => 1)
    rfl rfl (fun _ => one_pos) (fun _ => one_pos)
    (fun c => by simp)
    (fun c => by simp)
  simp only [one_mul, hab, Nat.cast_ofNat] at htop
  have h20 : (2 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds htop
  norm_num at h20

theorem isUniquelyErgodicPMF_witness (hPA : ThurstonPennerPseudoAnosov)
    (hDyn : NielsenThurstonDynamics) (hUE : PseudoAnosovUniqueErgodicity) :
    ∃ F : PMF 3, IsUniquelyErgodicPMF F := by
  rcases hPA 3 le_rfl with ⟨f, hf⟩
  rcases hDyn 3 le_rfl f hf with ⟨Fp, _, _, hmin, _, hfix, _⟩
  exact ⟨Fp, hUE 3 le_rfl f Fp hf hmin hfix⟩

theorem not_forall_isUniquelyErgodicPMF (hEmb : ThurstonCurveEmbeddingPMF)
    (hMM : MasurMinskyHyperbolic) (hSlopes : FourPuncturedSphereSlopes) :
    ¬ ∀ F : PMF 3, IsUniquelyErgodicPMF F := fun hall =>
  not_forall_isMinimalPMF hEmb hMM hSlopes fun F => (hall F).1

theorem isPeriodicMod_witness (hBr : BirmanBraidMappingClass) :
    IsPeriodicMod (modOne 3) := by
  rcases hBr 3 le_rfl with ⟨_, _, hnil, hcat, _, _⟩
  refine ⟨1, le_rfl, ?_⟩
  have hm := hcat [] []
  simp only [List.append_nil, hnil] at hm
  simpa using hm.symm

theorem not_forall_isPeriodicMod (hPA : ThurstonPennerPseudoAnosov) :
    ¬ ∀ g : ModGroup 3, IsPeriodicMod g := by
  intro hall
  rcases hPA 3 le_rfl with ⟨g, hg⟩
  exact hg.1 (hall g)

theorem isReducibleMod_one (hMM : MasurMinskyHyperbolic) :
    IsReducibleMod (modOne 3) := by
  rcases (hMM 3 le_rfl).1 with ⟨a⟩
  exact ⟨{a}, Finset.singleton_nonempty a, fun x hx y hy hxy => by
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy] at hxy; exact absurd rfl hxy,
    fun x hx => by rw [Finset.mem_singleton.mp hx]; simp [modActCurve_one_eq]⟩

theorem not_forall_isReducibleMod (hPA : ThurstonPennerPseudoAnosov) :
    ¬ ∀ g : ModGroup 3, IsReducibleMod g := by
  intro hall
  rcases hPA 3 le_rfl with ⟨g, hg⟩
  exact hg.2 (hall g)

theorem isPseudoAnosov_witness (hPA : ThurstonPennerPseudoAnosov) :
    ∃ g : ModGroup 3, IsPseudoAnosov g := hPA 3 le_rfl

theorem not_isPseudoAnosov_one (hBr : BirmanBraidMappingClass) :
    ¬ IsPseudoAnosov (modOne 3) := fun h => h.1 (isPeriodicMod_witness hBr)

/-- The ray `t ↦ -(1 - t)/t` from `∞` to `0`, for the test arcs. -/
private noncomputable def stdRay (t : Set.Ioo (0 : ℝ) 1) : ℂ := -(((1 - t.1) / t.1 : ℝ) : ℂ)

/-- The vertical line `Re z = x`, for the test arcs. -/
private noncomputable def stdVertLine (x : ℝ) (t : Set.Ioo (0 : ℝ) 1) : ℂ :=
  (x : ℂ) + Complex.I * (((2 * t.1 - 1) / (t.1 * (1 - t.1)) : ℝ) : ℂ)

private noncomputable def stdRayArc (n : ℕ) (hn : 1 ≤ n) :
    {α : Set.Ioo (0 : ℝ) 1 → PuncturedSphere n // IsEssentialArc α} := by
  refine ⟨fun t => ⟨stdRay t, fun j => ?_⟩, ?_⟩
  · intro heq
    have hre := congrArg Complex.re heq
    simp only [stdRay, Complex.neg_re, Complex.ofReal_re, Complex.natCast_re] at hre
    have ht0 : 0 < t.1 := t.2.1
    have ht1 : 0 < 1 - t.1 := sub_pos.mpr t.2.2
    have hpos : 0 < (1 - t.1) / t.1 := div_pos ht1 ht0
    have hj : (0 : ℝ) ≤ (j.val : ℝ) := Nat.cast_nonneg _
    linarith
  · refine ⟨?_, ?_, Or.inl ⟨⟨0, hn⟩, ?_⟩⟩
    · let g : PuncturedSphere n → ℝ := fun z => 1 / (1 + |z.1.re|)
      have hf : Continuous (fun t : Set.Ioo (0 : ℝ) 1 => (⟨stdRay t, fun j => by
          intro heq; have hre := congrArg Complex.re heq
          simp only [stdRay, Complex.neg_re, Complex.ofReal_re, Complex.natCast_re] at hre
          have := div_pos (sub_pos.mpr t.2.2) t.2.1; linarith [Nat.cast_nonneg (α := ℝ) j.val]⟩ : PuncturedSphere n)) := by
        apply Continuous.subtype_mk
        exact (Complex.continuous_ofReal.comp ((continuous_const.sub continuous_subtype_val).div
          continuous_subtype_val (fun t => t.2.1.ne'))).neg
      have hg : Continuous g :=
        continuous_const.div (continuous_const.add (Complex.continuous_re.comp continuous_subtype_val).abs)
          (fun z => by positivity)
      have hcomp : g ∘ (fun t : Set.Ioo (0 : ℝ) 1 => (⟨stdRay t, fun j => by
          intro heq; have hre := congrArg Complex.re heq
          simp only [stdRay, Complex.neg_re, Complex.ofReal_re, Complex.natCast_re] at hre
          have := div_pos (sub_pos.mpr t.2.2) t.2.1; linarith [Nat.cast_nonneg (α := ℝ) j.val]⟩ : PuncturedSphere n)) =
          Subtype.val := by
        funext t
        dsimp [g, stdRay]
        have ht0 : 0 < t.1 := t.2.1
        have hpos : 0 < (1 - t.1) / t.1 := div_pos (sub_pos.mpr t.2.2) ht0
        rw [abs_of_neg (neg_lt_zero.mpr hpos), neg_neg]
        field_simp; ring
      exact Topology.IsEmbedding.of_comp hf hg (by rw [hcomp]; exact Topology.IsEmbedding.subtypeVal)
    · have hnorm : (fun t : Set.Ioo (0 : ℝ) 1 => ‖stdRay t‖) = fun t => t.1⁻¹ - 1 := by
        funext t
        simp only [stdRay, norm_neg, Complex.norm_real, Real.norm_eq_abs]
        have hpos : 0 < (1 - t.1) / t.1 := div_pos (sub_pos.mpr t.2.2) t.2.1
        rw [abs_of_pos hpos]; field_simp [t.2.1.ne']
      rw [hnorm]
      have hinv : Filter.Tendsto (fun x : ℝ => x⁻¹ - 1) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
        Filter.Tendsto.atTop_add tendsto_inv_nhdsGT_zero tendsto_const_nhds
      exact hinv.comp Filter.tendsto_comap
    · have hcont : ContinuousAt (fun x : ℝ => -(((1 - x) / x : ℝ) : ℂ)) 1 :=
        ((Complex.continuous_ofReal.continuousAt.comp
          (((continuousAt_const.sub continuousAt_id).div continuousAt_id one_ne_zero)))).neg
      have hval : -(((1 - (1 : ℝ)) / (1 : ℝ) : ℝ) : ℂ) = ((0 : ℕ) : ℂ) := by norm_num
      rw [← hval]
      exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).comp Filter.tendsto_comap

private lemma stdVertLine_re (x : ℝ) (t : Set.Ioo (0 : ℝ) 1) :
    (stdVertLine x t).re = x := by
  rw [stdVertLine, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im]; ring

private lemma stdVertLine_im (x : ℝ) (t : Set.Ioo (0 : ℝ) 1) :
    (stdVertLine x t).im = (2 * t.1 - 1) / (t.1 * (1 - t.1)) := by
  rw [stdVertLine, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, Complex.ofReal_im]; ring

private noncomputable def stdVertLineArc :
    {α : Set.Ioo (0 : ℝ) 1 → PuncturedSphere 3 // IsEssentialArc α} := by
  have hne : ∀ (t : Set.Ioo (0 : ℝ) 1) (j : Fin 3), stdVertLine (1 / 2) t ≠ (j.val : ℂ) := by
    intro t j heq
    have hre := congrArg Complex.re heq
    rw [stdVertLine_re, Complex.natCast_re] at hre
    fin_cases j <;> norm_num at hre
  refine ⟨fun t => ⟨stdVertLine (1 / 2) t, hne t⟩, ?_, ?_, Or.inr ⟨?_, ?_⟩⟩
  · let g : PuncturedSphere 3 → ℝ := fun z => 1 / 2 + z.1.im / (2 * (Real.sqrt (z.1.im ^ 2 + 4) + 2))
    have hf : Continuous (fun t : Set.Ioo (0 : ℝ) 1 => (⟨stdVertLine (1 / 2) t, hne t⟩ : PuncturedSphere 3)) := by
      apply Continuous.subtype_mk
      refine continuous_const.add (continuous_const.mul (Complex.continuous_ofReal.comp ?_))
      exact ((continuous_const.mul continuous_subtype_val).sub continuous_const).div
        (continuous_subtype_val.mul (continuous_const.sub continuous_subtype_val))
        (fun t => mul_ne_zero t.2.1.ne' (sub_pos.mpr t.2.2).ne')
    have hg : Continuous g := by
      refine continuous_const.add ((Complex.continuous_im.comp continuous_subtype_val).div ?_ fun z => ?_)
      · exact continuous_const.mul ((((Complex.continuous_im.comp continuous_subtype_val).pow 2).add continuous_const).sqrt.add continuous_const)
      · have hsq : 0 ≤ Real.sqrt (z.1.im ^ 2 + 4) := Real.sqrt_nonneg _
        linarith
    have hcomp : g ∘ (fun t : Set.Ioo (0 : ℝ) 1 => (⟨stdVertLine (1 / 2) t, hne t⟩ : PuncturedSphere 3)) = Subtype.val := by
      funext t
      dsimp only [Function.comp_def, g]
      rw [stdVertLine_im]
      have ht0 : 0 < t.1 := t.2.1
      have ht1 : 0 < 1 - t.1 := sub_pos.mpr t.2.2
      have hden : 0 < t.1 * (1 - t.1) := mul_pos ht0 ht1
      have hnum : 0 < 2 * t.1 ^ 2 - 2 * t.1 + 1 := by nlinarith
      have hsq : ((2 * t.1 - 1) / (t.1 * (1 - t.1))) ^ 2 + 4 = ((2 * t.1 ^ 2 - 2 * t.1 + 1) / (t.1 * (1 - t.1))) ^ 2 := by
        field_simp [hden.ne']; ring
      rw [hsq, Real.sqrt_sq (div_pos hnum hden).le]
      have hsum : (2 * t.1 ^ 2 - 2 * t.1 + 1) / (t.1 * (1 - t.1)) + 2 = 1 / (t.1 * (1 - t.1)) := by
        field_simp [hden.ne']; ring
      rw [hsum]
      field_simp [hden.ne']; ring
    exact Topology.IsEmbedding.of_comp hf hg (by rw [hcomp]; exact Topology.IsEmbedding.subtypeVal)
  · have hge : ∀ t : Set.Ioo (0 : ℝ) 1, (1 - 2 * t.1) / t.1 ≤ ‖stdVertLine (1 / 2) t‖ := by
      intro t
      have h1 : |(2 * t.1 - 1) / (t.1 * (1 - t.1))| ≤ ‖stdVertLine (1 / 2) t‖ := by
        have := Complex.abs_im_le_norm (stdVertLine (1 / 2) t)
        rwa [stdVertLine_im] at this
      have ht0 : 0 < t.1 := t.2.1
      have ht1 : 0 < 1 - t.1 := sub_pos.mpr t.2.2
      by_cases h : t.1 ≤ 1 / 2
      · have h2 : (1 - 2 * t.1) / t.1 ≤ (1 - 2 * t.1) / (t.1 * (1 - t.1)) := by
          rw [div_le_div_iff₀ ht0 (mul_pos ht0 ht1)]
          exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
        have h3 : (1 - 2 * t.1) / (t.1 * (1 - t.1)) ≤ |(2 * t.1 - 1) / (t.1 * (1 - t.1))| := by
          calc (1 - 2 * t.1) / (t.1 * (1 - t.1)) = -((2 * t.1 - 1) / (t.1 * (1 - t.1))) := by ring
            _ ≤ |(2 * t.1 - 1) / (t.1 * (1 - t.1))| := neg_le_abs _
        linarith
      · have hneg : (1 - 2 * t.1) / t.1 < 0 := div_neg_of_neg_of_pos (by linarith) ht0
        linarith [norm_nonneg (stdVertLine (1 / 2) t)]
    have hlim : Filter.Tendsto (fun x : ℝ => x⁻¹ - 2) (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop :=
      Filter.Tendsto.atTop_add tendsto_inv_nhdsGT_zero tendsto_const_nhds
    refine Filter.tendsto_atTop_mono hge ?_
    have heq : (fun t : Set.Ioo (0 : ℝ) 1 => (1 - 2 * t.1) / t.1) = fun t => t.1⁻¹ - 2 := by
      funext t; field_simp [t.2.1.ne']
    rw [heq]; exact hlim.comp Filter.tendsto_comap
  · have hge : ∀ t : Set.Ioo (0 : ℝ) 1, (2 * t.1 - 1) / (1 - t.1) ≤ ‖stdVertLine (1 / 2) t‖ := by
      intro t
      have h1 : |(2 * t.1 - 1) / (t.1 * (1 - t.1))| ≤ ‖stdVertLine (1 / 2) t‖ := by
        have := Complex.abs_im_le_norm (stdVertLine (1 / 2) t)
        rwa [stdVertLine_im] at this
      have ht0 : 0 < t.1 := t.2.1
      have ht1 : 0 < 1 - t.1 := sub_pos.mpr t.2.2
      by_cases h : 1 / 2 ≤ t.1
      · have h2 : (2 * t.1 - 1) / (1 - t.1) ≤ (2 * t.1 - 1) / (t.1 * (1 - t.1)) := by
          rw [div_le_div_iff₀ ht1 (mul_pos ht0 ht1)]
          exact mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
        have h3 := le_abs_self ((2 * t.1 - 1) / (t.1 * (1 - t.1)))
        linarith
      · have hneg : (2 * t.1 - 1) / (1 - t.1) < 0 := div_neg_of_neg_of_pos (by linarith) ht1
        linarith [norm_nonneg (stdVertLine (1 / 2) t)]
    have hsub : Filter.Tendsto (fun x : ℝ => 1 - x) (nhdsWithin 1 (Set.Iio 1)) (nhdsWithin 0 (Set.Ioi 0)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_nhdsWithin_of_forall fun x hx => sub_pos.mpr hx⟩
      have hca : ContinuousAt (fun x : ℝ => 1 - x) 1 := continuousAt_const.sub continuousAt_id
      simpa using hca.tendsto.mono_left nhdsWithin_le_nhds
    have hlim : Filter.Tendsto (fun x : ℝ => (1 - x)⁻¹ - 2) (nhdsWithin 1 (Set.Iio 1)) Filter.atTop :=
      (Filter.Tendsto.atTop_add tendsto_inv_nhdsGT_zero tendsto_const_nhds).comp hsub
    refine Filter.tendsto_atTop_mono hge ?_
    have heq : (fun t : Set.Ioo (0 : ℝ) 1 => (2 * t.1 - 1) / (1 - t.1)) = fun t => (1 - t.1)⁻¹ - 2 := by
      funext t; field_simp [(sub_pos.mpr t.2.2).ne']; ring
    rw [heq]; exact hlim.comp Filter.tendsto_comap
  · have h0 : ((0 : Fin 3).val : ℂ) ∉ Set.range (fun t => stdVertLine (1 / 2) t) := by
      rintro ⟨t, ht⟩; exact hne t 0 ht
    have h1 : ((1 : Fin 3).val : ℂ) ∉ Set.range (fun t => stdVertLine (1 / 2) t) := by
      rintro ⟨t, ht⟩; exact hne t 1 ht
    refine ⟨0, 1, h0, h1, ?_⟩
    rintro ⟨γ, _⟩
    have hcont : Continuous (fun s : unitInterval => (γ s).1.re) :=
      Complex.continuous_re.comp (continuous_subtype_val.comp γ.continuous)
    have hp0 : (γ (Set.projIcc 0 1 zero_le_one 0)).1.re = 0 := by
      have h0eq : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := Subtype.ext (by simp)
      rw [h0eq, γ.source]; simp
    have hp1 : (γ (Set.projIcc 0 1 zero_le_one 1)).1.re = 1 := by
      have h1eq : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := Subtype.ext (by simp)
      rw [h1eq, γ.target]; simp
    have hivt : (1 / 2 : ℝ) ∈ Set.Icc ((γ (Set.projIcc 0 1 zero_le_one 0)).1.re) ((γ (Set.projIcc 0 1 zero_le_one 1)).1.re) := by
      rw [hp0, hp1]; constructor <;> norm_num
    rcases intermediate_value_Icc zero_le_one (f := fun s : ℝ => (γ (Set.projIcc 0 1 zero_le_one s)).1.re)
        (hcont.comp continuous_projIcc).continuousOn hivt with ⟨s, hs, hre⟩
    let y : ℝ := (γ (Set.projIcc 0 1 zero_le_one s)).1.im
    let t₀ : ℝ := 1 / 2 + y / (2 * (Real.sqrt (y ^ 2 + 4) + 2))
    have hden : 0 < Real.sqrt (y ^ 2 + 4) + 2 := by linarith [Real.sqrt_nonneg (y ^ 2 + 4)]
    have hy_lt : |y| < Real.sqrt (y ^ 2 + 4) + 2 := by
      have h1 : |y| ≤ Real.sqrt (y ^ 2 + 4) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith)
      linarith
    have ht0_mem : t₀ ∈ Set.Ioo (0 : ℝ) 1 := by
      have hdiv : |y / (2 * (Real.sqrt (y ^ 2 + 4) + 2))| < 1 / 2 := by
        rw [abs_div, abs_of_pos (by linarith : 0 < 2 * (Real.sqrt (y ^ 2 + 4) + 2)), div_lt_iff₀ (by linarith)]
        linarith
      rcases abs_lt.mp hdiv with ⟨hlo, hhi⟩
      exact ⟨by dsimp [t₀]; linarith, by dsimp [t₀]; linarith⟩
    have him : (2 * t₀ - 1) / (t₀ * (1 - t₀)) = y := by
      have hsq : Real.sqrt (y ^ 2 + 4) ^ 2 = y ^ 2 + 4 := Real.sq_sqrt (by positivity)
      have hne1 : Real.sqrt (y ^ 2 + 4) + 2 ≠ 0 := hden.ne'
      have hprod : t₀ * (1 - t₀) = 1 / (Real.sqrt (y ^ 2 + 4) + 2) := by
        dsimp [t₀]; field_simp [hne1]; nlinarith [hsq]
      rw [hprod]
      dsimp [t₀]; field_simp [hne1]; ring
    apply (γ (Set.projIcc 0 1 zero_le_one s)).2
    refine ⟨⟨t₀, ht0_mem⟩, Complex.ext ?_ ?_⟩
    · rw [stdVertLine_re]; exact hre.symm
    · rw [stdVertLine_im]; exact him

private lemma stdRay_not_arcIsotopic_stdVertLine :
    ¬ ArcIsotopic (stdRayArc 3 (by decide)) stdVertLineArc := by
  rintro ⟨f, φ, hiso, hact⟩
  rcases hiso with ⟨H, _, _, hOP, _, h1⟩
  rcases (h1 ▸ hOP 1) with ⟨fExt, hfExt, _⟩
  let seq : ℕ → Set.Ioo (0 : ℝ) 1 := fun k =>
    ⟨1 - 1 / ((k : ℝ) + 2), ⟨by
      have : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one (by linarith)).mpr this
      linarith, by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 2) := by positivity
      linarith⟩⟩
  have hseq_tend : Filter.Tendsto (fun k => (seq k).1) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Filter.Tendsto.atTop_add tendsto_natCast_atTop_atTop tendsto_const_nhds)
    have h1 := Filter.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ))) h0
    simpa [seq] using h1
  have hray_tend : Filter.Tendsto (fun k => ((stdRayArc 3 (by decide)).1 (seq k)).1) Filter.atTop (nhds 0) := by
    have h1' : Filter.Tendsto (fun x : ℝ => -(((1 - x) / x : ℝ) : ℂ)) (nhds 1) (nhds 0) := by
      have hcont : ContinuousAt (fun x : ℝ => -(((1 - x) / x : ℝ) : ℂ)) 1 :=
        ((Complex.continuous_ofReal.continuousAt.comp
          ((continuousAt_const.sub continuousAt_id).div continuousAt_id one_ne_zero))).neg
      simpa using hcont.tendsto
    exact h1'.comp hseq_tend
  have hf_tend : Filter.Tendsto (fun k => (stdVertLineArc.1 (φ (seq k))).1) Filter.atTop (nhds (fExt 0)) := by
    have heq : (fun k => (stdVertLineArc.1 (φ (seq k))).1) = fun k => fExt (((stdRayArc 3 (by decide)).1 (seq k)).1) := by
      funext k; rw [← hact (seq k), hfExt]
    rw [heq]; exact fExt.continuous.continuousAt.tendsto.comp hray_tend
  have hbdd : ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, ‖(stdVertLineArc.1 (φ (seq k))).1‖ ≤ M := by
    rcases (Metric.isBounded_range_of_tendsto _ hf_tend).subset_closedBall 0 with ⟨M, hM⟩
    refine ⟨max M 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun k => ?_⟩
    have hk : (stdVertLineArc.1 (φ (seq k))).1 ∈ Metric.closedBall (0 : ℂ) M := hM ⟨k, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right] at hk
    exact hk.trans (le_max_left _ _)
  rcases hbdd with ⟨M, hMpos, hM⟩
  let δ : ℝ := 1 / (2 * M + 4)
  have hδpos : 0 < δ := by positivity
  have hδlt : δ < 1 / 4 := one_div_lt_one_div_of_lt (by norm_num) (by linarith)
  have hcomp_range : ∀ k : ℕ, (φ (seq k)).1 ∈ Set.Icc δ (1 - δ) := by
    intro k
    set t := (φ (seq k)).1
    have ht0 : 0 < t := (φ (seq k)).2.1
    have ht1 : 0 < 1 - t := sub_pos.mpr (φ (seq k)).2.2
    have him : |(2 * t - 1) / (t * (1 - t))| ≤ M := by
      have := Complex.abs_im_le_norm (stdVertLine (1 / 2) (φ (seq k)))
      rw [stdVertLine_im] at this
      exact this.trans (hM k)
    constructor
    · by_contra hlt; push Not at hlt
      have h12 : 1 / 2 < 1 - 2 * t := by linarith
      have hmt : M * (t * (1 - t)) < 1 / 2 := by
        have h1 : t * (1 - t) < t := by nlinarith
        have h2 : M * t < M * δ := mul_lt_mul_of_pos_left hlt hMpos
        have h3 : M * δ < 1 / 2 := by
          dsimp [δ]; rw [mul_one_div, div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
        nlinarith
      have hbig : M < (1 - 2 * t) / (t * (1 - t)) := by
        rw [lt_div_iff₀ (mul_pos ht0 ht1)]; linarith
      have habs : (1 - 2 * t) / (t * (1 - t)) ≤ |(2 * t - 1) / (t * (1 - t))| := by
        calc (1 - 2 * t) / (t * (1 - t)) = -((2 * t - 1) / (t * (1 - t))) := by ring
          _ ≤ |(2 * t - 1) / (t * (1 - t))| := neg_le_abs _
      linarith
    · by_contra hlt; push Not at hlt
      have h1t : 1 - t < δ := by linarith
      have h12 : 1 / 2 < 2 * t - 1 := by linarith
      have hmt : M * (t * (1 - t)) < 1 / 2 := by
        have h1 : t * (1 - t) < 1 - t := by nlinarith
        have h2 : M * (1 - t) < M * δ := mul_lt_mul_of_pos_left h1t hMpos
        have h3 : M * δ < 1 / 2 := by
          dsimp [δ]; rw [mul_one_div, div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
        nlinarith
      have hbig : M < (2 * t - 1) / (t * (1 - t)) := by
        rw [lt_div_iff₀ (mul_pos ht0 ht1)]; linarith
      linarith [le_abs_self ((2 * t - 1) / (t * (1 - t)))]
  rcases isCompact_Icc.tendsto_subseq hcomp_range with ⟨tStar, htStar, ψ, hψ_mono, hψ_tend⟩
  have htStar_mem : tStar ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [htStar.1], by linarith [htStar.2]⟩
  have hφ_tend : Filter.Tendsto (fun k => φ (seq (ψ k))) Filter.atTop (nhds ⟨tStar, htStar_mem⟩) :=
    tendsto_subtype_rng.mpr hψ_tend
  have hsymm_tend : Filter.Tendsto (fun k => seq (ψ k)) Filter.atTop (nhds (φ.symm ⟨tStar, htStar_mem⟩)) := by
    have := φ.symm.continuous.continuousAt.tendsto.comp hφ_tend
    simpa [Function.comp_def] using this
  have hval_tend1 : Filter.Tendsto (fun k => (seq (ψ k)).1) Filter.atTop (nhds (φ.symm ⟨tStar, htStar_mem⟩).1) :=
    continuous_subtype_val.continuousAt.tendsto.comp hsymm_tend
  have hval_tend2 : Filter.Tendsto (fun k => (seq (ψ k)).1) Filter.atTop (nhds 1) :=
    hseq_tend.comp hψ_mono.tendsto_atTop
  have heq1 : (φ.symm ⟨tStar, htStar_mem⟩).1 = 1 := tendsto_nhds_unique hval_tend1 hval_tend2
  exact (φ.symm ⟨tStar, htStar_mem⟩).2.2.ne heq1

private lemma arcIsotopic_equiv (n : ℕ) : Equivalence (ArcIsotopic (n := n)) := by
  refine ⟨fun α => ⟨Homeomorph.refl _, Homeomorph.refl _,
      (isotopicFixInf_equiv n).refl ⟨_, isOrientPresFixInf_refl_n n⟩, fun _ => rfl⟩,
    fun {α₁ α₂} ⟨f, φ, hiso, hact⟩ => ?_,
    fun {α₁ α₂ α₃} ⟨f₁, φ₁, hiso₁, hact₁⟩ ⟨f₂, φ₂, hiso₂, hact₂⟩ => ?_⟩
  · rcases hiso with ⟨H, h1, h2, hOP, h0, h1'⟩
    refine ⟨f.symm, φ.symm, ⟨fun t => (H t).symm, h2, h1, fun t => isOrientPresFixInf_symm (hOP t),
      by simp [h0], by simp [h1']⟩, fun t => ?_⟩
    have := hact (φ.symm t); rw [Homeomorph.apply_symm_apply] at this
    exact f.symm_apply_eq.mpr this.symm
  · rcases hiso₁ with ⟨H₁, h11, h12, hOP1, h10, h11'⟩
    rcases hiso₂ with ⟨H₂, h21, h22, hOP2, h20, h21'⟩
    refine ⟨f₁.trans f₂, φ₁.trans φ₂, ⟨fun t => (H₁ t).trans (H₂ t),
      h21.comp (continuous_fst.prodMk h11), h12.comp (continuous_fst.prodMk h22),
      fun t => isOrientPresFixInf_trans (hOP1 t) (hOP2 t),
      by ext t; simp [h10, h20], by ext t; simp [h11', h21']⟩, fun t => by dsimp; rw [hact₁, hact₂]⟩

private noncomputable def stdCircle12 : {γ : Circle → PuncturedSphere 3 // IsEssentialCurve γ} := by
  have hne : ∀ (z : Circle) (j : Fin 3), (3 / 2 : ℂ) + (3 / 4 : ℂ) * z.1 ≠ (j.val : ℂ) := by
    intro z j heq
    have hnorm : ‖((3 / 2 : ℂ) + (3 / 4 : ℂ) * z.1) - (3 / 2 : ℂ)‖ = 3 / 4 := by
      rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one]
      have : (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
    rw [heq] at hnorm
    fin_cases j <;> simp at hnorm
    · have : ‖(-(3 / 2 : ℂ))‖ = 3 / 2 := by
        rw [norm_neg]; have : (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
      linarith
    · have : ‖(1 : ℂ) - 3 / 2‖ = 1 / 2 := by
        have : (1 : ℂ) - 3 / 2 = ((-1 / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
      linarith
    · have : ‖(2 : ℂ) - 3 / 2‖ = 1 / 2 := by
        have : (2 : ℂ) - 3 / 2 = ((1 / 2 : ℝ) : ℂ) := by push_cast; ring
        rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
      linarith
  let γfun : Circle → PuncturedSphere 3 := fun z => ⟨(3 / 2 : ℂ) + (3 / 4 : ℂ) * z.1, hne z⟩
  have hemb : Topology.IsEmbedding γfun := by
    have hf : Continuous γfun := (continuous_const.add (continuous_const.mul continuous_subtype_val)).subtype_mk _
    let g : PuncturedSphere 3 → ℂ := fun w => (4 / 3 : ℂ) * (w.1 - 3 / 2)
    have hg : Continuous g := continuous_const.mul (continuous_subtype_val.sub continuous_const)
    have hcomp : g ∘ γfun = Subtype.val := by funext z; dsimp [g, γfun]; ring
    exact Topology.IsEmbedding.of_comp hf hg (hcomp ▸ Topology.IsEmbedding.subtypeVal)
  have henc_12 : ∀ j : Fin 3, (j = 1 ∨ j = 2) → curveEncloses γfun j := by
    intro j hjmem hj R
    let W : ℝ := max R 3 + 1
    have hWpos : 0 < W := by dsimp [W]; linarith [le_max_right R 3]
    have hRW : R < W := by dsimp [W]; linarith [le_max_left R 3]
    refine ⟨(W : ℂ), by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hWpos], fun hw ⟨p, _⟩ => ?_⟩
    have hstart : ‖(p 0).1 - (3 / 2 : ℂ)‖ = 1 / 2 := by
      rw [p.source]
      rcases hjmem with rfl | rfl
      · have : ((1 : Fin 3).val : ℂ) - 3 / 2 = ((-1 / 2 : ℝ) : ℂ) := by push_cast; norm_num
        rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
      · have : ((2 : Fin 3).val : ℂ) - 3 / 2 = ((1 / 2 : ℝ) : ℂ) := by push_cast; norm_num
        rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
    have hend : 3 / 4 < ‖(p 1).1 - (3 / 2 : ℂ)‖ := by
      rw [p.target]
      have : (W : ℂ) - (3 / 2 : ℂ) = ((W - 3 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by dsimp [W]; linarith [le_max_right R 3])]
      dsimp [W]; linarith [le_max_right R 3]
    have hcont : Continuous (fun s : ℝ => ‖(p (Set.projIcc 0 1 zero_le_one s)).1 - (3 / 2 : ℂ)‖) :=
      ((continuous_subtype_val.comp (p.continuous.comp continuous_projIcc)).sub continuous_const).norm
    have hmem_icc : (3 / 4 : ℝ) ∈ Set.Icc (‖(p (Set.projIcc 0 1 zero_le_one 0)).1 - (3 / 2 : ℂ)‖)
        (‖(p (Set.projIcc 0 1 zero_le_one 1)).1 - (3 / 2 : ℂ)‖) := by
      have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := Subtype.ext (by simp)
      have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := Subtype.ext (by simp)
      rw [h0, h1, hstart]; exact ⟨by norm_num, hend.le⟩
    rcases intermediate_value_Icc zero_le_one hcont.continuousOn hmem_icc with ⟨s, _, hs⟩
    let pt := p (Set.projIcc 0 1 zero_le_one s)
    let z0 : ℂ := (4 / 3 : ℂ) * (pt.1 - 3 / 2)
    have hz0 : z0 ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      dsimp only [z0, pt]
      dsimp only at hs
      rw [norm_mul, hs]
      have : (4 / 3 : ℂ) = ((4 / 3 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
    apply pt.2
    refine ⟨⟨z0, hz0⟩, ?_⟩
    dsimp [γfun, z0]; ring
  have hnot_enc0 : ¬ curveEncloses γfun 0 := by
    intro h0
    have h0mem : ((0 : Fin 3).val : ℂ) ∉ Set.range (fun t => (γfun t).1) := by
      rintro ⟨z, hz⟩; exact hne z 0 hz
    rcases h0 h0mem 3 with ⟨w, hw3, hno⟩
    have hrad : 3 / 2 < ‖w - (3 / 2 : ℂ)‖ := by
      have htri : ‖w‖ ≤ ‖w - (3 / 2 : ℂ)‖ + ‖(3 / 2 : ℂ)‖ := by
        simpa using norm_add_le (w - 3 / 2) (3 / 2 : ℂ)
      have h32 : ‖(3 / 2 : ℂ)‖ = 3 / 2 := by
        have : (3 / 2 : ℂ) = ((3 / 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
      linarith
    have hout : ∀ u : ℂ, 3 / 4 < ‖u - (3 / 2 : ℂ)‖ → u ∉ Set.range (fun t => (γfun t).1) := by
      rintro u hu ⟨z, hz⟩
      dsimp only at hz
      have : ‖(γfun z).1 - (3 / 2 : ℂ)‖ = 3 / 4 := by
        dsimp [γfun]; rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one]
        have : (3 / 4 : ℂ) = ((3 / 4 : ℝ) : ℂ) := by push_cast; rfl
        rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
      rw [hz] at this; linarith
    let r : ℝ := ‖w - (3 / 2 : ℂ)‖
    have hrpos : 0 < r := by linarith
    -- Path 1: straight line from `0` to `3/2 - r` along the nonpositive real axis
    let seg : unitInterval → ℂ := fun t => (((3 / 2 - r) * t.1 : ℝ) : ℂ)
    have hseg_out : ∀ t : unitInterval, 3 / 4 < ‖seg t - (3 / 2 : ℂ)‖ := by
      intro t
      have : seg t - (3 / 2 : ℂ) = ((((3 / 2 - r) * t.1 - 3 / 2 : ℝ)) : ℂ) := by dsimp [seg]; push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs]
      have hle : (3 / 2 - r) * t.1 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) t.2.1
      rw [abs_of_neg (by linarith)]; linarith
    -- Path 2: circular arc from `3/2 - r = 3/2 + r * exp(I * π)` to `w = 3/2 + r * exp(I * arg(w - 3/2))`
    let θ : ℝ := Complex.arg (w - (3 / 2 : ℂ))
    let arc : unitInterval → ℂ := fun t => (3 / 2 : ℂ) + (r : ℂ) * Complex.exp (((Real.pi + t.1 * (θ - Real.pi)) : ℝ) * Complex.I)
    have harc_out : ∀ t : unitInterval, 3 / 4 < ‖arc t - (3 / 2 : ℂ)‖ := by
      intro t
      dsimp [arc]
      rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hrpos,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      linarith
    let U := {z : ℂ // z ∉ Set.range (fun t => (γfun t).1)}
    let p1 : Path (⟨((0 : Fin 3).val : ℂ), h0mem⟩ : U) ⟨((3 / 2 - r : ℝ) : ℂ), hout _ (by
        have := hseg_out 1; simpa [seg] using this)⟩ :=
      { toFun := fun t => ⟨seg t, hout _ (hseg_out t)⟩
        continuous_toFun := (Complex.continuous_ofReal.comp (continuous_const.mul continuous_subtype_val)).subtype_mk _
        source' := Subtype.ext (by simp [seg])
        target' := Subtype.ext (by simp [seg]) }
    let p2 : Path (⟨((3 / 2 - r : ℝ) : ℂ), hout _ (by have := hseg_out 1; simpa [seg] using this)⟩ : U)
        ⟨w, hout w (by linarith)⟩ :=
      { toFun := fun t => ⟨arc t, hout _ (harc_out t)⟩
        continuous_toFun := by
          apply Continuous.subtype_mk
          exact continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_const.add (continuous_subtype_val.mul continuous_const))).mul continuous_const)))
        source' := Subtype.ext (by
          dsimp [arc]; simp only [zero_mul, add_zero, Complex.exp_pi_mul_I]
          push_cast; ring)
        target' := Subtype.ext (by
          dsimp [arc]
          have h1 : Real.pi + (1 : ℝ) * (θ - Real.pi) = θ := by ring
          simp only [h1]
          have harg := Complex.norm_mul_exp_arg_mul_I (w - (3 / 2 : ℂ))
          dsimp only [r, θ]
          rw [harg]; ring) }
    exact hno (hout w (by linarith)) ⟨p1.trans p2, fun _ => trivial⟩
  exact ⟨γfun, hemb, ⟨1, 2, by decide, henc_12 1 (Or.inl rfl), henc_12 2 (Or.inr rfl)⟩, ⟨0, hnot_enc0⟩⟩

private lemma stdCircle12_val (z : Circle) :
    (stdCircle12.1 z).1 = (3 / 2 : ℂ) + (3 / 4 : ℂ) * z.1 := rfl

private lemma stdCircle12_encloses_iff (j : Fin 3) :
    curveEncloses stdCircle12.1 j ↔ j ≠ 0 := by
  have h12 : ∀ k : Fin 3, (k = 1 ∨ k = 2) → curveEncloses stdCircle12.1 k := by
    intro k hkmem hk R
    let W : ℝ := max R 3 + 1
    have hWpos : 0 < W := by dsimp [W]; linarith [le_max_right R 3]
    have hRW : R < W := by dsimp [W]; linarith [le_max_left R 3]
    refine ⟨(W : ℂ), by rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hWpos], fun hw ⟨p, _⟩ => ?_⟩
    have hstart : ‖(p 0).1 - (3 / 2 : ℂ)‖ = 1 / 2 := by
      rw [p.source]
      rcases hkmem with rfl | rfl
      · have : ((1 : Fin 3).val : ℂ) - 3 / 2 = ((-1 / 2 : ℝ) : ℂ) := by push_cast; norm_num
        rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
      · have : ((2 : Fin 3).val : ℂ) - 3 / 2 = ((1 / 2 : ℝ) : ℂ) := by push_cast; norm_num
        rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
    have hend : 3 / 4 < ‖(p 1).1 - (3 / 2 : ℂ)‖ := by
      rw [p.target]
      have : (W : ℂ) - (3 / 2 : ℂ) = ((W - 3 / 2 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by dsimp [W]; linarith [le_max_right R 3])]
      dsimp [W]; linarith [le_max_right R 3]
    have hcont : Continuous (fun s : ℝ => ‖(p (Set.projIcc 0 1 zero_le_one s)).1 - (3 / 2 : ℂ)‖) :=
      ((continuous_subtype_val.comp (p.continuous.comp continuous_projIcc)).sub continuous_const).norm
    have hmem_icc : (3 / 4 : ℝ) ∈ Set.Icc (‖(p (Set.projIcc 0 1 zero_le_one 0)).1 - (3 / 2 : ℂ)‖)
        (‖(p (Set.projIcc 0 1 zero_le_one 1)).1 - (3 / 2 : ℂ)‖) := by
      have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := Subtype.ext (by simp)
      have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := Subtype.ext (by simp)
      rw [h0, h1, hstart]; exact ⟨by norm_num, hend.le⟩
    rcases intermediate_value_Icc zero_le_one hcont.continuousOn hmem_icc with ⟨s, _, hs⟩
    let pt := p (Set.projIcc 0 1 zero_le_one s)
    let z0 : ℂ := (4 / 3 : ℂ) * (pt.1 - 3 / 2)
    have hz0 : z0 ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]; dsimp only [z0, pt]; dsimp only at hs; rw [norm_mul, hs]
      have : (4 / 3 : ℂ) = ((4 / 3 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.norm_real, Real.norm_eq_abs]; norm_num
    apply pt.2
    let zc : Circle := ⟨z0, hz0⟩
    refine ⟨zc, ?_⟩
    change (stdCircle12.1 zc).1 = pt.1; rw [stdCircle12_val]; dsimp [zc, z0]; ring
  have h0not : ¬ curveEncloses stdCircle12.1 0 := by
    rcases stdCircle12.2.2.2 with ⟨k, hk⟩
    fin_cases k
    · exact hk
    · exact False.elim (hk (h12 1 (Or.inl rfl)))
    · exact False.elim (hk (h12 2 (Or.inr rfl)))
  constructor
  · intro h h0; subst h0; exact h0not h
  · intro h; fin_cases j
    · exact False.elim (h rfl)
    · exact h12 1 (Or.inl rfl)
    · exact h12 2 (Or.inr rfl)

private lemma stdCircle12_mem_arcBoundaryCurves :
    Quot.mk _ stdCircle12 ∈ arcBoundaryCurves (Quot.mk _ (stdRayArc 3 (by decide))) := by
  refine ⟨stdRayArc 3 (by decide), stdCircle12, rfl, rfl, ?_, Or.inl ⟨0, ?_, stdCircle12_encloses_iff⟩⟩
  · rw [Set.disjoint_iff]
    rintro z ⟨⟨t, ht⟩, ⟨w, hw⟩⟩
    have hre := congrArg (fun p : PuncturedSphere 3 => p.1.re) (ht.trans hw.symm)
    rw [stdCircle12_val] at hre
    have hray_neg : ((stdRayArc 3 (by decide)).1 t).1.re < 0 := by
      simp only [stdRayArc, stdRay, Complex.neg_re, Complex.ofReal_re]
      linarith [div_pos (sub_pos.mpr t.2.2) t.2.1]
    have hcirc_pos : 0 < ((3 / 2 : ℂ) + (3 / 4 : ℂ) * w.1).re := by
      have habs : |w.1.re| ≤ 1 := by
        calc |w.1.re| ≤ ‖w.1‖ := Complex.abs_re_le_norm w.1
          _ = 1 := Circle.norm_coe w
      have hre_ge : -1 ≤ w.1.re := (abs_le.mp habs).1
      have hcalc : ((3 / 2 : ℂ) + (3 / 4 : ℂ) * w.1).re = 3 / 2 + (3 / 4) * w.1.re := by
        simp [Complex.add_re, Complex.mul_re]
      linarith
    linarith
  · have hcont : ContinuousAt (fun x : ℝ => -(((1 - x) / x : ℝ) : ℂ)) 1 :=
      ((Complex.continuous_ofReal.continuousAt.comp
        ((continuousAt_const.sub continuousAt_id).div continuousAt_id one_ne_zero))).neg
    have hval : -(((1 - (1 : ℝ)) / (1 : ℝ) : ℝ) : ℂ) = ((0 : Fin 3).val : ℂ) := by norm_num
    rw [← hval]
    exact (hcont.tendsto.mono_left nhdsWithin_le_nhds).comp Filter.tendsto_comap

theorem arcBoundaryCurves_mem_test :
    ∃ (v : Arc 3) (c : Curve 3), c ∈ arcBoundaryCurves v :=
  ⟨Quot.mk _ (stdRayArc 3 (by decide)), Quot.mk _ stdCircle12, stdCircle12_mem_arcBoundaryCurves⟩

/-- The curves in one set `arcBoundaryCurves v` are at distance at most `2`, so it contains no orbit of a
pseudo-Anosov class. -/
private lemma arcBoundaryCurves_not_orbit (hSlopes : FourPuncturedSphereSlopes) (hPSL2 : FourPuncturedSpherePSL2)
    (hMM : MasurMinskyHyperbolic) {g : ModGroup 3} (hg : IsPseudoAnosov g) (v : Arc 3) (c : Curve 3)
    (h : ∀ k : ℕ, (modActCurve g)^[k] c ∈ arcBoundaryCurves v) : False := by
  have hpos := lemma_2_0_pos_trans_n3 hSlopes hPSL2 hMM g hg c
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / stableTransLen (CurveGraph 3) (modActCurve g) c)
  have hk0 : (0 : ℝ) < k := lt_trans (by positivity) hk
  have h1 : stableTransLen (CurveGraph 3) (modActCurve g) c ≤
      ((CurveGraph 3).dist c ((modActCurve g)^[k] c) : ℝ) / k :=
    csInf_le ⟨0, by rintro r ⟨k, _, rfl⟩; positivity⟩ ⟨k, by exact_mod_cast hk0, rfl⟩
  have h2 : ((CurveGraph 3).dist c ((modActCurve g)^[k] c) : ℝ) ≤ 2 := by
    exact_mod_cast (arcBoundaryCurves_nonempty_and_diam le_rfl v).2 c (h 0) _ (h k)
  rw [div_lt_iff₀ hpos] at hk
  rw [le_div_iff₀ hk0] at h1
  linarith

theorem not_forall_mem_arcBoundaryCurves (hPA : ThurstonPennerPseudoAnosov) (hSlopes : FourPuncturedSphereSlopes)
    (hPSL2 : FourPuncturedSpherePSL2) (hMM : MasurMinskyHyperbolic) :
    ¬ ∀ (v : Arc 3) (c : Curve 3), c ∈ arcBoundaryCurves v := by
  intro hall
  obtain ⟨g, hg⟩ := hPA 3 le_rfl
  exact arcBoundaryCurves_not_orbit hSlopes hPSL2 hMM hg (Quot.mk _ (stdRayArc 3 (by decide)))
    (Quot.mk _ stdCircle12) fun _ => hall _ _

theorem not_forall_modActArc_eq (hPA : ThurstonPennerPseudoAnosov) (hSlopes : FourPuncturedSphereSlopes)
    (hPSL2 : FourPuncturedSpherePSL2) (hMM : MasurMinskyHyperbolic) :
    ¬ ∀ (g : ModGroup 3) (v : Arc 3), modActArc g v = v := by
  intro hall
  obtain ⟨g, hg⟩ := hPA 3 le_rfl
  refine arcBoundaryCurves_not_orbit hSlopes hPSL2 hMM hg (Quot.mk _ (stdRayArc 3 (by decide)))
    (Quot.mk _ stdCircle12) fun k => ?_
  induction k with
  | zero => exact stdCircle12_mem_arcBoundaryCurves
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have h := arcBoundaryCurves_modActArc g _ _ ih
    rwa [hall] at h

theorem isEssentialArc_test :
    ∃ α : Set.Ioo (0 : ℝ) 1 → PuncturedSphere 3, IsEssentialArc α :=
  ⟨(stdRayArc 3 (by decide)).1, (stdRayArc 3 (by decide)).2⟩

theorem not_isEssentialArc_const :
    ¬ IsEssentialArc (fun _ : Set.Ioo (0 : ℝ) 1 =>
      (⟨Complex.I, fun j : Fin 3 => by intro h; have := congrArg Complex.im h; simp at this⟩ :
        PuncturedSphere 3)) := by
  rintro ⟨hemb, _⟩
  have hinj := hemb.injective (a₁ := ⟨1 / 4, by norm_num, by norm_num⟩)
    (a₂ := ⟨1 / 2, by norm_num, by norm_num⟩) rfl
  norm_num at hinj

theorem arcIsotopic_refl :
    ∃ α : {α : Set.Ioo (0 : ℝ) 1 → PuncturedSphere 3 // IsEssentialArc α}, ArcIsotopic α α :=
  ⟨stdRayArc 3 (by decide), Homeomorph.refl _, Homeomorph.refl _, isotopicFixInf_refl, fun _ => rfl⟩

theorem not_forall_arcIsotopic :
    ¬ ∀ α₁ α₂ : {α : Set.Ioo (0 : ℝ) 1 → PuncturedSphere 3 // IsEssentialArc α}, ArcIsotopic α₁ α₂ := by
  intro hall
  exact stdRay_not_arcIsotopic_stdVertLine (hall (stdRayArc 3 (by decide)) stdVertLineArc)

theorem modActArc_one :
    ∃ v : Arc 3, modActArc (modOne 3) v = v := by
  let α := stdRayArc 3 (by decide)
  have hex : ∃ (v' : Arc 3), ∃ (f : {f : PuncturedSphere 3 ≃ₜ PuncturedSphere 3 // IsOrientPresFixInf f})
      (α₁ α₂ : {α : Set.Ioo (0 : ℝ) 1 → PuncturedSphere 3 // IsEssentialArc α}),
      Quot.mk _ f = modOne 3 ∧ Quot.mk ArcIsotopic α₁ = Quot.mk ArcIsotopic α ∧
      Quot.mk ArcIsotopic α₂ = v' ∧ ∀ t, f.1 (α₁.1 t) = α₂.1 t :=
    ⟨Quot.mk ArcIsotopic α, ⟨Homeomorph.refl _, isOrientPresFixInf_refl⟩, α, α, rfl, rfl, rfl, fun _ => rfl⟩
  refine ⟨Quot.mk ArcIsotopic α, ?_⟩
  simp only [modActArc, hex, ↓reduceDIte]
  rcases Classical.choose_spec hex with ⟨f, α₁, α₂, hf, hα₁, hα₂, hact⟩
  rw [← hα₂, ← hα₁]
  have hiso : IsotopicFixInf (Homeomorph.refl _) f.1 :=
    (isotopicFixInf_equiv 3).symm (Quotient.exact (s := ⟨_, isotopicFixInf_equiv 3⟩) hf)
  exact (Quot.sound ⟨f.1, Homeomorph.refl _, hiso, hact⟩).symm

theorem arcGraph_adj_test :
    ∃ u v : Arc 3, (ArcGraph 3).Adj u v := by
  refine ⟨Quot.mk _ (stdRayArc 3 (by decide)), Quot.mk _ stdVertLineArc, ?_,
    stdRayArc 3 (by decide), stdVertLineArc, rfl, rfl, ?_⟩
  · intro heq
    exact stdRay_not_arcIsotopic_stdVertLine (Quotient.exact (s := ⟨_, arcIsotopic_equiv 3⟩) heq)
  · rw [Set.disjoint_iff]
    rintro z ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
    have hre := congrArg (fun p : PuncturedSphere 3 => p.1.re) (ht₁.trans ht₂.symm)
    simp only [stdRayArc, stdVertLineArc, stdRay, stdVertLine, Complex.neg_re, Complex.add_re,
      Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      zero_mul, mul_zero, sub_zero, add_zero] at hre
    have : 0 < (1 - t₁.1) / t₁.1 := div_pos (sub_pos.mpr t₁.2.2) t₁.2.1
    linarith

theorem arcGraph_not_adj_self (v : Arc 3) : ¬ (ArcGraph 3).Adj v v := (ArcGraph 3).loopless.irrefl v

theorem stableTransLen_id (hMM : MasurMinskyHyperbolic) :
    ∃ x : Curve 3, stableTransLen (CurveGraph 3) id x = 0 := by
  rcases (hMM 3 le_rfl).1 with ⟨x⟩
  refine ⟨x, le_antisymm ?_ ?_⟩
  · apply csInf_le ⟨0, by rintro r ⟨k, _, rfl⟩; positivity⟩
    exact ⟨1, le_rfl, by simp⟩
  · apply le_csInf ⟨0, show 0 ∈ {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ r = ((CurveGraph 3).dist x (id^[k] x) : ℝ) / k} from
      ⟨1, le_rfl, by simp⟩⟩
    rintro r ⟨k, _, rfl⟩; positivity

theorem not_forall_stableTransLen_zero (hMM : MasurMinskyHyperbolic)
    (hMM2 : MasurMinskyPositiveTranslation) (hPA : ThurstonPennerPseudoAnosov) :
    ¬ ∀ (f : ModGroup 4) (x : Curve 4), stableTransLen (CurveGraph 4) (modActCurve f) x = 0 := by
  intro hall
  rcases hPA 4 (by decide) with ⟨f, hf⟩
  rcases (hMM 4 (by decide)).1 with ⟨x⟩
  exact (hMM2 4 le_rfl f x hf).ne' (hall f x)

theorem gromovProd_self (x : Curve 3) : gromovProd (CurveGraph 3) x x x = 0 := by
  simp [gromovProd]

theorem not_forall_gromovProd_zero (hSlopes : FourPuncturedSphereSlopes) :
    ¬ ∀ x y : Curve 3, gromovProd (CurveGraph 3) x y y = 0 := by
  intro hall
  rcases curveGraph_adj_test hSlopes with ⟨x, y, hadj⟩
  have hd : (CurveGraph 3).dist x y = 1 := SimpleGraph.dist_eq_one_iff_adj.mpr hadj
  have h0 := hall x y
  simp [gromovProd, hd] at h0

theorem fareySlopeRel_refl :
    FareySlopeRel ⟨(1, 0), by decide⟩ ⟨(1, 0), by decide⟩ := Or.inl rfl

theorem not_fareySlopeRel_distinct :
    ¬ FareySlopeRel ⟨(1, 0), by decide⟩ ⟨(0, 1), by decide⟩ := by
  rintro (h | h) <;> simp at h

theorem fareyDet_test :
    fareyDet (Quot.mk _ ⟨(1, 0), by decide⟩) (Quot.mk _ ⟨(1, 0), by decide⟩) = 0 :=
  Nat.eq_zero_of_le_zero (Nat.sInf_le ⟨⟨(1, 0), by decide⟩, ⟨(1, 0), by decide⟩, rfl, rfl, by decide⟩)

theorem fareyDet_ne_zero :
    fareyDet (Quot.mk _ ⟨(1, 0), by decide⟩) (Quot.mk _ ⟨(0, 1), by decide⟩) ≠ 0 := by
  intro h
  have hmem : 0 ∈ {k : ℕ | ∃ u v, Quot.mk FareySlopeRel u = Quot.mk _ ⟨(1, 0), by decide⟩ ∧
      Quot.mk FareySlopeRel v = Quot.mk _ ⟨(0, 1), by decide⟩ ∧ (u.1.1 * v.1.2 - u.1.2 * v.1.1).natAbs = k} := by
    rw [← h]
    exact Nat.sInf_mem ⟨1, ⟨(1, 0), by decide⟩, ⟨(0, 1), by decide⟩, rfl, rfl, by decide⟩
  rcases hmem with ⟨u, v, hu, hv, hk⟩
  have heqv : Equivalence FareySlopeRel :=
    ⟨fun _ => Or.inl rfl,
     fun h => Or.elim h (fun e => Or.inl e.symm) (fun e => Or.inr (by ext <;> simp [e])),
     fun h1 h2 => by
       rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2
       · exact Or.inl (e1.trans e2)
       · exact Or.inr (e1.trans e2)
       · exact Or.inr (by ext <;> simp [e1, e2])
       · exact Or.inl (by ext <;> simp [e1, e2])⟩
  have hu' : FareySlopeRel u ⟨(1, 0), by decide⟩ := Quotient.exact (s := ⟨FareySlopeRel, heqv⟩) hu
  have hv' : FareySlopeRel v ⟨(0, 1), by decide⟩ := Quotient.exact (s := ⟨FareySlopeRel, heqv⟩) hv
  rcases hu' with hu1 | hu1 <;> rcases hv' with hv1 | hv1 <;> simp [hu1, hv1] at hk

theorem sl2ActFarey_one :
    sl2ActFarey 1 (Quot.mk _ ⟨(1, 0), by decide⟩) = Quot.mk _ ⟨(1, 0), by decide⟩ := by
  have hex : ∃ q, ∃ u v, Quot.mk FareySlopeRel u = Quot.mk _ ⟨(1, 0), by decide⟩ ∧
      Quot.mk FareySlopeRel v = q ∧ v.1.1 = (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * u.1.1 +
        (1 : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * u.1.2 ∧
      v.1.2 = (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * u.1.1 +
        (1 : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * u.1.2 :=
    ⟨Quot.mk _ ⟨(1, 0), by decide⟩, ⟨(1, 0), by decide⟩, ⟨(1, 0), by decide⟩, rfl, rfl, by decide, by decide⟩
  simp only [sl2ActFarey, hex, ↓reduceDIte]
  rcases Classical.choose_spec hex with ⟨u, v, hu, hv, hv1, hv2⟩
  have heqv : Equivalence FareySlopeRel :=
    ⟨fun _ => Or.inl rfl,
     fun h => Or.elim h (fun e => Or.inl e.symm) (fun e => Or.inr (by ext <;> simp [e])),
     fun h1 h2 => by
       rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2
       · exact Or.inl (e1.trans e2)
       · exact Or.inr (e1.trans e2)
       · exact Or.inr (by ext <;> simp [e1, e2])
       · exact Or.inl (by ext <;> simp [e1, e2])⟩
  have hu' : FareySlopeRel u ⟨(1, 0), by decide⟩ := Quotient.exact (s := ⟨FareySlopeRel, heqv⟩) hu
  rw [← hv]
  apply Quot.sound
  rcases hu' with hu1 | hu1
  · left; ext <;> simp [hv1, hv2, hu1]
  · right; ext <;> simp [hv1, hv2, hu1]

theorem sl2ActFarey_rot_ne :
    sl2ActFarey !![0, -1; 1, 0] (Quot.mk _ ⟨(1, 0), by decide⟩) ≠
      Quot.mk _ ⟨(1, 0), by decide⟩ := by
  have hex : ∃ q, ∃ u v, Quot.mk FareySlopeRel u = Quot.mk _ ⟨(1, 0), by decide⟩ ∧
      Quot.mk FareySlopeRel v = q ∧ v.1.1 = (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * u.1.1 +
        (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * u.1.2 ∧
      v.1.2 = (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * u.1.1 +
        (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * u.1.2 :=
    ⟨Quot.mk _ ⟨(0, 1), by decide⟩, ⟨(1, 0), by decide⟩, ⟨(0, 1), by decide⟩, rfl, rfl, by decide, by decide⟩
  simp only [sl2ActFarey, hex, ↓reduceDIte]
  rcases Classical.choose_spec hex with ⟨u, v, hu, hv, hv1, hv2⟩
  intro heq
  rw [heq] at hv
  have heqv : Equivalence FareySlopeRel :=
    ⟨fun _ => Or.inl rfl,
     fun h => Or.elim h (fun e => Or.inl e.symm) (fun e => Or.inr (by ext <;> simp [e])),
     fun h1 h2 => by
       rcases h1 with e1 | e1 <;> rcases h2 with e2 | e2
       · exact Or.inl (e1.trans e2)
       · exact Or.inr (e1.trans e2)
       · exact Or.inr (by ext <;> simp [e1, e2])
       · exact Or.inl (by ext <;> simp [e1, e2])⟩
  have hu' : FareySlopeRel u ⟨(1, 0), by decide⟩ := Quotient.exact (s := ⟨FareySlopeRel, heqv⟩) hu
  have hv' : FareySlopeRel v ⟨(1, 0), by decide⟩ := Quotient.exact (s := ⟨FareySlopeRel, heqv⟩) hv
  rcases hu' with hu1 | hu1 <;> rcases hv' with hv1' | hv1' <;> simp [hu1, hv1'] at hv1 hv2

theorem torusToSphere4_zero : torusToSphere4 1 (-1) = 0 := by
  simp only [torusToSphere4, Complex.one_re, Complex.one_im, Complex.neg_re, Complex.neg_im, zero_mul]
  norm_num

theorem torusToSphere4_ne_one : torusToSphere4 1 (-1) ≠ 1 := by
  rw [torusToSphere4_zero]; exact zero_ne_one

theorem fareyCurveMap_I :
    fareyCurveMap (1, 0) ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩ = 1 + Complex.I := by
  simp only [fareyCurveMap, Int.zero_emod, ↓reduceIte, zpow_one, zpow_zero, one_mul, mul_one,
    torusToSphere4, Complex.I_re, Complex.I_im]
  norm_num

theorem fareyCurveMap_ne :
    fareyCurveMap (1, 0) ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩ ≠ 0 := by
  rw [fareyCurveMap_I]
  intro h
  have := congrArg Complex.re h
  simp at this

theorem isFareyCurve_witness (hSlopes : FourPuncturedSphereSlopes) :
    ∃ c : Curve 3, IsFareyCurve (Quot.mk _ ⟨(1, 0), by decide⟩) c :=
  (hSlopes.1 _).exists

theorem not_forall_isFareyCurve (hSlopes : FourPuncturedSphereSlopes) :
    ¬ ∀ p c, IsFareyCurve p c := by
  intro hall
  let s1 : FareySlope := Quot.mk _ ⟨(1, 0), by decide⟩
  let s2 : FareySlope := Quot.mk _ ⟨(0, 1), by decide⟩
  rcases (hSlopes.1 s1).exists with ⟨c, _⟩
  have hs : s1 = s2 := (hSlopes.2.1 c).unique (hall s1 c) (hall s2 c)
  let hf : FareySlope → Bool := Quot.lift (fun u => decide (u.1.1 = 0)) (by
    rintro u v (heq | hneg)
    · rw [heq]
    · simp [hneg])
  have hval := congrArg hf hs
  simp [hf, s1, s2] at hval

theorem altBraid3_empty : altBraid3 (s := 0) Fin.elim0 Fin.elim0 = 1 := rfl

theorem altBraid3_ne_one : altBraid3 (s := 1) (fun _ => 2) (fun _ => 1) ≠ 1 := by
  intro h
  have h1 := congrArg (expSumHom 3) h
  have hval : altBraid3 (s := 1) (fun _ => 2) (fun _ => 1) =
      sigma ⟨0, Nat.zero_lt_two⟩ ^ 2 * (sigma ⟨1, Nat.one_lt_two⟩)⁻¹ ^ 1 := by
    simp [altBraid3]
  rw [hval, map_mul, map_pow, map_pow, map_inv, map_one] at h1
  have h0 : expSumHom 3 (sigma ⟨0, Nat.zero_lt_two⟩) = Multiplicative.ofAdd (1 : ℤ) := by
    simp [expSumHom, sigma]
  have h2 : expSumHom 3 (sigma ⟨1, Nat.one_lt_two⟩) = Multiplicative.ofAdd (1 : ℤ) := by
    simp [expSumHom, sigma]
  rw [h0, h2] at h1
  simp [← ofAdd_nsmul, ← ofAdd_neg, ← ofAdd_add] at h1

theorem isGeneric3Braid_witness :
    IsGeneric3Braid (altBraid3 (s := 1) (fun _ => 1) (fun _ => 1)) 0 1 (fun _ => 1) (fun _ => 1) :=
  ⟨le_rfl, fun _ => ⟨le_rfl, le_rfl⟩, by rw [zpow_zero, one_mul]⟩

theorem not_isGeneric3Braid_zero :
    ¬ IsGeneric3Braid 1 0 0 Fin.elim0 Fin.elim0 := fun h => by have := h.1; omega

theorem isNonGeneric3Braid_one : IsNonGeneric3Braid 1 :=
  ⟨0, Or.inl ⟨0, by rw [zpow_zero, zpow_zero, mul_one]⟩⟩

private def burau3NegOneS0 : (Matrix (Fin 3) (Fin 3) ℤ)ˣ :=
  ⟨!![2, -1, 0; 1, 0, 0; 0, 0, 1], !![0, 1, 0; -1, 2, 0; 0, 0, 1], by decide, by decide⟩

private def burau3NegOneS1 : (Matrix (Fin 3) (Fin 3) ℤ)ˣ :=
  ⟨!![1, 0, 0; 0, 2, -1; 0, 1, 0], !![1, 0, 0; 0, 0, 1; 0, -1, 2], by decide, by decide⟩

private noncomputable def burau3NegOneHom : BraidGroup 3 →* (Matrix (Fin 3) (Fin 3) ℤ)ˣ :=
  PresentedGroup.toGroup (f := fun i : Fin 2 => if i.val = 0 then burau3NegOneS0 else burau3NegOneS1) (by
    intro r hr
    rcases hr with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
    · fin_cases i <;> fin_cases j <;> simp at hij
      have hof : ∀ x : Fin 2, FreeGroup.lift (fun i : Fin 2 => if i.val = 0 then burau3NegOneS0 else burau3NegOneS1)
          (FreeGroup.of x) = if x.val = 0 then burau3NegOneS0 else burau3NegOneS1 := fun x => by simp
      simp only [map_mul, map_inv, hof, ↓reduceIte, Nat.one_ne_zero]
      rw [mul_inv_eq_one]
      apply Units.ext; decide
    · fin_cases i <;> fin_cases j <;> simp at hij)

theorem not_isNonGeneric3Braid_fig8 :
    ¬ IsNonGeneric3Braid (sigma ⟨0, Nat.zero_lt_two⟩ * (sigma ⟨1, Nat.one_lt_two⟩)⁻¹) := by
  have htr_conj : ∀ {a b : BraidGroup 3}, IsConj a b →
      Matrix.trace (burau3NegOneHom a).1 = Matrix.trace (burau3NegOneHom b).1 := by
    rintro a b ⟨c, hc⟩
    have hmul : (c : BraidGroup 3) * a = b * (c : BraidGroup 3) := hc
    have hEq : burau3NegOneHom b = burau3NegOneHom c * burau3NegOneHom a * (burau3NegOneHom c)⁻¹ := by
      have h1 := congrArg burau3NegOneHom hmul
      simp only [map_mul] at h1
      rw [h1, mul_inv_cancel_right]
    rw [hEq, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    have hinv : (burau3NegOneHom c)⁻¹.1 * (burau3NegOneHom c).1 = 1 := by
      rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [hinv, one_mul]
  have hs0 : burau3NegOneHom (sigma ⟨0, Nat.zero_lt_two⟩) = burau3NegOneS0 := by
    simp [burau3NegOneHom, sigma]
  have hs1 : burau3NegOneHom (sigma ⟨1, Nat.one_lt_two⟩) = burau3NegOneS1 := by
    simp [burau3NegOneHom, sigma]
  have hfig8 : Matrix.trace (burau3NegOneHom (sigma ⟨0, Nat.zero_lt_two⟩ * (sigma ⟨1, Nat.one_lt_two⟩)⁻¹)).1 = 4 := by
    rw [map_mul, map_inv, hs0, hs1, Units.val_mul]; decide
  have hC : burau3NegOneHom (fullTwist 3) = (burau3NegOneS0 * burau3NegOneS1) ^ 3 := by
    have hft : fullTwist 3 = (sigma ⟨0, Nat.zero_lt_two⟩ * sigma ⟨1, Nat.one_lt_two⟩) ^ 3 := by
      simp [fullTwist, List.finRange]
    rw [hft, map_pow, map_mul, hs0, hs1]
  have hCsq : ((burau3NegOneS0 * burau3NegOneS1) ^ 3) ^ 2 = 1 := by
    apply Units.ext; decide
  have hCpow : ∀ k : ℤ, ((burau3NegOneS0 * burau3NegOneS1) ^ 3) ^ k = 1 ∨
      ((burau3NegOneS0 * burau3NegOneS1) ^ 3) ^ k = (burau3NegOneS0 * burau3NegOneS1) ^ 3 := by
    intro k
    have hmod : k = 2 * (k / 2) + k % 2 := by omega
    rw [hmod, zpow_add, zpow_mul, zpow_ofNat, hCsq, one_zpow, one_mul]
    have hcases : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hcases with h0 | h1
    · left; rw [h0, zpow_zero]
    · right; rw [h1, zpow_one]
  let N : Matrix (Fin 3) (Fin 3) ℤ := !![1, -1, 0; 1, -1, 0; 0, 0, 0]
  have hNsq : N * N = 0 := by decide
  have hS0N : burau3NegOneS0.1 = 1 + N := by decide
  have hS0pow : ∀ p : ℤ, (burau3NegOneS0 ^ p).1 = 1 + p • N := by
    have hnat : ∀ m : ℕ, (burau3NegOneS0 ^ m).1 = 1 + (m : ℤ) • N := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ, Units.val_mul, ih, hS0N]
        calc (1 + (m : ℤ) • N) * (1 + N)
            = 1 + (m : ℤ) • N + N + (m : ℤ) • (N * N) := by
                simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, add_assoc]
          _ = 1 + ((m : ℤ) + 1) • N := by rw [hNsq, smul_zero, add_zero, add_assoc, add_smul, one_smul]
          _ = 1 + ((m + 1 : ℕ) : ℤ) • N := by push_cast; rfl
    intro p
    cases p with
    | ofNat m => simpa using hnat m
    | negSucc m =>
      rw [zpow_negSucc]
      have hinv_eq : (1 + ((m + 1 : ℕ) : ℤ) • N) * (1 + Int.negSucc m • N) = 1 := by
        have hsum : ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 := by omega
        simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, mul_smul_comm, hNsq, smul_zero, add_zero]
        rw [add_assoc, ← add_smul, hsum, zero_smul, add_zero]
      have hmul : (burau3NegOneS0 ^ (m + 1)).1 * (1 + Int.negSucc m • N) = 1 := by
        rw [hnat (m + 1)]; exact hinv_eq
      have := congrArg (fun X => (burau3NegOneS0 ^ (m + 1))⁻¹.1 * X) hmul
      simp only [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_one] at this
      exact this.symm
  rintro ⟨k, ⟨p, hconj⟩ | hconj | hconj | hconj⟩
  · have ht := htr_conj hconj
    rw [hfig8, map_mul, map_zpow, map_zpow, hC, hs0, Units.val_mul, hS0pow p] at ht
    rcases hCpow k with h1 | h2
    · rw [h1, Units.val_one, one_mul, Matrix.trace_add, Matrix.trace_smul] at ht
      have htr1 : Matrix.trace (1 : Matrix (Fin 3) (Fin 3) ℤ) = 3 := by decide
      have htrN : Matrix.trace N = 0 := by decide
      rw [htr1, htrN, smul_zero, add_zero] at ht; omega
    · rw [h2, mul_add, mul_one, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul] at ht
      have htrC : Matrix.trace ((burau3NegOneS0 * burau3NegOneS1) ^ 3).1 = -1 := by decide
      have htrCN : Matrix.trace (((burau3NegOneS0 * burau3NegOneS1) ^ 3).1 * N) = 0 := by decide
      rw [htrC, htrCN, smul_zero, add_zero] at ht; omega
  · have ht := htr_conj hconj
    rw [hfig8, map_mul, map_zpow, map_mul, hC, hs0, hs1] at ht
    rcases hCpow k with h1 | h2
    · rw [h1] at ht; exact absurd ht (by decide)
    · rw [h2] at ht; exact absurd ht (by decide)
  · have ht := htr_conj hconj
    rw [hfig8, map_mul, map_zpow, map_mul, map_mul, hC, hs0, hs1] at ht
    rcases hCpow k with h1 | h2
    · rw [h1] at ht; exact absurd ht (by decide)
    · rw [h2] at ht; exact absurd ht (by decide)
  · have ht := htr_conj hconj
    rw [hfig8, map_mul, map_zpow, map_mul, map_mul, map_mul, hC, hs0, hs1] at ht
    rcases hCpow k with h1 | h2
    · rw [h1] at ht; exact absurd ht (by decide)
    · rw [h2] at ht; exact absurd ht (by decide)

theorem isPreferredCusp_witness (hPA : ThurstonPennerPseudoAnosov)
    (hHyp : ThurstonMappingTorusHyperbolic) (hFS : FuterSchleimerCuspHeight) :
    ∃ (f : {f : PuncturedSphere 3 ≃ₜ PuncturedSphere 3 // IsOrientPresFixInf f})
      (Γ : Subgroup (Equiv.Perm H3)) (ω₁ ω₂ : ℂ) (h : ℝ)
      (e : BraidMappingTorus f.1 ≃ₜ MulAction.orbitRel.Quotient Γ H3),
      IsPreferredCusp f.1 Γ ω₁ ω₂ h e := by
  rcases hPA 3 le_rfl with ⟨g, hg⟩
  rcases Quot.exists_rep g with ⟨f, rfl⟩
  rcases hFS 3 le_rfl f (Quot.mk _ (stdRayArc 3 (by decide))) hg (hHyp 3 le_rfl f hg) with
    ⟨Γ, _, ω₁, ω₂, h, e, _, _, hpc, _⟩
  exact ⟨f, Γ, ω₁, ω₂, h, e, hpc⟩

theorem not_isPreferredCusp_zero (hPA : ThurstonPennerPseudoAnosov)
    (hHyp : ThurstonMappingTorusHyperbolic) (hFS : FuterSchleimerCuspHeight) :
    ¬ IsPreferredCusp (isPreferredCusp_witness hPA hHyp hFS).choose.1
        (isPreferredCusp_witness hPA hHyp hFS).choose_spec.choose
        (isPreferredCusp_witness hPA hHyp hFS).choose_spec.choose_spec.choose
        (isPreferredCusp_witness hPA hHyp hFS).choose_spec.choose_spec.choose_spec.choose
        0
        (isPreferredCusp_witness hPA hHyp hFS).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose :=
  fun h => lt_irrefl (0 : ℝ) h.1.1

theorem isDehnFillingOfCusp_witness (hPA : ThurstonPennerPseudoAnosov)
    (hHyp : ThurstonMappingTorusHyperbolic) (hFS : FuterSchleimerCuspHeight)
    (hBr : BirmanBraidMappingClass) (hFill : BraidAxisDehnFilling) :
    ∃ (w : BraidWord 3) (Γ : Subgroup (Equiv.Perm H3)) (ω₁ ω₂ : ℂ) (h : ℝ) (q ε : ℤ),
      IsDehnFillingOfCusp (S3Compl (closedBraid w)) {x | x.1 ∈ braidAxis} Γ ω₁ ω₂ h q ε := by
  rcases hPA 3 le_rfl with ⟨g, hg⟩
  rcases Quot.exists_rep g with ⟨f, rfl⟩
  rcases (hBr 3 le_rfl).2.2.2.2.1 (Quot.mk _ f) with ⟨w, hw⟩
  rcases hFS 3 le_rfl f (Quot.mk _ (stdRayArc 3 (by decide))) hg (hHyp 3 le_rfl f hg) with
    ⟨Γ, _, ω₁, ω₂, h, e, hΓ, _, hpc, _⟩
  rcases hFill 3 le_rfl w f Γ ω₁ ω₂ h e hw.symm hΓ hpc with ⟨q, ε, _, hq⟩
  exact ⟨w, Γ, ω₁, ω₂, h, q, ε, hq⟩

theorem not_isDehnFillingOfCusp_bot :
    ¬ IsDehnFillingOfCusp (S3Compl (closedBraid ([] : BraidWord 3))) {x | x.1 ∈ braidAxis}
      ⊥ 1 Complex.I 1 0 1 := fun h => not_isEmbeddedHoroball_bot h.1

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid.Sanity
