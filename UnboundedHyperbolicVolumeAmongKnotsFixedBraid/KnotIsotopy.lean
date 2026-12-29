/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.BraidBasics
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Oriented ambient isotopy, closed braids, stabilization, and two braids closing to the unknot

* `OrientedAmbientIsotopic` is an equivalence relation, and the knot invariants of `Defs.lean` are
  constant on its classes. For the HOMFLY polynomial of a braid closure this uses `HOMFLYIsotopyInvariance`.
* For a word whose permutation is a single cycle, the image of `closedBraidKnotMap w` is `closedBraid w`.
* Given `MarkovBraidStabilization`, an oriented knot of braid index at most `m` is the closure of an
  `m`-braid word whose permutation is a single cycle.
* `σ₁⁻¹ ∈ B₂` closes to the unknot by an explicit isotopy, and so does `σ₁⁻¹ σ₂ σ₃ ∈ B₄`, given
  `MarkovBraidStabilization`.
-/

@[expose] public section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid

open scoped Classical

/-! ## 1. Oriented ambient isotopy equivalence relation and invariant preservation -/

lemma isOrientPresCircle_refl : IsOrientPresCircle (Homeomorph.refl Circle) :=
  ⟨fun _ => Homeomorph.refl Circle, continuous_snd, continuous_snd, rfl, rfl⟩

lemma isOrientPresCircle_symm {φ : Circle ≃ₜ Circle} (h : IsOrientPresCircle φ) :
    IsOrientPresCircle φ.symm := by
  rcases h with ⟨H, hC, hCi, h0, h1⟩
  refine ⟨fun t => (H t).symm, hCi, ?_, by dsimp only; rw [h0]; rfl, by dsimp only; rw [h1]⟩
  simpa using hC

lemma isOrientPresCircle_trans {φ₁ φ₂ : Circle ≃ₜ Circle}
    (h₁ : IsOrientPresCircle φ₁) (h₂ : IsOrientPresCircle φ₂) :
    IsOrientPresCircle (φ₁.trans φ₂) := by
  rcases h₁ with ⟨H₁, hC₁, hCi₁, h0₁, h1₁⟩
  rcases h₂ with ⟨H₂, hC₂, hCi₂, h0₂, h1₂⟩
  refine ⟨fun t => (H₁ t).trans (H₂ t), ?_, ?_, ?_, ?_⟩
  · exact hC₂.comp (continuous_fst.prodMk hC₁)
  · exact hCi₁.comp (continuous_fst.prodMk hCi₂)
  · ext x; simp [h0₁, h0₂]
  · ext x; simp [h1₁, h1₂]

lemma orientedAmbientIsotopic_refl (K : Circle → S3) : OrientedAmbientIsotopic K K :=
  ⟨fun _ => Homeomorph.refl S3, Homeomorph.refl Circle, continuous_snd, continuous_snd, rfl,
    isOrientPresCircle_refl, fun _ => rfl⟩

lemma orientedAmbientIsotopic_symm {K₁ K₂ : Circle → S3} (h : OrientedAmbientIsotopic K₁ K₂) :
    OrientedAmbientIsotopic K₂ K₁ := by
  rcases h with ⟨H, φ, hC, hCi, h0, hφ, hK⟩
  refine ⟨fun t => (H t).symm, φ.symm, hCi, by simpa using hC, by dsimp only; rw [h0]; rfl,
    isOrientPresCircle_symm hφ, fun z => ?_⟩
  have hz := hK (φ.symm z)
  rw [Homeomorph.apply_symm_apply] at hz
  rw [← hz, Homeomorph.symm_apply_apply]

lemma orientedAmbientIsotopic_trans {K₁ K₂ K₃ : Circle → S3}
    (h₁ : OrientedAmbientIsotopic K₁ K₂) (h₂ : OrientedAmbientIsotopic K₂ K₃) :
    OrientedAmbientIsotopic K₁ K₃ := by
  rcases h₁ with ⟨H₁, φ₁, hC₁, hCi₁, h0₁, hφ₁, hK₁⟩
  rcases h₂ with ⟨H₂, φ₂, hC₂, hCi₂, h0₂, hφ₂, hK₂⟩
  refine ⟨fun t => (H₁ t).trans (H₂ t), φ₁.trans φ₂,
    hC₂.comp (continuous_fst.prodMk hC₁), hCi₁.comp (continuous_fst.prodMk hCi₂),
    by apply Homeomorph.ext; intro x; simp [h0₁, h0₂], isOrientPresCircle_trans hφ₁ hφ₂, fun z => ?_⟩
  simp [Homeomorph.trans_apply, hK₁, hK₂]

lemma isOrientedKnot_of_isotopic {K₁ K₂ : Circle → S3} (hK : IsOrientedKnot K₁)
    (hiso : OrientedAmbientIsotopic K₁ K₂) : IsOrientedKnot K₂ := by
  rcases hK with ⟨n, w, hcyc, h⟩
  exact ⟨n, w, hcyc, orientedAmbientIsotopic_trans (orientedAmbientIsotopic_symm hiso) h⟩

lemma homeomorph_compl_of_isotopic {K₁ K₂ : Circle → S3} (hiso : OrientedAmbientIsotopic K₁ K₂) :
    Nonempty (S3Compl (Set.range K₁) ≃ₜ S3Compl (Set.range K₂)) := by
  rcases hiso with ⟨H, φ, _, _, _, _, hK⟩
  have himg : ∀ x : S3, x ∉ Set.range K₁ ↔ H 1 x ∉ Set.range K₂ := by
    intro x
    constructor
    · rintro hx ⟨z, hz⟩
      apply hx
      refine ⟨φ.symm z, ?_⟩
      apply (H 1).injective
      rw [hK, Homeomorph.apply_symm_apply, hz]
    · rintro hx ⟨z, rfl⟩
      exact hx ⟨φ z, (hK z).symm⟩
  refine ⟨{
    toFun := fun x => ⟨H 1 x.1, (himg x.1).mp x.2⟩
    invFun := fun y => ⟨(H 1).symm y.1, by
      intro hmem
      have := (himg ((H 1).symm y.1)).not.mp (not_not.mpr hmem)
      rw [Homeomorph.apply_symm_apply] at this
      exact y.2 (not_not.mp this)⟩
    left_inv := fun x => Subtype.ext ((H 1).symm_apply_apply x.1)
    right_inv := fun y => Subtype.ext ((H 1).apply_symm_apply y.1)
    continuous_toFun := Continuous.subtype_mk ((H 1).continuous.comp continuous_subtype_val) (fun x => (himg x.1).mp x.2)
    continuous_invFun := Continuous.subtype_mk ((H 1).symm.continuous.comp continuous_subtype_val) (fun y => by
      intro hmem
      have := (himg ((H 1).symm y.1)).not.mp (not_not.mpr hmem)
      rw [Homeomorph.apply_symm_apply] at this
      exact y.2 (not_not.mp this))
  }⟩

lemma hasHypVolume_of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) {v : ℝ} (h : HasHypVolume X v) : HasHypVolume Y v := by
  rcases h with ⟨Γ, hΓ, hv, ⟨e'⟩⟩
  exact ⟨Γ, hΓ, hv, ⟨e.symm.trans e'⟩⟩

lemma isHyperbolic_of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : IsHyperbolic X) : IsHyperbolic Y :=
  let ⟨v, hv⟩ := h; ⟨v, hasHypVolume_of_homeomorph e hv⟩

lemma vol_eq_of_homeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) : vol X = vol Y := by
  unfold vol
  congr 1
  ext v
  exact ⟨hasHypVolume_of_homeomorph e, hasHypVolume_of_homeomorph e.symm⟩

lemma braidIndex_eq_of_isotopic {K₁ K₂ : Circle → S3} (h : OrientedAmbientIsotopic K₁ K₂) :
    braidIndex K₁ = braidIndex K₂ := by
  unfold braidIndex
  congr 1
  ext n
  constructor
  · rintro ⟨w, hcyc, hw⟩
    exact ⟨w, hcyc, orientedAmbientIsotopic_trans (orientedAmbientIsotopic_symm h) hw⟩
  · rintro ⟨w, hcyc, hw⟩
    exact ⟨w, hcyc, orientedAmbientIsotopic_trans h hw⟩

lemma homflyKnot_eq_of_braid (hHomfly : HOMFLYIsotopyInvariance) {K : Circle → S3}
    {n : ℕ} (w : BraidWord n) (hcyc : IsSingleCycle (wordPerm w))
    (hiso : OrientedAmbientIsotopic K (closedBraidKnotMap w)) :
    homflyKnot K = homflyBraid w := by
  unfold homflyKnot
  have hex : ∃ P, ∃ (m : ℕ) (u : BraidWord m), IsSingleCycle (wordPerm u) ∧
      OrientedAmbientIsotopic K (closedBraidKnotMap u) ∧ homflyBraid u = P :=
    ⟨homflyBraid w, n, w, hcyc, hiso, rfl⟩
  rcases Classical.epsilon_spec hex with ⟨m, u, hucyc, huiso, huP⟩
  rw [← huP]
  exact hHomfly m n u w hucyc hcyc
    (orientedAmbientIsotopic_trans (orientedAmbientIsotopic_symm huiso) hiso)

/-- Homeomorphism induces an isomorphism of fundamental groups. -/
private noncomputable def fundamentalGroupEquivOfHomeomorph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (x : X) : FundamentalGroup X x ≃* FundamentalGroup Y (e x) where
  toFun := FundamentalGroup.map ⟨e, e.continuous⟩ x
  invFun := FundamentalGroup.mapOfEq ⟨e.symm, e.symm.continuous⟩ (e.symm_apply_apply x)
  left_inv p := by
    rw [FundamentalGroup.mapOfEq_apply]
    ext
    change (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.map p.asHom ⟨e, e.continuous⟩)
      ⟨e.symm, e.symm.continuous⟩).cast _ _ = p.asHom
    induction p.asHom using Quotient.inductionOn with
    | h γ =>
      apply Quotient.sound
      exact ⟨{
        toFun := fun q => γ q.2
        continuous_toFun := γ.continuous.comp continuous_snd
        map_zero_left := fun s => by simp [e.symm_apply_apply]
        map_one_left := fun s => by simp [e.symm_apply_apply]
        prop' := fun t a ha => by
          rcases ha with rfl | rfl <;> simp [e.symm_apply_apply] }⟩
  right_inv q := by
    rw [FundamentalGroup.mapOfEq_apply]
    ext
    change Path.Homotopic.Quotient.map
      ((Path.Homotopic.Quotient.map q.asHom ⟨e.symm, e.symm.continuous⟩).cast _ _) ⟨e, e.continuous⟩ = q.asHom
    induction q.asHom using Quotient.inductionOn with
    | h γ =>
      apply Quotient.sound
      exact ⟨{
        toFun := fun p => γ p.2
        continuous_toFun := γ.continuous.comp continuous_snd
        map_zero_left := fun s => by simp [e.apply_symm_apply]
        map_one_left := fun s => by simp [e.apply_symm_apply]
        prop' := fun t a ha => by
          rcases ha with rfl | rfl <;> simp [e.apply_symm_apply] }⟩
  map_mul' := map_mul (FundamentalGroup.map ⟨e, e.continuous⟩ x)

lemma homCountKnot_eq_of_isotopic {K₁ K₂ : Circle → S3} (h : OrientedAmbientIsotopic K₁ K₂)
    (G : FiniteGroup) : homCountKnot K₁ G = homCountKnot K₂ G := by
  rcases homeomorph_compl_of_isotopic h with ⟨e⟩
  letI := G.grp
  unfold homCountKnot
  congr 1
  ext m
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨e x, ?_⟩
    let iso := fundamentalGroupEquivOfHomeomorph e x
    have eqv : (FundamentalGroup (S3Compl (Set.range K₂)) (e x) →* G.carrier) ≃
        (FundamentalGroup (S3Compl (Set.range K₁)) x →* G.carrier) :=
      { toFun := fun f => f.comp iso.toMonoidHom
        invFun := fun g => g.comp iso.symm.toMonoidHom
        left_inv := fun f => by ext a; simp [iso]
        right_inv := fun g => by ext a; simp [iso] }
    exact Nat.card_congr eqv
  · rintro ⟨y, rfl⟩
    refine ⟨e.symm y, ?_⟩
    let iso := fundamentalGroupEquivOfHomeomorph e.symm y
    have eqv : (FundamentalGroup (S3Compl (Set.range K₁)) (e.symm y) →* G.carrier) ≃
        (FundamentalGroup (S3Compl (Set.range K₂)) y →* G.carrier) :=
      { toFun := fun f => f.comp iso.toMonoidHom
        invFun := fun g => g.comp iso.symm.toMonoidHom
        left_inv := fun f => by ext a; simp [iso]
        right_inv := fun g => by ext a; simp [iso] }
    exact Nat.card_congr eqv

lemma seifertGenus_eq_of_isotopic {K₁ K₂ : Circle → S3} (h : OrientedAmbientIsotopic K₁ K₂) :
    seifertGenus K₁ = seifertGenus K₂ := by
  have h1 : ∀ {A B : Circle → S3}, OrientedAmbientIsotopic A B →
      ∀ g, HasSeifertSurface A g → HasSeifertSurface B g := by
    rintro A B ⟨H, φ, _, _, _, _, hAB⟩ g ⟨F, hEmb, hBdy⟩
    refine ⟨(H 1) ∘ F, (H 1).isEmbedding.comp hEmb, ?_⟩
    have hr : (H 1) '' Set.range A = Set.range B := by
      ext y
      constructor
      · rintro ⟨_, ⟨z, rfl⟩, rfl⟩; exact ⟨φ z, (hAB z).symm⟩
      · rintro ⟨z, rfl⟩; exact ⟨A (φ.symm z), ⟨φ.symm z, rfl⟩, by rw [hAB, Homeomorph.apply_symm_apply]⟩
    rw [← hr, ← hBdy, Set.image_image]
    rfl
  unfold seifertGenus
  congr 1; ext g
  exact ⟨h1 h g, h1 (orientedAmbientIsotopic_symm h) g⟩

lemma unknottingNumber_eq_of_isotopic {K₁ K₂ : Circle → S3} (h : OrientedAmbientIsotopic K₁ K₂) :
    unknottingNumber K₁ = unknottingNumber K₂ := by
  unfold unknottingNumber
  congr 1; ext k
  constructor
  · rintro ⟨L, ε, h1, h2, h3⟩
    exact ⟨L, ε, h1, orientedAmbientIsotopic_trans (orientedAmbientIsotopic_symm h) h2, h3⟩
  · rintro ⟨L, ε, h1, h2, h3⟩
    exact ⟨L, ε, h1, orientedAmbientIsotopic_trans h h2, h3⟩

/-! ## 2. `Set.range (closedBraidKnotMap w) = closedBraid w` -/

lemma range_closedBraidKnotMap {n : ℕ} (w : BraidWord n) (hcyc : IsSingleCycle (wordPerm w)) :
    Set.range (closedBraidKnotMap w) = closedBraid w := by
  have hn : 0 < n := hcyc.1
  have hstepBij : ∀ x : Fin (n - 1) × Bool, Function.Bijective (stepPos x) := by
    intro ⟨i, b⟩
    have hinv : Function.Involutive (stepPos (i, b)) := by
      intro j
      simp only [stepPos]
      by_cases h1 : j.val = i.val
      · have hne : ¬ i.val + 1 = i.val := by omega
        simp [h1, hne]
        exact Fin.ext h1.symm
      · by_cases h2 : j.val = i.val + 1
        · simp [h1, h2]
          exact Fin.ext h2.symm
        · simp [h1, h2]
    exact hinv.bijective
  have hfoldBij : ∀ (l : BraidWord n), Function.Bijective (fun j => l.foldl (fun q x => stepPos x q) j) := by
    intro l
    induction l with
    | nil => exact Function.bijective_id
    | cons x xs ih => exact ih.comp (hstepBij x)
  have hstrand : ∀ t : ℝ, 0 ≤ t → t < 1 →
      Set.range (fun j : Fin n => strandAt w j t) = strandPoints w t := by
    intro t ht0 ht1
    set k := ⌊t * w.length⌋₊
    let f : Fin n → Fin n := fun j => (w.take k).foldl (fun q x => stepPos x q) j
    have hfBij : Function.Bijective f := hfoldBij (w.take k)
    ext ζ
    simp only [Set.mem_range, strandAt, strandPoints]
    cases hw : w[k]? with
    | none =>
      constructor
      · rintro ⟨j, rfl⟩; exact ⟨f j, rfl⟩
      · rintro ⟨p, rfl⟩; rcases hfBij.2 p with ⟨j, rfl⟩; exact ⟨j, rfl⟩
    | some x =>
      rcases x with ⟨i, ε⟩
      set ph := Complex.exp (((if ε then 1 else -1) * Real.pi * (t * w.length - k) : ℝ) * Complex.I)
      constructor
      · rintro ⟨j, rfl⟩
        change (if (f j).val = i.val then (i.val : ℂ) + 1 / 2 - 1 / 2 * ph
          else if (f j).val = i.val + 1 then (i.val : ℂ) + 1 / 2 + 1 / 2 * ph
          else ((f j).val : ℂ)) ∈ _
        by_cases h1 : (f j).val = i.val
        · rw [if_pos h1]
          right; exact ⟨-1 / 2, Or.inr rfl, by dsimp [ph]; ring⟩
        · by_cases h2 : (f j).val = i.val + 1
          · rw [if_neg h1, if_pos h2]
            right; exact ⟨1 / 2, Or.inl rfl, by dsimp [ph]⟩
          · rw [if_neg h1, if_neg h2]
            left; exact ⟨f j, h1, h2, rfl⟩
      · intro hζ
        rcases hζ with ⟨p, hp1, hp2, rfl⟩ | ⟨δ, hδ, rfl⟩
        · rcases hfBij.2 p with ⟨j, rfl⟩
          refine ⟨j, ?_⟩
          change (if (f j).val = i.val then _ else if (f j).val = i.val + 1 then _ else ((f j).val : ℂ)) = _
          rw [if_neg hp1, if_neg hp2]
        · rcases hδ with rfl | rfl
          · rcases hfBij.2 ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ with ⟨j, hj⟩
            refine ⟨j, ?_⟩
            change (if (f j).val = i.val then _ else if (f j).val = i.val + 1 then _ else _) = _
            have hne : (f j).val ≠ i.val := by rw [hj]; dsimp; omega
            have heq : (f j).val = i.val + 1 := by rw [hj]
            rw [if_neg hne, if_pos heq]
          · rcases hfBij.2 ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ with ⟨j, hj⟩
            refine ⟨j, ?_⟩
            change (if (f j).val = i.val then _ else if (f j).val = i.val + 1 then _ else _) = _
            have heq : (f j).val = i.val := by rw [hj]
            rw [if_pos heq]; ring
  have hcpRange : ∀ s : ℝ, 0 ≤ s → s < 1 → ∃ z : Circle, circleParam z = s := by
    intro s hs0 hs1
    refine ⟨unitCirclePoint ⟨s, hs0, hs1.le⟩, ?_⟩
    have hpi := Real.pi_pos
    have hexp : (unitCirclePoint ⟨s, hs0, hs1.le⟩ : ℂ) = Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) := rfl
    by_cases hhalf : s ≤ 1 / 2
    · have harg : Complex.arg (Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)) = 2 * Real.pi * s := by
        rw [Complex.arg_exp_mul_I]
        exact toIocMod_eq_self Real.two_pi_pos |>.mpr ⟨by nlinarith, by nlinarith⟩
      simp only [circleParam, hexp, harg]
      simp only [show 0 ≤ 2 * Real.pi * s by nlinarith, ↓reduceIte]
      field_simp
    · push Not at hhalf
      have heq : Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I) =
          Complex.exp ((2 * Real.pi * s - 2 * Real.pi : ℝ) * Complex.I) := by
        rw [show ((2 * Real.pi * s - 2 * Real.pi : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi * s : ℝ) : ℂ) * Complex.I - 2 * Real.pi * Complex.I by push_cast; ring,
          Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
      have harg : Complex.arg (Complex.exp ((2 * Real.pi * s : ℝ) * Complex.I)) =
          2 * Real.pi * s - 2 * Real.pi := by
        rw [heq, Complex.arg_exp_mul_I]
        exact toIocMod_eq_self Real.two_pi_pos |>.mpr ⟨by nlinarith, by nlinarith⟩
      simp only [circleParam, hexp, harg]
      simp only [show ¬ (0 ≤ 2 * Real.pi * s - 2 * Real.pi) by nlinarith, ↓reduceIte]
      field_simp; ring
  have hcpBounds : ∀ z : Circle, 0 ≤ circleParam z ∧ circleParam z < 1 := by
    intro z
    have hpi := Real.pi_pos
    have h1 := Complex.neg_pi_lt_arg z.1
    have h2 := Complex.arg_le_pi z.1
    unfold circleParam
    split_ifs with h0
    · exact ⟨div_nonneg h0 (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩
    · exact ⟨div_nonneg (by linarith) (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩
  have hcycReach : ∀ j : Fin n, ∃ r : ℕ, r < n ∧ ((wordPerm w)⁻¹ ^ r) ⟨0, hn⟩ = j := by
    intro j
    rcases hcyc.2 ⟨0, hn⟩ j with ⟨k, hk⟩
    have hpm : (wordPerm w) ^ orderOf (wordPerm w) = 1 := pow_orderOf_eq_one _
    have hm : 0 < orderOf (wordPerm w) := orderOf_pos _
    have hexNat : ∃ r : ℕ, ((wordPerm w)⁻¹ ^ r) ⟨0, hn⟩ = j := by
      let m := orderOf (wordPerm w)
      let r : ℕ := ((-k) % (m : ℤ)).toNat
      refine ⟨r, ?_⟩
      have hr : (r : ℤ) = (-k) % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
      have hdiv := Int.mul_ediv_add_emod (-k) (m : ℤ)
      have hkeq : -(r : ℤ) = k + (m : ℤ) * ((-k) / (m : ℤ)) := by omega
      have h1 : ((wordPerm w)⁻¹ ^ (r : ℤ)) = (wordPerm w) ^ k := by
        calc ((wordPerm w)⁻¹ ^ (r : ℤ))
            = (wordPerm w) ^ (-(r : ℤ)) := by rw [inv_zpow, zpow_neg]
          _ = (wordPerm w) ^ (k + (m : ℤ) * ((-k) / (m : ℤ))) := by rw [hkeq]
          _ = (wordPerm w) ^ k * ((wordPerm w) ^ (m : ℤ)) ^ ((-k) / (m : ℤ)) := by rw [zpow_add, zpow_mul]
          _ = (wordPerm w) ^ k := by rw [zpow_natCast, hpm, one_zpow, mul_one]
      rw [← zpow_natCast, h1, hk]
    let r₀ := Nat.find hexNat
    have hr₀ : ((wordPerm w)⁻¹ ^ r₀) ⟨0, hn⟩ = j := Nat.find_spec hexNat
    refine ⟨r₀, ?_, hr₀⟩
    by_contra hge
    push Not at hge
    let f : Fin (r₀ + 1) → Fin n := fun i => ((wordPerm w)⁻¹ ^ i.val) ⟨0, hn⟩
    have hcard : Fintype.card (Fin n) < Fintype.card (Fin (r₀ + 1)) := by simp; omega
    rcases Fintype.exists_ne_map_eq_of_card_lt f hcard with ⟨a, b, hab, hfab⟩
    wlog hlt : a.val < b.val generalizing a b
    · exact this b a hab.symm hfab.symm (by omega)
    let r₁ := r₀ - (b.val - a.val)
    have hr₁_lt : r₁ < r₀ := by omega
    have h1 : ((wordPerm w)⁻¹ ^ (b.val - a.val)) ⟨0, hn⟩ = ⟨0, hn⟩ := by
      have hmul : ((wordPerm w)⁻¹ ^ a.val) (((wordPerm w)⁻¹ ^ (b.val - a.val)) ⟨0, hn⟩) =
          ((wordPerm w)⁻¹ ^ a.val) ⟨0, hn⟩ := by
        rw [← Equiv.Perm.mul_apply, ← pow_add, show a.val + (b.val - a.val) = b.val by omega]
        exact hfab.symm
      exact ((wordPerm w)⁻¹ ^ a.val).injective hmul
    have hr₁_eq : ((wordPerm w)⁻¹ ^ r₁) ⟨0, hn⟩ = j := by
      have : r₁ + (b.val - a.val) = r₀ := by omega
      rw [← hr₀, ← this, pow_add, Equiv.Perm.mul_apply, h1]
    exact Nat.find_min hexNat hr₁_lt hr₁_eq
  ext p
  constructor
  · rintro ⟨z, rfl⟩
    simp only [closedBraidKnotMap, hn, ↓reduceDIte]
    set s := circleParam z
    have hs := hcpBounds z
    set r := ⌊s * n⌋₊
    set t := s * n - r
    have hsn_nonneg : 0 ≤ s * (n : ℝ) := mul_nonneg hs.1 (Nat.cast_nonneg n)
    have ht0 : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le hsn_nonneg)
    have ht1 : t < 1 := by have := Nat.lt_floor_add_one (s * n); linarith
    have hmem : strandAt w (((wordPerm w)⁻¹ ^ r) ⟨0, hn⟩) t ∈ strandPoints w t := by
      rw [← hstrand t ht0 ht1]; exact ⟨_, rfl⟩
    refine ⟨t, ⟨ht0, ht1.le⟩, _, hmem, (Real.sqrt (‖strandAt w (((wordPerm w)⁻¹ ^ r) ⟨0, hn⟩) t‖ ^ 2 + 1))⁻¹,
      by positivity, rfl, rfl⟩
  · rintro ⟨t, ⟨ht0, ht1⟩, ζ, hζ, r, hr, hp1, hp2⟩
    have hp_toS3 : p = toS3 ζ t := by
      have hnorm : r ^ 2 * (‖ζ‖ ^ 2 + 1) = 1 := by
        have h3 := p.2
        rw [hp1, hp2, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr,
          Complex.norm_exp_ofReal_mul_I, mul_one] at h3
        nlinarith
      have hr_eq : r = (Real.sqrt (‖ζ‖ ^ 2 + 1))⁻¹ := by
        have hpos : 0 < ‖ζ‖ ^ 2 + 1 := by positivity
        have hsq : r ^ 2 = ((Real.sqrt (‖ζ‖ ^ 2 + 1))⁻¹) ^ 2 := by
          rw [inv_pow, Real.sq_sqrt hpos.le]
          exact eq_inv_of_mul_eq_one_left (by linarith)
        nlinarith [Real.sqrt_nonneg (‖ζ‖ ^ 2 + 1), inv_nonneg.mpr (Real.sqrt_nonneg (‖ζ‖ ^ 2 + 1))]
      exact Subtype.ext (Prod.ext (hp1.trans (by rw [hr_eq]; rfl)) (hp2.trans (by rw [hr_eq]; rfl)))
    have hex01 : ∃ t' : ℝ, 0 ≤ t' ∧ t' < 1 ∧ ∃ ζ' ∈ strandPoints w t', p = toS3 ζ' t' := by
      by_cases ht1' : t < 1
      · exact ⟨t, ht0, ht1', ζ, hζ, hp_toS3⟩
      · have hteq : t = 1 := le_antisymm ht1 (not_lt.mp ht1')
        subst hteq
        have hζ0 : ζ ∈ strandPoints w 0 := by
          have h1 : strandPoints w 1 = {ζ | ∃ j : Fin n, ζ = (j.val : ℂ)} := by
            simp only [strandPoints, one_mul, Nat.floor_natCast]
            rw [List.getElem?_eq_none le_rfl]
          rw [h1] at hζ
          rcases hζ with ⟨j, rfl⟩
          simp only [strandPoints, zero_mul, Nat.floor_zero]
          cases hw0 : w[0]? with
          | none => exact ⟨j, rfl⟩
          | some x =>
            rcases x with ⟨i, ε⟩
            by_cases hj1 : j.val = i.val
            · right; exact ⟨-1 / 2, Or.inr rfl, by simp [hj1]; ring⟩
            · by_cases hj2 : j.val = i.val + 1
              · right; exact ⟨1 / 2, Or.inl rfl, by simp [hj2]; ring⟩
              · left; exact ⟨j, hj1, hj2, rfl⟩
        refine ⟨0, le_rfl, zero_lt_one, ζ, hζ0, ?_⟩
        rw [hp_toS3]
        apply Subtype.ext; apply Prod.ext
        · rfl
        · simp [toS3, Complex.exp_two_pi_mul_I]
    rcases hex01 with ⟨t', ht'0, ht'1, ζ', hζ', rfl⟩
    rw [← hstrand t' ht'0 ht'1] at hζ'
    rcases hζ' with ⟨j, rfl⟩
    rcases hcycReach j with ⟨r₀, hr₀, hj⟩
    let s : ℝ := ((r₀ : ℝ) + t') / n
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s < 1 := by
      rw [div_lt_one (Nat.cast_pos.mpr hn)]
      have : (r₀ : ℝ) + 1 ≤ n := by exact_mod_cast hr₀
      linarith
    rcases hcpRange s hs0 hs1 with ⟨z, hz⟩
    refine ⟨z, ?_⟩
    simp only [closedBraidKnotMap, hn, ↓reduceDIte, hz]
    have hsn : s * n = (r₀ : ℝ) + t' := by
      dsimp [s]; field_simp [(Nat.cast_pos.mpr hn).ne']
    have hfl : ⌊s * n⌋₊ = r₀ := by
      rw [hsn, Nat.floor_eq_iff (by positivity)]
      exact ⟨by linarith, by linarith⟩
    rw [hfl, hsn, add_sub_cancel_left, hj]

/-! ## 3. Iterated Markov stabilization -/

lemma exists_braidWord_of_le (hMarkov : MarkovBraidStabilization) {K : Circle → S3}
    (hK : IsOrientedKnot K) {m : ℕ} (hm : braidIndex K ≤ m) :
    ∃ w : BraidWord m, IsSingleCycle (wordPerm w) ∧ OrientedAmbientIsotopic K (closedBraidKnotMap w) := by
  have hne : {n : ℕ | ∃ w : BraidWord n, IsSingleCycle (wordPerm w) ∧
      OrientedAmbientIsotopic K (closedBraidKnotMap w)}.Nonempty := by
    rcases hK with ⟨n, w, hc, hi⟩; exact ⟨n, w, hc, hi⟩
  rcases Nat.sInf_mem hne with ⟨w₀, hc₀, hi₀⟩
  have hstep : ∀ k : ℕ, ∃ w : BraidWord (braidIndex K + k),
      IsSingleCycle (wordPerm w) ∧ OrientedAmbientIsotopic K (closedBraidKnotMap w) := by
    intro k
    induction k with
    | zero => exact ⟨w₀, hc₀, hi₀⟩
    | succ k ih =>
      rcases ih with ⟨w, hcw, hiw⟩
      let n' := braidIndex K + k
      have hn' : 1 ≤ n' := hcw.1
      let w' : BraidWord (n' + 1) :=
        (w.map fun x => (⟨x.1.val, Nat.lt_of_lt_pred x.1.isLt⟩, x.2)) ++
          [(⟨n' - 1, Nat.sub_lt hn' zero_lt_one⟩, true)]
      have hstab := hMarkov n' hn' w hcw
      have hcyc' : IsSingleCycle (wordPerm w') := by
        refine ⟨by omega, ?_⟩
        let emb := Equiv.ofInjective (Fin.castSucc : Fin n' → Fin (n' + 1)) (Fin.castSucc_injective n')
        have hwp : wordPerm w' =
            Equiv.Perm.extendDomain (wordPerm w) emb *
              Equiv.swap ⟨n' - 1, by omega⟩ ⟨n', by omega⟩ := by
          have h1 : wordPerm w' =
              wordPerm (w.map fun x => (⟨x.1.val, Nat.lt_of_lt_pred x.1.isLt⟩, x.2)) *
                Equiv.swap ⟨n' - 1, by omega⟩ ⟨n', by omega⟩ := by
            rw [show w' = _ from rfl, wordPerm_append]
            congr 1
            simp [wordPerm, adjSwap, show n' - 1 + 1 = n' by omega]
          rw [h1]
          congr 1
          clear hcw hiw w' hstab h1
          induction w with
          | nil => simp [wordPerm, Equiv.Perm.extendDomain_one]
          | cons x xs ihw =>
            simp only [List.map_cons, wordPerm, List.prod_cons] at ihw ⊢
            rw [← Equiv.Perm.extendDomain_mul, ihw]
            congr 1
            apply Equiv.ext; intro a
            by_cases ha : a.val < n'
            · let a' : Fin n' := ⟨a.val, ha⟩
              have haeq : a = Fin.castSucc a' := Fin.ext rfl
              have hExt := Equiv.Perm.extendDomain_apply_image (adjSwap x.1) emb a'
              simp only [emb, Equiv.ofInjective_apply] at hExt
              rw [haeq, hExt]
              simp only [adjSwap, Fin.castSucc_mk]
              by_cases h1 : a'.val = x.1.val
              · have h1' : a' = ⟨x.1.val, Nat.lt_of_lt_pred x.1.isLt⟩ := Fin.ext h1
                rw [h1', Equiv.swap_apply_left]
                have h2' : (⟨x.1.val, Nat.lt_of_lt_pred x.1.isLt⟩ : Fin n').castSucc =
                    ⟨x.1.val, Nat.lt_of_lt_pred (Nat.lt_of_lt_pred x.1.isLt)⟩ := rfl
                rw [h2', Equiv.swap_apply_left]; rfl
              · by_cases h2 : a'.val = x.1.val + 1
                · have h2' : a' = ⟨x.1.val + 1, Nat.succ_lt_of_lt_pred x.1.isLt⟩ := Fin.ext h2
                  rw [h2', Equiv.swap_apply_right]
                  have h3' : (⟨x.1.val + 1, Nat.succ_lt_of_lt_pred x.1.isLt⟩ : Fin n').castSucc =
                      ⟨x.1.val + 1, Nat.succ_lt_of_lt_pred (Nat.lt_of_lt_pred x.1.isLt)⟩ := rfl
                  rw [h3', Equiv.swap_apply_right]; rfl
                · have h1' : a' ≠ ⟨x.1.val, Nat.lt_of_lt_pred x.1.isLt⟩ := fun e => h1 (congrArg Fin.val e)
                  have h2' : a' ≠ ⟨x.1.val + 1, Nat.succ_lt_of_lt_pred x.1.isLt⟩ := fun e => h2 (congrArg Fin.val e)
                  rw [Equiv.swap_apply_of_ne_of_ne h1' h2']
                  apply Equiv.swap_apply_of_ne_of_ne
                  · intro e; exact h1 (congrArg Fin.val e)
                  · intro e; exact h2 (congrArg Fin.val e)
            · have haeq : a = ⟨n', by omega⟩ := Fin.ext (by have hlt := a.isLt; dsimp [n'] at ha hlt ⊢; omega)
              rw [haeq, Equiv.Perm.extendDomain_apply_not_subtype]
              · simp only [adjSwap]
                apply Equiv.swap_apply_of_ne_of_ne
                · intro e; have h1 := congrArg Fin.val e; dsimp at h1; have h2 := x.1.isLt; dsimp [n'] at h1 h2; omega
                · intro e; have h1 := congrArg Fin.val e; dsimp at h1; have h2 := x.1.isLt; dsimp [n'] at h1 h2; omega
              · rintro ⟨b, hb⟩; have := congrArg Fin.val hb; dsimp [emb] at this; omega
        let π := wordPerm w
        let π' := wordPerm w'
        let last : Fin (n' + 1) := ⟨n', by omega⟩
        let prev : Fin (n' + 1) := ⟨n' - 1, by omega⟩
        let prev0 : Fin n' := ⟨n' - 1, by omega⟩
        have hπ'_prev : π' prev = last := by
          show wordPerm w' prev = _
          rw [hwp, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.Perm.extendDomain_apply_not_subtype]
          rintro ⟨b, hb⟩; have := congrArg Fin.val hb; dsimp at this; omega
        have hπ'_other : ∀ j : Fin n', j ≠ prev0 → π' (Fin.castSucc j) = Fin.castSucc (π j) := by
          intro j hj
          show wordPerm w' (Fin.castSucc j) = _
          rw [hwp, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne]
          · simpa [emb] using Equiv.Perm.extendDomain_apply_image (wordPerm w) emb j
          · intro e; exact hj (Fin.ext (by simpa [prev0] using congrArg Fin.val e))
          · intro e; have := congrArg Fin.val e; dsimp [last] at this; omega
        have htoLast : ∀ x : Fin (n' + 1), ∃ t : ℕ, (π' ^ t) x = last := by
          intro x
          by_cases hx : x = last
          · exact ⟨0, by simp [hx]⟩
          · let x0 : Fin n' := ⟨x.val, by have := x.isLt; have : x.val ≠ n' := fun h => hx (Fin.ext h); omega⟩
            have hxeq : x = Fin.castSucc x0 := Fin.ext rfl
            have hex : ∃ m : ℕ, (π ^ m) x0 = prev0 := by
              rcases hcw.2 x0 prev0 with ⟨z, hz⟩
              have hord := pow_orderOf_eq_one π
              have hpos := orderOf_pos π
              let m := (z % (orderOf π : ℤ)).toNat
              refine ⟨m, ?_⟩
              have hm_eq : (m : ℤ) = z % (orderOf π : ℤ) :=
                Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
              have hdiv := Int.mul_ediv_add_emod z (orderOf π : ℤ)
              have hzeq : z = (m : ℤ) + (orderOf π : ℤ) * (z / (orderOf π : ℤ)) := by omega
              rw [← zpow_natCast, show π ^ (m : ℤ) = π ^ z by
                conv_rhs => rw [hzeq, zpow_add, zpow_mul, zpow_natCast, zpow_natCast, hord, one_zpow, mul_one]
                exact zpow_natCast π m]
              exact hz
            let m₀ := Nat.find hex
            have hm₀ : (π ^ m₀) x0 = prev0 := Nat.find_spec hex
            have hstep' : ∀ t ≤ m₀, (π' ^ t) (Fin.castSucc x0) = Fin.castSucc ((π ^ t) x0) := by
              intro t ht
              induction t with
              | zero => simp
              | succ t iht =>
                rw [pow_succ', Equiv.Perm.mul_apply, iht (by omega), pow_succ', Equiv.Perm.mul_apply]
                exact hπ'_other _ (Nat.find_min hex (by omega))
            refine ⟨m₀ + 1, ?_⟩
            rw [hxeq, pow_succ', Equiv.Perm.mul_apply, hstep' m₀ le_rfl, hm₀]
            exact hπ'_prev
        intro a b
        rcases htoLast a with ⟨ta, hta⟩
        rcases htoLast b with ⟨tb, htb⟩
        refine ⟨(ta : ℤ) - (tb : ℤ), ?_⟩
        rw [sub_eq_neg_add, zpow_add, zpow_neg, zpow_natCast, zpow_natCast, Equiv.Perm.mul_apply, hta]
        rw [← htb, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.coe_one, id_eq]
      exact ⟨w', hcyc', orientedAmbientIsotopic_trans hiw hstab⟩
  rcases hstep (m - braidIndex K) with ⟨w, hcw, hiw⟩
  have hmeq : braidIndex K + (m - braidIndex K) = m := Nat.add_sub_of_le hm
  exact hmeq ▸ ⟨w, hcw, hiw⟩

/-! ## 4. Explicit ambient isotopy of the negative 1-crossing unknot and `σ₁⁻¹ σ₂ σ₃` in `B₄` -/

/-- Normalize a nonzero point of `ℂ × ℂ` onto `S³`. -/
noncomputable def normToS3 (p : ℂ × ℂ) (hp : p ≠ 0) : S3 :=
  let r : ℝ := (Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2))⁻¹
  have hpos : 0 < ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
    by_contra h
    push Not at h
    have h1 : ‖p.1‖ = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
    have h2 : ‖p.2‖ = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
    exact hp (Prod.ext (norm_eq_zero.mp h1) (norm_eq_zero.mp h2))
  ⟨(r * p.1, r * p.2), by
    have hr0 : 0 ≤ r := inv_nonneg.mpr (Real.sqrt_nonneg _)
    have hnr : ‖(r : ℂ)‖ = r := (Complex.norm_real r).trans (abs_of_nonneg hr0)
    rw [norm_mul, norm_mul, hnr, mul_pow, mul_pow, ← mul_add,
      inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']⟩

private lemma isotopy_of_posHomog_family
    (F G : unitInterval → ℂ × ℂ → ℂ × ℂ)
    (hFC : Continuous (fun p : unitInterval × (ℂ × ℂ) => F p.1 p.2))
    (hGC : Continuous (fun p : unitInterval × (ℂ × ℂ) => G p.1 p.2))
    (hF0 : ∀ p, F 0 p = p)
    (hFG : ∀ t p, F t (G t p) = p)
    (hGF : ∀ t p, G t (F t p) = p)
    (hFhom : ∀ t (r : ℝ), 0 < r → ∀ p, F t (r * p.1, r * p.2) = (r * (F t p).1, r * (F t p).2))
    (hGhom : ∀ t (r : ℝ), 0 < r → ∀ p, G t (r * p.1, r * p.2) = (r * (G t p).1, r * (G t p).2))
    (hFzero : ∀ t p, F t p = 0 → p = 0)
    (hGzero : ∀ t p, G t p = 0 → p = 0) :
    ∃ H : unitInterval → (S3 ≃ₜ S3),
      Continuous (fun p : unitInterval × S3 => H p.1 p.2) ∧
      Continuous (fun p : unitInterval × S3 => (H p.1).symm p.2) ∧
      H 0 = Homeomorph.refl S3 ∧
      ∀ (t : unitInterval) (p : S3) (hp : F t p.1 ≠ 0), H t p = normToS3 (F t p.1) hp := by
  have hS3ne : ∀ p : S3, p.1 ≠ 0 := by
    intro p hp; have := p.2; rw [hp] at this; norm_num at this
  have hFne : ∀ t (p : S3), F t p.1 ≠ 0 := fun t p h => hS3ne p (hFzero t p.1 h)
  have hGne : ∀ t (p : S3), G t p.1 ≠ 0 := fun t p h => hS3ne p (hGzero t p.1 h)
  have hnorm_pos : ∀ p : ℂ × ℂ, p ≠ 0 → 0 < Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
    intro p hp
    apply Real.sqrt_pos.mpr
    by_contra h; push Not at h
    have h1 : ‖p.1‖ = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
    have h2 : ‖p.2‖ = 0 := by nlinarith [sq_nonneg ‖p.1‖, sq_nonneg ‖p.2‖]
    exact hp (Prod.ext (norm_eq_zero.mp h1) (norm_eq_zero.mp h2))
  have hnormToS3_scale : ∀ (r : ℝ) (hr : 0 < r) (p : ℂ × ℂ) (hp : p ≠ 0)
      (hrp : ((r : ℂ) * p.1, (r : ℂ) * p.2) ≠ 0),
      normToS3 ((r : ℂ) * p.1, (r : ℂ) * p.2) hrp = normToS3 p hp := by
    intro r hr p hp hrp
    have hnr : ‖(r : ℂ)‖ = r := (Complex.norm_real r).trans (abs_of_pos hr)
    have hrt : Real.sqrt (‖(r : ℂ) * p.1‖ ^ 2 + ‖(r : ℂ) * p.2‖ ^ 2) =
        r * Real.sqrt (‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) := by
      rw [norm_mul, norm_mul, hnr, mul_pow, mul_pow, ← mul_add,
        Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
    apply Subtype.ext; apply Prod.ext
    · simp only [normToS3, hrt, mul_inv]
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
    · simp only [normToS3, hrt, mul_inv]
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
  have hnormToS3_self : ∀ (p : S3), normToS3 p.1 (hS3ne p) = p := by
    intro p
    apply Subtype.ext; apply Prod.ext <;> simp [normToS3, p.2]
  have hcontF : Continuous (fun q : unitInterval × S3 => normToS3 (F q.1 q.2.1) (hFne q.1 q.2)) := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun q : unitInterval × S3 => F q.1 q.2.1) :=
      hFC.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have hrad : Continuous (fun q : unitInterval × S3 =>
        (Real.sqrt (‖(F q.1 q.2.1).1‖ ^ 2 + ‖(F q.1 q.2.1).2‖ ^ 2))⁻¹) := by
      refine Continuous.inv₀ (by fun_prop) (fun q => (hnorm_pos _ (hFne q.1 q.2)).ne')
    exact ((Complex.continuous_ofReal.comp hrad).mul (continuous_fst.comp h1)).prodMk
      ((Complex.continuous_ofReal.comp hrad).mul (continuous_snd.comp h1))
  have hcontG : Continuous (fun q : unitInterval × S3 => normToS3 (G q.1 q.2.1) (hGne q.1 q.2)) := by
    refine Continuous.subtype_mk ?_ _
    have h1 : Continuous (fun q : unitInterval × S3 => G q.1 q.2.1) :=
      hGC.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have hrad : Continuous (fun q : unitInterval × S3 =>
        (Real.sqrt (‖(G q.1 q.2.1).1‖ ^ 2 + ‖(G q.1 q.2.1).2‖ ^ 2))⁻¹) := by
      refine Continuous.inv₀ (by fun_prop) (fun q => (hnorm_pos _ (hGne q.1 q.2)).ne')
    exact ((Complex.continuous_ofReal.comp hrad).mul (continuous_fst.comp h1)).prodMk
      ((Complex.continuous_ofReal.comp hrad).mul (continuous_snd.comp h1))
  refine ⟨fun t => {
    toFun := fun p => normToS3 (F t p.1) (hFne t p)
    invFun := fun p => normToS3 (G t p.1) (hGne t p)
    left_inv := fun p => by
      have hr : 0 < (Real.sqrt (‖(F t p.1).1‖ ^ 2 + ‖(F t p.1).2‖ ^ 2))⁻¹ :=
        inv_pos.mpr (hnorm_pos _ (hFne t p))
      have h1 : G t (normToS3 (F t p.1) (hFne t p)).1 =
          (((Real.sqrt (‖(F t p.1).1‖ ^ 2 + ‖(F t p.1).2‖ ^ 2))⁻¹ : ℝ) * p.1.1,
           ((Real.sqrt (‖(F t p.1).1‖ ^ 2 + ‖(F t p.1).2‖ ^ 2))⁻¹ : ℝ) * p.1.2) := by
        simpa [normToS3, hGF t p.1] using hGhom t _ hr (F t p.1)
      have hne' : (((Real.sqrt (‖(F t p.1).1‖ ^ 2 + ‖(F t p.1).2‖ ^ 2))⁻¹ : ℝ) * p.1.1,
           ((Real.sqrt (‖(F t p.1).1‖ ^ 2 + ‖(F t p.1).2‖ ^ 2))⁻¹ : ℝ) * p.1.2) ≠ 0 := by
        rw [← h1]; exact hGne t _
      calc normToS3 (G t (normToS3 (F t p.1) (hFne t p)).1) _
          = normToS3 _ hne' := by congr 1
        _ = normToS3 p.1 (hS3ne p) := hnormToS3_scale _ hr p.1 (hS3ne p) hne'
        _ = p := hnormToS3_self p
    right_inv := fun p => by
      have hr : 0 < (Real.sqrt (‖(G t p.1).1‖ ^ 2 + ‖(G t p.1).2‖ ^ 2))⁻¹ :=
        inv_pos.mpr (hnorm_pos _ (hGne t p))
      have h1 : F t (normToS3 (G t p.1) (hGne t p)).1 =
          (((Real.sqrt (‖(G t p.1).1‖ ^ 2 + ‖(G t p.1).2‖ ^ 2))⁻¹ : ℝ) * p.1.1,
           ((Real.sqrt (‖(G t p.1).1‖ ^ 2 + ‖(G t p.1).2‖ ^ 2))⁻¹ : ℝ) * p.1.2) := by
        simpa [normToS3, hFG t p.1] using hFhom t _ hr (G t p.1)
      have hne' : (((Real.sqrt (‖(G t p.1).1‖ ^ 2 + ‖(G t p.1).2‖ ^ 2))⁻¹ : ℝ) * p.1.1,
           ((Real.sqrt (‖(G t p.1).1‖ ^ 2 + ‖(G t p.1).2‖ ^ 2))⁻¹ : ℝ) * p.1.2) ≠ 0 := by
        rw [← h1]; exact hFne t _
      calc normToS3 (F t (normToS3 (G t p.1) (hGne t p)).1) _
          = normToS3 _ hne' := by congr 1
        _ = normToS3 p.1 (hS3ne p) := hnormToS3_scale _ hr p.1 (hS3ne p) hne'
        _ = p := hnormToS3_self p
    continuous_toFun := hcontF.comp (continuous_const.prodMk continuous_id)
    continuous_invFun := hcontG.comp (continuous_const.prodMk continuous_id)
  }, hcontF, hcontG, ?_, fun t p hp => rfl⟩
  apply Homeomorph.ext; intro p
  change normToS3 (F 0 p.1) (hFne 0 p) = p
  exact (show normToS3 (F 0 p.1) (hFne 0 p) = normToS3 p.1 (hS3ne p) by
    apply Subtype.ext; simp only [normToS3, hF0]).trans (hnormToS3_self p)

private lemma normToS3_congr {u v : ℂ × ℂ} (h : u = v) (hu : u ≠ 0) (hv : v ≠ 0) :
    normToS3 u hu = normToS3 v hv := by
  subst h; rfl

/-- Family of rotations in `SO(4)` whose member at θ = π sends `(-z⁻¹, 0)` to `(0, z)` for z on the unit circle. -/
private noncomputable def s3Rot (θ : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  let c := Real.cos θ; let s := Real.sin θ
  let x1 := p.1.re; let y1 := p.1.im; let x2 := p.2.re; let y2 := p.2.im
  let e1 := x1 - x2; let e2 := y1 + y2; let e3 := x1 + x2; let e4 := y1 - y2
  let e3' := c * e3 - s * e4; let e4' := s * e3 + c * e4
  (⟨(e1 + e3') / 2, (e2 + e4') / 2⟩, ⟨(e3' - e1) / 2, (e2 - e4') / 2⟩)

private lemma orientedAmbientIsotopic_negInvCircle_unknot
    (hunknot : ∀ z : Circle, unknot z = ⟨(0, z.1), by simp [Circle.norm_coe]⟩) :
    OrientedAmbientIsotopic (fun z : Circle => ⟨(-(z.1)⁻¹, 0), by simp [Circle.norm_coe]⟩) unknot := by
  have hnorm : ∀ θ p, ‖(s3Rot θ p).1‖ ^ 2 + ‖(s3Rot θ p).2‖ ^ 2 = ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 := by
    intro θ p
    simp only [s3Rot, Complex.sq_norm, Complex.normSq_apply]
    have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    nlinarith [sq_nonneg (p.1.re + p.2.re), sq_nonneg (p.1.im - p.2.im)]
  have hcomp : ∀ θ₁ θ₂ p, s3Rot θ₁ (s3Rot θ₂ p) = s3Rot (θ₁ + θ₂) p := by
    intro θ₁ θ₂ p
    apply Prod.ext <;> apply Complex.ext <;>
      simp only [s3Rot, Real.cos_add, Real.sin_add] <;> ring
  have hzero : ∀ p, s3Rot 0 p = p := by
    intro p; apply Prod.ext <;> apply Complex.ext <;> simp only [s3Rot, Real.cos_zero, Real.sin_zero] <;> ring
  have hcont : Continuous (fun q : ℝ × (ℂ × ℂ) => s3Rot q.1 q.2) := by
    have hc1 : Continuous (fun q : ℝ × (ℂ × ℂ) => (s3Rot q.1 q.2).1) :=
      Complex.equivRealProdCLM.symm.continuous.comp (by
        change Continuous fun q : ℝ × (ℂ × ℂ) => ((s3Rot q.1 q.2).1.re, (s3Rot q.1 q.2).1.im)
        simp only [s3Rot]; fun_prop)
    have hc2 : Continuous (fun q : ℝ × (ℂ × ℂ) => (s3Rot q.1 q.2).2) :=
      Complex.equivRealProdCLM.symm.continuous.comp (by
        change Continuous fun q : ℝ × (ℂ × ℂ) => ((s3Rot q.1 q.2).2.re, (s3Rot q.1 q.2).2.im)
        simp only [s3Rot]; fun_prop)
    exact hc1.prodMk hc2
  let H : unitInterval → (S3 ≃ₜ S3) := fun t =>
    { toFun := fun p => ⟨s3Rot (Real.pi * t.1) p.1, (hnorm _ _).trans p.2⟩
      invFun := fun p => ⟨s3Rot (-(Real.pi * t.1)) p.1, (hnorm _ _).trans p.2⟩
      left_inv := fun p => Subtype.ext (by dsimp only; rw [hcomp, neg_add_cancel, hzero])
      right_inv := fun p => Subtype.ext (by dsimp only; rw [hcomp, add_neg_cancel, hzero])
      continuous_toFun := Continuous.subtype_mk (hcont.comp ((continuous_const.mul continuous_const).prodMk continuous_subtype_val)) _
      continuous_invFun := Continuous.subtype_mk (hcont.comp ((continuous_const.mul continuous_const).neg.prodMk continuous_subtype_val)) _ }
  refine ⟨H, Homeomorph.refl Circle,
    Continuous.subtype_mk (hcont.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).prodMk
      (continuous_subtype_val.comp continuous_snd))) _,
    Continuous.subtype_mk (hcont.comp ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).neg.prodMk
      (continuous_subtype_val.comp continuous_snd))) _,
    by apply Homeomorph.ext; intro p; exact Subtype.ext (by simp [H, hzero]),
    isOrientPresCircle_refl, fun z => ?_⟩
  rw [Homeomorph.refl_apply, id_eq, hunknot z]
  have hinv : (z.1)⁻¹ = starRingEnd ℂ z.1 := by
    have hmul : z.1 * starRingEnd ℂ z.1 = 1 := by
      rw [Complex.mul_conj, ← Complex.sq_norm, Circle.norm_coe]; simp
    exact inv_eq_of_mul_eq_one_right hmul
  apply Subtype.ext
  change s3Rot (Real.pi * 1) (-(z.1)⁻¹, 0) = (0, z.1)
  apply Prod.ext <;> apply Complex.ext
  all_goals
    simp only [s3Rot, mul_one, Real.cos_pi, Real.sin_pi, Complex.zero_re, Complex.zero_im,
      Complex.neg_re, Complex.neg_im, hinv, Complex.conj_re, Complex.conj_im]
    ring

/-- The 2-strand negative crossing `σ₁⁻¹` closes to the unknot (explicit 3-step ambient isotopy). -/
lemma orientedAmbientIsotopic_negTwist2_unknot :
    OrientedAmbientIsotopic (closedBraidKnotMap ([(⟨0, Nat.zero_lt_one⟩, false)] : BraidWord 2)) unknot := by
  let K0 := closedBraidKnotMap ([(⟨0, Nat.zero_lt_one⟩, false)] : BraidWord 2)
  have hexp_circleParam : ∀ z : Circle,
      Complex.exp ((2 * Real.pi * circleParam z : ℝ) * Complex.I) = z.1 := by
    intro z
    have hpi := Real.pi_pos
    have hnorm : ‖z.1‖ = 1 := Circle.norm_coe z
    unfold circleParam
    split_ifs with h0
    · have : ((2 * Real.pi * (Complex.arg z.1 / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I =
          (Complex.arg z.1 : ℂ) * Complex.I := by
        congr 1; exact_mod_cast (mul_div_cancel₀ _ (by positivity))
      rw [this]
      simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I z.1
    · have : ((2 * Real.pi * ((Complex.arg z.1 + 2 * Real.pi) / (2 * Real.pi)) : ℝ) : ℂ) * Complex.I =
          (Complex.arg z.1 : ℂ) * Complex.I + 2 * Real.pi * Complex.I := by
        have hdiv : 2 * Real.pi * ((Complex.arg z.1 + 2 * Real.pi) / (2 * Real.pi)) =
            Complex.arg z.1 + 2 * Real.pi := mul_div_cancel₀ _ (by positivity)
        rw [hdiv]; push_cast; ring
      rw [this, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
      simpa [hnorm] using Complex.norm_mul_exp_arg_mul_I z.1
  have hK0 : ∀ z : Circle, K0 z = normToS3 ((1 - (z.1)⁻¹) / 2, z.1 ^ 2) (by
      intro h; have h2 := congrArg Prod.snd h; simp only [Prod.snd_zero] at h2
      exact (pow_ne_zero 2 (Circle.coe_ne_zero z)) h2) := by
    intro z
    have hpi := Real.pi_pos
    have h1 := Complex.neg_pi_lt_arg z.1
    have h2 := Complex.arg_le_pi z.1
    have hzeq := hexp_circleParam z
    have hs0 : 0 ≤ circleParam z := by
      unfold circleParam; split_ifs with h0
      · exact div_nonneg h0 (by positivity)
      · exact div_nonneg (by linarith) (by positivity)
    have hs1 : circleParam z < 1 := by
      unfold circleParam; split_ifs with h0
      · exact (div_lt_one (by positivity)).mpr (by linarith)
      · exact (div_lt_one (by positivity)).mpr (by linarith [not_le.mp h0])
    set s := circleParam z
    set r := ⌊s * 2⌋₊
    set t := s * 2 - r
    have hperm : wordPerm ([(⟨0, Nat.zero_lt_one⟩, false)] : BraidWord 2) = Equiv.swap 0 1 := by
      simp [wordPerm, adjSwap]
    have hfl_cases : r = 0 ∨ r = 1 := by
      have : r < 2 := (Nat.floor_lt (by positivity)).mpr (by push_cast; linarith)
      omega
    have ht0 : 0 ≤ t := sub_nonneg.mpr (Nat.floor_le (by positivity))
    have ht1 : t < 1 := by have := Nat.lt_floor_add_one (s * 2); linarith
    have htfl : ⌊t⌋₊ = 0 := Nat.floor_eq_zero.mpr ht1
    have hζ : strandAt ([(⟨0, Nat.zero_lt_one⟩, false)] : BraidWord 2)
        (((wordPerm ([(⟨0, Nat.zero_lt_one⟩, false)] : BraidWord 2))⁻¹ ^ r) ⟨0, Nat.zero_lt_two⟩) t =
        (1 - (z.1)⁻¹) / 2 := by
      have hexp2 : Complex.exp ((-Real.pi * (s * 2) : ℝ) * Complex.I) = (z.1)⁻¹ := by
        rw [← hzeq, ← Complex.exp_neg]
        congr 1; push_cast; ring
      rcases hfl_cases with hr | hr
      · have hteq : t = s * 2 := by simp [t, hr]
        simp only [strandAt, List.length_singleton, Nat.cast_one, mul_one, htfl, List.take_zero,
          List.foldl_nil, List.getElem?_cons_zero, hr, pow_zero, Equiv.Perm.coe_one, id_eq,
          ↓reduceIte, Bool.false_eq_true, Nat.cast_zero, sub_zero,
          neg_mul, one_mul, zero_add]
        rw [show (-(Real.pi * t) : ℝ) = -Real.pi * (s * 2) by rw [hteq]; ring, hexp2]
        ring
      · have hteq : t = s * 2 - 1 := by simp [t, hr]
        have hpos1 : (((wordPerm ([(⟨0, Nat.zero_lt_one⟩, false)] : BraidWord 2))⁻¹ ^ 1) ⟨0, Nat.zero_lt_two⟩) = 1 := by
          rw [pow_one, hperm, Equiv.swap_inv]
          exact Equiv.swap_apply_left (0 : Fin 2) 1
        simp only [strandAt, List.length_singleton, Nat.cast_one, mul_one, htfl, List.take_zero,
          List.foldl_nil, List.getElem?_cons_zero, hr, hpos1, Fin.val_one, one_ne_zero,
          ↓reduceIte, Bool.false_eq_true, Nat.cast_zero, sub_zero,
          neg_mul, one_mul, zero_add]
        have hexp_shift : Complex.exp ((-(Real.pi * t) : ℝ) * Complex.I) = -(z.1)⁻¹ := by
          rw [show ((-(Real.pi * t) : ℝ) : ℂ) * Complex.I =
              ((-Real.pi * (s * 2) : ℝ) : ℂ) * Complex.I + Real.pi * Complex.I by rw [hteq]; push_cast; ring,
            Complex.exp_add, hexp2, Complex.exp_pi_mul_I]
          ring
        rw [hexp_shift]; ring
    have hexp_t : Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) = z.1 ^ 2 := by
      have hsq : z.1 ^ 2 = Complex.exp ((2 * Real.pi * (s * 2) : ℝ) * Complex.I) := by
        rw [← hzeq, sq, ← Complex.exp_add]; congr 1; push_cast; ring
      rw [hsq]
      have : ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi * (s * 2) : ℝ) : ℂ) * Complex.I - (r : ℂ) * (2 * Real.pi * Complex.I) := by
        dsimp [t]; push_cast; ring
      rw [this, Complex.exp_sub, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow, div_one]
    have hnormz2 : ‖z.1 ^ 2‖ = 1 := by rw [norm_pow, Circle.norm_coe, one_pow]
    simp only [K0, closedBraidKnotMap, Nat.zero_lt_two, ↓reduceDIte, Nat.cast_ofNat]
    have hr_def : ⌊circleParam z * 2⌋₊ = r := rfl
    have ht_def : circleParam z * 2 - (r : ℝ) = t := rfl
    rw [hr_def, ht_def, hζ]
    apply Subtype.ext; apply Prod.ext
    · simp [toS3, normToS3, hnormz2]
    · simp only [toS3, normToS3, hnormz2, one_pow]; rw [hexp_t]
  have hunknot : ∀ z : Circle, unknot z = ⟨(0, z.1), by simp [Circle.norm_coe]⟩ := by
    intro z
    have hpi := Real.pi_pos
    have h1 := Complex.neg_pi_lt_arg z.1
    have h2 := Complex.arg_le_pi z.1
    have hs1 : circleParam z < 1 := by
      unfold circleParam; split_ifs with h0
      · exact (div_lt_one (by positivity)).mpr (by linarith)
      · exact (div_lt_one (by positivity)).mpr (by linarith [not_le.mp h0])
    have hfl : ⌊circleParam z⌋₊ = 0 := Nat.floor_eq_zero.mpr hs1
    apply Subtype.ext; apply Prod.ext
    · simp [unknot, closedBraidKnotMap, toS3, strandAt]
    · dsimp [unknot, closedBraidKnotMap]
      simp only [Nat.zero_lt_one, ↓reduceDIte, Nat.cast_one, mul_one, hfl, Nat.cast_zero, sub_zero,
        toS3, strandAt, List.length_nil, mul_zero, Nat.floor_zero, List.take_zero, List.foldl_nil,
        List.getElem?_nil, pow_zero, Equiv.Perm.coe_one, id_eq, Fin.val_zero,
        norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow, zero_add, Real.sqrt_one, inv_one, Complex.ofReal_one, one_mul]
      exact hexp_circleParam z
  let K1 : Circle → S3 := fun z => normToS3 (-(z.1)⁻¹ / 2, z.1 ^ 2) (by
    intro h; have h2 := congrArg Prod.snd h; simp only [Prod.snd_zero] at h2
    exact (pow_ne_zero 2 (Circle.coe_ne_zero z)) h2)
  have h01 : OrientedAmbientIsotopic K0 K1 := by
    let F : unitInterval → ℂ × ℂ → ℂ × ℂ := fun t p => (p.1 - ((t.1 / 2 * ‖p.2‖ : ℝ) : ℂ), p.2)
    let G : unitInterval → ℂ × ℂ → ℂ × ℂ := fun t p => (p.1 + ((t.1 / 2 * ‖p.2‖ : ℝ) : ℂ), p.2)
    rcases isotopy_of_posHomog_family F G (by fun_prop) (by fun_prop)
      (fun p => by simp [F]) (fun t p => by simp [F, G]) (fun t p => by simp [F, G])
      (fun t r hr p => by
        apply Prod.ext
        · have hnr : ‖(r : ℂ)‖ = r := (Complex.norm_real r).trans (abs_of_pos hr)
          simp only [F, norm_mul, hnr]; push_cast; ring
        · rfl)
      (fun t r hr p => by
        apply Prod.ext
        · have hnr : ‖(r : ℂ)‖ = r := (Complex.norm_real r).trans (abs_of_pos hr)
          simp only [G, norm_mul, hnr]; push_cast; ring
        · rfl)
      (fun t p h => by
        have h2 : p.2 = 0 := congrArg Prod.snd h
        have h1 : p.1 = 0 := by have := congrArg Prod.fst h; simp [F, h2] at this; exact this
        exact Prod.ext h1 h2)
      (fun t p h => by
        have h2 : p.2 = 0 := congrArg Prod.snd h
        have h1 : p.1 = 0 := by have := congrArg Prod.fst h; simp [G, h2] at this; exact this
        exact Prod.ext h1 h2) with ⟨H, hC, hCi, h0, h1⟩
    refine ⟨H, Homeomorph.refl Circle, hC, hCi, h0, isOrientPresCircle_refl, fun z => ?_⟩
    rw [hK0 z]
    have hnormz2 : ‖z.1 ^ 2‖ = 1 := by rw [norm_pow, Circle.norm_coe, one_pow]
    set p0 : ℂ × ℂ := ((1 - (z.1)⁻¹) / 2, z.1 ^ 2)
    have hp0 : p0 ≠ 0 := by
      intro h; have := congrArg Prod.snd h; simp only [Prod.snd_zero] at this
      exact (pow_ne_zero 2 (Circle.coe_ne_zero z)) this
    set r : ℝ := (Real.sqrt (‖p0.1‖ ^ 2 + ‖p0.2‖ ^ 2))⁻¹
    have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr (by rw [show p0.2 = z.1 ^ 2 from rfl, hnormz2]; positivity))
    have hnr : ‖(r : ℂ)‖ = r := (Complex.norm_real r).trans (abs_of_pos hr)
    have hscale_eval : (normToS3 p0 hp0).1 = ((r : ℂ) * p0.1, (r : ℂ) * p0.2) := rfl
    have hF1 : F 1 (normToS3 p0 hp0).1 = ((r : ℂ) * (-(z.1)⁻¹ / 2), (r : ℂ) * z.1 ^ 2) := by
      rw [hscale_eval]
      apply Prod.ext
      · simp only [F, p0, norm_mul, hnr, hnormz2, Set.Icc.coe_one, mul_one]
        push_cast; ring
      · rfl
    have hne1 : F 1 (normToS3 p0 hp0).1 ≠ 0 := by
      rw [hF1]; intro h; have := congrArg Prod.snd h; simp only [Prod.snd_zero] at this
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (pow_ne_zero 2 (Circle.coe_ne_zero z)) this
    rw [h1 1 (normToS3 p0 hp0) hne1]
    have hne2 : ((r : ℂ) * (-(z.1)⁻¹ / 2), (r : ℂ) * z.1 ^ 2) ≠ 0 := hF1 ▸ hne1
    have hscale : ∀ (u : ℂ × ℂ) (hu : u ≠ 0) (hru : ((r : ℂ) * u.1, (r : ℂ) * u.2) ≠ 0),
        normToS3 ((r : ℂ) * u.1, (r : ℂ) * u.2) hru = normToS3 u hu := by
      intro u hu hru
      have hrt : Real.sqrt (‖(r : ℂ) * u.1‖ ^ 2 + ‖(r : ℂ) * u.2‖ ^ 2) =
          r * Real.sqrt (‖u.1‖ ^ 2 + ‖u.2‖ ^ 2) := by
        rw [norm_mul, norm_mul, hnr, mul_pow, mul_pow, ← mul_add,
          Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
      apply Subtype.ext; apply Prod.ext
      · simp only [normToS3, hrt, mul_inv]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
      · simp only [normToS3, hrt, mul_inv]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
    simp only [Homeomorph.refl_apply, id_eq]
    exact (normToS3_congr hF1 hne1 hne2).trans (hscale (-(z.1)⁻¹ / 2, z.1 ^ 2) _ hne2)
  let K2 : Circle → S3 := fun z => ⟨(-(z.1)⁻¹, 0), by simp [Circle.norm_coe]⟩
  have h12 : OrientedAmbientIsotopic K1 K2 := by
    let φ : ℂ → ℂ := fun w => if w = 0 then 0 else (starRingEnd ℂ w) ^ 2 / (‖w‖ : ℂ)
    have hφCont : Continuous φ := by
      rw [continuous_iff_continuousAt]
      intro w
      by_cases hw : w = 0
      · subst hw
        rw [ContinuousAt, Metric.tendsto_nhds]
        intro ε hε
        filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hε] with u hu
        rw [Metric.mem_ball, dist_zero_right] at hu
        simp only [φ, ↓reduceIte, dist_zero_right]
        by_cases hu0 : u = 0
        · simp [hu0, hε]
        · rw [if_neg hu0, norm_div, norm_pow, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (norm_pos_iff.mpr hu0), sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hu0)]
          exact hu
      · have hne : ∀ᶠ u in nhds w, u ≠ 0 := isOpen_ne.mem_nhds hw
        refine ContinuousAt.congr ?_ (hne.mono fun u hu => (if_neg hu).symm)
        refine ContinuousAt.div ?_ ?_ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw))
        · exact (Complex.continuous_conj.pow 2).continuousAt
        · exact (Complex.continuous_ofReal.comp continuous_norm).continuousAt
    let F : unitInterval → ℂ × ℂ → ℂ × ℂ := fun t p => (p.1, p.2 - (2 * t.1 : ℝ) * φ p.1)
    let G : unitInterval → ℂ × ℂ → ℂ × ℂ := fun t p => (p.1, p.2 + (2 * t.1 : ℝ) * φ p.1)
    have hφhom : ∀ (r : ℝ), 0 < r → ∀ w : ℂ, φ (r * w) = r * φ w := by
      intro r hr w
      by_cases hw : w = 0
      · simp [φ, hw]
      · have hrw : (r : ℂ) * w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hw
        have hnr : ‖(r : ℂ)‖ = r := (Complex.norm_real r).trans (abs_of_pos hr)
        simp only [φ, hw, hrw, ↓reduceIte, map_mul, Complex.conj_ofReal, mul_pow, norm_mul, hnr]
        push_cast
        field_simp [Complex.ofReal_ne_zero.mpr hr.ne', Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)]
    rcases isotopy_of_posHomog_family F G
      (continuous_fst.comp continuous_snd |>.prodMk
        ((continuous_snd.comp continuous_snd).sub
          ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul
            (hφCont.comp (continuous_fst.comp continuous_snd)))))
      (continuous_fst.comp continuous_snd |>.prodMk
        ((continuous_snd.comp continuous_snd).add
          ((Complex.continuous_ofReal.comp (continuous_const.mul (continuous_subtype_val.comp continuous_fst))).mul
            (hφCont.comp (continuous_fst.comp continuous_snd)))))
      (fun p => by simp [F]) (fun t p => by simp [F, G]) (fun t p => by simp [F, G])
      (fun t r hr p => Prod.ext rfl (by simp only [F, hφhom r hr]; ring))
      (fun t r hr p => Prod.ext rfl (by simp only [G, hφhom r hr]; ring))
      (fun t p h => by
        have h1 : p.1 = 0 := congrArg Prod.fst h
        have h2 : p.2 = 0 := by have := congrArg Prod.snd h; simp [F, φ, h1] at this; exact this
        exact Prod.ext h1 h2)
      (fun t p h => by
        have h1 : p.1 = 0 := congrArg Prod.fst h
        have h2 : p.2 = 0 := by have := congrArg Prod.snd h; simp [G, φ, h1] at this; exact this
        exact Prod.ext h1 h2) with ⟨H, hC, hCi, h0, h1⟩
    refine ⟨H, Homeomorph.refl Circle, hC, hCi, h0, isOrientPresCircle_refl, fun z => ?_⟩
    have hnorm1 : ‖-(z.1)⁻¹ / 2‖ = 1 / 2 := by
      rw [norm_div, norm_neg, norm_inv, Circle.norm_coe, inv_one]; norm_num
    have hconj : starRingEnd ℂ (-(z.1)⁻¹ / 2) = -z.1 / 2 := by
      have hinv : (z.1)⁻¹ = starRingEnd ℂ z.1 := by
        have hmul : z.1 * starRingEnd ℂ z.1 = 1 := by
          rw [Complex.mul_conj, ← Complex.sq_norm, Circle.norm_coe]; simp
        exact inv_eq_of_mul_eq_one_right hmul
      have hci : starRingEnd ℂ (z.1)⁻¹ = z.1 := by rw [hinv]; exact Complex.conj_conj z.1
      rw [map_div₀, map_neg, hci, map_ofNat]
    have hφval : φ (-(z.1)⁻¹ / 2) = z.1 ^ 2 / 2 := by
      have hne : -(z.1)⁻¹ / 2 ≠ 0 := by
        intro h; rw [h, norm_zero] at hnorm1; norm_num at hnorm1
      simp only [φ, hne, ↓reduceIte, hconj, hnorm1]
      push_cast; ring
    set p1 : ℂ × ℂ := (-(z.1)⁻¹ / 2, z.1 ^ 2)
    set r : ℝ := (Real.sqrt (‖p1.1‖ ^ 2 + ‖p1.2‖ ^ 2))⁻¹
    have hr : 0 < r := inv_pos.mpr (Real.sqrt_pos.mpr (by rw [show p1.2 = z.1 ^ 2 from rfl, norm_pow, Circle.norm_coe]; positivity))
    have hK1_eval : (K1 z).1 = ((r : ℂ) * p1.1, (r : ℂ) * p1.2) := rfl
    have hF1 : F 1 (K1 z).1 = (((r / 2 : ℝ) : ℂ) * (-(z.1)⁻¹), 0) := by
      rw [hK1_eval]
      apply Prod.ext
      · simp only [F, p1]; push_cast; ring
      · simp only [F, p1, Set.Icc.coe_one, mul_one, hφhom r hr, hφval]; push_cast; ring
    have hne1 : F 1 (K1 z).1 ≠ 0 := by
      rw [hF1]; intro h; have := congrArg Prod.fst h; simp only [Prod.fst_zero] at this
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
        (neg_ne_zero.mpr (inv_ne_zero (Circle.coe_ne_zero z))) this
    rw [h1 1 (K1 z) hne1]
    have hne2 : (((r / 2 : ℝ) : ℂ) * (-(z.1)⁻¹), (0 : ℂ)) ≠ 0 := hF1 ▸ hne1
    rw [normToS3_congr hF1 hne1 hne2]
    have hnr2 : ‖((r / 2 : ℝ) : ℂ)‖ = r / 2 := (Complex.norm_real _).trans (abs_of_pos (by positivity))
    simp only [Homeomorph.refl_apply, id_eq]
    apply Subtype.ext; apply Prod.ext
    · simp only [normToS3, K2, norm_zero, sq, mul_zero, add_zero, norm_mul, hnr2,
        norm_neg, norm_inv, Circle.norm_coe, inv_one, mul_one,
        Real.sqrt_mul_self (show 0 ≤ r / 2 by positivity)]
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr.ne']
    · simp only [normToS3, K2, mul_zero]
  have h23 : OrientedAmbientIsotopic K2 unknot := by
    have hK2_unk := orientedAmbientIsotopic_negInvCircle_unknot hunknot
    exact hK2_unk
  exact orientedAmbientIsotopic_trans (orientedAmbientIsotopic_trans h01 h12) h23

/-- In `B₄`, the special word `σ₁⁻¹ σ₂ σ₃` closes to the unknot. -/
lemma orientedAmbientIsotopic_unknot_special4 (hMarkov : MarkovBraidStabilization) :
    OrientedAmbientIsotopic unknot
      (closedBraidKnotMap ([(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, true)] : BraidWord 4)) := by
  have h2 := orientedAmbientIsotopic_symm orientedAmbientIsotopic_negTwist2_unknot
  have hcyc2 : IsSingleCycle (wordPerm ([(⟨0, Nat.zero_lt_one⟩, false)] : BraidWord 2)) := by
    refine ⟨by decide, fun i j => ?_⟩
    fin_cases i <;> fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, rfl⟩
  have h3 := hMarkov 2 (by decide) [(⟨0, Nat.zero_lt_one⟩, false)] hcyc2
  have hcyc3 : IsSingleCycle (wordPerm ([(⟨0, by decide⟩, false), (⟨1, by decide⟩, true)] : BraidWord 3)) := by
    refine ⟨by decide, fun i j => ?_⟩
    fin_cases i <;> fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨0, rfl⟩
  have h4 := hMarkov 3 (by decide) [(⟨0, by decide⟩, false), (⟨1, by decide⟩, true)] hcyc3
  exact orientedAmbientIsotopic_trans (orientedAmbientIsotopic_trans h2 h3) h4

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid
