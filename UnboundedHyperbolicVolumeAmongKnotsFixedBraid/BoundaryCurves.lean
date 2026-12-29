/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.MappingClass
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Circles, isotopies and distances for Lemma 2.9

1. Which punctures a circle encloses (`curveEncloses`), for preimages of Euclidean circles under
   homeomorphisms of `ℂ`, and at most two common points of two circles with different centres.
2. `arcBoundaryCurves` moves with `ModGroup n`.
3. Distances in `CurveGraph n` from intersection numbers.
4. An isotopy fixes the punctures, and so keeps which punctures a curve encloses and which punctures are joined
   off an arc.
-/

@[expose] public section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid

open scoped Classical Filter Topology

/-! ## 1. Pullback circles, `curveEncloses`, and two-circle intersection -/

/-- Pullback of the Euclidean circle `c + r * S¹` by a homeomorphism `Φ : ℂ ≃ₜ ℂ`. -/
noncomputable def pullbackCircle {n : ℕ} (Φ : ℂ ≃ₜ ℂ) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hAvoid : ∀ j : Fin n, ‖Φ (j.val : ℂ) - c‖ ≠ r) : Circle → PuncturedSphere n :=
  fun z => ⟨Φ.symm (c + (r : ℂ) * z.1), fun j h => hAvoid j (by
    have h1 := congrArg Φ h
    rw [Φ.apply_symm_apply] at h1
    rw [← h1, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, Circle.norm_coe, mul_one])⟩

lemma range_pullbackCircle_val {n : ℕ} (Φ : ℂ ≃ₜ ℂ) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hAvoid : ∀ j : Fin n, ‖Φ (j.val : ℂ) - c‖ ≠ r) :
    Set.range (fun z => (pullbackCircle Φ c r hr hAvoid z).1) = {w : ℂ | ‖Φ w - c‖ = r} := by
  ext w
  simp only [Set.mem_range, pullbackCircle, Set.mem_setOf_eq]
  constructor
  · rintro ⟨z, rfl⟩
    rw [Φ.apply_symm_apply, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hr, Circle.norm_coe, mul_one]
  · intro hw
    let u : ℂ := ((r⁻¹ : ℝ) : ℂ) * (Φ w - c)
    have hu : ‖u‖ = 1 := by
      simp only [u, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), hw,
        inv_mul_cancel₀ hr.ne']
    refine ⟨⟨u, mem_sphere_zero_iff_norm.mpr hu⟩, ?_⟩
    apply Φ.injective
    rw [Φ.apply_symm_apply]
    simp only [u, ← mul_assoc]
    have hc : ((r : ℂ) * ((r⁻¹ : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne', Complex.ofReal_one]
    rw [hc, one_mul, add_sub_cancel]

lemma pullbackCircle_isEmbedding {n : ℕ} (Φ : ℂ ≃ₜ ℂ) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hAvoid : ∀ j : Fin n, ‖Φ (j.val : ℂ) - c‖ ≠ r) :
    Topology.IsEmbedding (pullbackCircle Φ c r hr hAvoid) := by
  have hcont : Continuous (pullbackCircle Φ c r hr hAvoid) :=
    Continuous.subtype_mk (Φ.symm.continuous.comp
      (continuous_const.add (continuous_const.mul continuous_subtype_val))) _
  have hinj : Function.Injective (pullbackCircle Φ c r hr hAvoid) := fun z₁ z₂ h => by
    have h1 := congrArg (fun p : PuncturedSphere n => Φ p.1) h
    simp only [pullbackCircle, Φ.apply_symm_apply] at h1
    have h2 : (r : ℂ) * z₁.1 = (r : ℂ) * z₂.1 := add_left_cancel h1
    have h3 : z₁.1 = z₂.1 := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') h2
    exact Subtype.ext h3
  exact (hcont.isClosedEmbedding hinj).isEmbedding

lemma pullbackCircle_encloses_iff {n : ℕ} (Φ : ℂ ≃ₜ ℂ) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hAvoid : ∀ j : Fin n, ‖Φ (j.val : ℂ) - c‖ ≠ r) (j : Fin n) :
    curveEncloses (pullbackCircle Φ c r hr hAvoid) j ↔ ‖Φ (j.val : ℂ) - c‖ < r := by
  have hrange := range_pullbackCircle_val Φ c r hr hAvoid
  have hprop_fwd : ∀ R : ℝ, ∃ R' : ℝ, ∀ w : ℂ, R' < ‖w‖ → R < ‖Φ w‖ := fun R => by
    rcases ((isCompact_closedBall (0 : ℂ) R).image Φ.symm.continuous).isBounded.subset_closedBall 0 with ⟨R', hR'⟩
    refine ⟨R', fun w hw => ?_⟩; by_contra hle; push Not at hle
    have := hR' ⟨Φ w, by simpa [Metric.mem_closedBall] using hle, Φ.symm_apply_apply w⟩
    simp [Metric.mem_closedBall] at this; linarith
  have hprop_bwd : ∀ R : ℝ, ∃ R' : ℝ, ∀ w : ℂ, R' < ‖w‖ → R < ‖Φ.symm w‖ := fun R => by
    rcases ((isCompact_closedBall (0 : ℂ) R).image Φ.continuous).isBounded.subset_closedBall 0 with ⟨R', hR'⟩
    refine ⟨R', fun w hw => ?_⟩; by_contra hle; push Not at hle
    have := hR' ⟨Φ.symm w, by simpa [Metric.mem_closedBall] using hle, Φ.apply_symm_apply w⟩
    simp [Metric.mem_closedBall] at this; linarith
  constructor
  · intro hEnc
    by_contra hge
    have hgt : r < ‖Φ (j.val : ℂ) - c‖ := lt_of_le_of_ne (not_lt.mp hge) (hAvoid j).symm
    rcases hprop_fwd (‖c‖ + r + 1) with ⟨R, hR⟩
    have hj : (j.val : ℂ) ∉ Set.range (fun z => (pullbackCircle Φ c r hr hAvoid z).1) := by
      rw [hrange]; exact hAvoid j
    rcases hEnc hj R with ⟨w, hw, hnot⟩
    have hΦw_gt : r < ‖Φ w - c‖ := by
      have h1 : ‖c‖ + r + 1 < ‖Φ w‖ := hR w hw
      have h2 := norm_sub_norm_le (Φ w) c
      linarith
    have hw_not : w ∉ Set.range (fun z => (pullbackCircle Φ c r hr hAvoid z).1) := by
      rw [hrange]; exact hΦw_gt.ne'
    apply hnot hw_not
    -- Join Φ(j) to Φ(w) inside {u : ℂ | r < ‖u - c‖} using radial-out + circular arc + radial-in.
    let M : ℝ := max ‖Φ (j.val : ℂ) - c‖ ‖Φ w - c‖ + 1
    have hMgt : r < M := lt_of_lt_of_le hgt (le_trans (le_max_left _ _) (by linarith))
    let u₁ : ℂ := Φ (j.val : ℂ) - c
    let u₂ : ℂ := Φ w - c
    have hu₁ : 0 < ‖u₁‖ := hr.trans hgt
    have hu₂ : 0 < ‖u₂‖ := hr.trans hΦw_gt
    -- For r < ‖p - c‖ ≤ M and q = c + (M / ‖p - c‖) * (p - c), join Φ.symm p to Φ.symm q in {z | r < ‖Φ z - c‖}.
    let extU := {z : ℂ // z ∉ Set.range (fun t => (pullbackCircle Φ c r hr hAvoid t).1)}
    have hrad : ∀ (p : ℂ) (hp : r < ‖p - c‖) (hM : ‖p - c‖ ≤ M),
        let q : ℂ := c + ((M / ‖p - c‖ : ℝ) : ℂ) * (p - c)
        have hq : r < ‖q - c‖ := by
          simp only [q, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs]
          rw [abs_of_pos (div_pos (hr.trans (lt_of_lt_of_le hp hM)) (hr.trans hp)),
            div_mul_cancel₀ _ (hr.trans hp).ne']
          exact lt_of_lt_of_le hp hM
        JoinedIn Set.univ (⟨Φ.symm p, by rw [hrange]; simpa [Φ.apply_symm_apply] using hp.ne'⟩ : extU)
          ⟨Φ.symm q, by rw [hrange]; simpa [Φ.apply_symm_apply] using hq.ne'⟩ := by
      intro p hp hM q hq
      let γ : unitInterval → ℂ := fun t => c + (((1 - t.1) + t.1 * (M / ‖p - c‖) : ℝ) : ℂ) * (p - c)
      have hγ_gt : ∀ t : unitInterval, r < ‖γ t - c‖ := fun t => by
        have hp0 : 0 < ‖p - c‖ := hr.trans hp
        have hsc : 1 ≤ (1 - t.1) + t.1 * (M / ‖p - c‖) := by
          have : 1 ≤ M / ‖p - c‖ := (one_le_div hp0).mpr hM
          nlinarith [t.2.1, t.2.2]
        simp only [γ, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (lt_of_lt_of_le zero_lt_one hsc)]
        nlinarith
      refine ⟨{ toFun := fun t => ⟨Φ.symm (γ t), by rw [hrange]; simpa [Φ.apply_symm_apply] using (hγ_gt t).ne'⟩
                continuous_toFun := continuous_induced_rng.mpr (Φ.symm.continuous.comp
                  (continuous_const.add ((Complex.continuous_ofReal.comp
                    ((continuous_const.sub continuous_subtype_val).add
                      (continuous_subtype_val.mul continuous_const))).mul continuous_const)))
                source' := Subtype.ext (by simp [γ])
                target' := Subtype.ext (by simp [γ, q]) }, fun _ => trivial⟩
    -- Join two points c + M e^{i θ₁} and c + M e^{i θ₂} on the circle of radius M > r
    let q₁ : ℂ := c + ((M / ‖u₁‖ : ℝ) : ℂ) * u₁
    let q₂ : ℂ := c + ((M / ‖u₂‖ : ℝ) : ℂ) * u₂
    have hq₁ : r < ‖q₁ - c‖ := by
      simp only [q₁, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos (hr.trans hMgt) hu₁), div_mul_cancel₀ _ hu₁.ne']; exact hMgt
    have hq₂ : r < ‖q₂ - c‖ := by
      simp only [q₂, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos (hr.trans hMgt) hu₂), div_mul_cancel₀ _ hu₂.ne']; exact hMgt
    have hj1 := hrad (Φ (j.val : ℂ)) hgt (by dsimp [M]; linarith [le_max_left ‖Φ (j.val : ℂ) - c‖ ‖Φ w - c‖])
    have hj2 := hrad (Φ w) hΦw_gt (by dsimp [M]; linarith [le_max_right ‖Φ (j.val : ℂ) - c‖ ‖Φ w - c‖])
    have hMpos : 0 < M := hr.trans hMgt
    have hnorm_q1 : ‖q₁ - c‖ = M := by
      simp only [q₁, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos hMpos hu₁), div_mul_cancel₀ _ hu₁.ne']
    have hnorm_q2 : ‖q₂ - c‖ = M := by
      simp only [q₂, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (div_pos hMpos hu₂), div_mul_cancel₀ _ hu₂.ne']
    have harc : JoinedIn Set.univ
        (⟨Φ.symm q₁, by rw [hrange]; simpa [Φ.apply_symm_apply] using hq₁.ne'⟩ : extU)
        ⟨Φ.symm q₂, by rw [hrange]; simpa [Φ.apply_symm_apply] using hq₂.ne'⟩ := by
      let θ₁ := Complex.arg (q₁ - c)
      let θ₂ := Complex.arg (q₂ - c)
      let γ : unitInterval → ℂ := fun t => c + (M : ℂ) * Complex.exp ((((1 - t.1) * θ₁ + t.1 * θ₂ : ℝ)) * Complex.I)
      have hγ_gt : ∀ t : unitInterval, r < ‖γ t - c‖ := fun t => by
        simp only [γ, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (hr.trans hMgt), Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hMgt
      refine ⟨{ toFun := fun t => ⟨Φ.symm (γ t), by rw [hrange]; simpa [Φ.apply_symm_apply] using (hγ_gt t).ne'⟩
                continuous_toFun := continuous_induced_rng.mpr (Φ.symm.continuous.comp
                  (continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
                    ((Complex.continuous_ofReal.comp
                      (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
                        (continuous_subtype_val.mul continuous_const))).mul continuous_const)))))
                source' := Subtype.ext (congrArg Φ.symm (by
                  simp only [γ, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
                  rw [← hnorm_q1, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]))
                target' := Subtype.ext (congrArg Φ.symm (by
                  simp only [γ, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
                  rw [← hnorm_q2, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel])) }, fun _ => trivial⟩
    have hpt1 : (⟨Φ.symm (Φ (j.val : ℂ)), by rw [hrange]; simpa [Φ.apply_symm_apply] using hgt.ne'⟩ : extU) =
        ⟨(j.val : ℂ), hj⟩ := Subtype.ext (Φ.symm_apply_apply _)
    have hpt2 : (⟨Φ.symm (Φ w), by rw [hrange]; simpa [Φ.apply_symm_apply] using hΦw_gt.ne'⟩ : extU) =
        ⟨w, hw_not⟩ := Subtype.ext (Φ.symm_apply_apply _)
    have hJ := (hj1.trans harc).trans hj2.symm
    rwa [hpt1, hpt2] at hJ
  · intro hlt hj R
    rcases hprop_bwd R with ⟨R', hR'⟩
    let w₀ : ℂ := c + ((max (R' + ‖c‖ + 1) (r + 1) : ℝ) : ℂ)
    have hw₀_norm : R' < ‖w₀‖ := by
      have h1 : ‖w₀‖ ≥ ‖((max (R' + ‖c‖ + 1) (r + 1) : ℝ) : ℂ)‖ - ‖c‖ := by
        have := norm_sub_le w₀ c; simp [w₀] at this ⊢; linarith
      have h2 : 0 ≤ max (R' + ‖c‖ + 1) (r + 1) := le_trans (by linarith) (le_max_right _ _)
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h2] at h1
      linarith [le_max_left (R' + ‖c‖ + 1) (r + 1)]
    have hw₀_gt : r < ‖w₀ - c‖ := by
      have h2 : 0 ≤ max (R' + ‖c‖ + 1) (r + 1) := le_trans (by linarith) (le_max_right _ _)
      simp only [w₀, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h2]
      linarith [le_max_right (R' + ‖c‖ + 1) (r + 1)]
    refine ⟨Φ.symm w₀, hR' w₀ hw₀_norm, fun hw hjoin => ?_⟩
    rcases hjoin with ⟨p, _⟩
    let f : ℝ → ℝ := fun t => ‖Φ (p (Set.projIcc (0 : ℝ) 1 zero_le_one t)).1 - c‖
    have hf_cont : ContinuousOn f (Set.Icc 0 1) :=
      (((Φ.continuous.comp (continuous_subtype_val.comp p.continuous)).sub continuous_const).norm.comp
        continuous_projIcc).continuousOn
    have hf0 : f 0 = ‖Φ (j.val : ℂ) - c‖ := by
      have h0 : Set.projIcc (0 : ℝ) 1 zero_le_one (0 : ℝ) = 0 := Set.projIcc_left zero_le_one
      simp [f, h0]
    have hf1 : f 1 = ‖w₀ - c‖ := by
      have h1 : Set.projIcc (0 : ℝ) 1 zero_le_one (1 : ℝ) = 1 := Set.projIcc_right zero_le_one
      simp [f, h1, Φ.apply_symm_apply]
    have hr_mem : r ∈ Set.Icc (f 0) (f 1) := ⟨by rw [hf0]; exact hlt.le, by rw [hf1]; exact hw₀_gt.le⟩
    rcases intermediate_value_Icc zero_le_one hf_cont hr_mem with ⟨t, ht, hft⟩
    have hmem : (p (Set.projIcc (0 : ℝ) 1 zero_le_one t)).1 ∈ {w : ℂ | ‖Φ w - c‖ = r} := hft
    rw [← range_pullbackCircle_val Φ c r hr hAvoid] at hmem
    exact (p (Set.projIcc (0 : ℝ) 1 zero_le_one t)).2 hmem

/-- Two non-concentric circles in `ℂ` intersect in at most 2 points. -/
lemma card_inter_two_circles_le_two (c₁ c₂ : ℂ) (r₁ r₂ : ℝ) (hne : c₁ ≠ c₂) :
    ({w : ℂ | ‖w - c₁‖ = r₁} ∩ {w : ℂ | ‖w - c₂‖ = r₂}).Finite ∧
    Nat.card ({w : ℂ | ‖w - c₁‖ = r₁} ∩ {w : ℂ | ‖w - c₂‖ = r₂} : Set ℂ) ≤ 2 := by
  let d : ℝ := ‖c₂ - c₁‖
  have hd : 0 < d := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  let u : ℂ := (c₂ - c₁) / (d : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    dsimp only [u]
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd, div_self hd.ne']
  have hu_ne : u ≠ 0 := fun h => by rw [h, norm_zero] at hu_norm; norm_num at hu_norm
  let a : ℝ := (r₁ ^ 2 - r₂ ^ 2 + d ^ 2) / (2 * d)
  let b : ℝ := Real.sqrt (max (r₁ ^ 2 - a ^ 2) 0)
  let p₁ : ℂ := c₁ + u * ((a : ℂ) + Complex.I * (b : ℂ))
  let p₂ : ℂ := c₁ + u * ((a : ℂ) - Complex.I * (b : ℂ))
  have hsub : {w : ℂ | ‖w - c₁‖ = r₁} ∩ {w : ℂ | ‖w - c₂‖ = r₂} ⊆ ({p₁, p₂} : Set ℂ) := by
    rintro w ⟨h1, h2⟩
    change ‖w - c₁‖ = r₁ at h1
    change ‖w - c₂‖ = r₂ at h2
    let z : ℂ := (w - c₁) / u
    have hw_eq : w = c₁ + u * z := by simp [z, mul_div_cancel₀ _ hu_ne]
    have hz1 : z.re ^ 2 + z.im ^ 2 = r₁ ^ 2 := by
      have h : ‖z‖ = r₁ := by dsimp only [z]; rw [norm_div, h1, hu_norm, div_one]
      have := congrArg (· ^ 2) h
      simpa [Complex.sq_norm, Complex.normSq_apply, ← pow_two] using this
    have hz2 : (z.re - d) ^ 2 + z.im ^ 2 = r₂ ^ 2 := by
      have hdiff : w - c₂ = u * (z - (d : ℂ)) := by
        have hu_d : u * (d : ℂ) = c₂ - c₁ := div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hd.ne')
        rw [hw_eq, mul_sub, hu_d]; ring
      have h : ‖z - (d : ℂ)‖ = r₂ := by
        rw [hdiff, norm_mul, hu_norm, one_mul] at h2; exact h2
      have := congrArg (· ^ 2) h
      simpa [Complex.sq_norm, Complex.normSq_apply, ← pow_two, Complex.sub_re, Complex.sub_im,
        Complex.ofReal_re, Complex.ofReal_im] using this
    have hre : z.re = a := by
      have : 2 * d * z.re = r₁ ^ 2 - r₂ ^ 2 + d ^ 2 := by linarith
      dsimp [a]; rw [eq_div_iff (by positivity : 2 * d ≠ 0)]; linarith
    have him_sq : z.im ^ 2 = b ^ 2 := by
      have hnn : 0 ≤ r₁ ^ 2 - a ^ 2 := by rw [← hre]; nlinarith [sq_nonneg z.im]
      rw [show b ^ 2 = max (r₁ ^ 2 - a ^ 2) 0 from Real.sq_sqrt (le_max_right _ _), max_eq_left hnn, ← hre]
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
    · left; rw [hw_eq]; dsimp [p₁]; congr 1
      apply Complex.ext <;> simp [hre, him]
    · right; rw [hw_eq]; dsimp [p₂]; congr 1
      apply Complex.ext <;> simp [hre, him]
  have hfin2 : ({p₁, p₂} : Set ℂ).Finite := Set.toFinite _
  refine ⟨hfin2.subset hsub, ?_⟩
  calc Nat.card ({w : ℂ | ‖w - c₁‖ = r₁} ∩ {w : ℂ | ‖w - c₂‖ = r₂} : Set ℂ)
      ≤ Nat.card ({p₁, p₂} : Set ℂ) := Nat.card_mono hfin2 hsub
    _ ≤ 2 := by
        rw [Nat.card_coe_set_eq]
        calc Set.ncard ({p₁, p₂} : Set ℂ) ≤ Set.ncard ({p₂} : Set ℂ) + 1 := Set.ncard_insert_le _ _
          _ = 2 := by simp

/-- Pullbacks of two non-concentric circles by the same homeomorphism have `geomInter ≤ 2`. -/
lemma geomInter_pullbackCircle_le_two {n : ℕ} (Φ : ℂ ≃ₜ ℂ) (c₁ c₂ : ℂ) (r₁ r₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hne : c₁ ≠ c₂)
    (hA₁ : ∀ j : Fin n, ‖Φ (j.val : ℂ) - c₁‖ ≠ r₁)
    (hA₂ : ∀ j : Fin n, ‖Φ (j.val : ℂ) - c₂‖ ≠ r₂)
    (hE₁ : IsEssentialCurve (pullbackCircle Φ c₁ r₁ hr₁ hA₁))
    (hE₂ : IsEssentialCurve (pullbackCircle Φ c₂ r₂ hr₂ hA₂)) :
    geomInter (Quot.mk _ ⟨pullbackCircle Φ c₁ r₁ hr₁ hA₁, hE₁⟩)
      (Quot.mk _ ⟨pullbackCircle Φ c₂ r₂ hr₂ hA₂, hE₂⟩) ≤ 2 := by
  let γ₁ : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ} := ⟨pullbackCircle Φ c₁ r₁ hr₁ hA₁, hE₁⟩
  let γ₂ : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ} := ⟨pullbackCircle Φ c₂ r₂ hr₂ hA₂, hE₂⟩
  rcases card_inter_two_circles_le_two c₁ c₂ r₁ r₂ hne with ⟨hfinC, hcardC⟩
  have hmap : (fun p : PuncturedSphere n => Φ p.1) '' (Set.range γ₁.1 ∩ Set.range γ₂.1) ⊆
      {w : ℂ | ‖w - c₁‖ = r₁} ∩ {w : ℂ | ‖w - c₂‖ = r₂} := by
    rintro _ ⟨p, ⟨⟨z₁, hz₁⟩, ⟨z₂, hz₂⟩⟩, rfl⟩
    have h1 : p.1 ∈ Set.range (fun z => (pullbackCircle Φ c₁ r₁ hr₁ hA₁ z).1) := ⟨z₁, congrArg Subtype.val hz₁⟩
    have h2 : p.1 ∈ Set.range (fun z => (pullbackCircle Φ c₂ r₂ hr₂ hA₂ z).1) := ⟨z₂, congrArg Subtype.val hz₂⟩
    rw [range_pullbackCircle_val] at h1 h2
    exact ⟨h1, h2⟩
  have hinj : Function.Injective (fun p : PuncturedSphere n => Φ p.1) := fun a b h =>
    Subtype.ext (Φ.injective h)
  have hfin : (Set.range γ₁.1 ∩ Set.range γ₂.1).Finite :=
    (hfinC.subset hmap).of_finite_image hinj.injOn
  have hcard : Nat.card (Set.range γ₁.1 ∩ Set.range γ₂.1 : Set (PuncturedSphere n)) ≤ 2 := by
    rw [← Nat.card_image_of_injective hinj]
    exact (Nat.card_mono hfinC hmap).trans hcardC
  have hle : geomInter (Quot.mk _ γ₁) (Quot.mk _ γ₂) ≤
      Nat.card (Set.range γ₁.1 ∩ Set.range γ₂.1 : Set (PuncturedSphere n)) := by
    unfold geomInter
    apply Nat.sInf_le
    exact ⟨γ₁, γ₂, rfl, rfl, hfin, rfl⟩
  exact hle.trans hcard

/-- Disjoint curve representatives give `geomInter = 0`. -/
lemma geomInter_eq_zero_of_disjoint {n : ℕ}
    (γ₁ γ₂ : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ})
    (hdisj : Disjoint (Set.range γ₁.1) (Set.range γ₂.1)) :
    geomInter (Quot.mk _ γ₁) (Quot.mk _ γ₂) = 0 := by
  have hempty : Set.range γ₁.1 ∩ Set.range γ₂.1 = ∅ := Set.disjoint_iff_inter_eq_empty.mp hdisj
  have hle : geomInter (Quot.mk _ γ₁) (Quot.mk _ γ₂) ≤ 0 := by
    unfold geomInter
    apply Nat.sInf_le
    change ∃ γ₁' γ₂', Quot.mk CurveIsotopic γ₁' = Quot.mk CurveIsotopic γ₁ ∧
      Quot.mk CurveIsotopic γ₂' = Quot.mk CurveIsotopic γ₂ ∧
      (Set.range γ₁'.1 ∩ Set.range γ₂'.1).Finite ∧
      Nat.card (Set.range γ₁'.1 ∩ Set.range γ₂'.1 : Set (PuncturedSphere n)) = 0
    exact ⟨γ₁, γ₂, rfl, rfl, by rw [hempty]; exact Set.finite_empty, by rw [hempty]; simp⟩
  omega

/-! ## 2. `arcBoundaryCurves` is equivariant -/

/-- `arcBoundaryCurves` is equivariant under `ModGroup n`. -/
lemma arcBoundaryCurves_modActArc {n : ℕ} (g : ModGroup n) (v : Arc n) (c : Curve n) :
    c ∈ arcBoundaryCurves v → modActCurve g c ∈ arcBoundaryCurves (modActArc g v) := by
  refine Quot.inductionOn g fun f => ?_
  rintro ⟨α, γ, hα, hγ, hdisj, hcond⟩
  refine ⟨⟨f.1 ∘ α.1, isEssentialArc_comp f.1 f.2 α.2⟩,
    ⟨f.1 ∘ γ.1, isEssentialCurve_comp f.1 f.2 γ.2⟩,
    by rw [← hα, modActArc_mk], by rw [← hγ, modActCurve_mk],
    by rw [Set.range_comp, Set.range_comp]; exact hdisj.image (f.1.injective.injOn (s := Set.univ)) (Set.subset_univ _) (Set.subset_univ _), ?_⟩
  rcases f.2 with ⟨fExt, hfExt, _, _, _, _, _⟩
  have hperm : ∀ j : Fin n, ∃! j' : Fin n, fExt (j.val : ℂ) = (j'.val : ℂ) := fun j => by
    have hex : ∃ j' : Fin n, fExt (j.val : ℂ) = (j'.val : ℂ) := by
      by_contra hno; push Not at hno
      have hp := hfExt (f.1.symm ⟨fExt (j.val : ℂ), hno⟩)
      rw [f.1.apply_symm_apply] at hp
      exact (f.1.symm ⟨fExt (j.val : ℂ), hno⟩).2 j (fExt.injective hp)
    rcases hex with ⟨j', hj'⟩
    exact ⟨j', hj', fun j'' hj'' => Fin.ext (by exact_mod_cast (hj''.symm.trans hj'))⟩
  have hperm_inv : ∀ j' : Fin n, ∃ j : Fin n, fExt (j.val : ℂ) = (j'.val : ℂ) := fun j' => by
    by_contra hno; push Not at hno
    have hmem : ∀ j : Fin n, fExt.symm (j'.val : ℂ) ≠ (j.val : ℂ) := fun j h =>
      hno j (by rw [← h, fExt.apply_symm_apply])
    have hp := hfExt ⟨fExt.symm (j'.val : ℂ), hmem⟩
    rw [fExt.apply_symm_apply] at hp
    exact (f.1 ⟨fExt.symm (j'.val : ℂ), hmem⟩).2 j' hp.symm
  have hEncl : ∀ (j j' : Fin n), fExt (j.val : ℂ) = (j'.val : ℂ) →
      (curveEncloses (f.1 ∘ γ.1) j' ↔ curveEncloses γ.1 j) := by
    intro j j' hj'
    have hrange : Set.range (fun t => ((f.1 ∘ γ.1) t).1) = fExt '' Set.range (fun t => (γ.1 t).1) := by
      ext w; simp only [Set.mem_range, Set.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨(γ.1 t).1, ⟨t, rfl⟩, hfExt (γ.1 t)⟩
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, (hfExt (γ.1 t)).symm⟩
    have hprop_fwd : ∀ R : ℝ, ∃ R' : ℝ, ∀ w : ℂ, R' < ‖w‖ → R < ‖fExt w‖ := fun R => by
      rcases ((isCompact_closedBall (0 : ℂ) R).image fExt.symm.continuous).isBounded.subset_closedBall 0 with ⟨R', hR'⟩
      refine ⟨R', fun w hw => ?_⟩; by_contra hle; push Not at hle
      have := hR' ⟨fExt w, by simpa [Metric.mem_closedBall] using hle, fExt.symm_apply_apply w⟩
      simp [Metric.mem_closedBall] at this; linarith
    have hprop_bwd : ∀ R : ℝ, ∃ R' : ℝ, ∀ w : ℂ, R' < ‖w‖ → R < ‖fExt.symm w‖ := fun R => by
      rcases ((isCompact_closedBall (0 : ℂ) R).image fExt.continuous).isBounded.subset_closedBall 0 with ⟨R', hR'⟩
      refine ⟨R', fun w hw => ?_⟩; by_contra hle; push Not at hle
      have := hR' ⟨fExt.symm w, by simpa [Metric.mem_closedBall] using hle, fExt.apply_symm_apply w⟩
      simp [Metric.mem_closedBall] at this; linarith
    let U := {z : ℂ // z ∉ Set.range (fun t => (γ.1 t).1)}
    let U' := {z : ℂ // z ∉ Set.range (fun t => ((f.1 ∘ γ.1) t).1)}
    let eU : U ≃ₜ U' :=
      { toFun := fun z => ⟨fExt z.1, by rw [hrange]; rintro ⟨w, hw, heq⟩; exact z.2 (fExt.injective heq ▸ hw)⟩
        invFun := fun z => ⟨fExt.symm z.1, fun hw => by
          have hm : z.1 ∈ fExt '' Set.range (fun t => (γ.1 t).1) := ⟨_, hw, fExt.apply_symm_apply _⟩
          rw [← hrange] at hm; exact z.2 hm⟩
        left_inv := fun z => Subtype.ext (fExt.symm_apply_apply z.1)
        right_inv := fun z => Subtype.ext (fExt.apply_symm_apply z.1)
        continuous_toFun := continuous_induced_rng.mpr (fExt.continuous.comp continuous_subtype_val)
        continuous_invFun := continuous_induced_rng.mpr (fExt.symm.continuous.comp continuous_subtype_val) }
    constructor
    · intro hEnc hj R
      rcases hprop_bwd R with ⟨R', hR'⟩
      have hj'm : (j'.val : ℂ) ∉ Set.range (fun t => ((f.1 ∘ γ.1) t).1) := by
        rw [← hj', hrange]; rintro ⟨w, hw, heq⟩; exact hj (fExt.injective heq ▸ hw)
      rcases hEnc hj'm R' with ⟨w', hw', hnot⟩
      refine ⟨fExt.symm w', hR' w' hw', fun hw hjoin => ?_⟩
      have hw'm : w' ∉ Set.range (fun t => ((f.1 ∘ γ.1) t).1) := by
        rw [hrange]; rintro ⟨u, hu, heq⟩; exact hw (by rw [← heq, fExt.symm_apply_apply]; exact hu)
      apply hnot hw'm
      have hj_img : eU ⟨(j.val : ℂ), hj⟩ = ⟨(j'.val : ℂ), hj'm⟩ := Subtype.ext hj'
      have hw_img : eU ⟨fExt.symm w', hw⟩ = ⟨w', hw'm⟩ := Subtype.ext (fExt.apply_symm_apply w')
      rw [← hj_img, ← hw_img]
      rcases hjoin with ⟨p, _⟩; exact ⟨p.map eU.continuous, fun _ => trivial⟩
    · intro hEnc hj'm R
      rcases hprop_fwd R with ⟨R', hR'⟩
      have hj : (j.val : ℂ) ∉ Set.range (fun t => (γ.1 t).1) := fun h =>
        hj'm (by rw [← hj', hrange]; exact ⟨_, h, rfl⟩)
      rcases hEnc hj R' with ⟨w, hw, hnot⟩
      refine ⟨fExt w, hR' w hw, fun hw' hjoin => ?_⟩
      have hwm : w ∉ Set.range (fun t => (γ.1 t).1) := fun h => hw' (by rw [hrange]; exact ⟨w, h, rfl⟩)
      apply hnot hwm
      have hj_img : eU.symm ⟨(j'.val : ℂ), hj'm⟩ = ⟨(j.val : ℂ), hj⟩ :=
        Subtype.ext (by change fExt.symm (j'.val : ℂ) = (j.val : ℂ); rw [← hj', fExt.symm_apply_apply])
      have hw_img : eU.symm ⟨fExt w, hw'⟩ = ⟨w, hwm⟩ := Subtype.ext (fExt.symm_apply_apply w)
      rw [← hj_img, ← hw_img]
      rcases hjoin with ⟨p, _⟩; exact ⟨p.map eU.symm.continuous, fun _ => trivial⟩
  rcases hcond with ⟨j₀, hTend, hiff⟩ | ⟨j₀, hEnc0, hiff⟩
  · left
    rcases (hperm j₀).exists with ⟨j₀', hj₀'⟩
    refine ⟨j₀', ?_, fun j' => ?_⟩
    · have heq : (fun t => ((f.1 ∘ α.1) t).1) = fun t => fExt (α.1 t).1 := funext fun t => (hfExt (α.1 t)).symm
      rw [heq, ← hj₀']; exact (fExt.continuous.tendsto _).comp hTend
    · rcases hperm_inv j' with ⟨j, hj⟩
      rw [hEncl j j' hj, hiff j]
      exact ⟨fun hne h => hne (Fin.ext (by exact_mod_cast fExt.injective (hj.trans ((congrArg (fun k : Fin n => (k.val : ℂ)) h).trans hj₀'.symm)))),
        fun hne h => hne (by subst h; exact (hperm j).unique hj hj₀')⟩
  · right
    rcases (hperm j₀).exists with ⟨j₀', hj₀'⟩
    have hrangeA : Set.range (fun t => ((f.1 ∘ α.1) t).1) = fExt '' Set.range (fun t => (α.1 t).1) := by
      ext w; simp only [Set.mem_range, Set.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨(α.1 t).1, ⟨t, rfl⟩, hfExt (α.1 t)⟩
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, (hfExt (α.1 t)).symm⟩
    let UA := {z : ℂ // z ∉ Set.range (fun t => (α.1 t).1)}
    let UA' := {z : ℂ // z ∉ Set.range (fun t => ((f.1 ∘ α.1) t).1)}
    let eA : UA ≃ₜ UA' :=
      { toFun := fun z => ⟨fExt z.1, by rw [hrangeA]; rintro ⟨w, hw, heq⟩; exact z.2 (fExt.injective heq ▸ hw)⟩
        invFun := fun z => ⟨fExt.symm z.1, fun hw => by
          have hm : z.1 ∈ fExt '' Set.range (fun t => (α.1 t).1) := ⟨_, hw, fExt.apply_symm_apply _⟩
          rw [← hrangeA] at hm; exact z.2 hm⟩
        left_inv := fun z => Subtype.ext (fExt.symm_apply_apply z.1)
        right_inv := fun z => Subtype.ext (fExt.apply_symm_apply z.1)
        continuous_toFun := continuous_induced_rng.mpr (fExt.continuous.comp continuous_subtype_val)
        continuous_invFun := continuous_induced_rng.mpr (fExt.symm.continuous.comp continuous_subtype_val) }
    refine ⟨j₀', (hEncl j₀ j₀' hj₀').mpr hEnc0, fun j' => ?_⟩
    rcases hperm_inv j' with ⟨j, hj⟩
    rw [hEncl j j' hj, hiff j]
    constructor
    · rintro ⟨h₀, hj_, ⟨p, _⟩⟩
      have h₀' : (j₀'.val : ℂ) ∉ Set.range (fun t => ((f.1 ∘ α.1) t).1) := by
        rw [← hj₀', hrangeA]; rintro ⟨w, hw, heq⟩; exact h₀ (fExt.injective heq ▸ hw)
      have hj' : (j'.val : ℂ) ∉ Set.range (fun t => ((f.1 ∘ α.1) t).1) := by
        rw [← hj, hrangeA]; rintro ⟨w, hw, heq⟩; exact hj_ (fExt.injective heq ▸ hw)
      refine ⟨h₀', hj', ?_⟩
      have he1 : eA ⟨(j₀.val : ℂ), h₀⟩ = ⟨(j₀'.val : ℂ), h₀'⟩ := Subtype.ext hj₀'
      have he2 : eA ⟨(j.val : ℂ), hj_⟩ = ⟨(j'.val : ℂ), hj'⟩ := Subtype.ext hj
      rw [← he1, ← he2]; exact ⟨p.map eA.continuous, fun _ => trivial⟩
    · rintro ⟨h₀', hj', ⟨p, _⟩⟩
      have h₀ : (j₀.val : ℂ) ∉ Set.range (fun t => (α.1 t).1) := fun h => h₀' (by rw [← hj₀', hrangeA]; exact ⟨_, h, rfl⟩)
      have hj_ : (j.val : ℂ) ∉ Set.range (fun t => (α.1 t).1) := fun h => hj' (by rw [← hj, hrangeA]; exact ⟨_, h, rfl⟩)
      refine ⟨h₀, hj_, ?_⟩
      have he1 : eA.symm ⟨(j₀'.val : ℂ), h₀'⟩ = ⟨(j₀.val : ℂ), h₀⟩ :=
        Subtype.ext (by change fExt.symm (j₀'.val : ℂ) = (j₀.val : ℂ); rw [← hj₀', fExt.symm_apply_apply])
      have he2 : eA.symm ⟨(j'.val : ℂ), hj'⟩ = ⟨(j.val : ℂ), hj_⟩ :=
        Subtype.ext (by change fExt.symm (j'.val : ℂ) = (j.val : ℂ); rw [← hj, fExt.symm_apply_apply])
      rw [← he1, ← he2]; exact ⟨p.map eA.symm.continuous, fun _ => trivial⟩

/-! ## 3. Distances in the curve graph -/

/-- Triangle inequality between vertices of one component, without connectedness of the graph. -/
lemma dist_triangle_of_reachable {V : Type*} {G : SimpleGraph V} {a b c : V}
    (hr1 : G.Reachable a b) (hr2 : G.Reachable b c) :
    G.dist a c ≤ G.dist a b + G.dist b c := by
  rcases hr1.exists_walk_length_eq_dist with ⟨p1, hp1⟩
  rcases hr2.exists_walk_length_eq_dist with ⟨p2, hp2⟩
  have h := G.dist_le (p1.append p2)
  rw [SimpleGraph.Walk.length_append, hp1, hp2] at h
  exact h

/-- Distance at most `1` and reachability in `CurveGraph n` from `geomInter = 0`. -/
lemma curveGraph_dist_le_one_and_reachable_of_zero {n : ℕ} {a b : Curve n}
    (h0 : geomInter a b = 0) (h0' : geomInter b a = 0) :
    (CurveGraph n).dist a b ≤ 1 ∧ (CurveGraph n).Reachable a b := by
  by_cases hab : a = b
  · subst hab; exact ⟨by simp, SimpleGraph.Reachable.refl _⟩
  · have hadj : (CurveGraph n).Adj a b := by
      refine ⟨hab, ?_⟩
      by_cases h3 : n = 3
      · left; exact ⟨h3, by omega, by omega⟩
      · right; exact ⟨h3, h0, h0'⟩
    exact ⟨SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), hadj.reachable⟩

/-- Distance `≤ 1` and reachability in `CurveGraph 3` from `geomInter ≤ 2`. -/
lemma curveGraph3_dist_le_one_and_reachable_of_le_two {a b : Curve 3}
    (h1 : geomInter a b ≤ 2) (h2 : geomInter b a ≤ 2) :
    (CurveGraph 3).dist a b ≤ 1 ∧ (CurveGraph 3).Reachable a b := by
  by_cases hab : a = b
  · subst hab; exact ⟨by simp, SimpleGraph.Reachable.refl _⟩
  · have hadj : (CurveGraph 3).Adj a b := ⟨hab, Or.inl ⟨rfl, h1, h2⟩⟩
    exact ⟨SimpleGraph.dist_le (SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil), hadj.reachable⟩

/-! ## 4. Isotopies fix the punctures -/

/-- Different punctures have distance at least `1`, so disjoint balls about them exist. -/
lemma one_le_abs_sub_nat {a b : ℕ} (h : a ≠ b) : (1 : ℝ) ≤ |(a : ℝ) - (b : ℝ)| := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · have : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hlt
    rw [abs_of_neg (by linarith)]; linarith
  · have : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast hgt
    rw [abs_of_pos (by linarith)]; linarith

/-- An isotopy `IsotopicFixInf (Homeomorph.refl _) f` fixes every finite puncture on any extension `fExt : ℂ ≃ₜ ℂ`. -/
lemma isotopicFixInf_fix_puncture {n : ℕ}
    {f : PuncturedSphere n ≃ₜ PuncturedSphere n}
    (hf : IsotopicFixInf (Homeomorph.refl _) f)
    {fExt : ℂ ≃ₜ ℂ} (hfExt : ∀ z : PuncturedSphere n, fExt z.1 = (f z).1) (j : Fin n) :
    fExt (j.val : ℂ) = (j.val : ℂ) := by
  have hlim_punc : ∀ (h : PuncturedSphere n ≃ₜ PuncturedSphere n), IsOrientPresFixInf h →
      ∀ i : Fin n, ∃! i' : Fin n, ∀ ε > 0, ∃ δ > 0, ∀ z : PuncturedSphere n,
        ‖z.1 - (i.val : ℂ)‖ < δ → ‖(h z).1 - (i'.val : ℂ)‖ < ε := by
    rintro h ⟨hExt, hhExt, _, _, _, _, _⟩ i
    have hex : ∃ i' : Fin n, hExt (i.val : ℂ) = (i'.val : ℂ) := by
      by_contra hno; push Not at hno
      have hp := hhExt (h.symm ⟨hExt (i.val : ℂ), hno⟩)
      rw [h.apply_symm_apply] at hp
      exact (h.symm ⟨hExt (i.val : ℂ), hno⟩).2 i (hExt.injective hp)
    rcases hex with ⟨i', hi'⟩
    refine ⟨i', fun ε hε => ?_, fun i'' hi'' => ?_⟩
    · rcases Metric.continuousAt_iff.mp (hExt.continuous.continuousAt (x := (i.val : ℂ))) ε hε with ⟨δ, hδ, hmap⟩
      refine ⟨δ, hδ, fun z hz => ?_⟩
      rw [← hhExt z, ← hi', ← dist_eq_norm]; exact hmap (by rwa [dist_eq_norm])
    · by_contra hne
      rcases hi'' (1 / 4) (by norm_num) with ⟨δ₂, hδ₂, h2⟩
      rcases Metric.continuousAt_iff.mp (hExt.continuous.continuousAt (x := (i.val : ℂ))) (1 / 4) (by norm_num) with ⟨δ₁, hδ₁, h1⟩
      let δ := min (min δ₁ δ₂) (1 / 2)
      have hδpos : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (by norm_num)
      let z : PuncturedSphere n := ⟨(i.val : ℂ) + ((δ / 2 : ℝ) : ℂ), fun m hm => by
        have hre := congrArg Complex.re hm
        simp only [Complex.add_re, Complex.natCast_re, Complex.ofReal_re] at hre
        have : (i.val : ℝ) < (m.val : ℝ) ∧ (m.val : ℝ) < (i.val : ℝ) + 1 := by
          have : δ / 2 < 1 / 2 := by have : δ ≤ 1 / 2 := min_le_right _ _; linarith
          constructor <;> linarith
        have hiZ : (i.val : ℤ) < (m.val : ℤ) := by exact_mod_cast this.1
        have hmZ : (m.val : ℤ) < (i.val : ℤ) + 1 := by exact_mod_cast this.2
        omega⟩
      have hzdist : ‖z.1 - (i.val : ℂ)‖ = δ / 2 := by
        rw [show z.1 - (i.val : ℂ) = ((δ / 2 : ℝ) : ℂ) by simp [z],
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]
      have ha1 : ‖(h z).1 - (i'.val : ℂ)‖ < 1 / 4 := by
        rw [← hhExt z, ← hi', ← dist_eq_norm]; apply h1; rw [dist_eq_norm, hzdist]
        have : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _); linarith
      have ha2 : ‖(h z).1 - (i''.val : ℂ)‖ < 1 / 4 := by
        apply h2; rw [hzdist]
        have : δ ≤ δ₂ := (min_le_left _ _).trans (min_le_right _ _); linarith
      have hsep : 1 ≤ ‖(i'.val : ℂ) - (i''.val : ℂ)‖ := by
        rw [show (i'.val : ℂ) - (i''.val : ℂ) = (((i'.val : ℝ) - (i''.val : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs]
        exact one_le_abs_sub_nat (fun h => hne (Fin.ext h.symm))
      have htri := norm_sub_le ((h z).1 - (i''.val : ℂ)) ((h z).1 - (i'.val : ℂ))
      have hsub : ((h z).1 - (i''.val : ℂ)) - ((h z).1 - (i'.val : ℂ)) = (i'.val : ℂ) - (i''.val : ℂ) := by ring
      rw [hsub] at htri; linarith
  rcases hf with ⟨H, hH1, _, hHO, hH0, hH1'⟩
  let p : unitInterval → Fin n := fun t => Classical.choose (hlim_punc (H t) (hHO t) j).exists
  have hp_spec : ∀ t, ∀ ε > 0, ∃ δ > 0, ∀ z : PuncturedSphere n,
      ‖z.1 - (j.val : ℂ)‖ < δ → ‖(H t z).1 - ((p t).val : ℂ)‖ < ε :=
    fun t => Classical.choose_spec (hlim_punc (H t) (hHO t) j).exists
  have hp_loc : IsLocallyConstant p := by
    rw [IsLocallyConstant.iff_isOpen_fiber]
    intro i
    rw [isOpen_iff_mem_nhds]
    intro t₀ ht₀
    change p t₀ = i at ht₀
    rcases hp_spec t₀ (1 / 8) (by norm_num) with ⟨δ₀, hδ₀, hmap₀⟩
    let r := min (δ₀ / 2) (1 / 4)
    have hrpos : 0 < r := lt_min (by linarith) (by norm_num)
    let C : Set (PuncturedSphere n) := {z | ‖z.1 - (j.val : ℂ)‖ = r}
    have hC_comp : IsCompact C := by
      rw [Subtype.isCompact_iff]
      have heq : Subtype.val '' C = Metric.sphere (j.val : ℂ) r := by
        ext w; simp only [Set.mem_image, C, Set.mem_ofPred_eq, Subtype.exists, Metric.mem_sphere, dist_eq_norm]
        constructor
        · rintro ⟨a, _, ha, rfl⟩; exact ha
        · intro hw
          refine ⟨w, fun m hm => ?_, hw, rfl⟩
          rw [hm] at hw
          have : r ≤ 1 / 4 := min_le_right _ _
          have hre : |(m.val : ℝ) - (j.val : ℝ)| = r := by
            rw [show (m.val : ℂ) - (j.val : ℂ) = (((m.val : ℝ) - (j.val : ℝ) : ℝ) : ℂ) by push_cast; rfl,
              Complex.norm_real, Real.norm_eq_abs] at hw; exact hw
          have hne : m.val ≠ j.val := by intro h; rw [h, sub_self, abs_zero] at hre; linarith
          linarith [one_le_abs_sub_nat hne]
      rw [heq]; exact isCompact_sphere _ _
    have hC_img : ∀ z ∈ C, ‖(H t₀ z).1 - (i.val : ℂ)‖ < 1 / 4 := fun z hz => by
      have hlt : ‖z.1 - (j.val : ℂ)‖ < δ₀ := by
        have : r ≤ δ₀ / 2 := min_le_left _ _; linarith [show ‖z.1 - (j.val : ℂ)‖ = r from hz]
      rw [← ht₀]; exact (hmap₀ z hlt).trans (by norm_num)
    have hOpen : IsOpen {q : unitInterval × PuncturedSphere n | ‖(H q.1 q.2).1 - (i.val : ℂ)‖ < 1 / 4} :=
      isOpen_lt ((continuous_subtype_val.comp hH1).sub continuous_const).norm continuous_const
    rcases generalized_tube_lemma (isCompact_singleton (x := t₀)) hC_comp hOpen (by
      rintro ⟨t, z⟩ ⟨ht, hz⟩; dsimp at ht; rw [Set.mem_singleton_iff] at ht; subst ht; exact hC_img z hz) with
      ⟨V, W, hVopen, _, ht₀V, hCW, hVW⟩
    filter_upwards [hVopen.mem_nhds (ht₀V rfl)] with t ht
    change p t = i
    rcases hHO t with ⟨hExt, hhExt, _, _, _, _, _⟩
    have hpt_ext : hExt (j.val : ℂ) = ((p t).val : ℂ) := by
      have hex : ∃ i' : Fin n, hExt (j.val : ℂ) = (i'.val : ℂ) := by
        by_contra hno; push Not at hno
        have hp := hhExt ((H t).symm ⟨hExt (j.val : ℂ), hno⟩)
        rw [(H t).apply_symm_apply] at hp
        exact ((H t).symm ⟨hExt (j.val : ℂ), hno⟩).2 j (hExt.injective hp)
      rcases hex with ⟨i', hi'⟩
      have hi'_eq : i' = p t := by
        apply (hlim_punc (H t) (hHO t) j).unique
        · intro ε hε
          rcases Metric.continuousAt_iff.mp (hExt.continuous.continuousAt (x := (j.val : ℂ))) ε hε with ⟨δ, hδ, hm⟩
          exact ⟨δ, hδ, fun z hz => by rw [← hhExt z, ← hi', ← dist_eq_norm]; exact hm (by rwa [dist_eq_norm])⟩
        · exact hp_spec t
      rwa [← hi'_eq]
    by_contra hne
    have hge1 : 1 ≤ ‖hExt (j.val : ℂ) - (i.val : ℂ)‖ := by
      rw [hpt_ext, show ((p t).val : ℂ) - (i.val : ℂ) = ((((p t).val : ℝ) - (i.val : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs]
      exact one_le_abs_sub_nat (fun h => hne (Fin.ext h))
    have hAvoidJ : ∀ m : Fin n, ‖Homeomorph.refl ℂ (m.val : ℂ) - (j.val : ℂ)‖ ≠ r := fun m hm => by
      simp only [Homeomorph.refl_apply, id_eq] at hm
      have hre : |(m.val : ℝ) - (j.val : ℝ)| = r := by
        rw [show (m.val : ℂ) - (j.val : ℂ) = (((m.val : ℝ) - (j.val : ℝ) : ℝ) : ℂ) by push_cast; rfl,
          Complex.norm_real, Real.norm_eq_abs] at hm; exact hm
      have : r ≤ 1 / 4 := min_le_right _ _
      by_cases hmj : m.val = j.val
      · rw [hmj, sub_self, abs_zero] at hre; linarith
      · linarith [one_le_abs_sub_nat hmj]
    have hEncJ : curveEncloses (pullbackCircle (Homeomorph.refl ℂ) (j.val : ℂ) r hrpos hAvoidJ) j := by
      rw [pullbackCircle_encloses_iff]; simpa using hrpos
    have hprop : ∀ R : ℝ, ∃ R' : ℝ, ∀ w : ℂ, R' < ‖w‖ → R < ‖hExt w‖ := fun R => by
      rcases ((isCompact_closedBall (0 : ℂ) R).image hExt.symm.continuous).isBounded.subset_closedBall 0 with ⟨R', hR'⟩
      refine ⟨R', fun w hw => ?_⟩; by_contra hle; push Not at hle
      have := hR' ⟨hExt w, by simpa [Metric.mem_closedBall] using hle, hExt.symm_apply_apply w⟩
      simp [Metric.mem_closedBall] at this; linarith
    rcases hprop (‖(i.val : ℂ)‖ + 1) with ⟨R, hR⟩
    have hj_not : (j.val : ℂ) ∉ Set.range (fun z => (pullbackCircle (Homeomorph.refl ℂ) (j.val : ℂ) r hrpos hAvoidJ z).1) := by
      rw [range_pullbackCircle_val]; simp [hrpos.ne]
    rcases hEncJ hj_not R with ⟨w, hwR, hnotJ⟩
    have hExt_w : 1 < ‖hExt w - (i.val : ℂ)‖ := by
      have h1 := hR w hwR; have h2 := norm_sub_norm_le (hExt w) (i.val : ℂ); linarith
    have hnotC : ∀ u : ℂ, (1 / 4 : ℝ) < ‖u - (i.val : ℂ)‖ →
        hExt.symm u ∉ Set.range (fun z => (pullbackCircle (Homeomorph.refl ℂ) (j.val : ℂ) r hrpos hAvoidJ z).1) := by
      intro u hu hmem
      rw [range_pullbackCircle_val] at hmem
      simp only [Homeomorph.refl_apply, id_eq, Set.mem_ofPred_eq] at hmem
      have hmemP : ∀ m : Fin n, hExt.symm u ≠ (m.val : ℂ) := fun m hm =>
        hAvoidJ m (by simp only [Homeomorph.refl_apply, id_eq]; rw [← hm]; exact hmem)
      let pz : PuncturedSphere n := ⟨hExt.symm u, hmemP⟩
      have hlt : ‖(H t pz).1 - (i.val : ℂ)‖ < 1 / 4 :=
        hVW (show (t, pz) ∈ V ×ˢ W from ⟨ht, hCW hmem⟩)
      have hEq : (H t pz).1 = u := by rw [← hhExt pz]; exact hExt.apply_symm_apply u
      rw [hEq] at hlt; linarith
    have hJoin_ext : ∀ (a b : ℂ) (ha : (1 / 4 : ℝ) < ‖a - (i.val : ℂ)‖) (hb : (1 / 4 : ℝ) < ‖b - (i.val : ℂ)‖),
        JoinedIn Set.univ
          (⟨hExt.symm a, hnotC a ha⟩ : {z : ℂ // z ∉ Set.range (fun z => (pullbackCircle (Homeomorph.refl ℂ) (j.val : ℂ) r hrpos hAvoidJ z).1)})
          ⟨hExt.symm b, hnotC b hb⟩ := by
      intro a b ha hb
      let R0 := max ‖a - (i.val : ℂ)‖ ‖b - (i.val : ℂ)‖ + 1
      have hR0 : (1 / 4 : ℝ) < R0 := lt_of_lt_of_le ha (le_trans (le_max_left _ _) (by linarith))
      have hR0_pos : 0 < R0 := by linarith
      have hrad : ∀ (p : ℂ) (hp : (1 / 4 : ℝ) < ‖p - (i.val : ℂ)‖) (hple : ‖p - (i.val : ℂ)‖ ≤ R0),
          let q := (i.val : ℂ) + ((R0 / ‖p - (i.val : ℂ)‖ : ℝ) : ℂ) * (p - (i.val : ℂ))
          have hq : (1 / 4 : ℝ) < ‖q - (i.val : ℂ)‖ := by
            have hp0 : 0 < ‖p - (i.val : ℂ)‖ := by linarith
            simp only [q, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (div_pos hR0_pos hp0), div_mul_cancel₀ _ hp0.ne']
            exact hR0
          JoinedIn Set.univ
            (⟨hExt.symm p, hnotC p hp⟩ : {z : ℂ // z ∉ Set.range (fun z => (pullbackCircle (Homeomorph.refl ℂ) (j.val : ℂ) r hrpos hAvoidJ z).1)})
            ⟨hExt.symm q, hnotC q hq⟩ := by
        intro p hp hple q hq
        let γ : unitInterval → ℂ := fun s => (i.val : ℂ) + (((1 - s.1) + s.1 * (R0 / ‖p - (i.val : ℂ)‖) : ℝ) : ℂ) * (p - (i.val : ℂ))
        have hγ : ∀ s : unitInterval, (1 / 4 : ℝ) < ‖γ s - (i.val : ℂ)‖ := fun s => by
          have h1 : 1 ≤ R0 / ‖p - (i.val : ℂ)‖ := (one_le_div (by linarith)).mpr hple
          have h2 : 1 ≤ (1 - s.1) + s.1 * (R0 / ‖p - (i.val : ℂ)‖) := by nlinarith [s.2.1, s.2.2]
          simp only [γ, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by linarith : 0 < (1 - s.1) + s.1 * (R0 / ‖p - (i.val : ℂ)‖))]
          nlinarith
        refine ⟨{ toFun := fun s => ⟨hExt.symm (γ s), hnotC (γ s) (hγ s)⟩
                  continuous_toFun := Continuous.subtype_mk (hExt.symm.continuous.comp
                    (continuous_const.add ((Complex.continuous_ofReal.comp
                      ((continuous_const.sub continuous_subtype_val).add
                        (continuous_subtype_val.mul continuous_const))).mul continuous_const))) _
                  source' := Subtype.ext (by simp [γ])
                  target' := Subtype.ext (by simp [γ, q]) }, fun _ => trivial⟩
      let q₁ := (i.val : ℂ) + ((R0 / ‖a - (i.val : ℂ)‖ : ℝ) : ℂ) * (a - (i.val : ℂ))
      let q₂ := (i.val : ℂ) + ((R0 / ‖b - (i.val : ℂ)‖ : ℝ) : ℂ) * (b - (i.val : ℂ))
      have hq1_norm : ‖q₁ - (i.val : ℂ)‖ = R0 := by
        have ha0 : 0 < ‖a - (i.val : ℂ)‖ := by linarith
        simp only [q₁, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos hR0_pos ha0), div_mul_cancel₀ _ ha0.ne']
      have hq2_norm : ‖q₂ - (i.val : ℂ)‖ = R0 := by
        have hb0 : 0 < ‖b - (i.val : ℂ)‖ := by linarith
        simp only [q₂, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos hR0_pos hb0), div_mul_cancel₀ _ hb0.ne']
      have harc : JoinedIn Set.univ
          (⟨hExt.symm q₁, hnotC q₁ (by rw [hq1_norm]; exact hR0)⟩ : {z : ℂ // z ∉ Set.range (fun z => (pullbackCircle (Homeomorph.refl ℂ) (j.val : ℂ) r hrpos hAvoidJ z).1)})
          ⟨hExt.symm q₂, hnotC q₂ (by rw [hq2_norm]; exact hR0)⟩ := by
        let θ₁ := Complex.arg (q₁ - (i.val : ℂ))
        let θ₂ := Complex.arg (q₂ - (i.val : ℂ))
        let γ : unitInterval → ℂ := fun s => (i.val : ℂ) + (R0 : ℂ) * Complex.exp ((((1 - s.1) * θ₁ + s.1 * θ₂ : ℝ)) * Complex.I)
        have hγ : ∀ s : unitInterval, (1 / 4 : ℝ) < ‖γ s - (i.val : ℂ)‖ := fun s => by
          simp only [γ, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos hR0_pos, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hR0
        refine ⟨{ toFun := fun s => ⟨hExt.symm (γ s), hnotC (γ s) (hγ s)⟩
                  continuous_toFun := Continuous.subtype_mk (hExt.symm.continuous.comp
                    (continuous_const.add (continuous_const.mul (Complex.continuous_exp.comp
                      ((Complex.continuous_ofReal.comp
                        (((continuous_const.sub continuous_subtype_val).mul continuous_const).add
                          (continuous_subtype_val.mul continuous_const))).mul continuous_const))))) _
                  source' := Subtype.ext (congrArg hExt.symm (by
                    simp only [γ, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero]
                    rw [← hq1_norm, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel]))
                  target' := Subtype.ext (congrArg hExt.symm (by
                    simp only [γ, Set.Icc.coe_one, sub_self, zero_mul, one_mul, zero_add]
                    rw [← hq2_norm, Complex.norm_mul_exp_arg_mul_I, add_sub_cancel])) }, fun _ => trivial⟩
      exact ((hrad a ha (by dsimp [R0]; linarith [le_max_left ‖a - (i.val : ℂ)‖ ‖b - (i.val : ℂ)‖])).trans harc).trans
        (hrad b hb (by dsimp [R0]; linarith [le_max_right ‖a - (i.val : ℂ)‖ ‖b - (i.val : ℂ)‖])).symm
    have hw_not : w ∉ Set.range (fun z => (pullbackCircle (Homeomorph.refl ℂ) (j.val : ℂ) r hrpos hAvoidJ z).1) := by
      have := hnotC (hExt w) (by linarith); rwa [hExt.symm_apply_apply] at this
    apply hnotJ hw_not
    have hJ := hJoin_ext (hExt (j.val : ℂ)) (hExt w) (by linarith) (by linarith)
    have he1 : (⟨hExt.symm (hExt (j.val : ℂ)), hnotC _ (by linarith)⟩ :
        {z : ℂ // z ∉ Set.range (fun z => (pullbackCircle (Homeomorph.refl ℂ) (j.val : ℂ) r hrpos hAvoidJ z).1)}) =
        ⟨(j.val : ℂ), hj_not⟩ := Subtype.ext (hExt.symm_apply_apply _)
    have he2 : (⟨hExt.symm (hExt w), hnotC _ (by linarith)⟩ :
        {z : ℂ // z ∉ Set.range (fun z => (pullbackCircle (Homeomorph.refl ℂ) (j.val : ℂ) r hrpos hAvoidJ z).1)}) =
        ⟨w, hw_not⟩ := Subtype.ext (hExt.symm_apply_apply _)
    rwa [he1, he2] at hJ
  have hp0 : p 0 = j := by
    apply (hlim_punc (H 0) (hHO 0) j).unique (hp_spec 0)
    intro ε hε; refine ⟨ε, hε, fun z hz => by rw [hH0]; exact hz⟩
  have hp1 : p 1 = j := (hp_loc.apply_eq_of_isPreconnected isPreconnected_univ (Set.mem_univ 1) (Set.mem_univ 0)).trans hp0
  have hex : ∃ i' : Fin n, fExt (j.val : ℂ) = (i'.val : ℂ) := by
    by_contra hno; push Not at hno
    have hp := hfExt (f.symm ⟨fExt (j.val : ℂ), hno⟩)
    rw [f.apply_symm_apply] at hp
    exact (f.symm ⟨fExt (j.val : ℂ), hno⟩).2 j (fExt.injective hp)
  rcases hex with ⟨i', hi'⟩
  have : i' = p 1 := by
    apply (hlim_punc (H 1) (hHO 1) j).unique
    · intro ε hε
      rcases Metric.continuousAt_iff.mp (fExt.continuous.continuousAt (x := (j.val : ℂ))) ε hε with ⟨δ, hδ, hm⟩
      exact ⟨δ, hδ, fun z hz => by rw [hH1', ← hfExt z, ← hi', ← dist_eq_norm]; exact hm (by rwa [dist_eq_norm])⟩
    · exact hp_spec 1
  rw [hi', this, hp1]

/-- Transport step of Lemma 2.9: an isotopy keeps the punctures that a curve encloses. -/
lemma curveEncloses_of_isotopicFixInf {n : ℕ}
    {f : PuncturedSphere n ≃ₜ PuncturedSphere n} (hf : IsotopicFixInf (Homeomorph.refl _) f)
    (γ : Circle → PuncturedSphere n) (j : Fin n) :
    curveEncloses (f ∘ γ) j ↔ curveEncloses γ j := by
  have hfO : IsOrientPresFixInf f := by rcases hf with ⟨H, _, _, hO, _, h1⟩; rw [← h1]; exact hO 1
  rcases hfO with ⟨fExt, hfExt, _, _, _, _, _⟩
  have hfExt_j : fExt (j.val : ℂ) = (j.val : ℂ) := isotopicFixInf_fix_puncture hf hfExt j
  have hrange : Set.range (fun t => ((f ∘ γ) t).1) = fExt '' Set.range (fun t => (γ t).1) := by
    ext w; simp only [Set.mem_range, Set.mem_image, Function.comp_apply]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨(γ t).1, ⟨t, rfl⟩, hfExt (γ t)⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, (hfExt (γ t)).symm⟩
  have hprop_fwd : ∀ R : ℝ, ∃ R' : ℝ, ∀ w : ℂ, R' < ‖w‖ → R < ‖fExt w‖ := fun R => by
    rcases ((isCompact_closedBall (0 : ℂ) R).image fExt.symm.continuous).isBounded.subset_closedBall 0 with ⟨R', hR'⟩
    refine ⟨R', fun w hw => ?_⟩; by_contra hle; push Not at hle
    have := hR' ⟨fExt w, by simpa [Metric.mem_closedBall] using hle, fExt.symm_apply_apply w⟩
    simp [Metric.mem_closedBall] at this; linarith
  have hprop_bwd : ∀ R : ℝ, ∃ R' : ℝ, ∀ w : ℂ, R' < ‖w‖ → R < ‖fExt.symm w‖ := fun R => by
    rcases ((isCompact_closedBall (0 : ℂ) R).image fExt.continuous).isBounded.subset_closedBall 0 with ⟨R', hR'⟩
    refine ⟨R', fun w hw => ?_⟩; by_contra hle; push Not at hle
    have := hR' ⟨fExt.symm w, by simpa [Metric.mem_closedBall] using hle, fExt.apply_symm_apply w⟩
    simp [Metric.mem_closedBall] at this; linarith
  let U := {z : ℂ // z ∉ Set.range (fun t => (γ t).1)}
  let U' := {z : ℂ // z ∉ Set.range (fun t => ((f ∘ γ) t).1)}
  let eU : U ≃ₜ U' :=
    { toFun := fun z => ⟨fExt z.1, by rw [hrange]; rintro ⟨w, hw, heq⟩; exact z.2 (fExt.injective heq ▸ hw)⟩
      invFun := fun z => ⟨fExt.symm z.1, fun hw => by
        have hm : z.1 ∈ fExt '' Set.range (fun t => (γ t).1) := ⟨_, hw, fExt.apply_symm_apply _⟩
        rw [← hrange] at hm; exact z.2 hm⟩
      left_inv := fun z => Subtype.ext (fExt.symm_apply_apply z.1)
      right_inv := fun z => Subtype.ext (fExt.apply_symm_apply z.1)
      continuous_toFun := continuous_induced_rng.mpr (fExt.continuous.comp continuous_subtype_val)
      continuous_invFun := continuous_induced_rng.mpr (fExt.symm.continuous.comp continuous_subtype_val) }
  constructor
  · intro hEnc hj R
    rcases hprop_bwd R with ⟨R', hR'⟩
    have hj'm : (j.val : ℂ) ∉ Set.range (fun t => ((f ∘ γ) t).1) := by
      rw [← hfExt_j, hrange]; rintro ⟨w, hw, heq⟩; exact hj (fExt.injective heq ▸ hw)
    rcases hEnc hj'm R' with ⟨w', hw', hnot⟩
    refine ⟨fExt.symm w', hR' w' hw', fun hw hjoin => ?_⟩
    have hw'm : w' ∉ Set.range (fun t => ((f ∘ γ) t).1) := by
      rw [hrange]; rintro ⟨u, hu, heq⟩; exact hw (by rw [← heq, fExt.symm_apply_apply]; exact hu)
    apply hnot hw'm
    have hj_img : eU ⟨(j.val : ℂ), hj⟩ = ⟨(j.val : ℂ), hj'm⟩ := Subtype.ext hfExt_j
    have hw_img : eU ⟨fExt.symm w', hw⟩ = ⟨w', hw'm⟩ := Subtype.ext (fExt.apply_symm_apply w')
    rw [← hj_img, ← hw_img]
    rcases hjoin with ⟨p, _⟩; exact ⟨p.map eU.continuous, fun _ => trivial⟩
  · intro hEnc hj'm R
    rcases hprop_fwd R with ⟨R', hR'⟩
    have hj : (j.val : ℂ) ∉ Set.range (fun t => (γ t).1) := fun h =>
      hj'm (by rw [← hfExt_j, hrange]; exact ⟨_, h, rfl⟩)
    rcases hEnc hj R' with ⟨w, hw, hnot⟩
    refine ⟨fExt w, hR' w hw, fun hw' hjoin => ?_⟩
    have hwm : w ∉ Set.range (fun t => (γ t).1) := fun h => hw' (by rw [hrange]; exact ⟨w, h, rfl⟩)
    apply hnot hwm
    have hj_img : eU.symm ⟨(j.val : ℂ), hj'm⟩ = ⟨(j.val : ℂ), hj⟩ :=
      Subtype.ext (by change fExt.symm (j.val : ℂ) = (j.val : ℂ); exact fExt.symm_apply_eq.mpr hfExt_j.symm)
    have hw_img : eU.symm ⟨fExt w, hw'⟩ = ⟨w, hwm⟩ := Subtype.ext (fExt.symm_apply_apply w)
    rw [← hj_img, ← hw_img]
    rcases hjoin with ⟨p, _⟩; exact ⟨p.map eU.symm.continuous, fun _ => trivial⟩

/-- Transport step of Lemma 2.9: an isotopy keeps the punctures on one side of an arc. -/
lemma joinedIn_arcCompl_of_isotopicFixInf {n : ℕ}
    {f : PuncturedSphere n ≃ₜ PuncturedSphere n} (hf : IsotopicFixInf (Homeomorph.refl _) f)
    {φ : Set.Ioo (0 : ℝ) 1 ≃ₜ Set.Ioo (0 : ℝ) 1}
    (α' α : {α : Set.Ioo (0 : ℝ) 1 → PuncturedSphere n // IsEssentialArc α})
    (hφ : ∀ t, f (α'.1 t) = α.1 (φ t)) (j₁ j₂ : Fin n) :
    (∃ (h₁ : (j₁.val : ℂ) ∉ Set.range (fun t => (α'.1 t).1))
       (h₂ : (j₂.val : ℂ) ∉ Set.range (fun t => (α'.1 t).1)),
      JoinedIn Set.univ (⟨(j₁.val : ℂ), h₁⟩ : {z : ℂ // z ∉ Set.range (fun t => (α'.1 t).1)})
        ⟨(j₂.val : ℂ), h₂⟩) ↔
    (∃ (h₁ : (j₁.val : ℂ) ∉ Set.range (fun t => (α.1 t).1))
       (h₂ : (j₂.val : ℂ) ∉ Set.range (fun t => (α.1 t).1)),
      JoinedIn Set.univ (⟨(j₁.val : ℂ), h₁⟩ : {z : ℂ // z ∉ Set.range (fun t => (α.1 t).1)})
        ⟨(j₂.val : ℂ), h₂⟩) := by
  have hfO : IsOrientPresFixInf f := by rcases hf with ⟨H, _, _, hO, _, h1⟩; rw [← h1]; exact hO 1
  rcases hfO with ⟨fExt, hfExt, _, _, _, _, _⟩
  have hf1 : fExt (j₁.val : ℂ) = (j₁.val : ℂ) := isotopicFixInf_fix_puncture hf hfExt j₁
  have hf2 : fExt (j₂.val : ℂ) = (j₂.val : ℂ) := isotopicFixInf_fix_puncture hf hfExt j₂
  have hrange : Set.range (fun t => (α.1 t).1) = fExt '' Set.range (fun t => (α'.1 t).1) := by
    ext w; simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨(α'.1 (φ.symm t)).1, ⟨φ.symm t, rfl⟩, ?_⟩
      rw [hfExt, hφ, φ.apply_symm_apply]
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      exact ⟨φ t, by rw [← hφ, hfExt]⟩
  let U' := {z : ℂ // z ∉ Set.range (fun t => (α'.1 t).1)}
  let U := {z : ℂ // z ∉ Set.range (fun t => (α.1 t).1)}
  let e : U' ≃ₜ U :=
    { toFun := fun z => ⟨fExt z.1, by rw [hrange]; rintro ⟨w, hw, heq⟩; exact z.2 (fExt.injective heq ▸ hw)⟩
      invFun := fun z => ⟨fExt.symm z.1, fun hw => by
        have hm : z.1 ∈ fExt '' Set.range (fun t => (α'.1 t).1) := ⟨_, hw, fExt.apply_symm_apply _⟩
        rw [← hrange] at hm; exact z.2 hm⟩
      left_inv := fun z => Subtype.ext (fExt.symm_apply_apply z.1)
      right_inv := fun z => Subtype.ext (fExt.apply_symm_apply z.1)
      continuous_toFun := continuous_induced_rng.mpr (fExt.continuous.comp continuous_subtype_val)
      continuous_invFun := continuous_induced_rng.mpr (fExt.symm.continuous.comp continuous_subtype_val) }
  constructor
  · rintro ⟨h₁, h₂, ⟨p, _⟩⟩
    have h₁' : (j₁.val : ℂ) ∉ Set.range (fun t => (α.1 t).1) := by
      rw [← hf1, hrange]; rintro ⟨w, hw, heq⟩; exact h₁ (fExt.injective heq ▸ hw)
    have h₂' : (j₂.val : ℂ) ∉ Set.range (fun t => (α.1 t).1) := by
      rw [← hf2, hrange]; rintro ⟨w, hw, heq⟩; exact h₂ (fExt.injective heq ▸ hw)
    refine ⟨h₁', h₂', ?_⟩
    have he1 : e ⟨(j₁.val : ℂ), h₁⟩ = ⟨(j₁.val : ℂ), h₁'⟩ := Subtype.ext hf1
    have he2 : e ⟨(j₂.val : ℂ), h₂⟩ = ⟨(j₂.val : ℂ), h₂'⟩ := Subtype.ext hf2
    rw [← he1, ← he2]; exact ⟨p.map e.continuous, fun _ => trivial⟩
  · rintro ⟨h₁', h₂', ⟨p, _⟩⟩
    have h₁ : (j₁.val : ℂ) ∉ Set.range (fun t => (α'.1 t).1) := fun h => h₁' (by rw [← hf1, hrange]; exact ⟨_, h, rfl⟩)
    have h₂ : (j₂.val : ℂ) ∉ Set.range (fun t => (α'.1 t).1) := fun h => h₂' (by rw [← hf2, hrange]; exact ⟨_, h, rfl⟩)
    refine ⟨h₁, h₂, ?_⟩
    have he1 : e.symm ⟨(j₁.val : ℂ), h₁'⟩ = ⟨(j₁.val : ℂ), h₁⟩ :=
      Subtype.ext (by change fExt.symm (j₁.val : ℂ) = (j₁.val : ℂ); exact fExt.symm_apply_eq.mpr hf1.symm)
    have he2 : e.symm ⟨(j₂.val : ℂ), h₂'⟩ = ⟨(j₂.val : ℂ), h₂⟩ :=
      Subtype.ext (by change fExt.symm (j₂.val : ℂ) = (j₂.val : ℂ); exact fExt.symm_apply_eq.mpr hf2.symm)
    rw [← he1, ← he2]; exact ⟨p.map e.symm.continuous, fun _ => trivial⟩

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid
