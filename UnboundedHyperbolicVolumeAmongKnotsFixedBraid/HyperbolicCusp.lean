/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Isometries of hyperbolic 3-space, the volume of a cusp, and slope lengths

From the upper half-space definitions in `Defs.lean`:
1. Every `g` with `IsHypIsometry g` preserves the measure `hypVol` (through the Cayley transform to the
   ball model and orthogonal linear maps).
2. A group `Γ` with `IsHyperbolicGroup Γ` and covolume `v` has `0 < v`, and `HasHypVolume X v` gives
   `vol X = v` under `MostowPrasadRigidity`.
3. If `IsHyperbolicGroup Γ`, `Γ` has covolume `v`, and `IsEmbeddedHoroball Γ ω₁ ω₂ h`, then
   `cuspArea ω₁ ω₂ h / 2 ≤ v`.
4. If `h > 0`, `ω₁ ≠ 0`, and `conj ω₁ * ω₂` has positive imaginary part, then for every integer `q` and
   `ε = ±1` the slope `q ω₁ + ε ω₂` has length at least `cuspHeight ω₁ ω₂ h`.
-/

@[expose] public section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid

open MeasureTheory
open scoped Classical ENNReal Pointwise

private instance : Measure.IsAddHaarMeasure (volume : Measure (ℂ × ℝ)) := by
  rw [Measure.volume_eq_prod]; infer_instance

private instance : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) := by
  rw [Measure.volume_eq_prod]; infer_instance

/-! ## 1. Slope length bound from cusp height -/

lemma cuspHeight_le_cuspSlopeLen {ω₁ ω₂ : ℂ} {h : ℝ} (hh : 0 < h) (hω₁ : ω₁ ≠ 0)
    (him : 0 < (starRingEnd ℂ ω₁ * ω₂).im) (q ε : ℤ) (hε : ε = 1 ∨ ε = -1) :
    cuspHeight ω₁ ω₂ h ≤ cuspSlopeLen (q * ω₁ + ε * ω₂) h := by
  have hnorm1 : 0 < ‖ω₁‖ := norm_pos_iff.mpr hω₁
  have hmul : (starRingEnd ℂ ω₁ * (q * ω₁ + ε * ω₂)).im = ε * (starRingEnd ℂ ω₁ * ω₂).im := by
    have h1 : starRingEnd ℂ ω₁ * (q * ω₁ + ε * ω₂) =
        (q : ℂ) * (starRingEnd ℂ ω₁ * ω₁) + (ε : ℂ) * (starRingEnd ℂ ω₁ * ω₂) := by ring
    rw [h1, Complex.add_im]
    have hreal : ((q : ℂ) * (starRingEnd ℂ ω₁ * ω₁)).im = 0 := by
      have : starRingEnd ℂ ω₁ * ω₁ = ((Complex.normSq ω₁ : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj]
      rw [this, show ((q : ℂ) * ((Complex.normSq ω₁ : ℝ) : ℂ)) = (((q : ℝ) * Complex.normSq ω₁ : ℝ) : ℂ) by
        push_cast; rfl, Complex.ofReal_im]
    rw [hreal, zero_add]
    rw [show (ε : ℂ) = ((ε : ℝ) : ℂ) by norm_cast, Complex.im_ofReal_mul]
  have habs : |(starRingEnd ℂ ω₁ * (q * ω₁ + ε * ω₂)).im| = (starRingEnd ℂ ω₁ * ω₂).im := by
    rw [hmul, abs_mul, abs_of_pos him]
    rcases hε with rfl | rfl <;> norm_num
  have hle : (starRingEnd ℂ ω₁ * ω₂).im ≤ ‖ω₁‖ * ‖q * ω₁ + ε * ω₂‖ := by
    rw [← habs]
    calc |(starRingEnd ℂ ω₁ * (q * ω₁ + ε * ω₂)).im|
        ≤ ‖starRingEnd ℂ ω₁ * (q * ω₁ + ε * ω₂)‖ := Complex.abs_im_le_norm _
      _ = ‖ω₁‖ * ‖q * ω₁ + ε * ω₂‖ := by rw [norm_mul, Complex.norm_conj]
  unfold cuspHeight cuspArea cuspSlopeLen
  rw [div_div_div_eq, div_le_div_iff₀ (by positivity) hh]
  nlinarith [sq_pos_of_pos hh]

/-! ## 2. Countability of discrete groups in `H3` -/

lemma countable_of_isHyperbolicGroup {Γ : Subgroup (Equiv.Perm H3)} (hΓ : IsHyperbolicGroup Γ) :
    Countable Γ := by
  let p₀ : H3 := ⟨(0, 1), one_pos⟩
  let box : ℕ → Set H3 := fun n =>
    {p : H3 | ‖p.1.1‖ ≤ (n + 1 : ℝ) ∧ p.1.2 ∈ Set.Icc (1 / (n + 1 : ℝ)) (n + 1 : ℝ)}
  have hcomp : ∀ n : ℕ, IsCompact (box n) := by
    intro n
    rw [Subtype.isCompact_iff]
    have h1 : IsCompact (Metric.closedBall (0 : ℂ) (n + 1 : ℝ)) := isCompact_closedBall 0 _
    have h2 : IsCompact (Set.Icc (1 / (n + 1 : ℝ)) (n + 1 : ℝ)) := isCompact_Icc
    convert h1.prod h2 using 1
    ext ⟨z, t⟩
    simp only [Set.mem_image, Set.mem_setOf_eq, Subtype.exists, Set.mem_prod,
      Metric.mem_closedBall, dist_zero_right, box]
    constructor
    · rintro ⟨a, ha, ⟨hz, ht⟩, heq⟩; cases heq; exact ⟨hz, ht⟩
    · rintro ⟨hz, ht⟩
      have hpos : 0 < t := lt_of_lt_of_le (by positivity) ht.1
      exact ⟨(z, t), hpos, ⟨hz, ht⟩, rfl⟩
  have hmem : ∀ g : Γ, ∃ n : ℕ, (g.1 '' box n ∩ box n).Nonempty := by
    intro g
    let q := g.1 p₀
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt ‖q.1.1‖
    obtain ⟨n₂, hn₂⟩ := exists_nat_gt q.1.2
    obtain ⟨n₃, hn₃⟩ := exists_nat_gt (q.1.2)⁻¹
    let n := max n₁ (max n₂ n₃)
    refine ⟨n, q, ⟨p₀, ?_, rfl⟩, ?_⟩
    · refine ⟨by simp [p₀]; positivity, ?_, ?_⟩
      · simp only [p₀]; rw [div_le_one (by positivity)]; linarith
      · simp only [p₀]; linarith
    · have h1 : (n₁ : ℝ) ≤ n := Nat.cast_le.mpr (le_max_left _ _)
      have h2 : (n₂ : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_left _ _).trans (le_max_right _ _))
      have h3 : (n₃ : ℝ) ≤ n := Nat.cast_le.mpr ((le_max_right _ _).trans (le_max_right _ _))
      refine ⟨by linarith, ?_, by linarith⟩
      rw [div_le_iff₀ (by positivity)]
      have hpos : 0 < q.1.2 := q.2
      have hinv : (q.1.2)⁻¹ < (n : ℝ) + 1 := by linarith
      have := mul_lt_mul_of_pos_left hinv hpos
      rw [mul_inv_cancel₀ hpos.ne'] at this
      linarith
  have hsub : (Set.univ : Set Γ) ⊆ ⋃ n : ℕ,
      {g : Γ | g.1 ∈ {γ : Equiv.Perm H3 | γ ∈ Γ ∧ (γ '' box n ∩ box n).Nonempty}} := by
    intro g _
    rcases hmem g with ⟨n, hn⟩
    exact Set.mem_iUnion.mpr ⟨n, g.2, hn⟩
  have hcnt : (Set.univ : Set Γ).Countable := by
    refine (Set.countable_iUnion fun n => ?_).mono hsub
    exact ((hΓ.2.2 (box n) (hcomp n)).preimage Subtype.val_injective.injOn).countable
  exact Set.countable_univ_iff.mp hcnt

/-! ## 3. Cayley transform `H3 ≃ B³` and measure preservation of hyperbolic isometries -/

/-- Upper half-space `{(z, t) ∈ ℂ × ℝ : t > 0}` as a subset of `ℂ × ℝ`. -/
def h3Set : Set (ℂ × ℝ) := {p : ℂ × ℝ | 0 < p.2}

/-- Open unit ball `{(w, s) ∈ ℂ × ℝ : ‖w‖² + s² < 1}` in `ℂ × ℝ`. -/
def ball3Set : Set (ℂ × ℝ) := {q : ℂ × ℝ | ‖q.1‖ ^ 2 + q.2 ^ 2 < 1}

/-- Cayley transform from upper half-space to the open unit ball in `ℂ × ℝ`. -/
noncomputable def cayley (p : ℂ × ℝ) : ℂ × ℝ :=
  let D := ‖p.1‖ ^ 2 + (p.2 + 1) ^ 2
  (((2 / D : ℝ) : ℂ) * p.1, (‖p.1‖ ^ 2 + p.2 ^ 2 - 1) / D)

/-- Inverse Cayley transform from the open unit ball to upper half-space. -/
noncomputable def cayleyInv (q : ℂ × ℝ) : ℂ × ℝ :=
  let E := ‖q.1‖ ^ 2 + (1 - q.2) ^ 2
  (((2 / E : ℝ) : ℂ) * q.1, (1 - ‖q.1‖ ^ 2 - q.2 ^ 2) / E)

private lemma cayley_denom_pos {p : ℂ × ℝ} (hp : 0 < p.2) : 0 < ‖p.1‖ ^ 2 + (p.2 + 1) ^ 2 := by
  nlinarith [sq_nonneg ‖p.1‖]

private lemma cayleyInv_denom_pos {q : ℂ × ℝ} (hq : ‖q.1‖ ^ 2 + q.2 ^ 2 < 1) :
    0 < ‖q.1‖ ^ 2 + (1 - q.2) ^ 2 := by
  have h1 : q.2 < 1 := by nlinarith [sq_nonneg ‖q.1‖, sq_nonneg (q.2 - 1)]
  nlinarith [sq_nonneg ‖q.1‖]

private lemma cayley_one_sub_normSq {p : ℂ × ℝ} (hp : 0 < p.2) :
    1 - (‖(cayley p).1‖ ^ 2 + (cayley p).2 ^ 2) = 4 * p.2 / (‖p.1‖ ^ 2 + (p.2 + 1) ^ 2) := by
  have hD : 0 < ‖p.1‖ ^ 2 + (p.2 + 1) ^ 2 := cayley_denom_pos hp
  simp only [cayley, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos two_pos hD)]
  field_simp [hD.ne']
  ring

private lemma cayley_mem_ball {p : ℂ × ℝ} (hp : 0 < p.2) : cayley p ∈ ball3Set := by
  have h := cayley_one_sub_normSq hp
  have hD := cayley_denom_pos hp
  have : 0 < 4 * p.2 / (‖p.1‖ ^ 2 + (p.2 + 1) ^ 2) := by positivity
  change ‖(cayley p).1‖ ^ 2 + (cayley p).2 ^ 2 < 1
  linarith

private lemma cayleyInv_mem_h3 {q : ℂ × ℝ} (hq : q ∈ ball3Set) : cayleyInv q ∈ h3Set := by
  have hE := cayleyInv_denom_pos hq
  change 0 < (1 - ‖q.1‖ ^ 2 - q.2 ^ 2) / (‖q.1‖ ^ 2 + (1 - q.2) ^ 2)
  exact div_pos (by linarith [show ‖q.1‖ ^ 2 + q.2 ^ 2 < 1 from hq]) hE

private lemma cayleyInv_cayley {p : ℂ × ℝ} (hp : 0 < p.2) : cayleyInv (cayley p) = p := by
  have hD : 0 < ‖p.1‖ ^ 2 + (p.2 + 1) ^ 2 := cayley_denom_pos hp
  have hE : ‖(cayley p).1‖ ^ 2 + (1 - (cayley p).2) ^ 2 = 4 / (‖p.1‖ ^ 2 + (p.2 + 1) ^ 2) := by
    simp only [cayley, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos two_pos hD)]
    field_simp [hD.ne']; ring
  have hnum : 1 - ‖(cayley p).1‖ ^ 2 - (cayley p).2 ^ 2 = 4 * p.2 / (‖p.1‖ ^ 2 + (p.2 + 1) ^ 2) := by
    linarith [cayley_one_sub_normSq hp]
  apply Prod.ext
  · change (((2 / (‖(cayley p).1‖ ^ 2 + (1 - (cayley p).2) ^ 2) : ℝ) : ℂ) * (cayley p).1) = p.1
    rw [hE]
    simp only [cayley, ← mul_assoc]
    have hc : (((2 / (4 / (‖p.1‖ ^ 2 + (p.2 + 1) ^ 2)) : ℝ) : ℂ) *
        ((2 / (‖p.1‖ ^ 2 + (p.2 + 1) ^ 2) : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_mul]; norm_cast; field_simp [hD.ne']; norm_num
    rw [hc, one_mul]
  · change (1 - ‖(cayley p).1‖ ^ 2 - (cayley p).2 ^ 2) / (‖(cayley p).1‖ ^ 2 + (1 - (cayley p).2) ^ 2) = p.2
    rw [hE, hnum]; field_simp [hD.ne']

private lemma cayley_cayleyInv {q : ℂ × ℝ} (hq : q ∈ ball3Set) : cayley (cayleyInv q) = q := by
  have hE : 0 < ‖q.1‖ ^ 2 + (1 - q.2) ^ 2 := cayleyInv_denom_pos hq
  have hD : ‖(cayleyInv q).1‖ ^ 2 + ((cayleyInv q).2 + 1) ^ 2 = 4 / (‖q.1‖ ^ 2 + (1 - q.2) ^ 2) := by
    simp only [cayleyInv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos two_pos hE)]
    field_simp [hE.ne']; ring
  have hnum : ‖(cayleyInv q).1‖ ^ 2 + (cayleyInv q).2 ^ 2 - 1 = 4 * q.2 / (‖q.1‖ ^ 2 + (1 - q.2) ^ 2) := by
    simp only [cayleyInv, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (div_pos two_pos hE)]
    field_simp [hE.ne']; ring
  apply Prod.ext
  · change (((2 / (‖(cayleyInv q).1‖ ^ 2 + ((cayleyInv q).2 + 1) ^ 2) : ℝ) : ℂ) * (cayleyInv q).1) = q.1
    rw [hD]
    simp only [cayleyInv, ← mul_assoc]
    have hc : (((2 / (4 / (‖q.1‖ ^ 2 + (1 - q.2) ^ 2)) : ℝ) : ℂ) *
        ((2 / (‖q.1‖ ^ 2 + (1 - q.2) ^ 2) : ℝ) : ℂ)) = 1 := by
      rw [← Complex.ofReal_mul]; norm_cast; field_simp [hE.ne']; norm_num
    rw [hc, one_mul]
  · change (‖(cayleyInv q).1‖ ^ 2 + (cayleyInv q).2 ^ 2 - 1) /
      (‖(cayleyInv q).1‖ ^ 2 + ((cayleyInv q).2 + 1) ^ 2) = q.2
    rw [hD, hnum]; field_simp [hE.ne']

private lemma cayley_dist_identity {p q : ℂ × ℝ} (hp : 0 < p.2) (hq : 0 < q.2) :
    (‖(cayley p).1 - (cayley q).1‖ ^ 2 + ((cayley p).2 - (cayley q).2) ^ 2) /
      ((1 - (‖(cayley p).1‖ ^ 2 + (cayley p).2 ^ 2)) *
       (1 - (‖(cayley q).1‖ ^ 2 + (cayley q).2 ^ 2))) =
    (‖p.1 - q.1‖ ^ 2 + (p.2 - q.2) ^ 2) / (4 * p.2 * q.2) := by
  have hD₁ : 0 < ‖p.1‖ ^ 2 + (p.2 + 1) ^ 2 := cayley_denom_pos hp
  have hD₂ : 0 < ‖q.1‖ ^ 2 + (q.2 + 1) ^ 2 := cayley_denom_pos hq
  rw [cayley_one_sub_normSq hp, cayley_one_sub_normSq hq]
  have hsub : ‖(cayley p).1 - (cayley q).1‖ ^ 2 =
      (2 / (‖p.1‖ ^ 2 + (p.2 + 1) ^ 2)) ^ 2 * ‖p.1‖ ^ 2 +
        (2 / (‖q.1‖ ^ 2 + (q.2 + 1) ^ 2)) ^ 2 * ‖q.1‖ ^ 2 -
        2 * (2 / (‖p.1‖ ^ 2 + (p.2 + 1) ^ 2)) * (2 / (‖q.1‖ ^ 2 + (q.2 + 1) ^ 2)) *
          (p.1.re * q.1.re + p.1.im * q.1.im) := by
    simp only [cayley, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    ring
  have hpq : ‖p.1 - q.1‖ ^ 2 = ‖p.1‖ ^ 2 + ‖q.1‖ ^ 2 - 2 * (p.1.re * q.1.re + p.1.im * q.1.im) := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
  rw [hsub, hpq]
  simp only [cayley]
  field_simp [hD₁.ne', hD₂.ne', hp.ne', hq.ne']
  ring

private def r3Inner (u v : ℂ × ℝ) : ℝ :=
  u.1.re * v.1.re + u.1.im * v.1.im + u.2 * v.2

private lemma r3Inner_self (u : ℂ × ℝ) : r3Inner u u = ‖u.1‖ ^ 2 + u.2 ^ 2 := by
  simp only [r3Inner, Complex.sq_norm, Complex.normSq_apply]; ring

private lemma r3Inner_sub_self (u v : ℂ × ℝ) :
    ‖u.1 - v.1‖ ^ 2 + (u.2 - v.2) ^ 2 =
      (‖u.1‖ ^ 2 + u.2 ^ 2) + (‖v.1‖ ^ 2 + v.2 ^ 2) - 2 * r3Inner u v := by
  simp only [r3Inner, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring

private def toR3 : (ℂ × ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun p := ![p.1.re, p.1.im, p.2]
  invFun v := (⟨v 0, v 1⟩, v 2)
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' r p := by ext i; fin_cases i <;> simp
  left_inv p := by apply Prod.ext <;> [apply Complex.ext; rfl] <;> simp
  right_inv v := by ext i; fin_cases i <;> simp

private lemma toR3_apply (p : ℂ × ℝ) : toR3 p = ![p.1.re, p.1.im, p.2] := rfl
private lemma toR3_symm_apply (v : Fin 3 → ℝ) : toR3.symm v = (⟨v 0, v 1⟩, v 2) := rfl

private lemma hasFDerivAt_cayley {p : ℂ × ℝ} (hp : 0 < p.2) :
    ∃ L : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ), HasFDerivAt cayley L p ∧
      |LinearMap.det L.toLinearMap| = 8 / (‖p.1‖ ^ 2 + (p.2 + 1) ^ 2) ^ 3 := by
  set x := p.1.re; set y := p.1.im; set s := p.2 + 1
  set D := x ^ 2 + y ^ 2 + s ^ 2
  have hDeq : D = ‖p.1‖ ^ 2 + (p.2 + 1) ^ 2 := by
    simp only [D, x, y, s, Complex.sq_norm, Complex.normSq_apply]; ring
  have hD : 0 < D := by rw [hDeq]; exact cayley_denom_pos hp
  -- Coordinate CLMs
  let fx : (ℂ × ℝ) →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  let fy : (ℂ × ℝ) →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)
  let ft : (ℂ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℂ ℝ
  have hDx : HasFDerivAt (fun q : ℂ × ℝ => fx q * fx q + fy q * fy q + (ft q + 1) * (ft q + 1))
      ((2 * x) • fx + (2 * y) • fy + (2 * s) • ft) p := by
    have h1 : HasFDerivAt (fun q => fx q * fx q) ((2 * fx p) • fx) p := by
      have hm := (fx.hasFDerivAt (x := p)).mul (fx.hasFDerivAt (x := p))
      convert hm using 1
      apply ContinuousLinearMap.ext; intro v; simp [smul_eq_mul]; ring
    have h2 : HasFDerivAt (fun q => fy q * fy q) ((2 * fy p) • fy) p := by
      have hm := (fy.hasFDerivAt (x := p)).mul (fy.hasFDerivAt (x := p))
      convert hm using 1
      apply ContinuousLinearMap.ext; intro v; simp [smul_eq_mul]; ring
    have h3 : HasFDerivAt (fun q => (ft q + 1) * (ft q + 1)) ((2 * (ft p + 1)) • ft) p := by
      have ha : HasFDerivAt (fun q => ft q + 1) ft p := (ft.hasFDerivAt (x := p)).add_const 1
      have hm := ha.mul ha
      convert hm using 1
      apply ContinuousLinearMap.ext; intro v; simp [smul_eq_mul]; ring
    exact (h1.add h2).add h3
  have hN3 : HasFDerivAt (fun q : ℂ × ℝ => fx q * fx q + fy q * fy q + ft q * ft q - 1)
      ((2 * x) • fx + (2 * y) • fy + (2 * p.2) • ft) p := by
    have h1 : HasFDerivAt (fun q => fx q * fx q) ((2 * fx p) • fx) p := by
      have hm := (fx.hasFDerivAt (x := p)).mul (fx.hasFDerivAt (x := p))
      convert hm using 1
      apply ContinuousLinearMap.ext; intro v; simp [smul_eq_mul]; ring
    have h2 : HasFDerivAt (fun q => fy q * fy q) ((2 * fy p) • fy) p := by
      have hm := (fy.hasFDerivAt (x := p)).mul (fy.hasFDerivAt (x := p))
      convert hm using 1
      apply ContinuousLinearMap.ext; intro v; simp [smul_eq_mul]; ring
    have h3 : HasFDerivAt (fun q => ft q * ft q) ((2 * ft p) • ft) p := by
      have hm := (ft.hasFDerivAt (x := p)).mul (ft.hasFDerivAt (x := p))
      convert hm using 1
      apply ContinuousLinearMap.ext; intro v; simp [smul_eq_mul]; ring
    exact ((h1.add h2).add h3).sub_const 1
  have hDp_ne : fx p * fx p + fy p * fy p + (ft p + 1) * (ft p + 1) ≠ 0 := by
    have : fx p * fx p + fy p * fy p + (ft p + 1) * (ft p + 1) = D := by
      change p.1.re * p.1.re + p.1.im * p.1.im + (p.2 + 1) * (p.2 + 1) = D
      simp only [D, x, y, s]; ring
    rw [this]; exact hD.ne'
  have hDxInv := (hasFDerivAt_inv hDp_ne).comp p hDx
  have hf1 := ((fx.hasFDerivAt (x := p)).const_mul 2).mul hDxInv
  have hf2 := ((fy.hasFDerivAt (x := p)).const_mul 2).mul hDxInv
  have hf3 := hN3.mul hDxInv
  -- Assemble the derivative CLM
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    (2 / D ^ 2) • !![D - 2 * x ^ 2, -2 * x * y, -2 * x * s;
                     -2 * x * y, D - 2 * y ^ 2, -2 * y * s;
                     2 * x * s, 2 * y * s, 2 * s ^ 2 - D]
  let Llin : (ℂ × ℝ) →ₗ[ℝ] (ℂ × ℝ) :=
    toR3.symm.toLinearMap.comp ((Matrix.toLin' M).comp toR3.toLinearMap)
  let L : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ) := Llin.toContinuousLinearMap
  have hL : HasFDerivAt cayley L p := by
    have hprod := ((Complex.equivRealProdCLM.symm.hasFDerivAt.comp p (hf1.prodMk hf2)).prodMk hf3)
    have hfun_eq : cayley = fun q =>
        (Complex.equivRealProdCLM.symm
          ((2 * fx q) * (fx q * fx q + fy q * fy q + (ft q + 1) * (ft q + 1))⁻¹,
           (2 * fy q) * (fx q * fx q + fy q * fy q + (ft q + 1) * (ft q + 1))⁻¹),
         (fx q * fx q + fy q * fy q + ft q * ft q - 1) *
           (fx q * fx q + fy q * fy q + (ft q + 1) * (ft q + 1))⁻¹) := by
      funext q
      have hDq : fx q * fx q + fy q * fy q + (ft q + 1) * (ft q + 1) = ‖q.1‖ ^ 2 + (q.2 + 1) ^ 2 := by
        change q.1.re * q.1.re + q.1.im * q.1.im + (q.2 + 1) * (q.2 + 1) = _
        simp only [Complex.sq_norm, Complex.normSq_apply]; ring
      have hNq : fx q * fx q + fy q * fy q + ft q * ft q - 1 = ‖q.1‖ ^ 2 + q.2 ^ 2 - 1 := by
        change q.1.re * q.1.re + q.1.im * q.1.im + q.2 * q.2 - 1 = _
        simp only [Complex.sq_norm, Complex.normSq_apply]; ring
      apply Prod.ext
      · apply Complex.ext
        · rw [hDq]
          simp only [cayley, Complex.equivRealProdCLM_symm_apply, Complex.add_re,
            Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.re_ofReal_mul, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofReal_re,
            mul_zero, zero_mul, mul_one, sub_zero, add_zero, fx,
            ContinuousLinearMap.comp_apply, Complex.reCLM_apply, ContinuousLinearMap.coe_fst',
            div_eq_mul_inv]
          ring
        · rw [hDq]
          simp only [cayley, Complex.equivRealProdCLM_symm_apply, Complex.add_im,
            Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
            Complex.im_ofReal_mul, Complex.re_ofNat, Complex.im_ofNat, Complex.div_ofReal_im,
            mul_zero, zero_mul, mul_one, add_zero, zero_add, fy,
            ContinuousLinearMap.comp_apply, Complex.imCLM_apply, ContinuousLinearMap.coe_fst',
            div_eq_mul_inv]
          ring
      · rw [hDq, hNq]; simp only [cayley, div_eq_mul_inv]
    have hprod' : HasFDerivAt cayley _ p := hfun_eq.symm ▸ hprod
    convert hprod' using 1
    apply ContinuousLinearMap.ext; intro v
    have hDdef : D = x ^ 2 + y ^ 2 + s ^ 2 := rfl
    have hsdef : s = p.2 + 1 := rfl
    have hDval : p.1.re * p.1.re + p.1.im * p.1.im + (p.2 + 1) * (p.2 + 1) = D := by
      rw [hDdef, hsdef]; ring
    apply Prod.ext
    · apply Complex.ext
      · simp only [L, Llin, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
          LinearEquiv.coe_coe, toR3_apply, toR3_symm_apply, Prod.fst, Prod.snd,
          Matrix.toLin'_apply, M, Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          Matrix.head_fin_const, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, Complex.equivRealProdCLM_symm_apply,
          ContinuousLinearMap.toSpanSingleton_apply,
          ContinuousLinearMap.coe_smul', ContinuousLinearMap.add_apply,
          ContinuousLinearMap.sub_apply, Function.comp_apply, fx, fy, ft, Complex.reCLM_apply,
          Complex.imCLM_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          smul_eq_mul, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero]
        rw [hDval]; field_simp [hD.ne']; rw [hDdef, hsdef]; dsimp [x, y]; ring
      · simp only [L, Llin, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
          LinearEquiv.coe_coe, toR3_apply, toR3_symm_apply, Prod.fst, Prod.snd,
          Matrix.toLin'_apply, M, Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
          Matrix.head_fin_const, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearEquiv.coe_coe, Complex.equivRealProdCLM_symm_apply,
          ContinuousLinearMap.toSpanSingleton_apply,
          ContinuousLinearMap.coe_smul', ContinuousLinearMap.add_apply,
          ContinuousLinearMap.sub_apply, Function.comp_apply, fx, fy, ft, Complex.reCLM_apply,
          Complex.imCLM_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
          smul_eq_mul, Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_mul, mul_one, add_zero, zero_add]
        rw [hDval]; field_simp [hD.ne']; rw [hDdef, hsdef]; dsimp [x, y]; ring
    · simp only [L, Llin, LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply,
        LinearEquiv.coe_coe, toR3_apply, toR3_symm_apply,
        Matrix.toLin'_apply, M, Matrix.smul_mulVec, Pi.smul_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Matrix.head_fin_const, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        Complex.equivRealProdCLM_symm_apply, ContinuousLinearMap.toSpanSingleton_apply,
        ContinuousLinearMap.coe_smul', ContinuousLinearMap.add_apply,
        ContinuousLinearMap.sub_apply, Function.comp_apply, fx, fy, ft, Complex.reCLM_apply,
        Complex.imCLM_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        smul_eq_mul]
      rw [hDval]; field_simp [hD.ne']; rw [hDdef, hsdef]; ring
  have hdet : LinearMap.det L.toLinearMap = 8 / D ^ 3 := by
    have h1 : LinearMap.det L.toLinearMap = M.det := by
      have hLeq : L.toLinearMap = toR3.symm.toLinearMap.comp ((Matrix.toLin' M).comp toR3.symm.symm.toLinearMap) := rfl
      rw [hLeq, LinearMap.det_conj (Matrix.toLin' M) toR3.symm, LinearMap.det_toLin']
    rw [h1]
    simp only [M, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_three, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const]
    have hDdef : D = x ^ 2 + y ^ 2 + s ^ 2 := rfl
    field_simp [hD.ne']
    rw [hDdef]; ring
  exact ⟨L, hL, by rw [hdet, abs_of_pos (by positivity), hDeq]⟩

/-- Hyperbolic volume measure on `ℂ × ℝ` supported on `h3Set` with density `t⁻³`. -/
private noncomputable def hypVolAmbient : Measure (ℂ × ℝ) :=
  (volume : Measure (ℂ × ℝ)).withDensity fun p =>
    Set.indicator h3Set (fun p => ENNReal.ofReal (1 / p.2 ^ 3)) p

/-- Poincaré ball hyperbolic volume measure on `ℂ × ℝ` supported on `ball3Set` with density
`8 / (1 - (‖q.1‖² + q.2²))³` there. -/
private noncomputable def ballVolAmbient : Measure (ℂ × ℝ) :=
  (volume : Measure (ℂ × ℝ)).withDensity fun q =>
    Set.indicator ball3Set (fun q => ENNReal.ofReal (8 / (1 - (‖q.1‖ ^ 2 + q.2 ^ 2)) ^ 3)) q

private lemma hypVol_apply_eq {s : Set H3} (hs : MeasurableSet s) :
    hypVol s = hypVolAmbient (Subtype.val '' s) := by
  have hh3 : MeasurableSet h3Set := isOpen_lt continuous_const continuous_snd |>.measurableSet
  have hme : MeasurableEmbedding (Subtype.val : H3 → ℂ × ℝ) := MeasurableEmbedding.subtype_coe hh3
  have himg : MeasurableSet (Subtype.val '' s) := hme.measurableSet_image.mpr hs
  have hf_meas : Measurable (Set.indicator h3Set (fun p : ℂ × ℝ => ENNReal.ofReal (1 / p.2 ^ 3))) :=
    (by fun_prop : Measurable fun p : ℂ × ℝ => ENNReal.ofReal (1 / p.2 ^ 3)).indicator hh3
  unfold hypVol hypVolAmbient
  rw [withDensity_apply _ hs, withDensity_apply _ himg]
  have hmap := setLIntegral_map (μ := Measure.comap (Subtype.val : H3 → ℂ × ℝ) volume) himg hf_meas hme.measurable
  have hmc : Measure.map (Subtype.val : H3 → ℂ × ℝ) (Measure.comap Subtype.val volume) =
      (volume : Measure (ℂ × ℝ)).restrict h3Set := map_comap_subtype_coe hh3 volume
  rw [hmc, Measure.restrict_restrict_of_subset (by rintro _ ⟨q, _, rfl⟩; exact q.2),
    Set.preimage_image_eq s Subtype.val_injective] at hmap
  rw [hmap]
  refine setLIntegral_congr_fun hs fun q _ => ?_
  rw [Set.indicator_of_mem (show q.1 ∈ h3Set from q.2)]

private lemma ballVolAmbient_cayley_image {s : Set (ℂ × ℝ)} (hs : MeasurableSet s) (hsub : s ⊆ h3Set) :
    ballVolAmbient (cayley '' s) = hypVolAmbient s := by
  have hf'_h3 : ∀ p : ℂ × ℝ, ∃ L : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ),
      (0 < p.2 → HasFDerivAt cayley L p ∧
        |LinearMap.det L.toLinearMap| = 8 / (‖p.1‖ ^ 2 + (p.2 + 1) ^ 2) ^ 3) := fun p => by
    by_cases hp : 0 < p.2
    · rcases hasFDerivAt_cayley hp with ⟨L, hL, hd⟩; exact ⟨L, fun _ => ⟨hL, hd⟩⟩
    · exact ⟨0, fun h => False.elim (hp h)⟩
  choose dCay hdCay using hf'_h3
  have hinj : Set.InjOn cayley s := fun p hp q hq heq => by
    have h1 := congrArg cayleyInv heq
    rwa [cayleyInv_cayley (hsub hp), cayleyInv_cayley (hsub hq)] at h1
  have hderiv : ∀ p ∈ s, HasFDerivWithinAt cayley (dCay p) s p := fun p hp =>
    (hdCay p (hsub hp)).1.hasFDerivWithinAt
  have himg_meas : MeasurableSet (cayley '' s) :=
    measurable_image_of_fderivWithin hs hderiv hinj
  unfold ballVolAmbient hypVolAmbient
  rw [withDensity_apply _ himg_meas, withDensity_apply _ hs]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs hderiv hinj]
  refine setLIntegral_congr_fun hs fun p hp => ?_
  have hp2 : 0 < p.2 := hsub hp
  have hD : 0 < ‖p.1‖ ^ 2 + (p.2 + 1) ^ 2 := cayley_denom_pos hp2
  rw [(hdCay p hp2).2, Set.indicator_of_mem (cayley_mem_ball hp2), Set.indicator_of_mem (show p ∈ h3Set from hp2),
    cayley_one_sub_normSq hp2, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [hD.ne', hp2.ne']
  ring

/-- Hyperbolic dilation `(z, t) ↦ (r z, r t)` on `H3` for `r > 0`. -/
private noncomputable def hypDilate (r : ℝ) (hr : 0 < r) : Equiv.Perm H3 where
  toFun p := ⟨((r : ℂ) * p.1.1, r * p.1.2), mul_pos hr p.2⟩
  invFun p := ⟨((r⁻¹ : ℂ) * p.1.1, r⁻¹ * p.1.2), mul_pos (inv_pos.mpr hr) p.2⟩
  left_inv p := Subtype.ext (Prod.ext (by dsimp only; rw [← mul_assoc]; norm_cast; rw [inv_mul_cancel₀ hr.ne', Complex.ofReal_one, one_mul])
    (by dsimp only; rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]))
  right_inv p := Subtype.ext (Prod.ext (by dsimp only; rw [← mul_assoc]; norm_cast; rw [mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_mul])
    (by dsimp only; rw [← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]))

private lemma isHypIsometry_hypTrans (ω : ℂ) : IsHypIsometry (hypTrans ω) := fun p q => by
  simp only [hypDist, hypTrans, Equiv.coe_fn_mk, add_sub_add_right_eq_sub]

private lemma isHypIsometry_hypDilate (r : ℝ) (hr : 0 < r) : IsHypIsometry (hypDilate r hr) := fun p q => by
  have hnr : ‖(r : ℂ)‖ = r := (Complex.norm_real r).trans (abs_of_pos hr)
  simp only [hypDist, hypDilate, Equiv.coe_fn_mk, ← mul_sub, norm_mul, hnr]
  congr 2
  field_simp [hr.ne', p.2.ne', q.2.ne']

private lemma measurePreserving_hypTrans (ω : ℂ) :
    MeasurePreserving (hypTrans ω) hypVol hypVol := by
  have hh3 : MeasurableSet h3Set := isOpen_lt continuous_const continuous_snd |>.measurableSet
  have hme : MeasurableEmbedding (Subtype.val : H3 → ℂ × ℝ) := MeasurableEmbedding.subtype_coe hh3
  have hmeas : Measurable (hypTrans ω) := by
    refine Continuous.measurable (Continuous.subtype_mk ?_ _)
    exact ((continuous_fst.comp continuous_subtype_val).add continuous_const).prodMk
      (continuous_snd.comp continuous_subtype_val)
  have hmeasInv : Measurable (hypTrans ω).symm := by
    refine Continuous.measurable (Continuous.subtype_mk ?_ _)
    exact ((continuous_fst.comp continuous_subtype_val).sub continuous_const).prodMk
      (continuous_snd.comp continuous_subtype_val)
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs]
  have hpre : MeasurableSet (hypTrans ω ⁻¹' s) := hmeas hs
  rw [hypVol_apply_eq hpre, hypVol_apply_eq hs]
  have himg_eq : Subtype.val '' (hypTrans ω ⁻¹' s) =
      (fun p : ℂ × ℝ => p + (-ω, 0)) '' (Subtype.val '' s) := by
    ext ⟨z, t⟩
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists]
    constructor
    · rintro ⟨a, ha, hmem, hEq⟩
      cases hEq
      refine ⟨(z + ω, t), ⟨(z + ω, t), ha, hmem, rfl⟩, ?_⟩
      apply Prod.ext <;> simp
    · rintro ⟨_, ⟨a, ha, hmem, rfl⟩, hpair⟩
      have h1 : a.1 - ω = z := by have := congrArg Prod.fst hpair; simpa [sub_eq_add_neg] using this
      have h2 : a.2 = t := by have := congrArg Prod.snd hpair; simpa using this
      subst h2
      refine ⟨(z, a.2), ha, ?_, rfl⟩
      change hypTrans ω ⟨(z, a.2), ha⟩ ∈ s
      have heq : hypTrans ω ⟨(z, a.2), ha⟩ = ⟨a, ha⟩ := Subtype.ext (Prod.ext (by
        change z + ω = a.1; rw [← h1]; ring) rfl)
      rw [heq]; exact hmem
  rw [himg_eq]
  have himg_s : MeasurableSet (Subtype.val '' s) := hme.measurableSet_image.mpr hs
  have hmp : MeasurePreserving (fun p : ℂ × ℝ => p + (-ω, 0)) volume volume := by
    rw [Measure.volume_eq_prod]
    convert (measurePreserving_add_right (volume : Measure ℂ) (-ω)).prod
      (MeasurePreserving.id (volume : Measure ℝ)) using 1
    funext ⟨z, t⟩; simp [Prod.map]
  have himg_t : MeasurableSet ((fun p : ℂ × ℝ => p + (-ω, 0)) '' (Subtype.val '' s)) := by
    rw [Set.image_add_right]; exact himg_s.preimage (measurable_add_const _)
  have hf_meas : Measurable (Set.indicator h3Set (fun p : ℂ × ℝ => ENNReal.ofReal (1 / p.2 ^ 3))) :=
    (by fun_prop : Measurable fun p : ℂ × ℝ => ENNReal.ofReal (1 / p.2 ^ 3)).indicator hh3
  unfold hypVolAmbient
  rw [withDensity_apply _ himg_t, withDensity_apply _ himg_s]
  have hset := setLIntegral_map (μ := (volume : Measure (ℂ × ℝ))) himg_t hf_meas hmp.measurable
  rw [hmp.map_eq, Set.preimage_image_eq _ (add_left_injective (-ω, 0))] at hset
  rw [hset]
  refine setLIntegral_congr_fun himg_s fun p _ => ?_
  by_cases hp : 0 < p.2 <;> simp [h3Set, hp]

private lemma measurePreserving_hypDilate (r : ℝ) (hr : 0 < r) :
    MeasurePreserving (hypDilate r hr) hypVol hypVol := by
  have hh3 : MeasurableSet h3Set := isOpen_lt continuous_const continuous_snd |>.measurableSet
  have hme : MeasurableEmbedding (Subtype.val : H3 → ℂ × ℝ) := MeasurableEmbedding.subtype_coe hh3
  have hmeas : Measurable (hypDilate r hr) :=
    (Continuous.subtype_mk (((continuous_const.mul (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_const.mul (continuous_snd.comp continuous_subtype_val)))) _).measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs]
  have hpre : MeasurableSet (hypDilate r hr ⁻¹' s) := hmeas hs
  rw [hypVol_apply_eq hpre, hypVol_apply_eq hs]
  let L : (ℂ × ℝ) →ₗ[ℝ] (ℂ × ℝ) := r⁻¹ • LinearMap.id
  have hdetL : |LinearMap.det L| = (r⁻¹) ^ 3 := by
    have h1 : LinearMap.det L = LinearMap.det (toR3.toLinearMap.comp (L.comp toR3.symm.toLinearMap)) :=
      (LinearMap.det_conj L toR3).symm
    have h2 : toR3.toLinearMap.comp (L.comp toR3.symm.toLinearMap) = r⁻¹ • LinearMap.id := by
      ext v i; simp [L]
    rw [h1, h2, LinearMap.det_smul, LinearMap.det_id, mul_one, Module.finrank_fin_fun,
      abs_of_pos (by positivity)]
  have himg_eq : Subtype.val '' (hypDilate r hr ⁻¹' s) = L '' (Subtype.val '' s) := by
    ext ⟨z, t⟩
    simp only [Set.mem_image, Set.mem_preimage, Subtype.exists, L, LinearMap.smul_apply,
      LinearMap.id_apply, Prod.smul_mk, Complex.real_smul, smul_eq_mul]
    constructor
    · rintro ⟨a, ha, hmem, hEq⟩
      cases hEq
      refine ⟨((r : ℂ) * z, r * t), ⟨((r : ℂ) * z, r * t), mul_pos hr ha, hmem, rfl⟩, ?_⟩
      apply Prod.ext
      · change ((r⁻¹ : ℝ) : ℂ) * ((r : ℂ) * z) = z
        rw [← mul_assoc]; norm_cast; rw [inv_mul_cancel₀ hr.ne', Complex.ofReal_one, one_mul]
      · change r⁻¹ * (r * t) = t
        rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    · rintro ⟨_, ⟨a, ha, hmem, rfl⟩, hpair⟩
      have h1 : ((r⁻¹ : ℝ) : ℂ) * a.1 = z := congrArg Prod.fst hpair
      have h2 : r⁻¹ * a.2 = t := congrArg Prod.snd hpair
      have ht : 0 < t := h2 ▸ mul_pos (inv_pos.mpr hr) ha
      refine ⟨(z, t), ht, ?_, rfl⟩
      have heq : hypDilate r hr ⟨(z, t), ht⟩ = ⟨a, ha⟩ := by
        apply Subtype.ext; apply Prod.ext
        · change (r : ℂ) * z = a.1
          rw [← h1, ← mul_assoc]; norm_cast; rw [mul_inv_cancel₀ hr.ne', Complex.ofReal_one, one_mul]
        · change r * t = a.2
          rw [← h2, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
      rw [heq]; exact hmem
  rw [himg_eq]
  have himg_s : MeasurableSet (Subtype.val '' s) := hme.measurableSet_image.mpr hs
  have hLderiv : ∀ p ∈ Subtype.val '' s, HasFDerivWithinAt L L.toContinuousLinearMap (Subtype.val '' s) p :=
    fun p _ => L.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt
  have hLinj : Set.InjOn L (Subtype.val '' s) := fun x _ y _ hxy => by
    have h1 := congrArg (r • ·) hxy
    simp only [L, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, mul_inv_cancel₀ hr.ne', one_smul] at h1
    exact h1
  have himg_t : MeasurableSet (L '' (Subtype.val '' s)) :=
    measurable_image_of_fderivWithin himg_s hLderiv hLinj
  unfold hypVolAmbient
  rw [withDensity_apply _ himg_t, withDensity_apply _ himg_s]
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume himg_s hLderiv hLinj]
  refine setLIntegral_congr_fun himg_s fun p hp => ?_
  rcases hp with ⟨q, _, rfl⟩
  have hdet' : |LinearMap.det L.toContinuousLinearMap.toLinearMap| = (r⁻¹) ^ 3 := hdetL
  have hLq2 : (L q.1).2 = r⁻¹ * q.1.2 := rfl
  have hLq_mem : L q.1 ∈ h3Set := by change 0 < r⁻¹ * q.1.2; exact mul_pos (inv_pos.mpr hr) q.2
  rw [hdet', Set.indicator_of_mem hLq_mem, Set.indicator_of_mem (show q.1 ∈ h3Set from q.2), hLq2,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp [hr.ne', q.2.ne']

/-- Every hyperbolic isometry fixing `(0, 1)` is measure-preserving for `hypVol`. -/
private lemma measurePreserving_of_isHypIsometry_fix_base {g : Equiv.Perm H3}
    (hg : IsHypIsometry g) (hfix : g ⟨(0, 1), one_pos⟩ = ⟨(0, 1), one_pos⟩) :
    MeasurePreserving g hypVol hypVol := by
  let p₀ : H3 := ⟨(0, 1), one_pos⟩
  have hcay0 : cayley p₀.1 = (0, 0) := by simp [cayley, p₀]
  -- Define h : ℂ × ℝ → ℂ × ℝ on ball3Set as cayley ∘ g ∘ cayleyInv
  let h : ℂ × ℝ → ℂ × ℝ := fun q =>
    if hq : q ∈ ball3Set then cayley (g ⟨cayleyInv q, cayleyInv_mem_h3 hq⟩).1 else 0
  have hh_mem : ∀ q, q ∈ ball3Set → h q ∈ ball3Set := fun q hq => by
    simp only [h, hq, ↓reduceDIte]
    exact cayley_mem_ball (g ⟨cayleyInv q, cayleyInv_mem_h3 hq⟩).2
  have hh0 : h (0, 0) = (0, 0) := by
    have h0 : (0, 0) ∈ ball3Set := by simp [ball3Set]
    simp only [h, h0, ↓reduceDIte]
    have hinv0 : (⟨cayleyInv (0, 0), cayleyInv_mem_h3 h0⟩ : H3) = p₀ := by
      apply Subtype.ext; simp [cayleyInv, p₀]
    rw [hinv0, hfix, hcay0]
  have hratio : ∀ u v : ℂ × ℝ, u ∈ ball3Set → v ∈ ball3Set →
      (‖(h u).1 - (h v).1‖ ^ 2 + ((h u).2 - (h v).2) ^ 2) /
        ((1 - (‖(h u).1‖ ^ 2 + (h u).2 ^ 2)) * (1 - (‖(h v).1‖ ^ 2 + (h v).2 ^ 2))) =
      (‖u.1 - v.1‖ ^ 2 + (u.2 - v.2) ^ 2) /
        ((1 - (‖u.1‖ ^ 2 + u.2 ^ 2)) * (1 - (‖v.1‖ ^ 2 + v.2 ^ 2))) := by
    intro u v hu hv
    let pu : H3 := ⟨cayleyInv u, cayleyInv_mem_h3 hu⟩
    let pv : H3 := ⟨cayleyInv v, cayleyInv_mem_h3 hv⟩
    have hdist := hg pu pv
    unfold hypDist at hdist
    have hge1 : ∀ a b : H3, 1 ≤ 1 + (‖a.1.1 - b.1.1‖ ^ 2 + (a.1.2 - b.1.2) ^ 2) / (2 * a.1.2 * b.1.2) := by
      intro a b
      have : 0 ≤ (‖a.1.1 - b.1.1‖ ^ 2 + (a.1.2 - b.1.2) ^ 2) / (2 * a.1.2 * b.1.2) := by
        have := a.2; have := b.2; positivity
      linarith
    have hc := Real.arcosh_injOn (hge1 (g pu) (g pv)) (hge1 pu pv) hdist
    have hfrac : (‖(g pu).1.1 - (g pv).1.1‖ ^ 2 + ((g pu).1.2 - (g pv).1.2) ^ 2) /
        (4 * (g pu).1.2 * (g pv).1.2) =
        (‖pu.1.1 - pv.1.1‖ ^ 2 + (pu.1.2 - pv.1.2) ^ 2) / (4 * pu.1.2 * pv.1.2) := by
      have hc' : (‖(g pu).1.1 - (g pv).1.1‖ ^ 2 + ((g pu).1.2 - (g pv).1.2) ^ 2) /
          (2 * (g pu).1.2 * (g pv).1.2) =
          (‖pu.1.1 - pv.1.1‖ ^ 2 + (pu.1.2 - pv.1.2) ^ 2) / (2 * pu.1.2 * pv.1.2) := by linarith
      have hdiv2 : ∀ x y : ℝ, x / (4 * y) = (x / (2 * y)) / 2 := fun x y => by ring
      have h1 : (‖(g pu).1.1 - (g pv).1.1‖ ^ 2 + ((g pu).1.2 - (g pv).1.2) ^ 2) /
          (4 * (g pu).1.2 * (g pv).1.2) =
          ((‖(g pu).1.1 - (g pv).1.1‖ ^ 2 + ((g pu).1.2 - (g pv).1.2) ^ 2) /
            (2 * (g pu).1.2 * (g pv).1.2)) / 2 := by ring
      have h2 : (‖pu.1.1 - pv.1.1‖ ^ 2 + (pu.1.2 - pv.1.2) ^ 2) / (4 * pu.1.2 * pv.1.2) =
          ((‖pu.1.1 - pv.1.1‖ ^ 2 + (pu.1.2 - pv.1.2) ^ 2) / (2 * pu.1.2 * pv.1.2)) / 2 := by ring
      rw [h1, h2, hc']
    have h1 := cayley_dist_identity (g pu).2 (g pv).2
    have h2 := cayley_dist_identity pu.2 pv.2
    have hcu : cayley pu.1 = u := cayley_cayleyInv hu
    have hcv : cayley pv.1 = v := cayley_cayleyInv hv
    rw [hcu, hcv] at h2
    simp only [h, hu, hv, ↓reduceDIte]
    rw [h1, hfrac, ← h2]
  have hnorm_eq : ∀ u : ℂ × ℝ, u ∈ ball3Set →
      ‖(h u).1‖ ^ 2 + (h u).2 ^ 2 = ‖u.1‖ ^ 2 + u.2 ^ 2 := by
    intro u hu
    have h0 : (0, 0) ∈ ball3Set := by simp [ball3Set]
    have hr := hratio u (0, 0) hu h0
    rw [hh0] at hr
    simp only [sub_zero, norm_zero, sq, zero_mul, add_zero, mul_one, sub_zero] at hr
    have h1 : 0 < 1 - (‖(h u).1‖ * ‖(h u).1‖ + (h u).2 * (h u).2) := by
      have := hh_mem u hu; simp only [ball3Set, Set.mem_setOf_eq, sq] at this; linarith
    have h2 : 0 < 1 - (‖u.1‖ * ‖u.1‖ + u.2 * u.2) := by
      simp only [ball3Set, Set.mem_setOf_eq, sq] at hu; linarith
    rw [div_eq_div_iff h1.ne' h2.ne'] at hr
    simp only [sq]
    linarith
  have hinner_eq : ∀ u v : ℂ × ℝ, u ∈ ball3Set → v ∈ ball3Set →
      r3Inner (h u) (h v) = r3Inner u v := by
    intro u v hu hv
    have hr := hratio u v hu hv
    rw [hnorm_eq u hu, hnorm_eq v hv] at hr
    have h1 : 0 < (1 - (‖u.1‖ ^ 2 + u.2 ^ 2)) * (1 - (‖v.1‖ ^ 2 + v.2 ^ 2)) := by
      have hu' : ‖u.1‖ ^ 2 + u.2 ^ 2 < 1 := hu
      have hv' : ‖v.1‖ ^ 2 + v.2 ^ 2 < 1 := hv
      nlinarith
    have hsub : ‖(h u).1 - (h v).1‖ ^ 2 + ((h u).2 - (h v).2) ^ 2 =
        ‖u.1 - v.1‖ ^ 2 + (u.2 - v.2) ^ 2 := by
      exact (div_left_inj' h1.ne').mp hr
    rw [r3Inner_sub_self, r3Inner_sub_self, hnorm_eq u hu, hnorm_eq v hv] at hsub
    linarith
  -- Construct orthogonal linear map L on ℂ × ℝ from h(e_k / 2)
  let b : Fin 3 → ℂ × ℝ := ![(((1 / 2 : ℝ) : ℂ), (0 : ℝ)), (((1 / 2 : ℝ) : ℂ) * Complex.I, (0 : ℝ)), ((0 : ℂ), (1 / 2 : ℝ))]
  have hb_mem : ∀ i : Fin 3, b i ∈ ball3Set := by
    intro i; fin_cases i <;>
      simp [b, ball3Set, Complex.norm_I] <;> norm_num
  let Q : Matrix (Fin 3) (Fin 3) ℝ := fun r c => (toR3 ((2 : ℝ) • h (b c))) r
  have hQtQ : Q.transpose * Q = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hdot : ∑ k : Fin 3, Q k i * Q k j = 4 * r3Inner (h (b i)) (h (b j)) := by
      simp only [Q, Fin.sum_univ_three, toR3_apply, Prod.smul_fst, Prod.smul_snd, Complex.real_smul,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
        Complex.ofReal_ofNat, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
        zero_mul, sub_zero, add_zero, r3Inner]
      ring
    simp only [Matrix.transpose_apply]
    rw [hdot, hinner_eq (b i) (b j) (hb_mem i) (hb_mem j)]
    fin_cases i <;> fin_cases j <;>
      simp [b, r3Inner, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul] <;> norm_num
  have hQdet : |Q.det| = 1 := by
    have h1 : Q.det ^ 2 = 1 := by
      calc Q.det ^ 2 = Q.transpose.det * Q.det := by rw [Matrix.det_transpose, sq]
        _ = (Q.transpose * Q).det := (Matrix.det_mul _ _).symm
        _ = 1 := by rw [hQtQ, Matrix.det_one]
    have : Q.det = 1 ∨ Q.det = -1 := sq_eq_one_iff.mp h1
    rcases this with h | h <;> simp [h]
  let L : (ℂ × ℝ) →ₗ[ℝ] (ℂ × ℝ) :=
    toR3.symm.toLinearMap.comp ((Matrix.toLin' Q).comp toR3.toLinearMap)
  have hdetL : |LinearMap.det L| = 1 := by
    have h1 : LinearMap.det L = Q.det := by
      change LinearMap.det (toR3.symm.toLinearMap.comp ((Matrix.toLin' Q).comp toR3.symm.symm.toLinearMap)) = Q.det
      rw [LinearMap.det_conj (Matrix.toLin' Q) toR3.symm, LinearMap.det_toLin']
    rw [h1, hQdet]
  have hL_eq_h : ∀ u : ℂ × ℝ, u ∈ ball3Set → L u = h u := by
    intro u hu
    -- Show Q^T * toR3(h u) = toR3 u, hence toR3(h u) = Q * toR3 u
    have hQt_hu : Q.transpose.mulVec (toR3 (h u)) = toR3 u := by
      ext i
      rw [Matrix.mulVec, dotProduct]
      have h1 : ∑ k : Fin 3, Q k i * toR3 (h u) k = 2 * r3Inner (h (b i)) (h u) := by
        simp only [Q, Fin.sum_univ_three, toR3_apply, Prod.smul_fst, Prod.smul_snd, Complex.real_smul,
          smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, Matrix.head_fin_const, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
          Complex.ofReal_ofNat, Complex.mul_re, Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat,
          zero_mul, sub_zero, add_zero, r3Inner]
        ring
      change ∑ k : Fin 3, Q k i * toR3 (h u) k = toR3 u i
      rw [h1, hinner_eq (b i) u (hb_mem i) hu]
      fin_cases i <;>
        simp [b, r3Inner, toR3_apply, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul] <;> ring
    have hQQt : Q * Q.transpose = 1 := mul_eq_one_comm.mp hQtQ
    have hmul : Q.mulVec (toR3 u) = toR3 (h u) := by
      rw [← hQt_hu, Matrix.mulVec_mulVec, hQQt, Matrix.one_mulVec]
    change toR3.symm (Q.mulVec (toR3 u)) = h u
    rw [hmul, toR3.symm_apply_apply]
  have hL_norm : ∀ u : ℂ × ℝ, ‖(L u).1‖ ^ 2 + (L u).2 ^ 2 = ‖u.1‖ ^ 2 + u.2 ^ 2 := by
    intro u
    have hdot : ∀ v : Fin 3 → ℝ, ∑ k : Fin 3, (Q.mulVec v k) ^ 2 = ∑ k : Fin 3, (v k) ^ 2 := by
      intro v
      have h1 : dotProduct (Q.mulVec v) (Q.mulVec v) = dotProduct v ((Q.transpose * Q).mulVec v) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three]
        ring
      rw [hQtQ, Matrix.one_mulVec] at h1
      simpa only [dotProduct, sq] using h1
    have h2 := hdot (toR3 u)
    have hLval : ‖(L u).1‖ ^ 2 + (L u).2 ^ 2 =
        (Q.mulVec (toR3 u) 0) ^ 2 + (Q.mulVec (toR3 u) 1) ^ 2 + (Q.mulVec (toR3 u) 2) ^ 2 := by
      change ‖({ re := Q.mulVec (toR3 u) 0, im := Q.mulVec (toR3 u) 1 } : ℂ)‖ ^ 2 +
          (Q.mulVec (toR3 u) 2) ^ 2 = _
      simp only [Complex.sq_norm, Complex.normSq_apply]; ring
    have huval : ‖u.1‖ ^ 2 + u.2 ^ 2 = (toR3 u 0) ^ 2 + (toR3 u 1) ^ 2 + (toR3 u 2) ^ 2 := by
      change ‖u.1‖ ^ 2 + u.2 ^ 2 = u.1.re ^ 2 + u.1.im ^ 2 + u.2 ^ 2
      simp only [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hLval, huval]
    simpa only [Fin.sum_univ_three] using h2
  -- L is continuous, so g = cayleyInv ∘ L ∘ cayley is continuous and measurable
  have hg_eq : ∀ p : H3, (g p).1 = cayleyInv (L (cayley p.1)) := by
    intro p
    have hp : cayley p.1 ∈ ball3Set := cayley_mem_ball p.2
    rw [hL_eq_h (cayley p.1) hp]
    simp only [h, hp, ↓reduceDIte]
    have hsub : (⟨cayleyInv (cayley p.1), cayleyInv_mem_h3 hp⟩ : H3) = p :=
      Subtype.ext (cayleyInv_cayley p.2)
    rw [hsub, cayleyInv_cayley (g p).2]
  have hg_cont : Continuous g := by
    refine Continuous.subtype_mk ?_ _
    change Continuous (fun p : H3 => (g p).1)
    have hfun : (fun p : H3 => (g p).1) = fun p : H3 => cayleyInv (L (cayley p.1)) := funext hg_eq
    rw [hfun]
    have hc1 : Continuous (fun p : H3 => cayley p.1) := by
      have hDne : ∀ p : H3, ‖p.1.1‖ ^ 2 + (p.1.2 + 1) ^ 2 ≠ 0 := fun p => (cayley_denom_pos p.2).ne'
      unfold cayley
      refine Continuous.prodMk ?_ ?_
      · exact (Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) hDne)).mul
          (continuous_fst.comp continuous_subtype_val)
      · exact (by fun_prop : Continuous fun p : H3 => ‖p.1.1‖ ^ 2 + p.1.2 ^ 2 - 1).div (by fun_prop) hDne
    have hc2 : Continuous (fun p : H3 => L (cayley p.1)) := L.toContinuousLinearMap.continuous.comp hc1
    have hEne : ∀ p : H3, ‖(L (cayley p.1)).1‖ ^ 2 + (1 - (L (cayley p.1)).2) ^ 2 ≠ 0 := fun p => by
      have hmem : L (cayley p.1) ∈ ball3Set := by
        change ‖(L (cayley p.1)).1‖ ^ 2 + (L (cayley p.1)).2 ^ 2 < 1
        rw [hL_norm]; exact cayley_mem_ball p.2
      exact (cayleyInv_denom_pos hmem).ne'
    unfold cayleyInv
    refine Continuous.prodMk ?_ ?_
    · exact (Complex.continuous_ofReal.comp (continuous_const.div (by fun_prop) hEne)).mul
        (continuous_fst.comp hc2)
    · exact (by fun_prop : Continuous fun p : H3 => 1 - ‖(L (cayley p.1)).1‖ ^ 2 - (L (cayley p.1)).2 ^ 2).div
        (by fun_prop) hEne
  -- Show L preserves ballVolAmbient, hence g preserves hypVol
  have hLinj : Function.Injective L := by
    intro u v huv
    have h1 := congrArg toR3 huv
    simp only [L, LinearMap.comp_apply, LinearEquiv.coe_coe, toR3.apply_symm_apply, Matrix.toLin'_apply] at h1
    have h2 := congrArg (Q.transpose.mulVec) h1
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hQtQ, Matrix.one_mulVec, Matrix.one_mulVec] at h2
    exact toR3.injective h2
  have hL_ball : ∀ t : Set (ℂ × ℝ), MeasurableSet t → t ⊆ ball3Set →
      ballVolAmbient (L '' t) = ballVolAmbient t := by
    intro t ht htsub
    have hderiv : ∀ x ∈ t, HasFDerivWithinAt L L.toContinuousLinearMap t x :=
      fun x _ => L.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt
    have himg : MeasurableSet (L '' t) := measurable_image_of_fderivWithin ht hderiv hLinj.injOn
    unfold ballVolAmbient
    rw [withDensity_apply _ himg, withDensity_apply _ ht]
    rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume ht hderiv hLinj.injOn]
    refine setLIntegral_congr_fun ht fun q hq => ?_
    have hdet' : |LinearMap.det L.toContinuousLinearMap.toLinearMap| = 1 := hdetL
    have hLq : L q ∈ ball3Set := by
      change ‖(L q).1‖ ^ 2 + (L q).2 ^ 2 < 1; rw [hL_norm]; exact htsub hq
    rw [hdet', ENNReal.ofReal_one, one_mul, Set.indicator_of_mem hLq, Set.indicator_of_mem (htsub hq),
      hL_norm]
  have hh3 : MeasurableSet h3Set := isOpen_lt continuous_const continuous_snd |>.measurableSet
  have hme : MeasurableEmbedding (Subtype.val : H3 → ℂ × ℝ) := MeasurableEmbedding.subtype_coe hh3
  refine ⟨hg_cont.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply hg_cont.measurable hs]
  have hpre : MeasurableSet (g ⁻¹' s) := hg_cont.measurable hs
  rw [hypVol_apply_eq hpre, hypVol_apply_eq hs]
  have himg1 : MeasurableSet (Subtype.val '' (g ⁻¹' s)) := hme.measurableSet_image.mpr hpre
  have himg2 : MeasurableSet (Subtype.val '' s) := hme.measurableSet_image.mpr hs
  have hsub1 : Subtype.val '' (g ⁻¹' s) ⊆ h3Set := by rintro _ ⟨p, _, rfl⟩; exact p.2
  have hsub2 : Subtype.val '' s ⊆ h3Set := by rintro _ ⟨p, _, rfl⟩; exact p.2
  rw [← ballVolAmbient_cayley_image himg1 hsub1, ← ballVolAmbient_cayley_image himg2 hsub2]
  have hcay_meas : MeasurableSet (cayley '' (Subtype.val '' (g ⁻¹' s))) := by
    have hf'_h3 : ∀ p : ℂ × ℝ, ∃ L' : (ℂ × ℝ) →L[ℝ] (ℂ × ℝ),
        (0 < p.2 → HasFDerivAt cayley L' p) := fun p => by
      by_cases hp : 0 < p.2
      · rcases hasFDerivAt_cayley hp with ⟨L', hL', _⟩; exact ⟨L', fun _ => hL'⟩
      · exact ⟨0, fun h => False.elim (hp h)⟩
    choose dC hdC using hf'_h3
    exact measurable_image_of_fderivWithin himg1 (fun p hp => (hdC p (hsub1 hp)).hasFDerivWithinAt)
      (fun a ha b hb hab => by
        have := congrArg cayleyInv hab
        rwa [cayleyInv_cayley (hsub1 ha), cayleyInv_cayley (hsub1 hb)] at this)
  have hcay_sub : cayley '' (Subtype.val '' (g ⁻¹' s)) ⊆ ball3Set := by
    rintro _ ⟨p, hp, rfl⟩; exact cayley_mem_ball (hsub1 hp)
  have hLimg : L '' (cayley '' (Subtype.val '' (g ⁻¹' s))) = cayley '' (Subtype.val '' s) := by
    ext q
    simp only [Set.mem_image, Set.mem_preimage]
    constructor
    · rintro ⟨_, ⟨_, ⟨p, hp, rfl⟩, rfl⟩, rfl⟩
      refine ⟨(g p).1, ⟨g p, hp, rfl⟩, ?_⟩
      rw [hg_eq p, cayley_cayleyInv]
      change ‖(L (cayley p.1)).1‖ ^ 2 + (L (cayley p.1)).2 ^ 2 < 1
      rw [hL_norm]; exact cayley_mem_ball p.2
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      refine ⟨cayley (g.symm p).1, ⟨(g.symm p).1, ⟨g.symm p, by simpa using hp, rfl⟩, rfl⟩, ?_⟩
      have h1 := hg_eq (g.symm p)
      simp only [Equiv.apply_symm_apply] at h1
      rw [h1, cayley_cayleyInv]
      change ‖(L (cayley (g.symm p).1)).1‖ ^ 2 + (L (cayley (g.symm p).1)).2 ^ 2 < 1
      rw [hL_norm]; exact cayley_mem_ball (g.symm p).2
  rw [← hL_ball _ hcay_meas hcay_sub, hLimg]

/-- Every hyperbolic isometry of `H3` preserves `hypVol`. -/
lemma measurePreserving_of_isHypIsometry {g : Equiv.Perm H3} (hg : IsHypIsometry g) :
    MeasurePreserving g hypVol hypVol := by
  let p₀ : H3 := ⟨(0, 1), one_pos⟩
  let z₀ : ℂ := (g p₀).1.1
  let t₀ : ℝ := (g p₀).1.2
  have ht₀ : 0 < t₀ := (g p₀).2
  let g₁ : Equiv.Perm H3 := (hypDilate t₀⁻¹ (inv_pos.mpr ht₀)) * (hypTrans (-z₀) * g)
  have hg₁_iso : IsHypIsometry g₁ := fun p q => by
    change hypDist (hypDilate t₀⁻¹ (inv_pos.mpr ht₀) (hypTrans (-z₀) (g p)))
      (hypDilate t₀⁻¹ (inv_pos.mpr ht₀) (hypTrans (-z₀) (g q))) = hypDist p q
    rw [isHypIsometry_hypDilate, isHypIsometry_hypTrans, hg]
  have hg₁_fix : g₁ p₀ = p₀ := by
    apply Subtype.ext; apply Prod.ext
    · change ((t₀⁻¹ : ℝ) : ℂ) * ((g p₀).1.1 + -z₀) = 0
      simp [z₀]
    · change t₀⁻¹ * (g p₀).1.2 = 1
      exact inv_mul_cancel₀ ht₀.ne'
  have hmp₁ : MeasurePreserving g₁ hypVol hypVol :=
    measurePreserving_of_isHypIsometry_fix_base hg₁_iso hg₁_fix
  have hge : (g : H3 → H3) = (hypTrans z₀) ∘ ((hypDilate t₀ ht₀) ∘ g₁) := by
    funext p
    apply Subtype.ext; apply Prod.ext
    · change (g p).1.1 = ((t₀ : ℂ) * (((t₀⁻¹ : ℝ) : ℂ) * ((g p).1.1 + -z₀))) + z₀
      rw [← mul_assoc]; norm_cast; rw [mul_inv_cancel₀ ht₀.ne', Complex.ofReal_one, one_mul]; ring
    · change (g p).1.2 = t₀ * (t₀⁻¹ * (g p).1.2)
      rw [← mul_assoc, mul_inv_cancel₀ ht₀.ne', one_mul]
  rw [hge]
  exact (measurePreserving_hypTrans z₀).comp ((measurePreserving_hypDilate t₀ ht₀).comp hmp₁)

/-! ## 4. Volume uniqueness under Mostow–Prasad rigidity and cusp volume bound -/

private lemma hypVol_univ_pos : hypVol (Set.univ : Set H3) ≠ 0 := by
  intro h
  have hm : Measurable fun p : H3 => ENNReal.ofReal (1 / p.1.2 ^ 3) := by fun_prop
  rw [hypVol, withDensity_apply_eq_zero hm] at h
  have hs : {p : H3 | ENNReal.ofReal (1 / p.1.2 ^ 3) ≠ 0} ∩ Set.univ = Set.univ := by
    ext p
    have hp := p.2
    simp only [Set.inter_univ, Set.mem_univ, iff_true]
    show ENNReal.ofReal (1 / p.1.2 ^ 3) ≠ 0
    rw [Ne, ENNReal.ofReal_eq_zero, not_le]; positivity
  rw [hs, comap_subtype_coe_apply (measurableSet_lt measurable_const measurable_snd),
    Set.image_univ, Subtype.range_coe] at h
  have ho : IsOpen {p : ℂ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  exact (ho.measure_pos volume ⟨(0, 1), by simp⟩).ne' h

lemma covolume_pos {Γ : Subgroup (Equiv.Perm H3)} (hΓ : IsHyperbolicGroup Γ) {v : ℝ}
    (hv : HasCovolume Γ v) : 0 < v := by
  rcases hv with ⟨F, hF, hFv⟩
  haveI : Countable Γ := countable_of_isHyperbolicGroup hΓ
  haveI : MeasurableConstSMul Γ H3 := ⟨fun g => (measurePreserving_of_isHypIsometry (hΓ.1 g.1 g.2)).measurable⟩
  haveI : SMulInvariantMeasure Γ H3 hypVol := ⟨fun g s hs =>
    (measurePreserving_of_isHypIsometry (hΓ.1 g.1 g.2)).measure_preimage hs.nullMeasurableSet⟩
  by_contra hle
  push Not at hle
  have h0 : hypVol F = 0 := by rw [hFv, ENNReal.ofReal_eq_zero.mpr hle]
  have huniv : hypVol (Set.univ : Set H3) = 0 := by
    have hcov := hF.measure_eq_tsum (Set.univ : Set H3)
    rw [hcov]
    refine ENNReal.tsum_eq_zero.mpr fun g => ?_
    rw [Set.smul_set_univ, Set.univ_inter, h0]
  exact hypVol_univ_pos huniv

lemma vol_eq_of_hasHypVolume (hMostow : MostowPrasadRigidity) {X : Type} [TopologicalSpace X]
    {v : ℝ} (hv : HasHypVolume X v) : vol X = v := by
  have huniq : ∀ v' : ℝ, HasHypVolume X v' → v' = v := by
    intro v' hv'
    rcases hv with ⟨Γ₁, hΓ₁, ⟨F₁, hF₁, hF₁v⟩, ⟨e₁⟩⟩
    rcases hv' with ⟨Γ₂, hΓ₂, ⟨F₂, hF₂, hF₂v⟩, ⟨e₂⟩⟩
    have hv1pos : 0 < v := covolume_pos hΓ₁ ⟨F₁, hF₁, hF₁v⟩
    have hv2pos : 0 < v' := covolume_pos hΓ₂ ⟨F₂, hF₂, hF₂v⟩
    rcases hMostow Γ₁ Γ₂ hΓ₁ hΓ₂ ⟨v, F₁, hF₁, hF₁v⟩ ⟨v', F₂, hF₂, hF₂v⟩ ⟨e₁.symm.trans e₂⟩ with
      ⟨g, hgIso, hgConj⟩
    have hmp := measurePreserving_of_isHypIsometry hgIso
    have hmpInv := measurePreserving_of_isHypIsometry (fun p q => by
      have := hgIso (g.symm p) (g.symm q); simpa using this.symm)
    haveI : Countable Γ₂ := countable_of_isHyperbolicGroup hΓ₂
    haveI : MeasurableConstSMul Γ₂ H3 := ⟨fun γ => (measurePreserving_of_isHypIsometry (hΓ₂.1 γ.1 γ.2)).measurable⟩
    haveI : SMulInvariantMeasure Γ₂ H3 hypVol := ⟨fun γ s hs =>
      (measurePreserving_of_isHypIsometry (hΓ₂.1 γ.1 γ.2)).measure_preimage hs.nullMeasurableSet⟩
    -- g '' F₁ is a fundamental domain for Γ₂ of measure hypVol F₁
    let conjEquiv : Γ₁ ≃ Γ₂ :=
      { toFun := fun γ => ⟨g * γ.1 * g⁻¹, (hgConj γ.1).mp γ.2⟩
        invFun := fun γ => ⟨g⁻¹ * γ.1 * g, (hgConj (g⁻¹ * γ.1 * g)).mpr (by simpa [mul_assoc] using γ.2)⟩
        left_inv := fun γ => Subtype.ext (by group)
        right_inv := fun γ => Subtype.ext (by group) }
    have hFD : IsFundamentalDomain Γ₂ (g '' F₁) hypVol := by
      refine hF₁.image_of_equiv g hmpInv.quasiMeasurePreserving conjEquiv.symm fun γ p => ?_
      change g ((g⁻¹ * γ.1 * g) p) = γ.1 (g p)
      simp [Equiv.Perm.mul_apply]
    have hmeq : hypVol (g '' F₁) = hypVol F₂ := hFD.measure_eq hF₂
    have himg : hypVol (g '' F₁) = hypVol F₁ := by
      have heq : g '' F₁ = g.symm ⁻¹' F₁ := by ext x; simp [Set.mem_image]
      rw [heq]
      exact hmpInv.measure_preimage hF₁.nullMeasurableSet
    rw [himg, hF₁v, hF₂v] at hmeq
    exact (ENNReal.ofReal_eq_ofReal_iff hv1pos.le hv2pos.le).mp hmeq |>.symm
  unfold vol
  have hset : {v' : ℝ | HasHypVolume X v'} = {v} := by
    ext v'; exact ⟨huniq v', fun h => h ▸ hv⟩
  rw [hset, csInf_singleton]

/-- Embedded horoball cusp volume bound: `cuspArea ω₁ ω₂ h / 2 ≤ v`. -/
lemma cuspArea_div_two_le_covolume {Γ : Subgroup (Equiv.Perm H3)} (hΓ : IsHyperbolicGroup Γ)
    {v : ℝ} (hv : HasCovolume Γ v) {ω₁ ω₂ : ℂ} {h : ℝ}
    (hCusp : IsEmbeddedHoroball Γ ω₁ ω₂ h) :
    cuspArea ω₁ ω₂ h / 2 ≤ v := by
  rcases hCusp with ⟨hh, hω₁, him, hLat, hDisj⟩
  rcases hv with ⟨F, hF, hFv⟩
  have hvpos : 0 < v := covolume_pos hΓ ⟨F, hF, hFv⟩
  -- Fundamental parallelogram P = {s • ω₁ + t • ω₂ | s, t ∈ [0, 1)}
  let L : (ℝ × ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun p => (p.1 : ℂ) * ω₁ + (p.2 : ℂ) * ω₂
      map_add' := fun a b => by simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring
      map_smul' := fun r a => by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
        RingHom.id_apply, Complex.real_smul]; push_cast; ring }
  have hdetL : LinearMap.det (Complex.equivRealProdLm.toLinearMap.comp L) =
      (starRingEnd ℂ ω₁ * ω₂).im := by
    let e := Complex.equivRealProdLm
    let M : Matrix (Fin 2) (Fin 2) ℝ := !![ω₁.re, ω₂.re; ω₁.im, ω₂.im]
    let eq2 : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
      { toFun := fun p => ![p.1, p.2]
        invFun := fun f => (f 0, f 1)
        map_add' := fun a b => by ext i; fin_cases i <;> simp
        map_smul' := fun r a => by ext i; fin_cases i <;> simp
        left_inv := fun p => by cases p; rfl
        right_inv := fun f => by ext i; fin_cases i <;> simp }
    have hconj : eq2.toLinearMap.comp ((e.toLinearMap.comp L).comp eq2.symm.toLinearMap) = Matrix.toLin' M := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [eq2, e, L, M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    have h1 := LinearMap.det_conj (e.toLinearMap.comp L) eq2
    rw [hconj, LinearMap.det_toLin'] at h1
    rw [← h1]
    simp [M, Matrix.det_fin_two, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  set Δ := (starRingEnd ℂ ω₁ * ω₂).im
  have hΔeq : Δ = ω₁.re * ω₂.im - ω₁.im * ω₂.re := by
    simp [Δ, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
  let Linv : ℂ →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun z => ((ω₂.im * z.re - ω₂.re * z.im) / Δ, (-ω₁.im * z.re + ω₁.re * z.im) / Δ)
      map_add' := fun a b => by apply Prod.ext <;> simp <;> ring
      map_smul' := fun r a => by apply Prod.ext <;> simp <;> ring }
  have hL_left : ∀ p : ℝ × ℝ, Linv (L p) = p := fun ⟨s, t⟩ => by
    apply Prod.ext <;> simp only [Linv, L, LinearMap.coe_mk, AddHom.coe_mk, Complex.add_re,
      Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul] <;>
      field_simp [him.ne'] <;> rw [hΔeq] <;> ring
  have hL_right : ∀ z : ℂ, L (Linv z) = z := fun z => by
    apply Complex.ext <;> simp only [Linv, L, LinearMap.coe_mk, AddHom.coe_mk, Complex.add_re,
      Complex.add_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul] <;>
      field_simp [him.ne'] <;> rw [hΔeq] <;> ring
  have hLinj : Function.Injective L := Function.LeftInverse.injective hL_left
  let sq01 : Set (ℝ × ℝ) := Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1
  let P : Set ℂ := L '' sq01
  let U : Set H3 := {p : H3 | p.1.1 ∈ P ∧ h < p.1.2}
  have hPmeas : MeasurableSet P := by
    have hsq : MeasurableSet sq01 := measurableSet_Ico.prod measurableSet_Ico
    let eL : (ℝ × ℝ) ≃ₗ[ℝ] ℂ := LinearEquiv.ofLinear L Linv (LinearMap.ext hL_right) (LinearMap.ext hL_left)
    let hLhomeo : (ℝ × ℝ) ≃ₜ ℂ := eL.toContinuousLinearEquiv.toHomeomorph
    have hPeq : P = hLhomeo '' sq01 := rfl
    rw [hPeq]
    exact hLhomeo.measurableEmbedding.measurableSet_image.mpr hsq
  have hUmeas : MeasurableSet U :=
    (hPmeas.preimage (continuous_fst.comp continuous_subtype_val).measurable).inter
      ((isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)).measurableSet)
  -- Step 1: Compute hypVol U = ENNReal.ofReal (cuspArea ω₁ ω₂ h / 2)
  have hvolP : (volume : Measure ℂ) P = ENNReal.ofReal (starRingEnd ℂ ω₁ * ω₂).im := by
    have h1 : (volume : Measure ℂ) P = (volume : Measure (ℝ × ℝ)) (Complex.equivRealProdLm '' P) := by
      have hmp := Complex.volume_preserving_equiv_real_prod
      have himg_eq : Complex.equivRealProdLm '' P = Complex.measurableEquivRealProd '' P := rfl
      rw [himg_eq, ← hmp.measure_preimage
        (Complex.measurableEquivRealProd.measurableSet_image.mpr hPmeas).nullMeasurableSet,
        Set.preimage_image_eq P Complex.measurableEquivRealProd.injective]
    rw [h1]
    have himg : Complex.equivRealProdLm '' P = (Complex.equivRealProdLm.toLinearMap.comp L) '' sq01 := by
      ext x; simp [P, Set.image_image]
    rw [himg, Measure.addHaar_image_linearMap, hdetL, abs_of_pos him]
    have hsq : (volume : Measure (ℝ × ℝ)) sq01 = 1 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, sub_zero, ENNReal.ofReal_one, one_mul]
    rw [hsq, mul_one]
  have hvolU : hypVol U = ENNReal.ofReal (cuspArea ω₁ ω₂ h / 2) := by
    rw [hypVol_apply_eq hUmeas]
    have himgU : Subtype.val '' U = P ×ˢ Set.Ioi h := by
      ext ⟨z, t⟩
      simp only [Set.mem_image, U, Set.mem_ofPred_eq, Subtype.exists, Set.mem_prod, Set.mem_Ioi]
      constructor
      · rintro ⟨a, ha, ⟨hz, ht⟩, rfl⟩; exact ⟨hz, ht⟩
      · rintro ⟨hz, ht⟩; exact ⟨(z, t), hh.trans ht, ⟨hz, ht⟩, rfl⟩
    rw [himgU]
    unfold hypVolAmbient
    rw [withDensity_apply _ (hPmeas.prod measurableSet_Ioi)]
    have hsub : P ×ˢ Set.Ioi h ⊆ h3Set := fun ⟨_, t⟩ ⟨_, ht⟩ => hh.trans ht
    rw [setLIntegral_congr_fun (hPmeas.prod measurableSet_Ioi) (fun p hp => Set.indicator_of_mem (hsub hp) _)]
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_symm _ (by fun_prop : Measurable fun p : ℂ × ℝ => ENNReal.ofReal (1 / p.2 ^ 3)).aemeasurable]
    simp only [lintegral_const, Measure.restrict_apply_univ]
    rw [lintegral_mul_const _ (by fun_prop), hvolP]
    have hint : ∫⁻ t in Set.Ioi h, ENNReal.ofReal (1 / t ^ 3) = ENNReal.ofReal (1 / (2 * h ^ 2)) := by
      have hInt : IntegrableOn (fun t : ℝ => t ^ (-3 : ℝ)) (Set.Ioi h) volume :=
        integrableOn_Ioi_rpow_of_lt (by norm_num) hh
      have hval : ∫ t in Set.Ioi h, t ^ (-3 : ℝ) = -h ^ (-3 + 1 : ℝ) / (-3 + 1) :=
        integral_Ioi_rpow_of_lt (by norm_num) hh
      have hEq : ∀ t ∈ Set.Ioi h, (1 / t ^ 3 : ℝ) = t ^ (-3 : ℝ) := fun t ht => by
        rw [Real.rpow_neg (hh.trans ht).le, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
          Real.rpow_natCast, one_div]
      have hInt' : IntegrableOn (fun t : ℝ => 1 / t ^ 3) (Set.Ioi h) volume :=
        hInt.congr_fun (fun t ht => (hEq t ht).symm) measurableSet_Ioi
      rw [← ofReal_integral_eq_lintegral_ofReal hInt'
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by have := hh.trans ht; positivity)]
      rw [setIntegral_congr_fun measurableSet_Ioi hEq, hval]
      congr 1
      have : (-3 + 1 : ℝ) = -(2 : ℝ) := by norm_num
      rw [this, Real.rpow_neg hh.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp [hh.ne']
    rw [hint, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    unfold cuspArea; ring
  -- Step 2: Pairwise disjointness of γ • U for distinct γ ∈ Γ
  have hdisjU : Pairwise (Function.onFun Disjoint fun γ : Γ => γ • U) := by
    intro γ₁ γ₂ hne
    change Disjoint (γ₁ • U) (γ₂ • U)
    rw [Set.disjoint_left]
    rintro x ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, hEq⟩
    let δ : Equiv.Perm H3 := γ₂.1⁻¹ * γ₁.1
    have hδ : δ ∈ Γ := Γ.mul_mem (Γ.inv_mem γ₂.2) γ₁.2
    have hδp : δ p₁ = p₂ := by
      have hEq' : γ₂.1 p₂ = γ₁.1 p₁ := hEq
      change (γ₂.1⁻¹) (γ₁.1 p₁) = p₂
      rw [← hEq']; exact γ₂.1.symm_apply_apply p₂
    have hexLat : ∃ a b : ℤ, δ = hypTrans (a * ω₁ + b * ω₂) := by
      by_contra hno
      push Not at hno
      exact Set.disjoint_left.mp (hDisj δ hδ hno) ⟨p₁, hp₁.2, hδp⟩ hp₂.2
    rcases hexLat with ⟨a, b, hδeq⟩
    have hcoords : p₂.1.1 = p₁.1.1 + (a : ℂ) * ω₁ + (b : ℂ) * ω₂ := by
      have := congrArg (fun p : H3 => p.1.1) hδp
      rw [hδeq] at this
      simpa [hypTrans, add_assoc] using this.symm
    rcases hp₁.1 with ⟨⟨s₁, t₁⟩, ⟨hs₁, ht₁⟩, hp₁eq⟩
    rcases hp₂.1 with ⟨⟨s₂, t₂⟩, ⟨hs₂, ht₂⟩, hp₂eq⟩
    have hLdiff : L (s₂ - s₁ - a, t₂ - t₁ - b) = 0 := by
      simp only [L, LinearMap.coe_mk, AddHom.coe_mk]
      have h1 : (s₁ : ℂ) * ω₁ + (t₁ : ℂ) * ω₂ = p₁.1.1 := hp₁eq
      have h2 : (s₂ : ℂ) * ω₁ + (t₂ : ℂ) * ω₂ = p₂.1.1 := hp₂eq
      push_cast; linear_combination h2 - h1 + hcoords
    have hzero : (s₂ - s₁ - (a : ℝ), t₂ - t₁ - (b : ℝ)) = (0, 0) :=
      hLinj (hLdiff.trans (map_zero L).symm)
    have ha0 : a = 0 := by
      have h1 : s₂ - s₁ = (a : ℝ) := by have := congrArg Prod.fst hzero; linarith
      have : (-1 : ℝ) < (a : ℝ) ∧ (a : ℝ) < 1 := ⟨by linarith [hs₁.2, hs₂.1], by linarith [hs₁.1, hs₂.2]⟩
      have : (-1 : ℤ) < a ∧ a < 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      omega
    have hb0 : b = 0 := by
      have h1 : t₂ - t₁ = (b : ℝ) := by have := congrArg Prod.snd hzero; linarith
      have : (-1 : ℝ) < (b : ℝ) ∧ (b : ℝ) < 1 := ⟨by linarith [ht₁.2, ht₂.1], by linarith [ht₁.1, ht₂.2]⟩
      have : (-1 : ℤ) < b ∧ b < 1 := ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
      omega
    have hδ1 : δ = 1 := by
      rw [hδeq, ha0, hb0]; ext p <;> simp [hypTrans]
    apply hne
    apply Subtype.ext
    exact inv_mul_eq_one.mp hδ1 |>.symm
  -- Step 3: hypVol U = ∑' γ, hypVol (γ⁻¹ • U ∩ F) ≤ hypVol F = ENNReal.ofReal v
  haveI : Countable Γ := countable_of_isHyperbolicGroup hΓ
  haveI : MeasurableConstSMul Γ H3 := ⟨fun γ => (measurePreserving_of_isHypIsometry (hΓ.1 γ.1 γ.2)).measurable⟩
  haveI : SMulInvariantMeasure Γ H3 hypVol := ⟨fun γ s hs =>
    (measurePreserving_of_isHypIsometry (hΓ.1 γ.1 γ.2)).measure_preimage hs.nullMeasurableSet⟩
  have hle : hypVol U ≤ hypVol F := by
    calc hypVol U
        = ∑' γ : Γ, hypVol (γ • U ∩ F) := hF.measure_eq_tsum U
      _ = hypVol (⋃ γ : Γ, γ • U ∩ F) := by
            symm
            refine measure_iUnion₀ (fun γ₁ γ₂ hne => ?_) (fun γ => ?_)
            · exact ((hdisjU hne).mono Set.inter_subset_left Set.inter_subset_left).aedisjoint
            · have hsmul : γ • U = γ⁻¹.1 ⁻¹' U := by
                ext x; simp only [Set.mem_smul_set, Set.mem_preimage]
                constructor
                · rintro ⟨y, hy, rfl⟩
                  change γ.1.symm (γ.1 y) ∈ U; rwa [Equiv.symm_apply_apply]
                · intro hx
                  exact ⟨γ.1.symm x, hx, by change γ.1 (γ.1.symm x) = x; exact Equiv.apply_symm_apply _ _⟩
              rw [hsmul]
              exact (hUmeas.preimage (measurePreserving_of_isHypIsometry (hΓ.1 γ⁻¹.1 γ⁻¹.2)).measurable).nullMeasurableSet.inter
                hF.nullMeasurableSet
      _ ≤ hypVol F := measure_mono (Set.iUnion_subset fun _ => Set.inter_subset_right)
  rw [hvolU, hFv] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hvpos.le).mp hle

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid

