/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.Defs
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.BraidBasics
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.KnotIsotopy
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.HeckeHomfly
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.ArcToCurve
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.TLJones
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.BurauTrace

/-!
# Positive braid witnesses with prescribed Jones evaluations (Section 5, Theorem C)

* For `n ≥ 2`, the formula for `burauHomR negOneUnit n (fullTwist n)` on `ℤⁿ`:
  `(Δ² v)_r = 2 S(v) + (-1)^n v_r` where `S(v) = ∑_j (-1)^j v_j`, so `(Δ²)² = I` for odd `n ≥ 3`,
  and `(Δ²)^m v = v + 2 m S(v) (1, …, 1)` for even `n` and integers `m`.
* For `n ≥ 4`, given `BraidGroupCenter`, the kernel of `burauHomR negOneUnit n` is not contained in the centre.
* `Δ_{cl(w)}(-1) = 1` for every single-cycle 4-braid word `w` with the same Burau matrix at `t = -1`
  as `σ₁⁻¹ σ₂ σ₃ Δ^{2m}` for some integer `m`.
* **Theorem C** (`positive_braid_witnesses_C`), under 27 published theorems taken as hypotheses: for a finite set
  `S` of roots of unity, a knot `J`, and an integer `n ≥ max(3, b(J))`, if `-1 ∉ S`, or `n ≥ 5` is odd, or `n = 4` and `J` is
  the unknot, there are `c > 0` and hyperbolic knots `K_j`, closures of positive braids and of braid index `n`,
  with `V_{K_j} = V_J` on `S`, `u(K_j) = g(K_j) → ∞` and `vol(K_j) ≥ c · g(K_j)`.
-/

@[expose] public section

noncomputable section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid

open scoped Classical LaurentPolynomial

/-! ## 1. Unreduced Burau at `t = -1` on `fullTwist n` -/

/-- Alternating sum `S(v) = ∑_{j=0}^{n-1} (-1)^j v_j` on `ℤⁿ`. -/
def altSum {n : ℕ} (v : Fin n → ℤ) : ℤ :=
  ∑ j : Fin n, ((-1 : ℤ) ^ j.val) * v j

/-- Action of a single `burauGenMat negOneUnit i` on a vector `v : Fin n → ℤ`. -/
private lemma burauGenMat_negOne_mulVec {n : ℕ} (i : Fin (n - 1)) (v : Fin n → ℤ) (r : Fin n) :
    (burauGenMat negOneUnit i).mulVec v r =
      if r.val = i.val then
        2 * v ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ - v ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
      else if r.val = i.val + 1 then v ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
      else v r := by
  let a : Fin n := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
  let b : Fin n := ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
  have hab : a ≠ b := fun e => by have := congrArg Fin.val e; dsimp [a, b] at this; omega
  rw [Matrix.mulVec, dotProduct]
  by_cases hra : r.val = i.val
  · simp only [hra, ↓reduceIte]
    rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin n)))]
    · rw [Finset.sum_pair hab]
      have hba : b.val ≠ i.val := by dsimp [b]; omega
      simp only [burauGenMat, hra, a, b, hba, true_and, false_and, ↓reduceIte, negOneUnit]
      ring
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hka : k.val ≠ i.val := fun h => hk.1 (Fin.ext h)
      have hkb : k.val ≠ i.val + 1 := fun h => hk.2 (Fin.ext h)
      have hrk : r ≠ k := fun h => hka (h ▸ hra)
      simp [burauGenMat, hra, hka, hkb, hrk]
  · by_cases hrb : r.val = i.val + 1
    · simp only [hra, hrb, ↓reduceIte]
      rw [Finset.sum_eq_single a]
      · simp [burauGenMat, hra, hrb, a]
      · intro k _ hka
        have hka' : k.val ≠ i.val := fun h => hka (Fin.ext h)
        by_cases hkb : k.val = i.val + 1
        · simp [burauGenMat, hra, hrb, hka', hkb]
        · have hrk : r ≠ k := fun h => hkb (h ▸ hrb)
          simp [burauGenMat, hra, hrb, hka', hkb, hrk]
      · intro h; exact False.elim (h (Finset.mem_univ a))
    · simp only [hra, hrb, ↓reduceIte]
      rw [Finset.sum_eq_single r]
      · simp [burauGenMat, hra, hrb]
      · intro k _ hkr
        simp [burauGenMat, hra, hrb, hkr.symm]
      · intro h; exact False.elim (h (Finset.mem_univ r))

/-- Action of `deltaStep n = σ₀ ⋯ σ_{n-2}` under `burauHomR negOneUnit n`. -/
lemma burauHomR_negOne_deltaStep_mulVec {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℤ) (r : Fin n) :
    ((burauHomR negOneUnit n (deltaStep n) : Matrix (Fin n) (Fin n) ℤ).mulVec v) r =
      if h : r.val = 0 then
        2 * altSum v + (-1 : ℤ) ^ n * v ⟨n - 1, by omega⟩
      else v ⟨r.val - 1, by omega⟩ := by
  -- Prove by downward induction on the suffix starting at k ≤ n - 1
  have htail : ∀ (k : ℕ) (hk : k ≤ n - 1) (r : Fin n),
      (((List.finRange (n - 1)).drop k).map fun i =>
        (burauHomR negOneUnit n (sigma i) : Matrix (Fin n) (Fin n) ℤ)).prod.mulVec v r =
      if r.val < k then v r
      else if r.val = k then
        (2 * ∑ j ∈ Finset.univ.filter fun j : Fin n => k ≤ j.val,
            (-1 : ℤ) ^ (j.val - k) * v j) +
          (-1 : ℤ) ^ (n - k) * v ⟨n - 1, by omega⟩
      else v ⟨r.val - 1, by omega⟩ := by
    intro k hk
    -- Downward induction on (n - 1) - k
    induction hdiff : (n - 1) - k generalizing k with
    | zero =>
      have hk_eq : k = n - 1 := by omega
      subst hk_eq
      intro r
      have hdrop : (List.finRange (n - 1)).drop (n - 1) = [] := by
        rw [List.drop_eq_nil_iff, List.length_finRange]
      rw [hdrop, List.map_nil, List.prod_nil, Matrix.one_mulVec]
      by_cases hlt : r.val < n - 1
      · simp [hlt]
      · have heq : r.val = n - 1 := by omega
        have hr_eq : r = ⟨n - 1, by omega⟩ := Fin.ext heq
        rw [if_neg hlt, if_pos heq]
        have hfilt : (Finset.univ.filter fun j : Fin n => n - 1 ≤ j.val) = {⟨n - 1, by omega⟩} := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
          omega
        rw [hfilt, Finset.sum_singleton]
        have h1 : n - (n - 1) = 1 := by omega
        rw [h1, Nat.sub_self, pow_zero, one_mul, pow_one, show v r = _ from congrArg v hr_eq]
        ring
    | succ d ih =>
      have hklt : k < n - 1 := by omega
      have hdrop : (List.finRange (n - 1)).drop k =
          ⟨k, hklt⟩ :: (List.finRange (n - 1)).drop (k + 1) := by
        rw [List.drop_eq_getElem_cons (by rw [List.length_finRange]; exact hklt)]
        simp
      rw [hdrop, List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
      have hsig : (burauHomR negOneUnit n (sigma ⟨k, hklt⟩) : Matrix (Fin n) (Fin n) ℤ) =
          burauGenMat negOneUnit ⟨k, hklt⟩ := by
        rw [burauHomR_sigma]; rfl
      rw [hsig]
      intro r
      rw [burauGenMat_negOne_mulVec ⟨k, hklt⟩]
      have hrec := ih (k + 1) (by omega) (by omega)
      by_cases hrk : r.val = k
      · have hnotlt : ¬ (r.val < k) := by omega
        simp only [if_pos hrk, if_neg hnotlt]
        rw [hrec ⟨k, by omega⟩, hrec ⟨k + 1, by omega⟩]
        simp only [show k < k + 1 by omega, show ¬ (k + 1 < k + 1) by omega, ↓reduceIte]
        have hsplit : (Finset.univ.filter fun j : Fin n => k ≤ j.val) =
            insert ⟨k, by omega⟩ (Finset.univ.filter fun j : Fin n => k + 1 ≤ j.val) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : (⟨k, by omega⟩ : Fin n) ∉ Finset.univ.filter fun j : Fin n => k + 1 ≤ j.val := by
          simp
        rw [hsplit, Finset.sum_insert hnotmem, Nat.sub_self, pow_zero, one_mul]
        have hsum_neg : ∑ j ∈ Finset.univ.filter fun j : Fin n => k + 1 ≤ j.val,
            (-1 : ℤ) ^ (j.val - k) * v j =
            -(∑ j ∈ Finset.univ.filter fun j : Fin n => k + 1 ≤ j.val,
              (-1 : ℤ) ^ (j.val - (k + 1)) * v j) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjk : k + 1 ≤ j.val := (Finset.mem_filter.mp hj).2
          have hexp : j.val - k = (j.val - (k + 1)) + 1 := by omega
          rw [hexp, pow_succ]; ring
        have hpow_neg : (-1 : ℤ) ^ (n - k) = -((-1 : ℤ) ^ (n - (k + 1))) := by
          have hexp : n - k = (n - (k + 1)) + 1 := by omega
          rw [hexp, pow_succ]; ring
        rw [hsum_neg, hpow_neg]; ring
      · by_cases hrk1 : r.val = k + 1
        · have hnotlt : ¬ (r.val < k) := by omega
          simp only [if_neg hrk, if_pos hrk1, if_neg hnotlt]
          rw [hrec ⟨k, by omega⟩]
          simp only [show k < k + 1 by omega, ↓reduceIte]
          exact congrArg v (Fin.ext (by dsimp only; omega))
        · simp only [hrk, hrk1, ↓reduceIte]
          rw [hrec r]
          by_cases hlt : r.val < k
          · simp [hlt, show r.val < k + 1 by omega]
          · have hnotlt1 : ¬ (r.val < k + 1) := by omega
            simp [hlt, hrk, hnotlt1, hrk1]
  have h0 := htail 0 (Nat.zero_le _) r
  have hprod : ((burauHomR negOneUnit n (deltaStep n) : Matrix (Fin n) (Fin n) ℤ)) =
      ((List.finRange (n - 1)).map fun i =>
        (burauHomR negOneUnit n (sigma i) : Matrix (Fin n) (Fin n) ℤ)).prod := by
    unfold deltaStep
    rw [map_list_prod, List.map_map, ← Units.coeHom_apply, map_list_prod, List.map_map]
    rfl
  rw [hprod]
  simp only [List.drop_zero, Nat.not_lt_zero, ↓reduceIte, Nat.zero_le, Finset.filter_true,
    Nat.sub_zero] at h0
  rw [h0]
  by_cases hr0 : r.val = 0
  · simp [hr0, altSum]
  · simp [hr0]

/-- `altSum` is preserved by `deltaStep n` under `burauHomR negOneUnit n`. -/
lemma altSum_burauHomR_negOne_deltaStep {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℤ) :
    altSum ((burauHomR negOneUnit n (deltaStep n) : Matrix (Fin n) (Fin n) ℤ).mulVec v) = altSum v := by
  unfold altSum
  have hsplit : ∑ j : Fin n, (-1 : ℤ) ^ j.val *
      ((burauHomR negOneUnit n (deltaStep n) : Matrix (Fin n) (Fin n) ℤ).mulVec v) j =
      ((burauHomR negOneUnit n (deltaStep n) : Matrix (Fin n) (Fin n) ℤ).mulVec v) ⟨0, by omega⟩ +
      ∑ j ∈ Finset.univ.filter fun j : Fin n => j.val ≠ 0,
        (-1 : ℤ) ^ j.val *
          ((burauHomR negOneUnit n (deltaStep n) : Matrix (Fin n) (Fin n) ℤ).mulVec v) j := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
    simp only [pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j; simp [Fin.ext_iff]
  rw [hsplit, burauHomR_negOne_deltaStep_mulVec hn v ⟨0, by omega⟩]
  simp only [↓reduceDIte]
  have hrest : ∑ j ∈ Finset.univ.filter fun j : Fin n => j.val ≠ 0,
      (-1 : ℤ) ^ j.val *
        ((burauHomR negOneUnit n (deltaStep n) : Matrix (Fin n) (Fin n) ℤ).mulVec v) j =
      -(∑ k ∈ Finset.univ.filter fun k : Fin n => k.val ≠ n - 1, (-1 : ℤ) ^ k.val * v k) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun j hj => ⟨j.val - 1, by omega⟩)
      (fun j hj => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega)
      (fun j₁ hj₁ j₂ hj₂ heq => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
        have := congrArg Fin.val heq; dsimp at this; ext; omega)
      (fun k hk => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact ⟨⟨k.val + 1, by omega⟩, by simp, Fin.ext (by dsimp only; omega)⟩)
      (fun j hj => by
        have hj0 : j.val ≠ 0 := (Finset.mem_filter.mp hj).2
        rw [burauHomR_negOne_deltaStep_mulVec hn v j]
        simp only [hj0, ↓reduceDIte]
        have hexp : (-1 : ℤ) ^ j.val = -(-1 : ℤ) ^ (j.val - 1) := by
          conv_lhs => rw [show j.val = (j.val - 1) + 1 by omega, pow_succ]
          ring
        rw [hexp]; ring)
  rw [hrest]
  have hsum_all : (∑ k ∈ Finset.univ.filter fun k : Fin n => k.val ≠ n - 1, (-1 : ℤ) ^ k.val * v k) +
      (-1 : ℤ) ^ (n - 1) * v ⟨n - 1, by omega⟩ = altSum v := by
    unfold altSum
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (⟨n - 1, by omega⟩ : Fin n))]
    congr 1
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext k; simp [Fin.ext_iff]
  have hpow : (-1 : ℤ) ^ n = -((-1 : ℤ) ^ (n - 1)) := by
    have : n = (n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ]
    ring
  change 2 * altSum v + (-1 : ℤ) ^ n * v ⟨n - 1, by omega⟩ + _ = altSum v
  linear_combination -hsum_all + v ⟨n - 1, by omega⟩ * hpow

/-- Powers of a matrix preserving `altSum` preserve `altSum`. -/
private lemma altSum_pow_mulVec {n : ℕ} {M : Matrix (Fin n) (Fin n) ℤ}
    (h : ∀ v, altSum (M.mulVec v) = altSum v) (k : ℕ) (v : Fin n → ℤ) :
    altSum ((M ^ k).mulVec v) = altSum v := by
  induction k with
  | zero => simp
  | succ m ihm => rw [pow_succ', ← Matrix.mulVec_mulVec, h, ihm]

/-- Formula for `fullTwist n` under `burauHomR negOneUnit n`:
`(B(-1)(Δ²) v)_r = 2 * altSum v + (-1)^n * v r`. -/
lemma burauHomR_negOne_fullTwist_mulVec {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℤ) (r : Fin n) :
    ((burauHomR negOneUnit n (fullTwist n) : Matrix (Fin n) (Fin n) ℤ).mulVec v) r =
      2 * altSum v + (-1 : ℤ) ^ n * v r := by
  have hpow : ∀ (k : ℕ) (hk : k ≤ n) (r : Fin n),
      (((burauHomR negOneUnit n (deltaStep n) : Matrix (Fin n) (Fin n) ℤ) ^ k).mulVec v) r =
        if h : r.val < k then 2 * altSum v + (-1 : ℤ) ^ n * v ⟨n - k + r.val, by omega⟩
        else v ⟨r.val - k, by omega⟩ := by
    intro k
    induction k with
    | zero =>
      intro _ r
      simp
    | succ k ih =>
      intro hk r
      rw [pow_succ', ← Matrix.mulVec_mulVec, burauHomR_negOne_deltaStep_mulVec hn,
        altSum_pow_mulVec (altSum_burauHomR_negOne_deltaStep hn)]
      by_cases hr0 : r.val = 0
      · rw [dif_pos hr0, dif_pos (by omega), ih (by omega), dif_neg (by dsimp only; omega)]
        exact congrArg (fun x => 2 * altSum v + (-1 : ℤ) ^ n * v x) (Fin.ext (by dsimp only; omega))
      · rw [dif_neg hr0, ih (by omega)]
        by_cases hlt : r.val < k + 1
        · rw [dif_pos hlt, dif_pos (by dsimp only; omega)]
          exact congrArg (fun x => 2 * altSum v + (-1 : ℤ) ^ n * v x)
            (Fin.ext (by dsimp only; omega))
        · rw [dif_neg hlt, dif_neg (by dsimp only; omega)]
          exact congrArg v (Fin.ext (by dsimp only; omega))
  rw [fullTwist_eq_pow, map_pow, Units.val_pow_eq_pow_val, hpow n le_rfl r]
  simp

/-- `altSum` is preserved by `fullTwist n` under `burauHomR negOneUnit n`. -/
lemma altSum_burauHomR_negOne_fullTwist {n : ℕ} (hn : 2 ≤ n) (v : Fin n → ℤ) :
    altSum ((burauHomR negOneUnit n (fullTwist n) : Matrix (Fin n) (Fin n) ℤ).mulVec v) = altSum v := by
  rw [fullTwist_eq_pow, map_pow, Units.val_pow_eq_pow_val]
  exact altSum_pow_mulVec (altSum_burauHomR_negOne_deltaStep hn) n v

/-- For odd `n ≥ 3`, `(burauHomR negOneUnit n (fullTwist n)) ^ 2 = 1`. -/
lemma burauHomR_negOne_fullTwist_sq_eq_one {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    burauHomR negOneUnit n (fullTwist n) ^ 2 = 1 := by
  have hneg1 : (-1 : ℤ) ^ n = -1 := Odd.neg_one_pow hodd
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_one]
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [pow_two, ← Matrix.mulVec_mulVec]
  ext r
  rw [burauHomR_negOne_fullTwist_mulVec (by omega),
    burauHomR_negOne_fullTwist_mulVec (by omega), Matrix.one_mulVec,
    altSum_burauHomR_negOne_fullTwist (by omega), hneg1]
  ring

/-- For even n ≥ 2 and integer m, the m-th power of the full-twist Burau matrix at −1 sends v to v + 2m(altSum v)𝟏, with 𝟏 the all-ones vector. -/
lemma burauHomR_negOne_fullTwist_zpow_even_mulVec {n : ℕ} (hn : 2 ≤ n) (heven : Even n)
    (m : ℤ) (v : Fin n → ℤ) (r : Fin n) :
    ((((burauHomR negOneUnit n (fullTwist n)) ^ m : (Matrix (Fin n) (Fin n) ℤ)ˣ) :
      Matrix (Fin n) (Fin n) ℤ).mulVec v) r =
      v r + 2 * m * altSum v := by
  have hpos1 : (-1 : ℤ) ^ n = 1 := Even.neg_one_pow heven
  set F := burauHomR negOneUnit n (fullTwist n) with hF
  have hf : ∀ (u : Fin n → ℤ) (r : Fin n),
      ((F : Matrix (Fin n) (Fin n) ℤ).mulVec u) r = u r + 2 * altSum u := by
    intro u r
    rw [hF, burauHomR_negOne_fullTwist_mulVec hn, hpos1]; ring
  have halt : ∀ u : Fin n → ℤ, altSum ((F : Matrix (Fin n) (Fin n) ℤ).mulVec u) = altSum u :=
    altSum_burauHomR_negOne_fullTwist hn
  have hcancel : ∀ u : Fin n → ℤ, (F : Matrix (Fin n) (Fin n) ℤ).mulVec
      (((F⁻¹ : (Matrix (Fin n) (Fin n) ℤ)ˣ) : Matrix (Fin n) (Fin n) ℤ).mulVec u) = u := by
    intro u
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have halt' : ∀ u : Fin n → ℤ,
      altSum (((F⁻¹ : (Matrix (Fin n) (Fin n) ℤ)ˣ) : Matrix (Fin n) (Fin n) ℤ).mulVec u) =
        altSum u := by
    intro u
    have h := halt (((F⁻¹ : (Matrix (Fin n) (Fin n) ℤ)ˣ) : Matrix (Fin n) (Fin n) ℤ).mulVec u)
    rw [hcancel] at h
    exact h.symm
  have hf' : ∀ (u : Fin n → ℤ) (r : Fin n),
      ((((F⁻¹ : (Matrix (Fin n) (Fin n) ℤ)ˣ) : Matrix (Fin n) (Fin n) ℤ)).mulVec u) r =
        u r - 2 * altSum u := by
    intro u r
    have h := hf (((F⁻¹ : (Matrix (Fin n) (Fin n) ℤ)ˣ) : Matrix (Fin n) (Fin n) ℤ).mulVec u) r
    rw [hcancel, halt'] at h
    rw [h]; ring
  clear_value F
  induction m using Int.induction_on generalizing v with
  | zero => simp
  | succ m ih =>
    rw [zpow_add_one, Units.val_mul, ← Matrix.mulVec_mulVec, ih, hf, halt]
    push_cast; ring
  | pred m ih =>
    rw [zpow_sub_one, Units.val_mul, ← Matrix.mulVec_mulVec, ih, hf', halt']
    push_cast; ring

/-- For `n ≥ 4`, `ker(burauHomR negOneUnit n)` is not contained in `Z(Bₙ)`. -/
lemma burauHomR_negOne_ker_not_le_center (hCtr : BraidGroupCenter) {n : ℕ} (hn : 4 ≤ n) :
    ¬ ((burauHomR negOneUnit n).ker ≤ Subgroup.center (BraidGroup n)) := by
  intro hle
  have h3n : 3 ≤ n := by omega
  let g : BraidGroup n := embedBraid h3n (fullTwist 3 ^ 2)
  have hmem : g ∈ (burauHomR negOneUnit n).ker := by
    rw [MonoidHom.mem_ker]
    apply Units.ext
    rw [Units.val_one]
    ext r c
    rw [burauHomR_embedBraid negOneUnit h3n (fullTwist 3 ^ 2) r c, map_pow,
      burauHomR_negOne_fullTwist_sq_eq_one le_rfl ⟨1, rfl⟩, Units.val_one]
    by_cases hr : r.val < 3 <;> by_cases hc : c.val < 3 <;>
      simp [hr, hc, Matrix.one_apply, Fin.ext_iff] <;> omega
  exact delta3_pow4_not_mem_center hn (hle hmem)

/-! ## 2. Relating `burauHomR negOneUnit` to `laurentEvalNegOne (alexanderOfHOMFLY ...)` -/

/-- Entrywise evaluation of `burauWordMat w` at `t = -1` equals `burauHomR negOneUnit n (braidOf w)`. -/
lemma laurentEvalUnit_negOne_burauWordMat {n : ℕ} (w : BraidWord n) (r c : Fin n) :
    laurentEvalUnit (-1) (burauWordMat w r c) =
      (burauHomR negOneUnit n (braidOf w) : Matrix (Fin n) (Fin n) ℤ) r c := by
  have hu : Units.map (laurentEvalUnit (-1)).toMonoidHom laurentTUnit = negOneUnit := by
    apply Units.ext
    change laurentEvalUnit (-1) (LaurentPolynomial.T 1) = -1
    simp [laurentEvalUnit, LaurentPolynomial.eval₂_T]
  have h := burauHomR_map (laurentEvalUnit (-1)) laurentTUnit (braidOf w)
  rw [hu] at h
  have hw : (burauHomR laurentTUnit n (braidOf w) : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) =
      burauWordMat w := burauHom_braidOf w
  rw [← h, hw, Matrix.map_apply]

/-- `laurentEvalUnit (-1)` is the evaluation `laurentEvalNegOne`. -/
private lemma laurentEvalUnit_neg_one_eq (p : LaurentPolynomial ℤ) :
    laurentEvalUnit (-1) p = laurentEvalNegOne p := by
  have hT : ∀ k : ℤ, laurentEvalUnit (-1) (LaurentPolynomial.T k) = (((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) :=
    fun k => by simp [laurentEvalUnit, LaurentPolynomial.eval₂_T]
  have hC : ∀ c : ℤ, laurentEvalUnit (-1) (LaurentPolynomial.C c) = c :=
    fun c => by simp [laurentEvalUnit, LaurentPolynomial.eval₂_C]
  unfold laurentEvalNegOne
  induction p using LaurentPolynomial.induction_on' with
  | C_mul_T k c =>
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (by simp), LaurentPolynomial.single_eq_C_mul_T, map_mul, hT, hC]
    by_cases hk : k % 2 = 0
    · rw [if_pos hk, Even.neg_one_zpow (Int.even_iff.mpr hk)]; simp
    · rw [if_neg hk, Odd.neg_one_zpow (Int.odd_iff.mpr (by omega))]; simp
  | add f g hf hg =>
    rw [map_add, hf, hg, AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index']
    · intro k; simp
    · intro k a b; split_ifs <;> ring

/-- The `(n - 1) × (n - 1)` minors of `burauHomR negOneUnit (m + 2) (braidOf w) - 1` generate
the principal ideal `(Δ_{cl(w)}(-1))` in `ℤ`. -/
lemma burauHomR_negOne_minors_span {m : ℕ} {w : BraidWord (m + 2)}
    (hCyc : IsSingleCycle (wordPerm w)) :
    Ideal.span {d : ℤ | ∃ r c : Fin (m + 2),
      d = (((burauHomR negOneUnit (m + 2) (braidOf w) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ) - 1).submatrix
        r.succAbove c.succAbove).det} =
    Ideal.span {laurentEvalNegOne (alexanderOfHOMFLY (homflyBraid w))} := by
  rw [← laurentEvalUnit_neg_one_eq]
  have hspan := burau_minors_span_eq w hCyc
  have hdet_map : ∀ r c : Fin (m + 2),
      laurentEvalUnit (-1) (((burauWordMat w - 1).submatrix r.succAbove c.succAbove).det) =
      (((burauHomR negOneUnit (m + 2) (braidOf w) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ) - 1).submatrix
        r.succAbove c.succAbove).det := by
    intro r c
    rw [RingHom.map_det]
    congr 1; ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.submatrix_apply, Matrix.sub_apply,
      map_sub, laurentEvalUnit_negOne_burauWordMat, Matrix.one_apply]
    split_ifs <;> simp
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro d ⟨r, c, rfl⟩
    have hmem : ((burauWordMat w - 1).submatrix r.succAbove c.succAbove).det ∈
        Ideal.span {alexanderOfHOMFLY (homflyBraid w)} := by
      rw [← hspan]; exact Ideal.subset_span ⟨r, c, rfl⟩
    rcases Ideal.mem_span_singleton.mp hmem with ⟨q, hq⟩
    rw [SetLike.mem_coe, Ideal.mem_span_singleton]
    refine ⟨laurentEvalUnit (-1) q, ?_⟩
    rw [← hdet_map r c, hq, map_mul]
  · rw [Ideal.span_singleton_le_iff_mem]
    have hmem : alexanderOfHOMFLY (homflyBraid w) ∈
        Ideal.span {d : LaurentPolynomial ℤ | ∃ r c : Fin (m + 2),
          d = ((burauWordMat w - 1).submatrix r.succAbove c.succAbove).det} := by
      rw [hspan]; exact Ideal.subset_span rfl
    refine Submodule.span_induction (p := fun x _ => laurentEvalUnit (-1) x ∈
        Ideal.span {d : ℤ | ∃ r c : Fin (m + 2),
          d = (((burauHomR negOneUnit (m + 2) (braidOf w) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℤ) - 1).submatrix
            r.succAbove c.succAbove).det}) ?_ ?_ ?_ ?_ hmem
    · rintro x ⟨r, c, rfl⟩
      rw [hdet_map r c]
      exact Ideal.subset_span ⟨r, c, rfl⟩
    · rw [map_zero]; exact Ideal.zero_mem _
    · intro x y _ _ hx hy; rw [map_add]; exact Ideal.add_mem _ hx hy
    · intro a x _ hx; rw [smul_eq_mul, map_mul]; exact Ideal.mul_mem_left _ _ hx

/-- Two braid words on `n ≥ 2` strands whose permutations are single cycles, with the same `burauHomR negOneUnit` image have equal `Δ(-1)`. -/
lemma laurentEvalNegOne_eq_of_burauHomR_negOne_eq {n : ℕ}
    (hn : 2 ≤ n) {w₁ w₂ : BraidWord n}
    (hCyc₁ : IsSingleCycle (wordPerm w₁)) (hCyc₂ : IsSingleCycle (wordPerm w₂))
    (hB : burauHomR negOneUnit n (braidOf w₁) = burauHomR negOneUnit n (braidOf w₂)) :
    laurentEvalNegOne (alexanderOfHOMFLY (homflyBraid w₁)) =
      laurentEvalNegOne (alexanderOfHOMFLY (homflyBraid w₂)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hs1 := burauHomR_negOne_minors_span hCyc₁
  have hs2 := burauHomR_negOne_minors_span hCyc₂
  rw [hB] at hs1
  have hsp : Ideal.span {laurentEvalNegOne (alexanderOfHOMFLY (homflyBraid w₁))} =
      Ideal.span {laurentEvalNegOne (alexanderOfHOMFLY (homflyBraid w₂))} := hs1.symm.trans hs2
  have h12 : laurentEvalNegOne (alexanderOfHOMFLY (homflyBraid w₂)) ∣
      laurentEvalNegOne (alexanderOfHOMFLY (homflyBraid w₁)) := by
    rw [← Ideal.mem_span_singleton, ← hsp]; exact Ideal.subset_span rfl
  have h21 : laurentEvalNegOne (alexanderOfHOMFLY (homflyBraid w₁)) ∣
      laurentEvalNegOne (alexanderOfHOMFLY (homflyBraid w₂)) := by
    rw [← Ideal.mem_span_singleton, hsp]; exact Ideal.subset_span rfl
  have hassoc := Int.associated_iff_natAbs.mp (associated_of_dvd_dvd h12 h21)
  have hm1 := alexanderOfHOMFLY_eval_neg_one_mod_four (by omega) hCyc₁
  have hm2 := alexanderOfHOMFLY_eval_neg_one_mod_four (by omega) hCyc₂
  omega

/-- Special `B₄` unknot word `w₄ = σ₁⁻¹ σ₂ σ₃`. -/
def specialUnknot4 : BraidWord 4 :=
  [(⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨2, by decide⟩, true)]

lemma isSingleCycle_specialUnknot4 : IsSingleCycle (wordPerm specialUnknot4) := by
  refine ⟨by decide, fun i j => ?_⟩
  fin_cases i <;> fin_cases j
  · exact ⟨0, rfl⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨0, rfl⟩
  · exact ⟨1, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨2, by decide⟩
  · exact ⟨3, by decide⟩
  · exact ⟨0, rfl⟩

/-- For any `m : ℤ` and any `w : BraidWord 4` whose permutation is a single cycle and
which has the same Burau matrix at `t = -1` as `w₄ · Δ^{2m}`, where `w₄` is `specialUnknot4`, we have
`Δ_{cl(w)}(-1) = 1`. -/
lemma laurentEvalNegOne_specialUnknot4_twist (m : ℤ)
    {w : BraidWord 4} (hCyc : IsSingleCycle (wordPerm w))
    (hB : burauHomR negOneUnit 4 (braidOf w) =
      burauHomR negOneUnit 4 (braidOf specialUnknot4 * (fullTwist 4) ^ m)) :
    laurentEvalNegOne (alexanderOfHOMFLY (homflyBraid w)) = 1 := by
  have hM0 : (burauHomR negOneUnit 4 (braidOf specialUnknot4) : Matrix (Fin 4) (Fin 4) ℤ) =
      !![0, 2, -2, 1; -1, 4, -4, 2; 0, 1, 0, 0; 0, 0, 1, 0] := by
    have hmul : (burauHomR negOneUnit 4 (braidOf specialUnknot4) : Matrix (Fin 4) (Fin 4) ℤ) =
        burauGenInvMat negOneUnit ⟨0, by decide⟩ *
        (burauGenMat negOneUnit ⟨1, by decide⟩ * burauGenMat negOneUnit ⟨2, by decide⟩) := by
      simp only [specialUnknot4, braidOf, List.map_cons, List.map_nil, List.prod_cons,
        List.prod_nil, map_mul, map_inv, burauHomR_sigma, mul_one, Bool.false_eq_true, ↓reduceIte]
      rfl
    rw [hmul]
    ext r c
    fin_cases r <;> fin_cases c <;> decide
  have hMm : (burauHomR negOneUnit 4 (braidOf w) : Matrix (Fin 4) (Fin 4) ℤ) =
      fun r c =>
        (!![0, 2, -2, 1; -1, 4, -4, 2; 0, 1, 0, 0; 0, 0, 1, 0] : Matrix (Fin 4) (Fin 4) ℤ) r c +
          2 * m * (-1 : ℤ) ^ c.val := by
    rw [hB, map_mul, Units.val_mul, map_zpow, hM0]
    ext r c
    have hcol := burauHomR_negOne_fullTwist_zpow_even_mulVec (n := 4) (by omega) ⟨2, rfl⟩ m
      (Pi.single c (1 : ℤ))
    have hM_mul : ∀ P Q : Matrix (Fin 4) (Fin 4) ℤ,
        (P * Q) r c = (P.mulVec (Q.mulVec (Pi.single c (1 : ℤ) : Fin 4 → ℤ))) r := by
      intro P Q
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one]; rfl
    rw [hM_mul]
    have hvec : (((burauHomR negOneUnit 4 (fullTwist 4)) ^ m : (Matrix (Fin 4) (Fin 4) ℤ)ˣ) :
        Matrix (Fin 4) (Fin 4) ℤ).mulVec (Pi.single c 1) =
        fun j => ((Pi.single c (1 : ℤ) : Fin 4 → ℤ) j) + 2 * m * (-1 : ℤ) ^ c.val := by
      ext j; rw [hcol j]
      have halt : altSum (Pi.single c (1 : ℤ)) = (-1 : ℤ) ^ c.val := by
        unfold altSum
        rw [Finset.sum_eq_single c (fun x _ hx => by simp [Pi.single_eq_of_ne hx]) (by simp)]
        simp
      rw [halt]
    rw [hvec]
    fin_cases r <;> fin_cases c <;>
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, Pi.single_apply] <;> ring
  have hdet1 : (((burauHomR negOneUnit 4 (braidOf w) : Matrix (Fin 4) (Fin 4) ℤ) - 1).submatrix
      (0 : Fin 4).succAbove (0 : Fin 4).succAbove).det = 1 := by
    have hsub : ((burauHomR negOneUnit 4 (braidOf w) : Matrix (Fin 4) (Fin 4) ℤ) - 1).submatrix
        (0 : Fin 4).succAbove (0 : Fin 4).succAbove =
        !![3 - 2 * m, -4 + 2 * m, 2 - 2 * m; 1 - 2 * m, -1 + 2 * m, -2 * m;
          -2 * m, 1 + 2 * m, -1 - 2 * m] := by
      ext i j
      have hent := congrFun (congrFun hMm ((0 : Fin 4).succAbove i)) ((0 : Fin 4).succAbove j)
      rw [Matrix.submatrix_apply, Matrix.sub_apply, hent]
      fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply] <;> ring
    rw [hsub, Matrix.det_fin_three]
    simp
    ring
  have hspan := burauHomR_negOne_minors_span (m := 2) hCyc
  have h1mem : (1 : ℤ) ∈ Ideal.span {laurentEvalNegOne (alexanderOfHOMFLY (homflyBraid w))} := by
    rw [← hspan]
    exact Ideal.subset_span ⟨0, 0, hdet1.symm⟩
  have hdvd : laurentEvalNegOne (alexanderOfHOMFLY (homflyBraid w)) ∣ 1 :=
    Ideal.mem_span_singleton.mp h1mem
  have hmod := alexanderOfHOMFLY_eval_neg_one_mod_four (by omega) hCyc
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with h | h
  · exact h
  · omega

/-! ## 3. Helper lemmas for full-twist permutation and exponent sum -/

/-- Value of the adjacent transposition `adjSwap i`. -/
private lemma adjSwap_val {n : ℕ} (i : Fin (n - 1)) (y : Fin n) :
    (adjSwap i y).val =
      if y.val = i.val then i.val + 1 else if y.val = i.val + 1 then i.val else y.val := by
  unfold adjSwap
  rw [Equiv.swap_apply_def]
  simp only [Fin.ext_iff]
  split_ifs <;> rfl

/-- Strand permutation of the suffix `σ_k ⋯ σ_{n-2}` of `deltaStep n`. -/
private lemma adjSwap_drop_prod_val {n : ℕ} (d : ℕ) : ∀ (k : ℕ), k ≤ n - 1 → (n - 1) - k = d →
    ∀ x : Fin n,
      ((((List.finRange (n - 1)).drop k).map fun i => adjSwap (n := n) i).prod x).val =
        if x.val < k then x.val else if x.val = n - 1 then k else x.val + 1 := by
  induction d with
  | zero =>
    intro k hk hdiff x
    have hdrop : (List.finRange (n - 1)).drop k = [] := by
      rw [List.drop_eq_nil_iff, List.length_finRange]; omega
    rw [hdrop, List.map_nil, List.prod_nil, Equiv.Perm.coe_one, id_eq]
    have := x.isLt
    split_ifs <;> omega
  | succ d ih =>
    intro k hk hdiff x
    have hklt : k < n - 1 := by omega
    have hdrop : (List.finRange (n - 1)).drop k =
        ⟨k, hklt⟩ :: (List.finRange (n - 1)).drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by rw [List.length_finRange]; exact hklt)]
      simp
    rw [hdrop, List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, adjSwap_val,
      ih (k + 1) (by omega) (by omega)]
    have := x.isLt
    dsimp only
    split_ifs <;> omega

lemma braidPermHom_fullTwist (n : ℕ) : braidPermHom n (fullTwist n) = 1 := by
  by_cases hn : n ≤ 1
  · have : Subsingleton (Fin n) := ⟨fun a b => Fin.ext (by omega)⟩
    exact Equiv.ext fun x => Subsingleton.elim _ _
  · have hstep : ∀ (x : Fin n),
        (braidPermHom n (deltaStep n) x).val = (x.val + 1) % n := by
      intro x
      have hprod : braidPermHom n (deltaStep n) =
          ((List.finRange (n - 1)).map fun i => adjSwap (n := n) i).prod := by
        unfold deltaStep
        rw [map_list_prod, List.map_map]
        congr 1
      have h0 := adjSwap_drop_prod_val (n := n) _ 0 (Nat.zero_le _) rfl x
      rw [List.drop_zero, ← hprod] at h0
      rw [h0, if_neg (Nat.not_lt_zero _)]
      by_cases hx : x.val = n - 1
      · rw [if_pos hx, hx, show n - 1 + 1 = n by omega, Nat.mod_self]
      · rw [if_neg hx, Nat.mod_eq_of_lt (by omega)]
    rw [fullTwist_eq_pow, map_pow]
    have hpow : ∀ (k : ℕ) (x : Fin n),
        ((braidPermHom n (deltaStep n) ^ k) x).val = (x.val + k) % n := by
      intro k; induction k with
      | zero => intro x; simp [Nat.mod_eq_of_lt x.isLt]
      | succ k ih =>
        intro x
        rw [pow_succ', Equiv.Perm.mul_apply, hstep, ih, Nat.mod_add_mod, add_assoc]
    ext x
    rw [hpow n x, Equiv.Perm.coe_one, id_eq, Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]

lemma wordExpSum_eq_length_of_pos {n : ℕ} {w : BraidWord n} (hw : IsPositiveWord w) :
    wordExpSum w = (w.length : ℤ) := by
  induction w with
  | nil => simp [wordExpSum]
  | cons x xs ih =>
    have hx : x.2 = true := hw x List.mem_cons_self
    have hxs : IsPositiveWord xs := fun y hy => hw y (List.mem_cons_of_mem _ hy)
    simp only [wordExpSum, List.map_cons, List.sum_cons, hx, ↓reduceIte, List.length_cons,
      Nat.cast_add, Nat.cast_one]
    rw [← wordExpSum, ih hxs]; ring

/-! ## 4. Theorem C: Positive braid witnesses with prescribed Jones evaluations -/

/-- **(C) Positive witnesses.** Let `S` be a finite set of roots of unity, `J` a knot, and an integer `n ≥ max(3, b(J))`. Suppose
`-1 ∉ S`, or `n ≥ 5` is odd, or `n = 4` and `J` is the unknot. Then there are `c > 0` and hyperbolic knots `K_j`,
closures of positive braids and of braid index exactly `n`, with `V_{K_j}(z) = V_J(z)` for `z ∈ S`,
`u(K_j) = g(K_j) → ∞`, and `vol(K_j) ≥ c g(K_j)`. The hypotheses `h…` are published theorems of Section 5. -/
theorem positive_braid_witnesses_C
    (hMostow : MostowPrasadRigidity) (hBr : BirmanBraidMappingClass) (hCtr : BraidGroupCenter) (hFill : BraidAxisDehnFilling)
    (hPMF : ThurstonPMFCompactHausdorff) (hEmb : ThurstonCurveEmbeddingPMF) (hDyn : NielsenThurstonDynamics)
    (hUE : PseudoAnosovUniqueErgodicity) (hTw : DehnTwistConvergence) (hPA : ThurstonPennerPseudoAnosov)
    (hFaith : FarbMargalitCurveFaithful) (hSlopes : FourPuncturedSphereSlopes) (hPSL2 : FourPuncturedSpherePSL2)
    (hMM1 : MasurMinskyHyperbolic) (hMM2 : MasurMinskyPositiveTranslation) (hKl : KlarreichBoundary)
    (hBH : BridsonHaefligerQuasiGeodesic) (hArcConn : ArcGraphConnected)
    (hHyp : ThurstonMappingTorusHyperbolic) (hFS : FuterSchleimerCuspHeight) (hFKP1 : FKPLongDehnFilling)
    (hArtinCl : ArtinBraidClosureInvariance) (hMarkov : MarkovBraidStabilization)
    (hHomfly : HOMFLYIsotopyInvariance) (hGenus : StallingsPositiveBraidGenus) (hUnk : KegelPositiveBraidUnknotting) (hFW : FranksWilliamsBraidIndex) :
    ∀ (S : Finset ℂ), (∀ z ∈ S, IsRootOfUnity z) → ∀ (J : Circle → S3), IsOrientedKnot J →
    ∀ (n : ℕ), max 3 (braidIndex J) ≤ n →
      ((-1 : ℂ) ∉ S ∨ (5 ≤ n ∧ Odd n) ∨ (n = 4 ∧ OrientedAmbientIsotopic J unknot)) →
      ∃ (c : ℝ) (K : ℕ → (Circle → S3)), 0 < c ∧
        (∀ j : ℕ, IsOrientedKnot (K j) ∧ IsHyperbolic (S3Compl (Set.range (K j))) ∧
          (∃ (m : ℕ) (w : BraidWord m), IsPositiveWord w ∧ IsSingleCycle (wordPerm w) ∧
            OrientedAmbientIsotopic (K j) (closedBraidKnotMap w)) ∧
          braidIndex (K j) = n ∧ (∀ z ∈ S, jonesEvalKnot (K j) z = jonesEvalKnot J z) ∧
          unknottingNumber (K j) = seifertGenus (K j) ∧ c * (seifertGenus (K j) : ℝ) ≤ vol (S3Compl (Set.range (K j)))) ∧
        Filter.Tendsto (fun j => seifertGenus (K j)) Filter.atTop Filter.atTop := by
  intro S hS J hJ n hn_max hcase
  have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hn_max
  have hbn : braidIndex J ≤ n := le_trans (le_max_right _ _) hn_max
  -- Step 1: Choose an n-braid word w_J representing J (using specialUnknot4 in the (n = 4, J ~ unknot) case)
  have hwJ_ex : ∃ w_J : BraidWord n, IsSingleCycle (wordPerm w_J) ∧
      OrientedAmbientIsotopic J (closedBraidKnotMap w_J) ∧
      (∀ h4 : n = 4, OrientedAmbientIsotopic J unknot →
        w_J = h4 ▸ specialUnknot4) := by
    by_cases h4u : n = 4 ∧ OrientedAmbientIsotopic J unknot
    · rcases h4u with ⟨rfl, hJu⟩
      exact ⟨specialUnknot4, isSingleCycle_specialUnknot4,
        orientedAmbientIsotopic_trans hJu (orientedAmbientIsotopic_unknot_special4 hMarkov),
        fun _ _ => rfl⟩
    · rcases exists_braidWord_of_le hMarkov hJ hbn with ⟨w_J, hCycJ, hIsoJ⟩
      exact ⟨w_J, hCycJ, hIsoJ, fun h4 hJu => False.elim (h4u ⟨h4, hJu⟩)⟩
  rcases hwJ_ex with ⟨w_J, hCycJ, hIsoJ, hwJ_spec⟩
  -- Step 2: For each z ∈ S \ {1, -1}, pick A_z : ℂˣ and L_z ≥ 1 with A_z⁻⁴ = z, A_z⁴ ≠ ±1 and A_z^(4 L_z) = 1
  let S' : Finset ℂ := S.filter fun z => z ≠ 1 ∧ z ≠ -1
  have hroot_ex : ∀ z : ℂ, z ∈ S' →
      ∃ (A : ℂˣ) (L : ℕ), 1 ≤ L ∧ (A : ℂ) ^ (-4 : ℤ) = z ∧
        (A : ℂ) ^ 4 ≠ 1 ∧ (A : ℂ) ^ 4 ≠ -1 ∧ (A : ℂ) ^ (4 * L) = 1 := by
    intro z hz
    have hzS : z ∈ S := (Finset.mem_filter.mp hz).1
    have hz1 : z ≠ 1 := (Finset.mem_filter.mp hz).2.1
    have hzm1 : z ≠ -1 := (Finset.mem_filter.mp hz).2.2
    rcases hS z hzS with ⟨L, hLpos, hzL⟩
    have hznorm : ‖z‖ = 1 := by
      have h1 : ‖z‖ ^ L = 1 := by rw [← norm_pow, hzL, norm_one]
      have hnn : 0 ≤ ‖z‖ := norm_nonneg z
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ‖z‖ ^ L < 1 ^ L := pow_lt_pow_left₀ hlt hnn (by omega)
        rw [one_pow] at this; linarith
      · have : 1 ^ L < ‖z‖ ^ L := pow_lt_pow_left₀ hgt zero_le_one (by omega)
        rw [one_pow] at this; linarith
    have hz_exp : Complex.exp ((Complex.arg z : ℝ) * Complex.I) = z := by
      have h := Complex.norm_mul_exp_arg_mul_I z
      rwa [hznorm, Complex.ofReal_one, one_mul] at h
    let A : ℂˣ := Units.mk0 (Complex.exp ((-Complex.arg z / 4 : ℝ) * Complex.I)) (Complex.exp_ne_zero _)
    have hA4 : (A : ℂ) ^ 4 = z⁻¹ := by
      change (Complex.exp ((-Complex.arg z / 4 : ℝ) * Complex.I)) ^ 4 = z⁻¹
      conv_rhs => rw [← hz_exp]
      rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
      congr 1; push_cast; ring
    have hAneg4 : (A : ℂ) ^ (-4 : ℤ) = z := by
      rw [zpow_neg, show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, hA4, inv_inv]
    refine ⟨A, L, hLpos, hAneg4, ?_, ?_, ?_⟩
    · rw [hA4]; intro h; exact hz1 (by rw [← inv_inv z, h, inv_one])
    · rw [hA4]; intro h; exact hzm1 (by rw [← inv_inv z, h, inv_neg, inv_one])
    · rw [pow_mul, hA4, inv_pow, hzL, inv_one]
  choose Az Lz hLz_pos hAz_eq hAz4_ne1 hAz4_nem1 hAz_ord using hroot_ex
  -- Common even period M ≥ 2 divisible by 4 * Lz z for all z ∈ S'
  let M : ℕ := 2 * ∏ z ∈ S'.attach, (4 * Lz z.1 z.2)
  have hM_pos : 1 ≤ M := by
    have hprod : 0 < ∏ z ∈ S'.attach, (4 * Lz z.1 z.2) :=
      Finset.prod_pos fun z _ => Nat.mul_pos (by decide) (hLz_pos z.1 z.2)
    omega
  have hM_even : Even M := ⟨∏ z ∈ S'.attach, (4 * Lz z.1 z.2), by dsimp [M]; ring⟩
  have hAz_powM : ∀ (z : ℂ) (hz : z ∈ S'), (Az z hz : ℂ) ^ M = 1 := by
    intro z hz
    have hdvd : (4 * Lz z hz) ∣ M := by
      dsimp [M]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ (Finset.mem_attach S' ⟨z, hz⟩)) 2
    rcases hdvd with ⟨q, hq⟩
    rw [hq, pow_mul, hAz_ord z hz, one_pow]
  -- Step 3: Build the finite family of non-central normal subgroups of Bₙ
  let tlSub (z : ℂ) (hz : z ∈ S') : Subgroup (BraidGroup n) :=
    ⨅ p : Fin (n + 1), (tlCellRep (Az z hz) n p.val).ker
  have htlSub_normal : ∀ (z : ℂ) (hz : z ∈ S'), (tlSub z hz).Normal := fun z hz =>
    Subgroup.normal_iInf_normal fun p => (tlCellRep (Az z hz) n p.val).normal_ker
  have htlSub_noncent : ∀ (z : ℂ) (hz : z ∈ S'), ¬ (tlSub z hz ≤ Subgroup.center (BraidGroup n)) := by
    intro z hz hle
    have hmem : sigma (⟨0, by omega⟩ : Fin (n - 1)) ^ M ∈ tlSub z hz := by
      rw [Subgroup.mem_iInf]
      intro p
      rw [MonoidHom.mem_ker]
      exact tlCellRep_sigma_pow_eq_one (Az z hz) (hAz4_nem1 z hz) (hAz_powM z hz) hM_even ⟨0, by omega⟩
    exact sigma_pow_not_mem_center hn3 hM_pos (hle hmem)
  -- Enumerate S'
  let eS : Fin S'.card ≃ {z // z ∈ S'} := S'.equivFin.symm
  -- Determine whether we also include ker(burauHomR negOneUnit n)
  let needNeg1 : Bool := decide ((-1 : ℂ) ∈ S)
  let r : ℕ := S'.card + if needNeg1 then 1 else 0
  let N : Fin r → Subgroup (BraidGroup n) := fun idx =>
    if h : idx.val < S'.card then
      let z := eS ⟨idx.val, h⟩
      tlSub z.1 z.2
    else (burauHomR negOneUnit n).ker
  have hN_normal : ∀ idx : Fin r, (N idx).Normal := by
    intro idx
    dsimp [N]
    split_ifs with h
    · exact htlSub_normal _ _
    · exact (burauHomR negOneUnit n).normal_ker
  have hN_noncent : ∀ idx : Fin r, ¬ (N idx ≤ Subgroup.center (BraidGroup n)) := by
    intro idx
    dsimp [N]
    split_ifs with h
    · exact htlSub_noncent _ _
    · have hneg1_mem : (-1 : ℂ) ∈ S := by
        by_contra hnot
        have hfalse : needNeg1 = false := by simp [needNeg1, hnot]
        have := idx.isLt
        simp [r, hfalse] at this
        omega
      have hn4 : 4 ≤ n := by
        rcases hcase with hnot | ⟨h5, _⟩ | ⟨h4, _⟩
        · exact False.elim (hnot hneg1_mem)
        · omega
        · omega
      exact burauHomR_negOne_ker_not_le_center hCtr hn4
  -- Step 4: Invoke Theorem A (`kernel_principle_A`)
  rcases kernel_principle_A hMostow hBr hCtr hFill hPMF hEmb hDyn hUE hTw hPA hFaith hSlopes hPSL2
      hMM1 hMM2 hKl hBH hArcConn hHyp hFS hFKP1 n hn3 r N hN_normal hN_noncent
      (braidOf w_J) with ⟨c₀, C₀, k₀, hBraid, hc₀, hC₀, hh_props, hh_vol⟩
  -- Step 5: Construct positive braid words W_j for each j : ℕ
  have hW_ex : ∀ j : ℕ, ∃ (W : BraidWord n) (w' : BraidWord n) (mj : ℕ),
      let kj := k₀ + j + 1
      IsPositiveWord W ∧ IsPositiveWord w' ∧
      M ∣ mj ∧ kj ≤ mj ∧ (mj : ℝ) ≤ (C₀ + 1) * kj + (w_J.length : ℝ) + 1 + M ∧
      braidOf W = fullTwist n * braidOf w' ∧
      braidOf W = hBraid kj * braidOf w_J * (fullTwist n) ^ (mj : ℤ) ∧
      wordExpSum W = wordExpSum w_J + ((n * (n - 1) : ℕ) : ℤ) * (mj : ℤ) := by
    intro j
    let kj := k₀ + j + 1
    -- Extract a word u_j spelling hBraid kj of length = wordLength (hBraid kj)
    have hne_len : {k : ℕ | ∃ u : BraidWord n, braidOf u = hBraid kj ∧ u.length = k}.Nonempty := by
      rcases braidOf_surjective n (hBraid kj) with ⟨u, hu⟩
      exact ⟨u.length, u, hu, rfl⟩
    rcases Nat.sInf_mem hne_len with ⟨uj, huj_braid, huj_len⟩
    have huj_len_le : (uj.length : ℝ) ≤ C₀ * kj := by
      rw [huj_len]; exact (hh_props kj).2.2.2
    have huj_exp : wordExpSum uj = 0 := by
      rcases (hh_props kj).2.2.1 with ⟨u', hu', hu'exp⟩
      have h1 := congrArg (expSumHom n) (huj_braid.trans hu'.symm)
      rw [expSumHom_braidOf, expSumHom_braidOf, hu'exp] at h1
      exact Multiplicative.ofAdd.injective h1
    let mj : ℕ := M * ((uj.length + w_J.length + kj + 1) / M + 1)
    have hM_dvd : M ∣ mj := dvd_mul_right M _
    have hmj_gt : uj.length + w_J.length + kj + 1 ≤ mj := by
      dsimp [mj]
      have hdiv := Nat.lt_mul_div_succ (uj.length + w_J.length + kj + 1) (by omega : 0 < M)
      omega
    have hmj_le_nat : mj ≤ uj.length + w_J.length + kj + 1 + M := by
      dsimp [mj]
      rw [Nat.mul_add, Nat.mul_one]
      have hdiv := Nat.mul_div_le (uj.length + w_J.length + kj + 1) M
      omega
    have hmj_le : (mj : ℝ) ≤ (C₀ + 1) * kj + (w_J.length : ℝ) + 1 + M := by
      have h1 : (mj : ℝ) ≤ (uj.length : ℝ) + (w_J.length : ℝ) + (kj : ℝ) + 1 + (M : ℝ) := by
        exact_mod_cast hmj_le_nat
      linarith
    have hneg_lt : ((uj ++ w_J).filter fun x => !x.2).length < mj := by
      have h1 : ((uj ++ w_J).filter fun x => !x.2).length ≤ (uj ++ w_J).length :=
        List.length_filter_le _ _
      rw [List.length_append] at h1
      omega
    rcases exists_posWord_absorb_fullTwist hCtr hn3 (uj ++ w_J) mj hneg_lt with ⟨w', hw'Pos, hw'Eq⟩
    let W : BraidWord n := fullTwistWord n ++ w'
    have hW_pos : IsPositiveWord W := fun x hx =>
      (List.mem_append.mp hx).elim (isPositiveWord_fullTwistWord n x) (hw'Pos x)
    have hW_ft : braidOf W = fullTwist n * braidOf w' := by
      rw [braidOf_append, braidOf_fullTwistWord]
    have hW_eq : braidOf W = hBraid kj * braidOf w_J * (fullTwist n) ^ (mj : ℤ) := by
      rw [hW_ft, ← hw'Eq, braidOf_append, huj_braid, zpow_natCast]
    have hW_exp : wordExpSum W = wordExpSum w_J + ((n * (n - 1) : ℕ) : ℤ) * (mj : ℤ) := by
      have h1 := congrArg (expSumHom n) hW_eq
      rw [expSumHom_braidOf, map_mul, map_mul, map_zpow, ← huj_braid, expSumHom_braidOf,
        huj_exp, expSumHom_braidOf, expSumHom_fullTwist] at h1
      rw [← ofAdd_zsmul, ← ofAdd_add, ← ofAdd_add] at h1
      have h2 := Multiplicative.ofAdd.injective h1
      simp only [zero_add, zsmul_eq_mul] at h2
      rw [h2]; push_cast; ring
    exact ⟨W, w', mj, hW_pos, hw'Pos, hM_dvd, by omega, hmj_le, hW_ft, hW_eq, hW_exp⟩
  choose W w' mj hW_pos hw'_pos hM_dvd hmj_ge hmj_le hW_ft hW_eq hW_exp using hW_ex
  -- Step 6: Compute linear volume-to-genus constant c > 0
  let Cg : ℝ := ((n * (n - 1) : ℕ) : ℝ) * (C₀ + 1 + (w_J.length : ℝ) + 1 + (M : ℝ)) + (w_J.length : ℝ) + 1
  have hCg_pos : 0 < Cg := by
    have h1 : (0 : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) * (C₀ + 1 + (w_J.length : ℝ) + 1 + (M : ℝ)) := by positivity
    linarith [show (0 : ℝ) ≤ (w_J.length : ℝ) from Nat.cast_nonneg _]
  refine ⟨c₀ / Cg, fun j => closedBraidKnotMap (W j), div_pos hc₀ hCg_pos, ?_, ?_⟩
  · intro j
    let kj := k₀ + j + 1
    have hkj_ge : k₀ ≤ kj := by omega
    have hkj_pos : (1 : ℝ) ≤ (kj : ℝ) := by exact_mod_cast (show 1 ≤ kj by omega)
    have hpermW : wordPerm (W j) = wordPerm w_J := by
      have h1 := congrArg (braidPermHom n) (hW_eq j)
      rw [braidPermHom_braidOf, map_mul, map_mul, map_zpow, braidPermHom_braidOf,
        braidPermHom_fullTwist, one_zpow, mul_one] at h1
      have hpure : braidPermHom n (hBraid kj) = 1 :=
        MonoidHom.mem_ker.mp ((isPureBraid_iff _).mp (hh_props kj).1)
      rw [hpure, one_mul] at h1
      exact h1
    have hCycW : IsSingleCycle (wordPerm (W j)) := by rw [hpermW]; exact hCycJ
    have hRange : Set.range (closedBraidKnotMap (W j)) = closedBraid (W j) :=
      range_closedBraidKnotMap (W j) hCycW
    have hvol := hh_vol kj hkj_ge (mj j : ℤ) (W j) (hW_eq j)
    have hHypW : IsHyperbolic (S3Compl (Set.range (closedBraidKnotMap (W j)))) := by
      rw [hRange]; exact hvol.1
    have hvolW : c₀ * (kj : ℝ) ≤ vol (S3Compl (Set.range (closedBraidKnotMap (W j)))) := by
      rw [hRange]; exact hvol.2
    have hbiW : braidIndex (closedBraidKnotMap (W j)) = n :=
      hFW n (W j) (hW_pos j) hCycW ⟨w' j, hw'_pos j, hW_ft j⟩
    have hgenW := hGenus n (W j) (hW_pos j) hCycW
    have hunkW := hUnk n (W j) (hW_pos j) hCycW
    have hWlen : ((W j).length : ℤ) = wordExpSum w_J + ((n * (n - 1) : ℕ) : ℤ) * (mj j : ℤ) := by
      rw [← wordExpSum_eq_length_of_pos (hW_pos j), hW_exp j]
    have hgen_le : (seifertGenus (closedBraidKnotMap (W j)) : ℝ) ≤ Cg * (kj : ℝ) := by
      have h1 : (seifertGenus (closedBraidKnotMap (W j)) : ℝ) ≤ ((W j).length : ℝ) + 1 := by
        have hnat : seifertGenus (closedBraidKnotMap (W j)) ≤ (W j).length + 1 := by omega
        exact_mod_cast hnat
      have hlen_R : ((W j).length : ℝ) = (wordExpSum w_J : ℝ) + ((n * (n - 1) : ℕ) : ℝ) * (mj j : ℝ) := by
        exact_mod_cast hWlen
      have hexp_le : (wordExpSum w_J : ℝ) ≤ (w_J.length : ℝ) := by
        have habs : ∀ u : BraidWord n, wordExpSum u ≤ (u.length : ℤ) := by
          intro u; induction u with
          | nil => simp [wordExpSum]
          | cons x xs ih =>
            rcases x with ⟨_, b⟩; cases b <;> simp [wordExpSum] at ih ⊢ <;> omega
        exact_mod_cast habs w_J
      have hmj_bound : (mj j : ℝ) ≤ (C₀ + 1 + (w_J.length : ℝ) + 1 + (M : ℝ)) * (kj : ℝ) := by
        have := hmj_le j
        nlinarith
      have hnn : (0 : ℝ) ≤ ((n * (n - 1) : ℕ) : ℝ) := Nat.cast_nonneg _
      have hmul_bound : ((n * (n - 1) : ℕ) : ℝ) * (mj j : ℝ) ≤
          ((n * (n - 1) : ℕ) : ℝ) * ((C₀ + 1 + (w_J.length : ℝ) + 1 + (M : ℝ)) * (kj : ℝ)) :=
        mul_le_mul_of_nonneg_left hmj_bound hnn
      dsimp only [Cg]
      nlinarith
    have hvol_gen : (c₀ / Cg) * (seifertGenus (closedBraidKnotMap (W j)) : ℝ) ≤
        vol (S3Compl (Set.range (closedBraidKnotMap (W j)))) := by
      have h1 : (c₀ / Cg) * (seifertGenus (closedBraidKnotMap (W j)) : ℝ) ≤ (c₀ / Cg) * (Cg * (kj : ℝ)) :=
        mul_le_mul_of_nonneg_left hgen_le (div_pos hc₀ hCg_pos).le
      have h2 : (c₀ / Cg) * (Cg * (kj : ℝ)) = c₀ * (kj : ℝ) := by
        field_simp [hCg_pos.ne']
      linarith
    -- Check Jones evaluations on all z ∈ S
    have hjones : ∀ z ∈ S, jonesEvalKnot (closedBraidKnotMap (W j)) z = jonesEvalKnot J z := by
      intro z hz
      by_cases hz1 : z = 1
      · subst hz1
        rw [jonesEvalKnot_one_of_braid hHomfly (by omega) hCycW (orientedAmbientIsotopic_refl _),
          jonesEvalKnot_one_of_braid hHomfly (by omega) hCycJ hIsoJ]
      · by_cases hzm1 : z = -1
        · subst hzm1
          rw [jonesEvalKnot_neg_one_of_braid hHomfly (by omega) hCycW (orientedAmbientIsotopic_refl _),
            jonesEvalKnot_neg_one_of_braid hHomfly (by omega) hCycJ hIsoJ,
            alexanderPolyKnot_eq hHomfly hCycW (orientedAmbientIsotopic_refl _),
            alexanderPolyKnot_eq hHomfly hCycJ hIsoJ]
          congr 1
          have hneed : needNeg1 = true := by simp [needNeg1, hz]
          have hlast_lt : S'.card < r := by simp [r, hneed]
          have hker_neg1 : hBraid kj ∈ (burauHomR negOneUnit n).ker := by
            have hmem := (hh_props kj).2.1 ⟨S'.card, hlast_lt⟩
            simpa [N] using hmem
          have hBh : burauHomR negOneUnit n (hBraid kj) = 1 := MonoidHom.mem_ker.mp hker_neg1
          rcases hcase with hnot | ⟨h5, hodd⟩ | ⟨hn4, hJu⟩
          · exact False.elim (hnot hz)
          · have hmj_even : Even (mj j) := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp hM_even).trans (hM_dvd j))
            rcases hmj_even with ⟨q, hq⟩
            have hft1 : burauHomR negOneUnit n (fullTwist n) ^ (mj j : ℤ) = 1 := by
              rw [zpow_natCast, hq, ← two_mul, pow_mul,
                burauHomR_negOne_fullTwist_sq_eq_one hn3 hodd, one_pow]
            have hBeq : burauHomR negOneUnit n (braidOf (W j)) = burauHomR negOneUnit n (braidOf w_J) := by
              rw [hW_eq j, map_mul, map_mul, map_zpow, hBh, one_mul, hft1, mul_one]
            exact laurentEvalNegOne_eq_of_burauHomR_negOne_eq (by omega) hCycW hCycJ hBeq
          · subst hn4
            have hwJ4 : w_J = specialUnknot4 := hwJ_spec rfl hJu
            have hBeq : burauHomR negOneUnit 4 (braidOf (W j)) =
                burauHomR negOneUnit 4 (braidOf specialUnknot4 * (fullTwist 4) ^ (mj j : ℤ)) := by
              rw [hW_eq j, hwJ4]; simp only [map_mul, (show burauHomR negOneUnit 4 (hBraid (k₀ + j + 1)) = 1 from hBh), one_mul]
            have h1 := laurentEvalNegOne_specialUnknot4_twist (mj j : ℤ) hCycW hBeq
            have h2 := laurentEvalNegOne_specialUnknot4_twist (0 : ℤ) (hwJ4 ▸ hCycJ) (by simp)
            rw [h1, hwJ4, h2]
        · -- General root of unity z ∈ S' (z ≠ 1, z ≠ -1)
          have hz' : z ∈ S' := Finset.mem_filter.mpr ⟨hz, hz1, hzm1⟩
          let A := Az z hz'
          have hAeq : (A : ℂ) ^ (-4 : ℤ) = z := hAz_eq z hz'
          have hA4_ne1 : (A : ℂ) ^ 4 ≠ 1 := hAz4_ne1 z hz'
          have hA4_nem1 : (A : ℂ) ^ 4 ≠ -1 := hAz4_nem1 z hz'
          have hAM : (A : ℂ) ^ M = 1 := hAz_powM z hz'
          have hAmj : (A : ℂ) ^ (mj j) = 1 := by
            rcases hM_dvd j with ⟨q, hq⟩
            rw [hq, pow_mul, hAM, one_pow]
          have hmj_even : Even (mj j) := even_iff_two_dvd.mpr ((even_iff_two_dvd.mp hM_even).trans (hM_dvd j))
          have htl_h : ∀ p : ℕ, tlCellRep A n p (hBraid kj) = 1 := by
            intro p
            by_cases hp : p ≤ n
            · let idx0 : Fin S'.card := eS.symm ⟨z, hz'⟩
              have hidx_lt : idx0.val < r := by
                have := idx0.isLt; dsimp [r]; omega
              have hmem := (hh_props kj).2.1 ⟨idx0.val, hidx_lt⟩
              have hN_eq : N ⟨idx0.val, hidx_lt⟩ = tlSub z hz' := by
                dsimp [N]
                rw [dif_pos idx0.isLt]
                have he : eS ⟨idx0.val, idx0.isLt⟩ = ⟨z, hz'⟩ := by
                  show eS idx0 = ⟨z, hz'⟩
                  exact eS.apply_symm_apply ⟨z, hz'⟩
                rw [he]
              rw [hN_eq, Subgroup.mem_iInf] at hmem
              exact MonoidHom.mem_ker.mp (hmem ⟨p, Nat.lt_succ_of_le hp⟩)
            · apply Units.ext
              apply LinearMap.ext; intro v; funext u
              have hpn : p ≤ n := by
                rw [← u.defects]
                exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
              omega
          have htl_eq : ∀ p : ℕ, tlCellRep A n p (braidOf (W j)) = tlCellRep A n p (braidOf w_J) := by
            intro p
            rw [hW_eq j, map_mul, map_mul, htl_h p, one_mul,
              tlCellRep_fullTwist_zpow_eq_one hCtr hn3 A (m := (mj j : ℤ))
                (by simpa [Int.even_coe_nat] using hmj_even)
                (by rw [zpow_natCast]; exact hAmj), mul_one]
          have hexp_eq : (-(A : ℂ) ^ (-3 : ℤ)) ^ wordExpSum (W j) =
              (-(A : ℂ) ^ (-3 : ℤ)) ^ wordExpSum w_J := by
            rw [hW_exp j, zpow_add₀ (neg_ne_zero.mpr (zpow_ne_zero _ A.ne_zero))]
            have h1 : (-(A : ℂ) ^ (-3 : ℤ)) ^ (((n * (n - 1) : ℕ) : ℤ) * (mj j : ℤ)) = 1 := by
              have heven_nn : Even (n * (n - 1)) := by
                rcases Nat.even_or_odd n with ⟨t, rfl⟩ | ⟨t, rfl⟩
                · exact ⟨t * (t + t - 1), by ring⟩
                · exact ⟨(2 * t + 1) * t, by
                    have : 2 * t + 1 - 1 = 2 * t := by omega
                    rw [this]; ring⟩
              rcases heven_nn with ⟨s, hs⟩
              have hex : ((n * (n - 1) : ℕ) : ℤ) * (mj j : ℤ) = (2 : ℤ) * ((s * mj j : ℕ) : ℤ) := by
                have : n * (n - 1) = 2 * s := by omega
                rw [this]; push_cast; ring
              rw [hex, zpow_mul, zpow_natCast]
              have hsq : (-(A : ℂ) ^ (-3 : ℤ)) ^ (2 : ℤ) = (A : ℂ) ^ (-6 : ℤ) := by
                rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, neg_sq,
                  ← zpow_natCast, ← zpow_mul]; norm_num
              rw [hsq, ← zpow_natCast, ← zpow_mul]
              have hm : (-6 : ℤ) * ((s * mj j : ℕ) : ℤ) = (mj j : ℤ) * (-6 * (s : ℤ)) := by push_cast; ring
              rw [hm, zpow_mul, zpow_natCast, hAmj, one_zpow]
            rw [h1, mul_one]
          rw [← hAeq]
          exact jonesEvalKnot_eq_of_tlCellRep_eq hHomfly (by omega) A hA4_nem1 hA4_ne1
            hCycW hCycJ (orientedAmbientIsotopic_refl _) hIsoJ hexp_eq htl_eq
    exact ⟨⟨n, W j, hCycW, orientedAmbientIsotopic_refl _⟩, hHypW,
      ⟨n, W j, hW_pos j, hCycW, orientedAmbientIsotopic_refl _⟩, hbiW, hjones, hunkW, hvol_gen⟩
  · -- Step 7: Show seifertGenus (closedBraidKnotMap (W j)) → ∞
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b + w_J.length + n, fun j hj => ?_⟩
    have hpermW : wordPerm (W j) = wordPerm w_J := by
      have h1 := congrArg (braidPermHom n) (hW_eq j)
      rw [braidPermHom_braidOf, map_mul, map_mul, map_zpow, braidPermHom_braidOf,
        braidPermHom_fullTwist, one_zpow, mul_one] at h1
      have hpure : braidPermHom n (hBraid (k₀ + j + 1)) = 1 :=
        MonoidHom.mem_ker.mp ((isPureBraid_iff _).mp (hh_props (k₀ + j + 1)).1)
      rw [hpure, one_mul] at h1
      exact h1
    have hCycW : IsSingleCycle (wordPerm (W j)) := by rw [hpermW]; exact hCycJ
    have hgenW := hGenus n (W j) (hW_pos j) hCycW
    have hWlen : ((W j).length : ℤ) = wordExpSum w_J + ((n * (n - 1) : ℕ) : ℤ) * (mj j : ℤ) := by
      rw [← wordExpSum_eq_length_of_pos (hW_pos j), hW_exp j]
    have hneg_exp : -(w_J.length : ℤ) ≤ wordExpSum w_J := by
      have haux : ∀ u : BraidWord n, -(u.length : ℤ) ≤ wordExpSum u := by
        intro u; induction u with
        | nil => simp [wordExpSum]
        | cons x xs ih => rcases x with ⟨_, s⟩; cases s <;> simp [wordExpSum] at ih ⊢ <;> omega
      exact haux w_J
    have hnn : (6 : ℤ) ≤ ((n * (n - 1) : ℕ) : ℤ) := by
      have : 3 * 2 ≤ n * (n - 1) := Nat.mul_le_mul hn3 (by omega)
      exact_mod_cast this
    have hmj_big : (k₀ + j + 1 : ℤ) ≤ (mj j : ℤ) := by exact_mod_cast hmj_ge j
    have hlen_big : 2 * (b : ℤ) + (n : ℤ) ≤ ((W j).length : ℤ) + 1 := by
      nlinarith
    change b ≤ seifertGenus (closedBraidKnotMap (W j))
    omega

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid
