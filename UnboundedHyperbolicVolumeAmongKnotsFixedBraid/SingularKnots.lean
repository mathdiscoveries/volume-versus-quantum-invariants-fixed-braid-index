/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.KnotIsotopy
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Singular closed braids are singular knots

`resolveSingularBraid m α idx ε` is the braid word `α₀ σ_{i₁}^{ε₁} α₁ ⋯ σ_{i_m}^{ε_m} α_m`. If its permutation is a
single cycle and none of the words `α₀, …, α_m` is empty, then the closures of the `2^m` words with `ε ∈ {±}^m` are the
resolutions of an oriented singular knot with `m` double points, in the sense of `IsResolvedSingularKnot`
(`isResolvedSingularKnot_resolveSingularBraid`). The proof writes down the boxes around the `m` crossings.
-/

@[expose] public section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid

open scoped Classical

/-- Resolution word `α₀ σ_{i₁}^{ε₁} α₁ ⋯ σ_{i_m}^{ε_m} α_m` of a singular braid with `m` double points. -/
def resolveSingularBraid {n : ℕ} :
    (m : ℕ) → (Fin (m + 1) → BraidWord n) → (Fin m → Fin (n - 1)) → (Fin m → Bool) → BraidWord n
  | 0, α, _, _ => α 0
  | m + 1, α, idx, ε =>
    α 0 ++ [(idx 0, ε 0)] ++
      resolveSingularBraid m (fun j => α j.succ) (fun j => idx j.succ) (fun j => ε j.succ)

/-! ## 1. The map `toS3` -/

private lemma toS3_fst (ζ : ℂ) (t : ℝ) :
    (toS3 ζ t).1.1 = (((Real.sqrt (‖ζ‖ ^ 2 + 1))⁻¹ : ℝ) : ℂ) * ζ := rfl

private lemma toS3_snd (ζ : ℂ) (t : ℝ) :
    (toS3 ζ t).1.2 = (((Real.sqrt (‖ζ‖ ^ 2 + 1))⁻¹ : ℝ) : ℂ) *
      Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I) := rfl

private lemma toS3_inj {ζ ζ' : ℂ} {t t' : ℝ} (ht : 0 ≤ t ∧ t < 1) (ht' : 0 ≤ t' ∧ t' < 1)
    (h : toS3 ζ t = toS3 ζ' t') : ζ = ζ' ∧ t = t' := by
  have h1 := congrArg (fun p : S3 => p.1.1) h
  have h2 := congrArg (fun p : S3 => p.1.2) h
  simp only [toS3_fst, toS3_snd] at h1 h2
  have hr : ∀ ξ : ℂ, 0 < (Real.sqrt (‖ξ‖ ^ 2 + 1))⁻¹ := fun ξ => by positivity
  have hrr : (Real.sqrt (‖ζ‖ ^ 2 + 1))⁻¹ = (Real.sqrt (‖ζ'‖ ^ 2 + 1))⁻¹ := by
    have h3 := congrArg norm h2
    rwa [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (hr ζ).le, Real.norm_of_nonneg (hr ζ').le] at h3
  have hne : (((Real.sqrt (‖ζ'‖ ^ 2 + 1))⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hr ζ').ne'
  rw [hrr] at h1 h2
  refine ⟨mul_left_cancel₀ hne h1, ?_⟩
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (mul_left_cancel₀ hne h2)
  have hpi := Real.pi_pos
  have hn' : 2 * Real.pi * t = 2 * Real.pi * t' + n * (2 * Real.pi) := by
    have := congrArg Complex.im hn
    simpa using this
  have hn2 : t = t' + n := by
    have h5 : (2 * Real.pi) * (t - t' - n) = 0 := by linear_combination hn'
    rcases mul_eq_zero.mp h5 with h6 | h6 <;> linarith
  have hlo : (-1 : ℝ) < n := by linarith
  have hhi : (n : ℝ) < 1 := by linarith
  have h7 : (-1 : ℤ) < n := by exact_mod_cast hlo
  have h8 : n < (1 : ℤ) := by exact_mod_cast hhi
  have h9 : n = 0 := by omega
  rw [hn2, h9]; simp

private lemma continuous_toS3 : Continuous fun p : ℂ × ℝ => toS3 p.1 p.2 := by
  have hr : Continuous fun p : ℂ × ℝ => (((Real.sqrt (‖p.1‖ ^ 2 + 1))⁻¹ : ℝ) : ℂ) := by
    refine Complex.continuous_ofReal.comp (Continuous.inv₀ (by fun_prop) fun p => ?_)
    positivity
  refine Continuous.subtype_mk (Continuous.prodMk (hr.mul continuous_fst) (hr.mul ?_)) _
  fun_prop

/-! ## 2. Positions of the strands -/

/-- Position after the letters of `l` of the strand that starts at `q`. -/
private def letterPos {n : ℕ} (l : BraidWord n) (q : Fin n) : Fin n := l.foldl (fun q x => stepPos x q) q

private lemma letterPos_congr {n : ℕ} : ∀ {l l' : BraidWord n}, l.map Prod.fst = l'.map Prod.fst →
    ∀ q, letterPos l q = letterPos l' q
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: l, y :: l', h, q => by
    simp only [List.map_cons, List.cons.injEq] at h
    have hs : stepPos x q = stepPos y q := by simp only [stepPos, h.1]
    change letterPos l (stepPos x q) = letterPos l' (stepPos y q)
    rw [hs]; exact letterPos_congr h.2 _

private lemma wordPerm_congr {n : ℕ} {l l' : BraidWord n} (h : l.map Prod.fst = l'.map Prod.fst) :
    wordPerm l = wordPerm l' := by
  have key : ∀ u : BraidWord n, wordPerm u = ((u.map Prod.fst).map adjSwap).prod := fun u => by
    simp [wordPerm, List.map_map, Function.comp_def]
  rw [key, key, h]

/-- Position at height `s` within the letter `(i, ε)` of the strand that enters it at `p`. -/
private noncomputable def crossPos (i : ℕ) (ε : Bool) (p : ℕ) (s : ℝ) : ℂ :=
  if p = i then (i : ℂ) + 1 / 2 + (crossingStrand ε false s).1
  else if p = i + 1 then (i : ℂ) + 1 / 2 + (crossingStrand ε true s).1 else (p : ℂ)

private lemma strandAt_letter {n : ℕ} (w : BraidWord n) (q : Fin n) {l : ℕ} {i : Fin (n - 1)} {ε : Bool}
    (hl : l < w.length) (hw : w[l]? = some (i, ε)) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) :
    strandAt w q ((l + s) / w.length) = crossPos i.val ε (letterPos (w.take l) q).val s := by
  have hL : (0 : ℝ) < w.length := by exact_mod_cast (Nat.zero_le _).trans_lt hl
  have hmul : ((l + s) / w.length : ℝ) * w.length = l + s := div_mul_cancel₀ _ hL.ne'
  have hfl : ⌊((l + s) / w.length : ℝ) * w.length⌋₊ = l := by
    rw [hmul, Nat.floor_eq_iff (by positivity)]
    exact ⟨by linarith, by linarith⟩
  have h1 : strandAt w q ((l + s) / w.length) =
      if (letterPos (w.take l) q).val = i.val then (i.val : ℂ) + 1 / 2 - (1 / 2 : ℂ) *
        Complex.exp (((if ε then 1 else -1) * Real.pi * ((l + s) / w.length * w.length - l) : ℝ) * Complex.I)
      else if (letterPos (w.take l) q).val = i.val + 1 then (i.val : ℂ) + 1 / 2 + (1 / 2 : ℂ) *
        Complex.exp (((if ε then 1 else -1) * Real.pi * ((l + s) / w.length * w.length - l) : ℝ) * Complex.I)
      else ((letterPos (w.take l) q).val : ℂ) := by
    unfold strandAt
    dsimp only
    rw [hfl, hw]
    rfl
  rw [h1, hmul, add_sub_cancel_left]
  unfold crossPos crossingStrand
  by_cases h2 : (letterPos (w.take l) q).val = i.val
  · rw [ite_eq_left h2, ite_eq_left h2]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  by_cases h3 : (letterPos (w.take l) q).val = i.val + 1
  · rw [ite_eq_right h2, ite_eq_left h3, ite_eq_right h2, ite_eq_left h3]; simp only [↓reduceIte]
  · rw [ite_eq_right h2, ite_eq_right h3, ite_eq_right h2, ite_eq_right h3]

private lemma crossPos_zero (i : ℕ) (ε : Bool) (p : ℕ) : crossPos i ε p 0 = p := by
  have he : Complex.exp (((if ε then 1 else -1) * Real.pi * 0 : ℝ) * Complex.I) = 1 := by simp
  unfold crossPos crossingStrand
  rw [he]
  by_cases h1 : p = i
  · rw [ite_eq_left h1, h1]; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  by_cases h2 : p = i + 1
  · rw [ite_eq_right h1, ite_eq_left h2, h2]; simp only [↓reduceIte]; push_cast; ring
  · rw [ite_eq_right h1, ite_eq_right h2]

private lemma crossPos_one {n : ℕ} (i : Fin (n - 1)) (ε : Bool) (p : Fin n) :
    crossPos i.val ε p.val 1 = ((stepPos (i, ε) p).val : ℂ) := by
  have he : Complex.exp (((if ε then 1 else -1) * Real.pi * 1 : ℝ) * Complex.I) = -1 := by
    cases ε
    · simp [Complex.exp_neg, Complex.exp_pi_mul_I]
    · simp [Complex.exp_pi_mul_I]
  unfold crossPos crossingStrand stepPos
  rw [he]
  by_cases h1 : p.val = i.val
  · rw [ite_eq_left h1, ite_eq_left h1]; simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; ring
  by_cases h2 : p.val = i.val + 1
  · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]; simp only [↓reduceIte]; ring
  · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]

private lemma letterPos_surjective {n : ℕ} (l : BraidWord n) : Function.Surjective (letterPos l) := by
  have hstep : ∀ x : Fin (n - 1) × Bool, Function.Surjective (stepPos x) := by
    intro x
    have hinv : Function.Involutive (stepPos x) := by
      intro a
      apply Fin.ext
      by_cases h1 : a.val = x.1.val
      · simp [stepPos, h1]
      · by_cases h2 : a.val = x.1.val + 1
        · simp [stepPos, h2]
        · simp [stepPos, h1, h2]
    exact hinv.surjective
  induction l with
  | nil => exact fun q => ⟨q, rfl⟩
  | cons x l ih => exact ih.comp (hstep x)

private lemma letterPos_take_succ {n : ℕ} (w : BraidWord n) (q : Fin n) {l : ℕ} {x : Fin (n - 1) × Bool}
    (hw : w[l]? = some x) : letterPos (w.take (l + 1)) q = stepPos x (letterPos (w.take l) q) := by
  unfold letterPos
  rw [List.take_add_one, hw]
  simp

/-- The formula of `strandAt_letter` up to and including the end of a letter that is not the last one. -/
private lemma strandAt_letter' {n : ℕ} (w : BraidWord n) (q : Fin n) {l : ℕ} {i : Fin (n - 1)} {ε : Bool}
    (hl : l + 1 < w.length) (hw : w[l]? = some (i, ε)) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    strandAt w q ((l + s) / w.length) = crossPos i.val ε (letterPos (w.take l) q).val s := by
  rcases hs1.lt_or_eq with h | rfl
  · exact strandAt_letter w q (by omega) hw hs0 h
  · have h2 : w[l + 1]? = some ((w[l + 1]'hl).1, (w[l + 1]'hl).2) := by simp [hl]
    have h3 := strandAt_letter w q hl h2 le_rfl zero_lt_one
    rw [crossPos_zero, letterPos_take_succ w q hw] at h3
    rw [crossPos_one, ← h3]
    push_cast; rw [add_zero]

/-! ## 3. Parametrizing the closures of words that differ in signs -/

private lemma circleParam_bounds (z : Circle) : 0 ≤ circleParam z ∧ circleParam z < 1 := by
  have hpi := Real.pi_pos
  have h1 := Complex.neg_pi_lt_arg z.1
  have h2 := Complex.arg_le_pi z.1
  unfold circleParam
  split_ifs with h0
  · exact ⟨div_nonneg h0 (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩
  · exact ⟨div_nonneg (by linarith) (by positivity), (div_lt_one (by positivity)).mpr (by linarith)⟩

private lemma exists_circleParam {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s < 1) : ∃ z : Circle, circleParam z = s := by
  -- the closure of the empty 1-braid is parametrized by `circleParam`
  have hc : IsSingleCycle (wordPerm ([] : BraidWord 1)) :=
    ⟨le_rfl, fun i j => ⟨0, Subsingleton.elim _ _⟩⟩
  have hmem : toS3 0 s ∈ closedBraid ([] : BraidWord 1) := by
    refine ⟨s, ⟨hs0, hs1.le⟩, 0, ?_, (Real.sqrt (‖(0 : ℂ)‖ ^ 2 + 1))⁻¹, by positivity, rfl, rfl⟩
    simp [strandPoints]
  rw [← range_closedBraidKnotMap _ hc] at hmem
  obtain ⟨z, hz⟩ := hmem
  refine ⟨z, ?_⟩
  have hb := circleParam_bounds z
  have hfl : ⌊circleParam z * ((1 : ℕ) : ℝ)⌋₊ = 0 := by
    rw [Nat.floor_eq_zero]; push_cast; linarith [hb.2]
  have h2 : closedBraidKnotMap ([] : BraidWord 1) z =
      toS3 (strandAt ([] : BraidWord 1) ⟨0, zero_lt_one⟩ (circleParam z)) (circleParam z) := by
    simp only [closedBraidKnotMap, zero_lt_one, ↓reduceDIte, hfl]
    simp
  rw [h2] at hz
  exact (toS3_inj hb ⟨hs0, hs1⟩ hz).2

private lemma knotMap_form {n : ℕ} (hn : 0 < n) (z : Circle) (π : Equiv.Perm (Fin n)) :
    ∃ (t : ℝ) (q : Fin n), (0 ≤ t ∧ t < 1) ∧ ∀ w : BraidWord n, wordPerm w = π →
      closedBraidKnotMap w z = toS3 (strandAt w q t) t := by
  have hb := circleParam_bounds z
  have h0 : 0 ≤ circleParam z * (n : ℝ) := mul_nonneg hb.1 (Nat.cast_nonneg n)
  refine ⟨circleParam z * n - ⌊circleParam z * n⌋₊, (π⁻¹ ^ ⌊circleParam z * n⌋₊) ⟨0, hn⟩,
    ⟨sub_nonneg.mpr (Nat.floor_le h0), by linarith [Nat.lt_floor_add_one (circleParam z * n)]⟩, ?_⟩
  rintro w rfl
  simp only [closedBraidKnotMap, hn, ↓reduceDIte]

private lemma strandAt_zero {n : ℕ} (w : BraidWord n) (q : Fin n) : strandAt w q 0 = (q.val : ℂ) := by
  rcases Nat.eq_zero_or_pos w.length with h | h
  · rw [List.length_eq_zero_iff.mp h]; simp [strandAt]
  · have hw : w[0]? = some ((w[0]'h).1, (w[0]'h).2) := by simp [h]
    have h1 := strandAt_letter w q h hw le_rfl zero_lt_one
    rw [crossPos_zero] at h1
    simpa [letterPos] using h1

private lemma knotMap_surj {n : ℕ} {π : Equiv.Perm (Fin n)} (hπ : IsSingleCycle π) {w₀ : BraidWord n}
    (hw₀ : wordPerm w₀ = π) (q : Fin n) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∃ z : Circle, ∀ w : BraidWord n, wordPerm w = π → closedBraidKnotMap w z = toS3 (strandAt w q t) t := by
  have hn : 0 < n := hπ.1
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- the turn in which the strand starts at `q`
  obtain ⟨r, hrn, hr⟩ : ∃ r : ℕ, r < n ∧ (π⁻¹ ^ r) ⟨0, hn⟩ = q := by
    have hmem : toS3 (q.val : ℂ) 0 ∈ closedBraid w₀ := by
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, q.val, ?_, (Real.sqrt (‖(q.val : ℂ)‖ ^ 2 + 1))⁻¹, by positivity, rfl, rfl⟩
      have h1 : strandAt w₀ q 0 ∈ strandPoints w₀ 0 := by
        rw [strandAt_zero]
        rcases Nat.eq_zero_or_pos w₀.length with h | h
        · rw [List.length_eq_zero_iff.mp h]; simp [strandPoints]
        · have hw : w₀[0]? = some (w₀[0]'h) := by simp [h]
          simp only [strandPoints, zero_mul, Nat.floor_zero, hw, Set.mem_ofPred_eq]
          by_cases h2 : q.val = (w₀[0]'h).1.val
          · right; exact ⟨-1 / 2, Or.inr rfl, by simp [h2]; ring⟩
          · by_cases h3 : q.val = (w₀[0]'h).1.val + 1
            · right; exact ⟨1 / 2, Or.inl rfl, by simp [h3]; ring⟩
            · left; exact ⟨q, h2, h3, rfl⟩
      rwa [strandAt_zero] at h1
    rw [← range_closedBraidKnotMap w₀ (hw₀ ▸ hπ)] at hmem
    obtain ⟨z, hz⟩ := hmem
    have hb := circleParam_bounds z
    have h0 : 0 ≤ circleParam z * (n : ℝ) := mul_nonneg hb.1 hnR.le
    simp only [closedBraidKnotMap, hn, ↓reduceDIte, hw₀] at hz
    have hfl := Nat.floor_le h0
    have hlt := Nat.lt_floor_add_one (circleParam z * (n : ℝ))
    have h4 := toS3_inj ⟨by linarith, by linarith⟩ ⟨le_rfl, zero_lt_one⟩ hz
    refine ⟨⌊circleParam z * n⌋₊, ?_, ?_⟩
    · rw [Nat.floor_lt h0]; nlinarith [hb.2]
    · have h5 := h4.1
      rw [h4.2, strandAt_zero] at h5
      exact Fin.ext (by exact_mod_cast h5)
  have hrn' : (r : ℝ) + 1 ≤ n := by exact_mod_cast hrn
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  obtain ⟨z, hz⟩ := exists_circleParam (s := (r + t) / n) (by positivity)
    ((div_lt_one hnR).mpr (by linarith))
  refine ⟨z, fun w hw => ?_⟩
  have hmul : circleParam z * (n : ℝ) = r + t := by rw [hz, div_mul_cancel₀ _ hnR.ne']
  have hfl : ⌊(r : ℝ) + t⌋₊ = r := by
    rw [Nat.floor_eq_iff (by positivity)]; exact ⟨by linarith, by linarith⟩
  simp only [closedBraidKnotMap, hn, ↓reduceDIte, hw, hmul, hfl, hr, add_sub_cancel_left]

/-! ## 4. The boxes -/

private lemma norm_crossingStrand (ε b : Bool) (s : ℝ) : ‖(crossingStrand ε b s).1‖ = 1 / 2 := by
  unfold crossingStrand
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
  cases b <;> simp

private lemma crossingStrand_mem_box (ε b : Bool) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    crossingStrand ε b s ∈ crossingBox :=
  ⟨by rw [norm_crossingStrand]; norm_num, hs.1, hs.2⟩

/-- A family of closures whose words differ only in the signs of separated letters. -/
private lemma isResolvedSingularKnot_of_positions {n m L : ℕ} (W : (Fin m → Bool) → BraidWord n)
    (idx : Fin m → Fin (n - 1)) (k : Fin m → ℕ) (hlen : ∀ ε, (W ε).length = L)
    (hk1 : ∀ ε j, (W ε)[k j]? = some (idx j, ε j))
    (hk2 : ∀ l, (∀ j, l ≠ k j) → ∀ ε ε', (W ε)[l]? = (W ε')[l]?)
    (hsep : ∀ i j, i ≠ j → k i + 1 < k j ∨ k j + 1 < k i) (hends : ∀ j, 1 ≤ k j ∧ k j + 1 < L)
    (hcyc : IsSingleCycle (wordPerm (W fun _ => true))) :
    IsResolvedSingularKnot m (fun ε => closedBraidKnotMap (W ε)) := by
  have hfst : ∀ ε ε', (W ε).map Prod.fst = (W ε').map Prod.fst := by
    intro ε ε'
    apply List.ext_getElem?
    intro l
    rw [List.getElem?_map, List.getElem?_map]
    by_cases h : ∃ j, l = k j
    · obtain ⟨j, rfl⟩ := h; rw [hk1, hk1]; rfl
    · push Not at h; rw [hk2 l h ε ε']
  have hperm : ∀ ε, wordPerm (W ε) = wordPerm (W fun _ => true) := fun ε => wordPerm_congr (hfst _ _)
  have hpos : ∀ ε ε' l q, letterPos ((W ε).take l) q = letterPos ((W ε').take l) q := by
    intro ε ε' l q
    apply letterPos_congr
    rw [List.map_take, List.map_take, hfst ε ε']
  set ψ : Fin m → ℂ × ℝ → S3 := fun j p => toS3 (((idx j).val : ℂ) + 1 / 2 + p.1) ((k j + p.2) / L) with hψ
  have hcross : ∀ ε j q s, 0 ≤ s → s ≤ 1 → strandAt (W ε) q ((k j + s) / L) =
      crossPos (idx j).val (ε j) (letterPos ((W ε).take (k j)) q).val s := by
    intro ε j q s h0 h1
    have h := strandAt_letter' (W ε) q (l := k j) (by rw [hlen]; exact (hends j).2) (hk1 ε j) h0 h1
    rwa [hlen] at h
  have htime : ∀ j (s : ℝ), -1 < s → s < 2 → 0 ≤ ((k j + s) / L : ℝ) ∧ ((k j + s) / L : ℝ) < 1 := by
    intro j s h0 h1
    have h2 : (1 : ℝ) ≤ k j := by exact_mod_cast (hends j).1
    have h3 : (k j : ℝ) + 2 ≤ L := by exact_mod_cast (hends j).2
    have hL : (0 : ℝ) < L := by linarith
    exact ⟨div_nonneg (by linarith) hL.le, (div_lt_one hL).mpr (by linarith)⟩
  have htimeEq : ∀ i j (s s' : ℝ), ((k i + s) / L : ℝ) = (k j + s') / L → (k i : ℝ) + s = k j + s' := by
    intro i j s s' h
    have h3 : (k j : ℝ) + 2 ≤ L := by exact_mod_cast (hends j).2
    have hL : (L : ℝ) ≠ 0 := by
      have : (0 : ℝ) ≤ k j := Nat.cast_nonneg _
      linarith
    exact (div_left_inj' hL).mp h
  -- a point of a closure in a box lies on one of the two strands of the crossing
  have hbox : ∀ ε j q t, 0 ≤ t → t < 1 → toS3 (strandAt (W ε) q t) t ∈ ψ j '' crossingBox →
      ∃ b, ∃ s ∈ Set.Icc (0 : ℝ) 1, ∀ ε', toS3 (strandAt (W ε') q t) t = ψ j (crossingStrand (ε' j) b s) := by
    rintro ε j q t ht0 ht1 ⟨p, ⟨hp1, hp2, hp3⟩, hp⟩
    have ht := htime j p.2 (by linarith) (by linarith)
    obtain ⟨hz, rfl⟩ := toS3_inj ht ⟨ht0, ht1⟩ hp
    set P := letterPos ((W ε).take (k j)) q with hP
    have hall : ∀ ε', strandAt (W ε') q ((k j + p.2) / L) = crossPos (idx j).val (ε' j) P.val p.2 := by
      intro ε'; rw [hcross ε' j q p.2 hp2 hp3, hpos ε' ε]
    by_cases h1 : P.val = (idx j).val
    · refine ⟨false, p.2, ⟨hp2, hp3⟩, fun ε' => ?_⟩
      rw [hall ε', crossPos, ite_eq_left h1]; rfl
    by_cases h2 : P.val = (idx j).val + 1
    · refine ⟨true, p.2, ⟨hp2, hp3⟩, fun ε' => ?_⟩
      rw [hall ε', crossPos, ite_eq_right h1, ite_eq_left h2]; rfl
    exfalso
    rw [hall ε, crossPos, ite_eq_right h1, ite_eq_right h2] at hz
    have h3 : p.1 = (((P.val : ℝ) - (idx j).val - 1 / 2 : ℝ) : ℂ) := by
      push_cast; linear_combination hz
    rw [h3, Complex.norm_real, Real.norm_eq_abs, abs_le] at hp1
    rcases Nat.lt_or_gt_of_ne h1 with h4 | h4
    · have : (P.val : ℝ) + 1 ≤ (idx j).val := by exact_mod_cast h4
      linarith [hp1.1]
    · have h5 : (idx j).val + 2 ≤ P.val := by omega
      have : ((idx j).val : ℝ) + 2 ≤ P.val := by exact_mod_cast h5
      linarith [hp1.2]
  refine ⟨fun ε => ⟨n, W ε, by rw [hperm]; exact hcyc, orientedAmbientIsotopic_refl _⟩, ψ, ?_, ?_, ?_, ?_⟩
  · intro j
    refine ⟨Continuous.continuousOn ?_, ?_⟩
    · exact continuous_toS3.comp (Continuous.prodMk (by fun_prop) (by fun_prop))
    · rintro p ⟨-, hp1, hp2⟩ p' ⟨-, hp1', hp2'⟩ h
      obtain ⟨h1, h2⟩ := toS3_inj (htime j p.2 hp1 hp2) (htime j p'.2 hp1' hp2') h
      exact Prod.ext (add_left_cancel h1) (add_left_cancel (htimeEq j j _ _ h2))
  · intro i j hij
    rw [Set.disjoint_left]
    rintro _ ⟨p, ⟨-, hp1, hp2⟩, rfl⟩ ⟨p', ⟨-, hp1', hp2'⟩, h⟩
    obtain ⟨-, h2⟩ := toS3_inj (htime j p'.2 (by linarith) (by linarith))
      (htime i p.2 (by linarith) (by linarith)) h
    have h3 := htimeEq j i _ _ h2
    rcases hsep i j hij with h4 | h4
    · have : (k i : ℝ) + 1 < k j := by exact_mod_cast h4
      linarith
    · have : (k j : ℝ) + 1 < k i := by exact_mod_cast h4
      linarith
  · intro j b s hs
    obtain ⟨q, hq⟩ : ∃ q, (letterPos ((W fun _ => true).take (k j)) q).val = (idx j).val + if b then 1 else 0 := by
      cases b
      · obtain ⟨q, hq⟩ := letterPos_surjective ((W fun _ => true).take (k j)) ⟨(idx j).val, Nat.lt_of_lt_pred (idx j).isLt⟩
        exact ⟨q, by rw [hq]; rfl⟩
      · obtain ⟨q, hq⟩ := letterPos_surjective ((W fun _ => true).take (k j))
          ⟨(idx j).val + 1, Nat.succ_lt_of_lt_pred (idx j).isLt⟩
        exact ⟨q, by rw [hq]; rfl⟩
    have ht := htime j s (by linarith [hs.1]) (by linarith [hs.2])
    obtain ⟨z, hz⟩ := knotMap_surj hcyc rfl q ht.1 ht.2
    refine ⟨z, fun ε => ?_⟩
    change closedBraidKnotMap (W ε) z = _
    rw [hz (W ε) (hperm ε), hcross ε j q s hs.1 hs.2, hpos ε (fun _ => true), hq]
    cases b
    · rw [crossPos, ite_eq_left (by simp)]; rfl
    · rw [crossPos, ite_eq_right (by simp), ite_eq_left (by simp)]; rfl
  · intro z
    obtain ⟨t, q, ⟨ht0, ht1⟩, hz⟩ := knotMap_form hcyc.1 z (wordPerm (W fun _ => true))
    have hz' : ∀ ε, closedBraidKnotMap (W ε) z = toS3 (strandAt (W ε) q t) t := fun ε => hz _ (hperm ε)
    simp only [hz']
    by_cases h : ∃ ε j, toS3 (strandAt (W ε) q t) t ∈ ψ j '' crossingBox
    · obtain ⟨ε, j, hj⟩ := h
      left; exact ⟨j, hbox ε j q t ht0 ht1 hj⟩
    · push Not at h
      right
      refine fun ε => ⟨?_, h ε⟩
      rcases Nat.eq_zero_or_pos L with hL0 | hL0
      · have h1 : ∀ ε, W ε = [] := fun ε => List.length_eq_zero_iff.mp ((hlen ε).trans hL0)
        rw [h1, h1]
      have hL : (0 : ℝ) < L := by exact_mod_cast hL0
      have h0 : 0 ≤ t * L := mul_nonneg ht0 hL.le
      set l := ⌊t * L⌋₊ with hl
      have hfl : (l : ℝ) ≤ t * L := Nat.floor_le h0
      have hlt : t * L < l + 1 := Nat.lt_floor_add_one _
      have hlL : l < L := by rw [hl, Nat.floor_lt h0]; nlinarith
      have hts : t = (l + (t * L - l)) / L := by field_simp; ring
      have hstr : ∀ ε' i e, (W ε')[l]? = some (i, e) → strandAt (W ε') q t =
          crossPos i.val e (letterPos ((W ε').take l) q).val (t * L - l) := by
        intro ε' i e hw
        have h1 := strandAt_letter (W ε') q (by rw [hlen]; exact hlL) hw
          (s := t * L - l) (by linarith) (by linarith)
        rwa [hlen, ← hts] at h1
      by_cases hj : ∃ j, l = k j
      · obtain ⟨j, hj⟩ := hj
        have hs : t * L - l ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have e1 := hstr ε (idx j) (ε j) (by rw [hj]; exact hk1 ε j)
        have e2 := hstr (fun _ => true) (idx j) true (by rw [hj]; exact hk1 (fun _ => true) j)
        rw [hpos (fun _ => true) ε] at e2
        have hnot := h ε j
        have hbad : ∀ b, strandAt (W ε) q t ≠ ((idx j).val : ℂ) + 1 / 2 + (crossingStrand (ε j) b (t * L - l)).1 := by
          intro b hb
          refine hnot ⟨_, crossingStrand_mem_box (ε j) b hs, ?_⟩
          rw [hb]
          change toS3 _ ((k j + (t * L - l)) / L) = _
          rw [← hj, ← hts]
        by_cases h1 : (letterPos ((W ε).take l) q).val = (idx j).val
        · exact absurd (by rw [e1, crossPos, ite_eq_left h1]) (hbad false)
        by_cases h2 : (letterPos ((W ε).take l) q).val = (idx j).val + 1
        · exact absurd (by rw [e1, crossPos, ite_eq_right h1, ite_eq_left h2]) (hbad true)
        rw [e1, e2, crossPos, crossPos, ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]
      · push Not at hj
        have hw : (W ε)[l]? = some (((W ε)[l]'(by rw [hlen]; exact hlL)).1, ((W ε)[l]'(by rw [hlen]; exact hlL)).2) := by
          simp [hlen, hlL]
        rw [hstr ε _ _ hw, hstr (fun _ => true) _ _ ((hk2 l hj _ ε).trans hw), hpos (fun _ => true) ε]

/-! ## 5. Singular closed braids -/

/-- Where the double points sit in the resolution words. -/
private lemma exists_positions {n : ℕ} : ∀ (m : ℕ) (α : Fin (m + 1) → BraidWord n) (idx : Fin m → Fin (n - 1)),
    (∀ j, α j ≠ []) → ∃ (L : ℕ) (k : Fin m → ℕ), 1 ≤ L ∧ (∀ ε, (resolveSingularBraid m α idx ε).length = L) ∧
      (∀ ε j, (resolveSingularBraid m α idx ε)[k j]? = some (idx j, ε j)) ∧
      (∀ l, (∀ j, l ≠ k j) → ∀ ε ε', (resolveSingularBraid m α idx ε)[l]? = (resolveSingularBraid m α idx ε')[l]?) ∧
      (∀ i j, i ≠ j → k i + 1 < k j ∨ k j + 1 < k i) ∧ ∀ j, 1 ≤ k j ∧ k j + 1 < L
  | 0, α, _, hα => ⟨(α 0).length, Fin.elim0, List.length_pos_iff.mpr (hα 0), fun _ => rfl, fun _ j => j.elim0,
      fun _ _ _ _ => rfl, fun i => i.elim0, fun j => j.elim0⟩
  | m + 1, α, idx, hα => by
    obtain ⟨L, k, h1, h2, h3, h4, h5, h6⟩ := exists_positions m (fun j => α j.succ) (fun j => idx j.succ)
      (fun j => hα j.succ)
    set a := (α 0).length with ha
    have ha1 : 1 ≤ a := List.length_pos_iff.mpr (hα 0)
    have hget : ∀ ε l, (resolveSingularBraid (m + 1) α idx ε)[a + 1 + l]? =
        (resolveSingularBraid m (fun j => α j.succ) (fun j => idx j.succ) (fun j => ε j.succ))[l]? := by
      intro ε l
      rw [resolveSingularBraid, List.getElem?_append_right (by simp [← ha])]
      congr 1
      simp [← ha]
    refine ⟨a + 1 + L, Fin.cons a (fun j => a + 1 + k j), by omega, ?_, ?_, ?_, ?_, ?_⟩
    · intro ε
      rw [resolveSingularBraid, List.length_append, h2]; simp [← ha]
    · intro ε j
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [Fin.cons_zero, resolveSingularBraid, List.getElem?_append_left (by simp [← ha]),
          List.getElem?_append_right (by omega)]
        simp [← ha]
      · rw [Fin.cons_succ, hget, h3]
    · intro l hl ε ε'
      have hl0 : l ≠ a := by simpa using hl 0
      rcases Nat.lt_or_gt_of_ne hl0 with h | h
      · simp only [resolveSingularBraid]
        rw [List.append_assoc, List.append_assoc, List.getElem?_append_left (by omega),
          List.getElem?_append_left (by omega)]
      · obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le (show a + 1 ≤ l by omega)
        rw [hget, hget]
        refine h4 l' (fun j hj => hl j.succ ?_) _ _
        rw [Fin.cons_succ, hj]
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro h; exact absurd rfl h
      · intro _; left; rw [Fin.cons_zero, Fin.cons_succ]; have := (h6 j).1; omega
      · intro _; right; rw [Fin.cons_zero, Fin.cons_succ]; have := (h6 i).1; omega
      · intro h
        rw [Fin.cons_succ, Fin.cons_succ]
        rcases h5 i j (fun h' => h (by rw [h'])) with h' | h' <;> omega
    · intro j
      refine Fin.cases ?_ (fun j => ?_) j
      · rw [Fin.cons_zero]; omega
      · rw [Fin.cons_succ]; have := h6 j; omega

/-- The bridge from singular closed braids to singular knots used in Lemma 3.6. Nonempty words `α j` keep the boxes
apart. -/
lemma isResolvedSingularKnot_resolveSingularBraid {n m : ℕ} (α : Fin (m + 1) → BraidWord n)
    (idx : Fin m → Fin (n - 1)) (hα : ∀ j, α j ≠ [])
    (hcyc : IsSingleCycle (wordPerm (resolveSingularBraid m α idx fun _ => true))) :
    IsResolvedSingularKnot m (fun ε => closedBraidKnotMap (resolveSingularBraid m α idx ε)) := by
  obtain ⟨L, k, -, h2, h3, h4, h5, h6⟩ := exists_positions m α idx hα
  exact isResolvedSingularKnot_of_positions _ idx k h2 h3 h4 h5 h6 hcyc

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid
