/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrability.Log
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
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.ArcToCurve
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.PositiveWitnesses
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.VassilievKernel

/-!
# Closed 3-braids: determinant and volume (Lemma 4.1)

With `φ` the golden ratio:
* for a generic 3-braid word with `s` pairs of exponents that closes to a knot `K`, `φ^(2s) ≤ det(K) + 2`, given
  `HOMFLYIsotopyInvariance`;
* `2 v₈ / log φ < 15.3`;
* a hyperbolic knot `K` of braid index 3 has volume below `15.3 · log(det(K) + 2)`, given also the three theorems
  of Futer, Kalfagianni and Purcell on closed 3-braids named in the statement.
-/

@[expose] public section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid

open CategoryTheory MeasureTheory
open scoped CategoryTheory.MonoidalCategory CategoryTheory.Limits Classical LaurentPolynomial BigOperators

/-! ## 1. Lemma 4.1(a)–(b): Generic 3-braid determinant bound and `2 v₈ / log φ < 15.3` -/

/-- Lucas sequence `L(0) = 2, L(1) = 1, L(k+2) = L(k+1) + L(k)`. -/
private def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | k + 2 => lucas (k + 1) + lucas k

/-- Binet formula for the Lucas numbers. -/
private lemma lucas_binet (k : ℕ) :
    (lucas k : ℝ) = ((1 + Real.sqrt 5) / 2) ^ k + ((1 - Real.sqrt 5) / 2) ^ k := by
  set φ : ℝ := (1 + Real.sqrt 5) / 2 with hφd
  set ψ : ℝ := (1 - Real.sqrt 5) / 2 with hψd
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hφ : φ ^ 2 = φ + 1 := by rw [hφd]; linear_combination h5 / 4
  have hψ : ψ ^ 2 = ψ + 1 := by rw [hψd]; linear_combination h5 / 4
  have hmain : ∀ m : ℕ, (lucas m : ℝ) = φ ^ m + ψ ^ m ∧
      (lucas (m + 1) : ℝ) = φ ^ (m + 1) + ψ ^ (m + 1) := by
    intro m
    induction m with
    | zero =>
      constructor
      · norm_num [lucas]
      · simp only [lucas, Nat.cast_one, zero_add, pow_one, hφd, hψd]; ring
    | succ m ih =>
      refine ⟨ih.2, ?_⟩
      rw [show lucas (m + 1 + 1) = lucas (m + 1) + lucas m from rfl, Nat.cast_add, ih.1, ih.2]
      linear_combination (-(φ ^ m)) * hφ - ψ ^ m * hψ
  exact (hmain k).1

/-- The trace of `(R L)^s`, for `R = [[1, 1], [0, 1]]` and `L = [[1, 0], [1, 1]]`, is a Lucas number. -/
private lemma rl_pow_trace (s : ℕ) :
    ((!![1, 1; 0, 1] * !![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) ^ s).trace = (lucas (2 * s) : ℤ) := by
  let A : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, 1]
  have hAeq : (!![1, 1; 0, 1] * !![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) = A := by decide
  rw [hAeq]
  have hCH : A ^ 2 = (3 : ℤ) • A - 1 := by decide
  have htr_rec : ∀ k : ℕ, (A ^ (k + 2)).trace = 3 * (A ^ (k + 1)).trace - (A ^ k).trace := by
    intro k
    have h1 : A ^ (k + 2) = (3 : ℤ) • A ^ (k + 1) - A ^ k := by
      calc A ^ (k + 2) = A ^ k * A ^ 2 := by rw [pow_add]
        _ = A ^ k * ((3 : ℤ) • A - 1) := by rw [hCH]
        _ = (3 : ℤ) • (A ^ k * A) - A ^ k := by rw [mul_sub, Matrix.mul_smul, mul_one]
        _ = (3 : ℤ) • A ^ (k + 1) - A ^ k := by rw [← pow_succ]
    rw [h1, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  have hluc_rec : ∀ k : ℕ,
      (lucas (2 * (k + 2)) : ℤ) = 3 * (lucas (2 * (k + 1)) : ℤ) - (lucas (2 * k) : ℤ) := by
    intro k
    have h1 : lucas (2 * k + 4) = lucas (2 * k + 3) + lucas (2 * k + 2) := rfl
    have h2 : lucas (2 * k + 3) = lucas (2 * k + 2) + lucas (2 * k + 1) := rfl
    have h3 : lucas (2 * k + 2) = lucas (2 * k + 1) + lucas (2 * k) := rfl
    rw [show 2 * (k + 2) = 2 * k + 4 by omega, show 2 * (k + 1) = 2 * k + 2 by omega]
    omega
  have hboth : ∀ k : ℕ, (A ^ k).trace = (lucas (2 * k) : ℤ) ∧
      (A ^ (k + 1)).trace = (lucas (2 * (k + 1)) : ℤ) := by
    intro k
    induction k with
    | zero => constructor <;> decide
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [htr_rec k, hluc_rec k, ih.1, ih.2]
  exact (hboth s).1

/-- The integer matrix `P` conjugating the unreduced Burau matrix at `t = -1` to block form. -/
private def burauConj : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, -1; 1, -1, 0; 1, -1, 1]

/-- The inverse of `burauConj`. -/
private def burauConjInv : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 1; 1, -1, 1; 0, -1, 1]

/-- Block matrix `diag(M, 1)` for a `2 × 2` matrix `M`. -/
private def blockOne (M : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![M 0 0, M 0 1, 0; M 1 0, M 1 1, 0; 0, 0, 1]

/-- The block form `diag(M, 1)` is multiplicative. -/
private lemma blockOne_mul (M N : Matrix (Fin 2) (Fin 2) ℤ) :
    blockOne (M * N) = blockOne M * blockOne N := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blockOne, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

/-- `P` intertwines the unreduced Burau representation at `t = -1` with the block form of the reduced one. -/
private lemma burauConj_mul (g : BraidGroup 3) :
    burauConj * (burauHomR negOneUnit 3 g).val = blockOne (redBurauHom3 g).val * burauConj := by
  rcases braidOf_surjective 3 g with ⟨w, rfl⟩
  induction w with
  | nil =>
    simp only [braidOf_nil, map_one, Units.val_one, Matrix.mul_one]
    decide
  | cons x xs ih =>
    have hx : burauConj * (burauHomR negOneUnit 3 (if x.2 then sigma x.1 else (sigma x.1)⁻¹)).val =
        blockOne (redBurauHom3 (if x.2 then sigma x.1 else (sigma x.1)⁻¹)).val * burauConj := by
      rcases x with ⟨i, b⟩
      have hs : redBurauHom3 (sigma i) = redBurauUnit3 i := by simp [redBurauHom3, sigma]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, map_inv, burauHomR_sigma, hs]
        change burauConj * burauGenInvMat negOneUnit i = blockOne (redBurauGenInv3 i) * burauConj
        fin_cases i <;> decide
      · simp only [↓reduceIte, burauHomR_sigma, hs]
        change burauConj * burauGenMat negOneUnit i = blockOne (redBurauGen3 i) * burauConj
        fin_cases i <;> decide
    rw [braidOf_cons, map_mul, map_mul, Units.val_mul, Units.val_mul, blockOne_mul,
      ← Matrix.mul_assoc, hx, Matrix.mul_assoc, ih, Matrix.mul_assoc]

/-- Entries of `B(g) - 1` at `t = -1` in terms of the reduced Burau matrix. -/
private lemma burau_sub_one_eq (g : BraidGroup 3) :
    (burauHomR negOneUnit 3 g).val - 1 =
      (let M := (redBurauHom3 g).val - 1
       !![M 0 1, M 0 0 - M 0 1, -M 0 0;
          M 0 1 - M 1 1, M 0 0 - M 0 1 - M 1 0 + M 1 1, M 1 0 - M 0 0;
          -M 1 1, M 1 1 - M 1 0, M 1 0]) := by
  have hinv : burauConjInv * burauConj = 1 := by decide
  have h1 : (burauHomR negOneUnit 3 g).val =
      burauConjInv * (blockOne (redBurauHom3 g).val * burauConj) := by
    rw [← burauConj_mul, ← Matrix.mul_assoc, hinv, Matrix.one_mul]
  rw [h1]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [burauConjInv, burauConj, blockOne] <;> ring

/-- Every `2 × 2` minor of `B(g) - 1` at `t = -1` is a multiple of `det(ρ(g) - 1)`. -/
private lemma redBurau_det_dvd_minor (g : BraidGroup 3) (r c : Fin 3) :
    ((redBurauHom3 g).val - 1).det ∣
      (((burauHomR negOneUnit 3 g).val - 1).submatrix r.succAbove c.succAbove).det := by
  rw [burau_sub_one_eq]
  generalize (redBurauHom3 g).val - 1 = M
  have h : ∀ x : ℤ, x = M.det ∨ x = -M.det → M.det ∣ x := by
    rintro x (h | h) <;> rw [h]
    exact (dvd_neg.mpr dvd_rfl)
  apply h
  rw [Matrix.det_fin_two, Matrix.det_fin_two]
  fin_cases r <;> fin_cases c <;>
    simp [Fin.succAbove, Fin.lt_def] <;>
    first
      | (left; ring1)
      | (right; ring1)

/-- `det(ρ(w) - 1)` divides `Δ(-1)` for a 3-braid word closing to a knot. -/
private lemma redBurau_det_dvd_eval {w : BraidWord 3}
    (hcyc : IsSingleCycle (wordPerm w)) :
    ((redBurauHom3 (braidOf w)).val - 1).det ∣
      laurentEvalNegOne (alexanderOfHOMFLY (homflyBraid w)) := by
  rw [← Ideal.mem_span_singleton]
  have hspan := burauHomR_negOne_minors_span (m := 1) hcyc
  have hmem : laurentEvalNegOne (alexanderOfHOMFLY (homflyBraid w)) ∈
      Ideal.span {laurentEvalNegOne (alexanderOfHOMFLY (homflyBraid w))} :=
    Ideal.subset_span (Set.mem_singleton _)
  rw [← hspan] at hmem
  refine (Ideal.span_le.mpr ?_) hmem
  rintro _ ⟨r, c, rfl⟩
  exact Ideal.mem_span_singleton.mpr (redBurau_det_dvd_minor (braidOf w) r c)

/-- The reduced Burau matrices at `t = -1` have determinant `1`. -/
private lemma redBurau_det (g : BraidGroup 3) : (redBurauHom3 g).val.det = 1 := by
  have h : ((Units.map Matrix.detMonoidHom).comp redBurauHom3 : BraidGroup 3 →* ℤˣ) = 1 := by
    apply PresentedGroup.ext
    intro i
    apply Units.ext
    have hs : redBurauHom3 (sigma i) = redBurauUnit3 i := by simp [redBurauHom3, sigma]
    change (redBurauHom3 (sigma i)).val.det = 1
    rw [hs]
    change (redBurauGen3 i).det = 1
    fin_cases i <;> decide
  exact congrArg Units.val (DFunLike.congr_fun h g)

/-- `det(ρ(g) - 1) = 2 - tr ρ(g)`. -/
private lemma redBurau_det_sub_one (g : BraidGroup 3) :
    ((redBurauHom3 g).val - 1).det = 2 - (redBurauHom3 g).val.trace := by
  have h1 := redBurau_det g
  rw [Matrix.det_fin_two] at h1
  rw [Matrix.det_fin_two, Matrix.trace_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, ne_eq, zero_ne_one, one_ne_zero,
    not_false_eq_true, Matrix.one_apply_ne, sub_zero]
  linear_combination h1

/-- The full twist acts by `-1` in the reduced Burau representation at `t = -1`. -/
private lemma redBurau_fullTwist : redBurauHom3 (fullTwist 3) = -1 := by
  have h1 : fullTwist 3 = (sigma ⟨0, by decide⟩ * sigma ⟨1, by decide⟩) ^ 3 := by
    simp [fullTwist, List.finRange_succ]
  have hs : ∀ i, redBurauHom3 (sigma i) = redBurauUnit3 i := fun i => by simp [redBurauHom3, sigma]
  rw [h1, map_pow, map_mul, hs, hs]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_neg, Units.val_one]
  have h2 : (redBurauGen3 0 * redBurauGen3 1) ^ 3 = -1 := by decide
  exact h2

/-- Integer powers of `-1` in the units of a matrix ring are `1` or `-1`. -/
private lemma neg_one_zpow_cases (k : ℤ) :
    ((-1 : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) ^ k) = 1 ∨ ((-1 : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) ^ k) = -1 := by
  have h2 : ∀ m : ℤ, ((-1 : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) ^ (2 * m)) = 1 := fun m => by
    rw [zpow_mul, show ((-1 : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) ^ (2 : ℤ)) = 1 by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]; exact neg_one_sq, one_zpow]
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · exact Or.inl (h2 m)
  · right; rw [zpow_add, h2, one_mul, zpow_one]

/-- `ρ(σ₁^m) = [[1, m], [0, 1]]`. -/
private lemma redBurau_sigma0_pow (m : ℕ) :
    (redBurauHom3 (sigma ⟨0, Nat.zero_lt_two⟩ ^ m)).val = !![1, (m : ℤ); 0, 1] := by
  have hs : redBurauHom3 (sigma ⟨0, Nat.zero_lt_two⟩) = redBurauUnit3 ⟨0, Nat.zero_lt_two⟩ := by
    simp [redBurauHom3, sigma]
  rw [map_pow, hs, Units.val_pow_eq_pow_val]
  change (redBurauGen3 ⟨0, Nat.zero_lt_two⟩) ^ m = _
  have h1 : redBurauGen3 ⟨0, Nat.zero_lt_two⟩ = !![1, 1; 0, 1] := rfl
  rw [h1]
  induction m with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ m ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- `ρ(σ₂^{-m}) = [[1, 0], [m, 1]]`. -/
private lemma redBurau_sigma1_pow_inv (m : ℕ) :
    (redBurauHom3 ((sigma ⟨1, Nat.one_lt_two⟩ ^ m)⁻¹)).val = !![1, 0; (m : ℤ), 1] := by
  have hs : redBurauHom3 (sigma ⟨1, Nat.one_lt_two⟩) = redBurauUnit3 ⟨1, Nat.one_lt_two⟩ := by
    simp [redBurauHom3, sigma]
  rw [map_inv, map_pow, hs, ← inv_pow, Units.val_pow_eq_pow_val]
  change (redBurauGenInv3 ⟨1, Nat.one_lt_two⟩) ^ m = _
  have h1 : redBurauGenInv3 ⟨1, Nat.one_lt_two⟩ = !![1, 0; 1, 1] := rfl
  rw [h1]
  induction m with
  | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
  | succ m ih =>
    rw [pow_succ, ih]
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Entrywise monotonicity of products of nonnegative `2 × 2` integer matrices. -/
private lemma matrix_mul_mono {A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℤ}
    (hA0 : ∀ i j, 0 ≤ A₁ i j) (hB0 : ∀ i j, 0 ≤ B₁ i j)
    (hA : ∀ i j, A₁ i j ≤ A₂ i j) (hB : ∀ i j, B₁ i j ≤ B₂ i j) :
    (∀ i j, 0 ≤ (A₁ * B₁) i j) ∧ (∀ i j, (A₁ * B₁) i j ≤ (A₂ * B₂) i j) := by
  constructor
  · intro i j; rw [Matrix.mul_apply]
    exact Finset.sum_nonneg fun t _ => mul_nonneg (hA0 i t) (hB0 t j)
  · intro i j; rw [Matrix.mul_apply, Matrix.mul_apply]
    exact Finset.sum_le_sum fun t _ =>
      mul_le_mul (hA i t) (hB t j) (hB0 t j) (le_trans (hA0 i t) (hA i t))

/-- Entrywise lower bound `(R L)^t ≤ ρ(σ₁^{p₁} σ₂^{-q₁} ⋯)` for a list of `t` positive exponent pairs. -/
private lemma redBurau_alt_list_ge (l : List (ℕ × ℕ)) (hl : ∀ x ∈ l, 1 ≤ x.1 ∧ 1 ≤ x.2) :
    (∀ i j : Fin 2, 0 ≤ ((!![1, 1; 0, 1] * !![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) ^ l.length) i j) ∧
    ∀ i j : Fin 2, ((!![1, 1; 0, 1] * !![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) ^ l.length) i j ≤
      (redBurauHom3 ((l.map fun x => sigma ⟨0, Nat.zero_lt_two⟩ ^ x.1 *
        (sigma ⟨1, Nat.one_lt_two⟩ ^ x.2)⁻¹).prod)).val i j := by
  induction l with
  | nil =>
    simp only [List.length_nil, pow_zero, List.map_nil, List.prod_nil, map_one, Units.val_one,
      le_refl, implies_true, and_true]
    intro i j; fin_cases i <;> fin_cases j <;> decide
  | cons x xs ih =>
    have hxs := ih fun y hy => hl y (List.mem_cons_of_mem x hy)
    have hx := hl x List.mem_cons_self
    have hR : ∀ i j : Fin 2, (!![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) i j ≤
        (redBurauHom3 (sigma ⟨0, Nat.zero_lt_two⟩ ^ x.1)).val i j := by
      rw [redBurau_sigma0_pow]
      have := hx.1
      intro i j; fin_cases i <;> fin_cases j <;> simp; omega
    have hL : ∀ i j : Fin 2, (!![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) i j ≤
        (redBurauHom3 ((sigma ⟨1, Nat.one_lt_two⟩ ^ x.2)⁻¹)).val i j := by
      rw [redBurau_sigma1_pow_inv]
      have := hx.2
      intro i j; fin_cases i <;> fin_cases j <;> simp; omega
    have hstep1 := matrix_mul_mono (fun i j => by fin_cases i <;> fin_cases j <;> decide)
      (fun i j => by fin_cases i <;> fin_cases j <;> decide) hR hL
    have hstep2 := matrix_mul_mono hstep1.1 hxs.1 hstep1.2 hxs.2
    rw [List.length_cons, pow_succ', List.map_cons, List.prod_cons, map_mul, map_mul,
      Units.val_mul, Units.val_mul]
    exact hstep2

/-- The trace of `ρ(σ₁^{p₁} σ₂^{-q₁} ⋯ σ₁^{p_s} σ₂^{-q_s})` is at least `L(2s)`. -/
private lemma lucas_le_trace_altBraid3 {s : ℕ} {p q : Fin s → ℕ} (hpq : ∀ i, 1 ≤ p i ∧ 1 ≤ q i) :
    (lucas (2 * s) : ℤ) ≤ (redBurauHom3 (altBraid3 p q)).val.trace := by
  have h := (redBurau_alt_list_ge (List.ofFn fun i : Fin s => (p i, q i)) (by
    intro x hx; rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩; exact hpq i)).2
  have hmap : ((List.ofFn fun i : Fin s => (p i, q i)).map fun x : ℕ × ℕ =>
      (sigma ⟨0, Nat.zero_lt_two⟩ ^ x.1 * (sigma ⟨1, Nat.one_lt_two⟩ ^ x.2)⁻¹ : BraidGroup 3)) =
      List.ofFn fun i : Fin s =>
        (sigma ⟨0, Nat.zero_lt_two⟩ ^ p i * (sigma ⟨1, Nat.one_lt_two⟩ ^ q i)⁻¹ : BraidGroup 3) := by
    rw [List.map_ofFn]; rfl
  rw [List.length_ofFn, hmap] at h
  rw [← rl_pow_trace s, Matrix.trace_fin_two, Matrix.trace_fin_two]
  exact add_le_add (h 0 0) (h 1 1)

/-- `L(2s) ≤ |tr ρ(β)|` for a generic 3-braid `β` with `s` syllable pairs. -/
private lemma lucas_le_abs_trace {β : BraidGroup 3} {k : ℤ} {s : ℕ} {p q : Fin s → ℕ}
    (hgen : IsGeneric3Braid β k s p q) :
    (lucas (2 * s) : ℤ) ≤ |(redBurauHom3 β).val.trace| := by
  rcases hgen with ⟨_, hpq, hconj⟩
  rcases isConj_iff.mp hconj with ⟨g, hg⟩
  have htr : (redBurauHom3 β).val.trace = (redBurauHom3 (fullTwist 3 ^ k * altBraid3 p q)).val.trace := by
    rw [← hg, map_mul, map_mul, Units.val_mul, Matrix.trace_mul_comm, ← Units.val_mul, ← map_mul,
      ← map_mul, inv_mul_cancel_left]
  have halt := lucas_le_trace_altBraid3 hpq
  rw [htr, map_mul, map_zpow, redBurau_fullTwist]
  rcases neg_one_zpow_cases k with h | h <;> rw [h]
  · rw [one_mul]; exact halt.trans (le_abs_self _)
  · rw [neg_one_mul, Units.val_neg, Matrix.trace_neg, abs_neg]; exact halt.trans (le_abs_self _)

/-- **Lemma 4.1(a).** For a generic 3-braid word `w` closing to a knot `K`,
`((1 + √5) / 2) ^ (2 * s) ≤ knotDet K + 2`. -/
lemma lemma_4_1_a_det_lower
    (hHomfly : HOMFLYIsotopyInvariance)
    {w : BraidWord 3} (hcyc : IsSingleCycle (wordPerm w))
    {k : ℤ} {s : ℕ} {p q : Fin s → ℕ}
    (hgen : IsGeneric3Braid (braidOf w) k s p q) :
    ((1 + Real.sqrt 5) / 2) ^ (2 * s) ≤ (knotDet (closedBraidKnotMap w) : ℝ) + 2 := by
  have hdvd := redBurau_det_dvd_eval hcyc
  rw [redBurau_det_sub_one] at hdvd
  have hodd : Odd (knotDet (closedBraidKnotMap w)) :=
    odd_knotDet_of_braid hHomfly (by decide : 1 ≤ 3) hcyc (orientedAmbientIsotopic_refl _)
  have hdvd' : (2 - (redBurauHom3 (braidOf w)).val.trace).natAbs ∣ knotDet (closedBraidKnotMap w) := by
    rw [knotDet, alexanderPolyKnot_eq hHomfly hcyc (orientedAmbientIsotopic_refl _)]
    exact Int.natAbs_dvd_natAbs.mpr hdvd
  have hle := Nat.le_of_dvd hodd.pos hdvd'
  have htr := lucas_le_abs_trace hgen
  have hnat : lucas (2 * s) ≤ knotDet (closedBraidKnotMap w) + 2 := by
    rcases abs_cases (redBurauHom3 (braidOf w)).val.trace with h | h <;> omega
  have hcast : (lucas (2 * s) : ℝ) ≤ (knotDet (closedBraidKnotMap w) : ℝ) + 2 := by exact_mod_cast hnat
  have hψ : (0 : ℝ) ≤ ((1 - Real.sqrt 5) / 2) ^ (2 * s) := by
    rw [pow_mul]; exact pow_nonneg (sq_nonneg _) s
  linarith [lucas_binet (2 * s)]

/-- `log(1 - u) ≥ -u - (3/5) u²` on `[0, 1/6]`, from the Taylor remainder bound. -/
private lemma log_one_sub_ge {u : ℝ} (hu0 : 0 ≤ u) (hu6 : u ≤ 1 / 6) :
    -u - (3 / 5) * u ^ 2 ≤ Real.log (1 - u) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := u) (by rw [abs_of_nonneg hu0]; linarith) 3
  rw [abs_of_nonneg hu0] at h
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one] at h
  norm_num at h
  have h1 := (abs_le.mp h).1
  have h2 : u ^ 4 / (1 - u) ≤ (6 / 5) * u ^ 4 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_nonneg hu0 4]
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have h3 : u ^ 3 ≤ (1 / 6) * u ^ 2 := by nlinarith
  have h4 : u ^ 4 ≤ (1 / 36) * u ^ 2 := by nlinarith
  linarith

/-- Pointwise lower bound for the integrand of `vOct` on `(0, π/4]`. -/
private lemma log_two_sin_ge {t : ℝ} (h0 : 0 < t) (ht : t ≤ Real.pi / 4) :
    Real.log 2 + Real.log t - t ^ 2 / 6 - t ^ 4 / 60 ≤ Real.log (2 * Real.sin t) := by
  have hpi_lt := Real.pi_lt_d4
  have hsin : t - t ^ 3 / 6 < Real.sin t := Real.sin_gt_sub_cube h0
  have hu6 : t ^ 2 / 6 ≤ 1 / 6 := by nlinarith
  have h1u : 0 < 1 - t ^ 2 / 6 := by linarith
  have h2t : 0 < 2 * t := by linarith
  have h2sin : 2 * t * (1 - t ^ 2 / 6) ≤ 2 * Real.sin t := by nlinarith
  have hlog := Real.log_le_log (mul_pos h2t h1u) h2sin
  rw [Real.log_mul h2t.ne' h1u.ne', Real.log_mul (by norm_num) h0.ne'] at hlog
  have hlu := log_one_sub_ge (by positivity : 0 ≤ t ^ 2 / 6) hu6
  have hsq : (3 / 5 : ℝ) * (t ^ 2 / 6) ^ 2 = t ^ 4 / 60 := by ring
  linarith

/-- Integrability of `log(2 sin t)` on `[0, π/4]`. -/
private lemma intervalIntegrable_log_two_sin :
    IntervalIntegrable (fun t => Real.log (2 * Real.sin t)) volume 0 (Real.pi / 4) := by
  have hpi := Real.pi_pos
  have h : IntervalIntegrable (fun t => Real.log 2 + Real.log (Real.sin t)) volume 0 (Real.pi / 4) :=
    intervalIntegrable_const.add intervalIntegrable_log_sin
  refine h.congr_uIoo fun t ht => ?_
  rw [Set.uIoo_of_le (by linarith)] at ht
  have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 (by linarith [ht.2])
  exact (Real.log_mul (by norm_num) hsin.ne').symm

/-- Lower bound for the integral defining `vOct`. -/
private lemma integral_log_two_sin_ge :
    (Real.pi / 4) * (Real.log (Real.pi / 2) - 1) - (Real.pi / 4) ^ 3 / 18 - (Real.pi / 4) ^ 5 / 300 ≤
      ∫ t in (0 : ℝ)..(Real.pi / 4), Real.log (2 * Real.sin t) := by
  have hpi4 : 0 < Real.pi / 4 := by have := Real.pi_pos; linarith
  have h1 : IntervalIntegrable (fun _ : ℝ => Real.log 2) volume 0 (Real.pi / 4) := intervalIntegrable_const
  have h2 : IntervalIntegrable (fun t : ℝ => Real.log t) volume 0 (Real.pi / 4) :=
    intervalIntegral.intervalIntegrable_log'
  have h3 : IntervalIntegrable (fun t : ℝ => t ^ 2 / 6) volume 0 (Real.pi / 4) :=
    ((continuous_pow 2).div_const 6).intervalIntegrable _ _
  have h4 : IntervalIntegrable (fun t : ℝ => t ^ 4 / 60) volume 0 (Real.pi / 4) :=
    ((continuous_pow 4).div_const 60).intervalIntegrable _ _
  have heval : ∫ t in (0 : ℝ)..(Real.pi / 4), (Real.log 2 + Real.log t - t ^ 2 / 6 - t ^ 4 / 60) =
      (Real.pi / 4) * (Real.log (Real.pi / 2) - 1) - (Real.pi / 4) ^ 3 / 18 - (Real.pi / 4) ^ 5 / 300 := by
    rw [intervalIntegral.integral_sub ((h1.add h2).sub h3) h4,
        intervalIntegral.integral_sub (h1.add h2) h3,
        intervalIntegral.integral_add h1 h2,
        intervalIntegral.integral_const, integral_log,
        intervalIntegral.integral_div, intervalIntegral.integral_div,
        integral_pow, integral_pow]
    rw [show Real.log (Real.pi / 2) = Real.log 2 + Real.log (Real.pi / 4) by
      rw [← Real.log_mul (by norm_num) hpi4.ne']; congr 1; ring]
    simp only [smul_eq_mul]
    norm_num
    ring
  rw [← heval]
  exact intervalIntegral.integral_mono_on_of_le_Ioo hpi4.le (((h1.add h2).sub h3).sub h4)
    intervalIntegrable_log_two_sin (fun t ht => log_two_sin_ge ht.1 ht.2.le)

/-- Numerical bound `vOct < 3.68`. -/
private lemma vOct_lt : vOct < (368 / 100 : ℝ) := by
  have hpi_gt := Real.pi_gt_d4
  have hpi_lt := Real.pi_lt_d4
  have hpi4_pos : 0 < Real.pi / 4 := by linarith
  have hlog_pi2 : (451 / 1000 : ℝ) < Real.log (Real.pi / 2) := by
    rw [Real.lt_log_iff_exp_lt (by linarith)]
    have hb := Real.exp_bound' (x := (451 / 1000 : ℝ)) (by norm_num) (by norm_num) (n := 5) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    linarith
  have hint := integral_log_two_sin_ge
  unfold vOct
  have hlt : Real.pi / 4 < 31416 / 40000 := by linarith
  have h1 : 2 * Real.pi * (1 - Real.log (Real.pi / 2)) < 2 * (31416 / 10000) * (1 - 451 / 1000) := by
    nlinarith [hpi_lt, hlog_pi2, Real.pi_pos]
  have h2 : (Real.pi / 4) ^ 3 < (31416 / 40000 : ℝ) ^ 3 := pow_lt_pow_left₀ hlt hpi4_pos.le (by decide)
  have h3 : (Real.pi / 4) ^ 5 < (31416 / 40000 : ℝ) ^ 5 := pow_lt_pow_left₀ hlt hpi4_pos.le (by decide)
  have hnum : 2 * (31416 / 10000 : ℝ) * (1 - 451 / 1000) +
      8 * ((31416 / 40000 : ℝ) ^ 3 / 18) + 8 * ((31416 / 40000 : ℝ) ^ 5 / 300) < 368 / 100 := by
    norm_num
  linarith

/-- Numerical bound `0.4812 < log φ` for the golden ratio `φ`. -/
private lemma log_golden_gt : (4812 / 10000 : ℝ) < Real.log ((1 + Real.sqrt 5) / 2) := by
  have hsq5 : (223606 / 100000 : ℝ) < Real.sqrt 5 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have hb := Real.exp_bound' (x := (4812 / 10000 : ℝ)) (by norm_num) (by norm_num) (n := 6) (by decide)
  norm_num [Finset.sum_range_succ, Nat.factorial] at hb
  norm_num
  linarith

/-- **Lemma 4.1(b).** Elementary analytic bound `2 * vOct / Real.log ((1 + √5) / 2) < 153 / 10`. -/
lemma lemma_4_1_b_const_bound :
    2 * vOct / Real.log ((1 + Real.sqrt 5) / 2) < (153 / 10 : ℝ) := by
  have h1 := vOct_lt
  have h2 := log_golden_gt
  rw [div_lt_iff₀ (by linarith)]
  linarith

/-- **Lemma 4.1(b), the volume bound.** Given the published theorems in the hypotheses, every hyperbolic knot `K` of
braid index `3` satisfies
`vol (S3Compl (Set.range K)) < (153 / 10) * Real.log (knotDet K + 2)`. -/
lemma lemma_4_1_braid3_vol_bound
    (hNF : FKPThreeBraidNormalForm) (hHyp3 : FKPThreeBraidHyperbolic) (hVol3 : FKPThreeBraidVolume)
    (hHomfly : HOMFLYIsotopyInvariance)
    {K : Circle → S3} (hK : IsOrientedKnot K) (hb : braidIndex K = 3)
    (hHyp : IsHyperbolic (S3Compl (Set.range K))) :
    vol (S3Compl (Set.range K)) < (153 / 10 : ℝ) * Real.log ((knotDet K : ℝ) + 2) := by
  have hne : {n : ℕ | ∃ w : BraidWord n, IsSingleCycle (wordPerm w) ∧
      OrientedAmbientIsotopic K (closedBraidKnotMap w)}.Nonempty := by
    rcases hK with ⟨n, w, hc, hi⟩; exact ⟨n, w, hc, hi⟩
  have hmem := Nat.sInf_mem hne
  change ∃ w : BraidWord (braidIndex K), IsSingleCycle (wordPerm w) ∧
    OrientedAmbientIsotopic K (closedBraidKnotMap w) at hmem
  rw [hb] at hmem
  rcases hmem with ⟨w, hcyc, hiso⟩
  rcases homeomorph_compl_of_isotopic hiso with ⟨e⟩
  have hvol_eq : vol (S3Compl (Set.range K)) = vol (S3Compl (closedBraid w)) := by
    rw [vol_eq_of_homeomorph e, range_closedBraidKnotMap w hcyc]
  have hHyp_w : IsHyperbolic (S3Compl (closedBraid w)) := by
    rw [← range_closedBraidKnotMap w hcyc]
    exact isHyperbolic_of_homeomorph e hHyp
  have hdet_eq : knotDet K = knotDet (closedBraidKnotMap w) := by
    unfold knotDet
    rw [alexanderPolyKnot_eq hHomfly hcyc hiso,
        alexanderPolyKnot_eq hHomfly hcyc (orientedAmbientIsotopic_refl _)]
  rcases hNF (braidOf w) with ⟨k, s, p, q, hgen⟩ | hng
  · have hvol_lt : vol (S3Compl (closedBraid w)) < 4 * vOct * s := hVol3 w k s p q hHyp_w hgen
    have hdet_ge := lemma_4_1_a_det_lower hHomfly hcyc hgen
    let φ : ℝ := (1 + Real.sqrt 5) / 2
    have hφ_gt1 : 1 < φ := by
      have : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      dsimp [φ]; linarith
    have hlogφ : 0 < Real.log φ := Real.log_pos hφ_gt1
    have hs_log : 2 * (s : ℝ) * Real.log φ ≤ Real.log ((knotDet K : ℝ) + 2) := by
      rw [hdet_eq]
      have h1 := Real.log_le_log (pow_pos (by linarith [hφ_gt1] : (0 : ℝ) < φ) (2 * s)) hdet_ge
      rw [Real.log_pow] at h1
      simpa [Nat.cast_mul, mul_assoc] using h1
    have hconst := lemma_4_1_b_const_bound
    have hlog_nonneg : 0 ≤ Real.log ((knotDet K : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (knotDet K)])
    have hvOct_pos : 0 < vOct := by
      have h1 : 0 < 4 * vOct * s := by
        have hvol_nn : 0 ≤ vol (S3Compl (closedBraid w)) := by
          unfold vol
          apply Real.sInf_nonneg
          rintro v ⟨Γ, hΓ, hv, _⟩
          exact (covolume_pos hΓ hv).le
        linarith
      have hs_pos : (0 : ℝ) < s := Nat.cast_pos.mpr hgen.1
      nlinarith
    have hstep1 : 4 * vOct * s ≤ (2 * vOct / Real.log φ) * Real.log ((knotDet K : ℝ) + 2) := by
      rw [show 4 * vOct * (s : ℝ) = (2 * vOct / Real.log φ) * (2 * (s : ℝ) * Real.log φ) by
        field_simp [hlogφ.ne']; ring]
      exact mul_le_mul_of_nonneg_left hs_log (by positivity)
    have hlog_pos : 0 < Real.log ((knotDet K : ℝ) + 2) :=
      Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) (knotDet K)])
    have hstep2 : (2 * vOct / Real.log φ) * Real.log ((knotDet K : ℝ) + 2) <
        (153 / 10 : ℝ) * Real.log ((knotDet K : ℝ) + 2) :=
      mul_lt_mul_of_pos_right hconst hlog_pos
    rw [hvol_eq]; linarith
  · exact absurd hng (hHyp3 w hHyp_w)

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid
