/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.HeckeSkein
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.RingTheory.Localization.FractionRing

/-!
# The Burau minors compute the Alexander polynomial

For a braid word `w` on `m + 2` strands whose closure is a knot, the minors of size `m + 1` of `Ψ(w) - 1`, with `Ψ` the
unreduced Burau representation, generate the ideal of `Δ = alexanderOfHOMFLY (homflyBraid w)`
(`burau_minors_span_eq`). The written proof quotes this from the literature.
1. The rows of `Ψ(w) - 1` have sum `0` and `(1, t, t², …)` is a left null vector, so every minor is a unit times the
   minor `D(w)` without the first row and column. By the same argument `D` is constant on conjugacy classes.
2. A generator of the braid group acts by `1` plus a matrix of rank one, so `D` with the right power of `s`, `t = s⁻²`,
   satisfies the skein relation of the Hecke algebra.
3. On `n` strands, with the exponent sum `e(w)`, the product `(-1)^(n-1) s^(e(w)-n+1) D(w)` satisfies the recursion that
   defines the Ocneanu trace at `a = 1`, `z = s - s⁻¹`.
-/

@[expose] public section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid

open scoped Classical

/-! ## 1. Minors of a matrix with a right and a left null vector -/

/-- The adjugate of a matrix whose rows have sum `0` has constant columns. -/
private lemma adjugate_eq_of_row_sum {K : Type*} [CommRing K] {n : ℕ} {X : Matrix (Fin n) (Fin n) K}
    (h : X.mulVec 1 = 0) (c c' r : Fin n) : X.adjugate c r = X.adjugate c' r := by
  rw [← sub_eq_zero, Matrix.adjugate_apply, Matrix.adjugate_apply, sub_eq_add_neg, ← neg_one_mul,
    ← Matrix.det_updateRow_smul, ← Matrix.det_updateRow_add]
  set Y := X.updateRow r (Pi.single c 1 + (-1 : K) • Pi.single c' 1)
  have hY : Y.mulVec 1 = 0 := by
    funext i
    by_cases hi : i = r
    · subst hi
      simp [Y, Matrix.mulVec, dotProduct, Finset.sum_add_distrib, Pi.single_apply]
    · have := congrFun h i
      simpa [Y, Matrix.mulVec, dotProduct, Matrix.updateRow_ne hi] using this
  have h1 := congrArg (Y.adjugate.mulVec) hY
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at h1
  simpa using congrFun h1 r

/-- If a left null vector `τ` of a matrix has a unit among its entries, the rows of the adjugate are multiples of `τ`. -/
private lemma adjugate_eq_of_vecMul {K : Type*} [CommRing K] {n : ℕ} {X : Matrix (Fin n) (Fin n) K} {τ : Fin n → K}
    (h : Matrix.vecMul τ X = 0) (hτ : ∃ i, IsUnit (τ i)) (c r r' : Fin n) :
    τ r' * X.adjugate c r = τ r * X.adjugate c r' := by
  have hadj : ∀ r, X.adjugate c r = (X.updateCol c (Pi.single r 1)).det := fun r => by
    rw [← Matrix.det_transpose, ← Matrix.updateRow_transpose, ← Matrix.adjugate_apply, ← Matrix.adjugate_transpose]; rfl
  rw [← sub_eq_zero, hadj, hadj, sub_eq_add_neg, ← neg_mul, ← Matrix.det_updateCol_smul, ← Matrix.det_updateCol_smul,
    ← Matrix.det_updateCol_add]
  set Y := X.updateCol c (τ r' • Pi.single r 1 + (-τ r) • Pi.single r' 1)
  have hY : Matrix.vecMul τ Y = 0 := by
    funext i
    by_cases hi : i = c
    · subst hi
      simp [Y, Matrix.vecMul, dotProduct, mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_comm]
    · have := congrFun h i
      simpa [Y, Matrix.vecMul, dotProduct, Matrix.updateCol_ne hi] using this
  have h1 := congrArg (fun v => Matrix.vecMul v Y.adjugate) hY
  simp only [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one,
    Matrix.zero_vecMul] at h1
  obtain ⟨i, hi⟩ := hτ
  exact hi.mul_left_eq_zero.mp (congrFun h1 i)

/-- The determinant is affine along a matrix of rank one. -/
private lemma det_add_smul_vecMulVec {K : Type*} [CommRing K] {n : ℕ} (A : Matrix (Fin n) (Fin n) K)
    (u v : Fin n → K) (x : K) :
    (A + x • Matrix.vecMulVec u v).det = A.det + x * ((A + Matrix.vecMulVec u v).det - A.det) := by
  let M : (Unit ⊕ Fin n → K) → Matrix (Unit ⊕ Fin n) (Unit ⊕ Fin n) K := fun ρ =>
    (Matrix.fromBlocks 1 0 (Matrix.of fun i _ => u i) A).updateRow (Sum.inl ()) ρ
  have hM : ∀ y : K, (M (Sum.elim 1 (y • -v))).det = (A + y • Matrix.vecMulVec u v).det := fun y => by
    have h1 : M (Sum.elim 1 (y • -v)) = Matrix.fromBlocks 1 (Matrix.of fun _ => y • -v) (Matrix.of fun i _ => u i) A := by
      ext i j
      rcases i with i | i <;> rcases j with j | j <;> simp [M, Matrix.updateRow_apply]
    rw [h1, Matrix.det_fromBlocks_one₁₁]
    congr 1
    ext i j
    simp [Matrix.mul_apply, Matrix.vecMulVec_apply]; ring
  have h0 := hM 0
  have h1 := hM 1
  rw [zero_smul, zero_smul, add_zero] at h0
  rw [one_smul, one_smul] at h1
  have hsplit : ∀ y : K, (M (Sum.elim 1 (y • -v))).det =
      (M (Sum.elim 1 0)).det + y * (M (Sum.elim 0 (-v))).det := fun y => by
    rw [← Matrix.det_updateRow_smul, ← Matrix.det_updateRow_add]
    congr 2
    funext j; rcases j with j | j <;> simp
  have h1' := hsplit 1
  rw [one_smul, h1, h0, one_mul] at h1'
  rw [← hM x, hsplit x, h0, h1']; ring

/-! ## 2. The normalised Burau minor and its trace properties -/

section trace
variable {K : Type*} [CommRing K]

/-- The minor of `M - 1` without the first row and the first column. -/
private noncomputable def minorD {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K) : K :=
  ((M - 1).submatrix Fin.succ Fin.succ).det

private lemma minorD_eq_adjugate {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    minorD M = (M - 1).adjugate 0 0 := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]; simp [minorD, Fin.succAbove_zero]

/-- The column and row vector of the rank-one matrix `Ψ(σᵢ) - 1`. -/
private def genCol (t : Kˣ) {n : ℕ} (i : Fin (n - 1)) : Fin n → K := fun r =>
  if r.val = i.val then -(t : K) else if r.val = i.val + 1 then 1 else 0

private def genRow (K : Type*) [CommRing K] {n : ℕ} (i : Fin (n - 1)) : Fin n → K := fun c =>
  (if c = ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ then 1 else 0) - if c = ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ then 1 else 0

private lemma burauGenMat_eq (t : Kˣ) {n : ℕ} (i : Fin (n - 1)) :
    burauGenMat t i = 1 + Matrix.vecMulVec (genCol t i) (genRow K i) := by
  ext r c
  simp only [burauGenMat, Matrix.add_apply, Matrix.one_apply, Matrix.vecMulVec_apply, genCol, genRow, Fin.ext_iff]
  split_ifs <;> first | omega | ring

private lemma burauGenInvMat_eq (t : Kˣ) {n : ℕ} (i : Fin (n - 1)) :
    burauGenInvMat t i = 1 + ((t⁻¹ : Kˣ) : K) • Matrix.vecMulVec (genCol t i) (genRow K i) := by
  ext r c
  simp only [burauGenInvMat, Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, genCol,
    genRow, Fin.ext_iff, smul_eq_mul]
  split_ifs <;> first | omega | (simp; done) | (simp; ring)

/-- The Burau matrices fix the vector `(1, …, 1)`. -/
private lemma burauHomR_mulVec_one (t : Kˣ) {n : ℕ} (β : BraidGroup n) :
    (burauHomR t n β : Matrix (Fin n) (Fin n) K).mulVec 1 = 1 := by
  obtain ⟨w, rfl⟩ := braidOf_surjective n β
  induction w with
  | nil => simp [braidOf_nil]
  | cons x xs ih =>
    rcases x with ⟨i, b⟩
    have h1 : (burauGenMat t i).mulVec (1 : Fin n → K) = 1 := by
      funext r
      rw [burauGenMat_eq, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.vecMulVec_mulVec]
      have h0 : ∑ x, genRow K i x = 0 := by simp [genRow, Finset.sum_sub_distrib]
      simp [dotProduct, h0]
    cases b
    · simp only [braidOf_cons, Bool.false_eq_true, ↓reduceIte, map_mul, map_inv, Units.val_mul, burauHomR_sigma]
      rw [← Matrix.mulVec_mulVec, ih]
      conv_lhs => rw [← h1]
      rw [Matrix.mulVec_mulVec]
      exact (congrArg (Matrix.mulVec · 1) (burauGenInvMat_mul t i)).trans (Matrix.one_mulVec 1)
    · simp only [braidOf_cons, ↓reduceIte, map_mul, Units.val_mul, burauHomR_sigma]
      rw [← Matrix.mulVec_mulVec, ih]; exact h1

/-- The vector `(1, t, t², …)` is a left fixed vector of the Burau matrices. -/
private lemma vecMul_burauHomR (t : Kˣ) {n : ℕ} (β : BraidGroup n) :
    Matrix.vecMul (fun j : Fin n => (t : K) ^ j.val) (burauHomR t n β : Matrix (Fin n) (Fin n) K) =
      fun j : Fin n => (t : K) ^ j.val := by
  set τ := fun j : Fin n => (t : K) ^ j.val with hτ
  obtain ⟨w, rfl⟩ := braidOf_surjective n β
  induction w with
  | nil => simp [braidOf_nil]
  | cons x xs ih =>
    rcases x with ⟨i, b⟩
    have h1 : Matrix.vecMul τ (burauGenMat t i) = τ := by
      have h0 : τ ⬝ᵥ genCol t i = 0 := by
        have hg : genCol t i = fun r => (if r = ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ then -(t : K) else 0) +
            if r = ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ then 1 else 0 := by
          funext r
          simp only [genCol, Fin.ext_iff]
          split_ifs <;> first | omega | simp
        rw [hg]
        simp only [dotProduct, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq',
          Finset.mem_univ, ↓reduceIte, hτ]
        ring
      rw [burauGenMat_eq, Matrix.vecMul_add, Matrix.vecMul_one, Matrix.vecMul_vecMulVec, h0, zero_smul, add_zero]
    cases b
    · simp only [braidOf_cons, Bool.false_eq_true, ↓reduceIte, map_mul, map_inv, Units.val_mul, burauHomR_sigma]
      rw [← Matrix.vecMul_vecMul]
      have h2 : Matrix.vecMul τ (burauGenInvMat t i) = τ := by
        conv_lhs => rw [← h1]
        rw [Matrix.vecMul_vecMul, burauGenMat_mul_inv, Matrix.vecMul_one]
      exact (congrArg (Matrix.vecMul · _) h2).trans ih
    · simp only [braidOf_cons, ↓reduceIte, map_mul, Units.val_mul, burauHomR_sigma]
      rw [← Matrix.vecMul_vecMul]
      exact (congrArg (Matrix.vecMul · _) h1).trans ih

/-- Every entry of the adjugate of `Ψ(β) - 1` is a unit times `minorD`. -/
private lemma adjugate_burau (t : Kˣ) {m : ℕ} (β : BraidGroup (m + 1)) (c r : Fin (m + 1)) :
    ((burauHomR t (m + 1) β : Matrix (Fin (m + 1)) (Fin (m + 1)) K) - 1).adjugate c r =
      (t : K) ^ r.val * minorD (burauHomR t (m + 1) β : Matrix (Fin (m + 1)) (Fin (m + 1)) K) := by
  have h1 : ((burauHomR t (m + 1) β : Matrix (Fin (m + 1)) (Fin (m + 1)) K) - 1).mulVec 1 = 0 := by
    rw [Matrix.sub_mulVec, burauHomR_mulVec_one, Matrix.one_mulVec, sub_self]
  have h2 : Matrix.vecMul (fun j : Fin (m + 1) => (t : K) ^ j.val)
      ((burauHomR t (m + 1) β : Matrix (Fin (m + 1)) (Fin (m + 1)) K) - 1) = 0 := by
    rw [Matrix.vecMul_sub, vecMul_burauHomR, Matrix.vecMul_one, sub_self]
  have h3 := adjugate_eq_of_vecMul h2 ⟨0, by simp⟩ c r 0
  rw [minorD_eq_adjugate, ← adjugate_eq_of_row_sum h1 c 0 0]
  simpa using h3

/-- `minorD` is constant on conjugacy classes of braids. -/
private lemma minorD_mul_comm (t : Kˣ) {m : ℕ} (x y : BraidGroup (m + 1)) :
    minorD (burauHomR t (m + 1) (x * y) : Matrix (Fin (m + 1)) (Fin (m + 1)) K) =
      minorD (burauHomR t (m + 1) (y * x) : Matrix (Fin (m + 1)) (Fin (m + 1)) K) := by
  set P := burauHomR t (m + 1) x
  have hx : x * y = x * (y * x) * x⁻¹ := by group
  set M := (burauHomR t (m + 1) (y * x) : Matrix (Fin (m + 1)) (Fin (m + 1)) K) with hM
  have hconj : (burauHomR t (m + 1) (x * y) : Matrix (Fin (m + 1)) (Fin (m + 1)) K) - 1 =
      P.val * (M - 1) * P⁻¹.val := by
    rw [hx, map_mul, map_mul, map_inv, Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one, Units.mul_inv]
  have hadj : (M - 1).adjugate = minorD M • Matrix.vecMulVec 1 fun j : Fin (m + 1) => (t : K) ^ j.val := by
    ext c r
    rw [hM, adjugate_burau, ← hM]
    simp [Matrix.vecMulVec_apply, mul_comm]
  have hdet : P⁻¹.val.adjugate * P.val.adjugate = 1 := by
    rw [← Matrix.adjugate_mul_distrib, Units.mul_inv, Matrix.adjugate_one]
  have hP1 : P⁻¹.val.adjugate = P⁻¹.val.det • P.val := by
    calc P⁻¹.val.adjugate = P⁻¹.val.adjugate * (P⁻¹.val * P.val) := by rw [Units.inv_mul, mul_one]
      _ = _ := by rw [← mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul]
  have hP2 : P.val.adjugate = P.val.det • P⁻¹.val := by
    calc P.val.adjugate = P.val.adjugate * (P.val * P⁻¹.val) := by rw [Units.mul_inv, mul_one]
      _ = _ := by rw [← mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul]
  have hdd : P⁻¹.val.det * P.val.det = 1 := by rw [← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
  rw [minorD_eq_adjugate, hconj, Matrix.adjugate_mul_distrib, Matrix.adjugate_mul_distrib, hadj, hP1, hP2]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.vecMulVec_mul, Matrix.mul_vecMulVec,
    Matrix.smul_mulVec, Matrix.smul_vecMulVec, Matrix.smul_apply, smul_eq_mul]
  have hv1 : P.val.mulVec 1 = 1 := burauHomR_mulVec_one t x
  have hv2 : Matrix.vecMul (fun j : Fin (m + 1) => (t : K) ^ j.val) P⁻¹.val = fun j : Fin (m + 1) => (t : K) ^ j.val := by
    have h := vecMul_burauHomR t x⁻¹
    rwa [map_inv] at h
  rw [hv1, hv2]
  simp only [Matrix.vecMulVec_apply, Pi.one_apply, Fin.val_zero, pow_zero, mul_one]
  linear_combination minorD M * hdd

/-- Changing a crossing changes `minorD` along a matrix of rank one. -/
private lemma minorD_skein (s : Kˣ) {m : ℕ} (u v : BraidGroup (m + 1)) (i : Fin (m + 1 - 1)) :
    let B := fun β => (burauHomR (s ^ 2)⁻¹ (m + 1) β : Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    (s : K) * minorD (B (u * sigma i * v)) = ((s⁻¹ : Kˣ) : K) * minorD (B (u * (sigma i)⁻¹ * v)) +
      ((s : K) - ((s⁻¹ : Kˣ) : K)) * minorD (B (u * v)) := by
  intro B
  set t : Kˣ := (s ^ 2)⁻¹ with ht
  set p : Fin m → K := fun r => (B u).mulVec (genCol t i) r.succ
  set q : Fin m → K := fun c => Matrix.vecMul (genRow K i) (B v) c.succ
  have hB : ∀ (c : K) (X : Matrix (Fin (m + 1)) (Fin (m + 1)) K), X = 1 + c • Matrix.vecMulVec (genCol t i) (genRow K i) →
      minorD (B u * X * B v) = ((B u * B v - 1).submatrix Fin.succ Fin.succ + c • Matrix.vecMulVec p q).det := by
    rintro c X rfl
    unfold minorD
    congr 1
    have : B u * (1 + c • Matrix.vecMulVec (genCol t i) (genRow K i)) * B v =
        B u * B v + c • Matrix.vecMulVec ((B u).mulVec (genCol t i)) (Matrix.vecMul (genRow K i) (B v)) := by
      rw [mul_add, add_mul, mul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    rw [this]
    ext r c'
    simp [Matrix.vecMulVec_apply, p, q]; ring
  have h1 : minorD (B (u * sigma i * v)) =
      ((B u * B v - 1).submatrix Fin.succ Fin.succ + (1 : K) • Matrix.vecMulVec p q).det := by
    have := hB 1 (burauGenMat t i) (by rw [one_smul]; exact burauGenMat_eq t i)
    rw [← this]; simp only [B, map_mul, Units.val_mul, burauHomR_sigma]; rfl
  have h2 : minorD (B (u * (sigma i)⁻¹ * v)) =
      ((B u * B v - 1).submatrix Fin.succ Fin.succ + ((t⁻¹ : Kˣ) : K) • Matrix.vecMulVec p q).det := by
    have := hB _ (burauGenInvMat t i) (burauGenInvMat_eq t i)
    rw [← this]; simp only [B, map_mul, map_inv, Units.val_mul, burauHomR_sigma]; rfl
  have h0 : minorD (B (u * v)) = ((B u * B v - 1).submatrix Fin.succ Fin.succ).det := by
    simp only [B, map_mul, Units.val_mul]; rfl
  rw [h0, h1, h2, det_add_smul_vecMulVec _ p q ((t⁻¹ : Kˣ) : K), one_smul]
  have hts : ((s⁻¹ : Kˣ) : K) * ((t⁻¹ : Kˣ) : K) = s := by
    rw [← Units.val_mul]; congr 1; rw [ht]; group
  linear_combination (-(((B u * B v - 1).submatrix Fin.succ Fin.succ + Matrix.vecMulVec p q).det -
    ((B u * B v - 1).submatrix Fin.succ Fin.succ).det)) * hts

/-- The block matrix `1 ⊕ M`. -/
private def blockOne {n : ℕ} (M : Matrix (Fin n) (Fin n) K) : Matrix (Fin (n + 1)) (Fin (n + 1)) K :=
  Matrix.of (Fin.cons (Fin.cons 1 0) fun i => Fin.cons 0 (M i))

/-- A braid that does not use the first strand has a Burau matrix of the form `1 ⊕ M`. -/
private lemma burau_shift (t : Kˣ) {m : ℕ} (w : List (Fin (m + 1 - 1))) :
    (burauHomR t (m + 1 + 1) (heckeGenWord (n := m + 1 + 1) sigma (w.map (β := Fin (m + 1 + 1 - 1)) shiftTLIdx)) :
      Matrix (Fin (m + 1 + 1)) (Fin (m + 1 + 1)) K) =
      blockOne (burauHomR t (m + 1) (heckeGenWord sigma w) : Matrix (Fin (m + 1)) (Fin (m + 1)) K) := by
  have hmul : ∀ A B : Matrix (Fin (m + 1)) (Fin (m + 1)) K, blockOne A * blockOne B = blockOne (A * B) := fun A B => by
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [blockOne, Matrix.mul_apply, Fin.sum_univ_succ]
  induction w with
  | nil =>
    simp only [List.map_nil, heckeGenWord_nil, map_one, Units.val_one]
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [blockOne, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]
  | cons i w ih =>
    simp only [List.map_cons, heckeGenWord_cons, map_mul, Units.val_mul, burauHomR_sigma]
    rw [ih, ← hmul]
    congr 1
    change burauGenMat (n := m + 1 + 1) t (shiftTLIdx i) = blockOne (burauGenMat t i)
    ext r c
    refine Fin.cases ?_ (fun r => ?_) r <;> refine Fin.cases ?_ (fun c => ?_) c <;>
      simp [blockOne, burauGenMat, shiftTLIdx, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

/-- `minorD` vanishes when the first strand is split off. -/
private lemma minorD_split (t : Kˣ) {m : ℕ} (β : BraidGroup (m + 1)) :
    minorD (blockOne (burauHomR t (m + 1) β : Matrix (Fin (m + 1)) (Fin (m + 1)) K)) = 0 := by
  have h1 : (blockOne (burauHomR t (m + 1) β : Matrix (Fin (m + 1)) (Fin (m + 1)) K) - 1).submatrix Fin.succ Fin.succ =
      (burauHomR t (m + 1) β : Matrix (Fin (m + 1)) (Fin (m + 1)) K) - 1 := by
    ext i j; simp [blockOne, Matrix.one_apply]
  have h2 : ((burauHomR t (m + 1) β : Matrix (Fin (m + 1)) (Fin (m + 1)) K) - 1).mulVec 1 = 0 := by
    rw [Matrix.sub_mulVec, burauHomR_mulVec_one, Matrix.one_mulVec, sub_self]
  unfold minorD
  rw [h1]
  have h3 := congrArg (((burauHomR t (m + 1) β : Matrix (Fin (m + 1)) (Fin (m + 1)) K) - 1).adjugate.mulVec) h2
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero] at h3
  simpa using congrFun h3 0

/-- `minorD` changes sign when a strand is added in front with the positive crossing `σ₁`. -/
private lemma minorD_stab (t : Kˣ) {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) K) :
    minorD (burauGenMat (n := m + 1 + 1) t ⟨0, Nat.succ_pos m⟩ * blockOne M) = -minorD M := by
  have hrow1 : ∀ j : Fin (m + 1), (burauGenMat (n := m + 1 + 1) t ⟨0, Nat.succ_pos m⟩ * blockOne M)
      (Fin.succ 0) j.succ = 0 := fun j => by
    rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · simp [blockOne]
    · intro k _ hk
      have : burauGenMat (n := m + 1 + 1) t ⟨0, Nat.succ_pos m⟩ (Fin.succ 0) k = 0 := by
        have hk0 : k.val ≠ 0 := fun h => hk (Fin.ext h)
        by_cases h1 : k.val = 1
        · simp [burauGenMat, h1]
        · have : ¬ (Fin.succ 0 : Fin (m + 1 + 1)) = k := fun h => h1 (by rw [← h]; rfl)
          simp only [burauGenMat, Fin.val_succ, Fin.val_zero]
          split_ifs <;> first | omega | simp_all
      rw [this, zero_mul]
    · simp
  have hrow2 : ∀ (i : Fin m) (j : Fin (m + 1)), (burauGenMat (n := m + 1 + 1) t ⟨0, Nat.succ_pos m⟩ * blockOne M)
      i.succ.succ j.succ = M i.succ j := fun i j => by
    rw [Matrix.mul_apply, Finset.sum_eq_single i.succ.succ]
    · simp [burauGenMat, blockOne]
    · intro k _ hk
      have : burauGenMat (n := m + 1 + 1) t ⟨0, Nat.succ_pos m⟩ i.succ.succ k = 0 := by
        simp [burauGenMat, hk.symm]
      rw [this, zero_mul]
    · simp
  unfold minorD
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Finset.sum_eq_zero]
  · have h1 : ((burauGenMat (n := m + 1 + 1) t ⟨0, Nat.succ_pos m⟩ * blockOne M - 1).submatrix Fin.succ Fin.succ).submatrix
        Fin.succ (Fin.succAbove 0) = (M - 1).submatrix Fin.succ Fin.succ := by
      ext i j
      simp only [Matrix.submatrix_apply, Matrix.sub_apply, Fin.succAbove_zero, hrow2]
      simp [Matrix.one_apply]
    rw [h1]
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, hrow1]
    simp
  · intro j _
    simp only [Matrix.submatrix_apply, Matrix.sub_apply, hrow1, Matrix.one_apply,
      show (Fin.succ (0 : Fin (m + 1)) = j.succ.succ) = False from eq_false fun h => absurd (congrArg Fin.val h) (by simp)]
    simp

/-- The minor `minorD`, normalised so that it does not change under stabilization. -/
private noncomputable def burauTr (s : Kˣ) (m : ℕ) (β : BraidGroup (m + 1)) : K :=
  (((-s⁻¹) ^ m * s ^ (Multiplicative.toAdd (expSumHom (m + 1) β)) : Kˣ) : K) *
    minorD (burauHomR (s ^ 2)⁻¹ (m + 1) β : Matrix (Fin (m + 1)) (Fin (m + 1)) K)

/-- The normalised minor is the Ocneanu trace at `a = 1`, `z = s - s⁻¹`. -/
private lemma eval_ocneanuTrace_eq_burauTr (s : Kˣ) (E : HomflyRing →+* K)
    (ha : E (LaurentPolynomial.C (LaurentPolynomial.T 1)) = 1)
    (ha' : E (LaurentPolynomial.C (LaurentPolynomial.T (-1))) = 1)
    (hz : E (LaurentPolynomial.T 1) = (s : K) - ((s⁻¹ : Kˣ) : K)) (m : ℕ) (w : BraidWord (m + 1)) :
    E (ocneanuTrace (m + 1) (heckeWord (fun π => if π = 1 then 1 else 0) w)) = burauTr s m (braidOf w) := by
  refine eval_ocneanuTrace E ha ha' (burauTr s) ?_ ?_ ?_ ?_ ?_ m w
  · intro m u v i
    have h := minorD_skein s u v i
    simp only at h
    unfold burauTr
    rw [hz]
    simp only [map_mul, map_inv, expSumHom_sigma, toAdd_mul, toAdd_inv, toAdd_ofAdd]
    set e := Multiplicative.toAdd (expSumHom (m + 1) u)
    set e' := Multiplicative.toAdd (expSumHom (m + 1) v)
    have h1 : s ^ (e + 1 + e') = s ^ (e + e') * s := by rw [← zpow_add_one]; congr 1; ring
    have h2 : s ^ (e + -1 + e') = s ^ (e + e') * s⁻¹ := by rw [← zpow_sub_one]; congr 1; ring
    rw [h1, h2]
    simp only [Units.val_mul, map_mul, map_inv] at h ⊢
    linear_combination (((-s⁻¹) ^ m : Kˣ) : K) * ((s ^ (e + e') : Kˣ) : K) * h
  · intro m x y
    unfold burauTr
    rw [minorD_mul_comm, map_mul (expSumHom (m + 1)), map_mul (expSumHom (m + 1)), mul_comm (expSumHom (m + 1) x)]
  · simp [burauTr, minorD]
  · intro m w
    unfold burauTr
    rw [burau_shift, minorD_split, mul_zero]
  · intro m w
    have he : expSumHom (m + 1 + 1) (heckeGenWord (n := m + 1 + 1) sigma (w.map (β := Fin (m + 1 + 1 - 1)) shiftTLIdx)) =
        expSumHom (m + 1) (heckeGenWord sigma w) := by
      induction w with
      | nil => rw [List.map_nil, heckeGenWord_nil, heckeGenWord_nil, map_one, map_one]
      | cons i w ih => simp only [List.map_cons, heckeGenWord_cons, map_mul, ih, expSumHom_sigma]
    unfold burauTr
    rw [map_mul (expSumHom (m + 1 + 1)), map_mul (burauHomR _ (m + 1 + 1)), he, Units.val_mul (burauHomR _ (m + 1 + 1) _),
      burau_shift, burauHomR_sigma]
    have hst := minorD_stab ((s ^ 2)⁻¹) (burauHomR (s ^ 2)⁻¹ (m + 1) (heckeGenWord sigma w) :
      Matrix (Fin (m + 1)) (Fin (m + 1)) K)
    refine (congrArg _ hst).trans ?_
    simp only [expSumHom_sigma, toAdd_mul, toAdd_ofAdd]
    rw [mul_neg, ← neg_mul]
    congr 1
    rw [← Units.val_neg]
    congr 1
    rw [pow_succ, zpow_add, zpow_one]
    simp [mul_assoc, mul_left_comm]

end trace

/-! ## 4. The Alexander ideal -/

/-- `P = ∑ pₖ zᵏ` for a HOMFLY polynomial. -/
private lemma homfly_eq_sum (P : HomflyRing) :
    P = P.coeff.sum fun k p => LaurentPolynomial.C p * LaurentPolynomial.T k := by
  induction P using LaurentPolynomial.induction_on' with
  | C_mul_T k c =>
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp),
      ← LaurentPolynomial.single_eq_C_mul_T]
  | add f g hf hg =>
    rw [AddMonoidAlgebra.coeff_add, Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by rw [map_add, add_mul]),
      ← hf, ← hg]

/-- The Alexander polynomial of the closure is a unit times the minor of `Ψ(w) - 1` without the first row and the first
column. -/
private lemma alexander_eq_minorD {m : ℕ} (w : BraidWord (m + 1)) (hCyc : IsSingleCycle (wordPerm w)) :
    ∃ u : (LaurentPolynomial ℤ)ˣ, alexanderOfHOMFLY (homflyBraid w) = u * minorD (burauWordMat w) := by
  let ι : LaurentPolynomial ℤ →+* FractionRing (LaurentPolynomial ℤ) := algebraMap _ _
  have hι : Function.Injective ι := IsFractionRing.injective _ _
  let s : (FractionRing (LaurentPolynomial ℤ))ˣ := Units.map ι.toMonoidHom laurentTUnit
  have hsk : ∀ k : ℤ, ((s ^ k : (FractionRing (LaurentPolynomial ℤ))ˣ) : FractionRing (LaurentPolynomial ℤ)) =
      ι (LaurentPolynomial.T k) := fun k => by
    have h1 : ∀ k : ℕ, ((laurentTUnit ^ k : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = LaurentPolynomial.T k :=
      fun k => by rw [Units.val_pow_eq_pow_val]; simp [laurentTUnit, LaurentPolynomial.T_pow]
    have h2 : ((laurentTUnit ^ k : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = LaurentPolynomial.T k := by
      obtain ⟨j, rfl | rfl⟩ := k.eq_nat_or_neg
      · rw [zpow_natCast, h1]
      · rw [zpow_neg, zpow_natCast]
        refine (Units.inv_eq_of_mul_eq_one_right ?_)
        rw [h1, ← LaurentPolynomial.T_add]; simp
    rw [← h2, ← map_zpow]; rfl
  -- the substitution `t ↦ s⁻²`
  let f : ℤ →+ ℤ := ⟨⟨fun k => -2 * k, by simp⟩, fun a b => by ring⟩
  let χ : LaurentPolynomial ℤ →+* LaurentPolynomial ℤ := AddMonoidAlgebra.mapDomainRingHom ℤ f
  have hχT : ∀ k : ℤ, χ (LaurentPolynomial.T k) = LaurentPolynomial.T (-2 * k) := fun k =>
    AddMonoidAlgebra.mapDomain_single
  have hχ : Function.Injective χ :=
    AddMonoidAlgebra.mapDomain_injective fun a b h => by have : -2 * a = -2 * b := h; omega
  let ψ := ι.comp χ
  have hψ : Function.Injective ψ := hι.comp hχ
  have hψT : ∀ k : ℤ, ψ (LaurentPolynomial.T k) = ((s ^ (-2 * k) : (FractionRing (LaurentPolynomial ℤ))ˣ) : FractionRing (LaurentPolynomial ℤ)) :=
    fun k => by rw [hsk, ← hχT]; rfl
  have hz : (s : FractionRing (LaurentPolynomial ℤ)) - ((s⁻¹ : (FractionRing (LaurentPolynomial ℤ))ˣ) : FractionRing (LaurentPolynomial ℤ)) ≠ 0 := by
    have h1 := hsk 1
    have h2 := hsk (-1)
    rw [zpow_one] at h1
    rw [zpow_neg_one] at h2
    rw [h1, h2, ← map_sub, Ne, map_eq_zero_iff ι hι, sub_eq_zero]
    intro h
    have := congrArg (fun p : LaurentPolynomial ℤ => p.coeff 1) h
    simp [LaurentPolynomial.T_apply] at this
  -- evaluation of HOMFLY polynomials at `a = 1`, `z = s - s⁻¹`
  let E : HomflyRing →+* FractionRing (LaurentPolynomial ℤ) :=
    LaurentPolynomial.eval₂ ((Int.castRingHom _).comp (laurentEvalUnit 1)) (Units.mk0 _ hz)
  have hEC : ∀ p, E (LaurentPolynomial.C p) = ((laurentEvalUnit 1 p : ℤ) : FractionRing (LaurentPolynomial ℤ)) :=
    fun p => LaurentPolynomial.eval₂_C _ _ _
  have hET : ∀ k : ℤ, E (LaurentPolynomial.T k) = ((s : FractionRing (LaurentPolynomial ℤ)) - ((s⁻¹ : (FractionRing (LaurentPolynomial ℤ))ˣ) : FractionRing (LaurentPolynomial ℤ))) ^ k :=
    fun k => by
      refine (LaurentPolynomial.eval₂_T _ _ _).trans ?_
      rw [Units.val_zpow_eq_zpow_val]; rfl
  have hEa : ∀ k : ℤ, E (LaurentPolynomial.C (LaurentPolynomial.T k)) = 1 := fun k => by
    rw [hEC]; simp [laurentEvalUnit, LaurentPolynomial.eval₂_T]
  have hE : E (homflyBraid w) = burauTr s m (braidOf w) := by
    unfold homflyBraid
    rw [map_mul, hEa, one_mul]
    exact eval_ocneanuTrace_eq_burauTr s E (hEa 1) (hEa (-1)) (by rw [hET, zpow_one]) m w
  have hzSq : ψ (LaurentPolynomial.T 1 - 2 + LaurentPolynomial.T (-1)) =
      ((s : FractionRing (LaurentPolynomial ℤ)) - ((s⁻¹ : (FractionRing (LaurentPolynomial ℤ))ˣ) : FractionRing (LaurentPolynomial ℤ))) ^ 2 := by
    have h2 : ((s ^ (2 : ℤ) : (FractionRing (LaurentPolynomial ℤ))ˣ) : FractionRing (LaurentPolynomial ℤ)) = (s : FractionRing (LaurentPolynomial ℤ)) ^ 2 := by
      rw [← Units.val_pow_eq_pow_val]; rfl
    have h3 : ((s ^ (-2 : ℤ) : (FractionRing (LaurentPolynomial ℤ))ˣ) : FractionRing (LaurentPolynomial ℤ)) =
        ((s⁻¹ : (FractionRing (LaurentPolynomial ℤ))ˣ) : FractionRing (LaurentPolynomial ℤ)) ^ 2 := by
      rw [← Units.val_pow_eq_pow_val, inv_pow, zpow_neg]; rfl
    rw [map_add, map_sub, hψT, hψT, map_ofNat, show (-2 * 1 : ℤ) = -2 by norm_num, show (-2 * -1 : ℤ) = 2 by norm_num, h2, h3]
    linear_combination 2 * s.mul_inv
  have hΔ : ψ (alexanderOfHOMFLY (homflyBraid w)) = E (homflyBraid w) := by
    conv_rhs => rw [homfly_eq_sum (homflyBraid w)]
    unfold alexanderOfHOMFLY
    rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hsupp := homflyBraid_z_support (Nat.succ_pos m) hCyc k (Finsupp.mem_support_iff.mp hk)
    simp only [hsupp, and_self, ↓reduceIte]
    rw [map_zsmul, map_pow, hzSq, map_mul, hEC, hET, laurentEvalUnit_one_eq_sum, zsmul_eq_mul]
    congr 1
    have hk2 : k = 2 * ((k / 2).toNat : ℤ) := by omega
    conv_rhs => rw [hk2, zpow_mul, zpow_natCast]
    rfl
  -- the minor over `ℤ[t, t⁻¹]`
  have hD : minorD (burauHomR (s ^ 2)⁻¹ (m + 1) (braidOf w) : Matrix (Fin (m + 1)) (Fin (m + 1)) (FractionRing (LaurentPolynomial ℤ))) =
      ψ (minorD (burauWordMat w)) := by
    have ht : Units.map ψ.toMonoidHom laurentTUnit = (s ^ 2)⁻¹ := by
      apply Units.ext
      refine (hψT 1).trans ?_
      congr 1
    rw [← ht, ← burauHomR_map ψ laurentTUnit, ← burauHom_braidOf w]
    unfold minorD
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp [Matrix.one_apply, burauHom, apply_ite ψ]
  have hpar := wordExpSum_add_mod_two (Nat.succ_pos m) hCyc
  obtain ⟨k, hk⟩ : ∃ k : ℤ, wordExpSum w - m = -2 * k := ⟨-((wordExpSum w - m) / 2), by push_cast at hpar; omega⟩
  refine ⟨(-1) ^ m * laurentTUnit ^ k, hψ ?_⟩
  rw [hΔ, hE, burauTr, hD, map_mul]
  congr 1
  rw [expSumHom_braidOf, toAdd_ofAdd]
  have hu : Units.map ψ.toMonoidHom ((-1) ^ m * laurentTUnit ^ k) = (-s⁻¹) ^ m * s ^ wordExpSum w := by
    have ht : Units.map ψ.toMonoidHom laurentTUnit = s ^ (-2 : ℤ) := by
      apply Units.ext
      refine (hψT 1).trans ?_
      congr 1
    have hneg : Units.map ψ.toMonoidHom (-1) = -1 := by apply Units.ext; simp
    rw [map_mul, map_pow, map_zpow, ht, hneg, ← zpow_mul, ← hk, neg_pow s⁻¹, mul_assoc, inv_pow, ← zpow_natCast s m,
      ← zpow_neg, ← zpow_add]
    congr 2; ring
  exact (congrArg Units.val hu).symm

/-- For a braid word `w` on `m + 2` strands that closes to a knot, the minors of size `m + 1` of `Ψ(w) - 1`, with `Ψ` the
unreduced Burau representation, generate the ideal of the Alexander polynomial of the closure. -/
theorem burau_minors_span_eq {m : ℕ} (w : BraidWord (m + 2)) (hCyc : IsSingleCycle (wordPerm w)) :
    Ideal.span {d : LaurentPolynomial ℤ | ∃ r c : Fin (m + 2), d = ((burauWordMat w - 1).submatrix r.succAbove c.succAbove).det} =
      Ideal.span {alexanderOfHOMFLY (homflyBraid w)} := by
  obtain ⟨u, hu⟩ := alexander_eq_minorD (m := m + 1) w hCyc
  have hspan : Ideal.span {alexanderOfHOMFLY (homflyBraid w)} = Ideal.span {minorD (burauWordMat w)} := by
    rw [hu, mul_comm]; exact Ideal.span_singleton_mul_right_unit u.isUnit _
  rw [hspan]
  refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono ?_)
  · rintro d ⟨r, c, rfl⟩
    have h1 := adjugate_burau laurentTUnit (m := m + 1) (braidOf w) c r
    rw [show burauHomR laurentTUnit (m + 1 + 1) = burauHom (m + 2) from rfl, burauHom_braidOf,
      Matrix.adjugate_fin_succ_eq_det_submatrix] at h1
    have h2 : ((-1 : LaurentPolynomial ℤ) ^ (r + c : ℕ)) * (-1) ^ (r + c : ℕ) = 1 := by
      rw [← mul_pow]; simp
    refine Ideal.mem_span_singleton'.mpr ⟨(-1) ^ (r + c : ℕ) * (laurentTUnit : LaurentPolynomial ℤ) ^ r.val, ?_⟩
    rw [mul_assoc, ← h1, ← mul_assoc, h2, one_mul]
  · rintro d rfl
    exact ⟨0, 0, by simp [minorD, Fin.succAbove_zero]⟩

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid
