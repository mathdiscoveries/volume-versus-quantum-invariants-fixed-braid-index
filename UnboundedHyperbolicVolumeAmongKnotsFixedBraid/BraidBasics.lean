/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# Braid group homomorphisms, the Burau representation, and special braids

Facts on the presented braid group `BraidGroup n`:
* the exponent sum `expSumHom`, the strand permutation `braidPermHom`, and the unreduced Burau
  homomorphism `burauHomR t n` over a commutative ring at a unit `t`;
* for `n ≥ 3`, no power `σ₁^m` with `m ≥ 1` is central, and neither the pure braid group nor the group
  of braids of exponent sum `0` lies in the centre; for `n ≥ 4`, the braid `Δ₃⁴` on the first three
  strands is not central;
* for `n ≥ 3`, given `BraidGroupCenter`, the kernel of the Burau representation meets the centre only in
  `1`, and a word with fewer than `m` negative letters, times `Δ^{2m}`, equals `Δ²` times a positive word.
-/

@[expose] public section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid

open scoped Classical LaurentPolynomial

/-! ## 1. Braid word operations, exponent sum, and strand permutation -/

/-- Formal inverse of a braid word `w`. -/
def invWord {n : ℕ} (w : BraidWord n) : BraidWord n :=
  w.reverse.map fun x => (x.1, !x.2)

/-- Repetition of a braid word `k` times. -/
def repeatWord {n : ℕ} (w : BraidWord n) : ℕ → BraidWord n
  | 0 => []
  | k + 1 => w ++ repeatWord w k

lemma braidOf_nil {n : ℕ} : braidOf ([] : BraidWord n) = 1 := rfl

lemma braidOf_cons {n : ℕ} (x : Fin (n - 1) × Bool) (w : BraidWord n) :
    braidOf (x :: w) = (if x.2 then sigma x.1 else (sigma x.1)⁻¹) * braidOf w := rfl

lemma braidOf_append {n : ℕ} (w₁ w₂ : BraidWord n) :
    braidOf (w₁ ++ w₂) = braidOf w₁ * braidOf w₂ := by
  simp [braidOf]

lemma braidOf_invWord {n : ℕ} (w : BraidWord n) :
    braidOf (invWord w) = (braidOf w)⁻¹ := by
  induction w with
  | nil => simp [invWord, braidOf]
  | cons x xs ih =>
    simp only [invWord, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      braidOf_append] at ih ⊢
    rw [ih]
    have hcons : braidOf (x :: xs) = (if x.2 then sigma x.1 else (sigma x.1)⁻¹) * braidOf xs := rfl
    rw [hcons, mul_inv_rev]
    congr 1
    rcases x with ⟨i, b⟩
    cases b <;> simp [braidOf]

lemma braidOf_repeatWord {n : ℕ} (w : BraidWord n) (k : ℕ) :
    braidOf (repeatWord w k) = (braidOf w) ^ k := by
  induction k with
  | zero => simp [repeatWord, braidOf]
  | succ k ih => rw [repeatWord, braidOf_append, ih, pow_succ']

lemma repeatWord_length {n : ℕ} (w : BraidWord n) (k : ℕ) :
    (repeatWord w k).length = k * w.length := by
  induction k with
  | zero => simp [repeatWord]
  | succ k ih => simp [repeatWord, ih, Nat.succ_mul, Nat.add_comm]

lemma braidOf_surjective (n : ℕ) : Function.Surjective (braidOf (n := n)) := by
  intro β
  induction β using QuotientGroup.induction_on with
  | H g =>
    induction g using FreeGroup.induction_on with
    | one => exact ⟨[], rfl⟩
    | of i => exact ⟨[(i, true)], by simp [braidOf, sigma]; rfl⟩
    | inv_of i => exact ⟨[(i, false)], by simp [braidOf, sigma]; rfl⟩
    | mul x y ihx ihy =>
      rcases ihx with ⟨wx, hwx⟩
      rcases ihy with ⟨wy, hwy⟩
      refine ⟨wx ++ wy, ?_⟩
      rw [braidOf_append, hwx, hwy]
      rfl

lemma wordExpSum_nil {n : ℕ} : wordExpSum ([] : BraidWord n) = 0 := rfl

lemma wordExpSum_append {n : ℕ} (w₁ w₂ : BraidWord n) :
    wordExpSum (w₁ ++ w₂) = wordExpSum w₁ + wordExpSum w₂ := by
  simp [wordExpSum]

lemma wordExpSum_invWord {n : ℕ} (w : BraidWord n) :
    wordExpSum (invWord w) = -wordExpSum w := by
  induction w with
  | nil => simp [invWord, wordExpSum]
  | cons x xs ih =>
    simp only [invWord, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      wordExpSum_append] at ih ⊢
    rw [ih]
    rcases x with ⟨i, b⟩
    cases b <;> simp [wordExpSum]

lemma wordPerm_nil {n : ℕ} : wordPerm ([] : BraidWord n) = 1 := rfl

lemma wordPerm_append {n : ℕ} (w₁ w₂ : BraidWord n) :
    wordPerm (w₁ ++ w₂) = wordPerm w₁ * wordPerm w₂ := by
  simp [wordPerm]

lemma wordLength_le_of_word {n : ℕ} {β : BraidGroup n} (w : BraidWord n) (hw : braidOf w = β) :
    wordLength β ≤ w.length :=
  Nat.sInf_le ⟨w, hw, rfl⟩

lemma wordLength_one_eq_zero (n : ℕ) : wordLength (1 : BraidGroup n) = 0 :=
  Nat.eq_zero_of_le_zero (wordLength_le_of_word [] rfl)

lemma sigma_braid_rel {n : ℕ} (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    (sigma i : BraidGroup n) * sigma j * sigma i = sigma j * sigma i * sigma j := by
  have hmem : FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹ ∈ braidRels n :=
    Or.inl ⟨i, j, h, rfl⟩
  have h1 : PresentedGroup.mk (braidRels n) _ = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)
  simp only [map_mul, map_inv] at h1
  exact mul_inv_eq_one.mp h1

lemma sigma_comm_rel {n : ℕ} (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    (sigma i : BraidGroup n) * sigma j = sigma j * sigma i := by
  have hmem : FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹ ∈ braidRels n :=
    Or.inr ⟨i, j, h, rfl⟩
  have h1 : PresentedGroup.mk (braidRels n) _ = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hmem)
  simp only [map_mul, map_inv] at h1
  exact mul_inv_eq_one.mp h1

/-- Exponent-sum homomorphism `e : Bₙ → Multiplicative ℤ`. -/
noncomputable def expSumHom (n : ℕ) : BraidGroup n →* Multiplicative ℤ :=
  PresentedGroup.toGroup (f := fun _ : Fin (n - 1) => Multiplicative.ofAdd (1 : ℤ)) (by
    intro r hr
    rcases hr with ⟨i, j, _, rfl⟩ | ⟨i, j, _, rfl⟩ <;> simp)

@[simp]
lemma expSumHom_sigma {n : ℕ} (i : Fin (n - 1)) :
    expSumHom n (sigma i) = Multiplicative.ofAdd (1 : ℤ) := by
  simp [expSumHom, sigma]

lemma expSumHom_braidOf {n : ℕ} (w : BraidWord n) :
    expSumHom n (braidOf w) = Multiplicative.ofAdd (wordExpSum w) := by
  induction w with
  | nil => simp [braidOf, wordExpSum]
  | cons x xs ih =>
    rcases x with ⟨i, b⟩
    cases b
    · simp only [braidOf_cons, Bool.false_eq_true, ↓reduceIte, map_mul, map_inv, expSumHom_sigma, ih]
      simp [wordExpSum, ofAdd_add]
    · simp only [braidOf_cons, ↓reduceIte, map_mul, expSumHom_sigma, ih]
      simp [wordExpSum, ofAdd_add]

lemma hasExpSum_iff {n : ℕ} (β : BraidGroup n) (z : ℤ) :
    HasExpSum β z ↔ expSumHom n β = Multiplicative.ofAdd z := by
  constructor
  · rintro ⟨w, rfl, rfl⟩; exact expSumHom_braidOf w
  · intro h
    rcases braidOf_surjective n β with ⟨w, rfl⟩
    refine ⟨w, rfl, ?_⟩
    rw [expSumHom_braidOf] at h
    exact Multiplicative.ofAdd.injective h

lemma expSumHom_fullTwist (n : ℕ) :
    expSumHom n (fullTwist n) = Multiplicative.ofAdd ((n : ℤ) * (n - 1 : ℕ)) := by
  unfold fullTwist
  rw [map_pow, map_list_prod]
  have hlen : ((List.finRange (n - 1)).map (fun i => expSumHom n (sigma i))).prod =
      Multiplicative.ofAdd ((n - 1 : ℕ) : ℤ) := by
    have h1 : (List.finRange (n - 1)).map (fun i => expSumHom n (sigma i)) =
        List.replicate (n - 1) (Multiplicative.ofAdd (1 : ℤ)) := by
      refine List.ext_getElem (by simp) (fun i hi _ => ?_)
      simp [expSumHom_sigma]
    rw [h1, List.prod_replicate, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
  rw [List.map_map]
  change ((List.finRange (n - 1)).map (fun i => expSumHom n (sigma i))).prod ^ n = _
  rw [hlen, ← ofAdd_nsmul, nsmul_eq_mul]

lemma adjSwap_braid {n : ℕ} (i j : Fin (n - 1)) (h : i.val + 1 = j.val) :
    adjSwap i * adjSwap j * adjSwap i = adjSwap j * adjSwap i * adjSwap j := by
  let a : Fin n := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
  let b : Fin n := ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
  let c : Fin n := ⟨j.val + 1, Nat.succ_lt_of_lt_pred j.isLt⟩
  have hjb : (⟨j.val, Nat.lt_of_lt_pred j.isLt⟩ : Fin n) = b := Fin.ext h.symm
  have hab : a ≠ b := fun e => by have := congrArg Fin.val e; dsimp [a, b] at this; omega
  have hbc : b ≠ c := fun e => by have := congrArg Fin.val e; dsimp [b, c] at this; omega
  have hac : a ≠ c := fun e => by have := congrArg Fin.val e; dsimp [a, c] at this; omega
  have hsi : adjSwap i = Equiv.swap a b := rfl
  have hsj : adjSwap j = Equiv.swap b c := by simp only [adjSwap, hjb]; rfl
  rw [hsi, hsj]
  ext k
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hka : k = a
  · subst hka; simp [hab, hac, hbc.symm, hac.symm, Equiv.swap_apply_of_ne_of_ne]
  · by_cases hkb : k = b
    · subst hkb; simp [hab, hac, hbc.symm, hac.symm, Equiv.swap_apply_of_ne_of_ne]
    · by_cases hkc : k = c
      · subst hkc; simp [hab, hac, hbc.symm, hac.symm, Equiv.swap_apply_of_ne_of_ne]
      · simp [hka, hkb, hkc, Equiv.swap_apply_of_ne_of_ne]

lemma adjSwap_comm {n : ℕ} (i j : Fin (n - 1)) (h : i.val + 2 ≤ j.val) :
    adjSwap i * adjSwap j = adjSwap j * adjSwap i := by
  let a : Fin n := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
  let b : Fin n := ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
  let c : Fin n := ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩
  let d : Fin n := ⟨j.val + 1, Nat.succ_lt_of_lt_pred j.isLt⟩
  have hac : a ≠ c := fun e => by have := congrArg Fin.val e; dsimp [a, c] at this; omega
  have had : a ≠ d := fun e => by have := congrArg Fin.val e; dsimp [a, d] at this; omega
  have hbc : b ≠ c := fun e => by have := congrArg Fin.val e; dsimp [b, c] at this; omega
  have hbd : b ≠ d := fun e => by have := congrArg Fin.val e; dsimp [b, d] at this; omega
  change Equiv.swap a b * Equiv.swap c d = Equiv.swap c d * Equiv.swap a b
  ext k
  simp only [Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases hka : k = a
  · subst hka; simp [hac, had, hbc, hbd, Equiv.swap_apply_of_ne_of_ne]
  · by_cases hkb : k = b
    · subst hkb; simp [hac, had, hbc, hbd, Equiv.swap_apply_of_ne_of_ne]
    · by_cases hkc : k = c
      · subst hkc; simp [hac.symm, had.symm, hbc.symm, hbd.symm, Equiv.swap_apply_of_ne_of_ne]
      · by_cases hkd : k = d
        · subst hkd; simp [hac.symm, had.symm, hbc.symm, hbd.symm, Equiv.swap_apply_of_ne_of_ne]
        · simp [hka, hkb, hkc, hkd, Equiv.swap_apply_of_ne_of_ne]

/-- Strand-permutation homomorphism `Bₙ → Sₙ`. -/
noncomputable def braidPermHom (n : ℕ) : BraidGroup n →* Equiv.Perm (Fin n) :=
  PresentedGroup.toGroup (f := fun i : Fin (n - 1) => adjSwap i) (by
    intro r hr
    rcases hr with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
    · simp [adjSwap_braid i j hij]
    · simp [adjSwap_comm i j hij])

@[simp]
lemma braidPermHom_sigma {n : ℕ} (i : Fin (n - 1)) :
    braidPermHom n (sigma i) = adjSwap i := by
  simp [braidPermHom, sigma]

lemma braidPermHom_braidOf {n : ℕ} (w : BraidWord n) :
    braidPermHom n (braidOf w) = wordPerm w := by
  induction w with
  | nil => simp [braidOf, wordPerm]
  | cons x xs ih =>
    rcases x with ⟨i, b⟩
    cases b
    · simp only [braidOf_cons, Bool.false_eq_true, ↓reduceIte, map_mul, map_inv, braidPermHom_sigma, ih]
      change (adjSwap i)⁻¹ * wordPerm xs = adjSwap i * wordPerm xs
      exact congrArg (· * wordPerm xs) (Equiv.swap_inv _ _)
    · simp only [braidOf_cons, ↓reduceIte, map_mul, braidPermHom_sigma, ih]
      rfl

lemma isPureBraid_iff {n : ℕ} (β : BraidGroup n) :
    IsPureBraid β ↔ β ∈ (braidPermHom n).ker := by
  constructor
  · rintro ⟨w, rfl, hw⟩
    rw [MonoidHom.mem_ker, braidPermHom_braidOf, hw]
  · intro h
    rcases braidOf_surjective n β with ⟨w, rfl⟩
    rw [MonoidHom.mem_ker, braidPermHom_braidOf] at h
    exact ⟨w, rfl, h⟩

/-- Pure braid subgroup `Pₙ = ker (braidPermHom n)` of `Bₙ`. -/
noncomputable def pureBraidSubgroup (n : ℕ) : Subgroup (BraidGroup n) :=
  (braidPermHom n).ker

/-- Zero-exponent-sum subgroup `ker (expSumHom n)` of `Bₙ`. -/
noncomputable def zeroExpSubgroup (n : ℕ) : Subgroup (BraidGroup n) :=
  (expSumHom n).ker

/-! ## 2. Unreduced Burau representation as a group homomorphism -/

/-- Unreduced Burau matrix of a positive generator over any commutative ring `R` at a unit `t : Rˣ`. -/
def burauGenMat {R : Type*} [CommRing R] (t : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    Matrix (Fin n) (Fin n) R := fun r c =>
  if r.val = i.val ∧ c.val = i.val then 1 - (t : R)
  else if r.val = i.val ∧ c.val = i.val + 1 then (t : R)
  else if r.val = i.val + 1 ∧ c.val = i.val then 1
  else if r.val = i.val + 1 ∧ c.val = i.val + 1 then 0
  else if r = c then 1 else 0

/-- Inverse unreduced Burau matrix of a generator over `R` at `t : Rˣ`. -/
def burauGenInvMat {R : Type*} [CommRing R] (t : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    Matrix (Fin n) (Fin n) R := fun r c =>
  if r.val = i.val ∧ c.val = i.val then 0
  else if r.val = i.val ∧ c.val = i.val + 1 then 1
  else if r.val = i.val + 1 ∧ c.val = i.val then ((t⁻¹ : Rˣ) : R)
  else if r.val = i.val + 1 ∧ c.val = i.val + 1 then 1 - ((t⁻¹ : Rˣ) : R)
  else if r = c then 1 else 0

private lemma burauGenMat_mulVec {R : Type*} [CommRing R] (t : Rˣ) {n : ℕ} (i : Fin (n - 1))
    (v : Fin n → R) (r : Fin n) :
    (burauGenMat t i).mulVec v r =
      if r.val = i.val then (1 - (t : R)) * v ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ +
        (t : R) * v ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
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
      simp [burauGenMat, hra, a, b, hba]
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

private lemma burauGenInvMat_mulVec {R : Type*} [CommRing R] (t : Rˣ) {n : ℕ} (i : Fin (n - 1))
    (v : Fin n → R) (r : Fin n) :
    (burauGenInvMat t i).mulVec v r =
      if r.val = i.val then v ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
      else if r.val = i.val + 1 then ((t⁻¹ : Rˣ) : R) * v ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ +
        (1 - ((t⁻¹ : Rˣ) : R)) * v ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
      else v r := by
  let a : Fin n := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
  let b : Fin n := ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
  have hab : a ≠ b := fun e => by have := congrArg Fin.val e; dsimp [a, b] at this; omega
  rw [Matrix.mulVec, dotProduct]
  by_cases hra : r.val = i.val
  · simp only [hra, ↓reduceIte]
    rw [Finset.sum_eq_single b]
    · simp [burauGenInvMat, hra, b]
    · intro k _ hkb
      have hkb' : k.val ≠ i.val + 1 := fun h => hkb (Fin.ext h)
      by_cases hka : k.val = i.val
      · simp [burauGenInvMat, hra, hka, hkb']
      · have hrk : r ≠ k := fun h => hka (h ▸ hra)
        simp [burauGenInvMat, hra, hka, hkb', hrk]
    · intro h; exact False.elim (h (Finset.mem_univ b))
  · by_cases hrb : r.val = i.val + 1
    · simp only [hra, hrb, ↓reduceIte]
      rw [← Finset.sum_subset (Finset.subset_univ ({a, b} : Finset (Fin n)))]
      · rw [Finset.sum_pair hab]
        simp [burauGenInvMat, hra, hrb, a, b]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have hka : k.val ≠ i.val := fun h => hk.1 (Fin.ext h)
        have hkb : k.val ≠ i.val + 1 := fun h => hk.2 (Fin.ext h)
        have hrk : r ≠ k := fun h => hkb (h ▸ hrb)
        simp [burauGenInvMat, hra, hrb, hka, hkb, hrk]
    · simp only [hra, hrb, ↓reduceIte]
      rw [Finset.sum_eq_single r]
      · simp [burauGenInvMat, hra, hrb]
      · intro k _ hkr
        simp [burauGenInvMat, hra, hrb, hkr.symm]
      · intro h; exact False.elim (h (Finset.mem_univ r))

private lemma matrix_ext_of_mulVec {R : Type*} [CommRing R] {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) R} (h : ∀ v : Fin n → R, A.mulVec v = B.mulVec v) :
    A = B := by
  ext r c
  have := congrFun (h (Pi.single c 1)) r
  simpa [Matrix.mulVec_single_one] using this

lemma burauGenMat_mul_inv {R : Type*} [CommRing R] (t : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    burauGenMat t i * burauGenInvMat t i = 1 := by
  apply matrix_ext_of_mulVec
  intro v; funext r
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, burauGenMat_mulVec]
  by_cases hra : r.val = i.val
  · simp only [hra, ↓reduceIte, burauGenInvMat_mulVec]
    have hne : i.val + 1 ≠ i.val := by omega
    simp only [hne, ↓reduceIte]
    have hreq : ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ = r := Fin.ext hra.symm
    rw [hreq]
    have ht : (t : R) * ((t⁻¹ : Rˣ) : R) = 1 := t.mul_inv
    linear_combination v r * ht - v ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ * ht
  · by_cases hrb : r.val = i.val + 1
    · have hne : i.val + 1 ≠ i.val := by omega
      simp only [hrb, hne, ↓reduceIte, burauGenInvMat_mulVec]
      exact congrArg v (Fin.ext hrb.symm : (⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ : Fin n) = r)
    · simp only [hra, hrb, ↓reduceIte, burauGenInvMat_mulVec]

lemma burauGenInvMat_mul {R : Type*} [CommRing R] (t : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    burauGenInvMat t i * burauGenMat t i = 1 := by
  apply matrix_ext_of_mulVec
  intro v; funext r
  rw [← Matrix.mulVec_mulVec, Matrix.one_mulVec, burauGenInvMat_mulVec]
  by_cases hra : r.val = i.val
  · simp only [hra, ↓reduceIte, burauGenMat_mulVec]
    have hne : i.val + 1 ≠ i.val := by omega
    simp only [hne, ↓reduceIte]
    have hreq : (⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ : Fin n) = r := Fin.ext hra.symm
    rw [hreq]
  · by_cases hrb : r.val = i.val + 1
    · simp only [hra, hrb, ↓reduceIte, burauGenMat_mulVec]
      have hne : i.val + 1 ≠ i.val := by omega
      simp only [hne, ↓reduceIte]
      have hreq : (⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ : Fin n) = r := Fin.ext hrb.symm
      rw [hreq]
      have ht : ((t⁻¹ : Rˣ) : R) * (t : R) = 1 := t.inv_mul
      linear_combination (v r - v ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) * ht
    · simp only [hra, hrb, ↓reduceIte, burauGenMat_mulVec]

/-- Invertible Burau generator in `GLₙ(R)` at `t : Rˣ`. -/
def burauGenUnit {R : Type*} [CommRing R] (t : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    (Matrix (Fin n) (Fin n) R)ˣ :=
  ⟨burauGenMat t i, burauGenInvMat t i, burauGenMat_mul_inv t i, burauGenInvMat_mul t i⟩

lemma burauGenMat_braid {R : Type*} [CommRing R] (t : Rˣ) {n : ℕ} (i j : Fin (n - 1))
    (hij : i.val + 1 = j.val) :
    burauGenMat t i * burauGenMat t j * burauGenMat t i =
      burauGenMat t j * burauGenMat t i * burauGenMat t j := by
  apply matrix_ext_of_mulVec
  intro u; funext r
  let a : Fin n := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
  let b : Fin n := ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
  let c : Fin n := ⟨j.val + 1, Nat.succ_lt_of_lt_pred j.isLt⟩
  have hji : (⟨j.val, Nat.lt_of_lt_pred j.isLt⟩ : Fin n) = b := Fin.ext hij.symm
  have hMi : ∀ w : Fin n → R, ∀ x : Fin n,
      (burauGenMat t i).mulVec w x =
        if x.val = i.val then (1 - (t : R)) * w a + (t : R) * w b
        else if x.val = i.val + 1 then w a else w x := fun w x => burauGenMat_mulVec t i w x
  have hMj : ∀ w : Fin n → R, ∀ x : Fin n,
      (burauGenMat t j).mulVec w x =
        if x.val = i.val + 1 then (1 - (t : R)) * w b + (t : R) * w c
        else if x.val = i.val + 2 then w b else w x := fun w x => by
    rw [burauGenMat_mulVec t j w x, hji]
    have h1 : (x.val = j.val) = (x.val = i.val + 1) := by rw [← hij]
    have h2 : (x.val = j.val + 1) = (x.val = i.val + 2) := by rw [← hij]
    simp only [h1, h2]; rfl
  simp only [← Matrix.mulVec_mulVec, hMi, hMj]
  have ha0 : a.val = i.val := rfl
  have hb0 : b.val = i.val + 1 := rfl
  have hc0 : c.val = i.val + 2 := by dsimp [c]; omega
  by_cases h0 : r.val = i.val
  · simp only [h0, ha0, hb0, hc0, show ¬ i.val = i.val + 1 by omega, show ¬ i.val = i.val + 2 by omega,
      show ¬ i.val + 1 = i.val by omega, show ¬ i.val + 1 = i.val + 2 by omega,
      show ¬ i.val + 2 = i.val by omega, show ¬ i.val + 2 = i.val + 1 by omega, ↓reduceIte]
    ring
  · by_cases h1 : r.val = i.val + 1
    · simp only [h0, h1, ha0, hb0, hc0, show ¬ i.val = i.val + 1 by omega, show ¬ i.val = i.val + 2 by omega,
        show ¬ i.val + 1 = i.val by omega, show ¬ i.val + 1 = i.val + 2 by omega,
        show ¬ i.val + 2 = i.val by omega, show ¬ i.val + 2 = i.val + 1 by omega, ↓reduceIte]
    · by_cases h2 : r.val = i.val + 2
      · simp only [h0, h1, h2, ha0, hb0, hc0, show ¬ i.val = i.val + 1 by omega, show ¬ i.val = i.val + 2 by omega,
          show ¬ i.val + 1 = i.val by omega, show ¬ i.val + 1 = i.val + 2 by omega,
          show ¬ i.val + 2 = i.val by omega, show ¬ i.val + 2 = i.val + 1 by omega, ↓reduceIte]
      · simp only [h0, h1, h2, ↓reduceIte]

lemma burauGenMat_comm {R : Type*} [CommRing R] (t : Rˣ) {n : ℕ} (i j : Fin (n - 1))
    (hij : i.val + 2 ≤ j.val) :
    burauGenMat t i * burauGenMat t j = burauGenMat t j * burauGenMat t i := by
  apply matrix_ext_of_mulVec
  intro u; funext r
  let a : Fin n := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
  let b : Fin n := ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
  let c : Fin n := ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩
  let d : Fin n := ⟨j.val + 1, Nat.succ_lt_of_lt_pred j.isLt⟩
  have hMi : ∀ w : Fin n → R, ∀ x : Fin n,
      (burauGenMat t i).mulVec w x =
        if x.val = i.val then (1 - (t : R)) * w a + (t : R) * w b
        else if x.val = i.val + 1 then w a else w x := fun w x => burauGenMat_mulVec t i w x
  have hMj : ∀ w : Fin n → R, ∀ x : Fin n,
      (burauGenMat t j).mulVec w x =
        if x.val = j.val then (1 - (t : R)) * w c + (t : R) * w d
        else if x.val = j.val + 1 then w c else w x := fun w x => burauGenMat_mulVec t j w x
  simp only [← Matrix.mulVec_mulVec, hMi, hMj]
  have ha0 : a.val = i.val := rfl
  have hb0 : b.val = i.val + 1 := rfl
  have hc0 : c.val = j.val := rfl
  have hd0 : d.val = j.val + 1 := rfl
  by_cases h0 : r.val = i.val
  · simp only [h0, ha0, hb0, hc0, hd0, show ¬ i.val = j.val by omega, show ¬ i.val = j.val + 1 by omega,
      show ¬ i.val + 1 = j.val by omega, show ¬ i.val + 1 = j.val + 1 by omega, ↓reduceIte]
  · by_cases h1 : r.val = i.val + 1
    · simp only [h0, h1, ha0, hb0, hc0, hd0, show ¬ i.val = j.val by omega, show ¬ i.val = j.val + 1 by omega,
        show ¬ i.val + 1 = j.val by omega, show ¬ i.val + 1 = j.val + 1 by omega, ↓reduceIte]
    · by_cases h2 : r.val = j.val
      · simp only [h0, h1, h2, ha0, hb0, hc0, hd0, show ¬ j.val = i.val by omega, show ¬ j.val = i.val + 1 by omega,
          show ¬ j.val + 1 = i.val by omega, show ¬ j.val + 1 = i.val + 1 by omega, ↓reduceIte]
      · by_cases h3 : r.val = j.val + 1
        · simp only [h0, h1, h2, h3, ha0, hb0, hc0, hd0, show ¬ j.val = i.val by omega, show ¬ j.val = i.val + 1 by omega,
            show ¬ j.val + 1 = i.val by omega, show ¬ j.val + 1 = i.val + 1 by omega, ↓reduceIte]
        · simp only [h0, h1, h2, h3, ↓reduceIte]

/-- Unreduced Burau homomorphism `Bₙ → GLₙ(R)` specialized at any unit `t : Rˣ`. -/
noncomputable def burauHomR {R : Type*} [CommRing R] (t : Rˣ) (n : ℕ) :
    BraidGroup n →* (Matrix (Fin n) (Fin n) R)ˣ :=
  PresentedGroup.toGroup (f := fun i : Fin (n - 1) => burauGenUnit t i) (by
    intro r hr
    rcases hr with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [mul_inv_eq_one]
      apply Units.ext
      exact burauGenMat_braid t i j hij
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [mul_inv_eq_one]
      apply Units.ext
      exact burauGenMat_comm t i j hij)

@[simp]
lemma burauHomR_sigma {R : Type*} [CommRing R] (t : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    burauHomR t n (sigma i) = burauGenUnit t i := by
  simp [burauHomR, sigma]

/-- The unit `T 1` in `ℤ[t, t⁻¹]`. -/
noncomputable def laurentTUnit : (LaurentPolynomial ℤ)ˣ :=
  ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
    by rw [← LaurentPolynomial.T_add]; simp,
    by rw [← LaurentPolynomial.T_add]; simp⟩

/-- Unreduced Burau representation `Ψ : Bₙ → GLₙ(ℤ[t, t⁻¹])`. -/
noncomputable def burauHom (n : ℕ) : BraidGroup n →* (Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ))ˣ :=
  burauHomR laurentTUnit n

lemma burauHom_braidOf {n : ℕ} (w : BraidWord n) :
    (burauHom n (braidOf w) : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ)) = burauWordMat w := by
  induction w with
  | nil => simp [braidOf, burauWordMat]
  | cons x xs ih =>
    rcases x with ⟨i, b⟩
    cases b
    · simp only [braidOf_cons, Bool.false_eq_true, ↓reduceIte, map_mul, map_inv, Units.val_mul,
        burauWordMat, List.map_cons, List.prod_cons]
      rw [ih]; unfold burauHom; rw [burauHomR_sigma]; rfl
    · simp only [braidOf_cons, ↓reduceIte, map_mul, Units.val_mul,
        burauWordMat, List.map_cons, List.prod_cons]
      rw [ih]; unfold burauHom; rw [burauHomR_sigma]; rfl

lemma burauHomR_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (t : Rˣ) {n : ℕ}
    (β : BraidGroup n) :
    ((burauHomR t n β : Matrix (Fin n) (Fin n) R).map f) =
      (burauHomR (Units.map f.toMonoidHom t) n β : Matrix (Fin n) (Fin n) S) := by
  rcases braidOf_surjective n β with ⟨w, rfl⟩
  induction w with
  | nil => simp [braidOf]
  | cons x xs ih =>
    rcases x with ⟨i, b⟩
    cases b
    · simp only [braidOf_cons, Bool.false_eq_true, ↓reduceIte, map_mul, map_inv, Units.val_mul,
        Matrix.map_mul, ih, burauHomR_sigma]
      congr 1
      ext r c
      change f (burauGenInvMat t i r c) = burauGenInvMat (Units.map f.toMonoidHom t) i r c
      simp only [burauGenInvMat]
      split_ifs <;> simp [Units.map]
    · simp only [braidOf_cons, ↓reduceIte, map_mul, Units.val_mul, Matrix.map_mul, ih,
        burauHomR_sigma]
      congr 1
      ext r c
      change f (burauGenMat t i r c) = burauGenMat (Units.map f.toMonoidHom t) i r c
      simp only [burauGenMat]
      split_ifs <;> simp [Units.map]

lemma det_burauGenMat {R : Type*} [CommRing R] (t : Rˣ) {n : ℕ} (i : Fin (n - 1)) :
    (burauGenMat t i).det = -(t : R) := by
  let a : Fin n := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
  let b : Fin n := ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
  have hab : a ≠ b := fun e => by have := congrArg Fin.val e; dsimp [a, b] at this; omega
  rw [Matrix.det_apply']
  have hzero : ∀ σ : Equiv.Perm (Fin n), σ ≠ 1 → σ ≠ Equiv.swap a b →
      ∏ r : Fin n, burauGenMat t i (σ r) r = 0 := by
    intro σ h1 h2
    have hex : ∃ r : Fin n, burauGenMat t i (σ r) r = 0 := by
      by_contra hall
      push Not at hall
      have hfix : ∀ r : Fin n, r ≠ a → r ≠ b → σ r = r := by
        intro r hra hrb
        have hr := hall r
        by_cases hsr : σ r = r
        · exact hsr
        · exfalso
          have hra' : r.val ≠ i.val := fun h => hra (Fin.ext h)
          have hrb' : r.val ≠ i.val + 1 := fun h => hrb (Fin.ext h)
          apply hr
          simp [burauGenMat, hra', hrb', hsr]
      have hσa : σ a = a ∨ σ a = b := by
        by_contra h
        push Not at h
        have h1' : σ (σ a) = σ a := hfix (σ a) h.1 h.2
        exact h.1 (σ.injective h1')
      rcases hσa with ha | ha
      · have hb : σ b = b := by
          by_contra hne
          have hnb : σ b ≠ a := fun h => hab.symm (σ.injective (h.trans ha.symm))
          exact hne (σ.injective (hfix (σ b) hnb hne))
        apply h1
        apply Equiv.ext; intro r
        by_cases hra : r = a
        · subst hra; exact ha
        · by_cases hrb : r = b
          · subst hrb; exact hb
          · exact hfix r hra hrb
      · have hb : σ b = a := by
          by_contra hne
          have hnb : σ b ≠ b := fun h => hab (σ.injective (ha.trans h.symm))
          exact hnb (σ.injective (hfix (σ b) hne hnb))
        apply h2
        apply Equiv.ext; intro r
        by_cases hra : r = a
        · subst hra; simp [ha]
        · by_cases hrb : r = b
          · subst hrb; simp [hb]
          · simp [hfix r hra hrb, Equiv.swap_apply_of_ne_of_ne hra hrb]
    rcases hex with ⟨r, hr⟩
    exact Finset.prod_eq_zero (Finset.mem_univ r) hr
  rw [← Finset.sum_subset (Finset.subset_univ ({1, Equiv.swap a b} : Finset (Equiv.Perm (Fin n))))]
  · have hne : (1 : Equiv.Perm (Fin n)) ≠ Equiv.swap a b := fun h =>
      hab (by have := congrArg (fun p : Equiv.Perm (Fin n) => p a) h; simpa using this)
    rw [Finset.sum_pair hne]
    have hprod1 : ∏ r : Fin n, burauGenMat t i r r = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ b) (by simp [burauGenMat, b])
    have hprods : ∏ r : Fin n, burauGenMat t i (Equiv.swap a b r) r = (t : R) := by
      rw [← Finset.prod_subset (Finset.subset_univ ({a, b} : Finset (Fin n)))]
      · rw [Finset.prod_pair hab]
        have hba : b.val ≠ i.val := by dsimp [b]; omega
        simp [burauGenMat, a, b, hba]
      · intro r _ hr
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        have hra : r.val ≠ i.val := fun h => hr.1 (Fin.ext h)
        have hrb : r.val ≠ i.val + 1 := fun h => hr.2 (Fin.ext h)
        simp [Equiv.swap_apply_of_ne_of_ne hr.1 hr.2, burauGenMat, hra, hrb]
    simp [hprod1, Equiv.Perm.sign_swap hab, hprods]
  · intro σ _ hσ
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hσ
    rw [hzero σ hσ.1 hσ.2, mul_zero]

lemma det_burauHomR {R : Type*} [CommRing R] (t : Rˣ) {n : ℕ} (β : BraidGroup n) :
    (burauHomR t n β : Matrix (Fin n) (Fin n) R).det =
      (((-t : Rˣ) ^ (Multiplicative.toAdd (expSumHom n β)) : Rˣ) : R) := by
  rcases braidOf_surjective n β with ⟨w, rfl⟩
  rw [expSumHom_braidOf, toAdd_ofAdd]
  induction w with
  | nil => simp [braidOf, wordExpSum]
  | cons x xs ih =>
    rcases x with ⟨i, b⟩
    cases b
    · simp only [braidOf_cons, Bool.false_eq_true, ↓reduceIte, map_mul, map_inv, Units.val_mul,
        Matrix.det_mul, ih, burauHomR_sigma]
      have hdet : (((burauGenUnit t i)⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R).det =
          (((-t : Rˣ)⁻¹ : Rˣ) : R) := by
        have h1 : ((burauGenUnit t i : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R).det *
            (((burauGenUnit t i)⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R).det = 1 := by
          rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one]
        have h2 : ((burauGenUnit t i : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R).det =
            ((-t : Rˣ) : R) := det_burauGenMat t i
        rw [h2] at h1
        calc (((burauGenUnit t i)⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R).det
            = (((-t : Rˣ)⁻¹ : Rˣ) : R) * (((-t : Rˣ) : R) *
                (((burauGenUnit t i)⁻¹ : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R).det) := by
                  rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
          _ = (((-t : Rˣ)⁻¹ : Rˣ) : R) := by rw [h1, mul_one]
      rw [hdet, ← Units.val_mul]
      congr 1
      change (-t : Rˣ)⁻¹ * (-t : Rˣ) ^ wordExpSum xs = (-t : Rˣ) ^ ((-1 : ℤ) + wordExpSum xs)
      rw [zpow_add, zpow_neg_one]
    · simp only [braidOf_cons, ↓reduceIte, map_mul, Units.val_mul, Matrix.det_mul, ih,
        burauHomR_sigma]
      have hdet : ((burauGenUnit t i : (Matrix (Fin n) (Fin n) R)ˣ) : Matrix (Fin n) (Fin n) R).det =
          ((-t : Rˣ) : R) := det_burauGenMat t i
      rw [hdet, ← Units.val_mul]
      congr 1
      change (-t : Rˣ) * (-t : Rˣ) ^ wordExpSum xs = (-t : Rˣ) ^ ((1 : ℤ) + wordExpSum xs)
      rw [zpow_add, zpow_one]

/-- Burau kernel `ker (burauHom n) ⊴ Bₙ`. -/
noncomputable def burauKer (n : ℕ) : Subgroup (BraidGroup n) :=
  (burauHom n).ker

lemma burauKer_inf_center_eq_bot (hCtr : BraidGroupCenter) {n : ℕ} (hn : 3 ≤ n) :
    burauKer n ⊓ Subgroup.center (BraidGroup n) = ⊥ := by
  rw [eq_bot_iff]
  intro β ⟨hker, hctr⟩
  rw [Subgroup.mem_bot]
  have hctr' : β ∈ Subgroup.zpowers (fullTwist n) := by rwa [← hCtr n hn]
  rw [Subgroup.mem_zpowers_iff] at hctr'
  rcases hctr' with ⟨j, rfl⟩
  have hker' : burauHom n (fullTwist n ^ j) = 1 := hker
  have hdet := det_burauHomR laurentTUnit ((fullTwist n) ^ j)
  rw [show burauHomR laurentTUnit n ((fullTwist n) ^ j) = 1 from hker',
    Units.val_one, Matrix.det_one] at hdet
  have hexp : Multiplicative.toAdd (expSumHom n ((fullTwist n) ^ j)) =
      j * ((n : ℤ) * ((n - 1 : ℕ) : ℤ)) := by
    rw [map_zpow, expSumHom_fullTwist, ← ofAdd_zsmul, toAdd_ofAdd, zsmul_eq_mul]
    push_cast; ring
  rw [hexp] at hdet
  set e : ℤ := j * ((n : ℤ) * ((n - 1 : ℕ) : ℤ))
  let negOneU : (LaurentPolynomial ℤ)ˣ := ⟨-1, -1, by simp, by simp⟩
  have hT : ((((-laurentTUnit : (LaurentPolynomial ℤ)ˣ) ^ e : (LaurentPolynomial ℤ)ˣ) :
      LaurentPolynomial ℤ)) = (if e % 2 = 0 then (1 : ℤ) else -1) • LaurentPolynomial.T e := by
    have hunit : (-laurentTUnit : (LaurentPolynomial ℤ)ˣ) = negOneU * laurentTUnit := by
      apply Units.ext; simp [negOneU, laurentTUnit]
    rw [hunit, mul_zpow, Units.val_mul]
    have h1 : (((negOneU ^ e : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) =
        if e % 2 = 0 then 1 else -1 := by
      have hsq : negOneU ^ (2 : ℤ) = 1 := by apply Units.ext; simp [negOneU, sq]
      rcases Int.even_or_odd e with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hmod : e % 2 = 0 := by omega
        simp only [hmod, ↓reduceIte]
        rw [hk, ← two_mul, zpow_mul, hsq, one_zpow]; rfl
      · have hmod : e % 2 ≠ 0 := by omega
        simp only [hmod, ↓reduceIte]
        rw [hk, zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]
    have h2 : (((laurentTUnit ^ e : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ)) =
        LaurentPolynomial.T e := by
      cases e with
      | ofNat m =>
        change ((laurentTUnit ^ (m : ℤ) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
          LaurentPolynomial.T (m : ℤ)
        rw [zpow_natCast, Units.val_pow_eq_pow_val]
        induction m with
        | zero => rw [pow_zero, Nat.cast_zero, LaurentPolynomial.T_zero]
        | succ m ih =>
          rw [pow_succ, ih]
          change _ * LaurentPolynomial.T 1 = _
          rw [← LaurentPolynomial.T_add]
          exact congrArg LaurentPolynomial.T (by push_cast; ring)
      | negSucc m =>
        simp only [zpow_negSucc]
        have hinvpow : (((laurentTUnit ^ (m + 1))⁻¹ : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) =
            LaurentPolynomial.T (-(m + 1 : ℤ)) := by
          rw [← inv_pow]
          induction m with
          | zero => rw [pow_one]; rfl
          | succ m ih =>
            rw [pow_succ, Units.val_mul, ih]
            change LaurentPolynomial.T _ * LaurentPolynomial.T (-1) = _
            rw [← LaurentPolynomial.T_add]
            exact congrArg LaurentPolynomial.T (by push_cast; ring)
        simpa [Int.negSucc_eq] using hinvpow
    rw [h1, h2]
    split_ifs <;> simp
  rw [hT] at hdet
  have hc := congrArg (fun p : LaurentPolynomial ℤ => p.coeff e) hdet
  have hc0 : ((1 : LaurentPolynomial ℤ)).coeff e = if 0 = e then 1 else 0 := by
    rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
  have hc1 : (((if e % 2 = 0 then (1 : ℤ) else -1) • LaurentPolynomial.T e :
      LaurentPolynomial ℤ)).coeff e = if e % 2 = 0 then 1 else -1 := by
    split_ifs <;> simp
  rw [hc0, hc1] at hc
  have he0 : e = 0 := by
    by_contra hne
    simp only [Ne.symm hne, ↓reduceIte] at hc
    split_ifs at hc <;> omega
  have hnn : ((n : ℤ) * ((n - 1 : ℕ) : ℤ)) ≠ 0 := by
    have h1 : (1 : ℤ) ≤ ((n - 1 : ℕ) : ℤ) := by omega
    have h2 : (3 : ℤ) ≤ (n : ℤ) := by omega
    nlinarith
  have hj0 : j = 0 := (mul_eq_zero.mp he0).resolve_right hnn
  rw [hj0, zpow_zero]

/-! ## 3. Non-centrality of generators, pure braids, zero-exponent braids, and `Δ₃⁴` -/

/-- Unit `-1` in `ℤ`. -/
def negOneUnit : ℤˣ := ⟨-1, -1, rfl, rfl⟩

/-- Unit `2` in `ℚ`. -/
def twoUnitQ : ℚˣ := ⟨2, 2⁻¹, by norm_num, by norm_num⟩

lemma sigma_pow_not_mem_center {n : ℕ} (hn : 3 ≤ n) {m : ℕ} (hm : 1 ≤ m) :
    (sigma (n := n) ⟨0, by omega⟩) ^ m ∉ Subgroup.center (BraidGroup n) := by
  intro hmem
  have hcomm := Subgroup.mem_center_iff.mp hmem (sigma (n := n) ⟨1, by omega⟩)
  have hmat := congrArg (fun β => (burauHomR negOneUnit n β : Matrix (Fin n) (Fin n) ℤ)) hcomm
  simp only [map_mul, map_pow, Units.val_mul, Units.val_pow_eq_pow_val, burauHomR_sigma] at hmat
  let N : Matrix (Fin n) (Fin n) ℤ := fun r c =>
    if r.val = 0 ∧ c.val = 0 then 1
    else if r.val = 0 ∧ c.val = 1 then -1
    else if r.val = 1 ∧ c.val = 0 then 1
    else if r.val = 1 ∧ c.val = 1 then -1
    else 0
  have hS0 : (burauGenUnit negOneUnit (n := n) ⟨0, by omega⟩ : Matrix (Fin n) (Fin n) ℤ) = 1 + N := by
    ext r c
    change burauGenMat negOneUnit ⟨0, by omega⟩ r c = (1 + N) r c
    rw [Matrix.add_apply, Matrix.one_apply]
    have hval : (negOneUnit : ℤ) = -1 := rfl
    simp only [burauGenMat, N, hval, Fin.val_mk, zero_add]
    by_cases h0 : r.val = 0
    · by_cases hc0 : c.val = 0
      · have hrc : r = c := Fin.ext (h0.trans hc0.symm)
        have hr1 : r.val ≠ 1 := by omega
        simp [h0, hc0, hr1, hrc]
      · by_cases hc1 : c.val = 1
        · have hrc : r ≠ c := fun e => by have := congrArg Fin.val e; omega
          have hr1 : r.val ≠ 1 := by omega
          simp [h0, hc0, hc1, hr1, hrc]
        · have hrc : r ≠ c := fun e => by have := congrArg Fin.val e; omega
          have hr1 : r.val ≠ 1 := by omega
          simp [h0, hc0, hc1, hr1, hrc]
    · by_cases h1 : r.val = 1
      · by_cases hc0 : c.val = 0
        · have hrc : r ≠ c := fun e => by have := congrArg Fin.val e; omega
          simp [h0, h1, hc0, hrc]
        · by_cases hc1 : c.val = 1
          · have hrc : r = c := Fin.ext (h1.trans hc1.symm)
            simp [h0, h1, hc0, hc1, hrc]
          · have hrc : r ≠ c := fun e => by have := congrArg Fin.val e; omega
            simp [h0, h1, hc0, hc1, hrc]
      · simp [h0, h1]
  have hNsq : N * N = 0 := by
    ext r c
    rw [Matrix.mul_apply, Matrix.zero_apply]
    let f0 : Fin n := ⟨0, by omega⟩
    let f1 : Fin n := ⟨1, by omega⟩
    have h01 : f0 ≠ f1 := fun e => by have := congrArg Fin.val e; dsimp [f0, f1] at this; omega
    rw [← Finset.sum_subset (Finset.subset_univ ({f0, f1} : Finset (Fin n)))]
    · rw [Finset.sum_pair h01]
      by_cases hr0 : r.val = 0
      · by_cases hc0 : c.val = 0
        · simp [N, f0, f1, hr0, hc0]
        · by_cases hc1 : c.val = 1
          · simp [N, f0, f1, hr0, hc0, hc1]
          · simp [N, f0, f1, hr0, hc0, hc1]
      · by_cases hr1 : r.val = 1
        · by_cases hc0 : c.val = 0
          · simp [N, f0, f1, hr0, hr1, hc0]
          · by_cases hc1 : c.val = 1
            · simp [N, f0, f1, hr0, hr1, hc0, hc1]
            · simp [N, f0, f1, hr0, hr1, hc0, hc1]
        · simp [N, f0, f1, hr0, hr1]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hk0 : k.val ≠ 0 := fun h => hk.1 (Fin.ext h)
      have hk1 : k.val ≠ 1 := fun h => hk.2 (Fin.ext h)
      simp [N, hk0, hk1]
  have hpow : ∀ k : ℕ, (1 + N) ^ k = 1 + (k : ℤ) • N := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih]
      calc (1 + (k : ℤ) • N) * (1 + N)
          = 1 + (k : ℤ) • N + N + (k : ℤ) • (N * N) := by
              simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, add_assoc]
        _ = 1 + ((k : ℤ) + 1) • N := by
              rw [hNsq, smul_zero, add_zero, add_assoc, add_smul, one_smul]
        _ = 1 + ((k + 1 : ℕ) : ℤ) • N := by push_cast; rfl
  rw [hS0, hpow m] at hmat
  have hent := congrArg (fun M : Matrix (Fin n) (Fin n) ℤ => M ⟨0, by omega⟩ ⟨2, by omega⟩) hmat
  let S1 : Matrix (Fin n) (Fin n) ℤ := burauGenMat negOneUnit ⟨1, by omega⟩
  have hS1eq : (burauGenUnit negOneUnit (n := n) ⟨1, by omega⟩ : Matrix (Fin n) (Fin n) ℤ) = S1 := rfl
  rw [hS1eq] at hent
  have hL : (S1 * (1 + (m : ℤ) • N)) ⟨0, by omega⟩ ⟨2, by omega⟩ = 0 := by
    rw [mul_add, mul_one, Matrix.mul_smul, Matrix.add_apply, Matrix.smul_apply]
    have hs02 : S1 ⟨0, by omega⟩ ⟨2, by omega⟩ = 0 := by simp [S1, burauGenMat]
    have hsn : (S1 * N) ⟨0, by omega⟩ ⟨2, by omega⟩ = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro k _
      simp [N]
    rw [hs02, hsn, smul_zero, add_zero]
  have hR : ((1 + (m : ℤ) • N) * S1) ⟨0, by omega⟩ ⟨2, by omega⟩ = m := by
    rw [add_mul, one_mul, Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply]
    have hs02 : S1 ⟨0, by omega⟩ ⟨2, by omega⟩ = 0 := by simp [S1, burauGenMat]
    have hns : (N * S1) ⟨0, by omega⟩ ⟨2, by omega⟩ = 1 := by
      rw [Matrix.mul_apply]
      let f0 : Fin n := ⟨0, by omega⟩
      let f1 : Fin n := ⟨1, by omega⟩
      have h01 : f0 ≠ f1 := fun e => by have := congrArg Fin.val e; dsimp [f0, f1] at this; omega
      rw [← Finset.sum_subset (Finset.subset_univ ({f0, f1} : Finset (Fin n)))]
      · rw [Finset.sum_pair h01]
        simp [N, S1, burauGenMat, negOneUnit, f0, f1]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have hk0 : k.val ≠ 0 := fun h => hk.1 (Fin.ext h)
        have hk1 : k.val ≠ 1 := fun h => hk.2 (Fin.ext h)
        simp [N, hk0, hk1]
    rw [hs02, hns, zero_add, smul_eq_mul, mul_one]
  rw [hL, hR] at hent
  omega

lemma pureBraidSubgroup_not_le_center {n : ℕ} (hn : 3 ≤ n) :
    ¬ (pureBraidSubgroup n ≤ Subgroup.center (BraidGroup n)) := by
  intro hle
  have hmem : (sigma (n := n) ⟨0, by omega⟩) ^ 2 ∈ pureBraidSubgroup n := by
    rw [pureBraidSubgroup, MonoidHom.mem_ker, map_pow, braidPermHom_sigma, pow_two]
    exact Equiv.swap_mul_self (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩
  exact sigma_pow_not_mem_center hn (by decide : 1 ≤ 2) (hle hmem)

lemma zeroExpSubgroup_not_le_center {n : ℕ} (hn : 3 ≤ n) :
    ¬ (zeroExpSubgroup n ≤ Subgroup.center (BraidGroup n)) := by
  intro hle
  let g : BraidGroup n := sigma ⟨0, by omega⟩ * (sigma ⟨1, by omega⟩)⁻¹
  have hg : g ∈ zeroExpSubgroup n := by
    rw [zeroExpSubgroup, MonoidHom.mem_ker, map_mul, map_inv, expSumHom_sigma, expSumHom_sigma,
      mul_inv_cancel]
  have hcomm := Subgroup.mem_center_iff.mp (hle hg) (sigma ⟨0, by omega⟩)
  have hp := congrArg (fun β => braidPermHom n β ⟨0, by omega⟩) hcomm
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  let f2 : Fin n := ⟨2, by omega⟩
  have h01 : f0 ≠ f1 := fun e => by have := congrArg Fin.val e; dsimp [f0, f1] at this; omega
  have h02 : f0 ≠ f2 := fun e => by have := congrArg Fin.val e; dsimp [f0, f2] at this; omega
  have h12 : f1 ≠ f2 := fun e => by have := congrArg Fin.val e; dsimp [f1, f2] at this; omega
  have hs0 : adjSwap (n := n) ⟨0, by omega⟩ = Equiv.swap f0 f1 := rfl
  have hs1 : adjSwap (n := n) ⟨1, by omega⟩ = Equiv.swap f1 f2 := rfl
  have hL : braidPermHom n (sigma ⟨0, by omega⟩ * g) f0 = f0 := by
    simp only [g, map_mul, map_inv, braidPermHom_sigma, hs0, hs1, Equiv.swap_inv,
      Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hR : braidPermHom n (g * sigma ⟨0, by omega⟩) f0 = f2 := by
    simp only [g, map_mul, map_inv, braidPermHom_sigma, hs0, hs1, Equiv.swap_inv,
      Equiv.Perm.coe_mul, Function.comp_apply,
      Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
  rw [hL, hR] at hp
  exact h02 hp

/-- Extend an m-strand braid word to n strands by keeping its letters on the first m strands. -/
def embedWord {m n : ℕ} (hmn : m ≤ n) (w : BraidWord m) : BraidWord n :=
  w.map fun x => (⟨x.1.val, by omega⟩, x.2)

/-- Embedding homomorphism `B_m →* B_n` on the first `m` strands for `m ≤ n`. -/
noncomputable def embedBraid {m n : ℕ} (hmn : m ≤ n) : BraidGroup m →* BraidGroup n :=
  PresentedGroup.toGroup (f := fun i : Fin (m - 1) => sigma ⟨i.val, by omega⟩) (by
    intro r hr
    rcases hr with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [mul_inv_eq_one]
      exact sigma_braid_rel ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [mul_inv_eq_one]
      exact sigma_comm_rel ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij)

@[simp]
lemma embedBraid_sigma {m n : ℕ} (hmn : m ≤ n) (i : Fin (m - 1)) :
    embedBraid hmn (sigma i) = sigma ⟨i.val, by omega⟩ := by
  simp [embedBraid, sigma]

lemma embedBraid_braidOf {m n : ℕ} (hmn : m ≤ n) (w : BraidWord m) :
    embedBraid hmn (braidOf w) = braidOf (embedWord hmn w) := by
  induction w with
  | nil => simp [embedWord, braidOf]
  | cons x xs ih =>
    rcases x with ⟨i, b⟩
    cases b <;> simp [embedWord, braidOf_cons, embedBraid_sigma, ih]

lemma burauHomR_embedBraid {R : Type*} [CommRing R] (t : Rˣ) {m n : ℕ} (hmn : m ≤ n)
    (β : BraidGroup m) (r c : Fin n) :
    (burauHomR t n (embedBraid hmn β) : Matrix (Fin n) (Fin n) R) r c =
      if hr : r.val < m then
        if hc : c.val < m then
          (burauHomR t m β : Matrix (Fin m) (Fin m) R) ⟨r.val, hr⟩ ⟨c.val, hc⟩
        else 0
      else if r = c then 1 else 0 := by
  rcases braidOf_surjective m β with ⟨w, rfl⟩
  induction w generalizing r c with
  | nil =>
    simp only [braidOf_nil, map_one, Units.val_one, Matrix.one_apply]
    by_cases hr : r.val < m
    · by_cases hc : c.val < m
      · simp [hr, hc, Fin.ext_iff]
      · have hne : r ≠ c := fun e => hc (e ▸ hr)
        simp [hr, hc, hne]
    · simp [hr]
  | cons x xs ih =>
    rcases x with ⟨i, b⟩
    have hstep : ∀ (A B : Matrix (Fin n) (Fin n) R) (A' B' : Matrix (Fin m) (Fin m) R),
        (∀ r c : Fin n, A r c = if hr : r.val < m then if hc : c.val < m then A' ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0 else if r = c then 1 else 0) →
        (∀ r c : Fin n, B r c = if hr : r.val < m then if hc : c.val < m then B' ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0 else if r = c then 1 else 0) →
        ∀ r c : Fin n, (A * B) r c =
          if hr : r.val < m then if hc : c.val < m then (A' * B') ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0 else if r = c then 1 else 0 := by
      intro A B A' B' hA hB r c
      rw [Matrix.mul_apply]
      by_cases hr : r.val < m
      · simp only [hr, ↓reduceDIte]
        by_cases hc : c.val < m
        · simp only [hc, ↓reduceDIte, Matrix.mul_apply]
          let emb : Fin m ↪ Fin n := ⟨fun k => ⟨k.val, by omega⟩, fun a b h => Fin.ext (by
            have := congrArg Fin.val h; exact this)⟩
          rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb))]
          · rw [Finset.sum_map]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [hA, hB]
            have hkm : (emb k).val < m := k.isLt
            simp only [hr, hc, hkm, ↓reduceDIte]
            rfl
          · intro k _ hk
            have hkm : ¬ k.val < m := fun hlt =>
              hk (Finset.mem_map.mpr ⟨⟨k.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            rw [hA]
            simp [hr, hkm]
        · simp only [hc, ↓reduceDIte]
          apply Finset.sum_eq_zero
          intro k _
          by_cases hk : k.val < m
          · rw [hB]; simp [hk, hc]
          · rw [hA]; simp [hr, hk]
      · simp only [hr, ↓reduceDIte]
        rw [Finset.sum_eq_single r]
        · rw [hA, hB]; simp [hr]
        · intro k _ hkr
          rw [hA]; simp [hr, hkr.symm]
        · intro h; exact False.elim (h (Finset.mem_univ r))
    cases b
    · simp only [braidOf_cons, Bool.false_eq_true, ↓reduceIte, map_mul, map_inv, Units.val_mul,
        embedBraid_sigma, burauHomR_sigma]
      refine hstep _ _ _ _ (fun r' c' => ?_) (fun r' c' => ih r' c') r c
      change burauGenInvMat t ⟨i.val, by omega⟩ r' c' = _
      have hi : i.val + 1 < m := by have := i.isLt; omega
      by_cases hr' : r'.val < m
      · by_cases hc' : c'.val < m
        · simp only [hr', hc', ↓reduceDIte]
          change burauGenInvMat t ⟨i.val, by omega⟩ r' c' = burauGenInvMat t i ⟨r'.val, hr'⟩ ⟨c'.val, hc'⟩
          simp only [burauGenInvMat, Fin.ext_iff]
        · have hne : r' ≠ c' := fun e => hc' (e ▸ hr')
          have hc1 : c'.val ≠ i.val := by omega
          have hc2 : c'.val ≠ i.val + 1 := by omega
          simp [hr', hc', burauGenInvMat, hne, hc1, hc2]
      · have hr1 : r'.val ≠ i.val := by omega
        have hr2 : r'.val ≠ i.val + 1 := by omega
        simp [hr', burauGenInvMat, hr1, hr2]
    · simp only [braidOf_cons, ↓reduceIte, map_mul, Units.val_mul, embedBraid_sigma, burauHomR_sigma]
      refine hstep _ _ _ _ (fun r' c' => ?_) (fun r' c' => ih r' c') r c
      change burauGenMat t ⟨i.val, by omega⟩ r' c' = _
      have hi : i.val + 1 < m := by have := i.isLt; omega
      by_cases hr' : r'.val < m
      · by_cases hc' : c'.val < m
        · simp only [hr', hc', ↓reduceDIte]
          change burauGenMat t ⟨i.val, by omega⟩ r' c' = burauGenMat t i ⟨r'.val, hr'⟩ ⟨c'.val, hc'⟩
          simp only [burauGenMat, Fin.ext_iff]
        · have hne : r' ≠ c' := fun e => hc' (e ▸ hr')
          have hc1 : c'.val ≠ i.val := by omega
          have hc2 : c'.val ≠ i.val + 1 := by omega
          simp [hr', hc', burauGenMat, hne, hc1, hc2]
      · have hr1 : r'.val ≠ i.val := by omega
        have hr2 : r'.val ≠ i.val + 1 := by omega
        simp [hr', burauGenMat, hr1, hr2]

/-- `Δ₃⁴ = ((σ₁ σ₂)³)²` embedded in `Bₙ` is not central for `n ≥ 4`. -/
lemma delta3_pow4_not_mem_center {n : ℕ} (hn : 4 ≤ n) :
    embedBraid (by omega : 3 ≤ n) (fullTwist 3 ^ 2) ∉ Subgroup.center (BraidGroup n) := by
  intro hmem
  have hcomm := Subgroup.mem_center_iff.mp hmem (sigma (n := n) ⟨2, by omega⟩)
  have hmat := congrArg (fun β => (burauHomR twoUnitQ n β : Matrix (Fin n) (Fin n) ℚ)) hcomm
  simp only [map_mul, Units.val_mul, burauHomR_sigma] at hmat
  have hent := congrArg (fun M : Matrix (Fin n) (Fin n) ℚ => M ⟨2, by omega⟩ ⟨3, by omega⟩) hmat
  let A0Z : Matrix (Fin 3) (Fin 3) ℤ := !![-1, 2, 0; 1, 0, 0; 0, 0, 1]
  let A1Z : Matrix (Fin 3) (Fin 3) ℤ := !![1, 0, 0; 0, -1, 2; 0, 1, 0]
  have hZ : ((A0Z * A1Z) ^ 6 : Matrix (Fin 3) (Fin 3) ℤ) 2 2 = 28 := by decide
  let A0 : Matrix (Fin 3) (Fin 3) ℚ := burauGenMat twoUnitQ ⟨0, by decide⟩
  let A1 : Matrix (Fin 3) (Fin 3) ℚ := burauGenMat twoUnitQ ⟨1, by decide⟩
  have hA0 : A0 = A0Z.map (Int.castRingHom ℚ) := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [A0, A0Z, burauGenMat, twoUnitQ] <;> norm_num
  have hA1 : A1 = A1Z.map (Int.castRingHom ℚ) := by
    ext r c; fin_cases r <;> fin_cases c <;> simp [A1, A1Z, burauGenMat, twoUnitQ] <;> norm_num
  have hft : (burauHomR twoUnitQ 3 (fullTwist 3 ^ 2) : Matrix (Fin 3) (Fin 3) ℚ) = (A0 * A1) ^ 6 := by
    have h1 : fullTwist 3 ^ 2 = (sigma ⟨0, by decide⟩ * sigma ⟨1, by decide⟩) ^ 6 := by
      simp [fullTwist, List.finRange_succ, ← pow_mul]
    rw [h1, map_pow, map_mul, Units.val_pow_eq_pow_val, Units.val_mul, burauHomR_sigma, burauHomR_sigma]
    rfl
  have hM22 : ((A0 * A1) ^ 6 : Matrix (Fin 3) (Fin 3) ℚ) ⟨2, by omega⟩ ⟨2, by omega⟩ = 28 := by
    have hmap : (A0 * A1) ^ 6 = ((A0Z * A1Z) ^ 6).map (Int.castRingHom ℚ) := by
      rw [hA0, hA1, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, ← map_pow]
      rfl
    rw [hmap, Matrix.map_apply]
    change ((((A0Z * A1Z) ^ 6) (2 : Fin 3) (2 : Fin 3) : ℤ) : ℚ) = 28
    rw [hZ]; norm_num
  set D : Matrix (Fin n) (Fin n) ℚ := (burauHomR twoUnitQ n (embedBraid (by omega : 3 ≤ n) (fullTwist 3 ^ 2))).val
  set S2 : Matrix (Fin n) (Fin n) ℚ := burauGenMat twoUnitQ ⟨2, by omega⟩
  have hD : ∀ r c : Fin n, D r c =
      if hr : r.val < 3 then if hc : c.val < 3 then ((A0 * A1) ^ 6) ⟨r.val, hr⟩ ⟨c.val, hc⟩ else 0
      else if r = c then 1 else 0 := fun r c => by
    rw [← hft]; exact burauHomR_embedBraid twoUnitQ (by omega : 3 ≤ n) (fullTwist 3 ^ 2) r c
  change (S2 * D) ⟨2, by omega⟩ ⟨3, by omega⟩ = (D * S2) ⟨2, by omega⟩ ⟨3, by omega⟩ at hent
  have hL : (S2 * D) ⟨2, by omega⟩ ⟨3, by omega⟩ = 2 := by
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (⟨3, by omega⟩ : Fin n)]
    · rw [hD]; simp [S2, burauGenMat, twoUnitQ]
    · intro k _ hk
      by_cases hkm : k.val < 3
      · rw [hD]; simp [hkm]
      · rw [hD]; simp [hkm, hk]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hR : (D * S2) ⟨2, by omega⟩ ⟨3, by omega⟩ = 56 := by
    rw [Matrix.mul_apply]
    rw [Finset.sum_eq_single (⟨2, by omega⟩ : Fin n)]
    · rw [hD]
      simp only [show (2 : ℕ) < 3 by decide, ↓reduceDIte]
      have hS : S2 ⟨2, by omega⟩ ⟨3, by omega⟩ = 2 := by simp [S2, burauGenMat, twoUnitQ]
      rw [hS, hM22]; norm_num
    · intro k _ hk
      by_cases hk3 : k.val = 3
      · rw [hD]; simp [hk3]
      · have hk2 : k.val ≠ 2 := fun h => hk (Fin.ext h)
        have hk3' : k ≠ ⟨3, by omega⟩ := fun h => hk3 (congrArg Fin.val h)
        have hS : S2 k ⟨3, by omega⟩ = 0 := by simp [S2, burauGenMat, hk2, hk3, hk3']
        rw [hS, mul_zero]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  rw [hL, hR] at hent
  norm_num at hent

/-! ## 4. Full twist centrality and Garside absorption -/

/-- The braid `dₙ = σ₁ σ₂ ⋯ σ_{n-1}` whose `n`-th power is `fullTwist n`. -/
noncomputable def deltaStep (n : ℕ) : BraidGroup n :=
  ((List.finRange (n - 1)).map sigma).prod

lemma fullTwist_eq_pow (n : ℕ) : fullTwist n = deltaStep n ^ n := rfl

lemma deltaStep_mul_sigma {n : ℕ} (i : Fin (n - 1)) (hi : i.val + 1 < n - 1) :
    deltaStep n * sigma i = sigma ⟨i.val + 1, hi⟩ * deltaStep n := by
  let m := n - 1
  let L1 : List (BraidGroup n) := ((List.finRange m).take i.val).map sigma
  let L2 : List (BraidGroup n) := ((List.finRange m).drop (i.val + 2)).map sigma
  have hsplit : (List.finRange m).map sigma =
      L1 ++ [sigma i, sigma ⟨i.val + 1, hi⟩] ++ L2 := by
    have hfr : List.finRange m =
        (List.finRange m).take i.val ++ [i, ⟨i.val + 1, hi⟩] ++ (List.finRange m).drop (i.val + 2) := by
      refine List.ext_getElem (by simp; omega) (fun k hk1 hk2 => ?_)
      simp only [List.getElem_finRange]
      have hlen1 : ((List.finRange m).take i.val).length = i.val := by simp; omega
      have hlen2 : ((List.finRange m).take i.val ++ [i, ⟨i.val + 1, hi⟩]).length = i.val + 2 := by
        simp [hlen1]
      by_cases h1 : k < i.val
      · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega),
          List.getElem_take, List.getElem_finRange]
      · by_cases h2 : k = i.val
        · subst h2
          rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
          simp [hlen1]
        · by_cases h3 : k = i.val + 1
          · subst h3
            rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
            simp [hlen1]
          · rw [List.getElem_append_right (by omega), List.getElem_drop, List.getElem_finRange]
            ext; dsimp [hlen2]; omega
    rw [hfr]; simp [L1, L2]
  have hcommR : ∀ x ∈ L2, x * sigma i = sigma i * x := by
    intro x hx
    simp only [L2, List.mem_map] at hx
    rcases hx with ⟨j, hj, rfl⟩
    have hjlt : i.val + 2 ≤ j.val := by
      rcases List.mem_iff_getElem.mp hj with ⟨t, ht, hjt⟩
      rw [List.getElem_drop, List.getElem_finRange] at hjt
      have := congrArg Fin.val hjt
      dsimp at this; omega
    exact (sigma_comm_rel i j hjlt).symm
  have hcommL : ∀ x ∈ L1, sigma ⟨i.val + 1, hi⟩ * x = x * sigma ⟨i.val + 1, hi⟩ := by
    intro x hx
    simp only [L1, List.mem_map] at hx
    rcases hx with ⟨j, hj, rfl⟩
    have hjlt : j.val + 2 ≤ i.val + 1 := by
      rcases List.mem_iff_getElem.mp hj with ⟨t, ht, hjt⟩
      rw [List.getElem_take, List.getElem_finRange] at hjt
      have := congrArg Fin.val hjt
      simp only [List.length_take, List.length_finRange] at ht
      dsimp at this; omega
    exact (sigma_comm_rel j ⟨i.val + 1, hi⟩ hjlt).symm
  have hprodCommR : ∀ L : List (BraidGroup n), (∀ x ∈ L, x * sigma i = sigma i * x) →
      L.prod * sigma i = sigma i * L.prod := by
    intro L hL
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.prod_cons, mul_assoc]
      rw [ih (fun x hx => hL x (List.mem_cons_of_mem a hx)), ← mul_assoc,
        hL a List.mem_cons_self, mul_assoc]
  have hprodCommL : ∀ L : List (BraidGroup n),
      (∀ x ∈ L, sigma ⟨i.val + 1, hi⟩ * x = x * sigma ⟨i.val + 1, hi⟩) →
      sigma ⟨i.val + 1, hi⟩ * L.prod = L.prod * sigma ⟨i.val + 1, hi⟩ := by
    intro L hL
    induction L with
    | nil => simp
    | cons a as ih =>
      simp only [List.prod_cons]
      rw [← mul_assoc, hL a List.mem_cons_self, mul_assoc,
        ih (fun x hx => hL x (List.mem_cons_of_mem a hx)), mul_assoc]
  change ((List.finRange m).map sigma).prod * sigma i =
    sigma ⟨i.val + 1, hi⟩ * ((List.finRange m).map sigma).prod
  rw [hsplit]
  simp only [List.prod_append, List.prod_cons, List.prod_nil, mul_one]
  calc L1.prod * (sigma i * sigma ⟨i.val + 1, hi⟩) * L2.prod * sigma i
      = L1.prod * (sigma i * sigma ⟨i.val + 1, hi⟩) * (L2.prod * sigma i) := by group
    _ = L1.prod * (sigma i * sigma ⟨i.val + 1, hi⟩) * (sigma i * L2.prod) := by rw [hprodCommR L2 hcommR]
    _ = L1.prod * (sigma i * sigma ⟨i.val + 1, hi⟩ * sigma i) * L2.prod := by group
    _ = L1.prod * (sigma ⟨i.val + 1, hi⟩ * sigma i * sigma ⟨i.val + 1, hi⟩) * L2.prod := by
          rw [sigma_braid_rel i ⟨i.val + 1, hi⟩ rfl]
    _ = (L1.prod * sigma ⟨i.val + 1, hi⟩) * (sigma i * sigma ⟨i.val + 1, hi⟩) * L2.prod := by group
    _ = (sigma ⟨i.val + 1, hi⟩ * L1.prod) * (sigma i * sigma ⟨i.val + 1, hi⟩) * L2.prod := by
          rw [← hprodCommL L1 hcommL]
    _ = sigma ⟨i.val + 1, hi⟩ * (L1.prod * (sigma i * sigma ⟨i.val + 1, hi⟩) * L2.prod) := by group

lemma deltaStep_pow_mul_sigma {n : ℕ} (k : ℕ) (i : Fin (n - 1)) (hik : i.val + k < n - 1) :
    deltaStep n ^ k * sigma i = sigma ⟨i.val + k, hik⟩ * deltaStep n ^ k := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih i (by omega), ← mul_assoc,
      deltaStep_mul_sigma ⟨i.val + k, by omega⟩ (by omega), mul_assoc]
    congr 2

/-- Positive word spelling `deltaStep n = σ₁ ⋯ σ_{n-1}`. -/
def deltaStepWord (n : ℕ) : BraidWord n :=
  (List.finRange (n - 1)).map fun i => (i, true)

lemma isPositiveWord_deltaStepWord (n : ℕ) : IsPositiveWord (deltaStepWord n) := by
  intro x hx
  simp only [deltaStepWord, List.mem_map] at hx
  rcases hx with ⟨i, _, rfl⟩
  rfl

lemma braidOf_deltaStepWord (n : ℕ) : braidOf (deltaStepWord n) = deltaStep n := by
  unfold braidOf deltaStepWord deltaStep
  rw [List.map_map]; rfl

/-- Positive word spelling `fullTwist n = Δ²`. -/
def fullTwistWord (n : ℕ) : BraidWord n :=
  repeatWord (deltaStepWord n) n

lemma isPositiveWord_repeatWord {n : ℕ} {w : BraidWord n} (hw : IsPositiveWord w) (k : ℕ) :
    IsPositiveWord (repeatWord w k) := by
  induction k with
  | zero => intro _ h; exact False.elim (List.not_mem_nil h)
  | succ k ih =>
    intro x hx
    rw [repeatWord, List.mem_append] at hx
    exact hx.elim (hw x) (ih x)

lemma isPositiveWord_fullTwistWord (n : ℕ) : IsPositiveWord (fullTwistWord n) :=
  isPositiveWord_repeatWord (isPositiveWord_deltaStepWord n) n

lemma braidOf_fullTwistWord (n : ℕ) : braidOf (fullTwistWord n) = fullTwist n := by
  rw [fullTwistWord, braidOf_repeatWord, braidOf_deltaStepWord, fullTwist_eq_pow]

/-- Garside absorption: `Δ² · σᵢ⁻¹` is represented by a positive word. -/
lemma exists_posWord_fullTwist_mul_inv_sigma {n : ℕ} (i : Fin (n - 1)) :
    ∃ w : BraidWord n, IsPositiveWord w ∧ braidOf w = fullTwist n * (sigma i)⁻¹ := by
  have hn : 2 ≤ n := by have := i.isLt; omega
  let k := n - 2 - i.val
  have hk : i.val + k = n - 2 := by omega
  have hkn : i.val + k < n - 1 := by omega
  have hshift : deltaStep n ^ k * (sigma i)⁻¹ =
      (sigma ⟨n - 2, by omega⟩)⁻¹ * deltaStep n ^ k := by
    have h1 := deltaStep_pow_mul_sigma k i hkn
    have hlast : (⟨i.val + k, hkn⟩ : Fin (n - 1)) = ⟨n - 2, by omega⟩ := Fin.ext hk
    rw [hlast] at h1
    calc deltaStep n ^ k * (sigma i)⁻¹
        = (sigma ⟨n - 2, by omega⟩)⁻¹ * (sigma ⟨n - 2, by omega⟩ * deltaStep n ^ k) * (sigma i)⁻¹ := by group
      _ = (sigma ⟨n - 2, by omega⟩)⁻¹ * (deltaStep n ^ k * sigma i) * (sigma i)⁻¹ := by rw [← h1]
      _ = (sigma ⟨n - 2, by omega⟩)⁻¹ * deltaStep n ^ k := by group
  let prefWord : BraidWord n := ((List.finRange (n - 1)).take (n - 2)).map fun j => (j, true)
  have hprefPos : IsPositiveWord prefWord := by
    intro x hx; simp only [prefWord, List.mem_map] at hx; rcases hx with ⟨_, _, rfl⟩; rfl
  have hpref : braidOf prefWord = deltaStep n * (sigma ⟨n - 2, by omega⟩)⁻¹ := by
    have hfr : List.finRange (n - 1) = (List.finRange (n - 1)).take (n - 2) ++ [⟨n - 2, by omega⟩] := by
      refine List.ext_getElem (by simp; omega) (fun t ht1 ht2 => ?_)
      simp only [List.getElem_finRange]
      have hlen : ((List.finRange (n - 1)).take (n - 2)).length = n - 2 := by simp; omega
      have hlen_fr : (List.finRange (n - 1)).length = n - 1 := List.length_finRange
      by_cases ht : t < n - 2
      · rw [List.getElem_append_left (by omega), List.getElem_take, List.getElem_finRange]
      · rw [List.getElem_append_right (by omega)]
        have ht' : t = n - 2 := by omega
        subst ht'
        simp [hlen]
    have hds : deltaStep n = braidOf prefWord * sigma ⟨n - 2, by omega⟩ := by
      unfold deltaStep
      rw [hfr, List.map_append, List.prod_append, List.map_singleton, List.prod_singleton]
      congr 1
      unfold braidOf prefWord
      rw [List.map_map]; rfl
    rw [hds, mul_inv_cancel_right]
  let w : BraidWord n := repeatWord (deltaStepWord n) (i.val + 1) ++ prefWord ++ repeatWord (deltaStepWord n) k
  refine ⟨w, ?_, ?_⟩
  · intro x hx
    simp only [w, List.mem_append] at hx
    rcases hx with (h1 | h2) | h3
    · exact isPositiveWord_repeatWord (isPositiveWord_deltaStepWord n) _ x h1
    · exact hprefPos x h2
    · exact isPositiveWord_repeatWord (isPositiveWord_deltaStepWord n) _ x h3
  · simp only [w, braidOf_append, braidOf_repeatWord, braidOf_deltaStepWord, hpref]
    rw [mul_assoc, mul_assoc, ← hshift, ← mul_assoc, ← pow_succ, ← mul_assoc, ← pow_add, fullTwist_eq_pow]
    congr 1
    have : i.val + 1 + 1 + k = n := by omega
    rw [this]

/-- Positive-word absorption: if `w` has `r` negative letters and `r < m`, then
`braidOf w * (fullTwist n) ^ m = fullTwist n * braidOf w'` for a positive word `w'`. -/
lemma exists_posWord_absorb_fullTwist (hCtr : BraidGroupCenter) {n : ℕ} (hn : 3 ≤ n)
    (w : BraidWord n) (m : ℕ) (hm : (w.filter fun x => !x.2).length < m) :
    ∃ w' : BraidWord n, IsPositiveWord w' ∧
      braidOf w * (fullTwist n) ^ m = fullTwist n * braidOf w' := by
  have hftCtr : fullTwist n ∈ Subgroup.center (BraidGroup n) := by
    rw [hCtr n hn]; exact Subgroup.mem_zpowers (fullTwist n)
  have hcomm : ∀ β : BraidGroup n, β * fullTwist n = fullTwist n * β := fun β =>
    Subgroup.mem_center_iff.mp hftCtr β
  have haux : ∀ (u : BraidWord n) (t : ℕ), (u.filter fun x => !x.2).length ≤ t →
      ∃ u' : BraidWord n, IsPositiveWord u' ∧ braidOf u * fullTwist n ^ t = braidOf u' := by
    intro u
    induction u with
    | nil =>
      intro t _
      exact ⟨repeatWord (fullTwistWord n) t,
        isPositiveWord_repeatWord (isPositiveWord_fullTwistWord n) t,
        by rw [braidOf_nil, one_mul, braidOf_repeatWord, braidOf_fullTwistWord]⟩
    | cons x xs ih =>
      intro t ht
      rcases x with ⟨i, b⟩
      cases b
      · simp only [List.filter_cons, Bool.not_false, ↓reduceIte, List.length_cons] at ht
        rcases Nat.exists_eq_succ_of_ne_zero (by omega : t ≠ 0) with ⟨t', rfl⟩
        rcases ih t' (by omega) with ⟨xs', hxsPos, hxsEq⟩
        rcases exists_posWord_fullTwist_mul_inv_sigma i with ⟨wi, hwiPos, hwiEq⟩
        refine ⟨wi ++ xs', ?_, ?_⟩
        · intro y hy
          rw [List.mem_append] at hy
          exact hy.elim (hwiPos y) (hxsPos y)
        · rw [braidOf_append, hwiEq, ← hxsEq]
          simp only [braidOf_cons, Bool.false_eq_true, ↓reduceIte, pow_succ']
          calc (sigma i)⁻¹ * braidOf xs * (fullTwist n * fullTwist n ^ t')
              = (sigma i)⁻¹ * (braidOf xs * fullTwist n) * fullTwist n ^ t' := by group
            _ = (sigma i)⁻¹ * (fullTwist n * braidOf xs) * fullTwist n ^ t' := by rw [hcomm]
            _ = ((sigma i)⁻¹ * fullTwist n) * (braidOf xs * fullTwist n ^ t') := by group
            _ = (fullTwist n * (sigma i)⁻¹) * (braidOf xs * fullTwist n ^ t') := by rw [hcomm]
      · simp only [List.filter_cons, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ht
        rcases ih t ht with ⟨xs', hxsPos, hxsEq⟩
        refine ⟨(i, true) :: xs', ?_, ?_⟩
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · rfl
          · exact hxsPos y hy'
        · simp only [braidOf_cons, ↓reduceIte, mul_assoc, hxsEq]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
  rcases haux w m' (by omega) with ⟨w', hw'Pos, hw'Eq⟩
  refine ⟨w', hw'Pos, ?_⟩
  rw [pow_succ', ← mul_assoc, hcomm, mul_assoc, hw'Eq]

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid
