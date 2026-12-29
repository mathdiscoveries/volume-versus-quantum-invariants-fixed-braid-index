/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.TLTrace

/-!
# Hecke generators on Temperley–Lieb cell modules

The Hecke-normalised generators `tlT`, their Markov trace identities for `n ≥ 1`, and the words `tlPermWord`
of permutations that the Ocneanu trace uses.
-/

@[expose] public section

noncomputable section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid

open scoped Classical LaurentPolynomial
/-! ## 1. Words in the Hecke generators and reductions of their `tlTrace` -/

/-- Hecke-normalized Temperley–Lieb generator `Tᵢ = -A · Sᵢ = -A² · 1 - Eᵢ` over `ℤ[A, A⁻¹]`. -/
def tlT (n p : ℕ) (i : Fin (n - 1)) :
    Module.End (LaurentPolynomial ℤ) (HalfDiag n p → LaurentPolynomial ℤ) :=
  (-LaurentPolynomial.T 2 : LaurentPolynomial ℤ) • (1 : Module.End (LaurentPolynomial ℤ) (HalfDiag n p → LaurentPolynomial ℤ)) -
    tlE (tlDelta laurentTUnit) i

/-- Inverse Hecke-normalized generator `Tᵢ⁻¹ = -A⁻¹ · Sᵢ⁻¹ = -A⁻² · 1 - Eᵢ`. -/
def tlTInv (n p : ℕ) (i : Fin (n - 1)) :
    Module.End (LaurentPolynomial ℤ) (HalfDiag n p → LaurentPolynomial ℤ) :=
  (-LaurentPolynomial.T (-2) : LaurentPolynomial ℤ) • (1 : Module.End (LaurentPolynomial ℤ) (HalfDiag n p → LaurentPolynomial ℤ)) -
    tlE (tlDelta laurentTUnit) i

/-- Hecke parameter `z = A⁻² - A²` in `ℤ[A, A⁻¹]`. -/
def tlZ : LaurentPolynomial ℤ := LaurentPolynomial.T (-2) - LaurentPolynomial.T 2

lemma tlT_eq_negA_smul_S (n p : ℕ) (i : Fin (n - 1)) :
    tlT n p i = (-LaurentPolynomial.T 1 : LaurentPolynomial ℤ) •
      (tlCellRep laurentTUnit n p (sigma i) : Module.End (LaurentPolynomial ℤ) (HalfDiag n p → LaurentPolynomial ℤ)) := by
  rw [tlCellRep_sigma]
  change (-LaurentPolynomial.T 2 : LaurentPolynomial ℤ) • (1 : Module.End (LaurentPolynomial ℤ) (HalfDiag n p → LaurentPolynomial ℤ)) -
      tlE (tlDelta laurentTUnit) i =
    (-LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • ((LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • 1 +
      (LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) • tlE (tlDelta laurentTUnit) i)
  rw [smul_add, smul_smul, smul_smul]
  have h1 : (-LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℤ) * LaurentPolynomial.T 1 =
      -LaurentPolynomial.T 2 := by rw [neg_mul, ← LaurentPolynomial.T_add]; rfl
  have h2 : (-LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℤ) * LaurentPolynomial.T (-1) = -1 := by
    rw [neg_mul, ← LaurentPolynomial.T_add]; simp
  rw [h1, h2, neg_one_smul, sub_eq_add_neg]

lemma tlTInv_eq_negAinv_smul_Sinv (n p : ℕ) (i : Fin (n - 1)) :
    tlTInv n p i = (-LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) •
      (((tlCellRep laurentTUnit n p (sigma i))⁻¹ : (Module.End (LaurentPolynomial ℤ) (HalfDiag n p → LaurentPolynomial ℤ))ˣ) :
        Module.End (LaurentPolynomial ℤ) (HalfDiag n p → LaurentPolynomial ℤ)) := by
  rw [tlCellRep_sigma]
  change (-LaurentPolynomial.T (-2) : LaurentPolynomial ℤ) • (1 : Module.End (LaurentPolynomial ℤ) (HalfDiag n p → LaurentPolynomial ℤ)) -
      tlE (tlDelta laurentTUnit) i =
    (-LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) • ((LaurentPolynomial.T (-1) : LaurentPolynomial ℤ) • 1 +
      (LaurentPolynomial.T 1 : LaurentPolynomial ℤ) • tlE (tlDelta laurentTUnit) i)
  rw [smul_add, smul_smul, smul_smul]
  have h1 : (-LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial ℤ) * LaurentPolynomial.T (-1) =
      -LaurentPolynomial.T (-2) := by rw [neg_mul, ← LaurentPolynomial.T_add]; rfl
  have h2 : (-LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial ℤ) * LaurentPolynomial.T 1 = -1 := by
    rw [neg_mul, ← LaurentPolynomial.T_add]; simp
  rw [h1, h2, neg_one_smul, sub_eq_add_neg]

lemma tlT_mul_tlTInv (n p : ℕ) (i : Fin (n - 1)) :
    tlT n p i * tlTInv n p i = 1 := by
  rw [tlT_eq_negA_smul_S, tlTInv_eq_negAinv_smul_Sinv, smul_mul_assoc, mul_smul_comm, smul_smul,
    ← Units.val_mul, mul_inv_cancel, Units.val_one]
  have h : (-LaurentPolynomial.T (1 : ℤ) : LaurentPolynomial ℤ) * (-LaurentPolynomial.T (-1)) = 1 := by
    rw [neg_mul_neg, ← LaurentPolynomial.T_add]; simp
  rw [h, one_smul]

lemma tlT_sub_tlTInv (n p : ℕ) (i : Fin (n - 1)) :
    tlT n p i - tlTInv n p i = tlZ • 1 := by
  unfold tlT tlTInv tlZ
  rw [sub_sub_sub_cancel_right]
  refine (sub_smul _ _ _).symm.trans ?_
  congr 1; ring

lemma tlT_sq (n p : ℕ) (i : Fin (n - 1)) :
    tlT n p i * tlT n p i = 1 + tlZ • tlT n p i := by
  have h := congrArg (· * tlT n p i) (tlT_sub_tlTInv n p i)
  rw [sub_mul, smul_mul_assoc, one_mul] at h
  have hinv : tlTInv n p i * tlT n p i = 1 := by
    rw [tlT_eq_negA_smul_S, tlTInv_eq_negAinv_smul_Sinv, smul_mul_assoc, mul_smul_comm, smul_smul,
      ← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h1 : (-LaurentPolynomial.T (-1 : ℤ) : LaurentPolynomial ℤ) * (-LaurentPolynomial.T 1) = 1 := by
      rw [neg_mul_neg, ← LaurentPolynomial.T_add]; simp
    rw [h1, one_smul]
  rw [hinv] at h
  exact eq_add_of_sub_eq' h

lemma tlT_braid (n p : ℕ) (i j : Fin (n - 1)) (hij : i.val + 1 = j.val) :
    tlT n p i * tlT n p j * tlT n p i = tlT n p j * tlT n p i * tlT n p j := by
  rw [tlT_eq_negA_smul_S, tlT_eq_negA_smul_S]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← Units.val_mul, ← map_mul]
  rw [sigma_braid_rel i j hij]

lemma tlT_comm (n p : ℕ) (i j : Fin (n - 1)) (hij : i.val + 2 ≤ j.val) :
    tlT n p i * tlT n p j = tlT n p j * tlT n p i := by
  rw [tlT_eq_negA_smul_S, tlT_eq_negA_smul_S]
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← Units.val_mul, ← map_mul]
  rw [sigma_comm_rel i j hij]

/-- Evaluate a word in `Tᵢ` on `W_{n, p}(ℤ[A, A⁻¹])`. -/
def tlTWord (n p : ℕ) (w : List (Fin (n - 1))) :
    Module.End (LaurentPolynomial ℤ) (HalfDiag n p → LaurentPolynomial ℤ) :=
  (w.map (tlT n p)).prod

lemma tlTWord_nil (n p : ℕ) : tlTWord n p [] = 1 := rfl
lemma tlTWord_cons (n p : ℕ) (i : Fin (n - 1)) (w : List (Fin (n - 1))) :
    tlTWord n p (i :: w) = tlT n p i * tlTWord n p w := rfl
lemma tlTWord_append (n p : ℕ) (w₁ w₂ : List (Fin (n - 1))) :
    tlTWord n p (w₁ ++ w₂) = tlTWord n p w₁ * tlTWord n p w₂ := by
  simp [tlTWord, List.map_append, List.prod_append]

/-- One set of coefficients expands a word in the `Tᵢ` as a combination of words in the `Eᵢ`, and it
serves every relabelling `f` of the generators. -/
private lemma tlTWord_expansion (n : ℕ) (w : List (Fin (n - 1))) :
    ∃ l : List (LaurentPolynomial ℤ × List (Fin (n - 1))),
      ∀ (m p : ℕ) (f : Fin (n - 1) → Fin (m - 1)), tlTWord m p (w.map f) =
        (l.map fun x => x.1 • tlEWord (tlDelta laurentTUnit) m p (x.2.map f)).sum := by
  induction w with
  | nil => exact ⟨[(1, [])], fun m p f => by simp [tlTWord, tlEWord]⟩
  | cons i ws ih =>
    rcases ih with ⟨l, hl⟩
    refine ⟨(l.map fun x => (-LaurentPolynomial.T 2 * x.1, x.2)) ++
            (l.map fun x => (-x.1, i :: x.2)), fun m p f => ?_⟩
    rw [List.map_cons, tlTWord_cons, hl m p f, List.map_append, List.sum_append, List.map_map,
      List.map_map]
    clear hl
    induction l with
    | nil => simp
    | cons x xs ihx =>
      have hx : tlT m p (f i) * (x.1 • tlEWord (tlDelta laurentTUnit) m p (x.2.map f)) =
          (-LaurentPolynomial.T 2 * x.1) • tlEWord (tlDelta laurentTUnit) m p (x.2.map f) +
            (-x.1) • tlEWord (tlDelta laurentTUnit) m p ((i :: x.2).map f) := by
        rw [tlT, sub_mul, smul_mul_assoc, one_mul, smul_smul, mul_smul_comm, List.map_cons,
          tlEWord_cons, sub_eq_add_neg]
        exact congrArg _ (neg_smul x.1 _).symm
      simp only [List.map_cons, List.sum_cons, mul_add, Function.comp_apply] at ihx ⊢
      rw [ihx, hx]
      simp only [List.map_cons]
      abel

/-- The weighted trace of a finite sum over a list. -/
private lemma tlTrace_list_sum (m : ℕ) {α : Type} (ls : List α)
    (f : α → (p : ℕ) → Module.End (LaurentPolynomial ℤ) (HalfDiag m p → LaurentPolynomial ℤ)) :
    tlTrace (tlDelta laurentTUnit) m (fun p => (ls.map fun a => f a p).sum) =
      (ls.map fun a => tlTrace (tlDelta laurentTUnit) m (f a)).sum := by
  induction ls with
  | nil => simp [tlTrace, diagTrace]
  | cons a as iha => simp only [List.map_cons, List.sum_cons, tlTrace_add, iha]

/-- Markov shift identity for `tlTWord`: `tlTrace (n + 1) (shift w) = δ * tlTrace n w`. -/
lemma tlTrace_shift_T {n : ℕ} (hn : 1 ≤ n) (w : List (Fin (n - 1))) :
    tlTrace (tlDelta laurentTUnit) (n + 1) (fun p => tlTWord (n + 1) p (w.map shiftTLIdx)) =
      tlDelta laurentTUnit * tlTrace (tlDelta laurentTUnit) n (fun p => tlTWord n p w) := by
  obtain ⟨l, hl⟩ := tlTWord_expansion n w
  have h1 : ∀ p, tlTWord n p w =
      (l.map fun x => x.1 • tlEWord (tlDelta laurentTUnit) n p x.2).sum := fun p => by
    simpa using hl n p id
  have h2 := fun p => hl (n + 1) p shiftTLIdx
  simp only [h1, h2]
  refine (tlTrace_list_sum (n + 1) l fun x p =>
    x.1 • tlEWord (tlDelta laurentTUnit) (n + 1) p (x.2.map shiftTLIdx)).trans ?_
  refine Eq.trans ?_ (congrArg _ (tlTrace_list_sum n l fun x p =>
    x.1 • tlEWord (tlDelta laurentTUnit) n p x.2).symm)
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  rw [tlTrace_smul, tlTrace_smul, tlTrace_shift (tlDelta laurentTUnit) hn x.2]
  ring

/-- `tlTrace (n + 1) (E₀ * shift w) = tlTrace n w` for a word `w` in the `Tᵢ`. -/
private lemma tlTrace_E0_shift_T {n : ℕ} (hn : 1 ≤ n) (w : List (Fin (n - 1))) :
    tlTrace (tlDelta laurentTUnit) (n + 1)
      (fun p => tlE (tlDelta laurentTUnit) ⟨0, by omega⟩ * tlTWord (n + 1) p (w.map shiftTLIdx)) =
      tlTrace (tlDelta laurentTUnit) n (fun p => tlTWord n p w) := by
  obtain ⟨l, hl⟩ := tlTWord_expansion n w
  have h1 : ∀ p, tlTWord n p w =
      (l.map fun x => x.1 • tlEWord (tlDelta laurentTUnit) n p x.2).sum := fun p => by
    simpa using hl n p id
  have h2 := fun p => hl (n + 1) p shiftTLIdx
  simp only [h1, h2, ← List.sum_map_mul_left]
  refine (tlTrace_list_sum (n + 1) l fun x p => tlE (tlDelta laurentTUnit) ⟨0, by omega⟩ *
    (x.1 • tlEWord (tlDelta laurentTUnit) (n + 1) p (x.2.map shiftTLIdx))).trans ?_
  refine Eq.trans ?_ (tlTrace_list_sum n l fun x p =>
    x.1 • tlEWord (tlDelta laurentTUnit) n p x.2).symm
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [mul_smul_comm]
  rw [tlTrace_smul, tlTrace_smul, tlTrace_E0_shift (tlDelta laurentTUnit) n hn x.2]

/-- Markov `T₀`-reduction identity: `tlTrace (n + 1) (T₀ * shift w) = A⁴ * tlTrace n w`. -/
lemma tlTrace_T0_shift {n : ℕ} (hn : 1 ≤ n) (w : List (Fin (n - 1))) :
    tlTrace (tlDelta laurentTUnit) (n + 1)
      (fun p => tlT (n + 1) p ⟨0, by omega⟩ * tlTWord (n + 1) p (w.map shiftTLIdx)) =
      LaurentPolynomial.T 4 * tlTrace (tlDelta laurentTUnit) n (fun p => tlTWord n p w) := by
  simp only [tlT, sub_mul, smul_mul_assoc, one_mul]
  rw [tlTrace_sub, tlTrace_smul, tlTrace_shift_T hn w, tlTrace_E0_shift_T hn w]
  have hcoef : -LaurentPolynomial.T 2 * tlDelta laurentTUnit - 1 = LaurentPolynomial.T 4 := by
    have hδ : tlDelta laurentTUnit = -LaurentPolynomial.T 2 - LaurentPolynomial.T (-2) := by
      change -(LaurentPolynomial.T 1 ^ 2) - (LaurentPolynomial.T (-1) ^ 2) = _
      rw [pow_two, pow_two, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]; rfl
    have h4 : (LaurentPolynomial.T 2 * LaurentPolynomial.T 2 : LaurentPolynomial ℤ) =
        LaurentPolynomial.T 4 := by rw [← LaurentPolynomial.T_add]; rfl
    have h0 : (LaurentPolynomial.T 2 * LaurentPolynomial.T (-2) : LaurentPolynomial ℤ) = 1 := by
      rw [← LaurentPolynomial.T_add]; simp
    rw [hδ]; linear_combination h4 + h0
  linear_combination tlTrace (tlDelta laurentTUnit) n (fun p => tlTWord n p w) * hcoef

/-- Descending index list `[r - 1, r - 2, …, 0]` in `Fin (n - 1)` (for `r < n`). -/
def descTLIdx (n : ℕ) : (r : ℕ) → r < n → List (Fin (n - 1))
  | 0, _ => []
  | k + 1, hk => ⟨k, by omega⟩ :: descTLIdx n k (by omega)

/-- Canonical reduced word in `Fin (n - 1)` for a permutation `π : Equiv.Perm (Fin n)` matching
`Equiv.Perm.decomposeFin'`. -/
def tlPermWord : (n : ℕ) → Equiv.Perm (Fin n) → List (Fin (n - 1))
  | 0, _ => []
  | 1, _ => []
  | n + 2, π =>
    let pair := Equiv.Perm.decomposeFin' π
    descTLIdx (n + 2) pair.1.val pair.1.isLt ++
      List.map (β := Fin (n + 2 - 1)) shiftTLIdx (tlPermWord (n + 1) pair.2)

/-- Product of a word in a monoid `A` for generators `g : Fin (n - 1) → A`. -/
def heckeGenWord {A : Type*} [Monoid A] {n : ℕ} (g : Fin (n - 1) → A) (w : List (Fin (n - 1))) : A :=
  (w.map g).prod

lemma heckeGenWord_nil {A : Type*} [Monoid A] {n : ℕ} (g : Fin (n - 1) → A) :
    heckeGenWord g [] = 1 := rfl

lemma heckeGenWord_cons {A : Type*} [Monoid A] {n : ℕ} (g : Fin (n - 1) → A)
    (i : Fin (n - 1)) (w : List (Fin (n - 1))) :
    heckeGenWord g (i :: w) = g i * heckeGenWord g w := rfl

lemma heckeGenWord_append {A : Type*} [Monoid A] {n : ℕ} (g : Fin (n - 1) → A)
    (w₁ w₂ : List (Fin (n - 1))) :
    heckeGenWord g (w₁ ++ w₂) = heckeGenWord g w₁ * heckeGenWord g w₂ := by
  simp [heckeGenWord, List.map_append, List.prod_append]

/-- For `k + 1 < b`: `g k * (g (b-1) ⋯ g 0) = (g (b-1) ⋯ g 0) * g (k+1)`. -/
lemma heckeGenWord_mul_descTLIdx {A : Type*} [Monoid A] {n : ℕ} (g : Fin (n - 1) → A)
    (hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val → g i * g j * g i = g j * g i * g j)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → g i * g j = g j * g i)
    (b : ℕ) (hb : b < n) (k : ℕ) (hkb : k + 1 < b) :
    g ⟨k, by omega⟩ * heckeGenWord g (descTLIdx n b hb) =
      heckeGenWord g (descTLIdx n b hb) * g ⟨k + 1, by omega⟩ := by
  induction b with
  | zero => omega
  | succ m ihm =>
    by_cases hkm : k + 1 = m
    · subst hkm
      have hk1 : k < n := by omega
      have hdesc : descTLIdx n (k + 1 + 1) hb =
          ⟨k + 1, by omega⟩ :: ⟨k, by omega⟩ :: descTLIdx n k hk1 := rfl
      rw [hdesc, heckeGenWord_cons, heckeGenWord_cons]
      have hcomm_tail : g ⟨k + 1, by omega⟩ * heckeGenWord g (descTLIdx n k hk1) =
          heckeGenWord g (descTLIdx n k hk1) * g ⟨k + 1, by omega⟩ := by
        have haux : ∀ (r : ℕ) (hr : r ≤ k),
            g ⟨k + 1, by omega⟩ * heckeGenWord g (descTLIdx n r (by omega)) =
              heckeGenWord g (descTLIdx n r (by omega)) * g ⟨k + 1, by omega⟩ := by
          intro r; induction r with
          | zero => intro _; simp [descTLIdx, heckeGenWord]
          | succ r' ihr' =>
            intro hr'
            simp only [descTLIdx, heckeGenWord_cons]
            rw [← mul_assoc, ← hcomm ⟨r', by omega⟩ ⟨k + 1, by omega⟩ (show r' + 2 ≤ k + 1 by omega),
              mul_assoc, ihr' (by omega), ← mul_assoc]
        exact haux k le_rfl
      calc g ⟨k, by omega⟩ * (g ⟨k + 1, by omega⟩ * (g ⟨k, by omega⟩ * heckeGenWord g (descTLIdx n k hk1)))
          = (g ⟨k, by omega⟩ * g ⟨k + 1, by omega⟩ * g ⟨k, by omega⟩) *
              heckeGenWord g (descTLIdx n k hk1) := by simp only [mul_assoc]
        _ = (g ⟨k + 1, by omega⟩ * g ⟨k, by omega⟩ * g ⟨k + 1, by omega⟩) *
              heckeGenWord g (descTLIdx n k hk1) := by rw [hbraid ⟨k, by omega⟩ ⟨k + 1, by omega⟩ rfl]
        _ = g ⟨k + 1, by omega⟩ * g ⟨k, by omega⟩ *
              (g ⟨k + 1, by omega⟩ * heckeGenWord g (descTLIdx n k hk1)) := by simp only [mul_assoc]
        _ = g ⟨k + 1, by omega⟩ * (g ⟨k, by omega⟩ * heckeGenWord g (descTLIdx n k hk1)) *
              g ⟨k + 1, by omega⟩ := by rw [hcomm_tail]; simp only [mul_assoc]
    · simp only [descTLIdx, heckeGenWord_cons]
      rw [← mul_assoc, hcomm ⟨k, by omega⟩ ⟨m, by omega⟩ (show k + 2 ≤ m by omega),
        mul_assoc, ihm (by omega) (by omega), ← mul_assoc]

/-- For `a ≤ b`: `desc(a) * shift(desc(b)) * g 0 = desc(b + 1) * shift(desc(a))`. -/
private lemma heckeGenWord_desc_shift_mul_0 {A : Type*} [Monoid A] {n : ℕ} (hn : 2 ≤ n)
    (g : Fin (n - 1) → A)
    (hbraid : ∀ i j : Fin (n - 1), i.val + 1 = j.val → g i * g j * g i = g j * g i * g j)
    (hcomm : ∀ i j : Fin (n - 1), i.val + 2 ≤ j.val → g i * g j = g j * g i)
    (a b : ℕ) (hab : a ≤ b) (hb : b + 1 < n) :
    heckeGenWord g (descTLIdx n a (by omega)) *
      heckeGenWord g ((descTLIdx (n - 1) b (by omega)).map shiftTLIdx) * g ⟨0, by omega⟩ =
    heckeGenWord g (descTLIdx n (b + 1) hb) *
      heckeGenWord g ((descTLIdx (n - 1) a (by omega)).map shiftTLIdx) := by
  induction a with
  | zero =>
    simp only [descTLIdx, List.map_nil, heckeGenWord_nil, one_mul, mul_one]
    have haux : ∀ (r : ℕ) (hr : r + 1 < n),
        heckeGenWord g ((descTLIdx (n - 1) r (by omega)).map shiftTLIdx) * g ⟨0, by omega⟩ =
          heckeGenWord g (descTLIdx n (r + 1) hr) := by
      intro r; induction r with
      | zero => intro _; simp [descTLIdx, heckeGenWord]
      | succ r' ihr' =>
        intro hr'
        simp only [descTLIdx, List.map_cons, heckeGenWord_cons, mul_assoc]
        rw [ihr' (by omega)]; rfl
    exact haux b hb
  | succ a' iha =>
    simp only [descTLIdx, heckeGenWord_cons, mul_assoc]
    rw [← mul_assoc (heckeGenWord g (descTLIdx n a' (by omega))), iha (by omega)]
    rw [← mul_assoc, heckeGenWord_mul_descTLIdx g hbraid hcomm (b + 1) hb a' (by omega), mul_assoc]
    simp only [descTLIdx, List.map_cons, heckeGenWord_cons, mul_assoc]
    rfl

/-- The word of the permutation `0 ↦ x`, `j + 1 ↦ x.succAbove (σ j)`. -/
private lemma tlPermWord_symm {n : ℕ} (x : Fin (n + 2)) (σ : Equiv.Perm (Fin (n + 1))) :
    tlPermWord (n + 2) (Equiv.Perm.decomposeFin'Symm x σ) =
      descTLIdx (n + 2) x.val x.isLt ++
        List.map (β := Fin (n + 2 - 1)) shiftTLIdx (tlPermWord (n + 1) σ) := by
  have h : Equiv.Perm.decomposeFin' (Equiv.Perm.decomposeFin'Symm x σ) = (x, σ) :=
    Equiv.Perm.decomposeFin'.apply_symm_apply (x, σ)
  have hgen : ∀ q : Fin (n + 2) × Equiv.Perm (Fin (n + 1)),
      Equiv.Perm.decomposeFin' (Equiv.Perm.decomposeFin'Symm x σ) = q →
      tlPermWord (n + 2) (Equiv.Perm.decomposeFin'Symm x σ) =
        descTLIdx (n + 2) q.1.val q.1.isLt ++
          List.map (β := Fin (n + 2 - 1)) shiftTLIdx (tlPermWord (n + 1) q.2) := by
    rintro q rfl; rfl
  exact hgen _ h

/-- The two ways of skipping the values `x ≤ y` and `y + 1` agree. -/
private lemma succAbove_succAbove_swap {k : ℕ} (x : Fin (k + 3)) (y : Fin (k + 2))
    (hxy : x.val ≤ y.val) (r : Fin (k + 1)) :
    x.succAbove (y.succAbove r) =
      (⟨y.val + 1, by omega⟩ : Fin (k + 3)).succAbove
        ((⟨x.val, by omega⟩ : Fin (k + 2)).succAbove r) := by
  apply Fin.ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

/-- Swapping the first two values, when they are in increasing order. -/
private lemma decomposeFin'Symm_mul_adjSwap_zero {k : ℕ} (x : Fin (k + 3)) (y : Fin (k + 2))
    (ρ : Equiv.Perm (Fin (k + 1))) (hxy : x.val ≤ y.val) (h0 : 0 < k + 3 - 1) :
    Equiv.Perm.decomposeFin'Symm x (Equiv.Perm.decomposeFin'Symm y ρ) *
        adjSwap (n := k + 3) ⟨0, h0⟩ =
      Equiv.Perm.decomposeFin'Symm ⟨y.val + 1, by omega⟩
        (Equiv.Perm.decomposeFin'Symm ⟨x.val, by omega⟩ ρ) := by
  have hs : adjSwap (n := k + 3) ⟨0, h0⟩ = Equiv.swap 0 (Fin.succ 0) := rfl
  rw [hs]
  refine Equiv.ext fun u => ?_
  rw [Equiv.Perm.mul_apply]
  refine Fin.cases ?_ (fun u' => ?_) u
  · rw [Equiv.swap_apply_left, Equiv.Perm.decomposeFin'Symm_succ,
      Equiv.Perm.decomposeFin'Symm_zero, Equiv.Perm.decomposeFin'Symm_zero]
    apply Fin.ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
    rw [ite_eq_right (by omega), Fin.val_succ]
  · refine Fin.cases ?_ (fun u'' => ?_) u'
    · rw [Equiv.swap_apply_right, Equiv.Perm.decomposeFin'Symm_succ,
        Equiv.Perm.decomposeFin'Symm_zero, Equiv.Perm.decomposeFin'Symm_zero]
      apply Fin.ext
      simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
      rw [ite_eq_left (by omega), Fin.val_castSucc]
    · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
        (fun h => Fin.succ_ne_zero _ (Fin.succ_injective _ h))]
      simp only [Equiv.Perm.decomposeFin'Symm_succ]
      exact succAbove_succAbove_swap x y hxy (ρ u'')

/-- A later adjacent swap acts on the second component of the decomposition. -/
private lemma decomposeFin'Symm_mul_adjSwap_shift {m : ℕ} (x : Fin (m + 2))
    (σ : Equiv.Perm (Fin (m + 1))) (j : Fin (m + 1 - 1)) :
    Equiv.Perm.decomposeFin'Symm x σ * adjSwap (n := m + 2) (shiftTLIdx j) =
      Equiv.Perm.decomposeFin'Symm x (σ * adjSwap j) := by
  have hs : adjSwap (n := m + 2) (shiftTLIdx j) =
      Equiv.swap (Fin.succ ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩)
        (Fin.succ ⟨j.val + 1, Nat.succ_lt_of_lt_pred j.isLt⟩) := rfl
  rw [hs]
  refine Equiv.ext fun u => ?_
  rw [Equiv.Perm.mul_apply]
  refine Fin.cases ?_ (fun u' => ?_) u
  · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _).symm (Fin.succ_ne_zero _).symm,
      Equiv.Perm.decomposeFin'Symm_zero, Equiv.Perm.decomposeFin'Symm_zero]
  · rw [← (Fin.succ_injective (m + 1)).map_swap, Equiv.Perm.decomposeFin'Symm_succ,
      Equiv.Perm.decomposeFin'Symm_succ, Equiv.Perm.mul_apply]
    rfl

/-- Length-increasing case of the multiplication rule for the first generator. -/
private lemma heckeGenWord_permWord_mul_zero {A : Type*} [Monoid A] {k : ℕ}
    (g : Fin (k + 3 - 1) → A) (h0 : 0 < k + 3 - 1)
    (hbraid : ∀ i j : Fin (k + 3 - 1), i.val + 1 = j.val → g i * g j * g i = g j * g i * g j)
    (hcomm : ∀ i j : Fin (k + 3 - 1), i.val + 2 ≤ j.val → g i * g j = g j * g i)
    (x : Fin (k + 3)) (y : Fin (k + 2)) (ρ : Equiv.Perm (Fin (k + 1))) (hxy : x.val ≤ y.val) :
    heckeGenWord g (tlPermWord (k + 3)
        (Equiv.Perm.decomposeFin'Symm x (Equiv.Perm.decomposeFin'Symm y ρ))) * g ⟨0, h0⟩ =
      heckeGenWord g (tlPermWord (k + 3)
        (Equiv.Perm.decomposeFin'Symm x (Equiv.Perm.decomposeFin'Symm y ρ) *
          adjSwap (n := k + 3) ⟨0, h0⟩)) := by
  have hcomm_rho : ∀ w : List (Fin (k + 1 - 1)),
      heckeGenWord g (List.map (β := Fin (k + 3 - 1)) shiftTLIdx
          (List.map (β := Fin (k + 2 - 1)) shiftTLIdx w)) * g ⟨0, h0⟩ =
        g ⟨0, h0⟩ * heckeGenWord g (List.map (β := Fin (k + 3 - 1)) shiftTLIdx
          (List.map (β := Fin (k + 2 - 1)) shiftTLIdx w)) := by
    intro w
    induction w with
    | nil => simp [heckeGenWord]
    | cons e ws ihw =>
      simp only [List.map_cons, heckeGenWord_cons]
      rw [mul_assoc, ihw, ← mul_assoc, ← mul_assoc,
        hcomm ⟨0, h0⟩ _ (show 0 + 2 ≤ e.val + 1 + 1 by omega)]
  rw [decomposeFin'Symm_mul_adjSwap_zero x y ρ hxy h0]
  simp only [tlPermWord_symm, List.map_append, heckeGenWord_append]
  rw [mul_assoc, mul_assoc, hcomm_rho, ← mul_assoc, ← mul_assoc, ← mul_assoc]
  congr 1
  exact heckeGenWord_desc_shift_mul_0 (by omega) g hbraid hcomm x.val y.val hxy (by omega)

/-- Right multiplication of `tlPermWord` by any Hecke-relation generators `g : Fin (n - 1) → A`. -/
lemma heckeGenWord_permWord_mul {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (z : R) :
    ∀ (n : ℕ) (g : Fin (n - 1) → A),
      (∀ i, g i * g i = 1 + z • g i) →
      (∀ i j, i.val + 1 = j.val → g i * g j * g i = g j * g i * g j) →
      (∀ i j, i.val + 2 ≤ j.val → g i * g j = g j * g i) →
      ∀ (π : Equiv.Perm (Fin n)) (i : Fin (n - 1)),
        heckeGenWord g (tlPermWord n π) * g i =
          heckeGenWord g (tlPermWord n (π * adjSwap i)) +
            if π ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ < π ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ then
              z • heckeGenWord g (tlPermWord n π)
            else 0 := by
  -- The length-decreasing case follows from the increasing one and the quadratic relation.
  have hdown : ∀ (n : ℕ) (g : Fin (n - 1) → A), (∀ i, g i * g i = 1 + z • g i) →
      ∀ (π : Equiv.Perm (Fin n)) (i : Fin (n - 1)),
        heckeGenWord g (tlPermWord n (π * adjSwap i)) * g i = heckeGenWord g (tlPermWord n π) →
        heckeGenWord g (tlPermWord n π) * g i = heckeGenWord g (tlPermWord n (π * adjSwap i)) +
          z • heckeGenWord g (tlPermWord n π) := by
    intro n g hsq π i h
    rw [← h, mul_assoc, hsq, mul_add, mul_one, mul_smul_comm]
  intro n
  induction n with
  | zero => intro _ _ _ _ _ i; exact Fin.elim0 i
  | succ m ihm =>
    cases m with
    | zero => intro _ _ _ _ _ i; exact Fin.elim0 i
    | succ m =>
      intro g hsq hbraid hcomm π i
      obtain ⟨⟨x, σ⟩, rfl⟩ := Equiv.Perm.decomposeFin'.symm.surjective π
      rw [Equiv.Perm.decomposeFin'_symm]
      obtain ⟨i, hi⟩ := i
      cases i with
      | zero =>
        cases m with
        | zero =>
          obtain rfl : σ = 1 := Equiv.ext fun u => Subsingleton.elim (α := Fin 1) _ _
          have h01 : Equiv.Perm.decomposeFin'Symm (0 : Fin 2) (1 : Equiv.Perm (Fin 1)) *
              adjSwap (n := 2) ⟨0, hi⟩ = Equiv.Perm.decomposeFin'Symm 1 1 := by
            ext u; fin_cases u <;> rfl
          have hw : heckeGenWord g (tlPermWord 2
              (Equiv.Perm.decomposeFin'Symm (0 : Fin 2) (1 : Equiv.Perm (Fin 1)))) * g ⟨0, hi⟩ =
              heckeGenWord g (tlPermWord 2 (Equiv.Perm.decomposeFin'Symm (1 : Fin 2) 1)) := by
            rw [tlPermWord_symm, tlPermWord_symm]
            simp [descTLIdx, tlPermWord, heckeGenWord]
          have hx01 : ∀ x : Fin 2, x = 0 ∨ x = 1 := by decide
          have hlt0 : ∀ h h', ¬ (Equiv.Perm.decomposeFin'Symm (0 : Fin 2) (1 : Equiv.Perm (Fin 1))
              ⟨0 + 1, h⟩ < Equiv.Perm.decomposeFin'Symm (0 : Fin 2) (1 : Equiv.Perm (Fin 1))
              ⟨0, h'⟩) := fun _ _ => show ¬ ((0 : Fin 2).succAbove (0 : Fin 1) < 0) by decide
          have hlt1 : ∀ h h', Equiv.Perm.decomposeFin'Symm (1 : Fin 2) (1 : Equiv.Perm (Fin 1))
              ⟨0 + 1, h⟩ < Equiv.Perm.decomposeFin'Symm (1 : Fin 2) (1 : Equiv.Perm (Fin 1))
              ⟨0, h'⟩ := fun _ _ => show (1 : Fin 2).succAbove (0 : Fin 1) < 1 by decide
          obtain rfl | rfl := hx01 x
          · rw [ite_eq_right (hlt0 _ _), add_zero]
            exact hw.trans (congrArg (fun τ => heckeGenWord g (tlPermWord 2 τ)) h01.symm)
          · rw [ite_eq_left (hlt1 _ _)]
            have h10 : Equiv.Perm.decomposeFin'Symm (1 : Fin 2) (1 : Equiv.Perm (Fin 1)) *
                adjSwap (n := 2) ⟨0, hi⟩ = Equiv.Perm.decomposeFin'Symm 0 1 := by
              rw [← h01, mul_assoc]
              simp [adjSwap]
            exact hdown 2 g hsq _ _
              ((congrArg (fun τ => heckeGenWord g (tlPermWord 2 τ) * g ⟨0, hi⟩) h10).trans hw)
        | succ k =>
          obtain ⟨⟨y, ρ⟩, rfl⟩ := Equiv.Perm.decomposeFin'.symm.surjective σ
          rw [Equiv.Perm.decomposeFin'_symm]
          have hv0 : ∀ h, Equiv.Perm.decomposeFin'Symm x (Equiv.Perm.decomposeFin'Symm y ρ)
              ⟨0, h⟩ = x := fun _ => rfl
          have hv1 : ∀ h, Equiv.Perm.decomposeFin'Symm x (Equiv.Perm.decomposeFin'Symm y ρ)
              ⟨0 + 1, h⟩ = x.succAbove y := fun _ => rfl
          rw [hv0, hv1]
          by_cases hxy : x.val ≤ y.val
          · rw [ite_eq_right, add_zero]
            · exact heckeGenWord_permWord_mul_zero g hi hbraid hcomm x y ρ hxy
            · simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
              rw [ite_eq_right (by omega), Fin.val_succ]
              omega
          · rw [ite_eq_left]
            · have hback := decomposeFin'Symm_mul_adjSwap_zero (⟨y.val, by omega⟩ : Fin (k + 3))
                (⟨x.val - 1, by omega⟩ : Fin (k + 2)) ρ (show y.val ≤ x.val - 1 by omega) hi
              have hx : (⟨x.val - 1 + 1, by omega⟩ : Fin (k + 3)) = x := Fin.ext (by simp; omega)
              rw [show (⟨(⟨x.val - 1, by omega⟩ : Fin (k + 2)).val + 1, by omega⟩ : Fin (k + 3)) = x
                from hx] at hback
              have hup := heckeGenWord_permWord_mul_zero g hi hbraid hcomm
                (⟨y.val, by omega⟩ : Fin (k + 3)) (⟨x.val - 1, by omega⟩ : Fin (k + 2)) ρ
                (show y.val ≤ x.val - 1 by omega)
              rw [hback] at hup
              refine hdown (k + 3) g hsq _ _ ?_
              rw [← hup, ← hback, mul_assoc]
              simp [adjSwap]
            · simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
              rw [ite_eq_left (by omega), Fin.val_castSucc]
              omega
      | succ j =>
        have hj : j < m + 1 - 1 := by omega
        have hih := ihm (fun e => g (shiftTLIdx e)) (fun e => hsq _)
          (fun e₁ e₂ he => hbraid _ _ (show e₁.val + 1 + 1 = e₂.val + 1 by omega))
          (fun e₁ e₂ he => hcomm _ _ (show e₁.val + 1 + 2 ≤ e₂.val + 1 by omega)) σ ⟨j, hj⟩
        have hmap : ∀ w : List (Fin (m + 1 - 1)),
            heckeGenWord g (List.map (β := Fin (m + 2 - 1)) shiftTLIdx w) =
              heckeGenWord (fun e => g (shiftTLIdx e)) w := by
          intro w; simp only [heckeGenWord, List.map_map]; rfl
        have hswap := decomposeFin'Symm_mul_adjSwap_shift x σ ⟨j, hj⟩
        have hv0 : ∀ h, Equiv.Perm.decomposeFin'Symm x σ ⟨j + 1, h⟩ =
            x.succAbove (σ ⟨j, by omega⟩) := fun _ => rfl
        have hv1 : ∀ h, Equiv.Perm.decomposeFin'Symm x σ ⟨j + 1 + 1, h⟩ =
            x.succAbove (σ ⟨j + 1, by omega⟩) := fun _ => rfl
        rw [hv0, hv1, show adjSwap (n := m + 1 + 1) ⟨j + 1, hi⟩ =
          adjSwap (n := m + 2) (shiftTLIdx ⟨j, hj⟩) from rfl, hswap]
        simp only [tlPermWord_symm, heckeGenWord_append, hmap, Fin.succAbove_lt_succAbove_iff]
        rw [mul_assoc]
        refine (congrArg _ hih).trans ?_
        rw [mul_add, mul_ite, mul_zero, mul_smul_comm]
        rfl

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid
