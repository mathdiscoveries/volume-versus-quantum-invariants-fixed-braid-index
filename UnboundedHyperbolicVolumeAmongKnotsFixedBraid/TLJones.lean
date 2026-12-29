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
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.TLHecke

/-!
# The Jones polynomial from Temperley–Lieb cell modules (Lemmas 5.3 and 5.5)

For a complex unit `A` with `A⁴ ≠ 1` and `n ≥ 1`, the weighted trace `tlTrace` is `tlDelta A` times the
Jones–Ocneanu trace at `a = A⁻⁴`, `z = A⁻² - A²` (`tlTrace_ocneanuTrace_C`). Consequently, if also `A⁴ ≠ -1`, two
`n`-braid words whose permutations are single cycles, which act equally on every `W_{n,p}` and have equal
values `(-A⁻³) ^ e(w)`, close to knots with the same Jones value at `A⁻⁴`, given `HOMFLYIsotopyInvariance`
(`jonesEvalKnot_eq_of_tlCellRep_eq`).
-/

@[expose] public section

noncomputable section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid

open scoped Classical LaurentPolynomial
/-! ## 1. Lemma 5.3 & 5.5: Complex evaluation `homflyEvalTL` and Jones evaluation invariance -/

/-- Ring homomorphism `ℤ[A, A⁻¹] →+* ℂ` evaluating `A ↦ A₀ : ℂˣ`. -/
noncomputable def laurentEvalComplex (A : ℂˣ) : LaurentPolynomial ℤ →+* ℂ :=
  LaurentPolynomial.eval₂ (Int.castRingHom ℂ) A

@[simp]
lemma laurentEvalComplex_T (A : ℂˣ) (k : ℤ) :
    laurentEvalComplex A (LaurentPolynomial.T k) = (A : ℂ) ^ k := by
  unfold laurentEvalComplex
  rw [LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val]

@[simp]
lemma laurentEvalComplex_C (A : ℂˣ) (c : ℤ) :
    laurentEvalComplex A (LaurentPolynomial.C c) = (c : ℂ) := by
  unfold laurentEvalComplex
  rw [LaurentPolynomial.eval₂_C]; rfl

lemma laurentEvalComplex_eq_laurentEvalC (A : ℂˣ) (p : LaurentPolynomial ℤ) :
    laurentEvalComplex A p = laurentEvalC p (A : ℂ) := by
  induction p using LaurentPolynomial.induction_on' with
  | C_mul_T k c =>
    rw [map_mul, laurentEvalComplex_C, laurentEvalComplex_T]
    unfold laurentEvalC
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
      Finsupp.sum_single_index (by simp)]
  | add f g hf hg =>
    rw [map_add, hf, hg]
    unfold laurentEvalC
    rw [AddMonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)]

/-- Ring homomorphism `HomflyRing →+* ℂ` evaluating `a ↦ A⁻⁴` and `z ↦ A⁻² - A²` (for `A⁴ ≠ 1`). -/
noncomputable def homflyEvalTL (A : ℂˣ) (hA4p : (A : ℂ) ^ 4 ≠ 1) : HomflyRing →+* ℂ :=
  have hz_ne : (A : ℂ) ^ (-2 : ℤ) - (A : ℂ) ^ (2 : ℤ) ≠ 0 := by
    intro h0
    have h1 : (A : ℂ) ^ (-2 : ℤ) = (A : ℂ) ^ (2 : ℤ) := sub_eq_zero.mp h0
    have hmul := congrArg (· * (A : ℂ) ^ (2 : ℤ)) h1
    rw [← zpow_add₀ A.ne_zero, ← zpow_add₀ A.ne_zero] at hmul
    norm_num at hmul
    exact hA4p hmul.symm
  LaurentPolynomial.eval₂ (laurentEvalComplex (A ^ (-4 : ℤ))) (Units.mk0 _ hz_ne)

lemma homflyEvalTL_C (A : ℂˣ) (hA4p : (A : ℂ) ^ 4 ≠ 1) (p : LaurentPolynomial ℤ) :
    homflyEvalTL A hA4p (LaurentPolynomial.C p) = laurentEvalC p ((A : ℂ) ^ (-4 : ℤ)) := by
  unfold homflyEvalTL
  rw [LaurentPolynomial.eval₂_C, laurentEvalComplex_eq_laurentEvalC, Units.val_zpow_eq_zpow_val]

lemma homflyEvalTL_T (A : ℂˣ) (hA4p : (A : ℂ) ^ 4 ≠ 1) (k : ℤ) :
    homflyEvalTL A hA4p (LaurentPolynomial.T k) = ((A : ℂ) ^ (-2 : ℤ) - (A : ℂ) ^ (2 : ℤ)) ^ k := by
  unfold homflyEvalTL
  rw [LaurentPolynomial.eval₂_T, Units.val_zpow_eq_zpow_val]; rfl

/-- On any single-cycle braid word `w`, `homflyEvalTL A hA4p (homflyBraid w)` equals
`laurentEvalC (jonesOfHOMFLY (homflyBraid w)) (A⁻⁴)`. -/
lemma homflyEvalTL_homflyBraid_eq_jones {n : ℕ} (hn : 1 ≤ n) {w : BraidWord n}
    (hCyc : IsSingleCycle (wordPerm w)) (A : ℂˣ) (hA4p : (A : ℂ) ^ 4 ≠ 1) :
    homflyEvalTL A hA4p (homflyBraid w) =
      laurentEvalC (jonesOfHOMFLY (homflyBraid w)) ((A : ℂ) ^ (-4 : ℤ)) := by
  have hP : homflyBraid w = (homflyBraid w).coeff.sum fun k p =>
      LaurentPolynomial.C p * LaurentPolynomial.T k := by
    ext k
    simp only [Finsupp.sum, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
    by_cases hmem : k ∈ (homflyBraid w).coeff.support
    · rw [Finset.sum_eq_single k]
      · rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single,
          Finsupp.single_eq_same]
      · intro m _ hne
        rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
        simp [hne]
      · intro h; exact False.elim (h hmem)
    · rw [Finsupp.notMem_support_iff.mp hmem]
      symm; refine Finset.sum_eq_zero fun m hm => ?_
      have hne : m ≠ k := fun h => hmem (h ▸ hm)
      rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
      simp [hne]
  rw [← Units.val_zpow_eq_zpow_val A (-4), ← laurentEvalComplex_eq_laurentEvalC (A ^ (-4 : ℤ))]
  conv_lhs => rw [hP]
  unfold jonesOfHOMFLY
  rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hsupp := homflyBraid_z_support hn hCyc k (Finsupp.mem_support_iff.mp hk)
  simp only [hsupp, and_self, ↓reduceIte, map_mul, map_pow, homflyEvalTL_C, homflyEvalTL_T]
  rw [laurentEvalComplex_eq_laurentEvalC, Units.val_zpow_eq_zpow_val]
  congr 1
  have hzSq : laurentEvalComplex (A ^ (-4 : ℤ)) (LaurentPolynomial.T 1 - 2 + LaurentPolynomial.T (-1)) =
      ((A : ℂ) ^ (-2 : ℤ) - (A : ℂ) ^ (2 : ℤ)) ^ 2 := by
    simp only [map_add, map_sub, map_ofNat, laurentEvalComplex_T, Units.val_zpow_eq_zpow_val]
    have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
    have h1 : ((A : ℂ) ^ (-4 : ℤ)) ^ (1 : ℤ) = ((A : ℂ) ^ (-2 : ℤ)) ^ 2 := by
      rw [zpow_one, ← zpow_natCast, ← zpow_mul]; norm_num
    have h2 : ((A : ℂ) ^ (-4 : ℤ)) ^ (-1 : ℤ) = ((A : ℂ) ^ (2 : ℤ)) ^ 2 := by
      rw [← zpow_mul, ← zpow_natCast, ← zpow_mul]; norm_num
    have h3 : (A : ℂ) ^ (-2 : ℤ) * (A : ℂ) ^ (2 : ℤ) = 1 := by
      rw [← zpow_add₀ hA0]; simp
    rw [h1, h2]; linear_combination 2 * h3
  rw [hzSq]
  have hk2 : k = 2 * ((k / 2).toNat : ℤ) := by omega
  conv_lhs => rw [hk2, zpow_mul, zpow_natCast]
  rw [show (((A : ℂ) ^ (-2 : ℤ) - (A : ℂ) ^ (2 : ℤ)) ^ (2 : ℤ)) =
      ((A : ℂ) ^ (-2 : ℤ) - (A : ℂ) ^ (2 : ℤ)) ^ 2 from by norm_cast]

/-- Complex Temperley–Lieb Hecke generator `Tᵢ = -A · Sᵢ` on `W_{n, p}(ℂ)`. -/
noncomputable def tlT_C (A : ℂˣ) (n p : ℕ) (i : Fin (n - 1)) :
    Module.End ℂ (HalfDiag n p → ℂ) :=
  (-(A : ℂ)) • (tlCellRep A n p (sigma i) : Module.End ℂ (HalfDiag n p → ℂ))

/-- Complex inverse Temperley–Lieb Hecke generator `Tᵢ⁻¹ = -A⁻¹ · Sᵢ⁻¹` on `W_{n, p}(ℂ)`. -/
noncomputable def tlTInv_C (A : ℂˣ) (n p : ℕ) (i : Fin (n - 1)) :
    Module.End ℂ (HalfDiag n p → ℂ) :=
  (-((A⁻¹ : ℂˣ) : ℂ)) • (((tlCellRep A n p (sigma i))⁻¹ : (Module.End ℂ (HalfDiag n p → ℂ))ˣ) :
    Module.End ℂ (HalfDiag n p → ℂ))

lemma tlT_C_sq (A : ℂˣ) (n p : ℕ) (i : Fin (n - 1)) :
    tlT_C A n p i * tlT_C A n p i =
      1 + ((A : ℂ) ^ (-2 : ℤ) - (A : ℂ) ^ (2 : ℤ)) • tlT_C A n p i := by
  have hAA : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hinv_eq : ((A⁻¹ : ℂˣ) : ℂ) = (A : ℂ)⁻¹ := Units.val_inv_eq_inv_val A
  have hT : tlT_C A n p i = (-(A : ℂ) ^ 2) • (1 : Module.End ℂ _) - tlE (tlDelta A) i := by
    unfold tlT_C; rw [tlCellRep_sigma]
    change (-(A : ℂ)) • ((A : ℂ) • (1 : Module.End ℂ _) + ((A⁻¹ : ℂˣ) : ℂ) • tlE (tlDelta A) i) = _
    rw [smul_add, smul_smul, smul_smul, neg_mul, neg_mul, hAA, ← sq, neg_one_smul, sub_eq_add_neg]
  have hTinv : tlTInv_C A n p i = (-((A⁻¹ : ℂˣ) : ℂ) ^ 2) • (1 : Module.End ℂ _) - tlE (tlDelta A) i := by
    unfold tlTInv_C; rw [tlCellRep_sigma]
    change (-((A⁻¹ : ℂˣ) : ℂ)) • (((A⁻¹ : ℂˣ) : ℂ) • (1 : Module.End ℂ _) + (A : ℂ) • tlE (tlDelta A) i) = _
    rw [smul_add, smul_smul, smul_smul, neg_mul, neg_mul, mul_comm ((A⁻¹ : ℂˣ) : ℂ) (A : ℂ), hAA, ← sq,
      neg_one_smul, sub_eq_add_neg]
  have hsub : tlT_C A n p i - tlTInv_C A n p i = ((A : ℂ) ^ (-2 : ℤ) - (A : ℂ) ^ (2 : ℤ)) • 1 := by
    rw [hT, hTinv, sub_sub_sub_cancel_right]
    refine (sub_smul _ _ _).symm.trans ?_
    congr 1
    have h1 : ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = (A : ℂ) ^ (-2 : ℤ) := by
      rw [hinv_eq, inv_pow, ← zpow_natCast, ← zpow_neg]; rfl
    have h2 : (A : ℂ) ^ 2 = (A : ℂ) ^ (2 : ℤ) := by norm_cast
    rw [h1, h2]; ring
  have hmul : tlTInv_C A n p i * tlT_C A n p i = 1 := by
    unfold tlTInv_C tlT_C
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one]
    rw [neg_mul_neg, mul_comm ((A⁻¹ : ℂˣ) : ℂ), hAA, one_smul]
  have h := congrArg (· * tlT_C A n p i) hsub
  rw [sub_mul, smul_mul_assoc, one_mul, hmul] at h
  exact eq_add_of_sub_eq' h

lemma tlT_C_braid (A : ℂˣ) (n p : ℕ) (i j : Fin (n - 1)) (hij : i.val + 1 = j.val) :
    tlT_C A n p i * tlT_C A n p j * tlT_C A n p i =
      tlT_C A n p j * tlT_C A n p i * tlT_C A n p j := by
  unfold tlT_C
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← Units.val_mul, ← map_mul]
  rw [sigma_braid_rel i j hij]

lemma tlT_C_comm (A : ℂˣ) (n p : ℕ) (i j : Fin (n - 1)) (hij : i.val + 2 ≤ j.val) :
    tlT_C A n p i * tlT_C A n p j = tlT_C A n p j * tlT_C A n p i := by
  unfold tlT_C
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul, ← Units.val_mul, ← map_mul]
  rw [sigma_comm_rel i j hij]

/-- Base change of `diagTrace` and `tlTrace` along `laurentEvalComplex A` on `tlTWord`. -/
private lemma tlTrace_tlTWord_C_map (A : ℂˣ) (n : ℕ) (w : List (Fin (n - 1))) :
    laurentEvalComplex A (tlTrace (tlDelta laurentTUnit) n (fun p => tlTWord n p w)) =
      tlTrace (tlDelta A) n (fun p => heckeGenWord (tlT_C A n p) w) := by
  have hAmap : Units.map (laurentEvalComplex A).toMonoidHom laurentTUnit = A := by
    apply Units.ext; exact (laurentEvalComplex_T A 1).trans (zpow_one _)
  have hδ : laurentEvalComplex A (tlDelta laurentTUnit) = tlDelta A := by
    simp [tlDelta, map_sub, map_neg, laurentTUnit]
  have hcheb : ∀ p, laurentEvalComplex A (cheb (tlDelta laurentTUnit) p) = cheb (tlDelta A) p := by
    intro p; induction p using Nat.strongRecOn with
    | ind p ih =>
      match p with
      | 0 => simp [cheb]
      | 1 => simp [cheb, hδ]
      | k + 2 =>
        simp only [cheb, map_sub, map_mul, hδ, ih (k + 1) (by omega), ih k (by omega)]
  have hmat : ∀ (p : ℕ) (u v : HalfDiag n p),
      laurentEvalComplex A ((tlTWord n p w (hdBasis u)) v) =
        ((heckeGenWord (tlT_C A n p) w) (hdBasis u)) v := by
    intro p
    induction w with
    | nil =>
      intro u v; simp only [tlTWord_nil, heckeGenWord_nil, Module.End.one_apply, hdBasis]
      split_ifs <;> simp
    | cons i ws ih =>
      intro u v
      simp only [tlTWord_cons, heckeGenWord_cons, Module.End.mul_apply]
      rw [hd_vec_eq_sum_basis (tlTWord n p ws (hdBasis u)),
        hd_vec_eq_sum_basis (heckeGenWord (tlT_C A n p) ws (hdBasis u)),
        map_sum, map_sum]
      simp only [Finset.sum_apply, map_sum, map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [ih u x]
      congr 1
      rw [tlT_eq_negA_smul_S, tlT_C]
      simp only [LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul, map_mul, map_neg,
        laurentEvalComplex_T, zpow_one]
      congr 1
      have hrep := tlCellRep_map (laurentEvalComplex A) laurentTUnit (sigma i) x v
      rwa [hAmap] at hrep
  unfold tlTrace
  rw [map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_mul, hcheb p]
  congr 1
  unfold diagTrace
  rw [map_sum]
  refine Finset.sum_congr rfl fun u _ => hmat p u u

/-- Right multiplication of a Hecke-algebra vector by one braid letter in `tlCellRep`. -/
private lemma sum_heckeStep_tlTWord_C (A : ℂˣ) (hA4p : (A : ℂ) ^ 4 ≠ 1) {n p : ℕ}
    (v : Equiv.Perm (Fin n) → HomflyRing) (step : Fin (n - 1) × Bool) :
    (∑ π : Equiv.Perm (Fin n),
        homflyEvalTL A hA4p (heckeStep v step π) • heckeGenWord (tlT_C A n p) (tlPermWord n π)) =
      (∑ π : Equiv.Perm (Fin n),
        homflyEvalTL A hA4p (v π) • heckeGenWord (tlT_C A n p) (tlPermWord n π)) *
        (if step.2 then tlT_C A n p step.1 else tlTInv_C A n p step.1) := by
  rcases step with ⟨i, b⟩
  let s := adjSwap (n := n) i
  have hs_inv : s * s = 1 := Equiv.swap_mul_self _ _
  have hmul_T : ∀ π : Equiv.Perm (Fin n),
      heckeGenWord (tlT_C A n p) (tlPermWord n π) * tlT_C A n p i =
        heckeGenWord (tlT_C A n p) (tlPermWord n (π * s)) +
          if π ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ < π ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ then
            ((A : ℂ) ^ (-2 : ℤ) - (A : ℂ) ^ (2 : ℤ)) • heckeGenWord (tlT_C A n p) (tlPermWord n π)
          else 0 :=
    fun π => heckeGenWord_permWord_mul _ n (tlT_C A n p) (tlT_C_sq A n p)
      (tlT_C_braid A n p) (tlT_C_comm A n p) π i
  have hmul_Tinv : ∀ π : Equiv.Perm (Fin n),
      heckeGenWord (tlT_C A n p) (tlPermWord n π) * tlTInv_C A n p i =
        heckeGenWord (tlT_C A n p) (tlPermWord n (π * s)) -
          if π ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ < π ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ then
            ((A : ℂ) ^ (-2 : ℤ) - (A : ℂ) ^ (2 : ℤ)) • heckeGenWord (tlT_C A n p) (tlPermWord n π)
          else 0 := by
    intro π
    have hTTinv : tlT_C A n p i * tlTInv_C A n p i = 1 := by
      unfold tlT_C tlTInv_C
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hAA : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [neg_mul_neg, hAA, one_smul]
    have hsub : tlT_C A n p i - tlTInv_C A n p i =
        ((A : ℂ) ^ (-2 : ℤ) - (A : ℂ) ^ (2 : ℤ)) • 1 := by
      have h := tlT_C_sq A n p i
      have h1 := congrArg (· * tlTInv_C A n p i) h
      simp only [mul_assoc, hTTinv, mul_one, add_mul, one_mul, smul_mul_assoc] at h1
      exact sub_eq_of_eq_add' h1
    have hmul_sub : heckeGenWord (tlT_C A n p) (tlPermWord n π) * tlTInv_C A n p i =
        heckeGenWord (tlT_C A n p) (tlPermWord n π) * tlT_C A n p i -
          ((A : ℂ) ^ (-2 : ℤ) - (A : ℂ) ^ (2 : ℤ)) • heckeGenWord (tlT_C A n p) (tlPermWord n π) := by
      have h1 := congrArg (heckeGenWord (tlT_C A n p) (tlPermWord n π) * ·) hsub
      rw [mul_sub, mul_smul_comm, mul_one] at h1
      exact eq_sub_of_add_eq (eq_add_of_sub_eq' h1).symm
    rw [hmul_sub, hmul_T π]
    have hne : π ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ ≠ π ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ :=
      fun h => by have := congrArg Fin.val (π.injective h); dsimp at this; omega
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hnot : ¬ (π ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ < π ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩) :=
        not_lt.mpr hlt.le
      simp [hlt, hnot]
    · have hnot : ¬ (π ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ < π ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩) :=
        not_lt.mpr hgt.le
      simp [hgt, hnot]
  have hbi : Function.Bijective (· * s : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
    (Equiv.mulRight s).bijective
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Finset.sum_mul, smul_mul_assoc]
    have hR : (∑ π : Equiv.Perm (Fin n),
        homflyEvalTL A hA4p (v π) • (heckeGenWord (tlT_C A n p) (tlPermWord n π) * tlTInv_C A n p i)) =
        (∑ π : Equiv.Perm (Fin n),
          homflyEvalTL A hA4p (v (π * s)) • heckeGenWord (tlT_C A n p) (tlPermWord n π)) -
        (∑ π : Equiv.Perm (Fin n),
          (if π ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ < π ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ then
            (homflyEvalTL A hA4p (v π) * ((A : ℂ) ^ (-2 : ℤ) - (A : ℂ) ^ (2 : ℤ))) •
              heckeGenWord (tlT_C A n p) (tlPermWord n π) else 0)) := by
      simp only [hmul_Tinv, smul_sub, Finset.sum_sub_distrib]
      congr 1
      · refine Fintype.sum_bijective (· * s) hbi _ _ fun π => ?_
        simp [mul_assoc, hs_inv]
      · refine Finset.sum_congr rfl fun π _ => ?_
        split_ifs <;> simp [smul_smul]
    rw [hR, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun π _ => ?_
    unfold heckeStep
    simp only [Bool.false_eq_true, ↓reduceIte, map_sub]
    split_ifs
    · rw [map_mul, homflyEvalTL_T, zpow_one, mul_comm ((A : ℂ) ^ (-2 : ℤ) - (A : ℂ) ^ (2 : ℤ))]
      exact sub_smul (homflyEvalTL A hA4p (v (π * s))) _
        (heckeGenWord (tlT_C A n p) (tlPermWord n π))
    · simp; rfl
  · simp only [↓reduceIte, Finset.sum_mul, smul_mul_assoc]
    have hR : (∑ π : Equiv.Perm (Fin n),
        homflyEvalTL A hA4p (v π) • (heckeGenWord (tlT_C A n p) (tlPermWord n π) * tlT_C A n p i)) =
        (∑ π : Equiv.Perm (Fin n),
          homflyEvalTL A hA4p (v (π * s)) • heckeGenWord (tlT_C A n p) (tlPermWord n π)) +
        (∑ π : Equiv.Perm (Fin n),
          (if π ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ < π ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ then
            (homflyEvalTL A hA4p (v π) * ((A : ℂ) ^ (-2 : ℤ) - (A : ℂ) ^ (2 : ℤ))) •
              heckeGenWord (tlT_C A n p) (tlPermWord n π) else 0)) := by
      simp only [hmul_T, smul_add, Finset.sum_add_distrib]
      congr 1
      · refine Fintype.sum_bijective (· * s) hbi _ _ fun π => ?_
        simp [mul_assoc, hs_inv]
      · refine Finset.sum_congr rfl fun π _ => ?_
        split_ifs <;> simp [smul_smul]
    rw [hR, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun π _ => ?_
    unfold heckeStep
    simp only [↓reduceIte, map_add]
    split_ifs
    · rw [map_mul, homflyEvalTL_T, zpow_one, mul_comm ((A : ℂ) ^ (-2 : ℤ) - (A : ℂ) ^ (2 : ℤ))]
      exact add_smul _ _ _
    · simp; rfl

/-- Full braid-word evaluation in `tlCellRep`:
`∑ π, homflyEvalTL(heckeWord e₁ w π) • tlTWord_C(π) = (-A)^(wordExpSum w) • tlCellRep A n p (braidOf w)`. -/
lemma sum_heckeWord_tlTWord_C (A : ℂˣ) (hA4p : (A : ℂ) ^ 4 ≠ 1) {n p : ℕ} (w : BraidWord n) :
    (∑ π : Equiv.Perm (Fin n),
      homflyEvalTL A hA4p (heckeWord (fun σ => if σ = 1 then 1 else 0) w π) •
        heckeGenWord (tlT_C A n p) (tlPermWord n π)) =
      ((-(A : ℂ)) ^ wordExpSum w) • (tlCellRep A n p (braidOf w) : Module.End ℂ (HalfDiag n p → ℂ)) := by
  have hgen : ∀ (u : BraidWord n) (v : Equiv.Perm (Fin n) → HomflyRing),
      (∑ π : Equiv.Perm (Fin n),
        homflyEvalTL A hA4p (heckeWord v u π) • heckeGenWord (tlT_C A n p) (tlPermWord n π)) =
      (∑ π : Equiv.Perm (Fin n),
        homflyEvalTL A hA4p (v π) • heckeGenWord (tlT_C A n p) (tlPermWord n π)) *
      (((-(A : ℂ)) ^ wordExpSum u) • (tlCellRep A n p (braidOf u) : Module.End ℂ (HalfDiag n p → ℂ))) := by
    intro u
    induction u with
    | nil => intro v; simp [heckeWord, wordExpSum, braidOf_nil]
    | cons step rest ih =>
      intro v
      rcases step with ⟨i, b⟩
      rw [heckeWord, List.foldl_cons, ← heckeWord, ih, sum_heckeStep_tlTWord_C A hA4p v (i, b),
        mul_assoc]
      congr 1
      have hAneg : -(A : ℂ) ≠ 0 := neg_ne_zero.mpr A.ne_zero
      rw [braidOf_cons, map_mul, Units.val_mul]
      cases b
      · have hexp : wordExpSum ((i, false) :: rest) = -1 + wordExpSum rest := rfl
        rw [hexp, zpow_add₀ hAneg, zpow_neg_one]
        change tlTInv_C A n p i * ((-(A : ℂ)) ^ wordExpSum rest • _) =
          _ • (((tlCellRep A n p) (sigma i)⁻¹ : (Module.End ℂ (HalfDiag n p → ℂ))ˣ) * _)
        unfold tlTInv_C
        rw [smul_mul_assoc, mul_smul_comm, smul_smul, map_inv, inv_neg, Units.val_inv_eq_inv_val A]
      · have hexp : wordExpSum ((i, true) :: rest) = 1 + wordExpSum rest := rfl
        rw [hexp, zpow_add₀ hAneg, zpow_one]
        change tlT_C A n p i * ((-(A : ℂ)) ^ wordExpSum rest • _) =
          _ • (((tlCellRep A n p) (sigma i) : (Module.End ℂ (HalfDiag n p → ℂ))ˣ) * _)
        unfold tlT_C
        rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [hgen w]
  have h1 : (∑ π : Equiv.Perm (Fin n),
      homflyEvalTL A hA4p (if π = 1 then (1 : HomflyRing) else 0) •
        heckeGenWord (tlT_C A n p) (tlPermWord n π)) = 1 := by
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin n)) (fun π _ hne => by simp [hne]) (by simp)]
    simp only [↓reduceIte, map_one, one_smul]
    -- Show tlPermWord n 1 = []
    have hperm1 : ∀ k : ℕ, tlPermWord k 1 = [] := by
      intro k; induction k with
      | zero => rfl
      | succ m ih =>
        cases m with
        | zero => rfl
        | succ m =>
          have hdec1 : Equiv.Perm.decomposeFin' (1 : Equiv.Perm (Fin (m + 2))) = (0, 1) := by
            have hid : (1 : Equiv.Perm (Fin (m + 2))) = Equiv.Perm.decomposeFin'Symm 0 1 := by
              ext z; by_cases hz : z = 0
              · subst hz; simp [Equiv.Perm.decomposeFin'Symm_zero]
              · rcases Fin.exists_succ_eq.mpr hz with ⟨z', rfl⟩
                simp [Equiv.Perm.decomposeFin'Symm_succ]
            rw [hid]; exact Equiv.Perm.decomposeFin'.apply_symm_apply (0, 1)
          have hgen1 : ∀ q : Fin (m + 2) × Equiv.Perm (Fin (m + 1)),
              Equiv.Perm.decomposeFin' (1 : Equiv.Perm (Fin (m + 2))) = q →
              tlPermWord (m + 2) 1 = descTLIdx (m + 2) q.1.val q.1.isLt ++
                List.map (β := Fin (m + 2 - 1)) shiftTLIdx (tlPermWord (m + 1) q.2) := by
            rintro q rfl; rfl
          refine (hgen1 _ hdec1).trans ?_
          change [] ++ List.map (β := Fin (m + 2 - 1)) shiftTLIdx (tlPermWord (m + 1) 1) = []
          rw [ih]; rfl
    rw [hperm1 n, heckeGenWord_nil]
  rw [h1, one_mul]

/-- Markov trace identity relating `tlTrace` to `ocneanuTrace` at `a = A⁻⁴, z = A⁻² - A²`:
`tlTrace (tlDelta A) n (∑ π, homflyEvalTL (v π) • tlTWord_C π) = tlDelta A * homflyEvalTL (ocneanuTrace n v)`. -/
lemma tlTrace_ocneanuTrace_C (A : ℂˣ) (hA4p : (A : ℂ) ^ 4 ≠ 1) :
    ∀ (n : ℕ) (_hn : 1 ≤ n) (v : Equiv.Perm (Fin n) → HomflyRing),
      tlTrace (tlDelta A) n (fun p => ∑ π : Equiv.Perm (Fin n),
        homflyEvalTL A hA4p (v π) • heckeGenWord (tlT_C A n p) (tlPermWord n π)) =
        tlDelta A * homflyEvalTL A hA4p (ocneanuTrace n v) := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ihm =>
    cases m with
    | zero =>
      intro _ v
      have h1 : tlTrace (tlDelta A) 1 (fun p => ∑ π : Equiv.Perm (Fin 1),
          homflyEvalTL A hA4p (v π) • heckeGenWord (tlT_C A 1 p) (tlPermWord 1 π)) =
          cheb (tlDelta A) 1 * homflyEvalTL A hA4p (v 1) := by
        unfold tlTrace
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        have h0 : diagTrace (∑ π : Equiv.Perm (Fin 1),
            homflyEvalTL A hA4p (v π) • heckeGenWord (tlT_C A 1 0) (tlPermWord 1 π)) = 0 := by
          unfold diagTrace
          refine Finset.sum_eq_zero fun u _ => ?_
          have h00 : u.mate 0 = 0 := Subsingleton.elim _ _
          have hc := u.defects
          have : (Finset.univ.filter fun x : Fin 1 => u.mate x = x).card = 1 := by
            rw [Finset.filter_true_of_mem (fun x _ => Subsingleton.elim _ _), Finset.card_univ, Fintype.card_fin]
          omega
        rw [h0, mul_zero, zero_add]
        congr 1
        have hhd : Fintype.card (HalfDiag 1 1) = 1 := by
          refine Fintype.card_eq_one_iff.mpr ⟨canonHalfDiag 1 1 le_rfl rfl, fun u => ?_⟩
          exact HalfDiag.ext (funext fun x => Subsingleton.elim (α := Fin 1) _ _)
        have hsum : (∑ π : Equiv.Perm (Fin 1),
            homflyEvalTL A hA4p (v π) • heckeGenWord (tlT_C A 1 1) (tlPermWord 1 π)) =
            homflyEvalTL A hA4p (v 1) • (1 : Module.End ℂ (HalfDiag 1 1 → ℂ)) :=
          Finset.sum_eq_single (1 : Equiv.Perm (Fin 1))
            (fun π _ hne => absurd (Equiv.ext fun u => Subsingleton.elim (α := Fin 1) _ _) hne)
            (fun h => absurd (Finset.mem_univ _) h)
        beta_reduce
        rw [hsum, diagTrace_smul]
        have hone : diagTrace (1 : Module.End ℂ (HalfDiag 1 1 → ℂ)) = 1 := by
          simp [diagTrace, hhd]
        rw [hone, mul_one]
      rw [h1]; simp [cheb, ocneanuTrace]
    | succ m =>
      intro _ v
      refine (tlTrace_sum (tlDelta A) (m + 2) Finset.univ fun (π : Equiv.Perm (Fin (m + 2))) p =>
        homflyEvalTL A hA4p (v π) • heckeGenWord (tlT_C A (m + 2) p) (tlPermWord (m + 2) π)).trans ?_
      simp only [ocneanuTrace, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [tlTrace_smul, map_mul]
      set pair := Equiv.Perm.decomposeFin' π
      by_cases hp0 : pair.1.val = 0
      · have hp0_raw : (Equiv.Perm.decomposeFin' π).1.val = 0 := hp0
        simp only [hp0_raw, ↓reduceIte]
        have hword : tlPermWord (m + 2) π = (tlPermWord (m + 1) pair.2).map shiftTLIdx := by
          show descTLIdx (m + 2) pair.1.val pair.1.isLt ++
            List.map (β := Fin (m + 2 - 1)) shiftTLIdx (tlPermWord (m + 1) pair.2) = _
          simp only [hp0, descTLIdx, List.nil_append]
        rw [hword, ← tlTrace_tlTWord_C_map A (m + 2), tlTrace_shift_T (Nat.succ_pos m), map_mul,
          tlTrace_tlTWord_C_map A (m + 1)]
        have hδ : laurentEvalComplex A (tlDelta laurentTUnit) = tlDelta A := by
          simp [tlDelta, map_sub, map_neg, laurentTUnit]
        rw [hδ]
        -- Apply IH to e_{pair.2}
        have hih := ihm (Nat.succ_pos m) (fun τ => if τ = pair.2 then 1 else 0)
        have hsum_single : (fun p => ∑ τ : Equiv.Perm (Fin (m + 1)),
            homflyEvalTL A hA4p (if τ = pair.2 then 1 else 0) •
              heckeGenWord (tlT_C A (m + 1) p) (tlPermWord (m + 1) τ)) =
            fun p => heckeGenWord (tlT_C A (m + 1) p) (tlPermWord (m + 1) pair.2) := by
          funext p
          rw [Finset.sum_eq_single pair.2 (fun τ _ hne => by simp [hne]) (by simp)]
          simp
        rw [hsum_single] at hih
        rw [hih]
        have hcoef : homflyEvalTL A hA4p ((LaurentPolynomial.C (LaurentPolynomial.T (-1)) -
            LaurentPolynomial.C (LaurentPolynomial.T 1)) * LaurentPolynomial.T (-1)) = tlDelta A := by
          rw [map_mul, map_sub, homflyEvalTL_C, homflyEvalTL_C, homflyEvalTL_T]
          have hT : ∀ k : ℤ, laurentEvalC (LaurentPolynomial.T k) ((A : ℂ) ^ (-4 : ℤ)) =
              ((A : ℂ) ^ (-4 : ℤ)) ^ k := fun k => by
            rw [← Units.val_zpow_eq_zpow_val A (-4),
              ← laurentEvalComplex_eq_laurentEvalC (A ^ (-4 : ℤ)), laurentEvalComplex_T]
          rw [hT (-1), hT 1, zpow_neg_one ((A : ℂ) ^ (-2 : ℤ) - (A : ℂ) ^ (2 : ℤ))]
          have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
          have hz_ne : (A : ℂ) ^ (-2 : ℤ) - (A : ℂ) ^ (2 : ℤ) ≠ 0 := by
            intro h0
            have h1 := congrArg (· * (A : ℂ) ^ (2 : ℤ)) (sub_eq_zero.mp h0)
            rw [← zpow_add₀ hA0, ← zpow_add₀ hA0] at h1
            norm_num at h1; exact hA4p h1.symm
          have hnum : ((A : ℂ) ^ (-4 : ℤ)) ^ (-1 : ℤ) - ((A : ℂ) ^ (-4 : ℤ)) ^ (1 : ℤ) =
              tlDelta A * ((A : ℂ) ^ (-2 : ℤ) - (A : ℂ) ^ (2 : ℤ)) := by
            unfold tlDelta
            have h1 : ((A : ℂ) ^ (-4 : ℤ)) ^ (-1 : ℤ) = (A : ℂ) ^ (4 : ℤ) := by
              rw [← zpow_mul]; norm_num
            have h2 : ((A : ℂ) ^ (-4 : ℤ)) ^ (1 : ℤ) = (A : ℂ) ^ (-4 : ℤ) := zpow_one _
            have h3 : (A : ℂ) ^ (2 : ℤ) * (A : ℂ) ^ (2 : ℤ) = (A : ℂ) ^ (4 : ℤ) := by
              rw [← zpow_add₀ hA0]; norm_num
            have h4 : (A : ℂ) ^ (-2 : ℤ) * (A : ℂ) ^ (-2 : ℤ) = (A : ℂ) ^ (-4 : ℤ) := by
              rw [← zpow_add₀ hA0]; norm_num
            have h5 : ((A⁻¹ : ℂˣ) : ℂ) ^ 2 = (A : ℂ) ^ (-2 : ℤ) := by
              rw [Units.val_inv_eq_inv_val, inv_pow, ← zpow_natCast, ← zpow_neg]; rfl
            have h6 : (A : ℂ) ^ 2 = (A : ℂ) ^ (2 : ℤ) := by norm_cast
            rw [h1, h2, h5, h6]; linear_combination -h3 + h4
          rw [hnum, mul_assoc, mul_inv_cancel₀ hz_ne, mul_one]
        rw [map_mul, hcoef]; ring
      · have hp0_raw : (Equiv.Perm.decomposeFin' π).1.val ≠ 0 := hp0
        simp only [hp0_raw, ↓reduceIte]
        let r := pair.1.val - 1
        have hr : r ≤ m := Nat.sub_le_of_le_add (Nat.lt_succ_iff.mp pair.1.isLt)
        have hp1 : pair.1.val = r + 1 := by dsimp [r]; omega
        have hdesc_split : descTLIdx (m + 2) pair.1.val pair.1.isLt =
            (descTLIdx (m + 1) r (by omega)).map shiftTLIdx ++ [⟨0, by omega⟩] := by
          have haux : ∀ (k : ℕ) (hk : k + 1 < m + 2),
              descTLIdx (m + 2) (k + 1) hk =
                (descTLIdx (m + 1) k (by omega)).map shiftTLIdx ++ [⟨0, by omega⟩] := by
            intro k; induction k with
            | zero => intro _; rfl
            | succ k ihk =>
              intro hk
              exact congrArg (List.cons (⟨k + 1, by omega⟩ : Fin (m + 2 - 1))) (ihk (by omega))
          simpa only [hp1] using haux r (by omega)
        have hword : tlPermWord (m + 2) π =
            (descTLIdx (m + 1) r (by omega)).map shiftTLIdx ++
            (⟨0, by omega⟩ :: (tlPermWord (m + 1) pair.2).map shiftTLIdx) := by
          show descTLIdx (m + 2) pair.1.val pair.1.isLt ++
            List.map (β := Fin (m + 2 - 1)) shiftTLIdx (tlPermWord (m + 1) pair.2) = _
          rw [hdesc_split, List.append_assoc]; rfl
        -- By cyclicity of diagTrace, move shift(desc(r)) from left to right.
        have hcyc : tlTrace (tlDelta A) (m + 2) (fun p => heckeGenWord (tlT_C A (m + 2) p) (tlPermWord (m + 2) π)) =
            tlTrace (tlDelta A) (m + 2) (fun p =>
              tlT_C A (m + 2) p ⟨0, by omega⟩ *
                heckeGenWord (tlT_C A (m + 2) p) ((tlPermWord (m + 1) pair.2 ++ descTLIdx (m + 1) r (by omega)).map shiftTLIdx)) := by
          unfold tlTrace
          refine Finset.sum_congr rfl fun p _ => ?_
          congr 1
          beta_reduce
          rw [hword, List.map_append]
          refine (congrArg diagTrace (heckeGenWord_append (tlT_C A (m + 2) p) _ _)).trans ?_
          rw [diagTrace_mul_comm, heckeGenWord_cons, mul_assoc]
          exact congrArg (fun X => diagTrace (tlT_C A (m + 2) p ⟨0, by omega⟩ * X))
            (heckeGenWord_append (tlT_C A (m + 2) p) _ _).symm
        rw [hcyc]
        have hshift_T0 : tlTrace (tlDelta A) (m + 2) (fun p =>
              tlT_C A (m + 2) p ⟨0, by omega⟩ *
                heckeGenWord (tlT_C A (m + 2) p) ((tlPermWord (m + 1) pair.2 ++ descTLIdx (m + 1) r (by omega)).map shiftTLIdx)) =
            (A : ℂ) ^ (4 : ℤ) * tlTrace (tlDelta A) (m + 1) (fun p =>
              heckeGenWord (tlT_C A (m + 1) p) (tlPermWord (m + 1) pair.2 ++ descTLIdx (m + 1) r (by omega))) := by
          have h1 := tlTrace_T0_shift (Nat.succ_pos m) (tlPermWord (m + 1) pair.2 ++ descTLIdx (m + 1) r (by omega))
          have h2 := congrArg (laurentEvalComplex A) h1
          rw [map_mul, laurentEvalComplex_T, tlTrace_tlTWord_C_map A (m + 1)] at h2
          have hL : laurentEvalComplex A (tlTrace (tlDelta laurentTUnit) (m + 2) (fun p =>
              tlT (m + 2) p ⟨0, by omega⟩ *
                tlTWord (m + 2) p ((tlPermWord (m + 1) pair.2 ++ descTLIdx (m + 1) r (by omega)).map shiftTLIdx))) =
              tlTrace (tlDelta A) (m + 2) (fun p =>
                tlT_C A (m + 2) p ⟨0, by omega⟩ *
                  heckeGenWord (tlT_C A (m + 2) p) ((tlPermWord (m + 1) pair.2 ++ descTLIdx (m + 1) r (by omega)).map shiftTLIdx)) := by
            have hcons := tlTrace_tlTWord_C_map A (m + 2)
              (⟨0, by omega⟩ :: (tlPermWord (m + 1) pair.2 ++ descTLIdx (m + 1) r (by omega)).map shiftTLIdx)
            simpa only [tlTWord_cons, heckeGenWord_cons] using hcons
          rw [hL] at h2
          exact h2
        rw [hshift_T0]
        -- Express heckeGenWord (tlPermWord pair.2 ++ descTLIdx r) as sum over τ via heckeWord (e_{pair.2}) (descGens m r hr).
        have hdesc_hecke : ∀ p : ℕ,
            heckeGenWord (tlT_C A (m + 1) p) (tlPermWord (m + 1) pair.2 ++ descTLIdx (m + 1) r (by omega)) =
            ∑ τ : Equiv.Perm (Fin (m + 1)),
              homflyEvalTL A hA4p (heckeWord (fun τ' => if τ' = pair.2 then 1 else 0) (descGens m r hr) τ) •
                heckeGenWord (tlT_C A (m + 1) p) (tlPermWord (m + 1) τ) := by
          intro p
          have haux : ∀ (k : ℕ) (hk : k ≤ m) (u : Equiv.Perm (Fin (m + 1)) → HomflyRing),
              (∑ τ : Equiv.Perm (Fin (m + 1)),
                homflyEvalTL A hA4p (heckeWord u (descGens m k hk) τ) •
                  heckeGenWord (tlT_C A (m + 1) p) (tlPermWord (m + 1) τ)) =
              (∑ τ : Equiv.Perm (Fin (m + 1)),
                homflyEvalTL A hA4p (u τ) • heckeGenWord (tlT_C A (m + 1) p) (tlPermWord (m + 1) τ)) *
                heckeGenWord (tlT_C A (m + 1) p) (descTLIdx (m + 1) k (by omega)) := by
            intro k; induction k with
            | zero => intro _ u; simp [descGens, heckeWord, descTLIdx, heckeGenWord]
            | succ k ihk =>
              intro hk u
              rw [descGens, heckeWord, List.foldl_cons, ← heckeWord, ihk (Nat.le_of_succ_le hk),
                sum_heckeStep_tlTWord_C A hA4p u (⟨k, Nat.lt_of_succ_le hk⟩, true)]
              simp only [↓reduceIte, descTLIdx, heckeGenWord_cons, mul_assoc]
          rw [haux r hr]
          rw [Finset.sum_eq_single pair.2 (fun τ _ hne => by simp [hne]) (by simp)]
          simp only [↓reduceIte, map_one, one_smul]
          exact heckeGenWord_append (tlT_C A (m + 1) p) _ _
        rw [show (fun p => heckeGenWord (tlT_C A (m + 1) p)
            (tlPermWord (m + 1) pair.2 ++ descTLIdx (m + 1) r (by omega))) = _ from funext hdesc_hecke]
        rw [ihm (Nat.succ_pos m)]
        have haInv : homflyEvalTL A hA4p (LaurentPolynomial.C (LaurentPolynomial.T (-1))) = (A : ℂ) ^ (4 : ℤ) := by
          rw [homflyEvalTL_C, ← Units.val_zpow_eq_zpow_val A (-4),
            ← laurentEvalComplex_eq_laurentEvalC (A ^ (-4 : ℤ)), laurentEvalComplex_T, Units.val_zpow_eq_zpow_val, ← zpow_mul]
          norm_num
        rw [map_mul, haInv]; ring

/-- **Lemma 5.5**: If two single-cycle `n`-braid words have identical Temperley–Lieb cell-module
actions at `A : ℂˣ` (`A⁴ ≠ ±1`) and equal exponent-sum prefactors `(-A⁻³)^{e(w₁)} = (-A⁻³)^{e(w₂)}`,
then their closures have the same Jones polynomial evaluation at `z = A⁻⁴`. -/
lemma jonesEvalKnot_eq_of_tlCellRep_eq (hWD : HOMFLYIsotopyInvariance)
    {n : ℕ} (hn : 1 ≤ n) (A : ℂˣ) (hA4 : (A : ℂ) ^ 4 ≠ -1) (hA4p : (A : ℂ) ^ 4 ≠ 1)
    {K₁ K₂ : Circle → S3} {w₁ w₂ : BraidWord n}
    (hCyc₁ : IsSingleCycle (wordPerm w₁)) (hCyc₂ : IsSingleCycle (wordPerm w₂))
    (hIso₁ : OrientedAmbientIsotopic K₁ (closedBraidKnotMap w₁))
    (hIso₂ : OrientedAmbientIsotopic K₂ (closedBraidKnotMap w₂))
    (hexp : (-(A : ℂ) ^ (-3 : ℤ)) ^ wordExpSum w₁ = (-(A : ℂ) ^ (-3 : ℤ)) ^ wordExpSum w₂)
    (htl : ∀ p : ℕ, tlCellRep A n p (braidOf w₁) = tlCellRep A n p (braidOf w₂)) :
    jonesEvalKnot K₁ ((A : ℂ) ^ (-4 : ℤ)) = jonesEvalKnot K₂ ((A : ℂ) ^ (-4 : ℤ)) := by
  rw [jonesEvalKnot_eq hWD hCyc₁ hIso₁, jonesEvalKnot_eq hWD hCyc₂ hIso₂,
    ← homflyEvalTL_homflyBraid_eq_jones hn hCyc₁ A hA4p,
    ← homflyEvalTL_homflyBraid_eq_jones hn hCyc₂ A hA4p]
  have hδ_ne : tlDelta A ≠ 0 := by
    intro h0
    have hmul := congrArg (· * (A : ℂ) ^ 2) h0
    have hAA : ((A⁻¹ : ℂˣ) : ℂ) * (A : ℂ) = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h1 : tlDelta A * (A : ℂ) ^ 2 = -((A : ℂ) ^ 4 + 1) := by
      unfold tlDelta
      have hsq : (((A⁻¹ : ℂˣ) : ℂ) * (A : ℂ)) ^ 2 = 1 := by rw [hAA, one_pow]
      linear_combination -hsq
    rw [h1, zero_mul] at hmul
    exact hA4 (by linear_combination -hmul)
  apply mul_left_cancel₀ hδ_ne
  have hformula : ∀ (w : BraidWord n),
      tlDelta A * homflyEvalTL A hA4p (homflyBraid w) =
        (-(A : ℂ) ^ (-3 : ℤ)) ^ wordExpSum w *
          tlTrace (tlDelta A) n (fun p => (tlCellRep A n p (braidOf w) : Module.End ℂ (HalfDiag n p → ℂ))) := by
    intro w
    unfold homflyBraid
    rw [map_mul, ← mul_assoc, mul_comm (tlDelta A), mul_assoc,
      ← tlTrace_ocneanuTrace_C A hA4p n hn,
      show (fun p => ∑ π : Equiv.Perm (Fin n),
          homflyEvalTL A hA4p (heckeWord (fun σ => if σ = 1 then 1 else 0) w π) •
            heckeGenWord (tlT_C A n p) (tlPermWord n π)) =
        fun p => ((-(A : ℂ)) ^ wordExpSum w) • (tlCellRep A n p (braidOf w) : Module.End ℂ (HalfDiag n p → ℂ)) from
          funext fun p => sum_heckeWord_tlTWord_C A hA4p w,
      tlTrace_smul, ← mul_assoc]
    congr 1
    rw [homflyEvalTL_C, ← Units.val_zpow_eq_zpow_val A (-4),
      ← laurentEvalComplex_eq_laurentEvalC (A ^ (-4 : ℤ)), laurentEvalComplex_T, Units.val_zpow_eq_zpow_val, ← mul_zpow]
    congr 1
    have hA0 : (A : ℂ) ≠ 0 := A.ne_zero
    calc (A : ℂ) ^ (-4 : ℤ) * -(A : ℂ) = -((A : ℂ) ^ (-4 : ℤ) * (A : ℂ) ^ (1 : ℤ)) := by
            rw [mul_neg, zpow_one]
      _ = -(A : ℂ) ^ (-3 : ℤ) := by rw [← zpow_add₀ hA0]; norm_num
  rw [hformula w₁, hformula w₂, hexp]
  congr 1; congr 1; funext p; rw [htl p]

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid
