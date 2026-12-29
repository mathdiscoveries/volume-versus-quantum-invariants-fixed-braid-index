/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.BraidBasics
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.KnotIsotopy
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# The Hecke representation and the HOMFLY polynomial (Lemmas 3.1, 3.2, 3.5)

1. `heckeRepR z n` is the right representation of `Bₙ` on functions on `Sₙ` over a commutative ring with a
   chosen element `z`, and `heckeKerR z n` is its kernel.
2. Lemma 3.1: for complex `q ∉ {0, 1, -1}`, multiplying by an element of `heckeKerR (q - q⁻¹) n` of exponent
   sum `0` keeps the slice `homflySliceAt · q` of `homflyBraid`.
3. Lemma 3.2: if `n ≥ 2`, `d ≥ 1`, `q ^ d = 1`, and `q² ≠ ±1`, then the normal closure of `σ₁^{2d}` lies in
   `heckeKerR (q - q⁻¹) n`.
4. Lemma 3.5: the word `heWord4` in `B₄` has exponent sum `0`, lies in `heckeKerR (q - q⁻¹) 4` when `q² = -1`,
   and is not central, given `BraidGroupCenter`.
5. For a word `w` on `n ≥ 1` strands whose permutation is a single cycle, the exponents of `z` in
   `homflyBraid w` are even and nonnegative. Hence for its closure `K`, given `HOMFLYIsotopyInvariance` where
   the invariants of `K` itself appear: the slice at `q² = -1` has value `Δ_K(-1)` at `a = 1`,
   `V_K(1) = 1`, `V_K(-1) = Δ_K(-1) ≡ 1 (mod 4)`, and `Δ_K(1) = 1`.
6. A Laurent polynomial over `ℤ` that is symmetric under `t ↦ t⁻¹` and has value `1` at `1` is determined by
   the ideal it generates.
-/

@[expose] public section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid

open scoped Classical LaurentPolynomial

/-! ## 1. General Iwahori–Hecke right representation `heckeStepR` / `heckeWordR` -/

/-- Right action of one braid letter on the free `R`-module `R[Sₙ]` with parameter `z : R`. -/
def heckeStepR {R : Type*} [CommRing R] (z : R) {n : ℕ}
    (v : Equiv.Perm (Fin n) → R) (x : Fin (n - 1) × Bool) : Equiv.Perm (Fin n) → R := fun π =>
  let a : Fin n := ⟨x.1.val, Nat.lt_of_lt_pred x.1.isLt⟩
  let b : Fin n := ⟨x.1.val + 1, Nat.succ_lt_of_lt_pred x.1.isLt⟩
  if x.2 then v (π * Equiv.swap a b) + if π b < π a then z * v π else 0
  else v (π * Equiv.swap a b) - if π a < π b then z * v π else 0

/-- Right action of a braid word `w` on `R[Sₙ]` with parameter `z : R`. -/
def heckeWordR {R : Type*} [CommRing R] (z : R) {n : ℕ}
    (v : Equiv.Perm (Fin n) → R) (w : BraidWord n) : Equiv.Perm (Fin n) → R :=
  w.foldl (heckeStepR z) v

lemma heckeStep_eq_heckeStepR {n : ℕ} (v : Equiv.Perm (Fin n) → HomflyRing)
    (x : Fin (n - 1) × Bool) :
    heckeStep v x = heckeStepR (LaurentPolynomial.T 1 : HomflyRing) v x := rfl

lemma heckeWord_eq_heckeWordR {n : ℕ} (v : Equiv.Perm (Fin n) → HomflyRing) (w : BraidWord n) :
    heckeWord v w = heckeWordR (LaurentPolynomial.T 1 : HomflyRing) v w := rfl

lemma heckeWordR_nil {R : Type*} [CommRing R] (z : R) {n : ℕ} (v : Equiv.Perm (Fin n) → R) :
    heckeWordR z v [] = v := rfl

lemma heckeWordR_append {R : Type*} [CommRing R] (z : R) {n : ℕ}
    (v : Equiv.Perm (Fin n) → R) (w₁ w₂ : BraidWord n) :
    heckeWordR z v (w₁ ++ w₂) = heckeWordR z (heckeWordR z v w₁) w₂ :=
  List.foldl_append ..

lemma heckeStepR_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (z : R) {n : ℕ}
    (v : Equiv.Perm (Fin n) → R) (x : Fin (n - 1) × Bool) (π : Equiv.Perm (Fin n)) :
    f (heckeStepR z v x π) = heckeStepR (f z) (fun σ => f (v σ)) x π := by
  unfold heckeStepR
  cases x.2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · rw [map_sub]; congr 1; split_ifs <;> simp
  · rw [map_add]; congr 1; split_ifs <;> simp

lemma heckeWordR_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (z : R) {n : ℕ}
    (v : Equiv.Perm (Fin n) → R) (w : BraidWord n) (π : Equiv.Perm (Fin n)) :
    f (heckeWordR z v w π) = heckeWordR (f z) (fun σ => f (v σ)) w π := by
  induction w generalizing v with
  | nil => rfl
  | cons x xs ih =>
    simp only [heckeWordR, List.foldl_cons] at ih ⊢
    rw [ih]
    have hfun : (fun σ => f (heckeStepR z v x σ)) = heckeStepR (f z) (fun σ => f (v σ)) x :=
      funext (heckeStepR_map f z v x)
    rw [hfun]

/-- `heckeStepR z · x` as an `R`-linear endomorphism of `Equiv.Perm (Fin n) → R`. -/
def heckeStepLin {R : Type*} [CommRing R] (z : R) {n : ℕ} (x : Fin (n - 1) × Bool) :
    (Equiv.Perm (Fin n) → R) →ₗ[R] (Equiv.Perm (Fin n) → R) where
  toFun v := heckeStepR z v x
  map_add' v₁ v₂ := by
    funext π; unfold heckeStepR; cases x.2 <;>
      simp only [Pi.add_apply, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> ring
  map_smul' r v := by
    funext π; unfold heckeStepR; cases x.2 <;>
      simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Bool.false_eq_true, ↓reduceIte] <;>
      split_ifs <;> ring

lemma heckeStepR_pos_neg {R : Type*} [CommRing R] (z : R) {n : ℕ}
    (v : Equiv.Perm (Fin n) → R) (i : Fin (n - 1)) :
    heckeStepR z (heckeStepR z v (i, true)) (i, false) = v := by
  set a : Fin n := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
  set b : Fin n := ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
  have hab : a ≠ b := fun e => by have := congrArg Fin.val e; dsimp [a, b] at this; omega
  funext π
  simp only [heckeStepR, Bool.false_eq_true, ↓reduceIte, Equiv.Perm.mul_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right, mul_assoc, Equiv.swap_mul_self, mul_one]
  by_cases hlt : π a < π b
  · have hlt' : ¬ π b < π a := not_lt.mpr hlt.le
    simp only [a, b] at hlt hlt'
    simp only [hlt, hlt', ↓reduceIte]; ring
  · have hlt' : π b < π a := lt_of_le_of_ne (not_lt.mp hlt) (fun e => hab (π.injective e.symm))
    simp only [a, b] at hlt hlt'
    simp only [hlt, hlt', ↓reduceIte]; ring

lemma heckeStepR_neg_pos {R : Type*} [CommRing R] (z : R) {n : ℕ}
    (v : Equiv.Perm (Fin n) → R) (i : Fin (n - 1)) :
    heckeStepR z (heckeStepR z v (i, false)) (i, true) = v := by
  set a : Fin n := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
  set b : Fin n := ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
  have hab : a ≠ b := fun e => by have := congrArg Fin.val e; dsimp [a, b] at this; omega
  funext π
  simp only [heckeStepR, Bool.false_eq_true, ↓reduceIte, Equiv.Perm.mul_apply,
    Equiv.swap_apply_left, Equiv.swap_apply_right, mul_assoc, Equiv.swap_mul_self, mul_one]
  by_cases hlt : π a < π b
  · have hlt' : ¬ π b < π a := not_lt.mpr hlt.le
    simp only [a, b] at hlt hlt'
    simp only [hlt, hlt', ↓reduceIte]; ring
  · have hlt' : π b < π a := lt_of_le_of_ne (not_lt.mp hlt) (fun e => hab (π.injective e.symm))
    simp only [a, b] at hlt hlt'
    simp only [hlt, hlt', ↓reduceIte]; ring

lemma heckeStepR_sub {R : Type*} [CommRing R] (z : R) {n : ℕ}
    (v : Equiv.Perm (Fin n) → R) (i : Fin (n - 1)) :
    heckeStepR z v (i, true) - heckeStepR z v (i, false) = z • v := by
  set a : Fin n := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
  set b : Fin n := ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
  have hab : a ≠ b := fun e => by have := congrArg Fin.val e; dsimp [a, b] at this; omega
  funext π
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, heckeStepR, Bool.false_eq_true, ↓reduceIte]
  by_cases hlt : π a < π b
  · have hlt' : ¬ π b < π a := not_lt.mpr hlt.le
    simp only [a, b] at hlt hlt'
    simp only [hlt, hlt', ↓reduceIte]; ring
  · have hlt' : π b < π a := lt_of_le_of_ne (not_lt.mp hlt) (fun e => hab (π.injective e.symm))
    simp only [a, b] at hlt hlt'
    simp only [hlt, hlt', ↓reduceIte]; ring

lemma heckeStepR_braid {R : Type*} [CommRing R] (z : R) {n : ℕ}
    (v : Equiv.Perm (Fin n) → R) (i j : Fin (n - 1)) (hij : i.val + 1 = j.val) :
    heckeStepR z (heckeStepR z (heckeStepR z v (i, true)) (j, true)) (i, true) =
      heckeStepR z (heckeStepR z (heckeStepR z v (j, true)) (i, true)) (j, true) := by
  set a : Fin n := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
  set b : Fin n := ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
  set c : Fin n := ⟨j.val + 1, Nat.succ_lt_of_lt_pred j.isLt⟩
  have hjb : (⟨j.val, Nat.lt_of_lt_pred j.isLt⟩ : Fin n) = b := Fin.ext hij.symm
  have hab : a ≠ b := fun e => by have := congrArg Fin.val e; dsimp [a, b] at this; omega
  have hbc : b ≠ c := fun e => by have := congrArg Fin.val e; dsimp [b, c] at this; omega
  have hac : a ≠ c := fun e => by have := congrArg Fin.val e; dsimp [a, c] at this; omega
  have hbraid : Equiv.swap a b * Equiv.swap b c * Equiv.swap a b =
      Equiv.swap b c * Equiv.swap a b * Equiv.swap b c := by
    have h := adjSwap_braid i j hij
    change Equiv.swap a b * Equiv.swap ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩ c * Equiv.swap a b =
      Equiv.swap ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩ c * Equiv.swap a b *
        Equiv.swap ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩ c at h
    rwa [hjb] at h
  have hTi : ∀ w : Equiv.Perm (Fin n) → R, ∀ π,
      heckeStepR z w (i, true) π = w (π * Equiv.swap a b) + if π b < π a then z * w π else 0 :=
    fun _ _ => rfl
  have hTj : ∀ w : Equiv.Perm (Fin n) → R, ∀ π,
      heckeStepR z w (j, true) π = w (π * Equiv.swap b c) + if π c < π b then z * w π else 0 :=
    fun w π => by unfold heckeStepR; simp only [↓reduceIte]; rw [hjb]
  funext π
  simp only [hTi, hTj, Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_of_ne_of_ne hab hac,
    mul_assoc, Equiv.swap_mul_self, mul_one]
  rw [← mul_assoc (Equiv.swap a b), ← mul_assoc (Equiv.swap b c), hbraid]
  have h1 : π a ≠ π b := fun e => hab (π.injective e)
  have h2 : π b ≠ π c := fun e => hbc (π.injective e)
  have h3 : π a ≠ π c := fun e => hac (π.injective e)
  rcases lt_or_gt_of_ne h1 with h_ab | h_ba <;>
    rcases lt_or_gt_of_ne h2 with h_bc | h_cb <;>
    rcases lt_or_gt_of_ne h3 with h_ac | h_ca
  · simp only [not_lt.mpr h_ab.le, not_lt.mpr h_bc.le, not_lt.mpr h_ac.le, ↓reduceIte, add_zero]
  · exact False.elim (lt_asymm (h_ab.trans h_bc) h_ca)
  · simp only [not_lt.mpr h_ab.le, h_cb, not_lt.mpr h_cb.le, not_lt.mpr h_ac.le, h_ab, h_ac, ↓reduceIte]; ring
  · simp only [not_lt.mpr h_ab.le, h_cb, not_lt.mpr h_cb.le, h_ca, not_lt.mpr h_ca.le, h_ab, ↓reduceIte]; ring
  · simp only [h_ba, not_lt.mpr h_ba.le, not_lt.mpr h_bc.le, not_lt.mpr h_ac.le, h_bc, h_ac, ↓reduceIte]; ring
  · simp only [h_ba, not_lt.mpr h_ba.le, not_lt.mpr h_bc.le, h_ca, not_lt.mpr h_ca.le, h_bc, ↓reduceIte]; ring
  · exact False.elim (lt_asymm (h_cb.trans h_ba) h_ac)
  · simp only [h_ba, not_lt.mpr h_ba.le, h_cb, not_lt.mpr h_cb.le, h_ca, not_lt.mpr h_ca.le, ↓reduceIte]; ring

lemma heckeStepR_comm {R : Type*} [CommRing R] (z : R) {n : ℕ}
    (v : Equiv.Perm (Fin n) → R) (i j : Fin (n - 1)) (hij : i.val + 2 ≤ j.val) :
    heckeStepR z (heckeStepR z v (i, true)) (j, true) =
      heckeStepR z (heckeStepR z v (j, true)) (i, true) := by
  set a : Fin n := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
  set b : Fin n := ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
  set c : Fin n := ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩
  set d : Fin n := ⟨j.val + 1, Nat.succ_lt_of_lt_pred j.isLt⟩
  have hac : a ≠ c := fun e => by have := congrArg Fin.val e; dsimp [a, c] at this; omega
  have had : a ≠ d := fun e => by have := congrArg Fin.val e; dsimp [a, d] at this; omega
  have hbc : b ≠ c := fun e => by have := congrArg Fin.val e; dsimp [b, c] at this; omega
  have hbd : b ≠ d := fun e => by have := congrArg Fin.val e; dsimp [b, d] at this; omega
  have hcomm : Equiv.swap a b * Equiv.swap c d = Equiv.swap c d * Equiv.swap a b :=
    adjSwap_comm i j hij
  have hTi : ∀ w : Equiv.Perm (Fin n) → R, ∀ π,
      heckeStepR z w (i, true) π = w (π * Equiv.swap a b) + if π b < π a then z * w π else 0 :=
    fun _ _ => rfl
  have hTj : ∀ w : Equiv.Perm (Fin n) → R, ∀ π,
      heckeStepR z w (j, true) π = w (π * Equiv.swap c d) + if π d < π c then z * w π else 0 :=
    fun _ _ => rfl
  funext π
  simp only [hTi, hTj, Equiv.Perm.mul_apply,
    Equiv.swap_apply_of_ne_of_ne hac had, Equiv.swap_apply_of_ne_of_ne hbc hbd,
    Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm, Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm,
    mul_assoc]
  rw [hcomm]
  split_ifs <;> ring

/-- Invertible right-action linear automorphism for one braid generator in `Hₙ(z)`. -/
def heckeGenUnit {R : Type*} [CommRing R] (z : R) {n : ℕ} (i : Fin (n - 1)) :
    (Module.End R (Equiv.Perm (Fin n) → R))ᵐᵒᵖˣ :=
  ⟨MulOpposite.op (heckeStepLin z (i, true)), MulOpposite.op (heckeStepLin z (i, false)),
    by apply MulOpposite.unop_injective; exact LinearMap.ext fun v => heckeStepR_pos_neg z v i,
    by apply MulOpposite.unop_injective; exact LinearMap.ext fun v => heckeStepR_neg_pos z v i⟩

/-- Right Iwahori–Hecke representation `Bₙ →* (End_R(R[Sₙ]))ᵐᵒᵖˣ`. -/
noncomputable def heckeRepR {R : Type*} [CommRing R] (z : R) (n : ℕ) :
    BraidGroup n →* (Module.End R (Equiv.Perm (Fin n) → R))ᵐᵒᵖˣ :=
  PresentedGroup.toGroup (f := fun i : Fin (n - 1) => heckeGenUnit z i) (by
    intro r hr
    rcases hr with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [mul_inv_eq_one]
      apply Units.ext; apply MulOpposite.unop_injective
      refine LinearMap.ext fun v => ?_
      simp only [Units.val_mul, MulOpposite.unop_mul, Module.End.mul_apply, heckeGenUnit]
      exact heckeStepR_braid z v i j hij
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [mul_inv_eq_one]
      apply Units.ext; apply MulOpposite.unop_injective
      refine LinearMap.ext fun v => ?_
      simp only [Units.val_mul, MulOpposite.unop_mul, Module.End.mul_apply, heckeGenUnit]
      exact heckeStepR_comm z v i j hij)

@[simp]
lemma heckeRepR_sigma {R : Type*} [CommRing R] (z : R) {n : ℕ} (i : Fin (n - 1)) :
    heckeRepR z n (sigma i) = heckeGenUnit z i := by
  simp [heckeRepR, sigma]

lemma heckeRepR_braidOf {R : Type*} [CommRing R] (z : R) {n : ℕ}
    (w : BraidWord n) (v : Equiv.Perm (Fin n) → R) :
    MulOpposite.unop ((heckeRepR z n (braidOf w) : (Module.End R (Equiv.Perm (Fin n) → R))ᵐᵒᵖ)) v =
      heckeWordR z v w := by
  induction w generalizing v with
  | nil => simp [braidOf, heckeWordR]
  | cons x xs ih =>
    rcases x with ⟨i, b⟩
    cases b
    · simp only [braidOf_cons, Bool.false_eq_true, ↓reduceIte, map_mul, map_inv, Units.val_mul,
        MulOpposite.unop_mul, Module.End.mul_apply, heckeRepR_sigma]
      rw [ih]; rfl
    · simp only [braidOf_cons, ↓reduceIte, map_mul, Units.val_mul,
        MulOpposite.unop_mul, Module.End.mul_apply, heckeRepR_sigma]
      rw [ih]; rfl

/-- Kernel `ker (heckeRepR z n) ⊴ Bₙ` of the Hecke representation with parameter `z`. -/
noncomputable def heckeKerR {R : Type*} [CommRing R] (z : R) (n : ℕ) : Subgroup (BraidGroup n) :=
  (heckeRepR z n).ker

/-! ## 2. Lemma 3.1 (HOMFLY slice invariance) and Lemma 3.2 (root-of-unity generator powers) -/

private lemma laurent_C_mul_T_coeff {R : Type*} [CommRing R] (c : R) (k : ℤ) :
    (LaurentPolynomial.C c * LaurentPolynomial.T k).coeff = Finsupp.single k c := by
  rw [← LaurentPolynomial.single_eq_C_mul_T]; rfl

private lemma laurent_coeff_T_mul {R : Type*} [CommRing R] (j : ℤ) (p : LaurentPolynomial R) (k : ℤ) :
    (LaurentPolynomial.T j * p).coeff k = p.coeff (k - j) := by
  have hT : (LaurentPolynomial.T j : LaurentPolynomial R).coeff = Finsupp.single j 1 := by
    rw [← one_mul (LaurentPolynomial.T j), ← map_one LaurentPolynomial.C, laurent_C_mul_T_coeff]
  rw [AddMonoidAlgebra.coeff_mul, hT, Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum]
  by_cases hmem : k - j ∈ p.coeff.support
  · rw [Finset.sum_eq_single (k - j)]
    · simp
    · intro m₂ _ hne
      have hne' : j + m₂ ≠ k := fun h => hne (by omega)
      simp [hne']
    · intro h; exact False.elim (h hmem)
  · rw [Finsupp.notMem_support_iff.mp hmem]
    refine Finset.sum_eq_zero fun m₂ hm₂ => ?_
    have hne : j + m₂ ≠ k := fun h => hmem (by rw [show k - j = m₂ by omega]; exact hm₂)
    simp [hne]

private lemma laurent_coeff_C_mul {R : Type*} [CommRing R] (c : R) (p : LaurentPolynomial R) (k : ℤ) :
    (LaurentPolynomial.C c * p).coeff k = c * p.coeff k := by
  have hC : (LaurentPolynomial.C c : LaurentPolynomial R).coeff = Finsupp.single 0 c := by
    rw [← mul_one (LaurentPolynomial.C c), ← LaurentPolynomial.T_zero, laurent_C_mul_T_coeff]
  rw [AddMonoidAlgebra.coeff_mul, hC, Finsupp.sum_single_index (by simp)]
  rw [Finsupp.sum]
  by_cases hmem : k ∈ p.coeff.support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro m₂ _ hne
      simp [hne]
    · intro h; exact False.elim (h hmem)
  · rw [Finsupp.notMem_support_iff.mp hmem, mul_zero]
    refine Finset.sum_eq_zero fun m₂ hm₂ => ?_
    have hne : m₂ ≠ k := fun h => hmem (h ▸ hm₂)
    simp [hne]

/-- Coefficient-mapping ring homomorphism `R[T, T⁻¹] →+* S[T, T⁻¹]`. -/
noncomputable def laurentMapRingHom {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    LaurentPolynomial R →+* LaurentPolynomial S :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp f)
    ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
      by rw [← LaurentPolynomial.T_add]; simp, by rw [← LaurentPolynomial.T_add]; simp⟩

@[simp]
lemma laurentMapRingHom_coeff {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (p : LaurentPolynomial R) (k : ℤ) :
    (laurentMapRingHom f p).coeff k = f (p.coeff k) := by
  induction p using LaurentPolynomial.induction_on' with
  | C_mul_T j c =>
    rw [map_mul]
    have hC : laurentMapRingHom f (LaurentPolynomial.C c) = LaurentPolynomial.C (f c) := by
      unfold laurentMapRingHom; rw [LaurentPolynomial.eval₂_C]; rfl
    have hT : laurentMapRingHom f (LaurentPolynomial.T j) = LaurentPolynomial.T j := by
      unfold laurentMapRingHom; rw [LaurentPolynomial.eval₂_T]
      let u : (LaurentPolynomial S)ˣ :=
        ⟨LaurentPolynomial.T 1, LaurentPolynomial.T (-1),
          by rw [← LaurentPolynomial.T_add]; simp, by rw [← LaurentPolynomial.T_add]; simp⟩
      change ((u ^ j : (LaurentPolynomial S)ˣ) : LaurentPolynomial S) = LaurentPolynomial.T j
      cases j with
      | ofNat m =>
        change ((u ^ (m : ℤ) : (LaurentPolynomial S)ˣ) : LaurentPolynomial S) = LaurentPolynomial.T (m : ℤ)
        rw [zpow_natCast, Units.val_pow_eq_pow_val]
        induction m with
        | zero => simp
        | succ m ih =>
          rw [pow_succ, ih]; change LaurentPolynomial.T _ * LaurentPolynomial.T 1 = _
          rw [← LaurentPolynomial.T_add]; exact congrArg LaurentPolynomial.T (by omega)
      | negSucc m =>
        rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
        change (LaurentPolynomial.T (-1)) ^ (m + 1) = LaurentPolynomial.T (Int.negSucc m)
        induction m with
        | zero => simp [Int.negSucc_eq]
        | succ m ih =>
          rw [pow_succ, ih, ← LaurentPolynomial.T_add]
          exact congrArg LaurentPolynomial.T (by simp [Int.negSucc_eq]; omega)
    rw [hC, hT, laurent_C_mul_T_coeff, laurent_C_mul_T_coeff, Finsupp.single_apply, Finsupp.single_apply]
    split_ifs <;> simp
  | add g h hg hh =>
    rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, Finsupp.add_apply, map_add, hg, hh]

/-- Ring homomorphism `HomflyRing →+* ℂ[a, a⁻¹]` evaluating `z ↦ q - q⁻¹` (for `q ≠ 0, ±1`). -/
noncomputable def homflySliceHom {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1) :
    HomflyRing →+* LaurentPolynomial ℂ :=
  have hsub : q - q⁻¹ ≠ 0 := by
    intro h0
    have hsq : q ^ 2 = 1 := by
      have h1 : q = q⁻¹ := sub_eq_zero.mp h0
      have := congrArg (· * q) h1
      rw [inv_mul_cancel₀ hq0] at this; linear_combination this
    rcases sq_eq_one_iff.mp hsq with rfl | rfl
    · exact hq1 rfl
    · exact hqm1 rfl
  let zu : (LaurentPolynomial ℂ)ˣ :=
    ⟨LaurentPolynomial.C (q - q⁻¹), LaurentPolynomial.C (q - q⁻¹)⁻¹,
      by rw [← map_mul, mul_inv_cancel₀ hsub, map_one],
      by rw [← map_mul, inv_mul_cancel₀ hsub, map_one]⟩
  LaurentPolynomial.eval₂ (laurentMapRingHom (Int.castRingHom ℂ)) zu

lemma homflySliceAt_eq_hom {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1) (P : HomflyRing) :
    homflySliceAt P q = homflySliceHom hq0 hq1 hqm1 P := by
  unfold homflySliceAt homflySliceHom
  induction P using LaurentPolynomial.induction_on' with
  | C_mul_T k p =>
    rw [laurent_C_mul_T_coeff, Finsupp.sum_single_index (by simp), map_mul,
      LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
    congr 1
    · ext j; simp [laurentMapRingHom_coeff]
    · cases k with
      | ofNat m => simp [Units.val_pow_eq_pow_val, map_pow]
      | negSucc m =>
        rw [zpow_negSucc, zpow_negSucc, ← inv_pow, ← inv_pow, Units.val_pow_eq_pow_val]
        change LaurentPolynomial.C ((q - q⁻¹)⁻¹ ^ (m + 1)) = (LaurentPolynomial.C (q - q⁻¹)⁻¹) ^ (m + 1)
        rw [map_pow]
  | add f g hf hg =>
    rw [map_add, ← hf, ← hg]
    simp only [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.mapRange_add (fun _ _ => Int.cast_add _ _),
        AddMonoidAlgebra.ofCoeff_add, add_mul])

/-- **Lemma 3.1**: For complex `q ∉ {0, 1, -1}`, if `h ∈ heckeKerR (q - q⁻¹) n` and `e(h) = 0`, then `cl(h β)` and
`cl(β)` have identical HOMFLY slice `P(a, q)` for every `β ∈ Bₙ`. -/
lemma lemma_3_1_homflySlice_inv {n : ℕ} {q : ℂ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) (hqm1 : q ≠ -1)
    (w_h w_β : BraidWord n) (hh : braidOf w_h ∈ heckeKerR (q - q⁻¹) n) (hexp : wordExpSum w_h = 0) :
    homflySliceAt (homflyBraid (w_h ++ w_β)) q = homflySliceAt (homflyBraid w_β) q := by
  let φ := homflySliceHom hq0 hq1 hqm1
  have hφ_z : φ (LaurentPolynomial.T 1) = LaurentPolynomial.C (q - q⁻¹) := by
    simp [φ, homflySliceHom, LaurentPolynomial.eval₂_T]
  -- Show φ (ocneanuTrace n v) depends only on φ ∘ v
  have hocn : ∀ (m : ℕ) (v₁ v₂ : Equiv.Perm (Fin m) → HomflyRing),
      (∀ π, φ (v₁ π) = φ (v₂ π)) → φ (ocneanuTrace m v₁) = φ (ocneanuTrace m v₂) := by
    intro m
    induction m with
    | zero => intro _ _ _; rfl
    | succ m ih =>
      cases m with
      | zero => intro v₁ v₂ hv; exact hv 1
      | succ m =>
        intro v₁ v₂ hv
        simp only [ocneanuTrace, map_sum]
        refine Finset.sum_congr rfl fun π _ => ?_
        rw [map_mul, map_mul, hv π]
  rw [homflySliceAt_eq_hom hq0 hq1 hqm1, homflySliceAt_eq_hom hq0 hq1 hqm1]
  unfold homflyBraid
  rw [wordExpSum_append, hexp, zero_add, map_mul, map_mul]
  congr 1
  apply hocn
  intro π
  rw [heckeWord_eq_heckeWordR, heckeWord_eq_heckeWordR, heckeWordR_map, heckeWordR_map, hφ_z]
  have hhecke : heckeWordR (LaurentPolynomial.C (q - q⁻¹))
      (fun σ => φ (if σ = 1 then 1 else 0)) (w_h ++ w_β) =
      heckeWordR (LaurentPolynomial.C (q - q⁻¹))
      (fun σ => φ (if σ = 1 then 1 else 0)) w_β := by
    rw [heckeWordR_append]
    congr 1
    -- Lift hh from ℂ to LaurentPolynomial ℂ via C
    have hC : ∀ (w : BraidWord n) (v : Equiv.Perm (Fin n) → ℂ) (σ : Equiv.Perm (Fin n)),
        LaurentPolynomial.C (heckeWordR (q - q⁻¹) v w σ) =
          heckeWordR (LaurentPolynomial.C (q - q⁻¹)) (fun τ => LaurentPolynomial.C (v τ)) w σ :=
      fun w v σ => heckeWordR_map (LaurentPolynomial.C (R := ℂ)) (q - q⁻¹) v w σ
    have hinit : (fun σ : Equiv.Perm (Fin n) => φ (if σ = 1 then 1 else 0)) =
        fun σ => LaurentPolynomial.C (if σ = 1 then (1 : ℂ) else 0) := by
      funext σ; split_ifs <;> simp
    rw [hinit]
    funext σ
    rw [← hC w_h (fun τ => if τ = 1 then (1 : ℂ) else 0) σ]
    have h1 := heckeRepR_braidOf (q - q⁻¹) w_h (fun τ => if τ = 1 then (1 : ℂ) else 0)
    rw [heckeKerR, MonoidHom.mem_ker] at hh
    rw [hh, Units.val_one, MulOpposite.unop_one, Module.End.one_apply] at h1
    rw [← h1]
  exact congrFun hhecke π

/-- **Lemma 3.2**: If `q` is a `d`-th root of unity (`d ≥ 1`) with `q² ≠ 1` and `q² ≠ -1`,
then `NC(σ₁^{2d}) ≤ ker(heckeRepR (q - q⁻¹) n)`. -/
lemma lemma_3_2_hecke_power_kernel {n : ℕ} (hn : 2 ≤ n) {q : ℂ} {d : ℕ} (hd : 1 ≤ d)
    (hqd : q ^ d = 1) (hq2 : q ^ 2 ≠ 1) (hq2m : q ^ 2 ≠ -1) :
    Subgroup.normalClosure {(sigma (n := n) ⟨0, by omega⟩) ^ (2 * d)} ≤ heckeKerR (q - q⁻¹) n := by
  have hq0 : q ≠ 0 := by intro h; rw [h, zero_pow (by omega)] at hqd; norm_num at hqd
  have hqadd : q + q⁻¹ ≠ 0 := by
    intro h
    have := congrArg (· * q) h
    rw [add_mul, inv_mul_cancel₀ hq0, zero_mul] at this
    exact hq2m (by linear_combination this)
  have : (heckeKerR (q - q⁻¹) n).Normal := by unfold heckeKerR; infer_instance
  refine Subgroup.normalClosure_le_normal ?_
  intro β hβ
  rw [Set.mem_singleton_iff] at hβ
  subst hβ
  change (sigma (n := n) ⟨0, by omega⟩) ^ (2 * d) ∈ (heckeRepR (q - q⁻¹) n).ker
  rw [MonoidHom.mem_ker]
  apply Units.ext; apply MulOpposite.unop_injective
  refine LinearMap.ext fun v => ?_
  have hpow : ∀ k : ℕ,
      MulOpposite.unop ((heckeRepR (q - q⁻¹) n ((sigma ⟨0, by omega⟩) ^ k) :
        (Module.End ℂ (Equiv.Perm (Fin n) → ℂ))ᵐᵒᵖ)) =
      (heckeStepLin (q - q⁻¹) (⟨0, by omega⟩, true)) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, map_mul, Units.val_mul, MulOpposite.unop_mul, ih, heckeRepR_sigma, pow_succ']
      rfl
  rw [hpow (2 * d), Units.val_one, MulOpposite.unop_one, Module.End.one_apply]
  set T : Module.End ℂ (Equiv.Perm (Fin n) → ℂ) := heckeStepLin (q - q⁻¹) (⟨0, by omega⟩, true)
  -- Quadratic identity: T (T v) - (q - q⁻¹) • T v - v = 0
  have hquad : ∀ u : Equiv.Perm (Fin n) → ℂ, T (T u) = (q - q⁻¹) • T u + u := by
    intro u
    have hsub := heckeStepR_sub (q - q⁻¹) (T u) ⟨0, by omega⟩
    have hinv : heckeStepR (q - q⁻¹) (T u) (⟨0, by omega⟩, false) = u :=
      heckeStepR_pos_neg (q - q⁻¹) u ⟨0, by omega⟩
    change T (T u) - heckeStepR (q - q⁻¹) (T u) (⟨0, by omega⟩, false) = (q - q⁻¹) • T u at hsub
    rw [hinv] at hsub
    exact eq_add_of_sub_eq hsub
  let v₁ : Equiv.Perm (Fin n) → ℂ := (q + q⁻¹)⁻¹ • (T v + q⁻¹ • v)
  let v₂ : Equiv.Perm (Fin n) → ℂ := (q + q⁻¹)⁻¹ • (q • v - T v)
  have hsum : v₁ + v₂ = v := by
    ext π
    simp only [v₁, v₂, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have h1 : q ^ 2 + 1 ≠ 0 := fun h => hq2m (by linear_combination h)
    field_simp [hqadd, hq0, h1]; ring
  have hTv₁ : T v₁ = q • v₁ := by
    simp only [v₁, map_smul, map_add, hquad]
    ext π; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hqadd, hq0]; ring
  have hTv₂ : T v₂ = (-q⁻¹) • v₂ := by
    simp only [v₂, map_smul, map_sub, hquad]
    ext π; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hqadd, hq0]; ring
  have hTpow : ∀ (k : ℕ) (u : Equiv.Perm (Fin n) → ℂ) (c : ℂ), T u = c • u → (T ^ k) u = c ^ k • u := by
    intro k u c hc
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, hc, smul_smul, pow_succ', mul_comm]
  rw [← hsum, map_add, hTpow (2 * d) v₁ q hTv₁, hTpow (2 * d) v₂ (-q⁻¹) hTv₂]
  have hq2d : q ^ (2 * d) = 1 := by rw [mul_comm, pow_mul, hqd, one_pow]
  have hqm2d : (-q⁻¹) ^ (2 * d) = 1 := by
    rw [pow_mul, neg_sq, ← pow_mul, mul_comm 2 d, pow_mul, inv_pow, hqd, inv_one, one_pow]
  rw [hq2d, hqm2d, one_smul, one_smul]

/-! ## 3. Lemma 3.5: The 124-letter word `hₑ ∈ B₄` in `ker(H₄(±i)) \ Z(B₄)` -/

/-- Formal commutator word `[u, v] = u v u⁻¹ v⁻¹`. -/
def commWord {n : ℕ} (u v : BraidWord n) : BraidWord n :=
  u ++ v ++ invWord u ++ invWord v

/-- The 124-letter word `hₑ = [[[[x, y], x], x], x]` in `B₄` from Lemma 3.5. -/
def heWord4 : BraidWord 4 :=
  let x : BraidWord 4 := [(⟨0, by decide⟩, true), (⟨2, by decide⟩, false)]
  let y : BraidWord 4 := [(⟨1, by decide⟩, true)] ++ x ++ [(⟨1, by decide⟩, false)]
  let c1 := commWord x y
  let c2 := commWord c1 x
  let c3 := commWord c2 x
  commWord c3 x

lemma wordExpSum_commWord {n : ℕ} (u v : BraidWord n) :
    wordExpSum (commWord u v) = 0 := by
  simp only [commWord, wordExpSum_append, wordExpSum_invWord]; ring

lemma wordExpSum_heWord4 : wordExpSum heWord4 = 0 := wordExpSum_commWord _ _

/-- Gaussian integers `ℤ[i]` for pure-kernel verification of `hₑ ∈ ker(H₄(±i))`. -/
@[ext]
structure GaussInt where
  re : ℤ
  im : ℤ
  deriving DecidableEq

instance : Zero GaussInt := ⟨⟨0, 0⟩⟩
instance : One GaussInt := ⟨⟨1, 0⟩⟩
instance : Add GaussInt := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg GaussInt := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub GaussInt := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul GaussInt := ⟨fun a b => ⟨a.re * b.re - a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance : NatCast GaussInt := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast GaussInt := ⟨fun n => ⟨n, 0⟩⟩

@[simp] lemma GaussInt.zero_re : (0 : GaussInt).re = 0 := rfl
@[simp] lemma GaussInt.zero_im : (0 : GaussInt).im = 0 := rfl
@[simp] lemma GaussInt.one_re : (1 : GaussInt).re = 1 := rfl
@[simp] lemma GaussInt.one_im : (1 : GaussInt).im = 0 := rfl
@[simp] lemma GaussInt.add_re (a b : GaussInt) : (a + b).re = a.re + b.re := rfl
@[simp] lemma GaussInt.add_im (a b : GaussInt) : (a + b).im = a.im + b.im := rfl
@[simp] lemma GaussInt.neg_re (a : GaussInt) : (-a).re = -a.re := rfl
@[simp] lemma GaussInt.neg_im (a : GaussInt) : (-a).im = -a.im := rfl
@[simp] lemma GaussInt.sub_re (a b : GaussInt) : (a - b).re = a.re - b.re := rfl
@[simp] lemma GaussInt.sub_im (a b : GaussInt) : (a - b).im = a.im - b.im := rfl
@[simp] lemma GaussInt.mul_re (a b : GaussInt) : (a * b).re = a.re * b.re - a.im * b.im := rfl
@[simp] lemma GaussInt.mul_im (a b : GaussInt) : (a * b).im = a.re * b.im + a.im * b.re := rfl

instance : CommRing GaussInt where
  nsmul := nsmulRec
  zsmul := zsmulRec
  npow := npowRec
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  natCast_zero := rfl
  natCast_succ n := GaussInt.ext (by change ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1; omega) rfl
  intCast_ofNat n := rfl
  intCast_negSucc n := GaussInt.ext (by change Int.negSucc n = -((n + 1 : ℕ) : ℤ); omega) rfl
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

/-- Ring homomorphism `ℤ[i] →+* ℂ` sending `i ↦ q` for any `q ∈ ℂ` with `q² = -1`. -/
def gaussIntToComplex {q : ℂ} (hq : q ^ 2 = -1) : GaussInt →+* ℂ where
  toFun a := (a.re : ℂ) + (a.im : ℂ) * q
  map_one' := by simp
  map_mul' a b := by
    change ((a.re * b.re - a.im * b.im : ℤ) : ℂ) + ((a.re * b.im + a.im * b.re : ℤ) : ℂ) * q =
      ((a.re : ℂ) + (a.im : ℂ) * q) * ((b.re : ℂ) + (b.im : ℂ) * q)
    push_cast
    linear_combination -((a.im : ℂ) * (b.im : ℂ)) * hq
  map_zero' := by simp
  map_add' a b := by
    change ((a.re + b.re : ℤ) : ℂ) + ((a.im + b.im : ℤ) : ℂ) * q =
      ((a.re : ℂ) + (a.im : ℂ) * q) + ((b.re : ℂ) + (b.im : ℂ) * q)
    push_cast; ring

-- Exact 24 distinct permutations of Fin 4 (BFS in S4):
private def perms4 : List (Equiv.Perm (Fin 4)) :=
  [1, Equiv.swap 0 1, Equiv.swap 1 2, Equiv.swap 2 3,
   Equiv.swap 0 1 * Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 2 3,
   Equiv.swap 1 2 * Equiv.swap 0 1, Equiv.swap 1 2 * Equiv.swap 2 3,
   Equiv.swap 2 3 * Equiv.swap 1 2,
   Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1,
   Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3,
   Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 1 2,
   Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 2 3,
   Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 1 2,
   Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 0 1,
   Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 2 3,
   Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 1 2,
   Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 0 1,
   Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 1 2,
   Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 0 1,
   Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 1 2,
   Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 0 1,
   Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 0 1,
   Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 0 1 * Equiv.swap 2 3 * Equiv.swap 1 2 * Equiv.swap 0 1]

private lemma perms4_length : perms4.length = 24 := rfl

private def perm4At (k : Fin 24) : Equiv.Perm (Fin 4) := perms4[k.val]'(by rw [perms4_length]; exact k.isLt)

private def swapIdx4List : Fin 3 → List Nat
  | ⟨0, _⟩ => [1, 0, 6, 5, 9, 3, 2, 12, 14, 4, 15, 17, 7, 19, 8, 10, 21, 11, 22, 13, 23, 16, 18, 20]
  | ⟨1, _⟩ => [2, 4, 0, 8, 1, 11, 9, 13, 3, 6, 16, 5, 18, 7, 17, 20, 10, 14, 12, 22, 15, 23, 19, 21]
  | ⟨2, _⟩ => [3, 5, 7, 0, 10, 1, 12, 2, 13, 15, 4, 16, 6, 8, 19, 9, 11, 21, 20, 14, 18, 17, 23, 22]

private def invBit4List : Fin 3 → List Bool
  | ⟨0, _⟩ => [false, true, false, false, false, true, true, false, false, true, false, false, true, false, true, true, false, true, false, true, false, true, true, true]
  | ⟨1, _⟩ => [false, false, true, false, true, false, false, false, true, true, false, true, false, true, false, false, true, true, true, false, true, false, true, true]
  | ⟨2, _⟩ => [false, false, false, true, false, true, false, true, false, false, true, false, true, true, false, true, true, false, false, true, true, true, false, true]

private def swapIdx4 (g : Fin 3) (k : Fin 24) : Fin 24 :=
  ⟨(swapIdx4List g).getD k.val 0, by revert g k; decide⟩

private def invBit4 (g : Fin 3) (k : Fin 24) : Bool :=
  (invBit4List g).getD k.val false

private lemma swapIdx4_ok : ∀ (g : Fin 3) (k : Fin 24),
    perm4At (swapIdx4 g k) = perm4At k * adjSwap (n := 4) g := by decide

private lemma invBit4_ok : ∀ (g : Fin 3) (k : Fin 24),
    invBit4 g k = decide (perm4At k ⟨g.val + 1, by omega⟩ < perm4At k ⟨g.val, by omega⟩) := by decide

private lemma perm4At_surj : ∀ π : Equiv.Perm (Fin 4), ∃ k : Fin 24, perm4At k = π := by decide

private def heWord4_x : BraidWord 4 := [(⟨0, by decide⟩, true), (⟨2, by decide⟩, false)]
private def heWord4_y : BraidWord 4 := [(⟨1, by decide⟩, true)] ++ heWord4_x ++ [(⟨1, by decide⟩, false)]
private def heWord4_c3 : BraidWord 4 :=
  commWord (commWord (commWord heWord4_x heWord4_y) heWord4_x) heWord4_x

private structure Vec6 (α : Type) where
  x0 : α
  x1 : α
  x2 : α
  x3 : α
  x4 : α
  x5 : α
  deriving DecidableEq

private structure Vec24 (α : Type) where
  b0 : Vec6 α
  b1 : Vec6 α
  b2 : Vec6 α
  b3 : Vec6 α
  deriving DecidableEq

private def Vec24.get {α : Type} (v : Vec24 α) (k : Fin 24) : α :=
  match k.val with
  | 0 => v.b0.x0 | 1 => v.b0.x1 | 2 => v.b0.x2 | 3 => v.b0.x3 | 4 => v.b0.x4 | 5 => v.b0.x5
  | 6 => v.b1.x0 | 7 => v.b1.x1 | 8 => v.b1.x2 | 9 => v.b1.x3 | 10 => v.b1.x4 | 11 => v.b1.x5
  | 12 => v.b2.x0 | 13 => v.b2.x1 | 14 => v.b2.x2 | 15 => v.b2.x3 | 16 => v.b2.x4 | 17 => v.b2.x5
  | 18 => v.b3.x0 | 19 => v.b3.x1 | 20 => v.b3.x2 | 21 => v.b3.x3 | 22 => v.b3.x4 | _ => v.b3.x5

private def Vec24.ofFn {α : Type} (f : Fin 24 → α) : Vec24 α :=
  ⟨⟨f 0, f 1, f 2, f 3, f 4, f 5⟩,
   ⟨f 6, f 7, f 8, f 9, f 10, f 11⟩,
   ⟨f 12, f 13, f 14, f 15, f 16, f 17⟩,
   ⟨f 18, f 19, f 20, f 21, f 22, f 23⟩⟩

private lemma Vec24.get_ofFn {α : Type} (f : Fin 24 → α) (k : Fin 24) :
    (Vec24.ofFn f).get k = f k := by
  fin_cases k <;> rfl

private def heckeStepVec4 (vec : Vec24 GaussInt) (step : Fin 3 × Bool) : Vec24 GaussInt :=
  Vec24.ofFn fun idx =>
    let vπs := vec.get (swapIdx4 step.1 idx)
    let vπ := vec.get idx
    let mul2i : GaussInt := ⟨-2 * vπ.im, 2 * vπ.re⟩
    if step.2 then if invBit4 step.1 idx then vπs + mul2i else vπs
    else if !(invBit4 step.1 idx) then vπs - mul2i else vπs

private def giAdd2i (a b : GaussInt) : GaussInt := ⟨a.re + -2 * b.im, a.im + 2 * b.re⟩
private def giSub2i (a b : GaussInt) : GaussInt := ⟨a.re - -2 * b.im, a.im - 2 * b.re⟩

private def heckeStepVec4Fast (v : Vec24 GaussInt) (step : Fin 3 × Bool) : Vec24 GaussInt :=
  let v0 := v.b0.x0; let v1 := v.b0.x1; let v2 := v.b0.x2; let v3 := v.b0.x3; let v4 := v.b0.x4; let v5 := v.b0.x5
  let v6 := v.b1.x0; let v7 := v.b1.x1; let v8 := v.b1.x2; let v9 := v.b1.x3; let v10 := v.b1.x4; let v11 := v.b1.x5
  let v12 := v.b2.x0; let v13 := v.b2.x1; let v14 := v.b2.x2; let v15 := v.b2.x3; let v16 := v.b2.x4; let v17 := v.b2.x5
  let v18 := v.b3.x0; let v19 := v.b3.x1; let v20 := v.b3.x2; let v21 := v.b3.x3; let v22 := v.b3.x4; let v23 := v.b3.x5
  match step.1.val, step.2 with
  | 0, true =>
    ⟨⟨v1, giAdd2i v0 v1, v6, v5, v9, giAdd2i v3 v5⟩,
     ⟨giAdd2i v2 v6, v12, v14, giAdd2i v4 v9, v15, v17⟩,
     ⟨giAdd2i v7 v12, v19, giAdd2i v8 v14, giAdd2i v10 v15, v21, giAdd2i v11 v17⟩,
     ⟨v22, giAdd2i v13 v19, v23, giAdd2i v16 v21, giAdd2i v18 v22, giAdd2i v20 v23⟩⟩
  | 0, false =>
    ⟨⟨giSub2i v1 v0, v0, giSub2i v6 v2, giSub2i v5 v3, giSub2i v9 v4, v3⟩,
     ⟨v2, giSub2i v12 v7, giSub2i v14 v8, v4, giSub2i v15 v10, giSub2i v17 v11⟩,
     ⟨v7, giSub2i v19 v13, v8, v10, giSub2i v21 v16, v11⟩,
     ⟨giSub2i v22 v18, v13, giSub2i v23 v20, v16, v18, v20⟩⟩
  | 1, true =>
    ⟨⟨v2, v4, giAdd2i v0 v2, v8, giAdd2i v1 v4, v11⟩,
     ⟨v9, v13, giAdd2i v3 v8, giAdd2i v6 v9, v16, giAdd2i v5 v11⟩,
     ⟨v18, giAdd2i v7 v13, v17, v20, giAdd2i v10 v16, giAdd2i v14 v17⟩,
     ⟨giAdd2i v12 v18, v22, giAdd2i v15 v20, v23, giAdd2i v19 v22, giAdd2i v21 v23⟩⟩
  | 1, false =>
    ⟨⟨giSub2i v2 v0, giSub2i v4 v1, v0, giSub2i v8 v3, v1, giSub2i v11 v5⟩,
     ⟨giSub2i v9 v6, giSub2i v13 v7, v3, v6, giSub2i v16 v10, v5⟩,
     ⟨giSub2i v18 v12, v7, giSub2i v17 v14, giSub2i v20 v15, v10, v14⟩,
     ⟨v12, giSub2i v22 v19, v15, giSub2i v23 v21, v19, v21⟩⟩
  | _, true =>
    ⟨⟨v3, v5, v7, giAdd2i v0 v3, v10, giAdd2i v1 v5⟩,
     ⟨v12, giAdd2i v2 v7, v13, v15, giAdd2i v4 v10, v16⟩,
     ⟨giAdd2i v6 v12, giAdd2i v8 v13, v19, giAdd2i v9 v15, giAdd2i v11 v16, v21⟩,
     ⟨v20, giAdd2i v14 v19, giAdd2i v18 v20, giAdd2i v17 v21, v23, giAdd2i v22 v23⟩⟩
  | _, false =>
    ⟨⟨giSub2i v3 v0, giSub2i v5 v1, giSub2i v7 v2, v0, giSub2i v10 v4, v1⟩,
     ⟨giSub2i v12 v6, v2, giSub2i v13 v8, giSub2i v15 v9, v4, giSub2i v16 v11⟩,
     ⟨v6, v8, giSub2i v19 v14, v9, v11, giSub2i v21 v17⟩,
     ⟨giSub2i v20 v18, v14, v18, v17, giSub2i v23 v22, v22⟩⟩

private lemma heckeStepVec4Fast_eq (v : Vec24 GaussInt) (step : Fin 3 × Bool) (k : Fin 24) :
    (heckeStepVec4Fast v step).get k = (heckeStepVec4 v step).get k := by
  rcases step with ⟨g, b⟩
  fin_cases g <;> cases b <;> fin_cases k <;> rfl

private def heckeInitVec4 : Vec24 GaussInt :=
  ⟨⟨1, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩, ⟨0, 0, 0, 0, 0, 0⟩⟩

private def vecL1 : Vec24 GaussInt := ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-4, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨-4, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, -8⟩, ⟨0, -2⟩⟩, ⟨⟨0, 0⟩, ⟨0, -2⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩⟩, ⟨⟨-3, 0⟩, ⟨0, 0⟩, ⟨0, -6⟩, ⟨0, 0⟩, ⟨0, -2⟩, ⟨4, 0⟩⟩⟩
private def vecL2 : Vec24 GaussInt := ⟨⟨⟨20, 0⟩, ⟨0, 16⟩, ⟨0, 16⟩, ⟨0, 10⟩, ⟨-12, 0⟩, ⟨-8, 0⟩⟩, ⟨⟨-8, 0⟩, ⟨4, 0⟩, ⟨-8, 0⟩, ⟨0, -12⟩, ⟨0, 0⟩, ⟨0, -6⟩⟩, ⟨⟨0, 8⟩, ⟨0, 0⟩, ⟨0, -6⟩, ⟨0, 0⟩, ⟨4, 0⟩, ⟨9, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 8⟩, ⟨0, 6⟩, ⟨0, 6⟩, ⟨-12, 0⟩⟩⟩
private def vecL3 : Vec24 GaussInt := ⟨⟨⟨-3, 0⟩, ⟨0, -6⟩, ⟨0, -12⟩, ⟨0, -2⟩, ⟨12, 0⟩, ⟨4, 0⟩⟩, ⟨⟨12, 0⟩, ⟨24, 0⟩, ⟨0, 0⟩, ⟨0, 12⟩, ⟨0, 24⟩, ⟨0, 0⟩⟩, ⟨⟨0, 24⟩, ⟨0, 12⟩, ⟨0, 0⟩, ⟨-24, 0⟩, ⟨-12, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨-12, 0⟩, ⟨0, 0⟩, ⟨0, -12⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩
private def vecL4 : Vec24 GaussInt := ⟨⟨⟨-3, 0⟩, ⟨0, -6⟩, ⟨0, -12⟩, ⟨0, -2⟩, ⟨12, 0⟩, ⟨4, 0⟩⟩, ⟨⟨12, 0⟩, ⟨24, 0⟩, ⟨0, 0⟩, ⟨0, 12⟩, ⟨0, 24⟩, ⟨0, 0⟩⟩, ⟨⟨0, 24⟩, ⟨0, 12⟩, ⟨0, 0⟩, ⟨-24, 0⟩, ⟨-12, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨-12, 0⟩, ⟨0, 0⟩, ⟨0, -12⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩
private def vecL5 : Vec24 GaussInt := ⟨⟨⟨-24, 0⟩, ⟨0, -24⟩, ⟨0, -8⟩, ⟨0, -24⟩, ⟨0, 0⟩, ⟨24, 0⟩⟩, ⟨⟨12, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 12⟩, ⟨0, -8⟩, ⟨0, -6⟩⟩, ⟨⟨0, 12⟩, ⟨0, -6⟩, ⟨0, 0⟩, ⟨-12, 0⟩, ⟨12, 0⟩, ⟨0, 0⟩⟩, ⟨⟨-15, 0⟩, ⟨0, 0⟩, ⟨0, -20⟩, ⟨0, 0⟩, ⟨0, -12⟩, ⟨16, 0⟩⟩⟩
private def vecL6 : Vec24 GaussInt := ⟨⟨⟨-28, 0⟩, ⟨0, -32⟩, ⟨0, -32⟩, ⟨0, -26⟩, ⟨36, 0⟩, ⟨28, 0⟩⟩, ⟨⟨-8, 0⟩, ⟨4, 0⟩, ⟨28, 0⟩, ⟨0, -12⟩, ⟨0, 0⟩, ⟨0, 30⟩⟩, ⟨⟨0, -40⟩, ⟨0, 0⟩, ⟨0, -6⟩, ⟨48, 0⟩, ⟨4, 0⟩, ⟨9, 0⟩⟩, ⟨⟨48, 0⟩, ⟨36, 0⟩, ⟨0, 56⟩, ⟨0, 42⟩, ⟨0, 42⟩, ⟨-48, 0⟩⟩⟩
private def vecL7 : Vec24 GaussInt := ⟨⟨⟨-3, 0⟩, ⟨0, -6⟩, ⟨0, 24⟩, ⟨0, -2⟩, ⟨-24, 0⟩, ⟨4, 0⟩⟩, ⟨⟨-24, 0⟩, ⟨-24, 0⟩, ⟨-24, 0⟩, ⟨0, -24⟩, ⟨0, -24⟩, ⟨0, -24⟩⟩, ⟨⟨0, -24⟩, ⟨0, -24⟩, ⟨0, -24⟩, ⟨24, 0⟩, ⟨24, 0⟩, ⟨24, 0⟩⟩, ⟨⟨0, 0⟩, ⟨24, 0⟩, ⟨0, 0⟩, ⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩
private def vecL8 : Vec24 GaussInt := ⟨⟨⟨0, 0⟩, ⟨0, -2⟩, ⟨0, 24⟩, ⟨0, 0⟩, ⟨-24, 0⟩, ⟨1, 0⟩⟩, ⟨⟨-24, 0⟩, ⟨-24, 0⟩, ⟨-24, 0⟩, ⟨0, -24⟩, ⟨0, -24⟩, ⟨0, -24⟩⟩, ⟨⟨0, -24⟩, ⟨0, -24⟩, ⟨0, -24⟩, ⟨24, 0⟩, ⟨24, 0⟩, ⟨24, 0⟩⟩, ⟨⟨0, 0⟩, ⟨24, 0⟩, ⟨0, 0⟩, ⟨0, 24⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩

private def vecR1 : Vec24 GaussInt := ⟨⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩, ⟨⟨0, 6⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨-12, 0⟩, ⟨0, 0⟩, ⟨-4, 0⟩⟩, ⟨⟨-3, 0⟩, ⟨-4, 0⟩, ⟨0, -6⟩, ⟨0, -8⟩, ⟨0, -2⟩, ⟨4, 0⟩⟩⟩
private def vecR2 : Vec24 GaussInt := ⟨⟨⟨-39, 0⟩, ⟨0, -44⟩, ⟨0, -30⟩, ⟨0, -28⟩, ⟨24, 0⟩, ⟨32, 0⟩⟩, ⟨⟨24, 0⟩, ⟨-4, 0⟩, ⟨20, 0⟩, ⟨0, 18⟩, ⟨0, -8⟩, ⟨0, 16⟩⟩, ⟨⟨0, -8⟩, ⟨0, -2⟩, ⟨0, 16⟩, ⟨12, 0⟩, ⟨4, 0⟩, ⟨-12, 0⟩⟩, ⟨⟨4, 0⟩, ⟨4, 0⟩, ⟨0, 0⟩, ⟨0, 6⟩, ⟨0, 0⟩, ⟨4, 0⟩⟩⟩
private def vecR3 : Vec24 GaussInt := ⟨⟨⟨24, 0⟩, ⟨0, 24⟩, ⟨0, 24⟩, ⟨0, 12⟩, ⟨-24, 0⟩, ⟨-12, 0⟩⟩, ⟨⟨-8, 0⟩, ⟨0, 0⟩, ⟨-12, 0⟩, ⟨0, -12⟩, ⟨0, 0⟩, ⟨0, -12⟩⟩, ⟨⟨0, 24⟩, ⟨0, 0⟩, ⟨0, -6⟩, ⟨-24, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩⟩, ⟨⟨-24, 0⟩, ⟨-12, 0⟩, ⟨0, -24⟩, ⟨0, -12⟩, ⟨0, -12⟩, ⟨12, 0⟩⟩⟩
private def vecR4 : Vec24 GaussInt := ⟨⟨⟨-3, 0⟩, ⟨0, -6⟩, ⟨0, -36⟩, ⟨0, -2⟩, ⟨36, 0⟩, ⟨4, 0⟩⟩, ⟨⟨36, 0⟩, ⟨48, 0⟩, ⟨24, 0⟩, ⟨0, 36⟩, ⟨0, 48⟩, ⟨0, 24⟩⟩, ⟨⟨0, 48⟩, ⟨0, 36⟩, ⟨0, 24⟩, ⟨-48, 0⟩, ⟨-36, 0⟩, ⟨-24, 0⟩⟩, ⟨⟨0, 0⟩, ⟨-36, 0⟩, ⟨0, 0⟩, ⟨0, -36⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩⟩
private def vecR5 : Vec24 GaussInt := ⟨⟨⟨-24, 0⟩, ⟨0, -24⟩, ⟨0, -24⟩, ⟨0, -24⟩, ⟨24, 0⟩, ⟨24, 0⟩⟩, ⟨⟨32, 0⟩, ⟨24, 0⟩, ⟨12, 0⟩, ⟨0, 42⟩, ⟨0, 24⟩, ⟨0, 12⟩⟩, ⟨⟨0, 42⟩, ⟨0, 12⟩, ⟨0, 16⟩, ⟨-52, 0⟩, ⟨-12, 0⟩, ⟨-24, 0⟩⟩, ⟨⟨-15, 0⟩, ⟨-24, 0⟩, ⟨0, -20⟩, ⟨0, -32⟩, ⟨0, -12⟩, ⟨16, 0⟩⟩⟩
private def vecR6 : Vec24 GaussInt := ⟨⟨⟨-39, 0⟩, ⟨0, -44⟩, ⟨0, 30⟩, ⟨0, -28⟩, ⟨-36, 0⟩, ⟨32, 0⟩⟩, ⟨⟨-36, 0⟩, ⟨-76, 0⟩, ⟨-28, 0⟩, ⟨0, -42⟩, ⟨0, -80⟩, ⟨0, -32⟩⟩, ⟨⟨0, -80⟩, ⟨0, -62⟩, ⟨0, -32⟩, ⟨84, 0⟩, ⟨64, 0⟩, ⟨36, 0⟩⟩, ⟨⟨4, 0⟩, ⟨64, 0⟩, ⟨0, 0⟩, ⟨0, 66⟩, ⟨0, 0⟩, ⟨4, 0⟩⟩⟩
private def vecR7 : Vec24 GaussInt := ⟨⟨⟨-24, 0⟩, ⟨0, -24⟩, ⟨0, -24⟩, ⟨0, -24⟩, ⟨24, 0⟩, ⟨24, 0⟩⟩, ⟨⟨-8, 0⟩, ⟨0, 0⟩, ⟨24, 0⟩, ⟨0, -12⟩, ⟨0, 0⟩, ⟨0, 24⟩⟩, ⟨⟨0, -24⟩, ⟨0, 0⟩, ⟨0, -6⟩, ⟨24, 0⟩, ⟨0, 0⟩, ⟨9, 0⟩⟩, ⟨⟨24, 0⟩, ⟨24, 0⟩, ⟨0, 24⟩, ⟨0, 24⟩, ⟨0, 24⟩, ⟨-24, 0⟩⟩⟩

private def wordSlice (w : BraidWord 4) (a b : ℕ) : BraidWord 4 := (w.drop a).take (b - a)

private lemma wordSlice_split (w : BraidWord 4) :
    w.length = 62 →
    w = wordSlice w 0 8 ++ wordSlice w 8 16 ++ wordSlice w 16 24 ++ wordSlice w 24 32 ++
        wordSlice w 32 40 ++ wordSlice w 40 48 ++ wordSlice w 48 56 ++ wordSlice w 56 62 := by
  intro hw
  have h1 : ∀ a b c : ℕ, a ≤ b → b ≤ c → wordSlice w a b ++ wordSlice w b c = wordSlice w a c := by
    intro a b c hab hbc
    unfold wordSlice
    have hdrop : w.drop b = (w.drop a).drop (b - a) := by rw [List.drop_drop, Nat.add_sub_cancel' hab]
    rw [hdrop]
    have htake : (w.drop a).take (b - a) ++ ((w.drop a).drop (b - a)).take (c - b) =
        (w.drop a).take ((b - a) + (c - b)) := by
      have h := List.take_append_drop (b - a) ((w.drop a).take ((b - a) + (c - b)))
      rw [List.take_take, Nat.min_eq_left (Nat.le_add_right _ _), List.drop_take,
        Nat.add_sub_cancel_left] at h
      exact h
    rw [htake, show (b - a) + (c - b) = c - a by omega]
  rw [h1 0 8 16 (by omega) (by omega), h1 0 16 24 (by omega) (by omega),
      h1 0 24 32 (by omega) (by omega), h1 0 32 40 (by omega) (by omega),
      h1 0 40 48 (by omega) (by omega), h1 0 48 56 (by omega) (by omega),
      h1 0 56 62 (by omega) (by omega)]
  simp [wordSlice, hw]

private lemma heWord4_vecL1 : (wordSlice (heWord4_c3 ++ heWord4_x) 0 8).foldl heckeStepVec4Fast heckeInitVec4 = vecL1 := by decide
private lemma heWord4_vecL2 : (wordSlice (heWord4_c3 ++ heWord4_x) 8 16).foldl heckeStepVec4Fast vecL1 = vecL2 := by decide
private lemma heWord4_vecL3 : (wordSlice (heWord4_c3 ++ heWord4_x) 16 24).foldl heckeStepVec4Fast vecL2 = vecL3 := by decide
private lemma heWord4_vecL4 : (wordSlice (heWord4_c3 ++ heWord4_x) 24 32).foldl heckeStepVec4Fast vecL3 = vecL4 := by decide
private lemma heWord4_vecL5 : (wordSlice (heWord4_c3 ++ heWord4_x) 32 40).foldl heckeStepVec4Fast vecL4 = vecL5 := by decide
private lemma heWord4_vecL6 : (wordSlice (heWord4_c3 ++ heWord4_x) 40 48).foldl heckeStepVec4Fast vecL5 = vecL6 := by decide
private lemma heWord4_vecL7 : (wordSlice (heWord4_c3 ++ heWord4_x) 48 56).foldl heckeStepVec4Fast vecL6 = vecL7 := by decide
private lemma heWord4_vecL8 : (wordSlice (heWord4_c3 ++ heWord4_x) 56 62).foldl heckeStepVec4Fast vecL7 = vecL8 := by decide

private lemma heWord4_vecR1 : (wordSlice (heWord4_x ++ heWord4_c3) 0 8).foldl heckeStepVec4Fast heckeInitVec4 = vecR1 := by decide
private lemma heWord4_vecR2 : (wordSlice (heWord4_x ++ heWord4_c3) 8 16).foldl heckeStepVec4Fast vecR1 = vecR2 := by decide
private lemma heWord4_vecR3 : (wordSlice (heWord4_x ++ heWord4_c3) 16 24).foldl heckeStepVec4Fast vecR2 = vecR3 := by decide
private lemma heWord4_vecR4 : (wordSlice (heWord4_x ++ heWord4_c3) 24 32).foldl heckeStepVec4Fast vecR3 = vecR4 := by decide
private lemma heWord4_vecR5 : (wordSlice (heWord4_x ++ heWord4_c3) 32 40).foldl heckeStepVec4Fast vecR4 = vecR5 := by decide
private lemma heWord4_vecR6 : (wordSlice (heWord4_x ++ heWord4_c3) 40 48).foldl heckeStepVec4Fast vecR5 = vecR6 := by decide
private lemma heWord4_vecR7 : (wordSlice (heWord4_x ++ heWord4_c3) 48 56).foldl heckeStepVec4Fast vecR6 = vecR7 := by decide
private lemma heWord4_vecR8 : (wordSlice (heWord4_x ++ heWord4_c3) 56 62).foldl heckeStepVec4Fast vecR7 = vecL8 := by decide

private lemma heWord4_vec_eq :
    (heWord4_c3 ++ heWord4_x).foldl heckeStepVec4Fast heckeInitVec4 =
      (heWord4_x ++ heWord4_c3).foldl heckeStepVec4Fast heckeInitVec4 := by
  have hL : (heWord4_c3 ++ heWord4_x).foldl heckeStepVec4Fast heckeInitVec4 = vecL8 := by
    conv_lhs => rw [wordSlice_split (heWord4_c3 ++ heWord4_x) (by decide)]
    simp only [List.foldl_append, heWord4_vecL1, heWord4_vecL2, heWord4_vecL3, heWord4_vecL4,
      heWord4_vecL5, heWord4_vecL6, heWord4_vecL7, heWord4_vecL8]
  have hR : (heWord4_x ++ heWord4_c3).foldl heckeStepVec4Fast heckeInitVec4 = vecL8 := by
    conv_lhs => rw [wordSlice_split (heWord4_x ++ heWord4_c3) (by decide)]
    simp only [List.foldl_append, heWord4_vecR1, heWord4_vecR2, heWord4_vecR3, heWord4_vecR4,
      heWord4_vecR5, heWord4_vecR6, heWord4_vecR7, heWord4_vecR8]
  rw [hL, hR]

private lemma heWord4_hecke_eq_one_gauss :
    heckeWordR (⟨0, 2⟩ : GaussInt) (fun π : Equiv.Perm (Fin 4) => if π = 1 then (1 : GaussInt) else 0)
      heWord4 = fun π => if π = 1 then (1 : GaussInt) else 0 := by
  have h1 : heckeWordR (⟨0, 2⟩ : GaussInt)
      (fun π : Equiv.Perm (Fin 4) => if π = 1 then (1 : GaussInt) else 0) (heWord4_c3 ++ heWord4_x) =
      heckeWordR (⟨0, 2⟩ : GaussInt)
      (fun π : Equiv.Perm (Fin 4) => if π = 1 then (1 : GaussInt) else 0) (heWord4_x ++ heWord4_c3) := by
    have hstep_ok : ∀ (v : Equiv.Perm (Fin 4) → GaussInt) (vec : Vec24 GaussInt) (step : Fin 3 × Bool),
        (∀ k : Fin 24, vec.get k = v (perm4At k)) →
        ∀ k : Fin 24, (heckeStepVec4Fast vec step).get k =
          heckeStepR (⟨0, 2⟩ : GaussInt) v step (perm4At k) := by
      intro v vec step hvec k
      rw [heckeStepVec4Fast_eq]
      unfold heckeStepVec4
      rw [Vec24.get_ofFn]
      have hget1 : vec.get (swapIdx4 step.1 k) = v (perm4At k * adjSwap (n := 4) step.1) := by
        rw [hvec (swapIdx4 step.1 k), swapIdx4_ok]
      have hget2 : vec.get k = v (perm4At k) := hvec k
      have hmul : (⟨-2 * (v (perm4At k)).im, 2 * (v (perm4At k)).re⟩ : GaussInt) =
          (⟨0, 2⟩ : GaussInt) * v (perm4At k) := by ext <;> simp <;> ring
      have hinv := invBit4_ok step.1 k
      have hne_pair : perm4At k ⟨step.1.val, by omega⟩ ≠ perm4At k ⟨step.1.val + 1, by omega⟩ :=
        fun h => by have := congrArg Fin.val ((perm4At k).injective h); dsimp at this; omega
      dsimp only
      rw [hget1, hget2, hmul, hinv]
      unfold heckeStepR adjSwap
      rcases step with ⟨g, b⟩
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases hlt : perm4At k ⟨g.val + 1, by omega⟩ < perm4At k ⟨g.val, by omega⟩
        · have hnot : ¬ (perm4At k ⟨g.val, by omega⟩ < perm4At k ⟨g.val + 1, by omega⟩) := not_lt.mpr hlt.le
          simp [hlt, hnot]
        · have hlt2 : perm4At k ⟨g.val, by omega⟩ < perm4At k ⟨g.val + 1, by omega⟩ :=
            lt_of_le_of_ne (not_lt.mp hlt) hne_pair
          simp [hlt, hlt2]
      · simp only [↓reduceIte]
        by_cases hlt : perm4At k ⟨g.val + 1, by omega⟩ < perm4At k ⟨g.val, by omega⟩
        · simp [hlt]
        · simp [hlt]
    have hword_ok : ∀ (w : BraidWord 4) (v : Equiv.Perm (Fin 4) → GaussInt) (vec : Vec24 GaussInt),
        (∀ k : Fin 24, vec.get k = v (perm4At k)) →
        ∀ k : Fin 24, (w.foldl heckeStepVec4Fast vec).get k =
          heckeWordR (⟨0, 2⟩ : GaussInt) v w (perm4At k) := by
      intro w
      induction w with
      | nil => intro v vec hvec k; exact hvec k
      | cons s ss ihs =>
        intro v vec hvec k
        exact ihs _ _ (hstep_ok v vec s hvec) k
    have hinit : ∀ k : Fin 24, heckeInitVec4.get k =
        (if perm4At k = (1 : Equiv.Perm (Fin 4)) then (1 : GaussInt) else 0) := by decide
    have hL := hword_ok (heWord4_c3 ++ heWord4_x)
      (fun π : Equiv.Perm (Fin 4) => if π = 1 then (1 : GaussInt) else 0) heckeInitVec4 hinit
    have hR := hword_ok (heWord4_x ++ heWord4_c3)
      (fun π : Equiv.Perm (Fin 4) => if π = 1 then (1 : GaussInt) else 0) heckeInitVec4 hinit
    funext π
    rcases perm4At_surj π with ⟨k, rfl⟩
    rw [← hL k, ← hR k, heWord4_vec_eq]
  change heckeWordR (⟨0, 2⟩ : GaussInt) _ (((heWord4_c3 ++ heWord4_x) ++ invWord heWord4_c3) ++ invWord heWord4_x) = _
  rw [heckeWordR_append, heckeWordR_append, h1, ← heckeWordR_append, ← heckeWordR_append]
  have htriv : braidOf ((heWord4_x ++ heWord4_c3) ++ (invWord heWord4_c3 ++ invWord heWord4_x)) = 1 := by
    simp only [braidOf_append, braidOf_invWord]; group
  rw [← heckeRepR_braidOf, htriv, map_one, Units.val_one, MulOpposite.unop_one, Module.End.one_apply]

/-- Left action of a simple generator `T_j` on `R[Sₙ]` with parameter `z : R`. -/
def heckeLeftStepR {R : Type*} [CommRing R] (z : R) {n : ℕ} (j : Fin (n - 1))
    (v : Equiv.Perm (Fin n) → R) : Equiv.Perm (Fin n) → R := fun π =>
  let c : Fin n := ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩
  let d : Fin n := ⟨j.val + 1, Nat.succ_lt_of_lt_pred j.isLt⟩
  v (Equiv.swap c d * π) + if π.symm d < π.symm c then z * v π else 0

private lemma swap_adj_lt_iff {n : ℕ} (i : Fin (n - 1)) (u v : Fin n)
    (h1 : ¬ (u.val = i.val ∧ v.val = i.val + 1)) (h2 : ¬ (u.val = i.val + 1 ∧ v.val = i.val)) :
    let a : Fin n := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
    let b : Fin n := ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
    Equiv.swap a b u < Equiv.swap a b v ↔ u < v := by
  intro a b
  have ha : a.val = i.val := rfl
  have hb : b.val = i.val + 1 := rfl
  by_cases hua : u = a
  · subst hua
    have hvb : v ≠ b := fun h => h1 ⟨rfl, congrArg Fin.val h⟩
    by_cases hva : v = a
    · subst hva; simp
    · rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hva hvb]
      simp only [Fin.lt_def]; omega
  · by_cases hub : u = b
    · subst hub
      have hva : v ≠ a := fun h => h2 ⟨rfl, congrArg Fin.val h⟩
      by_cases hvb : v = b
      · subst hvb; simp
      · rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hva hvb]
        simp only [Fin.lt_def]; omega
    · rw [Equiv.swap_apply_of_ne_of_ne hua hub]
      by_cases hva : v = a
      · subst hva; rw [Equiv.swap_apply_left]; simp only [Fin.lt_def]
        have : u.val ≠ i.val := fun h => hua (Fin.ext h)
        have : u.val ≠ i.val + 1 := fun h => hub (Fin.ext h)
        omega
      · by_cases hvb : v = b
        · subst hvb; rw [Equiv.swap_apply_right]; simp only [Fin.lt_def]
          have : u.val ≠ i.val := fun h => hua (Fin.ext h)
          have : u.val ≠ i.val + 1 := fun h => hub (Fin.ext h)
          omega
        · rw [Equiv.swap_apply_of_ne_of_ne hva hvb]

private lemma heckeLeftStepR_comm_pos {R : Type*} [CommRing R] (z : R) {n : ℕ}
    (j i : Fin (n - 1)) (v : Equiv.Perm (Fin n) → R) :
    heckeStepR z (heckeLeftStepR z j v) (i, true) =
      heckeLeftStepR z j (heckeStepR z v (i, true)) := by
  funext π
  let a : Fin n := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
  let b : Fin n := ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
  let c : Fin n := ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩
  let d : Fin n := ⟨j.val + 1, Nat.succ_lt_of_lt_pred j.isLt⟩
  let s : Equiv.Perm (Fin n) := Equiv.swap c d
  let t : Equiv.Perm (Fin n) := Equiv.swap a b
  change (v (s * (π * t)) + if (π * t).symm d < (π * t).symm c then z * v (π * t) else 0) +
      (if π b < π a then z * (v (s * π) + if π.symm d < π.symm c then z * v π else 0) else 0) =
    (v ((s * π) * t) + if (s * π) b < (s * π) a then z * v (s * π) else 0) +
      (if π.symm d < π.symm c then z * (v (π * t) + if π b < π a then z * v π else 0) else 0)
  rw [mul_assoc]
  by_cases h1 : π a = c ∧ π b = d
  · have hcomm : s * π = π * t := by
      ext x
      simp only [Equiv.Perm.mul_apply, s, t]
      by_cases hxa : x = a
      · subst hxa; rw [h1.1, Equiv.swap_apply_left, Equiv.swap_apply_left, h1.2]
      · by_cases hxb : x = b
        · subst hxb; rw [h1.2, Equiv.swap_apply_right, Equiv.swap_apply_right, h1.1]
        · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
          have hxc : π x ≠ c := fun h => hxa (π.injective (h.trans h1.1.symm))
          have hxd : π x ≠ d := fun h => hxb (π.injective (h.trans h1.2.symm))
          rw [Equiv.swap_apply_of_ne_of_ne hxc hxd]
    have hpc : π.symm c = a := π.injective (by rw [Equiv.apply_symm_apply, h1.1])
    have hpd : π.symm d = b := π.injective (by rw [Equiv.apply_symm_apply, h1.2])
    have hlt_ab : a < b := by simp [a, b, Fin.lt_def]
    have hlt_cd : c < d := by simp [c, d, Fin.lt_def]
    have hc1 : (π * t).symm d < (π * t).symm c := by
      simp only [Equiv.Perm.mul_def, Equiv.symm_trans_apply, hpd, hpc, t, Equiv.symm_swap,
        Equiv.swap_apply_right, Equiv.swap_apply_left]; exact hlt_ab
    have hc2 : ¬ (π b < π a) := by rw [h1.1, h1.2]; exact not_lt.mpr hlt_cd.le
    have hc3 : (s * π) b < (s * π) a := by
      simp only [Equiv.Perm.mul_apply, h1.1, h1.2, s, Equiv.swap_apply_right, Equiv.swap_apply_left]
      exact hlt_cd
    have hc4 : ¬ (π.symm d < π.symm c) := by rw [hpc, hpd]; exact not_lt.mpr hlt_ab.le
    simp only [hc1, hc2, hc3, hc4, ↓reduceIte]
    rw [hcomm]
  · by_cases h2 : π a = d ∧ π b = c
    · have hcomm : s * π = π * t := by
        ext x
        simp only [Equiv.Perm.mul_apply, s, t]
        by_cases hxa : x = a
        · subst hxa; rw [h2.1, Equiv.swap_apply_right, Equiv.swap_apply_left, h2.2]
        · by_cases hxb : x = b
          · subst hxb; rw [h2.2, Equiv.swap_apply_left, Equiv.swap_apply_right, h2.1]
          · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
            have hxc : π x ≠ c := fun h => hxb (π.injective (h.trans h2.2.symm))
            have hxd : π x ≠ d := fun h => hxa (π.injective (h.trans h2.1.symm))
            rw [Equiv.swap_apply_of_ne_of_ne hxc hxd]
      have hpc : π.symm c = b := π.injective (by rw [Equiv.apply_symm_apply, h2.2])
      have hpd : π.symm d = a := π.injective (by rw [Equiv.apply_symm_apply, h2.1])
      have hlt_ab : a < b := by simp [a, b, Fin.lt_def]
      have hlt_cd : c < d := by simp [c, d, Fin.lt_def]
      have hc1 : ¬ ((π * t).symm d < (π * t).symm c) := by
        simp only [Equiv.Perm.mul_def, Equiv.symm_trans_apply, hpd, hpc, t, Equiv.symm_swap,
          Equiv.swap_apply_right, Equiv.swap_apply_left]; exact not_lt.mpr hlt_ab.le
      have hc2 : π b < π a := by rw [h2.1, h2.2]; exact hlt_cd
      have hc3 : ¬ ((s * π) b < (s * π) a) := by
        simp only [Equiv.Perm.mul_apply, h2.1, h2.2, s, Equiv.swap_apply_right, Equiv.swap_apply_left]
        exact not_lt.mpr hlt_cd.le
      have hc4 : π.symm d < π.symm c := by rw [hpc, hpd]; exact hlt_ab
      simp only [hc1, hc2, hc3, hc4, ↓reduceIte]
      rw [hcomm]
    · have hiff1 : ((π * t).symm d < (π * t).symm c) ↔ (π.symm d < π.symm c) := by
        have hsym : ∀ x, (π * t).symm x = t (π.symm x) := fun x => by
          simp [Equiv.Perm.mul_def, t]
        rw [hsym, hsym]
        apply swap_adj_lt_iff i (π.symm d) (π.symm c)
        · rintro ⟨hd, hc⟩
          have hde : π.symm d = a := Fin.ext hd
          have hce : π.symm c = b := Fin.ext hc
          exact h2 ⟨by rw [← hde, Equiv.apply_symm_apply], by rw [← hce, Equiv.apply_symm_apply]⟩
        · rintro ⟨hd, hc⟩
          have hde : π.symm d = b := Fin.ext hd
          have hce : π.symm c = a := Fin.ext hc
          exact h1 ⟨by rw [← hce, Equiv.apply_symm_apply], by rw [← hde, Equiv.apply_symm_apply]⟩
      have hiff2 : ((s * π) b < (s * π) a) ↔ (π b < π a) := by
        simp only [Equiv.Perm.mul_apply]
        apply swap_adj_lt_iff j (π b) (π a)
        · rintro ⟨hb, ha⟩; exact h2 ⟨Fin.ext ha, Fin.ext hb⟩
        · rintro ⟨hb, ha⟩; exact h1 ⟨Fin.ext ha, Fin.ext hb⟩
      simp only [hiff1, hiff2]
      split_ifs <;> ring

private lemma heckeLeftStepR_comm {R : Type*} [CommRing R] (z : R) {n : ℕ}
    (j : Fin (n - 1)) (step : Fin (n - 1) × Bool) (v : Equiv.Perm (Fin n) → R) :
    heckeStepR z (heckeLeftStepR z j v) step = heckeLeftStepR z j (heckeStepR z v step) := by
  rcases step with ⟨i, b⟩
  cases b with
  | true => exact heckeLeftStepR_comm_pos z j i v
  | false =>
    have h1 := heckeLeftStepR_comm_pos z j i (heckeStepR z v (i, false))
    rw [heckeStepR_neg_pos] at h1
    have h2 := congrArg (fun u => heckeStepR z u (i, false)) h1
    rw [heckeStepR_pos_neg] at h2
    exact h2.symm

private lemma heckeLeftStepR_comm_word {R : Type*} [CommRing R] (z : R) {n : ℕ}
    (j : Fin (n - 1)) (w : BraidWord n) (v : Equiv.Perm (Fin n) → R) :
    heckeWordR z (heckeLeftStepR z j v) w = heckeLeftStepR z j (heckeWordR z v w) := by
  induction w generalizing v with
  | nil => rfl
  | cons s ss ih =>
    change heckeWordR z (heckeStepR z (heckeLeftStepR z j v) s) ss =
      heckeLeftStepR z j (heckeWordR z (heckeStepR z v s) ss)
    rw [heckeLeftStepR_comm, ih]

private def permInvCount {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ π p.2 < π p.1).card

private lemma eq_one_of_permInvCount_zero {n : ℕ} {π : Equiv.Perm (Fin n)} (h0 : permInvCount π = 0) :
    π = 1 := by
  have hmono : ∀ a b : Fin n, a < b → π a < π b := by
    intro a b hab
    by_contra hge
    have hne : π a ≠ π b := fun h => hab.ne (π.injective h)
    have hlt : π b < π a := lt_of_le_of_ne (not_lt.mp hge) hne.symm
    have hmem : (a, b) ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ π p.2 < π p.1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hlt⟩
    have hpos : 0 < permInvCount π := Finset.card_pos.mpr ⟨(a, b), hmem⟩
    omega
  ext x
  simp only [Equiv.Perm.coe_one, id_eq]
  have hlt_eq : ∀ k : ℕ, ∀ y : Fin n, y.val = k → π y = y := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro y hy
      by_contra hne
      have hge : k ≤ (π y).val := by
        by_contra hlt
        push Not at hlt
        have hprev := ih (π y).val hlt (π y) rfl
        have := π.injective hprev.symm
        exact hne this.symm
      have hgt : y < π y := lt_of_le_of_ne (by simp [Fin.le_def, hy, hge]) (Ne.symm hne)
      have hinv_gt : y < π.symm y := by
        by_contra hle
        have hlt2 : π.symm y < y := lt_of_le_of_ne (not_lt.mp hle)
          (fun h => hne (by conv_lhs => rw [← h]; rw [Equiv.apply_symm_apply]))
        have hlt2v : (π.symm y).val < k := by rw [← hy]; exact Fin.lt_def.mp hlt2
        have := ih (π.symm y).val hlt2v (π.symm y) rfl
        rw [Equiv.apply_symm_apply] at this
        exact hlt2.ne this.symm
      have := hmono y (π.symm y) hinv_gt
      rw [Equiv.apply_symm_apply] at this
      exact hgt.asymm this
  exact congrArg Fin.val (hlt_eq x.val x rfl)

private lemma heckeWordR_add {R : Type*} [CommRing R] (z : R) {n : ℕ}
    (v₁ v₂ : Equiv.Perm (Fin n) → R) (w : BraidWord n) :
    heckeWordR z (v₁ + v₂) w = heckeWordR z v₁ w + heckeWordR z v₂ w := by
  induction w generalizing v₁ v₂ with
  | nil => rfl
  | cons s ss ih =>
    change heckeWordR z (heckeStepR z (v₁ + v₂) s) ss =
      heckeWordR z (heckeStepR z v₁ s) ss + heckeWordR z (heckeStepR z v₂ s) ss
    have hstep : heckeStepR z (v₁ + v₂) s = heckeStepR z v₁ s + heckeStepR z v₂ s := by
      funext π; rcases s with ⟨i, b⟩; cases b <;>
        simp only [heckeStepR, Pi.add_apply, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> ring
    rw [hstep, ih]

private lemma heckeWordR_smul {R : Type*} [CommRing R] (z : R) {n : ℕ}
    (r : R) (v : Equiv.Perm (Fin n) → R) (w : BraidWord n) :
    heckeWordR z (r • v) w = r • heckeWordR z v w := by
  induction w generalizing v with
  | nil => rfl
  | cons s ss ih =>
    change heckeWordR z (heckeStepR z (r • v) s) ss = r • heckeWordR z (heckeStepR z v s) ss
    have hstep : heckeStepR z (r • v) s = r • heckeStepR z v s := by
      funext π; rcases s with ⟨i, b⟩; cases b <;>
        simp only [heckeStepR, Pi.smul_apply, smul_eq_mul, Bool.false_eq_true, ↓reduceIte] <;> split_ifs <;> ring
    rw [hstep, ih]

private lemma heckeWordR_sum {R : Type*} [CommRing R] (z : R) {n : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → Equiv.Perm (Fin n) → R) (w : BraidWord n) :
    heckeWordR z (∑ i ∈ s, f i) w = ∑ i ∈ s, heckeWordR z (f i) w := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 : (0 : Equiv.Perm (Fin n) → R) = (0 : R) • (0 : Equiv.Perm (Fin n) → R) := by simp
    conv_lhs => rw [h0]
    rw [heckeWordR_smul, zero_smul]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, heckeWordR_add, ih]

/-- If `heckeWordR z e₁ w = e₁`, then `heckeWordR z v w = v` for every `v : Sₙ → R`. -/
lemma heckeWordR_eq_self_of_one {R : Type*} [CommRing R] (z : R) {n : ℕ} (w : BraidWord n)
    (h1 : heckeWordR z (fun π : Equiv.Perm (Fin n) => if π = 1 then (1 : R) else 0) w =
      fun π => if π = 1 then (1 : R) else 0) :
    ∀ v : Equiv.Perm (Fin n) → R, heckeWordR z v w = v := by
  have hbasis : ∀ (k : ℕ) (π : Equiv.Perm (Fin n)), permInvCount π = k →
      heckeWordR z (fun σ => if σ = π then (1 : R) else 0) w = fun σ => if σ = π then (1 : R) else 0 := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro π hk
      by_cases hk0 : k = 0
      · subst hk0; rw [eq_one_of_permInvCount_zero hk]; exact h1
      · -- Since π ≠ 1, π.symm is not monotone, so ∃ j with π.symm (j+1) < π.symm j
        have hex : ∃ j : Fin (n - 1),
            π.symm ⟨j.val + 1, Nat.succ_lt_of_lt_pred j.isLt⟩ <
              π.symm ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩ := by
          by_contra hno
          push Not at hno
          have hle : ∀ a b : Fin n, a ≤ b → π.symm a ≤ π.symm b := by
            intro a b hab
            have hstep : ∀ m : ℕ, ∀ x : Fin n, (hx : x.val + m < n) →
                π.symm x ≤ π.symm ⟨x.val + m, hx⟩ := by
              intro m
              induction m with
              | zero => intro x _; exact le_rfl
              | succ m ihm =>
                intro x hx
                have hx1 : x.val + m < n := by omega
                have hj : x.val + m < n - 1 := by omega
                have h1 := ihm x hx1
                have h2 := hno ⟨x.val + m, hj⟩
                exact h1.trans h2
            have heq : b = ⟨a.val + (b.val - a.val), by omega⟩ := Fin.ext (by simp; omega)
            rw [heq]; exact hstep (b.val - a.val) a (by omega)
          have hinv0 : permInvCount π.symm = 0 := by
            rw [permInvCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro p _ ⟨hlt, hgt⟩
            exact not_lt.mpr (hle p.1 p.2 hlt.le) hgt
          have hsym1 : π.symm = 1 := eq_one_of_permInvCount_zero hinv0
          have hπ1 : π = 1 := by rw [← Equiv.symm_symm π, hsym1]; rfl
          have : permInvCount π = 0 := by
            rw [hπ1, permInvCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro p _ ⟨hlt, hgt⟩; exact hlt.asymm hgt
          omega
        rcases hex with ⟨j, hj⟩
        let c : Fin n := ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩
        let d : Fin n := ⟨j.val + 1, Nat.succ_lt_of_lt_pred j.isLt⟩
        let s : Equiv.Perm (Fin n) := Equiv.swap c d
        let τ : Equiv.Perm (Fin n) := s * π
        have hlt_inv : permInvCount τ < permInvCount π := by
          apply Finset.card_lt_card
          rw [Finset.ssubset_iff_of_subset]
          · refine ⟨(π.symm d, π.symm c), ?_, ?_⟩
            · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, hj, ?_⟩
              simp [c, d, Fin.lt_def]
            · rw [Finset.mem_filter]; rintro ⟨_, _, hbad⟩
              simp only [τ, Equiv.Perm.mul_apply, Equiv.apply_symm_apply, s,
                Equiv.swap_apply_left, Equiv.swap_apply_right] at hbad
              exact (show c < d by simp [c, d, Fin.lt_def]).asymm hbad
          · intro p hp
            rw [Finset.mem_filter] at hp ⊢
            refine ⟨Finset.mem_univ _, hp.2.1, ?_⟩
            have hτ := hp.2.2
            simp only [τ, Equiv.Perm.mul_apply, s] at hτ
            by_cases h1 : π p.2 = c ∧ π p.1 = d
            · rw [h1.1, h1.2]; simp [c, d, Fin.lt_def]
            · by_cases h2 : π p.2 = d ∧ π p.1 = c
              · have hp2 : p.2 = π.symm d := π.injective (by rw [h2.1, Equiv.apply_symm_apply])
                have hp1 : p.1 = π.symm c := π.injective (by rw [h2.2, Equiv.apply_symm_apply])
                rw [hp1, hp2] at hp
                exact absurd hp.2.1 (not_lt.mpr hj.le)
              · exact (swap_adj_lt_iff j (π p.2) (π p.1)
                  (fun ⟨a, b⟩ => h1 ⟨Fin.ext a, Fin.ext b⟩)
                  (fun ⟨a, b⟩ => h2 ⟨Fin.ext a, Fin.ext b⟩)).mp hτ
        have hstep_basis : heckeLeftStepR z j (fun σ => if σ = τ then (1 : R) else 0) =
            fun σ => if σ = π then (1 : R) else 0 := by
          funext σ
          simp only [heckeLeftStepR]
          have hmul : Equiv.swap ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩ ⟨j.val + 1, Nat.succ_lt_of_lt_pred j.isLt⟩ * σ = τ ↔ σ = π := by
            constructor
            · intro h; have := congrArg (Equiv.swap c d * ·) h
              simpa [τ, s, c, d, ← mul_assoc] using this
            · intro h; subst h; rfl
          have hno : ¬ (σ = τ ∧ σ.symm d < σ.symm c) := by
            rintro ⟨rfl, hbad⟩
            have hτd : τ.symm d = π.symm c := by
              simp [τ, s, Equiv.Perm.mul_def, Equiv.symm_swap]
            have hτc : τ.symm c = π.symm d := by
              simp [τ, s, Equiv.Perm.mul_def, Equiv.symm_swap]
            rw [hτd, hτc] at hbad
            exact hj.asymm hbad
          by_cases hστ : σ = τ
          · have hnotlt : ¬ (σ.symm d < σ.symm c) := fun h => hno ⟨hστ, h⟩
            change (if Equiv.swap ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩ ⟨j.val + 1, Nat.succ_lt_of_lt_pred j.isLt⟩ * σ = τ then 1 else 0) +
              (if σ.symm d < σ.symm c then z * (if σ = τ then 1 else 0) else 0) = _
            simp only [hnotlt, ↓reduceIte, add_zero, hmul]
          · simp only [hστ, ↓reduceIte, mul_zero, ite_self, add_zero, hmul]
        rw [← hstep_basis, heckeLeftStepR_comm_word, ih (permInvCount τ) (by omega) τ rfl]
  intro v
  have hv : v = ∑ π : Equiv.Perm (Fin n), v π • (fun σ => if σ = π then (1 : R) else 0) := by
    funext σ; simp [Finset.sum_apply]
  conv_lhs => rw [hv]
  rw [heckeWordR_sum]
  conv_rhs => rw [hv]
  refine Finset.sum_congr rfl fun π _ => ?_
  rw [heckeWordR_smul, hbasis (permInvCount π) π rfl]

/-- **Lemma 3.5**, the part on the Hecke kernel. The exponent sum is `wordExpSum_heWord4`, and
`lemma_3_5_heWord4_not_mem_center` shows that the braid is not central. -/
lemma lemma_3_5_heWord4_mem_heckeKer {q : ℂ} (hq : q ^ 2 = -1) :
    braidOf heWord4 ∈ heckeKerR (q - q⁻¹) 4 := by
  have hqz : q - q⁻¹ = 2 * q := by
    have : q⁻¹ = -q := by
      apply inv_eq_of_mul_eq_one_right
      linear_combination -hq
    rw [this]; ring
  let φ := gaussIntToComplex hq
  have hφz : φ ⟨0, 2⟩ = q - q⁻¹ := by
    rw [hqz]; change ((0 : ℤ) : ℂ) + ((2 : ℤ) : ℂ) * q = 2 * q; push_cast; ring
  have he1 : heckeWordR (q - q⁻¹) (fun π : Equiv.Perm (Fin 4) => if π = 1 then (1 : ℂ) else 0)
      heWord4 = fun π => if π = 1 then (1 : ℂ) else 0 := by
    funext π
    have hmap := heckeWordR_map φ ⟨0, 2⟩
      (fun σ : Equiv.Perm (Fin 4) => if σ = 1 then (1 : GaussInt) else 0) heWord4 π
    rw [heWord4_hecke_eq_one_gauss, hφz] at hmap
    have hinit : (fun σ : Equiv.Perm (Fin 4) => φ (if σ = 1 then (1 : GaussInt) else 0)) =
        fun σ => if σ = 1 then (1 : ℂ) else 0 := by
      funext σ; split_ifs <;> simp
    rw [hinit] at hmap
    rw [← hmap]
    by_cases hπ : π = 1 <;> simp [hπ]
  rw [heckeKerR, MonoidHom.mem_ker]
  apply Units.ext; apply MulOpposite.unop_injective
  refine LinearMap.ext fun v => ?_
  rw [heckeRepR_braidOf, Units.val_one, MulOpposite.unop_one, Module.End.one_apply]
  exact heckeWordR_eq_self_of_one (q - q⁻¹) heWord4 he1 v

lemma lemma_3_5_heWord4_not_mem_center (hCtr : BraidGroupCenter) :
    braidOf heWord4 ∉ Subgroup.center (BraidGroup 4) := by
  intro hmem
  rw [hCtr 4 (by decide), Subgroup.mem_zpowers_iff] at hmem
  rcases hmem with ⟨j, hj⟩
  have hexp := congrArg (expSumHom 4) hj
  rw [map_zpow, expSumHom_fullTwist, expSumHom_braidOf, wordExpSum_heWord4] at hexp
  have hj0 : j = 0 := by
    rw [← ofAdd_zsmul, zsmul_eq_mul] at hexp
    have h1 := Multiplicative.ofAdd.injective hexp
    norm_num at h1; omega
  rw [hj0, zpow_zero] at hj
  -- Show that the Burau matrix of heWord4 at t = 2 modulo 5 differs from 1, by the commutator tree (15 matrix multiplications)
  let t5 : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩
  let φ : BraidGroup 4 →* (Matrix (Fin 4) (Fin 4) (ZMod 5))ˣ := burauHomR t5 4
  have hmat : φ (braidOf heWord4) = 1 := by rw [← hj, map_one]
  let Mx : (Matrix (Fin 4) (Fin 4) (ZMod 5))ˣ :=
    burauGenUnit t5 ⟨0, by decide⟩ * (burauGenUnit t5 ⟨2, by decide⟩)⁻¹
  let My : (Matrix (Fin 4) (Fin 4) (ZMod 5))ˣ :=
    burauGenUnit t5 ⟨1, by decide⟩ * Mx * (burauGenUnit t5 ⟨1, by decide⟩)⁻¹
  let Mc1 := Mx * My * Mx⁻¹ * My⁻¹
  let Mc2 := Mc1 * Mx * Mc1⁻¹ * Mx⁻¹
  let Mc3 := Mc2 * Mx * Mc2⁻¹ * Mx⁻¹
  let Mhe := Mc3 * Mx * Mc3⁻¹ * Mx⁻¹
  have hcomm_eq : ∀ u v : BraidWord 4,
      φ (braidOf (commWord u v)) =
        φ (braidOf u) * φ (braidOf v) * (φ (braidOf u))⁻¹ * (φ (braidOf v))⁻¹ := fun u v => by
    simp only [commWord, braidOf_append, braidOf_invWord, map_mul, map_inv]
  have hMx : φ (braidOf heWord4_x) = Mx := by
    simp only [heWord4_x, braidOf_cons, braidOf_nil, Bool.false_eq_true, ↓reduceIte, mul_one,
      map_mul, map_inv, φ, burauHomR_sigma, Mx]
  have hMy : φ (braidOf heWord4_y) = My := by
    simp only [heWord4_y, List.cons_append, List.nil_append, braidOf_cons, braidOf_append,
      braidOf_nil, Bool.false_eq_true, ↓reduceIte, mul_one, map_mul, map_inv, hMx, φ,
      burauHomR_sigma, My, mul_assoc]
  have hMhe : φ (braidOf heWord4) = Mhe := by
    change φ (braidOf (commWord heWord4_c3 heWord4_x)) = Mhe
    simp only [heWord4_c3, hcomm_eq, hMx, hMy, Mc1, Mc2, Mc3, Mhe]
  rw [hMhe] at hmat
  have hval : (Mhe : Matrix (Fin 4) (Fin 4) (ZMod 5)) = 1 := congrArg Units.val hmat
  have hne : (Mhe : Matrix (Fin 4) (Fin 4) (ZMod 5)) ≠ 1 := by
    change (Mc3.val * Mx.val * Mc3.inv * Mx.inv) ≠ 1
    decide
  exact hne hval

/-! ## 4. HOMFLY `z`-degree/parity, `evalA (-1) = evalA 1`, Jones at `±1`, and Alexander uniqueness -/

/-- Under `HOMFLYIsotopyInvariance`, `homflyKnot K` equals `homflyBraid w` for any single-cycle
closed-braid representative `w` of `K`. -/
lemma homflyKnot_eq_homflyBraid (hWD : HOMFLYIsotopyInvariance) {K : Circle → S3} {n : ℕ}
    {w : BraidWord n} (hCyc : IsSingleCycle (wordPerm w))
    (hIso : OrientedAmbientIsotopic K (closedBraidKnotMap w)) :
    homflyKnot K = homflyBraid w := by
  have hex : ∃ P : HomflyRing, ∃ (m : ℕ) (u : BraidWord m),
      IsSingleCycle (wordPerm u) ∧ OrientedAmbientIsotopic K (closedBraidKnotMap u) ∧
        homflyBraid u = P :=
    ⟨homflyBraid w, n, w, hCyc, hIso, rfl⟩
  rcases Classical.epsilon_spec hex with ⟨m, u, hCycU, hIsoU, hEqU⟩
  unfold homflyKnot
  rw [← hEqU]
  exact hWD m n u w hCycU hCyc (orientedAmbientIsotopic_trans (orientedAmbientIsotopic_symm hIsoU) hIso)

lemma homflySliceKnot_eq (hWD : HOMFLYIsotopyInvariance) {K : Circle → S3} {n : ℕ}
    {w : BraidWord n} (hCyc : IsSingleCycle (wordPerm w))
    (hIso : OrientedAmbientIsotopic K (closedBraidKnotMap w)) (q : ℂ) :
    homflySliceKnot K q = homflySliceAt (homflyBraid w) q := by
  rw [homflySliceKnot, homflyKnot_eq_homflyBraid hWD hCyc hIso]

lemma alexanderPolyKnot_eq (hWD : HOMFLYIsotopyInvariance) {K : Circle → S3} {n : ℕ}
    {w : BraidWord n} (hCyc : IsSingleCycle (wordPerm w))
    (hIso : OrientedAmbientIsotopic K (closedBraidKnotMap w)) :
    alexanderPolyKnot K = alexanderOfHOMFLY (homflyBraid w) := by
  rw [alexanderPolyKnot, homflyKnot_eq_homflyBraid hWD hCyc hIso]

lemma jonesEvalKnot_eq (hWD : HOMFLYIsotopyInvariance) {K : Circle → S3} {n : ℕ}
    {w : BraidWord n} (hCyc : IsSingleCycle (wordPerm w))
    (hIso : OrientedAmbientIsotopic K (closedBraidKnotMap w)) (z : ℂ) :
    jonesEvalKnot K z = laurentEvalC (jonesOfHOMFLY (homflyBraid w)) z := by
  rw [jonesEvalKnot, homflyKnot_eq_homflyBraid hWD hCyc hIso]

/-- Number of cycles (including fixed points) of a permutation on `Fin n`. -/
noncomputable def cycleCount {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  Fintype.card (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) (Fin n)))

private lemma orbitRel_iff_zpow {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Fin n) :
    (MulAction.orbitRel (Subgroup.zpowers σ) (Fin n)) x y ↔ ∃ k : ℤ, (σ ^ k) y = x := by
  simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, Subtype.exists,
    Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨g, ⟨k, rfl⟩, rfl⟩; exact ⟨k, rfl⟩
  · rintro ⟨k, rfl⟩; exact ⟨σ ^ k, ⟨k, rfl⟩, rfl⟩

private lemma orbitRel_iff_npow {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Fin n) :
    (MulAction.orbitRel (Subgroup.zpowers σ) (Fin n)) x y ↔ ∃ k : ℕ, (σ ^ k) x = y := by
  rw [orbitRel_iff_zpow]
  have hord : 0 < orderOf σ := orderOf_pos σ
  constructor
  · rintro ⟨k, rfl⟩
    let d : ℕ := orderOf σ
    let r : ℕ := ((-k) % (d : ℤ)).toNat
    refine ⟨r, ?_⟩
    have hmod : (r : ℤ) ≡ -k [ZMOD (d : ℤ)] := by
      have hnn : 0 ≤ (-k) % (d : ℤ) := Int.emod_nonneg _ (by omega)
      rw [Int.toNat_of_nonneg hnn]
      exact Int.mod_modEq (-k) d
    have hpow : (σ ^ (r : ℤ)) = σ ^ (-k) := by
      rcases Int.modEq_iff_dvd.mp hmod with ⟨q, hq⟩
      have heq : (r : ℤ) = -k + -((d : ℤ) * q) := by linarith
      have hdq : σ ^ (-((d : ℤ) * q)) = 1 := by
        rw [zpow_neg, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow, inv_one]
      rw [heq, zpow_add, hdq, mul_one]
    have : ((σ ^ r : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n)) = σ ^ (-k) := by
      simpa [zpow_natCast] using hpow
    rw [this, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.coe_one, id_eq]
  · rintro ⟨k, rfl⟩
    exact ⟨-(k : ℤ), by rw [zpow_neg, zpow_natCast, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.coe_one, id_eq]⟩

lemma cycleCount_one (n : ℕ) : cycleCount (1 : Equiv.Perm (Fin n)) = n := by
  unfold cycleCount
  let e : Quotient (MulAction.orbitRel (Subgroup.zpowers (1 : Equiv.Perm (Fin n))) (Fin n)) ≃ Fin n :=
    { toFun := Quotient.lift id fun a b h => by
        rcases (orbitRel_iff_npow 1 a b).mp h with ⟨k, hk⟩; simpa using hk
      invFun := Quotient.mk _
      left_inv := fun q => Quotient.inductionOn q fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_fin]

lemma cycleCount_conj {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    cycleCount (τ * σ * τ⁻¹) = cycleCount σ := by
  unfold cycleCount
  let e : Quotient (MulAction.orbitRel (Subgroup.zpowers σ) (Fin n)) ≃
      Quotient (MulAction.orbitRel (Subgroup.zpowers (τ * σ * τ⁻¹)) (Fin n)) :=
    { toFun := Quotient.lift (fun x => Quotient.mk _ (τ x)) fun a b h => by
        apply Quotient.sound
        rcases (orbitRel_iff_npow σ a b).mp h with ⟨k, rfl⟩
        change (MulAction.orbitRel (Subgroup.zpowers (τ * σ * τ⁻¹)) (Fin n)) _ _
        rw [orbitRel_iff_npow]
        refine ⟨k, ?_⟩
        rw [conj_pow]; simp [Equiv.Perm.mul_apply]
      invFun := Quotient.lift (fun x => Quotient.mk _ (τ⁻¹ x)) fun a b h => by
        apply Quotient.sound
        rcases (orbitRel_iff_npow (τ * σ * τ⁻¹) a b).mp h with ⟨k, rfl⟩
        change (MulAction.orbitRel (Subgroup.zpowers σ) (Fin n)) _ _
        rw [orbitRel_iff_npow]
        refine ⟨k, ?_⟩
        rw [conj_pow]; simp [Equiv.Perm.mul_apply]
      left_inv := fun q => Quotient.inductionOn q fun x => by simp
      right_inv := fun q => Quotient.inductionOn q fun x => by simp }
  exact (Fintype.card_congr e).symm

lemma cycleCount_le {n : ℕ} (σ : Equiv.Perm (Fin n)) : cycleCount σ ≤ n := by
  unfold cycleCount
  simpa [Fintype.card_fin] using Fintype.card_le_of_surjective
    (Quotient.mk (MulAction.orbitRel (Subgroup.zpowers σ) (Fin n))) Quotient.mk_surjective

lemma cycleCount_pos {n : ℕ} (hn : 1 ≤ n) (σ : Equiv.Perm (Fin n)) : 1 ≤ cycleCount σ := by
  unfold cycleCount
  haveI : Nonempty (Quotient (MulAction.orbitRel (Subgroup.zpowers σ) (Fin n))) :=
    ⟨Quotient.mk _ ⟨0, by omega⟩⟩
  exact Fintype.card_pos

lemma cycleCount_singleCycle {n : ℕ} (hn : 1 ≤ n) {σ : Equiv.Perm (Fin n)} (h : IsSingleCycle σ) :
    cycleCount σ = 1 := by
  unfold cycleCount
  refine Fintype.card_eq_one_iff.mpr ⟨Quotient.mk _ ⟨0, by omega⟩, fun q =>
    Quotient.inductionOn q fun a => Quotient.sound ((orbitRel_iff_zpow σ a ⟨0, by omega⟩).mpr (h.2 ⟨0, by omega⟩ a))⟩

private lemma orbitRel_mul_swap_of_not_rel {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : Fin n)
    (hdiff : ¬ (MulAction.orbitRel (Subgroup.zpowers σ) (Fin n)) a b) :
    let σ' := σ * Equiv.swap a b
    ∀ x y : Fin n,
      (MulAction.orbitRel (Subgroup.zpowers σ') (Fin n)) x y ↔
        (MulAction.orbitRel (Subgroup.zpowers σ) (Fin n)) x y ∨
        ((MulAction.orbitRel (Subgroup.zpowers σ) (Fin n)) x a ∧
         (MulAction.orbitRel (Subgroup.zpowers σ) (Fin n)) y b) ∨
        ((MulAction.orbitRel (Subgroup.zpowers σ) (Fin n)) x b ∧
         (MulAction.orbitRel (Subgroup.zpowers σ) (Fin n)) y a) := by
  intro σ'
  let R := MulAction.orbitRel (Subgroup.zpowers σ) (Fin n)
  let R' := MulAction.orbitRel (Subgroup.zpowers σ') (Fin n)
  have hne : a ≠ b := fun h => hdiff (h ▸ R.refl a)
  -- orbit of u under σ avoiding {a, b} agrees with σ'
  have hstep_ne : ∀ z : Fin n, z ≠ a → z ≠ b → σ' z = σ z := fun z hza hzb => by
    simp [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hza hzb]
  -- For any u in the orbit of a, (σ'^k) u reaches b (and all of orbit a ∪ orbit b)
  have hreach_from_a : ∀ z : Fin n, R a z → R' a z := by
    intro z hz
    rcases (orbitRel_iff_npow σ a z).mp hz with ⟨k, rfl⟩
    have hex : ∃ m : ℕ, (σ ^ m) a = (σ ^ k) a := ⟨k, rfl⟩
    let m := Nat.find hex
    have hm : (σ ^ m) a = (σ ^ k) a := Nat.find_spec hex
    rw [← hm]
    -- For every u: R a u gives R' b u, R b u gives R' a u, and R' a b holds
    have hstep_b_to_sa : R' b (σ a) := by
      rw [orbitRel_iff_npow]; refine ⟨1, ?_⟩
      simp [σ', Equiv.Perm.mul_apply]
    have hstep_a_to_sb : R' a (σ b) := by
      rw [orbitRel_iff_npow]; refine ⟨1, ?_⟩
      simp [σ', Equiv.Perm.mul_apply]
    -- For any u with R a u: write u = (σ ^ (j + 1)) a for some j < orderOf σ (since (σ ^ orderOf σ) a = a)
    have hpos_ord : 0 < orderOf σ := orderOf_pos σ
    have hstep_a : ∀ j : ℕ, (∀ i : ℕ, i < j → (σ ^ (i + 1)) a ≠ a) → R' (σ a) ((σ ^ (j + 1)) a) := by
      intro j
      induction j with
      | zero => intro _; exact R'.refl _
      | succ j ih =>
        intro havoid
        have hprev := ih fun i hi => havoid i (Nat.lt_succ_of_lt hi)
        have hnea : (σ ^ (j + 1)) a ≠ a := havoid j (Nat.lt_succ_self j)
        have hneb : (σ ^ (j + 1)) a ≠ b := fun h => hdiff ((orbitRel_iff_npow σ a b).mpr ⟨j + 1, h⟩)
        have h1 : σ' ((σ ^ (j + 1)) a) = (σ ^ (j + 2)) a := by
          rw [hstep_ne _ hnea hneb, ← Equiv.Perm.mul_apply, ← pow_succ']
        exact R'.trans hprev ((orbitRel_iff_npow σ' _ _).mpr ⟨1, by rw [pow_one]; exact h1⟩)
    -- Let d = least positive integer with (σ ^ d) a = a
    have hex_d : ∃ d : ℕ, 0 < d ∧ (σ ^ d) a = a := ⟨orderOf σ, hpos_ord, by rw [pow_orderOf_eq_one]; rfl⟩
    let d := Nat.find hex_d
    have hd_pos : 0 < d := (Nat.find_spec hex_d).1
    have hd_eq : (σ ^ d) a = a := (Nat.find_spec hex_d).2
    have hd_min : ∀ i : ℕ, i < d - 1 → (σ ^ (i + 1)) a ≠ a := fun i hi h =>
      Nat.find_min hex_d (by omega : i + 1 < d) ⟨by omega, h⟩
    have hba : R' b a := by
      have h1 := hstep_a (d - 1) hd_min
      rw [Nat.sub_add_cancel hd_pos, hd_eq] at h1
      exact R'.trans hstep_b_to_sa h1
    have h_all_a : ∀ r : ℕ, r < d → R' a ((σ ^ r) a) := by
      intro r hr
      cases r with
      | zero => exact R'.refl a
      | succ j =>
        exact R'.trans (R'.symm hba) (R'.trans hstep_b_to_sa (hstep_a j fun i hi => hd_min i (by omega)))
    -- Reduce m mod d
    have hmod : (σ ^ m) a = (σ ^ (m % d)) a := by
      have hdiv : ∀ q r : ℕ, (σ ^ (d * q + r)) a = (σ ^ r) a := by
        intro q r
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, add_assoc, add_comm d r, ← add_assoc, pow_add, Equiv.Perm.mul_apply,
            hd_eq, ih]
      conv_lhs => rw [← Nat.div_add_mod m d, hdiv]
    rw [hmod]
    exact h_all_a (m % d) (Nat.mod_lt m hd_pos)
  have hreach_from_b : ∀ z : Fin n, R b z → R' b z := by
    -- Symmetrically, note σ' = σ * swap b a and ¬ R b a.
    intro z hz
    have hpos_ord : 0 < orderOf σ := orderOf_pos σ
    have hstep_a_to_sb : R' a (σ b) := (orbitRel_iff_npow σ' _ _).mpr ⟨1, by simp [σ', Equiv.Perm.mul_apply]⟩
    have hstep_b : ∀ j : ℕ, (∀ i : ℕ, i < j → (σ ^ (i + 1)) b ≠ b) → R' (σ b) ((σ ^ (j + 1)) b) := by
      intro j
      induction j with
      | zero => intro _; exact R'.refl _
      | succ j ih =>
        intro havoid
        have hprev := ih fun i hi => havoid i (Nat.lt_succ_of_lt hi)
        have hneb : (σ ^ (j + 1)) b ≠ b := havoid j (Nat.lt_succ_self j)
        have hnea : (σ ^ (j + 1)) b ≠ a := fun h => hdiff (R.symm ((orbitRel_iff_npow σ b a).mpr ⟨j + 1, h⟩))
        have h1 : σ' ((σ ^ (j + 1)) b) = (σ ^ (j + 2)) b := by
          rw [hstep_ne _ hnea hneb, ← Equiv.Perm.mul_apply, ← pow_succ']
        exact R'.trans hprev ((orbitRel_iff_npow σ' _ _).mpr ⟨1, by rw [pow_one]; exact h1⟩)
    have hex_d : ∃ d : ℕ, 0 < d ∧ (σ ^ d) b = b := ⟨orderOf σ, hpos_ord, by rw [pow_orderOf_eq_one]; rfl⟩
    let d := Nat.find hex_d
    have hd_pos : 0 < d := (Nat.find_spec hex_d).1
    have hd_eq : (σ ^ d) b = b := (Nat.find_spec hex_d).2
    have hd_min : ∀ i : ℕ, i < d - 1 → (σ ^ (i + 1)) b ≠ b := fun i hi h =>
      Nat.find_min hex_d (by omega : i + 1 < d) ⟨by omega, h⟩
    have hab' : R' a b := by
      have h1 := hstep_b (d - 1) hd_min
      rw [Nat.sub_add_cancel hd_pos, hd_eq] at h1
      exact R'.trans hstep_a_to_sb h1
    rcases (orbitRel_iff_npow σ b z).mp hz with ⟨k, rfl⟩
    have hmod : (σ ^ k) b = (σ ^ (k % d)) b := by
      have hdiv : ∀ q r : ℕ, (σ ^ (d * q + r)) b = (σ ^ r) b := by
        intro q r
        induction q with
        | zero => simp
        | succ q ih =>
          rw [Nat.mul_succ, add_assoc, add_comm d r, ← add_assoc, pow_add, Equiv.Perm.mul_apply,
            hd_eq, ih]
      conv_lhs => rw [← Nat.div_add_mod k d, hdiv]
    rw [hmod]
    cases hrem : k % d with
    | zero => exact R'.refl b
    | succ j =>
      have hj : j < d - 1 := by have := Nat.mod_lt k hd_pos; omega
      exact R'.trans (R'.symm hab') (R'.trans hstep_a_to_sb (hstep_b j fun i hi => hd_min i (by omega)))
  have hab_rel' : R' a b := by
    have hstep_a_to_sb : R' a (σ b) := (orbitRel_iff_npow σ' _ _).mpr ⟨1, by simp [σ', Equiv.Perm.mul_apply]⟩
    exact R'.trans hstep_a_to_sb (R'.symm (hreach_from_b (σ b) ((orbitRel_iff_npow σ b (σ b)).mpr ⟨1, by simp⟩)))
  -- Show any step of σ' preserves the RHS equivalence relation
  let Q : Fin n → Fin n → Prop := fun x y => R x y ∨ (R x a ∧ R y b) ∨ (R x b ∧ R y a)
  have hQ_step : ∀ z : Fin n, Q z (σ' z) := by
    intro z
    by_cases hza : z = a
    · rw [hza]; right; left
      exact ⟨R.refl a, by simpa [σ', Equiv.Perm.mul_apply] using R.symm ((orbitRel_iff_npow σ b (σ b)).mpr ⟨1, by simp⟩)⟩
    · by_cases hzb : z = b
      · rw [hzb]; right; right
        exact ⟨R.refl b, by simpa [σ', Equiv.Perm.mul_apply] using R.symm ((orbitRel_iff_npow σ a (σ a)).mpr ⟨1, by simp⟩)⟩
      · left; rw [hstep_ne z hza hzb]; exact (orbitRel_iff_npow σ z (σ z)).mpr ⟨1, by simp⟩
  have hQ_trans : ∀ x y z : Fin n, Q x y → Q y z → Q x z := by
    intro x y z h1 h2
    rcases h1 with h1 | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
    · rcases h2 with h2 | ⟨hya, hzb⟩ | ⟨hyb, hza⟩
      · exact Or.inl (R.trans h1 h2)
      · exact Or.inr (Or.inl ⟨R.trans h1 hya, hzb⟩)
      · exact Or.inr (Or.inr ⟨R.trans h1 hyb, hza⟩)
    · rcases h2 with h2 | ⟨hya, hzb⟩ | ⟨hyb, hza⟩
      · exact Or.inr (Or.inl ⟨hxa, R.trans (R.symm h2) hyb⟩)
      · exact absurd (R.trans (R.symm hya) hyb) hdiff
      · exact Or.inl (R.trans hxa (R.symm hza))
    · rcases h2 with h2 | ⟨hya, hzb⟩ | ⟨hyb, hza⟩
      · exact Or.inr (Or.inr ⟨hxb, R.trans (R.symm h2) hya⟩)
      · exact Or.inl (R.trans hxb (R.symm hzb))
      · exact absurd (R.trans (R.symm hya) hyb) hdiff
  intro x y
  constructor
  · intro hxy
    rcases (orbitRel_iff_npow σ' x y).mp hxy with ⟨k, rfl⟩
    clear hxy
    induction k with
    | zero => exact Or.inl (R.refl x)
    | succ k ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hQ_trans _ _ _ ih (hQ_step _)
  · intro hQ
    have hR_to_R' : ∀ u v : Fin n, R u v → R' u v := by
      intro u v huv
      by_cases hua : R a u
      · exact R'.trans (R'.symm (hreach_from_a u hua)) (hreach_from_a v (R.trans hua huv))
      · by_cases hub : R b u
        · exact R'.trans (R'.symm (hreach_from_b u hub)) (hreach_from_b v (R.trans hub huv))
        · rcases (orbitRel_iff_npow σ u v).mp huv with ⟨k, rfl⟩
          clear huv
          rw [orbitRel_iff_npow]
          refine ⟨k, ?_⟩
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih]
            apply hstep_ne
            · intro h; exact hua (R.symm (h ▸ (orbitRel_iff_npow σ u _).mpr ⟨k, rfl⟩))
            · intro h; exact hub (R.symm (h ▸ (orbitRel_iff_npow σ u _).mpr ⟨k, rfl⟩))
    rcases hQ with h | ⟨hxa, hyb⟩ | ⟨hxb, hya⟩
    · exact hR_to_R' x y h
    · exact R'.trans (hR_to_R' x a hxa) (R'.trans hab_rel' (R'.symm (hR_to_R' y b hyb)))
    · exact R'.trans (hR_to_R' x b hxb) (R'.trans (R'.symm hab_rel') (R'.symm (hR_to_R' y a hya)))

private lemma cycleCount_mul_swap_of_not_rel {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : Fin n)
    (hdiff : ¬ (MulAction.orbitRel (Subgroup.zpowers σ) (Fin n)) a b) :
    cycleCount (σ * Equiv.swap a b) + 1 = cycleCount σ := by
  let R := MulAction.orbitRel (Subgroup.zpowers σ) (Fin n)
  let σ' := σ * Equiv.swap a b
  let R' := MulAction.orbitRel (Subgroup.zpowers σ') (Fin n)
  let qa : Quotient R := Quotient.mk R a
  let qb : Quotient R := Quotient.mk R b
  have hqne : qa ≠ qb := fun h => hdiff (Quotient.exact h)
  let f : Quotient R → Quotient R' :=
    Quotient.lift (Quotient.mk R') fun x y hxy =>
      Quotient.sound ((orbitRel_mul_swap_of_not_rel σ a b hdiff x y).mpr (Or.inl hxy))
  -- Restrict f to {q : Quotient R // q ≠ qb} and show it's a bijection onto Quotient R'.
  let g : {q : Quotient R // q ≠ qb} → Quotient R' := fun q => f q.1
  have hbij : Function.Bijective g := by
    constructor
    · rintro ⟨q₁, h1⟩ ⟨q₂, h2⟩ heq
      apply Subtype.ext
      refine Quotient.inductionOn₂ q₁ q₂ (fun x y h1 h2 heq => ?_) h1 h2 heq
      have hrel := (orbitRel_mul_swap_of_not_rel σ a b hdiff x y).mp (Quotient.exact heq)
      rcases hrel with h | ⟨_, hyb⟩ | ⟨hxb, _⟩
      · exact Quotient.sound h
      · exact absurd (Quotient.sound hyb) h2
      · exact absurd (Quotient.sound hxb) h1
    · intro q'
      refine Quotient.inductionOn q' fun x => ?_
      by_cases hxb : R x b
      · refine ⟨⟨qa, hqne⟩, ?_⟩
        exact Quotient.sound ((orbitRel_mul_swap_of_not_rel σ a b hdiff a x).mpr
          (Or.inr (Or.inl ⟨R.refl a, hxb⟩)))
      · refine ⟨⟨Quotient.mk R x, fun h => hxb (Quotient.exact h)⟩, rfl⟩
  have hcard1 : Fintype.card {q : Quotient R // q ≠ qb} = Fintype.card (Quotient R') :=
    Fintype.card_of_bijective hbij
  have hcard2 : Fintype.card {q : Quotient R // q ≠ qb} + 1 = Fintype.card (Quotient R) := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have hpos : 1 ≤ Fintype.card (Quotient R) := Fintype.card_pos_iff.mpr ⟨qa⟩
    omega
  change Fintype.card (Quotient R') + 1 = Fintype.card (Quotient R)
  omega

lemma cycleCount_mul_swap {n : ℕ} (σ : Equiv.Perm (Fin n)) (a b : Fin n) (hab : a ≠ b) :
    cycleCount (σ * Equiv.swap a b) = cycleCount σ + 1 ∨
      cycleCount (σ * Equiv.swap a b) + 1 = cycleCount σ := by
  let R := MulAction.orbitRel (Subgroup.zpowers σ) (Fin n)
  by_cases hrel : R a b
  · left
    let σ' := σ * Equiv.swap a b
    -- Show a and b are in different σ'-orbits.
    have hdiff' : ¬ (MulAction.orbitRel (Subgroup.zpowers σ') (Fin n)) a b := by
      rcases (orbitRel_iff_npow σ a b).mp hrel with ⟨k₀, hk₀⟩
      have hex : ∃ k : ℕ, 1 ≤ k ∧ (σ ^ k) a = b := by
        cases k₀ with
        | zero => exact absurd hk₀ hab
        | succ m => exact ⟨m + 1, Nat.succ_pos _, hk₀⟩
      let k := Nat.find hex
      have hk1 : 1 ≤ k := (Nat.find_spec hex).1
      have hkeq : (σ ^ k) a = b := (Nat.find_spec hex).2
      let S : Set (Fin n) := {x | ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ (σ ^ j) a = x}
      have hbS : b ∈ S := ⟨k, hk1, le_rfl, hkeq⟩
      have haS : a ∉ S := by
        rintro ⟨j, hj1, hjk, hja⟩
        by_cases hjeq : j = k
        · subst hjeq; exact hab (hja.symm.trans hkeq)
        · have hlt : k - j < k := by omega
          have hge1 : 1 ≤ k - j := by omega
          have hpow : (σ ^ (k - j)) a = b := by
            have := congrArg (σ ^ (k - j)) hja
            rw [← Equiv.Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hjk, hkeq] at this
            exact this.symm
          exact Nat.find_min hex hlt ⟨hge1, hpow⟩
      have hSinv : ∀ x ∈ S, σ' x ∈ S := by
        rintro x ⟨j, hj1, hjk, rfl⟩
        have hnea : (σ ^ j) a ≠ a := fun h => haS ⟨j, hj1, hjk, h⟩
        by_cases hjeq : j = k
        · subst hjeq
          refine ⟨1, le_rfl, hk1, ?_⟩
          simp [σ', hkeq, Equiv.Perm.mul_apply]
        · have hneb : (σ ^ j) a ≠ b := fun h => Nat.find_min hex (by omega : j < k) ⟨hj1, h⟩
          refine ⟨j + 1, by omega, by omega, ?_⟩
          simp [σ', Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hnea hneb, pow_succ']
      -- Since S is finite and σ' is injective on S, σ' '' S = S, so σ'⁻¹ also preserves S;
      -- if R' a b then ∃ m, (σ'^m) b = a, contradicting (σ'^m) b ∈ S.
      intro hrel'
      let R' := MulAction.orbitRel (Subgroup.zpowers σ') (Fin n)
      rcases (orbitRel_iff_npow σ' b a).mp (R'.symm hrel') with ⟨m, hm⟩
      have hmem : ∀ r : ℕ, (σ' ^ r) b ∈ S := by
        intro r
        induction r with
        | zero => exact hbS
        | succ r ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact hSinv _ ih
      have hma := hmem m
      rw [hm] at hma
      exact haS hma
    have h1 := cycleCount_mul_swap_of_not_rel σ' a b hdiff'
    have hmul : σ' * Equiv.swap a b = σ := by simp [σ', mul_assoc]
    rw [hmul] at h1
    change cycleCount σ' = cycleCount σ + 1
    omega
  · right
    exact cycleCount_mul_swap_of_not_rel σ a b hrel

lemma cycleCount_dist_triangle {n : ℕ} (σ ρ : Equiv.Perm (Fin n)) :
    (cycleCount σ : ℤ) + (cycleCount (σ⁻¹ * ρ) : ℤ) ≤ (n : ℤ) + (cycleCount ρ : ℤ) ∧
    ((cycleCount σ : ℤ) + (cycleCount (σ⁻¹ * ρ) : ℤ) - (n : ℤ) - (cycleCount ρ : ℤ)) % 2 = 0 := by
  -- Induction on d = n - cycleCount τ for τ = σ⁻¹ * ρ
  suffices h : ∀ (d : ℕ) (σ τ : Equiv.Perm (Fin n)), n - cycleCount τ = d →
      (cycleCount σ : ℤ) + (cycleCount τ : ℤ) ≤ (n : ℤ) + (cycleCount (σ * τ) : ℤ) ∧
      ((cycleCount σ : ℤ) + (cycleCount τ : ℤ) - (n : ℤ) - (cycleCount (σ * τ) : ℤ)) % 2 = 0 by
    simpa [mul_inv_cancel_left] using h (n - cycleCount (σ⁻¹ * ρ)) σ (σ⁻¹ * ρ) rfl
  intro d
  induction d with
  | zero =>
    intro σ τ hτ
    have hle := cycleCount_le τ
    have heq : cycleCount τ = n := by omega
    -- τ has n orbits on Fin n, so τ = 1
    have hτ1 : τ = 1 := by
      ext x
      simp only [Equiv.Perm.coe_one, id_eq]
      by_contra hne
      have hle' : cycleCount τ < n := by
        let R := MulAction.orbitRel (Subgroup.zpowers τ) (Fin n)
        have hq : Quotient.mk R x = Quotient.mk R (τ x) :=
          Quotient.sound ((orbitRel_iff_npow τ x (τ x)).mpr ⟨1, by simp⟩)
        have hinj : ¬ Function.Injective (Quotient.mk R) := fun hi => hne (congrArg Fin.val (hi hq).symm)
        have hlt := Fintype.card_lt_of_surjective_not_injective (Quotient.mk R) Quotient.mk_surjective hinj
        simpa [cycleCount, Fintype.card_fin] using hlt
      omega
    rw [hτ1, mul_one, cycleCount_one]
    exact ⟨by omega, by omega⟩
  | succ d ih =>
    intro σ τ hτ
    have hle := cycleCount_le τ
    have hne1 : τ ≠ 1 := by
      intro h; rw [h, cycleCount_one] at hτ; omega
    obtain ⟨a, ha⟩ : ∃ a : Fin n, τ a ≠ a := by
      by_contra h; push Not at h; exact hne1 (Equiv.ext h)
    let t := Equiv.swap a (τ a)
    let τ' := τ * t
    have hfix : τ' (τ a) = τ a := by simp [τ', t, Equiv.Perm.mul_apply]
    have hfixm : ∀ m : ℕ, (τ' ^ m) (τ a) = τ a := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => rw [pow_succ', Equiv.Perm.mul_apply, ihm, hfix]
    have hdiff' : ¬ (MulAction.orbitRel (Subgroup.zpowers τ') (Fin n)) (τ a) a := by
      intro h
      rcases (orbitRel_iff_npow τ' (τ a) a).mp h with ⟨m, hm⟩
      rw [hfixm m] at hm
      exact ha hm
    have hcc' : cycleCount τ + 1 = cycleCount τ' := by
      have h1 := cycleCount_mul_swap_of_not_rel τ' (τ a) a hdiff'
      have hmul : τ' * Equiv.swap (τ a) a = τ := by
        rw [Equiv.swap_comm]; simp [τ', t, mul_assoc]
      rwa [hmul] at h1
    have hstep := ih (σ * t) (t * τ) (by
      have hconj : t * τ = t * (τ * t) * t⁻¹ := by simp [t, mul_assoc]
      have hle' := cycleCount_le τ'
      rw [hconj, cycleCount_conj]; change n - cycleCount τ' = d; omega)
    have hmul : (σ * t) * (t * τ) = σ * τ := by simp [t, mul_assoc]
    rw [hmul] at hstep
    have hcc_t : cycleCount (t * τ) = cycleCount τ + 1 := by
      have hconj : t * τ = t * τ' * t⁻¹ := by simp [τ', t, mul_assoc]
      rw [hconj, cycleCount_conj, ← hcc']
    rw [hcc_t] at hstep
    rcases cycleCount_mul_swap σ a (τ a) ha.symm with hσ | hσ
    · rw [hσ] at hstep
      exact ⟨by omega, by omega⟩
    · have hcc_pos : 1 ≤ cycleCount σ := cycleCount_pos (by have := a.isLt; omega) σ
      have hσ' : (cycleCount (σ * t) : ℤ) + 1 = (cycleCount σ : ℤ) := by exact_mod_cast hσ
      exact ⟨by omega, by omega⟩

private lemma cycleCount_decomposeFin'Symm_zero {n : ℕ} (σ : Equiv.Perm (Fin (n + 1))) :
    cycleCount (Equiv.Perm.decomposeFin'Symm 0 σ) = cycleCount σ + 1 := by
  let π := Equiv.Perm.decomposeFin'Symm 0 σ
  let R := MulAction.orbitRel (Subgroup.zpowers σ) (Fin (n + 1))
  let Rπ := MulAction.orbitRel (Subgroup.zpowers π) (Fin (n + 2))
  have hπ0 : π 0 = 0 := Equiv.Perm.decomposeFin'Symm_zero 0 σ
  have hπs : ∀ j : Fin (n + 1), π j.succ = (σ j).succ := fun j => by
    simp [π, Equiv.Perm.decomposeFin'Symm_succ, Fin.succAbove_zero]
  have hπs_pow : ∀ (k : ℕ) (j : Fin (n + 1)), (π ^ k) j.succ = ((σ ^ k) j).succ := by
    intro k
    induction k with
    | zero => intro j; rfl
    | succ k ih => intro j; rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ih, hπs]
  have hπ0_pow : ∀ k : ℕ, (π ^ k) 0 = 0 := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hπ0]
  let e : Option (Quotient R) ≃ Quotient Rπ :=
    { toFun := fun o => match o with
        | none => Quotient.mk Rπ 0
        | some q => Quotient.lift (fun j : Fin (n + 1) => Quotient.mk Rπ j.succ) (fun a b h => by
            apply Quotient.sound
            rcases (orbitRel_iff_npow σ a b).mp h with ⟨k, rfl⟩
            exact (orbitRel_iff_npow π _ _).mpr ⟨k, hπs_pow k a⟩) q
      invFun := Quotient.lift (fun x : Fin (n + 2) =>
          Fin.cases none (fun j => some (Quotient.mk R j)) x) (fun x y h => by
          rcases (orbitRel_iff_npow π x y).mp h with ⟨k, rfl⟩
          induction x using Fin.cases with
          | zero => simp [hπ0_pow]
          | succ j =>
            rw [hπs_pow]
            simp only [Fin.cases_succ, Option.some.injEq]
            exact Quotient.sound ((orbitRel_iff_npow σ j _).mpr ⟨k, rfl⟩))
      left_inv := fun o => by cases o with
        | none => rfl
        | some q => refine Quotient.inductionOn q fun j => rfl
      right_inv := fun q => Quotient.inductionOn q fun x => by
        induction x using Fin.cases <;> rfl }
  unfold cycleCount
  rw [← Fintype.card_congr e, Fintype.card_option]

private lemma wordPerm_descGens_apply (n : ℕ) (m : ℕ) (hm : m ≤ n) (j : Fin (n + 1)) :
    wordPerm (descGens n m hm) j =
      if j.val = 0 then ⟨m, by omega⟩
      else if j.val ≤ m then ⟨j.val - 1, by omega⟩
      else j := by
  induction m generalizing j with
  | zero =>
    simp only [descGens, wordPerm, List.map_nil, List.prod_nil, Equiv.Perm.coe_one, id_eq]
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceIte]; exact Fin.ext h0
    · have hgt : ¬ j.val ≤ 0 := by omega
      simp [h0, hgt]
  | succ m ih =>
    have hm' : m ≤ n := by omega
    have hcons : wordPerm (descGens n (m + 1) hm) =
        Equiv.swap ⟨m, by omega⟩ ⟨m + 1, by omega⟩ * wordPerm (descGens n m hm') := by
      simp [descGens, wordPerm, adjSwap]
    rw [hcons, Equiv.Perm.mul_apply, ih hm' j]
    by_cases h0 : j.val = 0
    · simp only [h0, ↓reduceIte, Equiv.swap_apply_left]
    · by_cases hle : j.val ≤ m
      · have hle' : j.val ≤ m + 1 := by omega
        simp only [h0, hle, hle', ↓reduceIte]
        have hne1 : (⟨j.val - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨m, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        have hne2 : (⟨j.val - 1, by omega⟩ : Fin (n + 1)) ≠ ⟨m + 1, by omega⟩ := by
          intro h; have := congrArg Fin.val h; dsimp at this; omega
        rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      · by_cases heq : j.val = m + 1
        · have hle' : j.val ≤ m + 1 := by omega
          have hj : j = ⟨m + 1, by omega⟩ := Fin.ext heq
          simp only [h0, hle, hle', ↓reduceIte, hj, Equiv.swap_apply_right]
          exact Fin.ext (by simp)
        · have hle' : ¬ j.val ≤ m + 1 := by omega
          simp only [h0, hle, hle', ↓reduceIte]
          have hne1 : j ≠ ⟨m, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          have hne2 : j ≠ ⟨m + 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]

private lemma cycleCount_decomposeFin'Symm_succ {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (m : ℕ) (hm : m ≤ n) :
    cycleCount (σ * wordPerm (descGens n m hm)) =
      cycleCount (Equiv.Perm.decomposeFin'Symm ⟨m + 1, by omega⟩ σ) := by
  let i : Fin (n + 2) := ⟨m + 1, by omega⟩
  let π := Equiv.Perm.decomposeFin'Symm i σ
  let τ := σ * wordPerm (descGens n m hm)
  let ι : Fin (n + 1) → Fin (n + 2) := i.succAbove
  have hι0 : ι 0 = 0 := Fin.succAbove_of_castSucc_lt i 0 (by simp [i, Fin.lt_def])
  have hπ_zero : π 0 = i := Equiv.Perm.decomposeFin'Symm_zero i σ
  have hπ_i : π i = ι (τ 0) := by
    have hi_eq : i = (⟨m, by omega⟩ : Fin (n + 1)).succ := Fin.ext rfl
    conv_lhs => rw [hi_eq]
    rw [Equiv.Perm.decomposeFin'Symm_succ]
    congr 1
    simp [τ, Equiv.Perm.mul_apply, wordPerm_descGens_apply]
  have hπ_ι : ∀ j : Fin (n + 1), j ≠ 0 → π (ι j) = ι (τ j) := by
    intro j hj
    have hj0 : j.val ≠ 0 := fun h => hj (Fin.ext h)
    by_cases hle : j.val ≤ m
    · have hlt : j.castSucc < i := by simp [i, Fin.lt_def]; omega
      dsimp only [ι]
      rw [Fin.succAbove_of_castSucc_lt i j hlt]
      have hcast : j.castSucc = (⟨j.val - 1, by omega⟩ : Fin (n + 1)).succ := Fin.ext (by simp; omega)
      rw [hcast, Equiv.Perm.decomposeFin'Symm_succ]
      congr 1
      simp [τ, Equiv.Perm.mul_apply, wordPerm_descGens_apply, hj0, hle]
    · have hge : i ≤ j.castSucc := by simp [i, Fin.le_def]; omega
      dsimp only [ι]
      rw [Fin.succAbove_of_le_castSucc i j hge, Equiv.Perm.decomposeFin'Symm_succ]
      congr 1
      simp [τ, Equiv.Perm.mul_apply, wordPerm_descGens_apply, hj0, hle]
  let Rτ := MulAction.orbitRel (Subgroup.zpowers τ) (Fin (n + 1))
  let Rπ := MulAction.orbitRel (Subgroup.zpowers π) (Fin (n + 2))
  have hstep_ι : ∀ j : Fin (n + 1), Rπ (ι j) (ι (τ j)) := by
    intro j
    by_cases hj : j = 0
    · subst hj
      rw [orbitRel_iff_npow]
      refine ⟨2, ?_⟩
      simp [pow_two, Equiv.Perm.mul_apply, hι0, hπ_zero, hπ_i]
    · exact (orbitRel_iff_npow π _ _).mpr ⟨1, by simpa using hπ_ι j hj⟩
  have hmap_wd : ∀ a b : Fin (n + 1), Rτ a b → Rπ (ι a) (ι b) := by
    intro a b h
    rcases (orbitRel_iff_npow τ a b).mp h with ⟨k, rfl⟩
    clear h
    induction k with
    | zero => exact Rπ.refl _
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact Rπ.trans ih (hstep_ι _)
  let toDom : Fin (n + 2) → Fin (n + 1) := fun y =>
    if hy : y = i then 0 else Classical.choose (Fin.exists_succAbove_eq hy)
  have htoDom_ι : ∀ j : Fin (n + 1), toDom (ι j) = j := fun j => by
    have hne : ι j ≠ i := Fin.succAbove_ne i j
    simp only [toDom, hne, ↓reduceDIte]
    exact Fin.succAbove_right_injective (Classical.choose_spec (Fin.exists_succAbove_eq hne))
  have hinv_step : ∀ x : Fin (n + 2), Rτ (toDom x) (toDom (π x)) := by
    intro x
    by_cases hxi : x = i
    · subst hxi
      have h1 : toDom i = 0 := by simp [toDom]
      have h2 : toDom (π i) = τ 0 := by rw [hπ_i, htoDom_ι]
      rw [h1, h2]
      exact (orbitRel_iff_npow τ 0 (τ 0)).mpr ⟨1, by simp⟩
    · rcases Fin.exists_succAbove_eq hxi with ⟨j, rfl⟩
      have h1 : toDom (ι j) = j := htoDom_ι j
      by_cases hj : j = 0
      · subst hj
        have h2 : toDom (π (ι 0)) = 0 := by simp [toDom, hι0, hπ_zero]
        rw [h1, h2]
      · have h2 : toDom (π (ι j)) = τ j := by rw [hπ_ι j hj, htoDom_ι]
        rw [h1, h2]
        exact (orbitRel_iff_npow τ j (τ j)).mpr ⟨1, by simp⟩
  have hinv_wd : ∀ x y : Fin (n + 2), Rπ x y → Rτ (toDom x) (toDom y) := by
    intro x y h
    rcases (orbitRel_iff_npow π x y).mp h with ⟨k, rfl⟩
    clear h
    induction k with
    | zero => exact Rτ.refl _
    | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply]; exact Rτ.trans ih (hinv_step _)
  let e : Quotient Rτ ≃ Quotient Rπ :=
    { toFun := Quotient.lift (fun j => Quotient.mk Rπ (ι j)) fun a b h => Quotient.sound (hmap_wd a b h)
      invFun := Quotient.lift (fun x => Quotient.mk Rτ (toDom x)) fun x y h => Quotient.sound (hinv_wd x y h)
      left_inv := fun q => Quotient.inductionOn q fun j => by
        simp only [Quotient.lift_mk, htoDom_ι]
      right_inv := fun q => Quotient.inductionOn q fun x => by
        by_cases hxi : x = i
        · subst hxi
          simp only [toDom, ↓reduceDIte, Quotient.lift_mk]
          apply Quotient.sound
          rw [hι0]
          exact (orbitRel_iff_npow π 0 i).mpr ⟨1, by simpa using hπ_zero⟩
        · rcases Fin.exists_succAbove_eq hxi with ⟨j, rfl⟩
          change Quotient.mk Rπ (ι (toDom (ι j))) = Quotient.mk Rπ (ι j)
          rw [htoDom_ι] }
  unfold cycleCount
  exact Fintype.card_congr e

private lemma wordPerm_cons {n : ℕ} (i : Fin (n - 1)) (b : Bool) (rest : BraidWord n) :
    wordPerm ((i, b) :: rest) = adjSwap i * wordPerm rest := by
  simp [wordPerm, adjSwap]

/-- Cayley-distance support invariant for `heckeWord`. -/
private lemma heckeWord_z_support {n : ℕ} (w : BraidWord n)
    (v : Equiv.Perm (Fin n) → HomflyRing) (ρ : Equiv.Perm (Fin n))
    (hv : ∀ τ k, (v τ).coeff k ≠ 0 →
      (n : ℤ) - (cycleCount (τ⁻¹ * ρ) : ℤ) ≤ k ∧
      (k - ((n : ℤ) - (cycleCount (τ⁻¹ * ρ) : ℤ))) % 2 = 0) :
    ∀ τ k, (heckeWord v w τ).coeff k ≠ 0 →
      (n : ℤ) - (cycleCount (τ⁻¹ * (ρ * wordPerm w)) : ℤ) ≤ k ∧
      (k - ((n : ℤ) - (cycleCount (τ⁻¹ * (ρ * wordPerm w)) : ℤ))) % 2 = 0 := by
  induction w generalizing v ρ with
  | nil => simpa [heckeWord, wordPerm] using hv
  | cons step rest ih =>
    rcases step with ⟨i, b⟩
    let a : Fin n := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
    let c : Fin n := ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
    let s : Equiv.Perm (Fin n) := Equiv.swap a c
    have hab : a ≠ c := fun h => by have := congrArg Fin.val h; dsimp [a, c] at this; omega
    have hstep : ∀ τ k, (heckeStep v (i, b) τ).coeff k ≠ 0 →
        (n : ℤ) - (cycleCount (τ⁻¹ * (ρ * s)) : ℤ) ≤ k ∧
        (k - ((n : ℤ) - (cycleCount (τ⁻¹ * (ρ * s)) : ℤ))) % 2 = 0 := by
      intro τ k hk
      have hconj : cycleCount ((τ * s)⁻¹ * ρ) = cycleCount (τ⁻¹ * (ρ * s)) := by
        have : (τ * s)⁻¹ * ρ = s⁻¹ * (τ⁻¹ * (ρ * s)) * s⁻¹⁻¹ := by
          simp [s, mul_assoc]
        rw [this, cycleCount_conj]
      have hswap := cycleCount_mul_swap (τ⁻¹ * ρ) a c hab
      have hassoc : τ⁻¹ * (ρ * s) = (τ⁻¹ * ρ) * Equiv.swap a c := by simp [s, mul_assoc]
      have hsplit : (v (τ * s)).coeff k ≠ 0 ∨ (LaurentPolynomial.T 1 * v τ).coeff k ≠ 0 := by
        by_contra hno
        push Not at hno
        apply hk
        cases b
        · simp only [heckeStep, Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]; exact by rw [show Equiv.swap ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ = s from rfl, hno.1, hno.2, sub_zero]
          · rw [sub_zero]; exact hno.1
        · simp only [heckeStep, ↓reduceIte]
          split_ifs
          · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]; exact by rw [show Equiv.swap ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ = s from rfl, hno.1, hno.2, add_zero]
          · rw [add_zero]; exact hno.1
      rcases hsplit with h1 | h2
      · have h := hv (τ * s) k h1
        rwa [hconj] at h
      · have h2' : (v τ).coeff (k - 1) ≠ 0 := by
          rwa [laurent_coeff_T_mul] at h2
        have h := hv τ (k - 1) h2'
        rw [hassoc]
        rcases hswap with hup | hdn
        · have hupZ : (cycleCount (τ⁻¹ * ρ * Equiv.swap a c) : ℤ) = (cycleCount (τ⁻¹ * ρ) : ℤ) + 1 := by
            exact_mod_cast hup
          exact ⟨by omega, by omega⟩
        · have hdnZ : (cycleCount (τ⁻¹ * ρ * Equiv.swap a c) : ℤ) + 1 = (cycleCount (τ⁻¹ * ρ) : ℤ) := by
            exact_mod_cast hdn
          exact ⟨by omega, by omega⟩
    have hrest := ih (heckeStep v (i, b)) (ρ * s) hstep
    simpa only [heckeWord, List.foldl_cons, wordPerm_cons, adjSwap, mul_assoc] using hrest

private lemma ocneanuTrace_z_support (n : ℕ) (hn : 1 ≤ n)
    (v : Equiv.Perm (Fin n) → HomflyRing) (c : ℤ)
    (hv : ∀ σ k, (v σ).coeff k ≠ 0 →
      ((cycleCount σ : ℤ) - 1) + c ≤ k ∧ (k - (((cycleCount σ : ℤ) - 1) + c)) % 2 = 0) :
    ∀ k, (ocneanuTrace n v).coeff k ≠ 0 → c ≤ k ∧ (k - c) % 2 = 0 := by
  induction n generalizing c with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      intro k hk
      have h := hv 1 k hk
      rw [cycleCount_one] at h
      simpa using h
    | succ m =>
      intro k hk
      simp only [ocneanuTrace, AddMonoidAlgebra.coeff_sum, Finsupp.finset_sum_apply] at hk
      obtain ⟨π, _, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
      set pair := Equiv.Perm.decomposeFin' π
      have hπeq : π = Equiv.Perm.decomposeFin'Symm pair.1 pair.2 := by
        have := Equiv.Perm.decomposeFin'.symm_apply_apply π
        exact this.symm
      have hconv : ∃ k₁ k₂ : ℤ, k₁ + k₂ = k ∧ (v π).coeff k₁ ≠ 0 ∧
          (if pair.1.val = 0 then
            (LaurentPolynomial.C (LaurentPolynomial.T (-1)) - LaurentPolynomial.C (LaurentPolynomial.T 1)) *
              LaurentPolynomial.T (-1) * ocneanuTrace (m + 1) (fun τ => if τ = pair.2 then 1 else 0)
          else
            let gw := descGens m (pair.1.val - 1) (Nat.sub_le_of_le_add (Nat.lt_succ_iff.mp pair.1.isLt))
            LaurentPolynomial.C (LaurentPolynomial.T (-1)) *
              ocneanuTrace (m + 1) (heckeWord (fun τ => if τ = pair.2 then 1 else 0) gw)).coeff k₂ ≠ 0 := by
        by_contra hno
        push Not at hno
        apply hπ
        rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
        refine Finset.sum_eq_zero fun m₁ hm₁ => ?_
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun m₂ _ => ?_
        by_cases hsum : m₁ + m₂ = k
        · simp only [hsum, ↓reduceIte]
          rw [hno m₁ m₂ hsum (Finsupp.mem_support_iff.mp hm₁), mul_zero]
        · simp [hsum]
      rcases hconv with ⟨k₁, k₂, rfl, hk₁, hk₂⟩
      have hvπ := hv π k₁ hk₁
      by_cases hp0 : pair.1.val = 0
      · simp only [hp0, ↓reduceIte] at hk₂
        have hp0' : pair.1 = 0 := Fin.ext hp0
        have hccπ : cycleCount π = cycleCount pair.2 + 1 := by
          rw [hπeq, hp0', cycleCount_decomposeFin'Symm_zero]
        have hccZ : (cycleCount π : ℤ) = (cycleCount pair.2 : ℤ) + 1 := by exact_mod_cast hccπ
        have hcc_pos : 1 ≤ cycleCount pair.2 := cycleCount_pos (Nat.succ_pos m) pair.2
        have hk₂' : (ocneanuTrace (m + 1) (fun τ => if τ = pair.2 then 1 else 0)).coeff (k₂ + 1) ≠ 0 := by
          intro hzero
          apply hk₂
          rw [mul_assoc, ← map_sub, laurent_coeff_C_mul, laurent_coeff_T_mul]
          have : k₂ - -1 = k₂ + 1 := by ring
          rw [this, hzero, mul_zero]
        have hrec := ih (Nat.succ_pos m) (fun τ => if τ = pair.2 then 1 else 0)
          (1 - (cycleCount pair.2 : ℤ)) (fun τ j hj => by
            by_cases hτ : τ = pair.2
            · subst hτ
              have hj0 : j = 0 := by
                by_contra hne
                apply hj
                simp [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply, Ne.symm hne]
              subst hj0
              have : ((cycleCount pair.2 : ℤ) - 1) + (1 - (cycleCount pair.2 : ℤ)) = 0 := by ring
              exact ⟨by omega, by omega⟩
            · simp [hτ] at hj) (k₂ + 1) hk₂'
        exact ⟨by omega, by omega⟩
      · simp only [hp0, ↓reduceIte] at hk₂
        let r := pair.1.val - 1
        have hr : r ≤ m := Nat.sub_le_of_le_add (Nat.lt_succ_iff.mp pair.1.isLt)
        have hp1 : pair.1 = ⟨r + 1, by omega⟩ := Fin.ext (by dsimp [r]; omega)
        let gw := descGens m r hr
        have hccπ : cycleCount (pair.2 * wordPerm gw) = cycleCount π := by
          rw [hπeq, hp1, cycleCount_decomposeFin'Symm_succ]
        have hccZ : (cycleCount (pair.2 * wordPerm gw) : ℤ) = (cycleCount π : ℤ) := by exact_mod_cast hccπ
        have hk₂' : (ocneanuTrace (m + 1) (heckeWord (fun τ => if τ = pair.2 then 1 else 0) gw)).coeff k₂ ≠ 0 := by
          intro hzero; apply hk₂
          rw [laurent_coeff_C_mul, hzero, mul_zero]
        have hhw := heckeWord_z_support gw (fun τ => if τ = pair.2 then 1 else 0) pair.2 (fun τ j hj => by
          by_cases hτ : τ = pair.2
          · subst hτ
            have hj0 : j = 0 := by
              by_contra hne; apply hj
              simp [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply, Ne.symm hne]
            subst hj0; rw [inv_mul_cancel, cycleCount_one]; exact ⟨by omega, by omega⟩
          · simp [hτ] at hj)
        have hrec := ih (Nat.succ_pos m) (heckeWord (fun τ => if τ = pair.2 then 1 else 0) gw)
          (1 - (cycleCount π : ℤ)) (fun τ j hj => by
            have h1 := hhw τ j hj
            have htri := cycleCount_dist_triangle τ (pair.2 * wordPerm gw)
            rw [hccπ] at htri
            have hmZ : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by omega
            exact ⟨by omega, by omega⟩) k₂ hk₂'
        exact ⟨by omega, by omega⟩

/-- For any single-cycle braid word `w`, every nonzero `z^k` coefficient of `homflyBraid w`
has `k ≥ 0` and `k` even. -/
lemma homflyBraid_z_support {n : ℕ} (hn : 1 ≤ n) {w : BraidWord n}
    (hCyc : IsSingleCycle (wordPerm w)) (k : ℤ) (hk : (homflyBraid w).coeff k ≠ 0) :
    0 ≤ k ∧ k % 2 = 0 := by
  have hk' : (ocneanuTrace n (heckeWord (fun π => if π = 1 then 1 else 0) w)).coeff k ≠ 0 := by
    intro h0; apply hk
    rw [homflyBraid, laurent_coeff_C_mul, h0, mul_zero]
  have hhw := heckeWord_z_support w (fun π => if π = 1 then 1 else 0) 1 (fun τ j hj => by
    by_cases hτ : τ = 1
    · subst hτ
      have hj0 : j = 0 := by
        by_contra hne; apply hj
        simp [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply, Ne.symm hne]
      subst hj0; rw [inv_one, one_mul, cycleCount_one]; exact ⟨by omega, by omega⟩
    · simp [hτ] at hj)
  have hccw : cycleCount (wordPerm w) = 1 := cycleCount_singleCycle hn hCyc
  have hres := ocneanuTrace_z_support n hn (heckeWord (fun π => if π = 1 then 1 else 0) w) 0
    (fun τ j hj => by
      have h1 := hhw τ j hj
      rw [one_mul] at h1
      have htri := cycleCount_dist_triangle τ (wordPerm w)
      rw [hccw] at htri
      have h1Z : ((1 : ℕ) : ℤ) = 1 := rfl
      exact ⟨by omega, by omega⟩) k hk'
  simpa using hres

/-- Ring homomorphism `ℤ[a, a⁻¹] →+* ℤ` evaluating `a ↦ u` for a unit `u : ℤˣ`. -/
noncomputable def laurentEvalUnit (u : ℤˣ) : LaurentPolynomial ℤ →+* ℤ :=
  LaurentPolynomial.eval₂ (RingHom.id ℤ) u

/-- Ring homomorphism `HomflyRing →+* ℤ[z, z⁻¹]` evaluating `a ↦ u` for `u : ℤˣ`. -/
noncomputable def homflyEvalA (u : ℤˣ) : HomflyRing →+* LaurentPolynomial ℤ :=
  laurentMapRingHom (laurentEvalUnit u)

private lemma laurentEvalUnit_T (u : ℤˣ) (k : ℤ) :
    laurentEvalUnit u (LaurentPolynomial.T k) = ((u ^ k : ℤˣ) : ℤ) := by
  simp [laurentEvalUnit, LaurentPolynomial.eval₂_T]

private lemma homflyEvalA_C (u : ℤˣ) (p : LaurentPolynomial ℤ) :
    homflyEvalA u (LaurentPolynomial.C p) = LaurentPolynomial.C (laurentEvalUnit u p) := by
  unfold homflyEvalA laurentMapRingHom; rw [LaurentPolynomial.eval₂_C]; rfl

private lemma homflyEvalA_T (u : ℤˣ) (k : ℤ) :
    homflyEvalA u (LaurentPolynomial.T k) = LaurentPolynomial.T k := by
  ext j
  rw [homflyEvalA, laurentMapRingHom_coeff, LaurentPolynomial.T_apply, LaurentPolynomial.T_apply]
  split_ifs <;> simp

lemma laurentEvalUnit_one_eq_sum (p : LaurentPolynomial ℤ) :
    laurentEvalUnit 1 p = p.coeff.sum fun _ c => c := by
  induction p using LaurentPolynomial.induction_on' with
  | C_mul_T k c =>
    rw [laurent_C_mul_T_coeff, Finsupp.sum_single_index (by simp), map_mul, laurentEvalUnit_T,
      one_zpow, Units.val_one, mul_one]
    simp [laurentEvalUnit, LaurentPolynomial.eval₂_C]
  | add f g hf hg =>
    rw [map_add, hf, hg, AddMonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]

private lemma laurentEvalUnit_neg_one_eq_negOne (p : LaurentPolynomial ℤ) :
    laurentEvalUnit (-1) p = laurentEvalNegOne p := by
  unfold laurentEvalNegOne
  induction p using LaurentPolynomial.induction_on' with
  | C_mul_T k c =>
    rw [laurent_C_mul_T_coeff, Finsupp.sum_single_index (by simp), map_mul, laurentEvalUnit_T]
    have hC : laurentEvalUnit (-1) (LaurentPolynomial.C c) = c := by
      simp [laurentEvalUnit, LaurentPolynomial.eval₂_C]
    rw [hC]
    have hpow : ((((-1 : ℤˣ) ^ k : ℤˣ) : ℤ)) = if k % 2 = 0 then 1 else -1 := by
      rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hmod : k % 2 = 0 := by omega
        simp only [hmod, ↓reduceIte]
        rw [hm, ← two_mul, zpow_mul]
        have : ((-1 : ℤˣ) ^ (2 : ℤ)) = 1 := by decide
        rw [this, one_zpow]; rfl
      · have hmod : k % 2 ≠ 0 := by omega
        simp only [hmod, ↓reduceIte]
        rw [hm, zpow_add, zpow_mul]
        have : ((-1 : ℤˣ) ^ (2 : ℤ)) = 1 := by decide
        rw [this, one_zpow, one_mul, zpow_one]; rfl
    rw [hpow]; split_ifs <;> ring
  | add f g hf hg =>
    rw [map_add, hf, hg, AddMonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ => by split_ifs <;> rfl) (fun _ _ _ => by split_ifs <;> ring)]

/-- Reduced Ocneanu trace after specializing `a ↦ ±1` (where `a⁻¹ - a = 0` kills `pair.1 = 0`). -/
private noncomputable def ocneanuTraceA1 :
    (n : ℕ) → (Equiv.Perm (Fin n) → LaurentPolynomial ℤ) → LaurentPolynomial ℤ
  | 0, _ => 0
  | 1, v => v 1
  | n + 2, v =>
    ∑ π : Equiv.Perm (Fin (n + 2)), v π *
      let pair := Equiv.Perm.decomposeFin' π
      if pair.1.val = 0 then 0
      else
        let gw := descGens n (pair.1.val - 1) (Nat.sub_le_of_le_add (Nat.lt_succ_iff.mp pair.1.isLt))
        ocneanuTraceA1 (n + 1) (heckeWordR (LaurentPolynomial.T 1) (fun τ => if τ = pair.2 then 1 else 0) gw)

private lemma homflyEvalA_ocneanuTrace (u : ℤˣ) (n : ℕ) (hn : 1 ≤ n)
    (v : Equiv.Perm (Fin n) → HomflyRing) :
    homflyEvalA u (ocneanuTrace n v) =
      LaurentPolynomial.C ((u ^ (n - 1) : ℤˣ) : ℤ) * ocneanuTraceA1 n (fun π => homflyEvalA u (v π)) := by
  have huinv : ((u⁻¹ : ℤˣ) : ℤ) = (u : ℤ) := by
    rcases Int.units_eq_one_or u with rfl | rfl <;> rfl
  have hdiff0 : homflyEvalA u (LaurentPolynomial.C (LaurentPolynomial.T (-1)) -
      LaurentPolynomial.C (LaurentPolynomial.T 1)) = 0 := by
    rw [map_sub, homflyEvalA_C, homflyEvalA_C, laurentEvalUnit_T, laurentEvalUnit_T,
      zpow_neg_one, zpow_one, huinv, sub_self]
  have haInv : homflyEvalA u (LaurentPolynomial.C (LaurentPolynomial.T (-1))) =
      LaurentPolynomial.C (u : ℤ) := by
    rw [homflyEvalA_C, laurentEvalUnit_T, zpow_neg_one, huinv]
  induction n with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [ocneanuTrace, ocneanuTraceA1, Nat.sub_self, pow_zero, Units.val_one, map_one, one_mul]
    | succ m =>
      simp only [ocneanuTrace, ocneanuTraceA1, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun π _ => ?_
      rw [map_mul]
      set pair := Equiv.Perm.decomposeFin' π
      by_cases hp0 : pair.1.val = 0
      · have hp0_raw : (Equiv.Perm.decomposeFin' π).1.val = 0 := hp0
        simp only [hp0_raw, ↓reduceIte, map_mul, hdiff0, zero_mul, mul_zero]
      · have hp0_raw : (Equiv.Perm.decomposeFin' π).1.val ≠ 0 := hp0
        simp only [hp0_raw, ↓reduceIte, map_mul, haInv]
        rw [ih (Nat.succ_pos m)]
        have hhw : (fun τ => homflyEvalA u (heckeWord (fun τ' => if τ' = pair.2 then 1 else 0)
            (descGens m (pair.1.val - 1) (Nat.sub_le_of_le_add (Nat.lt_succ_iff.mp pair.1.isLt))) τ)) =
            heckeWordR (LaurentPolynomial.T 1) (fun τ' => if τ' = pair.2 then 1 else 0)
              (descGens m (pair.1.val - 1) (Nat.sub_le_of_le_add (Nat.lt_succ_iff.mp pair.1.isLt))) := by
          funext τ
          rw [heckeWord_eq_heckeWordR, heckeWordR_map, homflyEvalA_T]
          have hinit : (fun σ => homflyEvalA u (if σ = pair.2 then (1 : HomflyRing) else 0)) =
              fun σ => if σ = pair.2 then (1 : LaurentPolynomial ℤ) else 0 := by
            funext σ; split_ifs <;> simp
          rw [hinit]
        rw [hhw]
        have hpow : LaurentPolynomial.C ((u ^ (m + 1) : ℤˣ) : ℤ) =
            LaurentPolynomial.C (u : ℤ) * LaurentPolynomial.C ((u ^ m : ℤˣ) : ℤ) := by
          rw [← map_mul, ← Units.val_mul, pow_succ']
        simp only [Nat.add_sub_cancel] at hpow ⊢
        rw [hpow]; ring

private lemma sign_wordPerm {n : ℕ} (w : BraidWord n) :
    Equiv.Perm.sign (wordPerm w) = (-1 : ℤˣ) ^ w.length := by
  induction w with
  | nil => simp [wordPerm]
  | cons x xs ih =>
    rcases x with ⟨i, b⟩
    have hne : (⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ : Fin n) ≠
        ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [wordPerm_cons, map_mul, adjSwap, Equiv.Perm.sign_swap hne, ih, List.length_cons, pow_succ']

private lemma sign_singleCycle {n : ℕ} (hn : 1 ≤ n) {σ : Equiv.Perm (Fin n)} (h : IsSingleCycle σ) :
    Equiv.Perm.sign σ = (-1 : ℤˣ) ^ (n - 1) := by
  suffices hall : ∀ (d : ℕ) (τ : Equiv.Perm (Fin n)), n - cycleCount τ = d →
      Equiv.Perm.sign τ = (-1 : ℤˣ) ^ d by
    exact hall (n - 1) σ (by rw [cycleCount_singleCycle hn h])
  intro d
  induction d with
  | zero =>
    intro τ hτ
    have hle := cycleCount_le τ
    have heq : cycleCount τ = n := by omega
    have hτ1 : τ = 1 := by
      ext x; simp only [Equiv.Perm.coe_one, id_eq]
      by_contra hne
      let R := MulAction.orbitRel (Subgroup.zpowers τ) (Fin n)
      have hq : Quotient.mk R x = Quotient.mk R (τ x) :=
        Quotient.sound ((orbitRel_iff_npow τ x (τ x)).mpr ⟨1, by simp⟩)
      have hlt := Fintype.card_lt_of_surjective_not_injective (Quotient.mk R) Quotient.mk_surjective
        (fun hi => hne (congrArg Fin.val (hi hq).symm))
      have : cycleCount τ < n := by simpa [cycleCount, Fintype.card_fin] using hlt
      omega
    rw [hτ1, map_one, pow_zero]
  | succ d ih =>
    intro τ hτ
    have hle := cycleCount_le τ
    have hne1 : τ ≠ 1 := by intro h; rw [h, cycleCount_one] at hτ; omega
    obtain ⟨a, ha⟩ : ∃ a : Fin n, τ a ≠ a := by
      by_contra h; push Not at h; exact hne1 (Equiv.ext h)
    let τ' := τ * Equiv.swap a (τ a)
    have hfix : τ' (τ a) = τ a := by simp [τ', Equiv.Perm.mul_apply]
    have hdiff' : ¬ (MulAction.orbitRel (Subgroup.zpowers τ') (Fin n)) (τ a) a := by
      intro h; rcases (orbitRel_iff_npow τ' (τ a) a).mp h with ⟨m, hm⟩
      have hfm : ∀ r : ℕ, (τ' ^ r) (τ a) = τ a := by
        intro r; induction r with
        | zero => rfl
        | succ r ihm => rw [pow_succ', Equiv.Perm.mul_apply, ihm, hfix]
      rw [hfm m] at hm; exact ha hm
    have hcc' : cycleCount τ + 1 = cycleCount τ' := by
      have h1 := cycleCount_mul_swap_of_not_rel τ' (τ a) a hdiff'
      have hmul : τ' * Equiv.swap (τ a) a = τ := by rw [Equiv.swap_comm]; simp [τ', mul_assoc]
      rwa [hmul] at h1
    have hih := ih τ' (by omega)
    have hmul : τ = τ' * Equiv.swap a (τ a) := by simp [τ', mul_assoc]
    rw [hmul, map_mul, hih, Equiv.Perm.sign_swap ha.symm, pow_succ]

/-- The exponent sum of a braid word on `n` strands that closes to a knot has the parity of `n - 1`. -/
lemma wordExpSum_add_mod_two {n : ℕ} (hn : 1 ≤ n) {w : BraidWord n} (hCyc : IsSingleCycle (wordPerm w)) :
    (wordExpSum w + ((n - 1 : ℕ) : ℤ)) % 2 = 0 := by
  have hsign : (-1 : ℤˣ) ^ w.length = (-1 : ℤˣ) ^ (n - 1) := by
    rw [← sign_wordPerm w, sign_singleCycle hn hCyc]
  have hlen_par : (w.length : ℤ) % 2 = ((n - 1 : ℕ) : ℤ) % 2 := by
    have h1 : ∀ k : ℕ, (((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) = if (k : ℤ) % 2 = 0 then 1 else -1 := by
      intro k; induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ, Units.val_mul, ih]
        change (if (k : ℤ) % 2 = 0 then 1 else -1) * (-1 : ℤ) = if ((k + 1 : ℕ) : ℤ) % 2 = 0 then 1 else -1
        split_ifs with h h' <;> omega
    have hval := congrArg (fun x : ℤˣ => (x : ℤ)) hsign
    rw [h1 w.length, h1 (n - 1)] at hval
    split_ifs at hval <;> omega
  have hexp_par : ∀ u : BraidWord n, wordExpSum u % 2 = (u.length : ℤ) % 2 := by
    intro u
    induction u with
    | nil => simp [wordExpSum]
    | cons x xs ih =>
      rcases x with ⟨i, b⟩
      cases b
      · have h1 : wordExpSum ((i, false) :: xs) = -1 + wordExpSum xs := rfl
        have h2 : (((i, false) :: xs).length : ℤ) = (xs.length : ℤ) + 1 := by simp
        rw [h1, h2]; omega
      · have h1 : wordExpSum ((i, true) :: xs) = 1 + wordExpSum xs := rfl
        have h2 : (((i, true) :: xs).length : ℤ) = (xs.length : ℤ) + 1 := by simp
        rw [h1, h2]; omega
  have := hexp_par w
  omega

/-- For every single-cycle braid word `w`, `P_w(-1, z) = P_w(1, z)`. -/
lemma homflyEvalA_neg_one_eq_one {n : ℕ} (hn : 1 ≤ n) {w : BraidWord n}
    (hCyc : IsSingleCycle (wordPerm w)) :
    homflyEvalA (-1) (homflyBraid w) = homflyEvalA 1 (homflyBraid w) := by
  unfold homflyBraid
  rw [map_mul, map_mul, homflyEvalA_ocneanuTrace (-1) n hn, homflyEvalA_ocneanuTrace 1 n hn]
  have he := wordExpSum_add_mod_two hn hCyc
  have hhw_indep : ∀ (u : ℤˣ) (π : Equiv.Perm (Fin n)),
      homflyEvalA u (heckeWord (fun σ => if σ = 1 then 1 else 0) w π) =
        heckeWordR (LaurentPolynomial.T 1) (fun σ => if σ = 1 then 1 else 0) w π := by
    intro u π
    rw [heckeWord_eq_heckeWordR, heckeWordR_map, homflyEvalA_T]
    have hinit : (fun σ : Equiv.Perm (Fin n) => homflyEvalA u (if σ = 1 then (1 : HomflyRing) else 0)) =
        fun σ => if σ = 1 then (1 : LaurentPolynomial ℤ) else 0 := by
      funext σ; split_ifs <;> simp
    rw [hinit]
  simp only [hhw_indep, homflyEvalA_C, laurentEvalUnit_T, ← mul_assoc]
  congr 1
  rw [← map_mul, ← map_mul, ← Units.val_mul, ← Units.val_mul]
  congr 1; congr 1
  rw [← zpow_natCast, ← zpow_natCast, ← zpow_add, ← zpow_add, one_zpow]
  rcases Int.even_or_odd (wordExpSum w + ((n - 1 : ℕ) : ℤ)) with ⟨m, hm⟩ | ⟨m, hm⟩
  · rw [hm, ← two_mul, zpow_mul]
    have : ((-1 : ℤˣ) ^ (2 : ℤ)) = 1 := by decide
    rw [this, one_zpow]
  · omega

/-- At `z = 0`, `ocneanuTraceA1 n (e_σ)` evaluates to `1` for every `n`-cycle `σ`. -/
private lemma ocneanuTraceA1_coeff_zero_singleCycle {n : ℕ} (hn : 1 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hCyc : IsSingleCycle σ) :
    (ocneanuTraceA1 n (fun τ => if τ = σ then 1 else 0)).coeff 0 = 1 := by
  have hhw_z0 : ∀ {m : ℕ} (u : BraidWord m) (v : Equiv.Perm (Fin m) → LaurentPolynomial ℤ),
      (∀ τ k, k < 0 → (v τ).coeff k = 0) →
      (∀ τ k, k < 0 → (heckeWordR (LaurentPolynomial.T 1) v u τ).coeff k = 0) ∧
      (∀ τ, (heckeWordR (LaurentPolynomial.T 1) v u τ).coeff 0 = (v (τ * (wordPerm u)⁻¹)).coeff 0) := by
    intro m u
    induction u with
    | nil =>
      intro v hv
      refine ⟨hv, fun τ => by simp [heckeWordR, wordPerm]⟩
    | cons step rest ih =>
      intro v hv
      rcases step with ⟨i, b⟩
      let a : Fin m := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
      let c : Fin m := ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
      let s : Equiv.Perm (Fin m) := Equiv.swap a c
      have hstep_nn : ∀ τ k, k < 0 → (heckeStepR (LaurentPolynomial.T 1) v (i, b) τ).coeff k = 0 := by
        intro τ k hk
        cases b
        · simp only [heckeStepR, Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hv _ k hk, laurent_coeff_T_mul,
              hv _ (k - 1) (by omega), sub_zero]
          · rw [sub_zero, hv _ k hk]
        · simp only [heckeStepR, ↓reduceIte]
          split_ifs
          · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hv _ k hk, laurent_coeff_T_mul,
              hv _ (k - 1) (by omega), add_zero]
          · rw [add_zero, hv _ k hk]
      have hstep_0 : ∀ τ, (heckeStepR (LaurentPolynomial.T 1) v (i, b) τ).coeff 0 = (v (τ * s)).coeff 0 := by
        intro τ
        cases b
        · simp only [heckeStepR, Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, laurent_coeff_T_mul, hv _ (0 - 1) (by omega), sub_zero]
          · rw [sub_zero]
        · simp only [heckeStepR, ↓reduceIte]
          split_ifs
          · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, laurent_coeff_T_mul, hv _ (0 - 1) (by omega), add_zero]
          · rw [add_zero]
      rcases ih (heckeStepR (LaurentPolynomial.T 1) v (i, b)) hstep_nn with ⟨h1, h2⟩
      refine ⟨h1, fun τ => ?_⟩
      change (heckeWordR (LaurentPolynomial.T 1) (heckeStepR (LaurentPolynomial.T 1) v (i, b)) rest τ).coeff 0 = _
      simp only [wordPerm_cons, adjSwap, mul_inv_rev]
      rw [h2, hstep_0]
      have hs : s⁻¹ = s := Equiv.swap_inv a c
      rw [mul_assoc, hs]
  have htrace_nn : ∀ (m : ℕ) (v : Equiv.Perm (Fin m) → LaurentPolynomial ℤ),
      (∀ τ k, k < 0 → (v τ).coeff k = 0) →
      ∀ k, k < 0 → (ocneanuTraceA1 m v).coeff k = 0 := by
    intro m
    induction m with
    | zero => intro _ _ k _; simp [ocneanuTraceA1]
    | succ m ih =>
      cases m with
      | zero => intro v hv k hk; exact hv 1 k hk
      | succ m =>
        intro v hv k hk
        simp only [ocneanuTraceA1, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun π _ => ?_
        rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
        refine Finset.sum_eq_zero fun m₁ _ => ?_
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun m₂ _ => ?_
        by_cases hsum : m₁ + m₂ = k
        · simp only [hsum, ↓reduceIte]
          by_cases hx1 : m₁ < 0
          · rw [hv π m₁ hx1, zero_mul]
          · have hx2 : m₂ < 0 := by omega
            split_ifs
            · simp
            · rw [ih _ (hhw_z0 _ _ (fun τ j hj => by
                split_ifs
                · have hne : (0 : ℤ) ≠ j := by omega
                  rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply, if_neg hne]
                · simp)).1 m₂ hx2, mul_zero]
        · simp [hsum]
  have htrace_0 : ∀ (m : ℕ) (hn' : 1 ≤ m) (v : Equiv.Perm (Fin m) → LaurentPolynomial ℤ),
      (∀ τ k, k < 0 → (v τ).coeff k = 0) →
      (ocneanuTraceA1 m v).coeff 0 =
        ∑ π : Equiv.Perm (Fin m), if IsSingleCycle π then (v π).coeff 0 else 0 := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      cases m with
      | zero =>
        intro _ v _
        have hsc1 : IsSingleCycle (1 : Equiv.Perm (Fin 1)) :=
          ⟨le_rfl, fun x y => ⟨0, by simp [Subsingleton.elim x y]⟩⟩
        rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 1)) (fun π _ hne => absurd (Subsingleton.elim π 1) hne) (by simp)]
        simp [ocneanuTraceA1, hsc1]
      | succ m =>
        intro _ v hv
        simp only [ocneanuTraceA1, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_congr rfl fun π _ => ?_
        set pair := Equiv.Perm.decomposeFin' π
        have hπeq : π = Equiv.Perm.decomposeFin'Symm pair.1 pair.2 :=
          (Equiv.Perm.decomposeFin'.symm_apply_apply π).symm
        by_cases hp0 : pair.1.val = 0
        · have hnotsc : ¬ IsSingleCycle π := by
            intro hsc
            have hcc := cycleCount_singleCycle (by omega) hsc
            rw [hπeq, show pair.1 = 0 from Fin.ext hp0, cycleCount_decomposeFin'Symm_zero] at hcc
            have := cycleCount_pos (Nat.succ_pos m) pair.2
            omega
          have hp0_raw : (Equiv.Perm.decomposeFin' π).1.val = 0 := hp0
          simp only [hp0_raw, ↓reduceIte, mul_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, hnotsc]
        · have hp0_raw : (Equiv.Perm.decomposeFin' π).1.val ≠ 0 := hp0
          simp only [hp0_raw, ↓reduceIte]
          let r := pair.1.val - 1
          have hr : r ≤ m := Nat.sub_le_of_le_add (Nat.lt_succ_iff.mp pair.1.isLt)
          let gw := descGens m r hr
          let wv := heckeWordR (LaurentPolynomial.T 1 : LaurentPolynomial ℤ)
            (fun τ => if τ = pair.2 then (1 : LaurentPolynomial ℤ) else 0) gw
          have hwv_nn : ∀ τ k, k < 0 → (wv τ).coeff k = 0 :=
            (hhw_z0 gw _ fun τ j hj => by
              split_ifs
              · have hne : (0 : ℤ) ≠ j := by omega
                rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply, if_neg hne]
              · simp).1
          have htr_nn : ∀ k, k < 0 → (ocneanuTraceA1 (m + 1) wv).coeff k = 0 := htrace_nn _ _ hwv_nn
          have hmul0 : (v π * ocneanuTraceA1 (m + 1) wv).coeff 0 =
              (v π).coeff 0 * (ocneanuTraceA1 (m + 1) wv).coeff 0 := by
            rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
            by_cases h0v : (0 : ℤ) ∈ (v π).coeff.support
            · rw [Finset.sum_eq_single (0 : ℤ)]
              · rw [Finsupp.sum]
                by_cases h0t : (0 : ℤ) ∈ (ocneanuTraceA1 (m + 1) wv).coeff.support
                · rw [Finset.sum_eq_single (0 : ℤ)]
                  · simp
                  · intro m₂ _ hne; simp [hne]
                  · intro h; exact False.elim (h h0t)
                · rw [Finsupp.notMem_support_iff.mp h0t, mul_zero]
                  refine Finset.sum_eq_zero fun m₂ hm₂ => ?_
                  have hne : m₂ ≠ 0 := fun h => h0t (h ▸ hm₂)
                  simp [hne]
              · intro m₁ hm₁ hne1
                rw [Finsupp.sum]
                refine Finset.sum_eq_zero fun m₂ _ => ?_
                by_cases hsum : m₁ + m₂ = 0
                · simp only [hsum, ↓reduceIte]
                  by_cases hm1lt : m₁ < 0
                  · rw [hv π m₁ hm1lt, zero_mul]
                  · rw [htr_nn m₂ (by omega), mul_zero]
                · simp [hsum]
              · intro h; exact False.elim (h h0v)
            · rw [Finsupp.notMem_support_iff.mp h0v, zero_mul]
              refine Finset.sum_eq_zero fun m₁ hm₁ => ?_
              have hne1 : m₁ ≠ 0 := fun h => h0v (h ▸ hm₁)
              rw [Finsupp.sum]
              refine Finset.sum_eq_zero fun m₂ _ => ?_
              by_cases hsum : m₁ + m₂ = 0
              · simp only [hsum, ↓reduceIte]
                by_cases hm1lt : m₁ < 0
                · rw [hv π m₁ hm1lt, zero_mul]
                · rw [htr_nn m₂ (by omega), mul_zero]
              · simp [hsum]
          rw [hmul0, ih (Nat.succ_pos m) wv hwv_nn]
          have hwv0 : ∀ τ, (wv τ).coeff 0 = if τ = pair.2 * wordPerm gw then 1 else 0 := by
            intro τ
            rw [(hhw_z0 gw _ fun τ j hj => by
              split_ifs
              · have hne : (0 : ℤ) ≠ j := by omega
                rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply, if_neg hne]
              · simp).2 τ]
            have hiff : τ * (wordPerm gw)⁻¹ = pair.2 ↔ τ = pair.2 * wordPerm gw :=
              mul_inv_eq_iff_eq_mul
            by_cases hτ : τ = pair.2 * wordPerm gw
            · simp [hiff.mpr hτ, hτ]
            · simp [mt hiff.mp hτ, hτ]
          simp only [hwv0]
          rw [Finset.sum_eq_single (pair.2 * wordPerm gw) (fun τ _ hne => by simp [hne]) (by simp)]
          have hsc_iff : IsSingleCycle (pair.2 * wordPerm gw) ↔ IsSingleCycle π := by
            have hcc : cycleCount (pair.2 * wordPerm gw) = cycleCount π := by
              rw [hπeq, show pair.1 = ⟨r + 1, by omega⟩ from Fin.ext (by dsimp [r]; omega),
                cycleCount_decomposeFin'Symm_succ]
            have hsc_eq_one : ∀ {k : ℕ} (hk : 1 ≤ k) (ρ : Equiv.Perm (Fin k)),
                IsSingleCycle ρ ↔ cycleCount ρ = 1 := fun {k} hk ρ => by
              constructor
              · exact cycleCount_singleCycle hk
              · intro hc
                refine ⟨hk, fun x y => ?_⟩
                haveI : Subsingleton (Quotient (MulAction.orbitRel (Subgroup.zpowers ρ) (Fin k))) :=
                  Fintype.card_le_one_iff_subsingleton.mp hc.le
                exact (orbitRel_iff_zpow ρ y x).mp
                  (Quotient.exact (Subsingleton.elim (Quotient.mk _ y) (Quotient.mk _ x)))
            rw [hsc_eq_one (Nat.succ_pos m), hsc_eq_one (by omega), hcc]
          rw [hsc_iff]
          by_cases hsc : IsSingleCycle π <;> simp [hsc]
  rw [htrace_0 n hn _ fun τ k hk => by
    split_ifs
    · have hne : (0 : ℤ) ≠ k := by omega
      rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply, if_neg hne]
    · simp]
  rw [Finset.sum_eq_single σ (fun τ _ hne => by simp [hne]) (by simp)]
  simp [hCyc]

/-- For every single-cycle braid word `w`, the `z⁰`-coefficient of `P_w(1, z)` is `1`. -/
lemma homflyEvalA_one_coeff_zero {n : ℕ} (hn : 1 ≤ n) {w : BraidWord n}
    (hCyc : IsSingleCycle (wordPerm w)) :
    (homflyEvalA 1 (homflyBraid w)).coeff 0 = 1 := by
  unfold homflyBraid
  rw [map_mul, homflyEvalA_ocneanuTrace 1 n hn, homflyEvalA_C, laurentEvalUnit_T,
    one_zpow, Units.val_one, map_one, one_mul, one_pow, Units.val_one, map_one, one_mul]
  have hhw : (fun π => homflyEvalA 1 (heckeWord (fun σ => if σ = 1 then 1 else 0) w π)) =
      heckeWordR (LaurentPolynomial.T 1) (fun σ => if σ = 1 then 1 else 0) w := by
    funext π
    rw [heckeWord_eq_heckeWordR, heckeWordR_map, homflyEvalA_T]
    have hinit : (fun σ : Equiv.Perm (Fin n) => homflyEvalA 1 (if σ = 1 then (1 : HomflyRing) else 0)) =
        fun σ => if σ = 1 then (1 : LaurentPolynomial ℤ) else 0 := by
      funext σ; split_ifs <;> simp
    rw [hinit]
  rw [hhw]
  have hstep_nn_0 : ∀ (u : BraidWord n) (v : Equiv.Perm (Fin n) → LaurentPolynomial ℤ),
      (∀ τ k, k < 0 → (v τ).coeff k = 0) →
      (∀ τ k, k < 0 → (heckeWordR (LaurentPolynomial.T 1) v u τ).coeff k = 0) ∧
      (∀ τ, (heckeWordR (LaurentPolynomial.T 1) v u τ).coeff 0 = (v (τ * (wordPerm u)⁻¹)).coeff 0) := by
    intro u
    induction u with
    | nil => intro v hv; exact ⟨hv, fun τ => by simp [heckeWordR, wordPerm]⟩
    | cons step rest ih =>
      intro v hv
      rcases step with ⟨i, b⟩
      let a : Fin n := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
      let c : Fin n := ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
      let s : Equiv.Perm (Fin n) := Equiv.swap a c
      have hnn : ∀ τ k, k < 0 → (heckeStepR (LaurentPolynomial.T 1) v (i, b) τ).coeff k = 0 := by
        intro τ k hk
        cases b
        · simp only [heckeStepR, Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hv _ k hk, laurent_coeff_T_mul,
              hv _ (k - 1) (by omega), sub_zero]
          · rw [sub_zero, hv _ k hk]
        · simp only [heckeStepR, ↓reduceIte]
          split_ifs
          · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hv _ k hk, laurent_coeff_T_mul,
              hv _ (k - 1) (by omega), add_zero]
          · rw [add_zero, hv _ k hk]
      have h0 : ∀ τ, (heckeStepR (LaurentPolynomial.T 1) v (i, b) τ).coeff 0 = (v (τ * s)).coeff 0 := by
        intro τ
        cases b
        · simp only [heckeStepR, Bool.false_eq_true, ↓reduceIte]
          split_ifs
          · rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, laurent_coeff_T_mul, hv _ (0 - 1) (by omega), sub_zero]
          · rw [sub_zero]
        · simp only [heckeStepR, ↓reduceIte]
          split_ifs
          · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, laurent_coeff_T_mul, hv _ (0 - 1) (by omega), add_zero]
          · rw [add_zero]
      rcases ih _ hnn with ⟨h1, h2⟩
      refine ⟨h1, fun τ => ?_⟩
      change (heckeWordR (LaurentPolynomial.T 1) (heckeStepR (LaurentPolynomial.T 1) v (i, b)) rest τ).coeff 0 = _
      simp only [wordPerm_cons, adjSwap, mul_inv_rev]
      rw [h2, h0, mul_assoc, Equiv.swap_inv]
  rcases hstep_nn_0 w (fun σ => if σ = 1 then 1 else 0) (fun σ k hk => by
    split_ifs
    · have hne : (0 : ℤ) ≠ k := by omega
      rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply, if_neg hne]
    · simp) with ⟨hnn, h0⟩
  have hmul0_nn : ∀ (p q : LaurentPolynomial ℤ),
      (∀ k < 0, p.coeff k = 0) → (∀ k < 0, q.coeff k = 0) →
      (p * q).coeff 0 = p.coeff 0 * q.coeff 0 := fun p q hp hq => by
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    by_cases h0p : (0 : ℤ) ∈ p.coeff.support
    · rw [Finset.sum_eq_single (0 : ℤ)]
      · rw [Finsupp.sum]
        by_cases h0q : (0 : ℤ) ∈ q.coeff.support
        · rw [Finset.sum_eq_single (0 : ℤ)]
          · simp
          · intro m₂ _ hne; simp [hne]
          · intro h; exact False.elim (h h0q)
        · rw [Finsupp.notMem_support_iff.mp h0q, mul_zero]
          refine Finset.sum_eq_zero fun m₂ hm₂ => ?_
          have hne : m₂ ≠ 0 := fun h => h0q (h ▸ hm₂)
          simp [hne]
      · intro m₁ hm₁ hne1
        rw [Finsupp.sum]
        refine Finset.sum_eq_zero fun m₂ _ => ?_
        by_cases hsum : m₁ + m₂ = 0
        · simp only [hsum, ↓reduceIte]
          by_cases hm1lt : m₁ < 0
          · rw [hp m₁ hm1lt, zero_mul]
          · rw [hq m₂ (by omega), mul_zero]
        · simp [hsum]
      · intro h; exact False.elim (h h0p)
    · rw [Finsupp.notMem_support_iff.mp h0p, zero_mul]
      refine Finset.sum_eq_zero fun m₁ hm₁ => ?_
      have hne1 : m₁ ≠ 0 := fun h => h0p (h ▸ hm₁)
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun m₂ _ => ?_
      by_cases hsum : m₁ + m₂ = 0
      · simp only [hsum, ↓reduceIte]
        by_cases hm1lt : m₁ < 0
        · rw [hp m₁ hm1lt, zero_mul]
        · rw [hq m₂ (by omega), mul_zero]
      · simp [hsum]
  have hlin : ∀ (m : ℕ) (v₁ v₂ : Equiv.Perm (Fin m) → LaurentPolynomial ℤ),
      (∀ τ k, k < 0 → (v₁ τ).coeff k = 0) → (∀ τ k, k < 0 → (v₂ τ).coeff k = 0) →
      (∀ τ, (v₁ τ).coeff 0 = (v₂ τ).coeff 0) →
      (ocneanuTraceA1 m v₁).coeff 0 = (ocneanuTraceA1 m v₂).coeff 0 := by
    intro m v₁ v₂ h1 h2 h0eq
    cases m with
    | zero => rfl
    | succ m =>
      cases m with
      | zero => exact h0eq 1
      | succ m =>
        simp only [ocneanuTraceA1, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
        refine Finset.sum_congr rfl fun π _ => ?_
        set pair := Equiv.Perm.decomposeFin' π
        by_cases hp0 : pair.1.val = 0
        · have hp0_raw : (Equiv.Perm.decomposeFin' π).1.val = 0 := hp0
          simp only [hp0_raw, ↓reduceIte, mul_zero]
        · have hp0_raw : (Equiv.Perm.decomposeFin' π).1.val ≠ 0 := hp0
          simp only [hp0_raw, ↓reduceIte]
          have hhw_nn : ∀ {r : ℕ} (bw : BraidWord r) (f : Equiv.Perm (Fin r) → LaurentPolynomial ℤ),
              (∀ τ j, j < 0 → (f τ).coeff j = 0) →
              ∀ τ j, j < 0 → (heckeWordR (LaurentPolynomial.T 1) f bw τ).coeff j = 0 := by
            intro r bw
            induction bw with
            | nil => intro f hf; exact hf
            | cons st rs ihrs =>
              intro f hf
              apply ihrs
              intro τ j hj; rcases st with ⟨idx, sg⟩
              cases sg
              · simp only [heckeStepR, Bool.false_eq_true, ↓reduceIte]
                split_ifs
                · rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hf _ j hj, laurent_coeff_T_mul,
                    hf _ (j - 1) (by omega), sub_zero]
                · rw [sub_zero, hf _ j hj]
              · simp only [heckeStepR, ↓reduceIte]
                split_ifs
                · rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hf _ j hj, laurent_coeff_T_mul,
                    hf _ (j - 1) (by omega), add_zero]
                · rw [add_zero, hf _ j hj]
          have hnn_tr : ∀ k, k < 0 → (ocneanuTraceA1 (m + 1) (heckeWordR (LaurentPolynomial.T 1)
              (fun τ => if τ = pair.2 then 1 else 0)
              (descGens m (pair.1.val - 1) (Nat.sub_le_of_le_add (Nat.lt_succ_iff.mp pair.1.isLt))))).coeff k = 0 := by
            have haux : ∀ (m' : ℕ) (u : Equiv.Perm (Fin m') → LaurentPolynomial ℤ),
                (∀ τ k, k < 0 → (u τ).coeff k = 0) → ∀ k, k < 0 → (ocneanuTraceA1 m' u).coeff k = 0 := by
              intro m'
              induction m' with
              | zero => intro _ _ _ _; simp [ocneanuTraceA1]
              | succ m' ihm =>
                cases m' with
                | zero => intro u hu k hk; exact hu 1 k hk
                | succ m' =>
                  intro u hu k hk
                  simp only [ocneanuTraceA1, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
                  refine Finset.sum_eq_zero fun ρ _ => ?_
                  rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
                  refine Finset.sum_eq_zero fun m₁ _ => ?_
                  rw [Finsupp.sum]
                  refine Finset.sum_eq_zero fun m₂ _ => ?_
                  by_cases hsum : m₁ + m₂ = k
                  · simp only [hsum, ↓reduceIte]
                    by_cases hx1 : m₁ < 0
                    · rw [hu ρ m₁ hx1, zero_mul]
                    · split_ifs
                      · simp
                      · rw [ihm _ (hhw_nn _ _ fun τ j hj => by
                          split_ifs
                          · have hne : (0 : ℤ) ≠ j := by omega
                            rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply, if_neg hne]
                          · simp) m₂ (by omega), mul_zero]
                  · simp [hsum]
            exact haux _ _ (hhw_nn _ _ fun τ j hj => by
              split_ifs
              · have hne : (0 : ℤ) ≠ j := by omega
                rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply, if_neg hne]
              · simp)
          rw [hmul0_nn _ _ (h1 π) hnn_tr, hmul0_nn _ _ (h2 π) hnn_tr, h0eq π]
  rw [hlin n _ (fun τ => if τ = wordPerm w then 1 else 0) hnn (fun τ k hk => by
    split_ifs
    · have hne : (0 : ℤ) ≠ k := by omega
      rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply, if_neg hne]
    · simp) (fun τ => by
    rw [h0 τ]
    have hiff : τ * (wordPerm w)⁻¹ = 1 ↔ τ = wordPerm w := mul_inv_eq_one
    by_cases hτ : τ = wordPerm w
    · simp [hiff.mpr hτ, hτ]
    · simp [mt hiff.mp hτ, hτ])]
  exact ocneanuTraceA1_coeff_zero_singleCycle hn hCyc

/-- Evaluation of `p ∈ ℤ[t, t⁻¹]` at `1` equals `∑ c`. -/
lemma laurentEvalC_one (p : LaurentPolynomial ℤ) :
    laurentEvalC p 1 = ((laurentEvalUnit 1 p : ℤ) : ℂ) := by
  rw [laurentEvalUnit_one_eq_sum]
  unfold laurentEvalC
  simp [Finsupp.sum]

lemma laurentEvalC_neg_one (p : LaurentPolynomial ℤ) :
    laurentEvalC p (-1) = ((laurentEvalNegOne p : ℤ) : ℂ) := by
  rw [← laurentEvalUnit_neg_one_eq_negOne]
  unfold laurentEvalC
  induction p using LaurentPolynomial.induction_on' with
  | C_mul_T k c =>
    rw [laurent_C_mul_T_coeff, Finsupp.sum_single_index (by simp), map_mul, laurentEvalUnit_T]
    have hC : laurentEvalUnit (-1) (LaurentPolynomial.C c) = c := by
      simp [laurentEvalUnit, LaurentPolynomial.eval₂_C]
    rw [hC]
    rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · rw [hm, ← two_mul, zpow_mul, zpow_mul]
      have h1 : ((-1 : ℂ) ^ (2 : ℤ)) = 1 := by norm_num
      have h2 : ((-1 : ℤˣ) ^ (2 : ℤ)) = 1 := by decide
      rw [h1, h2, one_zpow, one_zpow, Units.val_one, mul_one, mul_one]
    · rw [hm, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul, zpow_add, zpow_mul]
      have h1 : ((-1 : ℂ) ^ (2 : ℤ)) = 1 := by norm_num
      have h2 : ((-1 : ℤˣ) ^ (2 : ℤ)) = 1 := by decide
      rw [h1, h2, one_zpow, one_zpow, one_mul, one_mul, zpow_one, zpow_one]
      push_cast; ring
  | add f g hf hg =>
    rw [map_add, Int.cast_add, ← hf, ← hg, AddMonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring)]

/-- `Δ_K(1) = 1` for every single-cycle braid word `w`. -/
lemma laurentEvalOne_alexanderOfHOMFLY {n : ℕ} (hn : 1 ≤ n) {w : BraidWord n}
    (hCyc : IsSingleCycle (wordPerm w)) :
    laurentEvalUnit 1 (alexanderOfHOMFLY (homflyBraid w)) = 1 := by
  unfold alexanderOfHOMFLY
  rw [Finsupp.sum, map_sum]
  have hzSq : laurentEvalUnit 1 (LaurentPolynomial.T 1 - 2 + LaurentPolynomial.T (-1)) = 0 := by
    simp [map_add, map_sub, map_ofNat, laurentEvalUnit_T]
  rw [Finset.sum_eq_single (0 : ℤ)]
  · simp only [Int.zero_emod, le_refl, and_self, ↓reduceIte, Int.zero_ediv, Int.toNat_zero,
      pow_zero, zsmul_eq_mul, mul_one, map_intCast]
    rw [← laurentEvalUnit_one_eq_sum]
    have h1 := homflyEvalA_one_coeff_zero hn hCyc
    rwa [homflyEvalA, laurentMapRingHom_coeff] at h1
  · intro k _ hk
    by_cases hcond : k % 2 = 0 ∧ 0 ≤ k
    · simp only [hcond, and_self, ↓reduceIte, zsmul_eq_mul, map_mul, map_pow, hzSq]
      have hpos : (k / 2).toNat ≠ 0 := by omega
      rw [zero_pow hpos, mul_zero]
    · simp only [hcond, ↓reduceIte, map_zero]
  · intro h0
    have hcz : (homflyBraid w).coeff 0 = 0 := Finsupp.notMem_support_iff.mp h0
    have h1 := homflyEvalA_one_coeff_zero hn hCyc
    have h2 : (homflyEvalA 1 (homflyBraid w)).coeff 0 = laurentEvalUnit 1 ((homflyBraid w).coeff 0) :=
      laurentMapRingHom_coeff _ _ _
    rw [hcz, RingHom.map_zero] at h2
    omega

/-- `Δ_K(-1) ≡ 1 (mod 4)` for every single-cycle braid word `w`. -/
lemma alexanderOfHOMFLY_eval_neg_one_mod_four {n : ℕ} (hn : 1 ≤ n) {w : BraidWord n}
    (hCyc : IsSingleCycle (wordPerm w)) :
    laurentEvalNegOne (alexanderOfHOMFLY (homflyBraid w)) % 4 = 1 := by
  rw [← laurentEvalUnit_neg_one_eq_negOne]
  unfold alexanderOfHOMFLY
  rw [Finsupp.sum, map_sum]
  have hzSq : laurentEvalUnit (-1) (LaurentPolynomial.T 1 - 2 + LaurentPolynomial.T (-1)) = -4 := by
    simp [map_add, map_sub, map_ofNat, laurentEvalUnit_T]
  -- Split off k = 0
  have hsum : (∑ k ∈ (homflyBraid w).coeff.support,
      laurentEvalUnit (-1) (if k % 2 = 0 ∧ 0 ≤ k then
        ((homflyBraid w).coeff k).coeff.sum (fun _ c => c) •
          (LaurentPolynomial.T 1 - 2 + LaurentPolynomial.T (-1)) ^ (k / 2).toNat else 0)) -
      1 = 4 * ∑ k ∈ (homflyBraid w).coeff.support.erase 0,
        if k % 2 = 0 ∧ 0 ≤ k then
          (((homflyBraid w).coeff k).coeff.sum fun _ c => c) * (-1) * (-4) ^ ((k / 2).toNat - 1)
        else 0 := by
    have h0mem : (0 : ℤ) ∈ (homflyBraid w).coeff.support := by
      rw [Finsupp.mem_support_iff]
      intro h0
      have h1 := homflyEvalA_one_coeff_zero hn hCyc
      have h2 : (homflyEvalA 1 (homflyBraid w)).coeff 0 = laurentEvalUnit 1 ((homflyBraid w).coeff 0) :=
        laurentMapRingHom_coeff _ _ _
      rw [h0, RingHom.map_zero] at h2
      omega
    rw [← Finset.add_sum_erase _ _ h0mem]
    have h0term : laurentEvalUnit (-1) (if (0 : ℤ) % 2 = 0 ∧ 0 ≤ (0 : ℤ) then
        ((homflyBraid w).coeff 0).coeff.sum (fun _ c => c) •
          (LaurentPolynomial.T 1 - 2 + LaurentPolynomial.T (-1)) ^ ((0 : ℤ) / 2).toNat else 0) = 1 := by
      simp only [Int.zero_emod, le_refl, and_self, ↓reduceIte, Int.zero_ediv, Int.toNat_zero,
        pow_zero, zsmul_eq_mul, mul_one, map_intCast, ← laurentEvalUnit_one_eq_sum]
      have h1 := homflyEvalA_one_coeff_zero hn hCyc
      rwa [homflyEvalA, laurentMapRingHom_coeff] at h1
    rw [h0term, add_sub_cancel_left, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkne : k ≠ 0 := (Finset.mem_erase.mp hk).1
    by_cases hcond : k % 2 = 0 ∧ 0 ≤ k
    · simp only [hcond, and_self, ↓reduceIte, zsmul_eq_mul, map_mul, map_intCast, map_pow, hzSq]
      have hpos : 1 ≤ (k / 2).toNat := by omega
      have hpow : (-4 : ℤ) ^ (k / 2).toNat = (-4) * (-4) ^ ((k / 2).toNat - 1) := by
        conv_lhs => rw [← Nat.succ_pred_eq_of_pos (by omega : 0 < (k / 2).toNat), pow_succ']
        rfl
      rw [hpow, Int.cast_id]; ring
    · simp only [hcond, ↓reduceIte, map_zero, mul_zero]
  omega

/-- Every closed single-cycle braid has odd determinant `det(K)` (hence `1 ≤ det(K)`). -/
lemma odd_knotDet_of_braid (hWD : HOMFLYIsotopyInvariance) {K : Circle → S3} {n : ℕ} (hn : 1 ≤ n)
    {w : BraidWord n} (hCyc : IsSingleCycle (wordPerm w))
    (hIso : OrientedAmbientIsotopic K (closedBraidKnotMap w)) :
    Odd (knotDet K) := by
  rw [knotDet, alexanderPolyKnot_eq hWD hCyc hIso]
  have hmod := alexanderOfHOMFLY_eval_neg_one_mod_four hn hCyc
  refine ⟨(laurentEvalNegOne (alexanderOfHOMFLY (homflyBraid w))).natAbs / 2, ?_⟩
  omega

/-- `V_K(1) = 1` for every knot represented by a single-cycle braid word. -/
lemma jonesEvalKnot_one_of_braid (hWD : HOMFLYIsotopyInvariance) {K : Circle → S3} {n : ℕ}
    (hn : 1 ≤ n) {w : BraidWord n} (hCyc : IsSingleCycle (wordPerm w))
    (hIso : OrientedAmbientIsotopic K (closedBraidKnotMap w)) :
    jonesEvalKnot K 1 = 1 := by
  rw [jonesEvalKnot_eq hWD hCyc hIso, laurentEvalC_one]
  suffices h : laurentEvalUnit 1 (jonesOfHOMFLY (homflyBraid w)) = 1 by rw [h]; norm_num
  unfold jonesOfHOMFLY
  rw [Finsupp.sum, map_sum]
  have hzSq : laurentEvalUnit 1 (LaurentPolynomial.T 1 - 2 + LaurentPolynomial.T (-1)) = 0 := by
    simp [map_add, map_sub, map_ofNat, laurentEvalUnit_T]
  rw [Finset.sum_eq_single (0 : ℤ)]
  · simp only [Int.zero_emod, le_refl, and_self, ↓reduceIte, Int.zero_ediv, Int.toNat_zero,
      pow_zero, mul_one]
    have h1 := homflyEvalA_one_coeff_zero hn hCyc
    rwa [homflyEvalA, laurentMapRingHom_coeff] at h1
  · intro k _ hk
    by_cases hcond : k % 2 = 0 ∧ 0 ≤ k
    · simp only [hcond, and_self, ↓reduceIte, map_mul, map_pow, hzSq]
      rw [zero_pow (by omega : (k / 2).toNat ≠ 0), mul_zero]
    · simp only [hcond, ↓reduceIte, map_zero]
  · intro h0
    have hcz : (homflyBraid w).coeff 0 = 0 := Finsupp.notMem_support_iff.mp h0
    have h1 := homflyEvalA_one_coeff_zero hn hCyc
    have h2 : (homflyEvalA 1 (homflyBraid w)).coeff 0 = laurentEvalUnit 1 ((homflyBraid w).coeff 0) :=
      laurentMapRingHom_coeff _ _ _
    rw [hcz, RingHom.map_zero] at h2
    omega

/-- `V_K(-1) = Δ_K(-1)` for every knot represented by a single-cycle braid word. -/
lemma jonesEvalKnot_neg_one_of_braid (hWD : HOMFLYIsotopyInvariance) {K : Circle → S3} {n : ℕ}
    (hn : 1 ≤ n) {w : BraidWord n} (hCyc : IsSingleCycle (wordPerm w))
    (hIso : OrientedAmbientIsotopic K (closedBraidKnotMap w)) :
    jonesEvalKnot K (-1) = (laurentEvalNegOne (alexanderPolyKnot K) : ℂ) := by
  rw [jonesEvalKnot_eq hWD hCyc hIso, alexanderPolyKnot_eq hWD hCyc hIso, laurentEvalC_neg_one]
  congr 1
  rw [← laurentEvalUnit_neg_one_eq_negOne, ← laurentEvalUnit_neg_one_eq_negOne]
  unfold jonesOfHOMFLY alexanderOfHOMFLY
  rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hcond : k % 2 = 0 ∧ 0 ≤ k
  · simp only [hcond, and_self, ↓reduceIte, map_mul, zsmul_eq_mul, map_intCast]
    congr 1
    rw [← laurentEvalUnit_one_eq_sum]
    have heq := congrArg (fun p : LaurentPolynomial ℤ => p.coeff k) (homflyEvalA_neg_one_eq_one hn hCyc)
    simpa only [homflyEvalA, laurentMapRingHom_coeff, Int.cast_id] using heq
  · simp only [hcond, ↓reduceIte]

/-- At `q² = -1`, evaluating the HOMFLY slice `P_{cl(w)}(a, q)` at `a = 1` recovers `Δ_{cl(w)}(-1)`. -/
lemma homflySlice_eval_one_of_sq_neg_one {n : ℕ} (hn : 1 ≤ n) {w : BraidWord n}
    (hCyc : IsSingleCycle (wordPerm w)) {q : ℂ} (hq : q ^ 2 = -1) :
    (homflySliceAt (homflyBraid w) q).coeff.sum (fun _ c => c) =
      (laurentEvalNegOne (alexanderOfHOMFLY (homflyBraid w)) : ℂ) := by
  have hq0 : q ≠ 0 := by intro h; rw [h] at hq; norm_num at hq
  have hsq : (q - q⁻¹) ^ 2 = -4 := by
    have hqi : q⁻¹ = -q := inv_eq_of_mul_eq_one_right (by linear_combination -hq)
    rw [hqi]; linear_combination 4 * hq
  let evalC1 : LaurentPolynomial ℂ →+* ℂ := LaurentPolynomial.eval₂ (RingHom.id ℂ) 1
  have hevalC1 : ∀ p : LaurentPolynomial ℂ, evalC1 p = p.coeff.sum fun _ c => c := by
    intro p
    induction p using LaurentPolynomial.induction_on' with
    | C_mul_T k c =>
      rw [laurent_C_mul_T_coeff, Finsupp.sum_single_index (by simp), map_mul]
      simp [evalC1, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T]
    | add f g hf hg =>
      rw [map_add, hf, hg, AddMonoidAlgebra.coeff_add,
        Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)]
  rw [← hevalC1, ← laurentEvalUnit_neg_one_eq_negOne]
  unfold homflySliceAt alexanderOfHOMFLY
  rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hsupp := homflyBraid_z_support hn hCyc k (Finsupp.mem_support_iff.mp hk)
  simp only [hsupp, and_self, ↓reduceIte, map_mul, zsmul_eq_mul, map_intCast, map_pow, Int.cast_mul]
  have h1 : evalC1 (AddMonoidAlgebra.ofCoeff (((homflyBraid w).coeff k).coeff.mapRange
      (Int.cast : ℤ → ℂ) Int.cast_zero)) =
      ((((homflyBraid w).coeff k).coeff.sum fun _ c => c : ℤ) : ℂ) := by
    rw [hevalC1, AddMonoidAlgebra.coeff_ofCoeff, Finsupp.sum_mapRange_index (fun _ => rfl)]
    simp only [Finsupp.sum, Int.cast_sum]
  have h2 : evalC1 (LaurentPolynomial.C ((q - q⁻¹) ^ k)) = (q - q⁻¹) ^ k := by
    simp [evalC1, LaurentPolynomial.eval₂_C]
  have hzSq : laurentEvalUnit (-1) (LaurentPolynomial.T 1 - 2 + LaurentPolynomial.T (-1)) = -4 := by
    simp [map_add, map_sub, map_ofNat, laurentEvalUnit_T]
  rw [h1, h2, hzSq]
  congr 1
  have hk2 : k = 2 * ((k / 2).toNat : ℤ) := by omega
  conv_lhs => rw [hk2, zpow_mul, zpow_natCast]
  have : ((q - q⁻¹) ^ (2 : ℤ)) = -4 := by simpa using hsq
  rw [this]; norm_cast

/-- Involution `t ↦ t⁻¹` on `LaurentPolynomial ℤ`. -/
noncomputable def laurentInvert : LaurentPolynomial ℤ →+* LaurentPolynomial ℤ :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C) ⟨LaurentPolynomial.T (-1), LaurentPolynomial.T 1,
    by rw [← LaurentPolynomial.T_add]; simp, by rw [← LaurentPolynomial.T_add]; simp⟩

lemma laurentInvert_T (k : ℤ) : laurentInvert (LaurentPolynomial.T k) = LaurentPolynomial.T (-k) := by
  unfold laurentInvert
  rw [LaurentPolynomial.eval₂_T]
  let u : (LaurentPolynomial ℤ)ˣ :=
    ⟨LaurentPolynomial.T (-1), LaurentPolynomial.T 1,
      by rw [← LaurentPolynomial.T_add]; simp, by rw [← LaurentPolynomial.T_add]; simp⟩
  change ((u ^ k : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = LaurentPolynomial.T (-k)
  cases k with
  | ofNat m =>
    change ((u ^ (m : ℤ) : (LaurentPolynomial ℤ)ˣ) : LaurentPolynomial ℤ) = LaurentPolynomial.T (-(m : ℤ))
    rw [zpow_natCast, Units.val_pow_eq_pow_val]
    induction m with
    | zero => change (1 : LaurentPolynomial ℤ) = LaurentPolynomial.T 0; exact LaurentPolynomial.T_zero.symm
    | succ m ih =>
      rw [pow_succ, ih]
      change LaurentPolynomial.T _ * LaurentPolynomial.T (-1) = _
      rw [← LaurentPolynomial.T_add]; exact congrArg LaurentPolynomial.T (by omega)
  | negSucc m =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    change (LaurentPolynomial.T 1) ^ (m + 1) = LaurentPolynomial.T (-Int.negSucc m)
    induction m with
    | zero => simp [Int.negSucc_eq]
    | succ m ih =>
      rw [pow_succ, ih, ← LaurentPolynomial.T_add]
      exact congrArg LaurentPolynomial.T (by simp [Int.negSucc_eq])

lemma laurentInvert_alexanderOfHOMFLY (P : HomflyRing) :
    laurentInvert (alexanderOfHOMFLY P) = alexanderOfHOMFLY P := by
  unfold alexanderOfHOMFLY
  rw [Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · rw [zsmul_eq_mul, map_mul, map_intCast, map_pow]
    have hz : laurentInvert (LaurentPolynomial.T 1 - 2 + LaurentPolynomial.T (-1)) =
        LaurentPolynomial.T 1 - 2 + LaurentPolynomial.T (-1) := by
      simp [map_add, map_sub, map_ofNat, laurentInvert_T]; ring
    rw [hz]
  · simp

/-- Uniqueness of symmetric normalized Alexander polynomials from their principal ideal in `ℤ[t, t⁻¹]`. -/
lemma alexanderPoly_unique_of_span_eq {P₁ P₂ : LaurentPolynomial ℤ}
    (hsym1 : laurentInvert P₁ = P₁) (hsym2 : laurentInvert P₂ = P₂)
    (heval1 : laurentEvalUnit 1 P₁ = 1) (heval2 : laurentEvalUnit 1 P₂ = 1)
    (hspan : Ideal.span ({P₁} : Set (LaurentPolynomial ℤ)) = Ideal.span ({P₂} : Set (LaurentPolynomial ℤ))) :
    P₁ = P₂ := by
  have h1mem : P₁ ∈ Ideal.span ({P₂} : Set (LaurentPolynomial ℤ)) := by
    rw [← hspan]; exact Ideal.subset_span rfl
  have h2mem : P₂ ∈ Ideal.span ({P₁} : Set (LaurentPolynomial ℤ)) := by
    rw [hspan]; exact Ideal.subset_span rfl
  rcases Ideal.mem_span_singleton.mp h2mem with ⟨u, hu⟩
  rcases Ideal.mem_span_singleton.mp h1mem with ⟨v, hv⟩
  have hP1ne : P₁ ≠ 0 := fun h => by rw [h, map_zero] at heval1; norm_num at heval1
  have huv : u * v = 1 := by
    have hmul : P₁ * (u * v) = P₁ * 1 := by linear_combination -hv - v * hu
    exact mul_left_cancel₀ hP1ne hmul
  -- Any unit u of ℤ[t, t⁻¹] has the form c • T k (by comparing min and max degree of u and v)
  have hu_ne : u ≠ 0 := fun h => by rw [h, zero_mul] at huv; norm_num at huv
  have hv_ne : v ≠ 0 := fun h => by rw [h, mul_zero] at huv; norm_num at huv
  have husupp : u.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (fun h => hu_ne (AddMonoidAlgebra.ext h))
  have hvsupp : v.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (fun h => hv_ne (AddMonoidAlgebra.ext h))
  let amax := u.coeff.support.max' husupp
  let amin := u.coeff.support.min' husupp
  let bmax := v.coeff.support.max' hvsupp
  let bmin := v.coeff.support.min' hvsupp
  have hmax_nz : (u * v).coeff (amax + bmax) ≠ 0 := by
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    rw [Finset.sum_eq_single amax]
    · rw [Finsupp.sum, Finset.sum_eq_single bmax]
      · simp only [↓reduceIte]
        exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.max'_mem _ husupp))
          (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hvsupp))
      · intro m₂ _ hne; simp [show amax + m₂ ≠ amax + bmax by omega]
      · intro h; exact False.elim (h (Finset.max'_mem _ hvsupp))
    · intro m₁ hm₁ hne
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun m₂ hm₂ => ?_
      have h1 := Finset.le_max' _ _ hm₁
      have h2 := Finset.le_max' _ _ hm₂
      have hne' : m₁ + m₂ ≠ amax + bmax := by omega
      simp [hne']
    · intro h; exact False.elim (h (Finset.max'_mem _ husupp))
  have hmin_nz : (u * v).coeff (amin + bmin) ≠ 0 := by
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum]
    rw [Finset.sum_eq_single amin]
    · rw [Finsupp.sum, Finset.sum_eq_single bmin]
      · simp only [↓reduceIte]
        exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.min'_mem _ husupp))
          (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hvsupp))
      · intro m₂ _ hne; simp [show amin + m₂ ≠ amin + bmin by omega]
      · intro h; exact False.elim (h (Finset.min'_mem _ hvsupp))
    · intro m₁ hm₁ hne
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun m₂ hm₂ => ?_
      have h1 := Finset.min'_le _ _ hm₁
      have h2 := Finset.min'_le _ _ hm₂
      have hne' : m₁ + m₂ ≠ amin + bmin := by omega
      simp [hne']
    · intro h; exact False.elim (h (Finset.min'_mem _ husupp))
  have hmax0 : amax + bmax = 0 := by
    by_contra hne; apply hmax_nz; rw [huv, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
    simp [Ne.symm hne]
  have hmin0 : amin + bmin = 0 := by
    by_contra hne; apply hmin_nz; rw [huv, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
    simp [Ne.symm hne]
  have hle_a : amin ≤ amax := Finset.min'_le _ _ (Finset.max'_mem _ husupp)
  have hle_b : bmin ≤ bmax := Finset.min'_le _ _ (Finset.max'_mem _ hvsupp)
  have ha_eq : amin = amax := by omega
  have hu_mono : u = LaurentPolynomial.C (u.coeff amax) * LaurentPolynomial.T amax := by
    ext j
    rw [laurent_C_mul_T_coeff]
    by_cases hj : j = amax
    · subst hj; simp [Finsupp.single_eq_same]
    · simp only [Finsupp.single_apply, Ne.symm hj, ↓reduceIte]
      by_contra hnz
      have hmem : j ∈ u.coeff.support := Finsupp.mem_support_iff.mpr hnz
      have h1 : amin ≤ j := Finset.min'_le _ _ hmem
      have h2 : j ≤ amax := Finset.le_max' _ _ hmem
      omega
  have hc1 : u.coeff amax = 1 := by
    have h := congrArg (laurentEvalUnit 1) hu
    rw [heval2, map_mul, heval1, one_mul, hu_mono, map_mul, laurentEvalUnit_T, one_zpow,
      Units.val_one, mul_one] at h
    simpa [laurentEvalUnit, LaurentPolynomial.eval₂_C] using h.symm
  rw [hc1, map_one, one_mul] at hu_mono
  rw [hu_mono] at hu
  -- Apply laurentInvert to hu: P₂ = T(-amax) * P₁
  have hinv := congrArg laurentInvert hu
  rw [hsym2, map_mul, hsym1, laurentInvert_T] at hinv
  have hT_eq : LaurentPolynomial.T amax = LaurentPolynomial.T (-amax) :=
    mul_left_cancel₀ hP1ne (by rw [← hu, hinv])
  have hk0 : amax = 0 := by
    have := congrArg (fun p : LaurentPolynomial ℤ => p.coeff amax) hT_eq
    simp only [LaurentPolynomial.T_apply, ↓reduceIte] at this
    by_contra hne
    have hne' : -amax ≠ amax := by omega
    simp [hne'] at this
  rw [hk0, LaurentPolynomial.T_zero, mul_one] at hu
  exact hu.symm

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid
