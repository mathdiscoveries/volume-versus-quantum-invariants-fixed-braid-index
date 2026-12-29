/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.HeckeHomfly
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.SingularKnots

/-!
# Vassiliev invariants and the lower central series (Lemma 3.6)

`pureLCS n k` is the lower central series of the pure braid group `Pₙ`, with `pureLCS n 0 = Pₙ`. For `n ≥ 3`
none of its terms lies in the centre of `Bₙ`. Given `ArtinBraidClosureInvariance`, multiplying a braid by an
element of `pureLCS n v` keeps every rational Vassiliev invariant of order at most `v` of the closure, when
the closure is a knot.
-/

@[expose] public section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid

open CategoryTheory MeasureTheory
open scoped commutatorElement CategoryTheory.MonoidalCategory CategoryTheory.Limits Classical LaurentPolynomial BigOperators

/-! ## 1. The lower central series of the pure braid group -/

/-- Lower central series of `Pₙ = pureBraidSubgroup n` inside `Bₙ`:
`pureLCS n 0 = Pₙ`, `pureLCS n (k + 1) = ⁅pureLCS n k, Pₙ⁆`. -/
noncomputable def pureLCS (n : ℕ) : ℕ → Subgroup (BraidGroup n)
  | 0 => pureBraidSubgroup n
  | k + 1 => ⁅pureLCS n k, pureBraidSubgroup n⁆

lemma pureLCS_normal (n k : ℕ) : (pureLCS n k).Normal := by
  induction k with
  | zero => exact MonoidHom.normal_ker _
  | succ k ih =>
    have := ih
    have : (pureBraidSubgroup n).Normal := MonoidHom.normal_ker _
    exact Subgroup.commutator_normal _ _

lemma pureLCS_le_pure (n k : ℕ) : pureLCS n k ≤ pureBraidSubgroup n := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [pureLCS, Subgroup.commutator_le]
    intro a ha b hb
    exact mul_mem (mul_mem (mul_mem (ih ha) hb) (inv_mem (ih ha))) (inv_mem hb)

/-! ## 2. The reduced Burau representation of `B₃` at `t = -1` and non-centrality -/

/-- Reduced Burau matrices of `σ₁, σ₂` at `t = -1`. -/
def redBurauGen3 (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℤ :=
  if i.val = 0 then !![1, 1; 0, 1] else !![1, 0; -1, 1]

/-- Inverses of the matrices `redBurauGen3`. -/
def redBurauGenInv3 (i : Fin 2) : Matrix (Fin 2) (Fin 2) ℤ :=
  if i.val = 0 then !![1, -1; 0, 1] else !![1, 0; 1, 1]

/-- The matrices `redBurauGen3` as units. -/
def redBurauUnit3 (i : Fin 2) : (Matrix (Fin 2) (Fin 2) ℤ)ˣ where
  val := redBurauGen3 i
  inv := redBurauGenInv3 i
  val_inv := by fin_cases i <;> decide
  inv_val := by fin_cases i <;> decide

/-- Reduced Burau representation `ρ : B₃ →* GL₂(ℤ)` at `t = -1`:
`ρ(σ₁) = [[1, 1], [0, 1]]`, `ρ(σ₂) = [[1, 0], [-1, 1]]`. -/
noncomputable def redBurauHom3 : BraidGroup 3 →* (Matrix (Fin 2) (Fin 2) ℤ)ˣ :=
  PresentedGroup.toGroup (rels := braidRels 3) (f := redBurauUnit3) (by
    rintro r (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · fin_cases i <;> fin_cases j <;> simp at hij
      simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [mul_inv_eq_one]; apply Units.ext; decide
    · fin_cases i <;> fin_cases j <;> simp at hij)

lemma redBurauHom3_sigma (i : Fin 2) :
    redBurauHom3 (sigma (n := 3) i) = redBurauUnit3 i := by
  simp [redBurauHom3, sigma]

/-- The reduced Burau matrices of `B₃` at `t = -1` have determinant one. -/
private lemma det_redBurauHom3 (x : BraidGroup 3) : (redBurauHom3 x).val.det = 1 := by
  rcases braidOf_surjective 3 x with ⟨w, rfl⟩
  induction w with
  | nil => rw [show braidOf ([] : BraidWord 3) = 1 from rfl]; simp
  | cons y ys ih =>
    rcases y with ⟨i, b⟩
    rw [braidOf_cons, map_mul, Units.val_mul, Matrix.det_mul, ih, mul_one]
    have hi : redBurauHom3 (sigma (n := 3) i) = redBurauUnit3 i := redBurauHom3_sigma i
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, map_inv, hi]
      change (redBurauGenInv3 i).det = 1
      revert i; decide
    · simp only [↓reduceIte, hi]
      change (redBurauGen3 i).det = 1
      revert i; decide

/-- The differences of coordinates intertwine the unreduced and the reduced Burau matrices. -/
private lemma redBurau_intertwine (x : BraidGroup 3) :
    (!![0, 1, -1; 1, -1, 0] : Matrix (Fin 2) (Fin 3) ℤ) * (burauHomR negOneUnit 3 x).val =
      (redBurauHom3 x).val * !![0, 1, -1; 1, -1, 0] := by
  rcases braidOf_surjective 3 x with ⟨w, rfl⟩
  induction w with
  | nil => rw [show braidOf ([] : BraidWord 3) = 1 from rfl]; simp
  | cons y ys ih =>
    rcases y with ⟨i, b⟩
    have hi : redBurauHom3 (sigma (n := 3) i) = redBurauUnit3 i := redBurauHom3_sigma i
    have hstep : (!![0, 1, -1; 1, -1, 0] : Matrix (Fin 2) (Fin 3) ℤ) *
        (burauHomR negOneUnit 3 (if b then sigma i else (sigma i)⁻¹)).val =
        (redBurauHom3 (if b then sigma i else (sigma i)⁻¹)).val * !![0, 1, -1; 1, -1, 0] := by
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, map_inv, hi, burauHomR_sigma]
        change _ * burauGenInvMat negOneUnit i = redBurauGenInv3 i * _
        clear hi; revert i; decide
      · simp only [↓reduceIte, hi, burauHomR_sigma]
        change _ * burauGenMat negOneUnit i = redBurauGen3 i * _
        clear hi; revert i; decide
    rw [braidOf_cons, map_mul, map_mul, Units.val_mul, Units.val_mul, ← Matrix.mul_assoc, hstep,
      Matrix.mul_assoc, ih, Matrix.mul_assoc]

/-- A 3-braid that becomes trivial in `Bₙ` has trivial reduced Burau matrix. -/
private lemma redBurau_eq_one_of_embed {n : ℕ} (hn : 3 ≤ n) {x : BraidGroup 3}
    (hx : embedBraid hn x = 1) : (redBurauHom3 x).val = 1 := by
  have hB : (burauHomR negOneUnit 3 x).val = 1 := by
    ext i j
    have h := burauHomR_embedBraid negOneUnit hn x ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
    rw [hx, map_one, Units.val_one] at h
    simp only [i.isLt, j.isLt, ↓reduceDIte] at h
    rw [← h]
    simp [Matrix.one_apply, Fin.ext_iff]
  have h1 := redBurau_intertwine x
  rw [hB, Matrix.mul_one] at h1
  have h2 := congrArg (· * (!![0, 1; 0, 0; -1, 0] : Matrix (Fin 3) (Fin 2) ℤ)) h1
  have hC : (!![0, 1, -1; 1, -1, 0] : Matrix (Fin 2) (Fin 3) ℤ) *
      (!![0, 1; 0, 0; -1, 0] : Matrix (Fin 3) (Fin 2) ℤ) = 1 := by decide
  simp only [Matrix.mul_assoc, hC, Matrix.mul_one] at h2
  exact h2.symm

/-- The iterated commutators `[…[[σ₁², σ₂²], σ₂²], …, σ₂²]` in `B₃`. -/
private noncomputable def iterComm3 : ℕ → BraidGroup 3
  | 0 => sigma (n := 3) (0 : Fin 2) ^ (2 : ℕ)
  | k + 1 => ⁅iterComm3 k, sigma (n := 3) (1 : Fin 2) ^ (2 : ℕ)⁆

/-- For W in SL(2,ℤ) with upper right entry q, the commutator of W with `[[1, 0], [-2, 1]]` has upper right entry 2q². -/
private lemma commutator_upper_right (W U : (Matrix (Fin 2) (Fin 2) ℤ)ˣ) (hdet : W.val.det = 1)
    (hU : U.val = !![1, 0; -2, 1]) (hU' : (U⁻¹).val = !![1, 0; 2, 1]) :
    (⁅W, U⁆).val 0 1 = 2 * W.val 0 1 ^ 2 := by
  have hinv : (W⁻¹).val = W.val.adjugate := by
    calc (W⁻¹).val = (W⁻¹).val * (W.val * W.val.adjugate) := by
          rw [Matrix.mul_adjugate, hdet, one_smul, Matrix.mul_one]
      _ = W.val.adjugate := by rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [commutatorElement_def, Units.val_mul, Units.val_mul, Units.val_mul, hinv, hU, hU',
    Matrix.adjugate_fin_two]
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The iterated commutators have a non-zero upper right entry in the reduced Burau matrix. -/
private lemma iterComm3_entry_ne_zero (k : ℕ) : (redBurauHom3 (iterComm3 k)).val 0 1 ≠ 0 := by
  induction k with
  | zero =>
    rw [iterComm3, map_pow, redBurauHom3_sigma, Units.val_pow_eq_pow_val]
    decide
  | succ k ih =>
    have hU : (redBurauUnit3 1 ^ (2 : ℕ)).val = !![1, 0; -2, 1] := by
      rw [Units.val_pow_eq_pow_val]; decide
    have hU' : ((redBurauUnit3 1 ^ (2 : ℕ))⁻¹).val = !![1, 0; 2, 1] := by
      rw [← inv_pow, Units.val_pow_eq_pow_val]; decide
    rw [iterComm3, map_commutatorElement, map_pow, redBurauHom3_sigma,
      commutator_upper_right _ _ (det_redBurauHom3 _) hU hU']
    exact mul_ne_zero two_ne_zero (pow_ne_zero 2 ih)

/-- Squares of the Artin generators are pure braids. -/
private lemma sigma_sq_mem_pure {n : ℕ} (i : Fin (n - 1)) :
    sigma i ^ (2 : ℕ) ∈ pureBraidSubgroup n := by
  rw [pureBraidSubgroup, MonoidHom.mem_ker, map_pow, braidPermHom_sigma, sq]
  exact Equiv.swap_mul_self _ _

/-- The iterated commutators, embedded in `Bₙ`, lie in the lower central series of `Pₙ`. -/
private lemma embed_iterComm3_mem {n : ℕ} (hn : 3 ≤ n) (k : ℕ) :
    embedBraid hn (iterComm3 k) ∈ pureLCS n k := by
  induction k with
  | zero =>
    rw [iterComm3, map_pow, embedBraid_sigma]
    exact sigma_sq_mem_pure _
  | succ k ih =>
    rw [iterComm3, map_commutatorElement, map_pow, embedBraid_sigma]
    exact Subgroup.commutator_mem_commutator ih (sigma_sq_mem_pure _)

/-- Non-centrality of `pureLCS n v` for all `n ≥ 3`, `v : ℕ`, by iterated commutators with `σ₂²`. -/
lemma lemma_3_6_pureLCS_noncentral {n : ℕ} (hn : 3 ≤ n) (v : ℕ) :
    ¬ (pureLCS n v ≤ Subgroup.center (BraidGroup n)) := by
  intro hle
  have hc := Subgroup.mem_center_iff.mp (hle (embed_iterComm3_mem hn v))
    (embedBraid hn (sigma (n := 3) (1 : Fin 2) ^ (2 : ℕ)))
  have h1 : embedBraid hn (iterComm3 (v + 1)) = 1 := by
    rw [iterComm3, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm]
    exact hc.symm
  apply iterComm3_entry_ne_zero (v + 1)
  rw [redBurau_eq_one_of_embed hn h1]
  rfl

/-! ## 3. The Coxeter presentation of the symmetric group -/

/-- Representatives `s_m s_{m-1} ⋯ s_{m-k+1}` of the cosets in the Coxeter group. -/
private def cosetRep {G : Type*} [Group G] (s : ℕ → G) (m : ℕ) : ℕ → G
  | 0 => 1
  | k + 1 => cosetRep s m k * s (m - k)

/-- A generator far below all letters of a coset representative commutes with it. -/
private lemma cosetRep_comm {G : Type*} [Group G] (s : ℕ → G) (m : ℕ)
    (hcm : ∀ i j, i + 2 ≤ j → j ≤ m → s i * s j = s j * s i) (j : ℕ) :
    ∀ r, (∀ u < r, j + 2 ≤ m - u) → cosetRep s m r * s j = s j * cosetRep s m r := by
  intro r
  induction r with
  | zero => intro _; simp [cosetRep]
  | succ r ih =>
    intro h
    rw [cosetRep, mul_assoc, ← hcm j (m - r) (h r (Nat.lt_succ_self r)) (Nat.sub_le _ _),
      ← mul_assoc, ih (fun u hu => h u (Nat.lt_succ_of_lt hu)), mul_assoc]

/-- A generator above the last letter of a coset representative passes it with index lowered by one. -/
private lemma cosetRep_slide {G : Type*} [Group G] (s : ℕ → G) (m : ℕ)
    (hbr : ∀ i, i + 1 ≤ m → s i * s (i + 1) * s i = s (i + 1) * s i * s (i + 1))
    (hcm : ∀ i j, i + 2 ≤ j → j ≤ m → s i * s j = s j * s i) (j : ℕ) (hj : j + 1 ≤ m) :
    ∀ r ≤ m, m - r < j + 1 →
      cosetRep s m (r + 1) * s (j + 1) = s j * cosetRep s m (r + 1) := by
  intro r
  induction r with
  | zero => intro _ h; omega
  | succ r ih =>
    intro hr h
    by_cases hnext : m - r = j + 1
    · have h1 : m - (r + 1) = j := by omega
      have hc := cosetRep_comm s m hcm j r (fun u hu => by omega)
      rw [cosetRep, cosetRep, hnext, h1]
      calc cosetRep s m r * s (j + 1) * s j * s (j + 1)
          = cosetRep s m r * (s (j + 1) * s j * s (j + 1)) := by simp only [mul_assoc]
        _ = cosetRep s m r * s j * (s (j + 1) * s j) := by rw [← hbr j hj]; simp only [mul_assoc]
        _ = s j * (cosetRep s m r * s (j + 1) * s j) := by rw [hc]; simp only [mul_assoc]
    · rw [cosetRep, mul_assoc, hcm (m - (r + 1)) (j + 1) (by omega) hj, ← mul_assoc,
        ih (by omega) (by omega), mul_assoc]

/-- Right multiplication by a generator permutes the cosets of the listed representatives. -/
private lemma cosetRep_step {G : Type*} [Group G] (s : ℕ → G) (m : ℕ)
    (hsq : ∀ i ≤ m, s i * s i = 1)
    (hbr : ∀ i, i + 1 ≤ m → s i * s (i + 1) * s i = s (i + 1) * s i * s (i + 1))
    (hcm : ∀ i j, i + 2 ≤ j → j ≤ m → s i * s j = s j * s i) (k j : ℕ) (hk : k ≤ m + 1) (hj : j ≤ m) :
    ∃ h ∈ Subgroup.closure (s '' Set.Iio m), ∃ k' ≤ m + 1,
      cosetRep s m k * s j = h * cosetRep s m k' := by
  have hgen : ∀ i < m, s i ∈ Subgroup.closure (s '' Set.Iio m) := fun i hi =>
    Subgroup.subset_closure ⟨i, hi, rfl⟩
  by_cases h1 : j + k < m
  · exact ⟨s j, hgen j (by omega), k, hk, cosetRep_comm s m hcm j k (fun u hu => by omega)⟩
  by_cases h2 : j + k = m
  · refine ⟨1, one_mem _, k + 1, by omega, ?_⟩
    rw [one_mul, cosetRep, show m - k = j by omega]
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  by_cases h3 : j + k = m
  · refine ⟨1, one_mem _, k, by omega, ?_⟩
    rw [one_mul, cosetRep, show m - k = j by omega, mul_assoc, hsq j hj, mul_one]
  · obtain ⟨j, rfl⟩ : ∃ l, j = l + 1 := ⟨j - 1, by omega⟩
    exact ⟨s j, hgen j (by omega), k + 1, hk,
      cosetRep_slide s m hbr hcm j hj k (by omega) (by omega)⟩

/-- A group generated by `m` elements with the Coxeter relations of type `A` has at most `(m + 1)!`
elements. -/
private lemma coxeter_card_bound {G : Type*} [Group G] (s : ℕ → G) (m : ℕ)
    (hsq : ∀ i < m, s i * s i = 1)
    (hbr : ∀ i, i + 1 < m → s i * s (i + 1) * s i = s (i + 1) * s i * s (i + 1))
    (hcm : ∀ i j, i + 2 ≤ j → j < m → s i * s j = s j * s i) :
    ∃ F : Finset G, F.card ≤ (m + 1).factorial ∧
      ∀ x ∈ Subgroup.closure (s '' Set.Iio m), x ∈ F := by
  induction m with
  | zero =>
    refine ⟨{1}, by simp, fun x hx => ?_⟩
    have hemp : s '' Set.Iio 0 = ∅ := by ext; simp
    rw [hemp, Subgroup.closure_empty, Subgroup.mem_bot] at hx
    simpa using hx
  | succ m ih =>
    obtain ⟨F₀, hcard, hF₀⟩ := ih (fun i hi => hsq i (by omega)) (fun i hi => hbr i (by omega))
      (fun i j hij hj => hcm i j hij (by omega))
    have hstep := cosetRep_step s m (fun i hi => hsq i (by omega)) (fun i hi => hbr i (by omega))
      (fun i j hij hj => hcm i j hij (by omega))
    refine ⟨(F₀ ×ˢ Finset.range (m + 2)).image fun p => p.1 * cosetRep s m p.2, ?_, ?_⟩
    · calc _ ≤ (F₀ ×ˢ Finset.range (m + 2)).card := Finset.card_image_le
        _ = F₀.card * (m + 2) := by rw [Finset.card_product, Finset.card_range]
        _ ≤ (m + 1).factorial * (m + 2) := Nat.mul_le_mul_right _ hcard
        _ = (m + 1 + 1).factorial := by rw [Nat.factorial_succ (m + 1), mul_comm]
    · have hmul : ∀ x j, j < m + 1 →
          (∃ h ∈ Subgroup.closure (s '' Set.Iio m), ∃ k ≤ m + 1, x = h * cosetRep s m k) →
          ∃ h ∈ Subgroup.closure (s '' Set.Iio m), ∃ k ≤ m + 1, x * s j = h * cosetRep s m k := by
        rintro _ j hj ⟨h, hh, k, hk, rfl⟩
        obtain ⟨h', hh', k', hk', he⟩ := hstep k j hk (by omega)
        exact ⟨h * h', mul_mem hh hh', k', hk', by rw [mul_assoc, he, mul_assoc]⟩
      intro x hx
      have key : ∃ h ∈ Subgroup.closure (s '' Set.Iio m), ∃ k ≤ m + 1, x = h * cosetRep s m k := by
        induction hx using Subgroup.closure_induction_right with
        | one => exact ⟨1, one_mem _, 0, by omega, by simp [cosetRep]⟩
        | mul_right x _ y hy ihx =>
          obtain ⟨j, hj, rfl⟩ := hy
          exact hmul x j hj ihx
        | mul_inv_cancel x _ y hy ihx =>
          obtain ⟨j, hj, rfl⟩ := hy
          rw [inv_eq_of_mul_eq_one_right (hsq j hj)]
          exact hmul x j hj ihx
      obtain ⟨h, hh, k, hk, rfl⟩ := key
      exact Finset.mem_image.mpr ⟨(h, k), Finset.mem_product.mpr
        ⟨hF₀ h hh, Finset.mem_range.mpr (by omega)⟩, rfl⟩

/-- The strand permutation homomorphism is onto. -/
private lemma braidPermHom_surjective (n : ℕ) : Function.Surjective (braidPermHom n) := by
  cases n with
  | zero => exact fun π => ⟨1, Subsingleton.elim _ _⟩
  | succ m =>
    rw [← MonoidHom.range_eq_top, eq_top_iff]
    intro π _
    have hπ : π ∈ Submonoid.closure
        (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
      rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
    have hle : Submonoid.closure (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) ≤
        (braidPermHom (m + 1)).range.toSubmonoid := by
      rw [Submonoid.closure_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨sigma (n := m + 1) i, braidPermHom_sigma (n := m + 1) i⟩
    exact hle hπ

/-- The quotient of `Bₙ` by the squares of the generators has at most `n!` elements. -/
private lemma quotient_card_bound (n : ℕ) (N : Subgroup (BraidGroup n)) [N.Normal]
    (hN : ∀ i : Fin (n - 1), sigma i ^ (2 : ℕ) ∈ N) :
    ∃ F : Finset (BraidGroup n ⧸ N), F.card ≤ n.factorial ∧ ∀ q, q ∈ F := by
  let s : ℕ → BraidGroup n ⧸ N := fun i =>
    if h : i < n - 1 then QuotientGroup.mk' N (sigma ⟨i, h⟩) else 1
  have hs : ∀ i (h : i < n - 1), s i = QuotientGroup.mk' N (sigma ⟨i, h⟩) := fun i h => dite_eq_left h
  obtain ⟨F, hcard, hF⟩ := coxeter_card_bound s (n - 1)
    (fun i hi => by
      rw [hs i hi, ← map_mul, ← sq]
      exact (QuotientGroup.eq_one_iff _).mpr (hN _))
    (fun i hi => by
      rw [hs i (by omega), hs (i + 1) hi]
      simp only [← map_mul]
      rw [sigma_braid_rel _ _ rfl])
    (fun i j hij hj => by
      rw [hs i (by omega), hs j hj, ← map_mul, ← map_mul, sigma_comm_rel _ _ hij])
  refine ⟨F, ?_, fun q => hF q ?_⟩
  · cases n with
    | zero => simpa using hcard
    | succ m => simpa using hcard
  · obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N q
    rcases braidOf_surjective n x with ⟨w, rfl⟩
    induction w with
    | nil => rw [braidOf_nil, map_one]; exact one_mem _
    | cons y ys ih =>
      rcases y with ⟨i, b⟩
      have hi : QuotientGroup.mk' N (sigma i) ∈ Subgroup.closure (s '' Set.Iio (n - 1)) :=
        Subgroup.subset_closure ⟨i.val, i.isLt, hs i.val i.isLt⟩
      rw [braidOf_cons, map_mul]
      refine mul_mem ?_ ih
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, map_inv]; exact inv_mem hi
      · simpa only [↓reduceIte] using hi

/-- Coxeter presentation of `Sₙ`: `pureBraidSubgroup n = Subgroup.normalClosure {σᵢ²}`. -/
lemma pureBraidSubgroup_eq_normalClosure_sq (n : ℕ) :
    pureBraidSubgroup n =
      Subgroup.normalClosure {g : BraidGroup n | ∃ i : Fin (n - 1), g = sigma i ^ (2 : ℕ)} := by
  have : (pureBraidSubgroup n).Normal := MonoidHom.normal_ker _
  set N := Subgroup.normalClosure {g : BraidGroup n | ∃ i : Fin (n - 1), g = sigma i ^ (2 : ℕ)}
    with hNdef
  have hle : N ≤ pureBraidSubgroup n := by
    apply Subgroup.normalClosure_le_normal
    rintro g ⟨i, rfl⟩
    exact sigma_sq_mem_pure i
  refine le_antisymm ?_ hle
  obtain ⟨F, hcard, hF⟩ := quotient_card_bound n N
    (fun i => Subgroup.subset_normalClosure ⟨i, rfl⟩)
  let φ : BraidGroup n ⧸ N →* Equiv.Perm (Fin n) := QuotientGroup.lift N (braidPermHom n) hle
  have hφ : ∀ x : BraidGroup n, φ (QuotientGroup.mk x) = braidPermHom n x := fun _ => rfl
  have hsurj : Function.Surjective φ := fun π => by
    obtain ⟨x, hx⟩ := braidPermHom_surjective n π
    exact ⟨QuotientGroup.mk x, hx⟩
  let _ : Fintype (BraidGroup n ⧸ N) := ⟨F, hF⟩
  have hcardQ : Fintype.card (BraidGroup n ⧸ N) ≤ Fintype.card (Equiv.Perm (Fin n)) := by
    rw [Fintype.card_perm, Fintype.card_fin]
    exact hcard
  have hinj : Function.Injective φ := ((Fintype.bijective_iff_surjective_and_card φ).mpr
    ⟨hsurj, le_antisymm hcardQ (Fintype.card_le_of_surjective φ hsurj)⟩).1
  intro g hg
  have hg1 : braidPermHom n g = 1 := hg
  exact (QuotientGroup.eq_one_iff g).mp (hinj (by rw [hφ, hg1, map_one]))

/-! ## 4. Powers of the ideal generated by the differences `σᵢ - σᵢ⁻¹` -/

/-- The span of the products `α₀ d₁ α₁ ⋯ d_m α_m` with `dᵢ ∈ D`, in the rational group algebra. -/
private noncomputable def idealPow {G : Type*} [Group G] (D : Submodule ℚ (MonoidAlgebra ℚ G)) (m : ℕ) :
    Submodule ℚ (MonoidAlgebra ℚ G) :=
  (⊤ * D) ^ m * ⊤

private lemma top_mul_top_alg {G : Type*} [Group G] :
    (⊤ * ⊤ : Submodule ℚ (MonoidAlgebra ℚ G)) = ⊤ :=
  eq_top_iff.mpr fun x _ => by
    simpa using Submodule.mul_mem_mul (Submodule.mem_top (x := x)) (Submodule.mem_top (x := 1))

private lemma idealPow_succ {G : Type*} [Group G] (D : Submodule ℚ (MonoidAlgebra ℚ G)) (m : ℕ) :
    idealPow D (m + 1) = ⊤ * D * idealPow D m := by
  simp only [idealPow, pow_succ', mul_assoc]

private lemma top_mul_idealPow {G : Type*} [Group G] (D : Submodule ℚ (MonoidAlgebra ℚ G)) (m : ℕ) :
    ⊤ * idealPow D m = idealPow D m := by
  cases m with
  | zero => simp [idealPow, top_mul_top_alg]
  | succ m => rw [idealPow_succ, ← mul_assoc, ← mul_assoc, top_mul_top_alg]

private lemma idealPow_mul {G : Type*} [Group G] (D : Submodule ℚ (MonoidAlgebra ℚ G)) (a b : ℕ) :
    idealPow D a * idealPow D b = idealPow D (a + b) := by
  rw [idealPow, mul_assoc, top_mul_idealPow, idealPow, idealPow, ← mul_assoc, ← pow_add]

private lemma idealPow_mul_mem {G : Type*} [Group G] {D : Submodule ℚ (MonoidAlgebra ℚ G)} {m : ℕ}
    {x : MonoidAlgebra ℚ G} (hx : x ∈ idealPow D m) (y : MonoidAlgebra ℚ G) :
    x * y ∈ idealPow D m := by
  have h := Submodule.mul_mem_mul hx (Submodule.mem_top (x := y))
  rwa [idealPow, mul_assoc, top_mul_top_alg] at h

private lemma mul_idealPow_mem {G : Type*} [Group G] {D : Submodule ℚ (MonoidAlgebra ℚ G)} {m : ℕ}
    {x : MonoidAlgebra ℚ G} (hx : x ∈ idealPow D m) (y : MonoidAlgebra ℚ G) :
    y * x ∈ idealPow D m := by
  have h := Submodule.mul_mem_mul (Submodule.mem_top (x := y)) hx
  rwa [top_mul_idealPow] at h

/-- The elements `g` of the group with `g - 1` in the `m`-th power of the ideal. -/
private noncomputable def dimSubgroup {G : Type*} [Group G] (D : Submodule ℚ (MonoidAlgebra ℚ G))
    (m : ℕ) : Subgroup G where
  carrier := {g | MonoidAlgebra.of ℚ G g - 1 ∈ idealPow D m}
  one_mem' := by
    change MonoidAlgebra.of ℚ G 1 - 1 ∈ idealPow D m
    rw [map_one, sub_self]; exact zero_mem _
  mul_mem' := fun {a b} ha hb => by
    change MonoidAlgebra.of ℚ G (a * b) - 1 ∈ idealPow D m
    have h : MonoidAlgebra.of ℚ G (a * b) - 1 =
        (MonoidAlgebra.of ℚ G a - 1) * MonoidAlgebra.of ℚ G b + (MonoidAlgebra.of ℚ G b - 1) := by
      rw [map_mul]; noncomm_ring
    rw [h]
    exact add_mem (idealPow_mul_mem ha _) hb
  inv_mem' := fun {a} ha => by
    change MonoidAlgebra.of ℚ G a⁻¹ - 1 ∈ idealPow D m
    have h : MonoidAlgebra.of ℚ G a⁻¹ - 1 =
        -((MonoidAlgebra.of ℚ G a - 1) * MonoidAlgebra.of ℚ G a⁻¹) := by
      rw [sub_mul, ← map_mul, mul_inv_cancel, map_one, one_mul, neg_sub]
    rw [h]
    exact neg_mem (idealPow_mul_mem ha _)

private lemma mem_dimSubgroup {G : Type*} [Group G] {D : Submodule ℚ (MonoidAlgebra ℚ G)} {m : ℕ}
    {g : G} : g ∈ dimSubgroup D m ↔ MonoidAlgebra.of ℚ G g - 1 ∈ idealPow D m := Iff.rfl

private lemma dimSubgroup_normal {G : Type*} [Group G] (D : Submodule ℚ (MonoidAlgebra ℚ G)) (m : ℕ) :
    (dimSubgroup D m).Normal where
  conj_mem a ha b := by
    rw [mem_dimSubgroup] at ha ⊢
    have h : MonoidAlgebra.of ℚ G (b * a * b⁻¹) - 1 =
        MonoidAlgebra.of ℚ G b * (MonoidAlgebra.of ℚ G a - 1) * MonoidAlgebra.of ℚ G b⁻¹ := by
      rw [mul_sub, sub_mul, mul_one, ← map_mul, ← map_mul, ← map_mul, mul_inv_cancel, map_one]
    rw [h]
    exact idealPow_mul_mem (mul_idealPow_mem ha _) _

/-- `[a, b] - 1 = ((a - 1)(b - 1) - (b - 1)(a - 1)) a⁻¹ b⁻¹` adds the exponents of the ideal powers. -/
private lemma commutator_mem_dimSubgroup {G : Type*} [Group G] {D : Submodule ℚ (MonoidAlgebra ℚ G)}
    {k l : ℕ} {a b : G} (ha : a ∈ dimSubgroup D k) (hb : b ∈ dimSubgroup D l) :
    ⁅a, b⁆ ∈ dimSubgroup D (k + l) := by
  rw [mem_dimSubgroup] at ha hb ⊢
  have h1 : (MonoidAlgebra.of ℚ G a - 1) * (MonoidAlgebra.of ℚ G b - 1) -
      (MonoidAlgebra.of ℚ G b - 1) * (MonoidAlgebra.of ℚ G a - 1) =
      MonoidAlgebra.of ℚ G (a * b) - MonoidAlgebra.of ℚ G (b * a) := by
    rw [map_mul, map_mul]; noncomm_ring
  have h : MonoidAlgebra.of ℚ G ⁅a, b⁆ - 1 =
      ((MonoidAlgebra.of ℚ G a - 1) * (MonoidAlgebra.of ℚ G b - 1) -
        (MonoidAlgebra.of ℚ G b - 1) * (MonoidAlgebra.of ℚ G a - 1)) *
        MonoidAlgebra.of ℚ G (a⁻¹ * b⁻¹) := by
    rw [h1, sub_mul, ← map_mul, ← map_mul, show b * a * (a⁻¹ * b⁻¹) = 1 by group, map_one,
      show a * b * (a⁻¹ * b⁻¹) = ⁅a, b⁆ by rw [commutatorElement_def]; group]
  rw [h]
  refine idealPow_mul_mem (sub_mem ?_ ?_) _
  · rw [← idealPow_mul]; exact Submodule.mul_mem_mul ha hb
  · rw [add_comm, ← idealPow_mul]; exact Submodule.mul_mem_mul hb ha

/-- The span of the differences `σᵢ - σᵢ⁻¹`. -/
private noncomputable def crossDiff (n : ℕ) : Submodule ℚ (MonoidAlgebra ℚ (BraidGroup n)) :=
  Submodule.span ℚ (Set.range fun i : Fin (n - 1) =>
    MonoidAlgebra.of ℚ (BraidGroup n) (sigma i) - MonoidAlgebra.of ℚ (BraidGroup n) (sigma i)⁻¹)

/-- Pure braids are congruent to one modulo the ideal generated by the differences. -/
private lemma pure_le_dimSubgroup (n : ℕ) : pureBraidSubgroup n ≤ dimSubgroup (crossDiff n) 1 := by
  have := dimSubgroup_normal (crossDiff n) 1
  rw [pureBraidSubgroup_eq_normalClosure_sq]
  apply Subgroup.normalClosure_le_normal
  rintro _ ⟨i, rfl⟩
  change MonoidAlgebra.of ℚ (BraidGroup n) (sigma i ^ 2) - 1 ∈ idealPow (crossDiff n) 1
  have h : MonoidAlgebra.of ℚ (BraidGroup n) (sigma i ^ 2) - 1 =
      1 * (MonoidAlgebra.of ℚ (BraidGroup n) (sigma i) -
        MonoidAlgebra.of ℚ (BraidGroup n) (sigma i)⁻¹) * MonoidAlgebra.of ℚ (BraidGroup n) (sigma i) := by
    rw [one_mul, sub_mul, ← map_mul, ← map_mul, inv_mul_cancel, map_one, sq]
  rw [h, idealPow, pow_one]
  exact Submodule.mul_mem_mul (Submodule.mul_mem_mul Submodule.mem_top
    (Submodule.subset_span ⟨i, rfl⟩)) Submodule.mem_top

/-- The term `k` of the lower central series is congruent to one modulo the power `k + 1`. -/
private lemma pureLCS_le_dimSubgroup (n k : ℕ) : pureLCS n k ≤ dimSubgroup (crossDiff n) (k + 1) := by
  induction k with
  | zero => exact pure_le_dimSubgroup n
  | succ k ih =>
    rw [pureLCS, Subgroup.commutator_le]
    exact fun a ha b hb => commutator_mem_dimSubgroup (ih ha) (pure_le_dimSubgroup n hb)

/-! ## 5. Alternating sums of resolutions and Stanford's theorem -/

/-- The alternating sum, in the group algebra, of the resolutions of a singular braid. -/
private noncomputable def altResolution {n : ℕ} (m : ℕ) (α : Fin (m + 1) → BraidWord n)
    (idx : Fin m → Fin (n - 1)) : MonoidAlgebra ℚ (BraidGroup n) :=
  ∑ ε : Fin m → Bool, ((-1 : ℚ) ^ (Finset.univ.filter fun j => ε j = false).card) •
    MonoidAlgebra.of ℚ (BraidGroup n) (braidOf (resolveSingularBraid m α idx ε))

/-- The sign of a resolution splits off its first crossing. -/
private lemma sign_cons (m : ℕ) (b : Bool) (ε : Fin m → Bool) :
    (-1 : ℚ) ^ (Finset.univ.filter fun j : Fin (m + 1) =>
        (Fin.cons b ε : Fin (m + 1) → Bool) j = false).card =
      (if b then 1 else -1) * (-1 : ℚ) ^ (Finset.univ.filter fun j => ε j = false).card := by
  rw [Finset.card_filter, Fin.sum_univ_succ, pow_add, Finset.card_filter]
  cases b <;> simp

/-- Resolving the first double point of a singular braid. -/
private lemma altResolution_succ {n : ℕ} (m : ℕ) (w : BraidWord n) (α : Fin (m + 1) → BraidWord n)
    (i : Fin (n - 1)) (idx : Fin m → Fin (n - 1)) :
    altResolution (m + 1) (Fin.cons w α : Fin (m + 2) → BraidWord n)
        (Fin.cons i idx : Fin (m + 1) → Fin (n - 1)) =
      MonoidAlgebra.of ℚ (BraidGroup n) (braidOf w) *
        (MonoidAlgebra.of ℚ (BraidGroup n) (sigma i) -
          MonoidAlgebra.of ℚ (BraidGroup n) (sigma i)⁻¹) * altResolution m α idx := by
  have hres : ∀ (b : Bool) (ε : Fin m → Bool),
      MonoidAlgebra.of ℚ (BraidGroup n) (braidOf (resolveSingularBraid (m + 1)
        (Fin.cons w α : Fin (m + 2) → BraidWord n) (Fin.cons i idx : Fin (m + 1) → Fin (n - 1))
        (Fin.cons b ε : Fin (m + 1) → Bool))) =
      MonoidAlgebra.of ℚ (BraidGroup n) (braidOf w) *
        MonoidAlgebra.of ℚ (BraidGroup n) (if b then sigma i else (sigma i)⁻¹) *
        MonoidAlgebra.of ℚ (BraidGroup n) (braidOf (resolveSingularBraid m α idx ε)) := by
    intro b ε
    rw [← map_mul, ← map_mul]
    simp only [resolveSingularBraid, Fin.cons_zero, Fin.cons_succ, braidOf_append, braidOf_cons,
      braidOf_nil, mul_one]
  have hsum : altResolution (m + 1) (Fin.cons w α : Fin (m + 2) → BraidWord n)
        (Fin.cons i idx : Fin (m + 1) → Fin (n - 1)) =
      ∑ p : Bool × (Fin m → Bool), ((-1 : ℚ) ^ (Finset.univ.filter fun j : Fin (m + 1) =>
          (Fin.cons p.1 p.2 : Fin (m + 1) → Bool) j = false).card) •
        MonoidAlgebra.of ℚ (BraidGroup n) (braidOf (resolveSingularBraid (m + 1)
          (Fin.cons w α : Fin (m + 2) → BraidWord n) (Fin.cons i idx : Fin (m + 1) → Fin (n - 1))
          (Fin.cons p.1 p.2 : Fin (m + 1) → Bool))) :=
    ((Fin.consEquiv fun _ : Fin (m + 1) => Bool).sum_comp _).symm
  rw [hsum, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [sign_cons, hres, ↓reduceIte, Bool.false_eq_true]
  rw [altResolution, mul_sub, sub_mul, Finset.mul_sum, Finset.mul_sum, sub_eq_add_neg,
    ← Finset.sum_neg_distrib]
  simp only [mul_smul_comm, one_mul, neg_mul, neg_smul]

/-- Powers of the ideal are spanned by alternating sums of resolutions of singular braids. -/
private lemma idealPow_le_span (n m : ℕ) : idealPow (crossDiff n) m ≤
    Submodule.span ℚ {x | ∃ (α : Fin (m + 1) → BraidWord n) (idx : Fin m → Fin (n - 1)),
      x = altResolution m α idx} := by
  have htop : (⊤ : Submodule ℚ (MonoidAlgebra ℚ (BraidGroup n))) ≤
      Submodule.span ℚ (Set.range fun w : BraidWord n =>
        MonoidAlgebra.of ℚ (BraidGroup n) (braidOf w)) := by
    intro x _
    induction x using MonoidAlgebra.induction_linear with
    | zero => exact zero_mem _
    | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
    | single g c =>
      obtain ⟨w, rfl⟩ := braidOf_surjective n g
      have h : MonoidAlgebra.single (braidOf w) c =
          c • MonoidAlgebra.of ℚ (BraidGroup n) (braidOf w) := by simp
      rw [h]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨w, rfl⟩)
  induction m with
  | zero =>
    rw [idealPow, pow_zero, one_mul]
    refine htop.trans (Submodule.span_mono ?_)
    rintro _ ⟨w, rfl⟩
    exact ⟨fun _ => w, Fin.elim0, by simp [altResolution, resolveSingularBraid]⟩
  | succ m ih =>
    rw [idealPow_succ]
    refine (mul_le_mul' (mul_le_mul' htop le_rfl) ih).trans ?_
    rw [crossDiff, Submodule.span_mul_span, Submodule.span_mul_span]
    apply Submodule.span_mono
    rintro _ ⟨_, ⟨_, ⟨w, rfl⟩, _, ⟨i, rfl⟩, rfl⟩, _, ⟨α, idx, rfl⟩, rfl⟩
    exact ⟨Fin.cons w α, Fin.cons i idx, (altResolution_succ m w α i idx).symm⟩

/-- All resolutions of a singular braid have the same strand permutation. -/
private lemma wordPerm_resolve {n : ℕ} (m : ℕ) (α : Fin (m + 1) → BraidWord n)
    (idx : Fin m → Fin (n - 1)) (ε ε' : Fin m → Bool) :
    wordPerm (resolveSingularBraid m α idx ε) = wordPerm (resolveSingularBraid m α idx ε') := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [resolveSingularBraid, wordPerm_append]
    rw [ih _ _ (fun j => ε j.succ) (fun j => ε' j.succ)]
    rfl

/-- Vassiliev invariants take equal values on the closures of two words for the same braid. -/
private lemma vassiliev_braidOf_eq (hArtinCl : ArtinBraidClosureInvariance) {n v : ℕ}
    {V : (Circle → S3) → ℚ} (hV : IsVassilievOfOrder v V) {u₁ u₂ : BraidWord n}
    (hbr : braidOf u₁ = braidOf u₂) (hc : IsSingleCycle (wordPerm u₁)) :
    V (closedBraidKnotMap u₁) = V (closedBraidKnotMap u₂) := by
  rcases hArtinCl n u₁ u₂ hbr with ⟨H, hC, hCi, h0, _, hK⟩
  rcases hK hc with ⟨φ, hφ, hmap⟩
  exact hV.1 _ _ ⟨n, u₁, hc, orientedAmbientIsotopic_refl _⟩ ⟨H, φ, hC, hCi, h0, hφ, hmap⟩

/-- The defining condition of `IsVassilievOfOrder`, applied to the closures of singular braids. Trivial pairs
`σᵢ σᵢ⁻¹` are put in first, so that `isResolvedSingularKnot_resolveSingularBraid` applies. -/
private lemma vassiliev_altSum_eq_zero (hArtinCl : ArtinBraidClosureInvariance) {n v : ℕ}
    {V : (Circle → S3) → ℚ} (hV : IsVassilievOfOrder v V) (α : Fin (v + 1 + 1) → BraidWord n)
    (idx : Fin (v + 1) → Fin (n - 1))
    (hcyc : IsSingleCycle (wordPerm (resolveSingularBraid (v + 1) α idx fun _ => true))) :
    ∑ ε : Fin (v + 1) → Bool, ((-1 : ℚ) ^ (Finset.univ.filter fun j => ε j = false).card) *
      V (closedBraidKnotMap (resolveSingularBraid (v + 1) α idx ε)) = 0 := by
  have hpad : ∀ (m : ℕ) (α : Fin (m + 1) → BraidWord n) (idx : Fin m → Fin (n - 1)) (i : Fin (n - 1))
      (ε : Fin m → Bool),
      braidOf (resolveSingularBraid m (fun j => (i, true) :: (i, false) :: α j) idx ε) =
        braidOf (resolveSingularBraid m α idx ε) := by
    intro m
    have hc : ∀ (i : Fin (n - 1)) (u : BraidWord n), braidOf ((i, true) :: (i, false) :: u) = braidOf u := by
      intro i u
      rw [braidOf_cons, braidOf_cons]
      simp
    induction m with
    | zero => exact fun α _ i _ => hc i (α 0)
    | succ m ih =>
      intro α idx i ε
      simp only [resolveSingularBraid, braidOf_append]
      rw [hc, ih (fun j => α j.succ)]
  have hperm : ∀ ε, wordPerm (resolveSingularBraid (v + 1) (fun j => (idx 0, true) :: (idx 0, false) :: α j) idx ε) =
      wordPerm (resolveSingularBraid (v + 1) α idx ε) := fun ε => by
    rw [← braidPermHom_braidOf, hpad, braidPermHom_braidOf]
  rw [← hV.2 _ (isResolvedSingularKnot_resolveSingularBraid
    (fun j => (idx 0, true) :: (idx 0, false) :: α j) idx (fun _ => List.cons_ne_nil _ _)
    (by rw [hperm]; exact hcyc))]
  refine Finset.sum_congr rfl fun ε _ => ?_
  rw [vassiliev_braidOf_eq hArtinCl hV (hpad _ α idx (idx 0) ε).symm
    (by rw [wordPerm_resolve _ _ _ ε fun _ => true]; exact hcyc)]

/-- The linear extension of a function on a group to the rational group algebra. -/
private noncomputable def linExt {G : Type*} [Group G] (f : G → ℚ) : MonoidAlgebra ℚ G →ₗ[ℚ] ℚ where
  toFun x := Finsupp.linearCombination ℚ f x.coeff
  map_add' x y := by rw [MonoidAlgebra.coeff_add, map_add]
  map_smul' c x := by rw [MonoidAlgebra.coeff_smul, map_smul]; rfl

private lemma linExt_of {G : Type*} [Group G] (f : G → ℚ) (g : G) :
    linExt f (MonoidAlgebra.of ℚ G g) = f g := by
  change Finsupp.linearCombination ℚ f (MonoidAlgebra.of ℚ G g).coeff = f g
  simp

/-- **Lemma 3.6 (Stanford's Vassiliev invariance).** If `h ∈ pureLCS n v`, `V` is a rational
Vassiliev invariant of order `≤ v`, and `w₁, w₂ : BraidWord n` have `braidOf w₁ = h * braidOf w₂`
with `IsSingleCycle (wordPerm w₂)`, then `V (closedBraidKnotMap w₁) = V (closedBraidKnotMap w₂)`. -/
lemma lemma_3_6_vassiliev_inv (hArtinCl : ArtinBraidClosureInvariance)
    {n v : ℕ} {V : (Circle → S3) → ℚ} (hV : IsVassilievOfOrder v V)
    {h : BraidGroup n} (hh : h ∈ pureLCS n v)
    {w₁ w₂ : BraidWord n} (hcyc₂ : IsSingleCycle (wordPerm w₂))
    (heq : braidOf w₁ = h * braidOf w₂) :
    V (closedBraidKnotMap w₁) = V (closedBraidKnotMap w₂) := by
  let fB : BraidGroup n → ℚ := fun g =>
    if braidPermHom n g = wordPerm w₂ then
      V (closedBraidKnotMap (Classical.choose (braidOf_surjective n g)))
    else 0
  have hfB : ∀ w : BraidWord n, wordPerm w = wordPerm w₂ →
      fB (braidOf w) = V (closedBraidKnotMap w) := by
    intro w hw
    have hspec := Classical.choose_spec (braidOf_surjective n (braidOf w))
    have hperm : braidPermHom n (braidOf w) = wordPerm w₂ := by rw [braidPermHom_braidOf, hw]
    have hc : IsSingleCycle (wordPerm (Classical.choose (braidOf_surjective n (braidOf w)))) := by
      rw [← braidPermHom_braidOf, hspec, hperm]; exact hcyc₂
    exact (ite_eq_left hperm).trans (vassiliev_braidOf_eq hArtinCl hV hspec hc)
  have hfB0 : ∀ w : BraidWord n, wordPerm w ≠ wordPerm w₂ → fB (braidOf w) = 0 := by
    intro w hw
    exact ite_eq_right (by rw [braidPermHom_braidOf]; exact hw)
  -- the linear extension of `fB` kills every singular braid with `v + 1` double points
  have hkill : idealPow (crossDiff n) (v + 1) ≤ LinearMap.ker (linExt fB) := by
    refine (idealPow_le_span n (v + 1)).trans (Submodule.span_le.mpr ?_)
    rintro _ ⟨α, idx, rfl⟩
    change linExt fB (altResolution (v + 1) α idx) = 0
    rw [altResolution, map_sum]
    simp only [map_smul, linExt_of, smul_eq_mul]
    by_cases hp : wordPerm (resolveSingularBraid (v + 1) α idx (fun _ => true)) = wordPerm w₂
    · rw [← vassiliev_altSum_eq_zero hArtinCl hV α idx (by rw [hp]; exact hcyc₂)]
      refine Finset.sum_congr rfl fun ε _ => ?_
      rw [hfB _ ((wordPerm_resolve _ _ _ ε _).trans hp)]
    · refine Finset.sum_eq_zero fun ε _ => ?_
      rw [hfB0 _ (fun h' => hp ((wordPerm_resolve _ _ _ _ ε).trans h')), mul_zero]
  have hmem := hkill (idealPow_mul_mem (pureLCS_le_dimSubgroup n v hh)
    (MonoidAlgebra.of ℚ (BraidGroup n) (braidOf w₂)))
  rw [LinearMap.mem_ker, sub_mul, one_mul, ← map_mul, ← heq, map_sub, linExt_of, linExt_of] at hmem
  have hp1 : wordPerm w₁ = wordPerm w₂ := by
    have hp : braidPermHom n h = 1 := pureLCS_le_pure n v hh
    rw [← braidPermHom_braidOf, heq, map_mul, hp, one_mul, braidPermHom_braidOf]
  rw [hfB w₁ hp1, hfB w₂ rfl] at hmem
  exact sub_eq_zero.mp hmem

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid
