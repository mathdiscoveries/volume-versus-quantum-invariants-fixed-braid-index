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
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.HeckeHomfly

/-!
# Finite groups: the Hurwitz kernel (Lemma 3.4)

For a finite group `G` the Hurwitz action of `Bₙ` on `Gⁿ` gives the homomorphism `hurwitzHom G n`. For
`n ≥ 3` its kernel is not contained in the centre. Given `ArtinBraidGroupPresentation`, the homomorphisms from
the group of a knot to `G` are counted by the points of `Gⁿ` that the Hurwitz action of a braid word for the knot
fixes (`homCountKnot_closedBraid`). So two words whose permutations are single cycles and whose braids differ by a
kernel element have closures with the same number of homomorphisms from the knot group to `G`.
-/

@[expose] public section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid

open CategoryTheory MeasureTheory
open scoped CategoryTheory.MonoidalCategory CategoryTheory.Limits Classical LaurentPolynomial BigOperators

/-! ## 1. Homomorphisms from a knot group as fixed points of the Hurwitz action -/

/-- Hurwitz action of a braid letter on `Gⁿ`. -/
def hurwitzStep (G : FiniteGroup) {n : ℕ} (x : Fin (n - 1) × Bool) (f : Fin n → G.carrier) : Fin n → G.carrier :=
  letI := G.grp; let a : Fin n := ⟨x.1.val, Nat.lt_of_lt_pred x.1.isLt⟩; let b : Fin n := ⟨x.1.val + 1, Nat.succ_lt_of_lt_pred x.1.isLt⟩
  fun j => if x.2 then (if j = a then f a * f b * (f a)⁻¹ else if j = b then f a else f j)
    else (if j = a then f b else if j = b then (f b)⁻¹ * f a * f b else f j)
/-- Hurwitz action of a braid word `w` on `Gⁿ`. -/
def hurwitzWord (G : FiniteGroup) {n : ℕ} (w : BraidWord n) (f : Fin n → G.carrier) : Fin n → G.carrier := w.foldl (fun acc x => hurwitzStep G x acc) f

/-- Step in the proof of Lemma 3.4: the Hurwitz action on `Gⁿ` is precomposition of homomorphisms `Fₙ → G` with
Artin's endomorphisms. -/
lemma lift_artinWord (G : FiniteGroup) {n : ℕ} (w : BraidWord n) (f : Fin n → G.carrier) (j : Fin n) :
    letI := G.grp; FreeGroup.lift f (artinWord w (FreeGroup.of j)) = hurwitzWord G w f j := by
  letI := G.grp
  have hstep : ∀ (x : Fin (n - 1) × Bool) (f : Fin n → G.carrier),
      (FreeGroup.lift f).comp (artinLetter x) = FreeGroup.lift (hurwitzStep G x f) := fun x f => by
    refine FreeGroup.ext_hom _ _ fun j => ?_
    simp only [MonoidHom.comp_apply, artinLetter, FreeGroup.lift_apply_of, hurwitzStep, Fin.ext_iff]
    split_ifs <;> simp
  have hword : ∀ (w : BraidWord n) (f : Fin n → G.carrier),
      (FreeGroup.lift f).comp (artinWord w) = FreeGroup.lift (hurwitzWord G w f) := fun w => by
    induction w with
    | nil => intro f; rfl
    | cons x xs ih =>
      intro f
      change ((FreeGroup.lift f).comp (artinLetter x)).comp (artinWord xs) = _
      rw [hstep, ih]; rfl
  rw [← MonoidHom.comp_apply, hword, FreeGroup.lift_apply_of]

/-- The complement of a closed braid contains a point of the braid axis, so the count below is not an infimum over
the empty set. -/
lemma nonempty_compl_closedBraidKnotMap {n : ℕ} (w : BraidWord n) :
    Nonempty (S3Compl (Set.range (closedBraidKnotMap w))) := by
  refine ⟨⟨⟨(1, 0), by simp⟩, ?_⟩⟩
  have h : ∀ ζ t, toS3 ζ t ≠ ⟨(1, 0), by simp⟩ := fun ζ t h => by
    have h2 : (toS3 ζ t).1.2 = 0 := by rw [h]
    refine mul_ne_zero (Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr ?_))) (Complex.exp_ne_zero _) h2
    positivity
  rintro ⟨z, hz⟩
  unfold closedBraidKnotMap at hz
  split_ifs at hz
  exacts [h _ _ hz, h _ _ hz]

/-- **Lemma 3.4, the count.** Given `ArtinBraidGroupPresentation`, for a word on `n` strands whose permutation is a
single cycle, the number of homomorphisms from the knot group of its closure to `G` equals the number of points of
`Gⁿ` that the Hurwitz action of the word fixes. -/
lemma homCountKnot_closedBraid (hArtin : ArtinBraidGroupPresentation) {n : ℕ} (w : BraidWord n) (G : FiniteGroup)
    (hcyc : IsSingleCycle (wordPerm w)) :
    homCountKnot (closedBraidKnotMap w) G = Nat.card {f : Fin n → G.carrier // hurwitzWord G w f = f} := by
  letI := G.grp
  have hrel : ∀ f : Fin n → G.carrier, (∀ r ∈ artinRels w, FreeGroup.lift f r = 1) ↔ hurwitzWord G w f = f := fun f => by
    simp only [artinRels, Set.forall_mem_range, map_mul, map_inv, mul_inv_eq_one, lift_artinWord,
      FreeGroup.lift_apply_of, funext_iff]
  let E : (PresentedGroup (artinRels w) →* G.carrier) ≃ {f : Fin n → G.carrier // hurwitzWord G w f = f} :=
    { toFun := fun φ => ⟨fun j => φ (PresentedGroup.of j), (hrel _).mp fun r hr => by
        have h1 : FreeGroup.lift (fun j => φ (PresentedGroup.of j)) = φ.comp (PresentedGroup.mk (artinRels w)) :=
          FreeGroup.ext_hom _ _ fun j => by simp [PresentedGroup.of]
        rw [h1, MonoidHom.comp_apply, PresentedGroup.one_of_mem hr, map_one]⟩
      invFun := fun f => PresentedGroup.toGroup ((hrel f.1).mpr f.2)
      left_inv := fun φ => PresentedGroup.ext fun j => PresentedGroup.toGroup.of _
      right_inv := fun f => Subtype.ext (funext fun j => PresentedGroup.toGroup.of _) }
  have hcard : ∀ x, Nat.card (FundamentalGroup (S3Compl (Set.range (closedBraidKnotMap w))) x →* G.carrier) =
      Nat.card {f : Fin n → G.carrier // hurwitzWord G w f = f} := fun x => by
    obtain ⟨e⟩ := hArtin n w hcyc x
    exact Nat.card_congr ((MulEquiv.monoidHomCongrLeftEquiv e).trans E)
  obtain ⟨x₀⟩ := nonempty_compl_closedBraidKnotMap w
  have hset : {m : ℕ | ∃ x, Nat.card (FundamentalGroup (S3Compl (Set.range (closedBraidKnotMap w))) x →* G.carrier) = m} =
      {Nat.card {f : Fin n → G.carrier // hurwitzWord G w f = f}} := by
    ext m; exact ⟨fun ⟨x, hx⟩ => hx.symm.trans (hcard x), fun hm => ⟨x₀, (hcard x₀).trans hm.symm⟩⟩
  change sInf _ = _
  rw [hset, csInf_singleton]

/-! ## 2. Lemma 3.4: Finite-group Hurwitz kernel -/

/-- The permutation of `Gⁿ` given by the letter `(i, true)`, with inverse the letter `(i, false)`. -/
def hurwitzGenPerm (G : FiniteGroup) {n : ℕ} (i : Fin (n - 1)) :
    Equiv.Perm (Fin n → G.carrier) :=
  letI := G.grp
  { toFun := hurwitzStep G (i, true)
    invFun := hurwitzStep G (i, false)
    left_inv := fun f => by
      funext j
      let a : Fin n := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
      let b : Fin n := ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
      have hab : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp [a, b] at this; omega
      dsimp [hurwitzStep]
      by_cases hja : j = a
      · subst hja; simp [a, b, hab, hab.symm]
      · by_cases hjb : j = b
        · subst hjb; simp [a, b, hab, hab.symm, mul_assoc]
        · simp [a, b, hja, hjb]
    right_inv := fun f => by
      funext j
      let a : Fin n := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
      let b : Fin n := ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
      have hab : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp [a, b] at this; omega
      dsimp [hurwitzStep]
      by_cases hja : j = a
      · subst hja; simp [a, b, hab, hab.symm, mul_assoc]
      · by_cases hjb : j = b
        · subst hjb; simp [a, b, hab, hab.symm]
        · simp [a, b, hja, hjb] }

private lemma hurwitzGenPerm_braid (G : FiniteGroup) {n : ℕ} {i j : Fin (n - 1)}
    (hij : i.val + 1 = j.val) :
    hurwitzGenPerm G i * hurwitzGenPerm G j * hurwitzGenPerm G i =
      hurwitzGenPerm G j * hurwitzGenPerm G i * hurwitzGenPerm G j := by
  letI := G.grp
  ext f k
  let a : Fin n := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
  let b : Fin n := ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
  let c : Fin n := ⟨j.val + 1, Nat.succ_lt_of_lt_pred j.isLt⟩
  have hja : (⟨j.val, Nat.lt_of_lt_pred j.isLt⟩ : Fin n) = b := Fin.ext hij.symm
  have hab : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hac : a ≠ c := fun h => by have := congrArg Fin.val h; dsimp [a, c] at this; omega
  have hbc : b ≠ c := fun h => by have := congrArg Fin.val h; dsimp [b, c] at this; omega
  simp only [Equiv.Perm.mul_apply, hurwitzGenPerm, Equiv.coe_fn_mk, hurwitzStep, hja, ↓reduceIte]
  by_cases hka : k = a
  · subst hka; simp [a, b, c, hab, hac, hbc, hab.symm, hac.symm, hbc.symm, mul_assoc]
  · by_cases hkb : k = b
    · subst hkb; simp [a, b, c, hab, hac, hbc, hab.symm, hac.symm, hbc.symm, mul_assoc]
    · by_cases hkc : k = c
      · subst hkc; simp [a, b, c, hab, hac, hbc, hab.symm, hac.symm, hbc.symm, mul_assoc]
      · simp [a, b, c, hka, hkb, hkc]

private lemma hurwitzGenPerm_comm (G : FiniteGroup) {n : ℕ} {i j : Fin (n - 1)}
    (hij : i.val + 2 ≤ j.val) :
    hurwitzGenPerm G i * hurwitzGenPerm G j = hurwitzGenPerm G j * hurwitzGenPerm G i := by
  letI := G.grp
  ext f k
  let a : Fin n := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
  let b : Fin n := ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
  let c : Fin n := ⟨j.val, Nat.lt_of_lt_pred j.isLt⟩
  let d : Fin n := ⟨j.val + 1, Nat.succ_lt_of_lt_pred j.isLt⟩
  have hac : a ≠ c := fun h => by have := congrArg Fin.val h; dsimp [a, c] at this; omega
  have had : a ≠ d := fun h => by have := congrArg Fin.val h; dsimp [a, d] at this; omega
  have hbc : b ≠ c := fun h => by have := congrArg Fin.val h; dsimp [b, c] at this; omega
  have hbd : b ≠ d := fun h => by have := congrArg Fin.val h; dsimp [b, d] at this; omega
  simp only [Equiv.Perm.mul_apply, hurwitzGenPerm, Equiv.coe_fn_mk, hurwitzStep, ↓reduceIte]
  by_cases hka : k = a
  · subst hka; simp [a, b, c, d, hac, had, hbc, hbd, hac.symm, had.symm, hbc.symm, hbd.symm]
  · by_cases hkb : k = b
    · subst hkb; simp [a, b, c, d, hac, had, hbc, hbd, hac.symm, had.symm, hbc.symm, hbd.symm]
    · by_cases hkc : k = c
      · subst hkc; simp [a, b, c, d, hac, had, hbc, hbd, hac.symm, had.symm, hbc.symm, hbd.symm]
      · by_cases hkd : k = d
        · subst hkd; simp [a, b, c, d, hac, had, hbc, hbd, hac.symm, had.symm, hbc.symm, hbd.symm]
        · simp [a, b, c, d, hka, hkb, hkc, hkd]

/-- Anti-homomorphism `Bₙ →* (Perm (Fin n → G))ᵐᵒᵖ` realizing `hurwitzWord`. -/
noncomputable def hurwitzHom (G : FiniteGroup) (n : ℕ) :
    BraidGroup n →* (Equiv.Perm (Fin n → G.carrier))ᵐᵒᵖ :=
  PresentedGroup.toGroup (rels := braidRels n) (f := fun i => MulOpposite.op (hurwitzGenPerm G i)) (by
    rintro r (⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, ← MulOpposite.op_mul]
      rw [mul_inv_eq_one, ← mul_assoc (hurwitzGenPerm G i), ← mul_assoc (hurwitzGenPerm G j)]
      exact congrArg MulOpposite.op (hurwitzGenPerm_braid G hij)
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of, ← MulOpposite.op_mul]
      rw [mul_inv_eq_one]
      exact congrArg MulOpposite.op (hurwitzGenPerm_comm G hij).symm)

lemma hurwitzHom_sigma (G : FiniteGroup) {n : ℕ} (i : Fin (n - 1)) :
    hurwitzHom G n (sigma i) = MulOpposite.op (hurwitzGenPerm G i) :=
  PresentedGroup.toGroup.of _

lemma hurwitzWord_eq_hurwitzHom (G : FiniteGroup) {n : ℕ} (w : BraidWord n) (f : Fin n → G.carrier) :
    hurwitzWord G w f = (MulOpposite.unop (hurwitzHom G n (braidOf w))) f := by
  induction w generalizing f with
  | nil => simp [hurwitzWord, braidOf]
  | cons x xs ih =>
    have hb : braidOf (x :: xs) = (if x.2 then sigma x.1 else (sigma x.1)⁻¹) * braidOf xs := by
      simp [braidOf]
    have hw : hurwitzWord G (x :: xs) f = hurwitzWord G xs (hurwitzStep G x f) := rfl
    rw [hb, hw, ih, map_mul, MulOpposite.unop_mul, Equiv.Perm.mul_apply]
    congr 1
    obtain ⟨i, ε⟩ := x
    cases ε
    · simp only [Bool.false_eq_true, ↓reduceIte, map_inv, MulOpposite.unop_inv, hurwitzHom_sigma,
        MulOpposite.unop_op]
      rfl
    · simp only [↓reduceIte, hurwitzHom_sigma, MulOpposite.unop_op]
      rfl

/-- **Replacement for the kernel assertion in Lemma 3.4.** For `n ≥ 3` the Hurwitz kernel `ker(hurwitzHom G n)` is not contained in
the centre of `Bₙ`. -/
lemma lemma_3_4_hurwitz_ker_noncentral (G : FiniteGroup) {n : ℕ} (hn : 3 ≤ n) :
    ¬ ((hurwitzHom G n).ker ≤ Subgroup.center (BraidGroup n)) := by
  letI := G.fin
  let M := Fintype.card (Equiv.Perm (Fin n → G.carrier))
  have hMpos : 0 < M := Fintype.card_pos
  have hmem : (sigma ⟨0, by omega⟩ : BraidGroup n) ^ M ∈ (hurwitzHom G n).ker := by
    rw [MonoidHom.mem_ker, map_pow]
    have h1 : (MulOpposite.unop (hurwitzHom G n (sigma ⟨0, by omega⟩))) ^ M = 1 :=
      pow_card_eq_one
    have h2 : (hurwitzHom G n (sigma ⟨0, by omega⟩)) ^ M =
        MulOpposite.op ((MulOpposite.unop (hurwitzHom G n (sigma ⟨0, by omega⟩))) ^ M) := by
      rw [MulOpposite.op_pow, MulOpposite.op_unop]
    rw [h2, h1, MulOpposite.op_one]
  intro hle
  exact sigma_pow_not_mem_center hn hMpos (hle hmem)

/-- **Lemma 3.4, second part.** Words with single-cycle permutations whose braids differ by an element of
the Hurwitz kernel have closures with equal values of `homCountKnot`. -/
lemma lemma_3_4_homCount_inv (hArtin : ArtinBraidGroupPresentation) (G : FiniteGroup)
    {n : ℕ} {w₁ w₂ : BraidWord n} (hcyc₁ : IsSingleCycle (wordPerm w₁))
    (hcyc₂ : IsSingleCycle (wordPerm w₂))
    (hker : braidOf w₁ * (braidOf w₂)⁻¹ ∈ (hurwitzHom G n).ker) :
    homCountKnot (closedBraidKnotMap w₁) G = homCountKnot (closedBraidKnotMap w₂) G := by
  rw [homCountKnot_closedBraid hArtin w₁ G hcyc₁, homCountKnot_closedBraid hArtin w₂ G hcyc₂]
  have heq : hurwitzHom G n (braidOf w₁) = hurwitzHom G n (braidOf w₂) := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hker; exact hker
  have hw : ∀ f : Fin n → G.carrier, hurwitzWord G w₁ f = hurwitzWord G w₂ f := fun f => by
    rw [hurwitzWord_eq_hurwitzHom, hurwitzWord_eq_hurwitzHom, heq]
  simp only [hw]

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid
