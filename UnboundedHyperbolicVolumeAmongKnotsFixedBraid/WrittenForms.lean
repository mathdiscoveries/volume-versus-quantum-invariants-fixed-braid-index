/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Subadditive
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.HeckeHomfly

/-!
# Two definitions in the form of the written statement

`Defs.lean` defines the stable translation length as an infimum and the HOMFLY polynomial of a braid word
by a trace on the Hecke algebra. The written statement uses a limit and the skein relation.

* For a map of a connected graph to itself that keeps distances, `d(x, f^k x) / k` tends to
  `stableTransLen` as `k → ∞`.
* For braid words `α`, `τ` on `n` strands and a generator `σᵢ`, the polynomial `homflyBraid` satisfies
  `a⁻¹ P(α σᵢ τ) - a P(α σᵢ⁻¹ τ) = z P(α τ)`.
-/

@[expose] public section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid

/-- The infimum in the definition of `stableTransLen` is the limit of the written text (Section 0). -/
theorem tendsto_dist_iterate_div {V : Type} {G : SimpleGraph V} (hConn : G.Connected)
    (act : V → V) (hDist : ∀ a b, G.dist (act a) (act b) = G.dist a b) (x : V) :
    Filter.Tendsto (fun k : ℕ => (G.dist x (act^[k] x) : ℝ) / k) Filter.atTop
      (nhds (stableTransLen G act x)) := by
  have hiter : ∀ (m : ℕ) (a b : V), G.dist (act^[m] a) (act^[m] b) = G.dist a b := by
    intro m
    induction m with
    | zero => intro a b; rfl
    | succ m ih => intro a b; rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, hDist]
  have hsub : Subadditive (fun k : ℕ => (G.dist x (act^[k] x) : ℝ)) := by
    intro m k
    have h1 : G.dist x (act^[m + k] x) ≤ G.dist x (act^[m] x) + G.dist (act^[m] x) (act^[m + k] x) :=
      hConn.dist_triangle
    rw [Function.iterate_add_apply, hiter] at h1
    dsimp only
    rw [Function.iterate_add_apply]
    exact_mod_cast h1
  have hbdd : BddBelow (Set.range fun k : ℕ => (G.dist x (act^[k] x) : ℝ) / k) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; positivity⟩
  have hlim := hsub.tendsto_lim hbdd
  have heq : hsub.lim = stableTransLen G act x := by
    rw [Subadditive.lim, stableTransLen]
    congr 1
    ext r
    constructor
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩; exact ⟨k, hk, rfl⟩
  rwa [heq] at hlim

/-- The Ocneanu trace is linear in its argument. -/
private lemma ocneanuTrace_linear (n : ℕ) : ∃ c : Equiv.Perm (Fin n) → HomflyRing,
    ∀ v : Equiv.Perm (Fin n) → HomflyRing, ocneanuTrace n v = ∑ π, v π * c π := by
  match n with
  | 0 => exact ⟨fun _ => 0, fun v => by simp [ocneanuTrace]⟩
  | 1 => exact ⟨fun _ => 1, fun v => by simp [ocneanuTrace]⟩
  | n + 2 => exact ⟨_, fun v => by rw [ocneanuTrace]⟩

/-- The normalised skein relation that the written text takes as the definition of the polynomial. -/
theorem homflyBraid_skein {n : ℕ} (α τ : BraidWord n) (i : Fin (n - 1)) :
    LaurentPolynomial.C (LaurentPolynomial.T (-1)) * homflyBraid (α ++ (i, true) :: τ) -
      LaurentPolynomial.C (LaurentPolynomial.T 1) * homflyBraid (α ++ (i, false) :: τ) =
      LaurentPolynomial.T 1 * homflyBraid (α ++ τ) := by
  obtain ⟨c, hc⟩ := ocneanuTrace_linear n
  set v₀ : Equiv.Perm (Fin n) → HomflyRing := fun π => if π = 1 then 1 else 0
  set z : HomflyRing := LaurentPolynomial.T 1
  have hrep : ∀ (u : Equiv.Perm (Fin n) → HomflyRing), heckeWordR z u τ =
      MulOpposite.unop ((heckeRepR z n (braidOf τ) :
        (Module.End HomflyRing (Equiv.Perm (Fin n) → HomflyRing))ᵐᵒᵖ)) u :=
    fun u => (heckeRepR_braidOf z τ u).symm
  have hword : ∀ b : Bool, heckeWord v₀ (α ++ (i, b) :: τ) =
      heckeWordR z (heckeStepR z (heckeWordR z v₀ α) (i, b)) τ := fun b => by
    rw [heckeWord_eq_heckeWordR, heckeWordR_append]; rfl
  have hdiff : heckeWord v₀ (α ++ (i, true) :: τ) - heckeWord v₀ (α ++ (i, false) :: τ) =
      z • heckeWord v₀ (α ++ τ) := by
    rw [hword, hword, heckeWord_eq_heckeWordR, heckeWordR_append, hrep, hrep, hrep, ← map_sub,
      heckeStepR_sub, map_smul]
  have htr : ocneanuTrace n (heckeWord v₀ (α ++ (i, true) :: τ)) -
      ocneanuTrace n (heckeWord v₀ (α ++ (i, false) :: τ)) =
      z * ocneanuTrace n (heckeWord v₀ (α ++ τ)) := by
    rw [hc, hc, hc, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    have h := congrFun hdiff π
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [← sub_mul, h, mul_assoc]
  have he : ∀ b : Bool, wordExpSum (α ++ (i, b) :: τ) =
      wordExpSum (α ++ τ) + if b then 1 else -1 := fun b => by
    simp only [wordExpSum, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
    cases b <;> simp <;> ring
  have hC : ∀ (m k : ℤ), (LaurentPolynomial.C (LaurentPolynomial.T m) : HomflyRing) *
      LaurentPolynomial.C (LaurentPolynomial.T k) = LaurentPolynomial.C (LaurentPolynomial.T (m + k)) :=
    fun m k => by rw [← map_mul, ← LaurentPolynomial.T_add]
  unfold homflyBraid
  rw [he, he, ← mul_assoc, ← mul_assoc, hC, hC]
  simp only [↓reduceIte, Bool.false_eq_true]
  rw [show (-1 : ℤ) + (wordExpSum (α ++ τ) + 1) = wordExpSum (α ++ τ) by ring,
    show (1 : ℤ) + (wordExpSum (α ++ τ) + -1) = wordExpSum (α ++ τ) by ring, ← mul_sub, htr]
  ring

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid
