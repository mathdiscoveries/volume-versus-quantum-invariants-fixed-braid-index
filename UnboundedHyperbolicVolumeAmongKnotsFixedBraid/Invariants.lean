/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.ArcToCurve
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.FiniteGroups
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.RibbonTwists
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.RibbonTrace
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.VassilievKernel
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.ThreeBraids
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

/-!
# The joint invariant and the sharp dichotomy (Lemma 4.2, Theorem B)

A knot of braid index at most two is not hyperbolic, given `TorusKnot2NonHyperbolic` and
`ArtinBraidClosureInvariance`. The volume dichotomy `sharp_volume_dichotomy_B` for the joint invariant of
part (B) is proved under 30 published theorems taken as hypotheses.
-/

@[expose] public section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid

open CategoryTheory MeasureTheory
open scoped CategoryTheory.MonoidalCategory CategoryTheory.Limits Classical LaurentPolynomial BigOperators

/-! ## 1. Lemma 4.2 and Theorem B (`sharp_volume_dichotomy_B`) -/

/-- In `B₂`, a word equals `σ₁` to the power of its exponent sum. -/
private lemma braidOf_two (u : BraidWord 2) :
    braidOf u = (sigma ⟨0, Nat.zero_lt_one⟩ : BraidGroup 2) ^ wordExpSum u := by
  induction u with
  | nil => simp [braidOf, wordExpSum]
  | cons x xs ih =>
    have hx0 : x.1 = ⟨0, Nat.zero_lt_one⟩ := Subsingleton.elim (α := Fin 1) _ _
    have hexp : wordExpSum (x :: xs) = (if x.2 then (1 : ℤ) else -1) + wordExpSum xs := by
      simp [wordExpSum]
    rw [braidOf_cons, ih, hexp, zpow_add, hx0]
    cases x.2 <;> simp

/-- The exponent sum of `torusBraid2 k` is `k`. -/
private lemma wordExpSum_torusBraid2 (k : ℤ) : wordExpSum (torusBraid2 k) = k := by
  cases k with
  | ofNat d => simp [torusBraid2, wordExpSum]
  | negSucc d =>
    simp only [torusBraid2, wordExpSum, List.map_replicate, List.sum_replicate, Bool.false_eq_true,
      ↓reduceIte, Int.natAbs_negSucc, nsmul_eq_mul]
    rw [Int.negSucc_eq]; push_cast; ring

/-- A 2-braid word with even exponent sum has trivial permutation. -/
private lemma wordPerm_two_of_even {u : BraidWord 2} (h : Even (wordExpSum u)) : wordPerm u = 1 := by
  rcases h with ⟨t, ht⟩
  have hs : adjSwap (⟨0, Nat.zero_lt_one⟩ : Fin (2 - 1)) * adjSwap (⟨0, Nat.zero_lt_one⟩ : Fin (2 - 1)) = 1 := by
    unfold adjSwap; exact Equiv.swap_mul_self _ _
  rw [← braidPermHom_braidOf, braidOf_two, ht, map_zpow, braidPermHom_sigma, zpow_add,
    ← (Commute.refl _).mul_zpow, hs, one_zpow]

/-- No knot of braid index `≤ 2` is hyperbolic. A knot closure on one or two strands is the unknot or a `(2, k)` torus knot with odd k. -/
lemma not_isHyperbolic_of_braidIndex_le_two
    (hTorus : TorusKnot2NonHyperbolic) (hArtinCl : ArtinBraidClosureInvariance)
    {K : Circle → S3} (hK : IsOrientedKnot K) (hb : braidIndex K ≤ 2) :
    ¬ IsHyperbolic (S3Compl (Set.range K)) := by
  have htorus : ∀ k : ℤ, Odd k → IsSingleCycle (wordPerm (torusBraid2 k)) →
      OrientedAmbientIsotopic K (closedBraidKnotMap (torusBraid2 k)) →
      ¬ IsHyperbolic (S3Compl (Set.range K)) := by
    intro k hk hcyc hiso hHyp
    rcases homeomorph_compl_of_isotopic hiso with ⟨e⟩
    refine hTorus k hk ?_
    rw [← range_closedBraidKnotMap _ hcyc]
    exact isHyperbolic_of_homeomorph e hHyp
  have hne : {n : ℕ | ∃ w : BraidWord n, IsSingleCycle (wordPerm w) ∧
      OrientedAmbientIsotopic K (closedBraidKnotMap w)}.Nonempty := by
    rcases hK with ⟨n, w, hc, hi⟩; exact ⟨n, w, hc, hi⟩
  have hmem : ∃ w : BraidWord (braidIndex K), IsSingleCycle (wordPerm w) ∧
      OrientedAmbientIsotopic K (closedBraidKnotMap w) := Nat.sInf_mem hne
  generalize braidIndex K = m at hb hmem
  rcases hmem with ⟨w, hcyc, hiso⟩
  have hm1 : 1 ≤ m := hcyc.1
  obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
  · have hw_nil : w = [] := by
      cases w with
      | nil => rfl
      | cons x _ => exact Fin.elim0 x.1
    rw [hw_nil] at hiso
    have ht : torusBraid2 (-1) = [(⟨0, Nat.zero_lt_one⟩, false)] := rfl
    have hiso' : OrientedAmbientIsotopic K (closedBraidKnotMap (torusBraid2 (-1))) := by
      rw [ht]
      exact orientedAmbientIsotopic_trans hiso
        (orientedAmbientIsotopic_symm orientedAmbientIsotopic_negTwist2_unknot)
    refine htorus (-1) (by decide) ?_ hiso'
    rw [ht]
    refine ⟨by decide, fun i j => ?_⟩
    fin_cases i <;> fin_cases j
    · exact ⟨0, rfl⟩
    · exact ⟨1, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨0, rfl⟩
  · have hbraid_eq : braidOf w = braidOf (torusBraid2 (wordExpSum w)) := by
      rw [braidOf_two w, braidOf_two (torusBraid2 _), wordExpSum_torusBraid2]
    have hodd : Odd (wordExpSum w) := by
      by_contra hnot
      have h1 : wordPerm w = 1 := wordPerm_two_of_even (Int.not_odd_iff_even.mp hnot)
      rcases hcyc.2 0 1 with ⟨k, hk⟩
      rw [h1, one_zpow] at hk
      exact absurd hk (by decide)
    rcases hArtinCl 2 w (torusBraid2 (wordExpSum w)) hbraid_eq with ⟨H, hC, hCi, h0, _, hKn⟩
    rcases hKn hcyc with ⟨φ, hφ, hmap⟩
    have hcyc_t : IsSingleCycle (wordPerm (torusBraid2 (wordExpSum w))) := by
      rw [← braidPermHom_braidOf, ← hbraid_eq, braidPermHom_braidOf]; exact hcyc
    exact htorus _ hodd hcyc_t (orientedAmbientIsotopic_trans hiso ⟨H, φ, hC, hCi, h0, hφ, hmap⟩)

/-- The inclusion `Fin 4 ≃ {j : Fin n // j < 4}` used to extend permutations to `n` strands. -/
private noncomputable def finFourEmb {n : ℕ} (hn4 : 4 ≤ n) :
    Fin 4 ≃ {j : Fin n // j.val < 4} where
  toFun j := ⟨⟨j.val, by omega⟩, j.isLt⟩
  invFun j := ⟨j.1.val, j.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Extension by zero of a function on `S₄` along the standard inclusion `S₄ → Sₙ`. -/
private noncomputable def extPermFun {n : ℕ} (hn4 : 4 ≤ n) (v : Equiv.Perm (Fin 4) → ℂ) :
    Equiv.Perm (Fin n) → ℂ := fun π =>
  if h : ∃ σ : Equiv.Perm (Fin 4), σ.extendDomain (finFourEmb hn4) = π then v (Classical.choose h) else 0

/-- Value of the extension by zero on the image of `S₄`. -/
private lemma extPermFun_extendDomain {n : ℕ} (hn4 : 4 ≤ n) (v : Equiv.Perm (Fin 4) → ℂ)
    (σ : Equiv.Perm (Fin 4)) : extPermFun hn4 v (σ.extendDomain (finFourEmb hn4)) = v σ := by
  have hex : ∃ τ : Equiv.Perm (Fin 4),
      τ.extendDomain (finFourEmb hn4) = σ.extendDomain (finFourEmb hn4) := ⟨σ, rfl⟩
  rw [extPermFun, dite_eq_left hex]
  congr 1
  exact Equiv.Perm.extendDomainHom_injective (finFourEmb hn4) (Classical.choose_spec hex)

/-- The extension by zero vanishes off the image of `S₄`. -/
private lemma extPermFun_of_not {n : ℕ} (hn4 : 4 ≤ n) (v : Equiv.Perm (Fin 4) → ℂ)
    {π : Equiv.Perm (Fin n)}
    (h : ¬ ∃ σ : Equiv.Perm (Fin 4), σ.extendDomain (finFourEmb hn4) = π) :
    extPermFun hn4 v π = 0 := by rw [extPermFun, dite_eq_right h]

/-- Extension by zero sends the indicator of `1 ∈ S₄` to the indicator of `1 ∈ Sₙ`. -/
private lemma extPermFun_one {n : ℕ} (hn4 : 4 ≤ n) :
    extPermFun hn4 (fun τ => if τ = 1 then (1 : ℂ) else 0) = fun τ => if τ = 1 then 1 else 0 := by
  funext π
  by_cases hex : ∃ σ : Equiv.Perm (Fin 4), σ.extendDomain (finFourEmb hn4) = π
  · rcases hex with ⟨σ, rfl⟩
    rw [extPermFun_extendDomain]
    have hiff : σ.extendDomain (finFourEmb hn4) = 1 ↔ σ = 1 := by
      constructor
      · intro h
        apply Equiv.Perm.extendDomainHom_injective (finFourEmb hn4)
        rw [map_one]; exact h
      · rintro rfl; exact Equiv.Perm.extendDomain_one _
    simp only [hiff]
  · rw [extPermFun_of_not hn4 _ hex, ite_eq_right]
    rintro rfl
    exact hex ⟨1, Equiv.Perm.extendDomain_one _⟩

/-- Extension by zero intertwines one Hecke letter on `4` strands with the same letter on `n` strands. -/
private lemma heckeStepR_extPermFun {n : ℕ} (hn4 : 4 ≤ n) (z : ℂ) (x : Fin (4 - 1) × Bool)
    (v : Equiv.Perm (Fin 4) → ℂ) :
    heckeStepR z (extPermFun hn4 v) ((⟨x.1.val, by omega⟩ : Fin (n - 1)), x.2) =
      extPermFun hn4 (heckeStepR z v x) := by
  rcases x with ⟨i, b⟩
  have hi : i.val < 3 := i.isLt
  let a4 : Fin 4 := ⟨i.val, by omega⟩
  let b4 : Fin 4 := ⟨i.val + 1, by omega⟩
  let an : Fin n := ⟨i.val, by omega⟩
  let bn : Fin n := ⟨i.val + 1, by omega⟩
  have happ : ∀ (σ : Equiv.Perm (Fin 4)) (j : Fin 4),
      σ.extendDomain (finFourEmb hn4) ⟨j.val, by omega⟩ = ⟨(σ j).val, by omega⟩ := fun σ j =>
    Equiv.Perm.extendDomain_apply_image σ (finFourEmb hn4) j
  have hsw : Equiv.swap an bn = (Equiv.swap a4 b4).extendDomain (finFourEmb hn4) := by
    ext j
    by_cases hj : j.val < 4
    · have h1 := happ (Equiv.swap a4 b4) ⟨j.val, hj⟩
      rw [show (⟨(⟨j.val, hj⟩ : Fin 4).val, by omega⟩ : Fin n) = j from rfl] at h1
      rw [h1]
      simp only [Equiv.swap_apply_def, an, bn, a4, b4, Fin.ext_iff]
      split_ifs <;> rfl
    · have h1 : (Equiv.swap a4 b4).extendDomain (finFourEmb hn4) j = j :=
        Equiv.Perm.extendDomain_apply_not_subtype _ _ hj
      rw [h1, Equiv.swap_apply_of_ne_of_ne] <;>
        (intro h; have := congrArg Fin.val h; dsimp only [an, bn] at this; omega)
  funext π
  by_cases hex : ∃ σ : Equiv.Perm (Fin 4), σ.extendDomain (finFourEmb hn4) = π
  · rcases hex with ⟨σ, rfl⟩
    have hmul : σ.extendDomain (finFourEmb hn4) * Equiv.swap an bn =
        (σ * Equiv.swap a4 b4).extendDomain (finFourEmb hn4) := by
      rw [hsw, Equiv.Perm.extendDomain_mul]
    have ha : (σ.extendDomain (finFourEmb hn4) an).val = (σ a4).val := congrArg Fin.val (happ σ a4)
    have hb : (σ.extendDomain (finFourEmb hn4) bn).val = (σ b4).val := congrArg Fin.val (happ σ b4)
    rw [extPermFun_extendDomain]
    change (if b then extPermFun hn4 v (σ.extendDomain (finFourEmb hn4) * Equiv.swap an bn) +
          (if σ.extendDomain (finFourEmb hn4) bn < σ.extendDomain (finFourEmb hn4) an then
            z * extPermFun hn4 v (σ.extendDomain (finFourEmb hn4)) else 0)
        else extPermFun hn4 v (σ.extendDomain (finFourEmb hn4) * Equiv.swap an bn) -
          (if σ.extendDomain (finFourEmb hn4) an < σ.extendDomain (finFourEmb hn4) bn then
            z * extPermFun hn4 v (σ.extendDomain (finFourEmb hn4)) else 0)) =
      if b then v (σ * Equiv.swap a4 b4) + (if σ b4 < σ a4 then z * v σ else 0)
        else v (σ * Equiv.swap a4 b4) - (if σ a4 < σ b4 then z * v σ else 0)
    simp only [hmul, extPermFun_extendDomain, Fin.lt_def, ha, hb]
  · have hex2 : ¬ ∃ σ : Equiv.Perm (Fin 4), σ.extendDomain (finFourEmb hn4) = π * Equiv.swap an bn := by
      rintro ⟨σ, hσ⟩
      refine hex ⟨σ * Equiv.swap a4 b4, ?_⟩
      rw [← Equiv.Perm.extendDomain_mul, hσ, ← hsw, mul_assoc, Equiv.swap_mul_self, mul_one]
    rw [extPermFun_of_not hn4 _ hex]
    change (if b then extPermFun hn4 v (π * Equiv.swap an bn) +
          (if π bn < π an then z * extPermFun hn4 v π else 0)
        else extPermFun hn4 v (π * Equiv.swap an bn) -
          (if π an < π bn then z * extPermFun hn4 v π else 0)) = 0
    rw [extPermFun_of_not hn4 _ hex, extPermFun_of_not hn4 _ hex2]
    simp

/-- Extension by zero intertwines a word on `4` strands with the same word on `n` strands. -/
private lemma heckeWordR_extPermFun {n : ℕ} (hn4 : 4 ≤ n) (z : ℂ) (u : BraidWord 4)
    (v : Equiv.Perm (Fin 4) → ℂ) :
    heckeWordR z (extPermFun hn4 v) (embedWord hn4 u) = extPermFun hn4 (heckeWordR z v u) := by
  induction u generalizing v with
  | nil => rfl
  | cons x xs ih =>
    change heckeWordR z (heckeStepR z (extPermFun hn4 v) _) (embedWord hn4 xs) =
      extPermFun hn4 (heckeWordR z (heckeStepR z v x) xs)
    rw [← ih, ← heckeStepR_extPermFun]

/-- For `q² = -1`, the word `heWord4` on the first four of `n` strands lies in the Hecke kernel. -/
private lemma embed_heWord4_mem_heckeKer {n : ℕ} (hn4 : 4 ≤ n) {q : ℂ} (hq : q ^ 2 = -1) :
    embedBraid hn4 (braidOf heWord4) ∈ heckeKerR (q - q⁻¹) n := by
  have hmem4 := lemma_3_5_heWord4_mem_heckeKer hq
  rw [heckeKerR, MonoidHom.mem_ker] at hmem4
  have heq1 : heckeWordR (q - q⁻¹) (fun τ : Equiv.Perm (Fin 4) => if τ = 1 then (1 : ℂ) else 0) heWord4 =
      fun τ => if τ = 1 then 1 else 0 := by
    rw [← heckeRepR_braidOf, hmem4]; rfl
  have h1 : heckeWordR (q - q⁻¹) (fun τ : Equiv.Perm (Fin n) => if τ = 1 then (1 : ℂ) else 0)
      (embedWord hn4 heWord4) = fun τ => if τ = 1 then 1 else 0 := by
    rw [← extPermFun_one hn4, heckeWordR_extPermFun, heq1]
  rw [embedBraid_braidOf, heckeKerR, MonoidHom.mem_ker]
  apply Units.ext; apply MulOpposite.unop_injective
  refine LinearMap.ext fun v => ?_
  rw [heckeRepR_braidOf, Units.val_one, MulOpposite.unop_one, Module.End.one_apply]
  exact heckeWordR_eq_self_of_one (q - q⁻¹) (embedWord hn4 heWord4) h1 v

/-- The unit `2` of `ℤ/5`. -/
private def twoUnitZMod5 : (ZMod 5)ˣ := ⟨2, 3, by decide, by decide⟩

/-- The Burau matrix of a braid word as a product of letter matrices, at `t = 2` in `ℤ/5`. -/
private lemma burauHomR_two_braidOf (l : BraidWord 4) : (burauHomR twoUnitZMod5 4 (braidOf l)).val =
    (l.map fun x => if x.2 then burauGenMat twoUnitZMod5 x.1 else burauGenInvMat twoUnitZMod5 x.1).prod := by
  induction l with
  | nil => simp [braidOf]
  | cons x xs ih =>
    rcases x with ⟨i, b⟩
    rw [braidOf_cons, map_mul, Units.val_mul, ih, List.map_cons, List.prod_cons]
    congr 1
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, map_inv, burauHomR_sigma]; rfl
    · simp only [↓reduceIte, burauHomR_sigma]; rfl

/-- The Burau matrix of `heWord4` at `t = 2` in `ℤ/5` is not the identity. -/
private lemma burauHomR_two_heWord4_ne_one : (burauHomR twoUnitZMod5 4 (braidOf heWord4)).val ≠ 1 := by
  rw [burauHomR_two_braidOf]
  intro h
  have h00 := congrFun (congrFun h 0) 0
  revert h00
  decide +kernel

/-- The word `heWord4` on the first four of `n` strands is not central in `Bₙ`. -/
private lemma embed_heWord4_not_mem_center (hCtr : BraidGroupCenter) {n : ℕ} (hn4 : 4 ≤ n) :
    embedBraid hn4 (braidOf heWord4) ∉ Subgroup.center (BraidGroup n) := by
  intro hcent
  rw [hCtr n (by omega), Subgroup.mem_zpowers_iff] at hcent
  rcases hcent with ⟨m, hm⟩
  have hexp0 : wordExpSum (embedWord hn4 heWord4) = 0 := by
    rw [← wordExpSum_heWord4]
    simp only [wordExpSum, embedWord, List.map_map]
    rfl
  have hexp := congrArg (expSumHom n) hm
  rw [map_zpow, expSumHom_fullTwist, embedBraid_braidOf, expSumHom_braidOf, hexp0,
    ← ofAdd_zsmul, zsmul_eq_mul] at hexp
  have h1 := Multiplicative.ofAdd.injective hexp
  have hpos : (0 : ℤ) < (n : ℤ) * ((n - 1 : ℕ) : ℤ) := by
    apply mul_pos <;> exact_mod_cast (by omega)
  have hm0 : m = 0 := (mul_eq_zero.mp h1).resolve_right hpos.ne'
  rw [hm0, zpow_zero] at hm
  apply burauHomR_two_heWord4_ne_one
  ext i j
  have h := burauHomR_embedBraid twoUnitZMod5 hn4 (braidOf heWord4) ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
  rw [← hm, map_one, Units.val_one, dite_eq_left i.isLt, dite_eq_left j.isLt] at h
  rw [← h]
  simp only [Matrix.one_apply, Fin.ext_iff]

/-- The Hecke kernel at a root of unity `q ≠ ±1` is non-central if `n ≥ 3` and `q² ≠ -1`, or if `n ≥ 4`. -/
private lemma heckeKer_noncentral (hCtr : BraidGroupCenter) {n : ℕ} (hn : 3 ≤ n) {q : ℂ}
    (hq : IsRootOfUnity q ∧ q ≠ 1 ∧ q ≠ -1) (hcond : q ^ 2 ≠ -1 ∨ 4 ≤ n) :
    ¬ (heckeKerR (q - q⁻¹) n ≤ Subgroup.center (BraidGroup n)) := by
  rcases hq with ⟨⟨d, hd1, hqd⟩, hq1, hqm1⟩
  intro hle
  by_cases hsq : q ^ 2 = -1
  · have hn4 : 4 ≤ n := hcond.resolve_left (not_not.mpr hsq)
    exact embed_heWord4_not_mem_center hCtr hn4 (hle (embed_heWord4_mem_heckeKer hn4 hsq))
  · have hq2 : q ^ 2 ≠ 1 := fun h => (sq_eq_one_iff.mp h).elim hq1 hqm1
    exact sigma_pow_not_mem_center hn (by omega : 1 ≤ 2 * d)
      (hle (lemma_3_2_hecke_power_kernel (by omega : 2 ≤ n) hd1 hqd hq2 hsq
        (Subgroup.subset_normalClosure (Set.mem_singleton _))))

/-- **(B) Sharp dichotomy.** Let `Q` be a finite set of roots of unity without `1` and `-1`, `v ≥ 0`, `R` and `F` finite
families of ribbon pairs and of finite groups, and an integer `b ≥ 1`. Bounded hyperbolic volume on every fibre of the joint
invariant `I` on knots of braid index `≤ b`, bounded volume on the fibre of the unknot, and
`b ≤ 2 ∨ (b = 3 ∧ ∃ q ∈ Q, q² = -1)` are equivalent. If `b = 3` and some `q ∈ Q` has `q² = -1`, every hyperbolic knot `K`
of braid index `3` has `vol(K) < 15.3 log(det(K) + 2)`. If no `q ∈ Q` has `q² = -1` and `b ≥ 3`, every nonempty fibre is
unbounded. If some `q ∈ Q` has `q² = -1` and `b ≥ 4`, the fibre of every knot of braid index `≤ 4` is unbounded.
The hypotheses `h…` are published theorems of Section 5. -/
theorem sharp_volume_dichotomy_B
    (hMostow : MostowPrasadRigidity) (hBr : BirmanBraidMappingClass) (hCtr : BraidGroupCenter) (hFill : BraidAxisDehnFilling)
    (hPMF : ThurstonPMFCompactHausdorff) (hEmb : ThurstonCurveEmbeddingPMF) (hDyn : NielsenThurstonDynamics)
    (hUE : PseudoAnosovUniqueErgodicity) (hTw : DehnTwistConvergence) (hPA : ThurstonPennerPseudoAnosov)
    (hFaith : FarbMargalitCurveFaithful) (hSlopes : FourPuncturedSphereSlopes) (hPSL2 : FourPuncturedSpherePSL2)
    (hMM1 : MasurMinskyHyperbolic) (hMM2 : MasurMinskyPositiveTranslation) (hKl : KlarreichBoundary)
    (hBH : BridsonHaefligerQuasiGeodesic) (hArcConn : ArcGraphConnected)
    (hHyp : ThurstonMappingTorusHyperbolic) (hFS : FuterSchleimerCuspHeight) (hFKP1 : FKPLongDehnFilling)
    (hNF : FKPThreeBraidNormalForm) (hHyp3 : FKPThreeBraidHyperbolic) (hVol3 : FKPThreeBraidVolume)
    (hTorus : TorusKnot2NonHyperbolic) (hArtin : ArtinBraidGroupPresentation)
    (hArtinCl : ArtinBraidClosureInvariance) (hMarkov : MarkovBraidStabilization) (hHomfly : HOMFLYIsotopyInvariance) (hMk : MarkovTheorem) :
    ∀ (Q : Finset ℂ), (∀ q ∈ Q, IsRootOfUnity q ∧ q ≠ 1 ∧ q ≠ -1) →
    ∀ (v rR rF : ℕ) (R : Fin rR → RibbonPair) (F : Fin rF → FiniteGroup) (b : ℕ), 1 ≤ b →
      let hypBdd := HasBoundedVal (fun K => IsHyperbolic (S3Compl (Set.range K))) (fun K => vol (S3Compl (Set.range K)))
      ((∀ J, IsOrientedKnot J → braidIndex J ≤ b → hypBdd (invariantFibre Q v R F b J)) ↔ hypBdd (invariantFibre Q v R F b unknot)) ∧
      (hypBdd (invariantFibre Q v R F b unknot) ↔ (b ≤ 2 ∨ (b = 3 ∧ ∃ q ∈ Q, q ^ 2 = -1))) ∧
      ((b = 3 ∧ ∃ q ∈ Q, q ^ 2 = -1) → ∀ K, IsOrientedKnot K → braidIndex K = 3 → IsHyperbolic (S3Compl (Set.range K)) →
        vol (S3Compl (Set.range K)) < (153 / 10 : ℝ) * Real.log ((knotDet K : ℝ) + 2)) ∧
      ((∀ q ∈ Q, q ^ 2 ≠ -1) → 3 ≤ b → ∀ J, IsOrientedKnot J → braidIndex J ≤ b → ¬ hypBdd (invariantFibre Q v R F b J)) ∧
      ((∃ q ∈ Q, q ^ 2 = -1) → 4 ≤ b → ∀ J, IsOrientedKnot J → braidIndex J ≤ 4 → ¬ hypBdd (invariantFibre Q v R F b J)) := by
  intro Q hQ v rR rF R F b hb1
  dsimp only
  -- The unknot is an oriented knot of braid index `1 ≤ b`.
  have hunk_knot : IsOrientedKnot unknot :=
    ⟨1, [], ⟨le_rfl, fun i j => ⟨0, by rw [Subsingleton.elim i j]; rfl⟩⟩, orientedAmbientIsotopic_refl _⟩
  have hunk_bi : braidIndex unknot ≤ b := by
    have h1 : braidIndex unknot ≤ 1 := Nat.sInf_le ⟨[], ⟨le_rfl, fun i j => ⟨0, by rw [Subsingleton.elim i j]; rfl⟩⟩,
      orientedAmbientIsotopic_refl _⟩
    omega
  -- Unboundedness of `invariantFibre Q v R F b J` given `n` with `3 ≤ n`, `n ≤ b`, `braidIndex J ≤ n`,
  -- and `(∀ q ∈ Q, q² ≠ -1) ∨ 4 ≤ n`.
  have hunbounded : ∀ (n : ℕ) (hn3 : 3 ≤ n) (hnb : n ≤ b) (hcond : (∀ q ∈ Q, q ^ 2 ≠ -1) ∨ 4 ≤ n)
      (J : Circle → S3) (hJ : IsOrientedKnot J) (hJbi : braidIndex J ≤ n),
      ¬ HasBoundedVal (fun K => IsHyperbolic (S3Compl (Set.range K))) (fun K => vol (S3Compl (Set.range K)))
        (invariantFibre Q v R F b J) := by
    intro n hn3 hnb hcond J hJ hJbi
    rcases exists_braidWord_of_le hMarkov hJ hJbi with ⟨wJ, hcycJ, hisoJ⟩
    -- Assemble all normal subgroups into one `Fin (Q.card + 1 + rR + rF) → Subgroup (BraidGroup n)`.
    let eQ : Fin Q.card ≃ {q : ℂ // q ∈ Q} := (Fintype.equivFinOfCardEq (Fintype.card_coe Q)).symm
    let Nall : Fin (Q.card + 1 + rR + rF) → Subgroup (BraidGroup n) := fun idx =>
      if h1 : idx.val < Q.card then
        heckeKerR ((eQ ⟨idx.val, h1⟩).1 - ((eQ ⟨idx.val, h1⟩).1)⁻¹) n
      else if h2 : idx.val = Q.card then
        pureLCS n v
      else if h3 : idx.val < Q.card + 1 + rR then
        (rfcBraidHom (R ⟨idx.val - (Q.card + 1), by omega⟩) n).ker
      else
        (hurwitzHom (F ⟨idx.val - (Q.card + 1 + rR), by omega⟩) n).ker
    have hNorm : ∀ i, (Nall i).Normal := fun i => by
      dsimp only [Nall]
      split_ifs with h1 h2 h3
      · unfold heckeKerR; infer_instance
      · exact pureLCS_normal n v
      · exact inferInstance
      · exact inferInstance
    have hNC : ∀ i, ¬ (Nall i ≤ Subgroup.center (BraidGroup n)) := fun i => by
      dsimp only [Nall]
      split_ifs with h1 h2 h3
      · exact heckeKer_noncentral hCtr hn3 (hQ _ (eQ ⟨i.val, h1⟩).2)
          (hcond.imp (fun hall => hall _ (eQ ⟨i.val, h1⟩).2) id)
      · exact lemma_3_6_pureLCS_noncentral hn3 v
      · exact lemma_3_3_rt_ker_noncentral _ hn3
      · exact lemma_3_4_hurwitz_ker_noncentral _ hn3
    rcases kernel_principle_A hMostow hBr hCtr hFill hPMF hEmb hDyn hUE hTw hPA hFaith hSlopes hPSL2
        hMM1 hMM2 hKl hBH hArcConn hHyp hFS hFKP1
        n hn3 (Q.card + 1 + rR + rF) Nall hNorm hNC (braidOf wJ) with
      ⟨c, C, k₀, hseq, hc, hC, hprops, hvol⟩
    rintro ⟨B, hB⟩
    obtain ⟨k, hkB⟩ := exists_nat_gt (max (B / c) (k₀ : ℝ))
    have hk_ge : k₀ ≤ k := by
      have : (k₀ : ℝ) < k := lt_of_le_of_lt (le_max_right _ _) hkB
      exact_mod_cast this.le
    have hck_gt : B < c * k := by
      have : B / c < k := lt_of_le_of_lt (le_max_left _ _) hkB
      exact (div_lt_iff₀ hc).mp this |>.trans_eq (mul_comm _ _)
    rcases braidOf_surjective n (hseq k) with ⟨wh, hwh⟩
    let wk : BraidWord n := wh ++ wJ
    have hwk_braid : braidOf wk = hseq k * braidOf wJ * (fullTwist n) ^ (0 : ℤ) := by
      simp [wk, braidOf_append, hwh]
    have hpropk := hprops k
    have hperm_wh : wordPerm wh = 1 := by
      rcases hpropk.1 with ⟨u, hu, hu1⟩
      rw [← braidPermHom_braidOf, hwh, ← hu, braidPermHom_braidOf, hu1]
    have hexp_wh : wordExpSum wh = 0 := by
      rcases hpropk.2.2.1 with ⟨u, hu, hu0⟩
      have h1 : expSumHom n (braidOf wh) = expSumHom n (braidOf u) := by rw [hwh, hu]
      rw [expSumHom_braidOf, expSumHom_braidOf] at h1
      exact (Multiplicative.ofAdd.injective h1).trans hu0
    have hcyc_wk : IsSingleCycle (wordPerm wk) := by
      rw [wordPerm_append, hperm_wh, one_mul]; exact hcycJ
    have hexp_wk : wordExpSum wk = wordExpSum wJ := by
      rw [wordExpSum_append, hexp_wh, zero_add]
    have hquot : braidOf wk * (braidOf wJ)⁻¹ = hseq k := by
      rw [braidOf_append, hwh, mul_inv_cancel_right]
    let Kk := closedBraidKnotMap wk
    have hKk_mem : Kk ∈ invariantFibre Q v R F b J := by
      refine ⟨⟨n, wk, hcyc_wk, orientedAmbientIsotopic_refl _⟩, ?_, ?_, ?_, ?_, ?_⟩
      · exact le_trans (Nat.sInf_le ⟨wk, hcyc_wk, orientedAmbientIsotopic_refl _⟩) hnb
      · -- HOMFLY slices for all `q ∈ Q`:
        intro q hq
        rw [homflySliceKnot_eq hHomfly hcyc_wk (orientedAmbientIsotopic_refl _),
            homflySliceKnot_eq hHomfly hcycJ hisoJ]
        rcases hQ q hq with ⟨⟨d, hd1, hqd⟩, hq1, hqm1⟩
        have hq0 : q ≠ 0 := by intro h0; rw [h0, zero_pow (by omega)] at hqd; norm_num at hqd
        let j := eQ.symm ⟨q, hq⟩
        have hj_mem := hpropk.2.1 ⟨j.val, by omega⟩
        have hjq : (eQ ⟨j.val, j.isLt⟩).1 = q := congrArg Subtype.val (eQ.apply_symm_apply ⟨q, hq⟩)
        simp only [Nall, j.isLt, ↓reduceDIte, hjq] at hj_mem
        exact lemma_3_1_homflySlice_inv hq0 hq1 hqm1 wh wJ (by rw [hwh]; exact hj_mem) hexp_wh
      · -- Vassiliev invariants of order `≤ v`:
        intro V hV
        have hv_mem := hpropk.2.1 ⟨Q.card, by omega⟩
        simp only [Nall, lt_self_iff_false, ↓reduceDIte] at hv_mem
        have h1 := lemma_3_6_vassiliev_inv (w₁ := wk) hArtinCl hV hv_mem hcycJ (by rw [braidOf_append, hwh])
        exact h1.trans (hV.1 _ _ hJ hisoJ).symm
      · -- RT invariants:
        intro i
        rw [rtKnot_eq_of_braid hMk (R i) wk hcyc_wk (orientedAmbientIsotopic_refl _),
            rtKnot_eq_of_braid hMk (R i) wJ hcycJ hisoJ]
        have hi_mem := hpropk.2.1 ⟨Q.card + 1 + i.val, by omega⟩
        have h1 : ¬ (Q.card + 1 + i.val < Q.card) := by omega
        have h2 : ¬ (Q.card + 1 + i.val = Q.card) := by omega
        have h3 : Q.card + 1 + i.val < Q.card + 1 + rR := by omega
        simp only [Nall, h1, h2, h3, ↓reduceDIte] at hi_mem
        have hi_eq : (⟨Q.card + 1 + i.val - (Q.card + 1), by omega⟩ : Fin rR) = i := Fin.ext (Nat.add_sub_cancel_left _ _)
        rw [hi_eq] at hi_mem
        exact lemma_3_3_rtBraid_inv (R i) hexp_wk (by rw [hquot]; exact hi_mem)
      · -- Finite-group hom counts:
        intro i
        rw [homCountKnot_eq_of_isotopic hisoJ (F i)]
        have hi_mem := hpropk.2.1 ⟨Q.card + 1 + rR + i.val, by omega⟩
        have h1 : ¬ (Q.card + 1 + rR + i.val < Q.card) := by omega
        have h2 : ¬ (Q.card + 1 + rR + i.val = Q.card) := by omega
        have h3 : ¬ (Q.card + 1 + rR + i.val < Q.card + 1 + rR) := by omega
        simp only [Nall, h1, h2, h3, ↓reduceDIte] at hi_mem
        have hi_eq : (⟨Q.card + 1 + rR + i.val - (Q.card + 1 + rR), by omega⟩ : Fin rF) = i := Fin.ext (Nat.add_sub_cancel_left _ _)
        rw [hi_eq] at hi_mem
        exact lemma_3_4_homCount_inv hArtin (F i) hcyc_wk hcycJ (by rw [hquot]; exact hi_mem)
    have hvk := hvol k hk_ge 0 wk hwk_braid
    rw [← range_closedBraidKnotMap wk hcyc_wk] at hvk
    linarith [hB Kk hKk_mem hvk.1, hvk.2]
  -- Boundedness when `b ≤ 2 ∨ (b = 3 ∧ ∃ q ∈ Q, q² = -1)`.
  have hbounded : (b ≤ 2 ∨ (b = 3 ∧ ∃ q ∈ Q, q ^ 2 = -1)) →
      ∀ J, IsOrientedKnot J → braidIndex J ≤ b →
        HasBoundedVal (fun K => IsHyperbolic (S3Compl (Set.range K))) (fun K => vol (S3Compl (Set.range K)))
          (invariantFibre Q v R F b J) := by
    intro hcond J hJ hJbi
    rcases hcond with hb2 | ⟨rfl, q, hq, hqsq⟩
    · refine ⟨0, fun K hK hHyp => ?_⟩
      exact absurd hHyp (not_isHyperbolic_of_braidIndex_le_two hTorus hArtinCl hK.1 (hK.2.1.trans hb2))
    · refine ⟨(153 / 10 : ℝ) * Real.log ((knotDet J : ℝ) + 2), fun K hK hHyp => ?_⟩
      have hKle : braidIndex K ≤ 3 := hK.2.1
      have hbi3 : braidIndex K = 3 := by
        by_contra hne
        exact not_isHyperbolic_of_braidIndex_le_two hTorus hArtinCl hK.1 (by omega) hHyp
      -- Show `knotDet K = knotDet J` from `homflySliceKnot K q = homflySliceKnot J q` (`q² = -1`).
      have hdet_eq : knotDet K = knotDet J := by
        rcases hK.1 with ⟨nK, wK, hcycK, hisoK⟩
        rcases hJ with ⟨nJ, wJ, hcycJ, hisoJ⟩
        have hslice := hK.2.2.1 q hq
        rw [homflySliceKnot_eq hHomfly hcycK hisoK, homflySliceKnot_eq hHomfly hcycJ hisoJ] at hslice
        have h1 := homflySlice_eval_one_of_sq_neg_one hcycK.1 hcycK hqsq
        have h2 := homflySlice_eval_one_of_sq_neg_one hcycJ.1 hcycJ hqsq
        rw [hslice] at h1
        have h3 : (laurentEvalNegOne (alexanderOfHOMFLY (homflyBraid wK)) : ℂ) =
            (laurentEvalNegOne (alexanderOfHOMFLY (homflyBraid wJ)) : ℂ) := h1.symm.trans h2
        have h4 : laurentEvalNegOne (alexanderOfHOMFLY (homflyBraid wK)) =
            laurentEvalNegOne (alexanderOfHOMFLY (homflyBraid wJ)) := Int.cast_injective h3
        unfold knotDet
        rw [alexanderPolyKnot_eq hHomfly hcycK hisoK, alexanderPolyKnot_eq hHomfly hcycJ hisoJ, h4]
      rw [← hdet_eq]
      exact (lemma_4_1_braid3_vol_bound hNF hHyp3 hVol3 hHomfly hK.1 hbi3 hHyp).le
  -- The five conjuncts of Theorem B.
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · constructor
    · intro hall; exact hall unknot hunk_knot hunk_bi
    · intro hunk_bdd
      have hcond : b ≤ 2 ∨ (b = 3 ∧ ∃ q ∈ Q, q ^ 2 = -1) := by
        by_contra hnot; push Not at hnot
        by_cases hq_all : ∀ q ∈ Q, q ^ 2 ≠ -1
        · exact hunbounded b (by omega) le_rfl (Or.inl hq_all) unknot hunk_knot hunk_bi hunk_bdd
        · push Not at hq_all
          have hb4 : 4 ≤ b := by
            rcases hq_all with ⟨q, hq, hsq⟩
            have : b ≠ 3 := fun hb3 => hnot.2 hb3 q hq hsq
            omega
          exact hunbounded 4 (by decide) hb4 (Or.inr le_rfl) unknot hunk_knot
            (by have h1 : braidIndex unknot ≤ 1 := Nat.sInf_le ⟨[], ⟨le_rfl, fun i j => ⟨0, by rw [Subsingleton.elim i j]; rfl⟩⟩, orientedAmbientIsotopic_refl _⟩; omega)
            hunk_bdd
      exact hbounded hcond
  · constructor
    · intro hunk_bdd
      by_contra hnot; push Not at hnot
      by_cases hq_all : ∀ q ∈ Q, q ^ 2 ≠ -1
      · exact hunbounded b (by omega) le_rfl (Or.inl hq_all) unknot hunk_knot hunk_bi hunk_bdd
      · push Not at hq_all
        have hb4 : 4 ≤ b := by
          rcases hq_all with ⟨q, hq, hsq⟩
          have : b ≠ 3 := fun hb3 => hnot.2 hb3 q hq hsq
          omega
        exact hunbounded 4 (by decide) hb4 (Or.inr le_rfl) unknot hunk_knot
          (by have h1 : braidIndex unknot ≤ 1 := Nat.sInf_le ⟨[], ⟨le_rfl, fun i j => ⟨0, by rw [Subsingleton.elim i j]; rfl⟩⟩, orientedAmbientIsotopic_refl _⟩; omega)
          hunk_bdd
    · intro hcond; exact hbounded hcond unknot hunk_knot hunk_bi
  · rintro ⟨_, _, _, _⟩ K hK hbi3 hHyp
    exact lemma_4_1_braid3_vol_bound hNF hHyp3 hVol3 hHomfly hK hbi3 hHyp
  · intro hall hb3 J hJ hJbi
    exact hunbounded b hb3 le_rfl (Or.inl hall) J hJ hJbi
  · intro _ hb4 J hJ hJbi
    exact hunbounded 4 (by decide) hb4 (Or.inr le_rfl) J hJ hJbi

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid
