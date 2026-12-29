/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.Defs
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.BraidBasics
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.KnotIsotopy
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.HeckeHomfly
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.ArcToCurve
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.Invariants
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.TLJones
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.PositiveWitnesses
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.BigelowBraid

/-!
# Whole Alexander polynomial dichotomy (Section 6, Theorem D) and the combined theorem

* `not_hypBdd_alexanderFibre_of_burauKer_noncent`: if the unreduced Burau kernel on `b ≥ 3`
  strands is not contained in the centre, the fibre of `Δ_J` on knots of braid index at most `b` has unbounded
  hyperbolic volume for every knot `J` of braid index at most `b`.
* **Theorem D** (`whole_alexander_dichotomy_D`): on knots of braid index at most `b`, every fibre of
  the Alexander polynomial has bounded volume for `b ≤ 3`, every nonempty fibre is unbounded for `b ≥ 5` (by
  `lemma_6_1_burauKer_not_le_center` of `BigelowBraid`), and for `b = 4` one nonempty bounded fibre implies that
  the unreduced Burau representation of `B₄` is faithful.
* **Main combined theorem** (`braid_normal_subgroups_volume_dichotomy`): conjunction of (A)–(D).

These theorems take published theorems as hypotheses, named in each statement: 28 for Theorem D and all 33 for
the combined theorem.
-/

@[expose] public section

noncomputable section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid

open scoped Classical LaurentPolynomial

/-! ## 1. Shared helper: non-central `burauKer b` implies unbounded `alexanderFibre b J` -/

private lemma not_hypBdd_alexanderFibre_of_burauKer_noncent
    (hMostow : MostowPrasadRigidity) (hBr : BirmanBraidMappingClass) (hCtr : BraidGroupCenter) (hFill : BraidAxisDehnFilling)
    (hPMF : ThurstonPMFCompactHausdorff) (hEmb : ThurstonCurveEmbeddingPMF) (hDyn : NielsenThurstonDynamics)
    (hUE : PseudoAnosovUniqueErgodicity) (hTw : DehnTwistConvergence) (hPA : ThurstonPennerPseudoAnosov)
    (hFaith : FarbMargalitCurveFaithful) (hSlopes : FourPuncturedSphereSlopes) (hPSL2 : FourPuncturedSpherePSL2)
    (hMM1 : MasurMinskyHyperbolic) (hMM2 : MasurMinskyPositiveTranslation) (hKl : KlarreichBoundary)
    (hBH : BridsonHaefligerQuasiGeodesic) (hArcConn : ArcGraphConnected)
    (hHyp : ThurstonMappingTorusHyperbolic) (hFS : FuterSchleimerCuspHeight) (hFKP1 : FKPLongDehnFilling)
    (hMarkov : MarkovBraidStabilization) (hHomfly : HOMFLYIsotopyInvariance)
    {b : ℕ} (hb : 3 ≤ b) (hnc : ¬ (burauKer b ≤ Subgroup.center (BraidGroup b)))
    {J : Circle → S3} (hJ : IsOrientedKnot J) (hJb : braidIndex J ≤ b) :
    ¬ HasBoundedVal (fun K => IsHyperbolic (S3Compl (Set.range K)))
        (fun K => vol (S3Compl (Set.range K))) (alexanderFibre b J) := by
  rcases exists_braidWord_of_le hMarkov hJ hJb with ⟨w_J, hCycJ, hIsoJ⟩
  have hker_norm : (burauKer b).Normal := (burauHomR laurentTUnit b).normal_ker
  rcases kernel_principle_A hMostow hBr hCtr hFill hPMF hEmb hDyn hUE hTw hPA hFaith hSlopes hPSL2
      hMM1 hMM2 hKl hBH hArcConn hHyp hFS hFKP1 b hb 1 (fun _ => burauKer b)
      (fun _ => hker_norm) (fun _ => hnc) (braidOf w_J) with
      ⟨c, C, k₀, hBraid, hc, _, hh_props, hh_vol⟩
  rintro ⟨B, hB⟩
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt (B / c)
  let k := max k₀ k₁
  have hk_ge0 : k₀ ≤ k := le_max_left _ _
  have hk_gt : B < c * (k : ℝ) := by
    have hk_ge1 : (k₁ : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_max_right k₀ k₁
    have : B / c < (k : ℝ) := lt_of_lt_of_le hk₁ hk_ge1
    rwa [div_lt_iff₀ hc, mul_comm] at this
  rcases braidOf_surjective b (hBraid k * braidOf w_J) with ⟨wk, hwk⟩
  have hwk0 : braidOf wk = hBraid k * braidOf w_J * (fullTwist b) ^ (0 : ℤ) := by
    rw [zpow_zero, mul_one]; exact hwk
  have hvol := hh_vol k hk_ge0 0 wk hwk0
  have hperm : wordPerm wk = wordPerm w_J := by
    have h1 := congrArg (braidPermHom b) hwk
    rw [braidPermHom_braidOf, map_mul, braidPermHom_braidOf] at h1
    have hpure : braidPermHom b (hBraid k) = 1 :=
      MonoidHom.mem_ker.mp ((isPureBraid_iff _).mp (hh_props k).1)
    rw [hpure, one_mul] at h1
    exact h1
  have hCycK : IsSingleCycle (wordPerm wk) := by rw [hperm]; exact hCycJ
  let K := closedBraidKnotMap wk
  have hRange : Set.range K = closedBraid wk := range_closedBraidKnotMap wk hCycK
  have hHypK : IsHyperbolic (S3Compl (Set.range K)) := by rw [hRange]; exact hvol.1
  have hvolK : c * (k : ℝ) ≤ vol (S3Compl (Set.range K)) := by rw [hRange]; exact hvol.2
  -- Show K ∈ alexanderFibre b J
  have hburau_eq : burauWordMat wk = burauWordMat w_J := by
    rw [← burauHom_braidOf, ← burauHom_braidOf, hwk, map_mul]
    have hker : burauHom b (hBraid k) = 1 :=
      MonoidHom.mem_ker.mp ((hh_props k).2.1 ⟨0, Nat.zero_lt_one⟩)
    rw [hker, one_mul]
  have halex_eq : alexanderPolyKnot K = alexanderPolyKnot J := by
    rw [alexanderPolyKnot_eq hHomfly hCycK (orientedAmbientIsotopic_refl _),
      alexanderPolyKnot_eq hHomfly hCycJ hIsoJ]
    obtain ⟨m, hm⟩ : ∃ m, b = m + 2 := ⟨b - 2, by omega⟩
    subst hm
    have hs1 := burau_minors_span_eq wk hCycK
    have hs2 := burau_minors_span_eq w_J hCycJ
    rw [hburau_eq] at hs1
    exact alexanderPoly_unique_of_span_eq
      (laurentInvert_alexanderOfHOMFLY _) (laurentInvert_alexanderOfHOMFLY _)
      (laurentEvalOne_alexanderOfHOMFLY (by omega) hCycK)
      (laurentEvalOne_alexanderOfHOMFLY (by omega) hCycJ)
      (hs1.symm.trans hs2)
  have hK_mem : K ∈ alexanderFibre b J :=
    ⟨⟨b, wk, hCycK, orientedAmbientIsotopic_refl _⟩,
      Nat.sInf_le ⟨wk, hCycK, orientedAmbientIsotopic_refl _⟩, halex_eq⟩
  have hleB := hB K hK_mem hHypK
  linarith

/-! ## 2. Theorem D (`whole_alexander_dichotomy_D`) and Main Combined Theorem -/

/-- **(D) Whole Alexander polynomial.** On knots of braid index `≤ b`, every fibre of `Δ_K` has bounded hyperbolic volume
if `b ≤ 3`, and every nonempty fibre is unbounded if `b ≥ 5`. If `b = 4` and some nonempty fibre is bounded, then the
unreduced Burau representation of `B₄` is faithful. The hypotheses `h…` are published theorems of Section 5. -/
theorem whole_alexander_dichotomy_D
    (hMostow : MostowPrasadRigidity) (hBr : BirmanBraidMappingClass) (hCtr : BraidGroupCenter) (hFill : BraidAxisDehnFilling)
    (hPMF : ThurstonPMFCompactHausdorff) (hEmb : ThurstonCurveEmbeddingPMF) (hDyn : NielsenThurstonDynamics)
    (hUE : PseudoAnosovUniqueErgodicity) (hTw : DehnTwistConvergence) (hPA : ThurstonPennerPseudoAnosov)
    (hFaith : FarbMargalitCurveFaithful) (hSlopes : FourPuncturedSphereSlopes) (hPSL2 : FourPuncturedSpherePSL2)
    (hMM1 : MasurMinskyHyperbolic) (hMM2 : MasurMinskyPositiveTranslation) (hKl : KlarreichBoundary)
    (hBH : BridsonHaefligerQuasiGeodesic) (hArcConn : ArcGraphConnected)
    (hHyp : ThurstonMappingTorusHyperbolic) (hFS : FuterSchleimerCuspHeight) (hFKP1 : FKPLongDehnFilling)
    (hNF : FKPThreeBraidNormalForm) (hHyp3 : FKPThreeBraidHyperbolic) (hVol3 : FKPThreeBraidVolume)
    (hTorus : TorusKnot2NonHyperbolic) (hArtinCl : ArtinBraidClosureInvariance)
    (hMarkov : MarkovBraidStabilization) (hHomfly : HOMFLYIsotopyInvariance) :
    ∀ (b : ℕ),
      let hypBdd := HasBoundedVal (fun K => IsHyperbolic (S3Compl (Set.range K))) (fun K => vol (S3Compl (Set.range K)))
      (b ≤ 3 → ∀ J, IsOrientedKnot J → braidIndex J ≤ b → hypBdd (alexanderFibre b J)) ∧
      (5 ≤ b → ∀ J, IsOrientedKnot J → braidIndex J ≤ b → ¬ hypBdd (alexanderFibre b J)) ∧
      (b = 4 → (∃ J, IsOrientedKnot J ∧ braidIndex J ≤ 4 ∧ hypBdd (alexanderFibre 4 J)) →
        ∀ β : BraidGroup 4, (∃ w : BraidWord 4, braidOf w = β ∧ burauWordMat w = 1) → β = 1) := by
  intro b
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: b ≤ 3 ⇒ every Alexander fibre has bounded hyperbolic volume
    intro hb3 J _ _
    refine ⟨(153 / 10 : ℝ) * Real.log ((knotDet J : ℝ) + 2), fun K hK hHypK => ?_⟩
    rcases hK with ⟨hK_knot, hK_bi, hK_alex⟩
    by_cases hbi2 : braidIndex K ≤ 2
    · exact False.elim (not_isHyperbolic_of_braidIndex_le_two hTorus hArtinCl hK_knot hbi2 hHypK)
    · have hbi3 : braidIndex K = 3 := by omega
      have hdet : knotDet K = knotDet J := by unfold knotDet; rw [hK_alex]
      have hlt := lemma_4_1_braid3_vol_bound hNF hHyp3 hVol3 hHomfly hK_knot hbi3 hHypK
      rw [hdet] at hlt
      exact hlt.le
  · -- Part 2: 5 ≤ b ⇒ every nonempty Alexander fibre is unbounded
    intro hb5 J hJ hJb
    exact not_hypBdd_alexanderFibre_of_burauKer_noncent hMostow hBr hCtr hFill hPMF hEmb hDyn
      hUE hTw hPA hFaith hSlopes hPSL2 hMM1 hMM2 hKl hBH hArcConn hHyp hFS hFKP1
      hMarkov hHomfly (by omega) (lemma_6_1_burauKer_not_le_center hCtr hb5) hJ hJb
  · -- Part 3: b = 4 ⇒ a bounded nonempty Alexander fibre implies faithfulness of Burau₄
    rintro rfl ⟨J, hJ, hJ4, hBdd⟩ β ⟨w, rfl, hbw⟩
    by_contra hne1
    have hmem : braidOf w ∈ burauKer 4 := by
      change burauHom 4 (braidOf w) = 1
      apply Units.ext
      rw [burauHom_braidOf, hbw, Units.val_one]
    have hnc : ¬ (burauKer 4 ≤ Subgroup.center (BraidGroup 4)) := by
      intro hle
      have hinf : braidOf w ∈ burauKer 4 ⊓ Subgroup.center (BraidGroup 4) := ⟨hmem, hle hmem⟩
      rw [burauKer_inf_center_eq_bot hCtr (by omega), Subgroup.mem_bot] at hinf
      exact hne1 hinf
    exact not_hypBdd_alexanderFibre_of_burauKer_noncent hMostow hBr hCtr hFill hPMF hEmb hDyn
      hUE hTw hPA hFaith hSlopes hPSL2 hMM1 hMM2 hKl hBH hArcConn hHyp hFS hFKP1
      hMarkov hHomfly (by omega) hnc hJ hJ4 hBdd

/-- **Main combined theorem**: parts (A), (B), (C), and (D) together, under the 33 published theorems of Section 5. -/
theorem braid_normal_subgroups_volume_dichotomy
    (hMostow : MostowPrasadRigidity) (hBr : BirmanBraidMappingClass) (hCtr : BraidGroupCenter) (hFill : BraidAxisDehnFilling)
    (hPMF : ThurstonPMFCompactHausdorff) (hEmb : ThurstonCurveEmbeddingPMF) (hDyn : NielsenThurstonDynamics)
    (hUE : PseudoAnosovUniqueErgodicity) (hTw : DehnTwistConvergence) (hPA : ThurstonPennerPseudoAnosov)
    (hFaith : FarbMargalitCurveFaithful) (hSlopes : FourPuncturedSphereSlopes) (hPSL2 : FourPuncturedSpherePSL2)
    (hMM1 : MasurMinskyHyperbolic) (hMM2 : MasurMinskyPositiveTranslation) (hKl : KlarreichBoundary)
    (hBH : BridsonHaefligerQuasiGeodesic) (hArcConn : ArcGraphConnected)
    (hHyp : ThurstonMappingTorusHyperbolic) (hFS : FuterSchleimerCuspHeight) (hFKP1 : FKPLongDehnFilling)
    (hNF : FKPThreeBraidNormalForm) (hHyp3 : FKPThreeBraidHyperbolic) (hVol3 : FKPThreeBraidVolume)
    (hTorus : TorusKnot2NonHyperbolic) (hArtin : ArtinBraidGroupPresentation)
    (hArtinCl : ArtinBraidClosureInvariance) (hMarkov : MarkovBraidStabilization) (hHomfly : HOMFLYIsotopyInvariance)
    (hMk : MarkovTheorem) (hGenus : StallingsPositiveBraidGenus) (hUnk : KegelPositiveBraidUnknotting) (hFW : FranksWilliamsBraidIndex) :
    let hypBdd := HasBoundedVal (fun K => IsHyperbolic (S3Compl (Set.range K))) (fun K => vol (S3Compl (Set.range K)))
    (∀ (n : ℕ), 3 ≤ n → ∀ (r : ℕ) (N : Fin r → Subgroup (BraidGroup n)),
      (∀ i, (N i).Normal) → (∀ i, ¬ (N i ≤ Subgroup.center (BraidGroup n))) →
      ∀ β : BraidGroup n, ∃ (c C : ℝ) (k₀ : ℕ) (h : ℕ → BraidGroup n), 0 < c ∧ 0 < C ∧
        (∀ k : ℕ, IsPureBraid (h k) ∧ (∀ i, h k ∈ N i) ∧ HasExpSum (h k) 0 ∧ (wordLength (h k) : ℝ) ≤ C * k) ∧
        ∀ k ≥ k₀, ∀ m : ℤ, ∀ w : BraidWord n, braidOf w = h k * β * (fullTwist n) ^ m →
          IsHyperbolic (S3Compl (closedBraid w)) ∧ c * k ≤ vol (S3Compl (closedBraid w))) ∧
    (∀ (Q : Finset ℂ), (∀ q ∈ Q, IsRootOfUnity q ∧ q ≠ 1 ∧ q ≠ -1) →
      ∀ (v rR rF : ℕ) (R : Fin rR → RibbonPair) (F : Fin rF → FiniteGroup) (b : ℕ), 1 ≤ b →
        ((∀ J, IsOrientedKnot J → braidIndex J ≤ b → hypBdd (invariantFibre Q v R F b J)) ↔ hypBdd (invariantFibre Q v R F b unknot)) ∧
        (hypBdd (invariantFibre Q v R F b unknot) ↔ (b ≤ 2 ∨ (b = 3 ∧ ∃ q ∈ Q, q ^ 2 = -1))) ∧
        ((b = 3 ∧ ∃ q ∈ Q, q ^ 2 = -1) → ∀ K, IsOrientedKnot K → braidIndex K = 3 → IsHyperbolic (S3Compl (Set.range K)) →
          vol (S3Compl (Set.range K)) < (153 / 10 : ℝ) * Real.log ((knotDet K : ℝ) + 2)) ∧
        ((∀ q ∈ Q, q ^ 2 ≠ -1) → 3 ≤ b → ∀ J, IsOrientedKnot J → braidIndex J ≤ b → ¬ hypBdd (invariantFibre Q v R F b J)) ∧
        ((∃ q ∈ Q, q ^ 2 = -1) → 4 ≤ b → ∀ J, IsOrientedKnot J → braidIndex J ≤ 4 → ¬ hypBdd (invariantFibre Q v R F b J))) ∧
    (∀ (S : Finset ℂ), (∀ z ∈ S, IsRootOfUnity z) → ∀ (J : Circle → S3), IsOrientedKnot J →
      ∀ (n : ℕ), max 3 (braidIndex J) ≤ n →
        ((-1 : ℂ) ∉ S ∨ (5 ≤ n ∧ Odd n) ∨ (n = 4 ∧ OrientedAmbientIsotopic J unknot)) →
        ∃ (c : ℝ) (K : ℕ → (Circle → S3)), 0 < c ∧
          (∀ j : ℕ, IsOrientedKnot (K j) ∧ IsHyperbolic (S3Compl (Set.range (K j))) ∧
            (∃ (m : ℕ) (w : BraidWord m), IsPositiveWord w ∧ IsSingleCycle (wordPerm w) ∧
              OrientedAmbientIsotopic (K j) (closedBraidKnotMap w)) ∧
            braidIndex (K j) = n ∧ (∀ z ∈ S, jonesEvalKnot (K j) z = jonesEvalKnot J z) ∧
            unknottingNumber (K j) = seifertGenus (K j) ∧ c * (seifertGenus (K j) : ℝ) ≤ vol (S3Compl (Set.range (K j)))) ∧
          Filter.Tendsto (fun j => seifertGenus (K j)) Filter.atTop Filter.atTop) ∧
    (∀ (b : ℕ),
      (b ≤ 3 → ∀ J, IsOrientedKnot J → braidIndex J ≤ b → hypBdd (alexanderFibre b J)) ∧
      (5 ≤ b → ∀ J, IsOrientedKnot J → braidIndex J ≤ b → ¬ hypBdd (alexanderFibre b J)) ∧
      (b = 4 → (∃ J, IsOrientedKnot J ∧ braidIndex J ≤ 4 ∧ hypBdd (alexanderFibre 4 J)) →
        ∀ β : BraidGroup 4, (∃ w : BraidWord 4, braidOf w = β ∧ burauWordMat w = 1) → β = 1)) :=
  ⟨kernel_principle_A hMostow hBr hCtr hFill hPMF hEmb hDyn hUE hTw hPA hFaith hSlopes hPSL2
      hMM1 hMM2 hKl hBH hArcConn hHyp hFS hFKP1,
   sharp_volume_dichotomy_B hMostow hBr hCtr hFill hPMF hEmb hDyn hUE hTw hPA hFaith hSlopes hPSL2
      hMM1 hMM2 hKl hBH hArcConn hHyp hFS hFKP1 hNF hHyp3 hVol3 hTorus hArtin
      hArtinCl hMarkov hHomfly hMk,
   positive_braid_witnesses_C hMostow hBr hCtr hFill hPMF hEmb hDyn hUE hTw hPA hFaith hSlopes hPSL2
      hMM1 hMM2 hKl hBH hArcConn hHyp hFS hFKP1 hArtinCl hMarkov hHomfly hGenus hUnk hFW,
   whole_alexander_dichotomy_D hMostow hBr hCtr hFill hPMF hEmb hDyn hUE hTw hPA hFaith hSlopes hPSL2
      hMM1 hMM2 hKl hBH hArcConn hHyp hFS hFKP1 hNF hHyp3 hVol3 hTorus hArtinCl
      hMarkov hHomfly⟩

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid
