/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.ArcPairs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Topology.Order.IntermediateValue

/-!
# From arcs to curves (Lemma 2.9) and the kernel principle (Theorem A)

1. Lemma 2.9, for `n ≥ 3`: given `MasurMinskyHyperbolic` and `ArcGraphConnected`, the stable translation length of a
   class on `CurveGraph n` is at most `10` times the one on `ArcGraph n`. The written proof has the factor `2`; every
   linear bound gives Theorem A. The bounds on
   boundary curves of one arc and of two adjacent arcs are proved in `ArcSides` and `ArcPairs`.
2. Theorem A (`kernel_principle_A`), under 21 published theorems taken as hypotheses.
-/

@[expose] public section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid

open scoped Classical Filter Topology

/-! ## 1. Lemma 2.9: `τ(g) ≤ 10 d̄(g)` -/

/-- **Lemma 2.9 (Arc-to-curve projection bound).** For every `n ≥ 3`, `g : ModGroup n`,
`c₀ : Curve n`, and `v₀ : Arc n`,
`stableTransLen (CurveGraph n) (modActCurve g) c₀ ≤ 10 * stableTransLen (ArcGraph n) (modActArc g) v₀`.
The written proof has `2` in place of `10`. -/
lemma lemma_2_9_arc_to_curve
    (hMM1 : MasurMinskyHyperbolic) (hArcConn : ArcGraphConnected)
    {n : ℕ} (hn : 3 ≤ n) (g : ModGroup n) (c₀ : Curve n) (v₀ : Arc n) :
    stableTransLen (CurveGraph n) (modActCurve g) c₀ ≤
      10 * stableTransLen (ArcGraph n) (modActArc g) v₀ := by
  have hConnA : (ArcGraph n).Connected := hArcConn n hn
  have hConnC : (CurveGraph n).Connected := (hMM1 n hn).2.1
  rcases (arcBoundaryCurves_nonempty_and_diam hn v₀).1 with ⟨c₁, hc₁⟩
  -- Replace c₀ with c₁ by basepoint independence of stableTransLen
  rw [stableTransLen_basepoint_indep hConnC (modActCurve g) (curveGraph_dist_modActCurve g) c₀ c₁]
  -- For any two arcs u, w and any c_u ∈ B(u), c_w ∈ B(w): dist_C(c_u, c_w) ≤ 10 * dist_A(u, w) + 2.
  have hwalk : ∀ {u w : Arc n} (p : (ArcGraph n).Walk u w),
      ∀ cu ∈ arcBoundaryCurves u, ∀ cw ∈ arcBoundaryCurves w,
        (CurveGraph n).dist cu cw ≤ 10 * p.length + 2 := by
    intro u w p
    induction p with
    | nil =>
      intro cu hcu cw hcw
      simpa using (arcBoundaryCurves_nonempty_and_diam hn _).2 cu hcu cw hcw
    | @cons a b c hab p' ih =>
      intro ca hca cc hcc
      rcases (arcBoundaryCurves_nonempty_and_diam hn b).1 with ⟨cb, hcb⟩
      have h1 : (CurveGraph n).dist ca cb ≤ 10 := arcBoundaryCurves_adj_dist_le_ten hn hab ca hca cb hcb
      have h2 : (CurveGraph n).dist cb cc ≤ 10 * p'.length + 2 := ih cb hcb cc hcc
      have htri : (CurveGraph n).dist ca cc ≤ (CurveGraph n).dist ca cb + (CurveGraph n).dist cb cc :=
        hConnC.dist_triangle
      simp only [SimpleGraph.Walk.length_cons]
      omega
  have hdist_bound : ∀ m : ℕ, 1 ≤ m →
      ((CurveGraph n).dist c₁ ((modActCurve g)^[m] c₁) : ℝ) ≤
        10 * ((ArcGraph n).dist v₀ ((modActArc g)^[m] v₀) : ℝ) + 2 := by
    intro m _
    have hc_m : (modActCurve g)^[m] c₁ ∈ arcBoundaryCurves ((modActArc g)^[m] v₀) := by
      rw [modActCurve_iterate, modActArc_iterate]
      exact arcBoundaryCurves_modActArc (g ^ m) v₀ c₁ hc₁
    rcases (hConnA v₀ ((modActArc g)^[m] v₀)).exists_walk_length_eq_dist with ⟨p, hp⟩
    have hle := hwalk p c₁ hc₁ _ hc_m
    rw [hp] at hle
    exact_mod_cast hle
  have hle_each : ∀ m : ℕ, 1 ≤ m →
      stableTransLen (CurveGraph n) (modActCurve g) c₁ ≤
        10 * (((ArcGraph n).dist v₀ ((modActArc g)^[m] v₀) : ℝ) / m) := by
    intro m hm
    have h_sub_A : ∀ q : ℕ, 1 ≤ q →
        ((ArcGraph n).dist v₀ ((modActArc g)^[q * m] v₀) : ℝ) ≤
          q * ((ArcGraph n).dist v₀ ((modActArc g)^[m] v₀) : ℝ) := by
      intro q _
      induction q with
      | zero => simp
      | succ q ih =>
        have hstep : (ArcGraph n).dist v₀ ((modActArc g)^[(q + 1) * m] v₀) ≤
            (ArcGraph n).dist v₀ ((modActArc g)^[q * m] v₀) +
            (ArcGraph n).dist ((modActArc g)^[q * m] v₀) ((modActArc g)^[(q + 1) * m] v₀) :=
          hConnA.dist_triangle
        have hshift : (ArcGraph n).dist ((modActArc g)^[q * m] v₀) ((modActArc g)^[(q + 1) * m] v₀) =
            (ArcGraph n).dist v₀ ((modActArc g)^[m] v₀) := by
          rw [show (q + 1) * m = q * m + m by ring, Function.iterate_add_apply, modActArc_iterate, modActArc_iterate]
          exact arcGraph_dist_modActArc (g ^ (q * m)) v₀ ((modActArc g)^[m] v₀)
        rw [hshift] at hstep
        have hstepR : ((ArcGraph n).dist v₀ ((modActArc g)^[(q + 1) * m] v₀) : ℝ) ≤
            ((ArcGraph n).dist v₀ ((modActArc g)^[q * m] v₀) : ℝ) +
            ((ArcGraph n).dist v₀ ((modActArc g)^[m] v₀) : ℝ) := by exact_mod_cast hstep
        by_cases hq0 : q = 0
        · subst hq0; simp
        · have ih' := ih (by omega)
          push_cast; linarith
    -- For every ε > 0, pick q large enough so 2 / (q * m) < ε
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨q, hq⟩ := exists_nat_gt (2 / ε)
    have hq1 : 1 ≤ q := by
      by_contra h0; have : q = 0 := by omega
      subst this; simp at hq; linarith [div_pos (by norm_num : (0 : ℝ) < 2) hε]
    have hqm1 : 1 ≤ q * m := Nat.mul_pos (by omega) hm
    have hτ : stableTransLen (CurveGraph n) (modActCurve g) c₁ ≤
        ((CurveGraph n).dist c₁ ((modActCurve g)^[q * m] c₁) : ℝ) / (q * m : ℕ) :=
      csInf_le ⟨0, by rintro _ ⟨k, _, rfl⟩; positivity⟩ ⟨q * m, hqm1, rfl⟩
    have h1 := hdist_bound (q * m) hqm1
    have h2 := h_sub_A q hq1
    have hqm_pos : (0 : ℝ) < (q * m : ℕ) := Nat.cast_pos.mpr (by omega)
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
    have h2qm : (2 : ℝ) / (q * m : ℕ) ≤ ε := by
      rw [Nat.cast_mul, div_le_iff₀ (mul_pos hq_pos hm_pos)]
      have h1' : 2 < q * ε := (div_lt_iff₀ hε).mp hq
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    calc stableTransLen (CurveGraph n) (modActCurve g) c₁
        ≤ ((CurveGraph n).dist c₁ ((modActCurve g)^[q * m] c₁) : ℝ) / (q * m : ℕ) := hτ
      _ ≤ (10 * ((ArcGraph n).dist v₀ ((modActArc g)^[q * m] v₀) : ℝ) + 2) / (q * m : ℕ) :=
          div_le_div_of_nonneg_right h1 hqm_pos.le
      _ ≤ (10 * (q * ((ArcGraph n).dist v₀ ((modActArc g)^[m] v₀) : ℝ)) + 2) / (q * m : ℕ) :=
          div_le_div_of_nonneg_right (by linarith) hqm_pos.le
      _ = 10 * (((ArcGraph n).dist v₀ ((modActArc g)^[m] v₀) : ℝ) / m) + 2 / (q * m : ℕ) := by
          rw [Nat.cast_mul]; field_simp [hq_pos.ne', hm_pos.ne']
      _ ≤ 10 * (((ArcGraph n).dist v₀ ((modActArc g)^[m] v₀) : ℝ) / m) + ε := by linarith
  -- Take the infimum over m ≥ 1.
  have hne : {r : ℝ | ∃ m : ℕ, 1 ≤ m ∧ r = ((ArcGraph n).dist v₀ ((modActArc g)^[m] v₀) : ℝ) / m}.Nonempty :=
    ⟨_, 1, le_rfl, rfl⟩
  have hdiv : stableTransLen (CurveGraph n) (modActCurve g) c₁ / 10 ≤
      stableTransLen (ArcGraph n) (modActArc g) v₀ := by
    apply le_csInf hne
    rintro r ⟨m, hm, rfl⟩
    linarith [hle_each m hm]
  linarith

/-! ## 2. Theorem A: Kernel Principle -/

/-- The negative real ray `t ↦ -(1 - t)/t` from `∞` to the puncture `0`, the arc of `nonempty_arc`. -/
private noncomputable def negRay (t : Set.Ioo (0 : ℝ) 1) : ℂ := -(((1 - t.1) / t.1 : ℝ) : ℂ)

/-- The end of the ray at the puncture `0`, for `nonempty_arc`. -/
private lemma negRay_tendsto_zero :
    Filter.Tendsto negRay (Filter.comap Subtype.val (nhdsWithin 1 (Set.Iio 1))) (nhds (0 : ℂ)) := by
  have hcont : Filter.Tendsto (fun x : ℝ => -(((1 - x) / x : ℝ) : ℂ)) (nhdsWithin 1 (Set.Iio 1)) (nhds (0 : ℂ)) := by
    have h1 : ContinuousAt (fun x : ℝ => -(((1 - x) / x : ℝ) : ℂ)) 1 :=
      (Complex.continuous_ofReal.continuousAt.comp
        ((continuousAt_const.sub continuousAt_id).div continuousAt_id one_ne_zero)).neg
    have hval : -(((1 - (1 : ℝ)) / (1 : ℝ) : ℝ) : ℂ) = 0 := by simp
    rw [← hval]; exact h1.continuousWithinAt
  exact hcont.comp Filter.tendsto_comap

/-- Existence of an essential arc on `PuncturedSphere n` (`n ≥ 3`). -/
private lemma nonempty_arc {n : ℕ} (hn : 3 ≤ n) : Nonempty (Arc n) := by
  let f : Set.Ioo (0 : ℝ) 1 → PuncturedSphere n := fun t =>
    ⟨negRay t, fun j hj => by
      have hre := congrArg Complex.re hj
      simp only [negRay, Complex.neg_re, Complex.ofReal_re, Complex.natCast_re] at hre
      have hpos : 0 < (1 - t.1) / t.1 := div_pos (sub_pos.mpr t.2.2) t.2.1
      linarith [Nat.cast_nonneg (α := ℝ) j.val]⟩
  have hEmb : Topology.IsEmbedding f := by
    refine Topology.IsEmbedding.mk ?_ (fun a b hab => Subtype.ext ?_)
    · rw [Topology.isInducing_iff_nhds]
      intro t
      have hcont : Continuous f := Continuous.subtype_mk
        ((Complex.continuous_ofReal.comp
          ((continuous_const.sub continuous_subtype_val).div continuous_subtype_val (fun x => x.2.1.ne'))).neg) _
      refine le_antisymm (hcont.continuousAt.tendsto.le_comap) ?_
      let invf : PuncturedSphere n → ℝ := fun z => 1 / (1 - z.1.re)
      have hinv_cont : ContinuousAt invf (f t) := by
        refine continuousAt_const.div (continuousAt_const.sub (Complex.continuous_re.comp continuous_subtype_val).continuousAt) ?_
        change 1 - -((1 - t.1) / t.1) ≠ 0
        have := div_pos (sub_pos.mpr t.2.2) t.2.1; linarith
      have hcomp : ∀ x : Set.Ioo (0 : ℝ) 1, invf (f x) = x.1 := fun x => by
        simp only [invf, f, negRay, Complex.neg_re, Complex.ofReal_re]
        have hx : x.1 ≠ 0 := x.2.1.ne'; field_simp [hx]; ring
      intro s hs
      rw [Filter.mem_comap]
      rw [nhds_subtype_eq_comap, Filter.mem_comap] at hs
      rcases hs with ⟨u, hu_mem, hu_sub⟩
      exact ⟨invf ⁻¹' u, hinv_cont.preimage_mem_nhds (by rwa [hcomp t]), fun x hx => hu_sub (by
        change x.1 ∈ u
        rw [← hcomp x]
        exact hx)⟩
    · have hre := congrArg (fun z : PuncturedSphere n => z.1.re) hab
      simp only [f, negRay, Complex.neg_re, Complex.ofReal_re] at hre
      have ha : a.1 ≠ 0 := a.2.1.ne'; have hb : b.1 ≠ 0 := b.2.1.ne'
      have : (1 - a.1) * b.1 = (1 - b.1) * a.1 := (div_eq_div_iff ha hb).mp (by linarith)
      linarith
  have hT0 : Filter.Tendsto (fun t => ‖(f t).1‖) (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))) Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    rw [Filter.eventually_comap]
    let δ := min (1 / (max M 0 + 2)) (1 / 2)
    have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
    filter_upwards [Ioo_mem_nhdsGT hδ] with x hx t ht
    subst ht
    have h2 : t.1 < 1 / (max M 0 + 2) := lt_of_lt_of_le hx.2 (min_le_left _ _)
    have h3 : max M 0 + 2 < 1 / t.1 := (lt_div_iff₀ hx.1).mpr (by
      have := (lt_div_iff₀ (by positivity : 0 < max M 0 + 2)).mp h2; linarith)
    have hnorm : ‖(f t).1‖ = (1 - t.1) / t.1 := by
      rw [show (f t).1 = ((-((1 - t.1) / t.1) : ℝ) : ℂ) by simp [f, negRay],
        Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (div_pos (sub_pos.mpr t.2.2) hx.1)]
    rw [hnorm, show (1 - t.1) / t.1 = 1 / t.1 - 1 by field_simp [hx.1.ne']]
    linarith [le_max_left M 0]
  have hT1 : Filter.Tendsto (fun t => (f t).1) (Filter.comap Subtype.val (nhdsWithin 1 (Set.Iio 1)))
      (nhds ((⟨0, by omega⟩ : Fin n).val : ℂ)) := by
    simpa [f] using negRay_tendsto_zero
  exact ⟨Quot.mk _ ⟨f, ⟨hEmb, hT0, Or.inl ⟨⟨0, by omega⟩, hT1⟩⟩⟩⟩

/-- **(A) Kernel principle.** For `n ≥ 3`, finitely many (`r ≥ 0`) normal subgroups `Nᵢ` of `Bₙ`, none contained in
the centre, and `β ∈ Bₙ`, there are `c, C > 0`, `k₀`, and pure braids `h_k ∈ ⋂ Nᵢ` of exponent sum `0` and word
length `≤ C k` such that for all `k ≥ k₀` and `m ∈ ℤ` the closure `cl(h_k β Δ^{2m})` is hyperbolic of volume `≥ c k`.
The hypotheses `h…` are published theorems of Section 5. -/
theorem kernel_principle_A
    (hMostow : MostowPrasadRigidity) (hBr : BirmanBraidMappingClass) (hCtr : BraidGroupCenter) (hFill : BraidAxisDehnFilling)
    (hPMF : ThurstonPMFCompactHausdorff) (hEmb : ThurstonCurveEmbeddingPMF) (hDyn : NielsenThurstonDynamics)
    (hUE : PseudoAnosovUniqueErgodicity) (hTw : DehnTwistConvergence) (hPA : ThurstonPennerPseudoAnosov)
    (hFaith : FarbMargalitCurveFaithful) (hSlopes : FourPuncturedSphereSlopes) (hPSL2 : FourPuncturedSpherePSL2)
    (hMM1 : MasurMinskyHyperbolic) (hMM2 : MasurMinskyPositiveTranslation) (hKl : KlarreichBoundary)
    (hBH : BridsonHaefligerQuasiGeodesic) (hArcConn : ArcGraphConnected)
    (hHyp : ThurstonMappingTorusHyperbolic) (hFS : FuterSchleimerCuspHeight) (hFKP1 : FKPLongDehnFilling) :
    ∀ (n : ℕ), 3 ≤ n → ∀ (r : ℕ) (N : Fin r → Subgroup (BraidGroup n)),
      (∀ i, (N i).Normal) → (∀ i, ¬ (N i ≤ Subgroup.center (BraidGroup n))) →
    ∀ β : BraidGroup n, ∃ (c C : ℝ) (k₀ : ℕ) (h : ℕ → BraidGroup n), 0 < c ∧ 0 < C ∧
      (∀ k : ℕ, IsPureBraid (h k) ∧ (∀ i, h k ∈ N i) ∧ HasExpSum (h k) 0 ∧ (wordLength (h k) : ℝ) ≤ C * k) ∧
      ∀ k ≥ k₀, ∀ m : ℤ, ∀ w : BraidWord n, braidOf w = h k * β * (fullTwist n) ^ m →
        IsHyperbolic (S3Compl (closedBraid w)) ∧ c * k ≤ vol (S3Compl (closedBraid w)) := by
  intro n hn r N hNorm hNonCent β
  -- Step 1: Build the single non-central normal subgroup N_all = (⋂ i, N i) ⊓ P_n ⊓ E_n.
  have hInter : ∀ (m : ℕ) (M : Fin m → Subgroup (BraidGroup n)),
      (∀ i, (M i).Normal) → (∀ i, ¬ (M i ≤ Subgroup.center (BraidGroup n))) →
      ∃ K : Subgroup (BraidGroup n), K.Normal ∧ ¬ (K ≤ Subgroup.center (BraidGroup n)) ∧
        ∀ i, K ≤ M i := by
    intro m
    induction m with
    | zero =>
      intro M _ _
      refine ⟨⊤, inferInstance, ?_, fun i => Fin.elim0 i⟩
      intro hle
      exact pureBraidSubgroup_not_le_center hn (le_trans le_top hle)
    | succ m ih =>
      intro M hMn hMnc
      rcases ih (fun i : Fin m => M i.castSucc) (fun i => hMn i.castSucc) (fun i => hMnc i.castSucc) with
        ⟨K₀, hK₀n, hK₀nc, hK₀le⟩
      have := hK₀n; have := hMn (Fin.last m)
      have hnc := lemma_2_7_inter_noncentral hBr hSlopes hPSL2 hFaith hPMF hEmb hDyn hUE hTw hPA
        hMM1 hMM2 hKl hBH hn K₀ (M (Fin.last m)) hK₀nc (hMnc (Fin.last m))
      refine ⟨K₀ ⊓ M (Fin.last m), Subgroup.normal_inf_normal K₀ (M (Fin.last m)), hnc, fun i => ?_⟩
      refine Fin.lastCases ?_ (fun j => inf_le_left.trans (hK₀le j)) i
      exact inf_le_right
  rcases hInter r N hNorm hNonCent with ⟨K₀, hK₀n, hK₀nc, hK₀le⟩
  have hP_norm : (pureBraidSubgroup n).Normal := MonoidHom.normal_ker (braidPermHom n)
  have hE_norm : (zeroExpSubgroup n).Normal := MonoidHom.normal_ker (expSumHom n)
  have hK₁_nc := lemma_2_7_inter_noncentral hBr hSlopes hPSL2 hFaith hPMF hEmb hDyn hUE hTw hPA
    hMM1 hMM2 hKl hBH hn K₀ (pureBraidSubgroup n) hK₀nc (pureBraidSubgroup_not_le_center hn)
  have hK₁_norm : (K₀ ⊓ pureBraidSubgroup n).Normal := Subgroup.normal_inf_normal K₀ (pureBraidSubgroup n)
  have hN_nc := lemma_2_7_inter_noncentral hBr hSlopes hPSL2 hFaith hPMF hEmb hDyn hUE hTw hPA
    hMM1 hMM2 hKl hBH hn (K₀ ⊓ pureBraidSubgroup n) (zeroExpSubgroup n) hK₁_nc (zeroExpSubgroup_not_le_center hn)
  let Nall : Subgroup (BraidGroup n) := (K₀ ⊓ pureBraidSubgroup n) ⊓ zeroExpSubgroup n
  have hNall_norm : Nall.Normal := Subgroup.normal_inf_normal _ _
  -- Step 2: Apply Lemma 2.8 to `H = Nall.map φ ⊴ ModGroup n` to get `h₀ ∈ Nall` with `h̄ = φ h₀` pA and `β̄ F⁺ ≠ F⁻`.
  let φ := braidToModHom hBr hn
  let βbar : ModGroup n := φ β
  let Hall : Subgroup (ModGroup n) := Nall.map φ
  have hHall_norm : Hall.Normal := ⟨fun g ⟨x, hx, hgx⟩ y => by
    rcases braidToModHom_surjective hBr hn y with ⟨z, rfl⟩
    exact ⟨z * x * z⁻¹, Subgroup.Normal.conj_mem hNall_norm x hx z, by simp [φ, map_mul, map_inv, hgx]⟩⟩
  have hHall_ne : Hall ≠ ⊥ := by
    intro hbot; apply hN_nc; intro x hx
    rw [← braidToModHom_ker hBr hn, MonoidHom.mem_ker]
    have : φ x ∈ Hall := ⟨x, hx, rfl⟩
    rwa [hbot, Subgroup.mem_bot] at this
  rcases lemma_2_8_disjoint_foliation hSlopes hPSL2 hFaith hPMF hEmb hDyn hUE hTw hPA
      hMM1 hMM2 hKl hBH hn Hall hHall_ne βbar with
    ⟨hbar, ⟨h₀, hh₀N, rfl⟩, hPA_h, Fp, Fm, hFp_ne_Fm, hFp_min, hFm_min, hFixFp, hFixFm, hDyn_h, hDisj⟩
  set hbar : ModGroup n := φ h₀
  -- Step 3: Curve-graph translation length lower bound on `hbar^k * βbar` (Lemmas 2.0, 2.2, 2.3, 2.4).
  have hConnC : (CurveGraph n).Connected := (hMM1 n hn).2.1
  rcases (hMM1 n hn).1 with ⟨x₀⟩
  rcases (hMM1 n hn).2.2 with ⟨δ, hδ0, hδ⟩
  have ht_pos : 0 < stableTransLen (CurveGraph n) (modActCurve hbar) x₀ := by
    by_cases hn4 : 4 ≤ n
    · exact hMM2 n hn4 hbar x₀ hPA_h
    · have hn3 : n = 3 := by omega
      subst hn3
      exact lemma_2_0_pos_trans_n3 hSlopes hPSL2 hMM1 hbar hPA_h x₀
  have hFixFm_inv : modActPMF hbar⁻¹ Fm = Fm := by
    have := congrArg (modActPMF hbar⁻¹) hFixFm
    rw [← modActPMF_mul, inv_mul_cancel, modActPMF_one] at this
    exact this.symm
  have hDisj' : modActPMF 1 Fp ≠ modActPMF βbar⁻¹ Fm := by
    rw [modActPMF_one]; intro heq; apply hDisj
    have := congrArg (modActPMF βbar) heq
    rwa [← modActPMF_mul, mul_inv_cancel, modActPMF_one] at this
  rcases lemma_2_3_gromov_bounded hSlopes hPSL2 hMM1 hMM2 hDyn hUE hKl hBH hn
      hbar hbar⁻¹ 1 βbar⁻¹ hPA_h (isPseudoAnosov_inv hPA_h) Fp Fm Fm Fp
      hFp_min hFixFp (fun a => (hDyn_h a).1) hFm_min hFixFm_inv (fun a => (hDyn_h a).2)
      hDisj' (modActCurve βbar x₀) x₀ x₀ with ⟨B₀, hB₀⟩
  set B : ℝ := max B₀ 0
  have hB : ∀ k : ℕ, gromovProd (CurveGraph n) x₀ (modActCurve (hbar ^ k * βbar) x₀)
      (modActCurve (hbar ^ k * βbar)⁻¹ x₀) ≤ B := fun k => by
    have h1 := (hB₀ k).trans (le_max_left B₀ 0)
    have heq1 : modActCurve (1 : ModGroup n) ((modActCurve hbar)^[k] (modActCurve βbar x₀)) =
        modActCurve (hbar ^ k * βbar) x₀ := by
      rw [modActCurve_one, modActCurve_iterate, ← modActCurve_mul]
    have heq2 : modActCurve βbar⁻¹ ((modActCurve hbar⁻¹)^[k] x₀) =
        modActCurve (hbar ^ k * βbar)⁻¹ x₀ := by
      rw [modActCurve_iterate, ← modActCurve_mul, mul_inv_rev, inv_pow]
    rwa [heq1, heq2] at h1
  set t : ℝ := stableTransLen (CurveGraph n) (modActCurve hbar) x₀
  set D : ℝ := ((CurveGraph n).dist x₀ (modActCurve βbar x₀) : ℝ)
  have hτ_lower : ∀ k : ℕ, 1 ≤ k → 2 * B + 2 * δ + D < k * t →
      k * t - D - 2 * B - 2 * δ ≤
        stableTransLen (CurveGraph n) (modActCurve (hbar ^ k * βbar)) x₀ := fun k hk hbig => by
    have h2 : (k : ℝ) * t ≤ ((CurveGraph n).dist x₀ (modActCurve (hbar ^ k) x₀) : ℝ) := by
      have hle : stableTransLen (CurveGraph n) (modActCurve hbar) x₀ ≤
          ((CurveGraph n).dist x₀ ((modActCurve hbar)^[k] x₀) : ℝ) / k :=
        csInf_le ⟨0, by rintro _ ⟨m, _, rfl⟩; positivity⟩ ⟨k, hk, rfl⟩
      rw [modActCurve_iterate] at hle
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hmul := (le_div_iff₀ hkpos).mp hle
      linarith
    have hdist_comp : ((CurveGraph n).dist x₀ (modActCurve (hbar ^ k * βbar) x₀) : ℝ) ≥
        ((CurveGraph n).dist x₀ (modActCurve (hbar ^ k) x₀) : ℝ) - D := by
      have htri : (CurveGraph n).dist x₀ (modActCurve (hbar ^ k) x₀) ≤
          (CurveGraph n).dist x₀ (modActCurve (hbar ^ k * βbar) x₀) +
          (CurveGraph n).dist (modActCurve (hbar ^ k * βbar) x₀) (modActCurve (hbar ^ k) x₀) :=
        hConnC.dist_triangle
      have hshift : (CurveGraph n).dist (modActCurve (hbar ^ k * βbar) x₀) (modActCurve (hbar ^ k) x₀) =
          (CurveGraph n).dist x₀ (modActCurve βbar x₀) := by
        rw [modActCurve_mul, curveGraph_dist_modActCurve, SimpleGraph.dist_comm]
      rw [hshift] at htri
      have htriR : ((CurveGraph n).dist x₀ (modActCurve (hbar ^ k) x₀) : ℝ) ≤
          ((CurveGraph n).dist x₀ (modActCurve (hbar ^ k * βbar) x₀) : ℝ) +
          ((CurveGraph n).dist x₀ (modActCurve βbar x₀) : ℝ) := by exact_mod_cast htri
      dsimp only [D]; linarith
    have hgp := hB k
    have h1 := lemma_2_2_trans_lower' hConnC hδ (modActCurve (hbar ^ k * βbar))
      (modActCurve (hbar ^ k * βbar)⁻¹) (curveGraph_dist_modActCurve _)
      (fun a => by rw [← modActCurve_mul, mul_inv_cancel, modActCurve_one]) x₀ (by linarith)
    linarith [h1, h2, hdist_comp, hgp]
  -- Step 4: Choose `h k = h₀ ^ k`, `C = max (wordLength h₀ : ℝ) 1`, `c`, and `k₀`.
  let C : ℝ := max (wordLength h₀ : ℝ) 1
  have hC : 0 < C := lt_of_lt_of_le one_pos (le_max_right _ _)
  let denomFS : ℝ := 536 * ((n - 1 : ℕ) : ℝ) ^ 4
  have hdenomFS : 0 < denomFS := by
    have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
    dsimp [denomFS]; positivity
  -- Use `ℓ = 4 * Real.pi` (`2π < 4π < 13`): `(1 - (2π/(4π))^2)^(3/2) = (3/4)^(3/2) > 0`.
  -- The cusp area is bounded below by `cuspArea > d̄ / (450 * (n-1)^4) ≥ (t / 20) * k / (450 * (n-1)^4)`.
  -- The volume satisfies `vol ≥ (3/4)^(3/2) * v ≥ (3/4)^(3/2) * (cuspArea / 2)`.
  let c : ℝ := (3 / 4 : ℝ) ^ ((3 : ℝ) / 2) * (t / (18000 * ((n - 1 : ℕ) : ℝ) ^ 4))
  have hc : 0 < c := by
    have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
    dsimp [c]; positivity
  -- Choose k₀ so that for all k ≥ k₀:
  -- 1) k * t - D - 2 * B - 4 * δ ≥ (k * t) / 2 > 0
  -- 2) (k * t) / 20 ≥ 13 * 536 * (n - 1)^4  (so cuspHeight > 13 > 4π)
  let K_bound : ℝ := max (2 * (D + 2 * B + 4 * δ) / t) (20 * 13 * denomFS / t) + 1
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (max K_bound 1)
  have hk₀_pos : 1 ≤ k₀ := by
    have : (1 : ℝ) < k₀ := lt_of_le_of_lt (le_max_right _ _) hk₀
    have : (1 : ℕ) < k₀ := by exact_mod_cast this
    omega
  refine ⟨c, C, k₀, fun k => h₀ ^ k, hc, hC, ?_, ?_⟩
  · -- Verify properties of `h k = h₀ ^ k`:
    intro k
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- IsPureBraid (h₀ ^ k)
      have hp : h₀ ∈ pureBraidSubgroup n := hh₀N.1.2
      exact (isPureBraid_iff _).mpr ((pureBraidSubgroup n).pow_mem hp k)
    · -- ∀ i, h₀ ^ k ∈ N i
      intro i
      exact (N i).pow_mem (hK₀le i hh₀N.1.1) k
    · -- HasExpSum (h₀ ^ k) 0
      have he : h₀ ∈ zeroExpSubgroup n := hh₀N.2
      exact (hasExpSum_iff _ _).mpr ((zeroExpSubgroup n).pow_mem he k)
    · -- (wordLength (h₀ ^ k) : ℝ) ≤ C * k
      have hne_w : {m : ℕ | ∃ w : BraidWord n, braidOf w = h₀ ∧ w.length = m}.Nonempty := by
        rcases braidOf_surjective n h₀ with ⟨w, hw⟩; exact ⟨w.length, w, hw, rfl⟩
      rcases Nat.sInf_mem hne_w with ⟨w₀, hw₀, hlen₀⟩
      have hwl : wordLength (h₀ ^ k) ≤ k * wordLength h₀ := by
        refine Nat.sInf_le ⟨repeatWord w₀ k, ?_, ?_⟩
        · rw [braidOf_repeatWord, hw₀]
        · rw [repeatWord_length, hlen₀]; rfl
      have hwlR : (wordLength (h₀ ^ k) : ℝ) ≤ (k : ℝ) * (wordLength h₀ : ℝ) := by exact_mod_cast hwl
      have hC_ge : (wordLength h₀ : ℝ) ≤ C := le_max_left _ _
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
  · -- Volume lower bound for k ≥ k₀, m : ℤ, braidOf w = h₀^k * β * Δ^{2m}:
    intro k hk m w hw
    have hk1 : 1 ≤ k := le_trans hk₀_pos hk
    have hk_gt : K_bound < (k : ℝ) := by
      have hk0_lt : K_bound < (k₀ : ℝ) := lt_of_le_of_lt (le_max_left _ _) hk₀
      have hk0_le : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hk_half : (k : ℝ) * t / 2 ≤ (k : ℝ) * t - D - 2 * B - 4 * δ := by
      have h1 : 2 * (D + 2 * B + 4 * δ) / t < k := lt_of_le_of_lt (le_trans (le_max_left _ _) (by dsimp [K_bound]; linarith)) hk_gt
      have h2 := (div_lt_iff₀ ht_pos).mp h1
      linarith
    have hτ_pos : (k : ℝ) * t / 2 ≤ stableTransLen (CurveGraph n) (modActCurve (hbar ^ k * βbar)) x₀ := by
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hkt_pos : 0 < (k : ℝ) * t := mul_pos hkpos ht_pos
      exact (by linarith : (k : ℝ) * t / 2 ≤ k * t - D - 2 * B - 2 * δ).trans
        (hτ_lower k hk1 (by linarith [hk_half, hδ0, hkt_pos]))
    have hτ_gt0 : 0 < stableTransLen (CurveGraph n) (modActCurve (hbar ^ k * βbar)) x₀ := by
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      linarith [mul_pos hkpos ht_pos]
    -- Show `braidWordToMod w = (hbar ^ k * βbar)⁻¹`.
    have hMod_w : braidWordToMod w = (hbar ^ k * βbar)⁻¹ := by
      have h1 : φ (braidOf w) = (braidWordToMod w)⁻¹ := by
        rw [braidToModHom_braidOf hBr hn w]
      have h2 : φ (braidOf w) = hbar ^ k * βbar := by
        rw [hw, map_mul, map_mul, map_pow, map_zpow]
        have hFT_one : φ (fullTwist n) = 1 := by
          rw [← MonoidHom.mem_ker, braidToModHom_ker hBr hn, hCtr n hn]
          exact Subgroup.mem_zpowers (fullTwist n)
        rw [hFT_one, one_zpow, mul_one]
      rw [h1] at h2
      simpa using congrArg Inv.inv h2
    -- Since `hbar^k * βbar` has positive curve translation length, it is pseudo-Anosov, and so is its inverse `braidWordToMod w`.
    have hPA_g : IsPseudoAnosov (hbar ^ k * βbar) :=
      lemma_2_4_pA_of_pos_trans hMM1 hn (hbar ^ k * βbar) x₀ hτ_gt0
    have hPA_w : IsPseudoAnosov (braidWordToMod w) := by
      rw [hMod_w]
      exact isPseudoAnosov_inv hPA_g
    -- Arc translation length bound on `braidWordToMod w` via Lemma 2.9.
    rcases nonempty_arc hn with ⟨v₀⟩
    have hArc_inv : stableTransLen (ArcGraph n) (modActArc (braidWordToMod w)) v₀ =
        stableTransLen (ArcGraph n) (modActArc (hbar ^ k * βbar)) v₀ := by
      rw [hMod_w]
      unfold stableTransLen
      congr 1; ext r
      constructor <;> rintro ⟨m, hm, rfl⟩ <;> refine ⟨m, hm, ?_⟩
      · congr 1
        rw [modActArc_iterate, modActArc_iterate, inv_pow,
          ← arcGraph_dist_modActArc ((hbar ^ k * βbar) ^ m) v₀ _,
          ← modActArc_mul, mul_inv_cancel, modActArc_one, SimpleGraph.dist_comm]
      · congr 1; symm
        rw [modActArc_iterate, modActArc_iterate, inv_pow,
          ← arcGraph_dist_modActArc ((hbar ^ k * βbar) ^ m) v₀ _,
          ← modActArc_mul, mul_inv_cancel, modActArc_one, SimpleGraph.dist_comm]
    have hArc_lower : (k : ℝ) * t / 20 ≤ stableTransLen (ArcGraph n) (modActArc (braidWordToMod w)) v₀ := by
      rw [hArc_inv]
      have h29 := lemma_2_9_arc_to_curve hMM1 hArcConn hn (hbar ^ k * βbar) x₀ v₀
      linarith
    -- Pick a representative `f` of `braidWordToMod w`.
    obtain ⟨f, hf⟩ := Quot.exists_rep (braidWordToMod w)
    have hPA_f : IsPseudoAnosov (Quot.mk _ f) := by rwa [hf]
    -- Apply Thurston hyperbolization (`hHyp`) + Futer–Schleimer (`hFS`) + BraidAxisDehnFilling (`hFill`) + FKP (`hFKP1`).
    have hHyp_f : IsHyperbolic (BraidMappingTorus f.1) := hHyp n hn f hPA_f
    rcases hFS n hn f v₀ hPA_f hHyp_f with ⟨Γ, v, ω₁, ω₂, h, e, hΓ, hv, hCusp, hArea, hHeight⟩
    rw [hf] at hArea hHeight
    rcases hFill n hn w f Γ ω₁ ω₂ h e hf hΓ hCusp with ⟨q, ε, hε, hDehn⟩
    have hSlope_ge : cuspHeight ω₁ ω₂ h ≤ cuspSlopeLen (q * ω₁ + ε * ω₂) h :=
      cuspHeight_le_cuspSlopeLen hCusp.1.1 hCusp.1.2.1 hCusp.1.2.2.1 q ε hε
    have hHeight_gt13 : 13 < cuspHeight ω₁ ω₂ h := by
      have h1 : 20 * 13 * denomFS / t < k :=
        lt_of_le_of_lt (le_trans (le_max_right _ _) (by dsimp [K_bound]; linarith)) hk_gt
      have h2 : 20 * 13 * denomFS < k * t := (div_lt_iff₀ ht_pos).mp h1
      have h3 : 13 < (k : ℝ) * t / 20 / denomFS := by
        rw [lt_div_iff₀ hdenomFS]; linarith
      have h4 : (k : ℝ) * t / 20 / denomFS ≤
          stableTransLen (ArcGraph n) (modActArc (braidWordToMod w)) v₀ / denomFS :=
        div_le_div_of_nonneg_right hArc_lower hdenomFS.le
      dsimp [denomFS] at h4; linarith
    have h4pi_gt : 2 * Real.pi < 4 * Real.pi := by linarith [Real.pi_pos]
    have h4pi_le13 : 4 * Real.pi ≤ 13 := by linarith [Real.pi_lt_d2]
    have hFKP := hFKP1 n w Γ v ω₁ ω₂ h q ε (4 * Real.pi) hΓ hv hDehn h4pi_gt (by linarith)
    refine ⟨hFKP.1, ?_⟩
    -- Combine `cuspArea / 2 ≤ v` (`cuspArea_div_two_le_covolume`) with `hFKP.2`.
    have hArea_le_v : cuspArea ω₁ ω₂ h / 2 ≤ v :=
      cuspArea_div_two_le_covolume hΓ hv hCusp.1
    have hratio : 1 - (2 * Real.pi / (4 * Real.pi)) ^ 2 = 3 / 4 := by
      have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
      field_simp [hpi]; norm_num
    have hcoeff_pos : 0 < (3 / 4 : ℝ) ^ ((3 : ℝ) / 2) := by positivity
    have hArea_lower : (k : ℝ) * t / (9000 * ((n - 1 : ℕ) : ℝ) ^ 4) < cuspArea ω₁ ω₂ h := by
      have h450 : 0 < 450 * ((n - 1 : ℕ) : ℝ) ^ 4 := by
        have : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ n - 1 by omega)
        positivity
      have h1 : (k : ℝ) * t / 20 / (450 * ((n - 1 : ℕ) : ℝ) ^ 4) ≤
          stableTransLen (ArcGraph n) (modActArc (braidWordToMod w)) v₀ / (450 * ((n - 1 : ℕ) : ℝ) ^ 4) :=
        div_le_div_of_nonneg_right hArc_lower h450.le
      have h2 : (k : ℝ) * t / 20 / (450 * ((n - 1 : ℕ) : ℝ) ^ 4) =
          (k : ℝ) * t / (9000 * ((n - 1 : ℕ) : ℝ) ^ 4) := by ring
      linarith
    have hv_lower : (k : ℝ) * t / (18000 * ((n - 1 : ℕ) : ℝ) ^ 4) ≤ v := by
      have : (k : ℝ) * t / (18000 * ((n - 1 : ℕ) : ℝ) ^ 4) =
          (k : ℝ) * t / (9000 * ((n - 1 : ℕ) : ℝ) ^ 4) / 2 := by ring
      linarith
    have hmul : c * k ≤ (3 / 4 : ℝ) ^ ((3 : ℝ) / 2) * v := by
      have : c * k = (3 / 4 : ℝ) ^ ((3 : ℝ) / 2) * ((k : ℝ) * t / (18000 * ((n - 1 : ℕ) : ℝ) ^ 4)) := by
        dsimp [c]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hv_lower hcoeff_pos.le
    rw [hratio] at hFKP
    linarith [hFKP.2]

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid
