/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.ReImTopology
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Moving points of the plane, and simple closed curves around them

1. Homeomorphisms of `ℂ` with compact support in a given open set, which gather finitely many points of one component
   in a small ball (`exists_gather`).
2. Simple closed curves around given points and off given closed sets, as preimages of circles under such
   homeomorphisms (`exists_curve_around`, `exists_nested_curves`, `exists_two_curves`).
-/

@[expose] public section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid.Plane

open Set Filter Topology

/-- `Φ` is the identity outside a compact subset of `Ω`. -/
def SupportedIn (Φ : ℂ ≃ₜ ℂ) (Ω : Set ℂ) : Prop := ∃ K, IsCompact K ∧ K ⊆ Ω ∧ ∀ z ∉ K, Φ z = z

namespace SupportedIn
variable {Φ Ψ : ℂ ≃ₜ ℂ} {Ω Ω' : Set ℂ}

/-- The identity is a move. -/
lemma refl : SupportedIn (Homeomorph.refl ℂ) Ω := ⟨∅, isCompact_empty, empty_subset _, fun _ _ => rfl⟩

/-- A move inside a set is a move inside every larger set. -/
lemma mono (h : SupportedIn Φ Ω) (hs : Ω ⊆ Ω') : SupportedIn Φ Ω' := by
  obtain ⟨K, hK, hKs, hf⟩ := h; exact ⟨K, hK, hKs.trans hs, hf⟩

/-- A move fixes the points outside its set. -/
lemma apply_of_notMem (h : SupportedIn Φ Ω) {z : ℂ} (hz : z ∉ Ω) : Φ z = z := by
  obtain ⟨K, _, hKs, hf⟩ := h; exact hf z fun h => hz (hKs h)

/-- Moves can be undone. -/
lemma symm (h : SupportedIn Φ Ω) : SupportedIn Φ.symm Ω := by
  obtain ⟨K, hK, hKs, hf⟩ := h
  exact ⟨K, hK, hKs, fun z hz => by rw [Homeomorph.symm_apply_eq, hf z hz]⟩

/-- Moves can be composed. -/
lemma trans (h : SupportedIn Φ Ω) (h' : SupportedIn Ψ Ω) : SupportedIn (Φ.trans Ψ) Ω := by
  obtain ⟨K, hK, hKs, hf⟩ := h; obtain ⟨K', hK', hKs', hf'⟩ := h'
  refine ⟨K ∪ K', hK.union hK', union_subset hKs hKs', fun z hz => ?_⟩
  rw [mem_union, not_or] at hz
  rw [Homeomorph.trans_apply, hf z hz.1, hf' z hz.2]

/-- A move maps its set onto itself. -/
lemma apply_mem_iff (h : SupportedIn Φ Ω) {z : ℂ} : Φ z ∈ Ω ↔ z ∈ Ω := by
  constructor
  · intro hz; by_contra hn; rw [h.apply_of_notMem hn] at hz; exact hn hz
  · intro hz; by_contra hn
    have := h.apply_of_notMem hn
    exact hn (by rw [Φ.injective this]; exact hz)
end SupportedIn

/-- The elementary move: a homeomorphism supported in a ball that takes the centre to a given point of it.
-/
lemma exists_move_in_ball (c p : ℂ) (ρ : ℝ) (hp : ‖p - c‖ < ρ) :
    ∃ Φ : ℂ ≃ₜ ℂ, (∀ z ∉ Metric.closedBall c ρ, Φ z = z) ∧ Φ c = p := by
  have hρ : 0 < ρ := (norm_nonneg _).trans_lt hp
  let g : ℂ → ℂ := fun z => z + ((max 0 (1 - ‖z - c‖ / ρ) : ℝ) : ℂ) * (p - c)
  let k : NNReal := ⟨‖p - c‖ / ρ, by positivity⟩
  have hk : k < 1 := by
    rw [← NNReal.coe_lt_coe]; exact (div_lt_one hρ).mpr hp
  have hg : ApproximatesLinearOn g ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) univ k := by
    intro x _ y _
    have h1 : g x - g y - ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) (x - y) =
        ((max 0 (1 - ‖x - c‖ / ρ) - max 0 (1 - ‖y - c‖ / ρ) : ℝ) : ℂ) * (p - c) := by
      simp [g]; ring
    rw [h1, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h2 : |max 0 (1 - ‖x - c‖ / ρ) - max 0 (1 - ‖y - c‖ / ρ)| ≤ ‖x - y‖ / ρ := by
      rw [max_comm 0, max_comm 0]
      refine (abs_max_sub_max_le_abs (1 - ‖x - c‖ / ρ) (1 - ‖y - c‖ / ρ) 0).trans ?_
      rw [show (1 - ‖x - c‖ / ρ) - (1 - ‖y - c‖ / ρ) = (‖y - c‖ - ‖x - c‖) / ρ by ring, abs_div, abs_of_pos hρ]
      gcongr
      refine (abs_norm_sub_norm_le _ _).trans ?_
      rw [sub_sub_sub_cancel_right, norm_sub_rev]
    calc _ ≤ ‖x - y‖ / ρ * ‖p - c‖ := by gcongr
      _ = k * ‖x - y‖ := by change _ = ‖p - c‖ / ρ * ‖x - y‖; ring
  have hc : Subsingleton ℂ ∨ k < ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    right
    have : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ = 1 := by
      ext; exact ContinuousLinearMap.norm_id
    rw [this, inv_one]; exact hk
  refine ⟨hg.toHomeomorph g hc, fun z hz => ?_, ?_⟩
  · change g z = z
    have : 1 - ‖z - c‖ / ρ ≤ 0 := by
      rw [Metric.mem_closedBall, dist_eq_norm, not_le] at hz
      rw [sub_nonpos, one_le_div hρ]; exact hz.le
    simp [g, max_eq_left this]
  · change g c = p
    simp [g]

/-- Chains elementary moves along a path. -/
lemma exists_move {Ω : Set ℂ} (hΩ : IsOpen Ω) {x y : ℂ} (h : JoinedIn Ω x y) :
    ∃ Φ : ℂ ≃ₜ ℂ, SupportedIn Φ Ω ∧ Φ x = y := by
  let O : Set ℂ := {z | ∃ Φ : ℂ ≃ₜ ℂ, SupportedIn Φ Ω ∧ Φ x = z}
  have hloc : ∀ z ∈ Ω, ∃ ρ > 0, ∀ w ∈ Metric.ball z ρ, ∃ Φ : ℂ ≃ₜ ℂ, SupportedIn Φ Ω ∧ Φ z = w := by
    intro z hz
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hΩ z hz
    refine ⟨ε / 2, by positivity, fun w hw => ?_⟩
    obtain ⟨Φ, h1, h2⟩ := exists_move_in_ball z w (ε / 2) (by rwa [← dist_eq_norm])
    exact ⟨Φ, ⟨_, isCompact_closedBall z (ε / 2),
      (Metric.closedBall_subset_ball (by linarith)).trans hb, h1⟩, h2⟩
  obtain ⟨γ, hγ⟩ := h
  have hcl : IsClopen (γ ⁻¹' O) := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro t ht
      obtain ⟨ρ, hρ, hmove⟩ := hloc (γ t) (hγ t)
      filter_upwards [γ.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hρ)] with s hs hsO
      obtain ⟨Φ, hΦ, h1⟩ := hmove _ hs
      obtain ⟨Ψ, hΨ, h2⟩ := hsO
      exact ht ⟨Ψ.trans Φ.symm, hΨ.trans hΦ.symm, by
        rw [Homeomorph.trans_apply, h2, Homeomorph.symm_apply_eq, h1]⟩
    · rw [isOpen_iff_mem_nhds]
      rintro t ⟨Ψ, hΨ, h2⟩
      obtain ⟨ρ, hρ, hmove⟩ := hloc (γ t) (hγ t)
      filter_upwards [γ.continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hρ)] with s hs
      obtain ⟨Φ, hΦ, h1⟩ := hmove _ hs
      exact ⟨Ψ.trans Φ, hΨ.trans hΦ, by rw [Homeomorph.trans_apply, h2, h1]⟩
  have huniv := hcl.eq_univ ⟨0, Homeomorph.refl ℂ, SupportedIn.refl, by simp⟩
  have : (1 : unitInterval) ∈ γ ⁻¹' O := huniv ▸ mem_univ _
  simpa [O] using this

/-- A point does not separate an open connected subset of the plane, so points can be moved one at a time
around the others. -/
lemma joinedIn_sdiff_singleton {Ω : Set ℂ} (hΩ : IsOpen Ω) {x y z : ℂ} (h : JoinedIn Ω x y)
    (hx : x ≠ z) (hy : y ≠ z) : JoinedIn (Ω \ {z}) x y := by
  classical
  by_cases hz : z ∈ Ω
  swap
  · rwa [sdiff_singleton_eq_self hz]
  -- an open ball about `z` contained in `Ω`
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hΩ z hz
  obtain ⟨Φ, ⟨K, hK, hKs, hf⟩, hΦ⟩ := exists_move hΩ h
  by_cases hxy : x = y
  · subst hxy; exact JoinedIn.refl ⟨h.source_mem, hx⟩
  -- the punctured ball about `z` is path connected, so the path component of `x` extends over `z` if it meets that ball
  have hopen : IsOpen (Ω \ {z}) := hΩ.sdiff isClosed_singleton
  have hball : IsPathConnected (Metric.ball z ε \ {z}) := by
    have := (isPathConnected_compl_singleton_of_one_lt_rank (E := ℂ) (by rw [Complex.rank_real_complex]; exact Cardinal.one_lt_two) (0:ℂ))
    have hmap : (fun w : ℂ => z + ((ε / (1 + ‖w‖) : ℝ) : ℂ) * w) '' {0}ᶜ = Metric.ball z ε \ {z} := by
      ext w
      simp only [mem_image, mem_compl_iff, mem_singleton_iff, Set.mem_sdiff, Metric.mem_ball, dist_eq_norm]
      constructor
      · rintro ⟨v, hv, rfl⟩
        have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
        refine ⟨?_, ?_⟩
        · rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
            div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
        · intro h
          have : ((ε / (1 + ‖v‖) : ℝ) : ℂ) * v = 0 := by simpa using h
          rcases mul_eq_zero.mp this with h | h
          · have : ε / (1 + ‖v‖) = 0 := by exact_mod_cast h
            have h2 : 0 < ε / (1 + ‖v‖) := by positivity
            exact h2.ne' this
          · exact hv h
      · rintro ⟨h1, h2⟩
        have hw : 0 < ‖w - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h2)
        have hd : 0 < ε - ‖w - z‖ := by linarith
        refine ⟨((1 / (ε - ‖w - z‖) : ℝ) : ℂ) * (w - z), ?_, ?_⟩
        · refine mul_ne_zero ?_ (sub_ne_zero.mpr h2)
          exact_mod_cast (by positivity : (1 / (ε - ‖w - z‖) : ℝ) ≠ 0)
        · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), ← mul_assoc,
            ← Complex.ofReal_mul]
          have : ε / (1 + 1 / (ε - ‖w - z‖) * ‖w - z‖) * (1 / (ε - ‖w - z‖)) = 1 := by
            field_simp; ring
          rw [this]; simp
    rw [← hmap]
    refine this.image ?_
    refine continuous_const.add (Continuous.mul (Complex.continuous_ofReal.comp
      (continuous_const.div (continuous_const.add continuous_norm) fun w => by positivity)) continuous_id)
  -- path component of `x` in `Ω \ {z}`, together with `z` when adjacent
  let P := pathComponentIn (Ω \ {z}) x
  have hxP : x ∈ P := mem_pathComponentIn_self ⟨h.source_mem, hx⟩
  have hPo : IsOpen P := hopen.pathComponentIn x
  by_contra hno
  let Q := pathComponentIn (Ω \ {z}) y
  have hQy : y ∈ Q := mem_pathComponentIn_self ⟨h.target_mem, hy⟩
  obtain ⟨γ, hγ⟩ := h
  -- does the punctured ball belong to `P`?
  obtain ⟨b, hbmem⟩ := hball.nonempty
  have hballsub : Metric.ball z ε \ {z} ⊆ Ω \ {z} := sdiff_subset_sdiff_left hb
  have htest : ∀ w ∈ Metric.ball z ε \ {z}, (w ∈ P ↔ b ∈ P) := fun w hw =>
    ⟨fun h => JoinedIn.trans h ((hball.joinedIn w hw b hbmem).mono hballsub),
     fun h => JoinedIn.trans h ((hball.joinedIn b hbmem w hw).mono hballsub)⟩
  let T : Set ℂ := if b ∈ P then P ∪ {z} else P
  have hTo : ∀ w ∈ Ω, (w ∈ T ∧ T ∈ 𝓝 w) ∨ (w ∉ T ∧ Tᶜ ∈ 𝓝 w) := by
    intro w hw
    by_cases hwz : w = z
    · subst hwz
      by_cases hbP : b ∈ P
      · left; simp only [T, ite_eq_left hbP]
        refine ⟨Or.inr rfl, mem_of_superset (Metric.ball_mem_nhds w hε) fun v hv => ?_⟩
        by_cases hvw : v = w
        · exact Or.inr hvw
        · exact Or.inl ((htest v ⟨hv, hvw⟩).mpr hbP)
      · right; simp only [T, ite_eq_right hbP]
        refine ⟨fun h => (pathComponentIn_subset h).2 rfl,
          mem_of_superset (Metric.ball_mem_nhds w hε) fun v hv hvP => ?_⟩
        exact hbP ((htest v ⟨hv, (pathComponentIn_subset hvP).2⟩).mp hvP)
    · have hwΩ : w ∈ Ω \ {z} := ⟨hw, hwz⟩
      have hTw : ∀ v, v ≠ z → (v ∈ T ↔ v ∈ P) := fun v hv => by
        by_cases hbP : b ∈ P
        · simp only [T, ite_eq_left hbP, mem_union, mem_singleton_iff, hv, or_false]
        · simp only [T, ite_eq_right hbP]
      by_cases hwP : w ∈ P
      · left
        refine ⟨(hTw w hwz).mpr hwP, mem_of_superset (hPo.mem_nhds hwP) fun v hv =>
          (hTw v (pathComponentIn_subset hv).2).mpr hv⟩
      · right
        refine ⟨fun h => hwP ((hTw w hwz).mp h),
          mem_of_superset ((hopen.pathComponentIn w).mem_nhds (mem_pathComponentIn_self hwΩ)) fun v hv hvT => ?_⟩
        have hvP := (hTw v (pathComponentIn_subset hv).2).mp hvT
        exact hwP (JoinedIn.trans hvP (JoinedIn.symm hv))
  have hclopen : IsClopen (γ ⁻¹' T) := by
    constructor
    · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
      intro t ht
      rcases hTo _ (hγ t) with h | h
      · exact absurd h.1 ht
      · exact γ.continuous.continuousAt.preimage_mem_nhds h.2
    · rw [isOpen_iff_mem_nhds]
      intro t ht
      rcases hTo _ (hγ t) with h | h
      · exact γ.continuous.continuousAt.preimage_mem_nhds h.2
      · exact absurd ht h.1
  have hPT : ∀ v, v ≠ z → (v ∈ T ↔ v ∈ P) := fun v hv => by
    by_cases hbP : b ∈ P
    · simp only [T, ite_eq_left hbP, mem_union, mem_singleton_iff, hv, or_false]
    · simp only [T, ite_eq_right hbP]
  have huniv := hclopen.eq_univ ⟨0, by change γ 0 ∈ T; rw [γ.source]; exact (hPT x hx).mpr hxP⟩
  have : γ 1 ∈ T := (huniv ▸ mem_univ _ : (1 : unitInterval) ∈ γ ⁻¹' T)
  rw [γ.target] at this
  exact hno ((hPT y hy).mp this)

/-- The same for finitely many points. -/
lemma joinedIn_sdiff_finite {Ω : Set ℂ} (hΩ : IsOpen Ω) {x y : ℂ} (h : JoinedIn Ω x y) (F : Finset ℂ)
    (hx : x ∉ F) (hy : y ∉ F) : JoinedIn (Ω \ F) x y := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using h
  | insert a F _ ih =>
    rw [Finset.mem_insert, not_or] at hx hy
    have := joinedIn_sdiff_singleton (hΩ.sdiff F.finite_toSet.isClosed) (ih hx.2 hy.2) hx.1 hy.1
    refine this.mono fun v hv => ⟨hv.1.1, fun hva => ?_⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hva) with h' | h'
    · exact hv.2 h'
    · exact hv.1.2 (Finset.mem_coe.mpr h')

/-- Moves finitely many points of an open connected set into a small ball while the points of `T` stay
fixed. -/
lemma exists_gather {W : Set ℂ} (hW : IsOpen W) {z : ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hball : Metric.ball z ρ ⊆ W) (F : Finset ℂ) :
    ∀ T : Finset ℂ, Disjoint F T → (∀ a ∈ F, JoinedIn W z a) →
      ∃ Φ : ℂ ≃ₜ ℂ, SupportedIn Φ (W \ T) ∧ ∀ a ∈ F, Φ a ∈ Metric.ball z ρ := by
  classical
  induction F using Finset.induction_on with
  | empty => exact fun T _ _ => ⟨Homeomorph.refl ℂ, SupportedIn.refl, by simp⟩
  | insert a F haF ih =>
    intro T hdisj hjoin
    rw [Finset.disjoint_insert_left] at hdisj
    obtain ⟨Φ, hΦ, hΦF⟩ := ih (insert a T)
      (Finset.disjoint_insert_right.mpr ⟨haF, hdisj.2⟩) fun b hb => hjoin b (Finset.mem_insert_of_mem hb)
    have hΦa : Φ a = a := hΦ.apply_of_notMem fun h => h.2 (by simp)
    let T' : Finset ℂ := T ∪ F.image Φ
    have hinf : (Metric.ball z ρ).Infinite := infinite_of_mem_nhds z (Metric.ball_mem_nhds z hρ)
    obtain ⟨p, hp, hpT⟩ := (hinf.sdiff T'.finite_toSet).nonempty
    have haT' : a ∉ T' := by
      simp only [T', Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
      exact ⟨hdisj.1, fun b hb h => haF (by rw [← hΦa] at h; exact Φ.injective h ▸ hb)⟩
    have hzp : JoinedIn W z p := (((convex_ball z ρ).isPathConnected ⟨z, Metric.mem_ball_self hρ⟩).joinedIn
      z (Metric.mem_ball_self hρ) p hp).mono hball
    obtain ⟨Ψ, hΨ, hΨa⟩ := exists_move (hW.sdiff T'.finite_toSet.isClosed)
      (joinedIn_sdiff_finite hW ((hjoin a (Finset.mem_insert_self _ _)).symm.trans hzp) T' haT'
        (fun h => hpT (Finset.mem_coe.mpr h)))
    have hΦ' : SupportedIn Φ (W \ T) := hΦ.mono fun v hv =>
      ⟨hv.1, fun h => hv.2 (Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_coe.mp h)))⟩
    have hΨ' : SupportedIn Ψ (W \ T) := hΨ.mono fun v hv =>
      ⟨hv.1, fun h => hv.2 (Finset.mem_coe.mpr (Finset.mem_union_left _ (Finset.mem_coe.mp h)))⟩
    refine ⟨Φ.trans Ψ, hΦ'.trans hΨ', fun b hb => ?_⟩
    · rw [Homeomorph.trans_apply]
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · rw [hΦa, hΨa]; exact hp
      · rw [hΨ.apply_of_notMem fun h => h.2 (Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb')))]
        exact hΦF b hb'

/-- Keeps a small ball about a point at rest while the other points move. -/
lemma SupportedIn.exists_ball {Φ : ℂ ≃ₜ ℂ} {Ω : Set ℂ} (h : SupportedIn Φ Ω) {z : ℂ} (hz : z ∉ Ω) :
    ∃ ε > 0, ∀ w ∈ Metric.ball z ε, Φ w = w := by
  obtain ⟨K, hK, hKs, hf⟩ := h
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl z fun h => hz (hKs h)
  exact ⟨ε, hε, fun w hw => hf w (hb hw)⟩

/-- Points of a ball inside a set are joined in the set. -/
lemma ball_joinedIn {S : Set ℂ} {z : ℂ} {ρ : ℝ} (hb : Metric.ball z ρ ⊆ S) {u v : ℂ}
    (hu : u ∈ Metric.ball z ρ) (hv : v ∈ Metric.ball z ρ) : JoinedIn S u v :=
  (((convex_ball z ρ).isPathConnected ⟨u, hu⟩).joinedIn u hu v hv).mono hb

/-- A radius for the small ball in which the points are gathered. -/
lemma exists_radius {S : Set ℂ} (hS : IsClosed S) {z : ℂ} (hz : z ∉ S) (T : Finset ℂ) (hzT : z ∉ T) :
    ∃ ρ > 0, Metric.ball z ρ ⊆ pathComponentIn Sᶜ z ∧ ∀ a ∈ T, ρ ≤ ‖a - z‖ := by
  have ho : IsOpen (pathComponentIn Sᶜ z ∩ (T : Set ℂ)ᶜ) :=
    (hS.isOpen_compl.pathComponentIn z).inter T.finite_toSet.isClosed.isOpen_compl
  obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.mp ho z ⟨mem_pathComponentIn_self hz, by simpa using hzT⟩
  refine ⟨ρ, hρ, fun w hw => (hb hw).1, fun a ha => ?_⟩
  by_contra hlt
  exact (hb (show a ∈ Metric.ball z ρ by rw [Metric.mem_ball, dist_eq_norm]; exact not_le.mp hlt)).2
    (Finset.mem_coe.mpr ha)

/-- The boundary curve of one side of an arc: the preimage of a circle under a homeomorphism `Θ` encloses
the points of `F` and leaves out `T` and everything not joined to `z` off `S`. -/
theorem exists_curve_around {S : Set ℂ} (hS : IsClosed S) (F T : Finset ℂ) (hFT : Disjoint F T)
    {z : ℂ} (hzF : z ∈ F) (hF : ∀ a ∈ F, JoinedIn Sᶜ z a) :
    ∃ (Θ : ℂ ≃ₜ ℂ) (r : ℝ), 0 < r ∧ (∀ a ∈ F, ‖Θ a - z‖ < r) ∧ (∀ a ∈ T, r < ‖Θ a - z‖) ∧
      ∀ a, ¬ JoinedIn Sᶜ z a → r < ‖Θ a - z‖ := by
  have hz : z ∉ S := (hF z hzF).source_mem
  obtain ⟨ρ, hρ, hb, hT⟩ := exists_radius hS hz T (Finset.disjoint_left.mp hFT hzF)
  obtain ⟨Φ, hΦ, hΦF⟩ := exists_gather (hS.isOpen_compl.pathComponentIn z) (half_pos hρ)
    ((Metric.ball_subset_ball (by linarith)).trans hb) F T hFT fun a ha =>
      (isPathConnected_pathComponentIn hz).joinedIn z (mem_pathComponentIn_self hz) a (hF a ha)
  refine ⟨Φ, ρ / 2, by positivity, fun a ha => ?_, fun a ha => ?_, fun a ha => ?_⟩
  · have := hΦF a ha; rwa [Metric.mem_ball, dist_eq_norm] at this
  · rw [hΦ.apply_of_notMem fun h => h.2 (Finset.mem_coe.mpr ha)]
    linarith [hT a ha]
  · rw [hΦ.apply_of_notMem fun h => ha h.1]
    by_contra hlt
    exact ha (hb (by rw [Metric.mem_ball, dist_eq_norm]; linarith))

/-- The curve that joins the two arcs of an edge in Lemma 2.9: a circle around two points `x`, `y` that are
joined off both arcs, and for each arc a curve around the side of `x` that does not meet it. -/
theorem exists_nested_curves {S : Fin 2 → Set ℂ} (hS : ∀ i, IsClosed (S i)) (P : Finset ℂ) {x y : ℂ}
    (hxP : x ∈ P) (hxy : JoinedIn (S 0 ∪ S 1)ᶜ x y) :
    ∃ (Θ : ℂ ≃ₜ ℂ) (r : ℝ), 0 < r ∧ ‖Θ x - x‖ < r ∧ ‖Θ y - x‖ < r ∧
      (∀ a ∈ P, a ≠ x → a ≠ y → r < ‖Θ a - x‖) ∧
      (∀ a, ¬ JoinedIn (S 0 ∪ S 1)ᶜ x a → r < ‖Θ a - x‖) ∧
      ∀ i, ∃ (Ψ : ℂ ≃ₜ ℂ) (R : ℝ), 0 < R ∧ (∀ a ∈ P, JoinedIn (S i)ᶜ x a → ‖Ψ a - x‖ < R) ∧
        (∀ a, ¬ JoinedIn (S i)ᶜ x a → R < ‖Ψ a - x‖) ∧ ∀ w, ‖Θ w - x‖ = r → ‖Ψ w - x‖ ≠ R := by
  classical
  have hU : IsClosed (S 0 ∪ S 1) := (hS 0).union (hS 1)
  have hsub : ∀ i, (S 0 ∪ S 1)ᶜ ⊆ (S i)ᶜ := fun i => compl_subset_compl.mpr (by
    fin_cases i; exacts [subset_union_left, subset_union_right])
  have hx : x ∉ S 0 ∪ S 1 := hxy.source_mem
  let T : Finset ℂ := P \ {x, y}
  obtain ⟨ρ, hρ, hb, hT⟩ := exists_radius hU hx T (by simp [T])
  let R := ρ / 2
  have hR : 0 < R := by positivity
  have hRρ : R < ρ := half_lt_self hρ
  have hXo := hU.isOpen_compl.pathComponentIn x
  have hdXY : Disjoint ({x, y} : Finset ℂ) T := Finset.disjoint_sdiff
  obtain ⟨Φ, hΦ, hΦF⟩ := exists_gather hXo hR
    ((Metric.ball_subset_ball hRρ.le).trans hb) {x, y} T hdXY fun a ha => by
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact JoinedIn.refl (mem_pathComponentIn_self hx)
      · rw [Finset.mem_singleton.mp ha]
        exact (isPathConnected_pathComponentIn hx).joinedIn x (mem_pathComponentIn_self hx) y hxy
  have hW : ∀ i, ∃ Ψ : ℂ ≃ₜ ℂ, SupportedIn Ψ (pathComponentIn (S i)ᶜ x \ (({x} : Finset ℂ) : Set ℂ)) ∧
      ∀ a ∈ (P \ {x, y}).filter (fun a => JoinedIn (S i)ᶜ x a), Ψ a ∈ Metric.ball x R := fun i =>
    exists_gather ((hS i).isOpen_compl.pathComponentIn x) hR
      ((Metric.ball_subset_ball hRρ.le).trans (hb.trans (pathComponentIn_mono (hsub i)))) _ _
      (by rw [Finset.disjoint_singleton_right]; simp) fun a ha =>
        (isPathConnected_pathComponentIn (hsub i hx)).joinedIn x (mem_pathComponentIn_self (hsub i hx)) a
          (Finset.mem_filter.mp ha).2
  choose Ψ hΨ hΨF using hW
  choose ε hε hfix using fun i => (hΨ i).exists_ball (z := x) (by simp)
  let r := min (min (ε 0) (ε 1)) R / 2
  have hm : 0 < min (min (ε 0) (ε 1)) R := lt_min (lt_min (hε 0) (hε 1)) hR
  have hr : 0 < r := by positivity
  have hrm : r < min (min (ε 0) (ε 1)) R := half_lt_self hm
  have hrR : r < R := hrm.trans_le (min_le_right _ _)
  have hrε : ∀ i, r < ε i := fun i => by
    refine (hrm.trans_le (min_le_left _ _)).trans_le ?_
    fin_cases i; exacts [min_le_left _ _, min_le_right _ _]
  obtain ⟨Λ, hΛ, hΛF⟩ := exists_gather (W := Metric.ball x R) Metric.isOpen_ball (z := x) hr
    (Metric.ball_subset_ball hrR.le) (({x, y} : Finset ℂ).image Φ) ∅ (Finset.disjoint_empty_right _)
    fun a ha => by
      obtain ⟨b, hb', rfl⟩ := Finset.mem_image.mp ha
      exact ball_joinedIn subset_rfl (Metric.mem_ball_self hR) (hΦF b hb')
  have hin : ∀ a ∈ ({x, y} : Finset ℂ), Λ (Φ a) ∈ Metric.ball x r := fun a ha =>
    hΛF _ (Finset.mem_image_of_mem _ ha)
  have hfar : ∀ a, ρ ≤ ‖a - x‖ → Φ a = a → Λ (Φ a) = a := fun a ha hf => by
    rw [hf]
    exact hΛ.apply_of_notMem fun h => by
      have := h.1; rw [Metric.mem_ball, dist_eq_norm] at this; linarith
  have hTfix : ∀ a ∈ T, Λ (Φ a) = a := fun a ha =>
    hfar a (hT a ha) (hΦ.apply_of_notMem fun h => h.2 (Finset.mem_coe.mpr ha))
  have hnorm : ∀ {a s}, a ∈ Metric.ball x s → ‖a - x‖ < s := fun h => by
    rwa [Metric.mem_ball, dist_eq_norm] at h
  have hout : ∀ a, ¬ JoinedIn (S 0 ∪ S 1)ᶜ x a → ρ ≤ ‖a - x‖ := fun a ha => by
    by_contra hlt
    exact ha (hb (by rw [Metric.mem_ball, dist_eq_norm]; exact not_le.mp hlt))
  have hXfix : ∀ a, ¬ JoinedIn (S 0 ∪ S 1)ᶜ x a → Λ (Φ a) = a := fun a ha =>
    hfar a (hout a ha) (hΦ.apply_of_notMem fun h => ha h.1)
  refine ⟨Φ.trans Λ, r, hr, hnorm (hin x (by simp)), hnorm (hin y (by simp)), fun a ha h1 h2 => ?_,
    fun a ha => ?_, fun i => ⟨(Φ.trans Λ).trans (Ψ i), R, hR, fun a ha hj => ?_, fun a ha => ?_, fun w hw => ?_⟩⟩
  · have haT : a ∈ T := by simp [T, ha, h1, h2]
    rw [Homeomorph.trans_apply, hTfix a haT]; linarith [hT a haT]
  · rw [Homeomorph.trans_apply, hXfix a ha]; linarith [hout a ha]
  · rw [Homeomorph.trans_apply, Homeomorph.trans_apply]
    by_cases haxy : a ∈ ({x, y} : Finset ℂ)
    · have h1 := hin a haxy
      rw [hfix i _ (Metric.ball_subset_ball (hrε i).le h1)]
      exact (hnorm h1).trans hrR
    · have haT : a ∈ P \ {x, y} := Finset.mem_sdiff.mpr ⟨ha, haxy⟩
      rw [hTfix a haT]
      exact hnorm (hΨF i a (Finset.mem_filter.mpr ⟨haT, hj⟩))
  · have ha' : ¬ JoinedIn (S 0 ∪ S 1)ᶜ x a := fun h => ha (h.mono (hsub i))
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hXfix a ha',
      (hΨ i).apply_of_notMem fun h => ha h.1]
    linarith [hout a ha']
  · rw [Homeomorph.trans_apply, hfix i _ (by
      rw [Metric.mem_ball, dist_eq_norm, hw]; exact hrε i), hw]
    exact hrR.ne

/-- The first time a path reaches the level `r`. -/
lemma exists_first_hit {a c : ℂ} (γ : Path a c) {g : ℂ → ℝ} (hg : Continuous g) {r : ℝ} (ha : r < g a)
    (hc : ∃ t, g (γ t) ≤ r) : ∃ t₀ : unitInterval, g (γ t₀) = r ∧ ∀ t < t₀, r < g (γ t) := by
  let Z : Set unitInterval := {t | g (γ t) ≤ r}
  have hZ : IsClosed Z := isClosed_le (hg.comp γ.continuous) continuous_const
  obtain ⟨t₀, ht₀⟩ := hZ.isCompact.exists_isLeast (hc.elim fun t ht => ⟨t, ht⟩)
  have hlt : ∀ t < t₀, r < g (γ t) := fun t ht => by
    by_contra h; exact absurd (ht₀.2 (not_lt.mp h)) (not_le.mpr ht)
  refine ⟨t₀, le_antisymm ht₀.1 ?_, hlt⟩
  by_contra hcon
  rw [not_le] at hcon
  have h0 : (0 : unitInterval) < t₀ := by
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t₀)) with h | h
    · rw [← h, γ.source] at hcon; exact absurd hcon (not_lt.mpr ha.le)
    · exact h
  have hcont : Continuous fun s : unitInterval => g (γ s) := hg.comp γ.continuous
  have hIcc : r ∈ (fun s : unitInterval => g (γ s)) '' Icc 0 t₀ := by
    refine intermediate_value_Icc' h0.le hcont.continuousOn ⟨hcon.le, ?_⟩
    simpa using ha.le
  obtain ⟨s, hs, hsr⟩ := hIcc
  have := ht₀.2 (show s ∈ Z from hsr.le)
  have hst : s = t₀ := le_antisymm hs.2 this
  subst hst
  exact absurd hsr hcon.ne

/-- The part of a path up to a given time. -/
lemma joinedIn_of_path_le {a c : ℂ} {Ω : Set ℂ} (γ : Path a c) (t₀ : unitInterval)
    (h : ∀ t ≤ t₀, γ t ∈ Ω) : JoinedIn Ω a (γ t₀) := by
  refine ⟨{ toFun := fun s => γ (s * t₀)
            continuous_toFun := γ.continuous.comp (continuous_id.mul continuous_const)
            source' := by simp
            target' := by simp }, fun s => h _ unitInterval.mul_le_right⟩

/-- The case of four punctures on the sphere in which the two curves separate different pairs: both are
preimages of circles under one homeomorphism, so they meet at most twice. -/
theorem exists_two_curves {S₁ S₂ : Set ℂ} (h₁ : IsClosed S₁) (h₂ : IsClosed S₂) {a b c : ℂ}
    (hbc : JoinedIn S₁ᶜ c b) (hac : JoinedIn S₂ᶜ a c) (ha : ¬ JoinedIn S₁ᶜ c a)
    (hb : ¬ JoinedIn S₂ᶜ c b)
    (hpig : ∀ c', JoinedIn S₁ᶜ c c' → JoinedIn S₂ᶜ c c' → JoinedIn (S₁ ∪ S₂)ᶜ c c') :
    ∃ (Θ : ℂ ≃ₜ ℂ) (c₁ c₂ : ℂ) (r₁ r₂ : ℝ), 0 < r₁ ∧ 0 < r₂ ∧ c₁ ≠ c₂ ∧
      ‖Θ b - c₁‖ < r₁ ∧ ‖Θ c - c₁‖ < r₁ ∧ r₁ < ‖Θ a - c₁‖ ∧ (∀ w ∈ S₁, r₁ < ‖Θ w - c₁‖) ∧
      ‖Θ a - c₂‖ < r₂ ∧ ‖Θ c - c₂‖ < r₂ ∧ r₂ < ‖Θ b - c₂‖ ∧ (∀ w ∈ S₂, r₂ < ‖Θ w - c₂‖) := by
  classical
  obtain ⟨Θ, r, hr, hin, -, hout⟩ := exists_curve_around h₁ {c, b} ∅ (Finset.disjoint_empty_right _)
    (z := c) (by simp) (by
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · exact JoinedIn.refl hbc.source_mem
      · rw [Finset.mem_singleton.mp hv]; exact hbc)
  have hcin := hin c (by simp)
  have hbin := hin b (by simp)
  have hjoinS1 : ∀ w, ‖Θ w - c‖ ≤ r → JoinedIn S₁ᶜ c w := fun w hw => by
    by_contra h; exact absurd (hout w h) (not_lt.mpr hw)
  have hS1out : ∀ w ∈ S₁, r < ‖Θ w - c‖ := fun w hw => hout w fun h => h.target_mem hw
  let g : ℂ → ℝ := fun w => ‖Θ w - c‖
  have hg : Continuous g := (Θ.continuous.sub continuous_const).norm
  obtain ⟨γ, hγ⟩ := hac
  obtain ⟨t₀, ht₀, hlt⟩ := exists_first_hit γ hg (hout a ha) ⟨1, by rw [γ.target]; exact hcin.le⟩
  let x := γ t₀
  let p := Θ x
  have hpc : ‖p - c‖ = r := ht₀
  have hxS2 : x ∉ S₂ := hγ t₀
  have hcx2 : JoinedIn S₂ᶜ c x := (joinedIn_of_path_le γ.symm (unitInterval.symm t₀)
    (fun t _ => hγ _)) |> fun h => by simpa [x] using h
  -- a small disc about `p`
  have hopen : IsOpen (Θ.symm ⁻¹' S₂ᶜ ∩ {Θ b}ᶜ) :=
    (h₂.isOpen_compl.preimage Θ.symm.continuous).inter isClosed_singleton.isOpen_compl
  obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.mp hopen p ⟨by simpa [p] using hxS2, fun h => by
    have : p = Θ b := h
    rw [this] at hpc; exact absurd hpc hbin.ne⟩
  let ε₂ := ε / 2
  have hε₂ : 0 < ε₂ := by positivity
  have hεε : ε₂ < ε := half_lt_self hε
  -- a point just inside the first circle
  let s : ℝ := min (1 / 2) (ε₂ / (2 * r))
  have hs0 : 0 < s := by positivity
  have hs1 : s ≤ 1 / 2 := min_le_left _ _
  have hs2 : s * r < ε₂ := by
    have : s * r ≤ ε₂ / (2 * r) * r := by gcongr; exact min_le_right _ _
    have h' : ε₂ / (2 * r) * r = ε₂ / 2 := by field_simp
    linarith
  let p' : ℂ := p - (s : ℂ) * (p - c)
  have hp'B : ‖p' - p‖ < ε₂ := by
    rw [show p' - p = -((s : ℂ) * (p - c)) by simp [p'], norm_neg, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs0, hpc]; exact hs2
  have hp'c : ‖p' - c‖ < r := by
    rw [show p' - c = ((1 - s : ℝ) : ℂ) * (p - c) by simp [p']; ring, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (by linarith), hpc]; nlinarith
  let c' := Θ.symm p'
  have hΘc' : Θ c' = p' := Θ.apply_symm_apply _
  have hc1 : JoinedIn S₁ᶜ c c' := hjoinS1 c' (by rw [hΘc']; exact hp'c.le)
  have hBjoin : ∀ u ∈ Metric.ball p ε, JoinedIn S₂ᶜ x (Θ.symm u) := fun u hu => by
    have h1 : JoinedIn (Metric.ball p ε) p u := ball_joinedIn subset_rfl (Metric.mem_ball_self hε) hu
    have h2 := h1.map (f := Θ.symm) Θ.symm.continuous.continuousOn
    rw [show Θ.symm p = x from Θ.symm_apply_apply x] at h2
    exact h2.mono (by rintro _ ⟨v, hv, rfl⟩; exact (hB hv).1)
  have hc2 : JoinedIn S₂ᶜ c c' := hcx2.trans (hBjoin p' (by
    rw [Metric.mem_ball, dist_eq_norm]; linarith))
  have hca : c ≠ a := fun h => ha (h ▸ JoinedIn.refl hbc.source_mem)
  have hcb : c ≠ b := fun h => hb (h ▸ JoinedIn.refl hc2.source_mem)
  have hc'a : c' ≠ a := fun h => ha (h ▸ hc1)
  have hc'b : c' ≠ b := fun h => hb (h ▸ hc2)
  have hUo : IsOpen (S₁ ∪ S₂)ᶜ := (h₁.union h₂).isOpen_compl
  obtain ⟨Φ, hΦ, hΦc⟩ := exists_move (hUo.sdiff ({a, b} : Finset ℂ).finite_toSet.isClosed)
    (joinedIn_sdiff_finite hUo (hpig c' hc1 hc2) {a, b} (by simp [hca, hcb]) (by simp [hc'a, hc'b]))
  have hΦa : Φ a = a := hΦ.apply_of_notMem fun h => h.2 (by simp)
  have hΦb : Φ b = b := hΦ.apply_of_notMem fun h => h.2 (by simp)
  have hΦS : ∀ w ∈ S₁ ∪ S₂, Φ w = w := fun w hw => hΦ.apply_of_notMem fun h => h.1 hw
  -- a point on the path just before the first circle
  have h0t : (0 : unitInterval) < t₀ := by
    rcases eq_or_lt_of_le (unitInterval.nonneg' (t := t₀)) with h | h
    · exfalso; rw [← h, γ.source] at ht₀; exact absurd ht₀ (hout a ha).ne'
    · exact h
  obtain ⟨t₁, ht₁, ht₁B⟩ : ∃ t₁ < t₀, Θ (γ t₁) ∈ Metric.ball p ε₂ := by
    have hnh : (fun t => Θ (γ t)) ⁻¹' Metric.ball p ε₂ ∈ 𝓝 t₀ :=
      (Θ.continuous.comp γ.continuous).continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hε₂)
    have hfreq : (𝓝[<] t₀).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, h0t⟩
    obtain ⟨t₁, h1, h2⟩ := ((mem_nhdsWithin_of_mem_nhds hnh : _ ∈ 𝓝[<] t₀)
      |> fun h => Filter.nonempty_of_mem (Filter.inter_mem h self_mem_nhdsWithin))
    exact ⟨t₁, h2, h1⟩
  let V : Set ℂ := (S₂ ∪ {w | g w ≤ r})ᶜ
  have hVo : IsOpen V := (h₂.union (isClosed_le hg continuous_const)).isOpen_compl
  obtain ⟨Ψ, hΨ, hΨa⟩ := exists_move hVo (joinedIn_of_path_le γ t₁ fun t ht => by
    rintro (h | h)
    · exact hγ t h
    · exact absurd (hlt t (lt_of_le_of_lt ht ht₁)) (not_lt.mpr h))
  have hΨin : ∀ w, ‖Θ w - c‖ ≤ r → Ψ w = w := fun w hw => hΨ.apply_of_notMem fun h => h (Or.inr hw)
  have hΨS : ∀ w ∈ S₂, Ψ w = w := fun w hw => hΨ.apply_of_notMem fun h => h (Or.inl hw)
  have hB2 : ∀ w, Θ w ∈ Metric.ball p ε → w ∉ S₂ := fun w hw h => (hB hw).1 (by simpa using h)
  refine ⟨(Φ.trans Ψ).trans Θ, c, p, r, ε₂, hr, hε₂, fun h => ?_, ?_, ?_, ?_, fun w hw => ?_, ?_, ?_, ?_,
    fun w hw => ?_⟩ <;> try simp only [Homeomorph.trans_apply]
  · rw [← h, sub_self, norm_zero] at hpc; exact hr.ne hpc
  · rw [hΦb, hΨin b hbin.le]; exact hbin
  · rw [hΦc, hΨin c' (by rw [hΘc']; exact hp'c.le), hΘc']; exact hp'c
  · rw [hΦa, hΨa]; exact hlt t₁ ht₁
  · rw [hΦS w (Or.inl hw)]
    by_cases hw2 : w ∈ S₂
    · rw [hΨS w hw2]; exact hS1out w hw
    · have : Ψ w ∈ V := hΨ.apply_mem_iff.mpr fun h => h.elim hw2 fun h => absurd (hS1out w hw) (not_lt.mpr h)
      by_contra hcon
      exact this (Or.inr (not_lt.mp hcon))
  · rw [hΦa, hΨa]; rw [Metric.mem_ball, dist_eq_norm] at ht₁B; exact ht₁B
  · rw [hΦc, hΨin c' (by rw [hΘc']; exact hp'c.le), hΘc']; exact hp'B
  · rw [hΦb, hΨin b hbin.le]
    by_contra hcon
    exact (hB (show Θ b ∈ Metric.ball p ε by rw [Metric.mem_ball, dist_eq_norm]; linarith)).2 rfl
  · rw [hΦS w (Or.inr hw), hΨS w hw]
    by_contra hcon
    exact hB2 w (by rw [Metric.mem_ball, dist_eq_norm]; linarith) hw

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid.Plane
