/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.PlaneSeparation
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.PlaneMoves
public import Mathlib.Algebra.Order.ToIntervalMod
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Two arcs from infinity with the same finite end

1. An arc that ends at `a` can be straightened to a radius in a small disc about `a` (`tamed`).
2. Two arcs that are radii near `a` cut the disc into two sectors. When two points `b` and `c` are reached from
   different sectors, explicit circles give the curves needed in Lemma 2.9 (`Radial.config`).
3. The two steps together (`fork`).
-/

@[expose] public section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid.Plane

open Set Filter Topology Complex

/-- The first time an arc that ends at `a` reaches the circle of radius `ρ` about `a`. -/
lemma exists_entry_time {f : ℝ → ℂ} {a : ℂ} (h : IsArcFromInfinity f (some a)) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ τ ∈ Ioo (0:ℝ) 1, ‖f τ - a‖ = ρ ∧ ∀ t ∈ Ioo (0:ℝ) τ, ρ < ‖f t - a‖ := by
  have hstart : ∀ᶠ t in 𝓝[>] (0:ℝ), ρ < ‖f t - a‖ := by
    filter_upwards [h.start.eventually_gt_atTop (ρ + ‖a‖)] with t ht
    linarith [norm_sub_norm_le (f t) a]
  have hstop : ∀ᶠ t in 𝓝[<] (1:ℝ), ‖f t - a‖ < ρ := by
    have := h.stop.1.eventually (Metric.ball_mem_nhds a hρ)
    filter_upwards [this] with t ht
    rwa [← dist_eq_norm]
  obtain ⟨δ, hδ, hδs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hstart
  obtain ⟨t₁, ht₁, ht₁'⟩ := (hstop.and (Ioo_mem_nhdsLT (show max 0 (min δ (1/2)) < (1:ℝ) from
    max_lt zero_lt_one ((min_le_right _ _).trans_lt (by norm_num))))).exists
  have hδ0 : (0:ℝ) < δ := hδ
  let u := min δ (1/2) / 2
  have hm : 0 < min δ (1/2) := lt_min hδ0 (by norm_num)
  have hu0 : 0 < u := by positivity
  have hum : u < min δ (1/2) := half_lt_self hm
  have hut : u < t₁ := hum.trans ((le_max_right _ _).trans_lt ht₁'.1)
  have hsub : Icc u t₁ ⊆ Ioo 0 1 := fun t ht => ⟨hu0.trans_le ht.1, ht.2.trans_lt ht₁'.2⟩
  have hc : ContinuousOn (fun t => ‖f t - a‖) (Icc u t₁) := ((h.cont.mono hsub).sub continuousOn_const).norm
  let Z := Icc u t₁ ∩ (fun t => ‖f t - a‖) ⁻¹' Iic ρ
  have hZ : IsCompact Z := isCompact_Icc.of_isClosed_subset (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic)
    inter_subset_left
  obtain ⟨τ, hτ, hmin⟩ := hZ.exists_isLeast ⟨t₁, ⟨hut.le, le_rfl⟩, ht₁.le⟩
  have hearly : ∀ t ∈ Ioo (0:ℝ) τ, ρ < ‖f t - a‖ := fun t ht => by
    by_cases htu : t < u
    · exact hδs ⟨ht.1, htu.trans (hum.trans_le (min_le_left _ _))⟩
    · by_contra hcon
      exact absurd (hmin ⟨⟨not_lt.mp htu, ht.2.le.trans hτ.1.2⟩, not_lt.mp hcon⟩) (not_le.mpr ht.2)
  refine ⟨τ, hsub hτ.1, le_antisymm hτ.2 ?_, hearly⟩
  by_contra hcon
  rw [not_le] at hcon
  have hu : ρ < ‖f u - a‖ := hδs ⟨hu0, hum.trans_le (min_le_left _ _)⟩
  obtain ⟨s, hs, hsρ⟩ := intermediate_value_Icc' hτ.1.1 (hc.mono (Icc_subset_Icc_right hτ.1.2)) ⟨hcon.le, hu.le⟩
  have := hmin ⟨⟨hs.1, hs.2.trans hτ.1.2⟩, hsρ.le⟩
  have hst : s = τ := le_antisymm hs.2 this
  subst hst
  exact absurd hsρ hcon.ne

/-- The arc `f` up to time `τ`, followed by the radius from `f τ` to `a`. -/
noncomputable def tamed (f : ℝ → ℂ) (a : ℂ) (τ t : ℝ) : ℂ :=
  a + ((min 1 ((1 - t) / (1 - τ)) : ℝ) : ℂ) * (f (min t τ) - a)

section tamed
variable {f : ℝ → ℂ} {a : ℂ} {ρ τ : ℝ}

/-- Before time `τ` the arc is unchanged. -/
lemma tamed_of_le (hτ : τ ∈ Ioo (0:ℝ) 1) {t : ℝ} (ht : t ≤ τ) : tamed f a τ t = f t := by
  have h1 : 0 < 1 - τ := by linarith [hτ.2]
  have : 1 ≤ (1 - t) / (1 - τ) := by rw [one_le_div h1]; linarith
  simp [tamed, min_eq_left this, min_eq_left ht]

/-- After time `τ` the arc runs along the radius. -/
lemma tamed_of_ge (hτ : τ ∈ Ioo (0:ℝ) 1) {t : ℝ} (ht : τ ≤ t) :
    tamed f a τ t = a + (((1 - t) / (1 - τ) : ℝ) : ℂ) * (f τ - a) := by
  have h1 : 0 < 1 - τ := by linarith [hτ.2]
  have : (1 - t) / (1 - τ) ≤ 1 := by rw [div_le_one h1]; linarith
  simp only [tamed, min_eq_right this, min_eq_right ht]

/-- Distance to `a` along the radius, used for injectivity. -/
lemma norm_tamed_of_ge (hτ : τ ∈ Ioo (0:ℝ) 1) (hρ : ‖f τ - a‖ = ρ) {t : ℝ} (ht : τ ≤ t) (ht1 : t ≤ 1) :
    ‖tamed f a τ t - a‖ = (1 - t) / (1 - τ) * ρ := by
  have h1 : 0 < 1 - τ := by linarith [hτ.2]
  rw [tamed_of_ge hτ ht, add_sub_cancel_left, norm_mul, norm_real, Real.norm_eq_abs, hρ,
    abs_of_nonneg (div_nonneg (by linarith) h1.le)]

/-- Straightening an arc near its end gives an arc again. -/
lemma isArc_tamed (h : IsArcFromInfinity f (some a)) (hρ : 0 < ρ) (hτ : τ ∈ Ioo (0:ℝ) 1)
    (hτρ : ‖f τ - a‖ = ρ) (hout : ∀ t ∈ Ioo (0:ℝ) τ, ρ < ‖f t - a‖) :
    IsArcFromInfinity (tamed f a τ) (some a) := by
  have h1 : 0 < 1 - τ := by linarith [hτ.2]
  have hmaps : MapsTo (fun t => min t τ) (Ioo (0:ℝ) 1) (Ioo 0 1) := fun t ht =>
    ⟨lt_min ht.1 hτ.1, (min_le_right _ _).trans_lt hτ.2⟩
  have hlt : ∀ t ∈ Ioo (0:ℝ) 1, τ < t → ‖tamed f a τ t - a‖ < ρ := fun t ht htτ => by
    rw [norm_tamed_of_ge hτ hτρ htτ.le ht.2.le]
    have : (1 - t) / (1 - τ) < 1 := by rw [div_lt_one h1]; linarith
    nlinarith
  have hge : ∀ t ∈ Ioo (0:ℝ) 1, t ≤ τ → ρ ≤ ‖tamed f a τ t - a‖ := fun t ht htτ => by
    rw [tamed_of_le hτ htτ]
    rcases htτ.eq_or_lt with rfl | h'
    · exact hτρ.ge
    · exact (hout t ⟨ht.1, h'⟩).le
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine continuousOn_const.add (ContinuousOn.mul ?_ ((h.cont.comp (by fun_prop) hmaps).sub continuousOn_const))
    exact (Complex.continuous_ofReal.comp (continuous_const.min
      ((continuous_const.sub continuous_id).div_const _))).continuousOn
  · intro s hs t ht hst
    rcases le_or_gt s τ with hsτ | hsτ <;> rcases le_or_gt t τ with htτ | htτ
    · rw [tamed_of_le hτ hsτ, tamed_of_le hτ htτ] at hst; exact h.inj hs ht hst
    · have h2 := hge s hs hsτ; rw [hst] at h2; exact absurd (hlt t ht htτ) (not_lt.mpr h2)
    · have h2 := hge t ht htτ; rw [← hst] at h2; exact absurd (hlt s hs hsτ) (not_lt.mpr h2)
    · have h2 := congrArg (fun z => ‖z - a‖) hst
      simp only [norm_tamed_of_ge hτ hτρ hsτ.le hs.2.le, norm_tamed_of_ge hτ hτρ htτ.le ht.2.le] at h2
      have h3 := mul_right_cancel₀ hρ.ne' h2
      rw [div_left_inj' h1.ne'] at h3
      linarith
  · refine h.start.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hτ.1] with t ht
    rw [tamed_of_le hτ ht.2.le]
  · have hc : Tendsto (fun t : ℝ => a + (((1 - t) / (1 - τ) : ℝ) : ℂ) * (f τ - a)) (𝓝[<] 1) (𝓝 a) := by
      have hcc : Continuous (fun t : ℝ => a + (((1 - t) / (1 - τ) : ℝ) : ℂ) * (f τ - a)) :=
        continuous_const.add ((Complex.continuous_ofReal.comp ((continuous_const.sub continuous_id).div_const _)).mul continuous_const)
      have := (hcc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      simpa using this
    refine hc.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hτ.2] with t ht
    rw [tamed_of_ge hτ ht.1.le]
  · rintro ⟨t, ht, hta⟩
    rcases le_or_gt t τ with htτ | htτ
    · have := hge t ht htτ; rw [hta, sub_self, norm_zero] at this; linarith
    · have := norm_tamed_of_ge hτ hτρ htτ.le ht.2.le
      rw [hta, sub_self, norm_zero] at this
      have h3 : 0 < (1 - t) / (1 - τ) * ρ := mul_pos (div_pos (by linarith [ht.2]) h1) hρ
      exact h3.ne this

/-- The points of a straightened arc. -/
lemma mem_arcSet_tamed (hτ : τ ∈ Ioo (0:ℝ) 1) {w : ℂ} (hw : w ∈ arcSet (tamed f a τ) (some a)) :
    (∃ t ∈ Ioo (0:ℝ) τ, f t = w) ∨ ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ w = a + (s : ℂ) * (f τ - a) := by
  have h1 : 0 < 1 - τ := by linarith [hτ.2]
  rcases hw with ⟨t, ht, rfl⟩ | hw
  · rcases lt_or_ge t τ with h | h
    · exact Or.inl ⟨t, ⟨ht.1, h⟩, (tamed_of_le hτ h.le).symm⟩
    · exact Or.inr ⟨_, div_nonneg (by linarith [ht.2]) h1.le, by rw [div_le_one h1]; linarith, tamed_of_ge hτ h⟩
  · refine Or.inr ⟨0, le_rfl, zero_le_one, ?_⟩
    have : a = w := Option.some.inj hw
    simp [this]

/-- The part of the arc outside the disc is an arc that ends on the circle. -/
lemma isArc_outer (h : IsArcFromInfinity f (some a)) (hτ : τ ∈ Ioo (0:ℝ) 1) :
    IsArcFromInfinity (fun t => f (t * τ)) (some (f τ)) := by
  have hmaps : MapsTo (fun t : ℝ => t * τ) (Ioo (0:ℝ) 1) (Ioo 0 τ) := fun t ht =>
    ⟨mul_pos ht.1 hτ.1, by nlinarith [ht.2, hτ.1]⟩
  have hsub : Ioo (0:ℝ) τ ⊆ Ioo 0 1 := Ioo_subset_Ioo_right hτ.2.le
  refine ⟨h.cont.comp (by fun_prop) (hmaps.mono_right hsub), fun s hs t ht hst => ?_, ?_, ?_, ?_⟩
  · exact mul_right_cancel₀ hτ.1.ne' (h.inj (hsub (hmaps hs)) (hsub (hmaps ht)) hst)
  · refine h.start.comp (tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩)
    · have : Tendsto (fun t : ℝ => t * τ) (𝓝 0) (𝓝 (0 * τ)) := (continuous_id.mul continuous_const).tendsto 0
      rw [zero_mul] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos ht hτ.1
  · have h1 : ContinuousAt f τ := h.cont.continuousAt (Ioo_mem_nhds hτ.1 hτ.2)
    have : Tendsto (fun t : ℝ => t * τ) (𝓝 1) (𝓝 τ) := by
      have h2 := (show Continuous fun t : ℝ => t * τ by fun_prop).tendsto 1
      rwa [one_mul] at h2
    exact h1.tendsto.comp (this.mono_left nhdsWithin_le_nhds)
  · rintro ⟨t, ht, hta⟩
    have := h.inj (hsub (hmaps ht)) hτ hta
    exact absurd this (hmaps ht).2.ne

/-- The outer part contains the arc up to time `τ`. -/
lemma arcSet_outer (hτ : τ ∈ Ioo (0:ℝ) 1) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) τ) :
    f t ∈ arcSet (fun t => f (t * τ)) (some (f τ)) := by
  rcases ht.2.eq_or_lt with rfl | h
  · exact Or.inr rfl
  · exact Or.inl ⟨t / τ, ⟨div_pos ht.1 hτ.1, (div_lt_one hτ.1).mpr h⟩, by simp [hτ.1.ne']⟩
end tamed

/-- The point with polar coordinates `(s, θ)` about `a`. -/
noncomputable def pol (a : ℂ) (s θ : ℝ) : ℂ := a + (s : ℂ) * exp (θ * I)

/-- Continuity of polar coordinates. -/
lemma continuous_pol (a : ℂ) : Continuous fun p : ℝ × ℝ => pol a p.1 p.2 := by unfold pol; fun_prop

/-- The radius in polar coordinates. -/
lemma norm_pol_sub (a : ℂ) {s : ℝ} (hs : 0 ≤ s) (θ : ℝ) : ‖pol a s θ - a‖ = s := by
  rw [pol, add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real,
    Real.norm_eq_abs, abs_of_nonneg hs]

/-- Angles are taken modulo `2π`. -/
lemma pol_add_two_pi (a : ℂ) (s θ : ℝ) (n : ℤ) : pol a s (θ + n * (2 * Real.pi)) = pol a s θ := by
  unfold pol; congr 2
  exact exp_eq_exp_iff_exists_int.mpr ⟨n, by push_cast; ring⟩

/-- Uniqueness of polar coordinates. -/
lemma pol_inj {a : ℂ} {s s' θ θ' : ℝ} (hs : 0 < s) (hs' : 0 < s') (h : pol a s θ = pol a s' θ') :
    s = s' ∧ ∃ n : ℤ, θ = θ' + n * (2 * Real.pi) := by
  have h1 : s = s' := by rw [← norm_pol_sub a hs.le θ, h, norm_pol_sub a hs'.le]
  subst h1
  refine ⟨rfl, ?_⟩
  have h2 : exp (θ * I) = exp (θ' * I) := by
    have := add_left_cancel h
    exact mul_left_cancel₀ (by exact_mod_cast hs.ne') this
  obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.mp h2
  refine ⟨n, ?_⟩
  have := congrArg Complex.im hn
  simpa using this

/-- Different angles in one turn are not equal modulo `2π`. -/
lemma angle_ne {θ₀ θ θ' : ℝ} (h : θ ∈ Ioo θ₀ (θ₀ + 2 * Real.pi)) (h' : θ' ∈ Ico θ₀ (θ₀ + 2 * Real.pi))
    (hne : θ ≠ θ') (n : ℤ) : θ ≠ θ' + n * (2 * Real.pi) := by
  intro he
  have hpi := Real.pi_pos
  have h1 : (n : ℝ) * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith [h.2, h'.1]
  have h2 : (-1 : ℝ) * (2 * Real.pi) < n * (2 * Real.pi) := by linarith [h.1, h'.2]
  have h3 : (n : ℝ) < 1 := lt_of_mul_lt_mul_right h1 (by positivity)
  have h4 : (-1 : ℝ) < n := lt_of_mul_lt_mul_right h2 (by positivity)
  have h5 : n < 1 := by exact_mod_cast h3
  have h6 : -1 < n := by exact_mod_cast h4
  have : n = 0 := by omega
  subst this
  exact hne (by simpa using he)

/-- `A 0` and `A 1` are closed, contain `a`, and meet the punctured disc of radius `ρ` about `a` at most in
the radii of angles `θ₀` and `θ₁`, where `θ₀ < θ₁ < θ₀ + 2π`. -/
structure Radial (A : Fin 2 → Set ℂ) (a : ℂ) (ρ θ₀ θ₁ : ℝ) : Prop where
  closed : ∀ j, IsClosed (A j)
  center : ∀ j, a ∈ A j
  pos : 0 < ρ
  lt : θ₀ < θ₁
  lt' : θ₁ < θ₀ + 2 * Real.pi
  mem₀ : ∀ s ∈ Ioc (0:ℝ) ρ, ∀ θ, pol a s θ ∈ A 0 → ∃ n : ℤ, θ = θ₀ + n * (2 * Real.pi)
  mem₁ : ∀ s ∈ Ioc (0:ℝ) ρ, ∀ θ, pol a s θ ∈ A 1 → ∃ n : ℤ, θ = θ₁ + n * (2 * Real.pi)

namespace Radial
variable {A : Fin 2 → Set ℂ} {a : ℂ} {ρ θ₀ θ₁ : ℝ}

/-- The two open sectors avoid both arcs. -/
lemma notMem (h : Radial A a ρ θ₀ θ₁) {s θ : ℝ} (hs : s ∈ Ioc (0:ℝ) ρ)
    (hθ : θ ∈ Ioo θ₀ (θ₀ + 2 * Real.pi)) (hne : θ ≠ θ₁) : pol a s θ ∈ (A 0 ∪ A 1)ᶜ := by
  rintro (h0 | h1)
  · obtain ⟨n, hn⟩ := h.mem₀ s hs θ h0
    exact angle_ne hθ ⟨le_rfl, by linarith [Real.pi_pos]⟩ hθ.1.ne' n hn
  · obtain ⟨n, hn⟩ := h.mem₁ s hs θ h1
    exact angle_ne hθ ⟨h.lt.le, h.lt'⟩ hne n hn

/-- Each open sector is connected. -/
lemma sector_join (h : Radial A a ρ θ₀ θ₁) {J K : Set ℝ} (hJ : Convex ℝ J) (hK : Convex ℝ K)
    (hJs : J ⊆ Ioc (0:ℝ) ρ) (hKs : K ⊆ Ioo θ₀ (θ₀ + 2 * Real.pi)) (hK1 : θ₁ ∉ K)
    {s s' θ θ' : ℝ} (hs : s ∈ J) (hs' : s' ∈ J) (hθ : θ ∈ K) (hθ' : θ' ∈ K) :
    JoinedIn ((A 0 ∪ A 1)ᶜ ∩ {w | ‖w - a‖ ∈ J}) (pol a s θ) (pol a s' θ') := by
  have h1 := ((hJ.prod hK).isPathConnected ⟨(s, θ), hs, hθ⟩).joinedIn (s, θ) ⟨hs, hθ⟩ (s', θ') ⟨hs', hθ'⟩
  refine (h1.map (f := fun p : ℝ × ℝ => pol a p.1 p.2) (continuous_pol a).continuousOn).mono ?_
  rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
  exact ⟨h.notMem (hJs hu) (hKs hv) fun e => hK1 (e ▸ hv), by
    change ‖pol a u v - a‖ ∈ J
    rw [norm_pol_sub a (hJs hu).1.le]; exact hu⟩

/-- For each `j` a circle around the images of `b` and `c` under `Θ j` leaves out `A j`, and one circle
about `a` with `a` and `c` inside and `b` outside is the same curve for `Θ 0` and `Θ 1`. -/
def Config (A : Fin 2 → Set ℂ) (a b c : ℂ) : Prop :=
  ∃ (Θ : Fin 2 → (ℂ ≃ₜ ℂ)) (q : Fin 2 → ℂ) (ε : Fin 2 → ℝ) (r : ℝ), 0 < r ∧
    (∀ j, 0 < ε j ∧ q j ≠ a ∧ ‖Θ j b - q j‖ < ε j ∧ ‖Θ j c - q j‖ < ε j ∧ ε j < ‖Θ j a - q j‖ ∧
      (∀ w ∈ A j, ε j < ‖Θ j w - q j‖) ∧ ‖Θ j a - a‖ < r ∧ ‖Θ j c - a‖ < r ∧ r < ‖Θ j b - a‖) ∧
    ∀ w, ‖w - a‖ = r → (Θ 0).symm w = (Θ 1).symm w

/-- If `b` and `c` are not joined off `A 0 ∪ A 1`, and each is joined there to a point of a different sector, then
the circles of `Config` exist. `dist_le_ten_of_config` uses them to bound a distance in the curve graph from above
by `10`. -/
theorem config (h : Radial A a ρ θ₀ θ₁) {b c : ℂ}
    (hbc : ¬ JoinedIn (A 0 ∪ A 1)ᶜ b c) {sb tb sc tc : ℝ}
    (hsb : sb ∈ Ioc (0:ℝ) ρ) (htb : tb ∈ Ioo θ₀ θ₁) (hb : JoinedIn (A 0 ∪ A 1)ᶜ b (pol a sb tb))
    (hsc : sc ∈ Ioc (0:ℝ) ρ) (htc : tc ∈ Ioo θ₁ (θ₀ + 2 * Real.pi))
    (hc : JoinedIn (A 0 ∪ A 1)ᶜ c (pol a sc tc)) : Config A a b c := by
  classical
  have hpi := Real.pi_pos
  have hρ := h.pos
  have hlt := h.lt
  have hlt' := h.lt'
  let r := ρ / 2
  have hr : 0 < r := by positivity
  have hrρ : r < ρ := half_lt_self hρ
  let U : Set ℂ := (A 0 ∪ A 1)ᶜ
  have hUo : IsOpen U := ((h.closed 0).union (h.closed 1)).isOpen_compl
  have haU : a ∉ U := fun h' => h' (Or.inl (h.center 0))
  let q : Fin 2 → ℂ := ![pol a r θ₁, pol a r θ₀]
  have hrI : r ∈ Ioc (0:ℝ) ρ := ⟨hr, hrρ.le⟩
  have hqA : ∀ j, q j ∉ A j := by
    intro j
    fin_cases j
    · intro h0
      obtain ⟨n, hn⟩ := h.mem₀ r hrI θ₁ h0
      exact angle_ne ⟨hlt, hlt'⟩ ⟨le_rfl, by linarith⟩ hlt.ne' n hn
    · intro h1
      obtain ⟨n, hn⟩ := h.mem₁ r hrI θ₀ h1
      refine angle_ne (θ₀ := θ₀) (θ := θ₁) (θ' := θ₀) ⟨hlt, hlt'⟩ ⟨le_rfl, by linarith⟩ hlt.ne' (-n) ?_
      push_cast; linarith
  choose δ hδ hδA using fun j => Metric.isOpen_iff.mp (h.closed j).isOpen_compl (q j) (hqA j)
  let ε : Fin 2 → ℝ := fun j => δ j / 2
  have hε : ∀ j, 0 < ε j := fun j => half_pos (hδ j)
  have hεA : ∀ j, ∀ w ∈ A j, ε j < ‖w - q j‖ := fun j w hw => by
    by_contra hcon
    refine hδA j (show w ∈ Metric.ball (q j) (δ j) from ?_) hw
    rw [Metric.mem_ball, dist_eq_norm]
    have : ε j < δ j := half_lt_self (hδ j)
    linarith
  -- the four points near the two radii
  have hlim : ∀ (s : ℝ → ℝ) (t : ℝ → ℝ), Continuous s → Continuous t →
      Tendsto (fun η => pol a (s η) (t η)) (𝓝[>] 0) (𝓝 (pol a (s 0) (t 0))) := fun s t hs ht =>
    (((continuous_pol a).comp (hs.prodMk ht)).tendsto 0).mono_left nhdsWithin_le_nhds
  have hnear : ∀ (s t : ℝ → ℝ), Continuous s → Continuous t → ∀ j, pol a (s 0) (t 0) = q j →
      ∀ᶠ η in 𝓝[>] (0:ℝ), ‖pol a (s η) (t η) - q j‖ < ε j := fun s t hs ht j hj => by
    have := (hlim s t hs ht).eventually (Metric.ball_mem_nhds _ (hε j))
    filter_upwards [this] with η hη
    rw [← dist_eq_norm, ← hj]; exact hη
  have hq0 : pol a r (θ₀ + 2 * Real.pi) = pol a r θ₀ := by simpa using pol_add_two_pi a r θ₀ 1
  let m : ℝ := min 1 (min (θ₁ - θ₀) (θ₀ + 2 * Real.pi - θ₁))
  have hm : 0 < m := lt_min one_pos (lt_min (by linarith) (by linarith))
  obtain ⟨η, h1, h2, h3, h4, hη⟩ := ((hnear (fun η => r * (1 + η)) (fun η => θ₁ - η) (by fun_prop) (by fun_prop) 0
      (by simp [q])).and ((hnear (fun η => r * (1 - η)) (fun η => θ₁ + η) (by fun_prop) (by fun_prop) 0
      (by simp [q])).and ((hnear (fun η => r * (1 + η)) (fun η => θ₀ + η) (by fun_prop) (by fun_prop) 1
      (by simp [q])).and ((hnear (fun η => r * (1 - η)) (fun η => θ₀ + 2 * Real.pi - η) (by fun_prop) (by fun_prop) 1
      (by simp [q, hq0])).and (Ioo_mem_nhdsGT hm))))).exists
  have hη0 := hη.1
  have hη1 : η < 1 := hη.2.trans_le (min_le_left _ _)
  have hη2 : η < θ₁ - θ₀ := hη.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hη3 : η < θ₀ + 2 * Real.pi - θ₁ := hη.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let so := r * (1 + η)
  let si := r * (1 - η)
  have hso : so ∈ Ioc r ρ := ⟨by simp only [so]; nlinarith, by simp only [so, r]; nlinarith⟩
  have hsi : si ∈ Ioo 0 r := ⟨mul_pos hr (by linarith), by simp only [si]; nlinarith⟩
  have hsoI : so ∈ Ioc (0:ℝ) ρ := ⟨hr.trans hso.1, hso.2⟩
  have hsiI : si ∈ Ioc (0:ℝ) ρ := ⟨hsi.1, hsi.2.le.trans hrρ.le⟩
  let e := pol a so (θ₁ - η)
  let f := pol a si (θ₁ + η)
  let e' := pol a so (θ₀ + η)
  let f' := pol a si (θ₀ + 2 * Real.pi - η)
  have hK1 : Ioo θ₀ θ₁ ⊆ Ioo θ₀ (θ₀ + 2 * Real.pi) := Ioo_subset_Ioo_right hlt'.le
  have hK2 : Ioo θ₁ (θ₀ + 2 * Real.pi) ⊆ Ioo θ₀ (θ₀ + 2 * Real.pi) := Ioo_subset_Ioo_left hlt.le
  have he1 : θ₁ - η ∈ Ioo θ₀ θ₁ := ⟨by linarith, by linarith⟩
  have he2 : θ₀ + η ∈ Ioo θ₀ θ₁ := ⟨by linarith, by linarith⟩
  have hf1 : θ₁ + η ∈ Ioo θ₁ (θ₀ + 2 * Real.pi) := ⟨by linarith, by linarith⟩
  have hf2 : θ₀ + 2 * Real.pi - η ∈ Ioo θ₁ (θ₀ + 2 * Real.pi) := ⟨by linarith, by linarith⟩
  have hbe : JoinedIn U b e := hb.trans ((h.sector_join (convex_Ioc 0 ρ) (convex_Ioo θ₀ θ₁) subset_rfl hK1
    (fun h => lt_irrefl _ h.2) hsb hsoI htb he1).mono inter_subset_left)
  have hcf : JoinedIn U c f := hc.trans ((h.sector_join (convex_Ioc 0 ρ) (convex_Ioo θ₁ _) subset_rfl hK2
    (fun h => lt_irrefl _ h.1) hsc hsiI htc hf1).mono inter_subset_left)
  have hee' : JoinedIn (U ∩ {w | ‖w - a‖ ∈ Ioc r ρ}) e e' := h.sector_join (convex_Ioc r ρ) (convex_Ioo θ₀ θ₁)
    (Ioc_subset_Ioc_left hr.le) hK1 (fun h => lt_irrefl _ h.2) hso hso he1 he2
  have hff' : JoinedIn (U ∩ {w | ‖w - a‖ ∈ Ioo 0 r}) f f' := h.sector_join (convex_Ioo 0 r) (convex_Ioo θ₁ _)
    (fun s hs => ⟨hs.1, hs.2.le.trans hrρ.le⟩) hK2 (fun h => lt_irrefl _ h.1) hsi hsi hf1 hf2
  have hne : ∀ {u v}, JoinedIn U b u → JoinedIn U c v → u ≠ v := fun hu hv huv =>
    hbc (hu.trans (huv ▸ hv.symm))
  have hbU := hbe.source_mem
  have hcU := hcf.source_mem
  -- move `b` to `e` and `c` to `f`
  obtain ⟨Φ₁, hΦ₁, hΦ₁b⟩ := exists_move (hUo.sdiff ({c} : Finset ℂ).finite_toSet.isClosed)
    (joinedIn_sdiff_finite hUo hbe {c} (by simpa using hne (JoinedIn.refl hbU) (JoinedIn.refl hcU))
      (by simpa using hne hbe (JoinedIn.refl hcU)))
  obtain ⟨Φ₂, hΦ₂, hΦ₂c⟩ := exists_move (hUo.sdiff ({e} : Finset ℂ).finite_toSet.isClosed)
    (joinedIn_sdiff_finite hUo hcf {e} (by simpa using (hne hbe (JoinedIn.refl hcU)).symm)
      (by simpa using (hne hbe hcf).symm))
  let Φ := Φ₁.trans Φ₂
  have hΦA : ∀ w ∉ U, Φ w = w := fun w hw => by
    simp only [Φ, Homeomorph.trans_apply]
    rw [hΦ₁.apply_of_notMem fun h => hw h.1, hΦ₂.apply_of_notMem fun h => hw h.1]
  have hΦb : Φ b = e := by
    simp only [Φ, Homeomorph.trans_apply]
    rw [hΦ₁b, hΦ₂.apply_of_notMem fun h => h.2 (by simp)]
  have hΦc : Φ c = f := by
    simp only [Φ, Homeomorph.trans_apply]
    rw [hΦ₁.apply_of_notMem fun h => h.2 (by simp), hΦ₂c]
  -- move `e` to `e'` outside and `f` to `f'` inside the circle
  have hcn : Continuous fun w : ℂ => ‖w - a‖ := (continuous_id.sub continuous_const).norm
  obtain ⟨μ₁, hμ₁, hμ₁e⟩ := exists_move (Ω := U ∩ {w | r < ‖w - a‖}) (hUo.inter (isOpen_lt continuous_const hcn))
    (hee'.mono fun w hw => ⟨hw.1, hw.2.1⟩)
  obtain ⟨μ₂, hμ₂, hμ₂f⟩ := exists_move (Ω := U ∩ {w | ‖w - a‖ < r}) (hUo.inter (isOpen_lt hcn continuous_const))
    (hff'.mono fun w hw => ⟨hw.1, hw.2.2⟩)
  let μ := μ₁.trans μ₂
  have hμA : ∀ w ∉ U, μ w = w := fun w hw => by
    simp only [μ, Homeomorph.trans_apply]
    rw [hμ₁.apply_of_notMem fun h => hw h.1, hμ₂.apply_of_notMem fun h => hw h.1]
  have hμr : ∀ w, ‖w - a‖ = r → μ w = w := fun w hw => by
    simp only [μ, Homeomorph.trans_apply]
    rw [hμ₁.apply_of_notMem fun h => h.2.ne' hw, hμ₂.apply_of_notMem fun h => h.2.ne hw]
  have hn_e : ‖e - a‖ = so := norm_pol_sub a hsoI.1.le _
  have hn_e' : ‖e' - a‖ = so := norm_pol_sub a hsoI.1.le _
  have hn_f : ‖f - a‖ = si := norm_pol_sub a hsiI.1.le _
  have hn_f' : ‖f' - a‖ = si := norm_pol_sub a hsiI.1.le _
  have hμe : μ e = e' := by
    simp only [μ, Homeomorph.trans_apply]
    rw [hμ₁e, hμ₂.apply_of_notMem fun h => by
      have := h.2; rw [mem_setOf_eq, hn_e'] at this; exact absurd hso.1 (not_lt.mpr this.le)]
  have hμf : μ f = f' := by
    simp only [μ, Homeomorph.trans_apply]
    rw [hμ₁.apply_of_notMem fun h => by
      have := h.2; rw [mem_setOf_eq, hn_f] at this; exact absurd hsi.2 (not_lt.mpr this.le), hμ₂f]
  have hAU : ∀ j, ∀ w ∈ A j, w ∉ U := fun j w hw h' => h' (by
    fin_cases j; exacts [Or.inl hw, Or.inr hw])
  have hqa : ∀ j, q j ≠ a := fun j hj => hqA j (hj ▸ h.center j)
  refine ⟨![Φ, Φ.trans μ], q, ε, r, hr, fun j => ⟨hε j, hqa j, ?_⟩, fun w hw => ?_⟩
  · fin_cases j
    · simp only [Fin.zero_eta, Matrix.cons_val_zero]
      refine ⟨by rw [hΦb]; exact h1, by rw [hΦc]; exact h2, ?_, fun w hw => ?_, ?_, ?_, ?_⟩
      · rw [hΦA a haU]; exact hεA 0 a (h.center 0)
      · rw [hΦA w (hAU 0 w hw)]; exact hεA 0 w hw
      · rw [hΦA a haU, sub_self, norm_zero]; exact hr
      · rw [hΦc, hn_f]; exact hsi.2
      · rw [hΦb, hn_e]; exact hso.1
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, Homeomorph.trans_apply]
      refine ⟨by rw [hΦb, hμe]; exact h3, by rw [hΦc, hμf]; exact h4, ?_, fun w hw => ?_, ?_, ?_, ?_⟩
      · rw [hΦA a haU, hμA a haU]; exact hεA 1 a (h.center 1)
      · rw [hΦA w (hAU 1 w hw), hμA w (hAU 1 w hw)]; exact hεA 1 w hw
      · rw [hΦA a haU, hμA a haU, sub_self, norm_zero]; exact hr
      · rw [hΦc, hμf, hn_f']; exact hsi.2
      · rw [hΦb, hμe, hn_e']; exact hso.1
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have : μ.symm w = w := by rw [Homeomorph.symm_apply_eq, hμr w hw]
    change Φ.symm w = Φ.symm (μ.symm w)
    rw [this]
end Radial

/-- Polar coordinates with the angle in a given turn. -/
lemma exists_polar (a z : ℂ) (θ₀ : ℝ) : ∃ θ ∈ Ico θ₀ (θ₀ + 2 * Real.pi), z = pol a ‖z - a‖ θ := by
  have h2pi : (0:ℝ) < 2 * Real.pi := by positivity
  obtain ⟨n, hn, -⟩ := existsUnique_add_zsmul_mem_Ico h2pi (arg (z - a)) θ₀
  refine ⟨_, hn, ?_⟩
  rw [zsmul_eq_mul, pol_add_two_pi, pol, norm_mul_exp_arg_mul_I]; ring

/-- Two arcs with the same end `a` are straightened near `a`. For each arc, a path from `b` to `c` avoids both the
old arc and the new one. Either `b` and `c` are joined off the union of the two new arcs, or paths off that union
lead from them to points in different sectors at `a`, and `Radial.config` applies in one of the two orders. -/
theorem fork (f : Fin 2 → ℝ → ℂ) {a b c : ℂ} (hf : ∀ j, IsArcFromInfinity (f j) (some a))
    (hdisj : Disjoint (f 0 '' Ioo 0 1) (f 1 '' Ioo 0 1))
    (hbc : ∀ j, JoinedIn (arcSet (f j) (some a))ᶜ b c) :
    ∃ g : Fin 2 → ℝ → ℂ, (∀ j, IsArcFromInfinity (g j) (some a)) ∧
      (∀ j, JoinedIn (arcSet (f j) (some a) ∪ arcSet (g j) (some a))ᶜ b c) ∧
      (JoinedIn (arcSet (g 0) (some a) ∪ arcSet (g 1) (some a))ᶜ b c ∨
        Radial.Config (fun j => arcSet (g j) (some a)) a b c ∨
        Radial.Config (fun j => arcSet (g j) (some a)) a c b) := by
  classical
  -- a small disc about `a` away from paths between `b` and `c`
  have hrad : ∀ j, ∃ ρ > 0, JoinedIn (arcSet (f j) (some a) ∪ Metric.ball a ρ)ᶜ b c := fun j => by
    obtain ⟨γ, hγ⟩ := hbc j
    have hK : IsClosed (range γ) := (isCompact_range γ.continuous).isClosed
    obtain ⟨ρ, hρ, hb⟩ := Metric.isOpen_iff.mp hK.isOpen_compl a (by
      rintro ⟨t, ht⟩; exact hγ t (ht ▸ Or.inr rfl))
    exact ⟨ρ, hρ, γ, fun t => fun h => h.elim (hγ t) fun h => hb h ⟨t, rfl⟩⟩
  choose ρ' hρ' hjoin' using hrad
  let ρ := min (ρ' 0) (ρ' 1) / 2
  have hm : 0 < min (ρ' 0) (ρ' 1) := lt_min (hρ' 0) (hρ' 1)
  have hρ : 0 < ρ := by positivity
  have hρρ : ∀ j, ρ < ρ' j := fun j => (half_lt_self hm).trans_le (by
    fin_cases j; exacts [min_le_left _ _, min_le_right _ _])
  have hjoin : ∀ j, JoinedIn (arcSet (f j) (some a) ∪ Metric.closedBall a ρ)ᶜ b c := fun j =>
    (hjoin' j).mono (compl_subset_compl.mpr (union_subset_union_right _
      (Metric.closedBall_subset_ball (hρρ j))))
  have hfar : ∀ {w}, w ∉ Metric.closedBall a ρ → ρ < ‖w - a‖ := fun h => by
    rwa [Metric.mem_closedBall, dist_eq_norm, not_le] at h
  have hbfar : ρ < ‖b - a‖ := hfar fun h => (hjoin 0).source_mem (Or.inr h)
  have hcfar : ρ < ‖c - a‖ := hfar fun h => (hjoin 0).target_mem (Or.inr h)
  choose τ hτ hτρ hτo using fun j => exists_entry_time (hf j) hρ
  let g : Fin 2 → ℝ → ℂ := fun j => tamed (f j) a (τ j)
  let y : Fin 2 → ℂ := fun j => f j (τ j)
  let O : Fin 2 → Set ℂ := fun j => arcSet (fun t => f j (t * τ j)) (some (y j))
  have hO : ∀ j, ∀ w ∈ O j, w ∈ f j '' Ioo 0 1 := by
    rintro j w (⟨t, ht, rfl⟩ | hw)
    · exact ⟨t * τ j, ⟨mul_pos ht.1 (hτ j).1, by nlinarith [ht.2, (hτ j).1, (hτ j).2]⟩, rfl⟩
    · have : y j = w := Option.some.inj hw
      exact ⟨τ j, hτ j, this⟩
  have hmemA : ∀ j, ∀ w ∈ arcSet (g j) (some a), (w ∈ O j ∧ ρ < ‖w - a‖) ∨
      ∃ s : ℝ, 0 ≤ s ∧ s ≤ 1 ∧ w = a + (s : ℂ) * (y j - a) := by
    intro j w hw
    rcases mem_arcSet_tamed (hτ j) hw with ⟨t, ht, rfl⟩ | h
    · exact Or.inl ⟨arcSet_outer (hτ j) ⟨ht.1, ht.2.le⟩, hτo j t ht⟩
    · exact Or.inr h
  have hnorm : ∀ j (s : ℝ), 0 ≤ s → ‖a + (s : ℂ) * (y j - a) - a‖ = s * ρ := fun j s hs => by
    rw [add_sub_cancel_left, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg hs, hτρ j]
  have hgarc : ∀ j, IsArcFromInfinity (g j) (some a) := fun j => isArc_tamed (hf j) hρ (hτ j) (hτρ j) (hτo j)
  refine ⟨g, hgarc, fun j => (hjoin j).mono (compl_subset_compl.mpr ?_), ?_⟩
  · refine union_subset subset_union_left fun w hw => ?_
    rcases hmemA j w hw with ⟨h, -⟩ | ⟨s, hs0, hs1, rfl⟩
    · exact Or.inl (Or.inl (hO j w h))
    · right; rw [Metric.mem_closedBall, dist_eq_norm, hnorm j s hs0]; nlinarith
  by_cases hU : JoinedIn (arcSet (g 0) (some a) ∪ arcSet (g 1) (some a))ᶜ b c
  · exact Or.inl hU
  right
  -- the angles of the two radii
  have hyne : y 0 ≠ y 1 := fun h => hdisj.ne_of_mem ⟨τ 0, hτ 0, rfl⟩ ⟨τ 1, hτ 1, rfl⟩ h
  let θ₀ := arg (y 0 - a)
  have hy0 : y 0 = pol a ρ θ₀ := by
    rw [pol, ← hτρ 0]; change y 0 = a + ((‖y 0 - a‖ : ℝ) : ℂ) * exp (arg (y 0 - a) * I)
    rw [norm_mul_exp_arg_mul_I]; ring
  obtain ⟨θ₁, hθ₁, hy1'⟩ := exists_polar a (y 1) θ₀
  have hy1 : y 1 = pol a ρ θ₁ := by rw [hy1']; rw [show ‖y 1 - a‖ = ρ from hτρ 1]
  have hθne : θ₀ ≠ θ₁ := fun h => hyne (by rw [hy0, hy1, h])
  have hrepr : ∀ j θ, y j = pol a ρ θ → ∀ s ∈ Ioc (0:ℝ) ρ, ∀ φ, pol a s φ ∈ arcSet (g j) (some a) →
      ∃ n : ℤ, φ = θ + n * (2 * Real.pi) := by
    intro j θ hyθ s hs φ hφ
    rcases hmemA j _ hφ with ⟨-, h⟩ | ⟨u, hu0, hu1, h⟩
    · rw [norm_pol_sub a hs.1.le] at h; exact absurd hs.2 (not_le.mpr h)
    · have hu : 0 < u := by
        rcases hu0.eq_or_lt with h' | h'
        · exfalso
          have h3 := norm_pol_sub a hs.1.le φ
          rw [h, hnorm j u hu0, ← h', zero_mul] at h3
          exact hs.1.ne h3
        · exact h'
      have h2 : pol a s φ = pol a (u * ρ) θ := by
        rw [h, hyθ]; simp only [pol]; push_cast; ring
      exact (pol_inj hs.1 (mul_pos hu hρ) h2).2
  have hR : Radial (fun j => arcSet (g j) (some a)) a ρ θ₀ θ₁ :=
    ⟨fun j => (hgarc j).isClosed_arcSet, fun j => Or.inr rfl, hρ, lt_of_le_of_ne hθ₁.1 hθne, hθ₁.2,
      hrepr 0 θ₀ hy0, hrepr 1 θ₁ hy1⟩
  -- a path between `b` and `c` that avoids the outer parts
  have hOarc : ∀ j, IsArcFromInfinity (fun t => f j (t * τ j)) (some (y j)) := fun j =>
    isArc_outer (hf j) (hτ j)
  have hOd : ∀ u ∈ O 0, ∀ v ∈ O 1, u ≠ v := fun u hu v hv => hdisj.ne_of_mem (hO 0 u hu) (hO 1 v hv)
  have hbO : ∀ j, b ∉ O j := fun j h => (hjoin j).source_mem (Or.inl (Or.inl (hO j b h)))
  have hcO : ∀ j, c ∉ O j := fun j h => (hjoin j).target_mem (Or.inl (Or.inl (hO j c h)))
  have hpath : JoinedIn (O 0 ∪ O 1)ᶜ b c := by
    by_contra hno
    have := card_add_ends_le (fun j t => f j (t * τ j)) (fun j => some (y j)) hOarc
      (Set.disjoint_left.mpr fun w h0 h1 => hOd w (Or.inl h0) w (Or.inl h1) rfl)
      (fun j j' v hv => by
        have hv' : y j = v := Option.some.inj hv
        subst hv'
        by_cases hjj : j = j'
        · subst hjj; exact (hOarc j).stop.2
        · intro hmem
          have h1 : y j ∈ O j := Or.inr rfl
          have h2 : y j ∈ O j' := Or.inl hmem
          fin_cases j <;> fin_cases j'
          · exact hjj rfl
          · exact hOd _ h1 _ h2 rfl
          · exact hOd _ h2 _ h1 rfl
          · exact hjj rfl)
      ![b, c] (fun i j => by fin_cases i; exacts [hbO j, hcO j])
      (fun i i' hii h => by
        fin_cases i <;> fin_cases i'
        · exact hii rfl
        · exact hno h
        · exact hno h.symm
        · exact hii rfl)
    have h2 : (((some (y 0)).toFinset ∪ (some (y 1)).toFinset : Finset ℂ)).card = 2 := by
      rw [Option.toFinset_some, Option.toFinset_some, ← Finset.insert_eq, Finset.card_pair hyne]
    rw [h2] at this
    simp at this
  -- following it from one end to the disc
  have hland : ∀ (u v : ℂ) (γ : Path u v), (∀ t, γ t ∈ (O 0 ∪ O 1)ᶜ) → ρ < ‖u - a‖ →
      (∃ t, ‖γ t - a‖ ≤ ρ) → ∃ θ ∈ Ioo θ₀ (θ₀ + 2 * Real.pi), θ ≠ θ₁ ∧
        JoinedIn (arcSet (g 0) (some a) ∪ arcSet (g 1) (some a))ᶜ u (pol a ρ θ) := by
    intro u v γ hγ hu hhit
    obtain ⟨t₀, ht₀, hlt⟩ := exists_first_hit γ (g := fun w => ‖w - a‖)
      (continuous_id.sub continuous_const).norm hu hhit
    have hyO : ∀ j, γ t₀ ≠ y j := fun j h => hγ t₀ (by
      rw [h]; fin_cases j; exacts [Or.inl (Or.inr rfl), Or.inr (Or.inr rfl)])
    obtain ⟨θ, hθ, hz⟩ := exists_polar a (γ t₀) θ₀
    rw [show ‖γ t₀ - a‖ = ρ from ht₀] at hz
    refine ⟨θ, ⟨lt_of_le_of_ne hθ.1 fun h => hyO 0 (by rw [hz, hy0, h]), hθ.2⟩,
      fun h => hyO 1 (by rw [hz, hy1, h]), ?_⟩
    rw [← hz]
    refine joinedIn_of_path_le γ t₀ fun t ht hmem => ?_
    have hge : ρ ≤ ‖γ t - a‖ := by
      rcases ht.eq_or_lt with rfl | h
      · exact ht₀.ge
      · exact (hlt t h).le
    have key : ∀ j, γ t ∈ arcSet (g j) (some a) → γ t ∈ O j := fun j hj => by
      rcases hmemA j _ hj with ⟨h, -⟩ | ⟨s, hs0, hs1, h⟩
      · exact h
      · rw [h, hnorm j s hs0] at hge
        have : s = 1 := le_antisymm hs1 (by
          by_contra hcon; rw [not_le] at hcon; nlinarith)
        subst this
        right; change some (y j) = some (γ t); rw [h]; simp
    exact hγ t (hmem.elim (fun h => Or.inl (key 0 h)) fun h => Or.inr (key 1 h))
  obtain ⟨γ, hγ⟩ := hpath
  have hhit : ∃ t, ‖γ t - a‖ ≤ ρ := by
    by_contra hno
    push Not at hno
    refine hU ⟨γ, fun t hmem => ?_⟩
    have key : ∀ j, γ t ∈ arcSet (g j) (some a) → γ t ∈ O j := fun j hj => by
      rcases hmemA j _ hj with ⟨h, -⟩ | ⟨s, hs0, hs1, h⟩
      · exact h
      · have h3 := hno t
        rw [h, hnorm j s hs0] at h3; nlinarith
    exact hγ t (hmem.elim (fun h => Or.inl (key 0 h)) fun h => Or.inr (key 1 h))
  obtain ⟨tb, htb, htb1, hjb⟩ := hland b c γ hγ hbfar hhit
  obtain ⟨tc, htc, htc1, hjc⟩ := hland c b γ.symm (fun t => hγ _) hcfar (by
    obtain ⟨t, ht⟩ := hhit
    exact ⟨unitInterval.symm t, by simpa using ht⟩)
  have hρI : ρ ∈ Ioc (0:ℝ) ρ := ⟨hρ, le_rfl⟩
  have hsame : ∀ K : Set ℝ, Convex ℝ K → K ⊆ Ioo θ₀ (θ₀ + 2 * Real.pi) → θ₁ ∉ K → tb ∈ K → tc ∈ K → False :=
    fun K hK hKs hK1 h1 h2 => hU (hjb.trans (((hR.sector_join (convex_Ioc 0 ρ) hK subset_rfl hKs hK1 hρI hρI h1 h2).mono
      inter_subset_left).trans hjc.symm))
  have hK1 : Ioo θ₀ θ₁ ⊆ Ioo θ₀ (θ₀ + 2 * Real.pi) := Ioo_subset_Ioo_right hθ₁.2.le
  have hK2 : Ioo θ₁ (θ₀ + 2 * Real.pi) ⊆ Ioo θ₀ (θ₀ + 2 * Real.pi) := Ioo_subset_Ioo_left hθ₁.1
  rcases lt_or_gt_of_ne htb1 with hb1 | hb1 <;> rcases lt_or_gt_of_ne htc1 with hc1 | hc1
  · exact (hsame _ (convex_Ioo θ₀ θ₁) hK1 (fun h => lt_irrefl _ h.2) ⟨htb.1, hb1⟩ ⟨htc.1, hc1⟩).elim
  · exact Or.inl (hR.config hU hρI ⟨htb.1, hb1⟩ hjb hρI ⟨hc1, htc.2⟩ hjc)
  · exact Or.inr (hR.config (fun h => hU h.symm) hρI ⟨htc.1, hc1⟩ hjc hρI ⟨hb1, htb.2⟩ hjb)
  · exact (hsame _ (convex_Ioo θ₁ _) hK2 (fun h => lt_irrefl _ h.1) ⟨hb1, htb.2⟩ ⟨hc1, htc.2⟩).elim

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid.Plane
