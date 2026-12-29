/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.BoundaryCurves
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.PlaneForks
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Sides of an arc and its boundary curves (Section 2.3)

For `n ≥ 3` this file proves that `arcBoundaryCurves v` is nonempty and has
diameter at most `2` in `CurveGraph n`.
1. An essential arc on the punctured sphere is a plane arc from `∞` (`IsPlaneArc`), and a boundary curve of it
   encloses the punctures on one of its sides (`IsSide`).
2. Curves around a side are made from circles, and disjoint curves are at distance at most `1`.
3. Two curves around the same side are at distance at most `2` (`IsSide.dist_le_two`): a puncture off that side can be
   moved far away along the arc, and then a large circle that leaves this puncture out is disjoint from both curves.
4. Sides exist, and curves around different sides are disjoint. `ArcPairs` treats two disjoint arcs.
-/

@[expose] public section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid

open Set Filter Topology Plane
open scoped Classical

/-! ## 1. Essential arcs as plane arcs, and their sides -/

/-- `f` is an arc in the plane from `∞` to `e` that agrees with `α` on `(0, 1)`, and `e` is `∞` or a puncture. That
`α` is essential is not part of this definition. -/
structure IsPlaneArc {n : ℕ} (α : Ioo (0 : ℝ) 1 → PuncturedSphere n) (f : ℝ → ℂ) (e : Option ℂ) : Prop where
  arc : IsArcFromInfinity f e
  eq : ∀ t : Ioo (0 : ℝ) 1, f t.1 = (α t).1
  stop : e = none ∨ ∃ j : Fin n, e = some (j.val : ℂ)

/-- `γ` is a curve off the arc `α` that encloses exactly the punctures on the side of `j₀` in the complement of
`A`, the closed set of points of `α`. -/
def IsSide {n : ℕ} (α : Ioo (0 : ℝ) 1 → PuncturedSphere n) (A : Set ℂ) (j₀ : Fin n)
    (γ : Circle → PuncturedSphere n) : Prop :=
  Disjoint (range α) (range γ) ∧ (j₀.val : ℂ) ∉ A ∧
    ∀ j : Fin n, curveEncloses γ j ↔ JoinedIn Aᶜ (j₀.val : ℂ) (j.val : ℂ)

namespace IsPlaneArc
variable {n : ℕ} {α : Ioo (0 : ℝ) 1 → PuncturedSphere n} {f : ℝ → ℂ} {e : Option ℂ}

/-- Both descriptions of the open arc. -/
lemma image_eq (h : IsPlaneArc α f e) : f '' Ioo 0 1 = range fun t => (α t).1 := by
  ext w
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨⟨t, ht⟩, (h.eq ⟨t, ht⟩).symm⟩
  · rintro ⟨t, rfl⟩; exact ⟨t.1, t.2, h.eq t⟩

/-- The open arc avoids the punctures. -/
lemma puncture_notMem (h : IsPlaneArc α f e) (j : Fin n) : (j.val : ℂ) ∉ f '' Ioo 0 1 := by
  rw [h.image_eq]; rintro ⟨t, ht⟩; exact (α t).2 j ht

/-- The points of `α` lie in the closed set of the plane arc. -/
lemma mem (h : IsPlaneArc α f e) (t : Ioo (0 : ℝ) 1) : (α t).1 ∈ arcSet f e :=
  Or.inl ⟨t.1, t.2, h.eq t⟩

/-- A puncture on the closed arc is its end. -/
lemma end_of_mem (h : IsPlaneArc α f e) {j : Fin n} (hj : (j.val : ℂ) ∈ arcSet f e) :
    e = some (j.val : ℂ) := hj.elim (fun h' => absurd h' (h.puncture_notMem j)) id

/-- The arc tends to its finite end, as `arcBoundaryCurves` asks. -/
lemma tendsto_end {a : ℂ} (h : IsPlaneArc α f (some a)) :
    Tendsto (fun t => (α t).1) (comap Subtype.val (𝓝[<] 1)) (𝓝 a) :=
  (h.arc.stop.1.comp tendsto_comap).congr fun t => h.eq t

end IsPlaneArc

/-- Every essential arc is a plane arc from `∞`. -/
lemma IsEssentialArc.exists_isPlaneArc {n : ℕ} {α : Ioo (0 : ℝ) 1 → PuncturedSphere n} (h : IsEssentialArc α) :
    ∃ f e, IsPlaneArc α f e := by
  let f : ℝ → ℂ := fun t => if ht : t ∈ Ioo (0 : ℝ) 1 then (α ⟨t, ht⟩).1 else 0
  have hf : ∀ t : Ioo (0 : ℝ) 1, f t.1 = (α t).1 := fun t => dite_eq_left t.2
  have hc : ContinuousOn f (Ioo 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp h.1.continuous).congr fun t => (hf t).symm
  have hinj : InjOn f (Ioo 0 1) := fun s hs t ht hst => by
    have h1 : (α ⟨s, hs⟩).1 = (α ⟨t, ht⟩).1 := by rw [← hf ⟨s, hs⟩, ← hf ⟨t, ht⟩]; exact hst
    exact congrArg Subtype.val (h.1.injective (Subtype.ext h1))
  have h0 : map (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (comap Subtype.val (𝓝[>] 0)) = 𝓝[>] 0 :=
    map_comap_of_mem (by rw [Subtype.range_coe]; exact Ioo_mem_nhdsGT zero_lt_one)
  have h1 : map (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (comap Subtype.val (𝓝[<] 1)) = 𝓝[<] 1 :=
    map_comap_of_mem (by rw [Subtype.range_coe]; exact Ioo_mem_nhdsLT zero_lt_one)
  have hstart : Tendsto (fun t => ‖f t‖) (𝓝[>] 0) atTop := by
    rw [← h0, tendsto_map'_iff]; exact h.2.1.congr fun t => by rw [Function.comp_apply, hf]
  rcases h.2.2 with ⟨j, hj⟩ | ⟨hinf, -⟩
  · refine ⟨f, some (j.val : ℂ), ⟨hc, hinj, hstart, ?_, ?_⟩, hf, Or.inr ⟨j, rfl⟩⟩
    · rw [← h1, tendsto_map'_iff]; exact hj.congr fun t => by rw [Function.comp_apply, hf]
    · rintro ⟨t, ht, h'⟩; exact (α ⟨t, ht⟩).2 j ((hf ⟨t, ht⟩).symm.trans h')
  · refine ⟨f, none, ⟨hc, hinj, hstart, ?_⟩, hf, Or.inl rfl⟩
    change Tendsto (fun t => ‖f t‖) (𝓝[<] 1) atTop
    rw [← h1, tendsto_map'_iff]; exact hinf.congr fun t => by rw [Function.comp_apply, hf]

/-- A plane arc from `∞` to a puncture that avoids all punctures is an essential arc. Used for the straightened
arcs of `Plane.fork`. -/
lemma exists_essentialArc {n : ℕ} {f : ℝ → ℂ} {j₀ j₁ : Fin n} (hj : j₁ ≠ j₀)
    (h : IsArcFromInfinity f (some (j₀.val : ℂ))) (hf : ∀ j : Fin n, (j.val : ℂ) ∉ f '' Ioo 0 1) :
    ∃ α : {α : Ioo (0 : ℝ) 1 → PuncturedSphere n // IsEssentialArc α}, IsPlaneArc α.1 f (some (j₀.val : ℂ)) := by
  let α : Ioo (0 : ℝ) 1 → PuncturedSphere n := fun t => ⟨f t.1, fun j hj => hf j ⟨t.1, t.2, hj⟩⟩
  have hαc : Continuous α :=
    (continuousOn_iff_continuous_domRestrict.mp h.cont).subtype_mk _
  have hb : (j₁.val : ℂ) ∉ arcSet f (some (j₀.val : ℂ)) := by
    rintro (h' | h')
    · exact hf j₁ h'
    · exact hj (Fin.ext (by exact_mod_cast (Option.some.inj h').symm))
  obtain ⟨β, hβc, hβ0, hβi, hβ1⟩ := h.exists_inverted hb
  have hinj := h.inverted_eq hb hβ0 hβi hβ1
  have hβemb : IsEmbedding ((Icc (0 : ℝ) 1).domRestrict β) :=
    ((continuousOn_iff_continuous_domRestrict.mp hβc).isClosedEmbedding fun s t hst =>
      Subtype.ext ((hinj s.1 s.2 t.1 t.2 hst).elim id fun h' => absurd h'.1 (by simp))).isEmbedding
  have hinv : Continuous fun z : PuncturedSphere n => (z.1 - (j₁.val : ℂ))⁻¹ :=
    (continuous_subtype_val.sub continuous_const).inv₀ fun z => sub_ne_zero.mpr (z.2 j₁)
  have hcomp : (fun z : PuncturedSphere n => (z.1 - (j₁.val : ℂ))⁻¹) ∘ α =
      (Icc (0 : ℝ) 1).domRestrict β ∘ inclusion Ioo_subset_Icc_self :=
    funext fun t => (hβi t.1 t.2).symm
  have hemb : IsEmbedding α := IsEmbedding.of_comp hαc hinv (by
    rw [hcomp]; exact hβemb.comp (IsEmbedding.inclusion Ioo_subset_Icc_self))
  exact ⟨⟨α, hemb, h.start.comp tendsto_comap, Or.inl ⟨j₀, h.stop.1.comp tendsto_comap⟩⟩, h, fun _ => rfl,
    Or.inr ⟨j₀, rfl⟩⟩

/-- The definitions speak of paths in a subtype of `ℂ`, the plane modules of paths inside a set. -/
lemma joinedIn_subtype_iff {S : Set ℂ} {x y : ℂ} (hx : x ∉ S) (hy : y ∉ S) :
    JoinedIn Set.univ (⟨x, hx⟩ : {z : ℂ // z ∉ S}) ⟨y, hy⟩ ↔ JoinedIn Sᶜ x y :=
  joinedIn_univ.trans (joinedIn_iff_joined (F := Sᶜ) hx hy).symm

/-- A curve around one side of an arc satisfies the condition of `arcBoundaryCurves`. -/
lemma IsSide.condition {n : ℕ} {α : Ioo (0 : ℝ) 1 → PuncturedSphere n} {f : ℝ → ℂ} {e : Option ℂ}
    (h : IsPlaneArc α f e) {j₀ : Fin n} {γ : Circle → PuncturedSphere n} (hγ : IsSide α (arcSet f e) j₀ γ) :
    (∃ j₀ : Fin n, Tendsto (fun t => (α t).1) (comap Subtype.val (𝓝[<] 1)) (𝓝 (j₀.val : ℂ)) ∧
        ∀ j : Fin n, curveEncloses γ j ↔ j ≠ j₀) ∨
     (∃ j₀ : Fin n, curveEncloses γ j₀ ∧ ∀ j : Fin n, curveEncloses γ j ↔
      ∃ (h₀ : (j₀.val : ℂ) ∉ range fun t => (α t).1) (hj : (j.val : ℂ) ∉ range fun t => (α t).1),
        JoinedIn Set.univ (⟨(j₀.val : ℂ), h₀⟩ : {z : ℂ // z ∉ range fun t => (α t).1}) ⟨(j.val : ℂ), hj⟩) := by
  obtain ⟨-, hj₀, henc⟩ := hγ
  rcases h.stop with rfl | ⟨j₁, rfl⟩
  · have hA : arcSet f none = range fun t => (α t).1 := by
      rw [← h.image_eq]; ext w; exact ⟨fun h' => h'.elim id fun h' => by simp at h', Or.inl⟩
    rw [hA] at henc hj₀
    refine Or.inr ⟨j₀, (henc j₀).mpr (JoinedIn.refl hj₀), fun j => (henc j).trans ⟨fun h' => ?_, ?_⟩⟩
    · exact ⟨hj₀, h'.target_mem, (joinedIn_subtype_iff _ _).mpr h'⟩
    · rintro ⟨h₀, hj, h'⟩; exact (joinedIn_subtype_iff h₀ hj).mp h'
  · refine Or.inl ⟨j₁, h.tendsto_end, fun j => (henc j).trans ⟨fun h' hj => ?_, fun hj => ?_⟩⟩
    · subst hj; exact h'.target_mem (Or.inr rfl)
    · refine h.arc.joinedIn_compl hj₀ fun hmem => hj (Fin.ext ?_)
      exact_mod_cast (Option.some.inj (h.end_of_mem hmem)).symm

/-- Every element of `arcBoundaryCurves v` is represented by a curve around one side of a given representative
of `v`. -/
lemma exists_isSide_of_mem {n : ℕ} {α : {α : Ioo (0 : ℝ) 1 → PuncturedSphere n // IsEssentialArc α}}
    {f : ℝ → ℂ} {e : Option ℂ} (h : IsPlaneArc α.1 f e) {c : Curve n}
    (hc : c ∈ arcBoundaryCurves (Quot.mk _ α)) :
    ∃ (γ : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ}) (j₀ : Fin n),
      Quot.mk _ γ = c ∧ IsSide α.1 (arcSet f e) j₀ γ.1 := by
  rcases hc with ⟨α', γ', hα', rfl, hdisj', hcond'⟩
  rcases (arc_eq_iff α' α).mp hα' with ⟨g, φ, hg, hφ⟩
  have hgO : IsOrientPresFixInf g := by rcases hg with ⟨H, _, _, hO, _, h1⟩; rw [← h1]; exact hO 1
  let γ : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ} :=
    ⟨g ∘ γ'.1, isEssentialCurve_comp g hgO γ'.2⟩
  have hdisj : Disjoint (range α.1) (range γ.1) := by
    rw [Set.disjoint_left]; rintro p ⟨t, rfl⟩ ⟨z, hz⟩
    have ht : α.1 t = g (α'.1 (φ.symm t)) := by rw [hφ, φ.apply_symm_apply]
    rw [ht] at hz
    exact Set.disjoint_left.mp hdisj' ⟨φ.symm t, rfl⟩ ⟨z, g.injective hz⟩
  have hγenc : ∀ j, curveEncloses γ.1 j ↔ curveEncloses γ'.1 j := curveEncloses_of_isotopicFixInf hg γ'.1
  obtain ⟨j₁, j₂, h12, hj₁, hj₂⟩ := γ.2.2.1
  obtain ⟨k, hk⟩ := γ.2.2.2
  have hoff : ∀ {j j' : Fin n}, e = some (j.val : ℂ) → j' ≠ j → (j'.val : ℂ) ∉ arcSet f e := by
    intro j j' he hne hmem
    have := h.end_of_mem hmem
    rw [he] at this
    exact hne (Fin.ext (by exact_mod_cast (Option.some.inj this).symm))
  -- for an arc that ends at the puncture `a` it is enough that every other puncture is enclosed
  have hray : ∀ a : Fin n, e = some (a.val : ℂ) → (∀ j, j ≠ a → curveEncloses γ.1 j) →
      ∃ j₀, IsSide α.1 (arcSet f e) j₀ γ.1 := by
    intro a he hall
    have hka : k = a := by by_contra hne; exact hk (hall k hne)
    subst hka
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, j₀ ≠ k := by
      by_cases h1 : j₁ = k
      · exact ⟨j₂, fun h2 => h12 (h1.trans h2.symm)⟩
      · exact ⟨j₁, h1⟩
    refine ⟨j₀, hdisj, hoff he hj₀, fun j => ⟨fun hj => ?_, fun hj => hall j ?_⟩⟩
    · have hjk : j ≠ k := by rintro rfl; exact hk hj
      have h1 := hoff he hj₀
      have h2 := hoff he hjk
      subst he
      exact h.arc.joinedIn_compl h1 h2
    · rintro rfl; exact hj.target_mem (Or.inr he)
  refine ⟨γ, ?_⟩
  suffices hs : ∃ j₀, IsSide α.1 (arcSet f e) j₀ γ.1 from
    hs.imp fun j₀ h' => ⟨(Quot.sound ⟨g, Homeomorph.refl Circle, hg, fun _ => rfl⟩ : _ = _).symm, h'⟩
  rcases hcond' with ⟨a, hTend, hiff⟩ | ⟨a, -, hiff⟩
  · refine hray a ?_ fun j hj => (hγenc j).mpr ((hiff j).mpr hj)
    apply h.end_of_mem
    obtain ⟨gE, hgE, -⟩ := hgO
    have hga : gE (a.val : ℂ) = (a.val : ℂ) := isotopicFixInf_fix_puncture hg hgE a
    have hT : Tendsto (fun t => (α.1 (φ t)).1) (comap Subtype.val (𝓝[<] 1)) (𝓝 (a.val : ℂ)) := by
      have h1 := (gE.continuous.tendsto (a.val : ℂ)).comp hTend
      rw [hga] at h1
      exact h1.congr fun t => by rw [Function.comp_apply, hgE, hφ]
    have hNe : NeBot (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝[<] 1)) := by
      rw [comap_neBot_iff_compl_range, Subtype.range_coe]
      intro hcon
      have h1 := inter_mem hcon (Ioo_mem_nhdsLT (zero_lt_one' ℝ))
      rw [compl_inter_self] at h1
      exact (NeBot.ne inferInstance) (empty_mem_iff_bot.mp h1)
    exact h.arc.isClosed_arcSet.mem_of_tendsto hT (Eventually.of_forall fun t => h.mem _)
  · have henc : ∀ j, curveEncloses γ.1 j ↔ (a.val : ℂ) ∉ (f '' Ioo 0 1) ∧
        JoinedIn (f '' Ioo 0 1)ᶜ (a.val : ℂ) (j.val : ℂ) := fun j => by
      rw [hγenc, hiff, joinedIn_arcCompl_of_isotopicFixInf hg α' α hφ a j, h.image_eq]
      constructor
      · rintro ⟨h₀, hj, h'⟩; exact ⟨h₀, (joinedIn_subtype_iff h₀ hj).mp h'⟩
      · rintro ⟨h₀, h'⟩; exact ⟨h₀, h'.target_mem, (joinedIn_subtype_iff _ _).mpr h'⟩
    have hsub : f '' Ioo 0 1 ⊆ arcSet f e := subset_union_left
    have ha := h.puncture_notMem a
    rcases h.stop with he | ⟨b, he⟩
    · subst he
      have hA : arcSet f none = f '' Ioo 0 1 :=
        (Set.union_eq_left.mpr fun w hw => by simp at hw)
      rw [hA]
      exact ⟨a, hdisj, ha, fun j => (henc j).trans (and_iff_right ha)⟩
    · refine hray b he fun j hj => ?_
      obtain ⟨j₀, hj₀, hj₀'⟩ : ∃ j₀, curveEncloses γ.1 j₀ ∧ j₀ ≠ b := by
        by_cases h1 : j₁ = b
        · exact ⟨j₂, hj₂, fun h2 => h12 (h1.trans h2.symm)⟩
        · exact ⟨j₁, hj₁, h1⟩
      refine (henc j).mpr ⟨ha, ((henc j₀).mp hj₀).2.trans ?_⟩
      have h1 := hoff he hj₀'
      have h2 := hoff he hj
      subst he
      exact (h.arc.joinedIn_compl h1 h2).mono (compl_subset_compl.mpr hsub)

/-! ## 2. Curves from circles, and one arc -/

/-- A circle in the coordinate `Φ` that separates the punctures in `E` from the others gives an essential curve. -/
lemma exists_essential_circle {n : ℕ} (Φ : ℂ ≃ₜ ℂ) (c : ℂ) {r : ℝ} (hr : 0 < r) (E : Fin n → Prop)
    (hin : ∀ j, E j → ‖Φ (j.val : ℂ) - c‖ < r) (hout : ∀ j, ¬ E j → r < ‖Φ (j.val : ℂ) - c‖)
    (h2 : ∃ j₁ j₂, j₁ ≠ j₂ ∧ E j₁ ∧ E j₂) (h1 : ∃ j, ¬ E j) :
    ∃ hA : ∀ j : Fin n, ‖Φ (j.val : ℂ) - c‖ ≠ r, IsEssentialCurve (pullbackCircle Φ c r hr hA) ∧
      ∀ j, curveEncloses (pullbackCircle Φ c r hr hA) j ↔ E j := by
  have hA : ∀ j : Fin n, ‖Φ (j.val : ℂ) - c‖ ≠ r := fun j => by
    by_cases hj : E j
    exacts [(hin j hj).ne, (hout j hj).ne']
  have henc : ∀ j, curveEncloses (pullbackCircle Φ c r hr hA) j ↔ E j := fun j => by
    rw [pullbackCircle_encloses_iff]
    exact ⟨fun h => by by_contra hj; exact lt_asymm h (hout j hj), hin j⟩
  refine ⟨hA, ⟨pullbackCircle_isEmbedding Φ c r hr hA, ?_, ?_⟩, henc⟩
  · obtain ⟨j₁, j₂, hne, h1, h2⟩ := h2
    exact ⟨j₁, j₂, hne, (henc j₁).mpr h1, (henc j₂).mpr h2⟩
  · exact h1.imp fun j hj h => hj ((henc j).mp h)

/-- The points of a pullback circle. -/
lemma norm_pullbackCircle {n : ℕ} (Φ : ℂ ≃ₜ ℂ) (c : ℂ) (r : ℝ) (hr : 0 < r)
    (hA : ∀ j : Fin n, ‖Φ (j.val : ℂ) - c‖ ≠ r) (t : Circle) :
    ‖Φ (pullbackCircle Φ c r hr hA t).1 - c‖ = r :=
  (range_pullbackCircle_val Φ c r hr hA).subset ⟨t, rfl⟩

/-- A curve around the side of `j₀` that stays on that side. -/
lemma exists_side_curve {n : ℕ} {A : Set ℂ} (hA : IsClosed A) (j₀ : Fin n)
    (h2 : ∃ j, j ≠ j₀ ∧ JoinedIn Aᶜ (j₀.val : ℂ) (j.val : ℂ)) (h1 : ∃ j : Fin n, ¬ JoinedIn Aᶜ (j₀.val : ℂ) (j.val : ℂ)) :
    ∃ γ : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ},
      (∀ t, JoinedIn Aᶜ (j₀.val : ℂ) (γ.1 t).1) ∧
        ∀ j, curveEncloses γ.1 j ↔ JoinedIn Aᶜ (j₀.val : ℂ) (j.val : ℂ) := by
  obtain ⟨j₁, hj₁, hj⟩ := h2
  have h0 : JoinedIn Aᶜ (j₀.val : ℂ) (j₀.val : ℂ) := JoinedIn.refl hj.source_mem
  let F : Finset ℂ := (Finset.univ.filter fun j : Fin n => JoinedIn Aᶜ (j₀.val : ℂ) (j.val : ℂ)).image fun j => (j.val : ℂ)
  have hF : ∀ j : Fin n, JoinedIn Aᶜ (j₀.val : ℂ) (j.val : ℂ) → (j.val : ℂ) ∈ F := fun j hj =>
    Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
  obtain ⟨Θ, r, hr, hin, -, hout⟩ := exists_curve_around hA F ∅ (Finset.disjoint_empty_right _) (hF j₀ h0)
    (fun a ha => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_filter.mp hj).2)
  obtain ⟨hAv, hE, henc⟩ := exists_essential_circle Θ (j₀.val : ℂ) hr
    (fun j => JoinedIn Aᶜ (j₀.val : ℂ) (j.val : ℂ)) (fun j hj => hin _ (hF j hj)) (fun j hj => hout _ hj)
    ⟨j₀, j₁, hj₁.symm, h0, hj⟩ h1
  refine ⟨⟨_, hE⟩, fun t => ?_, henc⟩
  by_contra hno
  exact (hout _ hno).ne' (norm_pullbackCircle Θ _ r hr hAv t)

/-- Disjoint curves are at distance at most `1`. -/
lemma dist_le_one_of_disjoint {n : ℕ} {γ γ' : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ}}
    (h : ∀ t s, (γ.1 t).1 ≠ (γ'.1 s).1) :
    (CurveGraph n).dist (Quot.mk _ γ) (Quot.mk _ γ') ≤ 1 ∧ (CurveGraph n).Reachable (Quot.mk _ γ) (Quot.mk _ γ') := by
  have hd : Disjoint (range γ.1) (range γ'.1) := by
    rw [Set.disjoint_left]; rintro _ ⟨t, rfl⟩ ⟨s, hs⟩; exact h t s (congrArg Subtype.val hs).symm
  exact curveGraph_dist_le_one_and_reachable_of_zero (geomInter_eq_zero_of_disjoint _ _ hd)
    (geomInter_eq_zero_of_disjoint _ _ hd.symm)

/-- The punctures enclosed by an essential curve around a side: the side contains another puncture and misses
one. -/
lemma IsSide.two_one {n : ℕ} {α : Ioo (0 : ℝ) 1 → PuncturedSphere n} {A : Set ℂ} {j₀ : Fin n}
    {γ : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ}} (hγ : IsSide α A j₀ γ.1) :
    (∃ j, j ≠ j₀ ∧ JoinedIn Aᶜ (j₀.val : ℂ) (j.val : ℂ)) ∧ ∃ j : Fin n, ¬ JoinedIn Aᶜ (j₀.val : ℂ) (j.val : ℂ) := by
  obtain ⟨j₁, j₂, h12, hj₁, hj₂⟩ := γ.2.2.1
  refine ⟨?_, γ.2.2.2.imp fun j hj h => hj ((hγ.2.2 j).mpr h)⟩
  by_cases h1 : j₁ = j₀
  · exact ⟨j₂, fun h2 => h12 (h1.trans h2.symm), (hγ.2.2 j₂).mp hj₂⟩
  · exact ⟨j₁, h1, (hγ.2.2 j₁).mp hj₁⟩

/-! ## 3. Two curves around the same side -/

/-- A point off the arc reaches the arc from inside its own component of the complement of `A`, and then follows
the arc to infinity. -/
lemma Plane.IsArcFromInfinity.exists_far {f : ℝ → ℂ} {e : Option ℂ} (h : IsArcFromInfinity f e) {K : Set ℂ}
    (hK : Disjoint (arcSet f e) K) {b : ℂ} (hb : ∀ w, JoinedIn (arcSet f e)ᶜ b w → w ∉ K) (R : ℝ) :
    ∃ w, R < ‖w‖ ∧ JoinedIn Kᶜ b w := by
  have hcl := h.isClosed_arcSet
  obtain ⟨p, hp, hbp⟩ : ∃ p ∈ arcSet f e, JoinedIn Kᶜ b p := by
    by_cases hbA : b ∈ arcSet f e
    · exact ⟨b, hbA, JoinedIn.refl (Set.disjoint_left.mp hK hbA)⟩
    have hq : f (1 / 2) ∈ arcSet f e := Or.inl ⟨1 / 2, by norm_num, rfl⟩
    have hne : (arcSet f e).Nonempty := ⟨_, hq⟩
    obtain ⟨γ⟩ : Joined b (f (1 / 2)) := PathConnectedSpace.joined _ _
    obtain ⟨t₀, ht₀, hlt⟩ := exists_first_hit γ (g := fun z => Metric.infDist z (arcSet f e))
      (Metric.continuous_infDist_pt _) (r := 0) ((hcl.notMem_iff_infDist_pos hne).mp hbA)
      ⟨1, by rw [γ.target, Metric.infDist_zero_of_mem hq]⟩
    have hmem : γ t₀ ∈ arcSet f e := (hcl.mem_iff_infDist_zero hne).mpr ht₀
    refine ⟨γ t₀, hmem, joinedIn_of_path_le γ t₀ fun t ht => ?_⟩
    rcases ht.eq_or_lt with rfl | ht
    · exact Set.disjoint_left.mp hK hmem
    · refine hb _ (joinedIn_of_path_le γ t fun s hs => ?_)
      exact (hcl.notMem_iff_infDist_pos hne).mpr (hlt s (hs.trans_lt ht))
  obtain ⟨t, htR, ht⟩ := ((h.start.eventually_gt_atTop R).and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
  refine ⟨f t, htR, hbp.trans ?_⟩
  have ht' : f t ∈ arcSet f e := Or.inl ⟨t, ht, rfl⟩
  rcases e with _ | a
  · have hA : arcSet f none = f '' Ioo 0 1 := Set.union_eq_left.mpr fun w hw => by simp at hw
    rw [hA] at hK hp
    exact h.joinedIn_arc hK hp ⟨t, ht, rfl⟩
  · exact (h.joinedIn_end hK hp).trans (h.joinedIn_end hK ht').symm

/-- If a puncture outside the first curve is joined to points arbitrarily far away off both curves, it can be moved far
away, and then a large circle that leaves it out is an essential curve disjoint from both. -/
lemma dist_le_two_of_far {n : ℕ} {γ γ' : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ}} {a : Fin n}
    (ha : ¬ curveEncloses γ.1 a)
    (hfar : ∀ R : ℝ, ∃ w, R < ‖w‖ ∧ JoinedIn (range (fun t => (γ.1 t).1) ∪ range fun t => (γ'.1 t).1)ᶜ (a.val : ℂ) w) :
    (CurveGraph n).dist (Quot.mk _ γ) (Quot.mk _ γ') ≤ 2 ∧ (CurveGraph n).Reachable (Quot.mk _ γ) (Quot.mk _ γ') := by
  set K : Set ℂ := range (fun t => (γ.1 t).1) ∪ range fun t => (γ'.1 t).1 with hKdef
  have hKc : IsCompact K := (isCompact_range (continuous_subtype_val.comp γ.2.1.continuous)).union
    (isCompact_range (continuous_subtype_val.comp γ'.2.1.continuous))
  obtain ⟨x, y, hxy, hx, hy⟩ := γ.2.2.1
  have hxa : (x.val : ℂ) ≠ (a.val : ℂ) := fun h' => ha (by
    rwa [show a = x from Fin.ext (by exact_mod_cast h'.symm)])
  have hya : (y.val : ℂ) ≠ (a.val : ℂ) := fun h' => ha (by
    rwa [show a = y from Fin.ext (by exact_mod_cast h'.symm)])
  obtain ⟨R₀, hR₀⟩ := hKc.isBounded.exists_norm_le
  let R : ℝ := max (max R₀ 1) (max ‖(x.val : ℂ)‖ ‖(y.val : ℂ)‖)
  have hRK : ∀ z ∈ K, ‖z‖ ≤ R := fun z hz => (hR₀ z hz).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hR0 : 0 < R := zero_lt_one.trans_le ((le_max_right _ _).trans (le_max_left _ _))
  have hRx : ‖(x.val : ℂ)‖ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRy : ‖(y.val : ℂ)‖ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨w, hw, hj⟩ := hfar (R + 1)
  have hwx : w ≠ (x.val : ℂ) := by rintro rfl; linarith
  have hwy : w ≠ (y.val : ℂ) := by rintro rfl; linarith
  obtain ⟨Φ, hΦ, hΦa⟩ := exists_move
    (hKc.isClosed.isOpen_compl.sdiff ({(x.val : ℂ), (y.val : ℂ)} : Finset ℂ).finite_toSet.isClosed)
    (joinedIn_sdiff_finite hKc.isClosed.isOpen_compl hj {(x.val : ℂ), (y.val : ℂ)}
      (by simp [hxa.symm, hya.symm]) (by simp [hwx, hwy]))
  have hΦx : Φ (x.val : ℂ) = x.val := hΦ.apply_of_notMem fun h' => h'.2 (by simp)
  have hΦy : Φ (y.val : ℂ) = y.val := hΦ.apply_of_notMem fun h' => h'.2 (by simp)
  have hΦK : ∀ z ∈ K, Φ z = z := fun z hz => hΦ.apply_of_notMem fun h' => h'.1 hz
  obtain ⟨r, hr, hrn⟩ : ∃ r ∈ Ioo R (R + 1), r ∉ range fun j : Fin n => ‖Φ (j.val : ℂ)‖ :=
    ((Ioo_infinite (lt_add_one R)).sdiff (finite_range _)).nonempty.imp fun r hr => hr
  have hne : ∀ j : Fin n, ‖Φ (j.val : ℂ)‖ ≠ r := fun j hj' => hrn ⟨j, hj'⟩
  have hr0 : 0 < r := hR0.trans hr.1
  obtain ⟨hA, hE, -⟩ := exists_essential_circle Φ 0 hr0 (fun j : Fin n => ‖Φ (j.val : ℂ)‖ < r)
    (fun j hj' => by rwa [sub_zero])
    (fun j hj' => by rw [sub_zero]; exact lt_of_le_of_ne (not_lt.mp hj') (hne j).symm)
    ⟨x, y, hxy, by rw [hΦx]; exact hRx.trans_lt hr.1, by rw [hΦy]; exact hRy.trans_lt hr.1⟩
    ⟨a, by rw [hΦa, not_lt]; linarith [hr.2]⟩
  have hoff : ∀ t, (pullbackCircle Φ 0 r hr0 hA t).1 ∉ K := fun t ht => by
    have h1 := norm_pullbackCircle Φ 0 r hr0 hA t
    rw [hΦK _ ht, sub_zero] at h1
    linarith [hRK _ ht, hr.1]
  have h1 := dist_le_one_of_disjoint (γ := γ) (γ' := ⟨_, hE⟩) fun t s hts => hoff s (Or.inl ⟨t, hts⟩)
  have h2 := dist_le_one_of_disjoint (γ := ⟨_, hE⟩) (γ' := γ') fun t s hts => hoff t (Or.inr ⟨s, hts.symm⟩)
  exact ⟨(dist_triangle_of_reachable h1.2 h2.2).trans (add_le_add h1.1 h2.1), h1.2.trans h2.2⟩

/-- Points far from the origin are joined far from the origin. -/
lemma joinedIn_far {R : ℝ} (hR : 0 ≤ R) {w w' : ℂ} (hw : R < ‖w‖) (hw' : R < ‖w'‖) :
    JoinedIn {z : ℂ | R < ‖z‖} w w' := by
  have key : ∀ {u : ℂ}, R < ‖u‖ → ∀ {M : ℝ}, ‖u‖ ≤ M → ∃ v, ‖v‖ = M ∧ JoinedIn {z : ℂ | R < ‖z‖} u v := by
    intro u hu M hM
    have hu0 : 0 < ‖u‖ := hR.trans_lt hu
    have hc : (1 : ℝ) ≤ M / ‖u‖ := (one_le_div hu0).mpr hM
    obtain ⟨p, hp⟩ : JoinedIn (Icc 1 (M / ‖u‖)) (1 : ℝ) (M / ‖u‖) :=
      ((convex_Icc _ _).isPathConnected ⟨1, le_rfl, hc⟩).joinedIn _ ⟨le_rfl, hc⟩ _ ⟨hc, le_rfl⟩
    refine ⟨((M / ‖u‖ : ℝ) : ℂ) * u, ?_, ((p.map (f := fun c : ℝ => (c : ℂ) * u) (by fun_prop)).cast (by simp) rfl), fun t => ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hu0.ne']
    · change R < ‖((p t : ℝ) : ℂ) * u‖
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans (hp t).1)]
      nlinarith [(hp t).1]
  obtain ⟨v, hv, h1⟩ := key hw (le_max_left ‖w‖ ‖w'‖)
  obtain ⟨v', hv', h2⟩ := key hw' (le_max_right ‖w‖ ‖w'‖)
  have hM : R < max ‖w‖ ‖w'‖ := hw.trans_le (le_max_left _ _)
  refine h1.trans (JoinedIn.trans ?_ h2.symm)
  refine ((isPathConnected_sphere (by simp [Complex.rank_real_complex]) (0 : ℂ)
    (hR.trans hM.le)).joinedIn v (by simpa using hv) v' (by simpa using hv')).mono fun z hz => ?_
  rw [mem_sphere_zero_iff_norm] at hz
  exact hM.trans_eq hz.symm

/-- The curve of a side is off the closed arc. -/
lemma IsSide.notMem {n : ℕ} {α : Ioo (0 : ℝ) 1 → PuncturedSphere n} {f : ℝ → ℂ} {e : Option ℂ}
    (h : IsPlaneArc α f e) {j₀ : Fin n} {γ : Circle → PuncturedSphere n} (hγ : IsSide α (arcSet f e) j₀ γ)
    (t : Circle) : (γ t).1 ∉ arcSet f e := by
  rintro (⟨s, hs, hst⟩ | ht)
  · exact Set.disjoint_left.mp hγ.1 ⟨⟨s, hs⟩, rfl⟩ ⟨t, Subtype.ext (hst.symm.trans (h.eq ⟨s, hs⟩))⟩
  · rcases h.stop with rfl | ⟨j, rfl⟩
    · simp at ht
    · exact (γ t).2 j (Option.some.inj ht).symm

/-- A curve off an arc that encloses the puncture `j₀` stays on the side of `j₀`: otherwise `j₀` could follow the arc to
infinity without crossing the curve. -/
lemma IsPlaneArc.joinedIn_curve {n : ℕ} {α : Ioo (0 : ℝ) 1 → PuncturedSphere n} {f : ℝ → ℂ} {e : Option ℂ}
    (h : IsPlaneArc α f e) {j₀ : Fin n} {δ : Circle → PuncturedSphere n} (hc : Continuous δ)
    (hδ : ∀ t, (δ t).1 ∉ arcSet f e) (hj₀ : curveEncloses δ j₀) (t : Circle) :
    JoinedIn (arcSet f e)ᶜ (j₀.val : ℂ) (δ t).1 := by
  have hcδ : Continuous fun t => (δ t).1 := continuous_subtype_val.comp hc
  by_contra ht
  have hK : Disjoint (arcSet f e) (range fun t => (δ t).1) := Set.disjoint_left.mpr (by
    rintro _ hw ⟨s, rfl⟩; exact hδ s hw)
  have hb : ∀ w, JoinedIn (arcSet f e)ᶜ (j₀.val : ℂ) w → w ∉ range fun t => (δ t).1 := by
    rintro _ hw ⟨s, rfl⟩
    obtain ⟨p⟩ : Joined s t := PathConnectedSpace.joined _ _
    exact ht (hw.trans ⟨p.map hcδ, fun u => hδ _⟩)
  have hj : (j₀.val : ℂ) ∉ range fun t => (δ t).1 := fun ⟨s, hs⟩ => (δ s).2 j₀ hs
  obtain ⟨R, hR⟩ := (isCompact_range hcδ).isBounded.exists_norm_le
  obtain ⟨w, hw, hwj⟩ := h.arc.exists_far hK hb (max R 0)
  obtain ⟨w', hw', hno'⟩ := hj₀ hj (max R 0)
  have hsub : {z : ℂ | max R 0 < ‖z‖} ⊆ (range fun t => (δ t).1)ᶜ := fun z hz hz' =>
    ((hR z hz').trans (le_max_left _ _)).not_gt hz
  exact hno' (hsub hw') ((joinedIn_subtype_iff _ _).mpr
    (hwj.trans ((joinedIn_far (le_max_right _ _) hw hw').mono hsub)))

/-- The curve of a side stays on that side. -/
lemma IsSide.joinedIn {n : ℕ} {α : Ioo (0 : ℝ) 1 → PuncturedSphere n} {f : ℝ → ℂ} {e : Option ℂ}
    (h : IsPlaneArc α f e) {j₀ : Fin n} {γ : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ}}
    (hγ : IsSide α (arcSet f e) j₀ γ.1) (t : Circle) : JoinedIn (arcSet f e)ᶜ (j₀.val : ℂ) (γ.1 t).1 :=
  h.joinedIn_curve γ.2.1.continuous (hγ.notMem h) ((hγ.2.2 j₀).mpr (JoinedIn.refl hγ.2.1)) t

/-- Two essential curves off one arc that enclose exactly the punctures on the same side of it are at distance at most
`2`. The written proof uses that they are isotopic. The distance bound is enough for Lemma 2.9 and needs no classification of curves in a disk. -/
lemma IsSide.dist_le_two {n : ℕ}
    {α : Ioo (0 : ℝ) 1 → PuncturedSphere n} {f : ℝ → ℂ} {e : Option ℂ}
    (h : IsPlaneArc α f e) {j₀ : Fin n} {γ γ' : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ}}
    (hγ : IsSide α (arcSet f e) j₀ γ.1) (hγ' : ∀ t, (γ'.1 t).1 ∉ arcSet f e)
    (henc : ∀ j, curveEncloses γ'.1 j ↔ curveEncloses γ.1 j) :
    (CurveGraph n).dist (Quot.mk _ γ) (Quot.mk _ γ') ≤ 2 ∧ (CurveGraph n).Reachable (Quot.mk _ γ) (Quot.mk _ γ') := by
  obtain ⟨a, ha⟩ := hγ.two_one.2
  have hs' := h.joinedIn_curve γ'.2.1.continuous hγ' ((henc j₀).mpr ((hγ.2.2 j₀).mpr (JoinedIn.refl hγ.2.1)))
  refine dist_le_two_of_far (a := a) (fun h' => ha ((hγ.2.2 a).mp h')) (h.arc.exists_far ?_ ?_)
  · rw [Set.disjoint_right]
    rintro _ (⟨t, rfl⟩ | ⟨t, rfl⟩)
    exacts [hγ.notMem h t, hγ' t]
  · rintro _ hw (⟨t, rfl⟩ | ⟨t, rfl⟩)
    exacts [ha ((hγ.joinedIn h t).trans hw.symm), ha ((hs' t).trans hw.symm)]

/-- Distance bounds add up. `SimpleGraph.dist` is `0` between components, so reachability is carried along. -/
lemma dist_reachable_trans {V : Type*} {G : SimpleGraph V} {u v w : V} {a b : ℕ}
    (h₁ : G.dist u v ≤ a ∧ G.Reachable u v) (h₂ : G.dist v w ≤ b ∧ G.Reachable v w) :
    G.dist u w ≤ a + b ∧ G.Reachable u w :=
  ⟨(dist_triangle_of_reachable h₁.2 h₂.2).trans (add_le_add h₁.1 h₂.1), h₁.2.trans h₂.2⟩

/-- The symmetric form of a distance bound, for use with `dist_reachable_trans`. -/
lemma dist_reachable_symm {V : Type*} {G : SimpleGraph V} {u v : V} {a : ℕ}
    (h : G.dist u v ≤ a ∧ G.Reachable u v) : G.dist v u ≤ a ∧ G.Reachable v u :=
  ⟨SimpleGraph.dist_comm.trans_le h.1, h.2.symm⟩

/-! ## 4. The boundary curves of one arc -/

/-- Lemma 2.9, one arc: `arcBoundaryCurves v` is nonempty and has diameter at most `2`. -/
lemma arcBoundaryCurves_nonempty_and_diam {n : ℕ} (hn : 3 ≤ n) (v : Arc n) :
    (arcBoundaryCurves v).Nonempty ∧
      ∀ c₁ ∈ arcBoundaryCurves v, ∀ c₂ ∈ arcBoundaryCurves v, (CurveGraph n).dist c₁ c₂ ≤ 2 := by
  obtain ⟨α, rfl⟩ := Quot.exists_rep v
  obtain ⟨f, e, h⟩ := α.2.exists_isPlaneArc
  have hcl := h.arc.isClosed_arcSet
  constructor
  · -- a side with two punctures that misses a puncture
    obtain ⟨j₀, h2, h1⟩ : ∃ j₀ : Fin n, (∃ j, j ≠ j₀ ∧ JoinedIn (arcSet f e)ᶜ (j₀.val : ℂ) (j.val : ℂ)) ∧
        ∃ j : Fin n, ¬ JoinedIn (arcSet f e)ᶜ (j₀.val : ℂ) (j.val : ℂ) := by
      have hthird : ∀ a b : Fin n, ∃ c, c ≠ a ∧ c ≠ b := fun a b => by
        have : ({a, b} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
          rw [Finset.card_univ, Fintype.card_fin]; exact Finset.card_le_two.trans_lt (by omega)
        obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card this
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
        exact ⟨c, hc⟩
      have hoff : ∀ j : Fin n, e ≠ some (j.val : ℂ) → (j.val : ℂ) ∉ arcSet f e := fun j he hm => he (h.end_of_mem hm)
      rcases h.stop with he | ⟨a, he⟩
      · rcases α.2.2.2 with ⟨j, hj⟩ | ⟨-, j₁, j₂, h₁, h₂, h12⟩
        · exfalso
          have hNe : NeBot (map (fun t : Ioo (0 : ℝ) 1 => t.1) (comap Subtype.val (𝓝[<] 1))) := by
            rw [map_comap_of_mem (by rw [Subtype.range_coe]; exact Ioo_mem_nhdsLT zero_lt_one)]
            infer_instance
          have hNe' : NeBot (comap (Subtype.val : Ioo (0 : ℝ) 1 → ℝ) (𝓝[<] 1)) := hNe.of_map
          have := h.end_of_mem (hcl.mem_of_tendsto hj (Eventually.of_forall fun t => h.mem t))
          rw [he] at this; simp at this
        · rw [joinedIn_subtype_iff, ← h.image_eq] at h12
          have hno : ∀ j : Fin n, (j.val : ℂ) ∉ arcSet f e := fun j => hoff j (by rw [he]; simp)
          have h12' : ¬ JoinedIn (arcSet f e)ᶜ (j₁.val : ℂ) (j₂.val : ℂ) := fun h' =>
            h12 (h'.mono (compl_subset_compl.mpr subset_union_left))
          obtain ⟨j₃, h31, h32⟩ := hthird j₁ j₂
          rcases h.arc.joinedIn_of_three (hno j₁) (hno j₂) (hno j₃) h12' with h' | h'
          · exact ⟨j₁, ⟨j₃, h31, h'⟩, j₂, h12'⟩
          · exact ⟨j₂, ⟨j₃, h32, h'⟩, j₁, fun h' => h12' h'.symm⟩
      · obtain ⟨b, hba, -⟩ := hthird a a
        obtain ⟨c, hca, hcb⟩ := hthird a b
        have hne : ∀ j : Fin n, j ≠ a → (j.val : ℂ) ∉ arcSet f e := fun j hj => hoff j (by
          rw [he]; intro h'; exact hj (Fin.ext (by exact_mod_cast (Option.some.inj h').symm)))
        have hb := hne b hba
        have hc := hne c hca
        refine ⟨b, ⟨c, hcb, ?_⟩, a, fun h' => h'.target_mem (Or.inr he)⟩
        subst he
        exact h.arc.joinedIn_compl hb hc
    obtain ⟨γ, hγ, henc⟩ := exists_side_curve hcl j₀ h2 h1
    have hs : IsSide α.1 (arcSet f e) j₀ γ.1 := ⟨Set.disjoint_left.mpr (by
      rintro _ ⟨t, rfl⟩ ⟨s, hs⟩; exact (hγ s).target_mem (by rw [hs]; exact h.mem t)), h2.choose_spec.2.source_mem, henc⟩
    exact ⟨Quot.mk _ γ, α, γ, rfl, rfl, hs.1, hs.condition h⟩
  · intro c₁ hc₁ c₂ hc₂
    obtain ⟨γ₁, j₁, rfl, h₁⟩ := exists_isSide_of_mem h hc₁
    obtain ⟨γ₂, j₂, rfl, h₂⟩ := exists_isSide_of_mem h hc₂
    by_cases h12 : JoinedIn (arcSet f e)ᶜ (j₁.val : ℂ) (j₂.val : ℂ)
    · exact (h₁.dist_le_two h (h₂.notMem h) fun j => (h₂.2.2 j).trans
        ((⟨h12.trans, h12.symm.trans⟩ : _ ↔ _).trans (h₁.2.2 j).symm)).1
    · exact (dist_le_one_of_disjoint fun t s hts =>
        h12 ((h₁.joinedIn h t).trans (hts ▸ (h₂.joinedIn h s).symm))).1.trans one_le_two

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid
