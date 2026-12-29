/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.ArcSides

/-!
# Boundary curves of two disjoint arcs (Lemma 2.9)

For `n ≥ 3` the boundary curves of adjacent arcs have distance at most `10` in `CurveGraph n`
(`arcBoundaryCurves_adj_dist_le_ten`). The written proof has the bound `2`: it uses that curves around the same side of
an arc are isotopic, where this file uses that they are at distance at most `2` (`IsSide.dist_le_two`).
1. If two punctures are joined off both arcs, a curve around these two is disjoint from a boundary curve of each
   arc (`dist_le_six_of_joined`).
2. Otherwise `n = 3` and each boundary curve leaves out one puncture. If these differ, there are curves around
   the two sides that meet at most twice (`dist_le_five_of_ne`).
3. If both curves leave out the same puncture, both arcs end there (`ends_eq_of_not_joined`). The arcs are straightened
   near this end, and curves around sides of the new arcs can be chosen equal or so that each meets a common circle at
   most twice. Each is at distance at most `4` from the boundary curve of the old arc (`dist_le_ten_of_ends_eq`).
-/

@[expose] public section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid

/-- The third puncture, in the case of three punctures. -/
lemma exists_third : ∀ a b : Fin 3, ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by decide

/-- The two punctures that a boundary curve encloses, in the case of three punctures. -/
lemma exists_other_two : ∀ a : Fin 3, ∃ b c : Fin 3, b ≠ a ∧ c ≠ a ∧ b ≠ c := by decide

open Set Filter Topology Plane
open scoped Classical

variable {n : ℕ} {α : Fin 2 → {α : Ioo (0 : ℝ) 1 → PuncturedSphere n // IsEssentialArc α}}
  {f : Fin 2 → ℝ → ℂ} {e : Fin 2 → Option ℂ} {j₀ : Fin 2 → Fin n}
  {γ : Fin 2 → {γ : Circle → PuncturedSphere n // IsEssentialCurve γ}}

/-- Case 1 of the two-arc bound: two punctures are joined off both arcs. -/
lemma dist_le_six_of_joined (hn : 3 ≤ n)
    (h : ∀ i, IsPlaneArc (α i).1 (f i) (e i)) (hγ : ∀ i, IsSide (α i).1 (arcSet (f i) (e i)) (j₀ i) (γ i).1)
    {x y : Fin n} (hxy : x ≠ y)
    (hU : JoinedIn (arcSet (f 0) (e 0) ∪ arcSet (f 1) (e 1))ᶜ (x.val : ℂ) (y.val : ℂ)) :
    (CurveGraph n).dist (Quot.mk _ (γ 0)) (Quot.mk _ (γ 1)) ≤ 6 := by
  let P : Finset ℂ := Finset.univ.image fun j : Fin n => (j.val : ℂ)
  have hP : ∀ j : Fin n, (j.val : ℂ) ∈ P := fun j => Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have hcast : ∀ {j j' : Fin n}, (j.val : ℂ) = (j'.val : ℂ) → j = j' := fun h => Fin.ext (by exact_mod_cast h)
  obtain ⟨Θ, r, hr, hx, hy, hrest, hout, hΨ⟩ := exists_nested_curves
    (S := fun i => arcSet (f i) (e i)) (fun i => (h i).arc.isClosed_arcSet) P (hP x) hU
  obtain ⟨z, hz⟩ : ∃ z, z ∉ ({x, y} : Finset (Fin n)) := by
    have : ({x, y} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
      rw [Finset.card_univ, Fintype.card_fin]; exact Finset.card_le_two.trans_lt (by omega)
    exact (Finset.exists_mem_notMem_of_card_lt_card this).imp fun _ h => h.2
  obtain ⟨hA, hE, -⟩ := exists_essential_circle Θ (x.val : ℂ) hr (fun j => j = x ∨ j = y)
    (by rintro j (rfl | rfl); exacts [hx, hy])
    (fun j hj => by
      rw [not_or] at hj
      exact hrest _ (hP j) (fun h => hj.1 (hcast h)) fun h => hj.2 (hcast h))
    ⟨x, y, hxy, Or.inl rfl, Or.inr rfl⟩ ⟨z, by simpa using hz⟩
  let δ : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ} := ⟨_, hE⟩
  have hδ : ∀ t, ‖Θ (δ.1 t).1 - (x.val : ℂ)‖ = r := norm_pullbackCircle Θ _ r hr hA
  have hδU : ∀ t, JoinedIn (arcSet (f 0) (e 0) ∪ arcSet (f 1) (e 1))ᶜ (x.val : ℂ) (δ.1 t).1 := fun t => by
    by_contra hno; exact (hout _ hno).ne' (hδ t)
  have key : ∀ i, (CurveGraph n).dist (Quot.mk _ (γ i)) (Quot.mk _ δ) ≤ 3 ∧
      (CurveGraph n).Reachable (Quot.mk _ (γ i)) (Quot.mk _ δ) := by
    intro i
    have hsub : arcSet (f i) (e i) ⊆ arcSet (f 0) (e 0) ∪ arcSet (f 1) (e 1) := by
      fin_cases i; exacts [subset_union_left, subset_union_right]
    have hδi : ∀ t, JoinedIn (arcSet (f i) (e i))ᶜ (x.val : ℂ) (δ.1 t).1 := fun t =>
      (hδU t).mono (compl_subset_compl.mpr hsub)
    by_cases hj : JoinedIn (arcSet (f i) (e i))ᶜ ((j₀ i).val : ℂ) (x.val : ℂ)
    · obtain ⟨Ψ, R, hR, hin, hout', hne⟩ := hΨ i
      have hiff : ∀ w, JoinedIn (arcSet (f i) (e i))ᶜ (x.val : ℂ) w ↔
          JoinedIn (arcSet (f i) (e i))ᶜ ((j₀ i).val : ℂ) w := fun w => ⟨hj.trans, hj.symm.trans⟩
      obtain ⟨hA', hE', henc⟩ := exists_essential_circle Ψ (x.val : ℂ) hR (fun j => curveEncloses (γ i).1 j)
        (fun j hj' => hin _ (hP j) ((hiff _).mpr (((hγ i).2.2 j).mp hj')))
        (fun j hj' => hout' _ fun h' => hj' (((hγ i).2.2 j).mpr ((hiff _).mp h'))) (γ i).2.2.1 (γ i).2.2.2
      have hR' := norm_pullbackCircle Ψ (x.val : ℂ) R hR hA'
      exact dist_reachable_trans ((hγ i).dist_le_two (h i) (γ' := ⟨_, hE'⟩) (fun t ht => by
        exact (hout' _ fun h' => h'.target_mem ht).ne' (hR' t)) henc)
        (dist_le_one_of_disjoint fun t s hts => hne _ (hδ s) (by rw [← hts]; exact hR' t))
    · exact (dist_le_one_of_disjoint fun t s hts =>
        hj (((hγ i).joinedIn (h i) t).trans (hts ▸ (hδi s).symm))).imp_left (·.trans (by norm_num))
  exact (dist_reachable_trans (key 0) (dist_reachable_symm (key 1))).1

/-- If no two punctures are joined off both arcs, there are only three punctures. -/
lemma eq_three_of_not_joined (hn : 3 ≤ n) (h : ∀ i, IsPlaneArc (α i).1 (f i) (e i))
    (hdisj : Disjoint (f 0 '' Ioo 0 1) (f 1 '' Ioo 0 1))
    (hU : ∀ x y : Fin n, x ≠ y → ¬ JoinedIn (arcSet (f 0) (e 0) ∪ arcSet (f 1) (e 1))ᶜ (x.val : ℂ) (y.val : ℂ)) :
    n = 3 := by
  have hinj : Function.Injective fun j : Fin n => (j.val : ℂ) := fun a b h =>
    Fin.ext (Nat.cast_injective (R := ℂ) h)
  have := card_le_three f e (fun i => (h i).arc) hdisj (Finset.univ.image fun j : Fin n => (j.val : ℂ))
    (fun i a ha i' => by
      rcases (h i).stop with h' | ⟨j, h'⟩
      · rw [h'] at ha; simp at ha
      · rw [h'] at ha; obtain rfl := Option.some.inj ha; exact (h i').puncture_notMem j)
    (fun q hq i => by obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq; exact (h i).puncture_notMem j)
    (fun q hq q' hq' hne => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨j', -, rfl⟩ := Finset.mem_image.mp hq'
      exact hU j j' fun h => hne (congrArg (fun j : Fin n => (j.val : ℂ)) h))
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin] at this
  omega

section three
variable {α : Fin 2 → {α : Ioo (0 : ℝ) 1 → PuncturedSphere 3 // IsEssentialArc α}} {j₀ : Fin 2 → Fin 3}
  {γ : Fin 2 → {γ : Circle → PuncturedSphere 3 // IsEssentialCurve γ}}

/-- With three punctures an essential curve leaves out exactly one. -/
lemma exists_left_out (γ : {γ : Circle → PuncturedSphere 3 // IsEssentialCurve γ}) :
    ∃ a : Fin 3, ∀ j, curveEncloses γ.1 j ↔ j ≠ a := by
  obtain ⟨j₁, j₂, h12, h1, h2⟩ := γ.2.2.1
  obtain ⟨a, ha⟩ := γ.2.2.2
  have h1a : j₁ ≠ a := by rintro rfl; exact ha h1
  have h2a : j₂ ≠ a := by rintro rfl; exact ha h2
  refine ⟨a, fun j => ⟨by rintro hj rfl; exact ha hj, fun hj => ?_⟩⟩
  have : j = j₁ ∨ j = j₂ := by omega
  rcases this with rfl | rfl <;> assumption

/-- The side of a boundary curve in terms of the puncture it leaves out. -/
lemma IsSide.joined_iff {α : Ioo (0 : ℝ) 1 → PuncturedSphere 3} {A : Set ℂ} {j₀ a b : Fin 3}
    {γ : Circle → PuncturedSphere 3} (hγ : IsSide α A j₀ γ) (ha : ∀ j, curveEncloses γ j ↔ j ≠ a) (hb : b ≠ a)
    (j : Fin 3) : JoinedIn Aᶜ (b.val : ℂ) (j.val : ℂ) ↔ j ≠ a := by
  have h1 := (hγ.2.2 b).mp ((ha b).mpr hb)
  rw [← ha, hγ.2.2]
  exact ⟨h1.trans, h1.symm.trans⟩

/-- Case 2 of the two-arc bound: the curves leave out different punctures. -/
lemma dist_le_five_of_ne
    (h : ∀ i, IsPlaneArc (α i).1 (f i) (e i)) (hdisj : Disjoint (f 0 '' Ioo 0 1) (f 1 '' Ioo 0 1))
    (hγ : ∀ i, IsSide (α i).1 (arcSet (f i) (e i)) (j₀ i) (γ i).1)
    (hU : ∀ x y : Fin 3, x ≠ y → ¬ JoinedIn (arcSet (f 0) (e 0) ∪ arcSet (f 1) (e 1))ᶜ (x.val : ℂ) (y.val : ℂ))
    {a b : Fin 3} (hab : a ≠ b) (ha : ∀ j, curveEncloses (γ 0).1 j ↔ j ≠ a)
    (hb : ∀ j, curveEncloses (γ 1).1 j ↔ j ≠ b) :
    (CurveGraph 3).dist (Quot.mk _ (γ 0)) (Quot.mk _ (γ 1)) ≤ 5 := by
  obtain ⟨c, hca, hcb⟩ : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := exists_third a b
  have hcast : ∀ {j j' : Fin 3}, (j.val : ℂ) = (j'.val : ℂ) → j = j' := fun h => Fin.ext (by exact_mod_cast h)
  have h0 := (hγ 0).joined_iff ha hca
  have h1 := (hγ 1).joined_iff hb hcb
  have hac := (h1 a).mpr hab
  have hbc := (h0 b).mpr hab.symm
  have hna : ¬ JoinedIn (arcSet (f 0) (e 0))ᶜ (c.val : ℂ) (a.val : ℂ) := fun h' => (h0 a).mp h' rfl
  have hnb : ¬ JoinedIn (arcSet (f 1) (e 1))ᶜ (c.val : ℂ) (b.val : ℂ) := fun h' => (h1 b).mp h' rfl
  have hs0 := compl_subset_compl.mpr (subset_union_left (s := arcSet (f 0) (e 0)) (t := arcSet (f 1) (e 1)))
  have hs1 := compl_subset_compl.mpr (subset_union_right (s := arcSet (f 0) (e 0)) (t := arcSet (f 1) (e 1)))
  obtain ⟨Θ, c₁, c₂, r₁, r₂, hr₁, hr₂, hne, hb₁, hc₁, ha₁, hS₁, ha₂, hc₂, hb₂, hS₂⟩ :=
    exists_two_curves (h 0).arc.isClosed_arcSet (h 1).arc.isClosed_arcSet hbc hac.symm hna hnb (by
      intro c' h0' h1'
      by_contra hno
      have hcU : (c.val : ℂ) ∈ (arcSet (f 0) (e 0) ∪ arcSet (f 1) (e 1))ᶜ := fun h' =>
        h'.elim hbc.source_mem hac.source_mem
      have h1c : c' ≠ (c.val : ℂ) := by rintro rfl; exact hno (JoinedIn.refl hcU)
      have h1a : c' ≠ (a.val : ℂ) := by rintro rfl; exact hna h0'
      have h1b : c' ≠ (b.val : ℂ) := by rintro rfl; exact hnb h1'
      have hcard := card_le_three f e (fun i => (h i).arc) hdisj {c', (c.val : ℂ), (a.val : ℂ), (b.val : ℂ)}
        (fun i q hq i' => by
          rcases (h i).stop with h' | ⟨j, h'⟩
          · rw [h'] at hq; simp at hq
          · rw [h'] at hq; obtain rfl := Option.some.inj hq; exact (h i').puncture_notMem j)
        (fun q hq i => by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · fin_cases i
            exacts [fun h' => h0'.target_mem (Or.inl h'), fun h' => h1'.target_mem (Or.inl h')]
          all_goals exact (h i).puncture_notMem _)
        (fun q hq q' hq' hqq h' => by
          have hca' : ¬ JoinedIn (arcSet (f 0) (e 0) ∪ arcSet (f 1) (e 1))ᶜ c' (a.val : ℂ) := fun h' =>
            hna (h0'.trans (h'.mono hs0))
          have hcb' : ¬ JoinedIn (arcSet (f 0) (e 0) ∪ arcSet (f 1) (e 1))ᶜ c' (b.val : ℂ) := fun h' =>
            hnb (h1'.trans (h'.mono hs1))
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq hq'
          rcases hq with rfl | rfl | rfl | rfl <;> rcases hq' with rfl | rfl | rfl | rfl
          · exact hqq rfl
          · exact hno h'.symm
          · exact hca' h'
          · exact hcb' h'
          · exact hno h'
          · exact hqq rfl
          · exact hU _ _ hca h'
          · exact hU _ _ hcb h'
          · exact hca' h'.symm
          · exact hU _ _ hca.symm h'
          · exact hqq rfl
          · exact hU _ _ hab h'
          · exact hcb' h'.symm
          · exact hU _ _ hcb.symm h'
          · exact hU _ _ hab.symm h'
          · exact hqq rfl)
      rw [Finset.card_insert_of_notMem (by simp [h1c, h1a, h1b]),
        Finset.card_insert_of_notMem (by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h' => hca (hcast h'), fun h' => hcb (hcast h')⟩),
        Finset.card_pair fun h' => hab (hcast h')] at hcard
      omega)
  have hcases : ∀ {k : Fin 3}, k = a ∨ k = b ∨ k = c := by omega
  obtain ⟨hA₁, hE₁, he₁⟩ := exists_essential_circle (n := 3) Θ c₁ hr₁ (· ≠ a)
    (fun j hj => by rcases hcases (k := j) with rfl | rfl | rfl; exacts [absurd rfl hj, hb₁, hc₁])
    (fun j hj => by rw [not_not] at hj; subst hj; exact ha₁) ⟨b, c, hcb.symm, hab.symm, hca⟩ ⟨a, not_not.mpr rfl⟩
  obtain ⟨hA₂, hE₂, he₂⟩ := exists_essential_circle (n := 3) Θ c₂ hr₂ (· ≠ b)
    (fun j hj => by rcases hcases (k := j) with rfl | rfl | rfl; exacts [ha₂, absurd rfl hj, hc₂])
    (fun j hj => by rw [not_not] at hj; subst hj; exact hb₂) ⟨a, c, hca.symm, hab, hcb⟩ ⟨b, not_not.mpr rfl⟩
  have k₀ := (hγ 0).dist_le_two (h 0) (γ' := ⟨_, hE₁⟩)
    (fun t ht => (hS₁ _ ht).ne' (norm_pullbackCircle Θ c₁ r₁ hr₁ hA₁ t)) fun j => (he₁ j).trans (ha j).symm
  have k₁ := (hγ 1).dist_le_two (h 1) (γ' := ⟨_, hE₂⟩)
    (fun t ht => (hS₂ _ ht).ne' (norm_pullbackCircle Θ c₂ r₂ hr₂ hA₂ t)) fun j => (he₂ j).trans (hb j).symm
  exact (dist_reachable_trans (dist_reachable_trans k₀ (curveGraph3_dist_le_one_and_reachable_of_le_two
    (geomInter_pullbackCircle_le_two Θ c₁ c₂ r₁ r₂ hr₁ hr₂ hne hA₁ hA₂ hE₁ hE₂)
    (geomInter_pullbackCircle_le_two Θ c₂ c₁ r₂ r₁ hr₂ hr₁ hne.symm hA₂ hA₁ hE₂ hE₁)))
    (dist_reachable_symm k₁)).1

/-- Case 3 of the two-arc bound, first step: if both curves leave out `a` and enclose punctures `b`, `c` that are
not joined off both arcs, then both arcs end at `a`. -/
lemma ends_eq_of_not_joined (h : ∀ i, IsPlaneArc (α i).1 (f i) (e i))
    (hdisj : Disjoint (f 0 '' Ioo 0 1) (f 1 '' Ioo 0 1)) {a b c : Fin 3}
    (hJ : ∀ i, JoinedIn (arcSet (f i) (e i))ᶜ (b.val : ℂ) (c.val : ℂ))
    (hN : ∀ i, ¬ JoinedIn (arcSet (f i) (e i))ᶜ (b.val : ℂ) (a.val : ℂ))
    (hU : ¬ JoinedIn (arcSet (f 0) (e 0) ∪ arcSet (f 1) (e 1))ᶜ (b.val : ℂ) (c.val : ℂ)) :
    ∀ i, e i = some (a.val : ℂ) := by
  have hend : ∀ i, e i = none ∨ e i = some (a.val : ℂ) := fun i => by
    rcases (h i).stop with h' | ⟨p, hp⟩
    · exact Or.inl h'
    · refine Or.inr ?_
      by_contra hne
      refine hN i ?_
      have hb := (hJ i).source_mem
      have ha : (a.val : ℂ) ∉ arcSet (f i) (e i) := fun hm => hne ((h i).end_of_mem hm)
      have harc := (h i).arc
      rw [hp] at hb ha harc ⊢
      exact harc.joinedIn_compl hb ha
  have hd : ∀ i i', i ≠ i' → Disjoint (f i '' Ioo 0 1) (f i' '' Ioo 0 1) := fun i i' hii => by
    fin_cases i <;> fin_cases i'
    exacts [absurd rfl hii, hdisj, hdisj.symm, absurd rfl hii]
  have hU' : ∀ i i', i ≠ i' → ¬ JoinedIn (arcSet (f i) (e i) ∪ arcSet (f i') (e i'))ᶜ (b.val : ℂ) (c.val : ℂ) :=
    fun i i' hii => by
      fin_cases i <;> fin_cases i'
      · exact absurd rfl hii
      · exact hU
      · intro h'; rw [union_comm] at h'; exact hU h'
      · exact absurd rfl hii
  have hnone : ∀ i, e i = none → arcSet (f i) (e i) = f i '' Ioo 0 1 := fun i hi => by
    rw [hi]; exact Set.union_eq_left.mpr fun w hw => by simp at hw
  -- one arc ends at `a` and the other one returns to infinity
  have hmix : ∀ i i', i ≠ i' → e i = some (a.val : ℂ) → e i' ≠ none := by
    intro i i' hii hi hi'
    have harc := (h i).arc
    refine hU' i' i hii.symm (joinedIn_union_of_component (hJ i') fun w hw hbw => hN i' ?_)
    rw [hi] at harc hw
    refine hbw.trans (harc.joinedIn_end ?_ hw)
    rw [hnone i' hi', Set.disjoint_left]
    rintro z (hz | hz) hz'
    · exact Set.disjoint_left.mp (hd i i' hii) hz hz'
    · obtain rfl : (a.val : ℂ) = z := Option.some.inj hz
      exact (h i').puncture_notMem a hz'
  by_cases h0 : e 0 = none
  · exfalso
    have h1 : e 1 = none := (hend 1).resolve_right fun h1 => hmix 1 0 (by decide) h1 h0
    have hloop : ∀ i, e i = none := fun i => by fin_cases i; exacts [h0, h1]
    have ha : ∀ i, (a.val : ℂ) ∉ arcSet (f i) (e i) := fun i hm => by
      have := (h i).end_of_mem hm; rw [hloop i] at this; simp at this
    have hcomp : ∀ i i', i ≠ i' → ∀ w ∈ arcSet (f i') (e i'), ¬ JoinedIn (arcSet (f i) (e i))ᶜ (a.val : ℂ) w := by
      intro i i' hii w hw haw
      refine hU' i i' hii (joinedIn_union_of_component (hJ i) fun w' hw' hbw' => hN i ?_)
      rw [hnone i' (hloop i')] at hw hw'
      refine hbw'.trans (((h i').arc.joinedIn_arc ?_ hw' hw).trans haw.symm)
      rw [hnone i (hloop i)]; exact hd i' i hii.symm
    exact false_of_same_component (h 0).arc.isClosed_arcSet (h 1).arc.isClosed_arcSet
      (by rw [hnone 0 h0, hnone 1 h1]; exact hdisj) (ha 0) (ha 1) (fun h' => hN 0 h'.symm)
      (hcomp 0 1 (by decide)) (hcomp 1 0 (by decide))
  · have h0' := (hend 0).resolve_left h0
    have h1' := (hend 1).resolve_left (hmix 0 1 (by decide) h0')
    intro i; fin_cases i; exacts [h0', h1']

/-- The configuration of `Plane.Radial.config` bounds the distance: the common circle about `a` meets a curve
around each of the two sides at most twice. -/
lemma dist_le_ten_of_config {A : Fin 2 → Set ℂ} {a b c : Fin 3} (hba : b ≠ a) (hca : c ≠ a) (hbc : b ≠ c)
    (hclass : ∀ i, ∀ δ : {γ : Circle → PuncturedSphere 3 // IsEssentialCurve γ}, (∀ t, (δ.1 t).1 ∉ A i) →
      (∀ j, curveEncloses δ.1 j ↔ j ≠ a) → (CurveGraph 3).dist (Quot.mk _ (γ i)) (Quot.mk _ δ) ≤ 4 ∧
        (CurveGraph 3).Reachable (Quot.mk _ (γ i)) (Quot.mk _ δ))
    (hC : Radial.Config A (a.val : ℂ) (b.val : ℂ) (c.val : ℂ)) :
    (CurveGraph 3).dist (Quot.mk _ (γ 0)) (Quot.mk _ (γ 1)) ≤ 10 := by
  obtain ⟨Θ, q, ε, r, hr, hq, hsymm⟩ := hC
  have hcases : ∀ {k : Fin 3}, k = a ∨ k = b ∨ k = c := by omega
  have hcirc : ∀ i, ∃ hA : ∀ j : Fin 3, ‖Θ i (j.val : ℂ) - (a.val : ℂ)‖ ≠ r,
      IsEssentialCurve (pullbackCircle (Θ i) (a.val : ℂ) r hr hA) := fun i => by
    obtain ⟨-, -, -, -, -, -, ha, hc, hb⟩ := hq i
    obtain ⟨hA, hE, -⟩ := exists_essential_circle (n := 3) (Θ i) (a.val : ℂ) hr (· ≠ b)
      (fun j hj => by rcases hcases (k := j) with rfl | rfl | rfl; exacts [ha, absurd rfl hj, hc])
      (fun j hj => by rw [not_not] at hj; subst hj; exact hb) ⟨a, c, hca.symm, hba.symm, hbc.symm⟩ ⟨b, not_not.mpr rfl⟩
    exact ⟨hA, hE⟩
  choose hA hE using hcirc
  have key : ∀ i, (CurveGraph 3).dist (Quot.mk _ (γ i)) (Quot.mk _ ⟨_, hE i⟩) ≤ 5 ∧
      (CurveGraph 3).Reachable (Quot.mk _ (γ i)) (Quot.mk _ ⟨_, hE i⟩) := fun i => by
    obtain ⟨hε, hqa, hb, hc, ha, hS, -⟩ := hq i
    obtain ⟨hA', hE', he'⟩ := exists_essential_circle (n := 3) (Θ i) (q i) hε (· ≠ a)
      (fun j hj => by rcases hcases (k := j) with rfl | rfl | rfl; exacts [absurd rfl hj, hb, hc])
      (fun j hj => by rw [not_not] at hj; subst hj; exact ha) ⟨b, c, hbc, hba, hca⟩ ⟨a, not_not.mpr rfl⟩
    refine dist_reachable_trans (b := 1)
      (hclass i ⟨_, hE'⟩ (fun t ht => (hS _ ht).ne' (norm_pullbackCircle (Θ i) (q i) (ε i) hε hA' t)) he') ?_
    exact curveGraph3_dist_le_one_and_reachable_of_le_two
      (geomInter_pullbackCircle_le_two (Θ i) _ _ _ _ hε hr hqa hA' (hA i) hE' (hE i))
      (geomInter_pullbackCircle_le_two (Θ i) _ _ _ _ hr hε hqa.symm (hA i) hA' (hE i) hE')
  have heq : (⟨_, hE 0⟩ : {γ : Circle → PuncturedSphere 3 // IsEssentialCurve γ}) = ⟨_, hE 1⟩ := by
    refine Subtype.ext (funext fun t => Subtype.ext (hsymm _ ?_))
    rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr, Circle.norm_coe, mul_one]
  have k0 := key 0
  rw [heq] at k0
  exact (dist_reachable_trans k0 (dist_reachable_symm (key 1))).1

/-- Case 3 of the two-arc bound, second step: both arcs end at the puncture that both curves leave out. -/
lemma dist_le_ten_of_ends_eq
    (h : ∀ i, IsPlaneArc (α i).1 (f i) (e i)) (hdisj : Disjoint (f 0 '' Ioo 0 1) (f 1 '' Ioo 0 1))
    (hγ : ∀ i, IsSide (α i).1 (arcSet (f i) (e i)) (j₀ i) (γ i).1) {a b c : Fin 3} (hba : b ≠ a) (hca : c ≠ a)
    (hbc : b ≠ c) (ha : ∀ i j, curveEncloses (γ i).1 j ↔ j ≠ a) (he : ∀ i, e i = some (a.val : ℂ)) :
    (CurveGraph 3).dist (Quot.mk _ (γ 0)) (Quot.mk _ (γ 1)) ≤ 10 := by
  obtain rfl : e = fun _ => some (a.val : ℂ) := funext he
  have hcases : ∀ {k : Fin 3}, k = a ∨ k = b ∨ k = c := by omega
  obtain ⟨g, hg, hgj, htri⟩ := fork f (fun i => (h i).arc) hdisj
    (fun i => ((hγ i).joined_iff (ha i) hba c).mpr hca)
  -- a curve around `b` and `c` off a set that contains `a`
  have hcurve : ∀ {S : Set ℂ}, IsClosed S → (a.val : ℂ) ∈ S → JoinedIn Sᶜ (b.val : ℂ) (c.val : ℂ) →
      ∃ δ : {γ : Circle → PuncturedSphere 3 // IsEssentialCurve γ}, (∀ t, (δ.1 t).1 ∉ S) ∧
        ∀ j, curveEncloses δ.1 j ↔ j ≠ a := fun {S} hS haS hj => by
    have hna : ¬ JoinedIn Sᶜ (b.val : ℂ) (a.val : ℂ) := fun h' => h'.target_mem haS
    obtain ⟨δ, hδ, he⟩ := exists_side_curve hS b ⟨c, hbc.symm, hj⟩ ⟨a, hna⟩
    refine ⟨δ, fun t => (hδ t).target_mem, fun j => (he j).trans ?_⟩
    rcases hcases (k := j) with rfl | rfl | rfl
    exacts [iff_of_false hna (not_not.mpr rfl), iff_of_true (JoinedIn.refl hj.source_mem) hba, iff_of_true hj hca]
  have hgcl : ∀ i, IsClosed (arcSet (g i) (some (a.val : ℂ))) := fun i => (hg i).isClosed_arcSet
  -- straightening an arc near its end moves its boundary curve by a bounded distance
  have hclass : ∀ i, ∀ δ : {γ : Circle → PuncturedSphere 3 // IsEssentialCurve γ},
      (∀ t, (δ.1 t).1 ∉ arcSet (g i) (some (a.val : ℂ))) → (∀ j, curveEncloses δ.1 j ↔ j ≠ a) →
      (CurveGraph 3).dist (Quot.mk _ (γ i)) (Quot.mk _ δ) ≤ 4 ∧
        (CurveGraph 3).Reachable (Quot.mk _ (γ i)) (Quot.mk _ δ) := by
    intro i δ hδ hδe
    obtain ⟨κ, hκ, hκe⟩ := hcurve ((h i).arc.isClosed_arcSet.union (hgcl i)) (Or.inl (Or.inr rfl)) (hgj i)
    refine dist_reachable_trans (b := 2)
      ((hγ i).dist_le_two (h i) (fun t ht => hκ t (Or.inl ht)) fun j => (hκe j).trans (ha i j).symm) ?_
    obtain ⟨α', hα'⟩ := exists_essentialArc hba (hg i) (fun j hj => by
      rcases hcases (k := j) with rfl | rfl | rfl
      exacts [(hg i).stop.2 hj, (hgj i).source_mem (Or.inr (Or.inl hj)), (hgj i).target_mem (Or.inr (Or.inl hj))])
    have hbg : (b.val : ℂ) ∉ arcSet (g i) (some (a.val : ℂ)) := fun h' => (hgj i).source_mem (Or.inr h')
    have hcg : (c.val : ℂ) ∉ arcSet (g i) (some (a.val : ℂ)) := fun h' => (hgj i).target_mem (Or.inr h')
    have hside : IsSide α'.1 (arcSet (g i) (some (a.val : ℂ))) b κ.1 := by
      refine ⟨Set.disjoint_left.mpr ?_, hbg, fun j => (hκe j).trans ?_⟩
      · rintro _ ⟨t, rfl⟩ ⟨s, hs⟩; exact hκ s (Or.inr (by rw [hs]; exact hα'.mem t))
      · rcases hcases (k := j) with rfl | rfl | rfl
        exacts [iff_of_false (not_not.mpr rfl) fun h' => h'.target_mem (Or.inr rfl),
          iff_of_true hba (JoinedIn.refl hbg), iff_of_true hca ((hg i).joinedIn_compl hbg hcg)]
    exact hside.dist_le_two hα' hδ fun j => (hδe j).trans (hκe j).symm
  rcases htri with hj | hC | hC
  · obtain ⟨κ, hκ, hκe⟩ := hcurve ((hgcl 0).union (hgcl 1)) (Or.inl (Or.inr rfl)) hj
    exact (dist_reachable_trans (hclass 0 κ (fun t ht => hκ t (Or.inl ht)) hκe)
      (dist_reachable_symm (hclass 1 κ (fun t ht => hκ t (Or.inr ht)) hκe))).1.trans (by norm_num)
  · exact dist_le_ten_of_config hba hca hbc hclass hC
  · exact dist_le_ten_of_config hca hba hbc.symm hclass hC

end three

/-- For `n ≥ 3` every two curves in `arcBoundaryCurves v` and
`arcBoundaryCurves v'` of adjacent arcs `v ~ v'` lie at distance `≤ 10` in `CurveGraph n`. -/
lemma arcBoundaryCurves_adj_dist_le_ten {n : ℕ} (hn : 3 ≤ n) {v v' : Arc n} (hadj : (ArcGraph n).Adj v v') :
    ∀ c₁ ∈ arcBoundaryCurves v, ∀ c₂ ∈ arcBoundaryCurves v', (CurveGraph n).dist c₁ c₂ ≤ 10 := by
  obtain ⟨-, α₁, α₂, rfl, rfl, hd⟩ := hadj
  intro c₁ hc₁ c₂ hc₂
  obtain ⟨f₁, e₁, h₁⟩ := α₁.2.exists_isPlaneArc
  obtain ⟨f₂, e₂, h₂⟩ := α₂.2.exists_isPlaneArc
  obtain ⟨γ₁, j₁, rfl, hγ₁⟩ := exists_isSide_of_mem h₁ hc₁
  obtain ⟨γ₂, j₂, rfl, hγ₂⟩ := exists_isSide_of_mem h₂ hc₂
  have h : ∀ i, IsPlaneArc ((![α₁, α₂] : Fin 2 → _) i).1 ((![f₁, f₂] : Fin 2 → _) i) ((![e₁, e₂] : Fin 2 → _) i) :=
    fun i => by fin_cases i; exacts [h₁, h₂]
  have hγ : ∀ i, IsSide ((![α₁, α₂] : Fin 2 → _) i).1
      (arcSet ((![f₁, f₂] : Fin 2 → _) i) ((![e₁, e₂] : Fin 2 → _) i)) ((![j₁, j₂] : Fin 2 → _) i)
      ((![γ₁, γ₂] : Fin 2 → _) i).1 := fun i => by fin_cases i; exacts [hγ₁, hγ₂]
  have hdisj : Disjoint (f₁ '' Ioo 0 1) (f₂ '' Ioo 0 1) := by
    rw [h₁.image_eq, h₂.image_eq, Set.disjoint_left]
    rintro _ ⟨t, rfl⟩ ⟨s, hs⟩
    exact Set.disjoint_left.mp hd ⟨t, rfl⟩ ⟨s, Subtype.ext hs⟩
  by_cases hU : ∃ x y : Fin n, x ≠ y ∧ JoinedIn (arcSet f₁ e₁ ∪ arcSet f₂ e₂)ᶜ (x.val : ℂ) (y.val : ℂ)
  · obtain ⟨x, y, hxy, hU⟩ := hU
    exact (dist_le_six_of_joined hn h hγ hxy hU).trans (by norm_num)
  push Not at hU
  obtain rfl := eq_three_of_not_joined hn h hdisj hU
  obtain ⟨a, ha⟩ := exists_left_out γ₁
  obtain ⟨a', ha'⟩ := exists_left_out γ₂
  by_cases haa : a = a'
  · subst haa
    obtain ⟨b, c, hba, hca, hbc⟩ := exists_other_two a
    have hall : ∀ i j, curveEncloses ((![γ₁, γ₂] : Fin 2 → _) i).1 j ↔ j ≠ a := fun i => by
      fin_cases i; exacts [ha, ha']
    exact dist_le_ten_of_ends_eq h hdisj hγ hba hca hbc hall
      (ends_eq_of_not_joined h hdisj (fun i => ((hγ i).joined_iff (hall i) hba c).mpr hca)
        (fun i h' => ((hγ i).joined_iff (hall i) hba a).mp h' rfl) (hU b c hbc))
  · exact (dist_le_five_of_ne h hdisj hγ hU haa ha ha').trans (by norm_num)

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid
