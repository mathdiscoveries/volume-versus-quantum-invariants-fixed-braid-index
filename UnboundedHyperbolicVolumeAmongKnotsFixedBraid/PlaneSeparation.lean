/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Complex.BranchLogRoot
public import Mathlib.Analysis.Complex.Tietze
public import Mathlib.Analysis.Convex.Contractible
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.Connected.LocallyPathConnected
public import Mathlib.Topology.Order.ExtendFrom
public import Mathlib.Topology.Order.IntermediateValue

/-!
# How simple arcs from infinity separate the plane

An arc is an injective continuous map `(0, 1) → ℂ` that tends to `∞` at `0`, and at `1` to `∞` or to a finite point
outside its image.
1. Points in different bounded components of the complement of a compact set give independent obstructions to
   continuous logarithms (`exponent_eq_zero`).
2. Take two arcs with disjoint images, no finite end of either lying on the image of the other. Remove the images and
   the finite ends from the plane, and choose finitely many of the remaining points, no two of which can be joined
   there. Their number plus the number of distinct finite ends is at most `3` (`card_add_ends_le`). For one arc the
   bound is `2` (`card_add_end_le`).
3. Consequences used for Lemma 2.9: which punctures lie on the same side of an arc or of two disjoint arcs.
-/

@[expose] public section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid.Plane

open Set Filter Topology Complex

/-- Winding number step of the count: the power `w ↦ w ^ m` of a circle has a logarithm that extends over
the plane only for `m = 0`. -/
lemma eq_zero_of_log_on_circle (m : ℤ) (x : ℂ) (R : ℝ) (hR : 0 < R) (g : ℂ → ℂ) (hg : Continuous g)
    (h : ∀ θ : ℝ, exp (g (x + R * exp (θ * I))) = ((R : ℂ) * exp (θ * I)) ^ m) : m = 0 := by
  by_contra hm
  let φ : ℝ → ℝ := fun θ => (g (x + R * exp (θ * I))).im - m * θ
  have hφ : Continuous φ := by fun_prop
  have hval : ∀ θ, ∃ k : ℤ, φ θ = 2 * Real.pi * k := by
    intro θ
    have h1 : exp (g (x + R * exp (θ * I))) = exp (m * (Real.log R + θ * I)) := by
      rw [h θ, exp_int_mul, exp_add, ← ofReal_exp, Real.exp_log hR]
    obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.mp h1
    refine ⟨k, ?_⟩
    have := congrArg Complex.im hk
    simp at this
    simp only [φ]; rw [this]; ring
  have h2 : φ (2 * Real.pi) = φ 0 - 2 * Real.pi * m := by
    simp only [φ]
    have : exp (((2 * Real.pi : ℝ) : ℂ) * I) = exp (((0 : ℝ) : ℂ) * I) := by
      push_cast; rw [exp_two_pi_mul_I]; simp
    rw [this]; ring
  have hpi := Real.pi_pos
  obtain ⟨k0, hk0⟩ := hval 0
  -- a value halfway between two consecutive multiples of `2π`
  have key : ∃ θ, φ θ = 2 * Real.pi * k0 + Real.pi ∨ φ θ = 2 * Real.pi * k0 - Real.pi := by
    rcases lt_or_gt_of_ne hm with hneg | hpos
    · have hm1 : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
      obtain ⟨θ, hθ⟩ := mem_range_of_exists_le_of_exists_ge hφ (c := 2 * Real.pi * k0 + Real.pi)
        ⟨0, by rw [hk0]; linarith⟩ ⟨2 * Real.pi, by rw [h2, hk0]; nlinarith⟩
      exact ⟨θ, Or.inl hθ⟩
    · have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hpos
      obtain ⟨θ, hθ⟩ := mem_range_of_exists_le_of_exists_ge hφ (c := 2 * Real.pi * k0 - Real.pi)
        ⟨2 * Real.pi, by rw [h2, hk0]; nlinarith⟩ ⟨0, by rw [hk0]; linarith⟩
      exact ⟨θ, Or.inr hθ⟩
  obtain ⟨θ, hθ⟩ := key
  obtain ⟨k, hk⟩ := hval θ
  rcases hθ with hθ | hθ <;> rw [hk] at hθ
  · have : (2 * (k - k0) : ℝ) = 1 := by
      have : Real.pi * (2 * (k - k0)) = Real.pi * 1 := by linarith
      exact mul_left_cancel₀ hpi.ne' this
    have : 2 * (k - k0) = 1 := by exact_mod_cast this
    omega
  · have : (2 * (k0 - k) : ℝ) = 1 := by
      have : Real.pi * (2 * (k0 - k)) = Real.pi * 1 := by linarith
      exact mul_left_cancel₀ hpi.ne' this
    have : 2 * (k0 - k) = 1 := by exact_mod_cast this
    omega

/-- Lets a function defined on a closed set be glued across a component of the complement; also used in
`false_of_same_component`. -/
lemma frontier_pathComponentIn_subset {K : Set ℂ} (hK : IsClosed K) (x : ℂ) :
    frontier (pathComponentIn Kᶜ x) ⊆ K := by
  intro z hz
  by_contra hzK
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hK.isOpen_compl z hzK
  have hop : IsOpen (pathComponentIn Kᶜ x) := hK.isOpen_compl.pathComponentIn x
  obtain ⟨y, hy, hyz⟩ := Metric.mem_closure_iff.mp hz.1 ε hε
  have hjoin : JoinedIn Kᶜ y z :=
    (((convex_ball z ε).isPathConnected ⟨z, Metric.mem_ball_self hε⟩).joinedIn y
      (by rw [Metric.mem_ball, dist_comm]; exact hyz) z (Metric.mem_ball_self hε)).mono hb
  have : z ∈ pathComponentIn Kᶜ x := JoinedIn.trans hy hjoin
  rw [hop.frontier_eq] at hz
  exact hz.2 this

/-- Eilenberg's criterion, the topological input of the count: a product of powers of `z - x i`, with the
points `x i` in different bounded components of `Kᶜ`, has a continuous logarithm on `K` only if all
exponents vanish. -/
theorem exponent_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Set ℂ} (hK : IsCompact K)
    (x : ι → ℂ) (hx : ∀ i, x i ∉ K)
    (hb : ∀ i, Bornology.IsBounded (pathComponentIn Kᶜ (x i)))
    (hsep : ∀ i j, i ≠ j → ¬ JoinedIn Kᶜ (x i) (x j))
    (m : ι → ℤ) (g : ℂ → ℂ) (hg : ContinuousOn g K)
    (hgm : ∀ z ∈ K, exp (g z) = ∏ i, (z - x i) ^ m i) (a : ι) : m a = 0 := by
  classical
  let U := pathComponentIn Kᶜ (x a)
  have hUo : IsOpen U := hK.isClosed.isOpen_compl.pathComponentIn _
  have hxU : x a ∈ U := mem_pathComponentIn_self (hx a)
  obtain ⟨G, hG⟩ := ContinuousMap.exists_restrict_eq hK.isClosed
    (⟨K.domRestrict g, continuousOn_iff_continuous_domRestrict.mp hg⟩ : C(K, ℂ))
  have hGK : ∀ z ∈ K, G z = g z := fun z hz => congrArg (fun f : C(K, ℂ) => f ⟨z, hz⟩) hG
  have hfr : frontier U ⊆ K := frontier_pathComponentIn_subset hK.isClosed _
  have hclU : ∀ z ∈ closure U, z ∈ U ∨ z ∈ K := fun z hz => by
    by_cases h : z ∈ U
    · exact Or.inl h
    · exact Or.inr (hfr (by rw [hUo.frontier_eq]; exact ⟨hz, h⟩))
  have hne : ∀ z ∈ closure U, ∀ i ∈ Finset.univ.erase a, z - x i ≠ 0 := fun z hz i hi h0 => by
    have hzi : z = x i := sub_eq_zero.mp h0
    have hia : i ≠ a := (Finset.mem_erase.mp hi).1
    rcases hclU z hz with h | h
    · exact hsep a i hia.symm (hzi ▸ h)
    · exact hx i (hzi ▸ h)
  let p : ℂ → ℂ := fun z => exp (G z) * ∏ i ∈ Finset.univ.erase a, (z - x i) ^ (-m i)
  let q : ℂ → ℂ := fun z => (z - x a) ^ m a
  have hUc : closure Uᶜ = Uᶜ := hUo.isClosed_compl.closure_eq
  have hrc : Continuous (U.piecewise p q) := by
    refine continuous_piecewise (fun z hz => ?_) ?_ ?_
    · have hzK := hfr hz
      have hprod : ∏ i, (z - x i) ^ m i = (z - x a) ^ m a * ∏ i ∈ Finset.univ.erase a, (z - x i) ^ m i :=
        (Finset.mul_prod_erase _ _ (Finset.mem_univ a)).symm
      simp only [p, q]
      rw [hGK z hzK, hgm z hzK, hprod, mul_assoc, ← Finset.prod_mul_distrib,
        Finset.prod_eq_one, mul_one]
      intro i hi
      rw [← zpow_add₀ (hne z hz.1 i hi)]; simp
    · refine (continuous_exp.comp G.continuous).continuousOn.mul (continuousOn_finsetProd _ fun i hi => ?_)
      exact (continuous_id.sub continuous_const).continuousOn.zpow₀ _ fun z hz => Or.inl (hne z hz i hi)
    · rw [hUc]
      exact (continuous_id.sub continuous_const).continuousOn.zpow₀ _
        fun z hz => Or.inl (sub_ne_zero.mpr fun h => hz (by rw [show z = x a from h]; exact hxU))
  have hr0 : ∀ z, U.piecewise p q z ≠ 0 := fun z => by
    by_cases h : z ∈ U
    · rw [Set.piecewise_eq_of_mem _ _ _ h]
      exact mul_ne_zero (exp_ne_zero _) (Finset.prod_ne_zero_iff.mpr fun i hi =>
        zpow_ne_zero _ (hne z (subset_closure h) i hi))
    · rw [Set.piecewise_eq_of_notMem _ _ _ h]
      exact zpow_ne_zero _ (sub_ne_zero.mpr fun e => h (by rw [show z = x a from e]; exact hxU))
  obtain ⟨l, hl, hle⟩ := exists_continuousOn_eqOn_exp_comp (X := ℂ) (U := Set.univ)
    (by
      have : ContractibleSpace (Set.univ : Set ℂ) := convex_univ.contractibleSpace ⟨0, trivial⟩
      exact inferInstanceAs (SimplyConnectedSpace (Set.univ : Set ℂ))) isOpen_univ hrc.continuousOn (by rintro ⟨z, -, hz⟩; exact hr0 z hz)
  obtain ⟨M, hM⟩ := (hb a).subset_closedBall (x a)
  refine eq_zero_of_log_on_circle (m a) (x a) (max M 0 + 1) (by positivity) l
    (continuousOn_univ.mp hl) fun θ => ?_
  have hout : x a + ((max M 0 + 1 : ℝ) : ℂ) * exp (θ * I) ∉ U := fun h => by
    have := hM h
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_exp_ofReal_mul_I,
      mul_one, norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)] at this
    linarith [le_max_left M 0]
  have h1 := hle (Set.mem_univ (x a + ((max M 0 + 1 : ℝ) : ℂ) * exp (θ * I)))
  simp only [Function.comp_apply] at h1
  rw [h1, Set.piecewise_eq_of_notMem _ _ _ hout]
  simp [q]

/-- Glues the logarithms along the two paths to one on their union, as `exponent_eq_zero` needs. -/
lemma exists_log_of_lifts (β : Fin 2 → ℝ → ℂ) (hβ : ∀ j, ContinuousOn (β j) (Icc 0 1))
    (ℓ : Fin 2 → ℝ → ℂ) (hℓ : ∀ j, ContinuousOn (ℓ j) (Icc 0 1))
    (hc : ∀ j j', ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, β j s = β j' t → ℓ j s = ℓ j' t) :
    ∃ g : ℂ → ℂ, ContinuousOn g (⋃ j, β j '' Icc 0 1) ∧ ∀ j, ∀ s ∈ Icc (0:ℝ) 1, g (β j s) = ℓ j s := by
  classical
  let K : Set ℂ := ⋃ j, β j '' Icc 0 1
  let q : Fin 2 × Icc (0:ℝ) 1 → K := fun p => ⟨β p.1 p.2.1, mem_iUnion.mpr ⟨p.1, p.2.1, p.2.2, rfl⟩⟩
  have hqc : Continuous q := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_prod_of_discrete_left]
    exact fun j => (hβ j).domRestrict
  have hqs : Function.Surjective q := by
    rintro ⟨z, hz⟩
    obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.mp hz
    exact ⟨(j, ⟨s, hs⟩), rfl⟩
  have hq : IsQuotientMap q := hqc.isClosedMap.isQuotientMap hqc hqs
  let f : C(Fin 2 × Icc (0:ℝ) 1, ℂ) := ⟨fun p => ℓ p.1 p.2.1, by
    rw [continuous_prod_of_discrete_left]; exact fun j => (hℓ j).domRestrict⟩
  have hfac : ∀ a b, q a = q b → f a = f b := fun a b h =>
    hc _ _ _ a.2.2 _ b.2.2 (congrArg Subtype.val h)
  let φ : K → ℂ := fun z => f (Function.surjInv hqs z)
  have hφq : φ ∘ q = f := funext fun p => hfac _ _ (Function.surjInv_eq hqs _)
  have hφ : Continuous φ := hq.continuous_iff.mpr (by rw [hφq]; exact f.continuous)
  refine ⟨fun z => if h : z ∈ K then φ ⟨z, h⟩ else 0, ?_, fun j s hs => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    convert hφ using 1
    funext z
    exact dite_eq_left z.2
  · have hz : β j s ∈ K := mem_iUnion.mpr ⟨j, s, hs, rfl⟩
    simp only [dite_eq_left hz]
    exact congrFun hφq (j, ⟨s, hs⟩)

/-- The count in linear-algebra form: `r` integers per point that decide whether the logarithms glue leave
room for at most `r` bounded components. -/
theorem card_le_of_invariants {ι : Type*} [Fintype ι] {r : ℕ} (β : Fin 2 → ℝ → ℂ)
    (hβ : ∀ j, ContinuousOn (β j) (Icc 0 1))
    (x : ι → ℂ) (hx : ∀ i, x i ∉ ⋃ j, β j '' Icc 0 1)
    (hb : ∀ i, Bornology.IsBounded (pathComponentIn (⋃ j, β j '' Icc 0 1)ᶜ (x i)))
    (hsep : ∀ i i', i ≠ i' → ¬ JoinedIn (⋃ j, β j '' Icc 0 1)ᶜ (x i) (x i'))
    (ℓ : ι → Fin 2 → ℝ → ℂ) (hℓ : ∀ i j, ContinuousOn (ℓ i j) (Icc 0 1))
    (hexp : ∀ i j, ∀ s ∈ Icc (0:ℝ) 1, exp (ℓ i j s) = β j s - x i)
    (d : ι → Fin r → ℤ)
    (hd : ∀ m : ι → ℤ, ∑ i, m i • d i = 0 → ∀ j j', ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1,
      β j s = β j' t → ∑ i, (m i : ℂ) * ℓ i j s = ∑ i, (m i : ℂ) * ℓ i j' t) :
    Fintype.card ι ≤ r := by
  classical
  by_contra hlt
  have hli : ¬ LinearIndependent ℤ d := fun h => hlt (by
    simpa using h.fintype_card_le_finrank)
  obtain ⟨m, hm, a, ha⟩ := Fintype.not_linearIndependent_iff.mp hli
  obtain ⟨g, hg, hgl⟩ := exists_log_of_lifts β hβ (fun j s => ∑ i, (m i : ℂ) * ℓ i j s)
    (fun j => continuousOn_finsetSum _ fun i _ => continuousOn_const.mul (hℓ i j)) (hd m hm)
  have hK : IsCompact (⋃ j, β j '' Icc 0 1) := isCompact_iUnion fun j => isCompact_Icc.image_of_continuousOn (hβ j)
  refine ha (exponent_eq_zero hK x hx hb hsep m g hg ?_ a)
  intro z hz
  obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.mp hz
  rw [hgl j s hs, exp_sum]
  exact Finset.prod_congr rfl fun i _ => by rw [exp_int_mul, hexp i j s hs]

/-- Logarithm along a path, the building block of the lifts in the count. -/
lemma exists_lift (γ : ℝ → ℂ) (hγ : ContinuousOn γ (Icc 0 1)) (h0 : ∀ s ∈ Icc (0:ℝ) 1, γ s ≠ 0) :
    ∃ L : ℝ → ℂ, ContinuousOn L (Icc 0 1) ∧ ∀ s ∈ Icc (0:ℝ) 1, exp (L s) = γ s := by
  have hc : Continuous (IccExtend (zero_le_one' ℝ) ((Icc (0:ℝ) 1).domRestrict γ)) :=
    (continuousOn_iff_continuous_domRestrict.mp hγ).Icc_extend'
  obtain ⟨L, hL, he⟩ := exists_continuousOn_eqOn_exp_comp (X := ℝ) (U := Set.univ)
    (by
      have : ContractibleSpace (Set.univ : Set ℝ) := convex_univ.contractibleSpace ⟨0, trivial⟩
      exact inferInstanceAs (SimplyConnectedSpace (Set.univ : Set ℝ))) isOpen_univ hc.continuousOn
    (by
      rintro ⟨t, -, ht⟩
      exact h0 _ (projIcc (0:ℝ) 1 zero_le_one t).2 ht)
  refine ⟨L, hL.mono (subset_univ _), fun s hs => ?_⟩
  have := he (mem_univ s)
  simp only [Function.comp_apply] at this
  rw [this, IccExtend_of_mem _ _ hs]; rfl

/-- For two paths from `0` that are injective on `(0, 1)`, with disjoint interiors that contain no end of either
path, compatibility of `T` has to be checked only at the ends. -/
lemma compat_of_ends (β : Fin 2 → ℝ → ℂ) (h0 : ∀ j, β j 0 = 0)
    (hinj : ∀ j j', ∀ s ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1, β j s = β j' t → j = j' ∧ s = t)
    (hne : ∀ j, ∀ s ∈ Ioo (0:ℝ) 1, β j s ≠ 0)
    (hend : ∀ j j', ∀ s ∈ Ioo (0:ℝ) 1, β j s ≠ β j' 1)
    (T : Fin 2 → ℝ → ℂ) (hT0 : ∀ j j', T j 0 = T j' 0) (hT1 : ∀ j, β j 1 = 0 → T j 1 = T j 0)
    (hT2 : ∀ j j', β j 1 ≠ 0 → β j 1 = β j' 1 → T j 1 = T j' 1) :
    ∀ j j', ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, β j s = β j' t → T j s = T j' t := by
  have hcase : ∀ s ∈ Icc (0:ℝ) 1, s = 0 ∨ s = 1 ∨ s ∈ Ioo (0:ℝ) 1 := fun s hs => by
    rcases hs.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    · rcases hs.2.eq_or_lt with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨h, h'⟩)
  intro j j' s hs t ht h
  rcases hcase s hs with rfl | rfl | hs' <;> rcases hcase t ht with rfl | rfl | ht'
  · exact hT0 j j'
  · rw [h0] at h; rw [hT1 j' h.symm]; exact hT0 j j'
  · rw [h0] at h; exact absurd h.symm (hne j' t ht')
  · rw [h0] at h; rw [hT1 j h]; exact hT0 j j'
  · by_cases hz : β j 1 = 0
    · rw [hT1 j hz, hT1 j' (h ▸ hz)]; exact hT0 j j'
    · exact hT2 j j' hz h
  · exact absurd h.symm (hend j' j t ht')
  · rw [h0] at h; exact absurd h (hne j s hs')
  · exact absurd h (hend j j' s hs')
  · obtain ⟨rfl, rfl⟩ := hinj j j' s hs' t ht' h; rfl

/-- The count for two paths from `0`, after inversion at a point off the arcs has made the arcs compact. -/
theorem count_bounded {ι : Type*} [Fintype ι] (β : Fin 2 → ℝ → ℂ)
    (hβ : ∀ j, ContinuousOn (β j) (Icc 0 1)) (h0 : ∀ j, β j 0 = 0)
    (hinj : ∀ j j', ∀ s ∈ Ioo (0:ℝ) 1, ∀ t ∈ Ioo (0:ℝ) 1, β j s = β j' t → j = j' ∧ s = t)
    (hne : ∀ j, ∀ s ∈ Ioo (0:ℝ) 1, β j s ≠ 0)
    (hend : ∀ j j', ∀ s ∈ Ioo (0:ℝ) 1, β j s ≠ β j' 1)
    (x : ι → ℂ) (hx : ∀ i, x i ∉ ⋃ j, β j '' Icc 0 1)
    (hb : ∀ i, Bornology.IsBounded (pathComponentIn (⋃ j, β j '' Icc 0 1)ᶜ (x i)))
    (hsep : ∀ i i', i ≠ i' → ¬ JoinedIn (⋃ j, β j '' Icc 0 1)ᶜ (x i) (x i')) :
    Fintype.card ι ≤ 2 ∧ (∀ j, β j 1 ≠ 0 → Fintype.card ι ≤ 1) ∧
      (β 0 1 ≠ 0 → β 1 1 ≠ 0 → β 0 1 ≠ β 1 1 → Fintype.card ι = 0) := by
  classical
  have hmem : ∀ j, ∀ s ∈ Icc (0:ℝ) 1, β j s ∈ ⋃ j, β j '' Icc 0 1 := fun j s hs =>
    mem_iUnion.mpr ⟨j, s, hs, rfl⟩
  have hz : ∀ i j, ∀ s ∈ Icc (0:ℝ) 1, β j s - x i ≠ 0 := fun i j s hs h =>
    hx i (by rw [← sub_eq_zero.mp h]; exact hmem j s hs)
  choose L hLc hLe using fun i j => exists_lift (fun s => β j s - x i)
    ((hβ j).sub continuousOn_const) (hz i j)
  let ℓ : ι → Fin 2 → ℝ → ℂ := fun i j s => L i j s - L i j 0 + L i 0 0
  have h0I : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hℓc : ∀ i j, ContinuousOn (ℓ i j) (Icc 0 1) := fun i j =>
    ((hLc i j).sub continuousOn_const).add continuousOn_const
  have hℓe : ∀ i j, ∀ s ∈ Icc (0:ℝ) 1, exp (ℓ i j s) = β j s - x i := fun i j s hs => by
    simp only [ℓ]
    rw [exp_add, exp_sub, hLe i j s hs, hLe i j 0 h0I, hLe i 0 0 h0I, h0, h0]
    have := hz i j 0 h0I
    rw [h0] at this
    field_simp
  have hℓ0 : ∀ i j j', ℓ i j 0 = ℓ i j' 0 := fun i j j' => by simp [ℓ]
  have hint : ∀ i j s j' t, s ∈ Icc (0:ℝ) 1 → t ∈ Icc (0:ℝ) 1 → β j s = β j' t →
      ∃ n : ℤ, ℓ i j s = ℓ i j' t + n * (2 * Real.pi * I) := fun i j s j' t hs ht h =>
    exp_eq_exp_iff_exists_int.mp (by rw [hℓe i j s hs, hℓe i j' t ht, h])
  -- the combination of lifts and the numbers attached to it
  have hcombo : ∀ (m : ι → ℤ) (n : ι → ℤ) (j s j' t), ∑ i, m i * n i = 0 →
      (∀ i, ℓ i j s = ℓ i j' t + n i * (2 * Real.pi * I)) →
      ∑ i, (m i : ℂ) * ℓ i j s = ∑ i, (m i : ℂ) * ℓ i j' t := by
    intro m n j s j' t hsum hn
    have h2 : (∑ i, (m i : ℂ) * n i) = 0 := by exact_mod_cast hsum
    calc ∑ i, (m i : ℂ) * ℓ i j s = ∑ i, ((m i : ℂ) * ℓ i j' t + (m i * n i) * (2 * Real.pi * I)) :=
          Finset.sum_congr rfl fun i _ => by rw [hn i]; ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, h2, zero_mul, add_zero]
  -- an integer vector for each point
  let N1 : ι → Fin 2 → ℤ := fun i j => if h : β j 1 = 0 then
    (hint i j 1 j 0 h1I h0I (by rw [h, h0])).choose else 0
  have hN1 : ∀ i j, β j 1 = 0 → ℓ i j 1 = ℓ i j 0 + N1 i j * (2 * Real.pi * I) := fun i j h => by
    simp only [N1, dite_eq_left h]
    exact (hint i j 1 j 0 h1I h0I (by rw [h, h0])).choose_spec
  let N2 : ι → ℤ := fun i => if h : β 0 1 = β 1 1 then (hint i 0 1 1 1 h1I h1I h).choose else 0
  have hN2 : ∀ i, β 0 1 = β 1 1 → ℓ i 0 1 = ℓ i 1 1 + N2 i * (2 * Real.pi * I) := fun i h => by
    simp only [N2, dite_eq_left h]
    exact (hint i 0 1 1 1 h1I h1I h).choose_spec
  have hsum0 : ∀ (m : ι → ℤ) j j', ∑ i, (m i : ℂ) * ℓ i j 0 = ∑ i, (m i : ℂ) * ℓ i j' 0 :=
    fun m j j' => Finset.sum_congr rfl fun i _ => by rw [hℓ0 i j j']
  have hmain : ∀ (r : ℕ) (d : ι → Fin r → ℤ),
      (∀ m : ι → ℤ, ∑ i, m i • d i = 0 → (∀ j, β j 1 = 0 → ∑ i, m i * N1 i j = 0) ∧
        (β 0 1 ≠ 0 → β 0 1 = β 1 1 → ∑ i, m i * N2 i = 0)) → Fintype.card ι ≤ r := by
    intro r d hd
    refine card_le_of_invariants β hβ x hx hb hsep ℓ hℓc hℓe d fun m hm => ?_
    refine compat_of_ends β h0 hinj hne hend (fun j s => ∑ i, (m i : ℂ) * ℓ i j s) (hsum0 m)
      (fun j hj => hcombo m (fun i => N1 i j) j 1 j 0 ((hd m hm).1 j hj) fun i => hN1 i j hj) ?_
    have key : β 0 1 ≠ 0 → β 0 1 = β 1 1 →
        ∑ i, (m i : ℂ) * ℓ i 0 1 = ∑ i, (m i : ℂ) * ℓ i 1 1 := fun hz he =>
      hcombo m N2 0 1 1 1 ((hd m hm).2 hz he) fun i => hN2 i he
    intro j j' hz he
    fin_cases j <;> fin_cases j'
    · rfl
    · exact key hz he
    · exact (key (by simpa using he ▸ hz) he.symm).symm
    · rfl
  have hcoord : ∀ {r : ℕ} (d : ι → Fin r → ℤ) (m : ι → ℤ), ∑ i, m i • d i = 0 → ∀ a,
      ∑ i, m i * d i a = 0 := fun d m h a => by simpa using congrFun h a
  refine ⟨?_, fun j hj => ?_, fun h0' h1' hne' => ?_⟩
  · by_cases hz0 : β 0 1 = 0
    · refine hmain 2 N1 fun m hm => ⟨fun j _ => hcoord N1 m hm j, fun h => absurd hz0 h⟩
    · refine hmain 2 (fun i a => if a = 0 then N2 i else N1 i 1) fun m hm => ⟨fun j hj => ?_, fun _ _ => ?_⟩
      · fin_cases j
        · exact absurd hj hz0
        · simpa using hcoord _ m hm 1
      · simpa using hcoord _ m hm 0
  · fin_cases j
    · by_cases hz1 : β 1 1 = 0
      · refine hmain 1 (fun i _ => N1 i 1) fun m hm => ⟨fun j hj' => ?_, fun _ he => ?_⟩
        · fin_cases j
          · exact absurd hj' hj
          · exact hcoord _ m hm 0
        · exact absurd (he.trans hz1) hj
      · refine hmain 1 (fun i _ => N2 i) fun m hm => ⟨fun j hj' => ?_, fun _ _ => hcoord _ m hm 0⟩
        fin_cases j
        · exact absurd hj' hj
        · exact absurd hj' hz1
    · by_cases hz0 : β 0 1 = 0
      · refine hmain 1 (fun i _ => N1 i 0) fun m hm => ⟨fun j hj' => ?_, fun h _ => absurd hz0 h⟩
        fin_cases j
        · exact hcoord _ m hm 0
        · exact absurd hj' hj
      · refine hmain 1 (fun i _ => N2 i) fun m hm => ⟨fun j hj' => ?_, fun _ _ => hcoord _ m hm 0⟩
        fin_cases j
        · exact absurd hj' hz0
        · exact absurd hj' hj
  · refine Nat.le_zero.mp (hmain 0 (fun _ a => a.elim0) fun m _ => ⟨fun j hj' => ?_, fun _ he => absurd he hne'⟩)
    fin_cases j
    · exact absurd hj' h0'
    · exact absurd hj' h1'

/-- The end of `f` at `1`: `none` is the point `∞`, and `some a` is a finite point `a` that is not on the
open arc. -/
def EndsAt (f : ℝ → ℂ) : Option ℂ → Prop
  | none => Tendsto (fun t => ‖f t‖) (𝓝[<] 1) atTop
  | some a => Tendsto f (𝓝[<] 1) (𝓝 a) ∧ a ∉ f '' Ioo 0 1

/-- `f` restricted to `(0, 1)` is a simple arc in `ℂ` from `∞` to the end `e`. -/
structure IsArcFromInfinity (f : ℝ → ℂ) (e : Option ℂ) : Prop where
  cont : ContinuousOn f (Ioo 0 1)
  inj : InjOn f (Ioo 0 1)
  start : Tendsto (fun t => ‖f t‖) (𝓝[>] 0) atTop
  stop : EndsAt f e

/-- The points of an arc, together with its end when this is finite. -/
def arcSet (f : ℝ → ℂ) (e : Option ℂ) : Set ℂ := f '' Ioo 0 1 ∪ {z | e = some z}

/-- Inversion at `b` sends an end at `∞` to `0`. -/
lemma tendsto_inv_sub_of_norm {f : ℝ → ℂ} {l : Filter ℝ} (h : Tendsto (fun t => ‖f t‖) l atTop) (b : ℂ) :
    Tendsto (fun t => (f t - b)⁻¹) l (𝓝 0) := by
  refine tendsto_inv₀_cobounded.comp ?_
  rw [← tendsto_norm_atTop_iff_cobounded]
  refine tendsto_atTop_mono (fun t => norm_sub_norm_le (f t) b) ?_
  exact tendsto_atTop_add_const_right _ (-‖b‖) h

/-- Inversion at a point off the arc turns it into a path on `[0, 1]` that starts at `0`, which makes it
compact. -/
lemma IsArcFromInfinity.exists_inverted {f : ℝ → ℂ} {e : Option ℂ} (h : IsArcFromInfinity f e) {b : ℂ}
    (hb : b ∉ arcSet f e) : ∃ β : ℝ → ℂ, ContinuousOn β (Icc 0 1) ∧ β 0 = 0 ∧
      (∀ s ∈ Ioo (0:ℝ) 1, β s = (f s - b)⁻¹) ∧ β 1 = e.elim 0 fun a => (a - b)⁻¹ := by
  let g : ℝ → ℂ := fun t => (f t - b)⁻¹
  have hne : ∀ s ∈ Ioo (0:ℝ) 1, f s - b ≠ 0 := fun s hs h0 =>
    hb (Or.inl ⟨s, hs, sub_eq_zero.mp h0⟩)
  have hg : ContinuousOn g (Ioo 0 1) := (h.cont.sub continuousOn_const).inv₀ hne
  have h0 : Tendsto g (𝓝[>] 0) (𝓝 0) := tendsto_inv_sub_of_norm h.start b
  have h1 : Tendsto g (𝓝[<] 1) (𝓝 (e.elim 0 fun a => (a - b)⁻¹)) := by
    have hs := h.stop
    cases e with
    | none => exact tendsto_inv_sub_of_norm hs b
    | some a =>
      exact (hs.1.sub_const b).inv₀ (sub_ne_zero.mpr fun hab => hb (Or.inr (by rw [← hab]; rfl)))
  refine ⟨extendFrom (Ioo 0 1) g, continuousOn_Icc_extendFrom_Ioo hg h0 h1,
    eq_lim_at_left_extendFrom_Ioo zero_lt_one h0, fun s hs => ?_, eq_lim_at_right_extendFrom_Ioo zero_lt_one h1⟩
  exact extendFrom_extends hg s hs

/-- The complement of an arc is open, so its components are open and moves inside them exist. -/
lemma IsArcFromInfinity.isClosed_arcSet {f : ℝ → ℂ} {e : Option ℂ} (h : IsArcFromInfinity f e) :
    IsClosed (arcSet f e) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro b hb
  obtain ⟨β, hβ, -, hβi, hβ1⟩ := h.exists_inverted hb
  obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hβ).isBounded.exists_norm_le
  have key : ∀ z ∈ arcSet f e, ‖(z - b)⁻¹‖ ≤ M := by
    rintro z (⟨s, hs, rfl⟩ | hz)
    · rw [← hβi s hs]; exact hM _ ⟨s, Ioo_subset_Icc_self hs, rfl⟩
    · have : β 1 = (z - b)⁻¹ := by rw [hβ1, show e = some z from hz]; rfl
      rw [← this]; exact hM _ ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
  refine ⟨1 / (|M| + 1), by positivity, fun z hz hzA => ?_⟩
  have h1 := key z hzA
  have hzb : 0 < ‖z - b‖ := norm_pos_iff.mpr (sub_ne_zero.mpr fun h => hb (h ▸ hzA))
  rw [Metric.mem_ball, dist_eq_norm, lt_div_iff₀ (by positivity)] at hz
  rw [norm_inv, inv_le_iff_one_le_mul₀ hzb] at h1
  nlinarith [le_abs_self M]

/-- Inverting back a path in the complement. -/
lemma joinedIn_of_inverted {A K : Set ℂ} {b : ℂ} (h0K : (0:ℂ) ∈ K) (hAK : ∀ z ∈ A, (z - b)⁻¹ ∈ K)
    {u v : ℂ} (huv : JoinedIn Kᶜ u v) : JoinedIn Aᶜ (u⁻¹ + b) (v⁻¹ + b) := by
  have hcont : ContinuousOn (fun w : ℂ => w⁻¹ + b) Kᶜ :=
    (continuousOn_inv₀.mono fun w (hw : w ∉ K) (h : w = 0) => hw (by rw [h]; exact h0K)).add
      continuousOn_const
  refine (huv.map hcont).mono ?_
  rintro _ ⟨w, hw, rfl⟩ hwA
  exact hw (by simpa using hAK _ hwA)

/-- Inversion at `b` makes every component that does not contain `b` bounded, as `exponent_eq_zero` needs.
-/
lemma isBounded_of_inverted {A K : Set ℂ} {b x : ℂ} (hA : IsClosed A) (hb : b ∉ A) (h0K : (0:ℂ) ∈ K)
    (hAK : ∀ z ∈ A, (z - b)⁻¹ ∈ K) (hx : ¬ JoinedIn Aᶜ x b) :
    Bornology.IsBounded (pathComponentIn Kᶜ (x - b)⁻¹) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hA.isOpen_compl b hb
  rw [isBounded_iff_forall_norm_le]
  refine ⟨1 / ε, fun w hw => ?_⟩
  by_contra hlt
  rw [not_le] at hlt
  have hwpos : 0 < ‖w‖ := lt_trans (by positivity) hlt
  have h1 := joinedIn_of_inverted h0K hAK hw
  rw [inv_inv, sub_add_cancel] at h1
  have hwb : w⁻¹ + b ∈ Metric.ball b ε := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_right, norm_inv, inv_lt_comm₀ hwpos hε]
    simpa using hlt
  exact hx (h1.trans ((((convex_ball b ε).isPathConnected ⟨b, Metric.mem_ball_self hε⟩).joinedIn _ hwb b
    (Metric.mem_ball_self hε)).mono hball))

/-- The count behind Lemma 2.9, for two arcs from `∞` with disjoint images and no finite end on either image: the
number of points off the arcs and their ends that are pairwise not joined there, plus the number of distinct finite
ends, is at most `3`. -/
theorem card_add_ends_le {ι : Type*} [Fintype ι] (f : Fin 2 → ℝ → ℂ) (e : Fin 2 → Option ℂ)
    (h : ∀ j, IsArcFromInfinity (f j) (e j)) (hdisj : Disjoint (f 0 '' Ioo 0 1) (f 1 '' Ioo 0 1))
    (hend : ∀ j j' a, e j = some a → a ∉ f j' '' Ioo 0 1) (x : ι → ℂ)
    (hx : ∀ i j, x i ∉ arcSet (f j) (e j))
    (hsep : ∀ i i', i ≠ i' → ¬ JoinedIn (arcSet (f 0) (e 0) ∪ arcSet (f 1) (e 1))ᶜ (x i) (x i')) :
    Fintype.card ι + ((e 0).toFinset ∪ (e 1).toFinset).card ≤ 3 := by
  classical
  have hcardE : ((e 0).toFinset ∪ (e 1).toFinset).card ≤ 2 := by
    refine (Finset.card_union_le _ _).trans ?_
    have : ∀ o : Option ℂ, o.toFinset.card ≤ 1 := fun o => by cases o <;> simp
    have h1 := this (e 0)
    have h2 := this (e 1)
    omega
  by_cases hne : Nonempty ι
  swap
  · have : Fintype.card ι = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
    omega
  obtain ⟨i₀⟩ := hne
  let b := x i₀
  let A := arcSet (f 0) (e 0) ∪ arcSet (f 1) (e 1)
  have hbA : ∀ j, b ∉ arcSet (f j) (e j) := hx i₀
  choose β hβc hβ0 hβi hβ1 using fun j => (h j).exists_inverted (hbA j)
  have hAcl : IsClosed A := (h 0).isClosed_arcSet.union (h 1).isClosed_arcSet
  have hbA' : b ∈ Aᶜ := fun h => h.elim (hbA 0) (hbA 1)
  let K := ⋃ j, β j '' Icc 0 1
  have h0K : (0:ℂ) ∈ K := mem_iUnion.mpr ⟨0, 0, ⟨le_rfl, zero_le_one⟩, hβ0 0⟩
  have hfb : ∀ j, ∀ s ∈ Ioo (0:ℝ) 1, f j s - b ≠ 0 := fun j s hs h0 =>
    hbA j (Or.inl ⟨s, hs, sub_eq_zero.mp h0⟩)
  have hAK : ∀ z ∈ A, (z - b)⁻¹ ∈ K := by
    have key : ∀ j, ∀ z ∈ arcSet (f j) (e j), (z - b)⁻¹ ∈ K := by
      rintro j z (⟨s, hs, rfl⟩ | hz)
      · exact mem_iUnion.mpr ⟨j, s, Ioo_subset_Icc_self hs, hβi j s hs⟩
      · exact mem_iUnion.mpr ⟨j, 1, ⟨zero_le_one, le_rfl⟩, by rw [hβ1, show e j = some z from hz]; rfl⟩
    rintro z (hz | hz)
    exacts [key 0 z hz, key 1 z hz]
  have hKA : ∀ w ∈ K, w ≠ 0 → w⁻¹ + b ∈ A := by
    intro w hw hw0
    obtain ⟨j, s, hs, rfl⟩ := mem_iUnion.mp hw
    have hj : β j s ≠ 0 → (β j s)⁻¹ + b ∈ arcSet (f j) (e j) := by
      intro hne0
      rcases hs.1.eq_or_lt with hs0 | hs0
      · exact absurd (hs0 ▸ hβ0 j) hne0
      rcases hs.2.eq_or_lt with hs1 | hs1
      · subst hs1
        rw [hβ1] at hne0 ⊢
        cases he : e j with
        | none => rw [he] at hne0; exact absurd rfl hne0
        | some a => right; simp
      · left; exact ⟨s, ⟨hs0, hs1⟩, by rw [hβi j s ⟨hs0, hs1⟩]; simp⟩
    fin_cases j
    exacts [Or.inl (hj hw0), Or.inr (hj hw0)]
  let y : {i // i ≠ i₀} → ℂ := fun i => (x i - b)⁻¹
  have hxA : ∀ i, x i ∈ Aᶜ := fun i h => h.elim (hx i 0) (hx i 1)
  have hxb : ∀ i : {i // i ≠ i₀}, x i - b ≠ 0 := fun i h0 => by
    refine hsep i.1 i₀ i.2 ?_
    have : x i.1 = x i₀ := sub_eq_zero.mp h0
    rw [this]; exact JoinedIn.refl hbA'
  have hyinv : ∀ i, (y i)⁻¹ + b = x i := fun i => by simp [y]
  have hyK : ∀ i, y i ∉ K := fun i hi => hxA i (by
    rw [← hyinv i]; exact hKA _ hi (inv_ne_zero (hxb i)))
  have hbd : ∀ i, Bornology.IsBounded (pathComponentIn Kᶜ (y i)) := fun i =>
    isBounded_of_inverted hAcl hbA' h0K hAK (hsep i.1 i₀ i.2)
  have hysep : ∀ i i', i ≠ i' → ¬ JoinedIn Kᶜ (y i) (y i') := fun i i' hii h => by
    have := joinedIn_of_inverted h0K hAK h
    rw [hyinv, hyinv] at this
    exact hsep i.1 i'.1 (fun h => hii (Subtype.ext h)) this
  obtain ⟨c1, c2, c3⟩ := count_bounded β hβc hβ0
    (by
      intro j j' s hs t ht hst
      rw [hβi j s hs, hβi j' t ht, inv_inj, sub_left_inj] at hst
      by_cases hjj : j = j'
      · subst hjj; exact ⟨rfl, (h j).inj hs ht hst⟩
      · exfalso
        have hd : ∀ u ∈ f 0 '' Ioo 0 1, ∀ v ∈ f 1 '' Ioo 0 1, u ≠ v := fun u hu v hv => hdisj.ne_of_mem hu hv
        fin_cases j <;> fin_cases j'
        · exact hjj rfl
        · exact hd _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hst
        · exact hd _ ⟨t, ht, rfl⟩ _ ⟨s, hs, rfl⟩ hst.symm
        · exact hjj rfl)
    (fun j s hs => by rw [hβi j s hs]; exact inv_ne_zero (hfb j s hs))
    (fun j j' s hs hst => by
      rw [hβi j s hs, hβ1] at hst
      cases he : e j' with
      | none => rw [he] at hst; exact inv_ne_zero (hfb j s hs) hst
      | some a =>
        rw [he] at hst
        have : f j s = a := by simpa using hst
        exact hend j' j a he ⟨s, hs, this⟩)
    y hyK hbd hysep
  have hcard : Fintype.card {i // i ≠ i₀} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  rw [hcard] at c1 c2 c3
  have hβne : ∀ j a, e j = some a → β j 1 ≠ 0 := fun j a he => by
    rw [hβ1, he]
    exact inv_ne_zero (sub_ne_zero.mpr fun hab => hbA j (Or.inr (by rw [he, hab]; rfl)))
  rcases he0 : e 0 with _ | a0 <;> rcases he1 : e 1 with _ | a1
  · simp; omega
  · have := c2 1 (hβne 1 a1 he1); simp; omega
  · have := c2 0 (hβne 0 a0 he0); simp; omega
  · by_cases haa : a0 = a1
    · have := c2 0 (hβne 0 a0 he0); subst haa; simp; omega
    · have := c3 (hβne 0 a0 he0) (hβne 1 a1 he1) (by
        rw [hβ1, hβ1, he0, he1]
        intro h'
        exact haa (by simpa using h'))
      have h2 := hcardE
      rw [he0, he1] at h2
      omega

/-- The inverted arc is injective on `[0, 1]`, except that both ends are at `0` when the arc returns to `∞`.
-/
lemma IsArcFromInfinity.inverted_eq {f : ℝ → ℂ} {e : Option ℂ} (h : IsArcFromInfinity f e) {b : ℂ}
    (hb : b ∉ arcSet f e) {β : ℝ → ℂ} (h0 : β 0 = 0) (hβ : ∀ s ∈ Ioo (0:ℝ) 1, β s = (f s - b)⁻¹)
    (h1 : β 1 = e.elim 0 fun a => (a - b)⁻¹) :
    ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, β s = β t → s = t ∨ (e = none ∧ (s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0)) := by
  have hcase : ∀ s ∈ Icc (0:ℝ) 1, s = 0 ∨ s = 1 ∨ s ∈ Ioo (0:ℝ) 1 := fun s hs => by
    rcases hs.1.eq_or_lt with h | h
    · exact Or.inl h.symm
    · rcases hs.2.eq_or_lt with h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨h, h'⟩)
  have hne : ∀ s ∈ Ioo (0:ℝ) 1, β s ≠ 0 := fun s hs => by
    rw [hβ s hs]; exact inv_ne_zero fun h0 => hb (Or.inl ⟨s, hs, sub_eq_zero.mp h0⟩)
  have hne1 : β 1 = 0 → e = none := fun h' => by
    cases e with
    | none => rfl
    | some a =>
      rw [h1] at h'
      exact absurd h' (inv_ne_zero (sub_ne_zero.mpr fun hab => hb (Or.inr (by rw [← hab]; rfl))))
  have hne2 : ∀ s ∈ Ioo (0:ℝ) 1, β s ≠ β 1 := fun s hs h' => by
    have hs0 := hne s hs
    have hst := h.stop
    cases e with
    | none => rw [h', h1] at hs0; exact hs0 rfl
    | some a =>
      rw [hβ s hs, h1] at h'
      exact hst.2 ⟨s, hs, by simpa using h'⟩
  intro s hs t ht hst
  rcases hcase s hs with rfl | rfl | hs' <;> rcases hcase t ht with rfl | rfl | ht'
  · exact Or.inl rfl
  · exact Or.inr ⟨hne1 (hst ▸ h0), Or.inl ⟨rfl, rfl⟩⟩
  · exact absurd (hst ▸ h0) (hne t ht')
  · exact Or.inr ⟨hne1 (hst ▸ h0), Or.inr ⟨rfl, rfl⟩⟩
  · exact Or.inl rfl
  · exact absurd hst.symm (hne2 t ht')
  · exact absurd (hst ▸ h0) (hne s hs')
  · exact absurd hst (hne2 s hs')
  · rw [hβ s hs', hβ t ht', inv_inj, sub_left_inj] at hst
    exact Or.inl (h.inj hs' ht' hst)

/-- The count for a single arc. -/
theorem card_add_end_le {ι : Type*} [Fintype ι] {f : ℝ → ℂ} {e : Option ℂ}
    (h : IsArcFromInfinity f e) (x : ι → ℂ) (hx : ∀ i, x i ∉ arcSet f e)
    (hsep : ∀ i i', i ≠ i' → ¬ JoinedIn (arcSet f e)ᶜ (x i) (x i')) :
    Fintype.card ι + e.toFinset.card ≤ 2 := by
  classical
  by_cases hne : Nonempty ι
  swap
  · have : Fintype.card ι = 0 := Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp hne)
    cases e <;> simp [this]
  obtain ⟨i₀⟩ := hne
  obtain ⟨β, hβc, hβ0, hβi, hβ1⟩ := h.exists_inverted (hx i₀)
  have hinj := h.inverted_eq (hx i₀) hβ0 hβi hβ1
  have h0I : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1I : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  let B : Fin 2 → ℝ → ℂ := fun _ => β
  let K := ⋃ j, B j '' Icc 0 1
  have hK : ∀ s ∈ Icc (0:ℝ) 1, β s ∈ K := fun s hs => mem_iUnion.mpr ⟨0, s, hs, rfl⟩
  have h0K : (0:ℂ) ∈ K := by have := hK 0 h0I; rwa [hβ0] at this
  have hAK : ∀ z ∈ arcSet f e, (z - x i₀)⁻¹ ∈ K := by
    rintro z (⟨s, hs, rfl⟩ | hz)
    · rw [← hβi s hs]; exact hK s (Ioo_subset_Icc_self hs)
    · have := hK 1 h1I
      rwa [hβ1, show e = some z from hz] at this
  let y : {i // i ≠ i₀} → ℂ := fun i => (x i - x i₀)⁻¹
  have hyK : ∀ i, y i ∉ K := by
    intro i hi
    have hxb : x i - x i₀ ≠ 0 := fun h0 => hsep i.1 i₀ i.2 (by
      rw [sub_eq_zero.mp h0]; exact JoinedIn.refl (hx i₀))
    obtain ⟨_, s, hs, hsy'⟩ := mem_iUnion.mp hi
    have hsy : β s = (x i - x i₀)⁻¹ := hsy'
    rcases hs.1.eq_or_lt with rfl | hs0
    · rw [hβ0] at hsy; exact inv_ne_zero hxb hsy.symm
    rcases hs.2.eq_or_lt with rfl | hs1
    · rw [hβ1] at hsy
      rcases he : e with _ | a
      · rw [he] at hsy; exact inv_ne_zero hxb hsy.symm
      · rw [he] at hsy
        have : a = x i := by simpa using hsy
        exact hx i (Or.inr (by rw [he, this]; rfl))
    · rw [hβi s ⟨hs0, hs1⟩, inv_inj, sub_left_inj] at hsy
      exact hx i (Or.inl ⟨s, ⟨hs0, hs1⟩, hsy⟩)
  have hbd : ∀ i, Bornology.IsBounded (pathComponentIn Kᶜ (y i)) := fun i =>
    isBounded_of_inverted h.isClosed_arcSet (hx i₀) h0K hAK (hsep i.1 i₀ i.2)
  have hysep : ∀ i i', i ≠ i' → ¬ JoinedIn Kᶜ (y i) (y i') := fun i i' hii h' => by
    have := joinedIn_of_inverted h0K hAK h'
    simp only [y, inv_inv, sub_add_cancel] at this
    exact hsep i.1 i'.1 (fun h => hii (Subtype.ext h)) this
  choose L hLc hLe using fun i => exists_lift (fun s => β s - y i) (hβc.sub continuousOn_const)
    (fun s hs h0 => hyK i (by rw [← sub_eq_zero.mp h0]; exact hK s hs))
  have hcard : Fintype.card {i // i ≠ i₀} = Fintype.card ι - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have hpos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨i₀⟩
  cases he : e with
  | some a =>
    have := card_le_of_invariants (r := 0) B (fun _ => hβc) y hyK hbd hysep (fun i _ => L i)
      (fun i _ => hLc i) (fun i _ => hLe i) (fun _ a => a.elim0) fun m _ _ _ s hs t ht hst => by
        rcases hinj s hs t ht hst with rfl | ⟨h', -⟩
        · rfl
        · rw [he] at h'; exact absurd h' (by simp)
    rw [hcard] at this
    simp; omega
  | none =>
    have hint : ∀ i, ∃ N : ℤ, L i 1 = L i 0 + N * (2 * Real.pi * I) := fun i =>
      exp_eq_exp_iff_exists_int.mp (by rw [hLe i 1 h1I, hLe i 0 h0I, hβ0, hβ1, he]; rfl)
    choose N hN using hint
    have := card_le_of_invariants (r := 1) B (fun _ => hβc) y hyK hbd hysep (fun i _ => L i)
      (fun i _ => hLc i) (fun i _ => hLe i) (fun i _ => N i) fun m hm _ _ s hs t ht hst => by
        have h2 : ∑ i, (m i : ℂ) * L i 1 = ∑ i, (m i : ℂ) * L i 0 := by
          have h3 : (∑ i, (m i : ℂ) * N i) = 0 := by
            have : ∑ i, m i * N i = 0 := by simpa using congrFun hm 0
            exact_mod_cast this
          calc _ = ∑ i, ((m i : ℂ) * L i 0 + (m i * N i) * (2 * Real.pi * I)) :=
                Finset.sum_congr rfl fun i _ => by rw [hN i]; ring
            _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, h3, zero_mul, add_zero]
        rcases hinj s hs t ht hst with rfl | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · rfl
        · exact h2.symm
        · exact h2
    rw [hcard] at this
    simp; omega

/-- An arc from `∞` to a finite point does not separate the plane. -/
lemma IsArcFromInfinity.joinedIn_compl {f : ℝ → ℂ} {a x y : ℂ} (h : IsArcFromInfinity f (some a))
    (hx : x ∉ arcSet f (some a)) (hy : y ∉ arcSet f (some a)) : JoinedIn (arcSet f (some a))ᶜ x y := by
  by_contra hno
  have := card_add_end_le h ![x, y] (fun i => by fin_cases i; exacts [hx, hy]) (fun i i' hii h' => by
    fin_cases i <;> fin_cases i'
    · exact hii rfl
    · exact hno h'
    · exact hno h'.symm
    · exact hii rfl)
  simp at this

/-- An arc from `∞` to `∞` has at most two sides. -/
lemma IsArcFromInfinity.joinedIn_of_three {f : ℝ → ℂ} {e : Option ℂ} {x y z : ℂ} (h : IsArcFromInfinity f e)
    (hx : x ∉ arcSet f e) (hy : y ∉ arcSet f e) (hz : z ∉ arcSet f e) (hxy : ¬ JoinedIn (arcSet f e)ᶜ x y) :
    JoinedIn (arcSet f e)ᶜ x z ∨ JoinedIn (arcSet f e)ᶜ y z := by
  by_contra hno
  push Not at hno
  have := card_add_end_le h ![x, y, z] (fun i => by fin_cases i; exacts [hx, hy, hz]) (fun i i' hii h' => by
    fin_cases i <;> fin_cases i'
    · exact hii rfl
    · exact hxy h'
    · exact hno.1 h'
    · exact hxy h'.symm
    · exact hii rfl
    · exact hno.2 h'
    · exact hno.1 h'.symm
    · exact hno.2 h'.symm
    · exact hii rfl)
  simp at this; omega

/-- The count for a set of punctures, each of which is off both arcs or an end of one of them. -/
lemma card_le_three (f : Fin 2 → ℝ → ℂ) (e : Fin 2 → Option ℂ)
    (h : ∀ j, IsArcFromInfinity (f j) (e j)) (hdisj : Disjoint (f 0 '' Ioo 0 1) (f 1 '' Ioo 0 1))
    (Q : Finset ℂ) (hend : ∀ j a, e j = some a → ∀ j', a ∉ f j' '' Ioo 0 1)
    (hQ : ∀ q ∈ Q, ∀ j, q ∉ f j '' Ioo 0 1)
    (hsep : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → ¬ JoinedIn (arcSet (f 0) (e 0) ∪ arcSet (f 1) (e 1))ᶜ q q') :
    Q.card ≤ 3 := by
  classical
  let A := arcSet (f 0) (e 0) ∪ arcSet (f 1) (e 1)
  have h1 := card_add_ends_le f e h hdisj (fun j j' a ha => hend j a ha j')
    (fun q : {q // q ∈ Q.filter (· ∉ A)} => q.1)
    (fun q j hj => (Finset.mem_filter.mp q.2).2 (by fin_cases j; exacts [Or.inl hj, Or.inr hj]))
    (fun q q' hqq => hsep _ (Finset.mem_filter.mp q.2).1 _ (Finset.mem_filter.mp q'.2).1 fun h => hqq (Subtype.ext h))
  rw [Fintype.card_coe] at h1
  have h2 : Q.filter (¬ · ∉ A) ⊆ (e 0).toFinset ∪ (e 1).toFinset := by
    intro q hq
    obtain ⟨hqQ, hqA⟩ := Finset.mem_filter.mp hq
    rcases not_not.mp hqA with (h' | h') | (h' | h')
    · exact absurd h' (hQ q hqQ 0)
    · exact Finset.mem_union_left _ (Option.mem_toFinset.mpr h')
    · exact absurd h' (hQ q hqQ 1)
    · exact Finset.mem_union_right _ (Option.mem_toFinset.mpr h')
  have h3 := Finset.card_filter_add_card_filter_not (s := Q) (· ∉ A)
  have h4 := Finset.card_le_card h2
  omega

/-- An arc that ends at `a` lies in one component of the complement of a set it avoids, that of `a`. -/
lemma IsArcFromInfinity.joinedIn_end {f : ℝ → ℂ} {a : ℂ} (h : IsArcFromInfinity f (some a)) {S : Set ℂ}
    (hS : Disjoint (arcSet f (some a)) S) {w : ℂ} (hw : w ∈ arcSet f (some a)) : JoinedIn Sᶜ w a := by
  classical
  have haS : a ∉ S := Set.disjoint_left.mp hS (Or.inr rfl)
  rcases hw with ⟨t, ht, rfl⟩ | hw
  swap
  · obtain rfl : a = w := Option.some.inj hw
    exact JoinedIn.refl haS
  let g : ℝ → ℂ := Function.update f 1 a
  have hg1 : g 1 = a := Function.update_self ..
  have hgt : ∀ s, s ≠ 1 → g s = f s := fun s hs => Function.update_of_ne hs ..
  have hsd : Icc t 1 \ {1} ⊆ Ioo 0 1 := fun s hs =>
    ⟨ht.1.trans_le hs.1.1, lt_of_le_of_ne hs.1.2 hs.2⟩
  have hc : ContinuousOn g (Icc t 1) := continuousOn_update_iff.mpr
    ⟨h.cont.mono hsd, fun _ => h.stop.1.mono_left (nhdsWithin_mono _ fun s hs => (hsd hs).2)⟩
  have := ((convex_Icc t 1).isPathConnected ⟨t, le_rfl, ht.2.le⟩).joinedIn t ⟨le_rfl, ht.2.le⟩ 1 ⟨ht.2.le, le_rfl⟩
  have h2 := this.map hc
  rw [hg1, hgt t ht.2.ne] at h2
  refine h2.mono ?_
  rintro _ ⟨s, hs, rfl⟩
  rcases hs.2.eq_or_lt with rfl | hs1
  · rw [hg1]; exact haS
  · rw [hgt s hs1.ne]; exact Set.disjoint_left.mp hS (Or.inl ⟨s, ⟨ht.1.trans_le hs.1, hs1⟩, rfl⟩)

/-- An open arc lies in one component of the complement of a set it avoids. -/
lemma IsArcFromInfinity.joinedIn_arc {f : ℝ → ℂ} {e : Option ℂ} (h : IsArcFromInfinity f e) {S : Set ℂ}
    (hS : Disjoint (f '' Ioo 0 1) S) {w w' : ℂ} (hw : w ∈ f '' Ioo 0 1) (hw' : w' ∈ f '' Ioo 0 1) :
    JoinedIn Sᶜ w w' :=
  (((convex_Ioo (0:ℝ) 1).isPathConnected ⟨1/2, by norm_num, by norm_num⟩).image' h.cont |>.joinedIn w hw w' hw').mono
    fun _ hz => Set.disjoint_left.mp hS hz

/-- A path off `S` avoids `T` as well when `T` lies in other components of the complement of `S`. -/
lemma joinedIn_union_of_component {S T : Set ℂ} {x y : ℂ} (hxy : JoinedIn Sᶜ x y)
    (hT : ∀ w ∈ T, ¬ JoinedIn Sᶜ x w) : JoinedIn (S ∪ T)ᶜ x y := by
  obtain ⟨γ, hγ⟩ := hxy
  refine ⟨γ, fun t h => h.elim (hγ t) fun h => hT _ h ?_⟩
  exact ⟨{ toFun := fun s => γ (s * t)
           continuous_toFun := γ.continuous.comp (continuous_id.mul continuous_const)
           source' := by simp
           target' := by simp }, fun s => hγ _⟩

/-- Excludes two disjoint loops with a common side: its frontier would lie in both. -/
lemma false_of_same_component {S T : Set ℂ} (hS : IsClosed S) (hT : IsClosed T) (hST : Disjoint S T) {a b : ℂ}
    (haS : a ∉ S) (haT : a ∉ T) (hbS : ¬ JoinedIn Sᶜ a b)
    (h1 : ∀ w ∈ T, ¬ JoinedIn Sᶜ a w) (h2 : ∀ w ∈ S, ¬ JoinedIn Tᶜ a w) : False := by
  have heq : pathComponentIn Sᶜ a = pathComponentIn Tᶜ a := by
    ext w
    exact ⟨fun h => (joinedIn_union_of_component h h1).mono (compl_subset_compl.mpr subset_union_right),
      fun h => (joinedIn_union_of_component h h2).mono (compl_subset_compl.mpr subset_union_right)⟩
  have hfr : frontier (pathComponentIn Sᶜ a) = ∅ := by
    rw [← subset_empty_iff]
    intro w hw
    exact Set.disjoint_left.mp hST (frontier_pathComponentIn_subset hS a hw)
      (frontier_pathComponentIn_subset hT a (heq ▸ hw))
  rcases isClopen_iff.mp (isClopen_iff_frontier_eq_empty.mpr hfr) with h | h
  · have : a ∈ pathComponentIn Sᶜ a := mem_pathComponentIn_self haS
    rw [h] at this; exact this
  · have : b ∈ pathComponentIn Sᶜ a := by rw [h]; trivial
    exact hbS this

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid.Plane
