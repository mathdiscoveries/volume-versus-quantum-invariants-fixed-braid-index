/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.BraidBasics
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.HyperbolicCusp
public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Real.Sqrt
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The mapping class group `ModGroup n` and normal subgroups (Lemmas 2.0–2.8)

1. `ModGroup n` is a group and acts on `Curve n`, `Arc n` and `PMF n`. The action keeps intersection
   numbers and the edges of `CurveGraph n` and `ArcGraph n`, and it is continuous on `PMF n`. Under
   `BirmanBraidMappingClass` and for `n ≥ 3`, `braidToModHom : BraidGroup n →* ModGroup n` is onto and
   its kernel is the centre.
2. Properties of `stableTransLen` for maps of a connected graph that keep distances.
3. Lemma 2.0: a pseudo-Anosov `f ∈ ModGroup 3` has positive stable translation length on `CurveGraph 3`.
4. Lemmas 2.1–2.4: lower bounds from Gromov products, bounded products for pseudo-Anosov orbits with
   different limits in `PMF n`, and, for `n ≥ 3`, positive translation length implies pseudo-Anosov.
5. Lemmas 2.5–2.8, for `n ≥ 3`: a nontrivial normal subgroup of `ModGroup n` contains a pseudo-Anosov
   class `h`, for each class `b` one with `b F_h^+ ≠ F_h^-`, and two normal subgroups of `Bₙ` not contained
   in the centre have an intersection not contained in the centre.

Lemmas 2.0 and 2.3–2.8 take published theorems on surfaces as hypotheses, named in each statement.
-/

@[expose] public section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid

open scoped Classical Filter Topology

private lemma quot_exact {α : Sort*} {r : α → α → Prop} (hr : Equivalence r) {a b : α}
    (h : (Quot.mk r a : Quot r) = Quot.mk r b) : r a b :=
  Quotient.exact (s := Setoid.mk r hr) h

private lemma simpleGraph_dist_iso {V : Type} {G : SimpleGraph V}
    (f : G ≃g G) (a b : V) : G.dist (f a) (f b) = G.dist a b := by
  have hle : ∀ (e : G ≃g G) (x y : V), G.dist (e x) (e y) ≤ G.dist x y := by
    intro e x y
    by_cases hr : G.Reachable x y
    · rcases hr.exists_walk_length_eq_dist with ⟨p, hp⟩
      rw [← hp]
      simpa using G.dist_le (p.map e.toHom)
    · have hr' : ¬ G.Reachable (e x) (e y) := fun h => hr (by
        rcases h with ⟨p⟩
        exact ⟨(p.map e.symm.toHom).copy (e.left_inv x) (e.left_inv y)⟩)
      rw [SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr hr')]
      exact Nat.zero_le _
  exact le_antisymm (hle f a b) (by simpa using hle f.symm (f a) (f b))

/-! ## 1. Isotopy equivalence, `ModGroup n` group laws, and `braidToModHom` -/

lemma isOrientPresFixInf_refl (n : ℕ) : IsOrientPresFixInf (Homeomorph.refl (PuncturedSphere n)) :=
  ⟨Homeomorph.refl ℂ, fun _ => rfl, fun _ => Homeomorph.refl ℂ, continuous_snd, continuous_snd, rfl, rfl⟩

lemma isOrientPresFixInf_symm {n : ℕ} {f : PuncturedSphere n ≃ₜ PuncturedSphere n}
    (hf : IsOrientPresFixInf f) : IsOrientPresFixInf f.symm := by
  rcases hf with ⟨fExt, hfExt, H, hH1, hH2, h0, h1⟩
  refine ⟨fExt.symm, fun z => ?_, fun t => (H t).symm, hH2, hH1, ?_, ?_⟩
  · apply fExt.injective
    rw [fExt.apply_symm_apply, hfExt, f.apply_symm_apply]
  · dsimp only; rw [h0]; rfl
  · dsimp only; rw [h1]

lemma isOrientPresFixInf_trans {n : ℕ} {f g : PuncturedSphere n ≃ₜ PuncturedSphere n}
    (hf : IsOrientPresFixInf f) (hg : IsOrientPresFixInf g) : IsOrientPresFixInf (f.trans g) := by
  rcases hf with ⟨fExt, hfExt, H₁, hH₁1, hH₁2, h₁0, h₁1⟩
  rcases hg with ⟨gExt, hgExt, H₂, hH₂1, hH₂2, h₂0, h₂1⟩
  refine ⟨fExt.trans gExt, fun z => ?_, fun t => (H₁ t).trans (H₂ t), ?_, ?_, ?_, ?_⟩
  · simp [Homeomorph.trans_apply, hfExt, hgExt]
  · exact hH₂1.comp (continuous_fst.prodMk hH₁1)
  · exact hH₁2.comp (continuous_fst.prodMk hH₂2)
  · ext z; simp [h₁0, h₂0]
  · ext z; simp [h₁1, h₂1]

lemma isotopicFixInf_refl {n : ℕ} {f : PuncturedSphere n ≃ₜ PuncturedSphere n}
    (hf : IsOrientPresFixInf f) : IsotopicFixInf f f :=
  ⟨fun _ => f, continuous_snd.comp (continuous_id.prodMap f.continuous),
   continuous_snd.comp (continuous_id.prodMap f.symm.continuous), fun _ => hf, rfl, rfl⟩

lemma isotopicFixInf_symm {n : ℕ} {f g : PuncturedSphere n ≃ₜ PuncturedSphere n}
    (h : IsotopicFixInf f g) : IsotopicFixInf g f := by
  rcases h with ⟨H, h1, h2, hO, h0, h1'⟩
  refine ⟨fun t => H (unitInterval.symm t), ?_, ?_, fun t => hO _, by simp [h1'], by simp [h0]⟩
  · exact h1.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
  · exact h2.comp ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)

lemma isotopicFixInf_trans {n : ℕ} {f g k : PuncturedSphere n ≃ₜ PuncturedSphere n}
    (h1 : IsotopicFixInf f g) (h2 : IsotopicFixInf g k) : IsotopicFixInf f k := by
  rcases h1 with ⟨H₁, h₁1, h₁2, hO₁, h₁0, h₁1'⟩
  rcases h2 with ⟨H₂, h₂1, h₂2, hO₂, h₂0, h₂1'⟩
  let t1 : unitInterval → unitInterval := fun t =>
    ⟨min (2 * t.1) 1, le_min (by linarith [t.2.1]) zero_le_one, min_le_right _ _⟩
  let t2 : unitInterval → unitInterval := fun t =>
    ⟨max (2 * t.1 - 1) 0, le_max_right _ _, max_le (by linarith [t.2.2]) zero_le_one⟩
  have ht1 : Continuous t1 := Continuous.subtype_mk ((continuous_const.mul continuous_subtype_val).min continuous_const) _
  have ht2 : Continuous t2 := Continuous.subtype_mk (((continuous_const.mul continuous_subtype_val).sub continuous_const).max continuous_const) _
  let H : unitInterval → (PuncturedSphere n ≃ₜ PuncturedSphere n) := fun t =>
    if t.1 ≤ 1 / 2 then H₁ (t1 t) else H₂ (t2 t)
  have hmid : ∀ (t : unitInterval), t.1 = 1 / 2 → H₁ (t1 t) = H₂ (t2 t) := fun t ht => by
    have h1eq : t1 t = 1 := Subtype.ext (by simp [t1, ht])
    have h2eq : t2 t = 0 := Subtype.ext (by simp [t2, ht])
    rw [h1eq, h2eq, h₁1', h₂0]
  have hcont1 : Continuous (fun p : unitInterval × PuncturedSphere n => H p.1 p.2) := by
    have hEq : (fun p : unitInterval × PuncturedSphere n => H p.1 p.2) =
        fun p => if p.1.1 ≤ 1 / 2 then H₁ (t1 p.1) p.2 else H₂ (t2 p.1) p.2 := by
      funext ⟨t, x⟩; simp only [H]; split_ifs <;> rfl
    rw [hEq]
    refine Continuous.if_le (h₁1.comp ((ht1.comp continuous_fst).prodMk continuous_snd))
      (h₂1.comp ((ht2.comp continuous_fst).prodMk continuous_snd))
      (continuous_subtype_val.comp continuous_fst) continuous_const ?_
    intro ⟨t, x⟩ ht; rw [hmid t ht]
  have hcont2 : Continuous (fun p : unitInterval × PuncturedSphere n => (H p.1).symm p.2) := by
    have hEq : (fun p : unitInterval × PuncturedSphere n => (H p.1).symm p.2) =
        fun p => if p.1.1 ≤ 1 / 2 then (H₁ (t1 p.1)).symm p.2 else (H₂ (t2 p.1)).symm p.2 := by
      funext ⟨t, x⟩; simp only [H]; split_ifs <;> rfl
    rw [hEq]
    refine Continuous.if_le (h₁2.comp ((ht1.comp continuous_fst).prodMk continuous_snd))
      (h₂2.comp ((ht2.comp continuous_fst).prodMk continuous_snd))
      (continuous_subtype_val.comp continuous_fst) continuous_const ?_
    intro ⟨t, x⟩ ht; rw [hmid t ht]
  refine ⟨H, hcont1, hcont2, fun t => by dsimp only [H]; split_ifs <;> [exact hO₁ _; exact hO₂ _], ?_, ?_⟩
  · have hle : (0 : unitInterval).1 ≤ 1 / 2 := by norm_num
    simp only [H, hle, ↓reduceIte]
    have : t1 0 = 0 := Subtype.ext (by simp [t1])
    rw [this, h₁0]
  · have hgt : ¬ (1 : unitInterval).1 ≤ 1 / 2 := by norm_num
    simp only [H, hgt, ↓reduceIte]
    have : t2 1 = 1 := Subtype.ext (by simp [t2]; norm_num)
    rw [this, h₂1']

lemma isotopicFixInf_comp {n : ℕ} {f₁ f₂ g₁ g₂ : PuncturedSphere n ≃ₜ PuncturedSphere n}
    (hf : IsotopicFixInf f₁ f₂) (hg : IsotopicFixInf g₁ g₂) :
    IsotopicFixInf (g₁.trans f₁) (g₂.trans f₂) := by
  rcases hf with ⟨Hf, hf1, hf2, hOf, hf0, hf1'⟩
  rcases hg with ⟨Hg, hg1, hg2, hOg, hg0, hg1'⟩
  refine ⟨fun t => (Hg t).trans (Hf t),
    hf1.comp (continuous_fst.prodMk hg1),
    hg2.comp (continuous_fst.prodMk hf2),
    fun t => isOrientPresFixInf_trans (hOg t) (hOf t),
    by dsimp only; rw [hf0, hg0], by dsimp only; rw [hf1', hg1']⟩

lemma isotopicFixInf_inv {n : ℕ} {f g : PuncturedSphere n ≃ₜ PuncturedSphere n}
    (h : IsotopicFixInf f g) : IsotopicFixInf f.symm g.symm := by
  rcases h with ⟨H, h1, h2, hO, h0, h1'⟩
  exact ⟨fun t => (H t).symm, h2, h1, fun t => isOrientPresFixInf_symm (hO t),
    by dsimp only; rw [h0], by dsimp only; rw [h1']⟩

lemma modGroup_eq_iff {n : ℕ}
    (f g : {f : PuncturedSphere n ≃ₜ PuncturedSphere n // IsOrientPresFixInf f}) :
    (Quot.mk (fun a b : {f : PuncturedSphere n ≃ₜ PuncturedSphere n // IsOrientPresFixInf f} =>
      IsotopicFixInf a.1 b.1) f : ModGroup n) = Quot.mk _ g ↔ IsotopicFixInf f.1 g.1 := by
  constructor
  · intro h
    exact quot_exact
      (r := fun a b : {f : PuncturedSphere n ≃ₜ PuncturedSphere n // IsOrientPresFixInf f} =>
        IsotopicFixInf a.1 b.1)
      ⟨fun a => isotopicFixInf_refl a.2, fun h => isotopicFixInf_symm h,
       fun h1 h2 => isotopicFixInf_trans h1 h2⟩ h
  · intro h; exact Quot.sound h

lemma modMul_mk {n : ℕ}
    (f g : {f : PuncturedSphere n ≃ₜ PuncturedSphere n // IsOrientPresFixInf f}) :
    modMul (Quot.mk _ f) (Quot.mk _ g) =
      Quot.mk _ ⟨g.1.trans f.1, isOrientPresFixInf_trans g.2 f.2⟩ := by
  unfold modMul
  have hex : ∃ c : ModGroup n, ∃ (f' g' h' : {f : PuncturedSphere n ≃ₜ PuncturedSphere n // IsOrientPresFixInf f}),
      Quot.mk _ f' = (Quot.mk _ f : ModGroup n) ∧
      Quot.mk _ g' = (Quot.mk _ g : ModGroup n) ∧ Quot.mk _ h' = c ∧ h'.1 = g'.1.trans f'.1 :=
    ⟨Quot.mk _ ⟨g.1.trans f.1, isOrientPresFixInf_trans g.2 f.2⟩, f, g,
      ⟨g.1.trans f.1, isOrientPresFixInf_trans g.2 f.2⟩, rfl, rfl, rfl, rfl⟩
  rw [dif_pos hex]
  rcases Classical.choose_spec hex with ⟨f', g', h', hf', hg', hc, hh'⟩
  rw [← hc]
  rw [modGroup_eq_iff] at hf' hg' ⊢
  rw [hh']
  exact isotopicFixInf_comp hf' hg'

lemma modInv_mk {n : ℕ}
    (f : {f : PuncturedSphere n ≃ₜ PuncturedSphere n // IsOrientPresFixInf f}) :
    modInv (Quot.mk _ f) = Quot.mk _ ⟨f.1.symm, isOrientPresFixInf_symm f.2⟩ := by
  unfold modInv
  have hex : ∃ b : ModGroup n, ∃ (f' g' : {f : PuncturedSphere n ≃ₜ PuncturedSphere n // IsOrientPresFixInf f}),
      Quot.mk _ f' = (Quot.mk _ f : ModGroup n) ∧
      Quot.mk _ g' = b ∧ g'.1 = f'.1.symm :=
    ⟨Quot.mk _ ⟨f.1.symm, isOrientPresFixInf_symm f.2⟩, f,
      ⟨f.1.symm, isOrientPresFixInf_symm f.2⟩, rfl, rfl, rfl⟩
  rw [dif_pos hex]
  rcases Classical.choose_spec hex with ⟨f', g', hf', hb, hg'⟩
  rw [← hb]
  rw [modGroup_eq_iff] at hf' ⊢
  rw [hg']
  exact isotopicFixInf_inv hf'

noncomputable instance (n : ℕ) : Group (ModGroup n) where
  mul := modMul
  one := modOne n
  inv := modInv
  mul_assoc a b c := by
    refine Quot.inductionOn a fun f => Quot.inductionOn b fun g => Quot.inductionOn c fun k => ?_
    change modMul (modMul (Quot.mk _ f) (Quot.mk _ g)) (Quot.mk _ k) =
      modMul (Quot.mk _ f) (modMul (Quot.mk _ g) (Quot.mk _ k))
    simp only [modMul_mk]
    congr 1
  one_mul a := by
    refine Quot.inductionOn a fun f => ?_
    change modMul (modOne n) (Quot.mk _ f) = Quot.mk _ f
    unfold modOne; rw [modMul_mk]
    congr 1
  mul_one a := by
    refine Quot.inductionOn a fun f => ?_
    change modMul (Quot.mk _ f) (modOne n) = Quot.mk _ f
    unfold modOne; rw [modMul_mk]
    congr 1
  inv_mul_cancel a := by
    refine Quot.inductionOn a fun f => ?_
    change modMul (modInv (Quot.mk _ f)) (Quot.mk _ f) = modOne n
    rw [modInv_mk, modMul_mk]
    unfold modOne
    congr 1; exact Subtype.ext (Homeomorph.ext fun x => by simp)

lemma modOne_eq_one (n : ℕ) : modOne n = 1 := rfl
lemma modMul_eq_mul {n : ℕ} (a b : ModGroup n) : modMul a b = a * b := rfl
lemma modInv_eq_inv {n : ℕ} (a : ModGroup n) : modInv a = a⁻¹ := rfl

lemma iterate_modMul_one {n : ℕ} (g : ModGroup n) (k : ℕ) :
    (fun x => modMul g x)^[k] (modOne n) = g ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ']; rfl

/-- For `n ≥ 3` and under `BirmanBraidMappingClass`, the homomorphism `Bₙ →* ModGroup n` sending `braidOf w`
to `(braidWordToMod w)⁻¹`. -/
noncomputable def braidToModHom (hBirm : BirmanBraidMappingClass) {n : ℕ} (hn : 3 ≤ n) :
    BraidGroup n →* ModGroup n :=
  { toFun := fun β => (braidWordToMod (Classical.choose (braidOf_surjective n β)))⁻¹
    map_one' := by
      have h := (hBirm n hn).2.1 (Classical.choose (braidOf_surjective n (1 : BraidGroup n))) []
        (by rw [Classical.choose_spec (braidOf_surjective n (1 : BraidGroup n))]; rfl)
      rw [h, (hBirm n hn).2.2.1, modOne_eq_one, inv_one]
    map_mul' := fun α β => by
      let w₁ := Classical.choose (braidOf_surjective n α)
      let w₂ := Classical.choose (braidOf_surjective n β)
      let w₁₂ := Classical.choose (braidOf_surjective n (α * β))
      have hw₁ : braidOf w₁ = α := Classical.choose_spec (braidOf_surjective n α)
      have hw₂ : braidOf w₂ = β := Classical.choose_spec (braidOf_surjective n β)
      have hw₁₂ : braidOf w₁₂ = α * β := Classical.choose_spec (braidOf_surjective n (α * β))
      have hEq : braidWordToMod w₁₂ = braidWordToMod (w₁ ++ w₂) :=
        (hBirm n hn).2.1 w₁₂ (w₁ ++ w₂) (by rw [hw₁₂, braidOf_append, hw₁, hw₂])
      change (braidWordToMod w₁₂)⁻¹ = (braidWordToMod w₁)⁻¹ * (braidWordToMod w₂)⁻¹
      rw [hEq, (hBirm n hn).2.2.2.1 w₁ w₂, modMul_eq_mul, mul_inv_rev] }

lemma braidToModHom_braidOf (hBirm : BirmanBraidMappingClass) {n : ℕ} (hn : 3 ≤ n) (w : BraidWord n) :
    braidToModHom hBirm hn (braidOf w) = (braidWordToMod w)⁻¹ := by
  change (braidWordToMod (Classical.choose (braidOf_surjective n (braidOf w))))⁻¹ = (braidWordToMod w)⁻¹
  rw [(hBirm n hn).2.1 _ w (Classical.choose_spec (braidOf_surjective n (braidOf w)))]

lemma braidToModHom_surjective (hBirm : BirmanBraidMappingClass) {n : ℕ} (hn : 3 ≤ n) :
    Function.Surjective (braidToModHom hBirm hn) := fun g => by
  rcases (hBirm n hn).2.2.2.2.1 g⁻¹ with ⟨w, hw⟩
  exact ⟨braidOf w, by rw [braidToModHom_braidOf, hw, inv_inv]⟩

lemma braidToModHom_ker (hBirm : BirmanBraidMappingClass) {n : ℕ} (hn : 3 ≤ n) :
    (braidToModHom hBirm hn).ker = Subgroup.center (BraidGroup n) := by
  ext β
  rcases braidOf_surjective n β with ⟨w, rfl⟩
  rw [MonoidHom.mem_ker, braidToModHom_braidOf, inv_eq_one, ← modOne_eq_one]
  exact (hBirm n hn).2.2.2.2.2 w

/-! ## 2. Actions on `Curve n`, `Arc n`, and `PMF n` -/

lemma curveEncloses_homeo {n : ℕ} (f : PuncturedSphere n ≃ₜ PuncturedSphere n)
    (hf : IsOrientPresFixInf f) (γ : Circle → PuncturedSphere n) (j : Fin n) :
    ∃ j' : Fin n, (curveEncloses (f ∘ γ) j' ↔ curveEncloses γ j) := by
  rcases hf with ⟨fExt, hfExt, _, _, _, _, _⟩
  -- Since fExt restricts to a bijection of {0..n-1}ᶜ, fExt maps {0..n-1} into {0..n-1}
  have hfix_set : ∃ j' : Fin n, fExt (j.val : ℂ) = (j'.val : ℂ) := by
    by_contra hno
    push Not at hno
    let p : PuncturedSphere n := ⟨fExt (j.val : ℂ), hno⟩
    have hp := hfExt (f.symm p)
    rw [f.apply_symm_apply] at hp
    have hinj := fExt.injective hp
    exact (f.symm p).2 j hinj
  rcases hfix_set with ⟨j', hj'⟩
  refine ⟨j', ?_⟩
  -- fExt restricts to a homeomorphism between ℂ \ range γ and ℂ \ range (f ∘ γ), proper at ∞
  have hrange : Set.range (fun t => ((f ∘ γ) t).1) = fExt '' Set.range (fun t => (γ t).1) := by
    ext w; simp only [Set.mem_range, Set.mem_image, Function.comp_apply]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨(γ t).1, ⟨t, rfl⟩, hfExt (γ t)⟩
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, (hfExt (γ t)).symm⟩
  -- Properness of homeomorphism fExt : ℂ ≃ₜ ℂ (preimage of closed ball is compact hence bounded)
  have hprop_fwd : ∀ R : ℝ, ∃ R' : ℝ, ∀ w : ℂ, R' < ‖w‖ → R < ‖fExt w‖ := fun R => by
    have hcomp : IsCompact (fExt.symm '' Metric.closedBall (0 : ℂ) R) :=
      (isCompact_closedBall 0 R).image fExt.symm.continuous
    rcases hcomp.isBounded.subset_closedBall (0 : ℂ) with ⟨R', hR'⟩
    refine ⟨R', fun w hw => ?_⟩
    by_contra hle; push Not at hle
    have hmem : w ∈ fExt.symm '' Metric.closedBall (0 : ℂ) R :=
      ⟨fExt w, by simpa [Metric.mem_closedBall] using hle, fExt.symm_apply_apply w⟩
    have := hR' hmem; simp [Metric.mem_closedBall] at this; linarith
  have hprop_bwd : ∀ R : ℝ, ∃ R' : ℝ, ∀ w : ℂ, R' < ‖w‖ → R < ‖fExt.symm w‖ := fun R => by
    have hcomp : IsCompact (fExt '' Metric.closedBall (0 : ℂ) R) :=
      (isCompact_closedBall 0 R).image fExt.continuous
    rcases hcomp.isBounded.subset_closedBall (0 : ℂ) with ⟨R', hR'⟩
    refine ⟨R', fun w hw => ?_⟩
    by_contra hle; push Not at hle
    have hmem : w ∈ fExt '' Metric.closedBall (0 : ℂ) R :=
      ⟨fExt.symm w, by simpa [Metric.mem_closedBall] using hle, fExt.apply_symm_apply w⟩
    have := hR' hmem; simp [Metric.mem_closedBall] at this; linarith
  let U := {z : ℂ // z ∉ Set.range (fun t => (γ t).1)}
  let U' := {z : ℂ // z ∉ Set.range (fun t => ((f ∘ γ) t).1)}
  have htoU : ∀ z : U, fExt z.1 ∉ Set.range (fun t => ((f ∘ γ) t).1) := fun z hmem => by
    rw [hrange] at hmem; rcases hmem with ⟨w, hw, heq⟩; exact z.2 (fExt.injective heq ▸ hw)
  have hinvU : ∀ z : U', fExt.symm z.1 ∉ Set.range (fun t => (γ t).1) := fun z hw => by
    have h1 : fExt (fExt.symm z.1) ∈ fExt '' Set.range (fun t => (γ t).1) := ⟨fExt.symm z.1, hw, rfl⟩
    rw [fExt.apply_symm_apply, ← hrange] at h1
    exact z.2 h1
  let eU : U ≃ₜ U' :=
    { toFun := fun z => ⟨fExt z.1, htoU z⟩
      invFun := fun z => ⟨fExt.symm z.1, hinvU z⟩
      left_inv := fun z => Subtype.ext (fExt.symm_apply_apply z.1)
      right_inv := fun z => Subtype.ext (fExt.apply_symm_apply z.1)
      continuous_toFun := Continuous.subtype_mk (fExt.continuous.comp continuous_subtype_val) htoU
      continuous_invFun := Continuous.subtype_mk (fExt.symm.continuous.comp continuous_subtype_val) hinvU }
  constructor
  · intro hEnc hj R
    rcases hprop_bwd R with ⟨R', hR'⟩
    have hj'm : (j'.val : ℂ) ∉ Set.range (fun t => ((f ∘ γ) t).1) := by
      intro hmem; rw [← hj', hrange] at hmem; rcases hmem with ⟨w, hw, heq⟩; exact hj (fExt.injective heq ▸ hw)
    rcases hEnc hj'm R' with ⟨w', hw', hnot⟩
    refine ⟨fExt.symm w', hR' w' hw', fun hw hjoin => ?_⟩
    have hw'm : w' ∉ Set.range (fun t => ((f ∘ γ) t).1) := by
      intro hmem; rw [hrange] at hmem; rcases hmem with ⟨u, hu, heq⟩; exact hw (by rw [← heq, fExt.symm_apply_apply]; exact hu)
    apply hnot hw'm
    have hj_img : eU ⟨(j.val : ℂ), hj⟩ = ⟨(j'.val : ℂ), hj'm⟩ := Subtype.ext hj'
    have hw_img : eU ⟨fExt.symm w', hw⟩ = ⟨w', hw'm⟩ := Subtype.ext (fExt.apply_symm_apply w')
    rcases hjoin with ⟨p, _⟩
    have hjoin' : JoinedIn (Set.univ : Set U') (eU ⟨(j.val : ℂ), hj⟩) (eU ⟨fExt.symm w', hw⟩) :=
      ⟨p.map eU.continuous, fun _ => trivial⟩
    rwa [hj_img, hw_img] at hjoin'
  · intro hEnc hj'm R
    rcases hprop_fwd R with ⟨R', hR'⟩
    have hj : (j.val : ℂ) ∉ Set.range (fun t => (γ t).1) := fun h => by
      apply hj'm; rw [← hj', hrange]; exact ⟨_, h, rfl⟩
    rcases hEnc hj R' with ⟨w, hw, hnot⟩
    refine ⟨fExt w, hR' w hw, fun hw' hjoin => ?_⟩
    have hwm : w ∉ Set.range (fun t => (γ t).1) := fun h =>
      hw' (by rw [hrange]; exact ⟨w, h, rfl⟩)
    apply hnot hwm
    have hj_img : eU.symm ⟨(j'.val : ℂ), hj'm⟩ = ⟨(j.val : ℂ), hj⟩ :=
      Subtype.ext (show fExt.symm (j'.val : ℂ) = (j.val : ℂ) by rw [← hj', fExt.symm_apply_apply])
    have hw_img : eU.symm ⟨fExt w, hw'⟩ = ⟨w, hwm⟩ := Subtype.ext (fExt.symm_apply_apply w)
    rcases hjoin with ⟨p, _⟩
    have hjoin' : JoinedIn (Set.univ : Set U) (eU.symm ⟨(j'.val : ℂ), hj'm⟩) (eU.symm ⟨fExt w, hw'⟩) :=
      ⟨p.map eU.symm.continuous, fun _ => trivial⟩
    rwa [hj_img, hw_img] at hjoin'

lemma isEssentialCurve_comp {n : ℕ} (f : PuncturedSphere n ≃ₜ PuncturedSphere n)
    (hf : IsOrientPresFixInf f) {γ : Circle → PuncturedSphere n} (hγ : IsEssentialCurve γ) :
    IsEssentialCurve (f ∘ γ) := by
  rcases hγ with ⟨hEmb, ⟨j₁, j₂, hne, h1, h2⟩, ⟨j₃, h3⟩⟩
  refine ⟨f.isEmbedding.comp hEmb, ?_, ?_⟩
  · rcases hf with ⟨fExt, hfExt, _, _, _, _, _⟩
    have hperm : ∀ j : Fin n, ∃! j' : Fin n, fExt (j.val : ℂ) = (j'.val : ℂ) := fun j => by
      have hex : ∃ j' : Fin n, fExt (j.val : ℂ) = (j'.val : ℂ) := by
        by_contra hno; push Not at hno
        have hp := hfExt (f.symm ⟨fExt (j.val : ℂ), hno⟩)
        rw [f.apply_symm_apply] at hp
        exact (f.symm ⟨fExt (j.val : ℂ), hno⟩).2 j (fExt.injective hp)
      rcases hex with ⟨j', hj'⟩
      refine ⟨j', hj', fun j'' hj'' => Fin.ext (by exact_mod_cast (hj''.symm.trans hj'))⟩
    have hbij : ∀ a b : Fin n, a ≠ b →
        ∀ a' b' : Fin n, fExt (a.val : ℂ) = (a'.val : ℂ) → fExt (b.val : ℂ) = (b'.val : ℂ) → a' ≠ b' :=
      fun a b hab a' b' ha hb heq => hab (Fin.ext (by
        have : (a.val : ℂ) = (b.val : ℂ) := fExt.injective (ha.trans ((congrArg (fun k : Fin n => (k.val : ℂ)) heq).trans hb.symm))
        exact_mod_cast this))
    have hEncl_iff : ∀ (j j' : Fin n), fExt (j.val : ℂ) = (j'.val : ℂ) →
        (curveEncloses (f ∘ γ) j' ↔ curveEncloses γ j) := by
      intro j j' hj'
      have hrange : Set.range (fun t => ((f ∘ γ) t).1) = fExt '' Set.range (fun t => (γ t).1) := by
        ext w; simp only [Set.mem_range, Set.mem_image, Function.comp_apply]
        constructor
        · rintro ⟨t, rfl⟩; exact ⟨(γ t).1, ⟨t, rfl⟩, hfExt (γ t)⟩
        · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, (hfExt (γ t)).symm⟩
      have hprop_fwd : ∀ R : ℝ, ∃ R' : ℝ, ∀ w : ℂ, R' < ‖w‖ → R < ‖fExt w‖ := fun R => by
        rcases ((isCompact_closedBall (0 : ℂ) R).image fExt.symm.continuous).isBounded.subset_closedBall 0 with ⟨R', hR'⟩
        refine ⟨R', fun w hw => ?_⟩; by_contra hle; push Not at hle
        have := hR' ⟨fExt w, by simpa [Metric.mem_closedBall] using hle, fExt.symm_apply_apply w⟩
        simp [Metric.mem_closedBall] at this; linarith
      have hprop_bwd : ∀ R : ℝ, ∃ R' : ℝ, ∀ w : ℂ, R' < ‖w‖ → R < ‖fExt.symm w‖ := fun R => by
        rcases ((isCompact_closedBall (0 : ℂ) R).image fExt.continuous).isBounded.subset_closedBall 0 with ⟨R', hR'⟩
        refine ⟨R', fun w hw => ?_⟩; by_contra hle; push Not at hle
        have := hR' ⟨fExt.symm w, by simpa [Metric.mem_closedBall] using hle, fExt.apply_symm_apply w⟩
        simp [Metric.mem_closedBall] at this; linarith
      let U := {z : ℂ // z ∉ Set.range (fun t => (γ t).1)}
      let U' := {z : ℂ // z ∉ Set.range (fun t => ((f ∘ γ) t).1)}
      have htoU : ∀ z : U, fExt z.1 ∉ Set.range (fun t => ((f ∘ γ) t).1) := fun z hmem => by
        rw [hrange] at hmem; rcases hmem with ⟨w, hw, heq⟩; exact z.2 (fExt.injective heq ▸ hw)
      have hinvU : ∀ z : U', fExt.symm z.1 ∉ Set.range (fun t => (γ t).1) := fun z hw => by
        have h1 : fExt (fExt.symm z.1) ∈ fExt '' Set.range (fun t => (γ t).1) := ⟨fExt.symm z.1, hw, rfl⟩
        rw [fExt.apply_symm_apply, ← hrange] at h1
        exact z.2 h1
      let eU : U ≃ₜ U' :=
        { toFun := fun z => ⟨fExt z.1, htoU z⟩
          invFun := fun z => ⟨fExt.symm z.1, hinvU z⟩
          left_inv := fun z => Subtype.ext (fExt.symm_apply_apply z.1)
          right_inv := fun z => Subtype.ext (fExt.apply_symm_apply z.1)
          continuous_toFun := Continuous.subtype_mk (fExt.continuous.comp continuous_subtype_val) htoU
          continuous_invFun := Continuous.subtype_mk (fExt.symm.continuous.comp continuous_subtype_val) hinvU }
      constructor
      · intro hEnc hj R
        rcases hprop_bwd R with ⟨R', hR'⟩
        have hj'm : (j'.val : ℂ) ∉ Set.range (fun t => ((f ∘ γ) t).1) := by
          intro hmem; rw [← hj', hrange] at hmem; rcases hmem with ⟨w, hw, heq⟩; exact hj (fExt.injective heq ▸ hw)
        rcases hEnc hj'm R' with ⟨w', hw', hnot⟩
        refine ⟨fExt.symm w', hR' w' hw', fun hw hjoin => ?_⟩
        have hw'm : w' ∉ Set.range (fun t => ((f ∘ γ) t).1) := by
          intro hmem; rw [hrange] at hmem; rcases hmem with ⟨u, hu, heq⟩; exact hw (by rw [← heq, fExt.symm_apply_apply]; exact hu)
        apply hnot hw'm
        have hj_img : eU ⟨(j.val : ℂ), hj⟩ = ⟨(j'.val : ℂ), hj'm⟩ := Subtype.ext hj'
        have hw_img : eU ⟨fExt.symm w', hw⟩ = ⟨w', hw'm⟩ := Subtype.ext (fExt.apply_symm_apply w')
        rcases hjoin with ⟨p, _⟩
        have hjoin' : JoinedIn (Set.univ : Set U') (eU ⟨(j.val : ℂ), hj⟩) (eU ⟨fExt.symm w', hw⟩) :=
          ⟨p.map eU.continuous, fun _ => trivial⟩
        rwa [hj_img, hw_img] at hjoin'
      · intro hEnc hj'm R
        rcases hprop_fwd R with ⟨R', hR'⟩
        have hj : (j.val : ℂ) ∉ Set.range (fun t => (γ t).1) := fun h =>
          hj'm (by rw [← hj', hrange]; exact ⟨_, h, rfl⟩)
        rcases hEnc hj R' with ⟨w, hw, hnot⟩
        refine ⟨fExt w, hR' w hw, fun hw' hjoin => ?_⟩
        have hwm : w ∉ Set.range (fun t => (γ t).1) := fun h => hw' (by rw [hrange]; exact ⟨w, h, rfl⟩)
        apply hnot hwm
        have hj_img : eU.symm ⟨(j'.val : ℂ), hj'm⟩ = ⟨(j.val : ℂ), hj⟩ :=
          Subtype.ext (show fExt.symm (j'.val : ℂ) = (j.val : ℂ) by rw [← hj', fExt.symm_apply_apply])
        have hw_img : eU.symm ⟨fExt w, hw'⟩ = ⟨w, hwm⟩ := Subtype.ext (fExt.symm_apply_apply w)
        rcases hjoin with ⟨p, _⟩
        have hjoin' : JoinedIn (Set.univ : Set U) (eU.symm ⟨(j'.val : ℂ), hj'm⟩) (eU.symm ⟨fExt w, hw'⟩) :=
          ⟨p.map eU.symm.continuous, fun _ => trivial⟩
        rwa [hj_img, hw_img] at hjoin'
    rcases (hperm j₁).exists with ⟨k₁, hk₁⟩
    rcases (hperm j₂).exists with ⟨k₂, hk₂⟩
    exact ⟨k₁, k₂, hbij j₁ j₂ hne k₁ k₂ hk₁ hk₂, (hEncl_iff j₁ k₁ hk₁).mpr h1, (hEncl_iff j₂ k₂ hk₂).mpr h2⟩
  · rcases curveEncloses_homeo f hf γ j₃ with ⟨j₃', hj₃'⟩
    exact ⟨j₃', fun h => h3 (hj₃'.mp h)⟩

lemma curveIsotopic_refl {n : ℕ} (γ : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ}) :
    CurveIsotopic γ γ :=
  ⟨Homeomorph.refl _, Homeomorph.refl Circle, isotopicFixInf_refl (isOrientPresFixInf_refl n), fun _ => rfl⟩

lemma curveIsotopic_symm {n : ℕ} {γ₁ γ₂ : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ}}
    (h : CurveIsotopic γ₁ γ₂) : CurveIsotopic γ₂ γ₁ := by
  rcases h with ⟨f, φ, hf, heq⟩
  refine ⟨f.symm, φ.symm, ?_, fun z => ?_⟩
  · simpa using isotopicFixInf_inv hf
  · apply f.injective; rw [f.apply_symm_apply, heq, φ.apply_symm_apply]

lemma curveIsotopic_trans {n : ℕ} {γ₁ γ₂ γ₃ : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ}}
    (h1 : CurveIsotopic γ₁ γ₂) (h2 : CurveIsotopic γ₂ γ₃) : CurveIsotopic γ₁ γ₃ := by
  rcases h1 with ⟨f₁, φ₁, hf₁, heq₁⟩
  rcases h2 with ⟨f₂, φ₂, hf₂, heq₂⟩
  refine ⟨f₁.trans f₂, φ₁.trans φ₂, ?_, fun z => by simp [Homeomorph.trans_apply, heq₁, heq₂]⟩
  have h12 := isotopicFixInf_comp hf₂ hf₁
  have hrefl : (Homeomorph.refl (PuncturedSphere n)).trans (Homeomorph.refl _) = Homeomorph.refl _ :=
    Homeomorph.ext fun _ => rfl
  rwa [hrefl] at h12

lemma curve_eq_iff {n : ℕ} (γ₁ γ₂ : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ}) :
    (Quot.mk _ γ₁ : Curve n) = Quot.mk _ γ₂ ↔ CurveIsotopic γ₁ γ₂ := by
  constructor
  · intro h
    exact quot_exact ⟨curveIsotopic_refl, curveIsotopic_symm, curveIsotopic_trans⟩ h
  · exact Quot.sound

lemma modActCurve_mk {n : ℕ}
    (f : {f : PuncturedSphere n ≃ₜ PuncturedSphere n // IsOrientPresFixInf f})
    (γ : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ}) :
    modActCurve (Quot.mk _ f) (Quot.mk _ γ) =
      Quot.mk _ ⟨f.1 ∘ γ.1, isEssentialCurve_comp f.1 f.2 γ.2⟩ := by
  unfold modActCurve
  have hex : ∃ c' : Curve n, ∃ (f' : {f : PuncturedSphere n ≃ₜ PuncturedSphere n // IsOrientPresFixInf f})
      (γ₁ γ' : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ}),
      Quot.mk _ f' = (Quot.mk _ f : ModGroup n) ∧
      Quot.mk _ γ₁ = (Quot.mk _ γ : Curve n) ∧ Quot.mk _ γ' = c' ∧ ∀ z, f'.1 (γ₁.1 z) = γ'.1 z :=
    ⟨Quot.mk _ ⟨f.1 ∘ γ.1, isEssentialCurve_comp f.1 f.2 γ.2⟩, f, γ,
      ⟨f.1 ∘ γ.1, isEssentialCurve_comp f.1 f.2 γ.2⟩, rfl, rfl, rfl, fun _ => rfl⟩
  rw [dif_pos hex]
  rcases Classical.choose_spec hex with ⟨f', γ₁, γ', hf', hγ₁, hc', heq⟩
  rw [← hc', curve_eq_iff]
  rw [modGroup_eq_iff] at hf'
  rw [curve_eq_iff] at hγ₁
  rcases hγ₁ with ⟨hIso, φ, hhIso, hφ⟩
  -- f'.1 ∘ γ₁.1 = γ'.1 and hIso ∘ γ₁.1 = γ.1 ∘ φ, so (f.1 ∘ hIso ∘ f'.1⁻¹) maps γ'.1 to (f.1 ∘ γ.1) ∘ φ.
  refine ⟨f'.1.symm.trans (hIso.trans f.1), φ, ?_, fun z => ?_⟩
  · have h1 := isotopicFixInf_comp (isotopicFixInf_comp hf' hhIso) (isotopicFixInf_inv (isotopicFixInf_refl f'.2))
    have h2 : f'.1.symm.trans ((Homeomorph.refl _).trans f'.1) = Homeomorph.refl _ :=
      Homeomorph.ext fun x => by simp
    rwa [h2] at h1
  · simp only [Homeomorph.trans_apply, ← heq, f'.1.symm_apply_apply, hφ, Function.comp_apply]

lemma modActCurve_one {n : ℕ} (c : Curve n) : modActCurve (1 : ModGroup n) c = c := by
  refine Quot.inductionOn c fun γ => ?_
  change modActCurve (modOne n) (Quot.mk _ γ) = Quot.mk _ γ
  unfold modOne; rw [modActCurve_mk]
  congr 1

lemma modActCurve_mul {n : ℕ} (g₁ g₂ : ModGroup n) (c : Curve n) :
    modActCurve (g₁ * g₂) c = modActCurve g₁ (modActCurve g₂ c) := by
  refine Quot.inductionOn g₁ fun f₁ => Quot.inductionOn g₂ fun f₂ => Quot.inductionOn c fun γ => ?_
  change modActCurve (modMul (Quot.mk _ f₁) (Quot.mk _ f₂)) (Quot.mk _ γ) = _
  rw [modMul_mk, modActCurve_mk, modActCurve_mk, modActCurve_mk]
  congr 1

lemma modActCurve_iterate {n : ℕ} (g : ModGroup n) (k : ℕ) (c : Curve n) :
    (modActCurve g)^[k] c = modActCurve (g ^ k) c := by
  induction k with
  | zero => simp [modActCurve_one]
  | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ', modActCurve_mul]

lemma geomInter_modActCurve {n : ℕ} (g : ModGroup n) (a b : Curve n) :
    geomInter (modActCurve g a) (modActCurve g b) = geomInter a b := by
  refine Quot.inductionOn g fun f => ?_
  unfold geomInter
  congr 1; ext k; simp only [Set.mem_setOf_eq]
  constructor
  · rintro ⟨γ₁, γ₂, h1, h2, hfin, hcard⟩
    let γ₁' : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ} :=
      ⟨f.1.symm ∘ γ₁.1, isEssentialCurve_comp f.1.symm (isOrientPresFixInf_symm f.2) γ₁.2⟩
    let γ₂' : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ} :=
      ⟨f.1.symm ∘ γ₂.1, isEssentialCurve_comp f.1.symm (isOrientPresFixInf_symm f.2) γ₂.2⟩
    refine ⟨γ₁', γ₂', ?_, ?_, ?_, ?_⟩
    · have := congrArg (modActCurve (Quot.mk _ f)⁻¹) h1
      rw [← modActCurve_mul, inv_mul_cancel, modActCurve_one, ← modInv_eq_inv, modInv_mk, modActCurve_mk] at this
      exact this
    · have := congrArg (modActCurve (Quot.mk _ f)⁻¹) h2
      rw [← modActCurve_mul, inv_mul_cancel, modActCurve_one, ← modInv_eq_inv, modInv_mk, modActCurve_mk] at this
      exact this
    · have heq : Set.range γ₁'.1 ∩ Set.range γ₂'.1 = f.1.symm '' (Set.range γ₁.1 ∩ Set.range γ₂.1) := by
        rw [Set.image_inter f.1.symm.injective, Set.range_comp, Set.range_comp]
      rw [heq]; exact hfin.image _
    · have heq : Set.range γ₁'.1 ∩ Set.range γ₂'.1 = f.1.symm '' (Set.range γ₁.1 ∩ Set.range γ₂.1) := by
        rw [Set.image_inter f.1.symm.injective, Set.range_comp, Set.range_comp]
      rw [heq, Nat.card_image_of_injective f.1.symm.injective, hcard]
  · rintro ⟨γ₁, γ₂, h1, h2, hfin, hcard⟩
    let γ₁' : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ} :=
      ⟨f.1 ∘ γ₁.1, isEssentialCurve_comp f.1 f.2 γ₁.2⟩
    let γ₂' : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ} :=
      ⟨f.1 ∘ γ₂.1, isEssentialCurve_comp f.1 f.2 γ₂.2⟩
    refine ⟨γ₁', γ₂', ?_, ?_, ?_, ?_⟩
    · rw [← h1, modActCurve_mk]
    · rw [← h2, modActCurve_mk]
    · have heq : Set.range γ₁'.1 ∩ Set.range γ₂'.1 = f.1 '' (Set.range γ₁.1 ∩ Set.range γ₂.1) := by
        rw [Set.image_inter f.1.injective, Set.range_comp, Set.range_comp]
      rw [heq]; exact hfin.image _
    · have heq : Set.range γ₁'.1 ∩ Set.range γ₂'.1 = f.1 '' (Set.range γ₁.1 ∩ Set.range γ₂.1) := by
        rw [Set.image_inter f.1.injective, Set.range_comp, Set.range_comp]
      rw [heq, Nat.card_image_of_injective f.1.injective, hcard]

lemma curveGraph_adj_modActCurve {n : ℕ} (g : ModGroup n) {a b : Curve n} :
    (CurveGraph n).Adj (modActCurve g a) (modActCurve g b) ↔ (CurveGraph n).Adj a b := by
  have hinj : Function.Injective (modActCurve g) := fun x y h => by
    have := congrArg (modActCurve g⁻¹) h
    simpa [← modActCurve_mul, modActCurve_one] using this
  simp only [CurveGraph, ne_eq, hinj.eq_iff, geomInter_modActCurve]

lemma curveGraph_dist_modActCurve {n : ℕ} (g : ModGroup n) (a b : Curve n) :
    (CurveGraph n).dist (modActCurve g a) (modActCurve g b) = (CurveGraph n).dist a b := by
  let iso : CurveGraph n ≃g CurveGraph n :=
    { toFun := modActCurve g
      invFun := modActCurve g⁻¹
      left_inv := fun c => by rw [← modActCurve_mul, inv_mul_cancel, modActCurve_one]
      right_inv := fun c => by rw [← modActCurve_mul, mul_inv_cancel, modActCurve_one]
      map_rel_iff' := curveGraph_adj_modActCurve g }
  exact simpleGraph_dist_iso iso a b

/-- Continuous action of `ModGroup n` on `ProjCurveFunc n`. -/
noncomputable def modActProj {n : ℕ} (g : ModGroup n) : ProjCurveFunc n → ProjCurveFunc n :=
  Quot.lift (fun f => Quot.mk _ ⟨fun c => f.1 (modActCurve g⁻¹ c), fun c => f.2 _⟩) (by
    intro f₁ f₂ ⟨r, hr, heq⟩
    exact Quot.sound ⟨r, hr, fun c => heq _⟩)

lemma continuous_modActProj {n : ℕ} (g : ModGroup n) : Continuous (modActProj g) := by
  refine continuous_quot_lift _ ?_
  have h1 : Continuous (fun f : {h : Curve n → ℝ // ∀ c, 0 ≤ h c} =>
      (⟨fun c => f.1 (modActCurve g⁻¹ c), fun c => f.2 _⟩ : {h : Curve n → ℝ // ∀ c, 0 ≤ h c})) := by
    refine Continuous.subtype_mk (continuous_pi fun c => ?_) _
    exact (continuous_apply (modActCurve g⁻¹ c)).comp continuous_subtype_val
  exact continuous_quot_mk.comp h1

lemma modActProj_one {n : ℕ} (p : ProjCurveFunc n) : modActProj (1 : ModGroup n) p = p := by
  refine Quot.inductionOn p fun f => ?_
  change Quot.mk (ProjFuncRel n) ⟨fun c => f.1 (modActCurve (1 : ModGroup n)⁻¹ c), fun c => f.2 _⟩ =
    Quot.mk (ProjFuncRel n) f
  simp [modActCurve_one]

lemma modActProj_mul {n : ℕ} (g₁ g₂ : ModGroup n) (p : ProjCurveFunc n) :
    modActProj (g₁ * g₂) p = modActProj g₁ (modActProj g₂ p) := by
  refine Quot.inductionOn p fun f => ?_
  change Quot.mk (ProjFuncRel n) ⟨fun c => f.1 (modActCurve (g₁ * g₂)⁻¹ c), fun c => f.2 _⟩ =
    Quot.mk (ProjFuncRel n) ⟨fun c => f.1 (modActCurve g₂⁻¹ (modActCurve g₁⁻¹ c)), fun c => f.2 _⟩
  simp [mul_inv_rev, modActCurve_mul]

lemma modActProj_curveToProj {n : ℕ} (g : ModGroup n) (a : Curve n) :
    modActProj g (curveToProj a) = curveToProj (modActCurve g a) := by
  change Quot.mk (ProjFuncRel n) ⟨fun c => (geomInter a (modActCurve g⁻¹ c) : ℝ), fun _ => Nat.cast_nonneg _⟩ =
    Quot.mk (ProjFuncRel n) ⟨fun c => (geomInter (modActCurve g a) c : ℝ), fun _ => Nat.cast_nonneg _⟩
  congr 1; apply Subtype.ext; funext c; dsimp only
  rw [← geomInter_modActCurve g a (modActCurve g⁻¹ c), ← modActCurve_mul, mul_inv_cancel, modActCurve_one]

lemma modActPMF_val {n : ℕ} (g : ModGroup n) (F : PMF n) :
    (modActPMF g F).1 = modActProj g F.1 := by
  -- Construct F' : PMF n with F'.1 = modActProj g F.1
  have hne0 : modActProj g F.1 ≠ zeroProjFunc n := by
    intro h0
    apply F.2.1
    have h1 := congrArg (modActProj g⁻¹) h0
    rw [← modActProj_mul, inv_mul_cancel, modActProj_one] at h1
    rw [h1]; rfl
  have hcl : modActProj g F.1 ∈ closure (Set.range (curveToProj (n := n))) := by
    have h1 : modActProj g F.1 ∈ modActProj g '' closure (Set.range (curveToProj (n := n))) :=
      ⟨F.1, F.2.2, rfl⟩
    have h2 := image_closure_subset_closure_image (continuous_modActProj g) h1
    refine closure_mono ?_ h2
    rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨modActCurve g c, (modActProj_curveToProj g c).symm⟩
  let F' : PMF n := ⟨modActProj g F.1, hne0, hcl⟩
  unfold modActPMF
  rcases Quot.exists_rep F.1 with ⟨f, hf⟩
  have hex : ∃ F'' : PMF n, ∃ f₁ f₂, Quot.mk _ f₁ = F.1 ∧ Quot.mk _ f₂ = F''.1 ∧
      ∀ c, f₂.1 c = f₁.1 (modActCurve (modInv g) c) :=
    ⟨F', f, ⟨fun c => f.1 (modActCurve g⁻¹ c), fun c => f.2 _⟩, hf, by
      show Quot.mk _ _ = modActProj g F.1; rw [← hf]; rfl, fun _ => rfl⟩
  rw [dif_pos hex]
  rcases Classical.choose_spec hex with ⟨f₁, f₂, hf₁, hf₂, heq⟩
  rw [← hf₂]
  have hproj_eq : Quot.mk (ProjFuncRel n) f₂ = modActProj g (Quot.mk (ProjFuncRel n) f₁) := by
    change Quot.mk _ f₂ = Quot.mk _ ⟨fun c => f₁.1 (modActCurve g⁻¹ c), _⟩
    congr 1; apply Subtype.ext; funext c; exact heq c
  rw [hproj_eq, hf₁]

lemma modActPMF_one {n : ℕ} (F : PMF n) : modActPMF (1 : ModGroup n) F = F :=
  Subtype.ext (by rw [modActPMF_val, modActProj_one])

lemma modActPMF_mul {n : ℕ} (g₁ g₂ : ModGroup n) (F : PMF n) :
    modActPMF (g₁ * g₂) F = modActPMF g₁ (modActPMF g₂ F) :=
  Subtype.ext (by rw [modActPMF_val, modActPMF_val, modActPMF_val, modActProj_mul])

lemma isMinimalPMF_modActPMF {n : ℕ} (g : ModGroup n) {F : PMF n} (hF : IsMinimalPMF F) :
    IsMinimalPMF (modActPMF g F) := by
  intro f hf c
  rw [modActPMF_val] at hf
  rcases Quot.exists_rep F.1 with ⟨f₀, hf₀⟩
  rw [← hf₀] at hf
  have hrel : ProjFuncRel n f ⟨fun b => f₀.1 (modActCurve g⁻¹ b), fun b => f₀.2 _⟩ :=
    quot_exact
      ⟨fun _ => ⟨1, one_pos, fun _ => by simp⟩,
       fun ⟨r, hr, h⟩ => ⟨r⁻¹, inv_pos.mpr hr, fun x => by
         rw [h x, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]⟩,
       fun ⟨r₁, hr₁, h₁⟩ ⟨r₂, hr₂, h₂⟩ => ⟨r₂ * r₁, mul_pos hr₂ hr₁, fun x => by
         rw [h₂ x, h₁ x, mul_assoc]⟩⟩ hf
  rcases hrel with ⟨r, hr, heq⟩
  have hnz := hF f₀ hf₀ (modActCurve g⁻¹ c)
  intro hc0
  have := heq c
  rw [hc0, mul_zero] at this
  exact hnz this

lemma isPseudoAnosov_conj {n : ℕ} (g f : ModGroup n) (hf : IsPseudoAnosov f) :
    IsPseudoAnosov (g * f * g⁻¹) := by
  constructor
  · rintro ⟨k, hk, hpow⟩
    rw [iterate_modMul_one, conj_pow, modOne_eq_one] at hpow
    have hfk : f ^ k = 1 := by
      have := congrArg (fun x => g⁻¹ * x * g) hpow
      simpa [mul_assoc] using this
    exact hf.1 ⟨k, hk, by rw [iterate_modMul_one, hfk, modOne_eq_one]⟩
  · rintro ⟨S, hSne, hdisj, hinv⟩
    refine hf.2 ⟨S.image (modActCurve g⁻¹), hSne.image _, ?_, ?_⟩
    · intro a ha b hb hne
      rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
      rcases Finset.mem_image.mp hb with ⟨b', hb', rfl⟩
      rw [geomInter_modActCurve]
      exact hdisj a' ha' b' hb' (fun h => hne (by rw [h]))
    · intro a ha
      rcases Finset.mem_image.mp ha with ⟨a', ha', rfl⟩
      refine Finset.mem_image.mpr ⟨modActCurve (g * f * g⁻¹) a', hinv a' ha', ?_⟩
      simp [← modActCurve_mul, mul_assoc, modActCurve_one]

lemma isPseudoAnosov_inv {n : ℕ} {f : ModGroup n} (hf : IsPseudoAnosov f) :
    IsPseudoAnosov f⁻¹ := by
  constructor
  · rintro ⟨k, hk, hpow⟩
    rw [iterate_modMul_one, inv_pow, modOne_eq_one, inv_eq_one] at hpow
    exact hf.1 ⟨k, hk, by rw [iterate_modMul_one, hpow, modOne_eq_one]⟩
  · rintro ⟨S, hSne, hdisj, hinv⟩
    -- Since S is finite and modActCurve f⁻¹ is injective and maps S into S, it is surjective on S.
    have hinj : Set.InjOn (modActCurve f⁻¹) (S : Set (Curve n)) := fun a _ b _ h => by
      have := congrArg (modActCurve f) h
      simpa [← modActCurve_mul, modActCurve_one] using this
    have hsub : S.image (modActCurve f⁻¹) ⊆ S := fun x hx => by
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩; exact hinv a ha
    have heq : S.image (modActCurve f⁻¹) = S :=
      Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_image_of_injOn hinj])
    refine hf.2 ⟨S, hSne, hdisj, fun a ha => ?_⟩
    rw [← heq] at ha
    rcases Finset.mem_image.mp ha with ⟨b, hb, hba⟩
    have : modActCurve f a = b := by
      rw [← hba, ← modActCurve_mul, mul_inv_cancel, modActCurve_one]
    rwa [this]

/-- Needed to let `ModGroup n` act on `Arc n`. -/
lemma isEssentialArc_comp {n : ℕ} (f : PuncturedSphere n ≃ₜ PuncturedSphere n)
    (hf : IsOrientPresFixInf f) {α : Set.Ioo (0 : ℝ) 1 → PuncturedSphere n} (hα : IsEssentialArc α) :
    IsEssentialArc (f ∘ α) := by
  rcases hα with ⟨hEmb, hEnd0, hEnd1⟩
  rcases hf with ⟨fExt, hfExt, _, _, _, _, _⟩
  have hprop_fwd : ∀ R : ℝ, ∃ R' : ℝ, ∀ w : ℂ, R' < ‖w‖ → R < ‖fExt w‖ := fun R => by
    rcases ((isCompact_closedBall (0 : ℂ) R).image fExt.symm.continuous).isBounded.subset_closedBall 0 with ⟨R', hR'⟩
    refine ⟨R', fun w hw => ?_⟩; by_contra hle; push Not at hle
    have := hR' ⟨fExt w, by simpa [Metric.mem_closedBall] using hle, fExt.symm_apply_apply w⟩
    simp [Metric.mem_closedBall] at this; linarith
  have hTend_inf : ∀ {l : Filter (Set.Ioo (0 : ℝ) 1)},
      Filter.Tendsto (fun t => ‖(α t).1‖) l Filter.atTop →
      Filter.Tendsto (fun t => ‖((f ∘ α) t).1‖) l Filter.atTop := by
    intro l hl
    rw [Filter.tendsto_atTop]
    intro R
    rcases hprop_fwd R with ⟨R', hR'⟩
    filter_upwards [hl.eventually (Filter.eventually_gt_atTop R')] with t ht
    have h1 : ((f ∘ α) t).1 = fExt (α t).1 := (hfExt (α t)).symm
    rw [h1]; exact (hR' _ ht).le
  refine ⟨f.isEmbedding.comp hEmb, hTend_inf hEnd0, ?_⟩
  rcases hEnd1 with ⟨j, hj⟩ | ⟨hInf1, j₁, j₂, h₁, h₂, hnot⟩
  · left
    have hex : ∃ j' : Fin n, fExt (j.val : ℂ) = (j'.val : ℂ) := by
      by_contra hno; push Not at hno
      have hp := hfExt (f.symm ⟨fExt (j.val : ℂ), hno⟩)
      rw [f.apply_symm_apply] at hp
      exact (f.symm ⟨fExt (j.val : ℂ), hno⟩).2 j (fExt.injective hp)
    rcases hex with ⟨j', hj'⟩
    refine ⟨j', ?_⟩
    have heq : (fun t => ((f ∘ α) t).1) = fun t => fExt (α t).1 := funext fun t => (hfExt (α t)).symm
    rw [heq, ← hj']
    exact (fExt.continuous.tendsto _).comp hj
  · right
    refine ⟨hTend_inf hInf1, ?_⟩
    have hperm : ∀ j : Fin n, ∃ j' : Fin n, fExt (j.val : ℂ) = (j'.val : ℂ) := fun j => by
      by_contra hno; push Not at hno
      have hp := hfExt (f.symm ⟨fExt (j.val : ℂ), hno⟩)
      rw [f.apply_symm_apply] at hp
      exact (f.symm ⟨fExt (j.val : ℂ), hno⟩).2 j (fExt.injective hp)
    rcases hperm j₁ with ⟨j₁', hj₁'⟩
    rcases hperm j₂ with ⟨j₂', hj₂'⟩
    have hrange : Set.range (fun t => ((f ∘ α) t).1) = fExt '' Set.range (fun t => (α t).1) := by
      ext w; simp only [Set.mem_range, Set.mem_image, Function.comp_apply]
      constructor
      · rintro ⟨t, rfl⟩; exact ⟨(α t).1, ⟨t, rfl⟩, hfExt (α t)⟩
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩; exact ⟨t, (hfExt (α t)).symm⟩
    have h₁' : (j₁'.val : ℂ) ∉ Set.range (fun t => ((f ∘ α) t).1) := by
      rw [← hj₁', hrange]; rintro ⟨w, hw, heq⟩; exact h₁ (fExt.injective heq ▸ hw)
    have h₂' : (j₂'.val : ℂ) ∉ Set.range (fun t => ((f ∘ α) t).1) := by
      rw [← hj₂', hrange]; rintro ⟨w, hw, heq⟩; exact h₂ (fExt.injective heq ▸ hw)
    refine ⟨j₁', j₂', h₁', h₂', fun hjoin => hnot ?_⟩
    let U := {z : ℂ // z ∉ Set.range (fun t => (α t).1)}
    let U' := {z : ℂ // z ∉ Set.range (fun t => ((f ∘ α) t).1)}
    let eInv : U' → U := fun z => ⟨fExt.symm z.1, fun hw => by
      have h1 : fExt (fExt.symm z.1) ∈ fExt '' Set.range (fun t => (α t).1) := ⟨_, hw, rfl⟩
      rw [fExt.apply_symm_apply, ← hrange] at h1
      exact z.2 h1⟩
    have heInv_cont : Continuous eInv := Continuous.subtype_mk (fExt.symm.continuous.comp continuous_subtype_val) _
    rcases hjoin with ⟨p, _⟩
    have hp1 : eInv ⟨(j₁'.val : ℂ), h₁'⟩ = ⟨(j₁.val : ℂ), h₁⟩ :=
      Subtype.ext (show fExt.symm (j₁'.val : ℂ) = (j₁.val : ℂ) by rw [← hj₁', fExt.symm_apply_apply])
    have hp2 : eInv ⟨(j₂'.val : ℂ), h₂'⟩ = ⟨(j₂.val : ℂ), h₂⟩ :=
      Subtype.ext (show fExt.symm (j₂'.val : ℂ) = (j₂.val : ℂ) by rw [← hj₂', fExt.symm_apply_apply])
    have hjoin' : JoinedIn (Set.univ : Set U) (eInv ⟨(j₁'.val : ℂ), h₁'⟩) (eInv ⟨(j₂'.val : ℂ), h₂'⟩) :=
      ⟨p.map heInv_cont, fun _ => trivial⟩
    rwa [hp1, hp2] at hjoin'

lemma arcIsotopic_refl {n : ℕ} (α : {α : Set.Ioo (0 : ℝ) 1 → PuncturedSphere n // IsEssentialArc α}) :
    ArcIsotopic α α :=
  ⟨Homeomorph.refl _, Homeomorph.refl _, isotopicFixInf_refl (isOrientPresFixInf_refl n), fun _ => rfl⟩

lemma arcIsotopic_symm {n : ℕ} {α₁ α₂ : {α : Set.Ioo (0 : ℝ) 1 → PuncturedSphere n // IsEssentialArc α}}
    (h : ArcIsotopic α₁ α₂) : ArcIsotopic α₂ α₁ := by
  rcases h with ⟨f, φ, hf, heq⟩
  refine ⟨f.symm, φ.symm, by simpa using isotopicFixInf_inv hf, fun t => ?_⟩
  apply f.injective; rw [f.apply_symm_apply, heq, φ.apply_symm_apply]

lemma arcIsotopic_trans {n : ℕ} {α₁ α₂ α₃ : {α : Set.Ioo (0 : ℝ) 1 → PuncturedSphere n // IsEssentialArc α}}
    (h1 : ArcIsotopic α₁ α₂) (h2 : ArcIsotopic α₂ α₃) : ArcIsotopic α₁ α₃ := by
  rcases h1 with ⟨f₁, φ₁, hf₁, heq₁⟩
  rcases h2 with ⟨f₂, φ₂, hf₂, heq₂⟩
  refine ⟨f₁.trans f₂, φ₁.trans φ₂, ?_, fun t => by simp [Homeomorph.trans_apply, heq₁, heq₂]⟩
  have h12 := isotopicFixInf_comp hf₂ hf₁
  have hrefl : (Homeomorph.refl (PuncturedSphere n)).trans (Homeomorph.refl _) = Homeomorph.refl _ :=
    Homeomorph.ext fun _ => rfl
  rwa [hrefl] at h12

lemma arc_eq_iff {n : ℕ} (α₁ α₂ : {α : Set.Ioo (0 : ℝ) 1 → PuncturedSphere n // IsEssentialArc α}) :
    (Quot.mk _ α₁ : Arc n) = Quot.mk _ α₂ ↔ ArcIsotopic α₁ α₂ := by
  constructor
  · intro h
    exact quot_exact ⟨arcIsotopic_refl, arcIsotopic_symm, arcIsotopic_trans⟩ h
  · exact Quot.sound

lemma modActArc_mk {n : ℕ}
    (f : {f : PuncturedSphere n ≃ₜ PuncturedSphere n // IsOrientPresFixInf f})
    (α : {α : Set.Ioo (0 : ℝ) 1 → PuncturedSphere n // IsEssentialArc α}) :
    modActArc (Quot.mk _ f) (Quot.mk _ α) =
      Quot.mk _ ⟨f.1 ∘ α.1, isEssentialArc_comp f.1 f.2 α.2⟩ := by
  unfold modActArc
  have hex : ∃ v' : Arc n, ∃ (f' : {f : PuncturedSphere n ≃ₜ PuncturedSphere n // IsOrientPresFixInf f})
      (α₁ α' : {α : Set.Ioo (0 : ℝ) 1 → PuncturedSphere n // IsEssentialArc α}),
      Quot.mk _ f' = (Quot.mk _ f : ModGroup n) ∧
      Quot.mk _ α₁ = (Quot.mk _ α : Arc n) ∧ Quot.mk _ α' = v' ∧ ∀ t, f'.1 (α₁.1 t) = α'.1 t :=
    ⟨Quot.mk _ ⟨f.1 ∘ α.1, isEssentialArc_comp f.1 f.2 α.2⟩, f, α,
      ⟨f.1 ∘ α.1, isEssentialArc_comp f.1 f.2 α.2⟩, rfl, rfl, rfl, fun _ => rfl⟩
  rw [dif_pos hex]
  rcases Classical.choose_spec hex with ⟨f', α₁, α', hf', hα₁, hv', heq⟩
  rw [← hv', arc_eq_iff]
  rw [modGroup_eq_iff] at hf'
  rw [arc_eq_iff] at hα₁
  rcases hα₁ with ⟨hIso, φ, hhIso, hφ⟩
  refine ⟨f'.1.symm.trans (hIso.trans f.1), φ, ?_, fun t => ?_⟩
  · have h1 := isotopicFixInf_comp (isotopicFixInf_comp hf' hhIso) (isotopicFixInf_inv (isotopicFixInf_refl f'.2))
    have h2 : f'.1.symm.trans ((Homeomorph.refl _).trans f'.1) = Homeomorph.refl _ :=
      Homeomorph.ext fun x => by simp
    rwa [h2] at h1
  · simp only [Homeomorph.trans_apply, ← heq, f'.1.symm_apply_apply, hφ, Function.comp_apply]

lemma modActArc_one {n : ℕ} (v : Arc n) : modActArc (1 : ModGroup n) v = v := by
  refine Quot.inductionOn v fun α => ?_
  change modActArc (modOne n) (Quot.mk _ α) = Quot.mk _ α
  unfold modOne; rw [modActArc_mk]
  congr 1

lemma modActArc_mul {n : ℕ} (g₁ g₂ : ModGroup n) (v : Arc n) :
    modActArc (g₁ * g₂) v = modActArc g₁ (modActArc g₂ v) := by
  refine Quot.inductionOn g₁ fun f₁ => Quot.inductionOn g₂ fun f₂ => Quot.inductionOn v fun α => ?_
  change modActArc (modMul (Quot.mk _ f₁) (Quot.mk _ f₂)) (Quot.mk _ α) = _
  rw [modMul_mk, modActArc_mk, modActArc_mk, modActArc_mk]
  congr 1

lemma modActArc_iterate {n : ℕ} (g : ModGroup n) (k : ℕ) (v : Arc n) :
    (modActArc g)^[k] v = modActArc (g ^ k) v := by
  induction k with
  | zero => simp [modActArc_one]
  | succ k ih => rw [Function.iterate_succ_apply', ih, pow_succ', modActArc_mul]

lemma arcGraph_adj_modActArc {n : ℕ} (g : ModGroup n) {u v : Arc n} :
    (ArcGraph n).Adj (modActArc g u) (modActArc g v) ↔ (ArcGraph n).Adj u v := by
  refine Quot.inductionOn g fun f => ?_
  have hinj : Function.Injective (modActArc (Quot.mk _ f)) := fun x y h => by
    have := congrArg (modActArc (Quot.mk _ f)⁻¹) h
    simpa [← modActArc_mul, modActArc_one] using this
  simp only [ArcGraph, ne_eq, hinj.eq_iff]
  constructor
  · rintro ⟨hne, α, β, hα, hβ, hdisj⟩
    refine ⟨hne, ⟨f.1.symm ∘ α.1, isEssentialArc_comp f.1.symm (isOrientPresFixInf_symm f.2) α.2⟩,
      ⟨f.1.symm ∘ β.1, isEssentialArc_comp f.1.symm (isOrientPresFixInf_symm f.2) β.2⟩, ?_, ?_, ?_⟩
    · have := congrArg (modActArc (Quot.mk _ f)⁻¹) hα
      rw [← modActArc_mul, inv_mul_cancel, modActArc_one, ← modInv_eq_inv, modInv_mk, modActArc_mk] at this
      exact this
    · have := congrArg (modActArc (Quot.mk _ f)⁻¹) hβ
      rw [← modActArc_mul, inv_mul_cancel, modActArc_one, ← modInv_eq_inv, modInv_mk, modActArc_mk] at this
      exact this
    · rw [Set.range_comp, Set.range_comp]; exact Set.disjoint_image_of_injective f.1.symm.injective hdisj
  · rintro ⟨hne, α, β, hα, hβ, hdisj⟩
    refine ⟨hne, ⟨f.1 ∘ α.1, isEssentialArc_comp f.1 f.2 α.2⟩,
      ⟨f.1 ∘ β.1, isEssentialArc_comp f.1 f.2 β.2⟩, ?_, ?_, ?_⟩
    · rw [← hα, modActArc_mk]
    · rw [← hβ, modActArc_mk]
    · rw [Set.range_comp, Set.range_comp]; exact Set.disjoint_image_of_injective f.1.injective hdisj

lemma arcGraph_dist_modActArc {n : ℕ} (g : ModGroup n) (u v : Arc n) :
    (ArcGraph n).dist (modActArc g u) (modActArc g v) = (ArcGraph n).dist u v := by
  let iso : ArcGraph n ≃g ArcGraph n :=
    { toFun := modActArc g
      invFun := modActArc g⁻¹
      left_inv := fun v => by rw [← modActArc_mul, inv_mul_cancel, modActArc_one]
      right_inv := fun v => by rw [← modActArc_mul, mul_inv_cancel, modActArc_one]
      map_rel_iff' := arcGraph_adj_modActArc g }
  exact simpleGraph_dist_iso iso u v

/-! ## 3. General properties of `stableTransLen` on connected graphs -/

lemma stableTransLen_nonneg {V : Type} (G : SimpleGraph V) (act : V → V) (x : V) :
    0 ≤ stableTransLen G act x := by
  unfold stableTransLen
  apply Real.sInf_nonneg
  rintro r ⟨k, hk, rfl⟩
  positivity

lemma stableTransLen_le_div {V : Type} (G : SimpleGraph V) (act : V → V) (x : V)
    {k : ℕ} (hk : 1 ≤ k) :
    stableTransLen G act x ≤ (G.dist x (act^[k] x) : ℝ) / k := by
  unfold stableTransLen
  have hbdd : BddBelow {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ r = (G.dist x (act^[j] x) : ℝ) / j} :=
    ⟨0, fun r hr => by rcases hr with ⟨j, _, rfl⟩; positivity⟩
  exact csInf_le hbdd ⟨k, hk, rfl⟩

lemma le_stableTransLen {V : Type} (G : SimpleGraph V) (act : V → V) (x : V) {c : ℝ}
    (hc : ∀ k : ℕ, 1 ≤ k → c ≤ (G.dist x (act^[k] x) : ℝ) / k) :
    c ≤ stableTransLen G act x := by
  unfold stableTransLen
  have hne : {r : ℝ | ∃ j : ℕ, 1 ≤ j ∧ r = (G.dist x (act^[j] x) : ℝ) / j}.Nonempty :=
    ⟨(G.dist x (act x) : ℝ) / 1, 1, le_rfl, by simp⟩
  apply le_csInf hne
  rintro r ⟨k, hk, rfl⟩
  exact hc k hk

lemma dist_iterate_subadd {V : Type} {G : SimpleGraph V} (hConn : G.Connected)
    (act : V → V) (hDist : ∀ a b, G.dist (act a) (act b) = G.dist a b) (x : V) (m k : ℕ) :
    G.dist x (act^[m * k] x) ≤ m * G.dist x (act^[k] x) := by
  have hDistIter : ∀ j a b, G.dist (act^[j] a) (act^[j] b) = G.dist a b := by
    intro j; induction j with
    | zero => intro _ _; rfl
    | succ j ih => intro a b; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hDist, ih]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, add_comm, Function.iterate_add_apply]
    calc G.dist x (act^[k] (act^[m * k] x))
        ≤ G.dist x (act^[k] x) + G.dist (act^[k] x) (act^[k] (act^[m * k] x)) :=
          hConn.dist_triangle
      _ = G.dist x (act^[k] x) + G.dist x (act^[m * k] x) := by rw [hDistIter]
      _ ≤ G.dist x (act^[k] x) + m * G.dist x (act^[k] x) := Nat.add_le_add_left ih _
      _ = (m + 1) * G.dist x (act^[k] x) := by ring

lemma stableTransLen_basepoint_indep {V : Type} {G : SimpleGraph V} (hConn : G.Connected)
    (act : V → V) (hDist : ∀ a b, G.dist (act a) (act b) = G.dist a b) (x y : V) :
    stableTransLen G act x = stableTransLen G act y := by
  have hDistIter : ∀ j a b, G.dist (act^[j] a) (act^[j] b) = G.dist a b := by
    intro j; induction j with
    | zero => intro _ _; rfl
    | succ j ih => intro a b; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hDist, ih]
  have hle : ∀ a b : V, stableTransLen G act a ≤ stableTransLen G act b := by
    intro a b
    apply le_stableTransLen
    intro k hk
    -- Show τ(a) ≤ (d(b, f^k b) / k) + 2 d(a, b) / (m k) for all m ≥ 1.
    by_contra hlt; push Not at hlt
    set ε := stableTransLen G act a - (G.dist b (act^[k] b) : ℝ) / k
    have hε : 0 < ε := sub_pos.mpr hlt
    obtain ⟨m, hm⟩ := exists_nat_gt (2 * (G.dist a b : ℝ) / (ε * k))
    let m' := max m 1
    have hm1 : 1 ≤ m' := le_max_right m 1
    have hmk : 1 ≤ m' * k := Nat.mul_pos hm1 hk
    have htri : G.dist a (act^[m' * k] a) ≤ G.dist b (act^[m' * k] b) + 2 * G.dist a b := by
      have h1 := hConn.dist_triangle (u := a) (v := b) (w := act^[m' * k] a)
      have h2 := hConn.dist_triangle (u := b) (v := act^[m' * k] b) (w := act^[m' * k] a)
      have h3 : G.dist (act^[m' * k] b) (act^[m' * k] a) = G.dist a b := by
        rw [hDistIter, SimpleGraph.dist_comm]
      omega
    have hsub := dist_iterate_subadd hConn act hDist b m' k
    have htau := stableTransLen_le_div G act a hmk
    have hm'pos : (0 : ℝ) < m' := by positivity
    have hkpos : (0 : ℝ) < k := by positivity
    have h1 : stableTransLen G act a ≤ (G.dist b (act^[k] b) : ℝ) / k + 2 * (G.dist a b : ℝ) / (m' * k) := by
      calc stableTransLen G act a
          ≤ (G.dist a (act^[m' * k] a) : ℝ) / (m' * k : ℕ) := htau
        _ ≤ ((m' * G.dist b (act^[k] b) + 2 * G.dist a b : ℕ) : ℝ) / (m' * k : ℕ) := by
            gcongr; exact_mod_cast (htri.trans (Nat.add_le_add_right hsub _))
        _ = (G.dist b (act^[k] b) : ℝ) / k + 2 * (G.dist a b : ℝ) / (m' * k) := by
            push_cast; field_simp [hm'pos.ne', hkpos.ne']
    have h2 : 2 * (G.dist a b : ℝ) / (m' * k) < ε := by
      have hm'gt : 2 * (G.dist a b : ℝ) / (ε * k) < m' := lt_of_lt_of_le hm (by exact_mod_cast le_max_left m 1)
      rw [div_lt_iff₀ (mul_pos hε hkpos)] at hm'gt
      rw [div_lt_iff₀ (mul_pos hm'pos hkpos)]
      nlinarith
    linarith
  exact le_antisymm (hle x y) (hle y x)

lemma stableTransLen_curve_conj {n : ℕ} (hConn : (CurveGraph n).Connected)
    (g f : ModGroup n) (x : Curve n) :
    stableTransLen (CurveGraph n) (modActCurve (g * f * g⁻¹)) x =
      stableTransLen (CurveGraph n) (modActCurve f) x := by
  rw [stableTransLen_basepoint_indep hConn (modActCurve (g * f * g⁻¹))
    (curveGraph_dist_modActCurve _) x (modActCurve g x)]
  unfold stableTransLen
  congr 1; ext r; simp only [Set.mem_setOf_eq]
  refine exists_congr fun k => and_congr_right fun _ => ?_
  rw [modActCurve_iterate, modActCurve_iterate, conj_pow, ← modActCurve_mul,
    mul_assoc, mul_assoc, inv_mul_cancel, mul_one, modActCurve_mul, curveGraph_dist_modActCurve]

lemma stableTransLen_curve_inv {n : ℕ} (hConn : (CurveGraph n).Connected)
    (f : ModGroup n) (x : Curve n) :
    stableTransLen (CurveGraph n) (modActCurve f⁻¹) x =
      stableTransLen (CurveGraph n) (modActCurve f) x := by
  unfold stableTransLen
  congr 1; ext r; simp only [Set.mem_setOf_eq]
  refine exists_congr fun k => and_congr_right fun _ => ?_
  rw [modActCurve_iterate, modActCurve_iterate, inv_pow]
  have h1 : (CurveGraph n).dist x (modActCurve (f ^ k)⁻¹ x) =
      (CurveGraph n).dist (modActCurve (f ^ k) x) x := by
    rw [← curveGraph_dist_modActCurve (f ^ k) x (modActCurve (f ^ k)⁻¹ x),
      ← modActCurve_mul, mul_inv_cancel, modActCurve_one]
  rw [h1, SimpleGraph.dist_comm]

/-! ## 4. Lemma 2.0: Positive translation length on the Farey graph `CurveGraph 3` -/

private lemma fareySlope_eq_iff (a b : {w : ℤ × ℤ // Int.gcd w.1 w.2 = 1}) :
    (Quot.mk _ a : FareySlope) = Quot.mk _ b ↔ FareySlopeRel a b := by
  constructor
  · intro h
    refine quot_exact (r := FareySlopeRel) ⟨fun _ => Or.inl rfl, ?_, ?_⟩ h
    · intro x y hab
      rcases hab with h1 | h1
      · exact Or.inl h1.symm
      · right; apply Prod.ext <;> simp [h1]
    · intro x y z h1 h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact Or.inl (h1.trans h2)
      · exact Or.inr (h1.trans h2)
      · right; rw [h1, h2]
      · left; rw [h1, h2]; simp
  · intro h; exact Quot.sound h

lemma fareyDet_mk (u v : {w : ℤ × ℤ // Int.gcd w.1 w.2 = 1}) :
    fareyDet (Quot.mk _ u) (Quot.mk _ v) = (u.1.1 * v.1.2 - u.1.2 * v.1.1).natAbs := by
  unfold fareyDet
  have hset : {k : ℕ | ∃ u' v', Quot.mk _ u' = (Quot.mk _ u : FareySlope) ∧
      Quot.mk _ v' = (Quot.mk _ v : FareySlope) ∧ (u'.1.1 * v'.1.2 - u'.1.2 * v'.1.1).natAbs = k} =
      {(u.1.1 * v.1.2 - u.1.2 * v.1.1).natAbs} := by
    ext k; simp only [Set.mem_setOf_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u', v', hu', hv', rfl⟩
      rcases (fareySlope_eq_iff u' u).mp hu' with h1 | h1 <;> rcases (fareySlope_eq_iff v' v).mp hv' with h2 | h2
      · rw [h1, h2]
      · rw [h1, h2]; dsimp; rw [show u.1.1 * -v.1.2 - u.1.2 * -v.1.1 = -(u.1.1 * v.1.2 - u.1.2 * v.1.1) by ring, Int.natAbs_neg]
      · rw [h1, h2]; dsimp; rw [show -u.1.1 * v.1.2 - -u.1.2 * v.1.1 = -(u.1.1 * v.1.2 - u.1.2 * v.1.1) by ring, Int.natAbs_neg]
      · rw [h1, h2]; dsimp; congr 1; ring
    · rintro rfl; exact ⟨u, v, rfl, rfl, rfl⟩
  rw [hset, csInf_singleton]

lemma sl2ActFarey_mk {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : A.det = 1)
    (u : {w : ℤ × ℤ // Int.gcd w.1 w.2 = 1}) :
    let v1 := A 0 0 * u.1.1 + A 0 1 * u.1.2
    let v2 := A 1 0 * u.1.1 + A 1 1 * u.1.2
    ∃ hv : Int.gcd v1 v2 = 1, sl2ActFarey A (Quot.mk _ u) = Quot.mk _ ⟨(v1, v2), hv⟩ := by
  intro v1 v2
  have hdet' : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdet
  have hv : Int.gcd v1 v2 = 1 := by
    apply Nat.eq_one_of_dvd_one
    rw [← u.2]
    refine Nat.dvd_gcd ?_ ?_
    · have hu1 : u.1.1 = A 1 1 * v1 - A 0 1 * v2 := by dsimp [v1, v2]; linear_combination -u.1.1 * hdet'
      have h1 : (Int.gcd v1 v2 : ℤ) ∣ v1 := Int.gcd_dvd_left v1 v2
      have h2 : (Int.gcd v1 v2 : ℤ) ∣ v2 := Int.gcd_dvd_right v1 v2
      have hdvd : (Int.gcd v1 v2 : ℤ) ∣ u.1.1 := by rw [hu1]; exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
      exact Int.natCast_dvd.mp hdvd
    · have hu2 : u.1.2 = -A 1 0 * v1 + A 0 0 * v2 := by dsimp [v1, v2]; linear_combination -u.1.2 * hdet'
      have h1 : (Int.gcd v1 v2 : ℤ) ∣ v1 := Int.gcd_dvd_left v1 v2
      have h2 : (Int.gcd v1 v2 : ℤ) ∣ v2 := Int.gcd_dvd_right v1 v2
      have hdvd : (Int.gcd v1 v2 : ℤ) ∣ u.1.2 := by rw [hu2]; exact dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right h2 _)
      exact Int.natCast_dvd.mp hdvd
  refine ⟨hv, ?_⟩
  unfold sl2ActFarey
  have hex : ∃ q : FareySlope, ∃ (u' v' : {w : ℤ × ℤ // Int.gcd w.1 w.2 = 1}),
      Quot.mk _ u' = (Quot.mk _ u : FareySlope) ∧ Quot.mk _ v' = q ∧
      v'.1.1 = A 0 0 * u'.1.1 + A 0 1 * u'.1.2 ∧ v'.1.2 = A 1 0 * u'.1.1 + A 1 1 * u'.1.2 :=
    ⟨Quot.mk _ ⟨(v1, v2), hv⟩, u, ⟨(v1, v2), hv⟩, rfl, rfl, rfl, rfl⟩
  rw [dif_pos hex]
  rcases Classical.choose_spec hex with ⟨u', v', hu', hq, hv'1, hv'2⟩
  rw [← hq]
  have heq_u : FareySlopeRel u' u := (fareySlope_eq_iff u' u).mp hu'
  apply Quot.sound
  rcases heq_u with h | h
  · left; apply Prod.ext
    · rw [hv'1, h]
    · rw [hv'2, h]
  · right; apply Prod.ext
    · rw [hv'1, h]; dsimp [v1]; ring
    · rw [hv'2, h]; dsimp [v2]; ring

set_option maxHeartbeats 2400000 in
/-- **Lemma 2.0**: Every pseudo-Anosov mapping class in `ModGroup 3` has strictly positive stable
translation length on the Farey graph `CurveGraph 3`. -/
lemma lemma_2_0_pos_trans_n3 (hSlopes : FourPuncturedSphereSlopes)
    (hPSL2 : FourPuncturedSpherePSL2) (hMM : MasurMinskyHyperbolic)
    (f : ModGroup 3) (hf : IsPseudoAnosov f) (x : Curve 3) :
    0 < stableTransLen (CurveGraph 3) (modActCurve f) x := by
  have hConn := (hMM 3 le_rfl).2.1
  rcases hPSL2 with ⟨φ, hdet, hmul, hfaith, hact⟩
  have hpow_φ : ∀ k : ℕ, φ (f ^ k) = (φ f) ^ k ∨ φ (f ^ k) = -((φ f) ^ k) := by
    intro k
    induction k with
    | zero =>
      -- φ 1 = ±1 since φ 1 * φ 1 = ± φ 1 and det = 1
      have h1 := hmul 1 1
      rw [modMul_eq_mul, one_mul] at h1
      have hdet1 : (φ 1) 0 0 * (φ 1) 1 1 - (φ 1) 0 1 * (φ 1) 1 0 = 1 := by
        simpa [Matrix.det_fin_two] using hdet 1
      let inv1 : Matrix (Fin 2) (Fin 2) ℤ := !![(φ 1) 1 1, -(φ 1) 0 1; -(φ 1) 1 0, (φ 1) 0 0]
      have hinv1 : inv1 * φ 1 = 1 := by
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [inv1, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
        · linear_combination hdet1
        · ring
        · ring
        · linear_combination hdet1
      simp only [pow_zero]
      rcases h1 with h | h
      · left; calc φ 1 = 1 * φ 1 := (one_mul _).symm
          _ = (inv1 * φ 1) * φ 1 := by rw [hinv1]
          _ = inv1 * (φ 1 * φ 1) := Matrix.mul_assoc _ _ _
          _ = inv1 * φ 1 := by rw [← h]
          _ = 1 := hinv1
      · right; calc φ 1 = 1 * φ 1 := (one_mul _).symm
          _ = (inv1 * φ 1) * φ 1 := by rw [hinv1]
          _ = inv1 * (φ 1 * φ 1) := Matrix.mul_assoc _ _ _
          _ = inv1 * (-(φ 1)) := by rw [(neg_eq_iff_eq_neg.mpr h).symm]
          _ = -(inv1 * φ 1) := Matrix.mul_neg _ _
          _ = -1 := by rw [hinv1]
    | succ k ih =>
      rw [pow_succ', ← modMul_eq_mul]
      rcases hmul f (f ^ k) with h | h <;> rcases ih with hk | hk
      · left; rw [h, hk, pow_succ']
      · right; rw [h, hk, mul_neg, pow_succ']
      · right; rw [h, hk, pow_succ']
      · left; rw [h, hk, mul_neg, neg_neg, pow_succ']
  let A₀ := φ f
  have hdetA₀ : A₀.det = 1 := hdet f
  -- Replace A₀ by -A₀ if trace < 0 so tr A ≥ 0
  let A : Matrix (Fin 2) (Fin 2) ℤ := if 0 ≤ A₀ 0 0 + A₀ 1 1 then A₀ else -A₀
  have hdetA : A.det = 1 := by
    dsimp only [A]; split_ifs
    · exact hdetA₀
    · rw [Matrix.det_neg, Fintype.card_fin]; simpa using hdetA₀
  have htr_nonneg : 0 ≤ A 0 0 + A 1 1 := by
    dsimp only [A]; split_ifs with h
    · exact h
    · simp only [Matrix.neg_apply]; omega
  have hA_sign : ∀ k : ℕ, φ (f ^ k) = A ^ k ∨ φ (f ^ k) = -(A ^ k) := by
    intro k
    have hneg_even : ∀ m : ℕ, (-A₀) ^ (m + m) = A₀ ^ (m + m) := fun m => by
      rw [← two_mul, pow_mul, pow_mul, neg_sq]
    have hneg_odd : ∀ m : ℕ, (-A₀) ^ (2 * m + 1) = -(A₀ ^ (2 * m + 1)) := fun m => by
      rw [pow_succ, pow_succ, pow_mul, pow_mul, neg_sq, mul_neg]
    rcases hpow_φ k with h | h
    · dsimp only [A]; split_ifs
      · exact Or.inl h
      · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · left; rw [hneg_even, h]
        · right; rw [hneg_odd, neg_neg, h]
    · dsimp only [A]; split_ifs
      · exact Or.inr h
      · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · right; rw [hneg_even, h]
        · left; rw [hneg_odd, h]
  have hact_pow : ∀ (k : ℕ) (p : FareySlope) (c : Curve 3),
      IsFareyCurve p c → IsFareyCurve (sl2ActFarey (A ^ k) p) (modActCurve (f ^ k) c) := by
    intro k p c hpc
    have h1 := hact (f ^ k) p c hpc
    have hneg_act : ∀ (M : Matrix (Fin 2) (Fin 2) ℤ), M.det = 1 →
        sl2ActFarey (-M) p = sl2ActFarey M p := fun M hM => by
      rcases Quot.exists_rep p with ⟨u, rfl⟩
      rcases sl2ActFarey_mk hM u with ⟨hv1, heq1⟩
      have hMneg : (-M).det = 1 := by rw [Matrix.det_neg, Fintype.card_fin]; simpa using hM
      rcases sl2ActFarey_mk hMneg u with ⟨hv2, heq2⟩
      rw [heq1, heq2]; apply Quot.sound; right; apply Prod.ext <;> simp <;> ring
    rcases hA_sign k with h | h
    · rwa [h] at h1
    · rw [h, hneg_act (A ^ k) (by rw [Matrix.det_pow, hdetA, one_pow])] at h1; exact h1
  -- Show tr A ≥ 3 (rules out 0, 1, 2 by ¬ IsPeriodicMod f and ¬ IsReducibleMod f)
  have htr_ge3 : 3 ≤ A 0 0 + A 1 1 := by
    have hCH : A ^ 2 - (A 0 0 + A 1 1) • A + 1 = 0 := by
      ext i j
      have hd : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdetA
      fin_cases i <;> fin_cases j <;>
        simp only [pow_two, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
          Matrix.one_apply, Matrix.zero_apply, smul_eq_mul, Fin.sum_univ_two, Fin.isValue,
          ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq]
      · linear_combination -hd
      · ring
      · ring
      · linear_combination -hd
    have hA_even_pow : ∀ k : ℕ, A ^ k = 1 → φ (f ^ k) = 1 ∨ φ (f ^ k) = -1 := by
      intro k hAk
      rcases hA_sign k with h | h
      · left; exact h.trans hAk
      · right; rw [h, hAk]
    have htr_ne0 : A 0 0 + A 1 1 ≠ 0 := by
      intro h0
      have hA2 : A ^ 2 = -1 := by rw [h0, zero_smul, sub_zero] at hCH; exact eq_neg_of_add_eq_zero_left hCH
      have hA4 : A ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hA2]; simp
      exact hf.1 ⟨4, by omega, by rw [iterate_modMul_one, hfaith _ (hA_even_pow 4 hA4)]⟩
    have htr_ne1 : A 0 0 + A 1 1 ≠ 1 := by
      intro h1
      have hA2 : A ^ 2 = A - 1 := by
        rw [h1, one_smul] at hCH
        have := congrArg (· + (A - 1)) hCH; simpa [sub_eq_add_neg, add_assoc] using this
      have hA3 : A ^ 3 = -1 := by
        calc A ^ 3 = A ^ 2 * A := pow_succ A 2
          _ = (A - 1) * A := by rw [hA2]
          _ = A ^ 2 - A := by rw [sub_mul, one_mul, pow_two]
          _ = -1 := by rw [hA2]; abel
      have hA6 : A ^ 6 = 1 := by rw [show (6 : ℕ) = 3 * 2 from rfl, pow_mul, hA3]; simp
      exact hf.1 ⟨6, by omega, by rw [iterate_modMul_one, hfaith _ (hA_even_pow 6 hA6)]⟩
    have htr_ne2 : A 0 0 + A 1 1 ≠ 2 := by
      intro h2
      have hB : (A - 1) ^ 2 = 0 := by
        calc (A - 1) ^ 2 = A ^ 2 - (2 : ℤ) • A + 1 := by
              rw [pow_two, sub_mul, mul_sub, mul_one, one_mul, two_smul, ← pow_two]; abel
          _ = 0 := by rw [← h2]; exact hCH
      by_cases hA1 : A = 1
      · have hφ1 : φ f = 1 ∨ φ f = -1 := by
          dsimp only [A] at hA1; split_ifs at hA1
          · exact Or.inl hA1
          · exact Or.inr (neg_eq_iff_eq_neg.mp hA1)
        exact hf.1 ⟨1, le_rfl, by rw [iterate_modMul_one, pow_one, hfaith _ hφ1]⟩
      · -- A - 1 ≠ 0 and (A - 1)^2 = 0, so some nonzero column v of A - 1 satisfies A v = v!
        let B := A - 1
        have hBne : B ≠ 0 := sub_ne_zero.mpr hA1
        have hex_col : ∃ v : ℤ × ℤ, (v.1 ≠ 0 ∨ v.2 ≠ 0) ∧
            A 0 0 * v.1 + A 0 1 * v.2 = v.1 ∧ A 1 0 * v.1 + A 1 1 * v.2 = v.2 := by
          have hBmul : ∀ j : Fin 2, A 0 0 * B 0 j + A 0 1 * B 1 j = B 0 j ∧
              A 1 0 * B 0 j + A 1 1 * B 1 j = B 1 j := fun j => by
            have hB2 : B * B = 0 := by rwa [← pow_two]
            have h0 := congrFun (congrFun hB2 0) j
            have h1 := congrFun (congrFun hB2 1) j
            have hA00 : B 0 0 = A 0 0 - 1 := by simp [B]
            have hA01 : B 0 1 = A 0 1 := by simp [B]
            have hA10 : B 1 0 = A 1 0 := by simp [B]
            have hA11 : B 1 1 = A 1 1 - 1 := by simp [B]
            simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.zero_apply] at h0 h1
            rw [hA00, hA01] at h0; rw [hA10, hA11] at h1
            constructor <;> linarith
          by_cases hc0 : B 0 0 ≠ 0 ∨ B 1 0 ≠ 0
          · exact ⟨(B 0 0, B 1 0), hc0, hBmul 0⟩
          · push Not at hc0
            have hc1 : B 0 1 ≠ 0 ∨ B 1 1 ≠ 0 := by
              by_contra h; push Not at h; apply hBne
              ext i j; fin_cases i <;> fin_cases j <;> simp [hc0.1, hc0.2, h.1, h.2]
            exact ⟨(B 0 1, B 1 1), hc1, hBmul 1⟩
        rcases hex_col with ⟨⟨v1, v2⟩, hne0, hv1, hv2⟩
        let d : ℤ := (Int.gcd v1 v2 : ℤ)
        have hd_nat : 0 < Int.gcd v1 v2 := by
          rcases hne0 with h | h
          · exact Nat.pos_of_ne_zero (fun hg => h (Int.gcd_eq_zero_iff.mp hg).1)
          · exact Nat.pos_of_ne_zero (fun hg => h (Int.gcd_eq_zero_iff.mp hg).2)
        have hd_pos : 0 < d := Nat.cast_pos.mpr hd_nat
        have hdv1 : d ∣ v1 := Int.gcd_dvd_left v1 v2
        have hdv2 : d ∣ v2 := Int.gcd_dvd_right v1 v2
        let u1 := v1 / d
        let u2 := v2 / d
        have hu_gcd : Int.gcd u1 u2 = 1 := by
          have h1 : d * u1 = v1 := Int.mul_ediv_cancel' hdv1
          have h2 : d * u2 = v2 := Int.mul_ediv_cancel' hdv2
          have hg := Int.gcd_mul_left d u1 u2
          rw [h1, h2, Int.natAbs_natCast] at hg
          exact Nat.eq_of_mul_eq_mul_left hd_nat (by omega)
        let u : {w : ℤ × ℤ // Int.gcd w.1 w.2 = 1} := ⟨(u1, u2), hu_gcd⟩
        have hfix_p : sl2ActFarey A (Quot.mk _ u) = Quot.mk _ u := by
          rcases sl2ActFarey_mk hdetA u with ⟨_, heq⟩
          rw [heq]; apply Quot.sound; left; apply Prod.ext
          · apply mul_left_cancel₀ hd_pos.ne'
            have h1 : d * u1 = v1 := Int.mul_ediv_cancel' hdv1
            have h2 : d * u2 = v2 := Int.mul_ediv_cancel' hdv2
            linear_combination A 0 0 * h1 + A 0 1 * h2 + hv1 - h1
          · apply mul_left_cancel₀ hd_pos.ne'
            have h1 : d * u1 = v1 := Int.mul_ediv_cancel' hdv1
            have h2 : d * u2 = v2 := Int.mul_ediv_cancel' hdv2
            linear_combination A 1 0 * h1 + A 1 1 * h2 + hv2 - h2
        rcases (hSlopes.1 (Quot.mk _ u)).exists with ⟨c, hc⟩
        have hfc : modActCurve f c = c := by
          have h1 := hact_pow 1 (Quot.mk _ u) c hc
          rw [pow_one, pow_one, hfix_p] at h1
          exact (hSlopes.1 (Quot.mk _ u)).unique h1 hc
        exact hf.2 ⟨{c}, Finset.singleton_nonempty c, fun a ha b hb hne => by
          rw [Finset.mem_singleton] at ha hb; exact absurd (ha.trans hb.symm) hne,
          fun a ha => by rw [Finset.mem_singleton] at ha ⊢; rw [ha, hfc]⟩
    omega
  -- Now tr A ≥ 3, det A = 1. Show A 1 0 ≠ 0 and find a separating SL(2, ℤ) basis (e₀, e₁).
  set T : ℤ := A 0 0 + A 1 1
  have hA10 : A 1 0 ≠ 0 := by
    intro h0
    have hd : A 0 0 * A 1 1 = 1 := by
      have : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by simpa [Matrix.det_fin_two] using hdetA
      rw [h0, mul_zero, sub_zero] at this; exact this
    have h1 : A 0 0 = 1 ∧ A 1 1 = 1 ∨ A 0 0 = -1 ∧ A 1 1 = -1 := by
      have hdiv : A 0 0 ∣ 1 := ⟨A 1 1, hd.symm⟩
      rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdiv) with h | h
      · left; exact ⟨h, by rw [h, one_mul] at hd; exact hd⟩
      · right; exact ⟨h, by rw [h] at hd; linarith⟩
    rcases h1 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega
  -- Eigenvalues λ > 1 > λ⁻¹ > 0 with √(T² - 4) irrational
  set D : ℝ := ((T : ℝ) ^ 2 - 4)
  have hDpos : 0 < D := by
    have hT3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast htr_ge3
    dsimp [D]; nlinarith
  set sD : ℝ := Real.sqrt D
  have hsD_sq : sD ^ 2 = D := Real.sq_sqrt hDpos.le
  have hsD_pos : 0 < sD := Real.sqrt_pos.mpr hDpos
  have hsD_irr : ∀ p q : ℤ, q ≠ 0 → (p : ℝ) / (q : ℝ) ≠ sD := by
    intro p q hq heq
    have hsq : (p : ℝ) ^ 2 = (T ^ 2 - 4 : ℤ) * (q : ℝ) ^ 2 := by
      have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
      have h1 : (p : ℝ) = sD * (q : ℝ) := (div_eq_iff hq').mp heq
      calc (p : ℝ) ^ 2 = sD ^ 2 * (q : ℝ) ^ 2 := by rw [h1]; ring
        _ = D * (q : ℝ) ^ 2 := by rw [hsD_sq]
        _ = (T ^ 2 - 4 : ℤ) * (q : ℝ) ^ 2 := by push_cast [D]; ring
    have hZ : p ^ 2 = (T ^ 2 - 4) * q ^ 2 := by exact_mod_cast hsq
    let g := Int.gcd p q
    have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h => hq (Int.gcd_eq_zero_iff.mp h).2
    let p' := p / (g : ℤ)
    let q' := q / (g : ℤ)
    have hp' : (g : ℤ) * p' = p := Int.mul_ediv_cancel' (Int.gcd_dvd_left p q)
    have hq' : (g : ℤ) * q' = q := Int.mul_ediv_cancel' (Int.gcd_dvd_right p q)
    have hg_cop : Nat.Coprime p'.natAbs q'.natAbs := by
      have hgmul := Int.gcd_mul_left (g : ℤ) p' q'
      rw [hp', hq', Int.natAbs_natCast] at hgmul
      change Int.gcd p' q' = 1
      exact Nat.eq_of_mul_eq_mul_left hg_pos (by omega)
    have hZ' : p' ^ 2 = (T ^ 2 - 4) * q' ^ 2 := by
      have h1 : (g : ℤ) ^ 2 * p' ^ 2 = (g : ℤ) ^ 2 * ((T ^ 2 - 4) * q' ^ 2) := by
        calc (g : ℤ) ^ 2 * p' ^ 2 = ((g : ℤ) * p') ^ 2 := by ring
          _ = p ^ 2 := by rw [hp']
          _ = (T ^ 2 - 4) * ((g : ℤ) * q') ^ 2 := by rw [hq', hZ]
          _ = (g : ℤ) ^ 2 * ((T ^ 2 - 4) * q' ^ 2) := by ring
      exact mul_left_cancel₀ (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hg_pos.ne')) h1
    have hq'dvd : q'.natAbs ∣ p'.natAbs ^ 2 := by
      have h1 : q' ∣ p' ^ 2 := ⟨(T ^ 2 - 4) * q', by linear_combination hZ'⟩
      have h2 := Int.natAbs_dvd_natAbs.mpr h1
      simpa [Int.natAbs_pow] using h2
    have hq'1 : q'.natAbs = 1 :=
      Nat.eq_one_of_dvd_one ((hg_cop.symm.pow_right 2).dvd_of_dvd_mul_left (by simpa [pow_two] using hq'dvd))
    have hq'sq : q' ^ 2 = 1 := by
      have h1 : (q'.natAbs : ℤ) ^ 2 = 1 := by rw [hq'1]; norm_num
      rwa [Int.natAbs_sq] at h1
    rw [hq'sq, mul_one] at hZ'
    have hT3 : 3 ≤ T := htr_ge3
    have hTcast : (T.toNat : ℤ) = T := Int.toNat_of_nonneg (by omega)
    have hlt : p'.natAbs < T.toNat := by
      have h1 : (p'.natAbs : ℤ) ^ 2 < T ^ 2 := by rw [Int.natAbs_sq, hZ']; omega
      have h2 : (p'.natAbs : ℤ) < T := by nlinarith
      omega
    have hgt : T.toNat - 1 < p'.natAbs := by
      have h1 : (T - 1) ^ 2 < (p'.natAbs : ℤ) ^ 2 := by rw [Int.natAbs_sq, hZ']; nlinarith
      have h2 : T - 1 < (p'.natAbs : ℤ) := by nlinarith
      omega
    omega
  set lam : ℝ := ((T : ℝ) + sD) / 2
  set lami : ℝ := ((T : ℝ) - sD) / 2
  have hlam_gt1 : 1 < lam := by
    have hT3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast htr_ge3
    dsimp [lam]; nlinarith
  have hlami_pos : 0 < lami := by
    have hT3 : (3 : ℝ) ≤ (T : ℝ) := by exact_mod_cast htr_ge3
    have hlt : sD < (T : ℝ) := by nlinarith [hsD_sq]
    dsimp [lami]; linarith
  have hlam_mul : lam * lami = 1 := by
    dsimp [lam, lami]; nlinarith [hsD_sq]
  have hlam_add : lam + lami = (T : ℝ) := by dsimp [lam, lami]; ring
  -- Eigen-slopes m⁺ = (lam - A 1 1) / A 1 0 and m⁻ = (lami - A 1 1) / A 1 0
  set a10 : ℝ := (A 1 0 : ℝ)
  set a11 : ℝ := (A 1 1 : ℝ)
  have ha10 : a10 ≠ 0 := Int.cast_ne_zero.mpr hA10
  set mPlus : ℝ := (lam - a11) / a10
  set mMinus : ℝ := (lami - a11) / a10
  have hm_ne : mPlus ≠ mMinus := by
    intro h
    have := mul_right_cancel₀ (inv_ne_zero ha10) (by simpa [mPlus, mMinus, div_eq_mul_inv] using h)
    have : sD = 0 := by dsimp [lam, lami] at this; linarith
    linarith
  have hm_irr : ∀ (p q : ℤ), q ≠ 0 → (p : ℝ) / (q : ℝ) ≠ mPlus ∧ (p : ℝ) / (q : ℝ) ≠ mMinus := by
    intro p q hq
    have hq' : (q : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hq
    constructor
    · intro h
      have h1 : 2 * (p : ℝ) * a10 = ((T : ℝ) + sD - 2 * a11) * (q : ℝ) := by
        dsimp [mPlus, lam] at h; field_simp [hq', ha10] at h; linarith
      have h2 : ((2 * p * A 1 0 - (T - 2 * A 1 1) * q : ℤ) : ℝ) / (q : ℝ) = sD := by
        rw [div_eq_iff hq']; push_cast [a10, a11]; linarith
      exact hsD_irr _ q hq h2
    · intro h
      have h1 : 2 * (p : ℝ) * a10 = ((T : ℝ) - sD - 2 * a11) * (q : ℝ) := by
        dsimp [mMinus, lami] at h; field_simp [hq', ha10] at h; linarith
      have h2 : (((T - 2 * A 1 1) * q - 2 * p * A 1 0 : ℤ) : ℝ) / (q : ℝ) = sD := by
        rw [div_eq_iff hq']; push_cast [a10, a11]; linarith
      exact hsD_irr _ q hq h2
  -- Find minimal denominator q ≥ 1 with ∃ p : ℤ, min mPlus mMinus < p / q < max mPlus mMinus
  set lo := min mPlus mMinus
  set hi := max mPlus mMinus
  have hlohi : lo < hi := lt_of_le_of_ne (min_le_max) (by
    rcases le_total mPlus mMinus with h | h
    · simpa [lo, hi, min_eq_left h, max_eq_right h] using hm_ne
    · simpa [lo, hi, min_eq_right h, max_eq_left h] using hm_ne.symm)
  have hex_q : ∃ q : ℕ, 1 ≤ q ∧ ∃ p : ℤ, lo < (p : ℝ) / (q : ℝ) ∧ (p : ℝ) / (q : ℝ) < hi := by
    rcases exists_rat_btwn hlohi with ⟨r, hr1, hr2⟩
    exact ⟨r.den, r.den_pos, r.num, by simpa [Rat.cast_def] using hr1, by simpa [Rat.cast_def] using hr2⟩
  let q₀ : ℕ := Nat.find hex_q
  have hq₀_pos : 1 ≤ q₀ := (Nat.find_spec hex_q).1
  obtain ⟨p₀, hp₀1, hp₀2⟩ := (Nat.find_spec hex_q).2
  have hq₀_min : ∀ q : ℕ, 1 ≤ q → q < q₀ → ∀ p : ℤ, ¬ (lo < (p : ℝ) / (q : ℝ) ∧ (p : ℝ) / (q : ℝ) < hi) :=
    fun q hq1 hqlt p hp => Nat.find_min hex_q hqlt ⟨hq1, p, hp⟩
  have hgcd₀ : Int.gcd p₀ (q₀ : ℤ) = 1 := by
    by_contra hne
    set g := Int.gcd p₀ (q₀ : ℤ)
    have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h => by
      have := (Int.gcd_eq_zero_iff.mp h).2; omega
    have hg_gt1 : 1 < g := by omega
    have hq' : q₀ / g < q₀ := Nat.div_lt_self (by omega) hg_gt1
    have hgdvd_q : g ∣ q₀ := by
      have : (g : ℤ) ∣ (q₀ : ℤ) := Int.gcd_dvd_right p₀ (q₀ : ℤ)
      exact_mod_cast this
    have hq'_pos : 1 ≤ q₀ / g := Nat.div_pos (Nat.le_of_dvd (by omega) hgdvd_q) hg_pos
    have hgdvd_p : (g : ℤ) ∣ p₀ := Int.gcd_dvd_left p₀ (q₀ : ℤ)
    have hrat : ((p₀ / (g : ℤ) : ℤ) : ℝ) / ((q₀ / g : ℕ) : ℝ) = (p₀ : ℝ) / (q₀ : ℝ) := by
      have hp' : (g : ℤ) * (p₀ / (g : ℤ)) = p₀ := Int.mul_ediv_cancel' hgdvd_p
      have hq'' : g * (q₀ / g) = q₀ := Nat.mul_div_cancel' hgdvd_q
      have hgR : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
      have hqR : ((q₀ / g : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hq₀R : (q₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [div_eq_div_iff hqR hq₀R]
      have hpR : (g : ℝ) * ((p₀ / (g : ℤ) : ℤ) : ℝ) = (p₀ : ℝ) := by exact_mod_cast hp'
      have hqR' : (g : ℝ) * ((q₀ / g : ℕ) : ℝ) = (q₀ : ℝ) := by exact_mod_cast hq''
      apply mul_left_cancel₀ hgR
      linear_combination (q₀ : ℝ) * hpR - (p₀ : ℝ) * hqR'
    exact hq₀_min (q₀ / g) hq'_pos hq' (p₀ / (g : ℤ)) (by rw [hrat]; exact ⟨hp₀1, hp₀2⟩)
  -- Bézout gives (x₁, y₁) with p₀ * y₁ - q₀ * x₁ = 1 and 0 ≤ y₁ < q₀
  have hbez := Int.gcd_eq_gcd_ab p₀ (q₀ : ℤ)
  rw [hgcd₀] at hbez
  set aB := Int.gcdA p₀ (q₀ : ℤ)
  set bB := Int.gcdB p₀ (q₀ : ℤ)
  -- p₀ * aB + q₀ * bB = 1, so set y₁ = aB % q₀, x₁ = -(bB + (aB / q₀) * p₀)
  let y₁ : ℤ := aB % (q₀ : ℤ)
  let x₁ : ℤ := -(bB + (aB / (q₀ : ℤ)) * p₀)
  have hy₁_nn : 0 ≤ y₁ := Int.emod_nonneg aB (by omega)
  have hy₁_lt : y₁ < (q₀ : ℤ) := Int.emod_lt_of_pos aB (by omega)
  have hdet_e : p₀ * y₁ - (q₀ : ℤ) * x₁ = 1 := by
    have hdiv := Int.mul_ediv_add_emod aB (q₀ : ℤ)
    dsimp [x₁, y₁]
    linear_combination -hbez + p₀ * hdiv
  -- Use (p₀, q₀), (x₁, y₁) or (x₁, y₁), (-p₀, -q₀), so that the determinant is 1, v⁺ lies in strict Pos and v⁻ in Neg.
  have he_sep : ∃ (e₀ e₁ : ℤ × ℤ), e₀.1 * e₁.2 - e₀.2 * e₁.1 = 1 ∧
      ((mPlus * (e₁.2 : ℝ) - (e₁.1 : ℝ)) * ((e₀.1 : ℝ) - mPlus * (e₀.2 : ℝ))) > 0 ∧
      ((mMinus * (e₁.2 : ℝ) - (e₁.1 : ℝ)) * ((e₀.1 : ℝ) - mMinus * (e₀.2 : ℝ))) < 0 := by
    have hq₀R : (0 : ℝ) < (q₀ : ℝ) := by exact_mod_cast hq₀_pos
    have hsame : 0 < (mPlus * (y₁ : ℝ) - (x₁ : ℝ)) * (mMinus * (y₁ : ℝ) - (x₁ : ℝ)) := by
      by_cases hy0 : y₁ = 0
      · have hx1 : x₁ = -1 := by
          rw [hy0, mul_zero, zero_sub] at hdet_e
          have h1 : (q₀ : ℤ) * (-x₁) = 1 := by linarith
          have hq1 : (1 : ℤ) ≤ (q₀ : ℤ) := by exact_mod_cast hq₀_pos
          nlinarith
        rw [hy0, hx1]; simp only [Int.cast_zero, mul_zero, zero_sub, Int.cast_neg, Int.cast_one, neg_neg]
        norm_num
      · have hypos : (0 : ℝ) < (y₁ : ℝ) := by exact_mod_cast (show 0 < y₁ by omega)
        have hynat : 1 ≤ y₁.toNat ∧ y₁.toNat < q₀ := by omega
        have hycast : ((y₁.toNat : ℕ) : ℝ) = (y₁ : ℝ) := by
          exact_mod_cast Int.toNat_of_nonneg hy₁_nn
        have hnotbtwn := hq₀_min y₁.toNat hynat.1 hynat.2 x₁
        rw [hycast] at hnotbtwn
        have hne1 := (hm_irr x₁ y₁ hy0).1
        have hne2 := (hm_irr x₁ y₁ hy0).2
        have hor : (x₁ : ℝ) / (y₁ : ℝ) < lo ∨ hi < (x₁ : ℝ) / (y₁ : ℝ) := by
          by_contra h; push Not at h
          have hlt1 : lo < (x₁ : ℝ) / (y₁ : ℝ) := lt_of_le_of_ne h.1 (by
            rcases le_total mPlus mMinus with hm | hm
            · rw [show lo = mPlus from min_eq_left hm]; exact hne1.symm
            · rw [show lo = mMinus from min_eq_right hm]; exact hne2.symm)
          have hlt2 : (x₁ : ℝ) / (y₁ : ℝ) < hi := lt_of_le_of_ne h.2 (by
            rcases le_total mPlus mMinus with hm | hm
            · rw [show hi = mMinus from max_eq_right hm]; exact hne2
            · rw [show hi = mPlus from max_eq_left hm]; exact hne1)
          exact hnotbtwn ⟨hlt1, hlt2⟩
        rcases hor with hlt | hgt
        · have h1 : (x₁ : ℝ) < mPlus * (y₁ : ℝ) := (div_lt_iff₀ hypos).mp (lt_of_lt_of_le hlt (min_le_left _ _))
          have h2 : (x₁ : ℝ) < mMinus * (y₁ : ℝ) := (div_lt_iff₀ hypos).mp (lt_of_lt_of_le hlt (min_le_right _ _))
          nlinarith
        · have h1 : mPlus * (y₁ : ℝ) < (x₁ : ℝ) := (lt_div_iff₀ hypos).mp (lt_of_le_of_lt (le_max_left _ _) hgt)
          have h2 : mMinus * (y₁ : ℝ) < (x₁ : ℝ) := (lt_div_iff₀ hypos).mp (lt_of_le_of_lt (le_max_right _ _) hgt)
          nlinarith
    have hopp : ((p₀ : ℝ) - mPlus * (q₀ : ℝ)) * ((p₀ : ℝ) - mMinus * (q₀ : ℝ)) < 0 := by
      have h1 : lo * (q₀ : ℝ) < (p₀ : ℝ) := (lt_div_iff₀ hq₀R).mp hp₀1
      have h2 : (p₀ : ℝ) < hi * (q₀ : ℝ) := (div_lt_iff₀ hq₀R).mp hp₀2
      rcases le_total mPlus mMinus with hm | hm
      · rw [show lo = mPlus from min_eq_left hm] at h1
        rw [show hi = mMinus from max_eq_right hm] at h2
        nlinarith
      · rw [show lo = mMinus from min_eq_right hm] at h1
        rw [show hi = mPlus from max_eq_left hm] at h2
        nlinarith
    set Pplus := (mPlus * (y₁ : ℝ) - (x₁ : ℝ)) * ((p₀ : ℝ) - mPlus * (q₀ : ℝ))
    set Pminus := (mMinus * (y₁ : ℝ) - (x₁ : ℝ)) * ((p₀ : ℝ) - mMinus * (q₀ : ℝ))
    have hprod : Pplus * Pminus < 0 := by
      have : Pplus * Pminus = ((mPlus * (y₁ : ℝ) - (x₁ : ℝ)) * (mMinus * (y₁ : ℝ) - (x₁ : ℝ))) *
          (((p₀ : ℝ) - mPlus * (q₀ : ℝ)) * ((p₀ : ℝ) - mMinus * (q₀ : ℝ))) := by ring
      rw [this]; nlinarith
    by_cases hPp : 0 < Pplus
    · exact ⟨(p₀, q₀), (x₁, y₁), hdet_e, hPp, by dsimp only; change Pminus < 0; nlinarith⟩
    · -- Swap signs: e₀' = (x₁, y₁), e₁' = (-p₀, -q₀), det = x₁(-q₀) - y₁(-p₀) = p₀ y₁ - q₀ x₁ = 1!
      refine ⟨(x₁, y₁), (-p₀, -q₀), by dsimp; linarith, ?_, ?_⟩
      · have hne : Pplus < 0 := lt_of_le_of_ne (not_lt.mp hPp) (fun h => by rw [h, zero_mul] at hprod; exact lt_irrefl 0 hprod)
        have hEq : (mPlus * ((-q₀ : ℤ) : ℝ) - ((-p₀ : ℤ) : ℝ)) * ((x₁ : ℝ) - mPlus * (y₁ : ℝ)) = -Pplus := by
          dsimp [Pplus]; push_cast; ring
        rw [hEq]; linarith
      · have hne : Pplus < 0 := lt_of_le_of_ne (not_lt.mp hPp) (fun h => by rw [h, zero_mul] at hprod; exact lt_irrefl 0 hprod)
        have hPm : 0 < Pminus := by nlinarith
        have hEq : (mMinus * ((-q₀ : ℤ) : ℝ) - ((-p₀ : ℤ) : ℝ)) * ((x₁ : ℝ) - mMinus * (y₁ : ℝ)) = -Pminus := by
          dsimp [Pminus]; push_cast; ring
        rw [hEq]; linarith
  rcases he_sep with ⟨e₀, e₁, hdet_e, hPos_p, hNeg_m⟩
  -- Express A in the SL(2, ℤ) basis P = [e₀ | e₁]: B = P⁻¹ A P has det 1 and eigenvectors w⁺ (strictly +/+, or -/-) and w⁻ (opp signs).
  let P : Matrix (Fin 2) (Fin 2) ℤ := !![e₀.1, e₁.1; e₀.2, e₁.2]
  let Pinv : Matrix (Fin 2) (Fin 2) ℤ := !![e₁.2, -e₁.1; -e₀.2, e₀.1]
  have hPinvP : Pinv * P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Pinv, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
    · linear_combination hdet_e
    · ring
    · ring
    · linear_combination hdet_e
  have hPPinv : P * Pinv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, Pinv, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
    · linear_combination hdet_e
    · ring
    · ring
    · linear_combination hdet_e
  let B : Matrix (Fin 2) (Fin 2) ℤ := Pinv * A * P
  have hdetB : B.det = 1 := by
    have hdetP : P.det = 1 := by simp [P, Matrix.det_fin_two]; linear_combination hdet_e
    have hdetPi : Pinv.det = 1 := by simp [Pinv, Matrix.det_fin_two]; linear_combination hdet_e
    rw [Matrix.det_mul, Matrix.det_mul, hdetPi, hdetA, hdetP]; ring
  have hBpow : ∀ k : ℕ, B ^ k = Pinv * A ^ k * P := by
    intro k; induction k with
    | zero => simp [hPinvP]
    | succ k ih =>
      calc B ^ (k + 1) = (Pinv * A ^ k * P) * (Pinv * A * P) := by rw [pow_succ, ih]
        _ = Pinv * A ^ k * (P * Pinv) * A * P := by simp only [Matrix.mul_assoc]
        _ = Pinv * A ^ (k + 1) * P := by rw [hPPinv, Matrix.mul_one, pow_succ]; simp only [Matrix.mul_assoc]
  -- Eigenvectors of B in ℝ²: w⁺ = Pinv * (mPlus, 1), w⁻ = Pinv * (mMinus, 1)
  set c0p : ℝ := (e₁.2 : ℝ) * mPlus - (e₁.1 : ℝ)
  set c1p : ℝ := -(e₀.2 : ℝ) * mPlus + (e₀.1 : ℝ)
  set c0m : ℝ := (e₁.2 : ℝ) * mMinus - (e₁.1 : ℝ)
  set c1m : ℝ := -(e₀.2 : ℝ) * mMinus + (e₀.1 : ℝ)
  have hcp_pos : 0 < c0p * c1p := by dsimp [c0p, c1p]; linarith
  have hcm_neg : c0m * c1m < 0 := by dsimp [c0m, c1m]; linarith
  have hB_eig_step : ∀ (lam' m' : ℝ),
      (A 0 0 : ℝ) * m' + (A 0 1 : ℝ) = lam' * m' →
      (A 1 0 : ℝ) * m' + (A 1 1 : ℝ) = lam' →
      let c0 := (e₁.2 : ℝ) * m' - (e₁.1 : ℝ)
      let c1 := -(e₀.2 : ℝ) * m' + (e₀.1 : ℝ)
      ((B 0 0 : ℝ) * c0 + (B 0 1 : ℝ) * c1 = lam' * c0) ∧
      ((B 1 0 : ℝ) * c0 + (B 1 1 : ℝ) * c1 = lam' * c1) := by
    intro lam' m' hE1 hE2 c0 c1
    have hdetP_R : (e₀.1 : ℝ) * (e₁.2 : ℝ) - (e₀.2 : ℝ) * (e₁.1 : ℝ) = 1 := by exact_mod_cast hdet_e
    have hPc0 : (e₀.1 : ℝ) * c0 + (e₁.1 : ℝ) * c1 = m' := by
      dsimp [c0, c1]; linear_combination m' * hdetP_R
    have hPc1 : (e₀.2 : ℝ) * c0 + (e₁.2 : ℝ) * c1 = 1 := by
      dsimp [c0, c1]; linear_combination hdetP_R
    have hB_mat : ∀ i j : Fin 2, (B i j : ℝ) =
        ((Pinv i 0 : ℝ) * (A 0 0 : ℝ) + (Pinv i 1 : ℝ) * (A 1 0 : ℝ)) * (P 0 j : ℝ) +
        ((Pinv i 0 : ℝ) * (A 0 1 : ℝ) + (Pinv i 1 : ℝ) * (A 1 1 : ℝ)) * (P 1 j : ℝ) := fun i j => by
      simp only [B, Matrix.mul_apply, Fin.sum_univ_two]; push_cast; ring
    have hrow : ∀ i : Fin 2, (B i 0 : ℝ) * c0 + (B i 1 : ℝ) * c1 =
        (Pinv i 0 : ℝ) * (lam' * m') + (Pinv i 1 : ℝ) * lam' := fun i => by
      rw [hB_mat i 0, hB_mat i 1]
      have hP00 : (P 0 0 : ℝ) = (e₀.1 : ℝ) := rfl
      have hP01 : (P 0 1 : ℝ) = (e₁.1 : ℝ) := rfl
      have hP10 : (P 1 0 : ℝ) = (e₀.2 : ℝ) := rfl
      have hP11 : (P 1 1 : ℝ) = (e₁.2 : ℝ) := rfl
      rw [hP00, hP01, hP10, hP11]
      linear_combination ((Pinv i 0 : ℝ) * (A 0 0 : ℝ) + (Pinv i 1 : ℝ) * (A 1 0 : ℝ)) * hPc0 +
        ((Pinv i 0 : ℝ) * (A 0 1 : ℝ) + (Pinv i 1 : ℝ) * (A 1 1 : ℝ)) * hPc1 +
        (Pinv i 0 : ℝ) * hE1 + (Pinv i 1 : ℝ) * hE2
    constructor
    · rw [hrow 0]
      simp only [Pinv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Int.cast_neg]
      dsimp [c0]; ring
    · rw [hrow 1]
      simp only [Pinv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Int.cast_neg]
      dsimp [c1]; ring
  have hBR_eig_p : ∀ k : ℕ,
      ((B ^ k) 0 0 : ℝ) * c0p + ((B ^ k) 0 1 : ℝ) * c1p = lam ^ k * c0p ∧
      ((B ^ k) 1 0 : ℝ) * c0p + ((B ^ k) 1 1 : ℝ) * c1p = lam ^ k * c1p := by
    have hA_eig1 : (A 0 0 : ℝ) * mPlus + (A 0 1 : ℝ) = lam * mPlus := by
      have hdetR : (A 0 0 : ℝ) * (A 1 1 : ℝ) - (A 0 1 : ℝ) * (A 1 0 : ℝ) = 1 := by
        exact_mod_cast (show A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 by simpa [Matrix.det_fin_two] using hdetA)
      have hlam_sq : lam ^ 2 - (T : ℝ) * lam + 1 = 0 := by nlinarith [hlam_mul, hlam_add]
      have hTeq : (T : ℝ) = (A 0 0 : ℝ) + (A 1 1 : ℝ) := by push_cast [T]; rfl
      rw [hTeq] at hlam_sq
      dsimp [mPlus, a10, a11]; field_simp [ha10]
      linear_combination -hlam_sq - hdetR
    have hA_eig2 : (A 1 0 : ℝ) * mPlus + (A 1 1 : ℝ) = lam := by
      dsimp [mPlus, a10, a11]; field_simp [ha10]; ring
    have hstep := hB_eig_step lam mPlus hA_eig1 hA_eig2
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ']
      constructor
      · simp only [Matrix.mul_apply, Fin.sum_univ_two]; push_cast
        linear_combination (B 0 0 : ℝ) * ih.1 + (B 0 1 : ℝ) * ih.2 + lam ^ k * hstep.1
      · simp only [Matrix.mul_apply, Fin.sum_univ_two]; push_cast
        linear_combination (B 1 0 : ℝ) * ih.1 + (B 1 1 : ℝ) * ih.2 + lam ^ k * hstep.2
  have hBR_eig_m : ∀ k : ℕ,
      ((B ^ k) 0 0 : ℝ) * c0m + ((B ^ k) 0 1 : ℝ) * c1m = lami ^ k * c0m ∧
      ((B ^ k) 1 0 : ℝ) * c0m + ((B ^ k) 1 1 : ℝ) * c1m = lami ^ k * c1m := by
    have hA_eig1 : (A 0 0 : ℝ) * mMinus + (A 0 1 : ℝ) = lami * mMinus := by
      have hdetR : (A 0 0 : ℝ) * (A 1 1 : ℝ) - (A 0 1 : ℝ) * (A 1 0 : ℝ) = 1 := by
        exact_mod_cast (show A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 by simpa [Matrix.det_fin_two] using hdetA)
      have hlami_sq : lami ^ 2 - (T : ℝ) * lami + 1 = 0 := by nlinarith [hlam_mul, hlam_add]
      have hTeq : (T : ℝ) = (A 0 0 : ℝ) + (A 1 1 : ℝ) := by push_cast [T]; rfl
      rw [hTeq] at hlami_sq
      dsimp [mMinus, a10, a11]; field_simp [ha10]
      linear_combination -hlami_sq - hdetR
    have hA_eig2 : (A 1 0 : ℝ) * mMinus + (A 1 1 : ℝ) = lami := by
      dsimp [mMinus, a10, a11]; field_simp [ha10]; ring
    have hstep := hB_eig_step lami mMinus hA_eig1 hA_eig2
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', pow_succ']
      constructor
      · simp only [Matrix.mul_apply, Fin.sum_univ_two]; push_cast
        linear_combination (B 0 0 : ℝ) * ih.1 + (B 0 1 : ℝ) * ih.2 + lami ^ k * hstep.1
      · simp only [Matrix.mul_apply, Fin.sum_univ_two]; push_cast
        linear_combination (B 1 0 : ℝ) * ih.1 + (B 1 1 : ℝ) * ih.2 + lami ^ k * hstep.2
  have hΔne : c0p * c1m - c1p * c0m ≠ 0 := by
    intro h0
    have heq : c0p * c1m = c1p * c0m := sub_eq_zero.mp h0
    have h1 : (c0p * c1p) * (c0m * c1m) = (c0p * c1m) ^ 2 := by
      calc (c0p * c1p) * (c0m * c1m) = (c0p * c1m) * (c1p * c0m) := by ring
        _ = (c0p * c1m) ^ 2 := by rw [heq]; ring
    have hneg : (c0p * c1p) * (c0m * c1m) < 0 := mul_neg_of_pos_of_neg hcp_pos hcm_neg
    linarith [sq_nonneg (c0p * c1m)]
  have hpos_coeffs :
      0 < (c0p * c1m) / (c0p * c1m - c1p * c0m) ∧
      0 < (-(c0p * c0m)) / (c0p * c1m - c1p * c0m) ∧
      0 < (c1p * c1m) / (c0p * c1m - c1p * c0m) ∧
      0 < (-(c1p * c0m)) / (c0p * c1m - c1p * c0m) := by
    have hprod_neg : (c0p * c1m) * (c1p * c0m) < 0 := by nlinarith
    by_cases h1 : 0 < c0p * c1m
    · have h2 : c1p * c0m < 0 := by nlinarith
      have hden : 0 < c0p * c1m - c1p * c0m := by linarith
      refine ⟨div_pos h1 hden, div_pos ?_ hden, div_pos ?_ hden, div_pos (by linarith) hden⟩
      · have hsq : (c0p * c0m) * (c1p * c1m) < 0 := by nlinarith
        have h3 : c0p * c0m < 0 := by nlinarith [sq_pos_of_ne_zero (show c0p ≠ 0 by intro h; rw [h, zero_mul] at hcp_pos; exact lt_irrefl 0 hcp_pos)]
        linarith
      · nlinarith [sq_pos_of_ne_zero (show c1m ≠ 0 by intro h; rw [h, mul_zero] at hcm_neg; exact lt_irrefl 0 hcm_neg)]
    · have h1' : c0p * c1m < 0 := lt_of_le_of_ne (not_lt.mp h1) (fun h => by rw [h, zero_mul] at hprod_neg; exact lt_irrefl 0 hprod_neg)
      have h2 : 0 < c1p * c0m := by nlinarith
      have hden : c0p * c1m - c1p * c0m < 0 := by linarith
      refine ⟨div_pos_of_neg_of_neg h1' hden, div_pos_of_neg_of_neg ?_ hden, div_pos_of_neg_of_neg ?_ hden,
        div_pos_of_neg_of_neg (by linarith) hden⟩
      · have : 0 < c0p * c0m := by nlinarith [sq_pos_of_ne_zero (show c0p ≠ 0 by intro h; rw [h, zero_mul] at hcp_pos; exact lt_irrefl 0 hcp_pos)]
        linarith
      · nlinarith [sq_pos_of_ne_zero (show c1m ≠ 0 by intro h; rw [h, mul_zero] at hcm_neg; exact lt_irrefl 0 hcm_neg)]
  -- Choose N ≥ 1 large enough that all 4 entries of B^N are ≥ 1.
  have hexN : ∃ N : ℕ, 1 ≤ N ∧ 0 < (B ^ N) 0 0 ∧ 0 < (B ^ N) 0 1 ∧ 0 < (B ^ N) 1 0 ∧ 0 < (B ^ N) 1 1 := by
    have hratio : Filter.Tendsto (fun k : ℕ => lam ^ k) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt hlam_gt1
    -- For k ≥ 1, lami^k < 1, while lam^k → ∞.
    let α00 := (c0p * c1m) / (c0p * c1m - c1p * c0m)
    let α01 := (-(c0p * c0m)) / (c0p * c1m - c1p * c0m)
    let α10 := (c1p * c1m) / (c0p * c1m - c1p * c0m)
    let α11 := (-(c1p * c0m)) / (c0p * c1m - c1p * c0m)
    let μ := min (min α00 α01) (min α10 α11)
    have hμ : 0 < μ := lt_min (lt_min hpos_coeffs.1 hpos_coeffs.2.1) (lt_min hpos_coeffs.2.2.1 hpos_coeffs.2.2.2)
    let C := (|c0m * c1p| + |c0m * c0p| + |c1m * c1p| + |c1m * c0p|) / |c0p * c1m - c1p * c0m| + 1
    rcases (hratio.eventually (Filter.eventually_gt_atTop (C / μ))).exists_forall_of_atTop with ⟨N₀, hN₀⟩
    let N := max N₀ 1
    have hN1 : 1 ≤ N := le_max_right N₀ 1
    have hlamN : C / μ < lam ^ N := hN₀ N (le_max_left N₀ 1)
    have hlamiN : lami ^ N ≤ 1 := pow_le_one₀ hlami_pos.le (by nlinarith)
    rcases hBR_eig_p N with ⟨hp0, hp1⟩
    rcases hBR_eig_m N with ⟨hm0, hm1⟩
    have h00 : ((B ^ N) 0 0 : ℝ) = α00 * lam ^ N - ((c0m * c1p) / (c0p * c1m - c1p * c0m)) * lami ^ N := by
      dsimp [α00]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, eq_div_iff hΔne]
      linear_combination c1m * hp0 - c1p * hm0
    have h01 : ((B ^ N) 0 1 : ℝ) = α01 * lam ^ N + ((c0m * c0p) / (c0p * c1m - c1p * c0m)) * lami ^ N := by
      dsimp [α01]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hΔne]
      linear_combination -c0m * hp0 + c0p * hm0
    have h10 : ((B ^ N) 1 0 : ℝ) = α10 * lam ^ N - ((c1m * c1p) / (c0p * c1m - c1p * c0m)) * lami ^ N := by
      dsimp [α10]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div, eq_div_iff hΔne]
      linear_combination c1m * hp1 - c1p * hm1
    have h11 : ((B ^ N) 1 1 : ℝ) = α11 * lam ^ N + ((c1m * c0p) / (c0p * c1m - c1p * c0m)) * lami ^ N := by
      dsimp [α11]; rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff hΔne]
      linear_combination -c0m * hp1 + c0p * hm1
    have hCbd : ∀ u : ℝ, |u| ≤ |c0m * c1p| + |c0m * c0p| + |c1m * c1p| + |c1m * c0p| →
        |(u / (c0p * c1m - c1p * c0m)) * lami ^ N| < C := by
      intro u hu
      rw [abs_mul, abs_div, abs_of_pos (pow_pos hlami_pos N)]
      have h1 : |u| / |c0p * c1m - c1p * c0m| * lami ^ N ≤ |u| / |c0p * c1m - c1p * c0m| :=
        mul_le_of_le_one_right (by positivity) hlamiN
      have h2 : |u| / |c0p * c1m - c1p * c0m| ≤
          (|c0m * c1p| + |c0m * c0p| + |c1m * c1p| + |c1m * c0p|) / |c0p * c1m - c1p * c0m| :=
        div_le_div_of_nonneg_right hu (abs_nonneg _)
      dsimp [C]; linarith
    have hμlam : C < μ * lam ^ N := ((div_lt_iff₀ hμ).mp hlamN).trans_eq (mul_comm _ _)
    have hα00 : C < α00 * lam ^ N := lt_of_lt_of_le hμlam (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (min_le_left _ _)) (by positivity))
    have hα01 : C < α01 * lam ^ N := lt_of_lt_of_le hμlam (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (min_le_right _ _)) (by positivity))
    have hα10 : C < α10 * lam ^ N := lt_of_lt_of_le hμlam (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) (by positivity))
    have hα11 : C < α11 * lam ^ N := lt_of_lt_of_le hμlam (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) (by positivity))
    refine ⟨N, hN1, ?_, ?_, ?_, ?_⟩
    · have hb := hCbd (c0m * c1p) (by linarith [abs_nonneg (c0m * c0p), abs_nonneg (c1m * c1p), abs_nonneg (c1m * c0p)])
      have hR : (0 : ℝ) < ((B ^ N) 0 0 : ℝ) := by rw [h00]; linarith [(abs_lt.mp hb).2]
      exact_mod_cast hR
    · have hb := hCbd (c0m * c0p) (by linarith [abs_nonneg (c0m * c1p), abs_nonneg (c1m * c1p), abs_nonneg (c1m * c0p)])
      have hR : (0 : ℝ) < ((B ^ N) 0 1 : ℝ) := by rw [h01]; linarith [(abs_lt.mp hb).1]
      exact_mod_cast hR
    · have hb := hCbd (c1m * c1p) (by linarith [abs_nonneg (c0m * c1p), abs_nonneg (c0m * c0p), abs_nonneg (c1m * c0p)])
      have hR : (0 : ℝ) < ((B ^ N) 1 0 : ℝ) := by rw [h10]; linarith [(abs_lt.mp hb).2]
      exact_mod_cast hR
    · have hb := hCbd (c1m * c0p) (by linarith [abs_nonneg (c0m * c1p), abs_nonneg (c0m * c0p), abs_nonneg (c1m * c1p)])
      have hR : (0 : ℝ) < ((B ^ N) 1 1 : ℝ) := by rw [h11]; linarith [(abs_lt.mp hb).1]
      exact_mod_cast hR
  rcases hexN with ⟨N, hN1, hM00, hM01, hM10, hM11⟩
  let M : Matrix (Fin 2) (Fin 2) ℤ := B ^ N
  have hdetM : M.det = 1 := by rw [Matrix.det_pow, hdetB, one_pow]
  -- Define strictly positive sector Pos_0 = {p : FareySlope | in P-coords, u0 * u1 > 0} and nested sectors M^j(Pos_0).
  -- A slope p ∈ FareySlope has coordinates (c0, c1) = Pinv * u (unique up to simultaneous sign flip).
  -- For any integer vector (a, b) with a * b > 0, M * (a, b) has strictly positive product and |a'|+|b'| > |a|+|b|.
  let e0u : {w : ℤ × ℤ // Int.gcd w.1 w.2 = 1} := ⟨e₀, by
    apply Nat.eq_one_of_dvd_one
    have h1 : (Int.gcd e₀.1 e₀.2 : ℤ) ∣ e₀.1 := Int.gcd_dvd_left e₀.1 e₀.2
    have h2 : (Int.gcd e₀.1 e₀.2 : ℤ) ∣ e₀.2 := Int.gcd_dvd_right e₀.1 e₀.2
    have hd : (Int.gcd e₀.1 e₀.2 : ℤ) ∣ 1 := by rw [← hdet_e]; exact dvd_sub (dvd_mul_of_dvd_left h1 _) (dvd_mul_of_dvd_left h2 _)
    exact_mod_cast hd⟩
  -- For any M' ∈ SL(2, ℤ) with M'.det = 1, define isPos(u) : (Pinv u)₀ * (Pinv u)₁ > 0
  let coord0 : ℤ × ℤ → ℤ := fun w => e₁.2 * w.1 - e₁.1 * w.2
  let coord1 : ℤ × ℤ → ℤ := fun w => -e₀.2 * w.1 + e₀.1 * w.2
  let inPos : FareySlope → Prop := fun p =>
    ∀ u : {w : ℤ × ℤ // Int.gcd w.1 w.2 = 1}, Quot.mk _ u = p → 0 < coord0 u.1 * coord1 u.1
  let inNeg : FareySlope → Prop := fun p =>
    ∀ u : {w : ℤ × ℤ // Int.gcd w.1 w.2 = 1}, Quot.mk _ u = p → coord0 u.1 * coord1 u.1 < 0
  -- Key separation lemma: no Farey edge (fareyDet = 1) connects inPos to inNeg.
  have hno_cross : ∀ p q : FareySlope, inPos p → inNeg q → ¬ (fareyDet p q ≤ 1) := by
    intro p q hp hq hle
    rcases Quot.exists_rep p with ⟨u, rfl⟩
    rcases Quot.exists_rep q with ⟨v, rfl⟩
    have h1 : 0 < coord0 u.1 * coord1 u.1 := hp u rfl
    have h2 : coord0 v.1 * coord1 v.1 < 0 := hq v rfl
    rw [fareyDet_mk] at hle
    have hdet_eq : coord0 u.1 * coord1 v.1 - coord1 u.1 * coord0 v.1 = u.1.1 * v.1.2 - u.1.2 * v.1.1 := by
      dsimp [coord0, coord1]; linear_combination (u.1.1 * v.1.2 - u.1.2 * v.1.1) * hdet_e
    have hu0 : coord0 u.1 ≠ 0 := fun h => by rw [h, zero_mul] at h1; exact lt_irrefl 0 h1
    have hu1 : coord1 u.1 ≠ 0 := fun h => by rw [h, mul_zero] at h1; exact lt_irrefl 0 h1
    have hv0 : coord0 v.1 ≠ 0 := fun h => by rw [h, zero_mul] at h2; exact lt_irrefl 0 h2
    have hv1 : coord1 v.1 ≠ 0 := fun h => by rw [h, mul_zero] at h2; exact lt_irrefl 0 h2
    have ha : coord0 u.1 * coord1 v.1 ≠ 0 := mul_ne_zero hu0 hv1
    have hb : coord1 u.1 * coord0 v.1 ≠ 0 := mul_ne_zero hu1 hv0
    have hsgn : (coord0 u.1 * coord1 v.1) * (-(coord1 u.1 * coord0 v.1)) > 0 := by
      have hprod : (coord0 u.1 * coord1 u.1) * (-(coord0 v.1 * coord1 v.1)) > 0 :=
        mul_pos h1 (neg_pos.mpr h2)
      have heq : (coord0 u.1 * coord1 v.1) * (-(coord1 u.1 * coord0 v.1)) =
          (coord0 u.1 * coord1 u.1) * (-(coord0 v.1 * coord1 v.1)) := by ring
      rwa [heq]
    have hge2 : 2 ≤ (coord0 u.1 * coord1 v.1 - coord1 u.1 * coord0 v.1).natAbs := by
      have haux : ∀ x y : ℤ, x ≠ 0 → y ≠ 0 → 0 < x * (-y) → 2 ≤ (x - y).natAbs := by
        intro x y hx hy hxy
        by_cases hxpos : 0 < x
        · have hyneg : 0 < -y := pos_of_mul_pos_right hxy hxpos.le
          omega
        · have hxneg : x < 0 := lt_of_le_of_ne (not_lt.mp hxpos) hx
          have hypos : -y < 0 := neg_of_mul_pos_right hxy hxneg.le
          omega
      exact haux _ _ ha hb hsgn
    rw [hdet_eq] at hge2; omega
  -- if M = B^N has all 4 entries > 0, then A^N maps (inPos ∪ {e0, e1}) strictly into inPos.
  have hM_step : ∀ p : FareySlope, (∀ u, Quot.mk _ u = p → 0 ≤ coord0 u.1 * coord1 u.1) →
      inPos (sl2ActFarey (A ^ N) p) := by
    intro p hp
    rcases Quot.exists_rep p with ⟨u, rfl⟩
    have hdetAN : (A ^ N).det = 1 := by rw [Matrix.det_pow, hdetA, one_pow]
    rcases sl2ActFarey_mk hdetAN u with ⟨hv, heq⟩
    rw [heq]
    intro v' hv'
    -- v' = ± (A^N u), so coord(v') = ± (M * coord(u))
    have hrel : FareySlopeRel v' ⟨((A ^ N) 0 0 * u.1.1 + (A ^ N) 0 1 * u.1.2,
        (A ^ N) 1 0 * u.1.1 + (A ^ N) 1 1 * u.1.2), hv⟩ := (fareySlope_eq_iff _ _).mp hv'
    have hsame_prod : coord0 v'.1 * coord1 v'.1 =
        (M 0 0 * coord0 u.1 + M 0 1 * coord1 u.1) * (M 1 0 * coord0 u.1 + M 1 1 * coord1 u.1) := by
      have hcoord_M : coord0 ((A ^ N) 0 0 * u.1.1 + (A ^ N) 0 1 * u.1.2,
          (A ^ N) 1 0 * u.1.1 + (A ^ N) 1 1 * u.1.2) = M 0 0 * coord0 u.1 + M 0 1 * coord1 u.1 ∧
          coord1 ((A ^ N) 0 0 * u.1.1 + (A ^ N) 0 1 * u.1.2,
          (A ^ N) 1 0 * u.1.1 + (A ^ N) 1 1 * u.1.2) = M 1 0 * coord0 u.1 + M 1 1 * coord1 u.1 := by
        have hBM : M = Pinv * A ^ N * P := hBpow N
        have hMul : Pinv * A ^ N = M * Pinv := by
          calc Pinv * A ^ N = Pinv * A ^ N * (P * Pinv) := by rw [hPPinv, Matrix.mul_one]
            _ = M * Pinv := by rw [hBM]; simp only [Matrix.mul_assoc]
        have h00 := congrFun (congrFun hMul 0) 0
        have h01 := congrFun (congrFun hMul 0) 1
        have h10 := congrFun (congrFun hMul 1) 0
        have h11 := congrFun (congrFun hMul 1) 1
        simp only [Pinv, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.head_fin_const] at h00 h01 h10 h11
        constructor
        · dsimp [coord0, coord1]; linear_combination u.1.1 * h00 + u.1.2 * h01
        · dsimp [coord0, coord1]; linear_combination u.1.1 * h10 + u.1.2 * h11
      rcases hrel with h | h
      · rw [h, hcoord_M.1, hcoord_M.2]
      · rw [h]; dsimp [coord0, coord1]
        have h1 : e₁.2 * -((A ^ N) 0 0 * u.1.1 + (A ^ N) 0 1 * u.1.2) - e₁.1 * -((A ^ N) 1 0 * u.1.1 + (A ^ N) 1 1 * u.1.2) =
            -(coord0 ((A ^ N) 0 0 * u.1.1 + (A ^ N) 0 1 * u.1.2, (A ^ N) 1 0 * u.1.1 + (A ^ N) 1 1 * u.1.2)) := by
          dsimp [coord0]; ring
        have h2 : -e₀.2 * -((A ^ N) 0 0 * u.1.1 + (A ^ N) 0 1 * u.1.2) + e₀.1 * -((A ^ N) 1 0 * u.1.1 + (A ^ N) 1 1 * u.1.2) =
            -(coord1 ((A ^ N) 0 0 * u.1.1 + (A ^ N) 0 1 * u.1.2, (A ^ N) 1 0 * u.1.1 + (A ^ N) 1 1 * u.1.2)) := by
          dsimp [coord1]; ring
        rw [h1, h2, neg_mul_neg, hcoord_M.1, hcoord_M.2]
    rw [hsame_prod]
    have hnn := hp u rfl
    have hnz : coord0 u.1 ≠ 0 ∨ coord1 u.1 ≠ 0 := by
      by_contra h; push Not at h
      have hu0 : u.1.1 = 0 ∧ u.1.2 = 0 := by
        constructor
        · linear_combination e₀.1 * h.1 + e₁.1 * h.2 - u.1.1 * hdet_e
        · linear_combination e₀.2 * h.1 + e₁.2 * h.2 - u.1.2 * hdet_e
      have := u.2; rw [hu0.1, hu0.2] at this; norm_num at this
    -- Since coord0 * coord1 ≥ 0 and not both 0, either both ≥ 0 (at least one > 0) or both ≤ 0 (at least one < 0)
    have hMpos : 0 < M 0 0 ∧ 0 < M 0 1 ∧ 0 < M 1 0 ∧ 0 < M 1 1 := ⟨hM00, hM01, hM10, hM11⟩
    by_cases h0 : 0 < coord0 u.1
    · have h1 : 0 ≤ coord1 u.1 := by nlinarith
      have hf0 : 0 < M 0 0 * coord0 u.1 + M 0 1 * coord1 u.1 := by nlinarith
      have hf1 : 0 < M 1 0 * coord0 u.1 + M 1 1 * coord1 u.1 := by nlinarith
      exact mul_pos hf0 hf1
    · by_cases h0' : coord0 u.1 < 0
      · have h1 : coord1 u.1 ≤ 0 := by nlinarith
        have hf0 : M 0 0 * coord0 u.1 + M 0 1 * coord1 u.1 < 0 := by nlinarith
        have hf1 : M 1 0 * coord0 u.1 + M 1 1 * coord1 u.1 < 0 := by nlinarith
        exact mul_pos_of_neg_of_neg hf0 hf1
      · have hz : coord0 u.1 = 0 := by omega
        rw [hz, mul_zero, zero_add, mul_zero, zero_add]
        have h1ne : coord1 u.1 ≠ 0 := hnz.resolve_left (not_not.mpr hz)
        have hsq : 0 < coord1 u.1 * coord1 u.1 := mul_self_pos.mpr h1ne
        have hmul : (M 0 1 * coord1 u.1) * (M 1 1 * coord1 u.1) =
            (M 0 1 * M 1 1) * (coord1 u.1 * coord1 u.1) := by ring
        rw [hmul]
        exact mul_pos (mul_pos hMpos.2.1 hMpos.2.2.2) hsq
  -- Pick base curve x₀ corresponding to e0u = [e₀]
  rcases (hSlopes.1 (Quot.mk _ e0u)).exists with ⟨x₀, hx₀⟩
  -- For any r ≥ 1, define S_j = {c : Curve 3 | (f^{-Nj} c) has slope in inPos} for 0 ≤ j < r.
  -- Show any walk in CurveGraph 3 from x₀ to f^{N r} x₀ must contain a vertex of each boundary E_j = {f^{Nj} e₀, f^{Nj} e₁},
  -- and E_j are pairwise disjoint, so d(x₀, f^{N r} x₀) ≥ r - 1.
  have hdist_ge : ∀ r : ℕ, 1 ≤ r → r - 1 ≤ (CurveGraph 3).dist x₀ ((modActCurve f)^[r * N] x₀) := by
    intro r hr
    rw [modActCurve_iterate]
    -- Every curve c has a unique FareySlope slopeOf c
    let slopeOf : Curve 3 → FareySlope := fun c => Classical.choose (hSlopes.2.1 c).exists
    have hslope_spec : ∀ c, IsFareyCurve (slopeOf c) c := fun c => Classical.choose_spec (hSlopes.2.1 c).exists
    have hslope_eq : ∀ p c, IsFareyCurve p c → slopeOf c = p := fun p c h => (hSlopes.2.1 c).unique (hslope_spec c) h
    have hslope_act : ∀ k c, slopeOf (modActCurve (f ^ k) c) = sl2ActFarey (A ^ k) (slopeOf c) := fun k c =>
      hslope_eq _ _ (hact_pow k (slopeOf c) c (hslope_spec c))
    -- Define predicate P_j c := inPos (slopeOf (modActCurve (f ^ (j * N))⁻¹ c))
    let Pj : ℕ → Curve 3 → Prop := fun j c => inPos (slopeOf (modActCurve (f ^ (j * N))⁻¹ c))
    -- Note x₀ has coord0 = 1, coord1 = 0, so ¬ inPos (slopeOf x₀), and inPos (slopeOf (f^{m*N} x₀)) for m ≥ 1.
    have he0_nonneg : ∀ u, Quot.mk _ u = (Quot.mk _ e0u : FareySlope) → 0 ≤ coord0 u.1 * coord1 u.1 := by
      intro u hu
      have : coord0 e0u.1 * coord1 e0u.1 = 0 := by
        have h1 : coord1 e0u.1 = 0 := by dsimp [coord1, e0u]; ring
        rw [h1, mul_zero]
      have hrel : FareySlopeRel u e0u := (fareySlope_eq_iff u e0u).mp hu
      rcases hrel with h | h
      · rw [h, this]
      · rw [h]; dsimp [coord0, coord1] at this ⊢; nlinarith
    have hPos_iter : ∀ m : ℕ, 1 ≤ m → inPos (slopeOf (modActCurve (f ^ (m * N)) x₀)) := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        cases m with
        | zero =>
          rw [zero_add, one_mul, hslope_act, hslope_eq _ _ hx₀]
          exact hM_step _ he0_nonneg
        | succ m =>
          have h1 : (m + 2) * N = N + (m + 1) * N := by ring
          rw [h1, pow_add, modActCurve_mul, hslope_act]
          have hprev := ih (Nat.succ_pos m)
          exact hM_step _ fun u hu => (hprev u hu).le
    have hnotP_zero : ∀ j : ℕ, 1 ≤ j → ¬ Pj j x₀ := by
      intro j hj hP
      -- If x₀ ∈ Pj j, then f^{-j N} x₀ ∈ inPos, so applying A^{j N} gives x₀ ∈ inPos, contradiction.
      have hiter : ∀ m : ℕ, ∀ p : FareySlope, inPos p → inPos (sl2ActFarey (A ^ (m * N)) p) := by
        intro m; induction m with
        | zero => intro p hp; simp only [zero_mul, pow_zero]
                  rcases Quot.exists_rep p with ⟨u, rfl⟩
                  rcases sl2ActFarey_mk Matrix.det_one u with ⟨hv, heq⟩
                  rw [heq]; intro v' hv'
                  have : (Quot.mk _ v' : FareySlope) = Quot.mk _ u := by
                    rw [hv']; apply Quot.sound; left; apply Prod.ext <;> simp
                  exact hp v' this
        | succ m ih =>
          intro p hp
          have h1 : (m + 1) * N = N + m * N := by ring
          have hcomp : ∀ c : Curve 3, inPos (slopeOf c) → inPos (slopeOf (modActCurve (f ^ ((m + 1) * N)) c)) := by
            intro c hc
            rw [h1, pow_add, modActCurve_mul, hslope_act]
            exact hM_step _ fun u hu => (ih (slopeOf c) hc u (by
              rw [← hslope_act]; exact hu)).le
          rcases (hSlopes.1 p).exists with ⟨c, hc⟩
          have := hcomp c (by rwa [hslope_eq p c hc])
          rwa [hslope_act, hslope_eq p c hc] at this
      have h1 := hiter j _ hP
      rw [← hslope_act, ← modActCurve_mul, mul_inv_cancel, modActCurve_one, hslope_eq _ _ hx₀] at h1
      have h0 := h1 e0u rfl
      have : coord1 e0u.1 = 0 := by dsimp [coord1, e0u]; ring
      rw [this, mul_zero] at h0; exact lt_irrefl 0 h0
    -- Nestedness: Pj (j + 1) c → Pj j c, and even stronger:
    -- if Pj (j + 1) c, then for any neighbor c' of c, Pj j c' (or c' ∈ E_j).
    -- Show: (1) if Adj a b and Pj j a and ¬ Pj j b, then b ∈ B_j.
    --       (2) Pj (j + 1) c → Pj j c AND c ∉ B_j.
    --       (3) B_j for 1 ≤ j ≤ r - 1 are pairwise disjoint (because for i < j, B_j ⊆ Pj i which is disjoint from B_i).
    let Bj : ℕ → Curve 3 → Prop := fun j c =>
      ∀ u, Quot.mk _ u = slopeOf (modActCurve (f ^ (j * N))⁻¹ c) → coord0 u.1 * coord1 u.1 = 0
    have hstep_B : ∀ j a b, (CurveGraph 3).Adj a b → Pj j a → ¬ Pj j b → Bj j b := by
      intro j a b hadj ha hnb
      have hadj' : (CurveGraph 3).Adj (modActCurve (f ^ (j * N))⁻¹ a) (modActCurve (f ^ (j * N))⁻¹ b) :=
        (curveGraph_adj_modActCurve _).mpr hadj
      have hdet1 : fareyDet (slopeOf (modActCurve (f ^ (j * N))⁻¹ a))
          (slopeOf (modActCurve (f ^ (j * N))⁻¹ b)) ≤ 1 := by
        have hgi := hadj'.2.resolve_right (fun h => h.1 rfl)
        have h2 := hSlopes.2.2 _ _ _ _
          (hslope_spec (modActCurve (f ^ (j * N))⁻¹ a))
          (hslope_spec (modActCurve (f ^ (j * N))⁻¹ b))
        omega
      intro u hu
      have hnot_pos : ¬ (0 < coord0 u.1 * coord1 u.1) := by
        intro hpos
        apply hnb; intro v hv
        have hrel : FareySlopeRel v u := (fareySlope_eq_iff v u).mp (hv.trans hu.symm)
        rcases hrel with h | h
        · rwa [h]
        · rw [h]; dsimp [coord0, coord1] at hpos ⊢; nlinarith
      have hnot_neg : ¬ (coord0 u.1 * coord1 u.1 < 0) := by
        intro hneg
        apply hno_cross _ _ ha (fun v hv => by
          have hrel : FareySlopeRel v u := (fareySlope_eq_iff v u).mp (hv.trans hu.symm)
          rcases hrel with h | h
          · rwa [h]
          · rw [h]; dsimp [coord0, coord1] at hneg ⊢; nlinarith) hdet1
      omega
    have hB_in_P : ∀ i j c, i < j → (Pj j c ∨ Bj j c) → Pj i c := by
      intro i j c hij h
      have hmul : (f ^ (i * N))⁻¹ = f ^ ((j - i) * N) * (f ^ (j * N))⁻¹ := by
        have h1 : j * N = i * N + (j - i) * N := by rw [← Nat.add_mul, Nat.add_sub_cancel' hij.le]
        rw [h1, pow_add, mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul]
      dsimp only [Pj]
      rw [hmul, modActCurve_mul]
      have hstep : ∀ m : ℕ, 1 ≤ m → ∀ d : Curve 3,
          (∀ u, Quot.mk _ u = slopeOf d → 0 ≤ coord0 u.1 * coord1 u.1) →
          inPos (slopeOf (modActCurve (f ^ (m * N)) d)) := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih =>
          intro d hd
          cases m with
          | zero => rw [zero_add, one_mul, hslope_act]; exact hM_step _ hd
          | succ m =>
            have h1 : (m + 2) * N = N + (m + 1) * N := by ring
            rw [h1, pow_add, modActCurve_mul, hslope_act]
            exact hM_step _ fun u hu => (ih (Nat.succ_pos m) d hd u hu).le
      exact hstep (j - i) (by omega) _ fun u hu => by
        rcases h with hP | hB
        · exact (hP u hu).le
        · exact (hB u hu).ge
    -- Now take a shortest walk from x₀ to f^{r N} x₀; for each j ∈ {1, ..., r - 1},
    -- Pj j (f^{r N} x₀) holds and ¬ Pj j x₀, so some vertex of the walk (excluding endpoints or including) lies in B_j.
    obtain ⟨p, hp⟩ := hConn.exists_walk_length_eq_dist x₀ (modActCurve (f ^ (r * N)) x₀)
    rw [← hp]
    -- Show every j ∈ Finset.Ico 1 r has some index idx < p.length with Bj j (p.getVert idx)
    have hex_idx : ∀ j ∈ Finset.Ico 1 r, ∃ idx : Fin p.length, Bj j (p.getVert idx.val) := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
      have hjr : j < r := (Finset.mem_Ico.mp hj).2
      have hend : Pj j (p.getVert p.length) := by
        rw [SimpleGraph.Walk.getVert_length]
        dsimp only [Pj]
        have h1 : (f ^ (j * N))⁻¹ * f ^ (r * N) = f ^ ((r - j) * N) := by
          have h2 : r * N = j * N + (r - j) * N := by rw [← Nat.add_mul, Nat.add_sub_cancel' hjr.le]
          rw [h2, pow_add, ← mul_assoc, inv_mul_cancel, one_mul]
        rw [← modActCurve_mul, h1]
        exact hPos_iter (r - j) (by omega)
      have hstart : ¬ Pj j (p.getVert 0) := by
        rw [SimpleGraph.Walk.getVert_zero]; exact hnotP_zero j hj1
      -- Let t be the least index ≤ p.length with Pj j (p.getVert t); then t ≥ 1 and t - 1 gives Bj j.
      have hex_t : ∃ t : ℕ, t ≤ p.length ∧ Pj j (p.getVert t) := ⟨p.length, le_rfl, hend⟩
      let t := Nat.find hex_t
      have ht_le : t ≤ p.length := (Nat.find_spec hex_t).1
      have ht_P : Pj j (p.getVert t) := (Nat.find_spec hex_t).2
      have ht_pos : 1 ≤ t := by
        by_contra h0; have : t = 0 := by omega
        rw [this] at ht_P; exact hstart ht_P
      have hprev_nP : ¬ Pj j (p.getVert (t - 1)) := fun h =>
        Nat.find_min hex_t (by omega : t - 1 < t) ⟨by omega, h⟩
      have hadj : (CurveGraph 3).Adj (p.getVert t) (p.getVert (t - 1)) := by
        have h1 := p.adj_getVert_succ (i := t - 1) (by omega)
        rw [Nat.sub_add_cancel ht_pos] at h1
        exact h1.symm
      exact ⟨⟨t - 1, by omega⟩, hstep_B j _ _ hadj ht_P hprev_nP⟩
    choose fIdx hfIdx using hex_idx
    by_cases hr1 : r = 1
    · omega
    · have hcard : (Finset.Ico 1 r).card ≤ Fintype.card (Fin p.length) := by
        let g : {j // j ∈ Finset.Ico 1 r} → Fin p.length := fun j => fIdx j.1 j.2
        have hginj : Function.Injective g := by
          rintro ⟨j₁, h1⟩ ⟨j₂, h2⟩ heq
          have heq' : fIdx j₁ h1 = fIdx j₂ h2 := heq
          apply Subtype.ext
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hP := hB_in_P j₁ j₂ (p.getVert (fIdx j₂ h2).val) hlt (Or.inr (hfIdx j₂ h2))
            rw [← heq'] at hP
            rcases Quot.exists_rep (slopeOf (modActCurve (f ^ (j₁ * N))⁻¹ (p.getVert (fIdx j₁ h1).val))) with ⟨u, hu⟩
            have := hP u hu; have := hfIdx j₁ h1 u hu; omega
          · have hP := hB_in_P j₂ j₁ (p.getVert (fIdx j₁ h1).val) hgt (Or.inr (hfIdx j₁ h1))
            rw [heq'] at hP
            rcases Quot.exists_rep (slopeOf (modActCurve (f ^ (j₂ * N))⁻¹ (p.getVert (fIdx j₂ h2).val))) with ⟨u, hu⟩
            have := hP u hu; have := hfIdx j₂ h2 u hu; omega
        simpa [Fintype.card_coe] using Fintype.card_le_of_injective g hginj
      simpa [Nat.card_Ico, Fintype.card_fin] using hcard
  -- Deduce τ(f) ≥ 1 / N > 0.
  rw [stableTransLen_basepoint_indep hConn (modActCurve f) (curveGraph_dist_modActCurve f) x x₀]
  have htau_ge : (1 : ℝ) / (N : ℝ) ≤ stableTransLen (CurveGraph 3) (modActCurve f) x₀ := by
    apply le_stableTransLen
    intro k hk
    by_contra hlt; push Not at hlt
    set ε := (1 : ℝ) / (N : ℝ) - ((CurveGraph 3).dist x₀ ((modActCurve f)^[k] x₀) : ℝ) / k
    have hε : 0 < ε := sub_pos.mpr hlt
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / (ε * N * k))
    let m' := max m 1
    have hm'1 : 1 ≤ m' := le_max_right m 1
    have hsub := dist_iterate_subadd hConn (modActCurve f) (curveGraph_dist_modActCurve f) x₀ (m' * N) k
    have hge := hdist_ge (m' * k) (Nat.mul_pos hm'1 hk)
    have hmul_eq : m' * N * k = m' * k * N := by ring
    rw [hmul_eq] at hsub
    have h1 : ((m' * k - 1 : ℕ) : ℝ) ≤ (m' * N : ℕ) * ((CurveGraph 3).dist x₀ ((modActCurve f)^[k] x₀) : ℝ) := by
      exact_mod_cast (hge.trans hsub)
    have hm'pos : (0 : ℝ) < m' := by positivity
    have hNpos : (0 : ℝ) < N := by positivity
    have hkpos : (0 : ℝ) < k := by positivity
    have h2 : (m' : ℝ) * k - 1 ≤ (m' : ℝ) * N * ((CurveGraph 3).dist x₀ ((modActCurve f)^[k] x₀) : ℝ) := by
      have : ((m' * k - 1 : ℕ) : ℝ) = (m' : ℝ) * k - 1 := by
        rw [Nat.cast_sub (Nat.mul_pos hm'1 hk)]; push_cast; rfl
      rw [← this]; exact_mod_cast h1
    have h3 : (1 : ℝ) / (N : ℝ) - 1 / ((m' : ℝ) * N * k) ≤
        ((CurveGraph 3).dist x₀ ((modActCurve f)^[k] x₀) : ℝ) / k := by
      have hden : 0 < (m' : ℝ) * N * k := by positivity
      have h4 := div_le_div_of_nonneg_right h2 hden.le
      have hL : ((m' : ℝ) * k - 1) / ((m' : ℝ) * N * k) = 1 / N - 1 / ((m' : ℝ) * N * k) := by
        field_simp [hm'pos.ne', hNpos.ne', hkpos.ne']
      have hR : ((m' : ℝ) * N * ((CurveGraph 3).dist x₀ ((modActCurve f)^[k] x₀) : ℝ)) / ((m' : ℝ) * N * k) =
          ((CurveGraph 3).dist x₀ ((modActCurve f)^[k] x₀) : ℝ) / k := by
        field_simp [hm'pos.ne', hNpos.ne', hkpos.ne']
      linarith
    have h4 : 1 / ((m' : ℝ) * N * k) < ε := by
      have hm'gt : 1 / (ε * N * k) < m' := lt_of_lt_of_le hm (by exact_mod_cast le_max_left m 1)
      rw [div_lt_iff₀ (by positivity)] at hm'gt ⊢
      nlinarith
    linarith
  exact lt_of_lt_of_le (by positivity) htau_ge

/-- Lemma 2.0 for `n = 3` and the theorem of Masur and Minsky for `n ≥ 4`, together. -/
lemma pos_trans_curve (hSlopes : FourPuncturedSphereSlopes) (hPSL2 : FourPuncturedSpherePSL2)
    (hMM : MasurMinskyHyperbolic) (hMMPos : MasurMinskyPositiveTranslation)
    {n : ℕ} (hn : 3 ≤ n) (f : ModGroup n) (hf : IsPseudoAnosov f) (x : Curve n) :
    0 < stableTransLen (CurveGraph n) (modActCurve f) x := by
  by_cases h3 : n = 3
  · subst h3; exact lemma_2_0_pos_trans_n3 hSlopes hPSL2 hMM f hf x
  · exact hMMPos n (by omega) f x hf

/-! ## 5. Lemmas 2.1–2.4: Gromov products, quasi-geodesics, Klarreich boundary, and `τ > 0 → pA` -/

lemma gromovProd_symm {V : Type} (G : SimpleGraph V) (x y z : V) :
    gromovProd G x y z = gromovProd G x z y := by
  unfold gromovProd; rw [SimpleGraph.dist_comm (u := y) (v := z)]; ring

lemma gromovProd_add_swap {V : Type} (G : SimpleGraph V) (x y z : V) :
    gromovProd G x y z + gromovProd G z y x = G.dist x z := by
  unfold gromovProd
  rw [SimpleGraph.dist_comm (u := z) (v := y), SimpleGraph.dist_comm (u := z) (v := x),
      SimpleGraph.dist_comm (u := y) (v := x)]; ring

lemma gromovProd_nonneg {V : Type} {G : SimpleGraph V} (hConn : G.Connected) (x y z : V) :
    0 ≤ gromovProd G x y z := by
  unfold gromovProd
  have h : G.dist y z ≤ G.dist y x + G.dist x z := hConn.dist_triangle
  rw [SimpleGraph.dist_comm (u := y) (v := x)] at h
  have : (G.dist y z : ℝ) ≤ (G.dist x y : ℝ) + (G.dist x z : ℝ) := by exact_mod_cast h
  linarith

lemma gromovProd_lip_left {V : Type} {G : SimpleGraph V} (hConn : G.Connected) (x y₁ y₂ z : V) :
    gromovProd G x y₁ z - (G.dist y₁ y₂ : ℝ) ≤ gromovProd G x y₂ z := by
  unfold gromovProd
  have h1 : (G.dist x y₁ : ℝ) ≤ (G.dist x y₂ : ℝ) + (G.dist y₁ y₂ : ℝ) := by
    exact_mod_cast (by rw [SimpleGraph.dist_comm (u := y₁) (v := y₂)]; exact hConn.dist_triangle (u := x) (v := y₂) (w := y₁))
  have h2 : (G.dist y₂ z : ℝ) ≤ (G.dist y₁ z : ℝ) + (G.dist y₁ y₂ : ℝ) := by
    exact_mod_cast (by rw [SimpleGraph.dist_comm (u := y₁) (v := y₂), add_comm]; exact hConn.dist_triangle (u := y₂) (v := y₁) (w := z))
  linarith

lemma gromovProd_lip_base {V : Type} {G : SimpleGraph V} (hConn : G.Connected) (x x' y z : V) :
    |gromovProd G x y z - gromovProd G x' y z| ≤ (G.dist x x' : ℝ) := by
  unfold gromovProd
  have h1 : (G.dist x y : ℝ) ≤ (G.dist x' y : ℝ) + (G.dist x x' : ℝ) := by
    exact_mod_cast (by rw [add_comm]; exact hConn.dist_triangle (u := x) (v := x') (w := y))
  have h2 : (G.dist x' y : ℝ) ≤ (G.dist x y : ℝ) + (G.dist x x' : ℝ) := by
    exact_mod_cast (by rw [SimpleGraph.dist_comm (u := x) (v := x'), add_comm]; exact hConn.dist_triangle (u := x') (v := x) (w := y))
  have h3 : (G.dist x z : ℝ) ≤ (G.dist x' z : ℝ) + (G.dist x x' : ℝ) := by
    exact_mod_cast (by rw [add_comm]; exact hConn.dist_triangle (u := x) (v := x') (w := z))
  have h4 : (G.dist x' z : ℝ) ≤ (G.dist x z : ℝ) + (G.dist x x' : ℝ) := by
    exact_mod_cast (by rw [SimpleGraph.dist_comm (u := x) (v := x'), add_comm]; exact hConn.dist_triangle (u := x') (v := x) (w := z))
  rw [abs_le]; constructor <;> linarith

/-- **Lemma 2.1**. -/
lemma lemma_2_1_chain {V : Type} {G : SimpleGraph V} {δ a : ℝ}
    (hHyp : ∀ x y z u : V, min (gromovProd G x y u) (gromovProd G x u z) - δ ≤ gromovProd G x y z)
    {m : ℕ} (hm : 1 ≤ m) (x : Fin (m + 1) → V)
    (hgp : ∀ i : ℕ, (hi : 0 < i ∧ i < m) →
      gromovProd G (x ⟨i, by omega⟩) (x ⟨i - 1, by omega⟩) (x ⟨i + 1, by omega⟩) ≤ a)
    (hstep : ∀ i : ℕ, (hi : i < m) → 2 * a + 2 * δ < (G.dist (x ⟨i, by omega⟩) (x ⟨i + 1, by omega⟩) : ℝ)) :
    (∑ i : Fin m, (G.dist (x ⟨i.val, by omega⟩) (x ⟨i.val + 1, by omega⟩) : ℝ)) -
      2 * ((m - 1 : ℕ) : ℝ) * (a + δ) ≤ (G.dist (x 0) (x ⟨m, Nat.lt_succ_self m⟩) : ℝ) := by
  have hclaim : ∀ i : ℕ, (hi : 1 ≤ i ∧ i ≤ m - 1) →
      gromovProd G (x ⟨i, by omega⟩) (x 0) (x ⟨i + 1, by omega⟩) ≤ a + δ := by
    intro i
    induction i with
    | zero => intro hi; omega
    | succ i ih =>
      rintro ⟨hi1, hi2⟩
      by_cases hi0 : i = 0
      · subst hi0
        have h1 := hgp 1 ⟨by omega, by omega⟩
        have hδ : 0 ≤ δ := by
          have := hHyp (x 0) (x 0) (x 0) (x 0)
          simp [gromovProd] at this; exact this
        have h0eq : (⟨1 - 1, by omega⟩ : Fin (m + 1)) = 0 := rfl
        rw [h0eq] at h1
        linarith
      · have hprev := ih ⟨by omega, by omega⟩
        have hswap := gromovProd_add_swap G (x ⟨i, by omega⟩) (x 0) (x ⟨i + 1, by omega⟩)
        have hst := hstep i (by omega)
        have hgt : a + δ < gromovProd G (x ⟨i + 1, by omega⟩) (x 0) (x ⟨i, by omega⟩) := by linarith
        have hhyp := hHyp (x ⟨i + 1, by omega⟩) (x ⟨i, by omega⟩) (x ⟨i + 2, by omega⟩) (x 0)
        have hgp' := hgp (i + 1) ⟨by omega, by omega⟩
        have hieq : (⟨i + 1 - 1, by omega⟩ : Fin (m + 1)) = ⟨i, by omega⟩ := Fin.ext (Nat.add_sub_cancel i 1)
        rw [hieq] at hgp'
        rw [gromovProd_symm G _ (x ⟨i, by omega⟩) (x 0)] at hhyp
        by_contra hbad; push Not at hbad
        have hmin : a + δ < min (gromovProd G (x ⟨i + 1, by omega⟩) (x 0) (x ⟨i, by omega⟩))
            (gromovProd G (x ⟨i + 1, by omega⟩) (x 0) (x ⟨i + 2, by omega⟩)) := lt_min hgt hbad
        linarith
  -- Induction on k from 1 to m:
  have hind : ∀ k : ℕ, (hk : 1 ≤ k ∧ k ≤ m) →
      (∑ i : Fin k, (G.dist (x ⟨i.val, by omega⟩) (x ⟨i.val + 1, by omega⟩) : ℝ)) -
        2 * ((k - 1 : ℕ) : ℝ) * (a + δ) ≤ (G.dist (x 0) (x ⟨k, by omega⟩) : ℝ) := by
    intro k
    induction k with
    | zero => intro hk; omega
    | succ k ih =>
      rintro ⟨hk1, hk2⟩
      by_cases hk0 : k = 0
      · subst hk0; simp
      · have hprev := ih ⟨by omega, by omega⟩
        have hcl := hclaim k ⟨by omega, by omega⟩
        have hdef : (G.dist (x 0) (x ⟨k + 1, by omega⟩) : ℝ) =
            (G.dist (x 0) (x ⟨k, by omega⟩) : ℝ) +
              (G.dist (x ⟨k, by omega⟩) (x ⟨k + 1, by omega⟩) : ℝ) -
              2 * gromovProd G (x ⟨k, by omega⟩) (x 0) (x ⟨k + 1, by omega⟩) := by
          unfold gromovProd; rw [SimpleGraph.dist_comm (u := x ⟨k, by omega⟩) (v := x 0)]; ring
        rw [Fin.sum_univ_castSucc, hdef]
        have hsub : ((k : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) + 1 := by
          have hk' : k = (k - 1) + 1 := by omega
          conv_lhs => rw [hk']
          push_cast; rfl
        rw [Nat.add_sub_cancel, hsub]
        dsimp only [Fin.val_castSucc, Fin.val_last]
        linarith
  exact hind m ⟨hm, le_rfl⟩

/-- **Lemma 2.2**, for a distance-preserving map with a right inverse on a connected graph. -/
lemma lemma_2_2_trans_lower' {V : Type} {G : SimpleGraph V} (hConn : G.Connected) {δ : ℝ}
    (hHyp : ∀ x y z u : V, min (gromovProd G x y u) (gromovProd G x u z) - δ ≤ gromovProd G x y z)
    (act actInv : V → V) (hDist : ∀ a b, G.dist (act a) (act b) = G.dist a b)
    (hInv : ∀ a, act (actInv a) = a) (x : V)
    (hgt : 2 * gromovProd G x (act x) (actInv x) + 2 * δ < (G.dist x (act x) : ℝ)) :
    (G.dist x (act x) : ℝ) - 2 * gromovProd G x (act x) (actInv x) - 2 * δ ≤
      stableTransLen G act x := by
  have hDistIter : ∀ j a b, G.dist (act^[j] a) (act^[j] b) = G.dist a b := by
    intro j; induction j with
    | zero => intro _ _; rfl
    | succ j ih => intro a b; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hDist, ih]
  have hGP_iter : ∀ j u v w, gromovProd G (act^[j] u) (act^[j] v) (act^[j] w) = gromovProd G u v w := by
    intro j u v w; unfold gromovProd; rw [hDistIter, hDistIter, hDistIter]
  have hδ : 0 ≤ δ := by have := hHyp x x x x; simp [gromovProd] at this; exact this
  set ℓ : ℝ := (G.dist x (act x) : ℝ)
  set a : ℝ := gromovProd G x (act x) (actInv x)
  have ha_nn : 0 ≤ a := gromovProd_nonneg hConn x (act x) (actInv x)
  apply le_stableTransLen
  intro m hm
  let pts : Fin (m + 1) → V := fun i => act^[i.val] x
  have hgp_pts : ∀ i : ℕ, (hi : 0 < i ∧ i < m) →
      gromovProd G (pts ⟨i, by omega⟩) (pts ⟨i - 1, by omega⟩) (pts ⟨i + 1, by omega⟩) ≤ a := by
    rintro i ⟨hi1, hi2⟩
    have h1 : pts ⟨i - 1, by omega⟩ = act^[i - 1] x := rfl
    have h2 : pts ⟨i, by omega⟩ = act^[i - 1] (act x) := by
      change act^[i] x = act^[i - 1] (act x)
      rw [← Function.iterate_succ_apply, show (i - 1).succ = i by omega]
    have h3 : pts ⟨i + 1, by omega⟩ = act^[i - 1] (act (act x)) := by
      change act^[i + 1] x = act^[i - 1] (act (act x))
      rw [← Function.iterate_succ_apply, ← Function.iterate_succ_apply, show (i - 1).succ.succ = i + 1 by omega]
    rw [h1, h2, h3, hGP_iter]
    have h4 : gromovProd G (act x) x (act (act x)) = gromovProd G x (actInv x) (act x) := by
      unfold gromovProd
      have ha1 : G.dist (act x) x = G.dist x (actInv x) := by
        rw [← hDist x (actInv x), hInv, SimpleGraph.dist_comm]
      have ha2 : G.dist (act x) (act (act x)) = G.dist x (act x) := hDist _ _
      have ha3 : G.dist x (act (act x)) = G.dist (actInv x) (act x) := by
        rw [← hDist (actInv x) (act x), hInv]
      rw [ha1, ha2, ha3]
    rw [h4, gromovProd_symm]
  have hstep_pts : ∀ i : ℕ, (hi : i < m) →
      2 * a + 2 * δ < (G.dist (pts ⟨i, by omega⟩) (pts ⟨i + 1, by omega⟩) : ℝ) := by
    intro i hi
    have h1 : G.dist (pts ⟨i, by omega⟩) (pts ⟨i + 1, by omega⟩) = G.dist x (act x) := by
      change G.dist (act^[i] x) (act^[i + 1] x) = G.dist x (act x)
      rw [Function.iterate_succ_apply, hDistIter]
    rw [h1]; exact hgt
  have hchain := lemma_2_1_chain hHyp hm pts hgp_pts hstep_pts
  have hsum : (∑ i : Fin m, (G.dist (pts ⟨i.val, by omega⟩) (pts ⟨i.val + 1, by omega⟩) : ℝ)) = m * ℓ := by
    have hterm : ∀ i : Fin m, (G.dist (pts ⟨i.val, by omega⟩) (pts ⟨i.val + 1, by omega⟩) : ℝ) = ℓ := fun i => by
      change (G.dist (act^[i.val] x) (act^[i.val + 1] x) : ℝ) = ℓ
      rw [Function.iterate_succ_apply, hDistIter]
    simp [hterm]
  rw [hsum] at hchain
  have hmpos : (0 : ℝ) < m := by positivity
  rw [le_div_iff₀ hmpos]
  have hsub : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm]; simp
  rw [hsub] at hchain
  have hpts0 : pts 0 = x := rfl
  have hptsm : pts ⟨m, Nat.lt_succ_self m⟩ = act^[m] x := rfl
  rw [hpts0, hptsm] at hchain
  have had : 0 ≤ a + δ := by linarith
  linarith

/-- **Lemma 2.3**, for pseudo-Anosov `f` and `f'` with attracting points `Fp` and `Fp'`. -/
lemma lemma_2_3_gromov_bounded
    (hSlopes : FourPuncturedSphereSlopes) (hPSL2 : FourPuncturedSpherePSL2)
    (hMM : MasurMinskyHyperbolic) (hMMPos : MasurMinskyPositiveTranslation)
    (hNT : NielsenThurstonDynamics) (hUE : PseudoAnosovUniqueErgodicity)
    (hKl : KlarreichBoundary) (hBH : BridsonHaefligerQuasiGeodesic)
    {n : ℕ} (hn : 3 ≤ n) (f f' g g' : ModGroup n)
    (hf : IsPseudoAnosov f) (hf' : IsPseudoAnosov f')
    (Fp Fm Fp' Fm' : PMF n)
    (hFp_min : IsMinimalPMF Fp) (hFp_fix : modActPMF f Fp = Fp)
    (hFp_lim : ∀ a : Curve n, Filter.Tendsto (fun k => curveToProj ((modActCurve f)^[k] a)) Filter.atTop (nhds Fp.1))
    (hFp'_min : IsMinimalPMF Fp') (hFp'_fix : modActPMF f' Fp' = Fp')
    (hFp'_lim : ∀ a : Curve n, Filter.Tendsto (fun k => curveToProj ((modActCurve f')^[k] a)) Filter.atTop (nhds Fp'.1))
    (hne : modActPMF g Fp ≠ modActPMF g' Fp') (α α' x : Curve n) :
    ∃ B : ℝ, ∀ k : ℕ, gromovProd (CurveGraph n) x (modActCurve g ((modActCurve f)^[k] α))
      (modActCurve g' ((modActCurve f')^[k] α')) ≤ B := by
  have hConn := (hMM n hn).2.1
  rcases (hMM n hn).2.2 with ⟨δ, hδ, hHyp⟩
  -- orbit (modActCurve h)^[k] a converges at infinity in CurveGraph n for any pA h
  have hconv_inf : ∀ (h : ModGroup n) (hh : IsPseudoAnosov h) (w : ModGroup n) (a : Curve n),
      Filter.Tendsto (fun p : ℕ × ℕ =>
        gromovProd (CurveGraph n) x (modActCurve w ((modActCurve h)^[p.1] a))
          (modActCurve w ((modActCurve h)^[p.2] a))) Filter.atTop Filter.atTop := by
    intro h hh w a
    set c := stableTransLen (CurveGraph n) (modActCurve h) a
    have hc : 0 < c := pos_trans_curve hSlopes hPSL2 hMM hMMPos hn h hh a
    set c₂ : ℝ := ((CurveGraph n).dist a (modActCurve h a) : ℝ)
    rcases hBH (Curve n) (CurveGraph n) δ c c₂ hConn hδ hc (by positivity) hHyp with ⟨R, hR, hstab⟩
    let γ : ℕ → Curve n := fun k => (modActCurve h)^[k] a
    have hqg : ∀ i j : ℕ, c * |(i : ℝ) - j| ≤ ((CurveGraph n).dist (γ i) (γ j) : ℝ) ∧
        ((CurveGraph n).dist (γ i) (γ j) : ℝ) ≤ c₂ * |(i : ℝ) - j| := by
      intro i j
      have hsymm : ∀ u v : ℕ, u ≤ v →
          c * ((v - u : ℕ) : ℝ) ≤ ((CurveGraph n).dist (γ u) (γ v) : ℝ) ∧
          ((CurveGraph n).dist (γ u) (γ v) : ℝ) ≤ c₂ * ((v - u : ℕ) : ℝ) := by
        intro u v huv
        have hdeq : (CurveGraph n).dist (γ u) (γ v) = (CurveGraph n).dist a (γ (v - u)) := by
          dsimp [γ]
          rw [modActCurve_iterate, modActCurve_iterate, modActCurve_iterate]
          have hpow : h ^ v = h ^ u * h ^ (v - u) := by rw [← pow_add, Nat.add_sub_cancel' huv]
          rw [hpow, modActCurve_mul, curveGraph_dist_modActCurve]
        rw [hdeq]
        by_cases h0 : v - u = 0
        · simp [h0, γ]
        · have hpos : 1 ≤ v - u := by omega
          constructor
          · have h1 := stableTransLen_le_div (CurveGraph n) (modActCurve h) a hpos
            have hvu : (0 : ℝ) < ((v - u : ℕ) : ℝ) := by positivity
            exact (le_div_iff₀ hvu).mp h1
          · have h2 := dist_iterate_subadd hConn (modActCurve h) (curveGraph_dist_modActCurve h) a (v - u) 1
            simp only [mul_one, Function.iterate_one] at h2
            calc ((CurveGraph n).dist a (γ (v - u)) : ℝ)
                ≤ (((v - u) * (CurveGraph n).dist a (modActCurve h a) : ℕ) : ℝ) := by exact_mod_cast h2
              _ = c₂ * ((v - u : ℕ) : ℝ) := by push_cast [c₂]; ring
      rcases le_total i j with hij | hji
      · have habs : |(i : ℝ) - j| = ((j - i : ℕ) : ℝ) := by
          rw [abs_of_nonpos (by exact_mod_cast (show (i : ℤ) - j ≤ 0 by omega)), Nat.cast_sub hij]; ring
        rw [habs]; exact hsymm i j hij
      · have habs : |(i : ℝ) - j| = ((i - j : ℕ) : ℝ) := by
          rw [abs_of_nonneg (by exact_mod_cast (show (0 : ℤ) ≤ (i : ℤ) - j by omega)), Nat.cast_sub hji]
        rw [habs, SimpleGraph.dist_comm]; exact hsymm j i hji
    -- For j ≤ k, (γ j | γ k)_a ≥ c * j - 2 R.
    have hgp_a : ∀ j k : ℕ, c * (min j k : ℕ) - 2 * R ≤ gromovProd (CurveGraph n) a (γ j) (γ k) := by
      have hle : ∀ j k : ℕ, j ≤ k → c * (j : ℝ) - 2 * R ≤ gromovProd (CurveGraph n) a (γ j) (γ k) := by
        intro j k hjk
        rcases hstab γ hqg j k hjk with ⟨q, hgeo, hqR⟩
        have hgpq : gromovProd (CurveGraph n) a q (γ k) = ((CurveGraph n).dist a q : ℝ) := by
          unfold gromovProd
          have h1 : ((CurveGraph n).dist a q : ℝ) + ((CurveGraph n).dist q (γ k) : ℝ) =
              ((CurveGraph n).dist a (γ k) : ℝ) := by exact_mod_cast hgeo
          have : γ 0 = a := rfl
          rw [this] at hgeo
          have h2 : ((CurveGraph n).dist a q : ℝ) + ((CurveGraph n).dist q (γ k) : ℝ) =
              ((CurveGraph n).dist a (γ k) : ℝ) := by exact_mod_cast hgeo
          linarith
        have hlip := gromovProd_lip_left hConn a q (γ j) (γ k)
        rw [SimpleGraph.dist_comm (u := q) (v := γ j)] at hlip
        have htri : ((CurveGraph n).dist a (γ j) : ℝ) ≤ ((CurveGraph n).dist a q : ℝ) + R := by
          have h1 : ((CurveGraph n).dist a (γ j) : ℝ) ≤
              ((CurveGraph n).dist a q : ℝ) + ((CurveGraph n).dist (γ j) q : ℝ) := by
            exact_mod_cast (by rw [SimpleGraph.dist_comm (u := γ j) (v := q)]; exact hConn.dist_triangle (u := a) (v := q) (w := γ j))
          linarith
        have hcj : c * (j : ℝ) ≤ ((CurveGraph n).dist a (γ j) : ℝ) := by
          have h1 := (hqg 0 j).1
          simp only [Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) j)] at h1
          exact h1
        linarith
      intro j k
      rcases le_total j k with hjk | hkj
      · rw [min_eq_left hjk]; exact hle j k hjk
      · rw [min_eq_right hkj, gromovProd_symm]; exact hle k j hkj
    rw [Filter.tendsto_atTop]
    intro M
    obtain ⟨K, hK⟩ := exists_nat_gt ((M + 2 * R + ((CurveGraph n).dist x (modActCurve w a) : ℝ)) / c)
    rw [Filter.eventually_atTop]
    refine ⟨(K, K), fun ⟨j, k⟩ hjk => ?_⟩
    have hj : K ≤ j := hjk.1
    have hk : K ≤ k := hjk.2
    have hmin : K ≤ min j k := le_min hj hk
    have hbase := gromovProd_lip_base hConn x (modActCurve w a) (modActCurve w (γ j)) (modActCurve w (γ k))
    have hgp_w : gromovProd (CurveGraph n) (modActCurve w a) (modActCurve w (γ j)) (modActCurve w (γ k)) =
        gromovProd (CurveGraph n) a (γ j) (γ k) := by
      unfold gromovProd; rw [curveGraph_dist_modActCurve, curveGraph_dist_modActCurve, curveGraph_dist_modActCurve]
    have h1 := hgp_a j k
    have h2 : (K : ℝ) ≤ (min j k : ℕ) := by exact_mod_cast hmin
    have h3 : M + 2 * R + ((CurveGraph n).dist x (modActCurve w a) : ℝ) < c * (K : ℝ) := by
      have := (div_lt_iff₀ hc).mp hK; linarith
    have h4 : c * (K : ℝ) ≤ c * ((min j k : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h2 hc.le
    rw [hgp_w] at hbase
    linarith [(abs_le.mp hbase).1]
  let y : ℕ → Curve n := fun k => modActCurve g ((modActCurve f)^[k] α)
  let z : ℕ → Curve n := fun k => modActCurve g' ((modActCurve f')^[k] α')
  have hy_inf := hconv_inf f hf g α
  have hz_inf := hconv_inf f' hf' g' α'
  -- Suppose unbounded; then (y_k | z_k)_x → ∞.
  by_contra hno
  push Not at hno
  have hyz_inf : Filter.Tendsto (fun k : ℕ => gromovProd (CurveGraph n) x (y k) (z k)) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    rcases (hy_inf.eventually (Filter.eventually_ge_atTop (M + 2 * δ))).exists_forall_of_atTop with ⟨⟨K₁, K₂⟩, hKy⟩
    rcases (hz_inf.eventually (Filter.eventually_ge_atTop (M + 2 * δ))).exists_forall_of_atTop with ⟨⟨L₁, L₂⟩, hKz⟩
    let K := max (max K₁ K₂) (max L₁ L₂)
    let B₀ : ℝ := max (M + 2 * δ) (∑ k ∈ Finset.range K, |gromovProd (CurveGraph n) x (y k) (z k)| + 1)
    rcases hno B₀ with ⟨k₀, hk₀⟩
    have hk₀_ge : K ≤ k₀ := by
      by_contra hlt; push Not at hlt
      have hmem : k₀ ∈ Finset.range K := Finset.mem_range.mpr hlt
      have hle_sum : |gromovProd (CurveGraph n) x (y k₀) (z k₀)| ≤
          ∑ k ∈ Finset.range K, |gromovProd (CurveGraph n) x (y k) (z k)| :=
        Finset.single_le_sum (f := fun k => |gromovProd (CurveGraph n) x (y k) (z k)|) (fun _ _ => abs_nonneg _) hmem
      have hle_B₀ : gromovProd (CurveGraph n) x (y k₀) (z k₀) ≤ B₀ :=
        le_trans (le_abs_self _) (le_trans (by linarith) (le_max_right _ _))
      linarith
    have hk₀_gt : M + 2 * δ < gromovProd (CurveGraph n) x (y k₀) (z k₀) :=
      lt_of_le_of_lt (le_max_left _ _) hk₀
    rw [Filter.eventually_atTop]
    refine ⟨K, fun k hk => ?_⟩
    have h1 := hHyp x (y k) (z k) (y k₀)
    have h2 := hHyp x (y k₀) (z k) (z k₀)
    have h3 : M + 2 * δ ≤ gromovProd (CurveGraph n) x (y k) (y k₀) :=
      hKy (k, k₀) ⟨le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hk,
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hk₀_ge⟩
    have h4 : M + 2 * δ ≤ gromovProd (CurveGraph n) x (z k₀) (z k) :=
      hKz (k₀, k) ⟨le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk₀_ge,
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk⟩
    have h5 : M + δ ≤ gromovProd (CurveGraph n) x (y k₀) (z k) := by
      have : M + 2 * δ ≤ min (gromovProd (CurveGraph n) x (y k₀) (z k₀))
          (gromovProd (CurveGraph n) x (z k₀) (z k)) := le_min hk₀_gt.le h4
      linarith
    have h6 : M + δ ≤ min (gromovProd (CurveGraph n) x (y k) (y k₀))
        (gromovProd (CurveGraph n) x (y k₀) (z k)) := le_min (by linarith) h5
    linarith
  -- Now apply Klarreich boundary + unique ergodicity to get modActPMF g Fp = modActPMF g' Fp'.
  have hy_lim : Filter.Tendsto (fun k => curveToProj (y k)) Filter.atTop (nhds (modActPMF g Fp).1) := by
    rw [modActPMF_val]
    have hfun : (fun k => curveToProj (y k)) = fun k => modActProj g (curveToProj ((modActCurve f)^[k] α)) :=
      funext fun k => (modActProj_curveToProj g _).symm
    rw [hfun]
    exact ((continuous_modActProj g).tendsto Fp.1).comp (hFp_lim α)
  have hz_lim : Filter.Tendsto (fun k => curveToProj (z k)) Filter.atTop (nhds (modActPMF g' Fp').1) := by
    rw [modActPMF_val]
    have hfun : (fun k => curveToProj (z k)) = fun k => modActProj g' (curveToProj ((modActCurve f')^[k] α')) :=
      funext fun k => (modActProj_curveToProj g' _).symm
    rw [hfun]
    exact ((continuous_modActProj g').tendsto Fp'.1).comp (hFp'_lim α')
  have htop := hKl n hn x y z (modActPMF g Fp) (modActPMF g' Fp')
    (isMinimalPMF_modActPMF g hFp_min) (isMinimalPMF_modActPMF g' hFp'_min) hy_inf hz_inf hyz_inf hy_lim hz_lim
  have hfix_g : modActPMF (g * f * g⁻¹) (modActPMF g Fp) = modActPMF g Fp := by
    rw [← modActPMF_mul, mul_assoc, inv_mul_cancel, mul_one, modActPMF_mul, hFp_fix]
  have hue := hUE n hn (g * f * g⁻¹) (modActPMF g Fp) (isPseudoAnosov_conj g f hf)
    (isMinimalPMF_modActPMF g hFp_min) hfix_g
  exact hne (hue.2 (modActPMF g' Fp') (isMinimalPMF_modActPMF g' hFp'_min) htop)

/-- **Lemma 2.4**: If `τ(g) > 0` on `CurveGraph n`, then `g` is pseudo-Anosov. -/
lemma lemma_2_4_pA_of_pos_trans (hMM : MasurMinskyHyperbolic) {n : ℕ} (hn : 3 ≤ n)
    (g : ModGroup n) (x : Curve n) (hpos : 0 < stableTransLen (CurveGraph n) (modActCurve g) x) :
    IsPseudoAnosov g := by
  have hConn := (hMM n hn).2.1
  constructor
  · rintro ⟨k, hk, hpow⟩
    rw [iterate_modMul_one, modOne_eq_one] at hpow
    have h1 := stableTransLen_le_div (CurveGraph n) (modActCurve g) x hk
    rw [modActCurve_iterate, hpow, modActCurve_one, SimpleGraph.dist_self] at h1
    simp at h1; linarith
  · rintro ⟨S, hSne, _, hinv⟩
    rcases hSne with ⟨a, ha⟩
    have horb : ∀ k : ℕ, (modActCurve g)^[k] a ∈ S := by
      intro k; induction k with
      | zero => exact ha
      | succ k ih => rw [Function.iterate_succ_apply']; exact hinv _ ih
    have hex : ∃ m : ℕ, 1 ≤ m ∧ (modActCurve g)^[m] a = a := by
      rcases Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (⟨(modActCurve g)^[k] a, horb k⟩ : S)) with
        ⟨i, j, hne, heq⟩
      have heq' : (modActCurve g)^[i] a = (modActCurve g)^[j] a := congrArg Subtype.val heq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨j - i, by omega, ?_⟩
        have h1 : (modActCurve g)^[i] ((modActCurve g)^[j - i] a) = (modActCurve g)^[i] a := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le, heq']
        have := congrArg (modActCurve (g ^ i)⁻¹) h1
        simpa [modActCurve_iterate, ← modActCurve_mul, modActCurve_one] using this
      · refine ⟨i - j, by omega, ?_⟩
        have h1 : (modActCurve g)^[j] ((modActCurve g)^[i - j] a) = (modActCurve g)^[j] a := by
          rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hgt.le, heq']
        have := congrArg (modActCurve (g ^ j)⁻¹) h1
        simpa [modActCurve_iterate, ← modActCurve_mul, modActCurve_one] using this
    rcases hex with ⟨m, hm, hfix⟩
    rw [stableTransLen_basepoint_indep hConn (modActCurve g) (curveGraph_dist_modActCurve g) x a] at hpos
    have h1 := stableTransLen_le_div (CurveGraph n) (modActCurve g) a hm
    rw [hfix, SimpleGraph.dist_self] at h1
    simp at h1; linarith

/-! ## 6. Lemmas 2.5–2.8: Pseudo-Anosovs in normal subgroups -/

lemma modActCurve_faithful (hFaith : FarbMargalitCurveFaithful)
    (hSlopes : FourPuncturedSphereSlopes) (hPSL2 : FourPuncturedSpherePSL2)
    {n : ℕ} (hn : 3 ≤ n) (g : ModGroup n) (hfix : ∀ a : Curve n, modActCurve g a = a) :
    g = 1 := by
  by_cases h3 : n = 3
  · subst h3
    rcases hPSL2 with ⟨φ, hdet, _, hfaith, hact⟩
    have hfix_sl : ∀ p : FareySlope, sl2ActFarey (φ g) p = p := fun p => by
      rcases (hSlopes.1 p).exists with ⟨c, hc⟩
      have h1 := hact g p c hc
      rw [hfix c] at h1
      exact (hSlopes.2.1 c).unique h1 hc
    -- Test on (1, 0), (0, 1), (1, 1) to force φ g = ±1
    let u10 : {w : ℤ × ℤ // Int.gcd w.1 w.2 = 1} := ⟨(1, 0), by decide⟩
    let u01 : {w : ℤ × ℤ // Int.gcd w.1 w.2 = 1} := ⟨(0, 1), by decide⟩
    let u11 : {w : ℤ × ℤ // Int.gcd w.1 w.2 = 1} := ⟨(1, 1), by decide⟩
    have hrel_of_eq : ∀ u v : {w : ℤ × ℤ // Int.gcd w.1 w.2 = 1},
        (Quot.mk _ u : FareySlope) = Quot.mk _ v → FareySlopeRel u v := fun u v h =>
      (fareySlope_eq_iff u v).mp h
    rcases sl2ActFarey_mk (hdet g) u10 with ⟨_, h10⟩
    rcases sl2ActFarey_mk (hdet g) u01 with ⟨_, h01⟩
    rcases sl2ActFarey_mk (hdet g) u11 with ⟨_, h11⟩
    have r10 := hrel_of_eq _ _ (h10.symm.trans (hfix_sl _))
    have r01 := hrel_of_eq _ _ (h01.symm.trans (hfix_sl _))
    have r11 := hrel_of_eq _ _ (h11.symm.trans (hfix_sl _))
    simp only [FareySlopeRel, u10, u01, u11, Prod.mk.injEq, mul_one, mul_zero, add_zero, zero_add] at r10 r01 r11
    apply hfaith g
    rcases r10 with ⟨h00, h10'⟩ | ⟨h00, h10'⟩ <;> rcases r01 with ⟨h01', h11'⟩ | ⟨h01', h11'⟩
    · left; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h10', h01', h11']
    · exfalso; rcases r11 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
    · exfalso; rcases r11 with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
    · right; ext i j; fin_cases i <;> fin_cases j <;> simp [h00, h10', h01', h11']
  · exact hFaith n (by omega) g hfix

/-- **Lemma 2.6**, for any minimal point `F` of `PMF n` in place of `F_f^+`. The class `T` is the one that
`DehnTwistConvergence` gives for the curve `a`. -/
lemma lemma_2_6_not_fix_twist_orbit
    (hPMF : ThurstonPMFCompactHausdorff) (hEmb : ThurstonCurveEmbeddingPMF)
    (hTw : DehnTwistConvergence) (hNT : NielsenThurstonDynamics)
    {n : ℕ} (hn : 3 ≤ n) (φ₀ : ModGroup n) (hφ₀ : IsPseudoAnosov φ₀)
    (F : PMF n) (hF : IsMinimalPMF F) (a : Curve n) :
    ∃ T : ModGroup n, (∀ G : PMF n, IsMinimalPMF G →
      Filter.Tendsto (fun j => ((modActPMF T)^[j] G).1) Filter.atTop (nhds (curveToProj a))) ∧
      ∃ j : ℕ, modActPMF φ₀ ((modActPMF T)^[j] F) ≠ (modActPMF T)^[j] F := by
  rcases hTw n hn a with ⟨T, hT⟩
  refine ⟨T, hT, ?_⟩
  by_contra hno; push Not at hno
  have hlim : Filter.Tendsto (fun j => ((modActPMF T)^[j] F).1) Filter.atTop (nhds (curveToProj a)) := hT F hF
  have hlim2 : Filter.Tendsto (fun j => modActProj φ₀ ((modActPMF T)^[j] F).1) Filter.atTop
      (nhds (modActProj φ₀ (curveToProj a))) := ((continuous_modActProj φ₀).tendsto _).comp hlim
  have hlim_eq : (fun j => modActProj φ₀ ((modActPMF T)^[j] F).1) = fun j => ((modActPMF T)^[j] F).1 :=
    funext fun j => by rw [← modActPMF_val, hno j]
  rw [hlim_eq] at hlim2
  have ha_pmf : curveToProj a ∈ {p : ProjCurveFunc n | p ≠ zeroProjFunc n ∧ p ∈ closure (Set.range (curveToProj (n := n)))} :=
    ⟨(hEmb n hn a).1, subset_closure ⟨a, rfl⟩⟩
  have hφa_pmf : curveToProj (modActCurve φ₀ a) ∈ {p : ProjCurveFunc n | p ≠ zeroProjFunc n ∧ p ∈ closure (Set.range (curveToProj (n := n)))} :=
    ⟨(hEmb n hn _).1, subset_closure ⟨modActCurve φ₀ a, rfl⟩⟩
  let pa : PMF n := ⟨curveToProj a, ha_pmf⟩
  let pφa : PMF n := ⟨curveToProj (modActCurve φ₀ a), hφa_pmf⟩
  haveI : T2Space (PMF n) := (hPMF n hn).2
  have ht1 : Filter.Tendsto (fun j => (modActPMF T)^[j] F) Filter.atTop (nhds pa) :=
    tendsto_subtype_rng.mpr hlim
  have ht2 : Filter.Tendsto (fun j => (modActPMF T)^[j] F) Filter.atTop (nhds pφa) :=
    tendsto_subtype_rng.mpr (by rwa [modActProj_curveToProj] at hlim2)
  have heq : pa = pφa := tendsto_nhds_unique ht1 ht2
  have hca : modActCurve φ₀ a = a := (hEmb n hn a).2 (modActCurve φ₀ a) (congrArg Subtype.val heq) |>.symm
  exact hφ₀.2 ⟨{a}, Finset.singleton_nonempty a, fun u hu v hv hne => by
    rw [Finset.mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) hne,
    fun u hu => by rw [Finset.mem_singleton] at hu ⊢; rw [hu, hca]⟩

/-- **Lemma 2.5**: Every nontrivial normal subgroup `H` of `ModGroup n` contains a pseudo-Anosov. -/
lemma lemma_2_5_normal_has_pA
    (hSlopes : FourPuncturedSphereSlopes) (hPSL2 : FourPuncturedSpherePSL2)
    (hFaith : FarbMargalitCurveFaithful) (hPMF : ThurstonPMFCompactHausdorff)
    (hEmb : ThurstonCurveEmbeddingPMF) (hNT : NielsenThurstonDynamics)
    (hUE : PseudoAnosovUniqueErgodicity) (hTw : DehnTwistConvergence)
    (hPA : ThurstonPennerPseudoAnosov) (hMM : MasurMinskyHyperbolic)
    (hMMPos : MasurMinskyPositiveTranslation) (hKl : KlarreichBoundary)
    (hBH : BridsonHaefligerQuasiGeodesic)
    {n : ℕ} (hn : 3 ≤ n) (H : Subgroup (ModGroup n)) [H.Normal] (hH : H ≠ ⊥) :
    ∃ h ∈ H, IsPseudoAnosov h := by
  have hConn := (hMM n hn).2.1
  rcases (hMM n hn).1 with ⟨x⟩
  rcases (hMM n hn).2.2 with ⟨δ, hδ, hHyp⟩
  have hex_w : ∃ w ∈ H, w ≠ 1 := by
    by_contra h; push Not at h; apply hH
    ext g; simp only [Subgroup.mem_bot]; exact ⟨fun hg => h g hg, fun hg => hg ▸ H.one_mem⟩
  rcases hex_w with ⟨w, hwH, hw1⟩
  -- Step 1: ∃ pseudo-Anosov f with w F_f^+ ≠ F_f^+ and w F_f^- ≠ F_f^-
  have hstep1 : ∃ f : ModGroup n, IsPseudoAnosov f ∧ ∃ Fp Fm : PMF n,
      Fp ≠ Fm ∧ IsMinimalPMF Fp ∧ IsMinimalPMF Fm ∧
      modActPMF f Fp = Fp ∧ modActPMF f Fm = Fm ∧
      (∀ a : Curve n, Filter.Tendsto (fun k => curveToProj ((modActCurve f)^[k] a)) Filter.atTop (nhds Fp.1) ∧
        Filter.Tendsto (fun k => curveToProj ((modActCurve f⁻¹)^[k] a)) Filter.atTop (nhds Fm.1)) ∧
      modActPMF w Fp ≠ Fp ∧ modActPMF w Fm ≠ Fm := by
    by_contra hno
    -- Show w fixes every curve a, contradicting w ≠ 1.
    apply hw1
    apply modActCurve_faithful hFaith hSlopes hPSL2 hn w
    intro a
    rcases hPA n hn with ⟨f₀, hf₀⟩
    rcases hNT n hn f₀ hf₀ with ⟨Fp0, Fm0, hne0, hminp0, hminm0, hfixp0, hfixm0, hlim0⟩
    rcases hTw n hn a with ⟨T, hT⟩
    -- For every j, f_j = T^j f_0 T^{-j} is pA with fixed points T^j Fp0, T^j Fm0, so w fixes one of them
    have hfix_one : ∀ j : ℕ, modActPMF w ((modActPMF T)^[j] Fp0) = (modActPMF T)^[j] Fp0 ∨
        modActPMF w ((modActPMF T)^[j] Fm0) = (modActPMF T)^[j] Fm0 := by
      intro j
      have hiter_pmf : ∀ G : PMF n, (modActPMF T)^[j] G = modActPMF (T ^ j) G := fun G => by
        induction j with
        | zero => simp [modActPMF_one]
        | succ j ih => rw [Function.iterate_succ_apply', ih, pow_succ', modActPMF_mul]
      let fj := T ^ j * f₀ * (T ^ j)⁻¹
      have hfj : IsPseudoAnosov fj := isPseudoAnosov_conj (T ^ j) f₀ hf₀
      let Fpj := modActPMF (T ^ j) Fp0
      let Fmj := modActPMF (T ^ j) Fm0
      by_contra hboth; push Not at hboth
      apply hno
      refine ⟨fj, hfj, Fpj, Fmj, fun h => hne0 (by
        have := congrArg (modActPMF (T ^ j)⁻¹) h
        simpa [Fpj, Fmj, ← modActPMF_mul, modActPMF_one] using this),
        isMinimalPMF_modActPMF _ hminp0, isMinimalPMF_modActPMF _ hminm0,
        by dsimp [fj, Fpj]; rw [← modActPMF_mul, mul_assoc, inv_mul_cancel, mul_one, modActPMF_mul, hfixp0],
        by dsimp [fj, Fmj]; rw [← modActPMF_mul, mul_assoc, inv_mul_cancel, mul_one, modActPMF_mul, hfixm0],
        fun c => ?_, ?_, ?_⟩
      · constructor
        · have hfun : (fun k => curveToProj ((modActCurve fj)^[k] c)) =
              fun k => modActProj (T ^ j) (curveToProj ((modActCurve f₀)^[k] (modActCurve (T ^ j)⁻¹ c))) := by
            funext k
            rw [modActProj_curveToProj, modActCurve_iterate, modActCurve_iterate,
              show fj = T ^ j * f₀ * (T ^ j)⁻¹ from rfl, conj_pow]
            simp only [← modActCurve_mul, mul_assoc]
          rw [hfun, show Fpj.1 = modActProj (T ^ j) Fp0.1 from modActPMF_val _ _]
          exact ((continuous_modActProj (T ^ j)).tendsto _).comp (hlim0 _).1
        · have hfun : (fun k => curveToProj ((modActCurve fj⁻¹)^[k] c)) =
              fun k => modActProj (T ^ j) (curveToProj ((modActCurve f₀⁻¹)^[k] (modActCurve (T ^ j)⁻¹ c))) := by
            funext k
            rw [modActProj_curveToProj, modActCurve_iterate, modActCurve_iterate]
            have hinv : fj⁻¹ = T ^ j * f₀⁻¹ * (T ^ j)⁻¹ := by dsimp [fj]; group
            rw [hinv, conj_pow]; simp only [← modActCurve_mul, mul_assoc]
          rw [hfun, show Fmj.1 = modActProj (T ^ j) Fm0.1 from modActPMF_val _ _]
          exact ((continuous_modActProj (T ^ j)).tendsto _).comp (hlim0 _).2
      · change modActPMF w (modActPMF (T ^ j) Fp0) ≠ modActPMF (T ^ j) Fp0
        rw [← hiter_pmf]; exact hboth.1
      · change modActPMF w (modActPMF (T ^ j) Fm0) ≠ modActPMF (T ^ j) Fm0
        rw [← hiter_pmf]; exact hboth.2
    -- By pigeonhole, one of the two sets {j | w fixes T^j Fp0} or {j | w fixes T^j Fm0} is infinite.
    have hinf : (∃ F₀ : PMF n, IsMinimalPMF F₀ ∧
        ∀ N : ℕ, ∃ j ≥ N, modActPMF w ((modActPMF T)^[j] F₀) = (modActPMF T)^[j] F₀) := by
      by_cases h1 : ∀ N : ℕ, ∃ j ≥ N, modActPMF w ((modActPMF T)^[j] Fp0) = (modActPMF T)^[j] Fp0
      · exact ⟨Fp0, hminp0, h1⟩
      · push Not at h1; rcases h1 with ⟨N₀, hN₀⟩
        refine ⟨Fm0, hminm0, fun N => ⟨max N N₀, le_max_left _ _, ?_⟩⟩
        exact (hfix_one (max N N₀)).resolve_left (hN₀ (max N N₀) (le_max_right _ _))
    rcases hinf with ⟨F₀, hF₀min, hF₀inf⟩
    -- Extract strictly increasing subsequence j_k with w fixing T^{j_k} F₀, pass to limit [a]
    let seq : ℕ → ℕ := fun k => Nat.rec (Classical.choose (hF₀inf 0))
      (fun _ prev => Classical.choose (hF₀inf (prev + 1))) k
    have hseq_fix : ∀ k, modActPMF w ((modActPMF T)^[seq k] F₀) = (modActPMF T)^[seq k] F₀ := fun k => by
      cases k with
      | zero => exact (Classical.choose_spec (hF₀inf 0)).2
      | succ k => exact (Classical.choose_spec (hF₀inf (seq k + 1))).2
    have hseq_mono : StrictMono seq := strictMono_nat_of_lt_succ fun k => by
      have := (Classical.choose_spec (hF₀inf (seq k + 1))).1
      change seq k < Classical.choose (hF₀inf (seq k + 1))
      omega
    have hlim : Filter.Tendsto (fun k => ((modActPMF T)^[seq k] F₀).1) Filter.atTop (nhds (curveToProj a)) :=
      (hT F₀ hF₀min).comp hseq_mono.tendsto_atTop
    have hlim2 : Filter.Tendsto (fun k => modActProj w ((modActPMF T)^[seq k] F₀).1) Filter.atTop
        (nhds (modActProj w (curveToProj a))) := ((continuous_modActProj w).tendsto _).comp hlim
    have hlim_eq : (fun k => modActProj w ((modActPMF T)^[seq k] F₀).1) = fun k => ((modActPMF T)^[seq k] F₀).1 :=
      funext fun k => by rw [← modActPMF_val, hseq_fix k]
    rw [hlim_eq] at hlim2
    let pa : PMF n := ⟨curveToProj a, (hEmb n hn a).1, subset_closure ⟨a, rfl⟩⟩
    let pwa : PMF n := ⟨curveToProj (modActCurve w a), (hEmb n hn _).1, subset_closure ⟨modActCurve w a, rfl⟩⟩
    haveI : T2Space (PMF n) := (hPMF n hn).2
    have heq : pa = pwa := tendsto_nhds_unique (tendsto_subtype_rng.mpr hlim)
      (tendsto_subtype_rng.mpr (by rwa [modActProj_curveToProj] at hlim2))
    exact ((hEmb n hn a).2 (modActCurve w a) (congrArg Subtype.val heq)).symm
  rcases hstep1 with ⟨f, hf, Fp, Fm, hne, hminp, hminm, hfixp, hfixm, hlim, hwp, hwm⟩
  -- Step 2: u_k = f_1^k f_2^k = w * (f^k w⁻¹ f^{-k}) ∈ H has τ(u_k) > 0 for large k.
  let f₁ := w * f * w⁻¹
  let f₂ := f⁻¹
  have hf₁ : IsPseudoAnosov f₁ := isPseudoAnosov_conj w f hf
  have hf₂ : IsPseudoAnosov f₂ := isPseudoAnosov_inv hf
  set t := stableTransLen (CurveGraph n) (modActCurve f) x
  have ht : 0 < t := pos_trans_curve hSlopes hPSL2 hMM hMMPos hn f hf x
  have ht1 : stableTransLen (CurveGraph n) (modActCurve f₁) x = t :=
    stableTransLen_curve_conj hConn w f x
  have ht2 : stableTransLen (CurveGraph n) (modActCurve f₂) x = t :=
    stableTransLen_curve_inv hConn f x
  -- Apply Lemma 2.3 twice: b_k = (f_1^{-k} x | f_2^k x)_x and B_k = (f_1^k x | f_2^{-k} x)_x are bounded.
  have hfixp_inv : modActPMF f⁻¹ Fm = Fm := by
    have := congrArg (modActPMF f⁻¹) hfixm
    symm; simpa [← modActPMF_mul, modActPMF_one] using this
  have hlim_inv : ∀ a : Curve n, Filter.Tendsto (fun k => curveToProj ((modActCurve f⁻¹)^[k] a)) Filter.atTop (nhds Fm.1) :=
    fun a => (hlim a).2
  have hb_bd : ∃ b : ℝ, ∀ k : ℕ,
      gromovProd (CurveGraph n) x ((modActCurve f₁⁻¹)^[k] x) ((modActCurve f₂)^[k] x) ≤ b := by
    rcases lemma_2_3_gromov_bounded hSlopes hPSL2 hMM hMMPos hNT hUE hKl hBH hn f⁻¹ f⁻¹ w 1
        hf₂ hf₂ Fm Fp Fm Fp hminm hfixp_inv hlim_inv hminm hfixp_inv hlim_inv
        (by rw [modActPMF_one]; exact hwm) (modActCurve w⁻¹ x) x x with ⟨b, hb⟩
    refine ⟨b, fun k => ?_⟩
    have h1 : (modActCurve f₁⁻¹)^[k] x = modActCurve w ((modActCurve f⁻¹)^[k] (modActCurve w⁻¹ x)) := by
      rw [modActCurve_iterate, modActCurve_iterate]
      have hinv : f₁⁻¹ = w * f⁻¹ * w⁻¹ := by dsimp [f₁]; group
      rw [hinv, conj_pow]; simp only [← modActCurve_mul, mul_assoc]
    have h2 : (modActCurve f₂)^[k] x = modActCurve 1 ((modActCurve f⁻¹)^[k] x) := by
      rw [modActCurve_one]
    rw [h1, h2]; exact hb k
  have hB_bd : ∃ B : ℝ, ∀ k : ℕ,
      gromovProd (CurveGraph n) x ((modActCurve f₁)^[k] x) ((modActCurve f₂⁻¹)^[k] x) ≤ B := by
    rcases lemma_2_3_gromov_bounded hSlopes hPSL2 hMM hMMPos hNT hUE hKl hBH hn f f w 1
        hf hf Fp Fm Fp Fm hminp hfixp (fun a => (hlim a).1) hminp hfixp (fun a => (hlim a).1)
        (by rw [modActPMF_one]; exact hwp) (modActCurve w⁻¹ x) x x with ⟨B, hB⟩
    refine ⟨B, fun k => ?_⟩
    have h1 : (modActCurve f₁)^[k] x = modActCurve w ((modActCurve f)^[k] (modActCurve w⁻¹ x)) := by
      rw [modActCurve_iterate, modActCurve_iterate]
      rw [show f₁ = w * f * w⁻¹ from rfl, conj_pow]; simp only [← modActCurve_mul, mul_assoc]
    have h2 : (modActCurve f₂⁻¹)^[k] x = modActCurve 1 ((modActCurve f)^[k] x) := by
      rw [modActCurve_one, show f₂⁻¹ = f from inv_inv f]
    rw [h1, h2]; exact hB k
  rcases hb_bd with ⟨b, hb⟩
  rcases hB_bd with ⟨B, hB⟩
  -- Pick k ≥ 1 large enough that k * t > max (b + B + 2 δ) (b + B + 3 δ) + 1
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt ((max 0 b + max 0 B + 3 * δ + 1) / t)
  let k := max k₀ 1
  have hk1 : 1 ≤ k := le_max_right k₀ 1
  have hkt : max 0 b + max 0 B + 3 * δ + 1 < k * t := by
    have hk' : (max 0 b + max 0 B + 3 * δ + 1) / t < k := lt_of_lt_of_le hk₀ (by exact_mod_cast le_max_left k₀ 1)
    exact (div_lt_iff₀ ht).mp hk'
  let uk := f₁ ^ k * f₂ ^ k
  have huk_mem : uk ∈ H := by
    have heq : uk = w * (f ^ k * w⁻¹ * (f ^ k)⁻¹) := by
      dsimp [uk, f₁, f₂]; rw [conj_pow, inv_pow]; group
    rw [heq]
    exact H.mul_mem hwH (Subgroup.Normal.conj_mem ‹H.Normal› _ (H.inv_mem hwH) (f ^ k))
  -- Apply Lemma 2.2 to uk.
  have hd_f1 : k * t ≤ ((CurveGraph n).dist x ((modActCurve f₁)^[k] x) : ℝ) := by
    have h1 := stableTransLen_le_div (CurveGraph n) (modActCurve f₁) x hk1
    rw [ht1] at h1
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < k)).mp h1
    linarith
  have hd_f1_inv : k * t ≤ ((CurveGraph n).dist x ((modActCurve f₁⁻¹)^[k] x) : ℝ) := by
    have h1 := stableTransLen_le_div (CurveGraph n) (modActCurve f₁⁻¹) x hk1
    rw [stableTransLen_curve_inv hConn, ht1] at h1
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < k)).mp h1
    linarith
  have hd_f2 : k * t ≤ ((CurveGraph n).dist x ((modActCurve f₂)^[k] x) : ℝ) := by
    have h1 := stableTransLen_le_div (CurveGraph n) (modActCurve f₂) x hk1
    rw [ht2] at h1
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < k)).mp h1
    linarith
  have hdeq1 : (CurveGraph n).dist x ((modActCurve f₁⁻¹)^[k] x) = (CurveGraph n).dist x ((modActCurve f₁)^[k] x) := by
    rw [modActCurve_iterate, modActCurve_iterate, inv_pow,
      ← curveGraph_dist_modActCurve (f₁ ^ k) x (modActCurve (f₁ ^ k)⁻¹ x),
      ← modActCurve_mul, mul_inv_cancel, modActCurve_one, SimpleGraph.dist_comm]
  have hdeq2 : (CurveGraph n).dist x ((modActCurve f₂⁻¹)^[k] x) = (CurveGraph n).dist x ((modActCurve f₂)^[k] x) := by
    rw [modActCurve_iterate, modActCurve_iterate, inv_pow,
      ← curveGraph_dist_modActCurve (f₂ ^ k) x (modActCurve (f₂ ^ k)⁻¹ x),
      ← modActCurve_mul, mul_inv_cancel, modActCurve_one, SimpleGraph.dist_comm]
  set pk := modActCurve uk x
  set qk := modActCurve uk⁻¹ x
  set ℓk : ℝ := ((CurveGraph n).dist x pk : ℝ)
  set bk : ℝ := gromovProd (CurveGraph n) x ((modActCurve f₁⁻¹)^[k] x) ((modActCurve f₂)^[k] x)
  have hℓk_eq : ℓk = ((CurveGraph n).dist x ((modActCurve f₁⁻¹)^[k] x) : ℝ) +
      ((CurveGraph n).dist x ((modActCurve f₂)^[k] x) : ℝ) - 2 * bk := by
    have hd : (CurveGraph n).dist x pk = (CurveGraph n).dist ((modActCurve f₁⁻¹)^[k] x) ((modActCurve f₂)^[k] x) := by
      dsimp [pk, uk]
      rw [modActCurve_iterate, modActCurve_iterate, inv_pow f₁ k,
        ← curveGraph_dist_modActCurve (f₁ ^ k)⁻¹ x (modActCurve (f₁ ^ k * f₂ ^ k) x),
        ← modActCurve_mul, ← mul_assoc, inv_mul_cancel, one_mul]
    dsimp [ℓk, bk, gromovProd]; rw [hd]; ring
  have hgp_p : gromovProd (CurveGraph n) x pk ((modActCurve f₁)^[k] x) =
      ((CurveGraph n).dist x ((modActCurve f₁)^[k] x) : ℝ) - bk := by
    have hd : (CurveGraph n).dist pk ((modActCurve f₁)^[k] x) = (CurveGraph n).dist x ((modActCurve f₂)^[k] x) := by
      dsimp [pk, uk]
      rw [modActCurve_iterate, modActCurve_iterate, modActCurve_mul, curveGraph_dist_modActCurve, SimpleGraph.dist_comm]
    dsimp [gromovProd]; rw [hd, ← hdeq1]; linarith [hℓk_eq]
  have hgp_q : gromovProd (CurveGraph n) x qk ((modActCurve f₂⁻¹)^[k] x) =
      ((CurveGraph n).dist x ((modActCurve f₂)^[k] x) : ℝ) - bk := by
    have hd1 : (CurveGraph n).dist x qk = (CurveGraph n).dist x pk := by
      dsimp [pk, qk]
      rw [← curveGraph_dist_modActCurve uk x (modActCurve uk⁻¹ x), ← modActCurve_mul,
        mul_inv_cancel, modActCurve_one, SimpleGraph.dist_comm]
    have hd2 : (CurveGraph n).dist qk ((modActCurve f₂⁻¹)^[k] x) = (CurveGraph n).dist x ((modActCurve f₁⁻¹)^[k] x) := by
      dsimp [qk, uk]
      rw [mul_inv_rev, modActCurve_iterate, modActCurve_iterate, inv_pow f₂ k, inv_pow f₁ k,
        modActCurve_mul, curveGraph_dist_modActCurve (f₂ ^ k)⁻¹, SimpleGraph.dist_comm]
    dsimp [gromovProd]; rw [hd1, hd2, hdeq2]; linarith [hℓk_eq]
  have ha_le : gromovProd (CurveGraph n) x pk qk ≤ B + 2 * δ := by
    have h1 := hHyp x ((modActCurve f₁)^[k] x) ((modActCurve f₂⁻¹)^[k] x) pk
    have h2 := hHyp x pk ((modActCurve f₂⁻¹)^[k] x) qk
    have hBk := hB k
    have hbk := hb k
    have hp_ge : B + 2 * δ < gromovProd (CurveGraph n) x ((modActCurve f₁)^[k] x) pk := by
      rw [gromovProd_symm, hgp_p]
      have : b ≤ max 0 b := le_max_right 0 b
      have : B ≤ max 0 B := le_max_right 0 B
      linarith
    have hq_ge : B + 2 * δ < gromovProd (CurveGraph n) x qk ((modActCurve f₂⁻¹)^[k] x) := by
      rw [hgp_q]
      have : b ≤ max 0 b := le_max_right 0 b
      have : B ≤ max 0 B := le_max_right 0 B
      linarith
    by_contra hgt; push Not at hgt
    have hm2 : B + δ < gromovProd (CurveGraph n) x pk ((modActCurve f₂⁻¹)^[k] x) := by
      have : B + 2 * δ < min (gromovProd (CurveGraph n) x pk qk)
          (gromovProd (CurveGraph n) x qk ((modActCurve f₂⁻¹)^[k] x)) := lt_min hgt hq_ge
      linarith
    have hm1 : B + δ < min (gromovProd (CurveGraph n) x ((modActCurve f₁)^[k] x) pk)
        (gromovProd (CurveGraph n) x pk ((modActCurve f₂⁻¹)^[k] x)) := lt_min (by linarith) hm2
    linarith
  have hℓk_gt : 2 * gromovProd (CurveGraph n) x pk qk + 2 * δ < ℓk := by
    have hbk := hb k
    have : b ≤ max 0 b := le_max_right 0 b
    have : B ≤ max 0 B := le_max_right 0 B
    linarith
  have htau_uk : 0 < stableTransLen (CurveGraph n) (modActCurve uk) x := by
    have hlow := lemma_2_2_trans_lower' hConn hHyp (modActCurve uk) (modActCurve uk⁻¹)
      (curveGraph_dist_modActCurve uk) (fun a => by rw [← modActCurve_mul, mul_inv_cancel, modActCurve_one]) x hℓk_gt
    linarith
  exact ⟨uk, huk_mem, lemma_2_4_pA_of_pos_trans hMM hn uk x htau_uk⟩

/-- **Lemma 2.7**: The intersection of two non-central normal subgroups of `Bₙ` is non-central. -/
lemma lemma_2_7_inter_noncentral
    (hBirm : BirmanBraidMappingClass)
    (hSlopes : FourPuncturedSphereSlopes) (hPSL2 : FourPuncturedSpherePSL2)
    (hFaith : FarbMargalitCurveFaithful) (hPMF : ThurstonPMFCompactHausdorff)
    (hEmb : ThurstonCurveEmbeddingPMF) (hNT : NielsenThurstonDynamics)
    (hUE : PseudoAnosovUniqueErgodicity) (hTw : DehnTwistConvergence)
    (hPA : ThurstonPennerPseudoAnosov) (hMM : MasurMinskyHyperbolic)
    (hMMPos : MasurMinskyPositiveTranslation) (hKl : KlarreichBoundary)
    (hBH : BridsonHaefligerQuasiGeodesic)
    {n : ℕ} (hn : 3 ≤ n) (N₁ N₂ : Subgroup (BraidGroup n)) [N₁.Normal] [N₂.Normal]
    (h1 : ¬ N₁ ≤ Subgroup.center (BraidGroup n)) (h2 : ¬ N₂ ≤ Subgroup.center (BraidGroup n)) :
    ¬ (N₁ ⊓ N₂ ≤ Subgroup.center (BraidGroup n)) := by
  let π := braidToModHom hBirm hn
  have hsurj : Function.Surjective π := braidToModHom_surjective hBirm hn
  have hker : π.ker = Subgroup.center (BraidGroup n) := braidToModHom_ker hBirm hn
  let H₁ := N₁.map π
  let H₂ := N₂.map π
  haveI : H₁.Normal := ⟨fun g ⟨x, hx, hgx⟩ y => by
    rcases hsurj y with ⟨z, rfl⟩
    exact ⟨z * x * z⁻¹, Subgroup.Normal.conj_mem ‹N₁.Normal› x hx z, by simp [map_mul, map_inv, hgx]⟩⟩
  haveI : H₂.Normal := ⟨fun g ⟨x, hx, hgx⟩ y => by
    rcases hsurj y with ⟨z, rfl⟩
    exact ⟨z * x * z⁻¹, Subgroup.Normal.conj_mem ‹N₂.Normal› x hx z, by simp [map_mul, map_inv, hgx]⟩⟩
  have hH1 : H₁ ≠ ⊥ := by
    intro hbot; apply h1; intro x hx
    rw [← hker, MonoidHom.mem_ker]
    have : π x ∈ H₁ := ⟨x, hx, rfl⟩
    rwa [hbot, Subgroup.mem_bot] at this
  have hH2 : H₂ ≠ ⊥ := by
    intro hbot; apply h2; intro x hx
    rw [← hker, MonoidHom.mem_ker]
    have : π x ∈ H₂ := ⟨x, hx, rfl⟩
    rwa [hbot, Subgroup.mem_bot] at this
  rcases lemma_2_5_normal_has_pA hSlopes hPSL2 hFaith hPMF hEmb hNT hUE hTw hPA hMM hMMPos hKl hBH hn H₁ hH1 with
    ⟨f, hfH1, hfpA⟩
  rcases lemma_2_5_normal_has_pA hSlopes hPSL2 hFaith hPMF hEmb hNT hUE hTw hPA hMM hMMPos hKl hBH hn H₂ hH2 with
    ⟨φ₀, hφH2, hφpA⟩
  intro hle
  -- If N₁ ⊓ N₂ ≤ Z(Bₙ), then [H₁, H₂] = 1, so φ₀ commutes with every element of H₁.
  have hcomm : ∀ u ∈ H₁, ∀ v ∈ H₂, u * v = v * u := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have hcomm_xy : x * y * x⁻¹ * y⁻¹ ∈ N₁ ⊓ N₂ := by
      refine ⟨?_, ?_⟩
      · have : x * (y * x⁻¹ * y⁻¹) ∈ N₁ := N₁.mul_mem hx (Subgroup.Normal.conj_mem ‹N₁.Normal› _ (N₁.inv_mem hx) y)
        simpa [mul_assoc] using this
      · have : (x * y * x⁻¹) * y⁻¹ ∈ N₂ := N₂.mul_mem (Subgroup.Normal.conj_mem ‹N₂.Normal› _ hy x) (N₂.inv_mem hy)
        simpa [mul_assoc] using this
    have h1 : π (x * y * x⁻¹ * y⁻¹) = 1 := by
      rw [← MonoidHom.mem_ker, hker]; exact hle hcomm_xy
    simp only [map_mul, map_inv] at h1
    have := congrArg (· * (π y * π x)) h1
    simpa [mul_assoc] using this
  rcases hNT n hn f hfpA with ⟨Fp, Fm, _, hminp, _, hfixp, _, hlimp⟩
  rcases (hMM n hn).1 with ⟨a⟩
  rcases lemma_2_6_not_fix_twist_orbit hPMF hEmb hTw hNT hn φ₀ hφpA Fp hminp a with ⟨T, _, j, hj⟩
  -- T^j f T^{-j} ∈ H₁ commutes with φ₀, hence φ₀ fixes T^j Fp.
  have hiter_pmf : ∀ (m : ℕ) (G : PMF n), (modActPMF T)^[m] G = modActPMF (T ^ m) G := fun m G => by
    induction m with
    | zero => simp [modActPMF_one]
    | succ m ih => rw [Function.iterate_succ_apply', ih, pow_succ', modActPMF_mul]
  let fj := T ^ j * f * (T ^ j)⁻¹
  have hfjH1 : fj ∈ H₁ := Subgroup.Normal.conj_mem ‹H₁.Normal› f hfH1 (T ^ j)
  have hcfj : fj * φ₀ = φ₀ * fj := hcomm fj hfjH1 φ₀ hφH2
  -- Show φ₀ fixes modActPMF (T^j) Fp (as unique attracting limit of fj^k [a]).
  have hlim_fj : Filter.Tendsto (fun k => curveToProj ((modActCurve fj)^[k] a)) Filter.atTop
      (nhds (modActPMF (T ^ j) Fp).1) := by
    have hfun : (fun k => curveToProj ((modActCurve fj)^[k] a)) =
        fun k => modActProj (T ^ j) (curveToProj ((modActCurve f)^[k] (modActCurve (T ^ j)⁻¹ a))) := by
      funext k
      rw [modActProj_curveToProj, modActCurve_iterate, modActCurve_iterate,
        show fj = T ^ j * f * (T ^ j)⁻¹ from rfl, conj_pow]
      simp only [← modActCurve_mul, mul_assoc]
    rw [hfun, modActPMF_val]
    exact ((continuous_modActProj (T ^ j)).tendsto _).comp (hlimp _).1
  have hlim_fj2 : Filter.Tendsto (fun k => curveToProj ((modActCurve fj)^[k] (modActCurve φ₀ a))) Filter.atTop
      (nhds (modActPMF (T ^ j) Fp).1) := by
    have hfun : (fun k => curveToProj ((modActCurve fj)^[k] (modActCurve φ₀ a))) =
        fun k => modActProj (T ^ j) (curveToProj ((modActCurve f)^[k] (modActCurve ((T ^ j)⁻¹ * φ₀) a))) := by
      funext k
      rw [modActProj_curveToProj, modActCurve_iterate, modActCurve_iterate,
        show fj = T ^ j * f * (T ^ j)⁻¹ from rfl, conj_pow]
      simp only [← modActCurve_mul, mul_assoc]
    rw [hfun, modActPMF_val]
    exact ((continuous_modActProj (T ^ j)).tendsto _).comp (hlimp _).1
  have hlim_φ : Filter.Tendsto (fun k => curveToProj ((modActCurve fj)^[k] (modActCurve φ₀ a))) Filter.atTop
      (nhds (modActPMF φ₀ (modActPMF (T ^ j) Fp)).1) := by
    have hfun : (fun k => curveToProj ((modActCurve fj)^[k] (modActCurve φ₀ a))) =
        fun k => modActProj φ₀ (curveToProj ((modActCurve fj)^[k] a)) := by
      funext k
      rw [modActProj_curveToProj, modActCurve_iterate, modActCurve_iterate, ← modActCurve_mul, ← modActCurve_mul]
      have hcpow : fj ^ k * φ₀ = φ₀ * fj ^ k := Commute.pow_left hcfj k
      rw [hcpow]
    rw [hfun, modActPMF_val]
    exact ((continuous_modActProj φ₀).tendsto _).comp hlim_fj
  have : T2Space (PMF n) := (hPMF n hn).2
  let seqPMF : ℕ → PMF n := fun k =>
    ⟨curveToProj ((modActCurve fj)^[k] (modActCurve φ₀ a)), (hEmb n hn _).1, subset_closure ⟨_, rfl⟩⟩
  have h1 : Filter.Tendsto seqPMF Filter.atTop (nhds (modActPMF φ₀ (modActPMF (T ^ j) Fp))) :=
    tendsto_subtype_rng.mpr hlim_φ
  have h2 : Filter.Tendsto seqPMF Filter.atTop (nhds (modActPMF (T ^ j) Fp)) :=
    tendsto_subtype_rng.mpr hlim_fj2
  have heq : modActPMF φ₀ (modActPMF (T ^ j) Fp) = modActPMF (T ^ j) Fp :=
    tendsto_nhds_unique h1 h2
  rw [← hiter_pmf j] at heq
  exact hj heq

/-- **Lemma 2.8**: For any nontrivial normal subgroup `H ⊴ ModGroup n` and any `b ∈ ModGroup n`,
there is a pseudo-Anosov `h ∈ H` with `b F_h^+ ≠ F_h^-`. -/
lemma lemma_2_8_disjoint_foliation
    (hSlopes : FourPuncturedSphereSlopes) (hPSL2 : FourPuncturedSpherePSL2)
    (hFaith : FarbMargalitCurveFaithful) (hPMF : ThurstonPMFCompactHausdorff)
    (hEmb : ThurstonCurveEmbeddingPMF) (hNT : NielsenThurstonDynamics)
    (hUE : PseudoAnosovUniqueErgodicity) (hTw : DehnTwistConvergence)
    (hPA : ThurstonPennerPseudoAnosov) (hMM : MasurMinskyHyperbolic)
    (hMMPos : MasurMinskyPositiveTranslation) (hKl : KlarreichBoundary)
    (hBH : BridsonHaefligerQuasiGeodesic)
    {n : ℕ} (hn : 3 ≤ n) (H : Subgroup (ModGroup n)) [H.Normal] (hH : H ≠ ⊥) (b : ModGroup n) :
    ∃ h ∈ H, IsPseudoAnosov h ∧ ∃ Fp Fm : PMF n,
      Fp ≠ Fm ∧ IsMinimalPMF Fp ∧ IsMinimalPMF Fm ∧
      modActPMF h Fp = Fp ∧ modActPMF h Fm = Fm ∧
      (∀ a : Curve n, Filter.Tendsto (fun k => curveToProj ((modActCurve h)^[k] a)) Filter.atTop (nhds Fp.1) ∧
        Filter.Tendsto (fun k => curveToProj ((modActCurve h⁻¹)^[k] a)) Filter.atTop (nhds Fm.1)) ∧
      modActPMF b Fp ≠ Fm := by
  have : T2Space (PMF n) := (hPMF n hn).2
  rcases (hMM n hn).1 with ⟨a₀⟩
  -- The attracting and repelling limits from hNT are unique by Hausdorffness of PMF and convergence of a curve orbit.
  have huniq_pA : ∀ (h : ModGroup n) (F₁ F₂ : PMF n),
      Filter.Tendsto (fun k => curveToProj ((modActCurve h)^[k] a₀)) Filter.atTop (nhds F₁.1) →
      Filter.Tendsto (fun k => curveToProj ((modActCurve h)^[k] a₀)) Filter.atTop (nhds F₂.1) →
      F₁ = F₂ := fun h F₁ F₂ h1 h2 => by
    let seq : ℕ → PMF n := fun k =>
      ⟨curveToProj ((modActCurve h)^[k] a₀), (hEmb n hn _).1, subset_closure ⟨_, rfl⟩⟩
    have hs1 : Filter.Tendsto seq Filter.atTop (nhds F₁) := tendsto_subtype_rng.mpr h1
    have hs2 : Filter.Tendsto seq Filter.atTop (nhds F₂) := tendsto_subtype_rng.mpr h2
    exact tendsto_nhds_unique hs1 hs2
  by_contra hno
  -- Suppose for every pA h ∈ H, b F_h^+ = F_h^-.
  have hall : ∀ (h : ModGroup n), h ∈ H → IsPseudoAnosov h →
      ∀ (Fp Fm : PMF n),
        (∀ a : Curve n, Filter.Tendsto (fun k => curveToProj ((modActCurve h)^[k] a)) Filter.atTop (nhds Fp.1) ∧
          Filter.Tendsto (fun k => curveToProj ((modActCurve h⁻¹)^[k] a)) Filter.atTop (nhds Fm.1)) →
        modActPMF b Fp = Fm := by
    intro h hh hpA Fp Fm hlim
    rcases hNT n hn h hpA with ⟨Fp', Fm', hne', hmp', hmm', hfp', hfm', hlim'⟩
    have hpeq : Fp = Fp' := huniq_pA h Fp Fp' (hlim a₀).1 (hlim' a₀).1
    have hmeq : Fm = Fm' := huniq_pA h⁻¹ Fm Fm' (hlim a₀).2 (hlim' a₀).2
    subst hpeq; subst hmeq
    by_contra hne
    exact hno ⟨h, hh, hpA, Fp, Fm, hne', hmp', hmm', hfp', hfm', hlim', hne⟩
  -- Let Y = {F : PMF n | ∃ h ∈ H, IsPseudoAnosov h ∧ F = F_h^+}. Show K = pointwise stabilizer of Y is normal.
  let Y : Set (PMF n) := {F | ∃ h ∈ H, IsPseudoAnosov h ∧
    ∀ a : Curve n, Filter.Tendsto (fun k => curveToProj ((modActCurve h)^[k] a)) Filter.atTop (nhds F.1)}
  have hY_inv : ∀ g : ModGroup n, ∀ F ∈ Y, modActPMF g F ∈ Y := by
    rintro g F ⟨h, hhH, hhpA, hlim⟩
    refine ⟨g * h * g⁻¹, Subgroup.Normal.conj_mem ‹H.Normal› h hhH g, isPseudoAnosov_conj g h hhpA, fun a => ?_⟩
    have hfun : (fun k => curveToProj ((modActCurve (g * h * g⁻¹))^[k] a)) =
        fun k => modActProj g (curveToProj ((modActCurve h)^[k] (modActCurve g⁻¹ a))) := by
      funext k; rw [modActProj_curveToProj, modActCurve_iterate, modActCurve_iterate, conj_pow]
      simp only [← modActCurve_mul, mul_assoc]
    rw [hfun, modActPMF_val]
    exact ((continuous_modActProj g).tendsto _).comp (hlim _)
  let K : Subgroup (ModGroup n) :=
    { carrier := {k : ModGroup n | ∀ F ∈ Y, modActPMF k F = F}
      mul_mem' := fun ha hb F hF => by rw [modActPMF_mul, hb F hF, ha F hF]
      one_mem' := fun F _ => modActPMF_one F
      inv_mem' := fun {a} ha F hF => by
        have := congrArg (modActPMF a⁻¹) (ha F hF)
        simpa [← modActPMF_mul, modActPMF_one] using this.symm }
  haveI : K.Normal := ⟨fun k hk g F hF => by
    have h1 := hk (modActPMF g⁻¹ F) (hY_inv g⁻¹ F hF)
    rw [modActPMF_mul, modActPMF_mul, h1, ← modActPMF_mul, mul_inv_cancel, modActPMF_one]⟩
  -- Show K = ⊥: if K ≠ ⊥, Lemma 2.5 gives pA φ₀ ∈ K, contradicting Lemma 2.6 on T_a^j F_h^+ ∈ Y.
  have hKbot : K = ⊥ := by
    by_contra hKne
    rcases lemma_2_5_normal_has_pA hSlopes hPSL2 hFaith hPMF hEmb hNT hUE hTw hPA hMM hMMPos hKl hBH hn K hKne with
      ⟨φ₀, hφK, hφpA⟩
    rcases lemma_2_5_normal_has_pA hSlopes hPSL2 hFaith hPMF hEmb hNT hUE hTw hPA hMM hMMPos hKl hBH hn H hH with
      ⟨h₀, hh₀H, hh₀pA⟩
    rcases hNT n hn h₀ hh₀pA with ⟨Fp0, _, _, hmin0, _, _, _, hlim0⟩
    rcases lemma_2_6_not_fix_twist_orbit hPMF hEmb hTw hNT hn φ₀ hφpA Fp0 hmin0 a₀ with ⟨T, _, j, hj⟩
    have hiter_pmf : ∀ m : ℕ, (modActPMF T)^[m] Fp0 = modActPMF (T ^ m) Fp0 := fun m => by
      induction m with
      | zero => simp [modActPMF_one]
      | succ m ih => rw [Function.iterate_succ_apply', ih, pow_succ', modActPMF_mul]
    have hmemY : (modActPMF T)^[j] Fp0 ∈ Y := by
      rw [hiter_pmf j]; exact hY_inv (T ^ j) Fp0 ⟨h₀, hh₀H, hh₀pA, fun a => (hlim0 a).1⟩
    exact hj (hφK _ hmemY)
  -- Show b⁻¹ g⁻¹ b g ∈ K for every g ∈ ModGroup n.
  have hcomm_all : ∀ g : ModGroup n, b * g = g * b := by
    intro g
    have hmemK : b⁻¹ * g⁻¹ * b * g ∈ K := by
      rintro F ⟨h, hhH, hhpA, hlim⟩
      rcases hNT n hn h hhpA with ⟨Fp, Fm, _, _, _, _, _, hlim'⟩
      have hFeq : F = Fp := huniq_pA h F Fp (hlim a₀) (hlim' a₀).1
      rw [hFeq]
      have hconj_lim : ∀ a : Curve n,
          Filter.Tendsto (fun k => curveToProj ((modActCurve (g * h * g⁻¹))^[k] a)) Filter.atTop
            (nhds (modActPMF g Fp).1) ∧
          Filter.Tendsto (fun k => curveToProj ((modActCurve (g * h * g⁻¹)⁻¹)^[k] a)) Filter.atTop
            (nhds (modActPMF g Fm).1) := by
        intro a; constructor
        · have hfun : (fun k => curveToProj ((modActCurve (g * h * g⁻¹))^[k] a)) =
              fun k => modActProj g (curveToProj ((modActCurve h)^[k] (modActCurve g⁻¹ a))) := by
            funext k; rw [modActProj_curveToProj, modActCurve_iterate, modActCurve_iterate, conj_pow]
            simp only [← modActCurve_mul, mul_assoc]
          rw [hfun, modActPMF_val]; exact ((continuous_modActProj g).tendsto _).comp (hlim' _).1
        · have hfun : (fun k => curveToProj ((modActCurve (g * h * g⁻¹)⁻¹)^[k] a)) =
              fun k => modActProj g (curveToProj ((modActCurve h⁻¹)^[k] (modActCurve g⁻¹ a))) := by
            funext k; rw [modActProj_curveToProj, modActCurve_iterate, modActCurve_iterate]
            have hinv : (g * h * g⁻¹)⁻¹ = g * h⁻¹ * g⁻¹ := by group
            rw [hinv, conj_pow]; simp only [← modActCurve_mul, mul_assoc]
          rw [hfun, modActPMF_val]; exact ((continuous_modActProj g).tendsto _).comp (hlim' _).2
      have h1 : modActPMF b (modActPMF g Fp) = modActPMF g Fm :=
        hall (g * h * g⁻¹) (Subgroup.Normal.conj_mem ‹H.Normal› h hhH g) (isPseudoAnosov_conj g h hhpA)
          (modActPMF g Fp) (modActPMF g Fm) hconj_lim
      have h2 : modActPMF b Fp = Fm := hall h hhH hhpA Fp Fm hlim'
      rw [modActPMF_mul, modActPMF_mul, modActPMF_mul, h1, ← h2, ← modActPMF_mul, ← modActPMF_mul,
        ← modActPMF_mul, show b⁻¹ * g⁻¹ * g * b = 1 by group, modActPMF_one]
    rw [hKbot, Subgroup.mem_bot] at hmemK
    have := congrArg (fun x => g * b * x) hmemK
    simpa [mul_assoc] using this
  -- Now b commutes with some pA h₀ ∈ H, so b Fp0 = Fp0 ≠ Fm0, contradicting hall.
  rcases lemma_2_5_normal_has_pA hSlopes hPSL2 hFaith hPMF hEmb hNT hUE hTw hPA hMM hMMPos hKl hBH hn H hH with
    ⟨h₀, hh₀H, hh₀pA⟩
  rcases hNT n hn h₀ hh₀pA with ⟨Fp0, Fm0, hne0, _, _, _, _, hlim0⟩
  have hbh : b * h₀ = h₀ * b := hcomm_all h₀
  have hb_fix : modActPMF b Fp0 = Fp0 := by
    have h1 : Filter.Tendsto (fun k => curveToProj ((modActCurve h₀)^[k] (modActCurve b a₀))) Filter.atTop
        (nhds (modActPMF b Fp0).1) := by
      have hfun : (fun k => curveToProj ((modActCurve h₀)^[k] (modActCurve b a₀))) =
          fun k => modActProj b (curveToProj ((modActCurve h₀)^[k] a₀)) := by
        funext k; rw [modActProj_curveToProj, modActCurve_iterate, modActCurve_iterate,
          ← modActCurve_mul, ← modActCurve_mul, Commute.pow_left hbh.symm k]
      rw [hfun, modActPMF_val]; exact ((continuous_modActProj b).tendsto _).comp (hlim0 a₀).1
    let seq : ℕ → PMF n := fun k =>
      ⟨curveToProj ((modActCurve h₀)^[k] (modActCurve b a₀)), (hEmb n hn _).1, subset_closure ⟨_, rfl⟩⟩
    have hs1 : Filter.Tendsto seq Filter.atTop (nhds (modActPMF b Fp0)) := tendsto_subtype_rng.mpr h1
    have hs2 : Filter.Tendsto seq Filter.atTop (nhds Fp0) := tendsto_subtype_rng.mpr (hlim0 (modActCurve b a₀)).1
    exact tendsto_nhds_unique hs1 hs2
  have hbad : modActPMF b Fp0 = Fm0 := hall h₀ hh₀H hh₀pA Fp0 Fm0 hlim0
  exact hne0 (hb_fix.symm.trans hbad)

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid
