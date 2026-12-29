/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.TLTwist

/-!
# The Chebyshev-weighted trace on Temperley–Lieb cell modules

The weighted trace `tlTrace` and, for `n ≥ 1`, its two Markov identities: for a word in the shifted generators
(`tlTrace_shift`) and for the first generator times such a word (`tlTrace_E0_shift`).
-/

@[expose] public section

noncomputable section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid

open scoped Classical LaurentPolynomial
/-! ## 1. The Chebyshev-weighted trace `tlTrace` -/

/-- Basis trace `tr(f) = ∑ u, (f e_u) u` on `HalfDiag n p → R`. -/
def diagTrace {R : Type*} [CommRing R] {α : Type*} [Fintype α] [DecidableEq α]
    (f : Module.End R (α → R)) : R :=
  ∑ u : α, f (fun w => if w = u then 1 else 0) u

lemma diagTrace_add {R : Type*} [CommRing R] {α : Type*} [Fintype α] [DecidableEq α]
    (f g : Module.End R (α → R)) :
    diagTrace (f + g) = diagTrace f + diagTrace g := by
  simp [diagTrace, Finset.sum_add_distrib]

lemma diagTrace_sub {R : Type*} [CommRing R] {α : Type*} [Fintype α] [DecidableEq α]
    (f g : Module.End R (α → R)) :
    diagTrace (f - g) = diagTrace f - diagTrace g := by
  simp [diagTrace, Finset.sum_sub_distrib]

lemma diagTrace_smul {R : Type*} [CommRing R] {α : Type*} [Fintype α] [DecidableEq α]
    (r : R) (f : Module.End R (α → R)) :
    diagTrace (r • f) = r * diagTrace f := by
  simp [diagTrace, Finset.mul_sum]

lemma diagTrace_sum {R : Type*} [CommRing R] {α ι : Type*} [Fintype α] [DecidableEq α]
    (s : Finset ι) (f : ι → Module.End R (α → R)) :
    diagTrace (∑ i ∈ s, f i) = ∑ i ∈ s, diagTrace (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [diagTrace]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, diagTrace_add, ih]

lemma diagTrace_mul_comm {R : Type*} [CommRing R] {α : Type*} [Fintype α] [DecidableEq α]
    (f g : Module.End R (α → R)) :
    diagTrace (f * g) = diagTrace (g * f) := by
  have hexp : ∀ (h₁ h₂ : Module.End R (α → R)),
      diagTrace (h₁ * h₂) = ∑ u : α, ∑ v : α,
        h₂ (fun w => if w = u then 1 else 0) v * h₁ (fun w => if w = v then 1 else 0) u := by
    intro h₁ h₂
    unfold diagTrace
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Module.End.mul_apply]
    have hvec : h₂ (fun w => if w = u then 1 else 0) =
        ∑ v : α, h₂ (fun w => if w = u then 1 else 0) v • (fun w => if w = v then 1 else 0) := by
      funext w; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single w]
      · simp
      · intro v _ hne; simp [Ne.symm hne]
      · intro h; exact False.elim (h (Finset.mem_univ w))
    conv_lhs => rw [hvec]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun v _ => by simp
  rw [hexp f g, hexp g f, Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => mul_comm _ _

/-- Chebyshev polynomials of the second kind `U_p(δ)`: `U₀ = 1`, `U₁ = δ`, `U_{p+2} = δ U_{p+1} - U_p`. -/
def cheb {R : Type*} [CommRing R] (δ : R) : ℕ → R
  | 0 => 1
  | 1 => δ
  | p + 2 => δ * cheb δ (p + 1) - cheb δ p

/-- Chebyshev-weighted Temperley–Lieb Markov trace on a family of cell-module endomorphisms. -/
def tlTrace {R : Type*} [CommRing R] (δ : R) (n : ℕ)
    (X : (p : ℕ) → Module.End R (HalfDiag n p → R)) : R :=
  ∑ p ∈ Finset.range (n + 1), cheb δ p * diagTrace (X p)

lemma tlTrace_add {R : Type*} [CommRing R] (δ : R) (n : ℕ)
    (X Y : (p : ℕ) → Module.End R (HalfDiag n p → R)) :
    tlTrace δ n (fun p => X p + Y p) = tlTrace δ n X + tlTrace δ n Y := by
  simp only [tlTrace, diagTrace_add, mul_add, Finset.sum_add_distrib]

lemma tlTrace_sub {R : Type*} [CommRing R] (δ : R) (n : ℕ)
    (X Y : (p : ℕ) → Module.End R (HalfDiag n p → R)) :
    tlTrace δ n (fun p => X p - Y p) = tlTrace δ n X - tlTrace δ n Y := by
  simp only [tlTrace, diagTrace_sub, mul_sub, Finset.sum_sub_distrib]

lemma tlTrace_smul {R : Type*} [CommRing R] (δ : R) (n : ℕ) (r : R)
    (X : (p : ℕ) → Module.End R (HalfDiag n p → R)) :
    tlTrace δ n (fun p => r • X p) = r * tlTrace δ n X := by
  simp only [tlTrace, diagTrace_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => by ring

lemma tlTrace_sum {R : Type*} [CommRing R] {ι : Type*} (δ : R) (n : ℕ)
    (s : Finset ι) (X : ι → (p : ℕ) → Module.End R (HalfDiag n p → R)) :
    tlTrace δ n (fun p => ∑ i ∈ s, X i p) = ∑ i ∈ s, tlTrace δ n (X i) := by
  induction s using Finset.induction_on with
  | empty => simp [tlTrace, diagTrace]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [tlTrace_add, ih]

lemma tlTrace_mul_comm {R : Type*} [CommRing R] (δ : R) (n : ℕ)
    (X Y : (p : ℕ) → Module.End R (HalfDiag n p → R)) :
    tlTrace δ n (fun p => X p * Y p) = tlTrace δ n (fun p => Y p * X p) := by
  unfold tlTrace
  refine Finset.sum_congr rfl fun p _ => by rw [diagTrace_mul_comm]

/-- Index shift `Fin (n - 1) → Fin n` sending `i ↦ i + 1` (embedding `TL_n → TL_{n+1}` on strands `1..n`). -/
def shiftTLIdx {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.val + 1, by omega⟩

/-! ### The action of a generator on the partner function -/

/-- Left endpoint `i` of the generator `Eᵢ`. -/
def tlL {n : ℕ} (i : Fin (n - 1)) : Fin n := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩

/-- Right endpoint `i + 1` of the generator `Eᵢ`. -/
def tlR {n : ℕ} (i : Fin (n - 1)) : Fin n := ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩

lemma tlL_ne_tlR {n : ℕ} (i : Fin (n - 1)) : tlL i ≠ tlR i := fun h => by
  have := congrArg Fin.val h; simp [tlL, tlR] at this

/-- The partner function obtained from the involution `m` by joining two points `a ≠ b`. If this frees two other
points, they are joined with each other. If it frees only one, that point becomes fixed. -/
def arcMove {n : ℕ} (m : Fin n → Fin n) (a b x : Fin n) : Fin n :=
  if x = a then b else if x = b then a
  else if x = m a then (if m b = b then m a else m b)
  else if x = m b then (if m a = a then m b else m a) else m x

/-- The three outcomes of `tlStep`, with one formula for the new partner function. -/
lemma tlStep_cases_arcMove {n p : ℕ} (i : Fin (n - 1)) (u : HalfDiag n p) :
    (u.mate (tlL i) = tlR i ∧ tlStep i u = some (true, u)) ∨
    (u.mate (tlL i) = tlL i ∧ u.mate (tlR i) = tlR i ∧ tlStep i u = none) ∨
    (u.mate (tlL i) ≠ tlR i ∧ ¬ (u.mate (tlL i) = tlL i ∧ u.mate (tlR i) = tlR i) ∧
      ∃ u' : HalfDiag n p, tlStep i u = some (false, u') ∧
        ∀ x, u'.mate x = arcMove u.mate (tlL i) (tlR i) x) := by
  have hab := tlL_ne_tlR i
  rcases tlStep_cases_mate i u with ⟨h1, hs⟩ | ⟨h1, h2, hs⟩ | ⟨u', hs, h1, h2, hm⟩ |
    ⟨u', hs, h1, h2, h3, hm⟩ | ⟨u', hs, h1, h2, h3, h4, h5, hm⟩
  · exact Or.inl ⟨h1, hs⟩
  · exact Or.inr (Or.inl ⟨h1, h2, hs⟩)
  · change u.mate (tlL i) = tlL i at h1
    change u.mate (tlR i) ≠ tlR i at h2
    refine Or.inr (Or.inr ⟨by rw [h1]; exact hab, fun h => h2 h.2, u', hs, fun x => ?_⟩)
    refine (hm x).trans ?_
    change (if x = tlL i then tlR i else if x = tlR i then tlL i
      else if x = u.mate (tlR i) then u.mate (tlR i) else u.mate x) = _
    unfold arcMove
    rw [h1]
    by_cases hx : x = tlL i
    · simp [hx]
    · simp [hx]
  · change u.mate (tlL i) ≠ tlL i at h1
    change u.mate (tlL i) ≠ tlR i at h2
    change u.mate (tlR i) = tlR i at h3
    refine Or.inr (Or.inr ⟨h2, fun h => h1 h.1, u', hs, fun x => ?_⟩)
    refine (hm x).trans ?_
    change (if x = tlL i then tlR i else if x = tlR i then tlL i
      else if x = u.mate (tlL i) then u.mate (tlL i) else u.mate x) = _
    unfold arcMove
    rw [h3]
    by_cases hx : x = tlR i
    · simp [hx]
    · simp [hx]
  · change u.mate (tlL i) ≠ tlL i at h1
    change u.mate (tlL i) ≠ tlR i at h2
    change u.mate (tlR i) ≠ tlR i at h3
    refine Or.inr (Or.inr ⟨h2, fun h => h1 h.1, u', hs, fun x => ?_⟩)
    refine (hm x).trans ?_
    change (if x = tlL i then tlR i else if x = tlR i then tlL i
      else if x = u.mate (tlL i) then u.mate (tlR i)
      else if x = u.mate (tlR i) then u.mate (tlL i) else u.mate x) = _
    unfold arcMove
    rw [if_neg h3, if_neg h1]

/-- Recognizing the outcome `none`. -/
lemma tlStep_eq_none {n p : ℕ} (i : Fin (n - 1)) (u : HalfDiag n p)
    (h1 : u.mate (tlL i) = tlL i) (h2 : u.mate (tlR i) = tlR i) : tlStep i u = none := by
  rcases tlStep_cases_arcMove i u with ⟨h, _⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩
  · exact absurd (h1.symm.trans h) (tlL_ne_tlR i)
  · exact h
  · exact absurd ⟨h1, h2⟩ h

/-- Recognizing the outcome `some (false, u')`. -/
lemma tlStep_eq_false {n p : ℕ} (i : Fin (n - 1)) (u u' : HalfDiag n p)
    (h1 : u.mate (tlL i) ≠ tlR i) (h2 : ¬ (u.mate (tlL i) = tlL i ∧ u.mate (tlR i) = tlR i))
    (hu' : ∀ x, u'.mate x = arcMove u.mate (tlL i) (tlR i) x) :
    tlStep i u = some (false, u') := by
  rcases tlStep_cases_arcMove i u with ⟨h, _⟩ | ⟨h, h', _⟩ | ⟨_, _, u'', hs, hm⟩
  · exact absurd h h1
  · exact absurd ⟨h, h'⟩ h2
  · rw [hs, HalfDiag.ext (funext fun x => (hm x).trans (hu' x).symm)]

/-! ### Embedding a half-diagram into a larger one -/

/-- If `ι` places a half-diagram along an injection `f` and fills the other points in a fixed way,
then `ι` carries the action of `Eᵢ` to the action of `E_j`, where `f` maps `i, i + 1` to `j, j + 1`. -/
lemma tlStep_embed {n N p q : ℕ} (f : Fin n → Fin N) (hf : Function.Injective f)
    (ι : HalfDiag n p → HalfDiag N q) (h1 : ∀ v x, (ι v).mate (f x) = f (v.mate x))
    (h2 : ∀ v v' x, (∀ y, x ≠ f y) → (ι v).mate x = (ι v').mate x)
    (i : Fin (n - 1)) (j : Fin (N - 1)) (hL : tlL j = f (tlL i)) (hR : tlR j = f (tlR i))
    (v : HalfDiag n p) :
    tlStep j (ι v) = (tlStep i v).map (Prod.map id ι) := by
  rcases tlStep_cases_arcMove i v with ⟨h, hs⟩ | ⟨h, h', hs⟩ | ⟨h, h', v', hs, hm⟩
  · rw [hs]
    exact tlStep_of_mate_eq j (ι v) (show (ι v).mate (tlL j) = tlR j by rw [hL, hR, h1, h])
  · rw [hs]
    exact tlStep_eq_none j (ι v) (by rw [hL, h1, h]) (by rw [hR, h1, h'])
  · rw [hs]
    refine tlStep_eq_false j (ι v) (ι v') ?_ ?_ fun x => ?_
    · rw [hL, hR, h1]; exact fun e => h (hf e)
    · rw [hL, hR, h1, h1]; exact fun e => h' ⟨hf e.1, hf e.2⟩
    · by_cases hx : ∃ y, x = f y
      · obtain ⟨y, rfl⟩ := hx
        rw [h1, hm, hL, hR]
        unfold arcMove
        simp only [h1, hf.eq_iff]
        split_ifs <;> rfl
      · push Not at hx
        rw [h2 v' v x hx, hL, hR]
        unfold arcMove
        simp only [h1, hx, if_false]

/-- The linear map sending `e_v` to `e_{ι v}`. -/
def hdLift {R : Type*} [CommRing R] {n N p q : ℕ} (ι : HalfDiag n p → HalfDiag N q) :
    (HalfDiag n p → R) →ₗ[R] (HalfDiag N q → R) where
  toFun f := ∑ v, f v • hdBasis (ι v)
  map_add' f₁ f₂ := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r f := by simp [smul_smul, Finset.smul_sum]

lemma hdLift_basis {R : Type*} [CommRing R] {n N p q : ℕ} (ι : HalfDiag n p → HalfDiag N q)
    (v : HalfDiag n p) : hdLift (R := R) ι (hdBasis v) = hdBasis (ι v) := by
  change ∑ v', hdBasis (R := R) v v' • hdBasis (R := R) (ι v') = _
  rw [Finset.sum_eq_single v]
  · rw [hdBasis_apply_self, one_smul]
  · intro v' _ hne; rw [hdBasis_apply_ne hne, zero_smul]
  · intro h; exact absurd (Finset.mem_univ v) h

lemma hdLift_apply {R : Type*} [CommRing R] {n N p q : ℕ} (ι : HalfDiag n p → HalfDiag N q)
    (hι : Function.Injective ι) (f : HalfDiag n p → R) (v : HalfDiag n p) :
    hdLift (R := R) ι f (ι v) = f v := by
  change (∑ v', f v' • hdBasis (R := R) (ι v')) (ι v) = _
  rw [Finset.sum_apply, Finset.sum_eq_single v]
  · rw [Pi.smul_apply, hdBasis_apply_self, smul_eq_mul, mul_one]
  · intro v' _ hne
    rw [Pi.smul_apply, hdBasis_apply_ne (fun h => hne (hι h).symm), smul_zero]
  · intro h; exact absurd (Finset.mem_univ v) h

/-- `hdLift ι` intertwines words when `ι` intertwines the generators on diagrams. -/
lemma tlEWord_hdLift {R : Type*} [CommRing R] (δ : R) {n N p q : ℕ}
    (ι : HalfDiag n p → HalfDiag N q) (φ : Fin (n - 1) → Fin (N - 1))
    (h : ∀ i v, tlStep (φ i) (ι v) = (tlStep i v).map (Prod.map id ι))
    (w : List (Fin (n - 1))) (f : HalfDiag n p → R) :
    tlEWord δ N q (w.map φ) (hdLift ι f) = hdLift ι (tlEWord δ n p w f) := by
  have hE : ∀ i, tlE (R := R) δ (φ i) ∘ₗ hdLift ι = hdLift ι ∘ₗ tlE δ i := by
    intro i
    refine LinearMap.ext fun g => ?_
    rw [hd_vec_eq_sum_basis g, map_sum, map_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [map_smul, map_smul]
    congr 1
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hdLift_basis, tlE_basis, tlE_basis, h]
    rcases tlStep i v with _ | ⟨_ | _, v'⟩
    · simp
    · simp [hdLift_basis]
    · simp [hdLift_basis]
  induction w generalizing f with
  | nil => rfl
  | cons i w ih =>
    rw [List.map_cons, tlEWord_cons, tlEWord_cons, Module.End.mul_apply, Module.End.mul_apply, ih]
    exact LinearMap.congr_fun (hE i) _

/-! ### Adding a new first point that is a defect -/

/-- Add a defect in front of a half-diagram. -/
def addDefect {n p : ℕ} (v : HalfDiag n p) : HalfDiag (n + 1) (p + 1) where
  mate := Fin.cases 0 fun y => (v.mate y).succ
  invol x := by
    induction x using Fin.cases with
    | zero => rfl
    | succ y => simp [v.invol]
  defects := by
    rw [Fin.card_filter_univ_succ]
    simp only [Fin.cases_zero, Fin.cases_succ, Fin.succ_inj, if_true]
    exact congrArg (· + 1) v.defects
  planar a c b hac hcb hab := by
    induction a using Fin.cases with
    | zero => exact absurd hab (hac.trans hcb).ne
    | succ a =>
      induction c using Fin.cases with
      | zero => exact absurd hac (Fin.not_lt_zero _)
      | succ c =>
        induction b using Fin.cases with
        | zero => exact absurd hcb (Fin.not_lt_zero _)
        | succ b =>
          simp only [Fin.cases_succ, Fin.succ_inj, Fin.succ_lt_succ_iff, ne_eq] at *
          exact v.planar a c b hac hcb hab

lemma addDefect_zero {n p : ℕ} (v : HalfDiag n p) : (addDefect v).mate 0 = 0 := rfl

lemma addDefect_succ {n p : ℕ} (v : HalfDiag n p) (y : Fin n) :
    (addDefect v).mate y.succ = (v.mate y).succ := rfl

lemma addDefect_injective {n p : ℕ} : Function.Injective (addDefect (n := n) (p := p)) :=
  fun v₁ v₂ h => HalfDiag.ext (funext fun y => Fin.succ_injective _ (by
    rw [← addDefect_succ, ← addDefect_succ, h]))

/-- A half-diagram whose first point is a defect comes from `addDefect`. -/
lemma exists_addDefect {n p : ℕ} (u : HalfDiag (n + 1) (p + 1)) (h0 : u.mate 0 = 0) :
    ∃ v, addDefect v = u := by
  have hex : ∀ y : Fin n, ∃ z : Fin n, u.mate y.succ = z.succ := fun y => by
    refine (Fin.eq_zero_or_eq_succ _).resolve_left fun h => Fin.succ_ne_zero y ?_
    rw [← u.invol y.succ, h, h0]
  choose m hm using hex
  have hmate : u.mate = Fin.cases 0 fun y => (m y).succ := by
    funext x
    induction x using Fin.cases with
    | zero => exact h0
    | succ y => exact hm y
  refine ⟨⟨m, fun y => ?_, ?_, fun a c b hac hcb hab => ?_⟩, HalfDiag.ext hmate.symm⟩
  · apply Fin.succ_injective; rw [← hm, ← hm, u.invol]
  · have h := u.defects
    rw [Fin.card_filter_univ_succ, if_pos h0] at h
    simp only [hm, Fin.succ_inj] at h
    exact Nat.succ_injective h
  · have h := u.planar a.succ c.succ b.succ (Fin.succ_lt_succ_iff.mpr hac)
      (Fin.succ_lt_succ_iff.mpr hcb) (by rw [hm, hab])
    simpa only [hm, Fin.succ_inj, Fin.succ_lt_succ_iff, ne_eq] using h

lemma tlStep_addDefect {n p : ℕ} (i : Fin (n - 1)) (v : HalfDiag n p) :
    tlStep (shiftTLIdx i) (addDefect v) = (tlStep i v).map (Prod.map id addDefect) :=
  tlStep_embed Fin.succ (Fin.succ_injective n) addDefect (fun v x => addDefect_succ v x)
    (fun v v' x hx => by
      rcases Fin.eq_zero_or_eq_succ x with h | ⟨y, h⟩
      · rw [h, addDefect_zero, addDefect_zero]
      · exact absurd h (hx y)) i (shiftTLIdx i) rfl rfl v

/-! ### Adding a new first point joined to the leftmost defect -/

/-- The leftmost defect of a half-diagram with at least one defect. -/
def minDefect {n p : ℕ} (v : HalfDiag n (p + 1)) : Fin n :=
  (Finset.univ.filter fun x : Fin n => v.mate x = x).min' (by
    rw [← Finset.card_pos, v.defects]; omega)

lemma mate_minDefect {n p : ℕ} (v : HalfDiag n (p + 1)) : v.mate (minDefect v) = minDefect v :=
  (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun x : Fin n => v.mate x = x) _)).2

lemma minDefect_le {n p : ℕ} (v : HalfDiag n (p + 1)) (x : Fin n) (hx : v.mate x = x) :
    minDefect v ≤ x :=
  Finset.min'_le (Finset.univ.filter fun x : Fin n => v.mate x = x) x
    (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)

/-- Add a point in front of a half-diagram and join it to the leftmost defect. -/
def addArc {n p : ℕ} (v : HalfDiag n (p + 1)) : HalfDiag (n + 1) p where
  mate := Fin.cases (minDefect v).succ fun y => if y = minDefect v then 0 else (v.mate y).succ
  invol x := by
    induction x using Fin.cases with
    | zero => simp
    | succ y =>
      by_cases hyd : y = minDefect v
      · simp [hyd]
      · have hmy : v.mate y ≠ minDefect v := fun h =>
          hyd (by rw [← v.invol y, h, mate_minDefect v])
        simp [hyd, hmy, v.invol]
  defects := by
    have hmem : minDefect v ∈ Finset.univ.filter fun y : Fin n => v.mate y = y :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, mate_minDefect v⟩
    rw [Fin.card_filter_univ_succ]
    refine (if_neg (Fin.succ_ne_zero (minDefect v))).trans ?_
    refine (congrArg Finset.card (Finset.ext fun y => ?_)).trans
      ((Finset.card_erase_of_mem hmem).trans (congrArg (· - 1) v.defects))
    rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, Fin.cases_succ]
    by_cases hyd : y = minDefect v
    · simp [hyd, (Fin.succ_ne_zero _).symm]
    · simp [hyd]
  planar a c b hac hcb hab := by
    induction c using Fin.cases with
    | zero => exact absurd hac (Fin.not_lt_zero _)
    | succ c =>
      induction a using Fin.cases with
      | zero =>
        simp only [Fin.cases_zero] at hab
        subst hab
        have hcd : c < minDefect v := Fin.succ_lt_succ_iff.mp hcb
        have hnot : v.mate c ≠ c := fun h => hcd.not_ge (minDefect_le v c h)
        have hlt : v.mate c < minDefect v := by
          by_contra hge
          have hne : v.mate c ≠ minDefect v := fun h =>
            hcd.ne (by rw [← v.invol c, h, mate_minDefect v])
          exact (v.planar c (minDefect v) (v.mate c) hcd
            (lt_of_le_of_ne (not_lt.mp hge) hne.symm) rfl).2.2 (mate_minDefect v)
        simp only [Fin.cases_succ, hcd.ne, ↓reduceIte]
        exact ⟨Fin.succ_pos _, Fin.succ_lt_succ_iff.mpr hlt,
          fun h => hnot (Fin.succ_injective _ h)⟩
      | succ a =>
        induction b using Fin.cases with
        | zero => exact absurd hcb (Fin.not_lt_zero _)
        | succ b =>
          simp only [Fin.cases_succ] at hab ⊢
          have had : a ≠ minDefect v := fun h => by
            rw [if_pos h] at hab; exact Fin.succ_ne_zero _ hab.symm
          rw [if_neg had] at hab
          have hpl := v.planar a c b (Fin.succ_lt_succ_iff.mp hac)
            (Fin.succ_lt_succ_iff.mp hcb) (Fin.succ_injective _ hab)
          have hcd : c ≠ minDefect v := fun h => hpl.2.2 (by rw [h, mate_minDefect v])
          rw [if_neg hcd]
          exact ⟨Fin.succ_lt_succ_iff.mpr hpl.1, Fin.succ_lt_succ_iff.mpr hpl.2.1,
            fun h => hpl.2.2 (Fin.succ_injective _ h)⟩

/-- Remove the first point from a partner function; its partner becomes a defect. -/
def dropMate {n : ℕ} (m : Fin (n + 1) → Fin (n + 1)) (y : Fin n) : Fin n :=
  Fin.cases (motive := fun _ => Fin n) y (fun z => z) (m y.succ)

lemma dropMate_of_zero {n : ℕ} {m : Fin (n + 1) → Fin (n + 1)} {y : Fin n}
    (h : m y.succ = 0) : dropMate m y = y := by simp [dropMate, h]

lemma dropMate_of_succ {n : ℕ} {m : Fin (n + 1) → Fin (n + 1)} {y z : Fin n}
    (h : m y.succ = z.succ) : dropMate m y = z := by simp [dropMate, h]

lemma addArc_zero {n p : ℕ} (v : HalfDiag n (p + 1)) :
    (addArc v).mate 0 = (minDefect v).succ := rfl

lemma dropMate_addArc {n p : ℕ} (v : HalfDiag n (p + 1)) (y : Fin n) :
    dropMate (addArc v).mate y = v.mate y := by
  by_cases hyd : y = minDefect v
  · rw [dropMate_of_zero (by simp [addArc, hyd]), hyd, mate_minDefect v]
  · exact dropMate_of_succ (by simp [addArc, hyd])

lemma addArc_injective {n p : ℕ} : Function.Injective (addArc (n := n) (p := p)) :=
  fun v₁ v₂ h => HalfDiag.ext (funext fun y => by
    rw [← dropMate_addArc, ← dropMate_addArc, h])

/-- A half-diagram whose first point is not a defect comes from `addArc`. -/
lemma exists_addArc {n p : ℕ} (u : HalfDiag (n + 1) p) (h0 : u.mate 0 ≠ 0) :
    ∃ v, addArc v = u := by
  obtain ⟨d, hd⟩ := (Fin.eq_zero_or_eq_succ (u.mate 0)).resolve_left h0
  have hud : u.mate d.succ = 0 := by rw [← hd, u.invol]
  have hdd : dropMate u.mate d = d := dropMate_of_zero hud
  have hex : ∀ y : Fin n, y ≠ d → u.mate y.succ = (dropMate u.mate y).succ := fun y hy => by
    rcases Fin.eq_zero_or_eq_succ (u.mate y.succ) with h | ⟨z, h⟩
    · exact absurd (Fin.succ_injective _ (by rw [← u.invol y.succ, h, hd])) hy
    · rw [dropMate_of_succ h, h]
  have hne : ∀ y : Fin n, y ≠ d → dropMate u.mate y ≠ d := fun y hy h => by
    have h1 := hex y hy
    rw [h] at h1
    exact Fin.succ_ne_zero y (by rw [← u.invol y.succ, h1, hud])
  have hdef : (Finset.univ.filter fun y : Fin n => dropMate u.mate y = y).card = p + 1 := by
    have h := u.defects
    rw [Fin.card_filter_univ_succ, if_neg h0] at h
    have hset : (Finset.univ.filter fun y : Fin n => dropMate u.mate y = y) =
        insert d (Finset.univ.filter fun y : Fin n => u.mate y.succ = y.succ) := by
      ext y
      by_cases hy : y = d
      · simp [hy, hdd]
      · simp [hy, hex y hy]
    rw [hset, Finset.card_insert_of_notMem (by simp [hud, (Fin.succ_ne_zero _).symm]), h]
  let v : HalfDiag n (p + 1) :=
    { mate := dropMate u.mate
      invol := fun y => by
        by_cases hy : y = d
        · rw [hy, hdd, hdd]
        · apply Fin.succ_injective
          rw [← hex _ (hne y hy), ← hex y hy, u.invol]
      defects := hdef
      planar := fun a c b hac hcb hab => by
        have had : a ≠ d := fun h => by
          rw [h, hdd] at hab; exact (hac.trans hcb).ne (h.trans hab)
        have hpl := u.planar a.succ c.succ b.succ (Fin.succ_lt_succ_iff.mpr hac)
          (Fin.succ_lt_succ_iff.mpr hcb) (by rw [hex a had, hab])
        have hcd : c ≠ d := fun h => by
          rw [h, hud] at hpl; exact Fin.not_lt_zero _ hpl.1
        rw [hex c hcd] at hpl
        simpa only [Fin.succ_inj, Fin.succ_lt_succ_iff, ne_eq] using hpl }
  have hmd : minDefect v = d := by
    refine le_antisymm (minDefect_le v d hdd) (not_lt.mp fun hlt => ?_)
    have hpl := u.planar 0 (minDefect v).succ d.succ (Fin.succ_pos _)
      (Fin.succ_lt_succ_iff.mpr hlt) hd
    exact hpl.2.2 ((hex _ hlt.ne).trans (congrArg Fin.succ (mate_minDefect v)))
  refine ⟨v, HalfDiag.ext (funext fun x => ?_)⟩
  induction x using Fin.cases with
  | zero => rw [addArc_zero, hmd, hd]
  | succ y =>
    change (if y = minDefect v then 0 else (dropMate u.mate y).succ) = _
    rw [hmd]
    by_cases hy : y = d
    · rw [if_pos hy, hy, hud]
    · rw [if_neg hy, hex y hy]

/-- Removing the first point commutes with the action of a generator on partner functions. -/
lemma dropMate_arcMove {n : ℕ} (m : Fin (n + 1) → Fin (n + 1)) (hm : ∀ x, m (m x) = x)
    (a b : Fin n) (hab : a ≠ b) (h2 : ¬ (dropMate m a = a ∧ dropMate m b = b)) (y : Fin n) :
    dropMate (arcMove m a.succ b.succ) y = arcMove (dropMate m) a b y := by
  have hinj : Function.Injective m := fun x x' h => by rw [← hm x, h, hm]
  by_cases hya : y = a
  · rw [dropMate_of_succ (z := b) (by simp [arcMove, hya])]; simp [arcMove, hya]
  by_cases hyb : y = b
  · rw [dropMate_of_succ (z := a) (by simp [arcMove, hyb, hab.symm])]
    simp [arcMove, hyb, hab.symm]
  rcases Fin.eq_zero_or_eq_succ (m a.succ) with ha | ⟨a', ha⟩
  · have hda := dropMate_of_zero ha
    obtain ⟨b', hb⟩ := (Fin.eq_zero_or_eq_succ (m b.succ)).resolve_left fun h =>
      hab (Fin.succ_injective _ (hinj (ha.trans h.symm)))
    have hdb := dropMate_of_succ hb
    have hbb : b' ≠ b := fun h => h2 ⟨hda, hdb.trans h⟩
    by_cases hyb' : y = b'
    · subst hyb'
      rw [dropMate_of_zero (by simp [arcMove, hya, hyb, ha, hb, (Fin.succ_ne_zero _).symm])]
      simp [arcMove, hya, hyb, hda, hdb]
    · obtain ⟨y', hy⟩ := (Fin.eq_zero_or_eq_succ (m y.succ)).resolve_left fun h =>
        hya (Fin.succ_injective _ (hinj (h.trans ha.symm)))
      rw [dropMate_of_succ (z := y') (by simp [arcMove, hya, hyb, ha, hb, hyb', hy])]
      simp [arcMove, hya, hyb, hda, hdb, hyb', dropMate_of_succ hy]
  · have hda := dropMate_of_succ ha
    rcases Fin.eq_zero_or_eq_succ (m b.succ) with hb | ⟨b', hb⟩
    · have hdb := dropMate_of_zero hb
      have haa : a' ≠ a := fun h => h2 ⟨hda.trans h, hdb⟩
      by_cases hya' : y = a'
      · subst hya'
        rw [dropMate_of_zero (by
          simp [arcMove, hya, hyb, ha, hb, (Fin.succ_ne_zero _).symm])]
        simp [arcMove, hya, hyb, hda, hdb]
      · obtain ⟨y', hy⟩ := (Fin.eq_zero_or_eq_succ (m y.succ)).resolve_left fun h =>
          hyb (Fin.succ_injective _ (hinj (h.trans hb.symm)))
        rw [dropMate_of_succ (z := y') (by simp [arcMove, hya, hyb, ha, hb, hya', hy])]
        simp [arcMove, hya, hyb, hda, hdb, hya', dropMate_of_succ hy]
    · have hdb := dropMate_of_succ hb
      by_cases hya' : y = a'
      · subst hya'
        by_cases hbb : b' = b
        · rw [dropMate_of_succ (z := y) (by simp [arcMove, hya, hyb, ha, hb, hbb])]
          simp [arcMove, hya, hyb, hda, hdb, hbb]
        · rw [dropMate_of_succ (z := b') (by simp [arcMove, hya, hyb, ha, hb, hbb])]
          simp [arcMove, hya, hyb, hda, hdb, hbb]
      · by_cases hyb' : y = b'
        · subst hyb'
          by_cases haa : a' = a
          · rw [dropMate_of_succ (z := y) (by simp [arcMove, hya, hyb, ha, hb, haa])]
            simp [arcMove, hya, hyb, hda, hdb, haa]
          · rw [dropMate_of_succ (z := a') (by simp [arcMove, hya, hyb, ha, hb, hya', haa])]
            simp [arcMove, hya, hyb, hda, hdb, hya', haa]
        · have hL : arcMove m a.succ b.succ y.succ = m y.succ := by
            simp [arcMove, hya, hyb, ha, hb, hya', hyb']
          have hR : arcMove (dropMate m) a b y = dropMate m y := by
            simp [arcMove, hya, hyb, hda, hdb, hya', hyb']
          rw [hR]; unfold dropMate; rw [hL]

/-- A generator away from the first point keeps the first point a defect. -/
lemma arcMove_zero_eq {n : ℕ} (m : Fin (n + 1) → Fin (n + 1)) (hm : ∀ x, m (m x) = x)
    (a b : Fin n) (h : m 0 = 0 ∨ (dropMate m a = a ∧ dropMate m b = b ∧
      ¬ (m a.succ = a.succ ∧ m b.succ = b.succ))) :
    arcMove m a.succ b.succ 0 = 0 := by
  rcases h with h0 | ⟨ha, hb, hnot⟩
  · have hne : ∀ c : Fin n, 0 ≠ m c.succ := fun c h => Fin.succ_ne_zero c (by
      rw [← hm c.succ, ← h, h0])
    simp [arcMove, (Fin.succ_ne_zero _).symm, hne, h0]
  · have key : ∀ c : Fin n, dropMate m c = c → m c.succ = 0 ∨ m c.succ = c.succ := fun c hc => by
      rcases Fin.eq_zero_or_eq_succ (m c.succ) with h | ⟨z, h⟩
      · exact Or.inl h
      · right; rw [h, ← dropMate_of_succ h, hc]
    rcases key a ha with h1 | h1 <;> rcases key b hb with h2 | h2
    · simp [arcMove, (Fin.succ_ne_zero _).symm, h1, h2]
    · simp [arcMove, (Fin.succ_ne_zero _).symm, h1, h2]
    · simp [arcMove, (Fin.succ_ne_zero _).symm, h1, h2]
    · exact absurd ⟨h1, h2⟩ hnot

/-- A generator away from the first point keeps an arc at the first point, unless it joins two
points that are defects once the first point is removed. -/
lemma arcMove_zero_ne {n : ℕ} (m : Fin (n + 1) → Fin (n + 1)) (hm : ∀ x, m (m x) = x)
    (a b : Fin n) (hab : a ≠ b) (h0 : m 0 ≠ 0)
    (h2 : ¬ (dropMate m a = a ∧ dropMate m b = b)) :
    arcMove m a.succ b.succ 0 ≠ 0 := by
  have hinj : Function.Injective m := fun x x' h => by rw [← hm x, h, hm]
  unfold arcMove
  rw [if_neg (Fin.succ_ne_zero _).symm, if_neg (Fin.succ_ne_zero _).symm]
  by_cases ha : 0 = m a.succ
  · rw [if_pos ha]
    have hb : m b.succ ≠ b.succ := fun h => h2 ⟨dropMate_of_zero ha.symm, dropMate_of_succ h⟩
    rw [if_neg hb]
    exact fun h => hab (Fin.succ_injective _ (hinj (ha.symm.trans h.symm)))
  · rw [if_neg ha]
    by_cases hb : 0 = m b.succ
    · rw [if_pos hb]
      have ha' : m a.succ ≠ a.succ := fun h => h2 ⟨dropMate_of_succ h, dropMate_of_zero hb.symm⟩
      rw [if_neg ha']
      exact fun h => ha h.symm
    · rw [if_neg hb]; exact h0

/-- Restriction of a vector to the half-diagrams whose first point is not a defect. -/
def projArc {R : Type*} [CommRing R] (n p : ℕ) :
    (HalfDiag (n + 1) p → R) →ₗ[R] (HalfDiag n (p + 1) → R) where
  toFun f v := f (addArc v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma projArc_of_defect {R : Type*} [CommRing R] {n p : ℕ} (u : HalfDiag (n + 1) p)
    (h0 : u.mate 0 = 0) : projArc (R := R) n p (hdBasis u) = 0 := by
  funext v
  exact hdBasis_apply_ne fun h => Fin.succ_ne_zero (minDefect v) (by rw [← addArc_zero, h, h0])

lemma projArc_addArc {R : Type*} [CommRing R] {n p : ℕ} (v : HalfDiag n (p + 1)) :
    projArc (R := R) n p (hdBasis (addArc v)) = hdBasis v := by
  funext v'
  change hdBasis (R := R) (addArc v) (addArc v') = _
  by_cases h : v' = v
  · rw [h, hdBasis_apply_self, hdBasis_apply_self]
  · rw [hdBasis_apply_ne h, hdBasis_apply_ne fun e => h (addArc_injective e)]

/-- The projection `projArc` intertwines `E_{i+1}` with `Eᵢ` on basis vectors. -/
lemma projArc_tlE_basis {R : Type*} [CommRing R] (δ : R) {n p : ℕ} (i : Fin (n - 1))
    (u : HalfDiag (n + 1) p) :
    projArc n p (tlE δ (shiftTLIdx i) (hdBasis (R := R) u)) =
      tlE δ i (projArc n p (hdBasis (R := R) u)) := by
  have hL : tlL (shiftTLIdx i) = (tlL i).succ := rfl
  have hR : tlR (shiftTLIdx i) = (tlR i).succ := rfl
  have hab := tlL_ne_tlR i
  by_cases h0 : u.mate 0 = 0
  · rw [projArc_of_defect u h0, map_zero, tlE_basis]
    rcases tlStep_cases_arcMove (shiftTLIdx i) u with ⟨_, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, u', hs, hm⟩
    · rw [hs]; simp only [map_smul, projArc_of_defect u h0, smul_zero]
    · rw [hs]; simp only [map_zero]
    · rw [hs]
      refine projArc_of_defect u' ?_
      rw [hm, hL, hR]
      exact arcMove_zero_eq u.mate u.invol _ _ (Or.inl h0)
  · obtain ⟨v, rfl⟩ := exists_addArc u h0
    rw [projArc_addArc, tlE_basis, tlE_basis]
    have hdrop : dropMate (addArc v).mate = v.mate := funext (dropMate_addArc v)
    rcases tlStep_cases_arcMove i v with ⟨h, hs⟩ | ⟨h, h', hs⟩ | ⟨h, h', v', hs, hm⟩
    · have hne : tlL i ≠ minDefect v := fun e => by
        rw [e, mate_minDefect v, ← e] at h; exact hab h
      have h1 : (addArc v).mate (tlL (shiftTLIdx i)) = tlR (shiftTLIdx i) := by
        rw [hL, hR]; simp [addArc, hne, h]
      rw [hs, tlStep_of_mate_eq (n := n + 1) (shiftTLIdx i) (addArc v) h1]
      simp only [map_smul, projArc_addArc]
    · rw [hs]
      rcases tlStep_cases_arcMove (shiftTLIdx i) (addArc v) with
        ⟨h1, _⟩ | ⟨_, _, hs'⟩ | ⟨_, hn, u', hs', hm'⟩
      · rw [hL, hR] at h1
        have h2 := dropMate_of_succ h1
        rw [hdrop, h] at h2
        exact absurd h2 hab
      · rw [hs']; simp only [map_zero]
      · rw [hs']
        refine projArc_of_defect u' ?_
        rw [hm', hL, hR]
        exact arcMove_zero_eq _ (addArc v).invol _ _ (Or.inr ⟨by rw [hdrop, h], by rw [hdrop, h'], hn⟩)
    · rw [hs]
      have h2 : ¬ (dropMate (addArc v).mate (tlL i) = tlL i ∧
          dropMate (addArc v).mate (tlR i) = tlR i) := by rw [hdrop]; exact h'
      rcases tlStep_cases_arcMove (shiftTLIdx i) (addArc v) with
        ⟨h1, _⟩ | ⟨h1, h1', _⟩ | ⟨_, _, u', hs', hm'⟩
      · rw [hL, hR] at h1
        exact absurd (by rw [← hdrop]; exact dropMate_of_succ h1) h
      · exact absurd ⟨dropMate_of_succ h1, dropMate_of_succ h1'⟩ h2
      · have hu0 : u'.mate 0 ≠ 0 := by
          rw [hm', hL, hR]
          exact arcMove_zero_ne _ (addArc v).invol _ _ hab (Fin.succ_ne_zero _) h2
        obtain ⟨v'', rfl⟩ := exists_addArc u' hu0
        have hv : v'' = v' := HalfDiag.ext (funext fun y => by
          rw [← dropMate_addArc v'' y, hm y, funext hm', hL, hR,
            dropMate_arcMove _ (addArc v).invol _ _ hab h2, hdrop])
        rw [hs', hv]
        exact projArc_addArc v'

lemma projArc_tlEWord {R : Type*} [CommRing R] (δ : R) {n p : ℕ} (w : List (Fin (n - 1)))
    (f : HalfDiag (n + 1) p → R) :
    projArc n p (tlEWord δ (n + 1) p (w.map shiftTLIdx) f) =
      tlEWord δ n (p + 1) w (projArc n p f) := by
  have hE : ∀ i (g : HalfDiag (n + 1) p → R),
      projArc n p (tlE δ (shiftTLIdx i) g) = tlE δ i (projArc n p g) := by
    intro i g
    rw [hd_vec_eq_sum_basis g]
    simp only [map_sum, map_smul, projArc_tlE_basis]
  induction w generalizing f with
  | nil => rfl
  | cons i w ih =>
    rw [List.map_cons, tlEWord_cons, tlEWord_cons, Module.End.mul_apply, Module.End.mul_apply,
      hE, ih]

/-! ### The first Markov identity -/

lemma diagTrace_eq_sum_hdBasis {R : Type*} [CommRing R] {n p : ℕ}
    (X : Module.End R (HalfDiag n p → R)) : diagTrace X = ∑ u, X (hdBasis u) u := rfl

/-- Diagonal entries of a shifted word at diagrams whose first point is not a defect. -/
lemma sum_shift_arc {R : Type*} [CommRing R] (δ : R) {n p : ℕ} (w : List (Fin (n - 1))) :
    (∑ u : HalfDiag (n + 1) p, if u.mate 0 = 0 then 0 else
      tlEWord (R := R) δ (n + 1) p (w.map shiftTLIdx) (hdBasis u) u) =
      diagTrace (tlEWord (R := R) δ n (p + 1) w) := by
  rw [diagTrace_eq_sum_hdBasis]
  refine (Fintype.sum_of_injective addArc addArc_injective _ _ (fun u hu => ?_) fun v => ?_).symm
  · by_cases h0 : u.mate 0 = 0
    · rw [if_pos h0]
    · exact absurd (exists_addArc u h0) hu
  · have h0 : (addArc v).mate 0 ≠ 0 := Fin.succ_ne_zero _
    rw [if_neg h0]
    have h := congrFun (projArc_tlEWord δ w (hdBasis (R := R) (addArc v))) v
    rw [projArc_addArc] at h
    exact h.symm

/-- Trace of a shifted word on diagrams with at least one defect. -/
lemma diagTrace_shift_succ {R : Type*} [CommRing R] (δ : R) {n p : ℕ} (w : List (Fin (n - 1))) :
    diagTrace (tlEWord (R := R) δ (n + 1) (p + 1) (w.map shiftTLIdx)) =
      diagTrace (tlEWord (R := R) δ n p w) + diagTrace (tlEWord (R := R) δ n (p + 2) w) := by
  rw [← sum_shift_arc δ w, diagTrace_eq_sum_hdBasis, diagTrace_eq_sum_hdBasis]
  have hA : ∑ v : HalfDiag n p, tlEWord (R := R) δ n p w (hdBasis v) v =
      ∑ u : HalfDiag (n + 1) (p + 1), if u.mate 0 = 0 then
        tlEWord (R := R) δ (n + 1) (p + 1) (w.map shiftTLIdx) (hdBasis u) u else 0 := by
    refine Fintype.sum_of_injective addDefect addDefect_injective _ _ (fun u hu => ?_) fun v => ?_
    · by_cases h0 : u.mate 0 = 0
      · exact absurd (exists_addDefect u h0) hu
      · rw [if_neg h0]
    · rw [if_pos (addDefect_zero v), ← hdLift_basis (R := R) addDefect v,
        tlEWord_hdLift δ addDefect shiftTLIdx tlStep_addDefect,
        hdLift_apply addDefect addDefect_injective]
  rw [hA, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  split_ifs <;> simp

/-- Trace of a shifted word on diagrams without defects. -/
lemma diagTrace_shift_zero {R : Type*} [CommRing R] (δ : R) {n : ℕ} (w : List (Fin (n - 1))) :
    diagTrace (tlEWord (R := R) δ (n + 1) 0 (w.map shiftTLIdx)) =
      diagTrace (tlEWord (R := R) δ n 1 w) := by
  rw [← sum_shift_arc δ w, diagTrace_eq_sum_hdBasis]
  refine Finset.sum_congr rfl fun u _ => ?_
  have h0 : u.mate 0 ≠ 0 := fun h => by
    have h1 := Finset.card_eq_zero.mp u.defects
    exact Finset.notMem_empty (0 : Fin (n + 1)) (h1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  rw [if_neg h0]

lemma diagTrace_of_lt {R : Type*} [CommRing R] {n p : ℕ} (h : n < p)
    (X : Module.End R (HalfDiag n p → R)) : diagTrace X = 0 := by
  refine Finset.sum_eq_zero fun u _ => ?_
  have h1 := Finset.card_le_univ (Finset.univ.filter fun x : Fin n => u.mate x = x)
  rw [u.defects, Fintype.card_fin] at h1
  omega

/-- The first Markov identity for every `n`, also `n = 0`. -/
lemma tlTrace_shift_all {R : Type*} [CommRing R] (δ : R) {n : ℕ}
    (w : List (Fin (n - 1))) :
    tlTrace δ (n + 1) (fun p => tlEWord δ (n + 1) p (w.map shiftTLIdx)) =
      δ * tlTrace δ n (fun p => tlEWord δ n p w) := by
  unfold tlTrace
  set t : ℕ → R := fun p => diagTrace (tlEWord (R := R) δ n p w) with ht
  have ht0 : ∀ p, n < p → t p = 0 := fun p hp => diagTrace_of_lt hp _
  rw [Finset.sum_range_succ', diagTrace_shift_zero]
  simp only [diagTrace_shift_succ, mul_add, Finset.sum_add_distrib]
  change ∑ q ∈ Finset.range (n + 1), cheb δ (q + 1) * t q +
      ∑ q ∈ Finset.range (n + 1), cheb δ (q + 1) * t (q + 2) + cheb δ 0 * t 1 =
    δ * ∑ q ∈ Finset.range (n + 1), cheb δ q * t q
  have h2 : ∑ q ∈ Finset.range (n + 1), cheb δ (q + 1) * t (q + 2) + cheb δ 0 * t 1 =
      ∑ q ∈ Finset.range n, cheb δ q * t (q + 1) := by
    rw [← Finset.sum_range_succ' (fun q => cheb δ q * t (q + 1)) (n + 1),
      Finset.sum_range_succ, Finset.sum_range_succ, ht0 (n + 1) (by omega),
      ht0 (n + 1 + 1) (by omega)]
    ring
  rw [add_assoc, h2, Finset.sum_range_succ', Finset.sum_range_succ' (fun q => cheb δ q * t q),
    mul_add, Finset.mul_sum, add_right_comm, ← Finset.sum_add_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun q _ => ?_
    simp only [cheb]; ring
  · simp [cheb]

/-- First Markov identity: for a word `w` in the generators of `TL_n`, shifting all generators by
one place multiplies `tlTrace` by `δ`. -/
lemma tlTrace_shift {R : Type*} [CommRing R] (δ : R) {n : ℕ} (hn : 1 ≤ n)
    (w : List (Fin (n - 1))) :
    tlTrace δ (n + 1) (fun p => tlEWord δ (n + 1) p (w.map shiftTLIdx)) =
      δ * tlTrace δ n (fun p => tlEWord δ n p w) :=
  tlTrace_shift_all δ w

/-! ### A normal form for words -/

universe u v

private lemma list_mul_sum {A : Type v} [Ring A] (a : A) (l : List A) :
    a * l.sum = (l.map (a * ·)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]

private lemma list_sum_mul {A : Type v} [Ring A] (b : A) (l : List A) :
    l.sum * b = (l.map (· * b)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [add_mul, ih]

private lemma list_smul_sum {R : Type u} [CommRing R] {A : Type v} [Ring A] [Algebra R A] (r : R)
    (l : List A) : r • l.sum = (l.map (r • ·)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [smul_add, ih]

/-- Abstract Jones normal form for any Temperley–Lieb generator family `g : Fin (n - 1) → A`:
every word in `g` is an `R`-linear combination of shifted words (avoiding `g 0`) and words
`shift(u₁) * g 0 * shift(u₂)` containing `g 0` once. -/
private lemma tl_decomp_E0_gen {R : Type u} [CommRing R] (δ : R) :
    ∀ (n : ℕ) (hn : 2 ≤ n) (w : List (Fin (n - 1))),
      ∃ (l0 : List (R × List (Fin (n - 2))))
        (l1 : List (R × List (Fin (n - 2)) × List (Fin (n - 2)))),
        ∀ {A : Type v} [Ring A] [Algebra R A] (g : Fin (n - 1) → A),
          (∀ i, g i * g i = δ • g i) →
          (∀ i j, i.val + 1 = j.val ∨ j.val + 1 = i.val → g i * g j * g i = g i) →
          (∀ i j, i.val + 2 ≤ j.val → g i * g j = g j * g i) →
          (w.map g).prod =
            (l0.map fun x => x.1 • ((x.2.map fun k => g (shiftTLIdx k)).prod)).sum +
            (l1.map fun x => x.1 • (((x.2.1.map fun k => g (shiftTLIdx k)).prod) *
              g ⟨0, by omega⟩ * ((x.2.2.map fun k => g (shiftTLIdx k)).prod))).sum := by
  intro n
  induction n with
  | zero => intro h; omega
  | succ m ihm =>
    intro hm w
    induction w with
    | nil =>
      refine ⟨[(1, [])], [], fun g _ _ _ => by simp⟩
    | cons i ws ihws =>
      rcases ihws with ⟨l0, l1, hl⟩
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq]
        -- E_0 * (l0 term c • shift u) = c • (1 * E_0 * shift u)
        -- E_0 * (l1 term c • shift u₁ * E_0 * shift u₂): decompose u₁ by ihm.
        have hstep_l1 : ∀ (u₁ u₂ : List (Fin (m - 1))),
            ∃ l' : List (R × List (Fin (m - 1)) × List (Fin (m - 1))),
              ∀ {A : Type v} [Ring A] [Algebra R A] (g : Fin m → A),
                (∀ j, g j * g j = δ • g j) →
                (∀ j₁ j₂, j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val → g j₁ * g j₂ * g j₁ = g j₁) →
                (∀ j₁ j₂, j₁.val + 2 ≤ j₂.val → g j₁ * g j₂ = g j₂ * g j₁) →
                g ⟨0, by omega⟩ * ((u₁.map fun k => g (shiftTLIdx k)).prod *
                  g ⟨0, by omega⟩ * (u₂.map fun k => g (shiftTLIdx k)).prod) =
                (l'.map fun x => x.1 • (((x.2.1.map fun k => g (shiftTLIdx k)).prod) *
                  g ⟨0, by omega⟩ * ((x.2.2.map fun k => g (shiftTLIdx k)).prod))).sum := by
          intro u₁ u₂
          by_cases hm1 : m = 1
          · subst hm1
            have hu1 : u₁ = [] := by cases u₁ with | nil => rfl | cons a _ => exact Fin.elim0 a
            subst hu1
            refine ⟨[(δ, [], u₂)], fun g hsq _ _ => ?_⟩
            simp only [List.map_nil, List.prod_nil, one_mul, List.map_cons, List.sum_cons,
              List.sum_nil, add_zero, ← mul_assoc, hsq, smul_mul_assoc]
          · rcases ihm (by omega) u₁ with ⟨k0, k1, hk⟩
            let l'0 : List (R × List (Fin (m - 1)) × List (Fin (m - 1))) :=
              k0.map fun x => (x.1 * δ, x.2.map shiftTLIdx, u₂)
            let l'1 : List (R × List (Fin (m - 1)) × List (Fin (m - 1))) :=
              k1.map fun x => (x.1, x.2.1.map shiftTLIdx, x.2.2.map shiftTLIdx ++ u₂)
            refine ⟨l'0 ++ l'1, fun {A} _ _ g hsq hbr hcomm => ?_⟩
            let g' : Fin (m - 1) → A := fun k => g (shiftTLIdx k)
            have hg'_sq : ∀ k, g' k * g' k = δ • g' k := fun k => hsq (shiftTLIdx k)
            have hg'_br : ∀ k₁ k₂, k₁.val + 1 = k₂.val ∨ k₂.val + 1 = k₁.val →
                g' k₁ * g' k₂ * g' k₁ = g' k₁ := fun k₁ k₂ h =>
              hbr (shiftTLIdx k₁) (shiftTLIdx k₂) (by simp only [shiftTLIdx]; omega)
            have hg'_comm : ∀ k₁ k₂, k₁.val + 2 ≤ k₂.val → g' k₁ * g' k₂ = g' k₂ * g' k₁ :=
              fun k₁ k₂ h => hcomm (shiftTLIdx k₁) (shiftTLIdx k₂) (by simp only [shiftTLIdx]; omega)
            have hdecomp := hk g' hg'_sq hg'_br hg'_comm
            have hcomm0 : ∀ (v : List (Fin (m - 2))),
                g ⟨0, by omega⟩ * (v.map fun k => g' (shiftTLIdx k)).prod =
                  (v.map fun k => g' (shiftTLIdx k)).prod * g ⟨0, by omega⟩ := by
              intro v; induction v with
              | nil => simp
              | cons a as iha =>
                simp only [List.map_cons, List.prod_cons, ← mul_assoc]
                rw [hcomm ⟨0, by omega⟩ (shiftTLIdx (shiftTLIdx a)) (by simp [shiftTLIdx]),
                  mul_assoc, iha, ← mul_assoc]
            have hprod_map : ∀ (v : List (Fin (m - 2))),
                (v.map fun k => g' (shiftTLIdx k)).prod =
                  ((v.map shiftTLIdx).map fun k => g (shiftTLIdx k)).prod := fun v => by
              rw [List.map_map]; rfl
            change g ⟨0, by omega⟩ * ((u₁.map g').prod * g ⟨0, by omega⟩ * (u₂.map g').prod) = _
            rw [hdecomp, add_mul, add_mul, mul_add, List.map_append, List.sum_append]
            congr 1
            · rw [list_sum_mul, list_sum_mul, list_mul_sum]
              simp only [l'0, List.map_map]
              congr 1; apply List.map_congr_left; intro x _
              simp only [Function.comp_apply, Algebra.smul_mul_assoc, Algebra.mul_smul_comm]
              rw [← mul_assoc (g ⟨0, by omega⟩), ← mul_assoc (g ⟨0, by omega⟩), hcomm0 x.2,
                mul_assoc _ (g ⟨0, by omega⟩) (g ⟨0, by omega⟩), hsq,
                Algebra.mul_smul_comm, Algebra.smul_mul_assoc, smul_smul, hprod_map]
            · rw [list_sum_mul, list_sum_mul, list_mul_sum]
              simp only [l'1, List.map_map]
              congr 1; apply List.map_congr_left; intro x _
              simp only [Function.comp_apply, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
                List.map_append, List.prod_append, ← hprod_map]
              congr 1
              have hg'0 : g' ⟨0, by omega⟩ = g ⟨1, by omega⟩ := rfl
              rw [hg'0]
              calc g ⟨0, by omega⟩ * (((x.2.1.map fun k => g' (shiftTLIdx k)).prod * g ⟨1, by omega⟩ *
                    (x.2.2.map fun k => g' (shiftTLIdx k)).prod) * g ⟨0, by omega⟩ * (u₂.map g').prod)
                  = (g ⟨0, by omega⟩ * (x.2.1.map fun k => g' (shiftTLIdx k)).prod) * g ⟨1, by omega⟩ *
                    ((x.2.2.map fun k => g' (shiftTLIdx k)).prod * g ⟨0, by omega⟩) * (u₂.map g').prod := by
                      simp only [mul_assoc]
                _ = ((x.2.1.map fun k => g' (shiftTLIdx k)).prod * g ⟨0, by omega⟩) * g ⟨1, by omega⟩ *
                    (g ⟨0, by omega⟩ * (x.2.2.map fun k => g' (shiftTLIdx k)).prod) * (u₂.map g').prod := by
                      rw [hcomm0 x.2.1, ← hcomm0 x.2.2]
                _ = (x.2.1.map fun k => g' (shiftTLIdx k)).prod * (g ⟨0, by omega⟩ * g ⟨1, by omega⟩ * g ⟨0, by omega⟩) *
                    ((x.2.2.map fun k => g' (shiftTLIdx k)).prod * (u₂.map g').prod) := by
                      simp only [mul_assoc]
                _ = (x.2.1.map fun k => g' (shiftTLIdx k)).prod * g ⟨0, by omega⟩ *
                    ((x.2.2.map fun k => g' (shiftTLIdx k)).prod * (u₂.map g').prod) := by
                      rw [hbr ⟨0, by omega⟩ ⟨1, by omega⟩ (Or.inl rfl)]
        -- Assemble over all terms of l0 and l1
        have hlist_l1 : ∀ (ls : List (R × List (Fin (m - 1)) × List (Fin (m - 1)))),
            ∃ l' : List (R × List (Fin (m - 1)) × List (Fin (m - 1))),
              ∀ {A : Type v} [Ring A] [Algebra R A] (g : Fin m → A),
                (∀ j, g j * g j = δ • g j) →
                (∀ j₁ j₂, j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val → g j₁ * g j₂ * g j₁ = g j₁) →
                (∀ j₁ j₂, j₁.val + 2 ≤ j₂.val → g j₁ * g j₂ = g j₂ * g j₁) →
                g ⟨0, by omega⟩ * (ls.map fun x => x.1 • (((x.2.1.map fun k => g (shiftTLIdx k)).prod) *
                  g ⟨0, by omega⟩ * ((x.2.2.map fun k => g (shiftTLIdx k)).prod))).sum =
                (l'.map fun x => x.1 • (((x.2.1.map fun k => g (shiftTLIdx k)).prod) *
                  g ⟨0, by omega⟩ * ((x.2.2.map fun k => g (shiftTLIdx k)).prod))).sum := by
          intro ls; induction ls with
          | nil => exact ⟨[], fun _ _ _ _ => by simp⟩
          | cons y ys ihy =>
            rcases hstep_l1 y.2.1 y.2.2 with ⟨ly, hly⟩
            rcases ihy with ⟨lys, hlys⟩
            refine ⟨(ly.map fun z => (y.1 * z.1, z.2)) ++ lys, fun g hsq hbr hcomm => ?_⟩
            simp only [List.map_cons, List.sum_cons, mul_add, Algebra.mul_smul_comm,
              hly g hsq hbr hcomm, hlys g hsq hbr hcomm, List.map_append, List.sum_append]
            congr 1
            rw [list_smul_sum, List.map_map, List.map_map]
            congr 1; apply List.map_congr_left; intro z _; simp [smul_smul]
        rcases hlist_l1 l1 with ⟨l1', hl1'⟩
        refine ⟨[], (l0.map fun x => (x.1, [], x.2)) ++ l1', fun g hsq hbr hcomm => ?_⟩
        simp only [List.map_cons, List.prod_cons, hl g hsq hbr hcomm, mul_add,
          List.map_nil, List.sum_nil, zero_add, List.map_append, List.sum_append]
        congr 1
        · rw [list_mul_sum, List.map_map, List.map_map]
          congr 1; apply List.map_congr_left; intro x _
          simp [Algebra.mul_smul_comm]
        · exact hl1' g hsq hbr hcomm
      · -- i = shiftTLIdx i' for i' = i - 1: put `i'` in front of every left word.
        let i' : Fin (m - 1) := ⟨i.val - 1, by omega⟩
        have hi_eq : i = shiftTLIdx i' := Fin.ext (by dsimp [shiftTLIdx, i']; omega)
        rw [hi_eq]
        refine ⟨l0.map fun x => (x.1, i' :: x.2), l1.map fun x => (x.1, i' :: x.2.1, x.2.2),
          fun g hsq hbr hcomm => ?_⟩
        simp only [List.map_cons, List.prod_cons, hl g hsq hbr hcomm, mul_add]
        congr 1
        · rw [list_mul_sum, List.map_map, List.map_map]
          congr 1; apply List.map_congr_left; intro x _
          simp [Algebra.mul_smul_comm]
        · rw [list_mul_sum, List.map_map, List.map_map]
          congr 1; apply List.map_congr_left; intro x _
          simp [Algebra.mul_smul_comm, mul_assoc]
/-! ### Adding an arc at the first two points -/

/-- Put an arc joining two new points in front of a half-diagram. -/
def addCap {m p : ℕ} (z : HalfDiag m p) : HalfDiag (m + 2) p where
  mate := Fin.cases (Fin.succ 0) (Fin.cases 0 fun y => (z.mate y).succ.succ)
  invol x := by
    induction x using Fin.cases with
    | zero => rfl
    | succ x =>
      induction x using Fin.cases with
      | zero => rfl
      | succ y => simp only [Fin.cases_succ, z.invol]
  defects := by
    rw [Fin.card_filter_univ_succ]
    refine (if_neg (Fin.succ_ne_zero (0 : Fin (m + 1)))).trans ?_
    rw [Fin.card_filter_univ_succ]
    refine (if_neg (Fin.succ_ne_zero (0 : Fin (m + 1))).symm).trans ?_
    refine (congrArg Finset.card (Finset.ext fun y => ?_)).trans z.defects
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.cases_succ, Fin.succ_inj]
  planar a c b hac hcb hab := by
    rw [Fin.lt_def] at hac hcb
    induction a using Fin.cases with
    | zero =>
      have h := congrArg Fin.val hab
      simp only [Fin.cases_zero, Fin.val_succ, Fin.val_zero] at h hac
      omega
    | succ a =>
      induction a using Fin.cases with
      | zero =>
        have h := congrArg Fin.val hab
        simp only [Fin.cases_succ, Fin.cases_zero, Fin.val_zero] at h
        omega
      | succ a =>
        obtain ⟨c, rfl⟩ := (Fin.eq_zero_or_eq_succ c).resolve_left fun h => by simp [h] at hac
        obtain ⟨c, rfl⟩ := (Fin.eq_zero_or_eq_succ c).resolve_left fun h => by simp [h] at hac
        obtain ⟨b, rfl⟩ := (Fin.eq_zero_or_eq_succ b).resolve_left fun h => by simp [h] at hcb
        obtain ⟨b, rfl⟩ := (Fin.eq_zero_or_eq_succ b).resolve_left fun h => by simp [h] at hcb
        simp only [Fin.cases_succ, Fin.succ_inj, Fin.succ_lt_succ_iff, ne_eq, ← Fin.lt_def] at *
        exact z.planar a c b hac hcb hab

lemma addCap_zero {m p : ℕ} (z : HalfDiag m p) : (addCap z).mate 0 = Fin.succ 0 := rfl

lemma addCap_one {m p : ℕ} (z : HalfDiag m p) : (addCap z).mate (Fin.succ 0) = 0 := rfl

lemma addCap_succ {m p : ℕ} (z : HalfDiag m p) (y : Fin m) :
    (addCap z).mate y.succ.succ = (z.mate y).succ.succ := rfl

lemma addCap_injective {m p : ℕ} : Function.Injective (addCap (m := m) (p := p)) :=
  fun z₁ z₂ h => HalfDiag.ext (funext fun y => Fin.succ_injective _ (Fin.succ_injective _ (by
    rw [← addCap_succ, ← addCap_succ, h])))

/-- A half-diagram whose first two points are joined comes from `addCap`. -/
lemma exists_addCap {m p : ℕ} (u : HalfDiag (m + 2) p) (h0 : u.mate 0 = Fin.succ 0) :
    ∃ z, addCap z = u := by
  have h1 : u.mate (Fin.succ 0) = 0 := by rw [← h0, u.invol]
  have hex : ∀ y : Fin m, ∃ z : Fin m, u.mate y.succ.succ = z.succ.succ := fun y => by
    obtain ⟨z, hz⟩ := (Fin.eq_zero_or_eq_succ (u.mate y.succ.succ)).resolve_left fun h => by
      have h2 := u.invol y.succ.succ
      rw [h, h0] at h2
      exact Fin.succ_ne_zero y (Fin.succ_injective _ h2.symm)
    obtain ⟨z', hz'⟩ := (Fin.eq_zero_or_eq_succ z).resolve_left fun h => by
      have h2 := u.invol y.succ.succ
      rw [hz, h, h1] at h2
      exact Fin.succ_ne_zero _ h2.symm
    exact ⟨z', by rw [hz, hz']⟩
  choose f hf using hex
  refine ⟨⟨f, fun y => ?_, ?_, fun a c b hac hcb hab => ?_⟩, HalfDiag.ext (funext fun x => ?_)⟩
  · apply Fin.succ_injective; apply Fin.succ_injective; rw [← hf, ← hf, u.invol]
  · have h := u.defects
    rw [Fin.card_filter_univ_succ, if_neg (by rw [h0]; exact Fin.succ_ne_zero 0),
      Fin.card_filter_univ_succ, if_neg (by rw [h1]; exact (Fin.succ_ne_zero 0).symm)] at h
    simpa only [hf, Fin.succ_inj] using h
  · have h := u.planar a.succ.succ c.succ.succ b.succ.succ
      (Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr hac))
      (Fin.succ_lt_succ_iff.mpr (Fin.succ_lt_succ_iff.mpr hcb)) (by rw [hf, hab])
    simpa only [hf, Fin.succ_inj, Fin.succ_lt_succ_iff, ne_eq] using h
  · rcases Fin.eq_zero_or_eq_succ x with h | ⟨x, h⟩
    · rw [h, addCap_zero, h0]
    · rcases Fin.eq_zero_or_eq_succ x with h' | ⟨x, h'⟩
      · rw [h, h', addCap_one, h1]
      · rw [h, h', addCap_succ, hf]

/-- The generator index `i + 2`. -/
def shiftTwo {m : ℕ} (i : Fin (m - 1)) : Fin (m + 2 - 1) :=
  shiftTLIdx (n := m + 1) (shiftTLIdx (n := m) i)

lemma tlStep_addCap {m p : ℕ} (i : Fin (m - 1)) (z : HalfDiag m p) :
    tlStep (n := m + 2) (shiftTwo i) (addCap z) = (tlStep i z).map (Prod.map id addCap) :=
  tlStep_embed (fun y => y.succ.succ)
    (fun _ _ h => Fin.succ_injective _ (Fin.succ_injective _ h)) addCap
    (fun z y => addCap_succ z y)
    (fun z z' x hx => by
      rcases Fin.eq_zero_or_eq_succ x with h | ⟨x, h⟩
      · rw [h, addCap_zero, addCap_zero]
      · rcases Fin.eq_zero_or_eq_succ x with h' | ⟨x, h'⟩
        · rw [h, h', addCap_one, addCap_one]
        · exact absurd (h.trans (congrArg Fin.succ h')) (hx x)) i (shiftTwo i) rfl rfl z

/-- Values of `E₀ f` vanish at half-diagrams whose first two points are not joined. -/
lemma tlE_zero_apply_off {R : Type*} [CommRing R] (δ : R) {m p : ℕ}
    (f : HalfDiag (m + 2) p → R) (u : HalfDiag (m + 2) p) (hu : u.mate 0 ≠ Fin.succ 0) :
    tlE (n := m + 2) δ ⟨0, by omega⟩ f u = 0 := by
  refine Finset.sum_eq_zero fun v _ => ?_
  cases hst : tlStep (n := m + 2) ⟨0, by omega⟩ v with
  | none => rfl
  | some q =>
    rcases q with ⟨b, v'⟩
    have hv' : v' ≠ u := fun h => hu (h ▸ tlStep_mate_ab (n := m + 2) ⟨0, by omega⟩ v hst)
    cases b <;> simp [hv']

/-- The trace of `E₀ X` only sees the half-diagrams whose first two points are joined. -/
lemma diagTrace_E0_mul {R : Type*} [CommRing R] (δ : R) {m p : ℕ}
    (X : Module.End R (HalfDiag (m + 2) p → R)) :
    diagTrace (tlE (n := m + 2) δ ⟨0, by omega⟩ * X) =
      ∑ z : HalfDiag m p, tlE (n := m + 2) δ ⟨0, by omega⟩ (X (hdBasis (addCap z))) (addCap z) := by
  refine (Fintype.sum_of_injective addCap addCap_injective _ _ (fun u hu => ?_) fun z => rfl).symm
  exact tlE_zero_apply_off δ _ u fun h => hu (exists_addCap u h)

lemma tlE_zero_hdLift_addCap {R : Type*} [CommRing R] (δ : R) {m p : ℕ} (f : HalfDiag m p → R) :
    tlE (n := m + 2) δ ⟨0, by omega⟩ (hdLift addCap f) = δ • hdLift addCap f := by
  rw [hd_vec_eq_sum_basis f]
  simp only [map_sum, map_smul, hdLift_basis, Finset.smul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [tlE_basis, tlStep_of_mate_eq (n := m + 2) ⟨0, by omega⟩ (addCap z) rfl, smul_comm]

lemma tlE_zero_one_hdLift_addCap {R : Type*} [CommRing R] (δ : R) {m p : ℕ} (hm : 1 ≤ m)
    (f : HalfDiag m p → R) :
    tlE (n := m + 2) δ ⟨0, by omega⟩ (tlE (n := m + 2) δ ⟨1, by omega⟩ (hdLift addCap f)) =
      hdLift addCap f := by
  rw [hd_vec_eq_sum_basis f]
  simp only [map_sum, map_smul, hdLift_basis]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [tlE_adj_of_arc (n := m + 2) δ ⟨0, by omega⟩ ⟨1, by omega⟩ (Or.inl rfl) (addCap z) rfl]

/-- Terms of `tlTrace` beyond the number of points vanish. -/
lemma tlTrace_eq_sum_add_two {R : Type*} [CommRing R] (δ : R) (m : ℕ)
    (X : (p : ℕ) → Module.End R (HalfDiag m p → R)) :
    ∑ p ∈ Finset.range (m + 2 + 1), cheb δ p * diagTrace (X p) = tlTrace δ m X := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, diagTrace_of_lt (by omega),
    diagTrace_of_lt (by omega), mul_zero, mul_zero, add_zero, add_zero]
  rfl

/-- `tlTrace` of `E₀` times a word shifted twice. -/
lemma tlTrace_E0_shiftTwo {R : Type*} [CommRing R] (δ : R) {m : ℕ} (w : List (Fin (m - 1))) :
    tlTrace δ (m + 2) (fun p => tlE δ ⟨0, by omega⟩ * tlEWord δ (m + 2) p (w.map shiftTwo)) =
      δ * tlTrace δ m (fun p => tlEWord δ m p w) := by
  rw [← tlTrace_eq_sum_add_two δ m, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [diagTrace_E0_mul, diagTrace_eq_sum_hdBasis, mul_left_comm]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← hdLift_basis (R := R) addCap z, tlEWord_hdLift δ addCap shiftTwo tlStep_addCap,
    tlE_zero_hdLift_addCap, Pi.smul_apply, hdLift_apply addCap addCap_injective, smul_eq_mul]

/-- `tlTrace` of `E₀ E₁` times a word shifted twice. -/
lemma tlTrace_E0_E1_shiftTwo {R : Type*} [CommRing R] (δ : R) {m : ℕ} (hm : 1 ≤ m)
    (w : List (Fin (m - 1))) :
    tlTrace δ (m + 2) (fun p => tlE δ ⟨0, by omega⟩ *
      (tlE δ ⟨1, by omega⟩ * tlEWord δ (m + 2) p (w.map shiftTwo))) =
      tlTrace δ m (fun p => tlEWord δ m p w) := by
  rw [← tlTrace_eq_sum_add_two δ m]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [diagTrace_E0_mul, diagTrace_eq_sum_hdBasis]
  congr 1
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Module.End.mul_apply, ← hdLift_basis (R := R) addCap z,
    tlEWord_hdLift δ addCap shiftTwo tlStep_addCap, tlE_zero_one_hdLift_addCap δ hm,
    hdLift_apply addCap addCap_injective]

/-! ### The second Markov identity -/

private lemma tlTrace_list_sum {R : Type*} [CommRing R] (δ : R) (n : ℕ) {α : Type*} (l : List α)
    (f : α → (p : ℕ) → Module.End R (HalfDiag n p → R)) :
    tlTrace δ n (fun p => (l.map fun a => f a p).sum) = (l.map fun a => tlTrace δ n (f a)).sum := by
  induction l with
  | nil => simp [tlTrace, diagTrace]
  | cons a as ih => simp only [List.map_cons, List.sum_cons, tlTrace_add, ih]

/-- `E₀` commutes with words in the generators `E₂, E₃, …`. -/
lemma tlE_zero_comm_shiftTwo {R : Type*} [CommRing R] (δ : R) {m : ℕ} (p : ℕ)
    (w : List (Fin (m - 1))) :
    tlE δ ⟨0, by omega⟩ * tlEWord δ (m + 2) p (w.map shiftTwo) =
      tlEWord δ (m + 2) p (w.map shiftTwo) * tlE δ ⟨0, by omega⟩ := by
  induction w with
  | nil => rw [List.map_nil, tlEWord_nil, mul_one, one_mul]
  | cons a as ih =>
    rw [List.map_cons, tlEWord_cons, ← mul_assoc,
      tlE_comm (n := m + 2) δ ⟨0, by omega⟩ (shiftTwo a) (by simp [shiftTwo, shiftTLIdx]),
      mul_assoc, ih, ← mul_assoc]

/-- The second Markov identity for a term `u₁ E₀ u₂` of the normal form, given the identity for
one point less. -/
lemma tlTrace_E0_term {R : Type*} [CommRing R] (δ : R) {m : ℕ} (hm : 1 ≤ m)
    (ih : ∀ w : List (Fin (m - 1)),
      tlTrace δ (m + 1) (fun p => tlE δ ⟨0, by omega⟩ * tlEWord δ (m + 1) p (w.map shiftTLIdx)) =
        tlTrace δ m (fun p => tlEWord δ m p w))
    (u₁ u₂ : List (Fin (m - 1))) :
    tlTrace δ (m + 2) (fun p => tlE δ ⟨0, by omega⟩ *
      (tlEWord δ (m + 2) p (u₁.map shiftTwo) * tlE δ ⟨1, by omega⟩ *
        tlEWord δ (m + 2) p (u₂.map shiftTwo))) =
    tlTrace δ (m + 1) (fun p => tlEWord δ (m + 1) p (u₁.map shiftTLIdx) *
      tlE δ ⟨0, by omega⟩ * tlEWord δ (m + 1) p (u₂.map shiftTLIdx)) := by
  have hR : tlTrace δ (m + 1) (fun p => tlEWord δ (m + 1) p (u₁.map shiftTLIdx) *
      tlE δ ⟨0, by omega⟩ * tlEWord δ (m + 1) p (u₂.map shiftTLIdx)) =
      tlTrace δ m (fun p => tlEWord δ m p (u₂ ++ u₁)) := by
    rw [← ih (u₂ ++ u₁)]
    simp only [mul_assoc]
    rw [tlTrace_mul_comm]
    simp only [mul_assoc, ← tlEWord_append, ← List.map_append]
  rw [hR, ← tlTrace_E0_E1_shiftTwo δ hm (u₂ ++ u₁)]
  have h1 : (fun p => tlE (R := R) δ ⟨0, by omega⟩ *
      (tlEWord δ (m + 2) p (u₁.map shiftTwo) * tlE δ ⟨1, by omega⟩ *
        tlEWord δ (m + 2) p (u₂.map shiftTwo))) =
      fun p => tlEWord δ (m + 2) p (u₁.map shiftTwo) * (tlE δ ⟨0, by omega⟩ *
        (tlE δ ⟨1, by omega⟩ * tlEWord δ (m + 2) p (u₂.map shiftTwo))) := by
    funext p
    rw [mul_assoc, ← mul_assoc, tlE_zero_comm_shiftTwo, mul_assoc]
  rw [h1, tlTrace_mul_comm]
  simp only [mul_assoc, ← tlEWord_append, ← List.map_append]

/-- Second Markov identity: for `n ≥ 1` and a word `w` in the generators of `TL_n`,
the trace of `E₀` times the shifted word equals the trace of `w`. -/
lemma tlTrace_E0_shift {R : Type*} [CommRing R] (δ : R) :
    ∀ (n : ℕ) (hn : 1 ≤ n) (w : List (Fin (n - 1))),
      tlTrace δ (n + 1) (fun p => tlE δ ⟨0, by omega⟩ * tlEWord δ (n + 1) p (w.map shiftTLIdx)) =
        tlTrace δ n (fun p => tlEWord δ n p w) := by
  intro n
  induction n with
  | zero => intro hn; omega
  | succ m ih =>
    intro _ w
    have hterm0 : ∀ u : List (Fin (m - 1)),
        tlTrace δ (m + 2) (fun p => tlE δ ⟨0, by omega⟩ * tlEWord δ (m + 2) p (u.map shiftTwo)) =
          tlTrace δ (m + 1) (fun p => tlEWord δ (m + 1) p (u.map shiftTLIdx)) := fun u => by
      rw [tlTrace_E0_shiftTwo, tlTrace_shift_all]
    by_cases hm0 : m = 0
    · subst hm0
      have hw : w = [] := by
        cases w with
        | nil => rfl
        | cons a _ => exact a.elim0
      subst hw
      exact hterm0 []
    have hm : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
    obtain ⟨l0, l1, hl⟩ := tl_decomp_E0_gen δ (m + 1) (by omega) w
    have hn : ∀ p : ℕ, tlEWord δ (m + 1) p w =
        (l0.map fun x => x.1 • tlEWord δ (m + 1) p (x.2.map shiftTLIdx)).sum +
        (l1.map fun x => x.1 • (tlEWord δ (m + 1) p (x.2.1.map shiftTLIdx) *
          tlE δ ⟨0, by omega⟩ * tlEWord δ (m + 1) p (x.2.2.map shiftTLIdx))).sum := fun p => by
      have h := hl (tlE (n := m + 1) (p := p) δ) (tlE_sq δ) (tlE_braid δ) (tlE_comm δ)
      simpa only [tlEWord, List.map_map, Function.comp_def] using h
    have hn1 : ∀ p : ℕ, tlEWord δ (m + 2) p (w.map shiftTLIdx) =
        (l0.map fun x => x.1 • tlEWord δ (m + 2) p (x.2.map shiftTwo)).sum +
        (l1.map fun x => x.1 • (tlEWord δ (m + 2) p (x.2.1.map shiftTwo) *
          tlE δ ⟨1, by omega⟩ * tlEWord δ (m + 2) p (x.2.2.map shiftTwo))).sum := fun p => by
      have h := hl (fun i => tlE (n := m + 2) (p := p) δ (shiftTLIdx (n := m + 1) i))
        (fun i => tlE_sq δ _)
        (fun i j hij => tlE_braid δ _ _ (by simp only [shiftTLIdx]; omega))
        (fun i j hij => tlE_comm δ _ _ (by simp only [shiftTLIdx]; omega))
      simp only [tlEWord, List.map_map, Function.comp_def]
      exact h
    simp only [hn, hn1, mul_add, list_mul_sum, List.map_map, Function.comp_def, mul_smul_comm]
    rw [tlTrace_add, tlTrace_add, tlTrace_list_sum, tlTrace_list_sum, tlTrace_list_sum,
      tlTrace_list_sum]
    simp only [tlTrace_smul]
    congr 1
    · simp only [hterm0]
    · simp only [tlTrace_E0_term δ hm (ih hm)]

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid
