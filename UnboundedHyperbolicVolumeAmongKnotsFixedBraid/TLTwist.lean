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
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.TLCell

/-!
# The full twist on Temperley–Lieb cell modules (Lemma 5.4)

For `n ≥ 3`, given `BraidGroupCenter`, the full twist acts on the cell module `W_{n,p}` over `ℤ[A, A⁻¹]` as
multiplication by a power of `A` times a sign (`lemma_5_4_tlCellRep_fullTwist_scalar`). So for a complex unit
`A` and an even integer `m` with `A ^ m = 1`, the power `(Δ²)^m` acts as the identity.
-/

@[expose] public section

noncomputable section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid

open scoped Classical LaurentPolynomial
/-! ## 1. Lemma 5.4: Full twist `Δ²` acts as a signed monomial `±A^r • id` on `W_{n, p}` -/

/-- Canonical `(n, p)`-half-diagram: defects `0, …, p - 1` followed by adjacent arcs
`(p, p + 1), (p + 2, p + 3), …, (n - 2, n - 1)`. -/
def canonHalfDiag (n p : ℕ) (hpn : p ≤ n) (hpar : (n - p) % 2 = 0) : HalfDiag n p where
  mate x :=
    if h1 : x.val < p then x
    else if h2 : (x.val - p) % 2 = 0 then ⟨x.val + 1, by omega⟩
    else ⟨x.val - 1, by omega⟩
  invol x := by
    by_cases h1 : x.val < p
    · simp [h1]
    · by_cases h2 : (x.val - p) % 2 = 0
      · simp only [h1, h2, ↓reduceDIte]
        have h3 : ¬ (x.val + 1 < p) := by omega
        have h4 : ¬ ((x.val + 1 - p) % 2 = 0) := by omega
        simp only [h3, h4, ↓reduceDIte]; ext; simp
      · simp only [h1, h2, ↓reduceDIte]
        have h3 : ¬ (x.val - 1 < p) := by omega
        have h4 : (x.val - 1 - p) % 2 = 0 := by omega
        simp only [h3, h4, ↓reduceDIte]; ext; dsimp; omega
  defects := by
    have hset : (Finset.univ.filter fun x : Fin n =>
        (if h1 : x.val < p then x
         else if h2 : (x.val - p) % 2 = 0 then ⟨x.val + 1, by omega⟩
         else ⟨x.val - 1, by omega⟩) = x) =
        Finset.univ.filter fun x : Fin n => x.val < p := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : x.val < p
      · simp [h1]
      · by_cases h2 : (x.val - p) % 2 = 0
        · simp only [h1, h2, ↓reduceDIte, iff_false]
          intro h
          have h' : x.val + 1 = x.val := congrArg Fin.val h
          omega
        · simp only [h1, h2, ↓reduceDIte, iff_false]
          intro h
          have h' : x.val - 1 = x.val := congrArg Fin.val h
          omega
    rw [hset]
    let e : {x : Fin n // x.val < p} ≃ Fin p :=
      { toFun := fun x => ⟨x.1.val, x.2⟩
        invFun := fun k => ⟨⟨k.val, by omega⟩, k.isLt⟩
        left_inv := fun x => Subtype.ext (Fin.ext rfl)
        right_inv := fun k => Fin.ext rfl }
    rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
  planar a c b hac hcb hab := by
    by_cases h1 : a.val < p
    · simp only [h1, ↓reduceDIte] at hab; exact False.elim ((hac.trans hcb).ne hab)
    · by_cases h2 : (a.val - p) % 2 = 0
      · simp only [h1, h2, ↓reduceDIte] at hab
        have hval := congrArg Fin.val hab
        simp only [Fin.lt_def] at hac hcb
        dsimp at hval; omega
      · simp only [h1, h2, ↓reduceDIte] at hab
        have hval := congrArg Fin.val hab
        simp only [Fin.lt_def] at hac hcb
        dsimp at hval; omega

/-- Evaluate a list of Temperley–Lieb generators `E_{i₁} ⋯ E_{i_k}` on `W_{n, p}(R)`. -/
def tlEWord {R : Type*} [CommRing R] (δ : R) (n p : ℕ) (w : List (Fin (n - 1))) :
    Module.End R (HalfDiag n p → R) :=
  (w.map (tlE (n := n) (p := p) δ)).prod

lemma tlEWord_nil {R : Type*} [CommRing R] (δ : R) (n p : ℕ) :
    tlEWord δ n p [] = 1 := rfl

lemma tlEWord_cons {R : Type*} [CommRing R] (δ : R) (n p : ℕ) (i : Fin (n - 1))
    (w : List (Fin (n - 1))) :
    tlEWord δ n p (i :: w) = tlE δ i * tlEWord δ n p w := rfl

lemma tlEWord_append {R : Type*} [CommRing R] (δ : R) (n p : ℕ)
    (w₁ w₂ : List (Fin (n - 1))) :
    tlEWord δ n p (w₁ ++ w₂) = tlEWord δ n p w₁ * tlEWord δ n p w₂ := by
  simp [tlEWord, List.map_append, List.prod_append]

/-- A half-diagram with all the arcs `(p + 2k, p + 2k + 1)` is the canonical one. -/
private lemma eq_canonHalfDiag_of_arcs {n p : ℕ} (hpn : p ≤ n) (hpar : (n - p) % 2 = 0)
    (v : HalfDiag n p)
    (harcs : ∀ (k : ℕ) (hk : p + 2 * k + 1 < n),
      v.mate ⟨p + 2 * k, by omega⟩ = ⟨p + 2 * k + 1, hk⟩) :
    v = canonHalfDiag n p hpn hpar := by
  have heven : ∀ x : Fin n, p ≤ x.val → (x.val - p) % 2 = 0 → (v.mate x).val = x.val + 1 := by
    intro x hx hev
    have hxn := x.isLt
    have h := harcs ((x.val - p) / 2) (by omega)
    have hx_eq : x = ⟨p + 2 * ((x.val - p) / 2), by omega⟩ := Fin.ext (by dsimp; omega)
    have h' := (congrArg v.mate hx_eq).trans h
    rw [h']; dsimp; omega
  have hodd : ∀ x : Fin n, p ≤ x.val → (x.val - p) % 2 ≠ 0 → (v.mate x).val = x.val - 1 := by
    intro x hx hev
    have hxn := x.isLt
    let y : Fin n := ⟨x.val - 1, by omega⟩
    have h := heven y (by dsimp [y]; omega) (by dsimp [y]; omega)
    have hyx : v.mate y = x := Fin.ext (by rw [h]; dsimp [y]; omega)
    rw [← hyx, v.invol, hyx]
  have hge_nondef : ∀ x : Fin n, p ≤ x.val → v.mate x ≠ x := by
    intro x hx h
    have hv := congrArg Fin.val h
    by_cases hev : (x.val - p) % 2 = 0
    · rw [heven x hx hev] at hv; omega
    · rw [hodd x hx hev] at hv; omega
  have hlt_def : ∀ x : Fin n, x.val < p → v.mate x = x := by
    have hsub : (Finset.univ.filter fun x : Fin n => v.mate x = x) ⊆
        Finset.univ.filter fun x : Fin n => x.val < p := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      by_contra hge; exact hge_nondef x (not_lt.mp hge) hx
    have hcard_rhs : (Finset.univ.filter fun x : Fin n => x.val < p).card = p := by
      let e : {x : Fin n // x.val < p} ≃ Fin p :=
        ⟨fun x => ⟨x.1.val, x.2⟩, fun k => ⟨⟨k.val, by omega⟩, k.isLt⟩,
         fun _ => Subtype.ext (Fin.ext rfl), fun _ => Fin.ext rfl⟩
      rw [← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]
    have heq_set := Finset.eq_of_subset_of_card_le hsub (by rw [v.defects, hcard_rhs])
    intro x hx
    have hmem : x ∈ Finset.univ.filter fun y : Fin n => v.mate y = y := by
      rw [heq_set]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩
    exact (Finset.mem_filter.mp hmem).2
  ext x
  by_cases h1 : x.val < p
  · simp [canonHalfDiag, h1, hlt_def x h1]
  · by_cases h2 : (x.val - p) % 2 = 0
    · simp only [canonHalfDiag, h1, h2, ↓reduceDIte]; exact heven x (by omega) h2
    · simp only [canonHalfDiag, h1, h2, ↓reduceDIte]; exact hodd x (by omega) h2

/-- If the point after every short arc `(k, k + 1)` is the left end of an arc, the half-diagram is
canonical. -/
private lemma eq_canonHalfDiag_of_no_slide {n p : ℕ} (hpn : p ≤ n) (hpar : (n - p) % 2 = 0)
    (u : HalfDiag n p)
    (h : ∀ (k : ℕ) (hk : k + 2 < n), u.mate ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ →
      k + 2 < (u.mate ⟨k + 2, hk⟩).val) :
    u = canonHalfDiag n p hpn hpar := by
  -- every arc is short
  have hshort : ∀ (d : ℕ) (x : Fin n), x.val < (u.mate x).val → (u.mate x).val - x.val ≤ d →
      (u.mate x).val = x.val + 1 := by
    intro d
    induction d with
    | zero => intro x h1 h2; omega
    | succ d ih =>
      intro x h1 h2
      by_contra hne
      have hy := (u.mate x).isLt
      let c : Fin n := ⟨(u.mate x).val - 1, by omega⟩
      have hcval : c.val = (u.mate x).val - 1 := rfl
      have hpl := u.planar x c (u.mate x) (by rw [Fin.lt_def]; omega) (by rw [Fin.lt_def]; omega) rfl
      have hp1 : x.val < (u.mate c).val := hpl.1
      have hp2 : (u.mate c).val < (u.mate x).val := hpl.2.1
      have hp3 : (u.mate c).val ≠ c.val := fun e => hpl.2.2 (Fin.ext e)
      have hinv : u.mate (u.mate c) = c := u.invol c
      have hs := ih (u.mate c) (by rw [hinv]; omega) (by rw [hinv]; omega)
      rw [hinv] at hs
      have hk2 : (u.mate c).val + 2 < n := by omega
      have harc : u.mate ⟨(u.mate c).val, by omega⟩ = ⟨(u.mate c).val + 1, by omega⟩ := by
        change u.mate (u.mate c) = _
        rw [hinv]; exact Fin.ext hs
      have hlt := h _ hk2 harc
      have he : (⟨(u.mate c).val + 2, hk2⟩ : Fin n) = u.mate x := Fin.ext (by dsimp; omega)
      rw [he, u.invol] at hlt
      omega
  have hstep : ∀ x y : Fin n, x.val < (u.mate x).val → y.val = x.val + 2 → y.val < (u.mate y).val := by
    intro x y hx hy
    have hyn := y.isLt
    have hs := hshort _ x hx le_rfl
    have hlt := h x.val (by omega) (Fin.ext hs)
    have he : (⟨x.val + 2, by omega⟩ : Fin n) = y := Fin.ext hy.symm
    rw [he] at hlt; omega
  have hchain : ∀ (k : ℕ) (x y : Fin n), x.val < (u.mate x).val → y.val = x.val + 2 * k →
      y.val < (u.mate y).val := by
    intro k
    induction k with
    | zero => intro x y hx hy; rw [show y = x from Fin.ext (by omega)]; exact hx
    | succ k ih =>
      intro x y hx hy
      have hyn := y.isLt
      exact hstep ⟨x.val + 2 * k, by omega⟩ y (ih x _ hx rfl) (by dsimp; omega)
  -- the defects come first
  have hleft : ∀ x d : Fin n, x.val < (u.mate x).val → x.val < d.val → u.mate d ≠ d := by
    intro x d hx hd he
    have hdn := d.isLt
    have hev := congrArg Fin.val he
    rcases Nat.even_or_odd' (d.val - x.val) with ⟨k, hk | hk⟩
    · have := hchain k x d hx (by omega); omega
    · let z : Fin n := ⟨x.val + 2 * k, by omega⟩
      have hzv : z.val = x.val + 2 * k := rfl
      have hz := hshort _ z (hchain k x z hx rfl) le_rfl
      have hzd : u.mate z = d := Fin.ext (by omega)
      have : z = d := by rw [← u.invol z, hzd, he]
      have := congrArg Fin.val this
      omega
  have hlower : ∀ y d : Fin n, u.mate d = d → y.val < d.val → u.mate y = y := by
    intro y d hd hy
    by_contra hne
    have hne' : (u.mate y).val ≠ y.val := fun e => hne (Fin.ext e)
    rcases Nat.lt_or_gt_of_ne hne' with hlt | hgt
    · exact hleft (u.mate y) d (by rw [u.invol]; exact hlt) (by omega) hd
    · exact hleft y d hgt hy hd
  have hfirst : ∀ hp : p < n, p < (u.mate ⟨p, hp⟩).val := by
    intro hp
    have hnd : u.mate ⟨p, hp⟩ ≠ ⟨p, hp⟩ := by
      intro hd
      have hsub : Finset.Iic (⟨p, hp⟩ : Fin n) ⊆ Finset.univ.filter fun x : Fin n => u.mate x = x := by
        intro y hy
        rw [Finset.mem_Iic, Fin.le_def] at hy
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ y, ?_⟩
        rcases Nat.lt_or_eq_of_le hy with h1 | h1
        · exact hlower y _ hd h1
        · rw [show y = ⟨p, hp⟩ from Fin.ext h1]; exact hd
      have := Finset.card_le_card hsub
      rw [u.defects, Fin.card_Iic] at this
      dsimp at this; omega
    by_contra hge
    have hne' : (u.mate ⟨p, hp⟩).val ≠ p := fun e => hnd (Fin.ext e)
    have hsub : (Finset.univ.filter fun x : Fin n => u.mate x = x) ⊆
        (Finset.Iio (⟨p, hp⟩ : Fin n)).erase (u.mate ⟨p, hp⟩) := by
      intro y hy
      have hy' := (Finset.mem_filter.mp hy).2
      refine Finset.mem_erase.mpr ⟨fun e => ?_, ?_⟩
      · rw [e, u.invol] at hy'; exact hnd hy'.symm
      · rw [Finset.mem_Iio, Fin.lt_def]
        by_contra hge'
        rcases Nat.lt_or_eq_of_le (not_lt.mp hge') with h1 | h1
        · exact hnd (hlower _ y hy' h1)
        · rw [show y = ⟨p, hp⟩ from Fin.ext h1.symm] at hy'; exact hnd hy'
    have hmem : u.mate ⟨p, hp⟩ ∈ Finset.Iio (⟨p, hp⟩ : Fin n) := by
      rw [Finset.mem_Iio, Fin.lt_def]; dsimp; omega
    have hc := Finset.card_le_card hsub
    have hc' := Finset.card_erase_lt_of_mem hmem
    rw [u.defects] at hc
    rw [Fin.card_Iio] at hc'
    dsimp at hc'; omega
  refine eq_canonHalfDiag_of_arcs hpn hpar u fun k hk => ?_
  have hz := hchain k ⟨p, by omega⟩ ⟨p + 2 * k, by omega⟩ (hfirst (by omega)) rfl
  exact Fin.ext (hshort _ _ hz le_rfl)

/-- Weight of a half-diagram: the sum of `n - x` over the left ends `x` of its arcs. -/
private def leftWeight {n p : ℕ} (u : HalfDiag n p) : ℕ :=
  ∑ x : Fin n, if x < u.mate x then n - x.val else 0

/-- Sliding the arc `(k, k + 1)` one step to the right past a point that is not a left end is undone
by `E_k` with coefficient `1`, and it lowers the weight. -/
private lemma exists_slide_right {R : Type*} [CommRing R] (δ : R) {n p : ℕ} (u : HalfDiag n p)
    (k : ℕ) (hk : k + 2 < n) (harc : u.mate ⟨k, by omega⟩ = ⟨k + 1, by omega⟩)
    (hle : (u.mate ⟨k + 2, hk⟩).val ≤ k + 2) :
    ∃ v : HalfDiag n p, tlE δ ⟨k, by omega⟩ (hdBasis (R := R) v) = hdBasis u ∧
      leftWeight v < leftWeight u := by
  let a : Fin n := ⟨k, by omega⟩
  let b : Fin n := ⟨k + 1, by omega⟩
  let c : Fin n := ⟨k + 2, hk⟩
  have hav : a.val = k := rfl
  have hbv : b.val = k + 1 := rfl
  have hcv : c.val = k + 2 := rfl
  have hab : a ≠ b := fun h => by have := congrArg Fin.val h; omega
  have hbc : b ≠ c := fun h => by have := congrArg Fin.val h; omega
  have hac : a ≠ c := fun h => by have := congrArg Fin.val h; omega
  have hma : u.mate a = b := harc
  have hmb : u.mate b = a := by rw [← hma, u.invol]
  have hmc_a : u.mate c ≠ a := fun h => hbc (by rw [← hma, ← h, u.invol])
  have hmc_b : u.mate c ≠ b := fun h => hac (by rw [← hmb, ← h, u.invol])
  have hmcle : (u.mate c).val ≤ k + 2 := hle
  -- the slid diagram
  obtain ⟨v, hv, hvb, hva, hvx⟩ : ∃ v : HalfDiag n p,
      tlStep ⟨k + 1, by omega⟩ u = some (false, v) ∧ v.mate b = c ∧ v.mate a ≤ a ∧
      ∀ x, x ≠ a → x ≠ b → (x < v.mate x ↔ x < u.mate x) := by
    rcases tlStep_cases_mate ⟨k + 1, by omega⟩ u with ⟨h1, _⟩ | ⟨h1, _, _⟩ | ⟨_, _, h1, _, _⟩ |
        ⟨v, h1, _, _, h2, hm⟩ | ⟨v, h1, _, _, h2, _, _, hm⟩
    · exact absurd (hmb.symm.trans h1) hac
    · exact absurd (hmb.symm.trans h1) hab
    · exact absurd (hmb.symm.trans h1) hab
    · change ∀ x, v.mate x = if x = b then c else if x = c then b else if x = u.mate b then u.mate b
        else u.mate x at hm
      change u.mate c = c at h2
      rw [hmb] at hm
      refine ⟨v, h1, by rw [hm]; simp, by rw [hm]; simp [hab, hac], fun x hxa hxb => ?_⟩
      by_cases hxc : x = c
      · rw [hxc, hm, h2]; simp [hbc.symm, Fin.lt_def, hbv, hcv]
      · rw [hm]; simp [hxa, hxb, hxc]
    · change ∀ x, v.mate x = if x = b then c else if x = c then b else if x = u.mate b then u.mate c
        else if x = u.mate c then u.mate b else u.mate x at hm
      change u.mate c ≠ c at h2
      rw [hmb] at hm
      have hv1 : (u.mate c).val ≠ k + 2 := fun e => h2 (Fin.ext e)
      have hv2 : (u.mate c).val ≠ k + 1 := fun e => hmc_b (Fin.ext e)
      have hv3 : (u.mate c).val ≠ k := fun e => hmc_a (Fin.ext e)
      refine ⟨v, h1, by rw [hm]; simp, ?_, fun x hxa hxb => ?_⟩
      · rw [hm]; simp only [hab, hac, ↓reduceIte]; rw [Fin.le_def]; omega
      · by_cases hxc : x = c
        · rw [hxc, hm]; simp only [hbc.symm, ↓reduceIte, Fin.lt_def]; omega
        · by_cases hxm : x = u.mate c
          · rw [hxm, hm, u.invol]
            simp only [hmc_a, hmc_b, h2, ↓reduceIte, Fin.lt_def]; omega
          · rw [hm]; simp [hxa, hxb, hxc, hxm]
  refine ⟨v, ?_, ?_⟩
  · have h := tlE_adj_of_arc δ ⟨k, by omega⟩ ⟨k + 1, by omega⟩ (Or.inl rfl) u harc
    rwa [tlE_basis δ ⟨k + 1, by omega⟩, hv] at h
  · unfold leftWeight
    rw [← Equiv.sum_comp (Equiv.swap a b)]
    refine Finset.sum_lt_sum (fun x _ => ?_) ⟨a, Finset.mem_univ a, ?_⟩
    · by_cases hxa : x = a
      · rw [hxa, Equiv.swap_apply_left, hvb, hma]
        simp only [Fin.lt_def]; split_ifs <;> omega
      · by_cases hxb : x = b
        · rw [hxb, Equiv.swap_apply_right, if_neg (not_lt.mpr hva)]; exact Nat.zero_le _
        · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb]
          simp only [hvx x hxa hxb]; exact le_rfl
    · rw [Equiv.swap_apply_left, hvb, hma]
      simp only [Fin.lt_def]; split_ifs <;> omega

/-- Every basis vector `e_u` of `W_{n, p}` is reachable from `e_{u₀}` by a word in `E_i` with
coefficient `1` (no `δ` factors). -/
lemma exists_tlEWord_canon {R : Type*} [CommRing R] (δ : R) {n p : ℕ}
    (hpn : p ≤ n) (hpar : (n - p) % 2 = 0) (u : HalfDiag n p) :
    ∃ W : List (Fin (n - 1)),
      tlEWord δ n p W (hdBasis (R := R) (canonHalfDiag n p hpn hpar)) = hdBasis u := by
  induction hw : leftWeight u using Nat.strong_induction_on generalizing u with
  | _ w ih =>
    by_cases h : ∀ (k : ℕ) (hk : k + 2 < n), u.mate ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ →
        k + 2 < (u.mate ⟨k + 2, hk⟩).val
    · refine ⟨[], ?_⟩
      rw [tlEWord_nil, Module.End.one_apply, ← eq_canonHalfDiag_of_no_slide hpn hpar u h]
    · push Not at h
      rcases h with ⟨k, hk, harc, hle⟩
      rcases exists_slide_right δ u k hk harc hle with ⟨v, hv, hlt⟩
      rcases ih _ (hw ▸ hlt) v rfl with ⟨W, hW⟩
      exact ⟨⟨k, by omega⟩ :: W, by rw [tlEWord_cons, Module.End.mul_apply, hW, hv]⟩

/-- A half-diagram in the support of `E_i f` has the arc `(i, i + 1)`. -/
private lemma mate_of_tlE_apply_ne_zero {R : Type*} [CommRing R] (δ : R) {n p : ℕ} (i : Fin (n - 1))
    (f : HalfDiag n p → R) (v : HalfDiag n p) (h : tlE δ i f v ≠ 0) :
    v.mate ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ = ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ := by
  change (∑ w : HalfDiag n p, _) ≠ 0 at h
  obtain ⟨w, _, hw⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  cases hst : tlStep i w with
  | none => rw [hst] at hw; exact absurd rfl hw
  | some p' =>
    rcases p' with ⟨b, w'⟩
    rw [hst] at hw
    have hwv : w' = v := by cases b <;> (by_contra hne; simp [hne] at hw)
    rw [← hwv]
    exact tlStep_mate_ab i w hst

/-- In a word of pairwise distant generators each letter can be moved to the front. -/
private lemma tlEWord_eq_tlE_mul {R : Type*} [CommRing R] (δ : R) (n p : ℕ) (i : Fin (n - 1))
    (w : List (Fin (n - 1))) (hi : i ∈ w)
    (hw : ∀ j ∈ w, j = i ∨ i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val) :
    ∃ g : Module.End R (HalfDiag n p → R), tlEWord δ n p w = tlE δ i * g := by
  induction w with
  | nil => exact absurd hi List.not_mem_nil
  | cons j w ih =>
    by_cases hij : j = i
    · exact ⟨tlEWord δ n p w, by rw [tlEWord_cons, hij]⟩
    · have hiw : i ∈ w := (List.mem_cons.mp hi).resolve_left (Ne.symm hij)
      rcases ih hiw (fun j' hj' => hw j' (List.mem_cons_of_mem j hj')) with ⟨g, hg⟩
      have hc : tlE (n := n) (p := p) δ j * tlE δ i = tlE δ i * tlE δ j := by
        rcases (hw j List.mem_cons_self).resolve_left hij with h | h
        · exact (tlE_comm δ i j h).symm
        · exact tlE_comm δ j i h
      exact ⟨tlE δ j * g, by rw [tlEWord_cons, hg, ← mul_assoc, hc, mul_assoc]⟩

/-- If an `(n, p)`-half-diagram exists, then `p ≤ n` and `n - p` is even. -/
private lemma halfDiag_parity {n p : ℕ} (u : HalfDiag n p) : p ≤ n ∧ (n - p) % 2 = 0 := by
  have hpn : p ≤ n := by
    rw [← u.defects]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)
  have hpar : (n - p) % 2 = 0 := by
    -- The non-defects of u are partitioned into 2-element orbits {x, u.mate x}
    let S := Finset.univ.filter fun x : Fin n => u.mate x ≠ x
    have hScard : S.card = n - p := by
      have h1 : S.card + (Finset.univ.filter fun x : Fin n => u.mate x = x).card = n := by
        have := Finset.sum_filter_add_sum_filter_not Finset.univ (fun x : Fin n => u.mate x ≠ x) (fun _ => (1 : ℕ))
        simpa [S] using this
      rw [u.defects] at h1; omega
    let S1 := S.filter fun x : Fin n => x < u.mate x
    let S2 := S.filter fun x : Fin n => u.mate x < x
    have hdisj : Disjoint S1 S2 := Finset.disjoint_left.mpr fun x h1 h2 =>
      (Finset.mem_filter.mp h1).2.asymm (Finset.mem_filter.mp h2).2
    have hunion : S1 ∪ S2 = S := by
      ext x; simp only [S1, S2, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro h; rcases lt_or_gt_of_ne h with h' | h'
        · exact Or.inr ⟨h, h'⟩
        · exact Or.inl ⟨h, h'⟩
    have hcard_eq : S1.card = S2.card := by
      refine Finset.card_bij (fun x _ => u.mate x) ?_ ?_ ?_
      · intro x hx
        simp only [S1, S2, S, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact ⟨fun h => hx.1 (by rw [u.invol] at h; exact h.symm), by rw [u.invol]; exact hx.2⟩
      · intro x _ y _ h; rw [← u.invol x, h, u.invol]
      · intro y hy
        simp only [S1, S2, S, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact ⟨u.mate y, ⟨fun h => hy.1 (by rw [u.invol] at h; exact h.symm), by rw [u.invol]; exact hy.2⟩, u.invol y⟩
    have h2 := Finset.card_union_of_disjoint hdisj
    rw [hunion, hScard, hcard_eq] at h2; omega
  exact ⟨hpn, hpar⟩

/-- Units of `LaurentPolynomial ℤ` are signed monomials `± T r`. -/
lemma laurent_unit_eq_pm_T {u v : LaurentPolynomial ℤ} (huv : u * v = 1) :
    ∃ (sgn : ℤ) (r : ℤ), (sgn = 1 ∨ sgn = -1) ∧ u = LaurentPolynomial.C sgn * LaurentPolynomial.T r := by
  have hu_ne : u ≠ 0 := fun h => by rw [h, zero_mul] at huv; norm_num at huv
  have hv_ne : v ≠ 0 := fun h => by rw [h, mul_zero] at huv; norm_num at huv
  have husupp : u.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (fun h => hu_ne (AddMonoidAlgebra.ext h))
  have hvsupp : v.coeff.support.Nonempty := Finsupp.support_nonempty_iff.mpr (fun h => hv_ne (AddMonoidAlgebra.ext h))
  let amax := u.coeff.support.max' husupp
  let amin := u.coeff.support.min' husupp
  let bmax := v.coeff.support.max' hvsupp
  let bmin := v.coeff.support.min' hvsupp
  have hmax_nz : (u * v).coeff (amax + bmax) ≠ 0 := by
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_single amax]
    · rw [Finsupp.sum, Finset.sum_eq_single bmax]
      · simp only [↓reduceIte]
        exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.max'_mem _ husupp))
          (Finsupp.mem_support_iff.mp (Finset.max'_mem _ hvsupp))
      · intro m₂ _ hne; simp [show amax + m₂ ≠ amax + bmax by omega]
      · intro h; exact False.elim (h (Finset.max'_mem _ hvsupp))
    · intro m₁ hm₁ hne
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun m₂ hm₂ => ?_
      have := Finset.le_max' _ _ hm₁; have := Finset.le_max' _ _ hm₂
      simp [show m₁ + m₂ ≠ amax + bmax by omega]
    · intro h; exact False.elim (h (Finset.max'_mem _ husupp))
  have hmin_nz : (u * v).coeff (amin + bmin) ≠ 0 := by
    rw [AddMonoidAlgebra.coeff_mul, Finsupp.sum, Finset.sum_eq_single amin]
    · rw [Finsupp.sum, Finset.sum_eq_single bmin]
      · simp only [↓reduceIte]
        exact mul_ne_zero (Finsupp.mem_support_iff.mp (Finset.min'_mem _ husupp))
          (Finsupp.mem_support_iff.mp (Finset.min'_mem _ hvsupp))
      · intro m₂ _ hne; simp [show amin + m₂ ≠ amin + bmin by omega]
      · intro h; exact False.elim (h (Finset.min'_mem _ hvsupp))
    · intro m₁ hm₁ hne
      rw [Finsupp.sum]
      refine Finset.sum_eq_zero fun m₂ hm₂ => ?_
      have := Finset.min'_le _ _ hm₁; have := Finset.min'_le _ _ hm₂
      simp [show m₁ + m₂ ≠ amin + bmin by omega]
    · intro h; exact False.elim (h (Finset.min'_mem _ husupp))
  have hmax0 : amax + bmax = 0 := by
    by_contra hne; apply hmax_nz; rw [huv, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
    simp [Ne.symm hne]
  have hmin0 : amin + bmin = 0 := by
    by_contra hne; apply hmin_nz; rw [huv, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
    simp [Ne.symm hne]
  have hle_a : amin ≤ amax := Finset.min'_le _ _ (Finset.max'_mem _ husupp)
  have hle_b : bmin ≤ bmax := Finset.min'_le _ _ (Finset.max'_mem _ hvsupp)
  have ha_eq : amin = amax := by omega
  have hu_mono : u = LaurentPolynomial.C (u.coeff amax) * LaurentPolynomial.T amax := by
    ext j
    rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single]
    by_cases hj : j = amax
    · subst hj; simp [Finsupp.single_eq_same]
    · simp only [Finsupp.single_apply, Ne.symm hj, ↓reduceIte]
      by_contra hnz
      have hmem : j ∈ u.coeff.support := Finsupp.mem_support_iff.mpr hnz
      have := Finset.min'_le _ _ hmem; have := Finset.le_max' _ _ hmem; omega
  have h1 := congrArg (laurentEvalUnit 1) huv
  rw [map_mul, map_one, hu_mono, map_mul] at h1
  have hC : laurentEvalUnit 1 (LaurentPolynomial.C (u.coeff amax)) = u.coeff amax := by
    simp [laurentEvalUnit]
  have hT : laurentEvalUnit 1 (LaurentPolynomial.T amax) = 1 := by
    simp [laurentEvalUnit, LaurentPolynomial.eval₂_T]
  rw [hC, hT, mul_one] at h1
  have hunit : IsUnit (u.coeff amax) := isUnit_iff_exists_inv.mpr ⟨_, h1⟩
  rcases Int.isUnit_iff.mp hunit with h | h
  · exact ⟨1, amax, Or.inl rfl, by rw [← h]; exact hu_mono⟩
  · exact ⟨-1, amax, Or.inr rfl, by rw [← h]; exact hu_mono⟩

/-- **Lemma 5.4**: Over `ℤ[A, A⁻¹]`, the full twist `Δ²` acts on every Temperley–Lieb cell module
`W_{n, p}` as multiplication by a signed monomial `± A^r`. -/
lemma lemma_5_4_tlCellRep_fullTwist_scalar (hCtr : BraidGroupCenter) {n p : ℕ} (hn : 3 ≤ n) :
    ∃ (sgn : ℤ) (r : ℤ), (sgn = 1 ∨ sgn = -1) ∧
      (tlCellRep laurentTUnit n p (fullTwist n) : Module.End (LaurentPolynomial ℤ) (HalfDiag n p → LaurentPolynomial ℤ)) =
        (LaurentPolynomial.C sgn * LaurentPolynomial.T r) • 1 := by
  by_cases hne : Nonempty (HalfDiag n p)
  · rcases hne with ⟨u_ex⟩
    rcases halfDiag_parity u_ex with ⟨hpn, hpar⟩
    let u₀ := canonHalfDiag n p hpn hpar
    set Λ := LaurentPolynomial ℤ
    set A : Λˣ := laurentTUnit
    set δ : Λ := tlDelta A
    set F : Module.End Λ (HalfDiag n p → Λ) := (tlCellRep A n p (fullTwist n)).val
    set Finv : Module.End Λ (HalfDiag n p → Λ) := (tlCellRep A n p (fullTwist n))⁻¹.val
    -- the full twist is central, so F commutes with every E_i
    have hft_ctr : fullTwist n ∈ Subgroup.center (BraidGroup n) := by
      rw [hCtr n hn]; exact Subgroup.mem_zpowers _
    have hF_comm_E : ∀ i : Fin (n - 1), F * tlE δ i = tlE δ i * F := by
      intro i
      let G : Module.End Λ (HalfDiag n p → Λ) := (tlGenUnit A (p := p) i).val
      have hcomm := Subgroup.mem_center_iff.mp hft_ctr (sigma i)
      have hrep : G * F = F * G := by
        have h := congrArg (fun β => (tlCellRep A n p β).val) hcomm
        simpa only [map_mul, Units.val_mul, tlCellRep_sigma] using h
      -- E_i is a combination of the generator G = A • 1 + A⁻¹ • E_i and the identity
      have hE_eq : tlE δ i = (A : Λ) • (G - (A : Λ) • 1) := by
        change tlE δ i = (A : Λ) • ((A : Λ) • 1 + ((A⁻¹ : Λˣ) : Λ) • tlE δ i - (A : Λ) • 1)
        rw [add_sub_cancel_left, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
      rw [hE_eq]
      simp only [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, one_mul, hrep]
    have hF_comm_word : ∀ W : List (Fin (n - 1)), F * tlEWord δ n p W = tlEWord δ n p W * F := by
      intro W; induction W with
      | nil => simp [tlEWord]
      | cons i ws ih =>
        rw [tlEWord_cons, ← mul_assoc, hF_comm_E i, mul_assoc, ih, ← mul_assoc]
    -- P_E has image in the span of the basis vector u₀ and acts on that vector by δ^j, where j = (n - p)/2.
    let j := (n - p) / 2
    let idx : Fin j → Fin (n - 1) := fun k => ⟨p + 2 * k.val, by omega⟩
    let projW : List (Fin (n - 1)) := (List.finRange j).map idx
    let P_E : Module.End Λ (HalfDiag n p → Λ) := tlEWord δ n p projW
    have hPE_u0 : P_E (hdBasis u₀) = (δ ^ j) • hdBasis u₀ := by
      have haux : ∀ (l : List (Fin j)),
          tlEWord δ n p (l.map idx) (hdBasis (R := Λ) u₀) = (δ ^ l.length) • hdBasis u₀ := by
        intro l; induction l with
        | nil => simp [tlEWord]
        | cons k ks ihk =>
          have hu0_k : u₀.mate ⟨p + 2 * k.val, by omega⟩ = ⟨p + 2 * k.val + 1, by omega⟩ := by
            simp [u₀, canonHalfDiag]
          rw [List.map_cons, tlEWord_cons, Module.End.mul_apply, ihk, map_smul, tlE_basis,
            tlStep_of_mate_eq (idx k) u₀ hu0_k, List.length_cons, pow_succ, mul_smul]
      simpa [P_E, projW, List.length_finRange] using haux (List.finRange j)
    have hPE_range : ∀ (f : HalfDiag n p → Λ) (v : HalfDiag n p), v ≠ u₀ → P_E f v = 0 := by
      intro f v hne
      by_contra hnz
      refine hne (eq_canonHalfDiag_of_arcs hpn hpar v fun k hk => ?_)
      let k' : Fin j := ⟨k, by omega⟩
      have hmem : idx k' ∈ projW := List.mem_map.mpr ⟨k', List.mem_finRange k', rfl⟩
      rcases tlEWord_eq_tlE_mul δ n p (idx k') projW hmem (by
        intro i hi
        rcases List.mem_map.mp hi with ⟨m, _, rfl⟩
        rcases lt_trichotomy m.val k with h | h | h
        · exact Or.inr (Or.inr (by dsimp [idx, k']; omega))
        · exact Or.inl (Fin.ext (by dsimp [idx, k']; omega))
        · exact Or.inr (Or.inl (by dsimp [idx, k']; omega))) with ⟨g, hg⟩
      have hnz' : tlE δ (idx k') (g f) v ≠ 0 := by
        rw [← Module.End.mul_apply, ← hg]; exact hnz
      exact mate_of_tlE_apply_ne_zero δ (idx k') (g f) v hnz'
    -- applying P_E to F e_{u₀} gives δ^j * (F e_{u₀}) v = 0 for v ≠ u₀
    have hδ_ne : δ ≠ 0 := by
      intro h0
      have hc := congrArg (fun q : Λ => q.coeff 2) h0
      have hδeq : δ = -LaurentPolynomial.T 2 - LaurentPolynomial.T (-2) := by
        change -(LaurentPolynomial.T 1 ^ 2) - (LaurentPolynomial.T (-1) ^ 2) = _
        rw [pow_two, pow_two, ← LaurentPolynomial.T_add, ← LaurentPolynomial.T_add]; rfl
      rw [hδeq, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_neg, Finsupp.sub_apply,
        Finsupp.neg_apply, LaurentPolynomial.T_apply, LaurentPolynomial.T_apply] at hc
      norm_num at hc
    set c : Λ := F (hdBasis u₀) u₀
    have hFu0 : F (hdBasis u₀) = c • hdBasis u₀ := by
      funext v
      by_cases hv : v = u₀
      · subst hv; simp [c, hdBasis]
      · simp only [Pi.smul_apply, smul_eq_mul, hdBasis, hv, ↓reduceIte, mul_zero]
        have h1 : (P_E (F (hdBasis u₀))) v = δ ^ j * F (hdBasis u₀) v := by
          have hcomm := congrArg (fun (g : Module.End Λ _) => g (hdBasis u₀) v) (hF_comm_word projW)
          simp only [Module.End.mul_apply] at hcomm
          rw [← hcomm, hPE_u0, map_smul, Pi.smul_apply, smul_eq_mul]
        have h2 : (P_E (F (hdBasis u₀))) v = 0 := hPE_range _ v hv
        rw [h2] at h1
        exact (mul_eq_zero.mp h1.symm).resolve_left (pow_ne_zero j hδ_ne)
    -- every e_u is a word applied to e_{u₀}, so F e_u = c • e_u
    have hF_scalar : F = c • 1 := by
      apply linearMap_ext_hdBasis; intro u
      rcases exists_tlEWord_canon δ hpn hpar u with ⟨W, hW⟩
      rw [← hW]
      have hcomm := congrArg (fun (g : Module.End Λ _) => g (hdBasis u₀)) (hF_comm_word W)
      simp only [Module.End.mul_apply] at hcomm
      rw [hcomm, hFu0, map_smul, hW]
      rfl
    -- c is a unit of Λ, since F * Finv = 1
    have hcd : c * (Finv (hdBasis u₀) u₀) = 1 := by
      have h1 : (F * Finv) (hdBasis u₀) u₀ = 1 := by
        have hFFi : F * Finv = 1 := by
          exact Units.mul_inv _
        rw [hFFi]; simp [hdBasis]
      rw [hF_scalar, smul_mul_assoc, one_mul, LinearMap.smul_apply, Pi.smul_apply, smul_eq_mul] at h1
      exact h1
    rcases laurent_unit_eq_pm_T hcd with ⟨sgn, r, hsgn, hc_eq⟩
    exact ⟨sgn, r, hsgn, by rw [← hc_eq]; exact hF_scalar⟩
  · -- if there is no half-diagram, any two endomorphisms are equal
    refine ⟨1, 0, Or.inl rfl, ?_⟩
    apply linearMap_ext_hdBasis; intro u; exact False.elim (hne ⟨u⟩)

/-- Specialization of Lemma 5.4 to any unit `A : ℂˣ`: if `m` is even and `A^m = 1`, then `Δ^{2m}`
acts as the identity on the Temperley–Lieb cell module `W_{n, p}(ℂ)`. -/
lemma tlCellRep_fullTwist_zpow_eq_one (hCtr : BraidGroupCenter) {n p : ℕ} (hn : 3 ≤ n)
    (A : ℂˣ) {m : ℤ} (hm_even : Even m) (hAm : (A : ℂ) ^ m = 1) :
    tlCellRep A n p ((fullTwist n) ^ m) = 1 := by
  rcases lemma_5_4_tlCellRep_fullTwist_scalar hCtr (p := p) hn with ⟨sgn, r, hsgn, hscal⟩
  let φ : LaurentPolynomial ℤ →+* ℂ := LaurentPolynomial.eval₂ (Int.castRingHom ℂ) A
  have hφ_A : Units.map φ.toMonoidHom laurentTUnit = A := by
    apply Units.ext
    change φ (LaurentPolynomial.T 1) = (A : ℂ)
    simp [φ, LaurentPolynomial.eval₂_T]
  have hFT_C : (tlCellRep A n p (fullTwist n) : Module.End ℂ (HalfDiag n p → ℂ)) =
      ((sgn : ℂ) * (A : ℂ) ^ r) • 1 := by
    apply linearMap_ext_hdBasis; intro u; funext v
    have hm := tlCellRep_map φ laurentTUnit (p := p) (fullTwist n) u v
    rw [hφ_A] at hm
    rw [← hm, hscal]
    simp only [LinearMap.smul_apply, Module.End.one_apply, Pi.smul_apply, smul_eq_mul, map_mul]
    have hφC : φ (LaurentPolynomial.C sgn) = (sgn : ℂ) := by
      simp [φ]
    have hφT : φ (LaurentPolynomial.T r) = (A : ℂ) ^ r := by
      rw [show φ (LaurentPolynomial.T r) = ((A ^ r : ℂˣ) : ℂ) by simp [φ, LaurentPolynomial.eval₂_T]]
      rw [Units.val_zpow_eq_zpow_val]
    rw [hφC, hφT]
    by_cases huv : v = u <;> simp [hdBasis, huv]
  -- (sgn * A^r)^m = 1, since m is even and A^m = 1
  let cU : ℂˣ := Units.mk0 ((sgn : ℂ) * (A : ℂ) ^ r) (by
    apply mul_ne_zero
    · rcases hsgn with rfl | rfl <;> norm_num
    · exact zpow_ne_zero r A.ne_zero)
  have hcm : (cU : ℂ) ^ m = 1 := by
    rcases hm_even with ⟨k, rfl⟩
    have h2 : (cU : ℂ) ^ (k + k) = ((sgn : ℂ) ^ (2 : ℤ)) ^ k * ((A : ℂ) ^ (k + k)) ^ r := by
      dsimp [cU]
      rw [mul_zpow, ← zpow_mul, ← zpow_mul, ← zpow_mul, two_mul, mul_comm (k + k) r]
    have hsgn2 : (sgn : ℂ) ^ (2 : ℤ) = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    rw [h2, hsgn2, hAm, one_zpow, one_zpow, mul_one]
  -- hence the m-th power of the full twist acts as the identity
  let mkU : ℂˣ →* (Module.End ℂ (HalfDiag n p → ℂ))ˣ :=
    { toFun := fun x => ⟨(x : ℂ) • 1, ((x⁻¹ : ℂˣ) : ℂ) • 1,
        by rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul],
        by rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]⟩
      map_one' := by apply Units.ext; simp
      map_mul' := fun x y => by apply Units.ext; simp [smul_smul, mul_comm] }
  have hunit_eq : tlCellRep A n p (fullTwist n) = mkU cU := Units.ext hFT_C
  apply Units.ext
  rw [map_zpow, hunit_eq, ← map_zpow mkU cU m, Units.val_one]
  change ((cU ^ m : ℂˣ) : ℂ) • (1 : Module.End ℂ (HalfDiag n p → ℂ)) = 1
  rw [Units.val_zpow_eq_zpow_val, hcm, one_smul]

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid
