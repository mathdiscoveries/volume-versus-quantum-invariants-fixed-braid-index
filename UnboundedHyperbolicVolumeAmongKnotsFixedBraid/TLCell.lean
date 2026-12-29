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
public import Mathlib.Tactic.Module
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.Defs
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.BraidBasics
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.HeckeHomfly

/-!
# Temperley–Lieb cell modules and the braid representation

Planar half-diagrams `HalfDiag n p` on `n` points with `p` defects, the operators `tlE` with loop value `δ`
on functions on them over a commutative ring, the Temperley–Lieb relations, and the braid representation
`tlCellRep A n p` for a unit `A`. Over `ℂ`, if `A⁴ ≠ -1`, `A ^ M = 1` and `M` is even, then `tlCellRep` sends
`σᵢ^M` to `1` (`tlCellRep_sigma_pow_eq_one`).
-/

@[expose] public section

noncomputable section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid

open scoped Classical LaurentPolynomial
/-! ## 1. Planar half-diagrams `HalfDiag n p` and Temperley–Lieb generators `tlE` -/

/-- A planar `(n, p)`-half-diagram: an involution `mate` on `Fin n` with `p` fixed points (defects)
and no crossing arcs and no defect enclosed under an arc. -/
@[ext]
structure HalfDiag (n p : ℕ) where
  mate : Fin n → Fin n
  invol : ∀ x, mate (mate x) = x
  defects : (Finset.univ.filter fun x : Fin n => mate x = x).card = p
  planar : ∀ a c b : Fin n, a < c → c < b → mate a = b →
    a < mate c ∧ mate c < b ∧ mate c ≠ c

instance (n p : ℕ) : DecidableEq (HalfDiag n p) := fun u v =>
  decidable_of_iff (u.mate = v.mate) ⟨fun h => HalfDiag.ext h, fun h => congrArg HalfDiag.mate h⟩

def halfDiagEquiv (n p : ℕ) :
    HalfDiag n p ≃ {f : Fin n → Fin n //
      (∀ x, f (f x) = x) ∧
      (Finset.univ.filter fun x : Fin n => f x = x).card = p ∧
      (∀ a c b : Fin n, a < c → c < b → f a = b → a < f c ∧ f c < b ∧ f c ≠ c)} where
  toFun u := ⟨u.mate, u.invol, u.defects, u.planar⟩
  invFun f := ⟨f.1, f.2.1, f.2.2.1, f.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n p : ℕ) : Fintype (HalfDiag n p) :=
  Fintype.ofEquiv _ (halfDiagEquiv n p).symm

/-- Elementary basis vector `e_u` of the cell module `HalfDiag n p → R`. -/
def hdBasis {R : Type*} [CommRing R] {n p : ℕ} (u : HalfDiag n p) : HalfDiag n p → R :=
  fun w => if w = u then 1 else 0

lemma hdBasis_apply_self {R : Type*} [CommRing R] {n p : ℕ} (u : HalfDiag n p) :
    hdBasis (R := R) u u = 1 := if_pos rfl

lemma hdBasis_apply_ne {R : Type*} [CommRing R] {n p : ℕ} {u w : HalfDiag n p} (h : w ≠ u) :
    hdBasis (R := R) u w = 0 := if_neg h

lemma hd_vec_eq_sum_basis {R : Type*} [CommRing R] {n p : ℕ} (v : HalfDiag n p → R) :
    v = ∑ u : HalfDiag n p, v u • hdBasis (R := R) u := by
  funext w
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hdBasis]
  rw [Finset.sum_eq_single w]
  · simp
  · intro u _ hu; simp [Ne.symm hu]
  · intro h; exact False.elim (h (Finset.mem_univ w))

/-- Action of a Temperley–Lieb cup-cap generator `Eᵢ` on a single half-diagram `u`.
Returns `none` if connecting `(i, i+1)` merges two defects, `some (true, u)` if `(i, i+1)` is
already an arc (closed loop weight `δ`), and `some (false, u')` otherwise. -/
def tlStep {n p : ℕ} (i : Fin (n - 1)) (u : HalfDiag n p) : Option (Bool × HalfDiag n p) :=
  let a : Fin n := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
  let b : Fin n := ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
  have hab : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp [a, b] at this; omega
  have hab_lt : a < b := by simp [a, b, Fin.lt_def]
  have hno_between : ∀ c : Fin n, ¬ (a < c ∧ c < b) := fun c ⟨h1, h2⟩ => by
    simp only [a, b, Fin.lt_def] at h1 h2; omega
  if h1 : u.mate a = b then
    some (true, u)
  else if h2 : u.mate a = a ∧ u.mate b = b then
    none
  else if h3 : u.mate a = a then
    -- Case 3: a is defect, b is paired with u.mate b ≠ b, a; automatically b < u.mate b
    have hmb_ne_b : u.mate b ≠ b := fun h => h2 ⟨h3, h⟩
    have hmb_ne_a : u.mate b ≠ a := fun h => h1 (by rw [← h, u.invol])
    have hb_lt_mb : b < u.mate b := by
      by_contra hle
      have hmb_lt_b : u.mate b < b := lt_of_le_of_ne (not_lt.mp hle) hmb_ne_b
      have hmb_lt_a : u.mate b < a := by
        have h1' : (u.mate b).val < i.val + 1 := hmb_lt_b
        have h2' : (u.mate b).val ≠ i.val := fun h => hmb_ne_a (Fin.ext h)
        change (u.mate b).val < i.val
        omega
      have hpl := u.planar (u.mate b) a b hmb_lt_a hab_lt (u.invol b)
      exact hpl.2.2 h3
    let m' : Fin n → Fin n := fun x =>
      if x = a then b else if x = b then a else if x = u.mate b then u.mate b else u.mate x
    have hm'_invol : ∀ x, m' (m' x) = x := fun x => by
      dsimp only [m']
      by_cases hxa : x = a
      · subst hxa; simp [hab.symm]
      · by_cases hxb : x = b
        · subst hxb; simp [hab]
        · by_cases hxmb : x = u.mate b
          · subst hxmb; simp [hmb_ne_a, hmb_ne_b]
          · have hma : u.mate x ≠ a := fun h => hxa (by rw [← u.invol x, h, h3])
            have hmb' : u.mate x ≠ b := fun h => hxmb (by rw [← u.invol x, h])
            have hmmb : u.mate x ≠ u.mate b := fun h => hxb (by rw [← u.invol x, h, u.invol])
            simp [hxa, hxb, hxmb, hma, hmb', hmmb, u.invol]
    have hm'_def : (Finset.univ.filter fun x : Fin n => m' x = x).card = p := by
      have hset : (Finset.univ.filter fun x : Fin n => m' x = x) =
          insert (u.mate b) ((Finset.univ.filter fun x : Fin n => u.mate x = x).erase a) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase, m']
        by_cases hxmb : x = u.mate b
        · subst hxmb; simp [hmb_ne_a, hmb_ne_b]
        · by_cases hxa : x = a
          · subst hxa; simp [hab.symm, hxmb]
          · by_cases hxb : x = b
            · subst hxb; simp [hab, hab.symm, hxmb, hmb_ne_b]
            · simp [hxa, hxb, hxmb]
      rw [hset]
      have hmb_not : u.mate b ∉ (Finset.univ.filter fun x : Fin n => u.mate x = x).erase a := by
        simp [Finset.mem_erase, hmb_ne_a, hmb_ne_b.symm, u.invol]
      have ha_mem : a ∈ Finset.univ.filter fun x : Fin n => u.mate x = x := by
        simp [h3]
      rw [Finset.card_insert_of_notMem hmb_not, Finset.card_erase_of_mem ha_mem, u.defects]
      have hpos : 1 ≤ p := by rw [← u.defects]; exact Finset.card_pos.mpr ⟨a, ha_mem⟩
      omega
    have hm'_planar : ∀ x c y : Fin n, x < c → c < y → m' x = y →
        x < m' c ∧ m' c < y ∧ m' c ≠ c := by
      intro x c y hxc hcy hxy
      have hxne : x ≠ y := (hxc.trans hcy).ne
      have hx_ne_mb : x ≠ u.mate b := by
        intro h; subst h; simp only [m', hmb_ne_a, hmb_ne_b, ↓reduceIte] at hxy; exact hxne hxy
      have hx_ne_a : x ≠ a := by
        intro h; subst h; simp only [m', ↓reduceIte] at hxy; subst hxy; exact hno_between c ⟨hxc, hcy⟩
      have hx_ne_b : x ≠ b := by
        intro h; subst h; simp only [m', hab.symm, ↓reduceIte] at hxy; subst hxy
        exact (hxc.trans hcy).asymm hab_lt
      have hxy_u : u.mate x = y := by simpa [m', hx_ne_a, hx_ne_b, hx_ne_mb] using hxy
      have hy_ne_a : y ≠ a := fun h => hx_ne_a (by rw [← u.invol x, hxy_u, h, h3])
      have hy_ne_b : y ≠ b := fun h => hx_ne_mb (by rw [← u.invol x, hxy_u, h])
      have hy_ne_mb : y ≠ u.mate b := fun h => hx_ne_b (by rw [← u.invol x, hxy_u, h, u.invol])
      have hca : c ≠ a := fun h => by subst h; exact (u.planar x a y hxc hcy hxy_u).2.2 h3
      have hcb : c ≠ b := fun h => by
        subst h
        have hxa_lt : x < a := by
          simp only [Fin.lt_def, a, b] at hxc ⊢
          have : x.val ≠ i.val := fun e => hx_ne_a (Fin.ext e)
          omega
        exact (u.planar x a y hxa_lt (hab_lt.trans hcy) hxy_u).2.2 h3
      have hcmb : c ≠ u.mate b := fun h => by
        subst h
        have hpl := u.planar x (u.mate b) y hxc hcy hxy_u
        rw [u.invol b] at hpl
        have hxa_lt : x < a := by
          simp only [Fin.lt_def, a, b] at hpl ⊢
          have : x.val ≠ i.val := fun e => hx_ne_a (Fin.ext e)
          omega
        exact (u.planar x a y hxa_lt (hab_lt.trans hpl.2.1) hxy_u).2.2 h3
      have hmc : m' c = u.mate c := by simp [m', hca, hcb, hcmb]
      rw [hmc]; exact u.planar x c y hxc hcy hxy_u
    some (false, ⟨m', hm'_invol, hm'_def, hm'_planar⟩)
  else if h4 : u.mate b = b then
    -- Case 4: b is defect, a is paired with u.mate a ≠ a, b; automatically u.mate a < a
    have hma_ne_a : u.mate a ≠ a := h3
    have hma_ne_b : u.mate a ≠ b := h1
    have hma_lt_a : u.mate a < a := by
      by_contra hle
      have ha_lt_ma : a < u.mate a := lt_of_le_of_ne (not_lt.mp hle) hma_ne_a.symm
      have hb_lt_ma : b < u.mate a := by
        have h1' : i.val < (u.mate a).val := ha_lt_ma
        have h2' : (u.mate a).val ≠ i.val + 1 := fun h => hma_ne_b (Fin.ext h)
        change i.val + 1 < (u.mate a).val
        omega
      have hpl := u.planar a b (u.mate a) hab_lt hb_lt_ma rfl
      exact hpl.2.2 h4
    let m' : Fin n → Fin n := fun x =>
      if x = a then b else if x = b then a else if x = u.mate a then u.mate a else u.mate x
    have hm'_invol : ∀ x, m' (m' x) = x := fun x => by
      dsimp only [m']
      by_cases hxa : x = a
      · subst hxa; simp [hab.symm]
      · by_cases hxb : x = b
        · subst hxb; simp [hab]
        · by_cases hxma : x = u.mate a
          · subst hxma; simp [hma_ne_a, hma_ne_b]
          · have hma' : u.mate x ≠ a := fun h => hxma (by rw [← u.invol x, h])
            have hmb' : u.mate x ≠ b := fun h => hxb (by rw [← u.invol x, h, h4])
            have hmma : u.mate x ≠ u.mate a := fun h => hxa (by rw [← u.invol x, h, u.invol])
            simp [hxa, hxb, hxma, hma', hmb', hmma, u.invol]
    have hm'_def : (Finset.univ.filter fun x : Fin n => m' x = x).card = p := by
      have hset : (Finset.univ.filter fun x : Fin n => m' x = x) =
          insert (u.mate a) ((Finset.univ.filter fun x : Fin n => u.mate x = x).erase b) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase, m']
        by_cases hxma : x = u.mate a
        · subst hxma; simp [hma_ne_a, hma_ne_b]
        · by_cases hxa : x = a
          · subst hxa; simp [hab.symm, hxma, hma_ne_a]
          · by_cases hxb : x = b
            · subst hxb; simp [hab, hab.symm, hxma]
            · simp [hxa, hxb, hxma]
      rw [hset]
      have hma_not : u.mate a ∉ (Finset.univ.filter fun x : Fin n => u.mate x = x).erase b := by
        simp [Finset.mem_erase, hma_ne_a.symm, hma_ne_b, u.invol]
      have hb_mem : b ∈ Finset.univ.filter fun x : Fin n => u.mate x = x := by
        simp [h4]
      rw [Finset.card_insert_of_notMem hma_not, Finset.card_erase_of_mem hb_mem, u.defects]
      have hpos : 1 ≤ p := by rw [← u.defects]; exact Finset.card_pos.mpr ⟨b, hb_mem⟩
      omega
    have hm'_planar : ∀ x c y : Fin n, x < c → c < y → m' x = y →
        x < m' c ∧ m' c < y ∧ m' c ≠ c := by
      intro x c y hxc hcy hxy
      have hxne : x ≠ y := (hxc.trans hcy).ne
      have hx_ne_ma : x ≠ u.mate a := by
        intro h; subst h; simp only [m', hma_ne_a, hma_ne_b, ↓reduceIte] at hxy; exact hxne hxy
      have hx_ne_a : x ≠ a := by
        intro h; subst h; simp only [m', ↓reduceIte] at hxy; subst hxy; exact hno_between c ⟨hxc, hcy⟩
      have hx_ne_b : x ≠ b := by
        intro h; subst h; simp only [m', hab.symm, ↓reduceIte] at hxy; subst hxy
        exact (hxc.trans hcy).asymm hab_lt
      have hxy_u : u.mate x = y := by simpa [m', hx_ne_a, hx_ne_b, hx_ne_ma] using hxy
      have hy_ne_b : y ≠ b := fun h => hx_ne_b (by rw [← u.invol x, hxy_u, h, h4])
      have hcb : c ≠ b := fun h => by subst h; exact (u.planar x b y hxc hcy hxy_u).2.2 h4
      have hca : c ≠ a := fun h => by
        subst h
        have hby_lt : b < y := by
          simp only [Fin.lt_def, a, b] at hcy ⊢
          have : y.val ≠ i.val + 1 := fun e => hy_ne_b (Fin.ext e)
          omega
        exact (u.planar x b y (hxc.trans hab_lt) hby_lt hxy_u).2.2 h4
      have hcma : c ≠ u.mate a := fun h => by
        subst h
        have hpl := u.planar x (u.mate a) y hxc hcy hxy_u
        rw [u.invol a] at hpl
        have hby_lt : b < y := by
          simp only [Fin.lt_def, a, b] at hpl ⊢
          have : y.val ≠ i.val + 1 := fun e => hy_ne_b (Fin.ext e)
          omega
        exact (u.planar x b y (hpl.1.trans hab_lt) hby_lt hxy_u).2.2 h4
      have hmc : m' c = u.mate c := by simp [m', hca, hcb, hcma]
      rw [hmc]; exact u.planar x c y hxc hcy hxy_u
    some (false, ⟨m', hm'_invol, hm'_def, hm'_planar⟩)
  else
    -- Case 5: a, b, u.mate a, u.mate b are four distinct points; reconnect (a, b) and (u.mate a, u.mate b)
    let ma := u.mate a
    let mb := u.mate b
    have hma_ne_a : ma ≠ a := h3
    have hma_ne_b : ma ≠ b := h1
    have hmb_ne_b : mb ≠ b := h4
    have hmb_ne_a : mb ≠ a := fun h => h1 (by dsimp [ma, mb] at h ⊢; rw [← h, u.invol])
    have hma_ne_mb : ma ≠ mb := fun h => hab (by dsimp [ma, mb] at h; rw [← u.invol a, h, u.invol])
    let m' : Fin n → Fin n := fun x =>
      if x = a then b else if x = b then a
      else if x = ma then mb else if x = mb then ma else u.mate x
    have hm'_invol : ∀ x, m' (m' x) = x := fun x => by
      dsimp only [m']
      by_cases hxa : x = a
      · subst hxa; simp [hab.symm]
      · by_cases hxb : x = b
        · subst hxb; simp [hab]
        · by_cases hxma : x = ma
          · subst hxma; simp [hma_ne_a, hma_ne_b, hmb_ne_a, hmb_ne_b, hma_ne_mb.symm]
          · by_cases hxmb : x = mb
            · subst hxmb; simp [hma_ne_a, hma_ne_b, hmb_ne_a, hmb_ne_b, hma_ne_mb, hma_ne_mb.symm]
            · have h1' : u.mate x ≠ a := fun h => hxma (by rw [← u.invol x, h])
              have h2' : u.mate x ≠ b := fun h => hxmb (by rw [← u.invol x, h])
              have h3' : u.mate x ≠ ma := fun h => hxa (by rw [← u.invol x, h, u.invol])
              have h4' : u.mate x ≠ mb := fun h => hxb (by rw [← u.invol x, h, u.invol])
              simp [hxa, hxb, hxma, hxmb, h1', h2', h3', h4', u.invol]
    have hm'_def : (Finset.univ.filter fun x : Fin n => m' x = x).card = p := by
      have hset : (Finset.univ.filter fun x : Fin n => m' x = x) =
          Finset.univ.filter fun x : Fin n => u.mate x = x := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, m']
        by_cases hxa : x = a
        · subst hxa; simp [hab.symm, h3]
        · by_cases hxb : x = b
          · subst hxb; simp [hab, hab.symm, h4]
          · by_cases hxma : x = ma
            · subst hxma
              have hmma : u.mate ma ≠ ma := fun h => hma_ne_a (by rw [← u.invol a]; exact h.symm)
              simp [hma_ne_a, hma_ne_b, hma_ne_mb.symm, hmma]
            · by_cases hxmb : x = mb
              · subst hxmb
                have hmmb : u.mate mb ≠ mb := fun h => hmb_ne_b (by rw [← u.invol b]; exact h.symm)
                simp [hmb_ne_a, hmb_ne_b, hma_ne_mb, hma_ne_mb.symm, hmmb]
              · simp [hxa, hxb, hxma, hxmb]
      rw [hset, u.defects]
    have hm'_planar : ∀ x c y : Fin n, x < c → c < y → m' x = y →
        x < m' c ∧ m' c < y ∧ m' c ≠ c := by
      intro x c y hxc hcy hxy
      have hxy_lt : x < y := hxc.trans hcy
      -- u.mate cannot cross a and b without being nested
      have hnot_cross : ¬ (mb < a ∧ b < ma) := by
        rintro ⟨hmb_a, hb_ma⟩
        have hpl := u.planar a b ma hab_lt hb_ma rfl
        exact hmb_a.asymm hpl.1
      have hxa_ne : x ≠ a := by
        intro h; subst h; simp only [m', ↓reduceIte] at hxy; subst hxy; exact hno_between c ⟨hxc, hcy⟩
      have hxb_ne : x ≠ b := by
        intro h; subst h; simp only [m', hab.symm, ↓reduceIte] at hxy; subst hxy; exact hxy_lt.asymm hab_lt
      by_cases hxma : x = ma
      · -- Arc (ma, mb) with ma < mb
        subst hxma
        have hymb : y = mb := by simpa [m', hma_ne_a, hma_ne_b] using hxy.symm
        subst hymb
        by_cases hca : c = a
        · subst hca
          have hby : b < mb := by
            simp only [Fin.lt_def, a, b] at hcy ⊢
            have : mb.val ≠ i.val + 1 := fun e => hmb_ne_b (Fin.ext e)
            omega
          simp only [m', ↓reduceIte]
          exact ⟨hxc.trans hab_lt, hby, hab.symm⟩
        · by_cases hcb : c = b
          · subst hcb
            have hxa' : ma < a := by
              simp only [Fin.lt_def, a, b] at hxc ⊢
              have : ma.val ≠ i.val := fun e => hma_ne_a (Fin.ext e)
              omega
            simp only [m', hab.symm, ↓reduceIte]
            exact ⟨hxa', hab_lt.trans hcy, hab⟩
          · have hcma : c ≠ ma := hxc.ne'
            have hcmb : c ≠ mb := hcy.ne
            have hmc : m' c = u.mate c := by simp [m', hca, hcb, hcma, hcmb]
            rw [hmc]
            -- Planarity forces ma < a < b < mb.
            have hma_lt_a : ma < a := by
              by_contra hge
              have ha_lt_ma : a < ma := lt_of_le_of_ne (not_lt.mp hge) hma_ne_a.symm
              have hb_lt_ma : b < ma := by
                simp only [Fin.lt_def, a, b] at ha_lt_ma ⊢
                have : ma.val ≠ i.val + 1 := fun e => hma_ne_b (Fin.ext e)
                omega
              have hpl := u.planar b ma mb hb_lt_ma hxy_lt rfl
              rw [u.invol a] at hpl
              exact hab_lt.asymm hpl.1
            have hb_lt_mb : b < mb := by
              by_contra hge
              have hmb_lt_b : mb < b := lt_of_le_of_ne (not_lt.mp hge) hmb_ne_b
              have hmb_lt_a : mb < a := by
                simp only [Fin.lt_def, a, b] at hmb_lt_b ⊢
                have : mb.val ≠ i.val := fun e => hmb_ne_a (Fin.ext e)
                omega
              have hpl := u.planar ma mb a hxy_lt hmb_lt_a (u.invol a)
              rw [u.invol b] at hpl
              exact hab_lt.asymm hpl.2.1
            by_cases hc_lt_a : c < a
            · have hpl := u.planar ma c a hxc hc_lt_a (u.invol a)
              exact ⟨hpl.1, hpl.2.1.trans (hab_lt.trans hb_lt_mb), hpl.2.2⟩
            · have hb_lt_c : b < c := by
                simp only [Fin.lt_def, a, b] at hc_lt_a ⊢
                have : c.val ≠ i.val := fun e => hca (Fin.ext e)
                have : c.val ≠ i.val + 1 := fun e => hcb (Fin.ext e)
                omega
              have hpl := u.planar b c mb hb_lt_c hcy rfl
              exact ⟨(hma_lt_a.trans hab_lt).trans hpl.1, hpl.2.1, hpl.2.2⟩
      · by_cases hxmb : x = mb
        · -- Arc (mb, ma) with mb < ma; either mb < ma < a < b or a < b < mb < ma!
          subst hxmb
          have hyma : y = ma := by simpa [m', hmb_ne_a, hmb_ne_b, hma_ne_mb.symm] using hxy.symm
          subst hyma
          have hord : (ma < a) ∨ (b < mb) := by
            by_contra hno; push Not at hno
            have ha_lt_ma : a < ma := lt_of_le_of_ne hno.1 hma_ne_a.symm
            have hb_lt_ma : b < ma := by
              simp only [Fin.lt_def, a, b] at ha_lt_ma ⊢
              have : ma.val ≠ i.val + 1 := fun e => hma_ne_b (Fin.ext e)
              omega
            have hmb_lt_b : mb < b := lt_of_le_of_ne hno.2 hmb_ne_b
            have hmb_lt_a : mb < a := by
              simp only [Fin.lt_def, a, b] at hmb_lt_b ⊢
              have : mb.val ≠ i.val := fun e => hmb_ne_a (Fin.ext e)
              omega
            exact hnot_cross ⟨hmb_lt_a, hb_lt_ma⟩
          rcases hord with hma_lt_a | hb_lt_mb
          · -- mb < c < ma < a < b
            have hca : c ≠ a := (hcy.trans hma_lt_a).ne
            have hcb : c ≠ b := (hcy.trans (hma_lt_a.trans hab_lt)).ne
            have hcma : c ≠ ma := hcy.ne
            have hcmb : c ≠ mb := hxc.ne'
            have hmc : m' c = u.mate c := by simp [m', hca, hcb, hcma, hcmb]
            rw [hmc]
            have hpl := u.planar mb c b hxc (hcy.trans (hma_lt_a.trans hab_lt)) (u.invol b)
            refine ⟨hpl.1, ?_, hpl.2.2⟩
            by_contra hge
            have hne_ma : u.mate c ≠ ma := fun h => hca (by rw [← u.invol c, h, u.invol])
            have hne_a : u.mate c ≠ a := fun h => hcma (by rw [← u.invol c, h])
            have hma_lt_mc : ma < u.mate c := lt_of_le_of_ne (not_lt.mp hge) hne_ma.symm
            have hmc_lt_a : u.mate c < a := by
              have hlt_b := hpl.2.1
              simp only [Fin.lt_def, a, b] at hlt_b ⊢
              have : (u.mate c).val ≠ i.val := fun e => hne_a (Fin.ext e)
              omega
            have hpl2 := u.planar ma (u.mate c) a hma_lt_mc hmc_lt_a (u.invol a)
            rw [u.invol c] at hpl2
            exact hcy.asymm hpl2.1
          · -- a < b < mb < c < ma
            have hca : c ≠ a := (hab_lt.trans (hb_lt_mb.trans hxc)).ne'
            have hcb : c ≠ b := (hb_lt_mb.trans hxc).ne'
            have hcma : c ≠ ma := hcy.ne
            have hcmb : c ≠ mb := hxc.ne'
            have hmc : m' c = u.mate c := by simp [m', hca, hcb, hcma, hcmb]
            rw [hmc]
            have hpl := u.planar a c ma (hab_lt.trans (hb_lt_mb.trans hxc)) hcy rfl
            refine ⟨?_, hpl.2.1, hpl.2.2⟩
            by_contra hge
            have hne_mb : u.mate c ≠ mb := fun h => hcb (by rw [← u.invol c, h, u.invol])
            have hne_b : u.mate c ≠ b := fun h => hcmb (by rw [← u.invol c, h])
            have hmc_lt_mb : u.mate c < mb := lt_of_le_of_ne (not_lt.mp hge) hne_mb
            have hb_lt_mc : b < u.mate c := by
              have ha_lt := hpl.1
              simp only [Fin.lt_def, a, b] at ha_lt ⊢
              have : (u.mate c).val ≠ i.val + 1 := fun e => hne_b (Fin.ext e)
              omega
            have hpl2 := u.planar b (u.mate c) mb hb_lt_mc hmc_lt_mb rfl
            rw [u.invol c] at hpl2
            exact hxc.asymm hpl2.2.1
        · -- Old arc (x, y) with x, y ∉ {a, b, ma, mb}
          have hxy_u : u.mate x = y := by simpa [m', hxa_ne, hxb_ne, hxma, hxmb] using hxy
          have hy_ne_a : y ≠ a := fun h => hxma (by rw [← u.invol x, hxy_u, h])
          have hy_ne_b : y ≠ b := fun h => hxmb (by rw [← u.invol x, hxy_u, h])
          have hy_ne_ma : y ≠ ma := fun h => hxa_ne (by rw [← u.invol x, hxy_u, h, u.invol])
          have hy_ne_mb : y ≠ mb := fun h => hxb_ne (by rw [← u.invol x, hxy_u, h, u.invol])
          by_cases hca : c = a
          · subst hca
            have hby : b < y := by
              simp only [Fin.lt_def, a, b] at hcy ⊢
              have : y.val ≠ i.val + 1 := fun e => hy_ne_b (Fin.ext e)
              omega
            simp only [m', ↓reduceIte]
            exact ⟨hxc.trans hab_lt, hby, hab.symm⟩
          · by_cases hcb : c = b
            · subst hcb
              have hxa' : x < a := by
                simp only [Fin.lt_def, a, b] at hxc ⊢
                have : x.val ≠ i.val := fun e => hxa_ne (Fin.ext e)
                omega
              simp only [m', hab.symm, ↓reduceIte]
              exact ⟨hxa', hab_lt.trans hcy, hab⟩
            · by_cases hcma : c = ma
              · subst hcma
                have hpl1 := u.planar x ma y hxc hcy hxy_u
                rw [u.invol a] at hpl1
                have hby : b < y := by
                  simp only [Fin.lt_def, a, b] at hpl1 ⊢
                  have : y.val ≠ i.val + 1 := fun e => hy_ne_b (Fin.ext e)
                  omega
                have hpl2 := u.planar x b y (hpl1.1.trans hab_lt) hby hxy_u
                simp only [m', hma_ne_a, hma_ne_b, ↓reduceIte]
                exact ⟨hpl2.1, hpl2.2.1, hma_ne_mb.symm⟩
              · by_cases hcmb : c = mb
                · subst hcmb
                  have hpl1 := u.planar x mb y hxc hcy hxy_u
                  rw [u.invol b] at hpl1
                  have hxa' : x < a := by
                    simp only [Fin.lt_def, a, b] at hpl1 ⊢
                    have : x.val ≠ i.val := fun e => hxa_ne (Fin.ext e)
                    omega
                  have hpl2 := u.planar x a y hxa' (hab_lt.trans hpl1.2.1) hxy_u
                  simp only [m', hmb_ne_a, hmb_ne_b, hma_ne_mb.symm, ↓reduceIte]
                  exact ⟨hpl2.1, hpl2.2.1, hma_ne_mb⟩
                · have hmc : m' c = u.mate c := by simp [m', hca, hcb, hcma, hcmb]
                  rw [hmc]; exact u.planar x c y hxc hcy hxy_u
    some (false, ⟨m', hm'_invol, hm'_def, hm'_planar⟩)

/-- Temperley–Lieb generator `Eᵢ` acting on the cell module `W_{n, p}(R) = (HalfDiag n p → R)`. -/
def tlE {R : Type*} [CommRing R] {n p : ℕ} (δ : R) (i : Fin (n - 1)) :
    Module.End R (HalfDiag n p → R) where
  toFun v w := ∑ u : HalfDiag n p,
    match tlStep i u with
    | none => 0
    | some (true, u') => if u' = w then δ * v u else 0
    | some (false, u') => if u' = w then v u else 0
  map_add' v₁ v₂ := by
    funext w; simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => ?_
    cases tlStep i u with
    | none => simp
    | some p' => rcases p' with ⟨b, u'⟩; cases b <;> (dsimp only; split_ifs <;> ring)
  map_smul' r v := by
    funext w; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    cases tlStep i u with
    | none => simp
    | some p' => rcases p' with ⟨b, u'⟩; cases b <;> (dsimp only; split_ifs <;> ring)

lemma tlE_basis {R : Type*} [CommRing R] {n p : ℕ} (δ : R) (i : Fin (n - 1)) (u : HalfDiag n p) :
    tlE δ i (hdBasis (R := R) u) =
      match tlStep i u with
      | none => 0
      | some (true, u') => δ • hdBasis (R := R) u'
      | some (false, u') => hdBasis (R := R) u' := by
  funext w
  change (∑ v : HalfDiag n p, _) = _
  rw [Finset.sum_eq_single u]
  · cases tlStep i u with
    | none => rfl
    | some p' =>
      rcases p' with ⟨b, u'⟩
      cases b <;> (
        simp only [hdBasis, Pi.smul_apply, smul_eq_mul, ↓reduceIte, mul_one]
        by_cases h : u' = w
        · subst h; simp
        · simp [h, Ne.symm h])
  · intro v _ hvu
    cases tlStep i v with
    | none => rfl
    | some p' =>
      rcases p' with ⟨b, u'⟩
      cases b <;> simp [hdBasis, hvu]
  · intro h; exact False.elim (h (Finset.mem_univ u))

lemma linearMap_ext_hdBasis {R : Type*} [CommRing R] {n p : ℕ}
    {f g : Module.End R (HalfDiag n p → R)}
    (h : ∀ u : HalfDiag n p, f (hdBasis u) = g (hdBasis u)) : f = g := by
  refine LinearMap.ext fun v => ?_
  rw [hd_vec_eq_sum_basis v, map_sum, map_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [map_smul, map_smul, h u]

lemma tlStep_mate_ab {n p : ℕ} (i : Fin (n - 1)) (u : HalfDiag n p)
    {b : Bool} {u' : HalfDiag n p} (h : tlStep i u = some (b, u')) :
    u'.mate ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ = ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ := by
  unfold tlStep at h
  dsimp only at h
  by_cases h1 : u.mate ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ = ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
  · rw [dif_pos h1] at h; cases h; exact h1
  · rw [dif_neg h1] at h
    by_cases h2 : u.mate ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ = ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ ∧
        u.mate ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ = ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
    · rw [dif_pos h2] at h; cases h
    · rw [dif_neg h2] at h
      by_cases h3 : u.mate ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ = ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
      · rw [dif_pos h3] at h; cases h; simp
      · rw [dif_neg h3] at h
        by_cases h4 : u.mate ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ = ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
        · rw [dif_pos h4] at h; cases h; simp
        · rw [dif_neg h4] at h; cases h; simp

lemma tlStep_of_mate_eq {n p : ℕ} (i : Fin (n - 1)) (u : HalfDiag n p)
    (h : u.mate ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ = ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩) :
    tlStep i u = some (true, u) := by
  unfold tlStep; dsimp only; rw [dif_pos h]

/-- Temperley–Lieb quadratic relation: `Eᵢ² = δ • Eᵢ`. -/
lemma tlE_sq {R : Type*} [CommRing R] {n p : ℕ} (δ : R) (i : Fin (n - 1)) :
    tlE (n := n) (p := p) δ i * tlE δ i = δ • tlE δ i := by
  apply linearMap_ext_hdBasis; intro u
  simp only [Module.End.mul_apply, LinearMap.smul_apply, tlE_basis]
  cases h : tlStep i u with
  | none => simp
  | some p' =>
    rcases p' with ⟨b, u'⟩
    have hm := tlStep_mate_ab i u h
    have hloop := tlStep_of_mate_eq i u' hm
    cases b <;> simp [map_smul, tlE_basis, hloop, smul_smul]

/-- Helper: characterizing `tlStep i` on a half-diagram by its `mate` function. -/
lemma tlStep_cases_mate {n p : ℕ} (i : Fin (n - 1)) (u : HalfDiag n p) :
    let a : Fin n := ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩
    let b : Fin n := ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
    (u.mate a = b ∧ tlStep i u = some (true, u)) ∨
    (u.mate a = a ∧ u.mate b = b ∧ tlStep i u = none) ∨
    (∃ u' : HalfDiag n p, tlStep i u = some (false, u') ∧
      u.mate a = a ∧ u.mate b ≠ b ∧
      ∀ x, u'.mate x = if x = a then b else if x = b then a else if x = u.mate b then u.mate b else u.mate x) ∨
    (∃ u' : HalfDiag n p, tlStep i u = some (false, u') ∧
      u.mate a ≠ a ∧ u.mate a ≠ b ∧ u.mate b = b ∧
      ∀ x, u'.mate x = if x = a then b else if x = b then a else if x = u.mate a then u.mate a else u.mate x) ∨
    (∃ u' : HalfDiag n p, tlStep i u = some (false, u') ∧
      u.mate a ≠ a ∧ u.mate a ≠ b ∧ u.mate b ≠ b ∧ u.mate b ≠ a ∧ u.mate a ≠ u.mate b ∧
      ∀ x, u'.mate x = if x = a then b else if x = b then a
        else if x = u.mate a then u.mate b else if x = u.mate b then u.mate a else u.mate x) := by
  intro a b
  unfold tlStep; dsimp only
  by_cases h1 : u.mate a = b
  · rw [dif_pos h1]; exact Or.inl ⟨h1, rfl⟩
  · rw [dif_neg h1]
    by_cases h2 : u.mate a = a ∧ u.mate b = b
    · rw [dif_pos h2]; exact Or.inr (Or.inl ⟨h2.1, h2.2, rfl⟩)
    · rw [dif_neg h2]
      by_cases h3 : u.mate a = a
      · rw [dif_pos h3]
        have hmb : u.mate b ≠ b := fun h => h2 ⟨h3, h⟩
        exact Or.inr (Or.inr (Or.inl ⟨_, rfl, h3, hmb, fun _ => rfl⟩))
      · rw [dif_neg h3]
        by_cases h4 : u.mate b = b
        · rw [dif_pos h4]
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, h3, h1, h4, fun _ => rfl⟩)))
        · rw [dif_neg h4]
          have hmb_a : u.mate b ≠ a := fun h => h1 (by rw [← h, u.invol])
          have hab : a ≠ b := fun h => by have := congrArg Fin.val h; dsimp [a, b] at this; omega
          have hma_mb : u.mate a ≠ u.mate b := fun h => hab (by rw [← u.invol a, h, u.invol])
          exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl, h3, h1, h4, hmb_a, hma_mb, fun _ => rfl⟩)))

/-- The arc-reconnection rule of `tlStep`, for a `mate` involution `f` and two points `a ≠ b`: `a` and `b` become
partners. If this frees two other points, they become partners. If it frees only one, that point becomes fixed. -/
def stepMate {α : Type*} (a b : α) (f : α → α) (x : α) : α :=
  if x = a then b else if x = b then a
  else if f x = a then (if f b = b then x else f b)
  else if f x = b then (if f a = a then x else f a)
  else f x

section StepMate

variable {α : Type*} {f : α → α} {a b c d : α}

/-- `stepMate` is symmetric in the two reconnected points. -/
lemma stepMate_swap (hab : a ≠ b) (f : α → α) : stepMate b a f = stepMate a b f := by
  funext x; unfold stepMate; grind

/-- `stepMate` changes nothing when the two points are already partners. -/
lemma stepMate_self (hf : ∀ x, f (f x) = x) (h : f a = b) : stepMate a b f = f := by
  funext x; unfold stepMate; grind

/-- Side conditions for `stepMate_adj`: neither reconnection closes a loop or joins two defects. -/
lemma stepMate_adj_ne (hf : ∀ x, f (f x) = x) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : f a = b) : f b ≠ c ∧ f b ≠ b ∧ stepMate b c f a ≠ b ∧ stepMate b c f b ≠ b := by
  unfold stepMate; grind

/-- Reconnecting at `(b, c)` and then at `(a, b)` restores an involution with the arc `(a, b)`. -/
lemma stepMate_adj (hf : ∀ x, f (f x) = x) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : f a = b) : stepMate a b (stepMate b c f) = f := by
  funext x; unfold stepMate; grind

/-- If two disjoint reconnections never join two defects in one order, they never do in the other. -/
lemma stepMate_comm_ne (hf : ∀ x, f (f x) = x) (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (h1 : ¬ (f a = a ∧ f b = b)) (h2 : ¬ (stepMate a b f c = c ∧ stepMate a b f d = d)) :
    ¬ (f c = c ∧ f d = d) ∧ ¬ (stepMate c d f a = a ∧ stepMate c d f b = b) := by
  unfold stepMate at *; grind

/-- An arc `(c, d)` survives a reconnection at two other points. -/
lemma stepMate_keep (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (h : f c = d) :
    stepMate a b f c = d := by
  unfold stepMate; grind

/-- For disjoint reconnections of two pairs neither of which is initially joined, the second closes a loop in one order iff it does in the other. -/
lemma stepMate_comm_loop (hf : ∀ x, f (f x) = x) (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (h1 : f a ≠ b) (h2 : f c ≠ d) :
    stepMate a b f c = d ↔ stepMate c d f a = b := by
  unfold stepMate; grind

/-- Two disjoint reconnections commute. -/
lemma stepMate_comm (hf : ∀ x, f (f x) = x) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    stepMate c d (stepMate a b f) = stepMate a b (stepMate c d f) := by
  funext x; unfold stepMate; grind (splits := 40)

end StepMate

/-- `Eᵢ e_u = 0` when `i` and `i + 1` are both defects of `u`. -/
lemma tlE_hdBasis_of_defects {R : Type*} [CommRing R] {n p : ℕ} (δ : R) (i : Fin (n - 1))
    (u : HalfDiag n p) {a b : Fin n} (ha : a.val = i.val) (hb : b.val = i.val + 1)
    (h : u.mate a = a ∧ u.mate b = b) : tlE δ i (hdBasis (R := R) u) = 0 := by
  obtain rfl : a = ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ := Fin.ext ha
  obtain rfl : b = ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ := Fin.ext hb
  have hs : tlStep i u = none := by
    have hne : (⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ : Fin n) ≠
        ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ := by simp [Fin.ext_iff]
    unfold tlStep
    dsimp only
    rw [dif_neg (by rw [h.1]; exact hne), dif_pos h]
  rw [tlE_basis, hs]

/-- `Eᵢ e_u` is a multiple of one basis vector, given by `stepMate`, when `i` and `i + 1` are not both
defects of `u`. -/
lemma tlE_hdBasis_of_not_defects {R : Type*} [CommRing R] {n p : ℕ} (δ : R) (i : Fin (n - 1))
    (u : HalfDiag n p) {a b : Fin n} (ha : a.val = i.val) (hb : b.val = i.val + 1)
    (h : ¬ (u.mate a = a ∧ u.mate b = b)) :
    ∃ u' : HalfDiag n p, u'.mate = stepMate a b u.mate ∧
      tlE δ i (hdBasis (R := R) u) = (if u.mate a = b then δ else 1) • hdBasis u' := by
  obtain rfl : a = ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ := Fin.ext ha
  obtain rfl : b = ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ := Fin.ext hb
  have hinv := u.invol
  have hcases := tlStep_cases_mate i u
  dsimp only at hcases
  generalize (⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ : Fin n) = a at *
  generalize (⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ : Fin n) = b at *
  rcases hcases with ⟨h1, hs⟩ | ⟨h1, h2, _⟩ | ⟨u', hs, h1, h2, hm⟩ | ⟨u', hs, h1, h2, h3, hm⟩ |
    ⟨u', hs, h1, h2, h3, h4, h5, hm⟩
  · exact ⟨u, (stepMate_self hinv h1).symm, by rw [tlE_basis, hs, if_pos h1]⟩
  · exact absurd ⟨h1, h2⟩ h
  · refine ⟨u', funext fun x => ?_, ?_⟩
    · rw [hm x]; unfold stepMate; grind
    · rw [tlE_basis, hs, if_neg (by grind), one_smul]
  · refine ⟨u', funext fun x => ?_, ?_⟩
    · rw [hm x]; unfold stepMate; grind
    · rw [tlE_basis, hs, if_neg h2, one_smul]
  · refine ⟨u', funext fun x => ?_, ?_⟩
    · rw [hm x]; unfold stepMate; grind (splits := 30)
    · rw [tlE_basis, hs, if_neg h2, one_smul]

/-- Key helper for `Eᵢ E_{i±1} Eᵢ = Eᵢ`: if `u` already has the arc `(i, i+1)`, then
`Eᵢ (E_j e_u) = e_u` for `|i - j| = 1`. -/
lemma tlE_adj_of_arc {R : Type*} [CommRing R] {n p : ℕ} (δ : R)
    (i j : Fin (n - 1)) (hij : i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (u : HalfDiag n p)
    (hu : u.mate ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ = ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩) :
    tlE δ i (tlE δ j (hdBasis (R := R) u)) = hdBasis u := by
  obtain ⟨a, ha⟩ : ∃ a : Fin n, a = ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin n, b = ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ := ⟨_, rfl⟩
  rw [← ha, ← hb] at hu
  replace ha : a.val = i.val := congrArg Fin.val ha
  replace hb : b.val = i.val + 1 := congrArg Fin.val hb
  have hinv := u.invol
  have hub : u.mate b = a := by rw [← hu, hinv]
  have hab : a ≠ b := fun h => by have := congrArg Fin.val h; omega
  rcases hij with hij | hij
  · obtain ⟨c, hc⟩ : ∃ c : Fin n, c.val = j.val + 1 := ⟨⟨_, Nat.succ_lt_of_lt_pred j.isLt⟩, rfl⟩
    have hac : a ≠ c := fun h => by have := congrArg Fin.val h; omega
    have hbc : b ≠ c := fun h => by have := congrArg Fin.val h; omega
    obtain ⟨h1, h2, h3, h4⟩ := stepMate_adj_ne hinv hab hac hbc hu
    obtain ⟨v, hv, hEv⟩ := tlE_hdBasis_of_not_defects (R := R) δ j u (hb.trans hij) hc fun h => h2 h.1
    obtain ⟨w, hw, hEw⟩ := tlE_hdBasis_of_not_defects (R := R) δ i v ha hb
      fun h => h4 (by rw [← hv]; exact h.2)
    have hwu : w = u := HalfDiag.ext (by rw [hw, hv, stepMate_adj hinv hab hac hbc hu])
    rw [hEv, if_neg h1, one_smul, hEw, if_neg (by rw [hv]; exact h3), one_smul, hwu]
  · obtain ⟨c, hc⟩ : ∃ c : Fin n, c.val = j.val := ⟨⟨_, Nat.lt_of_lt_pred j.isLt⟩, rfl⟩
    have hac : a ≠ c := fun h => by have := congrArg Fin.val h; omega
    have hbc : b ≠ c := fun h => by have := congrArg Fin.val h; omega
    obtain ⟨h1, h2, h3, h4⟩ := stepMate_adj_ne hinv hab.symm hbc hac hub
    obtain ⟨v, hv, hEv⟩ := tlE_hdBasis_of_not_defects (R := R) δ j u hc (ha.trans hij.symm)
      fun h => h2 h.2
    rw [stepMate_swap hac] at hv
    obtain ⟨w, hw, hEw⟩ := tlE_hdBasis_of_not_defects (R := R) δ i v ha hb
      fun h => h4 (by rw [← hv]; exact h.1)
    have hwu : w = u := HalfDiag.ext (by
      rw [hw, hv, stepMate_swap hab.symm, stepMate_adj hinv hab.symm hbc hac hub])
    have h5 : u.mate c ≠ a := fun h => h1 (by rw [← h, hinv])
    have h6 : v.mate a ≠ b := fun h => h3 (by rw [← hv, ← h, v.invol])
    rw [hEv, if_neg h5, one_smul, hEw, if_neg h6, one_smul, hwu]

/-- Temperley–Lieb Jones relation: `Eᵢ E_j Eᵢ = Eᵢ` when `|i - j| = 1`. -/
lemma tlE_braid {R : Type*} [CommRing R] {n p : ℕ} (δ : R)
    (i j : Fin (n - 1)) (hij : i.val + 1 = j.val ∨ j.val + 1 = i.val) :
    tlE (n := n) (p := p) δ i * tlE δ j * tlE δ i = tlE δ i := by
  apply linearMap_ext_hdBasis; intro u
  simp only [Module.End.mul_apply, tlE_basis]
  cases h : tlStep i u with
  | none => simp
  | some p' =>
    rcases p' with ⟨b, u'⟩
    have hm := tlStep_mate_ab i u h
    cases b <;> simp [map_smul, tlE_adj_of_arc δ i j hij u' hm]

/-- Temperley–Lieb distant commutation: `Eᵢ E_j = E_j Eᵢ` when `i + 2 ≤ j`. -/
lemma tlE_comm {R : Type*} [CommRing R] {n p : ℕ} (δ : R)
    (i j : Fin (n - 1)) (hij : i.val + 2 ≤ j.val) :
    tlE (n := n) (p := p) δ i * tlE δ j = tlE δ j * tlE δ i := by
  obtain ⟨a, ha⟩ : ∃ a : Fin n, a.val = i.val := ⟨⟨_, Nat.lt_of_lt_pred i.isLt⟩, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : Fin n, b.val = i.val + 1 := ⟨⟨_, Nat.succ_lt_of_lt_pred i.isLt⟩, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : Fin n, c.val = j.val := ⟨⟨_, Nat.lt_of_lt_pred j.isLt⟩, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : Fin n, d.val = j.val + 1 := ⟨⟨_, Nat.succ_lt_of_lt_pred j.isLt⟩, rfl⟩
  have hab : a ≠ b := fun h => by have := congrArg Fin.val h; omega
  have hcd : c ≠ d := fun h => by have := congrArg Fin.val h; omega
  have hac : a ≠ c := fun h => by have := congrArg Fin.val h; omega
  have had : a ≠ d := fun h => by have := congrArg Fin.val h; omega
  have hbc : b ≠ c := fun h => by have := congrArg Fin.val h; omega
  have hbd : b ≠ d := fun h => by have := congrArg Fin.val h; omega
  apply linearMap_ext_hdBasis
  intro u
  have hinv := u.invol
  simp only [Module.End.mul_apply]
  by_cases hN : ¬ (u.mate a = a ∧ u.mate b = b) ∧
      ¬ (stepMate a b u.mate c = c ∧ stepMate a b u.mate d = d)
  · obtain ⟨h1, h2⟩ := hN
    obtain ⟨h3, h4⟩ := stepMate_comm_ne hinv hab hcd hac had hbc hbd h1 h2
    obtain ⟨v, hv, hEv⟩ := tlE_hdBasis_of_not_defects (R := R) δ i u ha hb h1
    obtain ⟨w, hw, hEw⟩ := tlE_hdBasis_of_not_defects (R := R) δ j u hc hd h3
    obtain ⟨v', hv', hEv'⟩ := tlE_hdBasis_of_not_defects (R := R) δ j v hc hd (by rw [hv]; exact h2)
    obtain ⟨w', hw', hEw'⟩ := tlE_hdBasis_of_not_defects (R := R) δ i w ha hb (by rw [hw]; exact h4)
    have hvw : w' = v' := HalfDiag.ext (by
      rw [hw', hv', hv, hw, stepMate_comm hinv hac had hbc hbd])
    rw [hEv, hEw, map_smul, map_smul, hEv', hEw', hvw, smul_smul, smul_smul, hv, hw]
    congr 1
    by_cases hi : u.mate a = b
    · rw [stepMate_self hinv hi]
      by_cases hj : u.mate c = d
      · rw [stepMate_self hinv hj, mul_comm]
      · have := stepMate_keep hac.symm hbc.symm had.symm hbd.symm hi
        simp [hi, hj, this]
    · by_cases hj : u.mate c = d
      · have := stepMate_keep hac had hbc hbd hj
        rw [stepMate_self hinv hj]
        simp [hi, hj, this]
      · simp only [hi, hj, stepMate_comm_loop hinv hab hcd hac had hbc hbd hi hj]
  · have hN' : ¬ (¬ (u.mate c = c ∧ u.mate d = d) ∧
        ¬ (stepMate c d u.mate a = a ∧ stepMate c d u.mate b = b)) := fun h =>
      hN (stepMate_comm_ne hinv hcd hab hac.symm hbc.symm had.symm hbd.symm h.1 h.2)
    have hL : tlE δ j (tlE δ i (hdBasis (R := R) u)) = 0 := by
      by_cases h1 : u.mate a = a ∧ u.mate b = b
      · rw [tlE_hdBasis_of_defects δ i u ha hb h1, map_zero]
      · obtain ⟨v, hv, hEv⟩ := tlE_hdBasis_of_not_defects (R := R) δ i u ha hb h1
        rw [hEv, map_smul, tlE_hdBasis_of_defects δ j v hc hd
          (by rw [hv]; exact not_not.mp fun h => hN ⟨h1, h⟩), smul_zero]
    have hR : tlE δ i (tlE δ j (hdBasis (R := R) u)) = 0 := by
      by_cases h1 : u.mate c = c ∧ u.mate d = d
      · rw [tlE_hdBasis_of_defects δ j u hc hd h1, map_zero]
      · obtain ⟨v, hv, hEv⟩ := tlE_hdBasis_of_not_defects (R := R) δ j u hc hd h1
        rw [hEv, map_smul, tlE_hdBasis_of_defects δ i v ha hb
          (by rw [hv]; exact not_not.mp fun h => hN' ⟨h1, h⟩), smul_zero]
    rw [hL, hR]

/-! ## 2. Braid group representation `tlCellRep` and root-of-unity kernel -/

/-- Loop parameter `δ(A) = -A² - A⁻²`. -/
def tlDelta {R : Type*} [CommRing R] (A : Rˣ) : R :=
  -((A : R) ^ 2) - ((A⁻¹ : Rˣ) : R) ^ 2

/-- The product of the two sides of `tlGenUnit`, for any endomorphism with `E² = δE`. -/
lemma tl_unit_mul {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (E : Module.End R V) (a ai δ : R) (h : a * ai = 1) (hsq : E * E = δ • E)
    (hδ : δ = -(a ^ 2) - ai ^ 2) :
    (a • (1 : Module.End R V) + ai • E) * (ai • (1 : Module.End R V) + a • E) = 1 := by
  have h1 : (a • (1 : Module.End R V) + ai • E) * (ai • (1 : Module.End R V) + a • E) =
      (a * ai) • (1 : Module.End R V) + (a ^ 2 + ai ^ 2 + (a * ai) * δ) • E := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hsq]
    module
  rw [h1, h, hδ, show a ^ 2 + ai ^ 2 + 1 * (-(a ^ 2) - ai ^ 2) = 0 by ring, zero_smul, add_zero,
    one_smul]

/-- Invertible Temperley–Lieb braid generator `Sᵢ = A · 1 + A⁻¹ · Eᵢ` with inverse `A⁻¹ · 1 + A · Eᵢ`. -/
def tlGenUnit {R : Type*} [CommRing R] (A : Rˣ) {n p : ℕ} (i : Fin (n - 1)) :
    (Module.End R (HalfDiag n p → R))ˣ where
  val := (A : R) • (1 : Module.End R (HalfDiag n p → R)) + ((A⁻¹ : Rˣ) : R) • tlE (tlDelta A) i
  inv := ((A⁻¹ : Rˣ) : R) • (1 : Module.End R (HalfDiag n p → R)) + (A : R) • tlE (tlDelta A) i
  val_inv := tl_unit_mul _ _ _ _ A.mul_inv (tlE_sq (tlDelta A) i) rfl
  inv_val := tl_unit_mul _ _ _ _ A.inv_mul (tlE_sq (tlDelta A) i) (by unfold tlDelta; ring)

/-- Temperley–Lieb cell-module braid representation `Bₙ →* Aut_R(W_{n, p}(R))`. -/
noncomputable def tlCellRep {R : Type*} [CommRing R] (A : Rˣ) (n p : ℕ) :
    BraidGroup n →* (Module.End R (HalfDiag n p → R))ˣ :=
  PresentedGroup.toGroup (f := fun i : Fin (n - 1) => tlGenUnit A (p := p) i) (by
    intro r hr
    rcases hr with ⟨i, j, hij, rfl⟩ | ⟨i, j, hij, rfl⟩
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [mul_inv_eq_one]
      apply Units.ext
      simp only [Units.val_mul, tlGenUnit]
      set E₁ : Module.End R (HalfDiag n p → R) := tlE (tlDelta A) i
      set E₂ : Module.End R (HalfDiag n p → R) := tlE (tlDelta A) j
      set a : R := (A : R)
      set ai : R := ((A⁻¹ : Rˣ) : R)
      set δ : R := tlDelta A
      have haai : a * ai = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      have hsq1 : E₁ * E₁ = δ • E₁ := tlE_sq δ i
      have hsq2 : E₂ * E₂ = δ • E₂ := tlE_sq δ j
      have hbr1 : E₁ * E₂ * E₁ = E₁ := tlE_braid δ i j (Or.inl hij)
      have hbr2 : E₂ * E₁ * E₂ = E₂ := tlE_braid δ j i (Or.inr hij)
      have hcoef : a + ai * δ + ai ^ 3 = 0 := by
        have hδ : δ = -a ^ 2 - ai ^ 2 := rfl
        rw [hδ]; linear_combination -a * haai
      -- Expand (a + ai E₁)(a + ai E₂)(a + ai E₁) and (a + ai E₂)(a + ai E₁)(a + ai E₂)
      have hexp : ∀ X Y : Module.End R (HalfDiag n p → R),
          X * X = δ • X → X * Y * X = X →
          (a • (1 : Module.End R (HalfDiag n p → R)) + ai • X) * (a • 1 + ai • Y) * (a • 1 + ai • X) =
            (a ^ 3) • 1 + (a ^ 2 * ai) • (X + Y) + (a * ai ^ 2) • (X * Y + Y * X) +
              (a * ai ^ 2 * δ + ai ^ 3 + a ^ 2 * ai) • X := fun X Y hX2 hXYX => by
        have hX1 : (a • (1 : Module.End R (HalfDiag n p → R)) + ai • X) * (a • 1 + ai • Y) * (a • 1 + ai • X) =
            (a * a * a) • 1 + (a * a * ai) • X + (a * ai * a) • Y + (a * ai * ai) • (Y * X) +
            (ai * a * a) • X + (ai * a * ai) • (X * X) + (ai * ai * a) • (X * Y) +
            (ai * ai * ai) • (X * Y * X) := by
          simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc]
          module
        rw [hX1, hX2, hXYX]
        simp only [smul_smul, smul_add, add_smul]
        have h1 : a * a * a = a ^ 3 := by ring
        have h2 : a * a * ai = a ^ 2 * ai := by ring
        have h3 : a * ai * a = a ^ 2 * ai := by ring
        have h4 : ai * a * a = a ^ 2 * ai := by ring
        have h5 : a * ai * ai = a * ai ^ 2 := by ring
        have h6 : ai * ai * a = a * ai ^ 2 := by ring
        have h7 : ai * a * ai * δ = a * ai ^ 2 * δ := by ring
        have h8 : ai * ai * ai = ai ^ 3 := by ring
        rw [h1, h2, h3, h4, h5, h6, h7, h8]
        abel
      rw [hexp E₁ E₂ hsq1 hbr1, hexp E₂ E₁ hsq2 hbr2]
      have hz' : a * ai ^ 2 * δ + ai ^ 3 + a ^ 2 * ai = 0 := by
        have hδ : δ = -a ^ 2 - ai ^ 2 := rfl
        rw [hδ]; linear_combination (-a ^ 2 * ai - ai ^ 3) * haai
      rw [hz', zero_smul, zero_smul, add_zero, add_zero, add_comm E₁ E₂, add_comm (E₁ * E₂) (E₂ * E₁)]
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [mul_inv_eq_one]
      apply Units.ext
      simp only [Units.val_mul, tlGenUnit]
      have hc := tlE_comm (R := R) (n := n) (p := p) (tlDelta A) i j hij
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hc]
      module)

@[simp]
lemma tlCellRep_sigma {R : Type*} [CommRing R] (A : Rˣ) {n p : ℕ} (i : Fin (n - 1)) :
    tlCellRep A n p (sigma i) = tlGenUnit A i := by
  simp [tlCellRep, sigma]

/-- Ring homomorphism base-change of `tlCellRep`: mapping `A ↦ f A` commutes with `tlCellRep`. -/
lemma tlCellRep_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A : Rˣ)
    {n p : ℕ} (β : BraidGroup n) (u v : HalfDiag n p) :
    f (((tlCellRep A n p β : Module.End R (HalfDiag n p → R)) (hdBasis u)) v) =
      ((tlCellRep (Units.map f.toMonoidHom A) n p β : Module.End S (HalfDiag n p → S)) (hdBasis u)) v := by
  have hδ : f (tlDelta A) = tlDelta (Units.map f.toMonoidHom A) := by
    simp [tlDelta, map_sub, map_neg, map_pow]
  have hstep : ∀ (opR : Module.End R (HalfDiag n p → R)) (opS : Module.End S (HalfDiag n p → S)),
      (∀ u' v', f (opR (hdBasis u') v') = opS (hdBasis u') v') →
      ∀ (wR : HalfDiag n p → R) (wS : HalfDiag n p → S),
        (∀ x, f (wR x) = wS x) → ∀ v', f (opR wR v') = opS wS v' := by
    intro opR opS hop wR wS hw v'
    rw [hd_vec_eq_sum_basis wR, hd_vec_eq_sum_basis wS, map_sum, map_sum]
    simp only [Finset.sum_apply, map_sum, map_smul, Pi.smul_apply, smul_eq_mul, map_mul]
    refine Finset.sum_congr rfl fun u' _ => by rw [hw u', hop u' v']
  have hE : ∀ (i : Fin (n - 1)) (u' v' : HalfDiag n p),
      f ((tlE (tlDelta A) i (hdBasis u')) v') =
        (tlE (tlDelta (Units.map f.toMonoidHom A)) i (hdBasis u')) v' := by
    intro i u' v'
    rw [tlE_basis, tlE_basis]
    cases tlStep i u' with
    | none => simp
    | some p' =>
      rcases p' with ⟨b, w'⟩
      cases b <;> (simp only [Pi.smul_apply, smul_eq_mul, hdBasis, map_mul, hδ]; split_ifs <;> simp)
  rcases braidOf_surjective n β with ⟨w, rfl⟩
  induction w generalizing u v with
  | nil =>
    simp only [braidOf_nil, map_one, Units.val_one, Module.End.one_apply, hdBasis]
    split_ifs <;> simp
  | cons x xs ih =>
    rcases x with ⟨i, b⟩
    have hgen : ∀ u' v',
        f (((tlCellRep A n p (if b then sigma i else (sigma i)⁻¹) :
            Module.End R (HalfDiag n p → R)) (hdBasis u')) v') =
        ((tlCellRep (Units.map f.toMonoidHom A) n p (if b then sigma i else (sigma i)⁻¹) :
            Module.End S (HalfDiag n p → S)) (hdBasis u')) v' := by
      intro u' v'
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, map_inv, tlCellRep_sigma, Units.val_inv_eq_inv_val]
        change f ((((A⁻¹ : Rˣ) : R) • (1 : Module.End R (HalfDiag n p → R)) +
          (A : R) • tlE (tlDelta A) i : Module.End R (HalfDiag n p → R)) (hdBasis u') v') =
          ((((Units.map f.toMonoidHom A)⁻¹ : Sˣ) : S) • (1 : Module.End S (HalfDiag n p → S)) +
            (Units.map f.toMonoidHom A : S) • tlE (tlDelta (Units.map f.toMonoidHom A)) i :
              Module.End S (HalfDiag n p → S)) (hdBasis u') v'
        simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, map_add, map_mul, hE i u' v']
        have h1 : f ((A⁻¹ : Rˣ) : R) = (((Units.map f.toMonoidHom A)⁻¹ : Sˣ) : S) := rfl
        have h2 : f (A : R) = (Units.map f.toMonoidHom A : S) := rfl
        rw [h1, h2]
        by_cases huv : v' = u' <;> simp [hdBasis, huv]
      · simp only [↓reduceIte, tlCellRep_sigma]
        change f (((A : R) • (1 : Module.End R (HalfDiag n p → R)) +
          ((A⁻¹ : Rˣ) : R) • tlE (tlDelta A) i : Module.End R (HalfDiag n p → R)) (hdBasis u') v') =
          ((Units.map f.toMonoidHom A : S) • (1 : Module.End S (HalfDiag n p → S)) +
            (((Units.map f.toMonoidHom A)⁻¹ : Sˣ) : S) • tlE (tlDelta (Units.map f.toMonoidHom A)) i :
              Module.End S (HalfDiag n p → S)) (hdBasis u') v'
        simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, Pi.add_apply,
          Pi.smul_apply, smul_eq_mul, map_add, map_mul, hE i u' v']
        have h1 : f ((A⁻¹ : Rˣ) : R) = (((Units.map f.toMonoidHom A)⁻¹ : Sˣ) : S) := rfl
        have h2 : f (A : R) = (Units.map f.toMonoidHom A : S) := rfl
        rw [h1, h2]
        by_cases huv : v' = u' <;> simp [hdBasis, huv]
    simp only [braidOf_cons, map_mul, Units.val_mul, Module.End.mul_apply]
    exact hstep _ _ hgen _ _ (fun x' => ih u x') v

/-- Root-of-unity generator-power kernel in `tlCellRep`: for `A : ℂˣ` with `A⁴ ≠ -1`, `A^M = 1`,
and `Even M`, every generator satisfies `tlCellRep A n p (σᵢ^M) = 1`. -/
lemma tlCellRep_sigma_pow_eq_one {n p : ℕ} (A : ℂˣ) {M : ℕ}
    (hA4 : (A : ℂ) ^ 4 ≠ -1) (hAM : (A : ℂ) ^ M = 1) (hMeven : Even M) (i : Fin (n - 1)) :
    tlCellRep A n p ((sigma i) ^ M) = 1 := by
  apply Units.ext
  rw [map_pow, Units.val_pow_eq_pow_val, tlCellRep_sigma, Units.val_one]
  set a : ℂ := (A : ℂ)
  set ai : ℂ := ((A⁻¹ : ℂˣ) : ℂ)
  set E : Module.End ℂ (HalfDiag n p → ℂ) := tlE (tlDelta A) i
  have haai : a * ai = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hsq : E * E = (tlDelta A) • E := tlE_sq (tlDelta A) i
  have hgen : (tlGenUnit A (p := p) i : Module.End ℂ (HalfDiag n p → ℂ)) = a • 1 + ai • E := rfl
  rw [hgen]
  -- By induction on k: (a • 1 + ai • E)^k = a^k • 1 + c_k • E with (a + ai^3) * c_k = ai * (a^k - (-ai^3)^k)
  have hpow : ∀ k : ℕ, ∃ c : ℂ,
      (a • (1 : Module.End ℂ (HalfDiag n p → ℂ)) + ai • E) ^ k = (a ^ k) • 1 + c • E ∧
      (a + ai ^ 3) * c = ai * (a ^ k - (-ai ^ 3) ^ k) := by
    intro k
    induction k with
    | zero => exact ⟨0, by simp, by ring⟩
    | succ k ih =>
      rcases ih with ⟨c, hck, heq⟩
      refine ⟨a ^ k * ai + (a + ai * tlDelta A) * c, ?_, ?_⟩
      · rw [pow_succ, hck]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, one_mul, mul_one, hsq,
          smul_smul, pow_succ]
        rw [add_smul, add_smul, show a * a ^ k = a ^ k * a by ring,
          show ai * a ^ k = a ^ k * ai by ring, show ai * (c * tlDelta A) = ai * tlDelta A * c by ring]
        abel
      · have hδ : a + ai * tlDelta A = -ai ^ 3 := by
          unfold tlDelta; linear_combination -a * haai
        rw [hδ, pow_succ, pow_succ]
        linear_combination (-ai ^ 3) * heq
  rcases hpow M with ⟨c, hM, heq⟩
  have hden : a + ai ^ 3 ≠ 0 := by
    intro h0
    have hmul := congrArg (· * a ^ 3) h0
    have h1 : (a + ai ^ 3) * a ^ 3 = a ^ 4 + 1 := by
      have : (ai * a) ^ 3 = 1 := by rw [mul_comm, haai, one_pow]
      linear_combination this
    rw [h1, zero_mul] at hmul
    exact hA4 (by linear_combination hmul)
  have hneg : (-ai ^ 3) ^ M = 1 := by
    have haiM : ai ^ M = 1 := by
      have h1 : (a * ai) ^ M = 1 := by rw [haai, one_pow]
      rw [mul_pow, hAM, one_mul] at h1
      exact h1
    rcases hMeven with ⟨r, hMr⟩
    rw [Even.neg_pow ⟨r, hMr⟩, ← pow_mul, mul_comm 3 M, pow_mul, haiM, one_pow]
  rw [hAM, hneg, sub_self, mul_zero] at heq
  have hc0 : c = 0 := (mul_eq_zero.mp heq).resolve_left hden
  rw [hM, hAM, hc0, one_smul, zero_smul, add_zero]

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid
