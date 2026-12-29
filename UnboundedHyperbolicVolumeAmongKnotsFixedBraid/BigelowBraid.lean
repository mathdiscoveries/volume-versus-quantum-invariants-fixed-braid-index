/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Data.ZMod.Basic
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.Defs
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.BraidBasics
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.HeckeHomfly
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.TLCell

/-!
# A conjugate of Bigelow's 5-braid and the unreduced Burau kernel for `n ≥ 5`

* Kernel computation that the 122-letter conjugate of Bigelow's 5-braid `ω = [u₁, u₂]` lies in `burauKer 5`.
* Kernel computation in the Temperley–Lieb cell module `W_{n, n - 4}` over `ZMod 11` (`A = 2`) that the
  images of `u₁` and `u₂` in `Bₙ` (`n ≥ 5`) do not commute, and hence that `burauKer n` is not contained
  in the center of `Bₙ`, given `BraidGroupCenter` (`lemma_6_1_burauKer_not_le_center`).
-/

@[expose] public section

noncomputable section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid

open scoped Classical LaurentPolynomial

/-! ## 1. A 122-letter conjugate of Bigelow's 5-braid `ω = [u₁, u₂]` in `ker(Burau₅)` -/

/-- First conjugator `ψ₁` (length 10) in Bigelow's `B₅` Burau-kernel witness. -/
def bigelowPsi1 : BraidWord 5 :=
  [(⟨2, by decide⟩, false), (⟨1, by decide⟩, true), (⟨0, by decide⟩, true), (⟨0, by decide⟩, true),
   (⟨1, by decide⟩, true), (⟨3, by decide⟩, true), (⟨3, by decide⟩, true), (⟨3, by decide⟩, true),
   (⟨2, by decide⟩, true), (⟨1, by decide⟩, true)]

/-- First half of `ψ₂` (length 8). -/
def bigelowPsi2a : BraidWord 5 :=
  [(⟨3, by decide⟩, false), (⟨2, by decide⟩, true), (⟨1, by decide⟩, true), (⟨0, by decide⟩, false),
   (⟨0, by decide⟩, false), (⟨1, by decide⟩, true), (⟨0, by decide⟩, true), (⟨0, by decide⟩, true)]

/-- Second half of `ψ₂` (length 8). -/
def bigelowPsi2b : BraidWord 5 :=
  [(⟨1, by decide⟩, true), (⟨1, by decide⟩, true), (⟨0, by decide⟩, true), (⟨3, by decide⟩, true),
   (⟨3, by decide⟩, true), (⟨3, by decide⟩, true), (⟨3, by decide⟩, true), (⟨3, by decide⟩, true)]

/-- Second conjugator `ψ₂ = ψ₂a ++ ψ₂b` (length 16). -/
def bigelowPsi2 : BraidWord 5 := bigelowPsi2a ++ bigelowPsi2b

/-- Middle 8-letter word `σ₄ σ₃ σ₂ σ₁² σ₂ σ₃ σ₄` of `u₂`. -/
def bigelowMid2 : BraidWord 5 :=
  [(⟨3, by decide⟩, true), (⟨2, by decide⟩, true), (⟨1, by decide⟩, true), (⟨0, by decide⟩, true),
   (⟨0, by decide⟩, true), (⟨1, by decide⟩, true), (⟨2, by decide⟩, true), (⟨3, by decide⟩, true)]

/-- First commutator factor `u₁ = ψ₁⁻¹ σ₄ ψ₁` (length 21). -/
def bigelowU1 : BraidWord 5 := invWord bigelowPsi1 ++ [(⟨3, by decide⟩, true)] ++ bigelowPsi1

/-- Second commutator factor `u₂ = ψ₂⁻¹ (σ₄ σ₃ σ₂ σ₁² σ₂ σ₃ σ₄) ψ₂` (length 40). -/
def bigelowU2 : BraidWord 5 := invWord bigelowPsi2 ++ bigelowMid2 ++ bigelowPsi2

/-- A 122-letter conjugate of Bigelow's word `ω = [u₁, u₂] ∈ ker(Burau₅) \ {1}`. -/
def bigelowOmega : BraidWord 5 := commWord bigelowU1 bigelowU2

/-- Integer polynomial `c₀ + c₁ t + ⋯` as a list of coefficients. -/
private abbrev PolyZ : Type := List ℤ

private def polyTrim : PolyZ → PolyZ
  | [] => []
  | a :: as =>
    match polyTrim as with
    | [] => if a = 0 then [] else [a]
    | b :: bs => a :: b :: bs

private def polyAdd : PolyZ → PolyZ → PolyZ
  | [], q => q
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a + b) :: polyAdd as bs

private def polyNeg (p : PolyZ) : PolyZ := p.map fun c => -c

private def polyToLaurent : PolyZ → LaurentPolynomial ℤ
  | [] => 0
  | a :: as => LaurentPolynomial.C a + LaurentPolynomial.T 1 * polyToLaurent as

private lemma polyToLaurent_trim (p : PolyZ) : polyToLaurent (polyTrim p) = polyToLaurent p := by
  induction p with
  | nil => rfl
  | cons a as ih =>
    simp only [polyTrim]
    cases h : polyTrim as with
    | nil =>
      rw [h] at ih
      simp only [polyToLaurent] at ih ⊢
      rw [← ih, mul_zero, add_zero]
      split_ifs with ha
      · subst ha; simp [polyToLaurent]
      · simp [polyToLaurent]
    | cons b bs =>
      rw [h] at ih
      simp only [polyToLaurent] at ih ⊢
      rw [ih]

private lemma polyToLaurent_add (p q : PolyZ) :
    polyToLaurent (polyAdd p q) = polyToLaurent p + polyToLaurent q := by
  induction p generalizing q with
  | nil => simp [polyAdd, polyToLaurent]
  | cons a as ih =>
    cases q with
    | nil => simp [polyAdd, polyToLaurent]
    | cons b bs =>
      simp only [polyAdd, polyToLaurent, ih, map_add, mul_add]
      ring

private lemma polyToLaurent_neg (p : PolyZ) : polyToLaurent (polyNeg p) = -polyToLaurent p := by
  induction p with
  | nil => simp [polyNeg, polyToLaurent]
  | cons a as ih =>
    simp only [polyNeg, List.map_cons, polyToLaurent, map_neg] at ih ⊢
    rw [ih]; ring

private lemma polyToLaurent_shift (p : PolyZ) :
    polyToLaurent (0 :: p) = LaurentPolynomial.T 1 * polyToLaurent p := by
  simp [polyToLaurent]

/-- Vectors with five entries, for kernel evaluation. -/
private structure Vec5 (α : Type) where
  x0 : α
  x1 : α
  x2 : α
  x3 : α
  x4 : α
  deriving DecidableEq

private def Vec5.get {α : Type} (v : Vec5 α) (i : Fin 5) : α :=
  match i.val with | 0 => v.x0 | 1 => v.x1 | 2 => v.x2 | 3 => v.x3 | _ => v.x4

private def Vec5.map {α β : Type} (f : α → β) (v : Vec5 α) : Vec5 β :=
  ⟨f v.x0, f v.x1, f v.x2, f v.x3, f v.x4⟩

private def Vec5.toLaurent (v : Vec5 PolyZ) : Fin 5 → LaurentPolynomial ℤ :=
  fun c => polyToLaurent (v.get c)

/-- The left entry `(1 - t) a + b` of a row times a positive Burau block. -/
private def rowPosL (a b : PolyZ) : PolyZ := polyAdd (polyAdd a (0 :: polyNeg a)) b

/-- The entry `t a + (t - 1) b` of a row times `t` times a negative Burau block. -/
private def rowNegR (a b : PolyZ) : PolyZ := polyAdd (0 :: a) (polyAdd (0 :: b) (polyNeg b))

/-- Row vector times the Burau matrix of a letter, scaled by `t` for a negative letter. -/
private def burauRowStep (v : Vec5 PolyZ) (step : Fin 4 × Bool) : Vec5 PolyZ :=
  match step.1.val, step.2 with
  | 0, true => ⟨rowPosL v.x0 v.x1, 0 :: v.x0, v.x2, v.x3, v.x4⟩
  | 1, true => ⟨v.x0, rowPosL v.x1 v.x2, 0 :: v.x1, v.x3, v.x4⟩
  | 2, true => ⟨v.x0, v.x1, rowPosL v.x2 v.x3, 0 :: v.x2, v.x4⟩
  | _, true => ⟨v.x0, v.x1, v.x2, rowPosL v.x3 v.x4, 0 :: v.x3⟩
  | 0, false => ⟨v.x1, rowNegR v.x0 v.x1, 0 :: v.x2, 0 :: v.x3, 0 :: v.x4⟩
  | 1, false => ⟨0 :: v.x0, v.x2, rowNegR v.x1 v.x2, 0 :: v.x3, 0 :: v.x4⟩
  | 2, false => ⟨0 :: v.x0, 0 :: v.x1, v.x3, rowNegR v.x2 v.x3, 0 :: v.x4⟩
  | _, false => ⟨0 :: v.x0, 0 :: v.x1, 0 :: v.x2, v.x4, rowNegR v.x3 v.x4⟩

private lemma burauRowStep_toLaurent (v : Vec5 PolyZ) (step : Fin 4 × Bool) :
    (burauRowStep v step).toLaurent =
      (if step.2 then (1 : LaurentPolynomial ℤ) else LaurentPolynomial.T 1) •
        Matrix.vecMul v.toLaurent (burauLetterMat (n := 5) step) := by
  have hT : ∀ x : LaurentPolynomial ℤ,
      LaurentPolynomial.T 1 * (x * LaurentPolynomial.T (-1)) = x := fun x => by
    rw [mul_left_comm, ← LaurentPolynomial.T_add]; simp
  rcases step with ⟨i, b⟩
  funext c
  rw [Pi.smul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_five]
  cases b <;> fin_cases i <;> fin_cases c <;>
    simp [burauRowStep, rowPosL, rowNegR, Vec5.toLaurent, Vec5.get, burauLetterMat,
      polyToLaurent_shift, polyToLaurent_add, polyToLaurent_neg, mul_add, mul_sub, hT] <;>
    ring

/-- Number of negative letters of a braid word. -/
private def negCount {n : ℕ} (w : BraidWord n) : ℕ := (w.filter fun x => !x.2).length

private lemma burauRowWord_toLaurent (w : BraidWord 5) (v : Vec5 PolyZ) :
    (w.foldl burauRowStep v).toLaurent =
      (LaurentPolynomial.T (negCount w : ℤ) : LaurentPolynomial ℤ) • Matrix.vecMul v.toLaurent (burauWordMat w) := by
  induction w generalizing v with
  | nil => simp [negCount, burauWordMat]
  | cons step rest ih =>
    have hw : burauWordMat (step :: rest) = burauLetterMat step * burauWordMat rest := by
      simp [burauWordMat]
    rw [List.foldl_cons, ih, burauRowStep_toLaurent, hw, ← Matrix.vecMul_vecMul]
    simp only [Matrix.smul_vecMul, smul_smul]
    congr 1
    rcases step with ⟨i, b⟩
    cases b
    · have hnc : negCount ((i, false) :: rest) = negCount rest + 1 := by simp [negCount]
      rw [if_neg (by simp), ← LaurentPolynomial.T_add, hnc]
      push_cast
      rfl
    · have hnc : negCount ((i, true) :: rest) = negCount rest := by simp [negCount]
      rw [if_pos rfl, mul_one, hnc]

/-- Standard basis row `e_r`. -/
private def rowUnit (r : Fin 5) : Vec5 PolyZ :=
  ⟨if r.val = 0 then [1] else [], if r.val = 1 then [1] else [], if r.val = 2 then [1] else [],
    if r.val = 3 then [1] else [], if r.val = 4 then [1] else []⟩

private lemma rowUnit_toLaurent (r : Fin 5) : (rowUnit r).toLaurent = Pi.single r 1 := by
  funext c
  fin_cases r <;> fin_cases c <;> simp [rowUnit, Vec5.toLaurent, Vec5.get, polyToLaurent]

private lemma trim_toLaurent (v : Vec5 PolyZ) : (v.map polyTrim).toLaurent = v.toLaurent := by
  funext c
  fin_cases c <;> simp [Vec5.toLaurent, Vec5.map, Vec5.get, polyToLaurent_trim]

/-- Row-by-row criterion for equality of two Burau word matrices. -/
private lemma burauWordMat_eq_of_rows {w₁ w₂ : BraidWord 5} (hneg : negCount w₁ = negCount w₂)
    (h : ∀ r : Fin 5, (w₁.foldl burauRowStep (rowUnit r)).map polyTrim =
      (w₂.foldl burauRowStep (rowUnit r)).map polyTrim) :
    burauWordMat w₁ = burauWordMat w₂ := by
  ext1 r c
  have h1 := congrArg Vec5.toLaurent (h r)
  rw [trim_toLaurent, trim_toLaurent, burauRowWord_toLaurent, burauRowWord_toLaurent, hneg,
    rowUnit_toLaurent] at h1
  have h2 := congrArg
    (fun v => (LaurentPolynomial.T (-(negCount w₂ : ℤ)) : LaurentPolynomial ℤ) • v) h1
  simp only [smul_smul, ← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero,
    one_smul, Matrix.single_one_vecMul] at h2
  exact congrFun h2 c

private lemma burauRows_bigelow : ∀ r : Fin 5,
    ((bigelowU1 ++ bigelowU2).foldl burauRowStep (rowUnit r)).map polyTrim =
      ((bigelowU2 ++ bigelowU1).foldl burauRowStep (rowUnit r)).map polyTrim := by
  decide +kernel

/-- The 122-letter conjugate of Bigelow's 5-braid `ω` lies in the unreduced Burau kernel `burauKer 5`. -/
lemma bigelowOmega_mem_burauKer : braidOf bigelowOmega ∈ burauKer 5 := by
  have hmat : burauWordMat (bigelowU1 ++ bigelowU2) = burauWordMat (bigelowU2 ++ bigelowU1) :=
    burauWordMat_eq_of_rows (by decide) burauRows_bigelow
  have hcomm : burauHom 5 (braidOf bigelowU1) * burauHom 5 (braidOf bigelowU2) =
      burauHom 5 (braidOf bigelowU2) * burauHom 5 (braidOf bigelowU1) := by
    rw [← map_mul, ← map_mul, ← braidOf_append, ← braidOf_append]
    apply Units.ext
    rw [burauHom_braidOf, burauHom_braidOf, hmat]
  change burauHom 5 (braidOf bigelowOmega) = 1
  simp only [bigelowOmega, commWord, braidOf_append, braidOf_invWord, map_mul, map_inv]
  rw [hcomm]
  group

/-- The unreduced Burau matrix of the conjugate `ω` of Bigelow's word is the identity. -/
lemma burauWordMat_bigelowOmega : burauWordMat bigelowOmega = 1 := by
  rw [← burauHom_braidOf, show burauHom 5 (braidOf bigelowOmega) = 1 from bigelowOmega_mem_burauKer,
    Units.val_one]

/-! ## 2. Non-centrality of `embedBraid ω` in `Bₙ` (`n ≥ 5`) via `tlCellRep` over `ZMod 11` -/

/-- The unit `A = 2` (inverse `6`) in `(ZMod 11)ˣ`, with `δ = -2² - 6² = 4 (mod 11)`. -/
def unit2ZMod11 : (ZMod 11)ˣ := ⟨2, 6, by decide, by decide⟩

/-- The 5 half-diagrams in `HalfDiag 5 1`. -/
private def hd5_0 : HalfDiag 5 1 where
  mate x := match x.val with | 0 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | _ => 3
  invol x := by fin_cases x <;> decide
  defects := by decide
  planar a c b := by fin_cases a <;> fin_cases c <;> fin_cases b <;> decide

private def hd5_1 : HalfDiag 5 1 where
  mate x := match x.val with | 0 => 0 | 1 => 4 | 2 => 3 | 3 => 2 | _ => 1
  invol x := by fin_cases x <;> decide
  defects := by decide
  planar a c b := by fin_cases a <;> fin_cases c <;> fin_cases b <;> decide

private def hd5_2 : HalfDiag 5 1 where
  mate x := match x.val with | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 4 | _ => 3
  invol x := by fin_cases x <;> decide
  defects := by decide
  planar a c b := by fin_cases a <;> fin_cases c <;> fin_cases b <;> decide

private def hd5_3 : HalfDiag 5 1 where
  mate x := match x.val with | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | _ => 4
  invol x := by fin_cases x <;> decide
  defects := by decide
  planar a c b := by fin_cases a <;> fin_cases c <;> fin_cases b <;> decide

private def hd5_4 : HalfDiag 5 1 where
  mate x := match x.val with | 0 => 3 | 1 => 2 | 2 => 1 | 3 => 0 | _ => 4
  invol x := by fin_cases x <;> decide
  defects := by decide
  planar a c b := by fin_cases a <;> fin_cases c <;> fin_cases b <;> decide

private def hd5At (k : Fin 5) : HalfDiag 5 1 :=
  match k.val with | 0 => hd5_0 | 1 => hd5_1 | 2 => hd5_2 | 3 => hd5_3 | _ => hd5_4

/-- The strands `5, …, n-1` as an embedding of `Fin (n - 5)`. -/
private def highStrand {n : ℕ} (hn : 5 ≤ n) : Fin (n - 5) ↪ Fin n where
  toFun y := ⟨y.val + 5, by omega⟩
  inj' a b h := Fin.ext (by have := congrArg Fin.val h; simpa using this)

private lemma highStrand_val {n : ℕ} (hn : 5 ≤ n) (y : Fin (n - 5)) :
    (highStrand hn y).val = y.val + 5 := rfl

/-- Extension of `u : HalfDiag 5 1` to `HalfDiag n (n - 4)` (`n ≥ 5`) with the strands `5, …, n-1` as
defects. -/
private def embedHD5 {n : ℕ} (hn : 5 ≤ n) (u : HalfDiag 5 1) : HalfDiag n (n - 4) where
  mate x := if h : x.val < 5 then ⟨(u.mate ⟨x.val, h⟩).val, by omega⟩ else x
  invol x := by
    by_cases h : x.val < 5
    · have h' := (u.mate ⟨x.val, h⟩).isLt
      apply Fin.ext
      simp [h, h', u.invol]
    · simp [h]
  defects := by
    have hsplit : (Finset.univ.filter fun x : Fin n =>
        (if h : x.val < 5 then (⟨(u.mate ⟨x.val, h⟩).val, by omega⟩ : Fin n) else x) = x) =
        ((Finset.univ.filter fun y : Fin 5 => u.mate y = y).map (Fin.castLEEmb hn)) ∪
        ((Finset.univ : Finset (Fin (n - 5))).map (highStrand hn)) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map]
      by_cases h : x.val < 5
      · constructor
        · intro hx
          rw [dif_pos h] at hx
          have hv : (u.mate ⟨x.val, h⟩).val = x.val := congrArg Fin.val hx
          exact Or.inl ⟨⟨x.val, h⟩, Fin.ext hv, Fin.ext rfl⟩
        · rintro (⟨y, hy, rfl⟩ | ⟨y, rfl⟩)
          · rw [dif_pos h]
            have hv : (u.mate y).val = y.val := congrArg Fin.val hy
            exact Fin.ext hv
          · rw [highStrand_val] at h; omega
      · constructor
        · intro _
          exact Or.inr ⟨⟨x.val - 5, by omega⟩, Fin.ext (by rw [highStrand_val]; dsimp only; omega)⟩
        · intro _
          rw [dif_neg h]
    rw [hsplit, Finset.card_union_of_disjoint, Finset.card_map, Finset.card_map, u.defects,
      Finset.card_univ, Fintype.card_fin]
    · omega
    · rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_map] at hx1 hx2
      obtain ⟨y, -, hy⟩ := hx1
      obtain ⟨z, -, hz⟩ := hx2
      have h1 : y.val = x.val := congrArg Fin.val hy
      have h2 : z.val + 5 = x.val := congrArg Fin.val hz
      have h3 := y.isLt
      omega
  planar a c b hac hcb hab := by
    by_cases ha : a.val < 5
    · rw [dif_pos ha] at hab
      have hv := congrArg Fin.val hab
      dsimp only at hv
      have hb : b.val < 5 := by have := (u.mate ⟨a.val, ha⟩).isLt; omega
      have hc : c.val < 5 := by have : c.val < b.val := hcb; omega
      have hpl := u.planar ⟨a.val, ha⟩ ⟨c.val, hc⟩ ⟨b.val, hb⟩ hac hcb (Fin.ext hv)
      rw [dif_pos hc]
      refine ⟨hpl.1, hpl.2.1, fun h => hpl.2.2 (Fin.ext ?_)⟩
      have hv' := congrArg Fin.val h
      exact hv'
    · rw [dif_neg ha] at hab
      exact absurd hab (hac.trans hcb).ne

private lemma embedHD5_mate_val {n : ℕ} (hn : 5 ≤ n) (u : HalfDiag 5 1) (x : Fin n)
    (h : x.val < 5) : ((embedHD5 hn u).mate x).val = (u.mate ⟨x.val, h⟩).val := by
  simp [embedHD5, h]

private lemma embedHD5_mate_of_ge {n : ℕ} (hn : 5 ≤ n) (u : HalfDiag 5 1) (x : Fin n)
    (h : ¬ x.val < 5) : (embedHD5 hn u).mate x = x := by
  simp [embedHD5, h]

private lemma embedHD5_injective {n : ℕ} (hn : 5 ≤ n) : Function.Injective (embedHD5 hn) := by
  intro u v h
  apply HalfDiag.ext
  funext x
  apply Fin.ext
  have hx : x.val < n := by omega
  rw [← embedHD5_mate_val hn u ⟨x.val, hx⟩ x.isLt, ← embedHD5_mate_val hn v ⟨x.val, hx⟩ x.isLt, h]

/-- Action of a letter in `tlCellRep unit2ZMod11 5 1`, in the coordinates `hd5_0, …, hd5_4`. -/
private def tlStep5Mod11 (v : Vec5 (ZMod 11)) (step : Fin 4 × Bool) : Vec5 (ZMod 11) :=
  let c1 : ZMod 11 := if step.2 then 2 else 6
  let c2 : ZMod 11 := if step.2 then 6 else 2
  match step.1.val with
  | 0 => ⟨c1 * v.x0, c1 * v.x1, c1 * v.x2 + c2 * (v.x0 + 4 * v.x2),
          c1 * v.x3 + c2 * (v.x1 + 4 * v.x3 + v.x4), c1 * v.x4⟩
  | 1 => ⟨c1 * v.x0 + c2 * (4 * v.x0 + v.x1 + v.x2), c1 * v.x1, c1 * v.x2, c1 * v.x3,
          c1 * v.x4 + c2 * (v.x3 + 4 * v.x4)⟩
  | 2 => ⟨c1 * v.x0, c1 * v.x1 + c2 * (v.x0 + 4 * v.x1), c1 * v.x2,
          c1 * v.x3 + c2 * (v.x2 + 4 * v.x3 + v.x4), c1 * v.x4⟩
  | _ => ⟨c1 * v.x0 + c2 * (4 * v.x0 + v.x1 + v.x4), c1 * v.x1,
          c1 * v.x2 + c2 * (4 * v.x2 + v.x3), c1 * v.x3, c1 * v.x4⟩

private def tlApplyWord5Mod11 (w : BraidWord 5) (v : Vec5 (ZMod 11)) : Vec5 (ZMod 11) :=
  w.foldr (fun step acc => tlStep5Mod11 acc step) v

private lemma tlApplyWord5Mod11_ne :
    tlApplyWord5Mod11 bigelowU1 (tlApplyWord5Mod11 bigelowU2 ⟨1, 0, 0, 0, 0⟩) ≠
    tlApplyWord5Mod11 bigelowU2 (tlApplyWord5Mod11 bigelowU1 ⟨1, 0, 0, 0, 0⟩) := by
  decide +kernel

private lemma hd5At_injective : Function.Injective hd5At := by decide +kernel

/-- Vector with coordinates `v` on the five extended half-diagrams. -/
private def liftVec5 {n : ℕ} (hn : 5 ≤ n) (v : Vec5 (ZMod 11)) : HalfDiag n (n - 4) → ZMod 11 :=
  ∑ k : Fin 5, (v.get k) • hdBasis (embedHD5 hn (hd5At k))

private lemma liftVec5_apply {n : ℕ} (hn : 5 ≤ n) (v : Vec5 (ZMod 11)) (k : Fin 5) :
    liftVec5 hn v (embedHD5 hn (hd5At k)) = v.get k := by
  unfold liftVec5
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · rw [hdBasis_apply_self, mul_one]
  · intro j _ hne
    rw [hdBasis_apply_ne fun h => hne (hd5At_injective (embedHD5_injective hn h)).symm, mul_zero]
  · intro h; exact absurd (Finset.mem_univ k) h

/-- `tlStep` commutes with the extension `embedHD5`. -/
private lemma tlStep_embedHD5 {n : ℕ} (hn : 5 ≤ n) (g : Fin 4) (u : HalfDiag 5 1) :
    tlStep (⟨g.val, by omega⟩ : Fin (n - 1)) (embedHD5 hn u) =
      (tlStep (n := 5) g u).map fun p => (p.1, embedHD5 hn p.2) := by
  have ha : ((embedHD5 hn u).mate ⟨g.val, by omega⟩).val = (u.mate ⟨g.val, by omega⟩).val :=
    embedHD5_mate_val hn u ⟨g.val, by omega⟩ (by dsimp only; omega)
  have hb : ((embedHD5 hn u).mate ⟨g.val + 1, by omega⟩).val = (u.mate ⟨g.val + 1, by omega⟩).val :=
    embedHD5_mate_val hn u ⟨g.val + 1, by omega⟩ (by dsimp only; omega)
  have hext : ∀ (w : HalfDiag 5 1) (w' : HalfDiag n (n - 4)),
      (∀ x : Fin n, ∀ h : x.val < 5, (w'.mate x).val = (w.mate ⟨x.val, h⟩).val) →
      (∀ x : Fin n, ¬ x.val < 5 → w'.mate x = x) → w' = embedHD5 hn w := by
    intro w w' h1 h2
    apply HalfDiag.ext; funext x
    by_cases hx : x.val < 5
    · exact Fin.ext ((h1 x hx).trans (embedHD5_mate_val hn w x hx).symm)
    · rw [h2 x hx, embedHD5_mate_of_ge hn w x hx]
  have hla := (u.mate ⟨g.val, by omega⟩).isLt
  have hlb := (u.mate ⟨g.val + 1, by omega⟩).isLt
  have hg := g.isLt
  rcases tlStep_cases_mate (n := 5) g u with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨w, hw, h1, h2, hm⟩ |
      ⟨w, hw, h1, h2, h3, hm⟩ | ⟨w, hw, h1, h2, h3, h4, h5, hm⟩ <;>
  rcases tlStep_cases_mate (⟨g.val, by omega⟩ : Fin (n - 1)) (embedHD5 hn u) with
      ⟨k1, k2⟩ | ⟨k1, k2, k3⟩ | ⟨w', hw', k1, k2, km⟩ |
      ⟨w', hw', k1, k2, k3, km⟩ | ⟨w', hw', k1, k2, k3, k4, k5, km⟩ <;>
  simp only [Fin.ext_iff, ne_eq, ha, hb] at h1 h2 k1 k2 <;>
  first
  | (exfalso; omega)
  | (exfalso; simp only [Fin.ext_iff, ne_eq, ha, hb] at h3; omega)
  | (exfalso; simp only [Fin.ext_iff, ne_eq, ha, hb] at k3; omega)
  | (exfalso; simp only [Fin.ext_iff, ne_eq, ha, hb] at h3 k3; omega)
  | (rw [h2, k2]; rfl)
  | (rw [h3, k3]; rfl)
  | (rw [hw, hw', Option.map_some, hext w w' (fun x hx => by
        have hux := embedHD5_mate_val hn u x hx
        rw [km, hm]
        simp only [Fin.ext_iff, ha, hb]
        split_ifs <;> first | rfl | assumption | (simp only [ha, hb, hux]))
      (fun x hx => by
        have hux := congrArg Fin.val (embedHD5_mate_of_ge hn u x hx)
        rw [km]
        apply Fin.ext
        simp only [Fin.ext_iff, ha, hb]
        split_ifs <;> first | omega | exact hux)])

/-- Table for `tlStep` on the five half-diagrams of `HalfDiag 5 1`: whether a loop is closed, and the
index of the image. -/
private def tlTable (g : Fin 4) (k : Fin 5) : Bool × Fin 5 :=
  match g.val, k.val with
  | 0, 0 => (false, 2)
  | 0, 1 => (false, 3)
  | 0, 2 => (true, 2)
  | 0, 3 => (true, 3)
  | 0, _ => (false, 3)
  | 1, 0 => (true, 0)
  | 1, 1 => (false, 0)
  | 1, 2 => (false, 0)
  | 1, 3 => (false, 4)
  | 1, _ => (true, 4)
  | 2, 0 => (false, 1)
  | 2, 1 => (true, 1)
  | 2, 2 => (false, 3)
  | 2, 3 => (true, 3)
  | 2, _ => (false, 3)
  | _, 0 => (true, 0)
  | _, 1 => (false, 0)
  | _, 2 => (true, 2)
  | _, 3 => (false, 2)
  | _, _ => (false, 0)

private lemma tlStep_hd5At : ∀ (g : Fin 4) (k : Fin 5),
    tlStep (n := 5) g (hd5At k) = some ((tlTable g k).1, hd5At (tlTable g k).2) := by
  decide +kernel

/-- Action of the generators `tlE` on the five extended basis vectors. -/
private lemma tlE_embedHD5 {n : ℕ} (hn : 5 ≤ n) (g : Fin 4) (k : Fin 5) :
    tlE (n := n) (p := n - 4) (4 : ZMod 11) ⟨g.val, by omega⟩ (hdBasis (embedHD5 hn (hd5At k))) =
      (if (tlTable g k).1 then (4 : ZMod 11) else 1) •
        hdBasis (embedHD5 hn (hd5At (tlTable g k).2)) := by
  rw [tlE_basis, tlStep_embedHD5 hn g (hd5At k), tlStep_hd5At]
  rcases tlTable g k with ⟨b, j⟩
  cases b
  · exact (one_smul _ _).symm
  · rfl

private lemma tlCellRep_letter {n : ℕ} (hn : 5 ≤ n) (g : Fin 4) (b : Bool) :
    (tlCellRep unit2ZMod11 n (n - 4)
      (if b then sigma ⟨g.val, by omega⟩ else (sigma ⟨g.val, by omega⟩)⁻¹) :
      Module.End (ZMod 11) (HalfDiag n (n - 4) → ZMod 11)) =
      (if b then (2 : ZMod 11) else 6) • (1 : Module.End (ZMod 11) (HalfDiag n (n - 4) → ZMod 11)) +
      (if b then (6 : ZMod 11) else 2) • tlE (4 : ZMod 11) ⟨g.val, by omega⟩ := by
  have hδ : tlDelta unit2ZMod11 = (4 : ZMod 11) := by decide +kernel
  rw [← hδ]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, map_inv, tlCellRep_sigma]
    rfl
  · simp only [↓reduceIte, tlCellRep_sigma]
    rfl

/-- `tlStep5Mod11` computes the action of a letter in `tlCellRep unit2ZMod11 n (n - 4)`. -/
private lemma tlCellRep_embed_step_liftVec5 {n : ℕ} (hn : 5 ≤ n) (step : Fin 4 × Bool)
    (v : Vec5 (ZMod 11)) :
    (tlCellRep unit2ZMod11 n (n - 4)
        (if step.2 then sigma ⟨step.1.val, by omega⟩ else (sigma ⟨step.1.val, by omega⟩)⁻¹) :
      Module.End (ZMod 11) (HalfDiag n (n - 4) → ZMod 11)) (liftVec5 hn v) =
    liftVec5 hn (tlStep5Mod11 v step) := by
  rcases step with ⟨g, b⟩
  rw [tlCellRep_letter hn g b]
  unfold liftVec5
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply, map_sum, map_smul,
    tlE_embedHD5 hn]
  generalize (fun j => hdBasis (embedHD5 hn (hd5At j)) :
    Fin 5 → HalfDiag n (n - 4) → ZMod 11) = e
  fin_cases g <;> cases b <;>
    simp [Fin.sum_univ_five, tlStep5Mod11, Vec5.get, tlTable] <;> module

private lemma tlCellRep_embed_word_liftVec5 {n : ℕ} (hn : 5 ≤ n) (w : BraidWord 5)
    (v : Vec5 (ZMod 11)) :
    (tlCellRep unit2ZMod11 n (n - 4) (embedBraid hn (braidOf w)) :
      Module.End (ZMod 11) (HalfDiag n (n - 4) → ZMod 11)) (liftVec5 hn v) =
    liftVec5 hn (tlApplyWord5Mod11 w v) := by
  induction w with
  | nil =>
    have h1 : embedBraid hn (braidOf ([] : BraidWord 5)) = 1 := map_one _
    rw [h1, map_one]; rfl
  | cons step rest ih =>
    rcases step with ⟨g, b⟩
    have hemb : embedBraid hn (braidOf ((g, b) :: rest)) =
        (if b then sigma ⟨g.val, by omega⟩ else (sigma ⟨g.val, by omega⟩)⁻¹) *
        embedBraid hn (braidOf rest) := by
      rw [braidOf_cons, map_mul]
      congr 1
      cases b <;> simp [embedBraid_sigma]
    rw [hemb, map_mul, Units.val_mul, Module.End.mul_apply, ih]
    exact tlCellRep_embed_step_liftVec5 hn (g, b) _

/-- If the images in `Bₙ` of two 5-braid words commute, so do their actions `tlApplyWord5Mod11`. -/
private lemma tlApplyWord5Mod11_comm {n : ℕ} (hn : 5 ≤ n) (u₁ u₂ : BraidWord 5) (v : Vec5 (ZMod 11))
    (hcomm : embedBraid hn (braidOf u₁) * embedBraid hn (braidOf u₂) =
      embedBraid hn (braidOf u₂) * embedBraid hn (braidOf u₁)) :
    tlApplyWord5Mod11 u₁ (tlApplyWord5Mod11 u₂ v) = tlApplyWord5Mod11 u₂ (tlApplyWord5Mod11 u₁ v) := by
  have hrep := congrArg (fun β => (tlCellRep unit2ZMod11 n (n - 4) β :
      Module.End (ZMod 11) (HalfDiag n (n - 4) → ZMod 11)) (liftVec5 hn v)) hcomm
  simp only [map_mul, Units.val_mul, Module.End.mul_apply, tlCellRep_embed_word_liftVec5] at hrep
  generalize tlApplyWord5Mod11 u₁ (tlApplyWord5Mod11 u₂ v) = x at hrep ⊢
  generalize tlApplyWord5Mod11 u₂ (tlApplyWord5Mod11 u₁ v) = y at hrep ⊢
  have hcomp : ∀ k : Fin 5, x.get k = y.get k := fun k => by
    rw [← liftVec5_apply hn, ← liftVec5_apply hn, hrep]
  rcases x with ⟨x0, x1, x2, x3, x4⟩
  rcases y with ⟨y0, y1, y2, y3, y4⟩
  have h0 : x0 = y0 := hcomp 0
  have h1 : x1 = y1 := hcomp 1
  have h2 : x2 = y2 := hcomp 2
  have h3 : x3 = y3 := hcomp 3
  have h4 : x4 = y4 := hcomp 4
  rw [h0, h1, h2, h3, h4]

/-- The images in `Bₙ` of the two factors of Bigelow's commutator do not commute. -/
private lemma embedBraid_bigelow_not_commute {n : ℕ} (hn : 5 ≤ n) :
    embedBraid hn (braidOf bigelowU1) * embedBraid hn (braidOf bigelowU2) ≠
      embedBraid hn (braidOf bigelowU2) * embedBraid hn (braidOf bigelowU1) := fun hcomm =>
  tlApplyWord5Mod11_ne (tlApplyWord5Mod11_comm hn bigelowU1 bigelowU2 _ hcomm)

private lemma expSumHom_embedBraid {m n : ℕ} (hmn : m ≤ n) (w : BraidWord m) :
    expSumHom n (embedBraid hmn (braidOf w)) = Multiplicative.ofAdd (wordExpSum w) := by
  have h : (expSumHom n).comp (embedBraid hmn) = expSumHom m := by
    apply PresentedGroup.ext
    intro i
    change expSumHom n (embedBraid hmn (sigma i)) = expSumHom m (sigma i)
    rw [embedBraid_sigma, expSumHom_sigma, expSumHom_sigma]
  rw [← expSumHom_braidOf, ← h]; rfl

/-- **The Burau kernel for `n ≥ 5`, to which (6.1) is applied.** Given `BraidGroupCenter`, for every `n ≥ 5` the
unreduced Burau kernel `burauKer n` is not contained in the center `Z(Bₙ)` (witnessed by the image in `Bₙ` of
the 122-letter conjugate of Bigelow's 5-braid `ω`). -/
lemma lemma_6_1_burauKer_not_le_center (hCtr : BraidGroupCenter) {n : ℕ} (hn : 5 ≤ n) :
    ¬ (burauKer n ≤ Subgroup.center (BraidGroup n)) := by
  intro hle
  have hg_ker : embedBraid hn (braidOf bigelowOmega) ∈ burauKer n := by
    change burauHomR laurentTUnit n (embedBraid hn (braidOf bigelowOmega)) = 1
    apply Units.ext
    ext1 r c
    rw [burauHomR_embedBraid laurentTUnit hn (braidOf bigelowOmega) r c,
      show burauHomR laurentTUnit 5 (braidOf bigelowOmega) = 1 from bigelowOmega_mem_burauKer,
      Units.val_one, Units.val_one]
    by_cases hr : r.val < 5 <;> by_cases hc : c.val < 5 <;>
      simp [hr, hc, Matrix.one_apply, Fin.ext_iff] <;> omega
  have hg_ctr := hle hg_ker
  rw [hCtr n (by omega), Subgroup.mem_zpowers_iff] at hg_ctr
  rcases hg_ctr with ⟨k, hk⟩
  have hk0 : k = 0 := by
    have h1 := congrArg (expSumHom n) hk
    rw [expSumHom_embedBraid, bigelowOmega, wordExpSum_commWord, map_zpow, expSumHom_fullTwist,
      ← ofAdd_zsmul] at h1
    have h2 : k * ((n : ℤ) * ((n - 1 : ℕ) : ℤ)) = 0 := Multiplicative.ofAdd.injective h1
    have hnn : (n : ℤ) * ((n - 1 : ℕ) : ℤ) ≠ 0 := by
      have : 0 < n * (n - 1) := Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this.ne'
    exact (mul_eq_zero.mp h2).resolve_right hnn
  rw [hk0, zpow_zero] at hk
  apply embedBraid_bigelow_not_commute hn
  simp only [bigelowOmega, commWord, braidOf_append, braidOf_invWord, map_mul, map_inv] at hk
  exact (mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp hk.symm))

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid
