/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.RibbonTwists
public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.TLHecke
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# The ribbon invariant of a closed braid does not depend on the braid

`rtBraid P w` is the quantum trace of the braid word `w` in a ribbon fusion category, divided by the twist of the object
to the power of the exponent sum. It does not change under the moves of Markov's theorem, so given `MarkovTheorem` it is
an invariant of oriented knots (`rtBraid_eq_of_isotopic`). The written proof quotes this from the literature.
1. The quantum trace is cyclic, and the trace over `Y ⊗ V` is the trace over `Y` of a partial trace over `V`.
2. The partial trace of a crossing is the twist or its inverse. So adding a strand with one crossing multiplies the
   quantum trace by the twist scalar or its inverse, and the exponent sum corrects this.
3. The action of the braid group on tensor powers adds strands at the front, and Markov's theorem adds them at the
   end. A conjugation in the braid group relates the two.
-/

@[expose] public section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid

open CategoryTheory
open scoped CategoryTheory.MonoidalCategory Classical
open CategoryTheory.MonoidalCategory CategoryTheory.BraidedCategory

/-! ## 1. Quantum traces in a braided category with duals and a twist -/

universe v u
section trace
variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

/-- The evaluation of `X` against its dual on the other side, with the twist `θ`. -/
private def pev (θ : ∀ X : C, X ⟶ X) (X X' : C) [ExactPairing X X'] : X ⊗ X' ⟶ 𝟙_ C :=
  θ X ▷ X' ≫ (β_ X X').hom ≫ ε_ X X'

/-- The quantum trace with respect to a chosen dual. -/
private def rtr (θ : ∀ X : C, X ⟶ X) (X X' : C) [ExactPairing X X'] (f : X ⟶ X) : 𝟙_ C ⟶ 𝟙_ C :=
  η_ X X' ≫ f ▷ X' ≫ pev θ X X'

/-- The quantum trace is cyclic and does not depend on the chosen duals. -/
private lemma rtr_comm (θ : ∀ X : C, X ⟶ X) (hθ : ∀ {X Y : C} (f : X ⟶ Y), f ≫ θ Y = θ X ≫ f)
    {X Y X' Y' : C} [p : ExactPairing X X'] [q : ExactPairing Y Y'] (f : X ⟶ Y) (g : Y ⟶ X) :
    rtr θ X X' (f ≫ g) = rtr θ Y Y' (g ≫ f) := by
  letI : HasRightDual X := ⟨X'⟩
  letI : HasRightDual Y := ⟨Y'⟩
  let m : Y' ⟶ X' := fᘁ
  have h1 : η_ Y Y' ≫ Y ◁ m = η_ X X' ≫ f ▷ X' := coevaluation_comp_rightAdjointMate f
  have h2 : m ▷ X ≫ ε_ X X' = Y' ◁ f ≫ ε_ Y Y' := rightAdjointMate_comp_evaluation f
  unfold rtr pev
  calc _ = (η_ X X' ≫ f ▷ X') ≫ g ▷ X' ≫ θ X ▷ X' ≫ (β_ X X').hom ≫ ε_ X X' := by simp
    _ = η_ Y Y' ≫ g ▷ Y' ≫ θ X ▷ Y' ≫ (X ◁ m ≫ (β_ X X').hom) ≫ ε_ X X' := by
        rw [← h1]; simp only [Category.assoc, whisker_exchange_assoc]
    _ = η_ Y Y' ≫ g ▷ Y' ≫ θ X ▷ Y' ≫ (β_ X Y').hom ≫ Y' ◁ f ≫ ε_ Y Y' := by
        rw [braiding_naturality_right]; simp only [Category.assoc, h2]
    _ = η_ Y Y' ≫ g ▷ Y' ≫ (θ X ≫ f) ▷ Y' ≫ (β_ Y Y').hom ≫ ε_ Y Y' := by
        rw [← braiding_naturality_left_assoc]; simp
    _ = _ := by rw [← hθ f]; simp

/-- Sliding a strand `V` past a morphism `e` to the unit. -/
private lemma slide_right {V Y Y' : C} (e : Y ⊗ Y' ⟶ 𝟙_ C) :
    𝟙 (Y ⊗ V ⊗ Y') ⊗≫ Y ◁ (β_ V Y').hom ⊗≫ e ▷ V ⊗≫ 𝟙 V =
      𝟙 _ ⊗≫ (β_ V Y).inv ▷ Y' ⊗≫ V ◁ e ⊗≫ 𝟙 V := by
  calc _ = 𝟙 _ ⊗≫ ((β_ V Y).inv ≫ (β_ V Y).hom) ▷ Y' ⊗≫ Y ◁ (β_ V Y').hom ⊗≫ e ▷ V ⊗≫ 𝟙 V := by
        rw [Iso.inv_hom_id]; monoidal
    _ = 𝟙 _ ⊗≫ (β_ V Y).inv ▷ Y' ⊗≫ ((β_ V (Y ⊗ Y')).hom ≫ e ▷ V) ⊗≫ 𝟙 V := by
        rw [braiding_tensor_right_hom]; monoidal
    _ = _ := by
        rw [← braiding_naturality_right, braiding_tensorUnit_right]; monoidal

/-- Sliding a strand `Y` past a morphism `e` to the unit. -/
private lemma slide_left {Y V V' : C} (e : V ⊗ V' ⟶ 𝟙_ C) :
    𝟙 ((Y ⊗ V) ⊗ V') ⊗≫ (β_ Y V).hom ▷ V' ⊗≫ V ◁ (β_ Y V').hom ⊗≫ e ▷ Y ⊗≫ 𝟙 Y =
      𝟙 _ ⊗≫ Y ◁ e ⊗≫ 𝟙 Y := by
  calc _ = 𝟙 _ ⊗≫ ((β_ Y (V ⊗ V')).hom ≫ e ▷ Y) ⊗≫ 𝟙 Y := by
        rw [braiding_tensor_right_hom]; monoidal
    _ = _ := by
        rw [← braiding_naturality_right, braiding_tensorUnit_right]; monoidal

/-- The evaluation `pev` of a tensor product is nested. -/
private lemma pev_tensor (θ : ∀ X : C, X ⟶ X)
    (hθt : ∀ X Y : C, θ (X ⊗ Y) = (θ X ⊗ₘ θ Y) ≫ (β_ X Y).hom ≫ (β_ Y X).hom)
    (Y V Y' V' : C) [ExactPairing Y Y'] [ExactPairing V V'] :
    pev θ (Y ⊗ V) (V' ⊗ Y') = 𝟙 _ ⊗≫ (Y ◁ pev θ V V') ▷ Y' ⊗≫ pev θ Y Y' := by
  let e : Y ⊗ Y' ⟶ 𝟙_ C := (β_ Y Y').hom ≫ ε_ Y Y'
  let e' : V ⊗ V' ⟶ 𝟙_ C := (β_ V V').hom ≫ ε_ V V'
  calc _ = 𝟙 _ ⊗≫ (θ Y ⊗ₘ θ V) ▷ V' ▷ Y' ⊗≫ ((β_ Y V).hom ▷ V' ≫ (β_ V Y).hom ▷ V' ≫ (β_ (Y ⊗ V) V').hom) ▷ Y' ⊗≫
        V' ◁ (𝟙 (Y ⊗ V ⊗ Y') ⊗≫ Y ◁ (β_ V Y').hom ⊗≫ e ▷ V ⊗≫ 𝟙 V) ⊗≫ ε_ V V' := by
        unfold pev
        rw [hθt, braiding_tensor_right_hom (Y ⊗ V) V' Y', braiding_tensor_left_hom Y V Y', ExactPairing.tensor_evaluation]
        dsimp only [e]
        monoidal
    _ = 𝟙 _ ⊗≫ (θ Y ⊗ₘ θ V) ▷ V' ▷ Y' ⊗≫ ((β_ Y V).hom ▷ V' ≫ (β_ (V ⊗ Y) V').hom ≫
          V' ◁ ((β_ V Y).hom ≫ (β_ V Y).inv)) ▷ Y' ⊗≫ ((V' ⊗ V) ◁ e ≫ ε_ V V' ▷ 𝟙_ C) ⊗≫ 𝟙 _ := by
        rw [slide_right, braiding_naturality_left (β_ V Y).hom V']; monoidal
    _ = 𝟙 _ ⊗≫ (θ Y ⊗ₘ θ V) ▷ V' ▷ Y' ⊗≫
          (𝟙 ((Y ⊗ V) ⊗ V') ⊗≫ (β_ Y V).hom ▷ V' ⊗≫ V ◁ (β_ Y V').hom ⊗≫ e' ▷ Y ⊗≫ 𝟙 Y) ▷ Y' ⊗≫ e := by
        rw [Iso.hom_inv_id, whisker_exchange, braiding_tensor_left_hom V Y V']
        dsimp only [e']
        monoidal
    _ = 𝟙 _ ⊗≫ (Y ◁ θ V) ▷ V' ▷ Y' ⊗≫ (θ Y ▷ (V ⊗ V') ≫ Y ◁ e') ▷ Y' ⊗≫ e := by
        rw [slide_left, tensorHom_def']; monoidal
    _ = _ := by
        rw [← whisker_exchange]; dsimp only [e, e', pev]; monoidal

/-- The partial trace over the last factor. -/
private def ptr (θ : ∀ X : C, X ⟶ X) (Y V V' : C) [ExactPairing V V'] (T : Y ⊗ V ⟶ Y ⊗ V) : Y ⟶ Y :=
  𝟙 _ ⊗≫ Y ◁ η_ V V' ⊗≫ T ▷ V' ⊗≫ Y ◁ pev θ V V' ⊗≫ 𝟙 Y

/-- The quantum trace is the quantum trace of the partial trace. -/
private lemma rtr_whiskerRight_comp (θ : ∀ X : C, X ⟶ X) (Y V Y' V' : C) [ExactPairing Y Y'] [ExactPairing V V']
    (hpev : pev θ (Y ⊗ V) (V' ⊗ Y') = 𝟙 _ ⊗≫ (Y ◁ pev θ V V') ▷ Y' ⊗≫ pev θ Y Y')
    (H : Y ⟶ Y) (T : Y ⊗ V ⟶ Y ⊗ V) :
    rtr θ (Y ⊗ V) (V' ⊗ Y') (H ▷ V ≫ T) = rtr θ Y Y' (H ≫ ptr θ Y V V' T) := by
  unfold rtr
  rw [hpev, ExactPairing.tensor_coevaluation]
  calc _ = 𝟙 _ ⊗≫ η_ Y Y' ⊗≫ (Y ◁ η_ V V' ≫ H ▷ (V ⊗ V')) ▷ Y' ⊗≫ T ▷ V' ▷ Y' ⊗≫ (Y ◁ pev θ V V') ▷ Y' ⊗≫
        pev θ Y Y' := by monoidal
    _ = _ := by rw [whisker_exchange]; unfold ptr; monoidal

private lemma ptr_whiskerLeft (θ : ∀ X : C, X ⟶ X) (Z V V' : C) [ExactPairing V V'] (b : V ⊗ V ⟶ V ⊗ V) :
    ptr θ (Z ⊗ V) V V' ((α_ Z V V).hom ≫ Z ◁ b ≫ (α_ Z V V).inv) = Z ◁ ptr θ V V V' b := by
  unfold ptr; monoidal

/-- The partial trace of the positive crossing is the twist. -/
private lemma ptr_braiding (θ : ∀ X : C, X ⟶ X) (V V' : C) [ExactPairing V V'] :
    ptr θ V V V' (β_ V V).hom = θ V := by
  unfold ptr pev
  calc _ = 𝟙 _ ⊗≫ V ◁ η_ V V' ⊗≫ ((β_ V V).hom ≫ V ◁ θ V) ▷ V' ⊗≫ V ◁ (β_ V V').hom ⊗≫ V ◁ ε_ V V' ⊗≫ 𝟙 V := by
        monoidal
    _ = 𝟙 _ ⊗≫ (V ◁ η_ V V' ≫ θ V ▷ (V ⊗ V')) ⊗≫ (β_ V V).hom ▷ V' ⊗≫ V ◁ (β_ V V').hom ⊗≫ V ◁ ε_ V V' ⊗≫ 𝟙 V := by
        rw [← braiding_naturality_left]; monoidal
    _ = θ V ⊗≫ (V ◁ η_ V V' ≫ (β_ V (V ⊗ V')).hom) ⊗≫ V ◁ ε_ V V' ⊗≫ 𝟙 V := by
        rw [whisker_exchange, braiding_tensor_right_hom]; monoidal
    _ = θ V ⊗≫ (η_ V V' ▷ V ⊗≫ V ◁ ε_ V V') ⊗≫ 𝟙 V := by
        rw [braiding_naturality_right, braiding_tensorUnit_right]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- The partial trace of the negative crossing is inverse to the twist. -/
private lemma ptr_braiding_inv (θ : ∀ X : C, X ⟶ X) (hθ : ∀ {X Y : C} (f : X ⟶ Y), f ≫ θ Y = θ X ≫ f)
    (hθ1 : θ (𝟙_ C) = 𝟙 _) (hθt : ∀ X Y : C, θ (X ⊗ Y) = (θ X ⊗ₘ θ Y) ≫ (β_ X Y).hom ≫ (β_ Y X).hom)
    (V V' : C) [ExactPairing V V'] (hdual : η_ V V' ≫ θ V ▷ V' = η_ V V' ≫ V ◁ θ V') :
    θ V ≫ ptr θ V V V' (β_ V V).inv = 𝟙 V := by
  -- the twist of the dual is the mate of the twist
  have hmate : θ V' ▷ V ≫ ε_ V V' = V' ◁ θ V ≫ ε_ V V' := by
    letI : HasRightDual V := ⟨V'⟩
    have h1 : η_ V V' ≫ V ◁ (θ V)ᘁ = η_ V V' ≫ V ◁ θ V' := (coevaluation_comp_rightAdjointMate (θ V)).trans hdual
    have h2 := congrArg (tensorLeftHomEquiv _ V V' _).symm h1
    rw [tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft, tensorLeftHomEquiv_symm_coevaluation_comp_whiskerLeft,
      cancel_epi] at h2
    rw [← h2]; exact rightAdjointMate_comp_evaluation (θ V)
  have hev : (β_ V' V).inv ≫ ε_ V V' = θ V ▷ V' ≫ pev θ V V' := by
    have h1 : ε_ V V' = (θ V' ⊗ₘ θ V) ≫ (β_ V' V).hom ≫ (β_ V V').hom ≫ ε_ V V' := by
      have := hθ (ε_ V V')
      rw [hθ1, Category.comp_id, hθt] at this
      simpa only [Category.assoc] using this
    rw [Iso.inv_comp_eq]
    refine h1.trans ?_
    unfold pev
    rw [tensorHom_def', Category.assoc, braiding_naturality_left_assoc, braiding_naturality_right_assoc V, hmate,
      ← braiding_naturality_left_assoc, braiding_naturality_right_assoc]
  unfold ptr
  calc _ = 𝟙 _ ⊗≫ (θ V ▷ 𝟙_ C ≫ V ◁ η_ V V') ⊗≫ (β_ V V).inv ▷ V' ⊗≫ V ◁ pev θ V V' ⊗≫ 𝟙 V := by monoidal
    _ = 𝟙 _ ⊗≫ V ◁ η_ V V' ⊗≫ (θ V ▷ V ≫ (β_ V V).inv) ▷ V' ⊗≫ V ◁ pev θ V V' ⊗≫ 𝟙 V := by
        rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ V ◁ η_ V V' ⊗≫ (β_ V V).inv ▷ V' ⊗≫ V ◁ (θ V ▷ V' ≫ pev θ V V') ⊗≫ 𝟙 V := by
        rw [braiding_inv_naturality_left]; monoidal
    _ = 𝟙 _ ⊗≫ (V ◁ η_ V V' ≫ (β_ (V ⊗ V') V).inv) ⊗≫ V ◁ ε_ V V' ⊗≫ 𝟙 V := by
        rw [← hev, braiding_tensor_left_inv]; monoidal
    _ = 𝟙 _ ⊗≫ (η_ V V' ▷ V ⊗≫ V ◁ ε_ V V') ⊗≫ 𝟙 V := by
        rw [braiding_inv_naturality_right, braiding_inv_tensorUnit_left]; monoidal
    _ = _ := by rw [ExactPairing.evaluation_coevaluation'']; monoidal

/-- The conjugation that moves the first strand to the end. -/
private lemma stab_conj {V Z : C} (F : V ⊗ Z ⟶ V ⊗ Z) (b : V ⊗ V ⟶ V ⊗ V) (hb : b ≫ (β_ V V).hom = (β_ V V).hom ≫ b) :
    (V ◁ F ≫ (α_ V V Z).inv ≫ b ▷ Z ≫ (α_ V V Z).hom) ≫ (β_ V (V ⊗ Z)).hom ≫ (β_ V Z).hom ▷ V =
      ((β_ V (V ⊗ Z)).hom ≫ (β_ V Z).hom ▷ V) ≫ ((β_ V Z).inv ≫ F ≫ (β_ V Z).hom) ▷ V ≫
        (α_ Z V V).hom ≫ Z ◁ b ≫ (α_ Z V V).inv := by
  have hΦ : (β_ V (V ⊗ Z)).hom ≫ (β_ V Z).hom ▷ V =
      (α_ V V Z).inv ≫ (β_ V V).hom ▷ Z ≫ (β_ (V ⊗ V) Z).hom ≫ (α_ Z V V).inv := by
    simp [braiding_tensor_right_hom, braiding_tensor_left_hom]
  have h1 : ((α_ V V Z).inv ≫ b ▷ Z ≫ (α_ V V Z).hom) ≫ (β_ V (V ⊗ Z)).hom ≫ (β_ V Z).hom ▷ V =
      ((β_ V (V ⊗ Z)).hom ≫ (β_ V Z).hom ▷ V) ≫ (α_ Z V V).hom ≫ Z ◁ b ≫ (α_ Z V V).inv := by
    rw [hΦ]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc]
    rw [← comp_whiskerRight_assoc, hb, comp_whiskerRight_assoc, braiding_naturality_left_assoc]
  rw [Category.assoc, h1]
  simp only [Category.assoc]
  rw [braiding_naturality_right_assoc]
  simp only [comp_whiskerRight, Category.assoc, hom_inv_whiskerRight_assoc]

/-- **Stabilization.** Adding a strand with one crossing `b` multiplies by the partial trace `t` of `b`. -/
private lemma rtr_stab (θ : ∀ X : C, X ⟶ X) (hθ : ∀ {X Y : C} (f : X ⟶ Y), f ≫ θ Y = θ X ≫ f)
    (hθt : ∀ X Y : C, θ (X ⊗ Y) = (θ X ⊗ₘ θ Y) ≫ (β_ X Y).hom ≫ (β_ Y X).hom)
    {V Z V' Z' W W' : C} [ExactPairing V V'] [ExactPairing Z Z'] [ExactPairing (V ⊗ V ⊗ Z) W] [ExactPairing (V ⊗ Z) W']
    (F : V ⊗ Z ⟶ V ⊗ Z) (b : V ⊗ V ⟶ V ⊗ V) (hb : b ≫ (β_ V V).hom = (β_ V V).hom ≫ b) :
    rtr θ (V ⊗ V ⊗ Z) W (V ◁ F ≫ (α_ V V Z).inv ≫ b ▷ Z ≫ (α_ V V Z).hom) =
      rtr θ (V ⊗ Z) W' (F ≫ ptr θ V V V' b ▷ Z) := by
  let Φ : V ⊗ V ⊗ Z ≅ (Z ⊗ V) ⊗ V := β_ V (V ⊗ Z) ≪≫ whiskerRightIso (β_ V Z) V
  have hΦ : (V ◁ F ≫ (α_ V V Z).inv ≫ b ▷ Z ≫ (α_ V V Z).hom) ≫ Φ.hom =
      Φ.hom ≫ ((β_ V Z).inv ≫ F ≫ (β_ V Z).hom) ▷ V ≫ (α_ Z V V).hom ≫ Z ◁ b ≫ (α_ Z V V).inv := stab_conj F b hb
  have h1 : V ◁ F ≫ (α_ V V Z).inv ≫ b ▷ Z ≫ (α_ V V Z).hom =
      Φ.hom ≫ (((β_ V Z).inv ≫ F ≫ (β_ V Z).hom) ▷ V ≫ (α_ Z V V).hom ≫ Z ◁ b ≫ (α_ Z V V).inv) ≫ Φ.inv :=
    ((Iso.eq_comp_inv Φ).mpr hΦ).trans (Category.assoc _ _ _)
  rw [h1, rtr_comm θ hθ (X' := W) (Y' := V' ⊗ (V' ⊗ Z')), Category.assoc, Iso.inv_hom_id, Category.comp_id,
    rtr_whiskerRight_comp θ (Z ⊗ V) V (V' ⊗ Z') V' (pev_tensor θ hθt _ _ _ _), ptr_whiskerLeft]
  have h2 : ((β_ V Z).inv ≫ F ≫ (β_ V Z).hom) ≫ Z ◁ ptr θ V V V' b =
      (β_ V Z).inv ≫ (F ≫ ptr θ V V V' b ▷ Z) ≫ (β_ V Z).hom := by
    simp only [Category.assoc, braiding_naturality_left]
  rw [h2, rtr_comm θ hθ (X' := V' ⊗ Z') (Y' := W'), Category.assoc, Iso.hom_inv_id, Category.comp_id]

end trace

/-! ## 2. The quantum trace of a ribbon fusion category -/

section ribbon

attribute [local instance] RibbonFusionCategory.cat RibbonFusionCategory.preadd RibbonFusionCategory.lin
  RibbonFusionCategory.mon RibbonFusionCategory.monPreadd RibbonFusionCategory.monLin RibbonFusionCategory.braided
  RibbonFusionCategory.rigid

variable (D : RibbonFusionCategory)

private lemma rfcQtr_eq_rtr {Y : D.Obj} (f : Y ⟶ Y) : rfcQtr D f = rtr (fun X => (D.twist X).hom) Y Yᘁ f := by
  unfold rfcQtr rtr pev
  simp only [comp_whiskerRight, Category.assoc]

/-- The quantum trace is cyclic. -/
private lemma rfcQtr_comm {Y : D.Obj} (f g : Y ⟶ Y) : rfcQtr D (f ≫ g) = rfcQtr D (g ≫ f) := by
  rw [rfcQtr_eq_rtr, rfcQtr_eq_rtr]
  exact rtr_comm _ (fun f => D.twist_natural f) f g

private lemma rfcQtr_smul {Y : D.Obj} (c : ℂ) (f : Y ⟶ Y) : rfcQtr D (c • f) = c • rfcQtr D f := by
  rw [rfcQtr_eq_rtr, rfcQtr_eq_rtr]
  unfold rtr
  rw [MonoidalLinear.smul_whiskerRight, Linear.smul_comp, Linear.comp_smul]

/-- Adding a strand with one crossing multiplies the quantum trace by the twist scalar or its inverse. -/
private lemma rfcQtr_stab {V Z : D.Obj} {c : ℂ} (hc : c ≠ 0) (hV : (D.twist V).hom = c • 𝟙 V) (F : V ⊗ Z ⟶ V ⊗ Z)
    (ε : Bool) :
    rfcQtr D (V ◁ F ≫ (α_ V V Z).inv ≫ (if ε then (β_ V V).hom else (β_ V V).inv) ▷ Z ≫ (α_ V V Z).hom) =
      (if ε then c else c⁻¹) • rfcQtr D F := by
  have hnat : ∀ {X Y : D.Obj} (f : X ⟶ Y), f ≫ (D.twist Y).hom = (D.twist X).hom ≫ f := fun f => D.twist_natural f
  have hstab := rtr_stab (fun X => (D.twist X).hom) hnat D.twist_tensor (V' := Vᘁ) (Z' := Zᘁ)
    (W := (V ⊗ V ⊗ Z)ᘁ) (W' := (V ⊗ Z)ᘁ) F (if ε then (β_ V V).hom else (β_ V V).inv) (by cases ε <;> simp)
  have hptr : ptr (fun X => (D.twist X).hom) V V Vᘁ (if ε then (β_ V V).hom else (β_ V V).inv) =
      (if ε then c else c⁻¹) • 𝟙 V := by
    cases ε
    · have h := ptr_braiding_inv (fun X => (D.twist X).hom) hnat D.twist_unit D.twist_tensor V Vᘁ (D.twist_dual V)
      simp only [hV, Linear.smul_comp, Category.id_comp] at h
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [← h, smul_smul, inv_mul_cancel₀ hc, one_smul]
    · simp only [↓reduceIte]
      rw [ptr_braiding, hV]
  rw [rfcQtr_eq_rtr, hstab, hptr, ← rfcQtr_eq_rtr, ← rfcQtr_smul, MonoidalLinear.smul_whiskerRight, id_whiskerRight,
    Linear.comp_smul, Category.comp_id]

/-- The scalar of a multiple of an endomorphism of the unit object. -/
private lemma rfcScalar_smul (c : ℂ) (f : 𝟙_ D.Obj ⟶ 𝟙_ D.Obj) : rfcScalar D (c • f) = c * rfcScalar D f := by
  have hne : 𝟙 (𝟙_ D.Obj) ≠ 0 := fun h => rfc_id_simple_ne_zero D D.unitIdx (by
    rw [← D.unitIso.inv_hom_id, ← Category.id_comp D.unitIso.hom, h, Limits.zero_comp, Limits.comp_zero])
  have hex : ∀ f : 𝟙_ D.Obj ⟶ 𝟙_ D.Obj, f = rfcScalar D f • 𝟙 (𝟙_ D.Obj) := fun f => by
    refine Classical.epsilon_spec (p := fun c : ℂ => f = c • 𝟙 (𝟙_ D.Obj)) ⟨rfcScalar D (D.unitIso.inv ≫ f ≫ D.unitIso.hom), ?_⟩
    have h := rfc_endo_eq_scalar D D.unitIdx (D.unitIso.inv ≫ f ≫ D.unitIso.hom)
    set d := rfcScalar D (D.unitIso.inv ≫ f ≫ D.unitIso.hom)
    rw [Iso.inv_comp_eq, ← Iso.eq_comp_inv] at h
    rw [h]; simp
  have h1 := hex (c • f)
  conv_lhs at h1 => rw [hex f, smul_smul]
  rw [← sub_eq_zero, ← sub_smul] at h1
  exact (sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_right hne)).symm

end ribbon

/-! ## 3. Invariance under the moves of Markov's theorem -/

section moves

attribute [local instance] RibbonFusionCategory.cat RibbonFusionCategory.mon RibbonFusionCategory.braided

/-- `rtBraid` depends only on the braid. -/
private lemma rtBraid_congr (P : RibbonPair) {n : ℕ} {w₁ w₂ : BraidWord n} (h : braidOf w₁ = braidOf w₂) :
    rtBraid P w₁ = rtBraid P w₂ := by
  refine lemma_3_3_rtBraid_inv P ?_ (by rw [h, mul_inv_cancel]; exact one_mem _)
  have h1 := congrArg (expSumHom n) h
  rwa [expSumHom_braidOf, expSumHom_braidOf] at h1

private lemma rfcWordAct_append (P : RibbonPair) {n : ℕ} (u w : BraidWord n) :
    rfcWordAct P.cat (P.cat.simpleObj P.idx) (u ++ w) =
      rfcWordAct P.cat (P.cat.simpleObj P.idx) u ≫ rfcWordAct P.cat (P.cat.simpleObj P.idx) w := by
  rw [rfcWordAct_eq_hom, rfcWordAct_eq_hom, rfcWordAct_eq_hom, braidOf_append, map_mul, MulOpposite.unop_mul]
  rfl

/-- `rtBraid` does not change under conjugation. -/
private lemma rtBraid_append_comm (P : RibbonPair) {n : ℕ} (u w : BraidWord n) :
    rtBraid P (u ++ w) = rtBraid P (w ++ u) := by
  unfold rtBraid
  simp only [wordExpSum_append, rfcWordAct_append, rfcQtr_comm P.cat (rfcWordAct P.cat (P.cat.simpleObj P.idx) u),
    add_comm (wordExpSum u)]

/-- The braid word `w` on the last `n` of `n + 1` strands. -/
private def shiftWord {n : ℕ} (w : BraidWord n) : BraidWord (n + 1) :=
  w.map fun x => (⟨x.1.val + 1, Nat.add_lt_of_lt_sub x.1.isLt⟩, x.2)

/-- The braid word `w` on the first `n` of `n + 1` strands. -/
private def embWord {n : ℕ} (w : BraidWord n) : BraidWord (n + 1) :=
  w.map fun x => (⟨x.1.val, Nat.lt_of_lt_pred x.1.isLt⟩, x.2)

private lemma rfcWordAct_shiftWord (P : RibbonPair) {m : ℕ} (w : BraidWord (m + 1)) :
    rfcWordAct P.cat (P.cat.simpleObj P.idx) (shiftWord w) =
      P.cat.simpleObj P.idx ◁ rfcWordAct P.cat (P.cat.simpleObj P.idx) w := by
  have key : ∀ (w : BraidWord (m + 1)) (f : rfcTensorPow P.cat (P.cat.simpleObj P.idx) (m + 1) ⟶
      rfcTensorPow P.cat (P.cat.simpleObj P.idx) (m + 1)),
      (shiftWord w).foldl (fun acc x => acc ≫ rfcGenAct P.cat (P.cat.simpleObj P.idx) (m + 1 + 1) x.1 x.2)
        (P.cat.simpleObj P.idx ◁ f) =
      P.cat.simpleObj P.idx ◁ w.foldl (fun acc x => acc ≫ rfcGenAct P.cat (P.cat.simpleObj P.idx) (m + 1) x.1 x.2) f := by
    intro w
    induction w with
    | nil => intro f; rfl
    | cons x w ih =>
      intro f
      exact Eq.trans (congrArg (fun q : rfcTensorPow P.cat (P.cat.simpleObj P.idx) (m + 1 + 1) ⟶
          rfcTensorPow P.cat (P.cat.simpleObj P.idx) (m + 1 + 1) =>
          (shiftWord w).foldl (fun acc x => acc ≫ rfcGenAct P.cat (P.cat.simpleObj P.idx) (m + 1 + 1) x.1 x.2) q)
        (whiskerLeft_comp (P.cat.simpleObj P.idx) f
          (rfcGenAct P.cat (P.cat.simpleObj P.idx) (m + 1) x.1 x.2)).symm)
        (ih (f ≫ rfcGenAct P.cat (P.cat.simpleObj P.idx) (m + 1) x.1 x.2))
  refine Eq.trans (congrArg (fun q : rfcTensorPow P.cat (P.cat.simpleObj P.idx) (m + 1 + 1) ⟶
      rfcTensorPow P.cat (P.cat.simpleObj P.idx) (m + 1 + 1) =>
      (shiftWord w).foldl (fun acc x => acc ≫ rfcGenAct P.cat (P.cat.simpleObj P.idx) (m + 1 + 1) x.1 x.2) q)
    (whiskerLeft_id (P.cat.simpleObj P.idx) (rfcTensorPow P.cat (P.cat.simpleObj P.idx) (m + 1))).symm) (key w (𝟙 _))

/-- `rtBraid` does not change when a strand is added at the front. -/
private lemma rtBraid_shiftWord_stab (P : RibbonPair) {m : ℕ} (w : BraidWord (m + 1)) (ε : Bool) :
    rtBraid P (shiftWord w ++ [(⟨0, Nat.succ_pos m⟩, ε)]) = rtBraid P w := by
  have hc : rfcScalar P.cat (P.cat.twist (P.cat.simpleObj P.idx)).hom ≠ 0 := fun h0 => by
    have h1 := rfc_endo_eq_scalar P.cat P.idx (P.cat.twist (P.cat.simpleObj P.idx)).hom
    letI := P.cat.preadd; letI := P.cat.lin
    rw [h0, zero_smul] at h1
    apply rfc_id_simple_ne_zero P.cat P.idx
    rw [← (P.cat.twist (P.cat.simpleObj P.idx)).hom_inv_id, h1, Limits.zero_comp]
  have hexp : wordExpSum (shiftWord w ++ [(⟨0, Nat.succ_pos m⟩, ε)]) = wordExpSum w + if ε then 1 else -1 := by
    rw [wordExpSum_append]
    congr 1
    · simp [wordExpSum, shiftWord, Function.comp_def]
    · simp [wordExpSum]
  have hact : rfcWordAct P.cat (P.cat.simpleObj P.idx) (shiftWord w ++ [(⟨0, Nat.succ_pos m⟩, ε)]) =
      (P.cat.simpleObj P.idx ◁ rfcWordAct P.cat (P.cat.simpleObj P.idx) w ≫
        rfcGenAct P.cat (P.cat.simpleObj P.idx) (m + 1 + 1) ⟨0, Nat.succ_pos m⟩ ε :
        rfcTensorPow P.cat (P.cat.simpleObj P.idx) (m + 1 + 1) ⟶ rfcTensorPow P.cat (P.cat.simpleObj P.idx) (m + 1 + 1)) := by
    have hs : rfcWordAct P.cat (P.cat.simpleObj P.idx) [((⟨0, Nat.succ_pos m⟩ : Fin (m + 1 + 1 - 1)), ε)] =
        rfcGenAct P.cat (P.cat.simpleObj P.idx) (m + 1 + 1) ⟨0, Nat.succ_pos m⟩ ε := Category.id_comp _
    rw [rfcWordAct_append, rfcWordAct_shiftWord, hs]
    rfl
  have hq := rfcQtr_stab P.cat (Z := rfcTensorPow P.cat (P.cat.simpleObj P.idx) m) hc
    (rfc_endo_eq_scalar P.cat P.idx _) (rfcWordAct P.cat (P.cat.simpleObj P.idx) w) ε
  unfold rtBraid
  simp only
  rw [hexp, hact]
  refine (congrArg (fun x => _ * rfcScalar P.cat x) hq).trans ?_
  rw [rfcScalar_smul, ← mul_assoc]
  congr 1
  cases ε
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [neg_add, neg_neg, zpow_add_one₀ hc, mul_assoc, mul_inv_cancel₀ hc, mul_one]
  · simp only [↓reduceIte]
    rw [neg_add, ← sub_eq_add_neg, zpow_sub_one₀ hc, mul_assoc, inv_mul_cancel₀ hc, mul_one]

/-- `rtBraid` does not change when a strand is added at the end: with `D = σₙ ⋯ σ₁` one has `σᵢ D = D σᵢ₊₁`, so the new
strand is moved to the front by a conjugation. -/
private lemma rtBraid_embWord_stab (P : RibbonPair) {m : ℕ} (w : BraidWord (m + 1)) (ε : Bool) :
    rtBraid P (embWord w ++ [(⟨m, Nat.lt_succ_self m⟩, ε)]) = rtBraid P w := by
  -- the braid `Δ = σₘ₊₁ ⋯ σ₁` on `m + 2` strands, and `σᵢ Δ = Δ σᵢ₊₁` for `1 ≤ i ≤ m`
  let g : Fin (m + 1 + 1 - 1) → BraidGroup (m + 1 + 1) := sigma
  let Δ : BraidGroup (m + 1 + 1) := heckeGenWord g (descTLIdx (m + 1 + 1) (m + 1) (Nat.lt_succ_self _))
  have hshift : ∀ (k : ℕ) (hk : k < m), g ⟨k, by omega⟩ * Δ = Δ * g ⟨k + 1, by omega⟩ := fun k hk =>
    heckeGenWord_mul_descTLIdx g (fun i j h => sigma_braid_rel i j h) (fun i j h => sigma_comm_rel i j h) (m + 1)
      (Nat.lt_succ_self _) k (by omega)
  have hword : ∀ u : BraidWord (m + 1), braidOf (embWord u) * Δ = Δ * braidOf (shiftWord u) := by
    intro u
    induction u with
    | nil => exact (one_mul _).trans (mul_one _).symm
    | cons x u ih =>
      obtain ⟨⟨k, hk⟩, b⟩ := x
      have h1 := hshift k hk
      have he : braidOf (embWord ((⟨k, hk⟩, b) :: u)) =
          (if b then g ⟨k, by omega⟩ else (g ⟨k, by omega⟩)⁻¹) * braidOf (embWord u) := rfl
      have hs : braidOf (shiftWord ((⟨k, hk⟩, b) :: u)) =
          (if b then g ⟨k + 1, by omega⟩ else (g ⟨k + 1, by omega⟩)⁻¹) * braidOf (shiftWord u) := rfl
      rw [he, hs, mul_assoc, ih, ← mul_assoc, ← mul_assoc]
      congr 1
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h1, mul_assoc, mul_inv_cancel, mul_one]
      · exact h1
  -- the word `σₘ ⋯ σ₁` on `m + 1` strands
  let d : BraidWord (m + 1) := (descTLIdx (m + 1) m (Nat.lt_succ_self m)).map fun i => (i, true)
  have hemb : ∀ (k : ℕ) (hk : k < m + 1), braidOf (embWord ((descTLIdx (m + 1) k hk).map fun i => (i, true))) =
      heckeGenWord g (descTLIdx (m + 1 + 1) k (by omega)) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro hk; exact congrArg (g ⟨k, by omega⟩ * ·) (ih (by omega))
  have hsh : ∀ (k : ℕ) (hk : k < m + 1), braidOf (shiftWord ((descTLIdx (m + 1) k hk).map fun i => (i, true))) *
      g ⟨0, by omega⟩ = heckeGenWord g (descTLIdx (m + 1 + 1) (k + 1) (by omega)) := by
    intro k; induction k with
    | zero => intro _; exact (one_mul _).trans (mul_one _).symm
    | succ k ih => intro hk; exact (mul_assoc _ _ _).trans (congrArg (g ⟨k + 1, by omega⟩ * ·) (ih (by omega)))
  have hE : g ⟨m, by omega⟩ * braidOf (embWord d) = Δ := by rw [hemb m (Nat.lt_succ_self m)]; rfl
  have hS : braidOf (shiftWord d) * g ⟨0, by omega⟩ = Δ := hsh m (Nat.lt_succ_self m)
  -- the last generator is conjugate to the first one
  have hlast : g ⟨m, by omega⟩ * (Δ * braidOf (shiftWord d)) = Δ * braidOf (shiftWord d) * g ⟨0, by omega⟩ := by
    rw [mul_assoc Δ, hS, ← hword d, ← mul_assoc, hE]
  have hlast' : (if ε then g ⟨m, by omega⟩ else (g ⟨m, by omega⟩)⁻¹) * (Δ * braidOf (shiftWord d)) =
      Δ * braidOf (shiftWord d) * (if ε then g ⟨0, by omega⟩ else (g ⟨0, by omega⟩)⁻¹) := by
    cases ε
    · simp only [Bool.false_eq_true, ↓reduceIte]
      rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, hlast, mul_assoc, mul_inv_cancel, mul_one]
    · exact hlast
  -- the two words, and the word that conjugates one into the other
  let X : BraidWord (m + 1 + 1) := embWord w ++ [(⟨m, Nat.lt_succ_self m⟩, ε)]
  let Y : BraidWord (m + 1 + 1) := shiftWord (invWord d ++ w ++ d) ++ [(⟨0, Nat.succ_pos m⟩, ε)]
  let c : BraidWord (m + 1 + 1) := shiftWord d ++ [(⟨0, Nat.succ_pos m⟩, true)] ++ shiftWord d
  have hone : ∀ (i : Fin (m + 1 + 1 - 1)) (b : Bool), braidOf [(i, b)] = if b then g i else (g i)⁻¹ :=
    fun i b => mul_one _
  have hsapp : ∀ a b : BraidWord (m + 1), braidOf (shiftWord (a ++ b)) = braidOf (shiftWord a) * braidOf (shiftWord b) :=
    fun a b => by rw [← braidOf_append]; exact congrArg braidOf List.map_append
  have hsinv : braidOf (shiftWord d) * braidOf (shiftWord (invWord d)) = 1 := by
    have h1 := hword (d ++ invWord d)
    have h2 : braidOf (embWord (d ++ invWord d)) = 1 := by
      have : embWord (d ++ invWord d) = embWord d ++ invWord (embWord d) := by
        simp [embWord, invWord, List.map_reverse, Function.comp_def]
      rw [this, braidOf_append, braidOf_invWord, mul_inv_cancel]
    rw [h2, one_mul, hsapp] at h1
    exact (mul_eq_left.mp h1.symm)
  have hc : braidOf c = Δ * braidOf (shiftWord d) := by
    rw [← hS]; simp only [c, braidOf_append, hone]; rfl
  have hXY : braidOf (X ++ c) = braidOf (c ++ Y) := by
    rw [braidOf_append X c, braidOf_append c Y, hc]
    simp only [X, Y, braidOf_append, hone, hsapp]
    rw [mul_assoc, hlast', ← mul_assoc, ← mul_assoc, hword w]
    simp only [← mul_assoc]
    rw [mul_assoc Δ (braidOf (shiftWord d)) (braidOf (shiftWord (invWord d))), hsinv, mul_one]
  calc rtBraid P X = rtBraid P (X ++ c ++ invWord c) := rtBraid_congr P (by
        rw [braidOf_append (X ++ c), braidOf_append X c, braidOf_invWord, mul_inv_cancel_right])
    _ = rtBraid P (c ++ Y ++ invWord c) := rtBraid_congr P (by
        rw [braidOf_append (X ++ c), hXY, ← braidOf_append (c ++ Y)])
    _ = rtBraid P (invWord c ++ (c ++ Y)) := rtBraid_append_comm P _ _
    _ = rtBraid P Y := rtBraid_congr P (by
        rw [braidOf_append (invWord c), braidOf_append c Y, braidOf_invWord, inv_mul_cancel_left])
    _ = rtBraid P (invWord d ++ w ++ d) := rtBraid_shiftWord_stab P _ ε
    _ = rtBraid P (d ++ (invWord d ++ w)) := rtBraid_append_comm P _ _
    _ = rtBraid P w := rtBraid_congr P (by
        rw [braidOf_append, braidOf_append, braidOf_invWord, mul_inv_cancel_left])

/-- The number `rtBraid P w` is the same for all braid words `w` whose closures are the same oriented knot. -/
theorem rtBraid_eq_of_isotopic (hMk : MarkovTheorem) (P : RibbonPair) {n₁ n₂ : ℕ} (w₁ : BraidWord n₁)
    (w₂ : BraidWord n₂) (h₁ : IsSingleCycle (wordPerm w₁)) (h₂ : IsSingleCycle (wordPerm w₂))
    (h : OrientedAmbientIsotopic (closedBraidKnotMap w₁) (closedBraidKnotMap w₂)) : rtBraid P w₁ = rtBraid P w₂ := by
  have key : ∀ x y : Σ n, BraidWord n, Relation.EqvGen MarkovMove x y → rtBraid P x.2 = rtBraid P y.2 := by
    intro x y hxy
    induction hxy with
    | rel x y hm =>
      rcases hm with ⟨n, u, w, hb, rfl, rfl⟩ | ⟨n, u, w, rfl, rfl⟩ | ⟨n, hn, w, ε, rfl, rfl⟩
      · exact rtBraid_congr P hb
      · exact rtBraid_append_comm P u w
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
        exact (rtBraid_embWord_stab P w ε).symm
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact key ⟨n₁, w₁⟩ ⟨n₂, w₂⟩ (hMk n₁ n₂ w₁ w₂ h₁ h₂ h)

lemma rtKnot_eq_of_braid (hMk : MarkovTheorem) (P : RibbonPair) {K : Circle → S3}
    {n : ℕ} (w : BraidWord n) (hcyc : IsSingleCycle (wordPerm w))
    (hiso : OrientedAmbientIsotopic K (closedBraidKnotMap w)) :
    rtKnot P K = rtBraid P w := by
  unfold rtKnot
  have hex : ∃ z, ∃ (m : ℕ) (u : BraidWord m), IsSingleCycle (wordPerm u) ∧
      OrientedAmbientIsotopic K (closedBraidKnotMap u) ∧ rtBraid P u = z :=
    ⟨rtBraid P w, n, w, hcyc, hiso, rfl⟩
  rcases Classical.epsilon_spec hex with ⟨m, u, hucyc, huiso, huP⟩
  rw [← huP]
  exact rtBraid_eq_of_isotopic hMk P u w hucyc hcyc
    (orientedAmbientIsotopic_trans (orientedAmbientIsotopic_symm huiso) hiso)

end moves

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid
