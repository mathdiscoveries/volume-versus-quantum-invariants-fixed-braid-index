/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Integrals.Log
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Linear
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.GroupTheory.PresentedGroup
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.UnitInterval

/-!
# Unbounded hyperbolic volume among knots of fixed braid index sharing quantum invariants

Pure-kernel specification of parts (A)–(D) (`kernel_principle_A`, `sharp_volume_dichotomy_B`,
`positive_braid_witnesses_C`, `whole_alexander_dichotomy_D`, and their conjunction
`braid_normal_subgroups_volume_dichotomy`). Published theorems absent from Mathlib appear as
atomic parameterless `Prop` hypotheses in §5.
-/

@[expose] public section

noncomputable section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid

open CategoryTheory MeasureTheory
open scoped CategoryTheory.MonoidalCategory CategoryTheory.Limits Classical LaurentPolynomial

/-! ## 1. Hyperbolic 3-space, hyperbolic 3-manifolds, and volume -/

/-- Volume `v₈ = -8 ∫₀^{π/4} log(2 sin t) dt` of the regular ideal octahedron. -/
def vOct : ℝ := -8 * ∫ t in (0 : ℝ)..(Real.pi / 4), Real.log (2 * Real.sin t)
/-- Hyperbolic 3-space in the upper half-space model `{(z, t) ∈ ℂ × ℝ : t > 0}`. -/
abbrev H3 : Type := {p : ℂ × ℝ // 0 < p.2}
/-- Hyperbolic distance on upper half-space `H3`. -/
def hypDist (p q : H3) : ℝ :=
  Real.arcosh (1 + (‖p.1.1 - q.1.1‖ ^ 2 + (p.1.2 - q.1.2) ^ 2) / (2 * p.1.2 * q.1.2))
/-- Hyperbolic volume measure `t⁻³ dz dt` on `H3`. -/
def hypVol : Measure H3 :=
  ((volume : Measure (ℂ × ℝ)).comap Subtype.val).withDensity fun p => ENNReal.ofReal (1 / p.1.2 ^ 3)
/-- An isometry of hyperbolic 3-space `H3`. -/
def IsHypIsometry (g : Equiv.Perm H3) : Prop := ∀ p q : H3, hypDist (g p) (g q) = hypDist p q
/-- Discrete torsion-free group of isometries of `H3` (quotients are complete hyperbolic 3-manifolds). -/
def IsHyperbolicGroup (Γ : Subgroup (Equiv.Perm H3)) : Prop :=
  (∀ g ∈ Γ, IsHypIsometry g) ∧ (∀ g ∈ Γ, ∀ p : H3, g p = p → g = 1) ∧
  ∀ K : Set H3, IsCompact K → {g : Equiv.Perm H3 | g ∈ Γ ∧ (g '' K ∩ K).Nonempty}.Finite
/-- `Γ` has a fundamental domain of hyperbolic measure `ENNReal.ofReal v`, so of volume `v` when `v ≥ 0`. -/
def HasCovolume (Γ : Subgroup (Equiv.Perm H3)) (v : ℝ) : Prop :=
  ∃ F : Set H3, IsFundamentalDomain Γ F hypVol ∧ hypVol F = ENNReal.ofReal v
/-- `X` admits a complete finite-volume hyperbolic metric of volume `v`. -/
def HasHypVolume (X : Type) [TopologicalSpace X] (v : ℝ) : Prop :=
  ∃ Γ : Subgroup (Equiv.Perm H3), IsHyperbolicGroup Γ ∧ HasCovolume Γ v ∧
    Nonempty (X ≃ₜ MulAction.orbitRel.Quotient Γ H3)
/-- `X` admits a complete finite-volume hyperbolic metric. -/
def IsHyperbolic (X : Type) [TopologicalSpace X] : Prop := ∃ v : ℝ, HasHypVolume X v
/-- Hyperbolic volume of `X` (unique under `MostowPrasadRigidity`; `0` if not hyperbolic). -/
def vol (X : Type) [TopologicalSpace X] : ℝ := sInf {v : ℝ | HasHypVolume X v}
/-- Translation `(z, t) ↦ (z + ω, t)` on `H3`, parabolic for `ω ≠ 0` and the identity for `ω = 0`. -/
def hypTrans (ω : ℂ) : Equiv.Perm H3 where
  toFun p := ⟨(p.1.1 + ω, p.1.2), p.2⟩
  invFun p := ⟨(p.1.1 - ω, p.1.2), p.2⟩
  left_inv p := Subtype.ext (Prod.ext (add_sub_cancel_right p.1.1 ω) rfl)
  right_inv p := Subtype.ext (Prod.ext (sub_add_cancel p.1.1 ω) rfl)
/-- Embedded open horoball `{t > h}` of a rank-2 parabolic cusp `ℤ ω₁ + ℤ ω₂` in `H3 / Γ`. -/
def IsEmbeddedHoroball (Γ : Subgroup (Equiv.Perm H3)) (ω₁ ω₂ : ℂ) (h : ℝ) : Prop :=
  0 < h ∧ ω₁ ≠ 0 ∧ 0 < (starRingEnd ℂ ω₁ * ω₂).im ∧
  (∀ a b : ℤ, hypTrans (a * ω₁ + b * ω₂) ∈ Γ) ∧
  ∀ γ ∈ Γ, (∀ a b : ℤ, γ ≠ hypTrans (a * ω₁ + b * ω₂)) →
    Disjoint (γ '' {p : H3 | h < p.1.2}) {p : H3 | h < p.1.2}
/-- Euclidean area of the horoball boundary torus `{t = h} / (ℤ ω₁ + ℤ ω₂)`. -/
def cuspArea (ω₁ ω₂ : ℂ) (h : ℝ) : ℝ := (starRingEnd ℂ ω₁ * ω₂).im / h ^ 2
/-- Euclidean length of a slope `ω` on `{t = h}`. -/
def cuspSlopeLen (ω : ℂ) (h : ℝ) : ℝ := ‖ω‖ / h
/-- Height of the cusp with longitude `ω₁`: area divided by length of `ω₁`. -/
def cuspHeight (ω₁ ω₂ : ℂ) (h : ℝ) : ℝ := cuspArea ω₁ ω₂ h / cuspSlopeLen ω₁ h

/-! ## 2. Braid groups, closed braids, oriented knots, genus, and unknotting number -/

/-- Artin braid relations on generators `σ₀, …, σ_{n-2}` of `Bₙ`. -/
def braidRels (n : ℕ) : Set (FreeGroup (Fin (n - 1))) :=
  {r | (∃ i j : Fin (n - 1), i.val + 1 = j.val ∧
      r = FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
        (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹) ∨
    ∃ i j : Fin (n - 1), i.val + 2 ≤ j.val ∧
      r = FreeGroup.of i * FreeGroup.of j * (FreeGroup.of j * FreeGroup.of i)⁻¹}
/-- The `n`-strand braid group `Bₙ` by Artin's presentation. -/
abbrev BraidGroup (n : ℕ) : Type := PresentedGroup (braidRels n)
/-- The `i`-th Artin generator `σ_{i+1}` (0-indexed) of `Bₙ`. -/
def sigma {n : ℕ} (i : Fin (n - 1)) : BraidGroup n := PresentedGroup.of i
/-- A word in Artin generators `(i, true) = σ_{i+1}` and inverses `(i, false) = σ_{i+1}⁻¹`. -/
abbrev BraidWord (n : ℕ) : Type := List (Fin (n - 1) × Bool)
/-- The braid in `Bₙ` spelled by a braid word `w`. -/
def braidOf {n : ℕ} (w : BraidWord n) : BraidGroup n :=
  (w.map fun x => if x.2 then sigma x.1 else (sigma x.1)⁻¹).prod
/-- Word length of `β ∈ Bₙ` in the generators `σ₁^{±1}, …, σ_{n-1}^{±1}`. -/
def wordLength {n : ℕ} (β : BraidGroup n) : ℕ :=
  sInf {k : ℕ | ∃ w : BraidWord n, braidOf w = β ∧ w.length = k}
/-- Exponent sum of a braid word `w`, sending `σᵢ ↦ 1` and `σᵢ⁻¹ ↦ -1`. -/
def wordExpSum {n : ℕ} (w : BraidWord n) : ℤ := (w.map fun x => if x.2 then (1 : ℤ) else -1).sum
/-- `β ∈ Bₙ` has exponent sum `z`. -/
def HasExpSum {n : ℕ} (β : BraidGroup n) (z : ℤ) : Prop :=
  ∃ w : BraidWord n, braidOf w = β ∧ wordExpSum w = z
/-- Adjacent transposition swapping `i` and `i + 1` in `Fin n`. -/
def adjSwap {n : ℕ} (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  Equiv.swap ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩
/-- Underlying strand permutation of a braid word `w`. -/
def wordPerm {n : ℕ} (w : BraidWord n) : Equiv.Perm (Fin n) := (w.map fun x => adjSwap x.1).prod
/-- `β ∈ Bₙ` lies in the pure braid group `Pₙ`. -/
def IsPureBraid {n : ℕ} (β : BraidGroup n) : Prop :=
  ∃ w : BraidWord n, braidOf w = β ∧ wordPerm w = 1
/-- The full twist `Δ² = (σ₁ ⋯ σ_{n-1})ⁿ` in `Bₙ`. -/
def fullTwist (n : ℕ) : BraidGroup n := ((List.finRange (n - 1)).map sigma).prod ^ n
/-- A braid word is positive if it uses no inverse generators. -/
def IsPositiveWord {n : ℕ} (w : BraidWord n) : Prop := ∀ x ∈ w, x.2 = true
/-- Standard 2-braid word `σ₁^k` closing to the `(2, k)` torus knot for odd `k` (unknot for `k = ±1`). -/
def torusBraid2 (k : ℤ) : BraidWord 2 :=
  List.replicate k.natAbs (⟨0, Nat.zero_lt_one⟩, match k with | Int.ofNat _ => true | Int.negSucc _ => false)
/-- A permutation on `Fin n` is a single `n`-cycle (`n ≥ 1` and transitive). -/
def IsSingleCycle {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  1 ≤ n ∧ ∀ i j : Fin n, ∃ k : ℤ, (π ^ k) i = j
/-- The 3-sphere `S³ = {(z₁, z₂) ∈ ℂ² : |z₁|² + |z₂|² = 1}`. -/
abbrev S3 : Type := {p : ℂ × ℂ // ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2 = 1}
/-- Complement `S³ \ L` of a subset `L ⊂ S³`. -/
abbrev S3Compl (L : Set S3) : Type := {x : S3 // x ∉ L}
/-- Complex strand positions of a geometric braid word `w` at time `t ∈ [0, 1]`. -/
def strandPoints {n : ℕ} (w : BraidWord n) (t : ℝ) : Set ℂ :=
  {ζ | match w[⌊t * w.length⌋₊]? with
    | none => ∃ j : Fin n, ζ = (j.val : ℂ)
    | some (i, ε) =>
      (∃ j : Fin n, j.val ≠ i.val ∧ j.val ≠ i.val + 1 ∧ ζ = (j.val : ℂ)) ∨
      ∃ δ : ℂ, (δ = 1 / 2 ∨ δ = -1 / 2) ∧ ζ = (i.val : ℂ) + 1 / 2 +
        δ * Complex.exp (((if ε then 1 else -1) * Real.pi * (t * w.length - ⌊t * w.length⌋₊) : ℝ) * Complex.I)}
/-- The closed braid `cl(w) ⊂ S³` (possibly multi-component). -/
def closedBraid {n : ℕ} (w : BraidWord n) : Set S3 :=
  {p | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ ζ ∈ strandPoints w t, ∃ r : ℝ, 0 < r ∧
    p.1.1 = r * ζ ∧ p.1.2 = r * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)}
/-- The braid axis `{(z₁, 0) ∈ S³}` disjoint from every `closedBraid w`. -/
def braidAxis : Set S3 := {p | p.1.2 = 0}
/-- Strand position tracked after one letter `x` of a braid word. -/
def stepPos {n : ℕ} (x : Fin (n - 1) × Bool) (j : Fin n) : Fin n :=
  if j.val = x.1.val then ⟨x.1.val + 1, Nat.succ_lt_of_lt_pred x.1.isLt⟩
  else if j.val = x.1.val + 1 then ⟨x.1.val, Nat.lt_of_lt_pred x.1.isLt⟩ else j
/-- Complex position at time `t ∈ [0, 1]` of the strand of `w` starting at `j`. -/
def strandAt {n : ℕ} (w : BraidWord n) (j : Fin n) (t : ℝ) : ℂ :=
  let k := ⌊t * w.length⌋₊
  let p := (w.take k).foldl (fun q x => stepPos x q) j
  match w[k]? with
  | none => (p.val : ℂ)
  | some (i, ε) =>
    let ph := Complex.exp (((if ε then 1 else -1) * Real.pi * (t * w.length - k) : ℝ) * Complex.I)
    if p.val = i.val then (i.val : ℂ) + 1 / 2 - (1 / 2 : ℂ) * ph
    else if p.val = i.val + 1 then (i.val : ℂ) + 1 / 2 + (1 / 2 : ℂ) * ph else (p.val : ℂ)
/-- Map `(ζ, e^{2πit})` into `S³` by normalizing by `√(‖ζ‖² + 1)`. -/
def toS3 (ζ : ℂ) (t : ℝ) : S3 :=
  let r : ℝ := (Real.sqrt (‖ζ‖ ^ 2 + 1))⁻¹
  let hpos : 0 < ‖ζ‖ ^ 2 + 1 := add_pos_of_nonneg_of_pos (sq_nonneg ‖ζ‖) zero_lt_one
  let hr : r ^ 2 * (‖ζ‖ ^ 2 + 1) = 1 := (congrArg (· * (‖ζ‖ ^ 2 + 1)) ((inv_pow _ 2).trans (congrArg Inv.inv (Real.sq_sqrt hpos.le)))).trans (inv_mul_cancel₀ hpos.ne')
  ⟨(r * ζ, r * Complex.exp ((2 * Real.pi * t : ℝ) * Complex.I)),
    Eq.trans (congrArg₂ (· + ·)
      ((congrArg (· ^ 2) ((norm_mul _ _).trans (congrArg (· * ‖ζ‖) ((Complex.norm_real r).trans (abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))))))).trans (mul_pow r ‖ζ‖ 2))
      ((congrArg (· ^ 2) ((norm_mul _ _).trans ((congrArg (· * _) ((Complex.norm_real r).trans (abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))))).trans ((congrArg (r * ·) (Complex.norm_exp_ofReal_mul_I _)).trans (mul_one r))))).trans (mul_one (r ^ 2)).symm))
      ((mul_add (r ^ 2) (‖ζ‖ ^ 2) 1).symm.trans hr)⟩
/-- Angle parameter `s ∈ [0, 1)` of `z ∈ Circle`. -/
def circleParam (z : Circle) : ℝ :=
  if 0 ≤ Complex.arg z.1 then Complex.arg z.1 / (2 * Real.pi)
  else (Complex.arg z.1 + 2 * Real.pi) / (2 * Real.pi)
/-- The point `e^{2πit}` on `Circle` for `t ∈ [0, 1]`. -/
def unitCirclePoint (t : unitInterval) : Circle :=
  ⟨Complex.exp ((2 * Real.pi * t.1 : ℝ) * Complex.I), mem_sphere_zero_iff_norm.mpr (Complex.norm_exp_ofReal_mul_I (2 * Real.pi * t.1))⟩
/-- Canonical oriented parametrization `Circle → S³` of a single-cycle closed braid `w`. -/
def closedBraidKnotMap {n : ℕ} (w : BraidWord n) (z : Circle) : S3 :=
  if h : 0 < n then let s := circleParam z; let r := ⌊s * n⌋₊; let t := s * n - r; toS3 (strandAt w (((wordPerm w)⁻¹ ^ r) ⟨0, h⟩) t) t
  else toS3 0 (circleParam z)
/-- The standard unknot in `S³` as the closure of the empty 1-braid. -/
def unknot : Circle → S3 := closedBraidKnotMap (n := 1) []
/-- Orientation-preserving homeomorphism of `Circle` (isotopic to `id`). -/
def IsOrientPresCircle (φ : Circle ≃ₜ Circle) : Prop :=
  ∃ H : unitInterval → (Circle ≃ₜ Circle),
    Continuous (fun p : unitInterval × Circle => H p.1 p.2) ∧
    Continuous (fun p : unitInterval × Circle => (H p.1).symm p.2) ∧
    H 0 = Homeomorph.refl Circle ∧ H 1 = φ
/-- Two oriented circles `K₁, K₂ : Circle → S³` are oriented-ambiently isotopic in `S³`. -/
def OrientedAmbientIsotopic (K₁ K₂ : Circle → S3) : Prop :=
  ∃ (H : unitInterval → (S3 ≃ₜ S3)) (φ : Circle ≃ₜ Circle),
    Continuous (fun p : unitInterval × S3 => H p.1 p.2) ∧
    Continuous (fun p : unitInterval × S3 => (H p.1).symm p.2) ∧
    H 0 = Homeomorph.refl S3 ∧ IsOrientPresCircle φ ∧ ∀ z : Circle, H 1 (K₁ z) = K₂ (φ z)
/-- `K : Circle → S³` is an oriented tame knot. -/
def IsOrientedKnot (K : Circle → S3) : Prop :=
  ∃ (n : ℕ) (w : BraidWord n), IsSingleCycle (wordPerm w) ∧ OrientedAmbientIsotopic K (closedBraidKnotMap w)
/-- One move between braid words of possibly different strand numbers: two words of the same braid, a cyclic change `u w ↦ w u` (conjugation), or the addition of a strand with one crossing `σₙ` or `σₙ⁻¹` at the end. -/
def MarkovMove (x y : Σ n : ℕ, BraidWord n) : Prop :=
  (∃ (n : ℕ) (w₁ w₂ : BraidWord n), braidOf w₁ = braidOf w₂ ∧ x = ⟨n, w₁⟩ ∧ y = ⟨n, w₂⟩) ∨
  (∃ (n : ℕ) (u w : BraidWord n), x = ⟨n, u ++ w⟩ ∧ y = ⟨n, w ++ u⟩) ∨
  (∃ (n : ℕ) (hn : 1 ≤ n) (w : BraidWord n) (ε : Bool), x = ⟨n, w⟩ ∧
    y = ⟨n + 1, (w.map fun x => (⟨x.1.val, Nat.lt_of_lt_pred x.1.isLt⟩, x.2)) ++ [(⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, ε)]⟩)
/-- Braid index `b(K)`: least number of strands of a braid closing to `K`. -/
def braidIndex (K : Circle → S3) : ℕ :=
  sInf {n : ℕ | ∃ w : BraidWord n, IsSingleCycle (wordPerm w) ∧ OrientedAmbientIsotopic K (closedBraidKnotMap w)}
/-- Strand `b` at height `s` of the model crossing in `ℂ × ℝ`: two parallel strands make a half turn about each
other, in the sense given by `ε`. At `s = 0` and at `s = 1` they are at `±1/2` whatever `ε` is. -/
def crossingStrand (ε b : Bool) (s : ℝ) : ℂ × ℝ :=
  ((if b then 1 / 2 else -1 / 2) * Complex.exp (((if ε then 1 else -1) * Real.pi * s : ℝ) * Complex.I), s)
/-- The box `{|ζ| ≤ 1} × [0, 1]` around the model crossing. -/
def crossingBox : Set (ℂ × ℝ) := {p | ‖p.1‖ ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}
/-- `K ε`, `ε ∈ {±}^m`, are the `2^m` resolutions of an oriented singular knot in `S³` with `m` transverse double points.
Disjoint boxes `ψ j`, each embedded with a neighbourhood, meet `K ε` in the model crossing of sign `ε j` only, and
outside them all `K ε` agree. No diagram or braid is chosen. A box that reverses orientation swaps the names of the two signs. -/
def IsResolvedSingularKnot (m : ℕ) (K : (Fin m → Bool) → Circle → S3) : Prop :=
  (∀ ε, IsOrientedKnot (K ε)) ∧ ∃ ψ : Fin m → ℂ × ℝ → S3,
    (∀ j, ContinuousOn (ψ j) {p | ‖p.1‖ < 2 ∧ -1 < p.2 ∧ p.2 < 2} ∧ Set.InjOn (ψ j) {p | ‖p.1‖ < 2 ∧ -1 < p.2 ∧ p.2 < 2}) ∧
    (∀ i j, i ≠ j → Disjoint (ψ i '' crossingBox) (ψ j '' crossingBox)) ∧
    (∀ j b, ∀ s ∈ Set.Icc (0 : ℝ) 1, ∃ z, ∀ ε, K ε z = ψ j (crossingStrand (ε j) b s)) ∧
    ∀ z, (∃ j b, ∃ s ∈ Set.Icc (0 : ℝ) 1, ∀ ε, K ε z = ψ j (crossingStrand (ε j) b s)) ∨
      ∀ ε, K ε z = K (fun _ => true) z ∧ ∀ j, K ε z ∉ ψ j '' crossingBox
/-- Unknotting number `u(K)`: the least `k` such that changing `k` crossings of `K`, in disjoint boxes in `S³`, gives the unknot. -/
def unknottingNumber (K : Circle → S3) : ℕ :=
  sInf {k : ℕ | ∃ (L : (Fin k → Bool) → Circle → S3) (ε : Fin k → Bool), IsResolvedSingularKnot k L ∧
    OrientedAmbientIsotopic K (L ε) ∧ OrientedAmbientIsotopic unknot (L fun j => !ε j)}
/-- Closed unit disk `{z ∈ ℂ : |z| ≤ 1}`. -/
abbrev ClosedDisk : Type := {z : ℂ // ‖z‖ ≤ 1}
/-- Disjoint union of the closed disk and `2g` oriented handle bands `Fin g × Bool × [0,1]²`. -/
abbrev SeifertPre (g : ℕ) : Type := ClosedDisk ⊕ (Fin g × Bool × unitInterval × unitInterval)
/-- Gluing relation forming the compact connected orientable genus-`g` surface `Σ_{g,1}`. -/
def seifertGlue (g : ℕ) (x y : SeifertPre g) : Prop :=
  ∃ (k : Fin g) (b : Bool) (s : unitInterval) (e : Bool),
    let idx : ℕ := 8 * k.val + (if b then 2 else 0) + (if e then 4 else 0)
    let θ : ℝ := 2 * Real.pi * ((idx : ℝ) + (if e then 1 - s.1 else s.1)) / (8 * (g : ℝ) + 1)
    x = Sum.inr (k, b, (if e then 1 else 0), s) ∧
    y = Sum.inl ⟨Complex.exp (θ * Complex.I), (Complex.norm_exp_ofReal_mul_I θ).le⟩
/-- Standard compact connected orientable surface of genus `g` with one boundary component. -/
abbrev SeifertModel (g : ℕ) : Type := Quot (seifertGlue g)
/-- The single boundary circle of `SeifertModel g`. -/
def seifertBoundary (g : ℕ) : Set (SeifertModel g) :=
  {q | (∃ z : ClosedDisk, ‖z.1‖ = 1 ∧ (∀ p, ¬ seifertGlue g p (Sum.inl z)) ∧ q = Quot.mk (seifertGlue g) (Sum.inl z)) ∨
       (∃ k b t s, (s = 0 ∨ s = 1) ∧ q = Quot.mk (seifertGlue g) (Sum.inr (k, b, t, s)))}
/-- `K` bounds a bicollared embedded orientable surface of genus `g` in `S³`. -/
def HasSeifertSurface (K : Circle → S3) (g : ℕ) : Prop :=
  ∃ F : SeifertModel g × Set.Icc (-1 : ℝ) 1 → S3, Topology.IsEmbedding F ∧
    (fun x => F (x, ⟨0, neg_nonpos.mpr zero_le_one, zero_le_one⟩)) '' seifertBoundary g = Set.range K
/-- Seifert genus `g(K)`: least genus of a bicollared orientable surface in `S³` bounding `K`. -/
def seifertGenus (K : Circle → S3) : ℕ := sInf {g : ℕ | HasSeifertSurface K g}
/-- A function `f` is bounded above on members of `S` satisfying predicate `P`. -/
def HasBoundedVal {α : Type} (P : α → Prop) (f : α → ℝ) (S : Set α) : Prop :=
  ∃ B : ℝ, ∀ x ∈ S, P x → f x ≤ B

/-! ## 3. HOMFLY, Jones, Alexander, Vassiliev, Reshetikhin–Turaev, Finite-Group, and Burau -/

/-- Two-variable Laurent polynomial ring `ℤ[a, a⁻¹][z, z⁻¹]` (outer variable `z`, inner `a`). -/
abbrev HomflyRing : Type := LaurentPolynomial (LaurentPolynomial ℤ)
/-- Right action of one braid letter on the Iwahori–Hecke algebra `Hₙ(a, z)` (`σᵢ - σᵢ⁻¹ = z`). -/
def heckeStep {n : ℕ} (v : Equiv.Perm (Fin n) → HomflyRing) (x : Fin (n - 1) × Bool) :
    Equiv.Perm (Fin n) → HomflyRing := fun π =>
  let a : Fin n := ⟨x.1.val, Nat.lt_of_lt_pred x.1.isLt⟩
  let b : Fin n := ⟨x.1.val + 1, Nat.succ_lt_of_lt_pred x.1.isLt⟩
  if x.2 then v (π * Equiv.swap a b) + if π b < π a then LaurentPolynomial.T 1 * v π else 0
  else v (π * Equiv.swap a b) - if π a < π b then LaurentPolynomial.T 1 * v π else 0
/-- Right action of a braid word `w` on `Hₙ(a, z)`. -/
def heckeWord {n : ℕ} (v : Equiv.Perm (Fin n) → HomflyRing) (w : BraidWord n) :
    Equiv.Perm (Fin n) → HomflyRing := w.foldl heckeStep v
/-- Descending simple-reflection word `[j - 1, …, 0]` in `B_{n+1}` for coset reduction. -/
def descGens (n : ℕ) : (j : ℕ) → j ≤ n → BraidWord (n + 1)
  | 0, _ => []
  | k + 1, hk => (⟨k, Nat.lt_of_succ_le hk⟩, true) :: descGens n k (Nat.le_of_succ_le hk)
/-- Jones–Ocneanu Markov trace `Xₙ : Hₙ(a, z) → ℤ[a^{±1}, z^{±1}]`. -/
def ocneanuTrace : (n : ℕ) → (Equiv.Perm (Fin n) → HomflyRing) → HomflyRing
  | 0, _ => 0
  | 1, v => v 1
  | n + 2, v =>
    let aInv : HomflyRing := LaurentPolynomial.C (LaurentPolynomial.T (-1))
    let aVar : HomflyRing := LaurentPolynomial.C (LaurentPolynomial.T 1)
    ∑ π : Equiv.Perm (Fin (n + 2)), v π *
      let pair := Equiv.Perm.decomposeFin' π
      if pair.1.val = 0 then
        (aInv - aVar) * LaurentPolynomial.T (-1) * ocneanuTrace (n + 1) (fun τ => if τ = pair.2 then 1 else 0)
      else
        let gw := descGens n (pair.1.val - 1) (Nat.sub_le_of_le_add (Nat.lt_succ_iff.mp pair.1.isLt))
        aInv * ocneanuTrace (n + 1) (heckeWord (fun τ => if τ = pair.2 then 1 else 0) gw)
/-- Two-variable HOMFLY polynomial `P_{cl(w)}(a, z)` (`P(unknot) = 1`, `a⁻¹ P₊ - a P₋ = z P₀`). -/
def homflyBraid {n : ℕ} (w : BraidWord n) : HomflyRing :=
  LaurentPolynomial.C (LaurentPolynomial.T (wordExpSum w)) *
    ocneanuTrace n (heckeWord (fun π => if π = 1 then 1 else 0) w)
/-- Substitute `z = q - q⁻¹` term by term in `P(a, z)`, with Lean's convention `0⁻¹ = 0`. For `q ∉ {0, 1, -1}` this
is Laurent polynomial evaluation in `z` and gives the one-variable slice `P(a, q) ∈ ℂ[a, a⁻¹]`. -/
def homflySliceAt (P : HomflyRing) (q : ℂ) : LaurentPolynomial ℂ :=
  P.coeff.sum fun k p => AddMonoidAlgebra.ofCoeff (p.coeff.mapRange (Int.cast : ℤ → ℂ) Int.cast_zero) * LaurentPolynomial.C ((q - q⁻¹) ^ k)
/-- Convert knot HOMFLY `P_K(a, z)` to Alexander polynomial `Δ_K(t)` (`a ↦ 1`, `z² ↦ t - 2 + t⁻¹`). -/
def alexanderOfHOMFLY (P : HomflyRing) : LaurentPolynomial ℤ :=
  let zSq : LaurentPolynomial ℤ := LaurentPolynomial.T 1 - 2 + LaurentPolynomial.T (-1)
  P.coeff.sum fun k p => if k % 2 = 0 ∧ 0 ≤ k then (p.coeff.sum fun _ c => c) • zSq ^ (k / 2).toNat else 0
/-- Convert knot HOMFLY `P_K(a, z)` to Jones polynomial `V_K(t)` (`a ↦ t`, `z² ↦ t - 2 + t⁻¹`). -/
def jonesOfHOMFLY (P : HomflyRing) : LaurentPolynomial ℤ :=
  let zSq : LaurentPolynomial ℤ := LaurentPolynomial.T 1 - 2 + LaurentPolynomial.T (-1)
  P.coeff.sum fun k p => if k % 2 = 0 ∧ 0 ≤ k then p * zSq ^ (k / 2).toNat else 0
/-- Evaluate `p ∈ ℤ[t, t⁻¹]` at nonzero `u ∈ ℂ`. At `u = 0` this is the constant coefficient of `p`. -/
def laurentEvalC (p : LaurentPolynomial ℤ) (u : ℂ) : ℂ := p.coeff.sum fun k c => (c : ℂ) * u ^ k
/-- Evaluate `p ∈ ℤ[t, t⁻¹]` at `-1`. -/
def laurentEvalNegOne (p : LaurentPolynomial ℤ) : ℤ := p.coeff.sum fun k c => if k % 2 = 0 then c else -c
/-- HOMFLY polynomial of an oriented tame knot `K`. -/
def homflyKnot (K : Circle → S3) : HomflyRing :=
  Classical.epsilon fun P => ∃ (n : ℕ) (w : BraidWord n),
    IsSingleCycle (wordPerm w) ∧ OrientedAmbientIsotopic K (closedBraidKnotMap w) ∧ homflyBraid w = P
/-- `homflySliceAt` for the polynomial of `K`: the HOMFLY slice `P_K(a, q) ∈ ℂ[a, a⁻¹]` for `q ∉ {0, 1, -1}`. -/
def homflySliceKnot (K : Circle → S3) (q : ℂ) : LaurentPolynomial ℂ := homflySliceAt (homflyKnot K) q
/-- Full Alexander polynomial `Δ_K(t) ∈ ℤ[t, t⁻¹]` of an oriented knot `K`. -/
def alexanderPolyKnot (K : Circle → S3) : LaurentPolynomial ℤ := alexanderOfHOMFLY (homflyKnot K)
/-- Jones polynomial evaluation `V_K(z) ∈ ℂ` at nonzero `z ∈ ℂ`. At `z = 0` this is the constant coefficient. -/
def jonesEvalKnot (K : Circle → S3) (z : ℂ) : ℂ := laurentEvalC (jonesOfHOMFLY (homflyKnot K)) z
/-- Determinant `det(K) = |Δ_K(-1)|` of an oriented knot `K`. -/
def knotDet (K : Circle → S3) : ℕ := (laurentEvalNegOne (alexanderPolyKnot K)).natAbs
/-- Rational Vassiliev invariant of order `≤ v`: oriented knot invariant whose alternating extension
vanishes on every oriented singular knot in `S³` with `v + 1` double points. -/
def IsVassilievOfOrder (v : ℕ) (V : (Circle → S3) → ℚ) : Prop :=
  (∀ K₁ K₂, IsOrientedKnot K₁ → OrientedAmbientIsotopic K₁ K₂ → V K₁ = V K₂) ∧
  ∀ K : (Fin (v + 1) → Bool) → Circle → S3, IsResolvedSingularKnot (v + 1) K →
    ∑ ε : Fin (v + 1) → Bool, ((-1 : ℚ) ^ (Finset.univ.filter fun j => ε j = false).card) * V (K ε) = 0
/-- Ribbon fusion category over `ℂ`: `ℂ`-linear semisimple rigid braided monoidal category with
finite-dimensional Hom spaces, finitely many simple objects, simple unit, and ribbon twist `θ`. -/
structure RibbonFusionCategory where
  Obj : Type 1
  cat : Category.{0, 1} Obj
  preadd : @Preadditive Obj cat
  lin : @Linear ℂ _ Obj cat preadd
  finHom : ∀ X Y : Obj, letI := cat; letI := preadd; letI := lin; Module.Finite ℂ (X ⟶ Y)
  biprod : letI := cat; letI := preadd; Limits.HasFiniteBiproducts Obj
  mon : @MonoidalCategory Obj cat
  monPreadd : @MonoidalPreadditive Obj cat preadd mon
  monLin : @MonoidalLinear ℂ _ Obj cat preadd lin mon monPreadd
  braided : @BraidedCategory Obj cat mon
  rigid : @RightRigidCategory Obj cat mon
  twist : letI := cat; ∀ X : Obj, X ≅ X
  twist_natural : letI := cat; ∀ {X Y : Obj} (f : X ⟶ Y), f ≫ (twist Y).hom = (twist X).hom ≫ f
  twist_unit : letI := cat; letI := mon; (twist (𝟙_ Obj)).hom = 𝟙 (𝟙_ Obj)
  twist_tensor : letI := cat; letI := mon; letI := braided
    ∀ X Y : Obj, (twist (X ⊗ Y)).hom = ((twist X).hom ⊗ₘ (twist Y).hom) ≫ (β_ X Y).hom ≫ (β_ Y X).hom
  twist_dual : letI := cat; letI := mon; letI := rigid
    ∀ X : Obj, ExactPairing.coevaluation X Xᘁ ≫ ((twist X).hom ▷ Xᘁ) =
      ExactPairing.coevaluation X Xᘁ ≫ (X ◁ (twist Xᘁ).hom)
  SimpleIdx : Type
  finSimple : Fintype SimpleIdx
  simpleObj : SimpleIdx → Obj
  unitIdx : SimpleIdx
  unitIso : letI := cat; letI := mon; 𝟙_ Obj ≅ simpleObj unitIdx
  dualIdx : SimpleIdx → SimpleIdx
  dualIso : letI := cat; letI := mon; letI := rigid; ∀ i : SimpleIdx, (simpleObj i)ᘁ ≅ simpleObj (dualIdx i)
  schur : letI := cat; letI := preadd; letI := lin
    ∀ i j : SimpleIdx, Module.finrank ℂ (simpleObj i ⟶ simpleObj j) = if i = j then 1 else 0
  semisimple : letI := cat; letI := preadd; letI := biprod
    ∀ Y : Obj, ∃ m : SimpleIdx → ℕ, Nonempty (Y ≅ ⨁ fun (p : Σ i : SimpleIdx, Fin (m i)) => simpleObj p.1)
/-- Pair `(𝒟, V)` of a ribbon fusion category over `ℂ` and a simple object of it. -/
structure RibbonPair where
  cat : RibbonFusionCategory
  idx : cat.SimpleIdx
/-- Right-associated tensor power `V^{⊗n}` in a ribbon fusion category. -/
def rfcTensorPow (D : RibbonFusionCategory) (V : D.Obj) : ℕ → D.Obj :=
  letI := D.cat; letI := D.mon; fun n => Nat.rec (𝟙_ D.Obj) (fun _ acc => V ⊗ acc) n
/-- Action of a single braid letter `(i, ε)` on `V^{⊗n}` via `β_{V,V}^{±1}`. -/
def rfcGenAct (D : RibbonFusionCategory) (V : D.Obj) :
    (n : ℕ) → Fin (n - 1) → Bool →
      @Quiver.Hom D.Obj D.cat.toQuiver (rfcTensorPow D V n) (rfcTensorPow D V n)
  | 0, i, _ => Fin.elim0 i
  | 1, i, _ => Fin.elim0 i
  | n + 2, ⟨0, _⟩, ε =>
    letI := D.cat; letI := D.mon; letI := D.braided
    (α_ V V (rfcTensorPow D V n)).inv ≫ ((if ε then (β_ V V).hom else (β_ V V).inv) ▷ rfcTensorPow D V n) ≫
      (α_ V V (rfcTensorPow D V n)).hom
  | n + 2, ⟨k + 1, hk⟩, ε =>
    letI := D.cat; letI := D.mon; V ◁ rfcGenAct D V (n + 1) ⟨k, Nat.lt_of_succ_lt_succ hk⟩ ε
/-- Action of a braid word `w` on `V^{⊗n}` in a ribbon fusion category. -/
def rfcWordAct (D : RibbonFusionCategory) (V : D.Obj) {n : ℕ} (w : BraidWord n) : @Quiver.Hom D.Obj D.cat.toQuiver (rfcTensorPow D V n) (rfcTensorPow D V n) :=
  letI := D.cat; w.foldl (fun acc x => acc ≫ rfcGenAct D V n x.1 x.2) (𝟙 (rfcTensorPow D V n))
/-- Categorical ribbon quantum trace `qtr(f) : 𝟙 → 𝟙` of `f : Y → Y`. -/
def rfcQtr (D : RibbonFusionCategory) {Y : D.Obj} (f : @Quiver.Hom D.Obj D.cat.toQuiver Y Y) : letI := D.cat; letI := D.mon; (𝟙_ D.Obj ⟶ 𝟙_ D.Obj) :=
  letI := D.cat; letI := D.mon; letI := D.braided; letI := D.rigid
  ExactPairing.coevaluation Y Yᘁ ≫ ((f ≫ (D.twist Y).hom) ▷ Yᘁ) ≫ (β_ Y Yᘁ).hom ≫ ExactPairing.evaluation Y Yᘁ
/-- Scalar associated to an endomorphism of a simple object `X` (unique by Schur's lemma). -/
def rfcScalar (D : RibbonFusionCategory) {X : D.Obj} (f : @Quiver.Hom D.Obj D.cat.toQuiver X X) : ℂ :=
  letI := D.cat; letI := D.preadd; letI := D.lin; Classical.epsilon fun c : ℂ => f = c • 𝟙 X
/-- Framing-independent Reshetikhin–Turaev invariant `RT_V(cl(w)) = θ_V^{-e(w)} qtr(ρₙ(w))`. -/
def rtBraid (P : RibbonPair) {n : ℕ} (w : BraidWord n) : ℂ :=
  letI := P.cat.cat; let V := P.cat.simpleObj P.idx
  (rfcScalar P.cat (P.cat.twist V).hom) ^ (-wordExpSum w) * rfcScalar P.cat (rfcQtr P.cat (rfcWordAct P.cat V w))
/-- Framing-independent Reshetikhin–Turaev invariant `RT_V(K)` of an oriented tame knot `K`. -/
def rtKnot (P : RibbonPair) (K : Circle → S3) : ℂ :=
  Classical.epsilon fun z => ∃ (n : ℕ) (w : BraidWord n), IsSingleCycle (wordPerm w) ∧ OrientedAmbientIsotopic K (closedBraidKnotMap w) ∧ rtBraid P w = z
/-- A finite group `G`. -/
structure FiniteGroup where
  carrier : Type
  grp : Group carrier
  fin : Fintype carrier
/-- Number of homomorphisms `|Hom(π₁(S³ \ K), G)|` from the knot group to a finite group `G`. -/
def homCountKnot (K : Circle → S3) (G : FiniteGroup) : ℕ :=
  letI := G.grp; sInf {m : ℕ | ∃ x : S3Compl (Set.range K), Nat.card (FundamentalGroup (S3Compl (Set.range K)) x →* G.carrier) = m}
/-- Artin's endomorphism of the free group `Fₙ` for one braid letter: `σᵢ` sends `xᵢ ↦ xᵢ xᵢ₊₁ xᵢ⁻¹` and `xᵢ₊₁ ↦ xᵢ`, `σᵢ⁻¹` sends `xᵢ ↦ xᵢ₊₁` and `xᵢ₊₁ ↦ xᵢ₊₁⁻¹ xᵢ xᵢ₊₁`, and both fix the other generators. -/
def artinLetter {n : ℕ} (x : Fin (n - 1) × Bool) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  let a : FreeGroup (Fin n) := FreeGroup.of ⟨x.1.val, Nat.lt_of_lt_pred x.1.isLt⟩; let b : FreeGroup (Fin n) := FreeGroup.of ⟨x.1.val + 1, Nat.succ_lt_of_lt_pred x.1.isLt⟩
  FreeGroup.lift fun j => if j.val = x.1.val then (if x.2 then a * b * a⁻¹ else b)
    else if j.val = x.1.val + 1 then (if x.2 then a else b⁻¹ * a * b) else FreeGroup.of j
/-- Artin's endomorphism of `Fₙ` for a braid word, the composite of those of its letters. -/
def artinWord {n : ℕ} (w : BraidWord n) : FreeGroup (Fin n) →* FreeGroup (Fin n) := w.foldr (fun x φ => (artinLetter x).comp φ) (MonoidHom.id _)
/-- The relations `w(xⱼ) = xⱼ` of the group `⟨x₁, …, xₙ | w(xⱼ) = xⱼ⟩` of a closed braid. -/
def artinRels {n : ℕ} (w : BraidWord n) : Set (FreeGroup (Fin n)) := Set.range fun j => artinWord w (FreeGroup.of j) * (FreeGroup.of j)⁻¹
/-- Unreduced Burau matrix of one braid letter in `Mₙ(ℤ[t, t⁻¹])`. -/
def burauLetterMat {n : ℕ} (x : Fin (n - 1) × Bool) : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ) := fun r c =>
  if x.2 then
    if r.val = x.1.val ∧ c.val = x.1.val then 1 - LaurentPolynomial.T 1 else if r.val = x.1.val ∧ c.val = x.1.val + 1 then LaurentPolynomial.T 1
    else if r.val = x.1.val + 1 ∧ c.val = x.1.val then 1 else if r.val = x.1.val + 1 ∧ c.val = x.1.val + 1 then 0 else if r = c then 1 else 0
  else
    if r.val = x.1.val ∧ c.val = x.1.val then 0 else if r.val = x.1.val ∧ c.val = x.1.val + 1 then 1
    else if r.val = x.1.val + 1 ∧ c.val = x.1.val then LaurentPolynomial.T (-1) else if r.val = x.1.val + 1 ∧ c.val = x.1.val + 1 then 1 - LaurentPolynomial.T (-1)
    else if r = c then 1 else 0
/-- Unreduced Burau matrix `Ψ(w) ∈ GLₙ(ℤ[t, t⁻¹])` of a braid word `w`. -/
def burauWordMat {n : ℕ} (w : BraidWord n) : Matrix (Fin n) (Fin n) (LaurentPolynomial ℤ) := (w.map burauLetterMat).prod
/-- Fox colouring action `κ(x)` of a braid letter on `Aⁿ` for an abelian group `A`. -/
def foxStep {A : Type} [AddCommGroup A] {n : ℕ} (x : Fin (n - 1) × Bool) (v : Fin n → A) : Fin n → A :=
  let a : Fin n := ⟨x.1.val, Nat.lt_of_lt_pred x.1.isLt⟩; let b : Fin n := ⟨x.1.val + 1, Nat.succ_lt_of_lt_pred x.1.isLt⟩
  fun j => if x.2 then (if j = a then 2 • v a - v b else if j = b then v a else v j)
    else (if j = a then v b else if j = b then 2 • v b - v a else v j)
/-- Fox colouring action `κ(w)` of a braid word `w` on `Aⁿ`. -/
def foxWord {A : Type} [AddCommGroup A] {n : ℕ} (w : BraidWord n) (v : Fin n → A) : Fin n → A := w.foldl (fun acc x => foxStep x acc) v
/-- `z ∈ ℂ` is a root of unity (`z^d = 1` for some `d ≥ 1`). -/
def IsRootOfUnity (z : ℂ) : Prop := ∃ d : ℕ, 1 ≤ d ∧ z ^ d = 1
/-- Two oriented knots `K₁, K₂` share the joint invariant `I` of part (B). -/
def SameInvariant (Q : Finset ℂ) (v : ℕ) {rR rF : ℕ}
    (R : Fin rR → RibbonPair) (F : Fin rF → FiniteGroup) (K₁ K₂ : Circle → S3) : Prop :=
  (∀ q ∈ Q, homflySliceKnot K₁ q = homflySliceKnot K₂ q) ∧
  (∀ V : (Circle → S3) → ℚ, IsVassilievOfOrder v V → V K₁ = V K₂) ∧
  (∀ i : Fin rR, rtKnot (R i) K₁ = rtKnot (R i) K₂) ∧
  (∀ i : Fin rF, homCountKnot K₁ (F i) = homCountKnot K₂ (F i))
/-- Fibre of the joint invariant `I` of `J` on knots of braid index `≤ b`. -/
def invariantFibre (Q : Finset ℂ) (v : ℕ) {rR rF : ℕ}
    (R : Fin rR → RibbonPair) (F : Fin rF → FiniteGroup) (b : ℕ) (J : Circle → S3) : Set (Circle → S3) :=
  {K | IsOrientedKnot K ∧ braidIndex K ≤ b ∧ SameInvariant Q v R F K J}
/-- Fibre of the full Alexander polynomial of `J` on knots of braid index `≤ b`. -/
def alexanderFibre (b : ℕ) (J : Circle → S3) : Set (Circle → S3) :=
  {K | IsOrientedKnot K ∧ braidIndex K ≤ b ∧ alexanderPolyKnot K = alexanderPolyKnot J}

/-! ## 4. Punctured sphere, mapping class group, curve/arc graphs, PMF, and mapping tori -/

/-- The `(n+1)`-punctured sphere `S_{0,n+1} = ℂ \ {0, …, n-1}` with preferred puncture `p = ∞`. -/
abbrev PuncturedSphere (n : ℕ) : Type := {z : ℂ // ∀ j : Fin n, z ≠ (j.val : ℂ)}
/-- Orientation-preserving homeomorphism of `S_{0,n+1}` fixing `p = ∞`. -/
def IsOrientPresFixInf {n : ℕ} (f : PuncturedSphere n ≃ₜ PuncturedSphere n) : Prop :=
  ∃ (fExt : ℂ ≃ₜ ℂ), (∀ z : PuncturedSphere n, fExt z.1 = (f z).1) ∧
    ∃ H : unitInterval → (ℂ ≃ₜ ℂ), Continuous (fun p : unitInterval × ℂ => H p.1 p.2) ∧
      Continuous (fun p : unitInterval × ℂ => (H p.1).symm p.2) ∧ H 0 = Homeomorph.refl ℂ ∧ H 1 = fExt
/-- Isotopy of homeomorphisms of `S_{0,n+1}` through homeomorphisms fixing `p = ∞`. -/
def IsotopicFixInf {n : ℕ} (f g : PuncturedSphere n ≃ₜ PuncturedSphere n) : Prop :=
  ∃ H : unitInterval → (PuncturedSphere n ≃ₜ PuncturedSphere n),
    Continuous (fun p : unitInterval × PuncturedSphere n => H p.1 p.2) ∧
    Continuous (fun p : unitInterval × PuncturedSphere n => (H p.1).symm p.2) ∧
    (∀ t, IsOrientPresFixInf (H t)) ∧ H 0 = f ∧ H 1 = g
/-- Mapping class group `G = Mod(S_{0,n+1}, p)`. -/
abbrev ModGroup (n : ℕ) : Type :=
  Quot (fun f g : {f : PuncturedSphere n ≃ₜ PuncturedSphere n // IsOrientPresFixInf f} => IsotopicFixInf f.1 g.1)
/-- Identity mapping class in `ModGroup n`. -/
def modOne (n : ℕ) : ModGroup n :=
  Quot.mk _ ⟨Homeomorph.refl _, ⟨Homeomorph.refl ℂ, fun _ => rfl,
    fun _ => Homeomorph.refl ℂ, continuous_snd, continuous_snd, rfl, rfl⟩⟩
/-- Composition in `ModGroup n`. -/
def modMul {n : ℕ} (a b : ModGroup n) : ModGroup n :=
  if h : ∃ c, ∃ f g h', Quot.mk _ f = a ∧ Quot.mk _ g = b ∧ Quot.mk _ h' = c ∧ h'.1 = g.1.trans f.1
  then Classical.choose h else modOne n
/-- Inverse in `ModGroup n`. -/
def modInv {n : ℕ} (a : ModGroup n) : ModGroup n :=
  if h : ∃ b, ∃ f g, Quot.mk _ f = a ∧ Quot.mk _ g = b ∧ g.1 = f.1.symm
  then Classical.choose h else modOne n
/-- `f` realizes the geometric braid monodromy of `w`: it extends to an ambient isotopy of `ℂ`
carrying `{0, …, n-1}` along `strandPoints w t` for `t ∈ [0, 1]`. -/
def IsBraidMonodromy {n : ℕ} (w : BraidWord n) (f : PuncturedSphere n ≃ₜ PuncturedSphere n) : Prop :=
  ∃ H : unitInterval → (ℂ ≃ₜ ℂ), Continuous (fun p : unitInterval × ℂ => H p.1 p.2) ∧
    Continuous (fun p : unitInterval × ℂ => (H p.1).symm p.2) ∧ H 0 = Homeomorph.refl ℂ ∧
    (∀ z : PuncturedSphere n, H 1 z.1 = (f z).1) ∧
    ∀ t : unitInterval, H t '' {z : ℂ | ∃ j : Fin n, z = (j.val : ℂ)} = strandPoints w t
/-- Geometric monodromy mapping class of a braid word `w` in `ModGroup n`. -/
def braidWordToMod {n : ℕ} (w : BraidWord n) : ModGroup n :=
  if h : ∃ g, ∃ f : {f : PuncturedSphere n ≃ₜ PuncturedSphere n // IsOrientPresFixInf f},
    IsBraidMonodromy w f.1 ∧ Quot.mk _ f = g then Classical.choose h else modOne n
/-- Mapping torus gluing `(x, 1) ~ (f x, 0)` on `PuncturedSphere n × [0, 1]`. -/
def mapTorusGlue {n : ℕ} (f : PuncturedSphere n ≃ₜ PuncturedSphere n)
    (p q : PuncturedSphere n × unitInterval) : Prop := p.2 = 1 ∧ q.2 = 0 ∧ q.1 = f p.1
/-- Mapping torus `M_f = (S_{0,n+1} × [0,1]) / ((x, 1) ~ (f x, 0))`. -/
abbrev BraidMappingTorus {n : ℕ} (f : PuncturedSphere n ≃ₜ PuncturedSphere n) : Type := Quot (mapTorusGlue f)
/-- Puncture `j` is enclosed by `γ` (cannot be joined to arbitrarily large `‖w‖` in `ℂ \ range γ`). -/
def curveEncloses {n : ℕ} (γ : Circle → PuncturedSphere n) (j : Fin n) : Prop :=
  let U := {z : ℂ // z ∉ Set.range (fun t => (γ t).1)}
  ∀ (hj : (j.val : ℂ) ∉ Set.range (fun t => (γ t).1)) (R : ℝ),
    ∃ w : ℂ, R < ‖w‖ ∧ ∀ hw : w ∉ Set.range (fun t => (γ t).1), ¬ JoinedIn Set.univ (⟨(j.val : ℂ), hj⟩ : U) ⟨w, hw⟩
/-- Essential simple closed curve on `S_{0,n+1}` separating `≥ 2` finite punctures from `≥ 1` and `∞`. -/
def IsEssentialCurve {n : ℕ} (γ : Circle → PuncturedSphere n) : Prop :=
  Topology.IsEmbedding γ ∧
  (∃ j₁ j₂ : Fin n, j₁ ≠ j₂ ∧ curveEncloses γ j₁ ∧ curveEncloses γ j₂) ∧
  (∃ j : Fin n, ¬ curveEncloses γ j)
/-- Isotopy of essential simple closed curves on `S_{0,n+1}`. -/
def CurveIsotopic {n : ℕ} (γ₁ γ₂ : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ}) : Prop :=
  ∃ (f : PuncturedSphere n ≃ₜ PuncturedSphere n) (φ : Circle ≃ₜ Circle),
    IsotopicFixInf (Homeomorph.refl _) f ∧ ∀ z, f (γ₁.1 z) = γ₂.1 (φ z)
/-- Isotopy classes of essential simple closed curves on `S_{0,n+1}`. -/
abbrev Curve (n : ℕ) : Type := Quot (CurveIsotopic (n := n))
/-- Action of a mapping class on `Curve n`. -/
def modActCurve {n : ℕ} (g : ModGroup n) (c : Curve n) : Curve n :=
  if h : ∃ c', ∃ f γ γ', Quot.mk _ f = g ∧ Quot.mk _ γ = c ∧ Quot.mk _ γ' = c' ∧ ∀ z, f.1 (γ.1 z) = γ'.1 z
  then Classical.choose h else c
/-- Geometric intersection number `i(a, b)` of two curve classes on `S_{0,n+1}`. -/
def geomInter {n : ℕ} (a b : Curve n) : ℕ :=
  sInf {k : ℕ | ∃ (γ₁ γ₂ : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ}),
    Quot.mk _ γ₁ = a ∧ Quot.mk _ γ₂ = b ∧ (Set.range γ₁.1 ∩ Set.range γ₂.1).Finite ∧
    Nat.card (Set.range γ₁.1 ∩ Set.range γ₂.1 : Set (PuncturedSphere n)) = k}
/-- Curve graph `C(S_{0,n+1})`: disjointness for `n ≥ 4`, intersection `≤ 2` (Farey) for `n = 3`. -/
def CurveGraph (n : ℕ) : SimpleGraph (Curve n) where
  Adj a b := a ≠ b ∧
    ((n = 3 ∧ geomInter a b ≤ 2 ∧ geomInter b a ≤ 2) ∨ (n ≠ 3 ∧ geomInter a b = 0 ∧ geomInter b a = 0))
  symm := ⟨fun _ _ h => ⟨h.1.symm, Or.elim h.2
    (fun h3 => Or.inl ⟨h3.1, h3.2.2, h3.2.1⟩) (fun h3 => Or.inr ⟨h3.1, h3.2.2, h3.2.1⟩)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
/-- Projective scaling equivalence of nonnegative curve functionals `ℝ_{≥ 0}^{Curve n}`. -/
def ProjFuncRel (n : ℕ) (f g : {h : Curve n → ℝ // ∀ c, 0 ≤ h c}) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ c, g.1 c = r * f.1 c
/-- Nonnegative curve functionals modulo positive scaling, including the zero class. -/
abbrev ProjCurveFunc (n : ℕ) : Type := Quot (ProjFuncRel n)
/-- Zero class in `ProjCurveFunc n`. -/
def zeroProjFunc (n : ℕ) : ProjCurveFunc n := Quot.mk _ ⟨fun _ => 0, fun _ => le_rfl⟩
/-- Intersection functional `[i(a, ·)]` of a curve `a` in `ProjCurveFunc n`. -/
def curveToProj {n : ℕ} (a : Curve n) : ProjCurveFunc n :=
  Quot.mk _ ⟨fun b => (geomInter a b : ℝ), fun _ => Nat.cast_nonneg _⟩
/-- Space `PMF(S_{0,n+1})` of projective measured foliations. -/
abbrev PMF (n : ℕ) : Type :=
  {p : ProjCurveFunc n // p ≠ zeroProjFunc n ∧ p ∈ closure (Set.range (curveToProj (n := n)))}
/-- Continuous action `(g • F)(b) = F(g⁻¹ b)` of `ModGroup n` on `PMF n`. -/
def modActPMF {n : ℕ} (g : ModGroup n) (F : PMF n) : PMF n :=
  if h : ∃ F' : PMF n, ∃ f f', Quot.mk _ f = F.1 ∧ Quot.mk _ f' = F'.1 ∧
    ∀ c, f'.1 c = f.1 (modActCurve (modInv g) c)
  then Classical.choose h else F
/-- Minimal foliation in `PMF(S_{0,n+1})`: `i(F, c) ≠ 0` for every curve `c`. -/
def IsMinimalPMF {n : ℕ} (F : PMF n) : Prop := ∀ f, Quot.mk _ f = F.1 → ∀ c : Curve n, f.1 c ≠ 0
/-- Topological equivalence of foliations in `PMF n` (`i(F, F') = 0` via continuous extension of
geometric intersection to `MF × MF`; identifies minimal foliations up to forgetting measures). -/
def TopEquivPMF {n : ℕ} (F F' : PMF n) : Prop :=
  ∀ (f f' : {h : Curve n → ℝ // ∀ c, 0 ≤ h c}) (a b : ℕ → Curve n) (r s : ℕ → ℝ),
    Quot.mk _ f = F.1 → Quot.mk _ f' = F'.1 → (∀ k, 0 < r k) → (∀ k, 0 < s k) →
    (∀ c : Curve n, Filter.Tendsto (fun k => r k * (geomInter (a k) c : ℝ)) Filter.atTop (nhds (f.1 c))) →
    (∀ c : Curve n, Filter.Tendsto (fun k => s k * (geomInter (b k) c : ℝ)) Filter.atTop (nhds (f'.1 c))) →
    Filter.Tendsto (fun k => r k * s k * (geomInter (a k) (b k) : ℝ)) Filter.atTop (nhds 0)
/-- Uniquely ergodic foliation in `PMF n`: minimal and uniquely determined by its unmeasured class. -/
def IsUniquelyErgodicPMF {n : ℕ} (F : PMF n) : Prop :=
  IsMinimalPMF F ∧ ∀ F' : PMF n, IsMinimalPMF F' → TopEquivPMF F F' → F = F'
/-- Periodic mapping class in `ModGroup n`. -/
def IsPeriodicMod {n : ℕ} (g : ModGroup n) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ (fun x => modMul g x)^[k] (modOne n) = modOne n
/-- Reducible mapping class in `ModGroup n` (preserves a nonempty finite set of disjoint curves). -/
def IsReducibleMod {n : ℕ} (g : ModGroup n) : Prop :=
  ∃ S : Finset (Curve n), S.Nonempty ∧
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → geomInter a b = 0) ∧ (∀ a ∈ S, modActCurve g a ∈ S)
/-- Pseudo-Anosov mapping class: neither periodic nor reducible. -/
def IsPseudoAnosov {n : ℕ} (g : ModGroup n) : Prop := ¬ IsPeriodicMod g ∧ ¬ IsReducibleMod g
/-- Essential arc on `S_{0,n+1}` with at least one end at `p = ∞`. -/
def IsEssentialArc {n : ℕ} (α : Set.Ioo (0 : ℝ) 1 → PuncturedSphere n) : Prop :=
  Topology.IsEmbedding α ∧
  Filter.Tendsto (fun t : Set.Ioo (0 : ℝ) 1 => ‖(α t).1‖)
    (Filter.comap Subtype.val (nhdsWithin 0 (Set.Ioi 0))) Filter.atTop ∧
  ((∃ j : Fin n, Filter.Tendsto (fun t : Set.Ioo (0 : ℝ) 1 => (α t).1)
      (Filter.comap Subtype.val (nhdsWithin 1 (Set.Iio 1))) (nhds (j.val : ℂ))) ∨
   (Filter.Tendsto (fun t : Set.Ioo (0 : ℝ) 1 => ‖(α t).1‖)
      (Filter.comap Subtype.val (nhdsWithin 1 (Set.Iio 1))) Filter.atTop ∧
    let U := {z : ℂ // z ∉ Set.range (fun t => (α t).1)}
    ∃ (j₁ j₂ : Fin n) (h₁ : (j₁.val : ℂ) ∉ Set.range (fun t => (α t).1))
      (h₂ : (j₂.val : ℂ) ∉ Set.range (fun t => (α t).1)),
      ¬ JoinedIn Set.univ (⟨(j₁.val : ℂ), h₁⟩ : U) ⟨(j₂.val : ℂ), h₂⟩))
/-- Isotopy of essential arcs on `S_{0,n+1}`. -/
def ArcIsotopic {n : ℕ} (α₁ α₂ : {α : Set.Ioo (0 : ℝ) 1 → PuncturedSphere n // IsEssentialArc α}) : Prop :=
  ∃ (f : PuncturedSphere n ≃ₜ PuncturedSphere n) (φ : Set.Ioo (0 : ℝ) 1 ≃ₜ Set.Ioo (0 : ℝ) 1),
    IsotopicFixInf (Homeomorph.refl _) f ∧ ∀ t, f (α₁.1 t) = α₂.1 (φ t)
/-- Isotopy classes of essential arcs on `S_{0,n+1}` with at least one end at `p = ∞`. -/
abbrev Arc (n : ℕ) : Type := Quot (ArcIsotopic (n := n))
/-- Action of a mapping class on `Arc n`. -/
def modActArc {n : ℕ} (g : ModGroup n) (v : Arc n) : Arc n :=
  if h : ∃ v', ∃ f α α', Quot.mk _ f = g ∧ Quot.mk _ α = v ∧ Quot.mk _ α' = v' ∧ ∀ t, f.1 (α.1 t) = α'.1 t
  then Classical.choose h else v
/-- Arc graph `A(S_{0,n+1}, p)`: distinct arcs with disjoint representatives. -/
def ArcGraph (n : ℕ) : SimpleGraph (Arc n) where
  Adj u v := u ≠ v ∧ ∃ α β, Quot.mk _ α = u ∧ Quot.mk _ β = v ∧ Disjoint (Set.range α.1) (Set.range β.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, Exists.elim h.2 fun α hα => Exists.elim hα fun β hβ =>
    ⟨β, α, hβ.2.1, hβ.1, hβ.2.2.symm⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
/-- Boundary curves `π(v) ⊂ Curve n` of a regular neighborhood of an arc `v ∈ Arc n`. -/
def arcBoundaryCurves {n : ℕ} (v : Arc n) : Set (Curve n) :=
  {c | ∃ (α : {α : Set.Ioo (0 : ℝ) 1 → PuncturedSphere n // IsEssentialArc α})
         (γ : {γ : Circle → PuncturedSphere n // IsEssentialCurve γ}),
    Quot.mk _ α = v ∧ Quot.mk _ γ = c ∧ Disjoint (Set.range α.1) (Set.range γ.1) ∧
    ((∃ j₀ : Fin n, Filter.Tendsto (fun t : Set.Ioo (0 : ℝ) 1 => (α.1 t).1)
        (Filter.comap Subtype.val (nhdsWithin 1 (Set.Iio 1))) (nhds (j₀.val : ℂ)) ∧
        ∀ j : Fin n, curveEncloses γ.1 j ↔ j ≠ j₀) ∨
     (∃ j₀ : Fin n, curveEncloses γ.1 j₀ ∧ ∀ j : Fin n, curveEncloses γ.1 j ↔
      ∃ (h₀ : (j₀.val : ℂ) ∉ Set.range (fun t => (α.1 t).1)) (hj : (j.val : ℂ) ∉ Set.range (fun t => (α.1 t).1)),
        JoinedIn Set.univ (⟨(j₀.val : ℂ), h₀⟩ : {z : ℂ // z ∉ Set.range (fun t => (α.1 t).1)}) ⟨(j.val : ℂ), hj⟩))}
/-- Stable translation length `τ(g) = inf_{k ≥ 1} d(x, g^k x) / k` on a graph `G`. -/
def stableTransLen {V : Type} (G : SimpleGraph V) (act : V → V) (x : V) : ℝ :=
  sInf {r : ℝ | ∃ k : ℕ, 1 ≤ k ∧ r = (G.dist x (act^[k] x) : ℝ) / k}
/-- Gromov product `(y | z)_x = ½ (d(x, y) + d(x, z) - d(y, z))` in a graph `G`. -/
def gromovProd {V : Type} (G : SimpleGraph V) (x y z : V) : ℝ :=
  ((G.dist x y : ℝ) + (G.dist x z : ℝ) - (G.dist y z : ℝ)) / 2
/-- Farey slope equivalence on primitive integer pairs `(r, s) ∈ ℤ²` modulo sign. -/
def FareySlopeRel (p q : {u : ℤ × ℤ // Int.gcd u.1 u.2 = 1}) : Prop := p.1 = q.1 ∨ p.1 = (-q.1.1, -q.1.2)
/-- Projective rational slopes `ℙ¹(ℚ) = ℚ ∪ {1/0}`. -/
abbrev FareySlope : Type := Quot FareySlopeRel
/-- Determinant `|r s' - r' s|` of two Farey slopes. -/
def fareyDet (p q : FareySlope) : ℕ :=
  sInf {k : ℕ | ∃ u v, Quot.mk _ u = p ∧ Quot.mk _ v = q ∧ (u.1.1 * v.1.2 - u.1.2 * v.1.1).natAbs = k}
/-- Action of `A ∈ SL(2, ℤ)` on `FareySlope`. -/
def sl2ActFarey (A : Matrix (Fin 2) (Fin 2) ℤ) (p : FareySlope) : FareySlope :=
  if h : ∃ q, ∃ u v, Quot.mk _ u = p ∧ Quot.mk _ v = q ∧
    v.1.1 = A 0 0 * u.1.1 + A 0 1 * u.1.2 ∧ v.1.2 = A 1 0 * u.1.1 + A 1 1 * u.1.2
  then Classical.choose h else p
/-- Complex coordinate for the torus double cover away from the pole `(1, 1)`. It sends `(1, -1)` to 0, `(-1, -1)` to 1 and `(-1, 1)` to 2. The total formula returns 1 at the pole. -/
def torusToSphere4 (a b : ℂ) : ℂ :=
  let u := a.re; let v := b.re; let w := a.im * b.im; let R := Real.sqrt (u ^ 2 + v ^ 2 + w ^ 2)
  let X := (u + v) / (Real.sqrt 2 * R); let Y := (v - u) / (Real.sqrt 2 * R); let Z := w / R
  1 + ((Y : ℂ) + Complex.I * (Z : ℂ)) / ((1 - X : ℝ) : ℂ)
/-- Canonical simple closed curve of primitive slope `(r, s)` on `S_{0,4}` via `torusToSphere4`. -/
def fareyCurveMap (u : ℤ × ℤ) (z : Circle) : ℂ :=
  torusToSphere4 ((if u.2 % 2 = 0 then (1 : ℂ) else Complex.I) * z.1 ^ u.1)
    ((if u.2 % 2 = 0 then Complex.I else (1 : ℂ)) * z.1 ^ u.2)
/-- `c ∈ Curve 3` is realized by the torus-cover slope curve `fareyCurveMap` of slope `p`. -/
def IsFareyCurve (p : FareySlope) (c : Curve 3) : Prop :=
  ∃ (u : {u : ℤ × ℤ // Int.gcd u.1 u.2 = 1}) (γ : {γ : Circle → PuncturedSphere 3 // IsEssentialCurve γ}),
    Quot.mk _ u = p ∧ Quot.mk _ γ = c ∧ ∀ z : Circle, (γ.1 z).1 = fareyCurveMap u.1 z
/-- 3-braid alternating word `σ₁^{p₁} σ₂^{-q₁} ⋯ σ₁^{p_s} σ₂^{-q_s}` for `[FKP2]`. -/
def altBraid3 {s : ℕ} (p q : Fin s → ℕ) : BraidGroup 3 :=
  (List.ofFn fun i => sigma ⟨0, Nat.zero_lt_two⟩ ^ p i * (sigma ⟨1, Nat.one_lt_two⟩ ^ q i)⁻¹).prod
/-- Generic Schreier normal form `Δ^{2k} σ₁^{p₁} σ₂^{-q₁} ⋯ σ₁^{p_s} σ₂^{-q_s}` (`s, pᵢ, qᵢ ≥ 1`). -/
def IsGeneric3Braid (β : BraidGroup 3) (k : ℤ) (s : ℕ) (p q : Fin s → ℕ) : Prop :=
  1 ≤ s ∧ (∀ i, 1 ≤ p i ∧ 1 ≤ q i) ∧ IsConj β (fullTwist 3 ^ k * altBraid3 p q)
/-- Non-generic Schreier normal forms in `B₃`. -/
def IsNonGeneric3Braid (β : BraidGroup 3) : Prop :=
  let s0 : BraidGroup 3 := sigma ⟨0, Nat.zero_lt_two⟩
  let s1 : BraidGroup 3 := sigma ⟨1, Nat.one_lt_two⟩
  ∃ k : ℤ, (∃ p : ℤ, IsConj β (fullTwist 3 ^ k * s0 ^ p)) ∨
    IsConj β (fullTwist 3 ^ k * (s0 * s1)) ∨ IsConj β (fullTwist 3 ^ k * (s0 * s1 * s0)) ∨
    IsConj β (fullTwist 3 ^ k * (s0 * s1 * s0 * s1))
/-- `e : M_f ≃ₜ H3 / Γ` identifies the preferred puncture end `p = ∞` with horoball cusp `(ω₁, ω₂, h)`. -/
def IsPreferredCusp {n : ℕ} (f : PuncturedSphere n ≃ₜ PuncturedSphere n)
    (Γ : Subgroup (Equiv.Perm H3)) (ω₁ ω₂ : ℂ) (h : ℝ)
    (e : BraidMappingTorus f ≃ₜ MulAction.orbitRel.Quotient Γ H3) : Prop :=
  IsEmbeddedHoroball Γ ω₁ ω₂ h ∧
  ∃ (R : ℝ) (_ : (n : ℝ) < R) (longLoop : unitInterval → BraidMappingTorus f) (p₀ : H3),
    (∀ t : unitInterval, ∃ z : PuncturedSphere n,
      z.1 = (R : ℂ) * (unitCirclePoint t).1 ∧ longLoop t = Quot.mk _ (z, 0)) ∧
    ∃ (γ : Path p₀ (hypTrans ω₁ p₀)) (H : unitInterval × unitInterval → MulAction.orbitRel.Quotient Γ H3),
      Continuous H ∧ (∀ s : unitInterval, H (s, 0) = H (s, 1)) ∧
      (∀ t : unitInterval, H (0, t) = e (longLoop t)) ∧ (∀ t : unitInterval, H (1, t) = Quot.mk _ (γ t))
/-- `N` is obtained from `H3 / Γ` by Dehn filling the horoball cusp `(ω₁, ω₂, h)` along `a ω₁ + b ω₂`. -/
def IsDehnFillingOfCusp (N : Type) [TopologicalSpace N] (C : Set N)
    (Γ : Subgroup (Equiv.Perm H3)) (ω₁ ω₂ : ℂ) (h : ℝ) (a b : ℤ) : Prop :=
  IsEmbeddedHoroball Γ ω₁ ω₂ h ∧
  ∃ (T : Metric.ball (0 : ℂ) 1 × Circle → N) (e : {x : N // x ∉ C} ≃ₜ MulAction.orbitRel.Quotient Γ H3),
    Topology.IsOpenEmbedding T ∧ C = {x | ∃ z : Circle, T (⟨0, Metric.mem_ball_self zero_lt_one⟩, z) = x} ∧
    ∃ (r : ℝ) (_ : 0 < r) (_ : r < 1) (μ : Circle → {x : N // x ∉ C}) (p₀ : H3),
      (∀ z : Circle, ∃ bz : Metric.ball (0 : ℂ) 1, bz.1 = (r : ℂ) * z.1 ∧ (μ z).1 = T (bz, 1)) ∧
      ∃ (γ : Path p₀ (hypTrans (a * ω₁ + b * ω₂) p₀))
        (H : unitInterval × unitInterval → MulAction.orbitRel.Quotient Γ H3),
        Continuous H ∧ (∀ s : unitInterval, H (s, 0) = H (s, 1)) ∧
        (∀ t : unitInterval, H (0, t) = e (μ (unitCirclePoint t))) ∧ (∀ t : unitInterval, H (1, t) = Quot.mk _ (γ t))

/-! ## 5. Published theorems taken as atomic hypotheses -/

/-- Mostow–Prasad rigidity in dimension 3 (Mostow 1968; Prasad 1973). -/
def MostowPrasadRigidity : Prop :=
  ∀ Γ₁ Γ₂ : Subgroup (Equiv.Perm H3), IsHyperbolicGroup Γ₁ → IsHyperbolicGroup Γ₂ → (∃ v, HasCovolume Γ₁ v) →
    (∃ v, HasCovolume Γ₂ v) → Nonempty (MulAction.orbitRel.Quotient Γ₁ H3 ≃ₜ MulAction.orbitRel.Quotient Γ₂ H3) →
    ∃ g : Equiv.Perm H3, IsHypIsometry g ∧ ∀ γ : Equiv.Perm H3, γ ∈ Γ₁ ↔ g * γ * g⁻¹ ∈ Γ₂
/-- Central quotient `Bₙ / Z(Bₙ) ≃ Mod(S_{0,n+1}, p)` via geometric monodromy `braidWordToMod` (anti-homomorphism, so `modInv ∘ braidWordToMod` is the group embedding; Farb–Margalit, Thm 9.1 & §9.2). -/
def BirmanBraidMappingClass : Prop :=
  ∀ n : ℕ, 3 ≤ n →
    (∀ w : BraidWord n, ∃ f : {f : PuncturedSphere n ≃ₜ PuncturedSphere n // IsOrientPresFixInf f}, IsBraidMonodromy w f.1) ∧
    (∀ w₁ w₂ : BraidWord n, braidOf w₁ = braidOf w₂ → braidWordToMod w₁ = braidWordToMod w₂) ∧ braidWordToMod ([] : BraidWord n) = modOne n ∧
    (∀ w₁ w₂ : BraidWord n, braidWordToMod (w₁ ++ w₂) = modMul (braidWordToMod w₂) (braidWordToMod w₁)) ∧
    Function.Surjective (braidWordToMod (n := n)) ∧ ∀ w : BraidWord n, braidWordToMod w = modOne n ↔ braidOf w ∈ Subgroup.center (BraidGroup n)
/-- Center `Z(Bₙ) = ⟨Δ²⟩` for `n ≥ 3` (Chow 1948; Birman 1974, Cor. 1.8.4; Farb–Margalit, §9.2). -/
def BraidGroupCenter : Prop := ∀ n : ℕ, 3 ≤ n → Subgroup.center (BraidGroup n) = Subgroup.zpowers (fullTwist n)
/-- Open-book / braid-axis Dehn filling along axis meridian `q ω₁ ± ω₂` (Birman 1974, §2.1; Farb–Margalit, §9.1). -/
def BraidAxisDehnFilling : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (w : BraidWord n) (f : {f : PuncturedSphere n ≃ₜ PuncturedSphere n // IsOrientPresFixInf f})
    (Γ : Subgroup (Equiv.Perm H3)) (ω₁ ω₂ : ℂ) (h : ℝ) (e : BraidMappingTorus f.1 ≃ₜ MulAction.orbitRel.Quotient Γ H3),
    Quot.mk _ f = braidWordToMod w → IsHyperbolicGroup Γ → IsPreferredCusp f.1 Γ ω₁ ω₂ h e →
    ∃ (q ε : ℤ), (ε = 1 ∨ ε = -1) ∧ IsDehnFillingOfCusp (S3Compl (closedBraid w)) {x | x.1 ∈ braidAxis} Γ ω₁ ω₂ h q ε
/-- `PMF(S_{0,n+1})` is compact Hausdorff (Fathi–Laudenbach–Poénaru, Exposé 8). -/
def ThurstonPMFCompactHausdorff : Prop := ∀ n : ℕ, 3 ≤ n → CompactSpace (PMF n) ∧ T2Space (PMF n)
/-- Simple closed curves embed injectively into `PMF(S_{0,n+1})` (Fathi–Laudenbach–Poénaru, Exposé 8). -/
def ThurstonCurveEmbeddingPMF : Prop := ∀ n : ℕ, 3 ≤ n → ∀ a : Curve n, curveToProj a ≠ zeroProjFunc n ∧ ∀ b : Curve n, curveToProj a = curveToProj b → a = b
/-- Two distinct minimal fixed points in PMF for a pseudo-Anosov class and convergence of curve orbits to them in the two time directions (Fathi–Laudenbach–Poénaru, Exposé 12, Thm 12.1). -/
def NielsenThurstonDynamics : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ f : ModGroup n, IsPseudoAnosov f → ∃ Fp Fm : PMF n,
    Fp ≠ Fm ∧ IsMinimalPMF Fp ∧ IsMinimalPMF Fm ∧ modActPMF f Fp = Fp ∧ modActPMF f Fm = Fm ∧
    ∀ a : Curve n, Filter.Tendsto (fun k : ℕ => curveToProj ((modActCurve f)^[k] a)) Filter.atTop (nhds Fp.1) ∧
      Filter.Tendsto (fun k : ℕ => curveToProj ((modActCurve (modInv f))^[k] a)) Filter.atTop (nhds Fm.1)
/-- Unique ergodicity of minimal foliations fixed by pseudo-Anosov classes (FLP, Exposé 12, §12.4). -/
def PseudoAnosovUniqueErgodicity : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (f : ModGroup n) (F : PMF n), IsPseudoAnosov f → IsMinimalPMF F → modActPMF f F = F → IsUniquelyErgodicPMF F
/-- For each curve a, some mapping class T satisfies T^j F → [a] for all minimal F in PMF, as supplied by Dehn twist convergence (Fathi–Laudenbach–Poénaru, Exposé 4, appendix). -/
def DehnTwistConvergence : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ a : Curve n, ∃ T : ModGroup n, ∀ F : PMF n, IsMinimalPMF F → Filter.Tendsto (fun j : ℕ => ((modActPMF T)^[j] F).1) Filter.atTop (nhds (curveToProj a))
/-- Existence of pseudo-Anosov classes on `S_{0,n+1}` (Thurston–Penner; Farb–Margalit, Thm 14.1). -/
def ThurstonPennerPseudoAnosov : Prop := ∀ n : ℕ, 3 ≤ n → ∃ f : ModGroup n, IsPseudoAnosov f
/-- Faithfulness of `Mod(S_{0,n+1}, p)` on simple closed curves for `n ≥ 4` (Farb–Margalit, §3.4). -/
def FarbMargalitCurveFaithful : Prop := ∀ n : ℕ, 4 ≤ n → ∀ g : ModGroup n, (∀ a : Curve n, modActCurve g a = a) → g = modOne n
/-- Classification of essential curves on `S_{0,4}` by `FareySlope` and intersection `i(p, q) = 2 |r s' - r' s|` via the torus double cover (Farb–Margalit, §2.2.5, Props. 1.5 & 2.6). -/
def FourPuncturedSphereSlopes : Prop :=
  (∀ p : FareySlope, ∃! c : Curve 3, IsFareyCurve p c) ∧ (∀ c : Curve 3, ∃! p : FareySlope, IsFareyCurve p c) ∧
  ∀ p q : FareySlope, ∀ a b : Curve 3, IsFareyCurve p a → IsFareyCurve q b → geomInter a b = 2 * fareyDet p q
/-- Faithful projective `PSL(2, ℤ)` action of `Mod(S_{0,4}, p)` on torus-cover Farey slopes (Farb–Margalit, §2.2.5 & Prop. 2.7). -/
def FourPuncturedSpherePSL2 : Prop :=
  ∃ φ : ModGroup 3 → Matrix (Fin 2) (Fin 2) ℤ, (∀ g, (φ g).det = 1) ∧
    (∀ g₁ g₂, φ (modMul g₁ g₂) = φ g₁ * φ g₂ ∨ φ (modMul g₁ g₂) = -(φ g₁ * φ g₂)) ∧
    (∀ g, (φ g = 1 ∨ φ g = -1) → g = modOne 3) ∧ ∀ g p c, IsFareyCurve p c → IsFareyCurve (sl2ActFarey (φ g) p) (modActCurve g c)
/-- Connectedness and Gromov hyperbolicity of `CurveGraph n` for `n ≥ 3` (Masur–Minsky 1999, Thm 1.1). -/
def MasurMinskyHyperbolic : Prop :=
  ∀ n : ℕ, 3 ≤ n → Nonempty (Curve n) ∧ (CurveGraph n).Connected ∧
    ∃ δ : ℝ, 0 ≤ δ ∧ ∀ x y z u : Curve n, min (gromovProd (CurveGraph n) x y u) (gromovProd (CurveGraph n) x u z) - δ ≤ gromovProd (CurveGraph n) x y z
/-- Positivity of pseudo-Anosov stable translation length on `CurveGraph n` for `n ≥ 4` (Masur–Minsky 1999, Prop. 4.6). -/
def MasurMinskyPositiveTranslation : Prop :=
  ∀ n : ℕ, 4 ≤ n → ∀ (f : ModGroup n) (x : Curve n), IsPseudoAnosov f → 0 < stableTransLen (CurveGraph n) (modActCurve f) x
/-- Two curve sequences tending to the same boundary point with minimal PMF limits have topologically equivalent limits (Klarreich, arXiv:1803.10339, Thms 1.3–1.4 & §4). -/
def KlarreichBoundary : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (x : Curve n) (α β : ℕ → Curve n) (F F' : PMF n), IsMinimalPMF F → IsMinimalPMF F' →
    Filter.Tendsto (fun p : ℕ × ℕ => gromovProd (CurveGraph n) x (α p.1) (α p.2)) Filter.atTop Filter.atTop →
    Filter.Tendsto (fun p : ℕ × ℕ => gromovProd (CurveGraph n) x (β p.1) (β p.2)) Filter.atTop Filter.atTop →
    Filter.Tendsto (fun k : ℕ => gromovProd (CurveGraph n) x (α k) (β k)) Filter.atTop Filter.atTop →
    Filter.Tendsto (fun k : ℕ => curveToProj (α k)) Filter.atTop (nhds F.1) →
    Filter.Tendsto (fun k : ℕ => curveToProj (β k)) Filter.atTop (nhds F'.1) → TopEquivPMF F F'
/-- In a connected hyperbolic graph, each vertex of a bi-Lipschitz ray up to step k is uniformly close to some geodesic from its start to step k (Bridson–Haefliger 1999, Thm III.H.1.7). -/
def BridsonHaefligerQuasiGeodesic : Prop :=
  ∀ (V : Type) (G : SimpleGraph V) (δ c₁ c₂ : ℝ), G.Connected → 0 ≤ δ → 0 < c₁ → 0 ≤ c₂ →
    (∀ x y z u : V, min (gromovProd G x y u) (gromovProd G x u z) - δ ≤ gromovProd G x y z) →
    ∃ R : ℝ, 0 ≤ R ∧ ∀ γ : ℕ → V, (∀ i j : ℕ, c₁ * |(i : ℝ) - j| ≤ (G.dist (γ i) (γ j) : ℝ) ∧ (G.dist (γ i) (γ j) : ℝ) ≤ c₂ * |(i : ℝ) - j|) →
      ∀ j k : ℕ, j ≤ k → ∃ q : V, G.dist (γ 0) q + G.dist q (γ k) = G.dist (γ 0) (γ k) ∧ (G.dist (γ j) q : ℝ) ≤ R
/-- Connectivity of the arc graph `A(S_{0,n+1}, p)` for `n ≥ 3` (Hatcher 1991, Thm 1; Futer–Schleimer, arXiv:1108.5748v2, Definition 1.2 and the paragraph on the preferred puncture immediately following it). -/
def ArcGraphConnected : Prop := ∀ n : ℕ, 3 ≤ n → (ArcGraph n).Connected
/-- Hyperbolization of pseudo-Anosov mapping tori (Thurston 1986/1998, arXiv:math/9801045). -/
def ThurstonMappingTorusHyperbolic : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ f : {f : PuncturedSphere n ≃ₜ PuncturedSphere n // IsOrientPresFixInf f}, IsPseudoAnosov (Quot.mk _ f) → IsHyperbolic (BraidMappingTorus f.1)
/-- Existence of an embedded preferred cusp satisfying strict area and height lower bounds from Futer–Schleimer (2014, arXiv:1108.5748, Thm 1.5). -/
def FuterSchleimerCuspHeight : Prop :=
  ∀ n : ℕ, 3 ≤ n → ∀ (f : {f : PuncturedSphere n ≃ₜ PuncturedSphere n // IsOrientPresFixInf f}) (v₀ : Arc n),
    IsPseudoAnosov (Quot.mk _ f) → IsHyperbolic (BraidMappingTorus f.1) →
    ∃ (Γ : Subgroup (Equiv.Perm H3)) (v : ℝ) (ω₁ ω₂ : ℂ) (h : ℝ) (e : BraidMappingTorus f.1 ≃ₜ MulAction.orbitRel.Quotient Γ H3),
      IsHyperbolicGroup Γ ∧ HasCovolume Γ v ∧ IsPreferredCusp f.1 Γ ω₁ ω₂ h e ∧
      stableTransLen (ArcGraph n) (modActArc (Quot.mk _ f)) v₀ / (450 * ((n - 1 : ℕ) : ℝ) ^ 4) < cuspArea ω₁ ω₂ h ∧
      stableTransLen (ArcGraph n) (modActArc (Quot.mk _ f)) v₀ / (536 * ((n - 1 : ℕ) : ℝ) ^ 4) < cuspHeight ω₁ ω₂ h
/-- Long-slope Dehn filling volume lower bound (Futer–Kalfagianni–Purcell 2008, arXiv:math/0612138, Thm 1.1). -/
def FKPLongDehnFilling : Prop :=
  ∀ (n : ℕ) (w : BraidWord n) (Γ : Subgroup (Equiv.Perm H3)) (v : ℝ) (ω₁ ω₂ : ℂ) (h : ℝ) (a b : ℤ) (ℓ : ℝ),
    IsHyperbolicGroup Γ → HasCovolume Γ v → IsDehnFillingOfCusp (S3Compl (closedBraid w)) {x | x.1 ∈ braidAxis} Γ ω₁ ω₂ h a b →
    2 * Real.pi < ℓ → ℓ ≤ cuspSlopeLen (a * ω₁ + b * ω₂) h →
    IsHyperbolic (S3Compl (closedBraid w)) ∧ (1 - (2 * Real.pi / ℓ) ^ 2) ^ ((3 : ℝ) / 2) * v ≤ vol (S3Compl (closedBraid w))
/-- Schreier–Birman–Menasco 3-braid conjugacy normal form (Futer–Kalfagianni–Purcell 2010, arXiv:0808.2716, Thm 5.1). -/
def FKPThreeBraidNormalForm : Prop := ∀ β : BraidGroup 3, (∃ k s p q, IsGeneric3Braid β k s p q) ∨ IsNonGeneric3Braid β
/-- Non-generic 3-braids have non-hyperbolic closures (Futer–Kalfagianni–Purcell 2010, arXiv:0808.2716, Thm 5.5). -/
def FKPThreeBraidHyperbolic : Prop := ∀ w : BraidWord 3, IsHyperbolic (S3Compl (closedBraid w)) → ¬ IsNonGeneric3Braid (braidOf w)
/-- Volume upper bound `vol(cl(w)) < 4 v₈ s` for generic hyperbolic 3-braids (Futer–Kalfagianni–Purcell 2010, arXiv:0808.2716, Thm 5.6). -/
def FKPThreeBraidVolume : Prop :=
  ∀ (w : BraidWord 3) (k : ℤ) (s : ℕ) (p q : Fin s → ℕ), IsHyperbolic (S3Compl (closedBraid w)) → IsGeneric3Braid (braidOf w) k s p q → vol (S3Compl (closedBraid w)) < 4 * vOct * s
/-- Non-hyperbolicity of `(2, k)` torus knots, including the unknot `k = ±1` (Thurston 1982, Bull. AMS 6, Cor. 2.5). -/
def TorusKnot2NonHyperbolic : Prop := ∀ k : ℤ, Odd k → ¬ IsHyperbolic (S3Compl (closedBraid (torusBraid2 k)))
/-- Artin's presentation `π₁(S³ \ K) ≅ ⟨x₁, …, xₙ | w(xⱼ) = xⱼ⟩` of the group of a knot `K` that is the closure of a braid word `w` (Artin 1925; Birman 1974, Thm 2.2). -/
def ArtinBraidGroupPresentation : Prop :=
  ∀ (n : ℕ) (w : BraidWord n), IsSingleCycle (wordPerm w) → ∀ x : S3Compl (Set.range (closedBraidKnotMap w)),
    Nonempty (FundamentalGroup (S3Compl (Set.range (closedBraidKnotMap w))) x ≃* PresentedGroup (artinRels w))
/-- Equal elements of Artin's presented braid group `Bₙ` have ambiently isotopic geometric closures (Artin 1925; Birman 1974, Thm 1.8; Kassel–Turaev 2008, Ch. 1–2). -/
def ArtinBraidClosureInvariance : Prop :=
  ∀ (n : ℕ) (w₁ w₂ : BraidWord n), braidOf w₁ = braidOf w₂ →
    ∃ H : unitInterval → (S3 ≃ₜ S3), Continuous (fun p : unitInterval × S3 => H p.1 p.2) ∧ Continuous (fun p : unitInterval × S3 => (H p.1).symm p.2) ∧
      H 0 = Homeomorph.refl S3 ∧ H 1 '' closedBraid w₁ = closedBraid w₂ ∧
      (IsSingleCycle (wordPerm w₁) → ∃ φ : Circle ≃ₜ Circle, IsOrientPresCircle φ ∧ ∀ z : Circle, H 1 (closedBraidKnotMap w₁ z) = closedBraidKnotMap w₂ (φ z))
/-- Positive Markov stabilization `w ↦ w · σₙ` preserves the oriented knot isotopy class (Markov 1936; Birman 1974, Thm 2.3; Kassel–Turaev 2008, Ch. 2). -/
def MarkovBraidStabilization : Prop :=
  ∀ (n : ℕ) (hn : 1 ≤ n) (w : BraidWord n), IsSingleCycle (wordPerm w) →
    OrientedAmbientIsotopic (closedBraidKnotMap w)
      (closedBraidKnotMap (n := n + 1) ((w.map fun x => (⟨x.1.val, Nat.lt_of_lt_pred x.1.isLt⟩, x.2)) ++ [(⟨n - 1, Nat.sub_lt hn zero_lt_one⟩, true)]))
/-- Ambient isotopy invariance of the Jones–Ocneanu HOMFLY braid polynomial `homflyBraid` (Jones 1987, Ann. of Math. 126, Thm 6.2 & §10). -/
def HOMFLYIsotopyInvariance : Prop :=
  ∀ (n₁ n₂ : ℕ) (w₁ : BraidWord n₁) (w₂ : BraidWord n₂), IsSingleCycle (wordPerm w₁) → IsSingleCycle (wordPerm w₂) →
    OrientedAmbientIsotopic (closedBraidKnotMap w₁) (closedBraidKnotMap w₂) → homflyBraid w₁ = homflyBraid w₂
/-- Markov's theorem for knots: braid words whose closures are the same oriented knot are joined by finitely many Markov moves and their inverses (Markov 1936; Birman 1974, Thm 2.3; Kassel–Turaev 2008, Ch. 2). -/
def MarkovTheorem : Prop :=
  ∀ (n₁ n₂ : ℕ) (w₁ : BraidWord n₁) (w₂ : BraidWord n₂), IsSingleCycle (wordPerm w₁) → IsSingleCycle (wordPerm w₂) →
    OrientedAmbientIsotopic (closedBraidKnotMap w₁) (closedBraidKnotMap w₂) → Relation.EqvGen MarkovMove ⟨n₁, w₁⟩ ⟨n₂, w₂⟩
/-- For a positive n-strand braid word w closing to a knot K, `2 g(K) + n = |w| + 1` (Stallings 1978, Thm 2). -/
def StallingsPositiveBraidGenus : Prop :=
  ∀ (n : ℕ) (w : BraidWord n), IsPositiveWord w → IsSingleCycle (wordPerm w) → 2 * seifertGenus (closedBraidKnotMap w) + n = w.length + 1
/-- Unknotting number equals genus for knots that are positive braid closures: `u ≤ g` (Rudolph 1983; Kegel et al. 2024, arXiv:2312.07339v2, Thm 1.2) and `u ≥ g` (Rudolph 1993). -/
def KegelPositiveBraidUnknotting : Prop :=
  ∀ (n : ℕ) (w : BraidWord n), IsPositiveWord w → IsSingleCycle (wordPerm w) → unknottingNumber (closedBraidKnotMap w) = seifertGenus (closedBraidKnotMap w)
/-- Braid index of positive braids divisible by a full twist `Δ²` (Franks–Williams 1987, Trans. AMS 303, Cor. 2.4). -/
def FranksWilliamsBraidIndex : Prop :=
  ∀ (n : ℕ) (w : BraidWord n), IsPositiveWord w → IsSingleCycle (wordPerm w) →
    (∃ w' : BraidWord n, IsPositiveWord w' ∧ braidOf w = fullTwist n * braidOf w') → braidIndex (closedBraidKnotMap w) = n

/-! ## 6. The five compared theorems -/

/-- **(A) Kernel principle.** For `n ≥ 3`, finitely many (`r ≥ 0`) normal subgroups `Nᵢ` of `Bₙ`, none contained in
the centre, and `β ∈ Bₙ`, there are `c, C > 0`, `k₀`, and pure braids `h_k ∈ ⋂ Nᵢ` of exponent sum `0` and word
length `≤ C k` such that for all `k ≥ k₀` and `m ∈ ℤ` the closure `cl(h_k β Δ^{2m})` is hyperbolic of volume `≥ c k`.
The hypotheses `h…` are published theorems of Section 5. -/
theorem kernel_principle_A
    (hMostow : MostowPrasadRigidity) (hBr : BirmanBraidMappingClass) (hCtr : BraidGroupCenter) (hFill : BraidAxisDehnFilling)
    (hPMF : ThurstonPMFCompactHausdorff) (hEmb : ThurstonCurveEmbeddingPMF) (hDyn : NielsenThurstonDynamics)
    (hUE : PseudoAnosovUniqueErgodicity) (hTw : DehnTwistConvergence) (hPA : ThurstonPennerPseudoAnosov)
    (hFaith : FarbMargalitCurveFaithful) (hSlopes : FourPuncturedSphereSlopes) (hPSL2 : FourPuncturedSpherePSL2)
    (hMM1 : MasurMinskyHyperbolic) (hMM2 : MasurMinskyPositiveTranslation) (hKl : KlarreichBoundary)
    (hBH : BridsonHaefligerQuasiGeodesic) (hArcConn : ArcGraphConnected)
    (hHyp : ThurstonMappingTorusHyperbolic) (hFS : FuterSchleimerCuspHeight) (hFKP1 : FKPLongDehnFilling) :
    ∀ (n : ℕ), 3 ≤ n → ∀ (r : ℕ) (N : Fin r → Subgroup (BraidGroup n)),
      (∀ i, (N i).Normal) → (∀ i, ¬ (N i ≤ Subgroup.center (BraidGroup n))) →
    ∀ β : BraidGroup n, ∃ (c C : ℝ) (k₀ : ℕ) (h : ℕ → BraidGroup n), 0 < c ∧ 0 < C ∧
      (∀ k : ℕ, IsPureBraid (h k) ∧ (∀ i, h k ∈ N i) ∧ HasExpSum (h k) 0 ∧ (wordLength (h k) : ℝ) ≤ C * k) ∧
      ∀ k ≥ k₀, ∀ m : ℤ, ∀ w : BraidWord n, braidOf w = h k * β * (fullTwist n) ^ m →
        IsHyperbolic (S3Compl (closedBraid w)) ∧ c * k ≤ vol (S3Compl (closedBraid w)) := by sorry
/-- **(B) Sharp dichotomy.** Let `Q` be a finite set of roots of unity without `1` and `-1`, `v ≥ 0`, `R` and `F` finite
families of ribbon pairs and of finite groups, and an integer `b ≥ 1`. Bounded hyperbolic volume on every fibre of the joint
invariant `I` on knots of braid index `≤ b`, bounded volume on the fibre of the unknot, and
`b ≤ 2 ∨ (b = 3 ∧ ∃ q ∈ Q, q² = -1)` are equivalent. If `b = 3` and some `q ∈ Q` has `q² = -1`, every hyperbolic knot `K`
of braid index `3` has `vol(K) < 15.3 log(det(K) + 2)`. If no `q ∈ Q` has `q² = -1` and `b ≥ 3`, every nonempty fibre is
unbounded. If some `q ∈ Q` has `q² = -1` and `b ≥ 4`, the fibre of every knot of braid index `≤ 4` is unbounded.
The hypotheses `h…` are published theorems of Section 5. -/
theorem sharp_volume_dichotomy_B
    (hMostow : MostowPrasadRigidity) (hBr : BirmanBraidMappingClass) (hCtr : BraidGroupCenter) (hFill : BraidAxisDehnFilling)
    (hPMF : ThurstonPMFCompactHausdorff) (hEmb : ThurstonCurveEmbeddingPMF) (hDyn : NielsenThurstonDynamics)
    (hUE : PseudoAnosovUniqueErgodicity) (hTw : DehnTwistConvergence) (hPA : ThurstonPennerPseudoAnosov)
    (hFaith : FarbMargalitCurveFaithful) (hSlopes : FourPuncturedSphereSlopes) (hPSL2 : FourPuncturedSpherePSL2)
    (hMM1 : MasurMinskyHyperbolic) (hMM2 : MasurMinskyPositiveTranslation) (hKl : KlarreichBoundary)
    (hBH : BridsonHaefligerQuasiGeodesic) (hArcConn : ArcGraphConnected)
    (hHyp : ThurstonMappingTorusHyperbolic) (hFS : FuterSchleimerCuspHeight) (hFKP1 : FKPLongDehnFilling)
    (hNF : FKPThreeBraidNormalForm) (hHyp3 : FKPThreeBraidHyperbolic) (hVol3 : FKPThreeBraidVolume)
    (hTorus : TorusKnot2NonHyperbolic) (hArtin : ArtinBraidGroupPresentation)
    (hArtinCl : ArtinBraidClosureInvariance) (hMarkov : MarkovBraidStabilization) (hHomfly : HOMFLYIsotopyInvariance) (hMk : MarkovTheorem) :
    ∀ (Q : Finset ℂ), (∀ q ∈ Q, IsRootOfUnity q ∧ q ≠ 1 ∧ q ≠ -1) →
    ∀ (v rR rF : ℕ) (R : Fin rR → RibbonPair) (F : Fin rF → FiniteGroup) (b : ℕ), 1 ≤ b →
      let hypBdd := HasBoundedVal (fun K => IsHyperbolic (S3Compl (Set.range K))) (fun K => vol (S3Compl (Set.range K)))
      ((∀ J, IsOrientedKnot J → braidIndex J ≤ b → hypBdd (invariantFibre Q v R F b J)) ↔ hypBdd (invariantFibre Q v R F b unknot)) ∧
      (hypBdd (invariantFibre Q v R F b unknot) ↔ (b ≤ 2 ∨ (b = 3 ∧ ∃ q ∈ Q, q ^ 2 = -1))) ∧
      ((b = 3 ∧ ∃ q ∈ Q, q ^ 2 = -1) → ∀ K, IsOrientedKnot K → braidIndex K = 3 → IsHyperbolic (S3Compl (Set.range K)) →
        vol (S3Compl (Set.range K)) < (153 / 10 : ℝ) * Real.log ((knotDet K : ℝ) + 2)) ∧
      ((∀ q ∈ Q, q ^ 2 ≠ -1) → 3 ≤ b → ∀ J, IsOrientedKnot J → braidIndex J ≤ b → ¬ hypBdd (invariantFibre Q v R F b J)) ∧
      ((∃ q ∈ Q, q ^ 2 = -1) → 4 ≤ b → ∀ J, IsOrientedKnot J → braidIndex J ≤ 4 → ¬ hypBdd (invariantFibre Q v R F b J)) := by sorry
/-- **(C) Positive witnesses.** Let `S` be a finite set of roots of unity, `J` a knot, and an integer `n ≥ max(3, b(J))`. Suppose
`-1 ∉ S`, or `n ≥ 5` is odd, or `n = 4` and `J` is the unknot. Then there are `c > 0` and hyperbolic knots `K_j`,
closures of positive braids and of braid index exactly `n`, with `V_{K_j}(z) = V_J(z)` for `z ∈ S`,
`u(K_j) = g(K_j) → ∞`, and `vol(K_j) ≥ c g(K_j)`. The hypotheses `h…` are published theorems of Section 5. -/
theorem positive_braid_witnesses_C
    (hMostow : MostowPrasadRigidity) (hBr : BirmanBraidMappingClass) (hCtr : BraidGroupCenter) (hFill : BraidAxisDehnFilling)
    (hPMF : ThurstonPMFCompactHausdorff) (hEmb : ThurstonCurveEmbeddingPMF) (hDyn : NielsenThurstonDynamics)
    (hUE : PseudoAnosovUniqueErgodicity) (hTw : DehnTwistConvergence) (hPA : ThurstonPennerPseudoAnosov)
    (hFaith : FarbMargalitCurveFaithful) (hSlopes : FourPuncturedSphereSlopes) (hPSL2 : FourPuncturedSpherePSL2)
    (hMM1 : MasurMinskyHyperbolic) (hMM2 : MasurMinskyPositiveTranslation) (hKl : KlarreichBoundary)
    (hBH : BridsonHaefligerQuasiGeodesic) (hArcConn : ArcGraphConnected)
    (hHyp : ThurstonMappingTorusHyperbolic) (hFS : FuterSchleimerCuspHeight) (hFKP1 : FKPLongDehnFilling)
    (hArtinCl : ArtinBraidClosureInvariance) (hMarkov : MarkovBraidStabilization)
    (hHomfly : HOMFLYIsotopyInvariance) (hGenus : StallingsPositiveBraidGenus) (hUnk : KegelPositiveBraidUnknotting) (hFW : FranksWilliamsBraidIndex) :
    ∀ (S : Finset ℂ), (∀ z ∈ S, IsRootOfUnity z) → ∀ (J : Circle → S3), IsOrientedKnot J →
    ∀ (n : ℕ), max 3 (braidIndex J) ≤ n →
      ((-1 : ℂ) ∉ S ∨ (5 ≤ n ∧ Odd n) ∨ (n = 4 ∧ OrientedAmbientIsotopic J unknot)) →
      ∃ (c : ℝ) (K : ℕ → (Circle → S3)), 0 < c ∧
        (∀ j : ℕ, IsOrientedKnot (K j) ∧ IsHyperbolic (S3Compl (Set.range (K j))) ∧
          (∃ (m : ℕ) (w : BraidWord m), IsPositiveWord w ∧ IsSingleCycle (wordPerm w) ∧
            OrientedAmbientIsotopic (K j) (closedBraidKnotMap w)) ∧
          braidIndex (K j) = n ∧ (∀ z ∈ S, jonesEvalKnot (K j) z = jonesEvalKnot J z) ∧
          unknottingNumber (K j) = seifertGenus (K j) ∧ c * (seifertGenus (K j) : ℝ) ≤ vol (S3Compl (Set.range (K j)))) ∧
        Filter.Tendsto (fun j => seifertGenus (K j)) Filter.atTop Filter.atTop := by sorry
/-- **(D) Whole Alexander polynomial.** On knots of braid index `≤ b`, every fibre of `Δ_K` has bounded hyperbolic volume
if `b ≤ 3`, and every nonempty fibre is unbounded if `b ≥ 5`. If `b = 4` and some nonempty fibre is bounded, then the
unreduced Burau representation of `B₄` is faithful. The hypotheses `h…` are published theorems of Section 5. -/
theorem whole_alexander_dichotomy_D
    (hMostow : MostowPrasadRigidity) (hBr : BirmanBraidMappingClass) (hCtr : BraidGroupCenter) (hFill : BraidAxisDehnFilling)
    (hPMF : ThurstonPMFCompactHausdorff) (hEmb : ThurstonCurveEmbeddingPMF) (hDyn : NielsenThurstonDynamics)
    (hUE : PseudoAnosovUniqueErgodicity) (hTw : DehnTwistConvergence) (hPA : ThurstonPennerPseudoAnosov)
    (hFaith : FarbMargalitCurveFaithful) (hSlopes : FourPuncturedSphereSlopes) (hPSL2 : FourPuncturedSpherePSL2)
    (hMM1 : MasurMinskyHyperbolic) (hMM2 : MasurMinskyPositiveTranslation) (hKl : KlarreichBoundary)
    (hBH : BridsonHaefligerQuasiGeodesic) (hArcConn : ArcGraphConnected)
    (hHyp : ThurstonMappingTorusHyperbolic) (hFS : FuterSchleimerCuspHeight) (hFKP1 : FKPLongDehnFilling)
    (hNF : FKPThreeBraidNormalForm) (hHyp3 : FKPThreeBraidHyperbolic) (hVol3 : FKPThreeBraidVolume)
    (hTorus : TorusKnot2NonHyperbolic) (hArtinCl : ArtinBraidClosureInvariance)
    (hMarkov : MarkovBraidStabilization) (hHomfly : HOMFLYIsotopyInvariance) :
    ∀ (b : ℕ),
      let hypBdd := HasBoundedVal (fun K => IsHyperbolic (S3Compl (Set.range K))) (fun K => vol (S3Compl (Set.range K)))
      (b ≤ 3 → ∀ J, IsOrientedKnot J → braidIndex J ≤ b → hypBdd (alexanderFibre b J)) ∧
      (5 ≤ b → ∀ J, IsOrientedKnot J → braidIndex J ≤ b → ¬ hypBdd (alexanderFibre b J)) ∧
      (b = 4 → (∃ J, IsOrientedKnot J ∧ braidIndex J ≤ 4 ∧ hypBdd (alexanderFibre 4 J)) →
        ∀ β : BraidGroup 4, (∃ w : BraidWord 4, braidOf w = β ∧ burauWordMat w = 1) → β = 1) := by sorry
/-- **Main combined theorem**: parts (A), (B), (C), and (D) together, under the 33 published theorems of Section 5. -/
theorem braid_normal_subgroups_volume_dichotomy
    (hMostow : MostowPrasadRigidity) (hBr : BirmanBraidMappingClass) (hCtr : BraidGroupCenter) (hFill : BraidAxisDehnFilling)
    (hPMF : ThurstonPMFCompactHausdorff) (hEmb : ThurstonCurveEmbeddingPMF) (hDyn : NielsenThurstonDynamics)
    (hUE : PseudoAnosovUniqueErgodicity) (hTw : DehnTwistConvergence) (hPA : ThurstonPennerPseudoAnosov)
    (hFaith : FarbMargalitCurveFaithful) (hSlopes : FourPuncturedSphereSlopes) (hPSL2 : FourPuncturedSpherePSL2)
    (hMM1 : MasurMinskyHyperbolic) (hMM2 : MasurMinskyPositiveTranslation) (hKl : KlarreichBoundary)
    (hBH : BridsonHaefligerQuasiGeodesic) (hArcConn : ArcGraphConnected)
    (hHyp : ThurstonMappingTorusHyperbolic) (hFS : FuterSchleimerCuspHeight) (hFKP1 : FKPLongDehnFilling)
    (hNF : FKPThreeBraidNormalForm) (hHyp3 : FKPThreeBraidHyperbolic) (hVol3 : FKPThreeBraidVolume)
    (hTorus : TorusKnot2NonHyperbolic) (hArtin : ArtinBraidGroupPresentation)
    (hArtinCl : ArtinBraidClosureInvariance) (hMarkov : MarkovBraidStabilization) (hHomfly : HOMFLYIsotopyInvariance)
    (hMk : MarkovTheorem) (hGenus : StallingsPositiveBraidGenus) (hUnk : KegelPositiveBraidUnknotting) (hFW : FranksWilliamsBraidIndex) :
    let hypBdd := HasBoundedVal (fun K => IsHyperbolic (S3Compl (Set.range K))) (fun K => vol (S3Compl (Set.range K)))
    (∀ (n : ℕ), 3 ≤ n → ∀ (r : ℕ) (N : Fin r → Subgroup (BraidGroup n)),
      (∀ i, (N i).Normal) → (∀ i, ¬ (N i ≤ Subgroup.center (BraidGroup n))) →
      ∀ β : BraidGroup n, ∃ (c C : ℝ) (k₀ : ℕ) (h : ℕ → BraidGroup n), 0 < c ∧ 0 < C ∧
        (∀ k : ℕ, IsPureBraid (h k) ∧ (∀ i, h k ∈ N i) ∧ HasExpSum (h k) 0 ∧ (wordLength (h k) : ℝ) ≤ C * k) ∧
        ∀ k ≥ k₀, ∀ m : ℤ, ∀ w : BraidWord n, braidOf w = h k * β * (fullTwist n) ^ m →
          IsHyperbolic (S3Compl (closedBraid w)) ∧ c * k ≤ vol (S3Compl (closedBraid w))) ∧
    (∀ (Q : Finset ℂ), (∀ q ∈ Q, IsRootOfUnity q ∧ q ≠ 1 ∧ q ≠ -1) →
      ∀ (v rR rF : ℕ) (R : Fin rR → RibbonPair) (F : Fin rF → FiniteGroup) (b : ℕ), 1 ≤ b →
        ((∀ J, IsOrientedKnot J → braidIndex J ≤ b → hypBdd (invariantFibre Q v R F b J)) ↔ hypBdd (invariantFibre Q v R F b unknot)) ∧
        (hypBdd (invariantFibre Q v R F b unknot) ↔ (b ≤ 2 ∨ (b = 3 ∧ ∃ q ∈ Q, q ^ 2 = -1))) ∧
        ((b = 3 ∧ ∃ q ∈ Q, q ^ 2 = -1) → ∀ K, IsOrientedKnot K → braidIndex K = 3 → IsHyperbolic (S3Compl (Set.range K)) →
          vol (S3Compl (Set.range K)) < (153 / 10 : ℝ) * Real.log ((knotDet K : ℝ) + 2)) ∧
        ((∀ q ∈ Q, q ^ 2 ≠ -1) → 3 ≤ b → ∀ J, IsOrientedKnot J → braidIndex J ≤ b → ¬ hypBdd (invariantFibre Q v R F b J)) ∧
        ((∃ q ∈ Q, q ^ 2 = -1) → 4 ≤ b → ∀ J, IsOrientedKnot J → braidIndex J ≤ 4 → ¬ hypBdd (invariantFibre Q v R F b J))) ∧
    (∀ (S : Finset ℂ), (∀ z ∈ S, IsRootOfUnity z) → ∀ (J : Circle → S3), IsOrientedKnot J →
      ∀ (n : ℕ), max 3 (braidIndex J) ≤ n →
        ((-1 : ℂ) ∉ S ∨ (5 ≤ n ∧ Odd n) ∨ (n = 4 ∧ OrientedAmbientIsotopic J unknot)) →
        ∃ (c : ℝ) (K : ℕ → (Circle → S3)), 0 < c ∧
          (∀ j : ℕ, IsOrientedKnot (K j) ∧ IsHyperbolic (S3Compl (Set.range (K j))) ∧
            (∃ (m : ℕ) (w : BraidWord m), IsPositiveWord w ∧ IsSingleCycle (wordPerm w) ∧
              OrientedAmbientIsotopic (K j) (closedBraidKnotMap w)) ∧
            braidIndex (K j) = n ∧ (∀ z ∈ S, jonesEvalKnot (K j) z = jonesEvalKnot J z) ∧
            unknottingNumber (K j) = seifertGenus (K j) ∧ c * (seifertGenus (K j) : ℝ) ≤ vol (S3Compl (Set.range (K j)))) ∧
          Filter.Tendsto (fun j => seifertGenus (K j)) Filter.atTop Filter.atTop) ∧
    (∀ (b : ℕ),
      (b ≤ 3 → ∀ J, IsOrientedKnot J → braidIndex J ≤ b → hypBdd (alexanderFibre b J)) ∧
      (5 ≤ b → ∀ J, IsOrientedKnot J → braidIndex J ≤ b → ¬ hypBdd (alexanderFibre b J)) ∧
      (b = 4 → (∃ J, IsOrientedKnot J ∧ braidIndex J ≤ 4 ∧ hypBdd (alexanderFibre 4 J)) →
        ∀ β : BraidGroup 4, (∃ w : BraidWord 4, braidOf w = β ∧ burauWordMat w = 1) → β = 1)) := by sorry

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid
