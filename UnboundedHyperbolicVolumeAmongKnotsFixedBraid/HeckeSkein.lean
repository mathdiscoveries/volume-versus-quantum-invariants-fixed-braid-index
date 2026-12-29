/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import UnboundedHyperbolicVolumeAmongKnotsFixedBraid.TLHecke

/-!
# The Ocneanu trace at `a = 1` from the skein relation

Let `E` be a ring homomorphism from `HomflyRing` to a commutative ring `K` that sends `a` and `a⁻¹` to `1`. Let
`T m : B_{m+1} → K` be functions with the skein relation `σᵢ - σᵢ⁻¹ = E(z)`, with `T(xy) = T(yx)` and `T 0 1 = 1`, that
vanish on the braids that split off the first strand and do not change when a strand is added in front with the crossing
`σ₁`. Then `T m` is the Ocneanu trace evaluated by `E` (`eval_ocneanuTrace`). `BurauTrace` applies this to the minor of
`Ψ(w) - 1` without the first row and column, multiplied by a sign and a power of `s`, where `t = s⁻²`.
1. The skein relation makes right translation an action of the Hecke algebra, so the values on the words `tlPermWord`
   of the permutations determine the function.
2. On these words the listed properties give the recursion that defines `ocneanuTrace`.
-/

@[expose] public section

namespace UnboundedHyperbolicVolumeAmongKnotsFixedBraid

open scoped Classical

section skein
variable {K : Type*} [CommRing K]

/-- The functions on `Bₙ` with the skein relation of the Hecke algebra. -/
private def skeinFun (z : K) (n : ℕ) : Submodule K (BraidGroup n → K) where
  carrier := {φ | ∀ u v i, φ (u * sigma i * v) = φ (u * (sigma i)⁻¹ * v) + z * φ (u * v)}
  add_mem' {φ ψ} hφ hψ u v i := by simp only [Pi.add_apply]; rw [hφ, hψ]; ring
  zero_mem' u v i := by simp
  smul_mem' c φ hφ u v i := by simp only [Pi.smul_apply, smul_eq_mul]; rw [hφ]; ring

/-- Right translation of the functions with the skein relation. -/
private def skeinShift (z : K) (n : ℕ) : BraidGroup n →* Module.End K (skeinFun z n) where
  toFun a :=
    { toFun := fun φ => ⟨fun x => φ.1 (x * a), fun u v i => by
        simpa only [mul_assoc] using φ.2 u (v * a) i⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by ext φ x; exact congrArg φ.1 (mul_one x)
  map_mul' a b := by ext φ x; exact congrArg φ.1 (mul_assoc x a b).symm

private lemma skein_permWord_mul (z : K) {n : ℕ} {φ : BraidGroup n → K} (hφ : φ ∈ skeinFun z n)
    (π : Equiv.Perm (Fin n)) (i : Fin (n - 1)) (y : BraidGroup n) :
    φ (heckeGenWord sigma (tlPermWord n π) * sigma i * y) =
      φ (heckeGenWord sigma (tlPermWord n (π * adjSwap i)) * y) +
        if π ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ < π ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ then
          z * φ (heckeGenWord sigma (tlPermWord n π) * y) else 0 := by
  have hw : ∀ w, heckeGenWord (fun i => skeinShift z n (sigma i)) w = skeinShift z n (heckeGenWord sigma w) := by
    intro w; simp [heckeGenWord, map_list_prod, List.map_map, Function.comp_def]
  have h := heckeGenWord_permWord_mul z n (fun i => skeinShift z n (sigma i))
    (fun i => by
      ext ψ x
      have h1 := ψ.2 x (sigma i) i
      rw [mul_assoc x (sigma i)⁻¹, inv_mul_cancel, mul_one] at h1
      exact h1)
    (fun i j hij => by simp only [← map_mul]; rw [sigma_braid_rel i j hij])
    (fun i j hij => by simp only [← map_mul]; rw [sigma_comm_rel i j hij]) π i
  simp only [hw, ← map_mul] at h
  have h1 := congrArg (fun f : Module.End K (skeinFun z n) => (f (skeinShift z n y ⟨φ, hφ⟩)).1 1) h
  have hs : ∀ a, (skeinShift z n a (skeinShift z n y ⟨φ, hφ⟩)).1 1 = φ (a * y) := fun a =>
    congrArg φ (by rw [one_mul])
  split_ifs at h1 ⊢
  · refine (hs _).symm.trans (h1.trans ?_)
    exact congrArg₂ (· + ·) (hs _) (congrArg (z * ·) (hs _))
  · refine (hs _).symm.trans (h1.trans ?_)
    exact congrArg₂ (· + ·) (hs _) rfl

/-- The Hecke algebra computes every function with the skein relation from its values on the words `tlPermWord`. -/
private lemma skein_heckeWord (E : HomflyRing →+* K) {n : ℕ} {φ : BraidGroup n → K}
    (hφ : φ ∈ skeinFun (E (LaurentPolynomial.T 1)) n) (w : BraidWord n) (v : Equiv.Perm (Fin n) → HomflyRing)
    (y : BraidGroup n) :
    ∑ π, E (heckeWord v w π) * φ (heckeGenWord sigma (tlPermWord n π) * y) =
      ∑ π, E (v π) * φ (heckeGenWord sigma (tlPermWord n π) * (braidOf w * y)) := by
  set z := E (LaurentPolynomial.T 1) with hz
  induction w generalizing v with
  | nil => simp [heckeWord, braidOf_nil]
  | cons x rest ih =>
    rw [heckeWord, List.foldl_cons, ← heckeWord, ih, braidOf_cons]
    simp only [mul_assoc]
    set y' := braidOf rest * y
    obtain ⟨i, b⟩ := x
    have hbi : Function.Bijective (· * adjSwap i : Equiv.Perm (Fin n) → Equiv.Perm (Fin n)) :=
      (Equiv.mulRight (adjSwap i)).bijective
    have hinv : ∀ π : Equiv.Perm (Fin n), π * adjSwap i * adjSwap i = π := fun π => by
      rw [mul_assoc, show adjSwap i * adjSwap i = 1 from Equiv.swap_mul_self _ _, mul_one]
    have hre : ∑ π, E (v π) * φ (heckeGenWord sigma (tlPermWord n (π * adjSwap i)) * y') =
        ∑ π, E (v (π * adjSwap i)) * φ (heckeGenWord sigma (tlPermWord n π) * y') :=
      Fintype.sum_bijective _ hbi _ _ fun π => by rw [hinv]
    cases b
    · have hneg : ∀ π, φ (heckeGenWord sigma (tlPermWord n π) * ((sigma i)⁻¹ * y')) =
          φ (heckeGenWord sigma (tlPermWord n (π * adjSwap i)) * y') -
            if π ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ < π ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ then
              z * φ (heckeGenWord sigma (tlPermWord n π) * y') else 0 := fun π => by
        have h1 := hφ (heckeGenWord sigma (tlPermWord n π)) y' i
        rw [skein_permWord_mul z hφ π i y'] at h1
        rw [← mul_assoc]
        have hne : π ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ ≠ π ⟨i.val + 1, Nat.succ_lt_of_lt_pred i.isLt⟩ :=
          fun h => by have := congrArg Fin.val (π.injective h); dsimp at this; omega
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [ite_eq_right (not_lt.mpr hlt.le)] at h1; rw [ite_eq_left hlt]
          linear_combination -h1
        · rw [ite_eq_left hgt] at h1; rw [ite_eq_right (not_lt.mpr hgt.le)]
          linear_combination -h1
      simp only [Bool.false_eq_true, ↓reduceIte, hneg, mul_sub, Finset.sum_sub_distrib, hre]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun π _ => ?_
      simp only [heckeStep, Bool.false_eq_true, ↓reduceIte, map_sub, sub_mul]
      congr 1
      split_ifs
      · rw [map_mul, ← hz]; ring
      · simp
    · have hpos : ∀ π, φ (heckeGenWord sigma (tlPermWord n π) * (sigma i * y')) = _ := fun π =>
        (congrArg φ (mul_assoc _ _ _).symm).trans (skein_permWord_mul z hφ π i y')
      simp only [↓reduceIte, hpos, mul_add, Finset.sum_add_distrib, hre]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun π _ => ?_
      simp only [heckeStep, ↓reduceIte, map_add, add_mul]
      congr 1
      split_ifs
      · rw [map_mul, ← hz]; ring
      · simp

/-- The word of the identity is empty. -/
private lemma tlPermWord_one : ∀ k : ℕ, tlPermWord k 1 = []
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    have hdec : Equiv.Perm.decomposeFin' (1 : Equiv.Perm (Fin (m + 2))) = (0, 1) := by
      have hid : (1 : Equiv.Perm (Fin (m + 2))) = Equiv.Perm.decomposeFin'Symm 0 1 := by
        ext z; by_cases hz : z = 0
        · subst hz; simp [Equiv.Perm.decomposeFin'Symm_zero]
        · rcases Fin.exists_succ_eq.mpr hz with ⟨z', rfl⟩
          simp [Equiv.Perm.decomposeFin'Symm_succ]
      rw [hid]; exact Equiv.Perm.decomposeFin'.apply_symm_apply (0, 1)
    have hgen : ∀ q : Fin (m + 2) × Equiv.Perm (Fin (m + 1)),
        Equiv.Perm.decomposeFin' (1 : Equiv.Perm (Fin (m + 2))) = q →
        tlPermWord (m + 2) 1 = descTLIdx (m + 2) q.1.val q.1.isLt ++
          List.map (β := Fin (m + 2 - 1)) shiftTLIdx (tlPermWord (m + 1) q.2) := by
      rintro q rfl; rfl
    refine (hgen _ hdec).trans ?_
    change [] ++ List.map (β := Fin (m + 2 - 1)) shiftTLIdx (tlPermWord (m + 1) 1) = []
    rw [tlPermWord_one (m + 1)]; rfl

/-- Step 2 of the header: on the words `tlPermWord` the listed properties of `T` give the recursion of `ocneanuTrace`
evaluated by `E`. -/
private lemma ocneanuTrace_eq_sum (E : HomflyRing →+* K) (ha : E (LaurentPolynomial.C (LaurentPolynomial.T 1)) = 1)
    (ha' : E (LaurentPolynomial.C (LaurentPolynomial.T (-1))) = 1)
    (T : ∀ m : ℕ, BraidGroup (m + 1) → K) (hT : ∀ m, T m ∈ skeinFun (E (LaurentPolynomial.T 1)) (m + 1))
    (hcomm : ∀ m x y, T m (x * y) = T m (y * x)) (h1 : T 0 1 = 1)
    (hsplit : ∀ m (w : List (Fin (m + 1 - 1))),
      T (m + 1) (heckeGenWord (n := m + 1 + 1) sigma (w.map (β := Fin (m + 1 + 1 - 1)) shiftTLIdx)) = 0)
    (hstab : ∀ m (w : List (Fin (m + 1 - 1))), T (m + 1) (sigma (n := m + 1 + 1) ⟨0, Nat.succ_pos m⟩ *
      heckeGenWord (n := m + 1 + 1) sigma (w.map (β := Fin (m + 1 + 1 - 1)) shiftTLIdx)) = T m (heckeGenWord sigma w)) :
    ∀ (m : ℕ) (v : Equiv.Perm (Fin (m + 1)) → HomflyRing),
      E (ocneanuTrace (m + 1) v) = ∑ π, E (v π) * T m (heckeGenWord sigma (tlPermWord (m + 1) π)) := by
  intro m
  induction m with
  | zero =>
    intro v
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 1))
      (fun π _ hne => absurd (Equiv.ext fun u => Subsingleton.elim (α := Fin 1) _ _) hne)
      (fun h => absurd (Finset.mem_univ _) h), tlPermWord_one, heckeGenWord_nil, h1, mul_one]
    rfl
  | succ m ihm =>
    intro v
    simp only [ocneanuTrace, map_sum]
    refine Finset.sum_congr rfl fun π _ => ?_
    rw [map_mul]
    congr 1
    set pair := Equiv.Perm.decomposeFin' π
    have hword : tlPermWord (m + 2) π = descTLIdx (m + 2) pair.1.val pair.1.isLt ++
        List.map (β := Fin (m + 2 - 1)) shiftTLIdx (tlPermWord (m + 1) pair.2) := rfl
    by_cases hp0 : pair.1.val = 0
    · have hp0' : (Equiv.Perm.decomposeFin' π).1.val = 0 := hp0
      simp only [hp0', ↓reduceIte, map_mul, map_sub, ha, ha', sub_self, zero_mul]
      have hword0 : tlPermWord (m + 2) π = (tlPermWord (m + 1) pair.2).map (β := Fin (m + 2 - 1)) shiftTLIdx := by
        rw [hword]; simp only [hp0, descTLIdx, List.nil_append]
      rw [hword0]; exact (hsplit m _).symm
    · have hp0' : (Equiv.Perm.decomposeFin' π).1.val ≠ 0 := hp0
      simp only [hp0', ↓reduceIte, map_mul, ha', one_mul]
      obtain ⟨r, hr⟩ : ∃ r, pair.1.val = r + 1 := Nat.exists_eq_succ_of_ne_zero hp0
      have hrm : r ≤ m := by have := pair.1.isLt; omega
      have hdesc : ∀ (k : ℕ) (hk : k + 1 < m + 2), descTLIdx (m + 2) (k + 1) hk =
          (descTLIdx (m + 1) k (by omega)).map (β := Fin (m + 2 - 1)) shiftTLIdx ++ [⟨0, by omega⟩] := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro hk
          exact congrArg (List.cons (⟨k + 1, by omega⟩ : Fin (m + 2 - 1))) (ihk (by omega))
      have hword1 : tlPermWord (m + 2) π = (descTLIdx (m + 1) r (by omega)).map (β := Fin (m + 2 - 1)) shiftTLIdx ++
          (⟨0, by omega⟩ :: (tlPermWord (m + 1) pair.2).map (β := Fin (m + 2 - 1)) shiftTLIdx) := by
        rw [hword]; simp only [hr]; rw [hdesc r (by omega), List.append_assoc]; rfl
      have hgens : ∀ (k : ℕ) (hk : k ≤ m), braidOf (descGens m k hk) =
          heckeGenWord (n := m + 1) sigma (descTLIdx (m + 1) k (by omega)) := by
        intro k; induction k with
        | zero => intro _; rfl
        | succ k ihk =>
          intro hk
          rw [descGens, braidOf_cons, ihk (Nat.le_of_succ_le hk)]; rfl
      have hR : T (m + 1) (heckeGenWord sigma (tlPermWord (m + 2) π)) = T m (heckeGenWord sigma
          (tlPermWord (m + 1) pair.2 ++ descTLIdx (m + 1) r (by omega))) := by
        rw [hword1]
        refine (congrArg (T (m + 1)) (heckeGenWord_append sigma _ _)).trans ?_
        rw [hcomm, heckeGenWord_cons, mul_assoc]
        refine Eq.trans ?_ (hstab m _)
        rw [List.map_append]
        exact congrArg (fun x => T (m + 1) (_ * x)) (heckeGenWord_append sigma _ _).symm
      rw [hR, ihm]
      have hsk := skein_heckeWord E (hT m) (descGens m (pair.1.val - 1)
        (Nat.sub_le_of_le_add (Nat.lt_succ_iff.mp pair.1.isLt))) (fun τ => if τ = pair.2 then 1 else 0) 1
      simp only [mul_one] at hsk
      rw [hsk, Finset.sum_eq_single pair.2 (fun τ _ hne => by simp [hne]) (by simp), ite_eq_left rfl, map_one, one_mul,
        heckeGenWord_append]
      congr 2
      simp only [hr, Nat.add_sub_cancel]
      exact hgens r hrm

/-- For a family as in `ocneanuTrace_eq_sum` the value on a braid word is its Ocneanu trace evaluated by `E`. -/
lemma eval_ocneanuTrace (E : HomflyRing →+* K) (ha : E (LaurentPolynomial.C (LaurentPolynomial.T 1)) = 1)
    (ha' : E (LaurentPolynomial.C (LaurentPolynomial.T (-1))) = 1)
    (T : ∀ m : ℕ, BraidGroup (m + 1) → K)
    (hT : ∀ m u v i, T m (u * sigma i * v) = T m (u * (sigma i)⁻¹ * v) + E (LaurentPolynomial.T 1) * T m (u * v))
    (hcomm : ∀ m x y, T m (x * y) = T m (y * x)) (h1 : T 0 1 = 1)
    (hsplit : ∀ m (w : List (Fin (m + 1 - 1))),
      T (m + 1) (heckeGenWord (n := m + 1 + 1) sigma (w.map (β := Fin (m + 1 + 1 - 1)) shiftTLIdx)) = 0)
    (hstab : ∀ m (w : List (Fin (m + 1 - 1))), T (m + 1) (sigma (n := m + 1 + 1) ⟨0, Nat.succ_pos m⟩ *
      heckeGenWord (n := m + 1 + 1) sigma (w.map (β := Fin (m + 1 + 1 - 1)) shiftTLIdx)) = T m (heckeGenWord sigma w))
    (m : ℕ) (w : BraidWord (m + 1)) :
    E (ocneanuTrace (m + 1) (heckeWord (fun π => if π = 1 then 1 else 0) w)) = T m (braidOf w) := by
  rw [ocneanuTrace_eq_sum E ha ha' T hT hcomm h1 hsplit hstab]
  have hsk := skein_heckeWord E (hT m) w (fun τ => if τ = 1 then 1 else 0) 1
  simp only [mul_one] at hsk
  rw [hsk, Finset.sum_eq_single 1 (fun τ _ hne => by simp [hne]) (by simp), ite_eq_left rfl, map_one, one_mul,
    tlPermWord_one, heckeGenWord_nil, one_mul]

end skein

end UnboundedHyperbolicVolumeAmongKnotsFixedBraid
