module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ce Jin, Yael Kirkpatrick, Michał Stawarz,
   Virginia Vassilevska Williams, "Improved Additive Approximation Algorithms for APSP",
   arXiv:2511.04775, https://arxiv.org/abs/2511.04775. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04775.RectMatMulASI
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Positivity

/-!
# Coppersmith–Winograd Tensor, Degeneration, and Multinomial Entropy Helpers

Defines the Coppersmith–Winograd tensor $CW_q$ (`cwTensor`), proves its order-5 border-rank
degeneration `isDegen_cwTensor`, establishes the elementary multinomial mode lower bound for
ternary Shannon entropy (`exp_ternEntropy_le_card_tripleSet`), and provides the finite-group
counting lemmas used by the first-power laser method in `CoppersmithWinogradLaser`.

## Main definitions

* `Papers.arxiv_2511_04775.cwTensor`: the Coppersmith–Winograd tensor $CW_q$.
* `Papers.arxiv_2511_04775.ternEntropy`: ternary Shannon entropy (in nats).

## Main results

* `Papers.arxiv_2511_04775.isDegen_cwTensor`: $CW_q$ has border rank at most $q + 2$ (order 5).
* `Papers.arxiv_2511_04775.exp_ternEntropy_le_card_tripleSet`: multinomial entropy lower bound.
* `Papers.arxiv_2511_04775.restrict_incl_cw`: inclusion-matrix tensor restriction helper.
-/

public section

namespace Papers.arxiv_2511_04775

open Cslib Cslib.Tensor Finset Polynomial

section CWTensor

/-- The Coppersmith–Winograd tensor $CW_q$ on `Fin (q + 2) × Fin (q + 2) × Fin (q + 2)`. -/
@[expose] def cwTensor (K : Type*) [CommRing K] (q : ℕ) :
    Tensor K (Fin (q + 2)) (Fin (q + 2)) (Fin (q + 2)) :=
  fun x y z =>
    if (x.val = 0 ∧ y.val = 0 ∧ z.val = q + 1) ∨
       (x.val = 0 ∧ y.val = q + 1 ∧ z.val = 0) ∨
       (x.val = q + 1 ∧ y.val = 0 ∧ z.val = 0) ∨
       (x.val = 0 ∧ 1 ≤ y.val ∧ y.val ≤ q ∧ y = z) ∨
       (y.val = 0 ∧ 1 ≤ x.val ∧ x.val ≤ q ∧ x = z) ∨
       (z.val = 0 ∧ 1 ≤ x.val ∧ x.val ≤ q ∧ x = y) then 1 else 0

/-- Entrywise formula for `cwTensor K q x y z`. -/
theorem cwTensor_apply (K : Type*) [CommRing K] (q : ℕ) (x y z : Fin (q + 2)) :
    cwTensor K q x y z =
      if (x.val = 0 ∧ y.val = 0 ∧ z.val = q + 1) ∨
         (x.val = 0 ∧ y.val = q + 1 ∧ z.val = 0) ∨
         (x.val = q + 1 ∧ y.val = 0 ∧ z.val = 0) ∨
         (x.val = 0 ∧ 1 ≤ y.val ∧ y.val ≤ q ∧ y = z) ∨
         (y.val = 0 ∧ 1 ≤ x.val ∧ x.val ≤ q ∧ x = z) ∨
         (z.val = 0 ∧ 1 ≤ x.val ∧ x.val ≤ q ∧ x = y) then 1 else 0 := rfl

/-- Block label `0` (index `0`), `1` (indices `1 .. q`), or `2` (index `q + 1`). -/
@[expose] def cwBlk {q : ℕ} (a : Fin (q + 2)) : Fin 3 :=
  if a.val = 0 then 0 else if a.val ≤ q then 1 else 2

/-- Value characterization of `cwBlk`. -/
theorem cwBlk_apply {q : ℕ} (a : Fin (q + 2)) :
    cwBlk a = if a.val = 0 then 0 else if a.val ≤ q then 1 else 2 := rfl

theorem cwBlk_sum_eq_two {K : Type*} [CommRing K] [Nontrivial K] {q : ℕ}
    {x y z : Fin (q + 2)} (h : cwTensor K q x y z ≠ 0) :
    (cwBlk x).val + (cwBlk y).val + (cwBlk z).val = 2 := by
  simp only [cwTensor, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
  rcases h with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ |
    ⟨hx, hy1, hyq, rfl⟩ | ⟨hy, hx1, hxq, rfl⟩ | ⟨hz, hx1, hxq, rfl⟩
  all_goals
    simp only [cwBlk]
    split_ifs <;> simp_all

private theorem ite_one_zero_mul (R : Type*) [Semiring R] (p q : Prop) [Decidable p] [Decidable q] :
    (if p then (1 : R) else 0) * (if q then (1 : R) else 0) = if p ∧ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

private theorem cw_poly_ident {R : Type*} [CommRing R]
    (Q X x0 y0 z0 xm ym zm xL yL zL exy exz eyz : R) :
    (-X * (x0 + xm * X ^ 3)) * (y0 + ym * X ^ 3) * (z0 + zm * X ^ 3) +
      (x0 * (X - Q * X ^ 3) + xL * X ^ 5) * (y0 + yL * X ^ 4) * (z0 + zL * X ^ 4) +
      (Q * (x0 * y0 * z0) * X ^ 3 +
        (x0 * y0 * zm + x0 * ym * z0 + xm * y0 * z0) * X ^ 4 +
        (x0 * ym * eyz + xm * y0 * exz + xm * exy * z0) * X ^ 5 +
        xm * exy * eyz * X ^ 6) =
    X ^ 5 * (x0 * y0 * zL + x0 * yL * z0 + xL * y0 * z0 +
      x0 * ym * eyz + xm * y0 * exz + xm * exy * z0) +
    X ^ 6 * (xm * exy * eyz -
      (x0 * ym * zm + xm * y0 * zm + xm * ym * z0) * X -
      xm * ym * zm * X ^ 4 -
      Q * (x0 * y0 * zL + x0 * yL * z0) * X +
      (x0 * yL * zL * (X ^ 3 - Q * X ^ 5) +
        xL * y0 * zL * X ^ 3 + xL * yL * z0 * X ^ 3 +
        xL * yL * zL * X ^ 7)) := by
  ring

/-- **Order-5 Coppersmith–Winograd degeneration**: `cwTensor K q` has border rank at most `q + 2`
over any commutative ring `K`. -/
theorem isDegen_cwTensor (K : Type*) [CommRing K] (q : ℕ) :
    IsDegen 5 (cwTensor K q) (Tensor.unit (q + 2)) := by
  classical
  let α : Matrix (Fin (q + 2)) (Fin (q + 2)) K[X] := Matrix.of fun ν x =>
    if ν.val = 0 then
      -X * (if x.val = 0 then 1 else if x.val ≤ q then X ^ 3 else 0)
    else if ν.val ≤ q then
      (if x.val = 0 then X else 0) + (if x = ν then X ^ 2 else 0)
    else
      (if x.val = 0 then X - (q : K[X]) * X ^ 3 else 0) + (if x.val = q + 1 then X ^ 5 else 0)
  let β : Matrix (Fin (q + 2)) (Fin (q + 2)) K[X] := Matrix.of fun ν y =>
    if ν.val = 0 then
      (if y.val = 0 then 1 else if y.val ≤ q then X ^ 3 else 0)
    else if ν.val ≤ q then
      (if y.val = 0 then X else 0) + (if y = ν then X ^ 2 else 0)
    else
      (if y.val = 0 then 1 else 0) + (if y.val = q + 1 then X ^ 4 else 0)
  let γ : Matrix (Fin (q + 2)) (Fin (q + 2)) K[X] := Matrix.of fun z ν =>
    if ν.val = 0 then
      (if z.val = 0 then 1 else if z.val ≤ q then X ^ 3 else 0)
    else if ν.val ≤ q then
      (if z.val = 0 then X else 0) + (if z = ν then X ^ 2 else 0)
    else
      (if z.val = 0 then 1 else 0) + (if z.val = q + 1 then X ^ 4 else 0)
  have hunit_map : (Tensor.unit (q + 2) : Tensor K _ _ _).map (C : K →+* K[X]) =
      Tensor.unit (q + 2) := by
    funext i j k
    simp only [Tensor.map, Tensor.unit_apply]
    split_ifs <;> simp
  let ind0 (a : Fin (q + 2)) : K[X] := if a.val = 0 then 1 else 0
  let indm (a : Fin (q + 2)) : K[X] := if 1 ≤ a.val ∧ a.val ≤ q then 1 else 0
  let indL (a : Fin (q + 2)) : K[X] := if a.val = q + 1 then 1 else 0
  let eqI (a b : Fin (q + 2)) : K[X] := if a = b then 1 else 0
  let E : Tensor K[X] (Fin (q + 2)) (Fin (q + 2)) (Fin (q + 2)) := fun x y z =>
    indm x * eqI x y * eqI y z -
      (ind0 x * indm y * indm z + indm x * ind0 y * indm z + indm x * indm y * ind0 z) * X -
      indm x * indm y * indm z * X ^ 4 -
      (q : K[X]) * (ind0 x * ind0 y * indL z + ind0 x * indL y * ind0 z) * X +
      (ind0 x * indL y * indL z * (X ^ 3 - (q : K[X]) * X ^ 5) +
        indL x * ind0 y * indL z * X ^ 3 + indL x * indL y * ind0 z * X ^ 3 +
        indL x * indL y * indL z * X ^ 7)
  refine ⟨α, β, γ, E, ?_⟩
  funext x y z
  change Tensor.restrict α β γ ((Tensor.unit (q + 2)).map C) x y z =
    X ^ 5 * C (cwTensor K q x y z) + X ^ 6 * E x y z
  rw [hunit_map, Tensor.restrict_unit]
  let ν0 : Fin (q + 2) := ⟨0, by omega⟩
  let νL : Fin (q + 2) := ⟨q + 1, by omega⟩
  let mid : Finset (Fin (q + 2)) := Finset.univ.filter fun ν => 1 ≤ ν.val ∧ ν.val ≤ q
  have hsplit : ∑ ν : Fin (q + 2), α ν x * β ν y * γ z ν =
      α ν0 x * β ν0 y * γ z ν0 + α νL x * β νL y * γ z νL +
        ∑ ν ∈ mid, α ν x * β ν y * γ z ν := by
    have hdisj : Disjoint ({ν0, νL} : Finset (Fin (q + 2))) mid := by
      rw [Finset.disjoint_left]
      intro ν hν1 hν2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hν1
      simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and] at hν2
      rcases hν1 with rfl | rfl <;> dsimp [ν0, νL] at hν2 <;> omega
    have hunion : ({ν0, νL} : Finset (Fin (q + 2))) ∪ mid = Finset.univ := by
      ext ν
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mid,
        Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Fin.ext_iff, ν0, νL]
      omega
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_pair (by intro h; simp [ν0, νL] at h)]
  have hmid_card : mid.card = q := by
    let emb : Fin q ↪ Fin (q + 2) :=
      ⟨fun i : Fin q => ⟨i.val + 1, by omega⟩, fun a b h => by
        have hv := congrArg Fin.val h
        dsimp only at hv
        exact Fin.ext (by omega)⟩
    have heq : mid = (Finset.univ : Finset (Fin q)).map emb := by
      ext ν
      simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      refine ⟨fun ⟨h1, h2⟩ => ⟨⟨ν.val - 1, by omega⟩, Fin.ext ?_⟩, fun ⟨i, hi⟩ => ?_⟩
      · change ν.val - 1 + 1 = ν.val; omega
      · subst hi; change 1 ≤ i.val + 1 ∧ i.val + 1 ≤ q; omega
    rw [heq, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have h0m : ∀ a : Fin (q + 2),
      (if a.val = 0 then (1 : K[X]) else if a.val ≤ q then X ^ 3 else 0) =
        ind0 a + indm a * X ^ 3 := fun a => by
    simp only [ind0, indm]
    by_cases h0 : a.val = 0
    · simp only [ite_eq_left h0, ite_eq_right (by omega : ¬ (1 ≤ a.val ∧ a.val ≤ q)), zero_mul,
        add_zero]
    · simp only [ite_eq_right h0, zero_add]
      by_cases hq : a.val ≤ q
      · rw [ite_eq_left hq, ite_eq_left (by omega : 1 ≤ a.val ∧ a.val ≤ q), one_mul]
      · rw [ite_eq_right hq, ite_eq_right (by omega : ¬ (1 ≤ a.val ∧ a.val ≤ q)), zero_mul]
  have hν0 : α ν0 x * β ν0 y * γ z ν0 =
      (-X * (ind0 x + indm x * X ^ 3)) * (ind0 y + indm y * X ^ 3) * (ind0 z + indm z * X ^ 3) := by
    simp only [α, β, γ, Matrix.of_apply, ν0, ite_true, h0m]
  have hνL : α νL x * β νL y * γ z νL =
      (ind0 x * (X - (q : K[X]) * X ^ 3) + indL x * X ^ 5) *
      (ind0 y + indL y * X ^ 4) * (ind0 z + indL z * X ^ 4) := by
    have hne0 : νL.val ≠ 0 := by dsimp [νL]; omega
    have hnotq : ¬ νL.val ≤ q := by dsimp [νL]; omega
    simp only [α, β, γ, Matrix.of_apply, ite_eq_right hne0, ite_eq_right hnotq, ind0, indL]
    split_ifs <;> ring
  have hsum1 : ∀ a : Fin (q + 2), (∑ ν ∈ mid, eqI a ν) = indm a := fun a => by
    simp only [eqI, indm]
    by_cases hm : 1 ≤ a.val ∧ a.val ≤ q
    · have ha : a ∈ mid := by simp [mid, hm]
      rw [ite_eq_left hm, Finset.sum_eq_single a (fun _ _ h => ite_eq_right (Ne.symm h))
        (fun h => absurd ha h), ite_eq_left rfl]
    · rw [ite_eq_right hm]
      exact Finset.sum_eq_zero fun ν hν => ite_eq_right fun h => by
        subst h; simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and] at hν; exact hm hν
  have hsum2 : ∀ a b : Fin (q + 2), (∑ ν ∈ mid, eqI a ν * eqI b ν) = indm a * eqI a b :=
    fun a b => by
    simp only [eqI, indm]
    by_cases hm : 1 ≤ a.val ∧ a.val ≤ q
    · have ha : a ∈ mid := by simp [mid, hm]
      rw [ite_eq_left hm, one_mul, Finset.sum_eq_single a
        (fun _ _ h => by rw [ite_eq_right (Ne.symm h), zero_mul]) (fun h => absurd ha h),
        ite_eq_left rfl, one_mul]
      by_cases hab : a = b
      · rw [ite_eq_left hab, ite_eq_left hab.symm]
      · rw [ite_eq_right hab, ite_eq_right (Ne.symm hab)]
    · rw [ite_eq_right hm, zero_mul]
      exact Finset.sum_eq_zero fun ν hν => by
        rw [ite_eq_right fun h => by
          subst h; simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and] at hν; exact hm hν,
          zero_mul]
  have hsum3 : (∑ ν ∈ mid, eqI x ν * eqI y ν * eqI z ν) = indm x * eqI x y * eqI y z := by
    simp only [eqI, indm]
    by_cases hm : 1 ≤ x.val ∧ x.val ≤ q
    · have hx : x ∈ mid := by simp [mid, hm]
      rw [ite_eq_left hm, one_mul, Finset.sum_eq_single x
        (fun _ _ h => by rw [ite_eq_right (Ne.symm h), zero_mul, zero_mul]) (fun h => absurd hx h),
        ite_eq_left rfl, one_mul]
      by_cases hxy : x = y
      · subst hxy
        rw [ite_eq_left rfl, one_mul, one_mul]
        by_cases hxz : x = z
        · rw [ite_eq_left hxz, ite_eq_left hxz.symm]
        · rw [ite_eq_right hxz, ite_eq_right (Ne.symm hxz)]
      · rw [ite_eq_right (Ne.symm hxy), ite_eq_right hxy, zero_mul, zero_mul]
    · rw [ite_eq_right hm, zero_mul, zero_mul]
      exact Finset.sum_eq_zero fun ν hν => by
        rw [ite_eq_right fun h => by
          subst h; simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and] at hν; exact hm hν,
          zero_mul, zero_mul]
  have hmid : (∑ ν ∈ mid, α ν x * β ν y * γ z ν) =
      (q : K[X]) * (ind0 x * ind0 y * ind0 z) * X ^ 3 +
      (ind0 x * ind0 y * indm z + ind0 x * indm y * ind0 z + indm x * ind0 y * ind0 z) * X ^ 4 +
      (ind0 x * indm y * eqI y z + indm x * ind0 y * eqI x z + indm x * eqI x y * ind0 z) * X ^ 5 +
      (indm x * eqI x y * eqI y z) * X ^ 6 := by
    have hterm : ∀ ν ∈ mid, α ν x * β ν y * γ z ν =
        (ind0 x * ind0 y * ind0 z) * X ^ 3 +
        (ind0 x * ind0 y * eqI z ν + ind0 x * eqI y ν * ind0 z + eqI x ν * ind0 y * ind0 z) *
          X ^ 4 +
        (ind0 x * (eqI y ν * eqI z ν) + (eqI x ν * eqI z ν) * ind0 y +
          (eqI x ν * eqI y ν) * ind0 z) * X ^ 5 +
        (eqI x ν * eqI y ν * eqI z ν) * X ^ 6 := by
      intro ν hν
      simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and] at hν
      have hne0 : ν.val ≠ 0 := by omega
      simp only [α, β, γ, Matrix.of_apply, ite_eq_right hne0, ite_eq_left hν.2, ind0, eqI]
      split_ifs <;> ring
    rw [Finset.sum_congr rfl hterm]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const,
      hmid_card, nsmul_eq_mul, hsum1, hsum2, hsum3]
    ring
  have hcw : C (cwTensor K q x y z) =
      ind0 x * ind0 y * indL z + ind0 x * indL y * ind0 z + indL x * ind0 y * ind0 z +
      ind0 x * indm y * eqI y z + indm x * ind0 y * eqI x z + indm x * eqI x y * ind0 z := by
    have h1 : ind0 x * ind0 y * indL z =
        if x.val = 0 ∧ y.val = 0 ∧ z.val = q + 1 then 1 else 0 := by
      simp only [ind0, indL, ite_one_zero_mul, and_assoc]
    have h2 : ind0 x * indL y * ind0 z =
        if x.val = 0 ∧ y.val = q + 1 ∧ z.val = 0 then 1 else 0 := by
      simp only [ind0, indL, ite_one_zero_mul, and_assoc]
    have h3 : indL x * ind0 y * ind0 z =
        if x.val = q + 1 ∧ y.val = 0 ∧ z.val = 0 then 1 else 0 := by
      simp only [ind0, indL, ite_one_zero_mul, and_assoc]
    have h4 : ind0 x * indm y * eqI y z =
        if x.val = 0 ∧ 1 ≤ y.val ∧ y.val ≤ q ∧ y = z then 1 else 0 := by
      simp only [ind0, indm, eqI, ite_one_zero_mul, and_assoc]
    have h5 : indm x * ind0 y * eqI x z =
        if y.val = 0 ∧ 1 ≤ x.val ∧ x.val ≤ q ∧ x = z then 1 else 0 := by
      simp only [ind0, indm, eqI, ite_one_zero_mul]
      refine if_congr ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h2, h1.1, h1.2, h3⟩,
        fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h2, h3⟩, h1⟩, h4⟩⟩ rfl rfl
    have h6 : indm x * eqI x y * ind0 z =
        if z.val = 0 ∧ 1 ≤ x.val ∧ x.val ≤ q ∧ x = y then 1 else 0 := by
      simp only [ind0, indm, eqI, ite_one_zero_mul]
      refine if_congr ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨h3, h1.1, h1.2, h2⟩,
        fun ⟨h1, h2, h3, h4⟩ => ⟨⟨⟨h2, h3⟩, h4⟩, h1⟩⟩ rfl rfl
    rw [h1, h2, h3, h4, h5, h6]
    dsimp only [cwTensor]
    by_cases hcond :
        (x.val = 0 ∧ y.val = 0 ∧ z.val = q + 1) ∨
        (x.val = 0 ∧ y.val = q + 1 ∧ z.val = 0) ∨
        (x.val = q + 1 ∧ y.val = 0 ∧ z.val = 0) ∨
        (x.val = 0 ∧ 1 ≤ y.val ∧ y.val ≤ q ∧ y = z) ∨
        (y.val = 0 ∧ 1 ≤ x.val ∧ x.val ≤ q ∧ x = z) ∨
        (z.val = 0 ∧ 1 ≤ x.val ∧ x.val ≤ q ∧ x = y)
    · rw [ite_eq_left hcond, map_one]
      rcases hcond with ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ | ⟨hx, hy, hz⟩ |
        ⟨hx, hy1, hyq, hyz⟩ | ⟨hy, hx1, hxq, hxz⟩ | ⟨hz, hx1, hxq, hxy⟩
      · simp [hx, hy, hz]
      · simp [hx, hy, hz, show ¬ (q + 1 ≤ q) by omega]
      · simp [hx, hy, hz, show ¬ (q + 1 ≤ q) by omega]
      · subst hyz
        simp [hx, hy1, hyq, show y.val ≠ 0 by omega, show y.val ≠ q + 1 by omega]
      · subst hxz
        simp [hy, hx1, hxq, show x.val ≠ 0 by omega, show x.val ≠ q + 1 by omega]
      · subst hxy
        simp [hz, hx1, hxq, show x.val ≠ 0 by omega, show x.val ≠ q + 1 by omega]
    · rw [ite_eq_right hcond, map_zero]
      simp only [not_or] at hcond
      rcases hcond with ⟨hn1, hn2, hn3, hn4, hn5, hn6⟩
      rw [ite_eq_right hn1, ite_eq_right hn2, ite_eq_right hn3, ite_eq_right hn4,
        ite_eq_right hn5, ite_eq_right hn6]
      ring
  rw [hsplit, hν0, hνL, hmid, hcw]
  exact cw_poly_ident (q : K[X]) X (ind0 x) (ind0 y) (ind0 z) (indm x) (indm y) (indm z)
    (indL x) (indL y) (indL z) (eqI x y) (eqI x z) (eqI y z)

end CWTensor

/-! ### Part 2: Ternary entropy and multinomial mode lower bound -/

section EntropyAndMultinomial

/-- Ternary Shannon entropy (in nats): $H_3(x, y, z) = -(x \ln x + y \ln y + z \ln z)$. -/
@[expose] noncomputable def ternEntropy (x y z : ℝ) : ℝ :=
  -(x * Real.log x + y * Real.log y + z * Real.log z)

theorem continuous_ternEntropy :
    Continuous fun p : ℝ × ℝ × ℝ => ternEntropy p.1 p.2.1 p.2.2 := by
  unfold ternEntropy
  fun_prop

/-- Lower bound on `ternEntropy` from upper bounds on the logarithms of its arguments. -/
theorem ternEntropy_ge_of_log_le {x y z bx by_ bz : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hlx : x = 0 ∨ Real.log x ≤ bx) (hly : y = 0 ∨ Real.log y ≤ by_)
    (hlz : z = 0 ∨ Real.log z ≤ bz) :
    -(x * bx + y * by_ + z * bz) ≤ ternEntropy x y z := by
  have h1 : x * Real.log x ≤ x * bx := by
    rcases hlx with rfl | h; · simp
    · exact mul_le_mul_of_nonneg_left h hx
  have h2 : y * Real.log y ≤ y * by_ := by
    rcases hly with rfl | h; · simp
    · exact mul_le_mul_of_nonneg_left h hy
  have h3 : z * Real.log z ≤ z * bz := by
    rcases hlz with rfl | h; · simp
    · exact mul_le_mul_of_nonneg_left h hz
  dsimp only [ternEntropy]
  linarith

/-- Fundamental mode inequality `m! * m^k ≤ k! * m^m` for all `m, k : ℕ`. -/
private theorem factorial_mul_pow_le (m k : ℕ) : m.factorial * m ^ k ≤ k.factorial * m ^ m := by
  rcases le_total k m with hkm | hmk
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
    suffices h : (k + d).factorial ≤ k.factorial * (k + d) ^ d by
      calc (k + d).factorial * (k + d) ^ k ≤ (k.factorial * (k + d) ^ d) * (k + d) ^ k :=
            Nat.mul_le_mul_right _ h
        _ = k.factorial * (k + d) ^ (k + d) := by rw [mul_assoc, ← pow_add, add_comm d k]
    have hgen : ∀ (M a b : ℕ), a + b ≤ M → (a + b).factorial ≤ a.factorial * M ^ b := by
      intro M a b
      induction b with
      | zero => intro _; simp
      | succ b ih =>
        intro hle
        rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ]
        have h1 := ih (by omega)
        calc (a + b + 1) * (a + b).factorial ≤ M * (a.factorial * M ^ b) :=
              Nat.mul_le_mul (by omega) h1
          _ = a.factorial * (M ^ b * M) := by ring
    exact hgen (k + d) k d le_rfl
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
    suffices h : m.factorial * m ^ d ≤ (m + d).factorial by
      calc m.factorial * m ^ (m + d) = (m.factorial * m ^ d) * m ^ m := by rw [pow_add]; ring
        _ ≤ (m + d).factorial * m ^ m := Nat.mul_le_mul_right _ h
    induction d with
    | zero => simp
    | succ d ih =>
      rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ]
      calc m.factorial * (m ^ d * m) = m * (m.factorial * m ^ d) := by ring
        _ ≤ (m + d + 1) * (m + d).factorial := Nat.mul_le_mul (by omega) (ih (by omega))

/-- Case split helper for `Fin 3`. -/
theorem fin3_cases (a : Fin 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  fin_cases a <;> simp

/-- Functions `Fin N → Fin 3` with exact counts `(a, b, c)` of `0, 1, 2`. -/
@[expose] def tripleSet (N a b c : ℕ) : Finset (Fin N → Fin 3) :=
  Finset.univ.filter fun f =>
    (Finset.univ.filter fun t => f t = 0).card = a ∧
    (Finset.univ.filter fun t => f t = 1).card = b ∧
    (Finset.univ.filter fun t => f t = 2).card = c

/-- Membership characterization of `tripleSet`. -/
theorem mem_tripleSet {N a b c : ℕ} {f : Fin N → Fin 3} :
    f ∈ tripleSet N a b c ↔
      (Finset.univ.filter fun t => f t = 0).card = a ∧
      (Finset.univ.filter fun t => f t = 1).card = b ∧
      (Finset.univ.filter fun t => f t = 2).card = c := by
  simp only [tripleSet, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem tripleSet_card_mul_fact {N a b c : ℕ} (hsum : a + b + c = N) :
    (tripleSet N a b c).card * (a.factorial * b.factorial * c.factorial) = N.factorial := by
  classical
  -- Biject `tripleSet N a b c` with `Σ s ∈ powersetCard a univ, powersetCard b (univ \ s)`.
  let P : Finset (Σ s : Finset (Fin N), Finset (Fin N)) :=
    (Finset.univ.powersetCard a).sigma fun s => (Finset.univ \ s).powersetCard b
  have hcardP : P.card = N.choose a * (N - a).choose b := by
    rw [Finset.card_sigma]
    have hconst : ∀ s ∈ (Finset.univ : Finset (Fin N)).powersetCard a,
        ((Finset.univ \ s).powersetCard b).card = (N - a).choose b := by
      intro s hs
      rw [Finset.mem_powersetCard] at hs
      rw [Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.subset_univ s),
        Finset.card_univ, Fintype.card_fin, hs.2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
  have hbij : (tripleSet N a b c).card = P.card := by
    refine Finset.card_bij
      (fun f _ => ⟨Finset.univ.filter (fun t => f t = 0), Finset.univ.filter (fun t => f t = 1)⟩)
      ?_ ?_ ?_
    · intro f hf
      simp only [tripleSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      simp only [P, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and, hf.1,
        hf.2.1, and_true]
      intro t ht
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter] at ht ⊢
      omega
    · intro f₁ hf₁ f₂ hf₂ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      funext t
      have h0 : f₁ t = 0 ↔ f₂ t = 0 := by
        simpa using Finset.ext_iff.mp heq.1 t
      have h1 : f₁ t = 1 ↔ f₂ t = 1 := by
        simpa using Finset.ext_iff.mp heq.2 t
      rcases fin3_cases (f₁ t) with h₁ | h₁ | h₁ <;>
      rcases fin3_cases (f₂ t) with h₂ | h₂ | h₂ <;> simp_all
    · intro ⟨s, u⟩ hsu
      simp only [P, Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hsu
      rcases hsu with ⟨hs, hus, hu⟩
      have hdisj : Disjoint s u := Finset.disjoint_left.mpr fun t hts htu =>
        (Finset.mem_sdiff.mp (hus htu)).2 hts
      let f : Fin N → Fin 3 := fun t => if t ∈ s then 0 else if t ∈ u then 1 else 2
      have hf0 : Finset.univ.filter (fun t => f t = 0) = s := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
        by_cases hts : t ∈ s <;> by_cases htu : t ∈ u <;> simp [hts, htu]
      have hf1 : Finset.univ.filter (fun t => f t = 1) = u := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
        by_cases hts : t ∈ s
        · have htu : t ∉ u := Finset.disjoint_left.mp hdisj hts
          simp [hts, htu]
        · by_cases htu : t ∈ u <;> simp [hts, htu]
      have hf2 : Finset.univ.filter (fun t => f t = 2) = Finset.univ \ (s ∪ u) := by
        ext t; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
          Finset.mem_union, f]
        by_cases hts : t ∈ s <;> by_cases htu : t ∈ u <;> simp [hts, htu]
      refine ⟨f, ?_, by simp [hf0, hf1]⟩
      simp only [tripleSet, Finset.mem_filter, Finset.mem_univ, true_and, hf0, hf1, hf2, hs, hu,
        Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_union_of_disjoint hdisj,
        Finset.card_univ, Fintype.card_fin]
      omega
  rw [hbij, hcardP]
  have h1 := Nat.choose_mul_factorial_mul_factorial (show a ≤ N by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show b ≤ N - a by omega)
  have hsub : N - a - b = c := by omega
  rw [hsub] at h2
  calc N.choose a * (N - a).choose b * (a.factorial * b.factorial * c.factorial)
      = N.choose a * a.factorial * ((N - a).choose b * b.factorial * c.factorial) := by ring
    _ = N.choose a * a.factorial * (N - a).factorial := by rw [h2]
    _ = N.factorial := h1

/-- Elementary multinomial entropy lower bound (zero Stirling approximation needed):
`exp (N * ternEntropy (a / N) (b / N) (c / N)) ≤ (N + 1) ^ 2 * (tripleSet N a b c).card`. -/
theorem exp_ternEntropy_le_card_tripleSet {N a b c : ℕ} (hN : 1 ≤ N)
    (hsum : a + b + c = N) :
    Real.exp ((N : ℝ) * ternEntropy (a / N) (b / N) (c / N)) ≤
      ((N + 1 : ℝ) ^ 2) * ((tripleSet N a b c).card : ℝ) := by
  classical
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  let p : Fin 3 → ℝ :=
    fun i => match i with | 0 => (a : ℝ) / N | 1 => (b : ℝ) / N | 2 => (c : ℝ) / N
  have hp_sum : ∑ i : Fin 3, p i = 1 := by
    simp only [Fin.sum_univ_three, p]
    have hsumR : (a : ℝ) + b + c = N := by exact_mod_cast hsum
    field_simp
    linarith
  have h1 : (1 : ℝ) = ∑ f : Fin N → Fin 3, ∏ t : Fin N, p (f t) := by
    rw [← Fintype.prod_sum (fun _ : Fin N => p)]
    simp [hp_sum]
  -- Partition `Fin N → Fin 3` by count pairs `(a', b') ∈ range (N + 1) × range (N + 1)`
  let S := (Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))
  have hpart : (∑ f : Fin N → Fin 3, ∏ t : Fin N, p (f t)) ≤
      ∑ q ∈ S, ∑ f ∈ tripleSet N q.1 q.2 (N - q.1 - q.2), ∏ t : Fin N, p (f t) := by
    have hsub : (Finset.univ : Finset (Fin N → Fin 3)) ⊆
        S.biUnion fun q => tripleSet N q.1 q.2 (N - q.1 - q.2) := by
      intro f _
      set a' := (Finset.univ.filter fun t => f t = 0).card
      set b' := (Finset.univ.filter fun t => f t = 1).card
      set c' := (Finset.univ.filter fun t => f t = 2).card
      have habc : a' + b' + c' = N := by
        have hdisj01 : Disjoint (Finset.univ.filter fun t => f t = 0)
            (Finset.univ.filter fun t => f t = 1) := by
          rw [Finset.disjoint_left]; intro t ht0 ht1; simp_all
        have hdisj012 : Disjoint ((Finset.univ.filter fun t => f t = 0) ∪
            (Finset.univ.filter fun t => f t = 1)) (Finset.univ.filter fun t => f t = 2) := by
          rw [Finset.disjoint_left]; intro t ht01 ht2
          simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at ht01 ht2
          rcases ht01 with h | h <;> rw [h] at ht2 <;> simp at ht2
        have hunion : (Finset.univ.filter fun t => f t = 0) ∪
            (Finset.univ.filter fun t => f t = 1) ∪ (Finset.univ.filter fun t => f t = 2) =
            Finset.univ := by
          ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          rcases fin3_cases (f t) with h | h | h <;> simp [h]
        have hcard := congrArg Finset.card hunion
        rw [Finset.card_union_of_disjoint hdisj012, Finset.card_union_of_disjoint hdisj01,
          Finset.card_univ, Fintype.card_fin] at hcard
        exact hcard
      refine Finset.mem_biUnion.mpr ⟨(a', b'), ?_, ?_⟩
      · simp only [S, Finset.mem_product, Finset.mem_range]; omega
      · simp only [tripleSet, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨rfl, rfl, by omega⟩
    have hnonneg : ∀ f : Fin N → Fin 3, 0 ≤ ∏ t : Fin N, p (f t) := fun f =>
      Finset.prod_nonneg fun t _ => by
        rcases fin3_cases (f t) with h | h | h <;> rw [h] <;> dsimp [p] <;> positivity
    have hdisjS : Set.PairwiseDisjoint (S : Set (ℕ × ℕ))
        (fun q => tripleSet N q.1 q.2 (N - q.1 - q.2)) := by
      intro q₁ _ q₂ _ hne
      refine Finset.disjoint_left.mpr fun f h₁ h₂ => hne ?_
      simp only [tripleSet, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      exact Prod.ext (h₁.1.symm.trans h₂.1) (h₁.2.1.symm.trans h₂.2.1)
    calc (∑ f : Fin N → Fin 3, ∏ t : Fin N, p (f t))
        ≤ ∑ f ∈ S.biUnion (fun q => tripleSet N q.1 q.2 (N - q.1 - q.2)),
            ∏ t : Fin N, p (f t) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun f _ _ => hnonneg f
      _ = ∑ q ∈ S, ∑ f ∈ tripleSet N q.1 q.2 (N - q.1 - q.2), ∏ t : Fin N, p (f t) :=
          Finset.sum_biUnion hdisjS
  have hprod_eq : ∀ {a' b' c' : ℕ} {f : Fin N → Fin 3}, f ∈ tripleSet N a' b' c' →
      (∏ t : Fin N, p (f t)) = (p 0) ^ a' * (p 1) ^ b' * (p 2) ^ c' := by
    intro a' b' c' f hf
    simp only [tripleSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    let s0 := Finset.univ.filter fun t => f t = 0
    let s1 := Finset.univ.filter fun t => f t = 1
    let s2 := Finset.univ.filter fun t => f t = 2
    have hd01 : Disjoint s0 s1 := Finset.disjoint_left.mpr fun t h0 h1 => by simp_all [s0, s1]
    have hd012 : Disjoint (s0 ∪ s1) s2 := Finset.disjoint_left.mpr fun t h01 h2 => by
      simp only [Finset.mem_union, s0, s1, s2, Finset.mem_filter, Finset.mem_univ,
        true_and] at h01 h2
      rcases h01 with h | h <;> rw [h] at h2 <;> simp at h2
    have hu : s0 ∪ s1 ∪ s2 = Finset.univ := by
      ext t; simp only [Finset.mem_union, s0, s1, s2, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; rcases fin3_cases (f t) with h | h | h <;> simp [h]
    rw [← hu, Finset.prod_union hd012, Finset.prod_union hd01]
    have hp0 : ∏ t ∈ s0, p (f t) = (p 0) ^ a' := by
      rw [Finset.prod_congr rfl fun t ht => by
        simp only [s0, Finset.mem_filter, Finset.mem_univ, true_and] at ht; rw [ht]]
      rw [Finset.prod_const, hf.1]
    have hp1 : ∏ t ∈ s1, p (f t) = (p 1) ^ b' := by
      rw [Finset.prod_congr rfl fun t ht => by
        simp only [s1, Finset.mem_filter, Finset.mem_univ, true_and] at ht; rw [ht]]
      rw [Finset.prod_const, hf.2.1]
    have hp2 : ∏ t ∈ s2, p (f t) = (p 2) ^ c' := by
      rw [Finset.prod_congr rfl fun t ht => by
        simp only [s2, Finset.mem_filter, Finset.mem_univ, true_and] at ht; rw [ht]]
      rw [Finset.prod_const, hf.2.2]
    rw [hp0, hp1, hp2]
  have hmode : ∀ q ∈ S,
      (∑ f ∈ tripleSet N q.1 q.2 (N - q.1 - q.2), ∏ t : Fin N, p (f t)) ≤
        ((tripleSet N a b c).card : ℝ) * ((p 0) ^ a * (p 1) ^ b * (p 2) ^ c) := by
    intro ⟨a', b'⟩ _
    set c' := N - a' - b'
    rcases (tripleSet N a' b' c').eq_empty_or_nonempty with hemp | ⟨f₀, hf₀⟩
    · rw [hemp, Finset.sum_empty]
      have hp0 : 0 ≤ p 0 := by dsimp [p]; positivity
      have hp1 : 0 ≤ p 1 := by dsimp [p]; positivity
      have hp2 : 0 ≤ p 2 := by dsimp [p]; positivity
      positivity
    · have habc' : a' + b' + c' = N := by
        simp only [tripleSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf₀
        have hd01 : Disjoint (Finset.univ.filter fun t => f₀ t = 0)
            (Finset.univ.filter fun t => f₀ t = 1) :=
          Finset.disjoint_left.mpr fun t h0 h1 => by simp_all
        have hd012 : Disjoint ((Finset.univ.filter fun t => f₀ t = 0) ∪
            (Finset.univ.filter fun t => f₀ t = 1)) (Finset.univ.filter fun t => f₀ t = 2) :=
          Finset.disjoint_left.mpr fun t h01 h2 => by
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h01 h2
            rcases h01 with h | h <;> rw [h] at h2 <;> simp at h2
        have hu : (Finset.univ.filter fun t => f₀ t = 0) ∪
            (Finset.univ.filter fun t => f₀ t = 1) ∪ (Finset.univ.filter fun t => f₀ t = 2) =
            Finset.univ := by
          ext t; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            iff_true]
          rcases fin3_cases (f₀ t) with h | h | h <;> simp [h]
        have hc := congrArg Finset.card hu
        rw [Finset.card_union_of_disjoint hd012, Finset.card_union_of_disjoint hd01,
          Finset.card_univ, Fintype.card_fin, hf₀.1, hf₀.2.1, hf₀.2.2] at hc
        exact hc
      rw [Finset.sum_congr rfl fun f hf => hprod_eq hf, Finset.sum_const, nsmul_eq_mul]
      have hfac := tripleSet_card_mul_fact hsum
      have hfac' := tripleSet_card_mul_fact habc'
      have hnat : (tripleSet N a' b' c').card * (a ^ a' * b ^ b' * c ^ c') ≤
          (tripleSet N a b c).card * (a ^ a * b ^ b * c ^ c) := by
        have hposF : 0 < (a.factorial * b.factorial * c.factorial) *
            (a'.factorial * b'.factorial * c'.factorial) := by positivity
        refine Nat.le_of_mul_le_mul_right ?_ hposF
        have hfa := factorial_mul_pow_le a a'
        have hfb := factorial_mul_pow_le b b'
        have hfc := factorial_mul_pow_le c c'
        have hprod3 : (a.factorial * b.factorial * c.factorial) * (a ^ a' * b ^ b' * c ^ c') ≤
            (a'.factorial * b'.factorial * c'.factorial) * (a ^ a * b ^ b * c ^ c) := by
          have h12 := Nat.mul_le_mul hfa hfb
          have h123 := Nat.mul_le_mul h12 hfc
          calc (a.factorial * b.factorial * c.factorial) * (a ^ a' * b ^ b' * c ^ c')
              = (a.factorial * a ^ a') * (b.factorial * b ^ b') * (c.factorial * c ^ c') := by ring
            _ ≤ (a'.factorial * a ^ a) * (b'.factorial * b ^ b) * (c'.factorial * c ^ c) := h123
            _ = (a'.factorial * b'.factorial * c'.factorial) * (a ^ a * b ^ b * c ^ c) := by ring
        calc (tripleSet N a' b' c').card * (a ^ a' * b ^ b' * c ^ c') *
              ((a.factorial * b.factorial * c.factorial) *
                (a'.factorial * b'.factorial * c'.factorial))
            = ((tripleSet N a' b' c').card * (a'.factorial * b'.factorial * c'.factorial)) *
              ((a.factorial * b.factorial * c.factorial) * (a ^ a' * b ^ b' * c ^ c')) := by ring
          _ ≤ N.factorial *
              ((a'.factorial * b'.factorial * c'.factorial) * (a ^ a * b ^ b * c ^ c)) := by
              rw [hfac']; exact Nat.mul_le_mul_left _ hprod3
          _ = ((tripleSet N a b c).card * (a.factorial * b.factorial * c.factorial)) *
              ((a'.factorial * b'.factorial * c'.factorial) * (a ^ a * b ^ b * c ^ c)) := by
              rw [hfac]
          _ = (tripleSet N a b c).card * (a ^ a * b ^ b * c ^ c) *
              ((a.factorial * b.factorial * c.factorial) *
                (a'.factorial * b'.factorial * c'.factorial)) := by ring
      have hR : ((tripleSet N a' b' c').card : ℝ) * ((a : ℝ) ^ a' * (b : ℝ) ^ b' * (c : ℝ) ^ c') ≤
          ((tripleSet N a b c).card : ℝ) * ((a : ℝ) ^ a * (b : ℝ) ^ b * (c : ℝ) ^ c) := by
        exact_mod_cast hnat
      have hdiv : ∀ {x y z : ℕ}, x + y + z = N →
          (p 0) ^ x * (p 1) ^ y * (p 2) ^ z =
            ((a : ℝ) ^ x * (b : ℝ) ^ y * (c : ℝ) ^ z) / (N : ℝ) ^ N := fun {x y z} hxyz => by
        simp only [p, div_pow]
        rw [div_mul_div_comm, div_mul_div_comm, ← pow_add, ← pow_add, hxyz]
      rw [hdiv habc', hdiv hsum, ← mul_div_assoc, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hR (by positivity)
  have hsum_le : (1 : ℝ) ≤ ((N + 1 : ℝ) ^ 2) *
      (((tripleSet N a b c).card : ℝ) * ((p 0) ^ a * (p 1) ^ b * (p 2) ^ c)) := by
    calc (1 : ℝ) ≤ ∑ q ∈ S, ∑ f ∈ tripleSet N q.1 q.2 (N - q.1 - q.2), ∏ t : Fin N, p (f t) :=
          h1.le.trans hpart
      _ ≤ ∑ _q ∈ S, ((tripleSet N a b c).card : ℝ) * ((p 0) ^ a * (p 1) ^ b * (p 2) ^ c) :=
          Finset.sum_le_sum hmode
      _ = ((N + 1 : ℝ) ^ 2) *
            (((tripleSet N a b c).card : ℝ) * ((p 0) ^ a * (p 1) ^ b * (p 2) ^ c)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          have hScard : (S.card : ℝ) = (N + 1 : ℝ) ^ 2 := by
            simp only [S, Finset.card_product, Finset.card_range, Nat.cast_mul, Nat.cast_add,
              Nat.cast_one, sq]
          rw [hScard]
  -- Convert `(p 0) ^ a * (p 1) ^ b * (p 2) ^ c = Real.exp (-N * ternEntropy (a/N) (b/N) (c/N))`
  have hexp_term : ∀ m : ℕ, ((m : ℝ) / N) ^ m = Real.exp ((m : ℝ) * Real.log ((m : ℝ) / N)) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · have hpos : 0 < (m : ℝ) / N := by positivity
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos hpos, mul_comm]
  have hprod_exp : (p 0) ^ a * (p 1) ^ b * (p 2) ^ c =
      Real.exp (-((N : ℝ) * ternEntropy (a / N) (b / N) (c / N))) := by
    simp only [p, hexp_term, ← Real.exp_add, ternEntropy]
    congr 1
    field_simp
  rw [hprod_exp] at hsum_le
  have hmul := mul_le_mul_of_nonneg_left hsum_le
    (Real.exp_pos ((N : ℝ) * ternEntropy (a / N) (b / N) (c / N))).le
  rw [mul_one] at hmul
  calc Real.exp ((N : ℝ) * ternEntropy (a / N) (b / N) (c / N))
      ≤ Real.exp ((N : ℝ) * ternEntropy (a / N) (b / N) (c / N)) *
          ((N + 1 : ℝ) ^ 2 * ((tripleSet N a b c).card : ℝ) *
            Real.exp (-((N : ℝ) * ternEntropy (a / N) (b / N) (c / N)))) := by
        simpa only [mul_assoc] using hmul
    _ = ((N + 1 : ℝ) ^ 2) * ((tripleSet N a b c).card : ℝ) *
          (Real.exp ((N : ℝ) * ternEntropy (a / N) (b / N) (c / N)) *
            Real.exp (-((N : ℝ) * ternEntropy (a / N) (b / N) (c / N)))) := by ring
    _ = ((N + 1 : ℝ) ^ 2) * ((tripleSet N a b c).card : ℝ) := by
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

end EntropyAndMultinomial

/-! ### Part 3: First-power Behrend / Salem–Spencer laser method on $CW_q^{\otimes N}$ -/

section LaserMethod

/-- Two functions `Fin N → Fin 3` with identical counts of `0, 1, 2` differ by a coordinate
permutation. -/
theorem exists_perm_of_mem_tripleSet {N a b c : ℕ} {f g : Fin N → Fin 3}
    (hf : f ∈ tripleSet N a b c) (hg : g ∈ tripleSet N a b c) :
    ∃ σ : Equiv.Perm (Fin N), ∀ t, f (σ t) = g t := by
  classical
  simp only [tripleSet, Finset.mem_filter, Finset.mem_univ, true_and] at hf hg
  have hcard : ∀ v : Fin 3, Fintype.card {t : Fin N // g t = v} =
      Fintype.card {t : Fin N // f t = v} := fun v => by
    rw [Fintype.card_subtype, Fintype.card_subtype]
    fin_cases v
    · exact hg.1.trans hf.1.symm
    · exact hg.2.1.trans hf.2.1.symm
    · exact hg.2.2.trans hf.2.2.symm
  let e : ∀ v : Fin 3, {t : Fin N // g t = v} ≃ {t : Fin N // f t = v} :=
    fun v => Fintype.equivOfCardEq (hcard v)
  let σ : Equiv.Perm (Fin N) :=
    ((Equiv.sigmaFiberEquiv g).symm.trans (Equiv.sigmaCongrRight e)).trans
      (Equiv.sigmaFiberEquiv f)
  refine ⟨σ, fun t => ?_⟩
  change f (e (g t) ⟨t, rfl⟩).1 = g t
  exact (e (g t) ⟨t, rfl⟩).2

/-- Helper for `restrict` with inclusion matrices. -/
theorem restrict_incl_cw {R X Y Z X' Y' Z' : Type*} [CommSemiring R]
    [Fintype X'] [Fintype Y'] [Fintype Z'] [DecidableEq X'] [DecidableEq Y'] [DecidableEq Z']
    (f₁ : X → X') (f₂ : Y → Y') (f₃ : Z → Z') (S : Tensor R X' Y' Z') (x : X) (y : Y) (z : Z) :
    Tensor.restrict (Tensor.incl f₁) (Tensor.incl f₂) (Tensor.incl f₃).transpose S x y z =
      S (f₁ x) (f₂ y) (f₃ z) := by
  simp [Tensor.restrict, Tensor.incl_apply]

/-- A single-coordinate block tensor product of `cwTensor K q` along any compatible triple
`(I, J, K)` with counts `(n₁, n₂, n₃, d₁, d₂, d₃)` restricts to `mm (q^n₁) (q^n₂) (q^n₃)`. -/
theorem cw_compatible_counts {N n₁ n₂ n₃ d₁ d₂ d₃ : ℕ}
    {I J K : Fin N → Fin 3}
    (hI : I ∈ tripleSet N (n₃ + d₂ + d₃) (n₁ + n₂) d₁)
    (hJ : J ∈ tripleSet N (n₁ + d₁ + d₃) (n₂ + n₃) d₂)
    (hK : K ∈ tripleSet N (n₂ + d₁ + d₂) (n₁ + n₃) d₃)
    (hcomp : ∀ t : Fin N, (I t).val + (J t).val + (K t).val = 2) :
    (Finset.univ.filter fun t => I t = 1 ∧ J t = 0 ∧ K t = 1).card = n₁ ∧
    (Finset.univ.filter fun t => I t = 1 ∧ J t = 1 ∧ K t = 0).card = n₂ ∧
    (Finset.univ.filter fun t => I t = 0 ∧ J t = 1 ∧ K t = 1).card = n₃ := by
  classical
  simp only [tripleSet, Finset.mem_filter, Finset.mem_univ, true_and] at hI hJ hK
  let s101 := Finset.univ.filter fun t => I t = 1 ∧ J t = 0 ∧ K t = 1
  let s110 := Finset.univ.filter fun t => I t = 1 ∧ J t = 1 ∧ K t = 0
  let s011 := Finset.univ.filter fun t => I t = 0 ∧ J t = 1 ∧ K t = 1
  have hI1 : Finset.univ.filter (fun t => I t = 1) = s101 ∪ s110 := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, s101, s110]
    have ht := hcomp t
    constructor
    · intro h1
      rcases fin3_cases (J t) with hJ' | hJ' | hJ' <;>
      rcases fin3_cases (K t) with hK' | hK' | hK' <;> simp_all
    · rintro (⟨h1, _, _⟩ | ⟨h1, _, _⟩) <;> exact h1
  have hJ1 : Finset.univ.filter (fun t => J t = 1) = s110 ∪ s011 := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, s110, s011]
    have ht := hcomp t
    constructor
    · intro h1
      rcases fin3_cases (I t) with hI' | hI' | hI' <;>
      rcases fin3_cases (K t) with hK' | hK' | hK' <;> simp_all
    · rintro (⟨_, h1, _⟩ | ⟨_, h1, _⟩) <;> exact h1
  have hK1 : Finset.univ.filter (fun t => K t = 1) = s101 ∪ s011 := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, s101, s011]
    have ht := hcomp t
    constructor
    · intro h1
      rcases fin3_cases (I t) with hI' | hI' | hI' <;>
      rcases fin3_cases (J t) with hJ' | hJ' | hJ' <;> simp_all
    · rintro (⟨_, _, h1⟩ | ⟨_, _, h1⟩) <;> exact h1
  have hd1 : Disjoint s101 s110 := Finset.disjoint_left.mpr fun t h1 h2 => by
    simp only [s101, s110, Finset.mem_filter] at h1 h2; omega
  have hd2 : Disjoint s110 s011 := Finset.disjoint_left.mpr fun t h1 h2 => by
    simp only [s110, s011, Finset.mem_filter] at h1 h2; omega
  have hd3 : Disjoint s101 s011 := Finset.disjoint_left.mpr fun t h1 h2 => by
    simp only [s101, s011, Finset.mem_filter] at h1 h2; omega
  have hc1 : s101.card + s110.card = n₁ + n₂ := by
    rw [← Finset.card_union_of_disjoint hd1, ← hI1, hI.2.1]
  have hc2 : s110.card + s011.card = n₂ + n₃ := by
    rw [← Finset.card_union_of_disjoint hd2, ← hJ1, hJ.2.1]
  have hc3 : s101.card + s011.card = n₁ + n₃ := by
    rw [← Finset.card_union_of_disjoint hd3, ← hK1, hK.2.1]
  change s101.card = n₁ ∧ s110.card = n₂ ∧ s011.card = n₃
  exact ⟨by omega, by omega, by omega⟩

/-- For odd `M ≥ 3` and any vector `v : Fin N → ZMod M` having a unit coordinate, exactly
`M ^ N / M` vectors `w : Fin N → ZMod M` satisfy `∑ t, v t * w t = 0`. -/
theorem mul_card_dot_eq_zero_zmod {N M : ℕ} [NeZero M]
    (v : Fin N → ZMod M) (t₀ : Fin N) (hu : IsUnit (v t₀)) :
    M * (Finset.univ.filter fun w : Fin N → ZMod M => ∑ t : Fin N, v t * w t = 0).card =
      Fintype.card (Fin N → ZMod M) := by
  classical
  obtain ⟨u, hu⟩ := hu
  -- Biject `(Fin N → ZMod M)` with `(ZMod M) × {w // ∑ t, v t * w t = 0}` via adding `c` at `t₀`.
  let Z := Finset.univ.filter fun w : Fin N → ZMod M => ∑ t : Fin N, v t * w t = 0
  have hbij : ((Finset.univ : Finset (ZMod M)) ×ˢ Z).card =
      (Finset.univ : Finset (Fin N → ZMod M)).card := by
    refine Finset.card_bij (fun p _ => Function.update p.2 t₀ (p.2 t₀ + p.1))
      (fun _ _ => Finset.mem_univ _) ?_ ?_
    · intro ⟨c₁, w₁⟩ h₁ ⟨c₂, w₂⟩ h₂ heq
      simp only [Finset.mem_product, Finset.mem_univ, true_and, Z, Finset.mem_filter] at h₁ h₂
      have hne : ∀ t ≠ t₀, w₁ t = w₂ t := fun t ht => by
        have := congrFun heq t
        simpa [Function.update_of_ne ht] using this
      have hsum_diff : ∑ t : Fin N, v t * Function.update w₁ t₀ (w₁ t₀ + c₁) t =
        (u : ZMod M) * c₁ := by
        have hsub := Finset.add_sum_erase _ (fun t => v t * Function.update w₁ t₀ (w₁ t₀ + c₁) t)
          (Finset.mem_univ t₀)
        have hsub1 := Finset.add_sum_erase _ (fun t => v t * w₁ t) (Finset.mem_univ t₀)
        rw [← hsub, Function.update_self]
        have her : ∑ t ∈ Finset.univ.erase t₀, v t * Function.update w₁ t₀ (w₁ t₀ + c₁) t =
            ∑ t ∈ Finset.univ.erase t₀, v t * w₁ t :=
          Finset.sum_congr rfl fun t ht => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
        rw [her, mul_add, ← hu]
        have : (u : ZMod M) * w₁ t₀ + ∑ t ∈ Finset.univ.erase t₀, v t * w₁ t = 0 := by
          rw [hu]; simpa [hsub1] using h₁
        linear_combination this
      have hsum_diff2 : ∑ t : Fin N, v t * Function.update w₂ t₀ (w₂ t₀ + c₂) t =
        (u : ZMod M) * c₂ := by
        have hsub := Finset.add_sum_erase _ (fun t => v t * Function.update w₂ t₀ (w₂ t₀ + c₂) t)
          (Finset.mem_univ t₀)
        have hsub2 := Finset.add_sum_erase _ (fun t => v t * w₂ t) (Finset.mem_univ t₀)
        rw [← hsub, Function.update_self]
        have her : ∑ t ∈ Finset.univ.erase t₀, v t * Function.update w₂ t₀ (w₂ t₀ + c₂) t =
            ∑ t ∈ Finset.univ.erase t₀, v t * w₂ t :=
          Finset.sum_congr rfl fun t ht => by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
        rw [her, mul_add, ← hu]
        have : (u : ZMod M) * w₂ t₀ + ∑ t ∈ Finset.univ.erase t₀, v t * w₂ t = 0 := by
          rw [hu]; simpa [hsub2] using h₂
        linear_combination this
      have hc : c₁ = c₂ := by
        have huc : (u : ZMod M) * c₁ = (u : ZMod M) * c₂ := by rw [← hsum_diff, heq, hsum_diff2]
        exact u.isUnit.mul_left_cancel huc
      subst hc
      have hw : w₁ = w₂ := by
        funext t
        by_cases ht : t = t₀
        · subst ht
          have := congrFun heq t
          simp only [Function.update_self] at this
          exact add_right_cancel this
        · exact hne t ht
      exact Prod.ext rfl hw
    · intro w _
      let s : ZMod M := ∑ t : Fin N, v t * w t
      let c : ZMod M := (u⁻¹ : (ZMod M)ˣ) * s
      let w0 : Fin N → ZMod M := Function.update w t₀ (w t₀ - c)
      have hw0 : w0 ∈ Z := by
        simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
        have hsub := Finset.add_sum_erase _ (fun t => v t * w0 t) (Finset.mem_univ t₀)
        have hsubw := Finset.add_sum_erase _ (fun t => v t * w t) (Finset.mem_univ t₀)
        rw [← hsub]
        have her : ∑ t ∈ Finset.univ.erase t₀, v t * w0 t =
            ∑ t ∈ Finset.univ.erase t₀, v t * w t :=
          Finset.sum_congr rfl fun t ht => by
            dsimp [w0]; rw [Function.update_of_ne (Finset.ne_of_mem_erase ht)]
        rw [her]
        have huc : v t₀ * c = s := by
          rw [← hu]; dsimp [c]; rw [← mul_assoc]; simp
        have : v t₀ * w0 t₀ = v t₀ * w t₀ - s := by
          dsimp [w0]; rw [Function.update_self, mul_sub, huc]
        rw [this]
        have : v t₀ * w t₀ + ∑ t ∈ Finset.univ.erase t₀, v t * w t = s := hsubw
        linear_combination this
      refine ⟨(c, w0), Finset.mem_product.mpr ⟨Finset.mem_univ _, hw0⟩, ?_⟩
      funext t
      by_cases ht : t = t₀
      · subst ht; simp [w0]
      · simp [w0, Function.update_of_ne ht]
  simpa only [Finset.card_product, Finset.card_univ, ZMod.card] using hbij

/-- Helper: in `ZMod M` for odd `M = 4 * D + 1`, nonzero differences of elements of `{0, 1, 2}`
are units. -/
theorem isUnit_sub_fin3_zmod {D : ℕ} {a b : Fin 3} (hne : a ≠ b) :
    IsUnit (((a.val : ℕ) : ZMod (4 * D + 1)) - ((b.val : ℕ) : ZMod (4 * D + 1))) := by
  have h2 : IsUnit (2 : ZMod (4 * D + 1)) := by
    have h2' : IsUnit ((2 : ℕ) : ZMod (4 * D + 1)) := by
      rw [ZMod.isUnit_iff_coprime]
      have : (4 * D + 1) % 2 = 1 := by omega
      exact (Nat.coprime_two_left).mpr (Nat.odd_iff.mpr this)
    simpa using h2'
  have h12 : (1 : ZMod (4 * D + 1)) - 2 = -1 := by ring
  have h21 : (2 : ZMod (4 * D + 1)) - 1 = 1 := by ring
  fin_cases a <;> fin_cases b
  · exact absurd rfl hne
  · simp
  · simpa using h2.neg
  · simp
  · exact absurd rfl hne
  · simp only [Nat.cast_one, Nat.cast_ofNat, h12]; exact isUnit_one.neg
  · simpa using h2
  · simp only [Nat.cast_ofNat, Nat.cast_one, h21]; exact isUnit_one
  · exact absurd rfl hne


end LaserMethod

end Papers.arxiv_2511_04775
