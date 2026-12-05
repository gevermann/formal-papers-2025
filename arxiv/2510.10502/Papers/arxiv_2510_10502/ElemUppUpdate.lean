module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Huang, Jungong Xue, "Exact deflation
   for accurate SVD computation of nonnegative bidiagonal products of arbitrary rank",
   arXiv:2510.10502, https://arxiv.org/abs/2510.10502v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_10502.PassThrough

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local Elementary Upper Bidiagonal Updates on Condensed Representations

This module formalizes the two-slot upper bidiagonal carrier `elemUpp2`, elementary factor
commutation identities, and the local $O(m)$ subtraction-free left elementary upper update
`leftMulElemUppBD` on rectangular condensed representations
$\mathcal{BD}(A) = (\{\bar{g}_{ij}, g_{ij}\})$ for Rong Huang and Jungong Xue
(`arXiv:2510.10502v1`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_10502.elemUpp2`: local two-diagonal-slot upper bidiagonal carrier
  propagating an elementary upper factor across `BDRep.lowerFactor` and `BDRep.diagFactor`.
* `Papers.arxiv_2510_10502.elemUpp2_mul_bilow_comm`,
  `Papers.arxiv_2510_10502.elemLow_mul_bilow_comm`: strict band commutation identities for
  elementary upper and lower bidiagonal factors.
* `Papers.arxiv_2510_10502.leftMulElemUppBD`: local $O(m)$ subtraction-free left update on
  `BDRep n m R` by `elemUpp` with `.eval`, `.IsNonneg`, and `.IsUnitNormalized` preservation.

## Source correspondence

* `JOMP-FinalVersion.tex` (`arXiv:2510.10502v1`), Section 3
  (`\label{pt1}`, lines 420–456).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_10502

open Matrix Finset

/-! ### 1. Local two-slot upper carrier `elemUpp2` and elementary factor identities -/

section ElemCarriers

/-- Square `n × n` upper bidiagonal matrix active only at diagonal slots `p` and `p + 1` (with
entries `u₀` and `u₁`) and superdiagonal `(p, p + 1)` (with entry `v₀`). -/
@[expose] def elemUpp2 (n p : ℕ) {R : Type*} [Zero R] [One R] (u₀ v₀ u₁ : R) :
    Matrix (Fin n) (Fin n) R :=
  biupp n p (p + 2) (fun q ↦ if q = p then u₀ else u₁) (fun q ↦ if q = p then v₀ else 0)
/-- Definitional expansion of `elemUpp2`. -/
theorem elemUpp2_def (n p : ℕ) {R : Type*} [Zero R] [One R] (u₀ v₀ u₁ : R) :
    elemUpp2 n p u₀ v₀ u₁ =
      biupp n p (p + 2) (fun q ↦ if q = p then u₀ else u₁) (fun q ↦ if q = p then v₀ else 0) := rfl
/-- Setting `u₁ = 1` reduces `elemUpp2 n p u v 1` to `elemUpp n p u v`. -/
@[simp] theorem elemUpp2_one_right (n p : ℕ) {R : Type*} [Zero R] [One R] (u v : R) :
    elemUpp2 n p u v 1 = elemUpp n p u v := by
  rw [elemUpp2_def, elemUpp_def]; refine biupp_congr_active (fun q _ ↦ ?_) (fun q _ ↦ ?_)
  · rcases eq_or_ne q p with rfl | hqp; · simp
    rw [ite_eq_right (show ¬ (p ≤ q ∧ q < p + 1) by omega), ite_eq_right hqp]; split_ifs <;> rfl
  · rcases eq_or_ne q p with rfl | hqp; · simp
    rw [ite_eq_right (show ¬ (p ≤ q ∧ q < p + 1) by omega), ite_eq_right hqp]; split_ifs <;> rfl
/-- When `n ≤ p`, `elemUpp2 n p u₀ v₀ u₁` equals the identity matrix `1`. -/
@[simp] theorem elemUpp2_of_dim_le {n p : ℕ} (h : n ≤ p) {R : Type*} [Zero R] [One R]
    (u₀ v₀ u₁ : R) : elemUpp2 n p u₀ v₀ u₁ = 1 := biupp_of_dim_le h (p + 2) _ _
/-- When `n ≤ p`, `elemUpp n p u v` equals the identity matrix `1`. -/
@[simp] theorem elemUpp_of_dim_le {n p : ℕ} (h : n ≤ p) {R : Type*} [Zero R] [One R] (u v : R) :
    elemUpp n p u v = 1 := biupp_of_dim_le h (p + 1) _ _
/-- When `n ≤ p`, `elemLow n p u v` equals the identity matrix `1`. -/
@[simp] theorem elemLow_of_dim_le {n p : ℕ} (h : n ≤ p) {R : Type*} [Zero R] [One R] (u v : R) :
    elemLow n p u v = 1 := bilow_of_dim_le h (p + 1) _ _
/-- Clamping the upper index bound `b` to `min b n` leaves `biupp n a b` unchanged. -/
theorem biupp_min_dim (n a b : ℕ) {R : Type*} [Zero R] [One R] (yBar y : ℕ → R) :
    biupp n a (min b n) yBar y = biupp n a b yBar y :=
  biupp_congr_active (fun p _ ↦ by simp [show (p < min b n) ↔ (p < b) by omega])
    (fun p _ ↦ by simp [show (p < min b n) ↔ (p < b) by omega])
/-- Clamping the upper index bound `b` to `min b n` leaves `bilow n a b` unchanged. -/
theorem bilow_min_dim (n a b : ℕ) {R : Type*} [Zero R] [One R] (xBar x : ℕ → R) :
    bilow n a (min b n) xBar x = bilow n a b xBar x :=
  bilow_congr_active (fun p _ ↦ by simp [show (p < min b n) ↔ (p < b) by omega])
    (fun p _ ↦ by simp [show (p < min b n) ↔ (p < b) by omega])
/-- At the final row `p + 1 = n`, `elemUpp n p u v` coincides with `lastDiag n u`. -/
theorem elemUpp_eq_lastDiag_of_succ_eq {n p : ℕ} (hp : p + 1 = n) {R : Type*} [Zero R] [One R]
    (u v : R) : elemUpp n p u v = lastDiag n u := by
  ext i j; rw [elemUpp_def, biupp_apply, lastDiag_apply]; have := i.2; have := j.2
  by_cases hij : (i : ℕ) = (j : ℕ)
  · rw [ite_eq_left hij, ite_eq_left hij]; by_cases hip : (i : ℕ) + 1 = n
    · rw [ite_eq_left hip, ite_eq_left ⟨by omega, by omega⟩]
    · rw [ite_eq_right hip, ite_eq_right (by omega)]
  · rw [ite_eq_right hij, ite_eq_right hij, ite_eq_right (by omega)]
/-- At `p + 1 = n` with unit diagonal `u = 1`, `elemUpp n p 1 v` is the identity matrix `1`. -/
theorem elemUpp_one_of_succ_eq {n p : ℕ} (hp : p + 1 = n) {R : Type*} [Zero R] [One R] (v : R) :
    elemUpp n p 1 v = 1 := by rw [elemUpp_eq_lastDiag_of_succ_eq hp, lastDiag_one]
/-- With zero off-diagonal entry, `elemLow n p u 0` coincides with `elemUpp n p u 0`. -/
theorem elemLow_zero_eq_elemUpp_zero (n p : ℕ) {R : Type*} [Zero R] [One R] (u : R) :
    elemLow n p u 0 = elemUpp n p u 0 := by
  ext i j; rw [elemLow_def, elemUpp_def, bilow_apply, biupp_apply]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · rw [ite_eq_left hij, ite_eq_left hij]
  · rw [ite_eq_right hij, ite_eq_right hij]; split_ifs <;> rfl
/-- When `n ≤ p + 1`, `elemLow n p u v` equals `elemUpp n p u 0`. -/
theorem elemLow_eq_elemUpp_of_le {n p : ℕ} (hp : n ≤ p + 1) {R : Type*} [Zero R] [One R]
    (u v : R) : elemLow n p u v = elemUpp n p u 0 := by
  ext i j; rw [elemLow_def, elemUpp_def, bilow_apply, biupp_apply]; have := i.2
  by_cases hij : (i : ℕ) = (j : ℕ)
  · rw [ite_eq_left hij, ite_eq_left hij]
  · rw [ite_eq_right hij, ite_eq_right hij, ite_eq_right (by omega)]; split_ifs <;> rfl
/-- Right-scaling column `p` of `elemLow n p u₀ w` by `elemUpp n p s 0` yields
`elemLow n p (u₀ * s) (w * s)`. -/
theorem elemLow_mul_elemUpp_zero (n p : ℕ) {R : Type*} [NonAssocSemiring R] (u₀ w s : R) :
    elemLow n p u₀ w * elemUpp n p s 0 = elemLow n p (u₀ * s) (w * s) := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single j (fun k _ hk ↦ by
    have hkj : (k : ℕ) ≠ (j : ℕ) := fun e ↦ hk (Fin.ext e)
    rw [elemUpp_def, biupp_apply, ite_eq_right hkj]; split_ifs <;> exact mul_zero _) (by simp)]
  rw [elemUpp_def, biupp_apply, ite_eq_left rfl, elemLow_def, elemLow_def, bilow_apply, bilow_apply]
  by_cases hjp : p ≤ (j : ℕ) ∧ (j : ℕ) < p + 1
  · rw [ite_eq_left hjp]; by_cases hij : (i : ℕ) = (j : ℕ)
    · rw [ite_eq_left hij, ite_eq_left hij, hij, ite_eq_left hjp, ite_eq_left hjp]
    · rw [ite_eq_right hij, ite_eq_right hij]; split_ifs <;> simp
  · rw [ite_eq_right hjp, mul_one]; by_cases hij : (i : ℕ) = (j : ℕ)
    · rw [ite_eq_left hij, ite_eq_left hij, hij, ite_eq_right hjp, ite_eq_right hjp]
    · rw [ite_eq_right hij, ite_eq_right hij, ite_eq_right (fun h ↦ hjp h.2),
        ite_eq_right (fun h ↦ hjp h.2)]
/-- Entrywise expansion of left-multiplication by `elemUpp2 n p u₀ v₀ u₁` when `p + 1 < n`. -/
theorem elemUpp2_mul_apply {n q p : ℕ} (hp1 : p + 1 < n) {R : Type*} [NonAssocSemiring R]
    (u₀ v₀ u₁ : R) (M : Matrix (Fin n) (Fin q) R) (i : Fin n) (j : Fin q) :
    (elemUpp2 n p u₀ v₀ u₁ * M) i j =
      if (i : ℕ) = p then u₀ * M i j + v₀ * M ⟨p + 1, hp1⟩ j
      else if (i : ℕ) = p + 1 then u₁ * M i j else M i j := by
  by_cases hip : (i : ℕ) = p
  · have hi1 : (i : ℕ) + 1 < n := hip ▸ hp1
    have hfin : (⟨(i : ℕ) + 1, hi1⟩ : Fin n) = ⟨p + 1, hp1⟩ := Fin.ext (by dsimp; omega)
    rw [ite_eq_left hip, elemUpp2_def, biupp_mul_apply, dite_eq_left hi1,
      ite_eq_left ⟨by omega, by omega⟩, ite_eq_left hip, ite_eq_left ⟨by omega, by omega⟩,
      ite_eq_left hip, hfin]
  · rw [ite_eq_right hip]; by_cases hip1 : (i : ℕ) = p + 1
    · rw [ite_eq_left hip1, elemUpp2_def, biupp_mul_apply, ite_eq_left ⟨by omega, by omega⟩,
        ite_eq_right hip]; by_cases hi2 : (i : ℕ) + 1 < n
      · rw [dite_eq_left hi2, ite_eq_left ⟨by omega, by omega⟩, ite_eq_right hip, zero_mul,
          add_zero]
      · rw [dite_eq_right hi2, add_zero]
    · rw [ite_eq_right hip1, elemUpp2_def, biupp_mul_apply, ite_eq_right (by omega), one_mul]
      by_cases hi2 : (i : ℕ) + 1 < n
      · rw [dite_eq_left hi2, ite_eq_right (by omega), zero_mul, add_zero]
      · rw [dite_eq_right hi2, add_zero]
/-- Entrywise expansion of right-multiplication by `elemUpp2 n p u₀ v₀ u₁` when `p + 1 < n`. -/
theorem mul_elemUpp2_apply {q n p : ℕ} (hp1 : p + 1 < n) {R : Type*} [NonAssocSemiring R]
    (u₀ v₀ u₁ : R) (M : Matrix (Fin q) (Fin n) R) (i : Fin q) (j : Fin n) :
    (M * elemUpp2 n p u₀ v₀ u₁) i j =
      if (j : ℕ) = p then M i j * u₀
      else if (j : ℕ) = p + 1 then M i ⟨p, by omega⟩ * v₀ + M i j * u₁ else M i j := by
  rw [Matrix.mul_apply]; by_cases hjp : (j : ℕ) = p
  · rw [ite_eq_left hjp, Finset.sum_eq_single j (fun k _ hk ↦ by
      have hkj : (k : ℕ) ≠ (j : ℕ) := fun e ↦ hk (Fin.ext e)
      rw [elemUpp2_def, biupp_apply, ite_eq_right hkj, ite_eq_right (by omega), mul_zero])
      (by simp), elemUpp2_def, biupp_apply, ite_eq_left rfl, ite_eq_left ⟨by omega, by omega⟩,
      ite_eq_left hjp]
  · rw [ite_eq_right hjp]; by_cases hjp1 : (j : ℕ) = p + 1
    · rw [ite_eq_left hjp1]; let pFin : Fin n := ⟨p, by omega⟩
      have hne : pFin ≠ j := fun e ↦ by have := congrArg Fin.val e; dsimp [pFin] at this; omega
      rw [Finset.sum_eq_add pFin j hne (fun k _ ⟨hk1, hk2⟩ ↦ by
        have hkp : (k : ℕ) ≠ p := fun e ↦ hk1 (Fin.ext e)
        have hkj : (k : ℕ) ≠ (j : ℕ) := fun e ↦ hk2 (Fin.ext e)
        rw [elemUpp2_def, biupp_apply, ite_eq_right hkj, ite_eq_right (by omega), mul_zero])
        (by simp) (by simp)]
      congr 1
      · rw [elemUpp2_def, biupp_apply]; dsimp only [pFin]
        rw [ite_eq_right (by omega), ite_eq_left ⟨hjp1, le_rfl, by omega⟩, ite_eq_left rfl]
      · rw [elemUpp2_def, biupp_apply, ite_eq_left rfl, ite_eq_left ⟨by omega, by omega⟩,
          ite_eq_right hjp]
    · rw [ite_eq_right hjp1, Finset.sum_eq_single j (fun k _ hk ↦ by
        have hkj : (k : ℕ) ≠ (j : ℕ) := fun e ↦ hk (Fin.ext e)
        rw [elemUpp2_def, biupp_apply, ite_eq_right hkj]
        by_cases hs : (j : ℕ) = (k : ℕ) + 1 ∧ p ≤ (k : ℕ) ∧ (k : ℕ) < p + 2
        · rw [ite_eq_left hs, ite_eq_right (by omega), mul_zero]
        · rw [ite_eq_right hs, mul_zero]) (by simp),
        elemUpp2_def, biupp_apply, ite_eq_left rfl, ite_eq_right (by omega), mul_one]
/-- Strict commutation of `elemUpp2 n p u₀ v₀ u₁` past any `bilow n a b xBar x` whose active
interval `[a, b)` is disjoint from `{p - 1, p, p + 1}`. -/
theorem elemUpp2_mul_bilow_comm {n p a b : ℕ} (hp1 : p + 1 < n) {R : Type*} [NonAssocSemiring R]
    (u₀ v₀ u₁ : R) (xBar x : ℕ → R)
    (hdisj : ∀ q, p ≤ q + 1 → q ≤ p + 1 → ¬ (a ≤ q ∧ q < b)) :
    elemUpp2 n p u₀ v₀ u₁ * bilow n a b xBar x =
      bilow n a b xBar x * elemUpp2 n p u₀ v₀ u₁ := by
  have hd : ∀ (r c : Fin n), ((r : ℕ) = p ∨ (r : ℕ) = p + 1 ∨ (c : ℕ) = p ∨ (c : ℕ) = p + 1) →
      bilow n a b xBar x r c = if (r : ℕ) = (c : ℕ) then 1 else 0 := fun r c hrc ↦ by
    rw [bilow_apply]; by_cases h : (r : ℕ) = (c : ℕ)
    · rw [ite_eq_left h, ite_eq_left h]
      exact ite_eq_right (hdisj _ (by omega) (by omega))
    · rw [ite_eq_right h, ite_eq_right h]
      exact ite_eq_right (fun ⟨hs, h1, h2⟩ ↦ hdisj _ (by omega) (by omega) ⟨h1, h2⟩)
  ext i j; rw [elemUpp2_mul_apply hp1, mul_elemUpp2_apply hp1]
  by_cases hi : (i : ℕ) = p ∨ (i : ℕ) = p + 1
  · rw [hd i j (hi.elim Or.inl (Or.inr ∘ Or.inl)), hd ⟨p + 1, hp1⟩ j (Or.inr (Or.inl rfl)),
      hd i ⟨p, by omega⟩ (Or.inr (Or.inr (Or.inl rfl)))]
    split_ifs <;> try (exfalso; dsimp at *; omega)
    all_goals simp
  · by_cases hj : (j : ℕ) = p ∨ (j : ℕ) = p + 1
    · rw [hd i j (Or.inr (Or.inr hj)), hd i ⟨p, by omega⟩ (Or.inr (Or.inr (Or.inl rfl)))]
      split_ifs <;> try (exfalso; dsimp at *; omega)
      all_goals simp
    · rw [ite_eq_right (fun h ↦ hi (Or.inl h)), ite_eq_right (fun h ↦ hi (Or.inr h)),
        ite_eq_right (fun h ↦ hj (Or.inl h)), ite_eq_right (fun h ↦ hj (Or.inr h))]
/-- Strict commutation of `elemLow n p u v` past any `bilow n a b xBar x` with `p + 2 ≤ a`. -/
theorem elemLow_mul_bilow_comm {n p a b : ℕ} (hp1 : p + 1 < n) (hpa : p + 2 ≤ a)
    {R : Type*} [CommSemiring R] (u v : R) (xBar x : ℕ → R) :
    elemLow n p u v * bilow n a b xBar x = bilow n a b xBar x * elemLow n p u v := by
  have h1 : ∀ (M : Matrix (Fin n) (Fin n) R) (i j : Fin n), (elemLow n p u v * M) i j =
      if (i : ℕ) = p then u * M i j
      else if (i : ℕ) = p + 1 then M i j + v * M ⟨p, by omega⟩ j else M i j := by
    intro M i j; rw [elemLow_def, bilow_mul_apply]; by_cases hip : (i : ℕ) = p
    · rw [ite_eq_left hip, ite_eq_left ⟨by omega, by omega⟩]; by_cases h0 : 0 < (i : ℕ)
      · rw [dite_eq_left h0, ite_eq_right (by omega), zero_mul, add_zero]
      · rw [dite_eq_right h0, add_zero]
    · rw [ite_eq_right hip]; by_cases hip1 : (i : ℕ) = p + 1
      · rw [ite_eq_left hip1, ite_eq_right (by omega), one_mul, dite_eq_left (by omega),
          ite_eq_left ⟨by omega, by omega⟩,
          show (⟨(i : ℕ) - 1, _⟩ : Fin n) = ⟨p, by omega⟩ from Fin.ext (by dsimp; omega)]
      · rw [ite_eq_right hip1, ite_eq_right (by omega), one_mul]; by_cases h0 : 0 < (i : ℕ)
        · rw [dite_eq_left h0, ite_eq_right (by omega), zero_mul, add_zero]
        · rw [dite_eq_right h0, add_zero]
  have h2 : ∀ (M : Matrix (Fin n) (Fin n) R) (i j : Fin n), (M * elemLow n p u v) i j =
      if (j : ℕ) = p then M i j * u + M i ⟨p + 1, hp1⟩ * v else M i j := by
    intro M i j; have ht := elemUpp2_mul_apply hp1 u v 1 Mᵀ j i
    rw [elemUpp2_one_right, ← transpose_elemLow, ← Matrix.transpose_mul, transpose_apply] at ht
    simpa [mul_comm] using ht
  have hd : ∀ (r c : Fin n), ((r : ℕ) ≤ p + 1 ∨ (c : ℕ) ≤ p + 1) →
      bilow n a b xBar x r c = if (r : ℕ) = (c : ℕ) then 1 else 0 := fun r c hrc ↦ by
    rw [bilow_apply]; by_cases h : (r : ℕ) = (c : ℕ)
    · rw [ite_eq_left h, ite_eq_left h, ite_eq_right (by omega)]
    · rw [ite_eq_right h, ite_eq_right h, ite_eq_right (by omega)]
  ext i j; rw [h1, h2]; by_cases hij : (i : ℕ) ≤ p + 1 ∨ (j : ℕ) ≤ p + 1
  · rw [hd i j hij, hd ⟨p, by omega⟩ j (Or.inl (by dsimp; omega)),
      hd i ⟨p + 1, hp1⟩ (Or.inr (by dsimp; omega))]
    split_ifs <;> try (exfalso; dsimp at *; omega)
    all_goals simp
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

end ElemCarriers

/-! ### 2. Local $O(m)$ left elementary upper update `leftMulElemUppBD` -/

section LeftMulElemUpp

private lemma mul_zero_or_one {R : Type*} [Semiring R] {a b : R}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) : a * b = 0 ∨ a * b = 1 := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
private theorem lowerFactor_congr_band {n m : ℕ} {R : Type*} [Zero R] [One R]
    {B₁ B₂ : BDRep n m R} {k : ℕ} (hk : 1 ≤ k)
    (hbar : ∀ (i : Fin n) (j : Fin m), (i : ℕ) = (j : ℕ) + k → B₁.gBar i j = B₂.gBar i j)
    (hg : ∀ (i : Fin n) (j : Fin m), (i : ℕ) = (j : ℕ) + k → B₁.g i j = B₂.g i j) :
    B₁.lowerFactor k = B₂.lowerFactor k := by
  rw [BDRep.lowerFactor_eq_bilow_zero _ hk, BDRep.lowerFactor_eq_bilow_zero _ hk]
  refine bilow_congr_active (fun q hq ↦ ?_) (fun q _ ↦ ?_)
  · rw [ite_eq_left ⟨Nat.zero_le _, hq⟩, ite_eq_left ⟨Nat.zero_le _, hq⟩]
    split_ifs with hp <;> [exact hbar _ _ (by dsimp; omega); rfl]
  · rw [ite_eq_left ⟨Nat.zero_le _, by omega⟩, ite_eq_left ⟨Nat.zero_le _, by omega⟩]
    split_ifs with hp <;> [exact hg _ _ (by dsimp; omega); rfl]
private theorem diagFactor_congr_band {n m : ℕ} {R : Type*} [Zero R] {B₁ B₂ : BDRep n m R}
    (hg : ∀ (i : Fin n) (j : Fin m), (i : ℕ) = (j : ℕ) → B₁.g i j = B₂.g i j) :
    B₁.diagFactor = B₂.diagFactor := by
  ext i j; rw [BDRep.diagFactor_def, BDRep.diagFactor_def,
    Matrix.rectDiagMatrix_apply, Matrix.rectDiagMatrix_apply]
  split_ifs with hij <;> [exact hg _ _ rfl; rfl]
private theorem upperFactor_congr_band {n m : ℕ} {R : Type*} [Zero R] [One R]
    {B₁ B₂ : BDRep n m R} {l : ℕ} (hl : 1 ≤ l)
    (hbar : ∀ (i : Fin n) (j : Fin m), (j : ℕ) = (i : ℕ) + l → B₁.gBar i j = B₂.gBar i j)
    (hg : ∀ (i : Fin n) (j : Fin m), (j : ℕ) = (i : ℕ) + l → B₁.g i j = B₂.g i j) :
    B₁.upperFactor l = B₂.upperFactor l := by
  rw [BDRep.upperFactor_eq_biupp_zero _ hl, BDRep.upperFactor_eq_biupp_zero _ hl]
  refine biupp_congr_active (fun q hq ↦ ?_) (fun q _ ↦ ?_)
  · rw [ite_eq_left ⟨Nat.zero_le _, hq⟩, ite_eq_left ⟨Nat.zero_le _, hq⟩]
    split_ifs with hp <;> [exact hbar _ _ (by dsimp; omega); rfl]
  · rw [ite_eq_left ⟨Nat.zero_le _, by omega⟩, ite_eq_left ⟨Nat.zero_le _, by omega⟩]
    split_ifs with hp <;> [exact hg _ _ (by dsimp; omega); rfl]
private structure StepLowerScalars (R : Type*) where (xb'₀ x'₀ xb'₁ x'₁ u'₀ v'₀ u'₁ : R)
private def calcStepLower {R : Type*} [Field R] [DecidableEq R] (u₀ v₀ u₁ xb₀ x₀ xb₁ x₁ : R) :
    StepLowerScalars R :=
  let w₀ := u₀ * xb₀ + v₀ * x₀
  let z₁ : R := if w₀ ≠ 0 then u₁ * xb₁ * (u₀ * xb₀) / w₀ else u₁ * xb₁
  { xb'₀ := if w₀ ≠ 0 then 1 else if x₀ = 0 then 1 else 0
    x'₀ := if w₀ ≠ 0 then u₁ * x₀ / w₀ else if x₀ = 0 then 0 else u₁ * x₀
    xb'₁ := if z₁ ≠ 0 then 1 else if x₁ = 0 then 1 else 0
    x'₁ := if z₁ ≠ 0 then x₁ / z₁ else if x₁ = 0 then 0 else x₁
    u'₀ := if w₀ ≠ 0 then w₀ else if x₀ = 0 then 0 else 1
    v'₀ := if w₀ ≠ 0 then v₀ * xb₁ else if x₀ = 0 then v₀ * xb₁ else 0
    u'₁ := if z₁ ≠ 0 then z₁ else if x₁ = 0 then 0 else 1 }
private theorem calcStepLower_unit {R : Type*} [Field R] [DecidableEq R]
    (u₀ v₀ u₁ xb₀ x₀ xb₁ x₁ : R) : let s := calcStepLower u₀ v₀ u₁ xb₀ x₀ xb₁ x₁
    (s.xb'₀ = 0 ∨ s.xb'₀ = 1) ∧ (s.xb'₁ = 0 ∨ s.xb'₁ = 1) ∧
      (x₀ = 0 → s.xb'₀ = 1 ∧ s.x'₀ = 0) ∧ (x₁ = 0 → s.xb'₁ = 1 ∧ s.x'₁ = 0) := by
  dsimp [calcStepLower]; exact ⟨by split_ifs <;> simp, by split_ifs <;> simp,
    fun hx0 ↦ by simp [hx0], fun hx1 ↦ by simp [hx1]⟩
private theorem calcStepLower_eqns {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {u₀ v₀ u₁ xb₀ x₀ xb₁ x₁ : R} (hu₀ : 0 ≤ u₀) (hv₀ : 0 ≤ v₀) (hu₁ : 0 ≤ u₁)
    (hxb₀ : 0 ≤ xb₀) (hx₀ : 0 ≤ x₀) (hxb₁ : 0 ≤ xb₁) (hx₁ : 0 ≤ x₁) :
    let s := calcStepLower u₀ v₀ u₁ xb₀ x₀ xb₁ x₁
    0 ≤ s.xb'₀ ∧ 0 ≤ s.x'₀ ∧ 0 ≤ s.xb'₁ ∧ 0 ≤ s.x'₁ ∧ 0 ≤ s.u'₀ ∧ 0 ≤ s.v'₀ ∧ 0 ≤ s.u'₁ ∧
      s.xb'₀ * s.u'₀ = u₀ * xb₀ + v₀ * x₀ ∧ s.x'₀ * s.u'₀ = u₁ * x₀ ∧
      s.xb'₀ * s.v'₀ = v₀ * xb₁ ∧ s.x'₀ * s.v'₀ + s.xb'₁ * s.u'₁ = u₁ * xb₁ ∧
      s.x'₁ * s.u'₁ = x₁ := by
  let w₀ := u₀ * xb₀ + v₀ * x₀
  let z₁ : R := if w₀ ≠ 0 then u₁ * xb₁ * (u₀ * xb₀) / w₀ else u₁ * xb₁
  have hw₀ : 0 ≤ w₀ := add_nonneg (mul_nonneg hu₀ hxb₀) (mul_nonneg hv₀ hx₀)
  set s := calcStepLower u₀ v₀ u₁ xb₀ x₀ xb₁ x₁
  have h0 : 0 ≤ s.xb'₀ ∧ 0 ≤ s.x'₀ ∧ 0 ≤ s.u'₀ ∧ 0 ≤ s.v'₀ ∧ 0 ≤ z₁ ∧ s.xb'₀ * s.u'₀ = w₀ ∧
      s.x'₀ * s.u'₀ = u₁ * x₀ ∧ s.xb'₀ * s.v'₀ = v₀ * xb₁ ∧ z₁ + s.x'₀ * s.v'₀ = u₁ * xb₁ := by
    dsimp [s, calcStepLower, z₁, w₀]; by_cases hw : u₀ * xb₀ + v₀ * x₀ = 0
    · simp only [hw, not_true_eq_false, ↓reduceIte]
      have hvx : v₀ * x₀ = 0 := by linarith [mul_nonneg hu₀ hxb₀, mul_nonneg hv₀ hx₀]
      by_cases hx : x₀ = 0
      · simp [hx, zero_le_one, mul_nonneg hv₀ hxb₁, mul_nonneg hu₁ hxb₁]
      · simp [hx, (mul_eq_zero.mp hvx).resolve_right hx, zero_le_one, mul_nonneg hu₁ hx₀,
          mul_nonneg hu₁ hxb₁]
    · simp only [hw, not_false_eq_true, ↓reduceIte]
      refine ⟨zero_le_one, div_nonneg (mul_nonneg hu₁ hx₀) hw₀, hw₀, mul_nonneg hv₀ hxb₁,
        div_nonneg (mul_nonneg (mul_nonneg hu₁ hxb₁) (mul_nonneg hu₀ hxb₀)) hw₀,
        one_mul _, div_mul_cancel₀ _ hw, one_mul _, ?_⟩
      exact (by ring : _ = u₁ * xb₁ * (u₀ * xb₀ + v₀ * x₀) / (u₀ * xb₀ + v₀ * x₀)).trans
        (mul_div_cancel_right₀ _ hw)
  obtain ⟨hxb0, hx0, hu0, hv0, hz1, eq1, eq2, eq3, eqz⟩ := h0
  have h1 : 0 ≤ s.xb'₁ ∧ 0 ≤ s.x'₁ ∧ 0 ≤ s.u'₁ ∧ s.xb'₁ * s.u'₁ = z₁ ∧ s.x'₁ * s.u'₁ = x₁ := by
    change 0 ≤ (if z₁ ≠ 0 then (1 : R) else if x₁ = 0 then 1 else 0) ∧
      0 ≤ (if z₁ ≠ 0 then x₁ / z₁ else if x₁ = 0 then 0 else x₁) ∧
      0 ≤ (if z₁ ≠ 0 then z₁ else if x₁ = 0 then 0 else 1) ∧
      (if z₁ ≠ 0 then (1 : R) else if x₁ = 0 then 1 else 0) *
        (if z₁ ≠ 0 then z₁ else if x₁ = 0 then 0 else 1) = z₁ ∧
      (if z₁ ≠ 0 then x₁ / z₁ else if x₁ = 0 then 0 else x₁) *
        (if z₁ ≠ 0 then z₁ else if x₁ = 0 then 0 else 1) = x₁
    by_cases hz : z₁ = 0
    · simp only [ne_eq, hz, not_true_eq_false, ↓reduceIte]
      by_cases hx : x₁ = 0 <;> simp [hx, zero_le_one, hx₁]
    · simp only [ne_eq, hz, not_false_eq_true, ↓reduceIte]
      exact ⟨zero_le_one, div_nonneg hx₁ hz1, hz1, one_mul _, div_mul_cancel₀ _ hz⟩
  exact ⟨hxb0, hx0, h1.1, h1.2.1, hu0, hv0, h1.2.2.1, eq1, eq2, eq3, by linarith [h1.2.2.2.1],
    h1.2.2.2.2⟩
private def lowerSlotBar {n m : ℕ} {R : Type*} [One R] (B : BDRep n m R) (k q : ℕ) : R :=
  if hq : q + 1 < n ∧ q + 1 - k < m ∧ k ≤ q + 1 then B.gBar ⟨q + 1, hq.1⟩ ⟨q + 1 - k, hq.2.1⟩ else 1
private def lowerSlotOff {n m : ℕ} {R : Type*} [Zero R] (B : BDRep n m R) (k q : ℕ) : R :=
  if hq : q + 1 < n ∧ q + 1 - k < m ∧ k ≤ q + 1 then B.g ⟨q + 1, hq.1⟩ ⟨q + 1 - k, hq.2.1⟩ else 0
private def stepElemUpp2Lower {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (p k : ℕ) (st : R × R × R) (B : BDRep n m R) : BDRep n m R × (R × R × R) :=
  let s := calcStepLower st.1 st.2.1 st.2.2
    (lowerSlotBar B k p) (lowerSlotOff B k p) (lowerSlotBar B k (p + 1)) (lowerSlotOff B k (p + 1))
  ({ gBar := of fun (i : Fin n) (j : Fin m) ↦
       if (i : ℕ) = (j : ℕ) + k then
         if (i : ℕ) = p + 1 then s.xb'₀ else if (i : ℕ) = p + 2 then s.xb'₁ else B.gBar i j
       else B.gBar i j
     g := of fun (i : Fin n) (j : Fin m) ↦
       if (i : ℕ) = (j : ℕ) + k then
         if (i : ℕ) = p then st.1 * B.g i j else if (i : ℕ) = p + 1 then s.x'₀
         else if (i : ℕ) = p + 2 then s.x'₁ else B.g i j
       else B.g i j }, (s.u'₀, s.v'₀, s.u'₁))
private theorem stepElemUpp2Lower_unit {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (p k : ℕ) (st : R × R × R) {B : BDRep n m R} (hunit : B.IsUnitNormalized) :
    (stepElemUpp2Lower p k st B).1.IsUnitNormalized := by
  obtain ⟨hu0, hu1, _, _⟩ := calcStepLower_unit st.1 st.2.1 st.2.2
    (lowerSlotBar B k p) (lowerSlotOff B k p) (lowerSlotBar B k (p + 1)) (lowerSlotOff B k (p + 1))
  intro i j hij; dsimp [stepElemUpp2Lower]; split_ifs
  exacts [hu0, hu1, hunit i j hij, hunit i j hij]
private theorem stepElemUpp2Lower_spec {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {p k : ℕ} (hp1 : p + 1 < n) (hk1 : 1 ≤ k) {st : R × R × R} {B : BDRep n m R}
    (hu₀ : 0 ≤ st.1) (hv₀ : 0 ≤ st.2.1) (hu₁ : 0 ≤ st.2.2) (hB : B.IsNonneg) :
    let res := stepElemUpp2Lower p k st B
    (∀ k', 1 ≤ k' → k' ≠ k → res.1.lowerFactor k' = B.lowerFactor k') ∧
      res.1.diagFactor = B.diagFactor ∧ (∀ l, 1 ≤ l → res.1.upperFactor l = B.upperFactor l) ∧
      res.1.IsNonneg ∧ 0 ≤ res.2.1 ∧ 0 ≤ res.2.2.1 ∧ 0 ≤ res.2.2.2 ∧
      elemUpp2 n p st.1 st.2.1 st.2.2 * B.lowerFactor k =
        res.1.lowerFactor k * elemUpp2 n p res.2.1 res.2.2.1 res.2.2.2 := by
  set res := stepElemUpp2Lower p k st B
  set s := calcStepLower st.1 st.2.1 st.2.2
    (lowerSlotBar B k p) (lowerSlotOff B k p) (lowerSlotBar B k (p + 1)) (lowerSlotOff B k (p + 1))
  obtain ⟨_, _, hsupp0, hsupp1⟩ := calcStepLower_unit st.1 st.2.1 st.2.2
    (lowerSlotBar B k p) (lowerSlotOff B k p) (lowerSlotBar B k (p + 1)) (lowerSlotOff B k (p + 1))
  have hgBar : ∀ (i : Fin n) (j : Fin m), res.1.gBar i j = if (i : ℕ) = (j : ℕ) + k then
      if (i : ℕ) = p + 1 then s.xb'₀ else if (i : ℕ) = p + 2 then s.xb'₁ else B.gBar i j
    else B.gBar i j := fun _ _ ↦ rfl
  have hg : ∀ (i : Fin n) (j : Fin m), res.1.g i j = if (i : ℕ) = (j : ℕ) + k then
      if (i : ℕ) = p then st.1 * B.g i j else if (i : ℕ) = p + 1 then s.x'₀
      else if (i : ℕ) = p + 2 then s.x'₁ else B.g i j
    else B.g i j := fun _ _ ↦ rfl
  have hxb_nn : ∀ q, 0 ≤ lowerSlotBar B k q := fun q ↦ by
    dsimp [lowerSlotBar]; split_ifs; exacts [hB.1 _ _ (by dsimp; omega), zero_le_one]
  have hx_nn : ∀ q, 0 ≤ lowerSlotOff B k q := fun q ↦ by
    dsimp [lowerSlotOff]; split_ifs; exacts [hB.2 _ _, le_rfl]
  obtain ⟨hxb0_nn, hx0_nn, hxb1_nn, hx1_nn, hu0_nn, hv0_nn, hu1_nn,
    h_pp, h_p1p, h_pp1, h_p1p1, h_p2p1⟩ :=
    calcStepLower_eqns hu₀ hv₀ hu₁ (hxb_nn p) (hx_nn p) (hxb_nn (p + 1)) (hx_nn (p + 1))
  refine ⟨fun k' hk1' _ ↦ lowerFactor_congr_band hk1'
      (fun i j _ ↦ by rw [hgBar, ite_eq_right (by omega)])
      (fun i j _ ↦ by rw [hg, ite_eq_right (by omega)]),
    diagFactor_congr_band (fun i j _ ↦ by rw [hg, ite_eq_right (by omega)]),
    fun l hl1 ↦ upperFactor_congr_band hl1
      (fun i j _ ↦ by rw [hgBar, ite_eq_right (by omega)])
      (fun i j _ ↦ by rw [hg, ite_eq_right (by omega)]),
    ⟨fun i j hij ↦ by rw [hgBar]; split_ifs; exacts [hxb0_nn, hxb1_nn, hB.1 i j hij, hB.1 i j hij],
      fun i j ↦ by
        rw [hg]; split_ifs; exacts [mul_nonneg hu₀ (hB.2 i j), hx0_nn, hx1_nn, hB.2 i j, hB.2 i j]⟩,
    hu0_nn, hv0_nn, hu1_nn, ?_⟩
  let xbOut : ℕ → R := fun q ↦
    if q = p then s.xb'₀ else if q = p + 1 then s.xb'₁ else lowerSlotBar B k q
  let xOut : ℕ → R := fun q ↦ if q + 1 = p then st.1 * lowerSlotOff B k q
    else if q = p then s.x'₀ else if q = p + 1 then s.x'₁ else lowerSlotOff B k q
  have hLf : res.1.lowerFactor k = bilow n 0 n xbOut xOut := by
    rw [res.1.lowerFactor_eq_bilow_zero hk1]
    refine bilow_congr_active (fun q hq ↦ ?_) (fun q _ ↦ ?_)
    · rw [ite_eq_left ⟨Nat.zero_le _, hq⟩, ite_eq_left ⟨Nat.zero_le _, hq⟩]
      by_cases ha : q + 1 < n ∧ q + 1 - k < m ∧ k ≤ q + 1
      · rw [dite_eq_left ha, hgBar]; dsimp only [xbOut, lowerSlotBar]
        rw [ite_eq_left (by omega), dite_eq_left ha]
        by_cases hqp : q = p; · subst hqp; simp
        by_cases hqp1 : q = p + 1; · subst hqp1; simp
        rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hqp, ite_eq_right hqp1]
      · rw [dite_eq_right ha]; dsimp only [xbOut, lowerSlotBar]
        by_cases hqp : q = p
        · subst hqp; rw [ite_eq_left rfl]; exact (hsupp0 (dite_eq_right ha)).1.symm
        by_cases hqp1 : q = p + 1
        · subst hqp1; rw [ite_eq_right (by omega), ite_eq_left rfl]
          exact (hsupp1 (dite_eq_right ha)).1.symm
        rw [ite_eq_right hqp, ite_eq_right hqp1, dite_eq_right ha]
    · rw [ite_eq_left ⟨Nat.zero_le _, by omega⟩, ite_eq_left ⟨Nat.zero_le _, by omega⟩]
      by_cases ha : q + 1 < n ∧ q + 1 - k < m ∧ k ≤ q + 1
      · rw [dite_eq_left ha, hg]; dsimp only [xOut, lowerSlotOff]
        rw [ite_eq_left (by omega), dite_eq_left ha]
        by_cases hqm1 : q + 1 = p; · rw [ite_eq_left hqm1, ite_eq_left hqm1]
        by_cases hqp : q = p; · subst hqp; simp
        by_cases hqp1 : q = p + 1; · subst hqp1; simp [hqm1]
        rw [ite_eq_right hqm1, ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right hqm1, ite_eq_right hqp, ite_eq_right hqp1]
      · rw [dite_eq_right ha]; dsimp only [xOut, lowerSlotOff]
        by_cases hqm1 : q + 1 = p; · rw [ite_eq_left hqm1, dite_eq_right ha, mul_zero]
        by_cases hqp : q = p
        · subst hqp; rw [ite_eq_right hqm1, ite_eq_left rfl]
          exact (hsupp0 (dite_eq_right ha)).2.symm
        by_cases hqp1 : q = p + 1
        · subst hqp1; rw [ite_eq_right hqm1, ite_eq_right hqp, ite_eq_left rfl]
          exact (hsupp1 (dite_eq_right ha)).2.symm
        rw [ite_eq_right hqm1, ite_eq_right hqp, ite_eq_right hqp1, dite_eq_right ha]
  rw [B.lowerFactor_eq_bilow_zero hk1, hLf]
  change elemUpp2 n p st.1 st.2.1 st.2.2 * bilow n 0 n (lowerSlotBar B k) (lowerSlotOff B k) =
    bilow n 0 n xbOut xOut * elemUpp2 n p s.u'₀ s.v'₀ s.u'₁
  ext i j; rw [elemUpp2_mul_apply hp1, mul_elemUpp2_apply hp1]
  simp only [bilow_zero_self_apply]; dsimp only [xbOut, xOut]
  split_ifs <;> try (exfalso; omega)
  all_goals try simp only [mul_zero, zero_mul, add_zero, zero_add]
  all_goals (first
    | (rw [show (i : ℕ) = p by omega, show (j : ℕ) = p by omega]; exact h_pp.symm)
    | (rw [show (j : ℕ) = p by omega]; exact h_p1p.symm)
    | exact h_pp1.symm
    | (rw [show (i : ℕ) = p + 1 by omega]; exact h_p1p1.symm)
    | (rw [show (j : ℕ) = p + 1 by omega]; exact h_p2p1.symm))
private def sweepLowerSteps {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (p kLo : ℕ) : ℕ → BDRep n m R × (R × R × R) → BDRep n m R × (R × R × R)
  | 0, acc => acc
  | d + 1, acc => sweepLowerSteps p kLo d (stepElemUpp2Lower p (kLo + d) acc.2 acc.1)
private theorem sweepLowerSteps_unit {n m : ℕ} {R : Type*} [Field R] [DecidableEq R] (p kLo : ℕ) :
    ∀ (d : ℕ) (acc : BDRep n m R × (R × R × R)),
      acc.1.IsUnitNormalized → (sweepLowerSteps p kLo d acc).1.IsUnitNormalized
  | 0, _, h => h
  | d + 1, acc, h => sweepLowerSteps_unit p kLo d _ (stepElemUpp2Lower_unit p (kLo + d) acc.2 h)
private theorem sweepLowerSteps_spec {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {p kLo : ℕ} (hp1 : p + 1 < n) (hkLo : 1 ≤ kLo) :
    ∀ (d : ℕ) (acc : BDRep n m R × (R × R × R)), kLo + d ≤ n →
      0 ≤ acc.2.1 → 0 ≤ acc.2.2.1 → 0 ≤ acc.2.2.2 → acc.1.IsNonneg →
        let res := sweepLowerSteps p kLo d acc
        (∀ k', 1 ≤ k' → (k' < kLo ∨ kLo + d ≤ k') → res.1.lowerFactor k' = acc.1.lowerFactor k') ∧
          res.1.diagFactor = acc.1.diagFactor ∧
          (∀ l, 1 ≤ l → res.1.upperFactor l = acc.1.upperFactor l) ∧
          res.1.IsNonneg ∧ 0 ≤ res.2.1 ∧ 0 ≤ res.2.2.1 ∧ 0 ≤ res.2.2.2 ∧
          elemUpp2 n p acc.2.1 acc.2.2.1 acc.2.2.2 * rangeProdDesc kLo (kLo + d) acc.1.lowerFactor =
            rangeProdDesc kLo (kLo + d) res.1.lowerFactor * elemUpp2 n p res.2.1 res.2.2.1 res.2.2.2
  | 0, acc, _, hu0, hv0, hu1, hB =>
    ⟨fun _ _ _ ↦ rfl, rfl, fun _ _ ↦ rfl, hB, hu0, hv0, hu1, by simp [sweepLowerSteps]⟩
  | d + 1, acc, hdn, hu0, hv0, hu1, hB => by
    have hstep := stepElemUpp2Lower_spec hp1 (by omega : 1 ≤ kLo + d) hu0 hv0 hu1 hB
    set mid := stepElemUpp2Lower p (kLo + d) acc.2 acc.1
    obtain ⟨hm_Lf, hm_D, hm_U, hm_nn, hmu0, hmv0, hmu1, hm_eq⟩ := hstep
    have hrec := sweepLowerSteps_spec hp1 hkLo d mid (by omega) hmu0 hmv0 hmu1 hm_nn
    set fin := sweepLowerSteps p kLo d mid
    obtain ⟨hr_Lf, hr_D, hr_U, hr_nn, hru0, hrv0, hru1, hr_eq⟩ := hrec
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧
      elemUpp2 n p acc.2.1 acc.2.2.1 acc.2.2.2 * rangeProdDesc kLo (kLo + (d + 1)) acc.1.lowerFactor
        = rangeProdDesc kLo (kLo + (d + 1)) fin.1.lowerFactor *
          elemUpp2 n p fin.2.1 fin.2.2.1 fin.2.2.2
    refine ⟨fun k' hk1' _ ↦ (hr_Lf k' hk1' (by omega)).trans (hm_Lf k' hk1' (by omega)),
      hr_D.trans hm_D, fun l hl1 ↦ (hr_U l hl1).trans (hm_U l hl1), hr_nn, hru0, hrv0, hru1, ?_⟩
    have hrest : rangeProdDesc kLo (kLo + d) acc.1.lowerFactor =
        rangeProdDesc kLo (kLo + d) mid.1.lowerFactor :=
      rangeProdDesc_congr fun k _ _ ↦ (hm_Lf k (by omega) (by omega)).symm
    have htop : mid.1.lowerFactor (kLo + d) = fin.1.lowerFactor (kLo + d) :=
      (hr_Lf (kLo + d) (by omega) (Or.inr le_rfl)).symm
    rw [show kLo + (d + 1) = kLo + d + 1 from rfl,
      rangeProdDesc_succ_right (Nat.le_add_right kLo d),
      rangeProdDesc_succ_right (Nat.le_add_right kLo d), ← Matrix.mul_assoc, hm_eq, hrest,
      Matrix.mul_assoc, hr_eq, htop, Matrix.mul_assoc]
private structure StepUpperScalars (R : Type*) where (xb'₀ x'₀ xb'₁ x'₁ u'₁ v'₁ : R)
private def calcStepUpper {R : Type*} [Field R] [DecidableEq R] (u₀ v₀ u₁ xb₀ x₀ xb₁ x₁ : R) :
    StepUpperScalars R :=
  let w := u₀ * x₀ + v₀ * xb₁
  { xb'₀ := u₀ * xb₀
    x'₀ := if w ≠ 0 then w else if v₀ ≠ 0 then 1 else 0
    xb'₁ := if w ≠ 0 then u₁ * xb₁ else if v₀ ≠ 0 then 0 else u₁ * xb₁
    x'₁ := if w ≠ 0 then u₁ * x₁ * (u₀ * x₀) / w else u₁ * x₁
    u'₁ := if w ≠ 0 then 1 else if v₀ ≠ 0 then 0 else 1
    v'₁ := if w ≠ 0 then v₀ * x₁ / w else if v₀ ≠ 0 then v₀ * x₁ else 0 }
private theorem calcStepUpper_unit {R : Type*} [Field R] [DecidableEq R]
    {u₀ v₀ u₁ xb₀ x₀ xb₁ x₁ : R} (hu₀ : u₀ = 0 ∨ u₀ = 1) (hu₁ : u₁ = 0 ∨ u₁ = 1)
    (hxb₀ : xb₀ = 0 ∨ xb₀ = 1) (hxb₁ : xb₁ = 0 ∨ xb₁ = 1) :
    let s := calcStepUpper u₀ v₀ u₁ xb₀ x₀ xb₁ x₁
    (s.xb'₀ = 0 ∨ s.xb'₀ = 1) ∧ (s.xb'₁ = 0 ∨ s.xb'₁ = 1) ∧ (s.u'₁ = 0 ∨ s.u'₁ = 1) := by
  dsimp [calcStepUpper]; refine ⟨mul_zero_or_one hu₀ hxb₀, ?_, by split_ifs <;> simp⟩
  split_ifs; exacts [mul_zero_or_one hu₁ hxb₁, Or.inl rfl, mul_zero_or_one hu₁ hxb₁]
private theorem calcStepUpper_eqns {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {u₀ v₀ u₁ xb₀ x₀ xb₁ x₁ : R} (hu₀ : 0 ≤ u₀) (hv₀ : 0 ≤ v₀) (hu₁ : 0 ≤ u₁)
    (hxb₀ : 0 ≤ xb₀) (hx₀ : 0 ≤ x₀) (hxb₁ : 0 ≤ xb₁) (hx₁ : 0 ≤ x₁) :
    let s := calcStepUpper u₀ v₀ u₁ xb₀ x₀ xb₁ x₁
    0 ≤ s.xb'₀ ∧ 0 ≤ s.x'₀ ∧ 0 ≤ s.xb'₁ ∧ 0 ≤ s.x'₁ ∧ 0 ≤ s.u'₁ ∧ 0 ≤ s.v'₁ ∧
      (xb₁ = 1 → x₁ = 0 → u₁ = 1 → s.xb'₁ = 1 ∧ s.x'₁ = 0 ∧ s.u'₁ = 1) ∧
      s.xb'₀ = u₀ * xb₀ ∧ s.x'₀ * s.u'₁ = u₀ * x₀ + v₀ * xb₁ ∧ s.xb'₁ * s.u'₁ = u₁ * xb₁ ∧
      s.x'₀ * s.v'₁ = v₀ * x₁ ∧ s.xb'₁ * s.v'₁ + s.x'₁ = u₁ * x₁ := by
  dsimp [calcStepUpper]
  have hw0 : 0 ≤ u₀ * x₀ + v₀ * xb₁ := add_nonneg (mul_nonneg hu₀ hx₀) (mul_nonneg hv₀ hxb₁)
  by_cases hw : u₀ * x₀ + v₀ * xb₁ = 0
  · have hnot : ¬ (u₀ * x₀ + v₀ * xb₁ ≠ 0) := not_not.mpr hw
    rw [ite_eq_right hnot, ite_eq_right hnot, ite_eq_right hnot, ite_eq_right hnot,
      ite_eq_right hnot]
    have hvxb : v₀ * xb₁ = 0 := by linarith [mul_nonneg hu₀ hx₀, mul_nonneg hv₀ hxb₁]
    by_cases hv : v₀ = 0
    · refine ⟨mul_nonneg hu₀ hxb₀, by simp [hv], by simp [hv, mul_nonneg hu₁ hxb₁],
        mul_nonneg hu₁ hx₁, by simp [hv, zero_le_one], by simp [hv],
        by rintro rfl rfl rfl; simp [hv], rfl, ?_, by simp [hv], by simp [hv], by simp [hv]⟩
      rw [ite_eq_right (not_not.mpr hv), zero_mul, hw.symm]
    · have hxb1_0 : xb₁ = 0 := (mul_eq_zero.mp hvxb).resolve_left hv
      refine ⟨mul_nonneg hu₀ hxb₀, by simp [hv, zero_le_one], by simp [hv], mul_nonneg hu₁ hx₁,
        by simp [hv], by simp [hv, mul_nonneg hv₀ hx₁],
        fun h1 _ _ ↦ absurd (hxb1_0.symm.trans h1) zero_ne_one, rfl, ?_,
        by simp [hv, hxb1_0], by simp [hv], by simp [hv]⟩
      rw [ite_eq_left hv, ite_eq_left hv, mul_zero, hw.symm]
  · rw [ite_eq_left hw, ite_eq_left hw, ite_eq_left hw, ite_eq_left hw, ite_eq_left hw]
    refine ⟨mul_nonneg hu₀ hxb₀, hw0, mul_nonneg hu₁ hxb₁,
      div_nonneg (mul_nonneg (mul_nonneg hu₁ hx₁) (mul_nonneg hu₀ hx₀)) hw0,
      zero_le_one, div_nonneg (mul_nonneg hv₀ hx₁) hw0,
      by rintro rfl rfl rfl; simp, rfl, mul_one _, mul_one _, mul_div_cancel₀ _ hw, ?_⟩
    exact (by ring : _ = u₁ * x₁ * (u₀ * x₀ + v₀ * xb₁) / (u₀ * x₀ + v₀ * xb₁)).trans
      (mul_div_cancel_right₀ _ hw)
private def upperSlotBar {n m : ℕ} {R : Type*} [One R] (B : BDRep n m R) (l q : ℕ) : R :=
  if hq : q + 1 - l < n ∧ q + 1 < m ∧ l ≤ q + 1 then B.gBar ⟨q + 1 - l, hq.1⟩ ⟨q + 1, hq.2.1⟩ else 1
private def upperSlotOff {n m : ℕ} {R : Type*} [Zero R] (B : BDRep n m R) (l q : ℕ) : R :=
  if hq : q + 1 - l < n ∧ q + 1 < m ∧ l ≤ q + 1 then B.g ⟨q + 1 - l, hq.1⟩ ⟨q + 1, hq.2.1⟩ else 0
private def stepElemUpp2Upper {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (p l : ℕ) (st : R × R × R) (B : BDRep n m R) : BDRep n m R × (R × R × R) :=
  let q := p + l - 1
  let s := calcStepUpper st.1 st.2.1 st.2.2
    (upperSlotBar B l q) (upperSlotOff B l q) (upperSlotBar B l (q + 1)) (upperSlotOff B l (q + 1))
  ({ gBar := of fun (i : Fin n) (j : Fin m) ↦
       if (j : ℕ) = (i : ℕ) + l then
         if (j : ℕ) = q + 1 then s.xb'₀ else if (j : ℕ) = q + 2 then s.xb'₁ else B.gBar i j
       else B.gBar i j
     g := of fun (i : Fin n) (j : Fin m) ↦
       if (j : ℕ) = (i : ℕ) + l then
         if (j : ℕ) = q + 1 then s.x'₀ else if (j : ℕ) = q + 2 then s.x'₁ else B.g i j
       else B.g i j }, (s.u'₁, s.v'₁, 1))
private theorem stepElemUpp2Upper_unit {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (p : ℕ) {l : ℕ} (hl1 : 1 ≤ l) {st : R × R × R} {B : BDRep n m R}
    (hu0 : st.1 = 0 ∨ st.1 = 1) (hu1 : st.2.2 = 0 ∨ st.2.2 = 1) (hunit : B.IsUnitNormalized) :
    let res := stepElemUpp2Upper p l st B
    res.1.IsUnitNormalized ∧ (res.2.1 = 0 ∨ res.2.1 = 1) ∧ res.2.2.2 = 1 := by
  let q := p + l - 1
  have hxb_u : ∀ r, upperSlotBar B l r = 0 ∨ upperSlotBar B l r = 1 := fun r ↦ by
    dsimp [upperSlotBar]; split_ifs; exacts [hunit _ _ (by dsimp; omega), Or.inr rfl]
  obtain ⟨hub0, hub1, hu1'⟩ := calcStepUpper_unit
    (x₀ := upperSlotOff B l q) (x₁ := upperSlotOff B l (q + 1)) hu0 hu1 (hxb_u q) (hxb_u (q + 1))
  refine ⟨fun i j hij ↦ ?_, hu1', rfl⟩
  dsimp [stepElemUpp2Upper]; split_ifs; exacts [hub0, hub1, hunit i j hij, hunit i j hij]
private theorem stepElemUpp2Upper_spec {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {p l : ℕ} (hp1 : p + 1 < n) (hl1 : 1 ≤ l) (hpl : p + l < m)
    {st : R × R × R} {B : BDRep n m R}
    (hu₀ : 0 ≤ st.1) (hv₀ : 0 ≤ st.2.1) (hu₁ : 0 ≤ st.2.2)
    (hlast : p + l + 1 = m → st.2.2 = 1) (hB : B.IsNonneg) :
    let q := p + l - 1; let res := stepElemUpp2Upper p l st B
    (∀ k, 1 ≤ k → res.1.lowerFactor k = B.lowerFactor k) ∧ res.1.diagFactor = B.diagFactor ∧
      (∀ l', 1 ≤ l' → l' ≠ l → res.1.upperFactor l' = B.upperFactor l') ∧
      res.1.IsNonneg ∧ 0 ≤ res.2.1 ∧ 0 ≤ res.2.2.1 ∧ res.2.2.2 = 1 ∧
      (p + l + 1 = m → res.2.1 = 1) ∧
      elemUpp2 m q st.1 st.2.1 st.2.2 * B.upperFactor l =
        res.1.upperFactor l * elemUpp2 m (q + 1) res.2.1 res.2.2.1 1 := by
  let q := p + l - 1; set res := stepElemUpp2Upper p l st B
  set s := calcStepUpper st.1 st.2.1 st.2.2
    (upperSlotBar B l q) (upperSlotOff B l q) (upperSlotBar B l (q + 1)) (upperSlotOff B l (q + 1))
  have hgBar : ∀ (i : Fin n) (j : Fin m), res.1.gBar i j = if (j : ℕ) = (i : ℕ) + l then
      if (j : ℕ) = q + 1 then s.xb'₀ else if (j : ℕ) = q + 2 then s.xb'₁ else B.gBar i j
    else B.gBar i j := fun _ _ ↦ rfl
  have hg : ∀ (i : Fin n) (j : Fin m), res.1.g i j = if (j : ℕ) = (i : ℕ) + l then
      if (j : ℕ) = q + 1 then s.x'₀ else if (j : ℕ) = q + 2 then s.x'₁ else B.g i j
    else B.g i j := fun _ _ ↦ rfl
  have hqm : q + 1 < m := by omega
  have hxb_nn : ∀ r, 0 ≤ upperSlotBar B l r := fun r ↦ by
    dsimp [upperSlotBar]; split_ifs; exacts [hB.1 _ _ (by dsimp; omega), zero_le_one]
  have hx_nn : ∀ r, 0 ≤ upperSlotOff B l r := fun r ↦ by
    dsimp [upperSlotOff]; split_ifs; exacts [hB.2 _ _, le_rfl]
  obtain ⟨hxb0_nn, hx0_nn, hxb1_nn, hx1_nn, hu1_nn, hv1_nn, htail1,
    eq_pp, eq_pp1, eq_p1p1, eq_pp2, eq_p1p2⟩ :=
    calcStepUpper_eqns hu₀ hv₀ hu₁ (hxb_nn q) (hx_nn q) (hxb_nn (q + 1)) (hx_nn (q + 1))
  have h_end : p + l + 1 = m → s.xb'₁ = 1 ∧ s.x'₁ = 0 ∧ s.u'₁ = 1 := fun hm ↦ by
    have hnact : ¬ ((q + 1) + 1 - l < n ∧ (q + 1) + 1 < m ∧ l ≤ (q + 1) + 1) := by omega
    exact htail1 (dite_eq_right hnact) (dite_eq_right hnact) (hlast hm)
  refine ⟨fun k hk1 ↦ lowerFactor_congr_band hk1
      (fun i j _ ↦ by rw [hgBar, ite_eq_right (by omega)])
      (fun i j _ ↦ by rw [hg, ite_eq_right (by omega)]),
    diagFactor_congr_band (fun i j _ ↦ by rw [hg, ite_eq_right (by omega)]),
    fun l' hl1' _ ↦ upperFactor_congr_band hl1'
      (fun i j _ ↦ by rw [hgBar, ite_eq_right (by omega)])
      (fun i j _ ↦ by rw [hg, ite_eq_right (by omega)]),
    ⟨fun i j hij ↦ by rw [hgBar]; split_ifs; exacts [hxb0_nn, hxb1_nn, hB.1 i j hij, hB.1 i j hij],
      fun i j ↦ by rw [hg]; split_ifs; exacts [hx0_nn, hx1_nn, hB.2 i j, hB.2 i j]⟩,
    hu1_nn, hv1_nn, rfl, fun hm ↦ (h_end hm).2.2, ?_⟩
  let xbOut : ℕ → R := fun r ↦
    if r = q then s.xb'₀ else if r = q + 1 then s.xb'₁ else upperSlotBar B l r
  let xOut : ℕ → R := fun r ↦
    if r = q then s.x'₀ else if r = q + 1 then s.x'₁ else upperSlotOff B l r
  have hUf : res.1.upperFactor l = biupp m 0 m xbOut xOut := by
    rw [res.1.upperFactor_eq_biupp_zero hl1]
    refine biupp_congr_active (fun r hr ↦ ?_) (fun r hr1 ↦ ?_)
    · rw [ite_eq_left ⟨Nat.zero_le _, hr⟩, ite_eq_left ⟨Nat.zero_le _, hr⟩]
      by_cases hrq : r = q
      · subst hrq; dsimp [xbOut]
        rw [ite_eq_left rfl, dite_eq_left ⟨by omega, hqm, by omega⟩, hgBar]
        dsimp only; rw [ite_eq_left (by omega), ite_eq_left rfl]
      by_cases hrq1 : r = q + 1
      · subst hrq1; dsimp [xbOut]; rw [ite_eq_right (by omega), ite_eq_left rfl]
        by_cases ha : (q + 1) + 1 - l < n ∧ (q + 1) + 1 < m ∧ l ≤ (q + 1) + 1
        · rw [dite_eq_left ha, hgBar]; dsimp only
          rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left rfl]
        · rw [dite_eq_right ha]; exact (h_end (by omega)).1.symm
      dsimp [xbOut, upperSlotBar]; rw [ite_eq_right hrq, ite_eq_right hrq1]
      by_cases ha : r + 1 - l < n ∧ r + 1 < m ∧ l ≤ r + 1
      · rw [dite_eq_left ha, dite_eq_left ha, hgBar]; dsimp only
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [dite_eq_right ha, dite_eq_right ha]
    · rw [ite_eq_left ⟨Nat.zero_le _, by omega⟩, ite_eq_left ⟨Nat.zero_le _, by omega⟩]
      by_cases hrq : r = q
      · subst hrq; dsimp [xOut]; rw [ite_eq_left rfl, dite_eq_left ⟨by omega, hqm, by omega⟩, hg]
        dsimp only; rw [ite_eq_left (by omega), ite_eq_left rfl]
      by_cases hrq1 : r = q + 1
      · subst hrq1; dsimp [xOut]; rw [ite_eq_right (by omega), ite_eq_left rfl,
          dite_eq_left ⟨by omega, hr1, by omega⟩, hg]; dsimp only
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left rfl]
      dsimp [xOut, upperSlotOff]; rw [ite_eq_right hrq, ite_eq_right hrq1]
      by_cases ha : r + 1 - l < n ∧ r + 1 < m ∧ l ≤ r + 1
      · rw [dite_eq_left ha, dite_eq_left ha, hg]; dsimp only
        rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      · rw [dite_eq_right ha, dite_eq_right ha]
  rw [B.upperFactor_eq_biupp_zero hl1, hUf]
  change elemUpp2 m q st.1 st.2.1 st.2.2 * biupp m 0 m (upperSlotBar B l) (upperSlotOff B l) =
    biupp m 0 m xbOut xOut * elemUpp2 m (q + 1) s.u'₁ s.v'₁ 1
  ext i j; rw [elemUpp2_mul_apply hqm]; have := i.2; have := j.2
  by_cases hq2 : q + 2 < m
  · rw [mul_elemUpp2_apply hq2]; simp only [biupp_zero_self_apply]; dsimp only [xbOut, xOut]
    split_ifs <;> try (exfalso; omega)
    all_goals try simp only [mul_zero, zero_mul, add_zero, zero_add, mul_one]
    all_goals (first
      | (rw [show (i : ℕ) = q by omega]; exact eq_pp.symm)
      | (rw [show (i : ℕ) = q by omega]; exact eq_pp1.symm)
      | exact eq_pp2.symm
      | (rw [show (i : ℕ) = q + 1 by omega]; exact eq_p1p1.symm)
      | (rw [show (i : ℕ) = q + 1 by omega]; exact eq_p1p2.symm))
  · obtain ⟨hxb1_1, _, hu1_1⟩ := h_end (by omega)
    have h1 : elemUpp2 m (q + 1) s.u'₁ s.v'₁ 1 = 1 := by
      rw [elemUpp2_one_right, hu1_1, elemUpp_one_of_succ_eq (by omega)]
    rw [h1, Matrix.mul_one]
    have hbar1 : upperSlotBar B l (q + 1) = 1 := dite_eq_right (by omega)
    simp only [biupp_zero_self_apply]; dsimp only [xbOut, xOut]
    split_ifs <;> try (exfalso; omega)
    all_goals try simp only [mul_zero, add_zero]
    all_goals (first
      | (rw [show (i : ℕ) = q by omega]; exact eq_pp.symm)
      | (rw [show (i : ℕ) = q by omega]; rw [← mul_one s.x'₀, ← hu1_1]; exact eq_pp1.symm)
      | (rw [show (i : ℕ) = q + 1 by omega]; simp [hxb1_1, hbar1, hlast (by omega)]))
private def sweepUpperSteps {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (p lStart : ℕ) : ℕ → BDRep n m R × (R × R × R) → BDRep n m R × (R × R × R)
  | 0, acc => acc
  | d + 1, acc => sweepUpperSteps p (lStart + 1) d (stepElemUpp2Upper p lStart acc.2 acc.1)
private theorem sweepUpperSteps_unit {n m : ℕ} {R : Type*} [Field R] [DecidableEq R] (p : ℕ) :
    ∀ (lStart d : ℕ) {acc : BDRep n m R × (R × R × R)}, 1 ≤ lStart →
      (acc.2.1 = 0 ∨ acc.2.1 = 1) → (acc.2.2.2 = 0 ∨ acc.2.2.2 = 1) →
        acc.1.IsUnitNormalized → (sweepUpperSteps p lStart d acc).1.IsUnitNormalized
  | _, 0, _, _, _, _, h => h
  | lStart, d + 1, _, hl1, hu0, hu1, h => by
    obtain ⟨hmu, hru0, hru2⟩ := stepElemUpp2Upper_unit p hl1 hu0 hu1 h
    exact sweepUpperSteps_unit p (lStart + 1) d (by omega) hru0 (Or.inr hru2) hmu
private theorem sweepUpperSteps_spec {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] {p : ℕ} (hp1 : p + 1 < n) :
    ∀ (lStart d : ℕ) (acc : BDRep n m R × (R × R × R)), 1 ≤ lStart → p + lStart + d ≤ m →
      0 ≤ acc.2.1 → 0 ≤ acc.2.2.1 → 0 ≤ acc.2.2.2 →
        (p + lStart + 1 = m → acc.2.2.2 = 1) → acc.1.IsNonneg →
          let res := sweepUpperSteps p lStart d acc
          (∀ k, 1 ≤ k → res.1.lowerFactor k = acc.1.lowerFactor k) ∧
            res.1.diagFactor = acc.1.diagFactor ∧
            (∀ l', 1 ≤ l' → (l' < lStart ∨ lStart + d ≤ l') →
              res.1.upperFactor l' = acc.1.upperFactor l') ∧
            res.1.IsNonneg ∧ 0 ≤ res.2.1 ∧ 0 ≤ res.2.2.1 ∧
            (0 < d → p + lStart + d = m → res.2.1 = 1) ∧
            elemUpp2 m (p + lStart - 1) acc.2.1 acc.2.2.1 acc.2.2.2 *
                rangeProdAsc lStart (lStart + d) acc.1.upperFactor =
              rangeProdAsc lStart (lStart + d) res.1.upperFactor *
                elemUpp2 m (p + lStart + d - 1) res.2.1 res.2.2.1 (if d = 0 then acc.2.2.2 else 1)
  | _, 0, acc, _, _, hu0, hv0, _, _, hB =>
    ⟨fun _ _ ↦ rfl, rfl, fun _ _ _ ↦ rfl, hB, hu0, hv0, fun h _ ↦ by omega,
      by simp [sweepUpperSteps]⟩
  | lStart, d + 1, acc, hl1, hdm, hu0, hv0, hu1, hlast1, hB => by
    have hstep := stepElemUpp2Upper_spec hp1 hl1 (by omega) hu0 hv0 hu1 hlast1 hB
    set mid := stepElemUpp2Upper p lStart acc.2 acc.1
    obtain ⟨hm_L, hm_D, hm_U, hm_nn, hmu0, hmv0, hmu2, hm_end, hm_eq⟩ := hstep
    have hrec := sweepUpperSteps_spec hp1 (lStart + 1) d mid (by omega) (by omega)
      hmu0 hmv0 (hmu2 ▸ zero_le_one) (fun _ ↦ hmu2) hm_nn
    set fin := sweepUpperSteps p (lStart + 1) d mid
    obtain ⟨hr_L, hr_D, hr_U, hr_nn, hru0, hrv0, hr_end, hr_eq⟩ := hrec
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ (0 < d + 1 → p + lStart + (d + 1) = m → fin.2.1 = 1) ∧
      elemUpp2 m (p + lStart - 1) acc.2.1 acc.2.2.1 acc.2.2.2 *
          rangeProdAsc lStart (lStart + (d + 1)) acc.1.upperFactor =
        rangeProdAsc lStart (lStart + (d + 1)) fin.1.upperFactor *
          elemUpp2 m (p + lStart + (d + 1) - 1) fin.2.1 fin.2.2.1
            (if d + 1 = 0 then acc.2.2.2 else 1)
    refine ⟨fun k hk1 ↦ (hr_L k hk1).trans (hm_L k hk1), hr_D.trans hm_D,
      fun l' hl1' _ ↦ (hr_U l' hl1' (by omega)).trans (hm_U l' hl1' (by omega)),
      hr_nn, hru0, hrv0, fun _ h ↦ ?_, ?_⟩
    · rcases eq_or_ne d 0 with rfl | _; · exact hm_end (by omega)
      exact hr_end (by omega) (by omega)
    · have hrest : rangeProdAsc (lStart + 1) (lStart + 1 + d) acc.1.upperFactor =
          rangeProdAsc (lStart + 1) (lStart + 1 + d) mid.1.upperFactor :=
        rangeProdAsc_congr fun l _ _ ↦ (hm_U l (by omega) (by omega)).symm
      have hbot : mid.1.upperFactor lStart = fin.1.upperFactor lStart :=
        (hr_U lStart hl1 (Or.inl (Nat.lt_succ_self lStart))).symm
      rw [hmu2, ite_self] at hr_eq
      rw [show lStart + (d + 1) = lStart + 1 + d by omega,
        rangeProdAsc_succ_left (by omega : lStart < lStart + 1 + d),
        rangeProdAsc_succ_left (by omega : lStart < lStart + 1 + d), ← Matrix.mul_assoc, hm_eq,
        show p + lStart - 1 + 1 = p + (lStart + 1) - 1 by omega, hrest, Matrix.mul_assoc, hr_eq,
        show p + (lStart + 1) + d - 1 = p + lStart + (d + 1) - 1 by omega,
        ite_eq_right (Nat.succ_ne_zero d), hbot, Matrix.mul_assoc]
private structure StepDiagScalars (R : Type*) where (d'₀ d'₁ u''₀ v''₀ u''₁ : R)
private def calcStepDiag {R : Type*} [Field R] [DecidableEq R] (m p : ℕ) (u₀ v₀ u₁ d₀ d₁ : R) :
    StepDiagScalars R :=
  { d'₀ := if d₀ * u₀ ≠ 0 then d₀ * u₀ else 1
    d'₁ := if p + 2 = m then d₁ * u₁ else if d₁ * u₁ ≠ 0 then d₁ * u₁ else 1
    u''₀ := if d₀ * u₀ ≠ 0 then 1 else 0
    v''₀ := if d₀ * u₀ ≠ 0 then d₁ * v₀ / (d₀ * u₀) else d₁ * v₀
    u''₁ := if p + 2 = m then 1 else if d₁ * u₁ ≠ 0 then 1 else 0 }
private theorem calcStepDiag_eqns {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (m p : ℕ) {u₀ v₀ u₁ d₀ d₁ : R} (hu₀ : 0 ≤ u₀) (hv₀ : 0 ≤ v₀) (hu₁ : 0 ≤ u₁)
    (hd₀ : 0 ≤ d₀) (hd₁ : 0 ≤ d₁) :
    let s := calcStepDiag m p u₀ v₀ u₁ d₀ d₁
    0 ≤ s.d'₀ ∧ 0 ≤ s.d'₁ ∧ 0 ≤ s.u''₀ ∧ 0 ≤ s.v''₀ ∧ 0 ≤ s.u''₁ ∧
      (p + 2 = m → s.u''₁ = 1) ∧ s.d'₀ * s.u''₀ = u₀ * d₀ ∧
      s.d'₀ * s.v''₀ = v₀ * d₁ ∧ s.d'₁ * s.u''₁ = u₁ * d₁ := by
  dsimp [calcStepDiag]
  have h0 : (0 ≤ if d₀ * u₀ ≠ 0 then d₀ * u₀ else (1 : R)) ∧
      (0 ≤ if d₀ * u₀ ≠ 0 then (1 : R) else 0) ∧
      (0 ≤ if d₀ * u₀ ≠ 0 then d₁ * v₀ / (d₀ * u₀) else d₁ * v₀) ∧
      (if d₀ * u₀ ≠ 0 then d₀ * u₀ else 1) * (if d₀ * u₀ ≠ 0 then 1 else 0) = u₀ * d₀ ∧
      (if d₀ * u₀ ≠ 0 then d₀ * u₀ else 1) *
        (if d₀ * u₀ ≠ 0 then d₁ * v₀ / (d₀ * u₀) else d₁ * v₀) = v₀ * d₁ := by
    by_cases hz : d₀ * u₀ = 0
    · have hn := not_not.mpr hz; rw [ite_eq_right hn, ite_eq_right hn, ite_eq_right hn]
      exact ⟨zero_le_one, le_rfl, mul_nonneg hd₁ hv₀, by rw [mul_zero, mul_comm, hz],
        by rw [one_mul, mul_comm]⟩
    · rw [ite_eq_left hz, ite_eq_left hz, ite_eq_left hz]
      exact ⟨mul_nonneg hd₀ hu₀, zero_le_one, div_nonneg (mul_nonneg hd₁ hv₀) (mul_nonneg hd₀ hu₀),
        by rw [mul_one, mul_comm], by rw [mul_div_cancel₀ _ hz, mul_comm]⟩
  have h1 : (0 ≤ if p + 2 = m then d₁ * u₁ else if d₁ * u₁ ≠ 0 then d₁ * u₁ else (1 : R)) ∧
      (0 ≤ if p + 2 = m then (1 : R) else if d₁ * u₁ ≠ 0 then 1 else 0) ∧
      (p + 2 = m → (if p + 2 = m then (1 : R) else if d₁ * u₁ ≠ 0 then 1 else 0) = 1) ∧
      (if p + 2 = m then d₁ * u₁ else if d₁ * u₁ ≠ 0 then d₁ * u₁ else 1) *
        (if p + 2 = m then 1 else if d₁ * u₁ ≠ 0 then 1 else 0) = u₁ * d₁ := by
    by_cases hm2 : p + 2 = m
    · rw [ite_eq_left hm2, ite_eq_left hm2]
      exact ⟨mul_nonneg hd₁ hu₁, zero_le_one, fun _ ↦ rfl, by rw [mul_one, mul_comm]⟩
    · rw [ite_eq_right hm2, ite_eq_right hm2]; by_cases hz : d₁ * u₁ = 0
      · have hn := not_not.mpr hz; rw [ite_eq_right hn, ite_eq_right hn]
        exact ⟨zero_le_one, le_rfl, fun h ↦ absurd h hm2, by rw [mul_zero, mul_comm, hz]⟩
      · rw [ite_eq_left hz, ite_eq_left hz]
        exact ⟨mul_nonneg hd₁ hu₁, zero_le_one, fun h ↦ absurd h hm2, by rw [mul_one, mul_comm]⟩
  exact ⟨h0.1, h1.1, h0.2.1, h0.2.2.1, h1.2.1, h1.2.2.1, h0.2.2.2.1, h0.2.2.2.2, h1.2.2.2⟩
private def stepDiagBD {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (p : ℕ) (hp1 : p + 1 < n) (hpm : p + 1 < m) (st : R × R × R) (B : BDRep n m R) :
    BDRep n m R × (R × R × R) :=
  let s := calcStepDiag m p st.1 st.2.1 st.2.2
    (B.g ⟨p, by omega⟩ ⟨p, by omega⟩) (B.g ⟨p + 1, hp1⟩ ⟨p + 1, hpm⟩)
  ({ gBar := B.gBar
     g := of fun (i : Fin n) (j : Fin m) ↦ if (i : ℕ) = (j : ℕ) then
       if (i : ℕ) = p then s.d'₀ else if (i : ℕ) = p + 1 then s.d'₁ else B.g i j else B.g i j },
   (s.u''₀, s.v''₀, s.u''₁))
private def stepElemUpp2DiagAndUpper {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (p : ℕ) (hp1 : p + 1 < n) (st : R × R × R) (B : BDRep n m R) : BDRep n m R :=
  if _ : m ≤ p then B
  else if _ : p + 1 = m then
    { gBar := B.gBar
      g := of fun (i : Fin n) (j : Fin m) ↦
        if (i : ℕ) = p ∧ (j : ℕ) = p then B.g i j * st.1 else B.g i j }
  else (sweepUpperSteps p 1 (m - 1 - p) (stepDiagBD p hp1 (by omega) st B)).1
/-- Local $O(m)$ subtraction-free left-multiplication of `B : BDRep n m R` by the elementary
upper bidiagonal matrix `elemUpp n p u v`. -/
def leftMulElemUppBD {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (p : ℕ) (u v : R) (B : BDRep n m R) : BDRep n m R :=
  if _ : n ≤ p then B else if _ : p + 1 = n then B.scaleLastRow u
  else
    let kLo := max 1 (p + 1 - m); let kHi := min (n - 1) (p + 2)
    let resL := sweepLowerSteps p kLo (kHi + 1 - kLo) (B, (u, v, 1))
    stepElemUpp2DiagAndUpper p (by omega) resL.2 resL.1
/-- Unit-normalization preservation of `leftMulElemUppBD`. -/
theorem leftMulElemUppBD_isUnitNormalized {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (p : ℕ) (u v : R) {B : BDRep n m R} (hB : B.IsUnitNormalized) :
    (leftMulElemUppBD p u v B).IsUnitNormalized := by
  dsimp [leftMulElemUppBD]; by_cases hnp : n ≤ p
  · rw [dite_eq_left hnp]; exact hB
  · rw [dite_eq_right hnp]; by_cases hp_last : p + 1 = n
    · rw [dite_eq_left hp_last]; exact (B.scaleLastRow_isUnitNormalized u).mpr hB
    · rw [dite_eq_right hp_last]
      have hL := sweepLowerSteps_unit p (max 1 (p + 1 - m))
        (min (n - 1) (p + 2) + 1 - max 1 (p + 1 - m)) (B, (u, v, 1)) hB
      dsimp [stepElemUpp2DiagAndUpper]; by_cases hmp : m ≤ p
      · rw [dite_eq_left hmp]; exact hL
      · rw [dite_eq_right hmp]; by_cases hm1 : p + 1 = m
        · rw [dite_eq_left hm1]; exact hL
        · rw [dite_eq_right hm1]
          exact sweepUpperSteps_unit p 1 (m - 1 - p) le_rfl
            (by dsimp [stepDiagBD, calcStepDiag]; split_ifs <;> simp)
            (by dsimp [stepDiagBD, calcStepDiag]; split_ifs <;> simp) hL
private theorem leftMulElemUppBD_nonneg_and_eval {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (p : ℕ) {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v) {B : BDRep n m R} (hB : B.IsNonneg) :
    (leftMulElemUppBD p u v B).IsNonneg ∧
      (leftMulElemUppBD p u v B).eval = elemUpp n p u v * B.eval := by
  dsimp [leftMulElemUppBD]; by_cases hnp : n ≤ p
  · rw [dite_eq_left hnp]; exact ⟨hB, by rw [elemUpp_of_dim_le hnp, Matrix.one_mul]⟩
  · rw [dite_eq_right hnp]; by_cases hp_last : p + 1 = n
    · rw [dite_eq_left hp_last]; exact ⟨B.scaleLastRow_isNonneg hu hB,
        by rw [B.scaleLastRow_eval, elemUpp_eq_lastDiag_of_succ_eq hp_last]⟩
    · rw [dite_eq_right hp_last]; have hp1 : p + 1 < n := by omega
      let kLo := max 1 (p + 1 - m); let kHi := min (n - 1) (p + 2)
      have hk_bounds : 1 ≤ kLo ∧ kLo ≤ kHi + 1 ∧ kHi + 1 ≤ n := ⟨by omega, by omega, by omega⟩
      have hspecL := sweepLowerSteps_spec hp1 hk_bounds.1 (kHi + 1 - kLo) (B, (u, v, 1))
        (by omega) hu hv zero_le_one hB
      set resL := sweepLowerSteps p kLo (kHi + 1 - kLo) (B, (u, v, 1))
      obtain ⟨hL_Lf, hL_D, hL_U, hBL_nn, hu0, hv0, hu1, hL_mid⟩ := hspecL
      dsimp only at hL_Lf hL_D hL_U hL_mid
      rw [show kLo + (kHi + 1 - kLo) = kHi + 1 by omega] at hL_Lf hL_mid
      have hcomm_hi : ∀ d, kHi + 1 + d ≤ n →
          elemUpp2 n p u v 1 * rangeProdDesc (kHi + 1) (kHi + 1 + d) B.lowerFactor =
            rangeProdDesc (kHi + 1) (kHi + 1 + d) resL.1.lowerFactor * elemUpp2 n p u v 1 := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hdn; let c := kHi + 1 + d
          have hdisj : ∀ q, p ≤ q + 1 → q ≤ p + 1 →
              ¬ (c - 1 ≤ q ∧ q < min (n - 1) (m + c - 1)) := by dsimp [c, kHi]; omega
          rw [show (kHi + 1) + (d + 1) = c + 1 from rfl,
            rangeProdDesc_succ_right (Nat.le_add_right _ d),
            rangeProdDesc_succ_right (Nat.le_add_right _ d), ← Matrix.mul_assoc,
            B.lowerFactor_def, elemUpp2_mul_bilow_comm hp1 _ _ _ _ _ hdisj, ← B.lowerFactor_def,
            ← hL_Lf c (by omega) (Or.inr (by omega)), Matrix.mul_assoc, ih (by omega),
            Matrix.mul_assoc]
      have hcomm_lo : ∀ d, 1 + d ≤ kLo →
          elemUpp2 n p resL.2.1 resL.2.2.1 resL.2.2.2 * rangeProdDesc 1 (1 + d) B.lowerFactor =
            rangeProdDesc 1 (1 + d) resL.1.lowerFactor *
              elemUpp2 n p resL.2.1 resL.2.2.1 resL.2.2.2 := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hdk; let c := 1 + d
          have hdisj : ∀ q, p ≤ q + 1 → q ≤ p + 1 →
              ¬ (c - 1 ≤ q ∧ q < min (n - 1) (m + c - 1)) := by dsimp [c, kLo] at *; omega
          rw [show 1 + (d + 1) = c + 1 from rfl,
            rangeProdDesc_succ_right (Nat.le_add_right 1 d),
            rangeProdDesc_succ_right (Nat.le_add_right 1 d), ← Matrix.mul_assoc,
            B.lowerFactor_def, elemUpp2_mul_bilow_comm hp1 _ _ _ _ _ hdisj, ← B.lowerFactor_def,
            ← hL_Lf c (by omega) (Or.inl (by omega)), Matrix.mul_assoc, ih (by omega),
            Matrix.mul_assoc]
      have hL_all : elemUpp2 n p u v 1 * rangeProdDesc 1 n B.lowerFactor =
          rangeProdDesc 1 n resL.1.lowerFactor * elemUpp2 n p resL.2.1 resL.2.2.1 resL.2.2.2 := by
        have hchi := hcomm_hi (n - (kHi + 1)) (by omega)
        rw [show kHi + 1 + (n - (kHi + 1)) = n by omega] at hchi
        have hclo := hcomm_lo (kLo - 1) (by omega)
        rw [show 1 + (kLo - 1) = kLo by omega] at hclo
        calc elemUpp2 n p u v 1 * rangeProdDesc 1 n B.lowerFactor
            = elemUpp2 n p u v 1 * rangeProdDesc (kHi + 1) n B.lowerFactor *
                rangeProdDesc kLo (kHi + 1) B.lowerFactor * rangeProdDesc 1 kLo B.lowerFactor := by
              rw [← rangeProdDesc_mul_rangeProdDesc (le_trans hk_bounds.1 hk_bounds.2.1)
                hk_bounds.2.2, ← rangeProdDesc_mul_rangeProdDesc hk_bounds.1 hk_bounds.2.1]
              simp only [Matrix.mul_assoc]
          _ = rangeProdDesc (kHi + 1) n resL.1.lowerFactor *
                (rangeProdDesc kLo (kHi + 1) resL.1.lowerFactor *
                  (rangeProdDesc 1 kLo resL.1.lowerFactor *
                    elemUpp2 n p resL.2.1 resL.2.2.1 resL.2.2.2)) := by
              rw [hchi, Matrix.mul_assoc (rangeProdDesc (kHi + 1) n _), hL_mid,
                Matrix.mul_assoc (rangeProdDesc (kHi + 1) n _),
                Matrix.mul_assoc (rangeProdDesc kLo (kHi + 1) _), hclo]
          _ = rangeProdDesc 1 n resL.1.lowerFactor *
                elemUpp2 n p resL.2.1 resL.2.2.1 resL.2.2.2 := by
              rw [← Matrix.mul_assoc (rangeProdDesc kLo (kHi + 1) _),
                rangeProdDesc_mul_rangeProdDesc hk_bounds.1 hk_bounds.2.1, ← Matrix.mul_assoc,
                rangeProdDesc_mul_rangeProdDesc (le_trans hk_bounds.1 hk_bounds.2.1) hk_bounds.2.2]
      rw [← elemUpp2_one_right n p u v]
      change (stepElemUpp2DiagAndUpper p hp1 resL.2 resL.1).IsNonneg ∧
        (stepElemUpp2DiagAndUpper p hp1 resL.2 resL.1).eval = elemUpp2 n p u v 1 * B.eval
      dsimp [stepElemUpp2DiagAndUpper]
      have hU_resL : rangeProdAsc 1 m resL.1.upperFactor = rangeProdAsc 1 m B.upperFactor :=
        rangeProdAsc_congr fun l hl1 _ ↦ hL_U l hl1
      by_cases hmp : m ≤ p
      · rw [dite_eq_left hmp]; refine ⟨hBL_nn, ?_⟩
        have hD : elemUpp2 n p resL.2.1 resL.2.2.1 resL.2.2.2 * resL.1.diagFactor =
            resL.1.diagFactor := by
          ext i j; rw [elemUpp2_mul_apply hp1]
          simp only [BDRep.diagFactor_def, Matrix.rectDiagMatrix_apply]
          have := j.2; split_ifs <;> try (exfalso; omega)
          all_goals simp
        calc resL.1.eval
            = rangeProdDesc 1 n resL.1.lowerFactor *
                (elemUpp2 n p resL.2.1 resL.2.2.1 resL.2.2.2 * resL.1.diagFactor) *
                rangeProdAsc 1 m B.upperFactor := by rw [BDRep.eval_def, hD, hU_resL]
          _ = elemUpp2 n p u v 1 * B.eval := by
              rw [← Matrix.mul_assoc (rangeProdDesc 1 n _), ← hL_all, hL_D, BDRep.eval_def]
              simp only [Matrix.mul_assoc]
      · rw [dite_eq_right hmp]; by_cases hm1 : p + 1 = m
        · rw [dite_eq_left hm1]
          let B1 : BDRep n m R :=
            ⟨resL.1.gBar, of fun (i : Fin n) (j : Fin m) ↦
              if (i : ℕ) = p ∧ (j : ℕ) = p then resL.1.g i j * resL.2.1 else resL.1.g i j⟩
          change B1.IsNonneg ∧ B1.eval = elemUpp2 n p u v 1 * B.eval
          have hg1 : ∀ (a : Fin n) (b : Fin m), B1.g a b =
              if (a : ℕ) = p ∧ (b : ℕ) = p then resL.1.g a b * resL.2.1 else resL.1.g a b :=
            fun _ _ ↦ rfl
          refine ⟨⟨hBL_nn.1, fun i j ↦ by
            rw [hg1]; split_ifs; exacts [mul_nonneg (hBL_nn.2 i j) hu0, hBL_nn.2 i j]⟩, ?_⟩
          have hLf1 : rangeProdDesc 1 n B1.lowerFactor = rangeProdDesc 1 n resL.1.lowerFactor :=
            rangeProdDesc_congr fun k hk1 _ ↦ lowerFactor_congr_band hk1
              (fun _ _ _ ↦ rfl) (fun i j _ ↦ by rw [hg1]; exact ite_eq_right (by omega))
          have hU1 : rangeProdAsc 1 m B1.upperFactor = rangeProdAsc 1 m B.upperFactor :=
            (rangeProdAsc_congr fun l hl1 _ ↦ upperFactor_congr_band (B₁ := B1) (B₂ := resL.1) hl1
              (fun _ _ _ ↦ rfl) (fun i j _ ↦ by rw [hg1]; exact ite_eq_right (by omega))).trans
              hU_resL
          have hD1 : elemUpp2 n p resL.2.1 resL.2.2.1 resL.2.2.2 * resL.1.diagFactor =
              B1.diagFactor := by
            ext i j; rw [elemUpp2_mul_apply hp1]
            simp only [BDRep.diagFactor_def, Matrix.rectDiagMatrix_apply, hg1]; have := j.2
            split_ifs <;> try (exfalso; omega)
            all_goals simp [mul_comm]
          calc B1.eval
              = rangeProdDesc 1 n resL.1.lowerFactor *
                  (elemUpp2 n p resL.2.1 resL.2.2.1 resL.2.2.2 * resL.1.diagFactor) *
                  rangeProdAsc 1 m B.upperFactor := by rw [BDRep.eval_def, hLf1, hU1, hD1]
            _ = elemUpp2 n p u v 1 * B.eval := by
                rw [← Matrix.mul_assoc (rangeProdDesc 1 n _), ← hL_all, hL_D, BDRep.eval_def]
                simp only [Matrix.mul_assoc]
        · rw [dite_eq_right hm1]; have hpm : p + 1 < m := by omega
          set resD := stepDiagBD p hp1 hpm resL.2 resL.1
          set sD := calcStepDiag m p resL.2.1 resL.2.2.1 resL.2.2.2
            (resL.1.g ⟨p, by omega⟩ ⟨p, by omega⟩) (resL.1.g ⟨p + 1, hp1⟩ ⟨p + 1, hpm⟩)
          obtain ⟨hd'0, hd'1, hu''0, hv''0, hu''1, hlastD, eqD1, eqD2, eqD3⟩ :=
            calcStepDiag_eqns m p hu0 hv0 hu1 (hBL_nn.2 _ _) (hBL_nn.2 _ _)
          have hgD : ∀ (i : Fin n) (j : Fin m), resD.1.g i j = if (i : ℕ) = (j : ℕ) then
              if (i : ℕ) = p then sD.d'₀ else if (i : ℕ) = p + 1 then sD.d'₁ else resL.1.g i j
            else resL.1.g i j := fun _ _ ↦ rfl
          have hBD_nn : resD.1.IsNonneg := ⟨hBL_nn.1, fun i j ↦ by
            rw [hgD]; split_ifs; exacts [hd'0, hd'1, hBL_nn.2 i j, hBL_nn.2 i j]⟩
          have hBD_L : rangeProdDesc 1 n resD.1.lowerFactor =
              rangeProdDesc 1 n resL.1.lowerFactor :=
            rangeProdDesc_congr fun k hk1 _ ↦ lowerFactor_congr_band hk1
              (fun _ _ _ ↦ rfl) (fun i j _ ↦ by rw [hgD, ite_eq_right (by omega)])
          have hBD_U_prod : rangeProdAsc 1 m resD.1.upperFactor = rangeProdAsc 1 m B.upperFactor :=
            (rangeProdAsc_congr fun l hl1 _ ↦ upperFactor_congr_band (B₁ := resD.1) (B₂ := resL.1)
              hl1 (fun _ _ _ ↦ rfl) (fun i j _ ↦ by rw [hgD, ite_eq_right (by omega)])).trans
              hU_resL
          have hBD_D : elemUpp2 n p resL.2.1 resL.2.2.1 resL.2.2.2 * resL.1.diagFactor =
              resD.1.diagFactor * elemUpp2 m p resD.2.1 resD.2.2.1 resD.2.2.2 := by
            have hstD : resD.2 = (sD.u''₀, sD.v''₀, sD.u''₁) := rfl
            rw [hstD]; ext i j; rw [elemUpp2_mul_apply hp1, mul_elemUpp2_apply hpm]
            simp only [BDRep.diagFactor_def, Matrix.rectDiagMatrix_apply, hgD]
            split_ifs <;> try (exfalso; omega)
            all_goals simp only [mul_zero, zero_mul, add_zero, zero_add]
            all_goals (first
              | (have h1 : (⟨(i : ℕ), by omega⟩ : Fin n) = ⟨p, by omega⟩ := Fin.ext (by omega)
                 have h2 : (⟨(i : ℕ), by omega⟩ : Fin m) = ⟨p, by omega⟩ := Fin.ext (by omega)
                 rw [h1, h2]; exact eqD1.symm)
              | exact eqD2.symm
              | (have h1 : (⟨(i : ℕ), by omega⟩ : Fin n) = ⟨p + 1, hp1⟩ := Fin.ext (by omega)
                 have h2 : (⟨(i : ℕ), by omega⟩ : Fin m) = ⟨p + 1, hpm⟩ := Fin.ext (by omega)
                 rw [h1, h2]; exact eqD3.symm))
          have hspecU := sweepUpperSteps_spec hp1 1 (m - 1 - p) resD le_rfl (by omega)
            hu''0 hv''0 hu''1 (fun hm2 ↦ hlastD (by omega)) hBD_nn
          set resU := sweepUpperSteps p 1 (m - 1 - p) resD
          obtain ⟨hU_L, hU_D, hU_U, hBU_nn, _, _, hU_end, hU_mid⟩ := hspecU
          refine ⟨hBU_nn, ?_⟩
          have hU_one : elemUpp2 m (p + 1 + (m - 1 - p) - 1) resU.2.1 resU.2.2.1
              (if m - 1 - p = 0 then resD.2.2.2 else 1) = 1 := by
            rw [ite_eq_right (by omega), elemUpp2_one_right, hU_end (by omega) (by omega)]
            exact elemUpp_one_of_succ_eq (by omega) _
          rw [hU_one, Matrix.mul_one, show p + 1 - 1 = p by omega,
            show 1 + (m - 1 - p) = m - p by omega] at hU_mid
          have hU_tail : rangeProdAsc (m - p) m resU.1.upperFactor =
              rangeProdAsc (m - p) m resD.1.upperFactor :=
            rangeProdAsc_congr fun l _ _ ↦ hU_U l (by omega) (Or.inr (by omega))
          have hBU_L_prod : rangeProdDesc 1 n resU.1.lowerFactor =
              rangeProdDesc 1 n resL.1.lowerFactor :=
            (rangeProdDesc_congr fun k hk1 _ ↦ hU_L k hk1).trans hBD_L
          calc resU.1.eval
              = rangeProdDesc 1 n resL.1.lowerFactor * resD.1.diagFactor *
                  (rangeProdAsc 1 (m - p) resU.1.upperFactor *
                    rangeProdAsc (m - p) m resD.1.upperFactor) := by
                rw [BDRep.eval_def, hBU_L_prod, hU_D,
                  ← rangeProdAsc_mul_rangeProdAsc (by omega : 1 ≤ m - p) (by omega : m - p ≤ m),
                  hU_tail, Matrix.mul_assoc]
            _ = rangeProdDesc 1 n resL.1.lowerFactor *
                  (resD.1.diagFactor * elemUpp2 m p resD.2.1 resD.2.2.1 resD.2.2.2) *
                  (rangeProdAsc 1 (m - p) resD.1.upperFactor *
                    rangeProdAsc (m - p) m resD.1.upperFactor) := by
                rw [← hU_mid]; simp only [Matrix.mul_assoc]
            _ = elemUpp2 n p u v 1 * B.eval := by
                rw [← hBD_D, rangeProdAsc_mul_rangeProdAsc (by omega : 1 ≤ m - p) (by omega),
                  hBD_U_prod, ← Matrix.mul_assoc (rangeProdDesc 1 n _), ← hL_all, hL_D,
                  BDRep.eval_def]; simp only [Matrix.mul_assoc]
/-- Nonnegativity preservation of `leftMulElemUppBD`. -/
theorem leftMulElemUppBD_isNonneg {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (p : ℕ) {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v) {B : BDRep n m R} (hB : B.IsNonneg) :
    (leftMulElemUppBD p u v B).IsNonneg := (leftMulElemUppBD_nonneg_and_eval p hu hv hB).1
/-- Matrix evaluation identity for `leftMulElemUppBD`. -/
theorem leftMulElemUppBD_eval {n m : ℕ} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (p : ℕ) {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v) {B : BDRep n m R} (hB : B.IsNonneg) :
    (leftMulElemUppBD p u v B).eval = elemUpp n p u v * B.eval :=
  (leftMulElemUppBD_nonneg_and_eval p hu hv hB).2

/-- Rows strictly above `p` (`(i : ℕ) < p`) of `B` are completely unchanged by
`leftMulElemUppBD p u v B`. -/
theorem leftMulElemUppBD_row_eq_of_lt {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (p : ℕ) (u v : R) (B : BDRep n m R) {i : Fin n} (hi : (i : ℕ) < p) (j : Fin m) :
    (leftMulElemUppBD p u v B).gBar i j = B.gBar i j ∧
      (leftMulElemUppBD p u v B).g i j = B.g i j := by
  have hL : ∀ kLo d (acc : BDRep n m R × (R × R × R)),
      (sweepLowerSteps p kLo d acc).1.gBar i j = acc.1.gBar i j ∧
        (sweepLowerSteps p kLo d acc).1.g i j = acc.1.g i j := by
    intro kLo d; induction d with
    | zero => intro acc; exact ⟨rfl, rfl⟩
    | succ d ih =>
      intro acc
      obtain ⟨h1, h2⟩ := ih (stepElemUpp2Lower p (kLo + d) acc.2 acc.1)
      refine ⟨h1.trans ?_, h2.trans ?_⟩
      · dsimp [stepElemUpp2Lower]; split_ifs <;> first | rfl | omega
      · dsimp [stepElemUpp2Lower]; split_ifs <;> first | rfl | omega
  have hU : ∀ lStart d (acc : BDRep n m R × (R × R × R)), 1 ≤ lStart →
      (sweepUpperSteps p lStart d acc).1.gBar i j = acc.1.gBar i j ∧
        (sweepUpperSteps p lStart d acc).1.g i j = acc.1.g i j := by
    intro lStart d; induction d generalizing lStart with
    | zero => intro acc _; exact ⟨rfl, rfl⟩
    | succ d ih =>
      intro acc hl
      obtain ⟨h1, h2⟩ := ih (lStart + 1) (stepElemUpp2Upper p lStart acc.2 acc.1) (by omega)
      refine ⟨h1.trans ?_, h2.trans ?_⟩
      · dsimp [stepElemUpp2Upper]; split_ifs <;> first | rfl | omega
      · dsimp [stepElemUpp2Upper]; split_ifs <;> first | rfl | omega
  dsimp [leftMulElemUppBD]; split_ifs with hnp hp_last
  · exact ⟨rfl, rfl⟩
  · simp [BDRep.scaleLastRow_gBar, BDRep.scaleLastRow_g_apply, show ¬ ((i : ℕ) + 1 = n) by omega]
  · obtain ⟨hL1, hL2⟩ := hL (max 1 (p + 1 - m))
      (min (n - 1) (p + 2) + 1 - max 1 (p + 1 - m)) (B, (u, v, 1))
    dsimp [stepElemUpp2DiagAndUpper]; split_ifs with hmp hm1
    · exact ⟨hL1, hL2⟩
    · exact ⟨hL1, by dsimp; rw [ite_eq_right (by omega)]; exact hL2⟩
    · obtain ⟨hU1, hU2⟩ := hU 1 (m - 1 - p) _ le_rfl
      refine ⟨hU1.trans hL1, hU2.trans ?_⟩
      dsimp [stepDiagBD]; split_ifs <;> first | exact hL2 | omega

/-- Previously reduced `{1, 0}` pairs in the first column (`(j : ℕ) = 0`, `1 ≤ (i : ℕ)`) are
preserved by `leftMulElemUppBD p u v B` for every `p, u, v`. -/
theorem leftMulElemUppBD_firstCol_subdiag {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (p : ℕ) (u v : R) {B : BDRep n m R}
    (hcol : ∀ (i : Fin n) (j : Fin m), (j : ℕ) = 0 → 1 ≤ (i : ℕ) → B.gBar i j = 1 ∧ B.g i j = 0)
    (i : Fin n) (j : Fin m) (hj : (j : ℕ) = 0) (hi : 1 ≤ (i : ℕ)) :
    (leftMulElemUppBD p u v B).gBar i j = 1 ∧ (leftMulElemUppBD p u v B).g i j = 0 := by
  have hstepL : ∀ k (st : R × R × R) (M : BDRep n m R), 1 ≤ k →
      (∀ (r : Fin n) (c : Fin m), (c : ℕ) = 0 → 1 ≤ (r : ℕ) → M.gBar r c = 1 ∧ M.g r c = 0) →
      ∀ (r : Fin n) (c : Fin m), (c : ℕ) = 0 → 1 ≤ (r : ℕ) →
        (stepElemUpp2Lower p k st M).1.gBar r c = 1 ∧
          (stepElemUpp2Lower p k st M).1.g r c = 0 := by
    intro k st M hk1 hM r c hc hr
    have hslot0 : ∀ q, q + 1 = k → lowerSlotOff M k q = 0 := fun q hqk ↦ by
      dsimp [lowerSlotOff]; split_ifs with hq
      · exact (hM ⟨q + 1, hq.1⟩ ⟨q + 1 - k, hq.2.1⟩ (by dsimp; omega) (by dsimp; omega)).2
      · rfl
    obtain ⟨_, _, hs0, hs1⟩ := calcStepLower_unit st.1 st.2.1 st.2.2
      (lowerSlotBar M k p) (lowerSlotOff M k p) (lowerSlotBar M k (p + 1))
      (lowerSlotOff M k (p + 1))
    dsimp [stepElemUpp2Lower]
    refine ⟨?_, ?_⟩
    · split_ifs with hband hr1 hr2
      · exact (hs0 (hslot0 p (by omega))).1
      · exact (hs1 (hslot0 (p + 1) (by omega))).1
      · exact (hM r c hc hr).1
      · exact (hM r c hc hr).1
    · split_ifs with hband hr0 hr1 hr2
      · rw [(hM r c hc hr).2, mul_zero]
      · exact (hs0 (hslot0 p (by omega))).2
      · exact (hs1 (hslot0 (p + 1) (by omega))).2
      · exact (hM r c hc hr).2
      · exact (hM r c hc hr).2
  have hL : ∀ kLo d (acc : BDRep n m R × (R × R × R)), 1 ≤ kLo →
      (∀ (r : Fin n) (c : Fin m), (c : ℕ) = 0 → 1 ≤ (r : ℕ) →
        acc.1.gBar r c = 1 ∧ acc.1.g r c = 0) →
      ∀ (r : Fin n) (c : Fin m), (c : ℕ) = 0 → 1 ≤ (r : ℕ) →
        (sweepLowerSteps p kLo d acc).1.gBar r c = 1 ∧
          (sweepLowerSteps p kLo d acc).1.g r c = 0 := by
    intro kLo d; induction d with
    | zero => intro acc _ hacc; exact hacc
    | succ d ih =>
      intro acc hkLo hacc
      exact ih _ hkLo (hstepL (kLo + d) acc.2 acc.1 (by omega) hacc)
  have hU : ∀ lStart d (acc : BDRep n m R × (R × R × R)), 1 ≤ lStart →
      (sweepUpperSteps p lStart d acc).1.gBar i j = acc.1.gBar i j ∧
        (sweepUpperSteps p lStart d acc).1.g i j = acc.1.g i j := by
    intro lStart d; induction d generalizing lStart with
    | zero => intro acc _; exact ⟨rfl, rfl⟩
    | succ d ih =>
      intro acc hl
      obtain ⟨h1, h2⟩ := ih (lStart + 1) (stepElemUpp2Upper p lStart acc.2 acc.1) (by omega)
      refine ⟨h1.trans ?_, h2.trans ?_⟩
      · dsimp [stepElemUpp2Upper]; rw [ite_eq_right (by omega)]
      · dsimp [stepElemUpp2Upper]; rw [ite_eq_right (by omega)]
  dsimp [leftMulElemUppBD]; split_ifs with hnp hp_last
  · exact hcol i j hj hi
  · obtain ⟨hc1, hc2⟩ := hcol i j hj hi
    refine ⟨hc1, ?_⟩; rw [BDRep.scaleLastRow_g_apply]; split_ifs <;> simp [hc2]
  · have hL_inv := hL (max 1 (p + 1 - m))
      (min (n - 1) (p + 2) + 1 - max 1 (p + 1 - m)) (B, (u, v, 1)) (le_max_left _ _) hcol
    dsimp [stepElemUpp2DiagAndUpper]; split_ifs with hmp hm1
    · exact hL_inv i j hj hi
    · refine ⟨(hL_inv i j hj hi).1, ?_⟩
      dsimp; rw [ite_eq_right (by omega)]; exact (hL_inv i j hj hi).2
    · obtain ⟨hU1, hU2⟩ := hU 1 (m - 1 - p) _ le_rfl
      refine ⟨hU1.trans (hL_inv i j hj hi).1, hU2.trans ?_⟩
      dsimp [stepDiagBD]; rw [ite_eq_right (by omega)]; exact (hL_inv i j hj hi).2

/-- First-column `gBar` entries at rows `(i : ℕ) ≤ p` are preserved by
`leftMulElemUppBD p u v B`. -/
theorem leftMulElemUppBD_firstCol_gBar_eq_of_le {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (p : ℕ) (u v : R) (B : BDRep n m R) {i : Fin n} (hi : (i : ℕ) ≤ p)
    {j : Fin m} (hj : (j : ℕ) = 0) :
    (leftMulElemUppBD p u v B).gBar i j = B.gBar i j := by
  have hL : ∀ kLo d (acc : BDRep n m R × (R × R × R)),
      (sweepLowerSteps p kLo d acc).1.gBar i j = acc.1.gBar i j := by
    intro kLo d; induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro acc; refine (ih (stepElemUpp2Lower p (kLo + d) acc.2 acc.1)).trans ?_
      dsimp [stepElemUpp2Lower]; split_ifs <;> first | rfl | omega
  have hU : ∀ lStart d (acc : BDRep n m R × (R × R × R)), 1 ≤ lStart →
      (sweepUpperSteps p lStart d acc).1.gBar i j = acc.1.gBar i j := by
    intro lStart d; induction d generalizing lStart with
    | zero => intro _ _; rfl
    | succ d ih =>
      intro acc hl
      refine (ih (lStart + 1) (stepElemUpp2Upper p lStart acc.2 acc.1) (by omega)).trans ?_
      dsimp [stepElemUpp2Upper]; rw [ite_eq_right (by omega)]
  dsimp [leftMulElemUppBD]; split_ifs
  · rfl
  · exact BDRep.scaleLastRow_gBar B u ▸ rfl
  · have hL1 :=
      hL (max 1 (p + 1 - m)) (min (n - 1) (p + 2) + 1 - max 1 (p + 1 - m)) (B, (u, v, 1))
    dsimp [stepElemUpp2DiagAndUpper]; split_ifs
    · exact hL1
    · exact hL1
    · exact (hU 1 (m - 1 - p) _ le_rfl).trans hL1

/-- If all first-column `gBar` entries at rows `p + 2 ≤ (i : ℕ)` equal `1`, then
`leftMulElemUppBD p 0 1 B` makes all first-column `gBar` entries at rows `p + 1 ≤ (i : ℕ)` equal
`1`. -/
theorem leftMulElemUppBD_zero_one_firstCol_tail {n m : ℕ} {R : Type*} [Field R] [DecidableEq R]
    (p : ℕ) {B : BDRep n m R}
    (htail : ∀ (i : Fin n) (j : Fin m), (j : ℕ) = 0 → p + 2 ≤ (i : ℕ) → B.gBar i j = 1)
    (i : Fin n) (j : Fin m) (hj : (j : ℕ) = 0) (hi : p + 1 ≤ (i : ℕ)) :
    (leftMulElemUppBD p 0 1 B).gBar i j = 1 := by
  have hU : ∀ lStart d (acc : BDRep n m R × (R × R × R)), 1 ≤ lStart →
      (sweepUpperSteps p lStart d acc).1.gBar i j = acc.1.gBar i j := by
    intro lStart d; induction d generalizing lStart with
    | zero => intro _ _; rfl
    | succ d ih =>
      intro acc hl
      refine (ih (lStart + 1) (stepElemUpp2Upper p lStart acc.2 acc.1) (by omega)).trans ?_
      dsimp [stepElemUpp2Upper]; rw [ite_eq_right (by omega)]
  dsimp [leftMulElemUppBD]
  by_cases hnp : n ≤ p
  · exfalso; have := i.2; omega
  · rw [dite_eq_right hnp]
    by_cases hp_last : p + 1 = n
    · exfalso; have := i.2; omega
    · rw [dite_eq_right hp_last]
      have hp1 : p + 1 < n := by omega
      have hm : 0 < m := Nat.zero_lt_of_lt j.2
      let kLo := max 1 (p + 1 - m)
      let kHi := min (n - 1) (p + 2)
      have hk_lo_le : kLo ≤ p + 1 := by dsimp [kLo]; omega
      have hk_hi_ge : p + 1 ≤ kHi := by dsimp [kHi]; omega
      have hinv : ∀ d (acc : BDRep n m R × (R × R × R)),
          kLo + d ≤ kHi + 1 →
          (∀ (r : Fin n) (c : Fin m), (c : ℕ) = 0 →
            (if kLo + d ≤ p + 1 then p + 1 else p + 2) ≤ (r : ℕ) → acc.1.gBar r c = 1) →
          (p + 2 ≤ kLo + d → acc.2 = (0, 1, 1)) →
          ∀ (r : Fin n) (c : Fin m), (c : ℕ) = 0 → p + 1 ≤ (r : ℕ) →
            (sweepLowerSteps p kLo d acc).1.gBar r c = 1 := by
        intro d; induction d with
        | zero =>
          intro acc _ hacc _ r c hc hr
          have hle : kLo + 0 ≤ p + 1 := by simpa using hk_lo_le
          exact hacc r c hc (by rw [ite_eq_left hle]; exact hr)
        | succ d ih =>
          intro acc hle hacc hst r c hc hr
          set k := kLo + d
          have hkk : k ≤ p + 2 := by dsimp [k, kHi] at *; omega
          refine ih (stepElemUpp2Lower p k acc.2 acc.1) (by dsimp [k]; omega) (fun u v hv hu ↦ ?_)
            (fun hk2 ↦ ?_) r c hc hr
          · dsimp [stepElemUpp2Lower]
            by_cases hband : (u : ℕ) = (v : ℕ) + k
            · rw [ite_eq_left hband]
              by_cases hu1 : (u : ℕ) = p + 1
              · rw [ite_eq_left hu1]
                have hst1 : acc.2 = (0, 1, 1) := hst (by omega)
                dsimp [calcStepLower]; rw [hst1]
                simp only [zero_mul, one_mul, zero_add]
                split_ifs with hx <;> simp
              · rw [ite_eq_right hu1]
                by_cases hu2 : (u : ℕ) = p + 2
                · rw [ite_eq_left hu2]
                  have hkp2 : k = p + 2 := by omega
                  have hst1 : acc.2 = (0, 1, 1) := hst (by omega)
                  have hxb1 : lowerSlotBar acc.1 k (p + 1) = 1 := by
                    dsimp [lowerSlotBar]
                    split_ifs with hp
                    · exact hacc ⟨p + 1 + 1, hp.1⟩ ⟨p + 1 + 1 - k, hp.2.1⟩
                        (by dsimp; omega) (by dsimp; split_ifs <;> omega)
                    · rfl
                  have hl_off : lowerSlotOff acc.1 k p = 0 := by
                    dsimp [lowerSlotOff]; rw [dite_eq_right (by omega)]
                  dsimp [calcStepLower]; rw [hst1, hxb1, hl_off]
                  simp [one_ne_zero]
                · rw [ite_eq_right hu2]
                  refine hacc u v hv ?_
                  split_ifs at hu ⊢ <;> omega
            · rw [ite_eq_right hband]
              refine hacc u v hv ?_
              dsimp [k] at hband
              split_ifs at hu ⊢ <;> omega
          · have hkp2 : k = p + 2 := by omega
            have hst1 : acc.2 = (0, 1, 1) := hst (by omega)
            have hxb1 : lowerSlotBar acc.1 k (p + 1) = 1 := by
              dsimp [lowerSlotBar]
              split_ifs with hp
              · exact hacc ⟨p + 1 + 1, hp.1⟩ ⟨p + 1 + 1 - k, hp.2.1⟩
                  (by dsimp; omega) (by dsimp; split_ifs <;> omega)
              · rfl
            have hl_off : lowerSlotOff acc.1 k p = 0 := by
              dsimp [lowerSlotOff]; rw [dite_eq_right (by omega)]
            dsimp [stepElemUpp2Lower, calcStepLower]; rw [hst1, hxb1, hl_off]
            simp [one_ne_zero]
      have hL1 := hinv (kHi + 1 - kLo) (B, (0, 1, 1))
        (by dsimp [kLo, kHi]; omega)
        (fun u v hv hu ↦ by
          have hkgt : ¬ (kLo + (kHi + 1 - kLo) ≤ p + 1) := by dsimp [kLo, kHi]; omega
          rw [ite_eq_right hkgt] at hu
          exact htail u v hv hu)
        (fun _ ↦ rfl) i j hj hi
      dsimp [stepElemUpp2DiagAndUpper]; split_ifs
      · exact hL1
      · exact hL1
      · exact (hU 1 (m - 1 - p) _ le_rfl).trans hL1

end LeftMulElemUpp

end Papers.arxiv_2510_10502
