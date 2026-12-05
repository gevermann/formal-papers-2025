module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Poggioni, Didier Clamond, Yves
   D'Angelo, "A new class of finite difference methods: The zigzag schemes", arXiv:2505.17969
   (v1), https://arxiv.org/abs/2505.17969v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_17969.ZigzagSchemes

import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Rat.BigOperators
import Mathlib.Data.Rat.Cast.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Staggered Zigzag Finite Difference Schemes

Formalization of the staggered zigzag finite difference operators, alternating half-integer stencil
geometry, exact Lagrange-derived weights $\breve{Z}_N^j$, $N$-th order polynomial exactness
proofs, and closed-form factorial formula from Section 4.3 of Poggioni, Clamond, and D'Angelo
(`arXiv:2505.17969v1`).

## Main declarations

* `Papers.arxiv_2505_17969.staggeredZigzagNode`,
  `Papers.arxiv_2505_17969.staggeredZigzagNode_injective`: alternating half-integer stencil
  offsets $s_j = -(-1)^j (j - 1/2)$ (`1/2, -3/2, 5/2, -7/2, ...`, Equation (32)).
* `Papers.arxiv_2505_17969.staggeredZigzagCoeff`,
  `Papers.arxiv_2505_17969.staggeredZigzagCoeff_polynomial_exact`: exact $N$-th order
  Lagrange-derived staggered zigzag weights $\breve{Z}_N^j$ and rigorous proof of $N$-th order
  polynomial exactness for all $N \ge 1$.
* `Papers.arxiv_2505_17969.staggeredZigzagCoeffClosedForm`,
  `Papers.arxiv_2505_17969.staggeredZigzagCoeff_eq_closedForm`: explicit closed-form formula
  (Equation (33)) and proof of exact equivalence with `staggeredZigzagCoeff` for all $N, j$.
* `Papers.arxiv_2505_17969.staggeredZigzagDiff1`,
  `Papers.arxiv_2505_17969.staggeredZigzagDiff1_monomial_exact`: $N$-th order staggered zigzag
  finite difference operator for first derivatives (Equation (32)) and operator-level $N$-th order
  polynomial exactness on monomials `(y - x)^m`.

## Source correspondence

`zigzag.tex` (`arXiv:2505.17969v1`):
* Section 4.3 (Staggered zigzag schemes, Equations (32)–(33)): `staggeredZigzagNode`,
  `staggeredZigzagCoeff`, `staggeredZigzagCoeff_polynomial_exact`,
  `staggeredZigzagCoeffClosedForm`, `staggeredZigzagCoeff_eq_closedForm`,
  `staggeredZigzagDiff1`, `staggeredZigzagDiff1_monomial_exact`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset

namespace Papers.arxiv_2505_17969

/-! ### Section 4.3: Staggered Zigzag Finite Difference Schemes -/

/-- The $j$-th staggered zigzag grid offset `s_j = -(-1)^j (j - 1/2)` (`j ≥ 1`, and `0` for
`j = 0`): `s_1 = 1/2`, `s_2 = -3/2`, `s_3 = 5/2`, `s_4 = -7/2`, .... -/
def staggeredZigzagNode (j : ℕ) : ℚ :=
  if j = 0 then 0 else -(-1 : ℚ) ^ j * ((j : ℚ) - 1 / 2)

/-- Definitional unfolding of `staggeredZigzagNode`. -/
lemma staggeredZigzagNode_def (j : ℕ) :
    staggeredZigzagNode j = if j = 0 then 0 else -(-1 : ℚ) ^ j * ((j : ℚ) - 1 / 2) := rfl

/-- For `1 ≤ j`, `staggeredZigzagNode j ≠ 0`. -/
lemma staggeredZigzagNode_ne_zero {j : ℕ} (hj : 1 ≤ j) : staggeredZigzagNode j ≠ 0 := by
  simp only [staggeredZigzagNode, show j ≠ 0 by omega, ↓reduceIte]
  have hpow : (-1 : ℚ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  have hhalf : ((j : ℚ) - 1 / 2) ≠ 0 := by
    have : (1 : ℚ) ≤ (j : ℚ) := Nat.one_le_cast.mpr hj
    linarith
  exact mul_ne_zero (neg_ne_zero.mpr hpow) hhalf

/-- The map `j ↦ staggeredZigzagNode j` is injective on `ℕ`. -/
lemma staggeredZigzagNode_injective : Function.Injective staggeredZigzagNode := by
  intro a b hEq
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · rw [ha, hb]
  · exfalso
    simp only [staggeredZigzagNode, ha, ↓reduceIte] at hEq
    exact staggeredZigzagNode_ne_zero (Nat.one_le_iff_ne_zero.mpr hb) hEq.symm
  · exfalso
    simp only [staggeredZigzagNode, hb, ↓reduceIte] at hEq
    exact staggeredZigzagNode_ne_zero (Nat.one_le_iff_ne_zero.mpr ha) hEq
  · simp only [staggeredZigzagNode, ha, hb, ↓reduceIte] at hEq
    have habs : |(-(-1 : ℚ) ^ a * ((a : ℚ) - 1 / 2))| = |(-(-1 : ℚ) ^ b * ((b : ℚ) - 1 / 2))| :=
      congrArg abs hEq
    rw [abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_mul, abs_neg, abs_pow, abs_neg, abs_one, one_pow, one_mul] at habs
    have ha1 : (0 : ℚ) < (a : ℚ) - 1 / 2 := by
      have : (1 : ℚ) ≤ (a : ℚ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr ha)
      linarith
    have hb1 : (0 : ℚ) < (b : ℚ) - 1 / 2 := by
      have : (1 : ℚ) ≤ (b : ℚ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hb)
      linarith
    rw [abs_of_pos ha1, abs_of_pos hb1] at habs
    exact Nat.cast_injective (by linarith : (a : ℚ) = (b : ℚ))

/-- Exact $N$-th order staggered zigzag finite difference weight `\breve{Z}_N^j` defined via
Lagrange polynomial differentiation at `0` on the staggered zigzag stencil
`{0} ∪ {staggeredZigzagNode k | 1 ≤ k ≤ N}`. -/
def staggeredZigzagCoeff (N j : ℕ) : ℚ :=
  if 1 ≤ j ∧ j ≤ N then
    ∏ k ∈ (Icc 1 N).erase j,
      (-(staggeredZigzagNode k) / (staggeredZigzagNode j - staggeredZigzagNode k))
  else 0

/-- Definitional unfolding of `staggeredZigzagCoeff`. -/
lemma staggeredZigzagCoeff_def (N j : ℕ) :
    staggeredZigzagCoeff N j =
      if 1 ≤ j ∧ j ≤ N then
        ∏ k ∈ (Icc 1 N).erase j,
          (-(staggeredZigzagNode k) / (staggeredZigzagNode j - staggeredZigzagNode k))
      else 0 := rfl

/-- Exact $N$-th order polynomial exactness of the staggered zigzag weights `\breve{Z}_N^j`:
for every `N ≥ 1` and every `1 ≤ m ≤ N`, `∑_{j=1}^N \breve{Z}_N^j s_j^{m - 1} = δ_{m, 1}`
(equal to `1` for `m = 1` and `0` for `2 ≤ m ≤ N`). -/
theorem staggeredZigzagCoeff_polynomial_exact {N m : ℕ} (hN : 1 ≤ N) (hm1 : 1 ≤ m) (hmN : m ≤ N) :
    ∑ j ∈ Icc 1 N, staggeredZigzagCoeff N j * (staggeredZigzagNode j ^ (m - 1)) =
      if m = 1 then 1 else 0 := by
  have hm0 : m - 1 < (Icc 1 N).card := by
    rw [Nat.card_Icc]
    omega
  have h1 :
      ∑ j ∈ Icc 1 N, staggeredZigzagCoeff N j * (staggeredZigzagNode j ^ (m - 1)) =
        ∑ j ∈ Icc 1 N,
          (∏ k ∈ (Icc 1 N).erase j,
            (-(staggeredZigzagNode k) / (staggeredZigzagNode j - staggeredZigzagNode k))) *
            (staggeredZigzagNode j ^ (m - 1)) := by
    refine sum_congr rfl fun j hj ↦ ?_
    obtain ⟨hj1, hjN⟩ := mem_Icc.mp hj
    simp [staggeredZigzagCoeff_def, hj1, hjN]
  rw [h1, lagrange_zero_eval_monomial (Icc 1 N) staggeredZigzagNode
    staggeredZigzagNode_injective.injOn (m - 1) hm0]
  have hiff : m - 1 = 0 ↔ m = 1 := by omega
  simp [hiff]

/-- Closed-form factorial formula for the $N$-th order staggered zigzag finite difference weights:
`(-1)^{⌈1 + j / 2⌉} (2N - 1)! /`
`((2j - 1) 8^{N - 1} (N - 1)! ⌊(N + j - 1) / 2⌋! ⌊(N - j) / 2⌋!)`
for `1 ≤ j ≤ N`, and `0` otherwise. -/
def staggeredZigzagCoeffClosedForm (N j : ℕ) : ℚ :=
  if 1 ≤ j ∧ j ≤ N then
    (-1 : ℚ) ^ ((j + 3) / 2) * (Nat.factorial (2 * N - 1) : ℚ) /
      (((2 * j - 1 : ℕ) : ℚ) * (8 : ℚ) ^ (N - 1) * (Nat.factorial (N - 1) : ℚ) *
        (Nat.factorial ((N + j - 1) / 2) : ℚ) * (Nat.factorial ((N - j) / 2) : ℚ))
  else 0

/-- Definitional unfolding of `staggeredZigzagCoeffClosedForm`. -/
lemma staggeredZigzagCoeffClosedForm_def (N j : ℕ) :
    staggeredZigzagCoeffClosedForm N j =
      if 1 ≤ j ∧ j ≤ N then
        (-1 : ℚ) ^ ((j + 3) / 2) * (Nat.factorial (2 * N - 1) : ℚ) /
          (((2 * j - 1 : ℕ) : ℚ) * (8 : ℚ) ^ (N - 1) * (Nat.factorial (N - 1) : ℚ) *
            (Nat.factorial ((N + j - 1) / 2) : ℚ) * (Nat.factorial ((N - j) / 2) : ℚ))
      else 0 := rfl

private lemma staggeredZigzagCoeff_step {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    staggeredZigzagCoeff (N + 1) j =
      staggeredZigzagCoeff N j *
        (-(staggeredZigzagNode (N + 1)) /
          (staggeredZigzagNode j - staggeredZigzagNode (N + 1))) := by
  have hjN1 : j ≤ N + 1 := Nat.le_succ_of_le hjN
  simp only [staggeredZigzagCoeff_def, hj1, hjN, hjN1, and_self, ↓reduceIte]
  have hIcc : Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) := by
    ext x; simp only [mem_Icc, mem_insert]; omega
  have hne : N + 1 ≠ j := by omega
  have herase : (insert (N + 1) (Icc 1 N)).erase j = insert (N + 1) ((Icc 1 N).erase j) :=
    erase_insert_of_ne hne
  have hnotmem : N + 1 ∉ (Icc 1 N).erase j := by simp
  rw [hIcc, herase, prod_insert hnotmem, mul_comm]

private lemma staggeredZigzagCoeffClosedForm_step {N j : ℕ} (hj1 : 1 ≤ j) (hjN : j ≤ N) :
    staggeredZigzagCoeffClosedForm (N + 1) j =
      staggeredZigzagCoeffClosedForm N j *
        (-(staggeredZigzagNode (N + 1)) /
          (staggeredZigzagNode j - staggeredZigzagNode (N + 1))) := by
  have hjN1 : j ≤ N + 1 := Nat.le_succ_of_le hjN
  have hN1 : 1 ≤ N := by omega
  simp only [staggeredZigzagCoeffClosedForm_def, hj1, hjN, hjN1, and_self, ↓reduceIte,
    staggeredZigzagNode, show N + 1 ≠ 0 by omega, show j ≠ 0 by omega]
  have hfac2N : (Nat.factorial (2 * (N + 1) - 1) : ℚ) =
      (2 * (N : ℚ) + 1) * (2 * (N : ℚ)) * (Nat.factorial (2 * N - 1) : ℚ) := by
    have hidx : 2 * (N + 1) - 1 = ((2 * N - 1) + 1) + 1 := by omega
    conv_lhs => rw [hidx, Nat.factorial_succ, Nat.factorial_succ]
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ 2 * N)]
    push_cast; ring
  have hfacN : (Nat.factorial (N + 1 - 1) : ℚ) = (N : ℚ) * (Nat.factorial (N - 1) : ℚ) := by
    have hidx : N + 1 - 1 = (N - 1) + 1 := by omega
    conv_lhs => rw [hidx, Nat.factorial_succ]
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ N)]
    push_cast; ring
  have hpow8 : (8 : ℚ) ^ (N + 1 - 1) = 8 * (8 : ℚ) ^ (N - 1) := by
    have hidx : N + 1 - 1 = (N - 1) + 1 := by omega
    rw [hidx, pow_succ']
  rw [hfac2N, hfacN, hpow8]
  rcases Nat.even_or_odd (N + j) with ⟨M, hM⟩ | ⟨M, hM⟩
  · -- N + j = 2 * M: (-1)^(N + 1) = -(-1)^j
    rw [← two_mul] at hM
    have hdiv1 : (N + j - 1) / 2 = M - 1 := by omega
    have hdiv2 : (N + 1 + j - 1) / 2 = M := by omega
    have hdiv3 : (N - j) / 2 = M - j := by omega
    have hdiv4 : (N + 1 - j) / 2 = M - j := by omega
    rw [hdiv1, hdiv2, hdiv3, hdiv4]
    have hfacM : (Nat.factorial M : ℚ) = (M : ℚ) * (Nat.factorial (M - 1) : ℚ) := by
      have hidx : M = (M - 1) + 1 := by omega
      conv_lhs => rw [hidx, Nat.factorial_succ]
      rw [Nat.cast_mul, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ M)]
      push_cast; ring
    rw [hfacM]
    have hpow_rel : (-1 : ℚ) ^ (N + 1) = -((-1 : ℚ) ^ j) := by
      have hsum : (-1 : ℚ) ^ (N + 1 + j) = -1 := by
        have : N + 1 + j = 2 * M + 1 := by omega
        rw [this, pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul]
      have hpowj2 : ((-1 : ℚ) ^ j) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      calc
        (-1 : ℚ) ^ (N + 1) = (-1 : ℚ) ^ (N + 1 + j) * (-1 : ℚ) ^ j := by
          rw [pow_add (-1 : ℚ) (N + 1) j, mul_assoc, ← sq, hpowj2, mul_one]
        _ = -((-1 : ℚ) ^ j) := by rw [hsum]; ring
    rw [hpow_rel]
    have hp1 : ((2 * j - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hp2 : (8 : ℚ) ^ (N - 1) ≠ 0 := by positivity
    have hp3 : (Nat.factorial (N - 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hp4 : (Nat.factorial (M - 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hp5 : (Nat.factorial (M - j) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hpowj : (-1 : ℚ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    have hM_eq : 2 * (M : ℚ) = (N : ℚ) + (j : ℚ) := by
      have hcast : ((2 * M : ℕ) : ℚ) = ((N + j : ℕ) : ℚ) := Nat.cast_inj.mpr hM.symm
      rw [Nat.cast_mul, Nat.cast_add] at hcast
      push_cast at hcast
      linarith
    have hd : (-((-1 : ℚ) ^ j) * ((j : ℚ) - 1 / 2) -
        -(-((-1 : ℚ) ^ j)) * (((N + 1 : ℕ) : ℚ) - 1 / 2)) ≠ 0 := by
      have hsimp : (-((-1 : ℚ) ^ j) * ((j : ℚ) - 1 / 2) -
          -(-((-1 : ℚ) ^ j)) * (((N + 1 : ℕ) : ℚ) - 1 / 2)) =
          -((-1 : ℚ) ^ j) * ((N : ℚ) + (j : ℚ)) := by push_cast; ring
      rw [hsimp]
      exact mul_ne_zero (neg_ne_zero.mpr hpowj) (by positivity)
    have hd' : (-((N : ℚ) * 2) - (j : ℚ) * 2) ≠ 0 := by
      have : (0 : ℚ) < (N : ℚ) := by positivity
      have : (0 : ℚ) < (j : ℚ) := by positivity
      linarith
    push_cast at hd ⊢
    field_simp [hp1, hp2, hp3, hp4, hp5, hN0, hM0, hd, hd']
    set inv := (-((N : ℚ) * 2) - (j : ℚ) * 2)⁻¹
    have hd_inv : inv * (-((N : ℚ) * 2) - (j : ℚ) * 2) = 1 := inv_mul_cancel₀ hd'
    linear_combination -2 * (2 * (N : ℚ) + 1) * hd_inv + 4 * (2 * (N : ℚ) + 1) * inv * hM_eq
  · -- N + j = 2 * M + 1: (-1)^(N + 1) = (-1)^j
    have hdiv1 : (N + j - 1) / 2 = M := by omega
    have hdiv2 : (N + 1 + j - 1) / 2 = M := by omega
    have hdiv3 : (N - j) / 2 = M - j := by omega
    have hdiv4 : (N + 1 - j) / 2 = M - j + 1 := by omega
    rw [hdiv1, hdiv2, hdiv3, hdiv4]
    have hfacMj : (Nat.factorial (M - j + 1) : ℚ) =
        ((M - j : ℕ) + 1 : ℚ) * (Nat.factorial (M - j) : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfacMj]
    have hpow_rel : (-1 : ℚ) ^ (N + 1) = (-1 : ℚ) ^ j := by
      have hsum : (-1 : ℚ) ^ (N + 1 + j) = 1 := by
        have : N + 1 + j = 2 * (M + 1) := by omega
        rw [this, pow_mul, neg_one_sq, one_pow]
      have hpowj2 : ((-1 : ℚ) ^ j) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      calc
        (-1 : ℚ) ^ (N + 1) = (-1 : ℚ) ^ (N + 1 + j) * (-1 : ℚ) ^ j := by
          rw [pow_add (-1 : ℚ) (N + 1) j, mul_assoc, ← sq, hpowj2, mul_one]
        _ = (-1 : ℚ) ^ j := by rw [hsum, one_mul]
    rw [hpow_rel]
    have hp1 : ((2 * j - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hp2 : (8 : ℚ) ^ (N - 1) ≠ 0 := by positivity
    have hp3 : (Nat.factorial (N - 1) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hp4 : (Nat.factorial M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hp5 : (Nat.factorial (M - j) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hMj0 : (((M - j : ℕ) : ℚ) + 1) ≠ 0 := by positivity
    have hpowj : (-1 : ℚ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    have hM_eq : 2 * ((M - j : ℕ) : ℚ) + 2 = (N : ℚ) - (j : ℚ) + 1 := by
      have hnat : 2 * (M - j) + 2 = N - j + 1 := by omega
      have hcast : ((2 * (M - j) + 2 : ℕ) : ℚ) = ((N - j + 1 : ℕ) : ℚ) := Nat.cast_inj.mpr hnat
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_add, Nat.cast_sub hjN] at hcast
      push_cast at hcast
      linarith
    have hd : (-((-1 : ℚ) ^ j) * ((j : ℚ) - 1 / 2) -
        -((-1 : ℚ) ^ j) * (((N + 1 : ℕ) : ℚ) - 1 / 2)) ≠ 0 := by
      have hsimp : (-((-1 : ℚ) ^ j) * ((j : ℚ) - 1 / 2) -
          -((-1 : ℚ) ^ j) * (((N + 1 : ℕ) : ℚ) - 1 / 2)) =
          ((-1 : ℚ) ^ j) * ((N : ℚ) - (j : ℚ) + 1) := by push_cast; ring
      rw [hsimp]
      have hpos : (0 : ℚ) < (N : ℚ) - (j : ℚ) + 1 := by
        have : (j : ℚ) ≤ (N : ℚ) := Nat.cast_le.mpr hjN
        linarith
      exact mul_ne_zero hpowj hpos.ne'
    have hd' : (2 + (N : ℚ) * 2 - (j : ℚ) * 2) ≠ 0 := by
      have : (j : ℚ) ≤ (N : ℚ) := Nat.cast_le.mpr hjN
      linarith
    push_cast at hd ⊢
    field_simp [hp1, hp2, hp3, hp4, hp5, hN0, hMj0, hd, hd']
    set inv := (2 + (N : ℚ) * 2 - (j : ℚ) * 2)⁻¹
    have hd_inv : inv * (2 + (N : ℚ) * 2 - (j : ℚ) * 2) = 1 := inv_mul_cancel₀ hd'
    linear_combination
      -2 * (2 * (N : ℚ) + 1) * hd_inv -
        (2 * (N : ℚ) + 1) * (4 * inv) * hM_eq

private lemma staggeredZigzagCoeff_diag_step {N : ℕ} (hN : 1 ≤ N) :
    staggeredZigzagCoeff (N + 1) (N + 1) =
      staggeredZigzagCoeff N N *
        ((-(staggeredZigzagNode N) /
            (staggeredZigzagNode (N + 1) - staggeredZigzagNode N)) *
          ∏ k ∈ Icc 1 (N - 1),
            ((staggeredZigzagNode N - staggeredZigzagNode k) /
              (staggeredZigzagNode (N + 1) - staggeredZigzagNode k))) := by
  simp only [staggeredZigzagCoeff_def, hN, le_rfl, and_self, show 1 ≤ N + 1 by omega, ↓reduceIte]
  have herase1 : (Icc 1 (N + 1)).erase (N + 1) = insert N (Icc 1 (N - 1)) := by
    ext x; simp only [mem_erase, mem_Icc, mem_insert]; omega
  have herase2 : (Icc 1 N).erase N = Icc 1 (N - 1) := by
    ext x; simp only [mem_erase, mem_Icc]; omega
  have hnotmem : N ∉ Icc 1 (N - 1) := by
    simp only [mem_Icc]
    omega
  rw [herase1, herase2, prod_insert hnotmem, mul_left_comm, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun k hk ↦ ?_
  have hk_ne : staggeredZigzagNode k ≠ 0 := staggeredZigzagNode_ne_zero (mem_Icc.mp hk).1
  have hd1 : staggeredZigzagNode (N + 1) - staggeredZigzagNode k ≠ 0 :=
    sub_ne_zero.mpr fun hEq ↦ by
      have := staggeredZigzagNode_injective hEq
      simp only [mem_Icc] at hk; omega
  have hd2 : staggeredZigzagNode N - staggeredZigzagNode k ≠ 0 :=
    sub_ne_zero.mpr fun hEq ↦ by
      have := staggeredZigzagNode_injective hEq
      simp only [mem_Icc] at hk; omega
  field_simp [hk_ne, hd1, hd2]

private lemma staggeredZigzag_diag_pair_even {q i : ℕ} (hi1 : 1 ≤ i) (hi : 2 * i ≤ 2 * q) :
    ((staggeredZigzagNode (2 * q + 1) - staggeredZigzagNode (2 * i - 1)) /
        (staggeredZigzagNode (2 * q + 2) - staggeredZigzagNode (2 * i - 1))) *
      ((staggeredZigzagNode (2 * q + 1) - staggeredZigzagNode (2 * i)) /
        (staggeredZigzagNode (2 * q + 2) - staggeredZigzagNode (2 * i))) = 1 := by
  have hiq : i ≤ q := by omega
  have hodd_pow : (-1 : ℚ) ^ (2 * i - 1) = -1 := by
    have hidx : 2 * i - 1 = 2 * (i - 1) + 1 := by omega
    rw [hidx, pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  have heven_pow : (-1 : ℚ) ^ (2 * i) = 1 := by
    rw [pow_mul, neg_one_sq, one_pow]
  have hq1_pow : (-1 : ℚ) ^ (2 * q + 1) = -1 := by
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  have hq2_pow : (-1 : ℚ) ^ (2 * q + 2) = 1 := by
    rw [show 2 * q + 2 = 2 * (q + 1) by omega, pow_mul, neg_one_sq, one_pow]
  simp only [staggeredZigzagNode, show 2 * q + 1 ≠ 0 by omega, show 2 * q + 2 ≠ 0 by omega,
    show 2 * i - 1 ≠ 0 by omega, show 2 * i ≠ 0 by omega, ↓reduceIte,
    hodd_pow, heven_pow, hq1_pow, hq2_pow]
  rw [Nat.cast_sub (by omega : 1 ≤ 2 * i)]
  have hi_le_q : (i : ℚ) ≤ (q : ℚ) := Nat.cast_le.mpr hiq
  have hi_ge_1 : (1 : ℚ) ≤ (i : ℚ) := by exact_mod_cast hi1
  have hd1 : (1 * (((2 * q + 2 : ℕ) : ℚ) - 1 / 2) - -(-1 : ℚ) * ((2 * i - 1 : ℚ) - 1 / 2)) ≠ 0 := by
    push_cast; linarith
  have hd2 : (1 * (((2 * q + 2 : ℕ) : ℚ) - 1 / 2) - -1 * (((2 * i : ℕ) : ℚ) - 1 / 2)) ≠ 0 := by
    push_cast; linarith
  have hd3 : ((q : ℚ) * 16 + (q : ℚ) ^ 2 * 16 + (i : ℚ) * 16 - (i : ℚ) ^ 2 * 16) ≠ 0 := by
    have : 0 < ((q : ℚ) + (i : ℚ)) * ((q : ℚ) - (i : ℚ) + 1) := by nlinarith
    linarith
  push_cast at hd1 hd2 ⊢
  field_simp [hd1, hd2, hd3]
  have hd_inv :
      ((q : ℚ) * 16 + (q : ℚ) ^ 2 * 16 + (i : ℚ) * 16 - (i : ℚ) ^ 2 * 16)⁻¹ *
        ((q : ℚ) * 16 + (q : ℚ) ^ 2 * 16 + (i : ℚ) * 16 - (i : ℚ) ^ 2 * 16) = 1 :=
    inv_mul_cancel₀ hd3
  linear_combination hd_inv

private lemma staggeredZigzag_diag_pair_odd {q i : ℕ} (hi1 : 1 ≤ i) (hi : 2 * i + 1 ≤ 2 * q + 1) :
    ((staggeredZigzagNode (2 * q + 2) - staggeredZigzagNode (2 * i)) /
        (staggeredZigzagNode (2 * q + 3) - staggeredZigzagNode (2 * i))) *
      ((staggeredZigzagNode (2 * q + 2) - staggeredZigzagNode (2 * i + 1)) /
        (staggeredZigzagNode (2 * q + 3) - staggeredZigzagNode (2 * i + 1))) = 1 := by
  have hiq : i ≤ q := by omega
  have heven_pow : (-1 : ℚ) ^ (2 * i) = 1 := by
    rw [pow_mul, neg_one_sq, one_pow]
  have hodd_pow : (-1 : ℚ) ^ (2 * i + 1) = -1 := by
    rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
  have hq2_pow : (-1 : ℚ) ^ (2 * q + 2) = 1 := by
    rw [show 2 * q + 2 = 2 * (q + 1) by omega, pow_mul, neg_one_sq, one_pow]
  have hq3_pow : (-1 : ℚ) ^ (2 * q + 3) = -1 := by
    rw [pow_succ, hq2_pow, one_mul]
  simp only [staggeredZigzagNode, show 2 * q + 2 ≠ 0 by omega, show 2 * q + 3 ≠ 0 by omega,
    show 2 * i ≠ 0 by omega, show 2 * i + 1 ≠ 0 by omega, ↓reduceIte,
    heven_pow, hodd_pow, hq2_pow, hq3_pow]
  have hi_le_q : (i : ℚ) ≤ (q : ℚ) := Nat.cast_le.mpr hiq
  have hi_ge_1 : (1 : ℚ) ≤ (i : ℚ) := by exact_mod_cast hi1
  have hd1 : (-(-1 : ℚ) * (((2 * q + 3 : ℕ) : ℚ) - 1 / 2) -
      -1 * (((2 * i : ℕ) : ℚ) - 1 / 2)) ≠ 0 := by
    push_cast; linarith
  have hd2 : (-(-1 : ℚ) * (((2 * q + 3 : ℕ) : ℚ) - 1 / 2) -
      -(-1 : ℚ) * (((2 * i + 1 : ℕ) : ℚ) - 1 / 2)) ≠ 0 := by
    push_cast; linarith
  have hd3 : (16 + (q : ℚ) * 32 + (q : ℚ) ^ 2 * 16 - (i : ℚ) ^ 2 * 16) ≠ 0 := by
    have : 0 < ((q : ℚ) + 1 + (i : ℚ)) * ((q : ℚ) + 1 - (i : ℚ)) := by nlinarith
    linarith
  push_cast at hd1 hd2 ⊢
  field_simp [hd1, hd2, hd3]
  have hd_inv :
      (16 + (q : ℚ) * 32 + (q : ℚ) ^ 2 * 16 - (i : ℚ) ^ 2 * 16)⁻¹ *
        (16 + (q : ℚ) * 32 + (q : ℚ) ^ 2 * 16 - (i : ℚ) ^ 2 * 16) = 1 :=
    inv_mul_cancel₀ hd3
  linear_combination hd_inv

private lemma staggeredZigzag_prod_diag_ratio (N : ℕ) (hN : 1 ≤ N) :
    (∏ k ∈ Icc 1 (N - 1),
      ((staggeredZigzagNode N - staggeredZigzagNode k) /
        (staggeredZigzagNode (N + 1) - staggeredZigzagNode k))) = (-1 : ℚ) ^ (N - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hN
  clear hN
  rw [add_comm 1 m, Nat.add_sub_cancel]
  rcases Nat.even_or_odd m with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · rw [← two_mul]
    have hpow_even : (-1 : ℚ) ^ (2 * q) = 1 := by rw [pow_mul, neg_one_sq, one_pow]
    rw [hpow_even]
    have hgen : ∀ t : ℕ, t ≤ q →
        (∏ k ∈ Icc 1 (2 * t),
          ((staggeredZigzagNode (2 * q + 1) - staggeredZigzagNode k) /
            (staggeredZigzagNode (2 * q + 2) - staggeredZigzagNode k))) = 1 := by
      intro t ht
      induction t with
      | zero => simp
      | succ s ih =>
        have hsplit : Icc 1 (2 * (s + 1)) =
            insert (2 * (s + 1) - 1) (insert (2 * (s + 1)) (Icc 1 (2 * s))) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        have hnm1 : 2 * (s + 1) - 1 ∉ insert (2 * (s + 1)) (Icc 1 (2 * s)) := by
          simp only [mem_insert, mem_Icc]; omega
        have hnm2 : 2 * (s + 1) ∉ Icc 1 (2 * s) := by
          simp only [mem_Icc]; omega
        rw [hsplit, prod_insert hnm1, prod_insert hnm2, ← mul_assoc,
          staggeredZigzag_diag_pair_even (by omega) (by omega), one_mul, ih (by omega)]
    exact hgen q le_rfl
  · have hpow_odd : (-1 : ℚ) ^ (2 * q + 1) = -1 := by
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
    rw [hpow_odd]
    have hgen : ∀ t : ℕ, t ≤ q →
        (∏ k ∈ Icc 1 (2 * t + 1),
          ((staggeredZigzagNode (2 * q + 2) - staggeredZigzagNode k) /
            (staggeredZigzagNode (2 * q + 3) - staggeredZigzagNode k))) = -1 := by
      intro t ht
      induction t with
      | zero =>
        simp only [Nat.mul_zero, Nat.zero_add, Icc_self, prod_singleton, staggeredZigzagNode,
          one_ne_zero, show 2 * q + 2 ≠ 0 by omega, show 2 * q + 3 ≠ 0 by omega, ↓reduceIte,
          pow_one]
        have hq2 : (-1 : ℚ) ^ (2 * q + 2) = 1 := by
          rw [show 2 * q + 2 = 2 * (q + 1) by omega, pow_mul, neg_one_sq, one_pow]
        have hq3 : (-1 : ℚ) ^ (2 * q + 3) = -1 := by
          rw [pow_succ, hq2, one_mul]
        rw [hq2, hq3]
        have hd : (-(-1 : ℚ) * (((2 * q + 3 : ℕ) : ℚ) - 1 / 2) -
            -(-1 : ℚ) * ((1 : ℚ) - 1 / 2)) ≠ 0 := by
          push_cast; linarith
        have hd2 : (4 + (q : ℚ) * 4) ≠ 0 := by positivity
        push_cast at hd ⊢
        field_simp [hd, hd2]
        have hd_inv : (4 + (q : ℚ) * 4)⁻¹ * (4 + (q : ℚ) * 4) = 1 := inv_mul_cancel₀ hd2
        linear_combination -hd_inv
      | succ s ih =>
        have hsplit : Icc 1 (2 * (s + 1) + 1) =
            insert (2 * (s + 1)) (insert (2 * (s + 1) + 1) (Icc 1 (2 * s + 1))) := by
          ext x; simp only [mem_Icc, mem_insert]; omega
        have hnm1 : 2 * (s + 1) ∉ insert (2 * (s + 1) + 1) (Icc 1 (2 * s + 1)) := by
          simp only [mem_insert, mem_Icc]; omega
        have hnm2 : 2 * (s + 1) + 1 ∉ Icc 1 (2 * s + 1) := by
          simp only [mem_Icc]; omega
        rw [hsplit, prod_insert hnm1, prod_insert hnm2, ← mul_assoc,
          staggeredZigzag_diag_pair_odd (by omega) (by omega), one_mul, ih (by omega)]
    exact hgen q le_rfl

private lemma staggeredZigzagCoeffClosedForm_diag_eq (j : ℕ) (hj : 1 ≤ j) :
    staggeredZigzagCoeff j j = staggeredZigzagCoeffClosedForm j j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  clear hj
  rw [add_comm 1 m]
  induction m with
  | zero =>
    simp [staggeredZigzagCoeff, staggeredZigzagCoeffClosedForm]
  | succ m ih =>
    rw [staggeredZigzagCoeff_diag_step (by omega), ih,
      staggeredZigzag_prod_diag_ratio (m + 1) (by omega), Nat.add_sub_cancel]
    simp only [staggeredZigzagCoeffClosedForm_def, show 1 ≤ m + 1 by omega,
      show 1 ≤ m + 1 + 1 by omega, le_rfl, and_self, ↓reduceIte, staggeredZigzagNode,
      show m + 1 ≠ 0 by omega, show m + 1 + 1 ≠ 0 by omega]
    have hdiv1 : (m + 1 + (m + 1) - 1) / 2 = m := by omega
    have hdiv2 : (m + 1 + 1 + (m + 1 + 1) - 1) / 2 = m + 1 := by omega
    rw [hdiv1, hdiv2]
    simp only [Nat.sub_self, Nat.add_sub_cancel]
    have hfac_m1 : (Nat.factorial (m + 1) : ℚ) = ((m : ℚ) + 1) * (Nat.factorial m : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hfac_2m1 : (Nat.factorial (2 * (m + 1) - 1) : ℚ) =
        (2 * (m : ℚ) + 1) * (Nat.factorial (2 * m) : ℚ) := by
      have hidx : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
      rw [hidx, Nat.factorial_succ]; push_cast; ring
    have hfac_2m3 : (Nat.factorial (2 * (m + 1 + 1) - 1) : ℚ) =
        (2 * (m : ℚ) + 3) * (2 * (m : ℚ) + 2) * (2 * (m : ℚ) + 1) *
          (Nat.factorial (2 * m) : ℚ) := by
      have hidx : 2 * (m + 1 + 1) - 1 = ((2 * m + 1) + 1) + 1 := by omega
      rw [hidx, Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hpow8 : (8 : ℚ) ^ (m + 1) = 8 * (8 : ℚ) ^ m := by ring
    have hsign_rel : (-1 : ℚ) ^ ((m + 1 + 1 + 3) / 2) =
        (-1 : ℚ) ^ ((m + 1 + 3) / 2) * (-1 : ℚ) ^ m := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · rw [← two_mul]
        have hd1 : (2 * k + 1 + 1 + 3) / 2 = k + 2 := by omega
        have hd2 : (2 * k + 1 + 3) / 2 = k + 2 := by omega
        rw [hd1, hd2, pow_mul (-1 : ℚ) 2 k, neg_one_sq, one_pow, mul_one]
      · have hd1 : (2 * k + 1 + 1 + 1 + 3) / 2 = k + 3 := by omega
        have hd2 : (2 * k + 1 + 1 + 3) / 2 = k + 2 := by omega
        rw [hd1, hd2, pow_succ (-1 : ℚ) (k + 2), pow_add (-1 : ℚ) (2 * k) 1,
          pow_mul (-1 : ℚ) 2 k, neg_one_sq, one_pow, pow_one, one_mul]
    rw [hfac_m1, hfac_2m1, hfac_2m3, hpow8, hsign_rel]
    have hpow_m2 : (-1 : ℚ) ^ (m + 1 + 1) = -((-1 : ℚ) ^ (m + 1)) := by rw [pow_succ']; ring
    rw [hpow_m2]
    have hp1 : ((2 * (m + 1) - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hp2 : ((2 * (m + 1 + 1) - 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hp3 : (8 : ℚ) ^ m ≠ 0 := by positivity
    have hp4 : (Nat.factorial m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    have hd : (-((-1 : ℚ) ^ (m + 1)) * (((m + 1 + 1 : ℕ) : ℚ) - 1 / 2) -
        -(-1 : ℚ) ^ (m + 1) * (((m + 1 : ℕ) : ℚ) - 1 / 2)) ≠ 0 := by
      have : (-((-1 : ℚ) ^ (m + 1)) * (((m + 1 + 1 : ℕ) : ℚ) - 1 / 2) -
          -(-1 : ℚ) ^ (m + 1) * (((m + 1 : ℕ) : ℚ) - 1 / 2)) =
          (-1 : ℚ) ^ m := by
        rw [pow_succ (-1 : ℚ) m]
        push_cast
        ring
      rw [this]; exact pow_ne_zero _ (by norm_num)
    have hd' : (4 + (m : ℚ) * 4) ≠ 0 := by positivity
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * (m + 1))] at hp1
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * (m + 1 + 1))] at hp2
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * (m + 1 + 1)),
      Nat.cast_sub (by omega : 1 ≤ 2 * (m + 1))]
    push_cast at hd hp1 hp2 ⊢
    field_simp [hp1, hp2, hp3, hp4, hm1, hd, hd']
    have hd_inv : (4 + (m : ℚ) * 4)⁻¹ * (4 + (m : ℚ) * 4) = 1 := inv_mul_cancel₀ hd'
    linear_combination (4 * (m : ℚ) + 6) * hd_inv

/-- Exact equivalence between the Lagrange-derived staggered zigzag weights
`staggeredZigzagCoeff N j` and the closed-form formula `staggeredZigzagCoeffClosedForm N j`
for all `N, j : ℕ`. -/
theorem staggeredZigzagCoeff_eq_closedForm (N j : ℕ) :
    staggeredZigzagCoeff N j = staggeredZigzagCoeffClosedForm N j := by
  by_cases hj0 : j = 0
  · subst hj0; simp [staggeredZigzagCoeff, staggeredZigzagCoeffClosedForm]
  by_cases hjN : N < j
  · simp [staggeredZigzagCoeff_def, staggeredZigzagCoeffClosedForm_def,
      show ¬ (1 ≤ j ∧ j ≤ N) by omega]
  push Not at hjN
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjN
  induction d with
  | zero =>
    rw [add_zero]
    exact staggeredZigzagCoeffClosedForm_diag_eq j (Nat.one_le_iff_ne_zero.mpr hj0)
  | succ d ih =>
    rw [← add_assoc, staggeredZigzagCoeff_step (Nat.one_le_iff_ne_zero.mpr hj0) (by omega),
      staggeredZigzagCoeffClosedForm_step (Nat.one_le_iff_ne_zero.mpr hj0) (by omega),
      ih (by omega)]

/-- The $N$-th order staggered zigzag finite difference approximation of `f'` at `x`
with orientation sign `s : ℝ` (`s = 1` for forward-first, `s = -1` for backward-first):
`∑_{j=1}^N Z̆_N^j (f(x + s s_j dx) - f(x)) / (s s_j dx)`. -/
noncomputable def staggeredZigzagDiff1 (s : ℝ) (N : ℕ) (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∑ j ∈ Icc 1 N,
    (staggeredZigzagCoeff N j : ℂ) *
      (f (x + s * (staggeredZigzagNode j : ℝ) * dx) - f x) /
      ((s : ℂ) * ((staggeredZigzagNode j : ℝ) : ℂ) * (dx : ℂ))

/-- Definitional unfolding of `staggeredZigzagDiff1`. -/
lemma staggeredZigzagDiff1_def (s : ℝ) (N : ℕ) (dx : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    staggeredZigzagDiff1 s N dx f x =
      ∑ j ∈ Icc 1 N,
        (staggeredZigzagCoeff N j : ℂ) *
          (f (x + s * (staggeredZigzagNode j : ℝ) * dx) - f x) /
          ((s : ℂ) * ((staggeredZigzagNode j : ℝ) : ℂ) * (dx : ℂ)) := rfl

/-- Operator-level $N$-th order polynomial exactness of `staggeredZigzagDiff1`: for `s ≠ 0`,
`dx ≠ 0`, `1 ≤ N`, and every monomial degree `m ≤ N`, `staggeredZigzagDiff1 s N dx` differentiates
`y ↦ (y - x)^m` at `x` with exact value `1` for `m = 1` and `0` otherwise. -/
theorem staggeredZigzagDiff1_monomial_exact {s dx : ℝ} (hs : s ≠ 0) (hdx : dx ≠ 0)
    {N m : ℕ} (hN : 1 ≤ N) (hm : m ≤ N) (x : ℝ) :
    staggeredZigzagDiff1 s N dx (fun y ↦ ((y - x : ℝ) : ℂ) ^ m) x =
      if m = 1 then 1 else 0 := by
  rw [staggeredZigzagDiff1_def]
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · simp
  · have hsum :
        ∑ j ∈ Icc 1 N,
          (staggeredZigzagCoeff N j : ℂ) *
            (((x + s * (staggeredZigzagNode j : ℝ) * dx - x : ℝ) : ℂ) ^ m -
              ((x - x : ℝ) : ℂ) ^ m) /
            ((s : ℂ) * ((staggeredZigzagNode j : ℝ) : ℂ) * (dx : ℂ)) =
          ((s : ℂ) * (dx : ℂ)) ^ (m - 1) *
            ∑ j ∈ Icc 1 N,
              (staggeredZigzagCoeff N j : ℂ) * ((staggeredZigzagNode j : ℂ) ^ (m - 1)) := by
      rw [mul_sum]
      refine sum_congr rfl fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (mem_Icc.mp hj).1
      have hnode_ne : ((staggeredZigzagNode j : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast staggeredZigzagNode_ne_zero hj1
      have hs_ne : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
      have hdx_ne : (dx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hdx
      have hden_ne : (s : ℂ) * ((staggeredZigzagNode j : ℝ) : ℂ) * (dx : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hs_ne hnode_ne) hdx_ne
      have hsub1 :
          (x + s * (staggeredZigzagNode j : ℝ) * dx - x : ℝ) =
            s * (staggeredZigzagNode j : ℝ) * dx := by ring
      rw [hsub1, sub_self, Complex.ofReal_zero, zero_pow (by omega : m ≠ 0), sub_zero]
      have hcast_h :
          ((s * (staggeredZigzagNode j : ℝ) * dx : ℝ) : ℂ) =
            (s : ℂ) * ((staggeredZigzagNode j : ℝ) : ℂ) * (dx : ℂ) := by push_cast; ring
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_lhs => rw [hcast_h, hm_eq, pow_succ]
      rw [← mul_assoc, mul_div_cancel_right₀ _ hden_ne]
      have hcast_node : ((staggeredZigzagNode j : ℝ) : ℂ) = (staggeredZigzagNode j : ℂ) := by
        norm_cast
      rw [hcast_node]
      ring
    rw [hsum]
    have hexact := congrArg (algebraMap ℚ ℂ)
      (staggeredZigzagCoeff_polynomial_exact hN hm1 hm)
    simp only [eq_ratCast, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow] at hexact
    rw [hexact]
    by_cases hm_one : m = 1
    · subst hm_one; simp
    · simp [hm_one]

end Papers.arxiv_2505_17969
