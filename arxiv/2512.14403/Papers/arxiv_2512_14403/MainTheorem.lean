module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeck Lim, Akshat Mudgal, Cosmin Pohoata,
   Xuancheng Shao, "On exponential Freiman dimension", arXiv:2512.14403,
   https://arxiv.org/abs/2512.14403. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Papers.arxiv_2512_14403.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_2512_14403.BlockDecomp
import Papers.arxiv_2512_14403.EvenDim
import Papers.arxiv_2512_14403.OddModified
import Papers.arxiv_2512_14403.Parallelepiped
import Papers.arxiv_2512_14403.Preliminary
import Papers.arxiv_2512_14403.SmallDim

/-!
# Main Theorems: Exponential Freiman Dimension and Hypercube Inequality

This module combines the small-dimension (`Preliminary`), even-dimension (`EvenDim`),
odd-dimension (`OddModified`), and compression/Brunn--Minkowski reduction (`BlockDecomp`)
results to prove Theorems 1.1 and 1.2 of *On exponential Freiman dimension* (`arXiv:2512.14403`).

## Main declarations

* `Papers.arxiv_2512_14403.mainIneq`: Theorem 1.2,
  the discrete hypercube/hypergrid inequality for all integers $0 \le k < d$.
* `Papers.arxiv_2512_14403.card_add_self_ge_of_containsParallelepiped`: generalized
  parallelepiped sumset lower bound $|A + A| \ge C_d (|A| - 2^d) + 3^d$ whenever $A$ contains a
  non-degenerate $d$-parallelepiped ($d \ge 1$).
* `Papers.arxiv_2512_14403.thm_Cd_main_space`: Theorem 1.1 in an arbitrary real vector space.
* `thm_Cd_main`: Theorem 1.1 for finite sets $A \subset \mathbb{R}^m$ of exponential Freiman
  dimension $d \ge 1$.
* `Papers.arxiv_2512_14403.expFreimanConst_lt_three_halves_pow` and
  `Papers.arxiv_2512_14403.card_add_self_gt_const_mul_card`: positivity of the constant term
  $3^d - 2^d C_d > 0$ for all $d \ge 12$.

## Source correspondence

From `A+A_cubes_arxiv.tex`:
* Section 1 (`\label{thm:Cd-main}`, lines 251--265):
  `thm_Cd_main`, `thm_Cd_main_space`, `card_add_self_ge_of_containsParallelepiped`.
* Section 1 (lines 299--301): `expFreimanConst_lt_three_halves_pow`,
  `card_add_self_gt_const_mul_card`.
* Section 1 (`\label{lem:mainineq}`, lines 323--337): `mainIneq`.

## Source notes

None (`mainIneq` and `thm_Cd_main` are proved unconditionally under standard Lean axioms using the
repaired inequalities in `OddModified.lean`; see `Papers/arxiv_2512_14403/README.md`).
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2512_14403

/-- **Theorem 1.2**. For integers $0 \le k < d$ and
non-negative families $\{x_u\}_{u \in \{0, 1\}^k}$, $\{y_w\}_{w \in \{0, 1, 2\}^k}$ satisfying
$y_{u+v} \ge x_u + x_v$ for all $u, v \in \{0, 1\}^k$ and $x_u \ge x_v$ whenever $u \le v$
coordinatewise,
$$\sum_{w \in \{0, 1, 2\}^k} y_w^{d - k} \ge C_d \sum_{u \in \{0, 1\}^k} x_u^{d - k}.$$ -/
theorem mainIneq {d k : ℕ} (hkd : k < d)
    {x : (Fin k → Fin 2) → ℝ} {y : (Fin k → Fin 3) → ℝ} (h : ValidCubeSeq k x y) :
    expFreimanConst d * ∑ u : Fin k → Fin 2, (x u) ^ (d - k) ≤
      ∑ w : Fin k → Fin 3, (y w) ^ (d - k) := by
  by_cases hd5 : d ≤ 5
  · exact mainIneq_of_le_five (by omega) hd5 hkd h
  · rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show m + m = 2 * m by omega] at hkd ⊢
      exact mainIneq_even (by omega) hkd h
    · exact mainIneq_odd (by omega) hkd h

/-- Parallelepiped sumset lower bound: for every $d \ge 1$ and every finite set $A$ in a real
vector space $E$ containing a non-degenerate $d$-dimensional parallelepiped,
$$|A + A| \ge C_d (|A| - 2^d) + 3^d.$$ -/
theorem card_add_self_ge_of_containsParallelepiped
    {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {A : Finset E} {d : ℕ} (hd : 1 ≤ d) (hP : ContainsParallelepiped A d) :
    expFreimanConst d * ((A.card : ℝ) - 2 ^ d) + 3 ^ d ≤ ((A + A).card : ℝ) :=
  card_add_self_ge_of_analytic hd hP fun _ hk _ _ h ↦ mainIneq hk h

/-- **Theorem 1.1** in an arbitrary real vector space $E$: for every $d \ge 1$ and every finite
set $A \subset E$ with exponential Freiman dimension $d$,
$$|A + A| \ge C_d (|A| - 2^d) + 3^d.$$ -/
theorem thm_Cd_main_space
    {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {A : Finset E} {d : ℕ} (hd : 1 ≤ d) (hdim : expFreimanDim A = d) :
    expFreimanConst d * ((A.card : ℝ) - 2 ^ d) + 3 ^ d ≤ ((A + A).card : ℝ) :=
  card_add_self_ge_of_containsParallelepiped hd
    (containsParallelepiped_of_le_expFreimanDim hd hdim.ge)

/-- **Theorem 1.1**: for every $d \ge 1$ and
every finite set $A \subset \mathbb{R}^m$ with exponential Freiman dimension $d$,
$$|A + A| \ge C_d (|A| - 2^d) + 3^d.$$ -/
theorem thm_Cd_main {m d : ℕ} {A : Finset (Fin m → ℝ)}
    (hd : 1 ≤ d) (hdim : expFreimanDim A = d) :
    expFreimanConst d * ((A.card : ℝ) - 2 ^ d) + 3 ^ d ≤ ((A + A).card : ℝ) :=
  thm_Cd_main_space hd hdim

private theorem two_pow_mul_two_pow_lt_three_pow_even :
    ∀ m : ℕ, 6 ≤ m → (2 : ℝ) ^ (2 * m) * ((2 : ℝ) ^ (m + 1) - 1) < (3 : ℝ) ^ (2 * m) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : (2 : ℝ) ^ (2 * (m + 1)) * ((2 : ℝ) ^ (m + 1 + 1) - 1) <
        9 * ((2 : ℝ) ^ (2 * m) * ((2 : ℝ) ^ (m + 1) - 1)) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, pow_succ' (2 : ℝ) (m + 1)]
      norm_num
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * m) := by positivity
      have hm_ge : (128 : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
        calc (128 : ℝ) = (2 : ℝ) ^ 7 := by norm_num
          _ ≤ (2 : ℝ) ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      nlinarith
    have hrhs : (9 : ℝ) * (3 : ℝ) ^ (2 * m) = (3 : ℝ) ^ (2 * (m + 1)) := by
      rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; norm_num; ring
    linarith [mul_lt_mul_of_pos_left ih (by norm_num : (0 : ℝ) < 9)]

private theorem two_pow_mul_three_pow_lt_three_pow_odd :
    ∀ m : ℕ, 6 ≤ m → (2 : ℝ) ^ (2 * m + 1) * (3 * (2 : ℝ) ^ m - 3 / 2) <
      (3 : ℝ) ^ (2 * m + 1) := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : (2 : ℝ) ^ (2 * (m + 1) + 1) * (3 * (2 : ℝ) ^ (m + 1) - 3 / 2) <
        9 * ((2 : ℝ) ^ (2 * m + 1) * (3 * (2 : ℝ) ^ m - 3 / 2)) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add, pow_succ' (2 : ℝ) m]
      norm_num
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 * m + 1) := by positivity
      have hm_ge : (64 : ℝ) ≤ (2 : ℝ) ^ m := by
        calc (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
          _ ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hm
      nlinarith
    have hrhs : (9 : ℝ) * (3 : ℝ) ^ (2 * m + 1) = (3 : ℝ) ^ (2 * (m + 1) + 1) := by
      rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]; norm_num; ring
    linarith [mul_lt_mul_of_pos_left ih (by norm_num : (0 : ℝ) < 9)]

/-- For all $d \ge 12$, $2^d C_d < 3^d$, i.e., $C_d < (3/2)^d$ and the constant error term
$3^d - 2^d C_d$ in Theorem 1.1 is strictly positive. -/
theorem expFreimanConst_lt_three_halves_pow {d : ℕ} (hd : 12 ≤ d) :
    (2 : ℝ) ^ d * expFreimanConst d < (3 : ℝ) ^ d := by
  rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · rw [show m + m = 2 * m by omega, expFreimanConst_two_mul (by omega)]
    exact two_pow_mul_two_pow_lt_three_pow_even m (by omega)
  · rw [expFreimanConst_two_mul_add_one (by omega)]
    exact two_pow_mul_three_pow_lt_three_pow_odd m (by omega)

/-- For all $d \ge 12$, any finite set $A \subset E$ with exponential Freiman dimension $d$
satisfies $|A + A| > C_d |A|$. -/
theorem card_add_self_gt_const_mul_card
    {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    {A : Finset E} {d : ℕ} (hd : 12 ≤ d) (hdim : expFreimanDim A = d) :
    expFreimanConst d * (A.card : ℝ) < ((A + A).card : ℝ) := by
  have hmain := thm_Cd_main_space (by omega) hdim
  have herr := expFreimanConst_lt_three_halves_pow hd
  linarith

end Papers.arxiv_2512_14403
