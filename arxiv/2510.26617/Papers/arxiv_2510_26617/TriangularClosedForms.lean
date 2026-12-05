module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marija Bliznac Trebješanin, "On
   Diophantine triples containing a triangular number", arXiv:2510.26617 (v1),
   https://arxiv.org/abs/2510.26617v1, DOI: https://doi.org/10.1515/ms-2025-1077. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2510_26617.TriangularRecurrences

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Radical Closed Forms for the Parameter Sequences of $D(m^2)$-Triples

This module formalizes the real radical closed forms for the recursive parameter sequences $s_k$
(`Papers.arxiv_2510_26617.triParamS`), $N_k$ (`Papers.arxiv_2510_26617.triIndexN`), and $t_k$
(`Papers.arxiv_2510_26617.triParamT`) from Section 2 (`lines 98–111`) of Marija Bliznac
Trebješanin, *On Diophantine triples containing a triangular number* (`arXiv:2510.26617` v1),
together with formal disproofs of the unrestricted $k = 0$ formula for $N_k$ on line 108 and the
sharp repaired formula for $k \ge 1$.

## Main declarations

- **Characteristic roots and coefficients**: `Papers.arxiv_2510_26617.triAlpha`,
  `Papers.arxiv_2510_26617.triAlpha_def`, `Papers.arxiv_2510_26617.triBeta`,
  `Papers.arxiv_2510_26617.triBeta_def`, `Papers.arxiv_2510_26617.triLambdaOne`,
  `Papers.arxiv_2510_26617.triLambdaOne_def`, `Papers.arxiv_2510_26617.triLambdaTwo`,
  `Papers.arxiv_2510_26617.triLambdaTwo_def`,
  `Papers.arxiv_2510_26617.triLambdaOne_add_triLambdaTwo`.
- **Algebraic identities for $\alpha$ and $\beta$**:
  `Papers.arxiv_2510_26617.sq_sqrt_mul_add_one`, `Papers.arxiv_2510_26617.triAlpha_pos`,
  `Papers.arxiv_2510_26617.sqrt_mul_add_one_pos`,
  `Papers.arxiv_2510_26617.triAlpha_sq_sub_one_eq`,
  `Papers.arxiv_2510_26617.eight_mul_triAlpha_div_sq_sub_one`,
  `Papers.arxiv_2510_26617.triAlpha_eq_sq_sqrt_add`,
  `Papers.arxiv_2510_26617.triBeta_eq_sq_sqrt_sub`,
  `Papers.arxiv_2510_26617.triAlpha_mul_triBeta`,
  `Papers.arxiv_2510_26617.triBeta_eq_inv_triAlpha`,
  `Papers.arxiv_2510_26617.triBeta_div_sq_sub_one`.
- **Closed forms for $s_k$, $N_k$, and $t_k$, and $k = 0$ counterexamples**:
  `Papers.arxiv_2510_26617.coe_triParamS_eq_real`,
  `Papers.arxiv_2510_26617.coe_triParamS_eq_real_of_pos`,
  `Papers.arxiv_2510_26617.coe_triIndexN_zero_ne_real_rhs`,
  `Papers.arxiv_2510_26617.not_forall_coe_triIndexN_eq_real`,
  `Papers.arxiv_2510_26617.coe_triIndexN_eq_real`,
  `Papers.arxiv_2510_26617.coe_triParamT_eq_real`.

## Source correspondence

* `arxiv_sub.tex` (Section 2, lines 98–111):
  * Characteristic roots $\alpha, \beta$ and coefficients $\lambda_1, \lambda_2$ with initial
    sum $s_{-1} = \lambda_1 + \lambda_2 = m$ (`lines 98–104`):
    `Papers.arxiv_2510_26617.triAlpha`, `Papers.arxiv_2510_26617.triBeta`,
    `Papers.arxiv_2510_26617.triLambdaOne`, `Papers.arxiv_2510_26617.triLambdaTwo`,
    `Papers.arxiv_2510_26617.triLambdaOne_add_triLambdaTwo`.
  * Radical closed form $s_k = \lambda_1 \alpha^{k+1} + \lambda_2 \beta^{k+1}$ (`line 99`):
    `Papers.arxiv_2510_26617.coe_triParamS_eq_real`,
    `Papers.arxiv_2510_26617.coe_triParamS_eq_real_of_pos`.
  * Radical square and reciprocal identities for $\alpha$ and $\beta$ (`line 105`):
    `Papers.arxiv_2510_26617.triAlpha_eq_sq_sqrt_add`,
    `Papers.arxiv_2510_26617.triBeta_eq_sq_sqrt_sub`,
    `Papers.arxiv_2510_26617.triAlpha_mul_triBeta`,
    `Papers.arxiv_2510_26617.triBeta_eq_inv_triAlpha`,
    `Papers.arxiv_2510_26617.triBeta_div_sq_sub_one`.
  * Radical closed form for $N_k$ (`line 108`) and $k = 0$ restriction note:
    `Papers.arxiv_2510_26617.coe_triIndexN_zero_ne_real_rhs`,
    `Papers.arxiv_2510_26617.not_forall_coe_triIndexN_eq_real`,
    `Papers.arxiv_2510_26617.coe_triIndexN_eq_real`.
  * Radical closed form for $t_k$ (`line 110`):
    `Papers.arxiv_2510_26617.coe_triParamT_eq_real`.

## Formalization notes

- **Section 2, line 108 (`arxiv_sub.tex`)**: The displayed closed
  form $N_k = \frac{8\alpha}{\alpha^2 - 1}(\lambda_1 \alpha^k - \lambda_2 \beta^k) - \frac{1}{2}$
  omits repeating the $k \ge 1$ restriction from line 99 (with $n > 0$ so $\alpha^2 - 1 \ne 0$).
  At $k = 0$, since $\lambda_1 - \lambda_2 = \frac{1}{4}\sqrt{n(n + 1)}$ and
  $\frac{8\alpha}{\alpha^2 - 1} = \frac{2}{\sqrt{n(n + 1)}}$, the right-hand side evaluates to
  $0$, whereas $N_0 = n > 0$. We prove both the concrete $k = 0$ refutation
  `Papers.arxiv_2510_26617.coe_triIndexN_zero_ne_real_rhs` for every $n > 0$ and the universal
  negation `Papers.arxiv_2510_26617.not_forall_coe_triIndexN_eq_real`, alongside the sharp
  repaired closed form `Papers.arxiv_2510_26617.coe_triIndexN_eq_real` for $0 < n$ and $1 \le k$.
-/

public section

namespace Papers.arxiv_2510_26617

/-! ### Characteristic roots and coefficients -/

/-- Characteristic root $\alpha = 2n + 1 + 2\sqrt{n(n + 1)}$. -/
noncomputable def triAlpha (n : ℕ) : ℝ :=
  2 * (n : ℝ) + 1 + 2 * Real.sqrt ((n : ℝ) * ((n : ℝ) + 1))

/-- Defining formula for `Papers.arxiv_2510_26617.triAlpha`. -/
theorem triAlpha_def (n : ℕ) :
    triAlpha n = 2 * (n : ℝ) + 1 + 2 * Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := by
  rw [triAlpha]

/-- Conjugate characteristic root $\beta = 2n + 1 - 2\sqrt{n(n + 1)}$. -/
noncomputable def triBeta (n : ℕ) : ℝ :=
  2 * (n : ℝ) + 1 - 2 * Real.sqrt ((n : ℝ) * ((n : ℝ) + 1))

/-- Defining formula for `Papers.arxiv_2510_26617.triBeta`. -/
theorem triBeta_def (n : ℕ) :
    triBeta n = 2 * (n : ℝ) + 1 - 2 * Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := by
  rw [triBeta]

/-- Coefficient $\lambda_1 = \frac{m}{2} + \frac{1}{8}\sqrt{n(n + 1)}$ in the closed form of
$s_k$. -/
noncomputable def triLambdaOne (m n : ℕ) : ℝ :=
  (m : ℝ) / 2 + (1 / 8) * Real.sqrt ((n : ℝ) * ((n : ℝ) + 1))

/-- Defining formula for `Papers.arxiv_2510_26617.triLambdaOne`. -/
theorem triLambdaOne_def (m n : ℕ) :
    triLambdaOne m n = (m : ℝ) / 2 + (1 / 8) * Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := by
  rw [triLambdaOne]

/-- Conjugate coefficient $\lambda_2 = \frac{m}{2} - \frac{1}{8}\sqrt{n(n + 1)}$ in the closed
form of $s_k$. -/
noncomputable def triLambdaTwo (m n : ℕ) : ℝ :=
  (m : ℝ) / 2 - (1 / 8) * Real.sqrt ((n : ℝ) * ((n : ℝ) + 1))

/-- Defining formula for `Papers.arxiv_2510_26617.triLambdaTwo`. -/
theorem triLambdaTwo_def (m n : ℕ) :
    triLambdaTwo m n = (m : ℝ) / 2 - (1 / 8) * Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := by
  rw [triLambdaTwo]

/-- Initial-condition sum identity $\lambda_1 + \lambda_2 = m$ for all $m, n \in \mathbb{N}$. -/
theorem triLambdaOne_add_triLambdaTwo (m n : ℕ) :
    triLambdaOne m n + triLambdaTwo m n = (m : ℝ) := by
  rw [triLambdaOne_def, triLambdaTwo_def]
  ring

/-! ### Algebraic and radical identities for $\alpha$ and $\beta$ -/

/-- Squaring identity $(\sqrt{n(n + 1)})^2 = n(n + 1)$ over $\mathbb{R}$. -/
theorem sq_sqrt_mul_add_one (n : ℕ) :
    Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) ^ 2 = (n : ℝ) * ((n : ℝ) + 1) :=
  Real.sq_sqrt (by positivity)

private lemma one_le_triAlpha (n : ℕ) : 1 ≤ triAlpha n := by
  rw [triAlpha_def]
  linarith [Nat.cast_nonneg (α := ℝ) n, Real.sqrt_nonneg ((n : ℝ) * ((n : ℝ) + 1))]

/-- Positivity $\alpha > 0$ for all $n \in \mathbb{N}$. -/
theorem triAlpha_pos (n : ℕ) : 0 < triAlpha n :=
  lt_of_lt_of_le zero_lt_one (one_le_triAlpha n)

private lemma one_lt_triAlpha {n : ℕ} (hn : 0 < n) : 1 < triAlpha n := by
  rw [triAlpha_def]
  have h1 : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  linarith [Real.sqrt_nonneg ((n : ℝ) * ((n : ℝ) + 1))]

/-- Positivity $\sqrt{n(n + 1)} > 0$ for $0 < n$. -/
theorem sqrt_mul_add_one_pos {n : ℕ} (hn : 0 < n) :
    0 < Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := by
  apply Real.sqrt_pos.mpr
  have hn' : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  positivity

/-- Square identity $\alpha = (\sqrt{n + 1} + \sqrt{n})^2$. -/
theorem triAlpha_eq_sq_sqrt_add (n : ℕ) :
    triAlpha n = (Real.sqrt ((n : ℝ) + 1) + Real.sqrt (n : ℝ)) ^ 2 := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  calc triAlpha n
    _ = ((n : ℝ) + 1) + (n : ℝ) + 2 * Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := by
      rw [triAlpha_def]; ring
    _ = Real.sqrt ((n : ℝ) + 1) ^ 2 + Real.sqrt (n : ℝ) ^ 2 +
          2 * (Real.sqrt ((n : ℝ) + 1) * Real.sqrt (n : ℝ)) := by
      rw [Real.sq_sqrt hn1, Real.sq_sqrt hn0, ← Real.sqrt_mul hn1, mul_comm ((n : ℝ) + 1)]
    _ = (Real.sqrt ((n : ℝ) + 1) + Real.sqrt (n : ℝ)) ^ 2 := by ring

/-- Square identity $\beta = (\sqrt{n + 1} - \sqrt{n})^2$. -/
theorem triBeta_eq_sq_sqrt_sub (n : ℕ) :
    triBeta n = (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ)) ^ 2 := by
  have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hn1 : (0 : ℝ) ≤ (n : ℝ) + 1 := by positivity
  calc triBeta n
    _ = ((n : ℝ) + 1) + (n : ℝ) - 2 * Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := by
      rw [triBeta_def]; ring
    _ = Real.sqrt ((n : ℝ) + 1) ^ 2 + Real.sqrt (n : ℝ) ^ 2 -
          2 * (Real.sqrt ((n : ℝ) + 1) * Real.sqrt (n : ℝ)) := by
      rw [Real.sq_sqrt hn1, Real.sq_sqrt hn0, ← Real.sqrt_mul hn1, mul_comm ((n : ℝ) + 1)]
    _ = (Real.sqrt ((n : ℝ) + 1) - Real.sqrt (n : ℝ)) ^ 2 := by ring

/-- Reciprocal product identity $\alpha \beta = 1$. -/
theorem triAlpha_mul_triBeta (n : ℕ) : triAlpha n * triBeta n = 1 := by
  rw [triAlpha_def, triBeta_def]
  let s := Real.sqrt ((n : ℝ) * ((n : ℝ) + 1))
  calc (2 * (n : ℝ) + 1 + 2 * s) * (2 * (n : ℝ) + 1 - 2 * s)
    _ = (2 * (n : ℝ) + 1) ^ 2 - 4 * s ^ 2 := by ring
    _ = 1 := by rw [sq_sqrt_mul_add_one n]; ring

/-- Inverse relation $\beta = \alpha^{-1}$. -/
theorem triBeta_eq_inv_triAlpha (n : ℕ) : triBeta n = (triAlpha n)⁻¹ := by
  have ha : triAlpha n ≠ 0 := (triAlpha_pos n).ne'
  have h := triAlpha_mul_triBeta n
  field_simp at h ⊢
  linarith

/-- Factorization $\alpha^2 - 1 = 4 \sqrt{n(n + 1)} \, \alpha$. -/
theorem triAlpha_sq_sub_one_eq (n : ℕ) :
    triAlpha n ^ 2 - 1 = 4 * Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) * triAlpha n := by
  rw [triAlpha_def]
  let s := Real.sqrt ((n : ℝ) * ((n : ℝ) + 1))
  calc (2 * (n : ℝ) + 1 + 2 * s) ^ 2 - 1
    _ = 4 * ((n : ℝ) * ((n : ℝ) + 1)) + 4 * s ^ 2 + 4 * (2 * (n : ℝ) + 1) * s := by ring
    _ = 4 * s * (2 * (n : ℝ) + 1 + 2 * s) := by rw [← sq_sqrt_mul_add_one n]; ring

private lemma triBeta_sq_sub_one_eq (n : ℕ) :
    triBeta n ^ 2 - 1 = -(4 * Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) * triBeta n) := by
  rw [triBeta_def]
  let s := Real.sqrt ((n : ℝ) * ((n : ℝ) + 1))
  calc (2 * (n : ℝ) + 1 - 2 * s) ^ 2 - 1
    _ = 4 * ((n : ℝ) * ((n : ℝ) + 1)) + 4 * s ^ 2 - 4 * (2 * (n : ℝ) + 1) * s := by ring
    _ = -(4 * s * (2 * (n : ℝ) + 1 - 2 * s)) := by rw [← sq_sqrt_mul_add_one n]; ring

private lemma triAlpha_sq_sub_one_pos {n : ℕ} (hn : 0 < n) : 0 < triAlpha n ^ 2 - 1 := by
  have ha := one_lt_triAlpha hn
  nlinarith

/-- Simplification $\frac{8\alpha}{\alpha^2 - 1} = \frac{2}{\sqrt{n(n + 1)}}$ for $0 < n$. -/
theorem eight_mul_triAlpha_div_sq_sub_one {n : ℕ} (hn : 0 < n) :
    8 * triAlpha n / (triAlpha n ^ 2 - 1) =
      2 / Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) := by
  have ha : triAlpha n ≠ 0 := (triAlpha_pos n).ne'
  have hs : Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) ≠ 0 := (sqrt_mul_add_one_pos hn).ne'
  rw [triAlpha_sq_sub_one_eq]
  field_simp
  ring

/-- Antisymmetry identity $\frac{\beta}{\beta^2 - 1} = -\frac{\alpha}{\alpha^2 - 1}$ for
$0 < n$. -/
theorem triBeta_div_sq_sub_one {n : ℕ} (hn : 0 < n) :
    triBeta n / (triBeta n ^ 2 - 1) = -(triAlpha n / (triAlpha n ^ 2 - 1)) := by
  have ha : triAlpha n ≠ 0 := (triAlpha_pos n).ne'
  have hb : triBeta n ≠ 0 := by
    intro h0
    have hmul := triAlpha_mul_triBeta n
    rw [h0, mul_zero] at hmul
    norm_num at hmul
  have hs : Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) ≠ 0 := (sqrt_mul_add_one_pos hn).ne'
  rw [triAlpha_sq_sub_one_eq, triBeta_sq_sub_one_eq]
  field_simp

/-! ### Explicit radical closed forms for $s_k$, $N_k$, and $t_k$ -/

/-- Explicit radical closed form $s_k = \lambda_1 \alpha^{k+1} + \lambda_2 \beta^{k+1}$ for all
$m, n, k \in \mathbb{N}$. -/
theorem coe_triParamS_eq_real (m n : ℕ) :
    ∀ k : ℕ, (triParamS m n k : ℝ) =
      triLambdaOne m n * triAlpha n ^ (k + 1) + triLambdaTwo m n * triBeta n ^ (k + 1)
  | 0 => by
    simp only [triParamS_zero, zero_add, pow_one, Int.cast_natCast]
    have hr1 : 2 * (triParamR1 m n : ℝ) =
        (n : ℝ) ^ 2 + (4 * (m : ℝ) + 1) * (n : ℝ) + 2 * (m : ℝ) := by
      exact_mod_cast two_mul_triParamR1 m n
    rw [triLambdaOne_def, triLambdaTwo_def, triAlpha_def, triBeta_def]
    let s := Real.sqrt ((n : ℝ) * ((n : ℝ) + 1))
    have hsq : s ^ 2 = (n : ℝ) * ((n : ℝ) + 1) := sq_sqrt_mul_add_one n
    linarith [show ((m : ℝ) / 2 + 1 / 8 * s) * (2 * (n : ℝ) + 1 + 2 * s) +
        ((m : ℝ) / 2 - 1 / 8 * s) * (2 * (n : ℝ) + 1 - 2 * s) =
        (m : ℝ) * (2 * (n : ℝ) + 1) + 1 / 2 * s ^ 2 by ring]
  | 1 => by
    have h0 := coe_triParamS_eq_real m n 0
    simp only [triParamS_zero, zero_add, pow_one, Int.cast_natCast] at h0
    simp only [triParamS_one, Int.cast_sub, Int.cast_mul, Int.cast_ofNat, Int.cast_add,
      Int.cast_one, Int.cast_natCast]
    have hsum : triAlpha n + triBeta n = 2 * (2 * (n : ℝ) + 1) := by
      rw [triAlpha_def, triBeta_def]; ring
    calc 2 * (triParamR1 m n : ℝ) * (2 * (n : ℝ) + 1) - (m : ℝ)
      _ = (triLambdaOne m n * triAlpha n + triLambdaTwo m n * triBeta n) *
            (triAlpha n + triBeta n) - (triLambdaOne m n + triLambdaTwo m n) := by
        rw [← h0, hsum, triLambdaOne_add_triLambdaTwo]; ring
      _ = triLambdaOne m n * triAlpha n ^ 2 + triLambdaTwo m n * triBeta n ^ 2 +
            (triLambdaOne m n + triLambdaTwo m n) * (triAlpha n * triBeta n - 1) := by ring
      _ = triLambdaOne m n * triAlpha n ^ 2 + triLambdaTwo m n * triBeta n ^ 2 := by
        rw [triAlpha_mul_triBeta]; ring
  | k + 2 => by
    have ih1 := coe_triParamS_eq_real m n (k + 1)
    have ih0 := coe_triParamS_eq_real m n k
    rw [triParamS_succ_succ]
    push_cast
    have hsum : 2 * (2 * (n : ℝ) + 1) = triAlpha n + triBeta n := by
      rw [triAlpha_def, triBeta_def]; ring
    calc 2 * (triParamS m n (k + 1) : ℝ) * (2 * (n : ℝ) + 1) - (triParamS m n k : ℝ)
      _ = (triParamS m n (k + 1) : ℝ) * (triAlpha n + triBeta n) - (triParamS m n k : ℝ) := by
        linarith [congrArg ((triParamS m n (k + 1) : ℝ) * ·) hsum]
      _ = triLambdaOne m n * triAlpha n ^ (k + 3) + triLambdaTwo m n * triBeta n ^ (k + 3) +
            (triLambdaOne m n * triAlpha n ^ (k + 1) +
              triLambdaTwo m n * triBeta n ^ (k + 1)) * (triAlpha n * triBeta n - 1) := by
        rw [ih1, ih0]; ring
      _ = triLambdaOne m n * triAlpha n ^ (k + 3) + triLambdaTwo m n * triBeta n ^ (k + 3) := by
        rw [triAlpha_mul_triBeta]; ring

/-- Explicit radical closed form $s_k = \lambda_1 \alpha^{k+1} + \lambda_2 \beta^{k+1}$ for all
$m, n \in \mathbb{N}$ and $k \ge 1$. -/
theorem coe_triParamS_eq_real_of_pos {m n k : ℕ} (hk : 1 ≤ k) :
    (triParamS m n k : ℝ) =
      triLambdaOne m n * triAlpha n ^ (k + 1) + triLambdaTwo m n * triBeta n ^ (k + 1) := by
  cases k with
  | zero => omega
  | succ j => exact coe_triParamS_eq_real m n (j + 1)

private lemma triIndexN_real_rhs_zero (m : ℕ) {n : ℕ} (hn : 0 < n) :
    8 * triAlpha n / (triAlpha n ^ 2 - 1) *
      (triLambdaOne m n * triAlpha n ^ 0 - triLambdaTwo m n * triBeta n ^ 0) - 1 / 2 = 0 := by
  have hs : Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) ≠ 0 := (sqrt_mul_add_one_pos hn).ne'
  rw [eight_mul_triAlpha_div_sq_sub_one hn, pow_zero, triLambdaOne_def, triLambdaTwo_def]
  field_simp [hs]
  ring

/-- For every $m \in \mathbb{N}$ and $n > 0$, at $k = 0$ we have $N_0 = n \ne 0$, whereas the
radical expression $\frac{8\alpha}{\alpha^2 - 1}(\lambda_1 \alpha^0 - \lambda_2 \beta^0) -
\frac{1}{2}$ evaluates to $0$. -/
theorem coe_triIndexN_zero_ne_real_rhs {m n : ℕ} (hn : 0 < n) :
    (triIndexN m n 0 : ℝ) ≠
      8 * triAlpha n / (triAlpha n ^ 2 - 1) *
        (triLambdaOne m n * triAlpha n ^ 0 - triLambdaTwo m n * triBeta n ^ 0) - 1 / 2 := by
  rw [triIndexN_zero, triIndexN_real_rhs_zero m hn]
  exact Nat.cast_ne_zero.mpr hn.ne'

/-- It is not true that for all positive integers $m$ and $n$ and all $k \in \mathbb{N}$,
$N_k = \frac{8\alpha}{\alpha^2 - 1}(\lambda_1 \alpha^k - \lambda_2 \beta^k) - \frac{1}{2}$. -/
theorem not_forall_coe_triIndexN_eq_real :
    ¬ ∀ m n k : ℕ, 0 < m → 0 < n →
      (triIndexN m n k : ℝ) =
        8 * triAlpha n / (triAlpha n ^ 2 - 1) *
          (triLambdaOne m n * triAlpha n ^ k - triLambdaTwo m n * triBeta n ^ k) - 1 / 2 :=
  fun h ↦ coe_triIndexN_zero_ne_real_rhs Nat.one_pos (h 1 1 0 Nat.one_pos Nat.one_pos)

private lemma triIndexN_real_rhs_step {m n : ℕ} (hn : 0 < n) (k : ℕ) :
    (8 * triAlpha n / (triAlpha n ^ 2 - 1) *
        (triLambdaOne m n * triAlpha n ^ (k + 2) - triLambdaTwo m n * triBeta n ^ (k + 2)) -
      1 / 2) -
    (8 * triAlpha n / (triAlpha n ^ 2 - 1) *
        (triLambdaOne m n * triAlpha n ^ k - triLambdaTwo m n * triBeta n ^ k) - 1 / 2) =
      8 * (triParamS m n k : ℝ) := by
  have hs : Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) ≠ 0 := (sqrt_mul_add_one_pos hn).ne'
  rw [eight_mul_triAlpha_div_sq_sub_one hn, coe_triParamS_eq_real m n k]
  have hdiff :
      (triLambdaOne m n * triAlpha n ^ (k + 2) - triLambdaTwo m n * triBeta n ^ (k + 2)) -
        (triLambdaOne m n * triAlpha n ^ k - triLambdaTwo m n * triBeta n ^ k) =
      4 * Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) *
        (triLambdaOne m n * triAlpha n ^ (k + 1) + triLambdaTwo m n * triBeta n ^ (k + 1)) := by
    calc (triLambdaOne m n * triAlpha n ^ (k + 2) - triLambdaTwo m n * triBeta n ^ (k + 2)) -
          (triLambdaOne m n * triAlpha n ^ k - triLambdaTwo m n * triBeta n ^ k)
      _ = triLambdaOne m n * triAlpha n ^ k * (triAlpha n ^ 2 - 1) -
            triLambdaTwo m n * triBeta n ^ k * (triBeta n ^ 2 - 1) := by ring
      _ = 4 * Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) *
            (triLambdaOne m n * triAlpha n ^ (k + 1) +
              triLambdaTwo m n * triBeta n ^ (k + 1)) := by
        rw [triAlpha_sq_sub_one_eq, triBeta_sq_sub_one_eq]; ring
  field_simp [hs]
  linarith [congrArg (2 * ·) hdiff]

private lemma coe_triIndexN_succ_eq_real (m : ℕ) {n : ℕ} (hn : 0 < n) :
    ∀ j : ℕ, (triIndexN m n (j + 1) : ℝ) =
      8 * triAlpha n / (triAlpha n ^ 2 - 1) *
        (triLambdaOne m n * triAlpha n ^ (j + 1) - triLambdaTwo m n * triBeta n ^ (j + 1)) -
        1 / 2
  | 0 => by
    simp only [zero_add, triIndexN_one, pow_one]
    have hs : Real.sqrt ((n : ℝ) * ((n : ℝ) + 1)) ≠ 0 := (sqrt_mul_add_one_pos hn).ne'
    rw [eight_mul_triAlpha_div_sq_sub_one hn, triLambdaOne_def, triLambdaTwo_def,
      triAlpha_def, triBeta_def]
    push_cast
    field_simp [hs]
    ring
  | 1 => by
    have hstep := triIndexN_real_rhs_step (m := m) hn 0
    rw [triIndexN_real_rhs_zero m hn, sub_zero] at hstep
    change (triIndexN m n 2 : ℝ) = _
    rw [hstep, triIndexN_two, triParamS_zero]
    push_cast
    ring
  | j + 2 => by
    have ih := coe_triIndexN_succ_eq_real m hn j
    have hstep := triIndexN_real_rhs_step (m := m) hn (j + 1)
    have hrec : (triIndexN m n (j + 3) : ℝ) =
        8 * (triParamS m n (j + 1) : ℝ) + (triIndexN m n (j + 1) : ℝ) := by
      exact_mod_cast coe_triIndexN_add_two (m := m) (n := n) (k := j + 1) (by omega)
    linarith

/-- Explicit radical closed form
$N_k = \frac{8\alpha}{\alpha^2 - 1}(\lambda_1 \alpha^k - \lambda_2 \beta^k) - \frac{1}{2}$ for
$0 < n$ and $1 \le k$. -/
theorem coe_triIndexN_eq_real {m n k : ℕ} (hn : 0 < n) (hk : 1 ≤ k) :
    (triIndexN m n k : ℝ) =
      8 * triAlpha n / (triAlpha n ^ 2 - 1) *
        (triLambdaOne m n * triAlpha n ^ k - triLambdaTwo m n * triBeta n ^ k) - 1 / 2 := by
  cases k with
  | zero => omega
  | succ j => exact coe_triIndexN_succ_eq_real m hn j

/-- Explicit radical closed form
$t_k = \frac{32\alpha^3 \lambda_1^2}{(\alpha^2 - 1)^2} \alpha^{2k} +
\frac{32\alpha \lambda_2^2}{(\alpha^2 - 1)^2} \beta^{2k} -
\frac{32\alpha}{(\alpha^2 - 1)^2}(\alpha^2 \lambda_1^2 + \lambda_2^2) + m$ for $0 < n$ and all
$k \in \mathbb{N}$. -/
theorem coe_triParamT_eq_real {m n : ℕ} (hn : 0 < n) (k : ℕ) :
    (triParamT m n k : ℝ) =
      32 * triAlpha n ^ 3 * triLambdaOne m n ^ 2 / (triAlpha n ^ 2 - 1) ^ 2 *
          triAlpha n ^ (2 * k) +
        32 * triAlpha n * triLambdaTwo m n ^ 2 / (triAlpha n ^ 2 - 1) ^ 2 *
          triBeta n ^ (2 * k) -
        32 * triAlpha n / (triAlpha n ^ 2 - 1) ^ 2 *
          (triAlpha n ^ 2 * triLambdaOne m n ^ 2 + triLambdaTwo m n ^ 2) + (m : ℝ) := by
  have hd : triAlpha n ^ 2 - 1 ≠ 0 := (triAlpha_sq_sub_one_pos hn).ne'
  induction k with
  | zero =>
    simp only [triParamT_zero, mul_zero, pow_zero, mul_one, Int.cast_natCast]
    field_simp [hd]
    ring
  | succ k ih =>
    rw [triParamT_succ]
    push_cast
    rw [ih, coe_triParamS_eq_real m n k]
    have h2N : 2 * (triIndexN m n (k + 1) : ℝ) + 1 =
        16 * triAlpha n / (triAlpha n ^ 2 - 1) *
          (triLambdaOne m n * triAlpha n ^ (k + 1) - triLambdaTwo m n * triBeta n ^ (k + 1)) := by
      rw [coe_triIndexN_eq_real (m := m) hn (Nat.le_add_left 1 k)]; ring
    rw [h2N]
    have hpowA : triAlpha n ^ (2 * (k + 1)) = triAlpha n ^ (2 * k) * triAlpha n ^ 2 := by
      rw [← pow_add, mul_add, mul_one]
    have hpowB : triBeta n ^ (2 * (k + 1)) = triBeta n ^ (2 * k) * triBeta n ^ 2 := by
      rw [← pow_add, mul_add, mul_one]
    have hpowA1 : triAlpha n ^ (k + 1) = triAlpha n ^ k * triAlpha n := pow_succ _ _
    have hpowB1 : triBeta n ^ (k + 1) = triBeta n ^ k * triBeta n := pow_succ _ _
    have hpA2 : (triAlpha n ^ k) ^ 2 = triAlpha n ^ (2 * k) := by rw [← pow_mul, mul_comm]
    have hpB2 : (triBeta n ^ k) ^ 2 = triBeta n ^ (2 * k) := by rw [← pow_mul, mul_comm]
    have hb2 : (triAlpha n * triBeta n) ^ 2 = 1 := by rw [triAlpha_mul_triBeta, one_pow]
    rw [hpowA, hpowB, hpowA1, hpowB1]
    field_simp [hd]
    linear_combination -32 * triAlpha n * triLambdaTwo m n ^ 2 * triBeta n ^ (2 * k) * hb2 +
      32 * triAlpha n ^ 3 * (triAlpha n ^ 2 - 1) * triLambdaOne m n ^ 2 * hpA2 -
      32 * triAlpha n * (triAlpha n ^ 2 - 1) * triLambdaTwo m n ^ 2 * triBeta n ^ 2 * hpB2

end Papers.arxiv_2510_26617
