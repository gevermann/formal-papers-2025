module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kristóf Huszár, Clément Maria, "On Sparse
   Representations of 3-Manifolds", arXiv:2512.05779 (v2), https://arxiv.org/abs/2512.05779,
   DOI: https://doi.org/10.4230/LIPIcs.SoCG.2026.58. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Iterated Radicals, Convergence Speed, and Coupled Linear Recurrences for Retriangulation

This module formalizes Appendix C.1 (`app-retriangulate.tex`, §C.1) and
the discrete floor-radical threshold and polylogarithmic growth bounds of Section 4
(`retriangulate.tex`) of Kristóf Huszár and Clément Maria, *On Sparse Representations of
3-Manifolds* (`arXiv:2512.05779v2`):

1. **Iterated radicals and fixed-point convergence (`\label{lem:comp1}`, Lemma 21)**:
   for $c > 0$ and $L = c + \frac{1}{2} + \sqrt{c + \frac{1}{4}}$, we define
   $a_{n+1} = \sqrt{a_n} + c$ (`iteratedRadicalSeq c a₀`) and prove $\sqrt{L} + c = L$
   (`sqrt_iteratedRadicalLimit_add_eq`), strict decrease (`strictAnti_iteratedRadicalSeq`),
   convergence to $L$ (`tendsto_iteratedRadicalSeq`), $0 \le a_n \le a_0^{1 / 2^n} + L$
   (`iteratedRadicalSeq_nonneg_and_le`), the discrepancy counterexample
   `not_iteratedRadicalLimit_four_lt : ¬ iteratedRadicalLimit 4 < 6.32`, and the sharp bounds
   `iteratedRadicalLimit_four_lt : iteratedRadicalLimit 4 < 6.57` and
   `iteratedRadicalLimit_four_add_two_lt_nine : iteratedRadicalLimit 4 + 2 < 9`.
2. **Double-logarithmic rate of convergence (`\label{lem:limit}`, Lemma 22)**:
   for $n \ge \log_2 \log_2 a_0$ (with $a_0 > L$), $|a_n - L| \le 2$
   (`abs_iteratedRadicalSeq_sub_limit_le_two`), so for $c = 4$ we have $a_n < 9$.
3. **Coupled tetrahedron-vertex recurrence (`\label{lem:doublesequence}`, Lemma 23)**:
   for $x_{n+1} = (28 + 4\sqrt{6}) x_n + (16 + 4\sqrt{6}) y_n$ and
   $y_{n+1} = (6 + \sqrt{6})(x_n + y_n)$ (`retriTetSeq`, `retriVertSeq`), we prove
   `not_exists_retriTetSeq_le_paperLambda` for $\lambda = 30 + 4\sqrt{6}$,
   `retriDominantEigenvalue_charpoly` for $\lambda_{\max}$, `retriTetSeq_add_retriVertSeq_le`, the
   sharp eigenvector bound `retriTetSeq_add_retriVertSeq_le_two_mul_dominantEigenvalue_pow`
   ($x_n + y_n \le 2 \lambda_{\max}^n (x_0 + y_0)$), and $\log_2 36 < 5.17$,
   $\log_2 \lambda_{\max} < 5.48$, and $\log_2(34 + 5\sqrt{6}) < 5.54$.
4. **Discrete floor-radical threshold analysis (`numRetriSteps`, Theorem 5)**:
   for $d \mapsto \max\{\lfloor\sqrt{d}\rfloor + 4, 9\}$ (`discreteRadicalStep`) and
   $p(\Delta_0) = \lfloor \log_2 \log_2 \Delta_0 \rfloor$ for $\Delta_0 \ge 10$ (`numRetriSteps`),
   we prove `(discreteRadicalStep^[numRetriSteps Δ₀]) Δ₀ ≤ 9` for all $\Delta_0 \in \mathbb{N}$
   (`discreteRadicalStep_iterate_numRetriSteps_le_nine`) via `retriThreshold`, together with
   `thirty_six_pow_numRetriSteps_le`, `dominantEigenvalue_pow_numRetriSteps_le`, and
   `traceLambda_pow_numRetriSteps_le`.

## Main declarations

* `Papers.arxiv_2512_05779.iteratedRadicalLimit`, `Papers.arxiv_2512_05779.iteratedRadicalSeq`,
  `Papers.arxiv_2512_05779.strictAnti_iteratedRadicalSeq`,
  `Papers.arxiv_2512_05779.tendsto_iteratedRadicalSeq`,
  `Papers.arxiv_2512_05779.iteratedRadicalSeq_nonneg_and_le`: Lemma 21.
* `Papers.arxiv_2512_05779.rpow_half_pow_le_two_of_logb_logb_le`,
  `Papers.arxiv_2512_05779.abs_iteratedRadicalSeq_sub_limit_le_two`:
  Lemma 22.
* `Papers.arxiv_2512_05779.retriTetSeq`, `Papers.arxiv_2512_05779.retriVertSeq`,
  `Papers.arxiv_2512_05779.retriDominantEigenvalue`,
  `Papers.arxiv_2512_05779.not_exists_retriTetSeq_le_paperLambda`,
  `Papers.arxiv_2512_05779.retriTetSeq_add_retriVertSeq_le_two_mul_dominantEigenvalue_pow`,
  `Papers.arxiv_2512_05779.retriDominantEigenvalue_lt_two_rpow`:
  Lemma 23 and sharp exponent $5.48$.
* `Papers.arxiv_2512_05779.discreteRadicalStep`, `Papers.arxiv_2512_05779.numRetriSteps`,
  `Papers.arxiv_2512_05779.retriThreshold`,
  `Papers.arxiv_2512_05779.discreteRadicalStep_iterate_numRetriSteps_le_nine`,
  `Papers.arxiv_2512_05779.thirty_six_pow_numRetriSteps_le`,
  `Papers.arxiv_2512_05779.dominantEigenvalue_pow_numRetriSteps_le`:
  discrete floor-radical termination and polylogarithmic growth bounds for Theorem 5.

## Source correspondence

* `app-retriangulate.tex`, §C.1:
  - `\label{lem:comp1}` (lines 6–22): `iteratedRadicalLimit`, `iteratedRadicalSeq`,
    `strictAnti_iteratedRadicalSeq`, `tendsto_iteratedRadicalSeq`,
    `iteratedRadicalSeq_nonneg_and_le`, `not_iteratedRadicalLimit_four_lt`,
    `iteratedRadicalLimit_four_lt`.
  - `\label{lem:limit}` (lines 26–39): `rpow_half_pow_le_two_of_logb_logb_le`,
    `abs_iteratedRadicalSeq_sub_limit_le_two`.
  - `\label{lem:doublesequence}` (lines 41–63): `retriTetSeq`, `retriVertSeq`,
    `not_exists_retriTetSeq_le_paperLambda`, `retriDominantEigenvalue_charpoly`,
    `retriTetSeq_add_retriVertSeq_le_two_mul_dominantEigenvalue_pow`,
    `retriTetSeq_add_retriVertSeq_le`.
* `retriangulate.tex`, proof of `\label{thm:generalalgo}` (line 188):
  `discreteRadicalStep`, `numRetriSteps`, `retriThreshold`,
  `discreteRadicalStep_iterate_numRetriSteps_le_nine`,
  `thirty_six_lt_two_rpow_five_point_one_seven`, `retriDominantEigenvalue_lt_two_rpow`,
  `thirty_six_pow_numRetriSteps_le`, `dominantEigenvalue_pow_numRetriSteps_le`,
  `traceLambda_pow_numRetriSteps_le`.

## Formalization notes

* `app-retriangulate.tex`, Lemma 21 (`\label{lem:comp1}`, line 12): for $c = 4$, the text writes
  $L < 6.32$, whereas $L = \frac{9 + \sqrt{17}}{2} \approx 6.56155 > 6.56$
  (`not_iteratedRadicalLimit_four_lt`). Since $L + 2 < 8.57 < 9$
  (`iteratedRadicalLimit_four_add_two_lt_nine`), the bound $\lfloor a_p \rfloor \le 8 < 9$ in
  Theorem 5 remains unaffected.
* `app-retriangulate.tex`, Lemma 23 (`\label{lem:doublesequence}`, lines 41–63): the proof
  diagonalizes $\begin{pmatrix} 28+4\sqrt{6} & 16+4\sqrt{6} \\ 1 & 6+\sqrt{6} \end{pmatrix}$ in
  place of
  $A = \begin{pmatrix} 28+4\sqrt{6} & 16+4\sqrt{6} \\ 6+\sqrt{6} & 6+\sqrt{6} \end{pmatrix}$,
  obtaining $\lambda = 30 + 4\sqrt{6}$ instead of the true dominant eigenvalue
  $\lambda_{\max} = \frac{34 + 5\sqrt{6} + \sqrt{1018 + 292\sqrt{6}}}{2} \approx 43.940 < 2^{5.48}$
  (`not_exists_retriTetSeq_le_paperLambda`,
  `retriTetSeq_add_retriVertSeq_le_two_mul_dominantEigenvalue_pow`,
  `retriDominantEigenvalue_lt_two_rpow`).
-/

@[expose] public section

namespace Papers.arxiv_2512_05779

/-! ### 1. Lemma 21: Iterated Radicals and Fixed-Point Convergence -/

/-- The fixed-point limit $L(c) = c + \frac{1}{2} + \sqrt{c + \frac{1}{4}}$ of the iterated radical
recurrence $a_{n+1} = \sqrt{a_n} + c$ (`app-retriangulate.tex`, line 8). -/
noncomputable def iteratedRadicalLimit (c : ℝ) : ℝ :=
  c + 1 / 2 + Real.sqrt (c + 1 / 4)

/-- Definitional expansion of `iteratedRadicalLimit`. -/
lemma iteratedRadicalLimit_def (c : ℝ) :
    iteratedRadicalLimit c = c + 1 / 2 + Real.sqrt (c + 1 / 4) := rfl

private lemma half_le_sqrt_add_quarter {c : ℝ} (hc : 0 ≤ c) :
    (1 / 2 : ℝ) ≤ Real.sqrt (c + 1 / 4) := by
  rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by ring, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma half_lt_sqrt_add_quarter {c : ℝ} (hc : 0 < c) :
    (1 / 2 : ℝ) < Real.sqrt (c + 1 / 4) := by
  rw [show (1 / 2 : ℝ) = Real.sqrt (1 / 4) by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by ring, Real.sqrt_sq (by norm_num)]]
  exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)

/-- For $c \ge 0$, $c + 1 \le L(c)$. -/
theorem add_one_le_iteratedRadicalLimit {c : ℝ} (hc : 0 ≤ c) :
    c + 1 ≤ iteratedRadicalLimit c := by
  unfold iteratedRadicalLimit; linarith [half_le_sqrt_add_quarter hc]

/-- For $c > 0$, $c + 1 < L(c)$, and in particular $1 < L(c)$. -/
theorem one_lt_iteratedRadicalLimit {c : ℝ} (hc : 0 < c) :
    1 < iteratedRadicalLimit c := by
  unfold iteratedRadicalLimit; linarith [half_lt_sqrt_add_quarter hc]

/-- For $c \ge 0$, $L(c) > 0$ (`app-retriangulate.tex`, line 8). -/
theorem iteratedRadicalLimit_pos {c : ℝ} (hc : 0 ≤ c) :
    0 < iteratedRadicalLimit c := by
  linarith [add_one_le_iteratedRadicalLimit hc]

/-- The fixed-point identity $(L(c) - c)^2 = L(c)$ (`app-retriangulate.tex`, line 16). -/
theorem sq_iteratedRadicalLimit_sub (c : ℝ) (hc : -(1 / 4 : ℝ) ≤ c) :
    (iteratedRadicalLimit c - c) ^ 2 = iteratedRadicalLimit c := by
  unfold iteratedRadicalLimit
  linarith [Real.sq_sqrt (show 0 ≤ c + 1 / 4 by linarith),
    show (c + 1 / 2 + Real.sqrt (c + 1 / 4) - c) ^ 2 =
      1 / 4 + Real.sqrt (c + 1 / 4) + Real.sqrt (c + 1 / 4) ^ 2 by ring]

/-- For $c \ge 0$, $\sqrt{L(c)} = L(c) - c = \frac{1}{2} + \sqrt{c + \frac{1}{4}}$. -/
theorem sqrt_iteratedRadicalLimit_eq {c : ℝ} (hc : 0 ≤ c) :
    Real.sqrt (iteratedRadicalLimit c) = iteratedRadicalLimit c - c := by
  nth_rw 1 [← sq_iteratedRadicalLimit_sub c (by linarith)]
  exact Real.sqrt_sq (by linarith [add_one_le_iteratedRadicalLimit hc])

/-- **Fixed-point equation (`app-retriangulate.tex`, lines 16 and 20)**:
for $c \ge 0$, $\sqrt{L(c)} + c = L(c)$. -/
@[simp]
theorem sqrt_iteratedRadicalLimit_add_eq {c : ℝ} (hc : 0 ≤ c) :
    Real.sqrt (iteratedRadicalLimit c) + c = iteratedRadicalLimit c := by
  rw [sqrt_iteratedRadicalLimit_eq hc, sub_add_cancel]

/-- The iterated radical sequence $a_0, a_{n+1} = \sqrt{a_n} + c$
(`app-retriangulate.tex`, Lemma 21, line 8). -/
noncomputable def iteratedRadicalSeq (c a₀ : ℝ) : ℕ → ℝ
  | 0 => a₀
  | n + 1 => Real.sqrt (iteratedRadicalSeq c a₀ n) + c

@[simp]
lemma iteratedRadicalSeq_zero (c a₀ : ℝ) : iteratedRadicalSeq c a₀ 0 = a₀ := rfl

@[simp]
lemma iteratedRadicalSeq_succ (c a₀ : ℝ) (n : ℕ) :
    iteratedRadicalSeq c a₀ (n + 1) = Real.sqrt (iteratedRadicalSeq c a₀ n) + c := rfl

/-- If $c \ge 0$ and $a_0 > L(c)$, then $a_n > L(c)$ for all $n \in \mathbb{N}$. -/
theorem iteratedRadicalLimit_lt_iteratedRadicalSeq {c a₀ : ℝ} (hc : 0 ≤ c)
    (ha₀ : iteratedRadicalLimit c < a₀) (n : ℕ) :
    iteratedRadicalLimit c < iteratedRadicalSeq c a₀ n := by
  induction n with
  | zero => exact ha₀
  | succ n ih =>
    rw [iteratedRadicalSeq_succ, ← sqrt_iteratedRadicalLimit_add_eq hc]
    linarith [Real.sqrt_lt_sqrt (iteratedRadicalLimit_pos hc).le ih]

/-- If $c \ge 0$ and $a_0 \ge 0$, then $a_n \ge 0$ for all $n \in \mathbb{N}$. -/
theorem iteratedRadicalSeq_nonneg {c a₀ : ℝ} (hc : 0 ≤ c) (ha₀ : 0 ≤ a₀) (n : ℕ) :
    0 ≤ iteratedRadicalSeq c a₀ n := by
  induction n with
  | zero => exact ha₀
  | succ _ _ => exact add_nonneg (Real.sqrt_nonneg _) hc

private lemma sqrt_add_lt_self_of_iteratedRadicalLimit_lt {c x : ℝ} (hc : 0 ≤ c)
    (hx : iteratedRadicalLimit c < x) :
    Real.sqrt x + c < x := by
  have hLpos : 0 < iteratedRadicalLimit c := iteratedRadicalLimit_pos hc
  have hxpos : 0 ≤ x := (hLpos.trans hx).le
  have hsqrt_lt : Real.sqrt (iteratedRadicalLimit c) < Real.sqrt x :=
    Real.sqrt_lt_sqrt hLpos.le hx
  rw [sqrt_iteratedRadicalLimit_eq hc] at hsqrt_lt
  have hsub : iteratedRadicalLimit c - c - 1 / 2 = Real.sqrt (c + 1 / 4) := by
    unfold iteratedRadicalLimit; ring
  have hlt : Real.sqrt (c + 1 / 4) < Real.sqrt x - 1 / 2 := by linarith
  have hnonneg : 0 ≤ Real.sqrt (c + 1 / 4) := Real.sqrt_nonneg _
  have hsq_lt : Real.sqrt (c + 1 / 4) ^ 2 < (Real.sqrt x - 1 / 2) ^ 2 :=
    sq_lt_sq.mpr (by rw [abs_of_nonneg hnonneg, abs_of_pos (hnonneg.trans_lt hlt)]; exact hlt)
  rw [Real.sq_sqrt (by linarith)] at hsq_lt
  have hx_sq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hxpos
  linarith [show (Real.sqrt x - 1 / 2) ^ 2 = Real.sqrt x ^ 2 - Real.sqrt x + 1 / 4 by ring]

/-- For $c \ge 0$ and $a_0 > L(c)$, $a_{n+1} < a_n$ for every $n \in \mathbb{N}$. -/
theorem iteratedRadicalSeq_succ_lt {c a₀ : ℝ} (hc : 0 ≤ c)
    (ha₀ : iteratedRadicalLimit c < a₀) (n : ℕ) :
    iteratedRadicalSeq c a₀ (n + 1) < iteratedRadicalSeq c a₀ n :=
  sqrt_add_lt_self_of_iteratedRadicalLimit_lt hc
    (iteratedRadicalLimit_lt_iteratedRadicalSeq hc ha₀ n)

/-- **Strict monotonicity in Lemma 21 (`\label{lem:comp1}`, `app-retriangulate.tex` line 8)**:
for $c \ge 0$ and $a_0 > L(c)$, the sequence $(a_n)_{n \ge 0}$ is strictly decreasing. -/
theorem strictAnti_iteratedRadicalSeq {c a₀ : ℝ} (hc : 0 ≤ c)
    (ha₀ : iteratedRadicalLimit c < a₀) :
    StrictAnti (iteratedRadicalSeq c a₀) :=
  strictAnti_nat_of_succ_lt (iteratedRadicalSeq_succ_lt hc ha₀)

private lemma sqrt_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y))]
  apply Real.sqrt_le_sqrt
  have hmul : 0 ≤ 2 * (Real.sqrt x * Real.sqrt y) := by positivity
  linarith [Real.sq_sqrt hx, Real.sq_sqrt hy,
    show (Real.sqrt x + Real.sqrt y) ^ 2 =
      Real.sqrt x ^ 2 + Real.sqrt y ^ 2 + 2 * (Real.sqrt x * Real.sqrt y) by ring]

private lemma sqrt_rpow_half_pow {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (n : ℕ) :
    Real.sqrt (a₀ ^ ((1 / 2 : ℝ) ^ n)) = a₀ ^ ((1 / 2 : ℝ) ^ (n + 1)) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul ha₀, pow_succ]

/-- **Upper bound in Lemma 21 (`\label{lem:comp1}`, `app-retriangulate.tex` lines 10 and 16–21)**:
for $c \ge 0$, $a_0 \ge 0$, and every $n \in \mathbb{N}$,
$$0 \le a_n \le a_0^{1 / 2^n} + L(c).$$ -/
theorem iteratedRadicalSeq_nonneg_and_le {c a₀ : ℝ} (hc : 0 ≤ c) (ha₀ : 0 ≤ a₀) (n : ℕ) :
    0 ≤ iteratedRadicalSeq c a₀ n ∧
      iteratedRadicalSeq c a₀ n ≤ a₀ ^ ((1 / 2 : ℝ) ^ n) + iteratedRadicalLimit c := by
  refine ⟨iteratedRadicalSeq_nonneg hc ha₀ n, ?_⟩
  induction n with
  | zero =>
    simp only [iteratedRadicalSeq_zero, pow_zero, Real.rpow_one]
    linarith [iteratedRadicalLimit_pos hc]
  | succ n ih =>
    have hpow_nonneg : 0 ≤ a₀ ^ ((1 / 2 : ℝ) ^ n) := Real.rpow_nonneg ha₀ _
    have hL_nonneg : 0 ≤ iteratedRadicalLimit c := (iteratedRadicalLimit_pos hc).le
    calc
      iteratedRadicalSeq c a₀ (n + 1)
        = Real.sqrt (iteratedRadicalSeq c a₀ n) + c := rfl
      _ ≤ Real.sqrt (a₀ ^ ((1 / 2 : ℝ) ^ n) + iteratedRadicalLimit c) + c := by gcongr
      _ ≤ Real.sqrt (a₀ ^ ((1 / 2 : ℝ) ^ n)) + Real.sqrt (iteratedRadicalLimit c) + c := by
          linarith [sqrt_add_le hpow_nonneg hL_nonneg]
      _ = a₀ ^ ((1 / 2 : ℝ) ^ (n + 1)) + iteratedRadicalLimit c := by
          rw [sqrt_rpow_half_pow ha₀ n, add_assoc, sqrt_iteratedRadicalLimit_add_eq hc]

/-- Convenience projection for the upper bound $a_n \le a_0^{1 / 2^n} + L(c)$ of Lemma 21. -/
theorem iteratedRadicalSeq_le_rpow_add_limit {c a₀ : ℝ} (hc : 0 ≤ c) (ha₀ : 0 ≤ a₀) (n : ℕ) :
    iteratedRadicalSeq c a₀ n ≤ a₀ ^ ((1 / 2 : ℝ) ^ n) + iteratedRadicalLimit c :=
  (iteratedRadicalSeq_nonneg_and_le hc ha₀ n).2

/-- Contraction estimate for `iteratedRadicalSeq`: when $c \ge 0$ and $a_0 > L(c)$,
$0 \le a_n - L(c) \le (1 / 2)^n (a_0 - L(c))$. -/
theorem iteratedRadicalSeq_sub_limit_le {c a₀ : ℝ} (hc : 0 ≤ c)
    (ha₀ : iteratedRadicalLimit c < a₀) (n : ℕ) :
    iteratedRadicalSeq c a₀ n - iteratedRadicalLimit c ≤
      (1 / 2 : ℝ) ^ n * (a₀ - iteratedRadicalLimit c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hL : 1 ≤ iteratedRadicalLimit c := by linarith [add_one_le_iteratedRadicalLimit hc]
    have han := iteratedRadicalLimit_lt_iteratedRadicalSeq hc ha₀ n
    have hsqrtL : 1 ≤ Real.sqrt (iteratedRadicalLimit c) := by simpa using Real.sqrt_le_sqrt hL
    have hsqrt_an := Real.sqrt_lt_sqrt (by linarith) han
    have hdiff_eq : iteratedRadicalSeq c a₀ n - iteratedRadicalLimit c =
        (Real.sqrt (iteratedRadicalSeq c a₀ n) - Real.sqrt (iteratedRadicalLimit c)) *
          (Real.sqrt (iteratedRadicalSeq c a₀ n) + Real.sqrt (iteratedRadicalLimit c)) := by
      nlinarith [Real.sq_sqrt (show 0 ≤ iteratedRadicalSeq c a₀ n by linarith),
        Real.sq_sqrt (show 0 ≤ iteratedRadicalLimit c by linarith)]
    have hstep_le : iteratedRadicalSeq c a₀ (n + 1) - iteratedRadicalLimit c ≤
        (1 / 2 : ℝ) * (iteratedRadicalSeq c a₀ n - iteratedRadicalLimit c) := by
      nlinarith [iteratedRadicalSeq_succ c a₀ n, sqrt_iteratedRadicalLimit_add_eq hc]
    calc
      iteratedRadicalSeq c a₀ (n + 1) - iteratedRadicalLimit c
        ≤ (1 / 2 : ℝ) * (iteratedRadicalSeq c a₀ n - iteratedRadicalLimit c) := hstep_le
      _ ≤ (1 / 2 : ℝ) * ((1 / 2 : ℝ) ^ n * (a₀ - iteratedRadicalLimit c)) := by gcongr
      _ = (1 / 2 : ℝ) ^ (n + 1) * (a₀ - iteratedRadicalLimit c) := by rw [pow_succ']; ring

/-- **Convergence to $L(c)$ in Lemma 21 (`\label{lem:comp1}`, `app-retriangulate.tex` line 8)**:
for $c \ge 0$ and $a_0 > L(c)$, $\lim_{n \to \infty} a_n = L(c)$. -/
theorem tendsto_iteratedRadicalSeq {c a₀ : ℝ} (hc : 0 ≤ c)
    (ha₀ : iteratedRadicalLimit c < a₀) :
    Filter.Tendsto (iteratedRadicalSeq c a₀) Filter.atTop (nhds (iteratedRadicalLimit c)) := by
  have hzero : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * (a₀ - iteratedRadicalLimit c))
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ))
      (by norm_num) (by norm_num)).mul_const (a₀ - iteratedRadicalLimit c)
  have hsub := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hzero
    (fun n ↦ sub_nonneg.mpr (iteratedRadicalLimit_lt_iteratedRadicalSeq hc ha₀ n).le)
    (iteratedRadicalSeq_sub_limit_le hc ha₀)
  simpa using hsub.add_const (iteratedRadicalLimit c)

/-- At $c = 4$, $L(4) = \frac{9 + \sqrt{17}}{2} > 6.56$. -/
theorem iteratedRadicalLimit_four_gt : (6.56 : ℝ) < iteratedRadicalLimit 4 := by
  unfold iteratedRadicalLimit
  have hsqrt : (2.06 : ℝ) < Real.sqrt (4 + 1 / 4) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.06)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- **Discrepancy counterexample for Lemma 21 at $c = 4$ (`app-retriangulate.tex`, line 12)**:
the paper writes $L < 6.32$ for $c = 4$, whereas $L(4) = \frac{9 + \sqrt{17}}{2} > 6.56 > 6.32$. -/
theorem not_iteratedRadicalLimit_four_lt : ¬ iteratedRadicalLimit 4 < (6.32 : ℝ) := by
  linarith [iteratedRadicalLimit_four_gt]

/-- **Repaired sharp upper bound for Lemma 21 at $c = 4$ (`app-retriangulate.tex`, line 12)**:
$L(4) = 4 + \frac{1}{2} + \sqrt{4 + \frac{1}{4}} < 6.57$. -/
theorem iteratedRadicalLimit_four_lt : iteratedRadicalLimit 4 < (6.57 : ℝ) := by
  unfold iteratedRadicalLimit
  have hsqrt : Real.sqrt (4 + 1 / 4) < (2.07 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.07)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- For $c = 4$, $L(4) + 2 < 9$, so any $a_p \le L(4) + 2$ satisfies $a_p < 9$ and
$\lfloor a_p \rfloor \le 8 < 9$ (`retriangulate.tex`, line 188). -/
theorem iteratedRadicalLimit_four_add_two_lt_nine : iteratedRadicalLimit 4 + 2 < 9 := by
  linarith [iteratedRadicalLimit_four_lt]

/-! ### 2. Lemma 22: Double-Logarithmic Rate of Convergence -/

private lemma rpow_half_pow_le_two_of_logb_le {a₀ : ℝ} (ha₀ : 0 < a₀) {n : ℕ}
    (hlog : Real.logb 2 a₀ ≤ (2 : ℝ) ^ n) :
    a₀ ^ ((1 / 2 : ℝ) ^ n) ≤ 2 := by
  by_cases ha1 : a₀ = 1
  · subst ha1; norm_num
  · have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hmul_le : Real.logb 2 a₀ * (1 / 2 : ℝ) ^ n ≤ 1 := by
      rwa [one_div, inv_pow, ← div_eq_mul_inv, div_le_one hpow_pos]
    calc
      a₀ ^ ((1 / 2 : ℝ) ^ n)
        = ((2 : ℝ) ^ (Real.logb 2 a₀)) ^ ((1 / 2 : ℝ) ^ n) := by
          nth_rw 1 [(Real.rpow_logb (b := 2) (by norm_num) (by norm_num) ha₀).symm]
      _ = (2 : ℝ) ^ (Real.logb 2 a₀ * (1 / 2 : ℝ) ^ n) := by rw [← Real.rpow_mul (by norm_num)]
      _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hmul_le
      _ = 2 := Real.rpow_one 2

/-- If $a_0 > 1$ and $\log_2(\log_2 a_0) \le n$, then $\log_2 a_0 \le 2^n$ and
$a_0^{(1/2)^n} \le 2$ (`app-retriangulate.tex`, proof of Lemma 22, line 37). -/
theorem rpow_half_pow_le_two_of_logb_logb_le {a₀ : ℝ} (ha₀ : 1 < a₀) {n : ℕ}
    (hn : Real.logb 2 (Real.logb 2 a₀) ≤ (n : ℝ)) :
    a₀ ^ ((1 / 2 : ℝ) ^ n) ≤ 2 := by
  have hlog_pos : 0 < Real.logb 2 a₀ := Real.logb_pos (by norm_num) ha₀
  apply rpow_half_pow_le_two_of_logb_le (zero_lt_one.trans ha₀)
  calc
    Real.logb 2 a₀ = (2 : ℝ) ^ (Real.logb 2 (Real.logb 2 a₀)) :=
      (Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hlog_pos).symm
    _ ≤ (2 : ℝ) ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hn
    _ = (2 : ℝ) ^ n := Real.rpow_natCast 2 n

/-- **Lemma 22 (`\label{lem:limit}`, `app-retriangulate.tex` lines 26–39)**:
for $c \ge 0$, $a_0 > L(c)$, and $n \ge \log_2 \log_2 a_0$, $|a_n - L(c)| \le 2$. -/
theorem abs_iteratedRadicalSeq_sub_limit_le_two {c a₀ : ℝ} (hc : 0 ≤ c)
    (ha₀ : iteratedRadicalLimit c < a₀) {n : ℕ}
    (hn : Real.logb 2 (Real.logb 2 a₀) ≤ (n : ℝ)) :
    |iteratedRadicalSeq c a₀ n - iteratedRadicalLimit c| ≤ 2 := by
  have h1 : 1 < a₀ := by linarith [add_one_le_iteratedRadicalLimit hc]
  have hgt := iteratedRadicalLimit_lt_iteratedRadicalSeq hc ha₀ n
  have hle := iteratedRadicalSeq_le_rpow_add_limit hc (zero_lt_one.trans h1).le n
  rw [abs_of_pos (sub_pos.mpr hgt)]
  linarith [rpow_half_pow_le_two_of_logb_logb_le h1 hn]

/-- Corollary of Lemma 22 for $c = 4$: if $a_0 > L(4)$ and $n \ge \log_2 \log_2 a_0$, then
$a_n < 9$ (`retriangulate.tex`, proof of Theorem 5, line 188). -/
theorem iteratedRadicalSeq_four_lt_nine {a₀ : ℝ} (ha₀ : iteratedRadicalLimit 4 < a₀) {n : ℕ}
    (hn : Real.logb 2 (Real.logb 2 a₀) ≤ (n : ℝ)) :
    iteratedRadicalSeq 4 a₀ n < 9 := by
  have habs := abs_iteratedRadicalSeq_sub_limit_le_two (by norm_num) ha₀ hn
  have hgt := iteratedRadicalLimit_lt_iteratedRadicalSeq (by norm_num) ha₀ n
  rw [abs_of_pos (sub_pos.mpr hgt)] at habs
  linarith [iteratedRadicalLimit_four_add_two_lt_nine]

/-! ### 3. Lemma 23: Coupled Tetrahedron-Vertex Recurrence -/

/-- The coupled recurrence pair $(x_n, y_n)$ from Lemma 23 (`\label{lem:doublesequence}`,
`app-retriangulate.tex` lines 41–54). -/
noncomputable def retriPairSeq (x₀ y₀ : ℝ) : ℕ → ℝ × ℝ
  | 0 => (x₀, y₀)
  | n + 1 =>
    let p := retriPairSeq x₀ y₀ n
    ((28 + 4 * Real.sqrt 6) * p.1 + (16 + 4 * Real.sqrt 6) * p.2,
      (6 + Real.sqrt 6) * (p.1 + p.2))

/-- The tetrahedron-bound sequence $x_n$ of Lemma 23. -/
noncomputable def retriTetSeq (x₀ y₀ : ℝ) (n : ℕ) : ℝ := (retriPairSeq x₀ y₀ n).1

lemma retriTetSeq_def (x₀ y₀ : ℝ) (n : ℕ) : retriTetSeq x₀ y₀ n = (retriPairSeq x₀ y₀ n).1 := rfl

/-- The vertex-bound sequence $y_n$ of Lemma 23. -/
noncomputable def retriVertSeq (x₀ y₀ : ℝ) (n : ℕ) : ℝ := (retriPairSeq x₀ y₀ n).2

lemma retriVertSeq_def (x₀ y₀ : ℝ) (n : ℕ) : retriVertSeq x₀ y₀ n = (retriPairSeq x₀ y₀ n).2 := rfl

@[simp]
lemma retriTetSeq_zero (x₀ y₀ : ℝ) : retriTetSeq x₀ y₀ 0 = x₀ := rfl

@[simp]
lemma retriVertSeq_zero (x₀ y₀ : ℝ) : retriVertSeq x₀ y₀ 0 = y₀ := rfl

@[simp]
lemma retriTetSeq_succ (x₀ y₀ : ℝ) (n : ℕ) :
    retriTetSeq x₀ y₀ (n + 1) =
      (28 + 4 * Real.sqrt 6) * retriTetSeq x₀ y₀ n +
        (16 + 4 * Real.sqrt 6) * retriVertSeq x₀ y₀ n := rfl

@[simp]
lemma retriVertSeq_succ (x₀ y₀ : ℝ) (n : ℕ) :
    retriVertSeq x₀ y₀ (n + 1) =
      (6 + Real.sqrt 6) * (retriTetSeq x₀ y₀ n + retriVertSeq x₀ y₀ n) := rfl

/-- If $x_0, y_0 \ge 0$, then $x_n \ge 0$ and $y_n \ge 0$ for all $n \in \mathbb{N}$. -/
theorem retriTetSeq_nonneg_and_retriVertSeq_nonneg {x₀ y₀ : ℝ} (hx₀ : 0 ≤ x₀) (hy₀ : 0 ≤ y₀)
    (n : ℕ) : 0 ≤ retriTetSeq x₀ y₀ n ∧ 0 ≤ retriVertSeq x₀ y₀ n := by
  induction n with
  | zero => exact ⟨hx₀, hy₀⟩
  | succ n ih =>
    have hsqrt : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
    rw [retriTetSeq_succ, retriVertSeq_succ]; exact ⟨by nlinarith, by nlinarith⟩

/-- If $x_0, y_0 > 0$, then $x_n > 0$ and $y_n > 0$ for all $n \in \mathbb{N}$. -/
theorem retriTetSeq_pos_and_retriVertSeq_pos {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀)
    (n : ℕ) : 0 < retriTetSeq x₀ y₀ n ∧ 0 < retriVertSeq x₀ y₀ n := by
  induction n with
  | zero => exact ⟨hx₀, hy₀⟩
  | succ n ih =>
    have hsqrt : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
    rw [retriTetSeq_succ, retriVertSeq_succ]; exact ⟨by nlinarith, by nlinarith⟩

/-- Whenever $x_0 \ge 0$ and $5 y_0 \ge x_0$, every step satisfies $5 y_n \ge x_n$ and
$x_n \ge (31 + 4\sqrt{6})^n x_0$. -/
theorem retriTetSeq_ge_pow_mul {x₀ y₀ : ℝ} (hx₀ : 0 ≤ x₀) (hxy₀ : x₀ ≤ 5 * y₀) (n : ℕ) :
    (31 + 4 * Real.sqrt 6) ^ n * x₀ ≤ retriTetSeq x₀ y₀ n ∧
      retriTetSeq x₀ y₀ n ≤ 5 * retriVertSeq x₀ y₀ n := by
  have hy₀ : 0 ≤ y₀ := by linarith
  induction n with
  | zero => simp [hxy₀]
  | succ n ih =>
    rcases ih with ⟨hpow, hratio⟩
    rcases retriTetSeq_nonneg_and_retriVertSeq_nonneg hx₀ hy₀ n with ⟨hxn, hyn⟩
    have hsqrt : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
    refine ⟨?_, by rw [retriTetSeq_succ, retriVertSeq_succ]; nlinarith⟩
    calc
      (31 + 4 * Real.sqrt 6) ^ (n + 1) * x₀
        = (31 + 4 * Real.sqrt 6) * ((31 + 4 * Real.sqrt 6) ^ n * x₀) := by rw [pow_succ']; ring
      _ ≤ (31 + 4 * Real.sqrt 6) * retriTetSeq x₀ y₀ n := by gcongr
      _ ≤ retriTetSeq x₀ y₀ (n + 1) := by rw [retriTetSeq_succ]; nlinarith

/-- On $(x_0, y_0) = (1, 1)$, $x_n \ge (31 + 4\sqrt{6})^n$ for all $n \in \mathbb{N}$. -/
theorem retriTetSeq_one_one_ge_pow (n : ℕ) :
    (31 + 4 * Real.sqrt 6) ^ n ≤ retriTetSeq 1 1 n := by
  simpa using (retriTetSeq_ge_pow_mul (x₀ := 1) (y₀ := 1) zero_le_one (by norm_num) n).1

private lemma one_add_mul_le_pow {d : ℝ} (hd : 0 ≤ d) (n : ℕ) :
    1 + (n : ℝ) * d ≤ (1 + d) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    push_cast
    have h1 : (1 : ℝ) ≤ (1 + d) ^ n := one_le_pow₀ (by linarith)
    nlinarith [pow_succ (1 + d) n]

/-- **Discrepancy counterexample for Lemma 23 (`\label{lem:doublesequence}`,
`app-retriangulate.tex` lines 41–63)**:
for $(x_0, y_0) = (1, 1) > (0, 0)$ and $\lambda = 30 + 4\sqrt{6}$, there is NO constant
$c_1 > 0$ such that $x_n \le c_1 \lambda^n (x_0 + y_0)$ for all $n \in \mathbb{N}$. -/
theorem not_exists_retriTetSeq_le_paperLambda :
    ¬ ∃ c₁ > (0 : ℝ), ∀ n : ℕ,
      retriTetSeq 1 1 n ≤ c₁ * (30 + 4 * Real.sqrt 6) ^ n * (1 + 1) := by
  rintro ⟨c₁, hc₁, hbound⟩
  have hsqrt6_lt : Real.sqrt 6 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlam_pos : 0 < 30 + 4 * Real.sqrt 6 := by linarith [Real.sqrt_nonneg 6]
  have hlam_lt : 30 + 4 * Real.sqrt 6 < 42 := by linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (42 * (2 * c₁))
  have hstep : 1 + (1 / 42 : ℝ) ≤ (31 + 4 * Real.sqrt 6) / (30 + 4 * Real.sqrt 6) := by
    rw [show (31 + 4 * Real.sqrt 6) / (30 + 4 * Real.sqrt 6) =
      1 + 1 / (30 + 4 * Real.sqrt 6) by field_simp [hlam_pos.ne']; ring]
    gcongr
  have hpow := pow_le_pow_left₀ (by norm_num) hstep n
  rw [div_pow, le_div_iff₀ (pow_pos hlam_pos n)] at hpow
  have hbernoulli := (mul_le_mul_of_nonneg_right (one_add_mul_le_pow (by norm_num) n)
    (pow_nonneg hlam_pos.le n)).trans hpow
  have hcomb : (1 + (n : ℝ) * (1 / 42 : ℝ)) * (30 + 4 * Real.sqrt 6) ^ n ≤
      (2 * c₁) * (30 + 4 * Real.sqrt 6) ^ n := by
    linarith [retriTetSeq_one_one_ge_pow n, hbound n]
  linarith [le_of_mul_le_mul_right hcomb (pow_pos hlam_pos n)]

/-- **Verbatim asymptotic disproof for Lemma 23 (`\label{lem:doublesequence}`,
`app-retriangulate.tex` lines 41–63)**: even allowing an arbitrary little-$o$ error term
$r(n) = o(\lambda^n)$ with $\lambda = 30 + 4\sqrt{6}$, on $(x_0, y_0) = (1, 1) > (0, 0)$ there
exists no constant $c_1 > 0$ such that $x_n < c_1 \lambda^n (x_0 + y_0) + r(n)$ for all
$n \in \mathbb{N}$. -/
theorem not_exists_retriTetSeq_lt_paperLambda_add_isLittleO :
    ¬ ∃ (c₁ : ℝ) (r : ℕ → ℝ), 0 < c₁ ∧
      Asymptotics.IsLittleO Filter.atTop r (fun n ↦ (30 + 4 * Real.sqrt 6) ^ n) ∧
      ∀ n : ℕ, retriTetSeq 1 1 n < c₁ * (30 + 4 * Real.sqrt 6) ^ n * (1 + 1) + r n := by
  rintro ⟨c₁, r, hc₁, hr, hbound⟩
  have hsqrt6_lt : Real.sqrt 6 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlam_pos : 0 < 30 + 4 * Real.sqrt 6 := by linarith [Real.sqrt_nonneg 6]
  have hlam_lt : 30 + 4 * Real.sqrt 6 < 42 := by linarith
  have hev := hr.bound (show (0 : ℝ) < 1 by norm_num)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  obtain ⟨M, hM⟩ := exists_nat_gt (42 * (2 * c₁ + 1))
  let n := max N M
  have hnM : (42 * (2 * c₁ + 1) : ℝ) < (n : ℝ) :=
    hM.trans_le (Nat.cast_le.mpr (le_max_right N M))
  have hrn : r n ≤ (30 + 4 * Real.sqrt 6) ^ n := by
    have h1 := hN n (le_max_left N M)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul,
      abs_of_nonneg (pow_nonneg hlam_pos.le n)] at h1
    exact (le_abs_self (r n)).trans h1
  have hstep : 1 + (1 / 42 : ℝ) ≤ (31 + 4 * Real.sqrt 6) / (30 + 4 * Real.sqrt 6) := by
    rw [show (31 + 4 * Real.sqrt 6) / (30 + 4 * Real.sqrt 6) =
      1 + 1 / (30 + 4 * Real.sqrt 6) by field_simp [hlam_pos.ne']; ring]
    gcongr
  have hpow := pow_le_pow_left₀ (by norm_num) hstep n
  rw [div_pow, le_div_iff₀ (pow_pos hlam_pos n)] at hpow
  have hbernoulli := (mul_le_mul_of_nonneg_right (one_add_mul_le_pow (by norm_num) n)
    (pow_nonneg hlam_pos.le n)).trans hpow
  have hcomb : (1 + (n : ℝ) * (1 / 42 : ℝ)) * (30 + 4 * Real.sqrt 6) ^ n ≤
      (2 * c₁ + 1) * (30 + 4 * Real.sqrt 6) ^ n := by
    linarith [retriTetSeq_one_one_ge_pow n, hbound n, hrn]
  linarith [le_of_mul_le_mul_right hcomb (pow_pos hlam_pos n)]

/-- The trace $\mathrm{Tr}(A) = 34 + 5\sqrt{6}$ of the transition matrix
$A = \begin{pmatrix} 28+4\sqrt{6} & 16+4\sqrt{6} \\ 6+\sqrt{6} & 6+\sqrt{6} \end{pmatrix}$ in
Lemma 23. -/
noncomputable def retriTraceLambda : ℝ := 34 + 5 * Real.sqrt 6

/-- Definitional expansion of `retriTraceLambda`. -/
lemma retriTraceLambda_def : retriTraceLambda = 34 + 5 * Real.sqrt 6 := rfl

/-- The exact dominant eigenvalue
$$\lambda_{\max} = \frac{34 + 5\sqrt{6} + \sqrt{1018 + 292\sqrt{6}}}{2}$$
of $A = \begin{pmatrix} 28+4\sqrt{6} & 16+4\sqrt{6} \\ 6+\sqrt{6} & 6+\sqrt{6} \end{pmatrix}$,
satisfying $\lambda_{\max}^2 - \mathrm{Tr}(A)\lambda_{\max} + \det(A) = 0$. -/
noncomputable def retriDominantEigenvalue : ℝ :=
  (34 + 5 * Real.sqrt 6 + Real.sqrt (1018 + 292 * Real.sqrt 6)) / 2

/-- Definitional expansion of `retriDominantEigenvalue`. -/
lemma retriDominantEigenvalue_def :
    retriDominantEigenvalue =
      (34 + 5 * Real.sqrt 6 + Real.sqrt (1018 + 292 * Real.sqrt 6)) / 2 := rfl

/-- `retriDominantEigenvalue` is a root of the characteristic polynomial
$\lambda^2 - (34 + 5\sqrt{6})\lambda + (72 + 12\sqrt{6}) = 0$ of the matrix $A$ in Lemma 23. -/
theorem retriDominantEigenvalue_charpoly :
    retriDominantEigenvalue ^ 2 - (34 + 5 * Real.sqrt 6) * retriDominantEigenvalue +
      (72 + 12 * Real.sqrt 6) = 0 := by
  unfold retriDominantEigenvalue
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hsq_disc : Real.sqrt (1018 + 292 * Real.sqrt 6) ^ 2 = 1018 + 292 * Real.sqrt 6 :=
    Real.sq_sqrt (by linarith [Real.sqrt_nonneg 6])
  linarith [show ((34 + 5 * Real.sqrt 6 + Real.sqrt (1018 + 292 * Real.sqrt 6)) / 2) ^ 2 -
      (34 + 5 * Real.sqrt 6) *
        ((34 + 5 * Real.sqrt 6 + Real.sqrt (1018 + 292 * Real.sqrt 6)) / 2) +
      (72 + 12 * Real.sqrt 6) =
    (Real.sqrt (1018 + 292 * Real.sqrt 6) ^ 2 -
      (868 + 25 * Real.sqrt 6 ^ 2 + 292 * Real.sqrt 6)) / 4 by ring]

/-- The dominant eigenvalue $\lambda_{\max}$ satisfies
$30 + 4\sqrt{6} < 31 + 4\sqrt{6} < \lambda_{\max} < 34 + 5\sqrt{6}$. -/
theorem retriDominantEigenvalue_bounds :
    31 + 4 * Real.sqrt 6 < retriDominantEigenvalue ∧
      retriDominantEigenvalue < retriTraceLambda := by
  unfold retriDominantEigenvalue retriTraceLambda
  have hsqrt6_gt : (2.4 : ℝ) < Real.sqrt 6 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have hdisc_gt : 28 + 3 * Real.sqrt 6 < Real.sqrt (1018 + 292 * Real.sqrt 6) := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 28 + 3 * Real.sqrt 6)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _)
      (by linarith [show (28 + 3 * Real.sqrt 6) ^ 2 =
        784 + 9 * Real.sqrt 6 ^ 2 + 168 * Real.sqrt 6 by ring])
  have hdisc_lt : Real.sqrt (1018 + 292 * Real.sqrt 6) < 34 + 5 * Real.sqrt 6 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 34 + 5 * Real.sqrt 6)]
    exact Real.sqrt_lt_sqrt (by linarith)
      (by linarith [show (34 + 5 * Real.sqrt 6) ^ 2 =
        1156 + 25 * Real.sqrt 6 ^ 2 + 340 * Real.sqrt 6 by ring])
  exact ⟨by linarith, by linarith⟩

/-- **Repaired coupled recurrence bound for Lemma 23 (`\label{lem:doublesequence}`,
`app-retriangulate.tex` lines 41–63)**:
for any $x_0, y_0 \ge 0$ and every $n \in \mathbb{N}$,
$$x_n + y_n \le (34 + 5\sqrt{6})^n (x_0 + y_0).$$ -/
theorem retriTetSeq_add_retriVertSeq_le {x₀ y₀ : ℝ} (hx₀ : 0 ≤ x₀) (hy₀ : 0 ≤ y₀) (n : ℕ) :
    retriTetSeq x₀ y₀ n + retriVertSeq x₀ y₀ n ≤
      (34 + 5 * Real.sqrt 6) ^ n * (x₀ + y₀) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases retriTetSeq_nonneg_and_retriVertSeq_nonneg hx₀ hy₀ n with ⟨hxn, hyn⟩
    have hsqrt : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
    calc
      retriTetSeq x₀ y₀ (n + 1) + retriVertSeq x₀ y₀ (n + 1)
        ≤ (34 + 5 * Real.sqrt 6) * (retriTetSeq x₀ y₀ n + retriVertSeq x₀ y₀ n) := by
          rw [retriTetSeq_succ, retriVertSeq_succ]; linarith
      _ ≤ (34 + 5 * Real.sqrt 6) * ((34 + 5 * Real.sqrt 6) ^ n * (x₀ + y₀)) := by gcongr
      _ = (34 + 5 * Real.sqrt 6) ^ (n + 1) * (x₀ + y₀) := by rw [pow_succ']; ring

/-- For $x_0, y_0 > 0$, both $x_n$ and $y_n$ are strictly bounded by
$(34 + 5\sqrt{6})^n (x_0 + y_0)$ for every $n \in \mathbb{N}$. -/
theorem retriTetSeq_lt_traceLambda_pow {x₀ y₀ : ℝ} (hx₀ : 0 < x₀) (hy₀ : 0 < y₀) (n : ℕ) :
    retriTetSeq x₀ y₀ n < (34 + 5 * Real.sqrt 6) ^ n * (x₀ + y₀) ∧
      retriVertSeq x₀ y₀ n < (34 + 5 * Real.sqrt 6) ^ n * (x₀ + y₀) := by
  rcases retriTetSeq_pos_and_retriVertSeq_pos hx₀ hy₀ n with ⟨hxn, hyn⟩
  have hsum := retriTetSeq_add_retriVertSeq_le hx₀.le hy₀.le n
  exact ⟨by linarith, by linarith⟩

private lemma retriLeftEigenvector_eq (x₀ y₀ : ℝ) (n : ℕ) :
    (retriDominantEigenvalue - (6 + Real.sqrt 6)) * retriTetSeq x₀ y₀ n +
        (16 + 4 * Real.sqrt 6) * retriVertSeq x₀ y₀ n =
      retriDominantEigenvalue ^ n *
        ((retriDominantEigenvalue - (6 + Real.sqrt 6)) * x₀ + (16 + 4 * Real.sqrt 6) * y₀) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcoef :
        (28 + 4 * Real.sqrt 6) * retriDominantEigenvalue - (72 + 12 * Real.sqrt 6) =
          retriDominantEigenvalue * (retriDominantEigenvalue - (6 + Real.sqrt 6)) := by
      linarith [retriDominantEigenvalue_charpoly,
        show retriDominantEigenvalue * (retriDominantEigenvalue - (6 + Real.sqrt 6)) =
          retriDominantEigenvalue ^ 2 - (6 + Real.sqrt 6) * retriDominantEigenvalue by ring]
    have hstep :
        (retriDominantEigenvalue - (6 + Real.sqrt 6)) * retriTetSeq x₀ y₀ (n + 1) +
            (16 + 4 * Real.sqrt 6) * retriVertSeq x₀ y₀ (n + 1) =
          retriDominantEigenvalue *
            ((retriDominantEigenvalue - (6 + Real.sqrt 6)) * retriTetSeq x₀ y₀ n +
              (16 + 4 * Real.sqrt 6) * retriVertSeq x₀ y₀ n) := by
      rw [retriTetSeq_succ, retriVertSeq_succ]
      calc
        (retriDominantEigenvalue - (6 + Real.sqrt 6)) *
            ((28 + 4 * Real.sqrt 6) * retriTetSeq x₀ y₀ n +
              (16 + 4 * Real.sqrt 6) * retriVertSeq x₀ y₀ n) +
            (16 + 4 * Real.sqrt 6) *
              ((6 + Real.sqrt 6) * (retriTetSeq x₀ y₀ n + retriVertSeq x₀ y₀ n))
          = ((28 + 4 * Real.sqrt 6) * retriDominantEigenvalue - (72 + 12 * Real.sqrt 6)) *
              retriTetSeq x₀ y₀ n +
              retriDominantEigenvalue * (16 + 4 * Real.sqrt 6) * retriVertSeq x₀ y₀ n := by ring
        _ = retriDominantEigenvalue *
              ((retriDominantEigenvalue - (6 + Real.sqrt 6)) * retriTetSeq x₀ y₀ n +
                (16 + 4 * Real.sqrt 6) * retriVertSeq x₀ y₀ n) := by rw [hcoef]; ring
    rw [hstep, ih, pow_succ', mul_assoc]

/-- **Sharp dominant-eigenvalue bound for Lemma 23**:
using the positive left eigenvector $(\lambda_{\max} - (6 + \sqrt{6}),\; 16 + 4\sqrt{6})$ of $A$,
for all $x_0, y_0 \ge 0$ and $n \in \mathbb{N}$,
$$x_n + y_n \le 2 \lambda_{\max}^n (x_0 + y_0).$$ -/
theorem retriTetSeq_add_retriVertSeq_le_two_mul_dominantEigenvalue_pow
    {x₀ y₀ : ℝ} (hx₀ : 0 ≤ x₀) (hy₀ : 0 ≤ y₀) (n : ℕ) :
    retriTetSeq x₀ y₀ n + retriVertSeq x₀ y₀ n ≤
      2 * retriDominantEigenvalue ^ n * (x₀ + y₀) := by
  rcases retriTetSeq_nonneg_and_retriVertSeq_nonneg hx₀ hy₀ n with ⟨hxn, hyn⟩
  rcases retriDominantEigenvalue_bounds with ⟨hlow, hhigh⟩
  rw [retriTraceLambda_def] at hhigh
  have hsqrt6_nonneg : 0 ≤ Real.sqrt 6 := Real.sqrt_nonneg 6
  have hsqrt6_lt : Real.sqrt 6 < 3 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set v₁ := retriDominantEigenvalue - (6 + Real.sqrt 6)
  set v₂ := 16 + 4 * Real.sqrt 6
  have hv₂_pos : 0 < v₂ := by positivity
  have hv₂_le_v₁ : v₂ ≤ v₁ := by linarith
  have hv₁_le_two_v₂ : v₁ ≤ 2 * v₂ := by linarith
  have hmul : v₂ * (retriTetSeq x₀ y₀ n + retriVertSeq x₀ y₀ n) ≤
      v₂ * (2 * retriDominantEigenvalue ^ n * (x₀ + y₀)) := by
    calc
      v₂ * (retriTetSeq x₀ y₀ n + retriVertSeq x₀ y₀ n)
        ≤ v₁ * retriTetSeq x₀ y₀ n + v₂ * retriVertSeq x₀ y₀ n := by nlinarith
      _ = retriDominantEigenvalue ^ n * (v₁ * x₀ + v₂ * y₀) := retriLeftEigenvector_eq x₀ y₀ n
      _ ≤ retriDominantEigenvalue ^ n * (2 * v₂ * (x₀ + y₀)) := by
          have : 0 ≤ retriDominantEigenvalue := by linarith
          gcongr; nlinarith
      _ = v₂ * (2 * retriDominantEigenvalue ^ n * (x₀ + y₀)) := by ring
  exact le_of_mul_le_mul_left hmul hv₂_pos

/-! ### 4. Binary-Logarithm Exponent Bounds (`retriangulate.tex`, Proof of Theorem 5) -/

private lemma lt_two_rpow_of_pow_lt {x α : ℝ} (hx : 0 ≤ x) {m n : ℕ} (hm : 0 < m)
    (hpow : x ^ m < (2 : ℝ) ^ n) (hα : (n : ℝ) / (m : ℝ) = α) :
    x < (2 : ℝ) ^ α := by
  have hm' : (0 : ℝ) < 1 / (m : ℝ) := one_div_pos.mpr (Nat.cast_pos.mpr hm)
  have hrpow := Real.rpow_lt_rpow (pow_nonneg hx m) hpow hm'
  rw [← Real.rpow_natCast x m, ← Real.rpow_natCast 2 n,
    ← Real.rpow_mul hx, ← Real.rpow_mul (by norm_num)] at hrpow
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  rw [mul_one_div_cancel hm_ne, Real.rpow_one, mul_one_div, hα] at hrpow
  exact hrpow

/-- $\log_2(36) < 5.17$, stated in exponential form $36 < 2^{5.17}$
(`retriangulate.tex`, line 188). -/
theorem thirty_six_lt_two_rpow_five_point_one_seven :
    (36 : ℝ) < (2 : ℝ) ^ (5.17 : ℝ) := by
  refine lt_two_rpow_of_pow_lt (by norm_num) (m := 100) (n := 517) (by norm_num) ?_ (by norm_num)
  rw [show (100 : ℕ) = 20 * 5 by rfl, show (517 : ℕ) = 103 * 5 + 2 by rfl,
    pow_mul, pow_add, pow_mul]
  norm_num

/-- $\log_2(36) < 5.17$ (`retriangulate.tex`, line 188). -/
theorem logb_two_thirty_six_lt :
    Real.logb 2 36 < (5.17 : ℝ) := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
  exact thirty_six_lt_two_rpow_five_point_one_seven

/-- $30 + 4\sqrt{6} < 2^{5.32}$ (`retriangulate.tex`, line 188). -/
theorem thirty_add_four_sqrt_six_lt_two_rpow :
    30 + 4 * Real.sqrt 6 < (2 : ℝ) ^ (5.32 : ℝ) := by
  have hsqrt : 4 * Real.sqrt 6 < (9.8 : ℝ) := by
    rw [show 4 * Real.sqrt 6 = Real.sqrt 96 by
      rw [show (96 : ℝ) = 4 ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)], ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 9.8)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h398 : (39.8 : ℝ) < (2 : ℝ) ^ (5.32 : ℝ) :=
    lt_two_rpow_of_pow_lt (by norm_num) (m := 25) (n := 133) (by norm_num) (by norm_num)
      (by norm_num)
  linarith

/-- Sharp exponential bound $\lambda_{\max} < 2^{5.48}$ for the dominant eigenvalue
$\lambda_{\max} = \frac{34 + 5\sqrt{6} + \sqrt{1018 + 292\sqrt{6}}}{2} \approx 44.3649$. -/
theorem retriDominantEigenvalue_lt_two_rpow :
    retriDominantEigenvalue < (2 : ℝ) ^ (5.48 : ℝ) := by
  have hsqrt6 : Real.sqrt 6 < (2.45 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.45)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hdisc : Real.sqrt (1018 + 292 * Real.sqrt 6) < (42.5 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 42.5)]
    exact Real.sqrt_lt_sqrt (by linarith [Real.sqrt_nonneg 6]) (by linarith)
  have h444 : (44.4 : ℝ) < (2 : ℝ) ^ (5.48 : ℝ) := by
    refine lt_two_rpow_of_pow_lt (by norm_num) (m := 25) (n := 137) (by norm_num) ?_ (by norm_num)
    rw [show (25 : ℕ) = 5 * 5 by rfl, show (137 : ℕ) = 27 * 5 + 2 by rfl,
      pow_mul, pow_add, pow_mul]
    norm_num
  unfold retriDominantEigenvalue
  linarith

/-- Binary logarithm form $\log_2 \lambda_{\max} < 5.48$ of
`retriDominantEigenvalue_lt_two_rpow`. -/
theorem logb_two_retriDominantEigenvalue_lt :
    Real.logb 2 retriDominantEigenvalue < (5.48 : ℝ) := by
  rw [Real.logb_lt_iff_lt_rpow (by norm_num)
    (by linarith [retriDominantEigenvalue_bounds.1, Real.sqrt_nonneg 6])]
  exact retriDominantEigenvalue_lt_two_rpow

/-- $34 + 5\sqrt{6} < 2^{5.54}$, giving the repaired exponent $5.54$ for the trace bound
$\mathrm{Tr}(A) = 34 + 5\sqrt{6} \approx 46.2474$. -/
theorem traceLambda_lt_two_rpow :
    34 + 5 * Real.sqrt 6 < (2 : ℝ) ^ (5.54 : ℝ) := by
  have hsqrt : 5 * Real.sqrt 6 < (12.25 : ℝ) := by
    rw [show 5 * Real.sqrt 6 = Real.sqrt 150 by
      rw [show (150 : ℝ) = 5 ^ 2 * 6 by norm_num, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (by norm_num)], ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 12.25)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h46 : (46.25 : ℝ) < (2 : ℝ) ^ (5.54 : ℝ) := by
    refine lt_two_rpow_of_pow_lt (by norm_num) (m := 50) (n := 277) (by norm_num) ?_ (by norm_num)
    rw [show (50 : ℕ) = 25 * 2 by rfl, show (277 : ℕ) = 138 * 2 + 1 by rfl,
      pow_mul, pow_add, pow_mul]
    norm_num
  linarith

/-! ### 5. Discrete Floor-Radical Threshold Analysis (`numRetriSteps`) -/

/-- Discrete maximum-edge-valence transition $d \mapsto \max\{\lfloor\sqrt{d}\rfloor + 4, 9\}$ of a
single retriangulation step (`retriangulate.tex`, line 14). -/
def discreteRadicalStep (d : ℕ) : ℕ := max (Nat.sqrt d + 4) 9

lemma discreteRadicalStep_def (d : ℕ) : discreteRadicalStep d = max (Nat.sqrt d + 4) 9 := rfl

/-- Number of retriangulation iterations $p(\Delta_0)$ applied starting from initial maximum edge
valence $\Delta_0$: $0$ when $\Delta_0 \le 9$, and $\lfloor \log_2 \log_2 \Delta_0 \rfloor$ when
$\Delta_0 \ge 10$ (`retriangulate.tex`, proof of `\label{thm:generalalgo}`, line 188). -/
noncomputable def numRetriSteps (Δ₀ : ℕ) : ℕ :=
  if Δ₀ ≤ 9 then 0 else Nat.floor (Real.logb 2 (Real.logb 2 (Δ₀ : ℝ)))

/-- Exact threshold sequence $T_0 = 9$, $T_{r+1} = (T_r - 3)^2 - 1$ (`9, 35, 1023, ...`) such that
$d \le T_r \iff$ iterating `discreteRadicalStep` $r$ times reaches $\le 9$. -/
def retriThreshold : ℕ → ℕ
  | 0 => 9
  | r + 1 => (retriThreshold r - 3) ^ 2 - 1

@[simp] lemma retriThreshold_zero : retriThreshold 0 = 9 := rfl

@[simp] lemma retriThreshold_succ (r : ℕ) :
    retriThreshold (r + 1) = (retriThreshold r - 3) ^ 2 - 1 := rfl

private lemma nine_le_retriThreshold (r : ℕ) : 9 ≤ retriThreshold r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [retriThreshold_succ]
    have : 36 ≤ (retriThreshold r - 3) ^ 2 := by nlinarith [show 6 ≤ retriThreshold r - 3 by omega]
    omega

/-- Whenever $d \le T_r$, $r$ iterations of `discreteRadicalStep` bring $d$ down to at most $9$. -/
theorem discreteRadicalStep_iterate_le_nine_of_le_threshold (r : ℕ) {d : ℕ}
    (hd : d ≤ retriThreshold r) : (discreteRadicalStep^[r]) d ≤ 9 := by
  induction r generalizing d with
  | zero => simpa using hd
  | succ r ih =>
    rw [Function.iterate_succ_apply]; apply ih
    have ht := nine_le_retriThreshold r
    rw [retriThreshold_succ] at hd
    have hlt_sq : d < (retriThreshold r - 3) ^ 2 := by
      have : 1 ≤ (retriThreshold r - 3) ^ 2 := by nlinarith [show 6 ≤ retriThreshold r - 3 by omega]
      omega
    have := Nat.sqrt_lt'.mpr hlt_sq
    unfold discreteRadicalStep; omega

/-- Double-exponential lower bound $2^{2^{p+1}} + 4 \le T_p$ on `retriThreshold` for $p \ge 1$. -/
theorem two_pow_two_pow_add_four_le_retriThreshold {p : ℕ} (hp : 1 ≤ p) :
    2 ^ (2 ^ (p + 1)) + 4 ≤ retriThreshold p := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp
  induction k with
  | zero => decide
  | succ k ih =>
    have ih' := ih (by omega)
    set A := 2 ^ (2 ^ (k + 2))
    have hA : 2 ≤ A :=
      le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) Nat.one_le_two_pow)
    have hsq : (A + 1) ^ 2 ≤ (retriThreshold (k + 1) - 3) ^ 2 :=
      Nat.pow_le_pow_left (by omega) 2
    have hexp : A ^ 2 + 5 ≤ (A + 1) ^ 2 := by nlinarith
    have hA2 : A ^ 2 = 2 ^ (2 ^ (k + 1 + 1 + 1)) := by
      rw [← pow_mul, show 2 ^ (k + 1 + 1 + 1) = 2 ^ (k + 2) * 2 by ring]
    rw [retriThreshold_succ, ← hA2]; omega

private lemma one_lt_logb_logb_of_ten_le {Δ₀ : ℕ} (hΔ : 10 ≤ Δ₀) :
    1 < Real.logb 2 (Real.logb 2 (Δ₀ : ℝ)) := by
  have h4 : ((2 : ℝ) ^ (2 : ℝ)) < (Δ₀ : ℝ) := by
    norm_num; exact_mod_cast (by omega : 4 < Δ₀)
  have hlog2 : 2 < Real.logb 2 (Δ₀ : ℝ) :=
    (Real.lt_logb_iff_rpow_lt (by norm_num) (by positivity)).mpr h4
  exact (Real.lt_logb_iff_rpow_lt (by norm_num) (by linarith)).mpr (by norm_num; exact hlog2)

/-- **Discrete radical termination (`retriangulate.tex`)**:
for every initial valence $\Delta_0 \in \mathbb{N}$, iterating `discreteRadicalStep`
`numRetriSteps Δ₀` times yields at most $9$. -/
theorem discreteRadicalStep_iterate_numRetriSteps_le_nine (Δ₀ : ℕ) :
    (discreteRadicalStep^[numRetriSteps Δ₀]) Δ₀ ≤ 9 := by
  by_cases h9 : Δ₀ ≤ 9
  · simp [numRetriSteps, h9]
  · have hlog1 := one_lt_logb_logb_of_ten_le (by omega : 10 ≤ Δ₀)
    have hp_eq : numRetriSteps Δ₀ = Nat.floor (Real.logb 2 (Real.logb 2 (Δ₀ : ℝ))) := by
      simp [numRetriSteps, h9]
    set p := numRetriSteps Δ₀
    have hp1 : 1 ≤ p := hp_eq ▸ Nat.le_floor (by norm_num; exact hlog1.le)
    have hlt_succ : Real.logb 2 (Real.logb 2 (Δ₀ : ℝ)) < ((p + 1 : ℕ) : ℝ) := by
      rw [hp_eq]; exact_mod_cast Nat.lt_floor_add_one _
    have hlogΔ_pos : 0 < Real.logb 2 (Δ₀ : ℝ) :=
      Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < Δ₀))
    have hlog_lt : Real.logb 2 (Δ₀ : ℝ) < ((2 ^ (p + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 (p + 1)]
      exact (Real.logb_lt_iff_lt_rpow (by norm_num) hlogΔ_pos).mp hlt_succ
    have hΔ_lt : (Δ₀ : ℝ) < ((2 ^ (2 ^ (p + 1)) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast 2 (2 ^ (p + 1))]
      exact (Real.logb_lt_iff_lt_rpow (by norm_num)
        (by exact_mod_cast (by omega : 0 < Δ₀))).mp hlog_lt
    have hΔ_nat : Δ₀ < 2 ^ (2 ^ (p + 1)) := Nat.cast_lt.mp hΔ_lt
    exact discreteRadicalStep_iterate_le_nine_of_le_threshold p
      (le_trans (by omega) (two_pow_two_pow_add_four_le_retriThreshold hp1))

private lemma pow_numRetriSteps_lt_of_lt_two_rpow {B α : ℝ} (hB : 0 ≤ B) (hα : 0 ≤ α)
    (hlt : B < (2 : ℝ) ^ α) {Δ₀ : ℕ} (hΔ : 10 ≤ Δ₀) :
    B ^ numRetriSteps Δ₀ < (Real.logb 2 (Δ₀ : ℝ)) ^ α := by
  have hlog1 := one_lt_logb_logb_of_ten_le hΔ
  have hp_eq : numRetriSteps Δ₀ = Nat.floor (Real.logb 2 (Real.logb 2 (Δ₀ : ℝ))) := by
    simp [numRetriSteps, show ¬ Δ₀ ≤ 9 by omega]
  set p := numRetriSteps Δ₀
  have hp_pos : p ≠ 0 :=
    Nat.pos_iff_ne_zero.mp (hp_eq ▸ Nat.le_floor (by norm_num; exact hlog1.le))
  have hp_le : (p : ℝ) ≤ Real.logb 2 (Real.logb 2 (Δ₀ : ℝ)) :=
    hp_eq ▸ Nat.floor_le (by linarith)
  have hlogΔ_pos : 0 < Real.logb 2 (Δ₀ : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < Δ₀))
  have h2p_le : (2 : ℝ) ^ (p : ℝ) ≤ Real.logb 2 (Δ₀ : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) hp_le).trans_eq
      (Real.rpow_logb (b := 2) (by norm_num) (by norm_num) hlogΔ_pos)
  calc
    B ^ p < ((2 : ℝ) ^ α) ^ p := pow_lt_pow_left₀ hlt hB hp_pos
    _ = ((2 : ℝ) ^ (p : ℝ)) ^ α := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ α) p, ← Real.rpow_mul (by norm_num), mul_comm,
        Real.rpow_mul (by norm_num)]
    _ ≤ (Real.logb 2 (Δ₀ : ℝ)) ^ α := Real.rpow_le_rpow (by positivity) h2p_le hα

private lemma pow_numRetriSteps_le_of_lt_two_rpow {B α : ℝ} (hB : 0 ≤ B) (hα : 0 ≤ α)
    (hlt : B < (2 : ℝ) ^ α) {Δ₀ : ℕ} (hΔ : 2 ≤ Δ₀) :
    B ^ numRetriSteps Δ₀ ≤ (Real.logb 2 (Δ₀ : ℝ)) ^ α := by
  by_cases h9 : Δ₀ ≤ 9
  · simp only [numRetriSteps, h9, ↓reduceIte, pow_zero]
    have h1 : 1 ≤ Real.logb 2 (Δ₀ : ℝ) := by
      rw [show (1 : ℝ) = Real.logb 2 2 from (Real.logb_self_eq_one (by norm_num)).symm]
      exact Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) (by exact_mod_cast hΔ)
    exact Real.one_le_rpow h1 hα
  · exact (pow_numRetriSteps_lt_of_lt_two_rpow hB hα hlt (by omega)).le

/-- Strict treewidth-factor bound $36^{p(\Delta_0)} < (\log_2 \Delta_0)^{5.17}$ for
$\Delta_0 \ge 10$ (`retriangulate.tex`, line 188). -/
theorem thirty_six_pow_numRetriSteps_lt {Δ₀ : ℕ} (hΔ : 10 ≤ Δ₀) :
    (36 : ℝ) ^ numRetriSteps Δ₀ < (Real.logb 2 (Δ₀ : ℝ)) ^ (5.17 : ℝ) :=
  pow_numRetriSteps_lt_of_lt_two_rpow (by norm_num) (by norm_num)
    thirty_six_lt_two_rpow_five_point_one_seven hΔ

/-- Treewidth-factor bound $36^{p(\Delta_0)} \le (\log_2 \Delta_0)^{5.17}$ for all $\Delta_0 \ge 2$
(`retriangulate.tex`, line 188). -/
theorem thirty_six_pow_numRetriSteps_le {Δ₀ : ℕ} (hΔ : 2 ≤ Δ₀) :
    (36 : ℝ) ^ numRetriSteps Δ₀ ≤ (Real.logb 2 (Δ₀ : ℝ)) ^ (5.17 : ℝ) :=
  pow_numRetriSteps_le_of_lt_two_rpow (by norm_num) (by norm_num)
    thirty_six_lt_two_rpow_five_point_one_seven hΔ

/-- Dominant-eigenvalue growth bound $\lambda_{\max}^{p(\Delta_0)} \le (\log_2 \Delta_0)^{5.48}$ for
all $\Delta_0 \ge 2$. -/
theorem dominantEigenvalue_pow_numRetriSteps_le {Δ₀ : ℕ} (hΔ : 2 ≤ Δ₀) :
    retriDominantEigenvalue ^ numRetriSteps Δ₀ ≤ (Real.logb 2 (Δ₀ : ℝ)) ^ (5.48 : ℝ) :=
  pow_numRetriSteps_le_of_lt_two_rpow
    (by linarith [retriDominantEigenvalue_bounds.1, Real.sqrt_nonneg 6]) (by norm_num)
    retriDominantEigenvalue_lt_two_rpow hΔ

/-- Trace-eigenvalue growth bound $(34 + 5\sqrt{6})^{p(\Delta_0)} \le (\log_2 \Delta_0)^{5.54}$ for
all $\Delta_0 \ge 2$. -/
theorem traceLambda_pow_numRetriSteps_le {Δ₀ : ℕ} (hΔ : 2 ≤ Δ₀) :
    (34 + 5 * Real.sqrt 6) ^ numRetriSteps Δ₀ ≤ (Real.logb 2 (Δ₀ : ℝ)) ^ (5.54 : ℝ) :=
  pow_numRetriSteps_le_of_lt_two_rpow (by linarith [Real.sqrt_nonneg 6]) (by norm_num)
    traceLambda_lt_two_rpow hΔ

end Papers.arxiv_2512_05779
