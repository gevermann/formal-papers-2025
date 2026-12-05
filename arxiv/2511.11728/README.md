# Monotonicity of Solutions to Second-Order Linear Difference Equations with Constant Coefficients

Lean 4 formalization of Yoshiaki Goto and Genki Shibukawa, *Monotonicity of solutions to second order linear difference equations with constant coefficients* (`arXiv:2511.11728v1`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All items below refer to the compiled LaTeX source `GS_monotone.tex` of Yoshiaki Goto and Genki Shibukawa, *Monotonicity of solutions to second order linear difference equations with constant coefficients* (`arXiv:2511.11728v1`). Each discrepancy is documented with a compiling Lean counterexample satisfying all standing assumptions of the paper (`a * b ≠ 0` and `(c₀, c₁) ≠ (0, 0)`), together with the sharp repaired equivalence.

### 1. Pure Geometric Eigenmodes in Theorem 1.3 and Theorem 1.5

- **Source location**: `GS_monotone.tex`, Section 1, Theorem 1.3 (lines 336–354) and Theorem 1.5 (lines 369–398); Section 3, proof cases `(a1)`–`(b3)` (lines 691–767).
- **Note**: Theorem 1.3 states that $a_n \le a_{n+1}$ holds for sufficiently large $n$ if and only if $a^2 - 4b \ge 0$ and either
  1. $1 \neq \alpha_+ > 0$, $a > 0$, and $(\alpha_+ - 1)(c_1 - c_0 \alpha_-) > 0$, or
  2. $\alpha_+ = 1$ and $a_0 \le a_1 \le a_2$.

  In proof cases `(a1)`, `(a3)`, `(b1)`, and `(b3)`, the argument divides out or compares against the $\alpha_+$-mode coefficient $c_1 - c_0 \alpha_-$, implicitly assuming $c_1 - c_0 \alpha_- \neq 0$, and in `(a2)`/`(b2)` it implicitly assumes $c_1 - c_0 \alpha_+ \neq 0$. When the initial data select a pure geometric eigenmode $a_n = c_0 \lambda^n$ ($\lambda \in \{\alpha_+, \alpha_-\}$ with $\lambda > 0$, $c_1 = c_0 \lambda$, and $c_0(\lambda - 1) \ge 0$), we have $a_{n+1} - a_n = c_0(\lambda - 1)\lambda^n \ge 0$ for every $n \ge 0$ even when $c_1 = c_0 \alpha_-$ or $a < 0$.
- **Lean counterexamples and repair** (`Papers/arxiv_2511_11728/MonotoneOne.lean`):
  - `errata_thm1_1_counterexample_constant`: $(a, b, c_0, c_1) = (3, 2, 1, 1)$ gives $\alpha_+ = 2$, $\alpha_- = 1$, $c_1 = c_0 \alpha_-$, and $a_n = 1$ for all $n \ge 0$ (satisfying $a_n \le a_{n+1}$ while failing both paper conditions).
  - `errata_thm1_1_counterexample_alphaMinus`: $(a, b, c_0, c_1) = (3/4, 1/8, -1, -1/4)$ gives $\alpha_+ = 1/2$, $\alpha_- = 1/4$, $c_1 = c_0 \alpha_-$, and $a_n = -4^{-n}$, which is strictly increasing for all $n \ge 0$ while $(\alpha_+ - 1)(c_1 - c_0 \alpha_-) = 0$.
  - `errata_thm1_1_counterexample_neg_a`: $(a, b, c_0, c_1) = (-3/2, -1, -1, -1/2)$ gives $a = -3/2 < 0$, $\alpha_+ = 1/2$, $c_1 = c_0 \alpha_+$, and $a_n = -2^{-n}$, which is strictly increasing for all $n \ge 0$.
  - Sharp repaired equivalences: `eventually_monotone_prop1_iff` and `monotone_prop1_from_iff` (disjoining the two pure geometric eigenmode branches; the paper's sufficient condition is also recorded in `eventually_monotone_prop1_of_paper_cond`).

### 2. Index $n = -1$ in the $k = 0$ Specialization of Theorem 1.5 (Eq. (1.14)–(1.15))

- **Source location**: `GS_monotone.tex`, Section 1, Theorem 1.5, Eq. (1.14)–(1.15) (lines 387–398).
- **Note**: Setting $k = 0$ in `a_n ≤ a_{n+1} (n ≥ k - 1)` yields $a_n \le a_{n+1}$ for all $n \ge -1$ (i.e., $a_{-1} \le a_0$ together with $a_n \le a_{n+1}$ for all $n \ge 0$). Lines 387–398 state the conclusion for "any non-negative integer $n$" while retaining $a_{-1} \le a_0 \le a_1$ on the right-hand side; however, $a_n \le a_{n+1}$ for all $n \ge 0$ alone does not imply $a_{-1} \le a_0$.
- **Lean counterexample and repair** (`Papers/arxiv_2511_11728/MonotoneOne.lean`):
  - `errata_thm1_3_nat_neg_one_counterexample`: $(a, b, c_0, c_1) = (1, -2, 0, 1)$ satisfies $a_n \le a_{n+1}$ for every $n \ge 0$ ($0, 1, 1, 3, 5, \dots$), while $a_{-1} = (a c_0 - c_1)/b = 1/2 > 0 = a_0$.
  - Sharp repaired equivalence: `monotone_prop1_nat_iff` (quantifying over $n \ge -1$, equivalently $a_{-1} \le a_0 \wedge \forall n \in \mathbb{N},\, a_n \le a_{n+1}$).

### 3. Degenerate Eigenmode $c_1 = c_0 \alpha$ in Theorem 1.8

- **Source location**: `GS_monotone.tex`, Section 1, Theorem 1.8 (lines 440–453); Section 3, Eq. (3.14) (lines 1219–1235).
- **Note**: Theorem 1.8 states that $|a_n \alpha - a_{n+1}| \ge |a_{n+1} \alpha - a_{n+2}|$ holds for all $n \ge 0$ if and only if $|\beta| \le 1$. Eq. (3.14) shows $|a_n \alpha - a_{n+1}| - |a_{n+1} \alpha - a_{n+2}| = |c_1 - c_0 \alpha| |\beta|^n (1 - |\beta|)$. When $c_1 = c_0 \alpha$ (the $\alpha$-eigenmode $a_n = c_0 \alpha^n$), both sides vanish identically for all $n \ge 0$ even if $|\beta| > 1$. (When quantified over all initial values $(c_0, c_1)$, as stated in Remark 3.7 line 1259, $|\beta| \le 1$ is indeed necessary and sufficient.)
- **Lean counterexample and repair** (`Papers/arxiv_2511_11728/MonotoneTwoThree.lean`):
  - `errata_thm1_6_counterexample`: $(a, b, c_0, c_1) = (5, 6, 1, 3)$ has $\alpha = 3$, $\beta = 2$ ($|\beta| = 2 > 1$), and $a_n = 3^n$, so $|a_n \alpha - a_{n+1}| = 0$ for all $n \ge 0$.
  - Sharp repaired equivalences: `monotone_prop3_iff` (characterizing fixed $(c_0, c_1) \neq (0, 0)$ via $c_1 = c_0 \alpha \vee \|\beta\| \le 1$) and `monotone_prop3_forall_init_iff` (characterizing universal quantification over $(c_0, c_1)$ via $\|\beta\| \le 1$).

### 4. Real-Discriminant and Positive-Trace Hypotheses in Remark 3.7

- **Source location**: `GS_monotone.tex`, Section 3, Remark 3.7 (lines 1252–1261).
- **Note**: Remark 3.7 assumes $a, b \in \mathbb{Z}$ with $x^2 - ax + b$ irreducible over $\mathbb{Z}$ and states that $|\beta| \le 1$ is equivalent to $\beta \neq 0$ and $|\beta| < 1$ and implies $\alpha > 1$ is a Pisot number. Without assuming $a^2 - 4b \ge 0$ and $a > 0$, $|\beta| \le 1$ also permits complex-conjugate roots ($a^2 - 4b < 0$, where $|\alpha| = |\beta| = \sqrt{b} \le 1$ and $\alpha \notin \mathbb{R}$) and negative dominant roots ($a < 0$, where $\alpha < -1$).
- **Lean counterexamples and repair** (`Papers/arxiv_2511_11728/MonotoneTwoThree.lean`):
  - `errata_rmk3_5_counterexample_complex`: $(a, b) = (1, 1)$ has $x^2 - x + 1$ irreducible over $\mathbb{Z}$ and $\|\beta\| = 1 \le 1$, but $a^2 - 4b = -3 < 0$ and $\alpha \notin \mathbb{R}$.
  - `errata_rmk3_5_counterexample_neg`: $(a, b) = (-3, 1)$ has $x^2 + 3x + 1$ irreducible over $\mathbb{Z}$, $a^2 - 4b = 5 > 0$, and $|\beta| = (3 - \sqrt{5})/2 < 1$, but $\alpha = (-3 - \sqrt{5})/2 < -1 < 1$ is not a Pisot number.
  - Sharp repaired equivalences: `pisot_quadratic_char_iff` and `pisot_quadratic_subRoot_le_one_iff` (adding $0 \le a^2 - 4b$ and $0 < a$).

## Source & Attribution

- **Title**: *Monotonicity of solutions to second order linear difference equations with constant coefficients*
- **Author(s)**: Yoshiaki Goto, Genki Shibukawa
- **Copyright**: Copyright © 2025 Yoshiaki Goto, Genki Shibukawa (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.11728 (`arXiv:2511.11728v1`); arXiv math.GM (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all definitions, examples, remarks, lemmas, propositions, theorems, and corollaries in Sections 1–4 of `GS_monotone.tex` (`arXiv:2511.11728v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms:

- **Section 1 (Introduction)**: Two-variable complete homogeneous symmetric polynomials $h_n(x, y)$ and power sum symmetric polynomials $p_n(x, y)$; trigonometric realizations $-2\cos(4\pi/5) = \varphi$ and $-2\cos(2\pi/5) = \psi$; monotone properties 1–3 for Fibonacci and Lucas numbers; first-order difference equations; two-sided second-order difference equations $a_{n+2} - a a_{n+1} + b a_n = 0$ ($ab \neq 0$); characteristic roots $\alpha_{\pm}$ and modulus-ordered roots $\alpha, \beta$ ($|\alpha| \ge |\beta|$); introductory counterexamples (Example 1.1 and Example 1.2).
- **Section 2 (Preliminaries)**: Modulus differences $|\alpha_+| - |\alpha_-|$ (Lemma 2.1); symmetric-polynomial, Binet, and parabolic closed-form formulas for $a_n$ (Lemma 2.2); finite-zero nonvanishing of $a_n$ for $c_0 c_1 \neq 0$ and $a^2 - 4b \ge 0$ (Lemma 2.3); convergence criterion for $a_{n+1}/a_n$ (Lemma 2.4).
- **Sections 1 & 3 (Main Theorems & Remarks)**:
  - Eventual monotone property 1 (Theorem 1.3) and monotone property 1 from $n \ge k - 1$ (Theorem 1.5), sharpened to include pure geometric eigenmodes $c_1 = c_0 \alpha_{\pm}$ (see `## Formalization Notes`).
  - Monotone property 1 for special values of $h_n(x, y)$ with $a_{-1} = 0, a_0 \neq 0$ (Corollary 1.6) and the Hartman–Wintner sufficient condition $a - 1 - b > 0, b > 0$ (Remark 3.1).
  - Eventual monotone property 2 (Theorem 1.4), global monotone property 2 for $a_{-1} = 0, a_0 \neq 0$ (Theorem 1.7), non-sufficiency of $|\beta c_0 / c_1| \le 1$ for general initial values (Remark 3.3), and translation to difference Riccati orbits $b_{n+1} = (a b_n - b)/b_n$ (Remark 3.5).
  - Global monotone property 3 (Theorem 1.8), sharpened to account for the eigenmode $c_1 = c_0 \alpha$, and Pisot number characterization for irreducible quadratic polynomials over $\mathbb{Z}$ (Remark 3.7; see `## Formalization Notes`).
- **Section 4 (Monotonicity Domains & Fibonacci Characterization)**: Root-coordinate and coefficient-coordinate domains $D_i, D_i'$ ($i = 1, 2, 3$) and their intersections $D, D'$ (Remarks 3.2, 3.4, 3.8 and Proposition 4.1); implication from monotone properties 1 and 3 to monotone property 2 (Remark 3.6); irreducibility criterion $b \neq -a - 1, 0, a - 1$ on $\mathbb{Z}^2 \cap D'$ (Lemma 4.2); small-$a$ enumerations ($a = 1, 2, 3$); and topological boundary characterization $\{(a, b) \in \mathbb{Z}^2 \cap \partial D' \mid x^2 - ax + b \text{ irreducible over } \mathbb{Z}\} = \{(1, -1)\}$ identifying the Fibonacci recurrence.

## Module Map

- `Papers/arxiv_2511_11728.lean` — Top-level entry point re-exporting all modules of the formalization.
- `Papers/arxiv_2511_11728/Setup.lean` — Symmetric polynomials (`completeHomog2`, `powerSum2`), Fibonacci and Lucas identities, first-order and second-order sequences (`seq`, `seqZ`), characteristic roots (`alphaPlus`, `alphaMinus`, `domRoot`, `subRoot`, `domRootR`, `subRootR`), and Examples 1.1–1.2.
- `Papers/arxiv_2511_11728/Preliminaries.lean` — Lemmas 2.1–2.4 (root modulus inequalities, Binet/parabolic/symmetric-polynomial formulas, finite-zero nonvanishing, ratio convergence).
- `Papers/arxiv_2511_11728/MonotoneOne.lean` — Theorems 1.3 and 1.5, Corollary 1.6, Remark 3.1, and counterexamples for omitted geometric eigenmodes and index $n = -1$.
- `Papers/arxiv_2511_11728/MonotoneTwoThree.lean` — Theorems 1.4, 1.7, and 1.8, Remarks 3.3, 3.5, and 3.7 (difference Riccati orbits and Pisot numbers), and counterexamples.
- `Papers/arxiv_2511_11728/DomainsFibonacci.lean` — Domains $D_i, D_i', D, D'$, Remarks 3.2, 3.4, 3.6, and 3.8, Proposition 4.1, Lemma 4.2, and the `frontier` boundary characterization of the Fibonacci recurrence.
