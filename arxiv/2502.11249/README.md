# Hadamard's Lemma in Separable Hilbert Spaces (`arXiv:2502.11249`)

Lean 4 formalization of Arian Bërdëllima, *Hadamard's lemma in separable Hilbert spaces*
(`arXiv:2502.11249`), proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Formalization Notes

### 1. Omitted $j = 0$ Vanishing Hypothesis in Theorem `c:vanishin-on-subspaces`

- **Source location**: `Hadamard_Lemma.tex`, Section 4.2, Theorem
  `c:vanishin-on-subspaces` (line 296), `arXiv:2502.11249`.
- **Note**: The theorem statement assumes that $f : \mathcal{H} \to \mathbb{R}$
  is smooth and that $\nabla^j f$ vanishes on every subspace
  $S_j = \mathrm{span}\{u_{n_1}, \dots, u_{n_j}\}$ for $1 \le j \le k$, omitting the
  $j = 0$ condition $f(0) = 0$ (as well as $f = 0$ on $\mathrm{span}\{u_n\}$ for
  $k \ge 1$, which is explicitly invoked in the proof at line 317: *"Because $f$ vanishes on
  every subspace $S_1 = \mathrm{span}\{u_n\}$, then it vanishes in particular at $x = 0$"*).
  Without $f(0) = 0$, any nonzero constant function $f(x) = c \neq 0$ satisfies $\nabla^j f = 0$
  everywhere on $\mathcal{H}$ for all $j \ge 1$, while $f(0) = c \neq 0$ contradicts the
  conclusion $f(x) = \sum_{|\alpha_i|=k+1} x_i^{\alpha_i} g_{\alpha_i}(x)$, which vanishes at
  $x = 0$.
- **Lean counterexample**: `Papers.arxiv_2502_11249.vanishing_on_subspaces_counterexample` in
  `Papers/arxiv_2502_11249/Vanishing.lean` proves that the constant function $f(x) = 1$ on
  $\ell^2(\mathbb{N}, \mathbb{R})$ is $C^\infty$ and satisfies $\nabla^j f(y) = 0$ on every
  subspace $S_j$ for all $1 \le j \le k$, yet $f(0) = 1 \neq 0$.
- **Amended formalization**: `Papers.arxiv_2502_11249.vanishing_on_subspaces` in
  `Papers/arxiv_2502_11249/Vanishing.lean` includes the explicit hypotheses `f 0 = 0` and
  `1 ≤ k → ∀ n t, f (t • b n) = 0` matching the proof in the preprint.

## Source & Attribution

- **Title**: *Hadamard's lemma in separable Hilbert spaces*
- **Author(s)**: Arian Bërdëllima
- **Copyright**: Copyright © 2025 Arian Bërdëllima (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.11249 (`arXiv:2502.11249`); arXiv math.FA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Mathematical Overview

All definitions, theorems, corollaries, and dual-number remarks in Sections 2–4 of
`Hadamard_Lemma.tex` (`arXiv:2502.11249`) are formalized on real Hilbert spaces `H` equipped with a
countable orthonormal basis `b : HilbertBasis ℕ ℝ H` (`Mathlib.Analysis.InnerProductSpace.l2Space`)
and dual spaces `DualNumber ℝ` / `TrivSqZeroExt H H` (`Mathlib.Algebra.DualNumber`) under standard
Lean axioms:

1. **Hadamard's Lemma (`Papers.arxiv_2502_11249.hadamard_lemma`, `hadamard_lemma_finDim`)**: For
   any $C^\infty$ scalar function $f : H \to \mathbb{R}$ on an open star-convex neighborhood $U$
   of $a \in H$, the Bochner integral $g(x) = \int_0^1 \nabla f(a + t(x - a))\,dt$ is both Fréchet
   $C^\infty$ and coordinatewise $C^\infty$ on $U$, satisfying $f(x) = f(a) + \langle g(x), x - a \rangle$
   and the unconditionally convergent series
   $f(x) - f(a) = \sum_{k=0}^\infty \langle x - a, u_k \rangle \langle g(x), u_k \rangle$ (as well
   as the finite-dimensional case `hadamard_lemma_finDim`).
2. **Taylor Expansion (`Papers.arxiv_2502_11249.taylor_expansion`)**: Iterating integration by
   parts yields the order-$n$ Taylor formula with smooth $(n+1)$-multilinear remainder
   $G(x) = \frac{1}{n!} \int_0^1 (1 - t)^n D^{n+1} f(a + t(x - a))\,dt$ and its unconditionally
   convergent iterated orthonormal-basis series expansion.
3. **Vanishing Representations (`Papers.arxiv_2502_11249.vanishing_on_subspaces`,
   `vanishing_on_axis`, `sum_two_functions_vanishing`)**:
   - Functions vanishing at $0$, on every coordinate axis $\mathrm{span}\{u_n\}$, and with
     $\nabla^j f = 0$ on every $j$-dimensional basis subspace for $1 \le j \le k$ admit the
     $(k+1)$-fold coordinate factorization (with the omitted $j = 0$ condition documented in
     `## Formalization Notes`).
   - Smooth functions vanishing at two distinct points $y \neq z$ factor as
     $f(x) = \sum_{m=0}^\infty g_m(x) h_m(x)$ with $g_m(y) = h_m(z) = 0$ for all $m \in \mathbb{N}$,
     constructed via a Householder linear equivalence mapping $u_0 \mapsto (y - z) / \|y - z\|$.
4. **Infinitesimal Analysis (`Papers.arxiv_2502_11249.infinitesimal_order_eval`,
   `infinitesimal_diff_rules`, `dualEval_mul`, `dualEval_one`)**: Evaluates smooth functions on
   $\mathcal{H}[\varepsilon] = \mathrm{TrivSqZeroExt} H H$ via
   $\Psi(f)(x + \varepsilon y) = f(x) + \varepsilon \langle \nabla f(x), y \rangle \in \mathbb{R}[\varepsilon]$,
   derives the constant, scalar, sum, and product rules for $\nabla f(x)$, and verifies that
   $\Psi$ preserves addition, scalar multiplication, multiplication, and $1$.

## Section-to-Module Mapping

| Source Section (`Hadamard_Lemma.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (`Preliminaries`) | `Papers/arxiv_2502_11249/Defs.lean` | `coord`, `IsCoordSmoothOn`, `exists_isOpen_nhds_starConvex_tube`, `hasDerivAt_iteratedFDeriv_apply_line` |
| Section 1 (`th:Hadamard-lemma`) & Section 3 (`th:Hadamard-lemma-2`) | `Papers/arxiv_2502_11249/Hadamard.lean` | `hadamardIntegral`, `hadamardCoordIntegral`, `hadamard_lemma`, `hadamard_lemma_finDim` |
| Section 4.1 (`Taylor series expansion`, Theorem `th:Taylor-expansion`) | `Papers/arxiv_2502_11249/Taylor.lean` | `iteratedCoordTSum`, `IteratedCoordSummable`, `taylorRemainderMap`, `taylor_expansion` |
| Section 4.2 (`Certain representations of a smooth function`, Theorems `c:vanishin-on-subspaces`, `c:vanishin-on-axis`, `th:sum-two-fnct`) | `Papers/arxiv_2502_11249/Vanishing.lean` | `vanishing_on_subspaces`, `vanishing_on_subspaces_counterexample`, `vanishing_on_axis`, `householderLinearEquiv`, `sum_two_functions_vanishing` |
| Section 4.3 (`Infinitesimal analysis`, Theorem `th:infinitesimal-rules` & Remarks) | `Papers/arxiv_2502_11249/Infinitesimal.lean` | `DualHilbert`, `dualEval`, `infinitesimal_order_eval`, `infinitesimal_diff_rules`, `dualEval_mul`, `dualEval_one`, `ell2Nat_nonvacuity_check` |
| Root export | `Papers/arxiv_2502_11249.lean` | Re-exports all modules above |
