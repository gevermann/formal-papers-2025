# Formalization of `arXiv:2502.06479`

Lean 4 formalization of Ville Rinne, Yury Nikulin, and Marko M. Mäkelä, *"On invex functions with same $\eta$ in single- and multivalued nonsmooth optimization with Clarke's subdifferential"* (`arXiv:2502.06479`).

## Formalization Notes

The notes below record mathematical inaccuracies identified in the compiled LaTeX source (`main.tex`) of Ville Rinne, Yury Nikulin, and Marko M. Mäkelä, *"On invex functions with same $\eta$ in single- and multivalued nonsmooth optimization with Clarke's subdifferential"* (`arXiv:2502.06479`), together with their formal counterexamples and amended statements in Lean 4.

### 1. Nonzero Constraint in Gale's Lemma of the Alternative (Section 4, Lemma `\ref{Gale's lemma of alternative for linear inequalities}`, lines 336–346)

- **Original statement**: For an $m \times n$ matrix $A$ and $\boldsymbol{b} \in \mathbb{R}^m$, exactly one of the following two linear systems has a solution:
  1. $A\boldsymbol{x} \le \boldsymbol{b}$ has a solution $\boldsymbol{x} \in \mathbb{R}^n \setminus \{\boldsymbol{0}\}$;
  2. $A^T\boldsymbol{\lambda} = \boldsymbol{0}$, $\boldsymbol{b}^T\boldsymbol{\lambda} = -1$ has a solution $\boldsymbol{\lambda} \in \mathbb{R}^m_{\ge 0}$.
- **Mathematical issue**: Requiring $\boldsymbol{x} \neq \boldsymbol{0}$ in system (1) breaks mutual exclusivity when $\boldsymbol{b} \ge \boldsymbol{0}$ and $\ker(A) = \{\boldsymbol{0}\}$. For $A = \begin{pmatrix} 1 \\ -1 \end{pmatrix}$ ($2 \times 1$) and $\boldsymbol{b} = \boldsymbol{0}$, system (1) forces $x_1 \le 0$ and $-x_1 \le 0$, hence $\boldsymbol{x} = \boldsymbol{0}$, so no nonzero solution exists; simultaneously, system (2) requires $\boldsymbol{0}^T\boldsymbol{\lambda} = -1$, which is impossible. Moreover, the proof of Theorem `\ref{4.2}` (line 364) applies Gale's lemma to construct $\boldsymbol{\eta}(\boldsymbol{x}; \boldsymbol{u})$ without excluding $\boldsymbol{\eta}(\boldsymbol{x}; \boldsymbol{u}) = \boldsymbol{0}$ (which is needed whenever $\boldsymbol{x} = \boldsymbol{u}$).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2502_06479.errata_gale_nonzero_counterexample` in [`Papers/arxiv_2502_06479/MainResults.lean`](Papers/arxiv_2502_06479/MainResults.lean).
  - Amended theorem: `Papers.arxiv_2502_06479.gale_alternative` in [`Papers/arxiv_2502_06479/Alternatives.lean`](Papers/arxiv_2502_06479/Alternatives.lean), stating the alternative over all $\boldsymbol{x} \in \mathbb{R}^n$ without the constraint $\boldsymbol{x} \neq \boldsymbol{0}$.

### 2. Nonzero Constraint in Gordan's Lemma of the Alternative B (Section 3, Lemma `\ref{Gordan's lemma of alternative B}`, lines 311–319)

- **Original statement**: For an $m \times n$ matrix $A$, exactly one of the following two systems has a solution:
  1. $A\boldsymbol{x} \le \boldsymbol{0}$ has a solution $\boldsymbol{x} \in \mathbb{R}^n \setminus \{\boldsymbol{0}\}$;
  2. $A^T\boldsymbol{\lambda} = \boldsymbol{0}$ has a solution $\boldsymbol{\lambda} \in \mathbb{R}^m_{>0}$.
- **Mathematical issue**: Whenever $\ker(A) \neq \{\boldsymbol{0}\}$ and a strictly positive $\boldsymbol{\lambda} > \boldsymbol{0}$ satisfies $A^T\boldsymbol{\lambda} = \boldsymbol{0}$, both systems are simultaneously solvable because any nonzero $\boldsymbol{x} \in \ker(A)$ satisfies $A\boldsymbol{x} = \boldsymbol{0} \le \boldsymbol{0}$. For $A = \begin{pmatrix} 1 & 0 \\ -1 & 0 \end{pmatrix}$ ($2 \times 2$), $\boldsymbol{x} = (0, 1)^T \neq \boldsymbol{0}$ solves (1) while $\boldsymbol{\lambda} = (1, 1)^T > \boldsymbol{0}$ solves (2).
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2502_06479.errata_gordan_b_nonzero_counterexample` in [`Papers/arxiv_2502_06479/MainResults.lean`](Papers/arxiv_2502_06479/MainResults.lean).
  - Amended theorem: `Papers.arxiv_2502_06479.gordan_alternative_b` in [`Papers/arxiv_2502_06479/Alternatives.lean`](Papers/arxiv_2502_06479/Alternatives.lean), replacing (1) by the nontrivial homogeneous inequality $A\boldsymbol{x} \le \boldsymbol{0}$ with $A\boldsymbol{x} \neq \boldsymbol{0}$ (equivalently, $\boldsymbol{x} \notin \ker(A)$).

### 3. Subgradient Quantifier in Necessity for Weak Pareto Optimality (Section 3, Theorem `\ref{thmVinv}`, lines 286–291)

- **Original statement**: Under V-invexity of $\boldsymbol{F} = (f_1, \dots, f_p)^T$ and closedness of the cones $K_{\boldsymbol{x}}(\boldsymbol{u})$, $\boldsymbol{u}$ is weakly Pareto optimal if and only if *for all* subgradient tuples $\boldsymbol{\xi} = (\boldsymbol{\xi}^1, \dots, \boldsymbol{\xi}^p)$ with $\boldsymbol{\xi}^i \in \partial f_i(\boldsymbol{u})$, there exists $\boldsymbol{\lambda} \in \mathbb{R}^p_{\ge 0} \setminus \{\boldsymbol{0}\}$ such that $\sum_{i=1}^p \lambda_i \boldsymbol{\xi}^i = \boldsymbol{0}$.
- **Mathematical issue**: While the sufficiency direction ($\Leftarrow$) holds with universal quantification over $\boldsymbol{\xi}^i \in \partial f_i(\boldsymbol{u})$, the necessity direction ($\Rightarrow$) holds only *existentially* (for *some* choice of $\boldsymbol{\xi}^i \in \partial f_i(\boldsymbol{u})$, obtained by applying a separation/alternative argument to the convex hull of $\bigcup_{i=1}^p \partial f_i(\boldsymbol{u})$). For the convex (hence V-invex) pair $f_0(x) = x$, $f_1(x) = |x|$ on $\mathbb{R}$, the point $u = 0$ is weakly Pareto optimal, yet choosing $\xi^0 = 1 \in \partial f_0(0)$ and $\xi^1 = 1 \in \partial f_1(0)$ yields $\lambda_0 + \lambda_1 = 0$ with $\lambda_0, \lambda_1 \ge 0$, which has no nonzero solution.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2502_06479.errata_thmVinv_forall_subgrad_counterexample` in [`Papers/arxiv_2502_06479/MainResults.lean`](Papers/arxiv_2502_06479/MainResults.lean).
  - Amended theorems: `Papers.arxiv_2502_06479.isWeaklyEfficient_of_forall_clarkeGradSubdiff_multiplier` (sufficiency) and `Papers.arxiv_2502_06479.exists_clarkeGradSubdiff_multiplier_of_isWeaklyEfficient` (existential necessity) in [`Papers/arxiv_2502_06479/Invexity.lean`](Papers/arxiv_2502_06479/Invexity.lean).

### 4. Necessity of Strictly Positive Multipliers for Pareto Optimality (Section 3, Theorem `\ref{thmVinvpar}`, lines 324–328)

- **Original statement**: Under the same assumptions as Theorem `\ref{thmVinv}`, $\boldsymbol{u}$ is Pareto optimal if and only if *for all* $\boldsymbol{\xi}^i \in \partial f_i(\boldsymbol{u})$, there exists a *strictly positive* multiplier vector $\boldsymbol{\lambda} \in \mathbb{R}^p_{>0}$ such that $\sum_{i=1}^p \lambda_i \boldsymbol{\xi}^i = \boldsymbol{0}$.
- **Mathematical issue**: In addition to the $\forall \boldsymbol{\xi}$ vs. $\exists \boldsymbol{\xi}$ quantifier issue inherited from Theorem `\ref{thmVinv}` and Lemma `\ref{Gordan's lemma of alternative B}`, a Pareto optimal point $\boldsymbol{u}$ of a V-invex map need not admit strictly positive multipliers $\boldsymbol{\lambda} \in \mathbb{R}^p_{>0}$ even in the smooth convex case. For $f_0(x) = x^2$ and $f_1(x) = (x - 1)^2$ on $\mathbb{R}$, $u = 0$ is Pareto optimal (since $f_0(x) \le f_0(0) = 0$ forces $x = 0$), whereas $\partial f_0(0) = \{0\}$ and $\partial f_1(0) = \{-2\}$, so $\lambda_0 \cdot 0 + \lambda_1 (-2) = 0$ forces $\lambda_1 = 0$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2502_06479.errata_thmVinvpar_pos_multiplier_counterexample` in [`Papers/arxiv_2502_06479/MainResults.lean`](Papers/arxiv_2502_06479/MainResults.lean).
  - Amended theorem: `Papers.arxiv_2502_06479.isEfficient_of_forall_clarkeGradSubdiff_pos_multiplier` (sufficiency) in [`Papers/arxiv_2502_06479/Invexity.lean`](Papers/arxiv_2502_06479/Invexity.lean), paired with `exists_clarkeGradSubdiff_multiplier_of_isWeaklyEfficient` for necessary nonzero nonnegative multipliers at Pareto optimal points.

## Source & Attribution

- **Title**: *On invex functions with same {\eta} in single and multivalued nonsmooth optimization with Clarke's subdifferential*
- **Author(s)**: Ville Rinne, Yury Nikulin, Marko Mäkelä
- **Copyright**: Copyright © 2025 Ville Rinne, Yury Nikulin, Marko Mäkelä (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.06479 (`arXiv:2502.06479`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

The paper studies when a finite family of smooth or locally Lipschitz functions $f_1, \dots, f_p : \mathbb{R}^n \to \mathbb{R}$ admits a **common** invexity kernel $\eta(x, u)$ (or common V-invexity kernel with positive weight functions $\beta_1, \dots, \beta_p$), generalizing Legaz, Sach, and Volle's characterization for differentiable functions to nonsmooth locally Lipschitz functions using Clarke's generalized directional derivative and subdifferential.

All definitions, lemmas, propositions, theorems, remarks, and counterexamples in `main.tex` are formalized inside `namespace Papers.arxiv_2502_06479` on canonical `Mathlib` and `PaperLib` carriers (`EuclideanSpace ℝ (Fin n)`, finite-dimensional real Hilbert spaces `H`, `VariationalAnalysis.clarkeDirDeriv`, `VariationalAnalysis.clarkeGradSubdiff`, `VariationalAnalysis.IsClarkeRegularAt`, `Multiobjective.IsEfficient`, `Multiobjective.IsWeaklyEfficient`). Every declaration compiles under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms.

## Module Map

- [`Papers/arxiv_2502_06479.lean`](Papers/arxiv_2502_06479/) — Top-level barrel module importing all five submodules.
- [`Papers/arxiv_2502_06479/Preliminaries.lean`](Papers/arxiv_2502_06479/Preliminaries.lean) — Section 2 definitions and bridges: ball-neighborhood and global Lipschitz continuity, componentwise local Lipschitz continuity, `inf`-`sup` formula for Clarke's directional derivative, symmetry/convexity/smooth-singleton properties of Clarke's subdifferential, and row-wise generalized Jacobian matrix sets.
- [`Papers/arxiv_2502_06479/Alternatives.lean`](Papers/arxiv_2502_06479/Alternatives.lean) — Weak sequential continuity, closed convex cones in finite dimensions, cone-convexity and cone-sublinearity, Craven and Glover's theorem of the alternative, Gordan's theorems of the alternative (versions A and B), and Gale's theorem of the alternative.
- [`Papers/arxiv_2502_06479/Invexity.lean`](Papers/arxiv_2502_06479/Invexity.lean) — Section 3 Clarke invexity (`IsClarkeInvexWith`, `IsClarkeInvex`), epigraphical tangent cone $K_x(u)$, nonsmooth lemma of the alternative, Reiland's characterization of invexity via stationarity, Pareto and weak Pareto optimality equivalence bridges, V-invexity (`IsVInvexWith`, `IsVInvex`), and sufficient/necessary optimality conditions for V-invex vector optimization problems.
- [`Papers/arxiv_2502_06479/Counterexample.lean`](Papers/arxiv_2502_06479/Counterexample.lean) — Section 4 Example 4.7, proving that $f_1(x) = x\sin(\ln x) + x\cos(\ln x) + 5x$ ($x > 0$), $f_1(x) = 6x$ ($x \le 0$) and $f_2(x) = 3|x|$ are globally Lipschitz with $\partial f_1(0) = [3, 7]$, $\partial f_2(0) = [-3, 3]$, satisfy stationarity-implies-global-optimality for every $\lambda_1, \lambda_2 \ge 0$, yet share no common invexity kernel $\eta$.
- [`Papers/arxiv_2502_06479/MainResults.lean`](Papers/arxiv_2502_06479/MainResults.lean) — Section 4 smooth common-kernel equivalence (`Theorem \ref{4.2}`), Clarke subdifferential weighted sum rules, Clarke-regular and non-regular nonsmooth characterizations (`\label{subdifeq}`, `\label{l1}`–`\label{l3}`), the main V-invex common-kernel equivalence (`Theorem \ref{2.2.6}` / `\label{MTh}`), a non-degenerate intended-domain witness on `EuclideanSpace ℝ (Fin 2)`, and formal counterexamples for the formalization notes.

## Source Correspondence

| Paper Reference (`main.tex`) | Lean Declaration(s) in `Papers.arxiv_2502_06479` | Module |
|---|---|---|
| Def. 2.1 | `IsBallLocallyLipschitzAt`, `isBallLocallyLipschitzAt_iff_isLocallyLipschitzAt` | `Preliminaries.lean` |
| Def. 2.2, Thm. 2.3 | `IsGloballyLipschitz`, `IsGloballyLipschitz.locallyLipschitz` | `Preliminaries.lean` |
| Def. 2.4, Thm. 2.5 | `IsComponentwiseLocallyLipschitz`, `isComponentwiseLocallyLipschitz_iff_locallyLipschitz` | `Preliminaries.lean` |
| Def. 2.6, Prop. 2.7 | `clarkeDirDeriv_eq_iInf_iSup`, `toReal_clarkeDirDeriv_eq_sInf_sSup_Ioo` | `Preliminaries.lean` |
| Def. 2.8, Props. 2.9–2.10 | `mem_clarkeGradSubdiff_iff_le_toReal_clarkeDirDeriv`, `clarkeGradSubdiff_neg_eq`, `clarkeGradSubdiff_eq_convexGradSubdiff`, `contDiffAt_clarkeGradSubdiff_eq_singleton` | `Preliminaries.lean` |
| Def. 2.11 | `generalizedJacobianSet`, `generalizedJacobianMatrixSet`, `transpose_mulVec_mem_iff_exists_mem_generalizedJacobianSet` | `Preliminaries.lean` |
| Def. 3.1, Prop. 3.2 | `IsClarkeInvexWith`, `IsClarkeInvex`, `isClarkeInvexWith_iff_toReal_clarkeDirDeriv`, `ConvexOn.isClarkeInvex` | `Invexity.lean` |
| Def. 3.3, Prop. 3.4 | `IsWeaklySeqContinuous`, `isWeaklySeqContinuous_of_continuous` | `Alternatives.lean` |
| Def. 3.5 | `IsConeConvex`, `IsConeSublinear` | `Alternatives.lean` |
| Lem. 3.6 | `craven_glover_alternative` | `Alternatives.lean` |
| Thm. 3.7, Eq., Lem. 3.8 | `epigraphicalTangentCone`, `clarke_invex_alternative`, `isClarkeInvex_iff_stationary_isMinOn`, `isClosed_epigraphicalTangentCone_of_contDiffAt` | `Invexity.lean` |
| Defs. 3.9–3.10 | `isParetoOptimal_iff_isEfficient`, `isWeaklyParetoOptimal_iff_isWeaklyEfficient` | `Invexity.lean` |
| Def. 3.11 | `IsVInvexWith`, `IsVInvex`, `isVInvexWith_ones_of_common_invex` | `Invexity.lean` |
| Lem. 3.12 | `gordan_alternative_a`, `gordan_alternative_a_gt` | `Alternatives.lean` |
| Thm. 3.13 | `isWeaklyEfficient_of_forall_clarkeGradSubdiff_multiplier`, `exists_clarkeGradSubdiff_multiplier_of_isWeaklyEfficient` | `Invexity.lean` |
| Lem. 3.14 | `gordan_alternative_b`, `gordan_alternative_b_ge` | `Alternatives.lean` |
| Thm. 3.15 | `isEfficient_of_forall_clarkeGradSubdiff_pos_multiplier` | `Invexity.lean` |
| Lem. 4.1 | `gale_alternative` | `Alternatives.lean` |
| Thm. 4.2 | `smooth_common_invex_tfae` | `MainResults.lean` |
| Rem. 4.4, Def. 4.5, Thm. 4.6, Rem. 4.7 | `clarkeGradSubdiff_weighted_sum_subset`, `clarkeGradSubdiff_weighted_sum_eq_of_isClarkeRegularAt`, `clarkeGradSubdiff_weighted_sum_eq_of_c1_except_one`, `clarke_regular_common_invex_tfae` | `MainResults.lean` |
| Ex. 4.8 | `counterexampleF1`, `counterexampleF2`, `clarkeGradSubdiff_counterexampleF1_zero`, `clarkeGradSubdiff_counterexampleF2_zero`, `counterexample_stationary_isMinOn`, `not_exists_common_eta_counterexample` | `Counterexample.lean` |
| Rem. 4.9 (`\label{l1}`–`\label{l3}`) | `nonsmooth_common_invex_without_regularity` | `MainResults.lean` |
| Thm. 4.10 (`\label{2.2.6}` / `\label{MTh}`) | `weightedConicTangentCone`, `vInvex_common_eta_implies_isVInvexWith`, `vInvex_common_eta_tfae`, `exists_nontrivial_vInvex_common_eta_witness` | `MainResults.lean` |
