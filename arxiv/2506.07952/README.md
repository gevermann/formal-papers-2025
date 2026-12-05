# Lean 4 Formalization of `arXiv:2506.07952`

Lean 4 formalization of George Orfanides, Tim Hoheisel, and Marwa El Halabi, *"Discrete and Continuous Difference of Submodular Minimization"* (`arXiv:2506.07952v3`, ICML 2025, PMLR 267).

All formalized statements and proofs verify under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), stated on canonical carriers from `Mathlib`, `TauCeti`, and `PaperLib` inside `namespace Papers.arxiv_2506_07952`.

## Formalization Notes

The notes below record verified mathematical discrepancies found during the Lean 4 formalization of George Orfanides, Tim Hoheisel, and Marwa El Halabi, *"Discrete and Continuous Difference of Submodular Minimization"* (`arXiv:2506.07952v3`, ICML 2025, PMLR 267). Each entry cites the compiled LaTeX source location in `arXiv:2506.07952v3`, summarizes the discrepancy, and identifies both the compiling Lean counterexample on genuine carriers and the repaired formal statement.

---

### 1. Missing Row-Stability Hypothesis in the Continuous-Extension Subgradient Formula

- **Source location (`arXiv:2506.07952v3`)**: `preliminaries.tex:185` (Proposition 2.3, item (e)).
- **Note**: The proposition states that for any $X \in \mathbb{R}_{\downarrow}^{n \times (k-1)}$ and any non-increasing permutation $(p, q)$ of $X$, the vector $Y \in \mathbb{R}^{n \times (k-1)}$ given by $Y_{p_i, q_i} = F(y^i) - F(y^{i-1})$ belongs to $\partial f_{\downarrow}(X)$ whenever $F$ is submodular (implicitly normalized). When $X$ has tied entries within a row and $(p, q)$ orders two entries of the same row out of column order (violating row-stability), the intermediate prefix points $y^i$ may fail to be valid monotone chain vectors representing a row-antitone matrix, and $Y$ need not lie in $\partial f_{\downarrow}(X)$.
- **Counterexample**: [`erratum_le_subgradient_nonRowStable_counterexample`](Papers/arxiv_2506_07952/ContinuousExtensionProps.lean#L617) (`n = 1`, `m = 3`, i.e., `k = 4`, normalized submodular `F(x) = x₀²`, `X = [1, 1, 0]`, non-increasing non-row-stable permutation `σ = swap 0 1`, yielding `Y = [3, 1, 5] ∉ ∂f_↓(X)` tested at `X' = [1, 0, 0]`).
- **Formalized statement**: [`prop_LE_subgradient`](Papers/arxiv_2506_07952/ContinuousExtensionProps.lean#L258) includes the missing `IsRowStablePerm σ` hypothesis.

---

### 2. Omitted `1/2` Factor in the Quadratic Programming DS Decomposition

- **Source location (`arXiv:2506.07952v3`)**: `applications.tex:23` relative to `applications.tex:7` (Section 3.2).
- **Note**: Line 7 defines the quadratic programming objective as $F(x) = \frac{1}{2} x^\top Q x + c^\top x$, whereas line 23 writes the DS decomposition as $G(x) = x^\top Q^- x + c^\top x$ and $H(x) = x^\top (-Q^+) x$, omitting the factor $\frac{1}{2}$ on the quadratic terms $x^\top Q^- x$ and $x^\top (-Q^+) x$.
- **Counterexample**: [`erratum_qp_half_factor`](Papers/arxiv_2506_07952/Applications.lean#L197) (`n = 1`, `Q = [[2]]`, `c = 0`, `x = [1]`, where `(xᵀ Q⁻ x + cᵀ x) - xᵀ (-Q⁺) x = 2 ≠ 1 = (1/2) xᵀ Q x + cᵀ x`).
- **Amended statements**: [`qp_ds_decomp`](Papers/arxiv_2506_07952/Applications.lean#L165) (unscaled $x^\top Q x + c^\top x$) and [`qp_half_ds_decomp`](Papers/arxiv_2506_07952/Applications.lean#L180) (with $G(x) = \frac{1}{2} x^\top Q^- x + c^\top x$ and $H(x) = \frac{1}{2} x^\top (-Q^+) x$).

---

### 3. Index Typo (`y_i > x_i` Instead of `y_j > x_j`) in `M^\natural`-Convexity

- **Source location (`arXiv:2506.07952v3`)**: `appendix-classesRelations.tex:56` (Definition B.2).
- **Note**: Under the outer condition $x_i > y_i$, the inner minimum index condition is printed as $y_i > x_i$ instead of $y_j > x_j$. Because $x_i > y_i$ and $y_i > x_i$ cannot both hold, the inner minimum is always over an empty index set under the literal printed condition, collapsing $M^\natural$-convexity to $F(x - e_i) + F(y + e_i) \le F(x) + F(y)$.
- **Counterexample**: [`erratum_mNaturalConvex_counterexample`](Papers/arxiv_2506_07952/DiscreteConvexity.lean#L250) shows that the characteristic indicator of $\{(1, 0), (0, 1)\}$ on $\mathbb{Z}^2$ satisfies standard $M^\natural$-convexity ([`IsMNaturalConvex`](Papers/arxiv_2506_07952/DiscreteConvexity.lean#L166)) while violating the literal printed predicate ([`IsMNaturalConvexBroken`](Papers/arxiv_2506_07952/DiscreteConvexity.lean#L192)).
- **Amended definition**: [`IsMNaturalConvex`](Papers/arxiv_2506_07952/DiscreteConvexity.lean#L166) (and [`isMNaturalConvex_iff_min_iInf`](Papers/arxiv_2506_07952/DiscreteConvexity.lean#L218)) uses `x j < y j`.

---

### 4. Extra Outer Minus Sign in the Quadratic `L^\natural - L^\natural` Decomposition

- **Source location (`arXiv:2506.07952v3`)**: `appendix-classesRelations.tex:99-101` (Proposition B.4) relative to its proof at line 122.
- **Note**: Line 100 prints $H(x) = -x^\top(-Q^+ + D)x$ with an outer minus sign, whereas the proof at line 122 establishes $L^\natural$-convexity of $H(x) = x^\top(-Q^+ + D)x$ (without the outer minus sign), which also satisfies $F = G - H$.
- **Counterexample**: [`ex_quadraticLNaturalDecomp_broken_counterexample`](Papers/arxiv_2506_07952/DiscreteDC.lean#L444) (`n = 2`, $Q_{ij} = \mathbf{1}_{i \neq j}$, showing both $G(e_0) - H_{\mathrm{bad}}(e_0) \neq F(e_0)$ and failure of $L^\natural$-convexity for $H_{\mathrm{bad}}$).
- **Amended statements**: [`ex_quadraticLNaturalDecomp`](Papers/arxiv_2506_07952/DiscreteDC.lean#L359) (over $\mathbb{R}$) and [`ex_quadraticLNaturalDecomp_int`](Papers/arxiv_2506_07952/DiscreteDC.lean#L401) (over $\mathbb{Z}$).

---

### 5. Sign Typo (`\alpha / \beta` Instead of `|\alpha| / \beta`) in Loose-Bounds Subproblem Analysis

- **Source location (`arXiv:2506.07952v3`)**: `appendix-LooseBdsEffect.tex:6-7, 29` (Appendix A; lines 15 and 17 also print $L_{\tilde{h}^t_{\downarrow}}$ for $L_{\tilde{h}_{\downarrow}}$).
- **Note**: For negative curvature parameter $\alpha \le 0 < \beta$, the appendix defines the DS subproblem terms using $\frac{\alpha}{\beta} \tilde{H}$ in lines 6–7 and 29, whereas lines 14–15, 17, 30, 35, and 55 use the positive ratio $\frac{|\alpha|}{\beta} = -\frac{\alpha}{\beta}$ (which is needed so that $\frac{|\alpha|}{\beta}\tilde{H}$ remains submodular and $G = F + \frac{|\alpha|}{\beta}\tilde{H}$ absorbs the $\alpha$-term).
- **Counterexample**: [`erratum_looseBds_abs_alpha`](Papers/arxiv_2506_07952/DCARestartAndBounds.lean#L1112) (`n = 2, m = 1`, `F = 0`, `Htilde = strictSubmodularQuad 0`, `α = -1 < 0 < β = 1`, where the literal `α / β`-scaled expressions fail submodularity).
- **Amended statements**: [`looseBds_subproblem_ext_eq`](Papers/arxiv_2506_07952/DCARestartAndBounds.lean#L885), [`looseBds_upper_bound`](Papers/arxiv_2506_07952/DCARestartAndBounds.lean#L910), [`looseBds_subgrad_gap_nonneg_iff`](Papers/arxiv_2506_07952/DCARestartAndBounds.lean#L989), and [`looseBds_lower_bound`](Papers/arxiv_2506_07952/DCARestartAndBounds.lean#L1016).

---

### 6. `1`-Based Index Set `[T - 1]` Instead of `[0 : T - 1]` in the Inexact DCA Rate Bound

- **Source location (`arXiv:2506.07952v3`)**: `preliminaries.tex:269` relative to `preliminaries.tex:6` (Proposition 2.5, item (c)).
- **Note**: Line 6 defines $[n] = \{1, \ldots, n\}$ and $[0 : n] = \{0\} \cup [n]$, while line 269 states $\min_{t \in [T - 1]} (f(x^t) - f(x^{t+1})) \le \frac{f(x^0) - f^*}{T}$. Because the telescoping sum $f(x^0) - f(x^T) = \sum_{t=0}^{T-1} (f(x^t) - f(x^{t+1}))$ starts at $t = 0$, omitting $t = 0$ makes $[T - 1]$ empty at $T = 1$ and strictly violates the inequality for $T \ge 2$ when the initial step increases the objective within the inexactness tolerance $\epsilon_x > 0$ (whereas `DSMinIntegerLattice.tex:259` and `appendix-ds-comparison.tex:54` write $t \in [0 : T - 1]$).
- **Counterexample**: [`erratum_dca_rate_one_based_counterexample`](Papers/arxiv_2506_07952/DCProgramming.lean#L404) (`g(z) = z^2 / 2`, `h(z) = 0`, `ε_x = 1`, `x = (0, 1, 0, ...)`, `y = 0`, `T = 2`, `f^* = 0`, where `[T - 1] = {1}` has `f(x_1) - f(x_2) = 1/2 > 0 = (f(x_0) - f^*) / 2`).
- **Amended statements**: [`prop_DCAproperties_rate`](Papers/arxiv_2506_07952/DCProgramming.lean#L298) and [`prop_DCAproperties`](Papers/arxiv_2506_07952/DCProgramming.lean#L327) index `t` over `Fin T` (`[0 : T - 1]`).

---

### 7. Missing Surjectivity Hypothesis in the Converse of Separable Monotone Composition

- **Source location (`arXiv:2506.07952v3`)**: `DSMinIntegerLattice.tex:18-21` (Proposition 4.1) and `appendix-proofs.tex:146` (proof of Proposition 4.1 in Appendix D.3).
- **Note**: Proposition 4.1 states that for compact sets $\mathcal{X} = \prod_{i=1}^n \mathcal{X}_i$ and $\mathcal{X}' = \prod_i \mathcal{X}'_i$, if $m : \mathcal{X}' \to \mathcal{X}$ is strictly monotone and separable ($[m(x)]_i = m_i(x_i)$), then $F$ is submodular on $\mathcal{X}$ iff $F' = F \circ m$ is submodular on $\mathcal{X}'$ (and `appendix-proofs.tex:146` claims $m$ is invertible and writes $F(y) = F'(m^{-1}(y))$). Without surjectivity of $m$, $F \circ m$ can be submodular on $\mathcal{X}'$ while $F$ fails submodularity outside $m(\mathcal{X}')$.
- **Counterexample**: [`erratum_submod_composition_nonsurjective`](Papers/arxiv_2506_07952/Reductions.lean#L201) ($\mathcal{X}_i = \mathcal{X}'_i = [0, 1]$, $m_i(t) = t / 2$, $F(x_0, x_1) = \max(0, x_0 - 1/2)\max(0, x_1 - 1/2)$, where $F \circ m = 0$ is submodular on $[0, 1]^2$ while $F(1, 1) + F(0, 0) = 1/4 > 0 = F(1, 0) + F(0, 1)$).
- **Amended statements**: [`prop_submod_composition`](Papers/arxiv_2506_07952/Reductions.lean#L145) and [`prop_submod_composition_strictAnti`](Papers/arxiv_2506_07952/Reductions.lean#L171) include `(hm_bij : ∀ i, Set.BijOn (mCoord i) (X' i) (X i))`.

## Source & Attribution

- **Title**: *Discrete and Continuous Difference of Submodular Minimization*
- **Author(s)**: George Orfanides, Tim Hoheisel, Marwa El Halabi
- **Copyright**: Copyright © 2025 George Orfanides, Tim Hoheisel, Marwa El Halabi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.07952 (`arXiv:2506.07952v3`); Proceedings of the 42nd International Conference on Machine Learning, Vancouver, Canada. PMLR 267, 2025
- **Source Paper License**: [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/) (legal code: https://creativecommons.org/licenses/by/4.0/legalcode; `SOURCE_LICENSE.txt`)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2506_07952.lean`, `Papers/arxiv_2506_07952/*.lean`) and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Every formalizable mathematical definition, lemma, proposition, theorem, corollary, algorithm specification, reduction, and counterexample from the compiled paper (`ContDSMin.tex`) is formalized under standard Lean axioms. Empirical experimental plots and runtime benchmark tables (`experiments.tex` plots/tables and Appendices E–I benchmark runs) are non-theorem empirical evaluations, while their underlying optimization formulations (quadratic programming, least squares, sparse learning, and the integer least squares / compressed sensing UBQP Kronecker reformulation) are formalized. Seven verified mathematical discrepancies in `arXiv:2506.07952v3` are documented with compiling Lean counterexamples and amended statements in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Appendix | Content | Lean Module |
| --- | --- | --- |
| Section 2 (`preliminaries.tex`) | Submodularity, modularity, supermodularity, DS predicates, `TauCeti.IsSubmodular` bridge | [Submodularity.lean](Papers/arxiv_2506_07952/Submodularity.lean) |
| Section 2.1 (`preliminaries.tex`) | Topkis modularity–separability & diminishing returns equivalences | [ModularityAndDR.lean](Papers/arxiv_2506_07952/ModularityAndDR.lean) |
| Section 2.1 (`preliminaries.tex`, Proposition 2.1) | First-order, second-order, and `C²` box submodularity characterizations | [SmoothSubmodularity.lean](Papers/arxiv_2506_07952/SmoothSubmodularity.lean) |
| Section 2.1–2.2 (`preliminaries.tex`, `DSMinIntegerLattice.tex`) | Row-antitone matrices, `Θ` bijection, row-stable permutations, chain vectors | [RowAntitoneMatrices.lean](Papers/arxiv_2506_07952/RowAntitoneMatrices.lean) |
| Section 2.2, 4.2 (`preliminaries.tex`, Proposition 2.3 (a)–(c)) | Bach continuous extension `f_↓`, rounding, continuous-relaxation equivalence | [ContinuousExtension.lean](Papers/arxiv_2506_07952/ContinuousExtension.lean) |
| Section 2.2, Appendix D.1 (Proposition 2.3 (d)–(g), Lemma D.1) | Subgradients, convexity, Lipschitz/regularity, Note 1 counterexample | [ContinuousExtensionProps.lean](Papers/arxiv_2506_07952/ContinuousExtensionProps.lean) |
| Section 4.2, Appendix F (Lemma F.3) | Matrix form of modular functions, `Γ₀` regularity, DC/DCA subproblem equivalence | [ModularExtension.lean](Papers/arxiv_2506_07952/ModularExtension.lean) |
| Section 2.3 (`preliminaries.tex`, Propositions 2.4 and 2.5) | DC objective (`+∞ - (+∞) = +∞`), `ε`-criticality, inexact DCA properties, Note 6 (`[T - 1]`) | [DCProgramming.lean](Papers/arxiv_2506_07952/DCProgramming.lean) |
| Section 3.1, Appendix D.2 (`DSFunctions.tex`) | Discrete & smooth (`L`-smooth, `ℓ₁`-Lipschitz grad, `C²`) DS representability | [DSRepresentability.lean](Papers/arxiv_2506_07952/DSRepresentability.lean) |
| Section 3.2, 5 (`applications.tex`, `appendix-experiment-details.tex`) | QP (`1/2`-factor Note 2), least squares, sparse learning, Kronecker UBQP equivalence | [Applications.lean](Papers/arxiv_2506_07952/Applications.lean) |
| Section 4.1, Appendix D.3 (Proposition 4.1) | Monotone/antitone reparametrization (Note 7), lattice reduction, Lipschitz discretization | [Reductions.lean](Papers/arxiv_2506_07952/Reductions.lean) |
| Section 4.2, Appendix F (Proposition F.4) | DCA with local search, descent, chain-min, convergence, comparable `c ≥ 2` neighborhoods, non-integer domain implications | [DCALocalSearch.lean](Papers/arxiv_2506_07952/DCALocalSearch.lean) |
| Appendix A (`appendix-LooseBdsEffect.tex`) | Upper/lower Lipschitz bounds under looser `α, β`, strict gap, Note 5 witness | [DCARestartAndBounds.lean](Papers/arxiv_2506_07952/DCARestartAndBounds.lean) |
| Appendix B.1 (`appendix-classesRelations.tex`) | Modularity and non-DCness of `‖x‖_q^q` (`0 ≤ q < 1`), non-DCness of `1 - √|x - 1/2|` | [NonDCDomains.lean](Papers/arxiv_2506_07952/NonDCDomains.lean) |
| Appendix B.2 (`appendix-classesRelations.tex`, Definition B.2) | `L^\natural`-/`M^\natural`-convexity, Note 3 witness, strict inclusions | [DiscreteConvexity.lean](Papers/arxiv_2506_07952/DiscreteConvexity.lean) |
| Appendix B.2 (`appendix-classesRelations.tex`, Proposition B.4) | Maehara–Murota discrete DC equivalence, quadratic `L^\natural - L^\natural` split, Note 4 | [DiscreteDC.lean](Papers/arxiv_2506_07952/DiscreteDC.lean) |
| Appendix C (`appendix-setReduction.tex`) | `k = 2` Lovász equivalence, set reduction `π`/`F̃`, sharp Lipschitz bounds | [SetReduction.lean](Papers/arxiv_2506_07952/SetReduction.lean) |
| Appendix F (`appendix-proofs.tex`, Lemma F.1, Proposition F.2) | Non-Lipschitz `‖·‖_q^q` (`0 ≤ q < 1`) discretization bounds and DS preservation | [NonLipschitzDiscretization.lean](Papers/arxiv_2506_07952/NonLipschitzDiscretization.lean) |
| Appendix I (`appendix-ds-comparison.tex`, Theorem I.1) | DCA with restart, convergence guarantees, existence & witness | [DCARestartAndBounds.lean](Papers/arxiv_2506_07952/DCARestartAndBounds.lean) |
| Umbrella re-export | Re-exports all 18 formalization modules | [`Papers/arxiv_2506_07952.lean`](Papers/arxiv_2506_07952/) |

## Canonical Upstream Carriers Reused

- `TauCeti.Order.Lattice.Submodular`: `TauCeti.IsSubmodular`, `TauCeti.isSubmodular_def`, `Sublattice.ofIsSublattice`.
- `TauCeti.Analysis.Convex.EffectiveDomain`: `VariationalAnalysis.InGamma0`, `VariationalAnalysis.charIndicator`, `VariationalAnalysis.erealDomSub`, `TauCeti.subdifferential`, `TauCeti.epsSubdifferential`.
- `TauCeti.Analysis.Matrix.Frobenius`: `Matrix.Norms.Frobenius`, `Matrix.norm_apply_le_frobenius_norm`, `Matrix.frobenius_real_inner_eq_sum_mul`.
- `PaperLib.Optimization.Combinatorial.LovaszExtension`: Lovász extension equivalence for `k = 2` and reduced set functions.
- `PaperLib.Analysis.Convex.BrondstedRockafellar`, `PaperLib.Optimization.VariationalAnalysis.EssentialSmoothness`: convex variational analysis foundations.
