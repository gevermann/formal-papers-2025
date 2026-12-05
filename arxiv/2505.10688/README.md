# Formalization of `arXiv:2505.10688`

Lean 4 formalization of *The canonical projection associated with a mixed possibly infinite iterated function system* by Bogdan-Cristian Anghelina, Radu Miculescu, and Alexandru Mihail.

## Formalization Notes

### 1. Proposition 2.5 (Decreasing Closed-Bounded Intersections)

- **Source location**: `Code_space_of_mIIFS.tex` (`arXiv:2505.10688`), Section 2, Proposition 2.5 (lines 352–359).
- **Note**: The source states that for any metric space $(X, d)$ and any decreasing sequence $(A_n)_{n \in \mathbb{N}} \subseteq P_{b,cl}(X)$ ($A_{n+1} \subseteq A_n$), one has
  $$\lim_{n \to \infty} h\Bigl(A_n, \bigcap_{n \in \mathbb{N}} A_n\Bigr) = 0.$$
  This conclusion requires an additional hypothesis such as vanishing diameters $\mathrm{diam}(A_n) \to 0$ (together with completeness of $X$, or nonemptiness of the intersection) or compactness of $A_1$. Without such an assumption, $\bigcap_{n \in \mathbb{N}} A_n$ can be empty (making $h(A_n, \emptyset)$ undefined on $P_{b,cl}(X)$), and even when $(X, d)$ is complete and $\bigcap_{n \in \mathbb{N}} A_n$ is nonempty, the Hausdorff distance need not tend to zero.
- **Counterexample in Lean**: `Papers.arxiv_2505_10688.DiscreteNat`, `Papers.arxiv_2505_10688.prop_2_5_counterexample`, and `Papers.arxiv_2505_10688.not_prop_2_5_literal` in [Preliminaries.lean](Papers/arxiv_2505_10688/Preliminaries.lean). On the complete bounded discrete metric space $\mathbb{N}$ with $d(m, n) = \mathbf{1}_{m \neq n}$, the sequence $A_n = \{0\} \cup \{k \in \mathbb{N} \mid k \ge n\}$ satisfies $A_n \in P_{b,cl}(X)$, $A_{n+1} \subseteq A_n$, and $\bigcap_{n \in \mathbb{N}} A_n = \{0\} \in P_{b,cl}(X)$, yet $h(A_n, \{0\}) = 1$ for every $n \ge 1$.
- **Amended statements in Lean**:
  - `Papers.arxiv_2505_10688.prop_2_5_repaired_diam` (complete metric space $(X, d)$ with $\lim_{n \to \infty} \mathrm{diam}(A_n) = 0$, which suffices for all downstream applications in Theorem 2.9(a) and Proposition 3.9(a));
  - `Papers.arxiv_2505_10688.prop_2_5_repaired_compact` ($A_0$ compact, using compactness of decreasing closed subsets).

## Source & Attribution

- **Title**: *The canonical projection associated with a mixed possibly infinite iterated function system*
- **Author(s)**: Bogdan-Cristian Anghelina, Radu Miculescu, Alexandru Mihail
- **Copyright**: Copyright © 2025 Bogdan-Cristian Anghelina, Radu Miculescu, Alexandru Mihail (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2505.10688 (`arXiv:2505.10688`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

This formalization covers Sections 2–5 of `arXiv:2505.10688` (`Code_space_of_mIIFS.tex`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no unproved external axioms:

- **Sections 2–4** are formalized unconditionally in full generality on complete metric spaces `(X, d)`, closed-bounded hyperspaces `Metric.ClosedBoundeds X`, and disjoint-sum index types `I ⊕ J`.
- **Section 2, Proposition 2.5**: the literal statement fails on complete bounded discrete `ℕ` (`prop_2_5_counterexample`, `not_prop_2_5_literal`). Two sharp sufficient conditions—vanishing diameters on complete metric spaces (`prop_2_5_repaired_diam`) and compactness (`prop_2_5_repaired_compact`)—are proved and used in Theorem 2.9(a) and Proposition 3.9(a). See `## Formalization Notes`.
- **Section 5**: the explicit planar affine mIIFS on `(ℝ², ‖·‖₂)` (`EuclideanSpace ℝ (Fin 2)`) and its theoretical properties (constancy of $a_\alpha$ on $\Sigma_1$, seed dependence of $\mathcal{A}_\omega$ on $\Sigma_0$, nested-cell behavior on forward-invariant balls, and Theorem 3.12 / Theorem 4.4 instantiations) are formalized; the numerical 50,000-point raster visualizations (`Figura_1.jpg`–`Figura_16.jpg`) are not included in the staged source.

## Module Map

| Module | Paper Section | Core Contents |
|:--- |:--- |:--- |
| [Preliminaries.lean](Papers/arxiv_2505_10688/Preliminaries.lean) | Section 2 (lines 141–449) | Pigeonhole principle, $\Lambda(I)$ with 1-indexed Baire metric, Hausdorff-Pompeiu properties (Remark 2.1, Props 2.2–2.5), IIFS & Theorem 2.9 |
| [MixedSystem.lean](Papers/arxiv_2505_10688/MixedSystem.lean) | Section 2 (lines 453–689) | Orbit operators, oIIFS & mIIFS (Defs 2.10–2.11), weakly Picard convergence (Prop 2.12), $\mathcal{S}_I, \mathfrak{S}, \mathcal{S}_J$, $N_B$, $\Sigma(I, J)$, Lemmas 2.13–2.14 |
| [PointwiseLimits.lean](Papers/arxiv_2505_10688/PointwiseLimits.lean) | Section 3 (lines 700–1139) | Convergence of $a_\alpha$ (Prop 3.1, Cor 3.2), attractor containment & nonexpansiveness/constancy (Props 3.3–3.5), Hausdorff & nested-cell limits (Props 3.6–3.9, Remark 3.7, Lemma 3.10) |
| [CanonicalProjection.lean](Papers/arxiv_2505_10688/CanonicalProjection.lean) | Sections 3–4 (lines 1142–1566) | Hybrid limit map $\mathcal{A}_\alpha$, $L_B$, Lemma 3.11, Theorem 3.12, canonical projection $\pi$ (Def 4.1, Props 4.2–4.3, Theorem 4.4) |
| [Examples.lean](Papers/arxiv_2505_10688/Examples.lean) | Section 5 (lines 1570–1692) | Planar Sierpiński-type mIIFS on `EuclideanSpace ℝ (Fin 2)`, non-hyperbolicity, distinct attractors, 5A–5C phenomena |
| [../arxiv-2505.10688.lean](Papers/arxiv_2505_10688/) | Umbrella | Re-exports all paper modules |
