# Guaranteeing Line-of-Sight Wireless Connectivity in Stochastic Environments with Random Obstacles (`arXiv:2507.21676v1`)

Lean 4 formalization of Mohsen Abedi, Alexis A. Dowhuszko, Mehdi Sookhak, and Risto Wichman, *Guaranteeing Line-of-Sight Wireless Connectivity in Stochastic Environments with Random Obstacles* (`arXiv:2507.21676v1`, 2025).

## Scope

All results are formalized in Lean 4 on canonical `Mathlib` Euclidean and graph-theoretic carriers (`EuclideanSpace ℝ (Fin 2)`, `convexHull ℝ`, `segment ℝ`, `SimpleGraph`, `SimpleGraph.indepNum`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Section III.A (`Visibility.lean`, `TriangulationBounds.lean`, `ObstacleVisibility.lean`)**:
  * Point visibility area $\mathcal{V}_r(P)$ (`pointVisibility`, Definition 1) and polygon, triangle, and cluster visibility areas $\mathcal{V}_r(p), \mathcal{V}_r(c)$ (`polygonVisibility`, `triangleVisibility`, `clusterVisibility`, Definition 2).
  * Hyper-triangulation $\mathcal{HT}(R, L)$ and longest-edge bisection refinement (`HyperTriangulation`, `Triangle2D.longestEdgeBisect`, `HyperTriangulation.refineStep`, Definition 3).
  * Non-empty triangle visibility for $R \le \sqrt{3}\,r$ (`nonempty_triangleVisibility_of_le_sqrt_three_mul`, Lemma 1 via Jung's theorem) and self-covering triangle visibility for $R \le r$ (`subset_triangleVisibility_of_le`, Lemma 2).
  * Interior-triangle visibility for obstacle-free convex domains (`visibility_to_inside_triangle_no_obstacle`, Lemma 3, convex case), repaired large-obstacle threshold $\psi^{5/2} r \le \delta_{\min}$ (`visibility_to_inside_triangle_large_obstacle`, Lemma 3, large-obstacle case) together with an explicit counterexample at $\delta_{\min} = \frac{\sqrt{3}}{6}\,r$ (`counterexample_lemma3_sqrt_three_div_six`; see `## Formalization Notes`), and the small-obstacle cubic-root threshold $R \le 2x^*$ (`visibility_to_inside_triangle_with_obstacle`, Lemma 4).
* **Sections III.B & IV.A–IV.B (`PVGraph.lean`, `CliqueAlgorithms.lean`)**:
  * Stochastic environment realizations, Partition-based Visibility (PV) graph construction (`StochasticEnvironment.pvGraph`, `StochasticEnvironment.createPVGraph`, Definition 4 and Algorithm 1), and node count $\sum_{t=1}^T M^{(t)}$ (`card_pvNode_eq_sum`).
  * Seamless Line-of-Sight coverage from clique covers of the PV graph (`clique_partitioning_vertex_coverage`, `clique_partitioning_seamless_coverage`, Theorem 1) and independence-number lower bounds (`indepNum_le_clique_cover`, `indepNum_le_single_triangle_ap_cover`, Theorem 2).
  * Maximal Clique Clustering (`mccClustering`, `mcc_guarantees_seamless_coverage`, Section IV.A), Maximum Clique Packing (`mcpPacking`, `mcpPacking_tolerable_gap`, Section IV.B and Algorithm 2), and a concrete two-realization ($T = 2$) stochastic environment instantiation (`exampleTwoRealization_seamless_coverage`).
* **Numerical Simulations (Section V)**: Empirical simulation metrics (`Table I`, `Fig. 7`) are numerical experiments rather than mathematical theorems and are out of scope.

## Module Map

* [`Papers/arxiv_2507_21676.lean`](Papers/arxiv_2507_21676/) — root module re-exporting all formalization files.
* [`Papers/arxiv_2507_21676/Visibility.lean`](Papers/arxiv_2507_21676/Visibility.lean) — planar triangles, visibility areas $\mathcal{V}_r(\cdot)$ (Definitions 1–2), and hyper-triangulation refinement (Definition 3).
* [`Papers/arxiv_2507_21676/TriangulationBounds.lean`](Papers/arxiv_2507_21676/TriangulationBounds.lean) — Lemmas 1 and 2, obstacle-free Lemma 3, and inradius polynomial inequalities.
* [`Papers/arxiv_2507_21676/ObstacleVisibility.lean`](Papers/arxiv_2507_21676/ObstacleVisibility.lean) — isosceles inradius bound, connected-obstacle exclusion, amended Lemma 3 ($\psi^{5/2} r \le \delta_{\min}$), and Lemma 4 ($R \le 2x^*$).
* [`Papers/arxiv_2507_21676/Lemma3Counterexample.lean`](Papers/arxiv_2507_21676/Lemma3Counterexample.lean) — explicit planar counterexample to Lemma 3 at $\delta_{\min} = \frac{\sqrt{3}}{6}\,r$.
* [`Papers/arxiv_2507_21676/PVGraph.lean`](Papers/arxiv_2507_21676/PVGraph.lean) — PV graph construction (Definition 4, Algorithm 1), clique-cover LoS coverage (Theorem 1), and independence-number lower bounds (Theorem 2).
* [`Papers/arxiv_2507_21676/CliqueAlgorithms.lean`](Papers/arxiv_2507_21676/CliqueAlgorithms.lean) — Maximal Clique Clustering (MCC) and Maximum Clique Packing (MCP, Algorithm 2).
* [`Papers/arxiv_2507_21676/TwoRealizationExample.lean`](Papers/arxiv_2507_21676/TwoRealizationExample.lean) — concrete two-realization ($T = 2$) stochastic environment instantiation with verified seamless LoS coverage.
* `## Formalization Notes` — mathematical discrepancy analysis and counterexample for Lemma 3.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of Mohsen Abedi, Alexis A. Dowhuszko, Mehdi Sookhak, and Risto Wichman, *Guaranteeing Line-of-Sight Wireless Connectivity in Stochastic Environments with Random Obstacles* (`arXiv:2507.21676v1`, `main.tex`).

### 1. Large-Obstacle Inradius Threshold in Lemma 3 (`main.tex:450`)

* **Compiled source statement**: Lemma 3 (Section III.A, `main.tex:449-453`) asserts that in a layout $\mathcal{L}$ containing $b$ obstacles whose convex hulls have minimum inradius
  $$\delta_{\min} = \min(\delta_1, \delta_2, \dots, \delta_b) \ge \frac{\sqrt{3}}{6}\,r \approx 0.288675\,r,$$
  if a point $X$ lies in the visibility area $\mathcal{V}_r(p)$ of a triangle $p \in \mathcal{HT}(R, \mathcal{L})$, then $X \in \mathcal{V}_r(Q)$ for every point $Q \in p$, **regardless of the value of $R$**.
* **Note**: For any point $X \in \mathcal{V}_r(p)$ and $Q \in p$, the segment $XQ$ lies inside $p \cup \triangle X v_0 v_1 \cup \triangle X v_1 v_2 \cup \triangle X v_2 v_0$, where each vertex-apex triangle $\triangle X v_i v_j$ has two sides $\|X - v_i\| \le r$ and $\|X - v_j\| \le r$ and third side $c = \|v_i - v_j\| \le R$. The maximum inradius of a triangle with two sides $\le r$ and base $c = 2u \in (0, 2r)$ is attained when $\|X - v_i\| = \|X - v_j\| = r$, where the inradius equals
  $$\rho(u) = u\sqrt{\frac{r - u}{r + u}}.$$
  The paper's constant $\frac{\sqrt{3}}{6}\,r$ is $\rho(r/2)$, the inradius of an **equilateral** triangle ($c = r$, $R \approx r$). However, when $R$ is unrestricted, $\rho(u)$ attains its global maximum over $u \in (0, r)$ at $u = \psi r = \frac{\sqrt{5}-1}{2}\,r \approx 0.618034\,r$ ($c = 2\psi r \approx 1.236068\,r$), where
  $$\max_{u \in (0, r)} \rho(u) = \rho(\psi r) = \psi^{5/2}\,r = \left(\frac{\sqrt{5} - 1}{2}\right)^{5/2} r \approx 0.300283\,r > \frac{\sqrt{3}}{6}\,r \approx 0.288675\,r.$$
  Consequently, for any $\delta_{\min} \in \bigl[\frac{\sqrt{3}}{6}\,r,\; \psi^{5/2}\,r\bigr)$, an obstacle whose convex hull has inradius $\delta_{\min}$ can fit strictly inside $\triangle X v_0 v_1$ and block the line-of-sight segment $XQ$ even though $X \in \mathcal{V}_r(p)$.
* **Counterexample**: Formalized in `Papers.arxiv_2507_21676.counterexample_lemma3_sqrt_three_div_six` (`Papers/arxiv_2507_21676/Lemma3Counterexample.lean`). Take communication range $r = 1$, $\delta_{\min} = \frac{\sqrt{3}}{6}$, $X = (0, 0)$, outer domain $[-1, 1] \times [0, 1]$, and triangle $p = \triangle((-3/5, 4/5), (3/5, 4/5), (59/100, 4/5))$ (side lengths $6/5, 1/100, 119/100 \le 2$). The triangle $\triangle X v_0 v_1$ has sides $1, 1, 6/5$ and exact inradius $3/10 = 0.3 > \frac{\sqrt{3}}{6}$ centered at $O = (0, 1/2)$. Placing the open isosceles triangular obstacle with vertices $(-0.58, 0.799)$, $(0.58, 0.799)$, and $(0, 0.01)$ (whose inradius exceeds $0.29 > \frac{\sqrt{3}}{6}$) leaves $p$ and the segments $X v_0, X v_1, X v_2$ unobstructed so $X \in \mathcal{V}_1(p)$, while obstructing the segment from $X = (0, 0)$ to the midpoint $Q = (0, 4/5) \in p$ at $O = (0, 1/2)$.
* **Formalization**: Replacing $\frac{\sqrt{3}}{6}\,r$ with the sharp threshold $\psi^{5/2}\,r$ ($\psi = (\sqrt{5}-1)/2$) restores the conclusion of Lemma 3 for all $R > 0$; this amended theorem is proved in `Papers.arxiv_2507_21676.visibility_to_inside_triangle_large_obstacle` (`Papers/arxiv_2507_21676/ObstacleVisibility.lean`). Furthermore, Lemma 4 (Section III.A, `main.tex:459-461`) holds as stated for all $0 < \delta_{\min} \le \frac{\sqrt{3}}{6}\,r$ because the constraint $R \le 2x^* \le r$ restricts $u \le x^* \le r/2$, where $\rho(u) \le \rho(x^*) = \delta_{\min}$; this is proved in `Papers.arxiv_2507_21676.visibility_to_inside_triangle_with_obstacle`.

### 2. Minor Typographical Notes (Informal)

* **Definition 1 (`main.tex:374`)**: The distance condition in $\mathcal{V}_r(P)$ is printed as `\|PX\| \leq r` instead of `\|PY\| \leq r`; the immediately following sentence (`main.tex:375`) confirms the intended condition $\mathrm{dist}(P, Y) \le r$.
* **Algorithm 2 (`main.tex:814` vs. `main.tex:861`)**: Line 9 of Algorithm 2 prints the strict inequality `[G - c].count(t) < \alpha_{\text{GAP}} M^{(t)}`, whereas the accompanying prose (`main.tex:861`) and worked example (`main.tex:877`, where $2$ remaining nodes out of $8$ with $\alpha_{\text{GAP}} = 0.25$ are pruned) use the non-strict inequality $\le \alpha_{\text{GAP}} M^{(t)}$.

## Source & Attribution

* **Title**: *Guaranteeing Line-of-Sight Wireless Connectivity in Stochastic Environments with Random Obstacles*
* **Authors**: Mohsen Abedi, Alexis A. Dowhuszko, Mehdi Sookhak, Risto Wichman
* **Source**: `arXiv:2507.21676v1` (`math.OC`, 2025-07-29), <https://arxiv.org/abs/2507.21676>
* **Copyright / Dedication**: Public domain dedication by the creators under Creative Commons Zero 1.0 Universal (CC0 1.0).
* **License**: CC0 1.0 Universal — <https://creativecommons.org/publicdomain/zero/1.0/> (legal code: <https://creativecommons.org/publicdomain/zero/1.0/legalcode>), provided without warranties or representations of any kind (CC0 1.0 §4).
* **Adaptation & Non-Endorsement Notice**: This Lean 4 formalization and accompanying documentation are an AI-generated adaptation of the source preprint; no endorsement by the original authors is implied.
