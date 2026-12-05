module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Magnanini, Giacomo Passuello, "A
   standard CLT for triangles in a class of ERGs", arXiv:2507.17484,
   https://arxiv.org/abs/2507.17484, DOI: https://doi.org/10.30757/ALEA.v23-07. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17484.Defs
public import Papers.arxiv_2507_17484.ErdosRenyiCLT
public import Papers.arxiv_2507_17484.FreeEnergy
public import Papers.arxiv_2507_17484.MainCLT
public import Papers.arxiv_2507_17484.PartitionCounterexample
public import Papers.arxiv_2507_17484.PartitionPoly
public import Papers.arxiv_2507_17484.PhaseDiagram
public import Papers.arxiv_2507_17484.PhaseDiagram3p
public import Papers.arxiv_2507_17484.PhaseDiagram3pAnalytic
public import Papers.arxiv_2507_17484.PhaseDiagram3pBase
public import Papers.arxiv_2507_17484.PhasePotential
public import Papers.arxiv_2507_17484.YangLee

/-!
# A Standard CLT for Triangles in a Class of Exponential Random Graphs

Top-level umbrella module exporting the complete Lean 4 formalization of Elena Magnanini and
Giacomo Passuello, *A standard CLT for triangles in a class of ERGs*, `arXiv:2507.17484v1`
(DOI: `10.30757/ALEA.v23-07`), proved under standard Lean axioms.

## Modules

* `Papers.arxiv_2507_17484.Defs`: graph counts, general $k$-parameter ERGM, binary edge
  configurations, edge-triangle and floor-modified Hamiltonians, Gibbs measures, finite-size free
  energies, scaled cumulant generating function $c_n(t)$, and exponential-tilt comparison.
* `Papers.arxiv_2507_17484.PartitionPoly`: combinatorial graph counts $G^{(n)}_{m,\ell}$,
  partition-function polynomial representations $\hat{Z}_{\bar{n}}(z)$ and three-parameter
  counterparts, and complex root-product factorizations.
* `Papers.arxiv_2507_17484.YangLee`: complex-analytic Yang–Lee theorems on star-convex and
  preconnected root-free domains, real-parameter locally uniform derivative convergence, and
  moving-point second-derivative convergence.
* `Papers.arxiv_2507_17484.PartitionCounterexample`: counterexample to inferring complex
  root-freeness from real-analyticity of the limiting free energy alone (Remark 4.3).
* `Papers.arxiv_2507_17484.FreeEnergy`: Chatterjee–Diaconis variational free-energy limits and
  scalar fixed-point equations for the edge-triangle ($\alpha > -2$) and three-parameter
  ($\beta_2, \beta_3 \ge 0$) ERGMs and their floor-modified versions.
* `Papers.arxiv_2507_17484.ErdosRenyiCLT`: unconditional Hoeffding-decomposition CLT at
  $\alpha = 0$ ($G(n, p)$) and disproofs of the extra $1/n^2$ factor in Corollary 4.4 and the
  $18 u^{*2} \partial_{\beta_2} u^*$ variance prefactor in Theorem 3.2.
* `Papers.arxiv_2507_17484.PhasePotential`: binary negative entropy and general one-dimensional
  variational phase-diagram and analytic implicit-function helpers.
* `Papers.arxiv_2507_17484.PhaseDiagram`: Radin–Yin two-parameter replica-symmetric phase
  diagram, coexistence curve, joint real-analyticity, and CLT variance $v(\alpha, h)$.
* `Papers.arxiv_2507_17484.PhaseDiagram3pBase`: three-parameter curvature unimodality, graph
  characterization, and continuity of the phase-transition surface $S$ (plus $p = q = 2$
  degeneration counterexample).
* `Papers.arxiv_2507_17484.PhaseDiagram3p`: asymptotic approach of $S$ to
  $\beta_1 + \beta_2 + \beta_3 = 0$ and complete boundary curve identifications $C_1, C_2, C_3$.
* `Papers.arxiv_2507_17484.PhaseDiagram3pAnalytic`: joint real-analyticity of the three-parameter
  free energy on $\mathcal{D}^{rs}_{\beta_1,\beta_2,\beta_3} \setminus S$ and $\beta_2$-derivative
  formulas for the repaired variance $v(\beta_1, \beta_2, \beta_3)$.
* `Papers.arxiv_2507_17484.MainCLT`: Yang–Lee derivative limits, Taylor-remainder cumulant
  convergence, and the central limit theorems for normalized triangle counts (Theorems 3.1 and
  3.2).
-/

public section

namespace Papers.arxiv_2507_17484

end Papers.arxiv_2507_17484

end
