# Computing Maximum Cliques in Unit Disk Graphs (`arXiv:2506.21926`)

Lean 4 (`v4.36.0`) formalization of all definitions, observations, lemmas, and theorems in
Anastasiia Tkachenko and Haitao Wang, *"Computing Maximum Cliques in Unit Disk Graphs"*
(`arXiv:2506.21926`).

## Source & Attribution

- **Title**: *Computing Maximum Cliques in Unit Disk Graphs*
- **Author(s)**: Anastasiia Tkachenko, Haitao Wang
- **Copyright**: Copyright © 2025 Anastasiia Tkachenko, Haitao Wang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.21926 (`arXiv:2506.21926`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Algorithmic Interfaces

The source paper designs three main algorithmic reductions on top of two external published
data structures/subroutines:

1. **General unit-disk maximum-clique subroutine (`UnitDiskMaxCliqueSolver`)**: models the
   cited $O(m^{7/3 + o(1)})$ black-box algorithm of Espenant–Keil–Mondal (2023) and
   Chan / Keil–Mondal (2025) as a verified `Cslib.Algorithms.Lean.TimeM` interface with an
   explicit cost bound `HasExpLittleOBound (7 / 3)`.
2. **Dynamic cobipartite unit-disk maximum-clique data structure (`DynamicCobipartiteDS`)**:
   models the cited $O(n \log n)$-per-update data structure of Eppstein–Erickson (1994) as a
   verified `Cslib.Algorithms.Lean.TimeM` interface with an explicit cost bound `HasNLogNBound`.

To guarantee end-to-end executability and non-vacuity on all finite planar point sets without
introducing axioms, `Papers/arxiv_2506_21926/Subroutines.lean` constructs concrete zero-axiom
inhabitants of both interfaces (`ccjMaxCliqueSolver` via the Clark–Colbourn–Johnson lens
decomposition and `hopcroftKarpDynamicDS` via König duality and
`CslibFrontier.Algorithms.Lean.MaxFlow.HopcroftKarp.hopcroftKarpDense`), while the asymptotic
theorems (`lemma_decision`, `theorem_k_clique`, `theorem_convexgivenpoint`,
`theorem_convexgivenpointgeneral`, `theorem_convex_no_point`, `theorem_convex_no_point_2143`)
apply uniformly to any subroutine satisfying the cited asymptotic complexity bound.

## Upstream Libraries Reused

- **Mathlib**: `EuclideanSpace ℝ (Fin 2)`, `Metric.closedBall`, `SimpleGraph.IsClique`,
  `SimpleGraph.IsBipartite`, `SimpleGraph.cliqueNum`, `ConvexIndependent`,
  `geometric_hahn_banach_point_closed`, `Finset.orderEmbOfFin`.
- **CSLib**: `Cslib.Algorithms.Lean.TimeM`, `Cslib.Algorithms.Lean.MergeSort.MergeSort`
  (`TimeM.mergeSort`), `Cslib.Probability.PMF` (`PMF.uniformOfFintype`).
- **cslib-frontier**: `CslibFrontier.Algorithms.Lean.MaxFlow.HopcroftKarp`
  (`hopcroftKarpDense`), `CslibFrontier.Probability.IID` (`PMF.iid`, `iid_uniformOfFintype`),
  `CslibFrontier.Probability.PMF.Uniform` (`toOuterMeasure_uniformOfFintype_toReal`),
  `CslibFrontier.Probability.PMF.Event` (`toOuterMeasure_toReal_add_compl`).

## Module Structure

| Module | Contents |
| --- | --- |
| `Papers.arxiv_2506_21926` | Public umbrella re-exporting all submodules |
| `Papers.arxiv_2506_21926.Defs` | Unit-disk graphs $G(P)$, cliques, cobipartite graphs, `TimeM` interfaces, asymptotic predicates |
| `Papers.arxiv_2506_21926.Subroutines` | Concrete zero-axiom König/Hopcroft–Karp & Clark–Colbourn–Johnson lens inhabitants |
| `Papers.arxiv_2506_21926.Grid` | Section 3: grid construction (Lemma 1), Observation 1, decision (Lemma 2), Theorem 1 |
| `Papers.arxiv_2506_21926.ConvexSetup` | Section 4.1: `IsInConvexPosition`, rotation normalization, `ConvexSweepSetup`, hulls & slopes |
| `Papers.arxiv_2506_21926.ConvexGeom` | Sections 4.1–4.2: Observation 2, Lemmas 3–8, Definition 1 ($S'(i)$) |
| `Papers.arxiv_2506_21926.ConvexSweep` | Section 4.3: plane-sweep algorithm, Theorems 2 & 3 ($O(n^2 \log n)$) |
| `Papers.arxiv_2506_21926.ConvexRandom` | Section 5: Theorem 4 ($O(n^{15/7 + o(1)})$ and $O(n^{2.143})$) & non-vacuity witnesses |

## Source-to-Lean Mapping

Every compiled definition, observation, lemma, and theorem in
`main.tex` (15 items total) is formalized 1:1 under
`namespace Papers.arxiv_2506_21926`:

| Source Item (`main.tex`) | Lean Declaration | Summary |
| --- | --- | --- |
| Lemma 1 (`\label{lem:grid}`, L195–203) | `Papers.arxiv_2506_21926.lemma_grid` | $O(n \log n)$-time, $O(n)$-space grid construction with $P(C)$ and $N(C)$ |
| Observation 1 (L215–217) | `Papers.arxiv_2506_21926.observation_heavy_cells_sum` | $\sum_{\lvert P_C \rvert \ge k} k^{7/3 + \varepsilon(k)} \le 25 n k^{4/3 + \varepsilon(k)}$ |
| Lemma 2 (`\label{lem:decision}`, L225–227) | `Papers.arxiv_2506_21926.gridDecision_correct`, `lemma_decision` | $k$-clique decision & reporting in $O(n k^{4/3 + o(1)})$ query time |
| Theorem 1 (`\label{thm:k-clique}`, L233–236) | `Papers.arxiv_2506_21926.isMaxUDGClique_gridMaxClique`, `theorem_k_clique` | General UDG max-clique in $O(n \log n + n K^{4/3 + o(1)})$ time |
| Observation 2 (`\label{obs:up_clique}`, L275–278) | `Papers.arxiv_2506_21926.ConvexSweepSetup.observation_up_clique` | Both $S_u(i)$ and $S_l(i)$ are cliques in $G(P)$ |
| Lemma 3 (`\label{lem:upClique}`, L320–327) | `Papers.arxiv_2506_21926.ConvexSweepSetup.lemma_upClique` | Monotonicity on $[0, h]$, permanence on $[h, t)$, and $\le 1$ insert/delete in $S_u(i)$ |
| Lemma 4 (`\label{lem:lowerfirsthalf}`, L373–375) | `Papers.arxiv_2506_21926.ConvexSweepSetup.lemma_lowerfirsthalf` | Permanence after deletion and $\le 1$ delete/insert in $S_l(i)$ on $[0, h]$ |
| Lemma 5 (`\label{obs:IIpoints}`, L432–435) | `Papers.arxiv_2506_21926.ConvexSweepSetup.lemma_IIpoints` | Every $p \in P_l \cap R_2$ has $\lvert p p_i \rvert \le 1$ for $x(p) < x(p_i)$ |
| Lemma 6 (`\label{lem:lowerclique}`, L485–487) | `Papers.arxiv_2506_21926.ConvexSweepSetup.lemma_lowerclique` | $S_l(i) \subseteq S_l'(i)$ and $S_l'(i)$ is a clique |
| Lemma 7 (`\label{lem:relaxed_loClique}`, L501–504) | `Papers.arxiv_2506_21926.ConvexSweepSetup.lemma_relaxed_loClique` | $\le 2$ insertions and $\le 2$ deletions per point in $S_l'(i)$ |
| Definition 1 (L514–516) | `Papers.arxiv_2506_21926.ConvexSweepSetup.relaxedSweepSet` | Relaxed sweep set $S'(i) = S_u(i) \cup S_l'(i)$ |
| Lemma 8 (`\label{lem:combine}`, L520–522) | `Papers.arxiv_2506_21926.ConvexSweepSetup.lemma_combine`, `sum_relaxedSweepSet_updates_le` | $\le 2$ insertions/deletions per point in $S'(i)$; $\le 4 \lvert P \rvert$ total updates |
| Theorem 2 (`\label{thm:convexgivenpoint}`, L549–551) | `Papers.arxiv_2506_21926.theorem_convexgivenpoint` | Convex-position max-clique in $O(n^2 \log n)$ time given $p^* \in M^*$ |
| Theorem 3 (`\label{thm:convexgivenpointgeneral}`, L555–557) | `Papers.arxiv_2506_21926.theorem_convexgivenpointgeneral` | Given $p^* \in P$, finds a clique of size $\ge \lvert M \rvert$ for any clique $M \ni p^*$ in $O(n^2 \log n)$ time |
| Theorem 4 (Section 5, L583–585 & L92, L130) | `Papers.arxiv_2506_21926.theorem_convex_no_point`, `theorem_convex_no_point_2143` | Randomized convex-position algorithm in $O(n^{15/7 + o(1)}) = O(n^{2.143})$ worst-case time, optimal with probability $\ge 1 - n^{-c}$ |

## Non-Vacuity Witnesses

- `Papers.arxiv_2506_21926.witnessPentagon_nonvacuous`: exhibits a concrete 5-point convex
  pentagon in $D_{(0,0)}$ with $\omega(G(P)) = 4 < 5$, inhabiting `IsInConvexPosition`,
  `ConvexSweepSetup` (with explicit points in $P_u$, $P_l \cap R_1$, and $P_l \cap R_2$), and
  executing `gridMaxClique ccjMaxCliqueSolver` and `convexGivenPointMaxClique hopcroftKarpDynamicDS`.
- `Papers.arxiv_2506_21926.complexity_hypotheses_nonvacuous`: exhibits concrete inhabitants of
  `HasExpLittleOBound (7 / 3)` and `HasNLogNBound`.
