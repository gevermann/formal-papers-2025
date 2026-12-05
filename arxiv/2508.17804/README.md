# On the Stability of Dynamical Multi-Commodity Flow Networks (`arXiv:2508.17804v1`)

Lean 4 formalization of Davide Sipione and Giacomo Como, *"On the Stability of Dynamical Multi-Commodity Flow Networks"* (`multicommodity-stability-revised.tex`, `arXiv:2508.17804v1`), constructed under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero custom axioms.

## Formalization Notes

The notes below record the regularity hypotheses, domain conventions, boundary conditions, and display discrepancies identified while formalizing Davide Sipione and Giacomo Como, *"On the Stability of Dynamical Multi-Commodity Flow Networks"* (`multicommodity-stability-revised.tex`, `arXiv:2508.17804v1`), together with compiling counterexamples on `TransportationNetwork` / `DynamicalFlowNetwork` instances and the corresponding formalized statements.

---

### 1. Local-Lipschitz Regularity in Demand Functions and Direct Flows (Section II.A–B, Assumption 1(ii) & Definition 2)

- **Source location**: Section II.A, Assumption 1(ii) (`multicommodity-stability-revised.tex:142–144`) and Section II.B, Definition 2 (`multicommodity-stability-revised.tex:275–279`).
- **Source statement**: Assumption 1(ii) requires each demand function $d_i^{(k)} : \mathbb{R}_+ \to \mathbb{R}_+$ to be differentiable with $d_i^{(k)}(0) = 0$ and $(d_i^{(k)})'(\xi) > 0$ for all $\xi \ge 0$, without explicitly assuming continuous differentiability ($C^1$) or local Lipschitz continuity. Definition 2 defines a Multi-Commodity Dynamical Flow Network (MDFN) via the mass-conservation equations, demand/routing bounds, supply constraints, and free-flow identity, without explicitly stating a Lipschitz regularity condition on the cell-to-cell flow maps $f_{ij}^{(k)}(x)$.
- **Formalization choice**:
  - `Papers.arxiv_2508_17804.IsDemandFunction` (`Network.lean`) adds local Lipschitz continuity on bounded intervals, `∀ r ≥ 0, ∃ L : ℝ≥0, LipschitzOnWith L d (Set.Icc 0 r)`, alongside `d 0 = 0` and positive right/two-sided differentiability `∀ ξ ≥ 0, ∃ d' > 0, HasDerivWithinAt d d' (Set.Ici 0) ξ`.
  - `Papers.arxiv_2508_17804.DynamicalFlowNetwork` (`FlowNetwork.lean`) includes the explicit field `flow_locallyLipschitzOn : ∀ r ≥ 0, ∀ i j k, ∃ L : ℝ≥0, LipschitzOnWith L (fun x ↦ flow x i j k) {x ∈ M.stateSpace | ∀ p, x p ≤ r}`.
  - Together these standard Picard–Lindelöf regularity hypotheses yield local Lipschitz continuity of the ODE vector field (`exists_lipschitzOnWith_vectorField`) and hence global uniqueness, forward existence, and continuous dependence of the semiflow in Lemma 1 (`existsUnique_sol_on_Icc`, `continuousOn_semiflow`). Both conditions hold for all smooth/piecewise-linear examples in the paper, including `nonFifoNetwork` (unconditionally) and `fifoNetwork` (under strictly positive downstream supply; see Note 3).

---

### 2. Non-Negative Truncation of Affine Supply (Section II.A, Example 1)

- **Source location**: Section II.A, Example 1 (`multicommodity-stability-revised.tex:158–164`) and Section III, Example 1 (continued) (`multicommodity-stability-revised.tex:375–393`).
- **Source statement**: Example 1 writes the affine supply function as $s_i(\xi) = \gamma - \alpha \xi$, which becomes negative for $\xi > \gamma/\alpha$ when $\alpha > 0$, conflicting with the requirement $s_i : \mathbb{R}_+ \to \mathbb{R}_+$ in Section II.A.
- **Formalization choice**: `Papers.arxiv_2508_17804.affineSupply` (`Network.lean`) defines $s_i(\xi) = \max\{0, \gamma - \alpha \xi\}$, which satisfies `IsSupplyFunction` for all $\gamma > 0$, $\alpha \ge 0$ (`isSupplyFunction_affineSupply`). Because this truncation is not concave on the full half-line $[0, \infty)$ when $\gamma, \alpha > 0$ (`not_concaveOn_Ici_affineSupply`), the convexity results in `Regions.lean` are proved both for globally concave supply functions (`convex_capacityRegion_of_concaveOn`, `convex_stabilityRegion_of_concaveOn`) and under the weaker hypothesis of concavity on the positivity set $\{\xi \ge 0 : s_i(\xi) > 0\}$ (`convex_capacityRegion_of_concaveOn_posSet`, `convex_stabilityRegion_of_concaveOn_posSet`), which `affineSupply` satisfies (`concaveOn_posSet_affineSupply`).

---

### 3. Positive-Supply Condition in the FIFO Scaling Factor (Section II.B, Example 2)

- **Source location**: Section II.B, Example 2 (`multicommodity-stability-revised.tex:285–297`, FIFO allocation rule).
- **Source statement**: Example 2 defines the FIFO allocation rule $f_{ij}^{(k)}(x) = \gamma_i^F(x) R_{ij}^{(k)} d_i^{(k)}(x_i^{(k)})$ where $\gamma_i^F(x) \in [0, 1]$ is the largest value satisfying the downstream supply bounds
  $$\gamma_i^F(x) = \min_{j :\, \exists k,\, R_{ij}^{(k)} > 0} \min\left\{1,\; \frac{s_j\!\left(\sum_{k \in \mathcal{K}} x_j^{(k)}\right)}{D_j^{\mathrm{in}}(x)}\right\}$$
  (taken to be $1$ when $D_j^{\mathrm{in}}(x) = 0$) as an instance of an MDFN under Assumption 1 (`IsSupplyFunction`, which requires only $s_j(\xi) \ge 0$ for $\xi \ge 0$). Example 2 does not itself state local Lipschitz continuity, but constructing a `DynamicalFlowNetwork` with `flow_locallyLipschitzOn` (Note 1) requires continuity of $\gamma_i^F(x)$ on $\mathcal{X}$.
- **Note**: If a downstream cell $j \in \mathcal{E} \setminus \mathcal{R}$ reaches $s_j\!\left(\sum_k x_j^{(k)}\right) = 0$ (as occurs for truncated affine supply functions $s_j(\xi) = \max\{0, \gamma - \alpha \xi\}$ when $\sum_k x_j^{(k)} \ge \gamma/\alpha$), then $\gamma_i^F(x)$ jumps discontinuously from $1$ when $D_j^{\mathrm{in}}(x) = 0$ to $0$ when $D_j^{\mathrm{in}}(x) > 0$.
- **Counterexample**: `Papers.arxiv_2508_17804.fifoFactor_discontinuous_at_zero_supply` (`Counterexamples.lean`) constructs a two-cell single-commodity network with $s_i(\xi) = \max\{0, 1 - \xi\}$ and $d_i(\xi) = \xi$, proving that at $x_0 = (0, 1)$ (where $s_1(1) = 0$ and $D_1^{\mathrm{in}}(x_0) = 0$) we have $\gamma_0^F(x_0) = 1$ while along $x_n = (1/(n + 1), 1) \to x_0$ we have $\gamma_0^F(x_n) = 0$, so $x \mapsto \gamma_0^F(x)$ is discontinuous at $x_0$.
- **Formalized statement**: `Papers.arxiv_2508_17804.TransportationNetwork.fifoNetwork` (`AllocationRules.lean`) assumes strictly positive downstream supply `∀ j ∉ M.graph.onRamps, ∀ ξ ≥ 0, 0 < M.supply j ξ`, under which `fifoFactor` and `fifoFlow` are locally Lipschitz on bounded orthant boxes and satisfy all `DynamicalFlowNetwork` axioms.

---

### 4. Demand-Range Admissibility on On-Ramp Cells (Section III, Definition 3(ii) & Proposition 1)

- **Source location**: Section III, Definition 3(ii) (`multicommodity-stability-revised.tex:354–358`) and Proposition 1 (`multicommodity-stability-revised.tex:403–425`).
- **Source statement**: Definition 3(ii) defines the stability region $\Lambda$ solely by requiring $\left(\left((I - (R^{(k)})^\top)^{-1}\lambda^{(k)}\right)_i\right)_{k \in \mathcal{K}} \in \mathcal{C}_i$ for non-on-ramp cells $i \in \mathcal{E} \setminus \mathcal{R}$, and Proposition 1 asserts that every MDFN with $\lambda \in \Lambda$ admits a unique free-flow equilibrium $(x_i^{(k)})^* = (d_i^{(k)})^{-1}\!\left(((I - (R^{(k)})^\top)^{-1}\lambda^{(k)})_i\right)$ for all $i \in \mathcal{E}$ and $k \in \mathcal{K}$.
- **Note**: For an on-ramp $i \in \mathcal{R}$, Definition 3(ii) imposes no condition on $((I - (R^{(k)})^\top)^{-1}\lambda^{(k)})_i$. If $d_i^{(k)}(\mathbb{R}_+)$ is bounded above by a value strictly smaller than the downstream non-on-ramp capacity, then $\lambda$ can satisfy the non-on-ramp condition on $\mathcal{E} \setminus \mathcal{R}$ while $((I - (R^{(k)})^\top)^{-1}\lambda^{(k)})_i \notin d_i^{(k)}(\mathbb{R}_+)$, so no free-flow equilibrium exists.
- **Counterexample**: `Papers.arxiv_2508_17804.literalStabilityRegion_counterexample` (`Counterexamples.lean`) exhibits a two-cell single-commodity network with on-ramp demand $d_0(\xi) = \xi/(1 + \xi) < 1$, downstream demand $d_1(\xi) = 2\xi$, constant supply $s_i \equiv 2$, and inflow $\lambda = (1, 0)$ satisfying the literal Definition 3(ii) condition on $\mathcal{E} \setminus \mathcal{R}$ (`M.literalStabilityRegion`) yet admitting no free-flow equilibrium.
- **Formalized statement**: `Papers.arxiv_2508_17804.TransportationNetwork.stabilityRegion` (`Regions.lean`) includes the demand-range admissibility condition $\left((I - (R^{(k)})^\top)^{-1}\lambda^{(k)}\right)_i \in d_i^{(k)}(\mathbb{R}_+)$ for all $i \in \mathcal{E}$ and $k \in \mathcal{K}$. `stabilityRegion_eq_literalStabilityRegion_of_surjOn` proves this coincides with `literalStabilityRegion` whenever every $d_i^{(k)}$ maps $[0, \infty)$ onto $[0, \infty)$, and `Papers.arxiv_2508_17804.DynamicalFlowNetwork.existsUnique_freeFlowEquilibrium_iff` (`Stability.lean`) proves membership in `stabilityRegion` is necessary and sufficient for existence and uniqueness of a free-flow equilibrium.

---

### 5. Trajectory-Wise Cell Inequality vs. Free-Flow Invariance (Section III, Corollary 2)

- **Source location**: Section III, Corollary 2 and its proof (`multicommodity-stability-revised.tex:618–640`).
- **Source statement**: Corollary 2 assumes $\lambda \in \Lambda$ and that along the trajectory $x(t)$,
  $$s_i\!\left(\sum_{k \in \mathcal{K}} x_i^{(k)}(t)\right) > \sum_{k \in \mathcal{K}} d_i^{(k)}(x_i^{(k)}(t)) \qquad \forall i \in \mathcal{E},\; t \ge 0,$$
  and concludes in its proof (`multicommodity-stability-revised.tex:631–638`) that the MDFN is always in free flow ($\mathcal{F} = \mathcal{X}$, $\delta^* = \bar{\delta} = +\infty$, $\mathcal{A}(x^*) = \mathcal{X}$), making $x^*$ globally asymptotically stable.
- **Note**: The free-flow condition in Section II.B (`multicommodity-stability-revised.tex:270`) requires $s_i\!\left(\sum_k x_i^{(k)}\right) > \sum_k \sum_{j \in \mathcal{E}} R_{ji}^{(k)} d_j^{(k)}(x_j^{(k)})$ (comparing supply at cell $i$ against *incoming* routed demand from upstream cells $j$, not cell $i$'s own outgoing demand). Even when $s_i\!\left(\sum_k x_i^{(k)}\right) > \sum_k d_i^{(k)}(x_i^{(k)})$ holds identically for every $x \in \mathcal{X}$ and $i \in \mathcal{E}$, the free-flow region $\mathcal{F}$ can be a proper subset of $\mathcal{X}$, $\bar{\delta}(x^*)$ can be finite, and trajectories starting outside $\mathcal{F}$ need not converge to $x^*$.
- **Counterexample**: `Papers.arxiv_2508_17804.corollary2_counterexample` (`Counterexamples.lean`) constructs a two-cell single-commodity network with $d_0(\xi) = 4\xi/(1 + \xi)$, $s_0(\xi) = 5 + 1/(1 + \xi)$, $d_1(\xi) = \xi/(2(1 + \xi))$, $s_1(\xi) = 1 + 1/(1 + \xi)$, and $\lambda = (1/4, 0) \in \Lambda$, proving that $d_i(\xi) < s_i(\xi)$ holds for all $\xi \ge 0$ and $i \in \{0, 1\}$, whereas $\mathcal{F} \neq \mathcal{X}$, $\bar{\delta}(x^*) < +\infty$, and an admissible MDFN fails global asymptotic stability of $x^*$.
- **Formalized statement**: `Papers.arxiv_2508_17804.DynamicalFlowNetwork.corollary2_globalAsymptoticStability_of_freeFlow` (`MainStability.lean`) assumes $\mathcal{F} = \mathcal{X}$ (`M.freeFlowRegion = M.stateSpace`), under which $\bar{\delta}(x^*) = \delta^*(x^*) = \top$ and $x^*$ is globally asymptotically stable.

---

### 6. Upper Bound $\lambda_1^{(b)} \le 1$ in the Admissibility Region $\Lambda_B$ (Section IV)

- **Source location**: Section IV, definition of $\Lambda_B$ (`multicommodity-stability-revised.tex:657`).
- **Source statement**: For the two-commodity diverge junction with $s_i(\xi) = \max\{0, 2 - \xi\}$, $d_i^{(k)}(\xi) = \xi$, $R_{12}^{(a)} = R_{13}^{(a)} = 1/2$, and $R_{12}^{(b)} = 1$, the equilibrium-admissibility region is written as
  $$\Lambda_B = \{\lambda \in \mathbb{R}_+^2 : \lambda_1^{(a)} + \lambda_1^{(b)} \le 2\}.$$
- **Note**: At any equilibrium $x$, mass conservation for commodity $b$ at cell $2$ gives $x_2^{(b)} = \lambda_1^{(b)}$, while the supply constraint at non-on-ramp cell $2$ gives $x_2^{(a)} + x_2^{(b)} \le \max\{0, 2 - (x_2^{(a)} + x_2^{(b)})\}$ and hence $x_2^{(a)} + x_2^{(b)} \le 1$. Therefore every equilibrium requires $\lambda_1^{(b)} \le 1$ (and $\lambda_1^{(b)} < 1$ whenever $\lambda_1^{(a)} > 0$). Inflows satisfying $\lambda_1^{(a)} + \lambda_1^{(b)} \le 2$ with $\lambda_1^{(b)} > 1$ admit no equilibrium.
- **Counterexample**: `Papers.arxiv_2508_17804.diverge_lambdaB_inadmissible_witness` (`DivergeExample.lean`) proves that $(\lambda_1^{(a)}, \lambda_1^{(b)}) = (1/4, 3/2)$ satisfies $\lambda_1^{(a)} \ge 0$, $\lambda_1^{(b)} \ge 0$, and $\lambda_1^{(a)} + \lambda_1^{(b)} = 7/4 \le 2$, yet admits no equilibrium.
- **Formalized statement**: `Papers.arxiv_2508_17804.diverge_equilibrium_bounds` and `Papers.arxiv_2508_17804.diverge_exists_equilibrium_iff` (`DivergeExample.lean`) prove that an equilibrium exists if and only if $\lambda_1^{(a)} + \lambda_1^{(b)} \le 2$, $\lambda_1^{(b)} \le 1$, and $(\lambda_1^{(b)} < 1 \lor \lambda_1^{(a)} = 0)$.

---

### 7. Typographical Omission in Scenario (ii) Equilibrium Formula (Section IV)

- **Source location**: Section IV, Scenario (ii) (`multicommodity-stability-revised.tex:705`).
- **Source statement**: The equilibrium state for commodity $a$ when only cell $2$ is congested is printed as
  $$(x^{(a)})^* = \left(2(\lambda_1^{(a)},\; 1 - \lambda_1^{(b)},\; \lambda_1^{(a)} + \lambda_1^{(b)} - 1\right).$$
- **Note**: The first coordinate omits $+\lambda_1^{(b)} - 1$ (and its closing parenthesis); substituting $(x^{(b)})^*$ from `multicommodity-stability-revised.tex:706` into the equilibrium balance equations and evaluating at Point $B = (1.2, 0.5)$ (`multicommodity-stability-revised.tex:760`, where $x_1^{(a)} = 1.4 = 2(1.2 + 0.5 - 1)$) confirms that the equilibrium value is $(x_1^{(a)})^* = 2(\lambda_1^{(a)} + \lambda_1^{(b)} - 1)$.
- **Counterexample**: `Papers.arxiv_2508_17804.diverge_scenario_ii_typo_witness` (`DivergeExample.lean`) proves that at $B = (6/5, 1/2)$, replacing $2(\lambda_1^{(a)} + \lambda_1^{(b)} - 1)$ by $2\lambda_1^{(a)}$ violates the equilibrium condition.
- **Formalized statement**: `Papers.arxiv_2508_17804.diverge_scenario_ii_equilibrium` (`DivergeExample.lean`) establishes the equilibrium property with $(x_1^{(a)})^* = 2(\lambda_1^{(a)} + \lambda_1^{(b)} - 1)$.

---

### 8. Lower Bound $c > \lambda_1^{(b)} / (1 - \lambda_1^{(b)})$ in Scenario (iv) (Section IV)

- **Source location**: Section IV, Scenario (iv) (`multicommodity-stability-revised.tex:738–742` and `multicommodity-stability-revised.tex:761`).
- **Source statement**: On the boundary $\lambda_1^{(a)} + \lambda_1^{(b)} = 2$ ($0 < \lambda_1^{(b)} < 1$), the family
  $$(x^{(a)})^* = \left(c\frac{\lambda_1^{(a)} - 1}{\frac{1}{2}\lambda_1^{(b)}},\; \lambda_1^{(a)} - 1,\; 1\right), \qquad (x^{(b)})^* = \left(c,\; \lambda_1^{(b)}\right)$$
  is stated to give an equilibrium for every $c \in \mathbb{R}_+$ (and every $c > 0$ at $C = (1.5, 0.5)$ in `multicommodity-stability-revised.tex:761`).
- **Note**: For cell $3$ to be congested (`multicommodity-stability-revised.tex:719`), its scaling factor $\frac{2 - x_3^{(a)}}{\frac{1}{2}x_1^{(a)}} = \frac{\lambda_1^{(b)}}{c(1 - \lambda_1^{(b)})}$ must satisfy $\frac{\lambda_1^{(b)}}{c(1 - \lambda_1^{(b)})} < 1$, which holds if and only if $c > \frac{\lambda_1^{(b)}}{1 - \lambda_1^{(b)}}$ (i.e., $c > 1$ at Point $C = (3/2, 1/2)$). For $0 < c \le \frac{\lambda_1^{(b)}}{1 - \lambda_1^{(b)}}$, cell $3$ is uncongested and the formula is not an equilibrium.
- **Counterexample**: `Papers.arxiv_2508_17804.diverge_scenario_iv_c_bound_witness` (`DivergeExample.lean`) proves that at $C = (3/2, 1/2)$ with $c = 1/2 > 0$, the candidate state is not an equilibrium.
- **Formalized statement**: `Papers.arxiv_2508_17804.diverge_scenario_iv_continuum` (`DivergeExample.lean`) establishes that every $c > \lambda_1^{(b)} / (1 - \lambda_1^{(b)})$ yields a doubly congested equilibrium on $\partial \Lambda_B$.

## Source & Attribution

- **Title**: *On the Stability of Dynamical Multi-Commodity Flow Networks*
- **Author(s)**: Davide Sipione, Giacomo Como
- **Copyright**: Copyright © 2025 Davide Sipione, Giacomo Como (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.17804 (`arXiv:2508.17804`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- Every mathematical definition, assumption, example, lemma, proposition, theorem, corollary, and analytical case study in `multicommodity-stability-revised.tex` is formalized in `Papers/arxiv_2508_17804/` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Regularity hypotheses, domain conventions, boundary conditions, and display discrepancies in `arXiv:2508.17804v1` are documented with compiling counterexamples and amended statements in `## Formalization Notes`.
- Numerical ODE integration plots (Section IV, Figure 4, `multicommodity-stability-revised.tex:754–785`) are outside the formal theorem scope; all underlying equilibrium formulas and benchmark points $A$, $B$, and $C$ are proved analytically in [`DivergeExample.lean`](Papers/arxiv_2508_17804/DivergeExample.lean).

## Module Map

- [`Papers/arxiv_2508_17804.lean`](Papers/arxiv_2508_17804/): root export module re-exporting all nine formalization files.
- [`Network.lean`](Papers/arxiv_2508_17804/Network.lean): directed multigraphs with on-ramps and off-ramps (`DirectedMultigraph`), supply and demand functions (`IsSupplyFunction`, `IsDemandFunction`, `invDemand`), Example 1 (`linearDemand`, `affineSupply`, `concaveOn_posSet_affineSupply`, `not_concaveOn_Ici_affineSupply`), Schur-stable routing matrices (`IsRoutingMatrix`), and positive Lyapunov weights (`lyapunovWeight`).
- [`Regions.lean`](Papers/arxiv_2508_17804/Regions.lean): multi-commodity transportation networks (`TransportationNetwork`, Definition 1), capacity regions (`capacityRegion`), free-flow region (`freeFlowRegion`), stability region (`stabilityRegion`, `literalStabilityRegion`, Definition 3), convexity under concave demand/supply (`convex_capacityRegion_of_concaveOn`, `convex_capacityRegion_of_concaveOn_posSet`, `convex_stabilityRegion_of_concaveOn`, `convex_stabilityRegion_of_concaveOn_posSet`), single-commodity capacity (`singleCommodityCapacity`), and Example 1 (continued)'s two-commodity capacity triangle (`capacityRegion_linearDemand_one_affineSupply_two_one`, `twoCellExampleNetwork`).
- [`FlowNetwork.lean`](Papers/arxiv_2508_17804/FlowNetwork.lean): multi-commodity dynamical flow networks (`DynamicalFlowNetwork`, Definition 2), `ℓ₁` norm (`l1Norm`), box clamping (`clampNonnegBox`), cell outflows (`outflow`), mass-conservation ODE vector field (`vectorField`), inward boundary pointing, total mass growth bounds, and local Lipschitz continuity on bounded orthant boxes (`exists_lipschitzOnWith_vectorField`).
- [`WellPosedness.lean`](Papers/arxiv_2508_17804/WellPosedness.lean): global forward existence, uniqueness, positive invariance of $\mathbb{R}_+^{\mathcal{E} \times \mathcal{K}}$, semigroup property, continuous dependence (`existsUnique_sol_on_Icc`, `semiflow`, `semiflow_add`, `continuousOn_semiflow`, Lemma 1), and equilibrium/stability predicates (`l1Ball`, `IsEquilibrium`, `IsStable`, `regionOfAttraction`, `IsAsymptoticallyStable`, `IsGloballyAsymptoticallyStable`).
- [`AllocationRules.lean`](Papers/arxiv_2508_17804/AllocationRules.lean): non-FIFO (`desiredInflow`, `nonFifoScale`, `nonFifoFlow`, `nonFifoNetwork`, Example 3) and FIFO (`fifoFactor`, `fifoFlow`, `fifoNetwork`, Example 2) flow allocation rules.
- [`Stability.lean`](Papers/arxiv_2508_17804/Stability.lean): free-flow equilibrium characterization (`freeFlowEquilibrium`, `eq_freeFlowEquilibrium`, `existsUnique_freeFlowEquilibrium_iff`, `existsUnique_freeFlowEquilibrium`, Proposition 1), `ℓ₁`-nonexpansiveness on subsets of `freeFlowRegion` (`IsL1NonexpansiveOn`, `l1Norm_sub_le_of_metzler_difference`, `isL1NonexpansiveOn_of_subset_freeFlowRegion`, Definition 4 & Lemma 2), and region-of-attraction lower bound $\mathcal{B}_{\delta^*}(x^*) \subseteq \mathcal{A}(x^*)$ (`maxNonexpansiveRadius`, `l1BallENNReal`, `l1Ball_maxNonexpansiveRadius_subset_attr`, Lemma 3).
- [`MainStability.lean`](Papers/arxiv_2508_17804/MainStability.lean): Hurwitz stability of the free-flow Jacobian (`freeFlowJacobian`, `freeFlowBlockJacobian`, `isHurwitzStable_freeFlowJacobian`, `isHurwitzStable_freeFlowBlockJacobian`), local asymptotic stability and basin inclusion for free-flow equilibria (`freeFlowRadius`, `locallyAsymptoticallyStable_of_freeFlowEquilibrium`, `theorem1_freeFlowStability`, Theorem 1), single-commodity non-FIFO global asymptotic stability (`nonFifo_isL1NonexpansiveOn_stateSpace`, `corollary1_nonFifo_globalAsymptoticStability`, Corollary 1), and global asymptotic stability when $\mathcal{F} = \mathcal{X}$ (`corollary2_globalAsymptoticStability_of_freeFlow`, Corollary 2).
- [`Counterexamples.lean`](Papers/arxiv_2508_17804/Counterexamples.lean): compiling counterexample witnesses for Corollary 2 (`corollary2_counterexample`), Definition 3(ii) (`literalStabilityRegion_counterexample`), and Example 2 at zero supply (`fifoFactor_discontinuous_at_zero_supply`).
- [`DivergeExample.lean`](Papers/arxiv_2508_17804/DivergeExample.lean): Section IV two-commodity diverge-junction analysis (`divergeNetwork`, `divergeMDFN`, `diverge_transportedFlow`, `diverge_mem_stabilityRegion_iff`, Scenarios (i)–(iv), `diverge_exists_equilibrium_iff`, benchmark points $A$, $B$, $C$, and boundary/formula witnesses).

## Statement Correspondence Summary

| Source item (file:line) | Lean declaration(s) | Summary & notes |
|:--- |:--- |:--- |
| Assumption 1 (`multicommodity-stability-revised.tex:137–152`) | `IsSupplyFunction`, `IsDemandFunction`, `invDemand` (`Network.lean`) | Supply functions are nonnegative, Lipschitz, antitone on $[0,\infty)$ with $s_i(0) > 0$; demand functions vanish at $0$, have strictly positive derivative on $[0,\infty)$, and are locally Lipschitz on bounded $[0, r]$ (see Formalization Note 1). |
| Example 1 (`multicommodity-stability-revised.tex:158–164`, `375–393`) | `linearDemand`, `affineSupply`, `concaveOn_posSet_affineSupply`, `not_concaveOn_Ici_affineSupply`, `capacityRegion_linearDemand_one_affineSupply_two_one`, `twoCellExampleNetwork_capacityRegion_and_convex` (`Network.lean`, `Regions.lean`) | Linear demand $\beta\xi$ and truncated affine supply $\max\{0, \gamma - \alpha\xi\}$ (see Formalization Note 2); characterizes the two-commodity capacity triangle $\zeta_0 + \zeta_1 < 1$ for $\beta = \alpha = 1$, $\gamma = 2$. |
| Assumption 2 (`multicommodity-stability-revised.tex:185–204`) | `IsRoutingMatrix`, `IsRoutingMatrix.perronRoot_lt_one`, `IsRoutingMatrix.hasSum_pow_inv_one_sub`, `lyapunovWeight` (`Network.lean`) | Row-substochastic routing matrices supported on adjacent pairs with directed paths to off-ramps; proves Schur stability ($\rho(R) < 1$), Neumann-series inverse $(I - R)^{-1} \ge 0$, and positive Lyapunov weights $(I - R)^{-1}\mathbf{1}$. |
| Definition 1 (`multicommodity-stability-revised.tex:208–210`) | `TransportationNetwork`, `stateSpace`, `freeFlowRegion`, `IsExogenousInflow` (`Regions.lean`) | Multi-commodity transportation network (MTN), state orthant $\mathcal{X}$, relatively open free-flow region $\mathcal{F}$, and exogenous inflow arrays. |
| Definition 2 (`multicommodity-stability-revised.tex:228–284`) | `DynamicalFlowNetwork`, `outflow`, `vectorField`, `exists_lipschitzOnWith_vectorField` (`FlowNetwork.lean`) | Multi-commodity dynamical flow network (MDFN) with mass-conservation vector field, demand/routing/supply bounds, free-flow identity, and explicit local Lipschitz field `flow_locallyLipschitzOn` (see Formalization Note 1). |
| Example 2 (`multicommodity-stability-revised.tex:285–297`) | `fifoFactor`, `fifoFlow`, `fifoNetwork` (`AllocationRules.lean`), `fifoFactor_discontinuous_at_zero_supply` (`Counterexamples.lean`) | FIFO allocation rule; formalized under strictly positive downstream supply to ensure local Lipschitz continuity, with zero-supply discontinuity counterexample (see Formalization Note 3). |
| Example 3 (`multicommodity-stability-revised.tex:299–309`) | `desiredInflow`, `nonFifoScale`, `nonFifoFlow`, `nonFifoNetwork` (`AllocationRules.lean`) | Non-FIFO allocation rule; unconditionally yields a locally Lipschitz `DynamicalFlowNetwork`. |
| Lemma 1 (`multicommodity-stability-revised.tex:313–320`) | `existsUnique_sol_on_Icc`, `semiflow`, `semiflow_zero`, `semiflow_mem_stateSpace`, `hasDerivWithinAt_semiflow`, `eq_semiflow_of_hasDerivWithinAt`, `semiflow_add`, `continuousOn_semiflow` (`WellPosedness.lean`) | Global forward existence, uniqueness, positive invariance of $\mathcal{X}$, semigroup property, and continuous dependence on initial state. |
| Definition 3 (`multicommodity-stability-revised.tex:346–360`) | `transportedFlow`, `capacityRegion`, `stabilityRegion`, `literalStabilityRegion`, `stabilityRegion_eq_literalStabilityRegion_of_surjOn`, `convex_capacityRegion_of_concaveOn_posSet`, `convex_stabilityRegion_of_concaveOn_posSet`, `singleCommodityCapacity` (`Regions.lean`) | Capacity regions $\mathcal{C}_i$, stability region $\Lambda$ (including on-ramp demand-range admissibility; see Formalization Note 4), convexity under concavity, and single-commodity interval characterization. |
| Proposition 1 (`multicommodity-stability-revised.tex:403–469`) | `freeFlowEquilibrium`, `eq_freeFlowEquilibrium`, `existsUnique_freeFlowEquilibrium_iff`, `existsUnique_freeFlowEquilibrium` (`Stability.lean`), `literalStabilityRegion_counterexample` (`Counterexamples.lean`) | Necessary and sufficient characterization of existence and uniqueness of a free-flow equilibrium via `N.inflow ∈ M.stabilityRegion` (see Formalization Note 4). |
| Definition 4 & Lemma 2 (`multicommodity-stability-revised.tex:483–494`) | `IsL1NonexpansiveOn`, `l1Norm_sub_le_of_metzler_difference`, `isL1NonexpansiveOn_of_subset_freeFlowRegion` (`Stability.lean`) | Proves $\ell_1$-nonexpansiveness on any subset $D \subseteq \mathcal{F}$ (generalizing the convexity assumption) via a smooth $\sqrt{z^2 + \varepsilon^2} - \varepsilon$ norm approximation. |
| Lemma 3 (`multicommodity-stability-revised.tex:501–510`) | `maxNonexpansiveRadius`, `l1BallENNReal`, `l1Ball_maxNonexpansiveRadius_subset_attr` (`Stability.lean`) | Proves $\mathcal{B}_{\delta^*}(x^*) \subseteq \mathcal{A}(x^*)$ in $\mathbb{R}_{\ge 0}^\infty$ whenever $x^*$ is asymptotically stable. |
| Theorem 1 (`multicommodity-stability-revised.tex:518–586`) | `freeFlowRadius`, `freeFlowJacobian`, `freeFlowBlockJacobian`, `isHurwitzStable_freeFlowJacobian`, `isHurwitzStable_freeFlowBlockJacobian`, `locallyAsymptoticallyStable_of_freeFlowEquilibrium`, `theorem1_freeFlowStability` (`MainStability.lean`) | Proves Hurwitz stability of the free-flow Jacobian, local asymptotic stability of $x^*$, $0 < \bar{\delta} \le \delta^*$, and $\mathcal{B}_{\bar{\delta}}(x^*) \subseteq \mathcal{B}_{\delta^*}(x^*) \subseteq \mathcal{A}(x^*)$. |
| Corollary 1 (`multicommodity-stability-revised.tex:588–615`) | `nonFifo_isL1NonexpansiveOn_stateSpace`, `corollary1_nonFifo_globalAsymptoticStability` (`MainStability.lean`) | Single-commodity (`[Unique K]`) non-FIFO global $\ell_1$-nonexpansiveness ($\delta^* = \top$) and global asymptotic stability of $x^*$. |
| Corollary 2 (`multicommodity-stability-revised.tex:618–640`) | `corollary2_globalAsymptoticStability_of_freeFlow` (`MainStability.lean`), `corollary2_counterexample` (`Counterexamples.lean`) | Global asymptotic stability under $\mathcal{F} = \mathcal{X}$, with counterexample to the literal per-cell demand-vs-supply inequality (see Formalization Note 5). |
| Section IV Analysis (`multicommodity-stability-revised.tex:642–765`) | `divergeNetwork`, `divergeMDFN`, `diverge_transportedFlow`, `diverge_mem_stabilityRegion_iff`, `diverge_equilibrium_bounds`, `diverge_scenario_i_freeFlowEquilibrium`, `diverge_scenario_ii_equilibrium`, `diverge_no_scenario_iii_equilibrium`, `diverge_scenario_iv_continuum`, `diverge_exists_equilibrium_iff`, `diverge_pointA_las`, `diverge_pointB_equilibrium`, `diverge_pointC_continuum`, and boundary/formula witnesses (`DivergeExample.lean`) | Complete analytical characterization of the two-commodity diverge junction, $\Lambda_{FF}$, exact equilibrium admissibility region, Scenarios (i)–(iv), and benchmark points $A$, $B$, $C$ (see Formalization Notes 6–8). |
