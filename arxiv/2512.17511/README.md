# Absorbing Markov Decision Processes: Geometric Properties and Sufficiency of Finite Mixtures of Deterministic Policies

## Source & Attribution

- **Title**: *Absorbing Markov Decision Processes: Geometric Properties and Sufficiency of Finite Mixtures of Deterministic Policies*
- **Author(s)**: François Dufour, Tomás Prieto-Rumeau
- **Copyright**: Copyright © 2025 François Dufour, Tomás Prieto-Rumeau (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.17511 (`arXiv:2512.17511v2`, `New-arXiv2.tex`); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers François Dufour and Tomás Prieto-Rumeau's paper (`arXiv:2512.17511v2`, compiled source `New-arXiv2.tex`) on the convex-geometric structure of occupancy measures and the sufficiency of finite mixtures of deterministic stationary policies in discrete-time absorbing Markov decision processes (MDPs) over a measurable state space $X$, compact standard Borel action space $A$, and finite-dimensional reward space $\mathbb{R}^d$. All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in the namespace `Papers.arxiv_2512_17511` (`Papers/arxiv_2512_17511/`).

- **Unconditional formalization of Sections 2–4**:
  - Convex-geometric foundations (`ConvexFace.lean`, `FiniteDimFace.lean`): generated faces $\mathscr{F}(\mu)$, relative algebraic interiors $\mathrm{rai}[\mathscr{F}(\mu)]$, affine hulls $\mathrm{aff}(\mathscr{F}(\mu))$, parallel subspaces $\mathscr{V}(\mu)$, intersection with affine hyperplanes, Klee's finite-dimensional face representation, and Dubins's theorem for extreme points of linear slices.
  - Control model and occupancy measure characterization (`Model.lean`, `OccupancyChar.lean`, `OccupancyDisintegration.lean`, `OccupancyStationary.lean`, `OccupancyMixtures.lean`): $\Delta$-absorbing and uniformly $\Delta$-absorbing MDPs, Ionescu–Tulcea strategic measures, characteristic equations $\mathcal{C}$, Lemma 2.9 of `arXiv:2510.04808` ($\lambda \in \mathcal{C}$ and $\lambda \ll \bar{\mu}$ implies $\lambda \in \mathcal{O}$), Remark 2.6(a)–(b) (convexity of $\mathcal{O}$ and sufficiency of stationary policies $\mathcal{O} = \mathcal{O}_{\mathbb{S}}$), and Definition 2.7 ($\mathcal{O}_{\mathbb{F}} = \mathrm{conv}(\mathcal{O}_{\mathbb{D}})$).
  - Face geometry of occupancy sets (`OccupancyGeometry.lean`): Lemma 3.1, Proposition 3.2 (characterization of $\mathscr{F}(\mu)$, $\mathrm{rai}[\mathscr{F}(\mu)]$, $\mathrm{aff}(\mathscr{F}(\mu))$, and $\mathscr{V}(\mu)$ via $Q \mathbb{I}_{\Delta^c}$-invariance and two-sided Radon–Nikodym bounds), and Corollary 3.3 (constrained slices $\mathcal{O}(r, \alpha)$).
  - Companion occupancy-extremality and chattering-sufficiency theorems (`ExtremeOccupancy.lean`, `RestrictedExtreme.lean`, `ChatteringBellman.lean`, `ChatteringSufficiency.lean`): unconditional proofs of the three companion results cited in Section 4 from Dufour–Prieto-Rumeau (`arXiv:2510.04808`)—Theorem 3.5 ($\mathrm{ext}(\mathcal{O}) = \mathcal{O}_{\mathbb{D}}$), Lemma 5.1 (existence of extreme points in $\mathcal{O}(r, \alpha)$ whenever $\mathcal{O}(r, \alpha)$ contains a measure supported on finitely many deterministic policy graphs), and Theorem 5.6 ($\mathcal{R}(\mathbb{C}_{d+1}) = \mathcal{R}(\mathbf{\Pi})$).
  - Section 4 smoothing and sufficiency of finite mixtures (`Sufficiency.lean`): Lemma 4.1 (`lissage`), Theorem 4.2 (`d_sigma_sufficiency`: $\mathcal{R}(\mathbb{F}) = \mathcal{R}(\mathbf{\Pi})$), Theorem 4.3(1) (`finite_face_equivalence_part1`: $\dim \mathscr{F}(\mu) \le p \implies \mu \in \mathcal{O}_{\mathbb{F}_{p+1}}$), Theorem 4.4 (`main_theorem`: $\mathcal{R}(\mathbb{F}_{d+1}) = \mathcal{R}(\mathbf{\Pi})$), and Proposition 4.5 (`optimal_order_upper_bound`: rank-nullity identity and mixture-order upper bound $p + 1$).
- **Formalization notes & formal counterexamples**:
  - Theorem 4.3(2) and the minimal-order equality claim in Proposition 4.5 do not hold in general: `Counterexample.lean` constructs an explicit 3-state, 2-action, 2-criterion uniformly absorbing MDP (`ceMDP`) refuting both statements (`not_finite_face_equivalence_part2`, `not_optimal_order_equality`). See [Formalization Notes](#formalization-notes) for details.

## Section-to-Module Mapping

| Paper Section / Result | Source Reference (`New-arXiv2.tex`) | Lean Module | Key Declarations |
| :--- | :--- | :--- | :--- |
| Convex faces, `rai`, `aff`, parallel subspaces | Section 1 & Section 3 background | `ConvexFace.lean` | `generatedFace`, `relAlgInterior`, `parallelSubspace`, `generatedFace_inter_fiber`, `isLinearlyClosed_generatedFace` |
| Finite-dimensional faces & Dubins's theorem | Section 3 & Section 4 background | `FiniteDimFace.lean` | `exists_convexHull_extremePoints_le_of_finrank`, `dubins_extremePoint_inter_linear` |
| Section 2.1–2.2: Control model, policies, occupancy measures, characteristic set | Definitions 2.1–2.4, 2.7–2.10 | `Model.lean` | `AbsorbingMDP`, `Policy`, `StationaryPolicy`, `DeterministicPolicy`, `ChatteringPolicy`, `strategicMeasure`, `occupancyMeasure`, `characteristicSet`, `IsKernelInvariant`, `constrainedOccupancySet` |
| Section 2.2: Characteristic equations & boundedness | Definition 2.8, Remark 2.5 | `OccupancyChar.lean` | `occupancyMeasure_mem_characteristicSet`, `characteristicSet_convex`, `isLinearlyClosed_characteristicSet`, `isLinearlyBounded_signedOccupancySet` |
| Section 2.2: Trajectory disintegration & substochastic kernel iterates | Section 2.2 | `OccupancyDisintegration.lean` | `stationary_restrict_map_eq_compProd`, `switchedPolicy`, `absorbedStateKernelPow` |
| Section 2.2: Absolute continuity criterion & stationary sufficiency | Lemma 2.9 (`arXiv:2510.04808`), Remark 2.6(b) | `OccupancyStationary.lean` | `mem_occupancySet_of_mem_characteristicSet_of_absolutelyContinuous`, `occupancySet_eq_stationary` |
| Section 2.2: Convexity of $\mathcal{O}$ & finite mixtures | Remark 2.6(a), Definition 2.7 | `OccupancyMixtures.lean` | `convex_signedOccupancySet`, `signedFiniteMixtureOccupancySet_eq_convexHull` |
| Section 3: Geometric properties of occupancy sets | Lemma 3.1, Proposition 3.2, Corollary 3.3 | `OccupancyGeometry.lean` | `equivalence_occup_measure_two`, `elementary_face`, `aff_rai_elementary_face` |
| Section 4 prerequisite: Extreme points of $\mathcal{O}$ | Section 4 (citing Theorem 3.5 of `arXiv:2510.04808`) | `ExtremeOccupancy.lean` | `extremePoints_signedOccupancySet_subset_det`, `signedDetOccupancySet_subset_extremePoints`, `extremePoints_signedOccupancySet_eq_det` |
| Section 4 prerequisite: Extreme points of $\mathcal{O}(r, \alpha)$ | Section 4 (citing Lemma 5.1 of `arXiv:2510.04808`) | `RestrictedExtreme.lean` | `exists_extremePoint_constrainedOccupancySet_of_supported` |
| Section 4 prerequisite: Barycenters & stationary Bellman system | Section 4 (proof of Theorem 5.6 of `arXiv:2510.04808`) | `ChatteringBellman.lean` | `exists_chattering_tuple_of_probability_integral`, `lintegral_absorbedStateKernel`, `exists_stationary_bellman` |
| Section 4 prerequisite: Sufficiency of $\mathbb{C}_{d+1}$ | Section 4 (citing Theorem 5.6 of `arXiv:2510.04808`) | `ChatteringSufficiency.lean` | `exists_chatteringPolicy_performanceVec_eq` |
| Section 4: Smoothing & sufficiency of finite mixtures | Lemma 4.1, Theorems 4.2, 4.3(1), 4.4, Proposition 4.5 | `Sufficiency.lean` | `lissage`, `d_sigma_sufficiency`, `finite_face_equivalence_part1`, `main_theorem`, `optimal_order_upper_bound` |
| Section 4: Counterexamples to Theorem 4.3(2) & Proposition 4.5 equality | Theorem 4.3(2), Proposition 4.5 | `Counterexample.lean` | `ceMDP`, `isUniformlyAbsorbing_ceMDP`, `not_finite_face_equivalence_part2`, `not_optimal_order_equality` |

## Formalization Notes

During formalization, we verified all results of Sections 2–4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and identified two statements in Section 4 that admit an explicit finite counterexample, together with one minor typographical discrepancy in Section 3. Notably, the paper's main sufficiency results—Theorem 4.2 ($\mathcal{R}(\mathbb{F}) = \mathcal{R}(\mathbf{\Pi})$) and Theorem 4.4 ($\mathcal{R}(\mathbb{F}_{d+1}) = \mathcal{R}(\mathbf{\Pi})$)—do not depend on the refuted direction and are proved unconditionally.

### 1. Counterexample to Theorem 4.3(2) (`not_finite_face_equivalence_part2`)

Theorem 4.3(1) (`Papers.arxiv_2512_17511.finite_face_equivalence_part1`) holds as stated (with explicit finite-dimensionality of the parallel subspace $\mathscr{V}(\mu)$): if $\dim \mathscr{F}(\mu) \le p$, then $\mu \in \mathcal{O}_{\mathbb{F}_{p+1}}$. However, the converse claimed in Theorem 4.3(2)—that $\mu \in \mathcal{O}_{\mathbb{F}_{p+1}}$ implies $\dim \mathscr{F}(\mu) \le p$—does not hold in general. The proof in the preprint writes $\mathscr{F}(\mu) \subseteq \mathrm{conv}\{\mu_{\gamma_1}, \ldots, \mu_{\gamma_{p+1}}\}$, which need not hold because a convex combination of $p + 1$ extreme points of a convex set can generate a face of dimension strictly greater than $p$ (for example, the center of a square is a convex combination of two opposite vertices yet generates the entire $2$-dimensional square).

In `Papers/arxiv_2512_17511/Counterexample.lean`, we construct an explicit $3$-state, $2$-action, $2$-criterion control model `ceMDP`:
- State space $X = \{0, 1, 2\}$ with absorbing set $\Delta = \{2\}$, action space $A = \{0, 1\}$ with all actions admissible ($K = X \times A$), initial distribution $\eta = \delta_0$, and reward dimension $d = 2$.
- Transition kernel $Q(\cdot \mid x, a)$ (independent of $a$): $Q(\cdot \mid 0, a) = \tfrac{1}{2}\delta_1 + \tfrac{1}{2}\delta_2$ and $Q(\cdot \mid 1, a) = Q(\cdot \mid 2, a) = \delta_2$. Every trajectory enters $\Delta = \{2\}$ by time $t = 2$ almost surely under every policy, so `ceMDP` is uniformly $\Delta$-absorbing (`isUniformlyAbsorbing_ceMDP`).
- Bounded reward function $r(0, a) = (a, 0)$, $r(1, a) = (0, 2a)$, and $r(2, a) = (0, 0)$.

Let $\phi_0(x) \equiv 0$ and $\phi_1(x) \equiv 1$ be the two constant deterministic stationary policies (`ceDetPolicy 0`, `ceDetPolicy 1`). Their occupancy measures are $\mu_{\phi_a} = \delta_{(0,a)} + \tfrac{1}{2}\delta_{(1,a)}$, so their equal-weight order-$2$ mixture (`ceMixtureOccupancy`) is
$$\mu^* = \tfrac{1}{2}\mu_{\phi_0} + \tfrac{1}{2}\mu_{\phi_1} = \tfrac{1}{2}\delta_{(0,0)} + \tfrac{1}{2}\delta_{(0,1)} + \tfrac{1}{4}\delta_{(1,0)} + \tfrac{1}{4}\delta_{(1,1)} \in \mathcal{O}_{\mathbb{F}_2}.$$
The two linearly independent signed measures
$$\nu_1 = \tfrac{1}{2}\delta_{(0,0)} - \tfrac{1}{2}\delta_{(0,1)}, \qquad \nu_2 = \tfrac{1}{4}\delta_{(1,0)} - \tfrac{1}{4}\delta_{(1,1)}$$
(`ceDirOne`, `ceDirTwo`) each have zero state marginal and are $Q\mathbb{I}_{\Delta^c}$-invariant (since $Q$ does not depend on $a$), and both satisfy $-\mu^* \le \nu_i \le \mu^*$. By Proposition 3.2, $\nu_1, \nu_2 \in \mathscr{V}(\mu^*)$, whence $\dim \mathscr{F}(\mu^*) = \dim \mathscr{V}(\mu^*) \ge 2 > 1 = p$ for $p = 1$, formally refuting Theorem 4.3(2) in `Papers.arxiv_2512_17511.not_finite_face_equivalence_part2`.

### 2. Counterexample to the Minimal-Order Equality in Proposition 4.5 (`not_optimal_order_equality`)

The rank-nullity identity $\dim \mathscr{V}(\mu) = \dim \ker(\mathscr{R}_\mu) + \dim \mathrm{im}(\mathscr{R}_\mu)$ and the achievability upper bound—that any $\mu \in \mathcal{O}(r, \alpha)$ with finite-dimensional $\mathscr{V}(\mu)$ of dimension $p$ belongs to $\mathcal{O}_{\mathbb{F}_{p+1}}$—are valid and formalized in `Papers.arxiv_2512_17511.optimal_order_upper_bound`. However, the equality claiming that $p^* + 1$, where $p^* = \min_{\nu \in \mathcal{O}(r, \alpha)} \dim \mathscr{V}(\nu)$, is the *minimal* mixture order achieving $\alpha$ relies on Theorem 4.3(2) and does not hold in general.

Using the same model `ceMDP` with target reward vector $\alpha^* = (\tfrac{1}{2}, \tfrac{1}{2}) \in \mathcal{R}(\mathbf{\Pi})$ (`ceTargetAlpha`), any occupancy measure $\nu \in \mathcal{O}(r, \alpha^*)$ must satisfy $\nu(\{(0,1)\}) = \tfrac{1}{2}$ and $2\nu(\{(1,1)\}) = \tfrac{1}{2}$ from $\nu(r) = \alpha^*$, while the characteristic equations uniquely fix the state marginals $\nu^X(\{0\}) = 1$, $\nu^X(\{1\}) = \tfrac{1}{2}$, and $\nu^X(\{2\}) = 0$. Therefore $\mathcal{O}(r, \alpha^*) = \{\mu^*\}$ is a singleton (`constrainedOccupancySet_ceTargetAlpha_eq_singleton`). Consequently, $p^* + 1 = \dim \mathscr{V}(\mu^*) + 1 \ge 3$, even though $\mu^* \in \mathcal{O}_{\mathbb{F}_2}$ achieves $\mathcal{R}(\mu^*) = \alpha^*$ with mixture order $2 < 3$. This is formally proved in `Papers.arxiv_2512_17511.not_optimal_order_equality`.

### 3. Dimension Typo in Corollary 3.3

In `New-arXiv2.tex`, the statement of Corollary 3.3 writes $\alpha \in \mathbb{R}$ rather than $\alpha \in \mathbb{R}^d$, whereas the surrounding text in Section 3 and the definition of $\mathcal{O}(r, \alpha)$ take $\alpha \in \mathbb{R}^d$. The formalization (`Papers.arxiv_2512_17511.aff_rai_elementary_face` in `Papers/arxiv_2512_17511/OccupancyGeometry.lean`) states and proves Corollary 3.3 at the intended dimension `α : Fin d → ℝ`.
