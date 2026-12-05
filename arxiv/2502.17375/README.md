# The adaptation property in non-equilibrium chemical systems (`arXiv:2502.17375v1`)

Lean 4 formalization of E. Franco and J. J. L. Velázquez, *The adaptation property in non-equilibrium chemical systems* ([`arXiv:2502.17375v1`](https://arxiv.org/abs/2502.17375), `main.tex`). All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), using zero custom axioms or external axiomatizations.

## Formalization Notes

The notes below record mathematical discrepancies and conventions clarified in `main.tex` (`arXiv:2502.17375v1`, E. Franco and J. J. L. Velázquez, *The adaptation property in non-equilibrium chemical systems*) during formalization in Lean 4, together with compiling counterexamples under the paper's standing assumptions and the amended theorems proved in `Papers.arxiv_2502_17375`.

### 1. Omitted Orthogonal Complement in Conservation Space Definition (Section 2.1)

- **Source location**: Eq. (2.1) (`eq:stochio`), `main.tex:343`.
- **Note**: Eq. (2.1) writes $\mathcal{M} := \mathrm{span}\{R : R \in \mathcal{R}\}$, omitting the orthogonal complement $^\perp$. Immediately afterwards (`main.tex:347-350`), the paper writes $m^T R = 0$ for all $m \in \mathcal{M}$ and $R \in \mathcal{R}$.
- **Formalized counterexample**: `erratum_eq_stochio_not_orthogonal` (`DetailedBalance.lean`) proves that for every kinetic system, any reaction $R \in \mathcal{R}$ belongs to `stoichiometricSubspace` ($\mathrm{span}\mathcal{R}$) yet satisfies $R^T R > 0$, hence does not lie in $(\mathrm{span}\mathcal{R})^\perp$.
- **Formalization**: `KineticSystem.conservationSpace` (`Defs.lean`) defines $\mathcal{M} := (\mathrm{span}\mathcal{R})^\perp$ (`mem_conservationSpace_iff`), matching `main.tex:349`.

### 2. Linear Independence of Extreme Rays in Lemma 2.3 (Section 2.1)

- **Source location**: Lemma 2.3 (`lem:positivity of the conservation laws`), `main.tex:362-365`.
- **Note**: The lemma asserts that whenever $(\Omega, \mathcal{R})$ is conservative, the set $\mathcal{B}$ of extreme rays of $\mathcal{M}_+ = \mathcal{M} \cap [0,\infty)^N$ is a basis of $\mathcal{M}$. When $\mathcal{M}_+$ is not a simplicial cone, its extreme rays strictly outnumber $\dim \mathcal{M}$ and are therefore linearly dependent.
- **Formalized counterexample**: `fourSpeciesNonSimplicial` (`(1)+(2) \leftrightarrows (3)+(4)`, `ConservationCone.lean`) is a closed conservative 4-species kinetic system (`fourSpeciesNonSimplicial_isClosed`) with $\dim \mathcal{M} = 3$ (`fourSpeciesNonSimplicial_finrank_conservationSpace`) and four distinct extreme ray generators $(1,0,1,0)$, $(1,0,0,1)$, $(0,1,1,0)$, $(0,1,0,1)$ (`fourSpeciesExtremeRay_isExtremeRayGenerator`, `fourSpeciesExtremeRay_not_smul`), satisfying $(1,0,1,0) + (0,1,0,1) = (1,0,0,1) + (0,1,1,0)$ (`not_linearIndependent_fourSpeciesExtremeRay`, `not_linearIndepOn_fourSpeciesNonSimplicial_extremeRayGenerators`).
- **Formalization**: `span_extremeRays_eq_conservationSpace` and `exists_basis_extremeRays_of_isConservative` (`ConservationCone.lean`) prove that the finite set of extreme ray representatives generates $\mathcal{M}_+$ (`conservationCone_eq_hull_extremeRayGenerators`), spans $\mathcal{M}$, and contains a linearly independent subset of extreme rays forming a positive basis of $\mathcal{M}$.

### 3. Hypotheses Needed for Proposition 2.8 (Section 2.3)

- **Source location**: Proposition 2.8 (`prop:property 1 adaptation`), `main.tex:461-523`.
- **Discrepancies**:
  1. *Non-triviality of $\mathcal{M}$ vs. coupling to the signal* (`main.tex:462, 480`): The statement assumes only $\mathcal{M} \neq \{0\}$, whereas line 480 in the proof sets $\exists m \in \mathcal{M},\ m(1) > 0$. If $m(1) = 0$ for every $m \in \mathcal{M}$, the cumulative external flux $\int_0^T J_1^F(s)\,ds$ can diverge and $n(t)$ need not converge to any $e^{-E}$. Witnessed by `noSignalConservationSystem` (`(1)\leftrightarrows\emptyset,\ (2)\leftrightarrows(3)` with $n_0 = (2,1,1)$ and $f \equiv 2$, `erratum_prop_property1_no_signal_conservation` in `SignallingConvergence.lean`), where $\mathcal{M} = \mathrm{span}\{(0,1,1)^T\} \neq \{0\}$ yet $\int_0^T J_1^F(s)\,ds = T \to \infty$ and $(2,1,1) \notin \{e^{-E}\}$.
  2. *Boundary initial data* (`main.tex:462, 468`): Line 462 permits $n_0 \in \mathbb{R}_*^N = [0, \infty)^N$ (and line 468 writes $n_0 \in \mathbb{R}^N$) while concluding $\lim_{t \to \infty} n(t) = e^{-E} \in \mathbb{R}_+^N$. Witnessed by `boundaryEquilibriumSystem` (`(1)\leftrightarrows(2),\ (2)+(3)\leftrightarrows 2(4)` with $n_0 = (1,1,0,0)$ and $f \equiv 1$, `erratum_prop_property1_boundary_init` in `SignallingConvergence.lean`), which is closed, connected, and conservative, yet remains at the boundary equilibrium $(1,1,0,0) \notin \{e^{-E}\}$.
  3. *Persistence*: Even for $n_0 \in \mathbb{R}_+^N$ and $\exists m \in \mathcal{M},\ m(1) \neq 0$, line 516 invokes strict positivity of $m$ across all species (conservativeness) and line 520 concludes $n(\infty) = e^{-E} \in \mathbb{R}_+^N$ without excluding boundary $\omega$-limit points.
- **Formalization**: `signalling_bounded`, `signalling_flux_sq_integrable`, `signalling_flux_tendsto_zero`, and `exists_unique_signallingSolution` (`SignallingConvergence.lean`) hold under $\exists m \in \mathcal{M},\ m(1) \neq 0$ and $n_0 \in \mathbb{R}_+^N$; `prop_signalling_convergence` and `prop_signalling_convergence_of_noBoundaryEquilibria` prove full convergence to the unique flux-balanced equilibrium $e^{-E}$ under persistence (strictly positive $\omega$-limit set / no boundary steady states).

### 4. Non-Conservativeness vs. Un-Conserved Product Species in Proposition 3.5 (Section 3.3)

- **Source location**: Proposition 3.5 (`prop:DB and adaptation`), `main.tex:899-917` (specifically line 912).
- **Note**: Line 912 deduces from non-conservativeness ($\mathcal{M}_+ \cap \mathbb{R}_+^N = \emptyset$) that there exists $p \in \Omega \setminus \{1\}$ with $m(p) = 0$ for all $m \in \mathcal{M}$. Non-conservativeness only forbids a *strictly positive* conservation law, not signed conservation laws supported on every species.
- **Formalized counterexample**: `threeSpeciesNonConservative` (`(3)\leftrightarrows(1),\ (3)\leftrightarrows 2(1)+(2)`, `SignalCompatibility.lean`) is connected (`threeSpeciesNonConservative_connected`), satisfies detailed balance (`threeSpeciesNonConservative_satisfiesDetailedBalance`), has no source/sink reactions (`threeSpeciesNonConservative_nonempty_initial_final`), is non-conservative (`threeSpeciesNonConservative_not_isConservative`), and satisfies $\mathcal{M} = \mathrm{span}\{(1,-1,1)^T\}$ (`mem_conservationSpace_threeSpeciesNonConservative_iff`, so $m(1) > 0$). Moreover, `erratum_prop_db_and_adaptation_no_invariant_product` proves that under *every* detailed-balance-preserving positive rate perturbation, every positive steady state $N^*$ with $N^*(0) \neq e^{-E_0(0)}$ satisfies $N^*(p) \neq e^{-E_0(p)}$ for every product $p \neq 0$.
- **Formalization**: `prop_db_and_adaptation`, `prop_db_and_adaptation_dichotomy` (`ClosedNoAdaptation.lean`), and `prop_db_and_adaptation_of_slope` (`SignalCompatibility.lean`) replace non-conservativeness with the sharp hypothesis $\exists p \neq 0,\ \forall m \in \mathcal{M},\ m(p) = 0$ (and trajectory persistence), witnessed non-vacuously by `openAdaptationExample` (`nonvacuity_prop_db_and_adaptation`).

### 5. Pairwise vs. Graph $\mathcal{M}$-Connectivity (Section 3.4 & Section 4.1)

- **Source location**: Definition 3.6 ($\mathcal{M}$-connectivity, `main.tex:929-933`) and Section 4.1 (`main.tex:1123`).
- **Note**: Lines 929–933 define $\mathcal{M}$-connectivity as requiring *every* pair $i, j \in \Omega$ to belong to a common extreme ray ($\langle m^{(i)}, m^{(j)} \rangle \neq 0$, `IsPairwiseMConnected`), and line 1123 states that the Segel–Goldbeter–Devreotes–Knox network satisfies $\mathcal{M}$-connectivity. Whenever $\mathcal{M}_+$ is simplicial and $\dim \mathcal{M} \ge 2$, each extreme ray generator is strictly positive on a private species vanishing on all other generators, making pairwise $\mathcal{M}$-connectivity impossible (`not_isPairwiseMConnected_of_simplicial_finrank_ge_two` in `ConservationCone.lean`).
- **Formalized counterexample**: For `segelNetwork` (`ExamplesAndModels.lean`) with extreme rays $(1,0,0,1,1)$ and $(0,1,1,1,1)$, `segelNetwork_not_isPairwiseMConnected` proves that ligand $L$ (`0`) and receptor $R$ (`1`) are not $\mathcal{M}$-connected (`¬ segelNetwork.IsPairwiseMConnected`).
- **Formalization**: `IsGraphMConnected` (`ConservationCone.lean`, connectedness of `mConnectivityGraph`) characterizes non-factorization (`not_isGraphMConnected_of_conservation_split`), holds for the Segel network (`segelNetwork_isGraphMConnected`), and suffices for Theorem 3.8 (`thm_no_adaptation_in_closed_systems_graph` in `ClosedNoAdaptation.lean`).

### 6. Compatibility of Assumption 2.7 and Equation (3.1) (Sections 2.3 & 3.2)

- **Source location**: Assumption 2.7 (`ass signal`, `main.tex:455-460`), Eq. (3.1) (`linear change signal`, `main.tex:606-609`), and Step 1 of Theorem 3.3 (`main.tex:629`).
- **Note**: Assumption 2.7 imposes $|\frac{d}{dt}\log f(t)| < e^{-rt}$ for all $t \ge 0$, which at $t = 0$ gives $|f'(0^+)| < f(0)$. Meanwhile Eq. (3.1) requires an *admissible signal* to satisfy $f(t) - n_0(1) \sim t$ as $t \to 0^+$, i.e. $f'(0^+) = 1$. Together these force $1 < f(0) = e^{-E_0(0)}$ (`IsAdmissibleSignal.one_lt_apply_zero` in `SignallingConvergence.lean`), so no admissible signal can satisfy $f(0) = e^{-E_0(0)}$ whenever $E_0(0) \ge 0$ (`erratum_admissibleSignal_vacuous_of_nonneg_energy` in `SignalCompatibility.lean`). In addition, `main.tex:629` writes $n_1 - n_1(0) \sim e^{E(1)} t$, whereas Eq. (3.1) specifies $n_1(t) - n_1(0) \sim t$ (so that the relative deviation satisfies $\overline{\varphi}_1(t) \sim e^{E(1)} t$).
- **Formalization**: `IsScaledAdmissibleSignal c f` (`SignalCompatibility.lean`) replaces unit initial slope with any nonzero slope $0 < |c| < f(0)$, realized smoothly for all $a, b > 0$ by `exampleScaledSignal` and `exists_scaledAdmissibleSignal`; `thm_reaction_of_slope` (`ResponseHierarchy.lean`), `prop_db_and_adaptation_of_slope`, and `nonMConnectedExample_satisfiesAdaptation_of_slope` (`SignalCompatibility.lean`) apply non-vacuously at every energy $E_0 \in \mathbb{R}^N$, including $E_0 = 0$.

### 7. Numerical and Vector Typos in Example 3.4 and Section 4.3

- **Source location**: Example 3.4 (`main.tex:873, 886`) and Section 4.3 (`main.tex:1236`).
- **Discrepancies**:
  1. *Example 3.4* (`main.tex:886`): The leading asymptotic formula for $\varphi_4(t)$ is printed as $\frac{K_1 K_2 e^{-E(3)}}{2}(e^{-E(3)} - e^{-E(2)})$, omitting $t^3$, giving coefficient $1/2$ instead of $1/6$ (from $\int_0^t s^2\,ds = t^3/3$), and omitting the factor $e^{E(1)}$ coming from $\varphi_1(t) = e^{E(1)} t$ in Eq. (3.2) (also `main.tex:873` prints $n_3 n_3$ for $n_2 n_3$). `genericResponseExample_responseCoeff_two` (`ExamplesAndModels.lean`) proves the exact leading coefficient $\frac{1}{6} e^{E(0)} K_1 K_2 e^{-E(2)} (e^{-E(2)} - e^{-E(1)})$ in 0-indexed coordinates.
  2. *Ferrell closed completion conservation vector* (`main.tex:1236`): The paper prints $m = (1,3,2,2,3,5,4,1,4)$ (9 entries) for the 10-species closed completion Eq. (4.5). Any 10-coordinate extension violates the first reaction $(1)+(2)\leftrightarrows(3)$ conservation equation $m_1 + m_2 = m_3$ since $1 + 3 \neq 2$. Verified in `erratum_ferrell_conserved_vector_check` (`ExamplesAndModels.lean`).
- **Formalization**: `ferrellCompletion_isConservative` and `ferrellCompletion_isClosed` (`ExamplesAndModels.lean`) establish closedness using the corrected strictly positive conservation law $(1,1,2,2,1,3,1,2,1,2)$.

### 8. Positive-Orthant Steady-State Convention in Lemma 2.5 (Section 2.2)

- **Source location**: Lemma 2.5 (`lem:db special ss`), `main.tex:413-425`.
- **Note**: Lemma 2.5 characterizes steady states of Eq. (2.3) as $N^*_i = e^{-E(i)}$ for an energy vector $E \in \mathbb{R}^N$. Because $e^{-E(i)} > 0$, this characterization applies specifically to strictly positive steady states $N^* \in \mathbb{R}_+^N$ (excluding boundary steady states on $\partial \mathbb{R}_*^N$).
- **Formalization**: `isPositiveSteadyState_iff_exists_isEnergy` (`DetailedBalance.lean`) makes this positive-orthant steady-state convention explicit.

## Source & Attribution

- **Title**: *The adaptation property in non-equilibrium chemical systems*
- **Author(s)**: E. Franco, J. J. L. Velázquez
- **Copyright**: Copyright © 2025 E. Franco, J. J. L. Velázquez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.17375 (`arXiv:2502.17375v1`); arXiv math.CA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Canonical carriers**: Bridges finite mass-action kinetic networks directly to `ODE.MassActionNetwork` (`PaperLib.Analysis.ODE.MassAction`), using `ODE.tendsto_zero_of_integrableOn_of_uniformContinuousOn` (`PaperLib.Analysis.ODE.BarbalatSplit`), `ODE.omegaLimitSet` (`PaperLib.Analysis.ODE.OmegaLimitCompact`), `PointedCone` (`Mathlib.Geometry.Convex.Cone.Face.Basic`), `SimpleGraph`, `Matrix.PosDef`, `MvPolynomial`, Picard–Lindelöf, Grönwall's inequality, and the inverse function theorem (`HasStrictFDerivAt.localInverse`).
- **Scope**: Covers all compiled definitions, lemmas, propositions, theorems, and examples across Sections 1–4 of `main.tex`. Introduction Theorems 1.1–1.3 (`thm:intro ad in closed`, `thm:intro response`, `thm:intro db and adaptation`) are informal summaries of Theorem 3.8, Theorem 3.3, and Proposition 3.5, respectively. In Section 4, all mathematical claims for the Segel–Goldbeter–Devreotes–Knox / Walz–Caplan networks (Section 4.1), the linear Barkai–Leibler steady state and QSSA algebra/limit (Section 4.2), and the Ferrell 10-species closed completion (Section 4.3) are formalized; purely heuristic asymptotic remarks (such as the large-$\Delta$ irreversibility intuition in Section 4.3) are prose commentary rather than formal theorem statements.
- **Formalization notes & repairs**: Where literal claims in `arXiv:2502.17375v1` require sharpened hypotheses or corrected constants, both the counterexamples under the literal hypotheses and the amended theorems are formalized and documented in `## Formalization Notes`.

## Module Map

| Module | Contents | Source Sections |
|:--- |:--- |:--- |
| [`Papers/arxiv_2502_17375.lean`](Papers/arxiv_2502_17375/) | Top-level umbrella export | Full paper |
| [`Defs.lean`](Papers/arxiv_2502_17375/Defs.lean) | `KineticSystem`, `toMassActionNetwork`, `conservationSpace`, `conservationCone`, `IsConservative`, `reducedReactions`, `IsBidirectional`, `reactionFlux`, `SatisfiesDetailedBalance`, `IsEnergy`, `IsClosed`, `networkGraph`, `IsSignal`, `IsAdmissibleSignal`, `IsSignallingSolution`, `externalFlux`, `SatisfiesAdaptation` | §2.1–2.3, §3.1–3.2 |
| [`DetailedBalance.lean`](Papers/arxiv_2502_17375/DetailedBalance.lean) | Energy characterization (`isPositiveSteadyState_iff_exists_isEnergy`, clarifying the positive-orthant steady-state convention in Lemma 2.5), factored flux (`reactionFlux_eq_of_isEnergy`), acyclic detailed balance (`detailedBalance_of_linearIndependent_reducedReactions`), Eq. (2.1) counterexample (`erratum_eq_stochio_not_orthogonal`) | §2.1–2.2, §4.3 |
| [`ConservationCone.lean`](Papers/arxiv_2502_17375/ConservationCone.lean) | Extreme rays (`IsExtremeRayGenerator`), Minkowski–Weyl cone hull, repaired positive basis (`exists_basis_extremeRays_of_isConservative`), 4-species non-simplicial counterexample (`fourSpeciesNonSimplicial`), `IsPairwiseMConnected`, `IsGraphMConnected`, `not_isPairwiseMConnected_of_simplicial_finrank_ge_two` | §1, §2.1, §3.4 |
| [`SignallingConvergence.lean`](Papers/arxiv_2502_17375/SignallingConvergence.lean) | Signal bounds (`IsSignal.bounds`, `exampleSignal`, `exampleAdmissibleSignal`), conservation integrals, uniqueness, positivity, $L^2$ flux integrability, global existence (`exists_unique_signallingSolution`), amended Proposition 2.8 (`prop_signalling_convergence`), counterexamples (`erratum_prop_property1_no_signal_conservation`, `erratum_prop_property1_boundary_init`) | §2.3, §3.2 |
| [`ResponseHierarchy.lean`](Papers/arxiv_2502_17375/ResponseHierarchy.lean) | Graph-distance layers `distLayer`, `layerReactions`, `linearizationMatrix`, `responseCoeff`, `layerPaths`, short-time bootstrap (`relDev_isBigO_pow_of_slope`, `tendsto_relDev_div_pow_of_slope`), multilinear nonvanishing, Theorem 3.3 (`thm_reaction_of_slope`, `thm_reaction`) | §3.2 |
| [`ClosedNoAdaptation.lean`](Papers/arxiv_2502_17375/ClosedNoAdaptation.lean) | Amended Proposition 3.5 (`prop_db_and_adaptation`, `prop_db_and_adaptation_dichotomy`), Gram matrix $\mathcal{D}(\zeta)$ (`gramMatrix_posDef`, `gramInvForm`, `hasDerivAt_gramInvForm`), `gramAdjPoly` density, `gramRel` collapse under `IsGraphMConnected`, Theorem 3.8 (`thm_no_adaptation_in_closed_systems_graph`, `thm_no_adaptation_in_closed_systems`), `threeSpeciesChain` | §3.3–3.4 |
| [`ExamplesAndModels.lean`](Papers/arxiv_2502_17375/ExamplesAndModels.lean) | Example 3.2 (`nonResponseExample`), Example 3.4 (`genericResponseExample`, exact $1/6$ coefficient), Example 3.7 (`nonMConnectedExample`), Segel & Walz–Caplan completions (`segelNetwork`, `segelCompletionOne`, `segelCompletionTwo`), Barkai–Leibler (`barkaiLeibler_steadyState`, `_qssa_algebra`, `_qssa_limit`), Ferrell completion (`ferrellCompletion`, `erratum_ferrell_conserved_vector_check`) | §3.2, §3.4, §4.1–4.3 |
| [`SignalCompatibility.lean`](Papers/arxiv_2502_17375/SignalCompatibility.lean) | Proposition 3.5 counterexample (`threeSpeciesNonConservative`), signal-slope compatibility (`erratum_admissibleSignal_vacuous_of_nonneg_energy`, `IsScaledAdmissibleSignal`, `exampleScaledSignal`), slope-generalized Proposition 3.5 & Example 3.7, open network witness `openAdaptationExample`, and joint non-vacuity witnesses (`nonvacuity_*`) | §2.3, §3.2–3.4 |
