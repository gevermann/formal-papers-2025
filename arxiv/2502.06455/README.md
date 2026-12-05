# Analysis of a Finite Element Method for the Stokes--Poisson--Boltzmann Equations

Lean 4 formalization of the mathematical definitions, weak formulations, well-posedness analysis, and *a priori* finite element error estimates of:

- **Title**: *Analysis of a finite element method for the Stokes--Poisson--Boltzmann equations*
- **Authors**: Abeer F. AlSohaim, Ricardo Ruiz-Baier, Segundo Villa-Fuentes
- **Source**: `arXiv:2502.06455v2` (<https://arxiv.org/abs/2502.06455>), published in *The Proceedings of ANZIAM*, 66:C61–C78, 2025, DOI <https://doi.org/10.21914/anziamproc.v66.19580>

## Overview & Scope

All mathematical definitions, variational formulations, intermediate estimates, and numbered theoretical results in Sections 1–3 of `arXiv:2502.06455v2` (`arv_forANZIAM_REVISED.tex`) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Section 1 (Strong Form & Electrolyte Charge Law)**: Function spaces `V ⊆ H¹(Ω; ℝ^n)`, `Q = L²(Ω)`, `Φ₀ ⊆ H¹(Ω)`, potential box constraint `Φ = {φ ∈ Φ₀ : α ≤ φ ≤ β}`, Sobolev `H¹(Ω) ↪ L⁴(Ω)` embedding predicate, bounded applied electric field `E ∈ L^∞(Ω; ℝ^n)`, and the electrolyte charge density law `κ(ψ) = k₀ sinh(k₁ ψ)`.
- **Section 2 (Weak Formulation & Continuous Well-Posedness)**:
  - Decoupled flow (`S^{flow}`, eq. `(2.3)`) and electrostatic (`S^{elec}`, eq. `(2.7)`) solution operators via Brezzi's saddle-point theory and Zarantonello strong monotonicity (`Papers.arxiv_2502_06455.DecoupledOperators`).
  - **Lemma 2.1**: `coupledFixedPointOp_mapsTo_velocityBallSet` — under the small-data ball condition `(2.11)`, the coupled fixed-point map `T = S_1^{flow} ∘ S^{elec}` `(2.10)` is well-defined and maps `W` `(2.6)` into `W`.
  - **Theorem 1**: `existsUnique_continuous_weakSolution` (and `existsUnique_subspace_weakSolution`) — under `(2.11)` and `(2.12)`, `T` has a unique fixed point `u ∈ W`, the coupled weak system `(2.1)` admits a unique solution `(u, p, ψ)` with `u ∈ W`, and the continuous stability estimates `(2.13)` hold.
- **Section 3 (Finite Element Discretization & *A Priori* Error Estimates)**:
  - **Theorem 2**: `existsUnique_discrete_weakSolution` — under the hypotheses of Theorem 1 and the discrete inf-sup condition `β_h > 0`, the Galerkin system `(3.1)` has a unique discrete solution `(u_h, p_h, ψ_h) ∈ V_h × Q_h × Φ_h` (with `u_h ∈ W_h`) satisfying discrete stability `(3.2)`.
  - **Theorem 3**: `cea_quasi_optimality`, `cea_quasi_optimality_dist`, and `cea_quasi_optimality_of_smallData3` — under `(2.11)`, `(2.12)`, and `(3.3)`, Céa-type quasi-optimality `‖u - u_h‖_{1,Ω} + ‖p - p_h‖_{0,Ω} + ‖ψ - ψ_h‖_{1,Ω} ≤ C_Céa (dist(u, V_h) + dist(p, Q_h) + dist(ψ, Φ_h))` holds with `C_Céa > 0` independent of `h`.
  - **Theorem 4**: `taylorHood_convergence_rate` — combining Céa's quasi-optimality bound with Taylor--Hood `ℙ_{k+1}/ℙ_k/ℙ_{k+1}` finite element interpolation (`k ≥ 1`, `s ∈ (1/2, k+1]`, `h > 0`) yields the `O(h^s)` convergence rate.

Section 4 of `arXiv:2502.06455v2` reports numerical simulations carried out in `Gridap` (containing no mathematical definitions, lemmas, propositions, theorems, or corollaries). Two minor sign/dimension constant discrepancies and the electrostatic ambient-space / charge-law convention are documented in `## Formalization Notes`.

## Module Map

- [Papers/arxiv_2502_06455.lean](Papers/arxiv_2502_06455/) — Root umbrella module re-exporting all submodules below.
- [Spaces.lean](Papers/arxiv_2502_06455/Spaces.lean) — Domain measure, `SobolevL2`, `SobolevL2Vec`, `SobolevH1`, `potentialBoxSet`, `HasSobolevL4Embedding`, `IsBoundedElectricField`, `ElectrolyteChargeLaw`, `clampedSinhChargeLaw`, and `not_stronglyMonotone_of_unsigned_lipschitz`.
- [ChargeFunctionals.lean](Papers/arxiv_2502_06455/ChargeFunctionals.lean) — Nemytskii charge operator `chargePotentialL2` and linear right-hand-side functionals `flowRhsFunctional` (`F^{ψ̂}`) and `potentialRhsFunctional` (`G`).
- [WeakFormulation.lean](Papers/arxiv_2502_06455/WeakFormulation.lean) — Bilinear and trilinear forms `viscousBilin` (`a`), `divPressureBilin` (`b`), `diffusionBilin` (`d`), `advectionForm` (`c`), `electricDragForm` (`A^{ψ̂}`), and `perturbedViscousBilin` (`a + A^{ψ̂}`, eq. `(2.4)`), plus `exists_divPressureBilin_gt_one_mul_norm`.
- [DecoupledOperators.lean](Papers/arxiv_2502_06455/DecoupledOperators.lean) — Balls `potentialBallSet` (`Z`, `(2.2)`) and `velocityBallSet` (`W`, `(2.6)`), decoupled flow operator `flowSolutionOp` (`S^{flow}`, `(2.3)`, `(2.5)`, `(2.13)`, `(2.15)`), strong monotonicity `(2.8)`, and decoupled electrostatic operator `elecSolutionOp` (`S^{elec}`, `(2.7)`, `(2.9)`, `(2.14)`).
- [ContinuousWellPosedness.lean](Papers/arxiv_2502_06455/ContinuousWellPosedness.lean) — Small-data conditions `(2.11)` and `(2.12)`, fixed-point operator `coupledFixedPointOp` (`T`, `(2.10)`), Lemma 2.1 (`coupledFixedPointOp_mapsTo_velocityBallSet`), Theorem 1 (`existsUnique_subspace_weakSolution`, `existsUnique_continuous_weakSolution`), and `continuous_weakSolution_mem_potentialBoxSet`.
- [DiscreteWellPosedness.lean](Papers/arxiv_2502_06455/DiscreteWellPosedness.lean) — Discrete variational formulation `IsDiscreteWeakSolution` (`(3.1)`) and Theorem 2 (`existsUnique_discrete_weakSolution`, `(3.2)`).
- [ErrorEstimates.lean](Papers/arxiv_2502_06455/ErrorEstimates.lean) — Mesh-independent Céa constant `ceaConstant` and pointwise Céa quasi-optimality (`cea_quasi_optimality`, Theorem 3).
- [ErrorEstimatesDist.lean](Papers/arxiv_2502_06455/ErrorEstimatesDist.lean) — Infimum-distance Céa quasi-optimality (`cea_quasi_optimality_dist`, `cea_quasi_optimality_of_smallData3`, Theorem 3, eq. `(3.3)`), Taylor--Hood `O(h^s)` convergence rate (`taylorHood_convergence_rate`, Theorem 4), and joint small-data satisfiability (`exists_nonzero_smallData_conditions`).

## Formalization Notes

The notes below record minor typographical discrepancies and modeling conventions in `arv_forANZIAM_REVISED.tex` (`arXiv:2502.06455v2`) together with the corresponding formal counterexamples and adjustments.

### 1. Unsigned vs. Signed Monotonicity Hypothesis on $\kappa$ (Section 1)

- **Compiled Location**: `arv_forANZIAM_REVISED.tex`, Section 1, second bullet item after eq. `(1.1)`, lines 180–181.
- **Literal Statement**: The manuscript states the monotonicity hypothesis on the electrolyte charge density function $\kappa : \mathbb{R} \to \mathbb{R}$ with absolute values on both sides:
  $$|\kappa(s_1) - \kappa(s_2)| \geq \underline{K} |s_1 - s_2| \qquad \forall s_1, s_2 \in [\alpha, \beta].$$
- **Issue & Counterexample**: In Section 2 (eq. `(2.8)`, following eq. `(2.7)`), strong monotonicity of the electrostatic operator requires the signed inequality $(\kappa(s_1) - \kappa(s_2))(s_1 - s_2) \geq \underline{K}(s_1 - s_2)^2 \geq 0$. The unsigned lower Lipschitz inequality $|\kappa(s_1) - \kappa(s_2)| \geq \underline{K}|s_1 - s_2|$ together with $\kappa(0) = 0$ is satisfied by $\kappa(s) = -s$ with $\underline{K} = 1$, for which $(\kappa(1) - \kappa(0))(1 - 0) = -1 < 0$.
- **Formal Counterexample & Repair**:
  - Counterexample: `Papers.arxiv_2502_06455.not_stronglyMonotone_of_unsigned_lipschitz` in [Spaces.lean](Papers/arxiv_2502_06455/Spaces.lean).
  - Adjusted formulation: `ElectrolyteChargeLaw.stronglyMonotone` in [Spaces.lean](Papers/arxiv_2502_06455/Spaces.lean), verified for the physical electrolyte law $\kappa(s) = k_0 \sinh(k_1 s)$ ($k_0, k_1 > 0$) in `clampedSinhChargeLaw`.

### 2. Dimension Factor $\sqrt{n}$ in the Continuity Bound for $b(\mathbf{v}, q)$ (Section 2)

- **Compiled Location**: `arv_forANZIAM_REVISED.tex`, Section 2, continuity display after eq. `(2.1)`, line 211.
- **Literal Statement**: For $b(\mathbf{v}, q) = -\int_\Omega (\operatorname{div}\mathbf{v})\,q\,\mathrm{d}x$, the manuscript writes the unit-constant bound:
  $$|b(\mathbf{v}, q)| \leq \|\mathbf{v}\|_{1,\Omega} \|q\|_{0,\Omega}.$$
- **Issue & Counterexample**: Under the standard product $H^1(\Omega; \mathbb{R}^n)$ norm $\|\mathbf{v}\|_{1,\Omega}^2 = \sum_{i=1}^n \|\mathbf{v}_i\|_{1,\Omega}^2$, Cauchy--Schwarz on $\operatorname{div}\mathbf{v} = \sum_{i=1}^n \partial_i \mathbf{v}_i$ gives $\|\operatorname{div}\mathbf{v}\|_{0,\Omega} \leq \sqrt{n}\|\mathbf{v}\|_{1,\Omega}$. In dimension $n \geq 2$, whenever $\|\operatorname{div}\mathbf{v}\|_{0,\Omega} > \|\mathbf{v}\|_{1,\Omega}$ (for example, $\mathbf{v}(x) = x$ on a smooth bounded domain), choosing $q = -\operatorname{div}\mathbf{v} \in L^2(\Omega)$ gives $|b(\mathbf{v}, q)| = \|\operatorname{div}\mathbf{v}\|_{0,\Omega}^2 > \|\mathbf{v}\|_{1,\Omega}\|q\|_{0,\Omega}$.
- **Formal Counterexample & Repair**:
  - Counterexample: `Papers.arxiv_2502_06455.exists_divPressureBilin_gt_one_mul_norm` in [WeakFormulation.lean](Papers/arxiv_2502_06455/WeakFormulation.lean).
  - Adjusted formulation: `Papers.arxiv_2502_06455.abs_divPressureBilin_le` in [WeakFormulation.lean](Papers/arxiv_2502_06455/WeakFormulation.lean), establishing $|b(\mathbf{v}, q)| \leq \sqrt{n}\|\mathbf{v}\|_{1,\Omega}\|q\|_{0,\Omega}$.

### 3. Electrostatic Ambient Space $\Phi_0$, Global Charge Law Extension, and Potential Box Membership (Section 2, eqs. `(2.1)`, `(2.7)`, and Theorem 1)

- **Compiled Location**: `arv_forANZIAM_REVISED.tex`, Section 2, eqs. `(2.1)` and `(2.7)`, and Theorem 1.
- **Domain Convention**: The manuscript poses the weak formulation `(2.1)` and decoupled electrostatic subproblem `(2.7)` for $\psi \in \Phi = \{\varphi \in \Phi_0 : \alpha \leq \varphi \leq \beta\}$ while testing against $\varphi \in \Phi_0$ and invoking the Minty--Browder theorem, assuming the pointwise box bound $\alpha \leq \psi \leq \beta$ rather than deriving an *a priori* $L^\infty$ maximum principle from general $g \in L^2(\Omega)$.
- **Formalization Treatment**: `elecSolutionOp`, `existsUnique_subspace_weakSolution`, and `existsUnique_continuous_weakSolution` solve the electrostatic variational equation on the closed linear Hilbert subspace $\Phi_0 \subseteq H^1(\Omega)$ using a globally Lipschitz and strongly monotone `ElectrolyteChargeLaw`. The physical charge law $\kappa(s) = k_0 \sinh(k_1 s)$ on $[\alpha, \beta]$ is instantiated via linear extension outside $[\alpha, \beta]$ in `clampedSinhChargeLaw` (which agrees identically with $k_0 \sinh(k_1 s)$ on $[\alpha, \beta]$ by `clampedSinhChargeLaw_apply_of_mem`). Membership in the box-constrained set $\Phi = \text{potentialBoxSet } \Phi_0\,\alpha\,\beta$ ($\alpha \leq \psi \leq \beta$ a.e. in $\Omega$) is isolated in `continuous_weakSolution_mem_potentialBoxSet` in [ContinuousWellPosedness.lean](Papers/arxiv_2502_06455/ContinuousWellPosedness.lean). In addition, eq. `(3.2)` in Theorem 2 writes $\|\psi\|_{1,\Omega}$ and $\|\mathbf{u}\|_{1,\Omega} + \|p\|_{0,\Omega}$ instead of the discrete fields $\psi_h, \mathbf{u}_h, p_h$; `existsUnique_discrete_weakSolution` states the stability estimates for $(\mathbf{u}_h, p_h, \psi_h)$.

## Source & Attribution

- **Original Work**: *Analysis of a finite element method for the Stokes--Poisson--Boltzmann equations*
- **Authors / Creators**: Abeer F. AlSohaim, Ricardo Ruiz-Baier, Segundo Villa-Fuentes
- **Copyright Notice**: Copyright © 2025 Abeer F. AlSohaim, Ricardo Ruiz-Baier, Segundo Villa-Fuentes
- **Source Identifiers**: `arXiv:2502.06455v2` (<https://arxiv.org/abs/2502.06455>), DOI <https://doi.org/10.21914/anziamproc.v66.19580>
- **License**: Creative Commons Attribution 4.0 International (CC BY 4.0), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Pursuant to Section 5 of CC BY 4.0 (<https://creativecommons.org/licenses/by/4.0/legalcode>), the Licensed Material is provided as-is and as-available without warranties of any kind.
- **Adaptation Notice**: This Lean 4 formalization and accompanying documentation constitute an AI-generated adapted work created from `arXiv:2502.06455v2`, translating and formalizing the mathematical definitions, theorems, and proofs into Lean 4.
- **Non-Endorsement Notice**: No endorsement of this formalization by the original authors or the Licensor is implied.
