# Formalization of `arXiv:2510.05704v1`

Lean 4 formalization of Saugata Ghosh, Dambaru Bhatta, and S. M. Mallikarjunaiah, *"A finite element model for thermomechanical stress-strain fields in transversely isotropic strain-limiting materials"* (`arXiv:2510.05704v1`, source: `Thermo_Elasticity_Latest.tex`).

## Source & Attribution

- **Title**: *A finite element model for thermomechanical stress-strain fields in transversely isotropic strain-limiting materials*
- **Author(s)**: Saugata Ghosh, Dambaru Bhatta, S. M. Mallikarjunaiah
- **Copyright**: Copyright © 2025 Saugata Ghosh, Dambaru Bhatta, S. M. Mallikarjunaiah (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.05704 (`arXiv:2510.05704v1`); arXiv math.NA
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

Because the paper's sole formal theorem (`Theorem`, Section 4.3, `Thermo_Elasticity_Latest.tex:258-259`) is refuted as stated by four independent counterexamples (see **Refuted Key Results** below), this formalization proves all sound definitions, tensor-spectral properties, constitutive laws, strong/weak formulations, conforming $Q_k$ finite-element spaces, and Lax–Milgram well-posedness for the thermal problem and admissible Picard iterates, together with formal disproofs and sharp replacements for the refuted claims in [Formalization Notes](#formalization-notes). The Section 6 numerical simulation runs (`MATLAB`/`deal.II` figures and tables) are numerical benchmarks rather than mathematical theorems, while the Section 6 geometry, boundary conditions, fiber orientations, and thermal loads are formalized alongside joint non-vacuity witnesses on the unit disk and slit plate (`exists_coercive_thermal_and_picard_unitDisk`, `exists_nontrivial_strongThermalProblem_unitDisk`, `exists_nontrivial_strongThermoMechanicalProblem_unitDisk`, `exists_nontrivial_sec6PlateBC_slitPlateDomain`).

## Refuted Key Results

Under all standing assumptions of Section 4.3 (`Thermo_Elasticity_Latest.tex:246-253`, verified jointly inhabitable by `Papers.arxiv_2510_05704.exists_standingBVPAssumptions_nonvacuous`) and using only standard Lean axioms, the formalization refutes the paper's key well-posedness theorem and three Section 3 constitutive claims (see [Formalization Notes](#formalization-notes) for mathematical details and exact sharp repairs):

- Theorem 4.3 (Thermo_Elasticity_Latest.tex:258) (`arXiv:2510.05704v1`) — refuted under all Section 4.3 standing assumptions (`Thermo_Elasticity_Latest.tex:246-253`) by `Papers.arxiv_2510_05704.disproof_theorem_pureTraction_nonUniqueness` (pure-traction rigid-body non-uniqueness, $\partial\Omega_D = \emptyset$), `Papers.arxiv_2510_05704.disproof_theorem_pureTraction_nonzeroTorque_nonExistence` (pure-traction nonzero-torque non-existence, $\partial\Omega_D = \emptyset$), `Papers.arxiv_2510_05704.disproof_theorem_pureDirichlet_largeStrain_nonExistence` (pure-Dirichlet large-strain non-existence, $\partial\Omega_D = \partial\Omega$), and `Papers.arxiv_2510_05704.disproof_theorem_omitted_anisotropy_SPD` (omitted transverse-isotropy positive-definiteness lower bound on $\gamma$, `Thermo_Elasticity_Latest.tex:247`).
- Claim 3a (Thermo_Elasticity_Latest.tex:147) (`arXiv:2510.05704v1`) — uniform $1/b$ Frobenius strain bound refuted when $\lambda_{\min}(\mathbb{E}) < 1$ (see also `Thermo_Elasticity_Latest.tex:133`) by `Papers.arxiv_2510_05704.not_bounded_by_inv_b_of_lamMin_lt_one` and `Papers.arxiv_2510_05704.not_bounded_by_inv_b_witness` (sharp characterization: `Papers.arxiv_2510_05704.forall_norm_strainResponse_le_inv_b_iff`).
- Claim 3d (Thermo_Elasticity_Latest.tex:156) (`arXiv:2510.05704v1`) — global quadratic coercivity refuted unconditionally by `Papers.arxiv_2510_05704.not_quadratic_coercive_strainResponse` (sharp linear-growth and local ball coercivity: `Papers.arxiv_2510_05704.strainResponse_coercive_sharp`, `Papers.arxiv_2510_05704.strainResponse_coercive_on_ball`).
- Claim 3 (Thermo_Elasticity_Latest.tex:135) (`arXiv:2510.05704v1`) — asymptotic $a \to \infty$ linear-limit claim refuted when $b\|\mathbb{K}^{1/2}[\boldsymbol{\sigma}]\| > 1$ by `Papers.arxiv_2510_05704.not_tendsto_atTop_a_compliance` (exact piecewise limit: `Papers.arxiv_2510_05704.tendsto_strainResponse_atTop_a`).

**Dependent downstream claims (depend on refuted `Theorem`):** `Theorem` (`Thermo_Elasticity_Latest.tex:258-259`) is the sole formal theorem environment in `Thermo_Elasticity_Latest.tex`, so there are no separate downstream theorem environments depending on it. The prose claims of unconditional global solvability of `eq:bvp1`/`eq:bvp3` and unconditional nonlinear Picard convergence (`Thermo_Elasticity_Latest.tex:323`) depend directly on the refuted theorem and are excluded rather than wrapped conditionally; in their place, Section 5 formalizes well-posedness for the linear thermal BVP, the linearized $b = 0$ step, each admissible Picard step `eq:wk7` satisfying $b\|\mathbb{E}^{1/2}[\boldsymbol{\epsilon}(\mathbf{u}_n)]\| \le \delta < 1$ a.e., and fixed-point equivalence with `eq:wk5`.

## Module Map

| Module | Source Sections | Content |
| :--- | :--- | :--- |
| [Papers/arxiv-2510.05704.lean](Papers/arxiv_2510_05704/) | — | Root barrel module exporting all 8 formalization leaves |
| [Kinematics.lean](Papers/arxiv_2510_05704/Kinematics.lean) | Section 2 | `Sym2Mat`, deformation gradient, Cauchy–Green tensors, Green–St. Venant & Almansi–Hamel strains, objectivity, linearized strain |
| [TransverseIsotropy.lean](Papers/arxiv_2510_05704/TransverseIsotropy.lean) | Sections 3–4 | Structural tensor $\mathbf{M}$, elasticity $\mathbb{E}$, compliance $\mathbb{K}$, adapted eigenbasis, SPD threshold, $\mathbb{E}^{1/2}$ & $\mathbb{K}^{1/2}$ |
| [Constitutive.lean](Papers/arxiv_2510_05704/Constitutive.lean) | Sections 3–4 | $\mathcal{\widetilde{F}}$, $\boldsymbol{\sigma}(\boldsymbol{\epsilon})$, $\boldsymbol{\sigma}_{\mathrm{Th}}$, hyperelastic $W^*$, monotonicity, Lipschitzness, limits, refutations |
| [MechanicalBVP.lean](Papers/arxiv_2510_05704/MechanicalBVP.lean) | Section 4.3 | $(W^{1,1})^2$ symmetric strain, $W^{1,1}$ trace & divergence theorem, `HasStandingBVPAssumptions`, `IsWeakMechanicalSolution`, non-vacuity & 4 theorem refutations |
| [StrongFormPDEs.lean](Papers/arxiv_2510_05704/StrongFormPDEs.lean) | Sections 4.1–4.2 | Classical gradient/divergence, thermal stress equilibrium equivalence, strong thermal & mechanical BVPs, and nontrivial unit-disk witnesses |
| [WeakFormulation.lean](Papers/arxiv_2510_05704/WeakFormulation.lean) | Sections 5.1, 5.3 | $H^1$ / $H^1_{\Gamma_D}$ thermal bilinear forms, $L^2$ strain embedding, Picard weight & bilinear form, semilinear mechanical form |
| [QuadrilateralFEM.lean](Papers/arxiv_2510_05704/QuadrilateralFEM.lean) | Section 5.2 | Conforming quadrilateral meshes `QuadCell2D`, $Q_k$ conforming FE spaces ($S_h^\theta, V_{h,0}^\theta, \mathbf{S}_h, \mathbf{V}_{h,0}$), finite dimensionality |
| [VariationalFEM.lean](Papers/arxiv_2510_05704/VariationalFEM.lean) | Sections 5.1–5.3, 6 | Thermal & admissible-Picard Lax–Milgram existence/uniqueness (continuous & FE), fixed-point equivalence, Section 6 slit plate BC witness & unit-disk non-vacuity |

## Formalization Notes

This document records compiled mathematical discrepancies identified in Saugata Ghosh, Dambaru Bhatta, and S. M. Mallikarjunaiah, *"A finite element model for thermomechanical stress-strain fields in transversely isotropic strain-limiting materials"* (`arXiv:2510.05704v1`, source file `Thermo_Elasticity_Latest.tex`), together with the corresponding standard-Lean-axioms counterexample and refutation theorems formalized in `Papers.arxiv_2510_05704`.

---

### 1. Mechanical BVP Well-Posedness (`Theorem`, `Thermo_Elasticity_Latest.tex:258-259`, `L246-253`)

The unnumbered `Theorem` in Section 4.3 (`Thermo_Elasticity_Latest.tex:258-259`) asserts that, under the standing assumptions (`L246-253`) of positive constants $a, b, \lambda, \mu > 0$, pure-traction net force balance (`eq:bvp2`, `L250`), and $\mathbf{u}_I \in (W^{1,1}(\Omega))^2$ with $\boldsymbol{\epsilon}(\mathbf{u}_I(\mathbf{x}))$ in a compact set a.e., the weak problem (`eq:bvp1`, `eq:bvp3`) admits a unique weak solution pair $(\mathbf{u}, \boldsymbol{\sigma}) \in (W^{1,1}(\Omega))^2 \times Sym(L^1(\Omega))^{2\times 2}$.

While the standing assumptions themselves are consistent and jointly satisfiable on a bounded connected Lipschitz domain (verified by `Papers.arxiv_2510_05704.exists_standingBVPAssumptions_nonvacuous`), the stated theorem is obstructed as formulated along four independent lines, each refuted under standard Lean axioms in `Papers/arxiv-2510.05704/MechanicalBVP.lean`:

1. **Pure-traction rigid-body non-uniqueness (`\partial\Omega_D = \emptyset`):** Condition `eq:bvp2` (`L250`) does not quotient out infinitesimal rigid motions $\mathbf{u}_{\mathrm{rot}}(x) = (-x_1, x_0)$. Even on the unit disk $\Omega = B(0,1)$ with $\mathbf{f} = \mathbf{0}$, $\mathbf{g} = \mathbf{0}$, $\mathbf{u}_I = \mathbf{0}$, and $\gamma = 0$, both $(\mathbf{0}, \mathbf{0})$ and $(\mathbf{u}_{\mathrm{rot}}, \mathbf{0})$ solve `eq:bvp3`.
   - Formal disproof: `Papers.arxiv_2510_05704.disproof_theorem_pureTraction_nonUniqueness`

2. **Pure-traction nonzero-torque non-existence (`\partial\Omega_D = \emptyset`):** Because `eq:bvp2` requires only $\int_\Omega \mathbf{f}\,dx + \int_{\partial\Omega_N}\mathbf{g}\,dS = \mathbf{0}$ and omits zero net moment ($\int_\Omega \mathbf{x} \times \mathbf{f}\,dx + \int_{\partial\Omega_N} \mathbf{x} \times \mathbf{g}\,dS = 0$), the divergence-free rotational body force $\mathbf{f}(x) = (-x_1, x_0)$ with $\mathbf{g} = \mathbf{0}$ on $\Omega = B(0,1)$ satisfies all stated assumptions for every $a, b, \lambda, \mu > 0$ and $\gamma \ge 0$, yet testing `eq:bvp3` against $\mathbf{w}(x) = (-x_1, x_0)$ (for which $\boldsymbol{\epsilon}(\mathbf{w}) = \mathbf{0}$) forces $0 = \int_\Omega \|x\|^2\,dx > 0$.
   - Formal disproof: `Papers.arxiv_2510_05704.disproof_theorem_pureTraction_nonzeroTorque_nonExistence`

3. **Pure-Dirichlet large-strain non-existence (`\partial\Omega_D = \partial\Omega`):** Every solution of the constitutive equation $\boldsymbol{\epsilon}(\mathbf{u}) = \mathcal{\widetilde{F}}(\boldsymbol{\sigma})$ satisfies the uniform trace ceiling $|\mathrm{tr}(\boldsymbol{\epsilon}(\mathbf{u}))| < \|\mathbb{K}^{1/2}[\mathbf{I}]\| / b$ (`Papers.arxiv_2510_05704.abs_symTrace_strainResponse_lt`). However, the data regularity hypothesis (`L252-253`) only requires $\boldsymbol{\epsilon}(\mathbf{u}_I)$ to take values in an arbitrary compact set of symmetric matrices. Taking $\mathbf{u}_I(x) = c\,\mathbf{x}$ with $c = \|\mathbb{K}^{1/2}[\mathbf{I}]\| / b + 1$ on $\Omega = B(0,1)$ (with $\mathbf{f} = \mathbf{0}, \mathbf{g} = \mathbf{0}$) satisfies every standing hypothesis for every $a, b, \lambda, \mu > 0$ and SPD $\mathbb{E}$, yet the $W^{1,1}$ divergence identity forces $\int_\Omega \mathrm{tr}(\boldsymbol{\epsilon}(\mathbf{u})) = \int_\Omega \mathrm{tr}(\boldsymbol{\epsilon}(\mathbf{u}_I)) = 2c|\Omega| > |\Omega|\,\|\mathbb{K}^{1/2}[\mathbf{I}]\| / b$, contradicting the constitutive bound.
   - Formal disproof: `Papers.arxiv_2510_05704.disproof_theorem_pureDirichlet_largeStrain_nonExistence`

4. **Omitted transverse-isotropy positive-definiteness threshold (`L247`, `L141`):** Item 1 (`Thermo_Elasticity_Latest.tex:247`) states that assuming $a, b, \lambda, \mu > 0$ ensures positive definiteness of the elasticity tensor $\mathbb{E}$ in `eq:ts1` (`L139`). In two dimensions, $\mathbb{E}$ is positive definite for all unit fibers $\mathbf{m}$ if and only if $\mu > 0$, $2\mu + \lambda > 0$, and $\gamma > -4\mu(\mu+\lambda)/(2\mu+\lambda)$ (`Papers.arxiv_2510_05704.isElasticitySPD_iff_posDef`, `Papers.arxiv_2510_05704.isElasticitySPD_iff_gt_neg_threshold`). Since $\gamma$ is left unconstrained by $a,b,\lambda,\mu > 0$, negative values such as $\mu = \lambda = 1, \gamma = -3$ render $\mathbb{E}$ indefinite.
   - Formal disproofs: `Papers.arxiv_2510_05704.disproof_theorem_omitted_anisotropy_SPD`, `Papers.arxiv_2510_05704.not_posDef_elasticity_of_le_neg_threshold`, `Papers.arxiv_2510_05704.elasticity_not_posDef_witness`

**Downstream impact:** `Theorem` (`L258-259`) is the sole formal theorem environment in `Thermo_Elasticity_Latest.tex`. Unconditional global solvability of `eq:bvp1`/`eq:bvp3` and unconditional convergence of the nonlinear Picard iteration (`L323`) depend on the refuted theorem and are excluded rather than wrapped conditionally; instead, the formalization establishes Lax–Milgram well-posedness for the thermal problem (`eq:wk1`), the linearized $b = 0$ Picard step, and every admissible Picard step (`eq:wk7`) satisfying $b\|\mathbb{E}^{1/2}[\boldsymbol{\epsilon}(\mathbf{u}_n)]\| \le \delta < 1$ a.e. (`Papers/arxiv-2510.05704/VariationalFEM.lean`).

---

### 2. Section 3 Constitutive Bounds and Asymptotics (`Thermo_Elasticity_Latest.tex:133-156`)

Three properties stated in Section 3 for the constitutive map $\mathcal{\widetilde{F}}(\boldsymbol{\sigma}) = \mathbb{K}[\boldsymbol{\sigma}] / (1 + (b\|\mathbb{K}^{1/2}[\boldsymbol{\sigma}]\|)^a)^{1/a}$ (`eq:rj4`, `L129`) require refinement as formulated:

1. **Uniform norm ceiling $1/b$ (`L133`, `L147` item `(a)`):** The paper claims $\sup_{\boldsymbol{\sigma}}\|\mathcal{\widetilde{F}}(\boldsymbol{\sigma})\| \le 1/b$ and $\|\mathcal{\widetilde{F}}(\mathbf{A})\| \le 1/b$ for all $\mathbf{A} \in Sym(\mathbb{R}^{2\times 2})$. For `eq:rj4`, the quantity bounded by $1/b$ is the $\mathbb{E}^{1/2}$-weighted norm $\|\mathbb{E}^{1/2}[\mathcal{\widetilde{F}}(\boldsymbol{\sigma})]\| < 1/b$ (`Papers.arxiv_2510_05704.norm_elasticitySqrt_strainResponse_lt`), whereas the Frobenius norm satisfies the sharp upper bound $\|\mathcal{\widetilde{F}}(\boldsymbol{\sigma})\| < (b\sqrt{\lambda_{\min}(\mathbb{E})})^{-1}$ (`Papers.arxiv_2510_05704.norm_strainResponse_lt`). We prove the exact equivalence $(\forall \boldsymbol{\sigma}, \|\mathcal{\widetilde{F}}(\boldsymbol{\sigma})\| \le 1/b) \iff 1 \le \lambda_{\min}(\mathbb{E})$ (`Papers.arxiv_2510_05704.forall_norm_strainResponse_le_inv_b_iff`) and refute the $1/b$ Frobenius bound whenever $\lambda_{\min}(\mathbb{E}) < 1$.
   - Formal disproofs: `Papers.arxiv_2510_05704.not_bounded_by_inv_b_of_lamMin_lt_one`, `Papers.arxiv_2510_05704.not_bounded_by_inv_b_witness` ($a = b = 1$, $\mu = \lambda = 1/8$, $\gamma = 0$ gives $\|\mathcal{\widetilde{F}}(S_3)\| = 4/3 > 1$).

2. **Global quadratic coercivity (`L156` item `(d)`):** Item `(d)` claims $\langle \mathcal{\widetilde{F}}(\mathbf{A}), \mathbf{A} \rangle \ge \tilde{c}_2 \|\mathbf{A}\|^2$ for some $\tilde{c}_2 > 0$ and all $\mathbf{A} \in Sym(\mathbb{R}^{2\times 2})$. Because $\|\mathcal{\widetilde{F}}(\mathbf{A})\|$ is uniformly bounded (`norm_strainResponse_lt`), $\langle \mathcal{\widetilde{F}}(\mathbf{A}), \mathbf{A} \rangle$ grows only linearly as $\|\mathbf{A}\| \to \infty$, so global quadratic coercivity fails for all $a > 0$, $b > 0$, SPD $\mathbb{E}$, and unit $\mathbf{m}$. The sharp lower bound (`Papers.arxiv_2510_05704.strainResponse_coercive_sharp`) yields local quadratic coercivity on every bounded ball $\{\|\boldsymbol{\sigma}\| \le R\}$ (`Papers.arxiv_2510_05704.strainResponse_coercive_on_ball`).
   - Formal disproof: `Papers.arxiv_2510_05704.not_quadratic_coercive_strainResponse`

3. **Asymptotic limit as $a \to \infty$ (`L135`):** Line 135 states that `eq:rj4` reduces to the classical linear model $\mathbb{K}[\boldsymbol{\sigma}]$ in the limit $b \to 0$ or $a \to \infty$. While the limit as $b \to 0^+$ is indeed $\mathbb{K}[\boldsymbol{\sigma}]$ everywhere (`Papers.arxiv_2510_05704.tendsto_strainResponse_nhdsWithin_zero_b`), the limit as $a \to \infty$ is piecewise (`Papers.arxiv_2510_05704.tendsto_strainResponse_atTop_a`): it equals $\mathbb{K}[\boldsymbol{\sigma}]$ when $b\|\mathbb{K}^{1/2}[\boldsymbol{\sigma}]\| \le 1$, and saturates at $(b\|\mathbb{K}^{1/2}[\boldsymbol{\sigma}]\|)^{-1}\mathbb{K}[\boldsymbol{\sigma}]$ when $b\|\mathbb{K}^{1/2}[\boldsymbol{\sigma}]\| > 1$.
   - Formal disproof: `Papers.arxiv_2510_05704.not_tendsto_atTop_a_compliance`

---

### 3. Section 6 Geometry and Boundary Notation Notes (`Thermo_Elasticity_Latest.tex:357-365`)

- **Edge-crack wording (`L357-358`, Figure 1 `Thermal_domain_latest.jpeg`):** Line 357 describes the horizontal crack $y = 0.5$, $0.5 \le x \le 1$ as *"extending from the left edge"*, whereas the coordinate specification $0.5 \le x \le 1$ on line 358 and Figure 1 (`Thermal_domain_latest.jpeg`) place the crack $\Gamma_c$ extending inward from the **right** edge $\Gamma_2$ ($x = 1$). The formalization follows Figure 1 and the explicit coordinates (`Papers.arxiv_2510_05704.gammaCrack`, `Papers.arxiv_2510_05704.slitPlateDomain`).
- **Slit-domain Lipschitz regularity (`L77`, `L355-358`):** The Section 6.1 slit square $(0,1)^2 \setminus \Gamma_c$ (`slitPlateDomain`) is open, bounded, and connected (`isOpen_slitPlateSet`, `isBounded_slitPlateDomain`, `isConnected_slitPlateDomain`), though not Lipschitz continuous across the two-sided crack $\Gamma_c$.
