# Energy-Consistent Dynamic Fracture Phase Field Models (`arXiv:2506.14788v1`)

Lean 4 formalization of Miah, Wakida, and Kimura, *"Energy-consistent dynamic fracture phase field models: unilateral constraints and finite element simulations"* (`arXiv:2506.14788v1`, `Wave_NP-F-PFM-arXiv-v3.tex`).

## Formalization Notes

All notes below refer to the compiled LaTeX source `Wave_NP-F-PFM-arXiv-v3.tex` (`arXiv:2506.14788v1`).

### 1. Sign of the Negative-Part Factorization in Section 4.2 (Line 598)

- **Source location**: Section 4.2, unnumbered display equation on line 598 of `Wave_NP-F-PFM-arXiv-v3.tex` (`arXiv:2506.14788v1`).
- **Note**: Using $(a)_- = \max(-a, 0) \ge 0$ (defined on line 426) and the indicator $\xi[u](x) = 1$ if $\operatorname{div} u(x) \ge 0$ else $0$ (line 590), line 598 writes
  $$(\operatorname{div} u)_- = (1 - \xi[u]) \operatorname{div} u.$$
  When $\operatorname{div} u(x) < 0$, we have $\xi[u](x) = 0$, so $(1 - \xi[u](x))\operatorname{div} u(x) = \operatorname{div} u(x) < 0$, whereas $(\operatorname{div} u)_-(x) = -\operatorname{div} u(x) > 0$. (Note that the subsequent expression for $\tilde{\sigma}^\dagger[u, \xi, z]$ on line 605 uses the plus sign $+\lambda^*(1 - \xi)(\operatorname{div} u)I$, which corresponds to $-\sigma_-[u]$ and is unaffected.)
- **Counterexample**: `Papers.arxiv_2506_14788.counterexample_div_negPart_formula` (`Papers/arxiv-2506.14788/BenchmarkAndErrata.lean`), evaluated on the compressive displacement $u(x) = -x$ on $\mathbb{R}^2$ ($\operatorname{div} u = -2$, $(\operatorname{div} u)_- = 2 \ne -2$).
- **Formalized statement**: `Papers.arxiv_2506_14788.negPart_eq_neg_one_sub_indicator_mul` (`Papers/arxiv-2506.14788/UnilateralTimeDiscretization.lean`), proving $(s)_- = -(1 - \xi(s)) s$.

### 2. Factor of `2` in the Linearized Unilateral Energy Density `\tilde{W}_+` (Lines 607 and 612)

- **Source location**: Section 4.2, unnumbered display equations on lines 607 and 612 of `Wave_NP-F-PFM-arXiv-v3.tex` (`arXiv:2506.14788v1`).
- **Note**: Line 607 defines
  $$\tilde{W}_+(u, \xi) \coloneqq \lambda^* \xi (\operatorname{div} u)^2 + \mu |e_D[u]|^2$$
  and line 612 asserts $\tilde{W}_+(u, \xi[u]) = W_+(u)$ a.e. in $\Omega$. From the definition $W_+(u) = \sigma_+[u] : e[u]$ with $\sigma_+[u] = \lambda^* (\operatorname{div} u)_+ I + 2\mu e_D[u]$ (lines 428 and 437), the deviatoric term carries a factor of $2$:
  $$W_+(u) = \lambda^* (\operatorname{div} u)_+^2 + 2\mu |e_D[u]|^2.$$
  With $\mu$ instead of $2\mu$, $\tilde{W}_+(u, \xi[u]) = W_+(u) - \mu |e_D[u]|^2 \ne W_+(u)$ whenever $\mu \ne 0$ and $e_D[u] \ne 0$.
- **Counterexample**: `Papers.arxiv_2506_14788.counterexample_linearized_unilateral_energy_factor` (`Papers/arxiv-2506.14788/BenchmarkAndErrata.lean`), evaluated on pure shear $e = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ in $d = 2$ with $\lambda = \mu = 1$ ($2 \ne 4$).
- **Formalized statement**: `Papers.arxiv_2506_14788.repairedLinearizedUnilateralEnergy` and `Papers.arxiv_2506_14788.repairedLinearizedUnilateralEnergy_self_eq` (`Papers/arxiv-2506.14788/UnilateralTimeDiscretization.lean`), establishing $\tilde{W}_+(e, \xi(\operatorname{tr} e)) = W_+(e)$ with the factor $2\mu$.

### 3. Missing Shear Prefactor `2\mu (1 - z^{k-1})^2` in Eq. (4.5) (Line 663)

- **Source location**: Section 4.2, Eq. (4.5) on line 663 of `Wave_NP-F-PFM-arXiv-v3.tex` (`arXiv:2506.14788v1`).
- **Note**: Integrating the strong form (4.4a)–(4.4c) against a test function $v \in V$ yields (line 630)
  $$\int_\Omega \tilde{\sigma}^\dagger[u^k, \xi^{k-1}, z^{k-1}] : e[v]\,dx = \int_\Omega \left(\eta^{k-1}(\operatorname{div} u^k)(\operatorname{div} v) + 2\mu (1 - z^{k-1})^2 e[u^k] : e[v]\right)\,dx.$$
  Equation (4.5) (line 663) writes
  $$\int_\Omega \left(\eta^{k-1}(\operatorname{div} u^k)(\operatorname{div} v) + e[u^k] : e[v]\right)\,dx + \frac{\rho}{\tau^2}\int_\Omega u^k \cdot v\,dx = \frac{\rho}{\tau^2}\int_\Omega \tilde{u}^{k-1} \cdot v\,dx,$$
  omitting the prefactor $2\mu (1 - z^{k-1})^2$ multiplying $e[u^k] : e[v]$.
- **Counterexample**: `Papers.arxiv_2506_14788.counterexample_weak_unilateral_step_factor` (`Papers/arxiv-2506.14788/BenchmarkAndErrata.lean`), evaluated at $d = 2$, $\lambda = \mu = 1$, $\xi = 1$, $z = 0$, and pure shear $e_U = e_V = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ ($2 \ne 4$).
- **Formalized statement**: `Papers.arxiv_2506_14788.IsRepairedWeakUnilateralDispStep` and `Papers.arxiv_2506_14788.existsUnique_repairedWeakUnilateralDispStep` (`Papers/arxiv-2506.14788/UnilateralTimeDiscretization.lean`), restoring the prefactor $2\mu (1 - z^{k-1})^2$ and proving unique solvability via the Lax–Milgram theorem.

## Source & Attribution

- **Title**: *Energy-consistent dynamic fracture phase field models: unilateral constraints and finite element simulations*
- **Author(s)**: Md Mamun Miah, Ryuhei Wakida, Masato Kimura
- **Copyright**: Copyright © 2025 Md Mamun Miah, Ryuhei Wakida, Masato Kimura (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.14788 (`arXiv:2506.14788v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, constitutive laws, energy dissipation identities, time-discrete weak formulations, Lax–Milgram existence and uniqueness theorems, benchmark domain and material parameter properties, and algebraic discrepancy repairs are proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized analytical content**:
  - **Section 2**: Fourth-order elasticity tensors, index symmetries, coercivity condition (Eq. (2.1)), isotropic Hooke–Lamé stress (Eq. (2.2)) and coercivity constant $c_* = 2\mu + d \min(\lambda, 0) > 0$, elastic energy density $W(u)$ (Eq. (2.3)), damaged stress $\sigma[u,z] = (1-z)^2 \sigma[u]$ (Eq. (2.5)), total energy $E(t, u, v, z)$ (Eqs. (2.6)–(2.8)), external force power $\dot{F}(t, u, z)$ (Eq. (2.9)), intermediate differentiation/integration-by-parts identities (Eqs. (2.11)–(2.16)), Theorem 2.1 (Eq. (2.10)), and its quasi-static ($\rho = 0$) specialization.
  - **Section 3**: Deviatoric strain $e_D[u]$, bulk modulus $\lambda^* = \lambda + 2\mu/d$, Jordan stress decomposition $\sigma[u] = \sigma_+[u] - \sigma_-[u]$ (Eq. (3.1)), unilateral driving energy density $W_+(u) = \lambda^* (\operatorname{div} u)_+^2 + 2\mu |e_D[u]|^2$, unilateral damaged stress $\sigma^\dagger[u, z] = (1-z)^2\sigma_+[u] - \sigma_-[u]$, unilateral energy $E^\dagger$ (Eq. (3.3)), external power $\dot{F}^\dagger$ (Eq. (3.4)), and Theorem 3.2 (Eq. (3.5)).
  - **Section 4**: Uniform time discretization ($\tau = T/m$, Eq. (4.1)), weak displacement formulation (Eq. (4.3)) and Lax–Milgram existence and uniqueness via Korn's first clamped inequality, weak phase-field step ($\tilde{z}^k$) and Lax–Milgram well-posedness, irreversibility projection $z^k = \max(\tilde{z}^k, z^{k-1})$ (Eq. (4.2f)), divergence sign indicator $\xi[u]$, linearized unilateral stress $\tilde{\sigma}^\dagger[u, \xi, z]$, repaired linearized energy density $\tilde{W}_+(u, \xi)$, effective bulk modulus $\eta$ decomposition, and Lax–Milgram existence and uniqueness for the repaired unilateral displacement scheme (repaired Eq. (4.5)).
  - **Section 5.1**: Rectangular fault domain $\Omega = (-1/2, 1/2) \times (-1, 1)$, mixed boundary decomposition $(\Gamma_D, \Gamma_N)$, smooth oblique initial crack profile $z_0(x) \in (0, 1)$, nondimensional benchmark parameters ($E_Y = 50$, $\nu_P = 0.29$), coercivity of the benchmark isotropic elasticity tensor, P-wave speed $v_p$, and incident plane P-wave $u_{\mathrm{ini}}(x, t)$.
- **Out of scope**: Sections 5.2–5.3 report FreeFEM P1 finite-element numerical simulations and qualitative plots of wave speed and damage evolution rather than analytical theorems.

## Module Map

| Module | Paper Sections | Key Contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2506.14788.lean` | All | Top-level umbrella importing all paper modules |
| `Papers/arxiv-2506.14788/ConstitutiveTensors.lean` | Sections 2–3 | Elasticity tensors, isotropic coercivity, unilateral stress split $\sigma_\pm[u]$, $W_+(u)$, $\sigma^\dagger[u, z]$, pointwise time derivatives (Eqs. (2.11), (3.6)) |
| `Papers/arxiv-2506.14788/EnergyDissipation.lean` | Sections 2–3 | Energy functionals $E, E^\dagger$, injection rates $\dot{F}, \dot{F}^\dagger$, unidirectional flow lemma (Eq. (2.16)), Theorems 2.1 and 3.2 |
| `Papers/arxiv-2506.14788/TimeDiscretization.lean` | Sections 4, 4.1 | Time grid, weak forms (Eq. (4.3)), $\tilde{z}^k$, Lax–Milgram well-posedness, irreversibility (Eq. (4.2f)) |
| `Papers/arxiv-2506.14788/UnilateralTimeDiscretization.lean` | Section 4.2 | Divergence indicator $\xi[u]$, linearized unilateral stress $\tilde{\sigma}^\dagger$, repaired $\tilde{W}_+$, $\eta$ decomposition, repaired weak step well-posedness |
| `Papers/arxiv-2506.14788/BenchmarkAndErrata.lean` | Section 5.1, Section 4.2 | Fault-rupture domain and initial crack $z_0 \in (0, 1)$, benchmark parameters, non-degenerate classical solution witness, Section 4.2 counterexamples |
| `## Formalization Notes` | Section 4.2 | Formalization notes and counterexamples for three Section 4.2 algebraic typos |
