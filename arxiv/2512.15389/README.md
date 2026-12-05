# Contact Geometry in Infinite Dimensions (`arXiv:2512.15389`)

Lean 4 formalization of Fraser Aidan Kelvin Sanders, *Contact geometry in infinite dimensions* (`arXiv:2512.15389`, math.SG, 2025).

## Source & Attribution

- **Title**: *Contact geometry in infinite dimensions*
- **Author(s)**: Fraser Aidan Kelvin Sanders
- **Copyright**: Copyright © 2025 Fraser Aidan Kelvin Sanders (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.15389 (`arXiv:2512.15389v1`); arXiv math.SG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All results are formalized in `namespace Papers.arxiv_2512_15389` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with no external axioms or `sorry`s.

- **Canonical carriers**: Sections 3–6 formalize smooth ($C^\infty$) normed- and Banach-modelled manifolds using `Mathlib` manifolds (`IsManifold I ∞ M`, `TangentSpace`, `TangentBundle`), while Appendix A holds for general real topological vector spaces. Differential geometry and PDE carriers use `TauCeti` differential forms, cotangent bundles, symplectic forms, contact forms, and Hodge star operators (`SmoothForm`, `SmoothTwoForm`, `mextDeriv`, `mlieDerivForm`, `CotangentBundle`, `IsSymplectic`, `IsContactForm`, `contactFlat`, `reebVectorField`, `SmoothForm.hodgeStar`), `PaperLib` Hodge–$L^2$ pairings (`hodgeInner`), `Mathlib` $L^p$ spaces (`Lp ℝ p μ`), and `TauCeti` Sobolev spaces (`Wkp (volume : Measure ℝ) (⊤ : Opens ℝ) 2 2`). For Examples 4.2, 4.7, and Section 5.2, `OneFormSpace` equips `SmoothForm I M ℝ 1` with the $L^2$ inner-product norm induced by `hodgeInner` (which is coarser than the $C^\infty$ Fréchet topology, so all continuous and smooth maps remain so in the Fréchet topology).
- **Scope**: Every compiled definition, lemma, proposition, theorem, remark, and example from Sections 3–6 and Appendix A of `arXiv:2512.15389` is formalized. Four repairable discrepancies found in the source preprint (Example 4.7, Section 5.2.1, Theorem 6.6 / Remark 6.8, and Examples 6.5 & 6.9) are accompanied by formal counterexamples and sharp repairs; see [Formalization Notes](#formalization-notes).
- **Notes on narrative remarks**: Remark 5.5's closing speculation on contact reduction by volume-preserving diffeomorphisms (explicitly noted as beyond the scope of the paper) is not a theorem; the 3D damped harmonic oscillator system itself is formalized. In Section 6.1.2, the invariance $\mathcal{L}_R \omega = 0$ is proved directly, while the qualitative reduction to a leafwise Darboux problem cites Teichmann (2001).

## Module Map

| Module | Paper Coverage |
| --- | --- |
| [`Papers/arxiv_2512_15389.lean`](Papers/arxiv_2512_15389/) | Top-level entry point re-exporting all modules below. |
| [`Papers/arxiv_2512_15389/Defs.lean`](Papers/arxiv_2512_15389/Defs.lean) | Appendix A (Definition A.1, Lemma A.2 codimension lemma, Definition A.3, Lemmas A.4–A.7 on TVS kernel splittings, duals of direct sums, and weak/strong symplectic direct sums); shared horizontal/vertical distributions and flat maps for contact, almost contact, and cocontact manifolds. |
| [`Papers/arxiv_2512_15389/ContactManifolds.lean`](Papers/arxiv_2512_15389/ContactManifolds.lean) | Section 3: Theorem 3.2 (TFAE characterization of weakly contact forms), Definitions 3.3–3.7, Theorem 3.6 (co-orientability), Reeb vector field uniqueness, Definition 3.9 & Theorem 3.10 (strongly contact manifolds), Definition 3.11 & Theorem 3.12 (non-vanishing of $\eta \wedge (d\eta)^k$), Lemma 3.13 (symplectic orthogonal complements), and Lemma 3.14 (involutivity of $\mathcal{H} \cap \mathcal{V}$). |
| [`Papers/arxiv_2512_15389/Constructions.lean`](Papers/arxiv_2512_15389/Constructions.lean) | Section 4: Theorem 4.1 (contactizations `realProdContactForm` on $\mathbb{R} \times M$ and `circleProdContactForm` on $S^1 \times M$), Example 4.3 (jet bundle $\mathbb{R} \times T'M$), Example 4.4 ($\mathbb{R} \times E \times E'$ and $\mathbb{R} \times L^p \times L^q$, strong when $p = q = 2$), Definition 4.5 (dual pairings `IsDualPairing`), and Theorem 4.6 (level sets of contact type). |
| [`Papers/arxiv_2512_15389/FrechetForms.lean`](Papers/arxiv_2512_15389/FrechetForms.lean) | Examples 4.2 and 4.7 on $\Omega^1(M)$ of a closed oriented Riemannian 2-manifold (`OneFormSpace`, equipped with the Hodge–$L^2$ inner-product norm; orthographic charts on $H^{-1}(c)$, contact splitting, repaired projection onto $\mathcal{H}_\alpha$, and counterexample to the printed projection); Section 5.2 (contact Hamiltonian system on $\mathbb{R} \times \Omega^1(M)$, global flow, exact local matrix flow, and counterexample for non-conformal metrics); Remark 5.5 (3D damped harmonic oscillator). |
| [`Papers/arxiv_2512_15389/HamiltonianDynamics.lean`](Papers/arxiv_2512_15389/HamiltonianDynamics.lean) | Section 5.1: Definitions 5.1–5.2 (contactomorphisms, contact vector fields, Hamiltonian functions and vector fields), Theorem 5.3 (characterization and uniqueness of $X_H$), and Remark 5.4 (dissipation law and exponential decay for $R(H) \equiv \kappa$). |
| [`Papers/arxiv_2512_15389/CosymplecticCocontact.lean`](Papers/arxiv_2512_15389/CosymplecticCocontact.lean) | Section 6 theory: Theorem 6.1 (almost contact TFAE), Definitions 6.2–6.4 (cosymplectic structures, Reeb and evolution vector fields), Section 6.1.2 ($\mathcal{L}_R \omega = 0$), Theorem 6.6 & Remark 6.8 (counterexample on $\mathbb{R}^4$ to the literal degeneracy hypothesis, and sharp cocontact TFAE assuming $\mathcal{V}_t \ne 0$ and $\mathcal{V}_z \ne 0$), cocontact Reeb fields $R_t, R_z$, and cocontact Hamiltonian vector field uniqueness. |
| [`Papers/arxiv_2512_15389/SobolevWave.lean`](Papers/arxiv_2512_15389/SobolevWave.lean) | Sobolev $W_2^2(\mathbb{R})$ integration by parts and $L^2(\mathbb{R})$ density infrastructure; Section 5.3 (the damped wave equation on $\mathbb{R} \times W_2^2(\mathbb{R}) \times W_2^2(\mathbb{R})$ as an infinite-dimensional contact Hamiltonian system). |
| [`Papers/arxiv_2512_15389/SobolevSourceWave.lean`](Papers/arxiv_2512_15389/SobolevSourceWave.lean) | Section 6.1.1 (Example 6.5: wave equation with source term on $\mathbb{R} \times W_2^2(\mathbb{R}) \times W_2^2(\mathbb{R})$, general $U$, quadratic source, and linear source with sign counterexample and sharp repair) and Section 6.2 (Example 6.9: damped wave equation with source term on $\mathbb{R} \times \mathbb{R} \times W_2^2(\mathbb{R}) \times W_2^2(\mathbb{R})$ with sign counterexample and sharp repair). |

## Formalization Notes

This document records verified mathematical discrepancies found in the compiled LaTeX source of Fraser Aidan Kelvin Sanders, *Contact geometry in infinite dimensions* (`arXiv:2512.15389`). Every item below is repairable; for each item, the formalization proves both a counterexample to the literal statement under standard Lean axioms and the sharp repaired statement.

### 1. Example 4.7: Normalization constants and horizontal projection on $H^{-1}(c) \subset \Omega^1(M)$

- **Location**: `050_contact_trivial_bundles.tex`, lines 128–143, 152–153, and 171–172 (`arXiv:2512.15389`).
- **Discrepancies**:
  1. **Projection formula (lines 171–172)**: The paper defines the projection $\pi : T_\alpha \mathfrak{N} \to \mathcal{H}_\alpha = \langle \alpha \rangle^\perp \cap \langle *\alpha \rangle^\perp$ by
     $$\pi(\beta) = \beta - \left(\int_M *\alpha \wedge \beta\right)\alpha.$$
     Since $T_\alpha \mathfrak{N} = \ker dH_\alpha = \langle \alpha \rangle^\perp = \{\beta \mid \int_M *\alpha \wedge \beta = 0\}$, this map acts as the identity on all of $T_\alpha \mathfrak{N}$: in particular, for every $\alpha \ne 0$, $*\alpha \in T_\alpha \mathfrak{N}$ satisfies $\pi(*\alpha) = *\alpha \ne 0$ and $*\alpha \notin \mathcal{H}_\alpha$.
  2. **Normalization factors (lines 130, 139–143, 152–153)**: For $H(\alpha) = \frac{1}{2}(\alpha \mid \alpha)$, the level set $H^{-1}(1)$ has $(\alpha \mid \alpha) = 2$ (not $1$), so the unit sphere is $H^{-1}(\frac{1}{2})$ while on $H^{-1}(c)$ ($c > 0$) the orthographic chart and inverse normalize by $2c$ and $dH_\alpha(Y_\alpha) = 2H(\alpha) = 2c$ (equal to $2$ on $H^{-1}(1)$ and $1$ on $H^{-1}(\frac{1}{2})$). Likewise, for $Y_\alpha = \alpha$, $d(\iota_Y \omega) = 2\omega$ rather than $\omega$ (which still satisfies the contact-type hypothesis $d(\iota_Y \omega) = f\omega$ of Theorem 4.6 with $f \equiv 2$).
- **Counterexamples & Repairs** (`Papers/arxiv_2512_15389/FrechetForms.lean`):
  - Counterexamples: `Papers.arxiv_2512_15389.ex47_paper_proj_counterexample` and `Papers.arxiv_2512_15389.ex47_paper_proj_counterexample_unit`.
  - Sharp repairs: `Papers.arxiv_2512_15389.ex47_proj`, `Papers.arxiv_2512_15389.ex47_proj_mem_hor`, `Papers.arxiv_2512_15389.ex47_proj_eq_zero_iff`, and `Papers.arxiv_2512_15389.ex47_contact_splitting` give the exact projection $\pi_{\mathrm{rep}}(\beta) = \beta - \frac{\int_M \alpha \wedge \beta}{(\alpha \mid \alpha)}(*\alpha)$; `Papers.arxiv_2512_15389.orthoChart`, `Papers.arxiv_2512_15389.orthoChartInv`, `Papers.arxiv_2512_15389.ex47_dH_Y`, and `Papers.arxiv_2512_15389.ex47_mextDeriv_iotaY` establish the exact formulas for arbitrary $c > 0$.

### 2. Section 5.2.1: Local-coordinate flow matrix for general Riemannian metrics

- **Location**: `060_Hamiltonian_dynamics.tex`, lines 185–196 (`arXiv:2512.15389`).
- **Discrepancy**: After computing the eigenvalues $\lambda = -\frac{\kappa}{2} \pm i$ of the $2 \times 2$ local flow matrix $A = J_g - \frac{\kappa}{2} I$, where
  $$J_g = \sqrt{\det g}\begin{pmatrix} g^{12} & -g^{11} \\ g^{22} & -g^{12} \end{pmatrix}, \qquad J_g^2 = -I,$$
  the paper writes the local solution as
  $$\begin{pmatrix}\alpha_1(t) & \alpha_2(t)\end{pmatrix} = \begin{pmatrix}\alpha_1(0) & \alpha_2(0)\end{pmatrix} \begin{pmatrix}\cos t & -\sin t \\ \sin t & \cos t\end{pmatrix} e^{-\kappa t / 2}.$$
  Because $e^{t A} = e^{-\kappa t/2}(\cos t \cdot I + \sin t \cdot J_g)$, this rotation formula holds if and only if $J_g = \begin{pmatrix} 0 & -1 \\ 1 & 0 \end{pmatrix}$, i.e. $g = \lambda I$ is conformal to the Euclidean metric in the chosen coordinates. For a general positive-definite metric such as $g = \mathrm{diag}(4, 1)$ (where $J_g = \begin{pmatrix} 0 & -1/2 \\ 2 & 0 \end{pmatrix}$), the printed formula does not satisfy the ODE $\dot{\alpha} = \alpha A$ (its derivative at $t = 0$ fails for $\alpha(0) = (1, 0)$).
- **Counterexample & Repair** (`Papers/arxiv_2512_15389/FrechetForms.lean`):
  - Counterexample: `Papers.arxiv_2512_15389.sec52_local_flow_counterexample`.
  - Sharp repairs: `Papers.arxiv_2512_15389.hasDerivAt_localFlowSol` (general metric $g$) and `Papers.arxiv_2512_15389.localFlowSol_conformal` (exact recovery of the rotation matrix when $g = \lambda I$, $\lambda > 0$).

### 3. Theorem 6.6 & Remark 6.8: Degeneracy hypothesis for cocontact manifolds

- **Location**: `930_Cosymplectic_structure.tex`, lines 119–154 and 160–162 (`arXiv:2512.15389`).
- **Discrepancy**: Theorem 6.6 assumes that $d\eta|_{\mathcal{H}_t}$ and $d\eta|_{\mathcal{H}_z}$ are degenerate on their respective domains and uses this in the proof of $(3) \Rightarrow (1)$ (line 153) to claim that $\mathcal{V}_t = \ker d\eta \cap \mathcal{H}_z$ and $\mathcal{V}_z = \ker d\eta \cap \mathcal{H}_t$ are each non-trivial (where $\mathcal{V} = \ker d\eta$ is the full kernel of $d\eta$ on $TM$). However, degeneracy of a restricted 2-form $d\eta|_{\mathcal{H}_t}$ only produces a nonzero vector in $\ker(d\eta|_{\mathcal{H}_t}) \subset \mathcal{H}_t$, not in $\ker(d\eta) \cap \mathcal{H}_t = \mathcal{V}_z$. Indeed, on $M = \mathbb{R}^4$ with coordinates $(x_1, y_1, x_2, y_2)$,
  $$\theta = dx_1, \qquad \eta = e^{x_1}\,dy_1 + x_2\,dy_2,$$
  we have $d\theta = 0$, $d\eta = e^{x_1}\,dx_1 \wedge dy_1 + dx_2 \wedge dy_2$ is globally symplectic ($\mathcal{V} = \ker d\eta = \{0\}$), both $d\eta|_{\mathcal{H}_t}$ and $d\eta|_{\mathcal{H}_z}$ are pointwise degenerate (as 2-forms on 3-dimensional subspaces), and conditions (2) ($d\eta|_{\mathcal{H}_{tz}}$ weakly non-degenerate) and (3) ($\flat_{\theta,\eta}$ injective) both hold, yet $\mathcal{V}_t = \mathcal{V}_z = \{0\}$ and condition (1) ($TM = \mathcal{H}_{tz} \oplus \mathcal{V}_t \oplus \mathcal{V}_z$) fails at every point. (Remark 6.8 also contains the typo "non-degenerate" where "degenerate" is intended, and asserts the finite-dimensional automatic non-triviality of $\mathcal{V}_t, \mathcal{V}_z$, which this 4-dimensional example also refutes.)
- **Counterexample & Repair** (`Papers/arxiv_2512_15389/CosymplecticCocontact.lean`):
  - Counterexample: `Papers.arxiv_2512_15389.cocontact_literal_theorem_counterexample` (supported by `cocontactCounterexample_deg_horT`, `cocontactCounterexample_deg_horZ`, `cocontactCounterexample_weaklyNondegenerateOn_horTZ`, `cocontactCounterexample_flat_injective`, and `cocontactCounterexample_not_splitting`).
  - Sharp repair: `Papers.arxiv_2512_15389.cocontact_tfae` proves the equivalence of (1), (2), and (3) under the exact sharp standing hypothesis that $\mathcal{V}_t(p) \ne \{0\}$ and $\mathcal{V}_z(p) \ne \{0\}$ for all $p \in M$ (together with $d\theta = 0$).

### 4. Examples 6.5 & 6.9: Sign of the linear source term in the wave and damped wave equations

- **Location**: `930_Cosymplectic_structure.tex`, lines 101–106 (Example 6.5) and lines 178–182 (Example 6.9) (`arXiv:2512.15389`). (In addition, line 97 in Example 6.5 displays an intermediate factor of $2$ in $dU^Q_{(q,t)}(\hat{q}) = \int_\mathbb{R} 2(q - u(t))\hat{q}\,dx$ for $U(t,q) = \frac{1}{2}\int_\mathbb{R}(q - u(t))^2\,dx$, though lines 98–99 cancel it and state the correct PDE $q_{tt} = q_{xx} - q + u(t)$.)
- **Discrepancies**:
  1. **Example 6.5 (lines 101–106)**: With $U(t, q) = +\int_\mathbb{R} q \cdot u(t)\,dx$, the functional derivative is $f^U_{(t,q)} = +u(t)$, so the evolution equation $\hat{p}_H = q_{xx} - f^U_{(t,q)}$ (line 88) yields $q_{tt} = q_{xx} - u(t)$, not $q_{tt} = q_{xx} + u(t)$ (line 106). To obtain $q_{tt} = q_{xx} + u(t)$, the potential must be $U(t, q) = -\int_\mathbb{R} q \cdot u(t)\,dx$.
  2. **Example 6.9 (lines 178–182)**: Similarly, with $H = \kappa z + \int_\mathbb{R} q \cdot u(t)\,dx + \frac{1}{2}\int_\mathbb{R}((q')^2 + p^2)\,dx$, the cocontact Hamiltonian equation yields $\hat{p} = q_{xx} - \kappa p - u(t)$, giving $q_{tt} = q_{xx} - \kappa q_t - u(t)$ rather than $q_{tt} = q_{xx} - \kappa q_t + u(t)$ (line 182). Changing the source term to $-\int_\mathbb{R} q \cdot u(t)\,dx$ yields $q_{tt} = q_{xx} - \kappa q_t + u(t)$.
- **Counterexamples & Repairs** (`Papers/arxiv_2512_15389/SobolevSourceWave.lean`):
  - Counterexamples: `Papers.arxiv_2512_15389.cosymplectic_linearSource_sign_counterexample` and `Papers.arxiv_2512_15389.cocontact_dampedWave_sign_counterexample`.
  - Sharp repairs: `Papers.arxiv_2512_15389.cosymplecticWave_linearSource_pde` (general sign $s$), `Papers.arxiv_2512_15389.cosymplecticWave_linearSource_repaired_pde` ($s = -1$), `Papers.arxiv_2512_15389.cocontactWave_integral_curve_pde` (general sign $s$), and `Papers.arxiv_2512_15389.cocontactWave_repaired_integral_curve_pde` ($s = -1$).
