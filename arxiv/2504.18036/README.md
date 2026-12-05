# Direct Sampling Method to Retrieve Small Objects from Two-Dimensional Limited-Aperture Scattered Field Data

Lean 4 formalization of Won-Kwang Park, *"Direct sampling method to retrieve small objects from two-dimensional limited-aperture scattered field data"* (`arXiv:2504.18036v1`, `DOI: 10.3390/math13182923`).

All definitions, theorems, and counterexamples live inside `namespace Papers.arxiv_2504_18036` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Scope & Formalization Summary

* **Formalized in full**:
  * **Section 2** (`Setup.lean`): dielectric contrast $\mathcal{O}(\mathbf{r}) = (\varepsilon(\mathbf{r}) - \varepsilon_{\mathrm{b}})/(\varepsilon_{\mathrm{b}}\mu_{\mathrm{b}})$, wavenumber $k = 2\pi f\sqrt{\varepsilon_{\mathrm{b}}\mu_{\mathrm{b}}}$, 2D outgoing Helmholtz Green's function $G(\mathbf{x}, \mathbf{y}) = -\frac{i}{4} H_0^{(1)}(k\|\mathbf{x}-\mathbf{y}\|)$ with far-field asymptotic error $O(|\mathbf{x}|^{-3/2})$, single-layer potential, Born integral, and multi-object mean-value-theorem (MVT) scattered-field representations with quantitative MVT approximation bounds.
  * **Section 3** (`Setup.lean`, `JacobiAngerArc.lean`, `SingleSource.lean`): bistatic circular arrays, active and blocked receiver sets $\mathcal{I}(m)$ and $\mathcal{J}(m)$, uniform cardinality invariance when $M \mid N$, converted measurement vector $\mathbb{S}(C, m)$, single-source indicator $\mathfrak{F}_{\mathrm{DSM}}(\mathbf{r}, m, C) \in [0, 1]$, cosine Jacobi–Anger series, exact symmetric-arc integrals via $\mathrm{sinc}$, disturbance factors $\mathcal{E}_{1,\mathrm{exact}}$ and $\mathcal{E}_2$, **Theorem 3.1** (Eqs. (9)–(10)) with explicit far-field and quadrature error bounds, and **Discussions 3.1–3.4**.
  * **Section 4** (`MultiSource.lean`, `MultiSourceProperties.lean`): multi-source measurement arrangement $\mathbb{M}(C)$, transmitter test vector $\mathbb{P}(\mathbf{r})$, multi-source indicator $\mathfrak{F}_{\mathrm{MSM}}(\mathbf{r}, C) \in [0, 1]$, $2\pi$-periodic Fourier-Bessel orthogonality identities, **Theorem 4.1** (Eq. (17)) with explicit error bounds, and **Discussions 4.1–4.3**, including the global origin peak inequality via Neumann's Bessel-squared identity $\sum_{n \in \mathbb{Z}} J_n(x)^2 = 1$.
  * **Section 5** (`FresnelValidation.lean`): exact 2D Fresnel experimental benchmark geometry ($M = 36$, $N = 72$, $P = 0.72\text{ m}$, $Q = 0.76\text{ m}$, $f = 4\text{ GHz}$, disjoint circular inclusions $D_1, D_2 \subset [-0.1, 0.1]^2$), exact active/blocked receiver counts ($49/23$, $25/47$, $13/59$, $1/71$) for $\alpha \in \{60^\circ, 120^\circ, 150^\circ, 180^\circ\}$, joint non-vacuity witnesses for Theorems 3.1 and 4.1, and compiling counterexamples for the discrepancies recorded in `## Formalization Notes`.
* **Not formalized**: numerical PDE/integral solvers and figure plots (`Examples 5.1–5.5`, Figures 2–8) generating synthetic/experimental Fresnel scattered-field matrices.

## Module Mapping

| Paper Section | Lean Module | Key Declarations |
| --- | --- | --- |
| §2 & §3.1 | `Papers/arxiv_2504_18036/Setup.lean` | `wavenumber`, `objectContrast`, `helmholtzGreen2D`, `exists_norm_helmholtzGreen2D_farField_sub_le`, `bornScatteredField`, `mvtScatteredField`, `norm_bornScatteredField_sub_mvtScatteredField_le`, `activeRxSet`, `missingRxSet`, `card_activeRxSet_eq_of_dvd`, `convertedMeasurement`, `dsmIndicatorSingle` |
| §3.2 (Jacobi–Anger) | `Papers/arxiv_2504_18036/JacobiAngerArc.lean` | `hasSum_cexp_I_mul_cos`, `hasSum_integral_cexp_I_mul_cos`, `disturbFactor1`, `disturbFactor2`, `integral_activeArc_cexp_eq`, `integral_missingArc_cexp_eq`, `tendsto_disturbFactor1_nhdsGT_zero`, `tendsto_besselJ_zero_add_disturbFactor1_nhdsLT_pi`, `norm_cexp_inner_unitVec2D_sub_le` |
| §3.2–§3.3 (Theorem 3.1) | `Papers/arxiv_2504_18036/SingleSource.lean` | `singleSourcePhi`, `singleSourcePsi`, `l2Inner_convertedMeasurement_rxTestVec_eq`, `norm_l2Inner_zero_C_sub_phi_le`, `norm_l2Inner_singleSource_sub_asymp_le`, `abs_dsmIndicatorSingle_sub_structure_le`, `norm_singleSourcePsi_le_at_zero`, `tendsto_singleSourcePhi_nhdsGT_zero`, `tendsto_singleSourcePhi_nhdsLT_pi`, `singleSource_target_dominates_of_norm_C_lt` |
| §4.1–§4.2 (Theorem 4.1) | `Papers/arxiv_2504_18036/MultiSource.lean` | `multiSourceVec`, `txTestVec`, `dsmIndicatorMultiple`, `multiSourceLambda`, `multiSourceGamma`, `integral_activeArc_angular_avg_eq`, `integral_missingArc_angular_avg_eq`, `norm_l2Inner_multiSource_sub_asymp_le`, `abs_dsmIndicatorMultiple_sub_structure_le` |
| §4.3 (Discussions 4.1–4.3) | `Papers/arxiv_2504_18036/MultiSourceProperties.lean` | `multiSourceKernel_self`, `norm_besselJ_sq_add_alternating_sinc_le_one`, `norm_multiSourceGamma_le_at_zero`, `tendsto_multiSourceLambda_kernel_nhdsGT_zero`, `tendsto_multiSourceLambda_kernel_nhdsLT_pi`, `multiSource_target_dominates_of_norm_C_lt`, `multiSource_origin_dominates_of_norm_C_gt` |
| §5 & Formalization notes | `Papers/arxiv_2504_18036/FresnelValidation.lean` | `disjoint_fresnelDisks`, `fresnel_card_activeRxSet_pi_div_three`, `fresnel_card_activeRxSet_two_pi_div_three`, `fresnel_card_activeRxSet_five_pi_div_six`, `fresnel_card_activeRxSet_pi`, `exists_joint_nonvacuous_fresnel_farField`, `erratum_singleSourcePsi_phase`, `erratum_disturbFactor1_sign`, `erratum_multiSourceGamma_phase`, `erratum_general_arc_sinc_half` |
| Barrel export | `Papers/arxiv_2504_18036.lean` | Re-exports all modules above |

## Formalization Notes

All references below are to the compiled LaTeX source `DSM.tex` of `arXiv:2504.18036v1` (*Direct sampling method to retrieve small objects from two-dimensional limited-aperture scattered field data*, Won-Kwang Park).

---

### 1. Unit-Modulus Phase Factor in $\Psi(\mathbf{r})$ (Theorem 3.1, Eq. (9))

* **Source location**: `DSM.tex`, Theorem 3.1 (Eq. (9) and accompanying definitions) and proof Eq. (13) (`arXiv:2504.18036v1`).
* **Note**: In the asymptotic Green's function expansion (Eq. (11)), $\overline{G(\mathbf{q}_n, \mathbf{r})} \approx -\frac{(1 - i) e^{-i k Q}}{4\sqrt{k Q \pi}} e^{i k \boldsymbol{\theta}_n \cdot \mathbf{r}}$. Combining this with the scattered-field expansion gives $(1 + i)(1 - i) = 2$ (real) in the target-integral term of Eq. (13), whereas Eq. (13) of `DSM.tex` prints a stray factor of $i$ in $\frac{i k^2 \#[\mathcal{I}(m)]}{8 k Q \pi}$. Summing $C\,\overline{G(\mathbf{q}_n, \mathbf{r})}$ over $n \in \mathcal{J}(m)$ and dividing by $\frac{1}{4\sqrt{k Q \pi}}$ yields
  $$\Psi_{\mathrm{exact}}(\mathbf{r}) = -C (1 - i) e^{-i k Q} \#[\mathcal{J}(m)] \Big(J_0(k|\mathbf{r}|) + \mathcal{E}_2(\mathbf{r}, m)\Big),$$
  whereas Theorem 3.1 writes $\Psi(\mathbf{r}) = -C (1 + i) \#[\mathcal{J}(m)] (J_0(k|\mathbf{r}|) + \mathcal{E}_2(\mathbf{r}, m))$ (dropping the unit-modulus phase $e^{-i k Q}$ and conjugating $1 - i$ to $1 + i$). While $|\Psi_{\mathrm{exact}}(\mathbf{r})| = |\Psi(\mathbf{r})|$ everywhere, the relative phase between $\Phi(\mathbf{r})$ and $\Psi(\mathbf{r})$ in $|\Phi(\mathbf{r}) + \Psi(\mathbf{r})|$ shifts when $C \neq 0$.
* **Lean counterexample & amended statement**:
  * Counterexample: `Papers.arxiv_2504_18036.erratum_singleSourcePsi_phase` (`Papers/arxiv_2504_18036/FresnelValidation.lean`), showing $\Psi_{\mathrm{exact}}(\mathbf{0}) = 1 - i \neq -(1 + i) = \Psi(\mathbf{0})$ at $k = 1, Q = \pi, \#[\mathcal{J}(m)] = 1, C = 1, \vartheta = 0, \alpha = \pi/2$.
  * Amended definition & Theorem 3.1: `singleSourcePsi`, `norm_singleSourcePsi_eq_norm_singleSourcePsiPaper`, and `norm_l2Inner_singleSource_sub_asymp_le` in `Papers/arxiv_2504_18036/SingleSource.lean`.

---

### 2. Alternating Sign $(-1)^p$ in $\mathcal{E}_1(\mathbf{r}, \mathbf{r}', m)$ and $\Lambda(\mathbf{r})$ (Theorems 3.1 and 4.1, Eq. (10))

* **Source location**: `DSM.tex`, Theorem 3.1 (Eq. (10) and proof) and Theorem 4.1 (`arXiv:2504.18036v1`).
* **Note**: Integrating $e^{i k \boldsymbol{\theta} \cdot (\mathbf{r} - \mathbf{r}')}$ over the active arc $[\vartheta_m + \alpha, \vartheta_m + 2\pi - \alpha]$ (whose midpoint is $\vartheta_m + \pi$) produces $\cos(p(\vartheta_m + \pi - \phi)) = (-1)^p \cos(p(\vartheta_m - \phi))$, so $i^p (-1)^p = (-i)^p$:
  $$\mathcal{E}_{1,\mathrm{exact}}(\mathbf{r}, \mathbf{r}', m) = 2 \sum_{p=1}^{\infty} (-i)^p J_p(k|\mathbf{r} - \mathbf{r}'|) \cos\big(p(\vartheta_m - \phi)\big) \operatorname{sinc}\big(p(\pi - \alpha)\big),$$
  whereas Eq. (10) and the proof of Theorem 3.1 omit $(-1)^p$ and write $i^p$. Consequently, in Theorem 4.1, averaging $e^{i k \boldsymbol{\vartheta}_m \cdot (\mathbf{r} - \mathbf{r}')} \cos(p(\vartheta_m - \phi))$ against $(-i)^p$ gives $(-i)^p i^p = 1$ rather than $i^p i^p = (-1)^p$:
  $$\Lambda_{\mathrm{exact}}(\mathbf{r}) = \frac{\#[\mathcal{I}(m)]}{8\sqrt{PQ}\pi} \int_D \mathcal{O}(\mathbf{r}') \left(J_0(k|\mathbf{r} - \mathbf{r}'|)^2 + 2\sum_{p=1}^{\infty} J_p(k|\mathbf{r} - \mathbf{r}'|)^2 \operatorname{sinc}\big(p(\pi - \alpha)\big)\right)\mathrm{d}\mathbf{r}'.$$
  In particular, as $\alpha \to \pi^-$, $J_0(k|\mathbf{r}-\mathbf{r}'|) + \mathcal{E}_{1,\mathrm{exact}} \to e^{-i k \boldsymbol{\vartheta}_m \cdot (\mathbf{r} - \mathbf{r}')}$ (rather than $e^{+i k \boldsymbol{\vartheta}_m \cdot (\mathbf{r} - \mathbf{r}')}$) and $\Lambda_{\mathrm{exact}}(\mathbf{r}) \to \frac{\#[\mathcal{I}(m)]}{8\sqrt{PQ}\pi}\int_D \mathcal{O}(\mathbf{r}')\,\mathrm{d}\mathbf{r}'$ by Neumann's identity $\sum_{n \in \mathbb{Z}} J_n(x)^2 = 1$.
* **Lean counterexample & amended statements**:
  * Counterexample: `Papers.arxiv_2504_18036.erratum_disturbFactor1_sign` (`Papers/arxiv_2504_18036/FresnelValidation.lean`), proving $\mathcal{E}_{1,\mathrm{exact}} \neq \mathcal{E}_1$ at $k = 1, \vartheta = 0, \alpha = \pi/2, \mathbf{r} = (1, 0), \mathbf{r}' = \mathbf{0}$.
  * Amended definitions & theorems: `disturbFactor1`, `integral_activeArc_cexp_eq`, and `tendsto_besselJ_zero_add_disturbFactor1_nhdsLT_pi` in `Papers/arxiv_2504_18036/JacobiAngerArc.lean`; `multiSourceLambda`, `integral_activeArc_angular_avg_eq`, and `norm_l2Inner_multiSource_sub_asymp_le` in `Papers/arxiv_2504_18036/MultiSource.lean`; `tendsto_multiSourceLambda_kernel_nhdsLT_pi` in `Papers/arxiv_2504_18036/MultiSourceProperties.lean`.

---

### 3. Unit-Modulus Phase Factor in $\Gamma(\mathbf{r})$ (Theorem 4.1, Eq. (17))

* **Source location**: `DSM.tex`, Theorem 4.1 (Eq. (17) and accompanying definitions) and proof Eq. (18) (`arXiv:2504.18036v1`).
* **Note**: In the multi-source inner product (Eq. (18)), factoring out the common prefactor of the target integral leaves the unit-modulus factor $-i e^{-i k (P + Q)}$ on the converted-constant term:
  $$\Gamma_{\mathrm{exact}}(\mathbf{r}) = \frac{-i C \#[\mathcal{J}(m)] e^{-i k (P + Q)}}{k} \left(J_0(k|\mathbf{r}|)^2 + 2\sum_{q=1}^{\infty} (-1)^q J_q(k|\mathbf{r}|)^2 \operatorname{sinc}(q\alpha)\right),$$
  whereas Theorem 4.1 writes $\Gamma(\mathbf{r}) = \frac{C \#[\mathcal{J}(m)]}{k} (J_0(k|\mathbf{r}|)^2 + 2\sum_{q=1}^{\infty} (-1)^q J_q(k|\mathbf{r}|)^2 \operatorname{sinc}(q\alpha))$. Both expressions have identical modulus $|\Gamma_{\mathrm{exact}}(\mathbf{r})| = |\Gamma(\mathbf{r})|$, while their relative phase with $\Lambda_{\mathrm{exact}}(\mathbf{r})$ differs when $C \neq 0$.
* **Lean counterexample & amended statements**:
  * Counterexample: `Papers.arxiv_2504_18036.erratum_multiSourceGamma_phase` (`Papers/arxiv_2504_18036/FresnelValidation.lean`), showing $\Gamma_{\mathrm{exact}}(\mathbf{0}) = -i \neq 1 = \Gamma(\mathbf{0})$ at $k = 1, P = Q = \pi, \#[\mathcal{J}(m)] = 1, C = 1, \alpha = \pi/2$.
  * Amended definition & Theorem 4.1: `multiSourceGamma`, `norm_multiSourceGamma_eq_norm_multiSourceGammaPaper`, and `norm_l2Inner_multiSource_sub_asymp_le` in `Papers/arxiv_2504_18036/MultiSource.lean`.

---

### 4. Missing Factor of $1/2$ in the General Finite-Aperture Integral Formula (Eq. (12))

* **Source location**: `DSM.tex`, Proof of Theorem 3.1, Eq. (12) (`arXiv:2504.18036v1`; note that `DSM.tex` assigns the duplicate LaTeX label `Jacobi--Anger` to both Eq. (12) in the proof of Theorem 3.1 and Eq. (14) in Discussion 3.2).
* **Note**: For a general interval $[\theta_1, \theta_N]$ ($\theta_1 < \theta_N$) and $p \ge 1$,
  $$\frac{1}{\theta_N - \theta_1} \int_{\theta_1}^{\theta_N} \cos\big(p(\theta - \phi)\big)\,\mathrm{d}\theta = \cos\left(p\frac{\theta_N + \theta_1 - 2\phi}{2}\right) \operatorname{sinc}\left(p\frac{\theta_N - \theta_1}{2}\right),$$
  whereas Eq. (12) writes $\operatorname{sinc}(p(\theta_N - \theta_1))$ without dividing the argument by $2$ (the subsequent active- and blocked-arc integrals in the proof of Theorem 3.1 apply the correct half-width argument).
* **Lean counterexample & amended statement**:
  * Counterexample: `Papers.arxiv_2504_18036.erratum_general_arc_sinc_half` (`Papers/arxiv_2504_18036/FresnelValidation.lean`), showing that at $p = 1, \theta_1 = 0, \theta_N = \pi/2, \phi = 0$, the true normalized integral equals $2/\pi$ whereas omitting $1/2$ yields $\sqrt{2}/\pi \neq 2/\pi$.
  * Amended identity: `hasSum_integral_cexp_I_mul_cos` in `Papers/arxiv_2504_18036/JacobiAngerArc.lean`.

## Source & Attribution

* **Title**: Direct sampling method to retrieve small objects from two-dimensional limited-aperture scattered field data
* **Author**: Won-Kwang Park
* **Source**: <https://arxiv.org/abs/2504.18036> (`arXiv:2504.18036v1`)
* **Published version**: *Mathematics* 2025, 13(18), 2923, <https://doi.org/10.3390/math13182923>
* **Copyright**: Copyright © 2025 Won-Kwang Park (retained under the license)
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties (Section 5 of CC BY 4.0)
* **Modification / Adaptation Notice**: These Lean 4 modules, and `README.md` constitute an AI-generated formalization adapted from `arXiv:2504.18036v1` by translating its mathematical definitions, theorems, and proofs into Lean 4.
* **Non-Endorsement Notice**: No endorsement of this formalization by Won-Kwang Park or any affiliated institution is implied.
