# Interpolation Problem for Multidimensional Stationary Processes with Missing Observations

Lean 4 formalization of Oleksandr Masyutka, Mikhail Moklyachuk, and Maria Sidei, *"Interpolation Problem for Multidimensional Stationary Processes with Missing Observations"*, `arXiv:2511.07240v1` (*Stat. Optim. Inf. Comput.* 7 (2019), 118–136).

## Scope

* **Source coverage**: All mathematical definitions, lemmas, propositions, theorems, and corollaries from Sections 2–5 of `ArXiv-SOIC-2018-mult-int-proc.tex` (`arXiv:2511.07240v1`) are formalized in namespace `Papers.arxiv_2511_07240`.
* **Formalization notes**: Five typographical and mathematical discrepancies identified in the source LaTeX are documented with amended statements and compiling counterexamples in `## Formalization Notes`.

## Module Map

* `Papers/arxiv-2511.07240.lean`: top-level module importing the full formalization.
* `Papers/arxiv_2511_07240/Defs.lean`: missing-observation union $S = \bigcup_{l=1}^s [-M_l - N_l, -M_l]$, Hermitian positive-semidefinite/definite integrable spectral densities, quadratic forms, Hilbert–Schmidt inner product, Fourier transforms $A_s(\lambda)$ and $C_s(\lambda)$, weighted space $L_2(F+G)$, observation subspace $L_2^s(F+G)$, mean-square error functional $\Delta(h; F, G)$, integral operators $\mathbf{B}_s, \mathbf{R}_s, \mathbf{Q}_s$, minimality conditions, optimal spectral characteristics, minimax definitions (Definitions 3.1–3.2), and admissible density classes $D_0^k, D_\varepsilon^k, {D_V^U}^k, D_{2\delta}^k$ ($k = 1, 2, 3, 4$).
* `Papers/arxiv_2511_07240/SpectralL2.lean`: sesquilinear quadratic form identities, Hermitian/positive-semidefinite Cauchy–Schwarz inequalities, and pre-Hilbert space structure of $L_2(F+G)$.
* `Papers/arxiv_2511_07240/HilbertProjection.lean`: variational expansion of $\Delta(h; F, G)$ on $L_2^s(F+G)$, necessary and sufficient orthogonality conditions (Eq. (4)), and Hilbert-space orthogonal projection characterization.
* `Papers/arxiv_2511_07240/SpectralOperators.lean`: pointwise and frequency-integrated characterization of $h(F, G)$, continuity of Fourier transforms on $S$, and operator identities $\mathbf{B}_s\mathbf{c} = \mathbf{R}_s\mathbf{a}$.
* `Papers/arxiv_2511_07240/InterpolationFormula.lean`: exact mean-square error formula (Eq. (9)), noiseless operator equation (Eq. (11)), Theorem 2.1 (`theorem_t1`, noisy observations), and Theorem 2.2 (`theorem_t2`, noiseless observations).
* `Papers/arxiv_2511_07240/MinimaxGeneral.lean`: saddle-point trace expansion of $\Delta(h(F^0, G^0); F, G)$, Lemma 3.1 (`lemma_extrem`), Corollary 3.1 (`corollary_extrem2`), subdifferential characterization Lemma 3.2 (`lemma_subdifferential_minimax`), and general KKT-to-subdifferential sufficiency theorems.
* `Papers/arxiv_2511_07240/ContaminationModel.lean`: least favorable spectral densities for the $\varepsilon$-contamination models $D_0^k \times D_\varepsilon^k$ ($k = 1, 2, 3, 4$), Theorem 4.1 (`theorem_4_1_pair1`..`theorem_4_1_pair4`), Corollary 4.1 (`corollary_4_1_class1`..`corollary_4_1_class4`), and Corollary 4.2 (`corollary_4_2_class1`..`corollary_4_2_class4`).
* `Papers/arxiv_2511_07240/StripL2Model.lean`: least favorable spectral densities for the strip and $L_2$-neighborhood models ${D_V^U}^k \times D_{2\delta}^k$ ($k = 1, 2, 3, 4$), Theorem 5.1 (`theorem_5_1_*`), Corollary 5.1 (`corollary_5_1_*`), and Corollary 5.2 (`corollary_5_2_*`).
* `Papers/arxiv_2511_07240/ExamplesAndErrata.lean`: positive-definite Lorentzian spectral density witnesses and compiling counterexamples for the discrepancies recorded in `## Formalization Notes`.
* `## Formalization Notes`: detailed record of discrepancies in the source LaTeX and their repairs.

## Formalization Notes

The notes below record mathematical and typographical discrepancies identified in the compiled LaTeX source (`ArXiv-SOIC-2018-mult-int-proc.tex`, `arXiv:2511.07240v1`) during formalization, together with their amended statements and compiling counterexamples in `Papers/arxiv_2511_07240/ExamplesAndErrata.lean`.

### 1. Right-hand factor in the second integral of $\Delta(h(F^0, G^0); F, G)$ (Section 3, line 419)

* **Source location**: Section 3, unnumbered display following Eq. (17) (lines 416–419 of `ArXiv-SOIC-2018-mult-int-proc.tex`).
* **Printed formula**: The second integral in the expansion of $\Delta(h(F^0, G^0); F, G)$ is printed as
  $$\frac{1}{2\pi}\int_{-\infty}^{\infty} \bigl((A_s(\lambda))^\top F^0(\lambda) - (C_s^0(\lambda))^\top\bigr) (F^0(\lambda)+G^0(\lambda))^{-1} G(\lambda) (F^0(\lambda)+G^0(\lambda))^{-1} \bigl((A_s(\lambda))^\top G^0(\lambda) - (C_s^0(\lambda))^\top\bigr)^* d\lambda,$$
  with $G^0(\lambda)$ instead of $F^0(\lambda)$ in the right-hand conjugate-transpose factor.
* **Mathematical issue**: Since $I_T - (F^0 + G^0)^{-1} G^0 = (F^0 + G^0)^{-1} F^0$, both outer factors of the $G(\lambda)$-weighted quadratic form must contain $F^0(\lambda)$, namely $(A_s(\lambda))^\top F^0(\lambda) - (C_s^0(\lambda))^\top$. With $G^0(\lambda)$ on the right, the integrand is not Hermitian and does not equal $\Delta(h(F^0, G^0); F, G)$.
* **Counterexample and formalization**: `erratum_section3_right_factor_counterexample` (`ExamplesAndErrata.lean`) evaluates the $1 \times 1$ case $F^0 = 2 I_1$, $G^0 = 3 I_1$, $G = I_1$, $A_s = (1)$, $C_s^0 = (0)$, where the true integrand equals $4/25$ while the printed expression equals $6/25$. The amended identity is proved in `mseFunctional_optimalSpectralChar_eq_trace_integral` (`MinimaxGeneral.lean`).

### 2. Complementary slackness variable in Eq. (20) (Section 4, line 492)

* **Source location**: Section 4, Eq. (20) and accompanying prose (lines 485–492).
* **Printed formula**: For the class $D_0^1 \times D_\varepsilon^1$, the source states $\gamma(\lambda) \le 0$ and $\gamma(\lambda) = 0$ if $\mathrm{Tr}\,F^0(\lambda) > (1-\varepsilon)\mathrm{Tr}\,G_1(\lambda)$.
* **Mathematical issue**: The $\varepsilon$-contamination constraint $\mathrm{Tr}\,G(\lambda) = (1-\varepsilon)\mathrm{Tr}\,G_1(\lambda) + \varepsilon\mathrm{Tr}\,W(\lambda)$ with $W(\lambda) \ge 0$ restricts $G^0(\lambda)$, not $F^0(\lambda)$: the lower bound is $\mathrm{Tr}\,G^0(\lambda) \ge (1-\varepsilon)\mathrm{Tr}\,G_1(\lambda)$, so complementary slackness requires $\gamma(\lambda) = 0$ when $\mathrm{Tr}\,G^0(\lambda) > (1-\varepsilon)\mathrm{Tr}\,G_1(\lambda)$.
* **Counterexample and formalization**: `erratum_eq_4_2_slackness_counterexample` (`ExamplesAndErrata.lean`) exhibits $\varepsilon = 1/2$, $G_1 = I_1$, $G^0 = \frac{1}{2} I_1 = (1-\varepsilon)G_1$ (an active boundary point requiring $\gamma = -1 < 0$ for $\beta^2 = 13/9$), and $F^0 = I_1$ (so $(F^0 + G^0)^2 = \frac{9}{4} I_1$ and $(\beta^2 + \gamma)(F^0 + G^0)^2 = I_1$), where $\mathrm{Tr}\,F^0 = 1 > \frac{1}{2} = (1-\varepsilon)\mathrm{Tr}\,G_1$ would falsely force $\gamma = 0$ (yielding $\frac{13}{4} I_1 \ne I_1$). The repaired stationarity and complementarity conditions are formalized in `ContaminationModel.lean`.

### 3. Matrix complementary slackness and symbol typo in Eq. (26) (Section 4, line 548)

* **Source location**: Section 4, Eq. (26) and accompanying prose (lines 544–549).
* **Printed formula**: For $D_0^4 \times D_\varepsilon^4$, the source states $\Gamma(\lambda) \le 0$ and $\Gamma_3(\lambda) = 0$ if $G^0(\lambda) > (1-\varepsilon)G_1(\lambda)$.
* **Mathematical issue**: First, $\Gamma_3(\lambda)$ is a typographical slip for the matrix Lagrange multiplier $\Gamma(\lambda)$ appearing in Eq. (26). Second, for matrix dimension $T \ge 2$ in the Loewner partial order, complementary slackness for $G^0(\lambda) - (1-\varepsilon)G_1(\lambda) \ge 0$ and $\Gamma(\lambda) \le 0$ is $\mathrm{Tr}\bigl(\Gamma(\lambda)(G^0(\lambda) - (1-\varepsilon)G_1(\lambda))\bigr) = 0$ (equivalently $\Gamma(\lambda)(G^0(\lambda) - (1-\varepsilon)G_1(\lambda)) = 0$), which permits nonzero $\Gamma(\lambda)$ whenever the slack matrix $G^0(\lambda) - (1-\varepsilon)G_1(\lambda)$ is nonzero but singular (neither $0$ nor strictly positive definite).
* **Counterexample and formalization**: `erratum_eq_4_8_matrix_complementarity_counterexample` (`ExamplesAndErrata.lean`) constructs $2 \times 2$ diagonal matrices $G^0 - (1-\varepsilon)G_1 = \mathrm{diag}(1, 0) \ge 0$ (nonzero) and $\Gamma = \mathrm{diag}(0, -1) \le 0$ satisfying $\mathrm{Tr}(\Gamma(G^0 - (1-\varepsilon)G_1)) = 0$ with $\Gamma \ne 0$. The repaired trace-complementarity condition is formalized in `ContaminationModel.lean`.

### 4. Weight matrix $B_2^\top$ instead of $B_1^\top$ in Corollary 4.1 for $D_0^3$ (Section 4, line 573)

* **Source location**: Section 4, Corollary 4.1, Eq. (29) (lines 564–579; line 573).
* **Printed formula**: For the noiseless class $D_0^3 = \{F(\lambda) \mid \frac{1}{2\pi}\int_{-\infty}^\infty \langle B_1, F(\lambda)\rangle\,d\lambda = p\}$, Eq. (29) prints
  $$\bigl((C_s^0(\lambda))^\top\bigr)^* \cdot (C_s^0(\lambda))^\top = \alpha^2 F^0(\lambda)(B_2)^\top F^0(\lambda).$$
* **Mathematical issue**: The class $D_0^3$ involves only the weight matrix $B_1$ (whereas $B_2$ appears only in $D_\varepsilon^3$). Differentiating the Lagrangian term $\alpha^2 \langle B_1, F(\lambda)\rangle$ yields $B_1^\top$, not $B_2^\top$.
* **Counterexample and formalization**: `erratum_cor_4_1_B2_counterexample` (`ExamplesAndErrata.lean`) shows for $1 \times 1$ $F^0 = I_1$, $B_1 = I_1$, $B_2 = 2 I_1$, $C_s^0 = (1)$, $\alpha^2 = 1$ that the true equation holds ($1 = 1$) while the printed equation gives $1 = 2$. The amended statement is formalized in `ContaminationModel.lean`.

### 5. Section 5 boundary equations (Eqs. (37), (40), (43), (46)), Corollary 5.1 Eq. (48), and Corollary 5.2 Eqs. (53), (55)–(58) (Section 5, lines 639–762)

* **Source location**: Section 5, Eqs. (37) (line 640), (40) (line 660), (43) (line 679), and (46) (line 700), Corollary 5.1 (Eq. (48), line 722; line 731), and Corollary 5.2 (Eqs. (53), (55)–(58), lines 743–762).
* **Printed formulas**:
  1. In Eqs. (37), (40), (43), and (46), the active $L_2$-neighborhood boundary equality is written in terms of an unquantified variable $G(\lambda)$ rather than the least favorable noise spectral density $G^0(\lambda)$ (and in Corollary 5.2, Eqs. (55)–(58), still in terms of $G(\lambda)$ rather than the least favorable signal spectral density $F^0(\lambda)$).
  2. In Eq. (42) (line 676) and Eq. (53) of Corollary 5.2 (line 743), the source paper omits the weight matrix factor $(B_2)^\top$ on the right-hand side (compare Eq. (24) on line 525 and Eq. (41) on line 670); the amended statements include $(B_2)^\top$.
  3. In Corollary 5.1 (noiseless strip classes ${D_V^U}^k$), Eq. (48) (line 722, for ${D_V^U}^2$) is printed as
     $$\bigl((C_s^0(\lambda))^\top\bigr)^* \cdot (C_s^0(\lambda))^\top = F^0(\lambda)\bigl\{\beta_k^2(g_{kk}^0(\lambda) - g_{kk}^1(\lambda))\delta_{kl}\bigr\}_{k,l=1}^T F^0(\lambda),$$
     which is copied from Eq. (39) (the $D_{2\delta}^2$ equation) instead of using the strip multipliers $(\alpha_k^2 + \gamma_{1k}(\lambda) + \gamma_{2k}(\lambda))\delta_{kl}$.
  4. Lines 731 and 748 (Corollaries 5.1 and 5.2) cite the noisy minimality condition Eq. (1) rather than the noiseless minimality condition Eq. (14).
* **Counterexample and formalization**: `erratum_cor_5_1_copy_paste_counterexample` (`ExamplesAndErrata.lean`) shows for $1 \times 1$ $F^0 = I_1$, $C_s^0 = (1)$, $g_{00}^0 = g_{00}^1 = 1$, $\alpha_0^2 = 1$, $\gamma_{10} = \gamma_{20} = 0$ that the true stationarity equation holds ($1 = 1$) while the printed formula gives $1 = \beta_0^2(1 - 1) = 0$ for every $\beta_0 \in \mathbb{R}$. All amended equations and conditions are formalized in `StripL2Model.lean`.

## Source & Attribution

* **Title**: *Interpolation Problem for Multidimensional Stationary Processes with Missing Observations*
* **Authors**: Oleksandr Masyutka, Mikhail Moklyachuk, Maria Sidei
* **Copyright**: Copyright © 2025 the author(s)
* **Source**: `arXiv:2511.07240v1` (<https://arxiv.org/abs/2511.07240>), also published in *Stat. Optim. Inf. Comput.* 7 (2019), 118–136
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
* **Warranty Disclaimer**: As provided under Section 5 of CC BY 4.0, the original work and this adaptation are provided as-is without warranties of any kind.
* **Modification Notice**: This repository contains an AI-generated Lean 4 formalization and accompanying documentation adapted from `arXiv:2511.07240v1`, translating the definitions, theorem statements, and proofs into machine-checked Lean 4.
* **Non-Endorsement**: No endorsement of this formalization by the original authors or licensors is implied.
