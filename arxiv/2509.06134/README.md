# Brownian sheet and uniformity tests on the hypercube

Lean 4 formalization of Alejandra Cabaña and Enrique M. Cabaña, *"Brownian sheet and uniformity
tests on the hypercube"* (`arXiv:2509.06134v1`).

## Formalization Notes

During the Lean 4 formalization of Alejandra Cabaña and Enrique M. Cabaña, *"Brownian sheet and
uniformity tests on the hypercube"* (`arXiv:2509.06134v1`, `ARXIV.tex`),
two statement discrepancies were identified and verified with counterexamples and repairs.

### 1. Plackett Bivariate Copula Formula (Section 4, line 370)

- **Compiled source statement**: In Section 4 (`ARXIV.tex`, line 370), the Plackett copula is
  written as $C_\theta(u, v) = uv$ if $\theta = 0$, and
  $$C_\theta(u, v) = \frac{1}{2}(\theta - 1)A - \sqrt{A^2 - 4uv(\theta - 1)}, \qquad A = 1 + (u + v)(\theta - 1)$$
  for $\theta > 0$.
- **Note**: For $\theta > 0$, the factor $\frac{1}{2}(\theta - 1)$ multiplies $A$ instead of
  dividing the numerator by $2(\theta - 1)$, and the discriminant omits the factor $\theta$ in
  $4uv\theta(\theta - 1)$ (moreover, $\theta = 1$ rather than $\theta = 0$ is the independence
  parameter of the Plackett family, whereas $\theta = 0$ corresponds to the Fréchet–Hoeffding
  lower bound $\max(u + v - 1, 0)$). At the Table 1 parameter $\theta = 5$ (`ARXIV.tex`, line 398)
  and $(u, v) = (1, 1)$, we have $A = 9$ and the printed formula evaluates to
  $18 - \sqrt{65} \approx 9.938 \neq 1$, violating the copula boundary identity $C_\theta(1, 1) = 1$.
- **Counterexample & repair (`Papers/arxiv_2509_06134/Alternatives.lean`)**:
  - `literalPlackettFun_five_one_one` and `not_isCopula_literalPlackett` prove that the printed
    formula at $\theta = 5$ evaluates to $18 - \sqrt{65}$ at $(1, 1)$ and fails `IsCopula`.
  - `plackettFun`, `isCopula_plackettFun`, `plackettCopula`, and `plackettCopula_one` formalize
    the standard Plackett copula (Plackett 1965): $C_1(u, v) = uv$ and, for $\theta > 0$ with
    $\theta \neq 1$,
    $$C_\theta(u, v) = \frac{A - \sqrt{A^2 - 4uv\theta(\theta - 1)}}{2(\theta - 1)}, \qquad A = 1 + (u + v)(\theta - 1).$$

### 2. Missing Absolute Values in the Supremum Bounds of Theorem 1(ii) (Section 2.1, line 132)

- **Compiled source statement**: Theorem 1(ii) (`ARXIV.tex`, line 132) states
  $$\sup_{\mathbf{t} \in C} \mathcal{R}_H g(\mathbf{t}) \le K_p \sup_{\mathbf{t} \in C} g(\mathbf{t}), \qquad \sup_{\mathbf{t} \in C} \mathcal{T}_H g(\mathbf{t}) \le K_p \sup_{\mathbf{t} \in C} g(\mathbf{t})$$
  without absolute values around $g$, $\mathcal{R}_H g$, or $\mathcal{T}_H g$.
- **Note**: Because $\mathcal{T}_H$ and $\mathcal{R}_H$ involve alternating signs
  (e.g., $\mathcal{T}_{\{1\}} g(t_1, 1) = g(t_1, 1) - t_1 g(1, 1)$), a non-positive continuous
  function $g \le 0$ vanishing on $\partial^- C$ has $\sup_{\mathbf{t} \in C} g(\mathbf{t}) = 0$,
  while $\mathcal{T}_H g$ can take strictly positive values. For instance, with $p = 2$,
  $H = \{0\}$, and $g(t_0, t_1) = -\tfrac{1}{2} t_0 t_1 (t_0 + t_1)$, $g$ is continuous and
  vanishes on $\partial^- C$ with $\sup_{\mathbf{t} \in C} g(\mathbf{t}) = 0$, whereas
  $\mathcal{T}_{\{0\}} g(1/2, 1) = 1/8 > 0$.
- **Counterexample & repair (`Papers/arxiv_2509_06134/RampDecomposition.lean`)**:
  - `not_sup_tentOp_le_without_abs` formalizes the counterexample above.
  - `abs_tentOp_le_kpBound_mul`, `abs_rampOp_le_kpBound_mul`, and `abs_tentOp_le_two_pow_card_mul`
    prove the intended absolute-value bounds
    $\sup_{\mathbf{t} \in C} |\mathcal{T}_H g(\mathbf{t})| \le 2^{\#H} \sup_{\mathbf{t} \in C} |g(\mathbf{t})| \le K_p \sup_{\mathbf{t} \in C} |g(\mathbf{t})|$
    and
    $\sup_{\mathbf{t} \in C} |\mathcal{R}_H g(\mathbf{t})| \le K_p \sup_{\mathbf{t} \in C} |g(\mathbf{t})|$
    (matching the Appendix proof on line 606, which defines $\rho = \sup_{\mathbf{t} \in C} |g(\mathbf{t})|$).

### Minor Typographical Notes

- In the proof of Theorem 2 (`ARXIV.tex`, line 161), $\prod_{j \in H}(s_j \wedge t_j - e_j t_j)$
  is a typographical slip for $\prod_{j \in H}(s_j \wedge t_j - s_j t_j)$ (cf. Definition 1, line 147).
- In Section 3.1 (`ARXIV.tex`, line 223), $\chi^2_{2p-1}$ is a typographical slip for
  $\chi^2_{2^p - 1}$ (cf. line 214, $f := 2^p - 1$).

## Source & Attribution

- **Title**: *Brownian sheet and uniformity tests on the hypercube*
- **Author(s)**: Alejandra Cabaña, Enrique M. Cabaña
- **Copyright**: Copyright © 2025 Alejandra Cabaña, Enrique M. Cabaña (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.06134 (`arXiv:2509.06134v1`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Mathematical Scope

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, schematic
test procedures, and alternative distribution families in `arXiv:2509.06134v1` (`ARXIV.tex`),
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Ramp and Tent Decomposition (`RampDecomposition.lean`, Section 2.1 & Appendix)**:
   - Lower boundary $\partial^- C$, faces $C_H$, relative boundaries $\partial_H C_H$, $H$-tents,
     and $H$-ramps $R_{g_H}(\mathbf{t}) = |\mathbf{t}_{J \setminus H}| g_H(\mathbf{t}_H)$.
   - Face orthogonality across distinct faces of equal dimension (`rampOfTent_eq_zero_of_card_eq_ne`,
     Lemma 1).
   - Constructive inductive decomposition, closed-form alternating-sum representation, existence
     and uniqueness of the $2^p$-term ramp decomposition (`existsUnique_ramp_decomposition`,
     Theorem 1(i)), linearity, continuity, supremum bounds (`abs_tentOp_le_kpBound_mul`,
     `abs_rampOp_le_kpBound_mul`, `abs_tentOp_le_two_pow_card_mul`, Theorem 1(ii)), and the $L^2$
     ramp-tent norm identity (`three_pow_mul_integral_sq_rampOfTent`).
2. **Brownian Sheet Construction, Independence & Karhunen–Loève Laws (`BrownianRamps.lean`, Sections 2.2–2.3)**:
   - Multi-parameter Brownian sheet and Brownian $H$-tent covariance kernels and projective-limit
     Gaussian laws (via `PaperLib/Probability/BrownianMotion/BrownianSheet.lean`) and Brownian
     $H$-ramps (`IsBrownianRamp`, Definition 1).
   - Construction of a $p$-parameter Brownian sheet as the sum of $2^p$ independent Brownian
     ramps (`isBrownianSheet_sum_rampOfTent`, Theorem 2).
   - Mutual independence and Brownian-ramp law of the ramp components $\mathcal{R}_H(W)$ of any
     $p$-Brownian sheet (`iIndepFun_rampOp_of_isBrownianSheet`, Corollary 1), plus invariance of
     non-empty $H$-tents under terminal-chord pinning $W_0(\mathbf{t}) = W(\mathbf{t}) - |\mathbf{t}| W(\mathbf{1})$.
   - Product orthonormal eigenfunctions $\psi_{\boldsymbol{\nu}}$, Karhunen–Loève series, and
     squared $L^2(C_H)$ norm series law $P_H(x) = \mathbf{P}(\|T_H\|^2 \le x)$, including
     continuity and strict upper bound $P_H(x) < 1$ for $H \neq \emptyset$.
3. **Empirical $H$-Tents & Non-Uniform Divergence (`EmpiricalTents.lean`, Sections 3.1 & 3.4)**:
   - Single-point ramp decomposition of $\mathbf{1}_{\{\mathbf{U} \le \mathbf{t}\}} - |\mathbf{t}|$,
     explicit formula for the empirical $H$-tent $T_{n,H}$ (`tentOp_empiricalProcessSample`,
     Theorem 3(i)), and closed-form $U$-statistic-type double sum for $\|T_{n,H}\|_{L^2(C_H)}^2$
     (`integral_sq_empiricalTent`, Theorem 3(ii)).
   - Characterization of the uniform measure on $[0, 1]^p$ by its CDF and almost-sure divergence
     $\max_{H \neq \emptyset} \|T_{n,H}\|^2 \to \infty$ under any non-uniform distribution
     (`ae_tendsto_sup_empiricalTentSqNorm_atTop`).
4. **Asymptotic, Finite-Sample & Partial Uniformity Tests (`UniformityTests.lean`, Sections 3.1–3.3 & 4.2)**:
   - Joint convergence in distribution of $(\|T_{n,H}\|^2)_{H \neq \emptyset}$ under i.i.d. uniform
     sampling (`tendstoInDistribution_empiricalTentSqNormVec_null`), asymptotic $p$-values
     $p_{n,H} = 1 - P_H(\|T_{n,H}\|^2)$, and asymptotic m-as-test / s-as-test statistics.
   - Finite-sample Monte Carlo m-test, s-test, and partial tests on subset families
     $\mathcal{H} = \{H \subseteq J : 1 \le \#H \le h\}$ (matching the schematic procedure in
     Figure 3), together with exchangeability-based exact Type I error control
     $\mathbf{P}_{H_0}(\min_{H \in \mathcal{H}} \hat{p}_{n,H} < 1 - (1 - \alpha)^{1/\#\mathcal{H}}) \le \alpha$
     (`measureReal_mcMinTestReject_le`).
   - Exact invariance of singleton ($h = 1$) empirical tent laws and Monte Carlo $p$-values under
     any multivariate distribution with uniform one-dimensional marginals (`map_empiricalTentSqNorm_singleton_eq_volume`).
5. **Copula, Beta & Normal Copula Alternatives (`Alternatives.lean`, Section 4)**:
   - Validity of the Ali–Mikhail–Haq (`amhCopula`, $\theta \in [-1, 1)$), Farlie–Gumbel–Morgenstern
     (`fgmCopula`, $\theta \in [-1, 1]$), full-range Clayton (`claytonCopula`,
     $\theta \in [-1, \infty) \setminus \{0\}$), and Plackett (`plackettCopula`, $\theta > 0$)
     bivariate copulas.
   - Product $\mathrm{Beta}(\alpha, \beta)$ hypercube measures (`iidBetaCubeLaw`) and equicorrelated
     $p$-dimensional Gaussian copula laws (`normalCopulaLaw`) for $-1/(p - 1) \le \rho \le 1$,
     with proof that all one-dimensional marginals are uniform (`map_eval_normalCopulaLaw`).
   - Note on empirical tables: Tables 1–3 of Section 4 report Monte Carlo simulation power estimates
     (1,000 replications); the mathematical models, test statistics, and marginal-invariance
     properties underlying those tables are formalized, while numerical simulation tables are not
     stated as formal theorems.

## Module Map

- `Papers/arxiv_2509_06134.lean` — Root umbrella importing all paper modules.
- `Papers/arxiv_2509_06134/RampDecomposition.lean` — Ramp and tent operators, Lemma 1, Theorem 1,
  un-absoluted supremum counterexample, and $L^2$ ramp-tent norm identity.
- `Papers/arxiv_2509_06134/BrownianRamps.lean` — Brownian ramps, Theorem 2, Corollary 1, pinned
  Brownian sheet invariance, and Karhunen–Loève / squared-norm CDF properties.
- `Papers/arxiv_2509_06134/EmpiricalTents.lean` — Empirical $H$-tents, Theorem 3(i)–(ii), and
  almost-sure divergence under non-uniform alternatives.
- `Papers/arxiv_2509_06134/UniformityTests.lean` — Asymptotic null weak convergence, Monte Carlo
  m-test / s-test / partial tests, finite-sample level control, and $h = 1$ copula invariance.
- `Papers/arxiv_2509_06134/Alternatives.lean` — AMH, FGM, Clayton, and Plackett copulas, literal
  Plackett counterexample, i.i.d. $\mathrm{Beta}(\alpha, \beta)$, and equicorrelated Gaussian copulas.
- `## Formalization Notes` — Statement discrepancies identified during formalization
  and their verified counterexamples and repairs.
- `PaperLib/Probability/BrownianMotion/BrownianSheet.lean` — Reusable library module for
  $p$-parameter Brownian sheets, multi-parameter Brownian tents, and terminal-chord pinning.
