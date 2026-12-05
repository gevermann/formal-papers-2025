# Finite-Time Ruin for the Compound Markov Binomial Risk Model

Formalization in Lean 4 of Zbigniew Palmowski, Lewis Ramsden, and Apostolos D. Papaioannou,
*Finite-Time Ruin for the Compound Markov Binomial Risk Model*, `arXiv:2507.16448v1`
(`BallotV5-Submitted.tex`).

## Scope & Verification

All definitions, propositions, theorems, corollaries, remarks, and appendix derivations compiled in
`arXiv:2507.16448v1` are formalized and verified under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms. Two mathematical
discrepancies in the source preprint are documented with compiling counterexamples and proved sharp
repairs in `## Formalization Notes`.

## Module Map

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2507_16448/Preliminaries.lean) | Section 2 (Model $(X_n, J_n)$, $\mathbf{\Lambda}(m)$, $\widehat{\mathbf{\Lambda}}(z)$, $\boldsymbol{\pi}$, hitting times $\tau^+_a, \tau^-_b$) | `claimMat`, `claimMatConv`, `transMat`, `IsStationary`, `pgfMat`, `rightGenMat`, `leftGenMat`, `surplus`, `upperHitTime`, `lowerHitTime`, `ruinTime`, `pathMeasure`, `statePathMeasure`, `pathMeasure_inter_shiftFrom_preimage_toReal` |
| [`Lundberg.lean`](Papers/arxiv_2507_16448/Lundberg.lean) | Section 2 Eqs. `(2.3)`–`(2.6)` (Upper hitting-time transform $\mathbf{G}_v(a)$ and right Lundberg equation) | `upperHitProb`, `lundbergG`, `lundbergG_pow`, `lundbergG_eq_smul_rightGenMat`, `twoStateClaimLaw`, `twoStateClaimLaw_properties` |
| [`FormalGoodLagrange.lean`](Papers/arxiv_2507_16448/FormalGoodLagrange.lean) | Section 4.1 (Formal multivariate Good–Lagrange inversion) | `formalGoodLagrange`, `formalGoodLagrange_eq`, `formal_good_lagrange_mv_coeff` |
| [`MatrixPowerSeries.lean`](Papers/arxiv_2507_16448/MatrixPowerSeries.lean) | Section 4.1 (Matrix partial derivatives $D_{ij}$, logarithmic Jacobian $\mathbf{I} - \mathbf{\Gamma}$, polydisk calculus) | `matrixPartialDeriv`, `iteratedMatrixPartialDeriv`, `formalGamma`, `ConvergesOnPolydisk`, `eval_formalGamma_det_eq` |
| [`GoodLagrange.lean`](Papers/arxiv_2507_16448/GoodLagrange.lean) | Section 4.1 (Analytic multivariate Good–Lagrange inversion on polydisks) | `analytic_good_lagrange_local`, `analytic_good_lagrange_matrix_pow_on_Icc` |
| [`TimeReversal.lean`](Papers/arxiv_2507_16448/TimeReversal.lean) | Section 2.1 Eqs. `(2.7)`–`(2.9)` & Remark 2 (Time-reversed chain, $\mathbf{R}_v$, left Lundberg equation, trajectory dualities) | `diagStat`, `invDiagStat`, `revKernel`, `claimMat_revKernel`, `lundbergR`, `lundbergR_eq_smul_leftGenMat`, `lundbergR_eq_lundbergG_of_unique`, `pathMeasure_survival_surplus_eq_revKernel_upperHitTime`, `statePathMeasure_ruinTime_surplus_eq_conj_upperHitProb` |
| [`Ballot.lean`](Papers/arxiv_2507_16448/Ballot.lean) | Section 3 Prop. 1 & App. A1, Thm. 1 counterexamples & repairs, Section 4 Prop. 2 & Rem. 3 (Takács formula) | `isStationary_claimSize_seq`, `claimSize_tuple_prob_eq_matrix_prod`, `IsCyclicallyExchangeableClaims`, `ballot_theorem_of_cyclicallyExchangeable`, `trace_ballot_identity`, `ballot_identity_counterexample_fin2`, `takacs_ruin_zero_counterexample_fin2`, `real_jump_ballot_counterexample`, `takacs_survival_prob_of_cyclicallyExchangeable`, `takacs_survival_prob_of_unique`, `trace_takacs_survival_identity` |
| [`HittingTime.lean`](Papers/arxiv_2507_16448/HittingTime.lean) | Section 4.1 Prop. 3 (Multivariate Lagrange expansion for $f(\mathbf{G}_v)$ & pole counterexamples) | `gammaLeft`, `gammaRight`, `lagrangeCoeffB`, `lagrangeRho`, `lagrangeMatQ`, `lagrangeMatV`, `lundbergG_lagrange_expansion_local`, `lundbergG_lagrange_expansion_on_Icc`, `not_exists_power_series_lundbergG_pole_at_zero`, `not_hasSum_lagrangeRho_twoStateClaimLaw_at_one` |
| [`UpperHitting.lean`](Papers/arxiv_2507_16448/UpperHitting.lean) | Section 4.1 Cors. 1–2, Thm. 2, Rem. 4 & App. A2 (Upper hitting-time laws & $N = 1$ Kemperman reduction) | `hasSum_lundbergG_pow_lagrangeMatQ`, `upperHitProb_eq_lagrangeMatQ`, `hasSum_lundbergR_pow_lagrangeMatV`, `upperHitProb_revKernel_eq_conj_lagrangeMatV`, `lagrangeMatQ_eq_smul_claimMatConv_of_unique`, `upperHitProb_eq_smul_claimMatConv_of_unique` |
| [`SealFormula.lean`](Papers/arxiv_2507_16448/SealFormula.lean) | Section 4.2 Thm. 3 & Eq. `(4.11)`, Section 5 Thm. 4 & Rem. 6 (Ruin-time law and Seal-type formula) | `statePathMeasure_ruinTime_zero_eq_one`, `statePathMeasure_ruinTime_zero_eq`, `pathMeasure_ruinTime_zero_eq`, `statePathMeasure_ruinTime_one_eq`, `revKernel_upperHitTime_ge_and_surplus_eq`, `seal_survival_prob`, `seal_volterra_identity`, `seal_survival_prob_of_unique`, `seal_volterra_identity_of_unique`, `twoStateClaimLaw_seal_witness` |

## Formalization Notes

The notes below record two mathematical discrepancies in the compiled source of Zbigniew Palmowski,
Lewis Ramsden, and Apostolos D. Papaioannou, *Finite-Time Ruin for the Compound Markov Binomial
Risk Model* (`arXiv:2507.16448v1`, `BallotV5-Submitted.tex`),
together with compiling counterexamples and adjusted formulations formalized in `Papers/arxiv_2507_16448/`.

### 1. Cyclic Exchangeability and Integer-Jump Hypotheses in Theorem 1 and Proposition 2

- **Source location**: `BallotV5-Submitted.tex`, Section 3, Theorem 1 (Eq. `(3.1)`, lines 230–252)
  and Section 4, Proposition 2 (Eq. `(4.1)`, lines 261–281).
- **Note**: Theorem 1 asserts that stationarity of the modulating Markov chain
  $\{J_n\}_{n \in \mathbb{N}}$ alone implies the conditional ballot identity
  $$\mathbb{P}_{\boldsymbol{\pi}}\!\left(\max_{0 < k \le n}(S_k - k) < 0 \,\middle|\, S_n\right)
  = 1 - \frac{S_n}{n} \qquad (S_n < n)$$
  for general non-negative jumps $C_k \in \mathbb{R}^+ \cup \{0\}$, and Proposition 2 deduces the
  Takács-type zero-surplus survival formula
  $$\mathbb{P}_{\boldsymbol{\pi}}(\tau^-_0 \ge n + 1) =
  \frac{1}{n}\sum_{m=0}^{n-1}(n - m)\boldsymbol{\pi}\mathbf{\Lambda}^{*n}(m)\vec{\mathbf{e}}$$
  for every $n \ge 1$. However, under stationary Markov modulation ($N \ge 2$), the sequence
  $(C_1, \dots, C_n)$ is stationary under time shifts (`isStationary_claimSize_seq`), which makes
  the step interpolation $S^d_t := S^d_{\lfloor t \rfloor}$ stationary only under integer time
  shifts rather than the continuous-time shift stationarity required by Theorem 2.1 of Kallenberg
  (1999). When $(C_1, \dots, C_n)$ is not cyclically exchangeable, both Eq. `(3.1)` and Eq. `(4.1)`
  fail. Moreover, even when $N = 1$ (i.i.d. increments), non-integer jumps violate the discrete-time
  ballot formula.
- **Counterexamples** (`Papers/arxiv_2507_16448/Ballot.lean`):
  - `ballotCounterexampleKernel` on $E = \mathrm{Fin}\,2$ with
    $\mathbf{\Lambda}(0) = \begin{pmatrix} 2/5 & 1/10 \\ 1/5 & 3/10 \end{pmatrix}$,
    $\mathbf{\Lambda}(1) = \begin{pmatrix} 1/10 & 4/10 \\ 0 & 0 \end{pmatrix}$,
    $\mathbf{\Lambda}(2) = \begin{pmatrix} 0 & 0 \\ 3/10 & 2/10 \end{pmatrix}$, and
    $\boldsymbol{\pi} = (1/2, 1/2)$ satisfies every standing assumption of Section 2
    (`ballotCounterexample_standing_assumptions`), yet at $n = 2$ gives
    $$\mathbb{P}_{\boldsymbol{\pi}}\!\left(\max_{0 < k \le 2}(S_k - k) < 0 \,\middle|\, S_2 = 1\right)
    = \frac{6}{11} \neq \frac{1}{2}$$
    (`ballot_identity_counterexample_fin2`) and
    $$\mathbb{P}_{\boldsymbol{\pi}}(\tau^-_0 \ge 3) = \frac{2}{5} \neq \frac{31}{80}$$
    (`takacs_ruin_zero_counterexample_fin2`).
  - `realJumpCounterexampleKernel` on $E = \mathrm{Unit}$ with i.i.d. jumps uniform on
    $\{3/5, 4/5\}$ gives
    $$\mathbb{P}\!\left(\max_{0 < k \le 2}(S_k - k) < 0 \,\middle|\, S_2 = \frac{7}{5}\right)
    = 1 \neq \frac{3}{10}$$
    (`real_jump_ballot_counterexample`).
- **Adjusted formulations** (`Papers/arxiv_2507_16448/Ballot.lean`):
  - For integer jumps $C_k \in \mathbb{N}$, both Eq. `(3.1)` and Eq. `(4.1)` hold under cyclic
    claim exchangeability `IsCyclicallyExchangeableClaims κ π n`
    (`ballot_theorem_of_cyclicallyExchangeable`, `ballot_condProb_of_cyclicallyExchangeable`,
    `takacs_survival_prob_of_cyclicallyExchangeable`), which holds automatically when $N = 1$
    (`isCyclicallyExchangeableClaims_of_unique`, `takacs_survival_prob_of_unique`) or when the
    claim distribution is independent of the environment state
    (`isCyclicallyExchangeableClaims_of_stateIndep`).
  - For arbitrary stationary Markov-modulated kernels without cyclic exchangeability, both
    formulas hold unconditionally in matrix-trace form (`trace_ballot_identity`,
    `trace_takacs_survival_identity`).

### 2. Analyticity-at-Zero and Convergence-Domain Hypotheses in Proposition 3

- **Source location**: `BallotV5-Submitted.tex`, Section 4.1, Proposition 3 (Eqs. `(4.2)`–`(4.3)`,
  lines 296–307).
- **Note**: Proposition 3 asserts the multivariate Lagrange power-series expansion
  $f(\mathbf{G}_v) = \sum_{n=0}^\infty v^n \rho(n)$ for a general "meromorphic function
  $f : \mathbb{R}^{N \times N} \to [0, \infty)$" without excluding poles at $\mathbf{0}$ or
  specifying a polydisk domain of analyticity covering $\mathbf{G}_v$. When $f$ has a pole at
  $\mathbf{0}$, $f(\mathbf{G}_v)$ blows up as $v \to 0^+$ (since $\mathbf{G}_0 = \mathbf{0}$) and
  admits no convergent power-series expansion around $v = 0$; even when $f$ is analytic at
  $\mathbf{0}$, the Lagrange series need only converge for sufficiently small $v$ unless the
  polydisk of convergence dominates $\mathbf{G}_v$.
- **Counterexamples** (`Papers/arxiv_2507_16448/HittingTime.lean`):
  - `not_exists_power_series_lundbergG_pole_at_zero` shows that for $f(M) = (M_{0,0})^{-1}$ on
    `twoStateClaimLaw`, $f(\mathbf{G}_v)$ cannot coincide with any convergent power series on any
    interval $(0, \varepsilon)$.
  - `not_hasSum_lagrangeRho_twoStateClaimLaw_at_one` shows that for
    $f(M) = ((1 - 3 M_{0,0})^2)^{-1}$ on `twoStateClaimLaw`, the Lagrange expansion holds locally
    for small $v$ (`lundbergG_lagrange_expansion_local`) but diverges at $v = 1$
    ($\rho(n) \ge (3/2)^n$).
- **Adjusted formulations** (`Papers/arxiv_2507_16448/GoodLagrange.lean` and
  `Papers/arxiv_2507_16448/HittingTime.lean`):
  - `lundbergG_lagrange_expansion_local` proves convergence of the multivariate Good–Lagrange
    series for small $v$ whenever $f$ is represented by a convergent multivariate power series on a
    polydisk around $\mathbf{0}$.
  - `lundbergG_lagrange_expansion_on_Icc` proves convergence on all of $v \in [0, 1]$ whenever $f$
    is represented by a convergent multivariate power series on a polydisk dominating
    $\mathbf{G}_1$.

## Source & Attribution

- **Title**: *Finite-Time Ruin for the Compound Markov Binomial Risk Model*
- **Author(s)**: Zbigniew Palmowski, Lewis Ramsden, Apostolos D. Papaioannou
- **Copyright**: Copyright © 2025 Zbigniew Palmowski, Lewis Ramsden, Apostolos D. Papaioannou (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.16448 (`arXiv:2507.16448v1`); arXiv math.PR (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
