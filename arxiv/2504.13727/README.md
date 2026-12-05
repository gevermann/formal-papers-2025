# High-Dimensional Dynamics in Low-Dimensional Networks (`arXiv:2504.13727v7`)

Lean 4 formalization of Yue Wan and Robert Rosenbaum, *"High-dimensional dynamics in
low-dimensional networks"* (`arXiv:2504.13727v7`).

## Formalization Notes

The notes below record statement discrepancies and formalization notes encountered while
formalizing the LaTeX source of Yue Wan and Robert Rosenbaum, *"High-dimensional dynamics in
low-dimensional networks"* (`arXiv:2504.13727v7`). Every item cites the exact location in the
source manuscript together with both the compiling Lean witness/counterexample and the formalized
repair in `namespace Papers.arxiv_2504_13727`.

1. **Section II, line 249 — Sign in the suppressed singular value of $(I - W_0)^{-1}$ for $c < 0$**:
   - *Source text*: For the symmetric rank-one model $W_0 = c \mathbf{u} \mathbf{u}^T$ with
     $\|\mathbf{u}\| = 1$ and $c < 0$ (e.g., $c = -10$ in Figure 1), line 249 states that the
     large singular value $|c|$ of $W$ produces a small singular value of $[I - W]^{-1}$ near
     $1 / (1 - |c|) \approx 1 / |c|$.
   - *Formalization note*: Because $c < 0$, $1 - c = 1 + |c| > 1$, so the suppressed singular
     value of $(I - W_0)^{-1}$ equals $(1 + |c|)^{-1} > 0$, whereas $(1 - |c|)^{-1}$ differs from
     $(1 + |c|)^{-1}$ for all $c < 0$ and is negative whenever $c < -1$ (such as $(1 - 10)^{-1} =
     -1/9$ at $c = -10$).
   - *Lean declarations* (`Papers/arxiv_2504_13727/RankOneModels.lean`):
     `symmRankOne_one_sub_inv_singularValues_last` and
     `symmRankOne_perturbed_inv_singularValues_last` (exact unperturbed formula and Weyl bounds),
     and `symmRankOne_line249_discrepancy` / `symmRankOne_line249_witness` (discrepancy witness).

2. **Section IV.E, lines 699–704 — Column normalization in the partial-overlap rank-two example**:
   - *Source text*: Lines 699–703 define the partial-overlap right singular matrix for $0 < c < 1$
     as $V = \sqrt{1 - c}\,[-\mathbf{u}_1,\; \mathbf{v}_\perp] + \sqrt{c}\,[-\mathbf{u}_1,\;
     -\mathbf{u}_2]$, and line 704 states that $P = V^T U$ has singular values $\sqrt{c}$ and $1$.
   - *Formalization note*: Adding the two matrices scales the first column to
     $-(\sqrt{1 - c} + \sqrt{c})\,\mathbf{u}_1$, which has squared Euclidean norm
     $(\sqrt{1 - c} + \sqrt{c})^2 = 1 + 2\sqrt{c(1 - c)} > 1$ for every $c \in (0, 1)$, so $V$
     does not have orthonormal columns (`rankTwo_partialOverlap_literal_not_isOrthonormalCols`).
     Interpolating only the second column while keeping unit first column $-\mathbf{u}_1$,
     $V = [-\mathbf{u}_1,\; \sqrt{1 - c}\,\mathbf{v}_\perp - \sqrt{c}\,\mathbf{u}_2]$, yields
     orthonormal columns, $P = \mathrm{diag}(-1, -\sqrt{c})$, singular values $1$ and $\sqrt{c}$,
     non-EP $W_0$, and eigenvalues $-\sigma_1$ and $-\sqrt{c}\,\sigma_2$ matching line 704 and
     Figure 3n–p (`rankTwo_partialOverlap_repaired`).
   - *Lean declarations* (`Papers/arxiv_2504_13727/NetworkStructures.lean`):
     `rankTwo_partialOverlap_literal_not_isOrthonormalCols` and
     `rankTwo_partialOverlap_repaired`.

3. **Section V, lines 764–767 — Block-mean invertibility condition for modular EP matrices**:
   - *Source text*: For an $n$-population block-constant mean connectivity matrix $W_0 = E[W]$
     with block means $M = (m_{ab}) \in \mathbb{R}^{n \times n}$, lines 764–767 state that $W_0$ is
     an EP matrix because $\mathrm{col}(U) = \mathrm{col}(V) =
     \mathrm{span}\{\mathbf{1}_1, \ldots, \mathbf{1}_n\}$.
   - *Formalization note*: Equality of both the column space and row space of $W_0$ with the
     $n$-dimensional indicator span $\mathrm{span}\{\mathbf{1}_1, \ldots, \mathbf{1}_n\}$ holds if
     and only if $M$ is nonsingular (`range_modularMeanMatrix_eq_span_iff`), and in general $W_0$
     is EP if and only if $D M D$ is EP where $D = \mathrm{diag}(\sqrt{N_a})$
     (`isEP_modularMeanMatrix_iff`). When $M$ is singular — for instance the nonzero nilpotent
     Dale-compliant matrix $M = \begin{pmatrix} 1 & -1 \\ 1 & -1 \end{pmatrix}$, which satisfies
     `HasSpectralStabilityMargin W₀ 1` and `(W₀ - 1).IsHurwitzStable` — $W_0$ is not EP.
   - *Lean declarations* (`Papers/arxiv_2504_13727/NetworkStructures.lean`):
     `isEP_modularMeanMatrix_iff`, `range_modularMeanMatrix_eq_span_iff`,
     `modularMeanMatrix_isEP_of_isUnit`, `exists_not_isEP_modularMeanMatrix`, and
     `exists_stable_dale_not_isEP_modularMeanMatrix`.

4. **Appendix A, line 1016 — Normalization factor $1/N$ in the rank-perturbed Gaussian comparison**:
   - *Source text*: Line 1016 states that in Thibeault et al.'s rank-perturbed Gaussian model, the
     low-rank part is defined by $W_0 = N^{-1} \sum_{\mu=1}^r \mathbf{m}_\mu \mathbf{n}_\mu^T$
     where the entries of $\mathbf{m}$ have $\mathcal{O}(1/N)$ variance ($\|\mathbf{m}\|_2 \sim
     \mathcal{O}(1)$) and the entries of $\mathbf{n}$ have $\mathcal{O}(1)$ variance
     ($\|\mathbf{n}\|_2 \sim \mathcal{O}(\sqrt{N})$), concluding that the entries of $W_0$ have
     $\mathcal{O}(1/N)$ variance and its singular values are $\mathcal{O}(\sqrt{N})$.
   - *Formalization note*: Because the weakly low-rank formula $W_0 = N^{-1} \sum_{\mu=1}^r
     \mathbf{m}_\mu \mathbf{n}_\mu^T$ already divides by $N$, substituting $\|\mathbf{m}\|_2 = c_m$
     and $\|\mathbf{n}\|_2 = c_n \sqrt{N}$ yields leading singular value
     $\|\mathbf{m}\|_2 \|\mathbf{n}\|_2 / N = c_m c_n / \sqrt{N} \to 0$; the
     $\mathcal{O}(\sqrt{N})$ strongly low-rank scaling corresponds to the un-divided outer product
     $\mathbf{m}\mathbf{n}^T$ (which absorbs the $1/N$ variance into $\mathbf{m}$).
   - *Lean declarations* (`Papers/arxiv_2504_13727/WeakLowRankComparison.lean`):
     `singularValues_zero_vecMulVec`, `singularValues_zero_weakLowRankSum_one`,
     `vecMulVec_vs_weakLowRankSum_scaling`, and `exists_vecMulVec_vs_weakLowRankSum_scaling_witness`.

5. **Appendix B, line 1024 — Omitted $-\mathbf{z}$ leak term in the introductory nonlinear ODE display**:
   - *Source text*: Line 1024 writes $\tau\, d\mathbf{z}/dt = \mathbf{F}(\mathbf{z},
     \boldsymbol{\eta})$, immediately followed on lines 1029, 1033, and 1045 by the equilibrium
     condition $\mathbf{F}(\mathbf{z}_0, \boldsymbol{\eta}_0) = \mathbf{z}_0$, Jacobian
     $J = -I + \partial_{\mathbf{z}}\mathbf{F}(\mathbf{z}_0, \boldsymbol{\eta}_0)$, and linearized
     equation $\tau\, d\mathbf{z}/dt = -\mathbf{z} + W\mathbf{z} + \mathbf{x}(t)$ (matching
     Eq. (4), $\tau\, d\mathbf{z}/dt = -\mathbf{z} + \mathbf{F}(\mathbf{z}, \mathbf{x})$, in
     Section IV.A).
   - *Formalization note*: For any $\tau \ne 0$ and any nonzero equilibrium $\mathbf{z}_0 \ne 0$
     with $\mathbf{F}(\mathbf{z}_0, \boldsymbol{\eta}_0) = \mathbf{z}_0$, the constant trajectory
     $\mathbf{z}(t) \equiv \mathbf{z}_0$ satisfies $\tau\, d\mathbf{z}/dt = -\mathbf{z} +
     \mathbf{F}(\mathbf{z}, \boldsymbol{\eta}_0)$ and does not satisfy $\tau\, d\mathbf{z}/dt =
     \mathbf{F}(\mathbf{z}, \boldsymbol{\eta}_0)$. All nonlinear stability and linearization
     theorems use $\tau\, d\mathbf{z}/dt = -\mathbf{z} + \mathbf{F}(\mathbf{z}, \boldsymbol{\eta})$.
   - *Lean declarations* (`Papers/arxiv_2504_13727/RankOneModels.lean` &
     `Papers/arxiv_2504_13727/LinearDynamics.lean`):
     `fixedPoint_const_solves_leakODE_not_literal`, `tanhField_appendixB_counterexample`,
     `exists_ball_localExpDecay_of_recurrent_equilibrium`, and
     `isRecurrentLinearSol_of_perturbed_isLittleO`.

6. **Appendix D, Proof of Claim 1, lines 1224 & 1228 — Intermediate orthogonal-projection step vs. full theorem**:
   - *Source text*: In the Appendix D proof of Claim 1 (lines 1197–1242), given unit vectors
     $\mathbf{z}$ with $(I - W_0 - W_1)\mathbf{z} = o(1)$, line 1224 invokes randomness of $W_1$ to
     drop $U^T W_1 \mathbf{z}$, and line 1228 asserts that $\mathbf{z} = U U^T \mathbf{z} + o(1)$
     because $W_0$ dominates $W = W_0 + W_1$.
   - *Formalization note*: Even when $U^T W_1 = 0$ (so $U^T W_1 \mathbf{z} = 0$ identically),
     $\|W_1\| = 1/2 < 1$, and $W^3 = 0$ (uniform spectral stability margin $1$), $(I - W)\mathbf{z}
     = o(1)$ does not imply $\mathbf{z} = U U^T \mathbf{z} + o(1)$: for $W_0 = (N + 3) \mathbf{e}_0
     \mathbf{e}_1^T$ and $W_1 = \frac{1}{2} \mathbf{e}_2 \mathbf{e}_0^T$, normalized vectors
     $\mathbf{z}_N$ along $2\mathbf{e}_0 + \frac{2}{N+3}\mathbf{e}_1 + \mathbf{e}_2$ satisfy
     $\|(I - W_N)\mathbf{z}_N\| \to 0$ while $\|(I - U_N U_N^T)\mathbf{z}_N\| \to 1/\sqrt{5} > 0$
     (`line1228_projection_counterexample`; see also `line1224_deterministic_perturbation_witness`).
     The projection argument is valid when $\|W_1\| \to 0$
     (`alignmentSingular_of_tendsto_W₁_zero`), and **Claim 1 itself remains valid unconditionally
     for every perturbation sequence with $\|W_1(N)\| \le \rho < 1$ and uniform spectral stability
     margin $d > 0$**, proved deterministically via the Weinstein–Aronszajn determinant identity on
     $M_N(z) = \Sigma_N^{-1} - z V_N^T (I - z W_{1,N})^{-1} U_N$ together with Montel's and
     Hurwitz's theorems. Sharpness witnesses in `AlignmentSharpness.lean` show that neither $d > 0$
     nor $\rho < 1$ can be omitted. Note that this deterministic bound $\|W_1(N)\| \le \rho < 1$
     drops all randomness and independence assumptions on $W_1$ and is deterministically sharp,
     while excluding random i.i.d. Gaussian matrices with spectral radius in $[1/2, 1)$ (whose
     operator norms are $\ge 1$).
   - *Lean declarations* (`Papers/arxiv_2504_13727/AlignmentWitnesses.lean`,
     `Papers/arxiv_2504_13727/AlignmentTheorem.lean`, &
     `Papers/arxiv_2504_13727/AlignmentSharpness.lean`):
     `line1228_projection_counterexample`, `line1224_deterministic_perturbation_witness`,
     `alignmentSingular_of_tendsto_W₁_zero`, `alignmentSingular_of_tendsto_last_singularValue`,
     `claimLDD_singular_overlap_of_isLowDimCovarianceSeq`,
     `claimLDD_highDimCovarianceSeq_of_singularValues_overlap`,
     `alignment_sharpness_no_margin_witness`, and `alignment_sharpness_norm_one_witness`.

7. **Appendix D, line 1246 — Sign of $\mathbf{v}_k$ in the suppression correction term**:
   - *Source text*: Line 1246 writes $\mathbf{x}_a = \mathbf{u}_k + (W_1 \mathbf{v}_k +
     \mathbf{v}_k)/\sigma_k$ and $\mathbf{x}_c = (W_1 \mathbf{v}_k + \mathbf{v}_k)/\sigma_k$, with
     $+\mathbf{v}_k$ in place of the $-\mathbf{v}_k$ sign in Section III (line 316) and Eq. (5)
     (Section IV.C, line 415).
   - *Formalization note*: In the orthogonal rank-one model $W_0 = \sigma_1 \mathbf{u}\mathbf{v}^T$
     ($\mathbf{u} \perp \mathbf{v}$, $W_1 = 0$), the input $\mathbf{u} + \sigma_1^{-1}\mathbf{v}$
     produces steady-state response $2\mathbf{u} + \sigma_1^{-1}\mathbf{v}$ of norm
     $\sqrt{4 + \sigma_1^{-2}} > 2$ rather than $\sigma_1^{-1}$ suppression, whereas Eq. (5)
     ($\mathbf{u}_k + (W_1 \mathbf{v}_k - \mathbf{v}_k)/\sigma_k$) yields exact response
     $-\sigma_1^{-1}\mathbf{v}_k$.
   - *Lean declarations* (`Papers/arxiv_2504_13727/LowRankSuppression.lean`):
     `alignedSuppressionInput_sub_plusSign`, `orthogonal_rankOne_plusSign_not_suppressed`, and
     `steadyState_eq_suppressed_of_aligned`.

8. **Appendix E, lines 1301–1305 & Appendix F (supplementary figure captions, lines 1437 & 1446) — Intermediate-frequency multiscale resonance and $|r(f)|^{-2}$ caption notation**:
   - *Source text*: Lines 1301–1305 analyze inputs $\mathbf{x}(t)$ with power at both low
     ($f \ll (2\pi\tau)^{-1}$) and high ($f \gg \|W\|/(2\pi\tau)$) frequencies and conclude that
     low-dimensional variability can only enter at low frequencies, so Claim 1 applies to the full
     zero-lag covariance integral. Separately, the Appendix F supplementary figure captions (lines
     1437 and 1446) write $|r(f)|^2 = 1 / (1 + 4\pi^2 f^2 \tau^2)$.
   - *Formalization note*: For rank $r \ge 2$ with multiscale singular values ($\sigma_1 \gg
     \sigma_2 \to \infty$), oscillatory non-normal resonance in the intermediate frequency band
     $(2\pi\tau)^{-1} \ll |f| \ll \|W\|/(2\pi\tau)$ at $2\pi\tau |f| \approx
     \sqrt{\sigma_1 \sigma_2}$ can introduce rank-one low-dimensional covariance even when $W_0$ is
     EP ($\sigma_k(P) = 1$) and uniformly Hurwitz stable: taking $W_N = \begin{pmatrix} 0 & N^9 \\
     -N & 0 \end{pmatrix} \oplus 0_{N-2}$, $\tau = (2\pi)^{-1}$, and the positive even integrable
     broadband spectral density $c_x(f) = (1 + |f|)^{-3/2}$, `fastInputCov` satisfies
     `IsLowDimCovarianceSeq` (`multiscale_ep_fastInput_resonance_counterexample`). When inputs are
     bandlimited to low-pass frequencies $[-f_0, f_0]$, Claim 1 holds unconditionally
     (`lowPass_claimLDD_highDimCovarianceSeq`). For the scalar factor $r(f) = 1 - 2\pi\tau f i$,
     $|r(f)|^2 = 1 + 4\pi^2 \tau^2 f^2$ (`norm_sq_freqResolventFactor`) while the scalar transfer
     gain is $|r(f)^{-1}|^2 = (1 + 4\pi^2 \tau^2 f^2)^{-1}$ (`norm_sq_inv_freqResolventFactor`).
   - *Lean declarations* (`Papers/arxiv_2504_13727/FastInputSpectral.lean`):
     `multiscale_ep_fastInput_resonance_counterexample`, `lowPass_claimLDD_highDimCovarianceSeq`,
     `highFreq_fastInput_highDimCovarianceSeq`, `norm_sq_freqResolventFactor`, and
     `norm_sq_inv_freqResolventFactor`.

## Source & Attribution

- **Title**: *High-dimensional dynamics in low-dimensional networks*
- **Author(s)**: Yue Wan, Robert Rosenbaum
- **Copyright**: Copyright © 2025 Yue Wan, Robert Rosenbaum (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.13727v7 (`arXiv:2504.13727v7`); arXiv math.DS (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations live inside `namespace Papers.arxiv_2504_13727` and are verified under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, megatheorems,
or unproved conjecture hypotheses.

The formalization covers the mathematical definitions, ODE/linearization derivations, stationary
stochastic spectral formulas, asymptotic singular-value and covariance theorems, structural network
models, and sharpness/statement-discrepancy analyses across Sections II–VII and Appendices A–F of
`arXiv:2504.13727v7`. Numerical integration trajectories, random-sample plots, and empirical
high-school contact dataset visualizations in Figures 1–6 and Appendix F are simulation
illustrations in the source paper; every analytical model, equation, and theoretical claim
underlying those figures is formalized. Statement discrepancies and formalization notes (with
compiling counterexamples and adjusted formulations) are documented in `## Formalization Notes`.

## Module Map

| Module | Paper Sections & Equations | Summary of Formalized Results |
|:--- |:--- |:--- |
| `Papers/arxiv_2504_13727/LinearDynamics.lean` | Sec. II, Sec. IV.A, App. B; Eqs. (1)–(4) | Linear recurrent ODE `τ z' = -z + W z + x`, global existence/uniqueness, `HasSpectralStabilityMargin`, exponential convergence to `steadyStateResponse W x = (1 - W)⁻¹ x`, nonlinear local exponential stability, and first-order `o(ε)` Fréchet linearization. |
| `Papers/arxiv_2504_13727/LowRankSuppression.lean` | Sec. IV.B, Sec. IV.C, App. C, App. D (line 1246); Eq. (5) | `IsStronglyLowRankSeq`, `IsLowDimCovarianceSeq`, `IsHighDimCovarianceSeq`, Weyl singular-value gap bounds on `CompactSVD`, `alignedSuppressionInput`, `suppressedSteadyState`, low-rank cancellation, feedforward amplification reversal, and `+v_k` vs. `-v_k` sign analysis. |
| `Papers/arxiv_2504_13727/RankOneModels.lean` | Sec. II, Sec. III, App. B (line 1024); Figs. 1–2 | Symmetric rank-one `c • u uᵀ` Sherman–Morrison resolvent, singular values, perturbed high-dimensionality, and line 249 sign analysis; orthogonal non-normal rank-one `c • u vᵀ` (`u ⊥ v`) nilpotency, exact covariance spectrum `1 + c²/2 ± \|c\|√(c²/4 + 1)` and `1`, rank-1 `IsLowDimCovarianceSeq`, bottom PC alignment with `v`, and line 1024 fixed-point leak-term analysis. |
| `Papers/arxiv_2504_13727/StochasticSpectral.lean` | Sec. IV.D, Sec. IV.E, App. D; Eq. (6) | Causal Green kernel `causalGreenKernelReal`, stationary convolution solution `recurrentLinearGreenFilter`, Bochner cross-spectral transfer `C̃_z(f) = [r(f)I - W]⁻¹ C̃_x(f) [r(f)I - W]⁻*` on `IsWeaklyStationaryField`, quantitative quasi-steady covariance error bound, matrix square-root factor `quasiSteadyFactor`, and isotropic PC variance formula `v / σ_{N-1-k}(1 - W)²`. |
| `Papers/arxiv_2504_13727/AlignmentTheorem.lean` | Sec. IV.E, App. D; Claim 1 | Covariance-to-singular-value bridge `tendsto_last_singularValue_of_isLowDimCovarianceSeq`; full deterministic proof of Claim 1 for all `‖W₁ N‖ ≤ ρ < 1` under uniform stability margin `d > 0` via Weinstein–Aronszajn, `TauCeti.montel`, and `TauCeti.hurwitz`; orthogonality of `P = Vᵀ U` and `highDimCovarianceSeq_of_isEP` for EP low-rank parts. |
| `Papers/arxiv_2504_13727/AlignmentWitnesses.lean` | Sec. III, App. D (lines 1224, 1228, 1246) | Orthogonal-projection proof of alignment in the special case `‖W₁‖ → 0` (`alignmentSingular_of_tendsto_W₁_zero`), necessity of the `-v/σ` correction for non-normal rank-one suppression, `line1228_projection_counterexample`, and `line1224_deterministic_perturbation_witness`. |
| `Papers/arxiv_2504_13727/AlignmentSharpness.lean` | Sec. IV.E, App. D; Claim 1 | Sharpness counterexamples proving necessity of uniform stability margin `d > 0` (`alignment_sharpness_no_margin_witness`) and strict bound `‖W₁ N‖ ≤ ρ < 1` (`alignment_sharpness_norm_one_witness`). |
| `Papers/arxiv_2504_13727/NetworkStructures.lean` | Sec. IV.E, Sec. V; Eq. (7), Figs. 3–4 | Nonlinear `tanh` vector field Fréchet derivative at `0`; rank-2 normal, non-normal EP, non-EP, and partial-overlap (line 699 repair) alignment examples; constant-mean `biasedMeanMatrix`; `n`-population `modularMeanMatrix` rank, pseudoinverse, and exact `IsEP` / column-space criteria; `IsDalesLaw` excitatory-inhibitory balance cancellation. |
| `Papers/arxiv_2504_13727/SpatialAndSIS.lean` | Sec. VI, Sec. VII; Figs. 5–6 | Symmetric `rowCirculant` EP property, real cosine/sine Fourier eigenmodes, smooth-mode suppression vs. disordered-mode persistence, `periodicGaussianKernel`; quenched mean-field SIS ODE `[0, 1]^N` box invariance, `sisEffectiveMatrix` and `sisInputMatrix` Jacobians, and endemic `W ≠ γ • Q` witness. |
| `Papers/arxiv_2504_13727/WeakLowRankComparison.lean` | App. A, App. F | Weakly low-rank outer-product sum `weakLowRankSum`, `O(1)` singular-value bound, line 1016 normalization comparison; alignment-independent `IsHighDimCovarianceSeq` under bounded connectivity / bounded `\|c N\|`; sign-dependent `0 < c < 1` amplification vs. `c < 0` monotone suppression; low-rank input inheritance `isLowDimCovarianceSeq_quasiSteadyCov_of_rank_le`. |
| `Papers/arxiv_2504_13727/FastInputSpectral.lean` | App. E, App. F | Real symmetric PSD integral `fastInputCov`, bridge to complex cross-spectral integral, high-frequency resolvent bound and purely high-frequency `IsHighDimCovarianceSeq`, low-pass bandlimited `lowPass_claimLDD_highDimCovarianceSeq`, orthogonal rank-one broadband `IsLowDimCovarianceSeq`, and `multiscale_ep_fastInput_resonance_counterexample`. |
| `Papers/arxiv_2504_13727.lean` | Umbrella export | Re-exports all eleven modules of `Papers.arxiv_2504_13727`. |

## Verification

From the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2504_13727
lake exe axioms --module Papers.arxiv_2504_13727
```
