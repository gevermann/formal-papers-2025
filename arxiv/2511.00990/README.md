# Filtering of Periodically Correlated Processes (`arXiv:2511.00990`)

Complete, `sorry`-free Lean 4 formalization of **Iryna Dubovets'ka and Mykhailo Moklyachuk**,
*"Filtering of periodically correlated processes"* (`arXiv:2511.00990`,
`New-Dubov-Appl_Stat-ArXiv-2025.tex`).

Every numbered definition, lemma, theorem, and corollary in the paper (Sections 2–5) is formalized
in `namespace Papers.arxiv_2511_00990` and verified solely from standard Lean axioms.

## TeX-to-Lean Alignment

All declarations below reside in `namespace Papers.arxiv_2511_00990`.

| Paper Item | Source Location (`New-Dubov-Appl_Stat-ArXiv-2025.tex`) | Lean Declaration(s) | Module |
| :--- | :--- | :--- | :--- |
| **Definition 1** (`\label{def1}`, PC process) | `New-Dubov-Appl_Stat-ArXiv-2025.tex:99-102` | `IsPeriodicallyCorrelated`, `isPeriodicallyCorrelated_harmonic` | `Defs.lean`, `StationarySequence.lean` |
| **Eqs. (1)–(2)** (`\label{eq01}`, period slices & correlation stationarity) | `New-Dubov-Appl_Stat-ArXiv-2025.tex:106-124` | `periodSlice`, `sliceCorr`, `sliceCorr_add`, `sliceCorr_sub_zero`, `sliceCorr_stationary` | `Defs.lean`, `StationarySequence.lean` |
| **Eqs. (3)–(4) & Spectral Density** (`\label{eq03}`, orthonormal basis, components, trace identity) | `New-Dubov-Appl_Stat-ArXiv-2025.tex:126-160` | `freqEnum`, `freqEnumInv`, `freqEnum_bijective`, `periodBasis`, `periodBasis_orthonormal`, `pcComponent`, `pcComponent_integral_zero`, `HasSpectralDensity`, `spectralDensity_trace_eq`, `hasSpectralDensity_diagWhiteNoise` | `Defs.lean`, `StationarySequence.lean` |
| **Sec. 3 Functional Reduction & Eq. (5)** (`\label{eq05}`, interval decomposition, decay condition) | `New-Dubov-Appl_Stat-ArXiv-2025.tex:165-181` | `CoeffDecayCond`, `coeffDecayCond_single`, `continuous_to_discrete_interval`, `periodBasis_reflection`, `periodSlice_neg_sub`, `continuous_interval_fourier_shift`, `continuous_index_shift_counterexample` | `Defs.lean`, `StationarySequence.lean`, `ClassicFiltering.lean` |
| **Definition 2** (`\label{def2}`, regular & singular stationary sequences) | `New-Dubov-Appl_Stat-ArXiv-2025.tex:183-188` | `pastSubspace`, `IsRegularSeq`, `IsSingularSeq`, `pastSubspace_mono`, `mem_pastSubspace_of_le`, `mem_pastSubspace_of_isSingularSeq`, `isRegularSeq_fourierBasis_witness` | `Defs.lean`, `StationarySequence.lean` |
| **Eqs. (6)–(9)** (`\label{eq06}`–`\label{eq09}`, canonical factorizations & inverse causal filter) | `New-Dubov-Appl_Stat-ArXiv-2025.tex:191-217` | `IsCausalFactorSeq`, `AdmitsCanonicalFactorization`, `IsInverseCausalFilter`, `AdmitsSeqCanonicalFactorization`, `IsSeqInverseCausalFilter`, `comp_inv_comp_eq_of_factor_through` | `Defs.lean`, `WhiteNoiseFiltering.lean`, `ClassicFiltering.lean` |
| **Eqs. (10)–(17)** (`\label{eq10}`–`\label{eq17}`, linear estimate, stochastic `L₂(P)` isometry, factorized MSE, completing the square) | `New-Dubov-Appl_Stat-ArXiv-2025.tex:219-273` | `causalLinearEstimate`, `causalLinearEstimate_mem_pastSubspace`, `stochastic_mse_eq_meanSquareError`, `causalLinearEstimate_mse_eq_meanSquareError`, `stochastic_mse_witness`, `hardySubspace`, `hardyProj`, `IsCausalL2Filter`, `optimalMSEL2`, `meanSquareError`, `optimalMSE`, `optSpecCharNoise`, `optMSENoise`, `optSpecCharSignal`, `optMSESignal`, `parseval_causalConv`, `mse_factorized_noise`, `mse_factorized_signal`, `mse_complete_square_noise`, `mse_complete_square_signal` | `Defs.lean`, `SpectralParseval.lean`, `L2Filtering.lean`, `ClassicFiltering.lean` |
| **Theorem 3.1** (`\label{thm1}`, optimal linear filter & MSE under known spectral densities, both `L₂⁻(f + g)` and `ℓ¹` / stochastic `L₂(P)` forms) | `New-Dubov-Appl_Stat-ArXiv-2025.tex:277-280` | `theorem_3_1_l2_signal`, `theorem_3_1_l2_noise`, `theorem_3_1_l2_signal_witness`, `theorem_3_1_noise`, `theorem_3_1_signal`, `theorem_3_1_seq_signal`, `theorem_3_1_seq_noise`, `theorem_3_1_stochastic_signal`, `theorem_3_1_stochastic_noise`, `optMSESignal_eq_optMSENoise`, `optimalMSE_eq_optMSENoise`, `optimalMSE_eq_optMSESignal` | `L2Filtering.lean`, `WhiteNoiseFiltering.lean`, `ClassicFiltering.lean` |
| **Corollary 3.1** (`\label{corr1}`, white-noise signal or noise dispersion $\sigma^2$) | `New-Dubov-Appl_Stat-ArXiv-2025.tex:282-287` | `whiteNoiseDensity`, `optSpecCharWhiteSignal`, `optSpecCharWhiteNoise`, `corollary_3_1_signal`, `corollary_3_1_noise`, `corollary_3_1_signal_witness_pos`, `corollary_3_1_noise_witness_pos`, `corollary_3_1_signal_finiteRank`, `corollary_3_1_noise_finiteRank`, `corollary_3_1_finiteRank_witness_pos` | `WhiteNoiseFiltering.lean`, `ClassicFiltering.lean` |
| **Corollary 3.2** (`\label{corr2}`, single-lag white-noise target $\vec{a}_N^\top \vec{\zeta}_{-N}$) | `New-Dubov-Appl_Stat-ArXiv-2025.tex:289-291` | `corollary_3_2`, `corollary_3_2_seq`, `corollary_3_2_signal`, `corollary_3_2_noise`, `corollary_3_2_signal_witness_pos`, `corollary_3_2_noise_witness_pos` | `WhiteNoiseFiltering.lean`, `ClassicFiltering.lean` |
| **Definition 3** (`\label{def3}`, least favorable spectral densities) | `New-Dubov-Appl_Stat-ArXiv-2025.tex:296-299` | `IsLeastFavorable` | `Defs.lean` |
| **Definition 4** (`\label{def4}`, minimax / robust spectral characteristic) | `New-Dubov-Appl_Stat-ArXiv-2025.tex:301-304` | `IsCausalAdmissible`, `commonCausalClass`, `IsMinimaxSpecChar` | `Defs.lean` |
| **Lemma 4.1** (`\label{lem1}`, joint conditional extremum problems) | `New-Dubov-Appl_Stat-ArXiv-2025.tex:308-322` | `lemma_4_1_signal`, `lemma_4_1_noise`, `lemma_4_1` | `MinimaxFiltering.lean` |
| **Lemma 4.2** (`\label{lem2}`, known signal density $f(\lambda)$) | `New-Dubov-Appl_Stat-ArXiv-2025.tex:324-331` | `lemma_4_2` | `MinimaxFiltering.lean` |
| **Lemma 4.3** (`\label{lem3}`, known noise density $g(\lambda)$) | `New-Dubov-Appl_Stat-ArXiv-2025.tex:333-340` | `lemma_4_3` | `MinimaxFiltering.lean` |
| **Sec. 4 Saddle Point & Eq. (22)** (`\label{eq22}`, saddle-point inequalities & linear MSE functional) | `New-Dubov-Appl_Stat-ArXiv-2025.tex:342-352` | `IsSaddlePoint`, `saddlePoint_of_sup_mse`, `saddlePoint_sSup_eq`, `saddlePoint_implies_minimax`, `saddlePoint_implies_leastFavorable`, `optSpecCharSignal_eq_optSpecCharNoise`, `mse_at_optimal_linear_repr` | `Defs.lean`, `MinimaxFiltering.lean` |
| **Sec. 5 Class $D_{0,0}$ & Eqs. (23)–(24)** (`\label{eq23}`, moment class & Lagrange transformations) | `New-Dubov-Appl_Stat-ArXiv-2025.tex:356-374` | `momentDensityClass`, `momentClassD00`, `mem_momentClassD00_iff_mem_momentDensityClass`, `rankOneOp`, `diagSqOp`, `outer_invOpTranspose_eq`, `lagrange_eq23_of_outer_diag`, `lagrange_eq24_of_outer_diag`, `integral_spectralQuadForm_of_rankOne_eq_diagSqOp` | `Defs.lean`, `MomentClassD00.lean` |
| **Theorem 5.1** (`\label{thm2}`, least favorable densities & minimax characteristic in $D_{0,0}$) | `New-Dubov-Appl_Stat-ArXiv-2025.tex:381-385` | `theorem_5_1`, `d00_single_mode_lagrange_solution`, `theorem_5_1_psd_kkt`, `d00_three_mode_saddlePoint`, `d00_diagonal_lagrange_three_mode_counterexample` | `MomentClassD00.lean` |
| **Corollary 5.1** (`\label{corr3}`, least favorable density in $D_{0,0}$ with one density known) | `New-Dubov-Appl_Stat-ArXiv-2025.tex:388-391` | `corollary_5_1_known_signal`, `corollary_5_1_known_noise` | `MomentClassD00.lean` |

## Module Structure

- [`Defs.lean`](Papers/arxiv_2511_00990/Defs.lean): Canonical Hilbert spaces `SeqL2` (`ℓ₂(ℂ)`) and `InnovSpace M` (`ℂ^M`),
  conjugate-transpose calculus, periodically correlated processes, spectral densities, regularity,
  canonical factorizations, causal convolutions, `meanSquareError`, `optimalMSE`, optimal filter
  expressions, minimax/saddle-point predicates, and moment class `momentClassD00`.
- [`StationarySequence.lean`](Papers/arxiv_2511_00990/StationarySequence.lean): Section 2 correlation stationarity,
  bijectivity of `freqEnum`, orthonormality of `periodBasis`, zero-mean slice components, spectral
  trace identity, regularity/singularity subspace properties, harmonic and white-noise producers,
  and Section 3 interval decomposition and slice-shift analysis.
- [`SpectralParseval.lean`](Papers/arxiv_2511_00990/SpectralParseval.lean): Spectral quadratic-form algebra, causal Fourier
  uniqueness on `AddCircle (2π)`, frequency-domain Parseval identity, and factorized MSE
  decompositions.
- [`WhiteNoiseFiltering.lean`](Papers/arxiv_2511_00990/WhiteNoiseFiltering.lean): Countable-multiplicity (`ℓ₂(ℂ)`)
  canonical factorizations, Parseval and Theorem 3.1 on `SeqL2`, non-vacuous positive-dispersion
  (`σ² > 0`) Corollaries 3.1 and 3.2 linked to `optimalMSE`, concrete MA(1) positive-dispersion
  witnesses (`σ² = 1`, MSE `11 / 16`), and finite-multiplicity trace-class white-noise
  specializations.
- [`L2Filtering.lean`](Papers/arxiv_2511_00990/L2Filtering.lean): General `L₂⁻(f + g)` Hardy-space Theorem 3.1 without
  `ℓ¹` summability assumptions (`hardySubspace`, `hardyProj`, `theorem_3_1_l2_signal`,
  `theorem_3_1_l2_noise`, and witness `theorem_3_1_l2_signal_witness`) together with the
  stochastic `L₂(P)` spectral isometry for Equation (10) (`stochastic_mse_eq_meanSquareError` and
  witness `stochastic_mse_witness`).
- [`ClassicFiltering.lean`](Papers/arxiv_2511_00990/ClassicFiltering.lean): Completing-the-square MSE identities,
  Theorem 3.1 (including `theorem_3_1_stochastic_signal` and `theorem_3_1_stochastic_noise`),
  Corollaries 3.1 and 3.2, `optimalMSE` evaluations, and the `L₂(P)` past-subspace estimate
  embedding.
- [`MinimaxFiltering.lean`](Papers/arxiv_2511_00990/MinimaxFiltering.lean): Section 4 conditional extremum characterizations
  (Lemmas 4.1, 4.2, and 4.3), saddle-point minimax and least-favorable theorems, pointwise
  equivalence of signal and noise optimal characteristics, and Equation (22) linear spectral
  representation.
- [`MomentClassD00.lean`](Papers/arxiv_2511_00990/MomentClassD00.lean): Section 5 moment class `D_{0,0}`, Lagrange
  multiplier Equations (23)–(24), Theorem 5.1, Corollary 5.1, general PSD-cone KKT criterion,
  single-mode Lagrange solution, three-mode rank-one saddle point, and three-mode diagonal Lagrange
  counterexample.

## Formalization Notes

### Continuous-to-Discrete Slice Index Shift (Section 3)

In `New-Dubov-Appl_Stat-ArXiv-2025.tex:169` and `New-Dubov-Appl_Stat-ArXiv-2025.tex:173`, the
functional $A\zeta = \int_0^\infty a(t)\zeta(-t)\,dt$ is decomposed over $[jT, (j+1)T)$ as
$\sum_{j=0}^\infty \int_0^T a_j(u)\zeta_{-j}(-u)\,du$ with $\zeta_{-j}(-u) = \zeta(-u - jT)$ and
written as $\sum_{j=0}^\infty \sum_{k=1}^\infty a_{kj}\zeta_{k,-j}$. For $u \in (0, T)$,
$-u - jT = (T - u) + (-j - 1)T \in ((-j - 1)T, -jT)$ (`neg_sub_mul_period`, `periodSlice_neg_sub`),
and $\tilde{e}_k(T - u) = \overline{\tilde{e}_k(u)}$ (`periodBasis_reflection`), so Parseval pairing
against $a_j(u)$ selects the shifted slice $\zeta_{k,-j-1}$ (`continuous_interval_fourier_shift`)
rather than $\zeta_{k,-j}$. The compiled theorem
`Papers.arxiv_2511_00990.continuous_index_shift_counterexample` (`StationarySequence.lean`)
verifies on a genuine $1$-periodically correlated process (`IsPeriodicallyCorrelated P ζ 1`)
$\zeta(t) = e^{i\pi t}\xi$ (with zero-mean unit-norm $\xi \in L_2(P)$ on a uniform two-point
probability space) and $a = \mathbf{1}_{[0, 1)}$ (for which all $k \ge 1$ Fourier coefficients of
$a$ vanish) that $\int_0^1 a(t)\zeta(-t)\,dt = -(2i/\pi)\xi$, whereas the unshifted $j = 0$
Fourier pairing equals $+(2i/\pi)\xi \ne -(2i/\pi)\xi$ and the shifted $j = -1$ slice equals
$-(2i/\pi)\xi$.
All discrete sequence theorems in Sections 3–5 operate directly on the indexed sequence
$\sum_{j=0}^\infty \vec{a}_j^\top \vec{\zeta}_{-j}$ and are unaffected by this continuous-time
re-indexing.

### White-Noise Multiplicity in Corollaries 3.1 and 3.2 (Section 3)

In `New-Dubov-Appl_Stat-ArXiv-2025.tex:282-291`, Corollaries 3.1 and 3.2 take one of the
$\ell_2(\mathbb{C})$-valued sequences to be white noise with uniform coordinate dispersion
$\sigma^2 > 0$, i.e., constant operator-valued spectral density $f(\lambda) = \sigma^2 I_{\ell_2}$
(or $g(\lambda) = \sigma^2 I_{\ell_2}$). Such an operator cannot factor through a finite-dimensional
innovation space $\mathbb{C}^M$ for $\sigma^2 > 0$ (nor is it trace-class on infinite-dimensional
$\ell_2(\mathbb{C})$); it admits the canonical factorization $\Phi(\lambda) = \sigma I_{\ell_2}$ on
the countable-multiplicity innovation space $\ell_2(\mathbb{C})$ (`SeqL2`). Accordingly,
`corollary_3_1_signal`, `corollary_3_1_noise`, `corollary_3_2_signal`, and `corollary_3_2_noise`
(`WhiteNoiseFiltering.lean`, re-exported in `ClassicFiltering.lean`) formalize the full
countable-multiplicity white-noise spectral density `whiteNoiseDensity σSq` connected directly to
`optimalMSE` and Theorem 3.1, with concrete positive-dispersion MA(1) witnesses at $\sigma^2 = 1$
(`corollary_3_1_signal_witness_pos`, `corollary_3_1_noise_witness_pos`,
`corollary_3_2_signal_witness_pos`, `corollary_3_2_noise_witness_pos`, all giving
$\Delta(f, g) = 11/16 > 0$). In addition, `corollary_3_1_signal_finiteRank` and
`corollary_3_1_noise_finiteRank` (witnessed by `corollary_3_1_finiteRank_witness_pos` at $M = 1$,
$\sigma^2 = 1$) cover the finite-multiplicity trace-class case when targets $\vec{a}_j$ lie in the
$M$-dimensional active subspace.

### Unconstrained Diagonal Lagrange System vs. PSD-Cone Saddle Point in Class D_{0,0} (Section 5)

In `New-Dubov-Appl_Stat-ArXiv-2025.tex:361` and `New-Dubov-Appl_Stat-ArXiv-2025.tex:362`, applying
indefinite Lagrange multipliers to the diagonal second-moment constraints of $D_{0,0}$ without an
explicit positive-semidefinite cone slack operator yields the stationarity equations
$(b^0(\lambda))^\top S_g^0(e^{i\lambda})(S_g^0(e^{i\lambda}))^*\overline{b^0(\lambda)} = \{\alpha_k^2 \delta_{kn}\}$
and
$(b^0(\lambda))^\top S_f^0(e^{i\lambda})(S_f^0(e^{i\lambda}))^*\overline{b^0(\lambda)} = \{\beta_k^2 \delta_{kn}\}$.
Whenever a pair $(f^0, g^0) \in D_{0,0}$ satisfies these equations (for instance in single-harmonic
regimes, witnessed by `Papers.arxiv_2511_00990.d00_single_mode_lagrange_solution`), Equations (23)
and (24) hold, `h(f⁰, g⁰)` is minimax (`IsMinimaxSpecChar`), and `(h(f⁰, g⁰); f⁰, g⁰)` forms a
saddle point (`IsSaddlePoint`) with `(f⁰, g⁰)` least favorable in $D_{0,0}$, as proved in
`Papers.arxiv_2511_00990.theorem_5_1` and `Papers.arxiv_2511_00990.corollary_5_1_known_signal` /
`Papers.arxiv_2511_00990.corollary_5_1_known_noise`. However, each left-hand side is a
rank-at-most-one outer product on $\ell_2(\mathbb{C})$ and therefore vanishes on all but at most one
coordinate when diagonal; by pigeonhole, for multi-mode targets supported on three or more
harmonics, `Papers.arxiv_2511_00990.d00_diagonal_lagrange_three_mode_counterexample` proves that
no causal filter can satisfy both diagonal equations simultaneously, whereas the Loewner PSD-cone
KKT criterion on $D_{0,0}$ (`Papers.arxiv_2511_00990.theorem_5_1_psd_kkt`) yields the true
rank-one least-favorable pair, minimax filter, and saddle point
(`Papers.arxiv_2511_00990.d00_three_mode_saddlePoint`).

### Indexing and Inner-Product Conventions

- **Zero-based `ℕ` indexing**: `SeqL2` (`lp (fun _ : ℕ ↦ ℂ) 2`) and `freqEnum : ℕ → ℤ` use Lean's
  canonical `0`-based `ℕ` indexing; `freqEnum k = (-1)^{k+1} ⌊(k+1)/2⌋` enumerates
  `0, 1, -1, 2, -2, ...`, matching the `1`-indexed alternating order in
  `New-Dubov-Appl_Stat-ArXiv-2025.tex:127` and `New-Dubov-Appl_Stat-ArXiv-2025.tex:176`.
- **Sesquilinear convention**: Mathlib's `inner ℂ y x` is conjugate-linear in `y` and linear in `x`,
  matching the paper's $\langle x, y \rangle = E[x \overline{y}]$.

## Source & Attribution

- **Title**: *Filtering of periodically correlated processes*
- **Authors**: Iryna Dubovets'ka, Mykhailo Moklyachuk
- **Copyright**: Copyright (c) 2025 Iryna Dubovets'ka, Mykhailo Moklyachuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.00990 (`arXiv:2511.00990`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind (Section 5 of CC BY 4.0; see
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: Modifications: mathematical statements and proofs
  translated and formalized in Lean 4 as an AI-generated adapted work from the source paper. No
  endorsement by the original authors is implied.
