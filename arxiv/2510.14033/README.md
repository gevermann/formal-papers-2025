# Minimax Estimation Problem for Periodically Correlated Stochastic Processes

- **Authors**: Iryna Dubovets'ka, Mykhailo Moklyachuk
- **Paper**: *Minimax Estimation Problem for Periodically Correlated Stochastic Processes*
- **Source**: `arXiv:2510.14033v1` (submitted 2025-10-28; compiled TeX source `New-ArXiv-MinimaxEstimation.tex`, licensed under CC BY 4.0)
- **Lean Namespace**: `Papers.arxiv_2510_14033`
- **Axioms**: Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)

## Formalization Notes

All items below refer to the compiled LaTeX source `New-ArXiv-MinimaxEstimation.tex` of `arXiv:2510.14033v1` (submitted 2025-10-28). Each discrepancy has a compiling Lean 4 counterexample and amended statement in [`ErrataCounterexamples.lean`](Papers/arxiv_2510_14033/ErrataCounterexamples.lean).

### 1. Upper Summation Limit in $D_N(p, q)$ (Section 3, Line 220 vs. Line 258)

- **Source location**: `New-ArXiv-MinimaxEstimation.tex`, Section 3, line 220 (definition of $D_N(p, q)$) and line 258 (identity $D_N(N-p, N-q) = Q_N(p, q)$).
- **Note**: Line 220 defines the block matrix $D_N = \{D_N(p, q)\}_{p,q=0}^N$ by
  $$D_N(p, q) = \sum_{s=0}^{\min(N-p, N-q)} \vec{a}_{N-p+s} \cdot \vec{a}_{N-q+s}^*,$$
  and line 258 then states that $D_N(N-p, N-q) = Q_N(p, q)$, where $Q_N(p, q) = \sum_{s=0}^{\min(N-p, N-q)} \vec{a}_{p+s} \cdot \vec{a}_{q+s}^*$ (equation `(7)`, line 195). Replacing $(p, q)$ by $(N-p, N-q)$ in the formula on line 220 instead yields upper summation limit $\min(N - (N-p), N - (N-q)) = \min(p, q)$, referencing out-of-range coefficients $\vec{a}_{N+1}, \dots, \vec{a}_{2N}$ whenever $p + q > N$.
- **Counterexample (`errata_line220_DN_upper_limit`)**: Take $N = 1$, $p = q = 1$, $\vec{a}_0 = 0$, and $\vec{a}_1 = \vec{a}_2 = e_1 \in \ell_2(\mathbb{N})$. Then $Q_1(1, 1)_{0,0} = \sum_{s=0}^0 a_{1+s,0}\overline{a_{1+s,0}} = 1$, whereas the literal expression on line 220 gives $D_1(0, 0)_{0,0} = \sum_{s=0}^1 a_{1+s,0}\overline{a_{1+s,0}} = 2 \ne 1$.
- **Amended statement (`correctedDNEntry_rev_eq_paperQNEntry`, `finFlipKernelOp`)**: Setting the upper summation limit in $D_N(p, q)$ to $\min(p, q)$,
  $$D_N^{\mathrm{corr}}(p, q) = \sum_{s=0}^{\min(p, q)} \vec{a}_{N-p+s} \cdot \vec{a}_{N-q+s}^*,$$
  uses only $\{\vec{a}_0, \dots, \vec{a}_N\}$ and satisfies $D_N^{\mathrm{corr}}(N-p, N-q) = Q_N(p, q)$ identically for all $N, p, q$.

### 2. Conjugation Permutation in the Coordinate Inner Product (Section 2, Lines 119–121)

- **Source location**: `New-ArXiv-MinimaxEstimation.tex`, Section 2, lines 119–121.
- **Note**: Using the orthonormal basis $\{\tilde{e}_k\}_{k \ge 1}$ of $L_2([0, T))$ defined on line 114 by $\tilde{e}_k(u) = T^{-1/2} e^{2\pi i (-1)^k \lfloor k/2 \rfloor u / T}$, line 117 expands $\zeta_j = \sum_{k=1}^\infty \zeta_{kj}\tilde{e}_k$ with $\zeta_{kj} = \langle \zeta_j, \tilde{e}_k \rangle$. Line 119 then writes $A\zeta = \sum_{j=0}^\infty \sum_{k=1}^\infty a_{kj}\zeta_{kj}$ with $a_{kj} = \langle a_j, \tilde{e}_k \rangle$ (line 121). Because $\int_0^T \tilde{e}_k(u)\tilde{e}_m(u)\,du = \langle \tilde{e}_k, \overline{\tilde{e}_m} \rangle$ equals $1$ when $m = k$ for $k = 1$ and when $\{k, m\} = \{2r, 2r+1\}$ for $r \ge 1$ (and $0$ otherwise), omitting the $(2r \leftrightarrow 2r+1)$ transposition `paperSwap` produces the wrong pairing on all nonzero Fourier modes.
- **Counterexample (`errata_line119_basis_swap`)**: For $T = 1$, $a_0(u) = \tilde{e}_3(u) = e^{-2\pi i u}$, and the centered $1$-periodically correlated process $\zeta(t) = e^{2\pi i t} X$ with $\|X\|_{L_2(\mathbb{P})} = 1$, the integral $\int_0^1 a_0(u)\zeta_0(u)\,du$ equals $X \ne 0$, whereas every term $a_{k,0}\zeta_{k,0}$ in the unpermuted sum vanishes because $a_{k,0}$ is supported at $k = 3$ while $\zeta_{k,0}$ is supported at $k = 2$.
- **Amended statement (`paperSwap`, `errata_line119_basis_swap`)**: Applying the transposition `paperSwap` ($0 \mapsto 0$, $2r+1 \leftrightarrow 2r+2$ in $0$-based indexing, corresponding to $2r \leftrightarrow 2r+1$ in $1$-based indexing) yields $\sum_{n=0}^\infty a_{\mathrm{paperSwap}(n), j}\zeta_{n, j} = \int_0^T a_j(u)\zeta_j(u)\,du$.

### 3. Pointwise Variance Bound vs. Period-Averaged $L_2([0, T); H)$ Energy Bound (Section 2, Line 102 vs. Lines 124, 149, 180, 253)

- **Source location**: `New-ArXiv-MinimaxEstimation.tex`, Section 2, line 102 vs. lines 124, 149, 180, and 253.
- **Note**: Line 102 defines the admissible class $\mathbf{Y}$ of mean-square continuous periodically correlated processes by the pointwise variance bound $E|\zeta(t)|^2 \le P/T$ for all $t \in \mathbb{R}$, whereas lines 124, 149, 180, and 253 work with the period-averaged $L_2([0, T); H)$ bound $\|\zeta_j\|_H^2 = \int_0^T E|\zeta_j(u)|^2\,du = \sum_{k=1}^\infty E|\zeta_{kj}|^2 \le P$ (`admissibleStationarySeqSet`). While every process satisfying $E|\zeta(t)|^2 \le P/T$ satisfies $\|\zeta_j\|_H^2 \le P$, the converse fails whenever $|a_0(u)|$ is not constant on $[0, T)$, so the supremum over the pointwise-bounded class $\mathbf{Y}_{\mathrm{cont}}$ (`admissiblePCSet`) is strictly smaller than $P \cdot \nu_N^2$.
- **Counterexample (`errata_line102_pointwise_vs_L2_bound`)**: Take $T = 1$, $P = 1$, $N = 0$, and $a_0(u) = \mathbf{1}_{[0, 1/2)}(u) \in L_2([0, 1))$. Here $P \cdot \nu_0^2 = \|a_0\|_{L_2([0, 1))}^2 = 1/2$, whereas for every mean-square continuous PC process $\zeta \in \mathbf{Y}_{\mathrm{cont}}$ satisfying $E|\zeta(t)|^2 \le 1$ pointwise, Cauchy–Schwarz on $[0, 1/2)$ gives $E|A_0\zeta|^2 = \|\int_0^{1/2}\zeta(u)\,du\|_{L_2(\mathbb{P})}^2 \le (1/2)^2 = 1/4 < 1/2$.
- **Amended statement (`admissibleStationarySeqSet`, `minimax_finFunctional`, `minimax_infFunctional`)**: Stating Theorems 1 and 2 on the period-averaged class $\mathbf{Y} = \{\{\zeta_j\}_{j \in \mathbb{Z}} \text{ stationary in } L_2([0, T); H) : \|\zeta_j\|_H^2 \le P\}$ (matching lines 124, 149, 180, and 253) restores the exact minimax equality $P \cdot \nu_N^2$ and $P \cdot \nu^2$.

## Source & Attribution

- **Title**: *Minimax Estimation Problem for Periodically Correlated Stochastic Processes*
- **Author(s)**: Iryna Dubovets'ka, Mykhailo Moklyachuk
- **Copyright**: Copyright © 2025 Iryna Dubovets'ka, Mykhailo Moklyachuk (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.14033 (`arXiv:2510.14033v1`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all definitions, constructions, and main theorems of Sections 1–3 of `arXiv:2510.14033v1` (Definition 1, Definition 2, the orthogonal Wold decomposition of weakly stationary $L_2([0, T); H)$-valued sequences, Theorem 1, and Theorem 2, equations `(1)`–`(14)`):

- **Periodically correlated processes and induced stationary sequences** (Definition 1, lines 94–128): mean-square continuous centered periodically correlated (PC) stochastic processes $\zeta : \mathbb{R} \to L_2(\mathbb{P})$ with period $T > 0$, their $T$-periodic correlation functions $K(t+u, u)$, and the generated weakly stationary $L_2([0, T); H)$-valued sequences $\{\zeta_j\}_{j \in \mathbb{Z}}$ expanded in the trigonometric orthonormal basis $\{\tilde{e}_k\}_{k \ge 1}$ of $L_2([0, T))$.
- **Past observation subspaces, regularity, and Wold decomposition** (Definition 2, lines 130–143): identification of the closed past observation subspace $\overline{\mathrm{span}}\{\zeta(t) : t < 0\}$ with $H_\zeta(-1)$, regularity ($\bigcap_n H_\zeta(n) = \{0\}$) and singularity ($\bigcap_n H_\zeta(n) = H_\zeta$), and the unique orthogonal decomposition $\zeta_j = \zeta_j^r + \zeta_j^s$ into regular and singular stationary sequences.
- **Spectral operators and Carathéodory–Fejér / Nehari approximation** (lines 174–263, 278–288): finite-horizon operators $A_N$ and $Q_N = A_N A_N^*$, infinite-horizon Hilbert–Schmidt operators $A$ and $Q = A A^*$ under condition `(5)` ($\sum_{j=0}^\infty \|\vec{a}_j\| < \infty$ and $\sum_{j=0}^\infty (j+1)\|\vec{a}_j\|^2 < \infty$), operator-norm convergence $\|Q_N\| \to \|Q\|$ (equation `(13)`), iterated Parrott $2 \times 2$ block contractive Hankel extensions, and uniform unit-circle approximation $\|A_N(e^{i\theta}) - C(e^{i\theta})\|_{\ell_2}^2 \le \|Q_N\| + \varepsilon$.
- **Minimax estimation theorems** (Theorem 1 and Theorem 2, lines 185–294):
  - **Theorem 1**: minimax MSE value $P \cdot \nu_N^2 = P \cdot \|Q_N\|$ for the finite-horizon functional $A_N\zeta = \sum_{j=0}^N \vec{a}_j^{\top}\vec{\zeta}_j$ over the class $\mathbf{Y}$ of weakly stationary $L_2([0, T); H)$-valued sequences satisfying $\|\zeta_j\|_H^2 \le P$, attained at a regular order-$N$ moving-average sequence in $\mathbf{Y}_R \subseteq \mathbf{Y}$ constructed from a top eigenvector of $Q_N$.
  - **Theorem 2**: minimax MSE value $P \cdot \nu^2 = P \cdot \|Q\|$ for the infinite-horizon functional $A\zeta = \sum_{j=0}^\infty \vec{a}_j^{\top}\vec{\zeta}_j$ under condition `(5)`, attained at a regular one-sided moving-average sequence in $\mathbf{Y}_R \subseteq \mathbf{Y}$ constructed from a top eigenvector of $Q$.

Three minor formula and convention discrepancies in the compiled TeX source are documented in `## Formalization Notes` and witnessed by compiling counterexamples in [`ErrataCounterexamples.lean`](Papers/arxiv_2510_14033/ErrataCounterexamples.lean).

## Source-to-Module Map

| Paper Section / Result | Source Lines | Lean Module | Key Declarations |
| --- | --- | --- | --- |
| Sec. 2: Trigonometric basis $\{\tilde{e}_k\}$, $L_2([0, T); H)$, Parseval | 113–128 | [`PeriodFourier.lean`](Papers/arxiv_2510_14033/PeriodFourier.lean) | `paperFreq`, `paperSwap`, `PeriodL2`, `pcComponentL2`, `norm_sq_periodL2_eq_tsum_pcComponentL2` |
| Sec. 3: Finite operators $A_N, Q_N = A_N A_N^*, D_N$, spectral attainment | 185–201, 220, 235–258 | [`FiniteSpectralOperator.lean`](Papers/arxiv_2510_14033/FiniteSpectralOperator.lean) | `finShiftOp`, `finKernelOp`, `finFlipKernelOp`, `exists_unit_eigenvector_of_isCompact_isSelfAdjoint_nonneg` |
| Sec. 3: Infinite operators $A, Q = A A^*$, $\|Q_N\| \to \|Q\|$ (eq. `(13)`) | 175–178, 265–288 | [`InfiniteSpectralOperator.lean`](Papers/arxiv_2510_14033/InfiniteSpectralOperator.lean) | `HasFiniteKernelEnergy`, `infShiftOp`, `infKernelOp`, `exists_unit_eigenvector_infKernelOp`, `tendsto_finKernelOp_norm` |
| Sec. 2: PC processes (Definition 1), stationary sequences $\mathbf{Y}$, $H_\zeta(-1)$, regularity (Definition 2, $\mathbf{Y}_R$) | 94–143, 180 | [`PeriodicallyCorrelated.lean`](Papers/arxiv_2510_14033/PeriodicallyCorrelated.lean) | `IsPeriodicallyCorrelated`, `admissiblePCSet`, `IsStationaryPeriodSeq`, `admissibleStationarySeqSet`, `pastObsSubspace_eq_pastSeqSubspace_neg_one`, `IsRegularSeq`, `IsSingularSeq`, `regularStationarySeqSet` |
| Sec. 2: Orthogonal Wold decomposition $\zeta_j = \zeta_j^r + \zeta_j^s$ | 135–138 | [`WoldDecomposition.lean`](Papers/arxiv_2510_14033/WoldDecomposition.lean) | `exists_wold_seq_decomposition`, `existsUnique_wold_seq_decomposition` |
| Sec. 2–3: Canonical moving-average witness & innovation projection bounds (eqs. `(2)`–`(3)`, `(9)`–`(10)`, `(14)`) | 151–161, 198–200, 228–256, 273–275, 289–292 | [`WhiteNoiseWitness.lean`](Papers/arxiv_2510_14033/WhiteNoiseWitness.lean) | `whiteNoiseMeasure`, `whiteNoiseVar`, `movingAvgSeq`, `movingAvgSeq_mem_regularStationarySeqSet`, `mse_movingAvgSeq_ge_fin`, `mse_movingAvgSeq_ge_inf` |
| Sec. 3: Finite Hankel operators & iterated Parrott $2 \times 2$ block extensions | 218–226 | [`CaratheodoryNehari.lean`](Papers/arxiv_2510_14033/CaratheodoryNehari.lean) | `circlePhase`, `finTrigPoly`, `negTrigPoly`, `hankelOp`, `exists_parrott_cons`, `exists_iterated_hankel_extension` |
| Sec. 3: Fejér Cesàro averaging & uniform circle approximation (eq. `(8)`) | 218–226 | [`FejerApproximation.lean`](Papers/arxiv_2510_14033/FejerApproximation.lean) | `exists_negTrigPoly_sup_norm_sq_le` |
| Sec. 3: Functionals $A_N\zeta, A\zeta$, causal estimators, spectral MSE bound (eq. `(8)`) | 174–226, 265–272 | [`SpectralUpperBound.lean`](Papers/arxiv_2510_14033/SpectralUpperBound.lean) | `finFunctional`, `infFunctional`, `finCausalEst`, `mseFunctional`, `spectral_mse_upper_bound` |
| Sec. 3: Main minimax theorems (Theorem 1 and Theorem 2) | 185–294 | [`MinimaxEstimation.lean`](Papers/arxiv_2510_14033/MinimaxEstimation.lean) | `minimax_finFunctional`, `minimax_infFunctional` |
| Sec. 2–3: Counterexamples for source discrepancies | 102, 119–121, 220, 258 | [`ErrataCounterexamples.lean`](Papers/arxiv_2510_14033/ErrataCounterexamples.lean) | `errata_line220_DN_upper_limit`, `errata_line119_basis_swap`, `errata_line102_pointwise_vs_L2_bound` |
| Top-level umbrella export | — | [`../arxiv_2510_14033.lean`](Papers/arxiv_2510_14033/) | Re-exports all modules in `Papers.arxiv_2510_14033` |
