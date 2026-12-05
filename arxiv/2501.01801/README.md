# John Ellipsoids via Lazy Updates (`arXiv:2501.01801v1`)

Complete Lean 4 (`v4.36.0`) formalization of **David P. Woodruff** and **Taisuke Yasuda**,
*"John Ellipsoids via Lazy Updates"* (`arXiv:2501.01801v1`).

Every compiled definition, lemma, theorem, corollary, and algorithm in the source manuscript
(`main.tex`) — including all cited external building blocks (Schönhage rectangular matrix
multiplication, Strassen square multiplication, Lieb/Tropp Matrix Chernoff, leverage-score
sampling, CountSketch subspace embeddings, CLMMPS recursive coarse leverage scores, Gaussian
Johnson–Lindenstrauss, and the CCLY2019 approximate fixed-point iteration) — is proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s and zero megatheorems.

## Source & Attribution

- **Title**: *John Ellipsoids via Lazy Updates*
- **Author(s)**: David P. Woodruff, Taisuke Yasuda
- **Copyright**: Copyright © 2025 David P. Woodruff, Taisuke Yasuda (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.01801 (`arXiv:2501.01801v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2501_01801` and are re-exported from
`Papers/arxiv_2501_01801.lean`:

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Polytope, quadratic ellipsoid (`CslibFrontier` bridge), `IsApproxJohnEllipsoid`, `IsApproxScalar`, `IsApproxLoewner`, `weightedGram`, `leverageScore` (Def. 1.1), straight-line arithmetic circuit model `ArithOp`/`ArithProgram`/`MatMulAlgorithm`. |
| `SchonhageCircuit.lean` | Transposed tensor-power straight-line arithmetic circuit over `CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Batch`. |
| `Strassen.lean` | Strassen's square matrix multiplication (`matMulExponent := log 7 / log 2`, `2 < matMulExponent < 3`). |
| `FastMatMul.lean` | Block-partitioned Schönhage rectangular matrix multiplication (Theorem 1.4, Corollary 1.5). |
| `ChiSquaredProd.lean` | Products of i.i.d. and adaptive $\chi^2_k$ variables (Lemma 2.1, Lemma 2.2) and Gaussian Johnson–Lindenstrauss (Theorem 2.6). |
| `FixedPointAndStreaming.lean` | Approximate CCLY2019 fixed-point iteration (Theorem 2.5), Sherman–Morrison rank-1 update (`PaperLib` Woodbury), and multi-pass streaming algorithm (Algorithm 1, Theorem 1.8). |
| `MatrixChernoff.lean` | Two-sided rank-1 Matrix Chernoff bound via Lieb's concavity (`TauCeti`) and Tropp's master MGF bound, plus scalar Bernoulli cardinality Chernoff. |
| `LeverageSampling.lean` | Leverage-score spectral sampling (Theorem 2.3), simultaneous sample-size bound, and CLMMPS uniform-subset leverage expectation. |
| `CountSketch.lean` | Sparse matrix `nnz`, CountSketch subspace embedding, and PSD-median boosting to high probability. |
| `FastLeverageScores.lean` | Input-sparsity (Theorem 1.2) and fast-rectangular-matmul (Theorem 1.3) leverage-score approximation. |
| `CoarseLeveragePrelims.lean` | Product-measure Tonelli/union tools, singular-PSD leverage bounds, joint measurability, and single-level CLMMPS trial analysis. |
| `CoarseLeverageScores.lean` | Constant-depth recursive CLMMPS coarse leverage-score estimator used inside Algorithm 2. |
| `ApproxQuadraticPrelims.lean` | Counterexample for unweighted Algorithm 2 initialization, prefix marginalization, single-coordinate Tonelli, Borel measurability of `PosDef` and `IsApproxLoewner`, and step-cost bounds. |
| `ApproxQuadraticCore.lean` | Static product probability space, stochastic state recursion, adaptivity, exact weight products, and joint measurability for Algorithm 2 (`ApproxQuadratic`). |
| `ApproxQuadratic.lean` | Proof of Lemma 2.4 (`approx_quadratic_guarantee`). |
| `LazyJohnEllipsoidPrelims.lean` | Counterexample for unweighted Algorithm 3 weight reset, Loewner/John-ellipsoid stability lemmas, batched reset matrix `stackResetMat`, and fallback/main runtime combination bounds. |
| `LazyJohnEllipsoidCore.lean` | Concrete parameter schedule, static product probability space, stochastic execution, adaptivity, and joint measurability for Algorithm 3 (`JohnEllipsoid`). |
| `LazyJohnEllipsoid.lean` | Proof of the main theorem, Theorem 1.6 (`john_ellipsoid_lazy_algorithm`). |
| `Witnesses.lean` | Non-degenerate joint-hypothesis non-vacuity witnesses (`witnessMat` in $\mathbb{R}^{4\times 2}$) for the headline theorems. |

## Theorem and Algorithm Inventory

| Source Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2501_01801.*`) |
| :--- | :--- |
| Definition 1.1 (`main.tex:274-279`, Leverage score) | `leverageScore`, `leverageScore_eq_sSup`, `leverageScore_weighted`, `sum_leverageScore_of_posDef` |
| Theorem 1.2 (`thm:fast-leverage-scores`, `main.tex:318-325`) | `fast_leverage_scores` |
| Theorem 1.3 (`thm:linear-time-leverage-scores`, `main.tex:329-336`) | `linear_time_leverage_scores_of_embedding`, `linear_time_leverage_scores` |
| Theorem 1.4 (`thm:fast-matrix-multiplication`, `main.tex:340-343`) | `fast_rectangular_matmul_square` |
| Corollary 1.5 (`cor:fast-matrix-multiplication`, `main.tex:347-350`) | `fast_rectangular_matmul` |
| Theorem 1.6 (`thm:john-ellipsoid-algorithm`, `main.tex:362-369`) | `john_ellipsoid_lazy_algorithm` |
| Theorem 1.8 (`thm:streaming-john-ellipsoid`, `main.tex:409-412`) & Algorithm 1 (`alg:john-ellipsoid-streaming`, `main.tex:420-440`) | `streamingRun`, `streamingOutput`, `sherman_morrison_rank1_update`, `streaming_john_ellipsoid` |
| Algorithm 2 (`alg:approx-quadratic`, `main.tex:454-470`) | `approxQuadInit`, `approxQuadStep`, `approxQuadState`, `approxQuadQ`, `approxQuadU`, `approxQuadV`, `approxQuadStepOps`, `approxQuadTotalOps` |
| Lemma 2.1 (`lem:chi-square-chernoff`, `main.tex:486-500`) | `chiSqMomentConst`, `chi_square_prod_chernoff`, `adaptive_chi_square_prod_tail` |
| Lemma 2.2 (`lem:chi-squared-blow-up`, `main.tex:518-524`) | `blowUpDof`, `blowUpConst`, `chi_squared_prod_blow_up`, `adaptive_chi_squared_prod_blow_up` |
| Theorem 2.3 (`thm:leverage-score-sampling`, `main.tex:535-541`) | `leverageSampleAlpha`, `leverageSampleProb`, `leverageSampleDiag`, `leverage_score_sampling`, `leverage_score_sampling_with_size` |
| Lemma 2.4 (`lem:approx-quadratic`, `main.tex:545-552`) | `approx_quadratic_guarantee` |
| Algorithm 3 (`alg:john-ellipsoid`, `main.tex:567-585`) | `lazyBlockWeights`, `lazyStartWeight`, `lazyMainOutput`, `lazyMainOps`, `lazyJohnOutput`, `lazyJohnOps` |
| Theorem 2.5 (`thm:ccly2019`, `main.tex:589-596`) | `ccly2019_approx_fixed_point` |
| Theorem 2.6 (`thm:jl1984`, `main.tex:600-607`) | `gaussianMatMeasure`, `gaussian_johnson_lindenstrauss` |

## Upstream Libraries Reused

- **`CslibFrontier`**:
  - `CslibFrontier.Foundations.Analysis.Convex.Ellipsoid` (`quadEllipsoid_eq_ellipsoid_inv` in `Defs.lean`).
  - `CslibFrontier.Algorithms.MatrixMultiplication.Schonhage.Batch` (Schönhage's asymptotic rectangular matrix multiplication base scheme in `SchonhageCircuit.lean` and `FastMatMul.lean`).
- **`TauCeti`**:
  - `TauCeti.Analysis.Matrix.CovariancePseudoInverse`, `TauCeti.Analysis.Matrix.Sqrt`, `TauCeti.LinearAlgebra.Matrix.PosSemidef`, `TauCeti.Analysis.Matrix.EuclideanLin`, `TauCeti.Analysis.Matrix.FunctionalCalculus`.
  - `TauCeti.Analysis.Matrix.StrongSubadditivity`, `TauCeti.Analysis.Matrix.Entropy`, `TauCeti.Analysis.Matrix.Exponential.Log`, `TauCeti.Analysis.Matrix.Eigenvalues.Basic`, `TauCeti.Analysis.Normed.Algebra.MatrixExponential` (Lieb's concavity theorem for `MatrixChernoff.lean`).
  - `TauCeti.Probability.Distributions.ChiSquared.Basic`, `TauCeti.Probability.Moments.Determinacy`, `TauCeti.MeasureTheory.Integral.Pi` (`ChiSquaredProd.lean`).
- **`PaperLib`**:
  - `PaperLib.LinearAlgebra.Matrix.Woodbury` (Sherman–Morrison rank-1 update in `FixedPointAndStreaming.lean`).
- **`Mathlib`**: measure theory, probability, product measures, Gaussian distributions, matrix Loewner order, continuous functional calculus, real analysis, and combinatorics.

## Formalization Notes

During formalization of `arXiv:2501.01801v1` (`main.tex`), several minor statement/pseudocode
discrepancies were identified, verified with compiling counterexamples under standard Lean axioms,
and repaired so that all downstream results hold in full generality:

1. **Upper-tail parameter range in Lemma 2.1 (`lem:chi-square-chernoff`, `main.tex:494`)**:
   The upper-tail infimum is written as $\inf_{s > -k/2} C_{s,k}^t R^{-s}$, which allows $s < 0$
   where the exponentiation $x \mapsto x^s$ reverses the inequality $\prod X_i \ge R$. For $t = 1$,
   $k = 6$, $R = 2$, and $s = -1 \in (-3, 0)$, the right-hand side is strictly smaller than the
   left-hand side.
   - **Counterexample**: `Papers.arxiv_2501_01801.chi_square_chernoff_neg_s_counterexample`
     (`ChiSquaredProd.lean`).
   - **Repair**: Restrict the upper-tail parameter to $s > 0$ (`chi_square_prod_chernoff`). Also in
     the proof of Lemma 2.2 (`lem:chi-squared-blow-up`, `main.tex:526`), choosing $s = k/2$ hits
     the pole of $\Gamma(-s + k/2) = \Gamma(0)$ and writes $n^{\theta s}$ instead of
     $n^{-\theta s}$; our proof uses $s = k / 4 \in (0, k / 2)$ with
     $k = \max(4, \lceil 4(p+2)/\theta \rceil) = O(p/\theta)$.

2. **Averaged and normalized output in Theorem 2.5 (`thm:ccly2019`, `main.tex:589-596`)**:
   As stated in `main.tex:595`, Theorem 2.5 forms the ellipsoid from the last iterate
   $A^\top W^{(T)} A$ without averaging or $(1 + \eta)^{-1}$ normalization. Under the paper's
   approximate update hypothesis $w_i^{(t)} = (1 \pm \eta)\tau_i(\sqrt{W^{(t-1)}} A)$ with
   $\eta > 0$, even on a full-column-rank matrix $A = I_1$ where $w^{(t)} = 1 + \eta$ for all
   $t \ge 1$, the last iterate has $A^\top W^{(T)} A = (1 + \eta) I_1$, which violates
   $P \subseteq \sqrt{d} \cdot Q$ (matching Cohen–Cousins–Lee–Yang 2019, which averages and rescales
   the iterates).
   - **Counterexample**: `Papers.arxiv_2501_01801.ccly2019_last_iterate_unnormalized_counterexample`
     (`FixedPointAndStreaming.lean`).
   - **Repair**: Output the normalized average $\bar{Q} = \frac{(1 + \eta)^{-1}}{T} \sum_{t=0}^{T-1}
     A^\top W^{(t)} A$ (`ccly2019_approx_fixed_point`), which satisfies both inclusions
     $\frac{1}{\sqrt{1+\varepsilon}} Q \subseteq P \subseteq \sqrt{d} Q$ for all $\eta \le \varepsilon/5$
     and $T \ge 5 \varepsilon^{-1} \log(2n/d)$.

3. **Initial scaling factor $d/n$ in Algorithm 1 (`alg:john-ellipsoid-streaming`, `main.tex:429-432`)**:
   Pass $0$ of Algorithm 1 accumulates $Q^{(0)} = \sum_i a_i a_i^\top = A^\top A$ instead of
   $(d/n) A^\top A$, and Pass $t \ge 1$ sets $w_i^{(t)} = \prod_{t'=1}^t a_i^\top (Q^{(t'-1)})^- a_i$
   without the factor $d/n$. On the full-column-rank matrix $A = \begin{pmatrix} 1 \\ 1 \end{pmatrix}$,
   this yields $Q^{(0)} = (2)$ and $Q^{(t)} = (1)$ for $t \ge 1$, so the average
   $\frac{1}{T+1}\sum_{t=0}^T Q^{(t)} = \left(\frac{T+2}{T+1}\right) > 1$ violates
   $P \subseteq \sqrt{1} \cdot Q$ at $x = (1)$ for every $T \ge 1$.
   - **Counterexample**: `Papers.arxiv_2501_01801.streaming_unscaled_init_counterexample`
     (`FixedPointAndStreaming.lean`).
   - **Repair**: Scale $Q^{(0)}$ and each $w_i^{(t)}$ by $d / n$ (`streamingPass`,
     `streamingFinishPass`, `streaming_john_ellipsoid`).

4. **Initial weight propagation and indexing in Algorithm 2 (`alg:approx-quadratic`, `main.tex:464`)
   and Lemma 2.4 (`lem:approx-quadratic`, `main.tex:551`)**:
   Line 7 of Algorithm 2 (`main.tex:464`) defines $v_i^{(t)} = \prod_{t'=1}^t a_i^\top (\tilde{Q}^{(t'-1)})^- a_i$
   (and Lemma 2.4, `main.tex:551`, writes
   $v_i^{(t)} = \prod_{t'=1}^{t-1} a_i^\top (\tilde{Q}^{(t')})^- a_i$), omitting the initial weight
   factor $\tilde{w}_i^{(0)}$ passed to `ApproxQuadratic`. Even for $T = 1$,
   $A = \begin{pmatrix} 1 \\ 1 \end{pmatrix}$, and $\tilde{w}^{(0)} = (1/2, 1/2)$ with exact
   $\tilde{Q}^{(0)} = (1)$, the unweighted quadratic form gives
   $a_i^\top (\tilde{Q}^{(0)})^{-1} a_i = 1$ whereas $\tau_i(\sqrt{W^{(0)}} A) = 1/2$, violating
   the $(1 \pm \varepsilon)$ fixed-point recursion for every $\varepsilon < 1$.
   - **Counterexample**: `Papers.arxiv_2501_01801.approx_quadratic_unweighted_init_counterexample`
     (`ApproxQuadraticPrelims.lean`).
   - **Repair**: Propagate $v_i^{(t)} = \tilde{w}_i^{(0)} \prod_{j=0}^{t-1} a_i^\top (\tilde{Q}^{(j)})^- a_i$
     and $u_i^{(0)} = \tilde{w}_i^{(0)}$ (`approxQuadState`, `approx_quadratic_guarantee`), and
     sketch $\tilde{Q}^{(0)}$ via coarse leverage-score sampling rather than forming
     $A^\top \tilde{W}^{(0)} A$ explicitly in $O(n d^2)$ time.

5. **Block reset weights, index range, and output formation in Algorithm 3 (`alg:john-ellipsoid`,
   `main.tex:577-582`)**:
   - Line 8 of Algorithm 3 (the weight-reset step, `main.tex:578`) defines
     $\tilde{w}_i^{(b,t)} = \prod_{t'=1}^t \frac{1}{m}\|e_i^\top A (\tilde{Q}^{(t'-1)})^{-1/2} G^{(t'-1)}\|_2^2$,
     omitting the initial block weight $\tilde{w}_i^{(0)}$ (equal to $d/n$ on block $1$ and
     $\tilde{w}_i^{(b-1, T)}$ on block $b \ge 2$). Even with zero JL error on
     $A = \begin{pmatrix} 1 \\ 1 \end{pmatrix}$, omitting $\tilde{w}_i^{(0)} = 1/2$ yields
     $\tilde{w}^{(1,1)} = (1, 1)$ and $A^\top \mathrm{diag}(\tilde{w}^{(1,1)}) A = (2)$, violating
     $P \subseteq \sqrt{1} \cdot Q$ at $x = (1)$.
     - **Counterexample**: `Papers.arxiv_2501_01801.lazy_reset_unweighted_counterexample`
       (`LazyJohnEllipsoidPrelims.lean`).
   - Line 7 (`main.tex:577`) lists $(\tilde{Q}^{(T)})^{-1/2} G^{(T)}$ although Line 6 (`main.tex:576`)
     only samples $G^{(t-1)}$ for $t \in [T]$ (indices $0, \dots, T-1$); only those $T$ blocks are
     needed in the weight-reset step.
   - Lines 10–11 (`main.tex:581-582`) return $A^\top \tilde{W} A$, whose explicit formation takes
     $O(n d^2)$ time (exceeding the claimed complexity when $d = n^{0.2}$) and omits the
     $(1+\eta)^{-1}$ scaling.
     - **Repair**: Retain $\tilde{w}_i^{(0)}$ in `lazyBlockWeights`, stack indices $0, \dots, T-1$
       in `stackResetMat`, and return the normalized average of the already-computed $d \times d$
       approximate quadratics
       $\hat{Q} = \frac{(1 + \varepsilon/30)^{-1} (1 + \varepsilon/20)^{-1}}{BT} \sum_{b,t} \tilde{Q}^{(b,t)}$
       in $O(B T d^2)$ arithmetic operations (`lazyMainOutput`, `john_ellipsoid_lazy_algorithm`),
       dispatching to deterministic `streamingOutput` in the bounded/ultra-high-accuracy regime
       $n < N_0(p)$ or $n \le \varepsilon^{-1}$ so that Theorem 1.6 holds for all $n \ge 2$,
       $1 \le d \le n$, and $\varepsilon \in (0, 1)$ without extra lower bounds on $n$ or
       $\varepsilon$.

6. **Explicit CountSketch and $d$-only complexity terms in Theorem 1.3
   (`thm:linear-time-leverage-scores`, `main.tex:329-336`)**:
   `linear_time_leverage_scores_of_embedding` establishes the paper's headline
   $O(nd)\,\mathrm{polylog}(\varepsilon^{-1}\log(n/\delta)) +
   O(n)\,\mathrm{poly}(\varepsilon^{-1}\log(n/\delta))$ operation bound for the $A \cdot R$ fast
   rectangular matrix multiplication stage given a $(1 \pm \varepsilon/4)$ spectral embedding
   $\tilde{Q}$. In the full end-to-end sketching pipeline (`linear_time_leverage_scores`), the
   formalized bound additionally tracks the $2 L \cdot \mathrm{nnz}(A)$ ($O(nd \log(1/\delta))$)
   boosted CountSketch stage and the $O((d \varepsilon^{-1} \log(n/\delta))^4)$ $d$-only
   Gram/median/square-root stage omitted from the paper's headline statement (see also
   Implementation Notes below).

## Implementation Notes

- **Complexity decomposition in Theorem 1.3 (`thm:linear-time-leverage-scores`, `main.tex:329-336`)**:
  As explained in `main.tex:355`, fast rectangular matrix multiplication reduces the $A \cdot R$
  projection stage to $O(nd)\,\mathrm{polylog}(\varepsilon^{-1}\log(n/\delta)) +
  O(n)\,\mathrm{poly}(\varepsilon^{-1}\log(n/\delta))$ operations (`linear_time_leverage_scores_of_embedding`).
  In the full end-to-end sketching pipeline (`linear_time_leverage_scores`), we additionally track
  the explicit $2 L \cdot \mathrm{nnz}(A)$ boosted CountSketch stage ($O(nd \log(1/\delta))$) and
  the $d$-only Gram/median/square-root stage $O((d \varepsilon^{-1} \log(n/\delta))^4)$.

## Verification

Verified with:

- `lake build`
- Zero `sorry`s and standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
