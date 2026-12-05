# Numerical Considerations in Weighted Model Counting

Lean 4 formalization of the mathematical definitions, reductions, floating-point and interval
error analyses, decision-diagram compilations, cancellation lower bounds, hybrid multi-precision
evaluation strategy, and Extended-Range Double (ERD) arithmetic of Randal E. Bryant, *Numerical
Considerations in Weighted Model Counting* (`arXiv:2508.06264v1`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Numerical Considerations in Weighted Model Counting*
- **Author(s)**: Randal E. Bryant
- **Copyright**: Copyright © 2025 Randal E. Bryant (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2508.06264 (`arXiv:2508.06264v1`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical vs. empirical content**: Every mathematical definition, algebraic reduction,
  lemma, theorem, rounding/interval precision bound, precision-selection criterion, decision-diagram
  compilation bound, cancellation construction, hybrid evaluation algorithm, and ERD floating-point
  operation in Sections 1–7 of `arXiv:2508.06264v1` is formalized on shared
  `BooleanCircuit.NNFFormula`, `BooleanCircuit.Literal`, `AlgebraicDecisionDiagram`,
  `FloatingPoint.rnBinade`/`roundDownBinade`/`roundUpBinade`/`IsBinaryFloat`/`IsFiniteBinaryFloat`/`unitRoundoff`,
  `NumericalAnalysis.RealInterval`, and `EReal` carriers inside `namespace Papers.arxiv_2508_06264`,
  with zero `sorry`s.
  Empirical benchmark runtime and scatter-plot measurements on MC2024 competition instances
  (Sections 4.5–4.6, 5.1–5.3, and 6 tables/plots) are experimental observations rather than
  mathematical theorems; all mathematical properties illustrated by those experiments (such as the
  tight $c = \log_{10} 3$ literal-product bound, pessimistic interval precision estimates,
  cascading precision thresholds, and four-stage hybrid reachability) are proved formally.

## Formalization Notes

The following minor statement discrepancies in `arXiv:2508.06264v1` are accompanied by compiling
standard-Lean-axioms counterexamples and sharp repaired theorems in `Papers.arxiv_2508_06264`:

1. **Missing-variable factor in smooth d-DNNF evaluation**
   (`wmc-arxiv.tex:445-447`, Section 2, Method 2):
   Smoothness requires $\mathcal{V}(\varphi_1) = \mathcal{V}(\varphi_2)$ at every disjunction, which
   allows $\mathcal{V}(\varphi) \subsetneq X$. Total assignments in $\mathcal{M}(\varphi)$ vary
   freely on $X \setminus \mathcal{V}(\varphi)$, multiplying $W(\varphi)$ by
   $\prod_{x \in X \setminus \mathcal{V}(\varphi)} (w(x) + w(\overline{x}))$
   (`Papers.arxiv_2508_06264.wmc_eq_arithEval_mul_prod_sdiff_of_smooth`). Counterexample on
   $X = \mathrm{Fin}\,2$: `Papers.arxiv_2508_06264.exists_smooth_ddnnf_wmc_ne_arithEval`. Exact
   equality $W(\varphi) = w(\varphi)$ holds whenever $\mathcal{V}(\varphi) = X$
   (`Papers.arxiv_2508_06264.wmc_eq_arithEval_of_smooth`, achieved by `toSmoothFull`).

2. **Table 1 rounded decimal displays**
   (`wmc-arxiv.tex:564-567`, Section 3, Table 1):
   Table 1 prints two-decimal rounded entries under `Upper` $\varepsilon$, `Lower`
   $\Delta(\mathrm{Rnd}(v), v)$, and `Lower` $\Delta(\hat{w}(\varphi), w(\varphi))$ for
   $p \in \{53, 64, 128, 256\}$. Several printed rounded figures lie slightly past the strict
   one-sided bound direction: $2^{-53} > 1.11 \times 10^{-16}$, $2^{-64} > 5.42 \times 10^{-20}$,
   $64\log_{10} 2 < 19.27$ (witnessed for $p = 64$ at $q = 1 + 2^{-64}$ by
   `Papers.arxiv_2508_06264.exists_rnBinade64_decimalPrecision_lt_19_27`), and in column 5 at
   $n = 10^7$, $53\log_{10} 2 - 7 - \log_{10} 7 < 8.11$, $128\log_{10} 2 - 7 - \log_{10} 7 < 30.69$,
   and $256\log_{10} 2 - 7 - \log_{10} 7 < 69.22$
   (`Papers.arxiv_2508_06264.table1_roundoff_and_precision_sharp`,
   `Papers.arxiv_2508_06264.table1_wmc_precision_sharp`). Conservative directed bounds
   ($< 1.12 \times 10^{-16}$, $< 5.43 \times 10^{-20}$, $\ge 19.26$, and $\ge 8.10, 11.42, 30.68, 69.21$)
   are proved in `Papers.arxiv_2508_06264.table1_roundoff_and_precision` and
   `Papers.arxiv_2508_06264.table1_wmc_precision`.

3. **Interval approximation-error bound on zero-containing intervals**
   (`wmc-arxiv.tex:599-600`, Section 3, immediately following Eq. (5)):
   Equation (5) sets $\delta(I) = 1$ when $0 \in I$ and $v^- < v^+$, whereas
   $\delta[\hat{v}, v] = |\hat{v} - v| / |v|$ is unbounded as nonzero $v \in I$ approaches $0$
   (`Papers.arxiv_2508_06264.exists_mem_interval_approxError_gt` on $I = \llbracket 0, 1 \rrbracket$,
   $\hat{v} = 1/2$, $v = 1/8$). The unguarded inequality holds when $0 \notin I$ or $v^- = v^+$
   (`Papers.arxiv_2508_06264.approxError_le_intervalApproxError_of_not_mem_zero_or_eq`), the
   clamped bound $\min(\delta[\hat{v}, v], 1) \le \delta(I)$ holds unconditionally
   (`Papers.arxiv_2508_06264.min_approxError_one_le_intervalApproxError`), and clamping at $0$ in
   Eq. (6) makes $\Delta(I) \le \Delta(\hat{v}, v)$ unconditional
   (`Papers.arxiv_2508_06264.intervalDecimalPrecision_le_decimalPrecision`).

4. **Second-order rounding cross-terms in single-step multiplication and addition**
   (`wmc-arxiv.tex:648-655, 669-675`, Sections 4.1–4.2):
   Rounding $\hat{v}\hat{w}$ or $\hat{v} + \hat{w}$ introduces second-order cross-terms
   $(s + t + 1)\varepsilon^2$ and $\max(s, t)\varepsilon^2$, witnessed under `rnBinade 53` by
   `Papers.arxiv_2508_06264.exists_rnBinade53_mul_approxError_gt` ($s = 2^{26}, t = 2^{27}$) and
   `Papers.arxiv_2508_06264.exists_rnBinade53_add_approxError_gt` ($s = t = 2^{52}$); repaired
   quadratic and linear bounds are proved in
   `Papers.arxiv_2508_06264.approxError_rnd_mul_le_quadratic` and
   `Papers.arxiv_2508_06264.approxError_rnd_add_le_quadratic`. Tracking exact multiplicative
   rounding depth (`HasRoundDepth`) confirms that Lemma 1 (`lemma_approx_pos`), Lemma 2
   (`lemma_approx_product`), and Theorem 1 (`thm_approx_pos_unrescaled`,
   `thm_approx_pos_rescaled_univ`, `thm_approx_pos_rescaled`) hold with their stated constants.

5. **Ambient variable count $|X|$ vs. dependency size $|\mathcal{V}(\varphi)|$ in rescaled Theorem 1**
   (`wmc-arxiv.tex:769-778`, Section 4.3, Theorem 1):
   Equation (2) multiplies by $P = \prod_{x \in X} s(x)$ over all ambient variables $x \in X$. When
   $\mathcal{V}(\varphi) \subsetneq X$, rounding the $|X|$ scale factors can cause precision loss
   controlled by $|X|$ rather than $|\mathcal{V}(\varphi)|$ alone, witnessed on $X = \mathrm{Fin}\,12$
   by `Papers.arxiv_2508_06264.exists_rescaled_wmc_precision_lt_of_nnfVars_lt_univ`. Theorem 1
   holds unconditionally with $n = |\mathcal{V}(\varphi)|$ for unrescaled WMC
   (`Papers.arxiv_2508_06264.thm_approx_pos_unrescaled`), unconditionally with $n = |X|$ for
   rescaled WMC (`Papers.arxiv_2508_06264.thm_approx_pos_rescaled_univ`), and with
   $n = |\mathcal{V}(\varphi)|$ for rescaled WMC when $\mathcal{V}(\varphi) = X$
   (`Papers.arxiv_2508_06264.thm_approx_pos_rescaled`).

6. **Balanced-sum tree height in general arithmetic expression bounds**
   (`wmc-arxiv.tex:844-851`, Section 4.4):
   For a $k$-argument sum, the formula $e(\psi') = \lceil \log_2(k - 1)\rceil + \max_i e(\psi_i)$
   gives $e(\psi_1 + \psi_2) = 1$ at $k = 2$, which is exceeded under IEEE-754 double rounding
   (`Papers.arxiv_2508_06264.exists_sum_two_approxError_gt_paperErrorUnits`). Using balanced-tree
   height $\lceil \log_2 k \rceil$ and accounting for quadratic cross-terms via $2\lceil \log_2 k\rceil$
   (`PosArithExpr.repairedErrorUnits`) yields `Papers.arxiv_2508_06264.approxError_flEval_le_repairedErrorUnits`
   and `Papers.arxiv_2508_06264.decimalPrecision_flEval_ge`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2508.06264v1`) | Lean Module | Key Formalized Content |
| :--- | :--- | :--- |
| Section 2 | `Papers/arxiv_2508_06264/WeightedModelCounting.lean` | Literals (`BooleanCircuit.Literal`, `litToNNF`), $\mathcal{V}(\varphi)$ (`nnfVars`), unique-subformula DAG size (`dagSize`), linear op count (`arithOpCount`), models $\mathcal{M}(\varphi)$, exact WMC (`wmc`), d-DNNF (`IsDDNNF`), decision-DNNF (`IsDecisionDNNF`), smoothness (`IsSmooth`), exact and rounded arithmetic evaluation (`arithEval`, `flArithEval`), smoothing DAG-size bounds (`dagSize_toSmooth_le`, `dagSize_toSmoothFull_le`), and unit-sum / smooth / rescaled / combined WMC reductions |
| Section 3 | `Papers/arxiv_2508_06264/ApproximationAndIntervals.lean` | Zero-exact relative approximation error (`approxError`), `EReal`-valued decimal precision (`decimalPrecision`), left-binary-point float characterization (`isBinaryFloat_iff_leftPoint`), `IsValidRounding` and `rnBinade` precision bounds, Table 1 unit-roundoff and single-rounding bounds, interval approximation error (`intervalApproxError`) and unconditional interval decimal-precision soundness (`intervalDecimalPrecision_le_decimalPrecision`), rounded-midpoint enclosure |
| Sections 4.1–4.3 | `Papers/arxiv_2508_06264/NonnegativeErrorBounds.lean` | Nonnegative multiplication and addition error propagation, multiplicative rounding-depth calculus (`HasRoundDepth`), Lemma 1 (`lemma_approx_pos`), smoothing rounding depths (`hasRoundDepth_toSmooth`, `hasRoundDepth_toSmoothFull`), and arbitrary association trees (`ProdTree`, `lemma_approx_product`) |
| Sections 4.3, 4.5 | `Papers/arxiv_2508_06264/WmcPrecisionBounds.lean` | Lemma 2 (`lemma_approx_product_univ`), Theorem 1 (`thm_approx_pos_unrescaled`, `thm_approx_pos_rescaled_univ`, `thm_approx_pos_rescaled`, `thm_approx_pos_toSmoothFull`), precision-selection Equations (9)–(10), Table 1 WMC precision bounds, and $c = \log_{10} 3$ literal-conjunction bound |
| Sections 2, 4.4 | `Papers/arxiv_2508_06264/DecisionDiagramCompilation.lean` | Compilation of satisfiable FBDDs (`IsReadOnceBDD`) and reduced OBDDs (`AlgebraicDecisionDiagram.IsReduced`) to `IsDecisionDNNF` and smooth full-dependency d-DNNF (`bddToSmoothFormula`), linear-in-$n$ smoothing size-expansion bounds (`dagSize_bddToSmoothFormula_le`), and Equation (6) WMC precision guarantees |
| Section 4.4 | `Papers/arxiv_2508_06264/ExpressionErrorBounds.lean` | Multi-argument nonnegative arithmetic expressions (`PosArithExpr`), balanced binary-tree addition (`flBalancedSum`), exact rounding depth (`roundDepth`), repaired error-unit recurrence (`repairedErrorUnits`), and target-$D$ precision selection (`decimalPrecision_flEval_ge`) |
| Section 5.1 | `Papers/arxiv_2508_06264/CancellationBounds.lean` | Floating-point non-associativity cancellation, smooth decision-DNNF family $\tau_n$ (`tauFormula`) on $n + 1$ variables with exact count $10^{-9n}$, catastrophic cancellation to $0$ for $p \le 18 n \log_2 10 - 3$ (`flArithEval_tauFormula_eq_zero`), and impossibility of sublinear precision schedules (`no_sublinear_precision_for_decisionDNNF`) |
| Section 5.2 | `Papers/arxiv_2508_06264/IntervalEvaluation.lean` | Directed binary rounding (`FloatingPoint.roundDownBinade`, `FloatingPoint.roundUpBinade`), outward-rounded interval arithmetic (`flIntervalAdd`, `flIntervalMul`), direct and combined mixed-weight interval WMC (`intervalDirectWMC`, `intervalCombinedWMC`), certified midpoint precision soundness, $\tau_n$ interval collapse, and pessimistic MPFI-128 witness (`exists_pessimistic_interval_wmc`) |
| Sections 4.6, 5.3, 6 | `Papers/arxiv_2508_06264/HybridEvaluation.lean` | Nonnegative format selection (`selectNonnegFormat`), cascading mixed-weight interval + rational evaluation (`evalMixedCascade`), four-stage $D = 30$ and general-$D$ hybrid WMC algorithms (`hybridWMC30`, `hybridWMC`), end-to-end decimal-precision guarantees (`decimalPrecision_hybridWMC30_ge`, `decimalPrecision_hybridWMC_ge`), and four-stage reachability witnesses |
| Section 7 | `Papers/arxiv_2508_06264/ExtendedRangeDouble.lean` | Normal IEEE-754 double values (`NormalIEEE64`) with $10^{\pm 1000}$ overflow/underflow, Extended-Range Double (`ERD`) canonical normalization and uniqueness, `HasInt64Exp` encoding of $(2 \cdot 10^{1000})^{10^{12}}$ and $(10^{-1000})^{10^{12}}$, binary, batch ($n \le 1023$ safe vs. $n > 1023$ overflow), and sequential `ERD` multiplication, and 5-branch `ERD.add` matching `rnBinade 53` with sharp cutoff at $e_1 - e_2 = 54$ |
| Umbrella export | `Papers/arxiv_2508_06264.lean` | Re-exports all ten modules of `Papers.arxiv_2508_06264` |
