# Further Statistical Study of NISQ Experiments (`arXiv:2512.10722`)

Lean 4 (`v4.36.0`) formalization of the mathematical models, probabilistic error bounds, and
statistical estimation analyses in *Further Statistical Study of NISQ Experiments* by Gil Kalai,
Tomer Shoham, and Carsten Voelkmann (`arXiv:2512.10722`), proved with zero `sorry` solely under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Further Statistical Study of NISQ Experiments*
- **Author(s)**: Gil Kalai, Tomer Shoham, Carsten Voelkmann
- **Copyright**: Copyright © 2025 Gil Kalai, Tomer Shoham, Carsten Voelkmann (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.10722 (`arXiv:2512.10722v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

`arXiv:2512.10722` combines mathematical and statistical modeling of Noisy Intermediate-Scale
Quantum (NISQ) random-circuit sampling experiments with empirical dataset evaluations (CSV/tarball
tabulations for Sycamore, Quantinuum H2, Harvard/QuEra, and USTC Zuchongzhi, together with
correspondence logs in Section 3.2 and Appendices D and G--H). Every mathematical formula,
probabilistic noise model, statistical estimator, and analytical comparison in the manuscript is
formalized under standard Lean axioms on canonical carriers (`Cslib.Quantum.Circuit`,
`Cslib.Probability.PMF.pi`, `PMF`, `MeasureTheory.Measure.pi`, and
`PaperLib.Statistics.uniformMixture`), while purely empirical dataset tabulations and prose
correspondence summaries carry no separate theorem obligations:

1. **Formula (77) Digital Error Model and AM-GM Heterogeneity Effect** (`Section 2.1`,
   `Section 2.4`, `Appendix B`, Equations (1)--(3), Table 4):
   - `DigitalErrorModel.noError_prob_eq_formula77` proves that Formula (77) equals the exact
     probability of zero component errors under mutually independent Bernoulli gate and readout
     error channels (`Cslib.Probability.PMF.pi`).
   - `disjoint_oneGateIndices_twoGateIndices_and_card` and
     `circuitFormula77_const_eq_formula77Avg` connect `circuitFormula77` on
     `Cslib.Quantum.Circuit n` to `formula77Avg`.
   - `prod_one_sub_le_pow_one_sub_mean`, `prod_one_sub_lt_pow_one_sub_mean_of_ne`, and
     `DigitalErrorModel.formula77_le_formula77Avg_means` prove via the weighted AM-GM inequality
     that replacing heterogeneous qubit- or gate-specific error rates by their arithmetic average
     strictly overestimates the survival product whenever individual error rates vary.
2. **Relative Estimation Deviation (`DEV`) vs. Systematic Bias** (`Section 2.2`, `Section 4`,
   Equation (4)):
   - `unbiased_independent_formula77_expectation` proves that mutually independent unbiased
     component error estimators make the plug-in Formula (77) estimator unbiased.
   - `qubit_estimation_error_std_eq` and `total_estimation_error_std_le_dev` establish the exact
     $\delta \sqrt{n}\, e_{\mathrm{ro}}$ single-class standard deviation and the combined
     three-class `DEV` upper bound on product probability spaces `MeasureTheory.Measure.pi`.
   - `systematic_bias_linear_growth` proves that any positive systematic estimation bias produces
     linear $\Omega(n)$ cumulative drift dominating $C \sqrt{n}$.
   - `sycamoreRelativeDeviation_53_795_301_bounds` verifies the $n = 53$, $|\mathcal{G}_1| = 795$,
     $|\mathcal{G}_2| = 301$ Sycamore calculation (`0.0858 < DEV < 0.0859`, i.e., `~8.6%` at
     `main.tex:179`).
3. **Patch Circuits and Refined Discrete-Error Model** (`Section 2.5`, `Section 3.3`,
   `Appendix B`, `Appendix E`, Tables 6--7):
   - `formula77_disjoint_patches_mul` and `patchAdjustedPrediction_eq_remove_twoGates` prove exact
     multiplicativity of Formula (77) across disjoint qubit patches and the boundary two-gate
     removal identity $\mathrm{Adj.\ pred} = (1 - e_2)^{-a} \cdot \mathrm{Pred}$ (`main.tex:843`).
   - `refinedDiscreteFidelity_le_and_lt_formula77` proves that Formula (77) upper-bounds (and
     strictly exceeds under any positive idle or `P0` state-preparation error) USTC's refined
     discrete-error model.
4. **1201-Point RGB Colorbar Interpolation and $L^1$ Retrieval** (`Appendix A.2`, `main.tex:554–563`,
   Figure 1 and Tables 3--4):
   - `colorbarErrorValue_strictMono` and `exists_l1_minimal_colorbar_index` prove strict
     monotonicity across all `1201` interpolated legend values (`12` intervals of `100` values plus
     the top tick) and existence of $L^1$-minimal RGB matches.
5. **Asymmetric Readout Channels, Depth-0 Proportion of 1's, and Leakage vs. Amplitude Damping**
   (`Section 3.4`, `Appendix A.1`, `Appendix F`, Tables 1--2, Table 4, Figures 7--9):
   - `toReal_bind_channel_true_of_balanced`, `toReal_bind_channel_zero_sub_one_of_balanced`,
     `toReal_readout_bitflip_prob_of_balanced`, and `singleQubitHadamardCircuit_readout_ones_eq`
     derive the depth-$0$ proportion of measured $1$'s $1/2 + (q_{0\to 1} - q_{1\to 0})/2$
     (`main.tex:1081`), the zero-minus-one percentage difference $q_{1\to 0} - q_{0\to 1}$
     (`Table 2 "Diff"`), and the balanced readout error rate $(q_{0\to 1} + q_{1\to 0})/2$
     (`Table 2 "Avg"`), instantiated concretely on `Cslib.Quantum.Gate.hadamard`.
   - `amplitudeDamping_measuredOnes_strictAnti`, `leakageToOne_measuredOnes_strictMono`, and
     `one_half_lt_leakageToOne_measuredOnes` formalize the contrasting depth dependence between
     amplitude damping (strictly decreasing in cycle count $m$) and gate leakage classified as
     $|1\rangle$ (strictly increasing in $m$, exceeding $1/2$ when $q_{1\to 0} \le q_{0\to 1}$).
6. **Quantum-Circuit Linear XEB vs. Unit-Interval MLE** (`Appendix C`, `main.tex:912–946`,
   Figures 3--5, referencing Eq. (4.14) of Rinott, Shoham, and Kalai 2022):
   - Built on the reusable statistical module `PaperLib.Statistics.Estimation.UniformMixture`,
     `circuitMLE_existsUnique_iff`, `circuitMLE_no_root_of_xeb_neg`,
     `circuitMLE_no_root_of_inv_sum_lt`, and `winsorized_xeb_mean_mem_Icc_and_eq_raw` characterize
     when a unique solution $\widehat{\phi}_{\mathrm{MLE}} \in [0, 1]$ to the depolarizing score
     equation exists, prove why negative XEB realizations and concentrated high-probability small
     samples admit no root in $[0, 1]$, and verify all regimes jointly on an explicit entangled
     $3$-qubit circuit (`nonvacuity_entangled_circuit_xeb_and_mle`).

## Module Structure

- `Papers/arxiv_2512_10722/Defs.lean` (`Papers.arxiv_2512_10722.Defs`): shared error-model
  structures, Formula (77) variants, asymmetric readout channels, depth-noise formulas, circuit
  XEB/MLE definitions, and RGB colorbar interpolation definitions.
- `Papers/arxiv_2512_10722/Formula77.lean` (`Papers.arxiv_2512_10722.Formula77`): independent
  no-error probability identity, AM-GM heterogeneity theorems, `DEV` variance and systematic-bias
  theorems, Sycamore `8.6%` benchmark bounds, patch-circuit and refined discrete-error theorems,
  RGB colorbar retrieval theorems, and `nonvacuity_formula77_models`.
- `Papers/arxiv_2512_10722/ReadoutAndXEB.lean` (`Papers.arxiv_2512_10722.ReadoutAndXEB`):
  asymmetric readout channel identities, Hadamard circuit realization, amplitude-damping versus
  leakage monotonicity theorems, quantum-circuit XEB versus `[0, 1]` MLE theorems, and
  `nonvacuity_entangled_circuit_xeb_and_mle`.
- `Papers/arxiv_2512_10722.lean` (`Papers.arxiv_2512_10722`): top-level umbrella module
  re-exporting all paper declarations.
- Shared textbook prerequisite in `PaperLib`:
  `PaperLib.Statistics.Estimation.UniformMixture`
  (`PaperLib/Statistics/Estimation/UniformMixture.lean`).

## Formalization Notes

- **Combined three-class relative deviation (Equation (4), `main.tex:177`)**: Under mutual
  independence across the three component classes ($\mathcal{Q}$, $\mathcal{G}_1$,
  $\mathcal{G}_2$), the exact $L^2$ standard deviation of the sum of unbiased class perturbations
  is $\delta \sqrt{n e_{\mathrm{ro}}^2 + |\mathcal{G}_1| e_1^2 + |\mathcal{G}_2| e_2^2}$, which is
  bounded above by the triangle-inequality sum
  $\mathrm{DEV} = \delta (\sqrt{n} e_{\mathrm{ro}} + \sqrt{|\mathcal{G}_1|} e_1 +
  \sqrt{|\mathcal{G}_2|} e_2)$ stated as a rough estimate in Equation (4). Within each single
  component class (`main.tex:182–183`), `qubit_estimation_error_std_eq` proves exact equality
  $\sigma = \delta \sqrt{n}\, e_{\mathrm{ro}}$, while `total_estimation_error_std_le_dev` proves the
  three-class upper bound $\sigma \le \mathrm{DEV}$.
- **Depolarizing MLE score root existence on `[0, 1]` (`main.tex:921–922, 944`)**: Figures 3--5
  compute the maximum-likelihood fidelity estimate via the score equation Eq. (4.14) of Rinott,
  Shoham, and Kalai (*Statistical Science* **37**, 2022) restricted to $[0, 1]$, noting that for
  some circuits no solution in $[0, 1]$ exists. `circuitMLE_existsUnique_iff` makes the exact
  boundary conditions explicit: for positive sampled ideal probabilities with at least one
  non-uniform outcome, a score root in $[0, 1]$ exists (and is unique) if and only if
  $\widehat{\phi}_{\mathrm{XEB}} \ge 0$ and $\sum_{i=1}^S (2^n p_C(y_i))^{-1} \ge S$.
