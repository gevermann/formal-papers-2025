# Reveal-or-Obscure: A Differentially Private Sampling Algorithm for Discrete Distributions

Lean 4 (`v4.36.0`, `module` system) formalization of *Reveal-or-Obscure: A Differentially Private Sampling Algorithm for Discrete Distributions* (`arXiv:2504.14696v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All citations below refer to the compiled LaTeX source `main.tex` of `arXiv:2504.14696v1` (*Reveal-or-Obscure: A Differentially Private Sampling Algorithm for Discrete Distributions* by Naima Tasnim, Atefeh Gilani, Lalitha Sankar, and Oliver Kosut).

### 1. Strict Inequality and Top-Boundary Condition in Lemma 3

- **Source location**: `arXiv:2504.14696v1`, Appendix D, Lemma 3 (`main.tex:687-693`, Eq. (93)).
- **Note**: Lemma 3 states that for all $m = 1, 2, \dots, \left\lfloor \frac{1}{e^\varepsilon - 1} \right\rfloor$, the recursive probability $q_m$ satisfies the strict inequality
  $$q_m > t_m := \frac{w_m}{u_m - v_m}.$$
  Two boundary effects occur under the paper's standing assumptions ($k \ge 2$, $\varepsilon > 0$, $m \in \{1, \dots, \lfloor n/k \rfloor\}$):
  1. *Interior equality when $(m + 1)k = n$*: Because $u_m = \frac{1}{k} - \frac{m + 1}{n}$ vanishes when $(m + 1)k = n$, the inductive step $q_m = \frac{u_m}{v_m}(t_{m-1} - t_m) + t_m$ yields equality $q_m = t_m$. For $k = 2$, $n = 4$, $\varepsilon = \log(5/4)$, and $m = 1 \le \lfloor (e^\varepsilon - 1)^{-1} \rfloor = 4$, we have $q_1 = t_1 = \frac{3}{5}$.
  2. *Sign reversal at $m = \lfloor n/k \rfloor$ when $k \nmid n$*: When $k \nmid n$ and $m = \lfloor n/k \rfloor \ge 1$, we have $(m + 1)k > n$, so $u_m < 0$. Multiplying $q_{m-1} \ge t_{m-1} > t_m$ by $\frac{u_m}{v_m} < 0$ reverses the inequality in the inductive step (`main.tex:725-728`, Eqs. (107)–(110)). For $k = 3$, $n = 5$, $\varepsilon = \log(5/4)$, and $m = 1 = \lfloor 5/3 \rfloor \le 4$, we obtain $u_1 = -\frac{1}{15} < 0$ and
     $$q_1 = \frac{21}{34} < \frac{9}{14} = t_1.$$
- **Lean counterexamples & amended statements**:
  - Counterexamples in [`Errata.lean`](Papers/arxiv_2504_14696/Errata.lean): `Papers.arxiv_2504_14696.erratum_lemma3_equality_witness` and `Papers.arxiv_2504_14696.erratum_lemma3_top_boundary_witness`.
  - Amended theorems in [`DSROO.lean`](Papers/arxiv_2504_14696/DSROO.lean): `Papers.arxiv_2504_14696.dsRooThreshold_le_dsRooQ` proves $t_m \le q_m$ for all $(m + 1)k \le n$; `Papers.arxiv_2504_14696.dsRooThreshold_lt_dsRooQ` proves strict inequality $t_m < q_m$ for all $m \ge 1$ with $(m + 1)k < n$; and `Papers.arxiv_2504_14696.dsRooThreshold_le_dsRooQ_of_one_le` proves $t_m \le 0 \le q_m$ whenever $mk \le n$ and $m(e^\varepsilon - 1) \ge 1$.

### 2. Strict Inequality vs. Non-Strict Inequality in Lemma 4

- **Source location**: `arXiv:2504.14696v1`, Appendix D, Lemma 4 (`main.tex:733-738`, Eq. (111)).
- **Note**: Lemma 4 states that for every $m \in \left\{0, 1, \dots, \left\lfloor \frac{n}{k} \right\rfloor - 1\right\}$,
  $$u_m q_{m+1} < v_m q_m + w_m.$$
  When $k \mid n$ and $m = \frac{n}{k} - 1$ (including $m = 0$ when $k = n$), we have $u_m = \frac{1}{k} - \frac{m + 1}{n} = 0$, and at $m = \frac{n}{k} - 1 \ge 1$ with $q_{m+1} = 0$, equality holds: $u_m q_{m+1} = 0 = v_m q_m + w_m$. Specifically, for $k = 3$, $n = 6$, $\varepsilon = \log(5/4)$, and $m = 1 = \lfloor 6/3 \rfloor - 1$, we have $u_1 = 0$, $q_1 = \frac{3}{5}$, $q_2 = 0$, and $u_1 q_2 = 0 = v_1 q_1 + w_1$.
- **Lean counterexample & amended statements**:
  - Counterexample in [`Errata.lean`](Papers/arxiv_2504_14696/Errata.lean): `Papers.arxiv_2504_14696.erratum_lemma4_equality_witness`.
  - Amended theorems in [`DSROO.lean`](Papers/arxiv_2504_14696/DSROO.lean): `Papers.arxiv_2504_14696.dsRooU_mul_dsRooQ_succ_le` proves the non-strict inequality $u_m q_{m+1} \le v_m q_m + w_m$ for all $(m + 1)k \le n$ (which suffices for the differential privacy transition), and `Papers.arxiv_2504_14696.dsRooU_mul_dsRooQ_succ_lt` proves strict inequality whenever $(m + 1)k < n$.

### 3. Auxiliary Step-Decay and Top-Boundary Conditions in Theorem 2

- **Source location**: `arXiv:2504.14696v1`, Section 4, Theorem 2 (`main.tex:344-351`) and Appendix C (`main.tex:570-596`, Eqs. (55)–(61)).
- **Note**: Theorem 2 states unconditionally that Algorithm 2 (`DS-ROO`) is $\varepsilon$-differentially private. In Appendix C (`main.tex:570-573`, Eq. (55)), the proof assumes the slope condition
  $$1 - q_{\tilde{m}} < e^\varepsilon (1 - q_m)$$
  for neighboring strata $\tilde{m} \in \{m - 1, m, m + 1\}$, and `main.tex:589-592` (Eq. (60)) requires $q_m \ge t_m$ for the $\tilde{m} = m$ transition. While $1 - q_{m-1} \le e^\varepsilon(1 - q_m)$ follows automatically from antitonicity of $q_m$ (Lemma 2), two failure modes arise for small $\varepsilon > 0$:
  1. *Top-stratum violation when $k \nmid n$*: At $m = \lfloor n/k \rfloor \ge 1$ with $k \nmid n$, if $q_m < t_m$ (see Item 1 above), neighboring datasets in the top stratum can violate $\varepsilon$-DP. For $k = 3$, $n = 5$, and $\varepsilon = \log(5/4)$, the adjacent datasets $x = (0, 1, 2, 2, 2)$ and $x' = (0, 1, 2, 2, 0)$ in $(\mathrm{Fin}\,3)^5$ both have $m(x) = m(x') = 1$, yet
     $$M_{\mathrm{DS\text{-}ROO}}(x', 0) = \frac{61}{170} > \frac{60}{170} = e^\varepsilon M_{\mathrm{DS\text{-}ROO}}(x, 0).$$
  2. *Steep-decay violation when $1 - q_{m+1} > e^\varepsilon (1 - q_m)$*: Even for $m = 0 < \lfloor n/k \rfloor$, $q_m - q_{m+1}$ can exceed $(e^\varepsilon - 1)(1 - q_m)$. For $k = 8$, $n = 9$, and $\varepsilon = \log(4/3)$, we have $q_0 = \frac{8}{11}$ and $q_1 = \frac{2}{11}$, so $1 - q_1 = \frac{9}{11} > \frac{4}{11} = e^\varepsilon(1 - q_0)$. On the adjacent datasets $x = (1, 2, 3, 4, 5, 6, 6, 7, 7)$ ($m(x) = 0$) and $x' = (1, 2, 3, 4, 5, 0, 6, 7, 7)$ ($m(x') = 1$) in $(\mathrm{Fin}\,8)^9$, outcome $y = 7$ violates $\varepsilon$-DP:
     $$M_{\mathrm{DS\text{-}ROO}}(x', 7) = \frac{9}{44} = \frac{81}{396} > \frac{80}{396} = e^\varepsilon \cdot \frac{5}{33} = e^\varepsilon M_{\mathrm{DS\text{-}ROO}}(x, 7).$$
- **Lean counterexamples & amended statements**:
  - Counterexamples in [`Errata.lean`](Papers/arxiv_2504_14696/Errata.lean): `Papers.arxiv_2504_14696.erratum_theorem2_top_boundary_witness` and `Papers.arxiv_2504_14696.erratum_theorem2_decay_witness`.
  - Amended theorems in [`DSROO.lean`](Papers/arxiv_2504_14696/DSROO.lean): `Papers.arxiv_2504_14696.dsRooKernel_isEpsilonDP_of_conditions` proves exact $\varepsilon$-differential privacy under the sharp step-decay condition $1 - q_{m+1} \le e^\varepsilon(1 - q_m)$ for $(m + 1)k < n$ and top-boundary condition $t_{\lfloor n/k \rfloor} \le q_{\lfloor n/k \rfloor}$ when $k \nmid n$ and $\lfloor n/k \rfloor \ge 1$; additionally, `Papers.arxiv_2504_14696.dsRooKernel_isEpsilonDP_of_exp_ge_two` and `Papers.arxiv_2504_14696.dsRooKernel_isEpsilonDP_of_le` prove unconditional $\varepsilon$-DP whenever $\varepsilon \ge \log 2$ or $n \le k$.

## Source & Attribution

- **Title**: Reveal-or-Obscure: A Differentially Private Sampling Algorithm for Discrete Distributions
- **Authors**: Naima Tasnim, Atefeh Gilani, Lalitha Sankar, and Oliver Kosut
- **Copyright**: Copyright © 2025 Naima Tasnim, Atefeh Gilani, Lalitha Sankar, and Oliver Kosut
- **Source**: `arXiv:2504.14696v1` (https://arxiv.org/abs/2504.14696)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, https://creativecommons.org/licenses/by/4.0/)
- **Disclaimer of Warranties**: Provided without warranties as stated in Section 5 of the Creative Commons Attribution 4.0 International Public License (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications & Adaptation Notice**: These Lean 4 modules ([`Papers/arxiv_2504_14696.lean`](Papers/arxiv_2504_14696/), [`Defs.lean`](Papers/arxiv_2504_14696/Defs.lean), [`ROO.lean`](Papers/arxiv_2504_14696/ROO.lean), [`DSROO.lean`](Papers/arxiv_2504_14696/DSROO.lean), [`Errata.lean`](Papers/arxiv_2504_14696/Errata.lean)) and documentation ([`README.md`](README.md), `## Formalization Notes`) are an AI-generated formalization adapted from `arXiv:2504.14696v1`, translating and formalizing the mathematical definitions, mechanisms, theorems, and proofs into Lean 4. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2504_14696` and are re-exported by [`Papers/arxiv_2504_14696.lean`](Papers/arxiv_2504_14696/):

- **Problem Setup (Section 2 & Appendix A)**: Formalizes empirical symbol counts (`empCount`), empirical distributions (`empDist`, bridged to `TauCeti.Probability.empiricalFiniteMeasure`), the single-entry neighboring sensitivity bound $|\hat{P}_{x^n}(y) - \hat{P}_{x'^n}(y)| \le \frac{1}{n}$ (`abs_empDist_sub_le_of_adjacentDatasets`), the uniform distribution (`uniformDist`) with sharp simplex total variation diameter $1 - \frac{1}{k}$ (`finTvDist_uniformDist_le`, `finTvDist_uniformDist_single`), i.i.d. marginal distributions (`outputMarginal`, bridged to `PMF.bind` and `Measure.bind`), $\alpha$-accuracy (`IsAccurate`), and $\varepsilon$-differential privacy (`IsEpsilonDP`).
- **Reveal-or-Obscure (`ROO`, Section 3 & Appendices A–B)**: Formalizes Algorithm 1 (`rooKernel`), Markov kernel validity (`isDiscreteMarkovKernel_rooKernel`), Theorem 1 (`rooKernel_isEpsilonDP`, `outputMarginal_rooKernel`, `rooKernel_isAccurate`, `rooSampleComplexity_eq`, `rooParameters_of_accuracy_privacy`, `theorem_fixed_q`), Lemma 1 (`rooSampleComplexity_lt_raskhodnikova`, `rooSampleComplexity_lt_cheuNayak`, `lemma_sample_complexity`), and the concrete instantiation `rooBenchmark_fin3`.
- **Data-Specific Reveal-or-Obscure (`DS-ROO`, Section 4 & Appendices C–D)**: Formalizes the minimum empirical symbol count (`minEmpCount`), Algorithm 2 (`dsRooKernel`), the recursive mixing sequence (`dsRooQ`) with $0 \le q_m \le 1$, Lemma 2 (`dsRooQ_antitone`), amended Lemmas 3 and 4 (`dsRooThreshold_le_dsRooQ`, `dsRooThreshold_lt_dsRooQ`, `dsRooU_mul_dsRooQ_succ_le`, `dsRooU_mul_dsRooQ_succ_lt`), amended Theorem 2 (`dsRooKernel_isEpsilonDP_of_conditions` under the exact step-decay and non-divisible top-boundary conditions, plus unconditional privacy theorems `dsRooKernel_isEpsilonDP_of_exp_ge_two` for $\varepsilon \ge \log 2$ and `dsRooKernel_isEpsilonDP_of_le` for $n \le k$), Section 4.1 utility bounds (`finTvDist_outputMarginal_dsRooKernel_le`, `finTvDist_outputMarginal_dsRooKernel_lt`), and concrete benchmarks (`dsRooBenchmark_fin3`, `dsRooBenchmark_nondiv_fin2`).
- **Source Discrepancy Witnesses**: Formalizes concrete counterexamples in [`Errata.lean`](Papers/arxiv_2504_14696/Errata.lean) demonstrating why the strict inequalities in Lemmas 3–4 and the auxiliary conditions in Theorem 2 are necessary (see `## Formalization Notes`).

The empirical simulation curves in Figures 1–3 of `arXiv:2504.14696v1` are numerical experiments in the source preprint rather than formal theorems; their qualitative utility comparison is captured formally by `finTvDist_outputMarginal_dsRooKernel_le` and `finTvDist_outputMarginal_dsRooKernel_lt`.

## Section-to-Module Mapping

| Source Section (`arXiv:2504.14696v1`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 & Appendix A | [`Defs.lean`](Papers/arxiv_2504_14696/Defs.lean) | `empCount`, `empDist`, `abs_empDist_sub_le_of_adjacentDatasets`, `uniformDist`, `finTvDist_uniformDist_le`, `outputMarginal`, `IsAccurate`, `IsEpsilonDP` |
| Section 3 (Algorithm 1, Theorem 1, Lemma 1) & Appendices A–B | [`ROO.lean`](Papers/arxiv_2504_14696/ROO.lean) | `rooKernel`, `rooPrivacyBudget`, `rooAccuracy`, `rooSampleComplexity`, `theorem_fixed_q`, `lemma_sample_complexity`, `rooBenchmark_fin3` |
| Section 4 (Algorithm 2, Theorem 2, Section 4.1) & Appendices C–D | [`DSROO.lean`](Papers/arxiv_2504_14696/DSROO.lean) | `minEmpCount`, `dsRooQ`, `dsRooKernel`, `dsRooQ_antitone`, `dsRooThreshold_le_dsRooQ`, `dsRooU_mul_dsRooQ_succ_le`, `dsRooKernel_isEpsilonDP_of_conditions`, `dsRooKernel_isEpsilonDP_of_exp_ge_two`, `finTvDist_outputMarginal_dsRooKernel_lt`, `dsRooBenchmark_fin3`, `dsRooBenchmark_nondiv_fin2` |
| Source discrepancy witnesses | [`Errata.lean`](Papers/arxiv_2504_14696/Errata.lean) | `erratum_lemma3_equality_witness`, `erratum_lemma3_top_boundary_witness`, `erratum_lemma4_equality_witness`, `erratum_theorem2_top_boundary_witness`, `erratum_theorem2_decay_witness` |
