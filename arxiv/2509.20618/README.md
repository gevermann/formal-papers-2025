# Formalization of `arXiv:2509.20618v1`

Lean 4 formalization of:

> Zeyu Jia, Yury Polyanskiy, Alexander Rakhlin, *"A Gapped Scale-Sensitive Dimension and Lower Bounds for Offset Rademacher Complexity"*, `arXiv:2509.20618v1` (2025).

## Formalization Notes

This document records mathematical discrepancies identified in the compiled LaTeX source (`natarajan.tex`, `arXiv:2509.20618v1`) of Zeyu Jia, Yury Polyanskiy, and Alexander Rakhlin, *"A Gapped Scale-Sensitive Dimension and Lower Bounds for Offset Rademacher Complexity"*, together with formal counterexamples and amended statements in `Papers.arxiv_2509_20618`.

1. **Theorem 1 (`thm: offset-lower-bound-2`, `natarajan.tex:220-226`) fails at `p = 0`.**
   - *Source statement*: Assumes `p ≥ 0` and `d_{\mathrm{non}}(\mathcal{F}, \alpha, \alpha/(20 n C)) = \tilde{\Omega}(\alpha^{-p})`, concluding `\sup_{\mu, x} \mathbb{E}[\mathcal{R}_n(\mathcal{F}, \mu, x, \varepsilon)] = \tilde{\Omega}(n^{p/(p+2)})`.
   - *Discrepancy*: At `p = 0`, the right-hand side is `\tilde{\Omega}(1)`. However, taking `X = Unit`, `\mathcal{F} = \{f_- \equiv -1, f_+ \equiv 1\} \subseteq [-1, 1]^X`, and `C = 2`, the singleton tuple satisfies `d_{\mathrm{non}}(\mathcal{F}, \alpha, \alpha/(40 n)) = 1 = \Omega(\alpha^0)` for all `\alpha \in (0, 2]` and `n \ge 1`, while for every `n \ge 256`, `\mu \in [-1, 1]^n`, and `x \in X^n`, `\mathbb{E}[\mathcal{R}_n(\mathcal{F}, \mu, x, \varepsilon)] \le 4 (19/20)^n \to 0`. In Appendix A.5 (`L640-642, 675`), the non-sequential proof discards block `d` to absorb the fixed vector `\mu` at leaf padding rounds, yielding `(d - 1)/50 - 4`, which is negative when `d = 1` (unlike Theorem 2, where the adaptive tree `\mu` cancels padding rounds and `p = 0` holds).
   - *Counterexample & Repair*: Formalized in `thm1_p_eq_zero_counterexample` (`Papers/arxiv_2509_20618/Theorem1Counterexample.lean`); Theorem 1 (`tildeOmegaNat_nonseqOffsetRademacher`) requires `0 < p`. (Corollaries 1 and 2 still hold at `p = 0` via a direct `n`-independent `\alpha`-separated pair lower bound.)

2. **Global `\alpha > 0` scale quantification in `\tilde{\Omega}` (`natarajan.tex:102, 221, 247, 376, 390`).**
   - *Source statement*: Section 1 Notation (`L102`) defines `A(\alpha, n) = \tilde{\Omega}(B(\alpha, n))` to mean `A(\alpha, n) \ge c \cdot B(\alpha, n) / \log^r(n/\alpha)` for *all* `\alpha > 0` and all integers `n \ge 1`, and Theorems 1–2 and Corollaries 1–2 quantify over all `\alpha > 0`. Also, `\log(n/\alpha) = 0` when `\alpha = n` (notably `n = 1, \alpha = 1`).
   - *Discrepancy*: For any bounded class `\mathcal{F} \subseteq [-1, 1]^X` and any `\alpha > 2`, no pair of targets in `[-1, 1]` can be `\alpha`-separated, so `d_{\mathrm{non}}(\mathcal{F}, \alpha, \beta) = d^{\mathrm{seq}}(\mathcal{F}, \alpha, \beta) = 0` and `\log \mathcal{N}_\infty = \log \mathcal{N}_\infty^{\mathrm{seq}} = 0`. Thus the literal `\forall \alpha > 0` assumption holds for no nonempty bounded class.
   - *Counterexample & Repair*: Formalized in `global_alpha_gt_two_collapse` (`Papers/arxiv_2509_20618/GlobalScaleGuards.lean`). The predicates `TildeOmegaScale` and `TildeOmegaEntropy` restrict `\alpha` to `(0, \alpha_0]` with `\alpha_0 \in (0, 2]` and replace `\log(n/\alpha)` by `\log(2 e n / \alpha) \ge 1`.

3. **Missing sample-size packing condition `\alpha^{-p} \le n` in Corollaries 1 and 2 (`corr: transductive` at `natarajan.tex:246-249`, `corr: sequential` at `natarajan.tex:389-392`).**
   - *Source statement*: Assumes `\sup_{x_{1:n}} \log \mathcal{N}_\infty(\mathcal{F}, x_{1:n}, \alpha) = \tilde{\Omega}(\alpha^{-p})` (and similarly for `\mathcal{N}_\infty^{\mathrm{seq}}`) for *all* `n \ge 1` and small `\alpha > 0`.
   - *Discrepancy*: For any bounded class `\mathcal{F} \subseteq [-1, 1]^X` and any `p > 0`, at `n = 1` every covering number satisfies `\mathcal{N}_\infty(\mathcal{F}, x_{1:1}, \alpha) \le \lfloor 2/\alpha \rfloor`, so `\sup_{x} \log \mathcal{N}_\infty \le \log(2/\alpha) = o(\alpha^{-p} / \log^r(2e/\alpha))` as `\alpha \to 0^+`. Thus `TildeOmegaScale` on `\log \mathcal{N}_\infty` or `\log \mathcal{N}_\infty^{\mathrm{seq}}` is uninhabited for every bounded class when `p > 0`.
   - *Counterexample & Repair*: `global_covering_scale_vacuity_of_pos` (`Papers/arxiv_2509_20618/GlobalScaleGuards.lean`) proves this vacuity for all `\mathcal{F} \subseteq [-1, 1]^X` and `p > 0`. Restricting the covering assumption to the sample-consistent packing regime `\alpha^{-p} \le n` (`TildeOmegaEntropy`) yields the amended Corollaries 1 and 2 (`tildeOmegaNat_transductiveRegretValue_of_entropy` and `tildeOmegaNat_onlineRegressionValue_of_entropy` in `RegretLowerBounds.lean`), which are jointly satisfied by `unitIntervalLipClass` at `p = 1` (`unitIntervalLipClass_nonvacuity` in `LipschitzNonVacuity.lean`).

4. **Proposition 4 (`prop: log-necessary-non`, `natarajan.tex:202-205` and proof `L550-566`) depends on `\alpha` and fails for `\alpha \in (1/2, 1)`.**
   - *Source statement*: Claims existence of a single pair `(\mathcal{X}, \mathcal{F})` such that `d_{\mathrm{non}}(\mathcal{F}, \alpha, \beta) = 1` and `\mathrm{vc}(\mathcal{F}, \alpha) \ge \lfloor \log_2(1/\alpha) \rfloor` simultaneously for all `0 < 2\beta < \alpha < 1`, while the proof (`L551`) takes `d = \lfloor \log(1/\alpha) \rfloor` (base 2) and `\mathcal{X} = \{x_1, \dots, x_d\}`.
   - *Discrepancy*: First, the proof's `(\mathcal{X}, \mathcal{F})` depends on `\alpha` (the quantifiers are swapped). Second, for `\alpha \in (1/2, 1)` (e.g., `\alpha = 3/4, \beta = 1/4`), `\lfloor \log_2(1/\alpha) \rfloor = 0`, making `\{x_1, \dots, x_d\}` empty so `d_{\mathrm{non}}(\mathcal{F}_\alpha, \alpha, \beta) = 0 \ne 1`.
   - *Counterexample & Repair*: `nonseqRealGappedDim_paperLogSepClass_eq_zero` and `paperLogSepClass_three_quarters_counterexample` (`Papers/arxiv_2509_20618/NonSequentialComparison.lean`) witness the `\alpha = 3/4, \beta = 1/4` collapse; `paperLogSepClass_eq_one_and_scaleSensitiveDim_ge` verifies the `\alpha`-dependent construction on `\alpha \in (0, 1/2]`, and `exists_finite_nonseqRealGappedDim_eq_one_and_scaleSensitiveDim_ge` supplies a nonempty singleton witness for `\alpha \in (1/2, 1)`.

5. **Proposition 8 (`prop: log-necessary`, `natarajan.tex:359-362` and proof `L856-868`) requires `0 < 4\beta < \alpha < 1`.**
   - *Source statement*: States that on `\mathcal{X} = \{x\}` and `\mathcal{F} = [-1, 1]^{\mathcal{X}}`, for all `0 < 2\beta < \alpha < 1`, `d^{\mathrm{seq}}(\mathcal{F}, \alpha, \beta) = 1`.
   - *Discrepancy*: The proof (`L858`) writes `s_1(\varepsilon)[\varepsilon_1] = s_1(\varepsilon')[\varepsilon'_1]` and `|s_2(\varepsilon)[\varepsilon_2] - s_2(\varepsilon')[\varepsilon'_2]| \ge \alpha`, which only yields `|s_2(1,1)[1] - s_2(1,-1)[-1]| \le 4\beta`, not `\le 2\beta`, because at the first level `|f^{\varepsilon}(x) - s_1(1)[1]| \le \beta` allows a `2\beta` spread between realizations `f^{(1,1)}(x)` and `f^{(1,-1)}(x)`. Whenever `0 < \alpha \le \min(1, 4\beta)`, choosing `s_1 = (-\alpha/2, \alpha/2)` and depth-2 subtrees `(-\alpha, 0)` and `(0, \alpha)` shatters a depth-2 tree via `f = \pm 3\alpha/4, \pm \alpha/4`, giving `d^{\mathrm{seq}}(\mathcal{F}, \alpha, \beta) \ge 2`.
   - *Counterexample & Repair*: `two_le_seqRealGappedDim_singleton_of_le_four_mul` and `seqRealGappedDim_unit_three_quarters_quarter_ne_one` (`Papers/arxiv_2509_20618/SequentialComparison.lean`) witness `d^{\mathrm{seq}}(\mathcal{F}, 3/4, 1/4) \ge 2 \ne 1` under `0 < 2\beta < \alpha < 1`; `seqRealGappedDim_singleton_eq_one_and_seqScaleSensitiveDim_ge` proves the sharp amended result under `0 < 4\beta < \alpha < 1`.

6. **Minor typographical and index glitches (`natarajan.tex`).**
   - Main text: `L166` writes `"smallest sequential cover"` for non-sequential covering; `L184` writes `t \in [n]` for `t \in [d]`; `L199` cross-references `\pref{prop: d-less-f}` and `\pref{prop: f-less-d}` instead of the non-sequential labels; `L330` writes `x_{1:n}` for `\bx`; `L343` writes `\{-1, 1\}^n` for `\{-1, 1\}^d`.
   - Appendix A.1 (`L428`) prints `\frakc(s_t[-1], s_t[-1]) \ge \alpha` (should be `\frakc(s_t[-1], s_t[1]) \ge \alpha`), `L426` writes `\{x_{1:l}\}`, and `L474` writes `x_t^\star`.
   - Appendix A.2 (`L492`) writes `x_{1:n}` instead of `x_{1:d}` and `L497` writes `f(x_t)` instead of `f^\varepsilon(x_t)`.
   - Appendix A.4 (`L600-601`) has typo indices in `\alpha^\varepsilon`, and Appendix A.5 (`L641`) writes `n - k_1 - \dots - k_d` instead of `n - k_1 - \dots - k_{d-1}`.
   - Appendix B.1 swaps `(d, n)` in `\mathfrak{G}(d, n)` and `g_M(d, n)` (`L721, L723`), writes `k+1` for `d+1` (`L743`), writes `t \in [n]` for `t \in [d]` (`L777`), and writes `\{-1, 1\}^d` and `depth-d` for `n` (`L783, 787`).
   - Appendix B.2 (`L866`) writes `-\sum_{i=t+1}^d \epsilon_i \epsilon_t 2^{d-i}` for `+\sum_{i=t+1}^d \epsilon_i \epsilon_t 2^{d-i}` (inequality `\ge \alpha` remains valid).
   - Appendix B.3 (`L910`) writes `f(x_{[t-1, j]}(\varepsilon))` instead of `f(x_{[d, j]}(\varepsilon))` and `L930` writes `t_{1:[t-1, 0]}`.
   - These typographical glitches are corrected directly in the formalized proofs.

## Source & Attribution

- **Title**: *A Gapped Scale-Sensitive Dimension and Lower Bounds for Offset Rademacher Complexity*
- **Author(s)**: Zeyu Jia, Yury Polyanskiy, Alexander Rakhlin
- **Copyright**: Copyright © 2025 Zeyu Jia, Yury Polyanskiy, Alexander Rakhlin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.20618 (`arXiv:2509.20618v1`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations live strictly inside `namespace Papers.arxiv_2509_20618`.
- **Canonical Upstream Carriers**: Reuses `ProbabilityTheory.MistakeTree`, `ProbabilityTheory.WeightedMistakeTree`, `ProbabilityTheory.HasWeightedLittlestoneDimGe`, `TauCeti.rademacherMoment`, `TauCeti.one_div_sqrt_two_mul_norm_toLp_two_le_rademacherMoment_one`, and `ProbabilityTheory.sum_choose_le_exp_mul_div_pow`.
- **Formalization notes & Boundary Conditions**: `## Formalization Notes` records compiled-TeX boundary formalization notes in `arXiv:2509.20618v1` (with compiling counterexamples and amended formulations) for Theorem 1 at `p = 0`, global `α > 2` scale quantification, `p > 0` `n = 1` covering-rate quantification, Proposition 4, Proposition 8 (`4β < α`), and minor main-text/Appendix typos.

## Module Guide

- `Papers/arxiv_2509_20618.lean`: Public umbrella exporting all 16 formalization modules.
- `Papers/arxiv_2509_20618/Defs.lean`: Definitions 1–5, 11 (non-sequential gapped dimensions, covering numbers, classical & fixed-scale fat-shattering dimensions) and polylogarithmic growth predicates (`TildeOmegaScale`, `TildeOmegaEntropy`, `TildeOmegaNat`).
- `Papers/arxiv_2509_20618/SequentialDefs.lean`: Definitions 6–10 (sequential gapped dimensions, tree covering numbers, sequential fat-shattering dimension) on `ProbabilityTheory.MistakeTree`, plus bridge to `ProbabilityTheory.HasWeightedLittlestoneDimGe`.
- `Papers/arxiv_2509_20618/NonSequentialCovering.lean`: Lemma 1 (`lem: non-sequential-integer`) and Proposition 1 (`prop: non-covering-fat`, both net and Euclidean versions with explicit finiteness).
- `Papers/arxiv_2509_20618/NonSequentialComparison.lean`: Propositions 2, 3, 9, and 4 (`prop: d-less-f-non`, `prop: f-less-d-non`, `prop: fat-equivalence`, and `prop: log-necessary-non`).
- `Papers/arxiv_2509_20618/SequentialCovering.lean`: Lemma 3 (`lem: shattering-finite`) and Proposition 5 (`prop: seq-covering-fat`, both net and Euclidean versions with explicit finiteness).
- `Papers/arxiv_2509_20618/SequentialComparison.lean`: Equivalence with `ProbabilityTheory.weightedLittlestoneDim`, Propositions 6, 7 (`prop: d-less-f`, `prop: f-less-d`), amended Proposition 8 (`prop: log-necessary` for `0 < 4β < α < 1`), and compiling counterexample at `α = 3/4, β = 1/4`.
- `Papers/arxiv_2509_20618/OffsetProcesses.lean`: Non-sequential and sequential offset Rademacher processes, sharp Khintchine `L^1`–`L^2` block inequality on Boolean cubes, and conditional sign-cube splits.
- `Papers/arxiv_2509_20618/MinimaxReduction.lean`: Multi-round transductive (`eq: transductive`) and sequential (`onlineRegressionValue`) square-loss minimax games, Lemma 2 (`lem:transductive`), dual sequential reduction, and `α`-separated pair bounds.
- `Papers/arxiv_2509_20618/BlockLowerBounds.lean`: Shared finite-block Khintchine lower bounds, pair positivity, and asymptotic `0 < p` scale-to-horizon bridge (`tildeOmegaNat_of_large`, `tildeOmegaNat_of_enat_block_bound`).
- `Papers/arxiv_2509_20618/OffsetLowerBounds.lean`: Theorem 1 (`thm: offset-lower-bound-2`) finite-`n` block bound and `0 < p` asymptotic lower bound.
- `Papers/arxiv_2509_20618/SeqOffsetLowerBounds.lean`: Theorem 2 (`thm: offset-lower-bound`) predictable block-tree lower bound for all `0 ≤ p`.
- `Papers/arxiv_2509_20618/RegretLowerBounds.lean`: Corollaries 1 and 2 (`corr: transductive`, `corr: sequential`) in both `TildeOmegaEntropy` and `TildeOmegaScale` forms.
- `Papers/arxiv_2509_20618/Theorem1Counterexample.lean`: Compiling `p = 0` counterexample (`thm1_p_eq_zero_counterexample`) showing exponential decay `≤ 4 (19/20)^n` for Theorem 1 on `Unit`.
- `Papers/arxiv_2509_20618/GlobalScaleGuards.lean`: Global `α > 2` dimension collapse guard (`global_alpha_gt_two_collapse`) and `p > 0` global covering `TildeOmegaScale` vacuity at `n = 1` (`global_covering_scale_vacuity_of_pos`).
- `Papers/arxiv_2509_20618/LipschitzShattering.lean`: Bounded `1`-Lipschitz class `unitIntervalLipClass` on `[0, 1]` with `Θ(1/α)` gapped shattering and finite dimension upper bounds.
- `Papers/arxiv_2509_20618/LipschitzNonVacuity.lean`: Joint intended-domain non-vacuity (`unitIntervalLipClass_nonvacuity`) on `unitIntervalLipClass` at `p = 1`.
- `## Formalization Notes`: Detailed formalization notes report and amended statements.
