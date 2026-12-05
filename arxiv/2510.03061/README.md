# Smooth Trade-off for Tensor PCA via Sharp Bounds for Kikuchi Matrices

Lean 4 (`v4.36.0`) formalization of **Pravesh K. Kothari** and **Jeff Xu**, *"Smooth Trade-off for Tensor PCA via Sharp Bounds for Kikuchi Matrices"* (`arXiv:2510.03061v1`).

## Source & Attribution

- **Title**: *Smooth Trade-off for Tensor PCA via Sharp Bounds for Kikuchi Matrices*
- **Author(s)**: Pravesh K. Kothari, Jeff Xu
- **Copyright**: Copyright © 2025 Pravesh K. Kothari, Jeff Xu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.03061 (`arXiv:2510.03061v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Lean Code License**: Apache License 2.0 (`Apache-2.0`, https://www.apache.org/licenses/LICENSE-2.0)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Overview

| Module | Contents |
|---|---|
| `Defs.lean` | Order-`r` symmetric tensors, Gaussian/Rademacher/boolean measures, spectral norm, even/odd Kikuchi matrices, cross-term matrices, trace-walk types, `BandeiraConjecture`. |
| `Spectral.lean` | Spectral-norm/trace-moment inequalities, Gaussian/Rademacher moment bounds, edge-value factor assignment, even/odd trace-walk expansions. |
| `VotingSpectral.lean` | Johnson-graph 1-step/`h`-step Dirichlet-form coupling (`johnson_one_step_dirichlet_le`) and PSD voting-matrix eigenvector recovery (`psd_voting_topEigenvector_corr`, **Lemma 4.6**). |
| `EvenWalks.lean` | Even-`r` step/vertex status accounting, first/last vertex duality, folklore trace bound (**Propositions 2.8–2.9**), and logarithmic-level corollary (**Claim 2.7**). |
| `EvenTrace.lean` | Sharp even-`r` step-bound (**Lemma 3.22**), trace-moment bound, exponential tail bound (`thm_main_even_exp_tail`), and **Theorem 1.8** (`thm_main_even`). |
| `OddWalks.lean` | Odd-`r` Kikuchi step uniqueness, 2-slot walk encoding, and odd-`r` first/last vertex duality. |
| `OddTraceEnc.lean` | Odd-`r` 10-branch step code (`SharpOddCode`), weights, and **Lemma 3.23** (`sharpOddWeight_sum_le`). |
| `OddTrace.lean` | Sharp odd-`r` expected trace-moment bound (`odd_sharp_trace_moment_bound`). |
| `OddTraceMain.lean` | Exponential tail bound (`thm_main_odd_exp_tail`) and **Theorem 1.9** (`thm_main_odd`). |
| `OddCross.lean` | High-probability spectral norm bound (`odd_cross_term_spectral_bound`) for the odd-`r` planted-noise cross term `kikuchiCrossOdd`. |
| `HighTraceLower.lean` | Multinomial/binomial lower bound (`fact_multinomial_choose_lower`), binary walk concatenation, **Lemma 1.15** / **Lemma 2.10** / **Lemma 4.1** (`lem_high_trace_lower_bound`), and `q = 1` counterexample. |
| `VarianceBound.lean` | Sharp Euclidean Lipschitz bound, Efron–Stein lower-difference bound, repaired **Proposition 4.9** variance bound (`prop_variance_bound_repaired`), and all-ones counterexample (`prop_variance_bound_proof_counterexample`). |
| `TalagrandHypercube.lean` | Self-contained `Mathlib`-only proof of **Theorem 4.8** (Talagrand's convex-distance exponential-moment inequality and two-sided median concentration on `[0, 1]^ι` under product Bernoulli(`1/2`)). |
| `LowerBound.lean` | Matching Rademacher spectral norm lower bound (**Lemma 1.17** / **Corollary 4.3**, `corollary_rademacher_lower_bound`) via `talagrand_convex_lipschitz_bernoulli01_median`. |
| `Detection.lean` | Exact even/odd planted Rayleigh quotients (**Claim 1.5**, **Claim 4.4**, **Claim 4.5**), unconditional resolution of **Conjecture 1.2** (`bandeira_conjecture_proved`), and **Theorem 1.11** (`thm_tensor_pca_application`) for all `r ≥ 3`. |
| `GeneralPrior.lean` | Elementary symmetric polynomial recurrence and even-`r` general-prior detection (**Theorem 1.12**, `thm_general_prior_even`). |
| `GeneralPriorOdd.lean` | Odd-`r` general-prior planted Rayleigh bound and detection (**Theorem 1.12**, `thm_general_prior_odd`). |
| `VotingMatrix.lean` | PSD voting matrix `votingMatrix`, trace, exact Lagrange identity, sign rounding, **Lemma 4.6** components, and `recoverEven`/`recoverOdd`. |
| `Recovery.lean` | **Theorem 1.14** (`thm_recovery_even`, `thm_recovery_odd`, `thm_recovery`) for all `r ≥ 3`, plus non-vacuity witnesses (`headline_nonvacuity_even`, `headline_nonvacuity_odd`). |

## Formalization Notes

During formalization of `arXiv:2510.03061v1`, five local discrepancies in the source TeX were identified, formally verified in Lean 4, and cleanly repaired so that all headline results hold under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Odd-`r` symmetric-difference cardinality typo (`Definition 2.2`, `main.tex:489`, `assignmentscheme.tex:13`)**: The source writes `|I Δ J| = 2r - 1` for equal-sized subsets `I, J ∈ \binom{[n]}{ℓ}`. Since `|I Δ J| = 2|I \ J|` is always even (`even_card_symmDiff_of_card_eq` in `Defs.lean`), the intended condition—consistent with Figure 1(b) (`shape_odd1.png`) and the quadratic form expansion at `main.tex:990`—is `|I Δ J| = 2r - 2`, which we use in `kikuchiMatrixOdd`.
2. **Odd-`r` planted quadratic form exponent and cross term (`Claim 4.5`, `main.tex:986, 992`)**: The appendix proof at `main.tex:990-992` estimates the planted quadratic form as `Θ_r(λ^2 n^{r+1} ℓ^r)`. Exact counting of odd-`r` step configurations (`sum_card_kikuchiOddStepSet` and `planted_kikuchiOdd_rayleigh` in `Detection.lean`) gives `\binom{ℓ}{h}\binom{ℓ-h}{h}\binom{n-ℓ}{h}\binom{n-ℓ-h}{h}(n-ℓ-2h) = Θ_r(n^r ℓ^{r-1})`. Combined with the sharp noise bound `O_r((nℓ)^{r/2})` (`thm_main_odd`), this yields the paper's exact detection threshold `λ ≥ C_r n^{-r/4} ℓ^{1/2 - r/4}`. Moreover, `M_ℓ(G + λ v^{⊗ r})` for odd `r` contains an additional linear-in-`G` cross term `λ M_cross(v, G)` not expanded in `main.tex:984-994`; we explicitly bound this cross term in `OddCross.lean` (`odd_cross_term_spectral_bound`) and incorporate it into `thm_tensor_pca_application_odd`, `thm_general_prior_odd`, and `thm_recovery_odd`.
3. **High-trace lower bound hypotheses and phrasing (`Lemma 1.15` / `Lemma 2.10` / `Lemma 4.1`, `main.tex:423-428, 825-871`)**: The statement of Lemma 1.15 omits the necessary condition `q ≥ ⌊2ℓ / r⌋`—for `q = 1` and `ℓ ≫ r`, a closed walk of length `2` cannot refresh all `2ℓ` boundary vertices (`high_trace_lower_bound_q_one_counterexample` in `HighTraceLower.lean`). In addition, `main.tex:427` attaches *"with probability at least `1 - o_n(1)`"* to the deterministic expectation `E Tr[M_ℓ^{2q}]`, and `main.tex:859` omits the `1/m!` factor when dividing by `m!`. We prove the repaired statement `lem_high_trace_lower_bound` deterministically for all `q ≥ 2ℓ / r` (for both Rademacher and standard Gaussian tensors).
4. **Variance and lower-difference bound (`Proposition 4.9`, `main.tex:1030-1053`)**: The proof step at `main.tex:1051` asserts that `∑_S (D_S^- f(G))^2 ≤ O(1)` uniformly over `G`, leading to `Var[‖M_ℓ(G)‖_sp] ≤ O(1)`. At the all-ones tensor `G = 1` with `n = 2ℓ`, however, the uniform top eigenvector `v_max` satisfies `∑_S (v_max^⊤ E_S v_max)^2 = (\binom{n-ℓ}{r/2}\binom{ℓ}{r/2})^2 / \binom{n}{r} = Ω_r(ℓ^r)`, which diverges as `ℓ → ∞` (`prop_variance_bound_proof_counterexample` in `VarianceBound.lean`). We establish the sharp uniform Euclidean Lipschitz bound `L = √(\binom{r}{r/2}) \binom{ℓ}{r/2}` (`kikuchiEven_spectralNorm_lipschitz`) and repaired variance bound `Var[‖M_ℓ(G)‖_sp] ≤ 2 \binom{r}{r/2} \binom{ℓ}{r/2}^2 = O_r(ℓ^r)` (`prop_variance_bound_repaired`), which remains strong enough to prove the full matching Rademacher lower bound `corollary_rademacher_lower_bound` in `LowerBound.lean` via our self-contained hypercube Talagrand convex-distance concentration inequality (`talagrand_convex_lipschitz_bernoulli01_median` in `TalagrandHypercube.lean`).
5. **Minor bookkeeping typos**: `Proposition 3.19` (`assignmentscheme.tex:481`) reverses `B_global ≥ B_local` (repaired in `EvenTrace.lean` and `OddTrace.lean`); `Definitions 1.3` and `2.1` (`main.tex:220, 475`) write matrix dimension `n^{\binom{n}{ℓ}}` instead of `\binom{n}{ℓ}`; `Theorem 1.14` (`main.tex:412`) omits the standing upper bound `ℓ ≤ n^{δ_0}` and large-`n` condition; and `Lemma 4.6` (`main.tex:1007`) writes `\binom{n}{ℓ/2}` where `\binom{ℓ}{r/2}` is intended.

### Explicit Regime, Moment, and Abstraction Hypotheses

Several implicit or standing hypotheses in the paper are made explicit in the Lean statements:

- **Level lower bound `2 * r ≤ ℓ` in `thm_tensor_pca_application` and `thm_recovery`**: For **Theorem 1.11** (`thm_tensor_pca_application`, `thm_tensor_pca_application_odd`) and **Theorem 1.14** (`thm_recovery`, `thm_recovery_odd`), the formalization explicitly requires `2 * r ≤ ℓ` (alongside `ℓ ≤ n^δ`, and `ℓ ≤ min(n^{δ_0}, n * ε^2)` for sufficiently large `n` in `thm_recovery`) so that the odd-`r` binomial degree lower bound holds cleanly (`r ≤ ℓ` suffices for even `r` in `even_degree_lower_bound`).
- **Moment integrability in `thm_general_prior_odd` (`Theorem 1.12`)**: While `thm_general_prior_even` (even `r ≥ 4`) requires only `E[x^2] = 1`, the odd-`r` general-prior detection theorem `thm_general_prior_odd` (`r ≥ 3`) adds the explicit `(25 * r)`-th absolute moment integrability hypothesis `Integrable (fun x => |x| ^ (25 * r)) π` to control the linear-in-`G` cross term `kikuchiCrossOdd`.
- **Level regime in `corollary_rademacher_lower_bound` (`Lemma 1.17` / `Corollary 4.3`)**: The matching Rademacher spectral norm lower bound is formalized under the explicit regime `r ≤ ℓ ≤ k_r * n` (for an explicit `r`-dependent constant `k_r > 0`, with `16 ≤ ℓ` for the expectation lower bound).
- **Convexity hypothesis in `Theorem 4.8` (`talagrand_convex_lipschitz_bernoulli01_median`)**: The self-contained `Mathlib`-only proof of Talagrand's convex-distance concentration explicitly states the convexity (`ConvexOn`) and product Bernoulli(`1/2`) hypotheses.
- **Algorithmic runtime abstraction**: In **Theorem 1.11** (`thm_tensor_pca_application`), **Theorem 1.12** (`thm_general_prior_even`, `thm_general_prior_odd`), and **Theorem 1.14** (`thm_recovery`), the `n^{O(ℓ)}` runtime bound is abstracted: the Lean theorems formalize the explicit spectral/voting decision and recovery maps and prove their statistical guarantees, without modeling machine-level computational complexity.

## Theorem & Definition Mapping

| Paper Item | Source Location | Lean Declaration | Module | Status | Notes |
|---|---|---|---|---|---|
| Even-`r` Kikuchi Matrix `M_ℓ(T)` (Defs. 1.3, 2.1) | `main.tex:218-224, 473-482` | `kikuchiMatrixEven` | `Defs.lean` | Exact | Real Hermitian matrix on `SubsetIdx n ℓ` |
| Odd-`r` Kikuchi Matrix `M_ℓ(T)` (Def. 2.2) | `main.tex:486-496` | `kikuchiMatrixOdd` | `Defs.lean` | Repaired (Note 1) | Uses `\|I Δ J\| = 2r - 2` |
| Conjecture 1.2 (Bandeira) | `main.tex:179-184` | `BandeiraConjecture`, `bandeira_conjecture_proved` | `Defs.lean`, `Detection.lean` | Proved | Unconditional for all even `r ≥ 4` |
| Claim 1.5 (Detection Threshold Reduction) | `main.tex:233-236` | `kikuchiDetectionThreshold`, `planted_kikuchiEven_rayleigh`, `even_degree_lower_bound` | `Defs.lean`, `Detection.lean` | Proved | Exact Rayleigh quotient + degree bound |
| Theorem 1.8 (Even-`r` Spectral Norm) | `main.tex:361-366` | `thm_main_even` | `EvenTrace.lean` | Proved | `δ = 1/4`, explicit `C_r` |
| Theorem 1.9 (Odd-`r` Spectral Norm) | `main.tex:370-373` | `thm_main_odd` | `OddTraceMain.lean` | Proved (Note 1) | `δ = 1/6`, explicit `C_r` |
| Remark (Exponential Tail) | `main.tex:375-377` | `thm_main_even_exp_tail`, `thm_main_odd_exp_tail` | `EvenTrace.lean`, `OddTraceMain.lean` | Proved | Error `≤ exp(-n^{1/8})` / `exp(-n^{1/16})` |
| Theorem 1.11 (Smooth Tradeoff for Tensor PCA) | `main.tex:385-396, 954-994` | `thm_tensor_pca_application_even`, `thm_tensor_pca_application_odd`, `thm_tensor_pca_application` | `Detection.lean` | Proved (Note 2) | All `r ≥ 3`, `2r ≤ ℓ ≤ n^δ`, incl. odd cross term; runtime abstracted |
| Theorem 1.12 (Extension to General Prior) | `main.tex:403-404` | `thm_general_prior_even`, `thm_general_prior_odd` | `GeneralPrior.lean`, `GeneralPriorOdd.lean` | Proved | Exact truncation + `elemSymPoly`; odd `r` adds `Integrable (\|x\|^(25r))` |
| Theorem 1.14 (Application for Recovery) | `main.tex:412-418, 1002-1011` | `thm_recovery_even`, `thm_recovery_odd`, `thm_recovery` | `Recovery.lean` | Proved (Note 5) | `2r ≤ ℓ ≤ min(n^{δ_0}, nε^2)`, large `n`; runtime abstracted |
| Lemma 1.15 / Lemma 2.10 / Lemma 4.1 (High-Trace Lower Bound) | `main.tex:423-428, 825-871` | `lem_high_trace_lower_bound`, `high_trace_lower_bound_q_one_counterexample` | `HighTraceLower.lean` | Repaired (Note 3) | Proved for all `q ≥ 2ℓ / r` (Rademacher & Gaussian) |
| Lemma 1.17 / Corollary 4.3 (Matching Lower Bound) | `main.tex:439-443, 873-881` | `corollary_rademacher_lower_bound` | `LowerBound.lean` | Proved (Note 4) | High-probability + expectation lower bounds for `r ≤ ℓ ≤ k_r n` |
| Claim 2.7 / Propositions 2.8–2.9 (Folklore & Log-`ℓ` Bound) | `main.tex:666-698` | `even_folklore_trace_bound`, `claim_naive_bound_log` | `EvenWalks.lean` | Proved | Explicit encoding bound + logarithmic regime |
| Lemma 3.22 (Even Step Bound) | `assignmentscheme.tex:506-560` | `sharpEvenWeight_sum_le` | `EvenTrace.lean` | Proved | Explicit constant `2^{r/2} + r/2 + 2` |
| Lemma 3.23 (Odd Step Bound) | `assignmentscheme.tex:565-594` | `sharpOddWeight_sum_le` | `OddTraceEnc.lean` | Proved | Explicit constant `2^r + 4 · 2^{(r-1)/2} + r + 4` |
| Fact (Multinomial Lower Bound) | `main.tex:851-857` | `fact_multinomial_choose_lower` | `HighTraceLower.lean` | Proved | Used in Lemma 1.15 / Lemma 4.1 |
| Claim 4.4 / Claim 4.5 (Even/Odd Detection) | `main.tex:958-994` | `planted_kikuchiEven_rayleigh`, `planted_kikuchiOdd_rayleigh`, `even_degree_lower_bound`, `odd_degree_lower_bound` | `Detection.lean` | Proved (Note 2) | Exact planted Rayleigh quotients |
| Lemma 4.6 (PSD Voting-Matrix Recovery) | `main.tex:1002-1011` | `johnson_one_step_dirichlet_le`, `psd_voting_topEigenvector_corr`, `votingMatrix_planted_quad`, `signRound_corr_ge` | `VotingSpectral.lean`, `VotingMatrix.lean` | Repaired (Note 5) | Self-contained Johnson coupling + sign rounding |
| Theorem 4.8 (Talagrand Concentration) | `main.tex:1025-1029` | `talagrand_hypercube_exp_moment`, `talagrand_convex_lipschitz_bernoulli01_median` | `TalagrandHypercube.lean` | Proved | Explicit `ConvexOn` + product Bernoulli(`1/2`) hypotheses |
| Fact (Efron–Stein Lower Difference) | `main.tex:1017-1024` | `fact_efron_stein_lower_diff` | `VarianceBound.lean` | Proved | Derived from `TauCeti.Probability.efronStein` |
| Proposition 4.9 (Variance Bound) | `main.tex:1030-1053` | `prop_variance_bound_repaired`, `prop_variance_bound_proof_counterexample` | `VarianceBound.lean` | Repaired (Note 4) | Sharp `O_r(ℓ^r)` bound + `G = 1` counterexample |
| Non-Vacuity Witnesses | — | `headline_nonvacuity_even`, `headline_nonvacuity_odd` | `Recovery.lean` | Proved | Concrete `r = 4` and `r = 3` witnesses |
