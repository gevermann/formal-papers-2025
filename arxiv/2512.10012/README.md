# Fuk–Nagaev Inequality in Smooth Banach Spaces (`arXiv:2512.10012`)

Lean 4 formalization of Mattes Mollenhauer and Christian Fiedler (2025), *"Fuk–Nagaev inequality in smooth Banach spaces: Optimum bounds for distributions of heavy-tailed martingales"* (`arXiv:2512.10012`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Fuk-Nagaev inequality in smooth Banach spaces: Optimum bounds for distributions of heavy-tailed martingales*
- **Author(s)**: Mattes Mollenhauer, Christian Fiedler
- **Copyright**: Copyright © 2025 Mattes Mollenhauer, Christian Fiedler (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.10012 (`arXiv:2512.10012`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

The notes below record minor discrepancies identified while formalizing Mattes Mollenhauer and Christian Fiedler (2025), *"Fuk–Nagaev inequality in smooth Banach spaces: Optimum bounds for distributions of heavy-tailed martingales"* (`arXiv:2512.10012`, `main.tex`). Each item is backed by a compiling Lean 4 counterexample on canonical carriers and a proved sharp resolution in [`Papers/arxiv_2512_10012/Errata.lean`](Papers/arxiv_2512_10012/Errata.lean) and [`PaperLib/Analysis/NormedSpace/TwoSmooth.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Analysis/NormedSpace/TwoSmooth.lean).

---

### 1. Bochner–Lebesgue $L^p$ $(2, D)$-Smoothness Constant

- **Source location**: `arXiv:2512.10012`, Section 2, Definition 2.1 discussion (`main.tex`, lines 229–235).
- **Statement in source**: The paper states that for a $(2, D)$-smooth Banach space $\mathcal{Y}$ and $p \ge 2$, $L^p(\Omega, \mathcal{F}, \mu; \mathcal{Y})$ is $(2, D\sqrt{p - 1})$-smooth, and in particular $L^p(\Omega, \mathcal{F}, \mu; \mathbb{R})$ is $(2, \sqrt{p - 1})$-smooth under Definition 2.1 ($\|x + y\|^2 + \|x - y\|^2 \le 2\|x\|^2 + 2 D \|y\|^2$).
- **Note**: In Definition 2.1, the constant $D$ enters linearly (not squared) in front of $\|y\|^2$, whereas Pinelis (1994, Proposition 2.1) and Pisier (1975) define $(2, D)$-smoothness with $2 D^2 \|y\|^2$. Under Definition 2.1 as written, the optimal smoothness constant for $L^p(\Omega, \mathcal{F}, \mu; \mathbb{R})$ ($2 \le p < \infty$) is $D = p - 1$ rather than $\sqrt{p - 1}$. At $p = 4$ on the two-point uniform probability space `Fin 2`, $\sqrt{4 - 1} = \sqrt{3} \approx 1.732$, whereas evaluating Definition 2.1 at $x = (1, 1)$ and $y = (\varepsilon, -\varepsilon)$ yields
  $$\lim_{\varepsilon \to 0} \frac{\|x + y\|_4^2 + \|x - y\|_4^2 - 2\|x\|_4^2}{2\|y\|_4^2} = p - 1 = 3 > \sqrt{3}.$$
- **Formal verification**:
  - Counterexample on `MeasureTheory.Lp ℝ 4 (ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2)))`: `Papers.arxiv_2512_10012.lp_four_not_twoSmooth_sqrt_three` in [`Papers/arxiv_2512_10012/Errata.lean`](Papers/arxiv_2512_10012/Errata.lean).
  - Sharp repaired smoothness theorem ($D = p - 1$, specialized at $p = 4$): `Papers.arxiv_2512_10012.lp_isTwoSmooth_of_two_le` in [`Papers/arxiv_2512_10012/AppendixResults.lean`](Papers/arxiv_2512_10012/AppendixResults.lean) and `Papers.arxiv_2512_10012.lp_four_twoSmooth_three` in [`Papers/arxiv_2512_10012/Errata.lean`](Papers/arxiv_2512_10012/Errata.lean).

---

### 2. Uncentered Truncation Does Not Preserve the Martingale Difference Property

- **Source location**: `arXiv:2512.10012`, Section 4.1 (`main.tex`, lines 739–748).
- **Statement in source**: Given martingale differences $\xi_i$ ($\mathbb{E}_{i-1}[\xi_i] = 0$) and threshold $L > 0$, the proof defines $\tilde{\xi}_i := \mathbf{1}_{\|\xi_i\| \le L} \xi_i$ and states *"The corresponding truncated martingale is given by $\tilde{M}_n = \tilde{\xi}_1 + \dots + \tilde{\xi}_n$"*, applying Pinelis's martingale MGF bound to $\tilde{M}_n$.
- **Note**: For an asymmetric mean-zero random variable $\xi$, the uncentered truncation $\mathbf{1}_{\|\xi\| \le L}\xi$ (and likewise the radial clamping $\min(1, L/\|\xi\|)\xi$) need not have conditional expectation zero, so $\tilde{M}_n = \sum_{i=1}^n \tilde{\xi}_i$ is not in general a martingale. Rather than re-centering (which would inflate the radius $L$ and moment constants), our formalization handles the uncentered radial clamping `clampedTrunc L (ξ_i)` directly via a predictable-drift Pinelis supermartingale (`pinelisDriftSupermartingale` in [`Papers/arxiv_2512_10012/PinelisMGF.lean`](Papers/arxiv_2512_10012/PinelisMGF.lean)), where the cumulative conditional drift $\sum \|\mathbb{E}_{i-1}[\tilde{\xi}_i]\| \le \frac{1}{2q L^{q-1}}$ combines with the $L^1$ approximation error $\frac{1}{4q} L$ to preserve the exact paper term $\frac{1}{2q} (2/u)^{1/q}$ with zero loss.
- **Formal verification**:
  - Counterexample on a two-point probability space (`Ω = Bool` with weights $3/4$ and $1/4$, $\xi(\text{true}) = 1$, $\xi(\text{false}) = -3$, $L = 1$): `Papers.arxiv_2512_10012.exists_centered_rv_trunc_integral_ne_zero` in [`Papers/arxiv_2512_10012/Errata.lean`](Papers/arxiv_2512_10012/Errata.lean) proves $\mathbb{E}[\xi] = 0$ while $\mathbb{E}[\mathbf{1}_{|\xi| \le 1}\xi] = 3/4 \ne 0$ and $\mathbb{E}[\operatorname{trunc}_1(\xi)] = 1/2 \ne 0$.

---

### 3. Smoothness Constant in $c_{q,D}$ for $2 < q \le 3$ and $D > 1$

- **Source location**: `arXiv:2512.10012`, Section 2, Theorem 2.2, Eq. (2.3) (`main.tex`, lines 272–277) and Section 4.4 (`main.tex`, lines 1173 and 1415–1416).
- **Statement in source**: Line 1173 defines $\alpha_{q,D} := D^2 \min\{1/q, 1/5\} + 1$, and lines 1415–1416 substitute it into $c_{q,D} := \frac{1}{2q} + \alpha_{q,D} + \mathbbm{1}_{q > 3}\frac{D^2 q}{3}$ while omitting the $D^2$ factor in front of $\min\{1/q, 1/5\}$, writing $c_{q,D} = \frac{1}{2q} + \min\{1/q, 1/5\} + 1 + \mathbbm{1}_{q > 3}\frac{D^2 q}{3}$.
- **Note**: Under Definition 2.1 (linear $D$), Pinelis's one-step hyperbolic cosine inequality actually holds with a **linear** factor $D$ (`cosh_norm_add_le_linear` in [`Papers/arxiv_2512_10012/PinelisInequality.lean`](Papers/arxiv_2512_10012/PinelisInequality.lean)), yielding the tighter Gaussian term $\sqrt{D}\sigma\sqrt{2\log(2/u)} \le D\sigma\sqrt{2\log(2/u)}$ and linear-in-$D$ polynomial constant
  $$c^{\mathrm{lin}}_{q,D} := \frac{1}{2q} + D \min\{1/q, 1/5\} + 1 + \mathbbm{1}_{q > 3}\frac{D q}{3}$$
  (`fnLinConst` in [`Papers/arxiv_2512_10012/ChernoffOptimization.lean`](Papers/arxiv_2512_10012/ChernoffOptimization.lean)). Because $c^{\mathrm{lin}}_{q,D} \le c_{q,D}$ for all $q > 3, D \ge 1$ (`fnLinConst_le_fnConst_of_three_lt`) and $c^{\mathrm{lin}}_{q,1} = c_{q,1}$ for all $q > 2$ (`fnLinConst_one`), the formalization recovers **verbatim `fnConst q D`** for all $q > 3$ in any $(2, D)$-smooth Banach space (`fukNagaev_confidence_bound_of_three_lt`, `fukNagaev_tail_bound_of_three_lt`, and all application counterparts) and for all $q > 2$ in any real Hilbert space (`fukNagaev_hilbert_confidence_bound`, `fukNagaev_hilbert_tail_bound`), while giving the sharp linear-in-$D$ bound with `fnLinConst q D` across all $q > 2, D \ge 1$.
- **Formal verification**:
  - `Papers.arxiv_2512_10012.fnConst_lt_fnSmoothConst_of_one_lt`, `Papers.arxiv_2512_10012.fnAlphaConst_add_ne_fnConst_of_one_lt`, and `Papers.arxiv_2512_10012.fnConst_fnLinConst_fnSmoothConst_five_div_two_three` in [`Papers/arxiv_2512_10012/Errata.lean`](Papers/arxiv_2512_10012/Errata.lean) verify that substituting $\alpha_{q,D}$ strictly exceeds $c_{q,D}$ for all $q > 0, D > 1$, with concrete witness `fnConst (5 / 2) 3 = 7 / 5 < 9 / 5 = fnLinConst (5 / 2) 3 < 3 = fnSmoothConst (5 / 2) 3`.

---

### 4. Symmetrization Moment Bound in Normed Spaces for $2\alpha < 1$

- **Source location**: `arXiv:2512.10012`, Section 3.1 (`main.tex`, lines 649–663).
- **Statement in source**: The paper states $\mathbb{E}[d_i(Z_i, \hat{Z}_i)^p] \le 2^p \mathbb{E}[\|Z_i\|_i^p]$ for every $p \ge 1$ and applies it to simplify $\sigma^2$ (exponent $2\alpha$) and $C_q^q$ (exponent $\alpha q$) for an $\alpha$-Hölder map with $\alpha \in (0, 1]$.
- **Note**: When $\alpha \in (0, 1/2)$, the variance exponent $p = 2\alpha$ lies in $(0, 1)$, where $(x + y)^p \le x^p + y^p$ yields $\mathbb{E}[d_i(Z_i, \hat{Z}_i)^p] \le 2 \mathbb{E}[\|Z_i\|_i^p]$ rather than $2^p \mathbb{E}[\|Z_i\|_i^p]$ (since $2^p < 2$). Our formalization provides `mcdiarmid_holder_normed_confidence_bound` with factor $\max(2, 2^{\alpha p})$ for all $\alpha \in (0, 1]$, and recovers the verbatim powers $2^{2\alpha}$ and $2^{\alpha q}$ whenever $2\alpha \ge 1$ (`mcdiarmid_holder_normed_confidence_bound_of_half_le` and `mcdiarmid_holder_normed_confidence_bound_of_three_lt`).
- **Formal verification**:
  - Counterexample at $p = 1/2$ on `(Bool, P)` with $P\{\text{true}\} = 1/4, P\{\text{false}\} = 3/4, Z = \mathbf{1}_{\text{true}}$: `Papers.arxiv_2512_10012.exists_rv_dist_rpow_gt_two_pow_mul_norm_rpow_half` in [`Papers/arxiv_2512_10012/Errata.lean`](Papers/arxiv_2512_10012/Errata.lean) proves $2^{1/2} \mathbb{E}[\|Z\|^{1/2}] = \sqrt{2}/4 < 3/8 = \mathbb{E}[d(Z, \hat{Z})^{1/2}]$.

## Scope & Overview

This formalization covers all definitions, lemmas, propositions, theorems, corollaries, remarks, and applications in Sections 1–4 and Appendices A–B of `arXiv:2512.10012`:

1. **Definitions, Quantiles & Appendices A–B (`AppendixResults.lean`, `Definitions.lean`)**:
   - Definition 2.1 of $(2, D)$-smooth Banach spaces (`IsTwoSmooth` wrapping `NormedSpace.IsTwoSmoothWith`, Hilbert-space `hilbert_isTwoSmooth`, and $L^p$ `lp_isTwoSmooth_of_two_le`), Definition 4.3 (`inverseLegendreTransform`), and quantile functionals $Q_X, Q_X^1, Q_X^\infty$ (`quantileFun`, `integratedQuantileFun`, `entropicQuantileFun`).
   - Appendix A Lemmas A.1–A.5 & Remark A.6 (`submartingale_quantile_max_le_integratedQuantile`, `integratedQuantile_eq_variational`, `quantile_le_integratedQuantile`, `integratedQuantile_le_entropicQuantile`, `quantile_mono_ae`, `integratedQuantile_mono_ae`, `entropicQuantile_mono_ae`, `integratedQuantile_add_le`, `entropicQuantile_add_le`, `measureReal_gt_entropicQuantile_le`) and Appendix B Lemmas B.1–B.2 (`log_le_div_exp_mul_rpow`, `sInf_bercu_eq`).
   - Running maximum $M_n^* = \max_{1 \le i \le n} \|M_i\|$ (`martingaleRunningMax`), radial clamping `clampedTrunc`, hard truncation `hardTrunc`, and polynomial tail bound `norm_sub_clampedTrunc_le_rpow_div`.
2. **Pinelis Exponential Supermartingale & MGF Bound (`PinelisInequality.lean`, `PinelisMGF.lean`)**:
   - Sharp linear-`D` hyperbolic-cosine increment inequality (`cosh_norm_add_le_linear`) and its `D^2` corollary (`cosh_norm_add_le`).
   - Predictable-drift linear-`D` Pinelis supermartingale (`pinelisDriftSupermartingale`, `supermartingale_pinelisDriftSupermartingale`, `integral_exp_norm_le_two_mul_exp_of_sum_drift_le`) alongside the centered `D^2` Pinelis supermartingale (`pinelisSupermartingale`, `supermartingale_pinelisSupermartingale`).
3. **Rio's Truncated Moment Interpolation & Cumulant Bounds (`CumulantBounds.lean`, `ChernoffOptimization.lean`)**:
   - Young/Hölder interpolation for $2 \le k \le q$ (`sum_condExp_norm_rpow_le_of_le_q`) and tail domination for $q \le k$ (`sum_condExp_norm_rpow_le_of_ge_q`).
   - Termwise Taylor series cumulant bounds (`log_half_integral_exp_norm_le_cgf`, `log_half_integral_exp_norm_le_cgf_drift`) and inverse-Legendre Chernoff optimization (`quantile_bound_of_cgf_bound`, `quantile_bound_of_cgf_bound_linear`).
4. **Main Bounds (`MainTheorems.lean`)**:
   - Core quantile assembly (`fukNagaev_core_quantile_bound`), Theorem 2.2 confidence bounds (`fukNagaev_confidence_bound_sqrt_D`, `fukNagaev_confidence_bound`, exact `fukNagaev_confidence_bound_of_three_lt`, and Hilbert `fukNagaev_hilbert_confidence_bound`), and Corollary 2.3 tail bounds (`fukNagaev_tail_bound`, exact `fukNagaev_tail_bound_of_three_lt`, and Hilbert `fukNagaev_hilbert_tail_bound`).
5. **Applications & Non-Vacuity Witness (`ConditionalMoments.lean`, `Applications.lean`)**:
   - Section 2.2 independent sample-mean bounds (`fukNagaev_iid_sampleMean_confidence_bound`, `_of_three_lt`, `_hilbert_confidence_bound`).
   - Doob martingale decomposition (`doobMartingale`, `martingale_doobMartingale`), conditional slice moment bounds (`condExp_norm_doobMartingale_sub_rpow_le`), Section 3 heavy-tailed McDiarmid inequalities (`mcdiarmid_heavy_tailed_confidence_bound`, `_of_three_lt`, `_hilbert_confidence_bound`), and Section 3.1 Hölder and normed-space specializations (`mcdiarmid_holder_confidence_bound*`, `mcdiarmid_holder_normed_confidence_bound*`).
   - Non-degenerate joint witness on $L^4$ over the two-point uniform probability space `Fin 2` (`exists_nontrivial_fukNagaev_banach_witness`).

## Repository Structure

| Source Section / Result (`arXiv:2512.10012`) | Formalization Module | Key Declarations |
|---|---|---|
| Def. 2.1, Def. 4.3, App. A (Lem. A.1–A.5, Rem. A.6), App. B (Lem. B.1–B.2) | `Papers/arxiv_2512_10012/AppendixResults.lean` | `IsTwoSmooth`, `inverseLegendreTransform`, `quantileFun`, `integratedQuantileFun`, `entropicQuantileFun`, `submartingale_quantile_max_le_integratedQuantile`, `integratedQuantile_eq_variational`, `log_le_div_exp_mul_rpow`, `sInf_bercu_eq` |
| Sec. 2 & Sec. 4.1 (Constant, running max, truncations) | `Papers/arxiv_2512_10012/Definitions.lean` | `fnConst`, `martingaleRunningMax`, `clampedTrunc`, `hardTrunc`, `norm_sub_clampedTrunc_le_rpow_div` |
| Sec. 4.3 (Pinelis's $\cosh$ increment inequality) | `Papers/arxiv_2512_10012/PinelisInequality.lean` | `sinhDivNorm`, `cosh_norm_add_le_linear`, `cosh_norm_add_le` |
| Sec. 4.3, Lem. 4.1 & Eqs. (4.4)–(4.5) | `Papers/arxiv_2512_10012/PinelisMGF.lean` | `pinelisDriftSupermartingale`, `supermartingale_pinelisDriftSupermartingale`, `integral_exp_norm_le_two_mul_exp_of_sum_drift_le`, `pinelisSupermartingale`, `supermartingale_pinelisSupermartingale` |
| Sec. 4.3, Lem. 4.2 & Eq. (4.7) | `Papers/arxiv_2512_10012/CumulantBounds.lean` | `sum_condExp_norm_rpow_le_of_le_q`, `sum_condExp_norm_rpow_le_of_ge_q`, `log_half_integral_exp_norm_le_cgf`, `log_half_integral_exp_norm_le_cgf_drift` |
| Sec. 4.4 (Chernoff optimization) | `Papers/arxiv_2512_10012/ChernoffOptimization.lean` | `fnLinConst`, `fnSmoothConst`, `invLegendre_cgf_le_of_le_three`, `invLegendre_cgf_le_of_three_lt`, `quantile_bound_of_cgf_bound`, `quantile_bound_of_cgf_bound_linear` |
| Sec. 2, Thm. 2.2 & Cor. 2.3 | `Papers/arxiv_2512_10012/MainTheorems.lean` | `fukNagaev_core_quantile_bound`, `fukNagaev_confidence_bound_sqrt_D`, `fukNagaev_confidence_bound`, `fukNagaev_confidence_bound_of_three_lt`, `fukNagaev_hilbert_confidence_bound`, `fukNagaev_tail_bound`, `fukNagaev_tail_bound_of_three_lt`, `fukNagaev_hilbert_tail_bound` |
| Sec. 3 & 3.1 (Doob martingale & conditional moments) | `Papers/arxiv_2512_10012/ConditionalMoments.lean` | `doobMartingale`, `martingale_doobMartingale`, `condExp_norm_doobMartingale_sub_rpow_le`, `integral_norm_condSliceFun_sub_le_holder`, `integrable_norm_comp_rpow_of_holder` |
| Sec. 2.2, Cor. 3.1 & Sec. 3.1 | `Papers/arxiv_2512_10012/Applications.lean` | `condSliceSupMoment`, `fukNagaev_iid_sampleMean_confidence_bound*`, `mcdiarmid_heavy_tailed_confidence_bound*`, `mcdiarmid_holder_confidence_bound*`, `mcdiarmid_holder_normed_confidence_bound*`, `exists_nontrivial_fukNagaev_banach_witness` |
| Formalization notes witnesses | `Papers/arxiv_2512_10012/Errata.lean` | `lp_four_not_twoSmooth_sqrt_three`, `lp_four_twoSmooth_three`, `exists_centered_rv_trunc_integral_ne_zero`, `fnConst_lt_fnSmoothConst_of_one_lt`, `fnAlphaConst_add_ne_fnConst_of_one_lt`, `fnConst_fnLinConst_fnSmoothConst_five_div_two_three`, `exists_rv_dist_rpow_gt_two_pow_mul_norm_rpow_half` |
