# Metric Poissonian Pair Correlation and Additive Energy (`arXiv:2506.15274v2`)

Lean 4 formalization of Tanmoy Bera and E. Malavika, *Metric Poissonian pair correlation and
additive energy* (`arXiv:2506.15274v2`), formalized from `MPPC_and_additive_energy.tex`.

## Formalization Notes

All references below are to the compiled LaTeX source
`MPPC_and_additive_energy.tex` (`arXiv:2506.15274v2`).

### 1. Missing Normalization / Lower Bound on $\|f\|_2$ in Theorem 3.1

- **Source location**: Section 3, Theorem 3.1 (`MPPC_and_additive_energy.tex`, lines 262–270;
  proof lines 271–304).
- **Statement in the source**: Let $f : \mathbb{N} \to \mathbb{R}_{\ge 0}$ be finitely supported
  with $\log \|f\|_1 \ge 4$, let $K \ge (\log \|f\|_1)^4$, and assume
  $\sum_{ab = cd} f(a) f(b) f(c) f(d) \le K \|f\|_2^4$. Then
  $$S_f(1/2) \ll (\log \|f\|_1)^{\beta - 1} \exp\Big(\frac{5}{2} (\log K)^{1/2} (\log \log \|f\|_1)^{1/2}\Big) \|f\|_2^2.$$
- **Note**: Every hypothesis of Theorem 3.1 is satisfied when $\|f\|_1$ is held fixed (say
  $\|f\|_1 = e^4$) while $\|f\|_2^2$ shrinks toward $0$, because the condition $\log \|f\|_1 \ge 4$
  breaks scale invariance. In the proof (lines 272–273), passing from $S_f(1/2)$ to $S_f(\sigma)$
  with $\sigma = 1/2 + 1/\log \|f\|_1$ via Hölder's inequality requires bounding
  $(\|f\|_1 / \|f\|_2)^{4(\sigma - 1/2)}$ in terms of $\|f\|_1^{\sigma - 1/2}$ (as in Bloom–Walker,
  *GCD sums and sum-product estimates*, Israel J. Math. 235 (2019), Theorem 2, where $1 \le \|f\|_2$
  is normalized). When $\|f\|_2^2 \to 0$ with $\|f\|_1 = e^4$, $\|f\|_1 / \|f\|_2 \to \infty$ while
  $\log \|f\|_1 = 4$ remains constant, and the implied constant in the printed inequality cannot
  exist independently of $f$ and $K$.
- **Lean counterexample**: In [`GCDSums.lean`](Papers/arxiv_2506_15274/GCDSums.lean), define the flat supported sequence
  (`unnormCounterexample m n`)
  $$f_m(n) := \frac{e^4}{m} \mathbf{1}_{[1, m]}(n)$$
  and $K_m := \max(256, 2(1 + \log m))$. For every $m \ge 1$:
  - $f_m(0) = 0$, $f_m \ge 0$, and $f_m$ has finite support;
  - $\|f_m\|_1 = e^4$, so $\log \|f_m\|_1 = 4 \ge 4$ and $K_m \ge 256 = (\log \|f_m\|_1)^4$;
  - $\|f_m\|_2^2 = e^8 / m$ and $\sum_{ab = cd} f_m(a) f_m(b) f_m(c) f_m(d) \le 2(1 + \log m)\|f_m\|_2^4 \le K_m \|f_m\|_2^4$
    (via `card_mul_eq_mul_Icc_le` in [`BloomWalkerEnergy.lean`](Papers/arxiv_2506_15274/BloomWalkerEnergy.lean));
  - yet $S_{f_m}(1/2) \ge \frac{1}{12} \log(m/4) \|f_m\|_2^2$ (via `sum_gcd_div_sqrt_Icc_ge`), while
    the printed right-hand side grows only as
    $\exp\big(\frac{5}{2} \sqrt{\log K_m \cdot \log 4}\big) \|f_m\|_2^2 = (\log m)^{o(1)} \|f_m\|_2^2$.

  Two compiled theorems verify this formally:
  - `Papers.arxiv_2506_15274.unnormCounterexample_ratio_tendsto_atTop`: the ratio of
    $S_{f_m}(1/2)$ to $\|f_m\|_2^2 \exp(\frac{5}{2}\sqrt{\log K_m}\sqrt{\log 4})$ tends to $+\infty$
    as $m \to \infty$.
  - `Papers.arxiv_2506_15274.exists_counterexample_unnorm_gcdSum_thm`: for every constant $C \in \mathbb{R}$,
    there exist $f$ and $K$ satisfying all printed hypotheses (plus $f(0) = 0$) whose GCD sum
    strictly exceeds $C$ times the printed bound.
- **Amended statement and downstream impact**: Adding the standard normalization hypothesis
  `1 ≤ l2NormSq f` (together with `f 0 = 0`, matching positive-integer summation $a, b \ge 1$) repairs
  the theorem (`Papers.arxiv_2506_15274.gcdSum_upper_bound`). The downstream application to
  representation functions in Theorem 3.3 (`gcdSumReal_repFun_le_const`, `gcdSumReal_repFun_le`) is
  unaffected because `posRep A` takes nonnegative integer values and satisfies `1 ≤ l2NormSq (posRep A)`
  whenever `2 ≤ A.card`.

## Source & Attribution

- **Title**: *Metric Poissonian pair correlation and additive energy*
- **Author(s)**: Tanmoy Bera, E. Malavika
- **Copyright**: Copyright © 2026 Tanmoy Bera, E. Malavika (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.15274 (`arXiv:2506.15274v2`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Axioms and completeness**: Every formalizable definition, lemma, theorem, remark, and
  corollary in `MPPC_and_additive_energy.tex` is proved in Lean with
  standard axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero extra
  axioms. All cited external theorems used in the proof—the random-zeta moment estimates of
  Lewko–Radziwiłł, Bloom–Walker's fourth-moment multiplicative energy bound for representation
  functions (via the planar Szemerédi–Trotter theorem), Garaev's additive energy bound for
  $\lfloor n(\log n)^K\rfloor$ (via Kusmin–Landau and exponential sums), and
  Aistleitner–Larcher–Lewko's pair-correlation variance bound—are proved completely inside Lean.
- **Explicit formalization scope notes**:
  - In **Theorem 1.1** and **Remark 1** (`main_theorem`, `main_theorem_remark`,
    `main_theorem_of_energy_bound`), the additive energy hypothesis $E(A_N) \le N^3 / (\log N)^C$ is
    formalized asymptotically (`∀ᶠ N in atTop`), matching standard analytic number theory usage (for
    small $N$ such as $N = 1$ or $N = 55$, the inequality $N^2 \le N^3 / (\log N)^{13.155}$ does not
    hold). Similarly, **Theorem 3.3** (`gcdSumReal_repFun_le_const`, `gcdSumReal_repFun_le`)
    instantiates "for large $N$" explicitly as `55 ≤ A.card`.
  - In **Theorem 3.1**, the printed inequality omits a lower normalization
    assumption on $\|f\|_2$, which is required to rule out arbitrarily small $\|f\|_2^2$ at fixed
    $\|f\|_1 = e^4$. The amended theorem `gcdSum_upper_bound` adds `1 ≤ l2NormSq f` and `f 0 = 0`
    (aligning `ℕ` indexing with positive integers $a, b \ge 1$), and
    `exists_counterexample_unnorm_gcdSum_thm` exhibits an explicit counterexample family without
    that lower normalization. See [Formalization Notes](#formalization-notes).
- **Non-vacuity**: `exists_main_theorem_witness` constructs a concrete joint inhabitant of all
  hypotheses of `main_theorem` on `garaevSeqShifted 16` with `C = 13.155`.

## Module Map and Source Correspondence

| Source section / result | `.tex` lines | Lean module | Key declarations |
|:--- |:--- |:--- |:--- |
| Umbrella re-export | Sections 1–4 | [`Papers/arxiv-2506.15274.lean`](Papers/arxiv_2506_15274/) | Re-exports all 9 submodules under `Papers.arxiv_2506_15274` |
| §1 Pair correlation, PPC, MPPC, additive energy, $\beta$ | lines 111–143 | [`Defs.lean`](Papers/arxiv_2506_15274/Defs.lean) | `pairCorrelation`, `HasPPC`, `HasMPPC`, `prefixSet`, `repFun`, `sum_repFun_sq_eq_addEnergy`, `card_sq_le_addEnergy`, `addEnergy_le_card_cube`, `betaConst`, `betaConst_bounds` |
| §1 Theorem 1.1 & Remark 1 | lines 137–143 | [`MainTheorem.lean`](Papers/arxiv_2506_15274/MainTheorem.lean) | `betaConst_lt_170319`, `remark1_threshold_lt`, `remark1_threshold_iff`, `main_theorem_of_energy_bound`, `main_theorem_remark`, `main_theorem`, `exists_main_theorem_witness` |
| §1 Corollary 1.2 (Garaev energy bound) | lines 144–147 | [`GaraevEnergy.lean`](Papers/arxiv_2506_15274/GaraevEnergy.lean) | `garaevSeq`, `garaevSeqShifted`, `garaevSeq_strictMonoOn`, `garaevSeqShifted_strictMono`, `garaev_cor2_addEnergy_le`, `garaev_cor2_addEnergy_shifted_le` |
| §1 Corollary 1.2 (MPPC for $\lfloor n(\log n)^K\rfloor$) | lines 145–147 | [`MainTheorem.lean`](Papers/arxiv_2506_15274/MainTheorem.lean) | `garaev_cor2_mppc_shifted`, `garaev_cor2_mppc` |
| §2 Lemma 2.2 (exponential-cosine bound) | lines 171–202 | [`RandomZetaPartials.lean`](Papers/arxiv_2506_15274/RandomZetaPartials.lean) | `pointwise_exp_cos_ge_inv`, `integral_inv_one_add_sq_sub_two_cos_rpow_le`, `integral_inv_one_add_sq_sub_two_cos_pow_le`, `besselI_zero_le_exp`, `log_besselI_zero_le` |
| §2 Lemma 2.3 (prime-$2$ bound) | lines 205–215 | [`RandomZetaPartials.lean`](Papers/arxiv_2506_15274/RandomZetaPartials.lean) | `log_inv_one_sub_two_rpow_le`, `riemannZeta_two_mul_le`, `randomDirichlet`, `zetaXPartial`, `integral_norm_zetaXPartial_rpow_le` |
| §2 Random zeta limit & Lemma 2.1 (moment lemma) | lines 150–168, 218–257 | [`RandomZeta.lean`](Papers/arxiv_2506_15274/RandomZeta.lean) | `zetaX`, `tendsto_eLpNorm_zetaXPartial_zetaX`, `memLp_zetaX_rpow`, `integral_norm_zetaX_rpow_le`, `log_integral_norm_zetaX_rpow_le`, `integral_norm_zetaX_pow_le`, `integral_norm_sq_randomDirichlet_mul_zetaX`, `integral_norm_sq_randomDirichlet_mul_zetaX_bound` |
| §3 GCD sum definitions | lines 260–264 | [`Defs.lean`](Papers/arxiv_2506_15274/Defs.lean) | `gcdSum`, `gcdSumReal`, `l1Norm`, `l2NormSq`, `multEnergySum` |
| §3 Theorem 3.1 (repaired) & counterexample | lines 262–304 | [`GCDSums.lean`](Papers/arxiv_2506_15274/GCDSums.lean) | `inv_two_mul_sub_one_le_riemannZeta_re`, `gcdSumReal_le_l2NormSq`, `gcdSumReal_half_le_of_one_le_l2NormSq`, `gcdSum_upper_bound`, `unnormCounterexample`, `unnormCounterexample_ratio_tendsto_atTop`, `exists_counterexample_unnorm_gcdSum_thm` |
| §3 Theorem 3.2 (Bloom–Walker 2019, Thm. 3) | lines 307–310 | [`BloomWalkerEnergy.lean`](Papers/arxiv_2506_15274/BloomWalkerEnergy.lean) | `bloomWalker_multEnergy_repFun_le_const`, `bloomWalker_multEnergy_repFun_le`, `card_coprime_pairs_ge`, `sum_gcd_div_sqrt_Icc_ge`, `card_mul_eq_mul_Icc_le` |
| §3 Theorem 3.3 (representation GCD sum) | lines 311–330 | [`GCDSums.lean`](Papers/arxiv_2506_15274/GCDSums.lean) | `gcdSumReal_repFun_half_le`, `gcdSumReal_repFun_half_eq_sum`, `gcdSumReal_repFun_le_const`, `gcdSumReal_repFun_le` |
| §4 Variance definition & Lemma 4.1 (ALL Lemma 3) | lines 336–343 | [`Defs.lean`](Papers/arxiv_2506_15274/Defs.lean), [`PairCorrelationVariance.lean`](Papers/arxiv_2506_15274/PairCorrelationVariance.lean) | `pairCorrelationVar`, `pairCorrelationVar_le_of_two_mul_lt`, `pairCorrelationVar_le_log`, `pairCorrelationVar_le_eventually` |
| §4 Borel–Cantelli reduction & §1 shift invariance | lines 337–340, 144–147 | [`PairCorrelationMPPC.lean`](Papers/arxiv_2506_15274/PairCorrelationMPPC.lean) | `hasMPPC_of_pairCorrelationVar_decay`, `hasMPPC_of_pairCorrelationVar_decay_real`, `hasMPPC_of_shift_two` |

## Dependencies and Verification

In addition to `Mathlib` and `TauCeti.Analysis.SpecialFunctions.BesselI`, this formalization uses
reusable infrastructure from `PaperLib` for Steinhaus random multiplicative functions
(`PaperLib.NumberTheory.SteinhausMultiplicative.Basic`), equidistribution and nearest-integer
distance (`PaperLib.NumberTheory.Equidistribution.Basic`), harmonic-sum bounds
(`PaperLib.NumberTheory.Harmonic.LogarithmicBound`), the Kusmin–Landau exponential-sum bound
(`PaperLib.NumberTheory.ExponentialSum.KusminLandau`), and the planar Szemerédi–Trotter
point–line incidence theorem (`PaperLib.Combinatorics.PlanarIncidence.SzemerediTrotter`).

To build and verify from the repository root:

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2506_15274'
lake exe axioms --module 'Papers.arxiv_2506_15274'
```
