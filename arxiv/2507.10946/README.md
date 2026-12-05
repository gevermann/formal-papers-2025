# Solving Linear Programs with Differential Privacy (`arXiv:2507.10946`)

This package contains a complete, `sorry`-free Lean 4 formalization of *Solving Linear Programs with Differential Privacy* by Alina Ene, Huy Le Nguyen, Ta Duy Nguyen, and Adrian Vladu (`arXiv:2507.10946`), verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2507_10946` and are re-exported by [`Papers/arxiv_2507_10946.lean`](Papers/arxiv_2507_10946/).

## Source & Attribution

- **Title**: *Solving Linear Programs with Differential Privacy*
- **Author(s)**: Alina Ene, Huy Le Nguyen, Ta Duy Nguyen, Adrian Vladu
- **Copyright**: Copyright © 2025 Alina Ene, Huy Le Nguyen, Ta Duy Nguyen, Adrian Vladu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.10946 (`arXiv:2507.10946`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview of Modules

| Module | Contents |
| :--- | :--- |
| `Defs.lean` | Homogeneous, general, and integer LP models, `ListNeighbor`, `HasMargin`, violation counts, measure-theoretic `MeasDifferentiallyPrivate`, and rescaling operators `rescaleMap`/`stretchMap` |
| `PrivacyMechanisms.lean` | Laplace, Gaussian, and AboveThreshold mechanisms; Gaussian and chi-squared tail bounds (`Fact` `fact`) |
| `VolumeRescaling.lean` | Initial volume lower bound (`lem:initital-volume`), volume increase under rescaling (`lem:increase-volume`), Paley–Zygmund, and Hoberg–Rothvoss Lemma 6 (`lem:rothvoss-6`) |
| `AdaptiveComposition.lean` | Approximate Rényi / zCDP adaptive Markov-kernel composition and conversion to `(ε, δ)`-DP |
| `LinearSanitization.lean` | Differentially private sanitization of linear equation systems (`thm:sanitize`) |
| `PerceptronPrivacy.lean` | Sensitivity claims (`claim:perceptron-sensitivity`, `claim:rescaling-sensitivity`), step privacy (`lem:privacy-perceptron`, `lem:privacy-rescaling`), and adaptive chain privacy (`prop:main-privacy-lemma`) |
| `PerceptronAzuma.lean` | Azuma–Hoeffding iterate norm bound (`claim:solution-length-bound`), dual coefficient bound (`claim:coefficient-length-bound`), and Laplace termination guarantee (`lem:solution-guarantee`) |
| `PerceptronUtility.lean` | Rescaling boosting (`claim:boosting`), epoch rescaling guarantee (`lem:rescaling-gaurantee`), and multi-epoch utility (`prop:utility-guarantee`) |
| `PerceptronSafe.lean` | Safe totalized update maps, rescaling-chain invariance, and volume accounting |
| `PerceptronStage1.lean` | Private Perceptron parameters, Stage-1 Gaussian zCDP composition (`stage1Measure_dp`), and measurability |
| `PerceptronMain.lean` | End-to-end Algorithm 1 mechanism (`privatePerceptronMainMechanism`), privacy/utility guarantees, **Theorem 1.1** (`theorem_1_1_perceptron_guarantee`, `theorem_1_1_perceptron_guarantee_literal`), and witness |
| `ZeroMarginTight.lean` | Cramer vertex bounds, Section 4 parameters (`zeroMarginEta`, `zeroMarginRho`), and tight-constraint lemma (`lem:tight-constraint`) |
| `ZeroMarginGeom.lean` | Variable elimination, homogenized LP construction, **Lemma `lem:margin-bound`** (`margin_bound_elim_entries`, `margin_bound_homogenized`), and solution recovery |
| `ZeroMarginChain.lean` | Algorithm 3 transcript Markov kernel (`generalLPSolverMechanism`) and **Proposition `lem:general-privacy`** (`generalLP_advanced_privacy`) |
| `ZeroMarginLP.lean` | Per-step good-event probability analysis, **Proposition `lem:general-utility`** (`generalLP_utility`), **Theorem 1.2** (`theorem_1_2_general_guarantee`, `theorem_1_2_general_guarantee_literal`), and witness |

## Correspondence with Source Paper (`main.tex`)

Every compiled definition, algorithm, claim, fact, lemma, proposition, and theorem in `main.tex` is formalized in `namespace Papers.arxiv_2507_10946`:

| Source item (`main.tex`) | Lean declaration(s) | Module |
| :--- | :--- | :--- |
| Theorem 1.1 (`thm:perceptron-guarantee`, L141–149) | `theorem_1_1_perceptron_guarantee`, `theorem_1_1_perceptron_guarantee_literal`, `theorem_1_1_nonvacuity_witness` | `PerceptronMain.lean` |
| Theorem 1.2 (`thm:general-guarantee`, L158–167) | `theorem_1_2_general_guarantee`, `theorem_1_2_general_guarantee_literal`, `theorem_1_2_nonvacuity_witness` | `ZeroMarginLP.lean` |
| Theorem (Laplace mechanism, L338–343) | `laplaceMechanism_dp`, `laplaceMechanism1D_dp` | `PrivacyMechanisms.lean` |
| Theorem (Gaussian mechanism, L345–350) | `gaussianMechanism_dp` | `PrivacyMechanisms.lean` |
| Algorithm 1 (`alg:private-perceptron`, L356–387) | `privatePerceptronMainMechanism` | `PerceptronMain.lean` |
| Algorithm 2 (`alg:private-perceptron-epoch`, L389–438) | `perceptronIterateGen`, `stage1Measure`, `privatePerceptronMainMechanism` | `PerceptronAzuma.lean`, `PerceptronStage1.lean`, `PerceptronMain.lean` |
| Proposition (`prop:main-privacy-lemma`, L480–484) | `privatePerceptron_advanced_dp`, `stage1Measure_dp`, `privatePerceptronMain_dp` | `PerceptronPrivacy.lean`, `PerceptronStage1.lean`, `PerceptronMain.lean` |
| Lemma (`lem:privacy-perceptron`, L487–490) | `perceptronStep_dp` | `PerceptronPrivacy.lean` |
| Claim (`claim:perceptron-sensitivity`, L494–498) | `mCount_sensitivity`, `uAvg_sensitivity` | `PerceptronPrivacy.lean` |
| Lemma (`lem:privacy-rescaling`, L521–524) | `rescalingStep_dp_of_ge_nu` | `PerceptronPrivacy.lean` |
| Claim (`claim:rescaling-sensitivity`, L528–531) | `rescalingDirection_sensitivity` | `PerceptronPrivacy.lean` |
| Proposition (`prop:utility-guarantee`, L559–564) | `privatePerceptron_utility_guarantee`, `privatePerceptronMain_utility` | `PerceptronUtility.lean`, `PerceptronMain.lean` |
| Lemma (`lem:solution-guarantee`, L569–574) | `laplace_solution_guarantee` | `PerceptronAzuma.lean` |
| Lemma (`lem:initital-volume`, L582–585) | `initial_volume_lower_bound` | `VolumeRescaling.lean` |
| Lemma (`lem:increase-volume`, L590–593) | `increase_volume` | `VolumeRescaling.lean` |
| Lemma (`lem:rescaling-gaurantee`, L598–602) | `rescaling_guarantee` | `PerceptronUtility.lean` |
| Claim (`claim:solution-length-bound`, L641–643) | `solution_length_bound` | `PerceptronAzuma.lean` |
| Fact (`fact`, L646–652) | `gaussianReal_tail_le`, `gaussianNoise_norm_sq_tail` | `PrivacyMechanisms.lean` |
| Claim (`claim:coefficient-length-bound`, L728–734) | `coefficient_length_bound` | `PerceptronAzuma.lean` |
| Claim (`claim:boosting`, L749–753) | `rescaling_trial_boosting` | `PerceptronUtility.lean` |
| Lemma (`lem:rothvoss-6`, L757–762) | `hoberg_rothvoss_lemma6`, `hoberg_rothvoss_lemma6_literal` | `VolumeRescaling.lean` |
| Theorem (`thm:sanitize`, L855–865) | `sanitizeSubspace`, `sanitizeSubspace_dp`, `sanitizeSubspace_utility` | `LinearSanitization.lean` |
| Algorithm 3 (`alg:general-case`, L887–930) | `generalLPSolverMechanism` | `ZeroMarginChain.lean` |
| Proposition (`lem:general-privacy`, L936–940) | `generalLP_advanced_privacy` | `ZeroMarginChain.lean` |
| Lemma (`lem:margin-bound`, L951–962) | `margin_bound_elim_entries`, `margin_bound_homogenized` | `ZeroMarginGeom.lean` |
| Proposition (`lem:general-utility`, L970–975) | `generalLP_utility` | `ZeroMarginLP.lean` |
| Lemma (`lem:tight-constraint`, L1122–1141) | `tight_constraint_lemma`, `tight_constraint_lemma_free`, `tight_constraint_generalLP` | `ZeroMarginTight.lean` |

## Formalization Notes

During formalization of `arXiv:2507.10946` (`main.tex`), several minor literal statements in the preprint required small, standard refinements so that the full proofs of Theorems 1.1 and 1.2 go through unconditionally. For each literal discrepancy below, the repository includes both a compiling counterexample under standard Lean axioms and the sharp repaired theorem used downstream:

1. **Gaussian mechanism parameter range (`main.tex:345–350`, `arXiv:2507.10946`)**: The stated Gaussian noise scale $\sigma = (k / \varepsilon) \sqrt{2 \log(2 / \delta)}$ omits the standard restriction $\varepsilon \in (0, 1]$ (see Dwork–Roth 2014, Theorem A.1). `Papers.arxiv_2507_10946.gaussianMechanism_counterexample_large_eps` shows that without an upper bound on $\varepsilon$, the formula does not yield $(\varepsilon, \delta)$-DP at $d = 1, k = 1, \varepsilon = 100, \delta = 1/2$. `gaussianMechanism_dp` proves the sharp guarantee under $\varepsilon \in (0, 1]$ and $\delta \in (0, 1)$.

2. **Rescaling matrix multiplication order in Algorithm 1 (`main.tex:378`, `arXiv:2507.10946`)**: Line 8 of Algorithm 1 writes $B \leftarrow (I - \frac{1}{2} \bar{c} \bar{c}^\top) B$ while transforming rows by $A \leftarrow A (I - \frac{1}{2} \bar{c} \bar{c}^\top)$. Recovering $A (B x) \ge 0$ from $(A B) x \ge 0$ requires right-multiplication $B \leftarrow B (I - \frac{1}{2} \bar{c} \bar{c}^\top)$. `Papers.arxiv_2507_10946.rescale_left_mul_order_counterexample` exhibits a 2D counterexample for left-multiplication, while `inner_rescaleLP_right_mul` and `violatedCount_applyRescalingsLP` establish exact preservation under right-multiplication.

3. **Absolute value in Lemma `lem:increase-volume` (`main.tex:590–593`, `arXiv:2507.10946`)**: The restated condition $\frac{1}{\|c\|} \max_{x \in \mathcal{P} \cap \mathcal{B}} \langle c, x \rangle \le \frac{2}{3\sqrt{2}}$ (citing Soheili–Peña 2013, Lemma 4) omits absolute values around $\langle c, x \rangle$. `Papers.arxiv_2507_10946.increase_volume_counterexample_no_abs` shows that for $d = 2$, $A = [-e_1]$, and $c = e_1$, the unsigned bound holds yet the rescaled cone volume does not grow by $1.02$. `increase_volume` proves the volume growth under the symmetric condition $|\langle c, x \rangle| / \|c\| \le 2 / (3\sqrt{2})$, which is indeed guaranteed by Algorithm 2's rescaling direction (`rescaling_guarantee`).

4. **Budget splitting in Lemma `lem:privacy-perceptron` (`main.tex:487–490, 518`, `arXiv:2507.10946`)**: Each Perceptron iteration invokes both a Laplace count query and a Gaussian mean query using the same parameter $\varepsilon$, which composes to $(2\varepsilon, \delta / (2T))$-DP rather than $(\varepsilon, \delta / (2T))$-DP. `Papers.arxiv_2507_10946.privacy_perceptron_unhalved_counterexample` shows that the unhalved parameters fail $(\varepsilon, \delta / (2T))$-DP at $d = 1, T = 1, \varepsilon = 1, \delta = 10^{-3}$. `perceptronStep_dp` proves the exact composed guarantee $(2\varepsilon, \delta / (2T))$-DP (or $(\varepsilon, \delta / (2T))$-DP upon halving $\varepsilon$), and Theorem 1.1 accounts for the full per-epoch budget via zCDP/approximate-Rényi adaptive composition (`AdaptiveComposition.lean`, `PerceptronStage1.lean`, `PerceptronMain.lean`).

5. **Eliminated entry bound and nonnegativity relaxation in Lemma `lem:margin-bound` (`main.tex:951–962`, `arXiv:2507.10946`)**:
   - The printed intermediate entry bound $k^2 (k - 1)! U^{k + 1}$ for $A - A_K C_K^{-1} C$ is exceeded at $d = 2, k = 1, U = 1$ (`Papers.arxiv_2507_10946.margin_bound_entry_counterexample_k1`, where the eliminated entry has magnitude $2 > 1$). `margin_bound_elim_entries` proves the sharp bound $(k + 1)! U^{k + 1}$, which still satisfies $(k + 1)! U^{k + 1} \le ((d + 1) U)^{d + 1}$ (`factorial_mul_pow_le_cramerBound`).
   - Relaxing $Ax \le b$ to $Ax \le b + \eta \mathbf{1}$ while keeping $x \ge 0$ unrelaxed can still produce a zero-margin homogenized system (`Papers.arxiv_2507_10946.margin_bound_zero_margin_counterexample`, at $d = 2, k = 1, U = 1$ with $x_0 + x_1 = 0$). Relaxing $-x \le \eta \mathbf{1}$ as well yields the full positive margin $\rho \ge \eta / ((d + 1) U)^{2 (d + 1)}$ (`margin_bound_homogenized`), and `extractFrom_good` / `generalLP_utility` recover a genuine nonnegative solution $x \ge 0$ via `tight_constraint_generalLP`.

6. **Laplace tail scaling in Algorithm 3 (`main.tex:911, 919, 1182`, `arXiv:2507.10946`)**: Lines 7 and 10 of Algorithm 3 and the proof of Proposition `lem:general-utility` write $\log(1 / \delta)$ instead of $(1 / \varepsilon) \log(4 / \delta)$ for the tail shift of $\mathrm{Lap}(1 / \varepsilon)$. `Papers.arxiv_2507_10946.laplace_tail_missing_inv_eps_counterexample` verifies that at $\varepsilon = 1/4, \delta = 1/16$, $\Pr[\mathrm{Lap}(1 / \varepsilon) \le -\log(1 / \delta)] = 1/4 > \delta$. Using `genLapShift ε δ = (1 / ε) * Real.log (4 / δ)` yields two-sided tail probability $\le \delta / 4$ (`laplace_two_sided_tail`), while preserving the asymptotic bound of Theorem 1.2 (`theorem_1_2_general_guarantee_literal`).

7. **Additional proof and constant calibrations**:
   - In Lemma `lem:rothvoss-6` (`main.tex:757–762`), we prove both the tighter `1 / (4 √(π d))` bound (`hoberg_rothvoss_lemma6`) and the literal `1 / (4 √π d)` bound (`hoberg_rothvoss_lemma6_literal`).
   - In Theorem 1.1 (`main.tex:141–149`), combining Gaussian zCDP composition across Stage 1 (`stage1Measure_dp`) with a single `AboveThreshold` selection in Stage 2 (`aboveThresholdMechanism_dp`) and Markov failure-budget accounting avoids the extra $\log \log(1 / \rho_0)$ factor from a naive per-epoch union bound, yielding the exact asymptotic bound of Theorem 1.1 (`theorem_1_1_perceptron_guarantee_literal`).
   - In Proposition `lem:general-privacy` (`main.tex:936–940`), accounting for all four private mechanisms per iteration (Perceptron solver, two Laplace counts, and linear-system sanitization) and the standard factor $2$ inside the advanced-composition square root gives `generalLP_advanced_privacy`, which matches Theorem 1.2's privacy budget `(ε, δ)` upon rescaling the per-iteration parameters (`theorem_1_2_general_guarantee`).
