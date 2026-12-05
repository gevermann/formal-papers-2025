# Agnostic Learning under Targeted Poisoning: Optimal Rates and the Role of Randomness

Lean 4 formalization of **Bogdan Chornomaz, Yonatan Koren, Shay Moran, and Tom Waknine**, *"Agnostic Learning under Targeted Poisoning: Optimal Rates and the Role of Randomness"*, `arXiv:2506.03075v1`.

## Formalization Notes

The notes below record four localized formula discrepancies encountered while formalizing `arXiv-version.tex` (`arXiv:2506.03075v1`) under standard Lean axioms. None of these items affect the main theorems of the paper (Theorems 1–4); for each item, `Papers/arxiv_2506_03075/Counterexamples.lean` provides a compiling counterexample to the literal printed formula on $\mathcal{X} = \mathbb{R}$ alongside the sharp amended statement used in the proofs.

---

### 1. Upper Binomial Index in Lemma 4

- **Source location**: `arXiv:2506.03075v1`, Section 4 (`arXiv-version.tex`, Lemma 4, line 764).
- **Printed statement**:
  $$|\mathcal{H}_X| \le \sum_{i=0}^d \binom{n}{d}.$$
- **Note**: The lower index of the binomial coefficient is printed as $d$ rather than the summation variable $i$, giving $(d + 1)\binom{n}{d}$ instead of $\sum_{i=0}^d \binom{n}{i}$. For instance, when $\mathcal{X} = \mathbb{R}$, $\mathcal{H} = \{x \mapsto \mathbf{1}_{x \in S} : |S| \le 2\}$ has VC dimension $d = 2$, and $X = \{0, 1\}$ has cardinality $n = 2$, $\mathcal{H}$ shatters $X$ so $|\mathcal{H}_X| = 4$, whereas $\sum_{i=0}^2 \binom{2}{2} = 3$.
- **Compiling counterexample**: `Papers.arxiv_2506_03075.counterexample_sauer_printed_binomial_index` (`Papers/arxiv_2506_03075/Counterexamples.lean`).
- **Formalized statement**: `Papers.arxiv_2506_03075.card_repSetOn_le_sum_choose` (`Papers/arxiv_2506_03075/Preliminaries.lean`) proves $|\mathcal{H}_X| \le \sum_{i=0}^d \binom{|X|}{i}$ for every concept class $\mathcal{H}$ with `HasVCDimLe H d` and every representative system $\mathcal{H}_X$.

---

### 2. Prediction Stability vs. Adversarial Loss Remark (Section 5.1.1)

- **Source location**: `arXiv:2506.03075v1`, Section 5.1.1 (`arXiv-version.tex`, inline display immediately after Definition 5, line 856).
- **Printed statement**:
  $$\max\big(\lambda_n(\mathcal{A} \mid \mathcal{D}, \eta), L_{\mathcal{D}}(\mathcal{A}, n)\big) \le L_{\mathcal{D}, \eta}(\mathcal{A}, n) \le \lambda_n(\mathcal{A} \mid \mathcal{D}, \eta) + L_{\mathcal{D}}(\mathcal{A}, n).$$
- **Note**: Both $L_{\mathcal{D}}(\mathcal{A}, n) \le L_{\mathcal{D}, \eta}(\mathcal{A}, n)$ and the upper bound $L_{\mathcal{D}, \eta}(\mathcal{A}, n) \le \lambda_n(\mathcal{A} \mid \mathcal{D}, \eta) + L_{\mathcal{D}}(\mathcal{A}, n)$ (which gives Eq. (1)) hold for all randomized learners, and $\lambda_n(\mathcal{A} \mid \mathcal{D}, \eta) \le L_{\mathcal{D}, \eta}(\mathcal{A}, n)$ holds whenever $\mathcal{A}$ is threshold-coupled via $r \sim \mathcal{U}(0, 1)$. For general seed-dependent learners $\mathcal{A}_r$ allowed by Definition 5, however, anti-coupling the seed dependence across neighboring samples can make $\lambda_n(\mathcal{A} \mid \mathcal{D}, \eta) = 1$ while $L_{\mathcal{D}, \eta}(\mathcal{A}, n) = 1/2$: on $\mathcal{D} = \delta_{(0, \mathrm{false})}$ with $n = 2$ and $\eta = 1/2$, predicting $\mathbf{1}_{[r \le 1/2]}$ when $S_1 = (0, \mathrm{false})$ and $\mathbf{1}_{[r > 1/2]}$ otherwise yields pointwise seed-expected loss $1/2$ on every sample $S'$, yet flips predictions for every $r \ne 1/2$ under a single poisoned example.
- **Compiling counterexample**: `Papers.arxiv_2506_03075.counterexample_predStability_gt_advLoss` (`Papers/arxiv_2506_03075/Counterexamples.lean`).
- **Amended statements**: `Papers.arxiv_2506_03075.predStability_le_two_mul_advLoss` proves $\lambda_n(\mathcal{A} \mid \mathcal{D}, \eta) \le 2 L_{\mathcal{D}, \eta}(\mathcal{A}, n)$ for every randomized learner $\mathcal{A}$, and `Papers.arxiv_2506_03075.predStability_ofMarginal_le_advLoss` proves $\lambda_n(\mathcal{A} \mid \mathcal{D}, \eta) \le L_{\mathcal{D}, \eta}(\mathcal{A}, n)$ for all threshold-coupled learners `RandomizedLearner.ofMarginal f` (`Papers/arxiv_2506_03075/Counterexamples.lean`).

---

### 3. Functional vs. Distributional Oblivious Excess (Eq. (2))

- **Source location**: `arXiv:2506.03075v1`, Section 5.1.2 (`arXiv-version.tex`, lines 1278–1295, Eq. (2)).
- **Printed statement**:
  $$L_{\mathcal{D}_u, \eta}^{\mathtt{obl}}(\mathcal{A}, n) = L_{u, \eta}^{\mathtt{obl}}(F(\mathcal{A}, n)) \quad \text{and} \quad \mathtt{excess}_{\mathcal{D}_u, \eta}^{\mathtt{obl}}(\mathcal{A}, n) = \mathtt{excess}_{u, \eta}^{\mathtt{obl}}(F(\mathcal{A}, n)).$$
- **Note**: In Definition 10 (line 1181), $L_{\mathcal{D}_u, \eta}^{\mathtt{obl}}(\mathcal{A}, n)$ takes the supremum over all distributions $\mathcal{D}' \in B_\eta(\mathcal{D}_u)$ within total variation distance $\eta$ of $\mathcal{D}_u$, whereas line 1279 restricts the supremum to uniform-marginal $d$-coin distributions $\{\mathcal{D}_{u'} : u' \in B_\eta(u)\} \subseteq B_\eta(\mathcal{D}_u)$. Because $B_\eta(\mathcal{D}_u)$ also contains distributions with non-uniform feature marginals on $\{x_1, \dots, x_d\}$, $L_{\mathcal{D}_u, \eta}^{\mathtt{obl}}(\mathcal{A}, n)$ can strictly exceed $L_{u, \eta}^{\mathtt{obl}}(F(\mathcal{A}, n))$ (e.g. for $d = 2$, $n = 2$, $\eta = 1/2$, $u = (1/2, 1/2)$, and a learner that predicts `false` only when both training examples share feature $x_1$, giving functional excess $1/4$ over $u' \in B_{1/2}(u)$ but oblivious excess $1$ at $\mathcal{D}' = \delta_{(x_1, \mathrm{true})} \in B_{1/2}(\mathcal{D}_u)$). Only the lower-bound direction $\mathtt{excess}_{u, \eta}^{\mathtt{obl}}(F(\mathcal{A}, n)) \le \mathtt{excess}_{\mathcal{H}, \mathcal{D}_u, \eta}^{\mathtt{obl}}(\mathcal{A}, n)$ is invoked in Lemma 14 (line 1525).
- **Compiling counterexample**: `Papers.arxiv_2506_03075.counterexample_oblExcessError_gt_funcOblExcess` (`Papers/arxiv_2506_03075/Counterexamples.lean`).
- **Amended statements**: `Papers.arxiv_2506_03075.funcOblLoss_learnerBiasMap_le_oblAdvLoss` and `Papers.arxiv_2506_03075.funcOblExcess_learnerBiasMap_le_oblExcessError` (`Papers/arxiv_2506_03075/LowerBound.lean`).

---

### 4. Duplicated Optimal-Loss Term in Lemma 14

- **Source location**: `arXiv:2506.03075v1`, Section 5.1.2 (`arXiv-version.tex`, Lemma 14, lines 1514 and 1518).
- **Printed statement**:
  $$\mathtt{excess}_{\mathcal{H}, \mathcal{D}, \eta}(\mathcal{A}, n) \ge \inf_{h \in \mathcal{H}} L_{\mathcal{D}_u}(h) + \frac{\sqrt{d\eta}}{16\sqrt{2}} - e^{-\eta n / 6}$$
  and
  $$\mathtt{excess}_{\mathcal{H}, \mathcal{D}, \eta}(\mathcal{A}, n) \ge \inf_{h \in \mathcal{H}} L_{\mathcal{D}_u}(h) + \frac{\sqrt{d\eta}}{36}.$$
- **Note**: Since $\mathtt{excess}_{\mathcal{H}, \mathcal{D}, \eta}(\mathcal{A}, n) = L_{\mathcal{D}, \eta}(\mathcal{A}, n) - \inf_{h \in \mathcal{H}} L_{\mathcal{D}}(h)$ already subtracts the optimal concept-class loss, keeping $\inf_{h \in \mathcal{H}} L_{\mathcal{D}_u}(h)$ on the right-hand side is equivalent to $L_{\mathcal{D}, \eta}(\mathcal{A}, n) \ge 2 \inf_{h \in \mathcal{H}} L_{\mathcal{D}}(h) + \dots$ (and leaves $u$ unbound in the statement). Both Theorem 4 (line 812) and the proof of Lemma 14 itself (lines 1533–1536) omit the duplicated $\inf_{h \in \mathcal{H}} L_{\mathcal{D}_u}(h)$ term. For $d = 1$ ($\mathcal{H} = \{\mathrm{const}\,\mathrm{false}, \mathrm{const}\,\mathrm{true}\}$ on $\mathbb{R}$), $\eta = 1/100$, and $n = 10^6 \ge \frac{6}{\eta}\log\frac{64}{\sqrt{d\eta}}$, the $5$-Lipschitz empirical-mean ramp learner achieves $\mathtt{excess}_{\mathcal{H}, \mathcal{D}, \eta}(\mathcal{A}, n) < \inf_{h \in \mathcal{H}} L_{\mathcal{D}}(h) + \frac{\sqrt{d\eta}}{16\sqrt{2}} - e^{-\eta n / 6}$ and $< \inf_{h \in \mathcal{H}} L_{\mathcal{D}}(h) + \frac{\sqrt{d\eta}}{36}$ simultaneously for every distribution $\mathcal{D}$.
- **Compiling counterexample**: `Papers.arxiv_2506_03075.counterexample_lower_bound_duplicated_optLoss` (`Papers/arxiv_2506_03075/Counterexamples.lean`).
- **Amended statements**: `Papers.arxiv_2506_03075.exists_excessError_ge_sqrt_sub_exp`, `Papers.arxiv_2506_03075.exists_excessError_ge_sqrt_sub_exp_of_log_le`, and `Papers.arxiv_2506_03075.exists_excessError_ge_sqrt_div_36` (`Papers/arxiv_2506_03075/VCLowerBound.lean`).

## Source & Attribution

- **Title**: *Agnostic Learning under Targeted Poisoning: Optimal Rates and the Role of Randomness*
- **Author(s)**: Bogdan Chornomaz, Yonatan Koren, Shay Moran, Tom Waknine
- **Copyright**: Copyright © 2025 Bogdan Chornomaz, Yonatan Koren, Shay Moran, Tom Waknine (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.03075 (`arXiv:2506.03075v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

This directory formalizes the definitions, propositions, lemmas, and theorems of `arXiv:2506.03075v1` inside `namespace Papers.arxiv_2506_03075` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) — with no external megatheorem axioms or unproved hypotheses — modeling population distributions $\mathcal{D}$ over labeled examples $\mathcal{X} \times \{0, 1\}$ via discrete probability mass functions `PMF (X × Bool)` over arbitrary universe-polymorphic feature domains `X : Type*`:

- **Minimax excess error for VC classes (Theorems 1 and 4)**: For binary concept classes $\mathcal{H} \subseteq \{0, 1\}^{\mathcal{X}}$ of Vapnik–Chervonenkis dimension $d \ge 1$ and poisoning budget $\eta \in (0, 1)$, the quantitative upper bound $36 \sqrt{\eta d} \log \frac{e}{\eta d}$ holds for $0 < \eta < \frac{1}{4d}$ and $n \ge 1 / \eta$, the quantitative lower bound $\frac{\sqrt{d\eta}}{36}$ holds for $0 < \eta < \frac{1}{d}$ and $n \ge \frac{6}{\eta} \log \frac{64}{\sqrt{d\eta}}$, and closed-form $\widetilde{\Theta}(\min\{\sqrt{d\eta}, 1\})$ minimax bounds hold across all $\eta \in (0, 1)$ and $n > 0$ (including $d = 0$ and the small-sample clean agnostic PAC regime $0 < n < \frac{6}{\eta}\log\frac{64}{\sqrt{d\eta}}$).
- **Private vs. public randomness (Theorem 2)**: Every private-randomness learner $\mathcal{A}_{\mathtt{priv}}$ induces a monotone threshold-coupled learner $\mathcal{A}_{\mathtt{pub}} = \mathrm{publicizeLearner}\,\mathcal{A}_{\mathtt{priv}}$ whose public-randomness $\eta$-adversarial loss and excess error equal the private-randomness $\eta$-adversarial loss and excess error of $\mathcal{A}_{\mathtt{priv}}$ across arbitrary (possibly infinite) Hamming balls.
- **Poisoned learning curves (Theorem 3)**: Against any randomized learner $\mathcal{A}$, a single fixed data distribution $\mathcal{D}$ forces excess error at least $\frac{\min\{\sqrt{d\eta}, 1\}}{36\sqrt{2}}$ for infinitely many sample sizes $n \in \mathbb{N}$.
- **Carrier conventions**: Modeling population distributions as discrete `PMF (X × Bool)` over arbitrary `X : Type*` avoids measurability or separability restrictions on $\mathcal{X}$, arbitrary concept classes $\mathcal{H} \subseteq (X \to \mathrm{Bool})$, and arbitrary learning rules $\mathcal{A}$. Internal learner randomness $r \sim \mathcal{U}(0, 1)$ is modeled via Lebesgue measure restricted to $[0, 1]$ (`seedMeasure`). Combinatorial shattering and Sauer–Shelah growth bounds connect directly to `PaperLib.Probability.EmpiricalProcess.Shattering`.
- **Statement discrepancies (`## Formalization Notes`)**: Four localized formula discrepancies in `arXiv:2506.03075v1` (a typographical binomial index in Lemma 4, an inline prediction-stability inequality for uncoupled learners, a one-sided functional vs. distributional oblivious-excess reduction, and a duplicated $\inf_{h \in \mathcal{H}} L_{\mathcal{D}}(h)$ summand in Lemma 14) are documented in `## Formalization Notes` with compiling counterexamples on $\mathbb{R}$ and sharp amended theorems.

## Module Structure & Source Correspondence

| Module | Source Section (`arXiv:2506.03075v1`) | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2506_03075/Preliminaries.lean` | Section 4 (Lemma 4) & Section 5.1.1 (Definition 5, Eq. (1)) | `sampleLoss`, `pmfExpect`, `samplePMF`, `popLoss`, `optLoss`, `RandomizedLearner`, `normHammingDist`, `hammingBall`, `advLoss`, `pubAdvLoss`, `excessError`, `pubExcessError`, `cleanExcessError`, `predStability`, `excessError_le_predStability_add_cleanExcessError`, `Shatters`, `HasVCDim`, `vcDim`, `IsRepSetOn`, `repSetOn`, `sampleRepSet`, `card_repSetOn_le_sum_choose`, `card_repSetOn_le_exp_mul_div_pow` |
| `Papers/arxiv_2506_03075/UpperBound.lean` | Section 5.1.1 (Proposition 6, Definition 7, Lemma 8) | `finiteExpLearner`, `predStability_finiteExpLearner_le`, `cleanExcessError_finiteExpLearner_le`, `exists_learner_finite_concept_class`, `IsEpsCover`, `coverRadius`, `optLoss_le_optLoss_add_coverRadius`, `pmfExpect_coverRadius_le_of_isRepSetOn`, `pmfExpect_coverRadius_sampleRepSet_le` |
| `Papers/arxiv_2506_03075/VCUpperBound.lean` | Section 5.1.1 (ordered subsampling & Lemma 9) | `subsample`, `subsampleCard`, `firstHalfSample`, `secondHalfSample`, `vcSubsampleSize`, `vcLearner`, `predStability_vcLearner_le`, `cleanExcessError_vcLearner_le`, `excessError_vcLearner_le`, `exists_learner_vc_upper_bound` |
| `Papers/arxiv_2506_03075/LowerBound.lean` | Section 5.1.2 (Definition 10, Proposition 11, Eq. (2), Lemma 12) | `IsPMFCoupling`, `pmfDist`, `pmfBall`, `oblAdvLoss`, `oblExcessError`, `oblAdvLoss_le_advLoss_two_mul_add_exp`, `coinPMF`, `learnerBiasMap`, `funcOblExcess`, `PoisoningScheme`, `schemeOblExcess`, `funcOblExcess_learnerBiasMap_le_oblExcessError`, `exists_oneDim_poisoningScheme_expected_excess_ge` |
| `Papers/arxiv_2506_03075/VCLowerBound.lean` | Section 5 (line 828) & Section 5.1.2 (Lemmas 13 and 14) | `multiDimPoisoningScheme`, `exists_multiDim_poisoningScheme_expected_excess_ge`, `exists_finite_support_excessError_ge_sqrt_sub_exp`, `exists_excessError_ge_sqrt_sub_exp`, `exists_excessError_ge_sqrt_div_36`, `exists_cleanExcessError_ge_min_sqrt_div`, `exists_excessError_ge_min_sqrt_div` |
| `Papers/arxiv_2506_03075/MainResults.lean` | Section 1 (Theorems 1–3), Section 5 (Theorem 4), Section 5.2 | `main_quantitative_upper_bound`, `main_quantitative_lower_bound`, `main_quantitative_result`, `publicizeLearner`, `pubAdvLoss_publicizeLearner_eq_advLoss`, `exists_learner_pubAdvLoss_le_advLoss`, `exists_learner_pubExcessError_le_excessError`, `exists_dist_infinite_excessError_ge_of_pos`, `poisoned_learning_curves`, `main_intro_upper_bound`, `main_intro_lower_bound`, `main_intro_result` |
| `Papers/arxiv_2506_03075/Counterexamples.lean` | Intended-domain $\mathbb{R}$ VC classes & `## Formalization Notes` counterexamples / repairs | `closedHalfRayClass`, `atMostCardClass`, `hasVCDim_closedHalfRayClass`, `hasVCDim_atMostCardClass`, `exists_intended_domain_joint_witness`, `counterexample_sauer_printed_binomial_index`, `predStability_le_two_mul_advLoss`, `predStability_ofMarginal_le_advLoss`, `counterexample_predStability_gt_advLoss`, `counterexample_oblExcessError_gt_funcOblExcess`, `counterexample_lower_bound_duplicated_optLoss` |
| `Papers/arxiv_2506_03075.lean` | Top-level export module | Re-exports all modules of `Papers.arxiv_2506_03075` |
