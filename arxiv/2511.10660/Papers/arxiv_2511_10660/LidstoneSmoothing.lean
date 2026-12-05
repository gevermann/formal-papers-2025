module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Qihang Zhang, Muchen Li, Ziao Wang, Renjie Liao, and Lele Wang, "Test-Time Steering for Lossless
Text Compression via Weighted Product of Experts", arXiv:2511.10660 (v1),
https://arxiv.org/abs/2511.10660, in Findings of the Association for Computational Linguistics:
EMNLP 2025, pp. 2076-2088 (https://doi.org/10.18653/v1/2025.findings-emnlp.110). Original paper
copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2511_10660.Defs

/-!
# Naive Bayes with Lidstone, Krichevsky–Trofimov, and Laplace Smoothing

This module formalizes prefix token counts, empirical maximum likelihood estimation, and the
training-free autoregressive Naive Bayes smoothing estimators from Section 5.2 and Appendix
A.4.1 of *Test-Time Steering for
Lossless Text Compression via Weighted Product of Experts* (Zhang et al., `arXiv:2511.10660v1`).

## Main declarations

* `Papers.arxiv_2511_10660.tokenCount`, `Papers.arxiv_2511_10660.sum_tokenCount_eq`, and
  `Papers.arxiv_2511_10660.sum_tokenCount_cast_eq`: prefix token frequency counts and
  normalization $\sum_a c(a) = m$.
* `Papers.arxiv_2511_10660.empiricalMLE` and
  `Papers.arxiv_2511_10660.isProbDist_empiricalMLE`: unsmoothed empirical maximum likelihood
  estimator $\hat{p}_{\mathrm{MLE}}(a) = c(a) / m$ for $m > 0$.
* `Papers.arxiv_2511_10660.lidstoneProb`,
  `Papers.arxiv_2511_10660.lidstoneProb_eq_interpolation`,
  `Papers.arxiv_2511_10660.lidstone_interpolation_weights_sum_eq_one`, and
  `Papers.arxiv_2511_10660.lidstoneProb_zero_eq_empiricalMLE`: general Lidstone smoothing
  $\hat{p}(a) = (c(a) + \mathrm{smooth}) / (m + \mathrm{smooth} |\mathcal{A}|)$, convex
  interpolation with the uniform distribution `(PMF.uniformFintype α).toProbDist`, and recovery of
  MLE at $\mathrm{smooth} = 0$.
* `Papers.arxiv_2511_10660.ktProb` and `Papers.arxiv_2511_10660.laplaceProb`:
  Krichevsky–Trofimov ($\mathrm{smooth} = 1/2$) and Laplace ($\mathrm{smooth} = 1$) estimators.
* `Papers.arxiv_2511_10660.lidstoneModel`, `Papers.arxiv_2511_10660.ktNaiveBayesModel`, and
  `Papers.arxiv_2511_10660.laplaceNaiveBayesModel`: training-free autoregressive sequence models
  defined by Lidstone, Krichevsky–Trofimov, and Laplace smoothing.

## Source correspondence

* Section 5.2 and Appendix A.4.1:
  `tokenCount`, `tokenCount_empty`, `sum_tokenCount_eq`, `sum_tokenCount_cast_eq`,
  `empiricalMLE`, `isProbDist_empiricalMLE`, `lidstoneProb`, `lidstoneProb_pos`,
  `sum_lidstoneProb_eq_one`, `isProbDist_lidstoneProb`, `lidstoneProb_eq_interpolation`,
  `lidstone_interpolation_weights_sum_eq_one`, `lidstoneProb_zero_eq_empiricalMLE`, `ktProb`,
  `ktProb_pos`, `isProbDist_ktProb`, `laplaceProb`, `laplaceProb_eq_lidstoneProb_one`,
  `laplaceProb_empty_eq_uniformDist`, `laplaceProb_pos`, `isProbDist_laplaceProb`,
  `lidstoneModel`, `ktNaiveBayesModel`, `laplaceNaiveBayesModel`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_10660

/-! ### Prefix Token Counts & Empirical MLE -/

section TokenCountAndMLE

/-- Prefix token count $c(a) = \sum_{k=0}^{m-1} \mathbb{I}(\mathrm{prefixSeq}_k = a)$ of symbol
$a$ in a length-$m$ prefix sequence (Section 5.2 `\label{eq:nb_prob}` and Appendix A.4.1
`\label{subsec:lidstone}`). -/
def tokenCount {α : Type*} [DecidableEq α] {m : ℕ} (prefixSeq : Fin m → α) (a : α) : ℕ :=
  (Finset.univ.filter (fun k : Fin m ↦ prefixSeq k = a)).card

theorem tokenCount_def {α : Type*} [DecidableEq α] {m : ℕ}
    (prefixSeq : Fin m → α) (a : α) :
    tokenCount prefixSeq a = (Finset.univ.filter (fun k : Fin m ↦ prefixSeq k = a)).card := by
  rfl

/-- An empty prefix has token count $0$ for every symbol $a$. -/
@[simp, grind =]
theorem tokenCount_empty {α : Type*} [DecidableEq α] (prefixSeq : Fin 0 → α) (a : α) :
    tokenCount prefixSeq a = 0 := by
  simp [tokenCount_def]

/-- The sum of token counts across all symbols in a finite alphabet equals the prefix length
$m$. -/
theorem sum_tokenCount_eq {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (prefixSeq : Fin m → α) :
    ∑ a : α, tokenCount prefixSeq a = m := by
  simp_rw [tokenCount_def, Finset.card_filter]
  rw [Finset.sum_comm]
  simp

/-- Real-valued form of `sum_tokenCount_eq`: the real-cast token counts across a finite alphabet
sum to $(m : \mathbb{R})$. -/
theorem sum_tokenCount_cast_eq {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (prefixSeq : Fin m → α) :
    ∑ a : α, (tokenCount prefixSeq a : ℝ) = (m : ℝ) := by
  rw [← Nat.cast_sum, sum_tokenCount_eq]

/-- Empirical maximum likelihood estimator $\hat{p}_{\mathrm{MLE}}(a) = c(a) / m$ on a prefix of
length $m$ (Appendix A.4.1 `\label{subsec:lidstone}`). -/
noncomputable def empiricalMLE {α : Type*} [DecidableEq α] {m : ℕ}
    (prefixSeq : Fin m → α) (a : α) : ℝ :=
  (tokenCount prefixSeq a : ℝ) / (m : ℝ)

theorem empiricalMLE_def {α : Type*} [DecidableEq α] {m : ℕ}
    (prefixSeq : Fin m → α) (a : α) :
    empiricalMLE prefixSeq a = (tokenCount prefixSeq a : ℝ) / (m : ℝ) := by
  rfl

/-- For any positive prefix length $m > 0$, the empirical MLE `empiricalMLE prefixSeq` is a
probability distribution on $\alpha$. -/
theorem isProbDist_empiricalMLE {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (hm : 0 < m) (prefixSeq : Fin m → α) :
    ProbabilityTheory.IsProbDist (empiricalMLE prefixSeq) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  refine ⟨fun a ↦ ?_, ?_⟩
  · rw [empiricalMLE_def]
    exact div_nonneg (Nat.cast_nonneg _) hm_pos.le
  · simp_rw [empiricalMLE_def, ← Finset.sum_div, sum_tokenCount_cast_eq]
    exact div_self hm_pos.ne'

end TokenCountAndMLE

/-! ### Lidstone, Krichevsky–Trofimov, and Laplace Smoothing -/

section SmoothingEstimators

/-- Lidstone smoothing estimator
$\hat{p}(a) = \frac{c(a) + \mathrm{smooth}}{m + \mathrm{smooth}\,|\mathcal{A}|}$ with smoothing
parameter $\mathrm{smooth}$ (Appendix A.4.1 `\label{subsec:lidstone}`). -/
noncomputable def lidstoneProb {α : Type*} [Fintype α] [DecidableEq α] (smooth : ℝ) {m : ℕ}
    (prefixSeq : Fin m → α) (a : α) : ℝ :=
  ((tokenCount prefixSeq a : ℝ) + smooth) / ((m : ℝ) + smooth * (Fintype.card α : ℝ))

theorem lidstoneProb_def {α : Type*} [Fintype α] [DecidableEq α] (smooth : ℝ) {m : ℕ}
    (prefixSeq : Fin m → α) (a : α) :
    lidstoneProb smooth prefixSeq a =
      ((tokenCount prefixSeq a : ℝ) + smooth) / ((m : ℝ) + smooth * (Fintype.card α : ℝ)) := by
  rfl

private lemma lidstone_denom_pos {α : Type*} [Fintype α] [Nonempty α]
    {smooth : ℝ} (hs : 0 < smooth) (m : ℕ) :
    0 < (m : ℝ) + smooth * (Fintype.card α : ℝ) := by
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  linarith [mul_pos hs hcard]

/-- On a nonempty finite alphabet, Lidstone smoothing with parameter $\mathrm{smooth} > 0$ assigns
strictly positive probability to every token. -/
theorem lidstoneProb_pos {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {smooth : ℝ} (hs : 0 < smooth) {m : ℕ} (prefixSeq : Fin m → α) (a : α) :
    0 < lidstoneProb smooth prefixSeq a := by
  rw [lidstoneProb_def]
  have hnum : 0 < (tokenCount prefixSeq a : ℝ) + smooth := by
    linarith [(Nat.cast_nonneg (tokenCount prefixSeq a) : (0 : ℝ) ≤ (tokenCount prefixSeq a : ℝ))]
  exact div_pos hnum (lidstone_denom_pos hs m)

/-- On a nonempty finite alphabet, Lidstone smoothing probabilities with $\mathrm{smooth} > 0$ sum
to $1$. -/
theorem sum_lidstoneProb_eq_one {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {smooth : ℝ} (hs : 0 < smooth) {m : ℕ} (prefixSeq : Fin m → α) :
    ∑ a : α, lidstoneProb smooth prefixSeq a = 1 := by
  simp_rw [lidstoneProb_def, ← Finset.sum_div, Finset.sum_add_distrib, sum_tokenCount_cast_eq,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm (Fintype.card α : ℝ) smooth]
  exact div_self (lidstone_denom_pos hs m).ne'

/-- On a nonempty finite alphabet, Lidstone smoothing with parameter $\mathrm{smooth} > 0$ defines
a probability distribution. -/
theorem isProbDist_lidstoneProb {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {smooth : ℝ} (hs : 0 < smooth) {m : ℕ} (prefixSeq : Fin m → α) :
    ProbabilityTheory.IsProbDist (lidstoneProb smooth prefixSeq) :=
  ⟨fun a ↦ (lidstoneProb_pos hs prefixSeq a).le, sum_lidstoneProb_eq_one hs prefixSeq⟩

/-- **Lidstone Interpolation Identity** (Appendix A.4.1 `\label{subsec:lidstone}`): for
$\mathrm{smooth} \ge 0$ and prefix length $m > 0$, Lidstone smoothing is the convex interpolation
between empirical MLE and the canonical uniform distribution `(PMF.uniformFintype α).toProbDist`. -/
theorem lidstoneProb_eq_interpolation {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (smooth : ℝ) (hs : 0 ≤ smooth) {m : ℕ} (hm : 0 < m) (prefixSeq : Fin m → α) (a : α) :
    lidstoneProb smooth prefixSeq a =
      ((m : ℝ) / ((m : ℝ) + smooth * (Fintype.card α : ℝ))) * empiricalMLE prefixSeq a +
        ((smooth * (Fintype.card α : ℝ)) / ((m : ℝ) + smooth * (Fintype.card α : ℝ))) *
          (PMF.uniformFintype α).toProbDist a := by
  rw [lidstoneProb_def, empiricalMLE_def, uniformFintype_toProbDist_apply]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have hden_pos : 0 < (m : ℝ) + smooth * (Fintype.card α : ℝ) := by nlinarith
  field_simp [hm_pos.ne', hcard_pos.ne', hden_pos.ne']

/-- The two convex interpolation weights in `lidstoneProb_eq_interpolation` sum to $1$
(Appendix A.4.1 `\label{subsec:lidstone}`). -/
theorem lidstone_interpolation_weights_sum_eq_one {α : Type*} [Fintype α] [Nonempty α]
    (smooth : ℝ) (hs : 0 ≤ smooth) {m : ℕ} (hm : 0 < m) :
    (m : ℝ) / ((m : ℝ) + smooth * (Fintype.card α : ℝ)) +
      (smooth * (Fintype.card α : ℝ)) / ((m : ℝ) + smooth * (Fintype.card α : ℝ)) = 1 := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hcard_pos : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  have hden_pos : 0 < (m : ℝ) + smooth * (Fintype.card α : ℝ) := by nlinarith
  rw [← add_div, div_self hden_pos.ne']

/-- At smoothing parameter $\mathrm{smooth} = 0$, Lidstone smoothing reduces to the unsmoothed
empirical MLE (Appendix A.4.1 `\label{subsec:lidstone}`). -/
@[simp, grind =]
theorem lidstoneProb_zero_eq_empiricalMLE {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (prefixSeq : Fin m → α) (a : α) :
    lidstoneProb 0 prefixSeq a = empiricalMLE prefixSeq a := by
  simp [lidstoneProb_def, empiricalMLE_def]

/-- Krichevsky–Trofimov (KT) probability estimator corresponding to Lidstone smoothing with
parameter $\mathrm{smooth} = 1/2$ (Appendix A.4.1 `\label{subsec:lidstone}`). -/
noncomputable def ktProb {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (prefixSeq : Fin m → α) (a : α) : ℝ :=
  lidstoneProb (1 / 2) prefixSeq a

theorem ktProb_def {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (prefixSeq : Fin m → α) (a : α) :
    ktProb prefixSeq a = lidstoneProb (1 / 2) prefixSeq a := by
  rfl

/-- On a nonempty finite alphabet, the Krichevsky–Trofimov estimator `ktProb prefixSeq` assigns
strictly positive probability to every symbol. -/
theorem ktProb_pos {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] {m : ℕ}
    (prefixSeq : Fin m → α) (a : α) :
    0 < ktProb prefixSeq a :=
  lidstoneProb_pos (α := α) (by norm_num) prefixSeq a

/-- On a nonempty finite alphabet, the Krichevsky–Trofimov estimator `ktProb prefixSeq` is a
probability distribution. -/
theorem isProbDist_ktProb {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] {m : ℕ}
    (prefixSeq : Fin m → α) :
    ProbabilityTheory.IsProbDist (ktProb prefixSeq) :=
  isProbDist_lidstoneProb (α := α) (by norm_num) prefixSeq

/-- Naive Bayes conditional probability with Laplace smoothing
$q(a \mid X_{<n}) = \frac{c(a) + 1}{m + |\mathcal{A}|}$ (Section 5.2 Eq. `\label{eq:nb_prob}` and
Appendix A.4.1 `\label{subsec:lidstone}`). -/
noncomputable def laplaceProb {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (prefixSeq : Fin m → α) (a : α) : ℝ :=
  ((tokenCount prefixSeq a : ℝ) + 1) / ((m : ℝ) + (Fintype.card α : ℝ))

theorem laplaceProb_def {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (prefixSeq : Fin m → α) (a : α) :
    laplaceProb prefixSeq a =
      ((tokenCount prefixSeq a : ℝ) + 1) / ((m : ℝ) + (Fintype.card α : ℝ)) := by
  rfl

/-- Laplace smoothing equals Lidstone smoothing with parameter $\mathrm{smooth} = 1$ (Appendix
A.4.1 `\label{subsec:lidstone}`). -/
theorem laplaceProb_eq_lidstoneProb_one {α : Type*} [Fintype α] [DecidableEq α] {m : ℕ}
    (prefixSeq : Fin m → α) (a : α) :
    laplaceProb prefixSeq a = lidstoneProb 1 prefixSeq a := by
  simp [laplaceProb_def, lidstoneProb_def]

/-- On an empty prefix ($m = 0$), Laplace smoothing coincides with the uniform distribution
`(PMF.uniformFintype α).toProbDist`. -/
theorem laplaceProb_empty_eq_uniformDist {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    (prefixSeq : Fin 0 → α) (a : α) :
    laplaceProb prefixSeq a = (PMF.uniformFintype α).toProbDist a := by
  simp [laplaceProb_def]

/-- On a nonempty finite alphabet, `laplaceProb prefixSeq` assigns strictly positive probability to
every symbol. -/
theorem laplaceProb_pos {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {m : ℕ} (prefixSeq : Fin m → α) (a : α) :
    0 < laplaceProb prefixSeq a := by
  rw [laplaceProb_eq_lidstoneProb_one]
  exact lidstoneProb_pos one_pos prefixSeq a

/-- On a nonempty finite alphabet, `laplaceProb prefixSeq` is a probability distribution. -/
theorem isProbDist_laplaceProb {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {m : ℕ} (prefixSeq : Fin m → α) :
    ProbabilityTheory.IsProbDist (laplaceProb prefixSeq) := by
  have h := isProbDist_lidstoneProb (α := α) (smooth := 1) one_pos prefixSeq
  simpa [← laplaceProb_eq_lidstoneProb_one] using h

end SmoothingEstimators

/-! ### Autoregressive Naive Bayes Models -/

section NaiveBayesModels

/-- Autoregressive Naive Bayes sequence model of horizon $n$ with Lidstone smoothing parameter
$\mathrm{smooth} > 0$ (Appendix A.4.1 `\label{subsec:lidstone}`). -/
noncomputable def lidstoneModel (α : Type*) [Fintype α] [Nonempty α] [DecidableEq α] (n : ℕ)
    (smooth : ℝ) (hs : 0 < smooth) : AutoregressiveModel α n where
  condProb _ pre a := lidstoneProb smooth pre a
  condProb_pos _ pre a := lidstoneProb_pos hs pre a
  sum_condProb _ pre := sum_lidstoneProb_eq_one hs pre

@[simp, grind =]
theorem lidstoneModel_condProb {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] {n : ℕ}
    (smooth : ℝ) (hs : 0 < smooth) (i : Fin n) (prefixSeq : Fin i.val → α) (a : α) :
    (lidstoneModel α n smooth hs).condProb i prefixSeq a = lidstoneProb smooth prefixSeq a := by
  rfl

/-- Autoregressive Naive Bayes sequence model of horizon $n$ using the Krichevsky–Trofimov
estimator ($\mathrm{smooth} = 1/2$; Appendix A.4.1 `\label{subsec:lidstone}`). -/
noncomputable def ktNaiveBayesModel (α : Type*) [Fintype α] [Nonempty α] [DecidableEq α] (n : ℕ) :
    AutoregressiveModel α n where
  condProb _ pre a := ktProb pre a
  condProb_pos _ pre a := ktProb_pos pre a
  sum_condProb _ pre := (isProbDist_ktProb pre).sum_eq_one

@[simp, grind =]
theorem ktNaiveBayesModel_condProb {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α] {n : ℕ}
    (i : Fin n) (prefixSeq : Fin i.val → α) (a : α) :
    (ktNaiveBayesModel α n).condProb i prefixSeq a = ktProb prefixSeq a := by
  rfl

/-- Autoregressive Naive Bayes sequence model of horizon $n$ with Laplace smoothing
($\mathrm{smooth} = 1$; Section 5.2 Eq. `\label{eq:nb_prob}`). -/
noncomputable def laplaceNaiveBayesModel (α : Type*) [Fintype α] [Nonempty α] [DecidableEq α]
    (n : ℕ) : AutoregressiveModel α n where
  condProb _ pre a := laplaceProb pre a
  condProb_pos _ pre a := laplaceProb_pos pre a
  sum_condProb _ pre := (isProbDist_laplaceProb pre).sum_eq_one

@[simp, grind =]
theorem laplaceNaiveBayesModel_condProb {α : Type*} [Fintype α] [Nonempty α] [DecidableEq α]
    {n : ℕ} (i : Fin n) (prefixSeq : Fin i.val → α) (a : α) :
    (laplaceNaiveBayesModel α n).condProb i prefixSeq a = laplaceProb prefixSeq a := by
  rfl

end NaiveBayesModels

end Papers.arxiv_2511_10660
