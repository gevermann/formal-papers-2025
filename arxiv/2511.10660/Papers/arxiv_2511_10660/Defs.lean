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

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.InformationTheory.SourceCoding.ArithmeticCoding
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.BigOperators

/-!
# Foundational Definitions for Weighted Product of Experts Compression

This module formalizes the foundational entropy functionals, prediction–compression code-length
theorems, and finite-horizon autoregressive sequence models from Section 4 ("Background") and
Appendix A.2 of *Test-Time Steering for Lossless Text Compression via Weighted Product of Experts*
(Zhang et al., `arXiv:2511.10660v1`).

All finite categorical distributions and simplex expert weight vectors reuse
`ProbabilityTheory.IsProbDist`, `ProbabilityTheory.binaryPrior`, and `PMF.uniformFintype` from
`PaperLib`. Entropy and source coding bounds reuse `InformationTheory.pmfShannonEntropy`,
`InformationTheory.pmfCrossEntropy`, `InformationTheory.pmfEntropyBase`,
`InformationTheory.IsPrefixFreeCode`, `InformationTheory.IsUniquelyDecodableCode`,
`InformationTheory.exists_isPrefixFreeCode_dyadic_bounds`, and `InformationTheory.CausalSource`.

## Main declarations

* `Papers.arxiv_2511_10660.crossEntropy` and `Papers.arxiv_2511_10660.shannonEntropy`:
  discrete cross-entropy $H(p, q) = -\sum_x p(x) \log q(x)$ and Shannon entropy
  $H(p) = H(p, p)$ in nats, together with exact bridges to `InformationTheory.pmfCrossEntropy`
  and `InformationTheory.pmfShannonEntropyReal`.
* `Papers.arxiv_2511_10660.crossEntropyBits` and `Papers.arxiv_2511_10660.shannonEntropyBits`:
  base-2 cross-entropy $H_2(p, q) = H(p, q) / \log 2$ and Shannon entropy
  $H_2(p) = \text{pmfEntropyBase}\,2\,p$ in bits.
* `Papers.arxiv_2511_10660.shannonEntropy_le_crossEntropy` and
  `Papers.arxiv_2511_10660.crossEntropy_eq_shannonEntropy_iff`: Gibbs' inequality
  $H(p) \le H(p, q)$ with equality if and only if $p = q$, derived from
  `InformationTheory.pmfShannonEntropy_le_pmfCrossEntropy` and
  `InformationTheory.pmfCrossEntropy_eq_pmfShannonEntropy_iff`.
* `Papers.arxiv_2511_10660.shannonEntropyBits_le_expectedCodeLength_of_isUniquelyDecodableCode`
  and `Papers.arxiv_2511_10660.exists_isPrefixFreeCode_crossEntropyBits_bounds`: genuine
  binary source-coding prediction–compression bounds
  $H_2(p) \le H_2(p, q) \le \mathbb{E}_p[|c(X)|] < H_2(p, q) + 2$ from Section 4.
* `Papers.arxiv_2511_10660.seqPrefix`, `Papers.arxiv_2511_10660.AutoregressiveModel`,
  `Papers.arxiv_2511_10660.AutoregressiveModel.toCausalSource`,
  `Papers.arxiv_2511_10660.AutoregressiveModel.seqProb`,
  `Papers.arxiv_2511_10660.AutoregressiveModel.sum_seqProb_eq_one`, and
  `Papers.arxiv_2511_10660.crossEntropy_seqProb_eq`: finite-horizon autoregressive sequence
  models, bridge to `InformationTheory.CausalSource`, chain-rule normalization, and sequential
  cross-entropy expansion.

## Source correspondence

* Section 4, paragraph *Equivalence between Prediction and Compression*: `crossEntropy`,
  `shannonEntropy`, `crossEntropyBits`, `shannonEntropyBits`, `shannonEntropy_le_crossEntropy`,
  `crossEntropy_eq_shannonEntropy_iff`, `shannonEntropyBits_le_crossEntropyBits`,
  `crossEntropyBits_eq_shannonEntropyBits_iff`,
  `shannonEntropyBits_le_expectedCodeLength_of_isUniquelyDecodableCode`,
  `exists_isPrefixFreeCode_crossEntropyBits_bounds`.
* Section 4 and Appendix A.2 (`\label{eq:chain_rule_k}`,
  Eq. (4)–(5)): `seqPrefix`, `AutoregressiveModel`, `AutoregressiveModel.toCausalSource`,
  `AutoregressiveModel.seqProb`, `AutoregressiveModel.sum_seqProb_eq_one`,
  `AutoregressiveModel.log_seqProb_eq_sum`, `crossEntropy_seqProb_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_10660

/-! ### Simplex Weight Helpers & Uniform Distribution Helpers -/

section DistHelpers

/-- On a nonempty finite alphabet $\alpha$, the canonical uniform probability distribution
`(PMF.uniformFintype α).toProbDist` evaluates to $1 / |\alpha|$ at every symbol. -/
theorem uniformFintype_toProbDist_apply {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    (PMF.uniformFintype α).toProbDist a = 1 / (Fintype.card α : ℝ) := by
  rw [PMF.toProbDist_apply, PMF.uniformFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    one_div]

/-- Every coordinate of `(PMF.uniformFintype α).toProbDist` is strictly positive. -/
theorem uniformFintype_toProbDist_pos {α : Type*} [Fintype α] [Nonempty α] (a : α) :
    0 < (PMF.uniformFintype α).toProbDist a := by
  rw [uniformFintype_toProbDist_apply]
  have hcard : (0 : ℝ) < (Fintype.card α : ℝ) := by exact_mod_cast Fintype.card_pos
  exact div_pos one_pos hcard

/-- If a simplex weight vector $w$ on a finite index set $\iota$ assigns weight $1$ to $k_0$,
it assigns weight $0$ to every $k \ne k_0$. -/
theorem eq_zero_of_isProbDist_of_eq_one {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ProbabilityTheory.IsProbDist w) {k₀ k : ι} (hk₀ : w k₀ = 1) (hk : k ≠ k₀) :
    w k = 0 := by
  classical
  have hle : w k + w k₀ ≤ ∑ i : ι, w i := by
    have hpair : ({k, k₀} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_pair : ∑ i ∈ ({k, k₀} : Finset ι), w i = w k + w k₀ := Finset.sum_pair hk
    rw [← hsum_pair]
    exact Finset.sum_le_sum_of_subset_of_nonneg hpair (fun i _ _ ↦ hw.nonneg i)
  linarith [hw.nonneg k, hw.sum_eq_one, hk₀]

/-- A simplex weight vector $w$ assigning weight $1$ to $k_0$ equals `Pi.single k₀ 1`. -/
theorem eq_pi_single_of_isProbDist_of_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w : ι → ℝ} (hw : ProbabilityTheory.IsProbDist w) {k₀ : ι} (hk₀ : w k₀ = 1) :
    w = Pi.single k₀ (1 : ℝ) := by
  ext k
  by_cases h : k = k₀
  · subst h
    simp [hk₀]
  · simp [h, eq_zero_of_isProbDist_of_eq_one hw hk₀ h]

end DistHelpers

/-! ### Cross-Entropy, Shannon Entropy, Gibbs' Inequality & Source Coding Bounds -/

section Entropy

variable {β : Type*} [Fintype β]

/-- The cross-entropy $H(p, q) = -\sum_{x \in \beta} p(x) \log q(x)$ (in nats) between two
distributions $p$ and $q$ over a finite alphabet $\beta$ (Section 4). -/
noncomputable def crossEntropy (p q : β → ℝ) : ℝ :=
  -∑ x : β, p x * Real.log (q x)

theorem crossEntropy_def (p q : β → ℝ) :
    crossEntropy p q = -∑ x : β, p x * Real.log (q x) := by
  rfl

/-- Cross-entropy expressed by pushing the negation inside the sum:
$H(p, q) = \sum_x p(x) (-\log q(x))$. -/
theorem crossEntropy_eq_sum_neg (p q : β → ℝ) :
    crossEntropy p q = ∑ x : β, p x * (-Real.log (q x)) := by
  simp [crossEntropy_def, mul_neg, Finset.sum_neg_distrib]

/-- The cross-entropy between a probability distribution $p$ and a strictly positive probability
distribution $q$ is non-negative. -/
theorem crossEntropy_nonneg {p q : β → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hq : ProbabilityTheory.IsProbDist q) (hq_pos : ∀ x, 0 < q x) :
    0 ≤ crossEntropy p q := by
  rw [crossEntropy_eq_sum_neg]
  refine Finset.sum_nonneg (fun x _ ↦ ?_)
  have hlog : Real.log (q x) ≤ 0 := Real.log_nonpos (hq_pos x).le (hq.le_one x)
  exact mul_nonneg (hp.nonneg x) (neg_nonneg.mpr hlog)

/-- Bridge to `PaperLib`: for a probability distribution $p$ and strictly positive probability
distribution $q$, `InformationTheory.pmfCrossEntropy hp.toPMF hq.toPMF` equals
`ENNReal.ofReal (crossEntropy p q)`. -/
theorem pmfCrossEntropy_toPMF_eq_ofReal {p q : β → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hq : ProbabilityTheory.IsProbDist q) (hq_pos : ∀ x, 0 < q x) :
    InformationTheory.pmfCrossEntropy hp.toPMF hq.toPMF = ENNReal.ofReal (crossEntropy p q) := by
  have hsub : hp.toPMF.support ⊆ hq.toPMF.support := by
    intro x _
    rw [PMF.mem_support_iff, hq.toPMF_apply]
    exact (ENNReal.ofReal_pos.mpr (hq_pos x)).ne'
  rw [InformationTheory.pmfCrossEntropy_fintype hsub]
  congr 1
  simp only [hp.toReal_toPMF_apply, hq.toReal_toPMF_apply, neg_mul]
  simp [crossEntropy_def, Finset.sum_neg_distrib]

/-- Real-valued bridge to `PaperLib`:
`(InformationTheory.pmfCrossEntropy hp.toPMF hq.toPMF).toReal` equals `crossEntropy p q`. -/
theorem toReal_pmfCrossEntropy_toPMF {p q : β → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hq : ProbabilityTheory.IsProbDist q) (hq_pos : ∀ x, 0 < q x) :
    (InformationTheory.pmfCrossEntropy hp.toPMF hq.toPMF).toReal = crossEntropy p q := by
  rw [pmfCrossEntropy_toPMF_eq_ofReal hp hq hq_pos,
    ENNReal.toReal_ofReal (crossEntropy_nonneg hp hq hq_pos)]

/-- The Shannon entropy $H(p) = H(p, p) = -\sum_{x \in \beta} p(x) \log p(x)$ (in nats) of a
distribution $p$ over a finite alphabet $\beta$ (Section 4). -/
noncomputable def shannonEntropy (p : β → ℝ) : ℝ :=
  crossEntropy p p

theorem shannonEntropy_def (p : β → ℝ) :
    shannonEntropy p = crossEntropy p p := by
  rfl

/-- Bridge to `PaperLib`: for any `hp : ProbabilityTheory.IsProbDist p`,
`InformationTheory.pmfShannonEntropyReal hp.toPMF` equals `shannonEntropy p`. -/
theorem pmfShannonEntropyReal_toPMF_eq {p : β → ℝ} (hp : ProbabilityTheory.IsProbDist p) :
    InformationTheory.pmfShannonEntropyReal hp.toPMF = shannonEntropy p := by
  rw [InformationTheory.pmfShannonEntropyReal_def, shannonEntropy_def, crossEntropy_def,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [hp.toReal_toPMF_apply, Real.negMulLog_def]
  ring

/-- The Shannon entropy of any probability distribution is non-negative. -/
theorem shannonEntropy_nonneg {p : β → ℝ} (hp : ProbabilityTheory.IsProbDist p) :
    0 ≤ shannonEntropy p := by
  rw [← pmfShannonEntropyReal_toPMF_eq hp]
  exact InformationTheory.pmfShannonEntropyReal_nonneg hp.toPMF

/-- **Gibbs' inequality** (Section 4): for any probability distribution $p$ and strictly positive
probability distribution $q$, the Shannon entropy $H(p)$ is at most the cross-entropy $H(p, q)$,
derived directly from `InformationTheory.pmfShannonEntropy_le_pmfCrossEntropy`. -/
theorem shannonEntropy_le_crossEntropy {p q : β → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hq : ProbabilityTheory.IsProbDist q) (hq_pos : ∀ x, 0 < q x) :
    shannonEntropy p ≤ crossEntropy p q := by
  have hle := InformationTheory.pmfShannonEntropy_le_pmfCrossEntropy hp.toPMF hq.toPMF
  rw [InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal hp.toPMF,
    pmfShannonEntropyReal_toPMF_eq hp, pmfCrossEntropy_toPMF_eq_ofReal hp hq hq_pos] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (crossEntropy_nonneg hp hq hq_pos)).mp hle

/-- **Equality in Gibbs' inequality** (Section 4): the cross-entropy $H(p, q)$ equals the Shannon
entropy $H(p)$ if and only if $p = q$, derived from
`InformationTheory.pmfCrossEntropy_eq_pmfShannonEntropy_iff`. -/
theorem crossEntropy_eq_shannonEntropy_iff {p q : β → ℝ} (hp : ProbabilityTheory.IsProbDist p)
    (hq : ProbabilityTheory.IsProbDist q) (hq_pos : ∀ x, 0 < q x) :
    crossEntropy p q = shannonEntropy p ↔ p = q := by
  have hfin : InformationTheory.pmfShannonEntropy hp.toPMF ≠ ⊤ := by
    rw [InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal hp.toPMF]
    exact ENNReal.ofReal_ne_top
  have heq := InformationTheory.pmfCrossEntropy_eq_pmfShannonEntropy_iff (q := hq.toPMF) hfin
  rw [InformationTheory.pmfShannonEntropy_eq_ofReal_pmfShannonEntropyReal hp.toPMF,
    pmfShannonEntropyReal_toPMF_eq hp, pmfCrossEntropy_toPMF_eq_ofReal hp hq hq_pos,
    ENNReal.ofReal_eq_ofReal_iff (crossEntropy_nonneg hp hq hq_pos)
      (shannonEntropy_nonneg hp)] at heq
  refine heq.trans ⟨fun hpmf ↦ ?_, fun h ↦ by subst h; rfl⟩
  have hprob := congrArg PMF.toProbDist hpmf
  rwa [hp.toProbDist_toPMF, hq.toProbDist_toPMF] at hprob

/-- Base-2 cross-entropy $H_2(p, q) = H(p, q) / \log 2$ in bits (Section 4). -/
noncomputable def crossEntropyBits (p q : β → ℝ) : ℝ :=
  crossEntropy p q / Real.log 2

theorem crossEntropyBits_def (p q : β → ℝ) :
    crossEntropyBits p q = crossEntropy p q / Real.log 2 := by
  rfl

/-- Base-2 cross-entropy expressed directly in terms of `-Real.logb 2 (q x)`. -/
theorem crossEntropyBits_eq_sum_neg_logb (p q : β → ℝ) :
    crossEntropyBits p q = ∑ x : β, p x * (-Real.logb 2 (q x)) := by
  rw [crossEntropyBits_def, crossEntropy_eq_sum_neg, Finset.sum_div]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [Real.logb]
  ring

/-- Base-2 Shannon entropy $H_2(p) = H(p) / \log 2$ in bits (Section 4). -/
noncomputable def shannonEntropyBits (p : β → ℝ) : ℝ :=
  crossEntropyBits p p

theorem shannonEntropyBits_def (p : β → ℝ) :
    shannonEntropyBits p = crossEntropyBits p p := by
  rfl

/-- Bridge to `PaperLib`: `InformationTheory.pmfEntropyBase 2 hp.toPMF` equals
`shannonEntropyBits p`. -/
theorem pmfEntropyBase_two_toPMF_eq {p : β → ℝ} (hp : ProbabilityTheory.IsProbDist p) :
    InformationTheory.pmfEntropyBase 2 hp.toPMF = shannonEntropyBits p := by
  rw [InformationTheory.pmfEntropyBase_def, shannonEntropyBits_def, crossEntropyBits_def,
    ← shannonEntropy_def, ← pmfShannonEntropyReal_toPMF_eq hp,
    InformationTheory.pmfShannonEntropyReal_def]
  simp

/-- Base-2 Gibbs' inequality: $H_2(p) \le H_2(p, q)$. -/
theorem shannonEntropyBits_le_crossEntropyBits {p q : β → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (hq_pos : ∀ x, 0 < q x) :
    shannonEntropyBits p ≤ crossEntropyBits p q := by
  rw [shannonEntropyBits_def, crossEntropyBits_def, crossEntropyBits_def, ← shannonEntropy_def]
  exact div_le_div_of_nonneg_right (shannonEntropy_le_crossEntropy hp hq hq_pos)
    (Real.log_pos one_lt_two).le

/-- Base-2 Gibbs' equality characterization: $H_2(p, q) = H_2(p) \iff p = q$. -/
theorem crossEntropyBits_eq_shannonEntropyBits_iff {p q : β → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (hq_pos : ∀ x, 0 < q x) :
    crossEntropyBits p q = shannonEntropyBits p ↔ p = q := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [shannonEntropyBits_def, crossEntropyBits_def, crossEntropyBits_def, ← shannonEntropy_def,
    div_left_inj₀ hlog2]
  exact crossEntropy_eq_shannonEntropy_iff hp hq hq_pos

/-- **Source Coding Lower Bound (Section 4)**: for any binary uniquely decodable code
$c : \beta \to \mathrm{List}\,\mathrm{Bool}$, the expected code length under $p$ is at least the
Shannon entropy $H_2(p)$ in bits. -/
theorem shannonEntropyBits_le_expectedCodeLength_of_isUniquelyDecodableCode
    {p : β → ℝ} (hp : ProbabilityTheory.IsProbDist p) {c : β → List Bool}
    (hc : InformationTheory.IsUniquelyDecodableCode c) :
    shannonEntropyBits p ≤
      InformationTheory.expectedCodeLength hp.toPMF (fun x ↦ (c x).length) := by
  rw [← pmfEntropyBase_two_toPMF_eq hp]
  have hcard : 2 ≤ Fintype.card Bool := by simp
  simpa [Fintype.card_bool] using hc.pmfEntropyBase_le_expectedCodeLength hcard hp.toPMF

/-- **Prefix-Free Source Coding Lower Bound (Section 4)**: for any binary prefix-free code
$c : \beta \to \mathrm{List}\,\mathrm{Bool}$, the expected code length under $p$ is at least the
Shannon entropy $H_2(p)$ in bits. -/
theorem shannonEntropyBits_le_expectedCodeLength_of_isPrefixFreeCode
    {p : β → ℝ} (hp : ProbabilityTheory.IsProbDist p) {c : β → List Bool}
    (hc : InformationTheory.IsPrefixFreeCode c) :
    shannonEntropyBits p ≤
      InformationTheory.expectedCodeLength hp.toPMF (fun x ↦ (c x).length) := by
  rw [← pmfEntropyBase_two_toPMF_eq hp]
  have hcard : 2 ≤ Fintype.card Bool := by simp
  simpa [Fintype.card_bool] using hc.pmfEntropyBase_le_expectedCodeLength hcard hp.toPMF

/-- **Equivalence between Prediction and Compression (Section 4)**: for any data probability
distribution $p$ and strictly positive model distribution $q$ on a finite alphabet $\beta$, there
exists a binary prefix-free code $c : \beta \to \mathrm{List}\,\mathrm{Bool}$ (constructed via
Shannon–Fano–Elias dyadic coding from $q$) whose expected code length
$L = \mathbb{E}_p[|c(X)|]$ satisfies
$$H_2(p) \le H_2(p, q) \le L < H_2(p, q) + 2.$$
Moreover, when $q = p$, the bound specializes to $H_2(p) \le L < H_2(p) + 2$. -/
theorem exists_isPrefixFreeCode_crossEntropyBits_bounds {p q : β → ℝ}
    (hp : ProbabilityTheory.IsProbDist p) (hq : ProbabilityTheory.IsProbDist q)
    (hq_pos : ∀ x, 0 < q x) :
    ∃ c : β → List Bool,
      InformationTheory.IsPrefixFreeCode c ∧
      shannonEntropyBits p ≤ crossEntropyBits p q ∧
      crossEntropyBits p q ≤
        InformationTheory.expectedCodeLength hp.toPMF (fun x ↦ (c x).length) ∧
      InformationTheory.expectedCodeLength hp.toPMF (fun x ↦ (c x).length) <
        crossEntropyBits p q + 2 := by
  have hq_ne : ∀ x : β, hq.toPMF x ≠ 0 := by
    intro x
    rw [hq.toPMF_apply]
    exact ENNReal.ofReal_pos.mpr (hq_pos x) |>.ne'
  obtain ⟨c, hpf, hlen, hpt, _, _⟩ :=
    PaperLib.InformationTheory.exists_isPrefixFreeCode_dyadic_bounds hq_ne
  refine ⟨c, hpf, shannonEntropyBits_le_crossEntropyBits hp hq hq_pos, ?_, ?_⟩
  · rw [InformationTheory.expectedCodeLength_def, crossEntropyBits_eq_sum_neg_logb]
    refine Finset.sum_le_sum (fun x _ ↦ ?_)
    rw [hp.toReal_toPMF_apply]
    refine mul_le_mul_of_nonneg_left ?_ (hp.nonneg x)
    rw [hlen x, PaperLib.InformationTheory.shannonFanoEliasLength_of_ne_zero (hq_ne x),
      hq.toReal_toPMF_apply]
    have hceil : -Real.logb 2 (q x) ≤ (⌈-Real.logb 2 (q x)⌉₊ : ℝ) := Nat.le_ceil _
    push_cast
    linarith
  · obtain ⟨x₀, hx₀⟩ := hp.exists_pos
    rw [InformationTheory.expectedCodeLength_def]
    have hsum_lt :
        ∑ x : β, (hp.toPMF x).toReal * ((c x).length : ℝ) <
          ∑ x : β, p x * (-Real.logb 2 (q x) + 2) := by
      simp_rw [hp.toReal_toPMF_apply]
      refine Finset.sum_lt_sum (fun x _ ↦ ?_) ⟨x₀, Finset.mem_univ x₀, ?_⟩
      · have hle : ((c x).length : ℝ) ≤ -Real.logb 2 (q x) + 2 := by
          have := hpt x
          rw [hq.toReal_toPMF_apply] at this
          exact this.le
        exact mul_le_mul_of_nonneg_left hle (hp.nonneg x)
      · have hlt := hpt x₀
        rw [hq.toReal_toPMF_apply] at hlt
        exact mul_lt_mul_of_pos_left hlt hx₀
    have hrhs : ∑ x : β, p x * (-Real.logb 2 (q x) + 2) = crossEntropyBits p q + 2 := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← crossEntropyBits_eq_sum_neg_logb,
        ← Finset.sum_mul, hp.sum_eq_one, one_mul]
    exact hsum_lt.trans_eq hrhs

end Entropy

/-! ### Autoregressive Sequence Models, CausalSource Bridge & Chain Rule -/

section Autoregressive

variable {α : Type*}

/-- The prefix $x_{<i} = (x_0, \dots, x_{i-1})$ of a length-$n$ sequence
$x : \mathrm{Fin}\,n \to \alpha$ before step $i : \mathrm{Fin}\,n$. -/
def seqPrefix {n : ℕ} (i : Fin n) (x : Fin n → α) : Fin i.val → α :=
  fun t ↦ x (Fin.castLE i.isLt.le t)

theorem seqPrefix_def {n : ℕ} (i : Fin n) (x : Fin n → α) :
    seqPrefix i x = fun t ↦ x (Fin.castLE i.isLt.le t) := by
  rfl

@[simp, grind =]
theorem seqPrefix_apply {n : ℕ} (i : Fin n) (x : Fin n → α) (t : Fin i.val) :
    seqPrefix i x t = x (Fin.castLE i.isLt.le t) := by
  rfl

/-- An autoregressive sequence model over a finite vocabulary $\alpha$ of horizon $n$, assigning
a strictly positive conditional categorical distribution $p_\theta(x_i \mid x_{<i})$ at each
step $i \in \{0, \dots, n - 1\}$ given any prefix $x_{<i}$ (Section 4). -/
@[ext]
structure AutoregressiveModel (α : Type*) [Fintype α] (n : ℕ) where
  /-- Conditional probability $p_\theta(X_i = a \mid X_{<i} = \mathrm{prefixSeq})$ at step $i$. -/
  condProb : (i : Fin n) → (Fin i.val → α) → α → ℝ
  /-- Every conditional token probability is strictly positive. -/
  condProb_pos : ∀ i prefixSeq a, 0 < condProb i prefixSeq a
  /-- At each step $i$ and prefix $x_{<i}$, the conditional token probabilities sum to $1$. -/
  sum_condProb : ∀ i prefixSeq, ∑ a : α, condProb i prefixSeq a = 1

namespace AutoregressiveModel

section Basic

variable [Fintype α] {n : ℕ}

/-- Each conditional token distribution of an autoregressive model is a probability distribution. -/
theorem isProbDist_condProb (M : AutoregressiveModel α n)
    (i : Fin n) (prefixSeq : Fin i.val → α) :
    ProbabilityTheory.IsProbDist (M.condProb i prefixSeq) :=
  ⟨fun a ↦ (M.condProb_pos i prefixSeq a).le, M.sum_condProb i prefixSeq⟩

/-- Every conditional token probability of an autoregressive model is non-negative. -/
theorem condProb_nonneg (M : AutoregressiveModel α n)
    (i : Fin n) (prefixSeq : Fin i.val → α) (a : α) :
    0 ≤ M.condProb i prefixSeq a :=
  (M.condProb_pos i prefixSeq a).le

/-- Every conditional token probability of an autoregressive model is at most $1$. -/
theorem condProb_le_one (M : AutoregressiveModel α n)
    (i : Fin n) (prefixSeq : Fin i.val → α) (a : α) :
    M.condProb i prefixSeq a ≤ 1 :=
  (M.isProbDist_condProb i prefixSeq).le_one a

/-- Every conditional token probability of an autoregressive model is non-zero. -/
theorem condProb_ne_zero (M : AutoregressiveModel α n)
    (i : Fin n) (prefixSeq : Fin i.val → α) (a : α) :
    M.condProb i prefixSeq a ≠ 0 :=
  (M.condProb_pos i prefixSeq a).ne'

/-- Memoryless (i.i.d.) autoregressive model of horizon $n$ induced by a single strictly positive
probability distribution $p$ on $\alpha$. -/
def ofPosProbDist (n : ℕ) (p : α → ℝ) (hp : ProbabilityTheory.IsProbDist p)
    (hpos : ∀ a, 0 < p a) :
    AutoregressiveModel α n where
  condProb _ _ := p
  condProb_pos _ _ := hpos
  sum_condProb _ _ := hp.sum_eq_one

@[simp, grind =]
theorem ofPosProbDist_condProb (n : ℕ) (p : α → ℝ) (hp : ProbabilityTheory.IsProbDist p)
    (hpos : ∀ a, 0 < p a) (i : Fin n) (prefixSeq : Fin i.val → α) (a : α) :
    (ofPosProbDist n p hp hpos).condProb i prefixSeq a = p a := by
  rfl

end Basic

/-- The uniform autoregressive model of horizon $n$ over a nonempty finite vocabulary $\alpha$,
assigning conditional probability $1 / |\alpha|$ to every token at every step. -/
noncomputable def uniformAutoregressiveModel (α : Type*) [Fintype α] [Nonempty α] (n : ℕ) :
    AutoregressiveModel α n :=
  ofPosProbDist n (PMF.uniformFintype α).toProbDist
    (PMF.isProbDist_toProbDist (PMF.uniformFintype α))
    uniformFintype_toProbDist_pos

section SeqProb

variable [Fintype α] {n : ℕ}

@[simp, grind =]
theorem uniformAutoregressiveModel_condProb [Nonempty α]
    (i : Fin n) (prefixSeq : Fin i.val → α) (a : α) :
    (uniformAutoregressiveModel α n).condProb i prefixSeq a = 1 / (Fintype.card α : ℝ) :=
  uniformFintype_toProbDist_apply a

/-- View an autoregressive model `M : AutoregressiveModel α n` over a nonempty alphabet as a
`PaperLib` `InformationTheory.CausalSource α`, matching `M.condProb` for prefixes of length
`< n` and falling back to `PMF.uniformFintype α` beyond horizon $n$. -/
noncomputable def toCausalSource [Nonempty α] (M : AutoregressiveModel α n) :
    PaperLib.InformationTheory.CausalSource α :=
  fun ctx ↦
    if h : ctx.length < n then
      (M.isProbDist_condProb ⟨ctx.length, h⟩ (fun j ↦ ctx.get ⟨j.1, j.2⟩)).toPMF
    else
      PMF.uniformFintype α

theorem toCausalSource_apply_lt [Nonempty α] (M : AutoregressiveModel α n)
    {ctx : List α} (h : ctx.length < n) :
    M.toCausalSource ctx =
      (M.isProbDist_condProb ⟨ctx.length, h⟩ (fun j ↦ ctx.get ⟨j.1, j.2⟩)).toPMF := by
  simp [toCausalSource, h]

/-- Joint sequence probability $p_\theta(x_{<n+1}) = \prod_{i=1}^n p_\theta(x_i \mid x_{<i})$
defined by the autoregressive chain rule (Section 4 and Appendix A.2, Eq. (4)
`\label{eq:chain_rule_k}`). -/
def seqProb (M : AutoregressiveModel α n) (x : Fin n → α) : ℝ :=
  ∏ i : Fin n, M.condProb i (seqPrefix i x) (x i)

theorem seqProb_def (M : AutoregressiveModel α n) (x : Fin n → α) :
    M.seqProb x = ∏ i : Fin n, M.condProb i (seqPrefix i x) (x i) := by
  rfl

private lemma condProb_toCausalSource_seqPrefix [Nonempty α] (M : AutoregressiveModel α n)
    (x : Fin n → α) (i : Fin n) :
    (M.toCausalSource (PaperLib.InformationTheory.seqPrefix x i) (x i)).toReal =
      M.condProb i (seqPrefix i x) (x i) := by
  have hlen : (PaperLib.InformationTheory.seqPrefix x i).length < n := by
    rw [PaperLib.InformationTheory.length_seqPrefix]
    exact i.isLt
  rw [toCausalSource_apply_lt M hlen, ProbabilityTheory.IsProbDist.toReal_toPMF_apply]
  have hcast : ∀ {k : ℕ} (hk : k < n) (hk_eq : k = i.1) (f : Fin k → α),
      (∀ j : Fin k, f j = x ⟨j.1, Nat.lt_trans j.2 hk⟩) →
      M.condProb ⟨k, hk⟩ f (x i) = M.condProb i (seqPrefix i x) (x i) := by
    intro k hk hk_eq f hf
    subst hk_eq
    have heqf : f = seqPrefix i x := by
      ext t
      exact hf t
    subst heqf
    rfl
  refine hcast hlen (PaperLib.InformationTheory.length_seqPrefix x i) _ (fun j ↦ ?_)
  simp [PaperLib.InformationTheory.seqPrefix_def]

/-- Compatibility with `InformationTheory.CausalSource.seqPMF`: for any `[Nonempty α]`,
`(M.toCausalSource.seqPMF n x).toReal` equals `M.seqProb x`. -/
theorem toReal_seqPMF_toCausalSource [Nonempty α] (M : AutoregressiveModel α n) (x : Fin n → α) :
    (M.toCausalSource.seqPMF n x).toReal = M.seqProb x := by
  rw [PaperLib.InformationTheory.CausalSource.toReal_seqPMF_apply, seqProb_def]
  exact Finset.prod_congr rfl (fun i _ ↦ condProb_toCausalSource_seqPrefix M x i)

/-- Every sequence has strictly positive joint probability under an autoregressive model. -/
theorem seqProb_pos (M : AutoregressiveModel α n) (x : Fin n → α) :
    0 < M.seqProb x := by
  rw [seqProb_def]
  exact Finset.prod_pos (fun i _ ↦ M.condProb_pos i (seqPrefix i x) (x i))

/-- Every sequence has non-negative joint probability under an autoregressive model. -/
theorem seqProb_nonneg (M : AutoregressiveModel α n) (x : Fin n → α) :
    0 ≤ M.seqProb x :=
  (M.seqProb_pos x).le

/-- Every sequence has non-zero joint probability under an autoregressive model. -/
theorem seqProb_ne_zero (M : AutoregressiveModel α n) (x : Fin n → α) :
    M.seqProb x ≠ 0 :=
  (M.seqProb_pos x).ne'

/-- **Autoregressive Chain Rule Normalization**: the joint sequence probabilities
$p_\theta(x_{<n+1}) = \prod_{i=1}^n p_\theta(x_i \mid x_{<i})$ sum to $1$ over all sequences
$x \in \alpha^n$. -/
theorem sum_seqProb_eq_one (M : AutoregressiveModel α n) :
    ∑ x : Fin n → α, M.seqProb x = 1 := by
  cases n with
  | zero =>
      simp [seqProb_def]
  | succ m =>
      have : Nonempty α := by
        by_contra h
        have hempty : IsEmpty α := not_nonempty_iff.mp h
        have hsum := M.sum_condProb ⟨0, Nat.succ_pos m⟩ Fin.elim0
        simp at hsum
      simp_rw [← toReal_seqPMF_toCausalSource M]
      exact (PMF.isProbDist_toProbDist (M.toCausalSource.seqPMF (m + 1))).sum_eq_one

/-- The joint sequence distribution `M.seqProb` of an autoregressive model is a probability
distribution on $\alpha^n$. -/
theorem isProbDist_seqProb (M : AutoregressiveModel α n) :
    ProbabilityTheory.IsProbDist M.seqProb :=
  ⟨M.seqProb_nonneg, M.sum_seqProb_eq_one⟩

/-- The log-probability of a sequence under an autoregressive model decomposes into the sum of
conditional log-probabilities across steps $i = 0, \dots, n - 1$. -/
theorem log_seqProb_eq_sum (M : AutoregressiveModel α n) (x : Fin n → α) :
    Real.log (M.seqProb x) = ∑ i : Fin n, Real.log (M.condProb i (seqPrefix i x) (x i)) := by
  rw [seqProb_def, Real.log_prod (fun i _ ↦ M.condProb_ne_zero i (seqPrefix i x) (x i))]

end SeqProb

end AutoregressiveModel

/-- **Sequential Chain-Rule Expansion of Cross-Entropy** (Appendix A.2, Eq. (5)): the cross-entropy
between a sequence data distribution $p_{\mathrm{data}}$ and an autoregressive model $M$ equals the
expected sum of token-level negative log conditional probabilities. -/
theorem crossEntropy_seqProb_eq [Fintype α] {n : ℕ}
    (pData : (Fin n → α) → ℝ) (M : AutoregressiveModel α n) :
    crossEntropy pData M.seqProb =
      ∑ x : Fin n → α, pData x * ∑ i : Fin n, -Real.log (M.condProb i (seqPrefix i x) (x i)) := by
  rw [crossEntropy_eq_sum_neg]
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  rw [M.log_seqProb_eq_sum x, ← Finset.sum_neg_distrib]

end Autoregressive

end Papers.arxiv_2511_10660
