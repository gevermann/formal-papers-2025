module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ni Ding, Farhad Farokhi, Tao Guo, Yinfei
   Xu, Xiang Zhang, "$α$-leakage Interpretation of Rényi Capacity", arXiv:2510.06622 (v1),
   https://arxiv.org/abs/2510.06622v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.Renyi.DataProcessing
public import PaperLib.InformationTheory.Renyi.Entropy
public import PaperLib.InformationTheory.Renyi.MutualInformation
public import PaperLib.Probability.ProbabilityMassFunction.Basic

/-!
# Core Probability, Posterior, Escort, and Entropy Carriers for $\alpha$-Leakage

This module formalizes Section I-A (Notation) and the foundational carriers of Section II-A of
Ding, Farokhi, Guo, Xu, and Zhang, *"$\alpha$-leakage Interpretation of Rényi Capacity"*
(`arXiv:2510.06622v1`), built on canonical `PMF` and `InformationTheory.DiscreteChannel` carriers
from `Mathlib` and `PaperLib`.

## Main definitions

* `Papers.arxiv_2510_06622.suppFinset`: finite support
  $\mathrm{supp}(P_X) = \{x \mid P_X(x) > 0\}$.
* `Papers.arxiv_2510_06622.pmfExpect`: expected value
  $\mathbb{E}_{P_X}[f(X)] = \sum_x P_X(x) f(x)$.
* `Papers.arxiv_2510_06622.posteriorPMF`: Bayes posterior distribution $P_{X|Y=y}$ on `PMF X`.
* `Papers.arxiv_2510_06622.escortWeight`, `Papers.arxiv_2510_06622.escortPartition`,
  `Papers.arxiv_2510_06622.escortPMF`: $\alpha$-scaled probability mass function
  $P_{X_\alpha}(x) = P_X^\alpha(x) / \sum_{x'} P_X^\alpha(x')$.
* `Papers.arxiv_2510_06622.elemInfoGain`: elementary information gain
  $\iota_{Q \| P}(x) = \log(Q(x)/P(x))$ (eq. (1)).
* `Papers.arxiv_2510_06622.pmfRenyiEntropyReal`, `Papers.arxiv_2510_06622.pmfMinEntropyReal`:
  real-valued finite-alphabet Rényi entropy and min-entropy bridged to
  `InformationTheory.pmfRenyiEntropy`.
* `Papers.arxiv_2510_06622.optPosteriorTiltPMF`, `Papers.arxiv_2510_06622.optDecisionPMF`:
  optimal adversary estimation decision $P_{\hat{X}|Y}^*(x|y)$ (eq. (4)).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2510_06622

variable {X Y : Type*}

/-! ### Section I-A: Finite-alphabet support, expectation, and Bayes posterior -/

/-- The real probability mass `(p x).toReal` is always non-negative. -/
theorem toReal_pmf_nonneg (p : PMF X) (x : X) : 0 ≤ (p x).toReal :=
  ENNReal.toReal_nonneg

/-- Finite support $\mathrm{supp}(P_X) = \{x \in \mathcal{X} \mid P_X(x) > 0\}$ of a probability
mass function `p : PMF X` (Section I-A, line 152). -/
def suppFinset [Fintype X] (p : PMF X) : Finset X :=
  Finset.univ.filter (fun x : X ↦ 0 < (p x).toReal)

/-- Definitional unfolding of `suppFinset`. -/
theorem suppFinset_def [Fintype X] (p : PMF X) :
    suppFinset p = Finset.univ.filter (fun x : X ↦ 0 < (p x).toReal) := by rfl

/-- Membership in `suppFinset p` is equivalent to strict positivity of `(p x).toReal`. -/
@[simp, grind =]
theorem mem_suppFinset_iff [Fintype X] {p : PMF X} {x : X} :
    x ∈ suppFinset p ↔ 0 < (p x).toReal := by
  simp [suppFinset_def]

/-- Membership in `suppFinset p` is equivalent to `p x ≠ 0`. -/
theorem mem_suppFinset_iff_ne_zero [Fintype X] {p : PMF X} {x : X} :
    x ∈ suppFinset p ↔ p x ≠ 0 := by
  rw [mem_suppFinset_iff]
  exact ⟨fun h h0 ↦ by simp [h0] at h, fun h ↦ ENNReal.toReal_pos h (p.apply_ne_top x)⟩

/-- Coercion of `suppFinset p` to `Set X` recovers `p.support`. -/
@[simp]
theorem coe_suppFinset [Fintype X] (p : PMF X) : (suppFinset p : Set X) = p.support := by
  ext x
  rw [Finset.mem_coe, mem_suppFinset_iff_ne_zero, PMF.mem_support_iff]

/-- Every probability mass function on a finite type has non-empty finite support. -/
theorem suppFinset_nonempty [Fintype X] (p : PMF X) : (suppFinset p).Nonempty := by
  obtain ⟨x, hx⟩ := p.support_nonempty
  exact ⟨x, (mem_suppFinset_iff_ne_zero).2 hx⟩

/-- The real probability masses `(p x).toReal` sum to `1` over a finite alphabet `X`. -/
theorem sum_toReal_pmf [Fintype X] (p : PMF X) : ∑ x : X, (p x).toReal = 1 :=
  (PMF.isProbDist_toProbDist p).sum_eq_one

/-- Summing `(p x).toReal * f x` over `suppFinset p` agrees with summing over `X`. -/
theorem sum_suppFinset_toReal_mul [Fintype X] (p : PMF X) (f : X → ℝ) :
    ∑ x ∈ suppFinset p, (p x).toReal * f x = ∑ x : X, (p x).toReal * f x := by
  refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ ?_
  rw [mem_suppFinset_iff, not_lt] at hx
  have h0 : (p x).toReal = 0 := le_antisymm hx ENNReal.toReal_nonneg
  simp [h0]

/-- Expected value $\mathbb{E}_{P_X}[f(X)] = \sum_{x \in \mathcal{X}} P_X(x) f(x)$ of `f : X → ℝ`
with respect to `p : PMF X` (Section I-A, line 154). -/
def pmfExpect [Fintype X] (p : PMF X) (f : X → ℝ) : ℝ :=
  ∑ x : X, (p x).toReal * f x

/-- Definitional unfolding of `pmfExpect`. -/
theorem pmfExpect_def [Fintype X] (p : PMF X) (f : X → ℝ) :
    pmfExpect p f = ∑ x : X, (p x).toReal * f x := by rfl

/-- Pointwise evaluation of `pmfExpect` as a finite sum. -/
@[simp, grind =]
theorem pmfExpect_apply [Fintype X] (p : PMF X) (f : X → ℝ) :
    pmfExpect p f = ∑ x : X, (p x).toReal * f x := by rfl

/-- Expected value of a constant function under `p : PMF X`. -/
theorem pmfExpect_const [Fintype X] (p : PMF X) (c : ℝ) : pmfExpect p (fun _ ↦ c) = c := by
  rw [pmfExpect_def, ← Finset.sum_mul, sum_toReal_pmf, one_mul]

/-- Non-negativity of `pmfExpect` for non-negative functions on `suppFinset p`. -/
theorem pmfExpect_nonneg [Fintype X] (p : PMF X) {f : X → ℝ}
    (hf : ∀ x ∈ suppFinset p, 0 ≤ f x) :
    0 ≤ pmfExpect p f := by
  rw [pmfExpect_def, ← sum_suppFinset_toReal_mul]
  exact Finset.sum_nonneg fun x hx ↦ mul_nonneg ENNReal.toReal_nonneg (hf x hx)

/-- Strict positivity of `pmfExpect` for functions strictly positive on `suppFinset p`. -/
theorem pmfExpect_pos [Fintype X] (p : PMF X) {f : X → ℝ}
    (hf : ∀ x ∈ suppFinset p, 0 < f x) :
    0 < pmfExpect p f := by
  rw [pmfExpect_def, ← sum_suppFinset_toReal_mul]
  exact Finset.sum_pos (fun x hx ↦ mul_pos (mem_suppFinset_iff.1 hx) (hf x hx))
    (suppFinset_nonempty p)

/-- Monotonicity of `pmfExpect`. -/
theorem pmfExpect_mono [Fintype X] (p : PMF X) {f g : X → ℝ}
    (hfg : ∀ x ∈ suppFinset p, f x ≤ g x) :
    pmfExpect p f ≤ pmfExpect p g := by
  rw [pmfExpect_def, pmfExpect_def, ← sum_suppFinset_toReal_mul p f,
    ← sum_suppFinset_toReal_mul p g]
  exact Finset.sum_le_sum fun x hx ↦
    mul_le_mul_of_nonneg_left (hfg x hx) ENNReal.toReal_nonneg

private lemma sum_posterior_weights [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y)
    (hy : channelOutputPMF p W y ≠ 0) :
    ∑ x : X, (p x * W x y) / channelOutputPMF p W y = 1 := by
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← channelOutputPMF_apply_fintype p W y]
  exact ENNReal.mul_inv_cancel hy (PMF.apply_ne_top _ y)

/-- Bayes posterior distribution $P_{X|Y=y} \in \mathrm{PMF}\,X$ given prior `p : PMF X`, channel
`W : DiscreteChannel X Y`, and output realization `y : Y`, defined by
$P_{X|Y}(x|y) = P_X(x) P_{Y|X}(y|x) / P_Y(y)$ when $P_Y(y) > 0$ and defaulting to `p` when
$P_Y(y) = 0$ (Section I-A, line 156; Section II-A, line 180). -/
def posteriorPMF [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) : PMF X :=
  if hy : channelOutputPMF p W y = 0 then p
  else PMF.ofFintype (fun x ↦ (p x * W x y) / channelOutputPMF p W y)
    (sum_posterior_weights p W y hy)

/-- Evaluation of `posteriorPMF p W y x` when `channelOutputPMF p W y ≠ 0`. -/
@[simp]
theorem posteriorPMF_apply_of_ne_zero [Fintype X] {p : PMF X} {W : DiscreteChannel X Y} {y : Y}
    (hy : channelOutputPMF p W y ≠ 0) (x : X) :
    posteriorPMF p W y x = (p x * W x y) / channelOutputPMF p W y := by
  simp [posteriorPMF, hy]

/-- Evaluation of `posteriorPMF p W y` when `channelOutputPMF p W y = 0`. -/
@[simp]
theorem posteriorPMF_of_eq_zero [Fintype X] {p : PMF X} {W : DiscreteChannel X Y} {y : Y}
    (hy : channelOutputPMF p W y = 0) :
    posteriorPMF p W y = p := by
  simp [posteriorPMF, hy]

/-- Real-valued evaluation of `posteriorPMF p W y x` when `channelOutputPMF p W y ≠ 0`. -/
theorem toReal_posteriorPMF_apply_of_ne_zero [Fintype X] {p : PMF X} {W : DiscreteChannel X Y}
    {y : Y} (hy : channelOutputPMF p W y ≠ 0) (x : X) :
    (posteriorPMF p W y x).toReal =
      (p x).toReal * (W x y).toReal / (channelOutputPMF p W y).toReal := by
  rw [posteriorPMF_apply_of_ne_zero hy, ENNReal.toReal_div, ENNReal.toReal_mul]

/-- Unconditional Bayes rule: $P_Y(y) P_{X|Y}(x|y) = P_X(x) P_{Y|X}(y|x)$ for all $x \in X$ and
$y \in Y$. -/
theorem mul_toReal_posteriorPMF_apply [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (x : X)
    (y : Y) :
    (channelOutputPMF p W y).toReal * (posteriorPMF p W y x).toReal =
      (p x).toReal * (W x y).toReal := by
  by_cases hy : channelOutputPMF p W y = 0
  · have hsum : ∑ x' : X, p x' * W x' y = 0 := by
      simpa [channelOutputPMF_apply_fintype] using hy
    have hterm : p x * W x y = 0 :=
      (Finset.sum_eq_zero_iff.1 hsum) x (Finset.mem_univ x)
    have htr : (p x).toReal * (W x y).toReal = 0 := by
      rw [← ENNReal.toReal_mul, hterm, ENNReal.toReal_zero]
    simp [hy, htr]
  · have hy_pos : (channelOutputPMF p W y).toReal ≠ 0 :=
      (ENNReal.toReal_pos hy (PMF.apply_ne_top _ y)).ne'
    rw [toReal_posteriorPMF_apply_of_ne_zero hy, mul_div_cancel₀ _ hy_pos]

/-- The support of the posterior `posteriorPMF p W y` is always contained in `p.support`. -/
theorem support_posteriorPMF_subset [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    (posteriorPMF p W y).support ⊆ p.support := by
  intro x hx
  rw [PMF.mem_support_iff] at hx ⊢
  by_cases hy : channelOutputPMF p W y = 0
  · simpa [hy] using hx
  · rw [posteriorPMF_apply_of_ne_zero hy] at hx
    intro hpx
    simp [hpx] at hx

/-- Finite-support inclusion `suppFinset (posteriorPMF p W y) ⊆ suppFinset p`. -/
theorem suppFinset_posteriorPMF_subset [Fintype X] (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    suppFinset (posteriorPMF p W y) ⊆ suppFinset p := by
  intro x hx
  rw [mem_suppFinset_iff_ne_zero] at hx ⊢
  exact support_posteriorPMF_subset p W y hx

/-! ### Section I-A: $\alpha$-scaled (escort) probability distribution $P_{X_\alpha}$ -/

/-- Support-guarded power weight $P_X^\alpha(x)$ of `p : PMF X` at order $\alpha \in \mathbb{R}$,
equal to `0` when `p x = 0` and `(p x).toReal ^ α` when `p x ≠ 0` (Section I-A, line 159). -/
def escortWeight (α : ℝ) (p : PMF X) (x : X) : ℝ :=
  if p x = 0 then 0 else (p x).toReal ^ α

/-- Definitional unfolding of `escortWeight`. -/
theorem escortWeight_def (α : ℝ) (p : PMF X) (x : X) :
    escortWeight α p x = if p x = 0 then 0 else (p x).toReal ^ α := by rfl

/-- When $\alpha \ne 0$, `escortWeight α p x` simplifies directly to `(p x).toReal ^ α`. -/
@[simp]
theorem escortWeight_of_ne_zero {α : ℝ} (hα : α ≠ 0) (p : PMF X) (x : X) :
    escortWeight α p x = (p x).toReal ^ α := by
  by_cases hx : p x = 0
  · simp [escortWeight_def, hx, Real.zero_rpow hα]
  · simp [escortWeight_def, hx]

/-- Non-negativity of `escortWeight α p x`. -/
theorem escortWeight_nonneg (α : ℝ) (p : PMF X) (x : X) : 0 ≤ escortWeight α p x := by
  rw [escortWeight_def]
  split_ifs
  · exact le_rfl
  · exact Real.rpow_nonneg ENNReal.toReal_nonneg α

/-- `escortWeight α p x` is strictly positive if and only if `x ∈ suppFinset p`. -/
theorem escortWeight_pos_iff [Fintype X] (α : ℝ) (p : PMF X) (x : X) :
    0 < escortWeight α p x ↔ x ∈ suppFinset p := by
  rw [escortWeight_def, mem_suppFinset_iff_ne_zero]
  split_ifs with hx
  · simp [hx]
  · refine ⟨fun _ ↦ hx, fun _ ↦ Real.rpow_pos_of_pos ?_ α⟩
    exact ENNReal.toReal_pos hx (p.apply_ne_top x)

/-- Partition function $\sum_{x \in \mathcal{X}} P_X^\alpha(x)$ of the $\alpha$-scaled distribution
$P_{X_\alpha}$ (Section I-A, line 159). -/
def escortPartition [Fintype X] (α : ℝ) (p : PMF X) : ℝ :=
  ∑ x : X, escortWeight α p x

/-- Definitional unfolding of `escortPartition`. -/
theorem escortPartition_def [Fintype X] (α : ℝ) (p : PMF X) :
    escortPartition α p = ∑ x : X, escortWeight α p x := by rfl

/-- For $\alpha \ne 0$, `escortPartition α p = ∑ x : X, (p x).toReal ^ α`. -/
@[simp]
theorem escortPartition_of_ne_zero [Fintype X] {α : ℝ} (hα : α ≠ 0) (p : PMF X) :
    escortPartition α p = ∑ x : X, (p x).toReal ^ α := by
  simp [escortPartition_def, hα]

/-- Summing `(p x).toReal ^ α` over `suppFinset p` equals `escortPartition α p` for all
$\alpha \in \mathbb{R}$. -/
theorem escortPartition_eq_sum_suppFinset [Fintype X] (α : ℝ) (p : PMF X) :
    escortPartition α p = ∑ x ∈ suppFinset p, (p x).toReal ^ α := by
  rw [escortPartition_def, ← Finset.sum_subset (Finset.subset_univ (suppFinset p))]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hne : p x ≠ 0 := mem_suppFinset_iff_ne_zero.1 hx
    simp [escortWeight_def, hne]
  · intro x _ hx
    rw [mem_suppFinset_iff_ne_zero, not_not] at hx
    simp [escortWeight_def, hx]

/-- At $\alpha = 0$, `escortPartition 0 p` equals the cardinality of `suppFinset p`. -/
@[simp]
theorem escortPartition_zero [Fintype X] (p : PMF X) :
    escortPartition 0 p = (suppFinset p).card := by
  rw [escortPartition_eq_sum_suppFinset]
  simp

/-- At $\alpha = 1$, `escortPartition 1 p = 1`. -/
theorem escortPartition_one [Fintype X] (p : PMF X) : escortPartition 1 p = 1 := by
  rw [escortPartition_of_ne_zero one_ne_zero]
  simp [sum_toReal_pmf]

/-- Strict positivity of `escortPartition α p` for every order $\alpha \in \mathbb{R}$ and
`p : PMF X`. -/
theorem escortPartition_pos [Fintype X] (α : ℝ) (p : PMF X) : 0 < escortPartition α p := by
  rw [escortPartition_eq_sum_suppFinset]
  exact Finset.sum_pos (fun x hx ↦ Real.rpow_pos_of_pos (mem_suppFinset_iff.1 hx) α)
    (suppFinset_nonempty p)

private lemma isProbDist_escort [Fintype X] (α : ℝ) (p : PMF X) :
    IsProbDist (fun x : X ↦ escortWeight α p x / escortPartition α p) := by
  have hZ : 0 < escortPartition α p := escortPartition_pos α p
  rw [isProbDist_iff]
  refine ⟨fun x ↦ div_nonneg (escortWeight_nonneg α p x) hZ.le, ?_⟩
  rw [← Finset.sum_div, ← escortPartition_def, div_self hZ.ne']

/-- The $\alpha$-scaled probability mass function $P_{X_\alpha} \in \mathrm{PMF}\,X$ with masses
$P_{X_\alpha}(x) = P_X^\alpha(x) / \sum_{x' \in \mathcal{X}} P_X^\alpha(x')$ (Section I-A,
line 159). -/
def escortPMF [Fintype X] (α : ℝ) (p : PMF X) : PMF X :=
  (isProbDist_escort α p).toPMF

/-- Real probability mass `(escortPMF α p x).toReal` at `x : X`. -/
@[simp, grind =]
theorem toReal_escortPMF_apply [Fintype X] (α : ℝ) (p : PMF X) (x : X) :
    (escortPMF α p x).toReal = escortWeight α p x / escortPartition α p :=
  (isProbDist_escort α p).toReal_toPMF_apply x

/-- Closed-form evaluation of `(escortPMF α p x).toReal` for $\alpha \ne 0$:
$P_{X_\alpha}(x) = P_X^\alpha(x) / \sum_{x'} P_X^\alpha(x')$. -/
theorem toReal_escortPMF_apply_of_ne_zero [Fintype X] {α : ℝ} (hα : α ≠ 0) (p : PMF X) (x : X) :
    (escortPMF α p x).toReal =
      (p x).toReal ^ α / ∑ x' : X, (p x').toReal ^ α := by
  simp [hα]

/-- At order $\alpha = 1$, $P_{X_1} = P_X$. -/
@[simp]
theorem escortPMF_one [Fintype X] (p : PMF X) : escortPMF 1 p = p := by
  ext x
  rw [escortPMF, IsProbDist.toPMF_apply, escortWeight_of_ne_zero one_ne_zero, Real.rpow_one,
    escortPartition_one, div_one, ENNReal.ofReal_toReal (p.apply_ne_top x)]

/-- The support of $P_{X_\alpha}$ coincides with the support of $P_X$ for all
$\alpha \in \mathbb{R}$. -/
@[simp]
theorem suppFinset_escortPMF [Fintype X] (α : ℝ) (p : PMF X) :
    suppFinset (escortPMF α p) = suppFinset p := by
  ext x
  rw [mem_suppFinset_iff, toReal_escortPMF_apply,
    div_pos_iff_of_pos_right (escortPartition_pos α p), escortWeight_pos_iff]

/-- Set-level support equality `(escortPMF α p).support = p.support`. -/
@[simp]
theorem support_escortPMF [Fintype X] (α : ℝ) (p : PMF X) :
    (escortPMF α p).support = p.support := by
  rw [← coe_suppFinset, ← coe_suppFinset, suppFinset_escortPMF]

/-! ### Section II-A & II-C: Elementary information gain, Rényi entropy, and $P_{\hat{X}|Y}^*$ -/

/-- Elementary information gain $\iota_{Q \| P}(x) = \log \frac{Q(x)}{P(x)}$ incurred by `q : PMF X`
relative to reference distribution `p : PMF X` at outcome `x : X` (Section II-A, lines 183 and
eq. (1), line 191). -/
def elemInfoGain (q p : PMF X) (x : X) : ℝ :=
  Real.log ((q x).toReal / (p x).toReal)

/-- Definitional unfolding of `elemInfoGain`. -/
theorem elemInfoGain_def (q p : PMF X) (x : X) :
    elemInfoGain q p x = Real.log ((q x).toReal / (p x).toReal) := by rfl

/-- Pointwise evaluation of `elemInfoGain`. -/
@[simp, grind =]
theorem elemInfoGain_apply (q p : PMF X) (x : X) :
    elemInfoGain q p x = Real.log ((q x).toReal / (p x).toReal) := by rfl

/-- Real-valued Rényi entropy $H_\alpha(P_X)$ of order $\alpha \in [0, \infty)$ on a finite alphabet
`X`:
- $\log |\mathrm{supp}(P_X)|$ at $\alpha = 0$,
- $-\sum_{x \in \mathcal{X}} P_X(x) \log P_X(x)$ at $\alpha = 1$,
- $\frac{1}{1 - \alpha} \log \sum_{x \in \mathcal{X}} P_X^\alpha(x)$ for
  $\alpha \in (0, 1) \cup (1, \infty)$
(Section II-C, lines 289 and 306–307). -/
def pmfRenyiEntropyReal [Fintype X] (α : ℝ) (p : PMF X) : ℝ :=
  if α = 1 then pmfShannonEntropyReal p
  else (1 - α)⁻¹ * Real.log (escortPartition α p)

/-- Definitional unfolding of `pmfRenyiEntropyReal`. -/
theorem pmfRenyiEntropyReal_def [Fintype X] (α : ℝ) (p : PMF X) :
    pmfRenyiEntropyReal α p =
      if α = 1 then pmfShannonEntropyReal p
      else (1 - α)⁻¹ * Real.log (escortPartition α p) := by rfl

/-- At $\alpha = 1$, `pmfRenyiEntropyReal 1 p` equals `pmfShannonEntropyReal p`. -/
@[simp, grind =]
theorem pmfRenyiEntropyReal_one [Fintype X] (p : PMF X) :
    pmfRenyiEntropyReal 1 p = pmfShannonEntropyReal p := by
  simp [pmfRenyiEntropyReal_def]

/-- At $\alpha = 0$, `pmfRenyiEntropyReal 0 p = Real.log (suppFinset p).card`. -/
@[simp, grind =]
theorem pmfRenyiEntropyReal_zero [Fintype X] (p : PMF X) :
    pmfRenyiEntropyReal 0 p = Real.log (suppFinset p).card := by
  simp [pmfRenyiEntropyReal_def]

/-- For $\alpha \ne 0$ and $\alpha \ne 1$,
$H_\alpha(P_X) = \frac{1}{1 - \alpha} \log \sum_{x \in \mathcal{X}} P_X^\alpha(x)$. -/
theorem pmfRenyiEntropyReal_of_ne [Fintype X] {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1) (p : PMF X) :
    pmfRenyiEntropyReal α p = (1 - α)⁻¹ * Real.log (∑ x : X, (p x).toReal ^ α) := by
  simp [pmfRenyiEntropyReal_def, hα₀, hα₁]

/-- Bridge between `pmfRenyiEntropyReal` and `InformationTheory.pmfRenyiEntropy` for
$\alpha \in (0, 1) \cup (1, \infty)$. -/
theorem pmfRenyiEntropy_ofReal_eq [Fintype X] {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≠ 1) (p : PMF X) :
    pmfRenyiEntropy (ENNReal.ofReal α) p = ENNReal.ofReal (pmfRenyiEntropyReal α p) := by
  have h0 : ENNReal.ofReal α ≠ 0 := (ENNReal.ofReal_pos.2 hα₀).ne'
  have h1 : ENNReal.ofReal α ≠ 1 := fun h ↦
    hα₁ (by simpa [hα₀.le] using congrArg ENNReal.toReal h)
  rw [pmfRenyiEntropy_fintype h0 h1 ENNReal.ofReal_ne_top,
    pmfRenyiEntropyReal_of_ne hα₀.ne' hα₁, ENNReal.toReal_ofReal hα₀.le]

/-- Real-valued min-entropy $H_\infty(P_X) = -\log \max_{x \in \mathcal{X}} P_X(x)$ on a finite
alphabet `X` (Section II-C, line 304). -/
def pmfMinEntropyReal [Fintype X] (p : PMF X) : ℝ :=
  -Real.log (Finset.sup' Finset.univ ⟨(suppFinset_nonempty p).choose, Finset.mem_univ _⟩
    (fun x : X ↦ (p x).toReal))

/-- Definitional unfolding of `pmfMinEntropyReal`. -/
theorem pmfMinEntropyReal_def [Fintype X] (p : PMF X) :
    pmfMinEntropyReal p =
      -Real.log (Finset.sup' Finset.univ ⟨(suppFinset_nonempty p).choose, Finset.mem_univ _⟩
        (fun x : X ↦ (p x).toReal)) := by rfl

/-- Support-guarded weight $R^\alpha(x) / P^{\alpha-1}(x) = R^\alpha(x) P^{1-\alpha}(x)$ of the
optimal posterior decision distribution $P_{\hat{X}|Y=y}^*$ for posterior `r : PMF X` and prior
`p : PMF X` (Section II-A, eq. (4), line 221). -/
def optPosteriorWeight (α : ℝ) (r p : PMF X) (x : X) : ℝ :=
  if r x = 0 ∨ p x = 0 then 0 else (r x).toReal ^ α * (p x).toReal ^ (1 - α)

/-- Definitional unfolding of `optPosteriorWeight`. -/
theorem optPosteriorWeight_def (α : ℝ) (r p : PMF X) (x : X) :
    optPosteriorWeight α r p x =
      if r x = 0 ∨ p x = 0 then 0 else (r x).toReal ^ α * (p x).toReal ^ (1 - α) := by rfl

/-- When $\alpha > 0$ and $p(x) > 0$ on $\mathrm{supp}(r)$, `optPosteriorWeight α r p x` equals
`(r x).toReal ^ α * (p x).toReal ^ (1 - α)`. -/
theorem optPosteriorWeight_eq_mul_rpow {α : ℝ} (hα : 0 < α) {r p : PMF X}
    (hsupp : r.support ⊆ p.support) (x : X) :
    optPosteriorWeight α r p x = (r x).toReal ^ α * (p x).toReal ^ (1 - α) := by
  rw [optPosteriorWeight_def]
  by_cases hrx : r x = 0
  · simp [hrx, Real.zero_rpow hα.ne']
  · have hpx : p x ≠ 0 := hsupp hrx
    simp [hrx, hpx]

/-- Equivalent quotient form $R^\alpha(x) / P^{\alpha-1}(x)$ of `optPosteriorWeight` (eq. (4)). -/
theorem optPosteriorWeight_eq_div_rpow {α : ℝ} (hα : 0 < α) {r p : PMF X}
    (hsupp : r.support ⊆ p.support) (x : X) :
    optPosteriorWeight α r p x = (r x).toReal ^ α / (p x).toReal ^ (α - 1) := by
  rw [optPosteriorWeight_eq_mul_rpow hα hsupp]
  by_cases hrx : r x = 0
  · simp [hrx, Real.zero_rpow hα.ne']
  · have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos (hsupp hrx) (p.apply_ne_top x)
    rw [div_eq_mul_inv, ← Real.rpow_neg hp_pos.le, neg_sub]

/-- Non-negativity of `optPosteriorWeight α r p x`. -/
theorem optPosteriorWeight_nonneg (α : ℝ) (r p : PMF X) (x : X) :
    0 ≤ optPosteriorWeight α r p x := by
  rw [optPosteriorWeight_def]
  split_ifs
  · exact le_rfl
  · exact mul_nonneg (Real.rpow_nonneg ENNReal.toReal_nonneg α)
      (Real.rpow_nonneg ENNReal.toReal_nonneg (1 - α))

/-- Partition sum $\sum_{x \in \mathcal{X}} R^\alpha(x) / P^{\alpha-1}(x)$ of the optimal posterior
decision distribution. -/
def optPosteriorPartition [Fintype X] (α : ℝ) (r p : PMF X) : ℝ :=
  ∑ x : X, optPosteriorWeight α r p x

/-- Definitional unfolding of `optPosteriorPartition`. -/
theorem optPosteriorPartition_def [Fintype X] (α : ℝ) (r p : PMF X) :
    optPosteriorPartition α r p = ∑ x : X, optPosteriorWeight α r p x := by rfl

/-- When $\mathrm{supp}(r) \subseteq \mathrm{supp}(p)$, `optPosteriorPartition α r p` is strictly
positive and equals $\sum_{x \in \mathrm{supp}(r)} R^\alpha(x) P^{1-\alpha}(x)$. -/
theorem optPosteriorPartition_eq_sum_suppFinset [Fintype X] (α : ℝ) {r p : PMF X}
    (hsupp : r.support ⊆ p.support) :
    optPosteriorPartition α r p =
      ∑ x ∈ suppFinset r, (r x).toReal ^ α * (p x).toReal ^ (1 - α) := by
  rw [optPosteriorPartition_def, ← Finset.sum_subset (Finset.subset_univ (suppFinset r))]
  · refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hrx : r x ≠ 0 := mem_suppFinset_iff_ne_zero.1 hx
    have hpx : p x ≠ 0 := hsupp hrx
    simp [optPosteriorWeight_def, hrx, hpx]
  · intro x _ hx
    rw [mem_suppFinset_iff_ne_zero, not_not] at hx
    simp [optPosteriorWeight_def, hx]

/-- Strict positivity of `optPosteriorPartition α r p` when
$\mathrm{supp}(r) \subseteq \mathrm{supp}(p)$. -/
theorem optPosteriorPartition_pos [Fintype X] (α : ℝ) {r p : PMF X}
    (hsupp : r.support ⊆ p.support) :
    0 < optPosteriorPartition α r p := by
  rw [optPosteriorPartition_eq_sum_suppFinset α hsupp]
  refine Finset.sum_pos (fun x hx ↦ ?_) (suppFinset_nonempty r)
  have hrx : r x ≠ 0 := mem_suppFinset_iff_ne_zero.1 hx
  have hpx : p x ≠ 0 := hsupp hrx
  exact mul_pos (Real.rpow_pos_of_pos (mem_suppFinset_iff.1 hx) α)
    (Real.rpow_pos_of_pos (ENNReal.toReal_pos hpx (p.apply_ne_top x)) (1 - α))

private lemma isProbDist_optPosterior [Fintype X] (α : ℝ) (r p : PMF X)
    (hZ : 0 < optPosteriorPartition α r p) :
    IsProbDist (fun x : X ↦ optPosteriorWeight α r p x / optPosteriorPartition α r p) := by
  rw [isProbDist_iff]
  refine ⟨fun x ↦ div_nonneg (optPosteriorWeight_nonneg α r p x) hZ.le, ?_⟩
  rw [← Finset.sum_div, ← optPosteriorPartition_def, div_self hZ.ne']

/-- Optimal tilted estimation distribution
$P_{\hat{X}}^*(x) = \frac{R^\alpha(x) / P^{\alpha-1}(x)}{\sum_{x'} R^\alpha(x') / P^{\alpha-1}(x')}$
for general frequency distribution `r : PMF X` and reference distribution `p : PMF X` (defaulting to
`r` if the supports of `r` and `p` are disjoint). -/
def optPosteriorTiltPMF [Fintype X] (α : ℝ) (r p : PMF X) : PMF X :=
  if hZ : 0 < optPosteriorPartition α r p then
    (isProbDist_optPosterior α r p hZ).toPMF
  else r

/-- Real mass evaluation of `optPosteriorTiltPMF α r p x` when
$\mathrm{supp}(r) \subseteq \mathrm{supp}(p)$. -/
theorem toReal_optPosteriorTiltPMF_apply [Fintype X] (α : ℝ) {r p : PMF X}
    (hsupp : r.support ⊆ p.support) (x : X) :
    (optPosteriorTiltPMF α r p x).toReal =
      optPosteriorWeight α r p x / optPosteriorPartition α r p := by
  have hZ : 0 < optPosteriorPartition α r p := optPosteriorPartition_pos α hsupp
  have hEq : optPosteriorTiltPMF α r p = (isProbDist_optPosterior α r p hZ).toPMF := by
    simp [optPosteriorTiltPMF, hZ]
  rw [hEq]
  exact (isProbDist_optPosterior α r p hZ).toReal_toPMF_apply x

/-- Closed-form equation (4) for `(optPosteriorTiltPMF α r p x).toReal` when $\alpha > 0$ and
$\mathrm{supp}(r) \subseteq \mathrm{supp}(p)$:
$P_{\hat{X}}^*(x) =
  \frac{R^\alpha(x) / P^{\alpha-1}(x)}{\sum_{x'} R^\alpha(x') / P^{\alpha-1}(x')}$. -/
theorem toReal_optPosteriorTiltPMF_apply_eq_div [Fintype X] {α : ℝ} (hα : 0 < α) {r p : PMF X}
    (hsupp : r.support ⊆ p.support) (x : X) :
    (optPosteriorTiltPMF α r p x).toReal =
      ((r x).toReal ^ α / (p x).toReal ^ (α - 1)) /
        ∑ x' : X, (r x').toReal ^ α / (p x').toReal ^ (α - 1) := by
  rw [toReal_optPosteriorTiltPMF_apply α hsupp x, optPosteriorWeight_eq_div_rpow hα hsupp x,
    optPosteriorPartition_def]
  congr 1
  exact Finset.sum_congr rfl fun x' _ ↦ optPosteriorWeight_eq_div_rpow hα hsupp x'

/-- Support equality `(optPosteriorTiltPMF α r p).support = r.support` when
$\mathrm{supp}(r) \subseteq \mathrm{supp}(p)$. -/
theorem support_optPosteriorTiltPMF [Fintype X] (α : ℝ) {r p : PMF X}
    (hsupp : r.support ⊆ p.support) :
    (optPosteriorTiltPMF α r p).support = r.support := by
  rw [← coe_suppFinset, ← coe_suppFinset]
  ext x
  have hZ : 0 < optPosteriorPartition α r p := optPosteriorPartition_pos α hsupp
  rw [Finset.mem_coe, Finset.mem_coe, mem_suppFinset_iff, mem_suppFinset_iff_ne_zero,
    toReal_optPosteriorTiltPMF_apply α hsupp x, div_pos_iff_of_pos_right hZ,
    optPosteriorWeight_def]
  by_cases hrx : r x = 0
  · simp [hrx]
  · have hpx : p x ≠ 0 := hsupp hrx
    have hr_pos : 0 < (r x).toReal := ENNReal.toReal_pos hrx (r.apply_ne_top x)
    have hp_pos : 0 < (p x).toReal := ENNReal.toReal_pos hpx (p.apply_ne_top x)
    simp [hrx, hpx, mul_pos (Real.rpow_pos_of_pos hr_pos α) (Real.rpow_pos_of_pos hp_pos (1 - α))]

/-- Optimal adversary estimation decision channel $P_{\hat{X}|Y}^* : Y \to \mathrm{PMF}\,X$ defined
by $P_{\hat{X}|Y}^*(x|y) = P_{X|Y}^\alpha(x|y) P_X^{1-\alpha}(x) / Z_y$
(Section II-A, eq. (4), line 221). -/
def optDecisionPMF [Fintype X] (α : ℝ) (p : PMF X) (W : DiscreteChannel X Y) :
    DiscreteChannel Y X :=
  fun y ↦ optPosteriorTiltPMF α (posteriorPMF p W y) p

/-- Definitional unfolding of `optDecisionPMF`. -/
theorem optDecisionPMF_def [Fintype X] (α : ℝ) (p : PMF X) (W : DiscreteChannel X Y) :
    optDecisionPMF α p W = fun y ↦ optPosteriorTiltPMF α (posteriorPMF p W y) p := by rfl

/-- Pointwise evaluation of `optDecisionPMF α p W y`. -/
@[simp, grind =]
theorem optDecisionPMF_apply [Fintype X] (α : ℝ) (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    optDecisionPMF α p W y = optPosteriorTiltPMF α (posteriorPMF p W y) p := by rfl

/-- Exact formula (eq. (4), line 221) for the optimal adversary estimation decision
$P_{\hat{X}|Y}^*(x|y)$ at every order $\alpha > 0$. -/
theorem toReal_optDecisionPMF_apply [Fintype X] {α : ℝ} (hα : 0 < α) (p : PMF X)
    (W : DiscreteChannel X Y) (y : Y) (x : X) :
    (optDecisionPMF α p W y x).toReal =
      ((posteriorPMF p W y x).toReal ^ α / (p x).toReal ^ (α - 1)) /
        ∑ x' : X, (posteriorPMF p W y x').toReal ^ α / (p x').toReal ^ (α - 1) :=
  toReal_optPosteriorTiltPMF_apply_eq_div hα (support_posteriorPMF_subset p W y) x

/-- Support of `optDecisionPMF α p W y` coincides with the support of `posteriorPMF p W y`. -/
theorem support_optDecisionPMF [Fintype X] (α : ℝ) (p : PMF X) (W : DiscreteChannel X Y) (y : Y) :
    (optDecisionPMF α p W y).support = (posteriorPMF p W y).support :=
  support_optPosteriorTiltPMF α (support_posteriorPMF_subset p W y)

/-! ### Section II-C & IV-B: Rényi cross entropy $H_\alpha(P_X, P_{\hat{X}})$ -/

/-- Real-valued Rényi cross entropy $H_\alpha(P_X, P_{\hat{X}})$ between true distribution
`p : PMF X` and decision distribution `q : PMF X` at order $\alpha \in [0, \infty)$
(Section II-C, line 288 and eq. (11); Section IV-B, Proposition 2, line 421):
- $-\log \min_{x \in \mathrm{supp}(P_X)} P_{\hat{X}}(x)$ at $\alpha = 0$,
- $-\sum_{x \in \mathcal{X}} P_X(x) \log P_{\hat{X}}(x)$ at $\alpha = 1$,
- $\frac{\alpha}{1 - \alpha} \log \sum_{x \in \mathcal{X}} P_X(x)
  P_{\hat{X}}^{\frac{\alpha-1}{\alpha}}(x)$ for $\alpha \in (0, 1) \cup (1, \infty)$. -/
def pmfRenyiCrossEntropy [Fintype X] (α : ℝ) (p q : PMF X) : ℝ :=
  if α = 0 then
    -Real.log (Finset.inf' (suppFinset p) (suppFinset_nonempty p) (fun x ↦ (q x).toReal))
  else if α = 1 then
    -∑ x : X, (p x).toReal * Real.log (q x).toReal
  else
    (α / (1 - α)) * Real.log (∑ x : X, (p x).toReal * (q x).toReal ^ ((α - 1) / α))

/-- Definitional unfolding of `pmfRenyiCrossEntropy`. -/
theorem pmfRenyiCrossEntropy_def [Fintype X] (α : ℝ) (p q : PMF X) :
    pmfRenyiCrossEntropy α p q =
      if α = 0 then
        -Real.log (Finset.inf' (suppFinset p) (suppFinset_nonempty p) (fun x ↦ (q x).toReal))
      else if α = 1 then
        -∑ x : X, (p x).toReal * Real.log (q x).toReal
      else
        (α / (1 - α)) * Real.log (∑ x : X, (p x).toReal * (q x).toReal ^ ((α - 1) / α)) := by
  rfl

/-- At order $\alpha = 0$,
$H_0(P_X, P_{\hat{X}}) = -\log \min_{x \in \mathrm{supp}(P_X)} P_{\hat{X}}(x)$. -/
@[simp, grind =]
theorem pmfRenyiCrossEntropy_zero [Fintype X] (p q : PMF X) :
    pmfRenyiCrossEntropy 0 p q =
      -Real.log (Finset.inf' (suppFinset p) (suppFinset_nonempty p) (fun x ↦ (q x).toReal)) := by
  simp [pmfRenyiCrossEntropy_def]

/-- At order $\alpha = 1$,
$H_1(P_X, P_{\hat{X}}) = -\sum_{x \in \mathcal{X}} P_X(x) \log P_{\hat{X}}(x)$. -/
@[simp, grind =]
theorem pmfRenyiCrossEntropy_one [Fintype X] (p q : PMF X) :
    pmfRenyiCrossEntropy 1 p q = -∑ x : X, (p x).toReal * Real.log (q x).toReal := by
  simp [pmfRenyiCrossEntropy_def]

/-- For $\alpha \ne 0$ and $\alpha \ne 1$,
$H_\alpha(P_X, P_{\hat{X}}) =
  \frac{\alpha}{1 - \alpha} \log \sum_x P_X(x) P_{\hat{X}}^{(\alpha-1)/\alpha}(x)$
(Section II-C, line 288). -/
theorem pmfRenyiCrossEntropy_of_ne [Fintype X] {α : ℝ} (hα₀ : α ≠ 0) (hα₁ : α ≠ 1)
    (p q : PMF X) :
    pmfRenyiCrossEntropy α p q =
      (α / (1 - α)) * Real.log (∑ x : X, (p x).toReal * (q x).toReal ^ ((α - 1) / α)) := by
  simp [pmfRenyiCrossEntropy_def, hα₀, hα₁]

/-- Order-$\infty$ Rényi cross entropy
$H_\infty(P_X, P_{\hat{X}}) = -\log \sum_{x \in \mathcal{X}} P_X(x) P_{\hat{X}}(x)$
(Section II-C, eq. (11), line 304). -/
def pmfRenyiCrossEntropyTop [Fintype X] (p q : PMF X) : ℝ :=
  -Real.log (∑ x : X, (p x).toReal * (q x).toReal)

/-- Definitional unfolding of `pmfRenyiCrossEntropyTop`. -/
theorem pmfRenyiCrossEntropyTop_def [Fintype X] (p q : PMF X) :
    pmfRenyiCrossEntropyTop p q = -Real.log (∑ x : X, (p x).toReal * (q x).toReal) := by rfl

end Papers.arxiv_2510_06622
