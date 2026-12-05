module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyi Dong, Zixuan Liu, Yongyi Mao, "On the
   Hardness of Unsupervised Domain Adaptation: Optimal Learners and Information-Theoretic
   Perspective", arXiv:2507.06552 (v1), https://arxiv.org/abs/2507.06552. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-!
# Problem Formulation, Measure-Theoretic Risks, and UDA Classes

This module formalizes the mathematical problem formulation of unsupervised domain adaptation (UDA)
under covariate shift from Sections 2, 3.1, 3.3, and 5.1 of Dong, Liu, and Mao
(`arXiv:2507.06552v1`) under standard Lean axioms.

It provides both:
1. A general measurable-space formulation (`[MeasurableSpace X]`, finite label space `Y`) for hard
   and soft classifiers, measure-indexed posterior aggregation `aggregateClassifierMeas`,
   target risks `measureTargetRisk`, sample-wise risks `measureSampleWiseRisk`, optimal
   sample-wise risks `measureOptimalSampleWiseRisk`, base-2 Shannon/binary entropy
   (`shannonEntropyBits`, `binEntropyBits`), PTLU (`ptluMeas`), and empirical PTLU (`eptluMeas`),
   which applies directly to both finite domains and the continuous case studies in Section 3.4.
2. The discrete `PMF`-based `UDAClass` formulation (`UDASample`, `RestrictedClassifier`,
   `restrictToSupport`, `consistentClassifiers`, `supportConsistentClassifiers`, `vecProb`,
   `sampleProb`, `Learner`, `InfiniteLearner`, `targetRisk`, `learnerInstanceRisk`,
   `infiniteLearnerInstanceRisk`, `overallRisk`, `infiniteOverallRisk`) together with exact bridges
   connecting `PMF.toMeasure` and `measureTargetRisk`/`aggregateClassifierMeas`.

## Main declarations

- `Papers.arxiv_2507_06552.HardClassifier`, `Papers.arxiv_2507_06552.SoftClassifier`,
  `Papers.arxiv_2507_06552.hardToSoft`, `Papers.arxiv_2507_06552.hardenClassifier`,
  `Papers.arxiv_2507_06552.aggregateClassifier`,
  `Papers.arxiv_2507_06552.aggregateClassifierMeas`: hard/soft classifiers, hardening
  $t^{\mathrm{H}}(x) = \arg\max_{y \in \mathcal{Y}} t(y \mid x)$, and posterior aggregation.
- `Papers.arxiv_2507_06552.measureTargetRisk`,
  `Papers.arxiv_2507_06552.measureSampleWiseRisk`,
  `Papers.arxiv_2507_06552.measureOptimalSampleWiseRisk`,
  `Papers.arxiv_2507_06552.shannonEntropyBits`, `Papers.arxiv_2507_06552.binEntropyBits`,
  `Papers.arxiv_2507_06552.ptluMeas`, `Papers.arxiv_2507_06552.eptluMeas`: general
  measurable-space risks, base-2 entropies, PTLU, and empirical PTLU.
- `Papers.arxiv_2507_06552.UDASample`, `Papers.arxiv_2507_06552.RestrictedClassifier`,
  `Papers.arxiv_2507_06552.restrictToSupport`,
  `Papers.arxiv_2507_06552.consistentClassifiers`,
  `Papers.arxiv_2507_06552.supportConsistentClassifiers`, `Papers.arxiv_2507_06552.vecProb`,
  `Papers.arxiv_2507_06552.sampleProb`, `Papers.arxiv_2507_06552.Learner`,
  `Papers.arxiv_2507_06552.InfiniteLearner`, `Papers.arxiv_2507_06552.UDAClass`,
  `Papers.arxiv_2507_06552.targetRisk`, `Papers.arxiv_2507_06552.learnerInstanceRisk`,
  `Papers.arxiv_2507_06552.infiniteLearnerInstanceRisk`,
  `Papers.arxiv_2507_06552.jointSampleWeight`, `Papers.arxiv_2507_06552.overallRisk`,
  `Papers.arxiv_2507_06552.infiniteOverallRisk`: finite-domain UDA classes and risks.

## Source correspondence

- Section 2 (`sec/2prob.tex`, Equations (1)–(6)): `HardClassifier`, `SoftClassifier`,
  `hardToSoft`, `hardenClassifier`, `aggregateClassifier`, `aggregateClassifierMeas`,
  `UDASample`, `RestrictedClassifier`, `restrictToSupport`, `Learner`, `InfiniteLearner`,
  `UDAClass`, `measureTargetRisk`, `targetRisk`, `learnerInstanceRisk`,
  `infiniteLearnerInstanceRisk`, `overallRisk`, `infiniteOverallRisk`.
- Section 3.1 (`sec/3opt.tex`, Equations (7)–(9)): `consistentClassifiers`,
  `supportConsistentClassifiers`, `jointSampleWeight`.
- Section 3.3 (`sec/3opt.tex`, Equations (22)–(23)) and Section 5.1 (`sec/5EPTLU.tex`,
  Equation (28)): `shannonEntropyBits`, `binEntropyBits`, `ptluMeas`, `eptluMeas`.

## Formalization Notes

- None in this definitions module.
-/

public section

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2507_06552

variable {α X Y Θ Ξ : Type*} {m n : ℕ}

/-! ### Real-Valued PMF Helpers -/

/-- The finite sum of all real-valued probability masses of a `PMF` over a `Fintype` is `1`. -/
theorem sum_pmf_toReal [Fintype α] (p : PMF α) : ∑ a : α, (p a).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ ↦ p.apply_ne_top a)]
  have hsum : ∑ a : α, p a = 1 := by
    rw [← tsum_fintype (L := .unconditional _)]
    exact p.tsum_coe
  simp [hsum]

/-- Membership in `p.support` is equivalent to positive real probability mass `(p a).toReal > 0`. -/
theorem mem_support_iff_toReal_pos (p : PMF α) (a : α) :
    a ∈ p.support ↔ 0 < (p a).toReal := by
  rw [PMF.mem_support_iff, ENNReal.toReal_pos_iff, pos_iff_ne_zero]
  exact ⟨fun h ↦ ⟨h, p.apply_lt_top a⟩, fun h ↦ h.1⟩

/-- Construct a `PMF` on a finite type from nonnegative real weights summing to `1`. -/
def pmfOfRealWeights [Fintype α] (w : α → ℝ) (hw_nonneg : ∀ a, 0 ≤ w a)
    (hw_sum : ∑ a : α, w a = 1) : PMF α :=
  PMF.ofFintype (fun a ↦ ENNReal.ofReal (w a)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hw_nonneg a), hw_sum, ENNReal.ofReal_one])

/-- Real probability mass of `pmfOfRealWeights w hw_nonneg hw_sum a` equals `w a`. -/
@[simp]
theorem pmfOfRealWeights_toReal [Fintype α] (w : α → ℝ) (hw_nonneg : ∀ a, 0 ≤ w a)
    (hw_sum : ∑ a : α, w a = 1) (a : α) :
    (pmfOfRealWeights w hw_nonneg hw_sum a).toReal = w a := by
  simp [pmfOfRealWeights, ENNReal.toReal_ofReal (hw_nonneg a)]

/-! ### Hard and Soft Classifiers -/

/-- A hard classifier mapping inputs in `X` to labels in `Y`. -/
abbrev HardClassifier (X Y : Type*) := X → Y

/-- A soft classifier mapping each input in `X` to a probability distribution over labels `Y`. -/
abbrev SoftClassifier (X Y : Type*) := X → PMF Y

/-- Embed a hard classifier `f : X → Y` as a point-mass soft classifier `x ↦ PMF.pure (f x)`. -/
def hardToSoft (f : X → Y) : SoftClassifier X Y := fun x ↦ PMF.pure (f x)

/-- Definitional unfolding of `hardToSoft`. -/
theorem hardToSoft_def (f : X → Y) : hardToSoft f = fun x ↦ PMF.pure (f x) := by rfl

/-- Pointwise evaluation of `hardToSoft`. -/
@[simp] theorem hardToSoft_apply (f : X → Y) (x : X) : hardToSoft f x = PMF.pure (f x) := by rfl

/-- Harden a soft classifier `t : X → PMF Y` into a hard classifier by selecting, for each `x : X`,
a label `y ∈ Y` maximizing the predicted probability `(t x y).toReal`. -/
def hardenClassifier [Fintype Y] [Nonempty Y] (t : SoftClassifier X Y) : X → Y :=
  fun x ↦
    (Finset.exists_max_image Finset.univ (fun y ↦ (t x y).toReal) Finset.univ_nonempty).choose

/-- Definitional unfolding of `hardenClassifier`. -/
theorem hardenClassifier_def [Fintype Y] [Nonempty Y] (t : SoftClassifier X Y) (x : X) :
    hardenClassifier t x =
      (Finset.exists_max_image Finset.univ
        (fun y ↦ (t x y).toReal) Finset.univ_nonempty).choose := by rfl

/-- The hardened classifier `hardenClassifier t` maximizes `(t x y).toReal` over all `y : Y`. -/
theorem le_hardenClassifier_prob [Fintype Y] [Nonempty Y] (t : SoftClassifier X Y)
    (x : X) (y : Y) : (t x y).toReal ≤ (t x (hardenClassifier t x)).toReal :=
  (Finset.exists_max_image Finset.univ
    (fun y' ↦ (t x y').toReal) Finset.univ_nonempty).choose_spec.2 y (Finset.mem_univ y)

/-- At each input `x : X`, the probability assigned by `t x` to `hardenClassifier t x` equals the
maximum probability `sup'_{y ∈ Y} (t x y).toReal`. -/
theorem hardenClassifier_prob_eq_sup' [Fintype Y] [Nonempty Y] (t : SoftClassifier X Y) (x : X) :
    (t x (hardenClassifier t x)).toReal =
      Finset.univ.sup' Finset.univ_nonempty (fun y ↦ (t x y).toReal) :=
  le_antisymm (Finset.le_sup' (fun y ↦ (t x y).toReal) (Finset.mem_univ _))
    (Finset.sup'_le Finset.univ_nonempty _ (fun y _ ↦ le_hardenClassifier_prob t x y))

/-- The aggregated soft classifier $\mu^{\mathrm{A}}$ induced by a `PMF` over hard classifiers,
assigning to label $y$ at input $x$ the marginal probability $\Pr_{g \sim \mu}(g(x)=y)$. -/
def aggregateClassifier (μ : PMF (X → Y)) : SoftClassifier X Y := fun x ↦ μ.map (fun g ↦ g x)

/-- Definitional unfolding of `aggregateClassifier`. -/
theorem aggregateClassifier_def (μ : PMF (X → Y)) :
    aggregateClassifier μ = fun x ↦ μ.map (fun g ↦ g x) := by rfl

/-- Pointwise evaluation of `aggregateClassifier`. -/
@[simp] theorem aggregateClassifier_apply (μ : PMF (X → Y)) (x : X) :
    aggregateClassifier μ x = μ.map (fun g ↦ g x) := by rfl

/-- Pointwise evaluation of the aggregated soft classifier $\mu^{\mathrm{A}}(y \mid x)$ as a finite
sum over hard classifiers $g : X \to Y$. -/
theorem aggregateClassifier_toReal_apply [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (μ : PMF (X → Y)) (x : X) (y : Y) :
    (aggregateClassifier μ x y).toReal = ∑ g : X → Y, if g x = y then (μ g).toReal else 0 := by
  rw [aggregateClassifier_apply, PMF.map_apply, tsum_fintype (L := .unconditional _)]
  rw [ENNReal.toReal_sum (fun g _ ↦ by split_ifs <;> simp [μ.apply_ne_top g])]
  refine Finset.sum_congr rfl (fun g _ ↦ ?_)
  by_cases h : y = g x
  · simp [h]
  · simp [h, Ne.symm h]

/-- Aggregation of a point-mass distribution `PMF.pure g` evaluates to `1` at `g x` and `0`
elsewhere. -/
theorem aggregateClassifier_pure [DecidableEq Y] (g : X → Y) (x : X) (y : Y) :
    (aggregateClassifier (PMF.pure g) x y).toReal = if g x = y then 1 else 0 := by
  rw [aggregateClassifier_apply, PMF.pure_map, PMF.pure_apply]
  by_cases h : y = g x
  · simp [h]
  · simp [h, Ne.symm h]

/-- General measure-indexed aggregated soft classifier $\mu^{\mathrm{A}}$ for a probability
measure `μ : Measure Θ` and a parameterized classifier family `F : Θ → X → Y` with measurable
label fibers `{θ | F θ x = y}`. -/
def aggregateClassifierMeas [MeasurableSpace Θ] [Fintype Y]
    (μ : Measure Θ) [IsProbabilityMeasure μ] (F : Θ → X → Y)
    (hF : ∀ x : X, ∀ y : Y, MeasurableSet {θ : Θ | F θ x = y}) : SoftClassifier X Y :=
  fun x ↦ PMF.ofFintype (fun y : Y ↦ μ {θ : Θ | F θ x = y}) (by
    have hdisj : (↑(Finset.univ : Finset Y) : Set Y).PairwiseDisjoint
        (fun y : Y ↦ {θ : Θ | F θ x = y}) := by
      intro y₁ _ y₂ _ hne
      rw [Function.onFun, Set.disjoint_iff]
      intro θ ⟨h1, h2⟩
      exact hne (h1.symm.trans h2)
    have hunion : (⋃ y : Y, {θ : Θ | F θ x = y}) = Set.univ := by
      ext θ; simp
    rw [← measure_biUnion_finset hdisj (fun y _ ↦ hF x y)]
    simp only [Finset.mem_univ, Set.iUnion_true, hunion, measure_univ])

/-- Probability mass assigned by `aggregateClassifierMeas μ F hF x` to label `y`. -/
@[simp]
theorem aggregateClassifierMeas_apply [MeasurableSpace Θ] [Fintype Y]
    (μ : Measure Θ) [IsProbabilityMeasure μ] (F : Θ → X → Y)
    (hF : ∀ x : X, ∀ y : Y, MeasurableSet {θ : Θ | F θ x = y}) (x : X) (y : Y) :
    aggregateClassifierMeas μ F hF x y = μ {θ : Θ | F θ x = y} := by
  rfl

/-- Real-valued probability assigned by `aggregateClassifierMeas μ F hF x` to label `y`. -/
theorem aggregateClassifierMeas_toReal [MeasurableSpace Θ] [Fintype Y]
    (μ : Measure Θ) [IsProbabilityMeasure μ] (F : Θ → X → Y)
    (hF : ∀ x : X, ∀ y : Y, MeasurableSet {θ : Θ | F θ x = y}) (x : X) (y : Y) :
    (aggregateClassifierMeas μ F hF x y).toReal = μ.real {θ : Θ | F θ x = y} := by
  rfl

/-- Compatibility between `aggregateClassifierMeas` on `ρ.toMeasure` and `aggregateClassifier ρ`
for a finite-domain `PMF (X → Y)`. -/
theorem aggregateClassifierMeas_toMeasure_eq_aggregateClassifier
    [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (ρ : PMF (X → Y)) :
    aggregateClassifierMeas ρ.toMeasure id
      (fun x y ↦ by
        simpa [Set.preimage] using (measurableSet_singleton y).preimage (measurable_pi_apply x)) =
      aggregateClassifier ρ := by
  funext x
  ext y
  rw [aggregateClassifierMeas_apply, aggregateClassifier_apply, PMF.map_apply,
    PMF.toMeasure_apply ρ (by
      simpa [Set.preimage] using (measurableSet_singleton y).preimage (measurable_pi_apply x))]
  refine tsum_congr fun g ↦ ?_
  by_cases h : y = g x
  · simp [h]
  · simp [h, Ne.symm h]

/-! ### Measure-Theoretic Risks, Base-2 Entropies, PTLU, and EPTLU -/

/-- General measure-theoretic target domain risk
$R(g \mid q, f) = \Pr_{x \sim q}(g(x) \ne f(x)) = q(\{x : g(x) \ne f(x)\})$ on any measurable
input space `X`. -/
def measureTargetRisk [MeasurableSpace X] (q : Measure X) (f g : X → Y) : ℝ :=
  q.real {x : X | g x ≠ f x}

/-- Definitional unfolding of `measureTargetRisk`. -/
theorem measureTargetRisk_def [MeasurableSpace X] (q : Measure X) (f g : X → Y) :
    measureTargetRisk q f g = q.real {x : X | g x ≠ f x} := by rfl

/-- `measureTargetRisk` is nonnegative. -/
theorem measureTargetRisk_nonneg [MeasurableSpace X] (q : Measure X) (f g : X → Y) :
    0 ≤ measureTargetRisk q f g := measureReal_nonneg

/-- `measureTargetRisk` is at most `1` when `q` is a probability measure. -/
theorem measureTargetRisk_le_one [MeasurableSpace X] (q : Measure X) [IsProbabilityMeasure q]
    (f g : X → Y) : measureTargetRisk q f g ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Self-risk vanishes: `measureTargetRisk q f f = 0`. -/
@[simp] theorem measureTargetRisk_self [MeasurableSpace X] (q : Measure X) (f : X → Y) :
    measureTargetRisk q f f = 0 := by simp [measureTargetRisk_def]

/-- `measureTargetRisk` is symmetric in `f` and `g`. -/
theorem measureTargetRisk_comm [MeasurableSpace X] (q : Measure X) (f g : X → Y) :
    measureTargetRisk q f g = measureTargetRisk q g f := by
  simp only [measureTargetRisk_def]; simp_rw [ne_comm]

/-- Measure-theoretic sample-wise risk
$e(\nu; \mu, q) = \mathbb{E}_{x \sim q} \mathbb{E}_{\xi \sim \nu}
\Pr_{\theta \sim \mu}(F_\theta(x) \ne G_\xi(x))$
on any measurable input space `X`. -/
def measureSampleWiseRisk [MeasurableSpace Θ] [MeasurableSpace Ξ] [MeasurableSpace X]
    (μ : Measure Θ) (F : Θ → X → Y) (ν : Measure Ξ) (G : Ξ → X → Y) (q : Measure X) : ℝ :=
  ∫ x, ∫ ξ, μ.real {θ : Θ | F θ x ≠ G ξ x} ∂ν ∂q

/-- Definitional unfolding of `measureSampleWiseRisk`. -/
theorem measureSampleWiseRisk_def [MeasurableSpace Θ] [MeasurableSpace Ξ] [MeasurableSpace X]
    (μ : Measure Θ) (F : Θ → X → Y) (ν : Measure Ξ) (G : Ξ → X → Y) (q : Measure X) :
    measureSampleWiseRisk μ F ν G q =
      ∫ x, ∫ ξ, μ.real {θ : Θ | F θ x ≠ G ξ x} ∂ν ∂q := by rfl

/-- Optimal measure-theoretic sample-wise risk
$e^*(\mu, q) = 1 - \mathbb{E}_{x \sim q} \max_{y \in \mathcal{Y}} \mu^{\mathrm{A}}(y \mid x)$
on any measurable input space `X`. -/
def measureOptimalSampleWiseRisk [MeasurableSpace Θ] [MeasurableSpace X]
    [Fintype Y] [Nonempty Y] (μ : Measure Θ) [IsProbabilityMeasure μ] (F : Θ → X → Y)
    (hF : ∀ x : X, ∀ y : Y, MeasurableSet {θ : Θ | F θ x = y}) (q : Measure X) : ℝ :=
  1 - ∫ x, Finset.univ.sup' Finset.univ_nonempty
    (fun y ↦ (aggregateClassifierMeas μ F hF x y).toReal) ∂q

/-- Definitional unfolding of `measureOptimalSampleWiseRisk`. -/
theorem measureOptimalSampleWiseRisk_def [MeasurableSpace Θ] [MeasurableSpace X]
    [Fintype Y] [Nonempty Y] (μ : Measure Θ) [IsProbabilityMeasure μ] (F : Θ → X → Y)
    (hF : ∀ x : X, ∀ y : Y, MeasurableSet {θ : Θ | F θ x = y}) (q : Measure X) :
    measureOptimalSampleWiseRisk μ F hF q =
      1 - ∫ x, Finset.univ.sup' Finset.univ_nonempty
        (fun y ↦ (aggregateClassifierMeas μ F hF x y).toReal) ∂q := by rfl

/-- Base-$2$ Shannon entropy $\mathscr{H}_2(p) = H_{\mathbb{R}}(p) / \ln 2$ (in bits) of a `PMF`
on a finite type `Y`. -/
def shannonEntropyBits [Fintype Y] (p : PMF Y) : ℝ :=
  InformationTheory.pmfShannonEntropyReal p / Real.log 2

/-- Definitional unfolding of `shannonEntropyBits`. -/
theorem shannonEntropyBits_def [Fintype Y] (p : PMF Y) :
    shannonEntropyBits p = InformationTheory.pmfShannonEntropyReal p / Real.log 2 := by rfl

/-- Base-$2$ binary entropy $H_{\mathrm{b},2}(p) = H_{\mathrm{b}}(p) / \ln 2$ (in bits). -/
def binEntropyBits (p : ℝ) : ℝ := Real.binEntropy p / Real.log 2

/-- Definitional unfolding of `binEntropyBits`. -/
theorem binEntropyBits_def (p : ℝ) :
    binEntropyBits p = Real.binEntropy p / Real.log 2 := by rfl

/-- General measure-theoretic Posterior Target Label Uncertainty (PTLU, in bits):
$U(\mu, q) = \mathbb{E}_{x \sim q} \mathscr{H}_2(\mu^{\mathrm{A}}(\cdot \mid x))$. -/
def ptluMeas [MeasurableSpace Θ] [MeasurableSpace X] [Fintype Y]
    (μ : Measure Θ) [IsProbabilityMeasure μ] (F : Θ → X → Y)
    (hF : ∀ x : X, ∀ y : Y, MeasurableSet {θ : Θ | F θ x = y}) (q : Measure X) : ℝ :=
  ∫ x, shannonEntropyBits (aggregateClassifierMeas μ F hF x) ∂q

/-- Definitional unfolding of `ptluMeas`. -/
theorem ptluMeas_def [MeasurableSpace Θ] [MeasurableSpace X] [Fintype Y]
    (μ : Measure Θ) [IsProbabilityMeasure μ] (F : Θ → X → Y)
    (hF : ∀ x : X, ∀ y : Y, MeasurableSet {θ : Θ | F θ x = y}) (q : Measure X) :
    ptluMeas μ F hF q = ∫ x, shannonEntropyBits (aggregateClassifierMeas μ F hF x) ∂q := by rfl

/-- General measure-theoretic Empirical Posterior Target Label Uncertainty (EPTLU, in bits)
evaluated on an $n$-element target sample `xt : Fin n → X`:
$\widetilde{U}(\mu, {\bf x}_{\mathrm{t}}) = \frac{1}{n} \sum_{i=1}^n
\mathscr{H}_2(\mu^{\mathrm{A}}(\cdot \mid x'_i))$. -/
def eptluMeas [MeasurableSpace Θ] [Fintype Y]
    (μ : Measure Θ) [IsProbabilityMeasure μ] (F : Θ → X → Y)
    (hF : ∀ x : X, ∀ y : Y, MeasurableSet {θ : Θ | F θ x = y}) (xt : Fin n → X) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, shannonEntropyBits (aggregateClassifierMeas μ F hF (xt i))

/-- Definitional unfolding of `eptluMeas`. -/
theorem eptluMeas_def [MeasurableSpace Θ] [Fintype Y]
    (μ : Measure Θ) [IsProbabilityMeasure μ] (F : Θ → X → Y)
    (hF : ∀ x : X, ∀ y : Y, MeasurableSet {θ : Θ | F θ x = y}) (xt : Fin n → X) :
    eptluMeas μ F hF xt =
      (n : ℝ)⁻¹ * ∑ i : Fin n, shannonEntropyBits (aggregateClassifierMeas μ F hF (xt i)) := by
  rfl

/-! ### Finite-Domain UDA Samples, Consistent Sets, and UDA Classes -/

/-- An $(m, n)$-sample
$s_{m,n} = ({\bf x}_{\mathrm{s}}, {\bf x}_{\mathrm{t}}, {\bf y}_{\mathrm{s}})$
consisting of $m$ source inputs, $n$ target inputs, and $m$ source labels. -/
abbrev UDASample (X Y : Type*) (m n : ℕ) :=
  (Fin m → X) × (Fin n → X) × (Fin m → Y)

/-- Apply a classifier `f : X → Y` entrywise to a source input vector `xs : Fin m → X`. -/
def labelVec (f : X → Y) (xs : Fin m → X) : Fin m → Y := fun i ↦ f (xs i)

/-- Definitional unfolding of `labelVec`. -/
theorem labelVec_def (f : X → Y) (xs : Fin m → X) : labelVec f xs = fun i ↦ f (xs i) := by rfl

/-- Pointwise evaluation of `labelVec`. -/
@[simp] theorem labelVec_apply (f : X → Y) (xs : Fin m → X) (i : Fin m) :
    labelVec f xs i = f (xs i) := by rfl

/-- A classifier restricted to the support $\Omega(p)$ of a source distribution $p$. -/
abbrev RestrictedClassifier {X : Type*} (p : PMF X) (Y : Type*) :=
  {x : X // x ∈ p.support} → Y

/-- Restrict a hard classifier $f : X \to Y$ to the support $\Omega(p)$ of $p$, denoted $f_p$. -/
def restrictToSupport (p : PMF X) (f : X → Y) : RestrictedClassifier p Y := fun x ↦ f x.1

/-- Definitional unfolding of `restrictToSupport`. -/
theorem restrictToSupport_def (p : PMF X) (f : X → Y) :
    restrictToSupport p f = fun x ↦ f x.1 := by rfl

/-- Pointwise evaluation of `restrictToSupport`. -/
@[simp] theorem restrictToSupport_apply (p : PMF X) (f : X → Y) (x : {x : X // x ∈ p.support}) :
    restrictToSupport p f x = f x.1 := by rfl

/-- Two classifiers have the same restriction $f_p = g_p$ if and only if they agree on
$\Omega(p)$. -/
theorem restrictToSupport_eq_iff (p : PMF X) (f g : X → Y) :
    restrictToSupport p f = restrictToSupport p g ↔ ∀ x ∈ p.support, f x = g x :=
  ⟨fun h x hx ↦ congr_fun h ⟨x, hx⟩, fun h ↦ by ext ⟨x, hx⟩; exact h x hx⟩

section ConsistentSets
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The finite set $\mathcal{F}[{\bf x}_{\mathrm{s}}, {\bf y}_{\mathrm{s}}]$ of hard classifiers
that label the source vector `xs` as `ys`. -/
def consistentClassifiers (xs : Fin m → X) (ys : Fin m → Y) : Finset (X → Y) :=
  Finset.univ.filter (fun g ↦ labelVec g xs = ys)

/-- Definitional unfolding of `consistentClassifiers`. -/
theorem consistentClassifiers_def (xs : Fin m → X) (ys : Fin m → Y) :
    consistentClassifiers xs ys = Finset.univ.filter (fun g ↦ labelVec g xs = ys) := by rfl

/-- Membership in `consistentClassifiers xs ys`. -/
@[simp] theorem mem_consistentClassifiers {xs : Fin m → X} {ys : Fin m → Y} {g : X → Y} :
    g ∈ consistentClassifiers xs ys ↔ ∀ i : Fin m, g (xs i) = ys i := by
  simp [consistentClassifiers, funext_iff, labelVec]

/-- Every classifier `f` belongs to `consistentClassifiers xs (labelVec f xs)`. -/
theorem self_mem_consistentClassifiers (f : X → Y) (xs : Fin m → X) :
    f ∈ consistentClassifiers xs (labelVec f xs) := by simp

/-- The finite set $\mathcal{F}[f_p]$ of hard classifiers agreeing with $f$ on the support
$\Omega(p)$ of the source distribution $p$. -/
def supportConsistentClassifiers (p : PMF X) (f : X → Y) : Finset (X → Y) :=
  by classical exact Finset.univ.filter (fun g ↦ ∀ x ∈ p.support, g x = f x)

/-- Membership in `supportConsistentClassifiers p f`. -/
@[simp] theorem mem_supportConsistentClassifiers {p : PMF X} {f g : X → Y} :
    g ∈ supportConsistentClassifiers p f ↔ ∀ x ∈ p.support, g x = f x := by
  classical simp [supportConsistentClassifiers]

/-- Agreement of restrictions on $\Omega(p)$ is equivalent to membership in
`supportConsistentClassifiers`. -/
theorem restrictToSupport_eq_iff_mem_supportConsistentClassifiers (p : PMF X) (f g : X → Y) :
    restrictToSupport p g = restrictToSupport p f ↔ g ∈ supportConsistentClassifiers p f := by
  rw [restrictToSupport_eq_iff, mem_supportConsistentClassifiers]

/-- Every classifier `f` belongs to `supportConsistentClassifiers p f`. -/
theorem self_mem_supportConsistentClassifiers (p : PMF X) (f : X → Y) :
    f ∈ supportConsistentClassifiers p f := by simp

/-- Any classifier consistent with $f$ on $\Omega(p)$ is consistent with every source sample drawn
from $\Omega(p)$ and labeled by $f$. -/
theorem supportConsistentClassifiers_subset_consistentClassifiers
    (p : PMF X) (f : X → Y) (xs : Fin m → X) (hxs : ∀ i : Fin m, xs i ∈ p.support) :
    supportConsistentClassifiers p f ⊆ consistentClassifiers xs (labelVec f xs) :=
  fun _ hg ↦ mem_consistentClassifiers.mpr
    (fun i ↦ (mem_supportConsistentClassifiers.mp hg) _ (hxs i))

/-- When every point of `p.support` appears in `xs`, `consistentClassifiers xs (labelVec f xs)`
equals `supportConsistentClassifiers p f`. -/
theorem consistentClassifiers_eq_supportConsistentClassifiers
    (p : PMF X) (f : X → Y) (xs : Fin m → X)
    (hxs : ∀ i : Fin m, xs i ∈ p.support)
    (hsurj : ∀ x ∈ p.support, ∃ i : Fin m, xs i = x) :
    consistentClassifiers xs (labelVec f xs) = supportConsistentClassifiers p f := by
  refine Finset.Subset.antisymm ?_
    (supportConsistentClassifiers_subset_consistentClassifiers p f xs hxs)
  intro g hg
  rw [mem_consistentClassifiers] at hg
  rw [mem_supportConsistentClassifiers]
  intro x hx
  obtain ⟨i, rfl⟩ := hsurj x hx
  simpa using hg i

end ConsistentSets

/-- The product probability mass $p^m({\bf x}) = \prod_{i=1}^m p(x_i)$ of drawing an $m$-tuple
`xs : Fin m → X` independently from $p$. -/
def vecProb (p : PMF X) (xs : Fin m → X) : ℝ := ∏ i : Fin m, (p (xs i)).toReal

/-- Definitional unfolding of `vecProb`. -/
theorem vecProb_def (p : PMF X) (xs : Fin m → X) :
    vecProb p xs = ∏ i : Fin m, (p (xs i)).toReal := by rfl

/-- `vecProb` is nonnegative. -/
theorem vecProb_nonneg (p : PMF X) (xs : Fin m → X) : 0 ≤ vecProb p xs :=
  Finset.prod_nonneg (fun _ _ ↦ ENNReal.toReal_nonneg)

/-- `vecProb p xs` is positive iff every coordinate `xs i` lies in `p.support`. -/
theorem vecProb_pos_iff (p : PMF X) (xs : Fin m → X) :
    0 < vecProb p xs ↔ ∀ i : Fin m, xs i ∈ p.support := by
  rw [lt_iff_le_and_ne, and_iff_right (vecProb_nonneg p xs), ne_comm, Ne, vecProb_def,
    Finset.prod_eq_zero_iff, not_exists]
  simp [PMF.mem_support_iff, ENNReal.toReal_eq_zero_iff, p.apply_ne_top]

/-- The product distribution `vecProb p` sums to `1` over all `xs : Fin m → X`. -/
@[simp] theorem sum_vecProb [Fintype X] (p : PMF X) (m : ℕ) :
    ∑ xs : Fin m → X, vecProb p xs = 1 := by
  simp only [vecProb_def, ← Fintype.prod_sum (fun (_ : Fin m) (x : X) ↦ (p x).toReal),
    sum_pmf_toReal, Finset.prod_const_one]

/-- The likelihood $p^m({\bf x}_{\mathrm{s}}) q^n({\bf x}_{\mathrm{t}})
\mathbbm{1}\{{\bf y}_{\mathrm{s}} = f({\bf x}_{\mathrm{s}})\}$ of observing an $(m, n)$-sample
$s_{m,n}$ under UDA instance $(p, q, f)$. -/
def sampleProb [DecidableEq Y] (p q : PMF X) (f : X → Y) (s : UDASample X Y m n) : ℝ :=
  if s.2.2 = labelVec f s.1 then vecProb p s.1 * vecProb q s.2.1 else 0

/-- Definitional unfolding of `sampleProb`. -/
theorem sampleProb_def [DecidableEq Y] (p q : PMF X) (f : X → Y) (s : UDASample X Y m n) :
    sampleProb p q f s =
      if s.2.2 = labelVec f s.1 then vecProb p s.1 * vecProb q s.2.1 else 0 := by rfl

/-- `sampleProb` is nonnegative. -/
theorem sampleProb_nonneg [DecidableEq Y] (p q : PMF X) (f : X → Y) (s : UDASample X Y m n) :
    0 ≤ sampleProb p q f s := by
  rw [sampleProb_def]; split_ifs
  · exact mul_nonneg (vecProb_nonneg p s.1) (vecProb_nonneg q s.2.1)
  · exact le_rfl

/-- `sampleProb` vanishes whenever `s.2.2 ≠ labelVec f s.1`. -/
theorem sampleProb_eq_zero_of_ne [DecidableEq Y] (p q : PMF X) (f : X → Y)
    (s : UDASample X Y m n) (h : s.2.2 ≠ labelVec f s.1) :
    sampleProb p q f s = 0 := by simp [sampleProb_def, h]

/-- For fixed $(p, q, f)$, the sample probabilities `sampleProb p q f s` sum to `1` over all
$(m, n)$-samples $s \in \mathcal{S}_{m,n}$. -/
@[simp] theorem sum_sampleProb [Fintype X] [Fintype Y] [DecidableEq Y]
    (p q : PMF X) (f : X → Y) (m n : ℕ) :
    ∑ s : UDASample X Y m n, sampleProb p q f s = 1 := by
  simp only [sampleProb_def]; simp_rw [Fintype.sum_prod_type]
  have hinner : ∀ (xs : Fin m → X) (xt : Fin n → X),
      (∑ ys : Fin m → Y, if ys = labelVec f xs then vecProb p xs * vecProb q xt else 0) =
        vecProb p xs * vecProb q xt := fun xs xt ↦ by simp
  simp_rw [hinner, ← Finset.mul_sum, sum_vecProb, mul_one]; exact sum_vecProb p m

/-- A finite-sample UDA learning algorithm $\mathscr{A}_{m,n} : \mathcal{S}_{m,n} \to
\Delta(\mathcal{F})$ mapping an observed $(m, n)$-sample to a probability distribution over hard
classifiers. -/
abbrev Learner (X Y : Type*) (m n : ℕ) := UDASample X Y m n → PMF (X → Y)

/-- An infinite-sample UDA learning algorithm $\mathscr{A}_\infty$ mapping an infinite-sample
observation $(p_a, q_a, f_{p_a})$ indexed by $a \in \alpha$ and a support-restricted classifier
$f_{p_a} : \Omega(p_a) \to \mathcal{Y}$ to a probability distribution over hard classifiers. -/
abbrev InfiniteLearner (α : Type*) {X : Type*} (sourceDist : α → PMF X) (Y : Type*) :=
  (a : α) → RestrictedClassifier (sourceDist a) Y → PMF (X → Y)

/-- The target domain risk $R(g \mid q, f) = \mathbb{E}_{x \sim q}[\mathbbm{1}\{g(x) \ne f(x)\}]$
of a hard classifier $g$ with respect to target distribution $q$ and ground-truth classifier $f$.
-/
def targetRisk [Fintype X] [DecidableEq Y] (q : PMF X) (f g : X → Y) : ℝ :=
  ∑ x : X, (q x).toReal * (if g x ≠ f x then 1 else 0)

/-- Definitional unfolding of `targetRisk`. -/
theorem targetRisk_def [Fintype X] [DecidableEq Y] (q : PMF X) (f g : X → Y) :
    targetRisk q f g = ∑ x : X, (q x).toReal * (if g x ≠ f x then 1 else 0) := by rfl

/-- `targetRisk` is nonnegative. -/
theorem targetRisk_nonneg [Fintype X] [DecidableEq Y] (q : PMF X) (f g : X → Y) :
    0 ≤ targetRisk q f g := by
  refine Finset.sum_nonneg (fun x _ ↦ mul_nonneg ENNReal.toReal_nonneg ?_); split_ifs <;> norm_num

/-- `targetRisk` is at most `1`. -/
theorem targetRisk_le_one [Fintype X] [DecidableEq Y] (q : PMF X) (f g : X → Y) :
    targetRisk q f g ≤ 1 := by
  calc
    targetRisk q f g ≤ ∑ x : X, (q x).toReal * 1 := by
      refine Finset.sum_le_sum (fun x _ ↦ mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg)
      split_ifs <;> norm_num
    _ = 1 := by simp [sum_pmf_toReal]

/-- Self-risk vanishes: `targetRisk q f f = 0`. -/
@[simp] theorem targetRisk_self [Fintype X] [DecidableEq Y] (q : PMF X) (f : X → Y) :
    targetRisk q f f = 0 := by simp [targetRisk_def]

/-- `targetRisk` is symmetric in `f` and `g`. -/
theorem targetRisk_comm [Fintype X] [DecidableEq Y] (q : PMF X) (f g : X → Y) :
    targetRisk q f g = targetRisk q g f := by
  refine Finset.sum_congr rfl (fun x _ ↦ ?_)
  by_cases h : g x = f x
  · simp [h]
  · simp [h, Ne.symm h]

/-- On finite spaces with singleton measurability, `measureTargetRisk q.toMeasure f g` equals
`targetRisk q f g`. -/
theorem measureTargetRisk_toMeasure_eq_targetRisk [Fintype X] [DecidableEq Y]
    [MeasurableSpace X] [MeasurableSingletonClass X] (q : PMF X) (f g : X → Y) :
    measureTargetRisk q.toMeasure f g = targetRisk q f g := by
  rw [measureTargetRisk_def, targetRisk_def, Measure.real,
    PMF.toMeasure_apply q (MeasurableSet.of_discrete)]
  rw [tsum_fintype (L := .unconditional _),
    ENNReal.toReal_sum (fun x _ ↦ by
      by_cases hx : x ∈ {x : X | g x ≠ f x} <;> simp [hx, q.apply_ne_top x])]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : g x ≠ f x <;> simp [hx]

section InstanceRisks
variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Two classifiers that agree on $\Omega(q)$ have zero relative target risk under $q$. -/
theorem targetRisk_eq_zero_of_mem_supportConsistentClassifiers
    {q : PMF X} {f g : X → Y} (hg : g ∈ supportConsistentClassifiers q f) :
    targetRisk q f g = 0 := by
  rw [mem_supportConsistentClassifiers] at hg
  refine Finset.sum_eq_zero (fun x _ ↦ ?_)
  by_cases hx : x ∈ q.support
  · simp [hg x hx]
  · rw [PMF.mem_support_iff, not_not] at hx; simp [hx]

/-- The expected target domain risk $R(\mathscr{A}_{m,n} \mid p, q, f)$ of a finite-sample learner
$\mathscr{A}_{m,n}$ on a fixed UDA instance $(p, q, f)$. -/
def learnerInstanceRisk (p q : PMF X) (f : X → Y) (A : Learner X Y m n) : ℝ :=
  ∑ s : UDASample X Y m n, sampleProb p q f s * ∑ g : X → Y, (A s g).toReal * targetRisk q f g

/-- Definitional unfolding of `learnerInstanceRisk`. -/
theorem learnerInstanceRisk_def (p q : PMF X) (f : X → Y) (A : Learner X Y m n) :
    learnerInstanceRisk p q f A =
      ∑ s : UDASample X Y m n, sampleProb p q f s *
        ∑ g : X → Y, (A s g).toReal * targetRisk q f g := by rfl

/-- `learnerInstanceRisk` is nonnegative. -/
theorem learnerInstanceRisk_nonneg (p q : PMF X) (f : X → Y) (A : Learner X Y m n) :
    0 ≤ learnerInstanceRisk p q f A :=
  Finset.sum_nonneg (fun s _ ↦ mul_nonneg (sampleProb_nonneg p q f s)
    (Finset.sum_nonneg (fun g _ ↦
      mul_nonneg ENNReal.toReal_nonneg (targetRisk_nonneg q f g))))

/-- `learnerInstanceRisk` is at most `1`. -/
theorem learnerInstanceRisk_le_one (p q : PMF X) (f : X → Y) (A : Learner X Y m n) :
    learnerInstanceRisk p q f A ≤ 1 := by
  calc
    learnerInstanceRisk p q f A ≤
        ∑ s : UDASample X Y m n, sampleProb p q f s * ∑ g : X → Y, (A s g).toReal * 1 :=
      Finset.sum_le_sum (fun s _ ↦ mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun g _ ↦
          mul_le_mul_of_nonneg_left (targetRisk_le_one q f g) ENNReal.toReal_nonneg))
        (sampleProb_nonneg p q f s))
    _ = 1 := by simp [sum_pmf_toReal]

/-- The expected target domain risk $R(\mathscr{A}_\infty \mid p, q, f)$ of an infinite-sample
learner on a fixed UDA instance $(p, q, f)$. -/
def infiniteLearnerInstanceRisk (p q : PMF X) (f : X → Y)
    (A_pq : RestrictedClassifier p Y → PMF (X → Y)) : ℝ :=
  ∑ g : X → Y, (A_pq (restrictToSupport p f) g).toReal * targetRisk q f g

/-- Definitional unfolding of `infiniteLearnerInstanceRisk`. -/
theorem infiniteLearnerInstanceRisk_def (p q : PMF X) (f : X → Y)
    (A_pq : RestrictedClassifier p Y → PMF (X → Y)) :
    infiniteLearnerInstanceRisk p q f A_pq =
      ∑ g : X → Y, (A_pq (restrictToSupport p f) g).toReal * targetRisk q f g := by rfl

/-- `infiniteLearnerInstanceRisk` is nonnegative. -/
theorem infiniteLearnerInstanceRisk_nonneg (p q : PMF X) (f : X → Y)
    (A_pq : RestrictedClassifier p Y → PMF (X → Y)) :
    0 ≤ infiniteLearnerInstanceRisk p q f A_pq :=
  Finset.sum_nonneg (fun g _ ↦
    mul_nonneg ENNReal.toReal_nonneg (targetRisk_nonneg q f g))

/-- `infiniteLearnerInstanceRisk` is at most `1`. -/
theorem infiniteLearnerInstanceRisk_le_one (p q : PMF X) (f : X → Y)
    (A_pq : RestrictedClassifier p Y → PMF (X → Y)) :
    infiniteLearnerInstanceRisk p q f A_pq ≤ 1 := by
  calc
    infiniteLearnerInstanceRisk p q f A_pq ≤
        ∑ g : X → Y, (A_pq (restrictToSupport p f) g).toReal * 1 :=
      Finset.sum_le_sum (fun g _ ↦ mul_le_mul_of_nonneg_left (targetRisk_le_one q f g)
        ENNReal.toReal_nonneg)
    _ = 1 := by simp [sum_pmf_toReal]

end InstanceRisks

/-- A UDA class $\pi$ over source-target distribution pairs $(p_a, q_a)$ indexed by $a \in \alpha$
and ground-truth hard classifiers $f : X \to Y$. -/
structure UDAClass (α X Y : Type*) where
  /-- The source domain input distribution $p_a \in \Delta(X)$ for index $a \in \alpha$. -/
  sourceDist : α → PMF X
  /-- The target domain input distribution $q_a \in \Delta(X)$ for index $a \in \alpha$. -/
  targetDist : α → PMF X
  /-- The prior probability distribution $\pi_{PQF}$ over pairs
  $(a, f) \in \alpha \times (X \to Y)$. -/
  prior : PMF (α × (X → Y))

/-- Sum of prior probabilities over all `(a, f)` equals `1`. -/
theorem sum_prior_pair [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y]
    (π : UDAClass α X Y) : (∑ a : α, ∑ f : X → Y, (π.prior (a, f)).toReal) = 1 := by
  rw [← Fintype.sum_prod_type (f := fun p ↦ (π.prior p).toReal), sum_pmf_toReal]

/-- The joint probability weight $\pi_{PQFS}(p_a, q_a, f, s_{m,n}) = \pi_{PQF}(p_a, q_a, f)
p_a^m({\bf x}_{\mathrm{s}}) q_a^n({\bf x}_{\mathrm{t}})
\mathbbm{1}\{f \in \mathcal{F}[{\bf x}_{\mathrm{s}}, {\bf y}_{\mathrm{s}}]\}$. -/
def jointSampleWeight [DecidableEq Y] (π : UDAClass α X Y) (a : α) (f : X → Y)
    (s : UDASample X Y m n) : ℝ :=
  (π.prior (a, f)).toReal * sampleProb (π.sourceDist a) (π.targetDist a) f s

/-- Definitional unfolding of `jointSampleWeight`. -/
theorem jointSampleWeight_def [DecidableEq Y] (π : UDAClass α X Y) (a : α) (f : X → Y)
    (s : UDASample X Y m n) :
    jointSampleWeight π a f s =
      (π.prior (a, f)).toReal * sampleProb (π.sourceDist a) (π.targetDist a) f s := by rfl

/-- `jointSampleWeight` is nonnegative. -/
theorem jointSampleWeight_nonneg [DecidableEq Y] (π : UDAClass α X Y) (a : α) (f : X → Y)
    (s : UDASample X Y m n) : 0 ≤ jointSampleWeight π a f s :=
  mul_nonneg ENNReal.toReal_nonneg (sampleProb_nonneg (π.sourceDist a) (π.targetDist a) f s)

/-- Summing `jointSampleWeight π a f s` over all samples `s` yields `(π.prior (a, f)).toReal`. -/
@[simp] theorem sum_jointSampleWeight_samples [Fintype X] [Fintype Y] [DecidableEq Y]
    (π : UDAClass α X Y) (a : α) (f : X → Y) (m n : ℕ) :
    ∑ s : UDASample X Y m n, jointSampleWeight π a f s = (π.prior (a, f)).toReal := by
  simp [jointSampleWeight_def, ← Finset.mul_sum]

section ClassRisks
variable [Fintype α] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- The overall target domain risk $R(\mathscr{A}_{m,n}) = \mathbb{E}_{(p, q, f) \sim \pi}
R(\mathscr{A}_{m,n} \mid p, q, f)$ of a finite-sample learner $\mathscr{A}_{m,n}$ on a UDA class
$\pi$. -/
def overallRisk (π : UDAClass α X Y) (A : Learner X Y m n) : ℝ :=
  ∑ a : α, ∑ f : X → Y,
    (π.prior (a, f)).toReal * learnerInstanceRisk (π.sourceDist a) (π.targetDist a) f A

/-- Definitional unfolding of `overallRisk`. -/
theorem overallRisk_def (π : UDAClass α X Y) (A : Learner X Y m n) :
    overallRisk π A =
      ∑ a : α, ∑ f : X → Y,
        (π.prior (a, f)).toReal *
          learnerInstanceRisk (π.sourceDist a) (π.targetDist a) f A := by rfl

/-- `overallRisk` is nonnegative. -/
theorem overallRisk_nonneg (π : UDAClass α X Y) (A : Learner X Y m n) : 0 ≤ overallRisk π A :=
  Finset.sum_nonneg (fun a _ ↦ Finset.sum_nonneg (fun f _ ↦
    mul_nonneg ENNReal.toReal_nonneg
      (learnerInstanceRisk_nonneg (π.sourceDist a) (π.targetDist a) f A)))

/-- `overallRisk` is at most `1`. -/
theorem overallRisk_le_one (π : UDAClass α X Y) (A : Learner X Y m n) : overallRisk π A ≤ 1 := by
  calc
    overallRisk π A ≤ ∑ a : α, ∑ f : X → Y, (π.prior (a, f)).toReal * 1 :=
      Finset.sum_le_sum (fun a _ ↦ Finset.sum_le_sum (fun f _ ↦
        mul_le_mul_of_nonneg_left
          (learnerInstanceRisk_le_one (π.sourceDist a) (π.targetDist a) f A)
          ENNReal.toReal_nonneg))
    _ = 1 := by simp [sum_prior_pair]

/-- The overall target domain risk $R(\mathscr{A}_\infty) = \mathbb{E}_{(p, q, f) \sim \pi}
R(\mathscr{A}_\infty \mid p, q, f)$ of an infinite-sample learner $\mathscr{A}_\infty$ on a UDA
class $\pi$. -/
def infiniteOverallRisk (π : UDAClass α X Y) (A : InfiniteLearner α π.sourceDist Y) : ℝ :=
  ∑ a : α, ∑ f : X → Y,
    (π.prior (a, f)).toReal *
      infiniteLearnerInstanceRisk (π.sourceDist a) (π.targetDist a) f (A a)

/-- Definitional unfolding of `infiniteOverallRisk`. -/
theorem infiniteOverallRisk_def (π : UDAClass α X Y) (A : InfiniteLearner α π.sourceDist Y) :
    infiniteOverallRisk π A =
      ∑ a : α, ∑ f : X → Y,
        (π.prior (a, f)).toReal *
          infiniteLearnerInstanceRisk (π.sourceDist a) (π.targetDist a) f (A a) := by rfl

/-- `infiniteOverallRisk` is nonnegative. -/
theorem infiniteOverallRisk_nonneg (π : UDAClass α X Y) (A : InfiniteLearner α π.sourceDist Y) :
    0 ≤ infiniteOverallRisk π A :=
  Finset.sum_nonneg (fun a _ ↦ Finset.sum_nonneg (fun f _ ↦
    mul_nonneg ENNReal.toReal_nonneg
      (infiniteLearnerInstanceRisk_nonneg (π.sourceDist a) (π.targetDist a) f (A a))))

/-- `infiniteOverallRisk` is at most `1`. -/
theorem infiniteOverallRisk_le_one (π : UDAClass α X Y) (A : InfiniteLearner α π.sourceDist Y) :
    infiniteOverallRisk π A ≤ 1 := by
  calc
    infiniteOverallRisk π A ≤ ∑ a : α, ∑ f : X → Y, (π.prior (a, f)).toReal * 1 :=
      Finset.sum_le_sum (fun a _ ↦ Finset.sum_le_sum (fun f _ ↦
        mul_le_mul_of_nonneg_left
          (infiniteLearnerInstanceRisk_le_one (π.sourceDist a) (π.targetDist a) f (A a))
          ENNReal.toReal_nonneg))
    _ = 1 := by simp [sum_prior_pair]

end ClassRisks

end Papers.arxiv_2507_06552

end
