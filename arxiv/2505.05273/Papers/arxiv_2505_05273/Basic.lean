module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Soen, "A Connection Between
   Learning to Reject and Bhattacharyya Divergences", arXiv:2505.05273 (v1),
   https://arxiv.org/abs/2505.05273. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Foundations for Post-Hoc Learning to Reject and Divergence Thresholding

Core definitions and measure-theoretic preliminaries for post-hoc learning to reject
(`arXiv:2505.05273v1`, Sections 1–2): combined abstaining models, Iverson brackets and threshold
rejectors, softmax class probabilities, argmax predictors, log-loss, Shannon entropy,
finite-alphabet Kullback–Leibler divergence, joint distribution disintegration via conditional
class probabilities, conditional risk, and the post-hoc rejection objective.

## Main declarations

* `Papers.arxiv_2505_05273.combinedModel`, `Papers.arxiv_2505_05273.iverson`,
  `Papers.arxiv_2505_05273.rejectorIndicator`, `Papers.arxiv_2505_05273.thresholdRejector`,
  `Papers.arxiv_2505_05273.upperThresholdRejector`: abstaining classifier and thresholded
  rejectors.
* `Papers.arxiv_2505_05273.softmax`, `Papers.arxiv_2505_05273.modelPosterior`,
  `Papers.arxiv_2505_05273.argmaxPredictor`, `Papers.arxiv_2505_05273.logLoss`,
  `Papers.arxiv_2505_05273.shannonEntropy`, `Papers.arxiv_2505_05273.pmfKLDiv`,
  `Papers.arxiv_2505_05273.pmfKLDiv_eq_toReal_klDiv`: logit-to-simplex mapping and
  information-theoretic quantities on finite label alphabets.
* `Papers.arxiv_2505_05273.jointMeasure`, `Papers.arxiv_2505_05273.condRisk`,
  `Papers.arxiv_2505_05273.rejectionRisk`,
  `Papers.arxiv_2505_05273.rejectionRisk_eq_integral`: joint data distribution, conditional
  risk, and post-hoc rejection risk decomposition.

## Source correspondence

* Section 1 (`sections/intro.tex`, Eqs. 1, 2, and 4): `combinedModel`, `iverson`,
  `thresholdRejector`, `rejectionRisk`.
* Section 2 (`sections/classical.tex`, Example 1): `softmax`, `modelPosterior`, `argmaxPredictor`,
  `logLoss`, `shannonEntropy`, `pmfKLDiv`.
* Note on inequality direction: Section 2 prose (`sections/classical.tex`, line 76) writes
  $r^{\mathrm{(dr)}}(x; \tau) \coloneqq \llbracket \rho(x) \ge \tau \rrbracket$ with $\ge$ instead
  of $\le$, whereas Eq. (4) (`sections/intro.tex`, line 67) and all subsequent proofs use
  $\llbracket \rho(x) \le \tau \rrbracket$, captured by `thresholdRejector`.
-/

@[expose] public section

open InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2505_05273

/-! ### Abstaining models, Iverson brackets, and threshold rejectors -/

section Rejectors

/-- Combined model $h^{\mathrm{(rej)}} : \mathcal{X} \to \tilde{\mathcal{Y}} \cup \{\circledR\}$
returning `none` (abstention) when $r(x) = \mathrm{true}$ and `some (h x)` otherwise. -/
def combinedModel {X Y' : Type*} (h : X → Y') (r : X → Bool) (x : X) : Option Y' :=
  if r x then none else some (h x)

theorem combinedModel_def {X Y' : Type*} (h : X → Y') (r : X → Bool) (x : X) :
    combinedModel h r x = if r x then none else some (h x) := rfl

@[simp]
theorem combinedModel_eq_none_iff {X Y' : Type*} (h : X → Y') (r : X → Bool) (x : X) :
    combinedModel h r x = none ↔ r x = true := by
  simp [combinedModel_def]

@[simp]
theorem combinedModel_eq_some_iff {X Y' : Type*} (h : X → Y') (r : X → Bool) (x : X) (y : Y') :
    combinedModel h r x = some y ↔ r x = false ∧ h x = y := by
  simp [combinedModel_def]

/-- Boolean Iverson bracket $\llbracket p \rrbracket \in \{\mathrm{false}, \mathrm{true}\}$. -/
def iverson (p : Prop) [Decidable p] : Bool :=
  decide p

theorem iverson_def (p : Prop) [Decidable p] : iverson p = decide p := rfl

@[simp]
theorem iverson_eq_true (p : Prop) [Decidable p] : iverson p = true ↔ p :=
  decide_eq_true_iff

@[simp]
theorem iverson_eq_false (p : Prop) [Decidable p] : iverson p = false ↔ ¬p :=
  decide_eq_false_iff_not

theorem iverson_mono {p q : Prop} [Decidable p] [Decidable q] (hpq : p → q) :
    iverson p ≤ iverson q := by
  rw [Bool.le_iff_imp]
  intro hp
  exact (iverson_eq_true q).2 (hpq ((iverson_eq_true p).1 hp))

/-- Real-valued $\{0, 1\}$ indicator of a Boolean rejector $r : \mathcal{X} \to \mathrm{Bool}$. -/
def rejectorIndicator {X : Type*} (r : X → Bool) (x : X) : ℝ :=
  if r x then 1 else 0

theorem rejectorIndicator_def {X : Type*} (r : X → Bool) (x : X) :
    rejectorIndicator r x = if r x then 1 else 0 := rfl

@[simp]
theorem rejectorIndicator_true {X : Type*} {r : X → Bool} {x : X} (hx : r x = true) :
    rejectorIndicator r x = 1 := by
  simp [rejectorIndicator_def, hx]

@[simp]
theorem rejectorIndicator_false {X : Type*} {r : X → Bool} {x : X} (hx : r x = false) :
    rejectorIndicator r x = 0 := by
  simp [rejectorIndicator_def, hx]

theorem rejectorIndicator_nonneg {X : Type*} (r : X → Bool) (x : X) :
    0 ≤ rejectorIndicator r x := by
  cases h : r x <;> simp [h]

theorem rejectorIndicator_le_one {X : Type*} (r : X → Bool) (x : X) :
    rejectorIndicator r x ≤ 1 := by
  cases h : r x <;> simp [h]

theorem rejectorIndicator_le_iff {X : Type*} (r₁ r₂ : X → Bool) (x : X) :
    rejectorIndicator r₁ x ≤ rejectorIndicator r₂ x ↔ r₁ x ≤ r₂ x := by
  cases h1 : r₁ x <;> cases h2 : r₂ x <;> simp [h1, h2]
  norm_num

theorem measurable_rejectorIndicator {X : Type*} [MeasurableSpace X] {r : X → Bool}
    (hr : Measurable r) : Measurable (rejectorIndicator r) := by
  change Measurable fun x ↦ if r x = true then (1 : ℝ) else 0
  exact Measurable.ite (hr (measurableSet_singleton true)) measurable_const measurable_const

/-- Lower-threshold rejector $x \mapsto \llbracket \mathrm{score}(x) \le \tau \rrbracket$, used for
density-ratio thresholding. -/
noncomputable def thresholdRejector {X : Type*} (score : X → ℝ) (τ : ℝ) (x : X) : Bool :=
  @iverson (score x ≤ τ) (Classical.dec _)

theorem thresholdRejector_def {X : Type*} (score : X → ℝ) (τ : ℝ) (x : X) :
    thresholdRejector score τ x = @iverson (score x ≤ τ) (Classical.dec _) := rfl

@[simp]
theorem thresholdRejector_eq_true {X : Type*} (score : X → ℝ) (τ : ℝ) (x : X) :
    thresholdRejector score τ x = true ↔ score x ≤ τ := by
  rw [thresholdRejector_def, iverson_eq_true]

theorem measurable_thresholdRejector {X : Type*} [MeasurableSpace X] {score : X → ℝ}
    (hs : Measurable score) (τ : ℝ) : Measurable (thresholdRejector score τ) := by
  refine measurable_to_bool ?_
  have heq : thresholdRejector score τ ⁻¹' {true} = {x : X | score x ≤ τ} := by
    ext x
    simp
  rw [heq]
  exact hs measurableSet_Iic

/-- Upper-threshold rejector $x \mapsto \llbracket \kappa \le \mathrm{score}(x) \rrbracket$, used
for loss and divergence thresholding. -/
noncomputable def upperThresholdRejector {X : Type*} (score : X → ℝ) (κ : ℝ) (x : X) : Bool :=
  @iverson (κ ≤ score x) (Classical.dec _)

theorem upperThresholdRejector_def {X : Type*} (score : X → ℝ) (κ : ℝ) (x : X) :
    upperThresholdRejector score κ x = @iverson (κ ≤ score x) (Classical.dec _) := rfl

@[simp]
theorem upperThresholdRejector_eq_true {X : Type*} (score : X → ℝ) (κ : ℝ) (x : X) :
    upperThresholdRejector score κ x = true ↔ κ ≤ score x := by
  rw [upperThresholdRejector_def, iverson_eq_true]

theorem measurable_upperThresholdRejector {X : Type*} [MeasurableSpace X] {score : X → ℝ}
    (hs : Measurable score) (κ : ℝ) : Measurable (upperThresholdRejector score κ) := by
  refine measurable_to_bool ?_
  have heq : upperThresholdRejector score κ ⁻¹' {true} = {x : X | κ ≤ score x} := by
    ext x
    simp
  rw [heq]
  exact hs measurableSet_Ici

end Rejectors

/-! ### Softmax, argmax predictor, log-loss, Shannon entropy, and finite KL divergence -/

section FiniteAlphabet

private lemma softmax_denom_pos {L : ℕ} [NeZero L] (z : Fin L → ℝ) :
    0 < ∑ y : Fin L, Real.exp (z y) :=
  Finset.sum_pos (fun y _ ↦ Real.exp_pos (z y)) Finset.univ_nonempty

/-- Softmax map from logit vectors $z \in \mathbb{R}^L$ to the probability simplex
$\triangle([L])$, defined by $\mathrm{softmax}(z)_y = \exp(z_y) / \sum_{y'} \exp(z_{y'})$. -/
noncomputable def softmax {L : ℕ} [NeZero L] (z : Fin L → ℝ) : PMF (Fin L) :=
  ⟨fun y ↦ ENNReal.ofReal (Real.exp (z y) / ∑ y' : Fin L, Real.exp (z y')), by
    convert hasSum_fintype _
    · have hden := softmax_denom_pos z
      rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ div_nonneg (Real.exp_pos _).le hden.le),
        ← Finset.sum_div, div_self hden.ne', ENNReal.ofReal_one]⟩

theorem softmax_def {L : ℕ} [NeZero L] (z : Fin L → ℝ) (y : Fin L) :
    softmax z y = ENNReal.ofReal (Real.exp (z y) / ∑ y' : Fin L, Real.exp (z y')) := rfl

theorem softmax_apply_toReal {L : ℕ} [NeZero L] (z : Fin L → ℝ) (y : Fin L) :
    (softmax z y).toReal = Real.exp (z y) / ∑ y' : Fin L, Real.exp (z y') := by
  have hden := softmax_denom_pos z
  rw [softmax_def, ENNReal.toReal_ofReal (div_nonneg (Real.exp_pos _).le hden.le)]

theorem softmax_pos {L : ℕ} [NeZero L] (z : Fin L → ℝ) (y : Fin L) :
    0 < softmax z y := by
  have hden := softmax_denom_pos z
  rw [softmax_def, ENNReal.ofReal_pos]
  exact div_pos (Real.exp_pos _) hden

theorem softmax_toReal_pos {L : ℕ} [NeZero L] (z : Fin L → ℝ) (y : Fin L) :
    0 < (softmax z y).toReal :=
  ENNReal.toReal_pos (softmax_pos z y).ne' ((softmax z).apply_ne_top y)

theorem softmax_toReal_le_one {L : ℕ} [NeZero L] (z : Fin L → ℝ) (y : Fin L) :
    (softmax z y).toReal ≤ 1 := by
  have hden := softmax_denom_pos z
  rw [softmax_apply_toReal, div_le_one hden]
  exact Finset.single_le_sum (fun y' _ ↦ (Real.exp_pos (z y')).le) (Finset.mem_univ y)

/-- Estimated class-probability function $\eta(x) = \mathrm{softmax}(h(x)) \in \triangle([L])$
induced by a logit model $h : \mathcal{X} \to \mathbb{R}^L$. -/
noncomputable def modelPosterior {X : Type*} {L : ℕ} [NeZero L] (h : X → Fin L → ℝ) (x : X) :
    PMF (Fin L) :=
  softmax (h x)

theorem modelPosterior_def {X : Type*} {L : ℕ} [NeZero L] (h : X → Fin L → ℝ) (x : X) :
    modelPosterior h x = softmax (h x) := rfl

theorem modelPosterior_pos {X : Type*} {L : ℕ} [NeZero L] (h : X → Fin L → ℝ) (x : X)
    (y : Fin L) : 0 < modelPosterior h x y :=
  softmax_pos (h x) y

/-- Greedy classifier $f(x) = \arg\max_{y \in [L]} \eta_y(x)$ maximizing estimated class
probability. -/
noncomputable def argmaxPredictor {X : Type*} {L : ℕ} [NeZero L] (η : X → PMF (Fin L))
    (x : X) : Fin L :=
  (Finset.exists_max_image Finset.univ (fun y ↦ (η x y).toReal) Finset.univ_nonempty).choose

theorem argmaxPredictor_spec {X : Type*} {L : ℕ} [NeZero L] (η : X → PMF (Fin L))
    (x : X) (y : Fin L) :
    (η x y).toReal ≤ (η x (argmaxPredictor η x)).toReal :=
  (Finset.exists_max_image Finset.univ (fun y ↦ (η x y).toReal) Finset.univ_nonempty).choose_spec.2
    y (Finset.mem_univ y)

/-- Log-loss (cross-entropy loss) $\ell_{\log}(y, z) = -\log \mathrm{softmax}(z)_y$ for logit
vector $z \in \mathbb{R}^L$. -/
noncomputable def logLoss {L : ℕ} [NeZero L] (y : Fin L) (z : Fin L → ℝ) : ℝ :=
  -Real.log (softmax z y).toReal

theorem logLoss_def {L : ℕ} [NeZero L] (y : Fin L) (z : Fin L → ℝ) :
    logLoss y z = -Real.log (softmax z y).toReal := rfl

theorem logLoss_nonneg {L : ℕ} [NeZero L] (y : Fin L) (z : Fin L → ℝ) :
    0 ≤ logLoss y z := by
  rw [logLoss_def, neg_nonneg]
  exact Real.log_nonpos (softmax_toReal_pos z y).le (softmax_toReal_le_one z y)

/-- Shannon entropy $H(p) = \sum_{y \in \mathcal{Y}} -p(y) \log p(y)$ of a finite-alphabet
probability mass function $p \in \mathrm{PMF}(\mathcal{Y})$ (with $0 \log 0 = 0$). -/
noncomputable def shannonEntropy {Y : Type*} [Fintype Y] (p : PMF Y) : ℝ :=
  ∑ y : Y, -(p y).toReal * Real.log (p y).toReal

theorem shannonEntropy_def {Y : Type*} [Fintype Y] (p : PMF Y) :
    shannonEntropy p = ∑ y : Y, -(p y).toReal * Real.log (p y).toReal := rfl

theorem shannonEntropy_nonneg {Y : Type*} [Fintype Y] (p : PMF Y) :
    0 ≤ shannonEntropy p := by
  rw [shannonEntropy_def]
  refine Finset.sum_nonneg fun y _ ↦ ?_
  have hp0 : 0 ≤ (p y).toReal := ENNReal.toReal_nonneg
  have hp1 : (p y).toReal ≤ 1 := by
    have hle : p y ≤ 1 := p.coe_le_one y
    simpa using (ENNReal.toReal_le_toReal (p.apply_ne_top y) ENNReal.one_ne_top).2 hle
  have hlog : Real.log (p y).toReal ≤ 0 := Real.log_nonpos hp0 hp1
  nlinarith

/-- Real-valued finite-alphabet Kullback–Leibler divergence
$\mathrm{KL}(p \Vert q) = \sum_{y \in \mathcal{Y}} p(y) \log (p(y) / q(y))$. -/
noncomputable def pmfKLDiv {Y : Type*} [Fintype Y] (p q : PMF Y) : ℝ :=
  ∑ y : Y, (p y).toReal * Real.log ((p y).toReal / (q y).toReal)

theorem pmfKLDiv_def {Y : Type*} [Fintype Y] (p q : PMF Y) :
    pmfKLDiv p q = ∑ y : Y, (p y).toReal * Real.log ((p y).toReal / (q y).toReal) := rfl

/-- Exact equality between `pmfKLDiv p q` and
`(InformationTheory.klDiv p.toMeasure q.toMeasure).toReal` whenever `q` has full support. -/
theorem pmfKLDiv_eq_toReal_klDiv {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] {p q : PMF Y} (hq : ∀ y, 0 < q y) :
    pmfKLDiv p q = (InformationTheory.klDiv p.toMeasure q.toMeasure).toReal := by
  have hac : p.toMeasure ≪ q.toMeasure :=
    Measure.AbsolutelyContinuous.mk fun s _ hqs ↦ by
      have hemp : s = ∅ := by
        ext y
        simp only [Set.mem_empty_iff_false, iff_false]
        intro hys
        have hle : q.toMeasure {y} ≤ q.toMeasure s := measure_mono (Set.singleton_subset_iff.2 hys)
        rw [hqs, nonpos_iff_eq_zero,
          q.toMeasure_apply_singleton y (measurableSet_singleton y)] at hle
        exact (hq y).ne' hle
      simp [hemp]
  have hrn (y : Y) :
      (p.toMeasure.rnDeriv q.toMeasure y).toReal = (p y).toReal / (q y).toReal := by
    have hset := Measure.setLIntegral_rnDeriv hac {y}
    rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
      p.toMeasure_apply_singleton y (measurableSet_singleton y),
      q.toMeasure_apply_singleton y (measurableSet_singleton y)] at hset
    have hqy0 : q y ≠ 0 := (hq y).ne'
    have hqy_top : q y ≠ ∞ := q.apply_ne_top y
    have hdiv : p.toMeasure.rnDeriv q.toMeasure y = p y / q y :=
      (ENNReal.eq_div_iff hqy0 hqy_top).2 (by simpa [mul_comm] using hset)
    rw [hdiv, ENNReal.toReal_div]
  rw [toReal_klDiv_of_measure_eq hac (by rw [measure_univ, measure_univ]),
    integral_fintype Integrable.of_finite, pmfKLDiv_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  simp only [Measure.real, p.toMeasure_apply_singleton y (measurableSet_singleton y),
    smul_eq_mul, llr_def, hrn]

theorem pmfKLDiv_nonneg {Y : Type*} [Fintype Y] {p q : PMF Y} (hq : ∀ y, 0 < q y) :
    0 ≤ pmfKLDiv p q := by
  let _ : MeasurableSpace Y := ⊤
  have _ : MeasurableSingletonClass Y := ⟨fun _ ↦ trivial⟩
  rw [pmfKLDiv_eq_toReal_klDiv hq]
  exact ENNReal.toReal_nonneg

end FiniteAlphabet

/-! ### Joint distribution disintegration, conditional risk, and rejection risk -/

section JointMeasureDef

variable {X Y Y' : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- Joint distribution $P(x, y) = P_{\mathrm{x}}(x) \cdot \eta^\star_y(x)$ on
$\mathcal{X} \times \mathcal{Y}$ assembled from marginal $P_{\mathrm{x}}$ and Bayes posterior
$\eta^\star : \mathcal{X} \to \mathrm{PMF}(\mathcal{Y})$. -/
noncomputable def jointMeasure (P_x : Measure X) (ηStar : X → PMF Y) : Measure (X × Y) :=
  P_x.bind (fun x ↦ (ηStar x).toMeasure.map (fun y ↦ (x, y)))

theorem jointMeasure_def (P_x : Measure X) (ηStar : X → PMF Y) :
    jointMeasure P_x ηStar = P_x.bind (fun x ↦ (ηStar x).toMeasure.map (fun y ↦ (x, y))) := rfl

/-- Post-hoc rejection risk objective (Eq. 2 of `arXiv:2505.05273v1`):
$\mathbb{E}_{(X, Y) \sim P}[(1 - r(X))\,\ell(Y, h(X))] + c\,P[r(X) = 1]$. -/
noncomputable def rejectionRisk (P : Measure (X × Y)) (ℓ : Y → Y' → ℝ) (h : X → Y')
    (c : ℝ) (r : X → Bool) : ℝ :=
  ∫ z : X × Y, (1 - rejectorIndicator r z.1) * ℓ z.2 (h z.1) ∂P +
    c * P.real {z : X × Y | r z.1 = true}

theorem rejectionRisk_def (P : Measure (X × Y)) (ℓ : Y → Y' → ℝ) (h : X → Y')
    (c : ℝ) (r : X → Bool) :
    rejectionRisk P ℓ h c r =
      ∫ z : X × Y, (1 - rejectorIndicator r z.1) * ℓ z.2 (h z.1) ∂P +
        c * P.real {z : X × Y | r z.1 = true} := rfl

end JointMeasureDef

section CondRiskDef

variable {X Y Y' : Type*} [Fintype Y]

/-- Conditional risk $\mathbb{E}_{Y \sim \eta^\star(x)}[\ell(Y, h(x))]$ at input
$x \in \mathcal{X}$. -/
noncomputable def condRisk (ℓ : Y → Y' → ℝ) (h : X → Y') (ηStar : X → PMF Y) (x : X) : ℝ :=
  ∑ y : Y, (ηStar x y).toReal * ℓ y (h x)

theorem condRisk_def (ℓ : Y → Y' → ℝ) (h : X → Y') (ηStar : X → PMF Y) (x : X) :
    condRisk ℓ h ηStar x = ∑ y : Y, (ηStar x y).toReal * ℓ y (h x) := rfl

theorem condRisk_nonneg {ℓ : Y → Y' → ℝ} (hℓ : ∀ y z, 0 ≤ ℓ y z) (h : X → Y')
    (ηStar : X → PMF Y) (x : X) :
    0 ≤ condRisk ℓ h ηStar x := by
  rw [condRisk_def]
  exact Finset.sum_nonneg fun y _ ↦ mul_nonneg ENNReal.toReal_nonneg (hℓ y (h x))

end CondRiskDef

section JointMeasureProps

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

private lemma measurable_pair_const_left (x : X) : Measurable fun y : Y ↦ (x, y) :=
  measurable_const.prodMk measurable_id

private lemma measurable_eta_apply [MeasurableSingletonClass Y] {ηStar : X → PMF Y}
    (hη : Measurable fun x ↦ (ηStar x).toMeasure) (y : Y) :
    Measurable fun x : X ↦ ηStar x y := by
  have hsing : Measurable fun x : X ↦ (ηStar x).toMeasure {y} :=
    (Measure.measurable_coe (measurableSet_singleton y)).comp hη
  convert hsing using 1
  ext x
  exact ((ηStar x).toMeasure_apply_singleton y (measurableSet_singleton y)).symm

private lemma measurable_fiberMap [Finite Y] [MeasurableSingletonClass Y] (ηStar : X → PMF Y)
    (hη : Measurable fun x ↦ (ηStar x).toMeasure) :
    Measurable fun x : X ↦ (ηStar x).toMeasure.map (fun y : Y ↦ (x, y)) := by
  classical
  let _ := Fintype.ofFinite Y
  refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
  have h1 : (fun x : X ↦ ((ηStar x).toMeasure.map (fun y : Y ↦ (x, y))) s) =
      fun x : X ↦ ∑ y : Y, if (x, y) ∈ s then ηStar x y else 0 := by
    ext x
    rw [Measure.map_apply (measurable_pair_const_left x) hs,
      (ηStar x).toMeasure_apply ((measurable_pair_const_left x) hs), tsum_fintype]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hxy : (x, y) ∈ s <;> simp [hxy]
  rw [h1]
  refine Finset.measurable_sum Finset.univ fun y _ ↦ ?_
  have hset : MeasurableSet {x : X | (x, y) ∈ s} :=
    (measurable_id.prodMk measurable_const) hs
  exact Measurable.ite hset (measurable_eta_apply hη y) measurable_const

/-- `jointMeasure P_x ηStar` is a probability measure whenever `P_x` is a probability measure and
`x ↦ (ηStar x).toMeasure` is measurable. -/
theorem isProbabilityMeasure_jointMeasure [Finite Y] [MeasurableSingletonClass Y]
    (P_x : Measure X) [IsProbabilityMeasure P_x]
    {ηStar : X → PMF Y} (hη : Measurable fun x ↦ (ηStar x).toMeasure) :
    IsProbabilityMeasure (jointMeasure P_x ηStar) := by
  refine ⟨?_⟩
  rw [jointMeasure_def,
    Measure.bind_apply MeasurableSet.univ (measurable_fiberMap ηStar hη).aemeasurable]
  have hfiber : ∀ x : X, ((ηStar x).toMeasure.map (fun y : Y ↦ (x, y))) Set.univ = 1 := by
    intro x
    rw [Measure.map_apply (measurable_pair_const_left x) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]
  simp_rw [hfiber]
  simp

/-- The first marginal `(jointMeasure P_x ηStar).fst` recovers `P_x`. -/
theorem fst_jointMeasure [Finite Y] [MeasurableSingletonClass Y]
    (P_x : Measure X) {ηStar : X → PMF Y}
    (hη : Measurable fun x ↦ (ηStar x).toMeasure) :
    (jointMeasure P_x ηStar).fst = P_x := by
  ext s hs
  rw [Measure.fst_apply hs, jointMeasure_def,
    Measure.bind_apply (measurable_fst hs) (measurable_fiberMap ηStar hη).aemeasurable]
  have hfiber : ∀ x : X, ((ηStar x).toMeasure.map (fun y : Y ↦ (x, y))) (Prod.fst ⁻¹' s) =
      s.indicator 1 x := by
    intro x
    rw [Measure.map_apply (measurable_pair_const_left x) (measurable_fst hs)]
    by_cases hxs : x ∈ s
    · have hpre : (fun y : Y ↦ (x, y)) ⁻¹' (Prod.fst ⁻¹' s) = Set.univ := by ext y; simp [hxs]
      rw [hpre, measure_univ, Set.indicator_of_mem hxs, Pi.one_apply]
    · have hpre : (fun y : Y ↦ (x, y)) ⁻¹' (Prod.fst ⁻¹' s) = ∅ := by ext y; simp [hxs]
      rw [hpre, measure_empty, Set.indicator_of_notMem hxs]
  simp_rw [hfiber]
  exact lintegral_indicator_one hs

end JointMeasureProps

section RejectionRisk

variable {X Y Y' : Type*} [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
  [MeasurableSingletonClass Y]

private lemma lintegral_jointMeasure {P_x : Measure X}
    {ηStar : X → PMF Y} (hη : Measurable fun x ↦ (ηStar x).toMeasure)
    {g : X × Y → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z : X × Y, g z ∂(jointMeasure P_x ηStar) =
      ∫⁻ x : X, ∑ y : Y, (ηStar x y) * g (x, y) ∂P_x := by
  rw [jointMeasure_def,
    Measure.lintegral_bind (measurable_fiberMap ηStar hη).aemeasurable hg.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  rw [lintegral_map hg (measurable_pair_const_left x), lintegral_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [(ηStar x).toMeasure_apply_singleton y (measurableSet_singleton y), mul_comm]

/-- Tower / disintegration formula for Bochner expectations under `jointMeasure P_x ηStar`. -/
theorem integral_jointMeasure {P_x : Measure X}
    {ηStar : X → PMF Y} (hη : Measurable fun x ↦ (ηStar x).toMeasure)
    {g : X × Y → ℝ} (hg_meas : Measurable g)
    (hg : Integrable g (jointMeasure P_x ηStar)) :
    ∫ z : X × Y, g z ∂(jointMeasure P_x ηStar) =
      ∫ x : X, ∑ y : Y, (ηStar x y).toReal * g (x, y) ∂P_x := by
  have hg_pos := lintegral_jointMeasure (P_x := P_x) hη (ENNReal.measurable_ofReal.comp hg_meas)
  have hg_neg := lintegral_jointMeasure (P_x := P_x) hη (ENNReal.measurable_ofReal.comp hg_meas.neg)
  dsimp only [Function.comp_apply, Pi.neg_apply] at hg_pos hg_neg
  have h_eq : ∀ x : X,
      (∫⁻ y : Y, ENNReal.ofReal (g (x, y)) ∂(ηStar x).toMeasure) =
        ∑ y : Y, (ηStar x y) * ENNReal.ofReal (g (x, y)) := by
    intro x
    rw [lintegral_fintype]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [(ηStar x).toMeasure_apply_singleton y (measurableSet_singleton y), mul_comm]
  have h_eq_neg : ∀ x : X,
      (∫⁻ y : Y, ENNReal.ofReal (-g (x, y)) ∂(ηStar x).toMeasure) =
        ∑ y : Y, (ηStar x y) * ENNReal.ofReal (-g (x, y)) := by
    intro x
    rw [lintegral_fintype]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [(ηStar x).toMeasure_apply_singleton y (measurableSet_singleton y), mul_comm]
  have hint_x : ∀ x : X, Integrable (fun y : Y ↦ g (x, y)) (ηStar x).toMeasure :=
    fun _ ↦ Integrable.of_finite
  have h_fiber : ∀ x : X,
      (∑ y : Y, (ηStar x y).toReal * g (x, y)) =
        (∑ y : Y, (ηStar x y) * ENNReal.ofReal (g (x, y))).toReal -
          (∑ y : Y, (ηStar x y) * ENNReal.ofReal (-g (x, y))).toReal := by
    intro x
    rw [← h_eq x, ← h_eq_neg x,
      ← integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hint_x x),
      integral_fintype Integrable.of_finite]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp [Measure.real, (ηStar x).toMeasure_apply_singleton y (measurableSet_singleton y)]
  have hpos_ne_top :
      (∫⁻ x : X, ∑ y : Y, (ηStar x y) * ENNReal.ofReal (g (x, y)) ∂P_x) ≠ ∞ := by
    rw [← hg_pos]
    exact ((lintegral_mono fun z ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)).trans_lt hg.2).ne
  have hneg_ne_top :
      (∫⁻ x : X, ∑ y : Y, (ηStar x y) * ENNReal.ofReal (-g (x, y)) ∂P_x) ≠ ∞ := by
    rw [← hg_neg]
    exact ((lintegral_mono fun z ↦ by
      rw [Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (neg_le_abs _)).trans_lt hg.2).ne
  have h_pos_int : Integrable
      (fun x : X ↦ (∑ y : Y, (ηStar x y) * ENNReal.ofReal (g (x, y))).toReal) P_x := by
    refine ⟨?_, ?_⟩
    · refine ENNReal.measurable_toReal.comp (Finset.measurable_sum Finset.univ fun y _ ↦ ?_)
        |>.aestronglyMeasurable (μ := P_x)
      exact (measurable_eta_apply hη y).mul (ENNReal.measurable_ofReal.comp
        (hg_meas.comp (measurable_id.prodMk measurable_const)))
    · have h_enorm_le : ∀ x : X,
          ‖(∑ y : Y, (ηStar x y) * ENNReal.ofReal (g (x, y))).toReal‖ₑ ≤
            ∑ y : Y, (ηStar x y) * ENNReal.ofReal (g (x, y)) := by
        intro x
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_toReal_le
      exact (lintegral_mono h_enorm_le).trans_lt (Ne.lt_top hpos_ne_top)
  have h_neg_int : Integrable
      (fun x : X ↦ (∑ y : Y, (ηStar x y) * ENNReal.ofReal (-g (x, y))).toReal) P_x := by
    refine ⟨?_, ?_⟩
    · refine ENNReal.measurable_toReal.comp (Finset.measurable_sum Finset.univ fun y _ ↦ ?_)
        |>.aestronglyMeasurable (μ := P_x)
      exact (measurable_eta_apply hη y).mul (ENNReal.measurable_ofReal.comp
        (hg_meas.neg.comp (measurable_id.prodMk measurable_const)))
    · have h_enorm_le : ∀ x : X,
          ‖(∑ y : Y, (ηStar x y) * ENNReal.ofReal (-g (x, y))).toReal‖ₑ ≤
            ∑ y : Y, (ηStar x y) * ENNReal.ofReal (-g (x, y)) := by
        intro x
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg]
        exact ENNReal.ofReal_toReal_le
      exact (lintegral_mono h_enorm_le).trans_lt (Ne.lt_top hneg_ne_top)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hg, hg_pos, hg_neg,
    ← integral_toReal _ (ae_of_all _ fun x ↦ ?_),
    ← integral_toReal _ (ae_of_all _ fun x ↦ ?_),
    ← integral_sub h_pos_int h_neg_int]
  · refine integral_congr_ae (ae_of_all _ fun x ↦ (h_fiber x).symm)
  · exact (Finset.measurable_sum Finset.univ fun y _ ↦
      (measurable_eta_apply hη y).mul (ENNReal.measurable_ofReal.comp
        (hg_meas.neg.comp (measurable_id.prodMk measurable_const)))).aemeasurable
  · exact Ne.lt_top (ENNReal.sum_ne_top.2 fun y _ ↦
      ENNReal.mul_ne_top ((ηStar x).apply_ne_top y) ENNReal.ofReal_ne_top)
  · exact (Finset.measurable_sum Finset.univ fun y _ ↦
      (measurable_eta_apply hη y).mul (ENNReal.measurable_ofReal.comp
        (hg_meas.comp (measurable_id.prodMk measurable_const)))).aemeasurable
  · exact Ne.lt_top (ENNReal.sum_ne_top.2 fun y _ ↦
      ENNReal.mul_ne_top ((ηStar x).apply_ne_top y) ENNReal.ofReal_ne_top)

private lemma measurable_prod_of_sections {Y₀ : Type*} [Finite Y₀] [MeasurableSpace Y₀]
    [MeasurableSingletonClass Y₀] {ℓ : Y₀ → Y' → ℝ} {h : X → Y'}
    (hℓ : ∀ y, Measurable fun x ↦ ℓ y (h x)) :
    Measurable fun z : X × Y₀ ↦ ℓ z.2 (h z.1) := by
  classical
  let _ := Fintype.ofFinite Y₀
  have heq : (fun z : X × Y₀ ↦ ℓ z.2 (h z.1)) =
      fun z ↦ ∑ y : Y₀, if z.2 = y then ℓ y (h z.1) else 0 := by
    ext ⟨x, y⟩; simp
  rw [heq]
  exact Finset.measurable_sum Finset.univ fun y _ ↦
    Measurable.ite (measurable_snd (measurableSet_singleton y))
      ((hℓ y).comp measurable_fst) measurable_const

/-- Measurability of `condRisk ℓ h ηStar` when `x ↦ (ηStar x).toMeasure` and `x ↦ ℓ y (h x)`
are measurable. -/
theorem measurable_condRisk {ηStar : X → PMF Y} (hη : Measurable fun x ↦ (ηStar x).toMeasure)
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ : ∀ y, Measurable fun x ↦ ℓ y (h x)) :
    Measurable (condRisk ℓ h ηStar) := by
  refine Finset.measurable_sum Finset.univ fun y _ ↦ ?_
  exact (ENNReal.measurable_toReal.comp (measurable_eta_apply hη y)).mul (hℓ y)

/-- Integrability of `condRisk ℓ h ηStar` under `P_x` when `(x, y) ↦ ℓ y (h x)` is integrable
under `jointMeasure P_x ηStar`. -/
theorem integrable_condRisk {P_x : Measure X}
    {ηStar : X → PMF Y} (hη : Measurable fun x ↦ (ηStar x).toMeasure)
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ : ∀ y, Measurable fun x ↦ ℓ y (h x))
    (hint : Integrable (fun z : X × Y ↦ ℓ z.2 (h z.1)) (jointMeasure P_x ηStar)) :
    Integrable (condRisk ℓ h ηStar) P_x := by
  refine ⟨(measurable_condRisk hη hℓ).aestronglyMeasurable (μ := P_x), ?_⟩
  have hbound : ∀ x : X, (‖condRisk ℓ h ηStar x‖ₑ : ℝ≥0∞) ≤
      ∑ y : Y, (ηStar x y) * ‖ℓ y (h x)‖ₑ := by
    intro x
    rw [condRisk_def, Real.eNorm_eq_ofReal_abs]
    calc
      ENNReal.ofReal |∑ y : Y, (ηStar x y).toReal * ℓ y (h x)|
        ≤ ENNReal.ofReal (∑ y : Y, |(ηStar x y).toReal * ℓ y (h x)|) :=
          ENNReal.ofReal_le_ofReal (Finset.abs_sum_le_sum_abs _ _)
      _ = ∑ y : Y, ENNReal.ofReal |(ηStar x y).toReal * ℓ y (h x)| :=
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _
      _ = ∑ y : Y, (ηStar x y) * ‖ℓ y (h x)‖ₑ := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [abs_mul, abs_of_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal ((ηStar x).apply_ne_top y), Real.eNorm_eq_ofReal_abs]
  exact (lintegral_mono hbound).trans_lt
    ((lintegral_jointMeasure (P_x := P_x) hη (measurable_prod_of_sections hℓ).eNorm) ▸ hint.2)

/-- Marginalized risk decomposition for `rejectionRisk` under `jointMeasure P_x ηStar`. -/
theorem rejectionRisk_eq_integral {P_x : Measure X} [IsProbabilityMeasure P_x]
    {ηStar : X → PMF Y} (hη : Measurable fun x ↦ (ηStar x).toMeasure)
    {ℓ : Y → Y' → ℝ} {h : X → Y'} (hℓ : ∀ y, Measurable fun x ↦ ℓ y (h x))
    (hint : Integrable (fun z : X × Y ↦ ℓ z.2 (h z.1)) (jointMeasure P_x ηStar))
    (c : ℝ) {r : X → Bool} (hr : Measurable r) :
    rejectionRisk (jointMeasure P_x ηStar) ℓ h c r =
      ∫ x : X, (condRisk ℓ h ηStar x +
        rejectorIndicator r x * (c - condRisk ℓ h ηStar x)) ∂P_x := by
  have _ : IsProbabilityMeasure (jointMeasure P_x ηStar) :=
    isProbabilityMeasure_jointMeasure P_x hη
  have hr_ind : Measurable fun z : X × Y ↦ 1 - rejectorIndicator r z.1 :=
    measurable_const.sub ((measurable_rejectorIndicator hr).comp measurable_fst)
  have hm_loss : Measurable fun z : X × Y ↦ ℓ z.2 (h z.1) :=
    measurable_prod_of_sections hℓ
  have hint_r : Integrable (fun z : X × Y ↦ (1 - rejectorIndicator r z.1) * ℓ z.2 (h z.1))
      (jointMeasure P_x ηStar) := by
    refine hint.bdd_mul (c := 1) (hr_ind.aestronglyMeasurable (μ := jointMeasure P_x ηStar))
      (ae_of_all _ fun z ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (rejectorIndicator_le_one r z.1))]
    linarith [rejectorIndicator_nonneg r z.1]
  have hset : {z : X × Y | r z.1 = true} = Prod.fst ⁻¹' {x : X | r x = true} := rfl
  have hmeas_set : MeasurableSet {x : X | r x = true} := hr (measurableSet_singleton true)
  have hprob : (jointMeasure P_x ηStar).real {z : X × Y | r z.1 = true} =
      ∫ x : X, rejectorIndicator r x ∂P_x := by
    rw [hset, Measure.real, ← Measure.fst_apply hmeas_set, fst_jointMeasure P_x hη]
    have h_ind_eq : rejectorIndicator r = {x : X | r x = true}.indicator (fun _ ↦ (1 : ℝ)) := by
      ext x
      by_cases hx : r x = true <;> simp [hx]
    rw [h_ind_eq, integral_indicator_const 1 hmeas_set, smul_eq_mul, mul_one]
    rfl
  have hrisk_int : Integrable (condRisk ℓ h ηStar) P_x :=
    integrable_condRisk hη hℓ hint
  have h1 := integral_jointMeasure hη (hr_ind.mul hm_loss) hint_r
  dsimp only [Pi.mul_apply] at h1
  have h1_simp :
      (fun x : X ↦ ∑ y : Y, (ηStar x y).toReal * ((1 - rejectorIndicator r x) * ℓ y (h x))) =
        fun x : X ↦ (1 - rejectorIndicator r x) * condRisk ℓ h ηStar x := by
    ext x
    rw [condRisk_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ by ring
  have hleft_int : Integrable (fun x : X ↦ (1 - rejectorIndicator r x) * condRisk ℓ h ηStar x)
      P_x := by
    refine hrisk_int.bdd_mul (c := 1)
      ((measurable_const.sub (measurable_rejectorIndicator hr)).aestronglyMeasurable (μ := P_x))
      (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (rejectorIndicator_le_one r x))]
    linarith [rejectorIndicator_nonneg r x]
  have hind_int' : Integrable (rejectorIndicator r) P_x := by
    simpa only [mul_one] using (integrable_const (1 : ℝ)).bdd_mul (c := 1)
      ((measurable_rejectorIndicator hr).aestronglyMeasurable (μ := P_x))
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (rejectorIndicator_nonneg r x)]
        exact rejectorIndicator_le_one r x)
  rw [rejectionRisk_def, h1, h1_simp, hprob, ← integral_const_mul,
    ← integral_add hleft_int (hind_int'.const_mul c)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)

end RejectionRisk

end Papers.arxiv_2505_05273
