module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyu Bell Pan, Damon L. Woodard,
   "Efficient Generalization via Multimodal Co-Training under Data Scarcity and Distribution
   Shift", arXiv:2510.07509 (v1), https://arxiv.org/abs/2510.07509. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.EmpiricalProcess.Shattering
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Independence.Conditional

import Mathlib.Tactic

/-!
# Preliminaries for Two-View Multimodal Co-Training

Foundational definitions and risk/disagreement identities for two-view binary multimodal
co-training on general measurable input spaces $\mathcal{X}_1, \mathcal{X}_2$ and Boolean labels
$\mathcal{Y} = \{\mathrm{false}, \mathrm{true}\}$: binary 0–1 loss, view and label coordinate
projections, input marginal distribution, population risk $R(h)$, empirical risk
$\hat{R}_{N_L}(h)$, indicator-function and measure bridges for 0–1 classification errors,
population and empirical view disagreement rates $d(h^{(1)}, h^{(2)})$ and $A(h)$, consensus
triangle inequality, agreement loss $\mathcal{L}_{\mathrm{agree}}$, and combined training
objective $\mathcal{L}_{\mathrm{total}}$.

## Main declarations

- `Papers.«arxiv-2510.07509».zeroOneLoss`, `Papers.«arxiv-2510.07509».zeroOneLoss_def`,
  `Papers.«arxiv-2510.07509».zeroOneLoss_self`, `Papers.«arxiv-2510.07509».zeroOneLoss_ne`,
  `Papers.«arxiv-2510.07509».zeroOneLoss_nonneg`,
  `Papers.«arxiv-2510.07509».zeroOneLoss_le_one`,
  `Papers.«arxiv-2510.07509».abs_zeroOneLoss_le_one`,
  `Papers.«arxiv-2510.07509».abs_zeroOneLoss_sub_le_one`,
  `Papers.«arxiv-2510.07509».measurable_zeroOneLoss`: binary 0–1 classification loss and its
  envelope and measurability properties.
- `Papers.«arxiv-2510.07509».viewOneProj`, `Papers.«arxiv-2510.07509».viewTwoProj`,
  `Papers.«arxiv-2510.07509».labelProj`, `Papers.«arxiv-2510.07509».inputProj`,
  `Papers.«arxiv-2510.07509».inputMarginal`,
  `Papers.«arxiv-2510.07509».instIsProbabilityMeasureInputMarginal`,
  `Papers.«arxiv-2510.07509».inputMarginal_apply`,
  `Papers.«arxiv-2510.07509».inputMarginal_real_apply`: coordinate projections and input
  marginal distribution $P_X$ on $\mathcal{X}_1 \times \mathcal{X}_2$.
- `Papers.«arxiv-2510.07509».trueRisk`, `Papers.«arxiv-2510.07509».viewOneRisk`,
  `Papers.«arxiv-2510.07509».viewTwoRisk`, `Papers.«arxiv-2510.07509».trueError`,
  `Papers.«arxiv-2510.07509».viewOneError`, `Papers.«arxiv-2510.07509».viewTwoError`,
  `Papers.«arxiv-2510.07509».errorEvent`, `Papers.«arxiv-2510.07509».trueRisk_nonneg`,
  `Papers.«arxiv-2510.07509».trueRisk_le`, `Papers.«arxiv-2510.07509».trueRisk_mono`,
  `Papers.«arxiv-2510.07509».zeroOneLoss_eq_errorEvent_indicator`,
  `Papers.«arxiv-2510.07509».trueError_eq_integral_indicator`,
  `Papers.«arxiv-2510.07509».trueError_eq_measureReal`,
  `Papers.«arxiv-2510.07509».viewOneError_eq_measureReal`,
  `Papers.«arxiv-2510.07509».viewTwoError_eq_measureReal`: population risks, 0–1 error
  events, and indicator/measure bridges.
- `Papers.«arxiv-2510.07509».empiricalRisk`, `Papers.«arxiv-2510.07509».empiricalError`,
  `Papers.«arxiv-2510.07509».empiricalError_eq_empiricalExpectation_indicator`,
  `Papers.«arxiv-2510.07509».empiricalError_nonneg`,
  `Papers.«arxiv-2510.07509».empiricalError_le_one`: labeled empirical risk $\hat{R}_{N_L}(h)$
  and empirical 0–1 error.
- `Papers.«arxiv-2510.07509».disagreementEvent`,
  `Papers.«arxiv-2510.07509».disagreementRate`,
  `Papers.«arxiv-2510.07509».empiricalDisagreement`,
  `Papers.«arxiv-2510.07509».disagreementRate_eq_integral_indicator`,
  `Papers.«arxiv-2510.07509».disagreementRate_eq_measureReal`,
  `Papers.«arxiv-2510.07509».trueError_le_disagreementRate_add_jointError`: population and
  empirical view disagreement rates and the consensus triangle inequality.
- `Papers.«arxiv-2510.07509».agreementLoss`, `Papers.«arxiv-2510.07509».sqAgreementLoss`,
  `Papers.«arxiv-2510.07509».totalTrainingLoss`,
  `Papers.«arxiv-2510.07509».sqAgreementLoss_nonneg`,
  `Papers.«arxiv-2510.07509».sqAgreementLoss_self`,
  `Papers.«arxiv-2510.07509».empiricalRisk_le_totalTrainingLoss`: unlabeled agreement loss
  $\mathcal{L}_{\mathrm{agree}}$ and combined co-training objective
  $\mathcal{L}_{\mathrm{total}}$.

## Source correspondence

Formalizes Section 2 (`\label{sec:prelim}` / Subsections 2.1–2.3, compiled lines 133–163) of
Tianyu Bell Pan and Damon L. Woodard, *Efficient Generalization via Multimodal Co-Training under
Data Scarcity and Distribution Shift*, `arXiv:2510.07509v1`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_07509

open MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal

/-! ### 1. Binary 0–1 Loss -/

section ZeroOneLoss

/-- Binary 0–1 classification loss $\ell_{0\text{–}1}(\hat{y}, y) = \mathbf{1}\{\hat{y} \neq y\}$
taking value `0` on matching Boolean labels and `1` on mismatching labels. -/
def zeroOneLoss (yHat y : Bool) : ℝ :=
  if yHat = y then 0 else 1

/-- Definitional expansion of `zeroOneLoss`. -/
lemma zeroOneLoss_def (yHat y : Bool) :
    zeroOneLoss yHat y = if yHat = y then 0 else 1 :=
  rfl

/-- The 0–1 loss vanishes when the predicted and true Boolean labels coincide. -/
@[simp, grind =] theorem zeroOneLoss_self (y : Bool) : zeroOneLoss y y = 0 := by
  cases y <;> rfl

/-- The 0–1 loss equals `1` when the predicted and true Boolean labels differ. -/
@[simp, grind =] theorem zeroOneLoss_ne {yHat y : Bool} (h : yHat ≠ y) :
    zeroOneLoss yHat y = 1 := by
  cases yHat <;> cases y
  · exact absurd rfl h
  · rfl
  · rfl
  · exact absurd rfl h

/-- Nonnegativity of `zeroOneLoss`. -/
theorem zeroOneLoss_nonneg (yHat y : Bool) : 0 ≤ zeroOneLoss yHat y := by
  by_cases h : yHat = y <;> simp [h]

/-- Upper bound `zeroOneLoss yHat y ≤ 1`. -/
theorem zeroOneLoss_le_one (yHat y : Bool) : zeroOneLoss yHat y ≤ 1 := by
  by_cases h : yHat = y <;> simp [h]

/-- Absolute-value envelope `|zeroOneLoss yHat y| ≤ 1`. -/
theorem abs_zeroOneLoss_le_one (yHat y : Bool) : |zeroOneLoss yHat y| ≤ 1 :=
  (abs_of_nonneg (zeroOneLoss_nonneg yHat y)).trans_le (zeroOneLoss_le_one yHat y)

/-- Pairwise oscillation bound `|zeroOneLoss yHat₁ y₁ - zeroOneLoss yHat₂ y₂| ≤ 1`. -/
theorem abs_zeroOneLoss_sub_le_one (yHat₁ y₁ yHat₂ y₂ : Bool) :
    |zeroOneLoss yHat₁ y₁ - zeroOneLoss yHat₂ y₂| ≤ 1 := by
  have h₁0 := zeroOneLoss_nonneg yHat₁ y₁
  have h₁1 := zeroOneLoss_le_one yHat₁ y₁
  have h₂0 := zeroOneLoss_nonneg yHat₂ y₂
  have h₂1 := zeroOneLoss_le_one yHat₂ y₂
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Borel measurability of the uncurried binary 0–1 loss on `Bool × Bool`. -/
@[fun_prop] theorem measurable_zeroOneLoss : Measurable (Function.uncurry zeroOneLoss) :=
  Measurable.of_discrete

end ZeroOneLoss

/-! ### 2. View and Label Projections & Input Marginal -/

section ProjectionsAndMarginal

/-- Projection onto the first modality $\mathcal{X}_1$ from a labeled two-view example. -/
def viewOneProj {X₁ X₂ : Type*} (z : X₁ × X₂ × Bool) : X₁ :=
  z.1

/-- Definitional expansion of `viewOneProj`. -/
lemma viewOneProj_def {X₁ X₂ : Type*} (z : X₁ × X₂ × Bool) : viewOneProj z = z.1 :=
  rfl

/-- Evaluation of `viewOneProj`. -/
@[simp] theorem viewOneProj_apply {X₁ X₂ : Type*} (z : X₁ × X₂ × Bool) :
    viewOneProj z = z.1 :=
  rfl

/-- Projection onto the second modality $\mathcal{X}_2$ from a labeled two-view example. -/
def viewTwoProj {X₁ X₂ : Type*} (z : X₁ × X₂ × Bool) : X₂ :=
  z.2.1

/-- Definitional expansion of `viewTwoProj`. -/
lemma viewTwoProj_def {X₁ X₂ : Type*} (z : X₁ × X₂ × Bool) : viewTwoProj z = z.2.1 :=
  rfl

/-- Evaluation of `viewTwoProj`. -/
@[simp] theorem viewTwoProj_apply {X₁ X₂ : Type*} (z : X₁ × X₂ × Bool) :
    viewTwoProj z = z.2.1 :=
  rfl

/-- Projection onto the Boolean label $\mathcal{Y}$ from a labeled two-view example. -/
def labelProj {X₁ X₂ : Type*} (z : X₁ × X₂ × Bool) : Bool :=
  z.2.2

/-- Definitional expansion of `labelProj`. -/
lemma labelProj_def {X₁ X₂ : Type*} (z : X₁ × X₂ × Bool) : labelProj z = z.2.2 :=
  rfl

/-- Evaluation of `labelProj`. -/
@[simp] theorem labelProj_apply {X₁ X₂ : Type*} (z : X₁ × X₂ × Bool) :
    labelProj z = z.2.2 :=
  rfl

/-- Projection onto the two-view input pair $\mathcal{X}_1 \times \mathcal{X}_2$. -/
def inputProj {X₁ X₂ : Type*} (z : X₁ × X₂ × Bool) : X₁ × X₂ :=
  (z.1, z.2.1)

/-- Definitional expansion of `inputProj`. -/
lemma inputProj_def {X₁ X₂ : Type*} (z : X₁ × X₂ × Bool) :
    inputProj z = (z.1, z.2.1) :=
  rfl

/-- Evaluation of `inputProj`. -/
@[simp] theorem inputProj_apply {X₁ X₂ : Type*} (z : X₁ × X₂ × Bool) :
    inputProj z = (z.1, z.2.1) :=
  rfl

/-- Measurability of the first-view projection `viewOneProj`. -/
@[fun_prop] theorem measurable_viewOneProj {X₁ X₂ : Type*} [MeasurableSpace X₁]
    [MeasurableSpace X₂] :
    Measurable (viewOneProj : X₁ × X₂ × Bool → X₁) :=
  measurable_fst

/-- Measurability of the second-view projection `viewTwoProj`. -/
@[fun_prop] theorem measurable_viewTwoProj {X₁ X₂ : Type*} [MeasurableSpace X₁]
    [MeasurableSpace X₂] :
    Measurable (viewTwoProj : X₁ × X₂ × Bool → X₂) :=
  measurable_fst.comp measurable_snd

/-- Measurability of the label projection `labelProj`. -/
@[fun_prop] theorem measurable_labelProj {X₁ X₂ : Type*} [MeasurableSpace X₁]
    [MeasurableSpace X₂] :
    Measurable (labelProj : X₁ × X₂ × Bool → Bool) :=
  measurable_snd.comp measurable_snd

/-- Measurability of the two-view input projection `inputProj`. -/
@[fun_prop] theorem measurable_inputProj {X₁ X₂ : Type*} [MeasurableSpace X₁]
    [MeasurableSpace X₂] :
    Measurable (inputProj : X₁ × X₂ × Bool → X₁ × X₂) :=
  measurable_fst.prodMk (measurable_fst.comp measurable_snd)

/-- Input marginal distribution $P_X$ on $\mathcal{X}_1 \times \mathcal{X}_2$ obtained by
pushing forward a joint distribution $P$ on $\mathcal{X}_1 \times \mathcal{X}_2 \times \{0,1\}$
along `inputProj`. -/
noncomputable def inputMarginal {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) : Measure (X₁ × X₂) :=
  P.map inputProj

/-- Definitional expansion of `inputMarginal`. -/
lemma inputMarginal_def {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) :
    inputMarginal P = P.map inputProj :=
  rfl

/-- The input marginal of a probability measure is a probability measure. -/
instance instIsProbabilityMeasureInputMarginal {X₁ X₂ : Type*} [MeasurableSpace X₁]
    [MeasurableSpace X₂] (P : Measure (X₁ × X₂ × Bool)) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (inputMarginal P) :=
  (Measure.isProbabilityMeasure_map_iff measurable_inputProj.aemeasurable).mpr inferInstance

/-- Measure of a measurable input event $E \subseteq \mathcal{X}_1 \times \mathcal{X}_2$ under
`inputMarginal P`. -/
@[simp] theorem inputMarginal_apply {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) {E : Set (X₁ × X₂)} (hE : MeasurableSet E) :
    inputMarginal P E = P (inputProj ⁻¹' E) :=
  Measure.map_apply measurable_inputProj hE

/-- Real-valued measure of a measurable input event under `inputMarginal P`. -/
theorem inputMarginal_real_apply {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) {E : Set (X₁ × X₂)} (hE : MeasurableSet E) :
    (inputMarginal P).real E = P.real (inputProj ⁻¹' E) := by
  rw [Measure.real, inputMarginal_apply P hE, Measure.real]

end ProjectionsAndMarginal

/-! ### 3. True Risk, View Risks, and True 0–1 Error Rates -/

section TrueRiskAndError

/-- Population risk
$R(h) = \mathbb{E}_{((x^{(1)}, x^{(2)}), y) \sim P}[\ell(h(x^{(1)}, x^{(2)}), y)]$
of a joint binary classifier $h : \mathcal{X}_1 \times \mathcal{X}_2 \to \{0,1\}$ under loss
$\ell$ and joint distribution $P$. -/
noncomputable def trueRisk {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) (ℓ : Bool → Bool → ℝ) (h : X₁ × X₂ → Bool) : ℝ :=
  ∫ z, ℓ (h (z.1, z.2.1)) z.2.2 ∂P

/-- Definitional expansion of `trueRisk`. -/
lemma trueRisk_def {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) (ℓ : Bool → Bool → ℝ) (h : X₁ × X₂ → Bool) :
    trueRisk P ℓ h = ∫ z, ℓ (h (z.1, z.2.1)) z.2.2 ∂P :=
  rfl

/-- Population risk of a first-view classifier $h^{(1)} : \mathcal{X}_1 \to \{0,1\}$. -/
noncomputable def viewOneRisk {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) (ℓ : Bool → Bool → ℝ) (h₁ : X₁ → Bool) : ℝ :=
  trueRisk P ℓ (fun u ↦ h₁ u.1)

/-- Definitional expansion of `viewOneRisk`. -/
lemma viewOneRisk_def {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) (ℓ : Bool → Bool → ℝ) (h₁ : X₁ → Bool) :
    viewOneRisk P ℓ h₁ = trueRisk P ℓ (fun u ↦ h₁ u.1) :=
  rfl

/-- Population risk of a second-view classifier $h^{(2)} : \mathcal{X}_2 \to \{0,1\}$. -/
noncomputable def viewTwoRisk {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) (ℓ : Bool → Bool → ℝ) (h₂ : X₂ → Bool) : ℝ :=
  trueRisk P ℓ (fun u ↦ h₂ u.2)

/-- Definitional expansion of `viewTwoRisk`. -/
lemma viewTwoRisk_def {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) (ℓ : Bool → Bool → ℝ) (h₂ : X₂ → Bool) :
    viewTwoRisk P ℓ h₂ = trueRisk P ℓ (fun u ↦ h₂ u.2) :=
  rfl

/-- True 0–1 classification error rate $R_{0\text{–}1}(h)$ of a joint classifier $h$. -/
noncomputable def trueError {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) (h : X₁ × X₂ → Bool) : ℝ :=
  trueRisk P zeroOneLoss h

/-- Definitional expansion of `trueError`. -/
lemma trueError_def {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) (h : X₁ × X₂ → Bool) :
    trueError P h = trueRisk P zeroOneLoss h :=
  rfl

/-- True 0–1 classification error rate of a first-view classifier $h^{(1)}$. -/
noncomputable def viewOneError {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) (h₁ : X₁ → Bool) : ℝ :=
  viewOneRisk P zeroOneLoss h₁

/-- Definitional expansion of `viewOneError`. -/
lemma viewOneError_def {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) (h₁ : X₁ → Bool) :
    viewOneError P h₁ = viewOneRisk P zeroOneLoss h₁ :=
  rfl

/-- True 0–1 classification error rate of a second-view classifier $h^{(2)}$. -/
noncomputable def viewTwoError {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) (h₂ : X₂ → Bool) : ℝ :=
  viewTwoRisk P zeroOneLoss h₂

/-- Definitional expansion of `viewTwoError`. -/
lemma viewTwoError_def {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) (h₂ : X₂ → Bool) :
    viewTwoError P h₂ = viewTwoRisk P zeroOneLoss h₂ :=
  rfl

/-- Nonnegativity of `trueRisk` when the loss function is pointwise nonnegative. -/
theorem trueRisk_nonneg {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) {ℓ : Bool → Bool → ℝ} (hℓ : ∀ a b, 0 ≤ ℓ a b)
    (h : X₁ × X₂ → Bool) :
    0 ≤ trueRisk P ℓ h :=
  integral_nonneg fun z ↦ hℓ (h (z.1, z.2.1)) z.2.2

/-- Upper bound `trueRisk P ℓ h ≤ M` under a probability measure when $0 \le \ell \le M$ and $h$ is
measurable. -/
theorem trueRisk_le {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) [IsProbabilityMeasure P] {ℓ : Bool → Bool → ℝ} {M : ℝ}
    (hℓ₀ : ∀ a b, 0 ≤ ℓ a b) (hℓM : ∀ a b, ℓ a b ≤ M) {h : X₁ × X₂ → Bool}
    (hh : Measurable h) :
    trueRisk P ℓ h ≤ M := by
  have hint : Integrable (fun z : X₁ × X₂ × Bool ↦ ℓ (h (z.1, z.2.1)) z.2.2) P := by
    refine (integrable_const M).mono'
      ((Measurable.of_discrete : Measurable (Function.uncurry ℓ)).comp
        ((hh.comp measurable_inputProj).prodMk measurable_labelProj)).aestronglyMeasurable
      (ae_of_all P fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hℓ₀ _ _)]
    exact hℓM _ _
  refine (integral_mono hint (integrable_const M) fun z ↦ hℓM _ _).trans_eq ?_
  rw [integral_const, probReal_univ, one_smul]

private lemma integrable_loss_comp {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) [IsFiniteMeasure P] (ℓ : Bool → Bool → ℝ)
    {h : X₁ × X₂ → Bool} (hh : Measurable h) :
    Integrable (fun z : X₁ × X₂ × Bool ↦ ℓ (h (z.1, z.2.1)) z.2.2) P := by
  let B : ℝ := max (max |ℓ true true| |ℓ true false|) (max |ℓ false true| |ℓ false false|)
  refine (integrable_const B).mono'
    ((Measurable.of_discrete : Measurable (Function.uncurry ℓ)).comp
      ((hh.comp measurable_inputProj).prodMk measurable_labelProj)).aestronglyMeasurable
    (ae_of_all P fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  rcases Bool.dichotomy (h (z.1, z.2.1)) with h1 | h1 <;>
    rcases Bool.dichotomy z.2.2 with h2 | h2 <;>
    simp [B, h1, h2]

/-- Pointwise monotonicity of `trueRisk` in the loss function under a finite measure and
measurable classifier. -/
theorem trueRisk_mono {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) [IsFiniteMeasure P] {ℓ₁ ℓ₂ : Bool → Bool → ℝ}
    (hℓ : ∀ a b, ℓ₁ a b ≤ ℓ₂ a b) {h : X₁ × X₂ → Bool} (hh : Measurable h) :
    trueRisk P ℓ₁ h ≤ trueRisk P ℓ₂ h :=
  integral_mono (integrable_loss_comp P ℓ₁ hh) (integrable_loss_comp P ℓ₂ hh)
    fun z ↦ hℓ (h (z.1, z.2.1)) z.2.2

/-- Misclassification event $\{((x^{(1)}, x^{(2)}), y) \mid h(x^{(1)}, x^{(2)}) \neq y\}$ of a
joint binary classifier $h$. -/
def errorEvent {X₁ X₂ : Type*} (h : X₁ × X₂ → Bool) : Set (X₁ × X₂ × Bool) :=
  {z | h (z.1, z.2.1) ≠ z.2.2}

/-- Definitional expansion of `errorEvent`. -/
lemma errorEvent_def {X₁ X₂ : Type*} (h : X₁ × X₂ → Bool) :
    errorEvent h = {z | h (z.1, z.2.1) ≠ z.2.2} :=
  rfl

/-- Membership characterization for `errorEvent`. -/
@[simp] theorem mem_errorEvent_iff {X₁ X₂ : Type*} {h : X₁ × X₂ → Bool}
    {z : X₁ × X₂ × Bool} :
    z ∈ errorEvent h ↔ h (z.1, z.2.1) ≠ z.2.2 :=
  Iff.rfl

/-- Measurability of `errorEvent h` for measurable $h : \mathcal{X}_1 \times \mathcal{X}_2 \to
\{0,1\}$. -/
theorem measurableSet_errorEvent {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    {h : X₁ × X₂ → Bool} (hh : Measurable h) :
    MeasurableSet (errorEvent h) :=
  ((hh.comp measurable_inputProj).prodMk measurable_labelProj)
    (MeasurableSet.of_discrete : MeasurableSet {p : Bool × Bool | p.1 ≠ p.2})

/-- Pointwise equality between 0–1 loss and the indicator function of `errorEvent h`. -/
theorem zeroOneLoss_eq_errorEvent_indicator {X₁ X₂ : Type*} (h : X₁ × X₂ → Bool)
    (z : X₁ × X₂ × Bool) :
    zeroOneLoss (h (z.1, z.2.1)) z.2.2 =
      (errorEvent h).indicator (1 : X₁ × X₂ × Bool → ℝ) z := by
  by_cases hz : h (z.1, z.2.1) = z.2.2 <;> simp [errorEvent_def, hz]

/-- Integral-of-indicator representation of `trueError P h`. -/
theorem trueError_eq_integral_indicator {X₁ X₂ : Type*} [MeasurableSpace X₁]
    [MeasurableSpace X₂] (P : Measure (X₁ × X₂ × Bool)) (h : X₁ × X₂ → Bool) :
    trueError P h = ∫ z, (errorEvent h).indicator (1 : X₁ × X₂ × Bool → ℝ) z ∂P := by
  simp_rw [trueError_def, trueRisk_def, zeroOneLoss_eq_errorEvent_indicator]

/-- Measure-real bridge `trueError P h = P.real (errorEvent h)` for measurable classifiers. -/
theorem trueError_eq_measureReal {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) {h : X₁ × X₂ → Bool} (hh : Measurable h) :
    trueError P h = P.real (errorEvent h) := by
  rw [trueError_eq_integral_indicator, integral_indicator_one (measurableSet_errorEvent hh)]

/-- Measure-real bridge for `viewOneError P h₁`. -/
theorem viewOneError_eq_measureReal {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) {h₁ : X₁ → Bool} (hh₁ : Measurable h₁) :
    viewOneError P h₁ = P.real {z : X₁ × X₂ × Bool | h₁ z.1 ≠ z.2.2} := by
  rw [viewOneError_def, viewOneRisk_def]
  exact trueError_eq_measureReal P (hh₁.comp measurable_fst)

/-- Measure-real bridge for `viewTwoError P h₂`. -/
theorem viewTwoError_eq_measureReal {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) {h₂ : X₂ → Bool} (hh₂ : Measurable h₂) :
    viewTwoError P h₂ = P.real {z : X₁ × X₂ × Bool | h₂ z.2.1 ≠ z.2.2} := by
  rw [viewTwoError_def, viewTwoRisk_def]
  exact trueError_eq_measureReal P (hh₂.comp measurable_snd)

/-- Nonnegativity of `trueError`. -/
theorem trueError_nonneg {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) (h : X₁ × X₂ → Bool) :
    0 ≤ trueError P h :=
  trueRisk_nonneg P zeroOneLoss_nonneg h

/-- Unit upper bound `trueError P h ≤ 1` under a probability measure and measurable $h$. -/
theorem trueError_le_one {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) [IsProbabilityMeasure P] {h : X₁ × X₂ → Bool}
    (hh : Measurable h) :
    trueError P h ≤ 1 :=
  trueRisk_le P zeroOneLoss_nonneg zeroOneLoss_le_one hh

/-- Nonnegativity of `viewOneError`. -/
theorem viewOneError_nonneg {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) (h₁ : X₁ → Bool) :
    0 ≤ viewOneError P h₁ :=
  trueError_nonneg P (fun u ↦ h₁ u.1)

/-- Unit upper bound `viewOneError P h₁ ≤ 1` under a probability measure and measurable
$h^{(1)}$. -/
theorem viewOneError_le_one {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) [IsProbabilityMeasure P] {h₁ : X₁ → Bool}
    (hh₁ : Measurable h₁) :
    viewOneError P h₁ ≤ 1 :=
  trueError_le_one P (hh₁.comp measurable_fst)

/-- Nonnegativity of `viewTwoError`. -/
theorem viewTwoError_nonneg {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) (h₂ : X₂ → Bool) :
    0 ≤ viewTwoError P h₂ :=
  trueError_nonneg P (fun u ↦ h₂ u.2)

/-- Unit upper bound `viewTwoError P h₂ ≤ 1` under a probability measure and measurable
$h^{(2)}$. -/
theorem viewTwoError_le_one {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) [IsProbabilityMeasure P] {h₂ : X₂ → Bool}
    (hh₂ : Measurable h₂) :
    viewTwoError P h₂ ≤ 1 :=
  trueError_le_one P (hh₂.comp measurable_snd)

end TrueRiskAndError

/-! ### 4. Empirical Risk and Empirical 0–1 Error -/

section EmpiricalRiskAndError

/-- Empirical risk $\hat{R}_{N_L}(h) = \frac{1}{N_L} \sum_{i=1}^{N_L}
\ell(h(x_i^{(1)}, x_i^{(2)}), y_i)$ on a finite labeled sample $S$. -/
noncomputable def empiricalRisk {X₁ X₂ : Type*} {N_L : ℕ}
    (S : Fin N_L → X₁ × X₂ × Bool) (ℓ : Bool → Bool → ℝ) (h : X₁ × X₂ → Bool) : ℝ :=
  empiricalExpectation S (fun z ↦ ℓ (h (z.1, z.2.1)) z.2.2)

/-- Definitional expansion of `empiricalRisk`. -/
lemma empiricalRisk_def {X₁ X₂ : Type*} {N_L : ℕ}
    (S : Fin N_L → X₁ × X₂ × Bool) (ℓ : Bool → Bool → ℝ) (h : X₁ × X₂ → Bool) :
    empiricalRisk S ℓ h = empiricalExpectation S (fun z ↦ ℓ (h (z.1, z.2.1)) z.2.2) :=
  rfl

/-- Empirical 0–1 classification error rate on a finite labeled sample $S$. -/
noncomputable def empiricalError {X₁ X₂ : Type*} {N_L : ℕ}
    (S : Fin N_L → X₁ × X₂ × Bool) (h : X₁ × X₂ → Bool) : ℝ :=
  empiricalRisk S zeroOneLoss h

/-- Definitional expansion of `empiricalError`. -/
lemma empiricalError_def {X₁ X₂ : Type*} {N_L : ℕ}
    (S : Fin N_L → X₁ × X₂ × Bool) (h : X₁ × X₂ → Bool) :
    empiricalError S h = empiricalRisk S zeroOneLoss h :=
  rfl

/-- Indicator-expectation representation of `empiricalError S h`. -/
theorem empiricalError_eq_empiricalExpectation_indicator {X₁ X₂ : Type*} {N_L : ℕ}
    (S : Fin N_L → X₁ × X₂ × Bool) (h : X₁ × X₂ → Bool) :
    empiricalError S h =
      empiricalExpectation S ((errorEvent h).indicator (1 : X₁ × X₂ × Bool → ℝ)) := by
  simp_rw [empiricalError_def, empiricalRisk_def, zeroOneLoss_eq_errorEvent_indicator]

/-- Nonnegativity of `empiricalError`. -/
theorem empiricalError_nonneg {X₁ X₂ : Type*} {N_L : ℕ}
    (S : Fin N_L → X₁ × X₂ × Bool) (h : X₁ × X₂ → Bool) :
    0 ≤ empiricalError S h := by
  rw [empiricalError_def, empiricalRisk_def, ← empiricalExpectation_zero S]
  exact empiricalExpectation_mono fun i ↦ zeroOneLoss_nonneg (h ((S i).1, (S i).2.1)) (S i).2.2

/-- Unit upper bound `empiricalError S h ≤ 1` for nonempty labeled samples ($0 < N_L$). -/
theorem empiricalError_le_one {X₁ X₂ : Type*} {N_L : ℕ} (hN : 0 < N_L)
    (S : Fin N_L → X₁ × X₂ × Bool) (h : X₁ × X₂ → Bool) :
    empiricalError S h ≤ 1 := by
  have : Nonempty (Fin N_L) := ⟨⟨0, hN⟩⟩
  rw [empiricalError_def, empiricalRisk_def]
  exact (empiricalExpectation_mono fun i ↦ zeroOneLoss_le_one _ _).trans_eq
    (empiricalExpectation_const S 1)

end EmpiricalRiskAndError

/-! ### 5. View Disagreement Rate, Empirical Disagreement, and Consensus Triangle Inequality -/

section Disagreement

/-- View disagreement event $\{(x^{(1)}, x^{(2)}) \in \mathcal{X}_1 \times \mathcal{X}_2 \mid
h^{(1)}(x^{(1)}) \neq h^{(2)}(x^{(2)})\}$ between two view-specific classifiers. -/
def disagreementEvent {X₁ X₂ : Type*} (h₁ : X₁ → Bool) (h₂ : X₂ → Bool) : Set (X₁ × X₂) :=
  {u | h₁ u.1 ≠ h₂ u.2}

/-- Definitional expansion of `disagreementEvent`. -/
lemma disagreementEvent_def {X₁ X₂ : Type*} (h₁ : X₁ → Bool) (h₂ : X₂ → Bool) :
    disagreementEvent h₁ h₂ = {u | h₁ u.1 ≠ h₂ u.2} :=
  rfl

/-- Membership characterization for `disagreementEvent`. -/
@[simp] theorem mem_disagreementEvent_iff {X₁ X₂ : Type*} {h₁ : X₁ → Bool} {h₂ : X₂ → Bool}
    {u : X₁ × X₂} :
    u ∈ disagreementEvent h₁ h₂ ↔ h₁ u.1 ≠ h₂ u.2 :=
  Iff.rfl

/-- Measurability of `disagreementEvent h₁ h₂` when $h^{(1)}$ and $h^{(2)}$ are measurable. -/
theorem measurableSet_disagreementEvent {X₁ X₂ : Type*} [MeasurableSpace X₁]
    [MeasurableSpace X₂] {h₁ : X₁ → Bool} {h₂ : X₂ → Bool}
    (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) :
    MeasurableSet (disagreementEvent h₁ h₂) :=
  ((hh₁.comp measurable_fst).prodMk (hh₂.comp measurable_snd))
    (MeasurableSet.of_discrete : MeasurableSet {p : Bool × Bool | p.1 ≠ p.2})

/-- Population view disagreement rate $d(h^{(1)}, h^{(2)}) =
\Pr_{x \sim P_X}[h^{(1)}(x^{(1)}) \neq h^{(2)}(x^{(2)})]$. -/
noncomputable def disagreementRate {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) (h₁ : X₁ → Bool) (h₂ : X₂ → Bool) : ℝ :=
  (inputMarginal P).real (disagreementEvent h₁ h₂)

/-- Definitional expansion of `disagreementRate`. -/
lemma disagreementRate_def {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) (h₁ : X₁ → Bool) (h₂ : X₂ → Bool) :
    disagreementRate P h₁ h₂ = (inputMarginal P).real (disagreementEvent h₁ h₂) :=
  rfl

/-- Empirical disagreement rate $A(h) = \frac{1}{N_U} \sum_{j=1}^{N_U}
\mathbf{1}\{h^{(1)}(u_j^{(1)}) \neq h^{(2)}(u_j^{(2)})\}$ on an unlabeled sample $U$. -/
noncomputable def empiricalDisagreement {X₁ X₂ : Type*} {N_U : ℕ}
    (U : Fin N_U → X₁ × X₂) (h₁ : X₁ → Bool) (h₂ : X₂ → Bool) : ℝ :=
  empiricalExpectation U ((disagreementEvent h₁ h₂).indicator (1 : X₁ × X₂ → ℝ))

/-- Definitional expansion of `empiricalDisagreement`. -/
lemma empiricalDisagreement_def {X₁ X₂ : Type*} {N_U : ℕ}
    (U : Fin N_U → X₁ × X₂) (h₁ : X₁ → Bool) (h₂ : X₂ → Bool) :
    empiricalDisagreement U h₁ h₂ =
      empiricalExpectation U ((disagreementEvent h₁ h₂).indicator (1 : X₁ × X₂ → ℝ)) :=
  rfl

/-- Integral-of-indicator representation of `disagreementRate` against `inputMarginal P` for
measurable view classifiers. -/
theorem disagreementRate_eq_integral_indicator {X₁ X₂ : Type*} [MeasurableSpace X₁]
    [MeasurableSpace X₂] (P : Measure (X₁ × X₂ × Bool)) {h₁ : X₁ → Bool} {h₂ : X₂ → Bool}
    (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) :
    disagreementRate P h₁ h₂ =
      ∫ u, (disagreementEvent h₁ h₂).indicator (1 : X₁ × X₂ → ℝ) u ∂(inputMarginal P) :=
  (integral_indicator_one (measurableSet_disagreementEvent hh₁ hh₂)).symm

/-- Joint-distribution measure-real representation of `disagreementRate` for measurable view
classifiers. -/
theorem disagreementRate_eq_measureReal {X₁ X₂ : Type*} [MeasurableSpace X₁]
    [MeasurableSpace X₂] (P : Measure (X₁ × X₂ × Bool)) {h₁ : X₁ → Bool} {h₂ : X₂ → Bool}
    (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) :
    disagreementRate P h₁ h₂ = P.real {z : X₁ × X₂ × Bool | h₁ z.1 ≠ h₂ z.2.1} :=
  inputMarginal_real_apply P (measurableSet_disagreementEvent hh₁ hh₂)

/-- Nonnegativity of `disagreementRate`. -/
theorem disagreementRate_nonneg {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) (h₁ : X₁ → Bool) (h₂ : X₂ → Bool) :
    0 ≤ disagreementRate P h₁ h₂ :=
  measureReal_nonneg

/-- Unit upper bound `disagreementRate P h₁ h₂ ≤ 1` under a probability measure. -/
theorem disagreementRate_le_one {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) [IsProbabilityMeasure P] (h₁ : X₁ → Bool) (h₂ : X₂ → Bool) :
    disagreementRate P h₁ h₂ ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- Symmetry of `disagreementRate` under swapping the two views of $P$ and $(h^{(1)}, h^{(2)})$. -/
theorem disagreementRate_symm {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) (h₁ : X₁ → Bool) (h₂ : X₂ → Bool) :
    disagreementRate (P.map fun z : X₁ × X₂ × Bool ↦ (z.2.1, z.1, z.2.2)) h₂ h₁ =
      disagreementRate P h₁ h₂ := by
  let swap3 : X₁ × X₂ × Bool → X₂ × X₁ × Bool := fun z ↦ (z.2.1, z.1, z.2.2)
  have hswap3 : Measurable swap3 :=
    (measurable_fst.comp measurable_snd).prodMk
      (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  have hmarg : inputMarginal (P.map swap3) =
      (inputMarginal P).map (MeasurableEquiv.prodComm : X₁ × X₂ ≃ᵐ X₂ × X₁) := by
    rw [inputMarginal_def, inputMarginal_def, Measure.map_map measurable_inputProj hswap3,
      Measure.map_map (MeasurableEquiv.prodComm : X₁ × X₂ ≃ᵐ X₂ × X₁).measurable
        measurable_inputProj]
    rfl
  rw [disagreementRate_def, hmarg, Measure.real,
    MeasurableEquiv.map_apply (MeasurableEquiv.prodComm : X₁ × X₂ ≃ᵐ X₂ × X₁)
      (disagreementEvent h₂ h₁),
    ← Measure.real, disagreementRate_def]
  congr 1
  ext u
  exact ne_comm

/-- For a single-view labeled distribution $Q$ embedded diagonally into $\mathcal{X} \times
\mathcal{X} \times \{0,1\}$, every measurable classifier $h$ has zero self-disagreement rate. -/
theorem disagreementRate_self {X : Type*} [MeasurableSpace X] (Q : Measure (X × Bool))
    {h : X → Bool} (hh : Measurable h) :
    disagreementRate (Q.map fun z : X × Bool ↦ (z.1, z.1, z.2)) h h = 0 := by
  rw [disagreementRate_eq_measureReal _ hh hh]
  have hmeas : MeasurableSet {z : X × X × Bool | h z.1 ≠ h z.2.1} :=
    ((hh.comp measurable_viewOneProj).prodMk (hh.comp measurable_viewTwoProj))
      (MeasurableSet.of_discrete : MeasurableSet {p : Bool × Bool | p.1 ≠ p.2})
  rw [Measure.real, Measure.map_apply
    (measurable_fst.prodMk (measurable_fst.prodMk measurable_snd)) hmeas]
  have hemp : (fun z : X × Bool ↦ (z.1, z.1, z.2)) ⁻¹'
      {z : X × X × Bool | h z.1 ≠ h z.2.1} = ∅ := by
    ext z
    simp
  simp [hemp]

/-- If two measurable view classifiers agree $P$-almost everywhere, their population disagreement
rate vanishes. -/
theorem disagreementRate_of_ae_eq {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) {h₁ : X₁ → Bool} {h₂ : X₂ → Bool}
    (hh₁ : Measurable h₁) (hh₂ : Measurable h₂) (hae : ∀ᵐ z ∂P, h₁ z.1 = h₂ z.2.1) :
    disagreementRate P h₁ h₂ = 0 := by
  rw [disagreementRate_eq_measureReal P hh₁ hh₂, Measure.real, ae_iff.mp hae, ENNReal.toReal_zero]

/-- Constant view classifiers predicting the same label have zero population disagreement rate. -/
theorem disagreementRate_const {X₁ X₂ : Type*} [MeasurableSpace X₁] [MeasurableSpace X₂]
    (P : Measure (X₁ × X₂ × Bool)) (y : Bool) :
    disagreementRate P (fun _ ↦ y) (fun _ ↦ y) = 0 := by
  have hemp : disagreementEvent (fun _ : X₁ ↦ y) (fun _ : X₂ ↦ y) = ∅ := by
    ext u
    simp
  rw [disagreementRate_def, hemp, measureReal_empty]

/-- Nonnegativity of `empiricalDisagreement`. -/
theorem empiricalDisagreement_nonneg {X₁ X₂ : Type*} {N_U : ℕ}
    (U : Fin N_U → X₁ × X₂) (h₁ : X₁ → Bool) (h₂ : X₂ → Bool) :
    0 ≤ empiricalDisagreement U h₁ h₂ := by
  rw [empiricalDisagreement_def, ← empiricalExpectation_zero U]
  exact empiricalExpectation_mono fun i ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) (U i)

/-- Unit upper bound `empiricalDisagreement U h₁ h₂ ≤ 1`. -/
theorem empiricalDisagreement_le_one {X₁ X₂ : Type*} {N_U : ℕ}
    (U : Fin N_U → X₁ × X₂) (h₁ : X₁ → Bool) (h₂ : X₂ → Bool) :
    empiricalDisagreement U h₁ h₂ ≤ 1 := by
  rcases Nat.eq_zero_or_pos N_U with rfl | hN
  · rw [empiricalDisagreement_def, empiricalExpectation_of_isEmpty]
    exact zero_le_one
  · have : Nonempty (Fin N_U) := ⟨⟨0, hN⟩⟩
    rw [empiricalDisagreement_def]
    exact (empiricalExpectation_mono fun i ↦
      Set.indicator_le_self' (fun _ _ ↦ zero_le_one) (U i)).trans_eq
      (empiricalExpectation_const U 1)

/-- Symmetry of `empiricalDisagreement` under swapping the two coordinates of the unlabeled
sample $U$ and $(h^{(1)}, h^{(2)})$. -/
theorem empiricalDisagreement_symm {X₁ X₂ : Type*} {N_U : ℕ}
    (U : Fin N_U → X₁ × X₂) (h₁ : X₁ → Bool) (h₂ : X₂ → Bool) :
    empiricalDisagreement (fun i ↦ ((U i).2, (U i).1)) h₂ h₁ =
      empiricalDisagreement U h₁ h₂ := by
  simp only [empiricalDisagreement_def, empiricalExpectation_def]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases h : h₁ (U i).1 = h₂ (U i).2 <;> simp [disagreementEvent_def, h, eq_comm]

/-- On a diagonally duplicated unlabeled sample `fun i ↦ (u i, u i)`, every classifier $h$ has
zero empirical disagreement rate with itself. -/
theorem empiricalDisagreement_self {X : Type*} {N_U : ℕ} (u : Fin N_U → X) (h : X → Bool) :
    empiricalDisagreement (fun i ↦ (u i, u i)) h h = 0 := by
  simp [empiricalDisagreement_def, empiricalExpectation_def]

/-- If two view classifiers agree on every pair in an unlabeled sample $U$, their empirical
disagreement rate on $U$ vanishes. -/
theorem empiricalDisagreement_of_eq {X₁ X₂ : Type*} {N_U : ℕ} (U : Fin N_U → X₁ × X₂)
    {h₁ : X₁ → Bool} {h₂ : X₂ → Bool} (heq : ∀ i, h₁ (U i).1 = h₂ (U i).2) :
    empiricalDisagreement U h₁ h₂ = 0 := by
  simp [empiricalDisagreement_def, empiricalExpectation_def, heq]

/-- Constant view classifiers predicting the same label have zero empirical disagreement rate. -/
theorem empiricalDisagreement_const {X₁ X₂ : Type*} {N_U : ℕ} (U : Fin N_U → X₁ × X₂)
    (y : Bool) :
    empiricalDisagreement U (fun _ ↦ y) (fun _ ↦ y) = 0 :=
  empiricalDisagreement_of_eq U fun _ ↦ rfl

/-- **Consensus triangle inequality**: for measurable classifiers $h : \mathcal{X}_1 \times
\mathcal{X}_2 \to \{0,1\}$, $h^{(1)} : \mathcal{X}_1 \to \{0,1\}$, and $h^{(2)} : \mathcal{X}_2
\to \{0,1\}$ satisfying consensus $h(x^{(1)}, x^{(2)}) = h^{(1)}(x^{(1)})$ whenever
$h^{(1)}(x^{(1)}) = h^{(2)}(x^{(2)})$, the true error of $h$ is bounded by the sum of the
inter-view disagreement rate and the joint simultaneous error probability under any finite
measure $P$. -/
theorem trueError_le_disagreementRate_add_jointError {X₁ X₂ : Type*}
    [MeasurableSpace X₁] [MeasurableSpace X₂] (P : Measure (X₁ × X₂ × Bool))
    [IsFiniteMeasure P] {h : X₁ × X₂ → Bool} (hh : Measurable h)
    {h₁ : X₁ → Bool} (hh₁ : Measurable h₁) {h₂ : X₂ → Bool} (hh₂ : Measurable h₂)
    (hcons : ∀ x₁ x₂, h₁ x₁ = h₂ x₂ → h (x₁, x₂) = h₁ x₁) :
    trueError P h ≤ disagreementRate P h₁ h₂ +
      P.real {z : X₁ × X₂ × Bool | h₁ z.1 ≠ z.2.2 ∧ h₂ z.2.1 ≠ z.2.2} := by
  have hsub : errorEvent h ⊆ {z : X₁ × X₂ × Bool | h₁ z.1 ≠ h₂ z.2.1} ∪
      {z : X₁ × X₂ × Bool | h₁ z.1 ≠ z.2.2 ∧ h₂ z.2.1 ≠ z.2.2} := by
    intro z hz
    rw [mem_errorEvent_iff] at hz
    by_cases h12 : h₁ z.1 = h₂ z.2.1
    · refine Or.inr ⟨?_, ?_⟩
      · rw [← hcons z.1 z.2.1 h12]
        exact hz
      · rw [← h12, ← hcons z.1 z.2.1 h12]
        exact hz
    · exact Or.inl h12
  rw [trueError_eq_measureReal P hh, disagreementRate_eq_measureReal P hh₁ hh₂]
  exact (measureReal_mono hsub).trans (measureReal_union_le _ _)

end Disagreement

/-! ### 6. Agreement Loss and Combined Training Objective -/

section AgreementAndTotalLoss

/-- Unlabeled agreement loss $\mathcal{L}_{\mathrm{agree}} = \frac{1}{N_U} \sum_{j=1}^{N_U}
D(p^{(1)}(u_j^{(1)}), p^{(2)}(u_j^{(2)}))$ on an unlabeled sample $U$ under divergence $D$. -/
noncomputable def agreementLoss {X₁ X₂ : Type*} {N_U : ℕ}
    (U : Fin N_U → X₁ × X₂) (div : ℝ → ℝ → ℝ) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) : ℝ :=
  empiricalExpectation U (fun u ↦ div (p₁ u.1) (p₂ u.2))

/-- Definitional expansion of `agreementLoss`. -/
lemma agreementLoss_def {X₁ X₂ : Type*} {N_U : ℕ}
    (U : Fin N_U → X₁ × X₂) (div : ℝ → ℝ → ℝ) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) :
    agreementLoss U div p₁ p₂ = empiricalExpectation U (fun u ↦ div (p₁ u.1) (p₂ u.2)) :=
  rfl

/-- Squared-difference agreement loss $\mathcal{L}_{\mathrm{agree}}^{\mathrm{sq}} =
\frac{1}{N_U} \sum_{j=1}^{N_U} (p^{(1)}(u_j^{(1)}) - p^{(2)}(u_j^{(2)}))^2$. -/
noncomputable def sqAgreementLoss {X₁ X₂ : Type*} {N_U : ℕ}
    (U : Fin N_U → X₁ × X₂) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) : ℝ :=
  agreementLoss U (fun a b ↦ (a - b) ^ 2) p₁ p₂

/-- Definitional expansion of `sqAgreementLoss`. -/
lemma sqAgreementLoss_def {X₁ X₂ : Type*} {N_U : ℕ}
    (U : Fin N_U → X₁ × X₂) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) :
    sqAgreementLoss U p₁ p₂ = agreementLoss U (fun a b ↦ (a - b) ^ 2) p₁ p₂ :=
  rfl

/-- Combined co-training objective $\mathcal{L}_{\mathrm{total}} = \mathcal{L}_{\mathrm{sup}} +
\lambda_{\mathrm{agree}} \mathcal{L}_{\mathrm{agree}}$ combining labeled empirical risk and
weighted unlabeled agreement loss. -/
noncomputable def totalTrainingLoss {X₁ X₂ : Type*} {N_L N_U : ℕ}
    (S : Fin N_L → X₁ × X₂ × Bool) (U : Fin N_U → X₁ × X₂)
    (ℓ : Bool → Bool → ℝ) (div : ℝ → ℝ → ℝ) (lambdaAgree : ℝ)
    (h : X₁ × X₂ → Bool) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) : ℝ :=
  empiricalRisk S ℓ h + lambdaAgree * agreementLoss U div p₁ p₂

/-- Definitional expansion of `totalTrainingLoss`. -/
lemma totalTrainingLoss_def {X₁ X₂ : Type*} {N_L N_U : ℕ}
    (S : Fin N_L → X₁ × X₂ × Bool) (U : Fin N_U → X₁ × X₂)
    (ℓ : Bool → Bool → ℝ) (div : ℝ → ℝ → ℝ) (lambdaAgree : ℝ)
    (h : X₁ × X₂ → Bool) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) :
    totalTrainingLoss S U ℓ div lambdaAgree h p₁ p₂ =
      empiricalRisk S ℓ h + lambdaAgree * agreementLoss U div p₁ p₂ :=
  rfl

/-- Nonnegativity of `sqAgreementLoss`. -/
theorem sqAgreementLoss_nonneg {X₁ X₂ : Type*} {N_U : ℕ}
    (U : Fin N_U → X₁ × X₂) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) :
    0 ≤ sqAgreementLoss U p₁ p₂ := by
  rw [sqAgreementLoss_def, agreementLoss_def, ← empiricalExpectation_zero U]
  exact empiricalExpectation_mono fun i ↦ sq_nonneg (p₁ (U i).1 - p₂ (U i).2)

/-- On a diagonally duplicated unlabeled sample `fun i ↦ (u i, u i)`, the squared agreement
loss of any scalar predictor $p : \mathcal{X} \to \mathbb{R}$ with itself vanishes. -/
theorem sqAgreementLoss_self {X : Type*} {N_U : ℕ} (u : Fin N_U → X) (p : X → ℝ) :
    sqAgreementLoss (fun i ↦ (u i, u i)) p p = 0 := by
  simp [sqAgreementLoss_def, agreementLoss_def, empiricalExpectation_def]

/-- If two view predictors assign equal values on every pair in an unlabeled sample $U$, their
squared agreement loss vanishes. -/
theorem sqAgreementLoss_of_eq {X₁ X₂ : Type*} {N_U : ℕ} (U : Fin N_U → X₁ × X₂)
    {p₁ : X₁ → ℝ} {p₂ : X₂ → ℝ} (heq : ∀ i, p₁ (U i).1 = p₂ (U i).2) :
    sqAgreementLoss U p₁ p₂ = 0 := by
  simp [sqAgreementLoss_def, agreementLoss_def, empiricalExpectation_def, heq]

/-- Constant view predictors with the same scalar output have zero squared agreement loss. -/
theorem sqAgreementLoss_const {X₁ X₂ : Type*} {N_U : ℕ} (U : Fin N_U → X₁ × X₂) (c : ℝ) :
    sqAgreementLoss U (fun _ ↦ c) (fun _ ↦ c) = 0 :=
  sqAgreementLoss_of_eq U fun _ ↦ rfl

/-- The supervised empirical risk lower-bounds the combined training objective whenever
$0 \le \lambda_{\mathrm{agree}}$ and $D \ge 0$ pointwise. -/
theorem empiricalRisk_le_totalTrainingLoss {X₁ X₂ : Type*} {N_L N_U : ℕ}
    (S : Fin N_L → X₁ × X₂ × Bool) (U : Fin N_U → X₁ × X₂)
    (ℓ : Bool → Bool → ℝ) {div : ℝ → ℝ → ℝ} {lambdaAgree : ℝ}
    (hlam : 0 ≤ lambdaAgree) (hdiv : ∀ a b, 0 ≤ div a b)
    (h : X₁ × X₂ → Bool) (p₁ : X₁ → ℝ) (p₂ : X₂ → ℝ) :
    empiricalRisk S ℓ h ≤ totalTrainingLoss S U ℓ div lambdaAgree h p₁ p₂ := by
  rw [totalTrainingLoss_def]
  have hagree : 0 ≤ agreementLoss U div p₁ p₂ := by
    rw [agreementLoss_def, ← empiricalExpectation_zero U]
    exact empiricalExpectation_mono fun i ↦ hdiv (p₁ (U i).1) (p₂ (U i).2)
  exact le_add_of_nonneg_right (mul_nonneg hlam hagree)

end AgreementAndTotalLoss

end Papers.arxiv_2510_07509
