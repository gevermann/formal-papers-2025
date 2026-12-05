module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Bertsimas, Benjamin Boucher, "From
   Data to Uncertainty Sets: a Machine Learning Approach", arXiv:2503.02173 (v1),
   https://arxiv.org/abs/2503.02173. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Shannon
public import PaperLib.Optimization.Stochastic.PhiDivergenceDRO.Basic
public import TauCeti.Analysis.Convex.Conjugate
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Loss-Based Uncertainty Sets and Multi-Task / Classification Equivalences

This module formalizes the core definitions and results on loss-based uncertainty sets from
Bertsimas and Boucher ("From Data to Uncertainty Sets: a Machine Learning Approach"):

- Loss-based uncertainty sets and robust constraint satisfaction;
- Multi-task loss aggregation via homoscedastic uncertainty weights, the exact closed-form
  minimizer for joint training of predictors and task weights, and the resulting scaled
  uncertainty set;
- Equivalence of cross-entropy loss and binary hinge-loss uncertainty sets with Kullback-Leibler
  and variation-distance $\phi$-divergence uncertainty sets;
- One-dimensional Fenchel conjugates of squared-error, absolute-error, and Huber losses, and
  heteroscedastic mean-squared-error variance uncertainty sets.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2503_02173

open MeasureTheory
open scoped BigOperators

/-! ### Loss-Based Uncertainty Sets and Robust Constraints -/

/-- The loss-based uncertainty set `{y ∈ Y | ℓ y ŷ ≤ ρ}` around a prediction `ŷ` at tolerance
level `ρ`. -/
@[expose] def lossUncertaintySet {Y : Type*} (ℓ : Y → Y → ℝ) (Ydom : Set Y) (ŷ : Y) (ρ : ℝ) :
    Set Y :=
  {y ∈ Ydom | ℓ y ŷ ≤ ρ}

/-- Unfolding lemma for `lossUncertaintySet`. -/
theorem lossUncertaintySet_def {Y : Type*} (ℓ : Y → Y → ℝ) (Ydom : Set Y) (ŷ : Y) (ρ : ℝ) :
    lossUncertaintySet ℓ Ydom ŷ ρ = {y ∈ Ydom | ℓ y ŷ ≤ ρ} :=
  rfl

/-- Membership characterization for `lossUncertaintySet`. -/
@[simp]
theorem mem_lossUncertaintySet_iff {Y : Type*} (ℓ : Y → Y → ℝ) (Ydom : Set Y) (ŷ y : Y) (ρ : ℝ) :
    y ∈ lossUncertaintySet ℓ Ydom ŷ ρ ↔ y ∈ Ydom ∧ ℓ y ŷ ≤ ρ :=
  Iff.rfl

/-- The Euclidean specialization `{y : Fin m → ℝ | ℓ y (f X) ≤ ρ}` of the loss-based uncertainty
set on `ℝ^m`. -/
@[expose] def realVecLossUncertaintySet {X : Type*} {m : ℕ}
    (ℓ : (Fin m → ℝ) → (Fin m → ℝ) → ℝ) (f : X → Fin m → ℝ) (x₀ : X) (ρ : ℝ) :
    Set (Fin m → ℝ) :=
  lossUncertaintySet ℓ Set.univ (f x₀) ρ

/-- Unfolding lemma for `realVecLossUncertaintySet`. -/
theorem realVecLossUncertaintySet_def {X : Type*} {m : ℕ}
    (ℓ : (Fin m → ℝ) → (Fin m → ℝ) → ℝ) (f : X → Fin m → ℝ) (x₀ : X) (ρ : ℝ) :
    realVecLossUncertaintySet ℓ f x₀ ρ = {y : Fin m → ℝ | ℓ y (f x₀) ≤ ρ} := by
  ext y
  simp [realVecLossUncertaintySet]

/-- Membership characterization for `realVecLossUncertaintySet`. -/
@[simp]
theorem mem_realVecLossUncertaintySet_iff {X : Type*} {m : ℕ}
    (ℓ : (Fin m → ℝ) → (Fin m → ℝ) → ℝ) (f : X → Fin m → ℝ) (x₀ : X) (ρ : ℝ)
    (y : Fin m → ℝ) :
    y ∈ realVecLossUncertaintySet ℓ f x₀ ρ ↔ ℓ y (f x₀) ≤ ρ := by
  simp [realVecLossUncertaintySet]

/-- Robust satisfaction of a constraint `g y x ≤ 0` uniformly over an uncertainty set `U`. -/
@[expose] def robustConstraintSatisfied {Y X : Type*} (g : Y → X → ℝ) (U : Set Y) (x : X) : Prop :=
  ∀ y ∈ U, g y x ≤ 0

/-- Unfolding lemma for `robustConstraintSatisfied`. -/
theorem robustConstraintSatisfied_def {Y X : Type*} (g : Y → X → ℝ) (U : Set Y) (x : X) :
    robustConstraintSatisfied g U x ↔ ∀ y ∈ U, g y x ≤ 0 :=
  Iff.rfl

/-- Simplification rule for `robustConstraintSatisfied`. -/
@[simp]
theorem robustConstraintSatisfied_iff {Y X : Type*} (g : Y → X → ℝ) (U : Set Y) (x : X) :
    robustConstraintSatisfied g U x ↔ ∀ y ∈ U, g y x ≤ 0 :=
  Iff.rfl

/-! ### Multi-Task Loss Aggregation and Closed-Form Optimal Weights -/

/-- Task type distinguishing regression tasks (scaling factor `1`) from classification tasks
(scaling factor `2`) in homoscedastic uncertainty weighting. -/
inductive TaskKind
  | regression
  | classification
  deriving DecidableEq, Repr

/-- Scaling factor `ε_j` associated with a task type (`1` for regression, `2` for
classification). -/
@[expose] def taskKindFactor : TaskKind → ℝ
  | .regression => 1
  | .classification => 2

@[simp]
theorem taskKindFactor_regression : taskKindFactor .regression = 1 :=
  rfl

@[simp]
theorem taskKindFactor_classification : taskKindFactor .classification = 2 :=
  rfl

theorem taskKindFactor_pos (k : TaskKind) : 0 < taskKindFactor k := by
  cases k <;> norm_num

theorem taskKindFactor_ne_zero (k : TaskKind) : taskKindFactor k ≠ 0 :=
  (taskKindFactor_pos k).ne'

/-- Homoscedastically weighted single-task loss `ε_j * ℓ(y, ŷ) / σ^2 + log(σ^2)`. -/
@[expose] noncomputable def weightedTaskLoss {Y : Type*}
    (kind : TaskKind) (ℓ : Y → Y → ℝ) (y ŷ : Y) (σ : ℝ) : ℝ :=
  taskKindFactor kind * ℓ y ŷ / σ ^ 2 + Real.log (σ ^ 2)

/-- Unfolding lemma for `weightedTaskLoss`. -/
theorem weightedTaskLoss_def {Y : Type*}
    (kind : TaskKind) (ℓ : Y → Y → ℝ) (y ŷ : Y) (σ : ℝ) :
    weightedTaskLoss kind ℓ y ŷ σ =
      taskKindFactor kind * ℓ y ŷ / σ ^ 2 + Real.log (σ ^ 2) :=
  rfl

/-- Aggregated multi-task loss summing `weightedTaskLoss` across tasks indexed by `ι`. -/
@[expose] noncomputable def combinedTaskLoss {ι : Type*} [Fintype ι] {Y : ι → Type*}
    (kind : ι → TaskKind) (ℓ : ∀ j, Y j → Y j → ℝ)
    (y ŷ : ∀ j, Y j) (σ : ι → ℝ) : ℝ :=
  ∑ j, weightedTaskLoss (kind j) (ℓ j) (y j) (ŷ j) (σ j)

/-- Unfolding lemma for `combinedTaskLoss`. -/
theorem combinedTaskLoss_def {ι : Type*} [Fintype ι] {Y : ι → Type*}
    (kind : ι → TaskKind) (ℓ : ∀ j, Y j → Y j → ℝ)
    (y ŷ : ∀ j, Y j) (σ : ι → ℝ) :
    combinedTaskLoss kind ℓ y ŷ σ =
      ∑ j, weightedTaskLoss (kind j) (ℓ j) (y j) (ŷ j) (σ j) :=
  rfl

/-- Scalar optimality inequality: for `α > 0` and `σ > 0`, `1 + log α ≤ α / σ^2 + log(σ^2)`,
with equality if and only if `σ^2 = α`. -/
theorem one_add_log_le_div_sq_add_log_sq {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    1 + Real.log α ≤ α / σ ^ 2 + Real.log (σ ^ 2) := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hu : 0 < α / σ ^ 2 := div_pos hα hσ2
  have hlog : Real.log (α / σ ^ 2) ≤ α / σ ^ 2 - 1 := Real.log_le_sub_one_of_pos hu
  rw [Real.log_div hα.ne' hσ2.ne'] at hlog
  linarith

/-- Characterization of equality in `one_add_log_le_div_sq_add_log_sq`. -/
theorem one_add_log_eq_div_sq_add_log_sq_iff {α σ : ℝ} (hα : 0 < α) (hσ : 0 < σ) :
    1 + Real.log α = α / σ ^ 2 + Real.log (σ ^ 2) ↔ σ ^ 2 = α := by
  have hσ2 : 0 < σ ^ 2 := sq_pos_of_pos hσ
  have hu : 0 < α / σ ^ 2 := div_pos hα hσ2
  constructor
  · intro heq
    have hlog : Real.log (α / σ ^ 2) = α / σ ^ 2 - 1 := by
      rw [Real.log_div hα.ne' hσ2.ne']
      linarith
    by_contra hne
    have hu_ne : α / σ ^ 2 ≠ 1 := by
      intro h1
      exact hne ((div_eq_one_iff_eq hσ2.ne').mp h1).symm
    have hlog_ne : Real.log (α / σ ^ 2) ≠ 0 := fun h0 ↦ hu_ne (by linarith)
    have hstrict := Real.add_one_lt_exp hlog_ne
    rw [Real.exp_log hu] at hstrict
    linarith
  · intro hsq
    rw [hsq, div_self hα.ne']

/-- Closed-form optimal task weight `σ*_j = sqrt(ε_j * E*_j)` given expected minimum task loss
`E*_j`. -/
@[expose] noncomputable def optimalTaskWeight (kind : TaskKind) (expectedLoss : ℝ) : ℝ :=
  Real.sqrt (taskKindFactor kind * expectedLoss)

theorem optimalTaskWeight_pos {kind : TaskKind} {expectedLoss : ℝ} (hE : 0 < expectedLoss) :
    0 < optimalTaskWeight kind expectedLoss :=
  Real.sqrt_pos.mpr (mul_pos (taskKindFactor_pos kind) hE)

theorem optimalTaskWeight_sq {kind : TaskKind} {expectedLoss : ℝ} (hE : 0 < expectedLoss) :
    (optimalTaskWeight kind expectedLoss) ^ 2 = taskKindFactor kind * expectedLoss :=
  Real.sq_sqrt (mul_pos (taskKindFactor_pos kind) hE).le

private theorem expected_weightedTaskLoss_eq {Ω X Y : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    (kind : TaskKind) (ℓ : Y → Y → ℝ) (y : Ω → Y) (x : Ω → X) (f : X → Y) (σ : ℝ)
    (hint : Integrable (fun ω ↦ ℓ (y ω) (f (x ω))) P) :
    (∫ ω, weightedTaskLoss kind ℓ (y ω) (f (x ω)) σ ∂P) =
      taskKindFactor kind * (∫ ω, ℓ (y ω) (f (x ω)) ∂P) / σ ^ 2 + Real.log (σ ^ 2) := by
  have h1 : Integrable (fun ω ↦ taskKindFactor kind * ℓ (y ω) (f (x ω)) / σ ^ 2) P :=
    (hint.const_mul (taskKindFactor kind)).div_const (σ ^ 2)
  have h2 : Integrable (fun _ : Ω ↦ Real.log (σ ^ 2)) P := integrable_const _
  simp only [weightedTaskLoss_def]
  rw [integral_add h1 h2, integral_div, integral_const_mul, integral_const, probReal_univ,
    one_smul]

private theorem integral_finset_sum_real {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (s : Finset ι) (f : ι → Ω → ℝ) (hf : ∀ j ∈ s, Integrable (f j) P) :
    Integrable (fun ω ↦ ∑ j ∈ s, f j ω) P ∧
      (∫ ω, ∑ j ∈ s, f j ω ∂P) = ∑ j ∈ s, ∫ ω, f j ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : Integrable (f a) P := hf a (Finset.mem_insert_self a s)
    obtain ⟨hint_s, hsum_s⟩ := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    have hfun : (fun ω ↦ ∑ j ∈ insert a s, f j ω) = fun ω ↦ f a ω + ∑ j ∈ s, f j ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hfun]
    refine ⟨hfa.add hint_s, ?_⟩
    rw [integral_add hfa hint_s, hsum_s, Finset.sum_insert ha]

private theorem expected_combinedTaskLoss_eq {Ω X : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] {Y : ι → Type*}
    (kind : ι → TaskKind) (ℓ : ∀ j, Y j → Y j → ℝ)
    (y : Ω → ∀ j, Y j) (x : Ω → X) (f : ∀ j, X → Y j) (σ : ι → ℝ)
    (hint : ∀ j, Integrable (fun ω ↦ ℓ j (y ω j) (f j (x ω))) P) :
    (∫ ω, combinedTaskLoss kind ℓ (y ω) (fun j ↦ f j (x ω)) σ ∂P) =
      ∑ j, (taskKindFactor (kind j) * (∫ ω, ℓ j (y ω j) (f j (x ω)) ∂P) / (σ j) ^ 2 +
        Real.log ((σ j) ^ 2)) := by
  simp only [combinedTaskLoss_def]
  have hint_term : ∀ j ∈ (Finset.univ : Finset ι),
      Integrable (fun ω ↦ weightedTaskLoss (kind j) (ℓ j) (y ω j) (f j (x ω)) (σ j)) P := by
    intro j _
    exact ((hint j).const_mul (taskKindFactor (kind j))).div_const ((σ j) ^ 2) |>.add
      (integrable_const _)
  rw [(integral_finset_sum_real Finset.univ _ hint_term).2]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact expected_weightedTaskLoss_eq (kind j) (ℓ j) (fun ω ↦ y ω j) x (f j) (σ j) (hint j)

/-- Closed-form global optimality of `(f*, σ*)` for the expected multi-task combined loss when
each `f*_j` minimizes `f_j ↦ 𝔼[ℓ_j(y^{(j)}, f_j(X))]` over `ℱ_j` with strictly positive minimum
expected loss. -/
theorem combinedTaskLoss_minimizer {Ω X : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] {Y : ι → Type*}
    (kind : ι → TaskKind) (ℓ : ∀ j, Y j → Y j → ℝ)
    (ℱ : ∀ j, Set (X → Y j)) (y : Ω → ∀ j, Y j) (x : Ω → X)
    (fStar : ∀ j, X → Y j)
    (hfStar_mem : ∀ j, fStar j ∈ ℱ j)
    (hfStar_min : ∀ j, ∀ f_j ∈ ℱ j,
      (∫ ω, ℓ j (y ω j) (fStar j (x ω)) ∂P) ≤ ∫ ω, ℓ j (y ω j) (f_j (x ω)) ∂P)
    (hint : ∀ j, ∀ f_j ∈ ℱ j, Integrable (fun ω ↦ ℓ j (y ω j) (f_j (x ω))) P)
    (hE_pos : ∀ j, 0 < ∫ ω, ℓ j (y ω j) (fStar j (x ω)) ∂P) :
    let σStar : ι → ℝ := fun j ↦ optimalTaskWeight (kind j) (∫ ω, ℓ j (y ω j) (fStar j (x ω)) ∂P)
    (∀ j, 0 < σStar j) ∧
      (∀ j, (σStar j) ^ 2 = taskKindFactor (kind j) * ∫ ω, ℓ j (y ω j) (fStar j (x ω)) ∂P) ∧
      ∀ (f : ∀ j, X → Y j) (σ : ι → ℝ), (∀ j, f j ∈ ℱ j) → (∀ j, 0 < σ j) →
        (∫ ω, combinedTaskLoss kind ℓ (y ω) (fun j ↦ fStar j (x ω)) σStar ∂P) ≤
          ∫ ω, combinedTaskLoss kind ℓ (y ω) (fun j ↦ f j (x ω)) σ ∂P := by
  intro σStar
  refine ⟨fun j ↦ optimalTaskWeight_pos (hE_pos j),
    fun j ↦ optimalTaskWeight_sq (hE_pos j), ?_⟩
  intro f σ hf hσ
  rw [expected_combinedTaskLoss_eq kind ℓ y x fStar σStar (fun j ↦ hint j (fStar j) (hfStar_mem j)),
    expected_combinedTaskLoss_eq kind ℓ y x f σ (fun j ↦ hint j (f j) (hf j))]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  set EStar := ∫ ω, ℓ j (y ω j) (fStar j (x ω)) ∂P
  set α := taskKindFactor (kind j) * EStar
  have hα : 0 < α := mul_pos (taskKindFactor_pos (kind j)) (hE_pos j)
  have hsq_star : (σStar j) ^ 2 = α := optimalTaskWeight_sq (hE_pos j)
  have hleft : taskKindFactor (kind j) * EStar / (σStar j) ^ 2 + Real.log ((σStar j) ^ 2) =
      1 + Real.log α := by
    rw [hsq_star, div_self hα.ne']
  have hmid : 1 + Real.log α ≤ α / (σ j) ^ 2 + Real.log ((σ j) ^ 2) :=
    one_add_log_le_div_sq_add_log_sq hα (hσ j)
  have hright : α / (σ j) ^ 2 + Real.log ((σ j) ^ 2) ≤
      taskKindFactor (kind j) * (∫ ω, ℓ j (y ω j) (f j (x ω)) ∂P) / (σ j) ^ 2 +
        Real.log ((σ j) ^ 2) :=
    add_le_add_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hfStar_min j (f j) (hf j)) (taskKindFactor_pos (kind j)).le)
      (sq_nonneg (σ j))) _
  linarith

/-- Characterization of all minimizers `(f, σ)` of the expected multi-task combined loss over
`∏ j, ℱ j × (ℝ_{>0})^ι`. -/
theorem combinedTaskLoss_minimizer_iff {Ω X : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {ι : Type*} [Fintype ι] {Y : ι → Type*}
    (kind : ι → TaskKind) (ℓ : ∀ j, Y j → Y j → ℝ)
    (ℱ : ∀ j, Set (X → Y j)) (y : Ω → ∀ j, Y j) (x : Ω → X)
    (fStar : ∀ j, X → Y j)
    (hfStar_mem : ∀ j, fStar j ∈ ℱ j)
    (hfStar_min : ∀ j, ∀ f_j ∈ ℱ j,
      (∫ ω, ℓ j (y ω j) (fStar j (x ω)) ∂P) ≤ ∫ ω, ℓ j (y ω j) (f_j (x ω)) ∂P)
    (hint : ∀ j, ∀ f_j ∈ ℱ j, Integrable (fun ω ↦ ℓ j (y ω j) (f_j (x ω))) P)
    (hE_pos : ∀ j, 0 < ∫ ω, ℓ j (y ω j) (fStar j (x ω)) ∂P)
    {f : ∀ j, X → Y j} {σ : ι → ℝ} (hf : ∀ j, f j ∈ ℱ j) (hσ : ∀ j, 0 < σ j) :
    let σStar : ι → ℝ := fun j ↦ optimalTaskWeight (kind j) (∫ ω, ℓ j (y ω j) (fStar j (x ω)) ∂P)
    ((∫ ω, combinedTaskLoss kind ℓ (y ω) (fun j ↦ f j (x ω)) σ ∂P) =
      ∫ ω, combinedTaskLoss kind ℓ (y ω) (fun j ↦ fStar j (x ω)) σStar ∂P) ↔
      ∀ j, (∫ ω, ℓ j (y ω j) (f j (x ω)) ∂P) = (∫ ω, ℓ j (y ω j) (fStar j (x ω)) ∂P) ∧
        σ j = σStar j := by
  intro σStar
  rw [expected_combinedTaskLoss_eq kind ℓ y x fStar σStar (fun j ↦ hint j (fStar j) (hfStar_mem j)),
    expected_combinedTaskLoss_eq kind ℓ y x f σ (fun j ↦ hint j (f j) (hf j))]
  have hterm_le : ∀ j ∈ (Finset.univ : Finset ι),
      taskKindFactor (kind j) * (∫ ω, ℓ j (y ω j) (fStar j (x ω)) ∂P) / (σStar j) ^ 2 +
        Real.log ((σStar j) ^ 2) ≤
      taskKindFactor (kind j) * (∫ ω, ℓ j (y ω j) (f j (x ω)) ∂P) / (σ j) ^ 2 +
        Real.log ((σ j) ^ 2) := by
    intro j _
    set EStar := ∫ ω, ℓ j (y ω j) (fStar j (x ω)) ∂P
    set α := taskKindFactor (kind j) * EStar
    have hα : 0 < α := mul_pos (taskKindFactor_pos (kind j)) (hE_pos j)
    have hsq_star : (σStar j) ^ 2 = α := optimalTaskWeight_sq (hE_pos j)
    rw [hsq_star, div_self hα.ne']
    have hmid := one_add_log_le_div_sq_add_log_sq hα (hσ j)
    have hright : α / (σ j) ^ 2 + Real.log ((σ j) ^ 2) ≤
        taskKindFactor (kind j) * (∫ ω, ℓ j (y ω j) (f j (x ω)) ∂P) / (σ j) ^ 2 +
          Real.log ((σ j) ^ 2) :=
      add_le_add_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hfStar_min j (f j) (hf j)) (taskKindFactor_pos (kind j)).le)
        (sq_nonneg (σ j))) _
    linarith
  rw [eq_comm, Finset.sum_eq_sum_iff_of_le hterm_le]
  refine ⟨fun hall j ↦ ?_, fun hall j _ ↦ ?_⟩
  · have hj := hall j (Finset.mem_univ j)
    set EStar := ∫ ω, ℓ j (y ω j) (fStar j (x ω)) ∂P
    set Ef := ∫ ω, ℓ j (y ω j) (f j (x ω)) ∂P
    set α := taskKindFactor (kind j) * EStar
    have hα : 0 < α := mul_pos (taskKindFactor_pos (kind j)) (hE_pos j)
    have hsq_star : (σStar j) ^ 2 = α := optimalTaskWeight_sq (hE_pos j)
    rw [hsq_star, div_self hα.ne'] at hj
    have hmid := one_add_log_le_div_sq_add_log_sq hα (hσ j)
    have hright : α / (σ j) ^ 2 + Real.log ((σ j) ^ 2) ≤
        taskKindFactor (kind j) * Ef / (σ j) ^ 2 + Real.log ((σ j) ^ 2) :=
      add_le_add_left (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hfStar_min j (f j) (hf j)) (taskKindFactor_pos (kind j)).le)
        (sq_nonneg (σ j))) _
    have heq1 : 1 + Real.log α = α / (σ j) ^ 2 + Real.log ((σ j) ^ 2) := by linarith
    have heq2 : α / (σ j) ^ 2 = taskKindFactor (kind j) * Ef / (σ j) ^ 2 := by linarith
    have hσ2 : (σ j) ^ 2 = α := (one_add_log_eq_div_sq_add_log_sq_iff hα (hσ j)).mp heq1
    have hprod_eq : σ j * σ j = σStar j * σStar j := by
      simpa only [sq] using hσ2.trans hsq_star.symm
    have hσ_eq : σ j = σStar j := by
      have hpos : 0 < σ j := hσ j
      have hpos_star : 0 < σStar j := optimalTaskWeight_pos (hE_pos j)
      nlinarith [sq_nonneg (σ j - σStar j), hprod_eq]
    have hE_eq : Ef = EStar := by
      have hmul : α = taskKindFactor (kind j) * Ef :=
        (div_left_inj₀ (sq_pos_of_pos (hσ j)).ne').mp heq2
      exact (mul_left_cancel₀ (taskKindFactor_ne_zero (kind j)) hmul).symm
    exact ⟨hE_eq, hσ_eq⟩
  · obtain ⟨hE_eq, hσ_eq⟩ := hall j
    rw [hE_eq, hσ_eq]

/-- Scaled multi-task uncertainty set `{y ∈ Y | ∑ j, ℓ_j(y^{(j)}, ŷ^{(j)}) / E*_j ≤ ρ'}`
obtained after substituting optimal homoscedastic task weights. -/
@[expose] def scaledUncertaintySet {ι : Type*} [Fintype ι] {Y : ι → Type*}
    (ℓ : ∀ j, Y j → Y j → ℝ) (Ydom : Set (∀ j, Y j))
    (ŷ : ∀ j, Y j) (EStar : ι → ℝ) (ρ' : ℝ) : Set (∀ j, Y j) :=
  {y ∈ Ydom | ∑ j, ℓ j (y j) (ŷ j) / EStar j ≤ ρ'}

/-- Unfolding lemma for `scaledUncertaintySet`. -/
theorem scaledUncertaintySet_def {ι : Type*} [Fintype ι] {Y : ι → Type*}
    (ℓ : ∀ j, Y j → Y j → ℝ) (Ydom : Set (∀ j, Y j))
    (ŷ : ∀ j, Y j) (EStar : ι → ℝ) (ρ' : ℝ) :
    scaledUncertaintySet ℓ Ydom ŷ EStar ρ' =
      {y ∈ Ydom | ∑ j, ℓ j (y j) (ŷ j) / EStar j ≤ ρ'} :=
  rfl

/-- Membership characterization for `scaledUncertaintySet`. -/
@[simp]
theorem mem_scaledUncertaintySet_iff {ι : Type*} [Fintype ι] {Y : ι → Type*}
    (ℓ : ∀ j, Y j → Y j → ℝ) (Ydom : Set (∀ j, Y j))
    (ŷ : ∀ j, Y j) (EStar : ι → ℝ) (ρ' : ℝ) (y : ∀ j, Y j) :
    y ∈ scaledUncertaintySet ℓ Ydom ŷ EStar ρ' ↔
      y ∈ Ydom ∧ ∑ j, ℓ j (y j) (ŷ j) / EStar j ≤ ρ' :=
  Iff.rfl

/-- Equivalence between the combined multi-task loss uncertainty set at optimal weights `σ*`
and `scaledUncertaintySet` at threshold `ρ' = ρ - ∑ j, log((σ*_j)^2)`. -/
theorem combinedLossUncertaintySet_eq_scaledUncertaintySet {ι : Type*} [Fintype ι]
    {Y : ι → Type*} (kind : ι → TaskKind) (ℓ : ∀ j, Y j → Y j → ℝ)
    (Ydom : Set (∀ j, Y j)) (ŷ : ∀ j, Y j) (EStar σStar : ι → ℝ) (ρ : ℝ)
    (hσ : ∀ j, (σStar j) ^ 2 = taskKindFactor (kind j) * EStar j) :
    lossUncertaintySet (fun y ŷ' ↦ combinedTaskLoss kind ℓ y ŷ' σStar) Ydom ŷ ρ =
      scaledUncertaintySet ℓ Ydom ŷ EStar (ρ - ∑ j, Real.log ((σStar j) ^ 2)) := by
  ext y
  simp only [mem_lossUncertaintySet_iff, mem_scaledUncertaintySet_iff, combinedTaskLoss_def,
    weightedTaskLoss_def]
  refine and_congr_right fun _ ↦ ?_
  have hsum : (∑ j, (taskKindFactor (kind j) * ℓ j (y j) (ŷ j) / (σStar j) ^ 2 +
      Real.log ((σStar j) ^ 2))) =
      (∑ j, ℓ j (y j) (ŷ j) / EStar j) + ∑ j, Real.log ((σStar j) ^ 2) := by
    rw [Finset.sum_add_distrib]
    refine congrArg (· + _) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [hσ j, mul_div_mul_left _ _ (taskKindFactor_ne_zero (kind j))]
  rw [hsum]
  exact le_sub_iff_add_le.symm

/-- Explicit single-task classification counterexample showing that multiplying the logarithmic
weight penalty `log((σ*_j)^2)` by `ε_j = taskKindFactor (kind j)` (`2` for classification)
breaks both the aggregated-loss identity and the equivalence between the combined-loss
uncertainty set and the scaled uncertainty set: for a classification task with `E*_0 = 2`,
`σ*_0 = 2`, `ℓ(y, ŷ) = (y - ŷ)^2`, `y = ŷ = 0`, and `ρ = log 8`, the optimal weight relation
`(σ*_0)^2 = ε_0 * E*_0` holds and `y` belongs to the combined-loss uncertainty set (`log 4 ≤
log 8`), whereas the scaled uncertainty set with threshold `ρ - ε_0 * log((σ*_0)^2) = log 8 -
2 * log 4 < 0` excludes `y`. -/
theorem counterexample_combinedLoss_classification_log_weight :
    let kind : Fin 1 → TaskKind := fun _ ↦ .classification
    let ℓ : Fin 1 → ℝ → ℝ → ℝ := fun _ y ŷ ↦ (y - ŷ) ^ 2
    let ŷ : Fin 1 → ℝ := fun _ ↦ 0
    let y : Fin 1 → ℝ := fun _ ↦ 0
    let EStar : Fin 1 → ℝ := fun _ ↦ 2
    let σStar : Fin 1 → ℝ := fun _ ↦ 2
    let ρ : ℝ := Real.log 8
    let ρLit : ℝ := ρ - ∑ j, taskKindFactor (kind j) * Real.log ((σStar j) ^ 2)
    (∀ j, 0 < EStar j) ∧
      (∀ j, 0 < σStar j) ∧
      (∀ j, (σStar j) ^ 2 = taskKindFactor (kind j) * EStar j) ∧
      combinedTaskLoss kind ℓ y ŷ σStar ≠
        (∑ j, ℓ j (y j) (ŷ j) / EStar j) +
          ∑ j, taskKindFactor (kind j) * Real.log ((σStar j) ^ 2) ∧
      y ∈ lossUncertaintySet (fun y' ŷ' ↦ combinedTaskLoss kind ℓ y' ŷ' σStar) Set.univ ŷ ρ ∧
      y ∉ scaledUncertaintySet ℓ Set.univ ŷ EStar ρLit ∧
      lossUncertaintySet (fun y' ŷ' ↦ combinedTaskLoss kind ℓ y' ŷ' σStar) Set.univ ŷ ρ ≠
        scaledUncertaintySet ℓ Set.univ ŷ EStar ρLit := by
  intro kind ℓ ŷ y EStar σStar ρ ρLit
  have hE : ∀ j, 0 < EStar j := fun _ ↦ by norm_num [EStar]
  have hσ_pos : ∀ j, 0 < σStar j := fun _ ↦ by norm_num [σStar]
  have hσ_eq : ∀ j, (σStar j) ^ 2 = taskKindFactor (kind j) * EStar j := fun _ ↦ by
    norm_num [σStar, kind, EStar]
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hcomb_val : combinedTaskLoss kind ℓ y ŷ σStar = Real.log 4 := by
    simp only [combinedTaskLoss_def, weightedTaskLoss_def, Fin.sum_univ_one, kind, ℓ, y, ŷ, σStar,
      taskKindFactor_classification]
    norm_num
  have hlit_val :
      (∑ j, ℓ j (y j) (ŷ j) / EStar j) +
          ∑ j, taskKindFactor (kind j) * Real.log ((σStar j) ^ 2) =
        2 * Real.log 4 := by
    simp only [Fin.sum_univ_one, kind, ℓ, y, ŷ, EStar, σStar, taskKindFactor_classification]
    norm_num
  have hloss_ne :
      combinedTaskLoss kind ℓ y ŷ σStar ≠
        (∑ j, ℓ j (y j) (ŷ j) / EStar j) +
          ∑ j, taskKindFactor (kind j) * Real.log ((σStar j) ^ 2) := by
    rw [hcomb_val, hlit_val]
    linarith
  have hy_mem :
      y ∈ lossUncertaintySet (fun y' ŷ' ↦ combinedTaskLoss kind ℓ y' ŷ' σStar) Set.univ ŷ ρ := by
    rw [mem_lossUncertaintySet_iff]
    refine ⟨Set.mem_univ _, ?_⟩
    rw [hcomb_val]
    exact Real.log_le_log (by norm_num) (by norm_num)
  have hy_not_mem : y ∉ scaledUncertaintySet ℓ Set.univ ŷ EStar ρLit := by
    rw [mem_scaledUncertaintySet_iff]
    rintro ⟨_, hle⟩
    have hsum0 : ∑ j, ℓ j (y j) (ŷ j) / EStar j = 0 := by
      simp [ℓ, y, ŷ, EStar]
    have hρLit : ρLit = Real.log 8 - 2 * Real.log 4 := by
      simp only [ρLit, ρ, Fin.sum_univ_one, kind, σStar, taskKindFactor_classification]
      norm_num
    have htwo_log4 : 2 * Real.log 4 = Real.log 16 := by
      have hpow : Real.log ((4 : ℝ) ^ (2 : ℕ)) = (2 : ℕ) * Real.log 4 := Real.log_pow 4 2
      norm_num at hpow
      linarith
    have hlt : Real.log 8 < Real.log 16 := Real.log_lt_log (by norm_num) (by norm_num)
    rw [hsum0, hρLit, htwo_log4] at hle
    linarith
  have hset_ne :
      lossUncertaintySet (fun y' ŷ' ↦ combinedTaskLoss kind ℓ y' ŷ' σStar) Set.univ ŷ ρ ≠
        scaledUncertaintySet ℓ Set.univ ŷ EStar ρLit := fun h ↦ hy_not_mem (h ▸ hy_mem)
  exact ⟨hE, hσ_pos, hσ_eq, hloss_ne, hy_mem, hy_not_mem, hset_ne⟩

/-! ### Classification Loss Uncertainty Sets and `ϕ`-Divergences -/

/-- Multi-class cross-entropy loss `-∑ j, y_j * log(ŷ_j)` on `ℝ^l`. -/
@[expose] noncomputable def crossEntropyLoss {l : ℕ} (y ŷ : Fin l → ℝ) : ℝ :=
  -∑ j, y j * Real.log (ŷ j)

/-- Unfolding lemma for `crossEntropyLoss`. -/
theorem crossEntropyLoss_def {l : ℕ} (y ŷ : Fin l → ℝ) :
    crossEntropyLoss y ŷ = -∑ j, y j * Real.log (ŷ j) :=
  rfl

/-- For binary label vectors `y ∈ {0, 1}^l` and predicted probabilities `ŷ`, the cross-entropy
loss equals `InformationTheory.discreteKLDiv y ŷ`. -/
theorem crossEntropyLoss_eq_discreteKLDiv {l : ℕ} {y ŷ : Fin l → ℝ}
    (hy : ∀ j, y j = 0 ∨ y j = 1) :
    crossEntropyLoss y ŷ = InformationTheory.discreteKLDiv y ŷ := by
  rw [crossEntropyLoss_def, InformationTheory.discreteKLDiv_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hy j with hy0 | hy1
  · simp [hy0]
  · simp [hy1]

private lemma discretePhiDiv_coe {ι : Type*} [Fintype ι] (f : ℝ → ℝ) (p q : ι → ℝ) :
    Optimization.discretePhiDiv (fun t ↦ ((f t : ℝ) : EReal)) p q =
      ((∑ j, q j * f (p j / q j) : ℝ) : EReal) := by
  rw [Optimization.discretePhiDiv_apply]
  simp only [← EReal.coe_mul]
  classical
  have hsum : ∀ s : Finset ι,
      (∑ j ∈ s, ((q j * f (p j / q j) : ℝ) : EReal)) =
        ((∑ j ∈ s, q j * f (p j / q j) : ℝ) : EReal) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, ih, EReal.coe_add]
  exact hsum Finset.univ

/-- For one-hot binary label vectors `y ∈ {0, 1}^l` with `∑ j, y_j = 1` and strictly positive
predicted probabilities `ŷ` with `∑ j, ŷ_j = 1`, the cross-entropy loss equals the centered
Kullback-Leibler `ϕ`-divergence
`Optimization.discretePhiDiv (fun t ↦ ((t * log t - t + 1 : ℝ) : EReal)) y ŷ`. -/
theorem crossEntropyLoss_eq_finPhiDivergence_kl {l : ℕ} {y ŷ : Fin l → ℝ}
    (hy : ∀ j, y j = 0 ∨ y j = 1) (hy_sum : ∑ j, y j = 1)
    (hŷ : ∀ j, 0 < ŷ j) (hŷ_sum : ∑ j, ŷ j = 1) :
    ((crossEntropyLoss y ŷ : ℝ) : EReal) =
      Optimization.discretePhiDiv (fun t ↦ ((t * Real.log t - t + 1 : ℝ) : EReal)) y ŷ := by
  rw [crossEntropyLoss_eq_discreteKLDiv hy, InformationTheory.discreteKLDiv_eq_sum,
    discretePhiDiv_coe, EReal.coe_eq_coe_iff]
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin l)),
      ŷ j * ((y j / ŷ j) * Real.log (y j / ŷ j) - (y j / ŷ j) + 1) =
        y j * Real.log (y j / ŷ j) - y j + ŷ j := by
    intro j _
    have hne : ŷ j ≠ 0 := (hŷ j).ne'
    calc
      ŷ j * ((y j / ŷ j) * Real.log (y j / ŷ j) - (y j / ŷ j) + 1)
          = (ŷ j * (y j / ŷ j)) * Real.log (y j / ŷ j) - ŷ j * (y j / ŷ j) + ŷ j * 1 := by ring
      _ = y j * Real.log (y j / ŷ j) - y j + ŷ j := by
          rw [mul_div_cancel₀ _ hne, mul_one]
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, hy_sum, hŷ_sum]
  ring

/-- Coincidence of the cross-entropy uncertainty set over one-hot vectors with the
Kullback-Leibler `ϕ`-divergence uncertainty set. -/
theorem crossEntropyUncertaintySet_eq_klPhiDivergenceSet {l : ℕ} {ŷ : Fin l → ℝ} (ρ : ℝ)
    (hŷ : ∀ j, 0 < ŷ j) (hŷ_sum : ∑ j, ŷ j = 1) :
    let simplexVertices : Set (Fin l → ℝ) :=
      {y | (∀ j, y j = 0 ∨ y j = 1) ∧ ∑ j, y j = 1}
    lossUncertaintySet crossEntropyLoss simplexVertices ŷ ρ =
      {y ∈ simplexVertices |
        Optimization.discretePhiDiv
          (fun t ↦ ((t * Real.log t - t + 1 : ℝ) : EReal)) y ŷ ≤ (ρ : EReal)} := by
  intro simplexVertices
  ext y
  simp only [mem_lossUncertaintySet_iff, Set.mem_ofPred]
  refine ⟨fun ⟨⟨hy, hy_sum⟩, hle⟩ ↦ ?_, fun ⟨⟨hy, hy_sum⟩, hle⟩ ↦ ?_⟩
  · refine ⟨⟨hy, hy_sum⟩, ?_⟩
    rw [← crossEntropyLoss_eq_finPhiDivergence_kl hy hy_sum hŷ hŷ_sum]
    exact EReal.coe_le_coe_iff.mpr hle
  · refine ⟨⟨hy, hy_sum⟩, ?_⟩
    rw [← crossEntropyLoss_eq_finPhiDivergence_kl hy hy_sum hŷ hŷ_sum, EReal.coe_le_coe_iff] at hle
    exact hle

/-- Binary hinge loss `max 0 (1 - (2 y - 1)(2 ŷ - 1))`. -/
@[expose] def binaryHingeLoss (y ŷ : ℝ) : ℝ :=
  max 0 (1 - (2 * y - 1) * (2 * ŷ - 1))

/-- Unfolding lemma for `binaryHingeLoss`. -/
theorem binaryHingeLoss_def (y ŷ : ℝ) :
    binaryHingeLoss y ŷ = max 0 (1 - (2 * y - 1) * (2 * ŷ - 1)) :=
  rfl

/-- For binary labels `y ∈ {0, 1}` and predicted probabilities `ŷ ∈ [0, 1]`, the binary hinge
loss equals `2 * |ŷ - y|`. -/
theorem binaryHingeLoss_eq_two_mul_abs {y ŷ : ℝ}
    (hy : y = 0 ∨ y = 1) (hŷ : ŷ ∈ Set.Icc (0 : ℝ) 1) :
    binaryHingeLoss y ŷ = 2 * |ŷ - y| := by
  rw [Set.mem_Icc] at hŷ
  rw [binaryHingeLoss_def]
  rcases hy with rfl | rfl
  · have h1 : 1 - (2 * (0 : ℝ) - 1) * (2 * ŷ - 1) = 2 * ŷ := by ring
    have h2 : |ŷ - 0| = ŷ := by
      rw [sub_zero, abs_of_nonneg hŷ.1]
    rw [h1, h2, max_eq_right (by linarith)]
  · have h1 : 1 - (2 * (1 : ℝ) - 1) * (2 * ŷ - 1) = 2 * (1 - ŷ) := by ring
    have h2 : |ŷ - 1| = 1 - ŷ := by
      rw [abs_of_nonpos (by linarith), neg_sub]
    rw [h1, h2, max_eq_right (by linarith)]

/-- For binary labels `y ∈ {0, 1}` and interior probabilities `ŷ ∈ (0, 1)`, the binary hinge loss
equals the variation-distance `ϕ`-divergence
`Optimization.discretePhiDiv (fun t ↦ ((|t - 1| : ℝ) : EReal)) ![y, 1 - y] ![ŷ, 1 - ŷ]`. -/
theorem binaryHingeLoss_eq_finPhiDivergence_tv {y ŷ : ℝ}
    (hy : y = 0 ∨ y = 1) (hŷ : ŷ ∈ Set.Ioo (0 : ℝ) 1) :
    ((binaryHingeLoss y ŷ : ℝ) : EReal) =
      Optimization.discretePhiDiv (fun t ↦ ((|t - 1| : ℝ) : EReal)) ![y, 1 - y] ![ŷ, 1 - ŷ] := by
  rw [Set.mem_Ioo] at hŷ
  rw [binaryHingeLoss_eq_two_mul_abs hy ⟨hŷ.1.le, hŷ.2.le⟩, discretePhiDiv_coe,
    EReal.coe_eq_coe_iff, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h0 : ŷ * |y / ŷ - 1| = |ŷ - y| := by
    have hdiv : y / ŷ - 1 = (y - ŷ) / ŷ := by
      rw [sub_div, div_self hŷ.1.ne']
    rw [hdiv, abs_div, abs_of_pos hŷ.1, mul_div_cancel₀ _ hŷ.1.ne', abs_sub_comm]
  have h1 : (1 - ŷ) * |(1 - y) / (1 - ŷ) - 1| = |ŷ - y| := by
    have hpos : 0 < 1 - ŷ := sub_pos.mpr hŷ.2
    have hdiv : (1 - y) / (1 - ŷ) - 1 = (ŷ - y) / (1 - ŷ) := by
      field_simp [hpos.ne']
      ring
    rw [hdiv, abs_div, abs_of_pos hpos, mul_div_cancel₀ _ hpos.ne']
  rw [h0, h1]
  ring

/-- Coincidence of the binary hinge-loss uncertainty set on `{0, 1}` with the variation-distance
`ϕ`-divergence uncertainty set. -/
theorem binaryHingeUncertaintySet_eq_tvPhiDivergenceSet {ŷ : ℝ} (ρ : ℝ)
    (hŷ : ŷ ∈ Set.Ioo (0 : ℝ) 1) :
    lossUncertaintySet binaryHingeLoss ({0, 1} : Set ℝ) ŷ ρ =
      {y ∈ ({0, 1} : Set ℝ) |
        Optimization.discretePhiDiv
          (fun t ↦ ((|t - 1| : ℝ) : EReal)) ![y, 1 - y] ![ŷ, 1 - ŷ] ≤ (ρ : EReal)} := by
  ext y
  simp only [mem_lossUncertaintySet_iff, Set.mem_ofPred, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hy, hle⟩ ↦ ⟨hy, ?_⟩, fun ⟨hy, hle⟩ ↦ ⟨hy, ?_⟩⟩
  · rw [← binaryHingeLoss_eq_finPhiDivergence_tv hy hŷ]
    exact EReal.coe_le_coe_iff.mpr hle
  · rw [← binaryHingeLoss_eq_finPhiDivergence_tv hy hŷ, EReal.coe_le_coe_iff] at hle
    exact hle

/-! ### Regression Fenchel Conjugates and Heteroscedastic MSEV Uncertainty Sets -/

/-- One-dimensional squared error loss `(y - ŷ)^2`. -/
@[expose] def squaredErrorLoss (y ŷ : ℝ) : ℝ :=
  (y - ŷ) ^ 2

/-- Unfolding lemma for `squaredErrorLoss`. -/
theorem squaredErrorLoss_def (y ŷ : ℝ) :
    squaredErrorLoss y ŷ = (y - ŷ) ^ 2 :=
  rfl

/-- One-dimensional absolute error loss `|y - ŷ|`. -/
@[expose] def absErrorLoss (y ŷ : ℝ) : ℝ :=
  |y - ŷ|

/-- Unfolding lemma for `absErrorLoss`. -/
theorem absErrorLoss_def (y ŷ : ℝ) :
    absErrorLoss y ŷ = |y - ŷ| :=
  rfl

/-- One-dimensional Huber loss with threshold `δ`. -/
@[expose] noncomputable def huberLoss (δ y ŷ : ℝ) : ℝ :=
  if |y - ŷ| ≤ δ then (1 / 2 : ℝ) * (y - ŷ) ^ 2 else δ * |y - ŷ| - (1 / 2 : ℝ) * δ ^ 2

/-- Unfolding lemma for `huberLoss`. -/
theorem huberLoss_def (δ y ŷ : ℝ) :
    huberLoss δ y ŷ =
      if |y - ŷ| ≤ δ then (1 / 2 : ℝ) * (y - ŷ) ^ 2 else δ * |y - ŷ| - (1 / 2 : ℝ) * δ ^ 2 :=
  rfl

private theorem fenchelConjugate_real_eq_top_of_unbounded {f : ℝ → ℝ} {v : ℝ}
    (hunb : ∀ r : ℝ, ∃ y : ℝ, r ≤ y * v - f y) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun y ↦ ((f y : ℝ) : EReal)) v = ⊤ := by
  refine eq_top_iff.mpr (le_of_forall_lt fun a ha ↦ ?_)
  induction a using EReal.rec with
  | bot =>
    exact bot_lt_iff_ne_bot.mpr
      (TauCeti.fenchelConjugate_ne_bot (LinearMap.mul ℝ ℝ)
        (f := fun y ↦ ((f y : ℝ) : EReal)) (x := 0) (EReal.coe_ne_top (f 0)) v)
  | top => exact (lt_irrefl _ ha).elim
  | coe r =>
    obtain ⟨y, hy⟩ := hunb (r + 1)
    have h1 : ((r : ℝ) : EReal) < ((r + 1 : ℝ) : EReal) :=
      EReal.coe_lt_coe_iff.mpr (by linarith)
    have h2 : ((r + 1 : ℝ) : EReal) ≤ ((y * v - f y : ℝ) : EReal) :=
      EReal.coe_le_coe_iff.mpr hy
    have h3 : ((y * v - f y : ℝ) : EReal) ≤
        TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ) (fun y ↦ ((f y : ℝ) : EReal)) v := by
      have hsub := TauCeti.sub_le_fenchelConjugate
        (B := LinearMap.mul ℝ ℝ) (f := fun y ↦ ((f y : ℝ) : EReal)) (x := y) (y := v)
      rw [LinearMap.mul_apply', ← EReal.coe_sub] at hsub
      exact hsub
    exact lt_of_lt_of_le h1 (le_trans h2 h3)

/-- Explicit one-dimensional Fenchel conjugate of `y ↦ (y - ŷ)^2`: `ℓ^*(v, ŷ) = ŷ * v + v^2 / 4`. -/
theorem squaredError_fenchelConjugate (ŷ v : ℝ) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
      (fun y ↦ ((squaredErrorLoss y ŷ : ℝ) : EReal)) v =
      ((ŷ * v + v ^ 2 / 4 : ℝ) : EReal) := by
  refine le_antisymm ?_ ?_
  · rw [TauCeti.fenchelConjugate_le_iff]
    intro y
    rw [LinearMap.mul_apply', ← EReal.coe_sub, EReal.coe_le_coe_iff, squaredErrorLoss_def]
    nlinarith [sq_nonneg (y - ŷ - v / 2)]
  · have hsub := TauCeti.sub_le_fenchelConjugate
      (B := LinearMap.mul ℝ ℝ)
      (f := fun y ↦ ((squaredErrorLoss y ŷ : ℝ) : EReal))
      (x := ŷ + v / 2) (y := v)
    have hid : (ŷ + v / 2) * v - squaredErrorLoss (ŷ + v / 2) ŷ = ŷ * v + v ^ 2 / 4 := by
      rw [squaredErrorLoss_def]
      ring
    rw [LinearMap.mul_apply', ← EReal.coe_sub, hid] at hsub
    exact hsub

/-- Explicit one-dimensional Fenchel conjugate of `y ↦ |y - ŷ|`: `ŷ * v` if `|v| ≤ 1`, and `⊤`
otherwise. -/
theorem absError_fenchelConjugate (ŷ v : ℝ) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
      (fun y ↦ ((absErrorLoss y ŷ : ℝ) : EReal)) v =
      if |v| ≤ 1 then ((ŷ * v : ℝ) : EReal) else ⊤ := by
  split_ifs with hv
  · refine le_antisymm ?_ ?_
    · rw [TauCeti.fenchelConjugate_le_iff]
      intro y
      rw [LinearMap.mul_apply', ← EReal.coe_sub, EReal.coe_le_coe_iff, absErrorLoss_def]
      have hmul : (y - ŷ) * v ≤ |y - ŷ| := by
        calc
          (y - ŷ) * v ≤ |(y - ŷ) * v| := le_abs_self _
          _ = |y - ŷ| * |v| := abs_mul _ _
          _ ≤ |y - ŷ| * 1 := mul_le_mul_of_nonneg_left hv (abs_nonneg _)
          _ = |y - ŷ| := mul_one _
      linarith
    · have hsub := TauCeti.sub_le_fenchelConjugate
        (B := LinearMap.mul ℝ ℝ)
        (f := fun y ↦ ((absErrorLoss y ŷ : ℝ) : EReal))
        (x := ŷ) (y := v)
      rw [LinearMap.mul_apply', ← EReal.coe_sub, absErrorLoss_def, sub_self, abs_zero,
        sub_zero] at hsub
      exact hsub
  · push Not at hv
    refine fenchelConjugate_real_eq_top_of_unbounded fun r ↦ ?_
    have hv_pos : 0 < |v| := lt_trans zero_lt_one hv
    have hden : 0 < |v| * (|v| - 1) := mul_pos hv_pos (sub_pos.mpr hv)
    set t : ℝ := max 0 ((r - ŷ * v) / (|v| * (|v| - 1)))
    have ht0 : 0 ≤ t := le_max_left _ _
    refine ⟨ŷ + t * v, ?_⟩
    rw [absErrorLoss_def, add_sub_cancel_left, abs_mul, abs_of_nonneg ht0]
    have hval : (ŷ + t * v) * v - t * |v| = ŷ * v + t * (|v| * (|v| - 1)) := by
      have hv2 : v * v = |v| * |v| := by rw [← sq, ← sq, sq_abs]
      calc
        (ŷ + t * v) * v - t * |v| = ŷ * v + t * (v * v - |v|) := by ring
        _ = ŷ * v + t * (|v| * (|v| - 1)) := by rw [hv2]; ring
    rw [hval]
    have h1 : (r - ŷ * v) / (|v| * (|v| - 1)) ≤ t := le_max_right _ _
    have h2 : r - ŷ * v ≤ t * (|v| * (|v| - 1)) := (div_le_iff₀ hden).mp h1
    linarith

/-- Explicit one-dimensional Fenchel conjugate of the Huber loss with parameter `δ > 0`:
`ŷ * v + v^2 / 2` if `|v| ≤ δ`, and `⊤` otherwise. -/
theorem huberLoss_fenchelConjugate {δ : ℝ} (hδ : 0 < δ) (ŷ v : ℝ) :
    TauCeti.fenchelConjugate (LinearMap.mul ℝ ℝ)
      (fun y ↦ ((huberLoss δ y ŷ : ℝ) : EReal)) v =
      if |v| ≤ δ then ((ŷ * v + v ^ 2 / 2 : ℝ) : EReal) else ⊤ := by
  split_ifs with hv
  · refine le_antisymm ?_ ?_
    · rw [TauCeti.fenchelConjugate_le_iff]
      intro y
      rw [LinearMap.mul_apply', ← EReal.coe_sub, EReal.coe_le_coe_iff, huberLoss_def]
      split_ifs with hy
      · nlinarith [sq_nonneg (y - ŷ - v)]
      · push Not at hy
        have hmul : (y - ŷ) * v ≤ |y - ŷ| * |v| := by
          rw [← abs_mul]
          exact le_abs_self _
        have hprod : |y - ŷ| * (|v| - δ) ≤ δ * (|v| - δ) :=
          mul_le_mul_of_nonpos_right hy.le (sub_nonpos.mpr hv)
        have hv2 : |v| ^ 2 = v ^ 2 := sq_abs v
        nlinarith [sq_nonneg (|v| - δ)]
    · have hsub := TauCeti.sub_le_fenchelConjugate
        (B := LinearMap.mul ℝ ℝ)
        (f := fun y ↦ ((huberLoss δ y ŷ : ℝ) : EReal))
        (x := ŷ + v) (y := v)
      have hloss : huberLoss δ (ŷ + v) ŷ = (1 / 2 : ℝ) * v ^ 2 := by
        rw [huberLoss_def, add_sub_cancel_left]
        exact ite_eq_left_iff.mpr fun h ↦ (h hv).elim
      have hid : (ŷ + v) * v - huberLoss δ (ŷ + v) ŷ = ŷ * v + v ^ 2 / 2 := by
        rw [hloss]
        ring
      rw [LinearMap.mul_apply', ← EReal.coe_sub, hid] at hsub
      exact hsub
  · push Not at hv
    refine fenchelConjugate_real_eq_top_of_unbounded fun r ↦ ?_
    have hv_pos : 0 < |v| := lt_trans hδ hv
    have hden : 0 < |v| * (|v| - δ) := mul_pos hv_pos (sub_pos.mpr hv)
    set t : ℝ := max 1 ((r - ŷ * v) / (|v| * (|v| - δ)))
    have ht1 : 1 ≤ t := le_max_left _ _
    have ht0 : 0 ≤ t := le_trans zero_le_one ht1
    refine ⟨ŷ + t * v, ?_⟩
    have habs : |(ŷ + t * v) - ŷ| = t * |v| := by
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg ht0]
    have hnotle : ¬ |(ŷ + t * v) - ŷ| ≤ δ := by
      rw [habs]
      nlinarith
    rw [huberLoss_def, ite_eq_right_iff.mpr fun h ↦ (hnotle h).elim, habs]
    have hval : (ŷ + t * v) * v - (δ * (t * |v|) - (1 / 2 : ℝ) * δ ^ 2) =
        ŷ * v + t * (|v| * (|v| - δ)) + (1 / 2 : ℝ) * δ ^ 2 := by
      have hv2 : v * v = |v| * |v| := by rw [← sq, ← sq, sq_abs]
      calc
        (ŷ + t * v) * v - (δ * (t * |v|) - (1 / 2 : ℝ) * δ ^ 2)
            = ŷ * v + t * (v * v - δ * |v|) + (1 / 2 : ℝ) * δ ^ 2 := by ring
        _ = ŷ * v + t * (|v| * (|v| - δ)) + (1 / 2 : ℝ) * δ ^ 2 := by rw [hv2]; ring
    rw [hval]
    have h1 : (r - ŷ * v) / (|v| * (|v| - δ)) ≤ t := le_max_right _ _
    have h2 : r - ŷ * v ≤ t * (|v| * (|v| - δ)) := (div_le_iff₀ hden).mp h1
    nlinarith [sq_nonneg δ]

/-- Heteroscedastic mean-squared-error variance loss `∑ i, ((y_i - ŷ_i) / σhat_i)^2 +
log(σhat_i^2)` (Nix and Weigend 1994). -/
@[expose] noncomputable def heteroscedasticMseLoss {m : ℕ} (y ŷ σhat : Fin m → ℝ) : ℝ :=
  ∑ i, (((y i - ŷ i) / σhat i) ^ 2 + Real.log ((σhat i) ^ 2))

/-- Unfolding lemma for `heteroscedasticMseLoss`. -/
theorem heteroscedasticMseLoss_def {m : ℕ} (y ŷ σhat : Fin m → ℝ) :
    heteroscedasticMseLoss y ŷ σhat =
      ∑ i, (((y i - ŷ i) / σhat i) ^ 2 + Real.log ((σhat i) ^ 2)) :=
  rfl

/-- Equivalence of the heteroscedastic MSEV loss uncertainty set with the coordinate-scaled
ellipsoidal uncertainty set `{y : Fin m → ℝ | ∑ i, ((y i - ŷ_i) / σhat_i)^2 ≤ ρ'}` where
`ρ' = ρ - ∑ i, log(σhat_i^2)`. -/
theorem heteroscedasticEllipsoid_eq_lossUncertaintySet {m : ℕ}
    (ŷ σhat : Fin m → ℝ) (ρ : ℝ) :
    lossUncertaintySet (fun y ŷ' ↦ heteroscedasticMseLoss y ŷ' σhat) Set.univ ŷ ρ =
      {y : Fin m → ℝ |
        ∑ i, ((y i - ŷ i) / σhat i) ^ 2 ≤ ρ - ∑ i, Real.log ((σhat i) ^ 2)} := by
  ext y
  simp only [mem_lossUncertaintySet_iff, Set.mem_univ, true_and, heteroscedasticMseLoss_def,
    Finset.sum_add_distrib, Set.mem_ofPred]
  exact le_sub_iff_add_le.symm

end Papers.arxiv_2503_02173

end
