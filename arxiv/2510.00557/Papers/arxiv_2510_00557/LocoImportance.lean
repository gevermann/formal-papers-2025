module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kelvyn K. Bladen, D. Richard Cutler, Alan
   Wisler, "Mathematical Theory of Collinearity Effects on Machine Learning Variable Importance
   Measures", arXiv:2510.00557 (v1), https://arxiv.org/abs/2510.00557. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_00557.LatentModel

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Leave-One-Covariate-Out Variable Importance, Absorption Theory, and Finite-Sample Bias

Formalization under standard Lean axioms of the Leave-One-Covariate-Out (LOCO) variable
importance functional, uniform coefficient-absorption perturbations, population and sample-matrix
validation MSE derivations, exact and simplified closed-form LOCO formulas, rational algebra,
sublinear chord bounds, monotonicity, upper-limit convergence, and first-principles population- and
sample-OLS optimality of the absorption coefficient, linear-collinearity approximation sandwich
bounds, end-to-end population-OLS retrained LOCO closed forms, and finite-sample degrees-of-freedom
bias adjustment from `arXiv:2510.00557v1`.

## Main declarations

- **LOCO functional & uniform-absorption perturbation**:
  `Papers.arxiv_2510_00557.locoImportance`, `Papers.arxiv_2510_00557.absorptionDelta`,
  `Papers.arxiv_2510_00557.retrainedCoeffs`, `Papers.arxiv_2510_00557.sum_absorptionDelta`,
  `Papers.arxiv_2510_00557.sum_sq_absorptionDelta`,
  `Papers.arxiv_2510_00557.absorptionDelta_quadForm`,
  `Papers.arxiv_2510_00557.popLocoImportance`, `Papers.arxiv_2510_00557.sampleLocoImportance`,
  `Papers.arxiv_2510_00557.popMseLoss_retrainedCoeffs`,
  `Papers.arxiv_2510_00557.sampleMseLoss_retrainedCoeffs`.
- **Exact closed-form LOCO importance & boundary behavior**:
  `Papers.arxiv_2510_00557.popLocoImportance_eq_exact`,
  `Papers.arxiv_2510_00557.popLocoImportance_eq_exact_of_nonneg`,
  `Papers.arxiv_2510_00557.sampleLocoImportance_eq_exact`,
  `Papers.arxiv_2510_00557.sampleLocoImportance_eq_exact_of_nonneg`,
  `Papers.arxiv_2510_00557.popLocoImportance_zero_zero`,
  `Papers.arxiv_2510_00557.popLocoImportance_one_inv_sub_one`.
- **Absorption coefficient, sublinearity, monotonicity, & OLS optimality**:
  `Papers.arxiv_2510_00557.absorptionDenom`, `Papers.arxiv_2510_00557.absorptionCoeff`,
  `Papers.arxiv_2510_00557.absorptionDenom_eq_add_sq`,
  `Papers.arxiv_2510_00557.absorptionDenom_pos_of_mem_Ico`,
  `Papers.arxiv_2510_00557.absorptionDenom_pos`, `Papers.arxiv_2510_00557.absorptionCoeff_zero`,
  `Papers.arxiv_2510_00557.absorptionCoeff_one`,
  `Papers.arxiv_2510_00557.absorptionCoeff_lt_inv_sub_one`,
  `Papers.arxiv_2510_00557.div_sub_one_lt_absorptionCoeff`,
  `Papers.arxiv_2510_00557.div_sub_one_le_absorptionCoeff`,
  `Papers.arxiv_2510_00557.tendsto_absorptionCoeff_nhdsWithin_one`,
  `Papers.arxiv_2510_00557.sqrt_one_add_absorptionCoeff_bounds`,
  `Papers.arxiv_2510_00557.sqrt_one_add_absorptionCoeff_le`,
  `Papers.arxiv_2510_00557.strictMonoOn_absorptionCoeff`,
  `Papers.arxiv_2510_00557.isMinOn_popMseLoss_dropFeature_iff`,
  `Papers.arxiv_2510_00557.isMinOn_popMseLoss_permutedFeature_iff`,
  `Papers.arxiv_2510_00557.isMinOn_olsObjective_dropFeature_iff`.
- **Simplified LOCO formula, approximation bounds, OLS-retrained LOCO, & DoF adjustment**:
  `Papers.arxiv_2510_00557.loco_radicand_eq_mul_one_add`,
  `Papers.arxiv_2510_00557.one_add_absorptionCoeff`,
  `Papers.arxiv_2510_00557.popLocoImportance_eq_simplified_one_add`,
  `Papers.arxiv_2510_00557.popLocoImportance_eq_simplified_ratio`,
  `Papers.arxiv_2510_00557.popLocoImportance_of_isMinOn_dropFeature`,
  `Papers.arxiv_2510_00557.popLocoImportance_of_isMinOn_permutedFeature`,
  `Papers.arxiv_2510_00557.popLocoImportance_approx_bounds`,
  `Papers.arxiv_2510_00557.popLocoImportance_approx_le`,
  `Papers.arxiv_2510_00557.sampleLocoImportance_eq_simplified_one_add`,
  `Papers.arxiv_2510_00557.sampleLocoImportance_eq_simplified_ratio`,
  `Papers.arxiv_2510_00557.dofAdjustedLoco`,
  `Papers.arxiv_2510_00557.lt_dofAdjustedLoco`,
  `Papers.arxiv_2510_00557.tendsto_dofAdjustedLoco_atTop`.

## Source correspondence

From `main.tex` (`arXiv:2510.00557v1`):

- `\label{ss2:loco}`, `\label{eq:loco_og}`: `locoImportance`,
  `locoImportance_nonneg`, `locoImportance_self`, `sq_locoImportance`, `popLocoImportance`,
  `sampleLocoImportance`.
- `\label{eq:newb}`: `absorptionDelta`, `retrainedCoeffs`, `retrainedCoeffs_self`,
  `retrainedCoeffs_ne`, `retrainedCoeffs_sub`.
- `\label{eq:loco_perm}`, `\label{eq:loco_perm2}`: `sum_absorptionDelta`, `sum_sq_absorptionDelta`,
  `absorptionDelta_quadForm`, `popMseLoss_retrainedCoeffs`, `sampleMseLoss_retrainedCoeffs`.
- `\label{th:loco_exact}`, `\label{eq:loco_exact}`: `popLocoImportance_eq_exact`,
  `popLocoImportance_eq_exact_of_nonneg`, `sampleLocoImportance_eq_exact`,
  `sampleLocoImportance_eq_exact_of_nonneg`, `popLocoImportance_zero_zero`,
  `popLocoImportance_one_inv_sub_one`.
- `\label{conj:c}`, `\label{ss3:c}`: `absorptionDenom`, `absorptionCoeff`,
  `absorptionDenom_eq_add_sq`, `absorptionDenom_pos_of_mem_Ico`, `absorptionDenom_pos`,
  `absorptionCoeff_zero`, `absorptionCoeff_one`, `absorptionCoeff_nonneg`,
  `absorptionCoeff_lt_inv_sub_one`, `div_sub_one_lt_absorptionCoeff`,
  `div_sub_one_le_absorptionCoeff`, `continuous_absorptionDenom`, `continuousAt_absorptionCoeff`,
  `tendsto_absorptionCoeff_nhdsWithin_one`, `strictMonoOn_absorptionCoeff`,
  `isMinOn_popMseLoss_dropFeature_iff`, `isMinOn_popMseLoss_permutedFeature_iff`,
  `isMinOn_olsObjective_dropFeature_iff`.
- `\label{th:loco_simp}`, `\label{eq:summand}`:
  `sub_one_mul_absorptionCoeff`, `one_add_mul_sq_absorptionCoeff`, `loco_radicand_eq_mul_one_add`,
  `one_add_absorptionCoeff`, `sqrt_one_add_absorptionCoeff_bounds`,
  `sqrt_one_add_absorptionCoeff_le`, `popLocoImportance_eq_simplified_one_add`,
  `popLocoImportance_eq_simplified_ratio`, `popLocoImportance_eq_simplified_one_add_of_nonneg`,
  `popLocoImportance_eq_simplified_ratio_of_nonneg`, `popLocoImportance_of_isMinOn_dropFeature`,
  `popLocoImportance_of_isMinOn_permutedFeature`, `popLocoImportance_approx_bounds`,
  `popLocoImportance_approx_le`, `sampleLocoImportance_eq_simplified_one_add`,
  `sampleLocoImportance_eq_simplified_ratio`,
  `sampleLocoImportance_eq_simplified_one_add_of_nonneg`,
  `sampleLocoImportance_eq_simplified_ratio_of_nonneg`.
- `\label{s3:ss_bias}`, `\label{eq:loco_bias}`: `dofAdjustedLoco`, `dofAdjustedLoco_of_nonneg`,
  `one_lt_sqrt_dofFactor`, `lt_dofAdjustedLoco`, `tendsto_dofAdjustedLoco_atTop`.

## Formalization Notes

In `arXiv:2510.00557v1`, the closed-form LOCO expressions in `\label{th:loco_exact}` and
`\label{th:loco_simp}`, as well as the
resulting approximation `\label{eq:loco_approx}` and finite-sample adjusted formula
`\label{eq:loco_bias}`, extract $\sqrt{\beta_i^2}$ as $\beta_i$ rather than $|\beta_i|$. Because
`\label{def:loco}` defines $\mathrm{LOCO}_i$ via the principal nonnegative square root of a
validation squared-error loss difference, $\mathrm{LOCO}_i \ge 0$ holds for every $\beta_i \in
\mathbb{R}$. For $\beta_i < 0$, the literal signed right-hand sides of `\label{eq:loco_exact}` and
`\label{eq:loco_c_simp}` are strictly negative whereas $\mathrm{LOCO}_i$ is strictly positive. This
module proves both the sharp general forms using $|\beta_i|$ valid for all $\beta_i \in \mathbb{R}$
and the literal source forms under $0 \le \beta_i$; explicit Gaussian counterexamples at
$\beta_i = -1$ are established in `Papers.arxiv_2510_00557.TStatistic`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Matrix ENNReal NNReal Topology

namespace Papers.arxiv_2510_00557

/-! ### 1. LOCO Importance Functional, Uniform Absorption, and Retrained Validation MSE -/

section LocoAndUniformAbsorption

/-- Generic Leave-One-Covariate-Out (LOCO) variable importance functional
$\sqrt{\mathcal{L}(\hat{f}_{\mathrm{retrained}}, y) - \mathcal{L}(\hat{f}, y)}$. -/
noncomputable def locoImportance {α γ : Type*} (loss : γ → α → ℝ) (fHat fHatRetrained : γ)
    (yVal : α) : ℝ := √(loss fHatRetrained yVal - loss fHat yVal)

lemma locoImportance_def {α γ : Type*} (loss : γ → α → ℝ) (fHat fHatRetrained : γ) (yVal : α) :
    locoImportance loss fHat fHatRetrained yVal = √(loss fHatRetrained yVal - loss fHat yVal) := rfl

@[simp, grind =]
lemma locoImportance_apply {α γ : Type*} (loss : γ → α → ℝ) (fHat fHatRetrained : γ) (yVal : α) :
    locoImportance loss fHat fHatRetrained yVal = √(loss fHatRetrained yVal - loss fHat yVal) := rfl

/-- `locoImportance` is unconditionally nonnegative. -/
lemma locoImportance_nonneg {α γ : Type*} (loss : γ → α → ℝ) (fHat fHatRetrained : γ) (yVal : α) :
    0 ≤ locoImportance loss fHat fHatRetrained yVal := Real.sqrt_nonneg _

/-- When the retrained predictor coincides with the baseline predictor, `locoImportance`
vanishes. -/
lemma locoImportance_self {α γ : Type*} (loss : γ → α → ℝ) (fHat : γ) (yVal : α) :
    locoImportance loss fHat fHat yVal = 0 := by simp

/-- Squaring `locoImportance` recovers the validation loss excess whenever the retrained loss is at
least the baseline loss. -/
theorem sq_locoImportance {α γ : Type*} {loss : γ → α → ℝ} {fHat fHatRetrained : γ} {yVal : α}
    (hle : loss fHat yVal ≤ loss fHatRetrained yVal) :
    locoImportance loss fHat fHatRetrained yVal ^ 2 = loss fHatRetrained yVal - loss fHat yVal := by
  rw [locoImportance_def]
  exact Real.sq_sqrt (sub_nonneg.mpr hle)

/-- Uniform coefficient-absorption perturbation vector $\delta \in \mathbb{R}^\kappa$: entry $i$
equals $-\hat{\beta}_i$ and every entry $j \ne i$ equals $\hat{\beta}_i c$. -/
def absorptionDelta {κ : Type*} [DecidableEq κ] (βHat : κ → ℝ) (i : κ) (c : ℝ) (j : κ) : ℝ :=
  if j = i then -βHat i else βHat i * c

lemma absorptionDelta_def {κ : Type*} [DecidableEq κ] (βHat : κ → ℝ) (i : κ) (c : ℝ) :
    absorptionDelta βHat i c = fun j ↦ if j = i then -βHat i else βHat i * c := rfl

@[simp, grind =]
lemma absorptionDelta_apply {κ : Type*} [DecidableEq κ] (βHat : κ → ℝ) (i : κ) (c : ℝ) (j : κ) :
    absorptionDelta βHat i c j = if j = i then -βHat i else βHat i * c := rfl

/-- Coordinate $i$ of `absorptionDelta βHat i c` equals `-βHat i`. -/
lemma absorptionDelta_self {κ : Type*} [DecidableEq κ] (βHat : κ → ℝ) (i : κ) (c : ℝ) :
    absorptionDelta βHat i c i = -βHat i := by simp

/-- Off-target coordinate $j \ne i$ of `absorptionDelta βHat i c` equals `βHat i * c`. -/
lemma absorptionDelta_ne {κ : Type*} [DecidableEq κ] (βHat : κ → ℝ) {i j : κ} (c : ℝ)
    (hji : j ≠ i) : absorptionDelta βHat i c j = βHat i * c := by
  rw [absorptionDelta_apply, ite_eq_right hji]

/-- Retrained coefficient vector $\hat{\beta}' = \hat{\beta} + \delta$ under uniform absorption
parameter $c$. -/
def retrainedCoeffs {κ : Type*} [DecidableEq κ] (βHat : κ → ℝ) (i : κ) (c : ℝ) : κ → ℝ :=
  βHat + absorptionDelta βHat i c

lemma retrainedCoeffs_def {κ : Type*} [DecidableEq κ] (βHat : κ → ℝ) (i : κ) (c : ℝ) :
    retrainedCoeffs βHat i c = βHat + absorptionDelta βHat i c := rfl

@[simp, grind =]
lemma retrainedCoeffs_apply {κ : Type*} [DecidableEq κ] (βHat : κ → ℝ) (i : κ) (c : ℝ) (j : κ) :
    retrainedCoeffs βHat i c j = βHat j + absorptionDelta βHat i c j := rfl

/-- The retrained coefficient on the dropped or permuted feature $i$ vanishes. -/
lemma retrainedCoeffs_self {κ : Type*} [DecidableEq κ] (βHat : κ → ℝ) (i : κ) (c : ℝ) :
    retrainedCoeffs βHat i c i = 0 := by simp

/-- Each remaining coefficient $j \ne i$ equals $\hat{\beta}_j + \hat{\beta}_i c$. -/
lemma retrainedCoeffs_ne {κ : Type*} [DecidableEq κ] (βHat : κ → ℝ) {i j : κ} (c : ℝ)
    (hji : j ≠ i) : retrainedCoeffs βHat i c j = βHat j + βHat i * c := by
  rw [retrainedCoeffs_apply, absorptionDelta_ne βHat c hji]

/-- Difference between retrained and baseline coefficients equals `absorptionDelta`. -/
lemma retrainedCoeffs_sub {κ : Type*} [DecidableEq κ] (βHat : κ → ℝ) (i : κ) (c : ℝ) :
    retrainedCoeffs βHat i c - βHat = absorptionDelta βHat i c :=
  add_sub_cancel_left βHat (absorptionDelta βHat i c)

private lemma card_erase_univ_cast {κ : Type*} [Fintype κ] [DecidableEq κ] (i : κ) :
    (((Finset.univ.erase i).card : ℕ) : ℝ) = (Fintype.card κ : ℝ) - 1 := by
  have : Nonempty κ := ⟨i⟩
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-- Coordinate sum $\sum_{j \in \kappa} \delta_j = \hat{\beta}_i ((p - 1) c - 1)$. -/
theorem sum_absorptionDelta {κ : Type*} [Fintype κ] [DecidableEq κ] (βHat : κ → ℝ) (i : κ)
    (c : ℝ) :
    (∑ j : κ, absorptionDelta βHat i c j) = βHat i * (((Fintype.card κ : ℝ) - 1) * c - 1) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), absorptionDelta_self]
  have hconst : ∀ j ∈ Finset.univ.erase i, absorptionDelta βHat i c j = βHat i * c := fun j hj ↦
    absorptionDelta_ne βHat c (Finset.ne_of_mem_erase hj)
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_erase_univ_cast i]; ring

/-- Squared Euclidean norm $\sum_{j \in \kappa} \delta_j^2 = \hat{\beta}_i^2 (1 + (p - 1) c^2)$. -/
theorem sum_sq_absorptionDelta {κ : Type*} [Fintype κ] [DecidableEq κ] (βHat : κ → ℝ) (i : κ)
    (c : ℝ) :
    (∑ j : κ, absorptionDelta βHat i c j ^ 2) =
      βHat i ^ 2 * (1 + ((Fintype.card κ : ℝ) - 1) * c ^ 2) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), absorptionDelta_self]
  have hconst : ∀ j ∈ Finset.univ.erase i, absorptionDelta βHat i c j ^ 2 = (βHat i * c) ^ 2 :=
    fun j hj ↦ by rw [absorptionDelta_ne βHat c (Finset.ne_of_mem_erase hj)]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, card_erase_univ_cast i]; ring

/-- Self dot-product $\delta^{\mathsf{T}} \delta = \hat{\beta}_i^2 (1 + (p - 1) c^2)$. -/
theorem dotProduct_absorptionDelta_self {κ : Type*} [Fintype κ] [DecidableEq κ] (βHat : κ → ℝ)
    (i : κ) (c : ℝ) :
    absorptionDelta βHat i c ⬝ᵥ absorptionDelta βHat i c =
      βHat i ^ 2 * (1 + ((Fintype.card κ : ℝ) - 1) * c ^ 2) := by
  simp only [dotProduct, ← sq]
  exact sum_sq_absorptionDelta βHat i c

/-- Equicorrelated covariance quadratic form on `absorptionDelta`:
$\delta^{\mathsf{T}} (\mathbf{A} \mathbf{A}^{\mathsf{T}} \delta) =
  \hat{\beta}_i^2 [(1 - \Delta)^2 (1 + (p - 1) c^2) +
    (2\Delta + (p - 2)\Delta^2)((p - 1)c - 1)^2]$. -/
theorem absorptionDelta_quadForm {κ : Type*} [Fintype κ] [DecidableEq κ] (βHat : κ → ℝ) (i : κ)
    (Δ c : ℝ) :
    absorptionDelta βHat i c ⬝ᵥ
        ((collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ) *ᵥ absorptionDelta βHat i c) =
      βHat i ^ 2 * ((1 - Δ) ^ 2 * (1 + ((Fintype.card κ : ℝ) - 1) * c ^ 2) +
        (2 * Δ + ((Fintype.card κ : ℝ) - 2) * Δ ^ 2) *
          (((Fintype.card κ : ℝ) - 1) * c - 1) ^ 2) := by
  rw [collinearityMatrix_mul_transpose Δ, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul,
    dotProduct_onesMatrix_mulVec, sum_absorptionDelta, dotProduct_absorptionDelta_self,
    smul_eq_mul, smul_eq_mul]
  ring

/-- Population LOCO importance defined via `locoImportance` on `popMseLoss`. -/
noncomputable def popLocoImportance {Ω α : Type*} [MeasurableSpace Ω] (fHat fHatRetrained : α → ℝ)
    (W : Ω → α) (Y : Ω → ℝ) (μ : Measure Ω) : ℝ :=
  locoImportance (fun f y ↦ popMseLoss f W y μ) fHat fHatRetrained Y

lemma popLocoImportance_def {Ω α : Type*} [MeasurableSpace Ω] (fHat fHatRetrained : α → ℝ)
    (W : Ω → α) (Y : Ω → ℝ) (μ : Measure Ω) :
    popLocoImportance fHat fHatRetrained W Y μ =
      locoImportance (fun f y ↦ popMseLoss f W y μ) fHat fHatRetrained Y := rfl

@[simp, grind =]
lemma popLocoImportance_apply {Ω α : Type*} [MeasurableSpace Ω] (fHat fHatRetrained : α → ℝ)
    (W : Ω → α) (Y : Ω → ℝ) (μ : Measure Ω) :
    popLocoImportance fHat fHatRetrained W Y μ =
      √(popMseLoss fHatRetrained W Y μ - popMseLoss fHat W Y μ) := rfl

/-- Sample-matrix LOCO importance defined via `locoImportance` on `sampleMseLoss`. -/
noncomputable def sampleLocoImportance {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    (fHat fHatRetrained : Matrix ι κ ℝ → (ι → ℝ)) (X : Ω → Matrix ι κ ℝ) (y : Ω → (ι → ℝ))
    (μ : Measure Ω) : ℝ :=
  locoImportance (fun f yVal ↦ sampleMseLoss f X yVal μ) fHat fHatRetrained y

lemma sampleLocoImportance_def {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    (fHat fHatRetrained : Matrix ι κ ℝ → (ι → ℝ)) (X : Ω → Matrix ι κ ℝ) (y : Ω → (ι → ℝ))
    (μ : Measure Ω) :
    sampleLocoImportance fHat fHatRetrained X y μ =
      locoImportance (fun f yVal ↦ sampleMseLoss f X yVal μ) fHat fHatRetrained y := rfl

@[simp, grind =]
lemma sampleLocoImportance_apply {Ω ι κ : Type*} [MeasurableSpace Ω] [Fintype ι]
    (fHat fHatRetrained : Matrix ι κ ℝ → (ι → ℝ)) (X : Ω → Matrix ι κ ℝ) (y : Ω → (ι → ℝ))
    (μ : Measure Ω) :
    sampleLocoImportance fHat fHatRetrained X y μ =
      √(sampleMseLoss fHatRetrained X y μ - sampleMseLoss fHat X y μ) := rfl

private lemma measurable_vecMul_collinearity {κ : Type*} [Fintype κ] [DecidableEq κ] (Δ : ℝ) :
    Measurable fun z : κ → ℝ ↦ z ᵥ* collinearityMatrix κ Δ :=
  Measurable.of_eval fun _ ↦
    Finset.measurable_sum Finset.univ fun m _ ↦ (measurable_pi_apply m).mul measurable_const

/-- Independence of $Z$ and $\varepsilon$ implies independence of $X = Z \mathbf{A}$ and
$\varepsilon$. -/
lemma indepFun_latentPredictors_of_indepFun {Ω κ γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace γ] [Fintype κ] [DecidableEq κ] {Z : Ω → (κ → ℝ)} {ε : Ω → γ} {μ : Measure Ω}
    (hIndep : Z ⟂ᵢ[μ] ε) (Δ : ℝ) : latentPredictors Z Δ ⟂ᵢ[μ] ε := by
  have heq : latentPredictors Z Δ = (fun z : κ → ℝ ↦ z ᵥ* collinearityMatrix κ Δ) ∘ Z := by
    rw [latentPredictors_def]; rfl
  rw [heq]; exact hIndep.comp (measurable_vecMul_collinearity Δ) measurable_id

section PopRetrainedMse

variable {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ]
  [DecidableEq κ] {Z : Ω → (κ → ℝ)} [IsStandardLatentVector Z μ]

/-- Population prediction MSE of any coefficient vector $\gamma \in \mathbb{R}^\kappa$ equals
$\mathrm{Var}(\varepsilon) +
  (\gamma - \beta)^{\mathsf{T}} \mathbf{A} \mathbf{A}^{\mathsf{T}} (\gamma - \beta)$. -/
theorem popMseLoss_latentPredictors_eq_variance_add_quadForm {ε : Ω → ℝ} (Δ : ℝ) (γ β : κ → ℝ)
    (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0) (hIndep : Z ⟂ᵢ[μ] ε) :
    popMseLoss (fun x : κ → ℝ ↦ x ⬝ᵥ γ) (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ =
      variance ε μ +
        (γ - β) ⬝ᵥ ((collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ) *ᵥ (γ - β)) := by
  rw [latentResponse_def,
    popMseLoss_dotProduct_eq_variance_add_quadForm
      (memLp_two_latentPredictors IsStandardLatentVector.memLp_two Δ)
      (integral_latentPredictors_eq_zero IsStandardLatentVector.memLp_two
        IsStandardLatentVector.mean_zero Δ)
      hεL2 hεMean (indepFun_latentPredictors_of_indepFun hIndep Δ) γ β,
    covMatrix_latentPredictors Δ]

/-- Closed-form population MSE of `retrainedCoeffs βHat i c` under
`latentPredictors Z Δ ⟂ᵢ[μ] ε` and $\hat{\beta} = \beta$. -/
theorem popMseLoss_retrainedCoeffs_of_indep_predictors {βHat β : κ → ℝ} {ε : Ω → ℝ} (Δ c : ℝ)
    (i : κ) (hβ : βHat = β) (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hIndep : latentPredictors Z Δ ⟂ᵢ[μ] ε) :
    popMseLoss (fun x : κ → ℝ ↦ x ⬝ᵥ retrainedCoeffs βHat i c) (latentPredictors Z Δ)
        (latentResponse Z Δ β ε) μ =
      variance ε μ + β i ^ 2 * ((1 - Δ) ^ 2 * (1 + ((Fintype.card κ : ℝ) - 1) * c ^ 2) +
        (2 * Δ + ((Fintype.card κ : ℝ) - 2) * Δ ^ 2) *
          (((Fintype.card κ : ℝ) - 1) * c - 1) ^ 2) := by
  subst hβ
  rw [latentResponse_def,
    popMseLoss_dotProduct_eq_variance_add_quadForm
      (memLp_two_latentPredictors IsStandardLatentVector.memLp_two Δ)
      (integral_latentPredictors_eq_zero IsStandardLatentVector.memLp_two
        IsStandardLatentVector.mean_zero Δ)
      hεL2 hεMean hIndep (retrainedCoeffs βHat i c) βHat,
    covMatrix_latentPredictors Δ, retrainedCoeffs_sub, absorptionDelta_quadForm]

/-- Closed-form population MSE of `retrainedCoeffs βHat i c` when $\hat{\beta} = \beta$ and
$Z \perp \varepsilon$. -/
theorem popMseLoss_retrainedCoeffs {βHat β : κ → ℝ} {ε : Ω → ℝ} (Δ c : ℝ) (i : κ) (hβ : βHat = β)
    (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0) (hIndep : Z ⟂ᵢ[μ] ε) :
    popMseLoss (fun x : κ → ℝ ↦ x ⬝ᵥ retrainedCoeffs βHat i c) (latentPredictors Z Δ)
        (latentResponse Z Δ β ε) μ =
      variance ε μ + β i ^ 2 * ((1 - Δ) ^ 2 * (1 + ((Fintype.card κ : ℝ) - 1) * c ^ 2) +
        (2 * Δ + ((Fintype.card κ : ℝ) - 2) * Δ ^ 2) *
          (((Fintype.card κ : ℝ) - 1) * c - 1) ^ 2) :=
  popMseLoss_retrainedCoeffs_of_indep_predictors Δ c i hβ hεL2 hεMean
    (indepFun_latentPredictors_of_indepFun hIndep Δ)

end PopRetrainedMse

private lemma indepFun_row_of_indepFun_matrix {Ω ι κ : Type*} [MeasurableSpace Ω]
    {Z : Ω → Matrix ι κ ℝ} {ε : Ω → (ι → ℝ)} {μ : Measure Ω} (hIndep : Z ⟂ᵢ[μ] ε) (k : ι) :
    (fun ω j ↦ Z ω k j) ⟂ᵢ[μ] (fun ω ↦ ε ω k) :=
  hIndep.comp ((measurable_pi_apply k).comp (Matrix.ofMeasurableEquiv ι κ ℝ).symm.measurable)
    (measurable_pi_apply k)

/-- Closed-form expected sample-average MSE of `retrainedCoeffs βHat i c` on
`Matrix (Fin n) κ ℝ` ($n > 0$) when $\hat{\beta} = \beta$ and each noise coordinate has mean zero
and variance $v$. -/
theorem sampleMseLoss_retrainedCoeffs {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {n : ℕ} (hn : 0 < n)
    {Z : Ω → Matrix (Fin n) κ ℝ} [IsStandardLatentSample Z μ] {βHat β : κ → ℝ}
    {ε : Ω → (Fin n → ℝ)} {v : ℝ} (Δ c : ℝ) (i : κ) (hβ : βHat = β) (hIndep : Z ⟂ᵢ[μ] ε)
    (hεL2 : ∀ k : Fin n, MemLp (fun ω ↦ ε ω k) 2 μ)
    (hεMean : ∀ k : Fin n, ∫ ω, ε ω k ∂μ = 0)
    (hεVar : ∀ k : Fin n, variance (fun ω ↦ ε ω k) μ = v) :
    sampleMseLoss (fun X : Matrix (Fin n) κ ℝ ↦ X *ᵥ retrainedCoeffs βHat i c)
        (latentSamplePredictors Z Δ) (latentSampleResponse Z Δ β ε) μ =
      v + β i ^ 2 * ((1 - Δ) ^ 2 * (1 + ((Fintype.card κ : ℝ) - 1) * c ^ 2) +
        (2 * Δ + ((Fintype.card κ : ℝ) - 2) * Δ ^ 2) *
          (((Fintype.card κ : ℝ) - 1) * c - 1) ^ 2) := by
  let γ : κ → ℝ := retrainedCoeffs βHat i c
  have hrow_eq : ∀ (ω : Ω) (k : Fin n),
      ((latentSamplePredictors Z Δ ω *ᵥ retrainedCoeffs βHat i c) k -
          latentSampleResponse Z Δ β ε ω k) ^ 2 =
        (latentPredictors (fun ω' j ↦ Z ω' k j) Δ ω ⬝ᵥ γ -
          latentResponse (fun ω' j ↦ Z ω' k j) Δ β (fun ω' ↦ ε ω' k) ω) ^ 2 := fun ω k ↦ by
    rw [latentSampleResponse_apply, ← latentSamplePredictors_row]; rfl
  have hint : ∀ k : Fin n, Integrable
      (fun ω ↦ (latentPredictors (fun ω' j ↦ Z ω' k j) Δ ω ⬝ᵥ γ -
        latentResponse (fun ω' j ↦ Z ω' k j) Δ β (fun ω' ↦ ε ω' k) ω) ^ 2) μ := fun k ↦ by
    have hZrow := IsStandardLatentSample.row_isStandardLatentVector (Z := Z) (μ := μ) k
    have hX := memLp_two_latentPredictors (Z := fun ω' j ↦ Z ω' k j) (μ := μ) hZrow.memLp_two Δ
    have hfit : MemLp (fun ω ↦ latentPredictors (fun ω' j ↦ Z ω' k j) Δ ω ⬝ᵥ γ) 2 μ :=
      memLp_finsetSum Finset.univ fun j _ ↦ (hX j).mul_const (γ j)
    have hlin : MemLp (fun ω ↦ latentPredictors (fun ω' j ↦ Z ω' k j) Δ ω ⬝ᵥ β) 2 μ :=
      memLp_finsetSum Finset.univ fun j _ ↦ (hX j).mul_const (β j)
    have hresp : MemLp
        (fun ω ↦ latentResponse (fun ω' j ↦ Z ω' k j) Δ β (fun ω' ↦ ε ω' k) ω) 2 μ := by
      rw [latentResponse_def]; exact hlin.add (hεL2 k)
    exact (hfit.sub hresp).integrable_sq
  rw [sampleMseLoss_apply]
  simp_rw [hrow_eq]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ hint k]
  have hk_val : ∀ k ∈ (Finset.univ : Finset (Fin n)),
      (∫ ω, (latentPredictors (fun ω' j ↦ Z ω' k j) Δ ω ⬝ᵥ γ -
        latentResponse (fun ω' j ↦ Z ω' k j) Δ β (fun ω' ↦ ε ω' k) ω) ^ 2 ∂μ) =
      v + β i ^ 2 * ((1 - Δ) ^ 2 * (1 + ((Fintype.card κ : ℝ) - 1) * c ^ 2) +
        (2 * Δ + ((Fintype.card κ : ℝ) - 2) * Δ ^ 2) *
          (((Fintype.card κ : ℝ) - 1) * c - 1) ^ 2) := fun k _ ↦ by
    let _ : IsStandardLatentVector (fun ω' j ↦ Z ω' k j) μ :=
      IsStandardLatentSample.row_isStandardLatentVector k
    change popMseLoss (fun x : κ → ℝ ↦ x ⬝ᵥ retrainedCoeffs βHat i c)
        (latentPredictors (fun ω' j ↦ Z ω' k j) Δ)
        (latentResponse (fun ω' j ↦ Z ω' k j) Δ β (fun ω' ↦ ε ω' k)) μ = _
    rw [popMseLoss_retrainedCoeffs Δ c i hβ (hεL2 k) (hεMean k)
      (indepFun_row_of_indepFun_matrix hIndep k), hεVar k]
  rw [Finset.sum_congr rfl hk_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  field_simp [hn_ne]

end LocoAndUniformAbsorption

/-! ### 2. Exact Closed-Form LOCO Importance and Boundary Evaluations -/

section ExactLocoClosedForm

section PopExact

variable {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ]
  [DecidableEq κ] {Z : Ω → (κ → ℝ)} [IsStandardLatentVector Z μ]

/-- Exact closed-form population LOCO variable importance valid for all $\beta_i \in \mathbb{R}$:
$\mathrm{LOCO}_i = |\beta_i| \sqrt{(1 - \Delta)^2 (1 + (p - 1) c^2) +
  (2\Delta + (p - 2)\Delta^2)((p - 1) c - 1)^2}$. -/
theorem popLocoImportance_eq_exact {βHat β : κ → ℝ} {ε : Ω → ℝ} (Δ c : ℝ) (i : κ) (hβ : βHat = β)
    (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0) (hIndep : Z ⟂ᵢ[μ] ε) :
    popLocoImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) (fun x : κ → ℝ ↦ x ⬝ᵥ retrainedCoeffs βHat i c)
        (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ =
      |β i| * √((1 - Δ) ^ 2 * (1 + ((Fintype.card κ : ℝ) - 1) * c ^ 2) +
        (2 * Δ + ((Fintype.card κ : ℝ) - 2) * Δ ^ 2) *
          (((Fintype.card κ : ℝ) - 1) * c - 1) ^ 2) := by
  rw [popLocoImportance_apply, popMseLoss_retrainedCoeffs Δ c i hβ hεL2 hεMean hIndep,
    popMseLoss_latentPredictors_of_eq Z Δ hβ hεL2 hεMean, add_sub_cancel_left,
    Real.sqrt_mul (sq_nonneg (β i)), Real.sqrt_sq_eq_abs]

/-- Nonnegative-slope form ($0 \le \beta_i$) of exact population LOCO importance. -/
theorem popLocoImportance_eq_exact_of_nonneg {βHat β : κ → ℝ} {ε : Ω → ℝ} (Δ c : ℝ) (i : κ)
    (hβ : βHat = β) (hβi : 0 ≤ β i) (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hIndep : Z ⟂ᵢ[μ] ε) :
    popLocoImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) (fun x : κ → ℝ ↦ x ⬝ᵥ retrainedCoeffs βHat i c)
        (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ =
      β i * √((1 - Δ) ^ 2 * (1 + ((Fintype.card κ : ℝ) - 1) * c ^ 2) +
        (2 * Δ + ((Fintype.card κ : ℝ) - 2) * Δ ^ 2) *
          (((Fintype.card κ : ℝ) - 1) * c - 1) ^ 2) := by
  rw [popLocoImportance_eq_exact Δ c i hβ hεL2 hεMean hIndep, abs_of_nonneg hβi]

/-- At zero collinearity ($\Delta = 0$) and zero absorption ($c = 0$), population LOCO equals
$|\beta_i|$. -/
theorem popLocoImportance_zero_zero {βHat β : κ → ℝ} {ε : Ω → ℝ} (i : κ) (hβ : βHat = β)
    (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0) (hIndep : Z ⟂ᵢ[μ] ε) :
    popLocoImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) (fun x : κ → ℝ ↦ x ⬝ᵥ retrainedCoeffs βHat i 0)
        (latentPredictors Z 0) (latentResponse Z 0 β ε) μ = |β i| := by
  rw [popLocoImportance_eq_exact 0 0 i hβ hεL2 hεMean hIndep]; norm_num

/-- At $\Delta = 0$ and $c = 0$ with $0 \le \beta_i$, population LOCO equals $\beta_i$. -/
theorem popLocoImportance_zero_zero_of_nonneg {βHat β : κ → ℝ} {ε : Ω → ℝ} (i : κ) (hβ : βHat = β)
    (hβi : 0 ≤ β i) (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0) (hIndep : Z ⟂ᵢ[μ] ε) :
    popLocoImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) (fun x : κ → ℝ ↦ x ⬝ᵥ retrainedCoeffs βHat i 0)
        (latentPredictors Z 0) (latentResponse Z 0 β ε) μ = β i := by
  rw [popLocoImportance_zero_zero i hβ hεL2 hεMean hIndep, abs_of_nonneg hβi]

/-- At complete collinearity ($\Delta = 1$) and full uniform absorption $c = 1 / (p - 1)$ with
$p > 1$, population LOCO vanishes identically. -/
theorem popLocoImportance_one_inv_sub_one {βHat β : κ → ℝ} {ε : Ω → ℝ} (hp : 1 < Fintype.card κ)
    (i : κ) (hβ : βHat = β) (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hIndep : Z ⟂ᵢ[μ] ε) :
    popLocoImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat)
        (fun x : κ → ℝ ↦ x ⬝ᵥ retrainedCoeffs βHat i (1 / ((Fintype.card κ : ℝ) - 1)))
        (latentPredictors Z 1) (latentResponse Z 1 β ε) μ = 0 := by
  rw [popLocoImportance_eq_exact 1 (1 / ((Fintype.card κ : ℝ) - 1)) i hβ hεL2 hεMean hIndep]
  have hp1_ne : (Fintype.card κ : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < Fintype.card κ := by exact_mod_cast hp
    linarith
  have hrad : (1 - (1 : ℝ)) ^ 2 *
        (1 + ((Fintype.card κ : ℝ) - 1) * (1 / ((Fintype.card κ : ℝ) - 1)) ^ 2) +
      (2 * (1 : ℝ) + ((Fintype.card κ : ℝ) - 2) * (1 : ℝ) ^ 2) *
        (((Fintype.card κ : ℝ) - 1) * (1 / ((Fintype.card κ : ℝ) - 1)) - 1) ^ 2 = 0 := by
    field_simp [hp1_ne]; ring
  rw [hrad, Real.sqrt_zero, mul_zero]

end PopExact

section SampleExact

variable {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ]
  [DecidableEq κ] {n : ℕ} {Z : Ω → Matrix (Fin n) κ ℝ} [IsStandardLatentSample Z μ]

/-- Exact closed-form sample-matrix LOCO importance on `Matrix (Fin n) κ ℝ` ($n > 0$), valid for
all $\beta_i \in \mathbb{R}$. -/
theorem sampleLocoImportance_eq_exact (hn : 0 < n) {βHat β : κ → ℝ} {ε : Ω → (Fin n → ℝ)} {v : ℝ}
    (Δ c : ℝ) (i : κ) (hβ : βHat = β) (hIndep : Z ⟂ᵢ[μ] ε)
    (hεL2 : ∀ k : Fin n, MemLp (fun ω ↦ ε ω k) 2 μ)
    (hεMean : ∀ k : Fin n, ∫ ω, ε ω k ∂μ = 0)
    (hεVar : ∀ k : Fin n, variance (fun ω ↦ ε ω k) μ = v) :
    sampleLocoImportance (fun X : Matrix (Fin n) κ ℝ ↦ X *ᵥ βHat)
        (fun X : Matrix (Fin n) κ ℝ ↦ X *ᵥ retrainedCoeffs βHat i c)
        (latentSamplePredictors Z Δ) (latentSampleResponse Z Δ β ε) μ =
      |β i| * √((1 - Δ) ^ 2 * (1 + ((Fintype.card κ : ℝ) - 1) * c ^ 2) +
        (2 * Δ + ((Fintype.card κ : ℝ) - 2) * Δ ^ 2) *
          (((Fintype.card κ : ℝ) - 1) * c - 1) ^ 2) := by
  rw [sampleLocoImportance_apply,
    sampleMseLoss_retrainedCoeffs hn Δ c i hβ hIndep hεL2 hεMean hεVar,
    sampleMseLoss_latentSamplePredictors_of_eq hn Z Δ hβ hεL2 hεMean hεVar, add_sub_cancel_left,
    Real.sqrt_mul (sq_nonneg (β i)), Real.sqrt_sq_eq_abs]

/-- Nonnegative-slope form ($0 \le \beta_i$) of exact sample-matrix LOCO importance. -/
theorem sampleLocoImportance_eq_exact_of_nonneg (hn : 0 < n) {βHat β : κ → ℝ}
    {ε : Ω → (Fin n → ℝ)} {v : ℝ} (Δ c : ℝ) (i : κ) (hβ : βHat = β) (hβi : 0 ≤ β i)
    (hIndep : Z ⟂ᵢ[μ] ε) (hεL2 : ∀ k : Fin n, MemLp (fun ω ↦ ε ω k) 2 μ)
    (hεMean : ∀ k : Fin n, ∫ ω, ε ω k ∂μ = 0)
    (hεVar : ∀ k : Fin n, variance (fun ω ↦ ε ω k) μ = v) :
    sampleLocoImportance (fun X : Matrix (Fin n) κ ℝ ↦ X *ᵥ βHat)
        (fun X : Matrix (Fin n) κ ℝ ↦ X *ᵥ retrainedCoeffs βHat i c)
        (latentSamplePredictors Z Δ) (latentSampleResponse Z Δ β ε) μ =
      β i * √((1 - Δ) ^ 2 * (1 + ((Fintype.card κ : ℝ) - 1) * c ^ 2) +
        (2 * Δ + ((Fintype.card κ : ℝ) - 2) * Δ ^ 2) *
          (((Fintype.card κ : ℝ) - 1) * c - 1) ^ 2) := by
  rw [sampleLocoImportance_eq_exact hn Δ c i hβ hIndep hεL2 hεMean hεVar, abs_of_nonneg hβi]

end SampleExact

end ExactLocoClosedForm

/-! ### 3. Absorption Coefficient Formula, Sublinearity, Monotonicity, and OLS Optimality -/

section AbsorptionFormulaAndOptimality

/-- Expanded quadratic denominator
$1 - 4\Delta + 2p\Delta + p^2\Delta^2 - 3p\Delta^2 + 3\Delta^2$ of the absorption coefficient. -/
def absorptionDenom (p : ℕ) (Δ : ℝ) : ℝ :=
  1 - 4 * Δ + 2 * (p : ℝ) * Δ + (p : ℝ) ^ 2 * Δ ^ 2 - 3 * (p : ℝ) * Δ ^ 2 + 3 * Δ ^ 2

lemma absorptionDenom_def (p : ℕ) (Δ : ℝ) :
  absorptionDenom p Δ =
    1 - 4 * Δ + 2 * (p : ℝ) * Δ + (p : ℝ) ^ 2 * Δ ^ 2 - 3 * (p : ℝ) * Δ ^ 2 + 3 * Δ ^ 2 := rfl

@[simp, grind =]
lemma absorptionDenom_apply (p : ℕ) (Δ : ℝ) :
  absorptionDenom p Δ =
    1 - 4 * Δ + 2 * (p : ℝ) * Δ + (p : ℝ) ^ 2 * Δ ^ 2 - 3 * (p : ℝ) * Δ ^ 2 + 3 * Δ ^ 2 := rfl

/-- Rational absorption coefficient
$c(\Delta, p) = \frac{2\Delta + (p - 2)\Delta^2}{1 - 4\Delta + 2p\Delta + p^2\Delta^2 -
  3p\Delta^2 + 3\Delta^2}$. -/
noncomputable def absorptionCoeff (p : ℕ) (Δ : ℝ) : ℝ :=
  (2 * Δ + ((p : ℝ) - 2) * Δ ^ 2) / absorptionDenom p Δ

lemma absorptionCoeff_def (p : ℕ) (Δ : ℝ) :
    absorptionCoeff p Δ = (2 * Δ + ((p : ℝ) - 2) * Δ ^ 2) / absorptionDenom p Δ := rfl

@[simp, grind =]
lemma absorptionCoeff_apply (p : ℕ) (Δ : ℝ) :
    absorptionCoeff p Δ = (2 * Δ + ((p : ℝ) - 2) * Δ ^ 2) / absorptionDenom p Δ := rfl

/-- Sum-of-squares factorization
`absorptionDenom p Δ = (1 + (p - 2) * Δ)^2 + (p - 1) * Δ^2`. -/
theorem absorptionDenom_eq_add_sq (p : ℕ) (Δ : ℝ) :
    absorptionDenom p Δ = (1 + ((p : ℝ) - 2) * Δ) ^ 2 + ((p : ℝ) - 1) * Δ ^ 2 := by
  rw [absorptionDenom_def]; ring

/-- For $p \ge 2$ and $\Delta \ge 0$, `1 ≤ absorptionDenom p Δ`. -/
theorem one_le_absorptionDenom {p : ℕ} {Δ : ℝ} (hp : 2 ≤ p) (hΔ : 0 ≤ Δ) :
    1 ≤ absorptionDenom p Δ := by
  rw [absorptionDenom_eq_add_sq]
  have hp2 : (0 : ℝ) ≤ (p : ℝ) - 2 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have h1 : 1 ≤ 1 + ((p : ℝ) - 2) * Δ := le_add_of_nonneg_right (mul_nonneg hp2 hΔ)
  nlinarith [sq_nonneg Δ]

/-- Strict positivity of `absorptionDenom p Δ` for all $p \ge 2$ and $\Delta \ge 0$. -/
theorem absorptionDenom_pos {p : ℕ} {Δ : ℝ} (hp : 2 ≤ p) (hΔ : 0 ≤ Δ) :
    0 < absorptionDenom p Δ := lt_of_lt_of_le zero_lt_one (one_le_absorptionDenom hp hΔ)

/-- Strict positivity of `absorptionDenom p Δ` for all $p \ge 1$ and $\Delta \in [0, 1)$. -/
theorem absorptionDenom_pos_of_mem_Ico {p : ℕ} {Δ : ℝ} (hp : 1 ≤ p)
    (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1) : 0 < absorptionDenom p Δ := by
  obtain rfl | hp2 : p = 1 ∨ 2 ≤ p := by omega
  · rw [absorptionDenom_eq_add_sq]
    have heq : (1 + (((1 : ℕ) : ℝ) - 2) * Δ) ^ 2 + (((1 : ℕ) : ℝ) - 1) * Δ ^ 2 = (1 - Δ) ^ 2 := by
      norm_num; ring
    rw [heq]; exact sq_pos_of_pos (sub_pos.mpr hΔ.2)
  · exact absorptionDenom_pos hp2 hΔ.1

/-- Evaluation of `absorptionCoeff p` at $\Delta = 0$: $c(0, p) = 0$. -/
theorem absorptionCoeff_zero (p : ℕ) : absorptionCoeff p 0 = 0 := by
  rw [absorptionCoeff_def, absorptionDenom_def]; norm_num

/-- Evaluation of `absorptionCoeff p` at $\Delta = 1$ for $p > 1$: $c(1, p) = 1 / (p - 1)$. -/
theorem absorptionCoeff_one {p : ℕ} (hp : 1 < p) :
    absorptionCoeff p 1 = 1 / ((p : ℝ) - 1) := by
  rw [absorptionCoeff_def, absorptionDenom_def]
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  have hp1 : (p : ℝ) - 1 ≠ 0 := by
    have : (1 : ℝ) < p := by exact_mod_cast hp
    linarith
  have hnum : 2 * (1 : ℝ) + ((p : ℝ) - 2) * (1 : ℝ) ^ 2 = (p : ℝ) := by ring
  have hden : 1 - 4 * (1 : ℝ) + 2 * (p : ℝ) * 1 + (p : ℝ) ^ 2 * 1 ^ 2 -
      3 * (p : ℝ) * 1 ^ 2 + 3 * (1 : ℝ) ^ 2 = (p : ℝ) * ((p : ℝ) - 1) := by ring
  rw [hnum, hden]; field_simp [hp0, hp1]

/-- Key algebraic simplification $(p - 1) c(\Delta, p) - 1 = -(1 - \Delta)^2 / d$ whenever
$d = \mathrm{absorptionDenom}\,p\,\Delta \ne 0$. -/
theorem sub_one_mul_absorptionCoeff {p : ℕ} {Δ : ℝ} (hd : absorptionDenom p Δ ≠ 0) :
    ((p : ℝ) - 1) * absorptionCoeff p Δ - 1 = -(1 - Δ) ^ 2 / absorptionDenom p Δ := by
  rw [absorptionCoeff_def]; field_simp [hd]; rw [absorptionDenom_def]; ring

/-- Nonnegativity of `absorptionCoeff p Δ` for $p \ge 2$ and $\Delta \ge 0$. -/
theorem absorptionCoeff_nonneg {p : ℕ} {Δ : ℝ} (hp : 2 ≤ p) (hΔ : 0 ≤ Δ) :
    0 ≤ absorptionCoeff p Δ := by
  rw [absorptionCoeff_def]
  refine div_nonneg ?_ (absorptionDenom_pos hp hΔ).le
  have hp2 : (0 : ℝ) ≤ (p : ℝ) - 2 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  nlinarith [sq_nonneg Δ]

/-- Strict positivity of `absorptionCoeff p Δ` for $p \ge 2$ and $\Delta > 0$. -/
theorem absorptionCoeff_pos {p : ℕ} {Δ : ℝ} (hp : 2 ≤ p) (hΔ : 0 < Δ) :
    0 < absorptionCoeff p Δ := by
  rw [absorptionCoeff_def]
  refine div_pos ?_ (absorptionDenom_pos hp hΔ.le)
  have hp2 : (0 : ℝ) ≤ (p : ℝ) - 2 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hsq : 0 ≤ ((p : ℝ) - 2) * Δ ^ 2 := mul_nonneg hp2 (sq_nonneg Δ)
  linarith

/-- Strict upper bound $c(\Delta, p) < 1 / (p - 1)$ for $p \ge 2$ and $\Delta \in [0, 1)$. -/
theorem absorptionCoeff_lt_inv_sub_one {p : ℕ} {Δ : ℝ} (hp : 2 ≤ p)
    (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1) : absorptionCoeff p Δ < 1 / ((p : ℝ) - 1) := by
  have hd : 0 < absorptionDenom p Δ := absorptionDenom_pos hp hΔ.1
  have hp1 : 0 < (p : ℝ) - 1 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hsub := sub_one_mul_absorptionCoeff (p := p) (Δ := Δ) hd.ne'
  rw [neg_div] at hsub
  have hpos_frac : 0 < (1 - Δ) ^ 2 / absorptionDenom p Δ :=
    div_pos (sq_pos_of_pos (sub_pos.mpr hΔ.2)) hd
  exact (lt_div_iff₀' hp1).mpr (by linarith)

private lemma absorptionCoeff_chord_numer_sub (p : ℕ) (Δ : ℝ) :
    ((p : ℝ) - 1) * (2 * Δ + ((p : ℝ) - 2) * Δ ^ 2) - Δ * absorptionDenom p Δ =
      Δ * (1 - Δ) * ((2 * (p : ℝ) - 3) + (((p : ℝ) - 2) ^ 2 + ((p : ℝ) - 1)) * Δ) := by
  rw [absorptionDenom_def]; ring

/-- Sublinear strict chord inequality on `(0, 1)`: for $p \ge 2$ and $\Delta \in (0, 1)$,
$\frac{\Delta}{p - 1} < c(\Delta, p)$, showing that `absorptionCoeff p` lies strictly above the
linear chord joining $(0, 0)$ and $(1, 1 / (p - 1))$. -/
theorem div_sub_one_lt_absorptionCoeff {p : ℕ} {Δ : ℝ} (hp : 2 ≤ p)
    (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) : Δ / ((p : ℝ) - 1) < absorptionCoeff p Δ := by
  have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have hd : 0 < absorptionDenom p Δ := absorptionDenom_pos hp hΔ.1.le
  rw [absorptionCoeff_def, div_lt_div_iff₀ hp1 hd]
  have hp_lin : 0 < 2 * (p : ℝ) - 3 := by linarith
  have hp_quad : 0 < ((p : ℝ) - 2) ^ 2 + ((p : ℝ) - 1) :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) hp1
  have hfac : 0 < Δ * (1 - Δ) *
      ((2 * (p : ℝ) - 3) + (((p : ℝ) - 2) ^ 2 + ((p : ℝ) - 1)) * Δ) :=
    mul_pos (mul_pos hΔ.1 (sub_pos.mpr hΔ.2)) (add_pos hp_lin (mul_pos hp_quad hΔ.1))
  linarith [absorptionCoeff_chord_numer_sub p Δ]

/-- Non-strict chord inequality on `[0, 1]`: for $p \ge 2$ and $\Delta \in [0, 1]$,
$\frac{\Delta}{p - 1} \le c(\Delta, p)$. -/
theorem div_sub_one_le_absorptionCoeff {p : ℕ} {Δ : ℝ} (hp : 2 ≤ p)
    (hΔ : Δ ∈ Set.Icc (0 : ℝ) 1) : Δ / ((p : ℝ) - 1) ≤ absorptionCoeff p Δ := by
  have hp2 : (2 : ℝ) ≤ p := Nat.ofNat_le_cast.mpr hp
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have hd : 0 < absorptionDenom p Δ := absorptionDenom_pos hp hΔ.1
  rw [absorptionCoeff_def, div_le_div_iff₀ hp1 hd]
  have hp_lin : 0 < 2 * (p : ℝ) - 3 := by linarith
  have hp_quad : 0 < ((p : ℝ) - 2) ^ 2 + ((p : ℝ) - 1) :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) hp1
  have hfac : 0 ≤ Δ * (1 - Δ) *
      ((2 * (p : ℝ) - 3) + (((p : ℝ) - 2) ^ 2 + ((p : ℝ) - 1)) * Δ) :=
    mul_nonneg (mul_nonneg hΔ.1 (sub_nonneg.mpr hΔ.2))
      (add_nonneg hp_lin.le (mul_nonneg hp_quad.le hΔ.1))
  linarith [absorptionCoeff_chord_numer_sub p Δ]

/-- Global continuity of the quadratic denominator `absorptionDenom p` on $\mathbb{R}$. -/
theorem continuous_absorptionDenom (p : ℕ) : Continuous (absorptionDenom p) := by
  have heq : absorptionDenom p =
      fun Δ ↦ (1 + ((p : ℝ) - 2) * Δ) ^ 2 + ((p : ℝ) - 1) * Δ ^ 2 := by
    ext Δ; exact absorptionDenom_eq_add_sq p Δ
  rw [heq]
  exact ((continuous_const.add (continuous_const.mul continuous_id)).pow 2).add
    (continuous_const.mul (continuous_id.pow 2))

/-- Pointwise continuity of `absorptionCoeff p` at every $\Delta \in \mathbb{R}$ where
`absorptionDenom p Δ ≠ 0`. -/
theorem continuousAt_absorptionCoeff {p : ℕ} {Δ : ℝ} (hd : absorptionDenom p Δ ≠ 0) :
    ContinuousAt (absorptionCoeff p) Δ := by
  have hnum : Continuous fun x : ℝ ↦ 2 * x + ((p : ℝ) - 2) * x ^ 2 :=
    (continuous_const.mul continuous_id).add (continuous_const.mul (continuous_id.pow 2))
  exact hnum.continuousAt.div (continuous_absorptionDenom p).continuousAt hd

/-- Left-hand convergence of `absorptionCoeff p` to its uniform-share upper bound $1 / (p - 1)$ as
$\Delta \to 1^-$ for $p > 1$. -/
theorem tendsto_absorptionCoeff_nhdsWithin_one {p : ℕ} (hp : 1 < p) :
    Tendsto (absorptionCoeff p) (𝓝[<] 1) (𝓝 (1 / ((p : ℝ) - 1))) := by
  have hd : absorptionDenom p 1 ≠ 0 := (absorptionDenom_pos (by omega) zero_le_one).ne'
  rw [← absorptionCoeff_one hp]
  exact (continuousAt_absorptionCoeff hd).tendsto.mono_left nhdsWithin_le_nhds

/-- Exact identity $1 + c(\Delta, p) =
\frac{(1 + (p - 1)\Delta)^2}{(1 + (p - 2)\Delta)^2 + (p - 1)\Delta^2}$ whenever
`absorptionDenom p Δ ≠ 0`. -/
theorem one_add_absorptionCoeff {p : ℕ} {Δ : ℝ} (hd : absorptionDenom p Δ ≠ 0) :
    1 + absorptionCoeff p Δ =
      (1 + ((p : ℝ) - 1) * Δ) ^ 2 /
        ((1 + ((p : ℝ) - 2) * Δ) ^ 2 + ((p : ℝ) - 1) * Δ ^ 2) := by
  rw [← absorptionDenom_eq_add_sq, absorptionCoeff_def]; field_simp [hd]
  rw [absorptionDenom_def]; ring

/-- Sharp strict two-sided bounds $1 < \sqrt{1 + c(\Delta, p)} < \frac{p}{p - 1}$ for $p \ge 2$ and
$\Delta \in (0, 1)$. -/
theorem sqrt_one_add_absorptionCoeff_bounds {p : ℕ} {Δ : ℝ} (hp : 2 ≤ p)
    (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1) :
    1 < √(1 + absorptionCoeff p Δ) ∧ √(1 + absorptionCoeff p Δ) < (p : ℝ) / ((p : ℝ) - 1) := by
  have hc_pos : 0 < absorptionCoeff p Δ := absorptionCoeff_pos hp hΔ.1
  have hc_lt := absorptionCoeff_lt_inv_sub_one hp ⟨hΔ.1.le, hΔ.2⟩
  have hp1 : 0 < (p : ℝ) - 1 := by have := Nat.ofNat_le_cast (α := ℝ).mpr hp; linarith
  have hleft : 1 < √(1 + absorptionCoeff p Δ) := by
    simpa using Real.sqrt_lt_sqrt zero_le_one (by linarith : (1 : ℝ) < 1 + absorptionCoeff p Δ)
  have hgt1 : 1 < (p : ℝ) / ((p : ℝ) - 1) := (one_lt_div hp1).mpr (by linarith)
  have hsum : 1 + 1 / ((p : ℝ) - 1) = (p : ℝ) / ((p : ℝ) - 1) := by field_simp [hp1.ne']; ring
  have hsq : 1 + absorptionCoeff p Δ < ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by nlinarith
  exact ⟨hleft, by simpa [Real.sqrt_sq (by linarith : 0 ≤ (p : ℝ) / ((p : ℝ) - 1))] using
    Real.sqrt_lt_sqrt (by linarith) hsq⟩

/-- Non-strict two-sided bounds $1 \le \sqrt{1 + c(\Delta, p)} \le \frac{p}{p - 1}$ for $p \ge 2$
and $\Delta \in [0, 1)$. -/
theorem sqrt_one_add_absorptionCoeff_le {p : ℕ} {Δ : ℝ} (hp : 2 ≤ p)
    (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1) :
    1 ≤ √(1 + absorptionCoeff p Δ) ∧ √(1 + absorptionCoeff p Δ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by
  rcases eq_or_lt_of_le hΔ.1 with rfl | hpos
  · rw [absorptionCoeff_zero, add_zero, Real.sqrt_one]
    have hp1 : 0 < (p : ℝ) - 1 := by have := Nat.ofNat_le_cast (α := ℝ).mpr hp; linarith
    exact ⟨le_rfl, ((one_lt_div hp1).mpr (by linarith)).le⟩
  · obtain ⟨hl, hr⟩ := sqrt_one_add_absorptionCoeff_bounds hp ⟨hpos, hΔ.2⟩
    exact ⟨hl.le, hr.le⟩

/-- Strict monotonicity of `absorptionCoeff p` on `[0, 1]` for $p \ge 2$. -/
theorem strictMonoOn_absorptionCoeff_Icc {p : ℕ} (hp : 2 ≤ p) :
    StrictMonoOn (absorptionCoeff p) (Set.Icc (0 : ℝ) 1) := by
  intro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ hxy
  have hdx : 0 < absorptionDenom p x := absorptionDenom_pos hp hx0
  have hdy : 0 < absorptionDenom p y := absorptionDenom_pos hp hy0
  have hp2 : (0 : ℝ) ≤ (p : ℝ) - 2 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp
    linarith
  have hp1 : 0 < (p : ℝ) - 1 := by linarith
  have hden_lt : absorptionDenom p x < absorptionDenom p y := by
    have hdiff : absorptionDenom p y - absorptionDenom p x =
        (((p : ℝ) - 2) ^ 2 + ((p : ℝ) - 1)) * (y - x) * (y + x) +
          2 * ((p : ℝ) - 2) * (y - x) := by
      rw [absorptionDenom_eq_add_sq p y, absorptionDenom_eq_add_sq p x]; ring
    have h1_pos : 0 < (((p : ℝ) - 2) ^ 2 + ((p : ℝ) - 1)) * (y - x) * (y + x) :=
      mul_pos (mul_pos (by positivity) (sub_pos.mpr hxy)) (by linarith)
    have h2_nonneg : 0 ≤ 2 * ((p : ℝ) - 2) * (y - x) :=
      mul_nonneg (mul_nonneg zero_le_two hp2) (sub_nonneg.mpr hxy.le)
    linarith
  have hnum_lt : (1 - y) ^ 2 < (1 - x) ^ 2 := by
    have hdiff : (1 - x) ^ 2 - (1 - y) ^ 2 = (y - x) * (2 - x - y) := by ring
    nlinarith [sub_pos.mpr hxy]
  have hfrac_lt : (1 - y) ^ 2 / absorptionDenom p y < (1 - x) ^ 2 / absorptionDenom p x := by
    rw [div_lt_div_iff₀ hdy hdx]
    have hle1 := mul_lt_mul_of_pos_right hnum_lt hdx
    have hle2 := mul_le_mul_of_nonneg_left hden_lt.le (sq_nonneg (1 - x))
    linarith
  have hx_eq := sub_one_mul_absorptionCoeff (p := p) (Δ := x) hdx.ne'
  have hy_eq := sub_one_mul_absorptionCoeff (p := p) (Δ := y) hdy.ne'
  rw [neg_div] at hx_eq hy_eq
  exact lt_of_mul_lt_mul_left (by linarith) hp1.le

/-- Strict monotonicity of `absorptionCoeff p` on `[0, 1)` for $p \ge 2$. -/
theorem strictMonoOn_absorptionCoeff {p : ℕ} (hp : 2 ≤ p) :
    StrictMonoOn (absorptionCoeff p) (Set.Ico (0 : ℝ) 1) :=
  (strictMonoOn_absorptionCoeff_Icc hp).mono Set.Ico_subset_Icc_self

/-- Off-target normal-equation vanishing: for every $j \ne i$, entry $j$ of
$(\mathbf{A} \mathbf{A}^{\mathsf{T}}) \delta$ vanishes identically at
$c = \mathrm{absorptionCoeff}\,|\kappa|\,\Delta$ whenever
`absorptionDenom (Fintype.card κ) Δ ≠ 0`. -/
theorem collinearity_cov_mulVec_absorptionDelta_ne {κ : Type*} [Fintype κ] [DecidableEq κ]
    (β : κ → ℝ) {i j : κ} {Δ : ℝ} (hji : j ≠ i)
    (hd : absorptionDenom (Fintype.card κ) Δ ≠ 0) :
    ((collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ) *ᵥ
        absorptionDelta β i (absorptionCoeff (Fintype.card κ) Δ)) j = 0 := by
  set p : ℕ := Fintype.card κ
  rw [collinearityMatrix_mul_transpose Δ, Matrix.add_mulVec, Matrix.smul_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
    onesMatrix_mulVec, sum_absorptionDelta, absorptionDelta_ne β _ hji, smul_eq_mul, smul_eq_mul]
  change (2 * Δ + ((p : ℝ) - 2) * Δ ^ 2) * (β i * (((p : ℝ) - 1) * absorptionCoeff p Δ - 1)) +
      (1 - Δ) ^ 2 * (β i * absorptionCoeff p Δ) = 0
  rw [sub_one_mul_absorptionCoeff hd, absorptionCoeff_def]; field_simp [hd]; ring

private lemma quadForm_collinearity_eq_sum_sq {κ : Type*} [Fintype κ] [DecidableEq κ] (Δ : ℝ)
    (u : κ → ℝ) :
    u ⬝ᵥ ((collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ) *ᵥ u) =
      ∑ j : κ, (collinearityMatrix κ Δ *ᵥ u) j ^ 2 := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, collinearityMatrix_transpose,
    ← Matrix.mulVec_transpose, collinearityMatrix_transpose]
  simp [dotProduct, sq]

private lemma quadForm_collinearity_eq_zero_iff {κ : Type*} [Fintype κ] [DecidableEq κ] {Δ : ℝ}
    (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1) (u : κ → ℝ) :
    u ⬝ᵥ ((collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ) *ᵥ u) = 0 ↔ u = 0 := by
  rw [quadForm_collinearity_eq_sum_sq,
    Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg ((collinearityMatrix κ Δ *ᵥ u) j)]
  have hinj : Function.Injective (collinearityMatrix κ Δ).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (isUnit_collinearityMatrix_of_mem_Ico hΔ)
  refine ⟨fun h ↦ hinj ?_, fun hu ↦ by simp [hu]⟩
  ext j; simpa using sq_eq_zero_iff.mp (h j (Finset.mem_univ j))

/-- Exact Pythagorean covariance decomposition around
`retrainedCoeffs β i (absorptionCoeff (Fintype.card κ) Δ)` for any $\gamma$ with $\gamma_i = 0$. -/
theorem dropFeature_quadForm_decomposition {κ : Type*} [Fintype κ] [DecidableEq κ] (β : κ → ℝ)
    (i : κ) {Δ : ℝ} (hd : absorptionDenom (Fintype.card κ) Δ ≠ 0) {γ : κ → ℝ} (hγ : γ i = 0) :
    (γ - β) ⬝ᵥ ((collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ) *ᵥ (γ - β)) =
      (retrainedCoeffs β i (absorptionCoeff (Fintype.card κ) Δ) - β) ⬝ᵥ
          ((collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ) *ᵥ
            (retrainedCoeffs β i (absorptionCoeff (Fintype.card κ) Δ) - β)) +
        (γ - retrainedCoeffs β i (absorptionCoeff (Fintype.card κ) Δ)) ⬝ᵥ
          ((collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ) *ᵥ
            (γ - retrainedCoeffs β i (absorptionCoeff (Fintype.card κ) Δ))) := by
  set γ₀ := retrainedCoeffs β i (absorptionCoeff (Fintype.card κ) Δ)
  set M : Matrix κ κ ℝ := collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ
  set δ : κ → ℝ := absorptionDelta β i (absorptionCoeff (Fintype.card κ) Δ)
  set u : κ → ℝ := γ - γ₀
  have hγ₀_sub : γ₀ - β = δ := retrainedCoeffs_sub β i (absorptionCoeff (Fintype.card κ) Δ)
  have hsplit : γ - β = δ + u := by dsimp [u]; rw [← hγ₀_sub]; abel
  have hu_self : u i = 0 := by simp [u, γ₀, hγ]
  have horth : u ⬝ᵥ (M *ᵥ δ) = 0 := by
    rw [dotProduct]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hji : j = i
    · subst hji; rw [hu_self, zero_mul]
    · rw [collinearity_cov_mulVec_absorptionDelta_ne β hji hd, mul_zero]
  have hsym : Mᵀ = M := by dsimp [M]; rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have horth2 : δ ⬝ᵥ (M *ᵥ u) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hsym, dotProduct_comm, horth]
  rw [hsplit, hγ₀_sub, Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct, horth,
    horth2]
  ring

/-- First-principles population-OLS characterization of the absorption coefficient: for
$\Delta \in [0, 1)$, among all linear predictors $\gamma \in \mathbb{R}^\kappa$ with $\gamma_i = 0$,
`retrainedCoeffs β i (absorptionCoeff (Fintype.card κ) Δ)` is the unique global minimizer of
population validation MSE. -/
theorem isMinOn_popMseLoss_dropFeature_iff {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {Z : Ω → (κ → ℝ)}
    [IsStandardLatentVector Z μ] {ε : Ω → ℝ} {Δ : ℝ} (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1)
    (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0) (hIndep : Z ⟂ᵢ[μ] ε) (β : κ → ℝ) (i : κ)
    (γ : κ → ℝ) :
    (γ i = 0 ∧ IsMinOn (fun γ' : κ → ℝ ↦
        popMseLoss (fun x : κ → ℝ ↦ x ⬝ᵥ γ') (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ)
      {γ' : κ → ℝ | γ' i = 0} γ) ↔
      γ = retrainedCoeffs β i (absorptionCoeff (Fintype.card κ) Δ) := by
  have : Nonempty κ := ⟨i⟩
  have hd := (absorptionDenom_pos_of_mem_Ico (Fintype.card_pos (α := κ)) hΔ).ne'
  set γ₀ := retrainedCoeffs β i (absorptionCoeff (Fintype.card κ) Δ)
  have hγ₀_mem : γ₀ ∈ {γ' : κ → ℝ | γ' i = 0} := retrainedCoeffs_self β i _
  have hdecomp : ∀ {γ' : κ → ℝ}, γ' i = 0 →
      popMseLoss (fun x : κ → ℝ ↦ x ⬝ᵥ γ') (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ =
        popMseLoss (fun x : κ → ℝ ↦ x ⬝ᵥ γ₀) (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ +
          (γ' - γ₀) ⬝ᵥ ((collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ) *ᵥ (γ' - γ₀)) :=
    fun hγ' ↦ by
      rw [popMseLoss_latentPredictors_eq_variance_add_quadForm Δ _ β hεL2 hεMean hIndep,
        popMseLoss_latentPredictors_eq_variance_add_quadForm Δ γ₀ β hεL2 hεMean hIndep,
        dropFeature_quadForm_decomposition β i hd hγ']; ring
  rw [isMinOn_iff]
  refine ⟨fun ⟨hγ0, hmin⟩ ↦ ?_, fun hγ_eq ↦ ?_⟩
  · have hle := hmin γ₀ hγ₀_mem
    rw [hdecomp hγ0] at hle
    have hnonneg : 0 ≤ (γ - γ₀) ⬝ᵥ
        ((collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ) *ᵥ (γ - γ₀)) := by
      rw [quadForm_collinearity_eq_sum_sq Δ (γ - γ₀)]
      exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    exact sub_eq_zero.mp ((quadForm_collinearity_eq_zero_iff hΔ (γ - γ₀)).mp (by linarith))
  · subst hγ_eq
    refine ⟨hγ₀_mem, fun γ' hγ' ↦ ?_⟩
    rw [hdecomp hγ', quadForm_collinearity_eq_sum_sq Δ (γ' - γ₀)]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

/-- Unconstrained population-OLS characterization under training-feature permutation: when feature
$i$ is replaced by a zero-mean `L²` random variable $\tilde{X}_i$ with
$\mathrm{Var}(\tilde{X}_i) > 0$ independent of $(Z, \varepsilon)$,
`retrainedCoeffs β i (absorptionCoeff (Fintype.card κ) Δ)` is the unique unconstrained minimizer on
`Set.univ` of population MSE over all $\gamma \in \mathbb{R}^\kappa$. -/
theorem isMinOn_popMseLoss_permutedFeature_iff {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype κ] [DecidableEq κ] {Z : Ω → (κ → ℝ)}
    [IsStandardLatentVector Z μ] {ε xTilde : Ω → ℝ} {Δ : ℝ} (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1)
    (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0) (hIndep : Z ⟂ᵢ[μ] ε)
    (hxL2 : MemLp xTilde 2 μ) (hxMean : ∫ ω, xTilde ω ∂μ = 0) (hxVar : 0 < variance xTilde μ)
    (hxIndep : (fun ω ↦ (Z ω, ε ω)) ⟂ᵢ[μ] xTilde) (β : κ → ℝ) (i : κ) (γ : κ → ℝ) :
    IsMinOn (fun γ' : κ → ℝ ↦
        popMseLoss (fun x : κ → ℝ ↦ x ⬝ᵥ γ')
          (fun ω ↦ Function.update (latentPredictors Z Δ ω) i (xTilde ω))
          (latentResponse Z Δ β ε) μ) Set.univ γ ↔
      γ = retrainedCoeffs β i (absorptionCoeff (Fintype.card κ) Δ) := by
  set γ₀ := retrainedCoeffs β i (absorptionCoeff (Fintype.card κ) Δ)
  have hXL2 := memLp_two_latentPredictors (Z := Z) (μ := μ) IsStandardLatentVector.memLp_two Δ
  have hXMean := integral_latentPredictors_eq_zero (Z := Z) (μ := μ)
    IsStandardLatentVector.memLp_two IsStandardLatentVector.mean_zero Δ
  have hsplit : ∀ γ' : κ → ℝ,
      popMseLoss (fun x : κ → ℝ ↦ x ⬝ᵥ γ')
          (fun ω ↦ Function.update (latentPredictors Z Δ ω) i (xTilde ω))
          (latentResponse Z Δ β ε) μ =
        popMseLoss (fun x : κ → ℝ ↦ x ⬝ᵥ Function.update γ' i 0) (latentPredictors Z Δ)
            (latentResponse Z Δ β ε) μ + γ' i ^ 2 * variance xTilde μ := fun γ' ↦ by
    let R : Ω → ℝ := fun ω ↦
      latentPredictors Z Δ ω ⬝ᵥ Function.update γ' i 0 - latentResponse Z Δ β ε ω
    let S : Ω → ℝ := fun ω ↦ γ' i * xTilde ω
    have hpt : ∀ ω, (Function.update (latentPredictors Z Δ ω) i (xTilde ω) ⬝ᵥ γ' -
        latentResponse Z Δ β ε ω) ^ 2 = (R + S) ω ^ 2 := fun ω ↦ by
      have hdot : Function.update (latentPredictors Z Δ ω) i (xTilde ω) ⬝ᵥ γ' =
          latentPredictors Z Δ ω ⬝ᵥ Function.update γ' i 0 + γ' i * xTilde ω := by
        rw [dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
          dotProduct, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
        simp only [Function.update_self]
        have hrest : ∀ j ∈ Finset.univ.erase i,
            Function.update (latentPredictors Z Δ ω) i (xTilde ω) j * γ' j =
              latentPredictors Z Δ ω j * Function.update γ' i 0 j := fun j hj ↦ by
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj),
            Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        rw [Finset.sum_congr rfl hrest]; ring
      rw [Pi.add_apply, hdot]; dsimp [R, S]; ring
    have h1 : MemLp (fun ω ↦ latentPredictors Z Δ ω ⬝ᵥ Function.update γ' i 0) 2 μ :=
      memLp_finsetSum Finset.univ fun j _ ↦ (hXL2 j).mul_const _
    have h2 : MemLp (fun ω ↦ latentPredictors Z Δ ω ⬝ᵥ β) 2 μ :=
      memLp_finsetSum Finset.univ fun j _ ↦ (hXL2 j).mul_const _
    have hresp : MemLp (latentResponse Z Δ β ε) 2 μ := by rw [latentResponse_def]; exact h2.add hεL2
    have hRL2 : MemLp R 2 μ := h1.sub hresp
    have hRMean : ∫ ω, R ω ∂μ = 0 := by
      have hptR : ∀ ω, R ω = (∑ j : κ, latentPredictors Z Δ ω j *
          (Function.update γ' i 0 j - β j)) - ε ω := fun ω ↦ by
        simp only [R, latentResponse_apply, dotProduct, mul_sub, Finset.sum_sub_distrib]; ring
      simp_rw [hptR]
      have hsumL2 : MemLp (fun ω ↦ ∑ j : κ, latentPredictors Z Δ ω j *
          (Function.update γ' i 0 j - β j)) 2 μ :=
        memLp_finsetSum Finset.univ fun j _ ↦ (hXL2 j).mul_const _
      rw [integral_sub (hsumL2.integrable one_le_two) (hεL2.integrable one_le_two),
        integral_finsetSum Finset.univ fun j _ ↦ ((hXL2 j).mul_const _).integrable one_le_two,
        hεMean, sub_zero]
      exact Finset.sum_eq_zero fun j _ ↦ by rw [integral_mul_const, hXMean j, zero_mul]
    have hSL2 : MemLp S 2 μ := hxL2.const_mul (γ' i)
    have hSMean : ∫ ω, S ω ∂μ = 0 := by dsimp [S]; rw [integral_const_mul, hxMean, mul_zero]
    have hRSMean : ∫ ω, (R + S) ω ∂μ = 0 := by
      change ∫ ω, (R ω + S ω) ∂μ = 0
      rw [integral_add (hRL2.integrable one_le_two) (hSL2.integrable one_le_two), hRMean, hSMean,
        add_zero]
    have hRSIndep : R ⟂ᵢ[μ] S := by
      let φR : ((κ → ℝ) × ℝ) → ℝ := fun p ↦
        (p.1 ᵥ* collinearityMatrix κ Δ) ⬝ᵥ Function.update γ' i 0 -
          ((p.1 ᵥ* collinearityMatrix κ Δ) ⬝ᵥ β + p.2)
      have hmA : Measurable fun p : (κ → ℝ) × ℝ ↦ p.1 ᵥ* collinearityMatrix κ Δ :=
        (measurable_vecMul_collinearity Δ).comp measurable_fst
      have hφR : Measurable φR :=
        (Finset.measurable_sum Finset.univ fun j _ ↦
          ((measurable_pi_apply j).comp hmA).mul measurable_const).sub
          ((Finset.measurable_sum Finset.univ fun j _ ↦
            ((measurable_pi_apply j).comp hmA).mul measurable_const).add measurable_snd)
      have hR_eq : R = φR ∘ fun ω ↦ (Z ω, ε ω) := by ext ω; rfl
      rw [hR_eq]; exact hxIndep.comp hφR (measurable_const.mul measurable_id)
    rw [popMseLoss_def]
    simp_rw [hpt]
    rw [← variance_of_integral_eq_zero (hRL2.add hSL2).aemeasurable hRSMean,
      variance_add hRL2 hSL2, hRSIndep.covariance_eq_zero hRL2 hSL2,
      variance_of_integral_eq_zero hRL2.aemeasurable hRMean]
    change popMseLoss (fun x ↦ x ⬝ᵥ Function.update γ' i 0) (latentPredictors Z Δ)
        (latentResponse Z Δ β ε) μ + 2 * 0 + variance (fun ω ↦ γ' i * xTilde ω) μ = _
    rw [variance_const_mul, mul_zero, add_zero]
  have hγ₀_upd : Function.update γ₀ i 0 = γ₀ :=
    Function.update_eq_self_iff.mpr (retrainedCoeffs_self β i _).symm
  have hγ₀_zero : γ₀ i = 0 := retrainedCoeffs_self β i _
  have h0 := (isMinOn_popMseLoss_dropFeature_iff hΔ hεL2 hεMean hIndep β i γ₀).mpr rfl
  rw [isMinOn_iff] at h0 ⊢
  refine ⟨fun hmin ↦ ?_, fun hγ_eq ↦ ?_⟩
  · have hle := hmin γ₀ (Set.mem_univ γ₀)
    rw [hsplit γ, hsplit γ₀, hγ₀_upd, hγ₀_zero, zero_pow two_ne_zero, zero_mul, add_zero] at hle
    have hdrop_le := h0.2 (Function.update γ i 0) (by simp)
    have hsq_nonneg : 0 ≤ γ i ^ 2 * variance xTilde μ := mul_nonneg (sq_nonneg _) hxVar.le
    have hγi_zero : γ i = 0 :=
      sq_eq_zero_iff.mp ((mul_eq_zero.mp (by linarith)).resolve_right hxVar.ne')
    rw [Function.update_eq_self_iff.mpr hγi_zero.symm] at hle
    refine (isMinOn_popMseLoss_dropFeature_iff hΔ hεL2 hεMean hIndep β i γ).mp ⟨hγi_zero, ?_⟩
    rw [isMinOn_iff]; intro γ' hγ'
    have h1 := h0.2 γ' hγ'
    linarith
  · subst hγ_eq; intro γ' _
    rw [hsplit γ₀, hsplit γ', hγ₀_upd, hγ₀_zero, zero_pow two_ne_zero, zero_mul, add_zero]
    have h1 := h0.2 (Function.update γ' i 0) (by simp)
    have h2 : 0 ≤ γ' i ^ 2 * variance xTilde μ := mul_nonneg (sq_nonneg _) hxVar.le
    linarith

/-- Sample-OLS optimality of `retrainedCoeffs β i (absorptionCoeff (Fintype.card κ) Δ)` on any
design matrix `X` satisfying `gramMatrix X = (n - 1) • (A * Aᵀ)` ($n > 1$, $\Delta \in [0, 1)$)
when fitting `X *ᵥ β` under $\gamma_i = 0$. -/
theorem isMinOn_olsObjective_dropFeature_iff {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] {X : Matrix ι κ ℝ} {Δ : ℝ} (hn : 1 < Fintype.card ι)
    (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1)
    (hX : gramMatrix X =
      ((Fintype.card ι : ℝ) - 1) • (collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ))
    (β : κ → ℝ) (i : κ) (γ : κ → ℝ) :
    (γ i = 0 ∧ IsMinOn (olsObjective X (X *ᵥ β)) {γ' : κ → ℝ | γ' i = 0} γ) ↔
      γ = retrainedCoeffs β i (absorptionCoeff (Fintype.card κ) Δ) := by
  have : Nonempty κ := ⟨i⟩
  have hd := (absorptionDenom_pos_of_mem_Ico (Fintype.card_pos (α := κ)) hΔ).ne'
  have hn1 : 0 < (Fintype.card ι : ℝ) - 1 := by
    have : (1 : ℝ) < Fintype.card ι := by exact_mod_cast hn
    linarith
  set γ₀ := retrainedCoeffs β i (absorptionCoeff (Fintype.card κ) Δ)
  have hols_eq : ∀ γ' : κ → ℝ, olsObjective X (X *ᵥ β) γ' =
      ((Fintype.card ι : ℝ) - 1) *
        ((γ' - β) ⬝ᵥ ((collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ) *ᵥ (γ' - β))) := by
    intro γ'
    have hsq : olsObjective X (X *ᵥ β) γ' = ∑ k : ι, (X *ᵥ (γ' - β)) k ^ 2 := by
      rw [olsObjective_def]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [Matrix.mulVec_sub, Pi.sub_apply]; ring
    rw [hsq, ← dotProduct_gramMatrix_mulVec, hX, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rw [isMinOn_iff]
  refine ⟨fun ⟨hγ0, hmin⟩ ↦ ?_, fun hγ_eq ↦ ?_⟩
  · have hle := hmin γ₀ (retrainedCoeffs_self β i _)
    rw [hols_eq γ, hols_eq γ₀, dropFeature_quadForm_decomposition β i hd hγ0, mul_add] at hle
    have hnonneg : 0 ≤ (γ - γ₀) ⬝ᵥ
        ((collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ) *ᵥ (γ - γ₀)) := by
      rw [quadForm_collinearity_eq_sum_sq Δ (γ - γ₀)]
      exact Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    have hq0 : (γ - γ₀) ⬝ᵥ
        ((collinearityMatrix κ Δ * (collinearityMatrix κ Δ)ᵀ) *ᵥ (γ - γ₀)) = 0 := by nlinarith
    exact sub_eq_zero.mp ((quadForm_collinearity_eq_zero_iff hΔ (γ - γ₀)).mp hq0)
  · subst hγ_eq
    refine ⟨retrainedCoeffs_self β i _, fun γ' hγ' ↦ ?_⟩
    rw [hols_eq γ₀, hols_eq γ', dropFeature_quadForm_decomposition β i hd hγ', mul_add,
      quadForm_collinearity_eq_sum_sq Δ (γ' - γ₀)]
    exact le_add_of_nonneg_right (mul_nonneg hn1.le (Finset.sum_nonneg fun j _ ↦ sq_nonneg _))

end AbsorptionFormulaAndOptimality

/-! ### 4. Simplified LOCO Importance, Approximation Bounds, and Degrees-of-Freedom Adjustment -/

section SimplifiedLocoAndDofBias

/-- Intermediate quadratic-factor identity
$1 + (p - 1) c^2 = 1 + c - \frac{(1 - \Delta)^2 c}{d}$ whenever
$d = \mathrm{absorptionDenom}\,p\,\Delta \ne 0$. -/
theorem one_add_mul_sq_absorptionCoeff {p : ℕ} {Δ : ℝ} (hd : absorptionDenom p Δ ≠ 0) :
    1 + ((p : ℝ) - 1) * absorptionCoeff p Δ ^ 2 =
      1 + absorptionCoeff p Δ - (1 - Δ) ^ 2 * absorptionCoeff p Δ / absorptionDenom p Δ := by
  calc
    1 + ((p : ℝ) - 1) * absorptionCoeff p Δ ^ 2
      = 1 + absorptionCoeff p Δ +
          (((p : ℝ) - 1) * absorptionCoeff p Δ - 1) * absorptionCoeff p Δ := by ring
    _ = 1 + absorptionCoeff p Δ + (-(1 - Δ) ^ 2 / absorptionDenom p Δ) * absorptionCoeff p Δ := by
        rw [sub_one_mul_absorptionCoeff hd]
    _ = 1 + absorptionCoeff p Δ - (1 - Δ) ^ 2 * absorptionCoeff p Δ / absorptionDenom p Δ := by
        ring

/-- Core cancellation identity simplifying the LOCO radicand to $(1 - \Delta)^2 (1 + c)$ at
$c = \mathrm{absorptionCoeff}\,p\,\Delta$ whenever `absorptionDenom p Δ ≠ 0`. -/
theorem loco_radicand_eq_mul_one_add {p : ℕ} {Δ : ℝ} (hd : absorptionDenom p Δ ≠ 0) :
    (1 - Δ) ^ 2 * (1 + ((p : ℝ) - 1) * absorptionCoeff p Δ ^ 2) +
        (2 * Δ + ((p : ℝ) - 2) * Δ ^ 2) * (((p : ℝ) - 1) * absorptionCoeff p Δ - 1) ^ 2 =
      (1 - Δ) ^ 2 * (1 + absorptionCoeff p Δ) := by
  rw [one_add_mul_sq_absorptionCoeff hd, sub_one_mul_absorptionCoeff hd]
  have hc_mul : (2 * Δ + ((p : ℝ) - 2) * Δ ^ 2) * (-(1 - Δ) ^ 2 / absorptionDenom p Δ) ^ 2 =
      (1 - Δ) ^ 4 * absorptionCoeff p Δ / absorptionDenom p Δ := by
    rw [absorptionCoeff_def]; field_simp [hd]
  rw [hc_mul]; ring

section PopSimplified

variable {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ]
  [DecidableEq κ] {Z : Ω → (κ → ℝ)} [IsStandardLatentVector Z μ]

/-- Simplified population LOCO importance $|\beta_i| (1 - \Delta) \sqrt{1 + c}$ under
$c = \mathrm{absorptionCoeff}\,|\kappa|\,\Delta$ for $\Delta \in [0, 1)$. -/
theorem popLocoImportance_eq_simplified_one_add {βHat β : κ → ℝ} {ε : Ω → ℝ} {Δ c : ℝ} (i : κ)
    (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1) (hc : c = absorptionCoeff (Fintype.card κ) Δ)
    (hβ : βHat = β) (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0) (hIndep : Z ⟂ᵢ[μ] ε) :
    popLocoImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) (fun x : κ → ℝ ↦ x ⬝ᵥ retrainedCoeffs βHat i c)
        (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ = |β i| * (1 - Δ) * √(1 + c) := by
  have : Nonempty κ := ⟨i⟩
  have hd := (absorptionDenom_pos_of_mem_Ico (Fintype.card_pos (α := κ)) hΔ).ne'
  subst hc
  rw [popLocoImportance_eq_exact Δ _ i hβ hεL2 hεMean hIndep, loco_radicand_eq_mul_one_add hd,
    Real.sqrt_mul (sq_nonneg (1 - Δ)), Real.sqrt_sq (sub_pos.mpr hΔ.2).le, mul_assoc]

/-- Simplified population LOCO importance in explicit polynomial-ratio form under
$c = \mathrm{absorptionCoeff}\,|\kappa|\,\Delta$ for $\Delta \in [0, 1)$. -/
theorem popLocoImportance_eq_simplified_ratio {βHat β : κ → ℝ} {ε : Ω → ℝ} {Δ c : ℝ} (i : κ)
    (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1) (hc : c = absorptionCoeff (Fintype.card κ) Δ)
    (hβ : βHat = β) (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0) (hIndep : Z ⟂ᵢ[μ] ε) :
    popLocoImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) (fun x : κ → ℝ ↦ x ⬝ᵥ retrainedCoeffs βHat i c)
        (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ =
      |β i| * (1 - Δ) * √((1 + ((Fintype.card κ : ℝ) - 1) * Δ) ^ 2 /
        ((1 + ((Fintype.card κ : ℝ) - 2) * Δ) ^ 2 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2)) := by
  have : Nonempty κ := ⟨i⟩
  have hd := (absorptionDenom_pos_of_mem_Ico (Fintype.card_pos (α := κ)) hΔ).ne'
  rw [popLocoImportance_eq_simplified_one_add i hΔ hc hβ hεL2 hεMean hIndep, hc,
    one_add_absorptionCoeff hd]

/-- Nonnegative-slope form ($0 \le \beta_i$) of simplified population LOCO importance in terms of
$\sqrt{1 + c}$. -/
theorem popLocoImportance_eq_simplified_one_add_of_nonneg {βHat β : κ → ℝ} {ε : Ω → ℝ} {Δ c : ℝ}
    (i : κ) (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1) (hc : c = absorptionCoeff (Fintype.card κ) Δ)
    (hβ : βHat = β) (hβi : 0 ≤ β i) (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hIndep : Z ⟂ᵢ[μ] ε) :
    popLocoImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) (fun x : κ → ℝ ↦ x ⬝ᵥ retrainedCoeffs βHat i c)
        (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ = β i * (1 - Δ) * √(1 + c) := by
  rw [popLocoImportance_eq_simplified_one_add i hΔ hc hβ hεL2 hεMean hIndep, abs_of_nonneg hβi]

/-- Nonnegative-slope form ($0 \le \beta_i$) of simplified population LOCO importance in explicit
polynomial-ratio form. -/
theorem popLocoImportance_eq_simplified_ratio_of_nonneg {βHat β : κ → ℝ} {ε : Ω → ℝ} {Δ c : ℝ}
    (i : κ) (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1) (hc : c = absorptionCoeff (Fintype.card κ) Δ)
    (hβ : βHat = β) (hβi : 0 ≤ β i) (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0)
    (hIndep : Z ⟂ᵢ[μ] ε) :
    popLocoImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) (fun x : κ → ℝ ↦ x ⬝ᵥ retrainedCoeffs βHat i c)
        (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ =
      β i * (1 - Δ) * √((1 + ((Fintype.card κ : ℝ) - 1) * Δ) ^ 2 /
        ((1 + ((Fintype.card κ : ℝ) - 2) * Δ) ^ 2 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2)) := by
  rw [popLocoImportance_eq_simplified_ratio i hΔ hc hβ hεL2 hεMean hIndep, abs_of_nonneg hβi]

/-- End-to-end population-OLS closed form under feature removal: if $\hat{\gamma} \in
\mathbb{R}^\kappa$ with $\hat{\gamma}_i = 0$ minimizes population MSE on `{γ' | γ' i = 0}` (without
assuming uniform absorption or postulating $c$), then population LOCO importance equals
$|\beta_i| (1 - \Delta) \sqrt{1 + \mathrm{absorptionCoeff}\,|\kappa|\,\Delta}$. -/
theorem popLocoImportance_of_isMinOn_dropFeature {βHat β γHat : κ → ℝ} {ε : Ω → ℝ} {Δ : ℝ}
    (i : κ) (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1) (hβ : βHat = β) (hεL2 : MemLp ε 2 μ)
    (hεMean : ∫ ω, ε ω ∂μ = 0) (hIndep : Z ⟂ᵢ[μ] ε) (hγ0 : γHat i = 0)
    (hMin : IsMinOn (fun γ' : κ → ℝ ↦
        popMseLoss (fun x : κ → ℝ ↦ x ⬝ᵥ γ') (latentPredictors Z Δ)
          (latentResponse Z Δ β ε) μ) {γ' : κ → ℝ | γ' i = 0} γHat) :
    popLocoImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) (fun x : κ → ℝ ↦ x ⬝ᵥ γHat)
        (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ =
      |β i| * (1 - Δ) * √(1 + absorptionCoeff (Fintype.card κ) Δ) := by
  have hγ : γHat = retrainedCoeffs β i (absorptionCoeff (Fintype.card κ) Δ) :=
    (isMinOn_popMseLoss_dropFeature_iff hΔ hεL2 hεMean hIndep β i γHat).mp ⟨hγ0, hMin⟩
  subst hβ; rw [hγ]
  exact popLocoImportance_eq_simplified_one_add i hΔ rfl rfl hεL2 hεMean hIndep

/-- End-to-end population-OLS closed form under training-feature permutation: if $\hat{\gamma} \in
\mathbb{R}^\kappa$ is an unconstrained minimizer on `Set.univ` of population MSE when feature $i$
is replaced by an independent zero-mean `L²` variable $\tilde{X}_i$ with
$\mathrm{Var}(\tilde{X}_i) > 0$ (without assuming uniform absorption or postulating $c$), then
population LOCO importance equals
$|\beta_i| (1 - \Delta) \sqrt{1 + \mathrm{absorptionCoeff}\,|\kappa|\,\Delta}$. -/
theorem popLocoImportance_of_isMinOn_permutedFeature {βHat β γHat : κ → ℝ} {ε xTilde : Ω → ℝ}
    {Δ : ℝ} (i : κ) (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1) (hβ : βHat = β) (hεL2 : MemLp ε 2 μ)
    (hεMean : ∫ ω, ε ω ∂μ = 0) (hIndep : Z ⟂ᵢ[μ] ε) (hxL2 : MemLp xTilde 2 μ)
    (hxMean : ∫ ω, xTilde ω ∂μ = 0) (hxVar : 0 < variance xTilde μ)
    (hxIndep : (fun ω ↦ (Z ω, ε ω)) ⟂ᵢ[μ] xTilde)
    (hMin : IsMinOn (fun γ' : κ → ℝ ↦
        popMseLoss (fun x : κ → ℝ ↦ x ⬝ᵥ γ')
          (fun ω ↦ Function.update (latentPredictors Z Δ ω) i (xTilde ω))
          (latentResponse Z Δ β ε) μ) Set.univ γHat) :
    popLocoImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat) (fun x : κ → ℝ ↦ x ⬝ᵥ γHat)
        (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ =
      |β i| * (1 - Δ) * √(1 + absorptionCoeff (Fintype.card κ) Δ) := by
  have hγ : γHat = retrainedCoeffs β i (absorptionCoeff (Fintype.card κ) Δ) :=
    (isMinOn_popMseLoss_permutedFeature_iff hΔ hεL2 hεMean hIndep hxL2 hxMean hxVar hxIndep
      β i γHat).mp hMin
  subst hβ; rw [hγ]
  exact popLocoImportance_eq_simplified_one_add i hΔ rfl rfl hεL2 hεMean hIndep

/-- Strict two-sided sandwich bounds quantifying the linear-collinearity approximation
$\mathrm{LOCO}_i \approx |\beta_i| (1 - \Delta)$ for $p \ge 2$, $\Delta \in (0, 1)$, and
$\beta_i \ne 0$:
$|\beta_i| (1 - \Delta) < \mathrm{LOCO}_i < \frac{p}{p - 1} |\beta_i| (1 - \Delta)$. -/
theorem popLocoImportance_approx_bounds {βHat β : κ → ℝ} {ε : Ω → ℝ} {Δ c : ℝ} (i : κ)
    (hp : 2 ≤ Fintype.card κ) (hΔ : Δ ∈ Set.Ioo (0 : ℝ) 1)
    (hc : c = absorptionCoeff (Fintype.card κ) Δ) (hβ : βHat = β) (hβi : β i ≠ 0)
    (hεL2 : MemLp ε 2 μ) (hεMean : ∫ ω, ε ω ∂μ = 0) (hIndep : Z ⟂ᵢ[μ] ε) :
    |β i| * (1 - Δ) <
        popLocoImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat)
          (fun x : κ → ℝ ↦ x ⬝ᵥ retrainedCoeffs βHat i c)
          (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ ∧
      popLocoImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat)
          (fun x : κ → ℝ ↦ x ⬝ᵥ retrainedCoeffs βHat i c)
          (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ <
        ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1)) * (|β i| * (1 - Δ)) := by
  rw [popLocoImportance_eq_simplified_one_add i ⟨hΔ.1.le, hΔ.2⟩ hc hβ hεL2 hεMean hIndep, hc]
  obtain ⟨hleft, hright⟩ := sqrt_one_add_absorptionCoeff_bounds hp hΔ
  have hpos : 0 < |β i| * (1 - Δ) := mul_pos (abs_pos.mpr hβi) (sub_pos.mpr hΔ.2)
  refine ⟨?_, ?_⟩
  · simpa only [mul_one] using mul_lt_mul_of_pos_left hleft hpos
  · rw [mul_comm (((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1)))]
    exact mul_lt_mul_of_pos_left hright hpos

/-- Non-strict two-sided sandwich bounds for population LOCO importance valid for all
$\Delta \in [0, 1)$, $p \ge 2$, and arbitrary $\beta_i \in \mathbb{R}$:
$|\beta_i| (1 - \Delta) \le \mathrm{LOCO}_i \le \frac{p}{p - 1} |\beta_i| (1 - \Delta)$. -/
theorem popLocoImportance_approx_le {βHat β : κ → ℝ} {ε : Ω → ℝ} {Δ c : ℝ} (i : κ)
    (hp : 2 ≤ Fintype.card κ) (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1)
    (hc : c = absorptionCoeff (Fintype.card κ) Δ) (hβ : βHat = β) (hεL2 : MemLp ε 2 μ)
    (hεMean : ∫ ω, ε ω ∂μ = 0) (hIndep : Z ⟂ᵢ[μ] ε) :
    |β i| * (1 - Δ) ≤
        popLocoImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat)
          (fun x : κ → ℝ ↦ x ⬝ᵥ retrainedCoeffs βHat i c)
          (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ ∧
      popLocoImportance (fun x : κ → ℝ ↦ x ⬝ᵥ βHat)
          (fun x : κ → ℝ ↦ x ⬝ᵥ retrainedCoeffs βHat i c)
          (latentPredictors Z Δ) (latentResponse Z Δ β ε) μ ≤
        ((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1)) * (|β i| * (1 - Δ)) := by
  rw [popLocoImportance_eq_simplified_one_add i hΔ hc hβ hεL2 hεMean hIndep, hc]
  obtain ⟨hleft, hright⟩ := sqrt_one_add_absorptionCoeff_le hp hΔ
  have hnonneg : 0 ≤ |β i| * (1 - Δ) := mul_nonneg (abs_nonneg _) (sub_nonneg.mpr hΔ.2.le)
  refine ⟨?_, ?_⟩
  · simpa only [mul_one] using mul_le_mul_of_nonneg_left hleft hnonneg
  · rw [mul_comm (((Fintype.card κ : ℝ) / ((Fintype.card κ : ℝ) - 1)))]
    exact mul_le_mul_of_nonneg_left hright hnonneg

end PopSimplified

section SampleSimplified

variable {Ω κ : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype κ]
  [DecidableEq κ] {n : ℕ} {Z : Ω → Matrix (Fin n) κ ℝ} [IsStandardLatentSample Z μ]

/-- Simplified sample-matrix LOCO importance $|\beta_i| (1 - \Delta) \sqrt{1 + c}$ under
$c = \mathrm{absorptionCoeff}\,|\kappa|\,\Delta$ for $\Delta \in [0, 1)$. -/
theorem sampleLocoImportance_eq_simplified_one_add (hn : 0 < n) {βHat β : κ → ℝ}
    {ε : Ω → (Fin n → ℝ)} {v Δ c : ℝ} (i : κ) (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1)
    (hc : c = absorptionCoeff (Fintype.card κ) Δ) (hβ : βHat = β) (hIndep : Z ⟂ᵢ[μ] ε)
    (hεL2 : ∀ k : Fin n, MemLp (fun ω ↦ ε ω k) 2 μ)
    (hεMean : ∀ k : Fin n, ∫ ω, ε ω k ∂μ = 0)
    (hεVar : ∀ k : Fin n, variance (fun ω ↦ ε ω k) μ = v) :
    sampleLocoImportance (fun X : Matrix (Fin n) κ ℝ ↦ X *ᵥ βHat)
        (fun X : Matrix (Fin n) κ ℝ ↦ X *ᵥ retrainedCoeffs βHat i c)
        (latentSamplePredictors Z Δ) (latentSampleResponse Z Δ β ε) μ =
      |β i| * (1 - Δ) * √(1 + c) := by
  have : Nonempty κ := ⟨i⟩
  have hd := (absorptionDenom_pos_of_mem_Ico (Fintype.card_pos (α := κ)) hΔ).ne'
  subst hc
  rw [sampleLocoImportance_eq_exact hn Δ _ i hβ hIndep hεL2 hεMean hεVar,
    loco_radicand_eq_mul_one_add hd, Real.sqrt_mul (sq_nonneg (1 - Δ)),
    Real.sqrt_sq (sub_pos.mpr hΔ.2).le, mul_assoc]

/-- Simplified sample-matrix LOCO importance in explicit polynomial-ratio form under
$c = \mathrm{absorptionCoeff}\,|\kappa|\,\Delta$ for $\Delta \in [0, 1)$. -/
theorem sampleLocoImportance_eq_simplified_ratio (hn : 0 < n) {βHat β : κ → ℝ}
    {ε : Ω → (Fin n → ℝ)} {v Δ c : ℝ} (i : κ) (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1)
    (hc : c = absorptionCoeff (Fintype.card κ) Δ) (hβ : βHat = β) (hIndep : Z ⟂ᵢ[μ] ε)
    (hεL2 : ∀ k : Fin n, MemLp (fun ω ↦ ε ω k) 2 μ)
    (hεMean : ∀ k : Fin n, ∫ ω, ε ω k ∂μ = 0)
    (hεVar : ∀ k : Fin n, variance (fun ω ↦ ε ω k) μ = v) :
    sampleLocoImportance (fun X : Matrix (Fin n) κ ℝ ↦ X *ᵥ βHat)
        (fun X : Matrix (Fin n) κ ℝ ↦ X *ᵥ retrainedCoeffs βHat i c)
        (latentSamplePredictors Z Δ) (latentSampleResponse Z Δ β ε) μ =
      |β i| * (1 - Δ) * √((1 + ((Fintype.card κ : ℝ) - 1) * Δ) ^ 2 /
        ((1 + ((Fintype.card κ : ℝ) - 2) * Δ) ^ 2 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2)) := by
  have : Nonempty κ := ⟨i⟩
  have hd := (absorptionDenom_pos_of_mem_Ico (Fintype.card_pos (α := κ)) hΔ).ne'
  rw [sampleLocoImportance_eq_simplified_one_add hn i hΔ hc hβ hIndep hεL2 hεMean hεVar, hc,
    one_add_absorptionCoeff hd]

/-- Nonnegative-slope form ($0 \le \beta_i$) of simplified sample-matrix LOCO importance in terms
of $\sqrt{1 + c}$. -/
theorem sampleLocoImportance_eq_simplified_one_add_of_nonneg (hn : 0 < n) {βHat β : κ → ℝ}
    {ε : Ω → (Fin n → ℝ)} {v Δ c : ℝ} (i : κ) (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1)
    (hc : c = absorptionCoeff (Fintype.card κ) Δ) (hβ : βHat = β) (hβi : 0 ≤ β i)
    (hIndep : Z ⟂ᵢ[μ] ε) (hεL2 : ∀ k : Fin n, MemLp (fun ω ↦ ε ω k) 2 μ)
    (hεMean : ∀ k : Fin n, ∫ ω, ε ω k ∂μ = 0)
    (hεVar : ∀ k : Fin n, variance (fun ω ↦ ε ω k) μ = v) :
    sampleLocoImportance (fun X : Matrix (Fin n) κ ℝ ↦ X *ᵥ βHat)
        (fun X : Matrix (Fin n) κ ℝ ↦ X *ᵥ retrainedCoeffs βHat i c)
        (latentSamplePredictors Z Δ) (latentSampleResponse Z Δ β ε) μ =
      β i * (1 - Δ) * √(1 + c) := by
  rw [sampleLocoImportance_eq_simplified_one_add hn i hΔ hc hβ hIndep hεL2 hεMean hεVar,
    abs_of_nonneg hβi]

/-- Nonnegative-slope form ($0 \le \beta_i$) of simplified sample-matrix LOCO importance in
explicit polynomial-ratio form. -/
theorem sampleLocoImportance_eq_simplified_ratio_of_nonneg (hn : 0 < n) {βHat β : κ → ℝ}
    {ε : Ω → (Fin n → ℝ)} {v Δ c : ℝ} (i : κ) (hΔ : Δ ∈ Set.Ico (0 : ℝ) 1)
    (hc : c = absorptionCoeff (Fintype.card κ) Δ) (hβ : βHat = β) (hβi : 0 ≤ β i)
    (hIndep : Z ⟂ᵢ[μ] ε) (hεL2 : ∀ k : Fin n, MemLp (fun ω ↦ ε ω k) 2 μ)
    (hεMean : ∀ k : Fin n, ∫ ω, ε ω k ∂μ = 0)
    (hεVar : ∀ k : Fin n, variance (fun ω ↦ ε ω k) μ = v) :
    sampleLocoImportance (fun X : Matrix (Fin n) κ ℝ ↦ X *ᵥ βHat)
        (fun X : Matrix (Fin n) κ ℝ ↦ X *ᵥ retrainedCoeffs βHat i c)
        (latentSamplePredictors Z Δ) (latentSampleResponse Z Δ β ε) μ =
      β i * (1 - Δ) * √((1 + ((Fintype.card κ : ℝ) - 1) * Δ) ^ 2 /
        ((1 + ((Fintype.card κ : ℝ) - 2) * Δ) ^ 2 + ((Fintype.card κ : ℝ) - 1) * Δ ^ 2)) := by
  rw [sampleLocoImportance_eq_simplified_ratio hn i hΔ hc hβ hIndep hεL2 hεMean hεVar,
    abs_of_nonneg hβi]

end SampleSimplified

/-- Finite-sample degrees-of-freedom adjusted theoretical LOCO importance
$|\beta_i| (1 - \Delta) \sqrt{1 + c} \sqrt{n / (n - p)}$. -/
noncomputable def dofAdjustedLoco (β_i Δ c : ℝ) (n p : ℕ) : ℝ :=
  |β_i| * (1 - Δ) * √(1 + c) * √((n : ℝ) / ((n : ℝ) - (p : ℝ)))

lemma dofAdjustedLoco_def (β_i Δ c : ℝ) (n p : ℕ) :
    dofAdjustedLoco β_i Δ c n p =
      |β_i| * (1 - Δ) * √(1 + c) * √((n : ℝ) / ((n : ℝ) - (p : ℝ))) := rfl

@[simp, grind =]
lemma dofAdjustedLoco_apply (β_i Δ c : ℝ) (n p : ℕ) :
    dofAdjustedLoco β_i Δ c n p =
      |β_i| * (1 - Δ) * √(1 + c) * √((n : ℝ) / ((n : ℝ) - (p : ℝ))) := rfl

/-- Nonnegative-slope form ($0 \le \beta_i$) of `dofAdjustedLoco`. -/
lemma dofAdjustedLoco_of_nonneg {β_i : ℝ} (hβ : 0 ≤ β_i) (Δ c : ℝ) (n p : ℕ) :
    dofAdjustedLoco β_i Δ c n p =
      β_i * (1 - Δ) * √(1 + c) * √((n : ℝ) / ((n : ℝ) - (p : ℝ))) := by
  rw [dofAdjustedLoco_def, abs_of_nonneg hβ]

/-- Nonnegativity of `dofAdjustedLoco` whenever $\Delta \le 1$. -/
lemma dofAdjustedLoco_nonneg (β_i : ℝ) {Δ : ℝ} (hΔ : Δ ≤ 1) (c : ℝ) (n p : ℕ) :
    0 ≤ dofAdjustedLoco β_i Δ c n p := by
  rw [dofAdjustedLoco_def]; have h1Δ : 0 ≤ 1 - Δ := sub_nonneg.mpr hΔ; positivity

/-- For $0 < p < n$, $1 < \sqrt{n / (n - p)}$, capturing finite-sample upward inflation of
empirical LOCO. -/
theorem one_lt_sqrt_dofFactor {n p : ℕ} (hp : 0 < p) (hpn : p < n) :
    1 < √((n : ℝ) / ((n : ℝ) - (p : ℝ))) := by
  have hp_pos : (0 : ℝ) < p := by positivity
  have hnp_pos : (0 : ℝ) < (n : ℝ) - (p : ℝ) := by
    have : (p : ℝ) < n := by exact_mod_cast hpn
    linarith
  have h := Real.sqrt_lt_sqrt zero_le_one ((one_lt_div hnp_pos).mpr (by linarith))
  rwa [Real.sqrt_one] at h

/-- Strict finite-sample upward adjustment: for $\beta_i \ne 0$, $\Delta < 1$, $-1 < c$, and
$0 < p < n$, the unadjusted asymptotic LOCO value is strictly smaller than `dofAdjustedLoco`. -/
theorem lt_dofAdjustedLoco {β_i Δ c : ℝ} {n p : ℕ} (hβ : β_i ≠ 0) (hΔ : Δ < 1) (hc : -1 < c)
    (hp : 0 < p) (hpn : p < n) :
    |β_i| * (1 - Δ) * √(1 + c) < dofAdjustedLoco β_i Δ c n p := by
  rw [dofAdjustedLoco_def]
  have hbase_pos : 0 < |β_i| * (1 - Δ) * √(1 + c) :=
    mul_pos (mul_pos (abs_pos.mpr hβ) (sub_pos.mpr hΔ)) (Real.sqrt_pos.mpr (by linarith))
  simpa only [mul_one] using mul_lt_mul_of_pos_left (one_lt_sqrt_dofFactor hp hpn) hbase_pos

/-- Asymptotic consistency of `dofAdjustedLoco` as $n \to \infty$ for fixed $p$. -/
theorem tendsto_dofAdjustedLoco_atTop (β_i Δ c : ℝ) (p : ℕ) :
    Tendsto (fun n : ℕ ↦ dofAdjustedLoco β_i Δ c n p) atTop
      (𝓝 (|β_i| * (1 - Δ) * √(1 + c))) := by
  have h_inv : Tendsto (fun n : ℕ ↦ (p : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h_sub : Tendsto (fun n : ℕ ↦ (1 : ℝ) - (p : ℝ) / (n : ℝ)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub h_inv; rwa [sub_zero] at h
  have h_rat_aux : Tendsto (fun n : ℕ ↦ ((1 : ℝ) - (p : ℝ) / (n : ℝ))⁻¹) atTop (𝓝 1) := by
    have h := h_sub.inv₀ one_ne_zero; rwa [inv_one] at h
  have h_ev : (fun n : ℕ ↦ ((1 : ℝ) - (p : ℝ) / (n : ℝ))⁻¹) =ᶠ[atTop]
      fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) - (p : ℝ)) := by
    filter_upwards [eventually_ge_atTop (p + 1)] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hnp : (n : ℝ) - (p : ℝ) ≠ 0 := by
      have : (p : ℝ) < n := by exact_mod_cast (by omega : p < n)
      linarith
    rw [← one_div]; field_simp [hn0, hnp]
  have h_sqrt : Tendsto (fun n : ℕ ↦ √((n : ℝ) / ((n : ℝ) - (p : ℝ)))) atTop (𝓝 1) := by
    have h1 := (Real.continuous_sqrt.tendsto 1).comp (h_rat_aux.congr' h_ev)
    rwa [Real.sqrt_one] at h1
  have h_prod := h_sqrt.const_mul (|β_i| * (1 - Δ) * √(1 + c))
  rw [mul_one] at h_prod; exact h_prod

end SimplifiedLocoAndDofBias

end Papers.arxiv_2510_00557
