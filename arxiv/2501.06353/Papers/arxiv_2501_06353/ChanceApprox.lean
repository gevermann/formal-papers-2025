module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Ovalle, Stefan Mazzadi, Carl D.
   Laird, Ignacio E. Grossmann, Joshua L. Pulsipher, "Event Constrained Programming",
   arXiv:2501.06353, https://arxiv.org/abs/2501.06353v1, DOI:
   https://doi.org/10.1016/j.compchemeng.2025.109145. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_06353.EventFeasibility
public import PaperLib.Probability.Decision.RiskMeasure
public import PaperLib.Probability.Cdf.QuantileConvergence
public import PaperLib.Analysis.Convex.PerspectiveRecession
public import TauCeti.Analysis.Matrix.Sqrt
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Cdf
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Chance Constraint Reformulations, Convex Conservative Bounds, and Joint Conversions

Formalization of classical and conservative chance-constraint reformulations from Ovalle,
Mazzadi, Laird, Grossmann, and Pulsipher, *Event Constrained Programming* (`arXiv:2501.06353v1`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations and source correspondence

Anchored to `main.tex` (`arXiv:2501.06353v1`):
- `\label{sec:chance_constrs}`,
  `\label{eq:SAA_binary_chance_constr}`: `isMeasureEventFeasible_one_iff_ae`,
  `isMeasureEventFeasible_logicAll_one_iff_ae`,
  `isMeasureEventFeasible_logicAll_iff_indicator_integral`, `IsBinaryBigMChanceFeasible`,
  `exists_isBinaryBigMChanceFeasible_iff`, `IsSAABinaryBigMChanceFeasible`,
  `exists_isSAABinaryBigMChanceFeasible_iff`.
- `\label{sec:individual_chance}`, `\label{eq:linear_cdf}`:
  `map_affine_linear_multivariateGaussian`, `norm_toEuclideanLin_sqrt_eq_sqrt`,
  `norm_toEuclideanLin_transpose_sqrt_eq_sqrt`, `multivariateGaussian_real_linear_nonpos_eq_cdf`,
  `le_multivariateGaussian_real_linear_nonpos_iff`, `convex_gaussianLinearSOCSet`,
  `convex_gaussianLinearChanceSet`, `not_convex_gaussianLinearSOCSet_of_lt_one_half`.
- `\label{eq:conservative_indicator}`, `\label{eq:cvar_chance_constr}`:
  `IsConservativeGenerator`, `indicator_pos_le_generator`, `prob_pos_le_integral_generator`,
  `le_prob_nonpos_of_integral_generator_le`, `perspectiveGeneratorObj_eq_realPerspective`,
  `convexOn_perspectiveGenerator_pointwise`, `convexOn_perspectiveGenerator_integral`,
  `le_prob_nonpos_of_exists_perspective_le_zero`,
  `sInf_const_one_perspective_eq_zero_counterexample`, `cvarGenerator`, `bernsteinGenerator`,
  `chebyshevGenerator`, `cvarGenerator_perspective_integral_eq_rockafellarUryasevObj`,
  `sInf_cvarGenerator_le_zero_iff_rvExpectedShortfall_le_zero`,
  `le_prob_nonpos_of_rvExpectedShortfall_le_zero`, `cvarGenerator_mul_le_of_affine_le`,
  `IsConservativeGenerator.exists_nonneg_affine_le`,
  `exists_cvarGenerator_le_of_integral_generator_le`,
  `rvExpectedShortfall_le_zero_of_integral_generator_le`.
- `\label{sec:joint2individ}`,
  `\label{eq:max_joint_chance}`: `isMeasureEventFeasible_logicAll_of_bonferroni`,
  `printedBonferroniAlpha`, `repairedBonferroniAlpha`,
  `bonferroni_printed_formula_counterexample`, `repairedBonferroniAlpha_mem_Ioc`,
  `sum_one_sub_repairedBonferroniAlpha`,
  `isMeasureEventFeasible_logicAll_of_repairedBonferroniAlpha`,
  `isMeasureEventFeasible_logicAll_iff_sup'`.

## Formalization Notes

- In `arXiv:2501.06353v1`, Section 2.1.3 (`main.tex:251`),
  `\alpha_i = (1 - \alpha) / |\mathcal{I}|` conflates confidence `\alpha_i` with violation budget
  `1 - \alpha_i` (`bonferroni_printed_formula_counterexample`); repaired as
  `repairedBonferroniAlpha n α = 1 - (1 - α) / n`
  (`isMeasureEventFeasible_logicAll_of_repairedBonferroniAlpha`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal InnerProductSpace MatrixOrder NNReal

namespace Papers.arxiv_2501_06353

section AlmostSureAndBigM
variable {D : Type*} [MeasurableSpace D] {n : ℕ}

/-- Event feasibility at threshold `1` on a probability space equals almost-sure satisfaction. -/
theorem isMeasureEventFeasible_one_iff_ae (P : Measure D) [IsProbabilityMeasure P]
    (Ω : EventLogic n) {h : Fin n → D → ℝ} (hh : ∀ i, Measurable (h i)) :
    IsMeasureEventFeasible P Ω h 1 ↔ ∀ᵐ ξ ∂P, Ω (constraintBool h ξ) = true := by
  have hcompl : P.real (eventSatisfiedSet Ω h)ᶜ = 1 - P.real (eventSatisfiedSet Ω h) := by
    rw [measureReal_compl (measurableSet_eventSatisfiedSet Ω h hh), probReal_univ]
  have hle1 : 1 ≤ P.real (eventSatisfiedSet Ω h) ↔ P.real (eventSatisfiedSet Ω h)ᶜ = 0 :=
    ⟨fun H ↦ by linarith [@measureReal_nonneg _ _ P (eventSatisfiedSet Ω h)ᶜ],
      fun H ↦ by linarith⟩
  rw [isMeasureEventFeasible_iff, hle1, measureReal_eq_zero_iff (measure_ne_top P _),
    show (eventSatisfiedSet Ω h)ᶜ = {ξ | ¬ Ω (constraintBool h ξ) = true} by ext ξ; simp,
    ← ae_iff]
/-- Joint chance feasibility under `logicAll` at threshold `1` equals almost-sure
nonpositivity. -/
theorem isMeasureEventFeasible_logicAll_one_iff_ae (P : Measure D) [IsProbabilityMeasure P]
    {h : Fin n → D → ℝ} (hh : ∀ i, Measurable (h i)) :
    IsMeasureEventFeasible P logicAll h 1 ↔ ∀ᵐ ξ ∂P, ∀ i, h i ξ ≤ 0 :=
  (isMeasureEventFeasible_one_iff_ae P logicAll hh).trans
    (eventually_congr (Eventually.of_forall fun _ ↦ by simp))
/-- Indicator-expectation characterization of joint chance feasibility. -/
theorem isMeasureEventFeasible_logicAll_iff_indicator_integral (P : Measure D)
    {h : Fin n → D → ℝ} (hh : ∀ i, Measurable (h i)) (α : ℝ) :
    IsMeasureEventFeasible P logicAll h α ↔
      α ≤ ∫ ξ, {ξ | ∀ i, h i ξ ≤ 0}.indicator (1 : D → ℝ) ξ ∂P := by
  rw [isMeasureEventFeasible_iff_integral P logicAll h α
    (measurableSet_eventSatisfiedSet logicAll h hh),
    show eventSatisfiedSet logicAll h = {ξ | ∀ i, h i ξ ≤ 0} by ext ξ; simp]

/-- Infinite-dimensional binary big-M joint chance constraint formulation. -/
def IsBinaryBigMChanceFeasible (P : Measure D) (M : Fin n → ℝ) (h : Fin n → D → ℝ) (α : ℝ)
    (y : D → ℝ) : Prop :=
  (∀ ξ, Optimization.IsBinary (y ξ)) ∧ Integrable y P ∧
    (∀ i ξ, h i ξ ≤ (1 - y ξ) * M i) ∧ α ≤ ∫ ξ, y ξ ∂P
lemma isBinaryBigMChanceFeasible_def (P : Measure D) (M : Fin n → ℝ) (h : Fin n → D → ℝ)
    (α : ℝ) (y : D → ℝ) : IsBinaryBigMChanceFeasible P M h α y =
      ((∀ ξ, Optimization.IsBinary (y ξ)) ∧ Integrable y P ∧
        (∀ i ξ, h i ξ ≤ (1 - y ξ) * M i) ∧ α ≤ ∫ ξ, y ξ ∂P) := by rfl
@[simp, grind =] theorem isBinaryBigMChanceFeasible_iff {P : Measure D} {M : Fin n → ℝ}
    {h : Fin n → D → ℝ} {α : ℝ} {y : D → ℝ} : IsBinaryBigMChanceFeasible P M h α y ↔
      (∀ ξ, Optimization.IsBinary (y ξ)) ∧ Integrable y P ∧
        (∀ i ξ, h i ξ ≤ (1 - y ξ) * M i) ∧ α ≤ ∫ ξ, y ξ ∂P := by exact Iff.rfl
/-- Conservative soundness of the binary big-M formulation under `logicAll`. -/
theorem IsBinaryBigMChanceFeasible.isMeasureEventFeasible {P : Measure D} [IsFiniteMeasure P]
    {M : Fin n → ℝ} {h : Fin n → D → ℝ} {α : ℝ} {y : D → ℝ} (hh : ∀ i, Measurable (h i))
    (hfeas : IsBinaryBigMChanceFeasible P M h α y) : IsMeasureEventFeasible P logicAll h α := by
  rcases hfeas with ⟨hy_bin, hy_int, hbigM, hα⟩
  have hm := measurableSet_eventSatisfiedSet logicAll h hh
  rw [isMeasureEventFeasible_iff_integral P logicAll h α hm]
  refine hα.trans (integral_mono hy_int
    ((integrable_indicator_iff hm).mpr (integrableOn_const (measure_ne_top P _))) fun ξ ↦ ?_)
  rcases (Optimization.isBinary_iff (y ξ)).mp (hy_bin ξ) with hy0 | hy1
  · exact hy0 ▸ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) ξ
  · have hsat : ξ ∈ eventSatisfiedSet logicAll h := by
      simp only [mem_eventSatisfiedSet_iff, logicAll_eq_true_iff, constraintBool_apply,
        decide_eq_true_eq]
      intro i; have hi := hbigM i ξ; rw [hy1, sub_self, zero_mul] at hi; exact hi
    simp [hy1, hsat]
/-- Exactness of the binary big-M formulation when `M` upper-bounds every `h i` across `D`. -/
theorem exists_isBinaryBigMChanceFeasible_iff (P : Measure D) [IsFiniteMeasure P]
    {M : Fin n → ℝ} {h : Fin n → D → ℝ} (α : ℝ) (hh : ∀ i, Measurable (h i))
    (hM : ∀ i ξ, h i ξ ≤ M i) :
    (∃ y, IsBinaryBigMChanceFeasible P M h α y) ↔ IsMeasureEventFeasible P logicAll h α := by
  refine ⟨fun ⟨y, hy⟩ ↦ hy.isMeasureEventFeasible hh, fun hfeas ↦ ?_⟩
  have hm := measurableSet_eventSatisfiedSet logicAll h hh
  refine ⟨(eventSatisfiedSet logicAll h).indicator (1 : D → ℝ),
    fun ξ ↦ by by_cases hξ : ξ ∈ eventSatisfiedSet logicAll h <;> simp [hξ],
    (integrable_indicator_iff hm).mpr (integrableOn_const (measure_ne_top P _)), fun i ξ ↦ ?_,
    (isMeasureEventFeasible_iff_integral P logicAll h α hm).mp hfeas⟩
  by_cases hξ : ξ ∈ eventSatisfiedSet logicAll h
  · have hall := logicAll_eq_true_iff.mp (mem_eventSatisfiedSet_iff.mp hξ)
    simp only [hξ, indicator_of_mem, Pi.one_apply, sub_self, zero_mul]; simpa using hall i
  · simpa [hξ] using hM i ξ
end AlmostSureAndBigM

section SAABigM
variable {D : Type*} {n K : ℕ}

/-- Sample-average approximation (SAA) binary big-M joint chance constraint formulation. -/
def IsSAABinaryBigMChanceFeasible (ξ : Fin K → D) (M : Fin n → ℝ) (h : Fin n → D → ℝ) (α : ℝ)
    (y : Fin K → ℝ) : Prop :=
  (∀ k, Optimization.IsBinary (y k)) ∧ (∀ i k, h i (ξ k) ≤ (1 - y k) * M i) ∧
    α ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, y k
lemma isSAABinaryBigMChanceFeasible_def (ξ : Fin K → D) (M : Fin n → ℝ) (h : Fin n → D → ℝ)
    (α : ℝ) (y : Fin K → ℝ) : IsSAABinaryBigMChanceFeasible ξ M h α y =
      ((∀ k, Optimization.IsBinary (y k)) ∧ (∀ i k, h i (ξ k) ≤ (1 - y k) * M i) ∧
        α ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, y k) := by rfl
@[simp, grind =] theorem isSAABinaryBigMChanceFeasible_iff {ξ : Fin K → D} {M : Fin n → ℝ}
    {h : Fin n → D → ℝ} {α : ℝ} {y : Fin K → ℝ} : IsSAABinaryBigMChanceFeasible ξ M h α y ↔
      (∀ k, Optimization.IsBinary (y k)) ∧ (∀ i k, h i (ξ k) ≤ (1 - y k) * M i) ∧
        α ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, y k := by exact Iff.rfl
/-- Conservative soundness of the SAA binary big-M formulation for `IsSampleEventFeasible`. -/
theorem IsSAABinaryBigMChanceFeasible.isSampleEventFeasible {ξ : Fin K → D} {M : Fin n → ℝ}
    {h : Fin n → D → ℝ} {α : ℝ} {y : Fin K → ℝ}
    (hfeas : IsSAABinaryBigMChanceFeasible ξ M h α y) : IsSampleEventFeasible ξ logicAll h α := by
  rcases hfeas with ⟨hy_bin, hbigM, hα⟩; rw [isSampleEventFeasible_iff]
  refine hα.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg K)))
  rcases (Optimization.isBinary_iff (y k)).mp (hy_bin k) with hy0 | hy1
  · rw [hy0]; split_ifs <;> norm_num
  · have hsat : logicAll (constraintBool h (ξ k)) = true := by
      rw [logicAll_eq_true_iff]; intro i
      have hi := hbigM i k; rw [hy1, sub_self, zero_mul] at hi; simp [hi]
    simp [hy1, hsat]
/-- Bridge from `IsSAABinaryBigMChanceFeasible` to `ChanceConstrained.IsSampleJCCFeasible`. -/
theorem IsSAABinaryBigMChanceFeasible.isSampleJCCFeasible {X : Type*} {ξ : Fin K → D}
    {M : Fin n → ℝ} {g : Fin n → X → D → ℝ} {ε : ℝ} {x : X} {y : Fin K → ℝ}
    (hfeas : IsSAABinaryBigMChanceFeasible ξ M (fun i d ↦ g i x d) (1 - ε) y) :
    ChanceConstrained.IsSampleJCCFeasible g ξ ε x :=
  (isSampleEventFeasible_logicAll_iff_isSampleJCCFeasible ξ g ε x).mp hfeas.isSampleEventFeasible
/-- Exactness of the SAA binary big-M formulation when `M i` bounds `h i (ξ k)` across samples. -/
theorem exists_isSAABinaryBigMChanceFeasible_iff (ξ : Fin K → D) {M : Fin n → ℝ}
    {h : Fin n → D → ℝ} (α : ℝ) (hM : ∀ i k, h i (ξ k) ≤ M i) :
    (∃ y, IsSAABinaryBigMChanceFeasible ξ M h α y) ↔ IsSampleEventFeasible ξ logicAll h α := by
  refine ⟨fun ⟨y, hy⟩ ↦ hy.isSampleEventFeasible, fun hfeas ↦ ?_⟩
  refine ⟨fun k ↦ if logicAll (constraintBool h (ξ k)) = true then (1 : ℝ) else 0,
    fun k ↦ Optimization.isBinary_ite _, fun i k ↦ ?_, isSampleEventFeasible_iff.mp hfeas⟩
  by_cases hk : logicAll (constraintBool h (ξ k)) = true
  · simp only [hk, ↓reduceIte, sub_self, zero_mul]; simpa using (logicAll_eq_true_iff.mp hk) i
  · simpa [hk] using hM i k
end SAABigM

section GaussianLinearChance
open Matrix
variable {d : ℕ}

private lemma inner_toEuclideanLin_sqrt_self {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (z : EuclideanSpace ℝ (Fin d)) :
    ⟪(CFC.sqrt S).toEuclideanLin z, (CFC.sqrt S).toEuclideanLin z⟫_ℝ = z ⬝ᵥ S *ᵥ z := by
  have hherm := (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian
  have hinner := inner_toEuclideanLin_toEuclideanLin (CFC.sqrt S) (1 : Matrix (Fin d) (Fin d) ℝ) z
  rw [hherm.eq, Matrix.mul_one, CFC.sqrt_mul_sqrt_self S hS.nonneg,
    show (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin ((CFC.sqrt S).toEuclideanLin z) =
      (CFC.sqrt S).toEuclideanLin z by simp [toEuclideanLin]] at hinner
  rw [hinner]; simp [PiLp.inner_apply, toLpLin_apply, mulVec, dotProduct, mul_comm]

/-- Exact univariate Gaussian pushforward law of `ξ ↦ ⟪ξ, z⟫_ℝ - b` under
`multivariateGaussian μ S`. -/
theorem map_affine_linear_multivariateGaussian (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) (z : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    (multivariateGaussian μ S).map (fun ξ ↦ ⟪ξ, z⟫_ℝ - b) =
      gaussianReal (⟪μ, z⟫_ℝ - b) (z ⬝ᵥ S *ᵥ z).toNNReal := by
  let L : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ j ↦ z j
  let c : EuclideanSpace ℝ (Fin 1) := toLp 2 fun _ ↦ -b
  have hLz : ∀ ξ, (L.toEuclideanLin ξ + c) 0 = ⟪ξ, z⟫_ℝ - b := fun ξ ↦ by
    simp [L, c, PiLp.inner_apply, toLpLin_apply, mulVec, dotProduct, sub_eq_add_neg]
  have hLS : (L * S * Lᵀ).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using hS.mul_mul_conjTranspose_same L
  have hvar : (L * S * Lᵀ) 0 0 = z ⬝ᵥ S *ᵥ z := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, L, mulVec, dotProduct,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [show (fun ξ ↦ ⟪ξ, z⟫_ℝ - b) = (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0) ∘
      (fun ξ ↦ L.toEuclideanLin ξ + c) by ext ξ; exact (hLz ξ).symm,
    ← Measure.map_map (by fun_prop) (by fun_prop),
    TauCeti.Probability.map_affine_multivariateGaussian μ hS L c,
    (measurePreserving_eval_multivariateGaussian hLS (i := (0 : Fin 1))).map_eq, hLz μ, hvar]
/-- Euclidean norm identity `‖(CFC.sqrt S).toEuclideanLin z‖ = √(z ⬝ᵥ S *ᵥ z)`. -/
theorem norm_toEuclideanLin_sqrt_eq_sqrt {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (z : EuclideanSpace ℝ (Fin d)) : ‖(CFC.sqrt S).toEuclideanLin z‖ = √(z ⬝ᵥ S *ᵥ z) := by
  rw [norm_eq_sqrt_real_inner, inner_toEuclideanLin_sqrt_self hS z]
/-- Symmetry companion `‖(CFC.sqrt S)ᵀ.toEuclideanLin z‖ = √(z ⬝ᵥ S *ᵥ z)`. -/
theorem norm_toEuclideanLin_transpose_sqrt_eq_sqrt {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (z : EuclideanSpace ℝ (Fin d)) :
    ‖(CFC.sqrt S)ᵀ.toEuclideanLin z‖ = √(z ⬝ᵥ S *ᵥ z) := by
  rw [← conjTranspose_eq_transpose_of_trivial,
    (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq]
  exact norm_toEuclideanLin_sqrt_eq_sqrt hS z

private lemma multivariateGaussian_real_linear_nonpos_eq_cdf_gaussianReal
    (μ : EuclideanSpace ℝ (Fin d)) {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef)
    (z : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    (multivariateGaussian μ S).real {ξ | ⟪ξ, z⟫_ℝ - b ≤ 0} =
      cdf (gaussianReal (⟪μ, z⟫_ℝ - b) (z ⬝ᵥ S *ᵥ z).toNNReal) 0 := by
  have hmeas : Measurable (fun ξ : EuclideanSpace ℝ (Fin d) ↦ ⟪ξ, z⟫_ℝ - b) := by fun_prop
  rw [cdf_eq_real, ← map_affine_linear_multivariateGaussian μ hS z b, Measure.real, Measure.real,
    Measure.map_apply hmeas measurableSet_Iic]; rfl
/-- Standard-normal CDF formula for `P(⟪ξ, z⟫_ℝ - b ≤ 0)` when `0 < z ⬝ᵥ S *ᵥ z`. -/
theorem multivariateGaussian_real_linear_nonpos_eq_cdf (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) {z : EuclideanSpace ℝ (Fin d)}
    (hz : 0 < z ⬝ᵥ S *ᵥ z) (b : ℝ) :
    (multivariateGaussian μ S).real {ξ | ⟪ξ, z⟫_ℝ - b ≤ 0} =
      cdf (gaussianReal 0 1) ((b - ⟪μ, z⟫_ℝ) / √(z ⬝ᵥ S *ᵥ z)) := by
  rw [multivariateGaussian_real_linear_nonpos_eq_cdf_gaussianReal μ hS z b,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one _ (Real.toNNReal_pos.mpr hz).ne' 0,
    Real.coe_toNNReal _ hz.le, zero_sub, neg_sub]
/-- Exact deterministic reformulation of a Gaussian linear individual chance constraint for any
`α ∈ (0, 1)`, valid for both positive and degenerate (`z ⬝ᵥ S *ᵥ z = 0`) variance. -/
theorem le_multivariateGaussian_real_linear_nonpos_iff (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (z : EuclideanSpace ℝ (Fin d)) (b : ℝ) :
    α ≤ (multivariateGaussian μ S).real {ξ | ⟪ξ, z⟫_ℝ - b ≤ 0} ↔
      stdNormalQuantile α * ‖(CFC.sqrt S).toEuclideanLin z‖ ≤ b - ⟪μ, z⟫_ℝ := by
  rw [norm_toEuclideanLin_sqrt_eq_sqrt hS z]
  rcases (inner_toEuclideanLin_sqrt_self hS z ▸ real_inner_self_nonneg).eq_or_lt with hzero | hpos
  · rw [multivariateGaussian_real_linear_nonpos_eq_cdf_gaussianReal μ hS z b, ← hzero,
      Real.toNNReal_zero, Real.sqrt_zero, mul_zero, TauCeti.Probability.cdf_gaussianReal_zero]
    by_cases hμb : ⟪μ, z⟫_ℝ - b ≤ 0 <;> simp [hμb, hα.2.le, not_le.mpr hα.1] <;> linarith
  · rw [multivariateGaussian_real_linear_nonpos_eq_cdf μ hS hpos b]
    conv_lhs => rw [← cdf_gaussianReal_stdNormalQuantile hα.1 hα.2]
    rw [(TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).le_iff_le,
      le_div_iff₀ (Real.sqrt_pos.mpr hpos)]

/-- Second-order cone convexity of the Gaussian linear chance region for `α ∈ [1 / 2, 1)`. -/
theorem convex_gaussianLinearSOCSet (μ : EuclideanSpace ℝ (Fin d))
    (S : Matrix (Fin d) (Fin d) ℝ) {α : ℝ} (hα : α ∈ Set.Ico (1 / 2 : ℝ) 1) (b : ℝ) :
    Convex ℝ {z : EuclideanSpace ℝ (Fin d) |
      stdNormalQuantile α * ‖(CFC.sqrt S).toEuclideanLin z‖ ≤ b - ⟪μ, z⟫_ℝ} := by
  have hq : 0 ≤ stdNormalQuantile α := by
    rw [← stdNormalQuantile_one_half]
    rcases hα.1.eq_or_lt with rfl | hlt
    · exact le_rfl
    · exact (strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩ ⟨by linarith, hα.2⟩ hlt).le
  intro z₁ hz₁ z₂ hz₂ a₁ a₂ ha₁ ha₂ hab; simp only [Set.mem_ofPred_eq] at hz₁ hz₂ ⊢
  rw [map_add, map_smul, map_smul, inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hnorm : ‖a₁ • (CFC.sqrt S).toEuclideanLin z₁ + a₂ • (CFC.sqrt S).toEuclideanLin z₂‖ ≤
      a₁ * ‖(CFC.sqrt S).toEuclideanLin z₁‖ + a₂ * ‖(CFC.sqrt S).toEuclideanLin z₂‖ :=
    (norm_add_le _ _).trans_eq
      (by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha₁, Real.norm_of_nonneg ha₂])
  nlinarith [mul_le_mul_of_nonneg_left hnorm hq, congrArg (· * b) hab]
/-- Convexity of the Gaussian linear chance-feasible set in `z` for `α ∈ [1 / 2, 1)`. -/
theorem convex_gaussianLinearChanceSet (μ : EuclideanSpace ℝ (Fin d))
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosSemidef) {α : ℝ}
    (hα : α ∈ Set.Ico (1 / 2 : ℝ) 1) (b : ℝ) :
    Convex ℝ {z : EuclideanSpace ℝ (Fin d) |
      α ≤ (multivariateGaussian μ S).real {ξ | ⟪ξ, z⟫_ℝ - b ≤ 0}} := by
  have hset : {z : EuclideanSpace ℝ (Fin d) |
      α ≤ (multivariateGaussian μ S).real {ξ | ⟪ξ, z⟫_ℝ - b ≤ 0}} =
      {z | stdNormalQuantile α * ‖(CFC.sqrt S).toEuclideanLin z‖ ≤ b - ⟪μ, z⟫_ℝ} := by
    ext z; exact le_multivariateGaussian_real_linear_nonpos_iff μ hS
      ⟨by linarith [hα.1], hα.2⟩ z b
  exact hset ▸ convex_gaussianLinearSOCSet μ S hα b
/-- Counterexample to convexity on `Fin 2` when `α ∈ (0, 1 / 2)` (`S = 1`, `μ = 0`,
`b = stdNormalQuantile α`). -/
theorem not_convex_gaussianLinearSOCSet_of_lt_one_half {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    ¬ Convex ℝ {z : EuclideanSpace ℝ (Fin 2) |
      stdNormalQuantile α * ‖(CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin z‖ ≤
        stdNormalQuantile α - ⟪(0 : EuclideanSpace ℝ (Fin 2)), z⟫_ℝ} := by
  intro hconv
  have hq_neg : stdNormalQuantile α < 0 := stdNormalQuantile_one_half ▸
    strictMonoOn_stdNormalQuantile ⟨hα.1, by linarith [hα.2]⟩ ⟨by norm_num, by norm_num⟩ hα.2
  let z₁ : EuclideanSpace ℝ (Fin 2) := toLp 2 ![1, 0]
  have hz₁ : ‖(CFC.sqrt (1 : Matrix (Fin 2) (Fin 2) ℝ)).toEuclideanLin z₁‖ = 1 := by
    rw [norm_toEuclideanLin_sqrt_eq_sqrt PosSemidef.one, one_mulVec]
    simp [z₁, dotProduct, Fin.sum_univ_two]
  have hmid := hconv
    (by simp only [Set.mem_ofPred_eq, hz₁, mul_one, inner_zero_left, sub_zero, le_rfl] : z₁ ∈ _)
    (by simp only [Set.mem_ofPred_eq, map_neg, norm_neg, hz₁, mul_one, inner_zero_left, sub_zero,
      le_rfl] : -z₁ ∈ _)
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) • z₁ + (1 / 2 : ℝ) • (-z₁) = 0 by rw [smul_neg, add_neg_cancel]] at hmid
  simp only [Set.mem_ofPred_eq, map_zero, norm_zero, mul_zero, inner_zero_left, sub_zero] at hmid
  linarith
end GaussianLinearChance

section ConservativeApproximations
variable {D : Type*} [MeasurableSpace D]

/-- Nemirovski--Shapiro convex conservative generator (`φ ≥ 0`, convex, monotone, `φ 0 = 1`). -/
def IsConservativeGenerator (φ : ℝ → ℝ) : Prop :=
  (∀ τ, 0 ≤ φ τ) ∧ ConvexOn ℝ Set.univ φ ∧ Monotone φ ∧ φ 0 = 1
lemma isConservativeGenerator_def (φ : ℝ → ℝ) : IsConservativeGenerator φ =
    ((∀ τ, 0 ≤ φ τ) ∧ ConvexOn ℝ Set.univ φ ∧ Monotone φ ∧ φ 0 = 1) := by rfl
@[simp, grind =] theorem isConservativeGenerator_iff {φ : ℝ → ℝ} : IsConservativeGenerator φ ↔
    (∀ τ, 0 ≤ φ τ) ∧ ConvexOn ℝ Set.univ φ ∧ Monotone φ ∧ φ 0 = 1 := by exact Iff.rfl
/-- Pointwise upper bound on `1_{τ > 0}` by a rescaled nonnegative monotone `φ` with `1 ≤ φ 0`. -/
theorem indicator_pos_le_generator {φ : ℝ → ℝ} (h0 : ∀ τ, 0 ≤ φ τ) (hmono : Monotone φ)
    (h1 : 1 ≤ φ 0) {lam : ℝ} (hlam : 0 < lam) (τ : ℝ) :
    (if 0 < τ then (1 : ℝ) else 0) ≤ φ (lam⁻¹ * τ) := by
  split_ifs with hτ
  · exact h1.trans (hmono (mul_nonneg (inv_nonneg.mpr hlam.le) hτ.le))
  · exact h0 (lam⁻¹ * τ)
/-- Pointwise strict-violation indicator upper bound for any `IsConservativeGenerator`. -/
theorem IsConservativeGenerator.indicator_pos_le {φ : ℝ → ℝ} (hφ : IsConservativeGenerator φ)
    {lam : ℝ} (hlam : 0 < lam) (τ : ℝ) :
    (if 0 < τ then (1 : ℝ) else 0) ≤ φ (lam⁻¹ * τ) :=
  indicator_pos_le_generator hφ.1 hφ.2.2.1 hφ.2.2.2.ge hlam τ
/-- Expectation upper bound `P(h(ξ) > 0) ≤ E[φ(λ⁻¹ h(ξ))]` for any `IsConservativeGenerator`. -/
theorem prob_pos_le_integral_generator (P : Measure D) [IsProbabilityMeasure P] {φ : ℝ → ℝ}
    (hφ : IsConservativeGenerator φ) {h : D → ℝ} {lam : ℝ} (hlam : 0 < lam) (hh : Measurable h)
    (hint : Integrable (fun ξ ↦ φ (lam⁻¹ * h ξ)) P) :
    P.real {ξ | 0 < h ξ} ≤ ∫ ξ, φ (lam⁻¹ * h ξ) ∂P := by
  have hm : MeasurableSet {ξ | 0 < h ξ} := measurableSet_lt measurable_const hh
  rw [← integral_indicator_one hm]
  refine integral_mono
    ((integrable_indicator_iff hm).mpr (integrableOn_const (measure_ne_top P _))) hint fun ξ ↦ ?_
  by_cases hξ : 0 < h ξ <;> simpa [hξ] using hφ.indicator_pos_le hlam (h ξ)
/-- Conservative soundness: `E[φ(λ⁻¹ h(ξ))] ≤ 1 - α` implies `α ≤ P(h(ξ) ≤ 0)`. -/
theorem le_prob_nonpos_of_integral_generator_le (P : Measure D) [IsProbabilityMeasure P]
    {φ : ℝ → ℝ} (hφ : IsConservativeGenerator φ) {h : D → ℝ} {lam α : ℝ} (hlam : 0 < lam)
    (hh : Measurable h) (hint : Integrable (fun ξ ↦ φ (lam⁻¹ * h ξ)) P)
    (hbound : ∫ ξ, φ (lam⁻¹ * h ξ) ∂P ≤ 1 - α) : α ≤ P.real {ξ | h ξ ≤ 0} := by
  have hm : MeasurableSet {ξ | 0 < h ξ} := measurableSet_lt measurable_const hh
  have hpos := (prob_pos_le_integral_generator P hφ hlam hh hint).trans hbound
  rw [show {ξ | h ξ ≤ 0} = {ξ | 0 < h ξ}ᶜ by ext ξ; simp [not_lt],
    measureReal_compl hm, probReal_univ]; linarith

/-- On `0 < lam`, `lam * φ (lam⁻¹ * τ)` coincides with `TauCeti.realPerspective φ (τ, lam)`. -/
theorem perspectiveGeneratorObj_eq_realPerspective (φ : ℝ → ℝ) (τ : ℝ) {lam : ℝ}
    (hlam : 0 < lam) : lam * φ (lam⁻¹ * τ) = TauCeti.realPerspective φ (τ, lam) := by
  rw [TauCeti.realPerspective_of_pos φ hlam, smul_eq_mul]
/-- Joint convexity on `Zset ×ˢ (0, ∞)` of `(z, lam) ↦ lam * φ(lam⁻¹ * h z) - lam * (1 - α)`. -/
theorem convexOn_perspectiveGenerator_pointwise {Z : Type*} [AddCommMonoid Z] [Module ℝ Z]
    {Zset : Set Z} (hZ : Convex ℝ Zset) {φ : ℝ → ℝ} (hφ : IsConservativeGenerator φ)
    {h : Z → ℝ} (hh : ConvexOn ℝ Zset h) (α : ℝ) :
    ConvexOn ℝ (Zset ×ˢ Set.Ioi (0 : ℝ))
      (fun p : Z × ℝ ↦ p.2 * φ (p.2⁻¹ * h p.1) - p.2 * (1 - α)) := by
  refine ⟨hZ.prod (convex_Ioi 0), fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simp
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [add_zero] at hab; subst hab; simp
  have hlam : 0 < a * p₁.2 + b * p₂.2 := add_pos (mul_pos ha_pos hp₁.2) (mul_pos hb_pos hp₂.2)
  have hmono := mul_le_mul_of_nonneg_left (hφ.2.2.1
    (mul_le_mul_of_nonneg_left (hh.2 hp₁.1 hp₂.1 ha hb hab) (inv_nonneg.mpr hlam.le))) hlam.le
  have hpersp := (TauCeti.convexOn_realPerspective hφ.2.1).2
    (x := (h p₁.1, p₁.2)) ⟨hp₁.2, mem_univ _⟩ (y := (h p₂.1, p₂.2)) ⟨hp₂.2, mem_univ _⟩ ha hb hab
  rw [TauCeti.realPerspective_of_pos φ (p := a • (h p₁.1, p₁.2) + b • (h p₂.1, p₂.2)) hlam,
    TauCeti.realPerspective_of_pos φ (p := (h p₁.1, p₁.2)) hp₁.2,
    TauCeti.realPerspective_of_pos φ (p := (h p₂.1, p₂.2)) hp₂.2] at hpersp
  dsimp only at hpersp hmono ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    at hpersp hmono ⊢
  linarith [hmono.trans hpersp]
/-- Joint convexity on `Zset ×ˢ (0, ∞)` of
`(z, lam) ↦ lam * E[φ(lam⁻¹ * h z ξ)] - lam * (1 - α)`. -/
theorem convexOn_perspectiveGenerator_integral {Z : Type*} [AddCommMonoid Z] [Module ℝ Z]
    (P : Measure D) {Zset : Set Z} (hZ : Convex ℝ Zset)
    {φ : ℝ → ℝ} (hφ : IsConservativeGenerator φ) {h : Z → D → ℝ}
    (hh : ∀ ξ, ConvexOn ℝ Zset (fun z ↦ h z ξ)) (α : ℝ)
    (hint : ∀ p ∈ Zset ×ˢ Set.Ioi (0 : ℝ), Integrable (fun ξ ↦ φ (p.2⁻¹ * h p.1 ξ)) P) :
    ConvexOn ℝ (Zset ×ˢ Set.Ioi (0 : ℝ))
      (fun p : Z × ℝ ↦ p.2 * (∫ ξ, φ (p.2⁻¹ * h p.1 ξ) ∂P) - p.2 * (1 - α)) := by
  have hdom := hZ.prod (convex_Ioi (0 : ℝ))
  refine ⟨hdom, fun p₁ hp₁ p₂ hp₂ a b ha hb hab ↦ ?_⟩
  have hf₁ : Integrable (fun ξ ↦ a * (p₁.2 * φ (p₁.2⁻¹ * h p₁.1 ξ))) P :=
    ((hint _ hp₁).const_mul p₁.2).const_mul a
  have hf₂ : Integrable (fun ξ ↦ b * (p₂.2 * φ (p₂.2⁻¹ * h p₂.1 ξ))) P :=
    ((hint _ hp₂).const_mul p₂.2).const_mul b
  have hint_le := integral_mono ((hint _ (hdom hp₁ hp₂ ha hb hab)).const_mul _) (hf₁.add hf₂)
    fun ξ ↦ by simpa [sub_self] using
      (convexOn_perspectiveGenerator_pointwise hZ hφ (hh ξ) 1).2 hp₁ hp₂ ha hb hab
  simp only [Pi.add_apply] at hint_le
  rw [integral_const_mul, integral_add hf₁ hf₂] at hint_le
  simp only [integral_const_mul, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hint_le ⊢
  linarith
/-- Nonpositivity of the perspective objective at some `lam > 0` implies `α ≤ P(h(ξ) ≤ 0)`. -/
theorem le_prob_nonpos_of_exists_perspective_le_zero (P : Measure D) [IsProbabilityMeasure P]
    {φ : ℝ → ℝ} (hφ : IsConservativeGenerator φ) {h : D → ℝ} (hh : Measurable h) {α : ℝ}
    (hex : ∃ lam > 0, Integrable (fun ξ ↦ φ (lam⁻¹ * h ξ)) P ∧
      lam * (∫ ξ, φ (lam⁻¹ * h ξ) ∂P) - lam * (1 - α) ≤ 0) : α ≤ P.real {ξ | h ξ ≤ 0} := by
  rcases hex with ⟨lam, hlam, hint, hle⟩
  exact le_prob_nonpos_of_integral_generator_le P hφ hlam hh hint
    (le_of_mul_le_mul_left (by linarith) hlam)
/-- Degenerate flat-generator boundary (`φ = 1`, `h = 1`, `α = 1 / 2`): the `lam > 0` infimum
vanishes as `lam → 0⁺`, while `P(h ≤ 0) = 0 < 1 / 2`. -/
theorem sInf_const_one_perspective_eq_zero_counterexample (P : Measure D)
    [IsProbabilityMeasure P] : IsConservativeGenerator (fun _ : ℝ ↦ (1 : ℝ)) ∧
      sInf ((fun lam : ℝ ↦ lam * (∫ _ξ, (1 : ℝ) ∂P) - lam * (1 - 1 / 2)) '' Set.Ioi 0) = 0 ∧
      ¬ ((1 / 2 : ℝ) ≤ P.real {_ξ : D | (1 : ℝ) ≤ 0}) := by
  refine ⟨⟨fun _ ↦ zero_le_one, convexOn_const 1 convex_univ, monotone_const, rfl⟩, ?_, ?_⟩
  · rw [show (fun lam : ℝ ↦ lam * (∫ _ξ, (1 : ℝ) ∂P) - lam * (1 - 1 / 2)) = fun lam ↦ lam / 2
      by ext lam; simp; ring]
    have hlb : ∀ y ∈ (fun lam : ℝ ↦ lam / 2) '' Set.Ioi 0, 0 ≤ y := by
      rintro _ ⟨lam, hlam, rfl⟩; linarith [show (0 : ℝ) < lam from hlam]
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_)
      (le_csInf (Set.Nonempty.image _ ⟨1, zero_lt_one⟩) hlb)
    exact zero_add ε ▸ (csInf_le ⟨0, hlb⟩ (mem_image_of_mem (fun lam : ℝ ↦ lam / 2) hε)).trans
      (by linarith)
  · rw [show {_ξ : D | (1 : ℝ) ≤ 0} = ∅ by ext ξ; simp, measureReal_empty]; norm_num

/-- Conditional-value-at-risk (hinge) conservative generator `[1 + τ]_+ = max 0 (1 + τ)`. -/
def cvarGenerator (τ : ℝ) : ℝ := max 0 (1 + τ)
lemma cvarGenerator_def : cvarGenerator = fun τ ↦ max 0 (1 + τ) := by rfl
@[simp, grind =] lemma cvarGenerator_apply (τ : ℝ) : cvarGenerator τ = max 0 (1 + τ) := by rfl
/-- Bernstein (exponential) conservative generator `exp τ`. -/
noncomputable def bernsteinGenerator (τ : ℝ) : ℝ := Real.exp τ
lemma bernsteinGenerator_def : bernsteinGenerator = Real.exp := by rfl
@[simp, grind =] lemma bernsteinGenerator_apply (τ : ℝ) :
    bernsteinGenerator τ = Real.exp τ := by rfl
/-- Chebyshev (quadratic hinge) conservative generator `[1 + τ]_+^2 = max 0 (1 + τ) ^ 2`. -/
def chebyshevGenerator (τ : ℝ) : ℝ := max 0 (1 + τ) ^ 2
lemma chebyshevGenerator_def : chebyshevGenerator = fun τ ↦ max 0 (1 + τ) ^ 2 := by rfl
@[simp, grind =] lemma chebyshevGenerator_apply (τ : ℝ) :
    chebyshevGenerator τ = max 0 (1 + τ) ^ 2 := by rfl

/-- `cvarGenerator` satisfies `IsConservativeGenerator`. -/
theorem isConservativeGenerator_cvarGenerator : IsConservativeGenerator cvarGenerator :=
  ⟨fun τ ↦ le_max_left 0 (1 + τ), (convexOn_const 0 convex_univ).sup
    ((convexOn_const 1 convex_univ).add (convexOn_id convex_univ)),
    fun _ _ hab ↦ max_le_max_left 0 (by linarith), by simp⟩
/-- `bernsteinGenerator` satisfies `IsConservativeGenerator`. -/
theorem isConservativeGenerator_bernsteinGenerator : IsConservativeGenerator bernsteinGenerator :=
  ⟨fun τ ↦ (Real.exp_pos τ).le, convexOn_exp, Real.exp_monotone, Real.exp_zero⟩
/-- `chebyshevGenerator` satisfies `IsConservativeGenerator`. -/
theorem isConservativeGenerator_chebyshevGenerator :
    IsConservativeGenerator chebyshevGenerator := by
  refine ⟨fun _ ↦ sq_nonneg _, ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩,
    fun _ _ hxy ↦ pow_le_pow_left₀ (le_max_left 0 _) (max_le_max_left 0 (by linarith)) 2, by simp⟩
  simp only [chebyshevGenerator_apply, smul_eq_mul]
  set u := max 0 (1 + x); set v := max 0 (1 + y)
  have hcv : max 0 (1 + (a * x + b * y)) ≤ a * u + b * v :=
    max_le (by positivity) (by nlinarith [le_max_right 0 (1 + x), le_max_right 0 (1 + y)])
  have hdiff : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    calc a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
        = (a + b) * (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (u - v) ^ 2 := by ring
  exact (pow_le_pow_left₀ (le_max_left 0 _) hcv 2).trans
    (by nlinarith [mul_nonneg ha hb, sq_nonneg (u - v)])

/-- Pointwise dominance `cvarGenerator τ ≤ bernsteinGenerator τ` (`[1 + τ]_+ ≤ exp τ`). -/
theorem cvarGenerator_le_bernsteinGenerator (τ : ℝ) : cvarGenerator τ ≤ bernsteinGenerator τ :=
  max_le (Real.exp_pos τ).le ((add_comm 1 τ) ▸ Real.add_one_le_exp τ)
/-- Pointwise rescaled dominance `cvarGenerator (2 * τ) ≤ chebyshevGenerator τ`. -/
theorem cvarGenerator_two_mul_le_chebyshevGenerator (τ : ℝ) :
    cvarGenerator (2 * τ) ≤ chebyshevGenerator τ := by
  simp only [cvarGenerator_apply, chebyshevGenerator_apply]; refine max_le (sq_nonneg _) ?_
  rcases le_total 0 (1 + τ) with hnn | hneg
  · rw [max_eq_right hnn]; nlinarith [sq_nonneg τ]
  · rw [max_eq_left hneg]; nlinarith

private lemma mul_cvarGenerator_inv_mul {lam : ℝ} (hlam : 0 < lam) (x : ℝ) :
    lam * cvarGenerator (lam⁻¹ * x) = max 0 (x + lam) := by
  rw [cvarGenerator_apply, mul_max_of_nonneg 0 (1 + lam⁻¹ * x) hlam.le, mul_zero, mul_add,
    mul_one, mul_inv_cancel_left₀ hlam.ne']; congr 1; ring

/-- Identity connecting the `cvarGenerator` perspective objective to `rockafellarUryasevObj`. -/
theorem cvarGenerator_perspective_integral_eq_rockafellarUryasevObj (P : Measure D)
    {h : D → ℝ} (hint : Integrable h P) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    {lam : ℝ} (hlam : 0 < lam) :
    lam * (∫ ξ, cvarGenerator (lam⁻¹ * h ξ) ∂P) - lam * (1 - α) =
      (1 - α) * rockafellarUryasevObj (P.map h) α (-lam) := by
  have hpt : (fun ξ ↦ lam * cvarGenerator (lam⁻¹ * h ξ)) = fun ξ ↦ max (h ξ - (-lam)) 0 := by
    ext ξ; rw [mul_cvarGenerator_inv_mul hlam (h ξ), max_comm]; congr 1; ring
  rw [← integral_const_mul, hpt, rockafellarUryasevObj_apply,
    integral_map hint.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
  field_simp [(sub_pos.mpr hα.2).ne']; ring

/-- Equivalence between the positive-`lam` hinge infimum formulation and
`rvExpectedShortfall P α h ≤ 0` for `α ∈ (0, 1)`. -/
theorem sInf_cvarGenerator_le_zero_iff_rvExpectedShortfall_le_zero (P : Measure D)
    [IsProbabilityMeasure P] {h : D → ℝ} (hint : Integrable h P) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    sInf ((fun lam : ℝ ↦ (∫ ξ, max 0 (h ξ + lam) ∂P) - lam * (1 - α)) '' Set.Ioi 0) ≤ 0 ↔
      rvExpectedShortfall P α h ≤ 0 := by
  have h1α : 0 < 1 - α := sub_pos.mpr hα.2
  have hmap_prob : IsProbabilityMeasure (P.map h) :=
    (Measure.isProbabilityMeasure_map_iff hint.aemeasurable).mpr ‹_›
  have hid_int : Integrable id (P.map h) :=
    (integrable_map_measure aestronglyMeasurable_id hint.aemeasurable).mpr hint
  let g : ℝ → ℝ := fun lam ↦ (∫ ξ, max 0 (h ξ + lam) ∂P) - lam * (1 - α)
  have hobj_eq : ∀ lam > 0, g lam = (1 - α) * rockafellarUryasevObj (P.map h) α (-lam) := by
    intro lam hlam; dsimp only [g]
    rw [show (fun ξ ↦ max 0 (h ξ + lam)) = fun ξ ↦ lam * cvarGenerator (lam⁻¹ * h ξ) by
      ext ξ; exact (mul_cvarGenerator_inv_mul hlam (h ξ)).symm, integral_const_mul,
      cvarGenerator_perspective_integral_eq_rockafellarUryasevObj P hint hα hlam]
  have hlb : ∀ y ∈ g '' Set.Ioi 0, (1 - α) * rvExpectedShortfall P α h ≤ y := by
    rintro _ ⟨lam, hlam, rfl⟩; rw [hobj_eq lam hlam, rvExpectedShortfall_apply]
    exact mul_le_mul_of_nonneg_left
      (expectedShortfall_le_rockafellarUryasevObj hid_int hα (-lam)) h1α.le
  have hbdd : BddBelow (g '' Set.Ioi 0) := ⟨(1 - α) * rvExpectedShortfall P α h, hlb⟩
  refine ⟨fun hsinf ↦ nonpos_of_mul_nonpos_right
    ((le_csInf (Set.Nonempty.image g ⟨1, zero_lt_one⟩) hlb).trans hsinf) h1α, fun hcvar ↦ ?_⟩
  have hcvar' : expectedShortfall (P.map h) α ≤ 0 := by rwa [← rvExpectedShortfall_apply]
  rcases ((valueAtRisk_le_expectedShortfall hid_int hα).trans hcvar').lt_or_eq with hneg | ht0
  · refine (csInf_le hbdd (mem_image_of_mem g (neg_pos.mpr hneg))).trans ?_
    rw [hobj_eq _ (neg_pos.mpr hneg), neg_neg, rockafellarUryasevObj_valueAtRisk hid_int hα]
    exact mul_nonpos_of_nonneg_of_nonpos h1α.le hcvar'
  · have hru0 : rockafellarUryasevObj (P.map h) α 0 ≤ 0 :=
      ((congrArg (rockafellarUryasevObj (P.map h) α) ht0.symm).trans
        (rockafellarUryasevObj_valueAtRisk hid_int hα)).trans_le hcvar'
    rw [rockafellarUryasevObj_eq_add_callPriceMeasure, zero_add] at hru0
    have hcp0 := nonpos_of_mul_nonpos_right hru0 (inv_pos.mpr h1α)
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set lam := ε / (2 * α); have hlam : 0 < lam := div_pos hε (mul_pos zero_lt_two hα.1)
    have hcp_int0 := integrable_callPayoff_of_integrable_id hid_int 0
    have hcp_le := integral_mono (integrable_callPayoff_of_integrable_id hid_int (-lam))
      (hcp_int0.add (integrable_const lam)) fun y ↦ by
        simp only [Pi.add_apply, callPayoff_apply]
        exact max_le (by linarith [le_max_left (y - 0) 0]) (by linarith [le_max_right (y - 0) 0])
    simp only [Pi.add_apply] at hcp_le
    rw [integral_add hcp_int0 (integrable_const lam), ← callPriceMeasure_apply,
      ← callPriceMeasure_apply, integral_const, probReal_univ, one_smul] at hcp_le
    have hg_le : g lam ≤ α * lam := by
      rw [hobj_eq lam hlam, rockafellarUryasevObj_eq_add_callPriceMeasure, mul_add,
        mul_inv_cancel_left₀ h1α.ne']; linarith
    have hαlam : α * lam = ε / 2 := by dsimp only [lam]; field_simp [hα.1.ne']
    exact zero_add ε ▸ (csInf_le hbdd (mem_image_of_mem g hlam)).trans (by linarith)

/-- Soundness of the CVaR individual chance approximation (`rvExpectedShortfall P α h ≤ 0`). -/
theorem le_prob_nonpos_of_rvExpectedShortfall_le_zero (P : Measure D) [IsProbabilityMeasure P]
    {h : D → ℝ} (hh : Measurable h) (hint : Integrable h P) {α : ℝ}
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hcvar : rvExpectedShortfall P α h ≤ 0) :
    α ≤ P.real {ξ | h ξ ≤ 0} := by
  have hmap_prob : IsProbabilityMeasure (P.map h) :=
    (Measure.isProbabilityMeasure_map_iff hh.aemeasurable).mpr ‹_›
  have hid_int : Integrable id (P.map h) :=
    (integrable_map_measure aestronglyMeasurable_id hh.aemeasurable).mpr hint
  rw [rvExpectedShortfall_apply] at hcvar
  have hcdf : α ≤ cdf (P.map h) 0 := ((P.map h).quantile_le_iff hα.1 hα.2).mp
    (valueAtRisk_apply (P.map h) α ▸ (valueAtRisk_le_expectedShortfall hid_int hα).trans hcvar)
  rwa [cdf_eq_real, Measure.real, Measure.map_apply hh measurableSet_Iic] at hcdf

/-- Pointwise dominance `cvarGenerator (c * τ) ≤ φ τ` under an affine lower bound at `0`. -/
theorem cvarGenerator_mul_le_of_affine_le {φ : ℝ → ℝ} (h0 : ∀ τ, 0 ≤ φ τ) {c : ℝ}
    (haff : ∀ τ, 1 + c * τ ≤ φ τ) (τ : ℝ) : cvarGenerator (c * τ) ≤ φ τ := max_le (h0 τ) (haff τ)

/-- Every `IsConservativeGenerator φ` admits a supporting slope `c ≥ 0` at `0` with
`∀ τ, 1 + c * τ ≤ φ τ` and `∀ τ, cvarGenerator (c * τ) ≤ φ τ`. -/
theorem IsConservativeGenerator.exists_nonneg_affine_le {φ : ℝ → ℝ}
    (hφ : IsConservativeGenerator φ) :
    ∃ c : ℝ, 0 ≤ c ∧ (∀ τ, 1 + c * τ ≤ φ τ) ∧ ∀ τ, cvarGenerator (c * τ) ≤ φ τ := by
  set S := (fun t : ℝ ↦ (φ t - 1) / t) '' Set.Ioi 0
  have hne : S.Nonempty := Set.Nonempty.image _ ⟨1, zero_lt_one⟩
  have hslope_le : ∀ {s t : ℝ}, 0 < s → 0 < t → (1 - φ (-s)) / s ≤ (φ t - 1) / t := by
    intro s t hs ht; have hst := add_pos hs ht
    have hconv := hφ.2.1.2 (mem_univ (-s)) (mem_univ t) (div_nonneg ht.le hst.le)
      (div_nonneg hs.le hst.le) (by rw [← add_div, add_comm t s, div_self hst.ne'])
    rw [show (t / (s + t)) • (-s) + (s / (s + t)) • t = 0 by
      simp only [smul_eq_mul]; field_simp [hst.ne']; ring, hφ.2.2.2] at hconv
    simp only [smul_eq_mul] at hconv; rw [div_le_div_iff₀ hs ht]
    linarith [(mul_le_mul_of_nonneg_left hconv hst.le).trans_eq (by field_simp [hst.ne'] :
      (s + t) * (t / (s + t) * φ (-s) + s / (s + t) * φ t) = t * φ (-s) + s * φ t)]
  have h0_lb : ∀ y ∈ S, 0 ≤ y := by
    rintro _ ⟨t, ht, rfl⟩; exact div_nonneg (sub_nonneg.mpr (hφ.2.2.2 ▸ hφ.2.2.1 ht.le)) ht.le
  set c := sInf S
  have haff : ∀ τ, 1 + c * τ ≤ φ τ := fun τ ↦ by
    rcases lt_trichotomy τ 0 with hneg | rfl | hpos
    · have hs : 0 < -τ := neg_pos.mpr hneg
      have hmul := (div_le_iff₀ hs).mp
        (le_csInf hne (by rintro _ ⟨t, ht, rfl⟩; exact hslope_le hs ht))
      rw [neg_neg] at hmul; linarith
    · simp [hφ.2.2.2]
    · linarith [(le_div_iff₀ hpos).mp
        (csInf_le ⟨0, h0_lb⟩ (mem_image_of_mem (fun t : ℝ ↦ (φ t - 1) / t) hpos))]
  exact ⟨c, le_csInf hne h0_lb, haff, fun τ ↦ cvarGenerator_mul_le_of_affine_le hφ.1 haff τ⟩

/-- Nemirovski--Shapiro tightness of CVaR: any conservative generator bound at `0 < α` and
`0 < lam` is matched or improved by `cvarGenerator` at some `lam' > 0`. -/
theorem exists_cvarGenerator_le_of_integral_generator_le (P : Measure D)
    [IsProbabilityMeasure P] {φ : ℝ → ℝ} (hφ : IsConservativeGenerator φ) {h : D → ℝ}
    (hh : Measurable h) {lam α : ℝ} (hlam : 0 < lam) (hα : 0 < α)
    (hint : Integrable (fun ξ ↦ φ (lam⁻¹ * h ξ)) P)
    (hbound : ∫ ξ, φ (lam⁻¹ * h ξ) ∂P ≤ 1 - α) :
    ∃ lam' > 0, Integrable (fun ξ ↦ cvarGenerator (lam'⁻¹ * h ξ)) P ∧
      ∫ ξ, cvarGenerator (lam'⁻¹ * h ξ) ∂P ≤ ∫ ξ, φ (lam⁻¹ * h ξ) ∂P ∧
      ∫ ξ, cvarGenerator (lam'⁻¹ * h ξ) ∂P ≤ 1 - α := by
  obtain ⟨c, hc_nn, haff, hdom⟩ := hφ.exists_nonneg_affine_le
  rcases hc_nn.eq_or_lt with rfl | hc_pos
  · linarith [show (1 : ℝ) ≤ ∫ ξ, φ (lam⁻¹ * h ξ) ∂P by
      simpa using integral_mono (integrable_const (1 : ℝ)) hint
        fun ξ ↦ by simpa using haff (lam⁻¹ * h ξ)]
  · set lam' := c⁻¹ * lam
    have hpt : ∀ ξ, cvarGenerator (lam'⁻¹ * h ξ) ≤ φ (lam⁻¹ * h ξ) := fun ξ ↦ by
      have hsc : lam'⁻¹ * h ξ = c * (lam⁻¹ * h ξ) := by
        dsimp only [lam']; rw [mul_inv_rev, inv_inv]; ring
      exact hsc ▸ hdom (lam⁻¹ * h ξ)
    have hint' : Integrable (fun ξ ↦ cvarGenerator (lam'⁻¹ * h ξ)) P :=
      hint.mono' (by simp only [cvarGenerator_apply]; exact (measurable_const.max
        (measurable_const.add (measurable_const.mul hh))).aestronglyMeasurable)
        (Eventually.of_forall fun ξ ↦ by
          rw [Real.norm_of_nonneg (by rw [cvarGenerator_apply]; exact le_max_left 0 _)]
          exact hpt ξ)
    have hint_le := integral_mono hint' hint hpt
    exact ⟨lam', mul_pos (inv_pos.mpr hc_pos) hlam, hint', hint_le, hint_le.trans hbound⟩

/-- Least-conservative convex approximation theorem: feasibility under any
`IsConservativeGenerator` implies `rvExpectedShortfall P α h ≤ 0`. -/
theorem rvExpectedShortfall_le_zero_of_integral_generator_le (P : Measure D)
    [IsProbabilityMeasure P] {φ : ℝ → ℝ} (hφ : IsConservativeGenerator φ) {h : D → ℝ}
    (hh : Measurable h) (hint_h : Integrable h P) {lam α : ℝ} (hlam : 0 < lam)
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) (hint : Integrable (fun ξ ↦ φ (lam⁻¹ * h ξ)) P)
    (hbound : ∫ ξ, φ (lam⁻¹ * h ξ) ∂P ≤ 1 - α) : rvExpectedShortfall P α h ≤ 0 := by
  obtain ⟨lam', hlam', _, _, hle⟩ :=
    exists_cvarGenerator_le_of_integral_generator_le P hφ hh hlam hα.1 hint hbound
  have hmap_prob : IsProbabilityMeasure (P.map h) :=
    (Measure.isProbabilityMeasure_map_iff hint_h.aemeasurable).mpr ‹_›
  have hid_int : Integrable id (P.map h) :=
    (integrable_map_measure aestronglyMeasurable_id hint_h.aemeasurable).mpr hint_h
  have hru := (cvarGenerator_perspective_integral_eq_rockafellarUryasevObj P hint_h hα
    hlam').symm.trans_le (sub_nonpos.mpr (mul_le_mul_of_nonneg_left hle hlam'.le))
  rw [rvExpectedShortfall_apply]
  exact (expectedShortfall_le_rockafellarUryasevObj hid_int hα (-lam')).trans
    (nonpos_of_mul_nonpos_right hru (sub_pos.mpr hα.2))

end ConservativeApproximations

section JointToIndividual
variable {D : Type*} [MeasurableSpace D] {n : ℕ}

/-- Bonferroni conservative joint chance approximation. -/
theorem isMeasureEventFeasible_logicAll_of_bonferroni (P : Measure D) [IsProbabilityMeasure P]
    {h : Fin n → D → ℝ} (hh : ∀ i, Measurable (h i)) {α : ℝ} {α_vec : Fin n → ℝ}
    (hsum : ∑ i, (1 - α_vec i) ≤ 1 - α) (hbound : ∀ i, P.real {ξ | 0 < h i ξ} ≤ 1 - α_vec i) :
    IsMeasureEventFeasible P logicAll h α := by
  have hm := measurableSet_eventSatisfiedSet logicAll h hh
  have hunion : P.real (eventSatisfiedSet logicAll h)ᶜ ≤ 1 - α := by
    rw [show (eventSatisfiedSet logicAll h)ᶜ = ⋃ i ∈ Finset.univ, {ξ | 0 < h i ξ} by
      ext ξ; simp [eventSatisfiedSet_logicAll, not_le]]
    exact (measureReal_biUnion_finset_le Finset.univ (fun i : Fin n ↦ {ξ | 0 < h i ξ})).trans
      ((Finset.sum_le_sum fun i _ ↦ hbound i).trans hsum)
  rw [measureReal_compl hm, probReal_univ] at hunion; rw [isMeasureEventFeasible_iff]; linarith

/-- Printed uniform Bonferroni expression `(1 - α) / n` (equal to the violation budget). -/
noncomputable def printedBonferroniAlpha (n : ℕ) (α : ℝ) : ℝ := (1 - α) / n
lemma printedBonferroniAlpha_def (n : ℕ) (α : ℝ) :
    printedBonferroniAlpha n α = (1 - α) / n := by rfl
@[simp, grind =] lemma printedBonferroniAlpha_apply (n : ℕ) (α : ℝ) :
    printedBonferroniAlpha n α = (1 - α) / n := by rfl
/-- Repaired uniform Bonferroni confidence level `1 - (1 - α) / n`. -/
noncomputable def repairedBonferroniAlpha (n : ℕ) (α : ℝ) : ℝ := 1 - (1 - α) / n
lemma repairedBonferroniAlpha_def (n : ℕ) (α : ℝ) :
    repairedBonferroniAlpha n α = 1 - (1 - α) / n := by rfl
@[simp, grind =] lemma repairedBonferroniAlpha_apply (n : ℕ) (α : ℝ) :
    repairedBonferroniAlpha n α = 1 - (1 - α) / n := by rfl

/-- Continuous probability-measure counterexample (`n = 2`, `α = 9 / 10` on `[0, 1]`) refuting
`printedBonferroniAlpha`. -/
theorem bonferroni_printed_formula_counterexample :
    let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let h : Fin 2 → ℝ → ℝ := ![fun ξ ↦ 1 / 2 - ξ, fun ξ ↦ ξ - 1 / 2]
    IsProbabilityMeasure P ∧ printedBonferroniAlpha 2 (9 / 10) ∈ Set.Ioc (0 : ℝ) 1 ∧
      (∀ i, P.real {ξ | 0 < h i ξ} ≤ 1 - printedBonferroniAlpha 2 (9 / 10)) ∧
      ¬ (∑ _ : Fin 2, (1 - printedBonferroniAlpha 2 (9 / 10)) ≤ 1 - 9 / 10) ∧
      ¬ IsMeasureEventFeasible P logicAll h (9 / 10) := by
  dsimp only; set P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  let h : Fin 2 → ℝ → ℝ := ![fun ξ ↦ 1 / 2 - ξ, fun ξ ↦ ξ - 1 / 2]
  refine ⟨⟨by rw [Measure.restrict_apply_univ, Real.volume_Icc, sub_zero, ENNReal.ofReal_one]⟩,
    ⟨by norm_num [printedBonferroniAlpha_apply], by norm_num [printedBonferroniAlpha_apply]⟩,
    fun i ↦ ?_, by norm_num [printedBonferroniAlpha_apply], ?_⟩
  · fin_cases i
    · dsimp only [h]; simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [Measure.real, Measure.restrict_apply (measurableSet_lt measurable_const (by fun_prop)),
        show {ξ : ℝ | 0 < 1 / 2 - ξ} ∩ Set.Icc 0 1 = Set.Ico 0 (1 / 2) by
          ext ξ; simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_Icc, mem_Ico]
          exact ⟨fun H ↦ ⟨H.2.1, by linarith⟩, fun H ↦ ⟨by linarith, H.1, by linarith⟩⟩,
        Real.volume_Ico, ENNReal.toReal_ofReal (by norm_num)]
      norm_num [printedBonferroniAlpha_apply]
    · dsimp only [h]; simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one,
        Matrix.cons_val_zero]
      rw [Measure.real, Measure.restrict_apply (measurableSet_lt measurable_const (by fun_prop)),
        show {ξ : ℝ | 0 < ξ - 1 / 2} ∩ Set.Icc 0 1 = Set.Ioc (1 / 2) 1 by
          ext ξ; simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_Icc, mem_Ioc]
          exact ⟨fun H ↦ ⟨by linarith, H.2.2⟩, fun H ↦ ⟨by linarith, by linarith, H.2⟩⟩,
        Real.volume_Ioc, ENNReal.toReal_ofReal (by norm_num)]
      norm_num [printedBonferroniAlpha_apply]
  · have hsat : eventSatisfiedSet logicAll h = {1 / 2} := by
      ext ξ; rw [mem_eventSatisfiedSet_iff, logicAll_eq_true_iff, mem_singleton_iff]
      refine ⟨fun hall ↦ ?_, fun hξ i ↦ by subst hξ; fin_cases i <;> simp [h]⟩
      have h0 := hall 0; have h1 := hall 1; simp [h] at h0 h1; linarith
    rw [isMeasureEventFeasible_iff, hsat, Measure.real,
      Measure.restrict_apply (measurableSet_singleton (1 / 2 : ℝ)),
      measure_mono_null inter_subset_left Real.volume_singleton]; norm_num

/-- For `0 < n` and `α ∈ (0, 1]`, `repairedBonferroniAlpha n α` lies in `(0, 1]`. -/
theorem repairedBonferroniAlpha_mem_Ioc (hn : 0 < n) {α : ℝ} (hα : α ∈ Set.Ioc (0 : ℝ) 1) :
    repairedBonferroniAlpha n α ∈ Set.Ioc (0 : ℝ) 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1α_nn : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
  rw [repairedBonferroniAlpha_apply]
  exact ⟨by linarith [div_le_self h1α_nn hn1, hα.1],
    by linarith [div_nonneg h1α_nn (show (0 : ℝ) ≤ n by positivity)]⟩
/-- For `0 < n`, the violation budgets `1 - repairedBonferroniAlpha n α` sum to `1 - α`. -/
theorem sum_one_sub_repairedBonferroniAlpha (hn : 0 < n) (α : ℝ) :
    ∑ _ : Fin n, (1 - repairedBonferroniAlpha n α) = 1 - α := by
  simp only [repairedBonferroniAlpha_apply, sub_sub_cancel, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ (1 - α) (Nat.cast_ne_zero.mpr hn.ne')
/-- Soundness of the repaired uniform Bonferroni allocation `repairedBonferroniAlpha n α`. -/
theorem isMeasureEventFeasible_logicAll_of_repairedBonferroniAlpha (P : Measure D)
    [IsProbabilityMeasure P] (hn : 0 < n) {h : Fin n → D → ℝ} (hh : ∀ i, Measurable (h i))
    {α : ℝ} (hbound : ∀ i, P.real {ξ | 0 < h i ξ} ≤ 1 - repairedBonferroniAlpha n α) :
    IsMeasureEventFeasible P logicAll h α :=
  isMeasureEventFeasible_logicAll_of_bonferroni P hh
    (sum_one_sub_repairedBonferroniAlpha hn α).le hbound

/-- Exact equivalence between joint chance feasibility and the pointwise-maximum chance
constraint when `[NeZero n]`. -/
theorem isMeasureEventFeasible_logicAll_iff_sup' [NeZero n] (P : Measure D) (h : Fin n → D → ℝ)
    (α : ℝ) : IsMeasureEventFeasible P logicAll h α ↔
      α ≤ P.real {ξ | (Finset.univ.sup' Finset.univ_nonempty fun i ↦ h i ξ) ≤ 0} := by
  rw [isMeasureEventFeasible_iff, show eventSatisfiedSet logicAll h =
    {ξ | (Finset.univ.sup' Finset.univ_nonempty fun i ↦ h i ξ) ≤ 0} by
    ext ξ; simp [Finset.sup'_le_iff]]

end JointToIndividual
end Papers.arxiv_2501_06353
