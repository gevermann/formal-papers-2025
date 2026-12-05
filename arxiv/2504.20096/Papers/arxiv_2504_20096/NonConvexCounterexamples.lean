module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damien Martins Gomes, "Towards Practical
   Second-Order Optimizers in Deep Learning: Insights from Fisher Information Analysis",
   arXiv:2504.20096 (v1), https://arxiv.org/abs/2504.20096. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_20096.NonConvexConvergence

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Non-Convex Stochastic Witnesses for AdaFisher

Statement-discrepancy counterexamples and intended-domain non-convex stochastic AdaFisher witnesses
supporting Chapter 4 Section 4.3 (`chapters/Chapter_4.tex`, lines 94–113, Proposition 4.3.2
`\label{prop:non-convex}`) of `arXiv:2504.20096v1` (*Towards Practical Second-Order Optimizers in
Deep Learning: Insights from Fisher Information Analysis* by Damien Martins Gomes), under standard
Lean axioms.

## Main declarations

- **Statement-discrepancy counterexamples**: `boolUniformMeasure`, `trigCounterexampleObj`,
  `trigCounterexampleGrad`, `prop_nonconvex_beta_eq_one_counterexample`,
  `prop_nonconvex_eta_zero_counterexample`.
- **Non-degenerate `Fin 2 × Fin 2` over `Bool × Bool` stochastic AdaFisher witness**:
  `boolPairUniformMeasure`, `nonConvexProdObj`, `nonConvexProdGrad`, `nonConvexProdNoise`,
  `witnessH`, `witnessS`, `witnessFD`, `witnessTheta0`, `witnessState`, `witnessGrad`,
  `witnessTheta`, `adaFisher_nonconvex_stochastic_witness` (instantiating both
  `prop_nonconvex_adaFisher_efficientFIM` and `prop_nonconvex_adaFisher_biasCorrected`).
-/

public section

namespace Papers.arxiv_2504_20096

open BigOperators Finset MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal RealInnerProductSpace

section InternalHelpers

private lemma bool_uniform_integral (f : Bool → ℝ) :
    ∫ ω, f ω ∂((1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false) =
      (1 / 2 : ℝ) * f true + (1 / 2 : ℝ) * f false := by
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac true) := ⟨by simp⟩
  have : IsFiniteMeasure ((1 / 2 : ℝ≥0∞) • Measure.dirac false) := ⟨by simp⟩
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]; norm_num

private lemma exists_nat_decay_lt (C₁ C₂ C₃ C₄ : ℝ) :
    ∃ T : ℕ, 1 ≤ T ∧
      ((2 : ℝ) / Real.sqrt (T : ℝ)) *
        (C₁ * 1 ^ 2 * 2 ^ 2 * (1 + Real.log (T : ℝ)) + C₂ * 2 * 1 + C₃ * 2 * 1 ^ 2 + C₄) <
        1 := by
  have hlog : Filter.Tendsto (fun x : ℝ ↦ Real.log x / Real.sqrt x) Filter.atTop (nhds 0) := by
    have h1 := (isLittleO_log_rpow_atTop (r := (1 / 2 : ℝ)) (by norm_num)).tendsto_div_nhds_zero
    refine h1.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x _
    rw [Real.sqrt_eq_rpow]
  have hinv : Filter.Tendsto (fun x : ℝ ↦ (Real.sqrt x)⁻¹) Filter.atTop (nhds 0) :=
    Filter.Tendsto.inv_tendsto_atTop (Filter.tendsto_atTop_atTop.mpr fun B ↦
      ⟨max B 0 ^ 2, fun x hx ↦ (Real.le_sqrt_of_sq_le hx).trans' (le_max_left B 0)⟩)
  have hlim : Filter.Tendsto (fun x : ℝ ↦ (2 / Real.sqrt x) *
      (C₁ * 1 ^ 2 * 2 ^ 2 * (1 + Real.log x) + C₂ * 2 * 1 + C₃ * 2 * 1 ^ 2 + C₄))
      Filter.atTop (nhds 0) := by
    have heq : (fun x : ℝ ↦ (2 / Real.sqrt x) *
        (C₁ * 1 ^ 2 * 2 ^ 2 * (1 + Real.log x) + C₂ * 2 * 1 + C₃ * 2 * 1 ^ 2 + C₄)) =
        fun x : ℝ ↦ (2 * C₁ * 4) * (Real.log x / Real.sqrt x) +
          (2 * (C₁ * 4 + C₂ * 2 + C₃ * 2 + C₄)) * (Real.sqrt x)⁻¹ := by
      ext x; ring
    rw [heq]
    simpa only [mul_zero, add_zero] using (hlog.const_mul (2 * C₁ * 4)).add
      (hinv.const_mul (2 * (C₁ * 4 + C₂ * 2 + C₃ * 2 + C₄)))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim.eventually (Iio_mem_nhds zero_lt_one))
  obtain ⟨T, hT1, hTN⟩ : ∃ T : ℕ, 1 ≤ T ∧ N ≤ (T : ℝ) :=
    ⟨Nat.ceil (max N 1),
      by exact_mod_cast (le_max_right N 1).trans (Nat.le_ceil _),
      (le_max_left N 1).trans (Nat.le_ceil _)⟩
  exact ⟨T, hT1, hN (T : ℝ) hTN⟩

end InternalHelpers

section CounterexamplesAndWitness

/-- Uniform Bernoulli probability measure on `Bool` used in Section 4.3 counterexamples and
witnesses. -/
noncomputable def boolUniformMeasure : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

/-- Definitional unfolding of `boolUniformMeasure`. -/
theorem boolUniformMeasure_def :
    boolUniformMeasure =
      (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false := by rfl

/-- `boolUniformMeasure` is a probability measure on `Bool`. -/
theorem isProbabilityMeasure_boolUniformMeasure : IsProbabilityMeasure boolUniformMeasure :=
  ⟨by simp [boolUniformMeasure, ENNReal.inv_two_add_inv_two]⟩

/-- Uniform product probability measure on `Bool × Bool` for the non-convex stochastic witness. -/
noncomputable def boolPairUniformMeasure : Measure (Bool × Bool) :=
  boolUniformMeasure.prod boolUniformMeasure

/-- `boolPairUniformMeasure` is a probability measure on `Bool × Bool`. -/
theorem isProbabilityMeasure_boolPairUniformMeasure :
    IsProbabilityMeasure boolPairUniformMeasure := by
  have : IsProbabilityMeasure boolUniformMeasure := isProbabilityMeasure_boolUniformMeasure
  unfold boolPairUniformMeasure; infer_instance

/-- Non-negative `2`-smooth non-convex test objective
`J(θ₀, θ₁) = 1 - cos θ₀ + (1 / 2) sin² θ₁` on `EuclideanSpace ℝ (Fin 2 × Fin 1)`. -/
noncomputable def trigCounterexampleObj (θ : EuclideanSpace ℝ (Fin 2 × Fin 1)) : ℝ :=
  1 - Real.cos (θ (0, 0)) + (1 / 2 : ℝ) * Real.sin (θ (1, 0)) ^ 2

/-- Definitional unfolding of `trigCounterexampleObj`. -/
theorem trigCounterexampleObj_def :
    trigCounterexampleObj = fun θ : EuclideanSpace ℝ (Fin 2 × Fin 1) ↦
      1 - Real.cos (θ (0, 0)) + (1 / 2 : ℝ) * Real.sin (θ (1, 0)) ^ 2 := by rfl

/-- Pointwise evaluation of `trigCounterexampleObj`. -/
@[simp] theorem trigCounterexampleObj_apply (θ : EuclideanSpace ℝ (Fin 2 × Fin 1)) :
    trigCounterexampleObj θ =
      1 - Real.cos (θ (0, 0)) + (1 / 2 : ℝ) * Real.sin (θ (1, 0)) ^ 2 := by rfl

/-- Gradient `∇J(θ₀, θ₁) = (sin θ₀, sin θ₁ cos θ₁)` of `trigCounterexampleObj`. -/
noncomputable def trigCounterexampleGrad (θ : EuclideanSpace ℝ (Fin 2 × Fin 1)) :
    EuclideanSpace ℝ (Fin 2 × Fin 1) :=
  WithLp.toLp 2 fun ij : Fin 2 × Fin 1 ↦
    if ij.1 = 0 then Real.sin (θ (0, 0)) else Real.sin (θ (1, 0)) * Real.cos (θ (1, 0))

/-- Definitional unfolding of `trigCounterexampleGrad`. -/
theorem trigCounterexampleGrad_def :
    trigCounterexampleGrad = fun θ : EuclideanSpace ℝ (Fin 2 × Fin 1) ↦
      WithLp.toLp 2 fun ij : Fin 2 × Fin 1 ↦
        if ij.1 = 0 then Real.sin (θ (0, 0)) else Real.sin (θ (1, 0)) * Real.cos (θ (1, 0)) := by
  rfl

/-- Coordinatewise evaluation of `trigCounterexampleGrad`. -/
@[simp] theorem trigCounterexampleGrad_apply (θ : EuclideanSpace ℝ (Fin 2 × Fin 1))
    (ij : Fin 2 × Fin 1) :
    trigCounterexampleGrad θ ij =
      if ij.1 = 0 then Real.sin (θ (0, 0)) else Real.sin (θ (1, 0)) * Real.cos (θ (1, 0)) := by
  rfl

private noncomputable def finTwoOneCoordCLM (j : Fin 2 × Fin 1) :
    EuclideanSpace ℝ (Fin 2 × Fin 1) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ z j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma finTwoOneCoordCLM_apply (j : Fin 2 × Fin 1) (z : EuclideanSpace ℝ (Fin 2 × Fin 1)) :
    finTwoOneCoordCLM j z = z j := rfl

private lemma two_pi_trig_prod_props :
    (∀ x : EuclideanSpace ℝ (Fin 2 × Fin 1), 0 ≤ trigCounterexampleObj x) ∧
      HasLipschitzGrad 2 trigCounterexampleObj trigCounterexampleGrad := by
  refine ⟨fun x ↦ ?_, zero_le_two, fun x ↦ ?_, fun x y ↦ ?_⟩
  · simp only [trigCounterexampleObj_apply]
    linarith [Real.cos_le_one (x (0, 0)), sq_nonneg (Real.sin (x (1, 0)))]
  · have h0 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2 × Fin 1) ↦ 1 - Real.cos (z (0, 0)))
        (Real.sin (x (0, 0)) • finTwoOneCoordCLM (0, 0)) x := by
      have hderiv : HasDerivAt (fun u : ℝ ↦ 1 - Real.cos u) (Real.sin (x (0, 0))) (x (0, 0)) := by
        convert (hasDerivAt_const (x (0, 0)) (1 : ℝ)).sub (Real.hasDerivAt_cos (x (0, 0))) using 1
        ring
      exact hderiv.comp_hasFDerivAt
        (f := fun z : EuclideanSpace ℝ (Fin 2 × Fin 1) ↦ z (0, 0)) x
        (finTwoOneCoordCLM (0, 0)).hasFDerivAt
    have h1 : HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin 2 × Fin 1) ↦ (1 / 2 : ℝ) * Real.sin (z (1, 0)) ^ 2)
        ((Real.sin (x (1, 0)) * Real.cos (x (1, 0))) • finTwoOneCoordCLM (1, 0)) x := by
      have hderiv : HasDerivAt (fun u : ℝ ↦ (1 / 2 : ℝ) * Real.sin u ^ 2)
          (Real.sin (x (1, 0)) * Real.cos (x (1, 0))) (x (1, 0)) := by
        convert ((Real.hasDerivAt_sin (x (1, 0))).pow 2).const_mul (1 / 2 : ℝ) using 1
        ring
      exact hderiv.comp_hasFDerivAt
        (f := fun z : EuclideanSpace ℝ (Fin 2 × Fin 1) ↦ z (1, 0)) x
        (finTwoOneCoordCLM (1, 0)).hasFDerivAt
    have hadd : trigCounterexampleObj =
        (fun z : EuclideanSpace ℝ (Fin 2 × Fin 1) ↦ 1 - Real.cos (z (0, 0))) +
          fun z ↦ (1 / 2 : ℝ) * Real.sin (z (1, 0)) ^ 2 := by
      ext z; rfl
    rw [hadd]
    convert h0.add h1 using 1
    ext v
    rw [innerSL_apply_apply, PiLp.inner_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp [trigCounterexampleGrad, finTwoOneCoordCLM_apply]
    ring
  · have hsin0 : (Real.sin (x (0, 0)) - Real.sin (y (0, 0))) ^ 2 ≤
        (x (0, 0) - y (0, 0)) ^ 2 := by
      have hlip := Real.lipschitzWith_sin.dist_le_mul (x (0, 0)) (y (0, 0))
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hlip
      exact sq_le_sq.mpr hlip
    have hsin1 : (Real.sin (x (1, 0)) * Real.cos (x (1, 0)) -
        Real.sin (y (1, 0)) * Real.cos (y (1, 0))) ^ 2 ≤ (x (1, 0) - y (1, 0)) ^ 2 := by
      have hlip := Real.lipschitzWith_sin.dist_le_mul (2 * x (1, 0)) (2 * y (1, 0))
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hlip
      have hsc : ∀ u : ℝ, Real.sin u * Real.cos u = Real.sin (2 * u) / 2 := fun u ↦ by
        rw [Real.sin_two_mul]; ring
      rw [hsc, hsc, ← sub_div, div_pow]
      have hsq : (Real.sin (2 * x (1, 0)) - Real.sin (2 * y (1, 0))) ^ 2 ≤
          (2 * x (1, 0) - 2 * y (1, 0)) ^ 2 := sq_le_sq.mpr hlip
      linarith
    have hsq : ‖trigCounterexampleGrad x - trigCounterexampleGrad y‖ ^ 2 ≤ (2 * ‖x - y‖) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two, mul_pow,
        EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, PiLp.sub_apply,
        trigCounterexampleGrad_apply, Fin.isValue, ↓reduceIte, one_ne_zero]
      have hnonneg : 0 ≤ (x (0, 0) - y (0, 0)) ^ 2 + (x (1, 0) - y (1, 0)) ^ 2 := by positivity
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma two_pi_trig_grad_const_inf {θ : ℕ → Bool → EuclideanSpace ℝ (Fin 2 × Fin 1)}
    (hconst : ∀ t ω, θ t ω = WithLp.toLp 2 fun ij : Fin 2 × Fin 1 ↦
      if ij.1 = 0 then Real.pi / 2 else 0)
    (T : ℕ) (hT : 1 ≤ T) :
    (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
      (fun t ↦ ∫ ω, ‖trigCounterexampleGrad (θ t ω)‖ ^ 2 ∂boolUniformMeasure) = 1 := by
  have hconst_t : ∀ t ∈ Finset.Icc 1 T,
      ∫ ω, ‖trigCounterexampleGrad (θ t ω)‖ ^ 2 ∂boolUniformMeasure = 1 := by
    intro t _
    have hn : ∀ ω : Bool, ‖trigCounterexampleGrad (θ t ω)‖ ^ 2 = 1 := fun ω ↦ by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Fin.sum_univ_two]
      simp [trigCounterexampleGrad_apply, hconst t ω, Real.sin_pi_div_two]
    simp_rw [hn]
    rw [boolUniformMeasure_def]
    exact (bool_uniform_integral (fun _ ↦ 1)).trans (by norm_num)
  refine le_antisymm ((Finset.inf'_le _ (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩)).trans_eq
    (hconst_t 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT⟩))) ?_
  exact (Finset.le_inf'_iff _ _).mpr fun t ht ↦ (hconst_t t ht).ge

private lemma efficientFIM_finTwo_diag_bds
    (H : Matrix (Fin 2) (Fin 2) ℝ) (S : Matrix (Fin 1) (Fin 1) ℝ) :
    let F_D : EuclideanSpace ℝ (Fin 2 × Fin 1) := WithLp.toLp 2 (efficientFIM H S (1 / 2)).diag
    ∀ ij : Fin 2 × Fin 1, (1 / 2 : ℝ) ≤ F_D ij ∧ F_D ij < 2 := fun ij ↦ by
  have hmem := efficientFIM_diag_mem_Icc H S (1 / 2) ij
  exact ⟨by simpa only [WithLp.ofLp_toLp, Matrix.diag_apply] using hmem.1,
    (by simpa only [WithLp.ofLp_toLp, Matrix.diag_apply] using hmem.2 :
      (WithLp.toLp 2 (efficientFIM H S (1 / 2)).diag) ij ≤ 1 + 1 / 2).trans_lt (by norm_num)⟩

private lemma trig_grad_at_pi_div_two
    {θ : ℕ → Bool → EuclideanSpace ℝ (Fin 2 × Fin 1)}
    (hconst : ∀ t ω, θ t ω = WithLp.toLp 2 fun ij : Fin 2 × Fin 1 ↦
      if ij.1 = 0 then Real.pi / 2 else 0) (t : ℕ) (ω : Bool) :
    trigCounterexampleGrad (θ t ω) =
      WithLp.toLp 2 fun ij : Fin 2 × Fin 1 ↦ if ij.1 = 0 then 1 else 0 := by
  ext ⟨i, j⟩; fin_cases j; rw [hconst t ω]
  fin_cases i <;> simp [trigCounterexampleGrad_apply, Real.sin_pi_div_two]

/-- Counterexample refuting Proposition 4.3.2 when `β = 1` (permitted by `β^{(t)} ≤ β ≤ 1` in
`Chapter_4.tex` line 101 & `Appendix_A.tex` line 103): on `m = Fin 2, n = Fin 1` (`d = 2`),
`Ω = Bool` with uniform Bernoulli measure, `J(θ₀, θ₁) = 1 - cos θ₀ + (1/2) sin² θ₁` (`≥ 0`,
`2`-smooth), AdaFisher preconditioner `efficientFIM H S (1/2)` (`1/2 ≤ F_D ≤ 3/2 < 2 = L`),
`η₀ = 1`, `η t = 1 / √t`, `lamGrad = 2`, zero noise, and `β t = 1`, starting from
`θ₀ = (π / 2, 0)` gives `θ t ω = (π / 2, 0)` and `‖∇J(θ t ω)‖² = 1` for all `t`, violating the
`O((1 + log T)/√T)` bound for every choice of constants `C₁, C₂, C₃, C₄`. -/
theorem prop_nonconvex_beta_eq_one_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let F_D : EuclideanSpace ℝ (Fin 2 × Fin 1) := WithLp.toLp 2 (efficientFIM H S (1 / 2)).diag
    let η : ℕ → ℝ := fun t ↦ (1 : ℝ) / Real.sqrt (t : ℝ)
    let β : ℕ → ℝ := fun _ ↦ 1
    let θ₀ : Bool → EuclideanSpace ℝ (Fin 2 × Fin 1) := fun _ ↦
      WithLp.toLp 2 fun ij : Fin 2 × Fin 1 ↦ if ij.1 = 0 then Real.pi / 2 else 0
    let g : ℕ → Bool → EuclideanSpace ℝ (Fin 2 × Fin 1) := fun _ _ ↦
      WithLp.toLp 2 fun ij : Fin 2 × Fin 1 ↦ if ij.1 = 0 then 1 else 0
    let θ := Optimization.diagPrecondIter η β g (fun _ _ ↦ F_D) θ₀
    (∀ x : EuclideanSpace ℝ (Fin 2 × Fin 1), 0 ≤ trigCounterexampleObj x) ∧
      HasLipschitzGrad 2 trigCounterexampleObj trigCounterexampleGrad ∧
      (∀ ij : Fin 2 × Fin 1, (1 / 2 : ℝ) ≤ F_D ij ∧ F_D ij < 2) ∧
      (∀ t : ℕ, 2 ≤ t → ∀ (_ : Bool) ij, F_D ij / η (t - 1) ≤ F_D ij / η t) ∧
      (∀ t : ℕ, 1 ≤ t → ∀ ω, ‖g t ω‖ ≤ 2 ∧ ‖trigCounterexampleGrad (θ t ω)‖ ≤ 2) ∧
      (∀ t : ℕ, 1 ≤ t → ∀ ω, g t ω = trigCounterexampleGrad (θ t ω)) ∧
      (∀ C₁ C₂ C₃ C₄ : ℝ, ∃ T : ℕ, ∃ hT : 1 ≤ T,
        ((2 : ℝ) / Real.sqrt (T : ℝ)) *
          (C₁ * 1 ^ 2 * 2 ^ 2 * (1 + Real.log (T : ℝ)) +
            C₂ * 2 * 1 + C₃ * 2 * 1 ^ 2 + C₄) <
          (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
            (fun t ↦ ∫ ω, ‖trigCounterexampleGrad (θ t ω)‖ ^ 2 ∂boolUniformMeasure)) := by
  intro H S F_D η β θ₀ g θ
  obtain ⟨hJ0, hsm⟩ := two_pi_trig_prod_props
  have hm0 : ∀ t ω, Optimization.adamMomentumSeq β g t ω = 0 := fun t ω ↦ by
    induction t with
    | zero => rw [Optimization.adamMomentumSeq_zero]
    | succ t ih => simp [Optimization.adamMomentumSeq_succ, β, ih]
  have hθ_const : ∀ t ω, θ t ω = θ₀ ω := fun t ω ↦ by
    induction t with
    | zero => dsimp only [θ]; rw [Optimization.diagPrecondIter_zero]
    | succ t ih =>
      ext ij
      simp [θ, Optimization.diagPrecondIter_succ, Optimization.diagPrecondStep_apply, hm0, ih]
  have hgrad_θ : ∀ t ω, trigCounterexampleGrad (θ t ω) = g t ω := fun t ω ↦
    trig_grad_at_pi_div_two hθ_const t ω
  have hFD_bds := efficientFIM_finTwo_diag_bds H S
  refine ⟨hJ0, hsm, hFD_bds, fun t ht _ ij ↦ ?_, fun t _ ω ↦ ?_,
    fun t _ ω ↦ (hgrad_θ t ω).symm, fun C₁ C₂ C₃ C₄ ↦ ?_⟩
  · have hpos := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (hFD_bds ij).1
    have hsq : Real.sqrt ((t - 1 : ℕ) : ℝ) ≤ Real.sqrt (t : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : t - 1 ≤ t))
    simp only [η, div_div_eq_mul_div, div_one]
    exact mul_le_mul_of_nonneg_left hsq hpos.le
  · have hgn : ‖g t ω‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type,
        Fin.sum_univ_two]
      simp [g]
    exact ⟨by linarith, by rw [hgrad_θ t ω, hgn]; norm_num⟩
  · obtain ⟨T, hT, hdec⟩ := exists_nat_decay_lt C₁ C₂ C₃ C₄
    exact ⟨T, hT, by rwa [two_pi_trig_grad_const_inf hθ_const T hT]⟩

/-- Auxiliary stall boundary check showing `η > 0` is necessary in Proposition 4.3.2: at
`η₀ = 0` (where `F_D / η` in `hmono` would degenerate, complementing
`prop_nonconvex_beta_eq_one_counterexample`), `θ^{(t)} = (π / 2, 0)` stalls with
`‖∇J(θ^{(t)})‖₂² = 1` for all `t`, violating `O((1 + log T)/√T)` decay. -/
theorem prop_nonconvex_eta_zero_counterexample :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let S : Matrix (Fin 1) (Fin 1) ℝ := 1
    let F_D : EuclideanSpace ℝ (Fin 2 × Fin 1) := WithLp.toLp 2 (efficientFIM H S (1 / 2)).diag
    let η : ℕ → ℝ := fun _ ↦ 0
    let β : ℕ → ℝ := fun _ ↦ 1 / 2
    let θ₀ : Bool → EuclideanSpace ℝ (Fin 2 × Fin 1) := fun _ ↦
      WithLp.toLp 2 fun ij : Fin 2 × Fin 1 ↦ if ij.1 = 0 then Real.pi / 2 else 0
    let g : ℕ → Bool → EuclideanSpace ℝ (Fin 2 × Fin 1) := fun _ _ ↦
      WithLp.toLp 2 fun ij : Fin 2 × Fin 1 ↦ if ij.1 = 0 then 1 else 0
    let θ := Optimization.diagPrecondIter η β g (fun _ _ ↦ F_D) θ₀
    (∀ x : EuclideanSpace ℝ (Fin 2 × Fin 1), 0 ≤ trigCounterexampleObj x) ∧
      (∀ ij : Fin 2 × Fin 1, (1 / 2 : ℝ) ≤ F_D ij ∧ F_D ij < 2) ∧
      (∀ t : ℕ, 1 ≤ t → ∀ ω, g t ω = trigCounterexampleGrad (θ t ω)) ∧
      (∀ T : ℕ, (hT : 1 ≤ T) →
        (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
          (fun t ↦ ∫ ω, ‖trigCounterexampleGrad (θ t ω)‖ ^ 2 ∂boolUniformMeasure) = 1) ∧
      (∀ C₁ C₂ C₃ C₄ : ℝ, ∃ T : ℕ, ∃ hT : 1 ≤ T,
        ((2 : ℝ) / Real.sqrt (T : ℝ)) *
          (C₁ * 1 ^ 2 * 2 ^ 2 * (1 + Real.log (T : ℝ)) +
            C₂ * 2 * 1 + C₃ * 2 * 1 ^ 2 + C₄) <
          (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
            (fun t ↦ ∫ ω, ‖trigCounterexampleGrad (θ t ω)‖ ^ 2 ∂boolUniformMeasure)) := by
  intro H S F_D η β θ₀ g θ
  obtain ⟨hJ0, -⟩ := two_pi_trig_prod_props
  have hθ_const : ∀ t ω, θ t ω = θ₀ ω := fun t ω ↦ by
    induction t with
    | zero => dsimp only [θ]; rw [Optimization.diagPrecondIter_zero]
    | succ t ih =>
      ext ij
      simp [θ, Optimization.diagPrecondIter_succ, Optimization.diagPrecondStep_apply, η, ih]
  have hgrad_θ : ∀ t ω, trigCounterexampleGrad (θ t ω) = g t ω := fun t ω ↦
    trig_grad_at_pi_div_two hθ_const t ω
  have hFD_bds := efficientFIM_finTwo_diag_bds H S
  have hinf1 := two_pi_trig_grad_const_inf hθ_const
  refine ⟨hJ0, hFD_bds, fun t _ ω ↦ (hgrad_θ t ω).symm, hinf1, fun C₁ C₂ C₃ C₄ ↦ ?_⟩
  obtain ⟨T, hT, hdec⟩ := exists_nat_decay_lt C₁ C₂ C₃ C₄
  exact ⟨T, hT, by rwa [hinf1 T hT]⟩

/-- Smooth bounded-below `5`-smooth non-convex objective on `EuclideanSpace ℝ (Fin 2 × Fin 2)`. -/
noncomputable def nonConvexProdObj (θ : EuclideanSpace ℝ (Fin 2 × Fin 2)) : ℝ :=
  5 * (1 - Real.cos (θ (0, 0))) + 5 * (1 - Real.cos (θ (1, 1)))

/-- Gradient `∇J` of `nonConvexProdObj`. -/
noncomputable def nonConvexProdGrad (θ : EuclideanSpace ℝ (Fin 2 × Fin 2)) :
    EuclideanSpace ℝ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 fun ij : Fin 2 × Fin 2 ↦
    if ij = (0, 0) ∨ ij = (1, 1) then 5 * Real.sin (θ ij) else 0

/-- Independent two-stage Rademacher gradient noise on `Bool × Bool` (driven by `ω.1` at `t = 1`
and `ω.2` at `t = 2`). -/
noncomputable def nonConvexProdNoise (t : ℕ) (ω : Bool × Bool) :
    EuclideanSpace ℝ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 fun ij : Fin 2 × Fin 2 ↦
    if ij = (0, 0) then
      if t = 1 then (if ω.1 then (1 : ℝ) else -1)
      else if t = 2 then (if ω.2 then (1 : ℝ) else -1)
      else 0
    else 0

/-- Non-scalar `2 × 2` activation Kronecker factor `H_{t,ω}` varying across `t` and `ω.1`. -/
noncomputable def witnessH (t : ℕ) (ω : Bool × Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (if t = 0 then ![1, 2]
    else if t = 1 then (if ω.1 then ![1, 2] else ![2, 1])
    else (if ω.1 then ![2, 1] else ![1, 2]))

/-- Non-scalar `2 × 2` sensitivity Kronecker factor `S_{t,ω}` varying across `t` and `ω.1`. -/
noncomputable def witnessS (t : ℕ) (ω : Bool × Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal (if t = 0 then ![1, 2]
    else if t = 1 then (if ω.1 then ![1, 3] else ![3, 1])
    else ![1, 3])

/-- Diagonal efficient FIM vector `F_D(t, ω)` for `(witnessH, witnessS)` with `lamReg = 3`. -/
noncomputable def witnessFD (t : ℕ) (ω : Bool × Bool) : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 (efficientFIM (witnessH t ω) (witnessS t ω) 3).diag

/-- Initial point `e_{(0,0)}` for the stochastic witness trajectory. -/
noncomputable def witnessTheta0 : EuclideanSpace ℝ (Fin 2 × Fin 2) :=
  WithLp.toLp 2 fun ij : Fin 2 × Fin 2 ↦ if ij = (0, 0) then 1 else 0

/-- Coupled parameter-momentum state recurrence for the `Fin 2 × Fin 2` over `Bool × Bool` witness
parameterized by effective step sequence `η_eff`. -/
noncomputable def witnessState (η_eff : ℕ → ℝ) :
    ℕ → Bool × Bool → EuclideanSpace ℝ (Fin 2 × Fin 2) × EuclideanSpace ℝ (Fin 2 × Fin 2)
  | 0, _ => (witnessTheta0, 0)
  | t + 1, ω =>
    let prev := witnessState η_eff t ω
    let θ_next := Optimization.diagPrecondStep (η_eff t) prev.2 (witnessFD t ω) prev.1
    let g_next := nonConvexProdGrad θ_next + nonConvexProdNoise (t + 1) ω
    (θ_next, (1 / 2 : ℝ) • prev.2 + (1 - 1 / 2 : ℝ) • g_next)

/-- Stochastic gradient sequence `∇J(θ_t) + noise_t` generated by `witnessState`. -/
noncomputable def witnessGrad (η_eff : ℕ → ℝ) (t : ℕ) (ω : Bool × Bool) :
    EuclideanSpace ℝ (Fin 2 × Fin 2) :=
  nonConvexProdGrad (witnessState η_eff t ω).1 + nonConvexProdNoise t ω

/-- Preconditioned iterate trajectory generated by `witnessGrad` and `witnessFD`. -/
noncomputable def witnessTheta (η_eff : ℕ → ℝ) :
    ℕ → Bool × Bool → EuclideanSpace ℝ (Fin 2 × Fin 2) :=
  Optimization.diagPrecondIter η_eff (fun _ ↦ 1 / 2) (witnessGrad η_eff) witnessFD
    (fun _ ↦ witnessTheta0)

private noncomputable def finTwoTwoCoordCLM (j : Fin 2 × Fin 2) :
    EuclideanSpace ℝ (Fin 2 × Fin 2) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ z j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma nonConvexProdObj_props :
    (∀ x : EuclideanSpace ℝ (Fin 2 × Fin 2), 0 ≤ nonConvexProdObj x) ∧
      HasLipschitzGrad 5 nonConvexProdObj nonConvexProdGrad ∧
      (∀ x : EuclideanSpace ℝ (Fin 2 × Fin 2), ‖nonConvexProdGrad x‖ ≤ 8) := by
  refine ⟨fun x ↦ ?_, ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩, fun x ↦ ?_⟩
  · simp only [nonConvexProdObj]
    linarith [Real.cos_le_one (x (0, 0)), Real.cos_le_one (x (1, 1))]
  · have mkDeriv : ∀ j : Fin 2 × Fin 2, HasFDerivAt
        (fun z : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ 5 * (1 - Real.cos (z j)))
        ((5 * Real.sin (x j)) • finTwoTwoCoordCLM j) x := fun j ↦ by
      have hd : HasDerivAt (fun u : ℝ ↦ 5 * (1 - Real.cos u)) (5 * Real.sin (x j)) (x j) := by
        convert ((hasDerivAt_const (x j) (1 : ℝ)).sub (Real.hasDerivAt_cos (x j))).const_mul
          (5 : ℝ) using 1; ring
      exact hd.comp_hasFDerivAt (f := fun z : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ z j) x
        (finTwoTwoCoordCLM j).hasFDerivAt
    have hadd : nonConvexProdObj = (fun z ↦ 5 * (1 - Real.cos (z (0, 0)))) +
        fun z ↦ 5 * (1 - Real.cos (z (1, 1))) := by ext z; rfl
    have hclm : ∀ j v, finTwoTwoCoordCLM j v = v j := fun _ _ ↦ rfl
    rw [hadd]
    convert (mkDeriv (0, 0)).add (mkDeriv (1, 1)) using 1
    ext v
    rw [innerSL_apply_apply, PiLp.inner_apply, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, nonConvexProdGrad, add_apply, smul_apply, smul_eq_mul, hclm,
      RCLike.inner_apply, conj_trivial]
    simp only [Prod.mk.injEq, Fin.isValue, one_ne_zero, zero_ne_one, and_true, and_false,
      or_self, ↓reduceIte, mul_zero, add_zero, zero_add, or_false, or_true]
    ring
  · have hsin : ∀ j : Fin 2 × Fin 2,
        (5 * Real.sin (x j) - 5 * Real.sin (y j)) ^ 2 ≤ 25 * (x j - y j) ^ 2 := fun j ↦ by
      have hlip := Real.lipschitzWith_sin.dist_le_mul (x j) (y j)
      rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hlip
      have hsq : (Real.sin (x j) - Real.sin (y j)) ^ 2 ≤ (x j - y j) ^ 2 := sq_le_sq.mpr hlip
      linarith [show (5 * Real.sin (x j) - 5 * Real.sin (y j)) ^ 2 =
        25 * (Real.sin (x j) - Real.sin (y j)) ^ 2 by ring]
    have hsq : ‖nonConvexProdGrad x - nonConvexProdGrad y‖ ^ 2 ≤ (5 * ‖x - y‖) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, mul_pow,
        EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, PiLp.sub_apply, nonConvexProdGrad, Fin.isValue,
        Prod.mk.injEq, one_ne_zero, zero_ne_one, and_true, and_false,
        or_self, ↓reduceIte, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
        add_zero, zero_add, or_false, or_true]
      have h00 := hsin (0, 0); have h11 := hsin (1, 1)
      have hnn : 0 ≤ (x (0, 1) - y (0, 1)) ^ 2 + (x (1, 0) - y (1, 0)) ^ 2 := by positivity
      nlinarith
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  · have hsq : ‖nonConvexProdGrad x‖ ^ 2 ≤ 8 ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, nonConvexProdGrad, Prod.mk.injEq, Fin.isValue, one_ne_zero,
        zero_ne_one, and_true, and_false, or_self, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero, zero_add, or_false, or_true]
      have hs0 := Real.sin_sq_le_one (x (0, 0))
      have hs1 := Real.sin_sq_le_one (x (1, 1))
      nlinarith
    nlinarith [norm_nonneg (nonConvexProdGrad x)]

private lemma minMaxDiag_diag_finTwo {a b : ℝ} (hab : a < b) :
    minMaxDiag (Matrix.diagonal ![a, b]) 0 0 = 0 ∧
      minMaxDiag (Matrix.diagonal ![a, b]) 1 1 = 1 ∧
      minMaxDiag (Matrix.diagonal ![b, a]) 0 0 = 1 ∧
      minMaxDiag (Matrix.diagonal ![b, a]) 1 1 = 0 := by
  let M₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![a, b]
  let M₂ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![b, a]
  have h1_min : diagMin M₁ = a := le_antisymm (by simpa [M₁] using diagMin_le M₁ 0)
    ((le_diagMin_iff M₁ a).mpr fun i ↦ by fin_cases i <;> simp [M₁, hab.le])
  have h1_max : diagMax M₁ = b := le_antisymm
    ((diagMax_le_iff M₁ b).mpr fun i ↦ by fin_cases i <;> simp [M₁, hab.le])
    (by simpa [M₁] using le_diagMax M₁ 1)
  have h2_min : diagMin M₂ = a := le_antisymm (by simpa [M₂] using diagMin_le M₂ 1)
    ((le_diagMin_iff M₂ a).mpr fun i ↦ by fin_cases i <;> simp [M₂, hab.le])
  have h2_max : diagMax M₂ = b := le_antisymm
    ((diagMax_le_iff M₂ b).mpr fun i ↦ by fin_cases i <;> simp [M₂, hab.le])
    (by simpa [M₂] using le_diagMax M₂ 0)
  have hne : b - a ≠ 0 := sub_ne_zero.mpr hab.ne'
  simp only [minMaxDiag_apply, ↓reduceIte, h1_min, h1_max, h2_min, h2_max, M₁, M₂]
  simp [hne]

private lemma witness_FD_facts :
    let η : ℕ → ℝ := fun t ↦ (1 / 2 : ℝ) / Real.sqrt (t : ℝ)
    witnessFD 1 (true, false) (1, 1) = 4 ∧
      witnessFD 1 (false, false) (1, 1) = 3 ∧
      witnessFD 1 (true, false) (0, 0) = 3 ∧
      witnessFD 1 (false, false) (0, 0) = 4 ∧
      witnessFD 2 (true, false) (1, 1) = 3 ∧
      witnessFD 2 (true, false) (0, 0) = 3 ∧
      (∀ t : ℕ, 2 ≤ t → ∀ ω ij, witnessFD (t - 1) ω ij / η (t - 1) ≤ witnessFD t ω ij / η t) := by
  intro η
  have h12 := minMaxDiag_diag_finTwo (by norm_num : (1 : ℝ) < 2)
  have h13 := minMaxDiag_diag_finTwo (by norm_num : (1 : ℝ) < 3)
  have evalFD : ∀ t ω ij,
      witnessFD t ω ij =
        minMaxDiag (witnessH t ω) ij.1 ij.1 * minMaxDiag (witnessS t ω) ij.2 ij.2 + 3 :=
    fun t ω ij ↦ by simp [witnessFD, efficientFIM_apply]
  have hH1t : witnessH 1 (true, false) = Matrix.diagonal ![1, 2] := by simp [witnessH]
  have hS1t : witnessS 1 (true, false) = Matrix.diagonal ![1, 3] := by simp [witnessS]
  have hH1f : witnessH 1 (false, false) = Matrix.diagonal ![2, 1] := by simp [witnessH]
  have hS1f : witnessS 1 (false, false) = Matrix.diagonal ![3, 1] := by simp [witnessS]
  have hH2t : witnessH 2 (true, false) = Matrix.diagonal ![2, 1] := by simp [witnessH]
  have hS2t : witnessS 2 (true, false) = Matrix.diagonal ![1, 3] := by simp [witnessS]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun t ht ω ij ↦ ?_⟩
  · rw [evalFD, hH1t, hS1t, h12.2.1, h13.2.1]; norm_num
  · rw [evalFD, hH1f, hS1f, h12.2.2.2, h13.2.2.2]; norm_num
  · rw [evalFD, hH1t, hS1t, h12.1, h13.1]; norm_num
  · rw [evalFD, hH1f, hS1f, h12.2.2.1, h13.2.2.1]; norm_num
  · rw [evalFD, hH2t, hS2t, h12.2.2.2, h13.2.1]; norm_num
  · rw [evalFD, hH2t, hS2t, h12.2.2.1, h13.1]; norm_num
  · have hlo : ∀ s ω' ij', 3 ≤ witnessFD s ω' ij' := fun s ω' ij' ↦ by
      simpa [witnessFD] using
        (efficientFIM_diag_mem_Icc (witnessH s ω') (witnessS s ω') 3 ij').1
    have hhi : ∀ s ω' ij', witnessFD s ω' ij' ≤ 4 := fun s ω' ij' ↦ by
      simpa [witnessFD] using
        (efficientFIM_diag_mem_Icc (witnessH s ω') (witnessS s ω') 3 ij').2.trans_eq (by norm_num)
    rcases eq_or_lt_of_le ht with rfl | ht3
    · have hsq2 : (4 : ℝ) ≤ 3 * Real.sqrt 2 := by
        nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]
      rw [show witnessFD (2 - 1) ω ij / η (2 - 1) = 2 * witnessFD 1 ω ij by
        dsimp only [η]; simp only [Nat.add_one_sub_one, Nat.cast_one, Real.sqrt_one]; ring]
      rw [show witnessFD 2 ω ij / η 2 = 2 * witnessFD 2 ω ij * Real.sqrt 2 by
        dsimp only [η]; simp only [Nat.cast_ofNat, div_div_eq_mul_div]; ring]
      nlinarith [hhi 1 ω ij, hlo 2 ω ij, Real.sqrt_nonneg 2]
    · have hHt : witnessH (t - 1) ω = witnessH t ω := by
        simp [witnessH, show t - 1 ≠ 0 by omega, show t - 1 ≠ 1 by omega,
          show t ≠ 0 by omega, show t ≠ 1 by omega]
      have hSt : witnessS (t - 1) ω = witnessS t ω := by
        simp [witnessS, show t - 1 ≠ 0 by omega, show t - 1 ≠ 1 by omega,
          show t ≠ 0 by omega, show t ≠ 1 by omega]
      have hFeq : witnessFD (t - 1) ω ij = witnessFD t ω ij := by simp [witnessFD, hHt, hSt]
      have hsq : Real.sqrt ((t - 1 : ℕ) : ℝ) ≤ Real.sqrt (t : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast (by omega : t - 1 ≤ t))
      rw [show witnessFD (t - 1) ω ij / η (t - 1) =
          2 * witnessFD t ω ij * Real.sqrt ((t - 1 : ℕ) : ℝ) by
        dsimp only [η]; rw [hFeq, div_div_eq_mul_div]; ring]
      rw [show witnessFD t ω ij / η t = 2 * witnessFD t ω ij * Real.sqrt (t : ℝ) by
        dsimp only [η]; rw [div_div_eq_mul_div]; ring]
      exact mul_le_mul_of_nonneg_left hsq (by linarith [hlo t ω ij])

private lemma witnessState_succ (η_eff : ℕ → ℝ) (t : ℕ) (ω : Bool × Bool) :
    witnessState η_eff (t + 1) ω =
      let prev := witnessState η_eff t ω
      let θ_next := Optimization.diagPrecondStep (η_eff t) prev.2 (witnessFD t ω) prev.1
      (θ_next, (1 / 2 : ℝ) • prev.2 +
        (1 - 1 / 2 : ℝ) • (nonConvexProdGrad θ_next + nonConvexProdNoise (t + 1) ω)) := rfl

private lemma witness_run_properties (η_eff : ℕ → ℝ) (hη1 : 0 < η_eff 1) (hη2 : 0 < η_eff 2) :
    (∀ t ω, (witnessState η_eff t ω).1 = witnessTheta η_eff t ω ∧
        (witnessState η_eff t ω).2 =
          Optimization.adamMomentumSeq (fun _ ↦ 1 / 2) (witnessGrad η_eff) t ω) ∧
      witnessTheta η_eff 2 (true, false) (0, 0) ≠
        witnessTheta η_eff 2 (false, false) (0, 0) ∧
      witnessTheta η_eff 3 (true, true) (0, 0) ≠
        witnessTheta η_eff 3 (true, false) (0, 0) ∧
      witnessGrad η_eff 2 (true, true) -
        nonConvexProdGrad (witnessTheta η_eff 2 (true, true)) ≠ 0 ∧
      (∀ t : ℕ, 1 ≤ t → ∀ ω,
        ‖witnessGrad η_eff t ω‖ ≤ 9 ∧ ‖nonConvexProdGrad (witnessTheta η_eff t ω)‖ ≤ 9) ∧
      (∀ t : ℕ, 2 ≤ t → IndepFun (fun ω ↦ (witnessTheta η_eff t ω, witnessFD (t - 1) ω))
        (fun ω ↦ witnessGrad η_eff t ω - nonConvexProdGrad (witnessTheta η_eff t ω))
        boolPairUniformMeasure) ∧
      (∀ t : ℕ, 2 ≤ t → ∀ ij,
        ∫ ω, (witnessGrad η_eff t ω ij - nonConvexProdGrad (witnessTheta η_eff t ω) ij)
          ∂boolPairUniformMeasure = 0) := by
  have hprob_b : IsProbabilityMeasure boolUniformMeasure := isProbabilityMeasure_boolUniformMeasure
  have hprob_p : IsProbabilityMeasure boolPairUniformMeasure :=
    isProbabilityMeasure_boolPairUniformMeasure
  have hstate : ∀ t ω, (witnessState η_eff t ω).1 = witnessTheta η_eff t ω ∧
      (witnessState η_eff t ω).2 =
        Optimization.adamMomentumSeq (fun _ ↦ 1 / 2) (witnessGrad η_eff) t ω := fun t ω ↦ by
    induction t with
    | zero =>
      exact ⟨by rw [witnessTheta, Optimization.diagPrecondIter_zero]; rfl,
        by rw [Optimization.adamMomentumSeq_zero]; rfl⟩
    | succ t ih =>
      refine ⟨?_, ?_⟩
      · rw [witnessTheta, Optimization.diagPrecondIter_succ, ← witnessTheta, ← ih.1, ← ih.2]; rfl
      · rw [Optimization.adamMomentumSeq_succ, ← ih.2]; rfl
  have hFD_fst : ∀ s b₁ b₂, witnessFD s (b₁, b₂) = witnessFD s (b₁, false) := fun s b₁ b₂ ↦ by
    simp [witnessFD, witnessH, witnessS]
  have hstep1 : ∀ ω, witnessTheta η_eff 1 ω = witnessTheta0 ∧
      (witnessState η_eff 1 ω).2 (0, 0) =
        (1 / 2 : ℝ) * (5 * Real.sin 1 + (if ω.1 then 1 else -1)) := fun ω ↦ by
    have hθ1 : (witnessState η_eff 1 ω).1 = witnessTheta0 := by
      ext ij; rw [witnessState_succ]
      simp only [Optimization.diagPrecondStep_apply]
      change witnessTheta0 ij - η_eff 0 * (0 : EuclideanSpace ℝ (Fin 2 × Fin 2)) ij /
        witnessFD 0 ω ij = witnessTheta0 ij
      simp
    refine ⟨(hstate 1 ω).1.symm.trans hθ1, ?_⟩
    have hm0 : (witnessState η_eff 0 ω).2 = 0 := rfl
    have hgr0 : nonConvexProdGrad witnessTheta0 (0, 0) = 5 * Real.sin 1 := by
      simp [nonConvexProdGrad, witnessTheta0]
    have hnoi0 : nonConvexProdNoise 1 ω (0, 0) = if ω.1 then 1 else -1 := by
      simp [nonConvexProdNoise]
    change (1 / 2 : ℝ) * (witnessState η_eff 0 ω).2 (0, 0) + (1 - 1 / 2 : ℝ) *
        (nonConvexProdGrad (witnessState η_eff 1 ω).1 (0, 0) +
          nonConvexProdNoise 1 ω (0, 0)) = _
    rw [hθ1, hm0, hgr0, hnoi0, PiLp.zero_apply]; ring
  have hθ2_fst : ∀ b₁ b₂, witnessTheta η_eff 2 (b₁, b₂) = witnessTheta η_eff 2 (b₁, false) ∧
      (witnessState η_eff 2 (b₁, b₂)).1 = (witnessState η_eff 2 (b₁, false)).1 := fun b₁ b₂ ↦ by
    have hs1 : witnessState η_eff 1 (b₁, b₂) = witnessState η_eff 1 (b₁, false) := by
      rw [witnessState_succ η_eff 0, witnessState_succ η_eff 0]
      have hstp : Optimization.diagPrecondStep (η_eff 0) (witnessState η_eff 0 (b₁, b₂)).2
            (witnessFD 0 (b₁, b₂)) (witnessState η_eff 0 (b₁, b₂)).1 =
          Optimization.diagPrecondStep (η_eff 0) (witnessState η_eff 0 (b₁, false)).2
            (witnessFD 0 (b₁, false)) (witnessState η_eff 0 (b₁, false)).1 := by
        rw [hFD_fst]; rfl
      have hnoi : nonConvexProdNoise 1 (b₁, b₂) = nonConvexProdNoise 1 (b₁, false) := by
        ext ij; simp [nonConvexProdNoise]
      dsimp only []
      rw [hstp, hnoi]; rfl
    have hs2 : (witnessState η_eff 2 (b₁, b₂)).1 = (witnessState η_eff 2 (b₁, false)).1 := by
      rw [witnessState_succ η_eff 1, witnessState_succ η_eff 1]; dsimp only []; rw [hs1, hFD_fst]
    exact ⟨by rw [← (hstate 2 (b₁, b₂)).1, ← (hstate 2 (b₁, false)).1, hs2], hs2⟩
  obtain ⟨-, -, hFD1t, hFD1f, -, hFD2t0, _⟩ := witness_FD_facts
  have hθ2_ne : witnessTheta η_eff 2 (true, false) (0, 0) ≠
      witnessTheta η_eff 2 (false, false) (0, 0) := by
    have hθ2_eq : ∀ b : Bool, witnessTheta η_eff 2 (b, false) (0, 0) =
        1 - η_eff 1 * ((1 / 2 : ℝ) * (5 * Real.sin 1 + if b then 1 else -1)) /
          witnessFD 1 (b, false) (0, 0) := fun b ↦ by
      rw [← (hstate 2 (b, false)).1, witnessState_succ η_eff 1]
      dsimp only []; rw [Optimization.diagPrecondStep_apply, (hstate 1 (b, false)).1,
        (hstep1 (b, false)).1, (hstep1 (b, false)).2]
      simp [witnessTheta0]
    rw [hθ2_eq true, hθ2_eq false, hFD1t, hFD1f]
    have hsin1 : 0 < Real.sin 1 :=
      Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
    intro heq; simp only [↓reduceIte, Bool.false_eq_true] at heq
    nlinarith
  have hθ3_ne : witnessTheta η_eff 3 (true, true) (0, 0) ≠
      witnessTheta η_eff 3 (true, false) (0, 0) := by
    have hs1 : witnessState η_eff 1 (true, true) = witnessState η_eff 1 (true, false) := by
      rw [witnessState_succ η_eff 0, witnessState_succ η_eff 0]; dsimp only []
      have hnoi : nonConvexProdNoise 1 (true, true) = nonConvexProdNoise 1 (true, false) := by
        ext ij; simp [nonConvexProdNoise]
      rw [show witnessState η_eff 0 (true, true) = witnessState η_eff 0 (true, false) from rfl,
        hFD_fst, hnoi]
    have hs2_fst : (witnessState η_eff 2 (true, true)).1 =
        (witnessState η_eff 2 (true, false)).1 := (hθ2_fst true true).2
    have hm2_diff : (witnessState η_eff 2 (true, true)).2 (0, 0) -
        (witnessState η_eff 2 (true, false)).2 (0, 0) = 1 := by
      have hm1_eq : (witnessState η_eff 1 (true, true)).2 (0, 0) =
          (witnessState η_eff 1 (true, false)).2 (0, 0) := by rw [hs1]
      rw [witnessState_succ η_eff 1, witnessState_succ η_eff 1]; dsimp only []
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      have hs1_eq : Optimization.diagPrecondStep (η_eff 1) (witnessState η_eff 1 (true, true)).2
          (witnessFD 1 (true, true)) (witnessState η_eff 1 (true, true)).1 =
        Optimization.diagPrecondStep (η_eff 1) (witnessState η_eff 1 (true, false)).2
          (witnessFD 1 (true, false)) (witnessState η_eff 1 (true, false)).1 := hs2_fst
      rw [hm1_eq, hs1_eq]
      simp [nonConvexProdNoise]; ring
    have hFD2_val : witnessFD 2 (true, true) (0, 0) = 3 := by
      rw [hFD_fst]; exact hFD2t0
    have hFD2_eq : witnessFD 2 (true, true) (0, 0) = witnessFD 2 (true, false) (0, 0) := by
      rw [hFD_fst]
    rw [← (hstate 3 (true, true)).1, ← (hstate 3 (true, false)).1,
      witnessState_succ η_eff 2, witnessState_succ η_eff 2]
    dsimp only []; simp only [Optimization.diagPrecondStep_apply]
    rw [hs2_fst, ← hFD2_eq, hFD2_val]
    intro heq
    have hdiff : η_eff 2 *
        ((witnessState η_eff 2 (true, true)).2 (0, 0) -
          (witnessState η_eff 2 (true, false)).2 (0, 0)) / 3 = 0 := by linarith
    rw [hm2_diff, mul_one] at hdiff
    linarith
  have hg2_ne : witnessGrad η_eff 2 (true, true) -
      nonConvexProdGrad (witnessTheta η_eff 2 (true, true)) ≠ 0 := by
    intro heq
    have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2 × Fin 2) ↦ v (0, 0)) heq
    simp [witnessGrad, (hstate 2 (true, true)).1, nonConvexProdNoise] at h00
  obtain ⟨-, -, hgrad_bd⟩ := nonConvexProdObj_props
  have hbd : ∀ t : ℕ, 1 ≤ t → ∀ ω,
      ‖witnessGrad η_eff t ω‖ ≤ 9 ∧ ‖nonConvexProdGrad (witnessTheta η_eff t ω)‖ ≤ 9 :=
    fun t _ ω ↦ by
      have hgr := hgrad_bd (witnessState η_eff t ω).1
      have hnoi : ‖nonConvexProdNoise t ω‖ ≤ 1 := by
        have hsq : ‖nonConvexProdNoise t ω‖ ^ 2 ≤ 1 ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type]
          simp only [Fin.sum_univ_two, nonConvexProdNoise, Prod.mk.injEq, Fin.isValue,
            one_ne_zero, and_true, and_false, ↓reduceIte, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, add_zero]
          split_ifs <;> norm_num
        nlinarith [norm_nonneg (nonConvexProdNoise t ω)]
      exact ⟨(norm_add_le _ _).trans (by linarith),
        (hgrad_bd (witnessTheta η_eff t ω)).trans (by norm_num)⟩
  have hindep : ∀ t : ℕ, 2 ≤ t → IndepFun (fun ω ↦ (witnessTheta η_eff t ω, witnessFD (t - 1) ω))
      (fun ω ↦ witnessGrad η_eff t ω - nonConvexProdGrad (witnessTheta η_eff t ω))
      boolPairUniformMeasure := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht3
    · have hX : (fun ω : Bool × Bool ↦ (witnessTheta η_eff 2 ω, witnessFD 1 ω)) =
          fun ω ↦ (fun b ↦ (witnessTheta η_eff 2 (b, false), witnessFD 1 (b, false))) ω.1 := by
        funext ω; exact Prod.ext (hθ2_fst ω.1 ω.2).1 (hFD_fst 1 ω.1 ω.2)
      have hY : (fun ω : Bool × Bool ↦
            witnessGrad η_eff 2 ω - nonConvexProdGrad (witnessTheta η_eff 2 ω)) =
          fun ω ↦ (fun b ↦ nonConvexProdNoise 2 (false, b)) ω.2 := by
        funext ω; simp only [witnessGrad, (hstate 2 ω).1, add_sub_cancel_left]
        ext ij; simp [nonConvexProdNoise]
      rw [hX, hY]; dsimp only [boolPairUniformMeasure]
      exact ProbabilityTheory.indepFun_prod
        (X := fun b : Bool ↦ (witnessTheta η_eff 2 (b, false), witnessFD 1 (b, false)))
        (Y := fun b : Bool ↦ nonConvexProdNoise 2 (false, b))
        (μ := boolUniformMeasure) (ν := boolUniformMeasure)
        Measurable.of_discrete Measurable.of_discrete
    · have h0 : (fun ω : Bool × Bool ↦
          witnessGrad η_eff t ω - nonConvexProdGrad (witnessTheta η_eff t ω)) = fun _ ↦ 0 := by
        ext ω ij
        simp [witnessGrad, (hstate t ω).1, nonConvexProdNoise,
          show t ≠ 1 by omega, show t ≠ 2 by omega]
      rw [h0]; exact indepFun_const_right _ _
  have hmean : ∀ t : ℕ, 2 ≤ t → ∀ ij,
      ∫ ω, (witnessGrad η_eff t ω ij - nonConvexProdGrad (witnessTheta η_eff t ω) ij)
        ∂boolPairUniformMeasure = 0 := fun t ht ij ↦ by
    rcases eq_or_lt_of_le ht with rfl | ht3
    · have heq : (fun ω : Bool × Bool ↦
            witnessGrad η_eff 2 ω ij - nonConvexProdGrad (witnessTheta η_eff 2 ω) ij) =
          fun ω ↦ nonConvexProdNoise 2 ω ij := by
        funext ω; simp [witnessGrad, (hstate 2 ω).1]
      rw [heq]
      by_cases hij : ij = (0, 0)
      · subst hij
        have hval : (fun ω : Bool × Bool ↦ nonConvexProdNoise 2 ω (0, 0)) =
            fun ω ↦ if ω.2 then (1 : ℝ) else -1 := by
          funext ω; simp [nonConvexProdNoise]
        have hinner : ∫ b₂ : Bool, (if b₂ then (1 : ℝ) else -1) ∂boolUniformMeasure = 0 := by
          rw [boolUniformMeasure_def]
          exact (bool_uniform_integral (fun b ↦ if b then (1 : ℝ) else -1)).trans (by norm_num)
        rw [hval, boolPairUniformMeasure, integral_prod _ Integrable.of_finite]
        simp_rw [hinner]
        simp
      · have h0 : (fun ω : Bool × Bool ↦ nonConvexProdNoise 2 ω ij) = fun _ ↦ 0 := by
          funext ω; simp [nonConvexProdNoise, hij]
        rw [h0]; simp
    · have h0 : (fun ω : Bool × Bool ↦
            witnessGrad η_eff t ω ij - nonConvexProdGrad (witnessTheta η_eff t ω) ij) =
          fun _ ↦ 0 := by
        funext ω; simp [witnessGrad, (hstate t ω).1, nonConvexProdNoise,
          show t ≠ 1 by omega, show t ≠ 2 by omega]
      rw [h0]; simp
  exact ⟨hstate, hθ2_ne, hθ3_ne, hg2_ne, hbd, hindep, hmean⟩

/-- Intended-domain non-convex stochastic witness on `m = Fin 2, n = Fin 2` (`d = 4`) over
`Ω = Bool × Bool` (`boolPairUniformMeasure`) with smooth bounded-below non-convex objective
`J(θ) = 5(1 - cos θ_{0,0}) + 5(1 - cos θ_{1,1})` (`L = 5`), non-scalar `2 × 2` Kronecker factors
`witnessH, witnessS`, genuinely `(t, ω)`-varying and anisotropic `efficientFIM` (`lamReg = 3`),
and genuinely nonzero independent Rademacher gradient noise at both `t = 1` (`ω.1`) and
`t = 2` (`ω.2`), verifying jointly all hypotheses and `O((1 + log T) / √T)` conclusions of **both**
`prop_nonconvex_adaFisher_efficientFIM` and `prop_nonconvex_adaFisher_biasCorrected`. -/
theorem adaFisher_nonconvex_stochastic_witness :
    let η : ℕ → ℝ := fun t ↦ (1 / 2 : ℝ) / Real.sqrt (t : ℝ)
    let η_bc : ℕ → ℝ := Optimization.biasCorrectedStepSeq (1 / 2) η
    witnessFD 1 (true, false) (1, 1) ≠ witnessFD 1 (false, false) (1, 1) ∧
      witnessFD 1 (true, false) (1, 1) ≠ witnessFD 1 (true, false) (0, 0) ∧
      witnessFD 2 (true, false) (1, 1) ≠ witnessFD 1 (true, false) (1, 1) ∧
      witnessTheta η 2 (true, false) (0, 0) ≠ witnessTheta η 2 (false, false) (0, 0) ∧
      witnessTheta η 3 (true, true) (0, 0) ≠ witnessTheta η 3 (true, false) (0, 0) ∧
      witnessGrad η 2 (true, true) - nonConvexProdGrad (witnessTheta η 2 (true, true)) ≠ 0 ∧
      (∀ t : ℕ, 2 ≤ t → IndepFun (fun ω ↦ (witnessTheta η t ω, witnessFD (t - 1) ω))
        (fun ω ↦ witnessGrad η t ω - nonConvexProdGrad (witnessTheta η t ω))
        boolPairUniformMeasure) ∧
      (∀ T : ℕ, (hT : 1 ≤ T) →
        (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
          (fun t ↦ ∫ ω, ‖nonConvexProdGrad (witnessTheta η t ω)‖ ^ 2 ∂boolPairUniformMeasure) ≤
          (5 / Real.sqrt (T : ℝ)) *
            (Optimization.adamCorC₁ 5 (1 / 2) 3 (1 / 2) * (1 / 2) ^ 2 * 9 ^ 2 *
                (1 + Real.log (T : ℝ)) +
              Optimization.adamCorC₂ (1 / 2) 3 9 (1 / 2) * 4 * (1 / 2) +
              Optimization.adamCorC₃ 5 (1 / 2) 3 9 (1 / 2) * 4 * (1 / 2) ^ 2 +
              Optimization.adamCorC₄ boolPairUniformMeasure nonConvexProdObj (witnessTheta η 0) 0
                (1 / 2) 3 9 (1 / 2))) ∧
      witnessTheta η_bc 2 (true, false) (0, 0) ≠ witnessTheta η_bc 2 (false, false) (0, 0) ∧
      witnessTheta η_bc 3 (true, true) (0, 0) ≠ witnessTheta η_bc 3 (true, false) (0, 0) ∧
      (∀ t : ℕ, 2 ≤ t → IndepFun (fun ω ↦ (witnessTheta η_bc t ω, witnessFD (t - 1) ω))
        (fun ω ↦ witnessGrad η_bc t ω - nonConvexProdGrad (witnessTheta η_bc t ω))
        boolPairUniformMeasure) ∧
      (∀ T : ℕ, (hT : 1 ≤ T) →
        (Finset.Icc 1 T).inf' (Finset.nonempty_Icc.mpr hT)
          (fun t ↦ ∫ ω, ‖nonConvexProdGrad (witnessTheta η_bc t ω)‖ ^ 2 ∂boolPairUniformMeasure) ≤
          ((5 / (1 - (1 / 2 : ℝ))) / Real.sqrt (T : ℝ)) *
            (Optimization.adamCorC₁ 5 (1 / 2) 3 1 * 1 ^ 2 * 9 ^ 2 * (1 + Real.log (T : ℝ)) +
              Optimization.adamCorC₂ (1 / 2) 3 9 1 * 4 * 1 +
              Optimization.adamCorC₃ 5 (1 / 2) 3 9 1 * 4 * 1 ^ 2 +
              Optimization.adamCorC₄ boolPairUniformMeasure nonConvexProdObj
                (witnessTheta η_bc 0) 0 (1 / 2) 3 9 1)) := by
  intro η η_bc
  have hprob : IsProbabilityMeasure boolPairUniformMeasure :=
    isProbabilityMeasure_boolPairUniformMeasure
  obtain ⟨hFD1t, hFD1f, hFD1t0, -, hFD2t, -, hmono⟩ := witness_FD_facts
  obtain ⟨hJ0, hsmooth, -⟩ := nonConvexProdObj_props
  have hη_pos : ∀ t : ℕ, 1 ≤ t → 0 < η t := fun t ht ↦
    div_pos (by norm_num) (Real.sqrt_pos.mpr (by exact_mod_cast ht))
  have hη_bc_pos : ∀ t : ℕ, 1 ≤ t → 0 < η_bc t := fun t ht ↦
    Optimization.biasCorrectedStepSeq_pos (by norm_num) (by norm_num) ht (hη_pos t ht)
  obtain ⟨-, hθ2_e, hθ3_e, hg2_e, hbd_e, hind_e, hmean_e⟩ :=
    witness_run_properties η (hη_pos 1 le_rfl) (hη_pos 2 (by norm_num))
  obtain ⟨-, hθ2_b, hθ3_b, -, hbd_b, hind_b, hmean_b⟩ :=
    witness_run_properties η_bc (hη_bc_pos 1 le_rfl) (hη_bc_pos 2 (by norm_num))
  refine ⟨by rw [hFD1t, hFD1f]; norm_num, by rw [hFD1t, hFD1t0]; norm_num,
    by rw [hFD2t, hFD1t]; norm_num, hθ2_e, hθ3_e, hg2_e, hind_e, fun T hT ↦ ?_,
    hθ2_b, hθ3_b, hind_b, fun T hT ↦ ?_⟩
  · have hres := prop_nonconvex_adaFisher_efficientFIM (L := 5) (J_min := 0) (lamReg := 3)
      (θ := witnessTheta η) (g := witnessGrad η) (η := η) (β := fun _ ↦ 1 / 2)
      (η₀ := 1 / 2) (β_max := 1 / 2) (lamGrad := 9) hsmooth hJ0 (by norm_num) (by norm_num)
      witnessH witnessS (by norm_num) (fun _ _ ↦ rfl) witnessFD (fun _ _ ↦ rfl)
      (fun t ω ↦ Optimization.diagPrecondIter_succ η (fun _ ↦ 1 / 2) (witnessGrad η) witnessFD
        _ t ω)
      Measurable.of_discrete (fun _ ↦ Measurable.of_discrete) (fun _ ↦ Measurable.of_discrete)
      (fun _ ↦ Measurable.of_discrete) Integrable.of_finite (fun _ _ ↦ by norm_num)
      (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (by norm_num) (by norm_num) hmono
      (fun t ht ω ↦ (hbd_e t ht ω).1) (fun t ht ω ↦ (hbd_e t ht ω).2) hind_e hmean_e T hT
    have hcard : ((Fintype.card (Fin 2 × Fin 2) : ℕ) : ℝ) = 4 := by norm_num
    simpa only [hcard] using hres
  · have hres := prop_nonconvex_adaFisher_biasCorrected (L := 5) (J_min := 0) (lamReg := 3)
      (θ := witnessTheta η_bc) (g := witnessGrad η_bc) (η := η)
      (η₀ := 1 / 2) (β₁ := 1 / 2) (lamGrad := 9) hsmooth hJ0 (by norm_num) (by norm_num)
      witnessH witnessS (by norm_num) (fun _ _ ↦ rfl) (by norm_num) (by norm_num) witnessFD
      (fun _ _ ↦ rfl)
      (fun t ω ↦ Optimization.diagPrecondIter_succ η_bc (fun _ ↦ 1 / 2) (witnessGrad η_bc)
        witnessFD _ t ω)
      Measurable.of_discrete (fun _ ↦ Measurable.of_discrete) (fun _ ↦ Measurable.of_discrete)
      (fun _ ↦ Measurable.of_discrete) Integrable.of_finite (by norm_num) hmono
      (fun t ht ω ↦ (hbd_b t ht ω).1) (fun t ht ω ↦ (hbd_b t ht ω).2) hind_b hmean_b T hT
    have hcard : ((Fintype.card (Fin 2 × Fin 2) : ℕ) : ℝ) = 4 := by norm_num
    have hηhat : (1 / 2 : ℝ) / (1 - 1 / 2) = 1 := by norm_num
    simpa only [hcard, hηhat] using hres

end CounterexamplesAndWitness

end Papers.arxiv_2504_20096
