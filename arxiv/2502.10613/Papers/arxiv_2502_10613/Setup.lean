module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Adcock, "Function recovery and optimal
   sampling in the presence of nonuniform evaluation costs", arXiv:2502.10613,
   https://arxiv.org/abs/2502.10613. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Setup, Christoffel Functions, and Weighted Least-Squares Recovery

Formalizes the foundational definitions and basic properties from Sections 1.2, 2, and 3.3 of
Ben Adcock, *Function recovery and optimal sampling in the presence of nonuniform evaluation costs*
(`arXiv:2502.10613`):

1. **Sampling measure, weight function, and expected cost**: given a probability measure `ϱ` on
   `D` and a nonnegative density `v : D → ℝ` with `∫ x, v x ∂ϱ = 1`, `samplingMeasure ϱ v` is
   `ϱ.withDensity (fun x ↦ ENNReal.ofReal (v x))`, `weightFn v x = (v x)⁻¹` is the Radon-Nikodym
   reciprocal weight, and `expectedCost c μ m = m * ∫ x, c x ∂μ`.
2. **Approximation subspace `ApproxSpace D ϱ`**: a finite-dimensional complex subspace
   `P : Submodule ℂ (D → ℂ)` containing the constant function `1`, embedding isometrically into
   `MeasureTheory.Lp ℂ 2 ϱ`.
3. **Weighted least-squares estimator**: `wlsObjective`, `IsWlsMinimizer`, existence of
   minimizers on finite-dimensional subspaces, empirical seminorm error bounds, and uniqueness
   criteria.
4. **Christoffel function and best approximation**: `bestApprox` (`f_n`), `christoffelFun` (`𝒦`),
   orthonormal-basis representation `christoffelFun_eq_sum_onb`, integral identity
   `integral_christoffelFun`, `weightedChristoffelConst` (`κ_w`), and Christoffel sampling
   optimality (`christoffelSampling_weightedChristoffelConst`).

## Main declarations

* `Papers.arxiv_2502_10613.samplingMeasure`, `Papers.arxiv_2502_10613.weightFn`,
  `Papers.arxiv_2502_10613.expectedCost`,
  `Papers.arxiv_2502_10613.expectedCost_eq_integral_div_weight`.
* `Papers.arxiv_2502_10613.ApproxSpace`, `Papers.arxiv_2502_10613.ApproxSpace.toLp`,
  `Papers.arxiv_2502_10613.ApproxSpace.bestApprox`.
* `Papers.arxiv_2502_10613.wlsObjective`, `Papers.arxiv_2502_10613.IsWlsMinimizer`,
  `Papers.arxiv_2502_10613.exists_wlsMinimizer`,
  `Papers.arxiv_2502_10613.wlsMinimizer_unique_of_stability_pos`.
* `Papers.arxiv_2502_10613.christoffelFun`, `Papers.arxiv_2502_10613.christoffelFun_eq_sum_onb`,
  `Papers.arxiv_2502_10613.integral_christoffelFun`,
  `Papers.arxiv_2502_10613.weightedChristoffelConst`,
  `Papers.arxiv_2502_10613.christoffelSampling_weightedChristoffelConst`.

## Source correspondence

* `CostFunctionsMCQMC2024-rev-v4-clean.tex` (`arXiv:2502.10613`):
  - Section 1.2 (`\label{ss:setup}`, `\eqref{weight-fn}`, `\eqref{wls-prob}`,
    `\eqref{C-exp-def}`): `samplingMeasure`, `weightFn`, `wlsObjective`, `IsWlsMinimizer`,
    `expectedCost`.
  - Section 2 (`\eqref{Kappa-def}`, `\eqref{Kappa-def-alt}`, `\eqref{kappa_w_def}`,
    `\eqref{orth-proj}`): `christoffelFun`, `christoffelFun_eq_sum_onb`,
    `weightedChristoffelConst`, `ApproxSpace.bestApprox`.
  - Section 2.2 (`\label{ss:CS}`, `\eqref{mu-opt}`): `christoffelSamplingDensity`,
    `christoffelSampling_weightedChristoffelConst`.
  - Section 3.3 (`\eqref{C-exp-bd}`): `expectedCost_eq_integral_div_weight`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
open scoped BigOperators ENNReal NNReal ComplexConjugate InnerProductSpace

namespace Papers.arxiv_2502_10613

/-! ### 1. Sampling Measure, Weight Function, and Expected Cost -/

section SamplingAndCost

/-- The weight function `w(x) = 1 / v(x)` associated with the density `v = dμ / dϱ`
(equal to `0` at points where `v(x) = 0`). -/
def weightFn {D : Type*} (v : D → ℝ) (x : D) : ℝ := (v x)⁻¹

/-- Definitional unfolding of `weightFn`. -/
lemma weightFn_def {D : Type*} (v : D → ℝ) (x : D) : weightFn v x = (v x)⁻¹ := rfl

/-- At any point where `v x ≠ 0`, `v x * weightFn v x = 1`. -/
@[simp, grind =]
lemma mul_weightFn_of_ne_zero {D : Type*} {v : D → ℝ} {x : D} (hx : v x ≠ 0) :
    v x * weightFn v x = 1 :=
  mul_inv_cancel₀ hx

/-- Nonnegativity of `weightFn v x` when `0 ≤ v x`. -/
lemma weightFn_nonneg {D : Type*} {v : D → ℝ} (hv : ∀ x, 0 ≤ v x) (x : D) :
    0 ≤ weightFn v x :=
  inv_nonneg.mpr (hv x)

variable {D : Type*} [MeasurableSpace D]

/-- Probability measure `μ` on `D` with Radon-Nikodym density `v : D → ℝ` relative to `ϱ`,
defined by `dμ = v dϱ`. -/
def samplingMeasure (ϱ : Measure D) (v : D → ℝ) : Measure D :=
  ϱ.withDensity (fun x ↦ ENNReal.ofReal (v x))

/-- Definitional unfolding of `samplingMeasure`. -/
lemma samplingMeasure_def (ϱ : Measure D) (v : D → ℝ) :
    samplingMeasure ϱ v = ϱ.withDensity (fun x ↦ ENNReal.ofReal (v x)) := rfl

/-- If `v : D → ℝ` is nonnegative and integrates to `1` under `ϱ`, then
`samplingMeasure ϱ v` is a probability measure. -/
theorem isProbabilityMeasure_samplingMeasure {ϱ : Measure D} {v : D → ℝ}
    (hv_nonneg : ∀ x, 0 ≤ v x) (hv_int : ∫ x, v x ∂ϱ = 1) :
    IsProbabilityMeasure (samplingMeasure ϱ v) := by
  refine ⟨?_⟩
  rw [samplingMeasure_def, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hint : Integrable v ϱ := by
    by_contra hnot
    rw [integral_undef hnot] at hv_int
    norm_num at hv_int
  have hof : ∫⁻ x, ENNReal.ofReal (v x) ∂ϱ = ENNReal.ofReal (∫ x, v x ∂ϱ) :=
    (ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hv_nonneg)).symm
  rw [hof, hv_int, ENNReal.ofReal_one]

/-- Integration of a nonnegative measurable function against `samplingMeasure ϱ v` after
multiplying by `weightFn v` equals the `ϱ`-integral restricted to `{x | 0 < v x}`. -/
theorem integral_weightFn_mul_samplingMeasure {ϱ : Measure D} {v g : D → ℝ}
    (hv_meas : Measurable v) (hv_nonneg : ∀ x, 0 ≤ v x)
    (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x) (hg_int : Integrable g ϱ) :
    ∫ x, weightFn v x * g x ∂(samplingMeasure ϱ v) =
      ∫ x in {x | 0 < v x}, g x ∂ϱ := by
  have hmeas_prod : Measurable fun x ↦ v x * (weightFn v x * g x) :=
    hv_meas.mul (hv_meas.inv.mul hg_meas)
  have hnonneg_prod : ∀ x, 0 ≤ v x * (weightFn v x * g x) := fun x ↦
    mul_nonneg (hv_nonneg x) (mul_nonneg (weightFn_nonneg hv_nonneg x) (hg_nonneg x))
  let vnn : D → ℝ≥0 := fun x ↦ ⟨v x, hv_nonneg x⟩
  have hvnn_meas : Measurable vnn := hv_meas.subtype_mk
  have hdom : Integrable (fun x ↦ vnn x • (weightFn v x * g x)) ϱ := by
    refine hg_int.mono' hmeas_prod.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    change ‖v x * (weightFn v x * g x)‖ ≤ g x
    rw [Real.norm_of_nonneg (hnonneg_prod x)]
    by_cases hx : v x = 0
    · simp [hx, hg_nonneg x]
    · rw [← mul_assoc, mul_weightFn_of_ne_zero hx, one_mul]
  have hof : (fun x ↦ ENNReal.ofReal (v x)) = fun x ↦ ENNReal.ofNNReal (vnn x) :=
    funext fun x ↦ ENNReal.ofReal_eq_coe_nnreal (hv_nonneg x)
  rw [samplingMeasure_def, hof,
    integral_withDensity_eq_integral_smul hvnn_meas (fun x ↦ weightFn v x * g x)]
  simp only [NNReal.smul_def, smul_eq_mul]
  have hset : MeasurableSet {x : D | 0 < v x} := measurableSet_lt measurable_const hv_meas
  rw [← integral_indicator hset]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  change (vnn x : ℝ) * (weightFn v x * g x) = (Set.indicator {x | 0 < v x} g) x
  have hvnn_coe : (vnn x : ℝ) = v x := rfl
  rw [hvnn_coe]
  by_cases hx : 0 < v x
  · rw [Set.indicator_of_mem hx, ← mul_assoc, mul_weightFn_of_ne_zero hx.ne', one_mul]
  · have hx0 : v x = 0 := le_antisymm (not_lt.mp hx) (hv_nonneg x)
    rw [Set.indicator_of_notMem hx, hx0, zero_mul]

/-- Bound `∫ x, weightFn v x * g x ∂(samplingMeasure ϱ v) ≤ ∫ x, g x ∂ϱ` for nonnegative
integrable `g`. -/
theorem integral_weightFn_mul_samplingMeasure_le {ϱ : Measure D} {v g : D → ℝ}
    (hv_meas : Measurable v) (hv_nonneg : ∀ x, 0 ≤ v x)
    (hg_meas : Measurable g) (hg_nonneg : ∀ x, 0 ≤ g x) (hg_int : Integrable g ϱ) :
    ∫ x, weightFn v x * g x ∂(samplingMeasure ϱ v) ≤ ∫ x, g x ∂ϱ := by
  rw [integral_weightFn_mul_samplingMeasure hv_meas hv_nonneg hg_meas hg_nonneg hg_int]
  exact setIntegral_le_integral hg_int (Filter.Eventually.of_forall hg_nonneg)

/-- Expected evaluation cost `C_exp = m * ∫ x, c(x) dμ(x)` for `m` i.i.d. samples from `μ`. -/
def expectedCost (c : D → ℝ) (μ : Measure D) (m : ℕ) : ℝ :=
  (m : ℝ) * ∫ x, c x ∂μ

/-- Definitional unfolding of `expectedCost`. -/
lemma expectedCost_def (c : D → ℝ) (μ : Measure D) (m : ℕ) :
    expectedCost c μ m = (m : ℝ) * ∫ x, c x ∂μ := rfl

/-- Recipe identity for expected cost: `C_exp = m * ∫ x in {v > 0}, (c(x) / w(x)) dϱ(x)`. -/
theorem expectedCost_eq_integral_div_weight {ϱ : Measure D}
    {v c : D → ℝ} (hv_meas : Measurable v) (hv_nonneg : ∀ x, 0 ≤ v x) (m : ℕ) :
    expectedCost c (samplingMeasure ϱ v) m =
      (m : ℝ) * ∫ x in {x | 0 < v x}, c x / weightFn v x ∂ϱ := by
  let vnn : D → ℝ≥0 := fun x ↦ ⟨v x, hv_nonneg x⟩
  have hvnn_meas : Measurable vnn := hv_meas.subtype_mk
  have hof : (fun x ↦ ENNReal.ofReal (v x)) = fun x ↦ ENNReal.ofNNReal (vnn x) :=
    funext fun x ↦ ENNReal.ofReal_eq_coe_nnreal (hv_nonneg x)
  rw [expectedCost_def, samplingMeasure_def, hof,
    integral_withDensity_eq_integral_smul hvnn_meas c]
  congr 1
  have hset : MeasurableSet {x : D | 0 < v x} := measurableSet_lt measurable_const hv_meas
  rw [← integral_indicator hset]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp only [NNReal.smul_def, smul_eq_mul, weightFn_def, div_inv_eq_mul]
  change (vnn x : ℝ) * c x = (Set.indicator {x | 0 < v x} (fun x ↦ c x * v x)) x
  have hvnn_coe : (vnn x : ℝ) = v x := rfl
  rw [hvnn_coe]
  by_cases hx : 0 < v x
  · rw [Set.indicator_of_mem hx, mul_comm]
  · have hx0 : v x = 0 := le_antisymm (not_lt.mp hx) (hv_nonneg x)
    rw [Set.indicator_of_notMem hx, hx0, zero_mul]

end SamplingAndCost

/-! ### 2. Finite-Dimensional Approximation Subspaces and Best `L²` Approximation -/

section ApproximationSpace

/-- A finite-dimensional approximation subspace `𝒫 ⊂ L²_ϱ(D)` of complex-valued functions
containing the constant function `1`, with faithful embedding into `MeasureTheory.Lp ℂ 2 ϱ`. -/
structure ApproxSpace (D : Type*) [MeasurableSpace D] (ϱ : Measure D) where
  /-- The underlying subspace of functions `D → ℂ`. -/
  carrier : Submodule ℂ (D → ℂ)
  /-- Every element of `carrier` is square-integrable with respect to `ϱ`. -/
  memLp_two : ∀ p ∈ carrier, MemLp p 2 ϱ
  /-- Distinct elements of `carrier` represent distinct `L²_ϱ(D)` classes. -/
  ae_injective : ∀ p ∈ carrier, p =ᵐ[ϱ] 0 → p = 0
  /-- `carrier` is finite-dimensional over `ℂ`. -/
  finiteDimensional : FiniteDimensional ℂ carrier
  /-- The constant function `1` belongs to `carrier`. -/
  one_mem : (fun _ : D ↦ (1 : ℂ)) ∈ carrier

attribute [instance] ApproxSpace.finiteDimensional

namespace ApproxSpace

variable {D : Type*} [MeasurableSpace D] {ϱ : Measure D} (P : ApproxSpace D ϱ)

/-- Dimension `n = dim(𝒫)` of the approximation space. -/
def dim : ℕ := Module.finrank ℂ P.carrier

/-- Canonical linear embedding of `P.carrier` into `MeasureTheory.Lp ℂ 2 ϱ`. -/
def toLp : P.carrier →ₗ[ℂ] Lp ℂ 2 ϱ where
  toFun p := (P.memLp_two p.1 p.2).toLp p.1
  map_add' p q := by
    ext1
    filter_upwards [(P.memLp_two (p + q).1 (p + q).2).coeFn_toLp,
      (P.memLp_two p.1 p.2).coeFn_toLp, (P.memLp_two q.1 q.2).coeFn_toLp,
      Lp.coeFn_add ((P.memLp_two p.1 p.2).toLp p.1) ((P.memLp_two q.1 q.2).toLp q.1)]
      with x h1 h2 h3 h4
    rw [h1, h4, Pi.add_apply, h2, h3]; rfl
  map_smul' c p := by
    ext1
    filter_upwards [(P.memLp_two (c • p).1 (c • p).2).coeFn_toLp,
      (P.memLp_two p.1 p.2).coeFn_toLp,
      Lp.coeFn_smul c ((P.memLp_two p.1 p.2).toLp p.1)] with x h1 h2 h3
    simp only [RingHom.id_apply] at *
    rw [h1, h3, Pi.smul_apply, h2]; rfl

/-- `P.toLp` is injective. -/
theorem toLp_injective : Function.Injective P.toLp := by
  rw [injective_iff_map_eq_zero]
  intro p hp
  change (P.memLp_two p.1 p.2).toLp p.1 = 0 at hp
  have hae : (⇑((P.memLp_two p.1 p.2).toLp p.1) : D → ℂ) =ᵐ[ϱ] 0 :=
    Lp.eq_zero_iff_ae_eq_zero.mp hp
  have hp0 : p.1 =ᵐ[ϱ] 0 := (P.memLp_two p.1 p.2).coeFn_toLp.symm.trans hae
  exact Subtype.ext (P.ae_injective p.1 p.2 hp0)

/-- The norm of `P.toLp p` in `MeasureTheory.Lp ℂ 2 ϱ` equals `(eLpNorm p.1 2 ϱ).toReal`. -/
theorem norm_toLp (p : P.carrier) : ‖P.toLp p‖ = (eLpNorm p.1 2 ϱ).toReal :=
  Lp.norm_toLp p.1 (P.memLp_two p.1 p.2)

/-- The image of `P.carrier` inside `MeasureTheory.Lp ℂ 2 ϱ`. -/
def lpSubmodule : Submodule ℂ (Lp ℂ 2 ϱ) :=
  LinearMap.range P.toLp

instance : FiniteDimensional ℂ P.lpSubmodule :=
  LinearEquiv.finiteDimensional (LinearEquiv.ofInjective P.toLp P.toLp_injective)

instance : CompleteSpace P.lpSubmodule :=
  FiniteDimensional.completeSpace ℂ P.lpSubmodule

/-- Dimension of `P.lpSubmodule` equals `P.dim`. -/
theorem finrank_lpSubmodule : Module.finrank ℂ P.lpSubmodule = P.dim :=
  LinearEquiv.finrank_eq (LinearEquiv.ofInjective P.toLp P.toLp_injective).symm

/-- On any probability space, `1 ≤ P.dim`. -/
theorem one_le_dim [IsProbabilityMeasure ϱ] : 1 ≤ P.dim := by
  have hne : (⟨fun _ : D ↦ (1 : ℂ), P.one_mem⟩ : P.carrier) ≠ 0 := by
    intro h
    have h2 : P.toLp ⟨fun _ : D ↦ (1 : ℂ), P.one_mem⟩ = 0 := by
      rw [h, map_zero]
    change (P.memLp_two _ P.one_mem).toLp (fun _ : D ↦ (1 : ℂ)) = 0 at h2
    have hae : (fun _ : D ↦ (1 : ℂ)) =ᵐ[ϱ] 0 :=
      (P.memLp_two _ P.one_mem).coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp h2)
    have hmeas : ϱ {x : D | (1 : ℂ) ≠ 0} = 0 := by
      simp [Filter.EventuallyEq, ae_iff] at hae
    have huniv : {x : D | (1 : ℂ) ≠ 0} = Set.univ := by ext; simp
    rw [huniv, measure_univ] at hmeas
    exact one_ne_zero hmeas
  have : Nontrivial P.carrier := ⟨⟨_, 0, hne⟩⟩
  exact Nat.succ_le_of_lt Module.finrank_pos

/-- Pullback equivalence from `P.lpSubmodule` to `P.carrier`. -/
def lpSubmoduleEquiv : P.lpSubmodule ≃ₗ[ℂ] P.carrier :=
  (LinearEquiv.ofInjective P.toLp P.toLp_injective).symm

/-- Applying `P.toLp` after `P.lpSubmoduleEquiv` recovers the underlying `Lp` element. -/
@[simp]
theorem toLp_lpSubmoduleEquiv (y : P.lpSubmodule) :
    P.toLp (P.lpSubmoduleEquiv y) = (y : Lp ℂ 2 ϱ) := by
  have h := LinearEquiv.apply_symm_apply (LinearEquiv.ofInjective P.toLp P.toLp_injective) y
  exact congr_arg Subtype.val h

/-- Best `L²_ϱ(D)` approximation `f_n ∈ 𝒫` of a square-integrable function `f`
(orthogonal projection of `f` onto `𝒫`). -/
def bestApprox {f : D → ℂ} (hf : MemLp f 2 ϱ) : P.carrier :=
  P.lpSubmoduleEquiv (P.lpSubmodule.orthogonalProjectionOnto (hf.toLp f))

/-- `toLp (P.bestApprox hf)` equals the orthogonal projection of `hf.toLp f` onto
`P.lpSubmodule`. -/
theorem toLp_bestApprox {f : D → ℂ} (hf : MemLp f 2 ϱ) :
    P.toLp (P.bestApprox hf) =
      (P.lpSubmodule.orthogonalProjectionOnto (hf.toLp f) : Lp ℂ 2 ϱ) := by
  rw [bestApprox, toLp_lpSubmoduleEquiv]

/-- Best-approximation optimality in `L²_ϱ(D)`: for every `p ∈ 𝒫`,
`‖f - f_n‖_{L²_ϱ} ≤ ‖f - p‖_{L²_ϱ}`. -/
theorem norm_sub_bestApprox_le {f : D → ℂ} (hf : MemLp f 2 ϱ) (p : P.carrier) :
    ‖hf.toLp f - P.toLp (P.bestApprox hf)‖ ≤ ‖hf.toLp f - P.toLp p‖ := by
  rw [P.toLp_bestApprox hf]
  let u : P.lpSubmodule := P.lpSubmodule.orthogonalProjectionOnto (hf.toLp f)
  let v : P.lpSubmodule := ⟨P.toLp p, ⟨p, rfl⟩⟩
  have horth : ⟪hf.toLp f - (u : Lp ℂ 2 ϱ), (u : Lp ℂ 2 ϱ) - (v : Lp ℂ 2 ϱ)⟫_ℂ = 0 := by
    have hmem : (u : Lp ℂ 2 ϱ) - (v : Lp ℂ 2 ϱ) ∈ P.lpSubmodule :=
      P.lpSubmodule.sub_mem u.2 v.2
    have horth' := P.lpSubmodule.sub_starProjection_mem_orthogonal (hf.toLp f)
    rw [Submodule.mem_orthogonal'] at horth'
    exact horth' _ hmem
  have hpyth : ‖hf.toLp f - (v : Lp ℂ 2 ϱ)‖ ^ 2 =
      ‖hf.toLp f - (u : Lp ℂ 2 ϱ)‖ ^ 2 + ‖(u : Lp ℂ 2 ϱ) - (v : Lp ℂ 2 ϱ)‖ ^ 2 := by
    have hsplit : hf.toLp f - (v : Lp ℂ 2 ϱ) =
        (hf.toLp f - (u : Lp ℂ 2 ϱ)) + ((u : Lp ℂ 2 ϱ) - (v : Lp ℂ 2 ϱ)) := by abel
    rw [hsplit, norm_add_sq (𝕜 := ℂ), horth]
    simp
  have hsq : ‖hf.toLp f - (u : Lp ℂ 2 ϱ)‖ ^ 2 ≤ ‖hf.toLp f - (v : Lp ℂ 2 ϱ)‖ ^ 2 := by
    linarith [sq_nonneg ‖(u : Lp ℂ 2 ϱ) - (v : Lp ℂ 2 ϱ)‖]
  nlinarith [norm_nonneg (hf.toLp f - (u : Lp ℂ 2 ϱ)),
    norm_nonneg (hf.toLp f - (v : Lp ℂ 2 ϱ))]

end ApproxSpace

end ApproximationSpace

/-! ### 3. Weighted Least-Squares Estimator and Uniqueness -/

section WeightedLeastSquares

variable {D : Type*} [MeasurableSpace D]

/-- Weighted least-squares objective
`J(p) = (1 / m) * ∑_{i=1}^m w(x_i) |y_i - p(x_i)|²`. -/
def wlsObjective {ϱ : Measure D} (P : ApproxSpace D ϱ) (w : D → ℝ) {m : ℕ}
    (x : Fin m → D) (y : Fin m → ℂ) (p : P.carrier) : ℝ :=
  (1 / (m : ℝ)) * ∑ i : Fin m, w (x i) * Complex.normSq (y i - p.1 (x i))

/-- Definitional unfolding of `wlsObjective`. -/
lemma wlsObjective_def {ϱ : Measure D} (P : ApproxSpace D ϱ) (w : D → ℝ) {m : ℕ}
    (x : Fin m → D) (y : Fin m → ℂ) (p : P.carrier) :
    wlsObjective P w x y p =
      (1 / (m : ℝ)) * ∑ i : Fin m, w (x i) * Complex.normSq (y i - p.1 (x i)) := rfl

/-- Predicate stating that `pHat ∈ 𝒫` is a minimizer of the weighted least-squares problem. -/
def IsWlsMinimizer {ϱ : Measure D} (P : ApproxSpace D ϱ) (w : D → ℝ) {m : ℕ}
    (x : Fin m → D) (y : Fin m → ℂ) (pHat : P.carrier) : Prop :=
  ∀ p : P.carrier, wlsObjective P w x y pHat ≤ wlsObjective P w x y p

/-- Midpoint strict-convexity identity for `Complex.normSq`:
`1/2 * |a|² + 1/2 * |b|² - |(a + b)/2|² = 1/4 * |a - b|²`. -/
lemma normSq_midpoint_identity (a b : ℂ) :
    (1 / 2 : ℝ) * Complex.normSq a + (1 / 2 : ℝ) * Complex.normSq b -
      Complex.normSq ((1 / 2 : ℂ) * (a + b)) =
    (1 / 4 : ℝ) * Complex.normSq (a - b) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_re, Complex.mul_im]
  norm_num
  ring

/-- Any two minimizers `p₁, p₂ ∈ 𝒫` of `wlsObjective` have zero weighted empirical seminorm
difference: `(1/m) ∑_i w(x_i) |p₁(x_i) - p₂(x_i)|² = 0`. -/
theorem wlsMinimizer_weighted_diff_eq_zero {ϱ : Measure D} {P : ApproxSpace D ϱ}
    {w : D → ℝ} (hw : ∀ x, 0 ≤ w x) {m : ℕ}
    {x : Fin m → D} {y : Fin m → ℂ} {p₁ p₂ : P.carrier}
    (h₁ : IsWlsMinimizer P w x y p₁) (h₂ : IsWlsMinimizer P w x y p₂) :
    (1 / (m : ℝ)) * ∑ i : Fin m, w (x i) * Complex.normSq (p₁.1 (x i) - p₂.1 (x i)) = 0 := by
  let pMid : P.carrier := (1 / 2 : ℂ) • (p₁ + p₂)
  have hle1 : wlsObjective P w x y p₁ ≤ wlsObjective P w x y pMid := h₁ pMid
  have hle2 : wlsObjective P w x y p₂ ≤ wlsObjective P w x y pMid := h₂ pMid
  have hterm : ∀ i : Fin m,
      (1 / 2 : ℝ) * (w (x i) * Complex.normSq (y i - p₁.1 (x i))) +
        (1 / 2 : ℝ) * (w (x i) * Complex.normSq (y i - p₂.1 (x i))) -
        w (x i) * Complex.normSq (y i - pMid.1 (x i)) =
      (1 / 4 : ℝ) * (w (x i) * Complex.normSq (p₁.1 (x i) - p₂.1 (x i))) := by
    intro i
    have harg : y i - pMid.1 (x i) = (1 / 2 : ℂ) * ((y i - p₁.1 (x i)) + (y i - p₂.1 (x i))) := by
      simp only [pMid, Submodule.coe_smul, Submodule.coe_add, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul]
      ring
    rw [harg]
    have hdiff : (y i - p₁.1 (x i)) - (y i - p₂.1 (x i)) = -(p₁.1 (x i) - p₂.1 (x i)) := by ring
    have hmid := normSq_midpoint_identity (y i - p₁.1 (x i)) (y i - p₂.1 (x i))
    rw [hdiff, Complex.normSq_neg] at hmid
    linear_combination w (x i) * hmid
  have hsum :
      (1 / 2 : ℝ) * ∑ i : Fin m, w (x i) * Complex.normSq (y i - p₁.1 (x i)) +
        (1 / 2 : ℝ) * ∑ i : Fin m, w (x i) * Complex.normSq (y i - p₂.1 (x i)) -
        ∑ i : Fin m, w (x i) * Complex.normSq (y i - pMid.1 (x i)) =
      (1 / 4 : ℝ) * ∑ i : Fin m, w (x i) * Complex.normSq (p₁.1 (x i) - p₂.1 (x i)) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun i _ ↦ hterm i
  have hid :
      (1 / 2 : ℝ) * wlsObjective P w x y p₁ + (1 / 2 : ℝ) * wlsObjective P w x y p₂ -
        wlsObjective P w x y pMid =
      (1 / (4 : ℝ)) *
        ((1 / (m : ℝ)) * ∑ i : Fin m, w (x i) * Complex.normSq (p₁.1 (x i) - p₂.1 (x i))) := by
    simp only [wlsObjective_def]
    linear_combination (1 / (m : ℝ)) * hsum
  have hnonneg : 0 ≤ (1 / (m : ℝ)) *
      ∑ i : Fin m, w (x i) * Complex.normSq (p₁.1 (x i) - p₂.1 (x i)) := by
    refine mul_nonneg (by positivity) (sum_nonneg fun i _ ↦ ?_)
    exact mul_nonneg (hw (x i)) (Complex.normSq_nonneg _)
  linarith

/-- If the discrete stability constant over `D` is positive (i.e., the weighted empirical
seminorm is positive definite on `𝒫`), then any minimizer of `wlsObjective` is unique. -/
theorem wlsMinimizer_unique_of_stability_pos {ϱ : Measure D} {P : ApproxSpace D ϱ}
    {w : D → ℝ} (hw : ∀ x, 0 ≤ w x) {m : ℕ}
    {x : Fin m → D} {y : Fin m → ℂ}
    (hstab : ∀ p : P.carrier, p ≠ 0 →
      0 < (1 / (m : ℝ)) * ∑ i : Fin m, w (x i) * Complex.normSq (p.1 (x i)))
    {p₁ p₂ : P.carrier} (h₁ : IsWlsMinimizer P w x y p₁) (h₂ : IsWlsMinimizer P w x y p₂) :
    p₁ = p₂ := by
  by_contra hne
  have hdiff_ne : p₁ - p₂ ≠ 0 := sub_ne_zero.mpr hne
  have hpos := hstab (p₁ - p₂) hdiff_ne
  have hzero := wlsMinimizer_weighted_diff_eq_zero hw h₁ h₂
  simp only [Submodule.coe_sub, Pi.sub_apply] at hpos
  linarith

/-- Triangle-inequality bound for any minimizer `pHat` of `wlsObjective`:
for any `p ∈ 𝒫` and `f : D → ℂ` with `y i = f (x i) + e i`,
`√((1/m) ∑ w(x_i) |p(x_i) - pHat(x_i)|²) ≤ 2 √((1/m) ∑ w(x_i) |f(x_i) - p(x_i)|²) +
  2 √((1/m) ∑ w(x_i) |e_i|²)`. -/
theorem sqrt_weighted_diff_le_of_isWlsMinimizer {ϱ : Measure D} {P : ApproxSpace D ϱ}
    {w : D → ℝ} (hw : ∀ x, 0 ≤ w x) {m : ℕ}
    {x : Fin m → D} {f : D → ℂ} {e : Fin m → ℂ}
    {pHat : P.carrier} (hmin : IsWlsMinimizer P w x (fun i ↦ f (x i) + e i) pHat)
    (p : P.carrier) :
    Real.sqrt ((1 / (m : ℝ)) * ∑ i : Fin m, w (x i) * Complex.normSq (p.1 (x i) - pHat.1 (x i))) ≤
      2 * Real.sqrt ((1 / (m : ℝ)) * ∑ i : Fin m, w (x i) * Complex.normSq (f (x i) - p.1 (x i))) +
      2 * Real.sqrt ((1 / (m : ℝ)) * ∑ i : Fin m, w (x i) * Complex.normSq (e i)) := by
  let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦
    Real.sqrt ((1 / (m : ℝ)) * w (x i)) * ‖f (x i) - p.1 (x i)‖
  let v : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦
    Real.sqrt ((1 / (m : ℝ)) * w (x i)) * ‖e i‖
  let z : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦
    Real.sqrt ((1 / (m : ℝ)) * w (x i)) * ‖f (x i) + e i - pHat.1 (x i)‖
  let wp : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦
    Real.sqrt ((1 / (m : ℝ)) * w (x i)) * ‖f (x i) + e i - p.1 (x i)‖
  let d : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun i ↦
    Real.sqrt ((1 / (m : ℝ)) * w (x i)) * ‖p.1 (x i) - pHat.1 (x i)‖
  have hnorm_formula : ∀ (g : Fin m → ℂ),
      ‖(WithLp.toLp 2 fun i ↦ Real.sqrt ((1 / (m : ℝ)) * w (x i)) * ‖g i‖ :
          EuclideanSpace ℝ (Fin m))‖ =
        Real.sqrt ((1 / (m : ℝ)) * ∑ i : Fin m, w (x i) * Complex.normSq (g i)) := by
    intro g
    rw [EuclideanSpace.norm_eq]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    have hnn : 0 ≤ (1 / (m : ℝ)) * w (x i) := mul_nonneg (by positivity) (hw (x i))
    rw [Real.norm_eq_abs, sq_abs, mul_pow, Real.sq_sqrt hnn, ← Complex.normSq_eq_norm_sq]
    ring
  have hd_le : ‖d‖ ≤ ‖z + u + v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (sum_le_sum fun i _ ↦ ?_)
    have hnn : 0 ≤ Real.sqrt ((1 / (m : ℝ)) * w (x i)) := Real.sqrt_nonneg _
    have htri : ‖p.1 (x i) - pHat.1 (x i)‖ ≤
        ‖f (x i) + e i - pHat.1 (x i)‖ + ‖f (x i) - p.1 (x i)‖ + ‖e i‖ := by
      calc ‖p.1 (x i) - pHat.1 (x i)‖
          = ‖(f (x i) + e i - pHat.1 (x i)) - (f (x i) - p.1 (x i)) - e i‖ := by
              congr 1; ring
        _ ≤ ‖(f (x i) + e i - pHat.1 (x i)) - (f (x i) - p.1 (x i))‖ + ‖e i‖ :=
              norm_sub_le _ _
        _ ≤ ‖f (x i) + e i - pHat.1 (x i)‖ + ‖f (x i) - p.1 (x i)‖ + ‖e i‖ := by
              linarith [norm_sub_le (f (x i) + e i - pHat.1 (x i)) (f (x i) - p.1 (x i))]
    have hcomp : d.ofLp i ≤ (z + u + v).ofLp i := by
      simp only [d, z, u, v, PiLp.add_apply]
      nlinarith
    have hcomp_nn : 0 ≤ d.ofLp i := mul_nonneg hnn (norm_nonneg _)
    rw [Real.norm_of_nonneg hcomp_nn, Real.norm_of_nonneg (hcomp_nn.trans hcomp)]
    exact pow_le_pow_left₀ hcomp_nn hcomp 2
  have hwp_le : ‖wp‖ ≤ ‖u + v‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (sum_le_sum fun i _ ↦ ?_)
    have hnn : 0 ≤ Real.sqrt ((1 / (m : ℝ)) * w (x i)) := Real.sqrt_nonneg _
    have htri : ‖f (x i) + e i - p.1 (x i)‖ ≤ ‖f (x i) - p.1 (x i)‖ + ‖e i‖ := by
      simpa [sub_add_eq_add_sub] using norm_add_le (f (x i) - p.1 (x i)) (e i)
    have hcomp : wp.ofLp i ≤ (u + v).ofLp i := by
      simp only [wp, u, v, PiLp.add_apply]
      nlinarith
    have hcomp_nn : 0 ≤ wp.ofLp i := mul_nonneg hnn (norm_nonneg _)
    rw [Real.norm_of_nonneg hcomp_nn, Real.norm_of_nonneg (hcomp_nn.trans hcomp)]
    exact pow_le_pow_left₀ hcomp_nn hcomp 2
  have hz_le : ‖z‖ ≤ ‖wp‖ := by
    rw [hnorm_formula, hnorm_formula]
    exact Real.sqrt_le_sqrt (hmin p)
  rw [← hnorm_formula, ← hnorm_formula, ← hnorm_formula]
  calc ‖d‖ ≤ ‖z + u + v‖ := hd_le
    _ ≤ ‖z‖ + ‖u‖ + ‖v‖ := by linarith [norm_add_le (z + u) v, norm_add_le z u]
    _ ≤ ‖wp‖ + ‖u‖ + ‖v‖ := by linarith
    _ ≤ ‖u + v‖ + ‖u‖ + ‖v‖ := by linarith
    _ ≤ (‖u‖ + ‖v‖) + ‖u‖ + ‖v‖ := by linarith [norm_add_le u v]
    _ = 2 * ‖u‖ + 2 * ‖v‖ := by ring

/-- Existence of a minimizer of `wlsObjective` in any finite-dimensional approximation space `P`
when `w ≥ 0`. -/
theorem exists_wlsMinimizer {ϱ : Measure D} (P : ApproxSpace D ϱ)
    {w : D → ℝ} (hw : ∀ x, 0 ≤ w x) {m : ℕ} (x : Fin m → D) (y : Fin m → ℂ) :
    ∃ pHat : P.carrier, IsWlsMinimizer P w x y pHat := by
  let E := EuclideanSpace ℂ (Fin m)
  let A : P.carrier →ₗ[ℂ] E :=
    { toFun := fun p ↦ WithLp.toLp 2 fun i ↦
        (Real.sqrt ((1 / (m : ℝ)) * w (x i)) : ℂ) * p.1 (x i)
      map_add' := fun p q ↦ by
        ext i
        change (Real.sqrt ((1 / (m : ℝ)) * w (x i)) : ℂ) * (p.1 (x i) + q.1 (x i)) =
          (Real.sqrt ((1 / (m : ℝ)) * w (x i)) : ℂ) * p.1 (x i) +
            (Real.sqrt ((1 / (m : ℝ)) * w (x i)) : ℂ) * q.1 (x i)
        ring
      map_smul' := fun c p ↦ by
        ext i
        change (Real.sqrt ((1 / (m : ℝ)) * w (x i)) : ℂ) * (c * p.1 (x i)) =
          c * ((Real.sqrt ((1 / (m : ℝ)) * w (x i)) : ℂ) * p.1 (x i))
        ring }
  let b : E := WithLp.toLp 2 fun i ↦
    (Real.sqrt ((1 / (m : ℝ)) * w (x i)) : ℂ) * y i
  let K : Submodule ℂ E := LinearMap.range A
  have hnorm_sq : ∀ p : P.carrier, ‖b - A p‖ ^ 2 = wlsObjective P w x y p := by
    intro p
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _), wlsObjective_def,
      mul_sum]
    refine sum_congr rfl fun i _ ↦ ?_
    have hnn : 0 ≤ (1 / (m : ℝ)) * w (x i) := mul_nonneg (by positivity) (hw (x i))
    have hsub : (b - A p).ofLp i =
        (Real.sqrt ((1 / (m : ℝ)) * w (x i)) : ℂ) * (y i - p.1 (x i)) := by
      change (Real.sqrt ((1 / (m : ℝ)) * w (x i)) : ℂ) * y i -
        (Real.sqrt ((1 / (m : ℝ)) * w (x i)) : ℂ) * p.1 (x i) = _
      ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, Real.sq_sqrt hnn, ← Complex.normSq_eq_norm_sq]
    ring
  obtain ⟨pHat, hpHat⟩ : (K.orthogonalProjectionOnto b : E) ∈ K :=
    (K.orthogonalProjectionOnto b).2
  refine ⟨pHat, fun p ↦ ?_⟩
  let u : K := K.orthogonalProjectionOnto b
  let v : K := ⟨A p, ⟨p, rfl⟩⟩
  have horth : ⟪b - (u : E), (u : E) - (v : E)⟫_ℂ = 0 := by
    have hmem : (u : E) - (v : E) ∈ K := K.sub_mem u.2 v.2
    have horth' := K.sub_starProjection_mem_orthogonal b
    rw [Submodule.mem_orthogonal'] at horth'
    exact horth' _ hmem
  have hpyth : ‖b - (v : E)‖ ^ 2 = ‖b - (u : E)‖ ^ 2 + ‖(u : E) - (v : E)‖ ^ 2 := by
    have hsplit : b - (v : E) = (b - (u : E)) + ((u : E) - (v : E)) := by abel
    rw [hsplit, norm_add_sq (𝕜 := ℂ), horth]
    simp
  have hle : ‖b - A pHat‖ ^ 2 ≤ ‖b - A p‖ ^ 2 := by
    rw [hpHat]
    change ‖b - (u : E)‖ ^ 2 ≤ ‖b - (v : E)‖ ^ 2
    linarith [sq_nonneg ‖(u : E) - (v : E)‖]
  rwa [← hnorm_sq pHat, ← hnorm_sq p]

end WeightedLeastSquares

/-! ### 4. Christoffel Function, Weighted Constant `κ_w`, and Christoffel Sampling -/

section Christoffel

variable {D : Type*} [MeasurableSpace D]

/-- The reciprocal Christoffel function
`𝒦(𝒫, L²_ϱ(D))(x) = sup { |p(x)|² : p ∈ 𝒫, ‖p‖_{L²_ϱ(D)}² = 1 }`. -/
def christoffelFun {ϱ : Measure D} (P : ApproxSpace D ϱ) (x : D) : ℝ :=
  sSup {r : ℝ | ∃ p : P.carrier, ‖P.toLp p‖ ^ 2 = 1 ∧ r = Complex.normSq (p.1 x)}

/-- Definitional unfolding of `christoffelFun`. -/
lemma christoffelFun_def {ϱ : Measure D} (P : ApproxSpace D ϱ) (x : D) :
    christoffelFun P x =
      sSup {r : ℝ | ∃ p : P.carrier, ‖P.toLp p‖ ^ 2 = 1 ∧ r = Complex.normSq (p.1 x)} := rfl

/-- Equivalent orthonormal-basis formula `\eqref{Kappa-def-alt}`:
`𝒦(𝒫, L²_ϱ(D))(x) = ∑_{i=1}^n |φ_i(x)|²` for any orthonormal basis `{φ_i}_{i=1}^n` of `𝒫` in
`L²_ϱ(D)`. -/
theorem christoffelFun_eq_sum_onb {ϱ : Measure D} (P : ApproxSpace D ϱ) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℂ P.lpSubmodule) (x : D) :
    christoffelFun P x = ∑ i : ι, Complex.normSq ((P.lpSubmoduleEquiv (b i)).1 x) := by
  let φ : ι → P.carrier := fun i ↦ P.lpSubmoduleEquiv (b i)
  have hφ_toLp : ∀ i : ι, P.toLp (φ i) = (b i : Lp ℂ 2 ϱ) := fun i ↦
    P.toLp_lpSubmoduleEquiv (b i)
  have hexpand : ∀ p : P.carrier,
      p = ∑ i : ι, ⟪(b i : Lp ℂ 2 ϱ), P.toLp p⟫_ℂ • φ i := by
    intro p
    apply P.toLp_injective
    rw [map_sum]
    simp_rw [map_smul, hφ_toLp]
    have hmem : P.toLp p ∈ P.lpSubmodule := ⟨p, rfl⟩
    have hrepr := congr_arg Subtype.val (b.sum_repr ⟨P.toLp p, hmem⟩).symm
    simpa [Submodule.coe_sum, Submodule.coe_smul, b.repr_apply_apply] using hrepr
  have hnorm_sq : ∀ p : P.carrier,
      ‖P.toLp p‖ ^ 2 = ∑ i : ι, Complex.normSq ⟪(b i : Lp ℂ 2 ϱ), P.toLp p⟫_ℂ := by
    intro p
    have hmem : P.toLp p ∈ P.lpSubmodule := ⟨p, rfl⟩
    have hpar := congr_arg (fun t : ℝ ↦ t ^ 2) (b.repr.norm_map ⟨P.toLp p, hmem⟩)
    rw [EuclideanSpace.norm_sq_eq] at hpar
    simp_rw [b.repr_apply_apply, ← Complex.normSq_eq_norm_sq] at hpar
    exact hpar.symm
  have hcs : ∀ p : P.carrier,
      Complex.normSq (p.1 x) ≤ ‖P.toLp p‖ ^ 2 * ∑ i : ι, Complex.normSq ((φ i).1 x) := by
    intro p
    have hp_x : p.1 x = ∑ i : ι, ⟪(b i : Lp ℂ 2 ϱ), P.toLp p⟫_ℂ * (φ i).1 x := by
      conv_lhs => rw [hexpand p]
      simp [Finset.sum_apply]
    rw [hp_x, hnorm_sq p, Complex.normSq_eq_norm_sq]
    calc ‖∑ i : ι, ⟪(b i : Lp ℂ 2 ϱ), P.toLp p⟫_ℂ * (φ i).1 x‖ ^ 2
        ≤ (∑ i : ι, ‖⟪(b i : Lp ℂ 2 ϱ), P.toLp p⟫_ℂ * (φ i).1 x‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
      _ = (∑ i : ι, ‖⟪(b i : Lp ℂ 2 ϱ), P.toLp p⟫_ℂ‖ * ‖(φ i).1 x‖) ^ 2 := by
            simp_rw [norm_mul]
      _ ≤ (∑ i : ι, ‖⟪(b i : Lp ℂ 2 ϱ), P.toLp p⟫_ℂ‖ ^ 2) *
            (∑ i : ι, ‖(φ i).1 x‖ ^ 2) :=
            Finset.sum_mul_sq_le_sq_mul_sq univ _ _
      _ = (∑ i : ι, Complex.normSq ⟪(b i : Lp ℂ 2 ϱ), P.toLp p⟫_ℂ) *
            (∑ i : ι, Complex.normSq ((φ i).1 x)) := by
            simp_rw [Complex.normSq_eq_norm_sq]
  let S := {r : ℝ | ∃ p : P.carrier, ‖P.toLp p‖ ^ 2 = 1 ∧ r = Complex.normSq (p.1 x)}
  let Kx : ℝ := ∑ i : ι, Complex.normSq ((φ i).1 x)
  change sSup S = Kx
  have hKx_nn : 0 ≤ Kx := sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _
  have hbdd : BddAbove S := ⟨Kx, by
    rintro r ⟨p, hp1, rfl⟩
    have hle := hcs p
    rw [hp1, one_mul] at hle
    exact hle⟩
  rcases eq_or_lt_of_le hKx_nn with hzero | hpos
  · by_cases hne : S.Nonempty
    · refine le_antisymm (csSup_le hne fun r ⟨p, hp1, hr⟩ ↦ ?_) ?_
      · have hle := hcs p
        rw [hp1, one_mul] at hle
        change Complex.normSq (p.1 x) ≤ Kx at hle
        rw [hr]; exact hle
      · obtain ⟨r₀, p₀, hp₀, hr₀⟩ := hne
        have hr₀_eq : r₀ = Kx := by
          have hle := hcs p₀
          rw [hp₀, one_mul] at hle
          change Complex.normSq (p₀.1 x) ≤ Kx at hle
          rw [hr₀]
          linarith [Complex.normSq_nonneg (p₀.1 x)]
        exact hr₀_eq ▸ le_csSup hbdd ⟨p₀, hp₀, hr₀⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, Real.sSup_empty, ← hzero]
  · let q : P.carrier := ∑ i : ι, (star ((φ i).1 x)) • φ i
    have hq_toLp : P.toLp q = ∑ i : ι, (star ((φ i).1 x)) • (b i : Lp ℂ 2 ϱ) := by
      rw [map_sum]
      simp_rw [map_smul, hφ_toLp]
    have hq_norm_sq : ‖P.toLp q‖ ^ 2 = Kx := by
      have hmem : P.toLp q ∈ P.lpSubmodule := ⟨q, rfl⟩
      have hpar := congr_arg (fun t : ℝ ↦ t ^ 2) (b.repr.norm_map ⟨P.toLp q, hmem⟩)
      rw [EuclideanSpace.norm_sq_eq] at hpar
      simp_rw [b.repr_apply_apply, ← Complex.normSq_eq_norm_sq] at hpar
      have hcoeff : ∀ i : ι, ⟪b i, (⟨P.toLp q, hmem⟩ : P.lpSubmodule)⟫_ℂ = star ((φ i).1 x) := by
        intro i
        change ⟪(b i : Lp ℂ 2 ϱ), P.toLp q⟫_ℂ = star ((φ i).1 x)
        rw [hq_toLp, inner_sum, Finset.sum_eq_single i]
        · rw [inner_smul_right]
          have horth1 : ⟪(b i : Lp ℂ 2 ϱ), (b i : Lp ℂ 2 ϱ)⟫_ℂ = 1 := by
            rw [inner_self_eq_norm_sq_to_K]
            change ((‖b i‖ : ℂ) ^ 2) = 1
            rw [b.orthonormal.1 i]
            norm_num
          rw [horth1, mul_one]
        · intro j _ hji
          rw [inner_smul_right]
          have horth0 : ⟪(b i : Lp ℂ 2 ϱ), (b j : Lp ℂ 2 ϱ)⟫_ℂ = 0 := b.orthonormal.2 hji.symm
          rw [horth0, mul_zero]
        · intro hi
          exact False.elim (hi (mem_univ i))
      simp_rw [hcoeff, Complex.star_def, Complex.normSq_conj] at hpar
      exact hpar.symm
    have hq_eval : q.1 x = (Kx : ℂ) := by
      simp only [q, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Kx, Complex.ofReal_sum]
      refine sum_congr rfl fun i _ ↦ ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    let pStar : P.carrier := ((Real.sqrt Kx)⁻¹ : ℂ) • q
    have hpStar_norm : ‖P.toLp pStar‖ ^ 2 = 1 := by
      rw [map_smul, norm_smul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _),
        mul_pow, inv_pow, Real.sq_sqrt hKx_nn, hq_norm_sq]
      exact inv_mul_cancel₀ hpos.ne'
    have hpStar_eval : Kx = Complex.normSq (pStar.1 x) := by
      simp only [pStar, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, hq_eval,
        Complex.normSq_mul, Complex.normSq_inv, Complex.normSq_ofReal]
      rw [Real.mul_self_sqrt hKx_nn]
      field_simp [hpos.ne']
    refine le_antisymm (csSup_le ⟨Kx, pStar, hpStar_norm, hpStar_eval⟩ ?_) ?_
    · rintro r ⟨p, hp1, rfl⟩
      have hle := hcs p
      rw [hp1, one_mul] at hle
      exact hle
    · exact le_csSup hbdd ⟨pStar, hpStar_norm, hpStar_eval⟩

/-- Pointwise evaluation bound `|p(x)|² ≤ 𝒦(𝒫, L²_ϱ(D))(x) * ‖p‖_{L²_ϱ(D)}²` for all `p ∈ 𝒫`
and `x ∈ D`. -/
theorem normSq_eval_le_christoffelFun_mul_normSq {ϱ : Measure D} (P : ApproxSpace D ϱ)
    (p : P.carrier) (x : D) :
    Complex.normSq (p.1 x) ≤ christoffelFun P x * ‖P.toLp p‖ ^ 2 := by
  let b : OrthonormalBasis (Fin (Module.finrank ℂ P.lpSubmodule)) ℂ P.lpSubmodule :=
    stdOrthonormalBasis ℂ P.lpSubmodule
  rw [christoffelFun_eq_sum_onb P b x]
  let φ := fun i ↦ P.lpSubmoduleEquiv (b i)
  have hφ_toLp : ∀ i, P.toLp (φ i) = (b i : Lp ℂ 2 ϱ) := fun i ↦
    P.toLp_lpSubmoduleEquiv (b i)
  have hexpand : p = ∑ i, ⟪(b i : Lp ℂ 2 ϱ), P.toLp p⟫_ℂ • φ i := by
    apply P.toLp_injective
    rw [map_sum]
    simp_rw [map_smul, hφ_toLp]
    have hmem : P.toLp p ∈ P.lpSubmodule := ⟨p, rfl⟩
    have hrepr := congr_arg Subtype.val (b.sum_repr ⟨P.toLp p, hmem⟩).symm
    simpa [Submodule.coe_sum, Submodule.coe_smul, b.repr_apply_apply] using hrepr
  have hnorm_sq : ‖P.toLp p‖ ^ 2 = ∑ i, Complex.normSq ⟪(b i : Lp ℂ 2 ϱ), P.toLp p⟫_ℂ := by
    have hmem : P.toLp p ∈ P.lpSubmodule := ⟨p, rfl⟩
    have hpar := congr_arg (fun t : ℝ ↦ t ^ 2) (b.repr.norm_map ⟨P.toLp p, hmem⟩)
    rw [EuclideanSpace.norm_sq_eq] at hpar
    simp_rw [b.repr_apply_apply, ← Complex.normSq_eq_norm_sq] at hpar
    exact hpar.symm
  have hp_x : p.1 x = ∑ i, ⟪(b i : Lp ℂ 2 ϱ), P.toLp p⟫_ℂ * (φ i).1 x := by
    conv_lhs => rw [hexpand]
    simp [Finset.sum_apply]
  rw [hp_x, hnorm_sq, Complex.normSq_eq_norm_sq, mul_comm]
  calc ‖∑ i, ⟪(b i : Lp ℂ 2 ϱ), P.toLp p⟫_ℂ * (φ i).1 x‖ ^ 2
      ≤ (∑ i, ‖⟪(b i : Lp ℂ 2 ϱ), P.toLp p⟫_ℂ * (φ i).1 x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ = (∑ i, ‖⟪(b i : Lp ℂ 2 ϱ), P.toLp p⟫_ℂ‖ * ‖(φ i).1 x‖) ^ 2 := by
          simp_rw [norm_mul]
    _ ≤ (∑ i, ‖⟪(b i : Lp ℂ 2 ϱ), P.toLp p⟫_ℂ‖ ^ 2) * (∑ i, ‖(φ i).1 x‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq univ _ _
    _ = (∑ i, Complex.normSq ⟪(b i : Lp ℂ 2 ϱ), P.toLp p⟫_ℂ) *
          (∑ i, Complex.normSq ((φ i).1 x)) := by
          simp_rw [Complex.normSq_eq_norm_sq]

/-- Nonnegativity of `christoffelFun P x`. -/
theorem christoffelFun_nonneg {ϱ : Measure D} (P : ApproxSpace D ϱ) (x : D) :
    0 ≤ christoffelFun P x := by
  let b := stdOrthonormalBasis ℂ P.lpSubmodule
  rw [christoffelFun_eq_sum_onb P b x]
  exact sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _

/-- Almost-everywhere measurability of `christoffelFun P` with respect to `ϱ`. -/
theorem aemeasurable_christoffelFun {ϱ : Measure D} (P : ApproxSpace D ϱ) :
    AEMeasurable (christoffelFun P) ϱ := by
  let b := stdOrthonormalBasis ℂ P.lpSubmodule
  have hfun : christoffelFun P =
      fun x ↦ ∑ i, Complex.normSq ((P.lpSubmoduleEquiv (b i)).1 x) :=
    funext (christoffelFun_eq_sum_onb P b)
  rw [hfun]
  refine Finset.aemeasurable_fun_sum univ fun i _ ↦ ?_
  have hmem := P.memLp_two (P.lpSubmoduleEquiv (b i)).1 (P.lpSubmoduleEquiv (b i)).2
  exact Complex.continuous_normSq.measurable.comp_aemeasurable
    hmem.aestronglyMeasurable.aemeasurable

/-- Measurability of `christoffelFun P` when every element of `P.carrier` is Borel measurable. -/
theorem measurable_christoffelFun_of_measurable {ϱ : Measure D} (P : ApproxSpace D ϱ)
    (hmeas : ∀ p ∈ P.carrier, Measurable p) :
    Measurable (christoffelFun P) := by
  let b := stdOrthonormalBasis ℂ P.lpSubmodule
  have hfun : christoffelFun P =
      fun x ↦ ∑ i, Complex.normSq ((P.lpSubmoduleEquiv (b i)).1 x) :=
    funext (christoffelFun_eq_sum_onb P b)
  rw [hfun]
  refine Finset.measurable_sum univ fun i _ ↦ ?_
  exact Complex.continuous_normSq.measurable.comp
    (hmeas _ (P.lpSubmoduleEquiv (b i)).2)

/-- Integral identity for the Christoffel function (Section 2.2):
`∫ x, 𝒦(𝒫, L²_ϱ(D))(x) dϱ(x) = dim(𝒫)`. -/
theorem integral_christoffelFun {ϱ : Measure D} (P : ApproxSpace D ϱ) :
    ∫ x, christoffelFun P x ∂ϱ = (P.dim : ℝ) := by
  let b := stdOrthonormalBasis ℂ P.lpSubmodule
  have hfun : christoffelFun P =
      fun x ↦ ∑ i, Complex.normSq ((P.lpSubmoduleEquiv (b i)).1 x) :=
    funext (christoffelFun_eq_sum_onb P b)
  rw [hfun]
  have hint_term : ∀ i : Fin (Module.finrank ℂ P.lpSubmodule),
      ∫ x, Complex.normSq ((P.lpSubmoduleEquiv (b i)).1 x) ∂ϱ = 1 := by
    intro i
    let φi := P.lpSubmoduleEquiv (b i)
    have hmem := P.memLp_two φi.1 φi.2
    have hbeq : P.toLp φi = (b i : Lp ℂ 2 ϱ) := P.toLp_lpSubmoduleEquiv (b i)
    have hnorm1 : ‖(b i : Lp ℂ 2 ϱ)‖ = 1 := b.orthonormal.1 i
    have hinner1 : (⟪(b i : Lp ℂ 2 ϱ), (b i : Lp ℂ 2 ϱ)⟫_ℂ).re = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hnorm1]; norm_num
    rw [MeasureTheory.L2.inner_def] at hinner1
    have hae : (fun x ↦ (⟪(b i : Lp ℂ 2 ϱ) x, (b i : Lp ℂ 2 ϱ) x⟫_ℂ).re) =ᵐ[ϱ]
        fun x ↦ Complex.normSq (φi.1 x) := by
      have hcoe : (⇑(b i : Lp ℂ 2 ϱ) : D → ℂ) =ᵐ[ϱ] φi.1 := by
        rw [← hbeq]; exact hmem.coeFn_toLp
      filter_upwards [hcoe] with x hx
      rw [hx, inner_self_eq_norm_sq_to_K, Complex.normSq_eq_norm_sq]
      norm_cast
    have hcomm := Complex.reCLM.integral_comp_comm
      (L2.integrable_inner (b i : Lp ℂ 2 ϱ) (b i : Lp ℂ 2 ϱ))
    have hcomm' : ∫ x, (⟪(b i : Lp ℂ 2 ϱ) x, (b i : Lp ℂ 2 ϱ) x⟫_ℂ).re ∂ϱ =
        (∫ x, ⟪(b i : Lp ℂ 2 ϱ) x, (b i : Lp ℂ 2 ϱ) x⟫_ℂ ∂ϱ).re := hcomm
    rw [← integral_congr_ae hae, hcomm']
    exact hinner1
  have hint_set : ∀ t : Finset (Fin (Module.finrank ℂ P.lpSubmodule)),
      Integrable (fun x ↦ ∑ i ∈ t, Complex.normSq ((P.lpSubmoduleEquiv (b i)).1 x)) ϱ := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact integrable_zero D ℝ ϱ
    | @insert c t' hc ih' =>
      simp only [Finset.sum_insert hc]
      refine Integrable.add ?_ ih'
      let φc := P.lpSubmoduleEquiv (b c)
      have hint := (P.memLp_two φc.1 φc.2).integrable_norm_rpow (by norm_num) (by norm_num)
      simpa [Complex.normSq_eq_norm_sq] using hint
  have hsum_int : ∀ s : Finset (Fin (Module.finrank ℂ P.lpSubmodule)),
      ∫ x, ∑ i ∈ s, Complex.normSq ((P.lpSubmoduleEquiv (b i)).1 x) ∂ϱ =
        ∑ i ∈ s, ∫ x, Complex.normSq ((P.lpSubmoduleEquiv (b i)).1 x) ∂ϱ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      rw [integral_add, ih]
      · let φa := P.lpSubmoduleEquiv (b a)
        have hint := (P.memLp_two φa.1 φa.2).integrable_norm_rpow (by norm_num) (by norm_num)
        simpa [Complex.normSq_eq_norm_sq] using hint
      · exact hint_set s
  rw [hsum_int univ]
  simp_rw [hint_term, sum_const, card_fin, nsmul_eq_mul, mul_one, P.finrank_lpSubmodule]

/-- Weighted Christoffel constant `\eqref{kappa_w_def}`:
`κ_w(𝒫, L²_ϱ(D)) = essSup_{x ~ ϱ} { w(x) * 𝒦(𝒫, L²_ϱ(D))(x) }`. -/
def weightedChristoffelConst {ϱ : Measure D} (P : ApproxSpace D ϱ) (w : D → ℝ) : ℝ :=
  (essSup (fun x ↦ ENNReal.ofReal (w x * christoffelFun P x)) ϱ).toReal

/-- Definitional unfolding of `weightedChristoffelConst`. -/
lemma weightedChristoffelConst_def {ϱ : Measure D} (P : ApproxSpace D ϱ) (w : D → ℝ) :
    weightedChristoffelConst P w =
      (essSup (fun x ↦ ENNReal.ofReal (w x * christoffelFun P x)) ϱ).toReal := rfl

/-- If `w(x) * 𝒦(𝒫, L²_ϱ(D))(x) ≤ M` holds `ϱ`-almost everywhere with `0 ≤ M`, then
`weightedChristoffelConst P w ≤ M`. -/
theorem weightedChristoffelConst_le_of_ae {ϱ : Measure D} (P : ApproxSpace D ϱ) {w : D → ℝ}
    {M : ℝ} (hM : 0 ≤ M) (hae : ∀ᵐ x ∂ϱ, w x * christoffelFun P x ≤ M) :
    weightedChristoffelConst P w ≤ M := by
  rw [weightedChristoffelConst_def]
  have hess : essSup (fun x ↦ ENNReal.ofReal (w x * christoffelFun P x)) ϱ ≤ ENNReal.ofReal M :=
    essSup_le_of_ae_le _ (by
      filter_upwards [hae] with x hx
      exact ENNReal.ofReal_le_ofReal hx)
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hess).trans_eq (ENNReal.toReal_ofReal hM)

/-- If `w(x) * 𝒦(x) ≤ M` holds `ϱ`-almost everywhere, then
`w(x) * 𝒦(x) ≤ weightedChristoffelConst P w` holds `ϱ`-almost everywhere. -/
theorem ae_mul_christoffelFun_le_weightedChristoffelConst {ϱ : Measure D} (P : ApproxSpace D ϱ)
    {w : D → ℝ} {M : ℝ} (hM : ∀ᵐ x ∂ϱ, w x * christoffelFun P x ≤ M) :
    ∀ᵐ x ∂ϱ, w x * christoffelFun P x ≤ weightedChristoffelConst P w := by
  have hess_lt : essSup (fun x ↦ ENNReal.ofReal (w x * christoffelFun P x)) ϱ ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := max M 0)) (essSup_le_of_ae_le _ ?_)
    filter_upwards [hM] with x hx
    exact ENNReal.ofReal_le_ofReal (hx.trans (le_max_left _ _))
  filter_upwards [ae_le_essSup (f := fun x ↦ ENNReal.ofReal (w x * christoffelFun P x)) (μ := ϱ)]
    with x hx
  have htoReal := ENNReal.toReal_mono hess_lt hx
  exact (le_max_left _ _).trans htoReal

/-- Optimal Christoffel sampling density `\eqref{mu-opt}`: `v_opt(x) = n⁻¹ * 𝒦(x)`. -/
def christoffelSamplingDensity {ϱ : Measure D} (P : ApproxSpace D ϱ) (x : D) : ℝ :=
  (P.dim : ℝ)⁻¹ * christoffelFun P x

/-- Under Christoffel sampling `dμ(x) = n⁻¹ 𝒦(x) dϱ(x)` (Section 2.2), `μ` is a probability
measure and `κ_w(𝒫, L²_ϱ(D)) ≤ dim(𝒫)`. -/
theorem christoffelSampling_weightedChristoffelConst {ϱ : Measure D} [IsProbabilityMeasure ϱ]
    (P : ApproxSpace D ϱ) :
    IsProbabilityMeasure (samplingMeasure ϱ (christoffelSamplingDensity P)) ∧
      weightedChristoffelConst P (weightFn (christoffelSamplingDensity P)) ≤ (P.dim : ℝ) := by
  have hn_pos : (0 : ℝ) < (P.dim : ℝ) := Nat.cast_pos.mpr P.one_le_dim
  have hv_nn : ∀ x, 0 ≤ christoffelSamplingDensity P x := fun x ↦
    mul_nonneg (inv_nonneg.mpr hn_pos.le) (christoffelFun_nonneg P x)
  have hv_int : ∫ x, christoffelSamplingDensity P x ∂ϱ = 1 := by
    simp only [christoffelSamplingDensity, integral_const_mul, integral_christoffelFun]
    exact inv_mul_cancel₀ hn_pos.ne'
  refine ⟨isProbabilityMeasure_samplingMeasure hv_nn hv_int, ?_⟩
  refine weightedChristoffelConst_le_of_ae P hn_pos.le (Filter.Eventually.of_forall fun x ↦ ?_)
  by_cases hKx : christoffelFun P x = 0
  · simp [hKx, hn_pos.le]
  · simp only [weightFn_def, christoffelSamplingDensity, mul_inv, inv_inv]
    rw [mul_assoc, inv_mul_cancel₀ hKx, mul_one]

end Christoffel

end Papers.arxiv_2502_10613
