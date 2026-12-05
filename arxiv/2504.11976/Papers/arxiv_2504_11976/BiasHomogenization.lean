module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamie M. Taylor, David Pardo, "Stochastic
   Quadrature Rules for Solving PDEs using Neural Networks", arXiv:2504.11976 (v3),
   https://arxiv.org/abs/2504.11976v3. Original paper copyright (c) 2026 Jamie M. Taylor, David
   Pardo, licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2504_11976.WeightedDrm
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Topology.UniformSpace.UniformConvergence

import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import TauCeti.Analysis.Sobolev.Poincare.W1p0
import TauCeti.Analysis.Sobolev.W1p.Interval.Basic
import TauCeti.Analysis.Sobolev.W1p.Interval.Representative
import TauCeti.Analysis.Sobolev.W1p.Interval.Trace
import TauCeti.Analysis.Sobolev.W1p.MeasurePreserving
import TauCeti.Analysis.Sobolev.W1p.VanishingBoundary
import TauCeti.Analysis.Sobolev.WeakDeriv.Interval
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Primitive

/-!
# Section 5 One-Dimensional Flux Representation and Periodic Homogenization

Formalizes the 1D flux representation and full periodic homogenization convergence and
non-convergence results from Section 5 of Jamie M. Taylor and David Pardo, *Stochastic Quadrature
Rules for Solving PDEs using Neural Networks* (`arXiv:2504.11976v3`).

## Main declarations

1. **1D flux solver**: `fluxPrimitive`, `fluxConst`, `biasedDrmSolution_flux_ae`,
   `homogenizedSolution_flux_ae`.
2. **Periodic homogenization convergence**: `tendsto_uniform_primitive_biased`,
   `tendsto_fluxConst_biased`, `tendsto_uniform_biasedDrmSolution`,
   `tendsto_value_biasedDrmSolution`, `tendsto_value_biasedDrmSolution_inv_nat`,
   `tendsto_inner_gradient_biasedDrmSolution`, `tendsto_strongDual_w1p_biasedDrmSolution`,
   `tendsto_strongDual_biasedDrmSolution`, `tendsto_strongDual_biasedDrmSolution_inv_nat`.
3. **Failure of strong $H^1$ convergence and $L^2$ convergence to $u^*$**:
   `tendsto_norm_gradient_sq_biasedDrmSolution`,
   `not_tendsto_biasedDrmSolution_w1p_of_ne_zero`, `not_tendsto_biasedDrmSolution_of_ne_zero`,
   `not_tendsto_biasedDrmSolution_inv_nat_of_ne_zero`,
   `not_tendsto_value_biasedDrmSolution_poisson_of_ne_zero`,
   `biasedDrmSolution_eq_zero_of_ae_eq_zero`, `homogenizedSolution_eq_zero_of_ae_eq_zero`.

## Source correspondence

* `StochasticIntegrationFinal.tex` (lines 533–543).

## Formalization notes

None.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_11976

noncomputable section

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology ContDiff ENNReal InnerProductSpace Gradient intervalIntegral

local notation3 "E^" d:max => EuclideanSpace ℝ (Fin d)
local notation "μ₁" => volume.restrict (unitCubeOpen 1 : Set (E^1))
local notation "W₁" => TauCeti.W1p volume (unitCubeOpen 1) 2
local notation "W₀₁" => TauCeti.W1p0 volume (unitCubeOpen 1) 2

private lemma unitCubeOpen_one_subset_slab :
    ∀ x ∈ (unitCubeOpen 1 : Set (E^1)), x (0 : Fin 1) ∈ Set.Icc (0 : ℝ) 1 :=
  fun _ hx ↦ Set.Ioo_subset_Icc_self (mem_unitCubeOpen_iff.mp hx 0)

private lemma w1p0_gradient_zero_ae :
    (TauCeti.W1p.gradient (0 : W₁) : E^1 → E^1) =ᵐ[μ₁] fun _ ↦ 0 := by
  rw [← TauCeti.W1p.gradientL_apply, map_zero]; exact Lp.coeFn_zero (E^1) 2 μ₁

private lemma memLp_weighted_mul {W : ℝ → ℝ} {f : E^1 → ℝ} {c_hi : ℝ} (hf : MemLp f 2 μ₁)
    (hW_m : AEStronglyMeasurable (fun x : E^1 ↦ W (x 0)) μ₁)
    (hW_b : ∀ x ∈ (unitCubeOpen 1 : Set (E^1)), ‖W (x 0)‖ ≤ c_hi) :
    MemLp (fun x : E^1 ↦ f x * W (x 0)) 2 μ₁ :=
  hf.mul (memLp_top_of_bound hW_m c_hi
    ((ae_restrict_mem (unitCubeOpen 1).isOpen.measurableSet).mono hW_b))

private lemma aestronglyMeasurable_periodicBiasKernel (h : ℝ) :
    AEStronglyMeasurable (fun x : E^1 ↦ periodicBiasKernel h (x 0)) μ₁ :=
  (continuous_biasKernel0.measurable.comp ((measurable_const.mul (measurable_fract.comp
    ((EuclideanSpace.proj (0 : Fin 1)).continuous.measurable.div_const h))).sub
    measurable_const)).aestronglyMeasurable.congr
    (Eventually.of_forall fun x ↦ (periodicBiasKernel_def h (x 0)).symm)

private lemma periodicBiasKernel_bounds_real (h t : ℝ) :
    2 - 2 * Real.log 2 ≤ periodicBiasKernel h t ∧ periodicBiasKernel h t ≤ 2 :=
  (periodicBiasKernel_bounds h t).2

private lemma periodicBiasKernel_norm_le (h : ℝ) :
    ∀ x ∈ (unitCubeOpen 1 : Set (E^1)), ‖periodicBiasKernel h (x 0)‖ ≤ 2 := fun x _ ↦ by
  rw [Real.norm_eq_abs, abs_of_nonneg ((periodicBiasKernel_bounds h 0).1.le.trans
    (periodicBiasKernel_bounds_real h (x 0)).1)]
  exact (periodicBiasKernel_bounds_real h (x 0)).2

private noncomputable def euclidOneLI : E^1 ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun t := WithLp.toLp 2 ![t]
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    rw [EuclideanSpace.norm_eq]; simp [Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]

private lemma setIntegral_preimage_euclidOneLI {s : Set ℝ} {t : Set (E^1)}
    (h : t = euclidOneLI ⁻¹' s) (φ : ℝ → ℝ) : (∫ x in t, φ (x 0)) = ∫ r in s, φ r := by
  rw [h]; exact euclidOneLI.measurePreserving.setIntegral_preimage_emb
    euclidOneLI.toHomeomorph.measurableEmbedding φ s

private lemma setIntegral_symmCube1_eq_intervalIntegral (φ : ℝ → ℝ) :
    (∫ y in Quadrature.symmCube 1, φ (y 0)) = ∫ t in (-1 : ℝ)..1, φ t := by
  have hpre : Quadrature.symmCube 1 = euclidOneLI ⁻¹' Set.Icc (-1 : ℝ) 1 := by
    ext x; exact ⟨fun h ↦ h 0, fun h i ↦ by fin_cases i; exact h⟩
  rw [setIntegral_preimage_euclidOneLI hpre, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

private lemma intervalIntegral_symmCube1_eq_two_mul_unit (φ : ℝ → ℝ) :
    (∫ t in (-1 : ℝ)..1, φ t) = 2 * ∫ s in (0 : ℝ)..1, φ (2 * s - 1) := by
  have h := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := 1) (f := φ)
    (by norm_num : (2 : ℝ) ≠ 0) (-1 : ℝ)
  have h' : (∫ s in (0 : ℝ)..1, φ (2 * s - 1)) = (2 : ℝ)⁻¹ * ∫ t in (-1 : ℝ)..1, φ t := by
    simpa only [sub_eq_add_neg, smul_eq_mul, mul_zero, zero_add, mul_one,
      show (2 : ℝ) + -1 = 1 by norm_num] using h
  linarith

private lemma mem_Icc_negOne_one_zero : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩

/-! ### 3. One-Dimensional Sobolev Bridge and Explicit Flux Representation -/

local notation "I₀₁" => Opens.mk (Set.Ioo (0 : ℝ) 1) isOpen_Ioo
local notation "μ₀₁" => volume.restrict (Set.Ioo (0 : ℝ) 1)
local notation "W₀₁I" => TauCeti.W1p volume (Opens.mk (Set.Ioo (0 : ℝ) 1) isOpen_Ioo) 2

private lemma euclidOneLI_symm_coord (x : E^1) : WithLp.toLp 2 ![x 0] = x := euclidOneLI.left_inv x

private lemma euclidOneLI_preimage_I01 :
    (unitCubeOpen 1 : Set (E^1)) = euclidOneLI.toAffineIsometryEquiv ⁻¹' (I₀₁ : Set ℝ) := by
  ext x; exact ⟨fun hx ↦ mem_unitCubeOpen_iff.mp hx 0,
    fun hx ↦ mem_unitCubeOpen_iff.mpr fun i ↦ by fin_cases i; exact hx⟩

private lemma euclidOneLI_symm_preimage_unitCube :
    (I₀₁ : Set ℝ) = euclidOneLI.toAffineIsometryEquiv.symm ⁻¹' (unitCubeOpen 1 : Set (E^1)) := by
  ext t; change t ∈ Set.Ioo (0 : ℝ) 1 ↔ WithLp.toLp 2 ![t] ∈ (unitCubeOpen 1 : Set (E^1))
  simp [mem_unitCubeOpen_iff]

private def toIntervalW1p : W₁ →L[ℝ] W₀₁I :=
  TauCeti.W1p.compAffineIsometryEquivL euclidOneLI.toAffineIsometryEquiv.symm
    euclidOneLI_symm_preimage_unitCube

private def fromIntervalW1p : W₀₁I →L[ℝ] W₁ :=
  TauCeti.W1p.compAffineIsometryEquivL euclidOneLI.toAffineIsometryEquiv euclidOneLI_preimage_I01

private lemma measurePreserving_euclidOneLI_unitCube :
    MeasurePreserving (fun x : E^1 ↦ x 0) μ₁ μ₀₁ := by
  have h := euclidOneLI.measurePreserving.restrict_preimage_emb
    euclidOneLI.toHomeomorph.measurableEmbedding (Set.Ioo (0 : ℝ) 1)
  rwa [show (euclidOneLI : E^1 → ℝ) ⁻¹' Set.Ioo 0 1 = (unitCubeOpen 1 : Set (E^1)) from
    euclidOneLI_preimage_I01.symm] at h

private lemma measurePreserving_euclidOneLI_symm_unitCube :
    MeasurePreserving (fun t : ℝ ↦ WithLp.toLp 2 ![t]) μ₀₁ μ₁ := by
  have h := euclidOneLI.symm.measurePreserving.restrict_preimage_emb
    euclidOneLI.symm.toHomeomorph.measurableEmbedding (unitCubeOpen 1 : Set (E^1))
  rwa [show (euclidOneLI.symm : ℝ → E^1) ⁻¹' (unitCubeOpen 1 : Set (E^1)) = Set.Ioo 0 1 from
    euclidOneLI_symm_preimage_unitCube.symm] at h

private lemma setIntegral_unitCubeOpen1_eq_intervalIntegral (φ : ℝ → ℝ) :
    (∫ x in (unitCubeOpen 1 : Set (E^1)), φ (x 0)) = ∫ t in (0 : ℝ)..1, φ t := by
  rw [setIntegral_preimage_euclidOneLI euclidOneLI_preimage_I01]; dsimp only [Opens.coe_mk]
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]

private lemma memLp_comp_euclidSymm {f : E^1 → ℝ} (hf : MemLp f 2 μ₁) :
    MemLp (fun t : ℝ ↦ f (WithLp.toLp 2 ![t])) 2 μ₀₁ := by
  have h := euclidOneLI.symm.measurePreserving.memLp_comp_restrict_preimage_iff
    euclidOneLI.symm.toHomeomorph.measurableEmbedding (g := f) (p := 2)
    (s := (unitCubeOpen 1 : Set (E^1)))
  rw [show (euclidOneLI.symm : ℝ → E^1) ⁻¹' (unitCubeOpen 1 : Set (E^1)) = Set.Ioo 0 1 from
    euclidOneLI_symm_preimage_unitCube.symm] at h
  exact h.mpr hf

private lemma intervalIntegrable_unit_of_memLp2 {g : ℝ → ℝ} (hg : MemLp g 2 μ₀₁) :
    IntervalIntegrable g volume 0 1 := by
  have : IsFiniteMeasure μ₀₁ := ⟨by simp⟩
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le (ha := by simp) (hb := by simp)
    zero_le_one).mpr (hg.integrable (by norm_num))

private lemma intervalIntegral_primitive_add_const_mul_gradient {g : ℝ → ℝ}
    (hg_int : IntervalIntegrable g volume 0 1) (C : ℝ)
    {v : W₀₁I} (hv : v ∈ TauCeti.w1p0Submodule volume I₀₁ 2) :
    (∫ t in (0 : ℝ)..1, ((∫ s in (0 : ℝ)..t, g s) + C) * TauCeti.W1p.gradient v t) =
      -∫ t in (0 : ℝ)..1, g t * TauCeti.W1p.value v t := by
  have hAC := hg_int.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt hAC
    (TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL zero_lt_one v)
    ((IntervalIntegrable.ae_hasDerivAt_integral hg_int).mono fun _ ht hm ↦
      ht (Set.uIoc_subset_uIcc hm) 0 Set.left_mem_uIcc)
    (TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one v)
  have htr := TauCeti.W1p.intervalTraceL_eq_zero_of_mem_w1p0Submodule zero_lt_one hv
  simp only [TauCeti.W1p.intervalTraceL_apply, Prod.mk_eq_zero] at htr
  rw [projIcc_of_mem zero_lt_one.le (left_mem_Icc.2 zero_lt_one.le),
    projIcc_of_mem zero_lt_one.le (right_mem_Icc.2 zero_lt_one.le), htr.1, htr.2] at hibp
  simp only [mul_zero, sub_zero, zero_sub] at hibp
  have hrhs : (∫ t in (0 : ℝ)..1, g t *
      TauCeti.W1p.intervalRepresentativeL zero_lt_one v (projIcc 0 1 zero_lt_one.le t)) =
      ∫ t in (0 : ℝ)..1, g t * TauCeti.W1p.value v t := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae ((TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one v).mono
      fun _ h ↦ by dsimp at h ⊢; rw [h])
  have hg_ii := intervalIntegrable_unit_of_memLp2 (Lp.memLp (TauCeti.W1p.gradient v))
  rw [show (∫ t in (0 : ℝ)..1, ((∫ s in (0 : ℝ)..t, g s) + C) * TauCeti.W1p.gradient v t) =
      (∫ t in (0 : ℝ)..1, (∫ s in (0 : ℝ)..t, g s) * TauCeti.W1p.gradient v t) +
        ∫ t in (0 : ℝ)..1, C * TauCeti.W1p.gradient v t from by
    rw [← intervalIntegral.integral_add (hg_ii.continuousOn_mul hAC.continuousOn)
      (hg_ii.const_mul C)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring, hibp, hrhs,
    intervalIntegral.integral_const_mul,
    TauCeti.W1p.intervalIntegral_gradient_eq_zero_of_mem_w1p0Submodule zero_le_one hv,
    mul_zero, add_zero]

private lemma memLp_top_of_continuousOn_Icc {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Set.Icc 0 1)) :
    MemLp φ ⊤ μ₀₁ := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  exact memLp_top_of_bound ((hcont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo)
    M ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ hM t (Ioo_subset_Icc_self ht))

private lemma memLp2_of_continuousOn_Icc {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Set.Icc 0 1)) :
    MemLp φ 2 μ₀₁ := (memLp_top_of_continuousOn_Icc hcont).mono_exponent (by norm_num)

private lemma exists_w1p0_from_deriv {q : ℝ → ℝ} (hq : MemLp q 2 μ₀₁)
    (hq_zero : ∫ t in (0 : ℝ)..1, q t = 0) :
    ∃ u : W₀₁,
      (TauCeti.W1p.value (u : W₁) : E^1 → ℝ) =ᵐ[μ₁] (fun x ↦ ∫ s in (0 : ℝ)..(x 0), q s) ∧
      (TauCeti.W1p.gradient (u : W₁) : E^1 → E^1) =ᵐ[μ₁] (fun x ↦ WithLp.toLp 2 ![q (x 0)]) := by
  have : IsFiniteMeasure μ₀₁ := ⟨by simp⟩
  have hq_int : IntegrableOn q (Set.Ioo 0 1) volume := hq.integrable (by norm_num)
  let U : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, q s
  have hU_cont : ContinuousOn U (Set.Icc 0 1) :=
    TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
      hq_int (left_mem_Icc.2 zero_le_one)
  have hU_lp := memLp2_of_continuousOn_Icc hU_cont
  have hD0 : TauCeti.HasWeakFDerivOn volume I₀₁ U (fun t ↦ innerSL ℝ (q t)) :=
    TauCeti.hasWeakFDerivOn_iff.mpr fun y ↦ by
      simpa only [smul_eq_mul, mul_one] using ((TauCeti.hasWeakLineDerivOn_intervalIntegral_left
        hq_int).smul_direction y).congr_ae_deriv (Eventually.of_forall fun _ ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, RCLike.inner_apply,
            conj_trivial])
  let w0 : W₀₁I := TauCeti.W1p.mk (hU_lp.toLp U) (hq.toLp q)
    ((hD0.congr_ae hU_lp.coeFn_toLp.symm).congr_ae_deriv
      (hq.coeFn_toLp.symm.mono fun _ ht ↦ congrArg (innerSL ℝ) ht))
  have hw0_val : (TauCeti.W1p.value w0 : ℝ → ℝ) =ᵐ[μ₀₁] U := by simpa [w0] using hU_lp.coeFn_toLp
  have hw0_grad : (TauCeti.W1p.gradient w0 : ℝ → ℝ) =ᵐ[μ₀₁] q := by simpa [w0] using hq.coeFn_toLp
  have hw0_mem : w0 ∈ TauCeti.w1p0Submodule volume I₀₁ 2 := by
    refine TauCeti.W1p.mem_w1p0Submodule_of_continuousOn_closure (by simp)
      (by simpa using Metric.isBounded_Ioo 0 1)
      (by simpa [closure_Ioo zero_ne_one] using hU_cont) (fun t ht ↦ ?_) hw0_val
    simp only [Opens.coe_mk, frontier_Ioo zero_lt_one, mem_insert_iff, mem_singleton_iff] at ht
    rcases ht with rfl | rfl <;> [exact intervalIntegral.integral_same; exact hq_zero]
  refine ⟨⟨fromIntervalW1p w0,
      (TauCeti.W1p.compAffineIsometryEquivL_mem_w1p0Submodule_iff _ _).mpr hw0_mem⟩,
    (TauCeti.W1p.value_compAffineIsometryEquivL_ae euclidOneLI.toAffineIsometryEquiv
      euclidOneLI_preimage_I01 w0).trans
      (measurePreserving_euclidOneLI_unitCube.quasiMeasurePreserving.ae hw0_val), ?_⟩
  filter_upwards [TauCeti.W1p.gradient_compAffineIsometryEquivL_ae
    euclidOneLI.toAffineIsometryEquiv euclidOneLI_preimage_I01 w0,
    measurePreserving_euclidOneLI_unitCube.quasiMeasurePreserving.ae hw0_grad] with x h1 h2
  dsimp only [fromIntervalW1p]; rw [h1]
  change euclidOneLI.symm (TauCeti.W1p.gradient w0 (x 0)) = WithLp.toLp 2 ![q (x 0)]
  rw [h2]; rfl

/-- Indefinite integral primitive $P(t) = \int_0^t g(s)\,\mathrm{d}s$ for 1D flux formulas. -/
def fluxPrimitive (g : ℝ → ℝ) (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, g s

theorem fluxPrimitive_def (g : ℝ → ℝ) :
    fluxPrimitive g = fun t ↦ ∫ s in (0 : ℝ)..t, g s := by rfl

@[simp] theorem fluxPrimitive_apply (g : ℝ → ℝ) (t : ℝ) :
    fluxPrimitive g t = ∫ s in (0 : ℝ)..t, g s := by rfl

/-- Integration constant enforcing the homogeneous Dirichlet condition $u(1) = 0$ in 1D. -/
def fluxConst (a g : ℝ → ℝ) : ℝ :=
  -(∫ t in (0 : ℝ)..1, fluxPrimitive g t / a t) / (∫ t in (0 : ℝ)..1, (a t)⁻¹)

theorem fluxConst_def (a g : ℝ → ℝ) : fluxConst a g =
    -(∫ t in (0 : ℝ)..1, fluxPrimitive g t / a t) / (∫ t in (0 : ℝ)..1, (a t)⁻¹) := by rfl

private lemma memLp_inv_of_bounds {a : ℝ → ℝ} {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo)
    (ha_meas : AEStronglyMeasurable a μ₀₁)
    (ha_bounds : ∀ t ∈ Set.Ioo (0 : ℝ) 1, c_lo ≤ a t ∧ a t ≤ c_hi) :
    MemLp (fun t ↦ (a t)⁻¹) ⊤ μ₀₁ :=
  memLp_top_of_bound (aestronglyMeasurable_iff_aemeasurable.mpr ha_meas.aemeasurable.inv)
    c_lo⁻¹ ((ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ by
      change ‖(a t)⁻¹‖ ≤ c_lo⁻¹
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hc_lo.le.trans (ha_bounds t ht).1))]
      exact inv_anti₀ hc_lo (ha_bounds t ht).1)

private lemma intervalIntegral_flux_inv_pos {a : ℝ → ℝ} {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo)
    (ha_meas : AEStronglyMeasurable a μ₀₁)
    (ha_bounds : ∀ t ∈ Set.Ioo (0 : ℝ) 1, c_lo ≤ a t ∧ a t ≤ c_hi) :
    0 < ∫ t in (0 : ℝ)..1, (a t)⁻¹ := by
  have : IsFiniteMeasure μ₀₁ := ⟨by simp⟩
  have hc_hi_pos := hc_lo.trans_le
    ((ha_bounds (1 / 2) (by norm_num)).1.trans (ha_bounds (1 / 2) (by norm_num)).2)
  have hle : (∫ _ in Set.Ioo (0 : ℝ) 1, c_hi⁻¹) ≤ ∫ t in Set.Ioo (0 : ℝ) 1, (a t)⁻¹ :=
    setIntegral_mono_on (integrableOn_const (hs := by simp))
      ((memLp_inv_of_bounds hc_lo ha_meas ha_bounds).integrable (by simp)) measurableSet_Ioo
      fun t ht ↦ inv_anti₀ (hc_lo.trans_le (ha_bounds t ht).1) (ha_bounds t ht).2
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact (inv_pos.mpr hc_hi_pos).trans_le
    ((by simp : (∫ _ in Set.Ioo (0 : ℝ) 1, c_hi⁻¹) = c_hi⁻¹) ▸ hle)

private lemma euclid1_inner_eq_mul (x y : E^1) : ⟪x, y⟫_ℝ = x 0 * y 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_one]; simp [mul_comm]

private lemma explicitWeighted1DSolution_pairing {a g : ℝ → ℝ} {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo)
    (ha_bounds : ∀ t ∈ Set.Ioo (0 : ℝ) 1, c_lo ≤ a t ∧ a t ≤ c_hi) (hg : MemLp g 2 μ₀₁)
    (hP_cont : ContinuousOn (fluxPrimitive g) (Set.Icc 0 1)) {u v : W₀₁} {C : ℝ}
    (hu_grad : (TauCeti.W1p.gradient (u : W₁) : E^1 → E^1) =ᵐ[μ₁]
      fun x ↦ WithLp.toLp 2 ![((fluxPrimitive g (x 0) + C) / a (x 0))]) :
    ∫ x in (unitCubeOpen 1 : Set (E^1)),
      (a (x 0) * ⟪TauCeti.W1p.gradient (u : W₁) x, TauCeti.W1p.gradient (v : W₁) x⟫_ℝ +
        g (x 0) * TauCeti.W1p.value (v : W₁) x) = 0 := by
  have : IsFiniteMeasure μ₀₁ := ⟨by simp⟩
  let w := toIntervalW1p (v : W₁); let y : ℝ → E^1 := fun t ↦ WithLp.toLp 2 ![t]
  have hvg : (TauCeti.W1p.gradient w : ℝ → ℝ) =ᵐ[μ₀₁]
      fun t ↦ TauCeti.W1p.gradient (v : W₁) (y t) 0 :=
    (TauCeti.W1p.gradient_compAffineIsometryEquivL_ae euclidOneLI.toAffineIsometryEquiv.symm
      euclidOneLI_symm_preimage_unitCube (v : W₁)).mono fun _ ht ↦ ht
  have hvv := TauCeti.W1p.value_compAffineIsometryEquivL_ae
    euclidOneLI.toAffineIsometryEquiv.symm euclidOneLI_symm_preimage_unitCube (v : W₁)
  have hH_ae : (fun t : ℝ ↦ a t * ⟪TauCeti.W1p.gradient (u : W₁) (y t),
        TauCeti.W1p.gradient (v : W₁) (y t)⟫_ℝ + g t * TauCeti.W1p.value (v : W₁) (y t)) =ᵐ[μ₀₁]
      fun t ↦ (fluxPrimitive g t + C) * TauCeti.W1p.gradient w t + g t * TauCeti.W1p.value w t := by
    filter_upwards [measurePreserving_euclidOneLI_symm_unitCube.quasiMeasurePreserving.ae hu_grad,
      hvg, hvv, ae_restrict_mem measurableSet_Ioo] with t hug hvg_t hvv_t ht
    have hug0 : (TauCeti.W1p.gradient (u : W₁) (y t)) 0 = (fluxPrimitive g t + C) / a t := by
      simpa [y] using congrArg (fun z : E^1 ↦ z 0) hug
    have h1 : a t * ⟪TauCeti.W1p.gradient (u : W₁) (y t), TauCeti.W1p.gradient (v : W₁) (y t)⟫_ℝ =
        (fluxPrimitive g t + C) * TauCeti.W1p.gradient w t := by
      rw [euclid1_inner_eq_mul, hug0, hvg_t]; field_simp [(hc_lo.trans_le (ha_bounds t ht).1).ne']
    exact congrArg₂ (· + ·) h1 (congrArg (g t * ·) hvv_t.symm)
  have hH_eq : (∫ x in (unitCubeOpen 1 : Set (E^1)),
      (a (x 0) * ⟪TauCeti.W1p.gradient (u : W₁) x, TauCeti.W1p.gradient (v : W₁) x⟫_ℝ +
        g (x 0) * TauCeti.W1p.value (v : W₁) x)) = ∫ t in (0 : ℝ)..1, (a t *
      ⟪TauCeti.W1p.gradient (u : W₁) (y t), TauCeti.W1p.gradient (v : W₁) (y t)⟫_ℝ +
        g t * TauCeti.W1p.value (v : W₁) (y t)) := by
    rw [← setIntegral_unitCubeOpen1_eq_intervalIntegral]
    exact setIntegral_congr_fun (unitCubeOpen 1).isOpen.measurableSet fun x _ ↦ by
      dsimp only [y]; rw [euclidOneLI_symm_coord]
  have h1_ii := (intervalIntegrable_unit_of_memLp2 (Lp.memLp (TauCeti.W1p.gradient w)))
    |>.continuousOn_mul (g := fun t ↦ fluxPrimitive g t + C)
      (by rw [Set.uIcc_of_le zero_le_one]; exact hP_cont.add continuousOn_const)
  have h2_ii : IntervalIntegrable (fun t ↦ g t * TauCeti.W1p.value w t) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le (ha := eNorm_ne_top) (hb := eNorm_ne_top)
      zero_le_one).mpr (hg.integrable_mul (Lp.memLp _))
  have hw_mem : w ∈ TauCeti.w1p0Submodule volume I₀₁ 2 :=
    (TauCeti.W1p.compAffineIsometryEquivL_mem_w1p0Submodule_iff
      euclidOneLI.toAffineIsometryEquiv.symm euclidOneLI_symm_preimage_unitCube).mpr v.2
  rw [hH_eq, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    integral_congr_ae hH_ae, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_add h1_ii h2_ii]
  simp only [fluxPrimitive_apply]
  rw [intervalIntegral_primitive_add_const_mul_gradient (intervalIntegrable_unit_of_memLp2 hg)
    C hw_mem]; ring

private lemma explicitWeighted1DSolution {a g : ℝ → ℝ} {c_lo c_hi : ℝ} (hc_lo : 0 < c_lo)
    (ha_meas : AEStronglyMeasurable a μ₀₁)
    (ha_bounds : ∀ t ∈ Set.Ioo (0 : ℝ) 1, c_lo ≤ a t ∧ a t ≤ c_hi) (hg : MemLp g 2 μ₀₁) :
    let q : ℝ → ℝ := fun t ↦ (fluxPrimitive g t + fluxConst a g) / a t
    ∃ u : W₀₁,
      (TauCeti.W1p.value (u : W₁) : E^1 → ℝ) =ᵐ[μ₁] (fun x ↦ ∫ s in (0 : ℝ)..(x 0), q s) ∧
      (TauCeti.W1p.gradient (u : W₁) : E^1 → E^1) =ᵐ[μ₁] (fun x ↦ WithLp.toLp 2 ![q (x 0)]) ∧
      (∀ v : W₀₁, ∫ x in (unitCubeOpen 1 : Set (E^1)),
        (a (x 0) * ⟪TauCeti.W1p.gradient (u : W₁) x, TauCeti.W1p.gradient (v : W₁) x⟫_ℝ +
          g (x 0) * TauCeti.W1p.value (v : W₁) x) = 0) := by
  intro q; have : IsFiniteMeasure μ₀₁ := ⟨by simp⟩
  have hP_cont := TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
    (hg.integrable (by norm_num)) (left_mem_Icc.2 zero_le_one)
  let C := fluxConst a g; have ha_inv_lp := memLp_inv_of_bounds hc_lo ha_meas ha_bounds
  have hP_lp := memLp2_of_continuousOn_Icc hP_cont
  have hq_lp : MemLp q 2 μ₀₁ := (show q = (fun t ↦ fluxPrimitive g t + C) * fun t ↦ (a t)⁻¹ from
    funext fun _ ↦ div_eq_mul_inv _ _) ▸ (hP_lp.add (memLp_const C)).mul ha_inv_lp
  have hP_div_ii := intervalIntegrable_unit_of_memLp2 ((show (fun t ↦ fluxPrimitive g t / a t) =
    fluxPrimitive g * fun t ↦ (a t)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _) ▸
      (hP_lp.mul ha_inv_lp : MemLp _ 2 _))
  have ha_inv_ii := intervalIntegrable_unit_of_memLp2 (ha_inv_lp.mono_exponent (by norm_num))
  have hq_zero : ∫ t in (0 : ℝ)..1, q t = 0 := by
    rw [show (∫ t in (0 : ℝ)..1, q t) = (∫ t in (0 : ℝ)..1, fluxPrimitive g t / a t) +
        C * ∫ t in (0 : ℝ)..1, (a t)⁻¹ from by
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add hP_div_ii (ha_inv_ii.const_mul C)]
      exact intervalIntegral.integral_congr fun _ _ ↦ by dsimp only [q]; ring]
    dsimp [C, fluxConst]
    rw [div_mul_cancel₀ _ (intervalIntegral_flux_inv_pos hc_lo ha_meas ha_bounds).ne']; ring
  obtain ⟨u, hu_val, hu_grad⟩ := exists_w1p0_from_deriv hq_lp hq_zero
  exact ⟨u, hu_val, hu_grad, fun v ↦ explicitWeighted1DSolution_pairing hc_lo ha_bounds hg
    hP_cont hu_grad⟩

private lemma aestronglyMeasurable_periodicBiasKernel_real (h : ℝ) :
    AEStronglyMeasurable (periodicBiasKernel h) μ₀₁ :=
  (continuous_biasKernel0.measurable.comp ((measurable_const.mul (measurable_fract.comp
    (measurable_id.div_const h))).sub measurable_const)).aestronglyMeasurable.congr
    (Eventually.of_forall fun t ↦ (periodicBiasKernel_def h t).symm)

/-- Explicit 1D flux formulas for `biasedDrmSolution h hf`
(`StochasticIntegrationFinal.tex:535`). -/
theorem biasedDrmSolution_flux_ae (h : ℝ) {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1)))) :
    let g : ℝ → ℝ := fun t ↦ f (WithLp.toLp 2 ![t]) * periodicBiasKernel h t
    let q : ℝ → ℝ := fun t ↦ (fluxPrimitive g t + fluxConst (periodicBiasKernel h) g) /
      periodicBiasKernel h t
    (TauCeti.W1p.value (biasedDrmSolution h hf : TauCeti.W1p volume (unitCubeOpen 1) 2) : E^1 → ℝ)
      =ᵐ[volume.restrict (unitCubeOpen 1 : Set (E^1))] (fun x ↦ ∫ s in (0 : ℝ)..(x 0), q s) ∧
    (TauCeti.W1p.gradient (biasedDrmSolution h hf : TauCeti.W1p volume (unitCubeOpen 1) 2) :
        E^1 → E^1)
      =ᵐ[volume.restrict (unitCubeOpen 1 : Set (E^1))] (fun x ↦ WithLp.toLp 2 ![q (x 0)]) := by
  intro g q
  obtain ⟨u, hu_val, hu_grad, hu_el⟩ := explicitWeighted1DSolution (periodicBiasKernel_bounds h 0).1
    (aestronglyMeasurable_periodicBiasKernel_real h) (fun t _ ↦ periodicBiasKernel_bounds_real h t)
    (memLp_comp_euclidSymm (memLp_weighted_mul hf (aestronglyMeasurable_periodicBiasKernel h)
      (periodicBiasKernel_norm_le h)))
  have hsol : IsWeightedEulerLagrange (periodicBiasKernel h) f u :=
    isWeightedEulerLagrange_iff.mpr fun v ↦ by
      rw [show (fun x : E^1 ↦ periodicBiasKernel h (x 0) *
            ⟪TauCeti.W1p.gradient (u : W₁) x, TauCeti.W1p.gradient (v : W₁) x⟫_ℝ +
            f x * TauCeti.W1p.value (v : W₁) x * periodicBiasKernel h (x 0)) =
          fun x : E^1 ↦ periodicBiasKernel h (x 0) *
            ⟪TauCeti.W1p.gradient (u : W₁) x, TauCeti.W1p.gradient (v : W₁) x⟫_ℝ +
            g (x 0) * TauCeti.W1p.value (v : W₁) x from by
        ext x; dsimp [g]; rw [euclidOneLI_symm_coord]; ring]
      exact hu_el v
  rw [← biasedDrmSolution_eq h hf hsol]; exact ⟨hu_val, hu_grad⟩

/-- Explicit 1D flux formulas for `homogenizedSolution hf`
(`StochasticIntegrationFinal.tex:539`). -/
theorem homogenizedSolution_flux_ae {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1)))) :
    let f₁ : ℝ → ℝ := fun t ↦ f (WithLp.toLp 2 ![t])
    let q₀ : ℝ → ℝ := fun t ↦ (fluxPrimitive f₁ t + fluxConst (fun _ ↦ biasKernelEff) f₁) /
      biasKernelEff
    (TauCeti.W1p.value (homogenizedSolution hf : TauCeti.W1p volume (unitCubeOpen 1) 2) : E^1 → ℝ)
      =ᵐ[volume.restrict (unitCubeOpen 1 : Set (E^1))] (fun x ↦ ∫ s in (0 : ℝ)..(x 0), q₀ s) ∧
    (TauCeti.W1p.gradient (homogenizedSolution hf : TauCeti.W1p volume (unitCubeOpen 1) 2) :
        E^1 → E^1)
      =ᵐ[volume.restrict (unitCubeOpen 1 : Set (E^1))] (fun x ↦ WithLp.toLp 2 ![q₀ (x 0)]) := by
  intro f₁ q₀
  obtain ⟨u₀, hu_val, hu_grad, hu_hom⟩ := explicitWeighted1DSolution biasKernelEff_pos
    aestronglyMeasurable_const (fun _ _ ↦ ⟨le_rfl, le_rfl⟩) (memLp_comp_euclidSymm hf)
  have hsol : IsHomogenizedSolution f u₀ := isHomogenizedSolution_iff.mpr fun v ↦ by
    rw [show (fun x : E^1 ↦ biasKernelEff *
          ⟪TauCeti.W1p.gradient (u₀ : W₁) x, TauCeti.W1p.gradient (v : W₁) x⟫_ℝ +
          f x * TauCeti.W1p.value (v : W₁) x) =
        fun x : E^1 ↦ biasKernelEff *
          ⟪TauCeti.W1p.gradient (u₀ : W₁) x, TauCeti.W1p.gradient (v : W₁) x⟫_ℝ +
          f₁ (x 0) * TauCeti.W1p.value (v : W₁) x from by
      ext x; dsimp [f₁]; rw [euclidOneLI_symm_coord]]
    exact hu_hom v
  rw [← homogenizedSolution_eq hf hsol]; exact ⟨hu_val, hu_grad⟩

/-! ### 4. Periodic Homogenization as $h \to 0^+$ (`StochasticIntegrationFinal.tex:537-542`) -/

private noncomputable def ψExt (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  ψ (Set.projIcc 0 1 zero_le_one (Int.fract x))

private lemma ψExt_eq {ψ : ℝ → ℝ} {x : ℝ} (hx : x ∈ Set.Ico (0 : ℝ) 1) : ψExt ψ x = ψ x := by
  rw [ψExt, Int.fract_eq_self.mpr hx, Set.projIcc_of_mem _ (Set.Ico_subset_Icc_self hx)]

private lemma measurable_ψExt {ψ : ℝ → ℝ} (hcont : ContinuousOn ψ (Set.Icc 0 1)) :
    Measurable (ψExt ψ) :=
  ((continuousOn_iff_continuous_domRestrict.mp hcont).comp continuous_projIcc).measurable.comp
    measurable_fract

private lemma intervalIntegrable_ψExt_div {ψ : ℝ → ℝ} {B : ℝ}
    (hcont : ContinuousOn ψ (Set.Icc 0 1)) (hB : ∀ y ∈ Set.Icc (0 : ℝ) 1, |ψ y| ≤ B)
    (h a b : ℝ) : IntervalIntegrable (fun s ↦ ψExt ψ (s / h)) volume a b := by
  have hio : IntegrableOn (fun s ↦ ψExt ψ (s / h)) (Set.uIcc a b) volume :=
    (integrableOn_const (hs := isCompact_uIcc.measure_lt_top.ne) (C := B)).mono'
      ((measurable_ψExt hcont).comp (measurable_id.div_const h)).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ by
        simpa [Real.norm_eq_abs, ψExt] using hB _ (Set.projIcc 0 1 zero_le_one _).2)
  exact hio.intervalIntegrable

private lemma intervalIntegral_unit_ψExt {ψ : ℝ → ℝ} :
    ∫ s in (0 : ℝ)..1, ψExt ψ s = ∫ s in (0 : ℝ)..1, ψ s := by
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [show ∀ᵐ s : ℝ, s ≠ 1 by simp [ae_iff]] with s hs hmem
  rw [Set.uIoc_of_le zero_le_one] at hmem; exact ψExt_eq ⟨hmem.1.le, lt_of_le_of_ne hmem.2 hs⟩

private lemma abs_integral_ψExt_le {ψ : ℝ → ℝ} {B : ℝ}
    (hcont : ContinuousOn ψ (Set.Icc 0 1)) (hB : ∀ y ∈ Set.Icc (0 : ℝ) 1, |ψ y| ≤ B)
    (hzero : ∫ y in (0 : ℝ)..1, ψ y = 0) {y : ℝ} (hy : 0 ≤ y) :
    |∫ s in (0 : ℝ)..y, ψExt ψ s| ≤ B := by
  have hii : ∀ a b : ℝ, IntervalIntegrable (ψExt ψ) volume a b := fun a b ↦ by
    simpa only [div_one] using intervalIntegrable_ψExt_div hcont hB 1 a b
  have hnat : ∀ n : ℕ, ∫ s in (0 : ℝ)..(n : ℝ), ψExt ψ s = 0 := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hsh : (∫ s in (n : ℝ)..((n : ℝ) + 1), ψExt ψ s) = ∫ s in (0 : ℝ)..1, ψExt ψ s := by
        rw [show (n : ℝ) = 0 + (n : ℝ) from (zero_add _).symm,
          show (0 + (n : ℝ)) + 1 = 1 + (n : ℝ) from by ring,
          ← intervalIntegral.integral_comp_add_right]
        exact intervalIntegral.integral_congr fun s _ ↦ by
          rw [ψExt, ψExt, add_comm s, ← Int.cast_natCast n, Int.fract_intCast_add]
      rw [Nat.cast_succ, ← intervalIntegral.integral_add_adjacent_intervals (hii 0 n)
        (hii n ((n : ℝ) + 1)), ih, zero_add, hsh, intervalIntegral_unit_ψExt, hzero]
  let n := Nat.floor y; have hny : (n : ℝ) ≤ y := Nat.floor_le hy
  have hyn : y < (n : ℝ) + 1 := Nat.lt_floor_add_one y
  have hB_nn : 0 ≤ B := (abs_nonneg _).trans (hB 0 (left_mem_Icc.2 zero_le_one))
  rw [← intervalIntegral.integral_add_adjacent_intervals (hii 0 n) (hii n y), hnat n, zero_add,
    ← Real.norm_eq_abs]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := B) fun s _ ↦ ?_).trans
    (mul_le_of_le_one_right hB_nn (abs_le.mpr ⟨by linarith, by linarith⟩))
  simpa [Real.norm_eq_abs, ψExt] using hB _ (Set.projIcc 0 1 zero_le_one _).2

private lemma ae_Ioc_of_ae_Ioo {P : ℝ → Prop} (h : ∀ᵐ t ∂μ₀₁, P t) {x : ℝ} (hx : x ≤ 1) :
    ∀ᵐ t, t ∈ Set.Ioc 0 x → P t := by
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp h,
    show ∀ᵐ t : ℝ, t ≠ 1 by simp [ae_iff]] with t ht ht1 htx
  exact ht ⟨htx.1, lt_of_le_of_ne (htx.2.trans hx) ht1⟩

private lemma uIcc_zero_sub {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    Set.uIcc 0 x ⊆ Set.uIcc 0 1 :=
  Set.uIcc_subset_uIcc Set.left_mem_uIcc (by rwa [Set.uIcc_of_le zero_le_one])

private lemma intervalIntegrable_mul_ψExt {ψ φ : ℝ → ℝ} {B : ℝ}
    (hcont : ContinuousOn ψ (Set.Icc 0 1)) (hB : ∀ y ∈ Set.Icc (0 : ℝ) 1, |ψ y| ≤ B)
    (hφ : MemLp φ 2 μ₀₁) (h : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun t ↦ φ t * ψExt ψ (t / h)) volume 0 x :=
  (intervalIntegrable_unit_of_memLp2 (hφ.mul (memLp_top_of_bound ((measurable_ψExt hcont).comp
    (measurable_id.div_const h)).aestronglyMeasurable B (Eventually.of_forall fun s ↦ by
      simpa [Real.norm_eq_abs, ψExt] using hB _ (Set.projIcc 0 1 zero_le_one _).2))))
    |>.mono_set (uIcc_zero_sub hx)

private lemma tendstoUniformlyOn_integral_mul_osc {ψ φ : ℝ → ℝ}
    (hcont : ContinuousOn ψ (Set.Icc 0 1)) (hzero : ∫ y in (0 : ℝ)..1, ψ y = 0)
    (hφ : MemLp φ 2 μ₀₁) :
    TendstoUniformlyOn (fun h x ↦ ∫ t in (0 : ℝ)..x, φ t * ψExt ψ (t / h)) (fun _ ↦ 0)
      (𝓝[>] 0) (Set.Icc 0 1) := by
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let B := max B₀ 1; have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hB : ∀ y ∈ Set.Icc (0 : ℝ) 1, |ψ y| ≤ B := fun y hy ↦ (hB₀ y hy).trans (le_max_left _ _)
  have hψ_le : ∀ s : ℝ, |ψExt ψ s| ≤ B := fun s ↦ hB _ (Set.projIcc 0 1 zero_le_one _).2
  have : IsFiniteMeasure μ₀₁ := ⟨by simp⟩
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨v, hv⟩ := Metric.denseRange_iff.mp
    (TauCeti.W1p0.denseRange_valueL_two (mu := volume) (Omega := I₀₁))
    (hφ.toLp φ) (ε / (2 * B)) (by positivity)
  rw [dist_eq_norm, TauCeti.W1p0.valueL_apply] at hv
  let η := TauCeti.W1p.intervalRepresentativeL zero_lt_one (v : W₀₁I)
  let gv := TauCeti.W1p.gradient (v : W₀₁I)
  let K := ‖η‖ + ‖gv‖ + 1; have hK_pos : 0 < K := by positivity
  refine mem_nhdsGT_iff_exists_Ioo_subset.mpr
    ⟨(ε / 2) / (B * K), Set.mem_Ioi.mpr (by positivity), fun h hh x hx ↦ ?_⟩
  rw [Real.dist_eq, zero_sub, abs_neg]
  let d := hφ.toLp φ - TauCeti.W1p.value (v : W₀₁I)
  have hd_ae : ∀ᵐ t ∂μ₀₁, φ t - TauCeti.W1p.value (v : W₀₁I) t = d t := by
    filter_upwards [hφ.coeFn_toLp, Lp.coeFn_sub (hφ.toLp φ) (TauCeti.W1p.value (v : W₀₁I))]
      with t h1 h2
    change _ = (hφ.toLp φ - TauCeti.W1p.value (v : W₀₁I)) t; rw [h2, Pi.sub_apply, h1]
  have hd_ii : IntervalIntegrable (fun t ↦ B * ‖d t‖) volume 0 1 :=
    intervalIntegrable_unit_of_memLp2 ((Lp.memLp d).norm.const_mul B)
  have hp1 : |∫ t in (0 : ℝ)..x, (φ t - TauCeti.W1p.value (v : W₀₁I) t) * ψExt ψ (t / h)| ≤
      B * ‖d‖ := calc
    |∫ t in (0 : ℝ)..x, (φ t - TauCeti.W1p.value (v : W₀₁I) t) * ψExt ψ (t / h)|
      = ‖∫ t in (0 : ℝ)..x, (φ t - TauCeti.W1p.value (v : W₀₁I) t) * ψExt ψ (t / h)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in (0 : ℝ)..x, B * ‖d t‖ := intervalIntegral.norm_integral_le_of_norm_le hx.1
      ((ae_Ioc_of_ae_Ioo hd_ae hx.2).mono fun t ht htx ↦ by
        rw [ht htx, norm_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hψ_le (t / h))
          (norm_nonneg _)) (hd_ii.mono_set (uIcc_zero_sub hx))
    _ ≤ ∫ t in (0 : ℝ)..1, B * ‖d t‖ := intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (Eventually.of_forall fun _ ↦ mul_nonneg hB_pos.le (norm_nonneg _)) hd_ii
    _ = B * ∫ t in Set.Ioo (0 : ℝ) 1, ‖d t‖ := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
          integral_Ioc_eq_integral_Ioo]
    _ ≤ B * ‖d‖ := mul_le_mul_of_nonneg_left (by simpa using Lp.integral_norm_le_mul_norm d)
        hB_pos.le
  let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ψExt ψ (s / h)
  have hG_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, |G t| ≤ h * B := fun t ht ↦ by
    dsimp only [G]
    rw [intervalIntegral.integral_comp_div (ψExt ψ) hh.1.ne', smul_eq_mul, zero_div, abs_mul,
      abs_of_pos hh.1]
    exact mul_le_mul_of_nonneg_left (abs_integral_ψExt_le hcont hB hzero
      (div_nonneg ht.1 hh.1.le)) hh.1.le
  have hG_ii := intervalIntegrable_ψExt_div hcont hB h 0 x
  have hibp := AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul_of_ae_hasDerivAt
    ((TauCeti.W1p.absolutelyContinuousOnInterval_intervalRepresentativeL
      zero_lt_one (v : W₀₁I)).mono (uIcc_zero_sub hx))
    (hG_ii.absolutelyContinuousOnInterval_intervalIntegral' Set.left_mem_uIcc)
    ((TauCeti.W1p.ae_hasDerivAt_intervalRepresentativeL zero_lt_one (v : W₀₁I)).mono fun t ht hm ↦
      ht (by rw [Set.uIoc_of_le zero_le_one]; rw [Set.uIoc_of_le hx.1] at hm
             exact Set.Ioc_subset_Ioc_right hx.2 hm))
    (hG_ii.ae_hasDerivAt_integral.mono fun t ht hm ↦
      ht (Set.uIoc_subset_uIcc hm) 0 Set.left_mem_uIcc)
  have hv_eq : (∫ t in (0 : ℝ)..x, TauCeti.W1p.value (v : W₀₁I) t * ψExt ψ (t / h)) =
      ∫ t in (0 : ℝ)..x, η (Set.projIcc 0 1 zero_le_one t) * ψExt ψ (t / h) := by
    refine intervalIntegral.integral_congr_ae ?_; rw [Set.uIoc_of_le hx.1]
    exact (ae_Ioc_of_ae_Ioo (TauCeti.W1p.value_ae_eq_intervalRepresentativeL zero_lt_one (v : W₀₁I))
      hx.2).mono fun t ht htx ↦ congrArg (· * _) (ht htx)
  have hgv_ii : IntervalIntegrable (fun t ↦ ‖gv t‖ * (h * B)) volume 0 1 :=
    (intervalIntegrable_unit_of_memLp2 (Lp.memLp gv)).norm.mul_const (h * B)
  have hg_int : |∫ t in (0 : ℝ)..x, gv t * G t| ≤ ‖gv‖ * (h * B) := calc
    |∫ t in (0 : ℝ)..x, gv t * G t| = ‖∫ t in (0 : ℝ)..x, gv t * G t‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ t in (0 : ℝ)..x, ‖gv t‖ * (h * B) := intervalIntegral.norm_integral_le_of_norm_le hx.1
      (Eventually.of_forall fun t htx ↦ by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hG_bd t ⟨htx.1.le, htx.2.trans hx.2⟩) (abs_nonneg _))
      (hgv_ii.mono_set (uIcc_zero_sub hx))
    _ ≤ ∫ t in (0 : ℝ)..1, ‖gv t‖ * (h * B) := intervalIntegral.integral_mono_interval le_rfl hx.1
      hx.2 (Eventually.of_forall fun _ ↦ mul_nonneg (norm_nonneg _) (mul_nonneg hh.1.le hB_pos.le))
      hgv_ii
    _ = (∫ t in Set.Ioo (0 : ℝ) 1, ‖gv t‖) * (h * B) := by
      rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_of_le zero_le_one,
        integral_Ioc_eq_integral_Ioo]
    _ ≤ ‖gv‖ * (h * B) := mul_le_mul_of_nonneg_right (by
      simpa using Lp.integral_norm_le_mul_norm gv) (mul_nonneg hh.1.le hB_pos.le)
  have hp2 : |∫ t in (0 : ℝ)..x, TauCeti.W1p.value (v : W₀₁I) t * ψExt ψ (t / h)| ≤
      h * B * (‖η‖ + ‖gv‖) := by
    rw [hv_eq, hibp, intervalIntegral.integral_same, mul_zero, sub_zero]
    refine (abs_sub _ _).trans ?_; rw [abs_mul]
    exact (add_le_add (mul_le_mul (ContinuousMap.norm_coe_le_norm η _) (hG_bd x hx)
      (abs_nonneg _) (norm_nonneg _)) hg_int).trans_eq (by ring)
  have hsum : (∫ t in (0 : ℝ)..x, φ t * ψExt ψ (t / h)) =
      (∫ t in (0 : ℝ)..x, (φ t - TauCeti.W1p.value (v : W₀₁I) t) * ψExt ψ (t / h)) +
      ∫ t in (0 : ℝ)..x, TauCeti.W1p.value (v : W₀₁I) t * ψExt ψ (t / h) := by
    have hii1 := intervalIntegrable_mul_ψExt hcont hB
      (hφ.sub (Lp.memLp (TauCeti.W1p.value (v : W₀₁I)))) h hx
    dsimp only [Pi.sub_apply] at hii1
    rw [← intervalIntegral.integral_add hii1
      (intervalIntegrable_mul_ψExt hcont hB (Lp.memLp (TauCeti.W1p.value (v : W₀₁I))) h hx)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by ring
  have h1_lt : B * ‖d‖ < ε / 2 := (mul_lt_mul_of_pos_left hv hB_pos).trans_eq
    (by field_simp [hB_pos.ne'])
  have h2_lt : h * B * (‖η‖ + ‖gv‖) < ε / 2 := calc
    h * B * (‖η‖ + ‖gv‖) ≤ h * (B * K) := by
      have : ‖η‖ + ‖gv‖ ≤ K := by dsimp [K]; linarith
      nlinarith [hh.1, hB_pos]
    _ < ((ε / 2) / (B * K)) * (B * K) := mul_lt_mul_of_pos_right hh.2 (by positivity)
    _ = ε / 2 := by field_simp [hB_pos.ne', hK_pos.ne']
  rw [hsum]; exact (abs_add_le _ _).trans_lt (by linarith)

private lemma tendstoUniformlyOn_weighted_osc_limit {ψ : ℝ → ℝ}
    (hcont : ContinuousOn ψ (Set.Icc 0 1)) (hzero : ∫ y in (0 : ℝ)..1, ψ y = 0)
    {w₀ K : ℝ} (hK : 0 ≤ K) {wh : ℝ → ℝ → ℝ} (hwh_eq : ∀ h s, wh h s - w₀ = ψExt ψ (s / h))
    (hwh_bd : ∀ h s, |wh h s| ≤ K) (hwh_meas : ∀ h, AEStronglyMeasurable (wh h) μ₀₁)
    {M₀ : ℝ → ℝ} (hM₀ : MemLp M₀ 2 μ₀₁) {Mh : ℝ → ℝ → ℝ} (hMh : ∀ h, MemLp (Mh h) 2 μ₀₁)
    (hdiff : Tendsto (fun h ↦ ∫ t in (0 : ℝ)..1, |Mh h t - M₀ t|) (𝓝[>] 0) (nhds 0)) :
    TendstoUniformlyOn (fun h x ↦ ∫ s in (0 : ℝ)..x, Mh h s * wh h s)
      (fun x ↦ ∫ s in (0 : ℝ)..x, M₀ s * w₀) (𝓝[>] 0) (Set.Icc 0 1) := by
  have hosc :=
    Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_integral_mul_osc hcont hzero hM₀)
  have hK1 : 0 < K + 1 := by linarith
  have hdl := Metric.tendsto_nhds.mp hdiff
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  let B := max B₀ 1
  have hB : ∀ y ∈ Set.Icc (0 : ℝ) 1, |ψ y| ≤ B := fun y hy ↦ (hB₀ y hy).trans (le_max_left _ _)
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [hdl (ε / (2 * (K + 1))) (by positivity), hosc (ε / 2) (half_pos hε)]
    with h hh1 hh2 x hx
  have hwh_lp : MemLp (wh h) ⊤ μ₀₁ := memLp_top_of_bound (hwh_meas h) K
    (Eventually.of_forall fun s ↦ by simpa [Real.norm_eq_abs] using hwh_bd h s)
  have hii_h : IntervalIntegrable (fun s ↦ Mh h s * wh h s) volume 0 x :=
    (intervalIntegrable_unit_of_memLp2 ((hMh h).mul hwh_lp)).mono_set (uIcc_zero_sub hx)
  have hii_0h : IntervalIntegrable (fun s ↦ M₀ s * wh h s) volume 0 x :=
    (intervalIntegrable_unit_of_memLp2 (hM₀.mul hwh_lp)).mono_set (uIcc_zero_sub hx)
  have hii_0 := (intervalIntegrable_unit_of_memLp2 (hM₀.mul_const w₀)).mono_set (uIcc_zero_sub hx)
  have hii_sub : IntervalIntegrable (fun s ↦ (Mh h s - M₀ s) * wh h s) volume 0 x :=
    (intervalIntegrable_unit_of_memLp2 (((hMh h).sub hM₀).mul hwh_lp)).mono_set (uIcc_zero_sub hx)
  have hii_osc := intervalIntegrable_mul_ψExt hcont hB hM₀ h hx
  have hd_ii := intervalIntegrable_unit_of_memLp2 ((hMh h).sub hM₀).norm
  have hsp : (∫ s in (0 : ℝ)..x, Mh h s * wh h s) - ∫ s in (0 : ℝ)..x, M₀ s * w₀ =
      (∫ s in (0 : ℝ)..x, (Mh h s - M₀ s) * wh h s) +
      ∫ s in (0 : ℝ)..x, M₀ s * ψExt ψ (s / h) := by
    rw [show (∫ s in (0 : ℝ)..x, Mh h s * wh h s) - ∫ s in (0 : ℝ)..x, M₀ s * w₀ =
        ((∫ s in (0 : ℝ)..x, Mh h s * wh h s) - ∫ s in (0 : ℝ)..x, M₀ s * wh h s) +
        ((∫ s in (0 : ℝ)..x, M₀ s * wh h s) - ∫ s in (0 : ℝ)..x, M₀ s * w₀) by ring,
      ← intervalIntegral.integral_sub hii_h hii_0h, ← intervalIntegral.integral_sub hii_0h hii_0,
      ← intervalIntegral.integral_add (hii_h.sub hii_0h) (hii_0h.sub hii_0),
      ← intervalIntegral.integral_add hii_sub hii_osc]
    exact intervalIntegral.integral_congr fun s _ ↦ by rw [← hwh_eq h s]; ring
  have hb1 : |∫ s in (0 : ℝ)..x, (Mh h s - M₀ s) * wh h s| ≤
      K * ∫ s in (0 : ℝ)..1, |Mh h s - M₀ s| := calc
    |∫ s in (0 : ℝ)..x, (Mh h s - M₀ s) * wh h s|
      = ‖∫ s in (0 : ℝ)..x, (Mh h s - M₀ s) * wh h s‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ s in (0 : ℝ)..x, K * |Mh h s - M₀ s| :=
      intervalIntegral.norm_integral_le_of_norm_le hx.1
        (Eventually.of_forall fun s _ ↦ by
          simp only [norm_mul, Real.norm_eq_abs]
          rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hwh_bd h s) (abs_nonneg _))
        ((hd_ii.const_mul K).mono_set (uIcc_zero_sub hx))
    _ ≤ ∫ s in (0 : ℝ)..1, K * |Mh h s - M₀ s| := intervalIntegral.integral_mono_interval le_rfl
        hx.1 hx.2 (Eventually.of_forall fun _ ↦ mul_nonneg hK (abs_nonneg _)) (hd_ii.const_mul K)
    _ = K * ∫ s in (0 : ℝ)..1, |Mh h s - M₀ s| := intervalIntegral.integral_const_mul _ _
  have hnn_int : 0 ≤ ∫ s in (0 : ℝ)..1, |Mh h s - M₀ s| :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn_int] at hh1
  have hb1_lt : K * ∫ s in (0 : ℝ)..1, |Mh h s - M₀ s| < ε / 2 := calc
    K * ∫ s in (0 : ℝ)..1, |Mh h s - M₀ s| ≤ (K + 1) * ∫ s in (0 : ℝ)..1, |Mh h s - M₀ s| :=
      mul_le_mul_of_nonneg_right (by linarith) hnn_int
    _ < (K + 1) * (ε / (2 * (K + 1))) := mul_lt_mul_of_pos_left hh1 hK1
    _ = ε / 2 := by field_simp [hK1.ne']
  have hb2 : |∫ s in (0 : ℝ)..x, M₀ s * ψExt ψ (s / h)| < ε / 2 := by
    simpa [Real.dist_eq] using hh2 x hx
  rw [Real.dist_eq, abs_sub_comm, hsp]; exact (abs_add_le _ _).trans_lt (by linarith)

private lemma tendsto_integral_abs_mul_sub_zero {g : ℝ → ℝ} (hg : MemLp g 2 μ₀₁)
    {U : ℝ → ℝ → ℝ} {U₀ : ℝ → ℝ} (hU : ∀ h, MemLp (U h) ⊤ μ₀₁) (hU₀ : MemLp U₀ ⊤ μ₀₁)
    (hunif : TendstoUniformlyOn U U₀ (𝓝[>] 0) (Set.Icc 0 1)) :
    Tendsto (fun h ↦ ∫ t in (0 : ℝ)..1, |g t * U h t - g t * U₀ t|) (𝓝[>] 0) (nhds 0) := by
  let Ig := ∫ t in (0 : ℝ)..1, |g t|
  have hIg : 0 ≤ Ig := intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  have hK : 0 < Ig + 1 := by linarith
  have hu := Metric.tendstoUniformlyOn_iff.mp hunif
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hu (ε / (Ig + 1)) (by positivity)] with h hh
  have hii_d := intervalIntegrable_unit_of_memLp2 (((hg.mul (hU h)).sub (hg.mul hU₀)).norm)
  have hii_g := (intervalIntegrable_unit_of_memLp2 hg.norm).mul_const (ε / (Ig + 1))
  have hle : (∫ t in (0 : ℝ)..1, |g t * U h t - g t * U₀ t|) ≤ Ig * (ε / (Ig + 1)) := by
    calc ∫ t in (0 : ℝ)..1, |g t * U h t - g t * U₀ t|
      _ ≤ ∫ t in (0 : ℝ)..1, |g t| * (ε / (Ig + 1)) :=
        intervalIntegral.integral_mono_on zero_le_one hii_d hii_g fun t ht ↦ by
          have h1 := hh t ht; rw [Real.dist_eq, abs_sub_comm] at h1
          rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left h1.le (abs_nonneg _)
      _ = Ig * (ε / (Ig + 1)) := intervalIntegral.integral_mul_const _ _
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, |g t * U h t - g t * U₀ t| :=
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
  calc (∫ t in (0 : ℝ)..1, |g t * U h t - g t * U₀ t|) ≤ Ig * (ε / (Ig + 1)) := hle
    _ < (Ig + 1) * (ε / (Ig + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
    _ = ε := by field_simp [hK.ne']

private lemma biasKernel0_two_mul_pos {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 < biasKernel0 (2 * y - 1) :=
  (biasKernel0_bounds mem_Icc_negOne_one_zero).1.trans_le
    (biasKernel0_bounds ⟨by linarith [hy.1], by linarith [hy.2]⟩).2.1

private lemma continuous_biasKernel0_two_mul : Continuous (fun y : ℝ ↦ biasKernel0 (2 * y - 1)) :=
  continuous_biasKernel0.comp ((continuous_const.mul continuous_id).sub continuous_const)

private lemma periodicBiasKernel_comp_sub_eq (ψ₀ : ℝ → ℝ) (c h s : ℝ) :
    ψ₀ (periodicBiasKernel h s) - c =
      ψExt (fun y ↦ ψ₀ (biasKernel0 (2 * y - 1)) - c) (s / h) := by
  rw [periodicBiasKernel_def, ψExt, Set.projIcc_of_mem _
    ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩]

private lemma fluxConst_const {c : ℝ} (hc : c ≠ 0) (g : ℝ → ℝ) :
    fluxConst (fun _ ↦ c) g = -∫ t in (0 : ℝ)..1, fluxPrimitive g t := by
  rw [fluxConst_def, intervalIntegral.integral_div]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp [hc]

private abbrev f1D (f : E^1 → ℝ) (t : ℝ) : ℝ := f (WithLp.toLp 2 ![t])
private abbrev gh1D (f : E^1 → ℝ) (h t : ℝ) : ℝ := f1D f t * periodicBiasKernel h t
private abbrev Ph1D (f : E^1 → ℝ) (h x : ℝ) : ℝ := fluxPrimitive (gh1D f h) x
private abbrev Ch1D (f : E^1 → ℝ) (h : ℝ) : ℝ := fluxConst (periodicBiasKernel h) (gh1D f h)
private abbrev P01D (f : E^1 → ℝ) (x : ℝ) : ℝ := fluxPrimitive (f1D f) x
private abbrev C01D (f : E^1 → ℝ) : ℝ := fluxConst (fun _ ↦ biasKernelEff) (f1D f)
private abbrev Ah1D (f : E^1 → ℝ) (h x : ℝ) : ℝ := Ph1D f h x + Ch1D f h
private abbrev A01D (f : E^1 → ℝ) (x : ℝ) : ℝ := P01D f x + C01D f

private lemma memLp_gh1D {f : E^1 → ℝ} (hf : MemLp f 2 μ₁) (h : ℝ) : MemLp (gh1D f h) 2 μ₀₁ :=
  memLp_comp_euclidSymm (memLp_weighted_mul hf (aestronglyMeasurable_periodicBiasKernel h)
    (periodicBiasKernel_norm_le h))

private lemma continuousOn_P01D {f : E^1 → ℝ} (hf : MemLp f 2 μ₁) :
    ContinuousOn (P01D f) (Set.Icc 0 1) := by
  have : IsFiniteMeasure μ₀₁ := ⟨by simp⟩
  exact TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
    ((memLp_comp_euclidSymm hf).integrable (by norm_num)) (left_mem_Icc.2 zero_le_one)

private lemma continuousOn_Ph1D {f : E^1 → ℝ} (hf : MemLp f 2 μ₁) (h : ℝ) :
    ContinuousOn (Ph1D f h) (Set.Icc 0 1) := by
  have : IsFiniteMeasure μ₀₁ := ⟨by simp⟩
  exact TauCeti.intervalIntegral.continuousOn_primitive_interval_of_integrableOn_Ioo
    ((memLp_gh1D hf h).integrable (by norm_num)) (left_mem_Icc.2 zero_le_one)

private lemma tendstoUniformlyOn_invBiasKernel_limit {M₀ : ℝ → ℝ} (hM₀ : MemLp M₀ 2 μ₀₁)
    {Mh : ℝ → ℝ → ℝ} (hMh : ∀ h, MemLp (Mh h) 2 μ₀₁)
    (hdiff : Tendsto (fun h ↦ ∫ t in (0 : ℝ)..1, |Mh h t - M₀ t|) (𝓝[>] 0) (nhds 0)) :
    TendstoUniformlyOn (fun h x ↦ ∫ s in (0 : ℝ)..x, Mh h s * (periodicBiasKernel h s)⁻¹)
      (fun x ↦ ∫ s in (0 : ℝ)..x, M₀ s * biasKernelEff⁻¹) (𝓝[>] 0) (Set.Icc 0 1) := by
  have hinv_c : ContinuousOn (fun y : ℝ ↦ (biasKernel0 (2 * y - 1))⁻¹) (Set.Icc 0 1) :=
    continuousOn_of_forall_continuousAt fun _ hy ↦
      continuous_biasKernel0_two_mul.continuousAt.inv₀ (biasKernel0_two_mul_pos hy).ne'
  have hzero : ∫ y in (0 : ℝ)..1, ((biasKernel0 (2 * y - 1))⁻¹ - biasKernelEff⁻¹) = 0 := by
    rw [intervalIntegral.integral_sub
      ((hinv_c.mono (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).le).intervalIntegrable)
      intervalIntegrable_const, ← biasKernelEff_inv_eq_periodic, intervalIntegral.integral_const]
    norm_num
  have hbd : ∀ h s, |(periodicBiasKernel h s)⁻¹| ≤ (2 - 2 * Real.log 2)⁻¹ := fun h s ↦ by
    have hc := (periodicBiasKernel_bounds h s).1
    rw [abs_of_nonneg (inv_nonneg.mpr (hc.le.trans (periodicBiasKernel_bounds h s).2.1))]
    exact inv_anti₀ hc (periodicBiasKernel_bounds h s).2.1
  exact tendstoUniformlyOn_weighted_osc_limit (hinv_c.sub continuousOn_const) hzero
    (inv_nonneg.mpr (periodicBiasKernel_bounds 1 0).1.le)
    (periodicBiasKernel_comp_sub_eq (·⁻¹) biasKernelEff⁻¹) hbd
    (fun h ↦ aestronglyMeasurable_iff_aemeasurable.mpr
      (aestronglyMeasurable_periodicBiasKernel_real h).aemeasurable.inv) hM₀ hMh hdiff

/-- Uniform convergence $P_h \to P_0$ on $[0, 1]$ as $h \to 0^+$. -/
theorem tendsto_uniform_primitive_biased {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1)))) :
    let f₁ : ℝ → ℝ := fun t ↦ f (WithLp.toLp 2 ![t])
    TendstoUniformlyOn
      (fun h x ↦ fluxPrimitive (fun t ↦ f₁ t * periodicBiasKernel h t) x)
      (fun x ↦ fluxPrimitive f₁ x) (𝓝[>] 0) (Set.Icc 0 1) := by
  intro f₁; have hf₁ := memLp_comp_euclidSymm hf
  have hcont : ContinuousOn (fun y : ℝ ↦ biasKernel0 (2 * y - 1) - 1) (Set.Icc 0 1) :=
    (continuous_biasKernel0_two_mul.sub continuous_const).continuousOn
  have hzero : ∫ y in (0 : ℝ)..1, (biasKernel0 (2 * y - 1) - 1) = 0 := by
    have h2 := intervalIntegral_symmCube1_eq_two_mul_unit biasKernel0
    rw [← setIntegral_symmCube1_eq_intervalIntegral, setIntegral_biasKernel0] at h2
    rw [intervalIntegral.integral_sub (continuous_biasKernel0_two_mul.intervalIntegrable 0 1)
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul]; linarith
  have hosc := tendstoUniformlyOn_integral_mul_osc hcont hzero hf₁
  rw [Metric.tendstoUniformlyOn_iff] at hosc ⊢; intro ε hε
  filter_upwards [hosc ε hε] with h hh x hx
  have hii1 := (intervalIntegrable_unit_of_memLp2 (memLp_gh1D hf h)).mono_set (uIcc_zero_sub hx)
  have hii0 := (intervalIntegrable_unit_of_memLp2 hf₁).mono_set (uIcc_zero_sub hx)
  have hdiff : (∫ t in (0 : ℝ)..x, f₁ t * periodicBiasKernel h t) - ∫ t in (0 : ℝ)..x, f₁ t =
      ∫ t in (0 : ℝ)..x, f₁ t * ψExt (fun y ↦ biasKernel0 (2 * y - 1) - 1) (t / h) := by
    rw [← intervalIntegral.integral_sub hii1 hii0]
    exact intervalIntegral.integral_congr fun t _ ↦ by
      rw [← periodicBiasKernel_comp_sub_eq (fun r ↦ r) 1 h t]; ring
  rw [fluxPrimitive_apply, fluxPrimitive_apply, Real.dist_eq, abs_sub_comm, hdiff]
  simpa only [Real.dist_eq, zero_sub, abs_neg] using hh x hx

/-- Convergence of the 1D integration constant $C_h \to C_0 = -\int_0^1 P_0(t)\,\mathrm{d}t$. -/
theorem tendsto_fluxConst_biased {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1)))) :
    let f₁ : ℝ → ℝ := fun t ↦ f (WithLp.toLp 2 ![t])
    Tendsto (fun h ↦ fluxConst (periodicBiasKernel h) (fun t ↦ f₁ t * periodicBiasKernel h t))
      (𝓝[>] 0) (nhds (fluxConst (fun _ ↦ biasKernelEff) f₁)) := by
  intro f₁; have : IsFiniteMeasure μ₀₁ := ⟨by simp⟩
  have hden : Tendsto (fun h ↦ ∫ t in (0 : ℝ)..1, (periodicBiasKernel h t)⁻¹)
      (𝓝[>] 0) (nhds biasKernelEff⁻¹) := by
    simpa only [one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul] using
      (tendstoUniformlyOn_invBiasKernel_limit (memLp_const (1 : ℝ)) (fun _ ↦ memLp_const (1 : ℝ))
        (by simp)).tendsto_at (right_mem_Icc.2 zero_le_one)
  have hP0_top := memLp_top_of_continuousOn_Icc (continuousOn_P01D hf)
  have hP_diff := tendsto_integral_abs_mul_sub_zero (memLp_const (1 : ℝ))
    (fun h ↦ memLp_top_of_continuousOn_Icc (continuousOn_Ph1D hf h)) hP0_top
    (tendsto_uniform_primitive_biased hf)
  have hnum := (tendstoUniformlyOn_invBiasKernel_limit (hP0_top.mono_exponent (by norm_num))
    (fun h ↦ memLp2_of_continuousOn_Icc (continuousOn_Ph1D hf h))
    (by simpa only [one_mul] using hP_diff)).tendsto_at (right_mem_Icc.2 zero_le_one)
  have hdiv : Tendsto (fun h ↦ -(∫ t in (0 : ℝ)..1, Ph1D f h t * (periodicBiasKernel h t)⁻¹) /
      (∫ t in (0 : ℝ)..1, (periodicBiasKernel h t)⁻¹)) (𝓝[>] 0)
      (nhds (-∫ t in (0 : ℝ)..1, P01D f t)) := by
    have hd := hnum.neg.div hden (inv_ne_zero biasKernelEff_pos.ne')
    rwa [intervalIntegral.integral_mul_const, neg_div,
      mul_div_cancel_right₀ _ (inv_ne_zero biasKernelEff_pos.ne')] at hd
  rw [fluxConst_const biasKernelEff_pos.ne']; simp only [fluxConst_def]
  simpa only [div_eq_mul_inv] using hdiv

private lemma tendstoUniformlyOn_biasedFluxNum {f : E^1 → ℝ} (hf : MemLp f 2 μ₁) :
    TendstoUniformlyOn (Ah1D f) (A01D f) (𝓝[>] 0) (Set.Icc 0 1) := by
  have hP := Metric.tendstoUniformlyOn_iff.mp (tendsto_uniform_primitive_biased hf)
  have hC := Metric.tendsto_nhds.mp (tendsto_fluxConst_biased hf)
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  filter_upwards [hP (ε / 2) (half_pos hε), hC (ε / 2) (half_pos hε)] with h hhP hhC x hx
  have h1 := hhP x hx; have h2 := hhC; rw [Real.dist_eq] at h1
  rw [Real.dist_eq, abs_sub_comm] at h2
  rw [Real.dist_eq, show A01D f x - Ah1D f h x =
    (P01D f x - Ph1D f h x) + (C01D f - Ch1D f h) by ring]
  exact (abs_add_le _ _).trans_lt (by linarith)

/-- Uniform convergence on $[0, 1]$ of the 1D flux integral primitive of $u_h$ to $u_0$. -/
theorem tendsto_uniform_biasedDrmSolution {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1)))) :
    let f₁ : ℝ → ℝ := fun t ↦ f (WithLp.toLp 2 ![t])
    let g_h : ℝ → ℝ → ℝ := fun h t ↦ f₁ t * periodicBiasKernel h t
    TendstoUniformlyOn
      (fun h x ↦ ∫ s in (0 : ℝ)..x, (fluxPrimitive (g_h h) s +
        fluxConst (periodicBiasKernel h) (g_h h)) / periodicBiasKernel h s)
      (fun x ↦ ∫ s in (0 : ℝ)..x, (fluxPrimitive f₁ s +
        fluxConst (fun _ ↦ biasKernelEff) f₁) / biasKernelEff) (𝓝[>] 0) (Set.Icc 0 1) := by
  intro f₁ g_h; have : IsFiniteMeasure μ₀₁ := ⟨by simp⟩
  have hA0_c : ContinuousOn (A01D f) (Set.Icc 0 1) :=
    (continuousOn_P01D hf).add (continuousOn_const (c := C01D f))
  have hAh_c : ∀ h, ContinuousOn (Ah1D f h) (Set.Icc 0 1) := fun h ↦
    (continuousOn_Ph1D hf h).add (continuousOn_const (c := Ch1D f h))
  have hA0_top := memLp_top_of_continuousOn_Icc hA0_c
  have hAh_top : ∀ h, MemLp (Ah1D f h) ⊤ μ₀₁ := fun h ↦ memLp_top_of_continuousOn_Icc (hAh_c h)
  have hdiff := tendsto_integral_abs_mul_sub_zero (memLp_const (1 : ℝ)) hAh_top hA0_top
    (tendstoUniformlyOn_biasedFluxNum hf)
  change TendstoUniformlyOn (fun h x ↦ ∫ s in (0 : ℝ)..x, Ah1D f h s / periodicBiasKernel h s)
    (fun x ↦ ∫ s in (0 : ℝ)..x, A01D f s / biasKernelEff) (𝓝[>] 0) (Set.Icc 0 1)
  simpa only [div_eq_mul_inv] using tendstoUniformlyOn_invBiasKernel_limit
    (hA0_top.mono_exponent (by norm_num)) (fun h ↦ (hAh_top h).mono_exponent (by norm_num))
    (by simpa only [one_mul] using hdiff)

/-- **Strong $L^2((0, 1))$ convergence (`StochasticIntegrationFinal.tex:537`)**: $u_h \to u_0$. -/
theorem tendsto_value_biasedDrmSolution {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1)))) :
    Tendsto (fun h ↦
      ‖TauCeti.W1p.value (biasedDrmSolution h hf : TauCeti.W1p volume (unitCubeOpen 1) 2) -
        TauCeti.W1p.value (homogenizedSolution hf : TauCeti.W1p volume (unitCubeOpen 1) 2)‖)
      (𝓝[>] 0) (nhds 0) := by
  have hunif := Metric.tendstoUniformlyOn_iff.mp (tendsto_uniform_biasedDrmSolution hf)
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hunif (ε / 2) (half_pos hε)] with h hh
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
  set d := TauCeti.W1p.value (biasedDrmSolution h hf : W₁) -
    TauCeti.W1p.value (homogenizedSolution hf : W₁)
  have hae : ∀ᵐ x ∂μ₁, ‖d x‖ ^ 2 ≤ (ε / 2) ^ 2 := by
    filter_upwards [Lp.coeFn_sub (TauCeti.W1p.value (biasedDrmSolution h hf : W₁))
      (TauCeti.W1p.value (homogenizedSolution hf : W₁)), (biasedDrmSolution_flux_ae h hf).1,
      (homogenizedSolution_flux_ae hf).1, ae_restrict_mem (unitCubeOpen 1).isOpen.measurableSet]
      with x hsub huh hu0 hx
    have hdx : ‖d x‖ < ε / 2 := by
      rw [show d x = (∫ s in (0 : ℝ)..(x 0), Ah1D f h s / periodicBiasKernel h s) -
          ∫ s in (0 : ℝ)..(x 0), A01D f s / biasKernelEff by
        change (TauCeti.W1p.value (biasedDrmSolution h hf : W₁) -
          TauCeti.W1p.value (homogenizedSolution hf : W₁)) x = _
        rw [hsub, Pi.sub_apply, huh, hu0], Real.norm_eq_abs, abs_sub_comm]
      simpa only [Real.dist_eq] using
        hh (x 0) (Set.Ioo_subset_Icc_self (mem_unitCubeOpen_iff.mp hx 0))
    exact pow_le_pow_left₀ (norm_nonneg _) hdx.le 2
  have : IsFiniteMeasure μ₁ :=
    isFiniteMeasure_restrict.mpr (isBounded_unitCubeOpen 1).measure_lt_top.ne
  have hsq : ‖d‖ ^ 2 ≤ (ε / 2) ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    refine (integral_mono_ae ((L2.integrable_inner d d).congr (Eventually.of_forall fun _ ↦
      real_inner_self_eq_norm_sq _)) (integrable_const _) hae).trans_eq ?_
    rw [setIntegral_unitCubeOpen1_eq_intervalIntegral (fun _ ↦ (ε / 2) ^ 2),
      intervalIntegral.integral_const]; norm_num
  exact (sq_lt_sq₀ (norm_nonneg _) hε.le).mp (hsq.trans_lt (by nlinarith))

private lemma tendsto_one_div_atTop_nhdsWithin_Ioi :
    Tendsto (fun N : ℕ ↦ 1 / (N : ℝ)) atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_atTop_nhds_zero_nat,
    eventually_atTop.mpr ⟨1, fun _ hN ↦ one_div_pos.mpr (Nat.cast_pos.mpr hN)⟩⟩

/-- Strong $L^2((0, 1))$ convergence along uniform mesh refinements $h = 1 / N$. -/
theorem tendsto_value_biasedDrmSolution_inv_nat {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1)))) :
    Tendsto (fun N : ℕ ↦
      ‖TauCeti.W1p.value (biasedDrmSolution (1 / (N : ℝ)) hf :
          TauCeti.W1p volume (unitCubeOpen 1) 2) -
        TauCeti.W1p.value (homogenizedSolution hf : TauCeti.W1p volume (unitCubeOpen 1) 2)‖)
      atTop (nhds 0) :=
  (tendsto_value_biasedDrmSolution hf).comp tendsto_one_div_atTop_nhdsWithin_Ioi

private lemma memLp_eval_zero_comp (g : Lp (E^1) 2 μ₁) :
    MemLp (fun t : ℝ ↦ g (WithLp.toLp 2 ![t]) 0) 2 μ₀₁ :=
  memLp_comp_euclidSymm ((EuclideanSpace.proj (0 : Fin 1) : E^1 →L[ℝ] ℝ).comp_memLp' (Lp.memLp g))

/-- **Weak $L^2((0, 1))$ gradient convergence**: `⟪∇u_h, g⟫ → ⟪∇u₀, g⟫` as $h \to 0^+$. -/
theorem tendsto_inner_gradient_biasedDrmSolution {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1)))) (g : Lp (E^1) 2 μ₁) :
    Tendsto (fun h ↦ ⟪TauCeti.W1p.gradient (biasedDrmSolution h hf :
          TauCeti.W1p volume (unitCubeOpen 1) 2), g⟫_ℝ)
      (𝓝[>] 0) (nhds ⟪TauCeti.W1p.gradient (homogenizedSolution hf :
        TauCeti.W1p volume (unitCubeOpen 1) 2), g⟫_ℝ) := by
  let g₁ : ℝ → ℝ := fun t ↦ g (WithLp.toLp 2 ![t]) 0
  have hg₁ := memLp_eval_zero_comp g
  have hA0_c : ContinuousOn (A01D f) (Set.Icc 0 1) :=
    (continuousOn_P01D hf).add (continuousOn_const (c := C01D f))
  have hAh_c : ∀ h, ContinuousOn (Ah1D f h) (Set.Icc 0 1) := fun h ↦
    (continuousOn_Ph1D hf h).add (continuousOn_const (c := Ch1D f h))
  have hA0_top := memLp_top_of_continuousOn_Icc hA0_c
  have hAh_top : ∀ h, MemLp (Ah1D f h) ⊤ μ₀₁ := fun h ↦ memLp_top_of_continuousOn_Icc (hAh_c h)
  have hlim := (tendstoUniformlyOn_invBiasKernel_limit (hg₁.mul hA0_top)
    (fun h ↦ hg₁.mul (hAh_top h)) (tendsto_integral_abs_mul_sub_zero hg₁ hAh_top hA0_top
      (tendstoUniformlyOn_biasedFluxNum hf))).tendsto_at (right_mem_Icc.2 zero_le_one)
  dsimp only [Pi.mul_apply] at hlim
  have h_eq : ∀ h : ℝ, ⟪TauCeti.W1p.gradient (biasedDrmSolution h hf : W₁), g⟫_ℝ =
      ∫ s in (0 : ℝ)..1, g₁ s * Ah1D f h s * (periodicBiasKernel h s)⁻¹ := fun h ↦ by
    rw [L2.inner_def]
    refine (integral_congr_ae (g := fun x : E^1 ↦
        g₁ (x 0) * Ah1D f h (x 0) * (periodicBiasKernel h (x 0))⁻¹)
      ((biasedDrmSolution_flux_ae h hf).2.mono fun x hx ↦ ?_)).trans
      (setIntegral_unitCubeOpen1_eq_intervalIntegral
        (fun s ↦ g₁ s * Ah1D f h s * (periodicBiasKernel h s)⁻¹))
    dsimp only; rw [real_inner_comm, euclid1_inner_eq_mul, hx,
      show g x 0 = g₁ (x 0) by dsimp [g₁]; rw [euclidOneLI_symm_coord]]
    simp only [Matrix.cons_val_fin_one, div_eq_mul_inv]; ring
  have h0_eq : ⟪TauCeti.W1p.gradient (homogenizedSolution hf : W₁), g⟫_ℝ =
      ∫ s in (0 : ℝ)..1, g₁ s * A01D f s * biasKernelEff⁻¹ := by
    rw [L2.inner_def]
    refine (integral_congr_ae (g := fun x : E^1 ↦
        g₁ (x 0) * A01D f (x 0) * biasKernelEff⁻¹)
      ((homogenizedSolution_flux_ae hf).2.mono fun x hx ↦ ?_)).trans
      (setIntegral_unitCubeOpen1_eq_intervalIntegral (fun s ↦ g₁ s * A01D f s * biasKernelEff⁻¹))
    dsimp only; rw [real_inner_comm, euclid1_inner_eq_mul, hx,
      show g x 0 = g₁ (x 0) by dsimp [g₁]; rw [euclidOneLI_symm_coord]]
    simp only [Matrix.cons_val_fin_one, div_eq_mul_inv]; ring
  simpa only [h_eq, h0_eq] using hlim

/-- **Weak $H^1((0, 1))$ convergence (`StochasticIntegrationFinal.tex:537`)**:
$T(u_h) \to T(u_0)$ as $h \to 0^+$ for every $T \in (W^{1,2}((0, 1)))^*$. -/
theorem tendsto_strongDual_w1p_biasedDrmSolution {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1))))
    (T : StrongDual ℝ (TauCeti.W1p volume (unitCubeOpen 1) 2)) :
    Tendsto (fun h ↦ T (biasedDrmSolution h hf : TauCeti.W1p volume (unitCubeOpen 1) 2))
      (𝓝[>] 0) (nhds (T (homogenizedSolution hf : TauCeti.W1p volume (unitCubeOpen 1) 2))) := by
  obtain ⟨T_ext, hT_ext, _⟩ := exists_extension_norm_eq
    (TauCeti.w1pSubmodule volume (unitCubeOpen 1) 2).toSubmodule T
  let J := (InnerProductSpace.toDual ℝ
    (TauCeti.Sobolev1JetLp volume (unitCubeOpen 1) 2)).symm T_ext
  have hT_eq : ∀ u : W₁, T u =
      ⟪TauCeti.W1p.value u, TauCeti.Sobolev1JetLp.value J⟫_ℝ +
      ⟪TauCeti.W1p.gradient u, TauCeti.Sobolev1JetLp.gradient J⟫_ℝ := fun u ↦ by
    have h1 : T u = ⟪(u : TauCeti.Sobolev1JetLp volume (unitCubeOpen 1) 2), J⟫_ℝ :=
      (hT_ext u).symm.trans (InnerProductSpace.toDual_symm_apply.symm.trans (real_inner_comm _ _))
    rw [h1, L2.inner_def, L2.inner_def, L2.inner_def,
      ← integral_add (L2.integrable_inner _ _) (L2.integrable_inner _ _)]
    refine integral_congr_ae ?_
    filter_upwards [TauCeti.W1p.coe_ae_eq_toLp_value_gradient u,
      TauCeti.Sobolev1JetLp.value_apply_ae J, TauCeti.Sobolev1JetLp.gradient_apply_ae J]
      with x hu hJv hJg
    rw [hu, WithLp.prod_inner_apply, hJv, hJg]; rfl
  have hval : Tendsto (fun h ↦ ⟪TauCeti.W1p.value (biasedDrmSolution h hf : W₁),
        TauCeti.Sobolev1JetLp.value J⟫_ℝ) (𝓝[>] 0)
      (nhds ⟪TauCeti.W1p.value (homogenizedSolution hf : W₁), TauCeti.Sobolev1JetLp.value J⟫_ℝ) :=
    (continuous_id.inner continuous_const).continuousAt.tendsto.comp
      (tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_value_biasedDrmSolution hf))
  simpa only [hT_eq] using hval.add (tendsto_inner_gradient_biasedDrmSolution hf _)

/-- **Weak $H^1_0((0, 1))$ convergence (`StochasticIntegrationFinal.tex:537`)**:
$T(u_h) \to T(u_0)$ as $h \to 0^+$ for every $T \in H^{-1}((0, 1))$. -/
theorem tendsto_strongDual_biasedDrmSolution {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1))))
    (T : StrongDual ℝ (TauCeti.W1p0 volume (unitCubeOpen 1) 2)) :
    Tendsto (fun h ↦ T (biasedDrmSolution h hf)) (𝓝[>] 0)
      (nhds (T (homogenizedSolution hf))) := by
  obtain ⟨T_w1p, hT_w1p, _⟩ := exists_extension_norm_eq
    (TauCeti.w1p0Submodule volume (unitCubeOpen 1) 2).toSubmodule T
  simpa only [hT_w1p] using tendsto_strongDual_w1p_biasedDrmSolution hf T_w1p

/-- Weak $H^1_0((0, 1))$ convergence along uniform mesh refinements $h = 1 / N$. -/
theorem tendsto_strongDual_biasedDrmSolution_inv_nat {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1))))
    (T : StrongDual ℝ (TauCeti.W1p0 volume (unitCubeOpen 1) 2)) :
    Tendsto (fun N : ℕ ↦ T (biasedDrmSolution (1 / (N : ℝ)) hf)) atTop
      (nhds (T (homogenizedSolution hf))) :=
  (tendsto_strongDual_biasedDrmSolution hf T).comp tendsto_one_div_atTop_nhdsWithin_Ioi

/-- Exact limiting squared $H^1_0$-seminorm of $u_h$ as $h \to 0^+$:
$\|\nabla u_h\|_{L^2}^2 \to W_{\mathrm{inv},2} W_{\mathrm{eff}}^2 \|\nabla u_0\|_{L^2}^2$. -/
theorem tendsto_norm_gradient_sq_biasedDrmSolution {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1)))) :
    Tendsto (fun h ↦
      ‖TauCeti.W1p.gradient (biasedDrmSolution h hf : TauCeti.W1p volume (unitCubeOpen 1) 2)‖ ^ 2)
      (𝓝[>] 0) (nhds (biasKernelInvSqMean * biasKernelEff ^ 2 *
        ‖TauCeti.W1p.gradient (homogenizedSolution hf :
          TauCeti.W1p volume (unitCubeOpen 1) 2)‖ ^ 2)) := by
  have : IsFiniteMeasure μ₀₁ := ⟨by simp⟩
  have hA0_cont : ContinuousOn (A01D f) (Set.Icc 0 1) :=
    (continuousOn_P01D hf).add (continuousOn_const (c := C01D f))
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hA0_cont
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM 0 (left_mem_Icc.2 zero_le_one))
  have hsq_unif : TendstoUniformlyOn (fun h t ↦ Ah1D f h t ^ 2) (fun t ↦ A01D f t ^ 2)
      (𝓝[>] 0) (Set.Icc 0 1) := by
    have hunif := Metric.tendstoUniformlyOn_iff.mp (tendstoUniformlyOn_biasedFluxNum hf)
    rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
    filter_upwards [hunif (min 1 (ε / (2 * M + 2))) (by positivity)] with h hh t ht
    have h1 := hh t ht; rw [Real.dist_eq, abs_sub_comm] at h1
    have hle1 : |Ah1D f h t - A01D f t| ≤ 1 := h1.le.trans (min_le_left _ _)
    have hleM : |Ah1D f h t + A01D f t| ≤ 2 * M + 1 := by
      have htM := hM t ht; rw [Real.norm_eq_abs] at htM
      calc |Ah1D f h t + A01D f t| = |(Ah1D f h t - A01D f t) + 2 * A01D f t| := by ring_nf
        _ ≤ |Ah1D f h t - A01D f t| + 2 * |A01D f t| :=
          (abs_add_le _ _).trans (by gcongr; rw [abs_mul, abs_of_pos two_pos])
        _ ≤ 2 * M + 1 := by linarith
    rw [Real.dist_eq, abs_sub_comm, show Ah1D f h t ^ 2 - A01D f t ^ 2 =
      (Ah1D f h t - A01D f t) * (Ah1D f h t + A01D f t) by ring, abs_mul]
    calc |Ah1D f h t - A01D f t| * |Ah1D f h t + A01D f t|
      _ ≤ |Ah1D f h t - A01D f t| * (2 * M + 1) := mul_le_mul_of_nonneg_left hleM (abs_nonneg _)
      _ < min 1 (ε / (2 * M + 2)) * (2 * M + 1) := mul_lt_mul_of_pos_right h1 (by positivity)
      _ ≤ (ε / (2 * M + 2)) * (2 * M + 1) := mul_le_mul_of_nonneg_right (min_le_right _ _)
        (by positivity)
      _ < ε := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [hε]
  have hAh2_top : ∀ h, MemLp (fun t ↦ Ah1D f h t ^ 2) ⊤ μ₀₁ := fun h ↦
    memLp_top_of_continuousOn_Icc (((continuousOn_Ph1D hf h).add
      (continuousOn_const (c := Ch1D f h))).pow 2)
  have hA02_top : MemLp (fun t ↦ A01D f t ^ 2) ⊤ μ₀₁ :=
    memLp_top_of_continuousOn_Icc (hA0_cont.pow 2)
  have hsq_c : ContinuousOn (fun y : ℝ ↦ (biasKernel0 (2 * y - 1) ^ 2)⁻¹) (Set.Icc 0 1) :=
    continuousOn_of_forall_continuousAt fun _ hy ↦
      (continuous_biasKernel0_two_mul.pow 2).continuousAt.inv₀
        (pow_pos (biasKernel0_two_mul_pos hy) 2).ne'
  have hzero : ∫ y in (0 : ℝ)..1,
      ((biasKernel0 (2 * y - 1) ^ 2)⁻¹ - biasKernelInvSqMean) = 0 := by
    rw [intervalIntegral.integral_sub
      ((hsq_c.mono (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)).le).intervalIntegrable)
      intervalIntegrable_const, ← biasKernelInvSqMean_eq_periodic, intervalIntegral.integral_const]
    norm_num
  have hbd : ∀ h s, |(periodicBiasKernel h s ^ 2)⁻¹| ≤ ((2 - 2 * Real.log 2) ^ 2)⁻¹ := fun h s ↦ by
    have hc := (periodicBiasKernel_bounds h s).1
    rw [abs_of_nonneg (inv_nonneg.mpr (pow_pos (hc.trans_le
      (periodicBiasKernel_bounds h s).2.1) 2).le)]
    exact inv_anti₀ (pow_pos hc 2) (pow_le_pow_left₀ hc.le (periodicBiasKernel_bounds h s).2.1 2)
  have hdiff := tendsto_integral_abs_mul_sub_zero (memLp_const (1 : ℝ)) hAh2_top hA02_top hsq_unif
  have hlim := (tendstoUniformlyOn_weighted_osc_limit (hsq_c.sub continuousOn_const) hzero
    (inv_nonneg.mpr (pow_pos (periodicBiasKernel_bounds 1 0).1 2).le)
    (periodicBiasKernel_comp_sub_eq (fun t ↦ (t ^ 2)⁻¹) biasKernelInvSqMean) hbd
    (fun h ↦ aestronglyMeasurable_iff_aemeasurable.mpr
      ((aestronglyMeasurable_periodicBiasKernel_real h).aemeasurable.pow_const 2).inv)
    (hA02_top.mono_exponent (by norm_num))
    (fun h ↦ (hAh2_top h).mono_exponent (by norm_num))
    (by simpa only [one_mul] using hdiff)).tendsto_at (right_mem_Icc.2 zero_le_one)
  have hn_sq : ∀ r : ℝ, ‖WithLp.toLp 2 ![r]‖ ^ 2 = r ^ 2 := fun r ↦ by
    rw [PiLp.norm_sq_eq_of_L2]; simp [Real.norm_eq_abs, sq_abs]
  have hh_eq : ∀ h : ℝ, ‖TauCeti.W1p.gradient (biasedDrmSolution h hf : W₁)‖ ^ 2 =
      ∫ s in (0 : ℝ)..1, Ah1D f h s ^ 2 * (periodicBiasKernel h s ^ 2)⁻¹ := fun h ↦ by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      integral_congr_ae ((biasedDrmSolution_flux_ae h hf).2.mono fun x hx ↦ by
        change ‖TauCeti.W1p.gradient (biasedDrmSolution h hf : W₁) x‖ ^ 2 =
          (fun s ↦ (Ah1D f h s / periodicBiasKernel h s) ^ 2) (x 0)
        rw [hx, hn_sq]), setIntegral_unitCubeOpen1_eq_intervalIntegral
        (fun s ↦ (Ah1D f h s / periodicBiasKernel h s) ^ 2)]
    exact intervalIntegral.integral_congr fun _ _ ↦ by rw [div_pow, div_eq_mul_inv]
  have h0_eq : biasKernelInvSqMean * biasKernelEff ^ 2 *
      ‖TauCeti.W1p.gradient (homogenizedSolution hf : W₁)‖ ^ 2 =
      ∫ s in (0 : ℝ)..1, A01D f s ^ 2 * biasKernelInvSqMean := by
    rw [← TauCeti.W1p.integral_norm_gradient_sq_eq_norm_gradient_sq,
      integral_congr_ae ((homogenizedSolution_flux_ae hf).2.mono fun x hx ↦ by
        change ‖TauCeti.W1p.gradient (homogenizedSolution hf : W₁) x‖ ^ 2 =
          (fun s ↦ (A01D f s / biasKernelEff) ^ 2) (x 0)
        rw [hx, hn_sq]), setIntegral_unitCubeOpen1_eq_intervalIntegral
        (fun s ↦ (A01D f s / biasKernelEff) ^ 2), ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun _ _ ↦ by field_simp [biasKernelEff_pos.ne']
  simpa only [hh_eq, h0_eq] using hlim

private lemma not_tendsto_w1p_of_homogenized_limits {α : Type*} {l : Filter α} [NeBot l]
    {r : α → ℝ} (hr : Tendsto r l (𝓝[>] 0)) {f : E^1 → ℝ} (hf : MemLp f 2 μ₁)
    (hne : homogenizedSolution hf ≠ 0) (w : W₁) :
    ¬ Tendsto (fun a ↦ (biasedDrmSolution (r a) hf : W₁)) l (nhds w) := by
  intro ht
  have hv1 := (TauCeti.W1p.valueL (mu := volume) (Omega := unitCubeOpen 1)
    (p := 2)).continuous.continuousAt.tendsto.comp ht
  simp only [Function.comp_def, TauCeti.W1p.valueL_apply] at hv1
  have hv0 : Tendsto (fun a ↦ TauCeti.W1p.value (biasedDrmSolution (r a) hf : W₁)) l
      (nhds (TauCeti.W1p.value (homogenizedSolution hf : W₁))) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr ((tendsto_value_biasedDrmSolution hf).comp hr)
  have hw_eq : w = (homogenizedSolution hf : W₁) :=
    TauCeti.W1p.ext_value (tendsto_nhds_unique hv1 hv0)
  have hg1 := ((TauCeti.W1p.gradientL (mu := volume) (Omega := unitCubeOpen 1)
    (p := 2)).continuous.norm.pow 2).continuousAt.tendsto.comp ht
  simp only [Pi.pow_apply, TauCeti.W1p.gradientL_apply, hw_eq] at hg1
  have huniq := tendsto_nhds_unique ((tendsto_norm_gradient_sq_biasedDrmSolution hf).comp hr) hg1
  have hgrad_pos : 0 < ‖TauCeti.W1p.gradient (homogenizedSolution hf : W₁)‖ ^ 2 := by
    refine sq_pos_iff.mpr fun h0 ↦ hne (Subtype.ext (TauCeti.W1p.ext_value ?_))
    have hp := TauCeti.W1p.norm_value_le_mul_norm_gradient_of_subset_slab
      unitCubeOpen_one_subset_slab (homogenizedSolution hf).2
    rw [h0, mul_zero] at hp
    rw [norm_eq_zero.mp (le_antisymm hp (norm_nonneg _)),
      show ((0 : W₀₁) : W₁) = 0 from rfl, ← TauCeti.W1p.valueL_apply, map_zero]
  exact one_lt_biasKernelInvSqMean_mul_biasKernelEff_sq.ne'
    (mul_right_cancel₀ hgrad_pos.ne' (huniq.trans (one_mul _).symm))

/-- **Failure of strong $H^1((0, 1))$ convergence (`StochasticIntegrationFinal.tex:541`)**:
whenever $u_0 \ne 0$, $u_h$ fails to converge in $W^{1,2}((0, 1))$ as $h \to 0^+$. -/
theorem not_tendsto_biasedDrmSolution_w1p_of_ne_zero {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1))))
    (hne : homogenizedSolution hf ≠ 0) (w : TauCeti.W1p volume (unitCubeOpen 1) 2) :
    ¬ Tendsto (fun h ↦ (biasedDrmSolution h hf : TauCeti.W1p volume (unitCubeOpen 1) 2))
      (𝓝[>] 0) (nhds w) :=
  not_tendsto_w1p_of_homogenized_limits tendsto_id hf hne w

/-- Whenever $u_0 \ne 0$, $u_h$ fails to converge strongly in $W^{1,2}_0((0, 1))$ as
$h \to 0^+$. -/
theorem not_tendsto_biasedDrmSolution_of_ne_zero {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1))))
    (hne : homogenizedSolution hf ≠ 0) (w : TauCeti.W1p0 volume (unitCubeOpen 1) 2) :
    ¬ Tendsto (fun h ↦ biasedDrmSolution h hf) (𝓝[>] 0) (nhds w) := fun ht ↦
  not_tendsto_biasedDrmSolution_w1p_of_ne_zero hf hne (w : W₁)
    (continuous_subtype_val.continuousAt.tendsto.comp ht)

/-- Failure of strong $H^1((0, 1))$ convergence along uniform mesh refinements $h = 1 / N$. -/
theorem not_tendsto_biasedDrmSolution_inv_nat_of_ne_zero {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1))))
    (hne : homogenizedSolution hf ≠ 0) (w : TauCeti.W1p volume (unitCubeOpen 1) 2) :
    ¬ Tendsto (fun N : ℕ ↦ (biasedDrmSolution (1 / (N : ℝ)) hf :
        TauCeti.W1p volume (unitCubeOpen 1) 2)) atTop (nhds w) :=
  not_tendsto_w1p_of_homogenized_limits tendsto_one_div_atTop_nhdsWithin_Ioi hf hne w

/-- Whenever `u* ≠ 0`, `biasedDrmSolution h hf` fails to converge in $L^2((0, 1))$ to `u*`
as $h \to 0^+$ (`StochasticIntegrationFinal.tex:541`). -/
theorem not_tendsto_value_biasedDrmSolution_poisson_of_ne_zero {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1))))
    {uStar : TauCeti.W1p0 volume (unitCubeOpen 1) 2}
    (huStar : IsWeakPoissonSolution (unitCubeOpen 1) f uStar) (hne : uStar ≠ 0) :
    ¬ Tendsto (fun h ↦
      ‖TauCeti.W1p.value (biasedDrmSolution h hf : TauCeti.W1p volume (unitCubeOpen 1) 2) -
        TauCeti.W1p.value (uStar : TauCeti.W1p volume (unitCubeOpen 1) 2)‖)
      (𝓝[>] 0) (nhds 0) := fun ht ↦
  homogenizedSolution_ne_poissonSolution hf huStar hne
    (Subtype.ext (TauCeti.W1p.ext_value (tendsto_nhds_unique
      (tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_value_biasedDrmSolution hf))
      (tendsto_iff_norm_sub_tendsto_zero.mpr ht))))

/-- Exceptional $f = 0$ a.e. case (`StochasticIntegrationFinal.tex:541`):
`biasedDrmSolution h hf = 0`. -/
theorem biasedDrmSolution_eq_zero_of_ae_eq_zero (h : ℝ) {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1))))
    (hf0 : f =ᵐ[volume.restrict (unitCubeOpen 1 : Set (E^1))] 0) :
    biasedDrmSolution h hf = 0 := by
  refine (biasedDrmSolution_eq h hf (isWeightedEulerLagrange_iff.mpr fun v ↦ ?_)).symm
  rw [show ((0 : W₀₁) : W₁) = 0 from rfl]
  exact (integral_congr_ae (g := fun _ ↦ 0) (by
    filter_upwards [w1p0_gradient_zero_ae, hf0] with x hg hf_x
    have hfx : f x = 0 := hf_x; rw [hg, inner_zero_left, hfx]; ring)).trans (by simp)

/-- Exceptional $f = 0$ a.e. case (`StochasticIntegrationFinal.tex:541`):
`homogenizedSolution hf = 0`. -/
theorem homogenizedSolution_eq_zero_of_ae_eq_zero {f : E^1 → ℝ}
    (hf : MemLp f 2 (volume.restrict (unitCubeOpen 1 : Set (E^1))))
    (hf0 : f =ᵐ[volume.restrict (unitCubeOpen 1 : Set (E^1))] 0) :
    homogenizedSolution hf = 0 := by
  refine (homogenizedSolution_eq hf (isHomogenizedSolution_iff.mpr fun v ↦ ?_)).symm
  rw [show ((0 : W₀₁) : W₁) = 0 from rfl]
  exact (integral_congr_ae (g := fun _ ↦ 0) (by
    filter_upwards [w1p0_gradient_zero_ae, hf0] with x hg hf_x
    have hfx : f x = 0 := hf_x; rw [hg, inner_zero_left, hfx]; ring)).trans (by simp)

end

end Papers.arxiv_2504_11976
