module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sayantan Choudhury, Nicolas Loizou,
   "Extragradient Method for $(L_0, L_1)$-Lipschitz Root-finding Problems", arXiv:2510.22421,
   https://arxiv.org/abs/2510.22421v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2510_22421/README.md.
-/

public import PaperLib.Optimization.MonotoneEquation.HalfspaceProjection
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Papers.arxiv_2510_22421.Defs

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2510_22421.SegmentIntegral
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Equivalent Jacobian Characterization of $(\alpha, L_0, L_1)$-Lipschitz Operators

Formalizes Section 2.1 (`\eqref{eq:jacobian}`,
`\eqref{eq:equiv_formulation}`) and Appendix E.1 of Sayantan Choudhury and Nicolas Loizou,
*Extragradient Method for $(L_0, L_1)$-Lipschitz Root-finding Problems* (`arXiv:2510.22421`).

## Main declarations

- `Papers.arxiv_2510_22421.isAlphaSymL0L1_iff_norm_fderiv_le`: Theorem 2.1 equivalence
  between `IsAlphaSymL0L1 α L₀ L₁ F` and `‖fderiv ℝ F x‖ ≤ L₀ + L₁ * ‖F x‖ ^ α`.
- `Papers.arxiv_2510_22421.norm_fderiv_eq_singularValues_zero`: Jacobian operator norm equals
  largest singular value in finite dimensions.
- `Papers.arxiv_2510_22421.isAlphaSymL0L1_saddleOperator_iff_norm_fderiv_le`: specialization of
  Theorem 2.1 to `MonotoneEquation.saddleOperator`.
- `Papers.arxiv_2510_22421.norm_fderiv_le_of_lipschitz`: `L₁ = 0` specialization.
- `Papers.arxiv_2510_22421.saddleGradientOp`,
  `Papers.arxiv_2510_22421.contDiff_saddleGradientOp`,
  `Papers.arxiv_2510_22421.fderiv_saddleGradientOp_apply`,
  `Papers.arxiv_2510_22421.isAlphaSymL0L1_saddleGradientOp_iff_norm_fderiv_le`: explicit
  `\eqref{eq:jacobian}` 2×2 block Jacobian formula for `C²` min-max objectives `ℒ : U × V → ℝ`.

## Source correspondence

- Theorem 2.1 (`\label{thm:equiv_formulation}`, `\eqref{eq:equiv_formulation}`):
  `isAlphaSymL0L1_iff_norm_fderiv_le`, `norm_fderiv_eq_singularValues_zero`,
  `isAlphaSymL0L1_saddleOperator_iff_norm_fderiv_le`, `norm_fderiv_le_of_lipschitz`.
- Eq. `\eqref{eq:jacobian}`: `saddleGradientOp`, `contDiff_saddleGradientOp`,
  `fderiv_saddleGradientOp_apply`, `isAlphaSymL0L1_saddleGradientOp_iff_norm_fderiv_le`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2510_22421

open Filter MeasureTheory Set Topology
open scoped Gradient InnerProductSpace

section EquivFormulation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Theorem 2.1 (`\label{thm:equiv_formulation}`, Eq. `\eqref{eq:equiv_formulation}`)**: for a
`C¹` operator `F : E → E` on a complete real inner product space, `F` is `α`-symmetric
`(L₀, L₁)`-Lipschitz if and only if `0 < α ≤ 1`, `0 ≤ L₀, L₁`, and for every `x : E`,
`‖fderiv ℝ F x‖ ≤ L₀ + L₁ * ‖F x‖ ^ α`. -/
theorem isAlphaSymL0L1_iff_norm_fderiv_le {α L₀ L₁ : ℝ} {F : E → E} [CompleteSpace E]
    (hF : ContDiff ℝ 1 F) :
    IsAlphaSymL0L1 α L₀ L₁ F ↔
      0 < α ∧ α ≤ 1 ∧ 0 ≤ L₀ ∧ 0 ≤ L₁ ∧
        ∀ x : E, ‖fderiv ℝ F x‖ ≤ L₀ + L₁ * ‖F x‖ ^ α := by
  have hcont : Continuous F := hF.continuous
  have hcont_seg : ∀ x y : E,
      ContinuousOn (fun θ : ℝ ↦ F (θ • x + (1 - θ) • y)) (Icc 0 1) := fun x y ↦
    (hcont.comp ((continuous_id.smul continuous_const).add
      ((continuous_const.sub continuous_id).smul continuous_const))).continuousOn
  rw [isAlphaSymL0L1_iff_integral hcont_seg]
  constructor
  · rintro ⟨hα0, hα1, hL₀, hL₁, hint⟩
    refine ⟨hα0, hα1, hL₀, hL₁, fun x ↦ ?_⟩
    refine ContinuousLinearMap.opNorm_le_bound _
      (add_nonneg hL₀ (mul_nonneg hL₁ (Real.rpow_nonneg (norm_nonneg _) _))) fun u ↦ ?_
    rcases eq_or_ne u 0 with rfl | hu
    · simp only [map_zero, norm_zero, mul_zero]
      positivity
    · set unit : E := ‖u‖⁻¹ • u
      have hunit : ‖unit‖ = 1 := by
        simp [unit, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]
      have hunit_bound : ∀ t : ℝ, 0 < t →
          ‖F (x + t • unit) - F x‖ / t ≤
            L₀ + L₁ * (∫ τ in (0 : ℝ)..t, ‖F (x + τ • unit)‖ ^ α) / t := by
        intro t ht
        have hstep := hint (x + t • unit) x
        have hseg_eq : ∀ θ : ℝ, θ • (x + t • unit) + (1 - θ) • x = x + (θ * t) • unit :=
          fun θ ↦ by module
        have hdiff_eq : (x + t • unit) - x = t • unit := by module
        simp_rw [hseg_eq] at hstep
        rw [hdiff_eq, norm_smul, Real.norm_of_nonneg ht.le, hunit, mul_one] at hstep
        have hch : ∫ θ in (0 : ℝ)..1, ‖F (x + (θ * t) • unit)‖ ^ α =
            t⁻¹ * ∫ τ in (0 : ℝ)..t, ‖F (x + τ • unit)‖ ^ α := by
          have h1 := intervalIntegral.integral_comp_mul_right
            (fun τ ↦ ‖F (x + τ • unit)‖ ^ α) ht.ne' (a := (0 : ℝ)) (b := 1)
          simpa [zero_mul, one_mul, smul_eq_mul, mul_comm t⁻¹] using h1
        rw [hch] at hstep
        have hdiv := (div_le_iff₀ ht).mpr hstep
        refine hdiv.trans_eq ?_
        ring
      have hcont_line : Continuous (fun τ : ℝ ↦ ‖F (x + τ • unit)‖ ^ α) :=
        ((hcont.comp (continuous_const.add (continuous_id.smul continuous_const))).norm).rpow_const
          fun _ ↦ Or.inr hα0.le
      have hderiv_int : HasDerivAt (fun t : ℝ ↦ ∫ τ in (0 : ℝ)..t, ‖F (x + τ • unit)‖ ^ α)
          (‖F (x + (0 : ℝ) • unit)‖ ^ α) 0 :=
        intervalIntegral.integral_hasDerivAt_right (hcont_line.intervalIntegrable 0 0)
          (hcont_line.aestronglyMeasurable.stronglyMeasurableAtFilter)
          hcont_line.continuousAt
      have hderiv_slope : Tendsto (fun t : ℝ ↦
          (∫ τ in (0 : ℝ)..t, ‖F (x + τ • unit)‖ ^ α) / t) (𝓝[>] 0)
          (𝓝 (‖F x‖ ^ α)) := by
        have h0 : ∫ τ in (0 : ℝ)..0, ‖F (x + τ • unit)‖ ^ α = 0 := intervalIntegral.integral_same
        have hder := hderiv_int.tendsto_slope_zero_right
        simpa [h0, smul_eq_mul, div_eq_inv_mul] using hder
      have hrhs_tendsto : Tendsto (fun t : ℝ ↦
          L₀ + L₁ * (∫ τ in (0 : ℝ)..t, ‖F (x + τ • unit)‖ ^ α) / t) (𝓝[>] 0)
          (𝓝 (L₀ + L₁ * ‖F x‖ ^ α)) := by
        have hmul : Tendsto (fun t : ℝ ↦ L₁ * ((∫ τ in (0 : ℝ)..t, ‖F (x + τ • unit)‖ ^ α) / t))
            (𝓝[>] 0) (𝓝 (L₁ * ‖F x‖ ^ α)) :=
          tendsto_const_nhds.mul hderiv_slope
        have hadd := tendsto_const_nhds.add hmul (a := L₀)
        simpa [mul_div_assoc] using hadd
      have hdiff_F : HasDerivAt (fun t : ℝ ↦ F (x + t • unit)) ((fderiv ℝ F x) unit) 0 := by
        have hfd : HasFDerivAt F (fderiv ℝ F x) (x + (0 : ℝ) • unit) := by
          simpa using (hF.differentiable (by norm_num) x).hasFDerivAt
        have hline : HasDerivAt (fun t : ℝ ↦ x + t • unit) unit 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const unit).const_add x
        simpa [Function.comp_def] using hfd.comp_hasDerivAt 0 hline
      have hlhs_tendsto : Tendsto (fun t : ℝ ↦ ‖F (x + t • unit) - F x‖ / t) (𝓝[>] 0)
          (𝓝 ‖(fderiv ℝ F x) unit‖) := by
        have hslope : Tendsto (fun t : ℝ ↦ t⁻¹ • (F (x + t • unit) - F x)) (𝓝[>] 0)
            (𝓝 ((fderiv ℝ F x) unit)) := by
          simpa [zero_smul, add_zero] using hdiff_F.tendsto_slope_zero_right
        have hnorm := hslope.norm
        refine hnorm.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_eq_div]
      have hunit_le : ‖(fderiv ℝ F x) unit‖ ≤ L₀ + L₁ * ‖F x‖ ^ α := by
        refine le_of_tendsto_of_tendsto hlhs_tendsto hrhs_tendsto ?_
        filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
        exact hunit_bound t ht
      have hscale : ‖(fderiv ℝ F x) u‖ = ‖u‖ * ‖(fderiv ℝ F x) unit‖ := by
        have hu_eq : u = ‖u‖ • unit := by
          simp [unit, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu)]
        conv_lhs => rw [hu_eq, ContinuousLinearMap.map_smul, norm_smul,
          Real.norm_of_nonneg (norm_nonneg _)]
      rw [hscale, mul_comm]
      exact mul_le_mul_of_nonneg_right hunit_le (norm_nonneg u)
  · rintro ⟨hα0, hα1, hL₀, hL₁, hjac⟩
    refine ⟨hα0, hα1, hL₀, hL₁, fun x y ↦ ?_⟩
    set γ : ℝ → E := fun θ ↦ θ • x + (1 - θ) • y
    have hγ : ∀ θ : ℝ, HasDerivAt γ (x - y) θ := fun θ ↦ by
      have h1 : HasDerivAt (fun t : ℝ ↦ t • x) x θ := by
        simpa using (hasDerivAt_id θ).smul_const x
      have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) • y) (-y) θ := by
        have hs : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) θ := by
          simpa using (hasDerivAt_id θ).const_sub (1 : ℝ)
        simpa [neg_one_smul] using hs.smul_const y
      convert h1.add h2 using 1
      module
    have hcomp : ∀ θ : ℝ, HasDerivAt (fun t ↦ F (γ t)) ((fderiv ℝ F (γ θ)) (x - y)) θ :=
      fun θ ↦ (hF.differentiable (by norm_num) (γ θ)).hasFDerivAt.comp_hasDerivAt θ (hγ θ)
    have hderiv_cont : Continuous (fun θ : ℝ ↦ (fderiv ℝ F (γ θ)) (x - y)) := by
      have hfd_cont : Continuous (fderiv ℝ F) := hF.continuous_fderiv (by norm_num)
      have hγ_cont : Continuous γ :=
        (continuous_id.smul continuous_const).add
          ((continuous_const.sub continuous_id).smul continuous_const)
      exact ((ContinuousLinearMap.apply ℝ E (x - y)).continuous).comp (hfd_cont.comp hγ_cont)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun θ _ ↦ hcomp θ) (hderiv_cont.intervalIntegrable 0 1)
    have hγ0 : γ 0 = y := by simp [γ]
    have hγ1 : γ 1 = x := by simp [γ]
    rw [hγ1, hγ0] at hftc
    have hnorm_int : ‖F x - F y‖ ≤ ∫ θ in (0 : ℝ)..1, ‖(fderiv ℝ F (γ θ)) (x - y)‖ := by
      rw [← hftc]
      exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
    have hint1 : IntervalIntegrable (fun θ : ℝ ↦ ‖(fderiv ℝ F (γ θ)) (x - y)‖) volume 0 1 :=
      (hderiv_cont.norm).intervalIntegrable 0 1
    have hint2 : IntervalIntegrable
        (fun θ : ℝ ↦ (L₀ + L₁ * ‖F (γ θ)‖ ^ α) * ‖x - y‖) volume 0 1 := by
      have hφ : Continuous (fun θ : ℝ ↦ (L₀ + L₁ * ‖F (γ θ)‖ ^ α) * ‖x - y‖) := by
        have hγ_cont : Continuous γ :=
          (continuous_id.smul continuous_const).add
            ((continuous_const.sub continuous_id).smul continuous_const)
        exact ((continuous_const.add (continuous_const.mul
          (((hcont.comp hγ_cont).norm).rpow_const fun _ ↦ Or.inr hα0.le))).mul continuous_const)
      exact hφ.intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) zero_le_one hint1 hint2
      fun θ _ ↦
        ((fderiv ℝ F (γ θ)).le_opNorm (x - y)).trans
          (mul_le_mul_of_nonneg_right (hjac (γ θ)) (norm_nonneg _))
    refine hnorm_int.trans (hmono.trans_eq ?_)
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_add intervalIntegrable_const
      (((hcont_seg x y).norm.rpow_const fun _ _ ↦ Or.inr hα0.le).intervalIntegrable_of_Icc
        zero_le_one |>.const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
    simp

/-- Finite-dimensional operator norm of a Jacobian equals its largest singular value. -/
theorem norm_fderiv_eq_singularValues_zero {E' : Type*} [NormedAddCommGroup E']
    [InnerProductSpace ℝ E'] [FiniteDimensional ℝ E'] (F : E' → E') (x : E') :
    ‖fderiv ℝ F x‖ = (fderiv ℝ F x).toLinearMap.singularValues 0 :=
  (fderiv ℝ F x).toLinearMap.norm_toContinuousLinearMap_eq_singularValues_zero

/-- Specialization of Theorem 2.1 to min-max saddle operators `MonotoneEquation.saddleOperator`
on `WithLp 2 (U × V)`. -/
theorem isAlphaSymL0L1_saddleOperator_iff_norm_fderiv_le {U V : Type*}
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {α L₀ L₁ : ℝ} {gradU : U → V → U} {gradV : U → V → V}
    (hF : ContDiff ℝ 1 (MonotoneEquation.saddleOperator gradU gradV)) :
    IsAlphaSymL0L1 α L₀ L₁ (MonotoneEquation.saddleOperator gradU gradV) ↔
      0 < α ∧ α ≤ 1 ∧ 0 ≤ L₀ ∧ 0 ≤ L₁ ∧
        ∀ z : WithLp 2 (U × V),
          ‖fderiv ℝ (MonotoneEquation.saddleOperator gradU gradV) z‖ ≤
            L₀ + L₁ * ‖MonotoneEquation.saddleOperator gradU gradV z‖ ^ α :=
  isAlphaSymL0L1_iff_norm_fderiv_le hF

/-- Particular case of Theorem 2.1 for `L`-Lipschitz operators (`L₁ = 0`): `‖fderiv ℝ F x‖ ≤ L`. -/
theorem norm_fderiv_le_of_lipschitz {F : E → E} {L : ℝ} [CompleteSpace E] (hL : 0 ≤ L)
    (hF : ContDiff ℝ 1 F) (hlip : ∀ x y : E, ‖F x - F y‖ ≤ L * ‖x - y‖) (x : E) :
    ‖fderiv ℝ F x‖ ≤ L := by
  have h1 : IsAlphaSymL0L1 1 L 0 F := isAlphaSymL0L1_of_lipschitz zero_lt_one le_rfl hL hlip
  have h2 := ((isAlphaSymL0L1_iff_norm_fderiv_le hF).mp h1).2.2.2.2 x
  simpa using h2

section SaddleJacobian

variable {U V : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Saddle gradient operator `(w₁, w₂) ↦ (∇_{w₁} ℒ(w₁, w₂), -∇_{w₂} ℒ(w₁, w₂))` of
`\eqref{eq:jacobian}` for `ℒ : U × V → ℝ` on real Hilbert spaces `U, V`. -/
noncomputable def saddleGradientOp (ℒ : U × V → ℝ) :
    WithLp 2 (U × V) → WithLp 2 (U × V) :=
  MonotoneEquation.saddleOperator
    (fun u v ↦ gradient (fun u' ↦ ℒ (u', v)) u)
    (fun u v ↦ gradient (fun v' ↦ ℒ (u, v')) v)

theorem saddleGradientOp_def (ℒ : U × V → ℝ) (z : WithLp 2 (U × V)) :
    saddleGradientOp ℒ z =
      MonotoneEquation.saddleOperator
        (fun u v ↦ gradient (fun u' ↦ ℒ (u', v)) u)
        (fun u v ↦ gradient (fun v' ↦ ℒ (u, v')) v) z := rfl

@[simp]
theorem saddleGradientOp_fst (ℒ : U × V → ℝ) (z : WithLp 2 (U × V)) :
    (saddleGradientOp ℒ z).fst = gradient (fun u' ↦ ℒ (u', z.snd)) z.fst := by
  simp [saddleGradientOp_def, MonotoneEquation.saddleOperator_fst]

@[simp]
theorem saddleGradientOp_snd (ℒ : U × V → ℝ) (z : WithLp 2 (U × V)) :
    (saddleGradientOp ℒ z).snd = -(gradient (fun v' ↦ ℒ (z.fst, v')) z.snd) := by
  simp [saddleGradientOp_def, MonotoneEquation.saddleOperator_snd]

omit [CompleteSpace V] in
private lemma gradient_partial_fst_eq {ℒ : U × V → ℝ} (hℒ : ContDiff ℝ 2 ℒ) (p : U × V) :
    gradient (fun u' ↦ ℒ (u', p.2)) p.1 =
      (InnerProductSpace.toDual ℝ U).symm
        ((fderiv ℝ ℒ p).comp (ContinuousLinearMap.inl ℝ U V)) := by
  have hL : HasFDerivAt ℒ (fderiv ℝ ℒ p) p :=
    (hℒ.differentiable (by norm_num) p).hasFDerivAt
  have hin : HasFDerivAt (fun u' : U ↦ (u', p.2)) (ContinuousLinearMap.inl ℝ U V) p.1 :=
    (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
  have hcomp : HasFDerivAt (fun u' : U ↦ ℒ (u', p.2))
      ((fderiv ℝ ℒ p).comp (ContinuousLinearMap.inl ℝ U V)) p.1 :=
    hL.comp p.1 hin
  have hgrad : HasGradientAt (fun u' : U ↦ ℒ (u', p.2))
      ((InnerProductSpace.toDual ℝ U).symm
        ((fderiv ℝ ℒ p).comp (ContinuousLinearMap.inl ℝ U V))) p.1 := by
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hcomp
  exact hgrad.gradient

omit [CompleteSpace U] in
private lemma gradient_partial_snd_eq {ℒ : U × V → ℝ} (hℒ : ContDiff ℝ 2 ℒ) (p : U × V) :
    gradient (fun v' ↦ ℒ (p.1, v')) p.2 =
      (InnerProductSpace.toDual ℝ V).symm
        ((fderiv ℝ ℒ p).comp (ContinuousLinearMap.inr ℝ U V)) := by
  have hL : HasFDerivAt ℒ (fderiv ℝ ℒ p) p :=
    (hℒ.differentiable (by norm_num) p).hasFDerivAt
  have hin : HasFDerivAt (fun v' : V ↦ (p.1, v')) (ContinuousLinearMap.inr ℝ U V) p.2 :=
    (hasFDerivAt_const p.1 p.2).prodMk (hasFDerivAt_id p.2)
  have hcomp : HasFDerivAt (fun v' : V ↦ ℒ (p.1, v'))
      ((fderiv ℝ ℒ p).comp (ContinuousLinearMap.inr ℝ U V)) p.2 :=
    hL.comp p.2 hin
  have hgrad : HasGradientAt (fun v' : V ↦ ℒ (p.1, v'))
      ((InnerProductSpace.toDual ℝ V).symm
        ((fderiv ℝ ℒ p).comp (ContinuousLinearMap.inr ℝ U V))) p.2 := by
    rw [hasGradientAt_iff_hasFDerivAt]
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hcomp
  exact hgrad.gradient

private lemma contDiff_partial_grads {ℒ : U × V → ℝ} (hℒ : ContDiff ℝ 2 ℒ) :
    ContDiff ℝ 1 (fun p : U × V ↦ gradient (fun u' ↦ ℒ (u', p.2)) p.1) ∧
      ContDiff ℝ 1 (fun p : U × V ↦ gradient (fun v' ↦ ℒ (p.1, v')) p.2) := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ ℒ) := hℒ.fderiv_right (by norm_num)
  have h1 : ContDiff ℝ 1 (fun p : U × V ↦ gradient (fun u' ↦ ℒ (u', p.2)) p.1) := by
    have heq : (fun p : U × V ↦ gradient (fun u' ↦ ℒ (u', p.2)) p.1) =
        fun p : U × V ↦ (InnerProductSpace.toDual ℝ U).symm
          ((fderiv ℝ ℒ p).comp (ContinuousLinearMap.inl ℝ U V)) := by
      ext p; exact gradient_partial_fst_eq hℒ p
    rw [heq]
    let eU : StrongDual ℝ U →L[ℝ] U :=
      (InnerProductSpace.toDual ℝ U).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let preInl : StrongDual ℝ (U × V) →L[ℝ] StrongDual ℝ U :=
      ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inl ℝ U V)
    exact (eU.comp preInl).contDiff.comp hfd
  have h2 : ContDiff ℝ 1 (fun p : U × V ↦ gradient (fun v' ↦ ℒ (p.1, v')) p.2) := by
    have heq : (fun p : U × V ↦ gradient (fun v' ↦ ℒ (p.1, v')) p.2) =
        fun p : U × V ↦ (InnerProductSpace.toDual ℝ V).symm
          ((fderiv ℝ ℒ p).comp (ContinuousLinearMap.inr ℝ U V)) := by
      ext p; exact gradient_partial_snd_eq hℒ p
    rw [heq]
    let eV : StrongDual ℝ V →L[ℝ] V :=
      (InnerProductSpace.toDual ℝ V).symm.toContinuousLinearEquiv.toContinuousLinearMap
    let preInr : StrongDual ℝ (U × V) →L[ℝ] StrongDual ℝ V :=
      ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inr ℝ U V)
    exact (eV.comp preInr).contDiff.comp hfd
  exact ⟨h1, h2⟩

/-- For a `C²` min-max objective `ℒ : U × V → ℝ`, `saddleGradientOp ℒ` is `C¹`. -/
theorem contDiff_saddleGradientOp {ℒ : U × V → ℝ} (hℒ : ContDiff ℝ 2 ℒ) :
    ContDiff ℝ 1 (saddleGradientOp ℒ) := by
  obtain ⟨hg₁, hg₂⟩ := contDiff_partial_grads hℒ
  let e : WithLp 2 (U × V) ≃L[ℝ] U × V := WithLp.prodContinuousLinearEquiv 2 ℝ U V
  have hdec : saddleGradientOp ℒ =
      e.symm ∘ (fun p : U × V ↦
        (gradient (fun u' ↦ ℒ (u', p.2)) p.1,
          -(gradient (fun v' ↦ ℒ (p.1, v')) p.2))) ∘ e := by
    funext z
    apply WithLp.ofLp_injective 2
    ext <;> simp [e]
  rw [hdec]
  exact e.symm.contDiff.comp ((hg₁.prodMk hg₂.neg).comp e.contDiff)

/-- Explicit 2×2 block Jacobian formula (`\eqref{eq:jacobian}`) for a `C²` objective
`ℒ : U × V → ℝ`: applying `fderiv ℝ (saddleGradientOp ℒ) z` to `(dw₁, dw₂)` equals
`(∇²_{w₁ w₁} ℒ(z) dw₁ + ∇²_{w₂ w₁} ℒ(z) dw₂, -∇²_{w₁ w₂} ℒ(z) dw₁ - ∇²_{w₂ w₂} ℒ(z) dw₂)`. -/
theorem fderiv_saddleGradientOp_apply {ℒ : U × V → ℝ} (hℒ : ContDiff ℝ 2 ℒ)
    (z dz : WithLp 2 (U × V)) :
    (fderiv ℝ (saddleGradientOp ℒ) z dz).fst =
      fderiv ℝ (fun u' ↦ gradient (fun u ↦ ℒ (u, z.snd)) u') z.fst dz.fst +
        fderiv ℝ (fun v' ↦ gradient (fun u ↦ ℒ (u, v')) z.fst) z.snd dz.snd ∧
    (fderiv ℝ (saddleGradientOp ℒ) z dz).snd =
      -(fderiv ℝ (fun u' ↦ gradient (fun v ↦ ℒ (u', v)) z.snd) z.fst dz.fst +
        fderiv ℝ (fun v' ↦ gradient (fun v ↦ ℒ (z.fst, v)) v') z.snd dz.snd) := by
  obtain ⟨hg₁, hg₂⟩ := contDiff_partial_grads hℒ
  let g₁ : U × V → U := fun p ↦ gradient (fun u ↦ ℒ (u, p.2)) p.1
  let g₂ : U × V → V := fun p ↦ gradient (fun v ↦ ℒ (p.1, v)) p.2
  let e : WithLp 2 (U × V) ≃L[ℝ] U × V := WithLp.prodContinuousLinearEquiv 2 ℝ U V
  have hd₁ : DifferentiableAt ℝ g₁ (z.fst, z.snd) :=
    hg₁.differentiable (by norm_num) (z.fst, z.snd)
  have hd₂ : DifferentiableAt ℝ g₂ (z.fst, z.snd) :=
    hg₂.differentiable (by norm_num) (z.fst, z.snd)
  have hpair : HasFDerivAt (fun p : U × V ↦ (g₁ p, -g₂ p))
      ((fderiv ℝ g₁ (z.fst, z.snd)).prod (-fderiv ℝ g₂ (z.fst, z.snd))) (z.fst, z.snd) :=
    hd₁.hasFDerivAt.prodMk hd₂.hasFDerivAt.neg
  have hdec : saddleGradientOp ℒ = e.symm ∘ (fun p : U × V ↦ (g₁ p, -g₂ p)) ∘ e := by
    funext w
    apply WithLp.ofLp_injective 2
    ext <;> simp [e, g₁, g₂]
  have hfull : HasFDerivAt (saddleGradientOp ℒ)
      (e.symm.toContinuousLinearMap.comp
        (((fderiv ℝ g₁ (z.fst, z.snd)).prod (-fderiv ℝ g₂ (z.fst, z.snd))).comp
          e.toContinuousLinearMap)) z := by
    rw [hdec]
    exact e.symm.hasFDerivAt.comp z (hpair.comp z e.hasFDerivAt)
  rw [hfull.fderiv]
  have hinl₁ : fderiv ℝ (fun u' ↦ g₁ (u', z.snd)) z.fst =
      (fderiv ℝ g₁ (z.fst, z.snd)).comp (ContinuousLinearMap.inl ℝ U V) := by
    have hin : HasFDerivAt (fun u' : U ↦ (u', z.snd)) (ContinuousLinearMap.inl ℝ U V) z.fst :=
      (hasFDerivAt_id z.fst).prodMk (hasFDerivAt_const z.snd z.fst)
    exact (hd₁.hasFDerivAt.comp z.fst hin).fderiv
  have hinr₁ : fderiv ℝ (fun v' ↦ g₁ (z.fst, v')) z.snd =
      (fderiv ℝ g₁ (z.fst, z.snd)).comp (ContinuousLinearMap.inr ℝ U V) := by
    have hin : HasFDerivAt (fun v' : V ↦ (z.fst, v')) (ContinuousLinearMap.inr ℝ U V) z.snd :=
      (hasFDerivAt_const z.fst z.snd).prodMk (hasFDerivAt_id z.snd)
    exact (hd₁.hasFDerivAt.comp z.snd hin).fderiv
  have hinl₂ : fderiv ℝ (fun u' ↦ g₂ (u', z.snd)) z.fst =
      (fderiv ℝ g₂ (z.fst, z.snd)).comp (ContinuousLinearMap.inl ℝ U V) := by
    have hin : HasFDerivAt (fun u' : U ↦ (u', z.snd)) (ContinuousLinearMap.inl ℝ U V) z.fst :=
      (hasFDerivAt_id z.fst).prodMk (hasFDerivAt_const z.snd z.fst)
    exact (hd₂.hasFDerivAt.comp z.fst hin).fderiv
  have hinr₂ : fderiv ℝ (fun v' ↦ g₂ (z.fst, v')) z.snd =
      (fderiv ℝ g₂ (z.fst, z.snd)).comp (ContinuousLinearMap.inr ℝ U V) := by
    have hin : HasFDerivAt (fun v' : V ↦ (z.fst, v')) (ContinuousLinearMap.inr ℝ U V) z.snd :=
      (hasFDerivAt_const z.fst z.snd).prodMk (hasFDerivAt_id z.snd)
    exact (hd₂.hasFDerivAt.comp z.snd hin).fderiv
  have hsplit : (dz.fst, dz.snd) =
      ContinuousLinearMap.inl ℝ U V dz.fst + ContinuousLinearMap.inr ℝ U V dz.snd := by
    ext <;> simp
  constructor
  · change fderiv ℝ g₁ (z.fst, z.snd) (dz.fst, dz.snd) = _
    rw [hsplit, map_add, hinl₁, hinr₁]
    rfl
  · change -(fderiv ℝ g₂ (z.fst, z.snd) (dz.fst, dz.snd)) = _
    rw [hsplit, map_add, hinl₂, hinr₂]
    rfl

/-- Specialization of Theorem 2.1 to the `C²` min-max gradient operator `saddleGradientOp ℒ`. -/
theorem isAlphaSymL0L1_saddleGradientOp_iff_norm_fderiv_le {α L₀ L₁ : ℝ} {ℒ : U × V → ℝ}
    (hℒ : ContDiff ℝ 2 ℒ) :
    IsAlphaSymL0L1 α L₀ L₁ (saddleGradientOp ℒ) ↔
      0 < α ∧ α ≤ 1 ∧ 0 ≤ L₀ ∧ 0 ≤ L₁ ∧
        ∀ z : WithLp 2 (U × V),
          ‖fderiv ℝ (saddleGradientOp ℒ) z‖ ≤
            L₀ + L₁ * ‖saddleGradientOp ℒ z‖ ^ α :=
  isAlphaSymL0L1_iff_norm_fderiv_le (contDiff_saddleGradientOp hℒ)

end SaddleJacobian

end EquivFormulation

end Papers.arxiv_2510_22421
