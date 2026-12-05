module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alain Connes, Walter D. van Suijlekom,
   "Quadratic Forms, Real Zeros and Echoes of the Spectral Action", arXiv:2511.23257v1,
   https://arxiv.org/abs/2511.23257, DOI: https://doi.org/10.1007/s00220-025-05493-1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23257.ContinuousKernelApprox
public import Papers.arxiv_2511_23257.FiniteEven
public import Papers.arxiv_2511_23257.QuadraticForm
public import Papers.arxiv_2511_23257.ToeplitzGNS
public import TauCeti.Analysis.Complex.Conformal.Hurwitz

import PaperLib.Analysis.Spectral.RieszPerturbation
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Operator.Compact.Spectrum

/-!
# Real Zeros of Eigenfunction Fourier Transforms for Continuous Even Kernels

Formalizes Section 3 (Theorem 3.1, lines 918–984) of Alain Connes and Walter D. van
Suijlekom, *Quadratic Forms, Real Zeros and Echoes of the Spectral Action* (`arXiv:2511.23257v1`,
`Araki-final-oct25.tex`).

## Main declarations

- `fourierIcc`, `fourierIcc_def`, `fourierIcc_apply`, `fourierIcc_eq_fourierReal`,
  `differentiable_fourierIcc`, `fourierIcc_at_grid`, `fourierIcc_ne_zero_of_ne_zero`,
  `norm_fourierIcc_sub_le`, `tendstoLocallyUniformly_fourierIcc`: entire `[0, L]`-Fourier
  transform on `L²([0, L])`, grid sampling, nonvanishing, and locally uniform continuity.
- `fourierChi0`, `fourierChi0_eq_of_ne_zero`, `fourierChi0_eq_zero_iff`,
  `fourierIcc_convIndicatorLp`, `fourierIcc_sum_indicator`,
  `fourierIcc_sum_indicator_im_eq_zero`: step-function Fourier transform and real-zeros criterion.
- `convKernel_eigenvalue_ne_zero`, `thmtoepcont_pos`, `thmtoepcont`, `thmtoepcont_fSigma`:
  nonvanishing of any simple largest-modulus eigenvalue and **Theorem 3.1**
  (lines 918–984) for both `fourierIcc` and the centered extension `fSigma`.
- `constantKernel_one_thmtoepcont_witness`, `zeroKernel_not_thmtoepcont_witness`:
  positive constant-kernel witness and non-simple zero-kernel sharpness witness.
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology TauCeti.Contour
open scoped ComplexConjugate ENNReal InnerProductSpace Real Matrix

namespace Papers.arxiv_2511_23257

/-! ### Part 1: Entire Interval Fourier Transform on `L²([0, L])` -/

section IntervalFourier

/-- Fourier transform `s ↦ ∫ x in [0, L], ξ(x) exp(-i s x) dx` of `ξ ∈ L²([0, L]; ℂ)`. -/
@[expose]
def fourierIcc (L : ℝ) (ξ : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) (s : ℂ) : ℂ :=
  ∫ x in Set.Icc 0 L, ξ x * Complex.exp (-Complex.I * s * x)

/-- Definitional formula for `fourierIcc`. -/
theorem fourierIcc_def (L : ℝ) (ξ : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) (s : ℂ) :
    fourierIcc L ξ s = ∫ x in Set.Icc 0 L, ξ x * Complex.exp (-Complex.I * s * x) := rfl

/-- Pointwise evaluation of `fourierIcc`. -/
@[simp, grind =]
theorem fourierIcc_apply (L : ℝ) (ξ : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) (s : ℂ) :
    fourierIcc L ξ s = ∫ x in Set.Icc 0 L, ξ x * Complex.exp (-Complex.I * s * x) := rfl

private lemma isFiniteMeasure_Icc (L : ℝ) :
    IsFiniteMeasure ((volume : Measure ℝ).restrict (Set.Icc 0 L)) :=
  ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_Icc.measure_lt_top⟩

private lemma volume_Icc_real {L : ℝ} (hL : 0 ≤ L) :
    ((volume : Measure ℝ).restrict (Set.Icc 0 L)).real Set.univ = L := by
  rw [Measure.real_def, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero,
    ENNReal.toReal_ofReal hL]

private lemma integrable_lp_mul_exp (L : ℝ)
    (ξ : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) (s : ℂ) :
    Integrable (fun x : ℝ ↦ ξ x * Complex.exp (-Complex.I * s * x))
      (volume.restrict (Set.Icc 0 L)) := by
  let μ := (volume : Measure ℝ).restrict (Set.Icc 0 L)
  have : IsFiniteMeasure μ := isFiniteMeasure_Icc L
  exact (((Lp.memLp ξ).integrable one_le_two).bdd_mul
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (-Complex.I * s * x)).aestronglyMeasurable
    ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun x hx ↦ by
      rw [Complex.norm_exp, show (-Complex.I * s * (x : ℂ)).re = s.im * x by
        simp [Complex.mul_re]]
      exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self _) hx.1).trans
        (mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _)))))).congr (.of_forall fun x ↦ by ring)

private lemma fourierIcc_add {L : ℝ}
    (ξ η : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) (s : ℂ) :
    fourierIcc L (ξ + η) s = fourierIcc L ξ s + fourierIcc L η s := by
  rw [fourierIcc_def, fourierIcc_def, fourierIcc_def,
    ← integral_add (integrable_lp_mul_exp L ξ s) (integrable_lp_mul_exp L η s)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add ξ η] with x hx; rw [hx, Pi.add_apply, add_mul]

private lemma fourierIcc_smul (L : ℝ) (c : ℂ)
    (ξ : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) (s : ℂ) :
    fourierIcc L (c • ξ) s = c * fourierIcc L ξ s := by
  rw [fourierIcc_def, fourierIcc_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c ξ] with x hx; rw [hx, Pi.smul_apply, smul_eq_mul, mul_assoc]

/-- `fourierIcc L ξ s` coincides with `fourierReal g s` for any zero-extension `g` of `ξ`
outside `[0, L]`. -/
theorem fourierIcc_eq_fourierReal {L : ℝ} (hL : 0 ≤ L)
    (ξ : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) {g : ℝ → ℂ}
    (hg : g =ᵐ[volume.restrict (Set.Icc 0 L)] (ξ : ℝ → ℂ))
    (hsupp : ∀ x, x ∉ Set.Icc 0 L → g x = 0) (s : ℂ) :
    fourierIcc L ξ s = fourierReal g s := by
  rw [fourierReal_of_support_Icc hL hsupp s, intervalIntegral.integral_of_le hL,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc, fourierIcc_def]
  refine integral_congr_ae ?_; filter_upwards [hg] with x hx; rw [hx]

/-- For `0 ≤ L` and `ξ ∈ L²([0, L]; ℂ)`, `s ↦ fourierIcc L ξ s` is an entire function. -/
theorem differentiable_fourierIcc {L : ℝ} (hL : 0 ≤ L)
    (ξ : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) :
    Differentiable ℂ (fourierIcc L ξ) := by
  let μ := (volume : Measure ℝ).restrict (Set.Icc 0 L)
  have : IsFiniteMeasure μ := isFiniteMeasure_Icc L
  let g : ℝ → ℂ := (Set.Icc 0 L).indicator (ξ : ℝ → ℂ)
  have hg_ae : g =ᵐ[μ] (ξ : ℝ → ℂ) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; exact Set.indicator_of_mem hx _
  have hg_int : IntegrableOn g (Set.Icc 0 L) :=
    ((Lp.memLp ξ).integrable one_le_two).congr hg_ae.symm
  rw [show fourierIcc L ξ = fun s ↦ fourierReal g s from funext fun s ↦
    fourierIcc_eq_fourierReal hL ξ hg_ae (fun x hx ↦ Set.indicator_of_notMem hx _) s]
  exact differentiable_fourierReal_of_integrableOn_Icc hL hg_int
    (fun x hx ↦ Set.indicator_of_notMem hx _)

/-- Grid-point evaluation `fourierIcc L ξ (2π n / L) = √L ⟪U_n, ξ⟫` for `0 < L`. -/
theorem fourierIcc_at_grid {L : ℝ} (hL : 0 < L)
    (ξ : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) (n : ℤ) :
    fourierIcc L ξ (2 * Real.pi * n / L) = Real.sqrt L * ⟪basisULp L n, ξ⟫_ℂ := by
  have hLℂ : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  rw [L2.inner_def, ← integral_const_mul, fourierIcc_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_basisULp L n, ae_restrict_mem measurableSet_Icc] with x hbx hx
  rw [RCLike.inner_apply', hbx, basisU_of_mem n hx, map_mul,
    Complex.conj_ofReal, ← Complex.exp_conj]
  have hpow : (Real.sqrt L : ℂ) * ((L ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, Real.rpow_neg hL.le, ← Real.sqrt_eq_rpow,
      mul_inv_cancel₀ (Real.sqrt_pos.mpr hL).ne', Complex.ofReal_one]
  have hexp : starRingEnd ℂ (2 * Real.pi * Complex.I * n * x / L) =
      -Complex.I * (2 * Real.pi * n / L) * x := by
    rw [show (2 * Real.pi * Complex.I * n * x / L : ℂ) =
        ((2 * Real.pi * n * x / L : ℝ) : ℂ) * Complex.I by push_cast; ring,
      map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; field_simp
  rw [hexp]
  calc (ξ x) * Complex.exp (-Complex.I * (2 * Real.pi * n / L) * x)
      = ((Real.sqrt L : ℂ) * ((L ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) *
          (ξ x * Complex.exp (-Complex.I * (2 * Real.pi * n / L) * x)) := by rw [hpow, one_mul]
    _ = (Real.sqrt L : ℂ) * (((L ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * (2 * Real.pi * n / L) * x) * ξ x) := by ring

/-- If `0 < L` and `ξ ≠ 0` in `L²([0, L]; ℂ)`, then `fourierIcc L ξ` is not identically zero. -/
theorem fourierIcc_ne_zero_of_ne_zero {L : ℝ} (hL : 0 < L)
    {ξ : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))} (hξ : ξ ≠ 0) :
    ∃ s : ℂ, fourierIcc L ξ s ≠ 0 := by
  by_contra h; push Not at h
  have horth : ξ ∈ (Submodule.span ℂ (Set.range (basisULp L)))ᗮ := by
    rw [Submodule.mem_orthogonal]; intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨n, rfl⟩
      have hgrid := fourierIcc_at_grid hL ξ n; rw [h _] at hgrid
      exact (mul_eq_zero.mp hgrid.symm).resolve_left
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hL).ne')
    | zero => exact inner_zero_left _
    | add u v _ _ hu hv => rw [inner_add_left, hu, hv, add_zero]
    | smul c u _ hu => rw [inner_smul_left, hu, mul_zero]
  rw [Submodule.topologicalClosure_eq_top_iff.mp (span_basisULp_closure_eq_top hL),
    Submodule.mem_bot] at horth
  exact hξ horth

/-- Cauchy–Schwarz pointwise bound
`‖fourierIcc L ξ s - fourierIcc L η s‖ ≤ ‖ξ - η‖ * √(∫_0^L exp(2 Im(s) x) dx)`. -/
theorem norm_fourierIcc_sub_le {L : ℝ}
    (ξ η : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))) (s : ℂ) :
    ‖fourierIcc L ξ s - fourierIcc L η s‖ ≤
      ‖ξ - η‖ * Real.sqrt (∫ x in Set.Icc 0 L, Real.exp (2 * s.im * x)) := by
  let μ := (volume : Measure ℝ).restrict (Set.Icc 0 L)
  have : IsFiniteMeasure μ := isFiniteMeasure_Icc L
  let φ : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * star s * x)
  have hφ_mem : MemLp φ 2 μ := by
    refine MemLp.of_bound (by fun_prop : Continuous φ).aestronglyMeasurable
      (Real.exp (|s.im| * L)) ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall fun x hx ↦ ?_))
    simp only [φ, Complex.norm_exp, Complex.star_def,
      show (Complex.I * conj s * (x : ℂ)).re = s.im * x by simp [Complex.mul_re]]
    exact Real.exp_le_exp.mpr ((mul_le_mul_of_nonneg_right (le_abs_self _) hx.1).trans
      (mul_le_mul_of_nonneg_left hx.2 (abs_nonneg _)))
  let w : Lp ℂ 2 μ := hφ_mem.toLp φ
  have hw_inner : ⟪w, ξ - η⟫_ℂ = fourierIcc L ξ s - fourierIcc L η s := by
    rw [L2.inner_def, fourierIcc_def, fourierIcc_def,
      ← integral_sub (integrable_lp_mul_exp L ξ s) (integrable_lp_mul_exp L η s)]
    refine integral_congr_ae ?_
    filter_upwards [hφ_mem.coeFn_toLp, Lp.coeFn_sub ξ η] with x hwx hsub
    have hconj : starRingEnd ℂ (φ x) = Complex.exp (-Complex.I * s * x) := by
      simp only [φ, Complex.star_def, ← Complex.exp_conj]; congr 1
      simp only [map_mul, Complex.conj_I, starRingEnd_self_apply, Complex.conj_ofReal]
    rw [RCLike.inner_apply', hwx, hsub, Pi.sub_apply, hconj]; ring
  have hw_norm : ‖w‖ = Real.sqrt (∫ x in Set.Icc 0 L, Real.exp (2 * s.im * x)) := by
    have hsq : ‖w‖ ^ 2 = ∫ x in Set.Icc 0 L, Real.exp (2 * s.im * x) := by
      have hae_in : (fun x : ℝ ↦ ⟪w x, w x⟫_ℂ) =ᵐ[μ]
          fun x ↦ ((Real.exp (2 * s.im * x) : ℝ) : ℂ) := by
        filter_upwards [hφ_mem.coeFn_toLp] with x hwx
        rw [hwx, inner_self_eq_norm_sq_to_K]
        simp only [φ, Complex.norm_exp, Complex.star_def,
          show (Complex.I * conj s * (x : ℂ)).re = s.im * x by simp [Complex.mul_re]]
        norm_cast; rw [← Real.exp_nat_mul]
        exact congrArg (fun t : ℝ ↦ ((Real.exp t : ℝ) : ℂ)) (by push_cast; ring)
      have hint_w : Integrable (fun x : ℝ ↦ ⟪w x, w x⟫_ℂ) μ :=
        ((by fun_prop : Continuous fun x : ℝ ↦
          ((Real.exp (2 * s.im * x) : ℝ) : ℂ)).integrableOn_Icc).congr_fun_ae hae_in.symm
      rw [norm_sq_eq_re_inner (𝕜 := ℂ) w, L2.inner_def, ← integral_re hint_w]
      exact integral_congr_ae (hae_in.mono fun x hx ↦
        (congrArg Complex.re hx).trans (Complex.ofReal_re _))
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  calc ‖fourierIcc L ξ s - fourierIcc L η s‖ = ‖⟪w, ξ - η⟫_ℂ‖ := by rw [hw_inner]
    _ ≤ ‖w‖ * ‖ξ - η‖ := norm_inner_le_norm w (ξ - η)
    _ = ‖ξ - η‖ * Real.sqrt (∫ x in Set.Icc 0 L, Real.exp (2 * s.im * x)) := by
        rw [hw_norm, mul_comm]

/-- `L²([0, L])` norm convergence `ξ_n → ξ_0` implies locally uniform convergence of the entire
Fourier transforms `fourierIcc L (ξ_n) → fourierIcc L ξ_0` on `ℂ`. -/
theorem tendstoLocallyUniformly_fourierIcc {L : ℝ} (hL : 0 ≤ L)
    {ξ : ℕ → Lp ℂ 2 (volume.restrict (Set.Icc 0 L))}
    {ξ₀ : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))}
    (hξ : Tendsto ξ atTop (𝓝 ξ₀)) :
    TendstoLocallyUniformly (fun n ↦ fourierIcc L (ξ n)) (fourierIcc L ξ₀) atTop := by
  let μ := (volume : Measure ℝ).restrict (Set.Icc 0 L)
  have : IsFiniteMeasure μ := isFiniteMeasure_Icc L
  rw [tendstoLocallyUniformly_iff_forall_isCompact]; intro K hK
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn Complex.continuous_im.continuousOn
  set C : ℝ := Real.sqrt (L * Real.exp (2 * max M 0 * L)) + 1
  have hCpos : 0 < C := by positivity
  filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hξ).eventually
    (Iio_mem_nhds (div_pos hε hCpos))] with n hn s hsK
  rw [norm_sub_rev] at hn; rw [dist_eq_norm]
  have him_le : |s.im| ≤ max M 0 := (hM s hsK).trans (le_max_left M 0)
  have hint_le : ∫ x in Set.Icc 0 L, Real.exp (2 * s.im * x) ≤ L * Real.exp (2 * max M 0 * L) := by
    have hpt : ∀ᵐ x ∂μ, Real.exp (2 * s.im * x) ≤ Real.exp (2 * max M 0 * L) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
      refine Real.exp_le_exp.mpr ?_
      have hx0 : 0 ≤ x := hx.1; have hM0 : 0 ≤ max M 0 := le_max_right M 0
      calc 2 * s.im * x ≤ 2 * |s.im| * x := by gcongr; exact le_abs_self _
        _ ≤ 2 * max M 0 * L := by nlinarith [hx.2]
    calc ∫ x in Set.Icc 0 L, Real.exp (2 * s.im * x)
        ≤ ∫ _ in Set.Icc 0 L, Real.exp (2 * max M 0 * L) :=
          integral_mono_ae ((by fun_prop : Continuous fun x : ℝ ↦
            Real.exp (2 * s.im * x)).integrableOn_Icc) (integrable_const _) hpt
      _ = L * Real.exp (2 * max M 0 * L) := by rw [integral_const, smul_eq_mul, volume_Icc_real hL]
  calc ‖fourierIcc L ξ₀ s - fourierIcc L (ξ n) s‖
      ≤ ‖ξ₀ - ξ n‖ * Real.sqrt (∫ x in Set.Icc 0 L, Real.exp (2 * s.im * x)) :=
        norm_fourierIcc_sub_le ξ₀ (ξ n) s
    _ ≤ ‖ξ₀ - ξ n‖ * C := mul_le_mul_of_nonneg_left
        (lt_of_le_of_lt (Real.sqrt_le_sqrt hint_le) (lt_add_one _)).le (norm_nonneg _)
    _ < (ε / C) * C := mul_lt_mul_of_pos_right hn hCpos
    _ = ε := div_mul_cancel₀ ε hCpos.ne'

end IntervalFourier

/-! ### Part 2: Step-Function Fourier Transform and Real Zeros -/

section StepFourier

/-- Fourier transform `s ↦ ∫_0^α exp(-i s x) dx` of the base step indicator `χ_0` on `[0, α)`. -/
@[expose]
def fourierChi0 (α : ℝ) (s : ℂ) : ℂ :=
  ∫ x in (0 : ℝ)..α, Complex.exp (-Complex.I * s * x)

/-- Definitional formula for `fourierChi0`. -/
theorem fourierChi0_def (α : ℝ) (s : ℂ) :
    fourierChi0 α s = ∫ x in (0 : ℝ)..α, Complex.exp (-Complex.I * s * x) := rfl

/-- Closed form of `fourierChi0 α s` for `s ≠ 0`: `i (exp(-i α s) - 1) / s` (line 968). -/
theorem fourierChi0_eq_of_ne_zero (α : ℝ) {s : ℂ} (hs : s ≠ 0) :
    fourierChi0 α s = Complex.I * (Complex.exp (-Complex.I * α * s) - 1) / s := by
  let a : ℂ := -Complex.I * s
  have ha : a ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hs
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) α,
      HasDerivAt (fun t : ℝ ↦ Complex.exp (a * t) / a) (Complex.exp (-Complex.I * s * x)) x :=
    fun x _ ↦ (((hasDerivAt_id x).ofReal_comp.const_mul a).cexp.div_const a).congr_deriv (by
      simp only [id_eq, Complex.ofReal_one, mul_one, mul_div_cancel_right₀ _ ha]; congr 1)
  rw [fourierChi0_def, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) 0 α)]
  simp only [a, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [show -Complex.I * s * (α : ℂ) = -Complex.I * α * s by ring]
  field_simp [ha, hs, Complex.I_ne_zero]; rw [Complex.I_sq]; ring

/-- Characterization of the zeros of `fourierChi0 α` for `0 < α` (line 974):
`fourierChi0 α s = 0 ↔ ∃ n : ℤ, n ≠ 0 ∧ α * s = 2 * π * n`. -/
theorem fourierChi0_eq_zero_iff {α : ℝ} (hα : 0 < α) (s : ℂ) :
    fourierChi0 α s = 0 ↔ ∃ n : ℤ, n ≠ 0 ∧ (α : ℂ) * s = 2 * Real.pi * n := by
  have hαℂ : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
  by_cases hs : s = 0
  · subst hs
    simp only [fourierChi0_def, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, sub_zero, Complex.real_smul, mul_one, hαℂ, false_iff,
      not_exists, not_and]
    intro n hn heq
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 :=
      mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
    exact hn (Int.cast_injective (mul_left_cancel₀ h2pi (by simpa using heq.symm)))
  · rw [fourierChi0_eq_of_ne_zero α hs]
    constructor
    · intro h0
      have hnum : Complex.exp (-Complex.I * α * s) - 1 = 0 :=
        (mul_eq_zero.mp ((div_eq_zero_iff.mp h0).resolve_right hs)).resolve_left Complex.I_ne_zero
      obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp hnum)
      refine ⟨-k, fun hnk ↦ ?_, ?_⟩
      · rw [neg_eq_zero.mp hnk, Int.cast_zero, zero_mul] at hk
        exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hαℂ) hs hk
      · have hI := congrArg (fun z : ℂ ↦ Complex.I * z) hk
        calc (α : ℂ) * s = (-(Complex.I ^ 2)) * (α * s) := by rw [Complex.I_sq]; ring
          _ = Complex.I * (-Complex.I * α * s) := by ring
          _ = Complex.I * ((k : ℂ) * (2 * Real.pi * Complex.I)) := hI
          _ = 2 * Real.pi * (k : ℂ) * Complex.I ^ 2 := by ring
          _ = 2 * Real.pi * ((-k : ℤ) : ℂ) := by rw [Complex.I_sq]; push_cast; ring
    · rintro ⟨n, _, hn⟩
      have hexp : Complex.exp (-Complex.I * α * s) = 1 := by
        rw [show -Complex.I * α * s = (-n : ℤ) * (2 * Real.pi * Complex.I) by
          push_cast; rw [show -Complex.I * α * s = -Complex.I * ((α : ℂ) * s) by ring, hn]; ring]
        exact Complex.exp_int_mul_two_pi_mul_I (-n)
      rw [hexp, sub_self, mul_zero, zero_div]

/-- Shift formula `fourierIcc L (convIndicatorLp L N j) s = exp(-i s j α) * fourierChi0 α s`
with `α = L / (N + 1)` (line 970). -/
theorem fourierIcc_convIndicatorLp {L : ℝ} (hL : 0 < L) (N : ℕ) (j : Fin (N + 1)) (s : ℂ) :
    fourierIcc L (convIndicatorLp L N j) s =
      Complex.exp (-Complex.I * s * (j * (L / (N + 1)))) *
        fourierChi0 (L / (N + 1)) s := by
  set α : ℝ := L / (N + 1 : ℝ)
  have hα : 0 < α := by positivity
  rw [fourierIcc_def]
  have hcongr : ∫ x in Set.Icc 0 L,
      (convIndicatorLp L N j) x * Complex.exp (-Complex.I * s * x) =
      ∫ x in Set.Icc 0 L,
        (convSubinterval L N j).indicator (fun t : ℝ ↦ Complex.exp (-Complex.I * s * t)) x := by
    refine integral_congr_ae ?_; filter_upwards [coeFn_convIndicatorLp L N j] with x hx
    rw [hx]; by_cases hxm : x ∈ convSubinterval L N j <;> simp [hxm]
  rw [hcongr, MeasureTheory.integral_indicator (measurableSet_convSubinterval L N j),
    Measure.restrict_restrict_of_subset (convSubinterval_subset_Icc hL.le N j),
    convSubinterval_def, MeasureTheory.integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _; nlinarith)]
  have hshift := intervalIntegral.integral_comp_add_left
    (fun u : ℝ ↦ Complex.exp (-Complex.I * s * u)) ((j : ℝ) * α) (a := 0) (b := α)
  rw [add_zero, show (j : ℝ) * α + α = ((j : ℝ) + 1) * α by ring] at hshift
  dsimp only [α] at hshift
  rw [← hshift, fourierChi0_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [← Complex.exp_add]; congr 1; push_cast; ring

/-- Factorization `fourierIcc L (∑ j, a_j χ_j) s = P_a(exp(-i s α)) * fourierChi0 α s`
(line 972). -/
theorem fourierIcc_sum_indicator {L : ℝ} (hL : 0 < L) (N : ℕ) (a : Fin (N + 1) → ℂ) (s : ℂ) :
    fourierIcc L (∑ j : Fin (N + 1), a j • convIndicatorLp L N j) s =
      (toeplitzKernelPoly a).eval (Complex.exp (-Complex.I * s * (L / (N + 1)))) *
        fourierChi0 (L / (N + 1)) s := by
  let μ := (volume : Measure ℝ).restrict (Set.Icc 0 L)
  have : IsFiniteMeasure μ := isFiniteMeasure_Icc L
  have hfin_sum : ∀ S : Finset (Fin (N + 1)),
      (⇑(∑ j ∈ S, a j • convIndicatorLp L N j) : ℝ → ℂ) =ᵐ[μ]
        fun x ↦ ∑ j ∈ S, a j * (convIndicatorLp L N j x) := by
    intro S; induction S using Finset.induction_on with
    | empty => exact (Lp.coeFn_zero ℂ 2 μ).trans (.of_forall fun _ ↦ rfl)
    | @insert k S hk ih =>
      rw [Finset.sum_insert hk]
      filter_upwards [Lp.coeFn_add (a k • convIndicatorLp L N k)
        (∑ j ∈ S, a j • convIndicatorLp L N j), Lp.coeFn_smul (a k) (convIndicatorLp L N k),
        ih] with x hadd hsmul hih
      rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hih, Finset.sum_insert hk]
  rw [fourierIcc_def]
  have hcongr : ∫ x in Set.Icc 0 L,
      (∑ j : Fin (N + 1), a j • convIndicatorLp L N j) x * Complex.exp (-Complex.I * s * x) =
      ∫ x in Set.Icc 0 L, ∑ j : Fin (N + 1),
        a j * (convIndicatorLp L N j x * Complex.exp (-Complex.I * s * x)) := by
    refine integral_congr_ae ?_; filter_upwards [hfin_sum Finset.univ] with x hx
    rw [hx, Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hcongr, integral_finsetSum _ fun j _ ↦
      ((integrable_lp_mul_exp L (convIndicatorLp L N j) s).const_mul (a j)),
    eval_toeplitzKernelPoly, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_const_mul, ← fourierIcc_def, fourierIcc_convIndicatorLp hL N j s,
    ← Complex.exp_nat_mul]
  rw [show ((j : ℕ) : ℂ) * (-Complex.I * s * (L / (N + 1))) =
    -Complex.I * s * (j * (L / (N + 1))) by ring]; ring

/-- If `lam_N • 1 - (L / (N + 1)) • convToeplitzMatrix L h N` is positive semidefinite of rank `N`
with nonzero real kernel vector `a`, then every complex zero of
`fourierIcc L (∑ j, (a j : ℂ) • convIndicatorLp L N j)` is real. -/
theorem fourierIcc_sum_indicator_im_eq_zero {L : ℝ} (hL : 0 < L) (h : ℝ → ℝ) (N : ℕ)
    {lam_N : ℝ} {a : Fin (N + 1) → ℝ}
    (hpsd : (lam_N • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) -
      (L / (N + 1)) • convToeplitzMatrix L h N).PosSemidef)
    (hrank : (lam_N • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) -
      (L / (N + 1)) • convToeplitzMatrix L h N).rank = N)
    (ha : (lam_N • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) -
      (L / (N + 1)) • convToeplitzMatrix L h N) *ᵥ a = 0)
    (ha_ne : a ≠ 0) (s : ℂ)
    (hs : fourierIcc L (∑ j : Fin (N + 1), (a j : ℂ) • convIndicatorLp L N j) s = 0) :
    s.im = 0 := by
  set α : ℝ := L / (N + 1 : ℝ)
  have hα : 0 < α := by positivity
  rw [fourierIcc_sum_indicator hL N (fun j ↦ (a j : ℂ)) s, mul_eq_zero] at hs
  rcases hs with hpoly | hchi
  · let φ : ℤ → ℝ := fun k ↦ (if k = 0 then lam_N else 0) - α * h ((k : ℝ) * α)
    have hM_eq : lam_N • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) -
        α • convToeplitzMatrix L h N = TauCeti.toeplitzMatrix (N + 1) φ := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        convToeplitzMatrix_apply, TauCeti.toeplitzMatrix_apply, φ, α]
      have hij : i = j ↔ (i : ℤ) - (j : ℤ) = 0 :=
        ⟨fun h ↦ by simp [h], fun h ↦ Fin.ext (by omega)⟩
      by_cases h : i = j
      · simp [h]
      · simp [h, mt hij.mpr h]
    have hunit := (norm_eq_one_of_isRoot_realToeplitzKernelPoly
      (hM_eq ▸ hpsd) (hM_eq ▸ hrank) (hM_eq ▸ ha) ha_ne hpoly).1
    have hre_exp : (-Complex.I * s * ((L : ℂ) / ((N : ℕ) + 1))).re = s.im * α := by
      rw [show ((L : ℂ) / ((N : ℕ) + 1)) = (α : ℂ) by simp [α]]
      simp [Complex.mul_re]
    rw [Complex.norm_exp, hre_exp, Real.exp_eq_one_iff] at hunit
    exact (mul_eq_zero.mp hunit).resolve_right hα.ne'
  · obtain ⟨n, _, hn⟩ := (fourierChi0_eq_zero_iff hα s).mp hchi
    have hαℂ : (α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hα.ne'
    have hs_eq : s = ((2 * Real.pi * n / α : ℝ) : ℂ) := by push_cast; rw [← hn]; field_simp
    rw [hs_eq, Complex.ofReal_im]

end StepFourier

/-! ### Part 3: Dunford–Riesz Perturbation and Theorem 3.1 -/

section TheoremToepCont

private lemma mem_spectrum_of_eigenvector {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (T : H →L[ℂ] H) {z : ℂ} {ξ : H} (hξ : ξ ≠ 0) (heig : T ξ = z • ξ) :
    z ∈ spectrum ℂ T := by
  rw [spectrum.mem_iff]; rintro ⟨u, hu⟩
  have h0 : (algebraMap ℂ (H →L[ℂ] H) z - T) ξ = 0 := by
    change z • ξ - T ξ = 0; rw [heig, sub_self]
  have h1 := congrArg (fun f : H →L[ℂ] H ↦ (↑u⁻¹ : H →L[ℂ] H) (f ξ)) hu
  have h2 : (↑u⁻¹ : H →L[ℂ] H) ((↑u : H →L[ℂ] H) ξ) = ξ := by
    change ((↑u⁻¹ * ↑u : H →L[ℂ] H) ξ) = ξ; simp
  rw [h2, h0, map_zero] at h1; exact hξ h1

private lemma exists_eigenvector_of_finrank_eq_one {H : Type*} [AddCommGroup H]
    [Module ℂ H] (T : H →ₗ[ℂ] H) {z : ℂ}
    (hfin : Module.finrank ℂ (Module.End.eigenspace T z) = 1) :
    ∃ ξ : H, ξ ≠ 0 ∧ T ξ = z • ξ := by
  have hnt : Nontrivial (Module.End.eigenspace T z) :=
    Module.nontrivial_of_finrank_eq_succ hfin
  obtain ⟨⟨ξ, hξ_mem⟩, hne⟩ := exists_ne (0 : Module.End.eigenspace T z)
  exact ⟨ξ, fun h0 ↦ hne (Subtype.ext h0), Module.End.mem_eigenspace_iff.mp hξ_mem⟩

private lemma isSelfAdjoint_algebraMap_real {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (r : ℝ) :
    IsSelfAdjoint (algebraMap ℂ (H →L[ℂ] H) (r : ℂ)) :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun a b ↦ by
    change ⟪(algebraMap ℂ (H →L[ℂ] H) (r : ℂ)) a, b⟫_ℂ =
      ⟪a, (algebraMap ℂ (H →L[ℂ] H) (r : ℂ)) b⟫_ℂ
    simp only [Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
      inner_smul_left, inner_smul_right, Complex.conj_ofReal]

/-- Any simple eigenvalue `lam : ℝ` of largest modulus of `convKernelCLM L h hh` (`0 < L`) is
nonzero (since `K = 0` would have infinite-dimensional kernel). -/
theorem convKernel_eigenvalue_ne_zero {L : ℝ} (hL : 0 < L) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc (-L) L)) (heven : ∀ x ∈ Set.Icc (-L) L, h (-x) = h x)
    {lam : ℝ}
    (hmax : ∀ μ ∈ spectrum ℂ (convKernelCLM L h hh), ‖μ‖ ≤ ‖(lam : ℂ)‖)
    (hsimple :
      Module.finrank ℂ (Module.End.eigenspace (convKernelCLM L h hh).toLinearMap (lam : ℂ)) = 1) :
    lam ≠ 0 := by
  intro hlam0; subst hlam0
  set K := convKernelCLM L h hh
  have hK_sa : IsSelfAdjoint K := isSelfAdjoint_convKernelCLM hh heven
  obtain ⟨ξ, hξ_ne, hξ_eig⟩ := exists_eigenvector_of_finrank_eq_one K.toLinearMap hsimple
  have h0_mem : (0 : ℂ) ∈ spectrum ℂ K := mem_spectrum_of_eigenvector K hξ_ne hξ_eig
  obtain ⟨μ₀, hμ₀_mem, hμ₀_rad⟩ :=
    spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty ⟨(0 : ℂ), h0_mem⟩
  have hK0 : K = 0 := by
    have hrad : spectralRadius ℂ K = ‖K‖₊ := ContinuousLinearMap.spectralRadius_eq_nnNorm K hK_sa
    have hnorm_eq : ‖K‖ = ‖μ₀‖ :=
      congrArg NNReal.toReal (ENNReal.coe_inj.mp (hrad.symm.trans hμ₀_rad.symm))
    exact norm_eq_zero.mp (hnorm_eq.trans (le_antisymm (by simpa using hmax μ₀ hμ₀_mem)
      (norm_nonneg _)))
  have heig_top : Module.End.eigenspace K.toLinearMap (0 : ℂ) = ⊤ := by ext x; simp [hK0]
  rw [Complex.ofReal_zero, heig_top] at hsimple
  let v : Fin 2 → Lp ℂ 2 (volume.restrict (Set.Icc 0 L)) := ![basisULp L 0, basisULp L 1]
  have hv_orth : Orthonormal ℂ v := by
    have horth := orthonormal_iff_ite.mp (orthonormal_basisULp hL)
    rw [orthonormal_iff_ite]; intro i j
    fin_cases i <;> fin_cases j
    · exact horth 0 0
    · exact horth 0 1
    · exact horth 1 0
    · exact horth 1 1
  let v' : Fin 2 → (⊤ : Submodule ℂ (Lp ℂ 2 (volume.restrict (Set.Icc 0 L)))) :=
    fun i ↦ ⟨v i, trivial⟩
  have hv'_orth : Orthonormal ℂ v' := by
    rw [orthonormal_iff_ite]; intro i j; exact (orthonormal_iff_ite.mp hv_orth) i j
  have hfd : FiniteDimensional ℂ (⊤ : Submodule ℂ (Lp ℂ 2 (volume.restrict (Set.Icc 0 L)))) :=
    Module.finite_of_finrank_eq_succ hsimple
  have h2 : 2 ≤ Module.finrank ℂ (⊤ : Submodule ℂ (Lp ℂ 2 (volume.restrict (Set.Icc 0 L)))) := by
    simpa using hv'_orth.linearIndependent.fintype_card_le_finrank
  omega

private lemma im_eq_zero_of_isSelfAdjoint_mem_spectrum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H} (hT : IsSelfAdjoint T)
    {z : ℂ} (hz : z ∈ spectrum ℂ T) : z.im = 0 := by
  by_contra hz_im
  have hlb (w : ℂ) (hw : w.im ≠ 0) (x : H) :
      |w.im| * ‖x‖ ≤ ‖(algebraMap ℂ (H →L[ℂ] H) w - T) x‖ := by
    by_cases hx : x = 0
    · simp [hx]
    · have hTx_im : (⟪x, T x⟫_ℂ).im = 0 := Complex.conj_eq_iff_im.mp (by
        have hsym : ⟪T x, x⟫_ℂ = ⟪x, T x⟫_ℂ :=
          ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT x x
        rw [inner_conj_symm, hsym])
      have him : (⟪x, (algebraMap ℂ (H →L[ℂ] H) w - T) x⟫_ℂ).im = w.im * ‖x‖ ^ 2 := by
        rw [sub_apply, Algebra.algebraMap_eq_smul_one, smul_apply,
          one_apply_eq_self, inner_sub_right, inner_smul_right,
          inner_self_eq_norm_sq_to_K, Complex.sub_im, Complex.mul_im]
        simp [hTx_im, sq, Complex.mul_re, Complex.mul_im]
      have hle : |w.im| * ‖x‖ ^ 2 ≤ ‖x‖ * ‖(algebraMap ℂ (H →L[ℂ] H) w - T) x‖ := by
        calc |w.im| * ‖x‖ ^ 2 = |(⟪x, (algebraMap ℂ (H →L[ℂ] H) w - T) x⟫_ℂ).im| := by
              rw [him, abs_mul, abs_of_nonneg (sq_nonneg ‖x‖)]
          _ ≤ ‖⟪x, (algebraMap ℂ (H →L[ℂ] H) w - T) x⟫_ℂ‖ := Complex.abs_im_le_norm _
          _ ≤ ‖x‖ * ‖(algebraMap ℂ (H →L[ℂ] H) w - T) x‖ := norm_inner_le_norm _ _
      nlinarith [norm_pos_iff.mpr hx]
  let A : H →L[ℂ] H := algebraMap ℂ (H →L[ℂ] H) z - T
  have hinj : Function.Injective A := by
    rw [injective_iff_map_eq_zero]; intro x hx
    have h1 := hlb z hz_im x; rw [hx, norm_zero] at h1
    have hpos : 0 < |z.im| := abs_pos.mpr hz_im; exact norm_le_zero_iff.mp (by nlinarith)
  have hclosed : IsClosed (LinearMap.range A.toLinearMap : Set H) := by
    rw [← isSeqClosed_iff_isClosed]; intro u y hu hy
    choose x hxn using hu; have hpos : 0 < |z.im| := abs_pos.mpr hz_im
    have hxn' (n : ℕ) : A (x n) = u n := hxn n
    have hcauchy : CauchySeq x := by
      rw [Metric.cauchySeq_iff]; intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hy.cauchySeq (|z.im| * ε) (mul_pos hpos hε)
      refine ⟨N, fun m hm n hn ↦ ?_⟩
      have h1 := hlb z hz_im (x m - x n)
      change |z.im| * ‖x m - x n‖ ≤ ‖A (x m - x n)‖ at h1
      rw [map_sub, hxn' m, hxn' n, ← dist_eq_norm, ← dist_eq_norm] at h1
      have h2 := hN m hm n hn; nlinarith
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hAx : Tendsto (fun n ↦ A (x n)) atTop (𝓝 (A x₀)) := (A.continuous.tendsto x₀).comp hx₀
    exact ⟨x₀, tendsto_nhds_unique (hAx.congr hxn') hy⟩
  have horth_bot : (LinearMap.range A.toLinearMap)ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro w hw; rw [Submodule.mem_orthogonal] at hw
    let v : H := (star z) • w - T w
    have hvw0 : v = 0 := inner_self_eq_zero.mp (by
      have hAw := hw (A v) ⟨v, rfl⟩
      have hsym : ⟪T v, w⟫_ℂ = ⟪v, T w⟫_ℂ :=
        ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hT v w
      have hadj : ⟪A v, w⟫_ℂ = ⟪v, v⟫_ℂ := by
        change ⟪z • v - T v, w⟫_ℂ = ⟪v, (star z) • w - T w⟫_ℂ
        rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, hsym,
          Complex.star_def]
      rwa [hadj] at hAw)
    have h1 := hlb (star z) (by simp [hz_im]) w
    have hAv : (algebraMap ℂ (H →L[ℂ] H) (star z) - T) w = v := rfl
    rw [hAv, hvw0, norm_zero] at h1
    simp only [Complex.star_def, Complex.conj_im, abs_neg] at h1
    exact norm_le_zero_iff.mp (by nlinarith [abs_pos.mpr hz_im])
  have hsurj : Function.Surjective A := by
    change Function.Surjective A.toLinearMap
    rw [← LinearMap.range_eq_top]
    have htop : (LinearMap.range A.toLinearMap).topologicalClosure = ⊤ :=
      Submodule.topologicalClosure_eq_top_iff.mpr horth_bot
    exact le_antisymm le_top fun x _ ↦ by
      have hx : x ∈ (LinearMap.range A.toLinearMap).topologicalClosure := htop ▸ trivial
      rwa [← SetLike.mem_coe, Submodule.topologicalClosure_coe, hclosed.closure_eq] at hx
  exact hz (ContinuousLinearMap.isUnit_iff_bijective.mpr ⟨hinj, hsurj⟩)

private lemma exists_spectral_gap_pos {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (K : H →L[ℂ] H)
    (hK_sa : IsSelfAdjoint K) (hK_comp : IsCompactOperator K)
    {lam : ℝ} (hlam : 0 < lam) (hmax : ∀ μ ∈ spectrum ℂ K, ‖μ‖ ≤ ‖(lam : ℂ)‖) :
    ∃ δ > 0, δ ≤ lam / 2 ∧ ∀ μ ∈ spectrum ℂ K, μ ≠ (lam : ℂ) → μ.re ≤ lam - δ := by
  let S : Set ℂ := {μ ∈ spectrum ℂ K | lam / 2 ≤ ‖μ‖} \ {(lam : ℂ)}
  have hS_fin : S.Finite := (hK_comp.finite_spectrum_norm_ge (half_pos hlam)).sdiff
  have hS_lt : ∀ μ ∈ S, μ.re < lam := by
    intro μ hμ; have him0 : μ.im = 0 := im_eq_zero_of_isSelfAdjoint_mem_spectrum hK_sa hμ.1.1
    have hre_le : μ.re ≤ lam := by
      calc μ.re ≤ |μ.re| := le_abs_self _
        _ = ‖μ‖ := by rw [← Complex.re_add_im μ, him0]; simp
        _ ≤ ‖(lam : ℂ)‖ := hmax μ hμ.1.1
        _ = lam := by simp [Real.norm_of_nonneg hlam.le]
    exact lt_of_le_of_ne hre_le fun heq ↦ hμ.2 (Complex.ext heq him0)
  by_cases hS_ne : S.Nonempty
  · let F := hS_fin.toFinset
    have hF_ne : F.Nonempty := hS_fin.toFinset_nonempty.mpr hS_ne
    let m := (F.image fun μ : ℂ ↦ lam - μ.re).min' (hF_ne.image _)
    have hm_pos : 0 < m := by
      rw [Finset.lt_min'_iff]; intro y hy
      rcases Finset.mem_image.mp hy with ⟨μ, hμ, rfl⟩
      linarith [hS_lt μ (hS_fin.mem_toFinset.mp hμ)]
    refine ⟨min (lam / 2) m, lt_min (half_pos hlam) hm_pos, min_le_left _ _, fun μ hμ hne ↦ ?_⟩
    by_cases hhalf : lam / 2 ≤ ‖μ‖
    · have hm_le : m ≤ lam - μ.re :=
        Finset.min'_le _ _
          (Finset.mem_image.mpr ⟨μ, hS_fin.mem_toFinset.mpr ⟨⟨hμ, hhalf⟩, hne⟩, rfl⟩)
      linarith [min_le_right (lam / 2) m]
    · push Not at hhalf; linarith [(Complex.re_le_norm μ).trans hhalf.le, min_le_left (lam / 2) m]
  · rw [Set.not_nonempty_iff_eq_empty] at hS_ne
    refine ⟨lam / 2, half_pos hlam, le_refl _, fun μ hμ hne ↦ ?_⟩
    have hlt : ‖μ‖ < lam / 2 := by
      by_contra hge; push Not at hge
      have : μ ∈ S := ⟨⟨hμ, hge⟩, hne⟩; rw [hS_ne] at this; exact this
    linarith [(Complex.re_le_norm μ).trans hlt.le]

private lemma finrank_range_eq_of_norm_sub_lt_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] {P Q : E →L[ℂ] E} (hP_idem : P * P = P) (hQ_idem : Q * Q = Q)
    (hPQ : ‖P - Q‖ < 1) (hfin : Module.finrank ℂ (LinearMap.range Q.toLinearMap) = 1) :
    Module.finrank ℂ (LinearMap.range P.toLinearMap) = 1 := by
  let MQ := LinearMap.range Q.toLinearMap
  let MP := LinearMap.range P.toLinearMap
  have hfdQ : FiniteDimensional ℂ MQ := Module.finite_of_finrank_eq_succ hfin
  have hinj_on_Q : ∀ x ∈ MQ, P x = 0 → x = 0 := by
    rintro _ ⟨u, rfl⟩ hPu; by_contra hQu
    have hQQ : Q (Q u) = Q u := DFunLike.congr_fun hQ_idem u
    have hPu' : P (Q u) = 0 := hPu
    have hsub : (P - Q) (Q u) = -Q u := by
      rw [sub_apply, hPu', hQQ, zero_sub]
    have hnorm : ‖Q u‖ ≤ ‖P - Q‖ * ‖Q u‖ := by
      calc ‖Q u‖ = ‖-Q u‖ := (norm_neg _).symm
        _ = ‖(P - Q) (Q u)‖ := congrArg norm hsub.symm
        _ ≤ ‖P - Q‖ * ‖Q u‖ := ContinuousLinearMap.le_opNorm _ _
    have hpos : 0 < ‖Q u‖ := norm_pos_iff.mpr hQu; nlinarith
  have hinj_on_P : ∀ y ∈ MP, Q y = 0 → y = 0 := by
    rintro _ ⟨u, rfl⟩ hQu; by_contra hPu
    have hPP : P (P u) = P u := DFunLike.congr_fun hP_idem u
    have hQu' : Q (P u) = 0 := hQu
    have hsub : (P - Q) (P u) = P u := by
      rw [sub_apply, hPP, hQu', sub_zero]
    have hnorm : ‖P u‖ ≤ ‖P - Q‖ * ‖P u‖ := by
      calc ‖P u‖ = ‖(P - Q) (P u)‖ := congrArg norm hsub.symm
        _ ≤ ‖P - Q‖ * ‖P u‖ := ContinuousLinearMap.le_opNorm _ _
    have hpos : 0 < ‖P u‖ := norm_pos_iff.mpr hPu; nlinarith
  let fQP : MQ →ₗ[ℂ] MP :=
    { toFun := fun x ↦ ⟨P (x : E), ⟨(x : E), rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (P.map_add _ _)
      map_smul' := fun c x ↦ Subtype.ext (P.map_smul _ _) }
  have hfQP_inj : Function.Injective fQP := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro x hx
    rw [LinearMap.mem_ker, Subtype.ext_iff] at hx; exact Subtype.ext (hinj_on_Q (x : E) x.2 hx)
  let fPQ : MP →ₗ[ℂ] MQ :=
    { toFun := fun y ↦ ⟨Q (y : E), ⟨(y : E), rfl⟩⟩
      map_add' := fun x y ↦ Subtype.ext (Q.map_add _ _)
      map_smul' := fun c x ↦ Subtype.ext (Q.map_smul _ _) }
  have hfPQ_inj : Function.Injective fPQ := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro y hy
    rw [LinearMap.mem_ker, Subtype.ext_iff] at hy; exact Subtype.ext (hinj_on_P (y : E) y.2 hy)
  have hfdP : FiniteDimensional ℂ MP := FiniteDimensional.of_injective fPQ hfPQ_inj
  have hle1 := LinearMap.finrank_le_finrank_of_injective hfPQ_inj
  have hge1 := LinearMap.finrank_le_finrank_of_injective hfQP_inj
  exact le_antisymm (hle1.trans_eq hfin) (hfin.symm.trans_le hge1)

private lemma re_inner_le_of_isSelfAdjoint {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {R : H →L[ℂ] H}
    (hR_sa : IsSelfAdjoint R) {lamN : ℝ} (h0_spec : ∃ z, z ∈ spectrum ℂ R)
    (hspec : ∀ w ∈ spectrum ℂ R, w.re ≤ lamN) (u : H) :
    (⟪u, R u⟫_ℂ).re ≤ lamN * ‖u‖ ^ 2 := by
  let B : H →L[ℂ] H := algebraMap ℂ (H →L[ℂ] H) (lamN : ℂ) - R
  have hB_sa : IsSelfAdjoint B := (isSelfAdjoint_algebraMap_real (H := H) lamN).sub hR_sa
  have hB_spec : ∀ w ∈ spectrum ℂ B, 0 ≤ w.re ∧ w.re ≤ ‖B‖ := by
    intro w hw
    have hw' : (lamN : ℂ) - w ∈ spectrum ℂ R := by
      rw [spectrum.mem_iff] at hw ⊢; intro hu; apply hw
      have heq : algebraMap ℂ (H →L[ℂ] H) w - B =
          -(algebraMap ℂ (H →L[ℂ] H) ((lamN : ℂ) - w) - R) := by dsimp only [B]; rw [map_sub]; abel
      rwa [heq, IsUnit.neg_iff]
    refine ⟨?_, (Complex.re_le_norm w).trans (spectrum.norm_le_norm_of_mem hw)⟩
    have := hspec _ hw'; simp only [Complex.sub_re, Complex.ofReal_re] at this; linarith
  set s : ℝ := ‖B‖
  let S : H →L[ℂ] H := algebraMap ℂ (H →L[ℂ] H) (s : ℂ) - B
  have hS_sa : IsSelfAdjoint S := (isSelfAdjoint_algebraMap_real s).sub hB_sa
  have hS_ne : ∃ z, z ∈ spectrum ℂ S := by
    obtain ⟨z₀, hz₀⟩ := h0_spec
    refine ⟨(s : ℂ) - ((lamN : ℂ) - z₀), ?_⟩
    rw [spectrum.mem_iff] at hz₀ ⊢; intro hu; apply hz₀
    have heq : algebraMap ℂ (H →L[ℂ] H) ((s : ℂ) - ((lamN : ℂ) - z₀)) - S =
        algebraMap ℂ (H →L[ℂ] H) z₀ - R := by
      dsimp only [S, B]; simp only [map_sub]; abel
    rwa [heq] at hu
  have hS_norm : ‖S‖ ≤ s := by
    obtain ⟨μ₁, hμ₁_mem, hμ₁_rad⟩ := spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty hS_ne
    have hrad : spectralRadius ℂ S = ‖S‖₊ := ContinuousLinearMap.spectralRadius_eq_nnNorm S hS_sa
    have hnorm_eq : ‖S‖ = ‖μ₁‖ :=
      congrArg NNReal.toReal (ENNReal.coe_inj.mp (hrad.symm.trans hμ₁_rad.symm))
    have hμ₁' : (s : ℂ) - μ₁ ∈ spectrum ℂ B := by
      rw [spectrum.mem_iff] at hμ₁_mem ⊢; intro hu; apply hμ₁_mem
      have heq : algebraMap ℂ (H →L[ℂ] H) μ₁ - S =
          -(algebraMap ℂ (H →L[ℂ] H) ((s : ℂ) - μ₁) - B) := by dsimp only [S]; rw [map_sub]; abel
      rwa [heq, IsUnit.neg_iff]
    have hμ₁_im : μ₁.im = 0 := im_eq_zero_of_isSelfAdjoint_mem_spectrum hS_sa hμ₁_mem
    obtain ⟨hlo, hhi⟩ := hB_spec _ hμ₁'
    simp only [Complex.sub_re, Complex.ofReal_re] at hlo hhi
    rw [hnorm_eq, show ‖μ₁‖ = |μ₁.re| by rw [← Complex.re_add_im μ₁, hμ₁_im]; simp]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hSu : (⟪u, S u⟫_ℂ).re ≤ s * ‖u‖ ^ 2 := by
    calc (⟪u, S u⟫_ℂ).re ≤ ‖⟪u, S u⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖u‖ * ‖S u‖ := norm_inner_le_norm _ _
      _ ≤ ‖u‖ * (‖S‖ * ‖u‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm S u) (norm_nonneg _)
      _ ≤ s * ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  have hS_split : (⟪u, S u⟫_ℂ).re = s * ‖u‖ ^ 2 - (⟪u, B u⟫_ℂ).re := by
    change (⟪u, (s : ℂ) • u - B u⟫_ℂ).re = _
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [sq, Complex.mul_re, Complex.mul_im]
  have hBu : (⟪u, B u⟫_ℂ).re = lamN * ‖u‖ ^ 2 - (⟪u, R u⟫_ℂ).re := by
    change (⟪u, (lamN : ℂ) • u - R u⟫_ℂ).re = _
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [sq, Complex.mul_re, Complex.mul_im]
  linarith

private lemma rieszProj_range_eq_eigenspace {L : ℝ} {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc (-L) L)) (heven : ∀ x ∈ Set.Icc (-L) L, h (-x) = h x)
    {lam : ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hball_iso : Metric.ball (lam : ℂ) δ ∩ spectrum ℂ (convKernelCLM L h hh) = {(lam : ℂ)})
    {ξ : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))} (hξ_ne : ξ ≠ 0)
    (hξ_eig : convKernelCLM L h hh ξ = (lam : ℂ) • ξ) :
    let K := convKernelCLM L h hh
    let C := circleCycle (lam : ℂ) (δ / 2)
    let P := (K.toLinearMap.toPMap ⊤).rieszProjection C
    LinearMap.range P.toLinearMap = Module.End.eigenspace K.toLinearMap (lam : ℂ) := by
  intro K C P
  have hK_sa : IsSelfAdjoint K := isSelfAdjoint_convKernelCLM hh heven
  let Kp := K.toLinearMap.toPMap ⊤
  have hball_iso_p : Metric.ball (lam : ℂ) δ ∩ Kp.spectrum = {(lam : ℂ)} := by
    simpa [Kp, ContinuousLinearMap.spectrum_toPMap_top] using hball_iso
  have hC_K : Kp.IsSpectralCycle {(lam : ℂ)} C :=
    LinearPMap.isSpectralCycle_circleCycle hball_iso_p (half_pos hδ) (half_lt_self hδ)
  have hiso_lam : Kp.IsIsolatedSpectralPoint (lam : ℂ) :=
    LinearPMap.isIsolatedSpectralPoint_iff.mpr ⟨δ, hδ, hball_iso_p⟩
  have hξ_mem_P : ξ ∈ LinearMap.range P.toLinearMap := by
    have h1 := Kp.eigenspace_subset_range_pointRieszProjection hiso_lam (x := ⟨ξ, trivial⟩) hξ_eig
    rwa [LinearPMap.pointRieszProjection_eq_rieszProjection hiso_lam hC_K] at h1
  apply le_antisymm
  · rintro _ ⟨u, rfl⟩
    let M := LinearMap.range P.toLinearMap
    have : CompleteSpace M := (LinearPMap.isClosed_range_rieszProjection hC_K).completeSpace_coe
    have : Nontrivial M := ⟨⟨⟨ξ, hξ_mem_P⟩, 0, fun h0 ↦ hξ_ne (congrArg Subtype.val h0)⟩⟩
    let Km : M →L[ℂ] M := LinearPMap.spectralPartOnRange hC_K
    have hKm_sa : IsSelfAdjoint Km := by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]; intro a b
      let H := Lp ℂ 2 (volume.restrict (Set.Icc 0 L))
      have hL : (Km a : H) = K (a : H) := LinearPMap.coe_spectralPartOnRange_apply hC_K a
      have hR : (Km b : H) = K (b : H) := LinearPMap.coe_spectralPartOnRange_apply hC_K b
      calc ⟪Km a, b⟫_ℂ = ⟪(Km a : H), (b : H)⟫_ℂ := rfl
        _ = ⟪K (a : H), (b : H)⟫_ℂ := by rw [hL]
        _ = ⟪(a : H), K (b : H)⟫_ℂ :=
            (ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hK_sa) _ _
        _ = ⟪(a : H), (Km b : H)⟫_ℂ := by rw [hR]
        _ = ⟪a, Km b⟫_ℂ := rfl
    have hKm_spec : spectrum ℂ Km = {(lam : ℂ)} := LinearPMap.spectrum_spectralPartOnRange hC_K
    let B : M →L[ℂ] M := Km - algebraMap ℂ (M →L[ℂ] M) (lam : ℂ)
    have hB_sa : IsSelfAdjoint B := hKm_sa.sub (isSelfAdjoint_algebraMap_real lam)
    have hB_spec : ∀ z ∈ spectrum ℂ B, z = 0 := by
      intro z hz
      have hmem : z + (lam : ℂ) ∈ spectrum ℂ Km := by
        rw [spectrum.mem_iff] at hz ⊢; intro hu; apply hz
        rwa [show algebraMap ℂ (M →L[ℂ] M) z - B =
          algebraMap ℂ (M →L[ℂ] M) (z + (lam : ℂ)) - Km by dsimp only [B]; rw [map_add]; abel]
      rw [hKm_spec, Set.mem_singleton_iff] at hmem; exact add_eq_right.mp hmem
    have h0_B : (0 : ℂ) ∈ spectrum ℂ B := by
      rw [spectrum.mem_iff]; intro hu
      have hlam_mem : (lam : ℂ) ∈ spectrum ℂ Km := hKm_spec ▸ Set.mem_singleton _
      rw [spectrum.mem_iff] at hlam_mem; apply hlam_mem
      rwa [show algebraMap ℂ (M →L[ℂ] M) (lam : ℂ) - Km =
        algebraMap ℂ (M →L[ℂ] M) 0 - B by dsimp only [B]; simp only [map_zero, zero_sub, neg_sub]]
    obtain ⟨z₀, hz₀_mem, hz₀_rad⟩ :=
      spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty ⟨(0 : ℂ), h0_B⟩
    have hB0 : B = 0 := by
      have hrad : spectralRadius ℂ B = ‖B‖₊ := ContinuousLinearMap.spectralRadius_eq_nnNorm B hB_sa
      have hnorm_eq : ‖B‖ = ‖z₀‖ :=
        congrArg NNReal.toReal (ENNReal.coe_inj.mp (hrad.symm.trans hz₀_rad.symm))
      exact norm_eq_zero.mp (hnorm_eq.trans (by rw [hB_spec z₀ hz₀_mem, norm_zero]))
    have hy0 : B ⟨P u, ⟨u, rfl⟩⟩ = 0 := by simp [hB0]
    have hKy : K (P u) = (lam : ℂ) • P u := by
      have hval := congrArg (fun z : ↥M ↦ (z : Lp ℂ 2 (volume.restrict (Set.Icc 0 L)))) hy0
      change (Km ⟨P u, ⟨u, rfl⟩⟩ : Lp ℂ 2 _) - (lam : ℂ) • P u = 0 at hval
      rw [LinearPMap.coe_spectralPartOnRange_apply] at hval; exact sub_eq_zero.mp hval
    exact Module.End.mem_eigenspace_iff.mpr hKy
  · intro x hx; rw [Module.End.mem_eigenspace_iff] at hx
    have hmem := Kp.eigenspace_subset_range_pointRieszProjection hiso_lam (x := ⟨x, trivial⟩) hx
    rwa [LinearPMap.pointRieszProjection_eq_rieszProjection hiso_lam hC_K] at hmem

private lemma step_vector_real_zeros {L : ℝ} (hL : 0 < L) {h : ℝ → ℝ}
    (heven : ∀ x ∈ Set.Icc (-L) L, h (-x) = h x) (N : ℕ) {lamN : ℝ} (hlamN_pos : 0 < lamN)
    (hre_le : ∀ u : Lp ℂ 2 (volume.restrict (Set.Icc 0 L)),
      (⟪u, convApproxOp L h N u⟫_ℂ).re ≤ lamN * ‖u‖ ^ 2)
    {ξN : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))} (hξN_ne : ξN ≠ 0)
    (hξN_eig : convApproxOp L h N ξN = (lamN : ℂ) • ξN)
    (heig_span : ∀ ψ : Lp ℂ 2 (volume.restrict (Set.Icc 0 L)),
      convApproxOp L h N ψ = (lamN : ℂ) • ψ → ψ ∈ Submodule.span ℂ {ξN}) :
    ∀ s : ℂ, fourierIcc L ξN s = 0 → s.im = 0 := by
  let H := Lp ℂ 2 (volume.restrict (Set.Icc 0 L))
  set R := convApproxOp L h N
  set α : ℝ := L / (N + 1 : ℝ)
  have hα : 0 < α := by positivity
  have hξN_span : ξN ∈ Submodule.span ℂ (Set.range (convIndicatorLp L N)) := by
    have h1 : R ξN ∈ LinearMap.range R.toLinearMap := ⟨ξN, rfl⟩
    rw [hξN_eig] at h1
    have h2 := Submodule.smul_mem _ (lamN : ℂ)⁻¹ (range_convApproxOp_le_span L h N h1)
    rwa [smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hlamN_pos.ne'), one_smul] at h2
  obtain ⟨c, hc_eq⟩ : ∃ c : Fin (N + 1) → ℂ,
      ξN = ∑ j : Fin (N + 1), c j • convIndicatorLp L N j := by
    rw [Submodule.mem_span_range_iff_exists_fun] at hξN_span
    rcases hξN_span with ⟨c, hc⟩; exact ⟨c, hc.symm⟩
  have hc_ne : c ≠ 0 := fun h0 ↦ hξN_ne (by simp [hc_eq, h0])
  have horth_ind : Orthonormal ℂ
      (fun j : Fin (N + 1) ↦ ((Real.sqrt α)⁻¹ : ℂ) • convIndicatorLp L N j) := by
    rw [orthonormal_iff_ite]; intro i j
    rw [inner_smul_left, inner_smul_right, inner_convIndicatorLp hL.le N i j]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte]
      rw [map_inv₀, Complex.conj_ofReal, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hα.le, inv_mul_cancel₀ hα.ne', Complex.ofReal_one]
    · rw [ite_eq_right hij, ite_eq_right hij, mul_zero, mul_zero]
  have hcoeff_inj : ∀ d : Fin (N + 1) → ℂ,
      (∑ j : Fin (N + 1), d j • convIndicatorLp L N j) = 0 → d = 0 := by
    intro d hd
    have hd' : ∑ j : Fin (N + 1), ((Real.sqrt α) * d j) •
        (((Real.sqrt α)⁻¹ : ℂ) • convIndicatorLp L N j) = 0 := by
      have hterm (j : Fin (N + 1)) : ((Real.sqrt α) * d j) •
          (((Real.sqrt α)⁻¹ : ℂ) • convIndicatorLp L N j) = d j • convIndicatorLp L N j := by
        rw [smul_smul, mul_comm (Real.sqrt α : ℂ), mul_assoc (d j),
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα).ne'), mul_one]
      simp_rw [hterm]; exact hd
    have h0 := Fintype.linearIndependent_iff.mp horth_ind.linearIndependent _ hd'
    ext j; exact (mul_eq_zero.mp (h0 j)).resolve_left
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hα).ne')
  let M : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
    lamN • (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) - α • convToeplitzMatrix L h N
  have hM_symm : M.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr (by
    dsimp only [Matrix.IsSymm, M]; rw [Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_one, Matrix.transpose_smul, Matrix.isHermitian_iff_isSymm.mp
        (isHermitian_convToeplitzMatrix hL.le heven N)])
  have hMc : M.map Complex.ofReal *ᵥ c = 0 := by
    have heig_sum := hξN_eig
    rw [hc_eq, convApproxOp_sum_indicator hL.le h N c, Finset.smul_sum] at heig_sum
    refine hcoeff_inj (M.map Complex.ofReal *ᵥ c) ?_
    have hMij (i j : Fin (N + 1)) : M i j = (if i = j then lamN else 0) -
        α * convToeplitzMatrix L h N i j := by
      simp [M, Matrix.one_apply]
    have hterm (i : Fin (N + 1)) : ((M.map Complex.ofReal *ᵥ c) i) • convIndicatorLp L N i =
        (lamN : ℂ) • (c i • convIndicatorLp L N i) -
          (∑ j : Fin (N + 1), (α * convToeplitzMatrix L h N i j : ℂ) * c j) •
            convIndicatorLp L N i := by
      rw [smul_smul, ← sub_smul]; congr 1
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
      have htermj (j : Fin (N + 1)) : (M i j : ℂ) * c j =
          (if i = j then (lamN : ℂ) * c j else 0) -
            (α * convToeplitzMatrix L h N i j : ℂ) * c j := by
        rw [hMij i j, Complex.ofReal_sub, sub_mul]; congr 1
        · split_ifs <;> simp
        · push_cast; ring
      simp_rw [htermj, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ]; simp
    simp_rw [hterm, Finset.sum_sub_distrib]; dsimp only [α]
    exact sub_eq_zero.mpr heig_sum.symm
  have hM_psd : M.PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM_symm fun v ↦ ?_
    simp only [star_trivial]
    let u : H := ∑ j : Fin (N + 1), (((Real.sqrt α)⁻¹ * v j : ℝ) : ℂ) • convIndicatorLp L N j
    have hu_norm : ‖u‖ ^ 2 = ∑ j : Fin (N + 1), v j ^ 2 := by
      have hsum_eq : u = ∑ j : Fin (N + 1), (v j : ℂ) •
          (((Real.sqrt α)⁻¹ : ℂ) • convIndicatorLp L N j) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [smul_smul]; congr 1; push_cast; ring
      have hin : ((‖u‖ ^ 2 : ℝ) : ℂ) = ⟪u, u⟫_ℂ := by
        rw [inner_self_eq_norm_sq_to_K, Complex.ofReal_pow]; rfl
      have hcalc : ⟪u, u⟫_ℂ = ∑ j : Fin (N + 1), ((v j ^ 2 : ℝ) : ℂ) := by
        rw [hsum_eq, sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_sum, Finset.sum_eq_single i]
        · rw [inner_smul_left, inner_smul_right,
            orthonormal_iff_ite.mp horth_ind i i, ite_eq_left rfl,
            Complex.conj_ofReal]; push_cast; ring
        · intro j _ hji
          rw [inner_smul_left, inner_smul_right,
            orthonormal_iff_ite.mp horth_ind i j, ite_eq_right (Ne.symm hji), mul_zero, mul_zero]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [← hin] at hcalc
      have hre := congrArg Complex.re hcalc
      simpa [Complex.re_sum, ← Complex.ofReal_pow] using hre
    have hu_quad : (⟪u, R u⟫_ℂ).re =
        α * ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), v i * convToeplitzMatrix L h N i j * v j := by
      dsimp only [R]; rw [convApproxOp_sum_indicator hL.le h N _, sum_inner]
      simp only [inner_sum, inner_smul_left, inner_smul_right, inner_convIndicatorLp hL.le,
        Complex.re_sum]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_eq_single i]
      · rw [ite_eq_left rfl, Complex.conj_ofReal]
        have hsq_inv : (Real.sqrt α)⁻¹ * (Real.sqrt α)⁻¹ * α = 1 := by
          rw [← mul_inv, Real.mul_self_sqrt hα.le, inv_mul_cancel₀ hα.ne']
        simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re,
          Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        change (α * convToeplitzMatrix L h N i j * ((Real.sqrt α)⁻¹ * v j)) *
            ((Real.sqrt α)⁻¹ * v i * α) =
          α * (v i * convToeplitzMatrix L h N i j * v j)
        calc (α * convToeplitzMatrix L h N i j * ((Real.sqrt α)⁻¹ * v j)) *
              ((Real.sqrt α)⁻¹ * v i * α)
            = ((Real.sqrt α)⁻¹ * (Real.sqrt α)⁻¹ * α) *
                (α * (v i * convToeplitzMatrix L h N i j * v j)) := by ring
          _ = α * (v i * convToeplitzMatrix L h N i j * v j) := by rw [hsq_inv, one_mul]
      · intro k _ hki; rw [ite_eq_right hki, mul_zero, mul_zero, Complex.zero_re]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hquad_eq : lamN * ‖u‖ ^ 2 - (⟪u, R u⟫_ℂ).re = v ⬝ᵥ (M *ᵥ v) := by
      rw [hu_norm, hu_quad]
      simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, M, Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [sub_mul, mul_sub]; rw [Finset.sum_sub_distrib]; congr 1
      · rw [Finset.sum_eq_single i]
        · simp; ring
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      · refine Finset.sum_congr rfl fun j _ ↦ by ring
    linarith [hre_le u]
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hc_ne
  let u₀ : ℂ := c j₀ / ‖c j₀‖
  let a : Fin (N + 1) → ℝ := fun j ↦ (star u₀ * c j).re
  have ha_ne : a ≠ 0 := by
    intro ha0; have h0 := congrFun ha0 j₀
    dsimp only [a, u₀, Pi.zero_apply] at h0
    rw [Complex.star_def, map_div₀, Complex.conj_ofReal, div_mul_eq_mul_div,
      Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re,
      sq, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr hj₀)] at h0
    exact hj₀ (norm_eq_zero.mp h0)
  have hMa : M *ᵥ a = 0 := by
    ext i
    have hrow := congrArg (fun z : ℂ ↦ (star u₀ * z).re) (congrFun hMc i)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, mul_zero,
      Complex.zero_re, Finset.mul_sum, Complex.re_sum] at hrow ⊢
    refine (Finset.sum_congr rfl fun j _ ↦ ?_).trans hrow
    rw [show star u₀ * ((M i j : ℂ) * c j) = (M i j : ℂ) * (star u₀ * c j) by ring,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hker_prop : ∀ w : Fin (N + 1) → ℝ, M *ᵥ w = 0 →
      ∃ cw : ℂ, ∀ j : Fin (N + 1), (w j : ℂ) = cw * c j := by
    intro w hw
    let ψ : H := ∑ j : Fin (N + 1), (w j : ℂ) • convIndicatorLp L N j
    have hRψ : R ψ = (lamN : ℂ) • ψ := by
      dsimp only [R, ψ]
      rw [convApproxOp_sum_indicator hL.le h N (fun j ↦ (w j : ℂ)), Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [smul_smul]; congr 1
      have hwi := congrFun hw i
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, M, Pi.zero_apply] at hwi
      simp_rw [sub_mul] at hwi
      rw [Finset.sum_sub_distrib] at hwi
      have hdiag : (∑ j : Fin (N + 1), (lamN * if i = j then 1 else 0) * w j) = lamN * w i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji; simp [Ne.symm hji]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [hdiag, sub_eq_zero] at hwi
      have hwiC := congrArg ((↑) : ℝ → ℂ) hwi
      simp only [Complex.ofReal_mul, Complex.ofReal_sum] at hwiC
      dsimp only [α] at hwiC; exact hwiC.symm
    obtain ⟨cw, hcw⟩ := Submodule.mem_span_singleton.mp (heig_span ψ hRψ)
    refine ⟨cw, fun j ↦ ?_⟩
    have hdiff := hcoeff_inj (fun i ↦ (w i : ℂ) - cw * c i) ?_
    · exact sub_eq_zero.mp (congrFun hdiff j)
    · have hsum_diff : (∑ i : Fin (N + 1), ((w i : ℂ) - cw * c i) • convIndicatorLp L N i) =
          ψ - cw • ξN := by
        dsimp only [ψ]; rw [hc_eq, Finset.smul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [sub_smul, smul_smul]
      rw [hsum_diff, hcw, sub_self]
  obtain ⟨ca, hca⟩ := hker_prop a hMa
  have hca_ne : ca ≠ 0 := by
    intro hca0; apply ha_ne; ext j
    have h0 := hca j; rw [hca0, zero_mul, Complex.ofReal_eq_zero] at h0; exact h0
  have hM_rank : M.rank = N := by
    have hker_eq : LinearMap.ker M.mulVecLin = Submodule.span ℝ {a} := by
      apply le_antisymm
      · intro w hw; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw
        obtain ⟨cw, hcw⟩ := hker_prop w hw
        rw [Submodule.mem_span_singleton]; refine ⟨(cw * ca⁻¹).re, ?_⟩; ext j
        have hcj : c j = ca⁻¹ * (a j : ℂ) := by
          rw [hca j, ← mul_assoc, inv_mul_cancel₀ hca_ne, one_mul]
        have hwj : (w j : ℂ) = (cw * ca⁻¹) * (a j : ℂ) := by rw [hcw j, hcj]; ring
        simpa [Complex.mul_re, mul_comm] using (congrArg Complex.re hwj).symm
      · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker, Matrix.mulVecLin_apply]
        exact hMa
    have hrn := M.mulVecLin.finrank_range_add_finrank_ker
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
    change M.rank + Module.finrank ℝ (LinearMap.ker M.mulVecLin) = N + 1 at hrn
    rw [hker_eq, finrank_span_singleton ha_ne] at hrn; omega
  intro s hs
  have hξN_a : ξN = ca⁻¹ • ∑ j : Fin (N + 1), (a j : ℂ) • convIndicatorLp L N j := by
    rw [hc_eq, Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, hca j, ← mul_assoc, inv_mul_cancel₀ hca_ne, one_mul]
  rw [hξN_a, fourierIcc_smul, mul_eq_zero] at hs
  exact fourierIcc_sum_indicator_im_eq_zero hL h N hM_psd hM_rank hMa ha_ne s
    (hs.resolve_left (inv_ne_zero hca_ne))

private lemma convApproxOp_step_real_zeros {L : ℝ} (hL : 0 < L) {h : ℝ → ℝ}
    (heven : ∀ x ∈ Set.Icc (-L) L, h (-x) = h x)
    {lam δ : ℝ} (hδ : 0 < δ) (hδ_half : δ ≤ lam / 2) (N : ℕ) {lamN : ℝ}
    (hCN : (((convApproxOp L h N).toLinearMap.toPMap ⊤)).IsSpectralCycle
      (spectrum ℂ (convApproxOp L h N) ∩
        {z : ℂ | z ∉ Cycle.trace (circleCycle (lam : ℂ) (δ / 2)) ∧
          Cycle.windingNumber z (circleCycle (lam : ℂ) (δ / 2)) = 1})
      (circleCycle (lam : ℂ) (δ / 2)))
    (hMN_fin : Module.finrank ℂ (LinearMap.range
      (((convApproxOp L h N).toLinearMap.toPMap ⊤).rieszProjection
        (circleCycle (lam : ℂ) (δ / 2))).toLinearMap) = 1)
    (hRN_norm : ‖convApproxOp L h N‖ < lam + δ / 3)
    {ξN : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))} (hξN_ne : ξN ≠ 0)
    (hξN_eig : convApproxOp L h N ξN = (lamN : ℂ) • ξN)
    (hWN_spec : spectrum ℂ (convApproxOp L h N) ∩
      {z : ℂ | z ∉ Cycle.trace (circleCycle (lam : ℂ) (δ / 2)) ∧
        Cycle.windingNumber z (circleCycle (lam : ℂ) (δ / 2)) = 1} = {(lamN : ℂ)}) :
    ∀ s : ℂ, fourierIcc L ξN s = 0 → s.im = 0 := by
  let H := Lp ℂ 2 (volume.restrict (Set.Icc 0 L))
  have : Nontrivial H := ⟨⟨ξN, 0, hξN_ne⟩⟩
  set R := convApproxOp L h N
  set C := circleCycle (lam : ℂ) (δ / 2)
  have hRN_sa : IsSelfAdjoint R := isSelfAdjoint_convApproxOp hL.le heven N
  have hlamN_mem : (lamN : ℂ) ∈ spectrum ℂ R ∩
      {z : ℂ | z ∉ Cycle.trace C ∧ Cycle.windingNumber z C = 1} := by
    rw [hWN_spec]; exact Set.mem_singleton _
  have hdist_lt : dist ((lamN : ℂ)) (lam : ℂ) < δ / 2 := by
    have htr := hlamN_mem.2.1
    rw [Cycle.trace_circleCycle, Metric.mem_sphere, abs_of_pos (half_pos hδ)] at htr
    by_contra hle; push Not at hle
    have hgt : δ / 2 < dist ((lamN : ℂ)) (lam : ℂ) := lt_of_le_of_ne hle (Ne.symm htr)
    have hw0 := Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist (half_pos hδ).le hgt
    rw [hlamN_mem.2.2] at hw0; exact one_ne_zero hw0
  have hlamN_gt : lam - δ / 2 < lamN := by
    have habs : |lamN - lam| < δ / 2 := by
      simpa [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real] using hdist_lt
    linarith [(abs_lt.mp habs).1]
  have hlamN_pos : 0 < lamN := by linarith
  have hRN_spec_le : ∀ z ∈ spectrum ℂ R, z.re ≤ lamN := by
    intro z hz
    have hzim : z.im = 0 := im_eq_zero_of_isSelfAdjoint_mem_spectrum hRN_sa hz
    have hz_re_lt : z.re < lam + δ / 3 :=
      (Complex.re_le_norm z).trans_lt ((spectrum.norm_le_norm_of_mem hz).trans_lt hRN_norm)
    by_cases hzeq : z = (lamN : ℂ)
    · rw [hzeq]; simp
    · have hz_not_ball : ¬ dist z (lam : ℂ) < δ / 2 := by
        intro hlt
        have hmemW : z ∈ spectrum ℂ R ∩
            {w : ℂ | w ∉ Cycle.trace C ∧ Cycle.windingNumber w C = 1} := by
          refine ⟨hz, ?_, Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hlt⟩
          rw [Cycle.trace_circleCycle, Metric.mem_sphere, abs_of_pos (half_pos hδ)]; linarith
        rw [hWN_spec, Set.mem_singleton_iff] at hmemW; exact hzeq hmemW
      have habs : δ / 2 ≤ |z.re - lam| := by
        rw [Complex.dist_eq, show z - (lam : ℂ) = ((z.re - lam : ℝ) : ℂ) from
          Complex.ext rfl (by simp [hzim]), Complex.norm_real, Real.norm_eq_abs] at hz_not_ball
        linarith
      rcases le_or_gt 0 (z.re - lam) with hnn | hneg
      · rw [abs_of_nonneg hnn] at habs; linarith
      · rw [abs_of_neg hneg] at habs; linarith
  let RNp := R.toLinearMap.toPMap ⊤
  have hCN' : RNp.IsSpectralCycle {(lamN : ℂ)} C := hWN_spec ▸ hCN
  have hiso_lamN : RNp.IsIsolatedSpectralPoint (lamN : ℂ) := by
    refine LinearPMap.isIsolatedSpectralPoint_iff.mpr
      ⟨δ / 2 - dist ((lamN : ℂ)) (lam : ℂ), sub_pos.mpr hdist_lt, ?_⟩
    ext z; simp only [Metric.mem_ball, Set.mem_inter_iff, Set.mem_singleton_iff, RNp,
      ContinuousLinearMap.spectrum_toPMap_top]
    refine ⟨fun ⟨hz_dist, hz_spec⟩ ↦ ?_, ?_⟩
    · have hz_ball_lam : dist z (lam : ℂ) < δ / 2 :=
        lt_of_le_of_lt (dist_triangle z (lamN : ℂ) (lam : ℂ)) (by linarith)
      have hmemW : z ∈ spectrum ℂ R ∩
          {q : ℂ | q ∉ Cycle.trace C ∧ Cycle.windingNumber q C = 1} := by
        refine ⟨hz_spec, ?_, Cycle.windingNumber_circleCycle_eq_one_of_dist_lt hz_ball_lam⟩
        rw [Cycle.trace_circleCycle, Metric.mem_sphere, abs_of_pos (half_pos hδ)]; linarith
      rwa [hWN_spec, Set.mem_singleton_iff] at hmemW
    · rintro rfl; exact ⟨by simpa using sub_pos.mpr hdist_lt, hlamN_mem.1⟩
  have hMN_span : LinearMap.range (RNp.rieszProjection C).toLinearMap = Submodule.span ℂ {ξN} := by
    have hξN_mem : ξN ∈ LinearMap.range (RNp.rieszProjection C).toLinearMap := by
      have h1 := RNp.eigenspace_subset_range_pointRieszProjection hiso_lamN
        (x := ⟨ξN, trivial⟩) hξN_eig
      rwa [LinearPMap.pointRieszProjection_eq_rieszProjection hiso_lamN hCN'] at h1
    have hfor := (finrank_eq_one_iff_of_ne_zero' ⟨ξN, hξN_mem⟩
      (fun h0 ↦ hξN_ne (congrArg Subtype.val h0))).mp hMN_fin
    apply le_antisymm
    · rintro _ ⟨u, rfl⟩
      obtain ⟨cw, hcw⟩ := hfor ⟨(RNp.rieszProjection C) u, ⟨u, rfl⟩⟩
      rw [Submodule.mem_span_singleton]; exact ⟨cw, congrArg Subtype.val hcw⟩
    · rw [Submodule.span_singleton_le_iff_mem]; exact hξN_mem
  refine step_vector_real_zeros hL heven N hlamN_pos
    (re_inner_le_of_isSelfAdjoint hRN_sa ⟨(lamN : ℂ), hlamN_mem.1⟩ hRN_spec_le)
    hξN_ne hξN_eig fun ψ hRψ ↦ ?_
  rw [← hMN_span]
  have h1 := RNp.eigenspace_subset_range_pointRieszProjection hiso_lamN (x := ⟨ψ, trivial⟩) hRψ
  rwa [LinearPMap.pointRieszProjection_eq_rieszProjection hiso_lamN hCN'] at h1

/-- Positive-eigenvalue case (`0 < lam`) of **Theorem 3.1** (lines 918–984):
if `0 < L`, `h` is continuous and even on `[-L, L]`, `0 < lam` is a simple eigenvalue of `K` of
largest modulus with nonzero eigenvector `ξ`, then all zeros of `fourierIcc L ξ` lie in `ℝ`. -/
theorem thmtoepcont_pos {L : ℝ} (hL : 0 < L) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc (-L) L)) (heven : ∀ x ∈ Set.Icc (-L) L, h (-x) = h x)
    {lam : ℝ} (hlam : 0 < lam)
    (hmax : ∀ μ ∈ spectrum ℂ (convKernelCLM L h hh), ‖μ‖ ≤ ‖(lam : ℂ)‖)
    (hsimple :
      Module.finrank ℂ (Module.End.eigenspace (convKernelCLM L h hh).toLinearMap (lam : ℂ)) = 1)
    {ξ : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))} (hξ_ne : ξ ≠ 0)
    (hξ_eig : convKernelCLM L h hh ξ = (lam : ℂ) • ξ) :
    ∀ z : ℂ, fourierIcc L ξ z = 0 → z.im = 0 := by
  let H := Lp ℂ 2 (volume.restrict (Set.Icc 0 L))
  set K := convKernelCLM L h hh
  have hK_sa : IsSelfAdjoint K := isSelfAdjoint_convKernelCLM hh heven
  have hlam_mem : (lam : ℂ) ∈ spectrum ℂ K := mem_spectrum_of_eigenvector K hξ_ne hξ_eig
  obtain ⟨δ, hδ, hδ_half, hgap⟩ := exists_spectral_gap_pos K hK_sa
    (isCompactOperator_convKernelCLM hh) hlam hmax
  have hball_iso : Metric.ball (lam : ℂ) δ ∩ spectrum ℂ K = {(lam : ℂ)} := by
    ext μ; simp only [Metric.mem_ball, Set.mem_inter_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨hdist, hspec⟩ ↦ ?_, ?_⟩
    · by_contra hne
      have hre := hgap μ hspec hne
      have habs : |μ.re - lam| ≤ ‖μ - (lam : ℂ)‖ := by
        simpa using Complex.abs_re_le_norm (μ - (lam : ℂ))
      rw [Complex.dist_eq] at hdist; linarith [(abs_lt.mp (lt_of_le_of_lt habs hdist)).1]
    · rintro rfl; exact ⟨by simp [hδ], hlam_mem⟩
  let C := circleCycle (lam : ℂ) (δ / 2)
  let Kp := K.toLinearMap.toPMap ⊤
  have hball_iso_p : Metric.ball (lam : ℂ) δ ∩ Kp.spectrum = {(lam : ℂ)} := by
    simpa [Kp, ContinuousLinearMap.spectrum_toPMap_top] using hball_iso
  have hC_K : Kp.IsSpectralCycle {(lam : ℂ)} C :=
    LinearPMap.isSpectralCycle_circleCycle hball_iso_p (half_pos hδ) (half_lt_self hδ)
  have hC_in : C.IsIn (resolventSet ℂ K) := Cycle.isIn_iff.mpr fun z hz ↦
    (ContinuousLinearMap.mem_resolventSet_toPMap_top_iff K z).mp
      (Cycle.isIn_iff.mp hC_K.isIn_resolventSet hz)
  let P := Kp.rieszProjection C
  have hP_range : LinearMap.range P.toLinearMap = Module.End.eigenspace K.toLinearMap (lam : ℂ) :=
    rieszProj_range_eq_eigenspace hh heven hδ hball_iso hξ_ne hξ_eig
  have hP_fin : Module.finrank ℂ (LinearMap.range P.toLinearMap) = 1 := by
    rw [hP_range]; exact hsimple
  have hPξ : P ξ = ξ := by
    have hmem : ξ ∈ LinearMap.range P.toLinearMap := by
      rw [hP_range]; exact Module.End.mem_eigenspace_iff.mpr hξ_eig
    rcases hmem with ⟨u, hu⟩; rw [← hu]; exact LinearPMap.rieszProjection_apply_idem hC_K u
  let R : ℕ → H →L[ℂ] H := convApproxOp L h
  have hR_tendsto : Tendsto R atTop (𝓝 K) := tendsto_convApproxOp hL hh
  let PN : ℕ → H →L[ℂ] H := fun N ↦ ((R N).toLinearMap.toPMap ⊤).rieszProjection C
  have hPN_tendsto : Tendsto PN atTop (𝓝 P) :=
    ContinuousLinearMap.tendsto_rieszProjection_of_tendsto hR_tendsto hC_in
  let ξN : ℕ → H := fun N ↦ PN N ξ
  have hξN_tendsto : Tendsto ξN atTop (𝓝 ξ) := by
    have h1 : Tendsto (fun N ↦ PN N ξ) atTop (𝓝 (P ξ)) :=
      ((ContinuousLinearMap.apply ℂ H ξ).continuous.tendsto P).comp hPN_tendsto
    rwa [hPξ] at h1
  have hK_norm_le : ‖K‖ ≤ lam := by
    obtain ⟨μ₀, hμ₀_mem, hμ₀_rad⟩ :=
      spectrum.exists_nnNorm_eq_spectralRadius_of_nonempty ⟨(lam : ℂ), hlam_mem⟩
    have hrad : spectralRadius ℂ K = ‖K‖₊ := ContinuousLinearMap.spectralRadius_eq_nnNorm K hK_sa
    have hnorm_eq : ‖K‖ = ‖μ₀‖ :=
      congrArg NNReal.toReal (ENNReal.coe_inj.mp (hrad.symm.trans hμ₀_rad.symm))
    have hle := hmax μ₀ hμ₀_mem
    rw [Complex.norm_real, Real.norm_of_nonneg hlam.le] at hle
    exact hnorm_eq.trans_le hle
  have hev_zeros : ∀ᶠ N in atTop, ∀ s : ℂ, fourierIcc L (ξN N) s = 0 → s.im = 0 := by
    filter_upwards [ContinuousLinearMap.eventually_isSpectralCycle_of_tendsto hR_tendsto hC_K,
      (tendsto_iff_norm_sub_tendsto_zero.mp hPN_tendsto).eventually (Iio_mem_nhds zero_lt_one),
      (tendsto_iff_norm_sub_tendsto_zero.mp hR_tendsto).eventually (Iio_mem_nhds (by positivity :
        (0 : ℝ) < δ / 3)),
      (tendsto_iff_norm_sub_tendsto_zero.mp hξN_tendsto).eventually
        (Iio_mem_nhds (norm_pos_iff.mpr hξ_ne))] with N hCN hPN_diff hRN_diff hξN_diff
    have hξN_ne : ξN N ≠ 0 := by
      intro h0; rw [h0, zero_sub, norm_neg] at hξN_diff; exact lt_irrefl _ hξN_diff
    have hMN_fin : Module.finrank ℂ (LinearMap.range (PN N).toLinearMap) = 1 :=
      finrank_range_eq_of_norm_sub_lt_one (LinearPMap.rieszProjection_mul_self hCN)
        (LinearPMap.rieszProjection_mul_self hC_K) hPN_diff hP_fin
    have hRN_norm : ‖R N‖ < lam + δ / 3 := by
      have htri : ‖R N‖ ≤ ‖K‖ + ‖R N - K‖ := norm_le_insert' (R N) K; linarith
    let MN := LinearMap.range (PN N).toLinearMap
    have : CompleteSpace MN := (LinearPMap.isClosed_range_rieszProjection hCN).completeSpace_coe
    let RNm : MN →L[ℂ] MN := LinearPMap.spectralPartOnRange hCN
    have hMN_span : MN = Submodule.span ℂ {ξN N} := by
      have hfor := (finrank_eq_one_iff_of_ne_zero' ⟨ξN N, ⟨ξ, rfl⟩⟩
        (fun h0 ↦ hξN_ne (congrArg Subtype.val h0))).mp hMN_fin
      apply le_antisymm
      · rintro _ ⟨u, rfl⟩
        obtain ⟨cw, hcw⟩ := hfor ⟨PN N u, ⟨u, rfl⟩⟩
        rw [Submodule.mem_span_singleton]; exact ⟨cw, congrArg Subtype.val hcw⟩
      · rw [Submodule.span_singleton_le_iff_mem]; exact ⟨ξ, rfl⟩
    have hRN_mem : R N (ξN N) ∈ MN := by
      have hval := LinearPMap.coe_spectralPartOnRange_apply hCN ⟨ξN N, ⟨ξ, rfl⟩⟩
      change (RNm ⟨ξN N, ⟨ξ, rfl⟩⟩ : H) = R N (ξN N) at hval
      rw [← hval]; exact (RNm ⟨ξN N, ⟨ξ, rfl⟩⟩).2
    obtain ⟨μN, hμN⟩ := Submodule.mem_span_singleton.mp (hMN_span ▸ hRN_mem)
    have hRN_sa : IsSelfAdjoint (R N) := isSelfAdjoint_convApproxOp hL.le heven N
    have him0 : μN.im = 0 := by
      have hsym := hRN_sa.isSymmetric (ξN N) (ξN N)
      change ⟪R N (ξN N), ξN N⟫_ℂ = ⟪ξN N, R N (ξN N)⟫_ℂ at hsym
      rw [← hμN] at hsym
      simp only [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K] at hsym
      have hnorm_ne : ((‖ξN N‖ : ℂ) ^ 2) ≠ 0 :=
        pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hξN_ne))
      exact Complex.conj_eq_iff_im.mp (mul_right_cancel₀ hnorm_ne hsym)
    set lamN : ℝ := μN.re
    have hξN_eig : R N (ξN N) = (lamN : ℂ) • ξN N := by
      rw [← hμN]; congr 1; exact Complex.ext rfl him0
    have hWN_spec : spectrum ℂ (R N) ∩
        {z : ℂ | z ∉ Cycle.trace C ∧ Cycle.windingNumber z C = 1} = {(lamN : ℂ)} := by
      rw [← LinearPMap.spectrum_spectralPartOnRange hCN]; ext z
      simp only [Set.mem_singleton_iff]
      refine ⟨fun hz_spec ↦ ?_, fun hz_eq ↦ ?_⟩
      · by_contra hne
        have hRNm_eq : RNm = (lamN : ℂ) • (1 : MN →L[ℂ] MN) := by
          ext1 y
          obtain ⟨cy, hcy⟩ := Submodule.mem_span_singleton.mp (by rw [← hMN_span]; exact y.2)
          ext1
          change (RNm y : H) = ((lamN : ℂ) • (1 : MN →L[ℂ] MN) y : H)
          rw [LinearPMap.coe_spectralPartOnRange_apply]
          change R N (y : H) = (lamN : ℂ) • (y : H)
          rw [← hcy, map_smul, hξN_eig, smul_smul, mul_comm, mul_smul]
        rw [spectrum.mem_iff] at hz_spec; apply hz_spec
        change IsUnit (algebraMap ℂ (MN →L[ℂ] MN) z - RNm)
        rw [hRNm_eq, Algebra.algebraMap_eq_smul_one, ← sub_smul]
        exact RingHom.isUnit_map (algebraMap ℂ (MN →L[ℂ] MN)) (Ne.isUnit (sub_ne_zero.mpr hne))
      · subst hz_eq
        exact mem_spectrum_of_eigenvector RNm
          (show (⟨ξN N, ⟨ξ, rfl⟩⟩ : MN) ≠ 0 from fun h0 ↦ hξN_ne (congrArg Subtype.val h0))
          (Subtype.ext (by
            change (RNm ⟨ξN N, ⟨ξ, rfl⟩⟩ : H) = (lamN : ℂ) • ξN N
            rw [LinearPMap.coe_spectralPartOnRange_apply]
            change R N (ξN N) = (lamN : ℂ) • ξN N; exact hξN_eig))
    exact convApproxOp_step_real_zeros hL heven hδ hδ_half N hCN hMN_fin hRN_norm hξN_ne
      hξN_eig hWN_spec
  have hnot_zero_entire : ¬ ∀ z : ℂ, fourierIcc L ξ z = 0 := by
    push Not; exact fourierIcc_ne_zero_of_ne_zero hL hξ_ne
  have hana : AnalyticOnNhd ℂ (fourierIcc L ξ) Set.univ :=
    fun w _ ↦ (differentiable_fourierIcc hL.le ξ).analyticAt w
  have hhalf_plane (S : Set ℂ) (hS_open : IsOpen S) (hS_conn : IsPreconnected S)
      (z₀ : ℂ) (hz₀ : z₀ ∈ S) (hS_im : ∀ z ∈ S, z.im ≠ 0) :
      ∀ z ∈ S, fourierIcc L ξ z ≠ 0 := by
    have hres := TauCeti.hurwitz hS_open hS_conn
      (.of_forall fun N ↦ (differentiable_fourierIcc hL.le (ξN N)).differentiableOn)
      ((tendstoLocallyUniformly_fourierIcc hL.le hξN_tendsto).tendstoLocallyUniformlyOn)
      (hev_zeros.frequently.mono fun N hN z hz h0 ↦ hS_im z hz (hN z h0))
    refine hres.resolve_right fun hall ↦ hnot_zero_entire fun z ↦ ?_
    have hev : ∀ᶠ w in 𝓝 z₀, fourierIcc L ξ w = 0 :=
      Filter.eventually_of_mem (hS_open.mem_nhds hz₀) hall
    exact hana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
      (Set.mem_univ _) (hev.filter_mono nhdsWithin_le_nhds).frequently (Set.mem_univ z)
  have hupper := hhalf_plane {z : ℂ | 0 < z.im} (isOpen_lt continuous_const Complex.continuous_im)
    (Complex.isConnected_of_upperHalfPlane subset_rfl
      (fun z (hz : 0 < z.im) ↦ hz.le)).isPreconnected
    Complex.I (by simp) (fun _ (hz : 0 < _) ↦ hz.ne')
  have hlower := hhalf_plane {z : ℂ | z.im < 0} (isOpen_lt Complex.continuous_im continuous_const)
    (Complex.isConnected_of_lowerHalfPlane subset_rfl
      (fun z (hz : z.im < 0) ↦ hz.le)).isPreconnected
    (-Complex.I) (by simp) (fun _ (hz : _ < 0) ↦ hz.ne)
  intro z hz
  rcases lt_trichotomy z.im 0 with hlt | heq | hgt
  · exact absurd hz (hlower z hlt)
  · exact heq
  · exact absurd hz (hupper z hgt)

/-- **Theorem 3.1** (`Araki-final-oct25.tex`, lines 918–925): let `L > 0` and let
`h` be a real continuous even function on `[-L, L]`. If `lam ∈ ℝ` is a simple eigenvalue of largest
modulus of `(K f)(x) = ∫_0^L h(x - y) f(y) dy` with nonzero eigenvector `ξ ∈ L²([0, L])`, then
every complex zero of `s ↦ ∫_0^L ξ(x) exp(-i s x) dx` lies on `ℝ`. -/
theorem thmtoepcont {L : ℝ} (hL : 0 < L) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc (-L) L)) (heven : ∀ x ∈ Set.Icc (-L) L, h (-x) = h x)
    {lam : ℝ}
    (hmax : ∀ μ ∈ spectrum ℂ (convKernelCLM L h hh), ‖μ‖ ≤ ‖(lam : ℂ)‖)
    (hsimple :
      Module.finrank ℂ (Module.End.eigenspace (convKernelCLM L h hh).toLinearMap (lam : ℂ)) = 1)
    {ξ : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))} (hξ_ne : ξ ≠ 0)
    (hξ_eig : convKernelCLM L h hh ξ = (lam : ℂ) • ξ) :
    ∀ z : ℂ, fourierIcc L ξ z = 0 → z.im = 0 := by
  have hlam_ne : lam ≠ 0 := convKernel_eigenvalue_ne_zero hL hh heven hmax hsimple
  rcases lt_trichotomy lam 0 with hneg | rfl | hpos
  · have hK_neg : convKernelCLM L (-h) hh.neg = -convKernelCLM L h hh := convKernelCLM_neg hh
    have hmax_neg : ∀ μ ∈ spectrum ℂ (convKernelCLM L (-h) hh.neg), ‖μ‖ ≤ ‖((-lam : ℝ) : ℂ)‖ := by
      intro μ hμ; rw [hK_neg] at hμ
      have hneg_mem : -μ ∈ spectrum ℂ (convKernelCLM L h hh) := by
        rw [spectrum.mem_iff, sub_neg_eq_add] at hμ
        rw [spectrum.mem_iff]; intro hu; apply hμ
        have h1 : algebraMap ℂ _ (-μ) - convKernelCLM L h hh =
            -(algebraMap ℂ _ μ + convKernelCLM L h hh) := by rw [map_neg]; abel
        rw [h1] at hu
        exact neg_neg (algebraMap ℂ _ μ + convKernelCLM L h hh) ▸ hu.neg
      simpa using hmax (-μ) hneg_mem
    have heig_neg :
        Module.finrank ℂ (Module.End.eigenspace (convKernelCLM L (-h) hh.neg).toLinearMap
          ((-lam : ℝ) : ℂ)) = 1 := by
      have heq : Module.End.eigenspace (convKernelCLM L (-h) hh.neg).toLinearMap ((-lam : ℝ) : ℂ) =
          Module.End.eigenspace (convKernelCLM L h hh).toLinearMap (lam : ℂ) := by
        ext u; simp only [Module.End.mem_eigenspace_iff, hK_neg]
        change (-convKernelCLM L h hh) u = ((-lam : ℝ) : ℂ) • u ↔
          convKernelCLM L h hh u = (lam : ℂ) • u
        rw [neg_apply, Complex.ofReal_neg, neg_smul, neg_inj]
      rw [heq]; exact hsimple
    have hξ_neg : convKernelCLM L (-h) hh.neg ξ = ((-lam : ℝ) : ℂ) • ξ := by
      rw [hK_neg, neg_apply, hξ_eig, Complex.ofReal_neg, neg_smul]
    exact thmtoepcont_pos hL hh.neg (fun x hx ↦ by simp [heven x hx]) (neg_pos.mpr hneg)
      hmax_neg heig_neg hξ_ne hξ_neg
  · exact absurd rfl hlam_ne
  · exact thmtoepcont_pos hL hh heven hpos hmax hsimple hξ_ne hξ_eig

/-- Zero-extended centered Fourier transform version of **Theorem 3.1**
(line 924): extending `ξ ∈ L²([0, L])` by `0` outside `[0, L]` (and centering to `[-L/2, L/2]`
via `fSigma`), every complex zero of `fourierReal (fSigma L g)` lies in `ℝ`. -/
theorem thmtoepcont_fSigma {L : ℝ} (hL : 0 < L) {h : ℝ → ℝ}
    (hh : ContinuousOn h (Set.Icc (-L) L)) (heven : ∀ x ∈ Set.Icc (-L) L, h (-x) = h x)
    {lam : ℝ}
    (hmax : ∀ μ ∈ spectrum ℂ (convKernelCLM L h hh), ‖μ‖ ≤ ‖(lam : ℂ)‖)
    (hsimple :
      Module.finrank ℂ (Module.End.eigenspace (convKernelCLM L h hh).toLinearMap (lam : ℂ)) = 1)
    {ξ : Lp ℂ 2 (volume.restrict (Set.Icc 0 L))} (hξ_ne : ξ ≠ 0)
    (hξ_eig : convKernelCLM L h hh ξ = (lam : ℂ) • ξ)
    {g : ℝ → ℂ} (hg : g =ᵐ[volume.restrict (Set.Icc 0 L)] (ξ : ℝ → ℂ)) :
    ∀ z : ℂ, fourierReal (fSigma L g) z = 0 → z.im = 0 := by
  intro z hz
  rw [fourierReal_fSigma_eq_intervalIntegral hL g z, intervalIntegral.integral_of_le hL.le,
    ← MeasureTheory.integral_Icc_eq_integral_Ioc] at hz
  have hcongr : ∫ x in Set.Icc 0 L, g x * Complex.exp (-Complex.I * z * x) = fourierIcc L ξ z := by
    rw [fourierIcc_def]; refine integral_congr_ae ?_; filter_upwards [hg] with x hx; rw [hx]
  rw [hcongr, mul_eq_zero] at hz
  exact thmtoepcont hL hh heven hmax hsimple hξ_ne hξ_eig z
    (hz.resolve_left (Complex.exp_ne_zero _))

end TheoremToepCont

/-! ### Part 4: Positive and Sharpness Witnesses -/

section Witnesses

/-- **Positive witness (`L = 1`, `h ≡ 1`, `lam = 1`).** The rank-1 constant kernel `h(x) = 1` on
`[-1, 1]` has simple largest-modulus eigenvalue `1` with constant eigenvector `ξ = 1_{[0, 1]}`,
and every complex zero of `fourierIcc 1 ξ` is real (specifically `2π n`, `n ∈ ℤ \ {0}`). -/
theorem constantKernel_one_thmtoepcont_witness :
    let h : ℝ → ℝ := fun _ ↦ 1
    have hh : ContinuousOn h (Set.Icc (-1) 1) := continuousOn_const
    let ξ : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := basisULp 1 0
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, h (-x) = h x) ∧
      (∀ μ ∈ spectrum ℂ (convKernelCLM 1 h hh), ‖μ‖ ≤ ‖(1 : ℂ)‖) ∧
      Module.finrank ℂ (Module.End.eigenspace (convKernelCLM 1 h hh).toLinearMap 1) = 1 ∧
      ξ ≠ 0 ∧ convKernelCLM 1 h hh ξ = (1 : ℂ) • ξ ∧
      ∀ z : ℂ, fourierIcc 1 ξ z = 0 → z.im = 0 := by
  intro h hh ξ
  have hξ_coe : (ξ : ℝ → ℂ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun _ ↦ (1 : ℂ) := by
    filter_upwards [coeFn_basisULp 1 0, ae_restrict_mem measurableSet_Icc] with x hbx hx
    rw [hbx, basisU_of_mem 0 hx]; simp
  have hK_apply (u : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) :
      convKernelCLM 1 h hh u = ⟪ξ, u⟫_ℂ • ξ := by
    rw [convKernelCLM_eq_iff hh]
    filter_upwards [Lp.coeFn_smul ⟪ξ, u⟫_ℂ ξ, hξ_coe] with x hx_smul hx_1
    rw [hx_smul, Pi.smul_apply, smul_eq_mul, hx_1, mul_one, L2.inner_def]
    refine integral_congr_ae ?_; filter_upwards [hξ_coe] with y hy; simp [h, hy]
  have hξ_ne : ξ ≠ 0 := (orthonormal_basisULp zero_lt_one).ne_zero 0
  have hξ_norm : ‖ξ‖ = 1 := (orthonormal_basisULp zero_lt_one).norm_eq_one 0
  have hKξ : convKernelCLM 1 h hh ξ = (1 : ℂ) • ξ := by
    rw [hK_apply ξ, inner_self_eq_norm_sq_to_K, hξ_norm]; simp
  have hmax : ∀ μ ∈ spectrum ℂ (convKernelCLM 1 h hh), ‖μ‖ ≤ ‖(1 : ℂ)‖ := by
    intro μ hμ
    have hK_norm : ‖convKernelCLM 1 h hh‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ ?_
      rw [hK_apply u, norm_smul, hξ_norm, mul_one, one_mul]
      exact (norm_inner_le_norm ξ u).trans_eq (by rw [hξ_norm, one_mul])
    have : Nontrivial (Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) := ⟨⟨ξ, 0, hξ_ne⟩⟩
    exact (spectrum.norm_le_norm_of_mem hμ).trans (hK_norm.trans_eq (by simp))
  have hsimple :
      Module.finrank ℂ (Module.End.eigenspace (convKernelCLM 1 h hh).toLinearMap 1) = 1 := by
    have heq : Module.End.eigenspace (convKernelCLM 1 h hh).toLinearMap 1 =
        Submodule.span ℂ {ξ} := by
      apply le_antisymm
      · intro u hu; rw [Module.End.mem_eigenspace_iff, one_smul] at hu
        have hu' : convKernelCLM 1 h hh u = u := hu
        rw [← hu', hK_apply u]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton ξ))
      · rw [Submodule.span_singleton_le_iff_mem, Module.End.mem_eigenspace_iff, one_smul]
        simpa using hKξ
    rw [heq, finrank_span_singleton hξ_ne]
  exact ⟨fun _ _ ↦ rfl, hmax, hsimple, hξ_ne, hKξ,
    thmtoepcont zero_lt_one hh (fun _ _ ↦ rfl) hmax hsimple hξ_ne hKξ⟩

/-- **Sharpness witness (`L = 1`, `h ≡ 0`).** Dropping simplicity of the largest-modulus
eigenvalue breaks `thmtoepcont`: for `h ≡ 0`, `K = 0` has infinite-dimensional `0`-eigenspace, and
`ξ = U_0 + i U_1` satisfies `K ξ = 0 • ξ`, `ξ ≠ 0`, while `fourierIcc 1 ξ (π (1 - i)) = 0` with
`(π (1 - i)).im = -π ≠ 0`. -/
theorem zeroKernel_not_thmtoepcont_witness :
    let h : ℝ → ℝ := fun _ ↦ 0
    have hh : ContinuousOn h (Set.Icc (-1) 1) := continuousOn_const
    let ξ : Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
      basisULp 1 0 + Complex.I • basisULp 1 1
    let z₀ : ℂ := Real.pi * (1 - Complex.I)
    (∀ x ∈ Set.Icc (-1 : ℝ) 1, h (-x) = h x) ∧
      (∀ μ ∈ spectrum ℂ (convKernelCLM 1 h hh), ‖μ‖ ≤ ‖(0 : ℂ)‖) ∧
      ξ ≠ 0 ∧ convKernelCLM 1 h hh ξ = (0 : ℂ) • ξ ∧
      fourierIcc 1 ξ z₀ = 0 ∧ z₀.im ≠ 0 := by
  intro h hh ξ z₀
  have hK0 : convKernelCLM 1 h hh = 0 := by
    rw [← norm_eq_zero]; refine le_antisymm ?_ (norm_nonneg _)
    refine ContinuousLinearMap.opNorm_le_bound _ le_rfl fun u ↦ ?_
    rw [zero_mul, norm_le_zero_iff, convKernelCLM_eq_iff hh]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))] with x hx
    rw [hx]; simp [h]
  have hξ_ne : ξ ≠ 0 := by
    intro h0
    let v : Fin 2 → Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1)) := ![basisULp 1 0, basisULp 1 1]
    have hv_orth : Orthonormal ℂ v := by
      have horth := orthonormal_iff_ite.mp (orthonormal_basisULp zero_lt_one)
      rw [orthonormal_iff_ite]; intro i j
      fin_cases i <;> fin_cases j
      · exact horth 0 0
      · exact horth 0 1
      · exact horth 1 0
      · exact horth 1 1
    have hcoeff := Fintype.linearIndependent_iff.mp hv_orth.linearIndependent
      (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else Complex.I)
      (by simpa [Fin.sum_univ_two, v, ξ] using h0)
    simpa using hcoeff 0
  have hz₀_im : z₀.im ≠ 0 := by simp [z₀, Real.pi_ne_zero]
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ hz₀_im (by simp [h0])
  have hgrid_ne : ∀ n : ℤ, z₀ ≠ 2 * Real.pi * n := fun n heq ↦ hz₀_im (by rw [heq]; simp)
  have hfour (n : ℤ) : fourierIcc 1 (basisULp 1 n) z₀ =
      2 * Complex.exp (-Complex.I * z₀ / 2) * Complex.sin (z₀ / 2) / (z₀ - 2 * Real.pi * n) := by
    rw [fourierIcc_def, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    have hcongr : ∫ x in (0 : ℝ)..1, (basisULp 1 n) x * Complex.exp (-Complex.I * z₀ * x) =
        ∫ x in (0 : ℝ)..1, Complex.exp (2 * Real.pi * Complex.I * n * x / 1) *
          Complex.exp (-Complex.I * z₀ * x) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [ae_imp_of_ae_restrict (coeFn_basisULp 1 n)] with x hbx hx
      rw [Set.uIoc_of_le zero_le_one] at hx
      rw [hbx (Set.Ioc_subset_Icc_self hx), basisU_of_mem n (Set.Ioc_subset_Icc_self hx)]; simp
    rw [hcongr]
    simpa using intervalIntegral_exp_fourier_ne zero_lt_one n (by simpa using hgrid_ne n)
  have hf0 : fourierIcc 1 ξ z₀ = 0 := by
    dsimp only [ξ]
    rw [fourierIcc_add, fourierIcc_smul, hfour 0, hfour 1]
    simp only [Int.cast_zero, mul_zero, sub_zero, Int.cast_one, mul_one]
    have hden2 : z₀ - 2 * Real.pi ≠ 0 := sub_ne_zero.mpr (by simpa using hgrid_ne 1)
    have hnum : (z₀ - 2 * Real.pi) + Complex.I * z₀ = 0 := by
      calc (Real.pi : ℂ) * (1 - Complex.I) - 2 * Real.pi + Complex.I * (Real.pi * (1 - Complex.I))
          = (Real.pi : ℂ) * (-1 - Complex.I ^ 2) := by ring
        _ = (Real.pi : ℂ) * (-1 - (-1)) := by rw [Complex.I_sq]
        _ = 0 := by ring
    calc 2 * Complex.exp (-Complex.I * z₀ / 2) * Complex.sin (z₀ / 2) / z₀ +
          Complex.I * (2 * Complex.exp (-Complex.I * z₀ / 2) * Complex.sin (z₀ / 2) /
            (z₀ - 2 * Real.pi))
        = (2 * Complex.exp (-Complex.I * z₀ / 2) * Complex.sin (z₀ / 2)) *
            (((z₀ - 2 * Real.pi) + Complex.I * z₀) / (z₀ * (z₀ - 2 * Real.pi))) := by
          field_simp [hz₀_ne, hden2]
      _ = 0 := by rw [hnum, zero_div, mul_zero]
  have : Nontrivial (Lp ℂ 2 (volume.restrict (Set.Icc (0 : ℝ) 1))) := ⟨⟨ξ, 0, hξ_ne⟩⟩
  refine ⟨fun _ _ ↦ rfl, fun μ hμ ↦ ?_, hξ_ne, by simp [hK0], hf0, hz₀_im⟩
  rw [hK0, spectrum.zero_eq, Set.mem_singleton_iff] at hμ; simp [hμ]

end Witnesses

end Papers.arxiv_2511_23257
