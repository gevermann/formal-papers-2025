module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michał Balcerek, Adrian Pacheco-Pozo,
   Agnieszka Wyłomańska, Krzysztof Burnecki, Diego Krapf, "Two-dimensional fractional Brownian
   motion: Analysis in time and frequency domains", arXiv:2509.07537,
   https://arxiv.org/abs/2509.07537, DOI: https://doi.org/10.1088/1751-8121/ae59d1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07537.Kernels
public import Papers.arxiv_2509_07537.SpectralParams
public import PaperLib.Analysis.Fourier.BochnerPlancherel

import PaperLib.Analysis.SpecialFunctions.MultipleFresnel.WeberAsymptotics
import TauCeti.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Complexification, Damped Laplace–Fourier Transform, and Plancherel Identities for 2D fBm

This module complexifies real `L²(ℝ)` moving-average kernels, computes the Bochner–Fourier
transform of the exponentially damped causal kernel `exp (ε * x) * f_+(x; t, β)` (`ε > 0`) via
the complex Laplace–Gamma integral, passes to the `L²(ℝ)` limit `ε → 0⁺` to identify the explicit
Bochner–Plancherel transforms of `f_+`, `f_-`, `f_+ - f_-`, and `f_+ + f_-`, and establishes the
Parseval inner-product formulas used for covariance and variance evaluations under standard Lean
axioms.

## Main declarations

* `toComplexLp`, `coeFn_toComplexLp`, `inner_toComplexLp_eq`, `norm_toComplexLp`: isometric
  complexification `Lp ℝ 2 volume →ₗᵢ[ℝ] Lp ℂ 2 volume`.
* `fPlusDamped`, `integrable_fPlusDamped`, `memLp_fPlusDamped`, `tendsto_toLp_fPlusDamped`,
  `bochnerFourier_fPlusDamped`: exponentially damped causal kernel, its `L¹ ∩ L²` properties,
  `L²` convergence as `ε → 0⁺`, and exact Bochner–Fourier transform.
* `fPlusFourier`, `fMinusFourier`, `wbDiffFourier`, `wbSumFourier`, `memLp_fPlusFourier`,
  `memLp_fMinusFourier`, `memLp_wbDiffFourier`, `memLp_wbSumFourier`,
  `bochnerPlancherel_fPlusLp`, `bochnerPlancherel_fMinusLp`, `bochnerPlancherel_wbDiffKernelLp`,
  `bochnerPlancherel_wbSumKernelLp`: explicit spectral kernels and `L²(ℝ)` Bochner–Plancherel
  identifications.
* `inner_real_eq_integral_fourier`, `inner_fPlusLp_eq_integral_fourier`,
  `inner_wbDiffKernelLp_eq_integral_fourier`: Parseval inner-product formulas in Fourier space.
-/

public section

namespace Papers.arxiv_2509_07537

open MeasureTheory Set Filter
open scoped InnerProductSpace Topology

/-! ### Complexification of Real `L²(ℝ)` Kernels -/

/-- Real-linear isometric embedding `Lp ℝ 2 volume →ₗᵢ[ℝ] Lp ℂ 2 volume` induced by
`Complex.ofRealCLM`. -/
noncomputable def toComplexLp :
    Lp ℝ 2 (volume : Measure ℝ) →ₗᵢ[ℝ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun f := Complex.ofRealCLM.compLp f
  map_add' f g := (Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ)).map_add f g
  map_smul' c f := (Complex.ofRealCLM.compLpL 2 (volume : Measure ℝ)).map_smul c f
  norm_map' f := by
    change ‖Complex.ofRealCLM.compLp f‖ = ‖f‖
    rw [Lp.norm_def, Lp.norm_def]
    congr 1
    refine eLpNorm_congr_norm_ae (Lp.aestronglyMeasurable _) (Lp.aestronglyMeasurable _) ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with x hx
    simp [hx]

theorem toComplexLp_def (f : Lp ℝ 2 (volume : Measure ℝ)) :
    toComplexLp f = Complex.ofRealCLM.compLp f := by rfl

theorem coeFn_toComplexLp (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (toComplexLp f : ℝ → ℂ) =ᵐ[volume] fun x ↦ (f x : ℂ) := by
  rw [toComplexLp_def]
  filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with x hx
  rw [hx, Complex.ofRealCLM_apply]

theorem toComplexLp_toLp {f : ℝ → ℝ} (hf : MemLp f 2 (volume : Measure ℝ)) :
    toComplexLp (hf.toLp f) = hf.ofReal.toLp (fun x ↦ (f x : ℂ)) := by
  ext1
  filter_upwards [coeFn_toComplexLp (hf.toLp f), hf.coeFn_toLp,
    MemLp.coeFn_toLp (μ := (volume : Measure ℝ)) (hf := hf.ofReal)
      (f := fun x ↦ (f x : ℂ))] with x h1 h2 h3
  rw [h1, h2, h3]
theorem norm_toComplexLp (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖toComplexLp f‖ = ‖f‖ :=
  toComplexLp.norm_map f

theorem inner_toComplexLp_eq (f g : Lp ℝ 2 (volume : Measure ℝ)) :
    ⟪toComplexLp f, toComplexLp g⟫_ℂ = (⟪f, g⟫_ℝ : ℂ) := by
  rw [L2.inner_def, L2.inner_def]
  change _ = Complex.ofRealCLM (∫ x : ℝ, ⟪f x, g x⟫_ℝ)
  rw [← Complex.ofRealCLM.integral_comp_comm (L2.integrable_inner f g)]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_toComplexLp f, coeFn_toComplexLp g] with x hx hy
  simp [hx, hy, RCLike.inner_apply, Complex.ofRealCLM_apply]

private theorem lp_complex_norm_sq_eq_integral (g : Lp ℂ 2 (volume : Measure ℝ)) :
    ‖g‖ ^ 2 = ∫ x : ℝ, ‖g x‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ), L2.inner_def, RCLike.re_to_complex]
  change Complex.reCLM (∫ x : ℝ, ⟪g x, g x⟫_ℂ) = _
  rw [← Complex.reCLM.integral_comp_comm (L2.integrable_inner g g)]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [Complex.reCLM_apply, ← Complex.ofReal_pow])

private theorem tendsto_of_norm_sq_tendsto_zero {α : Type*} [NormedAddCommGroup α]
    {l : Filter ℝ} {F : ℝ → α} {x : α} (hsq : Tendsto (fun ε ↦ ‖F ε - x‖ ^ 2) l (𝓝 0)) :
    Tendsto F l (𝓝 x) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun ε ↦ by dsimp only [Function.comp_apply]; rw [Real.sqrt_sq (norm_nonneg _)]

/-! ### Exponentially Damped Causal Kernel and Its Bochner–Fourier Transform -/

/-- Exponentially damped causal moving-average kernel `exp (ε * x) * f_+(x; t, β)`. -/
noncomputable def fPlusDamped (ε x t β : ℝ) : ℝ :=
  Real.exp (ε * x) * fPlus x t β

theorem fPlusDamped_def (ε x t β : ℝ) :
    fPlusDamped ε x t β = Real.exp (ε * x) * fPlus x t β := by rfl

theorem measurable_fPlusDamped (ε t β : ℝ) :
    Measurable (fun x : ℝ ↦ fPlusDamped ε x t β) :=
  (continuous_const.mul continuous_id).measurable.exp.mul (measurable_fPlus t β)

private theorem integrable_exp_mul_posPow {ε : ℝ} (hε : 0 < ε) {β : ℝ} (hβ : -1 < β) (a : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (ε * x) * posPow (a - x) β) volume := by
  have hG : IntegrableOn (fun u : ℝ ↦ u ^ β * Real.exp (-u)) (Ioi 0) volume :=
    (Real.GammaIntegral_convergent (s := β + 1) (by linarith)).congr_fun
      (fun u _ ↦ by dsimp only; rw [add_sub_cancel_right, mul_comm]) measurableSet_Ioi
  have hcomp : IntegrableOn (fun u : ℝ ↦ (ε * u) ^ β * Real.exp (-(ε * u))) (Ioi 0) volume :=
    (integrableOn_Ioi_comp_mul_left_iff (fun u : ℝ ↦ u ^ β * Real.exp (-u)) 0 hε).mpr
      (by simpa using hG)
  have hIoi : IntegrableOn (fun u : ℝ ↦ Real.exp (ε * (a - u)) * posPow u β) (Ioi 0) volume := by
    refine IntegrableOn.congr_fun ((hcomp.const_mul (Real.exp (ε * a))).const_mul (ε ^ (-β)))
      (fun u hu ↦ ?_) measurableSet_Ioi
    rw [mem_Ioi] at hu
    have h1 : ε ^ (-β) * (ε ^ β * u ^ β) = u ^ β := by
      rw [← mul_assoc, ← Real.rpow_add hε, neg_add_cancel, Real.rpow_zero, one_mul]
    have h2 : Real.exp (ε * a) * Real.exp (-(ε * u)) = Real.exp (ε * (a - u)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc ε ^ (-β) * (Real.exp (ε * a) * ((ε * u) ^ β * Real.exp (-(ε * u))))
        = Real.exp (ε * a) * Real.exp (-(ε * u)) * (ε ^ (-β) * (ε ^ β * u ^ β)) := by
          rw [Real.mul_rpow hε.le hu.le]; ring
      _ = Real.exp (ε * (a - u)) * posPow u β := by rw [h1, h2, posPow_of_pos hu]
  have hInd : Integrable (fun u : ℝ ↦ Real.exp (ε * (a - u)) * posPow u β) volume :=
    (hIoi.integrable_indicator measurableSet_Ioi).congr (.of_forall fun u ↦ by
      dsimp only; by_cases hu : u ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem hu]
      · rw [Set.indicator_of_notMem hu, posPow_of_nonpos (not_lt.mp hu), mul_zero])
  simpa [sub_sub_cancel] using hInd.comp_sub_left a

theorem integrable_fPlusDamped_real {ε : ℝ} (hε : 0 < ε) {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) :
    Integrable (fun x : ℝ ↦ fPlusDamped ε x t β) volume := by
  have hβ_gt : -1 < β := by linarith [(abs_lt.mp hβ).1]
  have hsub : (fun x : ℝ ↦ fPlusDamped ε x t β) =
      fun x ↦ Real.exp (ε * x) * posPow (t - x) β - Real.exp (ε * x) * posPow (0 - x) β := by
    ext x; rw [fPlusDamped_def, fPlus_def, zero_sub, mul_sub]
  rw [hsub]
  exact (integrable_exp_mul_posPow hε hβ_gt t).sub (integrable_exp_mul_posPow hε hβ_gt 0)

theorem integrable_fPlusDamped {ε : ℝ} (hε : 0 < ε) {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) :
    Integrable (fun x : ℝ ↦ (fPlusDamped ε x t β : ℂ)) volume :=
  (integrable_fPlusDamped_real hε hβ t).ofReal

theorem memLp_fPlusDamped {ε : ℝ} (hε : 0 < ε) {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) :
    MemLp (fun x : ℝ ↦ (fPlusDamped ε x t β : ℂ)) 2 volume := by
  refine MemLp.ofReal (((memLp_fPlus hβ t).norm.const_mul (Real.exp (ε * max t 0))).mono'
    (measurable_fPlusDamped ε t β).aestronglyMeasurable (.of_forall fun x ↦ ?_))
  change |Real.exp (ε * x) * fPlus x t β| ≤ Real.exp (ε * max t 0) * |fPlus x t β|
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  rcases le_or_gt x (max t 0) with hx | hx
  · exact mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hε.le)) (abs_nonneg _)
  · rw [fPlus_def, posPow_of_nonpos (by linarith [le_max_left t 0]),
      posPow_of_nonpos (by linarith [le_max_right t 0]), sub_zero, abs_zero, mul_zero, mul_zero]

theorem tendsto_toLp_fPlusDamped {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) :
    Tendsto (fun ε : ℝ ↦ if hε : 0 < ε then
        (memLp_fPlusDamped hε hβ t).toLp (fun x ↦ (fPlusDamped ε x t β : ℂ)) else 0)
      (𝓝[>] (0 : ℝ)) (𝓝 (toComplexLp (fPlusLp β hβ t))) := by
  refine tendsto_of_norm_sq_tendsto_zero ?_
  have hEq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      ‖(if hε : 0 < ε then
          (memLp_fPlusDamped hε hβ t).toLp (fun x ↦ (fPlusDamped ε x t β : ℂ)) else 0) -
          toComplexLp (fPlusLp β hβ t)‖ ^ 2 =
        ∫ x : ℝ, (Real.exp (ε * x) - 1) ^ 2 * (fPlus x t β) ^ 2 := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    split_ifs; rw [lp_complex_norm_sq_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub
        ((memLp_fPlusDamped hε hβ t).toLp (fun x ↦ (fPlusDamped ε x t β : ℂ)))
        (toComplexLp (fPlusLp β hβ t)),
      (memLp_fPlusDamped hε hβ t).coeFn_toLp, coeFn_toComplexLp (fPlusLp β hβ t),
      coeFn_fPlusLp hβ t] with x hsub h1 h2 h3
    rw [hsub, Pi.sub_apply, h1, h2, h3, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, fPlusDamped_def, show Real.exp (ε * x) * fPlus x t β - fPlus x t β =
        (Real.exp (ε * x) - 1) * fPlus x t β by ring, mul_pow]
  refine Tendsto.congr' (EventuallyEq.symm hEq) ?_
  have hbound_int : Integrable (fun x : ℝ ↦ (Real.exp (max t 0)) ^ 2 * (fPlus x t β) ^ 2)
      volume :=
    ((memLp_two_iff_integrable_sq (measurable_fPlus t β).aestronglyMeasurable).mp
      (memLp_fPlus hβ t)).const_mul _
  have h_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      AEStronglyMeasurable (fun x : ℝ ↦ (Real.exp (ε * x) - 1) ^ 2 * (fPlus x t β) ^ 2) volume :=
    .of_forall fun ε ↦ ((((continuous_const.mul continuous_id).measurable.exp.sub
      measurable_const).pow_const 2).mul ((measurable_fPlus t β).pow_const 2)).aestronglyMeasurable
  have h_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ x ∂volume,
      ‖(Real.exp (ε * x) - 1) ^ 2 * (fPlus x t β) ^ 2‖ ≤
        (Real.exp (max t 0)) ^ 2 * (fPlus x t β) ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    rcases le_or_gt x (max t 0) with hx | hx
    · refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← sq_abs (Real.exp (ε * x) - 1), ← sq_abs (Real.exp (max t 0))]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      rw [abs_of_pos (Real.exp_pos _), abs_le]
      have hle_exp : Real.exp (ε * x) ≤ Real.exp (max t 0) := by
        rcases le_or_gt x 0 with hx0 | hx0
        · exact (Real.exp_le_one_iff.mpr (by nlinarith [hε.1])).trans
            (Real.one_le_exp (le_max_right t 0))
        · exact Real.exp_le_exp.mpr (by nlinarith [hε.2])
      constructor <;> linarith [Real.exp_pos (ε * x), Real.one_le_exp (le_max_right t 0)]
    · rw [fPlus_def, posPow_of_nonpos (by linarith [le_max_left t 0]),
        posPow_of_nonpos (by linarith [le_max_right t 0]), sub_zero, zero_pow two_ne_zero,
        mul_zero, mul_zero]
  have h_lim : ∀ᵐ x ∂volume, Tendsto (fun ε : ℝ ↦ (Real.exp (ε * x) - 1) ^ 2 * (fPlus x t β) ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := .of_forall fun x ↦ by
    have hc : Continuous (fun ε : ℝ ↦ (Real.exp (ε * x) - 1) ^ 2 * (fPlus x t β) ^ 2) := by
      fun_prop
    simpa using (hc.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  simpa using tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ ↦ (Real.exp (max t 0)) ^ 2 * (fPlus x t β) ^ 2)
    h_meas h_bound hbound_int h_lim

private theorem integral_exp_mul_posPow_fourier {ε : ℝ} (hε : 0 < ε) {β : ℝ} (hβ : -1 < β)
    (a ξ : ℝ) :
    ∫ x : ℝ, Complex.exp (-(x * ξ : ℂ) * Complex.I) *
        ((Real.exp (ε * x) * posPow (a - x) β : ℝ) : ℂ) =
      Complex.exp (((ε : ℂ) - Complex.I * (ξ : ℂ)) * (a : ℂ)) *
        (((ε : ℂ) - Complex.I * (ξ : ℂ)) ^ (-(β + 1 : ℂ)) * (Real.Gamma (β + 1) : ℂ)) := by
  let c : ℂ := (ε : ℂ) - Complex.I * (ξ : ℂ)
  let F : ℝ → ℂ := fun u ↦ (Ioi (0 : ℝ)).indicator (fun y ↦ Complex.exp (c * (a : ℂ)) *
    ((y : ℂ) ^ (((β + 1 : ℂ)) - 1) * Complex.exp (-c * (y : ℂ)))) u
  have hrew : (fun x : ℝ ↦ Complex.exp (-(x * ξ : ℂ) * Complex.I) *
      ((Real.exp (ε * x) * posPow (a - x) β : ℝ) : ℂ)) = fun x ↦ F (a - x) := by
    ext x; dsimp only [F]
    by_cases hx : a - x ∈ Ioi (0 : ℝ)
    · rw [Set.indicator_of_mem hx, mem_Ioi] at *
      rw [posPow_of_pos hx, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_cpow hx.le]
      have hexp : Complex.exp (-(x * ξ : ℂ) * Complex.I) * Complex.exp ((ε * x : ℝ) : ℂ) =
          Complex.exp (c * (a : ℂ)) * Complex.exp (-c * ((a - x : ℝ) : ℂ)) := by
        rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; dsimp only [c]; push_cast; ring
      rw [show ((a - x : ℝ) : ℂ) ^ (β : ℂ) = ((a - x : ℝ) : ℂ) ^ (((β + 1 : ℂ)) - 1) by
        congr 1; ring, ← mul_assoc, hexp]; ring
    · rw [Set.indicator_of_notMem hx, posPow_of_nonpos (not_lt.mp hx)]; simp
  rw [hrew, integral_sub_left_eq_self F volume a]
  dsimp only [F]
  rw [integral_indicator measurableSet_Ioi, integral_const_mul,
    Complex.integral_Ioi_cpow_mul_exp_neg_mul (by simp; linarith) (by simp [c, hε]),
    ← Complex.Gamma_ofReal (β + 1)]
  congr 2; push_cast; rfl

theorem bochnerFourier_fPlusDamped {ε : ℝ} (hε : 0 < ε) {β : ℝ} (hβ : |β| < 1 / 2) (t ξ : ℝ) :
    bochnerFourier (fun x : ℝ ↦ (fPlusDamped ε x t β : ℂ)) ξ =
      (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.Gamma (β + 1) : ℝ) : ℂ) *
        (Complex.exp (((ε : ℂ) - Complex.I * (ξ : ℂ)) * (t : ℂ)) - 1) *
        ((ε : ℂ) - Complex.I * (ξ : ℂ)) ^ (-(β + 1 : ℂ)) := by
  have hβ_gt : -1 < β := by linarith [(abs_lt.mp hβ).1]
  have hint_term : ∀ a : ℝ, Integrable (fun x : ℝ ↦
      Complex.exp (-(x * ξ : ℂ) * Complex.I) *
        ((Real.exp (ε * x) * posPow (a - x) β : ℝ) : ℂ)) volume := fun a ↦ by
    refine ((integrable_exp_mul_posPow hε hβ_gt a).ofReal (𝕜 := ℂ)).mono ?_ (.of_forall fun x ↦ ?_)
    · have hp : Measurable (fun x : ℝ ↦ posPow (a - x) β) := by
        have h : (fun x : ℝ ↦ posPow (a - x) β) =
            fun x ↦ if a - x ∈ Ioi (0 : ℝ) then (a - x) ^ β else 0 := by ext x; rw [posPow_def]; rfl
        rw [h]; exact Measurable.ite ((measurable_const.sub measurable_id) measurableSet_Ioi)
          ((measurable_const.sub measurable_id).pow_const β) measurable_const
      exact ((by fun_prop : Measurable fun x : ℝ ↦ Complex.exp (-(x * ξ : ℂ) * Complex.I)).mul
        (Complex.continuous_ofReal.measurable.comp
          ((continuous_const.mul continuous_id).measurable.exp.mul hp))).aestronglyMeasurable
    · rw [norm_mul, Complex.norm_exp, show (-(x * ξ : ℂ) * Complex.I).re = 0 by simp,
        Real.exp_zero, one_mul]
      exact le_rfl
  rw [bochnerFourier_def, Module.finrank_self ℝ]
  have hsplit : (∫ x : ℝ, Complex.exp (-(⟪x, ξ⟫_ℝ : ℂ) * Complex.I) •
        (fPlusDamped ε x t β : ℂ)) =
      (∫ x : ℝ, Complex.exp (-(x * ξ : ℂ) * Complex.I) *
        ((Real.exp (ε * x) * posPow (t - x) β : ℝ) : ℂ)) -
      (∫ x : ℝ, Complex.exp (-(x * ξ : ℂ) * Complex.I) *
        ((Real.exp (ε * x) * posPow (0 - x) β : ℝ) : ℂ)) := by
    rw [← integral_sub (hint_term t) (hint_term 0)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only; rw [RCLike.inner_apply, conj_trivial, smul_eq_mul, fPlusDamped_def, fPlus_def,
      show posPow (0 - x) β = posPow (-x) β by rw [zero_sub]]
    push_cast; ring_nf
  rw [hsplit, integral_exp_mul_posPow_fourier hε hβ_gt t ξ,
    integral_exp_mul_posPow_fourier hε hβ_gt 0 ξ, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, Complex.real_smul, show (-((1 : ℕ) : ℝ) / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num]
  push_cast; ring_nf

/-! ### Explicit Bochner–Plancherel Transforms in `Lp ℂ 2 volume` -/

/-- Spectral kernel of `f_+`, vanishing at `ξ = 0`. -/
noncomputable def fPlusFourier (t β ξ : ℝ) : ℂ :=
  if ξ = 0 then 0 else
    (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.Gamma (β + 1) : ℝ) : ℂ) *
      ((Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) - 1) / (-Complex.I * (ξ : ℂ))) *
      ((|ξ| ^ (-β) : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((Real.sign ξ * β * Real.pi / 2 : ℝ) : ℂ))

/-- Spectral kernel of `f_-`, vanishing at `ξ = 0`. -/
noncomputable def fMinusFourier (t β ξ : ℝ) : ℂ :=
  if ξ = 0 then 0 else
    -(((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.Gamma (β + 1) : ℝ) : ℂ) *
      ((Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) - 1) / (-Complex.I * (ξ : ℂ))) *
      ((|ξ| ^ (-β) : ℝ) : ℂ) *
      Complex.exp (-Complex.I * ((Real.sign ξ * β * Real.pi / 2 : ℝ) : ℂ))

/-- Spectral kernel of the well-balanced difference kernel `f_+ - f_-`, vanishing at `ξ = 0`. -/
noncomputable def wbDiffFourier (t β ξ : ℝ) : ℂ :=
  if ξ = 0 then 0 else
    (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.Gamma (β + 1) : ℝ) : ℂ) *
      ((Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) - 1) / (-Complex.I * (ξ : ℂ))) *
      ((|ξ| ^ (-β) : ℝ) : ℂ) * ((2 * Real.cos (Real.pi * β / 2) : ℝ) : ℂ)

/-- Spectral kernel of the well-balanced literal sum kernel `f_+ + f_-`, vanishing at `ξ = 0`. -/
noncomputable def wbSumFourier (t β ξ : ℝ) : ℂ :=
  if ξ = 0 then 0 else
    (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.Gamma (β + 1) : ℝ) : ℂ) *
      ((Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) - 1) / (-Complex.I * (ξ : ℂ))) *
      ((|ξ| ^ (-β) : ℝ) : ℂ) *
      (2 * Complex.I * ((Real.sign ξ * Real.sin (Real.pi * β / 2) : ℝ) : ℂ))

theorem fPlusFourier_def (t β ξ : ℝ) :
    fPlusFourier t β ξ = if ξ = 0 then 0 else
      (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.Gamma (β + 1) : ℝ) : ℂ) *
        ((Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) - 1) / (-Complex.I * (ξ : ℂ))) *
        ((|ξ| ^ (-β) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.sign ξ * β * Real.pi / 2 : ℝ) : ℂ)) := by rfl

theorem fMinusFourier_def (t β ξ : ℝ) :
    fMinusFourier t β ξ = if ξ = 0 then 0 else
      -(((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.Gamma (β + 1) : ℝ) : ℂ) *
        ((Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) - 1) / (-Complex.I * (ξ : ℂ))) *
        ((|ξ| ^ (-β) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.sign ξ * β * Real.pi / 2 : ℝ) : ℂ)) := by rfl

theorem wbDiffFourier_def (t β ξ : ℝ) :
    wbDiffFourier t β ξ = if ξ = 0 then 0 else
      (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.Gamma (β + 1) : ℝ) : ℂ) *
        ((Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) - 1) / (-Complex.I * (ξ : ℂ))) *
        ((|ξ| ^ (-β) : ℝ) : ℂ) * ((2 * Real.cos (Real.pi * β / 2) : ℝ) : ℂ) := by rfl

theorem wbSumFourier_def (t β ξ : ℝ) :
    wbSumFourier t β ξ = if ξ = 0 then 0 else
      (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.Gamma (β + 1) : ℝ) : ℂ) *
        ((Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) - 1) / (-Complex.I * (ξ : ℂ))) *
        ((|ξ| ^ (-β) : ℝ) : ℂ) *
        (2 * Complex.I * ((Real.sign ξ * Real.sin (Real.pi * β / 2) : ℝ) : ℂ)) := by rfl

@[simp] theorem fPlusFourier_zero_freq (t β : ℝ) : fPlusFourier t β 0 = 0 := by
  rw [fPlusFourier_def]; simp
@[simp] theorem fMinusFourier_zero_freq (t β : ℝ) : fMinusFourier t β 0 = 0 := by
  rw [fMinusFourier_def]; simp
@[simp] theorem wbDiffFourier_zero_freq (t β : ℝ) : wbDiffFourier t β 0 = 0 := by
  rw [wbDiffFourier_def]; simp
@[simp] theorem wbSumFourier_zero_freq (t β : ℝ) : wbSumFourier t β 0 = 0 := by
  rw [wbSumFourier_def]; simp
@[simp] theorem fPlusFourier_zero_time (β ξ : ℝ) : fPlusFourier 0 β ξ = 0 := by
  rw [fPlusFourier_def]; split_ifs <;> simp
@[simp] theorem fMinusFourier_zero_time (β ξ : ℝ) : fMinusFourier 0 β ξ = 0 := by
  rw [fMinusFourier_def]; split_ifs <;> simp
@[simp] theorem wbDiffFourier_zero_time (β ξ : ℝ) : wbDiffFourier 0 β ξ = 0 := by
  rw [wbDiffFourier_def]; split_ifs <;> simp
@[simp] theorem wbSumFourier_zero_time (β ξ : ℝ) : wbSumFourier 0 β ξ = 0 := by
  rw [wbSumFourier_def]; split_ifs <;> simp
@[simp] theorem wbSumFourier_zero_exp (t ξ : ℝ) : wbSumFourier t 0 ξ = 0 := by
  rw [wbSumFourier_def]; split_ifs <;> simp

theorem fMinusFourier_eq_fPlusFourier_neg (t β ξ : ℝ) :
    fMinusFourier t β ξ = fPlusFourier (-t) β (-ξ) := by
  rw [fMinusFourier_def, fPlusFourier_def]
  by_cases hξ : ξ = 0
  · simp [hξ]
  · simp only [hξ, neg_eq_zero, ↓reduceIte, abs_neg, Real.sign_neg]
    push_cast
    rw [show -Complex.I * (-↑ξ) * (-↑t) = -Complex.I * ↑ξ * ↑t by ring,
      show -Complex.I * (-↑ξ) = -(-Complex.I * ↑ξ) by ring, div_neg]
    ring_nf

private theorem cexp_I_sign_mul {ξ : ℝ} (hξ : ξ ≠ 0) (θ : ℝ) :
    Complex.exp (Complex.I * ((Real.sign ξ * θ : ℝ) : ℂ)) =
      (Real.cos θ : ℂ) + Complex.I * ((Real.sign ξ * Real.sin θ : ℝ) : ℂ) := by
  rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rcases lt_or_gt_of_ne hξ with h | h
  · simp [Real.sign_of_neg h, Real.cos_neg, Real.sin_neg, mul_comm]
  · simp [Real.sign_of_pos h, mul_comm]

theorem fPlusFourier_sub_fMinusFourier (t β ξ : ℝ) :
    fPlusFourier t β ξ - fMinusFourier t β ξ = wbDiffFourier t β ξ := by
  rw [fPlusFourier_def, fMinusFourier_def, wbDiffFourier_def]
  by_cases hξ : ξ = 0
  · simp [hξ]
  · simp only [hξ, ↓reduceIte]
    rw [show Complex.I * ((Real.sign ξ * β * Real.pi / 2 : ℝ) : ℂ) =
        Complex.I * ((Real.sign ξ * (Real.pi * β / 2) : ℝ) : ℂ) by push_cast; ring,
      show -Complex.I * ((Real.sign ξ * β * Real.pi / 2 : ℝ) : ℂ) =
        Complex.I * ((Real.sign ξ * (-(Real.pi * β / 2)) : ℝ) : ℂ) by push_cast; ring,
      cexp_I_sign_mul hξ, cexp_I_sign_mul hξ, Real.cos_neg, Real.sin_neg]
    push_cast; ring

theorem fPlusFourier_add_fMinusFourier (t β ξ : ℝ) :
    fPlusFourier t β ξ + fMinusFourier t β ξ = wbSumFourier t β ξ := by
  rw [fPlusFourier_def, fMinusFourier_def, wbSumFourier_def]
  by_cases hξ : ξ = 0
  · simp [hξ]
  · simp only [hξ, ↓reduceIte]
    rw [show Complex.I * ((Real.sign ξ * β * Real.pi / 2 : ℝ) : ℂ) =
        Complex.I * ((Real.sign ξ * (Real.pi * β / 2) : ℝ) : ℂ) by push_cast; ring,
      show -Complex.I * ((Real.sign ξ * β * Real.pi / 2 : ℝ) : ℂ) =
        Complex.I * ((Real.sign ξ * (-(Real.pi * β / 2)) : ℝ) : ℂ) by push_cast; ring,
      cexp_I_sign_mul hξ, cexp_I_sign_mul hξ, Real.cos_neg, Real.sin_neg]
    push_cast; ring

theorem fPlusFourier_sub (t s β ξ : ℝ) :
    fPlusFourier t β ξ - fPlusFourier s β ξ =
      if ξ = 0 then 0 else
        (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.Gamma (β + 1) : ℝ) : ℂ) *
          ((Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) -
            Complex.exp (-Complex.I * (ξ : ℂ) * (s : ℂ))) / (-Complex.I * (ξ : ℂ))) *
          ((|ξ| ^ (-β) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((Real.sign ξ * β * Real.pi / 2 : ℝ) : ℂ)) := by
  rw [fPlusFourier_def, fPlusFourier_def]
  by_cases hξ : ξ = 0 <;> [simp [hξ]; (simp only [hξ, ↓reduceIte]; ring)]

theorem wbDiffFourier_sub (t s β ξ : ℝ) :
    wbDiffFourier t β ξ - wbDiffFourier s β ξ =
      if ξ = 0 then 0 else
        (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.Gamma (β + 1) : ℝ) : ℂ) *
          ((Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) -
            Complex.exp (-Complex.I * (ξ : ℂ) * (s : ℂ))) / (-Complex.I * (ξ : ℂ))) *
          ((|ξ| ^ (-β) : ℝ) : ℂ) * ((2 * Real.cos (Real.pi * β / 2) : ℝ) : ℂ) := by
  rw [wbDiffFourier_def, wbDiffFourier_def]
  by_cases hξ : ξ = 0 <;> [simp [hξ]; (simp only [hξ, ↓reduceIte]; ring)]

private theorem measurable_real_sign : Measurable Real.sign := by
  rw [show Real.sign = fun x : ℝ ↦ if x < 0 then (-1 : ℝ) else if 0 < x then 1 else 0 from
    funext fun x ↦ by rcases lt_trichotomy x 0 with h | rfl | h <;>
      [simp [h, Real.sign_of_neg h]; simp; simp [h, h.not_gt, Real.sign_of_pos h]]]
  exact Measurable.ite measurableSet_Iio measurable_const
    (Measurable.ite measurableSet_Ioi measurable_const measurable_const)

theorem measurable_fPlusFourier (t β : ℝ) : Measurable (fPlusFourier t β) := by
  rw [show fPlusFourier t β = fun ξ : ℝ ↦ if ξ = 0 then (0 : ℂ) else
      (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.Gamma (β + 1) : ℝ) : ℂ) *
        ((Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) - 1) / (-Complex.I * (ξ : ℂ))) *
        ((|ξ| ^ (-β) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.sign ξ * β * Real.pi / 2 : ℝ) : ℂ)) from
    funext (fPlusFourier_def t β)]
  refine Measurable.ite (measurableSet_eq : MeasurableSet {ξ : ℝ | ξ = 0}) measurable_const ?_
  have h1 : Measurable (fun ξ : ℝ ↦
      (Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) - 1) / (-Complex.I * (ξ : ℂ))) := by fun_prop
  have h2 : Measurable (fun ξ : ℝ ↦ ((|ξ| ^ (-β) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp (continuous_abs.measurable.pow_const (-β))
  have h3 : Measurable (fun ξ : ℝ ↦
      Complex.exp (Complex.I * ((Real.sign ξ * β * Real.pi / 2 : ℝ) : ℂ))) :=
    Complex.continuous_exp.measurable.comp (measurable_const.mul
      (Complex.continuous_ofReal.measurable.comp
        (((measurable_real_sign.mul_const β).mul_const Real.pi).div_const 2)))
  exact ((measurable_const.mul h1).mul h2).mul h3

theorem measurable_fMinusFourier (t β : ℝ) : Measurable (fMinusFourier t β) := by
  rw [show fMinusFourier t β = fun ξ ↦ fPlusFourier (-t) β (-ξ) from
    funext (fMinusFourier_eq_fPlusFourier_neg t β)]
  exact (measurable_fPlusFourier (-t) β).comp measurable_neg

theorem measurable_wbDiffFourier (t β : ℝ) : Measurable (wbDiffFourier t β) := by
  rw [show wbDiffFourier t β = fun ξ ↦ fPlusFourier t β ξ - fMinusFourier t β ξ from
    funext fun ξ ↦ (fPlusFourier_sub_fMinusFourier t β ξ).symm]
  exact (measurable_fPlusFourier t β).sub (measurable_fMinusFourier t β)

theorem measurable_wbSumFourier (t β : ℝ) : Measurable (wbSumFourier t β) := by
  rw [show wbSumFourier t β = fun ξ ↦ fPlusFourier t β ξ + fMinusFourier t β ξ from
    funext fun ξ ↦ (fPlusFourier_add_fMinusFourier t β ξ).symm]
  exact (measurable_fPlusFourier t β).add (measurable_fMinusFourier t β)

private theorem cpow_neg_I_mul_eq (β : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    (-Complex.I * (ξ : ℂ)) ^ (-(β + 1 : ℂ)) =
      (-Complex.I * (ξ : ℂ))⁻¹ * ((|ξ| ^ (-β) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((Real.sign ξ * β * Real.pi / 2 : ℝ) : ℂ)) := by
  have hne : (-Complex.I * (ξ : ℂ)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hξ)
  have hnorm : ‖-Complex.I * (ξ : ℂ)‖ = |ξ| := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  have harg : Complex.arg (-Complex.I * (ξ : ℂ)) = -(Real.sign ξ * (Real.pi / 2)) := by
    rcases lt_or_gt_of_ne hξ with h | h
    · have hrew : -Complex.I * (ξ : ℂ) = (Complex.cos ((Real.pi / 2 : ℝ) : ℂ) +
          Complex.sin ((Real.pi / 2 : ℝ) : ℂ) * Complex.I) * ((-ξ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
        apply Complex.ext <;> simp
      rw [hrew, Complex.arg_mul_real (neg_pos.mpr h),
        Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
        Real.sign_of_neg h]; ring
    · have hrew : -Complex.I * (ξ : ℂ) = (Complex.cos ((-(Real.pi / 2) : ℝ) : ℂ) +
          Complex.sin ((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) * (ξ : ℂ) := by
        rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.cos_pi_div_two,
          Real.sin_neg, Real.sin_pi_div_two]
        apply Complex.ext <;> simp
      rw [hrew, Complex.arg_mul_real h,
        Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
        Real.sign_of_pos h]; ring
  have hlog : Complex.log (-Complex.I * (ξ : ℂ)) =
      (Real.log |ξ| : ℂ) - ((Real.sign ξ * (Real.pi / 2) : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · rw [Complex.log_re, hnorm]; simp
    · rw [Complex.log_im, harg]; simp
  rw [Complex.cpow_def_of_ne_zero hne, hlog,
    show ((Real.log |ξ| : ℂ) - ((Real.sign ξ * (Real.pi / 2) : ℝ) : ℂ) * Complex.I) *
        -(β + 1 : ℂ) = ((-β * Real.log |ξ| : ℝ) : ℂ) + ((-Real.log |ξ| : ℝ) : ℂ) +
      Complex.I * ((Real.sign ξ * β * Real.pi / 2 : ℝ) : ℂ) +
      Complex.I * ((Real.sign ξ * (Real.pi / 2) : ℝ) : ℂ) by push_cast; ring,
    Complex.exp_add, Complex.exp_add, Complex.exp_add, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
    show -β * Real.log |ξ| = Real.log |ξ| * (-β) by ring,
    ← Real.rpow_def_of_pos (abs_pos.mpr hξ), Real.exp_neg, Real.exp_log (abs_pos.mpr hξ)]
  have hinv : (((|ξ|⁻¹ : ℝ) : ℂ) *
      Complex.exp (Complex.I * ((Real.sign ξ * (Real.pi / 2) : ℝ) : ℂ))) =
      (-Complex.I * (ξ : ℂ))⁻¹ := by
    rw [cexp_I_sign_mul hξ, Real.cos_pi_div_two, Real.sin_pi_div_two]
    have hneξ : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ
    rcases lt_or_gt_of_ne hξ with h | h <;>
      [rw [Real.sign_of_neg h, abs_of_neg h]; rw [Real.sign_of_pos h, abs_of_pos h]] <;>
      · push_cast; field_simp [hneξ, Complex.I_ne_zero]; simp
  rw [← hinv]; ring

private noncomputable def fourierBound (t β ξ : ℝ) : ℝ :=
  let C := (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.Gamma (β + 1)
  if |ξ| ≤ 1 then C * ((Real.exp |t| + 1) * |t|) * (|ξ| ^ (-β) + (2 : ℝ) ^ (-β))
  else C * (Real.exp |t| + 1) * |ξ| ^ (-(β + 1))

private theorem norm_exp_sub_one_le_of_re_le {z : ℂ} {M : ℝ} (hM : 0 ≤ M) (hz : z.re ≤ M) :
    ‖Complex.exp z - 1‖ ≤ (Real.exp M + 1) * ‖z‖ := by
  rcases le_or_gt ‖z‖ 1 with h1 | h1
  · exact (Complex.norm_exp_sub_one_le h1).trans
      (mul_le_mul_of_nonneg_right (by linarith [Real.one_le_exp hM]) (norm_nonneg z))
  · calc ‖Complex.exp z - 1‖ ≤ ‖Complex.exp z‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = Real.exp z.re + 1 := by rw [Complex.norm_exp, norm_one]
      _ ≤ (Real.exp M + 1) * 1 := by linarith [Real.exp_le_exp.mpr hz]
      _ ≤ (Real.exp M + 1) * ‖z‖ := mul_le_mul_of_nonneg_left h1.le (by positivity)

private theorem norm_bochnerFourier_fPlusDamped_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖bochnerFourier (fun x : ℝ ↦ (fPlusDamped ε x t β : ℂ)) ξ‖ ≤ fourierBound t β ξ := by
  rw [bochnerFourier_fPlusDamped hε0 hβ t ξ]
  set C : ℝ := (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.Gamma (β + 1)
  have hC : 0 ≤ C := by
    have hG : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith [(abs_lt.mp hβ).1])
    positivity
  let c : ℂ := (ε : ℂ) - Complex.I * (ξ : ℂ)
  have hc_ne : c ≠ 0 := by intro h; have := congrArg Complex.re h; simp [c] at this; linarith
  have hcnorm : ‖c‖ = Real.sqrt (ε ^ 2 + ξ ^ 2) := by
    rw [Complex.norm_def, Complex.normSq_apply]; simp [c, sq]
  have hxi_le_c : |ξ| ≤ ‖c‖ := by
    rw [hcnorm, ← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
  have hre_ct : (c * (t : ℂ)).re ≤ |t| := by
    rw [show (c * (t : ℂ)).re = ε * t by simp [c]]
    exact (mul_le_mul_of_nonneg_left (le_abs_self t) hε0.le).trans (by nlinarith [abs_nonneg t])
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC,
    Complex.norm_cpow_of_ne_zero hc_ne, Complex.neg_re, Complex.add_re, Complex.ofReal_re,
    Complex.one_re, Complex.neg_im, Complex.add_im, Complex.ofReal_im, Complex.one_im,
    add_zero, neg_zero, mul_zero, Real.exp_zero, div_one]
  dsimp only [fourierBound]
  by_cases hle : |ξ| ≤ 1
  · simp only [hle, ↓reduceIte]
    have hexp : ‖Complex.exp (c * (t : ℂ)) - 1‖ ≤ (Real.exp |t| + 1) * |t| * ‖c‖ := by
      calc ‖Complex.exp (c * (t : ℂ)) - 1‖ ≤ (Real.exp |t| + 1) * ‖c * (t : ℂ)‖ :=
          norm_exp_sub_one_le_of_re_le (abs_nonneg t) hre_ct
        _ = (Real.exp |t| + 1) * |t| * ‖c‖ := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; ring
    have hc_pow : ‖c‖ * ‖c‖ ^ (-(β + 1)) = ‖c‖ ^ (-β) := by
      calc ‖c‖ * ‖c‖ ^ (-(β + 1)) = ‖c‖ ^ (1 : ℝ) * ‖c‖ ^ (-(β + 1)) := by rw [Real.rpow_one]
        _ = ‖c‖ ^ (1 + -(β + 1)) := (Real.rpow_add (norm_pos_iff.mpr hc_ne) 1 (-(β + 1))).symm
        _ = ‖c‖ ^ (-β) := by ring_nf
    have hpow_le : ‖c‖ ^ (-β) ≤ |ξ| ^ (-β) + (2 : ℝ) ^ (-β) := by
      rcases le_or_gt 0 β with hβ0 | hβ0
      · have h1 := Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hξ) hxi_le_c (z := -β) (by linarith)
        linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) (-β)]
      · have hc_le_2 : ‖c‖ ≤ 2 := by
          rw [hcnorm, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
          exact Real.sqrt_le_sqrt (by nlinarith [sq_abs ξ, abs_nonneg ξ])
        have h1 := Real.rpow_le_rpow (norm_nonneg c) hc_le_2 (z := -β) (by linarith)
        linarith [Real.rpow_nonneg (abs_nonneg ξ) (-β)]
    calc C * ‖Complex.exp (c * (t : ℂ)) - 1‖ * ‖c‖ ^ (-(β + 1))
        ≤ C * ((Real.exp |t| + 1) * |t| * ‖c‖) * ‖c‖ ^ (-(β + 1)) := by gcongr
      _ = C * ((Real.exp |t| + 1) * |t|) * (‖c‖ * ‖c‖ ^ (-(β + 1))) := by ring
      _ ≤ C * ((Real.exp |t| + 1) * |t|) * (|ξ| ^ (-β) + (2 : ℝ) ^ (-β)) := by
          rw [hc_pow]; gcongr
  · simp only [hle, ↓reduceIte]
    have hexp : ‖Complex.exp (c * (t : ℂ)) - 1‖ ≤ Real.exp |t| + 1 := by
      have hsub := norm_sub_le (Complex.exp (c * (t : ℂ))) (1 : ℂ)
      rw [Complex.norm_exp, norm_one] at hsub
      linarith [Real.exp_le_exp.mpr hre_ct]
    have hpow : ‖c‖ ^ (-(β + 1)) ≤ |ξ| ^ (-(β + 1)) :=
      Real.rpow_le_rpow_of_nonpos (abs_pos.mpr hξ) hxi_le_c
        (z := -(β + 1)) (by linarith [(abs_lt.mp hβ).1])
    calc C * ‖Complex.exp (c * (t : ℂ)) - 1‖ * ‖c‖ ^ (-(β + 1))
        ≤ C * (Real.exp |t| + 1) * |ξ| ^ (-(β + 1)) := by gcongr

private theorem norm_fPlusFourier_le {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    ‖fPlusFourier t β ξ‖ ≤ fourierBound t β ξ := by
  rw [fPlusFourier_def, ite_eq_right_iff.mpr fun h ↦ absurd h hξ]
  set C : ℝ := (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.Gamma (β + 1)
  have hC : 0 ≤ C := by
    have hG : 0 < Real.Gamma (β + 1) := Real.Gamma_pos_of_pos (by linarith [(abs_lt.mp hβ).1])
    positivity
  have hIξ : ‖-Complex.I * (ξ : ℂ)‖ = |ξ| := by
    rw [norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
  rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC, norm_div, hIξ,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
    show ‖Complex.exp (Complex.I * ((Real.sign ξ * β * Real.pi / 2 : ℝ) : ℂ))‖ = 1 by
      rw [Complex.norm_exp]; simp, mul_one]
  dsimp only [fourierBound]
  by_cases hle : |ξ| ≤ 1
  · simp only [hle, ↓reduceIte]
    have hnum : ‖Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) - 1‖ ≤
        (Real.exp |t| + 1) * |t| * |ξ| := by
      calc ‖Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) - 1‖
          ≤ (Real.exp |t| + 1) * ‖-Complex.I * (ξ : ℂ) * (t : ℂ)‖ :=
            norm_exp_sub_one_le_of_re_le (abs_nonneg t) (by simp [abs_nonneg t])
        _ = (Real.exp |t| + 1) * |t| * |ξ| := by
          rw [norm_mul, hIξ, Complex.norm_real, Real.norm_eq_abs]; ring
    have hdiv := (div_le_iff₀ (abs_pos.mpr hξ)).mpr hnum
    have hrpow : |ξ| ^ (-β) ≤ |ξ| ^ (-β) + (2 : ℝ) ^ (-β) :=
      le_add_of_nonneg_right (Real.rpow_nonneg (by norm_num) (-β))
    calc C * (‖Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) - 1‖ / |ξ|) * |ξ| ^ (-β)
        ≤ C * ((Real.exp |t| + 1) * |t|) * |ξ| ^ (-β) := by gcongr
      _ ≤ C * ((Real.exp |t| + 1) * |t|) * (|ξ| ^ (-β) + (2 : ℝ) ^ (-β)) := by gcongr
  · simp only [hle, ↓reduceIte]
    have hnum : ‖Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) - 1‖ ≤ Real.exp |t| + 1 := by
      have h1 : ‖Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))‖ = 1 := by rw [Complex.norm_exp]; simp
      have hsub := norm_sub_le (Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ))) (1 : ℂ)
      rw [h1, norm_one] at hsub; linarith [Real.one_le_exp (abs_nonneg t)]
    have hrpow : |ξ|⁻¹ * |ξ| ^ (-β) = |ξ| ^ (-(β + 1)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add (abs_pos.mpr hξ)]; congr 1; ring
    calc C * (‖Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) - 1‖ / |ξ|) * |ξ| ^ (-β)
        = C * ‖Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) - 1‖ * (|ξ|⁻¹ * |ξ| ^ (-β)) := by ring
      _ ≤ C * (Real.exp |t| + 1) * |ξ| ^ (-(β + 1)) := by rw [hrpow]; gcongr

private theorem memLp_fourierBound {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) :
    MemLp (fourierBound t β) 2 volume := by
  have hmeas : Measurable (fourierBound t β) :=
    Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      (measurable_const.mul ((continuous_abs.measurable.pow_const (-β)).add measurable_const))
      (measurable_const.mul (continuous_abs.measurable.pow_const (-(β + 1))))
  rw [memLp_two_iff_integrable_sq hmeas.aestronglyMeasurable]
  let C : ℝ := (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.Gamma (β + 1)
  let A : ℝ := C * ((Real.exp |t| + 1) * |t|)
  let B : ℝ := C * (Real.exp |t| + 1)
  have h01 : IntegrableOn (fun ξ : ℝ ↦ |ξ| ^ (-2 * β)) (Icc 0 1) volume :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
      (intervalIntegral.intervalIntegrable_rpow' (r := -2 * β)
        (by linarith [(abs_lt.mp hβ).2]))).congr_fun
      (fun ξ hξ ↦ by dsimp only; rw [abs_of_nonneg hξ.1]) measurableSet_Icc
  have hint_01 : IntegrableOn (fun ξ : ℝ ↦ (fourierBound t β ξ) ^ 2) (Icc 0 1) volume := by
    refine ((h01.const_mul (2 * A ^ 2)).add (integrableOn_const
      (C := 2 * A ^ 2 * ((2 : ℝ) ^ (-β)) ^ 2) measure_Icc_lt_top.ne)).mono'
      (hmeas.pow_const 2).aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with ξ hξ
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    dsimp only [fourierBound]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (abs_le.mpr ⟨by linarith [hξ.1], hξ.2⟩) h]
    have hrpow : (|ξ| ^ (-β)) ^ 2 = |ξ| ^ (-2 * β) := by
      rcases eq_or_ne ξ 0 with rfl | hne
      · by_cases hβ0 : β = 0
        · simp [hβ0]
        · rw [abs_zero, Real.zero_rpow (neg_ne_zero.mpr hβ0), zero_pow two_ne_zero,
            show (-2 * β) = -(2 * β) by ring,
            Real.zero_rpow (neg_ne_zero.mpr (mul_ne_zero two_ne_zero hβ0))]
      · rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg ξ)]; congr 1; push_cast; ring
    have hsq : (A * (|ξ| ^ (-β) + (2 : ℝ) ^ (-β))) ^ 2 ≤
        2 * A ^ 2 * (|ξ| ^ (-β)) ^ 2 + 2 * A ^ 2 * ((2 : ℝ) ^ (-β)) ^ 2 := by
      nlinarith [sq_nonneg (A * (|ξ| ^ (-β) - (2 : ℝ) ^ (-β)))]
    rwa [hrpow] at hsq
  have hint_1inf : IntegrableOn (fun ξ : ℝ ↦ (fourierBound t β ξ) ^ 2) (Ioi 1) volume := by
    refine IntegrableOn.congr_fun ((integrableOn_Ioi_rpow_of_lt (a := -(2 * (β + 1)))
      (by linarith [(abs_lt.mp hβ).1]) zero_lt_one).const_mul (B ^ 2))
      (fun ξ hξ ↦ ?_) measurableSet_Ioi
    rw [mem_Ioi] at hξ
    have hgt : ¬(|ξ| ≤ 1) := by rw [abs_of_pos (zero_lt_one.trans hξ)]; linarith
    dsimp only [fourierBound]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hgt, abs_of_pos (zero_lt_one.trans hξ)]
    have hpow : (ξ ^ (-(β + 1))) ^ 2 = ξ ^ (-(2 * (β + 1))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (zero_lt_one.trans hξ).le]
      congr 1; push_cast; ring
    dsimp only [B, C] at *
    linear_combination -((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.Gamma (β + 1) *
      (Real.exp |t| + 1)) ^ 2 * hpow
  have hint_Ici : IntegrableOn (fun ξ : ℝ ↦ (fourierBound t β ξ) ^ 2) (Ici 0) volume :=
    (hint_01.union hint_1inf).mono_set fun ξ hξ ↦ by
      rcases le_or_gt ξ 1 with h | h <;> [exact Or.inl ⟨hξ, h⟩; exact Or.inr h]
  have hint_Iic : IntegrableOn (fun ξ : ℝ ↦ (fourierBound t β ξ) ^ 2) (Iic 0) volume := by
    have hpre : (Neg.neg ⁻¹' Ici (0 : ℝ) : Set ℝ) = Iic 0 := by ext ξ; simp
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding
      (f := fun ξ : ℝ ↦ (fourierBound t β ξ) ^ 2) (s := Ici 0)
    rw [hpre] at hmp
    refine (hmp.mpr hint_Ici).congr_fun (fun ξ _ ↦ ?_) measurableSet_Iic
    dsimp only [Function.comp_apply, fourierBound]; simp [abs_neg]
  rw [← integrableOn_univ]
  exact (hint_Iic.union hint_Ici).mono_set fun ξ _ ↦ le_total ξ 0

theorem memLp_fPlusFourier {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) :
    MemLp (fPlusFourier t β) 2 volume := by
  refine (memLp_fourierBound hβ t).mono' (measurable_fPlusFourier t β).aestronglyMeasurable ?_
  filter_upwards [compl_mem_ae_iff.mpr (Set.Finite.measure_zero (Set.toFinite ({0} : Set ℝ))
    volume)] with ξ hξ
  exact norm_fPlusFourier_le hβ t (by simpa using hξ)

theorem memLp_fMinusFourier {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) :
    MemLp (fMinusFourier t β) 2 volume := by
  rw [show fMinusFourier t β = (fPlusFourier (-t) β) ∘ Neg.neg from
    funext (fMinusFourier_eq_fPlusFourier_neg t β)]
  exact (memLp_fPlusFourier hβ (-t)).comp_measurePreserving (Measure.measurePreserving_neg volume)

theorem memLp_wbDiffFourier {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) :
    MemLp (wbDiffFourier t β) 2 volume := by
  rw [show wbDiffFourier t β = fun ξ ↦ fPlusFourier t β ξ - fMinusFourier t β ξ from
    funext fun ξ ↦ (fPlusFourier_sub_fMinusFourier t β ξ).symm]
  exact (memLp_fPlusFourier hβ t).sub (memLp_fMinusFourier hβ t)

theorem memLp_wbSumFourier {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) :
    MemLp (wbSumFourier t β) 2 volume := by
  rw [show wbSumFourier t β = fun ξ ↦ fPlusFourier t β ξ + fMinusFourier t β ξ from
    funext fun ξ ↦ (fPlusFourier_add_fMinusFourier t β ξ).symm]
  exact (memLp_fPlusFourier hβ t).add (memLp_fMinusFourier hβ t)

private theorem tendsto_bochnerFourier_fPlusDamped_of_ne_zero {β : ℝ} (hβ : |β| < 1 / 2)
    (t : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) :
    Tendsto (fun ε : ℝ ↦ bochnerFourier (fun x : ℝ ↦ (fPlusDamped ε x t β : ℂ)) ξ)
      (𝓝[>] (0 : ℝ)) (𝓝 (fPlusFourier t β ξ)) := by
  have hEq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      bochnerFourier (fun x : ℝ ↦ (fPlusDamped ε x t β : ℂ)) ξ =
        (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.Gamma (β + 1) : ℝ) : ℂ) *
          (Complex.exp (((ε : ℂ) - Complex.I * (ξ : ℂ)) * (t : ℂ)) - 1) *
          ((ε : ℂ) - Complex.I * (ξ : ℂ)) ^ (-(β + 1 : ℂ)) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact bochnerFourier_fPlusDamped hε hβ t ξ
  refine Tendsto.congr' (EventuallyEq.symm hEq) ?_
  have hc_tend : Tendsto (fun ε : ℝ ↦ ((ε : ℂ) - Complex.I * (ξ : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (-Complex.I * (ξ : ℂ))) := by
    have hcont : Continuous (fun ε : ℝ ↦ ((ε : ℂ) - Complex.I * (ξ : ℂ))) := by fun_prop
    simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hcpow_tend : Tendsto (fun ε : ℝ ↦ ((ε : ℂ) - Complex.I * (ξ : ℂ)) ^ (-(β + 1 : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((-Complex.I * (ξ : ℂ)) ^ (-(β + 1 : ℂ)))) :=
    (continuousAt_cpow_const (Or.inr (by simp [hξ]))).tendsto.comp hc_tend
  have hexp_tend : Tendsto
      (fun ε : ℝ ↦ Complex.exp (((ε : ℂ) - Complex.I * (ξ : ℂ)) * (t : ℂ)) - 1)
      (𝓝[>] (0 : ℝ)) (𝓝 (Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) - 1)) := by
    have hcont : Continuous
        (fun ε : ℝ ↦ Complex.exp (((ε : ℂ) - Complex.I * (ξ : ℂ)) * (t : ℂ)) - 1) := by fun_prop
    simpa using (hcont.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
  have hprod := ((tendsto_const_nhds (x := (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
      Real.Gamma (β + 1) : ℝ) : ℂ))).mul hexp_tend).mul hcpow_tend
  rw [cpow_neg_I_mul_eq β hξ] at hprod
  convert hprod using 2
  rw [fPlusFourier_def, ite_eq_right_iff.mpr fun h ↦ absurd h hξ, div_eq_mul_inv]; ring

theorem bochnerPlancherel_fPlusLp_eq {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) :
    Lp.bochnerPlancherelEquivReal ℂ (toComplexLp (fPlusLp β hβ t)) =
      (memLp_fPlusFourier hβ t).toLp (fPlusFourier t β) := by
  let F : ℝ → Lp ℂ 2 (volume : Measure ℝ) := fun ε ↦
    if hε : 0 < ε then
      Lp.bochnerPlancherelEquivReal ℂ
        ((memLp_fPlusDamped hε hβ t).toLp (fun x ↦ (fPlusDamped ε x t β : ℂ)))
    else 0
  have hF1 : Tendsto F (𝓝[>] (0 : ℝ))
      (𝓝 (Lp.bochnerPlancherelEquivReal ℂ (toComplexLp (fPlusLp β hβ t)))) := by
    have hcomp := ((Lp.bochnerPlancherelEquivReal ℂ).continuous.tendsto
      (toComplexLp (fPlusLp β hβ t))).comp (tendsto_toLp_fPlusDamped hβ t)
    refine hcomp.congr fun ε ↦ ?_; dsimp only [F, Function.comp_apply]; split_ifs <;> simp
  have hF2 : Tendsto F (𝓝[>] (0 : ℝ))
      (𝓝 ((memLp_fPlusFourier hβ t).toLp (fPlusFourier t β))) := by
    refine tendsto_of_norm_sq_tendsto_zero ?_
    have hEq : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        ‖F ε - (memLp_fPlusFourier hβ t).toLp (fPlusFourier t β)‖ ^ 2 =
          ∫ ξ : ℝ, ‖bochnerFourier (fun x : ℝ ↦ (fPlusDamped ε x t β : ℂ)) ξ -
            fPlusFourier t β ξ‖ ^ 2 := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      dsimp only [F]; split_ifs; rw [lp_complex_norm_sq_eq_integral]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub
          (Lp.bochnerPlancherelEquivReal ℂ
            ((memLp_fPlusDamped hε hβ t).toLp (fun x ↦ (fPlusDamped ε x t β : ℂ))))
          ((memLp_fPlusFourier hβ t).toLp (fPlusFourier t β)),
        (integrable_fPlusDamped hε hβ t).coeFn_bochnerPlancherelEquiv_toLp
          (memLp_fPlusDamped hε hβ t),
        (memLp_fPlusFourier hβ t).coeFn_toLp] with ξ hsub h1 h2
      rw [hsub, Pi.sub_apply, h1, h2]
    refine Tendsto.congr' (EventuallyEq.symm hEq) ?_
    have hbound_int : Integrable (fun ξ : ℝ ↦ 4 * (fourierBound t β ξ) ^ 2) volume :=
      ((memLp_two_iff_integrable_sq (memLp_fourierBound hβ t).aestronglyMeasurable).mp
        (memLp_fourierBound hβ t)).const_mul 4
    have h_meas : ∀ᶠ ε in 𝓝[>] (0 : ℝ), AEStronglyMeasurable
        (fun ξ : ℝ ↦ ‖bochnerFourier (fun x : ℝ ↦ (fPlusDamped ε x t β : ℂ)) ξ -
          fPlusFourier t β ξ‖ ^ 2) volume := by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact ((((integrable_fPlusDamped hε hβ t).memLp_bochnerFourier_two
        (memLp_fPlusDamped hε hβ t)).aestronglyMeasurable.sub
        (memLp_fPlusFourier hβ t).aestronglyMeasurable).norm).pow 2
    have h_bound : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᵐ ξ ∂volume,
        ‖‖bochnerFourier (fun x : ℝ ↦ (fPlusDamped ε x t β : ℂ)) ξ -
          fPlusFourier t β ξ‖ ^ 2‖ ≤ 4 * (fourierBound t β ξ) ^ 2 := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
      filter_upwards [compl_mem_ae_iff.mpr
        (Set.Finite.measure_zero (Set.toFinite ({0} : Set ℝ)) volume)] with ξ hξ
      have hξ0 : ξ ≠ 0 := by simpa using hξ
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hsub : ‖bochnerFourier (fun x : ℝ ↦ (fPlusDamped ε x t β : ℂ)) ξ -
          fPlusFourier t β ξ‖ ≤ 2 * fourierBound t β ξ := by
        linarith [norm_sub_le (bochnerFourier (fun x : ℝ ↦ (fPlusDamped ε x t β : ℂ)) ξ)
          (fPlusFourier t β ξ), norm_bochnerFourier_fPlusDamped_le hε.1 hε.2.le hβ t hξ0,
          norm_fPlusFourier_le hβ t hξ0]
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) hsub 2]
    have h_lim : ∀ᵐ ξ ∂volume, Tendsto
        (fun ε : ℝ ↦ ‖bochnerFourier (fun x : ℝ ↦ (fPlusDamped ε x t β : ℂ)) ξ -
          fPlusFourier t β ξ‖ ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      filter_upwards [compl_mem_ae_iff.mpr
        (Set.Finite.measure_zero (Set.toFinite ({0} : Set ℝ)) volume)] with ξ hξ
      have ht := tendsto_bochnerFourier_fPlusDamped_of_ne_zero hβ t (by simpa using hξ)
      simpa using ((ht.sub_const (fPlusFourier t β ξ)).norm.pow 2)
    simpa using tendsto_integral_filter_of_dominated_convergence
      (fun ξ : ℝ ↦ 4 * (fourierBound t β ξ) ^ 2) h_meas h_bound hbound_int h_lim
  exact tendsto_nhds_unique hF1 hF2

theorem bochnerPlancherel_fPlusLp {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) :
    (Lp.bochnerPlancherelEquivReal ℂ (toComplexLp (fPlusLp β hβ t)) : ℝ → ℂ) =ᵐ[volume]
      fPlusFourier t β := by
  rw [bochnerPlancherel_fPlusLp_eq hβ t]; exact (memLp_fPlusFourier hβ t).coeFn_toLp

private theorem bochnerPlancherel_dilate_neg_one (g : Lp ℂ 2 (volume : Measure ℝ)) :
    Lp.bochnerPlancherelEquivReal ℂ (Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num) g) =
      Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num)
        (Lp.bochnerPlancherelEquivReal ℂ g) := by
  have hsymm := LinearIsometryEquiv.congr_fun
    (Lp.bochnerPlancherelEquiv_symm_eq (E := ℝ) (H := ℂ))
  have h1 := hsymm g
  have h2 := hsymm ((Lp.bochnerPlancherelEquiv ℝ ℂ).symm g)
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.apply_symm_apply] at h1 h2
  rw [Lp.bochnerPlancherelEquivReal_def, ← h2, LinearIsometryEquiv.apply_symm_apply, h1]

theorem bochnerPlancherel_fMinusLp_eq {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) :
    Lp.bochnerPlancherelEquivReal ℂ (toComplexLp (fMinusLp β hβ t)) =
      (memLp_fMinusFourier hβ t).toLp (fMinusFourier t β) := by
  have hqmp : QuasiMeasurePreserving (fun x : ℝ ↦ (-1 : ℝ) • x) volume volume :=
    Measure.quasiMeasurePreserving_smul volume (by norm_num)
  have hrel : toComplexLp (fMinusLp β hβ t) =
      Lp.dilateLinearIsometryEquiv ℝ ℂ (-1) (by norm_num) (toComplexLp (fPlusLp β hβ (-t))) := by
    ext1
    filter_upwards [coeFn_toComplexLp (fMinusLp β hβ t), coeFn_fMinusLp hβ t,
      Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num) (toComplexLp (fPlusLp β hβ (-t))),
      hqmp.ae_eq_comp (coeFn_toComplexLp (fPlusLp β hβ (-t))),
      hqmp.ae_eq_comp (coeFn_fPlusLp hβ (-t))] with x hx1 hx2 hx3 hx4 hx5
    dsimp only [Function.comp_apply] at hx4 hx5
    rw [hx1, hx2, hx3, hx4, hx5, fMinus_eq_fPlus_neg, abs_neg, abs_one, Real.one_rpow,
      one_smul, neg_one_smul]
  rw [hrel, bochnerPlancherel_dilate_neg_one, bochnerPlancherel_fPlusLp_eq hβ (-t)]
  ext1
  filter_upwards [Lp.coeFn_dilateLinearIsometryEquiv (-1) (by norm_num)
      ((memLp_fPlusFourier hβ (-t)).toLp (fPlusFourier (-t) β)),
    hqmp.ae_eq_comp ((memLp_fPlusFourier hβ (-t)).coeFn_toLp),
    (memLp_fMinusFourier hβ t).coeFn_toLp] with ξ hξ1 hξ2 hξ3
  dsimp only [Function.comp_apply] at hξ2
  rw [hξ1, hξ2, hξ3, abs_neg, abs_one, Real.one_rpow, one_smul, neg_one_smul,
    fMinusFourier_eq_fPlusFourier_neg]

theorem bochnerPlancherel_fMinusLp {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) :
    (Lp.bochnerPlancherelEquivReal ℂ (toComplexLp (fMinusLp β hβ t)) : ℝ → ℂ) =ᵐ[volume]
      fMinusFourier t β := by
  rw [bochnerPlancherel_fMinusLp_eq hβ t]; exact (memLp_fMinusFourier hβ t).coeFn_toLp

theorem bochnerPlancherel_wbDiffKernelLp_eq {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) :
    Lp.bochnerPlancherelEquivReal ℂ (toComplexLp (wbDiffKernelLp β hβ t)) =
      (memLp_wbDiffFourier hβ t).toLp (wbDiffFourier t β) := by
  rw [wbDiffKernelLp_eq_sub, toComplexLp.map_sub, (Lp.bochnerPlancherelEquivReal ℂ).map_sub,
    bochnerPlancherel_fPlusLp_eq hβ t, bochnerPlancherel_fMinusLp_eq hβ t]
  ext1
  filter_upwards [Lp.coeFn_sub ((memLp_fPlusFourier hβ t).toLp (fPlusFourier t β))
      ((memLp_fMinusFourier hβ t).toLp (fMinusFourier t β)),
    (memLp_fPlusFourier hβ t).coeFn_toLp, (memLp_fMinusFourier hβ t).coeFn_toLp,
    (memLp_wbDiffFourier hβ t).coeFn_toLp] with ξ hsub h1 h2 h3
  rw [hsub, Pi.sub_apply, h1, h2, h3, fPlusFourier_sub_fMinusFourier]

theorem bochnerPlancherel_wbDiffKernelLp {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) :
    (Lp.bochnerPlancherelEquivReal ℂ (toComplexLp (wbDiffKernelLp β hβ t)) : ℝ → ℂ) =ᵐ[volume]
      wbDiffFourier t β := by
  rw [bochnerPlancherel_wbDiffKernelLp_eq hβ t]; exact (memLp_wbDiffFourier hβ t).coeFn_toLp

theorem bochnerPlancherel_wbSumKernelLp_eq {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) :
    Lp.bochnerPlancherelEquivReal ℂ (toComplexLp (wbSumKernelLp β hβ t)) =
      (memLp_wbSumFourier hβ t).toLp (wbSumFourier t β) := by
  rw [wbSumKernelLp_eq_add, toComplexLp.map_add, (Lp.bochnerPlancherelEquivReal ℂ).map_add,
    bochnerPlancherel_fPlusLp_eq hβ t, bochnerPlancherel_fMinusLp_eq hβ t]
  ext1
  filter_upwards [Lp.coeFn_add ((memLp_fPlusFourier hβ t).toLp (fPlusFourier t β))
      ((memLp_fMinusFourier hβ t).toLp (fMinusFourier t β)),
    (memLp_fPlusFourier hβ t).coeFn_toLp, (memLp_fMinusFourier hβ t).coeFn_toLp,
    (memLp_wbSumFourier hβ t).coeFn_toLp] with ξ hadd h1 h2 h3
  rw [hadd, Pi.add_apply, h1, h2, h3, fPlusFourier_add_fMinusFourier]

theorem bochnerPlancherel_wbSumKernelLp {β : ℝ} (hβ : |β| < 1 / 2) (t : ℝ) :
    (Lp.bochnerPlancherelEquivReal ℂ (toComplexLp (wbSumKernelLp β hβ t)) : ℝ → ℂ) =ᵐ[volume]
      wbSumFourier t β := by
  rw [bochnerPlancherel_wbSumKernelLp_eq hβ t]; exact (memLp_wbSumFourier hβ t).coeFn_toLp

/-! ### Parseval Inner-Product Formulas and Spectral Trigonometric Identities -/

theorem inner_real_eq_integral_fourier {f g : Lp ℝ 2 (volume : Measure ℝ)}
    {fHat gHat : ℝ → ℂ}
    (hf : (Lp.bochnerPlancherelEquivReal ℂ (toComplexLp f) : ℝ → ℂ) =ᵐ[volume] fHat)
    (hg : (Lp.bochnerPlancherelEquivReal ℂ (toComplexLp g) : ℝ → ℂ) =ᵐ[volume] gHat) :
    (⟪f, g⟫_ℝ : ℂ) = ∫ ξ : ℝ, star (fHat ξ) * gHat ξ := by
  rw [← inner_toComplexLp_eq f g,
    ← Lp.inner_bochnerPlancherelEquiv (toComplexLp f) (toComplexLp g), L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf, hg] with ξ hξ1 hξ2
  rw [hξ1, hξ2, RCLike.inner_apply, Complex.star_def, mul_comm]

theorem inner_real_eq_re_integral_fourier {f g : Lp ℝ 2 (volume : Measure ℝ)}
    {fHat gHat : ℝ → ℂ}
    (hf : (Lp.bochnerPlancherelEquivReal ℂ (toComplexLp f) : ℝ → ℂ) =ᵐ[volume] fHat)
    (hg : (Lp.bochnerPlancherelEquivReal ℂ (toComplexLp g) : ℝ → ℂ) =ᵐ[volume] gHat) :
    ⟪f, g⟫_ℝ = ∫ ξ : ℝ, (star (fHat ξ) * gHat ξ).re := by
  have hint : Integrable (fun ξ : ℝ ↦ star (fHat ξ) * gHat ξ) volume := by
    refine (L2.integrable_inner (Lp.bochnerPlancherelEquivReal ℂ (toComplexLp f))
      (Lp.bochnerPlancherelEquivReal ℂ (toComplexLp g))).congr ?_
    filter_upwards [hf, hg] with ξ hξ1 hξ2
    rw [hξ1, hξ2, RCLike.inner_apply, Complex.star_def, mul_comm]
  have hc := congrArg Complex.re (inner_real_eq_integral_fourier hf hg)
  rw [Complex.ofReal_re] at hc
  change _ = Complex.reCLM (∫ ξ : ℝ, star (fHat ξ) * gHat ξ) at hc
  rwa [← Complex.reCLM.integral_comp_comm hint] at hc

theorem inner_fPlusLp_eq_integral_fourier {β₁ β₂ : ℝ}
    (h₁ : |β₁| < 1 / 2) (h₂ : |β₂| < 1 / 2) (t s : ℝ) :
    ⟪fPlusLp β₁ h₁ t, fPlusLp β₂ h₂ s⟫_ℝ =
      ∫ ξ : ℝ, (star (fPlusFourier t β₁ ξ) * fPlusFourier s β₂ ξ).re :=
  inner_real_eq_re_integral_fourier (bochnerPlancherel_fPlusLp h₁ t)
    (bochnerPlancherel_fPlusLp h₂ s)

theorem inner_wbDiffKernelLp_eq_integral_fourier {β₁ β₂ : ℝ}
    (h₁ : |β₁| < 1 / 2) (h₂ : |β₂| < 1 / 2) (t s : ℝ) :
    ⟪wbDiffKernelLp β₁ h₁ t, wbDiffKernelLp β₂ h₂ s⟫_ℝ =
      ∫ ξ : ℝ, (star (wbDiffFourier t β₁ ξ) * wbDiffFourier s β₂ ξ).re :=
  inner_real_eq_re_integral_fourier (bochnerPlancherel_wbDiffKernelLp h₁ t)
    (bochnerPlancherel_wbDiffKernelLp h₂ s)

theorem inner_wbSumKernelLp_eq_integral_fourier {β₁ β₂ : ℝ}
    (h₁ : |β₁| < 1 / 2) (h₂ : |β₂| < 1 / 2) (t s : ℝ) :
    ⟪wbSumKernelLp β₁ h₁ t, wbSumKernelLp β₂ h₂ s⟫_ℝ =
      ∫ ξ : ℝ, (star (wbSumFourier t β₁ ξ) * wbSumFourier s β₂ ξ).re :=
  inner_real_eq_re_integral_fourier (bochnerPlancherel_wbSumKernelLp h₁ t)
    (bochnerPlancherel_wbSumKernelLp h₂ s)

private noncomputable def fKernelCore (t β ξ : ℝ) : ℂ :=
  (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.Gamma (β + 1) : ℝ) : ℂ) *
    ((Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) - 1) / (-Complex.I * (ξ : ℂ))) *
    ((|ξ| ^ (-β) : ℝ) : ℂ)

private theorem star_exp_sub_one_div_mul (t s ξ : ℝ) :
    star ((Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) - 1) / (-Complex.I * (ξ : ℂ))) *
        ((Complex.exp (-Complex.I * (ξ : ℂ) * (s : ℂ)) - 1) / (-Complex.I * (ξ : ℂ))) =
      ((((1 - Real.cos (t * ξ)) + (1 - Real.cos (s * ξ)) -
          (1 - Real.cos ((t - s) * ξ)) : ℝ) : ℂ) -
        Complex.I * ((Real.sin (t * ξ) - Real.sin (s * ξ) -
          Real.sin ((t - s) * ξ) : ℝ) : ℂ)) * (((|ξ| ^ (2 : ℝ))⁻¹ : ℝ) : ℂ) := by
  have hconj : star ((Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) - 1) /
      (-Complex.I * (ξ : ℂ))) =
      (Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) - 1) / (Complex.I * (ξ : ℂ)) := by
    rw [Complex.star_def, map_div₀, map_sub, map_one, ← Complex.exp_conj, map_mul, map_mul,
      map_neg, Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
    congr 1
    · congr 2; ring
    · ring
  have hden : (Complex.I * (ξ : ℂ)) * (-Complex.I * (ξ : ℂ)) = ((|ξ| ^ (2 : ℝ) : ℝ) : ℂ) := by
    rw [show (|ξ| ^ (2 : ℝ) : ℝ) = ξ ^ 2 by norm_cast; exact sq_abs ξ]
    push_cast; linear_combination -(ξ : ℂ) ^ 2 * Complex.I_sq
  have hnum : (Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) - 1) *
      (Complex.exp (-Complex.I * (ξ : ℂ) * (s : ℂ)) - 1) =
      (((1 - Real.cos (t * ξ)) + (1 - Real.cos (s * ξ)) -
        (1 - Real.cos ((t - s) * ξ)) : ℝ) : ℂ) -
      Complex.I * ((Real.sin (t * ξ) - Real.sin (s * ξ) -
        Real.sin ((t - s) * ξ) : ℝ) : ℂ) := by
    rw [show Complex.exp (Complex.I * (ξ : ℂ) * (t : ℂ)) =
        Complex.exp (((t * ξ : ℝ) : ℂ) * Complex.I) by congr 1; push_cast; ring,
      show Complex.exp (-Complex.I * (ξ : ℂ) * (s : ℂ)) =
        Complex.exp (((-(s * ξ) : ℝ) : ℂ) * Complex.I) by congr 1; push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      show (t - s) * ξ = t * ξ - s * ξ by ring, Real.cos_sub, Real.sin_sub]
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  rw [hconj, div_mul_div_comm, hden, hnum, div_eq_mul_inv, Complex.ofReal_inv]

private theorem fourier_prod_re (t s β₁ β₂ : ℝ) {ξ : ℝ} (hξ : ξ ≠ 0) {z₁ z₂ : ℂ} {a b : ℝ}
    (hz : star z₁ * z₂ = (a : ℂ) + Complex.I * (b : ℂ)) :
    (star (fKernelCore t β₁ ξ * z₁) * (fKernelCore s β₂ ξ * z₂)).re =
      (1 / (2 * Real.pi) * Real.Gamma (β₁ + 1) * Real.Gamma (β₂ + 1)) *
        ((((1 - Real.cos (t * ξ)) + (1 - Real.cos (s * ξ)) -
            (1 - Real.cos ((t - s) * ξ))) * a +
          (Real.sin (t * ξ) - Real.sin (s * ξ) - Real.sin ((t - s) * ξ)) * b) *
          |ξ| ^ (-(β₁ + β₂ + 2))) := by
  have h2pi : (2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) =
      1 / (2 * Real.pi) := by
    rw [← Real.rpow_add (by positivity), show -(1 / 2 : ℝ) + -(1 / 2 : ℝ) = -1 by norm_num,
      Real.rpow_neg_one, one_div]
  have habs : |ξ| ^ (-β₁) * |ξ| ^ (-β₂) * (|ξ| ^ (2 : ℝ))⁻¹ = |ξ| ^ (-(β₁ + β₂ + 2)) := by
    have hpos : 0 < |ξ| := abs_pos.mpr hξ
    rw [← Real.rpow_add hpos, ← Real.rpow_neg hpos.le, ← Real.rpow_add hpos]; congr 1; ring
  have hfac : star (fKernelCore t β₁ ξ * z₁) * (fKernelCore s β₂ ξ * z₂) =
      (((1 / (2 * Real.pi) * Real.Gamma (β₁ + 1) * Real.Gamma (β₂ + 1) *
          |ξ| ^ (-(β₁ + β₂ + 2)) : ℝ) : ℂ)) *
        (((((1 - Real.cos (t * ξ)) + (1 - Real.cos (s * ξ)) -
            (1 - Real.cos ((t - s) * ξ)) : ℝ) : ℂ) -
          Complex.I * ((Real.sin (t * ξ) - Real.sin (s * ξ) -
            Real.sin ((t - s) * ξ) : ℝ) : ℂ)) * ((a : ℂ) + Complex.I * (b : ℂ))) := by
    calc star (fKernelCore t β₁ ξ * z₁) * (fKernelCore s β₂ ξ * z₂)
        = (star (fKernelCore t β₁ ξ) * fKernelCore s β₂ ξ) * (star z₁ * z₂) := by
          simp only [star_mul']; ring
      _ = (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * (2 * Real.pi) ^ (-(1 / 2 : ℝ)) *
          Real.Gamma (β₁ + 1) * Real.Gamma (β₂ + 1) : ℝ) : ℂ) *
          ((|ξ| ^ (-β₁) * |ξ| ^ (-β₂) : ℝ) : ℂ) *
          (star ((Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) - 1) / (-Complex.I * (ξ : ℂ))) *
            ((Complex.exp (-Complex.I * (ξ : ℂ) * (s : ℂ)) - 1) / (-Complex.I * (ξ : ℂ)))) *
          (star z₁ * z₂) := by
          dsimp only [fKernelCore]
          simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
          push_cast; ring
      _ = _ := by rw [h2pi, star_exp_sub_one_div_mul, hz, ← habs]; push_cast; ring
  have hre : ∀ A B : ℝ, (((A : ℂ) - Complex.I * (B : ℂ)) * ((a : ℂ) + Complex.I * (b : ℂ))).re =
      A * a + B * b := fun A B ↦ by simp [Complex.mul_re]
  rw [hfac, Complex.re_ofReal_mul, hre]; ring

private lemma fKernelCore_eq (t β ξ : ℝ) :
    (((2 * Real.pi) ^ (-(1 / 2 : ℝ)) * Real.Gamma (β + 1) : ℝ) : ℂ) *
        ((Complex.exp (-Complex.I * (ξ : ℂ) * (t : ℂ)) - 1) / (-Complex.I * (ξ : ℂ))) *
        ((|ξ| ^ (-β) : ℝ) : ℂ) = fKernelCore t β ξ := rfl

theorem star_fPlusFourier_mul_re (t s β₁ β₂ ξ : ℝ) :
    (star (fPlusFourier t β₁ ξ) * fPlusFourier s β₂ ξ).re =
      (1 / (2 * Real.pi) * Real.Gamma (β₁ + 1) * Real.Gamma (β₂ + 1)) *
        ((((1 - Real.cos (t * ξ)) + (1 - Real.cos (s * ξ)) -
            (1 - Real.cos ((t - s) * ξ))) * Real.cos ((β₂ - β₁) * Real.pi / 2) +
          Real.sign ξ * (Real.sin (t * ξ) - Real.sin (s * ξ) -
            Real.sin ((t - s) * ξ)) * Real.sin ((β₂ - β₁) * Real.pi / 2)) *
          |ξ| ^ (-(β₁ + β₂ + 2))) := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · rw [fPlusFourier_def, fPlusFourier_def]; simp only [hξ, ↓reduceIte]
    have hphase : star (Complex.exp (Complex.I * ((Real.sign ξ * β₁ * Real.pi / 2 : ℝ) : ℂ))) *
        Complex.exp (Complex.I * ((Real.sign ξ * β₂ * Real.pi / 2 : ℝ) : ℂ)) =
        ((Real.cos ((β₂ - β₁) * Real.pi / 2) : ℝ) : ℂ) +
        Complex.I * ((Real.sign ξ * Real.sin ((β₂ - β₁) * Real.pi / 2) : ℝ) : ℂ) := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        ← Complex.exp_add, show -Complex.I * ((Real.sign ξ * β₁ * Real.pi / 2 : ℝ) : ℂ) +
          Complex.I * ((Real.sign ξ * β₂ * Real.pi / 2 : ℝ) : ℂ) =
          Complex.I * ((Real.sign ξ * ((β₂ - β₁) * Real.pi / 2) : ℝ) : ℂ) by push_cast; ring]
      exact cexp_I_sign_mul hξ _
    rw [fKernelCore_eq, fKernelCore_eq, fourier_prod_re t s β₁ β₂ hξ hphase]; ring

theorem star_wbDiffFourier_mul_re (t s β₁ β₂ ξ : ℝ) :
    (star (wbDiffFourier t β₁ ξ) * wbDiffFourier s β₂ ξ).re =
      (2 / Real.pi * Real.Gamma (β₁ + 1) * Real.Gamma (β₂ + 1) *
        Real.cos (Real.pi * β₁ / 2) * Real.cos (Real.pi * β₂ / 2)) *
        (((1 - Real.cos (t * ξ)) + (1 - Real.cos (s * ξ)) -
            (1 - Real.cos ((t - s) * ξ))) * |ξ| ^ (-(β₁ + β₂ + 2))) := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · rw [wbDiffFourier_def, wbDiffFourier_def]; simp only [hξ, ↓reduceIte]
    have hphase : star ((2 * Real.cos (Real.pi * β₁ / 2) : ℝ) : ℂ) *
        ((2 * Real.cos (Real.pi * β₂ / 2) : ℝ) : ℂ) =
        ((4 * Real.cos (Real.pi * β₁ / 2) * Real.cos (Real.pi * β₂ / 2) : ℝ) : ℂ) +
        Complex.I * ((0 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]; push_cast; ring
    rw [fKernelCore_eq, fKernelCore_eq, fourier_prod_re t s β₁ β₂ hξ hphase]; ring

theorem star_wbSumFourier_mul_re (t s β₁ β₂ ξ : ℝ) :
    (star (wbSumFourier t β₁ ξ) * wbSumFourier s β₂ ξ).re =
      (2 / Real.pi * Real.Gamma (β₁ + 1) * Real.Gamma (β₂ + 1) *
        Real.sin (Real.pi * β₁ / 2) * Real.sin (Real.pi * β₂ / 2)) *
        (((1 - Real.cos (t * ξ)) + (1 - Real.cos (s * ξ)) -
            (1 - Real.cos ((t - s) * ξ))) * |ξ| ^ (-(β₁ + β₂ + 2))) := by
  by_cases hξ : ξ = 0
  · subst hξ; simp
  · rw [wbSumFourier_def, wbSumFourier_def]; simp only [hξ, ↓reduceIte]
    have hsign : Real.sign ξ * Real.sign ξ = 1 := by
      rcases lt_or_gt_of_ne hξ with h | h <;>
        [simp [Real.sign_of_neg h]; simp [Real.sign_of_pos h]]
    have hphase :
        star (2 * Complex.I * ((Real.sign ξ * Real.sin (Real.pi * β₁ / 2) : ℝ) : ℂ)) *
          (2 * Complex.I * ((Real.sign ξ * Real.sin (Real.pi * β₂ / 2) : ℝ) : ℂ)) =
        ((4 * Real.sin (Real.pi * β₁ / 2) * Real.sin (Real.pi * β₂ / 2) : ℝ) : ℂ) +
        Complex.I * ((0 : ℝ) : ℂ) := by
      simp only [star_mul', star_ofNat, Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
      calc _ = ((4 * (Real.sign ξ * Real.sign ξ) * Real.sin (Real.pi * β₁ / 2) *
            Real.sin (Real.pi * β₂ / 2) : ℝ) : ℂ) * (-Complex.I ^ 2) := by push_cast; ring
        _ = _ := by rw [hsign, Complex.I_sq]; push_cast; ring
    rw [fKernelCore_eq, fKernelCore_eq, fourier_prod_re t s β₁ β₂ hξ hphase]; ring

end Papers.arxiv_2509_07537
