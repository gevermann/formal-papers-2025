module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pradip Kattel, Abay Zhakenov, Natan Andrei,
   "Thermodynamics in a split Hilbert space: Quantum impurity at the edge of a one-dimensional
   superconductor", arXiv:2508.19330 (v1), https://arxiv.org/abs/2508.19330. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_19330.Defs
public import Mathlib.Analysis.Fourier.FourierTransform

import TauCeti.Analysis.Fourier.ExpNegAbs
import TauCeti.Analysis.Fourier.Convolution
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.PSeries

/-!
# Cauchy and Takahashi Kernels, Convolution, and Fourier Transforms

This module develops the analytic properties, integrals, convolution associativity, and Fourier
transforms of the Cauchy kernels $K_\alpha$ and the Takahashi hyperbolic-secant kernel
$G_{\mathrm{ker}}(\mu) = \frac{1}{2\cosh(\pi \mu)}$ from Section S.2 of
`main.tex`.

## Main results

- Cauchy kernel properties, integrals, Fourier transform (`fourier_cauchyKernel`), and semigroup
  convolution (`bracketOp_cauchyKernel`).
- Takahashi kernel integrability, exact integral (`integral_takahashiKernel`), and Fourier
  transform (`fourier_takahashiKernel`, `fourier_takahashiKernel_real`).
- General real-kernel convolution helpers (`eq_of_fourier_eq`, `kernel_conv_assoc`,
  `fourier_kernel_conv_real`) reused by `ShiftedSech` and `KernelInversion`.

## Source correspondence

- `main.tex`, Section S.2 (`main.tex:635--705`).
-/

public section

noncomputable section

open Complex Real MeasureTheory Filter Set
open scoped BigOperators Topology FourierTransform Convolution

namespace Papers.arxiv_2508_19330

/-! ### 1. Cauchy Kernel and Semigroup Convolution -/

/-- Complexified Cauchy kernel
$K_\alpha(z) = \frac{1}{\pi}\frac{\alpha/2}{(\alpha/2)^2 + z^2}$. -/
def cauchyKernelComplex (α : ℝ) (z : ℂ) : ℂ :=
  (1 / (Real.pi : ℂ)) * (((α : ℂ) / 2) / (((α : ℂ) / 2) ^ 2 + z ^ 2))

theorem cauchyKernelComplex_def (α : ℝ) (z : ℂ) :
    cauchyKernelComplex α z =
      (1 / (Real.pi : ℂ)) * (((α : ℂ) / 2) / (((α : ℂ) / 2) ^ 2 + z ^ 2)) := by
  rfl

@[simp] theorem cauchyKernel_zero (μ : ℝ) : cauchyKernel 0 μ = 0 := by simp [cauchyKernel_def]

theorem cauchyKernel_neg_param (α μ : ℝ) : cauchyKernel (-α) μ = -cauchyKernel α μ := by
  simp only [cauchyKernel_def]; ring

theorem cauchyKernel_neg (α μ : ℝ) : cauchyKernel α (-μ) = cauchyKernel α μ := by
  simp only [cauchyKernel_def, neg_sq]

theorem cauchyKernel_pos {α : ℝ} (hα : 0 < α) (μ : ℝ) : 0 < cauchyKernel α μ := by
  rw [cauchyKernel_def]
  exact mul_pos (one_div_pos.mpr Real.pi_pos) (div_pos (half_pos hα) (by positivity))

theorem continuous_cauchyKernel (α : ℝ) : Continuous (cauchyKernel α) := by
  by_cases hα : α = 0
  · subst hα
    rw [show cauchyKernel 0 = fun _ ↦ 0 from funext cauchyKernel_zero]
    exact continuous_const
  · rw [show cauchyKernel α = fun μ ↦ (1 / Real.pi) * ((α / 2) / ((α / 2) ^ 2 + μ ^ 2)) from
      funext (cauchyKernel_def α)]
    exact continuous_const.mul (Continuous.div continuous_const (by fun_prop) fun μ ↦
      (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (div_ne_zero hα two_ne_zero))
        (sq_nonneg μ)).ne')

private theorem cauchyKernel_eq_mul_inv (α : ℝ) (hα : α ≠ 0) (μ : ℝ) :
    cauchyKernel α μ = (1 / (Real.pi * (α / 2))) * (1 + ((α / 2)⁻¹ * μ) ^ 2)⁻¹ := by
  rw [cauchyKernel_def]; field_simp [div_ne_zero hα two_ne_zero, Real.pi_ne_zero]

theorem integrable_cauchyKernel (α : ℝ) : Integrable (cauchyKernel α) := by
  by_cases hα : α = 0
  · subst hα; rw [show cauchyKernel 0 = fun _ ↦ 0 from funext cauchyKernel_zero]
    exact integrable_zero ℝ ℝ volume
  · rw [show cauchyKernel α =
        fun μ ↦ (1 / (Real.pi * (α / 2))) * (1 + ((α / 2)⁻¹ * μ) ^ 2)⁻¹
      from funext (cauchyKernel_eq_mul_inv α hα)]
    exact (integrable_inv_one_add_mul_sq (inv_ne_zero (div_ne_zero hα two_ne_zero))).const_mul _

theorem integral_cauchyKernel {α : ℝ} (hα : 0 < α) : ∫ μ : ℝ, cauchyKernel α μ = 1 := by
  rw [show cauchyKernel α = fun μ ↦ (1 / (Real.pi * (α / 2))) * (1 + ((α / 2)⁻¹ * μ) ^ 2)⁻¹
      from funext (cauchyKernel_eq_mul_inv α hα.ne'), integral_const_mul,
    integral_univ_inv_one_add_mul_sq, abs_of_pos (inv_pos.mpr (half_pos hα)), div_inv_eq_mul]
  field_simp [Real.pi_ne_zero, hα.ne']

theorem integral_cauchyKernel_of_neg {α : ℝ} (hα : α < 0) : ∫ μ : ℝ, cauchyKernel α μ = -1 := by
  rw [show cauchyKernel α = fun μ ↦ -cauchyKernel (-α) μ from funext fun μ ↦ by
      rw [cauchyKernel_neg_param, neg_neg],
    integral_neg, integral_cauchyKernel (neg_pos.mpr hα)]

theorem fourier_ofReal_eq_phys (f : ℝ → ℝ) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (f x : ℂ)) ξ =
      ∫ x : ℝ, Complex.exp (Complex.I * (x * (-2 * Real.pi * ξ) : ℝ)) * (f x : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only; rw [smul_eq_mul]; congr 2; push_cast; ring

/-- Real mathlib Fourier transform of `cauchyKernel α` for `0 < α`:
`𝓕 (cauchyKernel α) ξ = exp (-(π * α * |ξ|))`. -/
theorem fourier_cauchyKernel_real {α : ℝ} (hα : 0 < α) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (cauchyKernel α x : ℂ)) ξ =
      ((Real.exp (-(Real.pi * α * |ξ|)) : ℝ) : ℂ) := by
  let a : ℝ := Real.pi * α
  have ha : 0 < a := mul_pos Real.pi_pos hα
  let g : ℝ → ℂ := fun t : ℝ ↦ (Real.exp (-(a * |t|)) : ℂ)
  have hg_int : Integrable g := (TauCeti.integrable_exp_neg_mul_abs ha).ofReal
  have hFg : 𝓕 g = fun x : ℝ ↦ (cauchyKernel α x : ℂ) := by
    ext x; rw [TauCeti.fourier_exp_neg_mul_abs ha x, cauchyKernel_def]; dsimp [a]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hinv := (Complex.continuous_ofReal.comp (by fun_prop : Continuous fun t ↦
    Real.exp (-(a * |t|)))).fourierInv_fourier_eq hg_int (hFg ▸ (integrable_cauchyKernel α).ofReal)
  have hg_comp : g = Complex.ofReal ∘ fun t : ℝ ↦ Real.exp (-(a * |t|)) := rfl
  rw [show 𝓕 (fun x : ℝ ↦ (cauchyKernel α x : ℂ)) ξ = 𝓕⁻ (𝓕 g) (-ξ) by
      rw [hFg, Real.fourierInv_eq_fourier_neg, neg_neg],
    hg_comp, congrFun hinv (-ξ)]
  simp [a]

/-- Physicist's Fourier transform of `cauchyKernel α` for `0 < α`:
`∫ x, exp (I * x * ω) * cauchyKernel α x = exp (-(α / 2) * |ω|)`. -/
theorem fourier_cauchyKernel {α : ℝ} (hα : 0 < α) (ω : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * (x * ω : ℝ)) * (cauchyKernel α x : ℂ) =
      ((Real.exp (-(α / 2) * |ω|) : ℝ) : ℂ) := by
  have hF := fourier_cauchyKernel_real hα (-(ω / (2 * Real.pi)))
  rw [fourier_ofReal_eq_phys,
    show -2 * Real.pi * -(ω / (2 * Real.pi)) = ω by field_simp [Real.pi_ne_zero]] at hF
  rw [hF]; congr 2; rw [abs_neg, abs_div, abs_of_pos (mul_pos two_pos Real.pi_pos)]
  field_simp [Real.pi_ne_zero]

theorem fourier_cauchyKernel_general (α ω : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * (x * ω : ℝ)) * (cauchyKernel α x : ℂ) =
      if 0 < α then ((Real.exp (-(α / 2) * |ω|) : ℝ) : ℂ)
      else if α < 0 then -((Real.exp ((α / 2) * |ω|) : ℝ) : ℂ)
      else 0 := by
  split_ifs with hpos hneg
  · exact fourier_cauchyKernel hpos ω
  · have hcongr :
        (∫ x : ℝ, Complex.exp (Complex.I * (x * ω : ℝ)) * (cauchyKernel α x : ℂ)) =
          -(∫ x : ℝ, Complex.exp (Complex.I * (x * ω : ℝ)) * (cauchyKernel (-α) x : ℂ)) := by
      rw [← integral_neg]; exact integral_congr_ae (.of_forall fun x ↦ by
        dsimp only; rw [show cauchyKernel α x = -cauchyKernel (-α) x by
          rw [cauchyKernel_neg_param, neg_neg]]; push_cast; ring)
    rw [hcongr, fourier_cauchyKernel (neg_pos.mpr hneg) ω]; congr 3; ring
  · have hα0 : α = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg); subst hα0; simp

theorem cauchyKernel_abs_le {α : ℝ} (hα : α ≠ 0) (x : ℝ) :
    |cauchyKernel α x| ≤ 2 / (Real.pi * |α|) := by
  rw [cauchyKernel_def, abs_mul, abs_of_pos (one_div_pos.mpr Real.pi_pos), abs_div]
  have hden : (|α| / 2) ^ 2 ≤ (α / 2) ^ 2 + x ^ 2 := by nlinarith [sq_abs α, sq_nonneg x]
  have hp : 0 < (|α| / 2) ^ 2 := sq_pos_of_ne_zero (div_ne_zero (abs_ne_zero.mpr hα) two_ne_zero)
  have h1 : |α / 2| / |(α / 2) ^ 2 + x ^ 2| ≤ (|α| / 2) / (|α| / 2) ^ 2 := by
    rw [abs_of_pos (hp.trans_le hden), abs_div, abs_two]
    exact div_le_div_of_nonneg_left (by positivity) hp hden
  exact (mul_le_mul_of_nonneg_left h1 (one_div_pos.mpr Real.pi_pos).le).trans_eq
    (by field_simp [Real.pi_ne_zero, abs_ne_zero.mpr hα])

private theorem kernel_conv_eq_convolution (k f : ℝ → ℝ) :
    (fun μ : ℝ ↦ ∫ lam : ℝ, k (μ - lam) * f lam) = (f ⋆[ContinuousLinearMap.mul ℝ ℝ] k) := by
  ext μ; rw [MeasureTheory.convolution_def]
  exact integral_congr_ae (.of_forall fun lam ↦ by simp [mul_comm])

theorem integrable_kernel_conv_mul {k f : ℝ → ℝ} {C : ℝ} (hk_cont : Continuous k)
    (hk_bdd : ∀ x : ℝ, |k x| ≤ C) (hf : Integrable f) (μ : ℝ) :
    Integrable (fun lam ↦ k (μ - lam) * f lam) :=
  hf.bdd_mul (c := C) (hk_cont.comp (continuous_const.sub continuous_id)).aestronglyMeasurable
    (.of_forall fun lam ↦ by simpa [Real.norm_eq_abs] using hk_bdd (μ - lam))

theorem integrable_kernel_conv {k f : ℝ → ℝ} (hk_int : Integrable k) (hf : Integrable f) :
    Integrable (fun μ : ℝ ↦ ∫ lam : ℝ, k (μ - lam) * f lam) := by
  rw [kernel_conv_eq_convolution]
  exact hf.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) hk_int

theorem continuous_kernel_conv {k f : ℝ → ℝ} {C : ℝ} (hk_cont : Continuous k)
    (hk_bdd : ∀ x : ℝ, |k x| ≤ C) (hf : Integrable f) :
    Continuous (fun μ : ℝ ↦ ∫ lam : ℝ, k (μ - lam) * f lam) := by
  rw [kernel_conv_eq_convolution]
  exact BddAbove.continuous_convolution_right_of_integrable (ContinuousLinearMap.mul ℝ ℝ)
    ⟨C, fun y ⟨x, hx⟩ ↦ hx ▸ by simpa [Real.norm_eq_abs] using hk_bdd x⟩ hf hk_cont

theorem fourier_kernel_conv_real {k f : ℝ → ℝ} {C : ℝ} (hk_cont : Continuous k)
    (hk_int : Integrable k) (hk_bdd : ∀ x : ℝ, |k x| ≤ C) (hf : Integrable f) (ξ : ℝ) :
    𝓕 (fun μ : ℝ ↦ ((∫ lam : ℝ, k (μ - lam) * f lam : ℝ) : ℂ)) ξ =
      𝓕 (fun x : ℝ ↦ (k x : ℂ)) ξ * 𝓕 (fun x : ℝ ↦ (f x : ℂ)) ξ := by
  have heq : (fun μ : ℝ ↦ ((∫ lam : ℝ, k (μ - lam) * f lam : ℝ) : ℂ)) =
      ((fun x ↦ (f x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun x ↦ (k x : ℂ))) := by
    ext μ; rw [MeasureTheory.convolution_def]
    exact (Complex.ofRealCLM.integral_comp_comm
      (integrable_kernel_conv_mul hk_cont hk_bdd hf μ)).symm.trans
      (integral_congr_ae (.of_forall fun lam ↦ by simp [mul_comm]))
  rw [heq]; exact (Real.fourier_mul_convolution_eq hf.ofReal hk_int.ofReal ξ).trans (mul_comm _ _)

theorem fourier_ofReal_add {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ ((f x + g x : ℝ) : ℂ)) ξ =
      𝓕 (fun x : ℝ ↦ (f x : ℂ)) ξ + 𝓕 (fun x : ℝ ↦ (g x : ℂ)) ξ := by
  simp only [Real.fourier_eq, Complex.ofReal_add, smul_add]
  exact integral_add ((Real.fourierIntegral_convergent_iff ξ).mpr hf.ofReal)
    ((Real.fourierIntegral_convergent_iff ξ).mpr hg.ofReal)

theorem fourier_ofReal_sub {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ ((f x - g x : ℝ) : ℂ)) ξ =
      𝓕 (fun x : ℝ ↦ (f x : ℂ)) ξ - 𝓕 (fun x : ℝ ↦ (g x : ℂ)) ξ := by
  simp only [Real.fourier_eq, Complex.ofReal_sub, smul_sub]
  exact integral_sub ((Real.fourierIntegral_convergent_iff ξ).mpr hf.ofReal)
    ((Real.fourierIntegral_convergent_iff ξ).mpr hg.ofReal)

theorem fourier_ofReal_const_mul (c : ℝ) (f : ℝ → ℝ) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ ((c * f x : ℝ) : ℂ)) ξ = (c : ℂ) * 𝓕 (fun x : ℝ ↦ (f x : ℂ)) ξ := by
  rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul,
    ← integral_const_mul]
  exact integral_congr_ae (.of_forall fun x ↦ by
    dsimp only; rw [smul_eq_mul, smul_eq_mul]; push_cast; ring)

theorem continuous_add_fun {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ f x + g x) := hf.add hg

theorem integrable_add_fun {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun x ↦ f x + g x) := hf.add hg

theorem eq_of_fourier_eq {f g : ℝ → ℝ} (hf_c : Continuous f) (hf_i : Integrable f)
    (hg_c : Continuous g) (hg_i : Integrable g)
    (hFg_i : Integrable (𝓕 (fun x : ℝ ↦ (g x : ℂ))))
    (hF : 𝓕 (fun x : ℝ ↦ (f x : ℂ)) = 𝓕 (fun x : ℝ ↦ (g x : ℂ))) (μ : ℝ) : f μ = g μ := by
  have hL := (Complex.continuous_ofReal.comp hf_c).fourierInv_fourier_eq hf_i.ofReal (hF ▸ hFg_i)
  have hR := (Complex.continuous_ofReal.comp hg_c).fourierInv_fourier_eq hg_i.ofReal hFg_i
  exact Complex.ofReal_inj.mp (congr_fun (hL.symm.trans (congrArg 𝓕⁻ hF |>.trans hR)) μ)

theorem kernel_conv_assoc {g k f : ℝ → ℝ} {Cg Ck : ℝ}
    (hg_c : Continuous g) (hg_i : Integrable g) (hg_b : ∀ x : ℝ, |g x| ≤ Cg)
    (hk_c : Continuous k) (hk_b : ∀ x : ℝ, |k x| ≤ Ck) (hf : Integrable f) (μ : ℝ) :
    (∫ x : ℝ, k (μ - x) * (∫ lam : ℝ, g (x - lam) * f lam)) =
      ∫ lam : ℝ, (∫ x : ℝ, k (μ - lam - x) * g x) * f lam := by
  let M : ContinuousLinearMap (RingHom.id ℝ) ℝ (ℝ →L[ℝ] ℝ) := ContinuousLinearMap.mul ℝ ℝ
  have hk_nb : ∀ z : ℝ, |‖k z‖| ≤ max Ck 0 := fun z ↦ by
    rw [abs_norm, Real.norm_eq_abs]; exact (hk_b z).trans (le_max_left _ _)
  have hfg : ∀ᵐ y ∂(volume : Measure ℝ), ConvolutionExistsAt f g y M volume := .of_forall fun y ↦ by
    change Integrable (fun lam ↦ f lam * g (y - lam))
    simpa only [mul_comm] using integrable_kernel_conv_mul hg_c hg_b hf y
  have hgk : ∀ᵐ x ∂(volume : Measure ℝ),
      ConvolutionExistsAt (fun u ↦ ‖g u‖) (fun u ↦ ‖k u‖) x M volume := .of_forall fun x ↦ by
    change Integrable (fun u ↦ ‖g u‖ * ‖k (x - u)‖)
    simpa only [mul_comm] using integrable_kernel_conv_mul hk_c.norm hk_nb hg_i.norm x
  have hnorm_cont : Continuous ((fun u ↦ ‖g u‖) ⋆[M] fun u ↦ ‖k u‖) :=
    BddAbove.continuous_convolution_right_of_integrable M ⟨max Ck 0, fun y ⟨x, hx⟩ ↦ hx ▸ by
      dsimp only; rw [norm_norm, Real.norm_eq_abs]; exact (hk_b x).trans (le_max_left _ _)⟩
      hg_i.norm hk_c.norm
  have hnorm_bdd : ∀ y : ℝ, |((fun u ↦ ‖g u‖) ⋆[M] fun u ↦ ‖k u‖) y| ≤
      max Ck 0 * ∫ u : ℝ, ‖g u‖ := fun y ↦ by
    rw [MeasureTheory.convolution_def]; simp only [ContinuousLinearMap.mul_apply', M]
    rw [abs_of_nonneg (integral_nonneg fun u ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hi : Integrable (fun u : ℝ ↦ ‖g u‖ * ‖k (y - u)‖) := by
      simpa only [mul_comm] using integrable_kernel_conv_mul hk_c.norm hk_nb hg_i.norm y
    calc ∫ u : ℝ, ‖g u‖ * ‖k (y - u)‖ ≤ ∫ u : ℝ, ‖g u‖ * max Ck 0 :=
          integral_mono hi (hg_i.norm.mul_const _) fun u ↦
            mul_le_mul_of_nonneg_left
              (by simpa [Real.norm_eq_abs] using hk_nb (y - u)) (norm_nonneg _)
      _ = max Ck 0 * ∫ u : ℝ, ‖g u‖ := by rw [integral_mul_const, mul_comm]
  have hfgk : ConvolutionExistsAt (fun u ↦ ‖f u‖)
      ((fun u ↦ ‖g u‖) ⋆[M] fun u ↦ ‖k u‖) μ M volume := by
    change Integrable (fun u ↦ ‖f u‖ * ((fun v ↦ ‖g v‖) ⋆[M] fun v ↦ ‖k v‖) (μ - u))
    simpa only [mul_comm] using integrable_kernel_conv_mul hnorm_cont hnorm_bdd hf.norm μ
  have hassoc := MeasureTheory.convolution_assoc M M M M (fun x y z ↦ mul_assoc x y z)
    hf.aestronglyMeasurable hg_c.aestronglyMeasurable hk_c.aestronglyMeasurable
    hfg hgk hfgk (x₀ := μ)
  have hL : (∫ x : ℝ, k (μ - x) * (∫ lam : ℝ, g (x - lam) * f lam)) = ((f ⋆[M] g) ⋆[M] k) μ := by
    rw [MeasureTheory.convolution_def]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [ContinuousLinearMap.mul_apply', MeasureTheory.convolution_def, M]
    rw [mul_comm (k (μ - x))]
    congr 1
    exact integral_congr_ae (.of_forall fun t : ℝ ↦ mul_comm (g (x - t)) (f t))
  have hR : (f ⋆[M] (g ⋆[M] k)) μ = ∫ lam : ℝ, (∫ x : ℝ, k (μ - lam - x) * g x) * f lam := by
    rw [MeasureTheory.convolution_def]; refine integral_congr_ae (.of_forall fun lam ↦ ?_)
    simp only [ContinuousLinearMap.mul_apply', MeasureTheory.convolution_def, M]
    rw [mul_comm (f lam)]
    congr 1
    exact integral_congr_ae (.of_forall fun t : ℝ ↦ mul_comm (g t) (k (μ - lam - t)))
  exact hL.trans (hassoc.trans hR)

theorem integrable_cauchyKernel_mul {f : ℝ → ℝ} (hf : Integrable f) (α μ : ℝ) :
    Integrable (fun lam ↦ cauchyKernel α (μ - lam) * f lam) := by
  by_cases hα : α = 0
  · subst hα; simp_rw [cauchyKernel_zero, zero_mul]; exact integrable_zero ℝ ℝ volume
  · exact integrable_kernel_conv_mul (continuous_cauchyKernel α) (cauchyKernel_abs_le hα) hf μ

theorem integrable_bracketOp {f : ℝ → ℝ} (hf : Integrable f) (α : ℝ) :
    Integrable (bracketOp α f) := by
  rw [show bracketOp α f = fun μ ↦ ∫ lam : ℝ, cauchyKernel α (μ - lam) * f lam from
    funext (bracketOp_def α f)]
  exact integrable_kernel_conv (integrable_cauchyKernel α) hf

theorem continuous_bracketOp {f : ℝ → ℝ} (hf : Integrable f) (α : ℝ) :
    Continuous (bracketOp α f) := by
  rw [show bracketOp α f = fun μ ↦ ∫ lam : ℝ, cauchyKernel α (μ - lam) * f lam from
    funext (bracketOp_def α f)]
  by_cases hα : α = 0
  · subst hα; simp_rw [cauchyKernel_zero, zero_mul, integral_zero]; exact continuous_const
  · exact continuous_kernel_conv (continuous_cauchyKernel α) (cauchyKernel_abs_le hα) hf

theorem fourier_bracketOp_real {f : ℝ → ℝ} (hf : Integrable f) (α ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (bracketOp α f x : ℂ)) ξ =
      𝓕 (fun x : ℝ ↦ (cauchyKernel α x : ℂ)) ξ * 𝓕 (fun x : ℝ ↦ (f x : ℂ)) ξ := by
  rw [show (fun x : ℝ ↦ (bracketOp α f x : ℂ)) =
      fun μ : ℝ ↦ ((∫ lam : ℝ, cauchyKernel α (μ - lam) * f lam : ℝ) : ℂ) by
    ext μ; rw [bracketOp_def]]
  by_cases hα : α = 0
  · subst hα; simp_rw [cauchyKernel_zero, zero_mul, integral_zero, Complex.ofReal_zero]
    rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]; simp
  · exact fourier_kernel_conv_real (continuous_cauchyKernel α) (integrable_cauchyKernel α)
      (cauchyKernel_abs_le hα) hf ξ

/-- Cauchy kernel semigroup convolution identity:
`bracketOp α (cauchyKernel β) μ = cauchyKernel (α + β) μ` for `0 < α, 0 < β`. -/
theorem bracketOp_cauchyKernel {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (μ : ℝ) :
    bracketOp α (cauchyKernel β) μ = cauchyKernel (α + β) μ := by
  refine eq_of_fourier_eq (continuous_bracketOp (integrable_cauchyKernel β) α)
    (integrable_bracketOp (integrable_cauchyKernel β) α) (continuous_cauchyKernel (α + β))
    (integrable_cauchyKernel (α + β)) ?_ ?_ μ
  · rw [show 𝓕 (fun x : ℝ ↦ (cauchyKernel (α + β) x : ℂ)) =
        fun ξ : ℝ ↦ (Real.exp (-(Real.pi * (α + β) * |ξ|)) : ℂ) from
      funext (fourier_cauchyKernel_real (add_pos hα hβ))]
    exact (TauCeti.integrable_exp_neg_mul_abs (mul_pos Real.pi_pos (add_pos hα hβ))).ofReal
  · ext ξ; rw [fourier_bracketOp_real (integrable_cauchyKernel β) α ξ,
      fourier_cauchyKernel_real hα ξ, fourier_cauchyKernel_real hβ ξ,
      fourier_cauchyKernel_real (add_pos hα hβ) ξ]
    push_cast; rw [← Complex.exp_add]; congr 2; ring

/-! ### 2. Takahashi Kernel and Fourier Transform -/

theorem takahashiKernel_neg (μ : ℝ) : takahashiKernel (-μ) = takahashiKernel μ := by
  simp [takahashiKernel_def]

theorem takahashiKernel_pos (μ : ℝ) : 0 < takahashiKernel μ := by
  rw [takahashiKernel_def]; exact one_div_pos.mpr (mul_pos two_pos (Real.cosh_pos _))

theorem continuous_takahashiKernel : Continuous takahashiKernel := by
  rw [show takahashiKernel = fun μ ↦ 1 / (2 * Real.cosh (Real.pi * μ)) from
    funext takahashiKernel_def]
  exact continuous_const.div (continuous_const.mul (by fun_prop)) fun _ ↦
    (mul_pos two_pos (Real.cosh_pos _)).ne'

private lemma takahashiKernel_le_exp (μ : ℝ) :
    takahashiKernel μ ≤ Real.exp (-(Real.pi * |μ|)) := by
  rw [takahashiKernel_def, Real.cosh_eq]
  have hexp : Real.exp (Real.pi * |μ|) ≤ Real.exp (Real.pi * μ) + Real.exp (-(Real.pi * μ)) := by
    rcases le_total 0 μ with hμ | hμ
    · rw [abs_of_nonneg hμ]; linarith [Real.exp_pos (-(Real.pi * μ))]
    · rw [abs_of_nonpos hμ, mul_neg]; linarith [Real.exp_pos (Real.pi * μ)]
  rw [show 2 * ((Real.exp (Real.pi * μ) + Real.exp (-(Real.pi * μ))) / 2) =
      Real.exp (Real.pi * μ) + Real.exp (-(Real.pi * μ)) by ring, one_div]
  exact (inv_anti₀ (Real.exp_pos _) hexp).trans_eq (Real.exp_neg _).symm

theorem takahashiKernel_le_half (x : ℝ) : |takahashiKernel x| ≤ 1 / 2 := by
  rw [abs_of_pos (takahashiKernel_pos x), takahashiKernel_def]
  exact one_div_le_one_div_of_le zero_lt_two
    (by linarith [Real.one_le_cosh (Real.pi * x)])

theorem integrable_takahashiKernel : Integrable takahashiKernel :=
  (TauCeti.integrable_exp_neg_mul_abs Real.pi_pos).mono'
    continuous_takahashiKernel.aestronglyMeasurable (.of_forall fun μ ↦ by
      rw [Real.norm_of_nonneg (takahashiKernel_pos μ).le]; exact takahashiKernel_le_exp μ)

theorem integral_takahashiKernel : ∫ μ : ℝ, takahashiKernel μ = 1 / 2 := by
  let F : ℝ → ℝ := fun μ ↦ Real.arctan (Real.exp (Real.pi * μ)) / Real.pi
  have hderiv : ∀ μ : ℝ, HasDerivAt F (takahashiKernel μ) μ := fun μ ↦ by
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (Real.pi * t))
        (Real.exp (Real.pi * μ) * Real.pi) μ := by
      simpa [mul_comm] using ((hasDerivAt_id μ).const_mul Real.pi).exp
    convert (hexp.arctan).div_const Real.pi using 1
    rw [takahashiKernel_def, Real.cosh_eq, Real.exp_neg]
    field_simp [Real.pi_ne_zero, (Real.exp_pos (Real.pi * μ)).ne']; ring
  have hbot : Tendsto F atBot (𝓝 0) := by
    simpa [F, Real.arctan_zero] using ((Real.continuous_arctan.tendsto 0).comp
      (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot Real.pi_pos))).div_const Real.pi
  have htop : Tendsto F atTop (𝓝 (1 / 2)) := by
    rw [show (1 / 2 : ℝ) = (Real.pi / 2) / Real.pi by field_simp [Real.pi_ne_zero]]
    exact ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp
      (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop Real.pi_pos))).div_const Real.pi
  simpa using MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv integrable_takahashiKernel
    hbot htop

private lemma takahashiKernel_hasSum_pairs {x : ℝ} (hx : x ≠ 0) :
    HasSum (fun n : ℕ ↦ Real.exp (-((4 * n + 1 : ℝ) * Real.pi * |x|)) -
      Real.exp (-((4 * n + 3 : ℝ) * Real.pi * |x|))) (takahashiKernel x) := by
  let r : ℝ := Real.exp (-(Real.pi * |x|))
  have hr_pos : 0 < r := Real.exp_pos _
  have hr_lt : r < 1 := Real.exp_lt_one_iff.mpr
    (neg_neg_of_pos (mul_pos Real.pi_pos (abs_pos.mpr hx)))
  have hgeom := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ r ^ 4)
    (pow_lt_one₀ hr_pos.le hr_lt (by norm_num))).mul_left (r - r ^ 3)
  have heq_fn : (fun n : ℕ ↦ (r - r ^ 3) * (r ^ 4) ^ n) = fun n : ℕ ↦
      Real.exp (-((4 * (n : ℝ) + 1) * Real.pi * |x|)) -
        Real.exp (-((4 * (n : ℝ) + 3) * Real.pi * |x|)) := by
    ext n; dsimp [r]
    rw [sub_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul,
      ← Real.exp_add]; congr 2 <;> ring
  rw [heq_fn] at hgeom
  convert hgeom using 1
  rw [takahashiKernel_def, ← Real.cosh_abs (Real.pi * x), abs_mul, abs_of_pos Real.pi_pos,
    Real.cosh_eq, show Real.exp (Real.pi * |x|) = r⁻¹ by dsimp [r]; rw [Real.exp_neg, inv_inv]]
  change 1 / (2 * ((r⁻¹ + r) / 2)) = (r - r ^ 3) * (1 - r ^ 4)⁻¹
  have hr4 : 1 - r ^ 4 ≠ 0 := (sub_pos.mpr (pow_lt_one₀ hr_pos.le hr_lt (by norm_num))).ne'
  field_simp [hr_pos.ne', hr4, show r⁻¹ + r ≠ 0 by positivity]; ring

private lemma pair_exp_norm_integral_summable (ω : ℝ) :
    Summable fun n : ℕ ↦ ∫ x : ℝ, ‖Complex.exp (Complex.I * (x * ω : ℝ)) *
      ((Real.exp (-((4 * n + 1 : ℝ) * Real.pi * |x|)) -
        Real.exp (-((4 * n + 3 : ℝ) * Real.pi * |x|)) : ℝ) : ℂ)‖ := by
  have heq : (fun n : ℕ ↦ ∫ x : ℝ, ‖Complex.exp (Complex.I * (x * ω : ℝ)) *
        ((Real.exp (-((4 * n + 1 : ℝ) * Real.pi * |x|)) -
          Real.exp (-((4 * n + 3 : ℝ) * Real.pi * |x|)) : ℝ) : ℂ)‖) =
      fun n : ℕ ↦ 4 / (Real.pi * ((4 * n + 1 : ℝ) * (4 * n + 3 : ℝ))) := by
    ext n; have ha1 : 0 < (4 * n + 1 : ℝ) * Real.pi := by positivity
    have ha2 : 0 < (4 * n + 3 : ℝ) * Real.pi := by positivity
    have hc : ∀ x : ℝ, ‖Complex.exp (Complex.I * (x * ω : ℝ)) *
          ((Real.exp (-((4 * n + 1 : ℝ) * Real.pi * |x|)) -
            Real.exp (-((4 * n + 3 : ℝ) * Real.pi * |x|)) : ℝ) : ℂ)‖ =
        Real.exp (-((4 * n + 1 : ℝ) * Real.pi * |x|)) -
          Real.exp (-((4 * n + 3 : ℝ) * Real.pi * |x|)) := fun x ↦ by
      rw [Complex.norm_mul, Complex.norm_exp, show (Complex.I * (x * ω : ℝ)).re = 0 by simp,
        Real.exp_zero, one_mul, Complex.norm_real, Real.norm_of_nonneg]
      rw [sub_nonneg, Real.exp_le_exp]; nlinarith [abs_nonneg x, Real.pi_pos]
    rw [integral_congr_ae (.of_forall hc), integral_sub
        (TauCeti.integrable_exp_neg_mul_abs ha1) (TauCeti.integrable_exp_neg_mul_abs ha2),
      TauCeti.integral_exp_neg_mul_abs ha1, TauCeti.integral_exp_neg_mul_abs ha2]
    field_simp [Real.pi_ne_zero, show (4 * (n : ℝ) + 1) ≠ 0 by positivity,
      show (4 * (n : ℝ) + 3) ≠ 0 by positivity]; ring
  rw [heq]
  have hb : Summable fun n : ℕ ↦ 4 / (Real.pi * ((n + 1 : ℝ) ^ 2)) := by
    simpa [div_eq_mul_inv, mul_inv, mul_comm, mul_left_comm, mul_assoc, Nat.cast_add,
      Nat.cast_one] using ((summable_nat_add_iff 1).mpr
        ((@Real.summable_nat_pow_inv 2).mpr one_lt_two)).mul_left (4 / Real.pi)
  exact hb.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (mul_le_mul_of_nonneg_left
      (by nlinarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]) Real.pi_pos.le)

private lemma quarter_plus_I_mem_integerComplement (ω : ℝ) :
    (1 / 4 : ℂ) + Complex.I * ((ω / (4 * Real.pi) : ℝ) : ℂ) ∈ Complex.integerComplement := by
  rintro ⟨k, hk⟩
  have hre := congrArg Complex.re hk
  simp only [Complex.intCast_re, Complex.add_re, one_div, Complex.inv_re, Complex.ofReal_re,
    Complex.normSq_ofNat, Complex.re_ofNat, Complex.mul_re, Complex.I_re, zero_mul,
    Complex.I_im, Complex.ofReal_im] at hre
  have hk_real : (4 : ℝ) * (k : ℝ) = 1 := by linarith
  have hk_int : (4 * k : ℤ) = 1 := by exact_mod_cast hk_real
  omega

private lemma quarter_inv_pair (ω : ℝ) (k : ℤ) :
    (1 / ((1 / 4 : ℂ) + Complex.I * ((ω / (4 * Real.pi) : ℝ) : ℂ) + (k : ℂ)) +
      1 / ((1 / 4 : ℂ) - Complex.I * ((ω / (4 * Real.pi) : ℝ) : ℂ) + (k : ℂ))) / (4 * Real.pi) =
      (((2 * ((4 * (k : ℝ) + 1) * Real.pi)) /
        (((4 * (k : ℝ) + 1) * Real.pi) ^ 2 + ω ^ 2) : ℝ) : ℂ) := by
  let a : ℝ := (4 * (k : ℝ) + 1) * Real.pi
  have ha : a ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : (4 * k + 1 : ℤ) ≠ 0))
    Real.pi_ne_zero
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hm1 := quarter_plus_I_mem_integerComplement ω
  have hm2 : (1 / 4 : ℂ) - Complex.I * ((ω / (4 * Real.pi) : ℝ) : ℂ) ∈
      Complex.integerComplement := by
    simpa [sub_eq_add_neg, neg_div] using quarter_plus_I_mem_integerComplement (-ω)
  have hz1 : (1 / 4 : ℂ) + Complex.I * ((ω / (4 * Real.pi) : ℝ) : ℂ) + (k : ℂ) ≠ 0 := by
    simpa [add_assoc] using Complex.integerComplement_add_ne_zero hm1 k
  have hz2 : (1 / 4 : ℂ) - Complex.I * ((ω / (4 * Real.pi) : ℝ) : ℂ) + (k : ℂ) ≠ 0 := by
    simpa [sub_eq_add_neg, add_assoc] using Complex.integerComplement_add_ne_zero hm2 k
  have h1 : (a : ℂ) + Complex.I * (ω : ℂ) ≠ 0 := fun h ↦ ha (by simpa using congrArg Complex.re h)
  have h2 : (a : ℂ) - Complex.I * (ω : ℂ) ≠ 0 := fun h ↦ ha (by simpa using congrArg Complex.re h)
  have hden : (a : ℂ) ^ 2 + (ω : ℂ) ^ 2 ≠ 0 := by norm_cast; positivity
  have hL1 : (1 / ((1 / 4 : ℂ) + Complex.I * ((ω / (4 * Real.pi) : ℝ) : ℂ) + (k : ℂ))) /
      (4 * Real.pi) = 1 / ((a : ℂ) + Complex.I * (ω : ℂ)) := by
    dsimp [a]; push_cast at hz1 h1 ⊢; field_simp [hpi, hz1, h1]; ring
  have hL2 : (1 / ((1 / 4 : ℂ) - Complex.I * ((ω / (4 * Real.pi) : ℝ) : ℂ) + (k : ℂ))) /
      (4 * Real.pi) = 1 / ((a : ℂ) - Complex.I * (ω : ℂ)) := by
    dsimp [a]; push_cast at hz2 h2 ⊢; field_simp [hpi, hz2, h2]; ring
  rw [add_div, hL1, hL2]; change _ = (((2 * a / (a ^ 2 + ω ^ 2) : ℝ) : ℂ))
  have hprod : ((a : ℂ) + Complex.I * (ω : ℂ)) * ((a : ℂ) - Complex.I * (ω : ℂ)) =
      (a : ℂ) ^ 2 + (ω : ℂ) ^ 2 := by rw [← sq_sub_sq, mul_pow, Complex.I_sq]; ring
  push_cast; field_simp [h1, h2, hden]; rw [← hprod]; ring

/-- Physicist's Fourier transform of `takahashiKernel`:
`∫ x, exp (I * x * ω) * takahashiKernel x = 1 / (2 * cosh (ω / 2))`. -/
theorem fourier_takahashiKernel (ω : ℝ) :
    ∫ x : ℝ, Complex.exp (Complex.I * (x * ω : ℝ)) * (takahashiKernel x : ℂ) =
      1 / (2 * Complex.cosh ((ω / 2 : ℝ) : ℂ)) := by
  let g : ℕ → ℝ → ℂ := fun n x ↦ Complex.exp (Complex.I * (x * ω : ℝ)) *
    ((Real.exp (-((4 * n + 1 : ℝ) * Real.pi * |x|)) -
      Real.exp (-((4 * n + 3 : ℝ) * Real.pi * |x|)) : ℝ) : ℂ)
  have hg_int : ∀ n, Integrable (g n) := fun n ↦ by
    have ha1 : 0 < (4 * n + 1 : ℝ) * Real.pi := by positivity
    have ha2 : 0 < (4 * n + 3 : ℝ) * Real.pi := by positivity
    refine ((TauCeti.integrable_exp_mul_I_mul_exp_neg_mul_abs ha1 ω).sub
      (TauCeti.integrable_exp_mul_I_mul_exp_neg_mul_abs ha2 ω)).congr (.of_forall fun x ↦ ?_)
    dsimp [g]
    rw [show Complex.exp ((ω : ℂ) * x * Complex.I) = Complex.exp (Complex.I * (x * ω : ℝ)) by
      congr 1; push_cast; ring]
    push_cast; ring
  have hae : ∀ᵐ x ∂(volume : Measure ℝ),
      ∑' n : ℕ, g n x = Complex.exp (Complex.I * (x * ω : ℝ)) * (takahashiKernel x : ℂ) := by
    filter_upwards [show ∀ᵐ x ∂(volume : Measure ℝ), x ≠ 0 by rw [ae_iff]; simp] with x hx
    simpa [g] using (((takahashiKernel_hasSum_pairs hx).map Complex.ofRealCLM
      Complex.ofRealCLM.continuous).mul_left (Complex.exp (Complex.I * (x * ω : ℝ)))).tsum_eq
  rw [integral_congr_ae (hae.mono fun _ h ↦ h.symm),
    ← MeasureTheory.integral_tsum_of_summable_integral_norm
      hg_int (pair_exp_norm_integral_summable ω)]
  let b : ℕ → ℂ := fun k ↦
    (((2 * ((2 * k + 1 : ℝ) * Real.pi)) / (((2 * k + 1 : ℝ) * Real.pi) ^ 2 + ω ^ 2) : ℝ) : ℂ)
  have hterm : ∀ n : ℕ, ∫ x : ℝ, g n x = b (2 * n) - b (2 * n + 1) := fun n ↦ by
    have ha1 : 0 < (4 * n + 1 : ℝ) * Real.pi := by positivity
    have ha2 : 0 < (4 * n + 3 : ℝ) * Real.pi := by positivity
    rw [show g n = fun x : ℝ ↦
        Complex.exp ((ω : ℂ) * x * Complex.I) *
            (Real.exp (-(((4 * n + 1 : ℝ) * Real.pi) * |x|)) : ℂ) -
          Complex.exp ((ω : ℂ) * x * Complex.I) *
            (Real.exp (-(((4 * n + 3 : ℝ) * Real.pi) * |x|)) : ℂ) by
        ext x; dsimp [g]; rw [show Complex.I * (x * ω : ℝ) = (ω : ℂ) * x * Complex.I by
          push_cast; ring]; push_cast; ring,
      integral_sub (TauCeti.integrable_exp_mul_I_mul_exp_neg_mul_abs ha1 ω)
        (TauCeti.integrable_exp_mul_I_mul_exp_neg_mul_abs ha2 ω),
      TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs ha1 ω,
      TauCeti.integral_exp_mul_I_mul_exp_neg_mul_abs ha2 ω]
    dsimp [b]; congr 2 <;> push_cast <;> ring
  rw [tsum_congr hterm]
  let z₁ : ℂ := (1 / 4 : ℂ) + Complex.I * ((ω / (4 * Real.pi) : ℝ) : ℂ)
  let z₂ : ℂ := (1 / 4 : ℂ) - Complex.I * ((ω / (4 * Real.pi) : ℝ) : ℂ)
  have hz₁ := quarter_plus_I_mem_integerComplement ω
  have hz₂ : z₂ ∈ Complex.integerComplement := by
    simpa [z₂, sub_eq_add_neg, neg_div] using quarter_plus_I_mem_integerComplement (-ω)
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hcot_term : ∀ n : ℕ, (cotTerm z₁ n + cotTerm z₂ n) / (4 * Real.pi) =
      -b (2 * n + 1) + b (2 * n + 2) := fun n ↦ by
    have hm := quarter_inv_pair ω (-(n + 1 : ℤ))
    have hp := quarter_inv_pair ω (n + 1 : ℤ)
    have hsplit : (cotTerm z₁ n + cotTerm z₂ n) / (4 * Real.pi) =
        (1 / (z₁ + (-(n + 1 : ℤ) : ℂ)) + 1 / (z₂ + (-(n + 1 : ℤ) : ℂ))) / (4 * Real.pi) +
        (1 / (z₁ + ((n + 1 : ℤ) : ℂ)) + 1 / (z₂ + ((n + 1 : ℤ) : ℂ))) / (4 * Real.pi) := by
      dsimp [cotTerm]; push_cast; simp [sub_eq_add_neg]; ring
    dsimp [z₁, z₂, b] at hsplit ⊢; push_cast at hm hp hsplit ⊢; rw [hsplit, hm, hp]; ring
  have hcot_sum : Complex.cot ((Real.pi : ℂ) * z₁) + Complex.cot ((Real.pi : ℂ) * z₂) =
      2 / Complex.cosh ((ω / 2 : ℝ) : ℂ) := by
    have hAB_add : (Real.pi : ℂ) * z₁ + (Real.pi : ℂ) * z₂ = (Real.pi : ℂ) / 2 := by
      dsimp [z₁, z₂]; ring
    have hAB_sub : (Real.pi : ℂ) * z₁ - (Real.pi : ℂ) * z₂ = Complex.I * ((ω / 2 : ℝ) : ℂ) := by
      dsimp [z₁, z₂]; push_cast; field_simp [hpi]; ring
    have hsin_prod : 2 * (Complex.sin ((Real.pi : ℂ) * z₁) *
        Complex.sin ((Real.pi : ℂ) * z₂)) = Complex.cosh ((ω / 2 : ℝ) : ℂ) := by
      rw [← show Complex.cos ((Real.pi : ℂ) * z₁ - (Real.pi : ℂ) * z₂) -
            Complex.cos ((Real.pi : ℂ) * z₁ + (Real.pi : ℂ) * z₂) =
          2 * (Complex.sin ((Real.pi : ℂ) * z₁) * Complex.sin ((Real.pi : ℂ) * z₂)) by
          rw [Complex.cos_sub, Complex.cos_add]; ring,
        hAB_add, hAB_sub, Complex.cos_pi_div_two, sub_zero, mul_comm Complex.I, Complex.cos_mul_I]
    rw [Complex.cot, Complex.cot, div_add_div _ _ (_root_.sin_pi_mul_ne_zero hz₁)
        (_root_.sin_pi_mul_ne_zero hz₂),
      show Complex.cos ((Real.pi : ℂ) * z₁) * Complex.sin ((Real.pi : ℂ) * z₂) +
          Complex.sin ((Real.pi : ℂ) * z₁) * Complex.cos ((Real.pi : ℂ) * z₂) =
        Complex.sin ((Real.pi : ℂ) * z₁ + (Real.pi : ℂ) * z₂) by rw [Complex.sin_add]; ring,
      hAB_add, Complex.sin_pi_div_two, ← hsin_prod,
      ← mul_div_mul_left 1 (Complex.sin ((Real.pi : ℂ) * z₁) *
        Complex.sin ((Real.pi : ℂ) * z₂)) two_ne_zero, mul_one]
  have hRHS_series : 1 / (2 * Complex.cosh ((ω / 2 : ℝ) : ℂ)) =
      b 0 + ∑' n : ℕ, (-b (2 * n + 1) + b (2 * n + 2)) := by
    have hcot_add : (Real.pi : ℂ) * Complex.cot (Real.pi * z₁) +
        (Real.pi : ℂ) * Complex.cot (Real.pi * z₂) =
          (1 / z₁ + 1 / z₂) + ∑' n : ℕ, (cotTerm z₁ n + cotTerm z₂ n) := by
      rw [eq_add_of_sub_eq' (cot_series_rep' hz₁), eq_add_of_sub_eq' (cot_series_rep' hz₂)]
      change (1 / z₁ + ∑' n : ℕ, cotTerm z₁ n) + (1 / z₂ + ∑' n : ℕ, cotTerm z₂ n) = _
      rw [add_add_add_comm, ← (summable_cotTerm hz₁).tsum_add (summable_cotTerm hz₂)]
    rw [show 1 / (2 * Complex.cosh ((ω / 2 : ℝ) : ℂ)) =
          ((Real.pi : ℂ) * Complex.cot (Real.pi * z₁) +
            (Real.pi : ℂ) * Complex.cot (Real.pi * z₂)) / (4 * Real.pi) by
        rw [← mul_add, hcot_sum]; field_simp [hpi]; ring,
      hcot_add, add_div, show (1 / z₁ + 1 / z₂) / (4 * Real.pi) = b 0 by
        simpa [z₁, z₂, b] using quarter_inv_pair ω 0, div_eq_mul_inv, ← tsum_mul_right]
    exact congrArg _ (tsum_congr fun n ↦ by simpa [div_eq_mul_inv] using hcot_term n)
  have hsum_L : Summable (fun n : ℕ ↦ b (2 * n) - b (2 * n + 1)) := by
    rw [← summable_norm_iff, show (fun n : ℕ ↦ ‖b (2 * n) - b (2 * n + 1)‖) =
        fun n : ℕ ↦ ‖∫ x : ℝ, g n x‖ from funext fun n ↦ congrArg norm (hterm n).symm]
    exact (pair_exp_norm_integral_summable ω).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun n ↦ norm_integral_le_integral_norm _)
  have hsum_R : Summable (fun n : ℕ ↦ -b (2 * n + 1) + b (2 * n + 2)) :=
    (((summable_cotTerm hz₁).add (summable_cotTerm hz₂)).div_const (4 * (Real.pi : ℂ))).congr
      hcot_term
  have hb_lim : Tendsto (fun N : ℕ ↦ b (2 * N + 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
        (((tendsto_natCast_atTop_atTop.const_mul_atTop four_pos).atTop_add
          (tendsto_const_nhds (x := (3 : ℝ)))).atTop_mul_const Real.pi_pos))
    dsimp [b]; rw [Complex.norm_real, Real.norm_of_nonneg (by positivity),
      show (2 * ((2 * N + 1 : ℕ) : ℝ) + 1) * Real.pi = (4 * (N : ℝ) + 3) * Real.pi by
        push_cast; ring]
    have hp : 0 < (4 * (N : ℝ) + 3) * Real.pi := by positivity
    exact (div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hp)
      (le_add_of_nonneg_right (sq_nonneg ω))).trans_eq (by field_simp [hp.ne'])
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range (N + 1), (b (2 * n) - b (2 * n + 1)) =
      (b 0 + ∑ n ∈ Finset.range N, (-b (2 * n + 1) + b (2 * n + 2))) - b (2 * N + 1) := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
      simp only [mul_add, mul_one]; ring
  have heq_lim := tendsto_nhds_unique
    ((hsum_L.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1))
    ((((tendsto_const_nhds (x := b 0)).add hsum_R.hasSum.tendsto_sum_nat).sub hb_lim).congr
      fun N ↦ (hpart N).symm)
  rw [sub_zero] at heq_lim; exact heq_lim.trans hRHS_series.symm

theorem fourier_takahashiKernel_real (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (takahashiKernel x : ℂ)) ξ =
      1 / (2 * Complex.cosh ((Real.pi * ξ : ℝ) : ℂ)) := by
  rw [fourier_ofReal_eq_phys, fourier_takahashiKernel (-2 * Real.pi * ξ)]
  congr 2; rw [← Complex.ofReal_cosh, ← Complex.ofReal_cosh]; congr 1
  rw [show -2 * Real.pi * ξ / 2 = -(Real.pi * ξ) by ring, Real.cosh_neg]

end Papers.arxiv_2508_19330

end

end
