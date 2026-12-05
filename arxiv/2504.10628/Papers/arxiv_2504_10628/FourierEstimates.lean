module

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Papers.arxiv_2504_10628.WeakDerivatives1D

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Distribution.SchwartzSpace.Fourier
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Unitary Fourier Transform, Derivative Bounds, and $L^1 * L^2$ Convolution

This module develops the one-dimensional harmonic analysis prerequisites used in
Efendiev–Vougalter (`arXiv:2504.10628`):

1. **Unitary $1/\sqrt{2\pi}$ Fourier transform and $L^\infty$ bounds**:
   - `fourier1D` and `fourier1DReal`: the unitary angular-frequency Fourier integral
     $\widehat{\phi}(p) = (2\pi)^{-1/2} \int_{-\infty}^\infty \phi(x) e^{-ipx}\,dx$, built on
     `MeasureTheory.bochnerFourier`, together with its unitary $L^2(\mathbb{R})$ extension
     `fourier1DLp` via `MeasureTheory.Lp.bochnerPlancherelEquivReal`.
   - `norm_fourier1D_le` and `norm_fourier1DReal_le`: the $L^1 \to L^\infty$ bound
     $\|\widehat{\phi}(p)\| \le (2\pi)^{-1/2} \|\phi\|_{L^1(\mathbb{R})}$.
2. **Sixth-derivative Fourier bound**:
   - `fourier1DReal_of_hasWeakLineDerivOn`, `fourier1DReal_of_hasWeakIterDeriv1D`, and
     `norm_pow_six_mul_fourier1DReal_le`:
     $\|p^6 \widehat{\phi}(p)\| \le (2\pi)^{-1/2} \|\phi^{(6)}\|_{L^1(\mathbb{R})}$.
3. **Young's $L^1 * L^2 \to L^2$ convolution and Fourier product law**:
   - `realConv`, `memLp_realConv_two`, `realConvLp`, `coeFn_realConvLp`, and
     `coeFn_fourier1DRealLp_realConv_ae`: for $G \in L^1(\mathbb{R})$ and $f \in L^2(\mathbb{R})$,
     $(G * f)(x) = \int_{-\infty}^\infty G(x - y) f(y)\,dy$ lies in $L^2(\mathbb{R})$ and
     $\widehat{G * f}(p) = \sqrt{2\pi}\,\widehat{G}(p)\,\widehat{f}(p)$ almost everywhere.

## Main declarations

* `fourier1D`, `fourier1DReal`, `fourier1DLp`, `fourier1DRealLp`
* `norm_fourier1D_le`, `norm_fourier1DReal_le`
* `fourier1DReal_of_hasWeakLineDerivOn`, `fourier1DReal_of_hasWeakIterDeriv1D`,
  `norm_pow_six_mul_fourier1DReal_le`
* `realConv`, `memLp_realConv_two`, `realConvLp`, `coeFn_realConvLp`,
  `coeFn_fourier1DRealLp_realConv_ae`

## Source correspondence

* Compiled source `main.tex` (`arXiv:2504.10628`):
  * `\label{ft}`: `fourier1D`, `fourier1DReal`, `fourier1DLp`.
  * `\label{fub}`: `norm_fourier1D_le`, `norm_fourier1DReal_le`.
  * `\label{fub1}`: `norm_pow_six_mul_fourier1DReal_le`.
  * `\label{hf}` (convolution Fourier identity): `realConv`, `coeFn_fourier1DRealLp_realConv_ae`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2504_10628

open Filter MeasureTheory Set TopologicalSpace
open scoped Convolution ENNReal FourierTransform InnerProductSpace Real Topology

/-! ### 1. Unitary $1/\sqrt{2\pi}$ Fourier Transform and $L^\infty$ Bounds -/

/-- The unitary one-dimensional angular-frequency Fourier integral
$\widehat{\phi}(p) = (2\pi)^{-1/2} \int_{-\infty}^\infty \phi(x) e^{-ipx}\,dx$. -/
@[expose] def fourier1D (φ : ℝ → ℂ) (p : ℝ) : ℂ :=
  MeasureTheory.bochnerFourier φ p

/-- Definitional unfolding of `fourier1D`. -/
theorem fourier1D_def (φ : ℝ → ℂ) (p : ℝ) :
    fourier1D φ p =
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
        ∫ x : ℝ, Complex.exp (-(x * p : ℝ) * Complex.I) • φ x := by
  simp [fourier1D, Module.finrank_self, mul_comm p]

/-- Evaluation formula for `fourier1D`. -/
@[simp, grind =]
theorem fourier1D_apply (φ : ℝ → ℂ) (p : ℝ) :
    fourier1D φ p =
      ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) •
        ∫ x : ℝ, Complex.exp (-(x * p : ℝ) * Complex.I) • φ x :=
  fourier1D_def φ p

/-- The unitary Fourier integral of a real-valued function $\phi : \mathbb{R} \to \mathbb{R}$. -/
@[expose] def fourier1DReal (φ : ℝ → ℝ) (p : ℝ) : ℂ :=
  fourier1D (fun x ↦ (φ x : ℂ)) p

/-- Definitional unfolding of `fourier1DReal`. -/
theorem fourier1DReal_def (φ : ℝ → ℝ) (p : ℝ) :
    fourier1DReal φ p = fourier1D (fun x ↦ (φ x : ℂ)) p :=
  rfl

/-- Evaluation formula for `fourier1DReal`. -/
@[simp, grind =]
theorem fourier1DReal_apply (φ : ℝ → ℝ) (p : ℝ) :
    fourier1DReal φ p = fourier1D (fun x ↦ (φ x : ℂ)) p :=
  rfl

/-- Unitary $L^2(\mathbb{R}; \mathbb{C})$ Plancherel equivalence for `fourier1D`. -/
@[expose] def fourier1DLp : Lp ℂ 2 (volume : Measure ℝ) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ

/-- Definitional unfolding of `fourier1DLp`. -/
theorem fourier1DLp_def :
    fourier1DLp = MeasureTheory.Lp.bochnerPlancherelEquivReal ℂ :=
  rfl

/-- Unitary $L^2$ Fourier transform applied to a real-valued $L^2(\mathbb{R})$ class. -/
@[expose] def fourier1DRealLp (f : Lp ℝ 2 (volume : Measure ℝ)) : Lp ℂ 2 (volume : Measure ℝ) :=
  fourier1DLp (Complex.ofRealCLM.compLp f)

/-- Definitional unfolding of `fourier1DRealLp`. -/
theorem fourier1DRealLp_def (f : Lp ℝ 2 (volume : Measure ℝ)) :
    fourier1DRealLp f = fourier1DLp (Complex.ofRealCLM.compLp f) :=
  rfl

/-- `fourier1DRealLp` preserves the $L^2(\mathbb{R})$ norm. -/
@[simp]
theorem norm_fourier1DRealLp (f : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖fourier1DRealLp f‖ = ‖f‖ := by
  rw [fourier1DRealLp_def, fourier1DLp_def, LinearIsometryEquiv.norm_map]
  have hsq : ‖Complex.ofRealCLM.compLp f‖ ^ 2 = ‖f‖ ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (Complex.ofRealCLM.compLp f),
      ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq f]
    refine integral_congr_ae ?_
    filter_upwards [Complex.ofRealCLM.coeFn_compLp f] with x hx
    simp [hx]
  nlinarith [norm_nonneg (Complex.ofRealCLM.compLp f), norm_nonneg f]

/-- On $L^1(\mathbb{R}) \cap L^2(\mathbb{R})$, `fourier1DRealLp` agrees almost everywhere with
`fourier1DReal`. -/
theorem coeFn_fourier1DRealLp_toLp {f : ℝ → ℝ} (hf : Integrable f volume)
    (hf₂ : MemLp f 2 volume) :
    (⇑(fourier1DRealLp (hf₂.toLp f)) : ℝ → ℂ) =ᵐ[volume] fourier1DReal f := by
  have hfC : Integrable (fun x ↦ (f x : ℂ)) volume := hf.ofReal
  have hfC₂ : MemLp (fun x ↦ (f x : ℂ)) 2 volume :=
    Complex.ofRealCLM.comp_memLp' hf₂
  have htoLp : Complex.ofRealCLM.compLp (hf₂.toLp f) = hfC₂.toLp (fun x ↦ (f x : ℂ)) :=
    Lp.ext (by
      filter_upwards [Complex.ofRealCLM.coeFn_compLp (hf₂.toLp f), hf₂.coeFn_toLp,
        hfC₂.coeFn_toLp] with x h1 h2 h3
      rw [h1, Complex.ofRealCLM_apply, h2, h3])
  rw [fourier1DRealLp_def, fourier1DLp_def, htoLp]
  exact hfC.coeFn_bochnerPlancherelEquiv_toLp hfC₂

private lemma two_pi_rpow_neg_half_eq :
    ((2 * Real.pi) ^ (-(1 : ℝ) / 2) : ℝ) = 1 / Real.sqrt (2 * Real.pi) := by
  have hpos : 0 < 2 * Real.pi := by positivity
  rw [one_div, Real.sqrt_eq_rpow, ← Real.rpow_neg hpos.le]
  congr 1
  ring

/-- The $L^1 \to L^\infty$ Fourier bound:
$\|\widehat{\phi}(p)\| \le \frac{1}{\sqrt{2\pi}} \|\phi\|_{L^1(\mathbb{R})}$. -/
theorem norm_fourier1D_le (φ : ℝ → ℂ) (p : ℝ) :
    ‖fourier1D φ p‖ ≤ (1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ, ‖φ x‖ := by
  rw [fourier1D_def, two_pi_rpow_neg_half_eq, Complex.real_smul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  gcongr
  calc ‖∫ x : ℝ, Complex.exp (-(x * p : ℝ) * Complex.I) • φ x‖
      ≤ ∫ x : ℝ, ‖Complex.exp (-(x * p : ℝ) * Complex.I) • φ x‖ :=
        norm_integral_le_integral_norm _
    _ = ∫ x : ℝ, ‖φ x‖ := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_)
        simp only [smul_eq_mul, norm_mul]
        rw [show (-(x * p : ℝ) : ℂ) * Complex.I = ((-((x * p : ℝ)) : ℝ) : ℂ) * Complex.I by
            push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The $L^1 \to L^\infty$ Fourier bound for real-valued functions:
$\|\widehat{\phi}(p)\| \le \frac{1}{\sqrt{2\pi}} \|\phi\|_{L^1(\mathbb{R})}$. -/
theorem norm_fourier1DReal_le (φ : ℝ → ℝ) (p : ℝ) :
    ‖fourier1DReal φ p‖ ≤ (1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ, |φ x| := by
  simpa only [fourier1DReal_def, Complex.norm_real, Real.norm_eq_abs] using
    norm_fourier1D_le (fun x ↦ (φ x : ℂ)) p

/-! ### 2. Sixth-Derivative Fourier Bound -/

/-- First-order Fourier derivative formula: if $\phi, \phi' \in L^1(\mathbb{R})$ with weak
derivative $\phi'$, then $\widehat{\phi'}(p) = i p\,\widehat{\phi}(p)$ for all
$p \in \mathbb{R}$. -/
theorem fourier1DReal_of_hasWeakLineDerivOn {φ φ' : ℝ → ℝ}
    (hφ : Integrable φ volume) (hφ' : Integrable φ' volume)
    (hderiv : TauCeti.HasWeakLineDerivOn volume ⊤ φ φ' 1) (p : ℝ) :
    fourier1DReal φ' p = (Complex.I * (p : ℂ)) * fourier1DReal φ p := by
  let χ₀ : ContDiffBump (0 : ℝ) :=
    { rIn := 1, rOut := 2, rIn_pos := zero_lt_one, rIn_lt_rOut := by norm_num }
  have hχ₀_cont : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (χ₀ : ℝ → ℝ) := χ₀.contDiff
  have hχ₀_diff : Differentiable ℝ (χ₀ : ℝ → ℝ) :=
    hχ₀_cont.differentiable (by simp)
  have hχ₀_deriv_cont : Continuous (deriv (χ₀ : ℝ → ℝ)) :=
    hχ₀_cont.continuous_deriv (by simp)
  obtain ⟨M, hM_bound⟩ :=
    (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
      hχ₀_deriv_cont.continuousOn
  let M' : ℝ := max M 0
  have hM'_nn : 0 ≤ M' := le_max_right M 0
  have hχ₀_deriv_all : ∀ y : ℝ, |deriv (χ₀ : ℝ → ℝ) y| ≤ M' := by
    intro y
    by_cases hy : y ∈ Set.Icc (-2 : ℝ) 2
    · have hle : |deriv (χ₀ : ℝ → ℝ) y| ≤ M := by
        simpa only [Real.norm_eq_abs] using hM_bound y hy
      exact hle.trans (le_max_left M 0)
    · have hzero : (χ₀ : ℝ → ℝ) =ᶠ[𝓝 y] 0 := by
        have hopen : IsOpen ((Set.Icc (-2 : ℝ) 2)ᶜ) := isClosed_Icc.isOpen_compl
        filter_upwards [hopen.mem_nhds hy] with z hz
        have hnotin : z ∉ Function.support (χ₀ : ℝ → ℝ) := by
          rw [χ₀.support_eq, Metric.mem_ball, Real.dist_eq, sub_zero]
          simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le] at hz
          rcases hz with hlt | hgt
          · linarith [neg_abs_le z]
          · linarith [le_abs_self z]
        exact Function.notMem_support.mp hnotin
      rw [hzero.deriv_eq]
      simp [hM'_nn]
  let ψ : ℕ → ℝ → ℝ := fun n x ↦ χ₀ (x / ((n : ℝ) + 1))
  have hψ_bdd : ∀ (n : ℕ) (x : ℝ), |ψ n x| ≤ 1 := fun n x ↦ by
    dsimp only [ψ]
    rw [abs_of_nonneg χ₀.nonneg]
    exact χ₀.le_one
  have hψ_smooth : ∀ n : ℕ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (ψ n) :=
    fun n ↦ hχ₀_cont.comp (contDiff_id.div_const ((n : ℝ) + 1))
  have hψ_diff : ∀ n : ℕ, Differentiable ℝ (ψ n) :=
    fun n ↦ (hψ_smooth n).differentiable (by simp)
  have hψ_deriv_cont : ∀ n : ℕ, Continuous (deriv (ψ n)) :=
    fun n ↦ (hψ_smooth n).continuous_deriv (by simp)
  have hψ_supp : ∀ n : ℕ, HasCompactSupport (ψ n) := by
    intro n
    have hR : 0 < (n : ℝ) + 1 := by positivity
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -2 * ((n : ℝ) + 1)) (b := 2 * ((n : ℝ) + 1))) fun x hx ↦ ?_
    rw [Function.mem_support] at hx
    have hball : x / ((n : ℝ) + 1) ∈ Metric.ball (0 : ℝ) 2 := by
      rw [← χ₀.support_eq]; exact hx
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_div, abs_of_pos hR, div_lt_iff₀ hR] at hball
    rw [Set.mem_Icc]
    constructor <;> linarith [neg_abs_le x, le_abs_self x]
  have hψ_deriv : ∀ n : ℕ, ∀ x : ℝ,
      deriv (ψ n) x = deriv (χ₀ : ℝ → ℝ) (x / ((n : ℝ) + 1)) * ((n : ℝ) + 1)⁻¹ := by
    intro n x
    have hc := deriv_comp x (hχ₀_diff (x / ((n : ℝ) + 1)))
      (differentiableAt_id.div_const ((n : ℝ) + 1))
    simpa [ψ, Function.comp_def, deriv_div_const, deriv_id''] using hc
  have hibp := (TauCeti.hasWeakLineDerivOn_iff
    (hφ.locallyIntegrable.locallyIntegrableOn _)
    (hφ'.locallyIntegrable.locallyIntegrableOn _)).mp hderiv
  have hstep_n : ∀ n : ℕ,
      (∫ x : ℝ, (φ' x : ℂ) * ((ψ n x : ℂ) * Complex.exp (-(x * p : ℝ) * Complex.I))) =
        (Complex.I * (p : ℂ)) *
            (∫ x : ℝ, (φ x : ℂ) * ((ψ n x : ℂ) * Complex.exp (-(x * p : ℝ) * Complex.I))) -
          ∫ x : ℝ,
            (φ x : ℂ) * (((deriv (ψ n) x : ℝ) : ℂ) * Complex.exp (-(x * p : ℝ) * Complex.I)) := by
    intro n
    let g₁ : ℝ → ℝ := fun x ↦ ψ n x * Real.cos (x * p)
    let g₂ : ℝ → ℝ := fun x ↦ ψ n x * Real.sin (x * p)
    have hg₁_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₁ :=
      (hψ_smooth n).mul (Real.contDiff_cos.comp (contDiff_id.mul contDiff_const))
    have hg₂_smooth : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₂ :=
      (hψ_smooth n).mul (Real.contDiff_sin.comp (contDiff_id.mul contDiff_const))
    have hg₁_supp : HasCompactSupport g₁ := (hψ_supp n).mul_right
    have hg₂_supp : HasCompactSupport g₂ := (hψ_supp n).mul_right
    have hg₁_deriv : ∀ x : ℝ,
        lineDeriv ℝ g₁ x (1 : ℝ) =
          deriv (ψ n) x * Real.cos (x * p) - p * ψ n x * Real.sin (x * p) := by
      intro x
      have hd1 : HasDerivAt (fun y : ℝ ↦ y * p) (1 * p) x := (hasDerivAt_id x).mul_const p
      have hd_cos := (Real.hasDerivAt_cos (x * p)).scomp x hd1
      have hd_g1 := (hψ_diff n x).hasDerivAt.mul hd_cos
      change lineDeriv ℝ (ψ n * Real.cos ∘ fun y ↦ y * p) x (1 : ℝ) = _
      rw [(hd_g1.hasFDerivAt.hasLineDerivAt (1 : ℝ)).lineDeriv]
      simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      ring
    have hg₂_deriv : ∀ x : ℝ,
        lineDeriv ℝ g₂ x (1 : ℝ) =
          deriv (ψ n) x * Real.sin (x * p) + p * ψ n x * Real.cos (x * p) := by
      intro x
      have hd1 : HasDerivAt (fun y : ℝ ↦ y * p) (1 * p) x := (hasDerivAt_id x).mul_const p
      have hd_sin := (Real.hasDerivAt_sin (x * p)).scomp x hd1
      have hd_g2 := (hψ_diff n x).hasDerivAt.mul hd_sin
      change lineDeriv ℝ (ψ n * Real.sin ∘ fun y ↦ y * p) x (1 : ℝ) = _
      rw [(hd_g2.hasFDerivAt.hasLineDerivAt (1 : ℝ)).lineDeriv]
      simp only [Function.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      ring
    have h1 := hibp g₁ hg₁_smooth hg₁_supp (fun _ _ ↦ trivial)
    have h2 := hibp g₂ hg₂_smooth hg₂_supp (fun _ _ ↦ trivial)
    simp only [smul_eq_mul] at h1 h2
    have hR : 0 < (n : ℝ) + 1 := by positivity
    have hdψ_bdd : ∀ x : ℝ, |deriv (ψ n) x| ≤ M' / ((n : ℝ) + 1) := fun x ↦ by
      rw [hψ_deriv, abs_mul, abs_inv, abs_of_pos hR, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hχ₀_deriv_all _) (inv_nonneg.mpr hR.le)
    have hint_real_mul : ∀ {f b : ℝ → ℝ} {B : ℝ},
        Integrable f volume → Continuous b → 0 ≤ B → (∀ x, |b x| ≤ B) →
        Integrable (fun x : ℝ ↦ b x * f x) volume := by
      intro f b B hf hb hB hb_le
      refine (hf.norm.const_mul B).mono' (hb.aestronglyMeasurable.mul hf.aestronglyMeasurable)
        (.of_forall fun x ↦ ?_)
      simp only [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul_of_nonneg_right (hb_le x) (abs_nonneg _)
    have hint_dψ_cos : Integrable (fun x : ℝ ↦ (deriv (ψ n) x * Real.cos (x * p)) * φ x) volume :=
      hint_real_mul hφ
        ((hψ_deriv_cont n).mul (Real.continuous_cos.comp (continuous_id.mul continuous_const)))
        (div_nonneg hM'_nn hR.le) fun x ↦ by
          calc |deriv (ψ n) x * Real.cos (x * p)|
              = |deriv (ψ n) x| * |Real.cos (x * p)| := abs_mul _ _
            _ ≤ (M' / ((n : ℝ) + 1)) * 1 :=
                mul_le_mul (hdψ_bdd x) (Real.abs_cos_le_one _) (abs_nonneg _)
                  (div_nonneg hM'_nn hR.le)
            _ = M' / ((n : ℝ) + 1) := mul_one _
    have hint_ψ_sin : Integrable (fun x : ℝ ↦ (p * ψ n x * Real.sin (x * p)) * φ x) volume :=
      hint_real_mul (B := |p| * 1) hφ
        ((continuous_const.mul (hψ_smooth n).continuous).mul
          (Real.continuous_sin.comp (continuous_id.mul continuous_const)))
        (by positivity) fun x ↦ by
          calc |p * ψ n x * Real.sin (x * p)|
              = |p| * |ψ n x| * |Real.sin (x * p)| := by rw [abs_mul, abs_mul]
            _ ≤ |p| * 1 * 1 := by
                gcongr
                · exact hψ_bdd n x
                · exact Real.abs_sin_le_one _
            _ = |p| * 1 := mul_one _
    have hint_dψ_sin : Integrable (fun x : ℝ ↦ (deriv (ψ n) x * Real.sin (x * p)) * φ x) volume :=
      hint_real_mul hφ
        ((hψ_deriv_cont n).mul (Real.continuous_sin.comp (continuous_id.mul continuous_const)))
        (div_nonneg hM'_nn hR.le) fun x ↦ by
          calc |deriv (ψ n) x * Real.sin (x * p)|
              = |deriv (ψ n) x| * |Real.sin (x * p)| := abs_mul _ _
            _ ≤ (M' / ((n : ℝ) + 1)) * 1 :=
                mul_le_mul (hdψ_bdd x) (Real.abs_sin_le_one _) (abs_nonneg _)
                  (div_nonneg hM'_nn hR.le)
            _ = M' / ((n : ℝ) + 1) := mul_one _
    have hint_ψ_cos : Integrable (fun x : ℝ ↦ (p * ψ n x * Real.cos (x * p)) * φ x) volume :=
      hint_real_mul (B := |p| * 1) hφ
        ((continuous_const.mul (hψ_smooth n).continuous).mul
          (Real.continuous_cos.comp (continuous_id.mul continuous_const)))
        (by positivity) fun x ↦ by
          calc |p * ψ n x * Real.cos (x * p)|
              = |p| * |ψ n x| * |Real.cos (x * p)| := by rw [abs_mul, abs_mul]
            _ ≤ |p| * 1 * 1 := by
                gcongr
                · exact hψ_bdd n x
                · exact Real.abs_cos_le_one _
            _ = |p| * 1 := mul_one _
    have hint_g₁ : Integrable (fun x : ℝ ↦ g₁ x * φ' x) volume :=
      hint_real_mul hφ'
        ((hψ_smooth n).continuous.mul
          (Real.continuous_cos.comp (continuous_id.mul continuous_const)))
        zero_le_one fun x ↦ by
          dsimp only [g₁]
          calc |ψ n x * Real.cos (x * p)| = |ψ n x| * |Real.cos (x * p)| := abs_mul _ _
            _ ≤ 1 * 1 := mul_le_mul (hψ_bdd n x) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
    have hint_g₂ : Integrable (fun x : ℝ ↦ g₂ x * φ' x) volume :=
      hint_real_mul hφ'
        ((hψ_smooth n).continuous.mul
          (Real.continuous_sin.comp (continuous_id.mul continuous_const)))
        zero_le_one fun x ↦ by
          dsimp only [g₂]
          calc |ψ n x * Real.sin (x * p)| = |ψ n x| * |Real.sin (x * p)| := abs_mul _ _
            _ ≤ 1 * 1 := mul_le_mul (hψ_bdd n x) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
            _ = 1 := one_mul 1
    have h1_split : -∫ x : ℝ, g₁ x * φ' x =
        (∫ x : ℝ, (deriv (ψ n) x * Real.cos (x * p)) * φ x) -
          ∫ x : ℝ, (p * ψ n x * Real.sin (x * p)) * φ x := by
      rw [← h1]
      simp_rw [hg₁_deriv, sub_mul]
      exact integral_sub hint_dψ_cos hint_ψ_sin
    have h2_split : -∫ x : ℝ, g₂ x * φ' x =
        (∫ x : ℝ, (deriv (ψ n) x * Real.sin (x * p)) * φ x) +
          ∫ x : ℝ, (p * ψ n x * Real.cos (x * p)) * φ x := by
      rw [← h2]
      simp_rw [hg₂_deriv, add_mul]
      exact integral_add hint_dψ_sin hint_ψ_cos
    have hR1 : (∫ x : ℝ, (φ' x : ℂ) * ((ψ n x : ℂ) * Complex.exp (-(x * p : ℝ) * Complex.I))) =
        ((∫ x : ℝ, g₁ x * φ' x : ℝ) : ℂ) -
          Complex.I * ((∫ x : ℝ, g₂ x * φ' x : ℝ) : ℂ) := by
      have hpt : (fun x : ℝ ↦ (φ' x : ℂ) * ((ψ n x : ℂ) * Complex.exp (-(x * p : ℝ) * Complex.I))) =
          fun x : ℝ ↦ ((g₁ x * φ' x : ℝ) : ℂ) - Complex.I * ((g₂ x * φ' x : ℝ) : ℂ) := by
        ext x
        have hexp : Complex.exp (-(x * p : ℝ) * Complex.I) =
            (Real.cos (x * p) : ℂ) - Complex.I * (Real.sin (x * p) : ℂ) := by
          rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
            Complex.ofReal_cos, Complex.ofReal_sin]
          ring
        dsimp only [g₁, g₂]
        rw [hexp]
        simp only [Complex.ofReal_mul]
        ring
      have hg₁C : Integrable (fun x : ℝ ↦ ((g₁ x * φ' x : ℝ) : ℂ)) volume :=
        Complex.ofRealCLM.integrable_comp hint_g₁
      have hg₂C : Integrable (fun x : ℝ ↦ ((g₂ x * φ' x : ℝ) : ℂ)) volume :=
        Complex.ofRealCLM.integrable_comp hint_g₂
      rw [hpt, integral_sub hg₁C (hg₂C.const_mul Complex.I), integral_const_mul]
      exact congrArg₂ (· - Complex.I * ·)
        (Complex.ofRealCLM.integral_comp_comm hint_g₁)
        (Complex.ofRealCLM.integral_comp_comm hint_g₂)
    have hR2 : (∫ x : ℝ, (φ x : ℂ) * ((ψ n x : ℂ) * Complex.exp (-(x * p : ℝ) * Complex.I))) =
        ((∫ x : ℝ, (ψ n x * Real.cos (x * p)) * φ x : ℝ) : ℂ) -
          Complex.I * ((∫ x : ℝ, (ψ n x * Real.sin (x * p)) * φ x : ℝ) : ℂ) := by
      have ha : Integrable (fun x : ℝ ↦ (ψ n x * Real.cos (x * p)) * φ x) volume :=
        hint_real_mul hφ
          ((hψ_smooth n).continuous.mul
            (Real.continuous_cos.comp (continuous_id.mul continuous_const)))
          zero_le_one fun x ↦ by
            calc |ψ n x * Real.cos (x * p)| = |ψ n x| * |Real.cos (x * p)| := abs_mul _ _
              _ ≤ 1 * 1 :=
                  mul_le_mul (hψ_bdd n x) (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
      have hb : Integrable (fun x : ℝ ↦ (ψ n x * Real.sin (x * p)) * φ x) volume :=
        hint_real_mul hφ
          ((hψ_smooth n).continuous.mul
            (Real.continuous_sin.comp (continuous_id.mul continuous_const)))
          zero_le_one fun x ↦ by
            calc |ψ n x * Real.sin (x * p)| = |ψ n x| * |Real.sin (x * p)| := abs_mul _ _
              _ ≤ 1 * 1 :=
                  mul_le_mul (hψ_bdd n x) (Real.abs_sin_le_one _) (abs_nonneg _) zero_le_one
              _ = 1 := one_mul 1
      have hpt : (fun x : ℝ ↦ (φ x : ℂ) * ((ψ n x : ℂ) * Complex.exp (-(x * p : ℝ) * Complex.I))) =
          fun x : ℝ ↦ (((ψ n x * Real.cos (x * p)) * φ x : ℝ) : ℂ) -
            Complex.I * (((ψ n x * Real.sin (x * p)) * φ x : ℝ) : ℂ) := by
        ext x
        have hexp : Complex.exp (-(x * p : ℝ) * Complex.I) =
            (Real.cos (x * p) : ℂ) - Complex.I * (Real.sin (x * p) : ℂ) := by
          rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
            Complex.ofReal_cos, Complex.ofReal_sin]
          ring
        rw [hexp]
        simp only [Complex.ofReal_mul]
        ring
      have haC : Integrable (fun x : ℝ ↦ (((ψ n x * Real.cos (x * p)) * φ x : ℝ) : ℂ)) volume :=
        Complex.ofRealCLM.integrable_comp ha
      have hbC : Integrable (fun x : ℝ ↦ (((ψ n x * Real.sin (x * p)) * φ x : ℝ) : ℂ)) volume :=
        Complex.ofRealCLM.integrable_comp hb
      rw [hpt, integral_sub haC (hbC.const_mul Complex.I), integral_const_mul]
      exact congrArg₂ (· - Complex.I * ·)
        (Complex.ofRealCLM.integral_comp_comm ha)
        (Complex.ofRealCLM.integral_comp_comm hb)
    have hR3 : (∫ x : ℝ,
          (φ x : ℂ) * (((deriv (ψ n) x : ℝ) : ℂ) * Complex.exp (-(x * p : ℝ) * Complex.I))) =
        ((∫ x : ℝ, (deriv (ψ n) x * Real.cos (x * p)) * φ x : ℝ) : ℂ) -
          Complex.I * ((∫ x : ℝ, (deriv (ψ n) x * Real.sin (x * p)) * φ x : ℝ) : ℂ) := by
      have hpt : (fun x : ℝ ↦
            (φ x : ℂ) * (((deriv (ψ n) x : ℝ) : ℂ) * Complex.exp (-(x * p : ℝ) * Complex.I))) =
          fun x : ℝ ↦ (((deriv (ψ n) x * Real.cos (x * p)) * φ x : ℝ) : ℂ) -
            Complex.I * (((deriv (ψ n) x * Real.sin (x * p)) * φ x : ℝ) : ℂ) := by
        ext x
        have hexp : Complex.exp (-(x * p : ℝ) * Complex.I) =
            (Real.cos (x * p) : ℂ) - Complex.I * (Real.sin (x * p) : ℂ) := by
          rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
            Complex.ofReal_cos, Complex.ofReal_sin]
          ring
        rw [hexp]
        simp only [Complex.ofReal_mul]
        ring
      have hcC : Integrable
          (fun x : ℝ ↦ (((deriv (ψ n) x * Real.cos (x * p)) * φ x : ℝ) : ℂ)) volume :=
        Complex.ofRealCLM.integrable_comp hint_dψ_cos
      have hsC : Integrable
          (fun x : ℝ ↦ (((deriv (ψ n) x * Real.sin (x * p)) * φ x : ℝ) : ℂ)) volume :=
        Complex.ofRealCLM.integrable_comp hint_dψ_sin
      rw [hpt, integral_sub hcC (hsC.const_mul Complex.I), integral_const_mul]
      exact congrArg₂ (· - Complex.I * ·)
        (Complex.ofRealCLM.integral_comp_comm hint_dψ_cos)
        (Complex.ofRealCLM.integral_comp_comm hint_dψ_sin)
    have hp_sin : (∫ x : ℝ, (p * ψ n x * Real.sin (x * p)) * φ x) =
        p * ∫ x : ℝ, (ψ n x * Real.sin (x * p)) * φ x := by
      rw [← integral_const_mul]
      congr 1; ext x; ring
    have hp_cos : (∫ x : ℝ, (p * ψ n x * Real.cos (x * p)) * φ x) =
        p * ∫ x : ℝ, (ψ n x * Real.cos (x * p)) * φ x := by
      rw [← integral_const_mul]
      congr 1; ext x; ring
    have h1' : (∫ x : ℝ, g₁ x * φ' x) =
        (∫ x : ℝ, (p * ψ n x * Real.sin (x * p)) * φ x) -
          ∫ x : ℝ, (deriv (ψ n) x * Real.cos (x * p)) * φ x := by linarith [h1_split]
    have h2' : (∫ x : ℝ, g₂ x * φ' x) =
        -((∫ x : ℝ, (deriv (ψ n) x * Real.sin (x * p)) * φ x) +
          ∫ x : ℝ, (p * ψ n x * Real.cos (x * p)) * φ x) := by linarith [h2_split]
    rw [hR1, hR2, hR3, h1', h2', hp_sin, hp_cos]
    push_cast
    calc (p : ℂ) * ((∫ x : ℝ, (ψ n x * Real.sin (x * p)) * φ x : ℝ) : ℂ) -
          ((∫ x : ℝ, (deriv (ψ n) x * Real.cos (x * p)) * φ x : ℝ) : ℂ) -
          Complex.I *
            -(((∫ x : ℝ, (deriv (ψ n) x * Real.sin (x * p)) * φ x : ℝ) : ℂ) +
              (p : ℂ) * ((∫ x : ℝ, (ψ n x * Real.cos (x * p)) * φ x : ℝ) : ℂ))
        = (Complex.I * (p : ℂ)) *
            (((∫ x : ℝ, (ψ n x * Real.cos (x * p)) * φ x : ℝ) : ℂ) -
              Complex.I * ((∫ x : ℝ, (ψ n x * Real.sin (x * p)) * φ x : ℝ) : ℂ)) -
            (((∫ x : ℝ, (deriv (ψ n) x * Real.cos (x * p)) * φ x : ℝ) : ℂ) -
              Complex.I * ((∫ x : ℝ, (deriv (ψ n) x * Real.sin (x * p)) * φ x : ℝ) : ℂ)) +
            ((Complex.I ^ 2 + 1) * (p : ℂ)) *
              ((∫ x : ℝ, (ψ n x * Real.sin (x * p)) * φ x : ℝ) : ℂ) := by ring
      _ = (Complex.I * (p : ℂ)) *
            (((∫ x : ℝ, (ψ n x * Real.cos (x * p)) * φ x : ℝ) : ℂ) -
              Complex.I * ((∫ x : ℝ, (ψ n x * Real.sin (x * p)) * φ x : ℝ) : ℂ)) -
            (((∫ x : ℝ, (deriv (ψ n) x * Real.cos (x * p)) * φ x : ℝ) : ℂ) -
              Complex.I * ((∫ x : ℝ, (deriv (ψ n) x * Real.sin (x * p)) * φ x : ℝ) : ℂ)) := by
          rw [Complex.I_sq]; ring
  have hexp_cont : Continuous (fun x : ℝ ↦ Complex.exp (-(x * p : ℝ) * Complex.I)) :=
    Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).neg.mul
        continuous_const)
  have hexp_norm : ∀ x : ℝ, ‖Complex.exp (-(x * p : ℝ) * Complex.I)‖ = 1 := by
    intro x
    have heq : -(x * p : ℝ) * Complex.I = ((-(x * p) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, Complex.norm_exp_ofReal_mul_I]
  have hlim1 : Tendsto
      (fun n : ℕ ↦ ∫ x : ℝ, (φ' x : ℂ) * ((ψ n x : ℂ) * Complex.exp (-(x * p : ℝ) * Complex.I)))
      atTop (𝓝 (∫ x : ℝ, (φ' x : ℂ) * Complex.exp (-(x * p : ℝ) * Complex.I))) := by
    refine tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ |φ' x|)
      (fun n ↦ hφ'.ofReal.aestronglyMeasurable.mul
        ((Complex.continuous_ofReal.comp (hψ_smooth n).continuous).mul
          hexp_cont).aestronglyMeasurable)
      hφ'.norm
      (fun n ↦ .of_forall fun x ↦ by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hexp_norm, mul_one]
        simp only [Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hψ_bdd n x))
      (.of_forall fun x ↦ ?_)
    have hψ_pt : Tendsto (fun n : ℕ ↦ ψ n x) atTop (𝓝 1) := by
      have hdiv_lim : Tendsto (fun n : ℕ ↦ |x| / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hev : ∀ᶠ n : ℕ in atTop, |x| / ((n : ℝ) + 1) < 1 :=
        (tendsto_order.mp hdiv_lim).2 1 zero_lt_one
      refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
      have hR : 0 < (n : ℝ) + 1 := by positivity
      have hmem : x / ((n : ℝ) + 1) ∈ Metric.closedBall (0 : ℝ) 1 := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hR]
        exact hn.le
      exact (χ₀.one_of_mem_closedBall hmem).symm
    have hc_pt : Tendsto (fun n : ℕ ↦ (ψ n x : ℂ)) atTop (𝓝 (1 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 1).comp hψ_pt
    simpa using (tendsto_const_nhds.mul (hc_pt.mul tendsto_const_nhds))
  have hlim2 : Tendsto
      (fun n : ℕ ↦ (Complex.I * (p : ℂ)) *
        ∫ x : ℝ, (φ x : ℂ) * ((ψ n x : ℂ) * Complex.exp (-(x * p : ℝ) * Complex.I)))
      atTop (𝓝 ((Complex.I * (p : ℂ)) *
        ∫ x : ℝ, (φ x : ℂ) * Complex.exp (-(x * p : ℝ) * Complex.I))) := by
    refine tendsto_const_nhds.mul (tendsto_integral_of_dominated_convergence (fun x : ℝ ↦ |φ x|)
      (fun n ↦ hφ.ofReal.aestronglyMeasurable.mul
        ((Complex.continuous_ofReal.comp (hψ_smooth n).continuous).mul
          hexp_cont).aestronglyMeasurable)
      hφ.norm
      (fun n ↦ .of_forall fun x ↦ by
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hexp_norm, mul_one]
        simp only [Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hψ_bdd n x))
      (.of_forall fun x ↦ ?_))
    have hψ_pt : Tendsto (fun n : ℕ ↦ ψ n x) atTop (𝓝 1) := by
      have hdiv_lim : Tendsto (fun n : ℕ ↦ |x| / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hev : ∀ᶠ n : ℕ in atTop, |x| / ((n : ℝ) + 1) < 1 :=
        (tendsto_order.mp hdiv_lim).2 1 zero_lt_one
      refine tendsto_const_nhds.congr' (hev.mono fun n hn ↦ ?_)
      have hR : 0 < (n : ℝ) + 1 := by positivity
      have hmem : x / ((n : ℝ) + 1) ∈ Metric.closedBall (0 : ℝ) 1 := by
        rw [Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_div, abs_of_pos hR]
        exact hn.le
      exact (χ₀.one_of_mem_closedBall hmem).symm
    have hc_pt : Tendsto (fun n : ℕ ↦ (ψ n x : ℂ)) atTop (𝓝 (1 : ℂ)) :=
      (Complex.continuous_ofReal.tendsto 1).comp hψ_pt
    simpa using (tendsto_const_nhds.mul (hc_pt.mul tendsto_const_nhds))
  have hlim3 : Tendsto
      (fun n : ℕ ↦ ∫ x : ℝ,
        (φ x : ℂ) * (((deriv (ψ n) x : ℝ) : ℂ) * Complex.exp (-(x * p : ℝ) * Complex.I)))
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (((tendsto_const_nhds (x := M')).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))).mul_const
          (∫ x : ℝ, |φ x|) |>.trans_eq (congrArg 𝓝 (zero_mul _)))
    have hR : 0 < (n : ℝ) + 1 := by positivity
    calc ‖∫ x : ℝ,
            (φ x : ℂ) * (((deriv (ψ n) x : ℝ) : ℂ) * Complex.exp (-(x * p : ℝ) * Complex.I))‖
        ≤ ∫ x : ℝ,
            ‖(φ x : ℂ) * (((deriv (ψ n) x : ℝ) : ℂ) * Complex.exp (-(x * p : ℝ) * Complex.I))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : ℝ, (M' / ((n : ℝ) + 1)) * |φ x| := by
          refine integral_mono_of_nonneg (.of_forall fun _ ↦ norm_nonneg _)
            (hφ.norm.const_mul _) (.of_forall fun x ↦ ?_)
          dsimp only
          rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, hexp_norm, mul_one,
            mul_comm]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [hψ_deriv, Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hR, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (hχ₀_deriv_all _) (inv_nonneg.mpr hR.le)
      _ = (M' / ((n : ℝ) + 1)) * ∫ x : ℝ, |φ x| := integral_const_mul _ _
  have hint_eq : (∫ x : ℝ, (φ' x : ℂ) * Complex.exp (-(x * p : ℝ) * Complex.I)) =
      (Complex.I * (p : ℂ)) * ∫ x : ℝ, (φ x : ℂ) * Complex.exp (-(x * p : ℝ) * Complex.I) :=
    tendsto_nhds_unique hlim1
      ((hlim2.sub hlim3).congr (fun n ↦ (hstep_n n).symm) |>.trans_eq (congrArg 𝓝 (sub_zero _)))
  simp only [fourier1DReal_def, fourier1D_def, Complex.real_smul, smul_eq_mul]
  have h1 : (∫ x : ℝ, Complex.exp (-(x * p : ℝ) * Complex.I) * (φ' x : ℂ)) =
      ∫ x : ℝ, (φ' x : ℂ) * Complex.exp (-(x * p : ℝ) * Complex.I) :=
    integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  have h2 : (∫ x : ℝ, Complex.exp (-(x * p : ℝ) * Complex.I) * (φ x : ℂ)) =
      ∫ x : ℝ, (φ x : ℂ) * Complex.exp (-(x * p : ℝ) * Complex.I) :=
    integral_congr_ae (.of_forall fun _ ↦ mul_comm _ _)
  rw [h1, h2, hint_eq]
  ring

/-- Iterated Fourier derivative formula: if $\phi, \phi^{(k)} \in L^1(\mathbb{R})$ with
`HasWeakIterDeriv1D k φ φk`, then $\widehat{\phi^{(k)}}(p) = (i p)^k \widehat{\phi}(p)$. -/
theorem fourier1DReal_of_hasWeakIterDeriv1D :
    ∀ {k : ℕ} {φ φk : ℝ → ℝ},
      Integrable φ volume → Integrable φk volume →
      HasWeakIterDeriv1D k φ φk → ∀ p : ℝ,
        fourier1DReal φk p = (Complex.I * (p : ℂ)) ^ k * fourier1DReal φ p
  | 0, φ, φk, _, _, h0, p => by
      rw [fourier1DReal_def, fourier1D_def, fourier1DReal_def, fourier1D_def, pow_zero, one_mul]
      congr 1
      exact integral_congr_ae ((hasWeakIterDeriv1D_zero_iff φ φk).mp h0 |>.symm.mono fun _ hx ↦ by
        simp [hx])
  | k + 1, φ, φk, hφ, hφk, hsucc, p => by
      obtain ⟨g, hg, hk⟩ := (hasWeakIterDeriv1D_succ_iff k φ φk).mp hsucc
      have hg_int : Integrable g volume :=
        integrable_first_weakDeriv_of_iter_integrable hφ hφk hg hk
      rw [fourier1DReal_of_hasWeakIterDeriv1D hg_int hφk hk p,
        fourier1DReal_of_hasWeakLineDerivOn hφ hg_int hg p, pow_succ]
      ring

/-- Sixth-derivative Fourier bound:
$\|p^6 \widehat{\phi}(p)\| \le \frac{1}{\sqrt{2\pi}}
\left\|\frac{d^6 \phi}{dx^6}\right\|_{L^1(\mathbb{R})}$. -/
theorem norm_pow_six_mul_fourier1DReal_le {φ φ₆ : ℝ → ℝ}
    (hφ : Integrable φ volume) (hφ₆ : Integrable φ₆ volume)
    (hiter : HasWeakIterDeriv1D 6 φ φ₆) (p : ℝ) :
    ‖(p : ℂ) ^ 6 * fourier1DReal φ p‖ ≤
      (1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ, |φ₆ x| := by
  have heq := fourier1DReal_of_hasWeakIterDeriv1D hφ hφ₆ hiter p
  have hpow : (Complex.I * (p : ℂ)) ^ 6 = -((p : ℂ) ^ 6) := by
    calc (Complex.I * (p : ℂ)) ^ 6 = (Complex.I ^ 2) ^ 3 * (p : ℂ) ^ 6 := by ring
      _ = (-1 : ℂ) ^ 3 * (p : ℂ) ^ 6 := by rw [Complex.I_sq]
      _ = -((p : ℂ) ^ 6) := by ring
  rw [hpow, neg_mul] at heq
  have hnorm : ‖(p : ℂ) ^ 6 * fourier1DReal φ p‖ = ‖fourier1DReal φ₆ p‖ := by
    rw [heq, norm_neg]
  rw [hnorm]
  exact norm_fourier1DReal_le φ₆ p

/-! ### 3. Young's $L^1 * L^2 \to L^2$ Convolution and Fourier Product Law -/

/-- Pointwise spatial convolution $(G * f)(x) = \int_{-\infty}^\infty G(x - y) f(y)\,dy$. -/
@[expose] def realConv (G f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ y : ℝ, G (x - y) * f y

/-- Definitional unfolding of `realConv`. -/
theorem realConv_def (G f : ℝ → ℝ) (x : ℝ) :
    realConv G f x = ∫ y : ℝ, G (x - y) * f y :=
  rfl

/-- Evaluation formula for `realConv`. -/
@[simp, grind =]
theorem realConv_apply (G f : ℝ → ℝ) (x : ℝ) :
    realConv G f x = ∫ y : ℝ, G (x - y) * f y :=
  rfl

private lemma aestronglyMeasurable_sub_comp {G : ℝ → ℝ} (hG : AEStronglyMeasurable G volume) :
    AEStronglyMeasurable (fun q : ℝ × ℝ ↦ G (q.1 - q.2))
      ((volume : Measure ℝ).prod (volume : Measure ℝ)) := by
  refine (hG.measurable_mk.comp (measurable_fst.sub measurable_snd)).aestronglyMeasurable.congr ?_
  obtain ⟨N, hN_sub, hN_meas, hN_vol⟩ := exists_measurable_superset_of_null (ae_iff.mp hG.ae_eq_mk)
  have hS_meas : MeasurableSet ((fun q : ℝ × ℝ ↦ q.1 - q.2) ⁻¹' N) :=
    hN_meas.preimage (measurable_fst.sub measurable_snd)
  have hprod_zero : (volume.prod volume) ((fun q : ℝ × ℝ ↦ q.1 - q.2) ⁻¹' N) = 0 := by
    rw [Measure.measure_prod_null hS_meas]
    refine .of_forall fun y ↦ ?_
    dsimp only [Set.preimage]
    exact ((Measure.measurePreserving_sub_left (volume : Measure ℝ) y).measure_preimage
      hN_meas.nullMeasurableSet).trans hN_vol
  have hae_not : ∀ᵐ q ∂(volume.prod volume), q ∉ (fun q : ℝ × ℝ ↦ q.1 - q.2) ⁻¹' N :=
    compl_mem_ae_iff.mpr hprod_zero
  filter_upwards [hae_not] with q hq
  by_contra hne
  exact hq (hN_sub (Ne.symm hne))

private lemma aestronglyMeasurable_sub_left_const {G : ℝ → ℝ}
    (hG : AEStronglyMeasurable G volume) (x : ℝ) :
    AEStronglyMeasurable (fun y : ℝ ↦ G (x - y)) volume := by
  have hqmp : QuasiMeasurePreserving (fun y : ℝ ↦ x - y) volume volume :=
    (Measure.measurePreserving_sub_left (volume : Measure ℝ) x).quasiMeasurePreserving
  exact hG.comp_quasiMeasurePreserving hqmp

private lemma ae_integrable_mul_of_memLp_two {G f : ℝ → ℝ} (hG : Integrable G volume)
    (hf : MemLp f 2 volume) :
    ∀ᵐ x ∂volume, Integrable (fun y : ℝ ↦ G (x - y) * f y) volume := by
  have hG_meas := aestronglyMeasurable_sub_comp hG.aestronglyMeasurable
  have hf_meas : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ f q.2) (volume.prod volume) :=
    hf.aestronglyMeasurable.comp_snd
  have hprod_meas : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ |G (q.1 - q.2)| * |f q.2| ^ 2)
      (volume.prod volume) :=
    hG_meas.norm.mul (hf_meas.norm.pow 2)
  have hprod_int : Integrable (fun q : ℝ × ℝ ↦ |G (q.1 - q.2)| * |f q.2| ^ 2)
      (volume.prod volume) := by
    refine ⟨hprod_meas, ?_⟩
    have hsymm := MeasureTheory.lintegral_prod_symm
      (fun q : ℝ × ℝ ↦ ‖|G (q.1 - q.2)| * |f q.2| ^ 2‖ₑ) hprod_meas.eNorm
    rw [HasFiniteIntegral, hsymm]
    have hinner : ∀ y : ℝ,
        (∫⁻ x : ℝ, ‖|G (x - y)| * |f y| ^ 2‖ₑ ∂volume) =
          (∫⁻ z : ℝ, ‖G z‖ₑ ∂volume) * ‖f y‖ₑ ^ 2 := by
      intro y
      have heq : (fun x : ℝ ↦ ‖|G (x - y)| * |f y| ^ 2‖ₑ) =
          fun x : ℝ ↦ ‖G (x - y)‖ₑ * ‖f y‖ₑ ^ 2 := by
        ext x
        rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_mul (abs_nonneg _),
          ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ← Real.norm_eq_abs,
          ofReal_norm (G (x - y)), ofReal_norm (f y)]
      rw [heq, lintegral_mul_const' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
      congr 1
      exact MeasureTheory.lintegral_sub_right_eq_self (fun z : ℝ ↦ ‖G z‖ₑ) y
    simp_rw [hinner]
    rw [lintegral_const_mul' _ _ hG.2.ne]
    have hf_sq : Integrable (fun y : ℝ ↦ ‖f y‖ ^ 2) volume := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
    have hf_lint : (∫⁻ y : ℝ, ‖f y‖ₑ ^ 2 ∂volume) < ⊤ := by
      have heq : (fun y : ℝ ↦ ‖f y‖ₑ ^ 2) = fun y : ℝ ↦ ‖‖f y‖ ^ 2‖ₑ := by
        ext y
        rw [← ofReal_norm (f y), ← ofReal_norm (‖f y‖ ^ 2),
          Real.norm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _)]
      rw [heq]; exact hf_sq.2
    exact ENNReal.mul_lt_top hG.2 hf_lint
  filter_upwards [hprod_int.prod_right_ae] with x hx
  have hGx_int : Integrable (fun y : ℝ ↦ |G (x - y)|) volume := hG.norm.comp_sub_left x
  have hu_meas : AEStronglyMeasurable (fun y : ℝ ↦ Real.sqrt |G (x - y)|) volume :=
    (Continuous.aestronglyMeasurable Real.continuous_sqrt).comp_aemeasurable hGx_int.aemeasurable
  have hv_meas : AEStronglyMeasurable (fun y : ℝ ↦ Real.sqrt |G (x - y)| * |f y|) volume :=
    hu_meas.mul hf.aestronglyMeasurable.norm
  have hu_mem : MemLp (fun y : ℝ ↦ Real.sqrt |G (x - y)|) 2 volume := by
    rw [memLp_two_iff_integrable_sq hu_meas]
    exact hGx_int.congr (.of_forall fun y ↦ (Real.sq_sqrt (abs_nonneg _)).symm)
  have hv_mem : MemLp (fun y : ℝ ↦ Real.sqrt |G (x - y)| * |f y|) 2 volume := by
    rw [memLp_two_iff_integrable_sq hv_meas]
    exact hx.congr (.of_forall fun y ↦ by simp only [mul_pow, Real.sq_sqrt (abs_nonneg _)])
  have huv_int : Integrable (fun y : ℝ ↦ |G (x - y)| * |f y|) volume := by
    have hprod_uv : (fun y : ℝ ↦ Real.sqrt |G (x - y)| * (Real.sqrt |G (x - y)| * |f y|)) =
        fun y : ℝ ↦ |G (x - y)| * |f y| := by
      ext y; rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    rw [← hprod_uv]
    exact hu_mem.integrable_mul hv_mem
  exact huv_int.mono' ((aestronglyMeasurable_sub_left_const hG.aestronglyMeasurable x).mul
    hf.aestronglyMeasurable) (.of_forall fun y ↦ by rw [Real.norm_eq_abs, abs_mul])

/-- **Young's $L^1 * L^2 \to L^2$ inequality**: for $G \in L^1(\mathbb{R})$ and
$f \in L^2(\mathbb{R})$, $G * f \in L^2(\mathbb{R})$ with
$\|G * f\|_{L^2(\mathbb{R})} \le \|G\|_{L^1(\mathbb{R})} \|f\|_{L^2(\mathbb{R})}$. -/
theorem memLp_realConv_two {G f : ℝ → ℝ} (hG : Integrable G volume) (hf : MemLp f 2 volume) :
    MemLp (realConv G f) 2 volume ∧
      ∀ hGf : MemLp (realConv G f) 2 volume,
        ‖hGf.toLp (realConv G f)‖ ≤ (∫ x : ℝ, |G x|) * ‖hf.toLp f‖ := by
  have hG_meas := aestronglyMeasurable_sub_comp hG.aestronglyMeasurable
  have hf_meas : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ f q.2) (volume.prod volume) :=
    hf.aestronglyMeasurable.comp_snd
  have hconv_meas : AEStronglyMeasurable (realConv G f) volume :=
    (hG_meas.mul hf_meas).integral_prod_right'
  have hprod_meas : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ |G (q.1 - q.2)| * |f q.2| ^ 2)
      (volume.prod volume) :=
    hG_meas.norm.mul (hf_meas.norm.pow 2)
  have hprod_int : Integrable (fun q : ℝ × ℝ ↦ |G (q.1 - q.2)| * |f q.2| ^ 2)
      (volume.prod volume) := by
    refine ⟨hprod_meas, ?_⟩
    have hsymm := MeasureTheory.lintegral_prod_symm
      (fun q : ℝ × ℝ ↦ ‖|G (q.1 - q.2)| * |f q.2| ^ 2‖ₑ) hprod_meas.eNorm
    rw [HasFiniteIntegral, hsymm]
    have hinner : ∀ y : ℝ,
        (∫⁻ x : ℝ, ‖|G (x - y)| * |f y| ^ 2‖ₑ ∂volume) =
          (∫⁻ z : ℝ, ‖G z‖ₑ ∂volume) * ‖f y‖ₑ ^ 2 := by
      intro y
      have heq : (fun x : ℝ ↦ ‖|G (x - y)| * |f y| ^ 2‖ₑ) =
          fun x : ℝ ↦ ‖G (x - y)‖ₑ * ‖f y‖ₑ ^ 2 := by
        ext x
        rw [Real.eNorm_eq_ofReal (by positivity), ENNReal.ofReal_mul (abs_nonneg _),
          ENNReal.ofReal_pow (abs_nonneg _), ← Real.norm_eq_abs, ← Real.norm_eq_abs,
          ofReal_norm (G (x - y)), ofReal_norm (f y)]
      rw [heq, lintegral_mul_const' _ _ (ENNReal.pow_ne_top eNorm_ne_top)]
      congr 1
      exact MeasureTheory.lintegral_sub_right_eq_self (fun z : ℝ ↦ ‖G z‖ₑ) y
    simp_rw [hinner]
    rw [lintegral_const_mul' _ _ hG.2.ne]
    have hf_sq : Integrable (fun y : ℝ ↦ ‖f y‖ ^ 2) volume := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
    have hf_lint : (∫⁻ y : ℝ, ‖f y‖ₑ ^ 2 ∂volume) < ⊤ := by
      have heq : (fun y : ℝ ↦ ‖f y‖ₑ ^ 2) = fun y : ℝ ↦ ‖‖f y‖ ^ 2‖ₑ := by
        ext y
        rw [← ofReal_norm (f y), ← ofReal_norm (‖f y‖ ^ 2),
          Real.norm_of_nonneg (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _)]
      rw [heq]; exact hf_sq.2
    exact ENNReal.mul_lt_top hG.2 hf_lint
  have hae_slice : ∀ᵐ x ∂volume, Integrable (fun y : ℝ ↦ |G (x - y)| * |f y| ^ 2) volume :=
    hprod_int.prod_right_ae
  have hdom : ∀ᵐ x ∂volume,
      |realConv G f x| ^ 2 ≤ (∫ z : ℝ, |G z|) * ∫ y : ℝ, |G (x - y)| * |f y| ^ 2 := by
    filter_upwards [hae_slice] with x hx
    have hGx_int : Integrable (fun y : ℝ ↦ |G (x - y)|) volume := hG.norm.comp_sub_left x
    have hu_meas : AEStronglyMeasurable (fun y : ℝ ↦ Real.sqrt |G (x - y)|) volume :=
      (Continuous.aestronglyMeasurable Real.continuous_sqrt).comp_aemeasurable
        hGx_int.aemeasurable
    have hv_meas : AEStronglyMeasurable (fun y : ℝ ↦ Real.sqrt |G (x - y)| * |f y|) volume :=
      hu_meas.mul hf.aestronglyMeasurable.norm
    have hu_mem : MemLp (fun y : ℝ ↦ Real.sqrt |G (x - y)|) 2 volume := by
      rw [memLp_two_iff_integrable_sq hu_meas]
      exact hGx_int.congr (.of_forall fun y ↦ (Real.sq_sqrt (abs_nonneg _)).symm)
    have hv_mem : MemLp (fun y : ℝ ↦ Real.sqrt |G (x - y)| * |f y|) 2 volume := by
      rw [memLp_two_iff_integrable_sq hv_meas]
      exact hx.congr (.of_forall fun y ↦ by simp only [mul_pow, Real.sq_sqrt (abs_nonneg _)])
    have hprod_uv : (fun y : ℝ ↦ Real.sqrt |G (x - y)| * (Real.sqrt |G (x - y)| * |f y|)) =
        fun y : ℝ ↦ |G (x - y)| * |f y| := by
      ext y
      rw [← mul_assoc, Real.mul_self_sqrt (abs_nonneg _)]
    have hcs := TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hu_mem hv_mem
    rw [hprod_uv] at hcs
    have hsq1 : (∫ y : ℝ, Real.sqrt |G (x - y)| ^ 2) = ∫ z : ℝ, |G z| := by
      have heq1 : (∫ y : ℝ, Real.sqrt |G (x - y)| ^ 2) = ∫ y : ℝ, |G (x - y)| :=
        integral_congr_ae (.of_forall fun y ↦ Real.sq_sqrt (abs_nonneg _))
      rw [heq1, MeasureTheory.integral_sub_left_eq_self (fun z : ℝ ↦ |G z|) volume x]
    have hsq2 : (∫ y : ℝ, (Real.sqrt |G (x - y)| * |f y|) ^ 2) =
        ∫ y : ℝ, |G (x - y)| * |f y| ^ 2 :=
      integral_congr_ae (.of_forall fun y ↦ by simp only [mul_pow, Real.sq_sqrt (abs_nonneg _)])
    rw [hsq1, hsq2] at hcs
    have hconv_le : |realConv G f x| ≤ ∫ y : ℝ, |G (x - y)| * |f y| := by
      rw [realConv_def]
      calc |∫ y : ℝ, G (x - y) * f y|
          ≤ ∫ y : ℝ, |G (x - y) * f y| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun y : ℝ ↦ G (x - y) * f y)
        _ = ∫ y : ℝ, |G (x - y)| * |f y| :=
            integral_congr_ae (.of_forall fun y ↦ abs_mul _ _)
    calc |realConv G f x| ^ 2
        ≤ (∫ y : ℝ, |G (x - y)| * |f y|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hconv_le 2
      _ ≤ (∫ z : ℝ, |G z|) * ∫ y : ℝ, |G (x - y)| * |f y| ^ 2 := hcs
  have hint_rhs : Integrable (fun x : ℝ ↦
      (∫ z : ℝ, |G z|) * ∫ y : ℝ, |G (x - y)| * |f y| ^ 2) volume :=
    hprod_int.integral_prod_left.const_mul _
  have hsq_int : Integrable (fun x : ℝ ↦ |realConv G f x| ^ 2) volume :=
    hint_rhs.mono' (hconv_meas.norm.pow 2) (hdom.mono fun x hx ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hx)
  have hmem : MemLp (realConv G f) 2 volume :=
    (memLp_two_iff_integrable_sq hconv_meas).mpr
      (hsq_int.congr (.of_forall fun x ↦ sq_abs (realConv G f x)))
  refine ⟨hmem, fun hGf ↦ ?_⟩
  have hG_nn : 0 ≤ ∫ z : ℝ, |G z| := integral_nonneg fun _ ↦ abs_nonneg _
  have hsq_le : ‖hGf.toLp (realConv G f)‖ ^ 2 ≤ ((∫ z : ℝ, |G z|) * ‖hf.toLp f‖) ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (hGf.toLp (realConv G f))]
    have hL : (∫ x : ℝ, ‖hGf.toLp (realConv G f) x‖ ^ 2) = ∫ x : ℝ, |realConv G f x| ^ 2 :=
      integral_congr_ae (hGf.coeFn_toLp.mono fun x hx ↦ by simp [hx])
    have hR : (∫ y : ℝ, ‖hf.toLp f y‖ ^ 2) = ∫ y : ℝ, |f y| ^ 2 :=
      integral_congr_ae (hf.coeFn_toLp.mono fun y hy ↦ by simp [hy])
    rw [hL]
    calc ∫ x : ℝ, |realConv G f x| ^ 2
        ≤ ∫ x : ℝ, (∫ z : ℝ, |G z|) * ∫ y : ℝ, |G (x - y)| * |f y| ^ 2 :=
          integral_mono_ae hsq_int hint_rhs hdom
      _ = (∫ z : ℝ, |G z|) * ∫ x : ℝ, ∫ y : ℝ, |G (x - y)| * |f y| ^ 2 :=
          integral_const_mul _ _
      _ = (∫ z : ℝ, |G z|) * ∫ q : ℝ × ℝ, |G (q.1 - q.2)| * |f q.2| ^ 2 ∂(volume.prod volume) := by
          rw [integral_prod _ hprod_int]
      _ = (∫ z : ℝ, |G z|) * ∫ y : ℝ, ∫ x : ℝ, |G (x - y)| * |f y| ^ 2 := by
          rw [integral_prod_symm _ hprod_int]
      _ = (∫ z : ℝ, |G z|) * ((∫ z : ℝ, |G z|) * ∫ y : ℝ, |f y| ^ 2) := by
          congr 1
          have hinner_int : (fun y : ℝ ↦ ∫ x : ℝ, |G (x - y)| * |f y| ^ 2) =
              fun y : ℝ ↦ (∫ z : ℝ, |G z|) * |f y| ^ 2 := by
            ext y
            rw [integral_mul_const,
              MeasureTheory.integral_sub_right_eq_self (fun z : ℝ ↦ |G z|) y]
          rw [hinner_int, integral_const_mul]
      _ = ((∫ z : ℝ, |G z|) * ‖hf.toLp f‖) ^ 2 := by
          rw [mul_pow, ← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq (hf.toLp f), hR]; ring
  nlinarith [norm_nonneg (hGf.toLp (realConv G f)), norm_nonneg (hf.toLp f), hG_nn,
    mul_nonneg hG_nn (norm_nonneg (hf.toLp f))]

/-- Continuous linear convolution operator $f \mapsto G * f$ on $L^2(\mathbb{R})$ for
$G \in L^1(\mathbb{R})$. -/
def realConvLp {G : ℝ → ℝ} (hG : Integrable G volume) :
    Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_realConv_two hG (Lp.memLp f)).1.toLp (realConv G f)
      map_add' := fun f g ↦ by
        apply Lp.ext
        have hf_int := ae_integrable_mul_of_memLp_two hG (Lp.memLp f)
        have hg_int := ae_integrable_mul_of_memLp_two hG (Lp.memLp g)
        filter_upwards [(memLp_realConv_two hG (Lp.memLp (f + g))).1.coeFn_toLp,
          Lp.coeFn_add ((memLp_realConv_two hG (Lp.memLp f)).1.toLp (realConv G f))
            ((memLp_realConv_two hG (Lp.memLp g)).1.toLp (realConv G g)),
          (memLp_realConv_two hG (Lp.memLp f)).1.coeFn_toLp,
          (memLp_realConv_two hG (Lp.memLp g)).1.coeFn_toLp,
          hf_int, hg_int] with x h1 h2 h3 h4 hfx hgx
        rw [h1, h2, Pi.add_apply, h3, h4, realConv_def, realConv_def, realConv_def,
          ← integral_add hfx hgx]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add f g] with y hy
        rw [hy, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ by
        apply Lp.ext
        filter_upwards [(memLp_realConv_two hG (Lp.memLp (c • f))).1.coeFn_toLp,
          Lp.coeFn_smul c ((memLp_realConv_two hG (Lp.memLp f)).1.toLp (realConv G f)),
          (memLp_realConv_two hG (Lp.memLp f)).1.coeFn_toLp] with x h1 h2 h3
        simp only [RingHom.id_apply]
        rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul, realConv_def, realConv_def,
          ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c f] with y hy
        rw [hy, Pi.smul_apply, smul_eq_mul]; ring }
    (∫ x : ℝ, |G x|)
    (fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      simpa only [Lp.toLp_coeFn] using
        (memLp_realConv_two hG (Lp.memLp f)).2 (memLp_realConv_two hG (Lp.memLp f)).1)

/-- Almost-everywhere evaluation of `realConvLp`. -/
theorem coeFn_realConvLp {G : ℝ → ℝ} (hG : Integrable G volume) (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (⇑(realConvLp hG f) : ℝ → ℝ) =ᵐ[volume] realConv G f :=
  (memLp_realConv_two hG (Lp.memLp f)).1.coeFn_toLp

/-- **Fourier product law for $L^1 * L^2$ convolution**:
$\widehat{G * f}(p) = \sqrt{2\pi}\,\widehat{G}(p)\,\widehat{f}(p)$ almost everywhere on $\mathbb{R}$
for $G \in L^1(\mathbb{R})$ and $f \in L^2(\mathbb{R})$. -/
theorem coeFn_fourier1DRealLp_realConv_ae {G : ℝ → ℝ} (hG : Integrable G volume)
    (f : Lp ℝ 2 (volume : Measure ℝ)) :
    (⇑(fourier1DRealLp (realConvLp hG f)) : ℝ → ℂ) =ᵐ[volume]
      fun p : ℝ ↦ Real.sqrt (2 * Real.pi) * fourier1DReal G p * fourier1DRealLp f p := by
  let multFn : ℝ → ℂ := fun p ↦ (Real.sqrt (2 * Real.pi) : ℂ) * fourier1DReal G p
  have hmult_cont : Continuous multFn := by
    have hG_cont : Continuous (𝓕 (fun x ↦ (G x : ℂ))) := hG.ofReal.continuous_fourier
    have heq : multFn = fun p : ℝ ↦ 𝓕 (fun x ↦ (G x : ℂ)) ((2 * Real.pi)⁻¹ * p) := by
      ext p
      dsimp only [multFn]
      rw [fourier1DReal_def, fourier1D, MeasureTheory.bochnerFourier_eq_smul_fourier,
        Module.finrank_self, Nat.cast_one, two_pi_rpow_neg_half_eq]
      simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one]
      have hpos : 0 < Real.sqrt (2 * Real.pi) := by positivity
      field_simp [show (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 by exact_mod_cast hpos.ne']
    rw [heq]
    exact hG_cont.comp (continuous_const.mul continuous_id)
  have hmult_bound : ∀ p : ℝ, ‖multFn p‖ ≤ ∫ x : ℝ, |G x| := by
    intro p
    dsimp only [multFn]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hle := norm_fourier1DReal_le G p
    have hpos : 0 < Real.sqrt (2 * Real.pi) := by positivity
    calc Real.sqrt (2 * Real.pi) * ‖fourier1DReal G p‖
        ≤ Real.sqrt (2 * Real.pi) * ((1 / Real.sqrt (2 * Real.pi)) * ∫ x : ℝ, |G x|) := by
          gcongr
      _ = ∫ x : ℝ, |G x| := by field_simp [hpos.ne']
  have hmult_mem : ∀ g : Lp ℂ 2 (volume : Measure ℝ), MemLp (fun p ↦ multFn p * g p) 2 volume :=
    fun g ↦ ((Lp.memLp g).norm.const_mul (∫ x : ℝ, |G x|)).mono'
      (hmult_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
      (.of_forall fun p ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hmult_bound p) (norm_nonneg _))
  let multOp : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
    LinearMap.mkContinuous
      { toFun := fun g ↦ (hmult_mem g).toLp (fun p ↦ multFn p * g p)
        map_add' := fun g₁ g₂ ↦ by
          apply Lp.ext
          filter_upwards [(hmult_mem (g₁ + g₂)).coeFn_toLp,
            Lp.coeFn_add ((hmult_mem g₁).toLp (fun p ↦ multFn p * g₁ p))
              ((hmult_mem g₂).toLp (fun p ↦ multFn p * g₂ p)),
            (hmult_mem g₁).coeFn_toLp, (hmult_mem g₂).coeFn_toLp, Lp.coeFn_add g₁ g₂]
            with p h1 h2 h3 h4 h5
          rw [h1, h2, Pi.add_apply, h3, h4, h5, Pi.add_apply, mul_add]
        map_smul' := fun c g ↦ by
          apply Lp.ext
          filter_upwards [(hmult_mem (c • g)).coeFn_toLp,
            Lp.coeFn_smul c ((hmult_mem g).toLp (fun p ↦ multFn p * g p)),
            (hmult_mem g).coeFn_toLp, Lp.coeFn_smul c g] with p h1 h2 h3 h4
          simp only [RingHom.id_apply]
          rw [h1, h2, Pi.smul_apply, h3, h4, Pi.smul_apply, Complex.real_smul, Complex.real_smul]
          ring }
      (∫ x : ℝ, |G x|)
      (fun g ↦ by
        change ‖(hmult_mem g).toLp (fun p ↦ multFn p * g p)‖ ≤ (∫ x : ℝ, |G x|) * ‖g‖
        rw [Lp.norm_def, Lp.norm_def]
        have hG_nn : 0 ≤ ∫ x : ℝ, |G x| := integral_nonneg fun _ ↦ abs_nonneg _
        have h1 : eLpNorm ((hmult_mem g).toLp (fun p ↦ multFn p * g p)) 2 volume ≤
            ENNReal.ofReal (∫ x : ℝ, |G x|) * eLpNorm g 2 volume := by
          rw [eLpNorm_congr_ae (hmult_mem g).coeFn_toLp]
          calc eLpNorm (fun p ↦ multFn p * g p) 2 volume
              ≤ eLpNorm (fun p ↦ (∫ x : ℝ, |G x|) * ‖g p‖) 2 volume :=
                eLpNorm_mono (hmult_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
                  fun p ↦ by
                    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg hG_nn (norm_nonneg _))]
                    exact mul_le_mul_of_nonneg_right (hmult_bound p) (norm_nonneg _)
            _ = ENNReal.ofReal (∫ x : ℝ, |G x|) * eLpNorm g 2 volume := by
                have heq_f : (fun p ↦ (∫ x : ℝ, |G x|) * ‖g p‖) =
                    fun p ↦ ‖((∫ x : ℝ, |G x|) • (g : ℝ → ℂ)) p‖ := by
                  ext p; rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hG_nn]
                rw [heq_f, eLpNorm_norm, eLpNorm_const_smul]
                · rw [Real.eNorm_eq_ofReal hG_nn]
                · exact (Lp.aestronglyMeasurable g).const_smul _
        calc (eLpNorm ((hmult_mem g).toLp (fun p ↦ multFn p * g p)) 2 volume).toReal
            ≤ (ENNReal.ofReal (∫ x : ℝ, |G x|) * eLpNorm g 2 volume).toReal :=
              ENNReal.toReal_mono
                (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top g)) h1
          _ = (∫ x : ℝ, |G x|) * (eLpNorm g 2 volume).toReal := by
              rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hG_nn])
  let LHS : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
    (((fourier1DLp.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).comp
      (Complex.ofRealCLM.compLpL 2 volume)).comp (realConvLp hG))
  let RHS : Lp ℝ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ) :=
    multOp.comp ((fourier1DLp.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ).comp
      (Complex.ofRealCLM.compLpL 2 volume))
  have heq_op : LHS f = RHS f := by
    refine DenseRange.induction_on
      (SchwartzMap.denseRange_toLpCLM (E := ℝ) (F := ℝ) (p := 2) ENNReal.ofNat_ne_top) f
      (isClosed_eq LHS.continuous RHS.continuous) fun φ ↦ ?_
    rw [SchwartzMap.toLpCLM_apply]
    let gC : ℝ → ℂ := fun x ↦ (G x : ℂ)
    let φC : ℝ → ℂ := fun x ↦ (φ x : ℂ)
    have hgC : Integrable gC volume := hG.ofReal
    have hφC : Integrable φC volume := φ.integrable.ofReal
    have hconv_real : realConv G (φ : ℝ → ℝ) =
        G ⋆[ContinuousLinearMap.mul ℝ ℝ] (φ : ℝ → ℝ) := by
      ext x
      simp only [realConv_def, MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
      have hshift := MeasureTheory.integral_sub_left_eq_self
        (fun y : ℝ ↦ G (x - y) * (φ : ℝ → ℝ) y) volume x
      simp_rw [sub_sub_cancel] at hshift
      exact hshift.symm
    have hconv_eq : (fun x : ℝ ↦ (realConv G (φ : ℝ → ℝ) x : ℂ)) =
        gC ⋆[ContinuousLinearMap.mul ℂ ℂ] φC := by
      ext x
      simp only [realConv_def, MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply',
        gC, φC]
      have hint_y : Integrable (fun y : ℝ ↦ G (x - y) * (φ : ℝ → ℝ) y) volume := by
        refine (hG.norm.comp_sub_left x).mul_const (SchwartzMap.seminorm ℝ 0 0 φ) |>.mono'
          ((aestronglyMeasurable_sub_left_const hG.aestronglyMeasurable x).mul
            φ.integrable.aestronglyMeasurable) (.of_forall fun y ↦ ?_)
        simp only [Real.norm_eq_abs, abs_mul]
        have hφ_le : |φ y| ≤ SchwartzMap.seminorm ℝ 0 0 φ := by
          simpa [Real.norm_eq_abs] using SchwartzMap.le_seminorm ℝ 0 0 φ y
        nlinarith [abs_nonneg (G (x - y))]
      have hmul_c : (fun y : ℝ ↦ Complex.ofRealCLM (G (x - y) * (φ : ℝ → ℝ) y)) =
          fun y : ℝ ↦ (G (x - y) : ℂ) * ((φ : ℝ → ℝ) y : ℂ) := by
        ext y; exact Complex.ofReal_mul _ _
      rw [← Complex.ofRealCLM_apply, ← Complex.ofRealCLM.integral_comp_comm hint_y, hmul_c]
      have hshift := MeasureTheory.integral_sub_left_eq_self
        (fun y : ℝ ↦ (G (x - y) : ℂ) * ((φ : ℝ → ℝ) y : ℂ)) volume x
      simp_rw [sub_sub_cancel] at hshift
      exact hshift.symm
    have hconv_int : Integrable (realConv G (φ : ℝ → ℝ)) volume := by
      rw [hconv_real]
      exact hG.integrable_convolution (L := ContinuousLinearMap.mul ℝ ℝ) φ.integrable
    have hconv_mem : MemLp (realConv G (φ : ℝ → ℝ)) 2 volume :=
      (memLp_realConv_two hG (φ.memLp 2 volume)).1
    have hconv_lp : realConvLp hG (φ.toLp 2 volume) =
        hconv_mem.toLp (realConv G (φ : ℝ → ℝ)) := by
      apply Lp.ext
      filter_upwards [coeFn_realConvLp hG (φ.toLp 2 volume), hconv_mem.coeFn_toLp] with x h1 h2
      rw [h1, h2]
      have hint_x : Integrable (fun y : ℝ ↦ G (x - y) * (φ.toLp 2 volume) y) volume := by
        refine ((hG.norm.comp_sub_left x).const_mul (SchwartzMap.seminorm ℝ 0 0 φ)).mono'
          ((aestronglyMeasurable_sub_left_const hG.aestronglyMeasurable x).mul
            (Lp.aestronglyMeasurable _)) ?_
        filter_upwards [φ.coeFn_toLp 2 volume] with y hy
        simp only [Real.norm_eq_abs, abs_mul, hy]
        have hφ_le : |φ y| ≤ SchwartzMap.seminorm ℝ 0 0 φ := by
          simpa [Real.norm_eq_abs] using SchwartzMap.le_seminorm ℝ 0 0 φ y
        nlinarith [abs_nonneg (G (x - y))]
      rw [realConv_def, realConv_def]
      refine integral_congr_ae ?_
      filter_upwards [φ.coeFn_toLp 2 volume] with y hy
      rw [hy]
    have hφ_toLp : φ.toLp 2 volume = (φ.memLp 2 volume).toLp (φ : ℝ → ℝ) :=
      Lp.ext ((φ.coeFn_toLp 2 volume).trans (φ.memLp 2 volume).coeFn_toLp.symm)
    apply Lp.ext
    have hL_ae : (⇑(LHS (φ.toLp 2 volume)) : ℝ → ℂ) =ᵐ[volume]
        fourier1DReal (realConv G (φ : ℝ → ℝ)) := by
      change (⇑(fourier1DRealLp (realConvLp hG (φ.toLp 2 volume))) : ℝ → ℂ) =ᵐ[volume] _
      rw [hconv_lp]
      exact coeFn_fourier1DRealLp_toLp hconv_int hconv_mem
    have hR_ae : (⇑(RHS (φ.toLp 2 volume)) : ℝ → ℂ) =ᵐ[volume]
        fun p : ℝ ↦ multFn p * fourier1DReal (φ : ℝ → ℝ) p := by
      change (⇑(multOp (fourier1DRealLp (φ.toLp 2 volume))) : ℝ → ℂ) =ᵐ[volume] _
      dsimp only [multOp, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
      rw [hφ_toLp]
      filter_upwards [(hmult_mem _).coeFn_toLp,
        coeFn_fourier1DRealLp_toLp φ.integrable (φ.memLp 2 volume)] with p h1 h2
      rw [h1, h2]
    filter_upwards [hL_ae, hR_ae] with p hL hR
    rw [hL, hR]
    dsimp only [multFn]
    rw [fourier1DReal_def, fourier1DReal_def, fourier1DReal_def,
      fourier1D, fourier1D, fourier1D,
      MeasureTheory.bochnerFourier_eq_smul_fourier,
      MeasureTheory.bochnerFourier_eq_smul_fourier,
      MeasureTheory.bochnerFourier_eq_smul_fourier,
      Module.finrank_self, Nat.cast_one, two_pi_rpow_neg_half_eq,
      hconv_eq, Real.fourier_mul_convolution_eq hgC hφC]
    dsimp only [gC, φC]
    simp only [Complex.real_smul, smul_eq_mul, Complex.ofReal_div, Complex.ofReal_one]
    have hpos : 0 < Real.sqrt (2 * Real.pi) := by positivity
    field_simp [show (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 by exact_mod_cast hpos.ne']
  filter_upwards [EventuallyEq.of_eq (congrArg (fun u : Lp ℂ 2 volume ↦ (u : ℝ → ℂ)) heq_op),
    (hmult_mem (fourier1DRealLp f)).coeFn_toLp] with p h1 h2
  change (⇑(LHS f) : ℝ → ℂ) p = Real.sqrt (2 * Real.pi) * fourier1DReal G p * fourier1DRealLp f p
  rw [h1]
  exact h2

end Papers.arxiv_2504_10628
