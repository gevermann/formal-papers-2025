module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Hatifi, "Geometry-Controlled
   Freezing and Revival of Bell Nonlocality through Environmental Memory", arXiv:2508.07046
   (v2), https://arxiv.org/abs/2508.07046, DOI: https://doi.org/10.1103/mycc-r3bx. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07046.Defs
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Fourier.FourierTransform
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Continuum-Limit Pseudomode Dynamics and Near-Node Scaling (`arXiv:2508.07046v2`)

Formalization of the continuum-limit single-excitation pseudomode theory (Main Text,
lines 167–274) and the energy-dependent Schur/Feshbach reduction with near-node lifetime
scaling (Appendix C, lines 554–830) of `arXiv:2508.07046v2`.
-/

namespace Papers.arxiv_2508_07046

open Complex MeasureTheory Filter
open scoped Topology FourierTransform

public section

/-! ### 1. Lorentzian bath memory kernel Fourier transform -/

private lemma hasDerivAt_cexp_neg_mul (c : ℂ) (x : ℝ) :
    HasDerivAt (fun u : ℝ ↦ Complex.exp (-c * (u : ℂ)))
      (-c * Complex.exp (-c * (x : ℂ))) x := by
  have h1 : HasDerivAt (fun u : ℝ ↦ -c * (u : ℂ)) (-c) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-c)
  simpa [mul_comm] using h1.cexp

private lemma tendsto_cexp_neg_mul_atTop {c : ℂ} (hc : 0 < c.re) :
    Tendsto (fun x : ℝ ↦ Complex.exp (-c * (x : ℂ))) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hre : ∀ x : ℝ, ‖Complex.exp (-c * (x : ℂ))‖ = Real.exp (-c.re * x) := by
    intro x
    rw [Complex.norm_exp]
    simp [mul_comm]
  simp_rw [hre]
  have hlim : Tendsto (fun x : ℝ ↦ -c.re * x) atTop atBot :=
    Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
  exact Real.tendsto_exp_atBot.comp hlim

private lemma integrableOn_cexp_neg_mul_Ioi {c : ℂ} (hc : 0 < c.re) :
    IntegrableOn (fun x : ℝ ↦ Complex.exp (-c * (x : ℂ))) (Set.Ioi 0) :=
  integrableOn_exp_mul_complex_Ioi (a := -c) (by simpa using hc) 0

private lemma integral_Ioi_cexp_neg_mul {c : ℂ} (hc : 0 < c.re) :
    (∫ x : ℝ in Set.Ioi 0, Complex.exp (-c * (x : ℂ))) = c⁻¹ := by
  have ha : (-c).re < 0 := by simpa using hc
  rw [integral_exp_mul_complex_Ioi ha 0, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    neg_div_neg_eq, one_div]

private lemma integrable_cexp_neg_mul_abs_real {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ Real.exp (-a * |x|)) := by
  have hpos : IntegrableOn (fun x : ℝ ↦ Real.exp (-a * |x|)) (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -a < 0) 0).congr_fun
      (fun x hx ↦ by simp [abs_of_pos hx]) measurableSet_Ioi
  have hneg : IntegrableOn (fun x : ℝ ↦ Real.exp (-a * |x|)) (Set.Iic 0) :=
    (integrableOn_exp_mul_Iic ha 0).congr_fun
      (fun x hx ↦ by simp [abs_of_nonpos hx]) measurableSet_Iic
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi]
  exact hneg.union hpos

private lemma integrable_cexp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ (Real.exp (-a * |x|) : ℂ)) :=
  (integrable_cexp_neg_mul_abs_real ha).ofReal

private lemma fourier_cexp_neg_mul_abs {a : ℝ} (ha : 0 < a) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (Real.exp (-a * |x|) : ℂ)) ξ =
      (2 * (a : ℂ)) / ((a : ℂ) ^ 2 + (2 * Real.pi * (ξ : ℂ)) ^ 2) := by
  rw [Real.fourier_eq']
  have hrew :
      (∫ v : ℝ, Complex.exp (((-2 * Real.pi * inner ℝ v ξ : ℝ) : ℂ) * I) •
          (Real.exp (-a * |v|) : ℂ)) =
        ∫ x : ℝ, Complex.exp (-2 * Real.pi * (x : ℂ) * (ξ : ℂ) * I) *
          (Real.exp (-a * |x|) : ℂ) := by
    congr 1
    ext x
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 2
    push_cast
    ring
  rw [hrew]
  have hint : Integrable (fun x : ℝ ↦
      Complex.exp (-2 * Real.pi * (x : ℂ) * (ξ : ℂ) * I) * (Real.exp (-a * |x|) : ℂ)) := by
    refine (integrable_cexp_neg_mul_abs_real ha).mono' (by fun_prop) ?_
    filter_upwards with x
    have hnorm : ‖Complex.exp (-2 * Real.pi * (x : ℂ) * (ξ : ℂ) * I)‖ = 1 := by
      rw [Complex.norm_exp]
      have hre : (-2 * Real.pi * (x : ℂ) * (ξ : ℂ) * I).re = 0 := by
        have : -2 * Real.pi * (x : ℂ) * (ξ : ℂ) * I =
            ((-2 * Real.pi * x * ξ : ℝ) : ℂ) * I := by push_cast; ring
        rw [this, Complex.mul_I_re, Complex.ofReal_im, neg_zero]
      rw [hre, Real.exp_zero]
    rw [norm_mul, hnorm, one_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hcompl : (Set.Ioi (0 : ℝ))ᶜ = Set.Iic 0 := Set.compl_Ioi
  have hsplit := (integral_add_compl (s := Set.Ioi (0 : ℝ)) measurableSet_Ioi hint).symm
  rw [hcompl, ← Measure.restrict_congr_set Iio_ae_eq_Iic] at hsplit
  rw [hsplit]
  let c₁ : ℂ := (a : ℂ) + 2 * Real.pi * (ξ : ℂ) * I
  let c₂ : ℂ := (a : ℂ) - 2 * Real.pi * (ξ : ℂ) * I
  have hc₁ : 0 < c₁.re := by simp [c₁, ha]
  have hc₂ : 0 < c₂.re := by simp [c₂, ha]
  have hpos : (∫ x : ℝ in Set.Ioi 0,
      Complex.exp (-2 * Real.pi * (x : ℂ) * (ξ : ℂ) * I) * (Real.exp (-a * |x|) : ℂ)) =
      c₁⁻¹ := by
    rw [← integral_Ioi_cexp_neg_mul hc₁]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [abs_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [c₁]
    push_cast
    ring
  have hneg : (∫ x : ℝ in Set.Iio 0,
      Complex.exp (-2 * Real.pi * (x : ℂ) * (ξ : ℂ) * I) * (Real.exp (-a * |x|) : ℂ)) =
      c₂⁻¹ := by
    have himg : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by
      ext x
      simp
    have hmap : (∫ x : ℝ in Set.Iio 0,
        Complex.exp (-2 * Real.pi * (x : ℂ) * (ξ : ℂ) * I) * (Real.exp (-a * |x|) : ℂ)) =
        ∫ x : ℝ in Set.Ioi 0,
          Complex.exp (-2 * Real.pi * ((-x : ℝ) : ℂ) * (ξ : ℂ) * I) *
            (Real.exp (-a * |-x|) : ℂ) := by
      have mp := Measure.measurePreserving_neg (volume : Measure ℝ)
      have hpre := mp.setIntegral_preimage_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
        (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * ((-x : ℝ) : ℂ) * (ξ : ℂ) * I) *
          (Real.exp (-a * |-x|) : ℂ)) (Set.Ioi 0)
      rw [himg] at hpre
      rw [← hpre]
      refine setIntegral_congr_fun measurableSet_Iio fun x _ ↦ ?_
      simp
    rw [hmap, ← integral_Ioi_cexp_neg_mul hc₂]
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    rw [abs_neg, abs_of_pos hx, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    simp only [c₂]
    push_cast
    ring
  rw [hpos, hneg]
  have hc₁0 : c₁ ≠ 0 := by intro h; rw [h] at hc₁; simp at hc₁
  have hc₂0 : c₂ ≠ 0 := by intro h; rw [h] at hc₂; simp at hc₂
  have hprod : c₁ * c₂ = (a : ℂ) ^ 2 + (2 * Real.pi * (ξ : ℂ)) ^ 2 := by
    simp only [c₁, c₂]
    ring_nf
    rw [I_sq]
    ring
  have hsum : c₁⁻¹ + c₂⁻¹ = (c₁ + c₂) / (c₁ * c₂) := by
    field_simp [hc₁0, hc₂0]
    ring
  rw [hsum, hprod]
  simp only [c₁, c₂]
  ring

private lemma integrable_fourier_cexp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (𝓕 (fun x : ℝ ↦ (Real.exp (-a * |x|) : ℂ))) := by
  have hfn : 𝓕 (fun x : ℝ ↦ (Real.exp (-a * |x|) : ℂ)) =
      fun ξ : ℝ ↦ ((2 * a / (a ^ 2 + (2 * Real.pi * ξ) ^ 2) : ℝ) : ℂ) := by
    ext ξ
    rw [fourier_cexp_neg_mul_abs ha ξ]
    push_cast
    rfl
  rw [hfn]
  refine Integrable.ofReal ?_
  have hscale : Integrable (fun ξ : ℝ ↦ (1 + (2 * Real.pi / a * ξ) ^ 2)⁻¹) := by
    have hne : (2 * Real.pi / a : ℝ) ≠ 0 := by positivity
    simpa using integrable_inv_one_add_sq.comp_mul_left' hne
  refine (hscale.const_mul (2 / a)).congr (Filter.Eventually.of_forall fun ξ ↦ ?_)
  have ha0 : a ≠ 0 := ha.ne'
  dsimp only
  calc 2 / a * (1 + (2 * Real.pi / a * ξ) ^ 2)⁻¹
      = (2 * a) * (a ^ 2)⁻¹ * (1 + (2 * Real.pi / a * ξ) ^ 2)⁻¹ := by
        rw [div_eq_mul_inv]
        congr 1
        rw [sq, mul_inv, ← mul_assoc, mul_assoc 2 a a⁻¹, mul_inv_cancel₀ ha0, mul_one]
    _ = (2 * a) * ((1 + (2 * Real.pi / a * ξ) ^ 2) * a ^ 2)⁻¹ := by
        rw [mul_assoc, ← mul_inv, mul_comm (a ^ 2)]
    _ = 2 * a / (a ^ 2 + (2 * Real.pi * ξ) ^ 2) := by
        rw [div_eq_mul_inv]
        congr 2
        field_simp [ha0]

/-- Exact Fourier transform of the Lorentzian bath spectral density `J_L(ω)` for `λ > 0`:
`∫ ω, J_L(ω) e^{-i ω t} dω = π γ λ e^{-λ |t| - i ω₀ t}` (`Manuscript.tex` lines 171–178). -/
theorem lorentzianMemoryKernel_fourier (ω₀ γ : ℝ) {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    (∫ ω : ℝ, (lorentzianSpectralDensity ω₀ γ lam ω : ℂ) *
      Complex.exp (-I * (ω : ℂ) * (t : ℂ))) =
      ((Real.pi * γ * lam : ℝ) : ℂ) *
        Complex.exp (-(lam : ℂ) * ((|t| : ℝ) : ℂ) - I * (ω₀ : ℂ) * (t : ℂ)) := by
  have hinv := Continuous.fourierInv_fourier_eq
    (by fun_prop : Continuous fun x : ℝ ↦ (Real.exp (-lam * |x|) : ℂ))
    (integrable_cexp_neg_mul_abs hlam) (integrable_fourier_cexp_neg_mul_abs hlam)
  have ht := congrFun hinv (-t)
  rw [Real.fourierInv_eq'] at ht
  simp_rw [fourier_cexp_neg_mul_abs hlam] at ht
  have ht' :
      (∫ ξ : ℝ, Complex.exp (2 * Real.pi * (ξ : ℂ) * ((-t : ℝ) : ℂ) * I) *
        ((2 * (lam : ℂ)) / ((lam : ℂ) ^ 2 + (2 * Real.pi * (ξ : ℂ)) ^ 2))) =
        (Real.exp (-lam * |-t|) : ℂ) := by
    rw [← ht]
    congr 1
    ext ξ
    simp only [smul_eq_mul, RCLike.inner_apply, conj_trivial]
    congr 2
    push_cast
    ring
  have hshift :
      (∫ ω : ℝ, (lorentzianSpectralDensity ω₀ γ lam ω : ℂ) *
        Complex.exp (-I * (ω : ℂ) * (t : ℂ))) =
      ∫ u : ℝ, (lorentzianSpectralDensity ω₀ γ lam (u + ω₀) : ℂ) *
        Complex.exp (-I * ((u + ω₀ : ℝ) : ℂ) * (t : ℂ)) :=
    (integral_add_right_eq_self (fun ω : ℝ ↦
      (lorentzianSpectralDensity ω₀ γ lam ω : ℂ) *
        Complex.exp (-I * (ω : ℂ) * (t : ℂ))) ω₀).symm
  rw [hshift]
  have hscale :
      (∫ u : ℝ, (lorentzianSpectralDensity ω₀ γ lam (u + ω₀) : ℂ) *
        Complex.exp (-I * ((u + ω₀ : ℝ) : ℂ) * (t : ℂ))) =
      |(2 * Real.pi : ℝ)| •
        ∫ ξ : ℝ, (lorentzianSpectralDensity ω₀ γ lam (2 * Real.pi * ξ + ω₀) : ℂ) *
          Complex.exp (-I * ((2 * Real.pi * ξ + ω₀ : ℝ) : ℂ) * (t : ℂ)) := by
    have h := Measure.integral_comp_mul_left
      (fun u : ℝ ↦ (lorentzianSpectralDensity ω₀ γ lam (u + ω₀) : ℂ) *
        Complex.exp (-I * ((u + ω₀ : ℝ) : ℂ) * (t : ℂ))) (2 * Real.pi)
    rw [abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)] at h
    rw [abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    exact ((eq_inv_smul_iff₀ (by positivity)).mp h).symm
  rw [hscale, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), real_smul]
  have hint_eq :
      (∫ ξ : ℝ, (lorentzianSpectralDensity ω₀ γ lam (2 * Real.pi * ξ + ω₀) : ℂ) *
        Complex.exp (-I * ((2 * Real.pi * ξ + ω₀ : ℝ) : ℂ) * (t : ℂ))) =
      (((γ * lam / 2 : ℝ) : ℂ) * Complex.exp (-I * (ω₀ : ℂ) * (t : ℂ))) *
        ∫ ξ : ℝ, Complex.exp (2 * Real.pi * (ξ : ℂ) * ((-t : ℝ) : ℂ) * I) *
          ((2 * (lam : ℂ)) / ((lam : ℂ) ^ 2 + (2 * Real.pi * (ξ : ℂ)) ^ 2)) := by
    rw [← integral_const_mul]
    congr 1
    ext ξ
    rw [lorentzianSpectralDensity_def]
    have harg : -I * ((2 * Real.pi * ξ + ω₀ : ℝ) : ℂ) * (t : ℂ) =
        (-I * (ω₀ : ℂ) * (t : ℂ)) + (2 * Real.pi * (ξ : ℂ) * ((-t : ℝ) : ℂ) * I) := by
      push_cast
      ring
    rw [harg, Complex.exp_add]
    have hlam0 : (lam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hlam.ne'
    have hden : (lam : ℂ) ^ 2 + (2 * Real.pi * (ξ : ℂ)) ^ 2 ≠ 0 := by
      have hpos : 0 < lam ^ 2 + (2 * Real.pi * ξ) ^ 2 := by positivity
      exact_mod_cast hpos.ne'
    push_cast
    field_simp [hlam0, hden]
    ring
  have hexp :
      Complex.exp (-(lam : ℂ) * ((|t| : ℝ) : ℂ) - I * (ω₀ : ℂ) * (t : ℂ)) =
        Complex.exp ((-lam : ℂ) * ((|t| : ℝ) : ℂ)) *
          Complex.exp (-I * (ω₀ : ℂ) * (t : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hint_eq, ht', abs_neg, Complex.ofReal_exp, hexp]
  push_cast
  ring

/-- Causal exponential bath memory kernel `K(t) = g^2 e^{-(λ - i ω₀) t}` for `t ≥ 0`
under `g^2 = γ λ / 2` (`Manuscript.tex` lines 176–178). -/
theorem lorentzianMemoryKernel_eq (ω₀ γ g : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (hg : g ^ 2 = γ * lam / 2) {t : ℝ} (ht : 0 ≤ t) :
    ((2 * Real.pi)⁻¹ : ℂ) *
      (∫ ω : ℝ, (lorentzianSpectralDensity ω₀ γ lam ω : ℂ) *
        Complex.exp (I * (ω : ℂ) * (t : ℂ))) =
      ((g ^ 2 : ℝ) : ℂ) * Complex.exp (-((lam : ℂ) - I * (ω₀ : ℂ)) * (t : ℂ)) := by
  have hneg :
      (∫ ω : ℝ, (lorentzianSpectralDensity ω₀ γ lam ω : ℂ) *
        Complex.exp (I * (ω : ℂ) * (t : ℂ))) =
      ∫ ω : ℝ, (lorentzianSpectralDensity ω₀ γ lam ω : ℂ) *
        Complex.exp (-I * (ω : ℂ) * ((-t : ℝ) : ℂ)) := by
    congr 1
    ext ω
    congr 2
    push_cast
    ring
  rw [hneg, lorentzianMemoryKernel_fourier ω₀ γ hlam (-t), abs_neg, abs_of_nonneg ht, hg]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne'
  have hexp : -(lam : ℂ) * (t : ℂ) - I * (ω₀ : ℂ) * ((-t : ℝ) : ℂ) =
      -((lam : ℂ) - I * (ω₀ : ℂ)) * (t : ℂ) := by
    push_cast
    ring
  rw [hexp]
  push_cast
  field_simp [hpi]

/-! ### 2. Four-mode ODE and Volterra integro-differential equivalence -/

/-- Right-hand side `M(φ) X` of the continuum-limit four-mode linear ODE system
(`Manuscript.tex`, Eqs. `eq:cont_odes` and `eq:M_full`). -/
@[expose] noncomputable def fourModeRHS (ω₀ J g lam φ : ℝ) (X : Fin 4 → ℂ) : Fin 4 → ℂ :=
  (fourModeMatrix ω₀ J g lam φ).mulVec X

theorem fourModeRHS_def (ω₀ J g lam φ : ℝ) (X : Fin 4 → ℂ) :
    fourModeRHS ω₀ J g lam φ X = (fourModeMatrix ω₀ J g lam φ).mulVec X := rfl

private lemma fourModeMatrix_block00 (ω₀ J g lam φ : ℝ) (i j : Fin 2) :
    fourModeMatrix ω₀ J g lam φ (fourModeSplitEquiv (Sum.inl i))
        (fourModeSplitEquiv (Sum.inl j)) =
      qubitBlockMatrix ω₀ J i j :=
  congrFun (congrFun (fourModeMatrix_submatrix_splitEquiv ω₀ J g lam φ)
    (Sum.inl i)) (Sum.inl j)

private lemma fourModeMatrix_block01 (ω₀ J g lam φ : ℝ) (i j : Fin 2) :
    fourModeMatrix ω₀ J g lam φ (fourModeSplitEquiv (Sum.inl i))
        (fourModeSplitEquiv (Sum.inr j)) =
      couplingBlockMatrix g φ i j :=
  congrFun (congrFun (fourModeMatrix_submatrix_splitEquiv ω₀ J g lam φ)
    (Sum.inl i)) (Sum.inr j)

private lemma fourModeMatrix_block10 (ω₀ J g lam φ : ℝ) (i j : Fin 2) :
    fourModeMatrix ω₀ J g lam φ (fourModeSplitEquiv (Sum.inr i))
        (fourModeSplitEquiv (Sum.inl j)) =
      sensorBlockMatrix g i j :=
  congrFun (congrFun (fourModeMatrix_submatrix_splitEquiv ω₀ J g lam φ)
    (Sum.inr i)) (Sum.inl j)

private lemma fourModeMatrix_block11 (ω₀ J g lam φ : ℝ) (i j : Fin 2) :
    fourModeMatrix ω₀ J g lam φ (fourModeSplitEquiv (Sum.inr i))
        (fourModeSplitEquiv (Sum.inr j)) =
      bathBlockMatrix ω₀ lam i j :=
  congrFun (congrFun (fourModeMatrix_submatrix_splitEquiv ω₀ J g lam φ)
    (Sum.inr i)) (Sum.inr j)

private lemma fourModeSplitEquiv_inl_zero : fourModeSplitEquiv (Sum.inl 0) = 0 := by decide
private lemma fourModeSplitEquiv_inl_one : fourModeSplitEquiv (Sum.inl 1) = 1 := by decide
private lemma fourModeSplitEquiv_inr_zero : fourModeSplitEquiv (Sum.inr 0) = 2 := by decide
private lemma fourModeSplitEquiv_inr_one : fourModeSplitEquiv (Sum.inr 1) = 3 := by decide

@[simp]
theorem fourModeRHS_apply_zero (ω₀ J g lam φ : ℝ) (X : Fin 4 → ℂ) :
    fourModeRHS ω₀ J g lam φ X 0 =
      -I * ((ω₀ + J : ℝ) : ℂ) * X 0 +
        2 * I * (g : ℂ) * ((Real.cos φ ^ 2 : ℝ) : ℂ) * X 2 -
        (g : ℂ) * ((Real.sin (2 * φ) : ℝ) : ℂ) * X 3 := by
  rw [fourModeRHS_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h00 := fourModeMatrix_block00 ω₀ J g lam φ 0 0
  have h01 := fourModeMatrix_block00 ω₀ J g lam φ 0 1
  have h02 := fourModeMatrix_block01 ω₀ J g lam φ 0 0
  have h03 := fourModeMatrix_block01 ω₀ J g lam φ 0 1
  rw [fourModeSplitEquiv_inl_zero] at h00 h01 h02 h03
  rw [fourModeSplitEquiv_inl_one] at h01
  rw [fourModeSplitEquiv_inr_zero] at h02
  rw [fourModeSplitEquiv_inr_one] at h03
  rw [h00, h01, h02, h03]
  simp only [qubitBlockMatrix_apply, couplingBlockMatrix_apply, Fin.isValue, ↓reduceIte,
    zero_ne_one, one_ne_zero, zero_mul, add_zero]
  ring

@[simp]
theorem fourModeRHS_apply_one (ω₀ J g lam φ : ℝ) (X : Fin 4 → ℂ) :
    fourModeRHS ω₀ J g lam φ X 1 =
      -I * ((ω₀ - J : ℝ) : ℂ) * X 1 +
        (g : ℂ) * ((Real.sin (2 * φ) : ℝ) : ℂ) * X 2 +
        2 * I * (g : ℂ) * ((Real.sin φ ^ 2 : ℝ) : ℂ) * X 3 := by
  rw [fourModeRHS_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h10 := fourModeMatrix_block00 ω₀ J g lam φ 1 0
  have h11 := fourModeMatrix_block00 ω₀ J g lam φ 1 1
  have h12 := fourModeMatrix_block01 ω₀ J g lam φ 1 0
  have h13 := fourModeMatrix_block01 ω₀ J g lam φ 1 1
  rw [fourModeSplitEquiv_inl_one] at h10 h11 h12 h13
  rw [fourModeSplitEquiv_inl_zero] at h10
  rw [fourModeSplitEquiv_inr_zero] at h12
  rw [fourModeSplitEquiv_inr_one] at h13
  rw [h10, h11, h12, h13]
  simp only [qubitBlockMatrix_apply, couplingBlockMatrix_apply, Fin.isValue, ↓reduceIte,
    one_ne_zero, zero_mul, zero_add]

@[simp]
theorem fourModeRHS_apply_two (ω₀ J g lam φ : ℝ) (X : Fin 4 → ℂ) :
    fourModeRHS ω₀ J g lam φ X 2 =
      I * (g : ℂ) * X 0 - ((lam : ℂ) - I * (ω₀ : ℂ)) * X 2 := by
  rw [fourModeRHS_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h20 := fourModeMatrix_block10 ω₀ J g lam φ 0 0
  have h21 := fourModeMatrix_block10 ω₀ J g lam φ 0 1
  have h22 := fourModeMatrix_block11 ω₀ J g lam φ 0 0
  have h23 := fourModeMatrix_block11 ω₀ J g lam φ 0 1
  rw [fourModeSplitEquiv_inr_zero] at h20 h21 h22 h23
  rw [fourModeSplitEquiv_inl_zero] at h20
  rw [fourModeSplitEquiv_inl_one] at h21
  rw [fourModeSplitEquiv_inr_one] at h23
  rw [h20, h21, h22, h23]
  simp only [sensorBlockMatrix_apply, bathBlockMatrix_apply, Fin.isValue, ↓reduceIte,
    zero_ne_one, zero_mul, add_zero]
  ring

@[simp]
theorem fourModeRHS_apply_three (ω₀ J g lam φ : ℝ) (X : Fin 4 → ℂ) :
    fourModeRHS ω₀ J g lam φ X 3 =
      I * (g : ℂ) * X 1 - ((lam : ℂ) - I * (ω₀ : ℂ)) * X 3 := by
  rw [fourModeRHS_def, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h30 := fourModeMatrix_block10 ω₀ J g lam φ 1 0
  have h31 := fourModeMatrix_block10 ω₀ J g lam φ 1 1
  have h32 := fourModeMatrix_block11 ω₀ J g lam φ 1 0
  have h33 := fourModeMatrix_block11 ω₀ J g lam φ 1 1
  rw [fourModeSplitEquiv_inr_one] at h30 h31 h32 h33
  rw [fourModeSplitEquiv_inl_zero] at h30
  rw [fourModeSplitEquiv_inl_one] at h31
  rw [fourModeSplitEquiv_inr_zero] at h32
  rw [h30, h31, h32, h33]
  simp only [sensorBlockMatrix_apply, bathBlockMatrix_apply, Fin.isValue, ↓reduceIte,
    one_ne_zero, zero_mul, zero_add, add_zero]
  ring

theorem fourModeRHS_apply (ω₀ J g lam φ : ℝ) (X : Fin 4 → ℂ) :
    fourModeRHS ω₀ J g lam φ X =
      ![-I * ((ω₀ + J : ℝ) : ℂ) * X 0 +
          2 * I * (g : ℂ) * ((Real.cos φ ^ 2 : ℝ) : ℂ) * X 2 -
          (g : ℂ) * ((Real.sin (2 * φ) : ℝ) : ℂ) * X 3,
        -I * ((ω₀ - J : ℝ) : ℂ) * X 1 +
          (g : ℂ) * ((Real.sin (2 * φ) : ℝ) : ℂ) * X 2 +
          2 * I * (g : ℂ) * ((Real.sin φ ^ 2 : ℝ) : ℂ) * X 3,
        I * (g : ℂ) * X 0 - ((lam : ℂ) - I * (ω₀ : ℂ)) * X 2,
        I * (g : ℂ) * X 1 - ((lam : ℂ) - I * (ω₀ : ℂ)) * X 3] := by
  ext i
  fin_cases i <;> simp

/-- Auxiliary bath pseudomode amplitude `β(t) = i g ∫₀ᵗ e^{-(λ - i ω₀)(t - τ)} s(τ) dτ`
associated with the symmetric collective amplitude `s` (`Manuscript.tex`, line 183). -/
@[expose] noncomputable def pseudomodeBeta (ω₀ g lam : ℝ) (s : ℝ → ℂ) (t : ℝ) : ℂ :=
  I * (g : ℂ) * ∫ τ in (0 : ℝ)..t,
    Complex.exp (-((lam : ℂ) - I * (ω₀ : ℂ)) * ((t - τ : ℝ) : ℂ)) * s τ

theorem pseudomodeBeta_def (ω₀ g lam : ℝ) (s : ℝ → ℂ) (t : ℝ) :
    pseudomodeBeta ω₀ g lam s t =
      I * (g : ℂ) * ∫ τ in (0 : ℝ)..t,
        Complex.exp (-((lam : ℂ) - I * (ω₀ : ℂ)) * ((t - τ : ℝ) : ℂ)) * s τ := rfl

@[simp]
theorem pseudomodeBeta_zero (ω₀ g lam : ℝ) (s : ℝ → ℂ) :
    pseudomodeBeta ω₀ g lam s 0 = 0 := by
  simp [pseudomodeBeta_def]

/-- Auxiliary bath pseudomode amplitude `α(t) = i g ∫₀ᵗ e^{-(λ - i ω₀)(t - τ)} a(τ) dτ`
associated with the antisymmetric collective amplitude `a` (`Manuscript.tex`, line 185). -/
@[expose] noncomputable def pseudomodeAlpha (ω₀ g lam : ℝ) (a : ℝ → ℂ) (t : ℝ) : ℂ :=
  pseudomodeBeta ω₀ g lam a t

theorem pseudomodeAlpha_def (ω₀ g lam : ℝ) (a : ℝ → ℂ) (t : ℝ) :
    pseudomodeAlpha ω₀ g lam a t = pseudomodeBeta ω₀ g lam a t := rfl

@[simp]
theorem pseudomodeAlpha_zero (ω₀ g lam : ℝ) (a : ℝ → ℂ) :
    pseudomodeAlpha ω₀ g lam a 0 = 0 :=
  pseudomodeBeta_zero ω₀ g lam a

private lemma pseudomodeBeta_eq_mul_integral (ω₀ g lam : ℝ) (s : ℝ → ℂ) (t : ℝ) :
    pseudomodeBeta ω₀ g lam s t =
      I * (g : ℂ) * (Complex.exp (-((lam : ℂ) - I * (ω₀ : ℂ)) * (t : ℂ)) *
        ∫ τ in (0 : ℝ)..t, Complex.exp (((lam : ℂ) - I * (ω₀ : ℂ)) * (τ : ℂ)) * s τ) := by
  rw [pseudomodeBeta_def]
  simp_rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun τ _ ↦ ?_
  calc
    I * (g : ℂ) * (Complex.exp (-((lam : ℂ) - I * (ω₀ : ℂ)) * ((t - τ : ℝ) : ℂ)) * s τ)
        = I * (g : ℂ) * ((Complex.exp (-((lam : ℂ) - I * (ω₀ : ℂ)) * (t : ℂ)) *
            Complex.exp (((lam : ℂ) - I * (ω₀ : ℂ)) * (τ : ℂ))) * s τ) := by
          rw [← Complex.exp_add]
          congr 3
          push_cast
          ring
    _ = I * (g : ℂ) * (Complex.exp (-((lam : ℂ) - I * (ω₀ : ℂ)) * (t : ℂ)) *
          (Complex.exp (((lam : ℂ) - I * (ω₀ : ℂ)) * (τ : ℂ)) * s τ)) := by ring

/-- Time derivative of the auxiliary pseudomode amplitude `β(t)` for continuous `s`:
`dβ/dt = i g s(t) - (λ - i ω₀) β(t)` (`Manuscript.tex`, line 195). -/
theorem hasDerivAt_pseudomodeBeta (ω₀ g lam : ℝ) {s : ℝ → ℂ} (hs : Continuous s) (t : ℝ) :
    HasDerivAt (pseudomodeBeta ω₀ g lam s)
      (I * (g : ℂ) * s t - ((lam : ℂ) - I * (ω₀ : ℂ)) * pseudomodeBeta ω₀ g lam s t) t := by
  let c : ℂ := (lam : ℂ) - I * (ω₀ : ℂ)
  have hf : Continuous (fun τ : ℝ ↦ Complex.exp (c * (τ : ℂ)) * s τ) := by fun_prop
  have hI :
      HasDerivAt (fun u : ℝ ↦ ∫ τ in (0 : ℝ)..u, Complex.exp (c * (τ : ℂ)) * s τ)
        (Complex.exp (c * (t : ℂ)) * s t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hf.intervalIntegrable 0 t) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have he : HasDerivAt (fun u : ℝ ↦ Complex.exp (-c * (u : ℂ)))
      (-c * Complex.exp (-c * (t : ℂ))) t :=
    hasDerivAt_cexp_neg_mul c t
  have hprod := (he.fun_mul hI).const_mul (I * (g : ℂ))
  have hfn :
      (fun u : ℝ ↦ I * (g : ℂ) * (Complex.exp (-c * (u : ℂ)) *
        ∫ τ in (0 : ℝ)..u, Complex.exp (c * (τ : ℂ)) * s τ)) =
      pseudomodeBeta ω₀ g lam s := by
    ext u
    exact (pseudomodeBeta_eq_mul_integral ω₀ g lam s u).symm
  rw [hfn] at hprod
  convert hprod using 1
  rw [pseudomodeBeta_eq_mul_integral]
  have hexp1 : Complex.exp (-c * (t : ℂ)) * Complex.exp (c * (t : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    have : -c * (t : ℂ) + c * (t : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  calc
    I * (g : ℂ) * s t - c * (I * (g : ℂ) * (Complex.exp (-c * (t : ℂ)) *
        ∫ τ in (0 : ℝ)..t, Complex.exp (c * (τ : ℂ)) * s τ))
      = I * (g : ℂ) * ((Complex.exp (-c * (t : ℂ)) * Complex.exp (c * (t : ℂ))) * s t -
          c * Complex.exp (-c * (t : ℂ)) *
            ∫ τ in (0 : ℝ)..t, Complex.exp (c * (τ : ℂ)) * s τ) := by
          rw [hexp1]; ring
    _ = I * (g : ℂ) * (-c * Complex.exp (-c * (t : ℂ)) *
          (∫ τ in (0 : ℝ)..t, Complex.exp (c * (τ : ℂ)) * s τ) +
          Complex.exp (-c * (t : ℂ)) * (Complex.exp (c * (t : ℂ)) * s t)) := by ring

private lemma unique_linear_damped_ode {c : ℂ} {f y₁ y₂ : ℝ → ℂ}
    (hy₁ : ∀ t : ℝ, HasDerivAt y₁ (f t - c * y₁ t) t)
    (hy₂ : ∀ t : ℝ, HasDerivAt y₂ (f t - c * y₂ t) t)
    (h0 : y₁ 0 = y₂ 0) : y₁ = y₂ := by
  let w : ℝ → ℂ := fun t ↦ Complex.exp (c * (t : ℂ)) * (y₁ t - y₂ t)
  have hw : ∀ t : ℝ, HasDerivAt w 0 t := by
    intro t
    have he : HasDerivAt (fun u : ℝ ↦ Complex.exp (c * (u : ℂ)))
        (c * Complex.exp (c * (t : ℂ))) t := by
      simpa using hasDerivAt_cexp_neg_mul (-c) t
    convert he.fun_mul ((hy₁ t).fun_sub (hy₂ t)) using 1
    ring
  have hconst : ∀ t : ℝ, w t = w 0 :=
    fun t ↦ is_const_of_deriv_eq_zero
      (fun u ↦ (hw u).differentiableAt) (fun u ↦ (hw u).deriv) t 0
  ext t
  have ht := hconst t
  simp only [w, Complex.ofReal_zero, mul_zero, Complex.exp_zero, h0, sub_self,
    mul_eq_zero, Complex.exp_ne_zero, false_or, sub_eq_zero] at ht
  exact ht

/-- Exact equivalence between the time-local four-mode linear ODE system `Ẋ = M(φ) X` with
zero initial pseudomode amplitudes `β(0) = α(0) = 0` and the non-Markovian Volterra
integro-differential equations for `(s, a)` with exponential memory kernel
`K(t - τ) = g^2 e^{-(λ - i ω₀)(t - τ)}` (`Manuscript.tex`, Eqs. `eq:cont_odes` and
`eq:cont_odes_ap`). -/
theorem fourModeODE_iff_integroDifferential (ω₀ J g lam φ : ℝ) {s a β α : ℝ → ℂ}
    (hs : Continuous s) (ha : Continuous a) :
    ((∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ ![s u, a u, β u, α u])
        (fourModeRHS ω₀ J g lam φ ![s t, a t, β t, α t]) t) ∧
      β 0 = 0 ∧ α 0 = 0) ↔
    (β = pseudomodeBeta ω₀ g lam s ∧
      α = pseudomodeAlpha ω₀ g lam a ∧
      (∀ t : ℝ, HasDerivAt s
        (-I * ((ω₀ + J : ℝ) : ℂ) * s t -
          2 * ((g ^ 2 : ℝ) : ℂ) * ((Real.cos φ ^ 2 : ℝ) : ℂ) *
            (∫ τ in (0 : ℝ)..t,
              Complex.exp (-((lam : ℂ) - I * (ω₀ : ℂ)) * ((t - τ : ℝ) : ℂ)) * s τ) -
          I * ((g ^ 2 : ℝ) : ℂ) * ((Real.sin (2 * φ) : ℝ) : ℂ) *
            (∫ τ in (0 : ℝ)..t,
              Complex.exp (-((lam : ℂ) - I * (ω₀ : ℂ)) * ((t - τ : ℝ) : ℂ)) * a τ)) t) ∧
      (∀ t : ℝ, HasDerivAt a
        (-I * ((ω₀ - J : ℝ) : ℂ) * a t +
          I * ((g ^ 2 : ℝ) : ℂ) * ((Real.sin (2 * φ) : ℝ) : ℂ) *
            (∫ τ in (0 : ℝ)..t,
              Complex.exp (-((lam : ℂ) - I * (ω₀ : ℂ)) * ((t - τ : ℝ) : ℂ)) * s τ) -
          2 * ((g ^ 2 : ℝ) : ℂ) * ((Real.sin φ ^ 2 : ℝ) : ℂ) *
            (∫ τ in (0 : ℝ)..t,
              Complex.exp (-((lam : ℂ) - I * (ω₀ : ℂ)) * ((t - τ : ℝ) : ℂ)) * a τ)) t)) := by
  constructor
  · rintro ⟨hode, hβ0, hα0⟩
    have hcomp : ∀ t : ℝ,
        HasDerivAt s (fourModeRHS ω₀ J g lam φ ![s t, a t, β t, α t] 0) t ∧
        HasDerivAt a (fourModeRHS ω₀ J g lam φ ![s t, a t, β t, α t] 1) t ∧
        HasDerivAt β (fourModeRHS ω₀ J g lam φ ![s t, a t, β t, α t] 2) t ∧
        HasDerivAt α (fourModeRHS ω₀ J g lam φ ![s t, a t, β t, α t] 3) t := by
      intro t
      have ht := hasDerivAt_pi.mp (hode t)
      exact ⟨ht 0, ht 1, ht 2, ht 3⟩
    have hβeq : β = pseudomodeBeta ω₀ g lam s :=
      unique_linear_damped_ode
        (fun t ↦ by simpa [fourModeRHS_apply_two] using (hcomp t).2.2.1)
        (hasDerivAt_pseudomodeBeta ω₀ g lam hs)
        (by simp [hβ0])
    have hαeq : α = pseudomodeAlpha ω₀ g lam a :=
      unique_linear_damped_ode
        (fun t ↦ by simpa [fourModeRHS_apply_three] using (hcomp t).2.2.2)
        (hasDerivAt_pseudomodeBeta ω₀ g lam ha)
        (by simp [hα0])
    have hv0 : ∀ t : ℝ, ![s t, a t, β t, α t] 0 = s t := fun _ ↦ rfl
    have hv1 : ∀ t : ℝ, ![s t, a t, β t, α t] 1 = a t := fun _ ↦ rfl
    have hv2 : ∀ t : ℝ, ![s t, a t, β t, α t] 2 = β t := fun _ ↦ rfl
    have hv3 : ∀ t : ℝ, ![s t, a t, β t, α t] 3 = α t := fun _ ↦ rfl
    refine ⟨hβeq, hαeq, fun t ↦ ?_, fun t ↦ ?_⟩
    · convert (hcomp t).1 using 1
      rw [fourModeRHS_apply_zero, hv0 t, hv2 t, hv3 t, hβeq, hαeq]
      rw [pseudomodeBeta_def, pseudomodeAlpha_def, pseudomodeBeta_def, Complex.ofReal_pow g 2]
      linear_combination
        (-2 * (g : ℂ) ^ 2 * ((Real.cos φ ^ 2 : ℝ) : ℂ) *
          (∫ τ in (0 : ℝ)..t,
            Complex.exp (-((lam : ℂ) - I * (ω₀ : ℂ)) * ((t - τ : ℝ) : ℂ)) * s τ)) * I_sq
    · convert (hcomp t).2.1 using 1
      rw [fourModeRHS_apply_one, hv1 t, hv2 t, hv3 t, hβeq, hαeq]
      rw [pseudomodeBeta_def, pseudomodeAlpha_def, pseudomodeBeta_def, Complex.ofReal_pow g 2]
      linear_combination
        (-2 * (g : ℂ) ^ 2 * ((Real.sin φ ^ 2 : ℝ) : ℂ) *
          (∫ τ in (0 : ℝ)..t,
            Complex.exp (-((lam : ℂ) - I * (ω₀ : ℂ)) * ((t - τ : ℝ) : ℂ)) * a τ)) * I_sq
  · rintro ⟨rfl, rfl, hs', ha'⟩
    refine ⟨fun t ↦ hasDerivAt_pi.mpr fun i ↦ ?_, by simp, by simp⟩
    have hv0 : ![s t, a t, pseudomodeBeta ω₀ g lam s t, pseudomodeAlpha ω₀ g lam a t] 0 = s t :=
      rfl
    have hv1 : ![s t, a t, pseudomodeBeta ω₀ g lam s t, pseudomodeAlpha ω₀ g lam a t] 1 = a t :=
      rfl
    have hv2 : ![s t, a t, pseudomodeBeta ω₀ g lam s t, pseudomodeAlpha ω₀ g lam a t] 2 =
        pseudomodeBeta ω₀ g lam s t := rfl
    have hv3 : ![s t, a t, pseudomodeBeta ω₀ g lam s t, pseudomodeAlpha ω₀ g lam a t] 3 =
        pseudomodeAlpha ω₀ g lam a t := rfl
    fin_cases i <;> dsimp
    · convert hs' t using 1
      rw [fourModeRHS_apply_zero, hv0, hv2, hv3]
      rw [pseudomodeBeta_def, pseudomodeAlpha_def, pseudomodeBeta_def, Complex.ofReal_pow g 2]
      linear_combination
        (2 * (g : ℂ) ^ 2 * ((Real.cos φ ^ 2 : ℝ) : ℂ) *
          (∫ τ in (0 : ℝ)..t,
            Complex.exp (-((lam : ℂ) - I * (ω₀ : ℂ)) * ((t - τ : ℝ) : ℂ)) * s τ)) * I_sq
    · convert ha' t using 1
      rw [fourModeRHS_apply_one, hv1, hv2, hv3]
      rw [pseudomodeBeta_def, pseudomodeAlpha_def, pseudomodeBeta_def, Complex.ofReal_pow g 2]
      linear_combination
        (2 * (g : ℂ) ^ 2 * ((Real.sin φ ^ 2 : ℝ) : ℂ) *
          (∫ τ in (0 : ℝ)..t,
            Complex.exp (-((lam : ℂ) - I * (ω₀ : ℂ)) * ((t - τ : ℝ) : ℂ)) * a τ)) * I_sq
    · simpa [fourModeRHS_apply_two] using hasDerivAt_pseudomodeBeta ω₀ g lam hs t
    · simpa [fourModeRHS_apply_three, pseudomodeAlpha_def] using
        hasDerivAt_pseudomodeBeta ω₀ g lam ha t

/-! ### 3. Eigenvalue stability (`Re Λ ≤ 0`) and geometric periodicity -/

/-- Dissipative spectral stability of the four-mode evolution matrix: for `λ > 0`, every
eigenvalue `Λ` of `M(φ)` satisfies `Re Λ ≤ 0` (`Manuscript.tex`, line 618). -/
theorem fourModeMatrix_eigenvalue_re_nonpos (ω₀ J g : ℝ) {lam : ℝ} (hlam : 0 < lam)
    (φ : ℝ) {v : Fin 4 → ℂ} (hv : v ≠ 0) {Λ : ℂ}
    (heig : (fourModeMatrix ω₀ J g lam φ).mulVec v = Λ • v) :
    Λ.re ≤ 0 := by
  have h0 : fourModeRHS ω₀ J g lam φ v 0 = Λ * v 0 := congrFun heig 0
  have h1 : fourModeRHS ω₀ J g lam φ v 1 = Λ * v 1 := congrFun heig 1
  have h2 : fourModeRHS ω₀ J g lam φ v 2 = Λ * v 2 := congrFun heig 2
  have h3 : fourModeRHS ω₀ J g lam φ v 3 = Λ * v 3 := congrFun heig 3
  rw [fourModeRHS_apply_zero] at h0
  rw [fourModeRHS_apply_one] at h1
  rw [fourModeRHS_apply_two] at h2
  rw [fourModeRHS_apply_three] at h3
  let μ : ℂ := Λ + (lam : ℂ) - I * (ω₀ : ℂ)
  by_cases hμ : μ = 0
  · have hre : μ.re = 0 := by rw [hμ]; simp
    simp only [μ, add_re, sub_re, ofReal_re, mul_re, I_re, zero_mul, I_im, one_mul, ofReal_im,
      sub_self, sub_zero] at hre
    linarith
  · have hv2 : v 2 = I * (g : ℂ) * v 0 / μ := by
      rw [eq_div_iff hμ]
      linear_combination -h2
    have hv3 : v 3 = I * (g : ℂ) * v 1 / μ := by
      rw [eq_div_iff hμ]
      linear_combination -h3
    have huv : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
      by_contra hzero
      push Not at hzero
      apply hv
      ext i
      fin_cases i <;> simp [hzero.1, hzero.2, hv2, hv3]
    let N : ℝ := ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2
    have hN : 0 < N := by
      rcases huv with h0' | h1'
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h0')) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr h1'))
    let w : ℂ := ((Real.sqrt 2 * Real.cos φ : ℝ) : ℂ) * v 0 +
      I * ((Real.sqrt 2 * Real.sin φ : ℝ) : ℂ) * v 1
    let W : ℝ := ‖w‖ ^ 2
    have hv0sq : star (v 0) * v 0 = ((‖v 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    have hv1sq : star (v 1) * v 1 = ((‖v 1‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    have hwsq : (W : ℂ) = star w * w := by
      simp only [W]
      rw [Complex.star_def, Complex.conj_mul']; push_cast; rfl
    have hquad :
        Λ * (N : ℂ) =
          -I * ((ω₀ + J : ℝ) : ℂ) * ((‖v 0‖ ^ 2 : ℝ) : ℂ) -
          I * ((ω₀ - J : ℝ) : ℂ) * ((‖v 1‖ ^ 2 : ℝ) : ℂ) -
          ((g ^ 2 * W : ℝ) : ℂ) / μ := by
      have hcomb : star (v 0) * (Λ * v 0) + star (v 1) * (Λ * v 1) =
          star (v 0) * (-I * ((ω₀ + J : ℝ) : ℂ) * v 0 +
            2 * I * (g : ℂ) * ((Real.cos φ ^ 2 : ℝ) : ℂ) * v 2 -
            (g : ℂ) * ((Real.sin (2 * φ) : ℝ) : ℂ) * v 3) +
          star (v 1) * (-I * ((ω₀ - J : ℝ) : ℂ) * v 1 +
            (g : ℂ) * ((Real.sin (2 * φ) : ℝ) : ℂ) * v 2 +
            2 * I * (g : ℂ) * ((Real.sin φ ^ 2 : ℝ) : ℂ) * v 3) := by
        rw [← h0, ← h1]
      have hlhs : star (v 0) * (Λ * v 0) + star (v 1) * (Λ * v 1) = Λ * (N : ℂ) := by
        simp only [N]
        calc
          star (v 0) * (Λ * v 0) + star (v 1) * (Λ * v 1)
            = Λ * (star (v 0) * v 0 + star (v 1) * v 1) := by ring
          _ = Λ * (((‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 : ℝ) : ℂ)) := by rw [hv0sq, hv1sq]; push_cast; rfl
      rw [hlhs, hv2, hv3] at hcomb
      have hsin2 : ((Real.sin (2 * φ) : ℝ) : ℂ) =
          2 * ((Real.sin φ : ℝ) : ℂ) * ((Real.cos φ : ℝ) : ℂ) := by
        rw [Real.sin_two_mul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
      have hwexpand : ((W : ℝ) : ℂ) =
          2 * ((Real.cos φ : ℝ) : ℂ) ^ 2 * (star (v 0) * v 0) +
          I * ((Real.sin (2 * φ) : ℝ) : ℂ) * (star (v 0) * v 1) -
          I * ((Real.sin (2 * φ) : ℝ) : ℂ) * (star (v 1) * v 0) +
          2 * ((Real.sin φ : ℝ) : ℂ) ^ 2 * (star (v 1) * v 1) := by
        rw [hwsq]
        simp only [w, star_add, star_mul, Complex.star_def, conj_ofReal, conj_I,
          Complex.ofReal_mul]
        have hs2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
        rw [hsin2]
        calc
          ((starRingEnd ℂ) (v 0) * (((Real.cos φ : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ)) +
              (starRingEnd ℂ) (v 1) * (((Real.sin φ : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) * -I)) *
            (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.cos φ : ℝ) : ℂ) * v 0 +
              I * (((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin φ : ℝ) : ℂ)) * v 1)
            = ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 *
                (((Real.cos φ : ℝ) : ℂ) ^ 2 * ((starRingEnd ℂ) (v 0) * v 0) +
                 I * ((Real.sin φ : ℝ) : ℂ) * ((Real.cos φ : ℝ) : ℂ) *
                   ((starRingEnd ℂ) (v 0) * v 1) -
                 I * ((Real.sin φ : ℝ) : ℂ) * ((Real.cos φ : ℝ) : ℂ) *
                   ((starRingEnd ℂ) (v 1) * v 0) +
                 ((Real.sin φ : ℝ) : ℂ) ^ 2 * ((starRingEnd ℂ) (v 1) * v 1)) := by
              linear_combination
                (-((Real.sqrt 2 : ℝ) : ℂ) ^ 2 * ((Real.sin φ : ℝ) : ℂ) ^ 2 *
                  ((starRingEnd ℂ) (v 1) * v 1)) * I_sq
          _ = _ := by rw [hs2]; ring
      rw [hcomb]
      have hterm :
          star (v 0) * (2 * I * (g : ℂ) * ((Real.cos φ ^ 2 : ℝ) : ℂ) * (I * (g : ℂ) * v 0 / μ) -
            (g : ℂ) * ((Real.sin (2 * φ) : ℝ) : ℂ) * (I * (g : ℂ) * v 1 / μ)) +
          star (v 1) * ((g : ℂ) * ((Real.sin (2 * φ) : ℝ) : ℂ) * (I * (g : ℂ) * v 0 / μ) +
            2 * I * (g : ℂ) * ((Real.sin φ ^ 2 : ℝ) : ℂ) * (I * (g : ℂ) * v 1 / μ)) =
          -((g ^ 2 * W : ℝ) : ℂ) / μ := by
        rw [Complex.ofReal_mul, Complex.ofReal_pow, hwexpand, Complex.ofReal_pow,
          Complex.ofReal_pow]
        field_simp [hμ]
        linear_combination
          (2 * (g : ℂ) ^ 2 * ((Real.cos φ : ℝ) : ℂ) ^ 2 * (star (v 0) * v 0) +
            2 * (g : ℂ) ^ 2 * ((Real.sin φ : ℝ) : ℂ) ^ 2 * (star (v 1) * v 1)) * I_sq
      calc
        star (v 0) * (-I * ((ω₀ + J : ℝ) : ℂ) * v 0 +
            2 * I * (g : ℂ) * ((Real.cos φ ^ 2 : ℝ) : ℂ) * (I * (g : ℂ) * v 0 / μ) -
            (g : ℂ) * ((Real.sin (2 * φ) : ℝ) : ℂ) * (I * (g : ℂ) * v 1 / μ)) +
          star (v 1) * (-I * ((ω₀ - J : ℝ) : ℂ) * v 1 +
            (g : ℂ) * ((Real.sin (2 * φ) : ℝ) : ℂ) * (I * (g : ℂ) * v 0 / μ) +
            2 * I * (g : ℂ) * ((Real.sin φ ^ 2 : ℝ) : ℂ) * (I * (g : ℂ) * v 1 / μ))
          = -I * ((ω₀ + J : ℝ) : ℂ) * (star (v 0) * v 0) -
              I * ((ω₀ - J : ℝ) : ℂ) * (star (v 1) * v 1) +
              (star (v 0) * (2 * I * (g : ℂ) * ((Real.cos φ ^ 2 : ℝ) : ℂ) *
                (I * (g : ℂ) * v 0 / μ) -
                (g : ℂ) * ((Real.sin (2 * φ) : ℝ) : ℂ) * (I * (g : ℂ) * v 1 / μ)) +
               star (v 1) * ((g : ℂ) * ((Real.sin (2 * φ) : ℝ) : ℂ) *
                (I * (g : ℂ) * v 0 / μ) +
                2 * I * (g : ℂ) * ((Real.sin φ ^ 2 : ℝ) : ℂ) * (I * (g : ℂ) * v 1 / μ))) := by
              ring
        _ = _ := by rw [hv0sq, hv1sq, hterm]; ring
    have hre := congrArg Complex.re hquad
    simp only [mul_re, ofReal_re, ofReal_im, mul_zero, sub_zero, sub_re, neg_re, I_re, zero_mul,
      I_im, div_re, zero_div] at hre
    have hμre : μ.re = Λ.re + lam := by
      simp [μ]
    rw [hμre] at hre
    have hdenom_pos : 0 < normSq μ := normSq_pos.mpr hμ
    have hW_nonneg : 0 ≤ W := sq_nonneg _
    have hcoeff_pos : 0 < N + g ^ 2 * W / normSq μ := by positivity
    have hrhs_nonpos : -(g ^ 2 * W * lam / normSq μ) ≤ 0 := by
      have : 0 ≤ g ^ 2 * W * lam / normSq μ := by positivity
      linarith
    have hlin : Λ.re * (N + g ^ 2 * W / normSq μ) = -(g ^ 2 * W * lam / normSq μ) := by
      calc
        Λ.re * (N + g ^ 2 * W / normSq μ)
          = Λ.re * N + g ^ 2 * W * (Λ.re + lam) / normSq μ - g ^ 2 * W * lam / normSq μ := by
              ring
        _ = -(g ^ 2 * W * lam / normSq μ) := by linarith
    nlinarith

/-- Half-wavelength translation invariance `M(φ + π) = M(φ)` (`Manuscript.tex`, line 206). -/
theorem fourModeMatrix_add_pi (ω₀ J g lam φ : ℝ) :
    fourModeMatrix ω₀ J g lam (φ + Real.pi) = fourModeMatrix ω₀ J g lam φ := by
  have hsin2 : Real.sin (2 * (φ + Real.pi)) = Real.sin (2 * φ) := by
    have : 2 * (φ + Real.pi) = 2 * φ + 2 * Real.pi := by ring
    rw [this, Real.sin_add_two_pi]
  ext i j
  simp only [fourModeMatrix_def, Matrix.submatrix_apply, fourModeSplitEquiv_def]
  rcases h1 : (finSumFinEquiv (m := 2) (n := 2)).symm i with i₁ | i₂ <;>
    rcases h2 : (finSumFinEquiv (m := 2) (n := 2)).symm j with j₁ | j₂ <;>
    simp [Real.cos_add_pi, Real.sin_add_pi, hsin2]

/-- Spatial periodicity of the continuum four-mode matrix over one optical wavelength `λ₀`
when `k₀ λ₀ = 2π` (`Manuscript.tex`, lines 125 and 206). -/
theorem fourModeMatrix_periodic_wavelength {k₀ lam₀ : ℝ} (hk : k₀ * lam₀ = 2 * Real.pi)
    (ω₀ J g lam d : ℝ) :
    fourModeMatrix ω₀ J g lam (k₀ * (d + lam₀)) = fourModeMatrix ω₀ J g lam (k₀ * d) := by
  have harg : k₀ * (d + lam₀) = (k₀ * d + Real.pi) + Real.pi := by
    linear_combination hk
  rw [harg, fourModeMatrix_add_pi, fourModeMatrix_add_pi]

/-! ### 4. Matrix-exponential evolution, diagonalizability, and slowest-decay repairs -/

/-- Exact matrix-exponential solution `X(t) = exp(t M(φ)) X₀` of the four-mode linear ODE
`Ẋ = M(φ) X` (`Manuscript.tex`, lines 212 and 231), valid unconditionally for all real
parameters and all `t : ℝ`. -/
theorem hasDerivAt_exp_mulVec_fourModeMatrix (ω₀ J g lam φ : ℝ) (X₀ : Fin 4 → ℂ) :
    let X : ℝ → Fin 4 → ℂ :=
      fun t ↦ (NormedSpace.exp ((t : ℂ) • fourModeMatrix ω₀ J g lam φ)).mulVec X₀
    X 0 = X₀ ∧ ∀ t : ℝ, HasDerivAt X (fourModeRHS ω₀ J g lam φ (X t)) t := by
  intro X
  set M : Matrix (Fin 4) (Fin 4) ℂ := fourModeMatrix ω₀ J g lam φ
  refine ⟨?_, fun t ↦ ?_⟩
  · simp [X]
  · have hexp_deriv :
        HasDerivAt (fun u : ℝ ↦ (NormedSpace.exp (u • M)).mulVec X₀)
          ((M * NormedSpace.exp (t • M)).mulVec X₀) t := by
      open scoped Matrix.Norms.Operator in
      have hM : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • M))
          (M * NormedSpace.exp (t • M)) t :=
        hasDerivAt_exp_smul_const' (𝕂 := ℝ) M t
      let L : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℝ] (Fin 4 → ℂ) :=
        { toFun := fun A ↦ A.mulVec X₀
          map_add' := fun A B ↦ Matrix.add_mulVec A B X₀
          map_smul' := fun r A ↦ by
            ext i
            simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc] }
      let Lc : Matrix (Fin 4) (Fin 4) ℂ →L[ℝ] (Fin 4 → ℂ) :=
        { toLinearMap := L
          cont := L.continuous_of_finiteDimensional }
      exact Lc.hasFDerivAt.comp_hasDerivAt t hM
    rw [fourModeRHS_def, Matrix.mulVec_mulVec]
    exact hexp_deriv

/-- Similarity-diagonalized matrix exponential: if `M(φ) = P diag(μ) P⁻¹` with invertible `P`
(`Manuscript.tex`, line 226), then `exp(t M(φ)) = P diag(e^{t μ_i}) P⁻¹` (line 231). -/
theorem exp_conj_fourModeMatrix_of_diag (ω₀ J g lam φ : ℝ)
    {P : Matrix (Fin 4) (Fin 4) ℂ} (hP : IsUnit P) {μ : Fin 4 → ℂ}
    (hdiag : fourModeMatrix ω₀ J g lam φ = P * Matrix.diagonal μ * P⁻¹) (t : ℝ) :
    NormedSpace.exp ((t : ℂ) • fourModeMatrix ω₀ J g lam φ) =
      P * Matrix.diagonal (fun i ↦ Complex.exp ((t : ℂ) * μ i)) * P⁻¹ := by
  have hsmul : (t : ℂ) • (P * Matrix.diagonal μ * P⁻¹) =
      P * Matrix.diagonal (fun i ↦ (t : ℂ) * μ i) * P⁻¹ := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.diagonal_apply,
      mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hdiag, hsmul, Matrix.exp_conj P _ hP, Matrix.exp_diagonal, Pi.exp_def]
  congr 2
  ext i
  rw [← Complex.exp_eq_exp_ℂ]

/-- Case-1 counterexample to the overbroad claim at `Manuscript.tex` line 224 that `M(d)` is
diagonalizable for all real `(g, λ, J)`: at the exceptional point `ω₀ = 1`, `J = -2`,
`g = 1 / √2`, `λ = 2`, `φ = 0`, the `(0, 2)` block has a non-trivial Jordan block at
eigenvalue `-1 + i`, so `fourModeMatrix` is not diagonalizable over `ℂ`. -/
theorem fourModeMatrix_not_diagonalizable_at_exceptionalPoint :
    ¬ ∃ (P : Matrix (Fin 4) (Fin 4) ℂ) (D : Fin 4 → ℂ),
      IsUnit P ∧ fourModeMatrix 1 (-2) (1 / Real.sqrt 2) 2 0 = P * Matrix.diagonal D * P⁻¹ := by
  rintro ⟨P, D, hP, hdiag⟩
  set M : Matrix (Fin 4) (Fin 4) ℂ := fourModeMatrix 1 (-2) (1 / Real.sqrt 2) 2 0
  let μ₀ : ℂ := -1 + I
  let N : Matrix (Fin 4) (Fin 4) ℂ := M - μ₀ • (1 : Matrix (Fin 4) (Fin 4) ℂ)
  let w : Fin 4 → ℂ := ![1, 0, 0, 0]
  have hs2_ne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  have hs2_sq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hw0 : w 0 = 1 := rfl
  have hw1 : w 1 = 0 := rfl
  have hw2 : w 2 = 0 := rfl
  have hw3 : w 3 = 0 := rfl
  have hNw_val : N.mulVec w = ![1, 0, I / ((Real.sqrt 2 : ℝ) : ℂ), 0] := by
    ext i
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    fin_cases i
    · change fourModeRHS 1 (-2) (1 / Real.sqrt 2) 2 0 w 0 - μ₀ * w 0 = 1
      rw [fourModeRHS_apply_zero, hw0, hw2, hw3]
      dsimp only [μ₀]
      push_cast
      ring
    · change fourModeRHS 1 (-2) (1 / Real.sqrt 2) 2 0 w 1 - μ₀ * w 1 = 0
      rw [fourModeRHS_apply_one, hw1, hw2, hw3]
      simp
    · change fourModeRHS 1 (-2) (1 / Real.sqrt 2) 2 0 w 2 - μ₀ * w 2 =
        I / ((Real.sqrt 2 : ℝ) : ℂ)
      rw [fourModeRHS_apply_two, hw0, hw2]
      dsimp only [μ₀]
      push_cast
      ring
    · change fourModeRHS 1 (-2) (1 / Real.sqrt 2) 2 0 w 3 - μ₀ * w 3 = 0
      rw [fourModeRHS_apply_three, hw1, hw3]
      simp
  have hNw_ne : N.mulVec w ≠ 0 := by
    intro h
    have h0 := congrFun h 0
    rw [hNw_val] at h0
    simp at h0
  have hN2w : N.mulVec (N.mulVec w) = 0 := by
    rw [hNw_val]
    let v₁ : Fin 4 → ℂ := ![1, 0, I / ((Real.sqrt 2 : ℝ) : ℂ), 0]
    have hv0 : v₁ 0 = 1 := rfl
    have hv1 : v₁ 1 = 0 := rfl
    have hv2 : v₁ 2 = I / ((Real.sqrt 2 : ℝ) : ℂ) := rfl
    have hv3 : v₁ 3 = 0 := rfl
    change N.mulVec v₁ = 0
    ext i
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    fin_cases i
    · change fourModeRHS 1 (-2) (1 / Real.sqrt 2) 2 0 v₁ 0 - μ₀ * v₁ 0 = 0
      rw [fourModeRHS_apply_zero, hv0, hv2, hv3]
      dsimp only [μ₀]
      simp only [Real.cos_zero, Real.sin_zero, mul_zero]
      push_cast
      field_simp [hs2_ne]
      rw [hs2_sq]
      linear_combination (2 : ℂ) * I_sq
    · change fourModeRHS 1 (-2) (1 / Real.sqrt 2) 2 0 v₁ 1 - μ₀ * v₁ 1 = 0
      rw [fourModeRHS_apply_one, hv1, hv2, hv3]
      simp
    · change fourModeRHS 1 (-2) (1 / Real.sqrt 2) 2 0 v₁ 2 - μ₀ * v₁ 2 = 0
      rw [fourModeRHS_apply_two, hv0, hv2]
      dsimp only [μ₀]
      push_cast
      ring
    · change fourModeRHS 1 (-2) (1 / Real.sqrt 2) 2 0 v₁ 3 - μ₀ * v₁ 3 = 0
      rw [fourModeRHS_apply_three, hv1, hv3]
      simp
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP
  have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP_det
  have hPinvP : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hP_det
  have hN_diag : N = P * Matrix.diagonal (fun i ↦ D i - μ₀) * P⁻¹ := by
    have h1 : μ₀ • (1 : Matrix (Fin 4) (Fin 4) ℂ) =
        P * Matrix.diagonal (fun _ ↦ μ₀) * P⁻¹ := by
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hPPinv]
    calc
      N = M - μ₀ • (1 : Matrix (Fin 4) (Fin 4) ℂ) := rfl
      _ = P * Matrix.diagonal D * P⁻¹ - P * Matrix.diagonal (fun _ ↦ μ₀) * P⁻¹ := by
          rw [hdiag, h1]
      _ = P * (Matrix.diagonal D - Matrix.diagonal (fun _ ↦ μ₀)) * P⁻¹ := by
          rw [Matrix.mul_sub, Matrix.sub_mul]
      _ = P * Matrix.diagonal (fun i ↦ D i - μ₀) * P⁻¹ := by
          congr 2
          ext i j
          by_cases hij : i = j <;> simp [hij]
  set y : Fin 4 → ℂ := P⁻¹.mulVec w
  have hN_mul : N.mulVec w = P.mulVec ((Matrix.diagonal (fun i ↦ D i - μ₀)).mulVec y) := by
    rw [hN_diag, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  have hN2_mul : N.mulVec (N.mulVec w) =
      P.mulVec ((Matrix.diagonal (fun i ↦ (D i - μ₀) ^ 2)).mulVec y) := by
    let D₁ : Matrix (Fin 4) (Fin 4) ℂ := Matrix.diagonal (fun i ↦ D i - μ₀)
    have hD2 : D₁ * D₁ = Matrix.diagonal (fun i ↦ (D i - μ₀) ^ 2) := by
      ext i j
      by_cases hij : i = j <;> simp [D₁, hij, pow_two]
    calc
      N.mulVec (N.mulVec w) = (N * N).mulVec w := by rw [← Matrix.mulVec_mulVec]
      _ = ((P * D₁ * P⁻¹) * (P * D₁ * P⁻¹)).mulVec w := by rw [hN_diag]
      _ = (P * D₁ * (P⁻¹ * P) * D₁ * P⁻¹).mulVec w := by simp only [Matrix.mul_assoc]
      _ = (P * (D₁ * D₁) * P⁻¹).mulVec w := by simp only [hPinvP, Matrix.mul_one, Matrix.mul_assoc]
      _ = (P * ((D₁ * D₁) * P⁻¹)).mulVec w := by rw [Matrix.mul_assoc]
      _ = P.mulVec ((D₁ * D₁).mulVec (P⁻¹.mulVec w)) := by simp only [← Matrix.mulVec_mulVec]
      _ = P.mulVec ((Matrix.diagonal (fun i ↦ (D i - μ₀) ^ 2)).mulVec y) := by rw [hD2]
  have hdiag2_y : (Matrix.diagonal (fun i ↦ (D i - μ₀) ^ 2)).mulVec y = 0 := by
    have h1 : P⁻¹.mulVec (N.mulVec (N.mulVec w)) =
        P⁻¹.mulVec (P.mulVec ((Matrix.diagonal (fun i ↦ (D i - μ₀) ^ 2)).mulVec y)) := by
      rw [hN2_mul]
    rw [hN2w, Matrix.mulVec_zero, Matrix.mulVec_mulVec, hPinvP, Matrix.one_mulVec] at h1
    exact h1.symm
  have hdiag1_y : (Matrix.diagonal (fun i ↦ D i - μ₀)).mulVec y = 0 := by
    ext i
    have hi := congrFun hdiag2_y i
    simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at hi ⊢
    rcases mul_eq_zero.mp hi with hsq | hy
    · rw [sq_eq_zero_iff.mp hsq, zero_mul]
    · rw [hy, mul_zero]
  apply hNw_ne
  rw [hN_mul, hdiag1_y, Matrix.mulVec_zero]

/-- Sharp repair for `Manuscript.tex` line 224: whenever `fourModeMatrix` admits four
distinct eigenvalues `μ₀, μ₁, μ₂, μ₃` with nonzero eigenvectors `v₀, v₁, v₂, v₃`, it is
diagonalizable via `M = P diag(μ) P⁻¹` with `P` invertible. -/
theorem fourModeMatrix_diagonalizable_of_distinct_eigenvalues (ω₀ J g lam φ : ℝ)
    {μ : Fin 4 → ℂ} (hμ : Function.Injective μ) {v : Fin 4 → (Fin 4 → ℂ)}
    (hv : ∀ i : Fin 4, v i ≠ 0 ∧ (fourModeMatrix ω₀ J g lam φ).mulVec (v i) = μ i • v i) :
    ∃ P : Matrix (Fin 4) (Fin 4) ℂ,
      IsUnit P ∧ fourModeMatrix ω₀ J g lam φ = P * Matrix.diagonal μ * P⁻¹ := by
  set M : Matrix (Fin 4) (Fin 4) ℂ := fourModeMatrix ω₀ J g lam φ
  have hli : LinearIndependent ℂ v := by
    refine Module.End.eigenvectors_linearIndependent' (Matrix.toLin' M) μ hμ v fun i ↦ ?_
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff, Matrix.toLin'_apply]
    exact ⟨(hv i).2, (hv i).1⟩
  let P : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j ↦ v j i
  have hP_mulVec : ∀ x : Fin 4 → ℂ, P.mulVec x = ∑ j : Fin 4, x j • v j := by
    intro x
    ext i
    simp [P, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
  have hP_inj : Function.Injective (Matrix.toLin' P) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    rw [Matrix.toLin'_apply, hP_mulVec] at hx
    exact funext (Fintype.linearIndependent_iff.mp hli x hx)
  have hP_bij : Function.Bijective (Matrix.toLin' P) :=
    ⟨hP_inj, LinearMap.injective_iff_surjective.mp hP_inj⟩
  let e : (Fin 4 → ℂ) ≃ₗ[ℂ] (Fin 4 → ℂ) := LinearEquiv.ofBijective (Matrix.toLin' P) hP_bij
  let Q : Matrix (Fin 4) (Fin 4) ℂ := LinearMap.toMatrix' e.symm.toLinearMap
  have hQP : Q * P = 1 := by
    calc
      Q * P = LinearMap.toMatrix' e.symm.toLinearMap * LinearMap.toMatrix' (Matrix.toLin' P) := by
          rw [LinearMap.toMatrix'_toLin']
      _ = LinearMap.toMatrix' (e.symm.toLinearMap.comp (Matrix.toLin' P)) := by
          rw [← LinearMap.toMatrix'_comp]
      _ = LinearMap.toMatrix' (LinearMap.id : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)) := by
          congr 1
          refine LinearMap.ext fun x ↦ ?_
          change e.symm (e x) = x
          simp
      _ = 1 := LinearMap.toMatrix'_id
  have hPQ : P * Q = 1 := by
    calc
      P * Q = LinearMap.toMatrix' (Matrix.toLin' P) * LinearMap.toMatrix' e.symm.toLinearMap := by
          rw [LinearMap.toMatrix'_toLin']
      _ = LinearMap.toMatrix' ((Matrix.toLin' P).comp e.symm.toLinearMap) := by
          rw [← LinearMap.toMatrix'_comp]
      _ = LinearMap.toMatrix' (LinearMap.id : (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ)) := by
          congr 1
          refine LinearMap.ext fun x ↦ ?_
          change e (e.symm x) = x
          simp
      _ = 1 := LinearMap.toMatrix'_id
  have hP_unit : IsUnit P := ⟨⟨P, Q, hPQ, hQP⟩, rfl⟩
  have hMP : M * P = P * Matrix.diagonal μ := by
    ext i j
    have hvj := congrFun (hv j).2 i
    calc
      (M * P) i j = ∑ k : Fin 4, M i k * v j k := by rfl
      _ = (M.mulVec (v j)) i := rfl
      _ = (μ j • v j) i := hvj
      _ = P i j * μ j := by simp [P, mul_comm]
      _ = (P * Matrix.diagonal μ) i j := by simp [Matrix.mul_diagonal]
  refine ⟨P, hP_unit, ?_⟩
  have hP_det : IsUnit P.det := (Matrix.isUnit_iff_isUnit_det P).mp hP_unit
  calc
    M = M * (P * P⁻¹) := by rw [Matrix.mul_nonsing_inv P hP_det, Matrix.mul_one]
    _ = (M * P) * P⁻¹ := by rw [Matrix.mul_assoc]
    _ = P * Matrix.diagonal μ * P⁻¹ := by rw [hMP]

/-- General repair identity for `Manuscript.tex` line 235: the slowest decay rate
`min_i (-Re μ_i)` equals `-max_i (Re μ_i)`, matching Appendix C.1 line 623. -/
theorem min_neg_re_eq_neg_max_re (μ : Fin 4 → ℂ) :
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ -(μ i).re) =
      -(Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (μ i).re)) := by
  refine le_antisymm ?_ ?_
  · rw [le_neg]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_
    rw [le_neg]
    exact Finset.inf'_le (fun j ↦ -(μ j).re) (Finset.mem_univ i)
  · refine Finset.le_inf' _ _ fun i _ ↦ ?_
    rw [neg_le_neg_iff]
    exact Finset.le_sup' (fun j ↦ (μ j).re) (Finset.mem_univ i)

/-- Case-1 counterexample to `Manuscript.tex` line 235 (`T_df⁻¹ = -Re min_i {μ_i}`):
for `μ = ![-10, -1, -5, -2]`, the slowest decay rate is `min_i (-Re μ_i) = -max_i (Re μ_i) = 1`,
whereas `-min_i (Re μ_i) = 10` gives the fastest decay rate. -/
theorem darkDecayRate_min_vs_minRe_counterexample :
    let μ : Fin 4 → ℂ := ![-10, -1, -5, -2]
    Finset.univ.inf' Finset.univ_nonempty (fun i ↦ -(μ i).re) = 1 ∧
    -(Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (μ i).re)) = 1 ∧
    -(Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (μ i).re)) = 10 := by
  intro μ
  have h1 : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ -(μ i).re) = 1 := by
    refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ ?_)
    · exact Finset.inf'_le_of_le (fun j ↦ -(μ j).re) (Finset.mem_univ 1) (by simp [μ])
    · fin_cases i <;> simp [μ]
  have h2 : -(Finset.univ.sup' Finset.univ_nonempty (fun i ↦ (μ i).re)) = 1 := by
    rw [← min_neg_re_eq_neg_max_re μ]
    exact h1
  have h3 : -(Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (μ i).re)) = 10 := by
    have hinf : Finset.univ.inf' Finset.univ_nonempty (fun i ↦ (μ i).re) = -10 := by
      refine le_antisymm ?_ (Finset.le_inf' _ _ fun i _ ↦ ?_)
      · exact Finset.inf'_le_of_le (fun j ↦ (μ j).re) (Finset.mem_univ 0) (by simp [μ])
      · fin_cases i <;> simp [μ] <;> norm_num
    rw [hinf]
    norm_num
  exact ⟨h1, h2, h3⟩

end

end Papers.arxiv_2508_07046
