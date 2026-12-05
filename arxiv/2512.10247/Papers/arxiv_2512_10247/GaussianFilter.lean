module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Fang Chen, Robbie King, "Catalytic
   Tomography of Ground States", arXiv:2512.10247, https://arxiv.org/abs/2512.10247. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10247.Defs

import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Gaussian Filters and Almost Block-Diagonality (`arXiv:2512.10247`, Section 4.1)

This module formalizes Section 4.1 ("Gaussian filters") of Chi-Fang Chen and Robbie King,
*"Catalytic Tomography of Ground States"* (`arXiv:2512.10247`).

## Main definitions

* `gaussianFilter`: real-valued Gaussian filter `f(t) = σ exp(-σ² t² / 2)` (eq. `eq:gaussian`).
* `gaussianFilterC`: complex-valued lift of `gaussianFilter`.

## Main results

* `integral_gaussianFilter`: normalization `(2π)^{-1/2} ∫ f(t) dt = 1` (eq. `eq:gaussian`).
* `fourierTransform_gaussianFilterC`: exact Fourier transform `f̂(ν) = exp(-ν² / (2σ²))`
  (eq. `eq:gaussian`).
* `abs_gaussianFilter_le`, `abs_deriv_gaussianFilter_le`, `tail_integral_gaussianFilter_le`:
  amplitude, derivative, and tail integral bounds used in Appendix A (`lem:implement_Af`).
* `almost_block_diagonal_gaussian`: Lemma "Almost block-diagonal" (Section 4.1, lines 470–482):
  `‖Â_f - |ψ₀⟩⟨ψ₀| A |ψ₀⟩⟨ψ₀| - A^⊥‖ ≤ exp(-Δ² / (2σ²))` for some `A^⊥` annihilating `|ψ₀⟩`
  and `⟨ψ₀|`.
-/

public section

namespace Papers.arxiv_2512_10247

open scoped Matrix Matrix.Norms.L2Operator
open Matrix MeasureTheory

section GaussianProperties

/-- Gaussian filter `f(t) = σ exp(-σ² t² / 2)` of width `σ > 0` (eq. `eq:gaussian`). -/
noncomputable def gaussianFilter (σ t : ℝ) : ℝ :=
  σ * Real.exp (-(σ ^ 2 * t ^ 2 / 2))

/-- Complex-valued Gaussian filter `t ↦ (gaussianFilter σ t : ℂ)`. -/
noncomputable def gaussianFilterC (σ t : ℝ) : ℂ :=
  (gaussianFilter σ t : ℂ)

/-- Evaluation formula for `gaussianFilterC`. -/
theorem gaussianFilterC_apply (σ t : ℝ) : gaussianFilterC σ t = (gaussianFilter σ t : ℂ) := by
  rfl

/-- Nonnegativity of the Gaussian filter for `0 ≤ σ`. -/
theorem gaussianFilter_nonneg {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ) : 0 ≤ gaussianFilter σ t :=
  mul_nonneg hσ (Real.exp_nonneg _)

/-- Strict positivity of the Gaussian filter for `0 < σ`. -/
theorem gaussianFilter_pos {σ : ℝ} (hσ : 0 < σ) (t : ℝ) : 0 < gaussianFilter σ t :=
  mul_pos hσ (Real.exp_pos _)

/-- Continuity of the Gaussian filter. -/
@[fun_prop]
theorem continuous_gaussianFilter (σ : ℝ) : Continuous (gaussianFilter σ) := by
  unfold gaussianFilter
  fun_prop

/-- Continuity of the complex-valued Gaussian filter. -/
@[fun_prop]
theorem continuous_gaussianFilterC (σ : ℝ) : Continuous (gaussianFilterC σ) :=
  Complex.continuous_ofReal.comp (continuous_gaussianFilter σ)

/-- Integrability of the real Gaussian filter for `σ > 0`. -/
theorem integrable_gaussianFilter {σ : ℝ} (hσ : 0 < σ) : Integrable (gaussianFilter σ) := by
  have hb : 0 < σ ^ 2 / 2 := by positivity
  have h : gaussianFilter σ = fun t ↦ σ * Real.exp (-(σ ^ 2 / 2) * t ^ 2) := by
    ext t; simp only [gaussianFilter]; congr 2; ring
  rw [h]
  exact (integrable_exp_neg_mul_sq hb).const_mul σ

/-- Integrability of the complex Gaussian filter for `σ > 0`. -/
theorem integrable_gaussianFilterC {σ : ℝ} (hσ : 0 < σ) : Integrable (gaussianFilterC σ) :=
  (integrable_gaussianFilter hσ).ofReal

/-- Normalization `(2π)^{-1/2} ∫_{-∞}^{∞} f(t) dt = 1` (eq. `eq:gaussian`). -/
theorem integral_gaussianFilter {σ : ℝ} (hσ : 0 < σ) :
    (Real.sqrt (2 * Real.pi))⁻¹ * ∫ t : ℝ, gaussianFilter σ t = 1 := by
  have hfun : gaussianFilter σ = fun t ↦ σ * Real.exp (-(σ ^ 2 / 2) * t ^ 2) := by
    ext t; simp only [gaussianFilter]; congr 2; ring
  rw [hfun, integral_const_mul, integral_gaussian (σ ^ 2 / 2)]
  have hsq : Real.sqrt (Real.pi / (σ ^ 2 / 2)) = Real.sqrt (2 * Real.pi) / σ := by
    rw [div_div_eq_mul_div, mul_comm Real.pi 2, Real.sqrt_div (by positivity),
      Real.sqrt_sq hσ.le]
  rw [hsq]
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hσ.ne', hpi]

/-- Exact Fourier transform `f̂(ν) = exp(-ν² / (2σ²))` for `σ > 0` (eq. `eq:gaussian`). -/
theorem fourierTransform_gaussianFilterC {σ : ℝ} (hσ : 0 < σ) (ν : ℝ) :
    fourierTransform (gaussianFilterC σ) ν = (Real.exp (-(ν ^ 2 / (2 * σ ^ 2))) : ℂ) := by
  rw [fourierTransform_eq_integral]
  unfold gaussianFilterC gaussianFilter
  have hb_pos : 0 < (((σ ^ 2 / 2 : ℝ) : ℂ)).re := by
    simp only [Complex.ofReal_re]
    positivity
  have hfun : (fun t : ℝ ↦ Complex.exp (-Complex.I * (ν : ℂ) * (t : ℂ)) *
      ((σ * Real.exp (-(σ ^ 2 * t ^ 2 / 2)) : ℝ) : ℂ)) =
      fun t : ℝ ↦ (σ : ℂ) * (Complex.exp (Complex.I * (-(ν : ℂ)) * (t : ℂ)) *
        Complex.exp (-((σ ^ 2 / 2 : ℝ) : ℂ) * (t : ℂ) ^ 2)) := by
    ext t
    push_cast
    have h1 : -Complex.I * (ν : ℂ) * (t : ℂ) = Complex.I * (-(ν : ℂ)) * (t : ℂ) := by ring
    have h2 : -((σ : ℂ) ^ 2 * (t : ℂ) ^ 2 / 2) = -((σ : ℂ) ^ 2 / 2) * (t : ℂ) ^ 2 := by ring
    rw [h1, h2]
    ring
  rw [hfun, integral_const_mul, fourierIntegral_gaussian hb_pos (-(ν : ℂ))]
  have hsqrt : ((Real.pi : ℂ) / ((σ ^ 2 / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (2 * Real.pi) / σ : ℝ) : ℂ) := by
    have hdiv : (Real.pi : ℂ) / ((σ ^ 2 / 2 : ℝ) : ℂ) = ((2 * Real.pi / σ ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hdiv, hhalf, ← Complex.ofReal_cpow (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_div (by positivity), Real.sqrt_sq hσ.le]
  rw [hsqrt]
  have hexp_arg : -(-(ν : ℂ)) ^ 2 / (4 * ((σ ^ 2 / 2 : ℝ) : ℂ)) =
      ((-(ν ^ 2 / (2 * σ ^ 2)) : ℝ) : ℂ) := by
    push_cast; ring
  rw [hexp_arg, Complex.ofReal_exp]
  have hpi : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity)).ne'
  have hσc : (σ : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
  push_cast
  field_simp [hpi, hσc]

/-- Amplitude bound `|f(t)| ≤ σ` (Appendix A, line 605). -/
theorem abs_gaussianFilter_le {σ : ℝ} (hσ : 0 ≤ σ) (t : ℝ) :
    |gaussianFilter σ t| ≤ σ := by
  rw [abs_of_nonneg (gaussianFilter_nonneg hσ t)]
  unfold gaussianFilter
  have hexp : Real.exp (-(σ ^ 2 * t ^ 2 / 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg (σ * t)]
  nlinarith

/-- Explicit derivative of the Gaussian filter: `f'(t) = -σ³ t exp(-σ² t² / 2)`. -/
theorem hasDerivAt_gaussianFilter (σ t : ℝ) :
    HasDerivAt (gaussianFilter σ) (-(σ ^ 3 * t) * Real.exp (-(σ ^ 2 * t ^ 2 / 2))) t := by
  unfold gaussianFilter
  have h1 : HasDerivAt (fun x : ℝ ↦ -(σ ^ 2 * x ^ 2 / 2)) (-(σ ^ 2 * t)) t := by
    have hp := (hasDerivAt_pow 2 t).const_mul (σ ^ 2)
    have hd := (hp.div_const 2).neg
    convert hd using 1
    ring
  have h2 := (h1.exp).const_mul σ
  convert h2 using 1
  ring

/-- Derivative bound `|f'(t)| ≤ σ²` (Appendix A, line 605). -/
theorem abs_deriv_gaussianFilter_le (σ t : ℝ) :
    |deriv (gaussianFilter σ) t| ≤ σ ^ 2 := by
  rw [(hasDerivAt_gaussianFilter σ t).deriv]
  have hkey : |σ * t| * Real.exp (-(σ ^ 2 * t ^ 2 / 2)) ≤ 1 := by
    have h1 : |σ * t| ≤ Real.exp (σ ^ 2 * t ^ 2 / 2) := by
      have hexp := Real.add_one_le_exp (σ ^ 2 * t ^ 2 / 2)
      have hsq : |σ * t| ≤ σ ^ 2 * t ^ 2 / 2 + 1 := by
        have h2 : (|σ * t| - 1) ^ 2 ≥ 0 := sq_nonneg _
        have habs : |σ * t| ^ 2 = σ ^ 2 * t ^ 2 := by
          rw [sq_abs]; ring
        nlinarith
      linarith
    rw [Real.exp_neg]
    exact (mul_inv_le_iff₀ (Real.exp_pos _)).mpr (by simpa using h1)
  have hrew : |-(σ ^ 3 * t) * Real.exp (-(σ ^ 2 * t ^ 2 / 2))| =
      σ ^ 2 * (|σ * t| * Real.exp (-(σ ^ 2 * t ^ 2 / 2))) := by
    rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos _)]
    have hsplit : σ ^ 3 * t = σ ^ 2 * (σ * t) := by ring
    rw [hsplit, abs_mul, abs_of_nonneg (sq_nonneg σ), mul_assoc]
  rw [hrew]
  nlinarith [sq_nonneg σ]

/-- Gaussian tail integral bound `∫_{|t| > T} f(t) dt ≤ (2 / (σ T)) exp(-σ² T² / 2)` for
`σ > 0, T > 0` (Appendix A, line 605). -/
theorem tail_integral_gaussianFilter_le {σ T : ℝ} (hσ : 0 < σ) (hT : 0 < T) :
    ∫ t in {t : ℝ | T < |t|}, gaussianFilter σ t ≤
      (2 / (σ * T)) * Real.exp (-(σ ^ 2 * T ^ 2 / 2)) := by
  have hint := integrable_gaussianFilter hσ
  have hsplit : ({t : ℝ | T < |t|} : Set ℝ) = Set.Iio (-T) ∪ Set.Ioi T := by
    ext t
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_Iio, Set.mem_Ioi, lt_abs]
    constructor
    · rintro (h | h)
      · exact Or.inr h
      · exact Or.inl (by linarith)
    · rintro (h | h)
      · exact Or.inr (by linarith)
      · exact Or.inl h
  have hdisj : Disjoint (Set.Iio (-T)) (Set.Ioi T) :=
    Set.disjoint_left.mpr fun t ht1 ht2 ↦ by linarith [Set.mem_Iio.mp ht1, Set.mem_Ioi.mp ht2]
  rw [hsplit, setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
  have hsymm : ∫ t in Set.Iio (-T), gaussianFilter σ t =
      ∫ t in Set.Ioi T, gaussianFilter σ t := by
    have heven : ∀ t : ℝ, gaussianFilter σ (-t) = gaussianFilter σ t := fun t ↦ by
      simp [gaussianFilter]
    have hneg : ∫ t in Set.Iio (-T), gaussianFilter σ t =
        ∫ t in Set.Ioi T, gaussianFilter σ (-t) := by
      rw [← integral_Iic_eq_integral_Iio, ← integral_comp_neg_Ioi]
    rw [hneg]
    exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ heven t
  rw [hsymm, ← two_mul]
  have htail : ∫ t in Set.Ioi T, gaussianFilter σ t ≤
      (1 / (σ * T)) * Real.exp (-(σ ^ 2 * T ^ 2 / 2)) := by
    set g : ℝ → ℝ := fun t ↦ (1 / (σ * T)) * (σ ^ 2 * t * Real.exp (-(σ ^ 2 * t ^ 2 / 2)))
    have hg_deriv : ∀ t : ℝ,
        HasDerivAt (fun x : ℝ ↦ -((1 / (σ * T)) * Real.exp (-(σ ^ 2 * x ^ 2 / 2))))
          (g t) t := by
      intro t
      have h1 : HasDerivAt (fun x : ℝ ↦ -(σ ^ 2 * x ^ 2 / 2)) (-(σ ^ 2 * t)) t := by
        have hp := ((hasDerivAt_pow 2 t).const_mul (σ ^ 2)).div_const 2
        convert hp.neg using 1; ring
      have h2 := ((h1.exp).const_mul (1 / (σ * T))).neg
      convert h2 using 1
      simp only [g]; ring
    have hg_int : IntegrableOn g (Set.Ioi T) := by
      have hb : 0 < σ ^ 2 / 2 := by positivity
      have hm := (integrable_mul_exp_neg_mul_sq hb).const_mul ((1 / (σ * T)) * σ ^ 2)
      have heq : g = fun t ↦ (1 / (σ * T)) * σ ^ 2 * (t * Real.exp (-(σ ^ 2 / 2) * t ^ 2)) := by
        ext t
        simp only [g]
        have harg : -(σ ^ 2 * t ^ 2 / 2) = -(σ ^ 2 / 2) * t ^ 2 := by ring
        rw [harg]
        ring
      rw [heq]
      exact hm.integrableOn
    have htend : Filter.Tendsto
        (fun x : ℝ ↦ -((1 / (σ * T)) * Real.exp (-(σ ^ 2 * x ^ 2 / 2))))
        Filter.atTop (nhds 0) := by
      have harg : Filter.Tendsto (fun x : ℝ ↦ -(σ ^ 2 * x ^ 2 / 2))
          Filter.atTop Filter.atBot := by
        have hsq : Filter.Tendsto (fun x : ℝ ↦ x ^ 2) Filter.atTop Filter.atTop :=
          Filter.tendsto_pow_atTop (by norm_num)
        have hmul : Filter.Tendsto (fun x : ℝ ↦ (σ ^ 2 / 2) * x ^ 2) Filter.atTop Filter.atTop :=
          Filter.Tendsto.const_mul_atTop (by positivity) hsq
        have hrew : (fun x : ℝ ↦ -(σ ^ 2 * x ^ 2 / 2)) =
            fun x : ℝ ↦ -((σ ^ 2 / 2) * x ^ 2) := by ext x; ring
        rw [hrew]
        exact Filter.tendsto_neg_atTop_atBot.comp hmul
      have hexp0 : Filter.Tendsto (fun x : ℝ ↦ Real.exp (-(σ ^ 2 * x ^ 2 / 2)))
          Filter.atTop (nhds 0) := Real.tendsto_exp_atBot.comp harg
      simpa using (hexp0.const_mul (1 / (σ * T))).neg
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hg_deriv t) hg_int htend
    have hle_pt : ∀ t ∈ Set.Ioi T, gaussianFilter σ t ≤ g t := by
      intro t ht
      have htT : T < t := Set.mem_Ioi.mp ht
      simp only [gaussianFilter, g]
      have hfac : σ ≤ (1 / (σ * T)) * (σ ^ 2 * t) := by
        rw [one_div, inv_mul_eq_div, le_div_iff₀ (mul_pos hσ hT)]
        nlinarith
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hfac (Real.exp_nonneg _)
    calc
      ∫ t in Set.Ioi T, gaussianFilter σ t
        ≤ ∫ t in Set.Ioi T, g t :=
          setIntegral_mono_on hint.integrableOn hg_int measurableSet_Ioi hle_pt
      _ = 0 - -((1 / (σ * T)) * Real.exp (-(σ ^ 2 * T ^ 2 / 2))) := hftc
      _ = (1 / (σ * T)) * Real.exp (-(σ ^ 2 * T ^ 2 / 2)) := by ring
  calc
    2 * ∫ t in Set.Ioi T, gaussianFilter σ t
      ≤ 2 * ((1 / (σ * T)) * Real.exp (-(σ ^ 2 * T ^ 2 / 2))) :=
        mul_le_mul_of_nonneg_left htail (by norm_num)
    _ = (2 / (σ * T)) * Real.exp (-(σ ^ 2 * T ^ 2 / 2)) := by ring

end GaussianProperties

section AlmostBlockDiagonal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Block anti-diagonal operator norm identity: for a Hermitian operator `M` and a rank-1
projection `P = |ψ₀⟩⟨ψ₀|` (`‖ψ₀‖ = 1`), the off-diagonal block `Q M P + P M Q` (with `Q = 1 - P`)
has operator norm at most `‖Q M P‖`. -/
theorem l2_opNorm_offDiag_le {M : Matrix ι ι ℂ} (hM : M.IsHermitian)
    {ψ₀ : EuclideanSpace ℂ ι} (hψ₀ : ‖ψ₀‖ = 1) :
    let P := Cslib.Quantum.pureState ψ₀
    let Q := (1 : Matrix ι ι ℂ) - P
    ‖Q * M * P + P * M * Q‖ ≤ ‖Q * M * P‖ := by
  intro P Q
  have hP_herm : P.IsHermitian := isHermitian_pureState ψ₀
  have hP_sq : P * P = P := Cslib.Quantum.pureState_mul_self_of_norm_eq_one ψ₀ hψ₀
  have hQ_herm : Q.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm.eq]
  have hQ_sq : Q * Q = Q := by
    simp only [Q, Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_one, hP_sq]
    abel
  have hPQ : P * Q = 0 := by
    simp only [Q, Matrix.mul_sub, Matrix.mul_one, hP_sq, sub_self]
  have hQP : Q * P = 0 := by
    simp only [Q, Matrix.sub_mul, Matrix.one_mul, hP_sq, sub_self]
  set X : Matrix ι ι ℂ := Q * M * P
  have hX_adj : Xᴴ = P * M * Q := by
    simp only [X, Matrix.conjTranspose_mul, hP_herm.eq, hM.eq, hQ_herm.eq, Matrix.mul_assoc]
  rw [← hX_adj, ← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg X) fun v ↦ ?_
  set vP : EuclideanSpace ℂ ι := P.toEuclideanLin v
  set vQ : EuclideanSpace ℂ ι := Q.toEuclideanLin v
  have hv_split : v = vP + vQ := by
    simp only [vP, vQ, Q, map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, add_sub_cancel]
  have hv_orth : inner ℂ vP vQ = 0 := by
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hP_herm
    calc
      inner ℂ (P.toEuclideanLin v) (Q.toEuclideanLin v)
        = inner ℂ v (P.toEuclideanLin (Q.toEuclideanLin v)) := hsym v _
      _ = inner ℂ v ((P * Q).toEuclideanLin v) := by
          rw [toEuclideanLin_mul_apply]
      _ = 0 := by rw [hPQ]; simp
  have hX_vQ : X.toEuclideanLin vQ = 0 := by
    have hmul : X * Q = 0 := by
      simp only [X, Matrix.mul_assoc, hPQ, Matrix.mul_zero]
    rw [show vQ = Q.toEuclideanLin v from rfl, ← toEuclideanLin_mul_apply, hmul]
    simp
  have hXadj_vP : Xᴴ.toEuclideanLin vP = 0 := by
    have hmul : Xᴴ * P = 0 := by
      rw [hX_adj, Matrix.mul_assoc, hQP, Matrix.mul_zero]
    rw [show vP = P.toEuclideanLin v from rfl, ← toEuclideanLin_mul_apply, hmul]
    simp
  have happ : Matrix.toEuclideanCLM (𝕜 := ℂ) (X + Xᴴ) v =
      X.toEuclideanLin vP + Xᴴ.toEuclideanLin vQ := by
    rw [toEuclideanCLM_apply_eq]
    conv_lhs => rw [hv_split]
    simp only [map_add, LinearMap.add_apply, hX_vQ, hXadj_vP, add_zero, zero_add]
  have hout_orth : inner ℂ (X.toEuclideanLin vP) (Xᴴ.toEuclideanLin vQ) = 0 := by
    have hPX : P * X = 0 := by
      simp only [X, ← Matrix.mul_assoc, hPQ, Matrix.zero_mul]
    have hPXadj : P * Xᴴ = Xᴴ := by
      rw [hX_adj, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hP_sq]
    have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hP_herm
    calc
      inner ℂ (X.toEuclideanLin vP) (Xᴴ.toEuclideanLin vQ)
        = inner ℂ (X.toEuclideanLin vP) ((P * Xᴴ).toEuclideanLin vQ) := by rw [hPXadj]
      _ = inner ℂ (X.toEuclideanLin vP) (P.toEuclideanLin (Xᴴ.toEuclideanLin vQ)) := by
          rw [toEuclideanLin_mul_apply P Xᴴ]
      _ = inner ℂ (P.toEuclideanLin (X.toEuclideanLin vP)) (Xᴴ.toEuclideanLin vQ) :=
          (hsym _ _).symm
      _ = inner ℂ ((P * X).toEuclideanLin vP) (Xᴴ.toEuclideanLin vQ) := by
          rw [toEuclideanLin_mul_apply P X]
      _ = 0 := by rw [hPX]; simp
  have hsq_out : ‖X.toEuclideanLin vP + Xᴴ.toEuclideanLin vQ‖ ^ 2 =
      ‖X.toEuclideanLin vP‖ ^ 2 + ‖Xᴴ.toEuclideanLin vQ‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), hout_orth]
    simp
  have hsq_in : ‖v‖ ^ 2 = ‖vP‖ ^ 2 + ‖vQ‖ ^ 2 := by
    conv_lhs => rw [hv_split]
    rw [norm_add_sq (𝕜 := ℂ), hv_orth]
    simp
  have h1 : ‖X.toEuclideanLin vP‖ ≤ ‖X‖ * ‖vP‖ := by
    have := (Matrix.toEuclideanCLM (𝕜 := ℂ) X).le_opNorm vP
    rw [toEuclideanCLM_apply_eq, Matrix.l2_opNorm_toEuclideanCLM] at this
    exact this
  have h2 : ‖Xᴴ.toEuclideanLin vQ‖ ≤ ‖X‖ * ‖vQ‖ := by
    have := (Matrix.toEuclideanCLM (𝕜 := ℂ) Xᴴ).le_opNorm vQ
    rw [toEuclideanCLM_apply_eq, Matrix.l2_opNorm_toEuclideanCLM,
      Matrix.l2_opNorm_conjTranspose] at this
    exact this
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (X + Xᴴ) v‖ ^ 2 ≤ (‖X‖ * ‖v‖) ^ 2 := by
    rw [happ, hsq_out, mul_pow, hsq_in, mul_add]
    have h1sq : ‖X.toEuclideanLin vP‖ ^ 2 ≤ ‖X‖ ^ 2 * ‖vP‖ ^ 2 := by
      nlinarith [norm_nonneg (X.toEuclideanLin vP), mul_nonneg (norm_nonneg X) (norm_nonneg vP)]
    have h2sq : ‖Xᴴ.toEuclideanLin vQ‖ ^ 2 ≤ ‖X‖ ^ 2 * ‖vQ‖ ^ 2 := by
      nlinarith [norm_nonneg (Xᴴ.toEuclideanLin vQ), mul_nonneg (norm_nonneg X) (norm_nonneg vQ)]
    linarith
  nlinarith [norm_nonneg (Matrix.toEuclideanCLM (𝕜 := ℂ) (X + Xᴴ) v),
    mul_nonneg (norm_nonneg X) (norm_nonneg v)]

/-- **Lemma (Almost block-diagonal)** (Section 4.1, lines 470–482 of `arXiv:2512.10247`):
For a `Δ`-gapped Hamiltonian `H` with ground state `ψ₀`, a Hermitian observable `A` with
`‖A‖ ≤ 1`, and the Gaussian filter `f(t) = σ exp(-σ² t² / 2)` (`σ > 0`), there exists an operator
`A^⊥` annihilating `|ψ₀⟩` and `⟨ψ₀|` such that
`‖Â_f - |ψ₀⟩⟨ψ₀| A |ψ₀⟩⟨ψ₀| - A^⊥‖ ≤ exp(-Δ² / (2σ²))`. -/
theorem almost_block_diagonal_gaussian {H A : Matrix ι ι ℂ} {ψ₀ : EuclideanSpace ℂ ι}
    {Δ σ : ℝ} (h : IsGappedGroundState H ψ₀ Δ) (hA : A.IsHermitian) (hAnorm : ‖A‖ ≤ 1)
    (hσ : 0 < σ) :
    ∃ A_perp : Matrix ι ι ℂ,
      A_perp.IsHermitian ∧
      A_perp.toEuclideanLin ψ₀ = 0 ∧
      (A_perpᴴ).toEuclideanLin ψ₀ = 0 ∧
      ‖filteredOp H A (gaussianFilterC σ) -
          Cslib.Quantum.pureState ψ₀ * A * Cslib.Quantum.pureState ψ₀ - A_perp‖ ≤
        Real.exp (-(Δ ^ 2 / (2 * σ ^ 2))) := by
  set P₀ : Matrix ι ι ℂ := Cslib.Quantum.pureState ψ₀
  set Q : Matrix ι ι ℂ := 1 - P₀
  set Af : Matrix ι ι ℂ := filteredOp H A (gaussianFilterC σ)
  have hf_int : Integrable (gaussianFilterC σ) := integrable_gaussianFilterC hσ
  have hf_real : ∀ t : ℝ, (gaussianFilterC σ t).im = 0 := fun t ↦ by
    simp [gaussianFilterC]
  have hAf_herm : Af.IsHermitian := isHermitian_filteredOp h.isHermitian hA hf_int hf_real
  have hf0 : fourierTransform (gaussianFilterC σ) 0 = 1 := by
    rw [fourierTransform_gaussianFilterC hσ 0]
    simp
  have hP0_sq : P₀ * P₀ = P₀ := Cslib.Quantum.pureState_mul_self_of_norm_eq_one ψ₀ h.norm_ground
  have hQ_herm : Q.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      (isHermitian_pureState ψ₀).eq]
  have hQ_ψ₀ : Q.toEuclideanLin ψ₀ = 0 := by
    simp only [Q, map_sub, LinearMap.sub_apply, toEuclideanLin_one_apply, P₀,
      pureState_toEuclideanLin, inner_self_eq_norm_sq_to_K, h.norm_ground]
    simp
  refine ⟨Q * Af * Q, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hQ_herm.eq, hAf_herm.eq, Matrix.mul_assoc]
  · rw [toEuclideanLin_mul_apply, hQ_ψ₀, map_zero]
  · rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ_herm.eq, hAf_herm.eq,
      toEuclideanLin_mul_apply, toEuclideanLin_mul_apply, hQ_ψ₀, map_zero, map_zero]
  · have hP0_diag : P₀ * Af * P₀ = P₀ * A * P₀ :=
      pureState_mul_filteredOp_mul_pureState h A hf_int hf0
    have hdecomp : Af - P₀ * A * P₀ - Q * Af * Q = Q * Af * P₀ + P₀ * Af * Q := by
      have h1 : Af = (P₀ + Q) * Af * (P₀ + Q) := by
        simp [Q]
      have h2 : (P₀ + Q) * Af * (P₀ + Q) =
          P₀ * Af * P₀ + Q * Af * P₀ + P₀ * Af * Q + Q * Af * Q := by
        simp only [Matrix.add_mul, Matrix.mul_add]
        abel
      rw [← hP0_diag]
      calc
        Af - P₀ * Af * P₀ - Q * Af * Q
          = (P₀ * Af * P₀ + Q * Af * P₀ + P₀ * Af * Q + Q * Af * Q) - P₀ * Af * P₀ -
              Q * Af * Q := by rw [← h2, ← h1]
        _ = Q * Af * P₀ + P₀ * Af * Q := by abel
    rw [hdecomp]
    refine (l2_opNorm_offDiag_le hAf_herm h.norm_ground).trans ?_
    by_cases hΔ : Δ = 0
    · subst hΔ
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
        Real.exp_zero]
      have hQnorm : ‖Q‖ ≤ 1 := by
        rw [← Matrix.l2_opNorm_toEuclideanCLM]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
        have horth : inner ℂ (P₀.toEuclideanLin v) (Q.toEuclideanLin v) = 0 := by
          have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_pureState ψ₀)
          have hPQ : P₀ * Q = 0 := by simp [Q, Matrix.mul_sub, hP0_sq]
          calc
            inner ℂ (P₀.toEuclideanLin v) (Q.toEuclideanLin v)
              = inner ℂ v (P₀.toEuclideanLin (Q.toEuclideanLin v)) := hsym v _
            _ = inner ℂ v ((P₀ * Q).toEuclideanLin v) := by rw [toEuclideanLin_mul_apply]
            _ = 0 := by rw [hPQ]; simp
        have hsplit : v = P₀.toEuclideanLin v + Q.toEuclideanLin v := by
          simp [Q, map_sub]
        have hsq : ‖v‖ ^ 2 = ‖P₀.toEuclideanLin v‖ ^ 2 + ‖Q.toEuclideanLin v‖ ^ 2 := by
          conv_lhs => rw [hsplit]
          rw [norm_add_sq (𝕜 := ℂ), horth]
          simp
        have hle : ‖Q.toEuclideanLin v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
          nlinarith [sq_nonneg ‖P₀.toEuclideanLin v‖]
        rw [toEuclideanCLM_apply_eq, one_mul]
        nlinarith [norm_nonneg (Q.toEuclideanLin v), norm_nonneg v]
      have hP0norm : ‖P₀‖ = 1 := by
        rw [l2_opNorm_pureState, h.norm_ground, one_pow]
      have hAfnorm : ‖Af‖ ≤ 1 := by
        have hbd := l2_opNorm_filteredOp_le h.isHermitian A (gaussianFilterC σ)
        have hnorm_int : ∫ t : ℝ, ‖gaussianFilterC σ t‖ = ∫ t : ℝ, gaussianFilter σ t := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
          simp [gaussianFilterC, Real.norm_of_nonneg (gaussianFilter_nonneg hσ.le t)]
        rw [hnorm_int, integral_gaussianFilter hσ, one_mul] at hbd
        exact hbd.trans hAnorm
      calc
        ‖Q * Af * P₀‖ ≤ ‖Q * Af‖ * ‖P₀‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖Q‖ * ‖Af‖) * ‖P₀‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
        _ ≤ (1 * 1) * 1 := by rw [hP0norm]; gcongr
        _ = 1 := by ring
    · have hΔ_pos : 0 < Δ := lt_of_le_of_ne h.gap_nonneg (Ne.symm hΔ)
      set D : Matrix ι ι ℂ :=
        ∑ j : ι,
          (if h.isHermitian.eigenvalues j = groundEnergy h then (0 : ℂ)
           else (Real.exp (-((h.isHermitian.eigenvalues j - groundEnergy h) ^ 2 /
             (2 * σ ^ 2))) : ℂ)) • eigenProj h.isHermitian j
      have hQAfP0 : Q * Af * P₀ = D * A * P₀ := by
        rw [show Af = filteredOp H A (gaussianFilterC σ) from rfl,
          excited_mul_filteredOp_mul_pureState h hΔ_pos A hf_int]
        congr 2
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hj
        · rfl
        · rw [fourierTransform_gaussianFilterC hσ, neg_sq]
      rw [hQAfP0]
      have hD_norm : ‖D‖ ≤ Real.exp (-(Δ ^ 2 / (2 * σ ^ 2))) := by
        refine l2_opNorm_sum_smul_eigenProj_le h.isHermitian _ _ (Real.exp_nonneg _) fun j ↦ ?_
        split_ifs with hj
        · simp [Real.exp_nonneg]
        · rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
          apply Real.exp_le_exp.mpr
          have hge : groundEnergy h + Δ ≤ h.isHermitian.eigenvalues j := by
            rcases h.eigenvalue_eq_or_ge j with heq | hge
            · exact absurd heq hj
            · exact hge
          have hdiff : Δ ≤ h.isHermitian.eigenvalues j - groundEnergy h := by linarith
          have hsq : Δ ^ 2 ≤ (h.isHermitian.eigenvalues j - groundEnergy h) ^ 2 := by
            nlinarith [h.gap_nonneg]
          have hdiv : Δ ^ 2 / (2 * σ ^ 2) ≤
              (h.isHermitian.eigenvalues j - groundEnergy h) ^ 2 / (2 * σ ^ 2) := by
            gcongr
          linarith
      have hP0_norm : ‖P₀‖ = 1 := by
        rw [l2_opNorm_pureState, h.norm_ground, one_pow]
      calc
        ‖D * A * P₀‖ ≤ ‖D * A‖ * ‖P₀‖ := Matrix.l2_opNorm_mul _ _
        _ ≤ (‖D‖ * ‖A‖) * ‖P₀‖ := by gcongr; exact Matrix.l2_opNorm_mul _ _
        _ ≤ (Real.exp (-(Δ ^ 2 / (2 * σ ^ 2))) * 1) * 1 := by rw [hP0_norm]; gcongr
        _ = Real.exp (-(Δ ^ 2 / (2 * σ ^ 2))) := by ring

end AlmostBlockDiagonal

end Papers.arxiv_2512_10247
