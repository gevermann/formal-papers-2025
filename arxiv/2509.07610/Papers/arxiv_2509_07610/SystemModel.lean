module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahsan Mehmood, Ioannis Krikidis, Ghassan M.
   Kraidy, "Asymmetric Modulation Design for Fluid-Antenna SWIPT Systems", arXiv:2509.07610
   (v1), https://arxiv.org/abs/2509.07610v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_07610.Defs

import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Complex.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Probability.Distributions.Exponential
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Modulus
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.MixedMoments
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# PS-SWIPT Baseband Signals, Fluid-Antenna Channel & Port Selection (`arXiv:2509.07610v1`)

Properties of power-splitting SWIPT baseband signals (`Section II`), the $J_0$-Bessel spatial
correlation matrix $\mathbf{C}$, correlated proper complex Gaussian channels
$\mathbf{h} = \mathbf{g}\sqrt{\mathbf{C}}$, and best-, random-, and fixed-port selection
strategies.
-/

public section

namespace Papers.arxiv_2509_07610

open MeasureTheory Finset ProbabilityTheory
open scoped Matrix MatrixOrder ComplexOrder

/-! ### Baseband PS-SWIPT Signal Model -/

theorem ehInputPower_nonneg {ρ : ℝ} (hρ : ρ ≤ 1) (h x : ℂ) :
    0 ≤ ehInputPower ρ h x := by
  rw [ehInputPower_def]
  exact mul_nonneg (sub_nonneg.mpr hρ) (sq_nonneg _)

theorem ehBranchSignal_zero_noise_normSq {ρ : ℝ} (hρ : ρ ≤ 1) (h x : ℂ) :
    ‖ehBranchSignal ρ h x 0‖ ^ 2 = ehInputPower ρ h x := by
  rw [ehBranchSignal_def, ehInputPower_def, add_zero, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Real.sq_sqrt (sub_nonneg.mpr hρ)]

theorem infoBranchSignal_add_ehBranchSignal_normSq {ρ : ℝ} (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1)
    (h x η : ℂ) :
    ‖infoBranchSignal ρ h x η‖ ^ 2 + ‖ehBranchSignal ρ h x η‖ ^ 2 =
      ‖psSwiptReceived h x η‖ ^ 2 := by
  rw [infoBranchSignal_def, ehBranchSignal_def, psSwiptReceived_def, norm_mul, norm_mul,
    mul_pow, mul_pow, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs, Real.sq_sqrt hρ₀, Real.sq_sqrt (sub_nonneg.mpr hρ₁)]
  ring

/-! ### Fluid-Antenna $J_0$-Bessel Correlation Matrix & Channel Law -/

private noncomputable def faPhaseArg (N : ℕ) (W : ℝ) (i : Fin N) : ℝ :=
  2 * Real.pi * (i : ℝ) * (W / ((N : ℝ) - 1))

private lemma faPhaseArg_sub (N : ℕ) (W : ℝ) (i j : Fin N) :
    faPhaseArg N W i - faPhaseArg N W j =
      2 * Real.pi * ((i : ℝ) - (j : ℝ)) * (W / ((N : ℝ) - 1)) := by
  simp only [faPhaseArg]
  ring

private noncomputable def faSteeringVec (N : ℕ) (W : ℝ) (θ : ℝ) (j : Fin N) : ℂ :=
  Complex.exp (Complex.I * ((faPhaseArg N W j : ℂ) * Real.sin θ))

private lemma continuous_faSteeringVec (N : ℕ) (W : ℝ) (j : Fin N) :
    Continuous (fun θ : ℝ ↦ faSteeringVec N W θ j) := by
  unfold faSteeringVec
  fun_prop

private lemma faSteeringVec_mul_conj_eq (N : ℕ) (W : ℝ) (i j : Fin N) (θ : ℝ) :
    faSteeringVec N W θ i * star (faSteeringVec N W θ j) =
      Complex.exp (Complex.I *
        (((2 * Real.pi * ((i : ℝ) - (j : ℝ)) * (W / ((N : ℝ) - 1)) : ℝ) : ℂ) * Real.sin θ)) := by
  simp only [faSteeringVec, RCLike.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
    Complex.conj_ofReal, ← Complex.exp_add]
  congr 1
  rw [← faPhaseArg_sub]
  push_cast
  ring

private lemma besselJ_zero_ofReal_conj (x : ℝ) :
    starRingEnd ℂ (Complex.besselJ 0 (x : ℂ)) = Complex.besselJ 0 (x : ℂ) := by
  rw [← Int.cast_zero, Complex.besselJ_int_eq_integral 0 (x : ℂ)]
  simp only [Int.cast_zero, zero_mul, sub_zero, map_mul, map_inv₀, Complex.conj_ofReal,
    map_ofNat]
  congr 1
  have hint : IntervalIntegrable
      (fun θ : ℝ ↦ Complex.exp (Complex.I * ((x : ℂ) * Real.sin θ))) volume (-Real.pi) Real.pi :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [← Complex.conjCLE_apply]
  change (Complex.conjCLE : ℂ →L[ℝ] ℂ)
      (∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * ((x : ℂ) * Real.sin θ))) =
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * ((x : ℂ) * Real.sin θ))
  rw [← ContinuousLinearMap.intervalIntegral_comp_comm (Complex.conjCLE : ℂ →L[ℝ] ℂ) hint]
  have hfn : (fun θ : ℝ ↦ (Complex.conjCLE : ℂ →L[ℝ] ℂ)
        (Complex.exp (Complex.I * ((x : ℂ) * Real.sin θ)))) =
      fun θ : ℝ ↦ Complex.exp (Complex.I * ((x : ℂ) * Real.sin (-θ))) := by
    ext θ
    change Complex.conjCLE (Complex.exp (Complex.I * ((x : ℂ) * Real.sin θ))) = _
    simp only [Complex.conjCLE_apply, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Real.sin_neg, Complex.ofReal_neg]
    ring_nf
  rw [hfn, intervalIntegral.integral_comp_neg
    (fun θ : ℝ ↦ Complex.exp (Complex.I * ((x : ℂ) * Real.sin θ)))]
  simp

@[simp]
theorem faCorrelationMatrix_diag (N : ℕ) (W : ℝ) (i : Fin N) :
    faCorrelationMatrix N W i i = 1 := by
  simp [faCorrelationMatrix_apply, Complex.besselJ_zero]

theorem faCorrelationMatrix_symm (N : ℕ) (W : ℝ) (i j : Fin N) :
    faCorrelationMatrix N W i j = faCorrelationMatrix N W j i := by
  rw [faCorrelationMatrix_apply, faCorrelationMatrix_apply]
  have harg :
      ((2 * Real.pi * ((i : ℝ) - (j : ℝ)) * (W / ((N : ℝ) - 1)) : ℝ) : ℂ) =
        -((2 * Real.pi * ((j : ℝ) - (i : ℝ)) * (W / ((N : ℝ) - 1)) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [harg]
  simpa using Complex.besselJ_int_neg 0
    ((2 * Real.pi * ((j : ℝ) - (i : ℝ)) * (W / ((N : ℝ) - 1)) : ℝ) : ℂ)

theorem faCorrelationMatrixReal_eq_re (N : ℕ) (W : ℝ) (i j : Fin N) :
    (faCorrelationMatrixReal N W i j : ℂ) = faCorrelationMatrix N W i j := by
  rw [faCorrelationMatrixReal_apply, faCorrelationMatrix_apply]
  exact Complex.conj_eq_iff_re.mp (besselJ_zero_ofReal_conj _)

theorem faCorrelationMatrix_isHermitian (N : ℕ) (W : ℝ) :
    (faCorrelationMatrix N W).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, RCLike.star_def, ← faCorrelationMatrixReal_eq_re,
    Complex.conj_ofReal]
  rw [faCorrelationMatrixReal_eq_re, faCorrelationMatrixReal_eq_re]
  exact faCorrelationMatrix_symm N W j i

private lemma faCorrelationMatrix_quadForm_eq_integral (N : ℕ) (W : ℝ) (v : Fin N → ℂ) :
    star v ⬝ᵥ (faCorrelationMatrix N W *ᵥ v) =
      (((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        ‖∑ j : Fin N, v j * star (faSteeringVec N W θ j)‖ ^ 2 : ℝ) : ℂ) := by
  have hint_pair : ∀ i j : Fin N, IntervalIntegrable
      (fun θ : ℝ ↦ (star (v i) * v j) * (faSteeringVec N W θ i * star (faSteeringVec N W θ j)))
      volume (-Real.pi) Real.pi := fun i j ↦ by
    have hcont : Continuous
        (fun θ : ℝ ↦ (star (v i) * v j) * (faSteeringVec N W θ i * star (faSteeringVec N W θ j))) :=
      continuous_const.mul
        ((continuous_faSteeringVec N W i).mul (continuous_faSteeringVec N W j).star)
    exact hcont.intervalIntegrable _ _
  have hC : ∀ i j : Fin N,
      star (v i) * (faCorrelationMatrix N W i j * v j) =
        (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
          (star (v i) * v j) * (faSteeringVec N W θ i * star (faSteeringVec N W θ j)) := by
    intro i j
    rw [faCorrelationMatrix_apply, ← Int.cast_zero, Complex.besselJ_int_eq_integral 0]
    simp only [Int.cast_zero, zero_mul, sub_zero]
    have hmul : star (v i) * (((2 * (Real.pi : ℂ))⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I *
          (((2 * Real.pi * ((i : ℝ) - (j : ℝ)) * (W / ((N : ℝ) - 1)) : ℝ) : ℂ) *
            Real.sin θ))) * v j) =
        (2 * (Real.pi : ℂ))⁻¹ * ((star (v i) * v j) * ∫ θ in (-Real.pi)..Real.pi,
          faSteeringVec N W θ i * star (faSteeringVec N W θ j)) := by
      simp only [faSteeringVec_mul_conj_eq]
      ring
    rw [hmul, ← intervalIntegral.integral_const_mul]
  calc
    star v ⬝ᵥ (faCorrelationMatrix N W *ᵥ v)
        = ∑ i : Fin N, ∑ j : Fin N, star (v i) * (faCorrelationMatrix N W i j * v j) := by
          simp [dotProduct, Matrix.mulVec, Finset.mul_sum]
    _ = ∑ i : Fin N, ∑ j : Fin N, (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
          (star (v i) * v j) * (faSteeringVec N W θ i * star (faSteeringVec N W θ j)) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ hC i j
    _ = (2 * (Real.pi : ℂ))⁻¹ * ∑ i : Fin N, ∑ j : Fin N, ∫ θ in (-Real.pi)..Real.pi,
          (star (v i) * v j) * (faSteeringVec N W θ i * star (faSteeringVec N W θ j)) := by
          simp only [← Finset.mul_sum]
    _ = (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
          ∑ i : Fin N, ∑ j : Fin N,
            (star (v i) * v j) * (faSteeringVec N W θ i * star (faSteeringVec N W θ j)) := by
          congr 1
          have hsum1 :
              ∫ θ in (-Real.pi)..Real.pi,
                ∑ i : Fin N, ∑ j : Fin N,
                  (star (v i) * v j) * (faSteeringVec N W θ i * star (faSteeringVec N W θ j)) =
                ∑ i : Fin N, ∫ θ in (-Real.pi)..Real.pi,
                  ∑ j : Fin N,
                    (star (v i) * v j) *
                      (faSteeringVec N W θ i * star (faSteeringVec N W θ j)) :=
            intervalIntegral.integral_finsetSum
              (f := fun i θ ↦ ∑ j : Fin N,
                (star (v i) * v j) * (faSteeringVec N W θ i * star (faSteeringVec N W θ j)))
              fun i _ ↦ by
                have hfn :
                    (fun θ : ℝ ↦ ∑ j : Fin N,
                      (star (v i) * v j) *
                        (faSteeringVec N W θ i * star (faSteeringVec N W θ j))) =
                      ∑ j : Fin N, fun θ : ℝ ↦
                        (star (v i) * v j) *
                          (faSteeringVec N W θ i * star (faSteeringVec N W θ j)) := by
                  ext θ
                  simp
                rw [hfn]
                exact IntervalIntegrable.sum Finset.univ fun j _ ↦ hint_pair i j
          rw [hsum1]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (intervalIntegral.integral_finsetSum
            (f := fun j θ ↦
              (star (v i) * v j) * (faSteeringVec N W θ i * star (faSteeringVec N W θ j)))
            fun j _ ↦ hint_pair i j).symm
    _ = (2 * (Real.pi : ℂ))⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
          ((‖∑ j : Fin N, v j * star (faSteeringVec N W θ j)‖ ^ 2 : ℝ) : ℂ) := by
          congr 2
          ext θ
          have hsq : ((‖∑ j : Fin N, v j * star (faSteeringVec N W θ j)‖ ^ 2 : ℝ) : ℂ) =
              (∑ j : Fin N, v j * star (faSteeringVec N W θ j)) *
                star (∑ i : Fin N, v i * star (faSteeringVec N W θ i)) := by
            rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, RCLike.star_def]
          rw [hsq, star_sum, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [star_mul, star_star]
          ring
    _ = (((2 * Real.pi)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
          ‖∑ j : Fin N, v j * star (faSteeringVec N W θ j)‖ ^ 2 : ℝ) : ℂ) := by
          rw [intervalIntegral.integral_ofReal]
          push_cast
          ring

theorem faCorrelationMatrix_posSemidef (N : ℕ) (W : ℝ) :
    (faCorrelationMatrix N W).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨faCorrelationMatrix_isHermitian N W, fun v ↦ ?_⟩
  rw [faCorrelationMatrix_quadForm_eq_integral]
  refine Complex.zero_le_real.mpr (mul_nonneg (inv_nonneg.mpr (by positivity)) ?_)
  exact intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ _ ↦ sq_nonneg _

theorem faCorrelationMatrixReal_posSemidef (N : ℕ) (W : ℝ) :
    (faCorrelationMatrixReal N W).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    apply Complex.ofReal_injective
    simp only [Matrix.conjTranspose_apply, star_trivial, faCorrelationMatrixReal_eq_re]
    exact faCorrelationMatrix_symm N W j i
  · let vc : Fin N → ℂ := fun i ↦ (v i : ℂ)
    have h0 : (0 : ℂ) ≤ star vc ⬝ᵥ (faCorrelationMatrix N W *ᵥ vc) :=
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp (faCorrelationMatrix_posSemidef N W)).2 vc
    have hre : (star vc ⬝ᵥ (faCorrelationMatrix N W *ᵥ vc)).re =
        star v ⬝ᵥ (faCorrelationMatrixReal N W *ᵥ v) := by
      simp [vc, dotProduct, Matrix.mulVec, ← faCorrelationMatrixReal_eq_re]
    rw [← hre]
    exact Complex.zero_le_real.mp (by
      have him : (star vc ⬝ᵥ (faCorrelationMatrix N W *ᵥ vc)).im = 0 := by
        rw [faCorrelationMatrix_quadForm_eq_integral]
        exact Complex.ofReal_im _
      have heq : (((star vc ⬝ᵥ (faCorrelationMatrix N W *ᵥ vc)).re : ℝ) : ℂ) =
          star vc ⬝ᵥ (faCorrelationMatrix N W *ᵥ vc) :=
        Complex.ext rfl him.symm
      rwa [heq])

theorem map_faChannelVector_stdComplexGaussian (N : ℕ) (W : ℝ) :
    (TauCeti.Probability.properComplexGaussianMeasure (0 : Fin N → ℂ) 1).map
        (faChannelVector N W) =
      faChannelMeasure N W := by
  let S : Matrix (Fin N) (Fin N) ℝ := CFC.sqrt (faCorrelationMatrixReal N W)
  let L : Matrix (Fin N) (Fin N) ℂ := (S.map Complex.ofReal)ᵀ
  have hS_symm : Sᵀ = S := by
    have hH : S.IsHermitian :=
      (Matrix.nonneg_iff_posSemidef.1 (CFC.sqrt_nonneg (faCorrelationMatrixReal N W))).isHermitian
    simpa [S] using hH.eq
  have hfn : faChannelVector N W = fun g : Fin N → ℂ ↦ L *ᵥ g + 0 := by
    ext g n
    simp [faChannelVector_def, L, S, Matrix.mulVec_transpose]
  rw [hfn, TauCeti.Probability.map_affine_properComplexGaussianMeasure 0 Matrix.PosSemidef.one L 0,
    faChannelMeasure_def]
  congr 1
  · ext i
    simp
  · have hLH : Lᴴ = S.map Complex.ofReal := by
      ext i j
      simp [L, Matrix.conjTranspose_apply]
    rw [Matrix.mul_one, hLH]
    have hS_ij : ∀ a b : Fin N, S a b = S b a :=
      fun a b ↦ (congrArg (fun M : Matrix (Fin N) (Fin N) ℝ ↦ M a b) hS_symm).symm
    have hmul : L * S.map Complex.ofReal = (S * Sᵀ).map Complex.ofReal := by
      ext i j
      simp [L, Matrix.mul_apply, hS_ij]
    rw [hmul, (faCorrelationMatrixReal_posSemidef N W).sqrt_mul_transpose_sqrt]
    ext i j
    simp [faCorrelationMatrixReal_eq_re]

private instance isProbabilityMeasure_faChannelMeasure (N : ℕ) (W : ℝ) :
    IsProbabilityMeasure (faChannelMeasure N W) := by
  rw [faChannelMeasure_def]
  infer_instance

theorem map_eval_faChannelMeasure (N : ℕ) (W : ℝ) (n : Fin N) :
    (faChannelMeasure N W).map (fun h : Fin N → ℂ ↦ h n) =
      InformationTheory.complexGaussian1D 0 1 := by
  rw [faChannelMeasure_def, InformationTheory.complexGaussian1D_def]
  have hcomp :
      (fun h : Fin N → ℂ ↦ h n) = (fun z : Unit → ℂ ↦ z ()) ∘ (fun h ↦ h ∘ fun _ : Unit ↦ n) :=
    rfl
  have hmap := Measure.map_map (measurable_pi_apply ())
    (Measurable.of_eval fun _ : Unit ↦ measurable_pi_apply n :
      Measurable (fun h : Fin N → ℂ ↦ h ∘ fun _ : Unit ↦ n))
    (μ := TauCeti.Probability.properComplexGaussianMeasure
      (0 : Fin N → ℂ) (faCorrelationMatrix N W))
  rw [hcomp, ← hmap, TauCeti.Probability.map_comp_properComplexGaussianMeasure 0
    (faCorrelationMatrix_posSemidef N W)]
  congr 2
  ext ⟨⟩ ⟨⟩
  simp

theorem integral_norm_sq_eval_faChannelMeasure (N : ℕ) (W : ℝ) (n : Fin N) :
    ∫ h : Fin N → ℂ, ‖h n‖ ^ 2 ∂(faChannelMeasure N W) = 1 := by
  have hmeas : AEMeasurable (fun h : Fin N → ℂ ↦ h n) (faChannelMeasure N W) :=
    (measurable_pi_apply n).aemeasurable
  have hint : AEStronglyMeasurable (fun z : ℂ ↦ ‖z‖ ^ 2)
      ((faChannelMeasure N W).map (fun h : Fin N → ℂ ↦ h n)) :=
    (by fun_prop : Continuous fun z : ℂ ↦ ‖z‖ ^ 2).aestronglyMeasurable
  rw [← integral_map hmeas hint, map_eval_faChannelMeasure]
  exact InformationTheory.integral_norm_sq_complexGaussian1D zero_le_one

theorem integral_norm_pow_four_eval_faChannelMeasure (N : ℕ) (W : ℝ) (n : Fin N) :
    ∫ h : Fin N → ℂ, ‖h n‖ ^ 4 ∂(faChannelMeasure N W) = 2 := by
  have hmap : (faChannelMeasure N W).map (fun h : Fin N → ℂ ↦ ‖h n‖ ^ 2) =
      expMeasure 1 := by
    rw [faChannelMeasure_def]
    have hsub : (fun h : Fin N → ℂ ↦ ‖h n‖ ^ 2) = fun h ↦ ‖h n - (0 : Fin N → ℂ) n‖ ^ 2 := by
      simp
    rw [hsub, TauCeti.Probability.map_norm_sq_sub_eval_properComplexGaussianMeasure 0
      (faCorrelationMatrix_posSemidef N W) n]
    simp
  have hmeas : AEMeasurable (fun h : Fin N → ℂ ↦ ‖h n‖ ^ 2) (faChannelMeasure N W) :=
    ((measurable_pi_apply n).norm.pow_const 2).aemeasurable
  have hint : AEStronglyMeasurable (fun x : ℝ ↦ x ^ 2)
      ((faChannelMeasure N W).map (fun h : Fin N → ℂ ↦ ‖h n‖ ^ 2)) :=
    (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2).aestronglyMeasurable
  have hpow : (fun h : Fin N → ℂ ↦ ‖h n‖ ^ 4) = fun h ↦ (‖h n‖ ^ 2) ^ 2 := by
    ext h
    ring
  rw [hpow, ← integral_map hmeas hint, hmap,
    TauCeti.Probability.integral_sq_expMeasure zero_lt_one]
  norm_num

theorem integrable_norm_pow_eval_faChannelMeasure (N : ℕ) (W : ℝ) (n : Fin N) (p : ℕ) :
    Integrable (fun h : Fin N → ℂ ↦ ‖h n‖ ^ p) (faChannelMeasure N W) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  · rw [faChannelMeasure_def]
    exact (TauCeti.Probability.memLp_apply_properComplexGaussianMeasure 0
      (faCorrelationMatrix N W) n p (ENNReal.natCast_ne_top p)).integrable_norm_pow hp

/-! ### Port Selection Strategies (Best, Random, Fixed) -/

theorem bestPortGain_nonneg {N : ℕ} (h : Fin N → ℂ) :
    0 ≤ bestPortGain h := by
  rw [bestPortGain_def]
  split_ifs with hN
  · exact le_rfl
  · obtain ⟨n₀⟩ := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hN)
    exact le_trans (norm_nonneg (h n₀))
      (Finset.le_sup' (fun i : Fin N ↦ ‖h i‖) (Finset.mem_univ n₀))

theorem norm_le_bestPortGain {N : ℕ} (h : Fin N → ℂ) (n : Fin N) :
    ‖h n‖ ≤ bestPortGain h := by
  have hN : N ≠ 0 := Nat.ne_of_gt (Fin.pos n)
  rw [bestPortGain_def, dite_eq_right hN]
  exact Finset.le_sup' (fun i : Fin N ↦ ‖h i‖) (Finset.mem_univ n)

theorem sq_norm_le_bestPortGain_sq {N : ℕ} (h : Fin N → ℂ) (n : Fin N) :
    ‖h n‖ ^ 2 ≤ bestPortGain h ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_le_bestPortGain h n) 2

theorem norm_bestPortChannel {N : ℕ} (h : Fin N → ℂ) :
    ‖bestPortChannel h‖ = bestPortGain h := by
  rw [bestPortChannel_def, bestPortGain_def]
  split_ifs with hN
  · simp
  · have : NeZero N := ⟨hN⟩
    have hmax := Classical.choose_spec
      (Finset.exists_max_image Finset.univ (fun i : Fin N ↦ ‖h i‖) Finset.univ_nonempty)
    apply le_antisymm
    · exact Finset.le_sup' (fun i : Fin N ↦ ‖h i‖) (Finset.mem_univ _)
    · exact Finset.sup'_le _ _ fun i _ ↦ hmax.2 i (Finset.mem_univ i)

theorem norm_le_norm_bestPortChannel {N : ℕ} (h : Fin N → ℂ) (n : Fin N) :
    ‖h n‖ ≤ ‖bestPortChannel h‖ := by
  rw [norm_bestPortChannel]
  exact norm_le_bestPortGain h n

theorem integral_fixedPort_sq_le_bestPort {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} (h : Ω → Fin N → ℂ) (f : Fin N)
    (hf : Integrable (fun ω ↦ ‖h ω f‖ ^ 2) μ)
    (hb : Integrable (fun ω ↦ bestPortGain (h ω) ^ 2) μ) :
    (∫ ω, ‖h ω f‖ ^ 2 ∂μ) ≤ ∫ ω, bestPortGain (h ω) ^ 2 ∂μ :=
  integral_mono hf hb (fun ω ↦ sq_norm_le_bestPortGain_sq (h ω) f)

theorem measurable_bestPortGain (N : ℕ) :
    Measurable (bestPortGain (N := N)) := by
  by_cases hN : N = 0
  · subst hN
    have hfn : (bestPortGain (N := 0)) = fun _ ↦ 0 := funext fun h ↦ by simp [bestPortGain_def]
    rw [hfn]
    exact measurable_const
  · have hfn : (bestPortGain (N := N)) = Finset.univ.sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hN)))
        (fun n : Fin N ↦ fun h : Fin N → ℂ ↦ ‖h n‖) := by
      ext h
      rw [bestPortGain_def, dite_eq_right hN, Finset.sup'_apply]
    rw [hfn]
    exact Finset.measurable_sup' _ fun n _ ↦ (measurable_pi_apply n).norm

private noncomputable def argmaxPortSet {N : ℕ} (h : Fin N → ℂ) : Finset (Fin N) :=
  Finset.univ.filter (fun i : Fin N ↦ ∀ j : Fin N, ‖h j‖ ≤ ‖h i‖)

private lemma measurable_argmaxPortSet (N : ℕ) :
    Measurable (argmaxPortSet (N := N)) := by
  refine measurable_to_countable' fun S ↦ ?_
  have hpre : argmaxPortSet ⁻¹' {S} =
      (⋂ i ∈ S, ⋂ j : Fin N, {h : Fin N → ℂ | ‖h j‖ ≤ ‖h i‖}) ∩
        (⋂ i ∈ Finset.univ \ S, ⋃ j : Fin N, {h : Fin N → ℂ | ‖h i‖ < ‖h j‖}) := by
    ext h
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.ext_iff, argmaxPortSet,
      Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, Finset.mem_sdiff, Set.mem_iUnion]
    constructor
    · intro hS
      exact ⟨fun i hi j ↦ (hS i).mpr hi j,
        fun i hi ↦ by simpa only [not_le] using not_forall.mp (mt (hS i).mp hi)⟩
    · intro ⟨h1, h2⟩ i
      constructor
      · intro hall
        by_contra hni
        obtain ⟨j, hj⟩ := h2 i hni
        exact absurd (hall j) (not_le.mpr hj)
      · exact fun hi ↦ h1 i hi
  rw [hpre]
  refine MeasurableSet.inter ?_ ?_
  · refine MeasurableSet.biInter (Finset.countable_toSet S) fun i _ ↦ ?_
    refine MeasurableSet.iInter fun j ↦ ?_
    exact measurableSet_le (measurable_pi_apply j).norm (measurable_pi_apply i).norm
  · refine MeasurableSet.biInter (Finset.countable_toSet _) fun i _ ↦ ?_
    refine MeasurableSet.iUnion fun j ↦ ?_
    exact measurableSet_lt (measurable_pi_apply i).norm (measurable_pi_apply j).norm

private lemma measurable_bestPortIndex (N : ℕ) [NeZero N] :
    Measurable (bestPortIndex (N := N)) := by
  classical
  have hfac : ∀ h₁ h₂ : Fin N → ℂ,
      argmaxPortSet h₁ = argmaxPortSet h₂ → bestPortIndex h₁ = bestPortIndex h₂ := by
    intro h₁ h₂ hS
    have hpred : (fun i : Fin N ↦ i ∈ Finset.univ ∧ ∀ j ∈ Finset.univ, ‖h₁ j‖ ≤ ‖h₁ i‖) =
        (fun i : Fin N ↦ i ∈ Finset.univ ∧ ∀ j ∈ Finset.univ, ‖h₂ j‖ ≤ ‖h₂ i‖) := by
      ext i
      have hi : i ∈ argmaxPortSet h₁ ↔ i ∈ argmaxPortSet h₂ := by rw [hS]
      simpa [argmaxPortSet] using hi
    simp only [bestPortIndex_def, hpred]
  refine measurable_to_countable' fun k ↦ ?_
  have hpre : bestPortIndex ⁻¹' {k} =
      ⋃ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦
        ∃ h : Fin N → ℂ, argmaxPortSet h = S ∧ bestPortIndex h = k),
        argmaxPortSet ⁻¹' {S} := by
    ext h
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop]
    constructor
    · intro hk
      exact ⟨argmaxPortSet h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨h, rfl, hk⟩⟩, rfl⟩
    · rintro ⟨S, hmem, hS⟩
      obtain ⟨_, ⟨h', hS', hk'⟩⟩ := Finset.mem_filter.mp hmem
      rw [← hk']
      exact hfac h h' (hS.trans hS'.symm)
  rw [hpre]
  exact MeasurableSet.biUnion (Set.toFinite _).countable fun S _ ↦
    measurable_argmaxPortSet N (measurableSet_singleton S)

theorem measurable_bestPortChannel (N : ℕ) :
    Measurable (bestPortChannel (N := N)) := by
  by_cases hN : N = 0
  · subst hN
    have hfn : (bestPortChannel (N := 0)) = fun _ ↦ 0 :=
      funext fun h ↦ by simp [bestPortChannel_def]
    rw [hfn]
    exact measurable_const
  · have : NeZero N := ⟨hN⟩
    have hfn : (bestPortChannel (N := N)) = fun h : Fin N → ℂ ↦
        ∑ k : Fin N, (if bestPortIndex h = k then (1 : ℂ) else 0) * h k := by
      ext h
      rw [bestPortChannel_def, dite_eq_right hN]
      simp
    rw [hfn]
    refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
    refine Measurable.mul ?_ (measurable_pi_apply k)
    exact Measurable.ite (measurable_bestPortIndex N (measurableSet_singleton k))
      measurable_const measurable_const

theorem integrable_norm_pow_bestPortChannel_faChannelMeasure (N : ℕ) (W : ℝ) (p : ℕ) :
    Integrable (fun h : Fin N → ℂ ↦ ‖bestPortChannel h‖ ^ p) (faChannelMeasure N W) := by
  by_cases hN : N = 0
  · subst hN
    simp [bestPortChannel_def]
  · have : NeZero N := ⟨hN⟩
    have hdom : Integrable (fun h : Fin N → ℂ ↦ ∑ n : Fin N, ‖h n‖ ^ p) (faChannelMeasure N W) :=
      integrable_finsetSum Finset.univ fun n _ ↦
        integrable_norm_pow_eval_faChannelMeasure N W n p
    refine hdom.mono' ((measurable_bestPortChannel N).norm.pow_const p).aestronglyMeasurable
      (Filter.Eventually.of_forall fun h ↦ ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) p), bestPortChannel_def, dite_eq_right hN]
    exact Finset.single_le_sum (fun n _ ↦ pow_nonneg (norm_nonneg _) p) (Finset.mem_univ _)

theorem integral_fixedPort_sq_le_bestPort_faChannel {N : ℕ} (W : ℝ) (f : Fin N) :
    (∫ h : Fin N → ℂ, ‖h f‖ ^ 2 ∂(faChannelMeasure N W)) ≤
      ∫ h : Fin N → ℂ, ‖bestPortChannel h‖ ^ 2 ∂(faChannelMeasure N W) := by
  have heq : (fun h : Fin N → ℂ ↦ ‖bestPortChannel h‖ ^ 2) = fun h ↦ bestPortGain h ^ 2 := by
    ext h
    rw [norm_bestPortChannel]
  rw [heq]
  exact integral_fixedPort_sq_le_bestPort (faChannelMeasure N W) (fun h ↦ h) f
    (integrable_norm_pow_eval_faChannelMeasure N W f 2)
    (by
      rw [← heq]
      exact integrable_norm_pow_bestPortChannel_faChannelMeasure N W 2)

private lemma isProbabilityMeasure_randomPortMeasure (N : ℕ) [NeZero N] :
    IsProbabilityMeasure (randomPortMeasure N) := by
  refine ⟨?_⟩
  rw [randomPortMeasure_def, Measure.uniformOfFinset_apply]
  simp only [Set.mem_univ, Finset.filter_true, Finset.card_univ, Fintype.card_fin]
  exact ENNReal.div_self (Nat.cast_ne_zero.mpr (NeZero.ne N)) (ENNReal.natCast_ne_top N)

private lemma integral_randomPortMeasure (N : ℕ) [NeZero N] (g : Fin N → ℝ) :
    ∫ n : Fin N, g n ∂(randomPortMeasure N) = (N : ℝ)⁻¹ * ∑ n : Fin N, g n := by
  have : IsProbabilityMeasure (randomPortMeasure N) := isProbabilityMeasure_randomPortMeasure N
  rw [integral_fintype Integrable.of_finite]
  simp only [randomPortMeasure_def, Measure.real, Measure.uniformOfFinset_apply_singleton_of_mem
    (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, ← Finset.mul_sum]

theorem integral_randomPort_sq_le_bestPort {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {N : ℕ} [NeZero N] (h : Ω → Fin N → ℂ)
    (hf : ∀ n : Fin N, Integrable (fun ω ↦ ‖h ω n‖ ^ 2) μ)
    (hb : Integrable (fun ω ↦ bestPortGain (h ω) ^ 2) μ) :
    (∫ ω, ∫ n : Fin N, ‖h ω n‖ ^ 2 ∂(randomPortMeasure N) ∂μ) ≤
      ∫ ω, bestPortGain (h ω) ^ 2 ∂μ := by
  have hrewrite : (fun ω ↦ ∫ n : Fin N, ‖h ω n‖ ^ 2 ∂(randomPortMeasure N)) =
      fun ω ↦ (N : ℝ)⁻¹ * ∑ n : Fin N, ‖h ω n‖ ^ 2 := by
    ext ω
    exact integral_randomPortMeasure N (fun n ↦ ‖h ω n‖ ^ 2)
  rw [hrewrite]
  have hint : Integrable (fun ω ↦ (N : ℝ)⁻¹ * ∑ n : Fin N, ‖h ω n‖ ^ 2) μ :=
    (integrable_finsetSum Finset.univ fun n _ ↦ hf n).const_mul _
  refine integral_mono hint hb fun ω ↦ ?_
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hsum : ∑ n : Fin N, ‖h ω n‖ ^ 2 ≤ (N : ℝ) * bestPortGain (h ω) ^ 2 := by
    calc
      ∑ n : Fin N, ‖h ω n‖ ^ 2 ≤ ∑ _n : Fin N, bestPortGain (h ω) ^ 2 :=
        Finset.sum_le_sum fun n _ ↦ sq_norm_le_bestPortGain_sq (h ω) n
      _ = (N : ℝ) * bestPortGain (h ω) ^ 2 := by simp
  calc
    (N : ℝ)⁻¹ * ∑ n : Fin N, ‖h ω n‖ ^ 2 ≤ (N : ℝ)⁻¹ * ((N : ℝ) * bestPortGain (h ω) ^ 2) :=
      mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (le_of_lt hNpos))
    _ = bestPortGain (h ω) ^ 2 := by
      rw [← mul_assoc, inv_mul_cancel₀ (ne_of_gt hNpos), one_mul]

theorem integral_randomPort_sq_le_bestPort_faChannel {N : ℕ} [NeZero N] (W : ℝ) :
    (∫ h : Fin N → ℂ, ∫ n : Fin N, ‖h n‖ ^ 2 ∂(randomPortMeasure N) ∂(faChannelMeasure N W)) ≤
      ∫ h : Fin N → ℂ, ‖bestPortChannel h‖ ^ 2 ∂(faChannelMeasure N W) := by
  have heq : (fun h : Fin N → ℂ ↦ ‖bestPortChannel h‖ ^ 2) = fun h ↦ bestPortGain h ^ 2 := by
    ext h
    rw [norm_bestPortChannel]
  rw [heq]
  exact integral_randomPort_sq_le_bestPort (faChannelMeasure N W) (fun h ↦ h)
    (fun n ↦ integrable_norm_pow_eval_faChannelMeasure N W n 2)
    (by
      rw [← heq]
      exact integrable_norm_pow_bestPortChannel_faChannelMeasure N W 2)

theorem integral_randomPort_eq_fixedPort_faChannel (N : ℕ) [NeZero N] (W : ℝ) (f : Fin N)
    (φ : ℂ → ℝ) (hφ_int : Integrable φ (InformationTheory.complexGaussian1D 0 1)) :
    (∫ h : Fin N → ℂ, ∫ n : Fin N, φ (h n) ∂(randomPortMeasure N) ∂(faChannelMeasure N W)) =
      ∫ h : Fin N → ℂ, φ (h f) ∂(faChannelMeasure N W) := by
  have hrewrite : (fun h : Fin N → ℂ ↦ ∫ n : Fin N, φ (h n) ∂(randomPortMeasure N)) =
      fun h : Fin N → ℂ ↦ (N : ℝ)⁻¹ * ∑ n : Fin N, φ (h n) := by
    ext h
    exact integral_randomPortMeasure N (fun n ↦ φ (h n))
  rw [hrewrite]
  have hInt_n : ∀ n : Fin N, Integrable (fun h : Fin N → ℂ ↦ φ (h n)) (faChannelMeasure N W) := by
    intro n
    have hφ_map : Integrable φ ((faChannelMeasure N W).map (fun h : Fin N → ℂ ↦ h n)) := by
      rwa [map_eval_faChannelMeasure]
    exact (integrable_map_measure hφ_map.aestronglyMeasurable
      (measurable_pi_apply n).aemeasurable).mp hφ_map
  have heq_n : ∀ n : Fin N, ∫ h : Fin N → ℂ, φ (h n) ∂(faChannelMeasure N W) =
      ∫ z : ℂ, φ z ∂(InformationTheory.complexGaussian1D 0 1) := by
    intro n
    rw [← map_eval_faChannelMeasure N W n]
    exact (integral_map (measurable_pi_apply n).aemeasurable
      (by rw [map_eval_faChannelMeasure]; exact hφ_int.aestronglyMeasurable)).symm
  rw [integral_const_mul, integral_finsetSum Finset.univ fun n _ ↦ hInt_n n]
  simp only [heq_n, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [← mul_assoc, inv_mul_cancel₀ hNne, one_mul]

end Papers.arxiv_2509_07610
