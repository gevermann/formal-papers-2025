module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, "Solvability of some
   integro-differential equations with the bi-Laplacian and transport", arXiv:2509.11515,
   https://arxiv.org/abs/2509.11515, DOI: https://doi.org/10.1007/s44007-026-00194-0. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2509_11515/README.md.
-/

public import Papers.arxiv_2509_11515.Defs
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.OpenPos
import Papers.arxiv_2509_11515.AppendixRealLine
import Papers.arxiv_2509_11515.RealLineFourier
import Papers.arxiv_2509_11515.WholeRealLine

/-!
# Concrete Whole-Line Kernels, Sharpness, and Stationary Solutions

Concrete Gaussian kernels, $L^1(\mathbb{R})$ kernel approximations, and state-dependent
Carathéodory-Lipschitz nonlinearities on $\Omega = \mathbb{R}$ (`arXiv:2509.11515`, under standard
Lean axioms).

## Main declarations

* `Papers.arxiv_2509_11515.integrable_realLineGaussianKernel`,
  `Papers.arxiv_2509_11515.integrable_mul_realLineGaussianKernel`,
  `Papers.arxiv_2509_11515.not_hasRealLineZeroMean_realLineGaussianKernel`,
  `Papers.arxiv_2509_11515.realLineMultiplierNorm_gaussian_zero_eq_top`: critical multiplier
  blow-up $N_{0,1}(e^{-x^2}) = \infty$ when zero mean fails.
* `Papers.arxiv_2509_11515.realLineGaussianKernel`,
  `Papers.arxiv_2509_11515.realLineGaussianKernelSeq`,
  `Papers.arxiv_2509_11515.realLineOddGaussianKernel`,
  `Papers.arxiv_2509_11515.realLineOddGaussianKernelSeq`,
  `Papers.arxiv_2509_11515.realLineExampleNonlinearity`: concrete kernels and state-dependent
  nonlinearity $F_\delta(u, x) = \delta \sin u + e^{-x^2}$.
* `Papers.arxiv_2509_11515.existsUnique_nonzero_solvesRealLineEquation_pos_example`,
  `Papers.arxiv_2509_11515.existsUnique_and_tendsto_nonzero_solvesRealLineEquation_pos_example`,
  `Papers.arxiv_2509_11515.existsUnique_nonzero_solvesRealLineEquation_zero_example`, and
  `existsUnique_and_tendsto_nonzero_solvesRealLineEquation_zero_example`:
  concrete nonzero whole-line solutions and $H^4(\mathbb{R})$ sequence approximations in the
  noncritical ($a = 1, b = 1$) and critical ($a = 0, b = 1$) regimes.

## Source correspondence

* Lemma A1(b) (`nfnldbi.tex:1116-1200`): `realLineMultiplierNorm_gaussian_zero_eq_top`.
* Theorems 1 and 2 (`nfnldbi.tex:324-439`):
  `existsUnique_nonzero_solvesRealLineEquation_pos_example`,
  `existsUnique_and_tendsto_nonzero_solvesRealLineEquation_pos_example`,
  `existsUnique_nonzero_solvesRealLineEquation_zero_example`,
  `existsUnique_and_tendsto_nonzero_solvesRealLineEquation_zero_example`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_11515

open MeasureTheory Filter Topology Set TauCeti
open scoped ENNReal NNReal

/-! ### Section 1: Concrete Kernels, Nonlinearity, and Critical Multiplier Sharpness -/

/-- Even Gaussian kernel $G(x) = e^{-x^2}$ on $\mathbb{R}$. -/
def realLineGaussianKernel (x : ℝ) : ℝ := Real.exp (-(x ^ 2))

theorem realLineGaussianKernel_def :
    realLineGaussianKernel = fun x : ℝ ↦ Real.exp (-(x ^ 2)) := by rfl

@[simp] theorem realLineGaussianKernel_apply (x : ℝ) :
    realLineGaussianKernel x = Real.exp (-(x ^ 2)) := by rfl

/-- Approximating Gaussian kernel sequence $G_m(x) = (1 + (m + 2)^{-1}) e^{-x^2}$. -/
def realLineGaussianKernelSeq (m : ℕ) (x : ℝ) : ℝ :=
  (1 + ((m : ℝ) + 2)⁻¹) * Real.exp (-(x ^ 2))

theorem realLineGaussianKernelSeq_def (m : ℕ) :
    realLineGaussianKernelSeq m =
      fun x : ℝ ↦ (1 + ((m : ℝ) + 2)⁻¹) * Real.exp (-(x ^ 2)) := by rfl

@[simp] theorem realLineGaussianKernelSeq_apply (m : ℕ) (x : ℝ) :
    realLineGaussianKernelSeq m x = (1 + ((m : ℝ) + 2)⁻¹) * Real.exp (-(x ^ 2)) := by rfl

/-- Odd zero-mean Gaussian kernel $G_0(x) = x e^{-x^2}$ on $\mathbb{R}$. -/
def realLineOddGaussianKernel (x : ℝ) : ℝ := x * Real.exp (-(x ^ 2))

theorem realLineOddGaussianKernel_def :
    realLineOddGaussianKernel = fun x : ℝ ↦ x * Real.exp (-(x ^ 2)) := by rfl

@[simp] theorem realLineOddGaussianKernel_apply (x : ℝ) :
    realLineOddGaussianKernel x = x * Real.exp (-(x ^ 2)) := by rfl

/-- Approximating odd zero-mean kernel sequence $G_{0,m}(x) = (1 + (m + 2)^{-1}) x e^{-x^2}$. -/
def realLineOddGaussianKernelSeq (m : ℕ) (x : ℝ) : ℝ :=
  (1 + ((m : ℝ) + 2)⁻¹) * (x * Real.exp (-(x ^ 2)))

theorem realLineOddGaussianKernelSeq_def (m : ℕ) :
    realLineOddGaussianKernelSeq m =
      fun x : ℝ ↦ (1 + ((m : ℝ) + 2)⁻¹) * (x * Real.exp (-(x ^ 2))) := by rfl

@[simp] theorem realLineOddGaussianKernelSeq_apply (m : ℕ) (x : ℝ) :
    realLineOddGaussianKernelSeq m x = (1 + ((m : ℝ) + 2)⁻¹) * (x * Real.exp (-(x ^ 2))) := by rfl

/-- State-dependent Carathéodory-Lipschitz nonlinearity
$F_\delta(u, x) = \delta \sin u + e^{-x^2}$. -/
def realLineExampleNonlinearity (δ u x : ℝ) : ℝ := δ * Real.sin u + Real.exp (-(x ^ 2))

theorem realLineExampleNonlinearity_def (δ : ℝ) :
    realLineExampleNonlinearity δ = fun u x : ℝ ↦ δ * Real.sin u + Real.exp (-(x ^ 2)) := by rfl

@[simp] theorem realLineExampleNonlinearity_apply (δ u x : ℝ) :
    realLineExampleNonlinearity δ u x = δ * Real.sin u + Real.exp (-(x ^ 2)) := by rfl

private theorem abs_mul_exp_neg_sq_le (x : ℝ) :
    |x| * Real.exp (-(x ^ 2)) ≤ Real.exp (-(1 / 2) * x ^ 2) := by
  have hsq : |x| ^ 2 ≤ Real.exp (x ^ 2 / 2) ^ 2 := by
    rw [sq_abs, sq (Real.exp _), ← Real.exp_add, add_halves]
    linarith [Real.add_one_le_exp (x ^ 2)]
  exact (mul_le_mul_of_nonneg_right ((sq_le_sq₀ (abs_nonneg x) (Real.exp_nonneg _)).mp hsq)
    (Real.exp_nonneg _)).trans_eq (by rw [← Real.exp_add]; congr 1; ring)

private theorem sq_mul_exp_neg_sq_le (x : ℝ) :
    x ^ 2 * Real.exp (-(x ^ 2)) ≤ 2 * Real.exp (-(1 / 2) * x ^ 2) := by
  have hx2 : x ^ 2 ≤ 2 * Real.exp (x ^ 2 / 2) := by linarith [Real.add_one_le_exp (x ^ 2 / 2)]
  exact (mul_le_mul_of_nonneg_right hx2 (Real.exp_nonneg _)).trans_eq
    (by rw [mul_assoc, ← Real.exp_add]; congr 2; ring)

/-- The Gaussian kernel $G(x) = e^{-x^2}$ belongs to $L^1(\mathbb{R})$. -/
theorem integrable_realLineGaussianKernel : Integrable realLineGaussianKernel volume := by
  simpa only [realLineGaussianKernel_def, neg_one_mul] using integrable_exp_neg_mul_sq zero_lt_one

/-- The first moment $x G(x) = x e^{-x^2}$ belongs to $L^1(\mathbb{R})$. -/
theorem integrable_mul_realLineGaussianKernel :
    Integrable (fun x : ℝ ↦ x * realLineGaussianKernel x) volume := by
  refine (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).mono'
    (Continuous.aestronglyMeasurable (by rw [realLineGaussianKernel_def]; fun_prop))
    (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, realLineGaussianKernel_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact abs_mul_exp_neg_sq_le x

private theorem integrable_sq_mul_realLineGaussian :
    Integrable (fun x : ℝ ↦ x ^ 2 * Real.exp (-(x ^ 2))) volume := by
  refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul 2).mono'
    (Continuous.aestronglyMeasurable (by fun_prop)) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact sq_mul_exp_neg_sq_le x

/-- The Gaussian kernel $G(x) = e^{-x^2}$ does not have zero mean on $\mathbb{R}$. -/
theorem not_hasRealLineZeroMean_realLineGaussianKernel :
    ¬ HasRealLineZeroMean realLineGaussianKernel := by
  rw [hasRealLineZeroMean_iff, realLineGaussianKernel_def,
    show (∫ x : ℝ, Real.exp (-(x ^ 2))) = Real.sqrt Real.pi by
      simpa only [neg_one_mul, div_one] using integral_gaussian (1 : ℝ)]
  exact (Real.sqrt_pos.mpr Real.pi_pos).ne'

/-- Necessity of zero mean for critical multiplier finiteness: although $G(x) = e^{-x^2}$
satisfies $G, x G \in L^1(\mathbb{R})$, failure of zero mean forces $N_{0,1} = \infty$. -/
theorem realLineMultiplierNorm_gaussian_zero_eq_top :
    realLineMultiplierNorm (fun x : ℝ ↦ Real.exp (-(x ^ 2))) 0 1 = ⊤ := by
  rw [← realLineGaussianKernel_def]
  by_contra hne
  exact not_hasRealLineZeroMean_realLineGaussianKernel
    ((realLineMultiplierNorm_zero_lt_top_iff integrable_realLineGaussianKernel
      integrable_mul_realLineGaussianKernel one_ne_zero).mp (lt_top_iff_ne_top.mpr hne))

/-- The odd Gaussian kernel $G_0(x) = x e^{-x^2}$ belongs to $L^1(\mathbb{R})$. -/
theorem integrable_realLineOddGaussianKernel : Integrable realLineOddGaussianKernel volume :=
  integrable_mul_realLineGaussianKernel

/-- The first moment $x G_0(x) = x^2 e^{-x^2}$ belongs to $L^1(\mathbb{R})$. -/
theorem integrable_mul_realLineOddGaussianKernel :
    Integrable (fun x : ℝ ↦ x * realLineOddGaussianKernel x) volume := by
  simpa only [realLineOddGaussianKernel_apply, ← mul_assoc, ← sq] using
    integrable_sq_mul_realLineGaussian

/-- The odd Gaussian kernel $G_0(x) = x e^{-x^2}$ has zero mean on $\mathbb{R}$. -/
theorem hasRealLineZeroMean_realLineOddGaussianKernel :
    HasRealLineZeroMean realLineOddGaussianKernel := by
  rw [hasRealLineZeroMean_iff]
  have hneg := integral_neg_eq_self realLineOddGaussianKernel volume
  have hodd : (fun x : ℝ ↦ realLineOddGaussianKernel (-x)) =
      fun x : ℝ ↦ -realLineOddGaussianKernel x := by ext x; simp [realLineOddGaussianKernel_apply]
  rw [hodd, integral_neg] at hneg; linarith

private theorem memLp_two_realLineGaussianKernel : MemLp realLineGaussianKernel 2 volume := by
  rw [memLp_two_iff_integrable_sq
    (Continuous.aestronglyMeasurable (by rw [realLineGaussianKernel_def]; fun_prop))]
  have heq : (fun x : ℝ ↦ realLineGaussianKernel x ^ 2) = fun x : ℝ ↦ Real.exp (-2 * x ^ 2) := by
    ext x; rw [realLineGaussianKernel_apply, sq, ← Real.exp_add]; congr 1; ring
  rw [heq]; exact integrable_exp_neg_mul_sq (by norm_num)

/-- For $\delta > 0$, $F_\delta(u, x) = \delta \sin u + e^{-x^2}$ satisfies
`IsCaratheodoryLipschitz` on $\mathbb{R}$ with growth and Lipschitz constant $\delta$. -/
theorem isCaratheodoryLipschitz_realLineExampleNonlinearity {δ : ℝ} (hδ : 0 < δ) :
    IsCaratheodoryLipschitz (volume : Measure ℝ) (realLineExampleNonlinearity δ) δ
      realLineGaussianKernel δ := by
  rw [isCaratheodoryLipschitz_iff]
  refine ⟨fun u ↦ Continuous.aestronglyMeasurable (by
      change Continuous fun x : ℝ ↦ δ * Real.sin u + Real.exp (-(x ^ 2)); fun_prop),
    fun x ↦ by change Continuous fun u : ℝ ↦ δ * Real.sin u + Real.exp (-(x ^ 2)); fun_prop,
    hδ, fun _ ↦ (Real.exp_pos _).le, memLp_two_realLineGaussianKernel,
    fun u x ↦ ?_, hδ, fun u₁ u₂ x ↦ ?_⟩
  · rw [realLineExampleNonlinearity_apply, realLineGaussianKernel_apply]
    exact (abs_add_le _ _).trans (by
      rw [abs_mul, abs_of_pos hδ, abs_of_pos (Real.exp_pos _)]
      exact add_le_add_left (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hδ.le) _)
  · rw [realLineExampleNonlinearity_apply, realLineExampleNonlinearity_apply,
      show δ * Real.sin u₁ + Real.exp (-(x ^ 2)) - (δ * Real.sin u₂ + Real.exp (-(x ^ 2))) =
        δ * (Real.sin u₁ - Real.sin u₂) by ring, abs_mul, abs_of_pos hδ]
    exact mul_le_mul_of_nonneg_left (Real.abs_sin_sub_sin_le u₁ u₂) hδ.le

/-! ### Section 2: Scaling, Multiplier Bounds, and Fourier Support Helpers -/

private def scaleFactor (m : ℕ) : ℝ := 1 + ((m : ℝ) + 2)⁻¹

private theorem scaleFactor_pos (m : ℕ) : 0 < scaleFactor m := by unfold scaleFactor; positivity

private theorem scaleFactor_le_two (m : ℕ) : scaleFactor m ≤ 2 := by
  unfold scaleFactor
  linarith [inv_anti₀ (by norm_num : (0 : ℝ) < 2)
    (by linarith [Nat.cast_nonneg (α := ℝ) m] : (2 : ℝ) ≤ (m : ℝ) + 2)]

private theorem tendsto_scaleFactor_sub_L1 {H : ℝ → ℝ} (hH : Integrable H volume) :
    Tendsto (fun m : ℕ ↦ eLpNorm (fun x : ℝ ↦ scaleFactor m * H x - H x) 1 volume)
      atTop (nhds 0) := by
  have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right atTop 2 tendsto_natCast_atTop_atTop)
  have hmul : Tendsto
      (fun m : ℕ ↦ ENNReal.ofReal (((m : ℝ) + 2)⁻¹) * eLpNorm H 1 volume) atTop (nhds 0) := by
    simpa only [ENNReal.ofReal_zero, zero_mul] using
      ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hinv)
        (Or.inr (memLp_one_iff_integrable.mpr hH).eLpNorm_lt_top.ne)
  refine hmul.congr fun m ↦ ?_
  have heq : (fun x : ℝ ↦ scaleFactor m * H x - H x) = (((m : ℝ) + 2)⁻¹ : ℝ) • H := by
    ext x; simp [scaleFactor]; ring
  rw [heq, eLpNorm_const_smul, ← ofReal_norm, Real.norm_of_nonneg (by positivity)]

private theorem realFourierTransform_const_mul (c : ℝ) (H : ℝ → ℝ) (p : ℝ) :
    realFourierTransform (fun x : ℝ ↦ c * H x) p = (c : ℂ) * realFourierTransform H p := by
  rw [realFourierTransform_apply, realFourierTransform_apply, Complex.real_smul,
    Complex.real_smul]
  have heq : (fun x : ℝ ↦ Complex.exp (-(Complex.I * (p : ℂ) * (x : ℂ))) * ((c * H x : ℝ) : ℂ)) =
      fun x : ℝ ↦ (c : ℂ) * (Complex.exp (-(Complex.I * (p : ℂ) * (x : ℂ))) * (H x : ℂ)) := by
    ext x; push_cast; ring
  rw [heq, integral_const_mul]; ring

private theorem realLineMultiplierNorm_const_mul {c : ℝ} (hc : 0 ≤ c) (H : ℝ → ℝ) (a b : ℝ) :
    realLineMultiplierNorm (fun x : ℝ ↦ c * H x) a b =
      ENNReal.ofReal c * realLineMultiplierNorm H a b := by
  rw [realLineMultiplierNorm_def, realLineMultiplierNorm_def]
  have heq0 : (fun p : ℝ ↦ realFourierTransform (fun x : ℝ ↦ c * H x) p / realLineSymbol a b p) =
      (c : ℂ) • (fun p : ℝ ↦ realFourierTransform H p / realLineSymbol a b p) := by
    ext p; rw [Pi.smul_apply, smul_eq_mul, realFourierTransform_const_mul, mul_div_assoc]
  have heq4 : (fun p : ℝ ↦
        (p : ℂ) ^ 4 * realFourierTransform (fun x : ℝ ↦ c * H x) p / realLineSymbol a b p) =
      (c : ℂ) • (fun p : ℝ ↦ (p : ℂ) ^ 4 * realFourierTransform H p / realLineSymbol a b p) := by
    ext p; rw [Pi.smul_apply, smul_eq_mul, realFourierTransform_const_mul]; ring
  rw [heq0, heq4, eLpNorm_const_smul, eLpNorm_const_smul, ← ofReal_norm, Complex.norm_real,
    Real.norm_of_nonneg hc]
  rcases le_total
    (eLpNorm (fun p : ℝ ↦ realFourierTransform H p / realLineSymbol a b p) ⊤ volume)
    (eLpNorm (fun p : ℝ ↦ (p : ℂ) ^ 4 * realFourierTransform H p / realLineSymbol a b p)
      ⊤ volume) with hxy | hyx
  · rw [max_eq_right hxy, max_eq_right (by gcongr)]
  · rw [max_eq_left hyx, max_eq_left (by gcongr)]

private theorem realLineMultiplierNorm_le_of_pointwise {H : ℝ → ℝ} (hH : Integrable H volume)
    (a b : ℝ) {C : ℝ} (h0 : ∀ p : ℝ, ‖realFourierTransform H p / realLineSymbol a b p‖ ≤ C)
    (h4 : ∀ p : ℝ, ‖(p : ℂ) ^ 4 * realFourierTransform H p / realLineSymbol a b p‖ ≤ C) :
    realLineMultiplierNorm H a b ≤ ENNReal.ofReal C := by
  have hm0 : AEStronglyMeasurable
      (fun p : ℝ ↦ realFourierTransform H p / realLineSymbol a b p) volume :=
    (continuous_realFourierTransform hH).aestronglyMeasurable.div₀
      (continuous_realLineSymbol a b).aestronglyMeasurable
  have hm4 : AEStronglyMeasurable
      (fun p : ℝ ↦ (p : ℂ) ^ 4 * realFourierTransform H p / realLineSymbol a b p) volume :=
    (((by fun_prop : Continuous fun p : ℝ ↦ (p : ℂ) ^ 4).aestronglyMeasurable).mul
      (continuous_realFourierTransform hH).aestronglyMeasurable).div₀
      (continuous_realLineSymbol a b).aestronglyMeasurable
  rw [realLineMultiplierNorm_def, eLpNorm_exponent_top hm0, eLpNorm_exponent_top hm4]
  exact max_le (eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall h0))
    (eLpNormEssSup_le_of_ae_bound (Filter.Eventually.of_forall h4))

private theorem sqrt_pi_le_two : Real.sqrt Real.pi ≤ 2 :=
  Real.sqrt_le_iff.mpr ⟨by norm_num, Real.pi_le_four.trans_eq (by norm_num)⟩

private theorem support_inter_volume_ne_zero {δ : ℝ} (hδ : 0 < δ) {H : ℝ → ℝ}
    {U : Set ℝ} (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_sub : ∀ p ∈ U,
      realFourierTransform realLineGaussianKernel p ≠ 0 ∧ realFourierTransform H p ≠ 0) :
    volume (Function.support (realPlancherelTransform
        ((memLp_zero_of_caratheodoryLipschitz
          (isCaratheodoryLipschitz_realLineExampleNonlinearity hδ)).toLp
          (fun x ↦ realLineExampleNonlinearity δ 0 x))) ∩
      Function.support (realFourierTransform H)) ≠ 0 := by
  have hf0_eq : (fun x : ℝ ↦ realLineExampleNonlinearity δ 0 x) = realLineGaussianKernel := by
    ext x; simp [realLineExampleNonlinearity_apply, realLineGaussianKernel_apply]
  set hmem := memLp_zero_of_caratheodoryLipschitz
    (isCaratheodoryLipschitz_realLineExampleNonlinearity hδ)
  rw [Lp.ext_iff.mpr (hmem.coeFn_toLp.trans
    ((Filter.EventuallyEq.of_eq hf0_eq).trans memLp_two_realLineGaussianKernel.coeFn_toLp.symm))]
  set g := realPlancherelTransform (memLp_two_realLineGaussianKernel.toLp realLineGaussianKernel)
  have hae := coeFn_realPlancherelTransform_of_integrable integrable_realLineGaussianKernel
    memLp_two_realLineGaussianKernel
  let N : Set ℝ := {p : ℝ | ¬ (g : ℝ → ℂ) p = realFourierTransform realLineGaussianKernel p}
  have hUN_ne : volume (U \ N) ≠ 0 := by
    rw [measure_sdiff_null (ae_iff.mp hae)]; exact hU_open.measure_ne_zero volume hU_ne
  refine fun hvol0 ↦ hUN_ne (measure_mono_null (fun p hp ↦ ?_) hvol0)
  exact ⟨by rw [Function.mem_support, Classical.not_not.mp hp.2]; exact (hU_sub p hp.1).1,
    (hU_sub p hp.1).2⟩

private theorem contraction_scaleFactor_le_half {H : ℝ → ℝ} {a : ℝ}
    (hle : realLineMultiplierNorm H a 1 ≤ ENNReal.ofReal 4) (m : ℕ) :
    2 * Real.sqrt Real.pi *
      (realLineMultiplierNorm (fun x : ℝ ↦ scaleFactor m * H x) a 1).toReal * (1 / 64) ≤
      1 - 1 / 2 := by
  have hm : realLineMultiplierNorm (fun x : ℝ ↦ scaleFactor m * H x) a 1 ≤ ENNReal.ofReal 8 := by
    rw [realLineMultiplierNorm_const_mul (scaleFactor_pos m).le]
    exact (mul_le_mul' (ENNReal.ofReal_le_ofReal (scaleFactor_le_two m)) hle).trans_eq
      (by rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num)
  have htoReal : (realLineMultiplierNorm (fun x : ℝ ↦ scaleFactor m * H x) a 1).toReal ≤ 8 := by
    simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hm
  nlinarith [sqrt_pi_le_two, Real.sqrt_nonneg Real.pi,
    (ENNReal.toReal_nonneg :
      0 ≤ (realLineMultiplierNorm (fun x : ℝ ↦ scaleFactor m * H x) a 1).toReal)]

private theorem contraction_lt_one_of_le_four {H : ℝ → ℝ} {a : ℝ}
    (hle : realLineMultiplierNorm H a 1 ≤ ENNReal.ofReal 4) :
    2 * Real.sqrt Real.pi * (realLineMultiplierNorm H a 1).toReal * (1 / 64) < 1 := by
  have htoReal : (realLineMultiplierNorm H a 1).toReal ≤ 4 := by
    simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  nlinarith [sqrt_pi_le_two, Real.sqrt_nonneg Real.pi,
    (ENNReal.toReal_nonneg : 0 ≤ (realLineMultiplierNorm H a 1).toReal)]

/-! ### Section 3: Noncritical Case I ($a = 1, b = 1$) Witnesses (Theorems 1 and 2) -/

private theorem realLineMultiplierNorm_gaussian_one_one_le :
    realLineMultiplierNorm realLineGaussianKernel 1 1 ≤ ENNReal.ofReal 4 := by
  have hft_le : ∀ p : ℝ, ‖realFourierTransform realLineGaussianKernel p‖ ≤ 1 := fun p ↦ by
    have hint : (∫ x : ℝ, |realLineGaussianKernel x|) = Real.sqrt Real.pi := by
      have heq : (fun x : ℝ ↦ |realLineGaussianKernel x|) =
          fun x : ℝ ↦ Real.exp (-1 * x ^ 2) := by
        ext x; rw [realLineGaussianKernel_apply, abs_of_pos (Real.exp_pos _)]; ring_nf
      rw [heq, integral_gaussian, div_one]
    have hle1 := norm_realFourierTransform_le realLineGaussianKernel p; rw [hint] at hle1
    exact hle1.trans ((mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (by linarith [Real.pi_pos])) (by positivity)).trans_eq
      (inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.two_pi_pos).ne'))
  have hsym_sq : ∀ p : ℝ, (1 / 2 : ℝ) ^ 2 ≤ ‖realLineSymbol 1 1 p‖ ^ 2 := fun p ↦ by
    rw [norm_sq_realLineSymbol]
    rcases le_total (p ^ 2) (1 / 2) with hp | hp
    · nlinarith [pow_le_pow_left₀ (sq_nonneg p) hp 2, sq_nonneg p]
    · nlinarith [sq_nonneg (p ^ 4 - 1)]
  have hsym_le : ∀ p : ℝ, (1 / 2 : ℝ) ≤ ‖realLineSymbol 1 1 p‖ := fun p ↦
    (sq_le_sq₀ (by norm_num) (norm_nonneg _)).mp (hsym_sq p)
  refine realLineMultiplierNorm_le_of_pointwise integrable_realLineGaussianKernel 1 1
    (fun p ↦ ?_) (fun p ↦ ?_)
  · rw [norm_div]
    exact (div_le_div₀ zero_le_one (hft_le p) (by norm_num) (hsym_le p)).trans (by norm_num)
  · have habs4 : |p| ^ 4 = p ^ 4 := by rw [show |p| ^ 4 = (|p| ^ 2) ^ 2 by ring, sq_abs]; ring
    have hp4_le : p ^ 4 ≤ 4 * ‖realLineSymbol 1 1 p‖ := by
      refine (sq_le_sq₀ (by rw [← habs4]; positivity) (by positivity)).mp ?_
      have h1 := hsym_sq p
      rw [mul_pow, norm_sq_realLineSymbol]; rw [norm_sq_realLineSymbol] at h1
      nlinarith [sq_nonneg (p ^ 4 - 2), sq_nonneg p]
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, habs4,
      div_le_iff₀ (lt_of_lt_of_le (by norm_num) (hsym_le p))]
    exact (mul_le_mul_of_nonneg_left (hft_le p) (by rw [← habs4]; positivity)).trans (by linarith)

/-- `realLineGaussianKernelSeq` converges to `realLineGaussianKernel` in $L^1(\mathbb{R})$. -/
theorem tendsto_realLineGaussianKernelSeq_L1 :
    Tendsto (fun m : ℕ ↦
      eLpNorm (fun x : ℝ ↦ realLineGaussianKernelSeq m x - realLineGaussianKernel x) 1 volume)
      atTop (nhds 0) :=
  tendsto_scaleFactor_sub_L1 integrable_realLineGaussianKernel

/-- Contraction bound $2\sqrt{\pi}\,N_{1,1,m}\,(1/64) \le 1 - 1/2$ for
`realLineGaussianKernelSeq`. -/
theorem realLineGaussianKernelSeq_contraction_le (m : ℕ) :
    2 * Real.sqrt Real.pi * (realLineMultiplierNorm (realLineGaussianKernelSeq m) 1 1).toReal *
      (1 / 64) ≤ 1 - 1 / 2 :=
  contraction_scaleFactor_le_half realLineMultiplierNorm_gaussian_one_one_le m

/-- Strict contraction bound $2\sqrt{\pi}\,N_{1,1}\,(1/64) < 1$ for `realLineGaussianKernel`. -/
theorem realLineGaussianKernel_contraction_lt_one :
    2 * Real.sqrt Real.pi * (realLineMultiplierNorm realLineGaussianKernel 1 1).toReal *
      (1 / 64) < 1 :=
  contraction_lt_one_of_le_four realLineMultiplierNorm_gaussian_one_one_le

private theorem support_inter_gaussian_ne_zero {c : ℝ} (hc : c ≠ 0) :
    volume (Function.support (realPlancherelTransform
        ((memLp_zero_of_caratheodoryLipschitz
          (isCaratheodoryLipschitz_realLineExampleNonlinearity (by norm_num : (0 : ℝ) < 1 / 64))
          ).toLp (fun x ↦ realLineExampleNonlinearity (1 / 64) 0 x))) ∩
      Function.support (realFourierTransform (fun x : ℝ ↦ c * realLineGaussianKernel x))) ≠
      0 := by
  refine support_inter_volume_ne_zero (by norm_num)
    (isOpen_compl_singleton.preimage
      (continuous_realFourierTransform integrable_realLineGaussianKernel))
    ⟨0, fun h0 ↦ not_hasRealLineZeroMean_realLineGaussianKernel
      (realFourierTransform_zero_eq_zero_iff.mp h0)⟩ fun p hp ↦
      ⟨hp, by rw [realFourierTransform_const_mul]; exact mul_ne_zero (by exact_mod_cast hc) hp⟩

/-- Concrete nonzero stationary solution on $\mathbb{R}$ in the noncritical regime
($a = 1, b = 1$) for $G(x) = e^{-x^2}$ and $F(u, x) = \frac{1}{64} \sin u + e^{-x^2}$. -/
theorem existsUnique_nonzero_solvesRealLineEquation_pos_example :
    ∃ u : Wkp (volume : Measure ℝ) ⊤ 2 4,
      SolvesRealLineEquation 1 1 realLineGaussianKernel
        (realLineExampleNonlinearity (1 / 64)) u ∧
      (∀ w : Wkp (volume : Measure ℝ) ⊤ 2 4,
        SolvesRealLineEquation 1 1 realLineGaussianKernel
          (realLineExampleNonlinearity (1 / 64)) w → w = u) ∧
      u ≠ 0 := by
  have hF := isCaratheodoryLipschitz_realLineExampleNonlinearity (by norm_num : (0 : ℝ) < 1 / 64)
  obtain ⟨u, -, ⟨hu, huniq⟩, hne⟩ := existsUnique_isFixedPt_and_solvesRealLineEquation_of_pos
    integrable_realLineGaussianKernel hF zero_lt_one one_ne_zero
    realLineGaussianKernel_contraction_lt_one
  have h1 : (fun x : ℝ ↦ (1 : ℝ) * realLineGaussianKernel x) = realLineGaussianKernel := by
    ext x; simp
  have hsupp := support_inter_gaussian_ne_zero one_ne_zero; rw [h1] at hsupp
  exact ⟨u, hu, huniq, hne hsupp⟩

/-- Concrete $H^4(\mathbb{R})$ sequence convergence in the noncritical regime
($a = 1, b = 1, \varepsilon = 1/2$) with $u_m \ne 0$ for all $m \in \mathbb{N}$ and $u \ne 0$. -/
theorem existsUnique_and_tendsto_nonzero_solvesRealLineEquation_pos_example :
    ∃ (u_seq : ℕ → Wkp (volume : Measure ℝ) ⊤ 2 4) (u : Wkp (volume : Measure ℝ) ⊤ 2 4),
      (∀ m : ℕ, SolvesRealLineEquation 1 1 (realLineGaussianKernelSeq m)
          (realLineExampleNonlinearity (1 / 64)) (u_seq m) ∧
        ∀ w, SolvesRealLineEquation 1 1 (realLineGaussianKernelSeq m)
          (realLineExampleNonlinearity (1 / 64)) w → w = u_seq m) ∧
      (SolvesRealLineEquation 1 1 realLineGaussianKernel
          (realLineExampleNonlinearity (1 / 64)) u ∧
        ∀ w, SolvesRealLineEquation 1 1 realLineGaussianKernel
          (realLineExampleNonlinearity (1 / 64)) w → w = u) ∧
      Tendsto u_seq atTop (nhds u) ∧
      Tendsto (fun m : ℕ ↦ h4RealGraphNorm (u_seq m - u)) atTop (nhds 0) ∧
      (∀ m : ℕ, u_seq m ≠ 0) ∧ u ≠ 0 := by
  have hF := isCaratheodoryLipschitz_realLineExampleNonlinearity (by norm_num : (0 : ℝ) < 1 / 64)
  obtain ⟨u_seq, u, hum, hu, hconv, hgn, hnem, hne⟩ :=
    existsUnique_and_tendsto_solvesRealLineEquation_of_pos
      (fun m ↦ integrable_realLineGaussianKernel.const_mul (scaleFactor m))
      tendsto_realLineGaussianKernelSeq_L1 hF zero_lt_one one_ne_zero
      (by norm_num : (0 : ℝ) < 1 / 2) realLineGaussianKernelSeq_contraction_le
  have h1 : (fun x : ℝ ↦ (1 : ℝ) * realLineGaussianKernel x) = realLineGaussianKernel := by
    ext x; simp
  have hsupp := support_inter_gaussian_ne_zero one_ne_zero; rw [h1] at hsupp
  exact ⟨u_seq, u, hum, hu, hconv, hgn,
    fun m ↦ hnem m (support_inter_gaussian_ne_zero (scaleFactor_pos m).ne'), hne hsupp⟩

/-! ### Section 4: Critical Case II ($a = 0, b = 1$) Witnesses (Theorems 1 and 2) -/

private theorem realLineMultiplierNorm_oddGaussian_zero_one_le :
    realLineMultiplierNorm realLineOddGaussianKernel 0 1 ≤ ENNReal.ofReal 2 := by
  have hint_half : (∫ x : ℝ, Real.exp (-(1 / 2) * x ^ 2)) = Real.sqrt (2 * Real.pi) := by
    rw [integral_gaussian]; congr 1; ring
  have hint_G0 : (∫ x : ℝ, |realLineOddGaussianKernel x|) ≤ Real.sqrt (2 * Real.pi) := by
    rw [← hint_half]
    refine integral_mono integrable_realLineOddGaussianKernel.norm
      (integrable_exp_neg_mul_sq (by norm_num)) fun x ↦ ?_
    dsimp only; rw [realLineOddGaussianKernel_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact abs_mul_exp_neg_sq_le x
  have hint_xG0 : (∫ x : ℝ, |x * realLineOddGaussianKernel x|) ≤ 2 * Real.sqrt (2 * Real.pi) := by
    rw [show 2 * Real.sqrt (2 * Real.pi) = ∫ x : ℝ, 2 * Real.exp (-(1 / 2) * x ^ 2) by
      rw [integral_const_mul, hint_half]]
    refine integral_mono integrable_mul_realLineOddGaussianKernel.norm
      ((integrable_exp_neg_mul_sq (by norm_num)).const_mul 2) fun x ↦ ?_
    dsimp only
    rw [realLineOddGaussianKernel_apply, ← mul_assoc, ← sq, abs_of_nonneg (by positivity)]
    exact sq_mul_exp_neg_sq_le x
  have hsqrt_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
  have hft_le : ∀ p : ℝ, ‖realFourierTransform realLineOddGaussianKernel p‖ ≤ 1 := fun p ↦
    (norm_realFourierTransform_le _ p).trans
      ((mul_le_mul_of_nonneg_left hint_G0 (by positivity)).trans_eq (inv_mul_cancel₀ hsqrt_ne))
  have hG0_zero : realFourierTransform realLineOddGaussianKernel 0 = 0 :=
    realFourierTransform_zero_eq_zero_iff.mpr hasRealLineZeroMean_realLineOddGaussianKernel
  have hft_lip : ∀ p : ℝ, ‖realFourierTransform realLineOddGaussianKernel p‖ ≤ 2 * |p| :=
    fun p ↦ by
      have h1 := norm_realFourierTransform_sub_zero_le integrable_realLineOddGaussianKernel
        integrable_mul_realLineOddGaussianKernel p
      rw [hG0_zero, sub_zero] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hint_xG0 (by positivity)).trans_eq (by field_simp [hsqrt_ne]))
        (abs_nonneg p))
  refine realLineMultiplierNorm_le_of_pointwise integrable_realLineOddGaussianKernel 0 1
    (fun p ↦ ?_) (fun p ↦ ?_)
  · by_cases hp : p = 0
    · subst hp; rw [hG0_zero, zero_div, norm_zero]; norm_num
    · have hp_pos : 0 < |p| := abs_pos.mpr hp
      have hsym : |p| ≤ ‖realLineSymbol 0 1 p‖ := by
        simpa only [abs_one, one_mul] using abs_mul_abs_le_norm_realLineSymbol 0 1 p
      rw [norm_div]
      exact (div_le_div₀ (by positivity) (hft_lip p) hp_pos hsym).trans_eq
        (mul_div_cancel_right₀ 2 hp_pos.ne')
  · by_cases hp : p = 0
    · subst hp; simp
    · have hsym_pos : 0 < ‖realLineSymbol 0 1 p‖ := lt_of_lt_of_le (abs_pos.mpr hp)
        (by simpa only [abs_one, one_mul] using abs_mul_abs_le_norm_realLineSymbol 0 1 p)
      have habs4 : |p| ^ 4 = p ^ 4 := by rw [show |p| ^ 4 = (|p| ^ 2) ^ 2 by ring, sq_abs]; ring
      have hp4_le : p ^ 4 ≤ ‖realLineSymbol 0 1 p‖ :=
        (sq_le_sq₀ (by rw [← habs4]; positivity) (norm_nonneg _)).mp
          (by rw [norm_sq_realLineSymbol]; linarith [sq_nonneg p])
      rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, habs4,
        div_le_iff₀ hsym_pos]
      exact (mul_le_mul_of_nonneg_left (hft_le p) (by rw [← habs4]; positivity)).trans
        (by linarith [norm_nonneg (realLineSymbol 0 1 p)])

/-- Every term of `realLineOddGaussianKernelSeq` has zero mean on $\mathbb{R}$. -/
theorem hasRealLineZeroMean_realLineOddGaussianKernelSeq (m : ℕ) :
    HasRealLineZeroMean (realLineOddGaussianKernelSeq m) := by
  have heq : realLineOddGaussianKernelSeq m =
      fun x : ℝ ↦ scaleFactor m * realLineOddGaussianKernel x := rfl
  rw [hasRealLineZeroMean_iff, heq, integral_const_mul,
    hasRealLineZeroMean_iff.mp hasRealLineZeroMean_realLineOddGaussianKernel, mul_zero]

/-- `realLineOddGaussianKernelSeq` converges to `realLineOddGaussianKernel` in
$L^1(\mathbb{R})$. -/
theorem tendsto_realLineOddGaussianKernelSeq_L1 :
    Tendsto (fun m : ℕ ↦ eLpNorm
      (fun x : ℝ ↦ realLineOddGaussianKernelSeq m x - realLineOddGaussianKernel x) 1 volume)
      atTop (nhds 0) :=
  tendsto_scaleFactor_sub_L1 integrable_realLineOddGaussianKernel

/-- The first moments $x G_{0,m}(x)$ converge to $x G_0(x)$ in $L^1(\mathbb{R})$. -/
theorem tendsto_mul_realLineOddGaussianKernelSeq_L1 :
    Tendsto (fun m : ℕ ↦ eLpNorm
      (fun x : ℝ ↦ x * realLineOddGaussianKernelSeq m x - x * realLineOddGaussianKernel x)
      1 volume) atTop (nhds 0) := by
  refine (tendsto_scaleFactor_sub_L1 integrable_mul_realLineOddGaussianKernel).congr fun m ↦ ?_
  congr 1; ext x
  simp only [realLineOddGaussianKernelSeq_apply, realLineOddGaussianKernel_apply, scaleFactor]
  ring

/-- Contraction bound $2\sqrt{\pi}\,N_{0,1,m}\,(1/64) \le 1 - 1/2$ for
`realLineOddGaussianKernelSeq`. -/
theorem realLineOddGaussianKernelSeq_contraction_le (m : ℕ) :
    2 * Real.sqrt Real.pi *
      (realLineMultiplierNorm (realLineOddGaussianKernelSeq m) 0 1).toReal * (1 / 64) ≤
      1 - 1 / 2 :=
  contraction_scaleFactor_le_half
    (realLineMultiplierNorm_oddGaussian_zero_one_le.trans
      (ENNReal.ofReal_le_ofReal (by norm_num))) m

/-- Strict contraction bound $2\sqrt{\pi}\,N_{0,1}\,(1/64) < 1$ for
`realLineOddGaussianKernel`. -/
theorem realLineOddGaussianKernel_contraction_lt_one :
    2 * Real.sqrt Real.pi * (realLineMultiplierNorm realLineOddGaussianKernel 0 1).toReal *
      (1 / 64) < 1 :=
  contraction_lt_one_of_le_four
    (realLineMultiplierNorm_oddGaussian_zero_one_le.trans
      (ENNReal.ofReal_le_ofReal (by norm_num)))

private theorem support_inter_oddGaussian_ne_zero {c : ℝ} (hc : c ≠ 0) :
    volume (Function.support (realPlancherelTransform
        ((memLp_zero_of_caratheodoryLipschitz
          (isCaratheodoryLipschitz_realLineExampleNonlinearity (by norm_num : (0 : ℝ) < 1 / 64))
          ).toLp (fun x ↦ realLineExampleNonlinearity (1 / 64) 0 x))) ∩
      Function.support (realFourierTransform (fun x : ℝ ↦ c * realLineOddGaussianKernel x))) ≠
      0 := by
  let U₀ : Set ℝ := {p : ℝ | realFourierTransform realLineGaussianKernel p ≠ 0}
  let U₁ : Set ℝ := {p : ℝ | realFourierTransform realLineOddGaussianKernel p ≠ 0}
  have hU₀ : IsOpen U₀ := isOpen_compl_singleton.preimage
    (continuous_realFourierTransform integrable_realLineGaussianKernel)
  have hU₁ : IsOpen U₁ := isOpen_compl_singleton.preimage
    (continuous_realFourierTransform integrable_realLineOddGaussianKernel)
  have h0 : (0 : ℝ) ∈ U₀ := fun h0 ↦
    not_hasRealLineZeroMean_realLineGaussianKernel (realFourierTransform_zero_eq_zero_iff.mp h0)
  have hne : (U₀ ∩ U₁).Nonempty := by
    by_contra hemp
    have hev : realFourierTransform realLineOddGaussianKernel =ᶠ[nhds 0] (0 : ℝ → ℂ) := by
      filter_upwards [hU₀.mem_nhds h0] with p hp; by_contra hp₁; exact hemp ⟨p, hp, hp₁⟩
    have hd_eq := (hasDerivAt_realFourierTransform integrable_realLineOddGaussianKernel
      integrable_mul_realLineOddGaussianKernel 0).unique
      ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq hev)
    have hint_eq : (∫ x : ℝ, -(Complex.I * (x : ℂ)) *
        Complex.exp (-(Complex.I * ((0 : ℝ) : ℂ) * (x : ℂ))) *
          (realLineOddGaussianKernel x : ℂ)) =
        (-Complex.I) * ((∫ x : ℝ, x ^ 2 * Real.exp (-(x ^ 2)) : ℝ) : ℂ) := by
      rw [show (fun x : ℝ ↦ -(Complex.I * (x : ℂ)) *
          Complex.exp (-(Complex.I * ((0 : ℝ) : ℂ) * (x : ℂ))) *
            (realLineOddGaussianKernel x : ℂ)) =
          fun x : ℝ ↦ (-Complex.I) * ((x ^ 2 * Real.exp (-(x ^ 2)) : ℝ) : ℂ) by
        ext x; simp [realLineOddGaussianKernel_apply]; ring, integral_const_mul]
      exact congrArg ((-Complex.I) * ·) integral_ofReal
    rw [hint_eq, smul_eq_zero] at hd_eq
    have hprod0 := hd_eq.resolve_left (inv_ne_zero (Real.sqrt_pos.mpr Real.two_pi_pos).ne')
    exact (integral_pos_of_integrable_nonneg_ne_zero (by fun_prop)
      integrable_sq_mul_realLineGaussian (fun _ ↦ by positivity) (x := 1) (by positivity)).ne'
      (Complex.ofReal_eq_zero.mp
        ((mul_eq_zero.mp hprod0).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)))
  refine support_inter_volume_ne_zero (by norm_num) (hU₀.inter hU₁) hne fun p hp ↦ ⟨hp.1, ?_⟩
  rw [realFourierTransform_const_mul]; exact mul_ne_zero (by exact_mod_cast hc) hp.2

/-- Concrete nonzero stationary solution on $\mathbb{R}$ in the critical regime ($a = 0, b = 1$)
for $G_0(x) = x e^{-x^2}$ and $F(u, x) = \frac{1}{64} \sin u + e^{-x^2}$. -/
theorem existsUnique_nonzero_solvesRealLineEquation_zero_example :
    ∃ u : Wkp (volume : Measure ℝ) ⊤ 2 4,
      SolvesRealLineEquation 0 1 realLineOddGaussianKernel
        (realLineExampleNonlinearity (1 / 64)) u ∧
      (∀ w : Wkp (volume : Measure ℝ) ⊤ 2 4,
        SolvesRealLineEquation 0 1 realLineOddGaussianKernel
          (realLineExampleNonlinearity (1 / 64)) w → w = u) ∧
      u ≠ 0 := by
  have hF := isCaratheodoryLipschitz_realLineExampleNonlinearity (by norm_num : (0 : ℝ) < 1 / 64)
  obtain ⟨u, -, ⟨hu, huniq⟩, hne⟩ :=
    existsUnique_isFixedPt_and_solvesRealLineEquation_of_zero integrable_realLineOddGaussianKernel
      integrable_mul_realLineOddGaussianKernel hasRealLineZeroMean_realLineOddGaussianKernel hF
      one_ne_zero realLineOddGaussianKernel_contraction_lt_one
  have h1 : (fun x : ℝ ↦ (1 : ℝ) * realLineOddGaussianKernel x) = realLineOddGaussianKernel := by
    ext x; simp
  refine ⟨u, hu, huniq, hne ?_⟩
  rw [← h1]; exact support_inter_oddGaussian_ne_zero one_ne_zero

/-- Concrete $H^4(\mathbb{R})$ sequence convergence in the critical regime
($a = 0, b = 1, \varepsilon = 1/2$) with $u_m \ne 0$ for all $m \in \mathbb{N}$ and $u \ne 0$. -/
theorem existsUnique_and_tendsto_nonzero_solvesRealLineEquation_zero_example :
    ∃ (u_seq : ℕ → Wkp (volume : Measure ℝ) ⊤ 2 4) (u : Wkp (volume : Measure ℝ) ⊤ 2 4),
      (∀ m : ℕ, SolvesRealLineEquation 0 1 (realLineOddGaussianKernelSeq m)
          (realLineExampleNonlinearity (1 / 64)) (u_seq m) ∧
        ∀ w, SolvesRealLineEquation 0 1 (realLineOddGaussianKernelSeq m)
          (realLineExampleNonlinearity (1 / 64)) w → w = u_seq m) ∧
      (SolvesRealLineEquation 0 1 realLineOddGaussianKernel
        (realLineExampleNonlinearity (1 / 64)) u ∧
        ∀ w, SolvesRealLineEquation 0 1 realLineOddGaussianKernel
          (realLineExampleNonlinearity (1 / 64)) w → w = u) ∧
      Tendsto u_seq atTop (nhds u) ∧
      Tendsto (fun m : ℕ ↦ h4RealGraphNorm (u_seq m - u)) atTop (nhds 0) ∧
      (∀ m : ℕ, u_seq m ≠ 0) ∧ u ≠ 0 := by
  have hF := isCaratheodoryLipschitz_realLineExampleNonlinearity (by norm_num : (0 : ℝ) < 1 / 64)
  have hxGm : ∀ m : ℕ, Integrable (fun x : ℝ ↦ x * realLineOddGaussianKernelSeq m x) volume := by
    intro m
    rw [show (fun x : ℝ ↦ x * realLineOddGaussianKernelSeq m x) =
      fun x : ℝ ↦ scaleFactor m * (x * realLineOddGaussianKernel x) by
      ext x; simp [realLineOddGaussianKernelSeq_apply, realLineOddGaussianKernel_apply,
        scaleFactor]; ring]
    exact integrable_mul_realLineOddGaussianKernel.const_mul (scaleFactor m)
  obtain ⟨u_seq, u, hum, hu, hconv, hgn, hnem, hne⟩ :=
    existsUnique_and_tendsto_solvesRealLineEquation_of_zero
      (fun m ↦ integrable_realLineOddGaussianKernel.const_mul (scaleFactor m))
      tendsto_realLineOddGaussianKernelSeq_L1 hxGm tendsto_mul_realLineOddGaussianKernelSeq_L1
      hasRealLineZeroMean_realLineOddGaussianKernelSeq hF one_ne_zero
      (by norm_num : (0 : ℝ) < 1 / 2) realLineOddGaussianKernelSeq_contraction_le
  have h1 : (fun x : ℝ ↦ (1 : ℝ) * realLineOddGaussianKernel x) = realLineOddGaussianKernel := by
    ext x; simp
  refine ⟨u_seq, u, hum, hu, hconv, hgn,
    fun m ↦ hnem m (support_inter_oddGaussian_ne_zero (scaleFactor_pos m).ne'), hne ?_⟩
  rw [← h1]; exact support_inter_oddGaussian_ne_zero one_ne_zero

end Papers.arxiv_2509_11515
