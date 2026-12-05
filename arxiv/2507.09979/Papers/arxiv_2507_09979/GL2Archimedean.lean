module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton A. Gerasimov, Dmitry R. Lebedev,
   and Sergey V. Oblezin, "Global $GL_2$ Hecke-Baxter operator", arXiv:2507.09979 (v2),
   https://arxiv.org/abs/2507.09979. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_09979.GL2Eisenstein
public import Papers.arxiv_2507_09979.GL2HaarMeasure
public import Papers.arxiv_2507_09979.GL2Theta

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Order.Interval.Finset.Box

/-!
# Gaussian Integral and Archimedean $\mathrm{GL}_2(\mathbb{R})$ Hecke--Baxter Operator

This module evaluates the unshifted Godement--Jacquet Gaussian integral on
$\mathrm{GL}_2(\mathbb{R})$ and proves the Archimedean $\mathrm{GL}_2(\mathbb{R})$
Hecke--Baxter operator eigenfunction identities from Section 4 of Anton A. Gerasimov,
Dmitry R. Lebedev, and Sergey V. Oblezin, *Global $\mathrm{GL}_2$ Hecke-Baxter operator*
(`arXiv:2507.09979v2`), using the bi-invariant Haar measure `HeckeBaxter.gl2Haar` and
Iwasawa integration formulas from `Papers.«arxiv-2507.09979».GL2HaarMeasure`.

## Main declarations

- **Gaussian integral on $\mathrm{GL}_2(\mathbb{R})$** (eq. (4.39) erratum):
  `HeckeBaxter.integrable_gl2Haar_det_cpow_exp_neg_trace`,
  `HeckeBaxter.integral_gl2Haar_det_cpow_exp_neg_trace`.
- **Archimedean $\mathrm{GL}_2(\mathbb{R})$ Hecke--Baxter operator** (eqs. (4.19)–(4.21)):
  `HeckeBaxter.gl2ArchKernel`, `HeckeBaxter.gl2ArchKernel_def`,
  `HeckeBaxter.gl2ArchKernel_mul_orthogonal`, `HeckeBaxter.gl2ArchKernel_orthogonal_mul`,
  `HeckeBaxter.gl2ArchOp`, `HeckeBaxter.gl2ArchOp_def`,
  `HeckeBaxter.integrable_gl2ArchOp_sphericalInduced`,
  `HeckeBaxter.gl2ArchOp_sphericalInduced`,
  `HeckeBaxter.gl2ArchOp_of_isInPrincipalSeries_orthogonal`,
  `HeckeBaxter.integrable_gl2ArchOp_gl2Eisenstein`,
  `HeckeBaxter.gl2ArchOp_gl2Eisenstein`,
  `HeckeBaxter.gl2ArchOpLeft`, `HeckeBaxter.gl2ArchOpLeft_def`,
  `HeckeBaxter.gl2ArchOpLeft_gl2Eisenstein_ne`.

## Source correspondence

- `HBGL2Qv2.tex` (`arXiv:2507.09979v2`):
  - Section 4, eqs. (4.19)–(4.21) (`\label{ArKernel2}`, `\label{Act123}`, `\label{GammaF}`):
    `HeckeBaxter.gl2ArchKernel`, `HeckeBaxter.gl2ArchOp`,
    `HeckeBaxter.integrable_gl2ArchOp_sphericalInduced`,
    `HeckeBaxter.gl2ArchOp_sphericalInduced`,
    `HeckeBaxter.gl2ArchOp_of_isInPrincipalSeries_orthogonal`,
    `HeckeBaxter.integrable_gl2ArchOp_gl2Eisenstein`,
    `HeckeBaxter.gl2ArchOp_gl2Eisenstein`,
    `HeckeBaxter.gl2ArchOpLeft`, `HeckeBaxter.gl2ArchOpLeft_gl2Eisenstein_ne`.
  - Section 4, eq. (4.51) (`\label{ALL}`):
    `HeckeBaxter.integrable_gl2Haar_det_cpow_exp_neg_trace`,
    `HeckeBaxter.integral_gl2Haar_det_cpow_exp_neg_trace`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_09979
namespace HeckeBaxter

open MeasureTheory Measure Set Filter Real
open scoped ENNReal NNReal Matrix Topology Papers.arxiv_2507_09979.HeckeBaxter

/-! ### 1. Matrix trace, Gaussian integrand, and orthogonally invariant helpers -/

private def gramTrace (A : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  (Aᵀ * A).trace

private lemma gramTrace_eq_sum_sq (A : Matrix (Fin 2) (Fin 2) ℝ) :
    gramTrace A = A 0 0 ^ 2 + A 1 0 ^ 2 + A 0 1 ^ 2 + A 1 1 ^ 2 := by
  simp only [gramTrace, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two, Fin.isValue]; ring

private lemma gramTrace_mul_orthogonal {A K : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : K ∈ Matrix.orthogonalGroup (Fin 2) ℝ) : gramTrace (A * K) = gramTrace A := by
  rw [Matrix.mem_orthogonalGroup_iff] at hK
  simp only [gramTrace, Matrix.transpose_mul]
  calc (Kᵀ * Aᵀ * (A * K)).trace = (K * (Kᵀ * Aᵀ * A)).trace := by
          rw [← Matrix.mul_assoc, Matrix.trace_mul_comm]
    _ = ((K * Kᵀ) * (Aᵀ * A)).trace := by simp only [Matrix.mul_assoc]
    _ = (Aᵀ * A).trace := by rw [hK, Matrix.one_mul]

private lemma gramTrace_orthogonal_mul {K A : Matrix (Fin 2) (Fin 2) ℝ}
    (hK : K ∈ Matrix.orthogonalGroup (Fin 2) ℝ) : gramTrace (K * A) = gramTrace A := by
  rw [Matrix.mem_orthogonalGroup_iff'] at hK
  calc gramTrace (K * A) = (Aᵀ * (Kᵀ * K) * A).trace := by
          simp only [gramTrace, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = (Aᵀ * A).trace := by rw [hK, Matrix.mul_one]

@[fun_prop]
private lemma continuous_gramTrace : Continuous gramTrace := by
  rw [show gramTrace = fun A : Matrix (Fin 2) (Fin 2) ℝ ↦
      A 0 0 ^ 2 + A 1 0 ^ 2 + A 0 1 ^ 2 + A 1 1 ^ 2 from funext gramTrace_eq_sum_sq]; fun_prop

private lemma gramTrace_upperBorelGL {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (x : ℝ) :
    gramTrace (upperBorelGL a₁ a₂ x : Matrix (Fin 2) (Fin 2) ℝ) =
      a₁ ^ 2 + (a₁ * x) ^ 2 + a₂ ^ 2 := by
  rw [gramTrace_eq_sum_sq, upperBorelGL_coe_of_pos ha₁ ha₂]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring

private lemma gramTrace_lowerBorelGL {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (x : ℝ) :
    gramTrace (lowerBorelGL a₁ a₂ x : Matrix (Fin 2) (Fin 2) ℝ) =
      a₁ ^ 2 + a₂ ^ 2 + (a₂ * x) ^ 2 := by
  rw [gramTrace_eq_sum_sq, lowerBorelGL_coe_of_pos ha₁ ha₂]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]; ring

private lemma det_upperBorelGL {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (x : ℝ) :
    (upperBorelGL a₁ a₂ x : Matrix (Fin 2) (Fin 2) ℝ).det = a₁ * a₂ := by
  rw [upperBorelGL_coe_of_pos ha₁ ha₂, Matrix.det_fin_two_of]; ring

private lemma det_lowerBorelGL {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (x : ℝ) :
    (lowerBorelGL a₁ a₂ x : Matrix (Fin 2) (Fin 2) ℝ).det = a₁ * a₂ := by
  rw [lowerBorelGL_coe_of_pos ha₁ ha₂, Matrix.det_fin_two_of]; ring

private lemma orthogonal_det_abs_eq_one_gl {k : GL (Fin 2) ℝ}
    (hk : (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    |(k : Matrix (Fin 2) (Fin 2) ℝ).det| = 1 := by
  rw [Matrix.mem_orthogonalGroup_iff] at hk
  have h1 := congrArg Matrix.det hk
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
  exact (sq_eq_one_iff.mp (by rw [sq_abs]; nlinarith)).resolve_right
    (by linarith [abs_nonneg (k : Matrix (Fin 2) (Fin 2) ℝ).det])

/-! ### 2. Archimedean $\mathrm{GL}_2(\mathbb{R})$ Hecke--Baxter kernel (eq. (4.19)) -/

/-- The Archimedean $\mathrm{GL}_2(\mathbb{R})$ Hecke--Baxter kernel
$Q^{\mathrm{GL}_2(\mathbb{R})}_s(g) = |\det g|^{s + 1/2}
\exp\bigl(-\pi \mathrm{Tr}(g^\top g)\bigr)$ from eq. (4.19) of `arXiv:2507.09979v2`. -/
@[expose] def gl2ArchKernel (s : ℂ) (g : GL (Fin 2) ℝ) : ℂ :=
  ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (s + 1 / 2) *
    (Real.exp (-Real.pi * ((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
      (g : Matrix (Fin 2) (Fin 2) ℝ)).trace) : ℂ)

/-- Definitional unfolding of `gl2ArchKernel`. -/
theorem gl2ArchKernel_def (s : ℂ) (g : GL (Fin 2) ℝ) :
    gl2ArchKernel s g =
      ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (s + 1 / 2) *
        (Real.exp (-Real.pi * ((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
          (g : Matrix (Fin 2) (Fin 2) ℝ)).trace) : ℂ) := rfl

/-- Right $\mathrm{O}_2(\mathbb{R})$-invariance of `gl2ArchKernel`. -/
@[simp, grind =]
theorem gl2ArchKernel_mul_orthogonal (s : ℂ) (g k : GL (Fin 2) ℝ)
    (hk : (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    gl2ArchKernel s (g * k) = gl2ArchKernel s g := by
  simp only [gl2ArchKernel, Units.val_mul, Matrix.det_mul, abs_mul,
    orthogonal_det_abs_eq_one_gl hk, mul_one]
  congr 4; exact gramTrace_mul_orthogonal hk

/-- Left $\mathrm{O}_2(\mathbb{R})$-invariance of `gl2ArchKernel`. -/
@[simp, grind =]
theorem gl2ArchKernel_orthogonal_mul (s : ℂ) (k g : GL (Fin 2) ℝ)
    (hk : (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    gl2ArchKernel s (k * g) = gl2ArchKernel s g := by
  simp only [gl2ArchKernel, Units.val_mul, Matrix.det_mul, abs_mul,
    orthogonal_det_abs_eq_one_gl hk, one_mul]
  congr 4; exact gramTrace_orthogonal_mul hk

@[fun_prop]
private lemma continuous_gl2ArchKernel (s : ℂ) : Continuous (gl2ArchKernel s) := by
  unfold gl2ArchKernel
  refine Continuous.mul
    (Continuous.cpow (Complex.continuous_ofReal.comp
      (continuous_abs.comp (Continuous.matrix_det Units.continuous_val))) continuous_const
      fun g ↦ Or.inl (by simp [Matrix.GeneralLinearGroup.det_ne_zero g]))
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_gramTrace.comp Units.continuous_val))))

/-! ### 3. 1D Gamma/Gaussian integral helpers -/

private lemma integrableOn_Ioi_rpow_mul_exp_neg_pi_sq {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun a : ℝ ↦ a ^ (r - 1) * Real.exp (-Real.pi * a ^ 2)) (Ioi 0) :=
  integrableOn_rpow_mul_exp_neg_mul_sq Real.pi_pos (by linarith)

private lemma integral_Ioi_cpow_mul_exp_neg_pi_sq {w : ℂ} (hw : 0 < w.re) :
    ∫ a in Ioi (0 : ℝ), ((a : ℝ) : ℂ) ^ (w - 1) * (Real.exp (-Real.pi * a ^ 2) : ℂ) =
      (1 / 2 : ℂ) * Complex.Gammaℝ w := by
  have hsub := integral_comp_rpow_Ioi_of_pos
    (g := fun t : ℝ ↦ ((t : ℝ) : ℂ) ^ (w / 2 - 1) * (Real.exp (-Real.pi * t) : ℂ)) zero_lt_two
  have hleft :
      2 * ∫ y in Ioi (0 : ℝ), ((y : ℝ) : ℂ) ^ (w - 1) * (Real.exp (-Real.pi * y ^ 2) : ℂ) =
        ∫ y in Ioi (0 : ℝ), ((2 : ℝ) * y ^ ((2 : ℝ) - 1)) •
          (((y ^ (2 : ℝ) : ℝ) : ℂ) ^ (w / 2 - 1) *
            (Real.exp (-Real.pi * y ^ (2 : ℝ)) : ℂ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy ↦ ?_
    have hy0 : 0 < y := hy
    have hyc : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy0.ne'
    rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two, Complex.real_smul,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow,
      show (y : ℂ) ^ 2 = (y : ℂ) ^ (2 : ℕ) by rfl,
      ← Complex.cpow_nat_mul' (x := (y : ℂ)) (n := 2)
        (by simp [Complex.arg_ofReal_of_nonneg hy0.le, Real.pi_pos])
        (by simp [Complex.arg_ofReal_of_nonneg hy0.le, Real.pi_pos.le])]
    have hpow : (y : ℂ) * (y : ℂ) ^ ((2 : ℕ) * (w / 2 - 1)) = (y : ℂ) ^ (w - 1) := by
      nth_rw 1 [← Complex.cpow_one (y : ℂ)]; rw [← Complex.cpow_add _ _ hyc]; congr 1; ring
    calc 2 * ((y : ℂ) ^ (w - 1) * (Real.exp (-Real.pi * y ^ 2) : ℂ))
        = 2 * ((y : ℂ) * (y : ℂ) ^ ((2 : ℕ) * (w / 2 - 1)) *
            (Real.exp (-Real.pi * y ^ 2) : ℂ)) := by rw [hpow]
      _ = _ := by ring
  have hw2 : 0 < (w / 2).re := by rw [Complex.div_ofNat_re]; exact half_pos hw
  have hcong :
      ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (w / 2 - 1) * (Real.exp (-Real.pi * t) : ℂ) =
        ∫ t in Ioi (0 : ℝ), (t : ℂ) ^ (w / 2 - 1) * Complex.exp (-(Real.pi * (t : ℂ))) :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by
      simp only [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_mul, neg_mul]
  have h2mul : 2 * ∫ y in Ioi (0 : ℝ),
      ((y : ℝ) : ℂ) ^ (w - 1) * (Real.exp (-Real.pi * y ^ 2) : ℂ) = Complex.Gammaℝ w := by
    rw [hleft, hsub, hcong, Complex.integral_cpow_mul_exp_neg_mul_Ioi hw2 Real.pi_pos,
      Complex.Gammaℝ_def, one_div, Complex.inv_cpow_ofReal_nonneg Real.pi_pos.le,
      ← Complex.cpow_neg, neg_div]
  rw [← h2mul]; ring

private lemma integrable_exp_neg_pi_mul_sq {a : ℝ} (ha : 0 < a) :
    Integrable (fun x : ℝ ↦ Real.exp (-Real.pi * (a * x) ^ 2)) := by
  have heq : (fun x : ℝ ↦ Real.exp (-Real.pi * (a * x) ^ 2)) =
      fun x : ℝ ↦ Real.exp (-(Real.pi * a ^ 2) * x ^ 2) := by
    ext x; congr 1; ring
  rw [heq]
  exact integrable_exp_neg_mul_sq (mul_pos Real.pi_pos (sq_pos_of_pos ha))

private lemma integral_exp_neg_pi_mul_sq {a : ℝ} (ha : 0 < a) :
    ∫ x : ℝ, Real.exp (-Real.pi * (a * x) ^ 2) = a⁻¹ := by
  have heq : (fun x : ℝ ↦ Real.exp (-Real.pi * (a * x) ^ 2)) =
      fun x : ℝ ↦ Real.exp (-(Real.pi * a ^ 2) * x ^ 2) := by
    ext x; congr 1; ring
  rw [heq, integral_gaussian, div_mul_eq_div_div, div_self Real.pi_ne_zero, one_div,
    Real.sqrt_inv, Real.sqrt_sq ha.le]

/-! ### 4. Godement--Jacquet Gaussian integral on $\mathrm{GL}_2(\mathbb{R})$
(eq. (4.39) erratum) -/

private lemma gaussianGL_integrand_eq {s : ℂ} {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂)
    (x : ℝ) :
    4 * a₂ ^ (-2 : ℝ) *
        ‖((|(upperBorelGL a₁ a₂ x : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ s *
          (Real.exp (-Real.pi *
            gramTrace (upperBorelGL a₁ a₂ x : Matrix (Fin 2) (Fin 2) ℝ)) : ℂ)‖ =
      (4 * a₁ ^ (s.re) * Real.exp (-Real.pi * a₁ ^ 2)) *
        (a₂ ^ (s.re - 2) * Real.exp (-Real.pi * a₂ ^ 2)) *
        Real.exp (-Real.pi * (a₁ * x) ^ 2) := by
  rw [det_upperBorelGL ha₁ ha₂, abs_of_pos (mul_pos ha₁ ha₂), gramTrace_upperBorelGL ha₁ ha₂,
    norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (mul_pos ha₁ ha₂), Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Real.mul_rpow ha₁.le ha₂.le]
  have hexp : Real.exp (-Real.pi * (a₁ ^ 2 + (a₁ * x) ^ 2 + a₂ ^ 2)) =
      Real.exp (-Real.pi * a₁ ^ 2) * Real.exp (-Real.pi * a₂ ^ 2) *
        Real.exp (-Real.pi * (a₁ * x) ^ 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have ha₂_pow : a₂ ^ (-2 : ℝ) * a₂ ^ s.re = a₂ ^ (s.re - 2) := by
    rw [← Real.rpow_add ha₂]; congr 1; ring
  rw [hexp]
  calc
    4 * a₂ ^ (-2 : ℝ) * (a₁ ^ s.re * a₂ ^ s.re *
        (Real.exp (-Real.pi * a₁ ^ 2) * Real.exp (-Real.pi * a₂ ^ 2) *
          Real.exp (-Real.pi * (a₁ * x) ^ 2)))
      = 4 * a₁ ^ s.re * Real.exp (-Real.pi * a₁ ^ 2) *
          ((a₂ ^ (-2 : ℝ) * a₂ ^ s.re) * Real.exp (-Real.pi * a₂ ^ 2)) *
          Real.exp (-Real.pi * (a₁ * x) ^ 2) := by ring
    _ = _ := by rw [ha₂_pow]

private lemma lintegral_Ioi_rpow_exp_lt_top {c r : ℝ} (hc : 0 ≤ c) (hr : 0 < r) :
    (∫⁻ a in Ioi (0 : ℝ),
      ENNReal.ofReal (c * a ^ (r - 1) * Real.exp (-Real.pi * a ^ 2))) < ⊤ := by
  have hnn : ∀ᵐ a ∂volume.restrict (Ioi (0 : ℝ)),
      0 ≤ c * a ^ (r - 1) * Real.exp (-Real.pi * a ^ 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a (ha : 0 < a); positivity
  rw [← ofReal_integral_eq_lintegral_ofReal
    (by simpa only [mul_assoc] using (integrableOn_Ioi_rpow_mul_exp_neg_pi_sq hr).const_mul c) hnn]
  exact ENNReal.ofReal_lt_top

private lemma lintegral_Ioi_rpow_exp_mul_rpow_exp_lt_top {c r₁ r₂ : ℝ} (hc : 0 ≤ c)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    (∫⁻ a₁ in Ioi (0 : ℝ), ∫⁻ a₂ in Ioi (0 : ℝ),
        ENNReal.ofReal ((c * a₁ ^ (r₁ - 1) * Real.exp (-Real.pi * a₁ ^ 2)) *
          (a₂ ^ (r₂ - 1) * Real.exp (-Real.pi * a₂ ^ 2)))) < ⊤ := by
  have hI1 := lintegral_Ioi_rpow_exp_lt_top hc hr₁
  have hI2 := lintegral_Ioi_rpow_exp_lt_top (c := 1) zero_le_one hr₂
  simp only [one_mul] at hI2
  have hstep : ∀ a₁ ∈ Ioi (0 : ℝ),
      (∫⁻ a₂ in Ioi (0 : ℝ), ENNReal.ofReal ((c * a₁ ^ (r₁ - 1) * Real.exp (-Real.pi * a₁ ^ 2)) *
          (a₂ ^ (r₂ - 1) * Real.exp (-Real.pi * a₂ ^ 2)))) =
      ENNReal.ofReal (c * a₁ ^ (r₁ - 1) * Real.exp (-Real.pi * a₁ ^ 2)) * ∫⁻ a₂ in Ioi (0 : ℝ),
          ENNReal.ofReal (a₂ ^ (r₂ - 1) * Real.exp (-Real.pi * a₂ ^ 2)) :=
    fun a₁ (ha₁ : 0 < a₁) ↦ by
    simp_rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg hc (Real.rpow_nonneg ha₁.le _))
        (Real.exp_pos _).le), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [setLIntegral_congr_fun measurableSet_Ioi hstep, lintegral_mul_const' _ _ hI2.ne]
  exact ENNReal.mul_lt_top hI1 hI2

/-- Integrability of the Godement--Jacquet Gaussian integrand
$|\det g|^s \exp(-\pi \mathrm{Tr}(g^\top g))$ on `GL (Fin 2) ℝ` with respect to `gl2Haar`
for $\mathrm{Re}(s) > 1$. -/
theorem integrable_gl2Haar_det_cpow_exp_neg_trace {s : ℂ} (hs : 1 < s.re) :
    Integrable (fun g : GL (Fin 2) ℝ ↦
        ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ s *
          (Real.exp (-Real.pi * ((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
            (g : Matrix (Fin 2) (Fin 2) ℝ)).trace) : ℂ)) gl2Haar := by
  let f : GL (Fin 2) ℝ → ℂ := fun g ↦
    ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ s *
      (Real.exp (-Real.pi * gramTrace (g : Matrix (Fin 2) (Fin 2) ℝ)) : ℂ)
  have hf_meas : Measurable f := (Continuous.mul
    (Continuous.cpow (Complex.continuous_ofReal.comp
      (continuous_abs.comp (Continuous.matrix_det Units.continuous_val))) continuous_const
      fun g ↦ Or.inl (by simp [Matrix.GeneralLinearGroup.det_ne_zero g]))
    (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
      (continuous_const.mul (continuous_gramTrace.comp Units.continuous_val))))).measurable
  have hf_O : ∀ k g : GL (Fin 2) ℝ,
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ →
      ENNReal.ofReal ‖f (k * g)‖ = ENNReal.ofReal ‖f g‖ := fun k g hk ↦ by
    dsimp only [f]
    rw [Units.val_mul, Matrix.det_mul, abs_mul, orthogonal_det_abs_eq_one_gl hk, one_mul,
      gramTrace_orthogonal_mul hk]
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm, show (fun g : GL (Fin 2) ℝ ↦
      ‖((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ s *
        (Real.exp (-Real.pi * ((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
          (g : Matrix (Fin 2) (Fin 2) ℝ)).trace) : ℂ)‖ₑ) =
      fun g ↦ ENNReal.ofReal ‖f g‖ from funext fun g ↦ by simp [f, gramTrace, eNorm_eq_nnNorm]]
  rw [lintegral_gl2Haar_of_left_orthogonal_upper (hf_meas.norm.ennreal_ofReal) hf_O]
  calc
    ∫⁻ a₁ in Ioi (0 : ℝ), ∫⁻ a₂ in Ioi (0 : ℝ), ∫⁻ x : ℝ,
        ENNReal.ofReal (4 * a₂ ^ (-2 : ℝ)) * ENNReal.ofReal ‖f (upperBorelGL a₁ a₂ x)‖
    _ = ∫⁻ a₁ in Ioi (0 : ℝ), ∫⁻ a₂ in Ioi (0 : ℝ), ∫⁻ x : ℝ,
          ENNReal.ofReal ((4 * a₁ ^ s.re * Real.exp (-Real.pi * a₁ ^ 2)) *
            (a₂ ^ (s.re - 2) * Real.exp (-Real.pi * a₂ ^ 2)) *
            Real.exp (-Real.pi * (a₁ * x) ^ 2)) :=
        setLIntegral_congr_fun measurableSet_Ioi fun a₁ (ha₁ : 0 < a₁) ↦
          setLIntegral_congr_fun measurableSet_Ioi fun a₂ (ha₂ : 0 < a₂) ↦ lintegral_congr fun x ↦
            by rw [← ENNReal.ofReal_mul (by positivity), gaussianGL_integrand_eq ha₁ ha₂]
    _ = ∫⁻ a₁ in Ioi (0 : ℝ), ∫⁻ a₂ in Ioi (0 : ℝ),
          ENNReal.ofReal ((4 * a₁ ^ (s.re - 1) * Real.exp (-Real.pi * a₁ ^ 2)) *
            (a₂ ^ ((s.re - 1) - 1) * Real.exp (-Real.pi * a₂ ^ 2))) :=
        setLIntegral_congr_fun measurableSet_Ioi fun a₁ (ha₁ : 0 < a₁) ↦
          setLIntegral_congr_fun measurableSet_Ioi fun a₂ (ha₂ : 0 < a₂) ↦ by
            have hmul : ∀ x : ℝ, ENNReal.ofReal ((4 * a₁ ^ s.re * Real.exp (-Real.pi * a₁ ^ 2)) *
                (a₂ ^ (s.re - 2) * Real.exp (-Real.pi * a₂ ^ 2)) *
                Real.exp (-Real.pi * (a₁ * x) ^ 2)) =
                ENNReal.ofReal ((4 * a₁ ^ s.re * Real.exp (-Real.pi * a₁ ^ 2)) *
                  (a₂ ^ (s.re - 2) * Real.exp (-Real.pi * a₂ ^ 2))) *
                ENNReal.ofReal (Real.exp (-Real.pi * (a₁ * x) ^ 2)) := fun _ ↦
              ENNReal.ofReal_mul (by positivity)
            simp_rw [hmul, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_pi_mul_sq ha₁)
              (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), integral_exp_neg_pi_mul_sq ha₁,
              ← ENNReal.ofReal_mul (by positivity)]
            have hpow : a₁ ^ s.re * a₁⁻¹ = a₁ ^ (s.re - 1) := by
              rw [← Real.rpow_neg_one, ← Real.rpow_add ha₁, sub_eq_add_neg]
            congr 1
            rw [show 4 * a₁ ^ s.re * Real.exp (-Real.pi * a₁ ^ 2) *
                (a₂ ^ (s.re - 2) * Real.exp (-Real.pi * a₂ ^ 2)) * a₁⁻¹ =
              4 * (a₁ ^ s.re * a₁⁻¹) * Real.exp (-Real.pi * a₁ ^ 2) *
                (a₂ ^ (s.re - 2) * Real.exp (-Real.pi * a₂ ^ 2)) by ring, hpow,
              show s.re - 2 = s.re - 1 - 1 by ring]
    _ < ⊤ := lintegral_Ioi_rpow_exp_mul_rpow_exp_lt_top (by norm_num) (by linarith) (by linarith)

/-- Evaluation of the unshifted Godement--Jacquet Gaussian integral on `GL (Fin 2) ℝ`:
for $\mathrm{Re}(s) > 1$,
$$\int_{\mathrm{GL}_2(\mathbb{R})} |\det g|^s \exp\bigl(-\pi \mathrm{Tr}(g^\top g)\bigr)
  \,\mathrm{d}\mu(g) = \Gamma_{\mathbb{R}}(s)\,\Gamma_{\mathbb{R}}(s - 1).$$
This corrects eq. (4.39) (`\label{ALL}`) of `arXiv:2507.09979v2`, where the factor is written
as $\Gamma_{\mathbb{R}}(s)^2$. -/
theorem integral_gl2Haar_det_cpow_exp_neg_trace {s : ℂ} (hs : 1 < s.re) :
    ∫ g : GL (Fin 2) ℝ,
        ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ s *
          (Real.exp (-Real.pi * ((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
            (g : Matrix (Fin 2) (Fin 2) ℝ)).trace) : ℂ) ∂gl2Haar =
      Complex.Gammaℝ s * Complex.Gammaℝ (s - 1) := by
  have hint := integrable_gl2Haar_det_cpow_exp_neg_trace hs
  have hO : ∀ k g : GL (Fin 2) ℝ,
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ →
      ((|((k * g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ s *
          (Real.exp (-Real.pi * (((k * g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
            ((k * g : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)).trace) : ℂ) =
        ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ s *
          (Real.exp (-Real.pi * ((g : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
            (g : Matrix (Fin 2) (Fin 2) ℝ)).trace) : ℂ) := fun k g hk ↦ by
    rw [Units.val_mul, Matrix.det_mul, abs_mul, orthogonal_det_abs_eq_one_gl hk, one_mul]
    congr 4; exact gramTrace_orthogonal_mul hk
  rw [integral_gl2Haar_of_left_orthogonal_upper hint hO]
  have hinner_x : ∀ a₁ ∈ Ioi (0 : ℝ), ∀ a₂ ∈ Ioi (0 : ℝ),
      (∫ x : ℝ, (4 * a₂ ^ (-2 : ℝ)) •
        ((|(upperBorelGL a₁ a₂ x : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ s *
        (Real.exp (-Real.pi *
          gramTrace (upperBorelGL a₁ a₂ x : Matrix (Fin 2) (Fin 2) ℝ)) : ℂ)) =
      (4 : ℂ) * ((a₁ : ℂ) ^ (s - 1) * (Real.exp (-Real.pi * a₁ ^ 2) : ℂ)) *
        ((a₂ : ℂ) ^ (s - 1 - 1) * (Real.exp (-Real.pi * a₂ ^ 2) : ℂ)) :=
    fun a₁ (ha₁ : 0 < a₁) a₂ (ha₂ : 0 < a₂) ↦ by
      have ha₁c : (a₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₁.ne'
      have ha₂c : (a₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₂.ne'
      have hfun : ∀ x : ℝ, (4 * a₂ ^ (-2 : ℝ)) •
          ((|(upperBorelGL a₁ a₂ x : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ s *
          (Real.exp (-Real.pi *
            gramTrace (upperBorelGL a₁ a₂ x : Matrix (Fin 2) (Fin 2) ℝ)) : ℂ) =
          ((4 : ℂ) * ((a₁ : ℂ) ^ s * (Real.exp (-Real.pi * a₁ ^ 2) : ℂ)) *
            ((a₂ : ℂ) ^ (s - 1 - 1) * (Real.exp (-Real.pi * a₂ ^ 2) : ℂ))) *
            (Real.exp (-Real.pi * (a₁ * x) ^ 2) : ℂ) := fun x ↦ by
        rw [Complex.real_smul, det_upperBorelGL ha₁ ha₂, abs_of_pos (mul_pos ha₁ ha₂),
          gramTrace_upperBorelGL ha₁ ha₂,
          show ((a₁ * a₂ : ℝ) : ℂ) ^ s = (a₁ : ℂ) ^ s * (a₂ : ℂ) ^ s by
            rw [Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha₁.le ha₂.le],
          show (Real.exp (-Real.pi * (a₁ ^ 2 + (a₁ * x) ^ 2 + a₂ ^ 2)) : ℂ) =
            (Real.exp (-Real.pi * a₁ ^ 2) : ℂ) * (Real.exp (-Real.pi * a₂ ^ 2) : ℂ) *
              (Real.exp (-Real.pi * (a₁ * x) ^ 2) : ℂ) by
            rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add]
            congr 2; ring,
          ← show ((a₂ ^ (-2 : ℝ) : ℝ) : ℂ) * (a₂ : ℂ) ^ s = (a₂ : ℂ) ^ (s - 1 - 1) by
            rw [Complex.ofReal_cpow ha₂.le, ← Complex.cpow_add _ _ ha₂c]; congr 1; push_cast; ring]
        push_cast; ring
      simp_rw [hfun, integral_const_mul]
      have hx_int : (∫ x : ℝ, (Real.exp (-Real.pi * (a₁ * x) ^ 2) : ℂ)) = ((a₁⁻¹ : ℝ) : ℂ) := by
        change (∫ x : ℝ, Complex.ofRealCLM (Real.exp (-Real.pi * (a₁ * x) ^ 2))) = _
        rw [Complex.ofRealCLM.integral_comp_comm (integrable_exp_neg_pi_mul_sq ha₁)]
        simp only [Complex.ofRealCLM_apply, integral_exp_neg_pi_mul_sq ha₁]
      rw [hx_int, ← show (a₁ : ℂ) ^ s * ((a₁⁻¹ : ℝ) : ℂ) = (a₁ : ℂ) ^ (s - 1) by
        rw [Complex.ofReal_inv, ← Complex.cpow_neg_one, ← Complex.cpow_add _ _ ha₁c,
          sub_eq_add_neg]]; ring
  have hstep1 : ∀ a₁ ∈ Ioi (0 : ℝ),
      (∫ a₂ in Ioi (0 : ℝ), ∫ x : ℝ, (4 * a₂ ^ (-2 : ℝ)) •
        (((|(upperBorelGL a₁ a₂ x : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ s *
          (Real.exp (-Real.pi * ((upperBorelGL a₁ a₂ x : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
            (upperBorelGL a₁ a₂ x : Matrix (Fin 2) (Fin 2) ℝ)).trace) : ℂ))) =
      (2 : ℂ) * Complex.Gammaℝ (s - 1) *
        ((a₁ : ℂ) ^ (s - 1) * (Real.exp (-Real.pi * a₁ ^ 2) : ℂ)) := fun a₁ ha₁ ↦ by
    have ha : ∀ a₂ ∈ Ioi (0 : ℝ), (∫ x : ℝ, (4 * a₂ ^ (-2 : ℝ)) •
        (((|(upperBorelGL a₁ a₂ x : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ s *
          (Real.exp (-Real.pi * ((upperBorelGL a₁ a₂ x : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
            (upperBorelGL a₁ a₂ x : Matrix (Fin 2) (Fin 2) ℝ)).trace) : ℂ))) = _ :=
      fun a₂ ha₂ ↦ (integral_congr_ae (ae_of_all _ fun x ↦ by
        rw [smul_mul_assoc]; rfl)).trans (hinner_x a₁ ha₁ a₂ ha₂)
    rw [setIntegral_congr_fun measurableSet_Ioi ha, integral_const_mul,
      integral_Ioi_cpow_mul_exp_neg_pi_sq (by simpa using sub_pos.mpr hs)]; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hstep1, integral_const_mul,
    integral_Ioi_cpow_mul_exp_neg_pi_sq (by linarith)]; ring

/-! ### 5. Archimedean $\mathrm{GL}_2(\mathbb{R})$ Hecke--Baxter operator (eqs. (4.19)–(4.21)) -/

/-- The Archimedean $\mathrm{GL}_2(\mathbb{R})$ Hecke--Baxter operator
$\bigl(Q^{\mathrm{GL}_2(\mathbb{R})}_s \cdot f\bigr)(\tilde{g}) =
\int_{\mathrm{GL}_2(\mathbb{R})} Q^{\mathrm{GL}_2(\mathbb{R})}_s(g)\,
f(\tilde{g} g^{-1})\,\mathrm{d}\mu(g)$ (right-convolution form of eq. (4.19)). -/
@[expose] def gl2ArchOp (s : ℂ) (f : GL (Fin 2) ℝ → ℂ) (gTilde : GL (Fin 2) ℝ) : ℂ :=
  ∫ g : GL (Fin 2) ℝ, gl2ArchKernel s g * f (gTilde * g⁻¹) ∂gl2Haar

/-- Definitional unfolding of `gl2ArchOp`. -/
theorem gl2ArchOp_def (s : ℂ) (f : GL (Fin 2) ℝ → ℂ) (gTilde : GL (Fin 2) ℝ) :
    gl2ArchOp s f gTilde =
      ∫ g : GL (Fin 2) ℝ, gl2ArchKernel s g * f (gTilde * g⁻¹) ∂gl2Haar := rfl

private lemma lowerBorelGL_inv_coe {a₁ a₂ : ℝ} (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (x : ℝ) :
    (((lowerBorelGL a₁ a₂ x)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![a₁⁻¹, 0], ![-a₁⁻¹ * x, a₂⁻¹]] := by
  have hmul : (lowerBorelGL a₁ a₂ x : Matrix (Fin 2) (Fin 2) ℝ) *
      Matrix.of ![![a₁⁻¹, 0], ![-a₁⁻¹ * x, a₂⁻¹]] = 1 := by
    rw [lowerBorelGL_coe_of_pos ha₁ ha₂, Matrix.mul_fin_two]
    ext i j; fin_cases i <;> fin_cases j <;> simp [ha₁.ne', ha₂.ne']
    ring
  have h1 := congrArg (fun M ↦ ((lowerBorelGL a₁ a₂ x)⁻¹ : GL (Fin 2) ℝ).val * M) hmul
  rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
    Matrix.mul_one] at h1
  exact h1.symm

private lemma orthogonal_inv_mem {k : GL (Fin 2) ℝ}
    (hk : (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    ((k⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  have hk_inv : ((k⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (k : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    rw [Matrix.mem_orthogonalGroup_iff] at hk
    have h1 := congrArg (fun M ↦ ((k⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) * M) hk
    rwa [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
      Matrix.mul_one, eq_comm] at h1
  rw [hk_inv, Matrix.mem_orthogonalGroup_iff, Matrix.transpose_transpose]
  rwa [Matrix.mem_orthogonalGroup_iff'] at hk

private lemma continuous_sphericalInduced (γ₁ γ₂ : ℂ) : Continuous (sphericalInduced γ₁ γ₂) := by
  rw [show sphericalInduced γ₁ γ₂ = fun g : GL (Fin 2) ℝ ↦
      ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ^ (Complex.I * γ₂ + 1 / 2) *
        ((((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) ^ 2 +
          ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) ^ 2 : ℝ) : ℂ) ^
            ((Complex.I * (γ₁ - γ₂) - 1) / 2) from rfl]
  refine Continuous.mul
    (Continuous.cpow (Complex.continuous_ofReal.comp
      (continuous_abs.comp (Continuous.matrix_det Units.continuous_val))) continuous_const
      fun g ↦ Or.inl (by simp [Matrix.GeneralLinearGroup.det_ne_zero g]))
    (Continuous.cpow (Complex.continuous_ofReal.comp
      (((Continuous.matrix_elem Units.continuous_val 0 0).pow 2).add
        ((Continuous.matrix_elem Units.continuous_val 0 1).pow 2))) continuous_const
      fun g ↦ Or.inl ?_)
  have hpos : 0 < ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0) ^ 2 +
      ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1) ^ 2 := by
    by_contra hle
    have h00 : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = 0 := by
      nlinarith [sq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0),
        sq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1)]
    have h01 : (g : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by
      nlinarith [sq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0),
        sq_nonneg ((g : Matrix (Fin 2) (Fin 2) ℝ) 0 1)]
    apply Matrix.GeneralLinearGroup.det_ne_zero g
    rw [Matrix.det_fin_two, h00, h01, zero_mul, zero_mul, sub_zero]
  simpa [← Complex.ofReal_pow, ← Complex.ofReal_add] using hpos

private lemma sphericalInduced_lowerBorelGL_inv (γ₁ γ₂ : ℂ) {a₁ a₂ : ℝ} (ha₁ : 0 < a₁)
    (ha₂ : 0 < a₂) (x : ℝ) :
    sphericalInduced γ₁ γ₂ (lowerBorelGL a₁ a₂ x)⁻¹ =
      ((a₁ : ℝ) : ℂ) ^ (-(Complex.I * γ₁ - 1 / 2)) *
        ((a₂ : ℝ) : ℂ) ^ (-(Complex.I * γ₂ + 1 / 2)) := by
  have ha₁c : (a₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₁.ne'
  rw [sphericalInduced_def, lowerBorelGL_inv_coe ha₁ ha₂ x]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue,
    Matrix.det_fin_two_of, zero_pow two_ne_zero, add_zero]
  have hdet : |a₁⁻¹ * a₂⁻¹ - 0 * (-a₁⁻¹ * x)| = a₁⁻¹ * a₂⁻¹ := by
    rw [zero_mul, sub_zero]; exact abs_of_pos (mul_pos (inv_pos.mpr ha₁) (inv_pos.mpr ha₂))
  have ha1sq : ((a₁⁻¹ ^ 2 : ℝ) : ℂ) ^ ((Complex.I * (γ₁ - γ₂) - 1) / 2) =
      (a₁ : ℂ) ^ (-(Complex.I * (γ₁ - γ₂) - 1)) := by
    rw [inv_pow, Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (sq_nonneg _),
      Complex.ofReal_pow, show (a₁ : ℂ) ^ 2 = (a₁ : ℂ) ^ (2 : ℕ) by rfl,
      ← Complex.cpow_nat_mul' (x := (a₁ : ℂ)) (n := 2)
        (by simp [Complex.arg_ofReal_of_nonneg ha₁.le, Real.pi_pos])
        (by simp [Complex.arg_ofReal_of_nonneg ha₁.le, Real.pi_pos.le]),
      ← Complex.cpow_neg]
    congr 1; push_cast; ring
  rw [hdet, Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg (inv_pos.mpr ha₁).le
    (inv_pos.mpr ha₂).le, Complex.ofReal_inv, Complex.ofReal_inv,
    Complex.inv_cpow_ofReal_nonneg ha₁.le, Complex.inv_cpow_ofReal_nonneg ha₂.le,
    ← Complex.cpow_neg, ← Complex.cpow_neg, ha1sq, mul_assoc,
    mul_comm ((a₂ : ℂ) ^ (-(Complex.I * γ₂ + 1 / 2))), ← mul_assoc,
    ← Complex.cpow_add _ _ ha₁c]
  congr 2; ring

private lemma sphericalInduced_lowerBorelGL_inv_mul_kernel {s γ₁ γ₂ : ℂ} {a₁ a₂ : ℝ}
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) (x : ℝ) :
    ((4 * a₁ ^ (-2 : ℝ) : ℝ) : ℂ) *
        (gl2ArchKernel s (lowerBorelGL a₁ a₂ x) *
          sphericalInduced γ₁ γ₂ (lowerBorelGL a₁ a₂ x)⁻¹) =
      4 * ((a₁ : ℝ) : ℂ) ^ (s - Complex.I * γ₁ - 1) * (Real.exp (-Real.pi * a₁ ^ 2) : ℂ) *
        ((a₂ : ℝ) : ℂ) ^ (s - Complex.I * γ₂ - 1) * (Real.exp (-Real.pi * a₂ ^ 2) : ℂ) *
        ((a₂ : ℝ) : ℂ) * (Real.exp (-Real.pi * (a₂ * x) ^ 2) : ℂ) := by
  have ha₁c : (a₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₁.ne'
  have ha₂c : (a₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha₂.ne'
  have hexp : (Real.exp (-Real.pi * gramTrace (lowerBorelGL a₁ a₂ x : Matrix (Fin 2) (Fin 2) ℝ)) :
      ℂ) =
      (Real.exp (-Real.pi * a₁ ^ 2) : ℂ) * (Real.exp (-Real.pi * a₂ ^ 2) : ℂ) *
        (Real.exp (-Real.pi * (a₂ * x) ^ 2) : ℂ) := by
    rw [gramTrace_lowerBorelGL ha₁ ha₂, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      ← Real.exp_add, ← Real.exp_add]; congr 2; ring
  have hker : gl2ArchKernel s (lowerBorelGL a₁ a₂ x) =
      ((a₁ : ℂ) ^ (s + 1 / 2) * (a₂ : ℂ) ^ (s + 1 / 2)) *
        ((Real.exp (-Real.pi * a₁ ^ 2) : ℂ) * (Real.exp (-Real.pi * a₂ ^ 2) : ℂ) *
          (Real.exp (-Real.pi * (a₂ * x) ^ 2) : ℂ)) := by
    rw [gl2ArchKernel_def, det_lowerBorelGL ha₁ ha₂, abs_of_pos (mul_pos ha₁ ha₂),
      Complex.ofReal_mul, Complex.mul_cpow_ofReal_nonneg ha₁.le ha₂.le]
    change _ * (Real.exp (-Real.pi * gramTrace (lowerBorelGL a₁ a₂ x : Matrix (Fin 2) (Fin 2) ℝ)) :
        ℂ) = _; rw [hexp]
  rw [hker, sphericalInduced_lowerBorelGL_inv γ₁ γ₂ ha₁ ha₂ x]
  have ha₁_pow : ((a₁ ^ (-2 : ℝ) : ℝ) : ℂ) * (a₁ : ℂ) ^ (s + 1 / 2) *
      (a₁ : ℂ) ^ (-(Complex.I * γ₁ - 1 / 2)) = (a₁ : ℂ) ^ (s - Complex.I * γ₁ - 1) := by
    rw [Complex.ofReal_cpow ha₁.le, ← Complex.cpow_add _ _ ha₁c, ← Complex.cpow_add _ _ ha₁c]
    congr 1; push_cast; ring
  have ha₂_pow : (a₂ : ℂ) ^ (s + 1 / 2) * (a₂ : ℂ) ^ (-(Complex.I * γ₂ + 1 / 2)) =
      (a₂ : ℂ) ^ (s - Complex.I * γ₂ - 1) * (a₂ : ℂ) := by
    rw [← Complex.cpow_add _ _ ha₂c,
      show s + 1 / 2 + -(Complex.I * γ₂ + 1 / 2) = (s - Complex.I * γ₂ - 1) + 1 by ring,
      Complex.cpow_add _ _ ha₂c, Complex.cpow_one]
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat]
  calc ((4 : ℂ) * ((a₁ ^ (-2 : ℝ) : ℝ) : ℂ)) * ((a₁ : ℂ) ^ (s + 1 / 2) * (a₂ : ℂ) ^ (s + 1 / 2) *
        ((Real.exp (-Real.pi * a₁ ^ 2) : ℂ) * (Real.exp (-Real.pi * a₂ ^ 2) : ℂ) *
          (Real.exp (-Real.pi * (a₂ * x) ^ 2) : ℂ)) *
        ((a₁ : ℂ) ^ (-(Complex.I * γ₁ - 1 / 2)) * (a₂ : ℂ) ^ (-(Complex.I * γ₂ + 1 / 2))))
      = 4 * (((a₁ ^ (-2 : ℝ) : ℝ) : ℂ) * (a₁ : ℂ) ^ (s + 1 / 2) *
          (a₁ : ℂ) ^ (-(Complex.I * γ₁ - 1 / 2))) * (Real.exp (-Real.pi * a₁ ^ 2) : ℂ) *
          ((a₂ : ℂ) ^ (s + 1 / 2) * (a₂ : ℂ) ^ (-(Complex.I * γ₂ + 1 / 2))) *
          (Real.exp (-Real.pi * a₂ ^ 2) : ℂ) * (Real.exp (-Real.pi * (a₂ * x) ^ 2) : ℂ) := by ring
    _ = _ := by rw [ha₁_pow, ha₂_pow]; ring

private lemma iwasawa_BO_decomp (h : GL (Fin 2) ℝ) :
    ∃ (b k : GL (Fin 2) ℝ), (b : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 ∧
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ ∧ h = b * k := by
  let x₀ : ℝ := (h : Matrix (Fin 2) (Fin 2) ℝ) 0 0
  let y₀ : ℝ := (h : Matrix (Fin 2) (Fin 2) ℝ) 0 1
  have hxy : 0 < x₀ ^ 2 + y₀ ^ 2 := by
    by_contra hle
    have hx : x₀ = 0 := by nlinarith [sq_nonneg x₀, sq_nonneg y₀]
    have hy : y₀ = 0 := by nlinarith [sq_nonneg x₀, sq_nonneg y₀]
    apply Matrix.GeneralLinearGroup.det_ne_zero h
    rw [Matrix.det_fin_two]
    change x₀ * (h : Matrix (Fin 2) (Fin 2) ℝ) 1 1 -
      y₀ * (h : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = 0
    rw [hx, hy, zero_mul, zero_mul, sub_zero]
  let r : ℝ := Real.sqrt (x₀ ^ 2 + y₀ ^ 2)
  let kMat : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![r⁻¹ * x₀, r⁻¹ * y₀], ![-r⁻¹ * y₀, r⁻¹ * x₀]]
  have hr2 : r ^ 2 = x₀ ^ 2 + y₀ ^ 2 := Real.sq_sqrt hxy.le
  have hk_orth : kMat ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
    rw [Matrix.mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [kMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
        Fin.sum_univ_two, Fin.isValue]
    · simp only [Matrix.one_apply_eq]
      calc (r⁻¹ * x₀) * (r⁻¹ * x₀) + (r⁻¹ * y₀) * (r⁻¹ * y₀) = (x₀ ^ 2 + y₀ ^ 2) / r ^ 2 := by ring
        _ = 1 := by rw [hr2, div_self hxy.ne']
    · simp [Matrix.one_apply_ne]; ring
    · simp [Matrix.one_apply_ne]; ring
    · simp only [Matrix.one_apply_eq]
      calc (-r⁻¹ * y₀) * (-r⁻¹ * y₀) + (r⁻¹ * x₀) * (r⁻¹ * x₀)
          = (x₀ ^ 2 + y₀ ^ 2) / r ^ 2 := by ring
        _ = 1 := by rw [hr2, div_self hxy.ne']
  let k : GL (Fin 2) ℝ := ⟨kMat, kMatᵀ,
    by rw [Matrix.mem_orthogonalGroup_iff] at hk_orth; exact hk_orth,
    by rw [Matrix.mem_orthogonalGroup_iff'] at hk_orth; exact hk_orth⟩
  refine ⟨h * k⁻¹, k, ?_, hk_orth, by simp⟩
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
  change (h : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * kMatᵀ 0 1 +
    (h : Matrix (Fin 2) (Fin 2) ℝ) 0 1 * kMatᵀ 1 1 = 0
  simp [kMat, x₀, y₀]; ring

private lemma integrable_gl2ArchOp_core {s γ₁ γ₂ : ℂ}
    (h₁ : 0 < (s - Complex.I * γ₁).re) (h₂ : 0 < (s - Complex.I * γ₂).re) :
    Integrable (fun g : GL (Fin 2) ℝ ↦ gl2ArchKernel s g * sphericalInduced γ₁ γ₂ g⁻¹) gl2Haar := by
  have h_left_orth : ∀ k g : GL (Fin 2) ℝ,
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ →
      ENNReal.ofReal ‖gl2ArchKernel s (k * g) * sphericalInduced γ₁ γ₂ ((k * g)⁻¹)‖ =
        ENNReal.ofReal ‖gl2ArchKernel s g * sphericalInduced γ₁ γ₂ g⁻¹‖ := fun k g hk ↦ by
    rw [gl2ArchKernel_orthogonal_mul s k g hk, mul_inv_rev]
    congr 2
    exact congrArg (gl2ArchKernel s g * ·)
      (sphericalInduced_mul_orthogonal γ₁ γ₂ g⁻¹ k⁻¹ (orthogonal_inv_mem hk))
  have hm : Measurable (fun g : GL (Fin 2) ℝ ↦ gl2ArchKernel s g * sphericalInduced γ₁ γ₂ g⁻¹) :=
    (continuous_gl2ArchKernel s).measurable.mul
      ((continuous_sphericalInduced γ₁ γ₂).measurable.comp continuous_inv.measurable)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hnorm_eq : (fun g : GL (Fin 2) ℝ ↦ ‖gl2ArchKernel s g * sphericalInduced γ₁ γ₂ g⁻¹‖ₑ) =
      fun g ↦ ENNReal.ofReal ‖gl2ArchKernel s g * sphericalInduced γ₁ γ₂ g⁻¹‖ := funext fun _ ↦
    (ofReal_norm _).symm
  rw [hnorm_eq, lintegral_gl2Haar_of_left_orthogonal_lower (hm.norm.ennreal_ofReal) h_left_orth]
  calc
    ∫⁻ a₁ in Ioi (0 : ℝ), ∫⁻ a₂ in Ioi (0 : ℝ), ∫⁻ x : ℝ,
        ENNReal.ofReal (4 * a₁ ^ (-2 : ℝ)) *
          ENNReal.ofReal ‖gl2ArchKernel s (lowerBorelGL a₁ a₂ x) *
            sphericalInduced γ₁ γ₂ (lowerBorelGL a₁ a₂ x)⁻¹‖
      = ∫⁻ a₁ in Ioi (0 : ℝ), ∫⁻ a₂ in Ioi (0 : ℝ), ∫⁻ x : ℝ,
          ENNReal.ofReal ((4 * a₁ ^ ((s - Complex.I * γ₁).re - 1) * Real.exp (-Real.pi * a₁ ^ 2))
            * (a₂ ^ ((s - Complex.I * γ₂).re - 1) * Real.exp (-Real.pi * a₂ ^ 2))
            * (a₂ * Real.exp (-Real.pi * (a₂ * x) ^ 2))) :=
        setLIntegral_congr_fun measurableSet_Ioi fun a₁ ha₁ ↦
          setLIntegral_congr_fun measurableSet_Ioi fun a₂ ha₂ ↦ lintegral_congr fun x ↦ by
            have ha₁p : 0 < a₁ := ha₁
            have ha₂p : 0 < a₂ := ha₂
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hnorm := congrArg norm (sphericalInduced_lowerBorelGL_inv_mul_kernel ha₁p ha₂p x
              (s := s) (γ₁ := γ₁) (γ₂ := γ₂))
            have hnorm_lhs : (4 * a₁ ^ (-2 : ℝ)) * ‖gl2ArchKernel s (lowerBorelGL a₁ a₂ x) *
                sphericalInduced γ₁ γ₂ (lowerBorelGL a₁ a₂ x)⁻¹‖ =
                ‖((4 * a₁ ^ (-2 : ℝ) : ℝ) : ℂ) * (gl2ArchKernel s (lowerBorelGL a₁ a₂ x) *
                sphericalInduced γ₁ γ₂ (lowerBorelGL a₁ a₂ x)⁻¹)‖ := by
              rw [norm_mul (((4 * a₁ ^ (-2 : ℝ) : ℝ) : ℂ)), Complex.norm_real,
                Real.norm_of_nonneg (by positivity)]
            rw [hnorm_lhs, hnorm]
            simp only [norm_mul, Complex.norm_ofNat, Complex.norm_cpow_eq_rpow_re_of_pos ha₁p,
              Complex.norm_cpow_eq_rpow_re_of_pos ha₂p, Complex.norm_real,
              Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg ha₂p.le,
              Complex.sub_re, Complex.one_re]
            ring
    _ = ∫⁻ a₁ in Ioi (0 : ℝ), ∫⁻ a₂ in Ioi (0 : ℝ),
          ENNReal.ofReal ((4 * a₁ ^ ((s - Complex.I * γ₁).re - 1) *
            Real.exp (-Real.pi * a₁ ^ 2)) *
            (a₂ ^ ((s - Complex.I * γ₂).re - 1) * Real.exp (-Real.pi * a₂ ^ 2))) :=
        setLIntegral_congr_fun measurableSet_Ioi fun a₁ ha₁ ↦
          setLIntegral_congr_fun measurableSet_Ioi fun a₂ ha₂ ↦ by
            have ha₁p : 0 < a₁ := ha₁
            have ha₂p : 0 < a₂ := ha₂
            have hmul : ∀ x : ℝ, ENNReal.ofReal ((4 * a₁ ^ ((s - Complex.I * γ₁).re - 1) *
                Real.exp (-Real.pi * a₁ ^ 2)) *
                (a₂ ^ ((s - Complex.I * γ₂).re - 1) * Real.exp (-Real.pi * a₂ ^ 2)) *
                (a₂ * Real.exp (-Real.pi * (a₂ * x) ^ 2))) =
                ENNReal.ofReal ((4 * a₁ ^ ((s - Complex.I * γ₁).re - 1) *
                  Real.exp (-Real.pi * a₁ ^ 2)) *
                  (a₂ ^ ((s - Complex.I * γ₂).re - 1) * Real.exp (-Real.pi * a₂ ^ 2))) *
                ENNReal.ofReal (a₂ * Real.exp (-Real.pi * (a₂ * x) ^ 2)) := fun x ↦
              ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by positivity) (Real.exp_pos _).le)
                (mul_nonneg (Real.rpow_nonneg ha₂p.le _) (Real.exp_pos _).le))
            simp_rw [hmul, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            rw [← ofReal_integral_eq_lintegral_ofReal
              ((integrable_exp_neg_pi_mul_sq ha₂p).const_mul a₂)
              (ae_of_all _ fun x ↦ mul_nonneg ha₂p.le (Real.exp_pos _).le),
              integral_const_mul, integral_exp_neg_pi_mul_sq ha₂p, mul_inv_cancel₀ ha₂p.ne',
              ENNReal.ofReal_one, mul_one]
    _ < ⊤ := lintegral_Ioi_rpow_exp_mul_rpow_exp_lt_top (by norm_num) h₁ h₂

/-- Integrability of the `gl2ArchOp` integrand on any function `F` belonging to the
principal series and invariant under right multiplication by $\mathrm{O}_2(\mathbb{R})$, for
$\mathrm{Re}(s - \imath \gamma_j) > 0$. -/
theorem integrable_gl2ArchOp_of_isInPrincipalSeries_orthogonal {s γ₁ γ₂ : ℂ}
    (h₁ : 0 < (s - Complex.I * γ₁).re) (h₂ : 0 < (s - Complex.I * γ₂).re)
    {F : GL (Fin 2) ℝ → ℂ} (hF_ps : IsInPrincipalSeries γ₁ γ₂ F)
    (hF_orth : ∀ g k : GL (Fin 2) ℝ,
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → F (g * k) = F g)
    (gTilde : GL (Fin 2) ℝ) :
    Integrable (fun g : GL (Fin 2) ℝ ↦ gl2ArchKernel s g * F (gTilde * g⁻¹)) gl2Haar := by
  have hF_eq : ∀ g : GL (Fin 2) ℝ, F g = F 1 * sphericalInduced γ₁ γ₂ g :=
    eq_const_mul_sphericalInduced_of_orthogonal_invariant γ₁ γ₂ hF_ps hF_orth
  have hcore_norm : ∫⁻ g : GL (Fin 2) ℝ,
      ENNReal.ofReal ‖gl2ArchKernel s g * sphericalInduced γ₁ γ₂ g⁻¹‖ ∂gl2Haar < ⊤ := by
    simpa only [← ofReal_norm] using
      hasFiniteIntegral_iff_eNorm.mp (integrable_gl2ArchOp_core h₁ h₂).hasFiniteIntegral
  obtain ⟨b, k, hb01, hk_orth, hgT_eq⟩ := iwasawa_BO_decomp gTilde
  have hf_meas : Measurable (fun g : GL (Fin 2) ℝ ↦ gl2ArchKernel s g * F (gTilde * g⁻¹)) := by
    rw [show F = fun g ↦ F 1 * sphericalInduced γ₁ γ₂ g from funext hF_eq]
    exact (continuous_gl2ArchKernel s).measurable.mul
      (measurable_const.mul ((continuous_sphericalInduced γ₁ γ₂).measurable.comp
        (continuous_const.mul
          (continuous_inv : Continuous fun x : GL (Fin 2) ℝ ↦ x⁻¹)).measurable))
  refine ⟨hf_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hsub : (∫⁻ g : GL (Fin 2) ℝ, ‖gl2ArchKernel s g * F (gTilde * g⁻¹)‖ₑ ∂gl2Haar) =
      ENNReal.ofReal ‖F 1 * borelChar γ₁ γ₂ b‖ *
        ∫⁻ g' : GL (Fin 2) ℝ,
          ENNReal.ofReal ‖gl2ArchKernel s g' * sphericalInduced γ₁ γ₂ (g')⁻¹‖ ∂gl2Haar := by
    rw [← (measurePreserving_mul_right gl2Haar k).lintegral_comp_emb
        (Homeomorph.mulRight k).measurableEmbedding,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun g' ↦ ?_
    simp only [hgT_eq, mul_inv_rev, mul_assoc b k (k⁻¹ * (g')⁻¹), ← mul_assoc k k⁻¹ (g')⁻¹,
      mul_inv_cancel, one_mul, gl2ArchKernel_mul_orthogonal s g' k hk_orth, hF_eq (b * (g')⁻¹),
      isInPrincipalSeries_sphericalInduced γ₁ γ₂ b hb01 (g')⁻¹]
    rw [show gl2ArchKernel s g' * (F 1 * (borelChar γ₁ γ₂ b * sphericalInduced γ₁ γ₂ (g')⁻¹)) =
        (F 1 * borelChar γ₁ γ₂ b) * (gl2ArchKernel s g' * sphericalInduced γ₁ γ₂ (g')⁻¹) by ring,
      eNorm_mul, ofReal_norm, ofReal_norm]
  rw [hsub]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hcore_norm

/-- Eigenfunction identity for `gl2ArchOp` on `sphericalInduced γ₁ γ₂`, for
$\mathrm{Re}(s - \imath \gamma_j) > 0$. -/
theorem gl2ArchOp_sphericalInduced {s γ₁ γ₂ : ℂ}
    (h₁ : 0 < (s - Complex.I * γ₁).re) (h₂ : 0 < (s - Complex.I * γ₂).re)
    (gTilde : GL (Fin 2) ℝ) :
    gl2ArchOp s (sphericalInduced γ₁ γ₂) gTilde =
      gl2ArchLFactor s γ₁ γ₂ * sphericalInduced γ₁ γ₂ gTilde := by
  let G : GL (Fin 2) ℝ → ℂ := gl2ArchOp s (sphericalInduced γ₁ γ₂)
  have hint_all : ∀ h : GL (Fin 2) ℝ, Integrable
      (fun g : GL (Fin 2) ℝ ↦ gl2ArchKernel s g * sphericalInduced γ₁ γ₂ (h * g⁻¹)) gl2Haar :=
    integrable_gl2ArchOp_of_isInPrincipalSeries_orthogonal h₁ h₂
      (isInPrincipalSeries_sphericalInduced γ₁ γ₂) (sphericalInduced_mul_orthogonal γ₁ γ₂)
  have hG_ps : IsInPrincipalSeries γ₁ γ₂ G := fun b hb h ↦ by
    dsimp only [G, gl2ArchOp]
    have hcon : (fun g : GL (Fin 2) ℝ ↦
        gl2ArchKernel s g * sphericalInduced γ₁ γ₂ ((b * h) * g⁻¹)) =
        fun g : GL (Fin 2) ℝ ↦ borelChar γ₁ γ₂ b *
          (gl2ArchKernel s g * sphericalInduced γ₁ γ₂ (h * g⁻¹)) := funext fun g ↦ by
      rw [mul_assoc, isInPrincipalSeries_sphericalInduced γ₁ γ₂ b hb (h * g⁻¹)]; ring
    rw [hcon, integral_const_mul]
  have hG_orth : ∀ h k : GL (Fin 2) ℝ,
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → G (h * k) = G h := by
    intro h k hk
    dsimp only [G, gl2ArchOp]
    have hmp := measurePreserving_mul_right gl2Haar k
    rw [← (hmp.integral_comp' (f := (Homeomorph.mulRight k).toMeasurableEquiv)
      (fun g ↦ gl2ArchKernel s g * sphericalInduced γ₁ γ₂ ((h * k) * g⁻¹)))]
    refine integral_congr_ae (ae_of_all _ fun g' ↦ ?_)
    change gl2ArchKernel s (g' * k) * sphericalInduced γ₁ γ₂ ((h * k) * (g' * k)⁻¹) =
      gl2ArchKernel s g' * sphericalInduced γ₁ γ₂ (h * (g')⁻¹)
    rw [gl2ArchKernel_mul_orthogonal s g' k hk, mul_inv_rev, mul_assoc h k (k⁻¹ * (g')⁻¹),
      ← mul_assoc k k⁻¹ (g')⁻¹, mul_inv_cancel, one_mul]
  have hG_eq := eq_const_mul_sphericalInduced_of_orthogonal_invariant γ₁ γ₂ hG_ps hG_orth gTilde
  have hG_one : G 1 = gl2ArchLFactor s γ₁ γ₂ := by
    dsimp only [G, gl2ArchOp]; simp_rw [one_mul]
    have h_left_orth : ∀ k g : GL (Fin 2) ℝ,
        (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ →
        gl2ArchKernel s (k * g) * sphericalInduced γ₁ γ₂ (k * g)⁻¹ =
          gl2ArchKernel s g * sphericalInduced γ₁ γ₂ g⁻¹ := fun k g hk ↦ by
      rw [gl2ArchKernel_orthogonal_mul s k g hk, mul_inv_rev]
      congr 1; exact sphericalInduced_mul_orthogonal γ₁ γ₂ g⁻¹ k⁻¹ (orthogonal_inv_mem hk)
    rw [integral_gl2Haar_of_left_orthogonal_lower (by simpa only [one_mul] using hint_all 1)
      h_left_orth]
    have hinner_x : ∀ a₁ ∈ Ioi (0 : ℝ), ∀ a₂ ∈ Ioi (0 : ℝ),
        (∫ x : ℝ, (4 * a₁ ^ (-2 : ℝ)) • (gl2ArchKernel s (lowerBorelGL a₁ a₂ x) *
          sphericalInduced γ₁ γ₂ (lowerBorelGL a₁ a₂ x)⁻¹)) =
        4 * ((a₁ : ℝ) : ℂ) ^ (s - Complex.I * γ₁ - 1) * (Real.exp (-Real.pi * a₁ ^ 2) : ℂ) *
          (((a₂ : ℝ) : ℂ) ^ (s - Complex.I * γ₂ - 1) * (Real.exp (-Real.pi * a₂ ^ 2) : ℂ)) := by
      intro a₁ ha₁ a₂ ha₂
      have ha₁p : 0 < a₁ := ha₁
      have ha₂p : 0 < a₂ := ha₂
      have hfun : ∀ x : ℝ, (4 * a₁ ^ (-2 : ℝ)) • (gl2ArchKernel s (lowerBorelGL a₁ a₂ x) *
          sphericalInduced γ₁ γ₂ (lowerBorelGL a₁ a₂ x)⁻¹) =
          (4 * ((a₁ : ℝ) : ℂ) ^ (s - Complex.I * γ₁ - 1) *
            (Real.exp (-Real.pi * a₁ ^ 2) : ℂ) *
            ((a₂ : ℝ) : ℂ) ^ (s - Complex.I * γ₂ - 1) * (Real.exp (-Real.pi * a₂ ^ 2) : ℂ)) *
            ((a₂ : ℂ) * (Real.exp (-Real.pi * (a₂ * x) ^ 2) : ℂ)) := fun x ↦ by
        rw [Complex.real_smul, sphericalInduced_lowerBorelGL_inv_mul_kernel ha₁p ha₂p x]; ring
      simp_rw [hfun, integral_const_mul]
      have hx_int : (∫ x : ℝ, (Real.exp (-Real.pi * (a₂ * x) ^ 2) : ℂ)) = ((a₂⁻¹ : ℝ) : ℂ) := by
        change (∫ x : ℝ, Complex.ofRealCLM (Real.exp (-Real.pi * (a₂ * x) ^ 2))) = _
        rw [Complex.ofRealCLM.integral_comp_comm (integrable_exp_neg_pi_mul_sq ha₂p)]
        simp only [Complex.ofRealCLM_apply, integral_exp_neg_pi_mul_sq ha₂p]
      rw [hx_int, ← Complex.ofReal_mul, mul_inv_cancel₀ ha₂p.ne', Complex.ofReal_one, mul_one]; ring
    have hstep1 : ∀ a₁ ∈ Ioi (0 : ℝ),
        (∫ a₂ in Ioi (0 : ℝ), ∫ x : ℝ, (4 * a₁ ^ (-2 : ℝ)) •
          (gl2ArchKernel s (lowerBorelGL a₁ a₂ x) *
            sphericalInduced γ₁ γ₂ (lowerBorelGL a₁ a₂ x)⁻¹)) =
        (2 : ℂ) * Complex.Gammaℝ (s - Complex.I * γ₂) *
          (((a₁ : ℝ) : ℂ) ^ (s - Complex.I * γ₁ - 1) * (Real.exp (-Real.pi * a₁ ^ 2) : ℂ)) :=
      fun a₁ ha₁ ↦ by
        rw [setIntegral_congr_fun measurableSet_Ioi (hinner_x a₁ ha₁), integral_const_mul,
          integral_Ioi_cpow_mul_exp_neg_pi_sq h₂]; ring
    rw [setIntegral_congr_fun measurableSet_Ioi hstep1, integral_const_mul,
      integral_Ioi_cpow_mul_exp_neg_pi_sq h₁, gl2ArchLFactor_def]; ring
  change G gTilde = gl2ArchLFactor s γ₁ γ₂ * sphericalInduced γ₁ γ₂ gTilde
  rw [hG_eq, hG_one]

/-- General eigenfunction theorem for `gl2ArchOp` on any `F : GL (Fin 2) ℝ → ℂ` that belongs to
the principal series `IsInPrincipalSeries γ₁ γ₂ F` and is right
$\mathrm{O}_2(\mathbb{R})$-invariant, for $\mathrm{Re}(s - \imath \gamma_j) > 0$:
$$(Q^{\mathrm{GL}_2(\mathbb{R})}_s \cdot F)(\tilde{g}) =
  L^{\mathrm{GL}_2(\mathbb{R})}(s \mid \gamma)\, F(\tilde{g}).$$ -/
theorem gl2ArchOp_of_isInPrincipalSeries_orthogonal {s γ₁ γ₂ : ℂ}
    (h₁ : 0 < (s - Complex.I * γ₁).re) (h₂ : 0 < (s - Complex.I * γ₂).re)
    {F : GL (Fin 2) ℝ → ℂ} (hF_ps : IsInPrincipalSeries γ₁ γ₂ F)
    (hF_orth : ∀ g k : GL (Fin 2) ℝ,
      (k : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ → F (g * k) = F g)
    (gTilde : GL (Fin 2) ℝ) :
    gl2ArchOp s F gTilde = gl2ArchLFactor s γ₁ γ₂ * F gTilde := by
  have hF_eq := eq_const_mul_sphericalInduced_of_orthogonal_invariant γ₁ γ₂ hF_ps hF_orth
  have hcon : (fun g : GL (Fin 2) ℝ ↦ gl2ArchKernel s g * F (gTilde * g⁻¹)) =
      fun g : GL (Fin 2) ℝ ↦ F 1 * (gl2ArchKernel s g * sphericalInduced γ₁ γ₂ (gTilde * g⁻¹)) := by
    ext g; rw [hF_eq (gTilde * g⁻¹)]; ring
  rw [gl2ArchOp_def, hcon, integral_const_mul, ← gl2ArchOp_def,
    gl2ArchOp_sphericalInduced h₁ h₂ gTilde, hF_eq gTilde]
  ring

/-- Integrability of the `gl2ArchOp` integrand on `sphericalInduced γ₁ γ₂` for
$\mathrm{Re}(s - \imath \gamma_j) > 0$. -/
theorem integrable_gl2ArchOp_sphericalInduced {s γ₁ γ₂ : ℂ}
    (h₁ : 0 < (s - Complex.I * γ₁).re) (h₂ : 0 < (s - Complex.I * γ₂).re)
    (gTilde : GL (Fin 2) ℝ) :
    Integrable (fun g : GL (Fin 2) ℝ ↦ gl2ArchKernel s g * sphericalInduced γ₁ γ₂ (gTilde * g⁻¹))
      gl2Haar :=
  integrable_gl2ArchOp_of_isInPrincipalSeries_orthogonal h₁ h₂
    (isInPrincipalSeries_sphericalInduced γ₁ γ₂) (sphericalInduced_mul_orthogonal γ₁ γ₂) gTilde

private lemma integral_norm_sphericalInduced_left_mul {s γ₁ γ₂ : ℂ}
    (h : GL (Fin 2) ℝ) :
    ∫ g : GL (Fin 2) ℝ,
        ‖gl2ArchKernel s g * sphericalInduced γ₁ γ₂ (h * g⁻¹)‖ ∂gl2Haar =
      ‖sphericalInduced γ₁ γ₂ h‖ *
        ∫ g : GL (Fin 2) ℝ, ‖gl2ArchKernel s g * sphericalInduced γ₁ γ₂ g⁻¹‖ ∂gl2Haar := by
  obtain ⟨b, k, hb01, hk_orth, rfl⟩ := iwasawa_BO_decomp h
  have hsph_bk : sphericalInduced γ₁ γ₂ (b * k) = borelChar γ₁ γ₂ b := by
    rw [sphericalInduced_mul_orthogonal γ₁ γ₂ b k hk_orth]
    have h1 := isInPrincipalSeries_sphericalInduced γ₁ γ₂ b hb01 1
    rwa [mul_one, sphericalInduced_one, mul_one] at h1
  rw [hsph_bk, ← ((measurePreserving_mul_right gl2Haar k).integral_comp'
    (f := (Homeomorph.mulRight k).toMeasurableEquiv)
    (fun g ↦ ‖gl2ArchKernel s g * sphericalInduced γ₁ γ₂ ((b * k) * g⁻¹)‖))]
  change (∫ g' : GL (Fin 2) ℝ,
      ‖gl2ArchKernel s (g' * k) * sphericalInduced γ₁ γ₂ ((b * k) * (g' * k)⁻¹)‖ ∂gl2Haar) = _
  rw [show (fun g' : GL (Fin 2) ℝ ↦
        ‖gl2ArchKernel s (g' * k) * sphericalInduced γ₁ γ₂ ((b * k) * (g' * k)⁻¹)‖) =
      fun g' : GL (Fin 2) ℝ ↦
        ‖borelChar γ₁ γ₂ b‖ * ‖gl2ArchKernel s g' * sphericalInduced γ₁ γ₂ (g')⁻¹‖ from
      funext fun g' ↦ by
        rw [gl2ArchKernel_mul_orthogonal s g' k hk_orth, mul_inv_rev,
          mul_assoc b k (k⁻¹ * (g')⁻¹), ← mul_assoc k k⁻¹ (g')⁻¹, mul_inv_cancel, one_mul,
          isInPrincipalSeries_sphericalInduced γ₁ γ₂ b hb01 (g')⁻¹, ← mul_assoc,
          mul_comm (gl2ArchKernel s g') (borelChar γ₁ γ₂ b), mul_assoc, norm_mul],
    integral_const_mul]

private lemma summable_norm_gl2ArchOp_eisenstein_term {s γ₁ γ₂ : ℂ}
    (hγ : 1 < (γ₁ - γ₂).im) (gTilde : GL (Fin 2) ℝ) :
    Summable (fun p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 } ↦
      ∫ g : GL (Fin 2) ℝ, ‖gl2ArchKernel s g * sphericalInduced γ₁ γ₂
        (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (primitiveRowRep p) *
          gTilde * g⁻¹)‖ ∂gl2Haar) := by
  rw [show (fun p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 } ↦
      ∫ g : GL (Fin 2) ℝ, ‖gl2ArchKernel s g * sphericalInduced γ₁ γ₂
        (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (primitiveRowRep p) *
          gTilde * g⁻¹)‖ ∂gl2Haar) =
      fun p ↦ ‖gl2EisensteinTerm γ₁ γ₂ gTilde p.1.2 p.1.1‖ *
        ∫ g : GL (Fin 2) ℝ, ‖gl2ArchKernel s g * sphericalInduced γ₁ γ₂ g⁻¹‖ ∂gl2Haar from
    funext fun p ↦ by
      rw [integral_norm_sphericalInduced_left_mul
        (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (primitiveRowRep p) * gTilde),
        sphericalInduced_gl2Z_mul_eq_gl2EisensteinTerm γ₁ γ₂ gTilde (primitiveRowRep p)
          (primitiveRowRep_entries p).1 (primitiveRowRep_entries p).2]]
  exact (summable_gl2EisensteinTerm γ₁ γ₂ hγ gTilde).norm.mul_right _

/-- Integrability of the `gl2ArchOp` integrand on `gl2Eisenstein γ₁ γ₂` when
$\mathrm{Im}(\gamma_1 - \gamma_2) > 1$ and $\mathrm{Re}(s - \imath \gamma_j) > 0$. -/
theorem integrable_gl2ArchOp_gl2Eisenstein {s γ₁ γ₂ : ℂ}
    (hγ : 1 < (γ₁ - γ₂).im) (h₁ : 0 < (s - Complex.I * γ₁).re)
    (h₂ : 0 < (s - Complex.I * γ₂).re) (gTilde : GL (Fin 2) ℝ) :
    Integrable (fun g : GL (Fin 2) ℝ ↦ gl2ArchKernel s g * gl2Eisenstein γ₁ γ₂ (gTilde * g⁻¹))
      gl2Haar := by
  let P := { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 }
  let term : P → GL (Fin 2) ℝ → ℂ := fun p g ↦
    gl2ArchKernel s g * sphericalInduced γ₁ γ₂
      (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (primitiveRowRep p) * gTilde * g⁻¹)
  have hterm_int : ∀ p : P, Integrable (term p) gl2Haar := fun p ↦
    integrable_gl2ArchOp_sphericalInduced h₁ h₂
      (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (primitiveRowRep p) * gTilde)
  have htsum_eq : (fun g : GL (Fin 2) ℝ ↦ gl2ArchKernel s g * gl2Eisenstein γ₁ γ₂ (gTilde * g⁻¹)) =
      fun g : GL (Fin 2) ℝ ↦ ∑' p : P, term p g := funext fun g ↦ by
    rw [gl2Eisenstein_eq_tsum_sphericalInduced γ₁ γ₂ (gTilde * g⁻¹) primitiveRowRep
      primitiveRowRep_entries, ← tsum_mul_left]
    exact tsum_congr fun p ↦ by dsimp only [term]; rw [mul_assoc]
  rw [htsum_eq]
  refine ⟨AEStronglyMeasurable.tsum fun p ↦ (hterm_int p).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hsum_lint : (∑' p : P, ∫⁻ g : GL (Fin 2) ℝ, ‖term p g‖ₑ ∂gl2Haar) < ⊤ := by
    have hfinite : (∑' p : P, ∫⁻ g : GL (Fin 2) ℝ, ‖term p g‖ₑ ∂gl2Haar) =
        ∑' p : P, ENNReal.ofReal (∫ g : GL (Fin 2) ℝ, ‖term p g‖ ∂gl2Haar) := tsum_congr fun p ↦ by
      simp_rw [← ofReal_norm]
      exact (ofReal_integral_eq_lintegral_ofReal (hterm_int p).norm
        (ae_of_all _ fun _ ↦ norm_nonneg _)).symm
    rw [hfinite]
    exact (summable_norm_gl2ArchOp_eisenstein_term (s := s) hγ gTilde).tsum_ofReal_lt_top
  refine lt_of_le_of_lt (lintegral_mono fun _ ↦ eNorm_tsum_le_tsum_eNorm) ?_
  rw [lintegral_tsum fun p ↦ (hterm_int p).aestronglyMeasurable.eNorm]; exact hsum_lint

/-- Eigenfunction theorem for the Archimedean $\mathrm{GL}_2(\mathbb{R})$ Hecke--Baxter operator
on the $\mathrm{GL}_2$-Eisenstein function (eqs. (4.20)–(4.21), `\label{Act123}`):
for $\mathrm{Im}(\gamma_1 - \gamma_2) > 1$ and $\mathrm{Re}(s - \imath \gamma_j) > 0$,
$$(Q^{\mathrm{GL}_2(\mathbb{R})}_s \cdot \Phi_\gamma)(\tilde{g}) =
  L^{\mathrm{GL}_2(\mathbb{R})}(s \mid \gamma)\, \Phi_\gamma(\tilde{g}).$$ -/
theorem gl2ArchOp_gl2Eisenstein {s γ₁ γ₂ : ℂ}
    (hγ : 1 < (γ₁ - γ₂).im) (h₁ : 0 < (s - Complex.I * γ₁).re)
    (h₂ : 0 < (s - Complex.I * γ₂).re) (gTilde : GL (Fin 2) ℝ) :
    gl2ArchOp s (gl2Eisenstein γ₁ γ₂) gTilde =
      gl2ArchLFactor s γ₁ γ₂ * gl2Eisenstein γ₁ γ₂ gTilde := by
  let P := { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 }
  let term : P → GL (Fin 2) ℝ → ℂ := fun p g ↦
    gl2ArchKernel s g * sphericalInduced γ₁ γ₂
      (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (primitiveRowRep p) * gTilde * g⁻¹)
  have hterm_int : ∀ p : P, Integrable (term p) gl2Haar := fun p ↦
    integrable_gl2ArchOp_sphericalInduced h₁ h₂
      (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (primitiveRowRep p) * gTilde)
  have htsum_eq : (fun g : GL (Fin 2) ℝ ↦ gl2ArchKernel s g * gl2Eisenstein γ₁ γ₂ (gTilde * g⁻¹)) =
      fun g : GL (Fin 2) ℝ ↦ ∑' p : P, term p g := funext fun g ↦ by
    rw [gl2Eisenstein_eq_tsum_sphericalInduced γ₁ γ₂ (gTilde * g⁻¹) primitiveRowRep
      primitiveRowRep_entries, ← tsum_mul_left]
    exact tsum_congr fun p ↦ by dsimp only [term]; rw [mul_assoc]
  rw [gl2ArchOp_def, htsum_eq, ← integral_tsum_of_summable_integral_norm hterm_int
    (summable_norm_gl2ArchOp_eisenstein_term (s := s) hγ gTilde)]
  have heval : (fun p : P ↦ ∫ g : GL (Fin 2) ℝ, term p g ∂gl2Haar) =
      fun p : P ↦ gl2ArchLFactor s γ₁ γ₂ * gl2EisensteinTerm γ₁ γ₂ gTilde p.1.2 p.1.1 :=
    funext fun p ↦ by
      change gl2ArchOp s (sphericalInduced γ₁ γ₂)
        (Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) (primitiveRowRep p) * gTilde) = _
      rw [gl2ArchOp_sphericalInduced h₁ h₂,
        sphericalInduced_gl2Z_mul_eq_gl2EisensteinTerm γ₁ γ₂ gTilde (primitiveRowRep p)
          (primitiveRowRep_entries p).1 (primitiveRowRep_entries p).2]
  rw [heval, tsum_mul_left, ← gl2Eisenstein_def]

/-- The literal left-convolution operator from eq. (4.19) (`HBGL2Qv2.tex:1890`),
$\int_{\mathrm{GL}_2(\mathbb{R})} Q^{\mathrm{GL}_2(\mathbb{R})}_s(g)\,
f(g^{-1}\tilde{g})\,\mathrm{d}\mu(g)$. -/
@[expose] def gl2ArchOpLeft (s : ℂ) (f : GL (Fin 2) ℝ → ℂ) (gTilde : GL (Fin 2) ℝ) : ℂ :=
  ∫ g : GL (Fin 2) ℝ, gl2ArchKernel s g * f (g⁻¹ * gTilde) ∂gl2Haar

/-- Definitional unfolding of `gl2ArchOpLeft`. -/
theorem gl2ArchOpLeft_def (s : ℂ) (f : GL (Fin 2) ℝ → ℂ) (gTilde : GL (Fin 2) ℝ) :
    gl2ArchOpLeft s f gTilde =
      ∫ g : GL (Fin 2) ℝ, gl2ArchKernel s g * f (g⁻¹ * gTilde) ∂gl2Haar := rfl

private noncomputable def diag10000GL : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mk'' (Matrix.of ![![(10000 : ℝ), 0], ![0, 1]])
    (isUnit_iff_ne_zero.mpr (by norm_num [Matrix.det_fin_two_of]))

private lemma diag10000GL_coe :
    (diag10000GL : Matrix (Fin 2) (Fin 2) ℝ) = Matrix.of ![![(10000 : ℝ), 0], ![0, 1]] := rfl

private lemma cpow_10000_one_half :
    ((10000 : ℝ) : ℂ) ^ (Complex.I * (0 : ℂ) + 1 / 2) = (100 : ℂ) := by
  have h1 : (10000 : ℝ) ^ (1 / 2 : ℝ) = 100 := by
    rw [show (10000 : ℝ) = (100 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [mul_zero, zero_add, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cpow (by norm_num), h1]; norm_num

private lemma cpow_2I_exp :
    (Complex.I * (2 * Complex.I - (0 : ℂ)) - 1) / 2 = ((-3 / 2 : ℝ) : ℂ) := by
  ring_nf; rw [Complex.I_sq]; push_cast; ring

private lemma eisenstein_2I_0_diag10000_re_ge :
    (100 : ℝ) ≤ (gl2Eisenstein (2 * Complex.I) 0 diag10000GL).re := by
  have hsum := summable_gl2EisensteinTerm (2 * Complex.I) 0 (by simp) diag10000GL
  let r : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 } → ℝ := fun p ↦
    (100 : ℝ) * (((p.1.2 : ℝ) * 10000) ^ 2 + (p.1.1 : ℝ) ^ 2) ^ (-3 / 2 : ℝ)
  have hterm_eq : ∀ p, ((r p : ℝ) : ℂ) =
      gl2EisensteinTerm (2 * Complex.I) 0 diag10000GL p.1.2 p.1.1 := fun p ↦ by
    have hnn : 0 ≤ ((p.1.2 : ℝ) * 10000) ^ 2 + (p.1.1 : ℝ) ^ 2 := by positivity
    rw [gl2EisensteinTerm_def,
      show |(diag10000GL : Matrix (Fin 2) (Fin 2) ℝ).det| = 10000 by
        rw [diag10000GL_coe, Matrix.det_fin_two_of]; norm_num,
      cpow_10000_one_half, cpow_2I_exp]
    simp only [diag10000GL_coe, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.isValue, mul_zero, add_zero, zero_add, mul_one, ← Complex.ofReal_cpow hnn]
    push_cast [r]; rfl
  have hhas_real : HasSum r (gl2Eisenstein (2 * Complex.I) 0 diag10000GL).re := by
    rw [gl2Eisenstein_def]
    simpa [Function.comp_def, Complex.reCLM_apply, ← hterm_eq] using
      hsum.hasSum.map Complex.reCLM Complex.reCLM.continuous
  let p₀ : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 } := ⟨(1, 0), isPrimitiveRep_one_zero⟩
  rw [← hhas_real.tsum_eq, show (100 : ℝ) = r p₀ by simp [r, p₀]]
  simpa using hhas_real.summable.sum_le_tsum {p₀}
    (fun p _ ↦ mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _))

private lemma sum_inv_sq_Icc_le (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 := by
  rcases N with _ | m
  · simp
  have hstrong : ∀ k : ℕ,
      ∑ n ∈ Finset.Icc 1 (k + 1), (1 : ℝ) / (n : ℝ) ^ 2 ≤ 2 - 1 / ((k + 1 : ℕ) : ℝ) := by
    intro k; induction k with
    | zero => simp; norm_num
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have hstep : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ^ 2 ≤
          1 / ((k + 1 : ℕ) : ℝ) - 1 / ((k + 2 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        push_cast; nlinarith
      linarith
  linarith [hstrong m, one_div_pos.mpr (by positivity : (0 : ℝ) < (m + 1 : ℕ))]

private lemma eisenstein_2I_0_one_sum_le :
    ∑' p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 },
        ‖gl2EisensteinTerm (2 * Complex.I) 0 1 p.1.2 p.1.1‖ ≤ 16 := by
  refine Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) fun u ↦ ?_
  have hnorm : ∀ p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 },
      ‖gl2EisensteinTerm (2 * Complex.I) 0 1 p.1.2 p.1.1‖ =
        ((p.1.2 : ℝ) ^ 2 + (p.1.1 : ℝ) ^ 2) ^ (-3 / 2 : ℝ) := fun p ↦ by
    have hnn : 0 ≤ (p.1.2 : ℝ) ^ 2 + (p.1.1 : ℝ) ^ 2 := by positivity
    simp only [gl2EisensteinTerm_def, Matrix.det_one, abs_one, Complex.ofReal_one, Complex.one_cpow,
      one_mul, Matrix.one_apply_eq, Matrix.one_apply_ne, Fin.isValue, ne_eq, zero_ne_one,
      not_false_eq_true, one_ne_zero, mul_one, mul_zero, add_zero, zero_add, cpow_2I_exp,
      ← Complex.ofReal_cpow hnn, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hnn _)]
  simp_rw [hnorm]
  let N : ℕ := u.sup fun p : { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 } ↦
    max p.1.1.natAbs p.1.2.natAbs
  have hsub : u.image Subtype.val ⊆ (Finset.Icc 1 N).biUnion Finset.box := fun x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
    refine Finset.mem_biUnion.mpr ⟨max p.1.1.natAbs p.1.2.natAbs, Finset.mem_Icc.mpr ⟨?_,
      Finset.le_sup (f := fun q : { q : ℤ × ℤ // IsPrimitiveRep q.1 q.2 } ↦
        max q.1.1.natAbs q.1.2.natAbs) hp⟩, Int.mem_box.mpr rfl⟩
    by_contra hlt
    have ⟨h1, h2⟩ : p.1.1 = 0 ∧ p.1.2 = 0 := by omega
    have hgcd := p.2.1; simp [h1, h2] at hgcd
  have hsum_u : ∑ p ∈ u, ((p.1.2 : ℝ) ^ 2 + (p.1.1 : ℝ) ^ 2) ^ (-3 / 2 : ℝ) ≤
      ∑ x ∈ (Finset.Icc 1 N).biUnion (Finset.box : ℕ → Finset (ℤ × ℤ)),
        ((x.2 : ℝ) ^ 2 + (x.1 : ℝ) ^ 2) ^ (-3 / 2 : ℝ) := by
    rw [← Finset.sum_image (f := fun x : ℤ × ℤ ↦ ((x.2 : ℝ) ^ 2 + (x.1 : ℝ) ^ 2) ^ (-3 / 2 : ℝ))
      (g := Subtype.val) (fun a _ b _ hab ↦ Subtype.ext hab)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Real.rpow_nonneg (by positivity) _
  refine hsum_u.trans ?_
  rw [Finset.sum_biUnion fun _ _ _ _ hij ↦ Finset.disjoint_left.mpr fun _ hxi hxj ↦
    hij ((Int.mem_box.mp hxi).symm.trans (Int.mem_box.mp hxj))]
  have hbox_le : ∀ n ∈ Finset.Icc 1 N,
      ∑ x ∈ (Finset.box n : Finset (ℤ × ℤ)), ((x.2 : ℝ) ^ 2 + (x.1 : ℝ) ^ 2) ^ (-3 / 2 : ℝ) ≤
        8 * ((1 : ℝ) / (n : ℝ) ^ 2) := fun n hn ↦ by
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hn).1
    have hnr_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hterm : ∀ x ∈ (Finset.box n : Finset (ℤ × ℤ)),
        ((x.2 : ℝ) ^ 2 + (x.1 : ℝ) ^ 2) ^ (-3 / 2 : ℝ) ≤ (n : ℝ) ^ (-3 : ℝ) := fun x hx ↦ by
      have hmax := Int.mem_box.mp hx
      have hcase : ∀ a b : ℤ, a.natAbs = n →
          (n : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 + (a : ℝ) ^ 2 := fun a b h ↦ by
        have ha : (a : ℝ) ^ 2 = (n : ℝ) ^ 2 := by
          rw [← sq_abs (a : ℝ), ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast,
            show (a.natAbs : ℝ) = n by exact_mod_cast h]
        linarith [sq_nonneg (b : ℝ)]
      have hsq : (n : ℝ) ^ 2 ≤ (x.2 : ℝ) ^ 2 + (x.1 : ℝ) ^ 2 := by
        rcases max_choice x.1.natAbs x.2.natAbs with h1 | h2
        · exact hcase x.1 x.2 (h1.symm.trans hmax)
        · rw [add_comm]; exact hcase x.2 x.1 (h2.symm.trans hmax)
      refine (Real.rpow_le_rpow_of_nonpos (by positivity) hsq (by norm_num)).trans_eq ?_
      rw [show (n : ℝ) ^ 2 = (n : ℝ) ^ (2 : ℝ) by norm_cast, ← Real.rpow_mul hnr_pos.le]; norm_num
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Int.card_box hn_pos.ne', nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat,
      mul_assoc, show (n : ℝ) * (n : ℝ) ^ (-3 : ℝ) = 1 / (n : ℝ) ^ 2 by
        rw [show (-3 : ℝ) = ((-3 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; field_simp]
  refine (Finset.sum_le_sum hbox_le).trans ?_; rw [← Finset.mul_sum]; linarith [sum_inv_sq_Icc_le N]

private lemma sphericalInduced_2I_0_rotO2_inv_diag10000 (refl : Bool) (θ : ℝ) :
    ‖sphericalInduced (2 * Complex.I) 0 ((rotO2 refl θ)⁻¹ * diag10000GL)‖ =
      100 * (10000 ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ (-3 / 2 : ℝ) := by
  have hk_inv : (((rotO2 refl θ)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (rotO2 refl θ : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
    have hk := rotO2_mem_orthogonalGroup refl θ; rw [Matrix.mem_orthogonalGroup_iff] at hk
    have h1 := congrArg (fun M ↦ (((rotO2 refl θ)⁻¹ : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ) * M) hk
    rwa [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.one_mul,
      Matrix.mul_one, eq_comm] at h1
  have hrow0 : (((rotO2 refl θ)⁻¹ * diag10000GL : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 =
      10000 * Real.cos θ ∧
      (((rotO2 refl θ)⁻¹ * diag10000GL : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 =
        Real.sin θ := by
    rw [Units.val_mul, hk_inv, diag10000GL_coe]
    cases refl <;> [rw [rotO2_false_coe]; rw [rotO2_true_coe]] <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
  have hpos : 0 ≤ 10000 ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 := by positivity
  rw [sphericalInduced_def, show |(((rotO2 refl θ)⁻¹ * diag10000GL : GL (Fin 2) ℝ) :
        Matrix (Fin 2) (Fin 2) ℝ).det| = 10000 by
      rw [Units.val_mul, Matrix.det_mul, abs_mul,
        orthogonal_det_abs_eq_one_gl (orthogonal_inv_mem (rotO2_mem_orthogonalGroup refl θ)),
        one_mul, diag10000GL_coe, Matrix.det_fin_two_of]; norm_num,
    hrow0.1, hrow0.2, cpow_2I_exp, cpow_10000_one_half,
    show (10000 * Real.cos θ) ^ 2 + Real.sin θ ^ 2 =
      10000 ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 by ring,
    ← Complex.ofReal_cpow hpos, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg hpos _))]

private lemma theta_kernel_integral_le :
    (∑ refl : Bool, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ‖sphericalInduced (2 * Complex.I) 0 ((rotO2 refl θ)⁻¹ * diag10000GL)‖ₑ) ≤
      ENNReal.ofReal 33 := by
  let S : Set ℝ :=
    Icc (-Real.pi / 2 - 1 / 100) (-Real.pi / 2 + 1 / 100) ∪
      Icc (Real.pi / 2 - 1 / 100) (Real.pi / 2 + 1 / 100)
  have hpt : ∀ θ ∈ Ioo (-Real.pi) Real.pi,
      (10000 ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ (-3 / 2 : ℝ) ≤
        S.indicator (fun _ ↦ (4 : ℝ)) θ + 1 / 125000 := fun θ hθ ↦ by
    by_cases hS : θ ∈ S
    · rw [Set.indicator_of_mem hS]
      have hcos_le : |Real.cos θ| ≤ 1 / 100 := by
        rcases hS with h1 | h2
        · rw [← Real.sin_add_pi_div_two]
          exact Real.abs_sin_le_abs.trans (abs_le.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩)
        · rw [← Real.sin_pi_div_two_sub]
          exact Real.abs_sin_le_abs.trans (abs_le.mpr ⟨by linarith [h2.2], by linarith [h2.1]⟩)
      have hcos2 : Real.cos θ ^ 2 ≤ 1 / 10000 := by
        rw [← sq_abs]; linarith [pow_le_pow_left₀ (abs_nonneg _) hcos_le 2]
      have hbase : 1 / 2 ≤ 10000 ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.cos θ)]
      have h2_32 : (1 / 2 : ℝ) ^ (-3 / 2 : ℝ) ≤ 4 := by
        rw [one_div, Real.inv_rpow (by norm_num), ← Real.rpow_neg (by norm_num),
          show -(-3 / 2 : ℝ) = 3 / 2 by norm_num]
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (3 / 2 : ℝ) ≤ 2)).trans_eq (by norm_num)
      linarith [(Real.rpow_le_rpow_of_nonpos (by norm_num) hbase (by norm_num)).trans h2_32]
    · rw [Set.indicator_of_notMem hS, zero_add]
      have hsin_sq : ∀ t : ℝ, 1 / 100 < |t| → |t| ≤ Real.pi / 2 →
          (1 / 200 : ℝ) ^ 2 ≤ Real.sin t ^ 2 := fun t ht1 ht2 ↦ by
        have hm := Real.mul_le_sin (abs_nonneg t) ht2
        have hpi : (2 / 4 : ℝ) < 2 / Real.pi :=
          div_lt_div_of_pos_left (by norm_num) Real.pi_pos Real.pi_lt_four
        have h2 : (1 / 200 : ℝ) ≤ |Real.sin t| := by
          rw [Real.abs_sin_eq_sin_abs_of_abs_le_pi (ht2.trans (by linarith [Real.pi_pos]))]
          calc (1 / 200 : ℝ) = (2 / 4) * (1 / 100) := by norm_num
            _ ≤ (2 / Real.pi) * |t| := by gcongr
            _ ≤ Real.sin |t| := hm
        rw [← sq_abs (Real.sin t)]; exact pow_le_pow_left₀ (by norm_num) h2 2
      have hcos_sq : (1 / 200 : ℝ) ^ 2 ≤ Real.cos θ ^ 2 := by
        rcases le_or_gt 0 θ with h0 | h0
        · rw [← Real.sin_pi_div_two_sub θ]
          refine hsin_sq _ (lt_abs.mpr ?_) (abs_le.mpr ⟨by linarith [hθ.2], by linarith⟩)
          rcases not_and_or.mp (fun h ↦ hS (Or.inr h) :
              ¬ (Real.pi / 2 - 1 / 100 ≤ θ ∧ θ ≤ Real.pi / 2 + 1 / 100)) with h | h <;>
            [exact Or.inl (by linarith); exact Or.inr (by linarith)]
        · rw [← Real.sin_add_pi_div_two θ]
          refine hsin_sq _ (lt_abs.mpr ?_) (abs_le.mpr ⟨by linarith [hθ.1], by linarith⟩)
          rcases not_and_or.mp (fun h ↦ hS (Or.inl h) :
              ¬ (-Real.pi / 2 - 1 / 100 ≤ θ ∧ θ ≤ -Real.pi / 2 + 1 / 100)) with h | h <;>
            [exact Or.inr (by linarith); exact Or.inl (by linarith)]
      refine (Real.rpow_le_rpow_of_nonpos (by norm_num)
        (by linarith [sq_nonneg (Real.sin θ)] : 2500 ≤ 10000 ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2)
        (by norm_num)).trans_eq ?_
      rw [show (2500 : ℝ) = (50 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
  have hvolS : volume S ≤ ENNReal.ofReal (1 / 25) := (measure_union_le _ _).trans <| by
    rw [Real.volume_Icc, Real.volume_Icc,
      show -Real.pi / 2 + 1 / 100 - (-Real.pi / 2 - 1 / 100) = 1 / 50 by ring,
      show Real.pi / 2 + 1 / 100 - (Real.pi / 2 - 1 / 100) = 1 / 50 by ring,
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
  have h1 : (∫⁻ θ in Ioo (-Real.pi) Real.pi, S.indicator (fun _ ↦ ENNReal.ofReal 4) θ) ≤
      ENNReal.ofReal (4 / 25) := (setLIntegral_le_lintegral _ _).trans <| by
    rw [lintegral_indicator (measurableSet_Icc.union measurableSet_Icc), setLIntegral_const]
    exact (mul_le_mul_of_nonneg_left hvolS (by simp)).trans_eq
      (by rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num)
  have h2 : ENNReal.ofReal (1 / 125000) * volume (Ioo (-Real.pi) Real.pi) ≤
      ENNReal.ofReal (8 / 125000) := by
    rw [Real.volume_Ioo]
    exact (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal
      (by linarith [Real.pi_lt_four] : Real.pi - -Real.pi ≤ 8)) (by simp)).trans_eq
      (by rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num)
  have hsingle : ∀ refl : Bool, (∫⁻ θ in Ioo (-Real.pi) Real.pi,
      ‖sphericalInduced (2 * Complex.I) 0 ((rotO2 refl θ)⁻¹ * diag10000GL)‖ₑ) ≤
      ENNReal.ofReal (33 / 2) := fun refl ↦ by
    have hsplit : ∀ θ, ‖sphericalInduced (2 * Complex.I) 0 ((rotO2 refl θ)⁻¹ * diag10000GL)‖ₑ =
        ENNReal.ofReal 100 *
          ENNReal.ofReal ((10000 ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ (-3 / 2 : ℝ)) :=
      fun θ ↦ by rw [← ofReal_norm, sphericalInduced_2I_0_rotO2_inv_diag10000,
        ENNReal.ofReal_mul (by norm_num)]
    simp_rw [hsplit, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hbound : (∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal ((10000 ^ 2 * Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ (-3 / 2 : ℝ))) ≤
        ENNReal.ofReal (33 / 200) := by
      refine (setLIntegral_mono' (g := fun θ ↦ S.indicator (fun _ ↦ ENNReal.ofReal 4) θ +
          ENNReal.ofReal (1 / 125000)) measurableSet_Ioo fun θ hθ ↦
        (ENNReal.ofReal_le_ofReal (hpt θ hθ)).trans ?_).trans ?_
      · rw [ENNReal.ofReal_add (Set.indicator_nonneg (fun _ _ ↦ by norm_num) _) (by norm_num)]
        by_cases hs : θ ∈ S <;> simp [hs]
      · rw [lintegral_add_right _ measurable_const, setLIntegral_const]
        exact (add_le_add h1 h2).trans (by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by norm_num))
    exact (mul_le_mul_of_nonneg_left hbound (by simp)).trans_eq
      (by rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num)
  rw [Fintype.sum_bool]
  exact (add_le_add (hsingle true) (hsingle false)).trans_eq
    (by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num)

private lemma lintegral_sphericalInduced_left_mul_le :
    (∫⁻ g : GL (Fin 2) ℝ,
        ‖gl2ArchKernel 3 g * sphericalInduced (2 * Complex.I) 0 (g⁻¹ * diag10000GL)‖ₑ ∂gl2Haar) ≤
      ENNReal.ofReal (33 / 12) *
        ∫⁻ g : GL (Fin 2) ℝ,
          ‖gl2ArchKernel 3 g * sphericalInduced (2 * Complex.I) 0 g⁻¹‖ₑ ∂gl2Haar := by
  let B_core : ℝ≥0∞ :=
    ∫⁻ a₁ in Ioi (0 : ℝ), ∫⁻ a₂ in Ioi (0 : ℝ), ∫⁻ x : ℝ,
      ENNReal.ofReal (Real.pi⁻¹ * a₁ ^ (-2 : ℝ)) *
        ‖gl2ArchKernel 3 (lowerBorelGL a₁ a₂ x) *
          borelChar (2 * Complex.I) 0
            (((lowerBorelGL a₁ a₂ x)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ)‖ₑ
  have hfactor : ∀ h : GL (Fin 2) ℝ,
      (∀ refl : Bool, Measurable fun θ : ℝ ↦
        ‖sphericalInduced (2 * Complex.I) 0 ((rotO2 refl θ)⁻¹ * h)‖ₑ) →
      (∫⁻ g : GL (Fin 2) ℝ,
        ‖gl2ArchKernel 3 g * sphericalInduced (2 * Complex.I) 0 (g⁻¹ * h)‖ₑ ∂gl2Haar) =
      (∑ refl : Bool, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ‖sphericalInduced (2 * Complex.I) 0 ((rotO2 refl θ)⁻¹ * h)‖ₑ) * B_core := fun h hm_th ↦ by
    have hm : Measurable fun g : GL (Fin 2) ℝ ↦
        ‖gl2ArchKernel 3 g * sphericalInduced (2 * Complex.I) 0 (g⁻¹ * h)‖ₑ :=
      ((continuous_gl2ArchKernel 3).measurable.mul
        ((continuous_sphericalInduced (2 * Complex.I) 0).measurable.comp
          ((continuous_inv (G := GL (Fin 2) ℝ)).mul continuous_const).measurable)).eNorm
    rw [lintegral_gl2Haar_eq_iwasawa_lower hm]
    have hinner : ∀ refl : Bool, ∀ θ : ℝ,
        (∫⁻ a₁ in Ioi (0 : ℝ), ∫⁻ a₂ in Ioi (0 : ℝ), ∫⁻ x : ℝ,
          ENNReal.ofReal (Real.pi⁻¹ * a₁ ^ (-2 : ℝ)) *
            ‖gl2ArchKernel 3 (rotO2 refl θ * lowerBorelGL a₁ a₂ x) *
              sphericalInduced (2 * Complex.I) 0
                ((rotO2 refl θ * lowerBorelGL a₁ a₂ x)⁻¹ * h)‖ₑ) =
        ‖sphericalInduced (2 * Complex.I) 0 ((rotO2 refl θ)⁻¹ * h)‖ₑ * B_core := fun refl θ ↦ by
      rw [← lintegral_const_mul' _ _ eNorm_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun a₁ ha₁ ↦ ?_
      rw [← lintegral_const_mul' _ _ eNorm_ne_top]
      refine setLIntegral_congr_fun measurableSet_Ioi fun a₂ ha₂ ↦ ?_
      rw [← lintegral_const_mul' _ _ eNorm_ne_top]
      refine lintegral_congr fun x ↦ ?_
      have hb01 :
          (((lowerBorelGL a₁ a₂ x)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 = 0 := by
        rw [lowerBorelGL_inv_coe ha₁ ha₂ x]; rfl
      rw [gl2ArchKernel_orthogonal_mul 3 (rotO2 refl θ) _ (rotO2_mem_orthogonalGroup refl θ),
        mul_inv_rev, mul_assoc,
        isInPrincipalSeries_sphericalInduced (2 * Complex.I) 0 (lowerBorelGL a₁ a₂ x)⁻¹ hb01
          ((rotO2 refl θ)⁻¹ * h)]
      simp only [eNorm_mul]; ring
    simp_rw [hinner]; rw [Finset.sum_congr rfl fun refl _ ↦ lintegral_mul_const _ (hm_th refl),
      ← Finset.sum_mul]
  have hm_diag : ∀ refl : Bool, Measurable fun θ : ℝ ↦
      ‖sphericalInduced (2 * Complex.I) 0 ((rotO2 refl θ)⁻¹ * diag10000GL)‖ₑ := fun refl ↦ by
    simp_rw [← ofReal_norm, sphericalInduced_2I_0_rotO2_inv_diag10000]; fun_prop
  have h1_const : ∀ refl : Bool, ∀ θ : ℝ,
      ‖sphericalInduced (2 * Complex.I) 0 ((rotO2 refl θ)⁻¹ * 1)‖ₑ = 1 := fun refl θ ↦ by
    rw [mul_one, ← one_mul (rotO2 refl θ)⁻¹,
      sphericalInduced_mul_orthogonal (2 * Complex.I) 0 1 (rotO2 refl θ)⁻¹
        (orthogonal_inv_mem (rotO2_mem_orthogonalGroup refl θ)), sphericalInduced_one]; simp
  have h1_eq := hfactor 1 fun refl ↦ by simp_rw [h1_const refl]; exact measurable_const
  simp only [mul_one] at h1_eq
  have h1_norm : ∀ refl θ, ‖sphericalInduced (2 * Complex.I) 0 (rotO2 refl θ)⁻¹‖ₑ = 1 :=
    fun refl θ ↦ by simpa only [mul_one] using h1_const refl θ
  rw [hfactor diag10000GL hm_diag, h1_eq, show (∑ refl : Bool, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
      ‖sphericalInduced (2 * Complex.I) 0 (rotO2 refl θ)⁻¹‖ₑ) = ENNReal.ofReal (4 * Real.pi) from by
    simp_rw [h1_norm, setLIntegral_const, Real.volume_Ioo, one_mul, Fintype.sum_bool]
    rw [← ENNReal.ofReal_add (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    congr 1; ring]
  have h4pi_ge : ENNReal.ofReal 12 ≤ ENNReal.ofReal (4 * Real.pi) :=
    ENNReal.ofReal_le_ofReal (by linarith [Real.pi_gt_three])
  calc _ ≤ ENNReal.ofReal 33 * B_core := by gcongr; exact theta_kernel_integral_le
    _ = ENNReal.ofReal (33 / 12) * (ENNReal.ofReal 12 * B_core) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; congr 2; norm_num
    _ ≤ ENNReal.ofReal (33 / 12) * (ENNReal.ofReal (4 * Real.pi) * B_core) := by gcongr

private lemma norm_gl2ArchLFactor_3_2I_0_eq :
    ‖gl2ArchLFactor 3 (2 * Complex.I) 0‖ =
      (∫⁻ g : GL (Fin 2) ℝ,
        ‖gl2ArchKernel 3 g * sphericalInduced (2 * Complex.I) 0 g⁻¹‖ₑ ∂gl2Haar).toReal := by
  have h₁ : 0 < ((3 : ℂ) - Complex.I * (2 * Complex.I)).re := by simp; norm_num
  have h₂ : 0 < ((3 : ℂ) - Complex.I * (0 : ℂ)).re := by simp
  have hL_eval : gl2ArchLFactor 3 (2 * Complex.I) 0 =
      ∫ g : GL (Fin 2) ℝ, gl2ArchKernel 3 g * sphericalInduced (2 * Complex.I) 0 g⁻¹ ∂gl2Haar := by
    simpa only [gl2ArchOp_def, one_mul, sphericalInduced_one, mul_one] using
      (gl2ArchOp_sphericalInduced h₁ h₂ (1 : GL (Fin 2) ℝ)).symm
  let r : GL (Fin 2) ℝ → ℝ := fun g ↦
    |(g : Matrix (Fin 2) (Fin 2) ℝ).det| ^ (7 / 2 : ℝ) * Real.exp (-Real.pi * gramTrace g) *
      |((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det| ^ (1 / 2 : ℝ) *
      (((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 ^ 2 +
        ((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) 0 1 ^ 2) ^ (-3 / 2 : ℝ)
  have hr_eq : ∀ g : GL (Fin 2) ℝ,
      gl2ArchKernel 3 g * sphericalInduced (2 * Complex.I) 0 g⁻¹ = (r g : ℂ) := fun g ↦ by
    rw [gl2ArchKernel_def, sphericalInduced_def,
      show (3 : ℂ) + 1 / 2 = ((7 / 2 : ℝ) : ℂ) by push_cast; ring,
      show Complex.I * (0 : ℂ) + 1 / 2 = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, cpow_2I_exp,
      ← Complex.ofReal_cpow (abs_nonneg _), ← Complex.ofReal_cpow (abs_nonneg _),
      ← Complex.ofReal_cpow (by positivity)]
    change _ * ((Real.exp (-Real.pi * gramTrace g) : ℝ) : ℂ) * _ = _; push_cast [r]; ring
  have hr_nn : ∀ g : GL (Fin 2) ℝ, 0 ≤ r g := fun _ ↦ by dsimp only [r]; positivity
  have hr_int : Integrable r gl2Haar := by
    rw [show r = fun g ↦ (gl2ArchKernel 3 g * sphericalInduced (2 * Complex.I) 0 g⁻¹).re from
      funext fun g ↦ by rw [hr_eq g, Complex.ofReal_re]]
    exact Complex.reCLM.integrable_comp (integrable_gl2ArchOp_core h₁ h₂)
  have hre_int : gl2ArchLFactor 3 (2 * Complex.I) 0 =
      ((∫ g : GL (Fin 2) ℝ, r g ∂gl2Haar : ℝ) : ℂ) := by
    rw [hL_eval]; simp_rw [hr_eq]; exact Complex.ofRealCLM.integral_comp_comm hr_int
  rw [hre_int, Complex.norm_real, Real.norm_of_nonneg (integral_nonneg hr_nn),
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hr_nn) hr_int.aestronglyMeasurable]
  congr 1; exact lintegral_congr fun g ↦ by
    rw [← ofReal_norm, hr_eq g, Complex.norm_real, Real.norm_of_nonneg (hr_nn g)]

private lemma gl2ArchOpLeft_3_2I_0_ne :
    gl2ArchOpLeft 3 (gl2Eisenstein (2 * Complex.I) 0) diag10000GL ≠
      gl2ArchLFactor 3 (2 * Complex.I) 0 * gl2Eisenstein (2 * Complex.I) 0 diag10000GL := by
  intro heq
  let embZ : GL (Fin 2) ℤ →* GL (Fin 2) ℝ := Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ)
  have h₁ : 0 < ((3 : ℂ) - Complex.I * (2 * Complex.I)).re := by simp; norm_num
  have h₂ : 0 < ((3 : ℂ) - Complex.I * (0 : ℂ)).re := by simp
  have hγ : 1 < (2 * Complex.I - (0 : ℂ)).im := by simp
  have hL_ne : gl2ArchLFactor 3 (2 * Complex.I) 0 ≠ 0 := by
    rw [gl2ArchLFactor_def]
    exact mul_ne_zero (Complex.Gammaℝ_ne_zero_of_re_pos h₁) (Complex.Gammaℝ_ne_zero_of_re_pos h₂)
  have hPhi_norm : 100 ≤ ‖gl2Eisenstein (2 * Complex.I) 0 diag10000GL‖ :=
    eisenstein_2I_0_diag10000_re_ge.trans (Complex.re_le_norm _)
  have hRHS_pos : 0 < ‖gl2ArchLFactor 3 (2 * Complex.I) 0 *
      gl2Eisenstein (2 * Complex.I) 0 diag10000GL‖ := by
    rw [norm_mul]; exact mul_pos (norm_pos_iff.mpr hL_ne) (by linarith)
  by_cases hint : Integrable (fun g : GL (Fin 2) ℝ ↦
      gl2ArchKernel 3 g * gl2Eisenstein (2 * Complex.I) 0 (g⁻¹ * diag10000GL)) gl2Haar
  · let I_core : ℝ≥0∞ :=
      ∫⁻ g : GL (Fin 2) ℝ, ‖gl2ArchKernel 3 g * sphericalInduced (2 * Complex.I) 0 g⁻¹‖ₑ ∂gl2Haar
    let P := { p : ℤ × ℤ // IsPrimitiveRep p.1 p.2 }
    let term : P → GL (Fin 2) ℝ → ℂ := fun p g ↦ gl2ArchKernel 3 g *
      sphericalInduced (2 * Complex.I) 0 (embZ (primitiveRowRep p) * (g⁻¹ * diag10000GL))
    have hterm_lint : ∀ p : P, (∫⁻ g : GL (Fin 2) ℝ, ‖term p g‖ₑ ∂gl2Haar) =
        ‖gl2EisensteinTerm (2 * Complex.I) 0 1 p.1.2 p.1.1‖ₑ * ∫⁻ g' : GL (Fin 2) ℝ,
          ‖gl2ArchKernel 3 g' * sphericalInduced (2 * Complex.I) 0 ((g')⁻¹ * diag10000GL)‖ₑ
            ∂gl2Haar := fun p ↦ by
      obtain ⟨b, k, hb01, hk_orth, hrep_eq⟩ := iwasawa_BO_decomp (embZ (primitiveRowRep p))
      have hbc_eq : borelChar (2 * Complex.I) 0 b =
          gl2EisensteinTerm (2 * Complex.I) 0 1 p.1.2 p.1.1 := by
        have h1 := isInPrincipalSeries_sphericalInduced (2 * Complex.I) 0 b hb01 1
        rw [mul_one, sphericalInduced_one, mul_one] at h1
        rw [← h1, ← sphericalInduced_mul_orthogonal (2 * Complex.I) 0 b k hk_orth, ← hrep_eq,
          ← mul_one (embZ (primitiveRowRep p)),
          sphericalInduced_gl2Z_mul_eq_gl2EisensteinTerm (2 * Complex.I) 0 1 (primitiveRowRep p)
            (primitiveRowRep_entries p).1 (primitiveRowRep_entries p).2, Units.val_one]
      rw [← (measurePreserving_mul_right gl2Haar k).lintegral_comp_emb
          (Homeomorph.mulRight k).measurableEmbedding, ← lintegral_const_mul' _ _ eNorm_ne_top]
      exact lintegral_congr fun g' ↦ by
        dsimp only [term]; rw [hrep_eq, gl2ArchKernel_mul_orthogonal 3 g' k hk_orth, mul_inv_rev,
          mul_assoc b k (k⁻¹ * (g')⁻¹ * diag10000GL), ← mul_assoc k (k⁻¹ * (g')⁻¹) diag10000GL,
          ← mul_assoc k k⁻¹ (g')⁻¹, mul_inv_cancel, one_mul,
          isInPrincipalSeries_sphericalInduced (2 * Complex.I) 0 b hb01 ((g')⁻¹ * diag10000GL),
          hbc_eq]
        simp only [eNorm_mul]; ring
    have hterm_aem : ∀ p : P, AEMeasurable (fun g : GL (Fin 2) ℝ ↦ ‖term p g‖ₑ) gl2Haar :=
      fun p ↦ (((continuous_gl2ArchKernel 3).measurable.mul
        ((continuous_sphericalInduced (2 * Complex.I) 0).measurable.comp
          (continuous_const.mul ((continuous_inv (G := GL (Fin 2) ℝ)).mul
            continuous_const)).measurable)).eNorm).aemeasurable
    have hlint_le : (∫⁻ g : GL (Fin 2) ℝ, ‖gl2ArchKernel 3 g *
        gl2Eisenstein (2 * Complex.I) 0 (g⁻¹ * diag10000GL)‖ₑ ∂gl2Haar) ≤
        ENNReal.ofReal 16 * (ENNReal.ofReal (33 / 12) * I_core) := by
      refine ((lintegral_mono fun g ↦ by
        rw [gl2Eisenstein_eq_tsum_sphericalInduced (2 * Complex.I) 0 (g⁻¹ * diag10000GL)
          primitiveRowRep primitiveRowRep_entries, ← tsum_mul_left]
        exact eNorm_tsum_le_tsum_eNorm).trans_eq (lintegral_tsum hterm_aem)).trans ?_
      simp_rw [hterm_lint, ENNReal.tsum_mul_right]
      refine mul_le_mul' ?_ lintegral_sphericalInduced_left_mul_le
      rw [show (∑' p : P, ‖gl2EisensteinTerm (2 * Complex.I) 0 1 p.1.2 p.1.1‖ₑ) =
          ENNReal.ofReal (∑' p : P, ‖gl2EisensteinTerm (2 * Complex.I) 0 1 p.1.2 p.1.1‖) from by
        simp_rw [← ofReal_norm]; exact (ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _)
          (summable_gl2EisensteinTerm (2 * Complex.I) 0 hγ 1).norm).symm]
      exact ENNReal.ofReal_le_ofReal eisenstein_2I_0_one_sum_le
    have hLHS_le : ‖gl2ArchOpLeft 3 (gl2Eisenstein (2 * Complex.I) 0) diag10000GL‖ ≤
        44 * ‖gl2ArchLFactor 3 (2 * Complex.I) 0‖ := by
      have hnorm_int : ‖gl2ArchOpLeft 3 (gl2Eisenstein (2 * Complex.I) 0) diag10000GL‖ ≤
          (∫⁻ g : GL (Fin 2) ℝ, ‖gl2ArchKernel 3 g *
            gl2Eisenstein (2 * Complex.I) 0 (g⁻¹ * diag10000GL)‖ₑ ∂gl2Haar).toReal := by
        rw [gl2ArchOpLeft_def]; refine (norm_integral_le_integral_norm _).trans_eq ?_
        rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ norm_nonneg _)
          hint.norm.aestronglyMeasurable]; congr 1; exact lintegral_congr fun _ ↦ ofReal_norm _
      refine hnorm_int.trans ((ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hasFiniteIntegral_iff_eNorm.mp
          (integrable_gl2ArchOp_core h₁ h₂).hasFiniteIntegral).ne)) hlint_le).trans ?_)
      rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num),
        ENNReal.toReal_ofReal (by norm_num), ← norm_gl2ArchLFactor_3_2I_0_eq]; linarith
    have hLHS_eq : ‖gl2ArchOpLeft 3 (gl2Eisenstein (2 * Complex.I) 0) diag10000GL‖ =
        ‖gl2ArchLFactor 3 (2 * Complex.I) 0‖ *
          ‖gl2Eisenstein (2 * Complex.I) 0 diag10000GL‖ := by rw [← norm_mul, heq]
    nlinarith [norm_pos_iff.mpr hL_ne, norm_nonneg (gl2ArchLFactor 3 (2 * Complex.I) 0)]
  · rw [gl2ArchOpLeft_def, integral_undef hint] at heq
    have h0 := congrArg norm heq; rw [norm_zero] at h0; linarith

private lemma gl2Eisenstein_threeI_I (g : GL (Fin 2) ℝ) :
    gl2Eisenstein (3 * Complex.I) Complex.I g =
      ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ)⁻¹ *
        gl2Eisenstein (2 * Complex.I) 0 g := by
  rw [gl2Eisenstein_def, gl2Eisenstein_def, ← tsum_mul_left]
  refine tsum_congr fun p ↦ ?_
  have hne : ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (abs_pos.mpr g.det_ne_zero).ne'
  simp only [gl2EisensteinTerm_def]
  rw [show (3 * Complex.I - Complex.I : ℂ) = 2 * Complex.I - 0 by ring, ← mul_assoc,
    show Complex.I * Complex.I + 1 / 2 = -1 + (Complex.I * 0 + 1 / 2) by
      rw [Complex.I_mul_I]; ring, Complex.cpow_add _ _ hne, Complex.cpow_neg_one]

/-- Counterexample showing that literal left convolution `gl2ArchOpLeft` from eq. (4.19)
(`HBGL2Qv2.tex:1890`) fails to have `gl2Eisenstein (3 * Complex.I) Complex.I` as an eigenfunction
with eigenvalue `gl2ArchLFactor 2 (3 * Complex.I) Complex.I` at the in-domain parameter
`γ = (3i, i)` (`Im(γ₁) = 3 ≠ 0`, `Im(γ₂) = 1 ≠ 0`). -/
theorem gl2ArchOpLeft_gl2Eisenstein_ne :
    ∃ gTilde : GL (Fin 2) ℝ,
      gl2ArchOpLeft 2 (gl2Eisenstein (3 * Complex.I) Complex.I) gTilde ≠
        gl2ArchLFactor 2 (3 * Complex.I) Complex.I *
          gl2Eisenstein (3 * Complex.I) Complex.I gTilde := by
  refine ⟨diag10000GL, fun heq ↦ gl2ArchOpLeft_3_2I_0_ne ?_⟩
  have hker : ∀ g : GL (Fin 2) ℝ, gl2ArchKernel 2 g =
      ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ)⁻¹ * gl2ArchKernel 3 g := fun g ↦ by
    have hne : ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (abs_pos.mpr g.det_ne_zero).ne'
    simp only [gl2ArchKernel_def, ← mul_assoc, show (2 : ℂ) + 1 / 2 = -1 + (3 + 1 / 2) by ring,
      Complex.cpow_add _ _ hne, Complex.cpow_neg_one]
  have hOp : gl2ArchOpLeft 2 (gl2Eisenstein (3 * Complex.I) Complex.I) diag10000GL =
      (10000 : ℂ)⁻¹ * gl2ArchOpLeft 3 (gl2Eisenstein (2 * Complex.I) 0) diag10000GL := by
    rw [gl2ArchOpLeft_def, gl2ArchOpLeft_def, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun g ↦ ?_); dsimp only
    have hne : ((|(g : Matrix (Fin 2) (Fin 2) ℝ).det| : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (abs_pos.mpr g.det_ne_zero).ne'
    have hdet_inv : |((g⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det| =
        |(g : Matrix (Fin 2) (Fin 2) ℝ).det|⁻¹ :=
      eq_inv_of_mul_eq_one_left <| by
        rw [← abs_mul, ← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.det_one, abs_one]
    have hdet_mul : |((g⁻¹ * diag10000GL : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det| =
        |(g : Matrix (Fin 2) (Fin 2) ℝ).det|⁻¹ * 10000 := by
      rw [Units.val_mul, Matrix.det_mul, abs_mul, hdet_inv, diag10000GL_coe,
        Matrix.det_fin_two_of]; norm_num
    rw [hker, gl2Eisenstein_threeI_I, hdet_mul, Complex.ofReal_mul, Complex.ofReal_inv, mul_inv,
      inv_inv, Complex.ofReal_ofNat]; field_simp [hne]
  have hL : gl2ArchLFactor 2 (3 * Complex.I) Complex.I = gl2ArchLFactor 3 (2 * Complex.I) 0 := by
    simp only [gl2ArchLFactor_def, show (2 : ℂ) - Complex.I * (3 * Complex.I) =
        3 - Complex.I * (2 * Complex.I) by ring_nf; rw [Complex.I_sq]; ring,
      show (2 : ℂ) - Complex.I * Complex.I = 3 - Complex.I * 0 by ring_nf; rw [Complex.I_sq]; ring]
  have hPhi : gl2Eisenstein (3 * Complex.I) Complex.I diag10000GL =
      (10000 : ℂ)⁻¹ * gl2Eisenstein (2 * Complex.I) 0 diag10000GL := by
    rw [gl2Eisenstein_threeI_I, show |(diag10000GL : Matrix (Fin 2) (Fin 2) ℝ).det| = 10000 by
      rw [diag10000GL_coe, Matrix.det_fin_two_of]; norm_num]; norm_num
  rw [hOp, hL, hPhi, mul_left_comm] at heq
  exact mul_left_cancel₀ (by norm_num : (10000 : ℂ)⁻¹ ≠ 0) heq

end HeckeBaxter
end Papers.arxiv_2507_09979
