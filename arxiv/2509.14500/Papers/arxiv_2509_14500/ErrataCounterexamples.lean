module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Coyle, Nilima Nigam, "The whys and
   hows of conditioning of DG plane wave Trefftz methods: a single element", arXiv:2509.14500v1,
   https://arxiv.org/abs/2509.14500. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_14500.BestCirculant
public import Papers.arxiv_2509_14500.DiskConditioning
public import Papers.arxiv_2509_14500.SingleElemDG

import PaperLib.Analysis.CompactAbelianProjection.BesselEllOne
import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Formalization Notes Counterexamples

Explicit counterexample theorems refuting literal typos and scaling discrepancies in Joseph Coyle
and Nilima Nigam, *"The whys and hows of conditioning of DG plane wave Trefftz methods: a single
element"*, `arXiv:2509.14500v1`. All results are proved under standard Lean axioms on the genuine
analytic and matrix carriers of the formalization.

## Main declarations

- `erratum_eq_ell_flux_inconsistency`, `erratum_eq_grad_extra_h`,
  `erratum_besselIntegral_prefactor`, `erratum_integralconvertp_odd_sign`,
  `erratum_cdecomp_non_symmetric`, `erratum_dft_quadrature_aliasing`,
  `erratum_disk_entry_scaling`, `erratum_mass_spectrum_lambda0_sin`,
  `erratum_trapezoidal_exp_denom`, `erratum_cross_spectrum_sin_nested`,
  `erratum_cross_secondDeriv_sign`, `erratum_stiffness_spectrum_extra_pi`,
  `erratum_stiffness_cond_order`, `erratum_eqsum1_bCoeff_sign`,
  `erratum_systemMatrix_conj_not_hermitian`.
-/

public section

noncomputable section

namespace Papers.arxiv_2509_14500

open Complex Filter InnerProductSpace Laplacian MeasureTheory Topology
open scoped BigOperators ComplexConjugate Matrix RealInnerProductSpace

/-! ### Auxiliary Analytic Lemmas -/

private lemma integral_exp_I_int_mul_two_pi {k : ℤ} (hk : k ≠ 0) :
    ∫ t in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * t) = 0 := by
  have hkC : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hk)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s : ℝ ↦ (Complex.I * (k : ℂ))⁻¹ * Complex.exp (Complex.I * (k : ℂ) * s))
        (Complex.exp (Complex.I * (k : ℂ) * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Complex.I * (k : ℂ) * (s : ℂ)) (Complex.I * (k : ℂ)) t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (Complex.I * (k : ℂ))
    exact (((Complex.hasDerivAt_exp _).comp t h1).const_mul (Complex.I * (k : ℂ))⁻¹).congr_deriv
      (by field_simp [hkC])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable _ _),
    show Complex.I * (k : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
      (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I k, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

private lemma integral_cos_sq_two_pi :
    ∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos x ^ 2 = Real.pi := by
  rw [show (fun x : ℝ ↦ Real.cos x ^ 2) = fun x ↦ (1 + Real.cos (2 * x)) / 2 by
      ext x; linarith [Real.cos_two_mul x]]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s : ℝ ↦ s / 2 + Real.sin (2 * s) / 4) ((1 + Real.cos (2 * x)) / 2) x :=
    fun x _ ↦ (((hasDerivAt_id' x).div_const 2).add
      (((Real.hasDerivAt_sin (2 * x)).comp x
        (by simpa using (hasDerivAt_id' x).const_mul (2 : ℝ))).div_const 4)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    show Real.sin (2 * (2 * Real.pi)) = 0 by
      rw [show 2 * (2 * Real.pi) = (4 : ℤ) * Real.pi by push_cast; ring]
      exact Real.sin_int_mul_pi 4]
  simp

private lemma integral_sin_sq_pi_div_two :
    ∫ x in (0 : ℝ)..(Real.pi / 2), Real.sin x ^ 2 = Real.pi / 4 := by
  rw [show (fun x : ℝ ↦ Real.sin x ^ 2) = fun x ↦ (1 - Real.cos (2 * x)) / 2 by
      ext x; linarith [Real.cos_two_mul' x, Real.sin_sq_add_cos_sq x]]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
      HasDerivAt (fun s : ℝ ↦ s / 2 - Real.sin (2 * s) / 4) ((1 - Real.cos (2 * x)) / 2) x :=
    fun x _ ↦ (((hasDerivAt_id' x).div_const 2).sub
      (((Real.hasDerivAt_sin (2 * x)).comp x
        (by simpa using (hasDerivAt_id' x).const_mul (2 : ℝ))).div_const 4)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable _ _),
    show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi]
  simp; ring

private lemma besselJ_zero_eq_one : Real.besselJ 0 0 = 1 := by
  linarith [Real.besselJ_zero_bounds_of_abs_le_two (t := 0) (by norm_num)]

private lemma besselJ_one_one_pos : 0 < Real.besselJ 1 1 := by
  have h := (Real.besselJ_natCast_bounds_of_mem_Icc 1 (t := 1) (by norm_num)).1
  norm_num at h; linarith

private lemma besselJ_two_zero : Real.besselJ 2 0 = 0 := by
  have h := abs_besselJ_nat_le_pow_div_factorial 2 0
  rw [Nat.cast_ofNat] at h
  exact abs_nonpos_iff.mp (h.trans (by norm_num))

/-! ### 1. Single-Element DG Flux, Normal Derivative, and Bessel Integrals -/

/-- Counterexample to the literal $\omega^{-1}$ boundary flux scaling in `\label{eq_ell}`:
at $\kappa = 1$, $\omega = 2$, $\delta = 1/2$, $h = 1$, the plane wave $u = \varphi_0$ solves
$\Delta u + \kappa^2 u = 0$ and satisfies the repaired DG identity $\mathcal{A}_K(u, u) =
\ell_K(g, u)$ with $g = \nabla u \cdot \mathbf{n} + i \kappa u$, yet violates the literal
$\omega^{-1}$-scaled functional. -/
theorem erratum_eq_ell_flux_inconsistency :
    let u := planeWave 1 0 (evenDir 1 0)
    (∀ x : EuclideanSpace ℝ (Fin 2), Δ u x + (1 : ℂ) ^ 2 * u x = 0) ∧
      singleElemDGForm (diskBoundary 1) 1 (1 / 2) u u =
        singleElemDGRHS (diskBoundary 1) 1 (1 / 2) (robinBoundaryData 1 u) u ∧
      singleElemDGForm (diskBoundary 1) 1 (1 / 2) u u ≠
        boundaryLineIntegral (diskBoundary 1) fun x n ↦
          Complex.I * ((2 : ℝ) : ℂ)⁻¹ * ((1 / 2 : ℝ) : ℂ) *
              robinBoundaryData 1 u x n * star (normalDeriv u x n) +
            ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) * robinBoundaryData 1 u x n * star (u x) := by
  intro u
  have hu_pde : ∀ x : EuclideanSpace ℝ (Fin 2), Δ u x + (1 : ℂ) ^ 2 * u x = 0 :=
    laplacian_planeWave_add_sq_mul 1 0 (evenDir 1 0) (norm_evenDir 1 0)
  have hnd : ∀ t : ℝ, normalDeriv u (polarVec 1 t) (polarVec 1 t) =
      Complex.I * u (polarVec 1 t) * (Real.cos t : ℂ) := fun t ↦ by
    simpa [u, dirAngle_zero, Real.cos_neg] using
      normalDeriv_planeWave_evenDir 1 1 0 (polarVec 1 t) 0 t
  have hu_star : ∀ t : ℝ, u (polarVec 1 t) * star (u (polarVec 1 t)) = 1 := fun t ↦
    planeWave_mul_star_self 1 0 (evenDir 1 0) (polarVec 1 t)
  have hcos_int : ∫ t in (0 : ℝ)..(2 * Real.pi), (Real.cos t : ℂ) = 0 := by
    rw [intervalIntegral.integral_ofReal, integral_cos, Real.sin_two_pi, Real.sin_zero, sub_self,
      Complex.ofReal_zero]
  have hcos_sq_int : ∫ t in (0 : ℝ)..(2 * Real.pi), ((Real.cos t : ℂ) ^ 2) = (Real.pi : ℂ) := by
    rw [show (fun t : ℝ ↦ (Real.cos t : ℂ) ^ 2) = fun t ↦ ((Real.cos t ^ 2 : ℝ) : ℂ) by
        ext t; push_cast; rfl,
      intervalIntegral.integral_ofReal, integral_cos_sq_two_pi]
  have hst : ∀ t : ℝ, star (Complex.I * u (polarVec 1 t) * (Real.cos t : ℂ)) =
      -Complex.I * star (u (polarVec 1 t)) * (Real.cos t : ℂ) := fun t ↦ by
    rw [star_mul, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      ← Complex.star_def]; ring
  have hA_eq_L : singleElemDGForm (diskBoundary 1) 1 (1 / 2) u u =
      singleElemDGRHS (diskBoundary 1) 1 (1 / 2) (robinBoundaryData 1 u) u := by
    apply sub_eq_zero.mp
    rw [singleElemDGForm_sub_singleElemDGRHS_robinBoundaryData
      (isRegularC1Boundary_diskBoundary one_ne_zero) one_ne_zero (1 / 2)
      (contDiff_planeWave _ _ _) (contDiff_planeWave _ _ _),
      diskBoundary_def, boundaryLineIntegral_singleton]
    have hcongr : ∫ t in (0 : ℝ)..(2 * Real.pi),
        (u (polarVec 1 t) * star (normalDeriv u (polarVec 1 t)
            (curveOutwardNormal (fun s ↦ polarVec 1 s) t)) -
          normalDeriv u (polarVec 1 t) (curveOutwardNormal (fun s ↦ polarVec 1 s) t) *
            star (u (polarVec 1 t))) * (curveSpeed (fun s ↦ polarVec 1 s) t : ℂ) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), (-2 * Complex.I) * (Real.cos t : ℂ) :=
      intervalIntegral.integral_congr fun t _ ↦ by
        rw [curveSpeed_polarVec one_pos, Complex.ofReal_one, curveOutwardNormal_polarVec one_pos,
          hnd t, hst t]
        linear_combination (-2 * Complex.I * (Real.cos t : ℂ)) * hu_star t
    rw [hcongr, intervalIntegral.integral_const_mul, hcos_int, mul_zero]
  refine ⟨hu_pde, hA_eq_L, ?_⟩
  let F : ℂ → ℝ → ℂ := fun c t ↦
    (Complex.I * c * ((1 / 2 : ℝ) : ℂ) *
        robinBoundaryData 1 u (polarVec 1 t) (curveOutwardNormal (fun s ↦ polarVec 1 s) t) *
        star (normalDeriv u (polarVec 1 t) (curveOutwardNormal (fun s ↦ polarVec 1 s) t)) +
      ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) *
        robinBoundaryData 1 u (polarVec 1 t) (curveOutwardNormal (fun s ↦ polarVec 1 s) t) *
        star (u (polarVec 1 t))) * (curveSpeed (fun s ↦ polarVec 1 s) t : ℂ)
  have hF_eval : ∀ c : ℂ, ∫ t in (0 : ℝ)..(2 * Real.pi), F c t =
      (Complex.I * c / 2) * (Real.pi : ℂ) + Complex.I * (Real.pi : ℂ) := fun c ↦ by
    have hcongr : ∫ t in (0 : ℝ)..(2 * Real.pi), F c t = ∫ t in (0 : ℝ)..(2 * Real.pi),
        ((Complex.I * c / 2) * (Real.cos t : ℂ) ^ 2 +
          (Complex.I * c / 2 + Complex.I / 2) * (Real.cos t : ℂ) + Complex.I / 2) :=
      intervalIntegral.integral_congr fun t _ ↦ by
        dsimp only [F]
        rw [curveSpeed_polarVec one_pos, Complex.ofReal_one, curveOutwardNormal_polarVec one_pos,
          robinBoundaryData_def, hnd t, hst t,
          show ((1 - (1 / 2 : ℝ) : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num,
          show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num, Complex.ofReal_one]
        linear_combination
          (Complex.I * c * (1 / 2 : ℂ) * (Real.cos t : ℂ) ^ 2 +
            Complex.I * c * (1 / 2 : ℂ) * (Real.cos t : ℂ) +
            (1 / 2 : ℂ) * Complex.I * (Real.cos t : ℂ) + (1 / 2 : ℂ) * Complex.I) * hu_star t +
          (-Complex.I * c * (1 / 2 : ℂ) * u (polarVec 1 t) * star (u (polarVec 1 t)) *
            ((Real.cos t : ℂ) ^ 2 + (Real.cos t : ℂ))) * Complex.I_sq
    rw [hcongr,
      intervalIntegral.integral_add
        (((by fun_prop : Continuous _).intervalIntegrable _ _).add
          ((by fun_prop : Continuous _).intervalIntegrable _ _)) intervalIntegrable_const,
      intervalIntegral.integral_add ((by fun_prop : Continuous _).intervalIntegrable _ _)
        ((by fun_prop : Continuous _).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hcos_sq_int, hcos_int, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
    push_cast; ring
  rw [hA_eq_L, singleElemDGRHS_def, diskBoundary_def, boundaryLineIntegral_singleton,
    boundaryLineIntegral_singleton]
  change (∫ t in (0 : ℝ)..(2 * Real.pi), F (1 : ℂ)⁻¹ t) ≠
    ∫ t in (0 : ℝ)..(2 * Real.pi), F ((2 : ℝ) : ℂ)⁻¹ t
  rw [hF_eval (1 : ℂ)⁻¹, hF_eval ((2 : ℝ) : ℂ)⁻¹]
  intro heq
  have hmul : Complex.I * (Real.pi : ℂ) = 0 := by
    push_cast at heq; linear_combination 4 * heq
  exact mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hmul

/-- Counterexample to the extraneous radius factor $h$ in `\label{eq:grad}`:
at $\kappa = 1$, $h = 2$, $p = 1$, $m = 0$, $t = 0$, the Euclidean normal derivative
$\nabla \varphi_0(2, 0) \cdot (1, 0)$ equals $i \varphi_0(2, 0)$ rather than
$2 i \varphi_0(2, 0)$. -/
theorem erratum_eq_grad_extra_h :
    normalDeriv (planeWave 1 0 (evenDir 1 0)) (polarVec 2 0) (polarVec 1 0) ≠
      Complex.I * (1 : ℂ) * (2 : ℂ) * planeWave 1 0 (evenDir 1 0) (polarVec 2 0) *
        (Real.cos (dirAngle 1 0 - 0) : ℂ) := by
  rw [normalDeriv_planeWave_evenDir]
  intro h
  have hcos : (Real.cos (dirAngle 1 0 - 0) : ℂ) = 1 := by simp [dirAngle_zero]
  rw [hcos, mul_one, mul_one, Complex.ofReal_one] at h
  have hzero : Complex.I * planeWave 1 0 (evenDir 1 0) (polarVec 2 0) = 0 := by
    linear_combination -h
  exact mul_ne_zero Complex.I_ne_zero (planeWave_ne_zero 1 0 (evenDir 1 0) (polarVec 2 0)) hzero

/-- Counterexample to the missing factor of $2$ in the denominator of `\label{BesselIntegral}`:
at $n = 0, x = 0$, $\pi^{-1} \int_0^{2\pi} \cos(0 \sin t - 0 t)\,dt = 2 \neq 1 = J_0(0)$. -/
theorem erratum_besselIntegral_prefactor :
    (Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.cos (0 * Real.sin t - ((0 : ℤ) : ℝ) * t) = 2 ∧
      Real.besselJ (0 : ℤ) 0 = 1 ∧
      (Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.cos (0 * Real.sin t - ((0 : ℤ) : ℝ) * t) ≠ Real.besselJ (0 : ℤ) 0 := by
  have hint : (Real.pi)⁻¹ * ∫ t in (0 : ℝ)..(2 * Real.pi),
      Real.cos (0 * Real.sin t - ((0 : ℤ) : ℝ) * t) = 2 := by
    simp only [zero_mul, Int.cast_zero, sub_self, Real.cos_zero, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul, mul_one]
    field_simp [Real.pi_ne_zero]
  have hj0 : Real.besselJ (0 : ℤ) 0 = 1 := by simp
  refine ⟨hint, hj0, ?_⟩
  rw [hint, hj0]
  norm_num

/-- Counterexample to the positive sign in the odd-$q$ case of `\label{eq:integralconvertp}`:
at $q = 1, A = 1, \beta_1 = \pi / 2, \beta_2 = 0$, the integral equals $-2\pi i J_1(1)$ rather
than $+2\pi i J_1(1)$. -/
theorem erratum_integralconvertp_odd_sign :
    ∫ t in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * (1 : ℂ) * Real.sin (t - Real.pi / 2)) *
          (Real.cos ((1 : ℤ) * t - 0) : ℂ) ≠
      2 * Real.pi * Complex.I * (Real.besselJ (1 : ℤ) 1 : ℂ) *
        (Real.sin ((1 : ℤ) * (Real.pi / 2) - 0) : ℂ) := by
  have hint := integral_exp_sin_mul_cos_of_odd 1 (Real.pi / 2) 0 odd_one
  rw [Complex.ofReal_one] at hint; rw [hint]
  intro h
  rw [show Real.sin ((1 : ℤ) * (Real.pi / 2) - 0) = 1 by simp, Complex.ofReal_one, mul_one,
    mul_one] at h
  have hzero : 4 * (Real.pi : ℂ) * Complex.I * (Real.besselJ (1 : ℤ) 1 : ℂ) = 0 := by
    linear_combination -h
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hj1 : (Real.besselJ (1 : ℤ) 1 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by simpa using besselJ_one_one_pos.ne')
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero) hj1 hzero

/-! ### 2. Circulant Diagonalization, DFT Quadrature, and Disk Matrix Scalings -/

/-- Counterexample to `\label{eq:cdecomp}` for non-symmetric circulant matrices:
for the $3 \times 3$ shift circulant matrix $C = \mathrm{rowCirculant}(0, 1, 0)$, the matrix
$F^* \Lambda F$ equals $C^\top \neq C$. -/
theorem erratum_cdecomp_non_symmetric :
    let C : Matrix (Fin 3) (Fin 3) ℂ := Matrix.rowCirculant ![(0 : ℂ), 1, 0]
    IsCirculantMatrix C ∧ (unitaryDFT 3)ᴴ * diagEigMatrix C * unitaryDFT 3 ≠ C := by
  intro C
  have hC : IsCirculantMatrix C := (isCirculantMatrix_iff C).mpr ⟨![(0 : ℂ), 1, 0], rfl⟩
  refine ⟨hC, ?_⟩
  have hU_symm : (unitaryDFT 3)ᵀ = unitaryDFT 3 := by
    ext m q; simp only [Matrix.transpose_apply, unitaryDFT_apply, circulantEigvec_apply]
    rw [exp_neg_I_mul_dirAngle_comm q m]
  have hU_ct : ((unitaryDFT 3)ᴴ)ᵀ = (unitaryDFT 3)ᴴ := by
    ext i j; simp only [Matrix.transpose_apply, Matrix.conjTranspose_apply]
    have h := congrFun (congrFun hU_symm j) i; simp only [Matrix.transpose_apply] at h; rw [h]
  have hct : (unitaryDFT 3)ᴴ * diagEigMatrix C * unitaryDFT 3 = Cᵀ := by
    have hspec := hC.eq_spectralCirculant
    rw [spectralCirculant_def, ← diagEigMatrix_def] at hspec
    have ht := congrArg Matrix.transpose hspec
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hU_ct, hU_symm,
      diagEigMatrix_def, Matrix.diagonal_transpose, ← diagEigMatrix_def, ← Matrix.mul_assoc] at ht
    exact ht.symm
  rw [hct]; intro heq
  have h01 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ ↦ M 0 1) heq
  simp [C, Matrix.rowCirculant_apply] at h01

/-- Counterexample to the unrestricted DFT quadrature range $|j|, |q| \le p - 1$:
at $p = 2, j = -1, q = 1$, both indices satisfy $|j|, |q| \le p - 1$, yet the discrete DFT sum
equals $2$ while the continuous Fourier integral equals $0$. -/
theorem erratum_dft_quadrature_aliasing :
    let p : ℕ := 2
    let j : ℤ := -1
    let q : Fin 2 := ⟨1, by decide⟩
    |j| ≤ (p : ℤ) - 1 ∧ |(q.1 : ℤ)| ≤ (p : ℤ) - 1 ∧
      (∑ r : Fin 2, Complex.exp (Complex.I * (j : ℂ) * (dirAngle 2 r.1 : ℂ)) *
          Complex.exp (-Complex.I * (q.1 : ℂ) * (dirAngle 2 r.1 : ℂ))) = 2 ∧
      ((2 : ℝ) / (2 * Real.pi) : ℂ) *
          (∫ x in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * (j : ℂ) * x) *
              Complex.exp (-Complex.I * (q.1 : ℂ) * x)) = 0 ∧
      (∑ r : Fin 2, Complex.exp (Complex.I * (j : ℂ) * (dirAngle 2 r.1 : ℂ)) *
          Complex.exp (-Complex.I * (q.1 : ℂ) * (dirAngle 2 r.1 : ℂ))) ≠
        ((2 : ℝ) / (2 * Real.pi) : ℂ) *
          (∫ x in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (Complex.I * (j : ℂ) * x) *
              Complex.exp (-Complex.I * (q.1 : ℂ) * x)) := by
  intro p j q
  have hsum : (∑ r : Fin 2, Complex.exp (Complex.I * (j : ℂ) * (dirAngle 2 r.1 : ℂ)) *
        Complex.exp (-Complex.I * (q.1 : ℂ) * (dirAngle 2 r.1 : ℂ))) = 2 := by
    rw [Fin.sum_univ_two]
    simp only [j, q, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Int.cast_neg,
      Int.cast_one, dirAngle_zero, show dirAngle 2 1 = Real.pi by simp [dirAngle_def],
      Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul]
    rw [← Complex.exp_add, show Complex.I * -1 * (Real.pi : ℂ) + -Complex.I * 1 * (Real.pi : ℂ) =
        ((-1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
    norm_num
  have hint : ∫ x in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * (j : ℂ) * x) *
        Complex.exp (-Complex.I * (q.1 : ℂ) * x) = 0 := by
    rw [show (fun x : ℝ ↦ Complex.exp (Complex.I * (j : ℂ) * x) *
          Complex.exp (-Complex.I * (q.1 : ℂ) * x)) =
        fun (x : ℝ) ↦ Complex.exp (Complex.I * ((-2 : ℤ) : ℂ) * x) by
          ext x; rw [← Complex.exp_add]; congr 1
          simp only [j, q, Int.cast_neg, Int.cast_one, Nat.cast_one, Int.cast_ofNat]; ring]
    exact integral_exp_I_int_mul_two_pi (by decide)
  refine ⟨by norm_num [p, j], by norm_num [p, q], hsum, by rw [hint, mul_zero], ?_⟩
  rw [hsum, hint, mul_zero]; norm_num

/-- Counterexample to the literal $h^2$ and $h^3$ scalings (and sign of
$\mathtt{S}^{\mathrm{disk}}$) in `\label{eq:Sdiskentry}` and `\label{eq:Ddiskentry}`:
at $h = 2$, $\mathtt{S}^{\mathrm{disk}}_{1,0}(1/2, 2, 6) = -\pi J_1(1) \neq 2\pi J_1(1)$ and
$\mathtt{D}^{\mathrm{disk}}_{0,0}(1, 2, 1) = 2\pi \neq 8\pi$. -/
theorem erratum_disk_entry_scaling :
    diskCrossMatrix (1 / 2) 2 6 1 0 ≠
        ((Real.pi * (1 / 2) * 2 ^ 2 * aCoeff 6 ((1 : ℤ) - 0) *
          Real.besselJ 1 ((1 / 2) * 2 * aCoeff 6 ((1 : ℤ) - 0)) : ℝ) : ℂ) ∧
      diskStiffnessMatrix 1 2 1 0 0 ≠
        ((Real.pi * 1 ^ 2 * 2 ^ 3 *
          (Real.besselJ 0 0 * Real.cos 0 + Real.besselJ 2 0) : ℝ) : ℂ) := by
  constructor
  · rw [diskCrossMatrix_apply (by norm_num : (0 : ℝ) < 2) (1 : Fin 6) (0 : Fin 6)]
    have ha : aCoeff 6 ((1 : ℤ) - 0) = 1 := by
      rw [sub_zero, aCoeff_def, dirAngle_def,
        show 2 * Real.pi * ((1 : ℤ) : ℝ) / (6 : ℕ) / 2 = Real.pi / 6 by push_cast; ring,
        Real.sin_pi_div_six]; norm_num
    simp only [Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero, ha]
    intro h
    have hr := Complex.ofReal_injective h
    norm_num at hr; linarith [mul_pos Real.pi_pos besselJ_one_one_pos]
  · rw [diskStiffnessMatrix_apply (by norm_num : (0 : ℝ) < 2) (0 : Fin 1) (0 : Fin 1)]
    simp only [Fin.val_zero, Nat.cast_zero, Int.cast_zero, sub_self, aCoeff_zero, mul_zero,
      Real.cos_zero, besselJ_zero_eq_one, besselJ_two_zero]
    intro h; have hr := Complex.ofReal_injective h; norm_num at hr

/-- Counterexample to the misparenthesized $\lambda_0(\mathtt{M}^{\mathrm{disk}})$ formula in
`\label{thm:mass_spectrum}` item 2:
the literal integral $\int_0^{2\pi} J_0(2\kappa h) \sin x\,dx$ vanishes identically, whereas
$\lambda_0(\mathtt{M}^{\mathrm{disk}}) > 0$ for all $\kappa \neq 0$, $h > 0$, $p \ge 1$. -/
theorem erratum_mass_spectrum_lambda0_sin {κ h : ℝ} (hκ : κ ≠ 0) (hh : 0 < h)
    {p : ℕ} [NeZero p] :
    (p : ℝ) * h * ∫ x in (0 : ℝ)..(2 * Real.pi), Real.besselJ 0 (2 * κ * h) * Real.sin x = 0 ∧
      0 < (circulantEig (diskMassMatrix κ h p) 0).re ∧
      (p : ℝ) * h * ∫ x in (0 : ℝ)..(2 * Real.pi), Real.besselJ 0 (2 * κ * h) * Real.sin x ≠
        (circulantEig (diskMassMatrix κ h p) 0).re := by
  have hzero : (p : ℝ) * h * ∫ x in (0 : ℝ)..(2 * Real.pi),
      Real.besselJ 0 (2 * κ * h) * Real.sin x = 0 := by
    rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_two_pi, Real.cos_zero,
      sub_self, mul_zero, mul_zero]
  have hpos := circulantEig_diskMassMatrix_pos hκ hh (p := p) 0
  exact ⟨hzero, hpos, by linarith⟩

/-- Counterexample to the denominator $e^{ap - 1}$ in place of $e^{ap} - 1$ in the trapezoidal
aliasing bound: $e^{1 \cdot 1 - 1} \neq e^{1 \cdot 1} - 1$, and at $p = 20, a = 1$ the analytic
mode $f(x) = e^{20 i x}$ (bounded by $M = e^{20}$ on $|\mathrm{Im}\,z| < 1$) violates the
$e^{ap - 1}$ upper bound. -/
theorem erratum_trapezoidal_exp_denom :
    Real.exp ((1 : ℝ) * 1 - 1) ≠ Real.exp ((1 : ℝ) * 1) - 1 ∧
      let f : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * 20 * x)
      (2 * Real.pi * Real.exp 20) / Real.exp (1 * 20 - 1) <
        ‖(∑ j : Fin 20, f (dirAngle 20 j.1)) -
          ((20 : ℝ) / (2 * Real.pi) : ℂ) * ∫ x in (0 : ℝ)..(2 * Real.pi), f x‖ := by
  constructor
  · have he := Real.exp_one_gt_d9; norm_num; linarith
  · intro f
    have hsum : ∑ j : Fin 20, f (dirAngle 20 j.1) = 20 := by
      have hterm : ∀ j : Fin 20, f (dirAngle 20 j.1) = 1 := fun j ↦ by
        dsimp [f]; rw [dirAngle_def,
          show Complex.I * 20 * ((2 * Real.pi * (((j.1 : ℤ) : ℝ)) / (20 : ℕ) : ℝ) : ℂ) =
            ((j.1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring,
          Complex.exp_int_mul_two_pi_mul_I]
      simp [hterm]
    have hint : ∫ x in (0 : ℝ)..(2 * Real.pi), f x = 0 := by
      simpa [f] using integral_exp_I_int_mul_two_pi (k := 20) (by decide)
    rw [hsum, hint, mul_zero, sub_zero, show ‖(20 : ℂ)‖ = 20 by norm_num, mul_div_assoc,
      show Real.exp 20 / Real.exp (1 * 20 - 1) = Real.exp 1 by rw [← Real.exp_sub]; norm_num]
    nlinarith [Real.pi_lt_d2, Real.exp_one_lt_d9, Real.pi_pos, Real.exp_pos 1]

/-! ### 3. Cross and Stiffness Spectral Formula Counterexamples -/

/-- Counterexample to `\label{thm:cross_spectrum}` items 3–4 (nested $\sin(2\kappa h \sin x)$,
omitted $\sin x$ weight, and reversed order difference):
at $\kappa = 1/2$, $h = 1$, $L = 1$, for every $p \ge 1$ (in particular $p = 1$ for item 3 and
$p = 2$ with $p/2 = 1$ for item 4), the literal integral is strictly negative whereas the true
Fourier cosine coefficient of `diskCrossGenFun` is strictly positive. -/
theorem erratum_cross_spectrum_sin_nested {p : ℕ} (hp : 0 < p) :
    2 * (p : ℝ) * (1 / 2) * 1 ^ 2 *
        ∫ x in (0 : ℝ)..(Real.pi / 2),
          (Real.besselJ (2 * (1 : ℤ) + 1) (Real.sin (2 * (1 / 2) * 1 * Real.sin x)) -
            Real.besselJ (2 * (1 : ℤ) - 1) (2 * (1 / 2) * 1 * Real.sin x)) < 0 ∧
      0 < ((p : ℝ) / (2 * Real.pi)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          diskCrossGenFun (1 / 2) 1 x * Real.cos ((1 : ℝ) * x) := by
  have hpR : (0 : ℝ) < p := Nat.cast_pos.mpr hp
  have hj1_lb : ∀ z ∈ Set.Icc (0 : ℝ) 1, (7 / 16 : ℝ) * z ≤ Real.besselJ 1 z := fun z hz ↦ by
    have h := (Real.besselJ_natCast_bounds_of_mem_Icc 1 ⟨hz.1, hz.2.trans one_le_two⟩).1
    norm_num at h; nlinarith [hz.1, hz.2]
  have hj3_ub : ∀ w ∈ Set.Icc (0 : ℝ) 1, Real.besselJ 3 w ≤ (1 / 48 : ℝ) * w := fun w hw ↦ by
    have h := (Real.besselJ_natCast_bounds_of_mem_Icc 3 ⟨hw.1, hw.2.trans one_le_two⟩).2
    norm_num [Nat.factorial] at h; nlinarith [hw.1, hw.2, sq_nonneg w]
  have hsin_mem : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 2), Real.sin x ∈ Set.Icc (0 : ℝ) 1 :=
    fun x hx ↦ ⟨Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, Real.pi_pos]),
      Real.sin_le_one x⟩
  have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
  constructor
  · have hle : ∫ x in (0 : ℝ)..(Real.pi / 2),
        (Real.besselJ (2 * (1 : ℤ) + 1) (Real.sin (2 * (1 / 2) * 1 * Real.sin x)) -
          Real.besselJ (2 * (1 : ℤ) - 1) (2 * (1 / 2) * 1 * Real.sin x)) ≤
        ∫ x in (0 : ℝ)..(Real.pi / 2), (-(5 / 12 : ℝ)) * Real.sin x := by
      refine intervalIntegral.integral_mono_on hpi2 ?_
        ((by fun_prop : Continuous _).intervalIntegrable _ _) fun x hx ↦ ?_
      · rw [show (fun x : ℝ ↦
            Real.besselJ (2 * (1 : ℤ) + 1) (Real.sin (2 * (1 / 2) * 1 * Real.sin x)) -
              Real.besselJ (2 * (1 : ℤ) - 1) (2 * (1 / 2) * 1 * Real.sin x)) =
          fun x ↦ Real.besselJ (3 : ℤ) (Real.sin (2 * (1 / 2) * 1 * Real.sin x)) -
            Real.besselJ (1 : ℤ) (2 * (1 / 2) * 1 * Real.sin x) by ext x; norm_num]
        exact (((Real.continuous_besselJ_int 3).comp (by fun_prop)).sub
          ((Real.continuous_besselJ_int 1).comp (by fun_prop))).intervalIntegrable _ _
      · have hs := hsin_mem x hx
        have hss : Real.sin (Real.sin x) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨Real.sin_nonneg_of_nonneg_of_le_pi hs.1 (by linarith [hs.2, Real.pi_gt_three]),
            (Real.sin_le hs.1).trans hs.2⟩
        have h3 : Real.besselJ 3 (Real.sin (Real.sin x)) ≤ (1 / 48 : ℝ) * Real.sin x :=
          (hj3_ub _ hss).trans (by nlinarith [Real.sin_le hs.1])
        have h1 := hj1_lb _ hs
        norm_num; linarith
    rw [intervalIntegral.integral_const_mul, integral_sin, Real.cos_pi_div_two,
      Real.cos_zero] at hle
    nlinarith [show (0 : ℝ) < 2 * (p : ℝ) * (1 / 2) * 1 ^ 2 by positivity]
  · have hf := fourier_diskCrossGenFun_cos (1 / 2) 1 p 1
    rw [Int.cast_one] at hf; rw [hf]
    have hge : ∫ t in (0 : ℝ)..(Real.pi / 2), (5 / 12 : ℝ) * Real.sin t ^ 2 ≤
        ∫ t in (0 : ℝ)..(Real.pi / 2), Real.sin t *
          (Real.besselJ (2 * (1 : ℤ) - 1 : ℤ) (2 * (1 / 2) * 1 * Real.sin t) -
            Real.besselJ (2 * (1 : ℤ) + 1 : ℤ) (2 * (1 / 2) * 1 * Real.sin t)) := by
      refine intervalIntegral.integral_mono_on hpi2
        ((by fun_prop : Continuous _).intervalIntegrable _ _) ?_ fun t ht ↦ ?_
      · exact (Real.continuous_sin.mul (((Real.continuous_besselJ_int _).comp (by fun_prop)).sub
          ((Real.continuous_besselJ_int _).comp (by fun_prop)))).intervalIntegrable _ _
      · have hs := hsin_mem t ht
        have h1 := hj1_lb _ hs; have h3 := hj3_ub _ hs
        rw [show Real.besselJ (2 * (1 : ℤ) - 1 : ℤ) (2 * (1 / 2) * 1 * Real.sin t) =
            Real.besselJ 1 (Real.sin t) by norm_num,
          show Real.besselJ (2 * (1 : ℤ) + 1 : ℤ) (2 * (1 / 2) * 1 * Real.sin t) =
            Real.besselJ 3 (Real.sin t) by norm_num]
        nlinarith [hs.1]
    rw [intervalIntegral.integral_const_mul, integral_sin_sq_pi_div_two] at hge
    nlinarith [show (0 : ℝ) < (5 / 12 : ℝ) * (Real.pi / 4) by positivity,
      show (0 : ℝ) < 2 * (p : ℝ) * (1 / 2) * 1 by positivity]

/-- Counterexample to the sign and extra $h$ factor in the second-derivative integration-by-parts
formula for `diskCrossGenFun`:
at $p = 1$, $\kappa = 1/4$, $h = 2$, $L = 1$, the literal expression with prefactor $-2ph$ is
strictly negative while the true Fourier cosine coefficient is strictly positive. -/
theorem erratum_cross_secondDeriv_sign :
    -(2 * (1 : ℝ) * 2) *
        ∫ z in (0 : ℝ)..(2 * (1 / 4) * 2),
          Real.sqrt ((2 * (1 / 4) * 2) ^ 2 - z ^ 2) *
            deriv (deriv (Real.besselJ (2 * (1 : ℤ) : ℤ))) z < 0 ∧
      0 < ((1 : ℝ) / (2 * Real.pi)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          diskCrossGenFun (1 / 4) 2 x * Real.cos ((1 : ℝ) * x) := by
  have hd2 : ∀ z : ℝ, deriv (deriv (Real.besselJ (2 * (1 : ℤ) : ℤ))) z =
      (Real.besselJ 0 z - 2 * Real.besselJ 2 z + Real.besselJ 4 z) / 4 := fun z ↦ by
    rw [show deriv (Real.besselJ (2 * (1 : ℤ) : ℤ)) =
        fun y ↦ (Real.besselJ (1 : ℤ) y - Real.besselJ (3 : ℤ) y) / 2 by
      ext y; rw [Real.deriv_besselJ_int_eq_sub_div (2 * (1 : ℤ))]; norm_num]
    have hderiv : HasDerivAt (fun y : ℝ ↦ (Real.besselJ (1 : ℤ) y - Real.besselJ (3 : ℤ) y) / 2)
        (((Real.besselJ (((1 : ℤ) : ℝ) - 1) z - Real.besselJ (((1 : ℤ) : ℝ) + 1) z) / 2 -
          (Real.besselJ (((3 : ℤ) : ℝ) - 1) z - Real.besselJ (((3 : ℤ) : ℝ) + 1) z) / 2) / 2) z :=
      ((Real.hasDerivAt_besselJ_int 1 z).sub (Real.hasDerivAt_besselJ_int 3 z)).div_const 2
    rw [hderiv.deriv]; norm_num; ring
  have hcont_d2 : Continuous (deriv (deriv (Real.besselJ (2 * (1 : ℤ) : ℤ)))) := by
    rw [show deriv (deriv (Real.besselJ (2 * (1 : ℤ) : ℤ))) = fun z ↦
        (Real.besselJ (0 : ℤ) z - 2 * Real.besselJ (2 : ℤ) z + Real.besselJ (4 : ℤ) z) / 4 by
      ext z; rw [hd2 z]; norm_num]
    exact (((Real.continuous_besselJ_int 0).sub
      (continuous_const.mul (Real.continuous_besselJ_int 2))).add
      (Real.continuous_besselJ_int 4)).div_const 4
  have hint_pos : 0 < ∫ z in (0 : ℝ)..(2 * (1 / 4) * 2),
      Real.sqrt ((2 * (1 / 4) * 2) ^ 2 - z ^ 2) *
        deriv (deriv (Real.besselJ (2 * (1 : ℤ) : ℤ))) z := by
    rw [show (2 * (1 / 4 : ℝ) * 2) = 1 by norm_num, one_pow]
    have hge : ∫ z in (0 : ℝ)..1, (1 / 8 : ℝ) * (1 - z ^ 2) ≤
        ∫ z in (0 : ℝ)..1, Real.sqrt (1 - z ^ 2) *
          deriv (deriv (Real.besselJ (2 * (1 : ℤ) : ℤ))) z := by
      refine intervalIntegral.integral_mono_on zero_le_one
        ((by fun_prop : Continuous _).intervalIntegrable _ _)
        (((by fun_prop : Continuous _).mul hcont_d2).intervalIntegrable _ _) fun z hz ↦ ?_
      have h0 := (Real.besselJ_zero_bounds_of_abs_le_two (t := z)
        (by rw [abs_of_nonneg hz.1]; linarith [hz.2])).1
      have h2 := (Real.besselJ_natCast_bounds_of_mem_Icc 2 ⟨hz.1, hz.2.trans one_le_two⟩).2
      have h4 := (Real.besselJ_natCast_bounds_of_mem_Icc 4 ⟨hz.1, hz.2.trans one_le_two⟩).1
      norm_num [Nat.factorial] at h2 h4
      have hz2 : z ^ 2 ≤ 1 := by nlinarith [hz.1, hz.2]
      have hd2_ge : (1 / 8 : ℝ) ≤ deriv (deriv (Real.besselJ (2 * (1 : ℤ) : ℤ))) z := by
        rw [hd2 z]
        have : 0 ≤ (z / 2) ^ 4 / 24 * (1 - z ^ 2 / 20) := mul_nonneg (by positivity) (by linarith)
        nlinarith [h0, h2, h4]
      have hsqrt_ge : 1 - z ^ 2 ≤ Real.sqrt (1 - z ^ 2) := by
        have hnn : 0 ≤ 1 - z ^ 2 := by linarith
        simpa [Real.sqrt_sq hnn] using
          Real.sqrt_le_sqrt (by nlinarith : (1 - z ^ 2) ^ 2 ≤ 1 - z ^ 2)
      nlinarith [Real.sqrt_nonneg (1 - z ^ 2)]
    have hpoly : ∫ z in (0 : ℝ)..1, (1 / 8 : ℝ) * (1 - z ^ 2) = 1 / 12 := by
      have hderiv : ∀ z ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ ↦ (1 / 8 : ℝ) * (s - s ^ 3 / 3)) ((1 / 8 : ℝ) * (1 - z ^ 2)) z :=
        fun z _ ↦ (((hasDerivAt_id' z).sub
          (by simpa using (hasDerivAt_pow 3 z).div_const 3)).const_mul (1 / 8 : ℝ)).congr_deriv
          (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]; norm_num
    exact lt_of_lt_of_le (by norm_num) (hpoly ▸ hge)
  have hf := fourier_diskCrossGenFun_cos_eq_integral_secondDeriv
    (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (0 : ℝ) ≤ 2) 1 1
  rw [Int.cast_one, Nat.cast_one] at hf; rw [hf]
  exact ⟨by linarith, by linarith⟩

/-- Counterexample to the extraneous $\pi$ and $h^2$ scaling factors in `\label{thm:stiffness}`
items 2–3:
at $p = 1$, $\kappa = 1/4$, $h = 2$, the literal formula equals $4\pi$ times the true Fourier
cosine coefficient, which is strictly positive for both $L = 0$ and $L = 1$. -/
theorem erratum_stiffness_spectrum_extra_pi :
    ((1 : ℝ) / (2 * Real.pi)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          diskStiffnessGenFun (1 / 4) 2 x * Real.cos ((0 : ℝ) * x) ≠
      (1 / 2 : ℝ) * 1 * (1 / 4) ^ 2 * 2 ^ 3 *
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          Real.pi * (Real.cos x * Real.besselJ 0 (2 * (1 / 4) * 2 * Real.sin (x / 2)) +
            Real.besselJ 2 (2 * (1 / 4) * 2 * Real.sin (x / 2))) * Real.cos ((0 : ℝ) * x) ∧
    ((1 : ℝ) / (2 * Real.pi)) *
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          diskStiffnessGenFun (1 / 4) 2 x * Real.cos ((1 : ℝ) * x) ≠
      (1 / 2 : ℝ) * 1 * (1 / 4) ^ 2 * 2 ^ 3 *
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          Real.pi * (Real.cos x * Real.besselJ 0 (2 * (1 / 4) * 2 * Real.sin (x / 2)) +
            Real.besselJ 2 (2 * (1 / 4) * 2 * Real.sin (x / 2))) * Real.cos ((1 : ℝ) * x) := by
  have hrel : ∀ L : ℝ,
      (1 / 2 : ℝ) * 1 * (1 / 4) ^ 2 * 2 ^ 3 *
          ∫ x in (0 : ℝ)..(2 * Real.pi),
            Real.pi * (Real.cos x * Real.besselJ 0 (2 * (1 / 4) * 2 * Real.sin (x / 2)) +
              Real.besselJ 2 (2 * (1 / 4) * 2 * Real.sin (x / 2))) * Real.cos (L * x) =
        4 * Real.pi * (((1 : ℝ) / (2 * Real.pi)) *
          ∫ x in (0 : ℝ)..(2 * Real.pi),
            diskStiffnessGenFun (1 / 4) 2 x * Real.cos (L * x)) := fun L ↦ by
    set I : ℝ := ∫ x in (0 : ℝ)..(2 * Real.pi),
      Real.pi * (Real.cos x * Real.besselJ 0 (2 * (1 / 4) * 2 * Real.sin (x / 2)) +
        Real.besselJ 2 (2 * (1 / 4) * 2 * Real.sin (x / 2))) * Real.cos (L * x)
    have hcongr : ∫ x in (0 : ℝ)..(2 * Real.pi),
        diskStiffnessGenFun (1 / 4) 2 x * Real.cos (L * x) = (1 / 8 : ℝ) * I := by
      dsimp [I]; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by rw [diskStiffnessGenFun_def]; ring
    rw [hcongr]; field_simp [Real.pi_ne_zero]; ring
  have hne_of_pos : ∀ x : ℝ, 0 < x → x ≠ 4 * Real.pi * x :=
    fun x hx h ↦ by nlinarith [Real.pi_gt_three]
  constructor
  · rw [hrel 0]; refine hne_of_pos _ ?_
    have hf := fourier_diskStiffnessGenFun_zero (1 / 4) 2 1
    simp only [zero_mul, Real.cos_zero, mul_one, Nat.cast_one] at hf ⊢
    rw [hf]
    have hge : ∫ x in (0 : ℝ)..(2 * Real.pi),
        ((7 / 8 : ℝ) * Real.cos x + (1 / 8 : ℝ) * Real.cos x ^ 2 - 1 / 64) ≤
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          (Real.cos x * Real.besselJ 0 (2 * (1 / 4) * 2 * Real.sin (x / 2)) +
            Real.besselJ 2 (2 * (1 / 4) * 2 * Real.sin (x / 2))) := by
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le
        ((by fun_prop : Continuous _).intervalIntegrable _ _) ?_ fun x hx ↦ ?_
      · have harg : Continuous fun x : ℝ ↦ 2 * (1 / 4 : ℝ) * 2 * Real.sin (x / 2) := by fun_prop
        have hb2 : Continuous (Real.besselJ 2) := by simpa using Real.continuous_besselJ_int 2
        exact ((Real.continuous_cos.mul (Real.continuous_besselJ_zero.comp harg)).add
          (hb2.comp harg)).intervalIntegrable _ _
      · set s : ℝ := Real.sin (x / 2)
        have hs0 : 0 ≤ s := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hx.1])
          (by linarith [hx.2])
        have hs1 : s ≤ 1 := Real.sin_le_one (x / 2)
        rw [show 2 * (1 / 4 : ℝ) * 2 * s = s by ring]
        have hj0 := Real.besselJ_zero_bounds_of_abs_le_two (t := s)
          (by rw [abs_of_nonneg hs0]; linarith)
        have hj2 := (Real.besselJ_natCast_bounds_of_mem_Icc 2 ⟨hs0, hs1.trans one_le_two⟩).1
        norm_num [Nat.factorial] at hj2
        have hs2 : s ^ 2 ≤ 1 := by nlinarith
        have hs4 : s ^ 4 ≤ 1 := by nlinarith [sq_nonneg s]
        have hj2_nn : 0 ≤ Real.besselJ 2 s :=
          (mul_nonneg (by positivity) (by linarith : 0 ≤ 1 - s ^ 2 / 12)).trans hj2
        have hcos_id : 1 - s ^ 2 / 4 = 7 / 8 + (1 / 8) * Real.cos x := by
          have h2 := Real.cos_two_mul' (x / 2); rw [show 2 * (x / 2) = x by ring] at h2
          have hsc := Real.sin_sq_add_cos_sq (x / 2); dsimp [s]; linarith
        have hrem : |Real.besselJ 0 s - (1 - s ^ 2 / 4)| ≤ 1 / 64 :=
          abs_le.mpr ⟨by linarith [hj0.1], by linarith [hj0.2, hs4]⟩
        have hprod : |Real.cos x * (Real.besselJ 0 s - (1 - s ^ 2 / 4))| ≤ 1 / 64 := by
          rw [abs_mul]
          exact (mul_le_mul (Real.abs_cos_le_one x) hrem (abs_nonneg _) zero_le_one).trans_eq
            (one_mul _)
        nlinarith [hcos_id, hj2_nn, (abs_le.mp hprod).1]
    have hval : ∫ x in (0 : ℝ)..(2 * Real.pi),
        ((7 / 8 : ℝ) * Real.cos x + (1 / 8 : ℝ) * Real.cos x ^ 2 - 1 / 64) =
        3 * Real.pi / 32 := by
      have h1 : IntervalIntegrable (fun x : ℝ ↦ (7 / 8 : ℝ) * Real.cos x) volume
          0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
      have h2 : IntervalIntegrable (fun x : ℝ ↦ (1 / 8 : ℝ) * Real.cos x ^ 2) volume
          0 (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
      rw [intervalIntegral.integral_sub (h1.add h2) intervalIntegrable_const,
        intervalIntegral.integral_add h1 h2, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul, integral_cos, Real.sin_two_pi, Real.sin_zero,
        sub_self, mul_zero, zero_add, integral_cos_sq_two_pi, intervalIntegral.integral_const,
        sub_zero, smul_eq_mul]; ring
    rw [hval] at hge
    nlinarith [show (0 : ℝ) < 3 * Real.pi / 32 by positivity]
  · rw [hrel 1]; refine hne_of_pos _ ?_
    have hf := fourier_diskStiffnessGenFun_cos (1 / 4) 2 1 1
    simp only [Int.cast_one, Nat.cast_one] at hf ⊢
    rw [hf]
    have hge : ∫ t in (0 : ℝ)..(2 * Real.pi), (1 / 2 : ℝ) ≤
        ∫ t in (0 : ℝ)..(2 * Real.pi),
          (Real.besselJ (2 * (1 : ℤ) + 2 : ℤ) (2 * (1 / 4) * 2 * Real.sin t) +
            Real.besselJ (2 * (1 : ℤ) - 2 : ℤ) (2 * (1 / 4) * 2 * Real.sin t) +
            2 * Real.besselJ (2 * (1 : ℤ) : ℤ) (2 * (1 / 4) * 2 * Real.sin t) *
              Real.cos (2 * t)) := by
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le intervalIntegrable_const ?_
        fun t _ ↦ ?_
      · exact ((((Real.continuous_besselJ_int _).comp (by fun_prop)).add
          ((Real.continuous_besselJ_int _).comp (by fun_prop))).add
          ((continuous_const.mul ((Real.continuous_besselJ_int _).comp (by fun_prop))).mul
            (by fun_prop))).intervalIntegrable _ _
      · set s : ℝ := |Real.sin t|
        have hs0 : 0 ≤ s := abs_nonneg _
        have hs1 : s ≤ 1 := Real.abs_sin_le_one t
        have heven : ∀ k : ℕ, Real.besselJ ((2 * k : ℕ) : ℝ) (Real.sin t) =
            Real.besselJ ((2 * k : ℕ) : ℝ) s := fun k ↦ by
          rcases le_or_gt 0 (Real.sin t) with hst | hst
          · rw [show s = Real.sin t from abs_of_nonneg hst]
          · rw [show s = -Real.sin t from abs_of_neg hst]
            have hneg := Real.besselJ_int_neg (2 * k : ℤ) (Real.sin t)
            rw [(even_two_mul (k : ℤ)).neg_one_zpow, one_mul] at hneg
            simpa [Int.cast_mul, Int.cast_ofNat, Int.cast_natCast] using hneg.symm
        rw [show 2 * (1 / 4 : ℝ) * 2 * Real.sin t = Real.sin t by ring,
          show Real.besselJ (2 * (1 : ℤ) + 2 : ℤ) (Real.sin t) = Real.besselJ 4 s by
            simpa using heven 2,
          show Real.besselJ (2 * (1 : ℤ) - 2 : ℤ) (Real.sin t) = Real.besselJ 0 s by
            simpa using heven 0,
          show Real.besselJ (2 * (1 : ℤ) : ℤ) (Real.sin t) = Real.besselJ 2 s by
            simpa using heven 1]
        have h0 := (Real.besselJ_zero_bounds_of_abs_le_two (t := s)
          (by rw [abs_of_nonneg hs0]; linarith)).1
        have h2 := Real.besselJ_natCast_bounds_of_mem_Icc 2 ⟨hs0, hs1.trans one_le_two⟩
        have h4 := (Real.besselJ_natCast_bounds_of_mem_Icc 4 ⟨hs0, hs1.trans one_le_two⟩).1
        norm_num [Nat.factorial] at h2 h4
        have hs2 : s ^ 2 ≤ 1 := by nlinarith
        have h4_nn : 0 ≤ Real.besselJ 4 s :=
          (mul_nonneg (by positivity) (by linarith : 0 ≤ 1 - s ^ 2 / 20)).trans h4
        have h2_nn : 0 ≤ Real.besselJ 2 s :=
          (mul_nonneg (by positivity) (by linarith : 0 ≤ 1 - s ^ 2 / 12)).trans h2.1
        have h2_le : Real.besselJ 2 s ≤ 1 / 8 := by nlinarith [h2.2]
        have hcos_lb : -(1 / 4 : ℝ) ≤ 2 * Real.besselJ 2 s * Real.cos (2 * t) := by
          nlinarith [(abs_le.mp (Real.abs_cos_le_one (2 * t))).1]
        nlinarith
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hge
    nlinarith [Real.pi_pos]

private lemma besselJ_nat_lower_of_sq_le (M : ℕ) {z : ℝ} (hz0 : 0 ≤ z)
    (hz : z ^ 2 ≤ 4 * ((M : ℝ) + 1)) :
    (z / 2) ^ M / (M.factorial : ℝ) * (1 - z ^ 2 / (4 * ((M : ℝ) + 1))) ≤
      Real.besselJ (M : ℝ) z := by
  rcases eq_or_lt_of_le hz0 with rfl | hz_pos
  · cases M with
    | zero => simp
    | succ m =>
      have h0 : Real.besselJ ((m + 1 : ℕ) : ℝ) 0 = 0 :=
        abs_nonpos_iff.mp ((abs_besselJ_nat_le_pow_div_factorial (m + 1) 0).trans (by simp))
      rw [h0]; simp
  · set A : ℝ := (z / 2) ^ M / (M.factorial : ℝ)
    have hA_pos : 0 < A := by positivity
    let x : ℝ := z ^ 2 / 4
    let c : ℕ → ℝ := fun r ↦
      (M.factorial : ℝ) * x ^ r / ((r.factorial : ℝ) * ((r + M).factorial : ℝ))
    have hc_anti : ∀ r : ℕ, c (r + 1) ≤ c r := fun r ↦ by
      dsimp only [c]
      have hden : (r + 1).factorial * (r + 1 + M).factorial =
          (r + 1) * (r + 1 + M) * (r.factorial * (r + M).factorial) := by
        rw [Nat.factorial_succ r, show r + 1 + M = (r + M) + 1 by omega,
          Nat.factorial_succ (r + M)]
        ring
      have hdenR : (((r + 1).factorial : ℝ) * (((r + 1 + M).factorial : ℝ))) =
          ((r : ℝ) + 1) * ((r : ℝ) + 1 + (M : ℝ)) *
            ((r.factorial : ℝ) * ((r + M).factorial : ℝ)) := by exact_mod_cast hden
      rw [hdenR, pow_succ, div_le_div_iff₀ (by positivity) (by positivity)]
      have hprod : x ≤ ((r : ℝ) + 1) * ((r : ℝ) + 1 + (M : ℝ)) := by
        have : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) r]
        have : (M : ℝ) + 1 ≤ (r : ℝ) + 1 + (M : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) r]
        nlinarith [show x ≤ (M : ℝ) + 1 by dsimp [x]; linarith]
      have hnn : 0 ≤ (M.factorial : ℝ) * x ^ r * ((r.factorial : ℝ) * ((r + M).factorial : ℝ)) :=
        by positivity
      nlinarith
    have hS_raw : HasSum
        (fun r : ℕ ↦ (-1 : ℝ) ^ r * (z / 2) ^ (2 * r + M) /
          ((r.factorial : ℝ) * ((r + M).factorial : ℝ))) (Real.besselJ (M : ℝ) z) := by
      have hc := Complex.reCLM.hasSum (Complex.hasSum_besselJ_natCast M (z : ℂ))
      rw [show Complex.reCLM (Complex.besselJ (M : ℂ) (z : ℂ)) = Real.besselJ (M : ℝ) z by
        simpa [Complex.reCLM_apply] using (Real.besselJ_eq_re (M : ℝ) z).symm] at hc
      refine hc.congr_fun fun r ↦ ?_
      rw [Complex.reCLM_apply]
      have hcast : (-1 : ℂ) ^ r * ((z : ℂ) / 2) ^ (2 * r + M) /
            ((r.factorial : ℂ) * ((r + M).factorial : ℂ)) =
          (((-1 : ℝ) ^ r * (z / 2) ^ (2 * r + M) /
            ((r.factorial : ℝ) * ((r + M).factorial : ℝ)) : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    have hS : HasSum (fun r ↦ (-1 : ℝ) ^ r * c r) (A⁻¹ * Real.besselJ (M : ℝ) z) := by
      refine (hS_raw.mul_left A⁻¹).congr_fun fun r ↦ ?_
      dsimp only [A, c, x]
      rw [pow_add, pow_mul, show (z / 2) ^ 2 = z ^ 2 / 4 by ring]
      field_simp [Nat.cast_ne_zero.mpr M.factorial_ne_zero,
        pow_ne_zero M (half_pos hz_pos).ne']
    let s : ℕ → ℝ := fun N ↦ ∑ r ∈ Finset.range N, (-1 : ℝ) ^ r * c r
    have heven_mono : Monotone fun N : ℕ ↦ s (2 * N) := monotone_nat_of_le_succ fun N ↦ by
      dsimp only [s]
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Even.neg_one_pow ⟨N, by ring⟩, Odd.neg_one_pow ⟨N, rfl⟩]
      linarith [hc_anti (2 * N)]
    have hlow : c 0 - c 1 ≤ A⁻¹ * Real.besselJ (M : ℝ) z := by
      have h2N : Filter.Tendsto (fun N : ℕ ↦ 2 * N) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun N hN ↦ by omega⟩
      have hge := ge_of_tendsto (hS.tendsto_sum_nat.comp h2N)
        (Filter.eventually_atTop.mpr ⟨1, fun N hN ↦ heven_mono hN⟩)
      simpa [s, Finset.sum_range_succ, sub_eq_add_neg] using hge
    have hc0 : c 0 = 1 := by dsimp [c]; simp [Nat.factorial_ne_zero]
    have hc1 : c 1 = z ^ 2 / (4 * ((M : ℝ) + 1)) := by
      dsimp only [c, x]
      rw [Nat.factorial_one, pow_one, show 1 + M = M + 1 by omega, Nat.factorial_succ]
      push_cast; field_simp [Nat.cast_ne_zero.mpr M.factorial_ne_zero]
    rw [hc0, hc1] at hlow
    have hmul := mul_le_mul_of_nonneg_left hlow hA_pos.le
    rwa [← mul_assoc, mul_inv_cancel₀ hA_pos.ne', one_mul] at hmul

private lemma factorial_mul_factorial_le_add (a b : ℕ) :
    a.factorial * b.factorial ≤ (a + b).factorial := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.factorial_succ, ← Nat.add_assoc, Nat.factorial_succ]
    calc a.factorial * ((b + 1) * b.factorial)
        = (b + 1) * (a.factorial * b.factorial) := by ring
      _ ≤ (a + b + 1) * (a + b).factorial := Nat.mul_le_mul (by omega) ih

private lemma pow_div_factorial_split {u : ℝ} (hu : 0 ≤ u) {M d : ℕ} (hd : M + 2 ≤ d) :
    u ^ d / (d.factorial : ℝ) ≤
      (u ^ M / (M.factorial : ℝ)) * (u ^ 2 / (((M : ℝ) + 1) * ((M : ℝ) + 2))) *
        (u ^ (d - (M + 2)) / ((d - (M + 2)).factorial : ℝ)) := by
  set r : ℕ := d - (M + 2)
  have hd_eq : d = M + 2 + r := by omega
  have hfac : (M.factorial : ℝ) * (((M : ℝ) + 1) * ((M : ℝ) + 2)) * (r.factorial : ℝ) ≤
      (d.factorial : ℝ) := by
    have hN : (M + 2).factorial * r.factorial ≤ d.factorial := by
      rw [hd_eq]; exact factorial_mul_factorial_le_add (M + 2) r
    rw [show (M + 2).factorial = M.factorial * ((M + 1) * (M + 2)) by
      rw [Nat.factorial_succ (M + 1), Nat.factorial_succ M]; ring] at hN
    exact_mod_cast hN
  rw [hd_eq, pow_add, pow_add]
  calc u ^ M * u ^ 2 * u ^ r / ((M + 2 + r).factorial : ℝ)
      ≤ u ^ M * u ^ 2 * u ^ r /
          ((M.factorial : ℝ) * (((M : ℝ) + 1) * ((M : ℝ) + 2)) * (r.factorial : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (hd_eq ▸ hfac)
    _ = _ := by
        have h1 : (M.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr M.factorial_ne_zero
        have h2 : (((M : ℝ) + 1) * ((M : ℝ) + 2)) ≠ 0 := by positivity
        have h3 : (r.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
        field_simp [h1, h2, h3]

private lemma abs_stiffness_bessel_piece_le (κ h : ℝ) {r : ℤ} (hr : r ≠ 0) :
    |∫ t in (0 : ℝ)..(2 * Real.pi),
        (Real.besselJ (2 * r + 2 : ℤ) (2 * κ * h * Real.sin t) +
          Real.besselJ (2 * r - 2 : ℤ) (2 * κ * h * Real.sin t) +
          2 * Real.besselJ (2 * r : ℤ) (2 * κ * h * Real.sin t) * Real.cos (2 * t))| ≤
      2 * Real.pi * (1 + 2 * |κ * h| ^ 2 + |κ * h| ^ 4) *
        (|κ * h| ^ (2 * r.natAbs - 2) / ((2 * r.natAbs - 2).factorial : ℝ)) := by
  set u : ℝ := |κ * h|
  set s : ℕ := r.natAbs
  have hs1 : 1 ≤ s := Int.natAbs_pos.mpr hr
  have h2kh : |2 * κ * h| / 2 = u := by
    rw [show 2 * κ * h = 2 * (κ * h) by ring, abs_mul, abs_of_pos two_pos]; ring
  have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
      ‖Real.besselJ (2 * r + 2 : ℤ) (2 * κ * h * Real.sin t) +
          Real.besselJ (2 * r - 2 : ℤ) (2 * κ * h * Real.sin t) +
          2 * Real.besselJ (2 * r : ℤ) (2 * κ * h * Real.sin t) * Real.cos (2 * t)‖ ≤
        u ^ (2 * r + 2).natAbs / ((2 * r + 2).natAbs.factorial : ℝ) +
          u ^ (2 * r - 2).natAbs / ((2 * r - 2).natAbs.factorial : ℝ) +
          2 * (u ^ (2 * r).natAbs / ((2 * r).natAbs.factorial : ℝ)) := fun t _ ↦ by
    rw [Real.norm_eq_abs]
    have hb : ∀ q : ℤ, |Real.besselJ q (2 * κ * h * Real.sin t)| ≤
        u ^ q.natAbs / (q.natAbs.factorial : ℝ) := fun q ↦ by
      have hq := abs_besselJ_int_sin_le q (2 * κ * h) t; rwa [h2kh] at hq
    have h3 : |2 * Real.besselJ (2 * r : ℤ) (2 * κ * h * Real.sin t) * Real.cos (2 * t)| ≤
        2 * (u ^ (2 * r).natAbs / ((2 * r).natAbs.factorial : ℝ)) := by
      rw [abs_mul, abs_mul, abs_of_pos two_pos, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right (abs_nonneg _)
        (Real.abs_cos_le_one _)).trans (hb _)) two_pos.le
    exact (abs_add_le _ _).trans
      (add_le_add ((abs_add_le _ _).trans (add_le_add (hb _) (hb _))) h3)
  have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at hnorm
  have hset : ((2 * r + 2).natAbs = 2 * s + 2 ∧ (2 * r - 2).natAbs = 2 * s - 2) ∨
      ((2 * r + 2).natAbs = 2 * s - 2 ∧ (2 * r - 2).natAbs = 2 * s + 2) := by
    rcases le_or_gt 0 r with hr0 | hr0 <;> [left; right] <;> omega
  have h2r : (2 * r).natAbs = 2 * s := by omega
  have hstep : ∀ d : ℕ, 2 * s - 2 ≤ d → u ^ d / (d.factorial : ℝ) ≤
      u ^ (d - (2 * s - 2)) * (u ^ (2 * s - 2) / ((2 * s - 2).factorial : ℝ)) := fun d hd ↦ by
    have heq : d = (2 * s - 2) + (d - (2 * s - 2)) := by omega
    have hfac : ((2 * s - 2).factorial : ℝ) ≤ (d.factorial : ℝ) :=
      Nat.cast_le.mpr (Nat.factorial_le hd)
    calc u ^ d / (d.factorial : ℝ)
        = (u ^ (2 * s - 2) * u ^ (d - (2 * s - 2))) / (d.factorial : ℝ) := by
            rw [← pow_add, ← heq]
      _ ≤ (u ^ (2 * s - 2) * u ^ (d - (2 * s - 2))) / ((2 * s - 2).factorial : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
      _ = _ := by ring
  have hstep1 := hstep (2 * s) (by omega)
  have hstep2 := hstep (2 * s + 2) (by omega)
  rw [show 2 * s - (2 * s - 2) = 2 by omega] at hstep1
  rw [show 2 * s + 2 - (2 * s - 2) = 4 by omega] at hstep2
  have hsum_le : u ^ (2 * r + 2).natAbs / ((2 * r + 2).natAbs.factorial : ℝ) +
        u ^ (2 * r - 2).natAbs / ((2 * r - 2).natAbs.factorial : ℝ) +
        2 * (u ^ (2 * r).natAbs / ((2 * r).natAbs.factorial : ℝ)) ≤
      (1 + 2 * u ^ 2 + u ^ 4) * (u ^ (2 * s - 2) / ((2 * s - 2).factorial : ℝ)) := by
    rw [h2r]
    rcases hset with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> rw [ha, hb] <;> linarith
  exact hnorm.trans ((mul_le_mul_of_nonneg_right hsum_le Real.two_pi_pos.le).trans_eq (by ring))

private lemma integral_besselJ_even_main_lb {κ h : ℝ} {p : ℕ} (hp : 4 ≤ p) (hp_even : Even p)
    (hsq : 4 * |κ * h| ^ 2 ≤ 2 * (((p - 2 : ℕ) : ℝ) + 1)) :
    (1 / (4 * (p : ℝ))) * (|κ * h| ^ (p - 2) / ((p - 2).factorial : ℝ)) ≤
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.besselJ ((p - 2 : ℕ) : ℝ) (2 * κ * h * Real.sin t) := by
  set u : ℝ := |κ * h|
  set M : ℕ := p - 2
  have hM_even : Even M := by rcases hp_even with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩
  have heven : ∀ t : ℝ, Real.besselJ (M : ℝ) (2 * κ * h * Real.sin t) =
      Real.besselJ (M : ℝ) (2 * u * |Real.sin t|) := fun t ↦ by
    have habs : |2 * κ * h * Real.sin t| = 2 * u * |Real.sin t| := by
      rw [show 2 * κ * h * Real.sin t = 2 * (κ * h) * Real.sin t by ring,
        abs_mul, abs_mul, abs_of_pos two_pos]
    rw [← habs]
    rcases le_or_gt 0 (2 * κ * h * Real.sin t) with hge | hlt
    · rw [abs_of_nonneg hge]
    · rw [abs_of_neg hlt]
      have hneg := Real.besselJ_int_neg (M : ℤ) (2 * κ * h * Real.sin t)
      have hMe : Even (M : ℤ) := by rcases hM_even with ⟨m, hm⟩; exact ⟨m, by omega⟩
      rw [hMe.neg_one_zpow, one_mul] at hneg
      simpa [Int.cast_natCast] using hneg.symm
  have hJ_nn : ∀ t : ℝ, 0 ≤ Real.besselJ (M : ℝ) (2 * κ * h * Real.sin t) := fun t ↦ by
    rw [heven t]
    have hz_le : (2 * u * |Real.sin t|) ^ 2 ≤ 4 * ((M : ℝ) + 1) := by
      have hs : |Real.sin t| ^ 2 ≤ 1 := by
        nlinarith [Real.abs_sin_le_one t, abs_nonneg (Real.sin t)]
      nlinarith [sq_nonneg u, hsq]
    have hlb := besselJ_nat_lower_of_sq_le M (z := 2 * u * |Real.sin t|) (by positivity) hz_le
    have hfac : 0 ≤ 1 - (2 * u * |Real.sin t|) ^ 2 / (4 * ((M : ℝ) + 1)) := by
      rw [sub_nonneg, div_le_one (by positivity)]; exact hz_le
    exact (mul_nonneg (by positivity) hfac).trans hlb
  have hpR : (4 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hinv_le : 1 / (2 * (p : ℝ)) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  set a : ℝ := Real.pi / 2 - 1 / (2 * (p : ℝ))
  set b : ℝ := Real.pi / 2 + 1 / (2 * (p : ℝ))
  have ha0 : 0 ≤ a := by dsimp [a]; linarith [Real.pi_gt_three]
  have hab : a ≤ b := by dsimp [a, b]; linarith [show (0 : ℝ) < 1 / (2 * (p : ℝ)) by positivity]
  have hb2pi : b ≤ 2 * Real.pi := by dsimp [b]; linarith [Real.pi_gt_three]
  have hcontJ : Continuous fun t : ℝ ↦ Real.besselJ (M : ℝ) (2 * κ * h * Real.sin t) :=
    (show Continuous (Real.besselJ (M : ℝ)) by
      simpa using Real.continuous_besselJ_int (M : ℤ)).comp (by fun_prop)
  have hsub_int : ∫ t in a..b, Real.besselJ (M : ℝ) (2 * κ * h * Real.sin t) ≤
      ∫ t in (0 : ℝ)..(2 * Real.pi), Real.besselJ (M : ℝ) (2 * κ * h * Real.sin t) := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hcontJ.intervalIntegrable (μ := volume) 0 a) (hcontJ.intervalIntegrable (μ := volume) a b)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hcontJ.intervalIntegrable (μ := volume) 0 b)
      (hcontJ.intervalIntegrable (μ := volume) b (2 * Real.pi))
    have hnn1 := intervalIntegral.integral_nonneg (μ := volume) ha0 fun t _ ↦ hJ_nn t
    have hnn2 := intervalIntegral.integral_nonneg (μ := volume) hb2pi fun t _ ↦ hJ_nn t
    linarith
  have hwin_lb : ∫ t in a..b, ((1 / 4 : ℝ) * (u ^ M / (M.factorial : ℝ))) ≤
      ∫ t in a..b, Real.besselJ (M : ℝ) (2 * κ * h * Real.sin t) := by
    refine intervalIntegral.integral_mono_on hab intervalIntegrable_const
      (hcontJ.intervalIntegrable a b) fun t ht ↦ ?_
    have hsin_ge : 1 - 1 / (2 * (p : ℝ)) ≤ Real.sin t := by
      rw [show Real.sin t = Real.cos (t - Real.pi / 2) by rw [← Real.sin_add_pi_div_two]; ring_nf]
      have hlip := Real.abs_cos_sub_cos_le (t - Real.pi / 2) 0
      rw [Real.cos_zero, sub_zero] at hlip
      have hdist : |t - Real.pi / 2| ≤ 1 / (2 * (p : ℝ)) := by
        dsimp [a, b] at ht; exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩
      linarith [(abs_le.mp hlip).1]
    have hsin_pos : 0 ≤ Real.sin t := by linarith
    have hpow_ge : (1 / 2 : ℝ) ≤ Real.sin t ^ M := by
      have h1 : (1 - 1 / (2 * (p : ℝ))) ^ M ≤ Real.sin t ^ M :=
        pow_le_pow_left₀ (by linarith) hsin_ge M
      have hbern := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(1 / (2 * (p : ℝ)))) M
      have hMp : (M : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : M ≤ p)
      have hdiv : (M : ℝ) / (2 * (p : ℝ)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      have hrew : (M : ℝ) * -(1 / (2 * (p : ℝ))) = -((M : ℝ) / (2 * (p : ℝ))) := by ring
      linarith [show (1 + -(1 / (2 * (p : ℝ)))) ^ M = (1 - 1 / (2 * (p : ℝ))) ^ M by ring]
    rw [heven t, abs_of_nonneg hsin_pos]
    have hz_le : (2 * u * Real.sin t) ^ 2 ≤ 2 * ((M : ℝ) + 1) := by
      have hs : Real.sin t ^ 2 ≤ 1 := by nlinarith [Real.sin_le_one t, hsin_pos]
      nlinarith [sq_nonneg u, hsq]
    have hlb := besselJ_nat_lower_of_sq_le M (z := 2 * u * Real.sin t)
      (by positivity) (by linarith)
    have hfac_ge : (1 / 2 : ℝ) ≤ 1 - (2 * u * Real.sin t) ^ 2 / (4 * ((M : ℝ) + 1)) := by
      have : (2 * u * Real.sin t) ^ 2 / (4 * ((M : ℝ) + 1)) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
    rw [show (2 * u * Real.sin t) / 2 = u * Real.sin t by ring, mul_pow] at hlb
    calc (1 / 4 : ℝ) * (u ^ M / (M.factorial : ℝ))
        = (u ^ M * (1 / 2) / (M.factorial : ℝ)) * (1 / 2) := by ring
      _ ≤ (u ^ M * Real.sin t ^ M / (M.factorial : ℝ)) *
            (1 - (2 * u * Real.sin t) ^ 2 / (4 * ((M : ℝ) + 1))) :=
          mul_le_mul (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpow_ge (by positivity)) (by positivity))
            hfac_ge (by norm_num) (by positivity)
      _ ≤ _ := hlb
  rw [intervalIntegral.integral_const, smul_eq_mul,
    show b - a = 1 / (p : ℝ) by dsimp [a, b]; ring] at hwin_lb
  exact ((show (1 / (4 * (p : ℝ))) * (u ^ M / (M.factorial : ℝ)) =
      (1 / (p : ℝ)) * ((1 / 4 : ℝ) * (u ^ M / (M.factorial : ℝ))) by ring).trans_le
    (hwin_lb.trans hsub_int))

private lemma stiffness_eig_lower_of_large {κ h : ℝ} (hκ : κ ≠ 0) (hh : 0 < h) {k : ℕ}
    (hsq_le : 4 * |κ * h| ^ 2 ≤ 2 * (((2 * (k + 2) - 2 : ℕ) : ℝ) + 1))
    (hrem_le : 16 * (2 * Real.pi * (2 * |κ * h| ^ 2 + |κ * h| ^ 4)) ≤
      ((2 * (k + 2) - 2 : ℕ) : ℝ) + 1)
    (htail_le : 16 * (2 * (2 * Real.pi * (1 + 2 * |κ * h| ^ 2 + |κ * h| ^ 4)) *
        Real.exp |κ * h| * |κ * h| ^ 2) ≤ ((2 * (k + 2) - 2 : ℕ) : ℝ) + 1) :
    (5 / 64 : ℝ) * κ ^ 2 * h *
        (|κ * h| ^ (2 * (k + 2) - 2) / ((2 * (k + 2) - 2).factorial : ℝ)) ≤
      (circulantEig (diskStiffnessMatrix κ h (2 * (k + 2))) ⟨k + 2, by omega⟩).re := by
  set u : ℝ := |κ * h|
  have hu_pos : 0 < u := abs_pos.mpr (mul_ne_zero hκ hh.ne')
  set n : ℕ := k + 2
  set p : ℕ := 2 * n
  set M : ℕ := p - 2
  have hn2 : 2 ≤ n := by omega
  let C_piece : ℝ := 2 * Real.pi * (1 + 2 * u ^ 2 + u ^ 4)
  let C_tail : ℝ := 2 * C_piece * Real.exp u * u ^ 2
  let C_rem : ℝ := 2 * Real.pi * (2 * u ^ 2 + u ^ 4)
  let term : ℤ → ℝ := fun m ↦
    ∫ t in (0 : ℝ)..(2 * Real.pi),
      (Real.besselJ (2 * ((n : ℤ) + m * p) + 2 : ℤ) (2 * κ * h * Real.sin t) +
        Real.besselJ (2 * ((n : ℤ) + m * p) - 2 : ℤ) (2 * κ * h * Real.sin t) +
        2 * Real.besselJ (2 * ((n : ℤ) + m * p) : ℤ) (2 * κ * h * Real.sin t) *
          Real.cos (2 * t))
  let g : ℕ → ℕ := fun j ↦ 4 * (j + 1) * n - 2
  have hg_inj : Function.Injective g := fun j₁ j₂ heq ↦ by
    dsimp only [g] at heq
    have h1 : 4 * (j₁ + 1) * n = 4 * (j₂ + 1) * n := by
      have : 2 ≤ 4 * (j₁ + 1) * n := by nlinarith
      have : 2 ≤ 4 * (j₂ + 1) * n := by nlinarith
      omega
    nlinarith
  have hexp_sum := Real.summable_pow_div_factorial u
  have hcomp_sum : Summable fun j : ℕ ↦ u ^ (g j) / ((g j).factorial : ℝ) :=
    hexp_sum.comp_injective hg_inj
  have hcomp_le : ∑' j : ℕ, u ^ (g j) / ((g j).factorial : ℝ) ≤ Real.exp u := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
    exact Summable.tsum_le_tsum_of_inj g hg_inj (fun _ _ ↦ by positivity) (fun _ ↦ le_rfl)
      hcomp_sum hexp_sum
  let K_tail : ℝ := C_piece * (u ^ M / (M.factorial : ℝ)) *
    (u ^ 2 / (((M : ℝ) + 1) * ((M : ℝ) + 2)))
  have hK_nn : 0 ≤ K_tail := by dsimp [K_tail, C_piece]; positivity
  have hterm_tail : ∀ (m : ℤ) (j : ℕ), ((n : ℤ) + m * p).natAbs = (2 * j + 3) * n →
      |term m| ≤ K_tail * (u ^ (g j) / ((g j).factorial : ℝ)) := fun m j hna ↦ by
    have hr : (n : ℤ) + m * p ≠ 0 := fun h0 ↦ by
      have := congrArg Int.natAbs h0; rw [hna] at this
      have : 0 < (2 * j + 3) * n := by positivity
      omega
    have h2g : 2 * ((2 * j + 3) * n) - 2 = M + 2 + g j := by
      dsimp only [g, M, p]
      have : 2 ≤ 4 * (j + 1) * n := by nlinarith
      have : 2 * ((2 * j + 3) * n) = 2 * n + 4 * (j + 1) * n := by ring
      omega
    have h1 := abs_stiffness_bessel_piece_le κ h hr
    rw [hna, h2g] at h1
    have h2 := pow_div_factorial_split hu_pos.le (M := M) (d := M + 2 + g j) (by omega)
    rw [Nat.add_sub_cancel_left] at h2
    exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq
      (by dsimp [K_tail, C_piece]; ring))
  have htail_pos : ∀ j : ℕ, |term ((j + 1 : ℕ) : ℤ)| ≤
      K_tail * (u ^ (g j) / ((g j).factorial : ℝ)) := fun j ↦ hterm_tail _ j (by
    rw [show (n : ℤ) + ((j + 1 : ℕ) : ℤ) * p = (((2 * j + 3) * n : ℕ) : ℤ) by dsimp [p]; ring,
      Int.natAbs_natCast])
  have htail_neg : ∀ j : ℕ, |term (-((j + 1 : ℕ) + 1 : ℕ) : ℤ)| ≤
      K_tail * (u ^ (g j) / ((g j).factorial : ℝ)) := fun j ↦ hterm_tail _ j (by
    rw [show (n : ℤ) + (-((j + 1 : ℕ) + 1 : ℕ) : ℤ) * p = -(((2 * j + 3) * n : ℕ) : ℤ) by
      dsimp [p]; ring, Int.natAbs_neg, Int.natAbs_natCast])
  have hsum_pos_tail : Summable fun j : ℕ ↦ term ((j + 1 : ℕ) : ℤ) :=
    Summable.of_abs ((hcomp_sum.mul_left K_tail).of_nonneg_of_le (fun _ ↦ abs_nonneg _) htail_pos)
  have hsum_neg_tail : Summable fun j : ℕ ↦ term (-((j + 1 : ℕ) + 1 : ℕ) : ℤ) :=
    Summable.of_abs ((hcomp_sum.mul_left K_tail).of_nonneg_of_le (fun _ ↦ abs_nonneg _) htail_neg)
  have hsum_nat : Summable fun j : ℕ ↦ term (j : ℤ) :=
    (summable_nat_add_iff 1).mp (by simpa using hsum_pos_tail)
  have hsum_neg : Summable fun j : ℕ ↦ term (-((j : ℤ) + 1)) :=
    (summable_nat_add_iff 1).mp (hsum_neg_tail.congr fun j ↦ by congr 1)
  have hterm_symm : term (-1) = term 0 := by
    dsimp only [term]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    have he1 : Even (2 * ((n : ℤ) + 0 * p) - 2) := ⟨(n : ℤ) - 1, by ring⟩
    have he2 : Even (2 * ((n : ℤ) + 0 * p) + 2) := ⟨(n : ℤ) + 1, by ring⟩
    have he3 : Even (2 * ((n : ℤ) + 0 * p)) := ⟨(n : ℤ), by ring⟩
    rw [show 2 * ((n : ℤ) + (-1 : ℤ) * p) + 2 = -(2 * ((n : ℤ) + 0 * p) - 2) by omega,
      show 2 * ((n : ℤ) + (-1 : ℤ) * p) - 2 = -(2 * ((n : ℤ) + 0 * p) + 2) by omega,
      show 2 * ((n : ℤ) + (-1 : ℤ) * p) = -(2 * ((n : ℤ) + 0 * p)) by omega,
      Real.besselJ_neg_int, Real.besselJ_neg_int, Real.besselJ_neg_int,
      he1.neg_one_zpow, he2.neg_one_zpow, he3.neg_one_zpow]
    ring
  have htsum_split : ∑' m : ℤ, term m =
      2 * term 0 + (∑' j : ℕ, term ((j + 1 : ℕ) : ℤ)) +
        (∑' j : ℕ, term (-((j + 1 : ℕ) + 1 : ℕ) : ℤ)) := by
    have hshift : (∑' j : ℕ, term (-(((j + 1 : ℕ) : ℤ) + 1))) =
        ∑' j : ℕ, term (-((j + 1 : ℕ) + 1 : ℕ) : ℤ) :=
      tsum_congr fun j ↦ by congr 1
    rw [tsum_of_nat_of_neg_add_one hsum_nat hsum_neg,
      hsum_nat.tsum_eq_zero_add, hsum_neg.tsum_eq_zero_add, Nat.cast_zero,
      show (-(0 + 1 : ℤ)) = -1 by norm_num, hterm_symm, hshift]
    ring
  have htail_bound : |∑' j : ℕ, term ((j + 1 : ℕ) : ℤ)| +
        |∑' j : ℕ, term (-((j + 1 : ℕ) + 1 : ℕ) : ℤ)| ≤
      (C_tail / (((M : ℝ) + 1) * ((M : ℝ) + 2))) * (u ^ M / (M.factorial : ℝ)) := by
    have hgen : ∀ (F : ℕ → ℝ), (∀ j, |F j| ≤ K_tail * (u ^ (g j) / ((g j).factorial : ℝ))) →
        |∑' j : ℕ, F j| ≤ K_tail * Real.exp u := fun F hF ↦ by
      have hF_abs : Summable fun j : ℕ ↦ |F j| :=
        (hcomp_sum.mul_left K_tail).of_nonneg_of_le (fun _ ↦ abs_nonneg _) hF
      have hF_norm : Summable fun j : ℕ ↦ ‖F j‖ := by simpa only [Real.norm_eq_abs] using hF_abs
      have h1 : |∑' j : ℕ, F j| ≤ ∑' j : ℕ, |F j| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hF_norm
      have h2 : ∑' j : ℕ, |F j| ≤ ∑' j : ℕ, K_tail * (u ^ (g j) / ((g j).factorial : ℝ)) :=
        hF_abs.tsum_le_tsum hF (hcomp_sum.mul_left K_tail)
      rw [tsum_mul_left] at h2
      exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left hcomp_le hK_nn)
    have hbd1 := hgen _ htail_pos
    have hbd2 := hgen _ htail_neg
    have hKeq : 2 * (K_tail * Real.exp u) =
        (C_tail / (((M : ℝ) + 1) * ((M : ℝ) + 2))) * (u ^ M / (M.factorial : ℝ)) := by
      dsimp [K_tail, C_tail]; ring
    linarith
  have hmain_lb : (1 / (4 * (p : ℝ))) * (u ^ M / (M.factorial : ℝ)) ≤
      ∫ t in (0 : ℝ)..(2 * Real.pi),
        Real.besselJ (2 * ((n : ℤ) + 0 * p) - 2 : ℤ) (2 * κ * h * Real.sin t) := by
    have hord : ((2 * ((n : ℤ) + 0 * p) - 2 : ℤ) : ℝ) = (M : ℝ) := by
      exact_mod_cast (show 2 * ((n : ℤ) + 0 * p) - 2 = (M : ℤ) by omega)
    exact (integral_besselJ_even_main_lb (by omega : 4 ≤ p) ⟨n, by omega⟩ hsq_le).trans_eq
      (intervalIntegral.integral_congr fun t _ ↦ by rw [hord])
  have hrem_ub : |∫ t in (0 : ℝ)..(2 * Real.pi),
        (Real.besselJ (2 * ((n : ℤ) + 0 * p) + 2 : ℤ) (2 * κ * h * Real.sin t) +
          2 * Real.besselJ (2 * ((n : ℤ) + 0 * p) : ℤ) (2 * κ * h * Real.sin t) *
            Real.cos (2 * t))| ≤
      (C_rem / (((M : ℝ) + 1) * ((M : ℝ) + 2))) * (u ^ M / (M.factorial : ℝ)) := by
    have h2kh : |2 * κ * h| / 2 = u := by
      rw [show 2 * κ * h = 2 * (κ * h) by ring, abs_mul, abs_of_pos two_pos]; ring
    have hpt : ∀ t ∈ Set.uIoc (0 : ℝ) (2 * Real.pi),
        ‖Real.besselJ (2 * ((n : ℤ) + 0 * p) + 2 : ℤ) (2 * κ * h * Real.sin t) +
            2 * Real.besselJ (2 * ((n : ℤ) + 0 * p) : ℤ) (2 * κ * h * Real.sin t) *
              Real.cos (2 * t)‖ ≤
          (u ^ (M + 4) / ((M + 4).factorial : ℝ) +
            2 * (u ^ (M + 2) / ((M + 2).factorial : ℝ))) := fun t _ ↦ by
      rw [Real.norm_eq_abs]
      have hb : ∀ q : ℤ, |Real.besselJ q (2 * κ * h * Real.sin t)| ≤
          u ^ q.natAbs / (q.natAbs.factorial : ℝ) := fun q ↦ by
        have hq := abs_besselJ_int_sin_le q (2 * κ * h) t; rwa [h2kh] at hq
      have h1 := hb (2 * ((n : ℤ) + 0 * p) + 2)
      rw [show (2 * ((n : ℤ) + 0 * p) + 2).natAbs = M + 4 by omega] at h1
      have h2 := hb (2 * ((n : ℤ) + 0 * p))
      rw [show (2 * ((n : ℤ) + 0 * p)).natAbs = M + 2 by omega] at h2
      have h3 : |2 * Real.besselJ (2 * ((n : ℤ) + 0 * p) : ℤ) (2 * κ * h * Real.sin t) *
          Real.cos (2 * t)| ≤ 2 * (u ^ (M + 2) / ((M + 2).factorial : ℝ)) := by
        rw [abs_mul, abs_mul, abs_of_pos two_pos, mul_assoc]
        exact mul_le_mul_of_nonneg_left
          ((mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans h2) two_pos.le
      exact (abs_add_le _ _).trans (add_le_add h1 h3)
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at hnorm
    have hm2 := pow_div_factorial_split hu_pos.le (M := M) (d := M + 2) le_rfl
    have hm4 := pow_div_factorial_split hu_pos.le (M := M) (d := M + 4) (by omega)
    rw [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one] at hm2
    rw [show M + 4 - (M + 2) = 2 by omega, Nat.factorial_two, Nat.cast_ofNat] at hm4
    have hm4' : u ^ (M + 4) / ((M + 4).factorial : ℝ) ≤
        (u ^ M / (M.factorial : ℝ)) * (u ^ 2 / (((M : ℝ) + 1) * ((M : ℝ) + 2))) * u ^ 2 :=
      hm4.trans (mul_le_mul_of_nonneg_left (by linarith [sq_nonneg u]) (by positivity))
    have hsum_eq :
        (u ^ M / (M.factorial : ℝ)) * (u ^ 2 / (((M : ℝ) + 1) * ((M : ℝ) + 2))) * u ^ 2 +
          2 * ((u ^ M / (M.factorial : ℝ)) * (u ^ 2 / (((M : ℝ) + 1) * ((M : ℝ) + 2)))) =
        (2 * u ^ 2 + u ^ 4) / (((M : ℝ) + 1) * ((M : ℝ) + 2)) * (u ^ M / (M.factorial : ℝ)) := by
      ring
    exact hnorm.trans ((mul_le_mul_of_nonneg_right
      (by linarith : u ^ (M + 4) / ((M + 4).factorial : ℝ) +
          2 * (u ^ (M + 2) / ((M + 2).factorial : ℝ)) ≤
        (2 * u ^ 2 + u ^ 4) / (((M : ℝ) + 1) * ((M : ℝ) + 2)) *
          (u ^ M / (M.factorial : ℝ))) Real.two_pi_pos.le).trans_eq (by dsimp [C_rem]; ring))
  have hM2p : (M : ℝ) + 2 = (p : ℝ) := by exact_mod_cast (by omega : M + 2 = p)
  have hterm0_lb : (3 / (16 * (p : ℝ))) * (u ^ M / (M.factorial : ℝ)) ≤ term 0 := by
    have hc1 : Continuous fun t : ℝ ↦
        Real.besselJ (2 * ((n : ℤ) + 0 * p) - 2 : ℤ) (2 * κ * h * Real.sin t) :=
      (Real.continuous_besselJ_int _).comp (by fun_prop)
    have hc2 : Continuous fun t : ℝ ↦
        Real.besselJ (2 * ((n : ℤ) + 0 * p) + 2 : ℤ) (2 * κ * h * Real.sin t) +
          2 * Real.besselJ (2 * ((n : ℤ) + 0 * p) : ℤ) (2 * κ * h * Real.sin t) *
            Real.cos (2 * t) :=
      ((Real.continuous_besselJ_int _).comp (by fun_prop)).add
        ((continuous_const.mul ((Real.continuous_besselJ_int _).comp (by fun_prop))).mul
          (by fun_prop))
    have hsplit : term 0 =
        (∫ t in (0 : ℝ)..(2 * Real.pi),
          Real.besselJ (2 * ((n : ℤ) + 0 * p) - 2 : ℤ) (2 * κ * h * Real.sin t)) +
        (∫ t in (0 : ℝ)..(2 * Real.pi),
          (Real.besselJ (2 * ((n : ℤ) + 0 * p) + 2 : ℤ) (2 * κ * h * Real.sin t) +
            2 * Real.besselJ (2 * ((n : ℤ) + 0 * p) : ℤ) (2 * κ * h * Real.sin t) *
              Real.cos (2 * t))) := by
      rw [← intervalIntegral.integral_add (hc1.intervalIntegrable _ _)
        (hc2.intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun t _ ↦ by ring
    have hrem_small : C_rem / (((M : ℝ) + 1) * ((M : ℝ) + 2)) ≤ 1 / (16 * (p : ℝ)) := by
      rw [hM2p, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hrem_le, show (0 : ℝ) < (p : ℝ) by positivity]
    have := (abs_le.mp hrem_ub).1
    have := mul_le_mul_of_nonneg_right hrem_small (by positivity : 0 ≤ u ^ M / (M.factorial : ℝ))
    have : 1 / (4 * (p : ℝ)) * (u ^ M / (M.factorial : ℝ)) -
        1 / (16 * (p : ℝ)) * (u ^ M / (M.factorial : ℝ)) =
        3 / (16 * (p : ℝ)) * (u ^ M / (M.factorial : ℝ)) := by ring
    rw [hsplit]; linarith
  have htsum_lb : (5 / (16 * (p : ℝ))) * (u ^ M / (M.factorial : ℝ)) ≤ ∑' m : ℤ, term m := by
    have htail_small : C_tail / (((M : ℝ) + 1) * ((M : ℝ) + 2)) ≤ 1 / (16 * (p : ℝ)) := by
      rw [hM2p, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [htail_le, show (0 : ℝ) < (p : ℝ) by positivity]
    have := neg_abs_le (∑' j : ℕ, term ((j + 1 : ℕ) : ℤ))
    have := neg_abs_le (∑' j : ℕ, term (-((j + 1 : ℕ) + 1 : ℕ) : ℤ))
    have := mul_le_mul_of_nonneg_right htail_small (by positivity : 0 ≤ u ^ M / (M.factorial : ℝ))
    have : 2 * (3 / (16 * (p : ℝ)) * (u ^ M / (M.factorial : ℝ))) -
        1 / (16 * (p : ℝ)) * (u ^ M / (M.factorial : ℝ)) =
        5 / (16 * (p : ℝ)) * (u ^ M / (M.factorial : ℝ)) := by ring
    rw [htsum_split]; linarith
  have heig_re : (circulantEig (diskStiffnessMatrix κ h p) ⟨n, by omega⟩).re =
      (p : ℝ) * ((1 / 4 : ℝ) * κ ^ 2 * h * ∑' m : ℤ, term m) := by
    rw [circulantEig_diskStiffnessMatrix_eq_tsum_besselJ hh ⟨n, by omega⟩]
    change ((p : ℂ) * ∑' m : ℤ, (((1 / 4 : ℝ) * κ ^ 2 * h * term m : ℝ) : ℂ)).re = _
    rw [← Complex.ofReal_tsum, tsum_mul_left,
      show (p : ℂ) * (((1 / 4 : ℝ) * κ ^ 2 * h * ∑' m : ℤ, term m : ℝ) : ℂ) =
        (((p : ℝ) * ((1 / 4 : ℝ) * κ ^ 2 * h * ∑' m : ℤ, term m) : ℝ) : ℂ) by push_cast; rfl,
      Complex.ofReal_re]
  rw [heig_re]
  have hp0 : (p : ℝ) ≠ 0 := by positivity
  calc (5 / 64 : ℝ) * κ ^ 2 * h * (u ^ M / (M.factorial : ℝ))
      = (p : ℝ) * ((1 / 4 : ℝ) * κ ^ 2 * h) *
          ((5 / (16 * (p : ℝ))) * (u ^ M / (M.factorial : ℝ))) := by field_simp [hp0]; ring
    _ ≤ (p : ℝ) * ((1 / 4 : ℝ) * κ ^ 2 * h) * ∑' m : ℤ, term m :=
        mul_le_mul_of_nonneg_left htsum_lb (by positivity)
    _ = _ := by ring

/-- Refutation of the asymptotic stiffness-conditioning order estimate
$(\lambda_{p/2}(\mathtt{D}^{\mathrm{disk}}))^{-1} \approx C (p + 2)! (\kappa h)^{-(p + 2)}$:
for every $\kappa \neq 0$ and $h > 0$, the ratio
$(\lambda_{p/2}(\mathtt{D}^{\mathrm{disk}}))^{-1} / ((p + 2)! |\kappa h|^{-(p + 2)})$
along even $p = 2(k + 2)$ tends to $0$ as $k \to \infty$
(since the true leading order is $(p - 2)! |\kappa h|^{-(p - 2)}$). -/
theorem erratum_stiffness_cond_order {κ h : ℝ} (hκ : κ ≠ 0) (hh : 0 < h) :
    Filter.Tendsto
      (fun k : ℕ ↦
        ((circulantEig (diskStiffnessMatrix κ h (2 * (k + 2))) ⟨k + 2, by omega⟩).re)⁻¹ /
          (((2 * (k + 2) + 2).factorial : ℝ) * |κ * h| ^ (-((2 * (k + 2) : ℤ) + 2))))
      Filter.atTop (nhds 0) := by
  set u : ℝ := |κ * h|
  have hu_pos : 0 < u := abs_pos.mpr (mul_ne_zero hκ hh.ne')
  have hkh_pos : 0 < κ ^ 2 * h := mul_pos (sq_pos_of_ne_zero hκ) hh
  have hbound : ∀ᶠ k : ℕ in Filter.atTop,
      0 ≤ ((circulantEig (diskStiffnessMatrix κ h (2 * (k + 2))) ⟨k + 2, by omega⟩).re)⁻¹ /
            (((2 * (k + 2) + 2).factorial : ℝ) * u ^ (-((2 * (k + 2) : ℤ) + 2))) ∧
      ((circulantEig (diskStiffnessMatrix κ h (2 * (k + 2))) ⟨k + 2, by omega⟩).re)⁻¹ /
            (((2 * (k + 2) + 2).factorial : ℝ) * u ^ (-((2 * (k + 2) : ℤ) + 2))) ≤
        (64 * u ^ 4 / (5 * κ ^ 2 * h)) / ((k : ℝ) + 1) := by
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (2 * u ^ 2)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (16 * (2 * Real.pi * (2 * u ^ 2 + u ^ 4)))
    obtain ⟨N₃, hN₃⟩ := exists_nat_gt
      (16 * (2 * (2 * Real.pi * (1 + 2 * u ^ 2 + u ^ 4)) * Real.exp u * u ^ 2))
    filter_upwards [Filter.eventually_ge_atTop (max N₁ (max N₂ N₃))] with k hk
    set p : ℕ := 2 * (k + 2)
    set M : ℕ := p - 2
    have hM_ge : (N₁ : ℝ) ≤ (M : ℝ) + 1 ∧ (N₂ : ℝ) ≤ (M : ℝ) + 1 ∧ (N₃ : ℝ) ≤ (M : ℝ) + 1 := by
      refine ⟨?_, ?_, ?_⟩ <;> exact_mod_cast (show _ ≤ M + 1 by omega)
    have heig_lb := stiffness_eig_lower_of_large hκ hh (k := k) (by linarith) (by linarith)
      (by linarith)
    have heig_pos : 0 < (circulantEig (diskStiffnessMatrix κ h p) ⟨k + 2, by omega⟩).re :=
      lt_of_lt_of_le (by positivity) heig_lb
    have hdenom_pos : 0 < ((p + 2).factorial : ℝ) * u ^ (-((p : ℤ) + 2)) :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (zpow_pos hu_pos _)
    refine ⟨div_nonneg (inv_nonneg.mpr heig_pos.le) hdenom_pos.le,
      (div_le_div_of_nonneg_right (inv_anti₀ (by positivity) heig_lb) hdenom_pos.le).trans ?_⟩
    have hzpow : u ^ (-((p : ℤ) + 2)) = (u ^ (M + 4))⁻¹ := by
      rw [zpow_neg, show ((p : ℤ) + 2) = ((M + 4 : ℕ) : ℤ) by omega, zpow_natCast]
    have hfac_p2 : ((p + 2).factorial : ℝ) =
        ((M : ℝ) + 4) * ((M : ℝ) + 3) * ((M : ℝ) + 2) * ((M : ℝ) + 1) * (M.factorial : ℝ) := by
      have hN : (p + 2).factorial = (M + 4) * (M + 3) * (M + 2) * (M + 1) * M.factorial := by
        rw [show p + 2 = M + 4 by omega, Nat.factorial_succ (M + 3), Nat.factorial_succ (M + 2),
          Nat.factorial_succ (M + 1), Nat.factorial_succ M]; ring
      exact_mod_cast hN
    rw [hzpow, hfac_p2, pow_add]
    have hsimp : ((5 / 64 : ℝ) * κ ^ 2 * h * (u ^ M / (M.factorial : ℝ)))⁻¹ /
          (((M : ℝ) + 4) * ((M : ℝ) + 3) * ((M : ℝ) + 2) * ((M : ℝ) + 1) * (M.factorial : ℝ) *
            (u ^ M * u ^ 4)⁻¹) =
        (64 * u ^ 4 / (5 * κ ^ 2 * h)) /
          (((M : ℝ) + 4) * ((M : ℝ) + 3) * ((M : ℝ) + 2) * ((M : ℝ) + 1)) := by
      field_simp [Nat.cast_ne_zero.mpr M.factorial_ne_zero, pow_ne_zero M hu_pos.ne', hkh_pos.ne']
    rw [hsimp]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
    have h1 : (1 : ℝ) ≤ ((M : ℝ) + 4) * ((M : ℝ) + 3) * ((M : ℝ) + 2) :=
      calc (1 : ℝ) = 1 * 1 * 1 := by norm_num
        _ ≤ ((M : ℝ) + 4) * ((M : ℝ) + 3) * ((M : ℝ) + 2) := by gcongr <;> linarith
    have hkM : (k : ℝ) + 1 ≤ (M : ℝ) + 1 := by exact_mod_cast (by omega : k + 1 ≤ M + 1)
    nlinarith [show (0 : ℝ) < (M : ℝ) + 1 by positivity]
  have hzero : Filter.Tendsto (fun k : ℕ ↦ (64 * u ^ 4 / (5 * κ ^ 2 * h)) / ((k : ℝ) + 1))
      Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp
        (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    rw [show (fun k : ℕ ↦ (64 * u ^ 4 / (5 * κ ^ 2 * h)) / ((k : ℝ) + 1)) =
      fun (k : ℕ) ↦ (64 * u ^ 4 / (5 * κ ^ 2 * h)) * ((k : ℝ) + 1)⁻¹ by
        ext k; rw [div_eq_mul_inv]]
    simpa using (tendsto_const_nhds (x := 64 * u ^ 4 / (5 * κ ^ 2 * h))).mul hinv
  exact squeeze_zero' (hbound.mono fun _ h ↦ h.1) (hbound.mono fun _ h ↦ h.2) hzero

/-! ### 4. Polygonal `bCoeff` Sign Counterexample -/

/-- Counterexample to the sign of $|i - j|\pi/p$ in `\label{eqsum1}`:
at $p = 4$, $i = 0$, $j = 1$, $s = 0$, $t = 0$, $b(2s + i - j, t) = \sin(\pi/4) = \sqrt{2}/2$
whereas the literal formula evaluates to $\sin(-\pi/4) = -\sqrt{2}/2$. -/
theorem erratum_eqsum1_bCoeff_sign :
    bCoeff 4 (2 * (0 : ℤ) + ((0 : ℤ) - 1)) 0 ≠
      Real.sin (0 - |(0 : ℤ) - 1| * Real.pi / 4 - 2 * (0 : ℝ) * Real.pi / 4) := by
  rw [bCoeff_def, dirAngle_def,
    show (0 : ℝ) - 2 * Real.pi * ((2 * (0 : ℤ) + ((0 : ℤ) - 1) : ℤ) : ℝ) / (4 : ℕ) / 2 =
      Real.pi / 4 by push_cast; ring,
    show (0 : ℝ) - ((|(0 : ℤ) - 1| : ℤ) : ℝ) * Real.pi / 4 - 2 * (0 : ℝ) * Real.pi / 4 =
      -(Real.pi / 4) by norm_num, Real.sin_neg, Real.sin_pi_div_four]
  intro h; linarith [show (0 : ℝ) < Real.sqrt 2 / 2 by positivity]

/-! ### 5. Non-Hermiticity of the Complex-Conjugated System Matrix -/

private lemma crossMatrix_seg_entry (a b : EuclideanSpace ℝ (Fin 2)) (hab : a ≠ b) :
    ∫ s in (0 : ℝ)..1,
      normalDeriv (planeWave Real.pi 0 (evenDir 4 0)) ((1 - s) • a + s • b)
        (curveOutwardNormal (fun t ↦ (1 - t) • a + t • b) s) *
      star (planeWave Real.pi 0 (evenDir 4 2) ((1 - s) • a + s • b)) *
      (curveSpeed (fun t ↦ (1 - t) • a + t • b) s : ℂ) =
    Complex.I * (Real.pi : ℂ) * ((b.ofLp 1 - a.ofLp 1 : ℝ) : ℂ) *
      ∫ s in (0 : ℝ)..1,
        Complex.exp (Complex.I * (Real.pi : ℂ) *
          ((2 * ((1 - s) * a.ofLp 0 + s * b.ofLp 0) : ℝ) : ℂ)) := by
  let γ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ (1 - t) • a + t • b
  have hd_coord : ∀ (i : Fin 2) (s : ℝ), deriv (fun t ↦ (γ t).ofLp i) s = b.ofLp i - a.ofLp i :=
    fun i s ↦ by
      rw [show (fun t : ℝ ↦ (γ t).ofLp i) = fun t ↦ (1 - t) * a.ofLp i + t * b.ofLp i by
        ext t; simp [γ]]
      have hd1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * a.ofLp i) (-a.ofLp i) s :=
        (((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id' s)).mul_const (a.ofLp i)).congr_deriv
          (by ring)
      have hd2 : HasDerivAt (fun t : ℝ ↦ t * b.ofLp i) (b.ofLp i) s :=
        ((hasDerivAt_id' s).mul_const (b.ofLp i)).congr_deriv (by ring)
      exact (hd1.add hd2).deriv.trans (by ring)
  have hspd_pos : 0 < Real.sqrt ((b.ofLp 0 - a.ofLp 0) ^ 2 + (b.ofLp 1 - a.ofLp 1) ^ 2) := by
    refine Real.sqrt_pos.mpr ?_
    by_contra hle
    push Not at hle
    apply hab; ext i; fin_cases i
    · change a.ofLp 0 = b.ofLp 0
      nlinarith [sq_nonneg (b.ofLp 0 - a.ofLp 0), sq_nonneg (b.ofLp 1 - a.ofLp 1)]
    · change a.ofLp 1 = b.ofLp 1
      nlinarith [sq_nonneg (b.ofLp 0 - a.ofLp 0), sq_nonneg (b.ofLp 1 - a.ofLp 1)]
  have hd0 : evenDir 4 0 = polarVec 1 0 := by simp [evenDir_def, dirAngle_zero]
  have hd2 : evenDir 4 2 = polarVec 1 Real.pi := by
    rw [evenDir_def, dirAngle_def]; congr 1; push_cast; ring
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change (normalDeriv (planeWave Real.pi 0 (evenDir 4 0)) (γ s) (curveOutwardNormal γ s) *
      star (planeWave Real.pi 0 (evenDir 4 2) (γ s))) * (curveSpeed γ s : ℂ) = _
  rw [normalDeriv_planeWave]
  have hinner_n : ⟪evenDir 4 0, curveOutwardNormal γ s⟫_ℝ * curveSpeed γ s =
      b.ofLp 1 - a.ofLp 1 := by
    rw [curveOutwardNormal_def, inner_smul_right, curveSpeed_def, hd_coord 0 s, hd_coord 1 s, hd0,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Fin.sum_univ_two, dotProduct, Pi.star_apply, polarVec_ofLp_zero, polarVec_ofLp_one,
      Real.cos_zero, Real.sin_zero, mul_one, mul_zero, star_trivial, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_zero]
    field_simp [hspd_pos.ne']
  have hinner_d : ⟪evenDir 4 0 - evenDir 4 2, γ s - 0⟫_ℝ =
      2 * ((1 - s) * a.ofLp 0 + s * b.ofLp 0) := by
    rw [sub_zero, hd0, hd2, EuclideanSpace.inner_eq_star_dotProduct]
    simp [Fin.sum_univ_two, dotProduct, γ]; ring
  have hinner_nC : ((⟪evenDir 4 0, curveOutwardNormal γ s⟫_ℝ : ℝ) : ℂ) *
      (curveSpeed γ s : ℂ) = ((b.ofLp 1 - a.ofLp 1 : ℝ) : ℂ) := by exact_mod_cast hinner_n
  calc Complex.I * (Real.pi : ℂ) * planeWave Real.pi 0 (evenDir 4 0) (γ s) *
          ((⟪evenDir 4 0, curveOutwardNormal γ s⟫_ℝ : ℝ) : ℂ) *
          star (planeWave Real.pi 0 (evenDir 4 2) (γ s)) * (curveSpeed γ s : ℂ)
      = Complex.I * (Real.pi : ℂ) *
          (((⟪evenDir 4 0, curveOutwardNormal γ s⟫_ℝ : ℝ) : ℂ) * (curveSpeed γ s : ℂ)) *
          (planeWave Real.pi 0 (evenDir 4 0) (γ s) *
            star (planeWave Real.pi 0 (evenDir 4 2) (γ s))) := by ring
    _ = _ := by rw [hinner_nC, planeWave_mul_star, hinner_d]

/-- Counterexample to writing $\mathtt{S} - \overline{\mathtt{S}}$ in place of
$\mathtt{S} - \mathtt{S}^*$ in the system matrix formula on a regular triangle:
at $L = 3, p = 4, h = 1, \kappa = \pi$, the matrix
$\kappa^2 \mathtt{M} + i \kappa (\mathtt{S} - \overline{\mathtt{S}}) + \mathtt{D}$ fails to be
Hermitian since $\mathrm{Im}(\mathtt{S}_{0,2}) = \pi\sqrt{3} \neq -\pi\sqrt{3}$. -/
theorem erratum_systemMatrix_conj_not_hermitian :
    let Γ := (regularPolygon 1 zero_lt_one 3 (by decide)).boundary
    let M := massMatrix Γ Real.pi 0 (evenDirFin 4)
    let S := crossMatrix Γ Real.pi 0 (evenDirFin 4)
    let D := stiffnessMatrix Γ Real.pi 0 (evenDirFin 4)
    ¬ (((Real.pi : ℂ) ^ 2) • M +
        (Complex.I * (Real.pi : ℂ)) • (S - S.map star) + D).IsHermitian := by
  intro Γ M S D hHerm
  have hM : (((Real.pi : ℂ) ^ 2) • M).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, map_pow,
      Complex.conj_ofReal, (isHermitian_massMatrix Γ Real.pi 0 (evenDirFin 4)).eq]
  have hD : D.IsHermitian := isHermitian_stiffnessMatrix Γ Real.pi 0 (evenDirFin 4)
  have hSterm : ((Complex.I * (Real.pi : ℂ)) • (S - S.map star)).IsHermitian := by
    simpa [add_sub_cancel_right, add_sub_cancel_left] using (hHerm.sub hD).sub hM
  have h02 := congrFun (congrFun hSterm.eq (0 : Fin 4)) (2 : Fin 4)
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.map_apply,
    smul_eq_mul, star_mul', star_sub, Complex.star_def, Complex.conj_I,
    Complex.conj_ofReal, Complex.conj_conj] at h02
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hsub_eq : S 0 2 - conj (S 0 2) = S 2 0 - conj (S 2 0) :=
    mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero hpiC) (by linear_combination -h02)
  have him_eq : (S 0 2).im = (S 2 0).im := by
    have h1 := congrArg Complex.im hsub_eq
    simp only [Complex.sub_im, Complex.conj_im, sub_neg_eq_add] at h1; linarith
  have he0_dir : evenDirFin 4 (0 : Fin 4) = evenDir 4 0 := by rw [evenDirFin_apply]; rfl
  have he2_dir : evenDirFin 4 (2 : Fin 4) = evenDir 4 2 := by rw [evenDirFin_apply]; rfl
  have hS20_conj : S 2 0 = star (S 0 2) := by
    have hd_neg : evenDir 4 2 = -evenDir 4 0 := by
      rw [evenDir_def, evenDir_def, dirAngle_zero, dirAngle_def,
        show 2 * Real.pi * ((2 : ℤ) : ℝ) / (4 : ℕ) = Real.pi by push_cast; ring]
      ext i; fin_cases i <;> simp [polarVec_def]
    have hstar_bli : ∀ (F : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℂ),
        star (boundaryLineIntegral Γ F) = boundaryLineIntegral Γ fun x n ↦ star (F x n) := by
      intro F; rw [boundaryLineIntegral_def, boundaryLineIntegral_def]
      induction Γ with
      | nil => simp
      | cons seg rest ih =>
        simp only [List.map_cons, List.sum_cons, star_add, ih]
        congr 1; rw [RCLike.star_def, ← intervalIntegral.intervalIntegral_conj]
        exact intervalIntegral.integral_congr fun t _ ↦ by simp
    dsimp [S]; rw [crossMatrix_apply, crossMatrix_apply, ← Complex.star_def, hstar_bli]
    congr 1; ext x n
    rw [he0_dir, he2_dir, normalDeriv_planeWave, normalDeriv_planeWave, hd_neg, inner_neg_left]
    simp only [star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
      Complex.ofReal_neg, Complex.conj_conj]; ring
  have him_zero : (S 0 2).im = 0 := by
    rw [hS20_conj, Complex.star_def, Complex.conj_im] at him_eq; linarith
  set P := regularPolygon 1 zero_lt_one 3 (by decide)
  set v0 := P.vertex ⟨0, by decide⟩
  set v1 := P.vertex ⟨1, by decide⟩
  set v2 := P.vertex ⟨2, by decide⟩
  have hv0 : v0.ofLp 0 = 1 ∧ v0.ofLp 1 = 0 := by
    simp [v0, P, CyclicPolygon.vertex_apply, polarVec_ofLp_zero, polarVec_ofLp_one]
  have hv1 : v1.ofLp 0 = -(1 / 2) ∧ v1.ofLp 1 = Real.sqrt 3 / 2 := by
    dsimp only [v1]
    rw [CyclicPolygon.vertex_apply, polarVec_ofLp_zero, polarVec_ofLp_one, regularPolygon_h,
      show P.θ ⟨1, by decide⟩ = Real.pi - Real.pi / 3 by simp [P, regularPolygon_θ]; ring,
      Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
    norm_num
  have hv2 : v2.ofLp 0 = -(1 / 2) ∧ v2.ofLp 1 = -(Real.sqrt 3 / 2) := by
    dsimp only [v2]
    rw [CyclicPolygon.vertex_apply, polarVec_ofLp_zero, polarVec_ofLp_one, regularPolygon_h,
      show P.θ ⟨2, by decide⟩ = Real.pi / 3 + Real.pi by simp [P, regularPolygon_θ]; ring,
      Real.cos_add_pi, Real.sin_add_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
    norm_num
  have hv01 : v0 ≠ v1 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h; linarith [hv0.1, hv1.1]
  have hv12 : v1 ≠ v2 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 1) h
    have : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    linarith [hv1.2, hv2.2]
  have hv20 : v2 ≠ v0 := fun h ↦ by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x.ofLp 0) h; linarith [hv2.1, hv0.1]
  have hint_exp3 : ∀ (a b : ℝ), a ≠ 0 →
      ∫ s in (0 : ℝ)..1, Complex.exp (Complex.I * ((a * s + b : ℝ) : ℂ)) =
        (Complex.I * (a : ℂ))⁻¹ *
          (Complex.exp (Complex.I * ((a + b : ℝ) : ℂ)) - Complex.exp (Complex.I * (b : ℂ))) := by
    intro a b ha
    have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha
    have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ (Complex.I * (a : ℂ))⁻¹ *
            Complex.exp (Complex.I * ((a * t + b : ℝ) : ℂ)))
          (Complex.exp (Complex.I * ((a * s + b : ℝ) : ℂ))) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * ((a * t + b : ℝ) : ℂ))
          (Complex.I * (a : ℂ)) s := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (a : ℂ) * (t : ℂ) + (b : ℂ)) (a : ℂ) s := by
          simpa using
            ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (a : ℂ)).add_const (b : ℂ)
        simpa [Complex.ofReal_add, Complex.ofReal_mul] using h1.const_mul Complex.I
      have h2 := ((Complex.hasDerivAt_exp _).comp s hlin).const_mul (Complex.I * (a : ℂ))⁻¹
      exact h2.congr_deriv (by field_simp [Complex.I_ne_zero, ha'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous _).intervalIntegrable _ _), mul_one, mul_zero, zero_add]; ring
  have hexp_neg_pi : Complex.exp (Complex.I * ((-Real.pi : ℝ) : ℂ)) = -1 := by
    rw [Complex.ofReal_neg, mul_neg,
      show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring,
      Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  have hexp_two_pi : Complex.exp (Complex.I * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) =
        ((1 : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
    exact Complex.exp_int_mul_two_pi_mul_I 1
  have hS02_val : S 0 2 = ((2 * Real.sqrt 3 / 3 : ℝ) : ℂ) +
      Complex.I * ((Real.pi * Real.sqrt 3 : ℝ) : ℂ) := by
    have hΓ_eq : Γ = [⟨0, 1, zero_lt_one, fun s ↦ (1 - s) • v0 + s • v1⟩,
        ⟨0, 1, zero_lt_one, fun s ↦ (1 - s) • v1 + s • v2⟩,
        ⟨0, 1, zero_lt_one, fun s ↦ (1 - s) • v2 + s • v0⟩] := by
      dsimp only [Γ]; rw [CyclicPolygon.boundary_def, polygonBoundary_def]
      split_ifs
      · rw [List.ofFn_succ, List.ofFn_succ, List.ofFn_succ, List.ofFn_zero]; rfl
      · omega
    dsimp [S]; rw [crossMatrix_apply, boundaryLineIntegral_def, hΓ_eq, he0_dir, he2_dir]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    rw [crossMatrix_seg_entry v0 v1 hv01, crossMatrix_seg_entry v1 v2 hv12,
      crossMatrix_seg_entry v2 v0 hv20]
    have he0 : ∫ s in (0 : ℝ)..1, Complex.exp (Complex.I * (Real.pi : ℂ) *
        ((2 * ((1 - s) * v0.ofLp 0 + s * v1.ofLp 0) : ℝ) : ℂ)) =
        -2 * Complex.I / (3 * (Real.pi : ℂ)) := by
      rw [show (fun s : ℝ ↦ Complex.exp (Complex.I * (Real.pi : ℂ) *
            ((2 * ((1 - s) * v0.ofLp 0 + s * v1.ofLp 0) : ℝ) : ℂ))) =
          fun s ↦ Complex.exp (Complex.I * (((-3 * Real.pi) * s + 2 * Real.pi : ℝ) : ℂ)) by
            ext s; rw [hv0.1, hv1.1]; congr 1; push_cast; ring,
        hint_exp3 (-3 * Real.pi) (2 * Real.pi) (by linarith [Real.pi_pos]),
        show (-3 * Real.pi + 2 * Real.pi : ℝ) = -Real.pi by ring, hexp_neg_pi, hexp_two_pi]
      push_cast; field_simp [Complex.I_ne_zero, hpiC]; ring_nf; rw [Complex.I_sq]; ring
    have he1 : ∫ s in (0 : ℝ)..1, Complex.exp (Complex.I * (Real.pi : ℂ) *
        ((2 * ((1 - s) * v1.ofLp 0 + s * v2.ofLp 0) : ℝ) : ℂ)) = -1 := by
      rw [show (fun s : ℝ ↦ Complex.exp (Complex.I * (Real.pi : ℂ) *
            ((2 * ((1 - s) * v1.ofLp 0 + s * v2.ofLp 0) : ℝ) : ℂ))) = fun _ ↦ (-1 : ℂ) by
            ext s; rw [hv1.1, hv2.1, show 2 * ((1 - s) * -(1 / 2) + s * -(1 / 2)) = -1 by ring,
              show Complex.I * (Real.pi : ℂ) * ((-1 : ℝ) : ℂ) =
                Complex.I * ((-Real.pi : ℝ) : ℂ) by push_cast; ring, hexp_neg_pi],
        intervalIntegral.integral_const, sub_zero, one_smul]
    have he2 : ∫ s in (0 : ℝ)..1, Complex.exp (Complex.I * (Real.pi : ℂ) *
        ((2 * ((1 - s) * v2.ofLp 0 + s * v0.ofLp 0) : ℝ) : ℂ)) =
        -2 * Complex.I / (3 * (Real.pi : ℂ)) := by
      rw [show (fun s : ℝ ↦ Complex.exp (Complex.I * (Real.pi : ℂ) *
            ((2 * ((1 - s) * v2.ofLp 0 + s * v0.ofLp 0) : ℝ) : ℂ))) =
          fun s ↦ Complex.exp (Complex.I * (((3 * Real.pi) * s + (-Real.pi) : ℝ) : ℂ)) by
            ext s; rw [hv2.1, hv0.1]; congr 1; push_cast; ring,
        hint_exp3 (3 * Real.pi) (-Real.pi) (by positivity),
        show (3 * Real.pi + -Real.pi : ℝ) = 2 * Real.pi by ring, hexp_two_pi, hexp_neg_pi]
      push_cast; field_simp [Complex.I_ne_zero, hpiC]; ring_nf; rw [Complex.I_sq]; ring
    rw [he0, he1, he2, hv0.2, hv1.2, hv2.2, sub_zero, zero_sub, Complex.ofReal_neg,
      Complex.ofReal_sub, Complex.ofReal_neg, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_ofNat,
      Complex.ofReal_mul]
    field_simp [hpiC]; ring_nf; rw [Complex.I_sq]; ring
  rw [hS02_val] at him_zero
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, zero_mul, one_mul, zero_add] at him_zero
  linarith [mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3))]

end Papers.arxiv_2509_14500
