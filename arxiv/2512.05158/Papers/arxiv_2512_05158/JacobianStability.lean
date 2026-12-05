module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Byung Gyu Chae, "Continuous-Time
   Homeostatic Dynamics for Reentrant Inference Models", arXiv:2512.05158,
   https://arxiv.org/abs/2512.05158. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.HyperbolicLinear
public import PaperLib.Analysis.ODE.LocalStability
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2512_05158.Formulation

import PaperLib.Analysis.Matrix.RayleighBound
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Jacobian Spectral Stability, Small-Gain Criteria, and Critical Reentry Gain

This module formalizes in Lean with standard axioms the Jacobian spectral theory, small-gain local
attraction criteria (together with the sharp sign-repaired small-gain theorem and explicit
standing-assumption-compliant counterexamples to the subcritical sign misprint), Lipschitz
preactivation trajectory boundedness, and critical stability surface for Fast-Weights Homeostatic
Reentry Networks (FHRNs) from Byung Gyu Chae, *"Continuous-Time Homeostatic Dynamics for Reentrant
Inference Models"* (`arXiv:2512.05158v1`).

## Main declarations

* `Papers.arxiv_2512_05158.homeostaticFDeriv`, `hasFDerivAt_homeostaticField`,
  `inner_homeostaticFDeriv_comm`, `homeostaticFDeriv_apply_self`,
  `homeostaticFDeriv_apply_of_ortho`, `negHomeostaticJacobianMatrix`, `homeostaticJacobianMatrix`,
  `minEigenvalueNegHomeostatic`, `minEigenvalueNegHomeostatic_eq_of_two_le`,
  `minEigenvalueNegHomeostatic_eq_of_eq_one`.
* `Papers.arxiv_2512_05158.fhrnJacobian`, `hasFDerivAt_fhrnField`, `fhrnJacobianMatrix`,
  `toEuclideanCLM_fhrnJacobianMatrix`.
* `Papers.arxiv_2512_05158.eigenvalueReSet`, `spectralAbscissa`,
  `spectralAbscissa_lt_zero_iff_isHurwitzStable`, `opEigenvalueReSet`, `opSpectralAbscissa`,
  `opSpectralAbscissa_toEuclideanCLM`, `opSpectralAbscissa_lt_zero_iff_isHurwitzStable`,
  `exists_ball_localExpDecay_fhrn_of_opSpectralAbscissa_neg`.
* `Papers.arxiv_2512_05158.re_le_of_aeval_charpoly_fhrnJacobian`,
  `opSpectralAbscissa_fhrnJacobian_le`, `isHurwitzStable_fhrnJacobian_of_small_gain`,
  `exists_ball_localExpDecay_fhrn_of_small_gain`,
  `isHurwitzStable_fhrnJacobian_of_supercritical_printed_small_gain`,
  `errata_eq12_subcritical_stationary_counterexample`,
  `errata_eq12_origin_autonomous_counterexample`.
* `Papers.arxiv_2512_05158.norm_le_of_isFHRNSolutionFrom_lipschitz`,
  `norm_le_of_isFHRNSolutionFrom_lipschitz_small_gain`.
* `Papers.arxiv_2512_05158.criticalReentryNorm`, `effectiveReentryGain`,
  `effectiveGainJacobian`, `effectiveReentryGain_lt_one_iff`,
  `strictAntiOn_criticalReentryNorm_gamma`, `strictMonoOn_criticalReentryNorm_beta_of_one_lt`,
  `strictAntiOn_criticalReentryNorm_beta_of_lt_one`,
  `isHurwitzStable_effectiveGainJacobian_of_lt_one`,
  `opSpectralAbscissa_effectiveGainJacobian_of_posSemidef`,
  `isHurwitzStable_effectiveGainJacobian_iff_of_posSemidef`,
  `opSpectralAbscissa_effectiveGainJacobian_of_skew`.

## Source correspondence

* Section 2.2, Eq. (10) (`arXivpaper_Chae.tex`, lines 211–222): `fhrnJacobian`,
  `hasFDerivAt_fhrnField`, `fhrnJacobianMatrix`, `toEuclideanCLM_fhrnJacobianMatrix`.
* Section 2.2, Eq. (11) & Section 3, Fig. 2(b) (`arXivpaper_Chae.tex`, lines 223–227, 351–355):
  `homeostaticFDeriv`, `hasFDerivAt_homeostaticField`, `inner_homeostaticFDeriv_comm`,
  `homeostaticFDeriv_apply_self`, `homeostaticFDeriv_apply_of_norm_eq_one_of_ortho`,
  `negHomeostaticJacobianMatrix`, `minEigenvalueNegHomeostatic`,
  `minEigenvalueNegHomeostatic_eq_of_two_le`, `minEigenvalueNegHomeostatic_eq_of_eq_one`.
* Section 2.2, spectral abscissa & local attraction (`arXivpaper_Chae.tex`, lines 229–252):
  `spectralAbscissa`, `opSpectralAbscissa`, `spectralAbscissa_lt_zero_iff_isHurwitzStable`,
  `opSpectralAbscissa_lt_zero_iff_isHurwitzStable`,
  `exists_ball_localExpDecay_fhrn_of_opSpectralAbscissa_neg`.
* Section 2.2, Eq. (12) small-gain criterion (`arXivpaper_Chae.tex`, lines 240–252):
  `re_le_of_aeval_charpoly_fhrnJacobian`, `isHurwitzStable_fhrnJacobian_of_small_gain`,
  `exists_ball_localExpDecay_fhrn_of_small_gain`,
  `isHurwitzStable_fhrnJacobian_of_supercritical_printed_small_gain`.
* Section 2.2, Lipschitz preactivation boundedness (`arXivpaper_Chae.tex`, lines 254–261):
  `norm_le_of_isFHRNSolutionFrom_lipschitz`, `norm_le_of_isFHRNSolutionFrom_lipschitz_small_gain`.
* Section 3, Fig. 4 critical stability surface & effective reentry gain (`arXivpaper_Chae.tex`,
  lines 392–445): `criticalReentryNorm`, `effectiveReentryGain`, `effectiveGainJacobian`,
  `effectiveReentryGain_lt_one_iff`, `isHurwitzStable_effectiveGainJacobian_of_lt_one`,
  `opSpectralAbscissa_effectiveGainJacobian_of_posSemidef`,
  `isHurwitzStable_effectiveGainJacobian_iff_of_posSemidef`.

## Formalization Notes

* Section 2.2, Eq. (12) (`arXivpaper_Chae.tex`, lines 241–246, `arXiv:2512.05158v1`): the printed
  inequality `‖F(W y_star; x, A) W‖_2 < 1 - λ_min(-D g_h(y_star))` reverses the sign on
  `λ_min(-D g_h(y_star))`. Since `J_y(y_star) = -I + F W - (-D g_h(y_star))`, the sharp sufficient
  condition valid at all stationary points is `‖F W‖_2 < 1 + λ_min(-D g_h(y_star))`
  (`isHurwitzStable_fhrnJacobian_of_small_gain`). For `‖y_star‖ ≥ 1` and `κ ≥ 0`,
  `λ_min(-D g_h(y_star)) ≥ 0` so the printed inequality implies the repaired one
  (`isHurwitzStable_fhrnJacobian_of_supercritical_printed_small_gain`), whereas for `‖y_star‖ < 1`
  it fails (`errata_eq12_subcritical_stationary_counterexample`,
  `errata_eq12_origin_autonomous_counterexample`).
* Section 3, paragraph 5 (`arXivpaper_Chae.tex`, lines 398–400, `arXiv:2512.05158v1`): increasing
  `β` lowers `‖W_r‖_crit` in the subcritical regime `0 ≤ ‖y‖ < 1`
  (`strictAntiOn_criticalReentryNorm_beta_of_lt_one`), whereas for `‖y‖ > 1` `‖W_r‖_crit` increases
  strictly with `β` (`strictMonoOn_criticalReentryNorm_beta_of_one_lt`) while `r_e` decreases.
-/

public section

noncomputable section

open Filter Polynomial Set Topology
open scoped InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2512_05158

/-! ### 1. Differential of the cubic radial homeostatic field and its eigenstructure -/

section HomeostaticDifferential

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Fréchet derivative operator `D g_h(y)` of `g_h(y) = -κ (‖y‖² - 1) y` on a real inner product
space `Y`, acting by `v ↦ (-κ (‖y‖² - 1)) • v - (2 κ ⟪y, v⟫) • y`. -/
def homeostaticFDeriv (κ : ℝ) (y : Y) : Y →L[ℝ] Y :=
  (-κ * (‖y‖ ^ 2 - 1)) • ContinuousLinearMap.id ℝ Y - (2 * κ) • (innerSL ℝ y).smulRight y

theorem homeostaticFDeriv_def (κ : ℝ) (y : Y) :
    homeostaticFDeriv κ y =
      (-κ * (‖y‖ ^ 2 - 1)) • ContinuousLinearMap.id ℝ Y -
        (2 * κ) • (innerSL ℝ y).smulRight y := by rfl

@[simp, grind =]
theorem homeostaticFDeriv_apply (κ : ℝ) (y v : Y) :
    homeostaticFDeriv κ y v = (-κ * (‖y‖ ^ 2 - 1)) • v - (2 * κ * ⟪y, v⟫_ℝ) • y := by
  rw [homeostaticFDeriv_def]; simp [mul_smul]

@[simp, grind =]
theorem homeostaticFDeriv_zero_right (κ : ℝ) :
    homeostaticFDeriv κ (0 : Y) = κ • ContinuousLinearMap.id ℝ Y := by
  ext v; simp [homeostaticFDeriv_apply]

@[simp, grind =]
theorem homeostaticFDeriv_zero_left (y : Y) :
    homeostaticFDeriv 0 y = (0 : Y →L[ℝ] Y) := by
  ext v; simp [homeostaticFDeriv_apply]

@[simp, grind =]
theorem homeostaticFDeriv_neg (κ : ℝ) (y : Y) :
    homeostaticFDeriv κ (-y) = homeostaticFDeriv κ y := by
  ext v; simp [homeostaticFDeriv_apply]

/-- Exact Fréchet derivative of `homeostaticField κ` at any state `y : Y`. -/
theorem hasFDerivAt_homeostaticField (κ : ℝ) (y : Y) :
    HasFDerivAt (homeostaticField κ) (homeostaticFDeriv κ y) y := by
  have hscalar : HasFDerivAt (fun u : Y ↦ -κ * (‖u‖ ^ 2 - 1)) ((-κ) • (2 • innerSL ℝ y)) y := by
    simpa using (((hasStrictFDerivAt_norm_sq y).hasFDerivAt.sub_const 1).const_mul (-κ))
  refine ((hscalar.smul (hasFDerivAt_id y)).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ homeostaticField_def κ u)).congr_fderiv ?_
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat,
    smul_eq_mul, id_eq, homeostaticFDeriv_apply]
  module

/-- Inner product expansion for `homeostaticFDeriv κ y` in the right slot. -/
theorem inner_homeostaticFDeriv_right (κ : ℝ) (y u v : Y) :
    ⟪u, homeostaticFDeriv κ y v⟫_ℝ =
      -κ * (‖y‖ ^ 2 - 1) * ⟪u, v⟫_ℝ - 2 * κ * ⟪y, v⟫_ℝ * ⟪u, y⟫_ℝ := by
  rw [homeostaticFDeriv_apply, inner_sub_right, inner_smul_right, inner_smul_right]

/-- Inner product expansion for `homeostaticFDeriv κ y` in the left slot. -/
theorem inner_homeostaticFDeriv_left (κ : ℝ) (y u v : Y) :
    ⟪homeostaticFDeriv κ y u, v⟫_ℝ =
      -κ * (‖y‖ ^ 2 - 1) * ⟪u, v⟫_ℝ - 2 * κ * ⟪y, u⟫_ℝ * ⟪y, v⟫_ℝ := by
  rw [homeostaticFDeriv_apply, inner_sub_left, inner_smul_left, inner_smul_left]
  simp only [conj_trivial]

/-- Symmetry (self-adjointness) of `homeostaticFDeriv κ y` with respect to the real inner product.
-/
theorem inner_homeostaticFDeriv_comm (κ : ℝ) (y u v : Y) :
    ⟪homeostaticFDeriv κ y u, v⟫_ℝ = ⟪u, homeostaticFDeriv κ y v⟫_ℝ := by
  rw [inner_homeostaticFDeriv_left, inner_homeostaticFDeriv_right, real_inner_comm u y]; ring

/-- Radial eigen-action of `homeostaticFDeriv κ y` along `y` with eigenvalue `-κ (3 ‖y‖² - 1)`. -/
theorem homeostaticFDeriv_apply_self (κ : ℝ) (y : Y) :
    homeostaticFDeriv κ y y = (-κ * (3 * ‖y‖ ^ 2 - 1)) • y := by
  rw [homeostaticFDeriv_apply, real_inner_self_eq_norm_sq, ← sub_smul]; congr 1; ring

/-- On the unit homeostatic shell `‖y‖ = 1`, radial perturbations experience damping rate `-2 κ`.
-/
theorem homeostaticFDeriv_apply_self_of_norm_eq_one (κ : ℝ) {y : Y} (hy : ‖y‖ = 1) :
    homeostaticFDeriv κ y y = (-2 * κ) • y := by
  rw [homeostaticFDeriv_apply_self, hy]; congr 1; ring

omit [InnerProductSpace ℝ Y] in
/-- Strict supercritical radial curvature bound: for `0 < κ` and `1 < ‖y‖`, the radial eigenvalue
`-κ * (3 * ‖y‖ ^ 2 - 1)` is strictly less than `-2 * κ` (and hence strictly negative). -/
theorem radialEigenvalue_homeostaticFDeriv_lt_neg_two_mul {κ : ℝ} {y : Y} (hκ : 0 < κ)
    (hy : 1 < ‖y‖) :
    -κ * (3 * ‖y‖ ^ 2 - 1) < -2 * κ := by
  have hsq : 1 < ‖y‖ ^ 2 := by simpa using pow_lt_pow_left₀ hy zero_le_one two_ne_zero
  nlinarith

/-- Tangential eigen-action of `homeostaticFDeriv κ y` on any vector `v` orthogonal to `y`. -/
theorem homeostaticFDeriv_apply_of_ortho (κ : ℝ) {y v : Y} (horth : ⟪y, v⟫_ℝ = 0) :
    homeostaticFDeriv κ y v = (-κ * (‖y‖ ^ 2 - 1)) • v := by
  simp [homeostaticFDeriv_apply, horth]

/-- On the unit shell `‖y‖ = 1`, every tangential direction `v` orthogonal to `y` lies in the
kernel of `homeostaticFDeriv κ y` (zero-eigenvalue contour along the ring manifold). -/
theorem homeostaticFDeriv_apply_of_norm_eq_one_of_ortho (κ : ℝ) {y v : Y} (hy : ‖y‖ = 1)
    (horth : ⟪y, v⟫_ℝ = 0) :
    homeostaticFDeriv κ y v = 0 := by
  simp [homeostaticFDeriv_apply_of_ortho κ horth, hy]

/-- Exact quadratic form of `-homeostaticFDeriv κ y`. -/
theorem inner_neg_homeostaticFDeriv_self (κ : ℝ) (y v : Y) :
    ⟪v, -homeostaticFDeriv κ y v⟫_ℝ =
      κ * (‖y‖ ^ 2 - 1) * ‖v‖ ^ 2 + 2 * κ * ⟪y, v⟫_ℝ ^ 2 := by
  rw [inner_neg_right, inner_homeostaticFDeriv_right, real_inner_self_eq_norm_sq,
    real_inner_comm v y]
  ring

/-- Lower quadratic-form bound for `-homeostaticFDeriv κ y` when `0 ≤ κ`. -/
theorem le_inner_neg_homeostaticFDeriv_self {κ : ℝ} (hκ : 0 ≤ κ) (y v : Y) :
    κ * (‖y‖ ^ 2 - 1) * ‖v‖ ^ 2 ≤ ⟪v, -homeostaticFDeriv κ y v⟫_ℝ := by
  rw [inner_neg_homeostaticFDeriv_self]
  linarith [mul_nonneg (mul_nonneg zero_le_two hκ) (sq_nonneg ⟪y, v⟫_ℝ)]

/-- Upper quadratic-form bound for `-homeostaticFDeriv κ y` when `0 ≤ κ`. -/
theorem inner_neg_homeostaticFDeriv_self_le {κ : ℝ} (hκ : 0 ≤ κ) (y v : Y) :
    ⟪v, -homeostaticFDeriv κ y v⟫_ℝ ≤ κ * (3 * ‖y‖ ^ 2 - 1) * ‖v‖ ^ 2 := by
  rw [inner_neg_homeostaticFDeriv_self]
  have hcs : ⟪y, v⟫_ℝ ^ 2 ≤ ‖y‖ ^ 2 * ‖v‖ ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg ⟪y, v⟫_ℝ) (abs_real_inner_le_norm y v) 2
    rwa [sq_abs, mul_pow] at h
  nlinarith [mul_le_mul_of_nonneg_left hcs (mul_nonneg zero_le_two hκ)]

/-- Two-sided quadratic-form sandwich for `-homeostaticFDeriv κ y` when `0 ≤ κ`. -/
theorem inner_neg_homeostaticFDeriv_self_sandwich {κ : ℝ} (hκ : 0 ≤ κ) (y v : Y) :
    κ * (‖y‖ ^ 2 - 1) * ‖v‖ ^ 2 ≤ ⟪v, -homeostaticFDeriv κ y v⟫_ℝ ∧
      ⟪v, -homeostaticFDeriv κ y v⟫_ℝ ≤ κ * (3 * ‖y‖ ^ 2 - 1) * ‖v‖ ^ 2 :=
  ⟨le_inner_neg_homeostaticFDeriv_self hκ y v, inner_neg_homeostaticFDeriv_self_le hκ y v⟩

end HomeostaticDifferential

/-! ### Matrix representation of `-D g_h(y)` and closed-form minimum eigenvalue -/

section HomeostaticMatrix

/-- Negated homeostatic Jacobian matrix `κ [(‖y‖² - 1) I + 2 y yᵀ]` on `EuclideanSpace ℝ (Fin d)`.
-/
def negHomeostaticJacobianMatrix {d : ℕ} (κ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  κ • ((‖y‖ ^ 2 - 1) • (1 : Matrix (Fin d) (Fin d) ℝ) + (2 : ℝ) • Matrix.vecMulVec y y)

/-- Homeostatic Jacobian matrix `-κ [(‖y‖² - 1) I + 2 y yᵀ]` on `EuclideanSpace ℝ (Fin d)`. -/
def homeostaticJacobianMatrix {d : ℕ} (κ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin d) (Fin d) ℝ :=
  -negHomeostaticJacobianMatrix κ y

theorem negHomeostaticJacobianMatrix_def {d : ℕ} (κ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    negHomeostaticJacobianMatrix κ y =
      κ • ((‖y‖ ^ 2 - 1) • (1 : Matrix (Fin d) (Fin d) ℝ) +
        (2 : ℝ) • Matrix.vecMulVec y y) := by rfl

theorem homeostaticJacobianMatrix_def {d : ℕ} (κ : ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    homeostaticJacobianMatrix κ y = -negHomeostaticJacobianMatrix κ y := by rfl

@[simp, grind =]
theorem negHomeostaticJacobianMatrix_apply {d : ℕ} (κ : ℝ) (y : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    negHomeostaticJacobianMatrix κ y i j =
      κ * ((‖y‖ ^ 2 - 1) * (1 : Matrix (Fin d) (Fin d) ℝ) i j + 2 * y i * y j) := by
  simp only [negHomeostaticJacobianMatrix_def, Matrix.smul_apply, Matrix.add_apply,
    Matrix.vecMulVec_apply, smul_eq_mul]; ring

@[simp, grind =]
theorem homeostaticJacobianMatrix_apply {d : ℕ} (κ : ℝ) (y : EuclideanSpace ℝ (Fin d))
    (i j : Fin d) :
    homeostaticJacobianMatrix κ y i j = -negHomeostaticJacobianMatrix κ y i j := by rfl

@[simp, grind =]
theorem negHomeostaticJacobianMatrix_zero_right {d : ℕ} (κ : ℝ) :
    negHomeostaticJacobianMatrix κ (0 : EuclideanSpace ℝ (Fin d)) =
      (-κ) • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j; simp [negHomeostaticJacobianMatrix_apply]

@[simp, grind =]
theorem homeostaticJacobianMatrix_zero_right {d : ℕ} (κ : ℝ) :
    homeostaticJacobianMatrix κ (0 : EuclideanSpace ℝ (Fin d)) =
      κ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
  ext i j; simp [homeostaticJacobianMatrix_apply]

/-- `negHomeostaticJacobianMatrix κ y` is a real symmetric (`IsHermitian`) matrix. -/
theorem isHermitian_negHomeostaticJacobianMatrix {d : ℕ} (κ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    (negHomeostaticJacobianMatrix κ y).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply, star_trivial, negHomeostaticJacobianMatrix_apply,
    Matrix.one_apply, eq_comm (a := j) (b := i)]
  ring

/-- `homeostaticJacobianMatrix κ y` is a real symmetric (`IsHermitian`) matrix. -/
theorem isHermitian_homeostaticJacobianMatrix {d : ℕ} (κ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    (homeostaticJacobianMatrix κ y).IsHermitian :=
  (isHermitian_negHomeostaticJacobianMatrix κ y).neg

/-- `Matrix.toEuclideanCLM` maps `negHomeostaticJacobianMatrix κ y` to `-homeostaticFDeriv κ y`. -/
@[simp, grind =]
theorem toEuclideanCLM_negHomeostaticJacobianMatrix {d : ℕ} (κ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (negHomeostaticJacobianMatrix κ y) =
      -homeostaticFDeriv κ y := by
  ext v i
  rw [Matrix.toEuclideanCLM_apply_apply]
  change _ = -(homeostaticFDeriv κ y v i)
  rw [homeostaticFDeriv_apply]
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, neg_sub, PiLp.inner_apply,
    RCLike.inner_apply, conj_trivial]
  have hsum :
      ∑ j : Fin d, negHomeostaticJacobianMatrix κ y i j * v j =
        κ * (‖y‖ ^ 2 - 1) * v i + 2 * κ * (∑ j : Fin d, v j * y j) * y i := by
    have h1 :
        ∑ j : Fin d, negHomeostaticJacobianMatrix κ y i j * v j =
          ∑ j : Fin d,
            (κ * (‖y‖ ^ 2 - 1) * ((1 : Matrix (Fin d) (Fin d) ℝ) i j * v j) +
              2 * κ * (v j * y j) * y i) :=
      Finset.sum_congr rfl fun j _ ↦ by rw [negHomeostaticJacobianMatrix_apply]; ring
    rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]
    simp [Matrix.one_apply]
  linarith

/-- `Matrix.toEuclideanCLM` maps `homeostaticJacobianMatrix κ y` to `homeostaticFDeriv κ y`. -/
@[simp, grind =]
theorem toEuclideanCLM_homeostaticJacobianMatrix {d : ℕ} (κ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (homeostaticJacobianMatrix κ y) = homeostaticFDeriv κ y := by
  rw [homeostaticJacobianMatrix_def, map_neg, toEuclideanCLM_negHomeostaticJacobianMatrix, neg_neg]

/-- Minimum eigenvalue `λ_min(-D g_h(y))` of `negHomeostaticJacobianMatrix κ y` on
`EuclideanSpace ℝ (Fin d)` for `[NeZero d]`. -/
def minEigenvalueNegHomeostatic {d : ℕ} [NeZero d] (κ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (isHermitian_negHomeostaticJacobianMatrix κ y).eigenvalues₀
    ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩

theorem minEigenvalueNegHomeostatic_def {d : ℕ} [NeZero d] (κ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    minEigenvalueNegHomeostatic κ y =
      (isHermitian_negHomeostaticJacobianMatrix κ y).eigenvalues₀
        ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ := by rfl

/-- Rayleigh lower bound `minEigenvalueNegHomeostatic κ y * ‖v‖ ^ 2 ≤ ⟪v, -homeostaticFDeriv κ y v⟫`
for every `v : EuclideanSpace ℝ (Fin d)`. -/
theorem minEigenvalueNegHomeostatic_mul_norm_sq_le {d : ℕ} [NeZero d] (κ : ℝ)
    (y v : EuclideanSpace ℝ (Fin d)) :
    minEigenvalueNegHomeostatic κ y * ‖v‖ ^ 2 ≤ ⟪v, -homeostaticFDeriv κ y v⟫_ℝ := by
  have hray := (isHermitian_negHomeostaticJacobianMatrix κ y
    ).eigenvalues₀_last_mul_norm_sq_le_inner_toEuclideanLin v
  rw [← Matrix.toEuclideanCLM_apply, toEuclideanCLM_negHomeostaticJacobianMatrix,
    ← minEigenvalueNegHomeostatic_def] at hray
  exact hray

private lemma exists_unit_inner_eq_minEigenvalueNegHomeostatic {d : ℕ} [NeZero d] (κ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧
      ⟪u, -homeostaticFDeriv κ y u⟫_ℝ = minEigenvalueNegHomeostatic κ y := by
  let hB := isHermitian_negHomeostaticJacobianMatrix κ y
  let idx : Fin (Fintype.card (Fin d)) :=
    ⟨Fintype.card (Fin d) - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let u : EuclideanSpace ℝ (Fin d) := hB.eigenvectorBasis (e idx)
  have hu_norm : ‖u‖ = 1 := hB.eigenvectorBasis.norm_eq_one (e idx)
  refine ⟨u, hu_norm, ?_⟩
  change ⟪u, (-homeostaticFDeriv κ y) u⟫_ℝ = minEigenvalueNegHomeostatic κ y
  rw [← toEuclideanCLM_negHomeostaticJacobianMatrix, Matrix.toEuclideanCLM_apply]
  have heig := Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hB (e idx)
  change (negHomeostaticJacobianMatrix κ y).toEuclideanLin u =
    hB.eigenvalues (e idx) • u at heig
  rw [heig, Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hB, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hu_norm, one_pow, mul_one, ← minEigenvalueNegHomeostatic_def]

/-- Universal lower bound `κ * (‖y‖ ^ 2 - 1) ≤ minEigenvalueNegHomeostatic κ y` for `0 ≤ κ`. -/
theorem le_minEigenvalueNegHomeostatic {d : ℕ} [NeZero d] {κ : ℝ} (hκ : 0 ≤ κ)
    (y : EuclideanSpace ℝ (Fin d)) :
    κ * (‖y‖ ^ 2 - 1) ≤ minEigenvalueNegHomeostatic κ y := by
  obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_inner_eq_minEigenvalueNegHomeostatic κ y
  have hlo := le_inner_neg_homeostaticFDeriv_self hκ y u
  rwa [hu_norm, one_pow, mul_one, hu_eq] at hlo

/-- At `y = 0`, `minEigenvalueNegHomeostatic κ 0 = -κ` for every `κ : ℝ`. -/
@[simp, grind =]
theorem minEigenvalueNegHomeostatic_zero_right {d : ℕ} [NeZero d] (κ : ℝ) :
    minEigenvalueNegHomeostatic κ (0 : EuclideanSpace ℝ (Fin d)) = -κ := by
  obtain ⟨u, hu_norm, hu_eq⟩ :=
    exists_unit_inner_eq_minEigenvalueNegHomeostatic κ (0 : EuclideanSpace ℝ (Fin d))
  rw [← hu_eq, homeostaticFDeriv_zero_right, smul_apply, ContinuousLinearMap.id_apply,
    inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq, hu_norm]
  ring

/-- In dimension `d ≥ 2` with `0 ≤ κ`, the minimum eigenvalue of `-D g_h(y)` equals
`κ * (‖y‖ ^ 2 - 1)`. -/
theorem minEigenvalueNegHomeostatic_eq_of_two_le {d : ℕ} [NeZero d] {κ : ℝ} (hκ : 0 ≤ κ)
    (hd : 2 ≤ d) (y : EuclideanSpace ℝ (Fin d)) :
    minEigenvalueNegHomeostatic κ y = κ * (‖y‖ ^ 2 - 1) := by
  refine le_antisymm ?_ (le_minEigenvalueNegHomeostatic hκ y)
  let i₀ : Fin d := ⟨0, by omega⟩
  let i₁ : Fin d := ⟨1, by omega⟩
  have hne : i₀ ≠ i₁ := by simp [i₀, i₁]
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₀ 1
  let e₁ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i₁ 1
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right, hne]
  have he₁₀ : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, he₀₁]
  by_cases hy01 : y i₀ = 0 ∧ y i₁ = 0
  · have hv_norm : ‖e₀‖ = 1 := by simp [e₀]
    have horth : ⟪y, e₀⟫_ℝ = 0 := by
      simp [e₀, EuclideanSpace.inner_single_right, hy01.1]
    have hray := minEigenvalueNegHomeostatic_mul_norm_sq_le κ y e₀
    rw [inner_neg_homeostaticFDeriv_self, horth, hv_norm] at hray
    linarith
  · let v : EuclideanSpace ℝ (Fin d) := y i₁ • e₀ - y i₀ • e₁
    have hv_ne : v ≠ 0 := fun hv0 ↦ hy01 <| by
      have h0 : ⟪v, e₀⟫_ℝ = 0 := by simp [hv0]
      have h1 : ⟪v, e₁⟫_ℝ = 0 := by simp [hv0]
      simp only [v, inner_sub_left, inner_smul_left, real_inner_self_eq_norm_sq, he₁₀, he₀₁,
        conj_trivial, show ‖e₀‖ = 1 by simp [e₀], show ‖e₁‖ = 1 by simp [e₁]] at h0 h1
      exact ⟨by linarith, by linarith⟩
    have hv_sq_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    have horth : ⟪y, v⟫_ℝ = 0 := by
      simp only [v, e₀, e₁, inner_sub_right, inner_smul_right, EuclideanSpace.inner_single_right,
        conj_trivial]
      ring
    have hray := minEigenvalueNegHomeostatic_mul_norm_sq_le κ y v
    rw [inner_neg_homeostaticFDeriv_self, horth, zero_pow two_ne_zero, mul_zero, add_zero] at hray
    exact le_of_mul_le_mul_right hray hv_sq_pos

/-- Combined closed form: whenever `2 ≤ d` or `y = 0`, and `0 ≤ κ`,
`minEigenvalueNegHomeostatic κ y = κ * (‖y‖ ^ 2 - 1)`. -/
theorem minEigenvalueNegHomeostatic_eq_of_two_le_or_eq_zero {d : ℕ} [NeZero d] {κ : ℝ}
    (hκ : 0 ≤ κ) (y : EuclideanSpace ℝ (Fin d)) (h : 2 ≤ d ∨ y = 0) :
    minEigenvalueNegHomeostatic κ y = κ * (‖y‖ ^ 2 - 1) := by
  rcases h with hd | rfl
  · exact minEigenvalueNegHomeostatic_eq_of_two_le hκ hd y
  · simp

/-- In dimension `d = 1`, the unique eigenvalue of `-D g_h(y)` equals `κ * (3 * ‖y‖ ^ 2 - 1)`. -/
theorem minEigenvalueNegHomeostatic_eq_of_eq_one {d : ℕ} [NeZero d] (hd : d = 1) (κ : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    minEigenvalueNegHomeostatic κ y = κ * (3 * ‖y‖ ^ 2 - 1) := by
  subst hd
  obtain ⟨u, hu_norm, hu_eq⟩ := exists_unit_inner_eq_minEigenvalueNegHomeostatic κ y
  have hu_sq : (u 0) ^ 2 = 1 := by
    have h := EuclideanSpace.norm_sq_eq u
    rw [hu_norm, one_pow, Fintype.sum_unique, Real.norm_eq_abs, sq_abs] at h
    exact h.symm
  have hy_sq : (y 0) ^ 2 = ‖y‖ ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq y
    rw [Fintype.sum_unique, Real.norm_eq_abs, sq_abs] at h
    exact h.symm
  have hinner_sq : ⟪y, u⟫_ℝ ^ 2 = ‖y‖ ^ 2 := by
    have h : ⟪y, u⟫_ℝ = u 0 * y 0 := by simp [PiLp.inner_apply]
    rw [h, mul_pow, hu_sq, one_mul, hy_sq]
  rw [← hu_eq, inner_neg_homeostaticFDeriv_self, hu_norm, one_pow, mul_one, hinner_sq]; ring

/-- In the supercritical region `1 ≤ ‖y‖` with `0 ≤ κ`, `0 ≤ minEigenvalueNegHomeostatic κ y`. -/
theorem minEigenvalueNegHomeostatic_nonneg_of_one_le_norm {d : ℕ} [NeZero d] {κ : ℝ} (hκ : 0 ≤ κ)
    {y : EuclideanSpace ℝ (Fin d)} (hy : 1 ≤ ‖y‖) :
    0 ≤ minEigenvalueNegHomeostatic κ y := by
  have hsq : 1 ≤ ‖y‖ ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hy 2
  exact (mul_nonneg hκ (sub_nonneg.mpr hsq)).trans (le_minEigenvalueNegHomeostatic hκ y)

end HomeostaticMatrix

/-! ### 2. Full FHRN state Jacobian and chain-rule Fréchet linearization -/

section FullJacobian

variable {Y Z : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Full continuous-time FHRN state Jacobian operator `J_y(y) = -I + F ∘L W + D g_h(y)` on `Y`. -/
def fhrnJacobian (κ : ℝ) (W : Y →L[ℝ] Z) (F : Z →L[ℝ] Y) (y : Y) : Y →L[ℝ] Y :=
  -ContinuousLinearMap.id ℝ Y + F.comp W + homeostaticFDeriv κ y

theorem fhrnJacobian_def (κ : ℝ) (W : Y →L[ℝ] Z) (F : Z →L[ℝ] Y) (y : Y) :
    fhrnJacobian κ W F y = -ContinuousLinearMap.id ℝ Y + F.comp W + homeostaticFDeriv κ y := by rfl

@[simp, grind =]
theorem fhrnJacobian_apply (κ : ℝ) (W : Y →L[ℝ] Z) (F : Z →L[ℝ] Y) (y v : Y) :
    fhrnJacobian κ W F y v = -v + F (W v) + homeostaticFDeriv κ y v := by rfl

@[simp, grind =]
theorem fhrnJacobian_zero_gain (κ : ℝ) (W : Y →L[ℝ] Z) (y : Y) :
    fhrnJacobian κ W 0 y = -ContinuousLinearMap.id ℝ Y + homeostaticFDeriv κ y := by
  simp [fhrnJacobian_def]

@[simp, grind =]
theorem fhrnJacobian_zero_homeostasis (W : Y →L[ℝ] Z) (F : Z →L[ℝ] Y) (y : Y) :
    fhrnJacobian 0 W F y = -ContinuousLinearMap.id ℝ Y + F.comp W := by
  simp [fhrnJacobian_def]

/-- Exact chain-rule Fréchet linearization of `fhrnField κ W f x A` at any state `y : Y`. -/
theorem hasFDerivAt_fhrnField {X M : Type*} (κ : ℝ) (W : Y →L[ℝ] Z)
    (f : Z → X → M → Y) (x : X) (A : M) {F : Z →L[ℝ] Y} {y : Y}
    (hf : HasFDerivAt (fun z ↦ f z x A) F (W y)) :
    HasFDerivAt (fhrnField κ W f x A) (fhrnJacobian κ W F y) y := by
  have hsum := ((hasFDerivAt_id y).neg.add (hf.comp y W.hasFDerivAt)).add
    (hasFDerivAt_homeostaticField κ y)
  exact hsum.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ fhrnField_def κ W f x A u)

/-- Fréchet derivative of `drivenReentryField γ κ W_star c` at any `y : Y`. -/
theorem hasFDerivAt_drivenReentryField (γ κ : ℝ) (W_star : Y →L[ℝ] Y) (c y : Y) :
    HasFDerivAt (drivenReentryField γ κ W_star c)
      (fhrnJacobian κ W_star (γ • ContinuousLinearMap.id ℝ Y) y) y := by
  have hlin : HasFDerivAt (fun z : Y ↦ γ • z + c) (γ • ContinuousLinearMap.id ℝ Y) (W_star y) := by
    simpa using ((hasFDerivAt_id (W_star y)).const_smul γ).add_const c
  exact (hasFDerivAt_fhrnField κ W_star (fun z d (_ : Unit) ↦ γ • z + d) c ()
    hlin).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ drivenReentryField_eq_fhrnField γ κ W_star c u)

/-- Fréchet derivative of `autonomousReentryField γ κ W_star` at any `y : Y`. -/
theorem hasFDerivAt_autonomousReentryField (γ κ : ℝ) (W_star : Y →L[ℝ] Y) (y : Y) :
    HasFDerivAt (autonomousReentryField γ κ W_star)
      (fhrnJacobian κ W_star (γ • ContinuousLinearMap.id ℝ Y) y) y := by
  have hlin : HasFDerivAt (fun z : Y ↦ γ • z) (γ • ContinuousLinearMap.id ℝ Y) (W_star y) :=
    (hasFDerivAt_id (W_star y)).const_smul γ
  exact (hasFDerivAt_fhrnField κ W_star (fun z (_ : Unit) (_ : Unit) ↦ γ • z) () ()
    hlin).congr_of_eventuallyEq
      (Eventually.of_forall fun u ↦ autonomousReentryField_eq_fhrnField γ κ W_star u)

/-- Matrix representation of the full FHRN state Jacobian `-I + F * W + D g_h(y)`. -/
def fhrnJacobianMatrix {d m : ℕ} (κ : ℝ) (W : Matrix (Fin m) (Fin d) ℝ)
    (F : Matrix (Fin d) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  -(1 : Matrix (Fin d) (Fin d) ℝ) + F * W + homeostaticJacobianMatrix κ y

theorem fhrnJacobianMatrix_def {d m : ℕ} (κ : ℝ) (W : Matrix (Fin m) (Fin d) ℝ)
    (F : Matrix (Fin d) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    fhrnJacobianMatrix κ W F y =
      -(1 : Matrix (Fin d) (Fin d) ℝ) + F * W + homeostaticJacobianMatrix κ y := by rfl

/-- `Matrix.toEuclideanCLM` maps `fhrnJacobianMatrix κ W F y` to `fhrnJacobian` on Euclidean space.
-/
theorem toEuclideanCLM_fhrnJacobianMatrix {d m : ℕ} (κ : ℝ) (W : Matrix (Fin m) (Fin d) ℝ)
    (F : Matrix (Fin d) (Fin m) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (fhrnJacobianMatrix κ W F y) =
      fhrnJacobian κ W.toEuclideanLin.toContinuousLinearMap
        F.toEuclideanLin.toContinuousLinearMap y := by
  have hFW : Matrix.toEuclideanCLM (𝕜 := ℝ) (F * W) =
      F.toEuclideanLin.toContinuousLinearMap.comp W.toEuclideanLin.toContinuousLinearMap := by
    ext v i; simp [Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
  rw [fhrnJacobianMatrix_def, fhrnJacobian_def, map_add, map_add, map_neg, map_one, hFW,
    toEuclideanCLM_homeostaticJacobianMatrix]
  rfl

/-- Square-matrix specialization of `toEuclideanCLM_fhrnJacobianMatrix`. -/
@[simp, grind =]
theorem toEuclideanCLM_fhrnJacobianMatrix_sq {d : ℕ} (κ : ℝ) (W F : Matrix (Fin d) (Fin d) ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (fhrnJacobianMatrix κ W F y) =
      fhrnJacobian κ (Matrix.toEuclideanCLM (𝕜 := ℝ) W) (Matrix.toEuclideanCLM (𝕜 := ℝ) F) y :=
  toEuclideanCLM_fhrnJacobianMatrix κ W F y

end FullJacobian

/-! ### 3. Spectral abscissa, Hurwitz equivalence, and Poincaré–Lyapunov attraction -/

section SpectralAbscissa

/-- Set of real parts of complex eigenvalues (roots of `J.charpoly` in `ℂ`) of a real matrix `J`.
-/
def eigenvalueReSet {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) : Set ℝ :=
  Complex.re '' {z : ℂ | Polynomial.aeval z J.charpoly = 0}

/-- Spectral abscissa `ρ(J) = sup {Re(z) | det(z I - J) = 0}` of a real square matrix `J`. -/
def spectralAbscissa {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sSup (eigenvalueReSet J)

theorem eigenvalueReSet_def {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) :
    eigenvalueReSet J = Complex.re '' {z : ℂ | Polynomial.aeval z J.charpoly = 0} := by rfl

@[simp, grind =]
theorem mem_eigenvalueReSet_iff {d : ℕ} {J : Matrix (Fin d) (Fin d) ℝ} {r : ℝ} :
    r ∈ eigenvalueReSet J ↔ ∃ z : ℂ, Polynomial.aeval z J.charpoly = 0 ∧ z.re = r := by rfl

theorem spectralAbscissa_def {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) :
    spectralAbscissa J = sSup (eigenvalueReSet J) := by rfl

/-- `eigenvalueReSet J` is finite for every `d : ℕ`. -/
theorem finite_eigenvalueReSet {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) :
    (eigenvalueReSet J).Finite := by
  have hroot : {z : ℂ | Polynomial.aeval z J.charpoly = 0} = J.charpoly.rootSet ℂ :=
    Set.ext fun _ ↦ (Polynomial.mem_rootSet_of_ne J.charpoly_monic.ne_zero).symm
  rw [eigenvalueReSet_def, hroot]
  exact (Polynomial.rootSet_finite J.charpoly ℂ).image Complex.re

/-- For `[NeZero d]`, `eigenvalueReSet J` is nonempty by the fundamental theorem of algebra. -/
theorem nonempty_eigenvalueReSet {d : ℕ} [NeZero d] (J : Matrix (Fin d) (Fin d) ℝ) :
    (eigenvalueReSet J).Nonempty := by
  have hdeg : J.charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree J.charpoly_monic.ne_zero, Matrix.charpoly_natDegree_eq_dim,
      Fintype.card_fin]
    exact Nat.cast_ne_zero.mpr (NeZero.ne d)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ J.charpoly hdeg
  exact ⟨z.re, z, hz, rfl⟩

/-- For `[NeZero d]`, `spectralAbscissa J` belongs to `eigenvalueReSet J`. -/
theorem spectralAbscissa_mem_eigenvalueReSet {d : ℕ} [NeZero d] (J : Matrix (Fin d) (Fin d) ℝ) :
    spectralAbscissa J ∈ eigenvalueReSet J :=
  (finite_eigenvalueReSet J).isCompact.sSup_mem (nonempty_eigenvalueReSet J)

/-- Every complex eigenvalue `z` of `J` satisfies `z.re ≤ spectralAbscissa J`. -/
theorem re_le_spectralAbscissa {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) {z : ℂ}
    (hz : Polynomial.aeval z J.charpoly = 0) :
    z.re ≤ spectralAbscissa J :=
  le_csSup (finite_eigenvalueReSet J).bddAbove ⟨z, hz, rfl⟩

/-- Non-strict upper bound characterization of `spectralAbscissa J` for `[NeZero d]`. -/
theorem spectralAbscissa_le_iff {d : ℕ} [NeZero d] (J : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    spectralAbscissa J ≤ c ↔ ∀ z : ℂ, Polynomial.aeval z J.charpoly = 0 → z.re ≤ c := by
  refine ⟨fun h z hz ↦ (re_le_spectralAbscissa J hz).trans h, fun h ↦ ?_⟩
  obtain ⟨z, hz, hre⟩ := spectralAbscissa_mem_eigenvalueReSet J
  exact hre ▸ h z hz

/-- Strict upper bound characterization of `spectralAbscissa J` for `[NeZero d]`. -/
theorem spectralAbscissa_lt_iff {d : ℕ} [NeZero d] (J : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    spectralAbscissa J < c ↔ ∀ z : ℂ, Polynomial.aeval z J.charpoly = 0 → z.re < c := by
  refine ⟨fun h z hz ↦ (re_le_spectralAbscissa J hz).trans_lt h, fun h ↦ ?_⟩
  obtain ⟨z, hz, hre⟩ := spectralAbscissa_mem_eigenvalueReSet J
  exact hre ▸ h z hz

/-- Exact Hurwitz equivalence: for `[NeZero d]`, `spectralAbscissa J < 0 ↔ J.IsHurwitzStable`. -/
theorem spectralAbscissa_lt_zero_iff_isHurwitzStable {d : ℕ} [NeZero d]
    (J : Matrix (Fin d) (Fin d) ℝ) :
    spectralAbscissa J < 0 ↔ J.IsHurwitzStable := by
  rw [spectralAbscissa_lt_iff, Matrix.isHurwitzStable_iff]

section OperatorSpectralAbscissa

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Set of real parts of complex roots of `(T : E →ₗ[ℝ] E).charpoly`. -/
def opEigenvalueReSet (T : E →L[ℝ] E) : Set ℝ :=
  Complex.re '' {z : ℂ | Polynomial.aeval z (T : E →ₗ[ℝ] E).charpoly = 0}

/-- Spectral abscissa `ρ(T) = sup {Re(z) | aeval z T.charpoly = 0}` of `T : E →L[ℝ] E`. -/
def opSpectralAbscissa (T : E →L[ℝ] E) : ℝ :=
  sSup (opEigenvalueReSet T)

theorem opEigenvalueReSet_def (T : E →L[ℝ] E) :
    opEigenvalueReSet T =
      Complex.re '' {z : ℂ | Polynomial.aeval z (T : E →ₗ[ℝ] E).charpoly = 0} := by rfl

@[simp, grind =]
theorem mem_opEigenvalueReSet_iff {T : E →L[ℝ] E} {r : ℝ} :
    r ∈ opEigenvalueReSet T ↔
      ∃ z : ℂ, Polynomial.aeval z (T : E →ₗ[ℝ] E).charpoly = 0 ∧ z.re = r := by rfl

theorem opSpectralAbscissa_def (T : E →L[ℝ] E) :
    opSpectralAbscissa T = sSup (opEigenvalueReSet T) := by rfl

/-- `opEigenvalueReSet T` is finite. -/
theorem finite_opEigenvalueReSet (T : E →L[ℝ] E) : (opEigenvalueReSet T).Finite := by
  have hroot : {z : ℂ | Polynomial.aeval z (T : E →ₗ[ℝ] E).charpoly = 0} =
      (T : E →ₗ[ℝ] E).charpoly.rootSet ℂ :=
    Set.ext fun _ ↦ (Polynomial.mem_rootSet_of_ne (T : E →ₗ[ℝ] E).charpoly_monic.ne_zero).symm
  rw [opEigenvalueReSet_def, hroot]
  exact (Polynomial.rootSet_finite (T : E →ₗ[ℝ] E).charpoly ℂ).image Complex.re

/-- On a nontrivial finite-dimensional space `E`, `opEigenvalueReSet T` is nonempty. -/
theorem nonempty_opEigenvalueReSet [Nontrivial E] (T : E →L[ℝ] E) :
    (opEigenvalueReSet T).Nonempty := by
  have hdeg : (T : E →ₗ[ℝ] E).charpoly.degree ≠ 0 := by
    rw [Polynomial.degree_eq_natDegree (T : E →ₗ[ℝ] E).charpoly_monic.ne_zero,
      LinearMap.charpoly_natDegree]
    exact Nat.cast_ne_zero.mpr (Module.finrank_pos (R := ℝ) (M := E)).ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_aeval_eq_zero ℂ (T : E →ₗ[ℝ] E).charpoly hdeg
  exact ⟨z.re, z, hz, rfl⟩

/-- On a nontrivial finite-dimensional space `E`, `opSpectralAbscissa T ∈ opEigenvalueReSet T`. -/
theorem opSpectralAbscissa_mem_opEigenvalueReSet [Nontrivial E] (T : E →L[ℝ] E) :
    opSpectralAbscissa T ∈ opEigenvalueReSet T :=
  (finite_opEigenvalueReSet T).isCompact.sSup_mem (nonempty_opEigenvalueReSet T)

/-- Every complex root `z` of `(T : E →ₗ[ℝ] E).charpoly` satisfies `z.re ≤ opSpectralAbscissa T`.
-/
theorem re_le_opSpectralAbscissa (T : E →L[ℝ] E) {z : ℂ}
    (hz : Polynomial.aeval z (T : E →ₗ[ℝ] E).charpoly = 0) :
    z.re ≤ opSpectralAbscissa T :=
  le_csSup (finite_opEigenvalueReSet T).bddAbove ⟨z, hz, rfl⟩

/-- Every real eigenvalue `c` of `T` (`T v = c • v`, `v ≠ 0`) satisfies `c ≤ opSpectralAbscissa T`.
-/
theorem le_opSpectralAbscissa_of_apply_eq_smul {T : E →L[ℝ] E} {v : E} {c : ℝ}
    (hv : v ≠ 0) (hTv : T v = c • v) :
    c ≤ opSpectralAbscissa T := by
  have heig : Module.End.HasEigenvalue (T : E →ₗ[ℝ] E) c :=
    Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr hTv, hv⟩
  have hroot : (T : E →ₗ[ℝ] E).charpoly.eval c = 0 :=
    (Module.End.hasEigenvalue_iff_isRoot_charpoly (T : E →ₗ[ℝ] E) c).mp heig
  have haeval : Polynomial.aeval (c : ℂ) (T : E →ₗ[ℝ] E).charpoly = 0 := by
    rw [show (c : ℂ) = algebraMap ℝ ℂ c from rfl, Polynomial.aeval_algebraMap_apply]
    simp [hroot]
  simpa using re_le_opSpectralAbscissa T haeval

/-- Non-strict upper bound characterization of `opSpectralAbscissa T` under `[Nontrivial E]`. -/
theorem opSpectralAbscissa_le_iff [Nontrivial E] (T : E →L[ℝ] E) (c : ℝ) :
    opSpectralAbscissa T ≤ c ↔
      ∀ z : ℂ, Polynomial.aeval z (T : E →ₗ[ℝ] E).charpoly = 0 → z.re ≤ c := by
  refine ⟨fun h z hz ↦ (re_le_opSpectralAbscissa T hz).trans h, fun h ↦ ?_⟩
  obtain ⟨z, hz, hre⟩ := opSpectralAbscissa_mem_opEigenvalueReSet T
  exact hre ▸ h z hz

/-- Strict upper bound characterization of `opSpectralAbscissa T` under `[Nontrivial E]`. -/
theorem opSpectralAbscissa_lt_iff [Nontrivial E] (T : E →L[ℝ] E) (c : ℝ) :
    opSpectralAbscissa T < c ↔
      ∀ z : ℂ, Polynomial.aeval z (T : E →ₗ[ℝ] E).charpoly = 0 → z.re < c := by
  refine ⟨fun h z hz ↦ (re_le_opSpectralAbscissa T hz).trans_lt h, fun h ↦ ?_⟩
  obtain ⟨z, hz, hre⟩ := opSpectralAbscissa_mem_opEigenvalueReSet T
  exact hre ▸ h z hz

/-- Exact Hurwitz equivalence for operators: under `[Nontrivial E]`,
`opSpectralAbscissa T < 0 ↔ T.IsHurwitzStable`. -/
theorem opSpectralAbscissa_lt_zero_iff_isHurwitzStable [Nontrivial E] (T : E →L[ℝ] E) :
    opSpectralAbscissa T < 0 ↔ T.IsHurwitzStable := by
  rw [opSpectralAbscissa_lt_iff, ContinuousLinearMap.isHurwitzStable_iff]

end OperatorSpectralAbscissa

/-- Compatibility between operator and matrix spectral abscissae on `EuclideanSpace ℝ (Fin d)`. -/
@[simp, grind =]
theorem opSpectralAbscissa_toEuclideanCLM {d : ℕ} (J : Matrix (Fin d) (Fin d) ℝ) :
    opSpectralAbscissa (Matrix.toEuclideanCLM (𝕜 := ℝ) J) = spectralAbscissa J := by
  simp [opSpectralAbscissa_def, opEigenvalueReSet_def, spectralAbscissa_def, eigenvalueReSet_def,
    Matrix.charpoly_toEuclideanCLM]

private lemma nontrivial_euclideanSpace_fin (d : ℕ) [NeZero d] :
    Nontrivial (EuclideanSpace ℝ (Fin d)) :=
  ⟨0, EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1, fun h ↦ by
    have h0 := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u ⟨0, NeZero.pos d⟩) h
    norm_num at h0⟩

/-- **Poincaré–Lyapunov local exponential attraction for FHRN stationary points**: if
`y_star : EuclideanSpace ℝ (Fin d)` (`[NeZero d]`) is an equilibrium of `fhrnField κ W f x A`,
`z ↦ f z x A` has Fréchet derivative `F` at `W y_star`, and
`opSpectralAbscissa (fhrnJacobian κ W F y_star) < 0`, then for every `r > 0` there exist
`δ ∈ (0, r)`, `K ≥ 1`, and `α > 0` such that forward trajectories starting within `δ` of `y_star`
remain in the open `r`-ball and converge exponentially to `y_star`. -/
theorem exists_ball_localExpDecay_fhrn_of_opSpectralAbscissa_neg {d : ℕ} [NeZero d]
    {Z X M : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {κ : ℝ} {W : EuclideanSpace ℝ (Fin d) →L[ℝ] Z} {f : Z → X → M → EuclideanSpace ℝ (Fin d)}
    {x : X} {A : M} {F : Z →L[ℝ] EuclideanSpace ℝ (Fin d)} {y_star : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hr : 0 < r) (heq : fhrnField κ W f x A y_star = 0)
    (hf : HasFDerivAt (fun z ↦ f z x A) F (W y_star))
    (habsc : opSpectralAbscissa (fhrnJacobian κ W F y_star) < 0) :
    ∃ δ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ (t₀ : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin d)),
        IsFHRNSolutionFrom κ W f (fun _ ↦ x) (fun _ ↦ A) t₀ y →
        ‖y t₀ - y_star‖ < δ →
        ∀ t ≥ t₀, ‖y t - y_star‖ < r ∧
          ‖y t - y_star‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖y t₀ - y_star‖ := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  have hHurw : (fhrnJacobian κ W F y_star).IsHurwitzStable :=
    (opSpectralAbscissa_lt_zero_iff_isHurwitzStable _).mp habsc
  obtain ⟨δ, hδ, K, hK, α, hα, hdecay⟩ :=
    ODE.exists_ball_localExpDecay_of_hasFDerivAt_isHurwitzStable hr heq
      (hasFDerivAt_fhrnField κ W f x A hf) hHurw
  refine ⟨δ, hδ, K, hK, α, hα, fun t₀ y hy hy0 t ht ↦ ?_⟩
  let y_shift : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ y (t₀ + s)
  have hmap : MapsTo (fun s : ℝ ↦ t₀ + s) (Ici 0) (Ici t₀) := fun s hs ↦ by
    have hs0 : 0 ≤ s := hs
    change t₀ ≤ t₀ + s; linarith
  have hcont : ContinuousOn y_shift (Ici 0) :=
    hy.continuousOn.comp (continuous_const.add continuous_id).continuousOn hmap
  have hderiv : ∀ s ∈ Ici (0 : ℝ),
      HasDerivWithinAt y_shift (fhrnField κ W f x A (y_shift s)) (Ici 0) s := fun s hs ↦ by
    have hinner : HasDerivWithinAt (fun u : ℝ ↦ t₀ + u) 1 (Ici 0) s := by
      simpa using ((hasDerivAt_id s).const_add t₀).hasDerivWithinAt
    simpa [y_shift, Function.comp_def] using
      (hy.hasDerivWithinAt (hmap hs)).scomp s hinner hmap
  have hy0_shift : ‖y_shift 0 - y_star‖ < δ := by simpa [y_shift] using hy0
  simpa [y_shift, add_sub_cancel_left] using hdecay y_shift hcont hderiv hy0_shift (t - t₀)
    (sub_nonneg.mpr ht)

end SpectralAbscissa

/-! ### 4. Small-gain local stability, supercritical validity, and subcritical counterexamples -/

section SmallGainAndErrata

private lemma aeval_charpoly_eq_zero_iff_exists_eigenvector {d : ℕ}
    (M : Matrix (Fin d) (Fin d) ℝ) (z : ℂ) :
    Polynomial.aeval z M.charpoly = 0 ↔
      ∃ v : Fin d → ℂ, v ≠ 0 ∧ (M.map (algebraMap ℝ ℂ)) *ᵥ v = z • v := by
  have hsc : ∀ v : Fin d → ℂ, (Matrix.scalar (Fin d) z) *ᵥ v = z • v := fun v ↦ by
    ext i; simp [Matrix.mulVec_diagonal]
  rw [← Polynomial.eval_map_algebraMap, ← Matrix.charpoly_map, Matrix.eval_charpoly,
    ← Matrix.exists_mulVec_eq_zero_iff]
  refine exists_congr fun v ↦ and_congr_right fun _ ↦ ?_
  rw [Matrix.sub_mulVec, hsc v, sub_eq_zero, eq_comm]

/-- Real-quadratic-form eigenvalue real-part bound on `EuclideanSpace ℝ (Fin d)`: if
`⟪v, T v⟫_ℝ ≤ c * ‖v‖ ^ 2` for all `v`, then every complex root `z` of `T.toLinearMap.charpoly`
satisfies `z.re ≤ c`. -/
theorem re_le_of_aeval_charpoly_of_inner_le {d : ℕ}
    {T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)} {c : ℝ}
    (hquad : ∀ v : EuclideanSpace ℝ (Fin d), ⟪v, T v⟫_ℝ ≤ c * ‖v‖ ^ 2) {z : ℂ}
    (hz : Polynomial.aeval z
      (T : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).charpoly = 0) :
    z.re ≤ c := by
  let M : Matrix (Fin d) (Fin d) ℝ := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm T
  have hMT : Matrix.toEuclideanCLM (𝕜 := ℝ) M = T :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply T
  have hzM : Polynomial.aeval z M.charpoly = 0 := by
    rwa [← Matrix.charpoly_toEuclideanCLM M, hMT]
  obtain ⟨v, hv, hmv⟩ := (aeval_charpoly_eq_zero_iff_exists_eigenvector M z).mp hzM
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ (v i).re)
  let w : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i ↦ (v i).im)
  have huw_pos : 0 < ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
    by_contra hle; push Not at hle
    have hu0 : u = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg ‖w‖]) (sq_nonneg ‖u‖)))
    have hw0 : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (le_antisymm (by linarith [sq_nonneg ‖u‖]) (sq_nonneg ‖w‖)))
    exact hv (funext fun i ↦ Complex.ext
      (congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) hu0)
      (congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) hw0))
  have hTu : T u = z.re • u - z.im • w := by
    rw [← hMT]; ext i
    simpa [u, w, Matrix.toEuclideanCLM_apply_apply, Matrix.mulVec, dotProduct] using
      congrArg Complex.re (congrFun hmv i)
  have hTw : T w = z.im • u + z.re • w := by
    rw [← hMT]; ext i
    simpa [u, w, Matrix.toEuclideanCLM_apply_apply, Matrix.mulVec, dotProduct, add_comm] using
      congrArg Complex.im (congrFun hmv i)
  have hsum_eq : ⟪u, T u⟫_ℝ + ⟪w, T w⟫_ℝ = z.re * (‖u‖ ^ 2 + ‖w‖ ^ 2) := by
    rw [hTu, hTw, inner_sub_right, inner_add_right, inner_smul_right, inner_smul_right,
      inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      real_inner_comm w u]; ring
  exact le_of_mul_le_mul_right (hsum_eq ▸ by linarith [hquad u, hquad w]) huw_pos

/-- Quadratic-form upper bound on `fhrnJacobian κ W F y_star` on `EuclideanSpace ℝ (Fin d)`. -/
theorem inner_fhrnJacobian_self_le {d : ℕ} [NeZero d] {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (κ : ℝ)
    (W : EuclideanSpace ℝ (Fin d) →L[ℝ] Z) (F : Z →L[ℝ] EuclideanSpace ℝ (Fin d))
    (y_star v : EuclideanSpace ℝ (Fin d)) :
    ⟪v, fhrnJacobian κ W F y_star v⟫_ℝ ≤
      (-1 + ‖F.comp W‖ - minEigenvalueNegHomeostatic κ y_star) * ‖v‖ ^ 2 := by
  have hdecomp : ⟪v, fhrnJacobian κ W F y_star v⟫_ℝ =
      -‖v‖ ^ 2 + ⟪v, (F.comp W) v⟫_ℝ - ⟪v, -homeostaticFDeriv κ y_star v⟫_ℝ := by
    rw [fhrnJacobian_apply, inner_add_right, inner_add_right, inner_neg_right,
      real_inner_self_eq_norm_sq, ContinuousLinearMap.comp_apply, inner_neg_right]; ring
  have hFW : ⟪v, (F.comp W) v⟫_ℝ ≤ ‖F.comp W‖ * ‖v‖ ^ 2 :=
    (real_inner_le_norm v _).trans
      ((mul_le_mul_of_nonneg_left ((F.comp W).le_opNorm v) (norm_nonneg v)).trans_eq (by ring))
  linarith [minEigenvalueNegHomeostatic_mul_norm_sq_le κ y_star v]

/-- **Sharp eigenvalue real-part bound for the FHRN Jacobian**: every complex root `z` of the
characteristic polynomial of `fhrnJacobian κ W F y_star` satisfies
`z.re ≤ -1 + ‖F.comp W‖ - minEigenvalueNegHomeostatic κ y_star`. -/
theorem re_le_of_aeval_charpoly_fhrnJacobian {d : ℕ} [NeZero d] {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (κ : ℝ)
    (W : EuclideanSpace ℝ (Fin d) →L[ℝ] Z) (F : Z →L[ℝ] EuclideanSpace ℝ (Fin d))
    (y_star : EuclideanSpace ℝ (Fin d)) {z : ℂ}
    (hz : Polynomial.aeval z
      (fhrnJacobian κ W F y_star :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).charpoly = 0) :
    z.re ≤ -1 + ‖F.comp W‖ - minEigenvalueNegHomeostatic κ y_star :=
  re_le_of_aeval_charpoly_of_inner_le (inner_fhrnJacobian_self_le κ W F y_star) hz

/-- Spectral-abscissa upper bound for `fhrnJacobian κ W F y_star`. -/
theorem opSpectralAbscissa_fhrnJacobian_le {d : ℕ} [NeZero d] {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] (κ : ℝ)
    (W : EuclideanSpace ℝ (Fin d) →L[ℝ] Z) (F : Z →L[ℝ] EuclideanSpace ℝ (Fin d))
    (y_star : EuclideanSpace ℝ (Fin d)) :
    opSpectralAbscissa (fhrnJacobian κ W F y_star) ≤
      -1 + ‖F.comp W‖ - minEigenvalueNegHomeostatic κ y_star := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  exact (opSpectralAbscissa_le_iff _ _).mpr fun z hz ↦
    re_le_of_aeval_charpoly_fhrnJacobian κ W F y_star hz

/-- **Sharp Repaired Small-Gain Hurwitz Theorem**: whenever
`‖F.comp W‖ < 1 + minEigenvalueNegHomeostatic κ y_star`, `fhrnJacobian κ W F y_star` has strictly
negative spectral abscissa and is Hurwitz stable. -/
theorem isHurwitzStable_fhrnJacobian_of_small_gain {d : ℕ} [NeZero d] {Z : Type*}
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {κ : ℝ}
    {W : EuclideanSpace ℝ (Fin d) →L[ℝ] Z} {F : Z →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {y_star : EuclideanSpace ℝ (Fin d)}
    (hgain : ‖F.comp W‖ < 1 + minEigenvalueNegHomeostatic κ y_star) :
    opSpectralAbscissa (fhrnJacobian κ W F y_star) < 0 ∧
      (fhrnJacobian κ W F y_star).IsHurwitzStable := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  have hlt : opSpectralAbscissa (fhrnJacobian κ W F y_star) < 0 :=
    (opSpectralAbscissa_fhrnJacobian_le κ W F y_star).trans_lt (by linarith)
  exact ⟨hlt, (opSpectralAbscissa_lt_zero_iff_isHurwitzStable _).mp hlt⟩

/-- **Small-Gain Poincaré–Lyapunov Local Exponential Attraction Corollary**: at any stationary
point `y_star` satisfying `‖F.comp W‖ < 1 + minEigenvalueNegHomeostatic κ y_star`, forward FHRN
trajectories starting sufficiently close to `y_star` remain in the `r`-ball and decay
exponentially to `y_star`. -/
theorem exists_ball_localExpDecay_fhrn_of_small_gain {d : ℕ} [NeZero d]
    {Z X M : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    {κ : ℝ} {W : EuclideanSpace ℝ (Fin d) →L[ℝ] Z} {f : Z → X → M → EuclideanSpace ℝ (Fin d)}
    {x : X} {A : M} {F : Z →L[ℝ] EuclideanSpace ℝ (Fin d)} {y_star : EuclideanSpace ℝ (Fin d)}
    {r : ℝ} (hr : 0 < r) (heq : fhrnField κ W f x A y_star = 0)
    (hf : HasFDerivAt (fun z ↦ f z x A) F (W y_star))
    (hgain : ‖F.comp W‖ < 1 + minEigenvalueNegHomeostatic κ y_star) :
    ∃ δ ∈ Ioo (0 : ℝ) r, ∃ K ≥ (1 : ℝ), ∃ α > (0 : ℝ),
      ∀ (t₀ : ℝ) (y : ℝ → EuclideanSpace ℝ (Fin d)),
        IsFHRNSolutionFrom κ W f (fun _ ↦ x) (fun _ ↦ A) t₀ y →
        ‖y t₀ - y_star‖ < δ →
        ∀ t ≥ t₀, ‖y t - y_star‖ < r ∧
          ‖y t - y_star‖ ≤ K * Real.exp (-α * (t - t₀)) * ‖y t₀ - y_star‖ :=
  exists_ball_localExpDecay_fhrn_of_opSpectralAbscissa_neg hr heq hf
    (isHurwitzStable_fhrnJacobian_of_small_gain hgain).1

/-- **Supercritical Small-Gain Corollary**: when `1 ≤ ‖y_star‖` and `0 ≤ κ`,
`0 ≤ minEigenvalueNegHomeostatic κ y_star`, so the stricter inequality
`‖F.comp W‖ < 1 - minEigenvalueNegHomeostatic κ y_star` implies Hurwitz stability. -/
theorem isHurwitzStable_fhrnJacobian_of_supercritical_printed_small_gain {d : ℕ} [NeZero d]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] {κ : ℝ} (hκ : 0 ≤ κ)
    {W : EuclideanSpace ℝ (Fin d) →L[ℝ] Z} {F : Z →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {y_star : EuclideanSpace ℝ (Fin d)} (hy : 1 ≤ ‖y_star‖)
    (hprint : ‖F.comp W‖ < 1 - minEigenvalueNegHomeostatic κ y_star) :
    opSpectralAbscissa (fhrnJacobian κ W F y_star) < 0 ∧
      (fhrnJacobian κ W F y_star).IsHurwitzStable := by
  have hnn := minEigenvalueNegHomeostatic_nonneg_of_one_le_norm hκ hy
  exact isHurwitzStable_fhrnJacobian_of_small_gain (by linarith)

/-- **Standing-assumption-compliant 2D stationary counterexample to unrepaired subcritical
small-gain**: on `EuclideanSpace ℝ (Fin 2)` with `κ = 4 > 0`, identity `W`, smooth `0`-Lipschitz
constant-input drive `f z x _ = x` at `x = -e₀`, and nonzero stationary point `y_star = (1/2) • e₀`,
`y_star` is an exact equilibrium satisfying `‖0.comp W‖ < 1 - minEigenvalueNegHomeostatic 4 y_star`
(`0 < 4`), yet `opSpectralAbscissa (fhrnJacobian 4 W 0 y_star) = 2 > 0` and the Jacobian is not
Hurwitz stable. -/
theorem errata_eq12_subcritical_stationary_counterexample :
    let W : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Unit → EuclideanSpace ℝ (Fin 2) :=
      fun _ x _ ↦ x
    let x : EuclideanSpace ℝ (Fin 2) := -EuclideanSpace.single 0 (1 : ℝ)
    let y_star : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    let F : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := 0
    (0 : ℝ) < 4 ∧
      y_star ≠ 0 ∧
      ‖y_star‖ = 1 / 2 ∧
      fhrnField 4 W f x () y_star = 0 ∧
      HasFDerivAt (fun z ↦ f z x ()) F (W y_star) ∧
      minEigenvalueNegHomeostatic 4 y_star = -3 ∧
      ‖F.comp W‖ < 1 - minEigenvalueNegHomeostatic 4 y_star ∧
      opSpectralAbscissa (fhrnJacobian 4 W F y_star) = 2 ∧
      0 < opSpectralAbscissa (fhrnJacobian 4 W F y_star) ∧
      ¬ (fhrnJacobian 4 W F y_star).IsHurwitzStable := by
  dsimp only
  set W : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
  set f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Unit → EuclideanSpace ℝ (Fin 2) :=
    fun _ x _ ↦ x
  set x : EuclideanSpace ℝ (Fin 2) := -EuclideanSpace.single 0 (1 : ℝ)
  set y_star : EuclideanSpace ℝ (Fin 2) := (1 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  set F : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) := 0
  set e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  set e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hy_norm : ‖y_star‖ = 1 / 2 := by
    rw [show y_star = (1 / 2 : ℝ) • e₀ from rfl, norm_smul, he₀_norm]; norm_num
  have hy_ne : y_star ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hy_norm; norm_num at hy_norm
  have hstat : fhrnField 4 W f x () y_star = 0 := by
    rw [fhrnField_def, homeostaticField_def, hy_norm]
    change -((1 / 2 : ℝ) • e₀) + -e₀ + (-4 * ((1 / 2 : ℝ) ^ 2 - 1)) • ((1 / 2 : ℝ) • e₀) = 0
    rw [smul_smul]; ext i
    simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]; ring
  have hfderiv : HasFDerivAt (fun z ↦ f z x ()) F (W y_star) := hasFDerivAt_const x (W y_star)
  have hmin : minEigenvalueNegHomeostatic 4 y_star = -3 := by
    rw [minEigenvalueNegHomeostatic_eq_of_two_le (by norm_num : (0 : ℝ) ≤ 4) (le_rfl : 2 ≤ 2)
      y_star, hy_norm]; norm_num
  have hprint : ‖F.comp W‖ < 1 - minEigenvalueNegHomeostatic 4 y_star := by
    rw [show F.comp W = 0 by simp [F], norm_zero, hmin]; norm_num
  have habsc_le : opSpectralAbscissa (fhrnJacobian 4 W F y_star) ≤ 2 := by
    have h := opSpectralAbscissa_fhrnJacobian_le 4 W F y_star
    rw [show F.comp W = 0 by simp [F], norm_zero, hmin] at h; linarith
  have he₁_ne : e₁ ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u 1) h0; simp [e₁] at h
  have horth : ⟪y_star, e₁⟫_ℝ = 0 := by
    simp [y_star, e₁, inner_smul_left, EuclideanSpace.inner_single_right]
  have hJe₁ : fhrnJacobian 4 W F y_star e₁ = (2 : ℝ) • e₁ := by
    rw [fhrnJacobian_apply, show F (W e₁) = 0 by simp [F], add_zero,
      homeostaticFDeriv_apply_of_ortho 4 horth, hy_norm]
    ext i; simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have habsc_eq : opSpectralAbscissa (fhrnJacobian 4 W F y_star) = 2 :=
    le_antisymm habsc_le (le_opSpectralAbscissa_of_apply_eq_smul he₁_ne hJe₁)
  have : Nontrivial (EuclideanSpace ℝ (Fin 2)) := nontrivial_euclideanSpace_fin 2
  have hnot_hurw : ¬ (fhrnJacobian 4 W F y_star).IsHurwitzStable := by
    rw [← opSpectralAbscissa_lt_zero_iff_isHurwitzStable, habsc_eq]; norm_num
  exact ⟨by norm_num, hy_ne, hy_norm, hstat, hfderiv, hmin, hprint, habsc_eq,
    by rw [habsc_eq]; norm_num, hnot_hurw⟩

/-- **Autonomous Mexican-hat origin counterexample**: on `EuclideanSpace ℝ (Fin d)` (`[NeZero d]`)
with `κ = 2 > 0`, `f = 0`, and `y_star = 0`, the origin is an equilibrium satisfying
`‖0.comp W‖ < 1 - minEigenvalueNegHomeostatic 2 0` (`0 < 3`), while `fhrnJacobian 2 W 0 0 = id` has
`opSpectralAbscissa = 1 > 0` and is unstable. -/
theorem errata_eq12_origin_autonomous_counterexample (d : ℕ) [NeZero d] :
    let W : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
    let f : EuclideanSpace ℝ (Fin d) → Unit → Unit → EuclideanSpace ℝ (Fin d) := fun _ _ _ ↦ 0
    let F : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := 0
    fhrnField 2 W f () () 0 = 0 ∧
      HasFDerivAt (fun z ↦ f z () ()) F (W 0) ∧
      minEigenvalueNegHomeostatic 2 (0 : EuclideanSpace ℝ (Fin d)) = -2 ∧
      ‖F.comp W‖ < 1 - minEigenvalueNegHomeostatic 2 (0 : EuclideanSpace ℝ (Fin d)) ∧
      opSpectralAbscissa (fhrnJacobian 2 W F 0) = 1 ∧
      ¬ (fhrnJacobian 2 W F 0).IsHurwitzStable := by
  dsimp only
  set W : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))
  set F : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) := 0
  have hmin : minEigenvalueNegHomeostatic 2 (0 : EuclideanSpace ℝ (Fin d)) = -2 := by simp
  have hJ : fhrnJacobian 2 W F 0 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    ext v; simp [F, two_smul]
  have habsc_le : opSpectralAbscissa (fhrnJacobian 2 W F 0) ≤ 1 := by
    have h := opSpectralAbscissa_fhrnJacobian_le 2 W F 0
    rw [show F.comp W = 0 by simp [F], norm_zero, hmin] at h; linarith
  let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, NeZero.pos d⟩ 1
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun u : EuclideanSpace ℝ (Fin d) ↦ u ⟨0, NeZero.pos d⟩) h0
    simp [e₀] at h
  have habsc_eq : opSpectralAbscissa (fhrnJacobian 2 W F 0) = 1 :=
    le_antisymm habsc_le (le_opSpectralAbscissa_of_apply_eq_smul he₀_ne (by simp [hJ]))
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  refine ⟨by simp, hasFDerivAt_const 0 (W 0), hmin, ?_, habsc_eq, ?_⟩
  · rw [show F.comp W = 0 by simp [F], norm_zero, hmin]; norm_num
  · rw [← opSpectralAbscissa_lt_zero_iff_isHurwitzStable, habsc_eq]; norm_num

end SmallGainAndErrata

/-! ### 5. Global forward trajectory boundedness under Lipschitz preactivation -/

section LipschitzBoundedness

private lemma le_max_of_hasDerivWithinAt_nonpos_above_threshold {V V' : ℝ → ℝ} {t₀ R : ℝ}
    (hV : ContinuousOn V (Ici t₀))
    (hVd : ∀ s ∈ Ici t₀, HasDerivWithinAt V (V' s) (Ici s) s)
    (hdec : ∀ s ∈ Ici t₀, R ≤ V s → V' s ≤ 0) {t : ℝ} (ht : t₀ ≤ t) :
    V t ≤ max (V t₀) R := by
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  by_contra hnot
  have hge : max (V t₀) R + ε ≤ V t := not_lt.mp hnot
  let M₀ : ℝ := max (V t₀) R + ε / 2
  let S : Set ℝ := {s ∈ Icc t₀ t | V s ≤ M₀}
  have hS_closed : IsClosed S :=
    (hV.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hS_ne : S.Nonempty :=
    ⟨t₀, ⟨le_rfl, ht⟩, by dsimp [M₀]; linarith [le_max_left (V t₀) R]⟩
  have hS_bdd : BddAbove S := ⟨t, fun _ hs ↦ hs.1.2⟩
  let tstar := sSup S
  have hmem : tstar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have hVtstar : V tstar ≤ max (V t₀) R + ε / 2 := hmem.2
  have hlt : tstar < t := lt_of_le_of_ne hmem.1.2 fun heq ↦ by linarith [heq ▸ hVtstar]
  have hgt_on : ∀ s ∈ Ioc tstar t, M₀ ≤ V s := fun s hs ↦ by
    by_contra hle
    exact hs.1.not_ge (le_csSup hS_bdd ⟨⟨hmem.1.1.trans hs.1.le, hs.2⟩, (not_le.mp hle).le⟩)
  have hge_tstar : M₀ ≤ V tstar := by
    have hcont : ContinuousWithinAt V (Ioc tstar t) tstar :=
      (hV tstar hmem.1.1).mono fun s hs ↦ hmem.1.1.trans hs.1.le
    have : (𝓝[Ioc tstar t] tstar).NeBot := by rw [nhdsWithin_Ioc_eq_nhdsGT hlt]; infer_instance
    exact ge_of_tendsto hcont (eventually_nhdsWithin_of_forall fun s hs ↦ hgt_on s hs)
  have hR_le : ∀ s ∈ Ico tstar t, R ≤ V s := fun s hs ↦ by
    have hRM₀ : R ≤ M₀ := by dsimp [M₀]; linarith [le_max_right (V t₀) R]
    rcases hs.1.eq_or_lt with rfl | hgt
    · exact hRM₀.trans hge_tstar
    · exact hRM₀.trans (hgt_on s ⟨hgt, hs.2.le⟩)
  have hcomp := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc (lam := 0)
    (hV.mono fun _ hs ↦ hmem.1.1.trans hs.1)
    (fun s hs ↦ hVd s (hmem.1.1.trans hs.1))
    (fun s hs ↦ by simpa using hdec s (hmem.1.1.trans hs.1) (hR_le s hs))
    ⟨hlt.le, le_rfl⟩
  simp only [zero_mul, neg_zero, Real.exp_zero, mul_one] at hcomp
  linarith [hVtstar]

private lemma sqrt_max_sq_left {a : ℝ} (ha : 0 ≤ a) (R : ℝ) :
    Real.sqrt (max (a ^ 2) R) = max a (Real.sqrt R) := by
  rcases le_total (a ^ 2) R with h | h
  · have ha_le : a ≤ Real.sqrt R := (Real.sqrt_sq ha).symm.trans_le (Real.sqrt_le_sqrt h)
    rw [max_eq_right h, max_eq_right ha_le]
  · have hsqrt_le : Real.sqrt R ≤ a := (Real.sqrt_le_sqrt h).trans_eq (Real.sqrt_sq ha)
    rw [max_eq_left h, max_eq_left hsqrt_le, Real.sqrt_sq ha]

variable {Y Z X M : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

private lemma inner_fhrnField_le_of_lipschitz {κ L_f M_d : ℝ} (W : Y →L[ℝ] Z)
    {f : Z → X → M → Y} {x : X} {A : M} (hLf : 0 ≤ L_f)
    (hf_lip : ∀ z : Z, ‖f z x A - f 0 x A‖ ≤ L_f * ‖z‖)
    (hdrive : ‖f 0 x A‖ ≤ M_d) (y : Y) :
    ⟪y, fhrnField κ W f x A y⟫_ℝ ≤
      -(1 - L_f * ‖W‖) * ‖y‖ ^ 2 + M_d * ‖y‖ - κ * (‖y‖ ^ 2 - 1) * ‖y‖ ^ 2 := by
  have hf_norm : ‖f (W y) x A‖ ≤ L_f * ‖W‖ * ‖y‖ + M_d := by
    have h1 : ‖f (W y) x A‖ ≤ ‖f (W y) x A - f 0 x A‖ + ‖f 0 x A‖ := by
      simpa [sub_add_cancel] using norm_add_le (f (W y) x A - f 0 x A) (f 0 x A)
    have h2 : L_f * ‖W y‖ ≤ L_f * ‖W‖ * ‖y‖ := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (W.le_opNorm y) hLf
    linarith [hf_lip (W y)]
  have hcs : ⟪y, f (W y) x A⟫_ℝ ≤ (L_f * ‖W‖) * ‖y‖ ^ 2 + M_d * ‖y‖ :=
    (real_inner_le_norm y _).trans
      ((mul_le_mul_of_nonneg_left hf_norm (norm_nonneg y)).trans_eq (by ring))
  rw [fhrnField_def, inner_add_right, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq,
    inner_self_homeostaticField]
  linarith

/-- **Global homeostatic trajectory boundedness under Lipschitz preactivation**: on any real inner
product space `Y`, if `0 < κ`, `f` is `L_f`-Lipschitz in its preactivation (`0 ≤ L_f`), and
`‖f 0 (x t) (A t)‖ ≤ M_d` on `[t₀, ∞)`, then every forward trajectory
`IsFHRNSolutionFrom κ W f x A t₀ y` satisfies
`‖y t‖ ≤ max ‖y t₀‖ (Real.sqrt (1 + (L_f * ‖W‖ + M_d) / κ))` for all `t ≥ t₀`. -/
theorem norm_le_of_isFHRNSolutionFrom_lipschitz {κ L_f M_d t₀ : ℝ} {W : Y →L[ℝ] Z}
    {f : Z → X → M → Y} {x : ℝ → X} {A : ℝ → M} {y : ℝ → Y}
    (hκ : 0 < κ) (hLf : 0 ≤ L_f)
    (hf_lip : ∀ z x₀ A₀, ‖f z x₀ A₀ - f 0 x₀ A₀‖ ≤ L_f * ‖z‖)
    (hdrive : ∀ t ∈ Ici t₀, ‖f 0 (x t) (A t)‖ ≤ M_d)
    (hy : IsFHRNSolutionFrom κ W f x A t₀ y) {t : ℝ} (ht : t₀ ≤ t) :
    ‖y t‖ ≤ max ‖y t₀‖ (Real.sqrt (1 + (L_f * ‖W‖ + M_d) / κ)) := by
  have hMd : 0 ≤ M_d := (norm_nonneg _).trans (hdrive t₀ le_rfl)
  let R : ℝ := 1 + (L_f * ‖W‖ + M_d) / κ
  have hR_ge_one : 1 ≤ R := le_add_of_nonneg_right (div_nonneg (by positivity) hκ.le)
  let V : ℝ → ℝ := fun s ↦ ‖y s‖ ^ 2
  let V' : ℝ → ℝ := fun s ↦ 2 * ⟪y s, fhrnField κ W f (x s) (A s) (y s)⟫_ℝ
  have hV_cont : ContinuousOn V (Ici t₀) := hy.continuousOn.norm.pow 2
  have hV_deriv : ∀ s ∈ Ici t₀, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
    ODE.hasDerivWithinAt_norm_sq ((hy.hasDerivWithinAt hs).mono (Ici_subset_Ici.mpr hs))
  have hV_dec : ∀ s ∈ Ici t₀, R ≤ V s → V' s ≤ 0 := fun s hs hRs ↦ by
    have h1_sq : 1 ≤ ‖y s‖ ^ 2 := hR_ge_one.trans hRs
    have hM_sq : M_d * ‖y s‖ ≤ M_d * ‖y s‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith [norm_nonneg (y s)]) hMd
    have hκ_ge : L_f * ‖W‖ + M_d ≤ κ * (‖y s‖ ^ 2 - 1) := by
      have hdiv : (L_f * ‖W‖ + M_d) / κ ≤ ‖y s‖ ^ 2 - 1 := by dsimp [R] at hRs; linarith
      linarith [(div_le_iff₀ hκ).mp hdiv]
    have hin := inner_fhrnField_le_of_lipschitz (κ := κ) W hLf
      (fun z ↦ hf_lip z (x s) (A s)) (hdrive s hs) (y s)
    have hcoeff : (L_f * ‖W‖ + M_d - κ * (‖y s‖ ^ 2 - 1)) * ‖y s‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    dsimp [V']
    nlinarith [sq_nonneg ‖y s‖]
  have hsqrt := Real.sqrt_le_sqrt
    (le_max_of_hasDerivWithinAt_nonpos_above_threshold hV_cont hV_deriv hV_dec ht)
  rwa [Real.sqrt_sq (norm_nonneg _), sqrt_max_sq_left (norm_nonneg _) R] at hsqrt

/-- **Small-gain uniform-in-`κ` input-to-state boundedness**: on any real inner product space `Y`,
if `0 ≤ κ`, `f` is `L_f`-Lipschitz in its preactivation (`0 ≤ L_f`) with `L_f * ‖W‖ < 1`, and
`‖f 0 (x t) (A t)‖ ≤ M_d` on `[t₀, ∞)`, then every forward trajectory
`IsFHRNSolutionFrom κ W f x A t₀ y` satisfies
`‖y t‖ ≤ max ‖y t₀‖ (max 1 (M_d / (1 - L_f * ‖W‖)))` for all `t ≥ t₀`. -/
theorem norm_le_of_isFHRNSolutionFrom_lipschitz_small_gain {κ L_f M_d t₀ : ℝ} {W : Y →L[ℝ] Z}
    {f : Z → X → M → Y} {x : ℝ → X} {A : ℝ → M} {y : ℝ → Y}
    (hκ : 0 ≤ κ) (hLf : 0 ≤ L_f) (hsg : L_f * ‖W‖ < 1)
    (hf_lip : ∀ z x₀ A₀, ‖f z x₀ A₀ - f 0 x₀ A₀‖ ≤ L_f * ‖z‖)
    (hdrive : ∀ t ∈ Ici t₀, ‖f 0 (x t) (A t)‖ ≤ M_d)
    (hy : IsFHRNSolutionFrom κ W f x A t₀ y) {t : ℝ} (ht : t₀ ≤ t) :
    ‖y t‖ ≤ max ‖y t₀‖ (max 1 (M_d / (1 - L_f * ‖W‖))) := by
  have hgap : 0 < 1 - L_f * ‖W‖ := sub_pos.mpr hsg
  let R₀ : ℝ := max 1 (M_d / (1 - L_f * ‖W‖))
  have hR₀_pos : 0 < R₀ := zero_lt_one.trans_le (le_max_left _ _)
  let V : ℝ → ℝ := fun s ↦ ‖y s‖ ^ 2
  let V' : ℝ → ℝ := fun s ↦ 2 * ⟪y s, fhrnField κ W f (x s) (A s) (y s)⟫_ℝ
  have hV_cont : ContinuousOn V (Ici t₀) := hy.continuousOn.norm.pow 2
  have hV_deriv : ∀ s ∈ Ici t₀, HasDerivWithinAt V (V' s) (Ici s) s := fun s hs ↦
    ODE.hasDerivWithinAt_norm_sq ((hy.hasDerivWithinAt hs).mono (Ici_subset_Ici.mpr hs))
  have hV_dec : ∀ s ∈ Ici t₀, R₀ ^ 2 ≤ V s → V' s ≤ 0 := fun s hs hRs ↦ by
    have hnorm_ge : R₀ ≤ ‖y s‖ := by
      have h := Real.sqrt_le_sqrt hRs
      rwa [Real.sqrt_sq hR₀_pos.le, Real.sqrt_sq (norm_nonneg _)] at h
    have hsq_ge : 1 ≤ ‖y s‖ ^ 2 := by
      simpa using pow_le_pow_left₀ zero_le_one ((le_max_left _ _).trans hnorm_ge) 2
    have hhomeo_nonneg : 0 ≤ κ * (‖y s‖ ^ 2 - 1) * ‖y s‖ ^ 2 :=
      mul_nonneg (mul_nonneg hκ (sub_nonneg.mpr hsq_ge)) (sq_nonneg _)
    have hM_le : M_d ≤ (1 - L_f * ‖W‖) * ‖y s‖ := by
      linarith [(div_le_iff₀ hgap).mp ((le_max_right _ _).trans hnorm_ge)]
    have hleak_nonpos : -(1 - L_f * ‖W‖) * ‖y s‖ ^ 2 + M_d * ‖y s‖ ≤ 0 := by
      nlinarith [mul_le_mul_of_nonneg_right hM_le (norm_nonneg (y s))]
    have hin := inner_fhrnField_le_of_lipschitz (κ := κ) W hLf
      (fun z ↦ hf_lip z (x s) (A s)) (hdrive s hs) (y s)
    dsimp [V']; linarith
  have hsqrt := Real.sqrt_le_sqrt
    (le_max_of_hasDerivWithinAt_nonpos_above_threshold hV_cont hV_deriv hV_dec ht)
  rwa [Real.sqrt_sq (norm_nonneg _), sqrt_max_sq_left (norm_nonneg _) (R₀ ^ 2),
    Real.sqrt_sq hR₀_pos.le] at hsqrt

end LipschitzBoundedness

/-! ### 6. Critical stability surface and effective reentry gain -/

section CriticalSurfaceAndEffectiveGain

/-- Critical reentry operator-norm surface `‖W_r‖_crit = 1 / (γ * homeostaticGain β r)`. -/
def criticalReentryNorm (γ β r : ℝ) : ℝ := 1 / (γ * homeostaticGain β r)

theorem criticalReentryNorm_def (γ β r : ℝ) :
    criticalReentryNorm γ β r = 1 / (γ * homeostaticGain β r) := by rfl

@[simp, grind =]
theorem criticalReentryNorm_one_radius (γ β : ℝ) : criticalReentryNorm γ β 1 = 1 / γ := by
  simp [criticalReentryNorm_def]

@[simp, grind =]
theorem criticalReentryNorm_zero_beta (γ r : ℝ) : criticalReentryNorm γ 0 r = 1 / γ := by
  simp [criticalReentryNorm_def]

/-- Rational closed form `criticalReentryNorm γ β r = (1 + β * (r ^ 2 - 1)) / γ` when
`1 + β * (r ^ 2 - 1) ≠ 0`. -/
theorem criticalReentryNorm_eq_div {γ β r : ℝ} (hden : 1 + β * (r ^ 2 - 1) ≠ 0) :
    criticalReentryNorm γ β r = (1 + β * (r ^ 2 - 1)) / γ := by
  rw [criticalReentryNorm_def, homeostaticGain_def]
  by_cases hγ : γ = 0
  · simp [hγ]
  · field_simp [hden, hγ]

/-- Positivity of `criticalReentryNorm γ β r` when `0 < γ` and `0 < homeostaticGain β r`. -/
theorem criticalReentryNorm_pos {γ β r : ℝ} (hγ : 0 < γ) (hg : 0 < homeostaticGain β r) :
    0 < criticalReentryNorm γ β r :=
  one_div_pos.mpr (mul_pos hγ hg)

/-- `criticalReentryNorm · β r` is strictly decreasing on `(0, ∞)` when `0 < homeostaticGain β r`.
-/
theorem strictAntiOn_criticalReentryNorm_gamma {β r : ℝ} (hg : 0 < homeostaticGain β r) :
    StrictAntiOn (fun γ ↦ criticalReentryNorm γ β r) (Ioi 0) := by
  intro γ₁ hγ₁ γ₂ _ hlt; dsimp only
  rw [criticalReentryNorm_def, criticalReentryNorm_def]
  exact one_div_lt_one_div_of_lt (mul_pos hγ₁ hg) (mul_lt_mul_of_pos_right hlt hg)

/-- On the supercritical shell `1 < r` with `0 < γ`, `criticalReentryNorm γ · r` is strictly
increasing in `β` on `{β : ℝ | 0 < 1 + β * (r ^ 2 - 1)}`. -/
theorem strictMonoOn_criticalReentryNorm_beta_of_one_lt {γ r : ℝ} (hγ : 0 < γ) (hr : 1 < r) :
    StrictMonoOn (fun β ↦ criticalReentryNorm γ β r) {β : ℝ | 0 < 1 + β * (r ^ 2 - 1)} := by
  intro β₁ hβ₁ β₂ hβ₂ hlt; dsimp only
  rw [criticalReentryNorm_eq_div (ne_of_gt hβ₁), criticalReentryNorm_eq_div (ne_of_gt hβ₂)]
  have hsq : 0 < r ^ 2 - 1 :=
    sub_pos.mpr (by simpa using pow_lt_pow_left₀ hr zero_le_one two_ne_zero)
  exact div_lt_div_of_pos_right (by linarith [mul_lt_mul_of_pos_right hlt hsq]) hγ

/-- Supercritical `[0, ∞)` specialization of `strictMonoOn_criticalReentryNorm_beta_of_one_lt`. -/
theorem strictMonoOn_criticalReentryNorm_beta_Ici_of_one_lt {γ r : ℝ} (hγ : 0 < γ) (hr : 1 < r) :
    StrictMonoOn (fun β ↦ criticalReentryNorm γ β r) (Ici 0) := by
  refine (strictMonoOn_criticalReentryNorm_beta_of_one_lt hγ hr).mono fun β (hβ : 0 ≤ β) ↦ ?_
  have hsq : 1 ≤ r ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hr.le 2
  change 0 < 1 + β * (r ^ 2 - 1)
  linarith [mul_nonneg hβ (sub_nonneg.mpr hsq)]

/-- On the subcritical shell `0 ≤ r < 1` with `0 < γ`, `criticalReentryNorm γ · r` is strictly
decreasing in `β` on `{β : ℝ | 0 < 1 + β * (r ^ 2 - 1)}`. -/
theorem strictAntiOn_criticalReentryNorm_beta_of_lt_one {γ r : ℝ} (hγ : 0 < γ) (hr₀ : 0 ≤ r)
    (hr₁ : r < 1) :
    StrictAntiOn (fun β ↦ criticalReentryNorm γ β r) {β : ℝ | 0 < 1 + β * (r ^ 2 - 1)} := by
  intro β₁ hβ₁ β₂ hβ₂ hlt; dsimp only
  rw [criticalReentryNorm_eq_div (ne_of_gt hβ₁), criticalReentryNorm_eq_div (ne_of_gt hβ₂)]
  have hsq : r ^ 2 - 1 < 0 := sub_neg.mpr (by simpa using pow_lt_pow_left₀ hr₁ hr₀ two_ne_zero)
  exact div_lt_div_of_pos_right (by linarith [mul_lt_mul_of_neg_right hlt hsq]) hγ

section OperatorEffectiveGain

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Dimensionless effective reentry gain `r_e = γ * homeostaticGain β r * ‖W_r‖`. -/
def effectiveReentryGain (γ β r : ℝ) (W_r : Y →L[ℝ] Y) : ℝ := γ * homeostaticGain β r * ‖W_r‖

/-- Effective frozen-radius reentry Jacobian `J = -I + (γ * homeostaticGain β r) • W_r`. -/
def effectiveGainJacobian (γ β r : ℝ) (W_r : Y →L[ℝ] Y) : Y →L[ℝ] Y :=
  -ContinuousLinearMap.id ℝ Y + (γ * homeostaticGain β r) • W_r

theorem effectiveReentryGain_def (γ β r : ℝ) (W_r : Y →L[ℝ] Y) :
    effectiveReentryGain γ β r W_r = γ * homeostaticGain β r * ‖W_r‖ := by rfl

theorem effectiveGainJacobian_def (γ β r : ℝ) (W_r : Y →L[ℝ] Y) :
    effectiveGainJacobian γ β r W_r =
      -ContinuousLinearMap.id ℝ Y + (γ * homeostaticGain β r) • W_r := by rfl

@[simp, grind =]
theorem effectiveGainJacobian_apply (γ β r : ℝ) (W_r : Y →L[ℝ] Y) (v : Y) :
    effectiveGainJacobian γ β r W_r v = -v + (γ * homeostaticGain β r) • W_r v := by rfl

@[simp, grind =]
theorem effectiveReentryGain_zero_op (γ β r : ℝ) :
    effectiveReentryGain γ β r (0 : Y →L[ℝ] Y) = 0 := by simp [effectiveReentryGain_def]

@[simp, grind =]
theorem effectiveReentryGain_zero_gamma (β r : ℝ) (W_r : Y →L[ℝ] Y) :
    effectiveReentryGain 0 β r W_r = 0 := by simp [effectiveReentryGain_def]

@[simp, grind =]
theorem effectiveGainJacobian_zero_op (γ β r : ℝ) :
    effectiveGainJacobian γ β r (0 : Y →L[ℝ] Y) = -ContinuousLinearMap.id ℝ Y := by
  simp [effectiveGainJacobian_def]

@[simp, grind =]
theorem effectiveGainJacobian_zero_gamma (β r : ℝ) (W_r : Y →L[ℝ] Y) :
    effectiveGainJacobian 0 β r W_r = -ContinuousLinearMap.id ℝ Y := by
  simp [effectiveGainJacobian_def]

/-- Exact ratio identity `effectiveReentryGain γ β r W_r = ‖W_r‖ / criticalReentryNorm γ β r`. -/
theorem effectiveReentryGain_eq_div_criticalReentryNorm {γ β r : ℝ} (hγ : γ ≠ 0)
    (hg : homeostaticGain β r ≠ 0) (W_r : Y →L[ℝ] Y) :
    effectiveReentryGain γ β r W_r = ‖W_r‖ / criticalReentryNorm γ β r := by
  rw [effectiveReentryGain_def, criticalReentryNorm_def]; field_simp [hγ, hg]

/-- Threshold equivalence `effectiveReentryGain γ β r W_r < 1 ↔ ‖W_r‖ < criticalReentryNorm γ β r`
when `0 < γ` and `0 < homeostaticGain β r`. -/
theorem effectiveReentryGain_lt_one_iff {γ β r : ℝ} (hγ : 0 < γ) (hg : 0 < homeostaticGain β r)
    (W_r : Y →L[ℝ] Y) :
    effectiveReentryGain γ β r W_r < 1 ↔ ‖W_r‖ < criticalReentryNorm γ β r := by
  rw [effectiveReentryGain_eq_div_criticalReentryNorm hγ.ne' hg.ne',
    div_lt_one (criticalReentryNorm_pos hγ hg)]

/-- Boundary contour equivalence `effectiveReentryGain γ β r W_r = 1 ↔ ‖W_r‖ = criticalReentryNorm`.
-/
theorem effectiveReentryGain_eq_one_iff {γ β r : ℝ} (hγ : 0 < γ) (hg : 0 < homeostaticGain β r)
    (W_r : Y →L[ℝ] Y) :
    effectiveReentryGain γ β r W_r = 1 ↔ ‖W_r‖ = criticalReentryNorm γ β r := by
  rw [effectiveReentryGain_eq_div_criticalReentryNorm hγ.ne' hg.ne',
    div_eq_one_iff_eq (criticalReentryNorm_pos hγ hg).ne']

end OperatorEffectiveGain

section EuclideanEffectiveGain

/-- Spectral abscissa bound `opSpectralAbscissa (effectiveGainJacobian γ β r T) ≤ r_e - 1` on
`EuclideanSpace ℝ (Fin d)` (`[NeZero d]`) when `0 ≤ γ` and `0 ≤ homeostaticGain β r`. -/
theorem opSpectralAbscissa_effectiveGainJacobian_le {d : ℕ} [NeZero d] {γ β r : ℝ}
    (hγ : 0 ≤ γ) (hg : 0 ≤ homeostaticGain β r)
    (T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    opSpectralAbscissa (effectiveGainJacobian γ β r T) ≤ effectiveReentryGain γ β r T - 1 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  refine (opSpectralAbscissa_le_iff _ _).mpr fun z hz ↦
    re_le_of_aeval_charpoly_of_inner_le (fun v ↦ ?_) hz
  rw [effectiveGainJacobian_apply, inner_add_right, inner_neg_right, inner_smul_right,
    real_inner_self_eq_norm_sq, effectiveReentryGain_def]
  have hTv : ⟪v, T v⟫_ℝ ≤ ‖T‖ * ‖v‖ ^ 2 :=
    (real_inner_le_norm v (T v)).trans
      ((mul_le_mul_of_nonneg_left (T.le_opNorm v) (norm_nonneg v)).trans_eq (by ring))
  linarith [mul_le_mul_of_nonneg_left hTv (mul_nonneg hγ hg)]

/-- **Hurwitz stability below the critical surface (`r_e < 1`)**: on `EuclideanSpace ℝ (Fin d)`
(`[NeZero d]`), if `0 ≤ γ`, `0 ≤ homeostaticGain β r`, and
`effectiveReentryGain γ β r (Matrix.toEuclideanCLM (𝕜 := ℝ) W_r) < 1`, then
`effectiveGainJacobian γ β r (Matrix.toEuclideanCLM (𝕜 := ℝ) W_r)` has strictly negative spectral
abscissa and is Hurwitz stable. -/
theorem isHurwitzStable_effectiveGainJacobian_of_lt_one {d : ℕ} [NeZero d] {γ β r : ℝ}
    {W_r : Matrix (Fin d) (Fin d) ℝ} (hγ : 0 ≤ γ) (hg : 0 ≤ homeostaticGain β r)
    (hre : effectiveReentryGain γ β r (Matrix.toEuclideanCLM (𝕜 := ℝ) W_r) < 1) :
    opSpectralAbscissa (effectiveGainJacobian γ β r (Matrix.toEuclideanCLM (𝕜 := ℝ) W_r)) ≤
        effectiveReentryGain γ β r (Matrix.toEuclideanCLM (𝕜 := ℝ) W_r) - 1 ∧
      opSpectralAbscissa (effectiveGainJacobian γ β r (Matrix.toEuclideanCLM (𝕜 := ℝ) W_r)) < 0 ∧
      (effectiveGainJacobian γ β r (Matrix.toEuclideanCLM (𝕜 := ℝ) W_r)).IsHurwitzStable := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  have hle := opSpectralAbscissa_effectiveGainJacobian_le hγ hg (Matrix.toEuclideanCLM (𝕜 := ℝ) W_r)
  have hlt : opSpectralAbscissa
      (effectiveGainJacobian γ β r (Matrix.toEuclideanCLM (𝕜 := ℝ) W_r)) < 0 :=
    hle.trans_lt (by linarith)
  exact ⟨hle, hlt, (opSpectralAbscissa_lt_zero_iff_isHurwitzStable _).mp hlt⟩

open scoped Matrix.Norms.L2Operator in
/-- **Exact spectral abscissa formula for symmetric positive-semidefinite reentry**: when
`W_r.PosSemidef`, `0 ≤ γ`, and `0 ≤ homeostaticGain β r`,
`opSpectralAbscissa (effectiveGainJacobian γ β r (toEuclideanCLM W_r)) = effectiveReentryGain - 1`.
-/
theorem opSpectralAbscissa_effectiveGainJacobian_of_posSemidef {d : ℕ} [NeZero d] {γ β r : ℝ}
    {W_r : Matrix (Fin d) (Fin d) ℝ} (hW : W_r.PosSemidef) (hγ : 0 ≤ γ)
    (hg : 0 ≤ homeostaticGain β r) :
    opSpectralAbscissa (effectiveGainJacobian γ β r (Matrix.toEuclideanCLM (𝕜 := ℝ) W_r)) =
      effectiveReentryGain γ β r (Matrix.toEuclideanCLM (𝕜 := ℝ) W_r) - 1 := by
  set T := Matrix.toEuclideanCLM (𝕜 := ℝ) W_r
  refine le_antisymm (opSpectralAbscissa_effectiveGainJacobian_le hγ hg T) ?_
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin d)))
  let j : Fin d := e ⟨0, Fintype.card_pos⟩
  let u : EuclideanSpace ℝ (Fin d) := hW.isHermitian.eigenvectorBasis j
  have hu_norm : ‖u‖ = 1 := hW.isHermitian.eigenvectorBasis.norm_eq_one j
  have hu_ne : u ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hu_norm; norm_num at hu_norm
  have hnorm_eq : ‖T‖ = hW.isHermitian.eigenvalues j := by
    change ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W_r‖ =
      hW.isHermitian.eigenvalues (e ⟨0, Fintype.card_pos⟩)
    rw [Matrix.l2_opNorm_toEuclideanCLM, hW.l2_opNorm_eq_eigenvalues₀_zero,
      Matrix.IsHermitian.eigenvalues_apply_equivOfCardEq hW.isHermitian]
  have hTu : T u = (hW.isHermitian.eigenvalues j) • u := by
    rw [Matrix.toEuclideanCLM_apply]
    exact Matrix.IsHermitian.toEuclideanLin_eigenvectorBasis hW.isHermitian j
  have hJu : effectiveGainJacobian γ β r T u = (effectiveReentryGain γ β r T - 1) • u := by
    rw [effectiveGainJacobian_apply, hTu, smul_smul, effectiveReentryGain_def, hnorm_eq]
    ext i; simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
  exact le_opSpectralAbscissa_of_apply_eq_smul hu_ne hJu

/-- **Exact transition boundary `r_e = 1` for symmetric positive-semidefinite reentry**: when
`W_r.PosSemidef`, `0 < γ`, and `0 < homeostaticGain β r`, `effectiveGainJacobian` is Hurwitz stable
if and only if `effectiveReentryGain < 1`. -/
theorem isHurwitzStable_effectiveGainJacobian_iff_of_posSemidef {d : ℕ} [NeZero d] {γ β r : ℝ}
    {W_r : Matrix (Fin d) (Fin d) ℝ} (hW : W_r.PosSemidef) (hγ : 0 < γ)
    (hg : 0 < homeostaticGain β r) :
    (effectiveGainJacobian γ β r (Matrix.toEuclideanCLM (𝕜 := ℝ) W_r)).IsHurwitzStable ↔
      effectiveReentryGain γ β r (Matrix.toEuclideanCLM (𝕜 := ℝ) W_r) < 1 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  rw [← opSpectralAbscissa_lt_zero_iff_isHurwitzStable,
    opSpectralAbscissa_effectiveGainJacobian_of_posSemidef hW hγ.le hg.le, sub_lt_zero]

/-- Critical-surface form of `isHurwitzStable_effectiveGainJacobian_iff_of_posSemidef`. -/
theorem isHurwitzStable_effectiveGainJacobian_iff_norm_lt_criticalReentryNorm_of_posSemidef
    {d : ℕ} [NeZero d] {γ β r : ℝ} {W_r : Matrix (Fin d) (Fin d) ℝ} (hW : W_r.PosSemidef)
    (hγ : 0 < γ) (hg : 0 < homeostaticGain β r) :
    (effectiveGainJacobian γ β r (Matrix.toEuclideanCLM (𝕜 := ℝ) W_r)).IsHurwitzStable ↔
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) W_r‖ < criticalReentryNorm γ β r := by
  rw [isHurwitzStable_effectiveGainJacobian_iff_of_posSemidef hW hγ hg,
    effectiveReentryGain_lt_one_iff hγ hg]

/-- **Rotational contrast for purely skew-symmetric reentry**: if `∀ v, ⟪v, W_a v⟫_ℝ = 0`, then
`effectiveGainJacobian γ β r W_a` has spectral abscissa `-1` and is Hurwitz stable for all
`(γ, β, r)`. -/
theorem opSpectralAbscissa_effectiveGainJacobian_of_skew {d : ℕ} [NeZero d] (γ β r : ℝ)
    {W_a : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    (hWa : ∀ v : EuclideanSpace ℝ (Fin d), ⟪v, W_a v⟫_ℝ = 0) :
    opSpectralAbscissa (effectiveGainJacobian γ β r W_a) = -1 ∧
      (effectiveGainJacobian γ β r W_a).IsHurwitzStable := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) := nontrivial_euclideanSpace_fin d
  set J := effectiveGainJacobian γ β r W_a
  have hquad : ∀ v : EuclideanSpace ℝ (Fin d), ⟪v, J v⟫_ℝ = (-1) * ‖v‖ ^ 2 := fun v ↦ by
    rw [effectiveGainJacobian_apply, inner_add_right, inner_neg_right, inner_smul_right, hWa v,
      real_inner_self_eq_norm_sq]; ring
  have hle : opSpectralAbscissa J ≤ -1 :=
    (opSpectralAbscissa_le_iff J (-1)).mpr fun z hz ↦
      re_le_of_aeval_charpoly_of_inner_le (fun v ↦ (hquad v).le) hz
  obtain ⟨z, hz, hre⟩ := opSpectralAbscissa_mem_opEigenvalueReSet J
  have hz_neg : Polynomial.aeval (-z)
      ((-J : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).charpoly = 0 := by
    let M : Matrix (Fin d) (Fin d) ℝ := (Matrix.toEuclideanCLM (𝕜 := ℝ)).symm J
    have hMJ : Matrix.toEuclideanCLM (𝕜 := ℝ) M = J :=
      (Matrix.toEuclideanCLM (𝕜 := ℝ)).apply_symm_apply J
    have hzM : Polynomial.aeval z M.charpoly = 0 := by
      rwa [← Matrix.charpoly_toEuclideanCLM M, hMJ]
    obtain ⟨v, hv, hmv⟩ := (aeval_charpoly_eq_zero_iff_exists_eigenvector M z).mp hzM
    have hmv_neg : ((-M).map (algebraMap ℝ ℂ)) *ᵥ v = (-z) • v := by
      rw [Matrix.map_neg _ (map_neg _), Matrix.neg_mulVec, hmv, neg_smul]
    have hzM_neg := (aeval_charpoly_eq_zero_iff_exists_eigenvector (-M) (-z)).mpr ⟨v, hv, hmv_neg⟩
    rwa [← Matrix.charpoly_toEuclideanCLM (-M), map_neg, hMJ] at hzM_neg
  have hge_neg : (-z).re ≤ 1 :=
    re_le_of_aeval_charpoly_of_inner_le (T := -J) (c := 1)
      (fun v ↦ by change ⟪v, -(J v)⟫_ℝ ≤ 1 * ‖v‖ ^ 2; rw [inner_neg_right, hquad v]; linarith)
      hz_neg
  have heq : opSpectralAbscissa J = -1 :=
    le_antisymm hle (by rw [Complex.neg_re] at hge_neg; linarith)
  exact ⟨heq, (opSpectralAbscissa_lt_zero_iff_isHurwitzStable J).mp (by rw [heq]; norm_num)⟩

end EuclideanEffectiveGain

end CriticalSurfaceAndEffectiveGain

end Papers.arxiv_2512_05158
