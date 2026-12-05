module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haozhe Shu, Mingpei Lin, "Analysis of
   pitchfork bifurcations and symmetry breaking in the elliptic restricted three-body problem",
   arXiv:2503.17838, https://arxiv.org/abs/2503.17838. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_17838.Model
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Linearized ERTBP Modes and Symmetry-Breaking Coupling Modifications

This module formalizes the linear and coupling-modified linear theory in Section 3 of Haozhe Shu
and Mingpei Lin, *Analysis of pitchfork bifurcations and symmetry breaking in the elliptic
restricted three-body problem* (`arXiv:2503.17838`), excluding the higher-order Lindstedt-Poincaré
homological solver (treated in `Papers.arxiv_2503_17838.Homological`). All proofs hold under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_17838.freqDiscrim`, `inPlaneFreq0`, `outOfPlaneFreq0`, `hyperbolicExp0`,
  `kappa1`, `kappa2`: linear frequencies `\omega_0, \nu_0`, hyperbolic exponent `\lambda_0`,
  eigenvector ratios `\kappa_1, \kappa_2`, `inPlaneCharPoly_factor`, and gap bound
  `inPlaneFreq0_sub_outOfPlaneFreq0_lt`.
* `Papers.arxiv_2503_17838.IsNonTransitAmp`, `IsTransitAmp`, `IsAdmissibleHyperbolicAmp`:
  real non-transit and purely imaginary transit hyperbolic amplitude regimes.
* `Papers.arxiv_2503_17838.IsNonAutonomousLinearSol`, `IsAutonomousLinearSol`, `linearSolX`,
  `linearSolY`, `linearSolZ`: linearized ERTBP/CRTBP ODE systems and explicit first-order modes.
* `Papers.arxiv_2503_17838.d0000S1`, `kappa3S1`, `IsModifiedLinearSolS1`, `modLinearS1X`,
  `modLinearS1Y`, `modLinearS1Z`, `d0000Y2Z`, `kappa3Y2Z`, `IsModifiedLinearSolY2Z`,
  `modLinearY2ZX`, `modLinearY2ZY`, `modLinearY2ZZ`, `d0000Z2Y`, `kappa3Z2Y`,
  `IsModifiedLinearSolZ2Y`, `modLinearZ2YX`, `modLinearZ2YY`, `modLinearZ2YZ`: the three
  symmetry-breaking coupling modifications (`x \to z`, `y \to z`, `z \to y`) and their solutions.
* `Papers.arxiv_2503_17838.symS1Traj`, `symS2Traj`, `symS3Traj`, `IsSymS1Traj`, `IsSymS2Traj`,
  `IsSymS3Traj`, `isAutonomousLinearSol_of_modifiedS1_iff`, `isSymS1Traj_modLinearS1_iff`,
  `isSymS2Traj_modLinearY2Z_iff`, `isSymS2Traj_modLinearZ2Y_iff`: constraint recovery
  `\eta \Delta = 0`, exact symmetry breaking for `\eta \neq 0`, and branch exchange under
  `\eta \mapsto -\eta`.

## Source correspondence

* Non-autonomous and autonomous linearized systems (`main.tex:160–175`):
  `IsNonAutonomousLinearSol`, `IsAutonomousLinearSol`, `isNonAutonomousLinearSol_zero_ecc_iff`,
  `summable_ecc_cos_pow`, `tsum_ecc_cos_pow`.
* Unmodified complex-trigonometric linear solution, frequencies, and hyperbolic regimes
  (`main.tex:176–195`): `freqDiscrim`, `inPlaneFreq0`,
  `outOfPlaneFreq0`, `hyperbolicExp0`, `kappa1`, `kappa2`, `IsNonTransitAmp`, `IsTransitAmp`,
  `IsAdmissibleHyperbolicAmp`, `linearSolX`, `linearSolY`, `linearSolZ`,
  `isAutonomousLinearSol_linearSol`.
* `S_1`-breaking `x \to z` modified system (`main.tex:198–229`): `d0000S1`, `kappa3S1`,
  `IsModifiedLinearSolS1`, `modLinearS1X`, `modLinearS1Y`, `modLinearS1Z`,
  `isModifiedLinearSolS1_modLinearS1`.
* `S_2`-breaking `y \to z` and `z \to y` modified systems (`main.tex:262–296`):
  `d0000Y2Z`, `kappa3Y2Z`, `IsModifiedLinearSolY2Z`, `modLinearY2ZX`, `modLinearY2ZY`,
  `modLinearY2ZZ`, `isModifiedLinearSolY2Z_modLinearY2Z`, `d0000Z2Y`, `kappa3Z2Y`,
  `IsModifiedLinearSolZ2Y`, `modLinearZ2YX`, `modLinearZ2YY`, `modLinearZ2YZ`,
  `isModifiedLinearSolZ2Y_modLinearZ2Y`.
* Constraint recovery `\eta \Delta = 0` and Table 1 classification (`main.tex:250–253,
  316–336`): `isAutonomousLinearSol_of_modifiedS1_iff`,
  `isAutonomousLinearSol_of_modifiedY2Z_iff`, `isAutonomousLinearSol_of_modifiedZ2Y_iff`,
  `isSymS1Traj_modLinearS1_iff`, `symS1Traj_modLinearS1_neg_eta`, `isSymS2Traj_modLinearS1`,
  `isSymS2Traj_modLinearY2Z_iff`, `isSymS2Traj_modLinearY2Z_planar_iff`,
  `symS1Traj_modLinearY2Z_neg_eta`, `symS2Traj_modLinearY2Z_neg_eta`,
  `isSymS3Traj_modLinearY2Z_planar`, `isSymS2Traj_modLinearZ2Y_iff`,
  `symS2Traj_modLinearZ2Y_neg_eta`.
-/

public section

namespace Papers.arxiv_2503_17838

open Set

/-! ### Linear frequencies, characteristic polynomial, and amplitude ratios -/

/-- Discriminant `9 c_2^2 - 8 c_2` governing the linearized in-plane eigenvalues. -/
def freqDiscrim (c2 : ℝ) : ℝ := 9 * c2 ^ 2 - 8 * c2

theorem freqDiscrim_def (c2 : ℝ) : freqDiscrim c2 = 9 * c2 ^ 2 - 8 * c2 := by rfl

@[simp]
theorem freqDiscrim_apply (c2 : ℝ) : freqDiscrim c2 = 9 * c2 ^ 2 - 8 * c2 := by rfl

/-- For `1 < c_2`, the in-plane discriminant exceeds `1`. -/
theorem one_lt_freqDiscrim {c2 : ℝ} (hc2 : 1 < c2) : 1 < freqDiscrim c2 := by
  rw [freqDiscrim_apply]; nlinarith

/-- For `1 < c_2`, the in-plane discriminant is strictly positive. -/
theorem freqDiscrim_pos {c2 : ℝ} (hc2 : 1 < c2) : 0 < freqDiscrim c2 :=
  lt_trans zero_lt_one (one_lt_freqDiscrim hc2)

/-- For `1 < c_2`, `\sqrt{9 c_2^2 - 8 c_2} > 1`. -/
theorem one_lt_sqrt_freqDiscrim {c2 : ℝ} (hc2 : 1 < c2) : 1 < Real.sqrt (freqDiscrim c2) := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (one_lt_freqDiscrim hc2)

/-- For `1 < c_2`, `\sqrt{9 c_2^2 - 8 c_2} > 0`. -/
theorem sqrt_freqDiscrim_pos {c2 : ℝ} (hc2 : 1 < c2) : 0 < Real.sqrt (freqDiscrim c2) :=
  Real.sqrt_pos.mpr (freqDiscrim_pos hc2)

private lemma three_mul_sub_two_lt_sqrt_freqDiscrim {c2 : ℝ} (hc2 : 1 < c2) :
    3 * c2 - 2 < Real.sqrt (freqDiscrim c2) := by
  rw [← Real.sqrt_sq (by linarith : 0 ≤ 3 * c2 - 2)]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [freqDiscrim_apply]; nlinarith)

private lemma three_mul_sqrt_freqDiscrim_lt {c2 : ℝ} (hc2 : 1 < c2) :
    3 * Real.sqrt (freqDiscrim c2) < 9 * c2 - 4 := by
  have h1 : 0 ≤ 3 * Real.sqrt (freqDiscrim c2) := by positivity
  have h2 : 0 < 9 * c2 - 4 := by linarith
  have hsq : (3 * Real.sqrt (freqDiscrim c2)) ^ 2 < (9 * c2 - 4) ^ 2 := by
    calc (3 * Real.sqrt (freqDiscrim c2)) ^ 2 = 9 * (Real.sqrt (freqDiscrim c2)) ^ 2 := by ring
      _ = 9 * freqDiscrim c2 := by rw [Real.sq_sqrt (freqDiscrim_pos hc2).le]
      _ < (9 * c2 - 4) ^ 2 := by rw [freqDiscrim_apply]; nlinarith
  nlinarith [sq_lt_sq.mp hsq, abs_of_nonneg h1, abs_of_pos h2]

/-- Zeroth-order in-plane oscillatory frequency `\omega_0`. -/
noncomputable def inPlaneFreq0 (c2 : ℝ) : ℝ :=
  Real.sqrt ((2 - c2 + Real.sqrt (freqDiscrim c2)) / 2)

theorem inPlaneFreq0_def (c2 : ℝ) :
    inPlaneFreq0 c2 = Real.sqrt ((2 - c2 + Real.sqrt (freqDiscrim c2)) / 2) := by rfl

/-- Zeroth-order out-of-plane oscillatory frequency `\nu_0 = \sqrt{c_2}`. -/
noncomputable def outOfPlaneFreq0 (c2 : ℝ) : ℝ := Real.sqrt c2

theorem outOfPlaneFreq0_def (c2 : ℝ) : outOfPlaneFreq0 c2 = Real.sqrt c2 := by rfl

/-- Zeroth-order hyperbolic characteristic exponent `\lambda_0`. -/
noncomputable def hyperbolicExp0 (c2 : ℝ) : ℝ :=
  Real.sqrt ((c2 - 2 + Real.sqrt (freqDiscrim c2)) / 2)

theorem hyperbolicExp0_def (c2 : ℝ) :
    hyperbolicExp0 c2 = Real.sqrt ((c2 - 2 + Real.sqrt (freqDiscrim c2)) / 2) := by rfl

/-- In-plane center eigenvector ratio `\kappa_1 = -(\omega_0^2 + 2 c_2 + 1) / (2 \omega_0)`. -/
noncomputable def kappa1 (c2 : ℝ) : ℝ :=
  -((inPlaneFreq0 c2) ^ 2 + 2 * c2 + 1) / (2 * inPlaneFreq0 c2)

theorem kappa1_def (c2 : ℝ) :
    kappa1 c2 = -((inPlaneFreq0 c2) ^ 2 + 2 * c2 + 1) / (2 * inPlaneFreq0 c2) := by rfl

/-- Hyperbolic eigenvector ratio `\kappa_2 = -(\lambda_0^2 - 2 c_2 - 1) / (2 \lambda_0)`. -/
noncomputable def kappa2 (c2 : ℝ) : ℝ :=
  -((hyperbolicExp0 c2) ^ 2 - 2 * c2 - 1) / (2 * hyperbolicExp0 c2)

theorem kappa2_def (c2 : ℝ) :
    kappa2 c2 = -((hyperbolicExp0 c2) ^ 2 - 2 * c2 - 1) / (2 * hyperbolicExp0 c2) := by rfl

/-- Exact square of the in-plane frequency `\omega_0` for `1 < c_2`. -/
theorem inPlaneFreq0_sq {c2 : ℝ} (hc2 : 1 < c2) :
    (inPlaneFreq0 c2) ^ 2 = (2 - c2 + Real.sqrt (freqDiscrim c2)) / 2 := by
  rw [inPlaneFreq0_def, Real.sq_sqrt]; linarith [three_mul_sub_two_lt_sqrt_freqDiscrim hc2]

/-- Exact square of the out-of-plane frequency `\nu_0` for `1 < c_2`. -/
theorem outOfPlaneFreq0_sq {c2 : ℝ} (hc2 : 1 < c2) : (outOfPlaneFreq0 c2) ^ 2 = c2 := by
  rw [outOfPlaneFreq0_def, Real.sq_sqrt]; linarith

/-- Exact square of the hyperbolic exponent `\lambda_0` for `1 < c_2`. -/
theorem hyperbolicExp0_sq {c2 : ℝ} (hc2 : 1 < c2) :
    (hyperbolicExp0 c2) ^ 2 = (c2 - 2 + Real.sqrt (freqDiscrim c2)) / 2 := by
  rw [hyperbolicExp0_def, Real.sq_sqrt]; linarith [three_mul_sub_two_lt_sqrt_freqDiscrim hc2]

/-- Strict positivity of `\omega_0` for `1 < c_2`. -/
theorem inPlaneFreq0_pos {c2 : ℝ} (hc2 : 1 < c2) : 0 < inPlaneFreq0 c2 := by
  rw [inPlaneFreq0_def, Real.sqrt_pos]; linarith [three_mul_sub_two_lt_sqrt_freqDiscrim hc2]

/-- Strict positivity of `\nu_0` for `1 < c_2`. -/
theorem outOfPlaneFreq0_pos {c2 : ℝ} (hc2 : 1 < c2) : 0 < outOfPlaneFreq0 c2 := by
  rw [outOfPlaneFreq0_def, Real.sqrt_pos]; linarith

/-- Strict positivity of `\lambda_0` for `1 < c_2`. -/
theorem hyperbolicExp0_pos {c2 : ℝ} (hc2 : 1 < c2) : 0 < hyperbolicExp0 c2 := by
  rw [hyperbolicExp0_def, Real.sqrt_pos]; linarith [three_mul_sub_two_lt_sqrt_freqDiscrim hc2]

/-- For `1 < c_2`, the out-of-plane frequency satisfies `1 < \nu_0`. -/
theorem one_lt_outOfPlaneFreq0 {c2 : ℝ} (hc2 : 1 < c2) : 1 < outOfPlaneFreq0 c2 := by
  rw [outOfPlaneFreq0_def, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hc2

/-- For `1 < c_2`, the out-of-plane frequency is strictly smaller than the in-plane frequency. -/
theorem outOfPlaneFreq0_lt_inPlaneFreq0 {c2 : ℝ} (hc2 : 1 < c2) :
    outOfPlaneFreq0 c2 < inPlaneFreq0 c2 := by
  rw [outOfPlaneFreq0_def, inPlaneFreq0_def]
  exact Real.sqrt_lt_sqrt (by linarith) (by linarith [three_mul_sub_two_lt_sqrt_freqDiscrim hc2])

/-- For `1 < c_2`, the in-plane frequency satisfies `1 < \omega_0`. -/
theorem one_lt_inPlaneFreq0 {c2 : ℝ} (hc2 : 1 < c2) : 1 < inPlaneFreq0 c2 :=
  lt_trans (one_lt_outOfPlaneFreq0 hc2) (outOfPlaneFreq0_lt_inPlaneFreq0 hc2)

/-- Uniform upper bound `\omega_0^2 - \nu_0^2 < 1 / 3` for all `1 < c_2`. -/
theorem inPlaneFreq0_sq_sub_outOfPlaneFreq0_sq_lt {c2 : ℝ} (hc2 : 1 < c2) :
    (inPlaneFreq0 c2) ^ 2 - (outOfPlaneFreq0 c2) ^ 2 < 1 / 3 := by
  rw [inPlaneFreq0_sq hc2, outOfPlaneFreq0_sq hc2]; linarith [three_mul_sqrt_freqDiscrim_lt hc2]

/-- Sharp frequency gap bound `\omega_0 - \nu_0 < 1 / 6` for all `1 < c_2`. -/
theorem inPlaneFreq0_sub_outOfPlaneFreq0_lt {c2 : ℝ} (hc2 : 1 < c2) :
    inPlaneFreq0 c2 - outOfPlaneFreq0 c2 < 1 / 6 := by
  nlinarith [one_lt_outOfPlaneFreq0 hc2, outOfPlaneFreq0_lt_inPlaneFreq0 hc2,
    inPlaneFreq0_sq_sub_outOfPlaneFreq0_sq_lt hc2]

/-- Sum identity `\omega_0^2 + \lambda_0^2 = \sqrt{9 c_2^2 - 8 c_2}` for `1 < c_2`. -/
theorem inPlaneFreq0_sq_add_hyperbolicExp0_sq {c2 : ℝ} (hc2 : 1 < c2) :
    (inPlaneFreq0 c2) ^ 2 + (hyperbolicExp0 c2) ^ 2 = Real.sqrt (freqDiscrim c2) := by
  rw [inPlaneFreq0_sq hc2, hyperbolicExp0_sq hc2]; ring

/-- Difference identity `\lambda_0^2 - \omega_0^2 = c_2 - 2` for `1 < c_2`. -/
theorem hyperbolicExp0_sq_sub_inPlaneFreq0_sq {c2 : ℝ} (hc2 : 1 < c2) :
    (hyperbolicExp0 c2) ^ 2 - (inPlaneFreq0 c2) ^ 2 = c2 - 2 := by
  rw [inPlaneFreq0_sq hc2, hyperbolicExp0_sq hc2]; ring

/-- Product identity `\omega_0^2 \lambda_0^2 = 2 c_2^2 - c_2 - 1` for `1 < c_2`. -/
theorem inPlaneFreq0_sq_mul_hyperbolicExp0_sq {c2 : ℝ} (hc2 : 1 < c2) :
    (inPlaneFreq0 c2) ^ 2 * (hyperbolicExp0 c2) ^ 2 = 2 * c2 ^ 2 - c2 - 1 := by
  rw [inPlaneFreq0_sq hc2, hyperbolicExp0_sq hc2]
  calc ((2 - c2 + Real.sqrt (freqDiscrim c2)) / 2) *
        ((c2 - 2 + Real.sqrt (freqDiscrim c2)) / 2)
      = ((Real.sqrt (freqDiscrim c2)) ^ 2 - (c2 - 2) ^ 2) / 4 := by ring
    _ = (freqDiscrim c2 - (c2 - 2) ^ 2) / 4 := by rw [Real.sq_sqrt (freqDiscrim_pos hc2).le]
    _ = 2 * c2 ^ 2 - c2 - 1 := by rw [freqDiscrim_apply]; ring

/-- Strict positivity of `c_2 + \lambda_0^2` for `1 < c_2`. -/
theorem c2_add_hyperbolicExp0_sq_pos {c2 : ℝ} (hc2 : 1 < c2) :
    0 < c2 + (hyperbolicExp0 c2) ^ 2 := by
  have hlam : 0 < hyperbolicExp0 c2 := hyperbolicExp0_pos hc2; positivity

/-- Strict positivity of `\nu_0^2 + \lambda_0^2` for `1 < c_2`. -/
theorem outOfPlaneFreq0_sq_add_hyperbolicExp0_sq_pos {c2 : ℝ} (hc2 : 1 < c2) :
    0 < (outOfPlaneFreq0 c2) ^ 2 + (hyperbolicExp0 c2) ^ 2 := by
  rw [outOfPlaneFreq0_sq hc2]; exact c2_add_hyperbolicExp0_sq_pos hc2

/-- Complex factorization of the in-plane characteristic polynomial for `1 < c_2`. -/
theorem inPlaneCharPoly_factor {c2 : ℝ} (hc2 : 1 < c2) (w : ℂ) :
    (w ^ 2 + 2 * (c2 : ℂ) + 1) * (w ^ 2 - (c2 : ℂ) + 1) - 4 * w ^ 2 =
      (w ^ 2 - (inPlaneFreq0 c2 : ℂ) ^ 2) * (w ^ 2 + (hyperbolicExp0 c2 : ℂ) ^ 2) := by
  have hdiff : ((hyperbolicExp0 c2 : ℂ) ^ 2 - (inPlaneFreq0 c2 : ℂ) ^ 2) = (c2 : ℂ) - 2 := by
    exact_mod_cast hyperbolicExp0_sq_sub_inPlaneFreq0_sq hc2
  have hprod : (inPlaneFreq0 c2 : ℂ) ^ 2 * (hyperbolicExp0 c2 : ℂ) ^ 2 =
      2 * (c2 : ℂ) ^ 2 - (c2 : ℂ) - 1 := by
    exact_mod_cast inPlaneFreq0_sq_mul_hyperbolicExp0_sq hc2
  linear_combination w ^ 2 * hdiff.symm - hprod.symm

/-- First eigenvector identity for `\kappa_1` in the `x`-equation of the oscillatory mode. -/
theorem kappa1_rel1 {c2 : ℝ} (hc2 : 1 < c2) :
    -(inPlaneFreq0 c2) ^ 2 - 2 * inPlaneFreq0 c2 * kappa1 c2 - (1 + 2 * c2) = 0 := by
  have hω : inPlaneFreq0 c2 ≠ 0 := (inPlaneFreq0_pos hc2).ne'
  rw [kappa1_def]; field_simp [hω]; ring

/-- Second eigenvector identity for `\kappa_1` in the `y`-equation of the oscillatory mode. -/
theorem kappa1_rel2 {c2 : ℝ} (hc2 : 1 < c2) :
    -(inPlaneFreq0 c2) ^ 2 * kappa1 c2 - 2 * inPlaneFreq0 c2 + (c2 - 1) * kappa1 c2 = 0 := by
  have hω : inPlaneFreq0 c2 ≠ 0 := (inPlaneFreq0_pos hc2).ne'
  have hchar := inPlaneCharPoly_factor hc2 (inPlaneFreq0 c2 : ℂ)
  rw [sub_self, zero_mul] at hchar
  have hreal : ((inPlaneFreq0 c2) ^ 2 + 2 * c2 + 1) * ((inPlaneFreq0 c2) ^ 2 - c2 + 1) -
      4 * (inPlaneFreq0 c2) ^ 2 = 0 := by exact_mod_cast hchar
  rw [kappa1_def]; field_simp [hω]; linarith

/-- First eigenvector identity for `\kappa_2` in the `x`-equation of the hyperbolic mode. -/
theorem kappa2_rel1 {c2 : ℝ} (hc2 : 1 < c2) :
    (hyperbolicExp0 c2) ^ 2 + 2 * hyperbolicExp0 c2 * kappa2 c2 - (1 + 2 * c2) = 0 := by
  have hlam : hyperbolicExp0 c2 ≠ 0 := (hyperbolicExp0_pos hc2).ne'
  rw [kappa2_def]; field_simp [hlam]; ring

/-- Second eigenvector identity for `\kappa_2` in the `y`-equation of the hyperbolic mode. -/
theorem kappa2_rel2 {c2 : ℝ} (hc2 : 1 < c2) :
    (hyperbolicExp0 c2) ^ 2 * kappa2 c2 - 2 * hyperbolicExp0 c2 + (c2 - 1) * kappa2 c2 = 0 := by
  have hlam : hyperbolicExp0 c2 ≠ 0 := (hyperbolicExp0_pos hc2).ne'
  have hchar := inPlaneCharPoly_factor (c2 := c2) hc2 (Complex.I * hyperbolicExp0 c2)
  have hw2 : (Complex.I * (hyperbolicExp0 c2 : ℂ)) ^ 2 = -(hyperbolicExp0 c2 : ℂ) ^ 2 := by
    rw [mul_pow, Complex.I_sq, neg_one_mul]
  rw [hw2, neg_add_cancel, mul_zero] at hchar
  have hreal : (-(hyperbolicExp0 c2) ^ 2 + 2 * c2 + 1) *
      (-(hyperbolicExp0 c2) ^ 2 - c2 + 1) + 4 * (hyperbolicExp0 c2) ^ 2 = 0 := by
    have hcast : (((-(hyperbolicExp0 c2) ^ 2 + 2 * c2 + 1) *
        (-(hyperbolicExp0 c2) ^ 2 - c2 + 1) + 4 * (hyperbolicExp0 c2) ^ 2 : ℝ) : ℂ) = 0 := by
      push_cast; linear_combination hchar
    exact_mod_cast hcast
  rw [kappa2_def]; field_simp [hlam]; linarith

/-- For `1 < c_2`, the in-plane amplitude ratio `\kappa_1` is strictly negative. -/
theorem kappa1_neg {c2 : ℝ} (hc2 : 1 < c2) : kappa1 c2 < 0 := by
  rw [kappa1_def]
  exact div_neg_of_neg_of_pos (by nlinarith [sq_nonneg (inPlaneFreq0 c2)])
    (mul_pos two_pos (inPlaneFreq0_pos hc2))

/-- For `1 < c_2`, the hyperbolic amplitude ratio `\kappa_2` is strictly positive. -/
theorem kappa2_pos {c2 : ℝ} (hc2 : 1 < c2) : 0 < kappa2 c2 := by
  have hsqrt : Real.sqrt (freqDiscrim c2) < 3 * c2 + 4 := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 3 * c2 + 4)]
    exact Real.sqrt_lt_sqrt (freqDiscrim_pos hc2).le (by rw [freqDiscrim_apply]; nlinarith)
  rw [kappa2_def]
  exact div_pos (by rw [hyperbolicExp0_sq hc2]; linarith) (mul_pos two_pos (hyperbolicExp0_pos hc2))

/-! ### Collinear libration point specializations (`c_2 = c_2(\mu)`) -/

/-- Positivity of `\omega_0, \nu_0, \lambda_0`, frequency ordering `\nu_0 < \omega_0`, gap bound
`\omega_0 - \nu_0 < 1/6`, and signs `\kappa_1 < 0 < \kappa_2` at every collinear point `L_i`. -/
theorem collinear_linearParams_spec (idx : LibrationIndex) {μ : ℝ} (hμ : μ ∈ Ioo 0 1) :
    let c2 := collinearCoeff idx μ 2
    0 < inPlaneFreq0 c2 ∧ 0 < outOfPlaneFreq0 c2 ∧ 0 < hyperbolicExp0 c2 ∧
      outOfPlaneFreq0 c2 < inPlaneFreq0 c2 ∧ inPlaneFreq0 c2 - outOfPlaneFreq0 c2 < 1 / 6 ∧
      kappa1 c2 < 0 ∧ 0 < kappa2 c2 :=
  have hc2 := one_lt_collinearCoeff_two idx hμ
  ⟨inPlaneFreq0_pos hc2, outOfPlaneFreq0_pos hc2, hyperbolicExp0_pos hc2,
    outOfPlaneFreq0_lt_inPlaneFreq0 hc2, inPlaneFreq0_sub_outOfPlaneFreq0_lt hc2,
    kappa1_neg hc2, kappa2_pos hc2⟩

/-! ### Admissible hyperbolic amplitudes (non-transit and transit regimes) -/

/-- Non-transit hyperbolic amplitude condition `\alpha_3 \in \mathbb{R}`. -/
def IsNonTransitAmp (α3 : ℂ) : Prop := α3.im = 0

@[simp]
theorem isNonTransitAmp_iff (α3 : ℂ) : IsNonTransitAmp α3 ↔ α3.im = 0 := by rfl

/-- Transit hyperbolic amplitude condition `\alpha_3 \in i \mathbb{R}`. -/
def IsTransitAmp (α3 : ℂ) : Prop := α3.re = 0

@[simp]
theorem isTransitAmp_iff (α3 : ℂ) : IsTransitAmp α3 ↔ α3.re = 0 := by rfl

/-- Admissible hyperbolic amplitude `\alpha_3 \in \mathbb{R} \cup i \mathbb{R}`. -/
def IsAdmissibleHyperbolicAmp (α3 : ℂ) : Prop := IsNonTransitAmp α3 ∨ IsTransitAmp α3

@[simp]
theorem isAdmissibleHyperbolicAmp_iff (α3 : ℂ) :
    IsAdmissibleHyperbolicAmp α3 ↔ IsNonTransitAmp α3 ∨ IsTransitAmp α3 := by rfl

/-- For every admissible hyperbolic amplitude `\alpha_3 \in \mathbb{R} \cup i \mathbb{R}`,
its square `\alpha_3^2` is real. -/
theorem im_sq_eq_zero_of_isAdmissible {α3 : ℂ} (h : IsAdmissibleHyperbolicAmp α3) :
    (α3 ^ 2).im = 0 := by
  rw [sq, Complex.mul_im]
  rcases h with hre | him
  · rw [isNonTransitAmp_iff] at hre; simp [hre]
  · rw [isTransitAmp_iff] at him; simp [him]

/-- On the non-transit branch `\alpha_3 \in \mathbb{R}`, `\mathrm{Re}(\alpha_3^2) \ge 0`. -/
theorem re_sq_nonneg_of_isNonTransit {α3 : ℂ} (h : IsNonTransitAmp α3) : 0 ≤ (α3 ^ 2).re := by
  rw [isNonTransitAmp_iff] at h; rw [sq, Complex.mul_re, h]; nlinarith

/-- On the transit branch `\alpha_3 \in i \mathbb{R}`, `\mathrm{Re}(\alpha_3^2) \le 0`. -/
theorem re_sq_nonpos_of_isTransit {α3 : ℂ} (h : IsTransitAmp α3) : (α3 ^ 2).re ≤ 0 := by
  rw [isTransitAmp_iff] at h; rw [sq, Complex.mul_re, h]; nlinarith

/-! ### Non-autonomous and autonomous linearized ERTBP systems -/

/-- Twice-differentiable regularity predicate for a complex trajectory `(x, y, z) : ℝ → ℂ`. -/
structure IsTwiceDiffTraj (x y z : ℝ → ℂ) : Prop where
  /-- Coordinate `x` is differentiable with respect to true anomaly `f`. -/
  diff_x : Differentiable ℝ x
  /-- Coordinate `y` is differentiable with respect to true anomaly `f`. -/
  diff_y : Differentiable ℝ y
  /-- Coordinate `z` is differentiable with respect to true anomaly `f`. -/
  diff_z : Differentiable ℝ z
  /-- First derivative `x'` is differentiable with respect to true anomaly `f`. -/
  diff_deriv_x : Differentiable ℝ (deriv x)
  /-- First derivative `y'` is differentiable with respect to true anomaly `f`. -/
  diff_deriv_y : Differentiable ℝ (deriv y)
  /-- First derivative `z'` is differentiable with respect to true anomaly `f`. -/
  diff_deriv_z : Differentiable ℝ (deriv z)

/-- Non-autonomous linearized ERTBP system around a collinear libration point with quadratic
gravitational coefficient `c_2` and orbital eccentricity `e`. -/
structure IsNonAutonomousLinearSol (c2 e : ℝ) (x y z : ℝ → ℂ) : Prop extends
    IsTwiceDiffTraj x y z where
  /-- Linearized `x`-equation with geometric eccentricity forcing. -/
  eq_x : ∀ f, deriv (deriv x) f - 2 * deriv y f - (1 + 2 * (c2 : ℂ)) * x f =
    ∑' n : ℕ, (1 + 2 * (c2 : ℂ)) * x f * (-e : ℂ) ^ (n + 1) * (Real.cos f : ℂ) ^ (n + 1)
  /-- Linearized `y`-equation with geometric eccentricity forcing. -/
  eq_y : ∀ f, deriv (deriv y) f + 2 * deriv x f + ((c2 : ℂ) - 1) * y f =
    ∑' n : ℕ, (1 - (c2 : ℂ)) * y f * (-e : ℂ) ^ (n + 1) * (Real.cos f : ℂ) ^ (n + 1)
  /-- Linearized `z`-equation with geometric eccentricity forcing. -/
  eq_z : ∀ f, deriv (deriv z) f + (c2 : ℂ) * z f =
    ∑' n : ℕ, (1 - (c2 : ℂ)) * z f * (-e : ℂ) ^ (n + 1) * (Real.cos f : ℂ) ^ (n + 1)

/-- Autonomous linearized CRTBP system around a collinear libration point. -/
structure IsAutonomousLinearSol (c2 : ℝ) (x y z : ℝ → ℂ) : Prop extends
    IsTwiceDiffTraj x y z where
  /-- Autonomous linearized `x`-equation `x'' - 2 y' - (1 + 2 c_2) x = 0`. -/
  eq_x : ∀ f, deriv (deriv x) f - 2 * deriv y f - (1 + 2 * (c2 : ℂ)) * x f = 0
  /-- Autonomous linearized `y`-equation `y'' + 2 x' + (c_2 - 1) y = 0`. -/
  eq_y : ∀ f, deriv (deriv y) f + 2 * deriv x f + ((c2 : ℂ) - 1) * y f = 0
  /-- Autonomous linearized `z`-equation `z'' + c_2 z = 0`. -/
  eq_z : ∀ f, deriv (deriv z) f + (c2 : ℂ) * z f = 0

/-- At zero eccentricity `e = 0`, the non-autonomous linearized ERTBP reduces to the autonomous
linearized CRTBP system. -/
@[simp]
theorem isNonAutonomousLinearSol_zero_ecc_iff (c2 : ℝ) (x y z : ℝ → ℂ) :
    IsNonAutonomousLinearSol c2 0 x y z ↔ IsAutonomousLinearSol c2 x y z := by
  constructor <;> intro h <;>
  · refine ⟨h.toIsTwiceDiffTraj, fun f ↦ ?_, fun f ↦ ?_, fun f ↦ ?_⟩
    · simpa using h.eq_x f
    · simpa using h.eq_y f
    · simpa using h.eq_z f

/-- Convergence of the geometric eccentricity forcing series `\sum_{i \ge 1} (-e \cos f)^i`
for elliptic orbits `|e| < 1`. -/
theorem summable_ecc_cos_pow {e : ℝ} (he : |e| < 1) (f : ℝ) :
    Summable (fun n : ℕ ↦ (-e : ℂ) ^ (n + 1) * (Real.cos f : ℂ) ^ (n + 1)) := by
  set q : ℂ := (-e : ℂ) * (Real.cos f : ℂ)
  have hnorm : ‖q‖ < 1 := by
    simp only [q, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    calc |e| * |Real.cos f| ≤ |e| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one f) (abs_nonneg e)
      _ < 1 := by linarith
  exact ((summable_geometric_of_norm_lt_one hnorm).mul_left q).congr fun n ↦ by
    simp only [q]; ring

/-- Exact closed form `\sum_{i \ge 1} (-e)^i \cos^i f = -e \cos f / (1 + e \cos f)` for `|e| < 1`,
verifying non-junk convergence of the eccentricity series in `IsNonAutonomousLinearSol`. -/
theorem tsum_ecc_cos_pow {e : ℝ} (he : |e| < 1) (f : ℝ) :
    (∑' n : ℕ, (-e : ℂ) ^ (n + 1) * (Real.cos f : ℂ) ^ (n + 1)) =
      -(e : ℂ) * (Real.cos f : ℂ) / (1 + (e : ℂ) * (Real.cos f : ℂ)) := by
  set q : ℂ := (-e : ℂ) * (Real.cos f : ℂ)
  have hnorm : ‖q‖ < 1 := by
    simp only [q, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    calc |e| * |Real.cos f| ≤ |e| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one f) (abs_nonneg e)
      _ < 1 := by linarith
  have h1q : 1 - q = 1 + (e : ℂ) * (Real.cos f : ℂ) := by simp only [q]; ring
  calc (∑' n : ℕ, (-e : ℂ) ^ (n + 1) * (Real.cos f : ℂ) ^ (n + 1))
      = ∑' n : ℕ, q * q ^ n := by congr 1; ext n; rw [← mul_pow, pow_succ']
    _ = q * ∑' n : ℕ, q ^ n := tsum_mul_left
    _ = q * (1 - q)⁻¹ := by rw [tsum_geometric_of_norm_lt_one hnorm]
    _ = -(e : ℂ) * (Real.cos f : ℂ) / (1 + (e : ℂ) * (Real.cos f : ℂ)) := by
        rw [h1q, div_eq_mul_inv]

/-! ### Coupling constants for the three symmetry-breaking modifications -/

/-- Zeroth-order correction constant `d_{0000} = \nu_0^2 - \omega_0^2` for `S_1` (`x \to z`). -/
noncomputable def d0000S1 (c2 : ℝ) : ℝ := (outOfPlaneFreq0 c2) ^ 2 - (inPlaneFreq0 c2) ^ 2

theorem d0000S1_def (c2 : ℝ) :
    d0000S1 c2 = (outOfPlaneFreq0 c2) ^ 2 - (inPlaneFreq0 c2) ^ 2 := by rfl

/-- Hyperbolic coupling ratio `\kappa_3 = (\nu_0^2 - \omega_0^2) / (\nu_0^2 + \lambda_0^2)`
for `S_1` (`x \to z`). -/
noncomputable def kappa3S1 (c2 : ℝ) : ℝ :=
  ((outOfPlaneFreq0 c2) ^ 2 - (inPlaneFreq0 c2) ^ 2) /
    ((outOfPlaneFreq0 c2) ^ 2 + (hyperbolicExp0 c2) ^ 2)

theorem kappa3S1_def (c2 : ℝ) :
    kappa3S1 c2 = ((outOfPlaneFreq0 c2) ^ 2 - (inPlaneFreq0 c2) ^ 2) /
      ((outOfPlaneFreq0 c2) ^ 2 + (hyperbolicExp0 c2) ^ 2) := by rfl

/-- Zeroth-order correction constant `d_{0000} = (\nu_0^2 - \omega_0^2) / \kappa_1`
for `S_2` (`y \to z`). -/
noncomputable def d0000Y2Z (c2 : ℝ) : ℝ :=
  ((outOfPlaneFreq0 c2) ^ 2 - (inPlaneFreq0 c2) ^ 2) / kappa1 c2

theorem d0000Y2Z_def (c2 : ℝ) :
    d0000Y2Z c2 = ((outOfPlaneFreq0 c2) ^ 2 - (inPlaneFreq0 c2) ^ 2) / kappa1 c2 := by rfl

/-- Hyperbolic coupling ratio `\kappa_3 = (\kappa_2 / \kappa_1) (\nu_0^2 - \omega_0^2) /
(\nu_0^2 + \lambda_0^2)` for `S_2` (`y \to z`). -/
noncomputable def kappa3Y2Z (c2 : ℝ) : ℝ :=
  (kappa2 c2 / kappa1 c2) * (((outOfPlaneFreq0 c2) ^ 2 - (inPlaneFreq0 c2) ^ 2) /
    ((outOfPlaneFreq0 c2) ^ 2 + (hyperbolicExp0 c2) ^ 2))

theorem kappa3Y2Z_def (c2 : ℝ) :
    kappa3Y2Z c2 = (kappa2 c2 / kappa1 c2) * (((outOfPlaneFreq0 c2) ^ 2 - (inPlaneFreq0 c2) ^ 2) /
      ((outOfPlaneFreq0 c2) ^ 2 + (hyperbolicExp0 c2) ^ 2)) := by rfl

/-- Zeroth-order correction constant `d_{0000} = 1 / (2 \nu_0) - \nu_0 / 2`
for `S_2` (`z \to y`). -/
noncomputable def d0000Z2Y (c2 : ℝ) : ℝ :=
  1 / (2 * outOfPlaneFreq0 c2) - outOfPlaneFreq0 c2 / 2

theorem d0000Z2Y_def (c2 : ℝ) :
    d0000Z2Y c2 = 1 / (2 * outOfPlaneFreq0 c2) - outOfPlaneFreq0 c2 / 2 := by rfl

/-- Out-of-plane coupling ratio `\kappa_3 = -1 / (2 \nu_0) - 3 \nu_0 / 2`
for `S_2` (`z \to y`). -/
noncomputable def kappa3Z2Y (c2 : ℝ) : ℝ :=
  -1 / (2 * outOfPlaneFreq0 c2) - 3 * outOfPlaneFreq0 c2 / 2

theorem kappa3Z2Y_def (c2 : ℝ) :
    kappa3Z2Y c2 = -1 / (2 * outOfPlaneFreq0 c2) - 3 * outOfPlaneFreq0 c2 / 2 := by rfl

/-- Strict negativity of `d_{0000}` for `S_1` (`x \to z`) when `1 < c_2`. -/
theorem d0000S1_neg {c2 : ℝ} (hc2 : 1 < c2) : d0000S1 c2 < 0 := by
  rw [d0000S1_def]; nlinarith [outOfPlaneFreq0_pos hc2, outOfPlaneFreq0_lt_inPlaneFreq0 hc2]

/-- Strict negativity of `\kappa_3` for `S_1` (`x \to z`) when `1 < c_2`. -/
theorem kappa3S1_neg {c2 : ℝ} (hc2 : 1 < c2) : kappa3S1 c2 < 0 := by
  rw [kappa3S1_def]
  exact div_neg_of_neg_of_pos (d0000S1_neg hc2) (outOfPlaneFreq0_sq_add_hyperbolicExp0_sq_pos hc2)

/-- Strict positivity of `d_{0000}` for `S_2` (`y \to z`) when `1 < c_2`. -/
theorem d0000Y2Z_pos {c2 : ℝ} (hc2 : 1 < c2) : 0 < d0000Y2Z c2 := by
  rw [d0000Y2Z_def]; exact div_pos_of_neg_of_neg (d0000S1_neg hc2) (kappa1_neg hc2)

/-- Strict positivity of `\kappa_3` for `S_2` (`y \to z`) when `1 < c_2`. -/
theorem kappa3Y2Z_pos {c2 : ℝ} (hc2 : 1 < c2) : 0 < kappa3Y2Z c2 := by
  rw [kappa3Y2Z_def]
  exact mul_pos_of_neg_of_neg (div_neg_of_pos_of_neg (kappa2_pos hc2) (kappa1_neg hc2))
    (kappa3S1_neg hc2)

/-- Strict negativity of `d_{0000}` for `S_2` (`z \to y`) when `1 < c_2`. -/
theorem d0000Z2Y_neg {c2 : ℝ} (hc2 : 1 < c2) : d0000Z2Y c2 < 0 := by
  have hν1 : 1 < outOfPlaneFreq0 c2 := one_lt_outOfPlaneFreq0 hc2
  have hν0 : 0 < outOfPlaneFreq0 c2 := lt_trans zero_lt_one hν1
  have hid : d0000Z2Y c2 = (1 - (outOfPlaneFreq0 c2) ^ 2) / (2 * outOfPlaneFreq0 c2) := by
    rw [d0000Z2Y_def]; field_simp [hν0.ne']
  rw [hid]; exact div_neg_of_neg_of_pos (by nlinarith) (mul_pos two_pos hν0)

/-- Strict negativity of `\kappa_3` for `S_2` (`z \to y`) when `1 < c_2`. -/
theorem kappa3Z2Y_neg {c2 : ℝ} (hc2 : 1 < c2) : kappa3Z2Y c2 < 0 := by
  have hν : 0 < outOfPlaneFreq0 c2 := outOfPlaneFreq0_pos hc2
  have h1 : -1 / (2 * outOfPlaneFreq0 c2) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (mul_pos two_pos hν)
  have h2 : 0 < 3 * outOfPlaneFreq0 c2 / 2 := by positivity
  rw [kappa3Z2Y_def]; linarith

/-! ### Complex-trigonometric derivative helpers -/

private lemma hasDerivAt_ccos_affine (a φ : ℂ) (f : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.cos (a * (t : ℂ) + φ))
      (-a * Complex.sin (a * (f : ℂ) + φ)) f := by
  have h1 : HasDerivAt (fun w : ℂ ↦ a * w + φ) a (f : ℂ) := by
    simpa using ((hasDerivAt_id (f : ℂ)).const_mul a).add_const φ
  have h2 : HasDerivAt (fun w : ℂ ↦ Complex.cos (a * w + φ))
      (-a * Complex.sin (a * (f : ℂ) + φ)) (f : ℂ) := by simpa [mul_comm] using h1.ccos
  exact h2.comp_ofReal

private lemma hasDerivAt_csin_affine (a φ : ℂ) (f : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.sin (a * (t : ℂ) + φ))
      (a * Complex.cos (a * (f : ℂ) + φ)) f := by
  have h1 : HasDerivAt (fun w : ℂ ↦ a * w + φ) a (f : ℂ) := by
    simpa using ((hasDerivAt_id (f : ℂ)).const_mul a).add_const φ
  have h2 : HasDerivAt (fun w : ℂ ↦ Complex.sin (a * w + φ))
      (a * Complex.cos (a * (f : ℂ) + φ)) (f : ℂ) := by simpa [mul_comm] using h1.csin
  exact h2.comp_ofReal

private lemma hasDerivAt_ccos_affine_snd (a φ : ℂ) (f : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -a * Complex.sin (a * (t : ℂ) + φ))
      (-(a ^ 2) * Complex.cos (a * (f : ℂ) + φ)) f := by
  convert (hasDerivAt_csin_affine a φ f).const_mul (-a) using 1; ring

private lemma hasDerivAt_csin_affine_snd (a φ : ℂ) (f : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * Complex.cos (a * (t : ℂ) + φ))
      (-(a ^ 2) * Complex.sin (a * (f : ℂ) + φ)) f := by
  convert (hasDerivAt_ccos_affine a φ f).const_mul a using 1; ring

private lemma hasDerivAt_ccos_sum3 (A1 A2 A3 a1 a2 a3 φ1 φ2 φ3 : ℂ) (f : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ A1 * Complex.cos (a1 * (t : ℂ) + φ1) + A2 * Complex.cos (a2 * (t : ℂ) + φ2) +
        A3 * Complex.cos (a3 * (t : ℂ) + φ3))
      (A1 * (-a1 * Complex.sin (a1 * (f : ℂ) + φ1)) +
        A2 * (-a2 * Complex.sin (a2 * (f : ℂ) + φ2)) +
        A3 * (-a3 * Complex.sin (a3 * (f : ℂ) + φ3))) f :=
  (((hasDerivAt_ccos_affine a1 φ1 f).const_mul A1).add
    ((hasDerivAt_ccos_affine a2 φ2 f).const_mul A2)).add
    ((hasDerivAt_ccos_affine a3 φ3 f).const_mul A3)

private lemma hasDerivAt_deriv_ccos_sum3 (A1 A2 A3 a1 a2 a3 φ1 φ2 φ3 : ℂ) (f : ℝ) :
    HasDerivAt
      (deriv (fun t : ℝ ↦ A1 * Complex.cos (a1 * (t : ℂ) + φ1) +
        A2 * Complex.cos (a2 * (t : ℂ) + φ2) + A3 * Complex.cos (a3 * (t : ℂ) + φ3)))
      (A1 * (-(a1 ^ 2) * Complex.cos (a1 * (f : ℂ) + φ1)) +
        A2 * (-(a2 ^ 2) * Complex.cos (a2 * (f : ℂ) + φ2)) +
        A3 * (-(a3 ^ 2) * Complex.cos (a3 * (f : ℂ) + φ3))) f := by
  have hfn : deriv (fun t : ℝ ↦ A1 * Complex.cos (a1 * (t : ℂ) + φ1) +
      A2 * Complex.cos (a2 * (t : ℂ) + φ2) + A3 * Complex.cos (a3 * (t : ℂ) + φ3)) =
      fun t : ℝ ↦ A1 * (-a1 * Complex.sin (a1 * (t : ℂ) + φ1)) +
        A2 * (-a2 * Complex.sin (a2 * (t : ℂ) + φ2)) +
        A3 * (-a3 * Complex.sin (a3 * (t : ℂ) + φ3)) :=
    funext fun t ↦ (hasDerivAt_ccos_sum3 A1 A2 A3 a1 a2 a3 φ1 φ2 φ3 t).deriv
  rw [hfn]
  exact (((hasDerivAt_ccos_affine_snd a1 φ1 f).const_mul A1).add
    ((hasDerivAt_ccos_affine_snd a2 φ2 f).const_mul A2)).add
    ((hasDerivAt_ccos_affine_snd a3 φ3 f).const_mul A3)

private lemma hasDerivAt_csin_sum3 (A1 A2 A3 a1 a2 a3 φ1 φ2 φ3 : ℂ) (f : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ A1 * Complex.sin (a1 * (t : ℂ) + φ1) + A2 * Complex.sin (a2 * (t : ℂ) + φ2) +
        A3 * Complex.sin (a3 * (t : ℂ) + φ3))
      (A1 * (a1 * Complex.cos (a1 * (f : ℂ) + φ1)) +
        A2 * (a2 * Complex.cos (a2 * (f : ℂ) + φ2)) +
        A3 * (a3 * Complex.cos (a3 * (f : ℂ) + φ3))) f :=
  (((hasDerivAt_csin_affine a1 φ1 f).const_mul A1).add
    ((hasDerivAt_csin_affine a2 φ2 f).const_mul A2)).add
    ((hasDerivAt_csin_affine a3 φ3 f).const_mul A3)

private lemma hasDerivAt_deriv_csin_sum3 (A1 A2 A3 a1 a2 a3 φ1 φ2 φ3 : ℂ) (f : ℝ) :
    HasDerivAt
      (deriv (fun t : ℝ ↦ A1 * Complex.sin (a1 * (t : ℂ) + φ1) +
        A2 * Complex.sin (a2 * (t : ℂ) + φ2) + A3 * Complex.sin (a3 * (t : ℂ) + φ3)))
      (A1 * (-(a1 ^ 2) * Complex.sin (a1 * (f : ℂ) + φ1)) +
        A2 * (-(a2 ^ 2) * Complex.sin (a2 * (f : ℂ) + φ2)) +
        A3 * (-(a3 ^ 2) * Complex.sin (a3 * (f : ℂ) + φ3))) f := by
  have hfn : deriv (fun t : ℝ ↦ A1 * Complex.sin (a1 * (t : ℂ) + φ1) +
      A2 * Complex.sin (a2 * (t : ℂ) + φ2) + A3 * Complex.sin (a3 * (t : ℂ) + φ3)) =
      fun t : ℝ ↦ A1 * (a1 * Complex.cos (a1 * (t : ℂ) + φ1)) +
        A2 * (a2 * Complex.cos (a2 * (t : ℂ) + φ2)) +
        A3 * (a3 * Complex.cos (a3 * (t : ℂ) + φ3)) :=
    funext fun t ↦ (hasDerivAt_csin_sum3 A1 A2 A3 a1 a2 a3 φ1 φ2 φ3 t).deriv
  rw [hfn]
  exact (((hasDerivAt_csin_affine_snd a1 φ1 f).const_mul A1).add
    ((hasDerivAt_csin_affine_snd a2 φ2 f).const_mul A2)).add
    ((hasDerivAt_csin_affine_snd a3 φ3 f).const_mul A3)

/-! ### Modified linear ODE systems and explicit trajectories -/

/-- Modified linear ODE system for `S_1` (`x \to z`) coupling with parameter `\eta \Delta`. -/
structure IsModifiedLinearSolS1 (c2 η Δ : ℝ) (x y z : ℝ → ℂ) : Prop extends
    IsTwiceDiffTraj x y z where
  /-- In-plane `x`-equation `x'' - 2 y' - (1 + 2 c_2) x = 0`. -/
  eq_x : ∀ f, deriv (deriv x) f - 2 * deriv y f - (1 + 2 * (c2 : ℂ)) * x f = 0
  /-- In-plane `y`-equation `y'' + 2 x' + (c_2 - 1) y = 0`. -/
  eq_y : ∀ f, deriv (deriv y) f + 2 * deriv x f + ((c2 : ℂ) - 1) * y f = 0
  /-- Coupled `z`-equation `z'' + c_2 z = \eta \Delta x`. -/
  eq_z : ∀ f, deriv (deriv z) f + (c2 : ℂ) * z f = (η : ℂ) * (Δ : ℂ) * x f

/-- Modified linear ODE system for `S_2` (`y \to z`) coupling with parameter `\eta \Delta`. -/
structure IsModifiedLinearSolY2Z (c2 η Δ : ℝ) (x y z : ℝ → ℂ) : Prop extends
    IsTwiceDiffTraj x y z where
  /-- In-plane `x`-equation `x'' - 2 y' - (1 + 2 c_2) x = 0`. -/
  eq_x : ∀ f, deriv (deriv x) f - 2 * deriv y f - (1 + 2 * (c2 : ℂ)) * x f = 0
  /-- In-plane `y`-equation `y'' + 2 x' + (c_2 - 1) y = 0`. -/
  eq_y : ∀ f, deriv (deriv y) f + 2 * deriv x f + ((c2 : ℂ) - 1) * y f = 0
  /-- Coupled `z`-equation `z'' + c_2 z = \eta \Delta y`. -/
  eq_z : ∀ f, deriv (deriv z) f + (c2 : ℂ) * z f = (η : ℂ) * (Δ : ℂ) * y f

/-- Modified linear ODE system for `S_2` (`z \to y`) coupling with parameter `\eta \Delta`. -/
structure IsModifiedLinearSolZ2Y (c2 η Δ : ℝ) (x y z : ℝ → ℂ) : Prop extends
    IsTwiceDiffTraj x y z where
  /-- In-plane `x`-equation `x'' - 2 y' - (1 + 2 c_2) x = 0`. -/
  eq_x : ∀ f, deriv (deriv x) f - 2 * deriv y f - (1 + 2 * (c2 : ℂ)) * x f = 0
  /-- Coupled `y`-equation `y'' + 2 x' + (c_2 - 1) y = \eta \Delta z`. -/
  eq_y : ∀ f, deriv (deriv y) f + 2 * deriv x f + ((c2 : ℂ) - 1) * y f =
    (η : ℂ) * (Δ : ℂ) * z f
  /-- Out-of-plane `z`-equation `z'' + c_2 z = 0`. -/
  eq_z : ∀ f, deriv (deriv z) f + (c2 : ℂ) * z f = 0

/-- Unmodified linear `x`-trajectory `\alpha_1 \cos \theta_1 + \alpha_3 \cos \theta_3`. -/
noncomputable def linearSolX (c2 α1 : ℝ) (α3 φ1 φ3 : ℂ) (f : ℝ) : ℂ :=
  (α1 : ℂ) * Complex.cos ((inPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ1) +
    α3 * Complex.cos (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3)

theorem linearSolX_def (c2 α1 : ℝ) (α3 φ1 φ3 : ℂ) (f : ℝ) :
    linearSolX c2 α1 α3 φ1 φ3 f =
      (α1 : ℂ) * Complex.cos ((inPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ1) +
        α3 * Complex.cos (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3) := by rfl

/-- Unmodified linear `y`-trajectory
`\kappa_1 \alpha_1 \sin \theta_1 + i \kappa_2 \alpha_3 \sin \theta_3`. -/
noncomputable def linearSolY (c2 α1 : ℝ) (α3 φ1 φ3 : ℂ) (f : ℝ) : ℂ :=
  (kappa1 c2 : ℂ) * (α1 : ℂ) * Complex.sin ((inPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ1) +
    Complex.I * (kappa2 c2 : ℂ) * α3 *
      Complex.sin (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3)

theorem linearSolY_def (c2 α1 : ℝ) (α3 φ1 φ3 : ℂ) (f : ℝ) :
    linearSolY c2 α1 α3 φ1 φ3 f =
      (kappa1 c2 : ℂ) * (α1 : ℂ) * Complex.sin ((inPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ1) +
        Complex.I * (kappa2 c2 : ℂ) * α3 *
          Complex.sin (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3) := by rfl

/-- Unmodified linear `z`-trajectory `\alpha_2 \cos \theta_2`. -/
noncomputable def linearSolZ (c2 α2 : ℝ) (φ2 : ℂ) (f : ℝ) : ℂ :=
  (α2 : ℂ) * Complex.cos ((outOfPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ2)

theorem linearSolZ_def (c2 α2 : ℝ) (φ2 : ℂ) (f : ℝ) :
    linearSolZ c2 α2 φ2 f =
      (α2 : ℂ) * Complex.cos ((outOfPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ2) := by rfl

/-- `S_1` (`x \to z`) modified linear `x`-trajectory. -/
noncomputable def modLinearS1X (c2 α1 : ℝ) (α3 φ1 φ3 : ℂ) (f : ℝ) : ℂ :=
  linearSolX c2 α1 α3 φ1 φ3 f

theorem modLinearS1X_def (c2 α1 : ℝ) (α3 φ1 φ3 : ℂ) (f : ℝ) :
    modLinearS1X c2 α1 α3 φ1 φ3 f = linearSolX c2 α1 α3 φ1 φ3 f := by rfl

/-- `S_1` (`x \to z`) modified linear `y`-trajectory. -/
noncomputable def modLinearS1Y (c2 α1 : ℝ) (α3 φ1 φ3 : ℂ) (f : ℝ) : ℂ :=
  linearSolY c2 α1 α3 φ1 φ3 f

theorem modLinearS1Y_def (c2 α1 : ℝ) (α3 φ1 φ3 : ℂ) (f : ℝ) :
    modLinearS1Y c2 α1 α3 φ1 φ3 f = linearSolY c2 α1 α3 φ1 φ3 f := by rfl

/-- `S_1` (`x \to z`) modified linear `z`-trajectory
`\alpha_2 \cos \theta_2 + \eta \alpha_1 \cos \theta_1 + \eta \kappa_3 \alpha_3 \cos \theta_3`. -/
noncomputable def modLinearS1Z (c2 α1 α2 : ℝ) (α3 φ1 φ2 φ3 : ℂ) (η : ℝ) (f : ℝ) : ℂ :=
  (α2 : ℂ) * Complex.cos ((outOfPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ2) +
    (η : ℂ) * (α1 : ℂ) * Complex.cos ((inPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ1) +
    (η : ℂ) * (kappa3S1 c2 : ℂ) * α3 *
      Complex.cos (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3)

theorem modLinearS1Z_def (c2 α1 α2 : ℝ) (α3 φ1 φ2 φ3 : ℂ) (η : ℝ) (f : ℝ) :
    modLinearS1Z c2 α1 α2 α3 φ1 φ2 φ3 η f =
      (α2 : ℂ) * Complex.cos ((outOfPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ2) +
        (η : ℂ) * (α1 : ℂ) * Complex.cos ((inPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ1) +
        (η : ℂ) * (kappa3S1 c2 : ℂ) * α3 *
          Complex.cos (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3) := by rfl

/-- `S_2` (`y \to z`) modified linear `x`-trajectory. -/
noncomputable def modLinearY2ZX (c2 α1 : ℝ) (α3 φ1 φ3 : ℂ) (f : ℝ) : ℂ :=
  linearSolX c2 α1 α3 φ1 φ3 f

theorem modLinearY2ZX_def (c2 α1 : ℝ) (α3 φ1 φ3 : ℂ) (f : ℝ) :
    modLinearY2ZX c2 α1 α3 φ1 φ3 f = linearSolX c2 α1 α3 φ1 φ3 f := by rfl

/-- `S_2` (`y \to z`) modified linear `y`-trajectory. -/
noncomputable def modLinearY2ZY (c2 α1 : ℝ) (α3 φ1 φ3 : ℂ) (f : ℝ) : ℂ :=
  linearSolY c2 α1 α3 φ1 φ3 f

theorem modLinearY2ZY_def (c2 α1 : ℝ) (α3 φ1 φ3 : ℂ) (f : ℝ) :
    modLinearY2ZY c2 α1 α3 φ1 φ3 f = linearSolY c2 α1 α3 φ1 φ3 f := by rfl

/-- `S_2` (`y \to z`) modified linear `z`-trajectory
`\alpha_2 \sin \theta_2 + \eta \alpha_1 \sin \theta_1 + i \eta \kappa_3 \alpha_3 \sin \theta_3`. -/
noncomputable def modLinearY2ZZ (c2 α1 α2 : ℝ) (α3 φ1 φ2 φ3 : ℂ) (η : ℝ) (f : ℝ) : ℂ :=
  (α2 : ℂ) * Complex.sin ((outOfPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ2) +
    (η : ℂ) * (α1 : ℂ) * Complex.sin ((inPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ1) +
    Complex.I * (η : ℂ) * (kappa3Y2Z c2 : ℂ) * α3 *
      Complex.sin (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3)

theorem modLinearY2ZZ_def (c2 α1 α2 : ℝ) (α3 φ1 φ2 φ3 : ℂ) (η : ℝ) (f : ℝ) :
    modLinearY2ZZ c2 α1 α2 α3 φ1 φ2 φ3 η f =
      (α2 : ℂ) * Complex.sin ((outOfPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ2) +
        (η : ℂ) * (α1 : ℂ) * Complex.sin ((inPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ1) +
        Complex.I * (η : ℂ) * (kappa3Y2Z c2 : ℂ) * α3 *
          Complex.sin (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3) := by rfl

/-- `S_2` (`z \to y`) modified linear `x`-trajectory
`\alpha_1 \cos \theta_1 + \eta \alpha_2 \cos \theta_2 + \alpha_3 \cos \theta_3`. -/
noncomputable def modLinearZ2YX (c2 α1 α2 : ℝ) (α3 φ1 φ2 φ3 : ℂ) (η : ℝ) (f : ℝ) : ℂ :=
  (α1 : ℂ) * Complex.cos ((inPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ1) +
    (η : ℂ) * (α2 : ℂ) * Complex.cos ((outOfPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ2) +
    α3 * Complex.cos (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3)

theorem modLinearZ2YX_def (c2 α1 α2 : ℝ) (α3 φ1 φ2 φ3 : ℂ) (η : ℝ) (f : ℝ) :
    modLinearZ2YX c2 α1 α2 α3 φ1 φ2 φ3 η f =
      (α1 : ℂ) * Complex.cos ((inPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ1) +
        (η : ℂ) * (α2 : ℂ) * Complex.cos ((outOfPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ2) +
        α3 * Complex.cos (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3) := by rfl

/-- `S_2` (`z \to y`) modified linear `y`-trajectory
`\kappa_1 \alpha_1 \sin \theta_1 + \eta \kappa_3 \alpha_2 \sin \theta_2 +
i \kappa_2 \alpha_3 \sin \theta_3`. -/
noncomputable def modLinearZ2YY (c2 α1 α2 : ℝ) (α3 φ1 φ2 φ3 : ℂ) (η : ℝ) (f : ℝ) : ℂ :=
  (kappa1 c2 : ℂ) * (α1 : ℂ) * Complex.sin ((inPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ1) +
    (η : ℂ) * (kappa3Z2Y c2 : ℂ) * (α2 : ℂ) *
      Complex.sin ((outOfPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ2) +
    Complex.I * (kappa2 c2 : ℂ) * α3 *
      Complex.sin (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3)

theorem modLinearZ2YY_def (c2 α1 α2 : ℝ) (α3 φ1 φ2 φ3 : ℂ) (η : ℝ) (f : ℝ) :
    modLinearZ2YY c2 α1 α2 α3 φ1 φ2 φ3 η f =
      (kappa1 c2 : ℂ) * (α1 : ℂ) * Complex.sin ((inPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ1) +
        (η : ℂ) * (kappa3Z2Y c2 : ℂ) * (α2 : ℂ) *
          Complex.sin ((outOfPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ2) +
        Complex.I * (kappa2 c2 : ℂ) * α3 *
          Complex.sin (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3) := by rfl

/-- `S_2` (`z \to y`) modified linear `z`-trajectory `\alpha_2 \sin \theta_2`. -/
noncomputable def modLinearZ2YZ (c2 α2 : ℝ) (φ2 : ℂ) (f : ℝ) : ℂ :=
  (α2 : ℂ) * Complex.sin ((outOfPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ2)

theorem modLinearZ2YZ_def (c2 α2 : ℝ) (φ2 : ℂ) (f : ℝ) :
    modLinearZ2YZ c2 α2 φ2 f =
      (α2 : ℂ) * Complex.sin ((outOfPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ2) := by rfl

/-! ### Exact verification of the four linear ODE solutions -/

private lemma hasDerivAt_linearSolX (c2 α1 : ℝ) (α3 φ1 φ3 : ℂ) (f : ℝ) :
    HasDerivAt (linearSolX c2 α1 α3 φ1 φ3)
      ((α1 : ℂ) * (-(inPlaneFreq0 c2 : ℂ) *
          Complex.sin ((inPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ1)) +
        α3 * (-(Complex.I * (hyperbolicExp0 c2 : ℂ)) *
          Complex.sin (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3))) f :=
  ((hasDerivAt_ccos_affine (inPlaneFreq0 c2) φ1 f).const_mul (α1 : ℂ)).add
    ((hasDerivAt_ccos_affine (Complex.I * hyperbolicExp0 c2) φ3 f).const_mul α3)

private lemma hasDerivAt_deriv_linearSolX (c2 α1 : ℝ) (α3 φ1 φ3 : ℂ) (f : ℝ) :
    HasDerivAt (deriv (linearSolX c2 α1 α3 φ1 φ3))
      ((α1 : ℂ) * (-((inPlaneFreq0 c2 : ℂ) ^ 2) *
          Complex.cos ((inPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ1)) +
        α3 * (-((Complex.I * (hyperbolicExp0 c2 : ℂ)) ^ 2) *
          Complex.cos (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3))) f := by
  rw [show deriv (linearSolX c2 α1 α3 φ1 φ3) = fun t : ℝ ↦
      (α1 : ℂ) * (-(inPlaneFreq0 c2 : ℂ) * Complex.sin ((inPlaneFreq0 c2 : ℂ) * (t : ℂ) + φ1)) +
        α3 * (-(Complex.I * (hyperbolicExp0 c2 : ℂ)) *
          Complex.sin (Complex.I * (hyperbolicExp0 c2 : ℂ) * (t : ℂ) + φ3)) from
    funext fun t ↦ (hasDerivAt_linearSolX c2 α1 α3 φ1 φ3 t).deriv]
  exact ((hasDerivAt_ccos_affine_snd (inPlaneFreq0 c2) φ1 f).const_mul (α1 : ℂ)).add
    ((hasDerivAt_ccos_affine_snd (Complex.I * hyperbolicExp0 c2) φ3 f).const_mul α3)

private lemma hasDerivAt_linearSolY (c2 α1 : ℝ) (α3 φ1 φ3 : ℂ) (f : ℝ) :
    HasDerivAt (linearSolY c2 α1 α3 φ1 φ3)
      ((kappa1 c2 : ℂ) * (α1 : ℂ) * ((inPlaneFreq0 c2 : ℂ) *
          Complex.cos ((inPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ1)) +
        Complex.I * (kappa2 c2 : ℂ) * α3 * ((Complex.I * (hyperbolicExp0 c2 : ℂ)) *
          Complex.cos (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3))) f :=
  ((hasDerivAt_csin_affine (inPlaneFreq0 c2) φ1 f).const_mul ((kappa1 c2 : ℂ) * (α1 : ℂ))).add
    ((hasDerivAt_csin_affine (Complex.I * hyperbolicExp0 c2) φ3 f).const_mul
      (Complex.I * (kappa2 c2 : ℂ) * α3))

private lemma hasDerivAt_deriv_linearSolY (c2 α1 : ℝ) (α3 φ1 φ3 : ℂ) (f : ℝ) :
    HasDerivAt (deriv (linearSolY c2 α1 α3 φ1 φ3))
      ((kappa1 c2 : ℂ) * (α1 : ℂ) * (-((inPlaneFreq0 c2 : ℂ) ^ 2) *
          Complex.sin ((inPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ1)) +
        Complex.I * (kappa2 c2 : ℂ) * α3 * (-((Complex.I * (hyperbolicExp0 c2 : ℂ)) ^ 2) *
          Complex.sin (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3))) f := by
  rw [show deriv (linearSolY c2 α1 α3 φ1 φ3) = fun t : ℝ ↦
      (kappa1 c2 : ℂ) * (α1 : ℂ) * ((inPlaneFreq0 c2 : ℂ) *
          Complex.cos ((inPlaneFreq0 c2 : ℂ) * (t : ℂ) + φ1)) +
        Complex.I * (kappa2 c2 : ℂ) * α3 * ((Complex.I * (hyperbolicExp0 c2 : ℂ)) *
          Complex.cos (Complex.I * (hyperbolicExp0 c2 : ℂ) * (t : ℂ) + φ3)) from
    funext fun t ↦ (hasDerivAt_linearSolY c2 α1 α3 φ1 φ3 t).deriv]
  exact ((hasDerivAt_csin_affine_snd (inPlaneFreq0 c2) φ1 f).const_mul
    ((kappa1 c2 : ℂ) * (α1 : ℂ))).add
    ((hasDerivAt_csin_affine_snd (Complex.I * hyperbolicExp0 c2) φ3 f).const_mul
      (Complex.I * (kappa2 c2 : ℂ) * α3))

private lemma linearSol_eq_x {c2 : ℝ} (hc2 : 1 < c2) (α1 : ℝ) (α3 φ1 φ3 : ℂ) (f : ℝ) :
    deriv (deriv (linearSolX c2 α1 α3 φ1 φ3)) f - 2 * deriv (linearSolY c2 α1 α3 φ1 φ3) f -
      (1 + 2 * (c2 : ℂ)) * linearSolX c2 α1 α3 φ1 φ3 f = 0 := by
  rw [(hasDerivAt_deriv_linearSolX c2 α1 α3 φ1 φ3 f).deriv,
    (hasDerivAt_linearSolY c2 α1 α3 φ1 φ3 f).deriv, linearSolX_def]
  have hk1 : -((inPlaneFreq0 c2 : ℂ) ^ 2) - 2 * (inPlaneFreq0 c2 : ℂ) * (kappa1 c2 : ℂ) -
      (1 + 2 * (c2 : ℂ)) = 0 := by exact_mod_cast kappa1_rel1 hc2
  have hk2 : (hyperbolicExp0 c2 : ℂ) ^ 2 + 2 * (hyperbolicExp0 c2 : ℂ) * (kappa2 c2 : ℂ) -
      (1 + 2 * (c2 : ℂ)) = 0 := by exact_mod_cast kappa2_rel1 hc2
  have hI : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  linear_combination
    (α1 : ℂ) * Complex.cos ((inPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ1) * hk1 +
    α3 * Complex.cos (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3) * hk2 -
    α3 * (hyperbolicExp0 c2 : ℂ) ^ 2 *
      Complex.cos (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3) * hI -
    2 * α3 * (kappa2 c2 : ℂ) * (hyperbolicExp0 c2 : ℂ) *
      Complex.cos (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3) * hI

private lemma linearSol_eq_y {c2 : ℝ} (hc2 : 1 < c2) (α1 : ℝ) (α3 φ1 φ3 : ℂ) (f : ℝ) :
    deriv (deriv (linearSolY c2 α1 α3 φ1 φ3)) f + 2 * deriv (linearSolX c2 α1 α3 φ1 φ3) f +
      ((c2 : ℂ) - 1) * linearSolY c2 α1 α3 φ1 φ3 f = 0 := by
  rw [(hasDerivAt_deriv_linearSolY c2 α1 α3 φ1 φ3 f).deriv,
    (hasDerivAt_linearSolX c2 α1 α3 φ1 φ3 f).deriv, linearSolY_def]
  have hk1 : -((inPlaneFreq0 c2 : ℂ) ^ 2) * (kappa1 c2 : ℂ) - 2 * (inPlaneFreq0 c2 : ℂ) +
      ((c2 : ℂ) - 1) * (kappa1 c2 : ℂ) = 0 := by exact_mod_cast kappa1_rel2 hc2
  have hk2 : (hyperbolicExp0 c2 : ℂ) ^ 2 * (kappa2 c2 : ℂ) - 2 * (hyperbolicExp0 c2 : ℂ) +
      ((c2 : ℂ) - 1) * (kappa2 c2 : ℂ) = 0 := by exact_mod_cast kappa2_rel2 hc2
  have hI : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  linear_combination
    (α1 : ℂ) * Complex.sin ((inPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ1) * hk1 +
    Complex.I * α3 * Complex.sin (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3) * hk2 -
    Complex.I * (kappa2 c2 : ℂ) * α3 * (hyperbolicExp0 c2 : ℂ) ^ 2 *
      Complex.sin (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3) * hI

/-- The explicit unmodified trigonometric ansatz `(linearSolX, linearSolY, linearSolZ)` solves
the autonomous linearized CRTBP system for every `1 < c_2`. -/
theorem isAutonomousLinearSol_linearSol {c2 : ℝ} (hc2 : 1 < c2) (α1 α2 : ℝ)
    (α3 φ1 φ2 φ3 : ℂ) :
    IsAutonomousLinearSol c2 (linearSolX c2 α1 α3 φ1 φ3) (linearSolY c2 α1 α3 φ1 φ3)
      (linearSolZ c2 α2 φ2) := by
  have hdz : ∀ f : ℝ, HasDerivAt (linearSolZ c2 α2 φ2)
      ((α2 : ℂ) * (-(outOfPlaneFreq0 c2 : ℂ) *
        Complex.sin ((outOfPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ2))) f :=
    fun f ↦ (hasDerivAt_ccos_affine (outOfPlaneFreq0 c2) φ2 f).const_mul (α2 : ℂ)
  have hddz : ∀ f : ℝ, HasDerivAt (deriv (linearSolZ c2 α2 φ2))
      ((α2 : ℂ) * (-((outOfPlaneFreq0 c2 : ℂ) ^ 2) *
        Complex.cos ((outOfPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ2))) f := fun f ↦ by
    rw [show deriv (linearSolZ c2 α2 φ2) = fun t : ℝ ↦ (α2 : ℂ) *
        (-(outOfPlaneFreq0 c2 : ℂ) * Complex.sin ((outOfPlaneFreq0 c2 : ℂ) * (t : ℂ) + φ2)) from
      funext fun t ↦ (hdz t).deriv]
    exact (hasDerivAt_ccos_affine_snd (outOfPlaneFreq0 c2) φ2 f).const_mul (α2 : ℂ)
  refine ⟨⟨fun f ↦ (hasDerivAt_linearSolX c2 α1 α3 φ1 φ3 f).differentiableAt,
    fun f ↦ (hasDerivAt_linearSolY c2 α1 α3 φ1 φ3 f).differentiableAt,
    fun f ↦ (hdz f).differentiableAt,
    fun f ↦ (hasDerivAt_deriv_linearSolX c2 α1 α3 φ1 φ3 f).differentiableAt,
    fun f ↦ (hasDerivAt_deriv_linearSolY c2 α1 α3 φ1 φ3 f).differentiableAt,
    fun f ↦ (hddz f).differentiableAt⟩,
    linearSol_eq_x hc2 α1 α3 φ1 φ3, linearSol_eq_y hc2 α1 α3 φ1 φ3, fun f ↦ ?_⟩
  rw [(hddz f).deriv, linearSolZ_def]
  have hν : (outOfPlaneFreq0 c2 : ℂ) ^ 2 = (c2 : ℂ) := by exact_mod_cast outOfPlaneFreq0_sq hc2
  rw [hν]; ring

/-- The `S_1` (`x \to z`) modified linear ansatz solves `IsModifiedLinearSolS1` with
`\Delta = d_{0000} = \nu_0^2 - \omega_0^2` for every `1 < c_2`. -/
theorem isModifiedLinearSolS1_modLinearS1 {c2 : ℝ} (hc2 : 1 < c2) (α1 α2 : ℝ)
    (α3 φ1 φ2 φ3 : ℂ) (η : ℝ) :
    IsModifiedLinearSolS1 c2 η (d0000S1 c2) (modLinearS1X c2 α1 α3 φ1 φ3)
      (modLinearS1Y c2 α1 α3 φ1 φ3) (modLinearS1Z c2 α1 α2 α3 φ1 φ2 φ3 η) := by
  have hz_eq := funext (modLinearS1Z_def c2 α1 α2 α3 φ1 φ2 φ3 η)
  have hdz := hasDerivAt_ccos_sum3 (α2 : ℂ) ((η : ℂ) * (α1 : ℂ))
    ((η : ℂ) * (kappa3S1 c2 : ℂ) * α3) (outOfPlaneFreq0 c2) (inPlaneFreq0 c2)
    (Complex.I * hyperbolicExp0 c2) φ2 φ1 φ3
  have hddz := hasDerivAt_deriv_ccos_sum3 (α2 : ℂ) ((η : ℂ) * (α1 : ℂ))
    ((η : ℂ) * (kappa3S1 c2 : ℂ) * α3) (outOfPlaneFreq0 c2) (inPlaneFreq0 c2)
    (Complex.I * hyperbolicExp0 c2) φ2 φ1 φ3
  refine ⟨⟨fun f ↦ (hasDerivAt_linearSolX c2 α1 α3 φ1 φ3 f).differentiableAt,
    fun f ↦ (hasDerivAt_linearSolY c2 α1 α3 φ1 φ3 f).differentiableAt,
    by rw [hz_eq]; exact fun f ↦ (hdz f).differentiableAt,
    fun f ↦ (hasDerivAt_deriv_linearSolX c2 α1 α3 φ1 φ3 f).differentiableAt,
    fun f ↦ (hasDerivAt_deriv_linearSolY c2 α1 α3 φ1 φ3 f).differentiableAt,
    by rw [hz_eq]; exact fun f ↦ (hddz f).differentiableAt⟩,
    linearSol_eq_x hc2 α1 α3 φ1 φ3, linearSol_eq_y hc2 α1 α3 φ1 φ3, fun f ↦ ?_⟩
  rw [hz_eq, (hddz f).deriv, modLinearS1X_def, linearSolX_def]
  have hν : (outOfPlaneFreq0 c2 : ℂ) ^ 2 = (c2 : ℂ) := by exact_mod_cast outOfPlaneFreq0_sq hc2
  have hk3 : ((c2 : ℂ) + (hyperbolicExp0 c2 : ℂ) ^ 2) * (kappa3S1 c2 : ℂ) = (d0000S1 c2 : ℂ) := by
    have hden : c2 + (hyperbolicExp0 c2) ^ 2 ≠ 0 := (c2_add_hyperbolicExp0_sq_pos hc2).ne'
    have hr : (c2 + (hyperbolicExp0 c2) ^ 2) * kappa3S1 c2 = d0000S1 c2 := by
      rw [kappa3S1_def, d0000S1_def, outOfPlaneFreq0_sq hc2]; field_simp [hden]
    exact_mod_cast hr
  have hd : (d0000S1 c2 : ℂ) = (c2 : ℂ) - (inPlaneFreq0 c2 : ℂ) ^ 2 := by
    rw [d0000S1_def]; push_cast; rw [hν]
  have hI : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  rw [hν]
  linear_combination
    (η : ℂ) * α3 * Complex.cos (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3) * hk3 -
    (η : ℂ) * (α1 : ℂ) * Complex.cos ((inPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ1) * hd -
    (η : ℂ) * (kappa3S1 c2 : ℂ) * α3 * (hyperbolicExp0 c2 : ℂ) ^ 2 *
      Complex.cos (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3) * hI

/-- The `S_2` (`y \to z`) modified linear ansatz solves `IsModifiedLinearSolY2Z` with
`\Delta = d_{0000} = (\nu_0^2 - \omega_0^2) / \kappa_1` for every `1 < c_2`. -/
theorem isModifiedLinearSolY2Z_modLinearY2Z {c2 : ℝ} (hc2 : 1 < c2) (α1 α2 : ℝ)
    (α3 φ1 φ2 φ3 : ℂ) (η : ℝ) :
    IsModifiedLinearSolY2Z c2 η (d0000Y2Z c2) (modLinearY2ZX c2 α1 α3 φ1 φ3)
      (modLinearY2ZY c2 α1 α3 φ1 φ3) (modLinearY2ZZ c2 α1 α2 α3 φ1 φ2 φ3 η) := by
  have hz_eq := funext (modLinearY2ZZ_def c2 α1 α2 α3 φ1 φ2 φ3 η)
  have hdz := hasDerivAt_csin_sum3 (α2 : ℂ) ((η : ℂ) * (α1 : ℂ))
    (Complex.I * (η : ℂ) * (kappa3Y2Z c2 : ℂ) * α3) (outOfPlaneFreq0 c2) (inPlaneFreq0 c2)
    (Complex.I * hyperbolicExp0 c2) φ2 φ1 φ3
  have hddz := hasDerivAt_deriv_csin_sum3 (α2 : ℂ) ((η : ℂ) * (α1 : ℂ))
    (Complex.I * (η : ℂ) * (kappa3Y2Z c2 : ℂ) * α3) (outOfPlaneFreq0 c2) (inPlaneFreq0 c2)
    (Complex.I * hyperbolicExp0 c2) φ2 φ1 φ3
  refine ⟨⟨fun f ↦ (hasDerivAt_linearSolX c2 α1 α3 φ1 φ3 f).differentiableAt,
    fun f ↦ (hasDerivAt_linearSolY c2 α1 α3 φ1 φ3 f).differentiableAt,
    by rw [hz_eq]; exact fun f ↦ (hdz f).differentiableAt,
    fun f ↦ (hasDerivAt_deriv_linearSolX c2 α1 α3 φ1 φ3 f).differentiableAt,
    fun f ↦ (hasDerivAt_deriv_linearSolY c2 α1 α3 φ1 φ3 f).differentiableAt,
    by rw [hz_eq]; exact fun f ↦ (hddz f).differentiableAt⟩,
    linearSol_eq_x hc2 α1 α3 φ1 φ3, linearSol_eq_y hc2 α1 α3 φ1 φ3, fun f ↦ ?_⟩
  rw [hz_eq, (hddz f).deriv, modLinearY2ZY_def, linearSolY_def]
  have hν : (outOfPlaneFreq0 c2 : ℂ) ^ 2 = (c2 : ℂ) := by exact_mod_cast outOfPlaneFreq0_sq hc2
  have hk1_ne : kappa1 c2 ≠ 0 := (kappa1_neg hc2).ne
  have hden : c2 + (hyperbolicExp0 c2) ^ 2 ≠ 0 := (c2_add_hyperbolicExp0_sq_pos hc2).ne'
  have hd : (d0000Y2Z c2 : ℂ) * (kappa1 c2 : ℂ) = (c2 : ℂ) - (inPlaneFreq0 c2 : ℂ) ^ 2 := by
    have hr : d0000Y2Z c2 * kappa1 c2 = c2 - (inPlaneFreq0 c2) ^ 2 := by
      rw [d0000Y2Z_def, outOfPlaneFreq0_sq hc2]; field_simp [hk1_ne]
    exact_mod_cast hr
  have hk3 : ((c2 : ℂ) + (hyperbolicExp0 c2 : ℂ) ^ 2) * (kappa3Y2Z c2 : ℂ) =
      (d0000Y2Z c2 : ℂ) * (kappa2 c2 : ℂ) := by
    have hr : (c2 + (hyperbolicExp0 c2) ^ 2) * kappa3Y2Z c2 = d0000Y2Z c2 * kappa2 c2 := by
      rw [kappa3Y2Z_def, d0000Y2Z_def, outOfPlaneFreq0_sq hc2]; field_simp [hk1_ne, hden]
    exact_mod_cast hr
  have hI : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  rw [hν]
  linear_combination
    Complex.I * (η : ℂ) * α3 *
      Complex.sin (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3) * hk3 -
    (η : ℂ) * (α1 : ℂ) * Complex.sin ((inPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ1) * hd -
    Complex.I * (η : ℂ) * (kappa3Y2Z c2 : ℂ) * α3 * (hyperbolicExp0 c2 : ℂ) ^ 2 *
      Complex.sin (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3) * hI

/-- The `S_2` (`z \to y`) modified linear ansatz solves `IsModifiedLinearSolZ2Y` with
`\Delta = d_{0000} = 1 / (2 \nu_0) - \nu_0 / 2` for every `1 < c_2`. -/
theorem isModifiedLinearSolZ2Y_modLinearZ2Y {c2 : ℝ} (hc2 : 1 < c2) (α1 α2 : ℝ)
    (α3 φ1 φ2 φ3 : ℂ) (η : ℝ) :
    IsModifiedLinearSolZ2Y c2 η (d0000Z2Y c2) (modLinearZ2YX c2 α1 α2 α3 φ1 φ2 φ3 η)
      (modLinearZ2YY c2 α1 α2 α3 φ1 φ2 φ3 η) (modLinearZ2YZ c2 α2 φ2) := by
  have hx_eq := funext (modLinearZ2YX_def c2 α1 α2 α3 φ1 φ2 φ3 η)
  have hy_eq := funext (modLinearZ2YY_def c2 α1 α2 α3 φ1 φ2 φ3 η)
  have hdx := hasDerivAt_ccos_sum3 (α1 : ℂ) ((η : ℂ) * (α2 : ℂ)) α3
    (inPlaneFreq0 c2) (outOfPlaneFreq0 c2) (Complex.I * hyperbolicExp0 c2) φ1 φ2 φ3
  have hddx := hasDerivAt_deriv_ccos_sum3 (α1 : ℂ) ((η : ℂ) * (α2 : ℂ)) α3
    (inPlaneFreq0 c2) (outOfPlaneFreq0 c2) (Complex.I * hyperbolicExp0 c2) φ1 φ2 φ3
  have hdy := hasDerivAt_csin_sum3 ((kappa1 c2 : ℂ) * (α1 : ℂ))
    ((η : ℂ) * (kappa3Z2Y c2 : ℂ) * (α2 : ℂ)) (Complex.I * (kappa2 c2 : ℂ) * α3)
    (inPlaneFreq0 c2) (outOfPlaneFreq0 c2) (Complex.I * hyperbolicExp0 c2) φ1 φ2 φ3
  have hddy := hasDerivAt_deriv_csin_sum3 ((kappa1 c2 : ℂ) * (α1 : ℂ))
    ((η : ℂ) * (kappa3Z2Y c2 : ℂ) * (α2 : ℂ)) (Complex.I * (kappa2 c2 : ℂ) * α3)
    (inPlaneFreq0 c2) (outOfPlaneFreq0 c2) (Complex.I * hyperbolicExp0 c2) φ1 φ2 φ3
  have hdz : ∀ f : ℝ, HasDerivAt (modLinearZ2YZ c2 α2 φ2)
      ((α2 : ℂ) * ((outOfPlaneFreq0 c2 : ℂ) *
        Complex.cos ((outOfPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ2))) f :=
    fun f ↦ (hasDerivAt_csin_affine (outOfPlaneFreq0 c2) φ2 f).const_mul (α2 : ℂ)
  have hddz : ∀ f : ℝ, HasDerivAt (deriv (modLinearZ2YZ c2 α2 φ2))
      ((α2 : ℂ) * (-((outOfPlaneFreq0 c2 : ℂ) ^ 2) *
        Complex.sin ((outOfPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ2))) f := fun f ↦ by
    rw [show deriv (modLinearZ2YZ c2 α2 φ2) = fun t : ℝ ↦ (α2 : ℂ) *
        ((outOfPlaneFreq0 c2 : ℂ) * Complex.cos ((outOfPlaneFreq0 c2 : ℂ) * (t : ℂ) + φ2)) from
      funext fun t ↦ (hdz t).deriv]
    exact (hasDerivAt_csin_affine_snd (outOfPlaneFreq0 c2) φ2 f).const_mul (α2 : ℂ)
  have hν : (outOfPlaneFreq0 c2 : ℂ) ^ 2 = (c2 : ℂ) := by exact_mod_cast outOfPlaneFreq0_sq hc2
  have hν_ne : outOfPlaneFreq0 c2 ≠ 0 := (outOfPlaneFreq0_pos hc2).ne'
  have hI : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
  refine ⟨⟨by rw [hx_eq]; exact fun f ↦ (hdx f).differentiableAt,
    by rw [hy_eq]; exact fun f ↦ (hdy f).differentiableAt,
    fun f ↦ (hdz f).differentiableAt,
    by rw [hx_eq]; exact fun f ↦ (hddx f).differentiableAt,
    by rw [hy_eq]; exact fun f ↦ (hddy f).differentiableAt,
    fun f ↦ (hddz f).differentiableAt⟩, fun f ↦ ?_, fun f ↦ ?_, fun f ↦ ?_⟩
  · rw [hx_eq, hy_eq, (hddx f).deriv, (hdy f).deriv]
    have hk1 : -((inPlaneFreq0 c2 : ℂ) ^ 2) - 2 * (inPlaneFreq0 c2 : ℂ) * (kappa1 c2 : ℂ) -
        (1 + 2 * (c2 : ℂ)) = 0 := by exact_mod_cast kappa1_rel1 hc2
    have hk2 : (hyperbolicExp0 c2 : ℂ) ^ 2 + 2 * (hyperbolicExp0 c2 : ℂ) * (kappa2 c2 : ℂ) -
        (1 + 2 * (c2 : ℂ)) = 0 := by exact_mod_cast kappa2_rel1 hc2
    have hk3x : -((outOfPlaneFreq0 c2 : ℂ) ^ 2) -
        2 * (kappa3Z2Y c2 : ℂ) * (outOfPlaneFreq0 c2 : ℂ) - (1 + 2 * (c2 : ℂ)) = 0 := by
      have hr : -((outOfPlaneFreq0 c2) ^ 2) - 2 * kappa3Z2Y c2 * outOfPlaneFreq0 c2 -
          (1 + 2 * c2) = 0 := by
        rw [kappa3Z2Y_def]
        have hsq : (outOfPlaneFreq0 c2) ^ 2 = c2 := outOfPlaneFreq0_sq hc2
        field_simp [hν_ne]; linarith
      exact_mod_cast hr
    linear_combination
      (α1 : ℂ) * Complex.cos ((inPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ1) * hk1 +
      (η : ℂ) * (α2 : ℂ) * Complex.cos ((outOfPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ2) * hk3x +
      α3 * Complex.cos (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3) * hk2 -
      α3 * (hyperbolicExp0 c2 : ℂ) ^ 2 *
        Complex.cos (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3) * hI -
      2 * α3 * (kappa2 c2 : ℂ) * (hyperbolicExp0 c2 : ℂ) *
        Complex.cos (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3) * hI
  · rw [hx_eq, hy_eq, (hddy f).deriv, (hdx f).deriv, modLinearZ2YZ_def]
    have hk1 : -((inPlaneFreq0 c2 : ℂ) ^ 2) * (kappa1 c2 : ℂ) - 2 * (inPlaneFreq0 c2 : ℂ) +
        ((c2 : ℂ) - 1) * (kappa1 c2 : ℂ) = 0 := by exact_mod_cast kappa1_rel2 hc2
    have hk2 : (hyperbolicExp0 c2 : ℂ) ^ 2 * (kappa2 c2 : ℂ) - 2 * (hyperbolicExp0 c2 : ℂ) +
        ((c2 : ℂ) - 1) * (kappa2 c2 : ℂ) = 0 := by exact_mod_cast kappa2_rel2 hc2
    have hk3y : -((outOfPlaneFreq0 c2 : ℂ) ^ 2) * (kappa3Z2Y c2 : ℂ) -
        2 * (outOfPlaneFreq0 c2 : ℂ) + ((c2 : ℂ) - 1) * (kappa3Z2Y c2 : ℂ) =
        (d0000Z2Y c2 : ℂ) := by
      have hr : -((outOfPlaneFreq0 c2) ^ 2) * kappa3Z2Y c2 - 2 * outOfPlaneFreq0 c2 +
          (c2 - 1) * kappa3Z2Y c2 = d0000Z2Y c2 := by
        rw [kappa3Z2Y_def, d0000Z2Y_def, outOfPlaneFreq0_sq hc2]; ring
      exact_mod_cast hr
    linear_combination
      (α1 : ℂ) * Complex.sin ((inPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ1) * hk1 +
      (η : ℂ) * (α2 : ℂ) * Complex.sin ((outOfPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ2) * hk3y +
      Complex.I * α3 * Complex.sin (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3) * hk2 -
      Complex.I * (kappa2 c2 : ℂ) * α3 * (hyperbolicExp0 c2 : ℂ) ^ 2 *
        Complex.sin (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3) * hI
  · rw [(hddz f).deriv, modLinearZ2YZ_def, hν]; ring

/-! ### Constraint recovery (`\eta \Delta = 0`) and symmetry-breaking classification -/

private lemma real_mul_eq_zero_of_complex {η Δ : ℝ} {v : ℂ} (hv : v ≠ 0)
    (h : (η : ℂ) * (Δ : ℂ) * v = 0) : η = 0 ∨ Δ = 0 := by
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hv) with hη | hΔ
  · exact Or.inl (by exact_mod_cast hη)
  · exact Or.inr (by exact_mod_cast hΔ)

/-- A solution of the `S_1` (`x \to z`) modified linear system with non-identically-zero driving
coordinate `x` solves the unmodified autonomous system iff `\eta = 0 \lor \Delta = 0`. -/
theorem isAutonomousLinearSol_of_modifiedS1_iff {c2 η Δ : ℝ} {x y z : ℝ → ℂ}
    (hmod : IsModifiedLinearSolS1 c2 η Δ x y z) (hx : ∃ f, x f ≠ 0) :
    IsAutonomousLinearSol c2 x y z ↔ η = 0 ∨ Δ = 0 := by
  refine ⟨fun haut ↦ ?_, fun h ↦ ⟨hmod.toIsTwiceDiffTraj, hmod.eq_x, hmod.eq_y, fun f ↦ ?_⟩⟩
  · obtain ⟨f, hxf⟩ := hx
    exact real_mul_eq_zero_of_complex hxf (by rw [← hmod.eq_z f, haut.eq_z f])
  · rw [hmod.eq_z f]; rcases h with rfl | rfl <;> simp

/-- A solution of the `S_2` (`y \to z`) modified linear system with non-identically-zero driving
coordinate `y` solves the unmodified autonomous system iff `\eta = 0 \lor \Delta = 0`. -/
theorem isAutonomousLinearSol_of_modifiedY2Z_iff {c2 η Δ : ℝ} {x y z : ℝ → ℂ}
    (hmod : IsModifiedLinearSolY2Z c2 η Δ x y z) (hy : ∃ f, y f ≠ 0) :
    IsAutonomousLinearSol c2 x y z ↔ η = 0 ∨ Δ = 0 := by
  refine ⟨fun haut ↦ ?_, fun h ↦ ⟨hmod.toIsTwiceDiffTraj, hmod.eq_x, hmod.eq_y, fun f ↦ ?_⟩⟩
  · obtain ⟨f, hyf⟩ := hy
    exact real_mul_eq_zero_of_complex hyf (by rw [← hmod.eq_z f, haut.eq_z f])
  · rw [hmod.eq_z f]; rcases h with rfl | rfl <;> simp

/-- A solution of the `S_2` (`z \to y`) modified linear system with non-identically-zero driving
coordinate `z` solves the unmodified autonomous system iff `\eta = 0 \lor \Delta = 0`. -/
theorem isAutonomousLinearSol_of_modifiedZ2Y_iff {c2 η Δ : ℝ} {x y z : ℝ → ℂ}
    (hmod : IsModifiedLinearSolZ2Y c2 η Δ x y z) (hz : ∃ f, z f ≠ 0) :
    IsAutonomousLinearSol c2 x y z ↔ η = 0 ∨ Δ = 0 := by
  refine ⟨fun haut ↦ ?_, fun h ↦ ⟨hmod.toIsTwiceDiffTraj, hmod.eq_x, fun f ↦ ?_, hmod.eq_z⟩⟩
  · obtain ⟨f, hzf⟩ := hz
    exact real_mul_eq_zero_of_complex hzf (by rw [← hmod.eq_y f, haut.eq_y f])
  · rw [hmod.eq_y f]; rcases h with rfl | rfl <;> simp

/-- Action of reflection symmetry `S_1 : (x, y, z) \mapsto (x, y, -z)` on a complex trajectory. -/
def symS1Traj (x y z : ℝ → ℂ) : (ℝ → ℂ) × (ℝ → ℂ) × (ℝ → ℂ) := (x, y, fun f ↦ -z f)

@[simp]
theorem symS1Traj_apply (x y z : ℝ → ℂ) : symS1Traj x y z = (x, y, fun f ↦ -z f) := by rfl

/-- Action of time-reversal reflection `S_2 : (x(f), y(f), z(f)) \mapsto (x(-f), -y(-f), z(-f))`
on a complex trajectory. -/
def symS2Traj (x y z : ℝ → ℂ) : (ℝ → ℂ) × (ℝ → ℂ) × (ℝ → ℂ) :=
  (fun f ↦ x (-f), fun f ↦ -y (-f), fun f ↦ z (-f))

@[simp]
theorem symS2Traj_apply (x y z : ℝ → ℂ) :
    symS2Traj x y z = (fun f ↦ x (-f), fun f ↦ -y (-f), fun f ↦ z (-f)) := by rfl

/-- Action of composed reflection `S_3 = S_1 \circ S_2` on a complex trajectory. -/
def symS3Traj (x y z : ℝ → ℂ) : (ℝ → ℂ) × (ℝ → ℂ) × (ℝ → ℂ) :=
  (fun f ↦ x (-f), fun f ↦ -y (-f), fun f ↦ -z (-f))

@[simp]
theorem symS3Traj_apply (x y z : ℝ → ℂ) :
    symS3Traj x y z = (fun f ↦ x (-f), fun f ↦ -y (-f), fun f ↦ -z (-f)) := by rfl

/-- Invariance of a complex trajectory under reflection `S_1`. -/
def IsSymS1Traj (x y z : ℝ → ℂ) : Prop := symS1Traj x y z = (x, y, z)

@[simp]
theorem isSymS1Traj_iff (x y z : ℝ → ℂ) : IsSymS1Traj x y z ↔ ∀ f, z f = 0 := by
  simp only [IsSymS1Traj, symS1Traj_apply, Prod.mk.injEq, true_and, funext_iff]
  refine ⟨fun h f ↦ ?_, fun h f ↦ by rw [h f, neg_zero]⟩
  exact (mul_eq_zero.mp (by linear_combination -(h f) : (2 : ℂ) * z f = 0)).resolve_left
    (by norm_num)

/-- Invariance of a complex trajectory under time-reversal reflection `S_2`. -/
def IsSymS2Traj (x y z : ℝ → ℂ) : Prop := symS2Traj x y z = (x, y, z)

@[simp]
theorem isSymS2Traj_iff (x y z : ℝ → ℂ) :
    IsSymS2Traj x y z ↔ (∀ f, x (-f) = x f) ∧ (∀ f, -y (-f) = y f) ∧ (∀ f, z (-f) = z f) := by
  simp [IsSymS2Traj, symS2Traj_apply, funext_iff]

/-- Invariance of a complex trajectory under composed reflection `S_3 = S_1 \circ S_2`. -/
def IsSymS3Traj (x y z : ℝ → ℂ) : Prop := symS3Traj x y z = (x, y, z)

@[simp]
theorem isSymS3Traj_iff (x y z : ℝ → ℂ) :
    IsSymS3Traj x y z ↔ (∀ f, x (-f) = x f) ∧ (∀ f, -y (-f) = y f) ∧ (∀ f, -z (-f) = z f) := by
  simp [IsSymS3Traj, symS3Traj_apply, funext_iff]

private lemma eq_zero_of_mul_ccos_eq_zero {A a φ : ℂ} (ha : a ≠ 0)
    (h : ∀ f : ℝ, A * Complex.cos (a * (f : ℂ) + φ) = 0) : A = 0 := by
  have hcos : A * Complex.cos φ = 0 := by simpa using h 0
  have hd : deriv (fun t : ℝ ↦ A * Complex.cos (a * (t : ℂ) + φ)) 0 = 0 := by
    rw [show (fun t : ℝ ↦ A * Complex.cos (a * (t : ℂ) + φ)) = fun _ ↦ 0 from funext h,
      deriv_const]
  rw [((hasDerivAt_ccos_affine a φ 0).const_mul A).deriv] at hd
  have hmul : -a * (A * Complex.sin φ) = 0 := by simpa [mul_left_comm, mul_comm] using hd
  have hsin : A * Complex.sin φ = 0 := (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr ha)
  have hsq : A * A = 0 := by
    calc A * A = A ^ 2 * (Complex.cos φ ^ 2 + Complex.sin φ ^ 2) := by
          rw [Complex.cos_sq_add_sin_sq, mul_one, sq]
      _ = (A * Complex.cos φ) ^ 2 + (A * Complex.sin φ) ^ 2 := by ring
      _ = 0 := by rw [hcos, hsin]; norm_num
  exact mul_self_eq_zero.mp hsq

private lemma eq_zero_of_ccos_comb_eq_zero {A B a b φ1 φ3 : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 ≠ b ^ 2)
    (h : ∀ f : ℝ, A * Complex.cos (a * (f : ℂ) + φ1) + B * Complex.cos (b * (f : ℂ) + φ3) = 0) :
    A = 0 ∧ B = 0 := by
  set g : ℝ → ℂ := fun t ↦ A * Complex.cos (a * (t : ℂ) + φ1) + B * Complex.cos (b * (t : ℂ) + φ3)
  have hg0 : g = fun _ ↦ 0 := funext h
  have hd1 : deriv g = fun t : ℝ ↦
      A * (-a * Complex.sin (a * (t : ℂ) + φ1)) + B * (-b * Complex.sin (b * (t : ℂ) + φ3)) :=
    funext fun t ↦ (((hasDerivAt_ccos_affine a φ1 t).const_mul A).add
      ((hasDerivAt_ccos_affine b φ3 t).const_mul B)).deriv
  have hd2 : ∀ f : ℝ, deriv (deriv g) f =
      -(a ^ 2) * (A * Complex.cos (a * (f : ℂ) + φ1)) -
        (b ^ 2) * (B * Complex.cos (b * (f : ℂ) + φ3)) := fun f ↦ by
    have hhas : HasDerivAt (deriv g) (A * (-(a ^ 2) * Complex.cos (a * (f : ℂ) + φ1)) +
        B * (-(b ^ 2) * Complex.cos (b * (f : ℂ) + φ3))) f := by
      rw [hd1]
      exact ((hasDerivAt_ccos_affine_snd a φ1 f).const_mul A).add
        ((hasDerivAt_ccos_affine_snd b φ3 f).const_mul B)
    rw [hhas.deriv]; ring
  have hdd0 : ∀ f : ℝ, deriv (deriv g) f = 0 := fun f ↦ by
    rw [show deriv g = fun _ ↦ 0 from funext fun _ ↦ by rw [hg0, deriv_const], deriv_const]
  have hB : ∀ f : ℝ, B * Complex.cos (b * (f : ℂ) + φ3) = 0 := fun f ↦
    (mul_eq_zero.mp (by linear_combination (a ^ 2) * h f + (hd2 f).symm.trans (hdd0 f) :
      (a ^ 2 - b ^ 2) * (B * Complex.cos (b * (f : ℂ) + φ3)) = 0)).resolve_left
      (sub_ne_zero.mpr hab)
  have hB0 : B = 0 := eq_zero_of_mul_ccos_eq_zero hb hB
  exact ⟨eq_zero_of_mul_ccos_eq_zero ha fun f ↦ by simpa [hB0] using h f, hB0⟩

private lemma eq_zero_of_csin_comb_eq_zero {A B a b φ1 φ3 : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 ≠ b ^ 2)
    (h : ∀ f : ℝ, A * Complex.sin (a * (f : ℂ) + φ1) + B * Complex.sin (b * (f : ℂ) + φ3) = 0) :
    A = 0 ∧ B = 0 := by
  have hcos : ∀ f : ℝ, A * Complex.cos (a * (f : ℂ) + (φ1 - (Real.pi : ℂ) / 2)) +
      B * Complex.cos (b * (f : ℂ) + (φ3 - (Real.pi : ℂ) / 2)) = 0 := fun f ↦ by
    have h1 : Complex.cos (a * (f : ℂ) + (φ1 - (Real.pi : ℂ) / 2)) =
        Complex.sin (a * (f : ℂ) + φ1) := by
      rw [← add_sub_assoc, Complex.cos_sub_pi_div_two]
    have h2 : Complex.cos (b * (f : ℂ) + (φ3 - (Real.pi : ℂ) / 2)) =
        Complex.sin (b * (f : ℂ) + φ3) := by
      rw [← add_sub_assoc, Complex.cos_sub_pi_div_two]
    rw [h1, h2]; exact h f
  exact eq_zero_of_ccos_comb_eq_zero ha hb hab hcos

private lemma inPlaneFreq0_sq_ne_I_hyperbolicExp0_sq {c2 : ℝ} (hc2 : 1 < c2) :
    (inPlaneFreq0 c2 : ℂ) ^ 2 ≠ (Complex.I * (hyperbolicExp0 c2 : ℂ)) ^ 2 := by
  rw [mul_pow, Complex.I_sq, neg_one_mul]
  intro h
  have hsum : ((inPlaneFreq0 c2) ^ 2 + (hyperbolicExp0 c2) ^ 2 : ℝ) = 0 := by
    have hcast : (((inPlaneFreq0 c2) ^ 2 + (hyperbolicExp0 c2) ^ 2 : ℝ) : ℂ) = 0 := by
      push_cast; linear_combination h
    exact_mod_cast hcast
  linarith [inPlaneFreq0_sq_add_hyperbolicExp0_sq hc2, sqrt_freqDiscrim_pos hc2]

/-- For the `S_1` (`x \to z`) modified linear solution initialized from a non-trivial planar
orbit (`\alpha_2 = 0`, `\alpha_1 \neq 0 \lor \alpha_3 \neq 0`), `S_1` reflection symmetry is
preserved iff `\eta = 0` (and broken iff `\eta \neq 0`). -/
theorem isSymS1Traj_modLinearS1_iff {c2 : ℝ} (hc2 : 1 < c2) {α1 : ℝ} {α3 φ1 φ2 φ3 : ℂ}
    {η : ℝ} (hamp : (α1 : ℂ) ≠ 0 ∨ α3 ≠ 0) :
    IsSymS1Traj (modLinearS1X c2 α1 α3 φ1 φ3) (modLinearS1Y c2 α1 α3 φ1 φ3)
      (modLinearS1Z c2 α1 0 α3 φ1 φ2 φ3 η) ↔ η = 0 := by
  rw [isSymS1Traj_iff]
  refine ⟨fun hz ↦ ?_, by rintro rfl f; simp [modLinearS1Z_def]⟩
  have hcomb : ∀ f : ℝ, ((η : ℂ) * (α1 : ℂ)) *
      Complex.cos ((inPlaneFreq0 c2 : ℂ) * (f : ℂ) + φ1) +
      ((η : ℂ) * (kappa3S1 c2 : ℂ) * α3) *
      Complex.cos (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + φ3) = 0 := fun f ↦ by
    simpa [modLinearS1Z_def] using hz f
  have hω : (inPlaneFreq0 c2 : ℂ) ≠ 0 := by exact_mod_cast (inPlaneFreq0_pos hc2).ne'
  have hlam : Complex.I * (hyperbolicExp0 c2 : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (by exact_mod_cast (hyperbolicExp0_pos hc2).ne')
  obtain ⟨h1, h3⟩ := eq_zero_of_ccos_comb_eq_zero hω hlam
    (inPlaneFreq0_sq_ne_I_hyperbolicExp0_sq hc2) hcomb
  rcases hamp with hα1 | hα3
  · exact_mod_cast (mul_eq_zero.mp h1).resolve_right hα1
  · have hk3 : (kappa3S1 c2 : ℂ) ≠ 0 := by exact_mod_cast (kappa3S1_neg hc2).ne
    exact_mod_cast (mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hα3)).resolve_right hk3

/-- Reversing the sign `\eta \mapsto -\eta` in the `S_1` (`x \to z`) modified linear solution
at `\alpha_2 = 0` exchanges the northern and southern branches via reflection `S_1`. -/
theorem symS1Traj_modLinearS1_neg_eta (c2 α1 : ℝ) (α3 φ1 φ2 φ3 : ℂ) (η : ℝ) :
    symS1Traj (modLinearS1X c2 α1 α3 φ1 φ3) (modLinearS1Y c2 α1 α3 φ1 φ3)
      (modLinearS1Z c2 α1 0 α3 φ1 φ2 φ3 η) =
      (modLinearS1X c2 α1 α3 φ1 φ3, modLinearS1Y c2 α1 α3 φ1 φ3,
        modLinearS1Z c2 α1 0 α3 φ1 φ2 φ3 (-η)) := by
  simp only [symS1Traj_apply, Prod.mk.injEq, true_and]
  ext f; simp [modLinearS1Z_def]; ring

/-- At zero initial phases `\varphi_1 = \varphi_2 = \varphi_3 = 0`, the `S_1` (`x \to z`)
modified linear solution preserves `S_2` time-reversal symmetry for all `\eta`. -/
theorem isSymS2Traj_modLinearS1 (c2 α1 α2 : ℝ) (α3 : ℂ) (η : ℝ) :
    IsSymS2Traj (modLinearS1X c2 α1 α3 0 0) (modLinearS1Y c2 α1 α3 0 0)
      (modLinearS1Z c2 α1 α2 α3 0 0 0 η) := by
  rw [isSymS2Traj_iff]
  refine ⟨?_, ?_, ?_⟩ <;> intro f
  · simp [modLinearS1X_def, linearSolX_def, Complex.cos_neg]
  · simp [modLinearS1Y_def, linearSolY_def, Complex.sin_neg]; ring
  · simp [modLinearS1Z_def, Complex.cos_neg]

/-- For the `S_2` (`y \to z`) modified linear solution at `S_2`-symmetric base phases
`\varphi_1 = 0, \varphi_2 = \pi / 2, \varphi_3 = 0` and non-trivial in-plane/hyperbolic amplitude,
`S_2` time-reversal symmetry is preserved iff `\eta = 0` (and broken iff `\eta \neq 0`). -/
theorem isSymS2Traj_modLinearY2Z_iff {c2 : ℝ} (hc2 : 1 < c2) {α1 α2 : ℝ} {α3 : ℂ} {η : ℝ}
    (hamp : (α1 : ℂ) ≠ 0 ∨ α3 ≠ 0) :
    IsSymS2Traj (modLinearY2ZX c2 α1 α3 0 0) (modLinearY2ZY c2 α1 α3 0 0)
      (modLinearY2ZZ c2 α1 α2 α3 0 ((Real.pi : ℂ) / 2) 0 η) ↔ η = 0 := by
  rw [isSymS2Traj_iff]
  constructor
  · rintro ⟨_, _, hz⟩
    have hcomb : ∀ f : ℝ, ((η : ℂ) * (α1 : ℂ)) *
        Complex.sin ((inPlaneFreq0 c2 : ℂ) * (f : ℂ) + 0) +
        (Complex.I * (η : ℂ) * (kappa3Y2Z c2 : ℂ) * α3) *
        Complex.sin (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ) + 0) = 0 := fun f ↦ by
      have hf := hz f
      simp only [modLinearY2ZZ_def, Complex.ofReal_neg, mul_neg, add_zero, Complex.sin_neg,
        Complex.sin_add_pi_div_two, Complex.cos_neg] at hf
      have h2 : (2 : ℂ) * ((η : ℂ) * (α1 : ℂ) * Complex.sin ((inPlaneFreq0 c2 : ℂ) * (f : ℂ)) +
          Complex.I * (η : ℂ) * (kappa3Y2Z c2 : ℂ) * α3 *
            Complex.sin (Complex.I * (hyperbolicExp0 c2 : ℂ) * (f : ℂ))) = 0 := by
        linear_combination -hf
      simpa [add_zero] using (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hω : (inPlaneFreq0 c2 : ℂ) ≠ 0 := by exact_mod_cast (inPlaneFreq0_pos hc2).ne'
    have hlam : Complex.I * (hyperbolicExp0 c2 : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (by exact_mod_cast (hyperbolicExp0_pos hc2).ne')
    obtain ⟨h1, h3⟩ := eq_zero_of_csin_comb_eq_zero hω hlam
      (inPlaneFreq0_sq_ne_I_hyperbolicExp0_sq hc2) hcomb
    rcases hamp with hα1 | hα3
    · exact_mod_cast (mul_eq_zero.mp h1).resolve_right hα1
    · have hk3 : (kappa3Y2Z c2 : ℂ) ≠ 0 := by exact_mod_cast (kappa3Y2Z_pos hc2).ne'
      have hIη : Complex.I * (η : ℂ) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp h3).resolve_right hα3)).resolve_right hk3
      exact_mod_cast (mul_eq_zero.mp hIη).resolve_left Complex.I_ne_zero
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩ <;> intro f
    · simp [modLinearY2ZX_def, linearSolX_def, Complex.cos_neg]
    · simp [modLinearY2ZY_def, linearSolY_def, Complex.sin_neg]; ring
    · simp [modLinearY2ZZ_def, Complex.sin_add_pi_div_two, Complex.cos_neg]

/-- Planar (`\alpha_2 = 0`) version of `S_2` symmetry breaking for the `y \to z` coupling
modification, valid for arbitrary `\varphi_2`. -/
theorem isSymS2Traj_modLinearY2Z_planar_iff {c2 : ℝ} (hc2 : 1 < c2) {α1 : ℝ} {α3 φ2 : ℂ}
    {η : ℝ} (hamp : (α1 : ℂ) ≠ 0 ∨ α3 ≠ 0) :
    IsSymS2Traj (modLinearY2ZX c2 α1 α3 0 0) (modLinearY2ZY c2 α1 α3 0 0)
      (modLinearY2ZZ c2 α1 0 α3 0 φ2 0 η) ↔ η = 0 := by
  have hfun : modLinearY2ZZ c2 α1 0 α3 0 φ2 0 η =
      modLinearY2ZZ c2 α1 0 α3 0 ((Real.pi : ℂ) / 2) 0 η := by ext f; simp [modLinearY2ZZ_def]
  rw [hfun]; exact isSymS2Traj_modLinearY2Z_iff hc2 hamp

/-- At `\alpha_2 = 0`, reversing `\eta \mapsto -\eta` in the `y \to z` modified linear solution
exchanges the two bifurcated axial branches via reflection `S_1` across the `(x, y)` plane. -/
theorem symS1Traj_modLinearY2Z_neg_eta (c2 α1 : ℝ) (α3 φ1 φ2 φ3 : ℂ) (η : ℝ) :
    symS1Traj (modLinearY2ZX c2 α1 α3 φ1 φ3) (modLinearY2ZY c2 α1 α3 φ1 φ3)
      (modLinearY2ZZ c2 α1 0 α3 φ1 φ2 φ3 η) =
      (modLinearY2ZX c2 α1 α3 φ1 φ3, modLinearY2ZY c2 α1 α3 φ1 φ3,
        modLinearY2ZZ c2 α1 0 α3 φ1 φ2 φ3 (-η)) := by
  simp only [symS1Traj_apply, Prod.mk.injEq, true_and]
  ext f; simp [modLinearY2ZZ_def]; ring

/-- At `S_2`-symmetric base phases `\varphi_1 = 0, \varphi_2 = \pi / 2, \varphi_3 = 0`,
time-reversal reflection `S_2` exchanges the `+\eta` and `-\eta` branches of `y \to z`. -/
theorem symS2Traj_modLinearY2Z_neg_eta (c2 α1 α2 : ℝ) (α3 : ℂ) (η : ℝ) :
    symS2Traj (modLinearY2ZX c2 α1 α3 0 0) (modLinearY2ZY c2 α1 α3 0 0)
      (modLinearY2ZZ c2 α1 α2 α3 0 ((Real.pi : ℂ) / 2) 0 η) =
      (modLinearY2ZX c2 α1 α3 0 0, modLinearY2ZY c2 α1 α3 0 0,
        modLinearY2ZZ c2 α1 α2 α3 0 ((Real.pi : ℂ) / 2) 0 (-η)) := by
  simp only [symS2Traj_apply, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ext f
  · simp [modLinearY2ZX_def, linearSolX_def, Complex.cos_neg]
  · simp [modLinearY2ZY_def, linearSolY_def, Complex.sin_neg]; ring
  · simp only [modLinearY2ZZ_def, Complex.ofReal_neg, mul_neg, add_zero, Complex.sin_neg,
      Complex.sin_add_pi_div_two, Complex.cos_neg]; ring

/-- At `\alpha_2 = 0` and `\varphi_1 = \varphi_3 = 0`, the `y \to z` modified linear solution
preserves the composed symmetry `S_3 = S_1 \circ S_2` for all `\eta`. -/
theorem isSymS3Traj_modLinearY2Z_planar (c2 α1 : ℝ) (α3 φ2 : ℂ) (η : ℝ) :
    IsSymS3Traj (modLinearY2ZX c2 α1 α3 0 0) (modLinearY2ZY c2 α1 α3 0 0)
      (modLinearY2ZZ c2 α1 0 α3 0 φ2 0 η) := by
  rw [isSymS3Traj_iff]
  refine ⟨?_, ?_, ?_⟩ <;> intro f
  · simp [modLinearY2ZX_def, linearSolX_def, Complex.cos_neg]
  · simp [modLinearY2ZY_def, linearSolY_def, Complex.sin_neg]; ring
  · simp [modLinearY2ZZ_def, Complex.sin_neg]; ring

/-- For the `S_2` (`z \to y`) modified linear solution at `S_2`-symmetric base phases
`\varphi_1 = 0, \varphi_2 = \pi / 2, \varphi_3 = 0` and non-zero vertical amplitude `\alpha_2`,
`S_2` time-reversal symmetry is preserved iff `\eta = 0` (and broken iff `\eta \neq 0`). -/
theorem isSymS2Traj_modLinearZ2Y_iff {c2 : ℝ} (hc2 : 1 < c2) {α1 α2 : ℝ} {α3 : ℂ} {η : ℝ}
    (hα2 : α2 ≠ 0) :
    IsSymS2Traj (modLinearZ2YX c2 α1 α2 α3 0 ((Real.pi : ℂ) / 2) 0 η)
      (modLinearZ2YY c2 α1 α2 α3 0 ((Real.pi : ℂ) / 2) 0 η)
      (modLinearZ2YZ c2 α2 ((Real.pi : ℂ) / 2)) ↔ η = 0 := by
  rw [isSymS2Traj_iff]
  constructor
  · rintro ⟨_, hy, _⟩
    have h0 := hy 0
    simp only [modLinearZ2YY_def, neg_zero, Complex.ofReal_zero, mul_zero, zero_add,
      Complex.sin_zero, Complex.sin_pi_div_two, mul_one, add_zero] at h0
    have h2 : (2 : ℂ) * ((η : ℂ) * (kappa3Z2Y c2 : ℂ) * (α2 : ℂ)) = 0 := by
      linear_combination -h0
    have hprod : (η : ℂ) * (kappa3Z2Y c2 : ℂ) * (α2 : ℂ) = 0 :=
      (mul_eq_zero.mp h2).resolve_left (by norm_num)
    have hk3 : (kappa3Z2Y c2 : ℂ) ≠ 0 := by exact_mod_cast (kappa3Z2Y_neg hc2).ne
    have hα2c : (α2 : ℂ) ≠ 0 := by exact_mod_cast hα2
    exact_mod_cast (mul_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hα2c)).resolve_right hk3
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩ <;> intro f
    · simp [modLinearZ2YX_def, Complex.cos_neg]
    · simp [modLinearZ2YY_def, Complex.sin_neg]; ring
    · simp [modLinearZ2YZ_def, Complex.sin_add_pi_div_two, Complex.cos_neg]

/-- At `S_2`-symmetric base phases `\varphi_1 = 0, \varphi_2 = \pi / 2, \varphi_3 = 0`,
time-reversal reflection `S_2` exchanges the `+\eta` and `-\eta` branches of `z \to y`. -/
theorem symS2Traj_modLinearZ2Y_neg_eta (c2 α1 α2 : ℝ) (α3 : ℂ) (η : ℝ) :
    symS2Traj (modLinearZ2YX c2 α1 α2 α3 0 ((Real.pi : ℂ) / 2) 0 η)
      (modLinearZ2YY c2 α1 α2 α3 0 ((Real.pi : ℂ) / 2) 0 η)
      (modLinearZ2YZ c2 α2 ((Real.pi : ℂ) / 2)) =
      (modLinearZ2YX c2 α1 α2 α3 0 ((Real.pi : ℂ) / 2) 0 (-η),
        modLinearZ2YY c2 α1 α2 α3 0 ((Real.pi : ℂ) / 2) 0 (-η),
        modLinearZ2YZ c2 α2 ((Real.pi : ℂ) / 2)) := by
  simp only [symS2Traj_apply, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ext f
  · simp only [modLinearZ2YX_def, Complex.ofReal_neg, mul_neg, add_zero, Complex.cos_neg,
      Complex.cos_add_pi_div_two, Complex.sin_neg]; ring
  · simp only [modLinearZ2YY_def, Complex.ofReal_neg, mul_neg, add_zero, Complex.sin_neg,
      Complex.sin_add_pi_div_two, Complex.cos_neg]; ring
  · simp [modLinearZ2YZ_def, Complex.sin_add_pi_div_two, Complex.cos_neg]

end Papers.arxiv_2503_17838
