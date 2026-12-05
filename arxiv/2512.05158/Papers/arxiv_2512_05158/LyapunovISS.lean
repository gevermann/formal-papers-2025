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

public import Papers.arxiv_2512_05158.Formulation

import PaperLib.Analysis.ODE.LogarithmicNorm
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Lyapunov Stability, Sector Bounds, and Coupled Fast-Weight Input-to-State Stability

This module formalizes in Lean with standard axioms the quartic Mexican-hat Lyapunov stability
analysis, Lipschitz sector and Young bounds, global practical input-to-state stability (ISS),
shifted ring-attractor convergence, and coupled fast-weight trace ISS from Byung Gyu Chae,
*"Continuous-Time Homeostatic Dynamics for Reentrant Inference Models"* (`arXiv:2512.05158v1`).

## Main declarations

* `Papers.arxiv_2512_05158.lyapunovVRadius`, `Papers.arxiv_2512_05158.lyapunovV`,
  `Papers.arxiv_2512_05158.lyapunovV_eq_zero_iff`,
  `Papers.arxiv_2512_05158.lyapunovV_lt_zero_val`,
  `Papers.arxiv_2512_05158.norm_sq_le_one_add_two_sqrt_lyapunovV`: quartic Mexican-hat Lyapunov
  potentials, zero-locus characterization, interior well geometry, and radial coercivity.
* `Papers.arxiv_2512_05158.lyapunovGradRadius`, `Papers.arxiv_2512_05158.lyapunovGrad`,
  `Papers.arxiv_2512_05158.hasFDerivAt_lyapunovV`,
  `Papers.arxiv_2512_05158.homeostaticField_eq_neg_smul_lyapunovGrad`: Fréchet derivative of `V`
  and exact proportionality of the homeostatic vector field to `∇V`.
* `Papers.arxiv_2512_05158.hasDerivAt_lyapunovV_comp`,
  `Papers.arxiv_2512_05158.lyapunovDeriv`, `Papers.arxiv_2512_05158.lyapunovDeriv_eq_decomp`,
  `Papers.arxiv_2512_05158.leak_lyapunov_le_neg_sq_iff`,
  `Papers.arxiv_2512_05158.homeostatic_lyapunov_nonpos`,
  `Papers.arxiv_2512_05158.homeostatic_lyapunov_le_of_one_le`: trajectory chain rule, full FHRN
  Lyapunov derivative decomposition, iff characterization of the leak bound, and homeostatic
  damping.
* `Papers.arxiv_2512_05158.IsLipschitzSectorBounded`,
  `Papers.arxiv_2512_05158.IsLipschitzSectorBounded.abs_inner_le`,
  `Papers.arxiv_2512_05158.IsLipschitzSectorBounded.abs_inner_le_of_norm_le`,
  `Papers.arxiv_2512_05158.abs_mul_inner_le_young_of_linear_inner`,
  `Papers.arxiv_2512_05158.abs_mul_inner_le_young_of_bounded_drive`: Lipschitz sector bounds and
  quadratic Young inequalities.
* `Papers.arxiv_2512_05158.lyapunovDeriv_supercritical_le`,
  `Papers.arxiv_2512_05158.errata_lyapunov_subcritical_counterexample`,
  `Papers.arxiv_2512_05158.lyapunovDeriv_global_practical_iss`,
  `Papers.arxiv_2512_05158.lyapunovV_global_iss_trajectory_bound`,
  `Papers.arxiv_2512_05158.tendsto_norm_intrinsicRingRadius_of_autonomous_skew`,
  `Papers.arxiv_2512_05158.tendsto_norm_one_of_autonomous_id_add_skew`: supercritical combined
  Lyapunov inequality, subcritical counterexample, unconditional global practical ISS, and exact
  radial convergence onto the shifted and unit ring manifolds.
* `Papers.arxiv_2512_05158.fastWeightField`, `Papers.arxiv_2512_05158.IsFastWeightSolution`,
  `Papers.arxiv_2512_05158.IsFastWeightSolutionFrom`,
  `Papers.arxiv_2512_05158.fastWeight_norm_iss_bound`,
  `Papers.arxiv_2512_05158.coupled_fhrn_global_iss`,
  `Papers.arxiv_2512_05158.coupled_fhrn_iss_planar_witness`: fast-weight trace ODE on general
  normed spaces, exponential fast-weight ISS bound, unconditional coupled `(y, A)` global ISS, and
  planar Euclidean/matrix witness.

## Source correspondence

* Section 2.3, Eq. (13) `\label{eq:lyapunov_def}`, line 295, Fig. 3(a), and Appendix A, Eq. (S2)
  (`arXivpaper_Chae.tex`, lines 270–297, 366–388, 647–651): `lyapunovVRadius`, `lyapunovV`,
  `lyapunovV_eq_zero_iff`, `lyapunovV_lt_zero_val`, `norm_sq_le_one_add_two_sqrt_lyapunovV`,
  `lyapunovGrad`, `hasFDerivAt_lyapunovV`, `homeostaticField_eq_neg_smul_lyapunovGrad`.
* Section 2.3, Eqs. (14)–(15) `\label{eq:v_dot}` and Appendix A (i)–(ii), (iv), Eqs. (S3)–(S6),
  (S11)–(S14) (`arXivpaper_Chae.tex`, lines 276–287, 653–696, 770–815):
  `hasDerivAt_lyapunovV_comp`, `hasDerivWithinAt_lyapunovV_comp`, `lyapunovDeriv`,
  `lyapunovDeriv_eq_decomp`, `leak_lyapunov_term`, `leak_lyapunov_sub_neg_sq`,
  `leak_lyapunov_le_neg_sq_iff`, `homeostatic_lyapunov_term`, `homeostatic_lyapunov_nonpos`,
  `homeostatic_lyapunov_le_of_one_le`.
* Section 2.3, Eq. (16) `\label{eq:bounded_drive}` and Appendix A (iii), Eqs. (S7)–(S10)
  `\label{eq:lipschitz_f}`,
  `\label{eq:young_final_bound}` (`arXivpaper_Chae.tex`, lines 288–294, 698–767):
  `IsLipschitzSectorBounded`, `IsLipschitzSectorBounded.norm_apply_le`,
  `IsLipschitzSectorBounded.abs_inner_le`, `IsLipschitzSectorBounded.abs_inner_le_of_norm_le`,
  `abs_mul_inner_le_young_of_linear_inner`, `abs_mul_inner_le_young_of_bounded_drive`,
  `abs_mul_inner_le_young_of_skew_reentry`.
* Section 2.3, Eq. (17) `\label{eq:iss_bound}` and Appendix A (v), Eq. (S15)
  `\label{eq:combined_lyapunov}` (`arXivpaper_Chae.tex`, lines 298–313, 817–852):
  `lyapunovDeriv_supercritical_le`, `contraction_rate_pos_iff`,
  `errata_lyapunov_subcritical_counterexample`, `lyapunovDeriv_global_practical_iss`,
  `lyapunovV_global_iss_trajectory_bound`, `tendsto_norm_intrinsicRingRadius_of_autonomous_skew`,
  `tendsto_norm_one_of_autonomous_id_add_skew`.
* Appendix A (vi), Eqs. (S1) and (S16) (`arXivpaper_Chae.tex`, lines 636–645, 854–864):
  `fastWeightField`, `IsFastWeightSolution`, `IsFastWeightSolutionFrom`,
  `fastWeight_norm_iss_bound`, `coupled_fhrn_global_iss`, `coupled_fhrn_iss_planar_witness`.

## Formalization Notes

* In `arXiv:2512.05158v1`, Appendix A (ii) Eq. (S6) (`arXivpaper_Chae.tex`, lines 683–690) asserts
  `-(‖y‖² - 1) ‖y‖² ≤ -(‖y‖² - 1)²` by noting `‖y‖² ≥ 1` when `‖y‖² - 1 > 0`, and Section 2.3
  Eq. (17) (`lines 299–305`) together with Appendix A (v) Eq. (S15) (`lines 828–851`) apply this
  bound globally without restricting to `‖y‖ ≥ 1`. Since
  `-(‖y‖² - 1) ‖y‖² - (-(‖y‖² - 1)²) = 1 - ‖y‖²` (`leak_lyapunov_sub_neg_sq`), Eq. (S6) holds iff
  `1 ≤ ‖y‖` (`leak_lyapunov_le_neg_sq_iff`). For `κ = 2`, `f = 0`, `A = 0`, `x = 0` at
  `‖y₀‖ = √3 / 2 < 1`, `V̇(y₀) = +3 / 32 > 0` (`errata_lyapunov_subcritical_counterexample`),
  refuting `V̇(y) ≤ -c (‖y‖² - 1)²` for every `c > 0`, and at `y = 0`, `V̇(0) = 0 > -3`. Moreover,
  Appendix A (iii) lines 738–762 assume `‖y‖ ≤ R` when passing to Eq. (S10). Eq. (S15) holds
  verbatim on `1 ≤ ‖y‖` (`lyapunovDeriv_supercritical_le`), unconditional global practical ISS
  holds on all of `Y` without assuming `‖y‖ ≤ R` (`lyapunovDeriv_global_practical_iss`,
  `lyapunovV_global_iss_trajectory_bound`), and nonzero skew-reentrant trajectories converge
  radially to `intrinsicRingRadius κ = √(1 - 1 / κ)`
  (`tendsto_norm_intrinsicRingRadius_of_autonomous_skew`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2512_05158

/-! ### Quartic Mexican-hat Lyapunov candidate and gradient-flow bridge -/

section LyapunovCandidate

variable {Y : Type*} [NormedAddCommGroup Y]

/-- Quartic radial Lyapunov candidate `V_θ(y) = (1 / 4) (‖y‖² - θ²)²` with target radius `θ`. -/
def lyapunovVRadius (θ : ℝ) (y : Y) : ℝ := (1 / 4 : ℝ) * (‖y‖ ^ 2 - θ ^ 2) ^ 2

theorem lyapunovVRadius_def (θ : ℝ) (y : Y) :
    lyapunovVRadius θ y = (1 / 4 : ℝ) * (‖y‖ ^ 2 - θ ^ 2) ^ 2 := by rfl

/-- Canonical quartic Mexican-hat Lyapunov potential `V(y) = (1 / 4) (‖y‖² - 1)²`. -/
def lyapunovV (y : Y) : ℝ := (1 / 4 : ℝ) * (‖y‖ ^ 2 - 1) ^ 2

theorem lyapunovV_def (y : Y) : lyapunovV y = (1 / 4 : ℝ) * (‖y‖ ^ 2 - 1) ^ 2 := by rfl

/-- `lyapunovV` coincides with `lyapunovVRadius 1` at unit target radius. -/
theorem lyapunovV_eq_radius_one (y : Y) : lyapunovV y = lyapunovVRadius 1 y := by
  rw [lyapunovV_def, lyapunovVRadius_def]; ring

/-- Nonnegativity of `lyapunovVRadius θ y`. -/
theorem lyapunovVRadius_nonneg (θ : ℝ) (y : Y) : 0 ≤ lyapunovVRadius θ y := by
  rw [lyapunovVRadius_def]; positivity

/-- Global nonnegativity `0 ≤ lyapunovV y` of the quartic Lyapunov functional. -/
theorem lyapunovV_nonneg (y : Y) : 0 ≤ lyapunovV y := by rw [lyapunovV_def]; positivity

@[simp, grind =] theorem lyapunovVRadius_zero_state (θ : ℝ) :
    lyapunovVRadius θ (0 : Y) = (1 / 4 : ℝ) * θ ^ 4 := by rw [lyapunovVRadius_def, norm_zero]; ring

@[simp, grind =] theorem lyapunovV_zero : lyapunovV (0 : Y) = 1 / 4 := by
  rw [lyapunovV_def, norm_zero]; norm_num

@[simp, grind =] theorem lyapunovVRadius_neg (θ : ℝ) (y : Y) :
    lyapunovVRadius θ (-y) = lyapunovVRadius θ y := by
  rw [lyapunovVRadius_def, lyapunovVRadius_def, norm_neg]

@[simp, grind =] theorem lyapunovV_neg (y : Y) : lyapunovV (-y) = lyapunovV y := by
  rw [lyapunovV_def, lyapunovV_def, norm_neg]

/-- `lyapunovVRadius θ` vanishes on the target sphere `‖y‖ = θ`. -/
theorem lyapunovVRadius_eq_zero_of_norm_eq {θ : ℝ} {y : Y} (hy : ‖y‖ = θ) :
    lyapunovVRadius θ y = 0 := by rw [lyapunovVRadius_def, hy, sub_self]; ring

/-- `lyapunovV` vanishes on the unit homeostatic shell `‖y‖ = 1`. -/
theorem lyapunovV_eq_zero_of_norm_eq_one {y : Y} (hy : ‖y‖ = 1) : lyapunovV y = 0 := by
  rw [lyapunovV_def, hy]; norm_num

/-- Zero-locus characterization of `lyapunovVRadius θ` for `0 ≤ θ`. -/
theorem lyapunovVRadius_eq_zero_iff {θ : ℝ} (hθ : 0 ≤ θ) {y : Y} :
    lyapunovVRadius θ y = 0 ↔ ‖y‖ = θ := by
  rw [lyapunovVRadius_def]
  refine ⟨fun h ↦ ?_, fun hy ↦ by rw [hy, sub_self]; ring⟩
  exact (sq_eq_sq₀ (norm_nonneg y) hθ).mp (sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith)))

/-- Exact zero-locus characterization: `lyapunovV y = 0` if and only if `‖y‖ = 1`. -/
theorem lyapunovV_eq_zero_iff {y : Y} : lyapunovV y = 0 ↔ ‖y‖ = 1 := by
  rw [lyapunovV_eq_radius_one]; exact lyapunovVRadius_eq_zero_iff zero_le_one

/-- Strict positivity of `lyapunovV y` away from the unit sphere `‖y‖ = 1`. -/
theorem lyapunovV_pos_iff {y : Y} : 0 < lyapunovV y ↔ ‖y‖ ≠ 1 := by
  rw [lt_iff_le_and_ne]
  exact ⟨fun h hn ↦ h.2 (lyapunovV_eq_zero_iff.mpr hn).symm,
    fun hn ↦ ⟨lyapunovV_nonneg y, fun h0 ↦ hn (lyapunovV_eq_zero_iff.mp h0.symm)⟩⟩

/-- Mexican-hat interior energy well: for `0 < ‖y‖ < √2`, `lyapunovV y < lyapunovV (0 : Y)`. -/
theorem lyapunovV_lt_zero_val {y : Y} (h0 : 0 < ‖y‖) (h2 : ‖y‖ < Real.sqrt 2) :
    lyapunovV y < lyapunovV (0 : Y) := by
  rw [lyapunovV_def, lyapunovV_zero]
  have hs0 : 0 < ‖y‖ ^ 2 := sq_pos_of_pos h0
  have hs2 : ‖y‖ ^ 2 < 2 := by
    simpa [Real.sq_sqrt zero_le_two] using pow_lt_pow_left₀ h2 (norm_nonneg y) two_ne_zero
  nlinarith

/-- Explicit upper bound `lyapunovV y < 1 / 4` inside the punctured ball `0 < ‖y‖ < √2`. -/
theorem lyapunovV_lt_one_fourth {y : Y} (h0 : 0 < ‖y‖) (h2 : ‖y‖ < Real.sqrt 2) :
    lyapunovV y < 1 / 4 := by simpa only [lyapunovV_zero] using lyapunovV_lt_zero_val h0 h2

/-- Exact identity `(‖y‖² - 1)² = 4 * lyapunovV y`. -/
theorem sq_norm_sq_sub_one_eq_four_mul_lyapunovV (y : Y) :
    (‖y‖ ^ 2 - 1) ^ 2 = 4 * lyapunovV y := by rw [lyapunovV_def]; ring

/-- Square-root radial deviation identity `2 * √(lyapunovVRadius θ y) = |‖y‖² - θ²|`. -/
theorem two_mul_sqrt_lyapunovVRadius (θ : ℝ) (y : Y) :
    2 * Real.sqrt (lyapunovVRadius θ y) = |‖y‖ ^ 2 - θ ^ 2| := by
  have heq : lyapunovVRadius θ y = ((1 / 2 : ℝ) * (‖y‖ ^ 2 - θ ^ 2)) ^ 2 := by
    rw [lyapunovVRadius_def]; ring
  rw [heq, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; ring

/-- Square-root radial deviation identity `2 * √(lyapunovV y) = |‖y‖² - 1|`. -/
theorem two_mul_sqrt_lyapunovV (y : Y) : 2 * Real.sqrt (lyapunovV y) = |‖y‖ ^ 2 - 1| := by
  simpa [lyapunovV_eq_radius_one] using two_mul_sqrt_lyapunovVRadius 1 y

/-- Radial coercivity of `lyapunovVRadius`: `‖y‖² ≤ θ² + 2 * √(lyapunovVRadius θ y)`. -/
theorem norm_sq_le_sq_add_two_sqrt_lyapunovVRadius (θ : ℝ) (y : Y) :
    ‖y‖ ^ 2 ≤ θ ^ 2 + 2 * Real.sqrt (lyapunovVRadius θ y) := by
  rw [two_mul_sqrt_lyapunovVRadius]; linarith [le_abs_self (‖y‖ ^ 2 - θ ^ 2)]

/-- Radial coercivity of `lyapunovV`: `‖y‖² ≤ 1 + 2 * √(lyapunovV y)` for every `y : Y`. -/
theorem norm_sq_le_one_add_two_sqrt_lyapunovV (y : Y) :
    ‖y‖ ^ 2 ≤ 1 + 2 * Real.sqrt (lyapunovV y) := by
  simpa [lyapunovV_eq_radius_one] using norm_sq_le_sq_add_two_sqrt_lyapunovVRadius 1 y

/-- Lower radial shell bound `1 - 2 * √(lyapunovV y) ≤ ‖y‖²`. -/
theorem one_sub_two_sqrt_lyapunovV_le_norm_sq (y : Y) :
    1 - 2 * Real.sqrt (lyapunovV y) ≤ ‖y‖ ^ 2 := by
  rw [two_mul_sqrt_lyapunovV]
  linarith [neg_le_of_abs_le (le_rfl : |‖y‖ ^ 2 - 1| ≤ |‖y‖ ^ 2 - 1|)]

/-- Continuity of `lyapunovVRadius θ` on any normed additive group. -/
theorem continuous_lyapunovVRadius (θ : ℝ) : Continuous (lyapunovVRadius θ : Y → ℝ) := by
  change Continuous fun y : Y ↦ (1 / 4 : ℝ) * (‖y‖ ^ 2 - θ ^ 2) ^ 2; fun_prop

/-- Continuity of `lyapunovV` on any normed additive group. -/
theorem continuous_lyapunovV : Continuous (lyapunovV : Y → ℝ) := by
  rw [show (lyapunovV : Y → ℝ) = lyapunovVRadius 1 from funext lyapunovV_eq_radius_one]
  exact continuous_lyapunovVRadius 1

/-- Exact difference `-(‖y‖² - 1) ‖y‖² - (-(‖y‖² - 1)²) = 1 - ‖y‖²` for the leak bound. -/
theorem leak_lyapunov_sub_neg_sq (y : Y) :
    -(‖y‖ ^ 2 - 1) * ‖y‖ ^ 2 - (-(‖y‖ ^ 2 - 1) ^ 2) = 1 - ‖y‖ ^ 2 := by ring

/-- Exact equivalence: `-(‖y‖² - 1) ‖y‖² ≤ -(‖y‖² - 1)²` holds if and only if `1 ≤ ‖y‖`. -/
theorem leak_lyapunov_le_neg_sq_iff (y : Y) :
    -(‖y‖ ^ 2 - 1) * ‖y‖ ^ 2 ≤ -(‖y‖ ^ 2 - 1) ^ 2 ↔ 1 ≤ ‖y‖ := by
  have hdiff := leak_lyapunov_sub_neg_sq y
  have hsq_iff : 1 ≤ ‖y‖ ^ 2 ↔ 1 ≤ ‖y‖ := by simp
  exact ⟨fun h ↦ hsq_iff.mp (by linarith), fun h ↦ by linarith [hsq_iff.mpr h]⟩

/-- Supercritical leak dissipation: for `1 ≤ ‖y‖`, `-(‖y‖² - 1) ‖y‖² ≤ -(‖y‖² - 1)²`. -/
theorem leak_lyapunov_le_neg_sq_of_one_le {y : Y} (hy : 1 ≤ ‖y‖) :
    -(‖y‖ ^ 2 - 1) * ‖y‖ ^ 2 ≤ -(‖y‖ ^ 2 - 1) ^ 2 := (leak_lyapunov_le_neg_sq_iff y).mpr hy

end LyapunovCandidate

section LyapunovGradient

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Riesz gradient vector `(‖y‖² - θ²) • y` of `lyapunovVRadius θ` at `y`. -/
def lyapunovGradRadius (θ : ℝ) (y : Y) : Y := (‖y‖ ^ 2 - θ ^ 2) • y
theorem lyapunovGradRadius_def (θ : ℝ) (y : Y) :
    lyapunovGradRadius θ y = (‖y‖ ^ 2 - θ ^ 2) • y := by rfl

/-- Riesz gradient vector `∇V(y) = (‖y‖² - 1) • y` of `lyapunovV`. -/
def lyapunovGrad (y : Y) : Y := (‖y‖ ^ 2 - 1) • y
theorem lyapunovGrad_def (y : Y) : lyapunovGrad y = (‖y‖ ^ 2 - 1) • y := by rfl

theorem lyapunovGrad_eq_radius_one (y : Y) : lyapunovGrad y = lyapunovGradRadius 1 y := by
  rw [lyapunovGrad_def, lyapunovGradRadius_def]; norm_num

@[simp, grind =] theorem lyapunovGradRadius_zero_state (θ : ℝ) :
    lyapunovGradRadius θ (0 : Y) = 0 := by rw [lyapunovGradRadius_def, smul_zero]
@[simp, grind =] theorem lyapunovGrad_zero : lyapunovGrad (0 : Y) = 0 := by
  rw [lyapunovGrad_def, smul_zero]
@[simp, grind =] theorem lyapunovGrad_neg (y : Y) : lyapunovGrad (-y) = -lyapunovGrad y := by
  rw [lyapunovGrad_def, lyapunovGrad_def, norm_neg, smul_neg]

/-- Critical-set characterization: `lyapunovGrad y = 0` iff `y = 0` or `‖y‖ = 1`. -/
theorem lyapunovGrad_eq_zero_iff {y : Y} : lyapunovGrad y = 0 ↔ y = 0 ∨ ‖y‖ = 1 := by
  rw [lyapunovGrad_def, smul_eq_zero]
  refine ⟨fun h ↦ h.elim (fun hs ↦ Or.inr ?_) Or.inl,
    fun h ↦ h.elim Or.inr (fun hn ↦ Or.inl (by rw [hn]; norm_num))⟩
  exact (sq_eq_sq₀ (norm_nonneg y) zero_le_one).mp (by linarith)

/-- Exact Fréchet derivative `D(lyapunovVRadius θ)(y) = ⟪lyapunovGradRadius θ y, ·⟫_ℝ`. -/
theorem hasFDerivAt_lyapunovVRadius (θ : ℝ) (y : Y) :
    HasFDerivAt (lyapunovVRadius θ) (innerSL ℝ (lyapunovGradRadius θ y)) y := by
  have hsub : HasFDerivAt (fun z : Y ↦ ‖z‖ ^ 2 - θ ^ 2) (2 • innerSL ℝ y) y :=
    (hasStrictFDerivAt_norm_sq y).hasFDerivAt.sub_const (θ ^ 2)
  refine ((hsub.pow 2).const_mul (1 / 4 : ℝ)).congr_fderiv ?_
  ext v
  simp only [smul_apply, innerSL_apply_apply, nsmul_eq_mul, smul_eq_mul,
    lyapunovGradRadius_def, real_inner_smul_left]
  push_cast; ring

/-- Exact Fréchet derivative `DV(y) = ⟪lyapunovGrad y, ·⟫_ℝ`. -/
theorem hasFDerivAt_lyapunovV (y : Y) : HasFDerivAt lyapunovV (innerSL ℝ (lyapunovGrad y)) y := by
  rw [show (lyapunovV : Y → ℝ) = lyapunovVRadius 1 from funext lyapunovV_eq_radius_one,
    lyapunovGrad_eq_radius_one]
  exact hasFDerivAt_lyapunovVRadius 1 y

/-- Gradient-flow proportionality `homeostaticFieldRadius κ θ y = (-κ) • lyapunovGradRadius θ y`. -/
theorem homeostaticFieldRadius_eq_neg_smul_lyapunovGradRadius (κ θ : ℝ) (y : Y) :
    homeostaticFieldRadius κ θ y = (-κ) • lyapunovGradRadius θ y := by
  rw [homeostaticFieldRadius_def, lyapunovGradRadius_def, smul_smul]

/-- Exact gradient-flow proportionality `homeostaticField κ y = (-κ) • lyapunovGrad y`. -/
theorem homeostaticField_eq_neg_smul_lyapunovGrad (κ : ℝ) (y : Y) :
    homeostaticField κ y = (-κ) • lyapunovGrad y := by
  rw [homeostaticField_def, lyapunovGrad_def, smul_smul]

end LyapunovGradient

/-! ### Trajectory Lyapunov derivative, leak dissipation, and homeostatic damping -/

section LyapunovDerivative

variable {Y Z X M : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Time derivative of `lyapunovVRadius θ (y s)` along any differentiable curve `y : ℝ → Y`. -/
theorem hasDerivAt_lyapunovVRadius_comp (θ : ℝ) {y : ℝ → Y} {y' : Y} {t : ℝ}
    (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s : ℝ ↦ lyapunovVRadius θ (y s)) ((‖y t‖ ^ 2 - θ ^ 2) * ⟪y t, y'⟫_ℝ) t := by
  refine ((hasFDerivAt_lyapunovVRadius θ (y t)).comp_hasDerivAt t hy).congr_deriv ?_
  rw [innerSL_apply_apply, lyapunovGradRadius_def, real_inner_smul_left]

/-- Within-set time derivative of `lyapunovVRadius θ (y s)` along `HasDerivWithinAt y y' s t`. -/
theorem hasDerivWithinAt_lyapunovVRadius_comp (θ : ℝ) {y : ℝ → Y} {y' : Y} {s : Set ℝ} {t : ℝ}
    (hy : HasDerivWithinAt y y' s t) :
    HasDerivWithinAt (fun u : ℝ ↦ lyapunovVRadius θ (y u))
      ((‖y t‖ ^ 2 - θ ^ 2) * ⟪y t, y'⟫_ℝ) s t := by
  refine ((hasFDerivAt_lyapunovVRadius θ (y t)).comp_hasDerivWithinAt t hy).congr_deriv ?_
  rw [innerSL_apply_apply, lyapunovGradRadius_def, real_inner_smul_left]

/-- Time derivative of `lyapunovV (y s)` along `HasDerivAt y y' t`. -/
theorem hasDerivAt_lyapunovV_comp {y : ℝ → Y} {y' : Y} {t : ℝ} (hy : HasDerivAt y y' t) :
    HasDerivAt (fun s : ℝ ↦ lyapunovV (y s)) ((‖y t‖ ^ 2 - 1) * ⟪y t, y'⟫_ℝ) t := by
  rw [show (fun s : ℝ ↦ lyapunovV (y s)) = fun s ↦ lyapunovVRadius 1 (y s) from
    funext fun s ↦ lyapunovV_eq_radius_one (y s)]
  simpa using hasDerivAt_lyapunovVRadius_comp 1 hy

/-- Within-set time derivative of `lyapunovV (y s)` along `HasDerivWithinAt y y' s t`. -/
theorem hasDerivWithinAt_lyapunovV_comp {y : ℝ → Y} {y' : Y} {s : Set ℝ} {t : ℝ}
    (hy : HasDerivWithinAt y y' s t) :
    HasDerivWithinAt (fun u : ℝ ↦ lyapunovV (y u)) ((‖y t‖ ^ 2 - 1) * ⟪y t, y'⟫_ℝ) s t := by
  rw [show (fun u : ℝ ↦ lyapunovV (y u)) = fun u ↦ lyapunovVRadius 1 (y u) from
    funext fun u ↦ lyapunovV_eq_radius_one (y u)]
  simpa using hasDerivWithinAt_lyapunovVRadius_comp 1 hy

/-- Orbital derivative `(‖y‖² - 1) ⟪y, fhrnField κ W f x A y⟫_ℝ` of `lyapunovV`. -/
def lyapunovDeriv (κ : ℝ) (W : Y →L[ℝ] Z) (f : Z → X → M → Y) (x : X) (A : M) (y : Y) : ℝ :=
  (‖y‖ ^ 2 - 1) * ⟪y, fhrnField κ W f x A y⟫_ℝ
theorem lyapunovDeriv_def (κ : ℝ) (W : Y →L[ℝ] Z) (f : Z → X → M → Y) (x : X) (A : M) (y : Y) :
    lyapunovDeriv κ W f x A y = (‖y‖ ^ 2 - 1) * ⟪y, fhrnField κ W f x A y⟫_ℝ := by rfl

@[simp, grind =] theorem lyapunovDeriv_zero_state (κ : ℝ) (W : Y →L[ℝ] Z) (f : Z → X → M → Y)
    (x : X) (A : M) : lyapunovDeriv κ W f x A 0 = 0 := by
  rw [lyapunovDeriv_def, inner_zero_left, mul_zero]

/-- Derivative of `s ↦ lyapunovV (y s)` along any global `IsFHRNSolution`. -/
theorem IsFHRNSolution.hasDerivAt_lyapunovV {κ : ℝ} {W : Y →L[ℝ] Z} {f : Z → X → M → Y}
    {x : ℝ → X} {A : ℝ → M} {y : ℝ → Y} (hy : IsFHRNSolution κ W f x A y) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ lyapunovV (y s)) (lyapunovDeriv κ W f (x t) (A t) (y t)) t := by
  rw [lyapunovDeriv_def]; exact hasDerivAt_lyapunovV_comp (hy.hasDerivAt t)

/-- Within-ray derivative of `s ↦ lyapunovV (y s)` along `IsFHRNSolutionFrom`. -/
theorem IsFHRNSolutionFrom.hasDerivWithinAt_lyapunovV {κ : ℝ} {W : Y →L[ℝ] Z} {f : Z → X → M → Y}
    {x : ℝ → X} {A : ℝ → M} {t₀ : ℝ} {y : ℝ → Y}
    (hy : IsFHRNSolutionFrom κ W f x A t₀ y) {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt (fun s : ℝ ↦ lyapunovV (y s))
      (lyapunovDeriv κ W f (x t) (A t) (y t)) (Ici t₀) t := by
  rw [lyapunovDeriv_def]; exact hasDerivWithinAt_lyapunovV_comp (hy.hasDerivWithinAt ht)

/-- Exact decomposition of `lyapunovDeriv` into leak, nonlinear drive, and homeostatic damping. -/
theorem lyapunovDeriv_eq_decomp (κ : ℝ) (W : Y →L[ℝ] Z) (f : Z → X → M → Y)
    (x : X) (A : M) (y : Y) :
    lyapunovDeriv κ W f x A y = -(‖y‖ ^ 2 - 1) * ‖y‖ ^ 2 + (‖y‖ ^ 2 - 1) * ⟪y, f (W y) x A⟫_ℝ -
      κ * (‖y‖ ^ 2 - 1) ^ 2 * ‖y‖ ^ 2 := by
  rw [lyapunovDeriv_def, fhrnField_def, inner_add_right, inner_add_right, inner_neg_right,
    real_inner_self_eq_norm_sq, inner_self_homeostaticField]; ring

/-- Exact leak contribution `(‖y‖² - 1) ⟪y, -y⟫_ℝ = -(‖y‖² - 1) ‖y‖²`. -/
theorem leak_lyapunov_term (y : Y) : (‖y‖ ^ 2 - 1) * ⟪y, -y⟫_ℝ = -(‖y‖ ^ 2 - 1) * ‖y‖ ^ 2 := by
  rw [inner_neg_right, real_inner_self_eq_norm_sq]; ring

/-- Exact homeostatic contribution `(‖y‖² - 1) ⟪y, homeostaticField κ y⟫_ℝ = -κ (‖y‖² - 1)² ‖y‖²`.
-/
theorem homeostatic_lyapunov_term (κ : ℝ) (y : Y) :
    (‖y‖ ^ 2 - 1) * ⟪y, homeostaticField κ y⟫_ℝ = -κ * (‖y‖ ^ 2 - 1) ^ 2 * ‖y‖ ^ 2 := by
  rw [inner_self_homeostaticField]; ring

/-- Global nonpositivity of the homeostatic Lyapunov contribution for `0 ≤ κ` and all `y : Y`. -/
theorem homeostatic_lyapunov_nonpos {κ : ℝ} (hκ : 0 ≤ κ) (y : Y) :
    (‖y‖ ^ 2 - 1) * ⟪y, homeostaticField κ y⟫_ℝ ≤ 0 := by
  rw [homeostatic_lyapunov_term]; linarith [show 0 ≤ κ * (‖y‖ ^ 2 - 1) ^ 2 * ‖y‖ ^ 2 by positivity]

/-- Strict negativity of the homeostatic Lyapunov contribution whenever `0 < κ`, `y ≠ 0`, `‖y‖ ≠ 1`.
-/
theorem homeostatic_lyapunov_neg {κ : ℝ} (hκ : 0 < κ) {y : Y} (hy0 : y ≠ 0) (hy1 : ‖y‖ ≠ 1) :
    (‖y‖ ^ 2 - 1) * ⟪y, homeostaticField κ y⟫_ℝ < 0 := by
  rw [homeostatic_lyapunov_term]
  have hsub_ne : ‖y‖ ^ 2 - 1 ≠ 0 := fun h ↦
    hy1 ((sq_eq_sq₀ (norm_nonneg y) zero_le_one).mp (by linarith))
  linarith [mul_pos (mul_pos hκ (sq_pos_of_ne_zero hsub_ne)) (sq_pos_of_pos (norm_pos_iff.mpr hy0))]

/-- Supercritical homeostatic damping on `1 ≤ ‖y‖` for `0 ≤ κ`. -/
theorem homeostatic_lyapunov_le_of_one_le {κ : ℝ} (hκ : 0 ≤ κ) {y : Y} (hy : 1 ≤ ‖y‖) :
    (‖y‖ ^ 2 - 1) * ⟪y, homeostaticField κ y⟫_ℝ ≤ -κ * (‖y‖ ^ 2 - 1) ^ 2 := by
  rw [homeostatic_lyapunov_term]
  have hsq : 1 ≤ ‖y‖ ^ 2 := by simpa using pow_le_pow_left₀ zero_le_one hy 2
  nlinarith [mul_nonneg hκ (sq_nonneg (‖y‖ ^ 2 - 1))]

end LyapunovDerivative

/-! ### Lipschitz sector bounds and quadratic Young inequalities -/

section SectorAndYoungBounds

variable {Y Z X M : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup X] [NormedAddCommGroup M]

/-- Lipschitz sector-boundedness predicate on `f (W y) x A`: `0 ≤ L_y, L_A, L_x` and
`‖f (W y) x A - f 0 0 0‖ ≤ L_y * ‖y‖ + L_A * ‖A‖ + L_x * ‖x‖` for all `(y, x, A)`. -/
def IsLipschitzSectorBounded (W : Y →L[ℝ] Z) (f : Z → X → M → Y) (L_y L_A L_x : ℝ) : Prop :=
  0 ≤ L_y ∧ 0 ≤ L_A ∧ 0 ≤ L_x ∧
    ∀ (y : Y) (x : X) (A : M), ‖f (W y) x A - f 0 0 0‖ ≤ L_y * ‖y‖ + L_A * ‖A‖ + L_x * ‖x‖

theorem IsLipschitzSectorBounded_def (W : Y →L[ℝ] Z) (f : Z → X → M → Y) (L_y L_A L_x : ℝ) :
    IsLipschitzSectorBounded W f L_y L_A L_x = (0 ≤ L_y ∧ 0 ≤ L_A ∧ 0 ≤ L_x ∧
      ∀ (y : Y) (x : X) (A : M), ‖f (W y) x A - f 0 0 0‖ ≤ L_y * ‖y‖ + L_A * ‖A‖ + L_x * ‖x‖) :=
  by rfl

@[grind =] theorem isLipschitzSectorBounded_iff (W : Y →L[ℝ] Z) (f : Z → X → M → Y)
    (L_y L_A L_x : ℝ) : IsLipschitzSectorBounded W f L_y L_A L_x ↔ 0 ≤ L_y ∧ 0 ≤ L_A ∧ 0 ≤ L_x ∧
      ∀ (y : Y) (x : X) (A : M), ‖f (W y) x A - f 0 0 0‖ ≤ L_y * ‖y‖ + L_A * ‖A‖ + L_x * ‖x‖ :=
  by rfl

theorem IsLipschitzSectorBounded.nonneg_y {W : Y →L[ℝ] Z} {f : Z → X → M → Y} {L_y L_A L_x : ℝ}
    (hf : IsLipschitzSectorBounded W f L_y L_A L_x) : 0 ≤ L_y := hf.1
theorem IsLipschitzSectorBounded.nonneg_A {W : Y →L[ℝ] Z} {f : Z → X → M → Y} {L_y L_A L_x : ℝ}
    (hf : IsLipschitzSectorBounded W f L_y L_A L_x) : 0 ≤ L_A := hf.2.1
theorem IsLipschitzSectorBounded.nonneg_x {W : Y →L[ℝ] Z} {f : Z → X → M → Y} {L_y L_A L_x : ℝ}
    (hf : IsLipschitzSectorBounded W f L_y L_A L_x) : 0 ≤ L_x := hf.2.2.1
theorem IsLipschitzSectorBounded.norm_apply_sub_le {W : Y →L[ℝ] Z} {f : Z → X → M → Y}
    {L_y L_A L_x : ℝ} (hf : IsLipschitzSectorBounded W f L_y L_A L_x) (y : Y) (x : X) (A : M) :
    ‖f (W y) x A - f 0 0 0‖ ≤ L_y * ‖y‖ + L_A * ‖A‖ + L_x * ‖x‖ := hf.2.2.2 y x A

/-- Centered Lipschitz sector bound `‖f (W y) x A‖ ≤ L_y * ‖y‖ + L_A * ‖A‖ + L_x * ‖x‖`. -/
theorem IsLipschitzSectorBounded.norm_apply_le {W : Y →L[ℝ] Z} {f : Z → X → M → Y}
    {L_y L_A L_x : ℝ} (hf : IsLipschitzSectorBounded W f L_y L_A L_x) (hf0 : f 0 0 0 = 0)
    (y : Y) (x : X) (A : M) : ‖f (W y) x A‖ ≤ L_y * ‖y‖ + L_A * ‖A‖ + L_x * ‖x‖ := by
  simpa [hf0] using hf.norm_apply_sub_le y x A

/-- Cauchy--Schwarz quadratic sector bound
`|⟪y, f (W y) x A⟫_ℝ| ≤ L_y * ‖y‖² + L_A * ‖y‖ * ‖A‖ + L_x * ‖y‖ * ‖x‖`. -/
theorem IsLipschitzSectorBounded.abs_inner_le {W : Y →L[ℝ] Z} {f : Z → X → M → Y}
    {L_y L_A L_x : ℝ} (hf : IsLipschitzSectorBounded W f L_y L_A L_x) (hf0 : f 0 0 0 = 0)
    (y : Y) (x : X) (A : M) :
    |⟪y, f (W y) x A⟫_ℝ| ≤ L_y * ‖y‖ ^ 2 + L_A * ‖y‖ * ‖A‖ + L_x * ‖y‖ * ‖x‖ := by
  calc |⟪y, f (W y) x A⟫_ℝ|
    _ ≤ ‖y‖ * ‖f (W y) x A‖ := abs_real_inner_le_norm y _
    _ ≤ ‖y‖ * (L_y * ‖y‖ + L_A * ‖A‖ + L_x * ‖x‖) :=
        mul_le_mul_of_nonneg_left (hf.norm_apply_le hf0 y x A) (norm_nonneg y)
    _ = L_y * ‖y‖ ^ 2 + L_A * ‖y‖ * ‖A‖ + L_x * ‖y‖ * ‖x‖ := by ring

/-- Linear sector bound on `‖y‖ ≤ R`:
`|⟪y, f (W y) x A⟫_ℝ| ≤ (L_y * R) * ‖y‖ + (L_A * R) * ‖A‖ + (L_x * R) * ‖x‖`. -/
theorem IsLipschitzSectorBounded.abs_inner_le_of_norm_le {W : Y →L[ℝ] Z} {f : Z → X → M → Y}
    {L_y L_A L_x R : ℝ} (hf : IsLipschitzSectorBounded W f L_y L_A L_x) (hf0 : f 0 0 0 = 0)
    {y : Y} (hyR : ‖y‖ ≤ R) (x : X) (A : M) :
    |⟪y, f (W y) x A⟫_ℝ| ≤ (L_y * R) * ‖y‖ + (L_A * R) * ‖A‖ + (L_x * R) * ‖x‖ := by
  have h1 : L_y * ‖y‖ ^ 2 ≤ (L_y * R) * ‖y‖ := by
    nlinarith [hf.nonneg_y, mul_le_mul_of_nonneg_right hyR (norm_nonneg y)]
  have h2 : L_A * ‖y‖ * ‖A‖ ≤ (L_A * R) * ‖A‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyR hf.nonneg_A) (norm_nonneg A)
  have h3 : L_x * ‖y‖ * ‖x‖ ≤ (L_x * R) * ‖x‖ :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hyR hf.nonneg_x) (norm_nonneg x)
  linarith [hf.abs_inner_le hf0 y x A]

/-- Quadratic Young inequality on `(‖y‖² - 1) * ⟪y, v⟫_ℝ` whenever
`|⟪y, v⟫_ℝ| ≤ β₀ * ‖A‖ + ζ * ‖x‖` and `0 < c_f`. -/
theorem abs_mul_inner_le_young_of_linear_inner {y v : Y} {x : X} {A : M} {β₀ ζ c_f : ℝ}
    (hc_f : 0 < c_f) (hinner : |⟪y, v⟫_ℝ| ≤ β₀ * ‖A‖ + ζ * ‖x‖) :
    |(‖y‖ ^ 2 - 1) * ⟪y, v⟫_ℝ| ≤
      c_f * (‖y‖ ^ 2 - 1) ^ 2 + (β₀ ^ 2 / (2 * c_f)) * ‖A‖ ^ 2 +
        (ζ ^ 2 / (2 * c_f)) * ‖x‖ ^ 2 := by
  let d : ℝ := |‖y‖ ^ 2 - 1|
  have hd_sq : d ^ 2 = (‖y‖ ^ 2 - 1) ^ 2 := sq_abs _
  have hprod : |(‖y‖ ^ 2 - 1) * ⟪y, v⟫_ℝ| ≤ d * (β₀ * ‖A‖) + d * (ζ * ‖x‖) := by
    rw [abs_mul]
    calc d * |⟪y, v⟫_ℝ| ≤ d * (β₀ * ‖A‖ + ζ * ‖x‖) :=
          mul_le_mul_of_nonneg_left hinner (abs_nonneg _)
      _ = d * (β₀ * ‖A‖) + d * (ζ * ‖x‖) := by ring
  have hy1 : d * (β₀ * ‖A‖) ≤ (c_f / 2) * d ^ 2 + (β₀ ^ 2 / (2 * c_f)) * ‖A‖ ^ 2 := by
    have hsq : 0 ≤ (c_f * d - β₀ * ‖A‖) ^ 2 / (2 * c_f) := by positivity
    linarith [show (c_f / 2) * d ^ 2 + (β₀ ^ 2 / (2 * c_f)) * ‖A‖ ^ 2 - d * (β₀ * ‖A‖) =
      (c_f * d - β₀ * ‖A‖) ^ 2 / (2 * c_f) by field_simp [hc_f.ne']; ring]
  have hy2 : d * (ζ * ‖x‖) ≤ (c_f / 2) * d ^ 2 + (ζ ^ 2 / (2 * c_f)) * ‖x‖ ^ 2 := by
    have hsq : 0 ≤ (c_f * d - ζ * ‖x‖) ^ 2 / (2 * c_f) := by positivity
    linarith [show (c_f / 2) * d ^ 2 + (ζ ^ 2 / (2 * c_f)) * ‖x‖ ^ 2 - d * (ζ * ‖x‖) =
      (c_f * d - ζ * ‖x‖) ^ 2 / (2 * c_f) by field_simp [hc_f.ne']; ring]
  rw [hd_sq] at hy1 hy2; linarith

/-- Quadratic Young bound under bounded drive `‖f (W y) x A‖ ≤ c_A0 * ‖A‖ + c_x0 * ‖x‖` on
`‖y‖ ≤ R`. -/
theorem abs_mul_inner_le_young_of_bounded_drive {W : Y →L[ℝ] Z} {f : Z → X → M → Y}
    {y : Y} {x : X} {A : M} {c_A0 c_x0 R c_f : ℝ} (hc_f : 0 < c_f) (hyR : ‖y‖ ≤ R)
    (hf : ‖f (W y) x A‖ ≤ c_A0 * ‖A‖ + c_x0 * ‖x‖) :
    |(‖y‖ ^ 2 - 1) * ⟪y, f (W y) x A⟫_ℝ| ≤
      c_f * (‖y‖ ^ 2 - 1) ^ 2 + ((c_A0 * R) ^ 2 / (2 * c_f)) * ‖A‖ ^ 2 +
        ((c_x0 * R) ^ 2 / (2 * c_f)) * ‖x‖ ^ 2 := by
  apply abs_mul_inner_le_young_of_linear_inner hc_f
  calc |⟪y, f (W y) x A⟫_ℝ|
    _ ≤ ‖y‖ * ‖f (W y) x A‖ := abs_real_inner_le_norm y _
    _ ≤ ‖y‖ * (c_A0 * ‖A‖ + c_x0 * ‖x‖) := mul_le_mul_of_nonneg_left hf (norm_nonneg y)
    _ ≤ R * (c_A0 * ‖A‖ + c_x0 * ‖x‖) := mul_le_mul_of_nonneg_right hyR ((norm_nonneg _).trans hf)
    _ = (c_A0 * R) * ‖A‖ + (c_x0 * R) * ‖x‖ := by ring

/-- Quadratic Young bound when `f` is skew-symmetric reentry `γ • W_a y` plus modulation `h y x A`
bounded by `L_A * ‖A‖ + L_x * ‖x‖` on `‖y‖ ≤ R`. -/
theorem abs_mul_inner_le_young_of_skew_reentry {W_a : Y →L[ℝ] Y} (hWa : ∀ v : Y, ⟪v, W_a v⟫_ℝ = 0)
    {h : Y → X → M → Y} {γ L_A L_x R c_f : ℝ} (hc_f : 0 < c_f) {y : Y} (hyR : ‖y‖ ≤ R)
    {x : X} {A : M} (hh : ‖h y x A‖ ≤ L_A * ‖A‖ + L_x * ‖x‖) :
    |(‖y‖ ^ 2 - 1) * ⟪y, γ • W_a y + h y x A⟫_ℝ| ≤
      c_f * (‖y‖ ^ 2 - 1) ^ 2 + ((L_A * R) ^ 2 / (2 * c_f)) * ‖A‖ ^ 2 +
        ((L_x * R) ^ 2 / (2 * c_f)) * ‖x‖ ^ 2 := by
  apply abs_mul_inner_le_young_of_linear_inner hc_f
  rw [inner_add_right, inner_smul_right, hWa y, mul_zero, zero_add]
  calc |⟪y, h y x A⟫_ℝ|
    _ ≤ ‖y‖ * ‖h y x A‖ := abs_real_inner_le_norm y _
    _ ≤ ‖y‖ * (L_A * ‖A‖ + L_x * ‖x‖) := mul_le_mul_of_nonneg_left hh (norm_nonneg y)
    _ ≤ R * (L_A * ‖A‖ + L_x * ‖x‖) := mul_le_mul_of_nonneg_right hyR ((norm_nonneg _).trans hh)
    _ = (L_A * R) * ‖A‖ + (L_x * R) * ‖x‖ := by ring

end SectorAndYoungBounds

/-! ### Supercritical contraction, subcritical counterexample, and global practical ISS -/

section CombinedLyapunovAndISS

variable {Y Z X M : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [NormedAddCommGroup X] [NormedAddCommGroup M]

/-- Supercritical combined Lyapunov inequality on `1 ≤ ‖y‖` for `0 ≤ κ`:
`lyapunovDeriv κ W f x A y ≤ -(1 + κ - c_f) * (‖y‖² - 1)² + c_A * ‖A‖² + c_x * ‖x‖²`. -/
theorem lyapunovDeriv_supercritical_le {κ c_f c_A c_x : ℝ} (hκ : 0 ≤ κ)
    {W : Y →L[ℝ] Z} {f : Z → X → M → Y} {x : X} {A : M} {y : Y} (hy : 1 ≤ ‖y‖)
    (hdrive : |(‖y‖ ^ 2 - 1) * ⟪y, f (W y) x A⟫_ℝ| ≤
      c_f * (‖y‖ ^ 2 - 1) ^ 2 + c_A * ‖A‖ ^ 2 + c_x * ‖x‖ ^ 2) :
    lyapunovDeriv κ W f x A y ≤
      -(1 + κ - c_f) * (‖y‖ ^ 2 - 1) ^ 2 + c_A * ‖A‖ ^ 2 + c_x * ‖x‖ ^ 2 := by
  rw [lyapunovDeriv_eq_decomp]
  have hleak := leak_lyapunov_le_neg_sq_of_one_le hy
  have hhom := homeostatic_lyapunov_le_of_one_le hκ hy
  rw [homeostatic_lyapunov_term] at hhom
  linarith [(le_abs_self _).trans hdrive]

/-- Supercritical combined Lyapunov inequality on the annulus `1 ≤ ‖y‖ ≤ R` under bounded drive. -/
theorem lyapunovDeriv_supercritical_le_of_bounded_drive {κ c_A0 c_x0 R c_f : ℝ} (hκ : 0 ≤ κ)
    (hc_f : 0 < c_f) {W : Y →L[ℝ] Z} {f : Z → X → M → Y} {x : X} {A : M} {y : Y}
    (hy1 : 1 ≤ ‖y‖) (hyR : ‖y‖ ≤ R) (hf : ‖f (W y) x A‖ ≤ c_A0 * ‖A‖ + c_x0 * ‖x‖) :
    lyapunovDeriv κ W f x A y ≤
      -(1 + κ - c_f) * (‖y‖ ^ 2 - 1) ^ 2 + ((c_A0 * R) ^ 2 / (2 * c_f)) * ‖A‖ ^ 2 +
        ((c_x0 * R) ^ 2 / (2 * c_f)) * ‖x‖ ^ 2 :=
  lyapunovDeriv_supercritical_le hκ hy1 (abs_mul_inner_le_young_of_bounded_drive hc_f hyR hf)

/-- Parameter equivalence `0 < 1 + κ - c_f ↔ c_f - 1 < κ` for strict supercritical contraction. -/
theorem contraction_rate_pos_iff (κ c_f : ℝ) : 0 < 1 + κ - c_f ↔ c_f - 1 < κ :=
  ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Strict negativity of `lyapunovDeriv` on `1 < ‖y‖` at zero inputs when `c_f - 1 < κ`. -/
theorem lyapunovDeriv_supercritical_neg {κ c_f : ℝ} (hκ : 0 ≤ κ) (hc : c_f - 1 < κ)
    {W : Y →L[ℝ] Z} {f : Z → X → M → Y} {y : Y} (hy : 1 < ‖y‖)
    (hdrive : |(‖y‖ ^ 2 - 1) * ⟪y, f (W y) 0 0⟫_ℝ| ≤ c_f * (‖y‖ ^ 2 - 1) ^ 2) :
    lyapunovDeriv κ W f 0 0 y < 0 := by
  have hle := lyapunovDeriv_supercritical_le (c_A := 0) (c_x := 0) hκ hy.le
    (by simpa using hdrive)
  have hsq : 1 < ‖y‖ ^ 2 := by simpa using pow_lt_pow_left₀ hy zero_le_one two_ne_zero
  have hpos : 0 < (1 + κ - c_f) * (‖y‖ ^ 2 - 1) ^ 2 :=
    mul_pos ((contraction_rate_pos_iff κ c_f).mpr hc) (sq_pos_of_pos (sub_pos.mpr hsq))
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero] at hle
  linarith

/-- Standing-assumption-compliant counterexample on `EuclideanSpace ℝ (Fin 2)` refuting
unconditional global `lyapunovDeriv κ W f x A y ≤ -c * (‖y‖² - 1)²` inside `0 ≤ ‖y‖ < 1`: for
`κ = 2 > 0`, `f = 0` (`IsLipschitzSectorBounded W 0 0 0 0`), `A = 0`, and `x = 0`, at
`y₀ = (√3 / 2) e₀` (`y₀ ≠ 0`, `‖y₀‖ ≠ 1`) we have `lyapunovDeriv = 3 / 32 > 0`, violating the
bound for every `c > 0`, and at `y = 0` we have `lyapunovDeriv = 0 > -(1 + 2 - 0) * 1`. -/
theorem errata_lyapunov_subcritical_counterexample :
    let W := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let f : EuclideanSpace ℝ (Fin 2) → ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun _ _ _ ↦ 0
    let y₀ : EuclideanSpace ℝ (Fin 2) := (Real.sqrt 3 / 2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
    0 < (2 : ℝ) ∧
      IsLipschitzSectorBounded W f 0 0 0 ∧
      y₀ ≠ 0 ∧
      ‖y₀‖ ≠ 1 ∧
      lyapunovDeriv 2 W f (0 : ℝ) (0 : ℝ) y₀ = 3 / 32 ∧
      (∀ c : ℝ, 0 < c → ¬ (lyapunovDeriv 2 W f (0 : ℝ) (0 : ℝ) y₀ ≤ -c * (‖y₀‖ ^ 2 - 1) ^ 2)) ∧
      lyapunovDeriv 2 W f (0 : ℝ) (0 : ℝ) 0 = 0 ∧
      ¬ (lyapunovDeriv 2 W f (0 : ℝ) (0 : ℝ) 0 ≤
        -(1 + 2 - 0) * (‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 - 1) ^ 2) := by
  intro W f y₀
  have hy₀_sq : ‖y₀‖ ^ 2 = 3 / 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [y₀, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    norm_num
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hy₀_ne : y₀ ≠ 0 := fun h ↦ by rw [h, norm_zero] at hy₀_sq; norm_num at hy₀_sq
  have hy₀_norm_ne : ‖y₀‖ ≠ 1 := fun h ↦ by rw [h] at hy₀_sq; norm_num at hy₀_sq
  have hval : lyapunovDeriv 2 W f (0 : ℝ) (0 : ℝ) y₀ = 3 / 32 := by
    rw [lyapunovDeriv_eq_decomp, hy₀_sq]
    simp only [f, inner_zero_right, mul_zero, add_zero]; norm_num
  have hsec : IsLipschitzSectorBounded W f 0 0 0 :=
    ⟨le_rfl, le_rfl, le_rfl, fun _ _ _ ↦ by simp [f]⟩
  refine ⟨by norm_num, hsec, hy₀_ne, hy₀_norm_ne, hval,
    fun c hc hle ↦ by rw [hval, hy₀_sq] at hle; linarith,
    lyapunovDeriv_zero_state _ _ _ _ _,
    by rw [lyapunovDeriv_zero_state, norm_zero]; norm_num⟩

/-- Exponential decay rate `2 * κ` for unconditional global practical ISS of `lyapunovV`. -/
def issRate (κ : ℝ) : ℝ := 2 * κ
theorem issRate_def (κ : ℝ) : issRate κ = 2 * κ := by rfl
theorem issRate_pos {κ : ℝ} (hκ : 0 < κ) : 0 < issRate κ := by rw [issRate_def]; positivity

/-- Fast-weight quadratic ISS gain `2 * L_A² / κ` for `lyapunovV`. -/
def issGainA (κ L_A : ℝ) : ℝ := 2 * L_A ^ 2 / κ
theorem issGainA_def (κ L_A : ℝ) : issGainA κ L_A = 2 * L_A ^ 2 / κ := by rfl
theorem issGainA_nonneg {κ : ℝ} (hκ : 0 < κ) (L_A : ℝ) : 0 ≤ issGainA κ L_A := by
  rw [issGainA_def]; positivity

/-- External-input quadratic ISS gain `2 * L_x² / κ` for `lyapunovV`. -/
def issGainX (κ L_x : ℝ) : ℝ := 2 * L_x ^ 2 / κ
theorem issGainX_def (κ L_x : ℝ) : issGainX κ L_x = 2 * L_x ^ 2 / κ := by rfl
theorem issGainX_nonneg {κ : ℝ} (hκ : 0 < κ) (L_x : ℝ) : 0 ≤ issGainX κ L_x := by
  rw [issGainX_def]; positivity

/-- Practical ISS radial residual `1 / 4 + 2 * L_y + κ / 2 + 8 * L_y³ / κ²`. -/
def issResidual (κ L_y : ℝ) : ℝ := 1 / 4 + 2 * L_y + κ / 2 + 8 * L_y ^ 3 / κ ^ 2
theorem issResidual_def (κ L_y : ℝ) :
    issResidual κ L_y = 1 / 4 + 2 * L_y + κ / 2 + 8 * L_y ^ 3 / κ ^ 2 := by rfl
theorem issResidual_nonneg {κ L_y : ℝ} (hκ : 0 < κ) (hLy : 0 ≤ L_y) : 0 ≤ issResidual κ L_y := by
  rw [issResidual_def]; positivity

/-- Unconditional global practical ISS differential inequality on `Y`: for `0 < κ`, `f 0 0 0 = 0`,
and `IsLipschitzSectorBounded W f L_y L_A L_x` (with no `‖y‖ ≤ R` or `1 ≤ ‖y‖` assumption),
`lyapunovDeriv κ W f x A y ≤ -issRate κ * lyapunovV y + issGainA κ L_A * ‖A‖²`
`+ issGainX κ L_x * ‖x‖² + issResidual κ L_y`. -/
theorem lyapunovDeriv_global_practical_iss {κ L_y L_A L_x : ℝ} (hκ : 0 < κ)
    {W : Y →L[ℝ] Z} {f : Z → X → M → Y} (hf0 : f 0 0 0 = 0)
    (hf : IsLipschitzSectorBounded W f L_y L_A L_x) (x : X) (A : M) (y : Y) :
    lyapunovDeriv κ W f x A y ≤ -issRate κ * lyapunovV y + issGainA κ L_A * ‖A‖ ^ 2 +
      issGainX κ L_x * ‖x‖ ^ 2 + issResidual κ L_y := by
  let s : ℝ := ‖y‖ ^ 2
  let d : ℝ := s - 1
  have hs_nn : 0 ≤ s := sq_nonneg ‖y‖
  have hLy : 0 ≤ L_y := hf.nonneg_y
  have hy_drive : d * ⟪y, f (W y) x A⟫_ℝ ≤ L_y * |d| * s + (κ / 4) * d ^ 2 * s +
      issGainA κ L_A * ‖A‖ ^ 2 + issGainX κ L_x * ‖x‖ ^ 2 := by
    let u : ℝ := |d| * ‖y‖
    have hu_sq : u ^ 2 = d ^ 2 * s := by simp only [u, s, mul_pow, sq_abs]
    have hcs : d * ⟪y, f (W y) x A⟫_ℝ ≤ L_y * |d| * s + u * (L_A * ‖A‖) + u * (L_x * ‖x‖) := by
      calc d * ⟪y, f (W y) x A⟫_ℝ
        _ ≤ |d| * |⟪y, f (W y) x A⟫_ℝ| := (le_abs_self _).trans_eq (abs_mul _ _)
        _ ≤ |d| * (L_y * ‖y‖ ^ 2 + L_A * ‖y‖ * ‖A‖ + L_x * ‖y‖ * ‖x‖) :=
            mul_le_mul_of_nonneg_left (hf.abs_inner_le hf0 y x A) (abs_nonneg _)
        _ = L_y * |d| * s + u * (L_A * ‖A‖) + u * (L_x * ‖x‖) := by simp only [u, s]; ring
    have hyA : u * (L_A * ‖A‖) ≤ (κ / 8) * u ^ 2 + issGainA κ L_A * ‖A‖ ^ 2 := by
      rw [issGainA_def]
      have hsq : 0 ≤ (κ * u - 4 * L_A * ‖A‖) ^ 2 / (8 * κ) := by positivity
      linarith [show (κ / 8) * u ^ 2 + (2 * L_A ^ 2 / κ) * ‖A‖ ^ 2 - u * (L_A * ‖A‖) =
        (κ * u - 4 * L_A * ‖A‖) ^ 2 / (8 * κ) by field_simp [hκ.ne']; ring]
    have hyX : u * (L_x * ‖x‖) ≤ (κ / 8) * u ^ 2 + issGainX κ L_x * ‖x‖ ^ 2 := by
      rw [issGainX_def]
      have hsq : 0 ≤ (κ * u - 4 * L_x * ‖x‖) ^ 2 / (8 * κ) := by positivity
      linarith [show (κ / 8) * u ^ 2 + (2 * L_x ^ 2 / κ) * ‖x‖ ^ 2 - u * (L_x * ‖x‖) =
        (κ * u - 4 * L_x * ‖x‖) ^ 2 / (8 * κ) by field_simp [hκ.ne']; ring]
    rw [hu_sq] at hyA hyX; linarith
  have hrad : -d * s + L_y * |d| * s - (3 * κ / 4) * d ^ 2 * s + (κ / 2) * d ^ 2 ≤
      issResidual κ L_y := by
    rw [issResidual_def]
    have hc1 : 0 ≤ 8 * L_y ^ 3 / κ ^ 2 := by positivity
    have hc2 : 0 ≤ 1 / 4 + 2 * L_y + κ / 2 := by positivity
    rcases le_total s 2 with hs2 | hs2
    · have hd_abs : |d| ≤ 1 := abs_le.mpr ⟨by simp only [d]; linarith, by simp only [d]; linarith⟩
      have hd_sq : d ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg d) hd_abs 2
      have h1 : -d * s ≤ 1 / 4 := by simp only [d]; nlinarith [sq_nonneg (s - 1 / 2)]
      have hds : |d| * s ≤ 2 := by nlinarith [abs_nonneg d]
      have h2 : L_y * |d| * s ≤ 2 * L_y := by nlinarith
      have h3 : 0 ≤ (3 * κ / 4) * d ^ 2 * s := by positivity
      linarith [show (κ / 2) * d ^ 2 ≤ κ / 2 by nlinarith]
    · have hd_pos : 1 ≤ d := by simp only [d]; linarith
      have hs_le : s ≤ 2 * d := by simp only [d]; linarith
      rw [abs_of_nonneg (zero_le_one.trans hd_pos)]
      have hpoly : -d * s + L_y * d * s - (3 * κ / 4) * d ^ 2 * s + (κ / 2) * d ^ 2 ≤
          s * d * (L_y - (κ / 2) * d) := by
        have h1 : 0 ≤ d * s := by positivity
        have h2 : 0 ≤ (κ / 4) * d ^ 2 * (s - 2) := mul_nonneg (by positivity) (sub_nonneg.mpr hs2)
        linarith [show -d * s + L_y * d * s - (3 * κ / 4) * d ^ 2 * s + (κ / 2) * d ^ 2 =
          -d * s - (κ / 4) * d ^ 2 * (s - 2) + s * d * (L_y - (κ / 2) * d) by ring]
      rcases le_total L_y ((κ / 2) * d) with hB1 | hB2
      · linarith [mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ s * d by positivity)
          (sub_nonpos.mpr hB1)]
      · have hd_up : d ≤ 2 * L_y / κ := (le_div_iff₀ hκ).mpr (by linarith)
        have hs_up : s ≤ 4 * L_y / κ :=
          hs_le.trans ((mul_le_mul_of_nonneg_left hd_up zero_le_two).trans_eq (by ring))
        have hsd : s * d ≤ (4 * L_y / κ) * (2 * L_y / κ) :=
          mul_le_mul hs_up hd_up (zero_le_one.trans hd_pos) (by positivity)
        have hprod : s * d * (L_y - (κ / 2) * d) ≤ 8 * L_y ^ 3 / κ ^ 2 :=
          (mul_le_mul hsd (show L_y - (κ / 2) * d ≤ L_y by nlinarith)
            (sub_nonneg.mpr hB2) (by positivity)).trans_eq (by ring)
        linarith
  rw [lyapunovDeriv_eq_decomp, issRate_def, lyapunovV_def]
  change -d * s + d * ⟪y, f (W y) x A⟫_ℝ - κ * d ^ 2 * s ≤
    -(2 * κ) * ((1 / 4 : ℝ) * d ^ 2) + issGainA κ L_A * ‖A‖ ^ 2 +
      issGainX κ L_x * ‖x‖ ^ 2 + issResidual κ L_y
  linarith

/-- Existential summary of unconditional global practical ISS for `lyapunovDeriv`. -/
theorem exists_lyapunovDeriv_global_practical_iss {κ L_y L_A L_x : ℝ} (hκ : 0 < κ)
    {W : Y →L[ℝ] Z} {f : Z → X → M → Y} (hf0 : f 0 0 0 = 0)
    (hf : IsLipschitzSectorBounded W f L_y L_A L_x) :
    ∃ c C_A C_x C_0 : ℝ, 0 < c ∧ 0 ≤ C_A ∧ 0 ≤ C_x ∧ 0 ≤ C_0 ∧
      ∀ (x : X) (A : M) (y : Y),
        lyapunovDeriv κ W f x A y ≤ -c * lyapunovV y + C_A * ‖A‖ ^ 2 + C_x * ‖x‖ ^ 2 + C_0 :=
  ⟨issRate κ, issGainA κ L_A, issGainX κ L_x, issResidual κ L_y,
    issRate_pos hκ, issGainA_nonneg hκ L_A, issGainX_nonneg hκ L_x,
    issResidual_nonneg hκ hf.nonneg_y, lyapunovDeriv_global_practical_iss hκ hf0 hf⟩

/-- Global practical ISS trajectory bound along `IsFHRNSolutionFrom κ W f x A t₀ y` under bounded
inputs `‖A s‖ ≤ M_A` and `‖x s‖ ≤ M_x`, without assuming any a priori bound `‖y s‖ ≤ R`. -/
theorem lyapunovV_global_iss_trajectory_bound {κ L_y L_A L_x M_A M_x t₀ : ℝ} (hκ : 0 < κ)
    {W : Y →L[ℝ] Z} {f : Z → X → M → Y} (hf0 : f 0 0 0 = 0)
    (hf : IsLipschitzSectorBounded W f L_y L_A L_x)
    {x : ℝ → X} {A : ℝ → M} {y : ℝ → Y} (hy : IsFHRNSolutionFrom κ W f x A t₀ y)
    (hA : ∀ s ∈ Ici t₀, ‖A s‖ ≤ M_A) (hx : ∀ s ∈ Ici t₀, ‖x s‖ ≤ M_x) {t : ℝ} (ht : t₀ ≤ t) :
    lyapunovV (y t) ≤ Real.exp (-issRate κ * (t - t₀)) * lyapunovV (y t₀) +
      (issGainA κ L_A * M_A ^ 2 + issGainX κ L_x * M_x ^ 2 + issResidual κ L_y) / issRate κ := by
  let C_tot : ℝ := issGainA κ L_A * M_A ^ 2 + issGainX κ L_x * M_x ^ 2 + issResidual κ L_y
  have hc_pos : 0 < issRate κ := issRate_pos hκ
  have hC_nn : 0 ≤ C_tot := add_nonneg (add_nonneg
    (mul_nonneg (issGainA_nonneg hκ L_A) (sq_nonneg M_A))
    (mul_nonneg (issGainX_nonneg hκ L_x) (sq_nonneg M_x))) (issResidual_nonneg hκ hf.nonneg_y)
  have hV_cont : ContinuousOn (fun s ↦ lyapunovV (y s)) (Ici t₀) :=
    continuous_lyapunovV.comp_continuousOn hy.continuousOn
  have hV_deriv : ∀ s ∈ Ici t₀, HasDerivWithinAt (fun u ↦ lyapunovV (y u))
      (lyapunovDeriv κ W f (x s) (A s) (y s)) (Ici s) s :=
    fun s hs ↦ (hy.hasDerivWithinAt_lyapunovV hs).mono (Ici_subset_Ici.mpr hs)
  have hV_le : ∀ s ∈ Ici t₀,
      lyapunovDeriv κ W f (x s) (A s) (y s) ≤ -issRate κ * lyapunovV (y s) + C_tot := fun s hs ↦ by
    have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hA s hs) 2)
      (issGainA_nonneg hκ L_A)
    have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hx s hs) 2)
      (issGainX_nonneg hκ L_x)
    linarith [lyapunovDeriv_global_practical_iss hκ hf0 hf (x s) (A s) (y s)]
  have haff := ODE.le_affine_exp_of_hasDerivWithinAt_le hc_pos hV_cont hV_deriv hV_le ht
  nlinarith [div_nonneg hC_nn hc_pos.le, Real.exp_pos (-issRate κ * (t - t₀))]

/-- Uniform state-norm boundedness on `[t₀, ∞)` from `lyapunovV_global_iss_trajectory_bound`. -/
theorem norm_global_iss_trajectory_bound {κ L_y L_A L_x M_A M_x t₀ : ℝ} (hκ : 0 < κ)
    {W : Y →L[ℝ] Z} {f : Z → X → M → Y} (hf0 : f 0 0 0 = 0)
    (hf : IsLipschitzSectorBounded W f L_y L_A L_x)
    {x : ℝ → X} {A : ℝ → M} {y : ℝ → Y} (hy : IsFHRNSolutionFrom κ W f x A t₀ y)
    (hA : ∀ s ∈ Ici t₀, ‖A s‖ ≤ M_A) (hx : ∀ s ∈ Ici t₀, ‖x s‖ ≤ M_x) :
    BddAbove ((fun t : ℝ ↦ ‖y t‖) '' Ici t₀) ∧
      ∀ t ∈ Ici t₀, ‖y t‖ ≤ Real.sqrt (1 + 2 * Real.sqrt (lyapunovV (y t₀) +
        (issGainA κ L_A * M_A ^ 2 + issGainX κ L_x * M_x ^ 2 + issResidual κ L_y) /
          issRate κ)) := by
  let B_V : ℝ := lyapunovV (y t₀) +
    (issGainA κ L_A * M_A ^ 2 + issGainX κ L_x * M_x ^ 2 + issResidual κ L_y) / issRate κ
  let R_y : ℝ := Real.sqrt (1 + 2 * Real.sqrt B_V)
  have hpoint : ∀ t ∈ Ici t₀, ‖y t‖ ≤ R_y := fun t ht ↦ by
    have hVt := lyapunovV_global_iss_trajectory_bound hκ hf0 hf hy hA hx ht
    have hexp_le : Real.exp (-issRate κ * (t - t₀)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (issRate_pos hκ).le) (sub_nonneg.mpr ht))
    have hV_le_BV : lyapunovV (y t) ≤ B_V := by
      linarith [mul_le_mul_of_nonneg_right hexp_le (lyapunovV_nonneg (y t₀))]
    have hnsq : ‖y t‖ ^ 2 ≤ 1 + 2 * Real.sqrt B_V :=
      (norm_sq_le_one_add_two_sqrt_lyapunovV (y t)).trans (by gcongr)
    simpa only [Real.sqrt_sq (norm_nonneg (y t)), R_y] using Real.sqrt_le_sqrt hnsq
  exact ⟨⟨R_y, by rintro _ ⟨t, ht, rfl⟩; exact hpoint t ht⟩, hpoint⟩

end CombinedLyapunovAndISS

/-! ### Shifted and unit ring-attractor Lyapunov convergence -/

section ShiftedRingConvergence

private theorem bernoulli_norm_sq_inv_and_tendsto {u : ℝ → ℝ} {κ c : ℝ}
    (hκ : 0 < κ) (hc : 0 < c) (hu_nn : ∀ t : ℝ, 0 ≤ u t) (hu0 : 0 < u 0)
    (hu : ∀ t : ℝ, HasDerivAt u (-2 * κ * u t * (u t - c)) t) :
    (∀ t : ℝ, 0 ≤ t → (u t)⁻¹ = c⁻¹ + ((u 0)⁻¹ - c⁻¹) * Real.exp (-2 * κ * c * t)) ∧
      Tendsto u atTop (𝓝 c) := by
  have hu_cont : Continuous u := continuous_iff_continuousAt.mpr fun t ↦ (hu t).continuousAt
  have hu_pos : ∀ T : ℝ, 0 ≤ T → 0 < u T := fun T hT ↦ by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (f := fun s ↦ 2 * κ * (u s - c)) (s := Icc 0 T) (by fun_prop)
    let M : ℝ := max B 0
    let φ : ℝ → ℝ := fun s ↦ u s * Real.exp (M * s)
    have hφ : ∀ s : ℝ, HasDerivAt φ ((M - 2 * κ * (u s - c)) * u s * Real.exp (M * s)) s :=
      fun s ↦ by
        have hexp : HasDerivAt (fun r ↦ Real.exp (M * r)) (Real.exp (M * s) * M) s :=
          (((hasDerivAt_id' s).const_mul M).exp).congr_deriv (by ring)
        exact ((hu s).mul hexp).congr_deriv (by ring)
    have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun s ↦ (hφ s).continuousAt
    have h0_le : φ 0 ≤ φ T := monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hφ_cont.continuousOn
      (fun s _ ↦ (hφ s).differentiableAt.differentiableWithinAt) (fun s hs ↦ by
        rw [(hφ s).deriv]
        have hle : 2 * κ * (u s - c) ≤ M := (le_abs_self _).trans
          ((Real.norm_eq_abs _).symm.le.trans ((hB s (interior_subset hs)).trans (le_max_left B 0)))
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hle) (hu_nn s)) (Real.exp_pos _).le)
      ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    simp only [φ, mul_zero, Real.exp_zero, mul_one] at h0_le
    exact pos_of_mul_pos_left (hu0.trans_le h0_le) (Real.exp_pos _).le
  have hformula : ∀ T : ℝ, 0 ≤ T →
      (u T)⁻¹ = c⁻¹ + ((u 0)⁻¹ - c⁻¹) * Real.exp (-2 * κ * c * T) := fun T hT ↦ by
    let ψ : ℝ → ℝ := fun s ↦ ((u s)⁻¹ - c⁻¹) * Real.exp (2 * κ * c * s)
    have hψ_deriv : ∀ s ∈ Icc 0 T, HasDerivAt ψ 0 s := fun s hs ↦ by
      have hus_ne : u s ≠ 0 := (hu_pos s hs.1).ne'
      have hinv : HasDerivAt (fun r ↦ (u r)⁻¹ - c⁻¹)
          (-(-2 * κ * u s * (u s - c)) / (u s) ^ 2) s := ((hu s).inv hus_ne).sub_const c⁻¹
      have hexp : HasDerivAt (fun r ↦ Real.exp (2 * κ * c * r))
          (Real.exp (2 * κ * c * s) * (2 * κ * c)) s :=
        (((hasDerivAt_id' s).const_mul (2 * κ * c)).exp).congr_deriv (by ring)
      exact (hinv.mul hexp).congr_deriv (by field_simp [hus_ne, hc.ne']; ring)
    have hψ_cont : ContinuousOn ψ (Icc 0 T) :=
      fun s hs ↦ (hψ_deriv s hs).continuousAt.continuousWithinAt
    have hψ_le1 : ψ T ≤ ψ 0 := antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hψ_cont
      (fun s hs ↦ (hψ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hψ_deriv s (interior_subset hs)).deriv]) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    have hψ_le2 : ψ 0 ≤ ψ T := monotoneOn_of_deriv_nonneg (convex_Icc 0 T) hψ_cont
      (fun s hs ↦ (hψ_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by rw [(hψ_deriv s (interior_subset hs)).deriv]) ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    have hψ_eq : ψ T = ψ 0 := le_antisymm hψ_le1 hψ_le2
    simp only [ψ, mul_zero, Real.exp_zero, mul_one] at hψ_eq
    have hmul := congrArg (fun r ↦ r * Real.exp (-2 * κ * c * T)) hψ_eq
    rw [mul_assoc, ← Real.exp_add, show 2 * κ * c * T + -2 * κ * c * T = 0 by ring,
      Real.exp_zero, mul_one] at hmul
    linarith
  refine ⟨hformula, ?_⟩
  have hexp_zero : Tendsto (fun t : ℝ ↦ Real.exp (-2 * κ * c * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by nlinarith) tendsto_id)
  have hrhs_tend : Tendsto (fun t : ℝ ↦ c⁻¹ + ((u 0)⁻¹ - c⁻¹) * Real.exp (-2 * κ * c * t))
      atTop (𝓝 c⁻¹) := by simpa using tendsto_const_nhds.add (hexp_zero.const_mul ((u 0)⁻¹ - c⁻¹))
  have hinv_tend : Tendsto (fun t : ℝ ↦ (u t)⁻¹) atTop (𝓝 c⁻¹) := hrhs_tend.congr'
    (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact (hformula t ht).symm)
  have hu_tend := hinv_tend.inv₀ (inv_ne_zero hc.ne')
  rw [inv_inv] at hu_tend
  exact hu_tend.congr' (Eventually.of_forall fun t ↦ inv_inv (u t))

/-- Global nonpositivity and strict off-manifold negativity of the shifted Lyapunov derivative
under skew-symmetric autonomous reentry (`1 < κ`). -/
theorem shifted_ring_lyapunov_deriv_nonpos_and_neg {Y : Type*} [NormedAddCommGroup Y]
    {κ : ℝ} (hκ : 1 < κ) (y : Y) :
    -κ * (‖y‖ ^ 2 - intrinsicRingRadius κ ^ 2) ^ 2 * ‖y‖ ^ 2 ≤ 0 ∧
      (y ≠ 0 → ‖y‖ ≠ intrinsicRingRadius κ →
        -κ * (‖y‖ ^ 2 - intrinsicRingRadius κ ^ 2) ^ 2 * ‖y‖ ^ 2 < 0) := by
  have hκ_pos : 0 < κ := zero_lt_one.trans hκ
  refine ⟨by nlinarith [mul_nonneg (mul_nonneg hκ_pos.le (sq_nonneg
    (‖y‖ ^ 2 - intrinsicRingRadius κ ^ 2))) (sq_nonneg ‖y‖)], fun hy0 hne ↦ ?_⟩
  have hsub_ne : ‖y‖ ^ 2 - intrinsicRingRadius κ ^ 2 ≠ 0 := fun h ↦
    hne ((sq_eq_sq₀ (norm_nonneg y) (intrinsicRingRadius_nonneg κ)).mp (by linarith))
  linarith [mul_pos (mul_pos hκ_pos (sq_pos_of_ne_zero hsub_ne))
    (sq_pos_of_pos (norm_pos_iff.mpr hy0))]

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Exact shifted Lyapunov derivative along `autonomousReentryField γ κ W_a` (`1 ≤ κ`, skew `W_a`).
-/
theorem hasDerivAt_lyapunovVRadius_intrinsicRingRadius_autonomous_skew {γ κ : ℝ} (hκ : 1 ≤ κ)
    {W_a : Y →L[ℝ] Y} (hWa : ∀ v : Y, ⟪v, W_a v⟫_ℝ = 0)
    {y : ℝ → Y} {t : ℝ} (hy : HasDerivAt y (autonomousReentryField γ κ W_a (y t)) t) :
    HasDerivAt (fun s : ℝ ↦ lyapunovVRadius (intrinsicRingRadius κ) (y s))
      (-κ * (‖y t‖ ^ 2 - intrinsicRingRadius κ ^ 2) ^ 2 * ‖y t‖ ^ 2) t := by
  have hκ0 : κ ≠ 0 := (zero_lt_one.trans_le hκ).ne'
  refine (hasDerivAt_lyapunovVRadius_comp (intrinsicRingRadius κ) hy).congr_deriv ?_
  rw [inner_self_autonomousReentryField_of_skew γ κ hWa (y t), sq_intrinsicRingRadius hκ]
  field_simp [hκ0]; ring

private theorem hasDerivAt_norm_sq_shifted_ring {γ κ : ℝ} (hκ : 1 ≤ κ)
    {W_a : Y →L[ℝ] Y} (hWa : ∀ v : Y, ⟪v, W_a v⟫_ℝ = 0)
    {y : ℝ → Y} (hy : ∀ t : ℝ, HasDerivAt y (autonomousReentryField γ κ W_a (y t)) t) (s : ℝ) :
    HasDerivAt (fun r ↦ ‖y r‖ ^ 2)
      (-2 * κ * ‖y s‖ ^ 2 * (‖y s‖ ^ 2 - intrinsicRingRadius κ ^ 2)) s := by
  have hκ0 : κ ≠ 0 := (zero_lt_one.trans_le hκ).ne'
  refine (hasDerivAt_norm_sq_autonomous_skew hWa (hy s)).congr_deriv ?_
  rw [sq_intrinsicRingRadius hκ]; field_simp [hκ0]; ring

/-- Closed-form radial evolution of `(‖y t‖²)⁻¹` along nonzero trajectories of
`autonomousReentryField γ κ W_a` (`1 < κ`, skew-symmetric `W_a`). -/
theorem inv_norm_sq_autonomous_skew_eq {γ κ : ℝ} (hκ : 1 < κ)
    {W_a : Y →L[ℝ] Y} (hWa : ∀ v : Y, ⟪v, W_a v⟫_ℝ = 0)
    {y : ℝ → Y} (hy : ∀ t : ℝ, HasDerivAt y (autonomousReentryField γ κ W_a (y t)) t)
    (hy0 : y 0 ≠ 0) {t : ℝ} (ht : 0 ≤ t) :
    (‖y t‖ ^ 2)⁻¹ = (intrinsicRingRadius κ ^ 2)⁻¹ +
      ((‖y 0‖ ^ 2)⁻¹ - (intrinsicRingRadius κ ^ 2)⁻¹) *
        Real.exp (-2 * κ * intrinsicRingRadius κ ^ 2 * t) :=
  (bernoulli_norm_sq_inv_and_tendsto (zero_lt_one.trans hκ)
    (sq_pos_of_pos (intrinsicRingRadius_pos hκ)) (fun s ↦ sq_nonneg ‖y s‖)
    (sq_pos_of_pos (norm_pos_iff.mpr hy0)) (hasDerivAt_norm_sq_shifted_ring hκ.le hWa hy)).1 t ht

/-- Global radial asymptotic stability of the shifted ring manifold: for `1 < κ` and skew-symmetric
`W_a`, every trajectory of `autonomousReentryField γ κ W_a` with `y 0 ≠ 0` satisfies
`‖y t‖ → intrinsicRingRadius κ` as `t → ∞`. -/
theorem tendsto_norm_intrinsicRingRadius_of_autonomous_skew {γ κ : ℝ} (hκ : 1 < κ)
    {W_a : Y →L[ℝ] Y} (hWa : ∀ v : Y, ⟪v, W_a v⟫_ℝ = 0)
    {y : ℝ → Y} (hy : ∀ t : ℝ, HasDerivAt y (autonomousReentryField γ κ W_a (y t)) t)
    (hy0 : y 0 ≠ 0) : Tendsto (fun t : ℝ ↦ ‖y t‖) atTop (𝓝 (intrinsicRingRadius κ)) := by
  have hsq_tend := (bernoulli_norm_sq_inv_and_tendsto (zero_lt_one.trans hκ)
    (sq_pos_of_pos (intrinsicRingRadius_pos hκ)) (fun s ↦ sq_nonneg ‖y s‖)
    (sq_pos_of_pos (norm_pos_iff.mpr hy0)) (hasDerivAt_norm_sq_shifted_ring hκ.le hWa hy)).2
  have hsqrt := (Real.continuous_sqrt.tendsto (intrinsicRingRadius κ ^ 2)).comp hsq_tend
  rw [Real.sqrt_sq (intrinsicRingRadius_nonneg κ)] at hsqrt
  exact hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg (y t))

/-- Along every nonzero trajectory of `autonomousReentryField γ κ W_a` (`1 < κ`, skew-symmetric
`W_a`), `lyapunovVRadius (intrinsicRingRadius κ) (y t) → 0` as `t → ∞`. -/
theorem tendsto_lyapunovVRadius_zero_of_autonomous_skew {γ κ : ℝ} (hκ : 1 < κ)
    {W_a : Y →L[ℝ] Y} (hWa : ∀ v : Y, ⟪v, W_a v⟫_ℝ = 0)
    {y : ℝ → Y} (hy : ∀ t : ℝ, HasDerivAt y (autonomousReentryField γ κ W_a (y t)) t)
    (hy0 : y 0 ≠ 0) :
    Tendsto (fun t : ℝ ↦ lyapunovVRadius (intrinsicRingRadius κ) (y t)) atTop (𝓝 0) := by
  have hnorm := tendsto_norm_intrinsicRingRadius_of_autonomous_skew hκ hWa hy hy0
  have hsq : Tendsto (fun t : ℝ ↦ (1 / 4 : ℝ) * (‖y t‖ ^ 2 - intrinsicRingRadius κ ^ 2) ^ 2)
      atTop (𝓝 ((1 / 4 : ℝ) * (intrinsicRingRadius κ ^ 2 - intrinsicRingRadius κ ^ 2) ^ 2)) :=
    (((hnorm.pow 2).sub_const _).pow 2).const_mul (1 / 4 : ℝ)
  simpa [sub_self, lyapunovVRadius_def] using hsq

/-- Exact derivative of `lyapunovV (y t)` along `autonomousReentryField 1 κ (id + W_a)` for
skew-symmetric `W_a`. -/
theorem hasDerivAt_lyapunovV_autonomous_id_add_skew {κ : ℝ} {W_a : Y →L[ℝ] Y}
    (hWa : ∀ v : Y, ⟪v, W_a v⟫_ℝ = 0) {y : ℝ → Y} {t : ℝ}
    (hy : HasDerivAt y (autonomousReentryField 1 κ (ContinuousLinearMap.id ℝ Y + W_a) (y t)) t) :
    HasDerivAt (fun s : ℝ ↦ lyapunovV (y s)) (-κ * (‖y t‖ ^ 2 - 1) ^ 2 * ‖y t‖ ^ 2) t := by
  refine (hasDerivAt_lyapunovV_comp hy).congr_deriv ?_
  rw [autonomousReentryField_one_id_add, inner_add_right, hWa (y t), zero_add,
    inner_self_homeostaticField]; ring

/-- Global radial asymptotic stability of the unit sphere `‖y‖ = 1` for
`autonomousReentryField 1 κ (id + W_a)` (`0 < κ`, skew-symmetric `W_a`) from `y 0 ≠ 0`. -/
theorem tendsto_norm_one_of_autonomous_id_add_skew {κ : ℝ} (hκ : 0 < κ)
    {W_a : Y →L[ℝ] Y} (hWa : ∀ v : Y, ⟪v, W_a v⟫_ℝ = 0) {y : ℝ → Y}
    (hy : ∀ t : ℝ,
      HasDerivAt y (autonomousReentryField 1 κ (ContinuousLinearMap.id ℝ Y + W_a) (y t)) t)
    (hy0 : y 0 ≠ 0) :
    Tendsto (fun t : ℝ ↦ ‖y t‖) atTop (𝓝 1) ∧
      Tendsto (fun t : ℝ ↦ lyapunovV (y t)) atTop (𝓝 0) := by
  have hu : ∀ s : ℝ, HasDerivAt (fun r ↦ ‖y r‖ ^ 2)
      (-2 * κ * ‖y s‖ ^ 2 * (‖y s‖ ^ 2 - 1)) s := fun s ↦
    hasDerivAt_norm_sq_homeostatic_skew_flow (γ := 1) hWa
      (by simpa [autonomousReentryField_one_id_add] using hy s)
  have hsq_tend := (bernoulli_norm_sq_inv_and_tendsto hκ zero_lt_one (fun s ↦ sq_nonneg ‖y s‖)
    (sq_pos_of_pos (norm_pos_iff.mpr hy0)) hu).2
  have hsqrt := (Real.continuous_sqrt.tendsto 1).comp hsq_tend
  rw [Real.sqrt_one] at hsqrt
  have hnorm : Tendsto (fun t : ℝ ↦ ‖y t‖) atTop (𝓝 1) :=
    hsqrt.congr fun t ↦ Real.sqrt_sq (norm_nonneg (y t))
  exact ⟨hnorm, by simpa [lyapunovV_def] using
    (((hnorm.pow 2).sub_const 1).pow 2).const_mul (1 / 4 : ℝ)⟩

end ShiftedRingConvergence

/-! ### Fast-weight trace dynamics and coupled nonlinear global ISS -/

section FastWeightAndCoupledISS

section FastWeightDefs

variable {Y X M : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- Continuous-time fast-weight associative trace vector field `Ȧ = -λ A + Φ(y, x)`. -/
def fastWeightField (lam : ℝ) (Φ : Y → X → M) (y : Y) (x : X) (A : M) : M := (-lam) • A + Φ y x
theorem fastWeightField_def (lam : ℝ) (Φ : Y → X → M) (y : Y) (x : X) (A : M) :
    fastWeightField lam Φ y x A = (-lam) • A + Φ y x := by rfl

@[simp, grind =] theorem fastWeightField_zero_trace (lam : ℝ) (Φ : Y → X → M) (y : Y) (x : X) :
    fastWeightField lam Φ y x 0 = Φ y x := by rw [fastWeightField_def, smul_zero, zero_add]
@[simp, grind =] theorem fastWeightField_zero_decay (Φ : Y → X → M) (y : Y) (x : X) (A : M) :
    fastWeightField 0 Φ y x A = Φ y x := by rw [fastWeightField_def, neg_zero, zero_smul, zero_add]

/-- Global trajectory predicate for `A'(t) = -lam • A(t) + Φ(y(t), x(t))`. -/
def IsFastWeightSolution (lam : ℝ) (Φ : Y → X → M) (y : ℝ → Y) (x : ℝ → X) (A : ℝ → M) : Prop :=
  ∀ t : ℝ, HasDerivAt A (fastWeightField lam Φ (y t) (x t) (A t)) t

theorem IsFastWeightSolution_def (lam : ℝ) (Φ : Y → X → M) (y : ℝ → Y) (x : ℝ → X) (A : ℝ → M) :
    IsFastWeightSolution lam Φ y x A =
      ∀ t : ℝ, HasDerivAt A (fastWeightField lam Φ (y t) (x t) (A t)) t := by rfl

@[grind =] theorem isFastWeightSolution_iff (lam : ℝ) (Φ : Y → X → M)
    (y : ℝ → Y) (x : ℝ → X) (A : ℝ → M) : IsFastWeightSolution lam Φ y x A ↔
      ∀ t : ℝ, HasDerivAt A (fastWeightField lam Φ (y t) (x t) (A t)) t := by rfl

theorem IsFastWeightSolution.hasDerivAt {lam : ℝ} {Φ : Y → X → M} {y : ℝ → Y} {x : ℝ → X}
    {A : ℝ → M} (hA : IsFastWeightSolution lam Φ y x A) (t : ℝ) :
    HasDerivAt A (fastWeightField lam Φ (y t) (x t) (A t)) t := hA t

theorem IsFastWeightSolution.continuous {lam : ℝ} {Φ : Y → X → M} {y : ℝ → Y} {x : ℝ → X}
    {A : ℝ → M} (hA : IsFastWeightSolution lam Φ y x A) : Continuous A :=
  continuous_iff_continuousAt.mpr fun t ↦ (hA t).continuousAt

/-- Forward-time trajectory predicate for the fast-weight ODE on `[t₀, ∞)`. -/
def IsFastWeightSolutionFrom (lam : ℝ) (Φ : Y → X → M)
    (y : ℝ → Y) (x : ℝ → X) (t₀ : ℝ) (A : ℝ → M) : Prop :=
  ContinuousOn A (Ici t₀) ∧
    ∀ t ∈ Ici t₀, HasDerivWithinAt A (fastWeightField lam Φ (y t) (x t) (A t)) (Ici t₀) t

theorem IsFastWeightSolutionFrom_def (lam : ℝ) (Φ : Y → X → M)
    (y : ℝ → Y) (x : ℝ → X) (t₀ : ℝ) (A : ℝ → M) :
    IsFastWeightSolutionFrom lam Φ y x t₀ A = (ContinuousOn A (Ici t₀) ∧
      ∀ t ∈ Ici t₀, HasDerivWithinAt A (fastWeightField lam Φ (y t) (x t) (A t)) (Ici t₀) t) :=
  by rfl

@[grind =] theorem isFastWeightSolutionFrom_iff (lam : ℝ) (Φ : Y → X → M)
    (y : ℝ → Y) (x : ℝ → X) (t₀ : ℝ) (A : ℝ → M) :
    IsFastWeightSolutionFrom lam Φ y x t₀ A ↔ ContinuousOn A (Ici t₀) ∧
      ∀ t ∈ Ici t₀, HasDerivWithinAt A (fastWeightField lam Φ (y t) (x t) (A t)) (Ici t₀) t :=
  by rfl

theorem IsFastWeightSolutionFrom.continuousOn {lam : ℝ} {Φ : Y → X → M}
    {y : ℝ → Y} {x : ℝ → X} {t₀ : ℝ} {A : ℝ → M}
    (hA : IsFastWeightSolutionFrom lam Φ y x t₀ A) : ContinuousOn A (Ici t₀) := hA.1

theorem IsFastWeightSolutionFrom.hasDerivWithinAt {lam : ℝ} {Φ : Y → X → M}
    {y : ℝ → Y} {x : ℝ → X} {t₀ : ℝ} {A : ℝ → M}
    (hA : IsFastWeightSolutionFrom lam Φ y x t₀ A) {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt A (fastWeightField lam Φ (y t) (x t) (A t)) (Ici t₀) t := hA.2 t ht

theorem IsFastWeightSolutionFrom.of_hasDerivAt {lam : ℝ} {Φ : Y → X → M}
    {y : ℝ → Y} {x : ℝ → X} {t₀ : ℝ} {A : ℝ → M}
    (hA : ∀ t ∈ Ici t₀, HasDerivAt A (fastWeightField lam Φ (y t) (x t) (A t)) t) :
    IsFastWeightSolutionFrom lam Φ y x t₀ A :=
  ⟨fun t ht ↦ (hA t ht).continuousAt.continuousWithinAt, fun t ht ↦ (hA t ht).hasDerivWithinAt⟩

theorem IsFastWeightSolution.isFastWeightSolutionFrom {lam : ℝ} {Φ : Y → X → M}
    {y : ℝ → Y} {x : ℝ → X} {A : ℝ → M}
    (hA : IsFastWeightSolution lam Φ y x A) (t₀ : ℝ) : IsFastWeightSolutionFrom lam Φ y x t₀ A :=
  IsFastWeightSolutionFrom.of_hasDerivAt fun t _ ↦ hA t

private theorem normTangentPos_fastWeightField_le (lam : ℝ) (Φ : Y → X → M)
    (y : Y) (x : X) (A : M) :
    NormedSpace.normTangentPos A (fastWeightField lam Φ y x A) ≤ -lam * ‖A‖ + ‖Φ y x‖ := by
  rw [fastWeightField_def, NormedSpace.normTangentPos_add_smul_self]
  linarith [NormedSpace.normTangentPos_le_norm A (Φ y x)]

/-- Sharp affine-exponential fast-weight ISS bound on any real normed space `M`: for `0 < lam` and
`‖Φ(y s, x s)‖ ≤ M_Φ` on `[t₀, ∞)`,
`‖A t‖ ≤ exp(-lam * (t - t₀)) * ‖A t₀‖ + (M_Φ / lam) * (1 - exp(-lam * (t - t₀)))`. -/
theorem fastWeight_norm_iss_bound_sharp {lam M_Φ t₀ : ℝ} (hlam : 0 < lam)
    {Φ : Y → X → M} {y : ℝ → Y} {x : ℝ → X} {A : ℝ → M}
    (hA : IsFastWeightSolutionFrom lam Φ y x t₀ A)
    (hΦ : ∀ s ∈ Ici t₀, ‖Φ (y s) (x s)‖ ≤ M_Φ) {t : ℝ} (ht : t₀ ≤ t) :
    ‖A t‖ ≤ Real.exp (-lam * (t - t₀)) * ‖A t₀‖ +
      (M_Φ / lam) * (1 - Real.exp (-lam * (t - t₀))) := by
  have hderiv : ∀ s ∈ Ici t₀, HasDerivWithinAt (fun u ↦ ‖A u‖)
      (NormedSpace.normTangentPos (A s) (fastWeightField lam Φ (y s) (x s) (A s))) (Ici s) s :=
    fun s hs ↦ ODE.hasDerivWithinAt_norm_Ici
      ((hA.hasDerivWithinAt hs).mono (Ici_subset_Ici.mpr hs))
  have hle : ∀ s ∈ Ici t₀,
      NormedSpace.normTangentPos (A s) (fastWeightField lam Φ (y s) (x s) (A s)) ≤
        -lam * ‖A s‖ + M_Φ :=
    fun s hs ↦ (normTangentPos_fastWeightField_le lam Φ (y s) (x s) (A s)).trans
      (by linarith [hΦ s hs])
  linarith [ODE.le_affine_exp_of_hasDerivWithinAt_le hlam hA.continuousOn.norm hderiv hle ht]

/-- Fast-weight exponential ISS bound on any real normed space `M`: for `0 < lam` and
`‖Φ(y s, x s)‖ ≤ M_Φ` on `[t₀, ∞)`, `‖A t‖ ≤ exp(-lam * (t - t₀)) * ‖A t₀‖ + M_Φ / lam`. -/
theorem fastWeight_norm_iss_bound {lam M_Φ t₀ : ℝ} (hlam : 0 < lam)
    {Φ : Y → X → M} {y : ℝ → Y} {x : ℝ → X} {A : ℝ → M}
    (hA : IsFastWeightSolutionFrom lam Φ y x t₀ A)
    (hΦ : ∀ s ∈ Ici t₀, ‖Φ (y s) (x s)‖ ≤ M_Φ) {t : ℝ} (ht : t₀ ≤ t) :
    ‖A t‖ ≤ Real.exp (-lam * (t - t₀)) * ‖A t₀‖ + M_Φ / lam := by
  have hdiv_nn : 0 ≤ M_Φ / lam := div_nonneg ((norm_nonneg _).trans (hΦ t₀ le_rfl)) hlam.le
  nlinarith [fastWeight_norm_iss_bound_sharp hlam hA hΦ ht, Real.exp_pos (-lam * (t - t₀))]

end FastWeightDefs

section CoupledGlobalISS

/-- Coupling weight `(issGainA κ L_A + 1) / lam` balancing fast-weight forcing and decay. -/
def coupledISSWeight (κ lam L_A : ℝ) : ℝ := (issGainA κ L_A + 1) / lam
theorem coupledISSWeight_def (κ lam L_A : ℝ) :
    coupledISSWeight κ lam L_A = (issGainA κ L_A + 1) / lam := by rfl
theorem coupledISSWeight_pos {κ lam : ℝ} (hκ : 0 < κ) (hlam : 0 < lam) (L_A : ℝ) :
    0 < coupledISSWeight κ lam L_A := by
  rw [coupledISSWeight_def]; exact div_pos (by linarith [issGainA_nonneg hκ L_A]) hlam

/-- Coupled quartic-quadratic Lyapunov energy `V(y) + μ ‖A‖²` on `Y × M`. -/
def coupledLyapunovEnergy {Y M : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup M]
    (κ lam L_A : ℝ) (y : Y) (A : M) : ℝ := lyapunovV y + coupledISSWeight κ lam L_A * ‖A‖ ^ 2
theorem coupledLyapunovEnergy_def {Y M : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup M]
    (κ lam L_A : ℝ) (y : Y) (A : M) : coupledLyapunovEnergy κ lam L_A y A =
      lyapunovV y + coupledISSWeight κ lam L_A * ‖A‖ ^ 2 := by rfl
theorem coupledLyapunovEnergy_nonneg {Y M : Type*} [NormedAddCommGroup Y] [NormedAddCommGroup M]
    {κ lam : ℝ} (hκ : 0 < κ) (hlam : 0 < lam) (L_A : ℝ) (y : Y) (A : M) :
    0 ≤ coupledLyapunovEnergy κ lam L_A y A := by
  rw [coupledLyapunovEnergy_def]
  exact add_nonneg (lyapunovV_nonneg y)
    (mul_nonneg (coupledISSWeight_pos hκ hlam L_A).le (sq_nonneg ‖A‖))

/-- Exponential decay rate `min κ (lam / (issGainA κ L_A + 1))` of `coupledLyapunovEnergy`. -/
def coupledISSRate (κ lam L_A : ℝ) : ℝ := min κ (lam / (issGainA κ L_A + 1))
theorem coupledISSRate_def (κ lam L_A : ℝ) :
    coupledISSRate κ lam L_A = min κ (lam / (issGainA κ L_A + 1)) := by rfl
theorem coupledISSRate_pos {κ lam : ℝ} (hκ : 0 < κ) (hlam : 0 < lam) (L_A : ℝ) :
    0 < coupledISSRate κ lam L_A := by
  rw [coupledISSRate_def]; exact lt_min hκ (div_pos hlam (by linarith [issGainA_nonneg hκ L_A]))

/-- Aggregated external-input gain for the coupled `(y, A)` Lyapunov inequality. -/
def coupledISSGainX (κ lam L_A L_x K_x : ℝ) : ℝ :=
  issGainX κ L_x + coupledISSWeight κ lam L_A * (3 * K_x ^ 2 / lam)
theorem coupledISSGainX_def (κ lam L_A L_x K_x : ℝ) : coupledISSGainX κ lam L_A L_x K_x =
    issGainX κ L_x + coupledISSWeight κ lam L_A * (3 * K_x ^ 2 / lam) := by rfl
theorem coupledISSGainX_nonneg {κ lam : ℝ} (hκ : 0 < κ) (hlam : 0 < lam) (L_A L_x K_x : ℝ) :
    0 ≤ coupledISSGainX κ lam L_A L_x K_x := by
  rw [coupledISSGainX_def]
  have h1 := issGainX_nonneg hκ L_x
  have h2 := (coupledISSWeight_pos hκ hlam L_A).le
  positivity

/-- Aggregated practical residual for the coupled `(y, A)` Lyapunov inequality. -/
def coupledISSResidual (κ lam L_y L_A K_y K_0 : ℝ) : ℝ :=
  let μ := coupledISSWeight κ lam L_A
  let η := μ * (3 * K_y ^ 2 / lam)
  issResidual κ L_y + μ * (3 * K_0 ^ 2 / lam) + η + η ^ 2 / κ
theorem coupledISSResidual_def (κ lam L_y L_A K_y K_0 : ℝ) :
    coupledISSResidual κ lam L_y L_A K_y K_0 =
      issResidual κ L_y + coupledISSWeight κ lam L_A * (3 * K_0 ^ 2 / lam) +
        coupledISSWeight κ lam L_A * (3 * K_y ^ 2 / lam) +
        (coupledISSWeight κ lam L_A * (3 * K_y ^ 2 / lam)) ^ 2 / κ := by rfl
theorem coupledISSResidual_nonneg {κ lam L_y : ℝ} (hκ : 0 < κ) (hlam : 0 < lam) (hLy : 0 ≤ L_y)
    (L_A K_y K_0 : ℝ) : 0 ≤ coupledISSResidual κ lam L_y L_A K_y K_0 := by
  rw [coupledISSResidual_def]
  have h1 := issResidual_nonneg hκ hLy
  have h2 := (coupledISSWeight_pos hκ hlam L_A).le
  positivity

variable {Y Z X M : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup X] [NormedAddCommGroup M] [NormedSpace ℝ M]

/-- **Fully coupled nonlinear `(y, A)` global input-to-state stability** on any real inner product
space `Y`, any real normed spaces `Z, M`, and any normed group `X`: under `0 < κ`, `0 < lam`,
`f 0 0 0 = 0`, `IsLipschitzSectorBounded W f L_y L_A L_x`, linear plastic write growth
`‖Φ v u‖ ≤ K_y * ‖v‖ + K_x * ‖u‖ + K_0`, and bounded external drive `‖x s‖ ≤ M_x` on `[t₀, ∞)`,
`coupledLyapunovEnergy`, `lyapunovV (y t)`, `‖y t‖`, and `‖A t‖` are explicitly and uniformly
bounded for all `t ≥ t₀` without any small-gain or a priori radius assumptions on `y` or `A`. -/
theorem coupled_fhrn_global_iss {κ lam L_y L_A L_x K_y K_x K_0 M_x t₀ : ℝ}
    (hκ : 0 < κ) (hlam : 0 < lam)
    {W : Y →L[ℝ] Z} {f : Z → X → M → Y} {Φ : Y → X → M}
    (hf0 : f 0 0 0 = 0) (hf : IsLipschitzSectorBounded W f L_y L_A L_x)
    (hΦ : ∀ (v : Y) (u : X), ‖Φ v u‖ ≤ K_y * ‖v‖ + K_x * ‖u‖ + K_0)
    {x : ℝ → X} {A : ℝ → M} {y : ℝ → Y} (hx : ∀ s ∈ Ici t₀, ‖x s‖ ≤ M_x)
    (hy : IsFHRNSolutionFrom κ W f x A t₀ y) (hA : IsFastWeightSolutionFrom lam Φ y x t₀ A) :
    let α := coupledISSRate κ lam L_A
    let μ := coupledISSWeight κ lam L_A
    let C_in := coupledISSGainX κ lam L_A L_x K_x * M_x ^ 2 +
      coupledISSResidual κ lam L_y L_A K_y K_0
    let B_E := coupledLyapunovEnergy κ lam L_A (y t₀) (A t₀) + C_in / α
    (∀ t ∈ Ici t₀, coupledLyapunovEnergy κ lam L_A (y t) (A t) ≤
      Real.exp (-α * (t - t₀)) * coupledLyapunovEnergy κ lam L_A (y t₀) (A t₀) + C_in / α) ∧
    (∀ t ∈ Ici t₀, lyapunovV (y t) ≤ B_E) ∧
    (∀ t ∈ Ici t₀, ‖y t‖ ≤ Real.sqrt (1 + 2 * Real.sqrt B_E)) ∧
    (∀ t ∈ Ici t₀, ‖A t‖ ≤ Real.sqrt (B_E / μ)) := by
  intro α μ C_in B_E
  have hα_pos : 0 < α := coupledISSRate_pos hκ hlam L_A
  have hμ_pos : 0 < μ := coupledISSWeight_pos hκ hlam L_A
  have hCin_nn : 0 ≤ C_in :=
    add_nonneg (mul_nonneg (coupledISSGainX_nonneg hκ hlam L_A L_x K_x) (sq_nonneg M_x))
      (coupledISSResidual_nonneg hκ hlam hf.nonneg_y L_A K_y K_0)
  let E : ℝ → ℝ := fun s ↦ coupledLyapunovEnergy κ lam L_A (y s) (A s)
  let E' : ℝ → ℝ := fun s ↦ lyapunovDeriv κ W f (x s) (A s) (y s) +
    μ * (2 * ‖A s‖ * NormedSpace.normTangentPos (A s) (fastWeightField lam Φ (y s) (x s) (A s)))
  have hE_cont : ContinuousOn E (Ici t₀) :=
    (continuous_lyapunovV.comp_continuousOn hy.continuousOn).add
      (continuousOn_const.mul (hA.continuousOn.norm.pow 2))
  have hE_deriv : ∀ s ∈ Ici t₀, HasDerivWithinAt E (E' s) (Ici s) s := fun s hs ↦ by
    have hdV := (hy.hasDerivWithinAt_lyapunovV hs).mono (Ici_subset_Ici.mpr hs)
    have hdA_norm := ODE.hasDerivWithinAt_norm_Ici
      ((hA.hasDerivWithinAt hs).mono (Ici_subset_Ici.mpr hs))
    exact hdV.add (((hdA_norm.pow 2).congr_deriv (by push_cast; ring)).const_mul μ)
  have hE_le : ∀ s ∈ Ici t₀, E' s ≤ -α * E s + C_in := fun s hs ↦ by
    have hV_step := lyapunovDeriv_global_practical_iss hκ hf0 hf (x s) (A s) (y s)
    have hAtang := normTangentPos_fastWeightField_le lam Φ (y s) (x s) (A s)
    let B_s : ℝ := K_y * ‖y s‖ + K_x * ‖x s‖ + K_0
    have hAtang_B :
        NormedSpace.normTangentPos (A s) (fastWeightField lam Φ (y s) (x s) (A s)) ≤
          -lam * ‖A s‖ + B_s :=
      hAtang.trans (add_le_add_right (hΦ (y s) (x s)) _)
    have hAsq_step : 2 * ‖A s‖ *
        NormedSpace.normTangentPos (A s) (fastWeightField lam Φ (y s) (x s) (A s)) ≤
        -lam * ‖A s‖ ^ 2 + (3 * K_y ^ 2 / lam) * ‖y s‖ ^ 2 +
          (3 * K_x ^ 2 / lam) * ‖x s‖ ^ 2 + (3 * K_0 ^ 2 / lam) := by
      have h1 : 2 * ‖A s‖ *
          NormedSpace.normTangentPos (A s) (fastWeightField lam Φ (y s) (x s) (A s)) ≤
          -2 * lam * ‖A s‖ ^ 2 + 2 * ‖A s‖ * B_s := by
        linarith [mul_le_mul_of_nonneg_left hAtang_B (by positivity : 0 ≤ 2 * ‖A s‖)]
      have hyoung : 2 * ‖A s‖ * B_s ≤ lam * ‖A s‖ ^ 2 + B_s ^ 2 / lam := by
        have hsq : 0 ≤ (lam * ‖A s‖ - B_s) ^ 2 / lam := by positivity
        linarith [show lam * ‖A s‖ ^ 2 + B_s ^ 2 / lam - 2 * ‖A s‖ * B_s =
          (lam * ‖A s‖ - B_s) ^ 2 / lam by field_simp [hlam.ne']; ring]
      have h3sq : B_s ^ 2 ≤ 3 * K_y ^ 2 * ‖y s‖ ^ 2 + 3 * K_x ^ 2 * ‖x s‖ ^ 2 + 3 * K_0 ^ 2 := by
        nlinarith [sq_nonneg (K_y * ‖y s‖ - K_x * ‖x s‖), sq_nonneg (K_y * ‖y s‖ - K_0),
          sq_nonneg (K_x * ‖x s‖ - K_0)]
      have h3div : B_s ^ 2 / lam ≤ (3 * K_y ^ 2 / lam) * ‖y s‖ ^ 2 +
          (3 * K_x ^ 2 / lam) * ‖x s‖ ^ 2 + (3 * K_0 ^ 2 / lam) := by
        linarith [div_le_div_of_nonneg_right h3sq hlam.le,
          show (3 * K_y ^ 2 * ‖y s‖ ^ 2 + 3 * K_x ^ 2 * ‖x s‖ ^ 2 + 3 * K_0 ^ 2) / lam =
            (3 * K_y ^ 2 / lam) * ‖y s‖ ^ 2 + (3 * K_x ^ 2 / lam) * ‖x s‖ ^ 2 +
              (3 * K_0 ^ 2 / lam) by ring]
      linarith
    have hμ_step := mul_le_mul_of_nonneg_left hAsq_step hμ_pos.le
    let η : ℝ := μ * (3 * K_y ^ 2 / lam)
    have hdom_y : η * ‖y s‖ ^ 2 ≤ κ * lyapunovV (y s) + η + η ^ 2 / κ := by
      rw [lyapunovV_def]
      have hsq : 0 ≤ ((κ / 2) * (‖y s‖ ^ 2 - 1) - η) ^ 2 / κ := by positivity
      linarith [show κ * ((1 / 4 : ℝ) * (‖y s‖ ^ 2 - 1) ^ 2) + η + η ^ 2 / κ - η * ‖y s‖ ^ 2 =
        ((κ / 2) * (‖y s‖ ^ 2 - 1) - η) ^ 2 / κ by field_simp [hκ.ne']; ring]
    have hμ_lam : μ * lam = issGainA κ L_A + 1 := by
      dsimp [μ]; rw [coupledISSWeight_def]; exact div_mul_cancel₀ _ hlam.ne'
    have hA_cancel : issGainA κ L_A * ‖A s‖ ^ 2 - μ * lam * ‖A s‖ ^ 2 = -‖A s‖ ^ 2 := by
      rw [hμ_lam]; ring
    have hα_V : α * lyapunovV (y s) ≤ κ * lyapunovV (y s) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (lyapunovV_nonneg _)
    have hα_A : α * (μ * ‖A s‖ ^ 2) ≤ ‖A s‖ ^ 2 := by
      have hle_min : α ≤ lam / (issGainA κ L_A + 1) := min_le_right _ _
      have hprod : (lam / (issGainA κ L_A + 1)) * μ = 1 := by
        dsimp [μ]; rw [coupledISSWeight_def]
        have hden : issGainA κ L_A + 1 ≠ 0 := by linarith [issGainA_nonneg hκ L_A]
        field_simp [hlam.ne', hden]
      calc α * (μ * ‖A s‖ ^ 2) = (α * μ) * ‖A s‖ ^ 2 := by ring
        _ ≤ ((lam / (issGainA κ L_A + 1)) * μ) * ‖A s‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hle_min hμ_pos.le)
              (sq_nonneg ‖A s‖)
        _ = ‖A s‖ ^ 2 := by rw [hprod, one_mul]
    have hx_gain : coupledISSGainX κ lam L_A L_x K_x * ‖x s‖ ^ 2 ≤
        coupledISSGainX κ lam L_A L_x K_x * M_x ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hx s hs) 2)
        (coupledISSGainX_nonneg hκ hlam L_A L_x K_x)
    dsimp [E', E, C_in, η] at *
    rw [coupledLyapunovEnergy_def, issRate_def, coupledISSGainX_def, coupledISSResidual_def] at *
    linarith
  have hmain : ∀ t ∈ Ici t₀, E t ≤ Real.exp (-α * (t - t₀)) * E t₀ + C_in / α := fun t ht ↦ by
    have haff := ODE.le_affine_exp_of_hasDerivWithinAt_le hα_pos hE_cont hE_deriv hE_le ht
    nlinarith [div_nonneg hCin_nn hα_pos.le, Real.exp_pos (-α * (t - t₀))]
  have hE_le_BE : ∀ t ∈ Ici t₀, E t ≤ B_E := fun t ht ↦ by
    have hexp_le : Real.exp (-α * (t - t₀)) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα_pos.le) (sub_nonneg.mpr ht))
    have hmul := mul_le_mul_of_nonneg_right hexp_le
      (coupledLyapunovEnergy_nonneg hκ hlam L_A (y t₀) (A t₀))
    dsimp [B_E, E] at *; linarith [hmain t ht]
  have hV_bd : ∀ t ∈ Ici t₀, lyapunovV (y t) ≤ B_E := fun t ht ↦ by
    have het := hE_le_BE t ht
    dsimp [E] at het; rw [coupledLyapunovEnergy_def] at het
    linarith [mul_nonneg hμ_pos.le (sq_nonneg ‖A t‖)]
  refine ⟨hmain, hV_bd, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hnsq : ‖y t‖ ^ 2 ≤ 1 + 2 * Real.sqrt B_E :=
      (norm_sq_le_one_add_two_sqrt_lyapunovV (y t)).trans (by gcongr; exact hV_bd t ht)
    simpa only [Real.sqrt_sq (norm_nonneg (y t))] using Real.sqrt_le_sqrt hnsq
  · have het := hE_le_BE t ht
    dsimp [E] at het; rw [coupledLyapunovEnergy_def] at het
    have hAsq : ‖A t‖ ^ 2 ≤ B_E / μ :=
      (le_div_iff₀ hμ_pos).mpr (by linarith [lyapunovV_nonneg (y t)])
    simpa only [Real.sqrt_sq (norm_nonneg (A t))] using Real.sqrt_le_sqrt hAsq

end CoupledGlobalISS

/-! ### Concrete planar Euclidean and `2 × 2` matrix non-vacuity witness -/

section PlanarCoupledWitness

/-- Bounded non-constant sinusoidal external drive `cos(t) e₀ + sin(t) e₁` on
`EuclideanSpace ℝ (Fin 2)`. -/
def planarSinusoidDrive (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  Real.cos t • EuclideanSpace.single 0 (1 : ℝ) + Real.sin t • EuclideanSpace.single 1 (1 : ℝ)

theorem planarSinusoidDrive_def (t : ℝ) :
    planarSinusoidDrive t =
      Real.cos t • EuclideanSpace.single 0 (1 : ℝ) +
        Real.sin t • EuclideanSpace.single 1 (1 : ℝ) := by rfl

@[simp, grind =] theorem norm_planarSinusoidDrive (t : ℝ) : ‖planarSinusoidDrive t‖ = 1 := by
  have hsq : ‖planarSinusoidDrive t‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [planarSinusoidDrive, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      smul_eq_mul, Real.norm_eq_abs, sq_abs]
    norm_num
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- Plastic fast-weight write map `Φ(v, u) = diag(u₀, v₀)` into `Matrix (Fin 2) (Fin 2) ℝ`. -/
def planarPlasticWrite (v u : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (u.ofLp 0) • Matrix.diagonal ![1, 0] + (v.ofLp 0) • Matrix.diagonal ![0, 1]

theorem planarPlasticWrite_def (v u : EuclideanSpace ℝ (Fin 2)) :
    planarPlasticWrite v u =
      (u.ofLp 0) • Matrix.diagonal ![1, 0] + (v.ofLp 0) • Matrix.diagonal ![0, 1] := by rfl

/-- Exact oscillatory fast-weight matrix solution for `Ȧ = -A + Φ(y(t), x(t))` driven by
`planarRingOrbit 1 2` and `planarSinusoidDrive`. -/
def planarFastWeightTrace (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ((1 / 2 : ℝ) * (Real.cos t + Real.sin t)) • Matrix.diagonal ![1, 0] +
    ((intrinsicRingRadius 2 / 2 : ℝ) * (Real.cos t + Real.sin t)) • Matrix.diagonal ![0, 1]

theorem planarFastWeightTrace_def (t : ℝ) :
    planarFastWeightTrace t =
      ((1 / 2 : ℝ) * (Real.cos t + Real.sin t)) • Matrix.diagonal ![1, 0] +
        ((intrinsicRingRadius 2 / 2 : ℝ) * (Real.cos t + Real.sin t)) •
          Matrix.diagonal ![0, 1] := by rfl

/-- Coupled nonlinear forcing `f(z, u, A) = z + (A₀₀ - (1 / 2)(u₀ + u₁)) e₀`. -/
def planarCoupledDrive (z u : EuclideanSpace ℝ (Fin 2)) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  z + (A 0 0 - (1 / 2 : ℝ) * (u.ofLp 0 + u.ofLp 1)) • EuclideanSpace.single 0 (1 : ℝ)

theorem planarCoupledDrive_def (z u : EuclideanSpace ℝ (Fin 2)) (A : Matrix (Fin 2) (Fin 2) ℝ) :
    planarCoupledDrive z u A =
      z + (A 0 0 - (1 / 2 : ℝ) * (u.ofLp 0 + u.ofLp 1)) • EuclideanSpace.single 0 (1 : ℝ) := by
  rfl

/-- Concrete intended-domain joint non-vacuity witness on `Y = EuclideanSpace ℝ (Fin 2)`,
`X = EuclideanSpace ℝ (Fin 2)`, and `M = Matrix (Fin 2) (Fin 2) ℝ` with `κ = 2`, `lam = 1`,
nonzero rotational reentry `planarSkewMatrix`, nontrivial 3-argument forcing `planarCoupledDrive`,
nontrivial plastic write `planarPlasticWrite`, and non-constant sinusoidal input
`planarSinusoidDrive`, simultaneously inhabiting all hypotheses of `coupled_fhrn_global_iss`. -/
theorem coupled_fhrn_iss_planar_witness :
    let W := Matrix.toEuclideanCLM (𝕜 := ℝ) planarSkewMatrix
    0 < (2 : ℝ) ∧
      0 < (1 : ℝ) ∧
      W ≠ 0 ∧
      planarCoupledDrive 0 0 0 = 0 ∧
      planarCoupledDrive (EuclideanSpace.single 0 1) 0 0 ≠ 0 ∧
      planarCoupledDrive 0 (EuclideanSpace.single 0 1) 0 ≠ 0 ∧
      planarCoupledDrive 0 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 ∧
      IsLipschitzSectorBounded W planarCoupledDrive ‖W‖ 1 1 ∧
      (∀ v u : EuclideanSpace ℝ (Fin 2), ‖planarPlasticWrite v u‖ ≤ 1 * ‖v‖ + 1 * ‖u‖ + 0) ∧
      (∀ s ∈ Ici (0 : ℝ), ‖planarSinusoidDrive s‖ ≤ 1) ∧
      planarSinusoidDrive 0 ≠ planarSinusoidDrive (Real.pi / 2) ∧
      planarRingOrbit 1 2 0 ≠ 0 ∧
      planarFastWeightTrace 0 ≠ 0 ∧
      IsFHRNSolutionFrom 2 W planarCoupledDrive planarSinusoidDrive planarFastWeightTrace 0
        (planarRingOrbit 1 2) ∧
      IsFastWeightSolutionFrom 1 planarPlasticWrite (planarRingOrbit 1 2) planarSinusoidDrive 0
        planarFastWeightTrace ∧
      ∃ R_y R_A : ℝ, ∀ t ∈ Ici (0 : ℝ),
        ‖planarRingOrbit 1 2 t‖ ≤ R_y ∧ ‖planarFastWeightTrace t‖ ≤ R_A := by
  intro W
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  let D₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
  let D₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![0, 1]
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have hW_ne : W ≠ 0 := fun h0 ↦ by
    have happ : W e₀ = 0 := by rw [h0]; simp
    have hc1 : (W e₀).ofLp 1 = 1 := by simp [W, e₀, planarSkewMatrix_def, Matrix.mulVec, dotProduct]
    simp [happ] at hc1
  have hf000 : planarCoupledDrive 0 0 0 = 0 := by simp [planarCoupledDrive]
  have hfz_ne : planarCoupledDrive e₀ 0 0 ≠ 0 := fun h ↦ by
    have hc : (planarCoupledDrive e₀ 0 0).ofLp 0 = 1 := by simp [planarCoupledDrive, e₀]
    simp [h] at hc
  have hfu_ne : planarCoupledDrive 0 e₀ 0 ≠ 0 := fun h ↦ by
    have hc : (planarCoupledDrive 0 e₀ 0).ofLp 0 = -(1 / 2 : ℝ) := by simp [planarCoupledDrive, e₀]
    rw [h] at hc; norm_num at hc
  have hfA_ne : planarCoupledDrive 0 0 (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := fun h ↦ by
    have hc : (planarCoupledDrive 0 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).ofLp 0 = 1 := by
      simp [planarCoupledDrive]
    simp [h] at hc
  have hA00_le : ∀ A : Matrix (Fin 2) (Fin 2) ℝ, |A 0 0| ≤ ‖A‖ := fun A ↦ by
    have hinner : ⟪e₀, Matrix.toEuclideanCLM (𝕜 := ℝ) A e₀⟫_ℝ = A 0 0 := by
      rw [Matrix.inner_toEuclideanCLM]; simp [e₀, dotProduct, Matrix.mulVec]
    calc |A 0 0| = |⟪e₀, Matrix.toEuclideanCLM (𝕜 := ℝ) A e₀⟫_ℝ| := by rw [hinner]
      _ ≤ ‖e₀‖ * ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A e₀‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖e₀‖ * (‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ * ‖e₀‖) :=
          mul_le_mul_of_nonneg_left ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm e₀)
            (norm_nonneg _)
      _ = ‖A‖ := by rw [he₀_norm, Matrix.l2_opNorm_toEuclideanCLM]; ring
  have hsec : IsLipschitzSectorBounded W planarCoupledDrive ‖W‖ 1 1 := by
    refine ⟨norm_nonneg W, zero_le_one, zero_le_one, fun y u A ↦ ?_⟩
    rw [hf000, sub_zero, planarCoupledDrive_def]
    have hu0 : |u.ofLp 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 0
    have hu1 : |u.ofLp 1| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 1
    have hsc : |A 0 0 - (1 / 2 : ℝ) * (u.ofLp 0 + u.ofLp 1)| ≤ ‖A‖ + ‖u‖ := by
      calc |A 0 0 - (1 / 2 : ℝ) * (u.ofLp 0 + u.ofLp 1)|
        _ ≤ |A 0 0| + |(1 / 2 : ℝ) * (u.ofLp 0 + u.ofLp 1)| := abs_sub _ _
        _ = |A 0 0| + (1 / 2 : ℝ) * |u.ofLp 0 + u.ofLp 1| := by
            rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        _ ≤ ‖A‖ + (1 / 2 : ℝ) * (|u.ofLp 0| + |u.ofLp 1|) := by
            gcongr; exacts [hA00_le A, abs_add_le _ _]
        _ ≤ ‖A‖ + ‖u‖ := by linarith
    calc ‖W y + (A 0 0 - (1 / 2 : ℝ) * (u.ofLp 0 + u.ofLp 1)) • e₀‖
      _ ≤ ‖W y‖ + ‖(A 0 0 - (1 / 2 : ℝ) * (u.ofLp 0 + u.ofLp 1)) • e₀‖ := norm_add_le _ _
      _ = ‖W y‖ + |A 0 0 - (1 / 2 : ℝ) * (u.ofLp 0 + u.ofLp 1)| := by
          rw [norm_smul, Real.norm_eq_abs, he₀_norm, mul_one]
      _ ≤ ‖W‖ * ‖y‖ + (‖A‖ + ‖u‖) := add_le_add (W.le_opNorm y) hsc
      _ = ‖W‖ * ‖y‖ + 1 * ‖A‖ + 1 * ‖u‖ := by ring
  have hD0_le : ‖D₀‖ ≤ 1 := by
    dsimp [D₀]; rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> norm_num
  have hD1_le : ‖D₁‖ ≤ 1 := by
    dsimp [D₁]; rw [Matrix.l2_opNorm_diagonal]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ by fin_cases i <;> norm_num
  have hΦ_bd : ∀ v u : EuclideanSpace ℝ (Fin 2),
      ‖planarPlasticWrite v u‖ ≤ 1 * ‖v‖ + 1 * ‖u‖ + 0 := fun v u ↦ by
    rw [planarPlasticWrite_def]
    have hv0 : |v.ofLp 0| ≤ ‖v‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v 0
    have hu0 : |u.ofLp 0| ≤ ‖u‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le u 0
    calc ‖(u.ofLp 0) • D₀ + (v.ofLp 0) • D₁‖
      _ ≤ ‖(u.ofLp 0) • D₀‖ + ‖(v.ofLp 0) • D₁‖ := norm_add_le _ _
      _ = |u.ofLp 0| * ‖D₀‖ + |v.ofLp 0| * ‖D₁‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ ‖u‖ * 1 + ‖v‖ * 1 := add_le_add (mul_le_mul hu0 hD0_le (norm_nonneg _) (norm_nonneg _))
          (mul_le_mul hv0 hD1_le (norm_nonneg _) (norm_nonneg _))
      _ = 1 * ‖v‖ + 1 * ‖u‖ + 0 := by ring
  have hx_bd : ∀ s ∈ Ici (0 : ℝ), ‖planarSinusoidDrive s‖ ≤ 1 := fun s _ ↦
    (norm_planarSinusoidDrive s).le
  have hx_nonconst : planarSinusoidDrive 0 ≠ planarSinusoidDrive (Real.pi / 2) := fun h ↦ by
    have hc := congrArg (fun v ↦ v.ofLp 0) h
    simp [planarSinusoidDrive] at hc
  have hy0_ne : planarRingOrbit 1 2 0 ≠ 0 := fun h ↦ by
    have hn : ‖planarRingOrbit 1 2 0‖ = 0 := by simp [h]
    rw [norm_planarRingOrbit] at hn
    linarith [intrinsicRingRadius_pos (by norm_num : (1 : ℝ) < 2)]
  have hA0_ne : planarFastWeightTrace 0 ≠ 0 := fun h ↦ by
    have hc : planarFastWeightTrace 0 0 0 = 0 := by rw [h]; rfl
    simp [planarFastWeightTrace] at hc
  have hy_sol : IsFHRNSolutionFrom 2 W planarCoupledDrive planarSinusoidDrive
      planarFastWeightTrace 0 (planarRingOrbit 1 2) := by
    refine IsFHRNSolutionFrom.of_hasDerivAt fun t _ ↦ ?_
    refine (hasDerivAt_planarRingOrbit 1 (by norm_num : (1 : ℝ) ≤ 2) t).congr_deriv ?_
    rw [autonomousReentryField_def, fhrnField_def, one_smul]
    congr 1; congr 1
    rw [planarCoupledDrive_def]
    have hcancel : planarFastWeightTrace t 0 0 -
        (1 / 2 : ℝ) * ((planarSinusoidDrive t).ofLp 0 + (planarSinusoidDrive t).ofLp 1) = 0 := by
      simp [planarFastWeightTrace, planarSinusoidDrive]
    rw [hcancel, zero_smul, add_zero]
  have hA_sol : IsFastWeightSolutionFrom 1 planarPlasticWrite (planarRingOrbit 1 2)
      planarSinusoidDrive 0 planarFastWeightTrace := by
    refine IsFastWeightSolutionFrom.of_hasDerivAt fun t _ ↦ ?_
    let r : ℝ := intrinsicRingRadius 2
    have hd1 : HasDerivAt (fun s : ℝ ↦ (1 / 2 : ℝ) * (Real.cos s + Real.sin s))
        ((1 / 2 : ℝ) * (-Real.sin t + Real.cos t)) t :=
      ((Real.hasDerivAt_cos t).add (Real.hasDerivAt_sin t)).const_mul (1 / 2 : ℝ)
    have hd2 : HasDerivAt (fun s : ℝ ↦ (r / 2 : ℝ) * (Real.cos s + Real.sin s))
        ((r / 2 : ℝ) * (-Real.sin t + Real.cos t)) t :=
      ((Real.hasDerivAt_cos t).add (Real.hasDerivAt_sin t)).const_mul (r / 2 : ℝ)
    refine ((hd1.smul_const D₀).add (hd2.smul_const D₁)).congr_deriv ?_
    rw [fastWeightField_def, planarFastWeightTrace_def, planarPlasticWrite_def]
    have hu0 : (planarSinusoidDrive t).ofLp 0 = Real.cos t := by simp [planarSinusoidDrive]
    have hv0 : (planarRingOrbit 1 2 t).ofLp 0 = r * Real.cos t := by simp [planarRingOrbit_def, r]
    rw [hu0, hv0]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [D₀, D₁, r] <;> ring
  have hiss := coupled_fhrn_global_iss (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1)
    hf000 hsec hΦ_bd hx_bd hy_sol hA_sol
  exact ⟨by norm_num, by norm_num, hW_ne, hf000, hfz_ne, hfu_ne, hfA_ne, hsec, hΦ_bd, hx_bd,
    hx_nonconst, hy0_ne, hA0_ne, hy_sol, hA_sol, _, _,
    fun t ht ↦ ⟨hiss.2.2.1 t ht, hiss.2.2.2 t ht⟩⟩

end PlanarCoupledWitness

end FastWeightAndCoupledISS

end Papers.arxiv_2512_05158
