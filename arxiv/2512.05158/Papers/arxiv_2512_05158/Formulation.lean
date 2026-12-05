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

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Continuous-Time Formulation of Fast-Weights Homeostatic Reentry Networks

This module formalizes in Lean with standard axioms the discrete-to-continuous formulation of
Fast-Weights Homeostatic Reentry Networks (FHRNs), the antisymmetric-symmetric reentry operator
decomposition and rotational ring-manifold dynamics, and the Oja-rule synaptic normalization
derivation of radial homeostasis from Byung Gyu Chae, *"Continuous-Time Homeostatic Dynamics for
Reentrant Inference Models"* (`arXiv:2512.05158v1`).

## Main declarations

* `Papers.arxiv_2512_05158.fastMemoryTrace`, `Papers.arxiv_2512_05158.rank_fastMemoryTrace_le`:
  low-rank fast associative memory trace `A = Uᵀ * V` and rank bound `rank A ≤ r`.
* `Papers.arxiv_2512_05158.homeostaticGain`,
  `Papers.arxiv_2512_05158.strictAntiOn_homeostaticGain`,
  `Papers.arxiv_2512_05158.homeostaticGain_radial_expansion`,
  `Papers.arxiv_2512_05158.hasDerivAt_homeostaticGain_one`: scalar homeostatic gain modulation
  `g(r) = 1 / (1 + β (r² - 1))`, damping/amplification bounds, strict radial monotonicity, exact
  radial expansion, and derivative `-2β` at unit radius.
* `Papers.arxiv_2512_05158.reentrantSignal`, `Papers.arxiv_2512_05158.reentryInput`,
  `Papers.arxiv_2512_05158.discreteStep`, `Papers.arxiv_2512_05158.effectiveReentryOp`,
  `Papers.arxiv_2512_05158.linearized_reentry_reduction`,
  `Papers.arxiv_2512_05158.discreteStep_taylor_isLittleO`: discrete reentrant input, block update,
  effective intrinsic reentry operator `W_r^⋆ = J_H ∘ W_r`, and Fréchet Taylor reduction.
* `Papers.arxiv_2512_05158.homeostaticFieldRadius`, `Papers.arxiv_2512_05158.homeostaticField`,
  `Papers.arxiv_2512_05158.drivenReentryField`,
  `Papers.arxiv_2512_05158.autonomousReentryField`, `Papers.arxiv_2512_05158.fhrnField`,
  `Papers.arxiv_2512_05158.IsFHRNSolution`, `Papers.arxiv_2512_05158.IsFHRNSolutionFrom`,
  `Papers.arxiv_2512_05158.relaxationStep_drivenReentry_quotient`: radial homeostatic fields,
  continuous-time neural ODE vector fields, trajectory predicates, and Euler relaxation limit.
* `Papers.arxiv_2512_05158.antisymPart`, `Papers.arxiv_2512_05158.symPart`,
  `Papers.arxiv_2512_05158.norm_eq_of_skew_flow`,
  `Papers.arxiv_2512_05158.hasDerivAt_norm_sq_autonomous_skew`,
  `Papers.arxiv_2512_05158.intrinsicRingRadius`,
  `Papers.arxiv_2512_05158.norm_eq_intrinsicRingRadius_of_autonomous_skew`,
  `Papers.arxiv_2512_05158.norm_eq_one_of_autonomous_id_add_skew`,
  `Papers.arxiv_2512_05158.isFHRNSolution_planarRingOrbit`: antisymmetric-symmetric matrix
  splitting, rotational norm conservation, radial ODE and invariant ring manifold, and planar
  periodic ring-orbit witness.
* `Papers.arxiv_2512_05158.ojaScalarRHS`,
  `Papers.arxiv_2512_05158.hasDerivAt_scalar_homeostasis_of_oja`,
  `Papers.arxiv_2512_05158.ojaSynapticField`,
  `Papers.arxiv_2512_05158.hasDerivAt_homeostaticFieldRadius_of_vector_oja`: scalar and
  inner-product-space equivalence between Oja's normalized Hebbian synaptic plasticity rule and
  cubic radial activity homeostasis.

## Source correspondence

* Section 2.1, Fig. 1 caption (`arXivpaper_Chae.tex`, line 96): `fastMemoryTrace`,
  `rank_fastMemoryTrace_le`.
* Section 2.1, Eq. (1) `\label{eq:reentry_input}`, Eq. (2) `\label{eq:g_def}`, Eqs. (3)–(6)
  `\label{eq:taylor_expansion}` (`arXivpaper_Chae.tex`, lines 104–162): `homeostaticGain`,
  `one_sub_le_denom_homeostaticGain`, `reentrantSignal`, `reentryInput`, `discreteStep`,
  `effectiveReentryOp`, `linearized_reentry_reduction`, `discreteStep_taylor_isLittleO`.
* Section 2.1, Eq. (7) `\label{eq:ode_with_drive}`, Eq. (8) `\label{eq:g_homeo}`, Eq. (9)
  `\label{eq:fhrl_final_ode}` (`arXivpaper_Chae.tex`, lines 165–204): `homeostaticFieldRadius`,
  `homeostaticField`, `drivenReentryField`, `autonomousReentryField`, `fhrnField`,
  `IsFHRNSolution`, `IsFHRNSolutionFrom`, `relaxationStep`,
  `relaxationStep_drivenReentry_quotient`.
* Section 3, antisymmetric-symmetric decomposition and ring-attractor flow (`arXivpaper_Chae.tex`,
  lines 330–378): `antisymPart`, `symPart`, `eq_antisymPart_and_symPart_of_decomp`,
  `inner_toEuclideanCLM_antisymPart_self`, `hasDerivAt_norm_sq_of_skew`, `norm_eq_of_skew_flow`,
  `hasDerivAt_norm_sq_autonomous_skew`, `intrinsicRingRadius`,
  `tendsto_intrinsicRingRadius_atTop`, `norm_eq_intrinsicRingRadius_of_autonomous_skew`,
  `antitone_norm_autonomous_skew`, `norm_eq_one_of_homeostatic_skew_flow`,
  `norm_eq_one_of_autonomous_id_add_skew`, `planarRingOrbit`, `isFHRNSolution_planarRingOrbit`.
* Appendix B, Eqs. (S17)–(S23) `\label{eq:oja}`, `\label{eq:fh-homeo}` (`arXivpaper_Chae.tex`,
  lines 866–918):
  `ojaScalarRHS`, `ojaScalarRHS_eq_mul_one_sub_sq`, `hasDerivAt_activation_of_scalar_oja`,
  `hasDerivAt_scalar_homeostasis_of_oja`, `hasDerivAt_homeostaticFieldRadius_of_scalar_oja`,
  `ojaSynapticField`, `hasDerivAt_homeostaticFieldRadius_of_vector_oja`,
  `hasDerivAt_homeostaticField_of_vector_oja`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open scoped Asymptotics InnerProductSpace Matrix RealInnerProductSpace

namespace Papers.arxiv_2512_05158

/-! ### Fast associative memory trace -/

/-- Low-rank fast associative memory matrix `A = Uᵀ * V` formed from factor matrices `U` and `V`. -/
def fastMemoryTrace {r m n : ℕ} (U : Matrix (Fin r) (Fin m) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ := Uᵀ * V

theorem fastMemoryTrace_def {r m n : ℕ} (U : Matrix (Fin r) (Fin m) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) : fastMemoryTrace U V = Uᵀ * V := by rfl

@[simp, grind =]
theorem fastMemoryTrace_apply {r m n : ℕ} (U : Matrix (Fin r) (Fin m) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    fastMemoryTrace U V i j = ∑ k : Fin r, U k i * V k j := by
  simp [fastMemoryTrace, Matrix.mul_apply]

@[simp, grind =]
theorem fastMemoryTrace_transpose {r m n : ℕ} (U : Matrix (Fin r) (Fin m) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) :
    (fastMemoryTrace U V)ᵀ = fastMemoryTrace V U := by
  simp [fastMemoryTrace, Matrix.transpose_mul]

@[simp, grind =]
theorem fastMemoryTrace_zero_left {r m n : ℕ} (V : Matrix (Fin r) (Fin n) ℝ) :
    fastMemoryTrace (0 : Matrix (Fin r) (Fin m) ℝ) V = 0 := by simp [fastMemoryTrace]

@[simp, grind =]
theorem fastMemoryTrace_zero_right {r m n : ℕ} (U : Matrix (Fin r) (Fin m) ℝ) :
    fastMemoryTrace U (0 : Matrix (Fin r) (Fin n) ℝ) = 0 := by simp [fastMemoryTrace]

/-- The matrix rank of the fast associative memory trace `Uᵀ * V` is at most `r`. -/
theorem rank_fastMemoryTrace_le {r m n : ℕ} (U : Matrix (Fin r) (Fin m) ℝ)
    (V : Matrix (Fin r) (Fin n) ℝ) : (fastMemoryTrace U V).rank ≤ r :=
  (Matrix.rank_mul_le_left Uᵀ V).trans Uᵀ.rank_le_width

/-! ### Homeostatic gain modulation -/

/-- Population-level homeostatic gain modulation `g(r) = 1 / (1 + β (r² - 1))`. -/
def homeostaticGain (β r : ℝ) : ℝ := 1 / (1 + β * (r ^ 2 - 1))

theorem homeostaticGain_def (β r : ℝ) :
    homeostaticGain β r = 1 / (1 + β * (r ^ 2 - 1)) := by rfl

@[simp, grind =]
theorem homeostaticGain_one (β : ℝ) : homeostaticGain β 1 = 1 := by simp [homeostaticGain]

/-- Evaluation of `homeostaticGain` at `r = -1`. -/
@[grind =]
theorem homeostaticGain_neg_one (β : ℝ) : homeostaticGain β (-1) = 1 := by simp [homeostaticGain]

@[simp, grind =]
theorem homeostaticGain_zero_left (r : ℝ) : homeostaticGain 0 r = 1 := by simp [homeostaticGain]

@[simp, grind =]
theorem homeostaticGain_neg (β r : ℝ) : homeostaticGain β (-r) = homeostaticGain β r := by
  simp [homeostaticGain]

@[simp, grind =]
theorem homeostaticGain_abs (β r : ℝ) : homeostaticGain β |r| = homeostaticGain β r := by
  simp [homeostaticGain]

/-- Value of `homeostaticGain` at zero activity radius `r = 0`. -/
theorem homeostaticGain_zero_right (β : ℝ) : homeostaticGain β 0 = 1 / (1 - β) := by
  rw [homeostaticGain_def]; ring_nf

/-- For `0 ≤ β`, the denominator `1 + β (r² - 1)` is bounded below uniformly by `1 - β`. -/
theorem one_sub_le_denom_homeostaticGain {β : ℝ} (hβ : 0 ≤ β) (r : ℝ) :
    1 - β ≤ 1 + β * (r ^ 2 - 1) := by linarith [mul_nonneg hβ (sq_nonneg r)]

/-- Positivity of `homeostaticGain β r` whenever `0 < 1 + β * (r ^ 2 - 1)`. -/
theorem homeostaticGain_pos_of_denom_pos {β r : ℝ} (hden : 0 < 1 + β * (r ^ 2 - 1)) :
    0 < homeostaticGain β r := one_div_pos.mpr hden

/-- Positivity of `homeostaticGain β r` in the supercritical regime `1 ≤ |r|` for `0 ≤ β`. -/
theorem homeostaticGain_pos_of_one_le_abs {β r : ℝ} (hβ : 0 ≤ β) (hr : 1 ≤ |r|) :
    0 < homeostaticGain β r := by
  apply homeostaticGain_pos_of_denom_pos
  have hsq : 1 ≤ r ^ 2 := by simpa [sq_abs] using pow_le_pow_left₀ zero_le_one hr 2
  linarith [mul_nonneg hβ (sub_nonneg.mpr hsq)]

/-- Positivity of `homeostaticGain β r` for `0 ≤ β` and `1 ≤ r`. -/
theorem homeostaticGain_pos_of_one_le {β r : ℝ} (hβ : 0 ≤ β) (hr : 1 ≤ r) :
    0 < homeostaticGain β r :=
  homeostaticGain_pos_of_one_le_abs hβ (hr.trans (le_abs_self r))

/-- Global positivity of `homeostaticGain β r` for all `r : ℝ` when `0 ≤ β` and `β < 1`. -/
theorem homeostaticGain_pos_of_lt_one {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (r : ℝ) :
    0 < homeostaticGain β r :=
  homeostaticGain_pos_of_denom_pos (by linarith [one_sub_le_denom_homeostaticGain hβ₀ r])

/-- Global upper bound `homeostaticGain β r ≤ 1 / (1 - β)` when `0 ≤ β` and `β < 1`. -/
theorem homeostaticGain_le_of_lt_one {β : ℝ} (hβ₀ : 0 ≤ β) (hβ₁ : β < 1) (r : ℝ) :
    homeostaticGain β r ≤ 1 / (1 - β) :=
  one_div_le_one_div_of_le (sub_pos.mpr hβ₁) (one_sub_le_denom_homeostaticGain hβ₀ r)

/-- Supercritical damping: for `0 < β` and `1 < |r|`, `homeostaticGain β r < 1`. -/
theorem homeostaticGain_lt_one_of_one_lt_abs {β r : ℝ} (hβ : 0 < β) (hr : 1 < |r|) :
    homeostaticGain β r < 1 := by
  rw [homeostaticGain_def]
  have hsq : 1 < r ^ 2 := by simpa [sq_abs] using pow_lt_pow_left₀ hr zero_le_one two_ne_zero
  have hden : 1 < 1 + β * (r ^ 2 - 1) := by linarith [mul_pos hβ (sub_pos.mpr hsq)]
  exact (div_lt_one (by linarith)).mpr hden

/-- Supercritical damping on `(1, ∞)`: for `0 < β` and `1 < r`, `homeostaticGain β r < 1`. -/
theorem homeostaticGain_lt_one {β r : ℝ} (hβ : 0 < β) (hr : 1 < r) :
    homeostaticGain β r < 1 :=
  homeostaticGain_lt_one_of_one_lt_abs hβ (hr.trans_le (le_abs_self r))

/-- Subcritical amplification: for `0 < β`, `0 ≤ r < 1`, and positive denominator,
`1 < homeostaticGain β r`. -/
theorem one_lt_homeostaticGain {β r : ℝ} (hβ : 0 < β) (hr₀ : 0 ≤ r) (hr₁ : r < 1)
    (hden : 0 < 1 + β * (r ^ 2 - 1)) : 1 < homeostaticGain β r := by
  rw [homeostaticGain_def, one_lt_div hden]
  have hsq : r ^ 2 < 1 := by simpa using pow_lt_pow_left₀ hr₁ hr₀ two_ne_zero
  linarith [mul_neg_of_pos_of_neg hβ (sub_neg.mpr hsq)]

/-- For `0 < β`, `homeostaticGain β` is strictly decreasing on
`{r : ℝ | 0 ≤ r ∧ 0 < 1 + β * (r ^ 2 - 1)}`. -/
theorem strictAntiOn_homeostaticGain {β : ℝ} (hβ : 0 < β) :
    StrictAntiOn (homeostaticGain β) {r : ℝ | 0 ≤ r ∧ 0 < 1 + β * (r ^ 2 - 1)} := by
  intro r₁ hr₁ r₂ _ hlt
  rw [homeostaticGain_def, homeostaticGain_def]
  have hsq : r₁ ^ 2 < r₂ ^ 2 := pow_lt_pow_left₀ hlt hr₁.1 two_ne_zero
  exact one_div_lt_one_div_of_lt hr₁.2
    (by linarith [mul_lt_mul_of_pos_left (sub_lt_sub_right hsq 1) hβ])

/-- Exact algebraic first-order radial expansion of `homeostaticGain β r` around `r² = 1`. -/
theorem homeostaticGain_radial_expansion {β r : ℝ} (hden : 1 + β * (r ^ 2 - 1) ≠ 0) :
    homeostaticGain β r =
      1 - β * (r ^ 2 - 1) + (β * (r ^ 2 - 1)) ^ 2 / (1 + β * (r ^ 2 - 1)) := by
  rw [homeostaticGain_def]; field_simp [hden]; ring

/-- Exact scalar derivative of `homeostaticGain β` at any nonsingular radius `r`. -/
theorem hasDerivAt_homeostaticGain (β : ℝ) {r : ℝ} (hden : 1 + β * (r ^ 2 - 1) ≠ 0) :
    HasDerivAt (homeostaticGain β) (-2 * β * r / (1 + β * (r ^ 2 - 1)) ^ 2) r := by
  have hpoly : HasDerivAt (fun s : ℝ ↦ 1 + β * (s ^ 2 - 1)) (2 * β * r) r :=
    (((hasDerivAt_pow 2 r).sub_const 1).const_mul β |>.const_add 1).congr_deriv
      (by push_cast; ring)
  have hinv : HasDerivAt (fun s : ℝ ↦ (1 + β * (s ^ 2 - 1))⁻¹)
      (-(2 * β * r) / (1 + β * (r ^ 2 - 1)) ^ 2) r := hpoly.inv hden
  have hfun : (fun s : ℝ ↦ (1 + β * (s ^ 2 - 1))⁻¹) = homeostaticGain β := by
    ext s; simp [homeostaticGain, one_div]
  rw [hfun] at hinv
  exact hinv.congr_deriv (by ring)

/-- At the target unit radius `r = 1`, the scalar derivative of `homeostaticGain β` is `-2 * β`. -/
theorem hasDerivAt_homeostaticGain_one (β : ℝ) :
    HasDerivAt (homeostaticGain β) (-2 * β) 1 :=
  (hasDerivAt_homeostaticGain β (r := 1) (by norm_num)).congr_deriv (by ring)

/-! ### Discrete-time reentry update and first-order Fréchet Taylor reduction -/

section DiscreteReentry

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- State-dependent reentrant feedback signal `R(y) = (γ * g(‖y‖)) • W_r y`. -/
def reentrantSignal (γ β : ℝ) (W_r : Y →L[ℝ] X) (y : Y) : X :=
  (γ * homeostaticGain β ‖y‖) • W_r y

theorem reentrantSignal_def (γ β : ℝ) (W_r : Y →L[ℝ] X) (y : Y) :
    reentrantSignal γ β W_r y = (γ * homeostaticGain β ‖y‖) • W_r y := by rfl

@[simp, grind =]
theorem reentrantSignal_zero_gain (β : ℝ) (W_r : Y →L[ℝ] X) (y : Y) :
    reentrantSignal 0 β W_r y = 0 := by simp [reentrantSignal]

@[simp, grind =]
theorem reentrantSignal_zero_state (γ β : ℝ) (W_r : Y →L[ℝ] X) :
    reentrantSignal γ β W_r 0 = 0 := by simp [reentrantSignal]

/-- Exact norm of `reentrantSignal γ β W_r y`. -/
theorem norm_reentrantSignal (γ β : ℝ) (W_r : Y →L[ℝ] X) (y : Y) :
    ‖reentrantSignal γ β W_r y‖ = |γ| * |homeostaticGain β ‖y‖| * ‖W_r y‖ := by
  rw [reentrantSignal_def, norm_smul, Real.norm_eq_abs, abs_mul, mul_assoc]

/-- Operator-norm upper bound on `reentrantSignal γ β W_r y`. -/
theorem norm_reentrantSignal_le (γ β : ℝ) (W_r : Y →L[ℝ] X) (y : Y) :
    ‖reentrantSignal γ β W_r y‖ ≤ |γ| * |homeostaticGain β ‖y‖| * ‖W_r‖ * ‖y‖ := by
  rw [norm_reentrantSignal, mul_assoc (|γ| * |homeostaticGain β ‖y‖|)]
  gcongr; exact W_r.le_opNorm y

/-- Effective discrete-time block input `x = x_ex + γ g(‖y‖) W_r y`. -/
def reentryInput (x_ex : X) (γ β : ℝ) (W_r : Y →L[ℝ] X) (y : Y) : X :=
  x_ex + reentrantSignal γ β W_r y

theorem reentryInput_def (x_ex : X) (γ β : ℝ) (W_r : Y →L[ℝ] X) (y : Y) :
    reentryInput x_ex γ β W_r y = x_ex + reentrantSignal γ β W_r y := by rfl

@[simp, grind =]
theorem reentryInput_zero_gain (x_ex : X) (β : ℝ) (W_r : Y →L[ℝ] X) (y : Y) :
    reentryInput x_ex 0 β W_r y = x_ex := by simp [reentryInput]

@[simp, grind =]
theorem reentryInput_zero_state (x_ex : X) (γ β : ℝ) (W_r : Y →L[ℝ] X) :
    reentryInput x_ex γ β W_r 0 = x_ex := by simp [reentryInput]

/-- One-step discrete FHRN representational recurrence `y⁺ = H(x_ex + γ g(‖y‖) W_r y)`. -/
def discreteStep (H : X → Y) (x_ex : X) (γ β : ℝ) (W_r : Y →L[ℝ] X) (y : Y) : Y :=
  H (reentryInput x_ex γ β W_r y)

theorem discreteStep_def (H : X → Y) (x_ex : X) (γ β : ℝ) (W_r : Y →L[ℝ] X) (y : Y) :
    discreteStep H x_ex γ β W_r y = H (reentryInput x_ex γ β W_r y) := by rfl

@[simp, grind =]
theorem discreteStep_zero_gain (H : X → Y) (x_ex : X) (β : ℝ) (W_r : Y →L[ℝ] X) (y : Y) :
    discreteStep H x_ex 0 β W_r y = H x_ex := by simp [discreteStep]

@[simp, grind =]
theorem discreteStep_zero_state (H : X → Y) (x_ex : X) (γ β : ℝ) (W_r : Y →L[ℝ] X) :
    discreteStep H x_ex γ β W_r 0 = H x_ex := by simp [discreteStep]

/-- Effective intrinsic-space reentry operator `W_r^⋆ = J_H ∘L W_r` on `Y`. -/
def effectiveReentryOp (J_H : X →L[ℝ] Y) (W_r : Y →L[ℝ] X) : Y →L[ℝ] Y := J_H.comp W_r

theorem effectiveReentryOp_def (J_H : X →L[ℝ] Y) (W_r : Y →L[ℝ] X) :
    effectiveReentryOp J_H W_r = J_H.comp W_r := by rfl

@[simp, grind =]
theorem effectiveReentryOp_apply (J_H : X →L[ℝ] Y) (W_r : Y →L[ℝ] X) (y : Y) :
    effectiveReentryOp J_H W_r y = J_H (W_r y) := by rfl

/-- Submultiplicative operator-norm bound `‖W_r^⋆‖ ≤ ‖J_H‖ * ‖W_r‖`. -/
theorem norm_effectiveReentryOp_le (J_H : X →L[ℝ] Y) (W_r : Y →L[ℝ] X) :
    ‖effectiveReentryOp J_H W_r‖ ≤ ‖J_H‖ * ‖W_r‖ := J_H.opNorm_comp_le W_r

/-- Exact algebraic reduction of the linearized block mapping to intrinsic `Y`-space feedback. -/
theorem linearized_reentry_reduction (H : X → Y) (J_H : X →L[ℝ] Y) (x_ex : X)
    (γ β : ℝ) (W_r : Y →L[ℝ] X) (y : Y) :
    H x_ex + J_H (reentrantSignal γ β W_r y) =
      H x_ex + (γ * homeostaticGain β ‖y‖) • effectiveReentryOp J_H W_r y := by
  rw [reentrantSignal_def, map_smul, effectiveReentryOp_apply]

/-- Derivative of `discreteStep` with respect to `γ` at `γ = 0` when `HasFDerivAt H J_H x_ex`. -/
theorem hasDerivAt_discreteStep_zero {H : X → Y} {J_H : X →L[ℝ] Y} {x_ex : X}
    (hH : HasFDerivAt H J_H x_ex) (β : ℝ) (W_r : Y →L[ℝ] X) (y : Y) :
    HasDerivAt (fun γ : ℝ ↦ discreteStep H x_ex γ β W_r y)
      (homeostaticGain β ‖y‖ • effectiveReentryOp J_H W_r y) 0 := by
  let v : X := homeostaticGain β ‖y‖ • W_r y
  have hg : HasDerivAt (fun γ : ℝ ↦ x_ex + γ • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add x_ex
  have hH0 : HasFDerivAt H J_H (x_ex + (0 : ℝ) • v) := by simpa using hH
  have hcomp : HasDerivAt (fun γ : ℝ ↦ H (x_ex + γ • v)) (J_H v) 0 := hH0.comp_hasDerivAt 0 hg
  have heq : (fun γ : ℝ ↦ H (x_ex + γ • v)) = fun γ : ℝ ↦ discreteStep H x_ex γ β W_r y := by
    ext γ; simp [discreteStep, reentryInput, reentrantSignal, v, mul_smul]
  rw [heq] at hcomp
  simpa [v, map_smul, effectiveReentryOp_apply] using hcomp

/-- Rigorous first-order Fréchet Taylor approximation of `discreteStep` as `γ → 0`. -/
theorem discreteStep_taylor_isLittleO {H : X → Y} {J_H : X →L[ℝ] Y} {x_ex : X}
    (hH : HasFDerivAt H J_H x_ex) (β : ℝ) (W_r : Y →L[ℝ] X) (y : Y) :
    (fun γ : ℝ ↦
      discreteStep H x_ex γ β W_r y -
        (H x_ex + (γ * homeostaticGain β ‖y‖) • effectiveReentryOp J_H W_r y)) =o[𝓝 0] id := by
  have ho := hasDerivAt_iff_isLittleO_nhds_zero.mp (hasDerivAt_discreteStep_zero hH β W_r y)
  refine ho.congr' (Eventually.of_forall fun γ ↦ ?_) EventuallyEq.rfl
  simp [mul_smul, sub_add_eq_sub_sub]

end DiscreteReentry

/-! ### Continuous-time FHRN neural ODEs and Euler relaxation limit -/

section ContinuousODE

variable {Y Z X M : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Cubic radial homeostatic vector field `g_{h,θ}(y) = -κ (‖y‖² - θ²) y` with target radius `θ`. -/
def homeostaticFieldRadius (κ θ : ℝ) (y : Y) : Y := (-κ * (‖y‖ ^ 2 - θ ^ 2)) • y

theorem homeostaticFieldRadius_def (κ θ : ℝ) (y : Y) :
    homeostaticFieldRadius κ θ y = (-κ * (‖y‖ ^ 2 - θ ^ 2)) • y := by rfl

@[simp, grind =]
theorem homeostaticFieldRadius_zero_state (κ θ : ℝ) :
    homeostaticFieldRadius κ θ (0 : Y) = 0 := by simp [homeostaticFieldRadius]

@[simp, grind =]
theorem homeostaticFieldRadius_zero_rate (θ : ℝ) (y : Y) :
    homeostaticFieldRadius 0 θ y = 0 := by simp [homeostaticFieldRadius]

/-- On the target sphere `‖y‖ = θ`, `homeostaticFieldRadius κ θ y = 0`. -/
theorem homeostaticFieldRadius_eq_zero_of_norm_eq {κ θ : ℝ} {y : Y} (hy : ‖y‖ = θ) :
    homeostaticFieldRadius κ θ y = 0 := by simp [homeostaticFieldRadius, hy]

/-- Norm identity for `homeostaticFieldRadius κ θ y`. -/
theorem norm_homeostaticFieldRadius (κ θ : ℝ) (y : Y) :
    ‖homeostaticFieldRadius κ θ y‖ = |κ| * |‖y‖ ^ 2 - θ ^ 2| * ‖y‖ := by
  rw [homeostaticFieldRadius_def, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, mul_assoc]

/-- Canonical unit-radius homeostatic vector field `g_h(y) = -κ (‖y‖² - 1) y`. -/
def homeostaticField (κ : ℝ) (y : Y) : Y := (-κ * (‖y‖ ^ 2 - 1)) • y

theorem homeostaticField_def (κ : ℝ) (y : Y) :
    homeostaticField κ y = (-κ * (‖y‖ ^ 2 - 1)) • y := by rfl

/-- `homeostaticField κ` coincides with `homeostaticFieldRadius κ 1` at unit target radius. -/
theorem homeostaticField_eq_radius_one (κ : ℝ) (y : Y) :
    homeostaticField κ y = homeostaticFieldRadius κ 1 y := by
  simp [homeostaticField, homeostaticFieldRadius]

@[simp, grind =]
theorem homeostaticField_zero_state (κ : ℝ) : homeostaticField κ (0 : Y) = 0 := by
  simp [homeostaticField]

@[simp, grind =]
theorem homeostaticField_zero_rate (y : Y) : homeostaticField 0 y = 0 := by
  simp [homeostaticField]

/-- On the homeostatic unit sphere `‖y‖ = 1`, `homeostaticField κ y = 0`. -/
theorem homeostaticField_eq_zero_of_norm_eq_one (κ : ℝ) {y : Y} (hy : ‖y‖ = 1) :
    homeostaticField κ y = 0 := by simp [homeostaticField, hy]

@[simp, grind =]
theorem homeostaticField_neg (κ : ℝ) (y : Y) :
    homeostaticField κ (-y) = -homeostaticField κ y := by simp [homeostaticField]

/-- Exact norm identity `‖homeostaticField κ y‖ = |κ| * |‖y‖² - 1| * ‖y‖`. -/
theorem norm_homeostaticField (κ : ℝ) (y : Y) :
    ‖homeostaticField κ y‖ = |κ| * |‖y‖ ^ 2 - 1| * ‖y‖ := by
  rw [homeostaticField_def, norm_smul, Real.norm_eq_abs, abs_mul, abs_neg, mul_assoc]

/-- Driven continuous-time reentry vector field `-y + γ W_r^⋆ y + g_h(y) + c`. -/
def drivenReentryField (γ κ : ℝ) (W_star : Y →L[ℝ] Y) (c y : Y) : Y :=
  -y + γ • W_star y + homeostaticField κ y + c

theorem drivenReentryField_def (γ κ : ℝ) (W_star : Y →L[ℝ] Y) (c y : Y) :
    drivenReentryField γ κ W_star c y = -y + γ • W_star y + homeostaticField κ y + c := by rfl

/-- Autonomous continuous-time reentry vector field `-y + γ W_r^⋆ y + g_h(y)` (`c = 0`). -/
def autonomousReentryField (γ κ : ℝ) (W_star : Y →L[ℝ] Y) (y : Y) : Y :=
  -y + γ • W_star y + homeostaticField κ y

theorem autonomousReentryField_def (γ κ : ℝ) (W_star : Y →L[ℝ] Y) (y : Y) :
    autonomousReentryField γ κ W_star y = -y + γ • W_star y + homeostaticField κ y := by rfl

@[simp, grind =]
theorem drivenReentryField_zero_drive (γ κ : ℝ) (W_star : Y →L[ℝ] Y) (y : Y) :
    drivenReentryField γ κ W_star 0 y = autonomousReentryField γ κ W_star y := by
  simp [drivenReentryField, autonomousReentryField]

/-- Decomposition of `drivenReentryField` into `autonomousReentryField` plus external drive `c`. -/
theorem drivenReentryField_eq_autonomous_add_drive (γ κ : ℝ) (W_star : Y →L[ℝ] Y) (c y : Y) :
    drivenReentryField γ κ W_star c y = autonomousReentryField γ κ W_star y + c := by rfl

@[simp, grind =]
theorem autonomousReentryField_zero_state (γ κ : ℝ) (W_star : Y →L[ℝ] Y) :
    autonomousReentryField γ κ W_star 0 = 0 := by simp [autonomousReentryField]

@[simp, grind =]
theorem drivenReentryField_zero_state (γ κ : ℝ) (W_star : Y →L[ℝ] Y) (c : Y) :
    drivenReentryField γ κ W_star c 0 = c := by simp [drivenReentryField]

/-- Full coupled continuous-time FHRN vector field `-y + f (W y) x A + g_h(y)`. -/
def fhrnField (κ : ℝ) (W : Y →L[ℝ] Z) (f : Z → X → M → Y) (x : X) (A : M) (y : Y) : Y :=
  -y + f (W y) x A + homeostaticField κ y

theorem fhrnField_def (κ : ℝ) (W : Y →L[ℝ] Z) (f : Z → X → M → Y) (x : X) (A : M) (y : Y) :
    fhrnField κ W f x A y = -y + f (W y) x A + homeostaticField κ y := by rfl

@[simp, grind =]
theorem fhrnField_zero_state (κ : ℝ) (W : Y →L[ℝ] Z) (f : Z → X → M → Y) (x : X) (A : M) :
    fhrnField κ W f x A 0 = f 0 x A := by simp [fhrnField]

/-- `drivenReentryField` as a special case of `fhrnField` with `f z c _ = γ • z + c`. -/
theorem drivenReentryField_eq_fhrnField (γ κ : ℝ) (W_star : Y →L[ℝ] Y) (c y : Y) :
    drivenReentryField γ κ W_star c y =
      fhrnField κ W_star (fun z d (_ : Unit) ↦ γ • z + d) c () y := by
  rw [drivenReentryField_def, fhrnField_def]; abel

/-- `drivenReentryField` with block drive `c = H x_ex` as an instance of `fhrnField`. -/
theorem drivenReentryField_eq_fhrnField_block (H : X → Y) (γ κ : ℝ) (W_star : Y →L[ℝ] Y)
    (x_ex : X) (y : Y) :
    drivenReentryField γ κ W_star (H x_ex) y =
      fhrnField κ W_star (fun z x (_ : Unit) ↦ γ • z + H x) x_ex () y := by
  rw [drivenReentryField_def, fhrnField_def]; abel

/-- `autonomousReentryField` as a special case of `fhrnField` with `f z _ _ = γ • z`. -/
theorem autonomousReentryField_eq_fhrnField (γ κ : ℝ) (W_star : Y →L[ℝ] Y) (y : Y) :
    autonomousReentryField γ κ W_star y =
      fhrnField κ W_star (fun z (_ : Unit) (_ : Unit) ↦ γ • z) () () y := by rfl

/-- Global trajectory predicate for `y'(t) = fhrnField κ W f (x t) (A t) (y t)` on `ℝ`. -/
def IsFHRNSolution (κ : ℝ) (W : Y →L[ℝ] Z) (f : Z → X → M → Y)
    (x : ℝ → X) (A : ℝ → M) (y : ℝ → Y) : Prop :=
  ∀ t : ℝ, HasDerivAt y (fhrnField κ W f (x t) (A t) (y t)) t

theorem IsFHRNSolution_def (κ : ℝ) (W : Y →L[ℝ] Z) (f : Z → X → M → Y)
    (x : ℝ → X) (A : ℝ → M) (y : ℝ → Y) :
    IsFHRNSolution κ W f x A y =
      ∀ t : ℝ, HasDerivAt y (fhrnField κ W f (x t) (A t) (y t)) t := by rfl

@[grind =]
theorem isFHRNSolution_iff (κ : ℝ) (W : Y →L[ℝ] Z) (f : Z → X → M → Y)
    (x : ℝ → X) (A : ℝ → M) (y : ℝ → Y) :
    IsFHRNSolution κ W f x A y ↔
      ∀ t : ℝ, HasDerivAt y (fhrnField κ W f (x t) (A t) (y t)) t := by rfl

/-- Pointwise derivative extraction from `IsFHRNSolution`. -/
theorem IsFHRNSolution.hasDerivAt {κ : ℝ} {W : Y →L[ℝ] Z} {f : Z → X → M → Y}
    {x : ℝ → X} {A : ℝ → M} {y : ℝ → Y} (hy : IsFHRNSolution κ W f x A y) (t : ℝ) :
    HasDerivAt y (fhrnField κ W f (x t) (A t) (y t)) t := hy t

/-- Every global FHRN trajectory is continuous on `ℝ`. -/
theorem IsFHRNSolution.continuous {κ : ℝ} {W : Y →L[ℝ] Z} {f : Z → X → M → Y}
    {x : ℝ → X} {A : ℝ → M} {y : ℝ → Y} (hy : IsFHRNSolution κ W f x A y) :
    Continuous y := continuous_iff_continuousAt.mpr fun t ↦ (hy t).continuousAt

/-- Every global FHRN trajectory is differentiable on `ℝ`. -/
theorem IsFHRNSolution.differentiable {κ : ℝ} {W : Y →L[ℝ] Z} {f : Z → X → M → Y}
    {x : ℝ → X} {A : ℝ → M} {y : ℝ → Y} (hy : IsFHRNSolution κ W f x A y) :
    Differentiable ℝ y := fun t ↦ (hy t).differentiableAt

/-- Forward-time trajectory predicate for the FHRN ODE on `[t₀, ∞)`. -/
def IsFHRNSolutionFrom (κ : ℝ) (W : Y →L[ℝ] Z) (f : Z → X → M → Y)
    (x : ℝ → X) (A : ℝ → M) (t₀ : ℝ) (y : ℝ → Y) : Prop :=
  ContinuousOn y (Ici t₀) ∧
    ∀ t ∈ Ici t₀, HasDerivWithinAt y (fhrnField κ W f (x t) (A t) (y t)) (Ici t₀) t

theorem IsFHRNSolutionFrom_def (κ : ℝ) (W : Y →L[ℝ] Z) (f : Z → X → M → Y)
    (x : ℝ → X) (A : ℝ → M) (t₀ : ℝ) (y : ℝ → Y) :
    IsFHRNSolutionFrom κ W f x A t₀ y =
      (ContinuousOn y (Ici t₀) ∧
        ∀ t ∈ Ici t₀, HasDerivWithinAt y (fhrnField κ W f (x t) (A t) (y t)) (Ici t₀) t) := by rfl

@[grind =]
theorem isFHRNSolutionFrom_iff (κ : ℝ) (W : Y →L[ℝ] Z) (f : Z → X → M → Y)
    (x : ℝ → X) (A : ℝ → M) (t₀ : ℝ) (y : ℝ → Y) :
    IsFHRNSolutionFrom κ W f x A t₀ y ↔
      ContinuousOn y (Ici t₀) ∧
        ∀ t ∈ Ici t₀, HasDerivWithinAt y (fhrnField κ W f (x t) (A t) (y t)) (Ici t₀) t := by rfl

/-- Continuity of a forward-time FHRN trajectory on `[t₀, ∞)`. -/
theorem IsFHRNSolutionFrom.continuousOn {κ : ℝ} {W : Y →L[ℝ] Z} {f : Z → X → M → Y}
    {x : ℝ → X} {A : ℝ → M} {t₀ : ℝ} {y : ℝ → Y}
    (hy : IsFHRNSolutionFrom κ W f x A t₀ y) : ContinuousOn y (Ici t₀) := hy.1

/-- Pointwise `HasDerivWithinAt` extraction from `IsFHRNSolutionFrom`. -/
theorem IsFHRNSolutionFrom.hasDerivWithinAt {κ : ℝ} {W : Y →L[ℝ] Z} {f : Z → X → M → Y}
    {x : ℝ → X} {A : ℝ → M} {t₀ : ℝ} {y : ℝ → Y}
    (hy : IsFHRNSolutionFrom κ W f x A t₀ y) {t : ℝ} (ht : t ∈ Ici t₀) :
    HasDerivWithinAt y (fhrnField κ W f (x t) (A t) (y t)) (Ici t₀) t := hy.2 t ht

/-- Lifting full `HasDerivAt` along `Ici t₀` to `IsFHRNSolutionFrom`. -/
theorem IsFHRNSolutionFrom.of_hasDerivAt {κ : ℝ} {W : Y →L[ℝ] Z} {f : Z → X → M → Y}
    {x : ℝ → X} {A : ℝ → M} {t₀ : ℝ} {y : ℝ → Y}
    (hy : ∀ t ∈ Ici t₀, HasDerivAt y (fhrnField κ W f (x t) (A t) (y t)) t) :
    IsFHRNSolutionFrom κ W f x A t₀ y :=
  ⟨fun t ht ↦ (hy t ht).continuousAt.continuousWithinAt, fun t ht ↦ (hy t ht).hasDerivWithinAt⟩

/-- Restriction of a global `IsFHRNSolution` to any forward ray `[t₀, ∞)`. -/
theorem IsFHRNSolution.isFHRNSolutionFrom {κ : ℝ} {W : Y →L[ℝ] Z} {f : Z → X → M → Y}
    {x : ℝ → X} {A : ℝ → M} {y : ℝ → Y}
    (hy : IsFHRNSolution κ W f x A y) (t₀ : ℝ) : IsFHRNSolutionFrom κ W f x A t₀ y :=
  IsFHRNSolutionFrom.of_hasDerivAt fun t _ ↦ hy t

/-- Discrete Euler relaxation update `y⁺ = (1 - Δt) • y + Δt • v` with step size `Δt`. -/
def relaxationStep (Δt : ℝ) (y v : Y) : Y := (1 - Δt) • y + Δt • v

theorem relaxationStep_def (Δt : ℝ) (y v : Y) :
    relaxationStep Δt y v = (1 - Δt) • y + Δt • v := by rfl

@[simp, grind =]
theorem relaxationStep_zero (y v : Y) : relaxationStep 0 y v = y := by simp [relaxationStep]

@[simp, grind =]
theorem relaxationStep_one (y v : Y) : relaxationStep 1 y v = v := by simp [relaxationStep]

/-- Exact increment `relaxationStep Δt y v - y = Δt • (-y + v)`. -/
theorem relaxationStep_sub_self (Δt : ℝ) (y v : Y) :
    relaxationStep Δt y v - y = Δt • (-y + v) := by
  rw [relaxationStep_def, sub_smul, one_smul, smul_add, smul_neg]; abel

/-- Divided difference of `relaxationStep` recovers `drivenReentryField` for `Δt ≠ 0`. -/
theorem relaxationStep_drivenReentry_quotient {Δt : ℝ} (hΔt : Δt ≠ 0)
    (γ κ : ℝ) (W_star : Y →L[ℝ] Y) (c y : Y) :
    (Δt)⁻¹ • (relaxationStep Δt y (γ • W_star y + homeostaticField κ y + c) - y) =
      drivenReentryField γ κ W_star c y := by
  rw [relaxationStep_sub_self, inv_smul_smul₀ hΔt, drivenReentryField_def]; abel

/-- Small-step limit `Δt → 0` of `relaxationStep` recovering `drivenReentryField`. -/
theorem hasDerivAt_relaxationStep_drivenReentry (γ κ : ℝ) (W_star : Y →L[ℝ] Y) (c y : Y) :
    HasDerivAt
      (fun Δt : ℝ ↦ relaxationStep Δt y (γ • W_star y + homeostaticField κ y + c))
      (drivenReentryField γ κ W_star c y) 0 := by
  let v : Y := γ • W_star y + homeostaticField κ y + c
  have h1 : HasDerivAt (fun Δt : ℝ ↦ (1 - Δt) • y) ((-1 : ℝ) • y) 0 :=
    ((hasDerivAt_id' (0 : ℝ)).const_sub 1).smul_const y
  have h2 : HasDerivAt (fun Δt : ℝ ↦ Δt • v) ((1 : ℝ) • v) 0 :=
    (hasDerivAt_id' (0 : ℝ)).smul_const v
  refine (h1.add h2).congr_deriv ?_
  simp only [neg_smul, one_smul, v, drivenReentryField_def]; abel

end ContinuousODE

section HomeostaticInnerProduct

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

@[simp, grind =]
theorem inner_self_homeostaticFieldRadius (κ θ : ℝ) (y : Y) :
    ⟪y, homeostaticFieldRadius κ θ y⟫_ℝ = -κ * (‖y‖ ^ 2 - θ ^ 2) * ‖y‖ ^ 2 := by
  rw [homeostaticFieldRadius_def, inner_smul_right, real_inner_self_eq_norm_sq]

@[simp, grind =]
theorem inner_homeostaticFieldRadius_self (κ θ : ℝ) (y : Y) :
    ⟪homeostaticFieldRadius κ θ y, y⟫_ℝ = -κ * (‖y‖ ^ 2 - θ ^ 2) * ‖y‖ ^ 2 := by
  rw [real_inner_comm, inner_self_homeostaticFieldRadius]

@[simp, grind =]
theorem inner_self_homeostaticField (κ : ℝ) (y : Y) :
    ⟪y, homeostaticField κ y⟫_ℝ = -κ * (‖y‖ ^ 2 - 1) * ‖y‖ ^ 2 := by
  rw [homeostaticField_def, inner_smul_right, real_inner_self_eq_norm_sq]

@[simp, grind =]
theorem inner_homeostaticField_self (κ : ℝ) (y : Y) :
    ⟪homeostaticField κ y, y⟫_ℝ = -κ * (‖y‖ ^ 2 - 1) * ‖y‖ ^ 2 := by
  rw [real_inner_comm, inner_self_homeostaticField]

/-- General inner product of an arbitrary vector `v` with `homeostaticField κ y`. -/
theorem inner_homeostaticField_right (κ : ℝ) (v y : Y) :
    ⟪v, homeostaticField κ y⟫_ℝ = -κ * (‖y‖ ^ 2 - 1) * ⟪v, y⟫_ℝ := by
  rw [homeostaticField_def, inner_smul_right]

end HomeostaticInnerProduct

/-! ### Antisymmetric-symmetric decomposition, rotational norm conservation, and ring manifold -/

section MatrixDecomposition

variable {n : Type*}

/-- Antisymmetric (skew-symmetric) part `W_a = (1 / 2) • (M - Mᵀ)` of a square real matrix `M`. -/
def antisymPart (M : Matrix n n ℝ) : Matrix n n ℝ := (1 / 2 : ℝ) • (M - Mᵀ)

/-- Symmetric part `W_s = (1 / 2) • (M + Mᵀ)` of a square real matrix `M`. -/
def symPart (M : Matrix n n ℝ) : Matrix n n ℝ := (1 / 2 : ℝ) • (M + Mᵀ)

theorem antisymPart_def (M : Matrix n n ℝ) : antisymPart M = (1 / 2 : ℝ) • (M - Mᵀ) := by rfl

theorem symPart_def (M : Matrix n n ℝ) : symPart M = (1 / 2 : ℝ) • (M + Mᵀ) := by rfl

@[simp, grind =]
theorem antisymPart_apply (M : Matrix n n ℝ) (i j : n) :
    antisymPart M i j = (1 / 2 : ℝ) * (M i j - M j i) := by rfl

@[simp, grind =]
theorem symPart_apply (M : Matrix n n ℝ) (i j : n) :
    symPart M i j = (1 / 2 : ℝ) * (M i j + M j i) := by rfl

@[simp, grind =]
theorem antisymPart_add_symPart (M : Matrix n n ℝ) : antisymPart M + symPart M = M := by
  ext i j; simp only [Matrix.add_apply, antisymPart_apply, symPart_apply]; ring

@[simp, grind =]
theorem symPart_add_antisymPart (M : Matrix n n ℝ) : symPart M + antisymPart M = M := by
  rw [add_comm, antisymPart_add_symPart]

@[simp, grind =]
theorem transpose_antisymPart (M : Matrix n n ℝ) : (antisymPart M)ᵀ = -antisymPart M := by
  ext i j; simp only [Matrix.transpose_apply, Matrix.neg_apply, antisymPart_apply]; ring

@[simp, grind =]
theorem transpose_symPart (M : Matrix n n ℝ) : (symPart M)ᵀ = symPart M := by
  ext i j; simp only [Matrix.transpose_apply, symPart_apply]; ring

/-- `symPart M` is a symmetric matrix (`Matrix.IsSymm`). -/
theorem isSymm_symPart (M : Matrix n n ℝ) : (symPart M).IsSymm := transpose_symPart M

@[simp, grind =]
theorem antisymPart_zero : antisymPart (0 : Matrix n n ℝ) = 0 := by ext i j; simp

@[simp, grind =]
theorem symPart_zero : symPart (0 : Matrix n n ℝ) = 0 := by ext i j; simp

/-- Uniqueness of the decomposition `M = A + S` into skew-symmetric `A` and symmetric `S`. -/
theorem eq_antisymPart_and_symPart_of_decomp {M A S : Matrix n n ℝ}
    (hsum : A + S = M) (hA : Aᵀ = -A) (hS : Sᵀ = S) :
    A = antisymPart M ∧ S = symPart M := by
  have hAt : ∀ i j, A j i = -A i j := fun i j ↦ by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hA i) j
  have hSt : ∀ i j, S j i = S i j := fun i j ↦ by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun hS i) j
  have hM : ∀ i j, M i j = A i j + S i j := fun i j ↦ by
    simpa [Matrix.add_apply] using (congr_fun (congr_fun hsum i) j).symm
  refine ⟨?_, ?_⟩ <;> ext i j
  · simp only [antisymPart_apply, hM i j, hM j i, hAt i j, hSt i j]; ring
  · simp only [symPart_apply, hM i j, hM j i, hAt i j, hSt i j]; ring

@[grind =]
theorem inner_self_toEuclideanCLM_antisymPart [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (y : EuclideanSpace ℝ n) :
    ⟪y, Matrix.toEuclideanCLM (𝕜 := ℝ) (antisymPart M) y⟫_ℝ = 0 := by
  rw [Matrix.inner_toEuclideanCLM]
  simp only [dotProduct, Matrix.mulVec, antisymPart_apply, Finset.mul_sum]
  have hswap :
      (∑ i : n, ∑ j : n, y.ofLp i * (1 / 2 * (M i j - M j i) * y.ofLp j)) =
        -(∑ i : n, ∑ j : n, y.ofLp i * (1 / 2 * (M i j - M j i) * y.ofLp j)) := by
    conv_lhs => rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- Symmetric Euclidean orthogonality `⟪W_a y, y⟫ = 0` for `W_a = toEuclideanCLM (antisymPart M)`.
-/
@[grind =]
theorem inner_toEuclideanCLM_antisymPart_self [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (y : EuclideanSpace ℝ n) :
    ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) (antisymPart M) y, y⟫_ℝ = 0 := by
  rw [real_inner_comm, inner_self_toEuclideanCLM_antisymPart]

end MatrixDecomposition

section RingManifoldDynamics

private theorem eq_zero_of_hasDerivAt_mul_nonneg {z a : ℝ → ℝ} (ha : Continuous a)
    (hz : ∀ t : ℝ, HasDerivAt z (a t * z t) t) (hz0 : z 0 = 0) {T : ℝ} (hT : 0 ≤ T) :
    z T = 0 := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := a) (s := Icc 0 T) ha.continuousOn
  let K : ℝ := max C 0
  let φ : ℝ → ℝ := fun s ↦ z s ^ 2 * Real.exp (-2 * K * s)
  have hφ : ∀ s : ℝ, HasDerivAt φ (2 * (a s - K) * z s ^ 2 * Real.exp (-2 * K * s)) s := fun s ↦ by
    have hz2 : HasDerivAt (fun u : ℝ ↦ z u ^ 2) (2 * a s * z s ^ 2) s :=
      ((hz s).pow 2).congr_deriv (by push_cast; ring)
    have hexp : HasDerivAt (fun u : ℝ ↦ Real.exp (-2 * K * u))
        (Real.exp (-2 * K * s) * (-2 * K)) s :=
      (((hasDerivAt_id' s).const_mul (-2 * K)).exp).congr_deriv (by ring)
    exact (hz2.mul hexp).congr_deriv (by ring)
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun s ↦ (hφ s).continuousAt
  have hφ_anti : AntitoneOn φ (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hφ_cont.continuousOn
      (fun s _ ↦ (hφ s).differentiableAt.differentiableWithinAt) fun s hs ↦ ?_
    rw [(hφ s).deriv]
    have ha_le : a s ≤ K := (le_abs_self (a s)).trans
      ((Real.norm_eq_abs (a s)).symm.le.trans ((hC s (interior_subset hs)).trans (le_max_left C 0)))
    simpa [mul_assoc] using mul_nonpos_of_nonpos_of_nonneg (by linarith : 2 * (a s - K) ≤ 0)
      (mul_nonneg (sq_nonneg (z s)) (Real.exp_pos (-2 * K * s)).le)
  have hφT_zero : z T ^ 2 * Real.exp (-2 * K * T) = 0 := le_antisymm
    ((hφ_anti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT).trans_eq (by simp [φ, hz0]))
    (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
  exact (mul_eq_zero.mp hφT_zero).elim sq_eq_zero_iff.mp fun h ↦ absurd h (Real.exp_ne_zero _)

private theorem eq_zero_of_hasDerivAt_mul {z a : ℝ → ℝ} (ha : Continuous a)
    (hz : ∀ t : ℝ, HasDerivAt z (a t * z t) t) (hz0 : z 0 = 0) (t : ℝ) : z t = 0 := by
  rcases le_or_gt 0 t with ht | ht
  · exact eq_zero_of_hasDerivAt_mul_nonneg ha hz hz0 ht
  · let z' : ℝ → ℝ := fun s ↦ z (-s)
    let a' : ℝ → ℝ := fun s ↦ -a (-s)
    have hz' : ∀ s : ℝ, HasDerivAt z' (a' s * z' s) s := fun s ↦
      ((hz (-s)).comp s (hasDerivAt_id' s).neg).congr_deriv (by simp only [a', z']; ring)
    simpa [z'] using eq_zero_of_hasDerivAt_mul_nonneg (ha.comp continuous_neg).neg hz'
      (by simp [z', hz0]) (neg_nonneg.mpr ht.le)

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Along any trajectory of a purely skew-symmetric flow `y' = W_a y` (`∀ v, ⟪v, W_a v⟫ = 0`),
the squared norm `‖y t‖²` has zero time derivative. -/
theorem hasDerivAt_norm_sq_of_skew {W_a : Y →L[ℝ] Y} (hWa : ∀ v : Y, ⟪v, W_a v⟫_ℝ = 0)
    {y : ℝ → Y} {t : ℝ} (hy : HasDerivAt y (W_a (y t)) t) :
    HasDerivAt (fun s : ℝ ↦ ‖y s‖ ^ 2) 0 t := by simpa [hWa (y t)] using hy.norm_sq

/-- Rotational norm conservation: any global trajectory of a purely skew-symmetric linear operator
`W_a` (`∀ v, ⟪v, W_a v⟫ = 0`) conserves `‖y t‖ = ‖y 0‖` for all `t`. -/
theorem norm_eq_of_skew_flow {W_a : Y →L[ℝ] Y} (hWa : ∀ v : Y, ⟪v, W_a v⟫_ℝ = 0)
    {y : ℝ → Y} (hy : ∀ t : ℝ, HasDerivAt y (W_a (y t)) t) (t : ℝ) : ‖y t‖ = ‖y 0‖ := by
  have hzero : ∀ s : ℝ, HasDerivAt (fun u : ℝ ↦ ‖y u‖ ^ 2 - ‖y 0‖ ^ 2)
      ((0 : ℝ) * (‖y s‖ ^ 2 - ‖y 0‖ ^ 2)) s := fun s ↦ by
    simpa using (hasDerivAt_norm_sq_of_skew hWa (hy s)).sub_const (‖y 0‖ ^ 2)
  have hdiff := eq_zero_of_hasDerivAt_mul continuous_const hzero (sub_self _) t
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_eq_zero.mp hdiff)

/-- Radial inner product of `y` with `autonomousReentryField γ κ W_a y` when `W_a` is
skew-symmetric: the rotational reentry term `γ • W_a y` drops out identically. -/
theorem inner_self_autonomousReentryField_of_skew (γ κ : ℝ) {W_a : Y →L[ℝ] Y}
    (hWa : ∀ v : Y, ⟪v, W_a v⟫_ℝ = 0) (y : Y) :
    ⟪y, autonomousReentryField γ κ W_a y⟫_ℝ = -‖y‖ ^ 2 * (1 + κ * (‖y‖ ^ 2 - 1)) := by
  rw [autonomousReentryField_def, inner_add_right, inner_add_right, inner_neg_right,
    inner_smul_right, hWa y, inner_self_homeostaticField, real_inner_self_eq_norm_sq]; ring

/-- Exact squared-norm ODE along trajectories of the autonomous FHRN flow with skew-symmetric
reentry operator `W_a`: `d/dt ‖y(t)‖² = -2 ‖y(t)‖² (1 + κ (‖y(t)‖² - 1))`. -/
theorem hasDerivAt_norm_sq_autonomous_skew {γ κ : ℝ} {W_a : Y →L[ℝ] Y}
    (hWa : ∀ v : Y, ⟪v, W_a v⟫_ℝ = 0) {y : ℝ → Y} {t : ℝ}
    (hy : HasDerivAt y (autonomousReentryField γ κ W_a (y t)) t) :
    HasDerivAt (fun s : ℝ ↦ ‖y s‖ ^ 2) (-2 * ‖y t‖ ^ 2 * (1 + κ * (‖y t‖ ^ 2 - 1))) t := by
  refine hy.norm_sq.congr_deriv ?_
  rw [inner_self_autonomousReentryField_of_skew γ κ hWa (y t)]; ring

/-- Equilibrium ring radius `r_* = √(1 - 1 / κ)` under skew-symmetric autonomous reentry. -/
def intrinsicRingRadius (κ : ℝ) : ℝ := Real.sqrt (1 - 1 / κ)

theorem intrinsicRingRadius_def (κ : ℝ) : intrinsicRingRadius κ = Real.sqrt (1 - 1 / κ) := by rfl

/-- `intrinsicRingRadius κ` is always nonnegative. -/
theorem intrinsicRingRadius_nonneg (κ : ℝ) : 0 ≤ intrinsicRingRadius κ := Real.sqrt_nonneg _

@[simp, grind =]
theorem intrinsicRingRadius_one : intrinsicRingRadius 1 = 0 := by simp [intrinsicRingRadius]

/-- Strict positivity `0 < intrinsicRingRadius κ` in the supercritical regime `1 < κ`. -/
theorem intrinsicRingRadius_pos {κ : ℝ} (hκ : 1 < κ) : 0 < intrinsicRingRadius κ :=
  Real.sqrt_pos.mpr (by linarith [(div_lt_one (zero_lt_one.trans hκ)).mpr hκ])

/-- Strict upper bound `intrinsicRingRadius κ < 1` for `1 < κ` due to unit leak contraction. -/
theorem intrinsicRingRadius_lt_one {κ : ℝ} (hκ : 1 < κ) : intrinsicRingRadius κ < 1 := by
  have hpos : 0 < 1 / κ := one_div_pos.mpr (zero_lt_one.trans hκ)
  have hdiv : 1 / κ < 1 := (div_lt_one (zero_lt_one.trans hκ)).mpr hκ
  exact (Real.sqrt_lt_sqrt (by linarith) (by linarith)).trans_eq Real.sqrt_one

@[simp, grind =]
theorem sq_intrinsicRingRadius {κ : ℝ} (hκ : 1 ≤ κ) :
    intrinsicRingRadius κ ^ 2 = 1 - 1 / κ :=
  Real.sq_sqrt (by linarith [div_le_one_of_le₀ hκ (zero_le_one.trans hκ)])

/-- Radial balance identity `1 + κ * (intrinsicRingRadius κ ^ 2 - 1) = 0` for `1 ≤ κ`. -/
theorem one_add_mul_sq_intrinsicRingRadius_sub_one {κ : ℝ} (hκ : 1 ≤ κ) :
    1 + κ * (intrinsicRingRadius κ ^ 2 - 1) = 0 := by
  have hκ0 : κ ≠ 0 := (zero_lt_one.trans_le hκ).ne'
  rw [sq_intrinsicRingRadius hκ]; field_simp [hκ0]; ring

/-- As `κ → ∞`, `intrinsicRingRadius κ` converges to the unit shell radius `1`. -/
theorem tendsto_intrinsicRingRadius_atTop : Tendsto intrinsicRingRadius atTop (𝓝 1) := by
  have hinner : Tendsto (fun κ : ℝ ↦ 1 - 1 / κ) atTop (𝓝 (1 - 0)) := by
    simpa only [one_div] using tendsto_const_nhds.sub tendsto_inv_atTop_zero
  have hsqrt : Tendsto (fun κ : ℝ ↦ Real.sqrt (1 - 1 / κ)) atTop (𝓝 (Real.sqrt 1)) :=
    (Real.continuous_sqrt.tendsto 1).comp (by simpa using hinner)
  rw [Real.sqrt_one] at hsqrt
  exact hsqrt.congr fun κ ↦ (intrinsicRingRadius_def κ).symm

/-- Invariance of the ring sphere `‖y t‖ = intrinsicRingRadius κ` (`1 ≤ κ`) under the autonomous
FHRN flow with any skew-symmetric reentry operator `W_a`. -/
theorem norm_eq_intrinsicRingRadius_of_autonomous_skew {γ κ : ℝ} (hκ : 1 ≤ κ)
    {W_a : Y →L[ℝ] Y} (hWa : ∀ v : Y, ⟪v, W_a v⟫_ℝ = 0)
    {y : ℝ → Y} (hy : ∀ t : ℝ, HasDerivAt y (autonomousReentryField γ κ W_a (y t)) t)
    (hy0 : ‖y 0‖ = intrinsicRingRadius κ) (t : ℝ) : ‖y t‖ = intrinsicRingRadius κ := by
  have hκ0 : κ ≠ 0 := (zero_lt_one.trans_le hκ).ne'
  let c : ℝ := intrinsicRingRadius κ ^ 2
  let z : ℝ → ℝ := fun s ↦ ‖y s‖ ^ 2 - c
  let a : ℝ → ℝ := fun s ↦ -2 * κ * ‖y s‖ ^ 2
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun s ↦ (hy s).continuousAt
  have hz : ∀ s : ℝ, HasDerivAt z (a s * z s) s := fun s ↦ by
    refine ((hasDerivAt_norm_sq_autonomous_skew hWa (hy s)).sub_const c).congr_deriv ?_
    simp only [a, z, c, sq_intrinsicRingRadius hκ]; field_simp [hκ0]; ring
  have hzt := eq_zero_of_hasDerivAt_mul (continuous_const.mul (hy_cont.norm.pow 2)) hz
    (by simp [z, c, hy0]) t
  exact (sq_eq_sq₀ (norm_nonneg _) (intrinsicRingRadius_nonneg κ)).mp (sub_eq_zero.mp hzt)

/-- In the subthreshold homeostatic regime `0 ≤ κ ≤ 1`, `‖y t‖` is globally nonincreasing along
every skew-symmetric autonomous reentry trajectory. -/
theorem antitone_norm_autonomous_skew {γ κ : ℝ} (hκ₀ : 0 ≤ κ) (hκ₁ : κ ≤ 1)
    {W_a : Y →L[ℝ] Y} (hWa : ∀ v : Y, ⟪v, W_a v⟫_ℝ = 0)
    {y : ℝ → Y} (hy : ∀ t : ℝ, HasDerivAt y (autonomousReentryField γ κ W_a (y t)) t) :
    Antitone (fun t : ℝ ↦ ‖y t‖) := by
  have hsq_anti : Antitone (fun t : ℝ ↦ ‖y t‖ ^ 2) := by
    refine antitone_of_hasDerivAt_nonpos
      (fun t ↦ hasDerivAt_norm_sq_autonomous_skew hWa (hy t)) fun t ↦ ?_
    have hfac : 0 ≤ 1 + κ * (‖y t‖ ^ 2 - 1) := by
      linarith [add_nonneg (sub_nonneg.mpr hκ₁) (mul_nonneg hκ₀ (sq_nonneg ‖y t‖))]
    have h2 := mul_nonneg (mul_nonneg zero_le_two (sq_nonneg ‖y t‖)) hfac
    change -2 * ‖y t‖ ^ 2 * (1 + κ * (‖y t‖ ^ 2 - 1)) ≤ (0 : ℝ); linarith
  intro t₁ t₂ hle
  simpa only [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt (hsq_anti hle)

/-- Squared-norm ODE along a pure homeostatic-rotational flow `y' = γ • W_a y + g_h(y)`. -/
theorem hasDerivAt_norm_sq_homeostatic_skew_flow {γ κ : ℝ} {W_a : Y →L[ℝ] Y}
    (hWa : ∀ v : Y, ⟪v, W_a v⟫_ℝ = 0) {y : ℝ → Y} {t : ℝ}
    (hy : HasDerivAt y (γ • W_a (y t) + homeostaticField κ (y t)) t) :
    HasDerivAt (fun s : ℝ ↦ ‖y s‖ ^ 2) (-2 * κ * ‖y t‖ ^ 2 * (‖y t‖ ^ 2 - 1)) t := by
  refine hy.norm_sq.congr_deriv ?_
  rw [inner_add_right, inner_smul_right, hWa (y t), inner_self_homeostaticField]; ring

/-- Subthreshold outward radial acceleration (`d/dt ‖y(t)‖² > 0` for `0 < r < 1`) when `0 < κ`. -/
theorem norm_sq_deriv_pos_of_lt_one {κ : ℝ} (hκ : 0 < κ) {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    0 < -2 * κ * r ^ 2 * (r ^ 2 - 1) := by
  have hsq : r ^ 2 < 1 := by simpa using pow_lt_pow_left₀ hr₁ hr₀.le two_ne_zero
  have hpos : 0 < 2 * κ * r ^ 2 := mul_pos (mul_pos zero_lt_two hκ) (sq_pos_of_pos hr₀)
  nlinarith

/-- Suprathreshold inward radial contraction (`d/dt ‖y(t)‖² < 0` for `1 < r`) when `0 < κ`. -/
theorem norm_sq_deriv_neg_of_one_lt {κ : ℝ} (hκ : 0 < κ) {r : ℝ} (hr : 1 < r) :
    -2 * κ * r ^ 2 * (r ^ 2 - 1) < 0 := by
  have hsq : 1 < r ^ 2 := by simpa using pow_lt_pow_left₀ hr zero_le_one two_ne_zero
  have hpos : 0 < 2 * κ * r ^ 2 :=
    mul_pos (mul_pos zero_lt_two hκ) (sq_pos_of_pos (zero_lt_one.trans hr))
  nlinarith

/-- Exact invariance of the unit sphere `‖y t‖ = 1` under `y' = γ • W_a y + homeostaticField κ y`
for any skew-symmetric `W_a`. -/
theorem norm_eq_one_of_homeostatic_skew_flow {γ κ : ℝ} {W_a : Y →L[ℝ] Y}
    (hWa : ∀ v : Y, ⟪v, W_a v⟫_ℝ = 0) {y : ℝ → Y}
    (hy : ∀ t : ℝ, HasDerivAt y (γ • W_a (y t) + homeostaticField κ (y t)) t)
    (hy0 : ‖y 0‖ = 1) (t : ℝ) : ‖y t‖ = 1 := by
  let z : ℝ → ℝ := fun s ↦ ‖y s‖ ^ 2 - 1
  let a : ℝ → ℝ := fun s ↦ -2 * κ * ‖y s‖ ^ 2
  have hy_cont : Continuous y := continuous_iff_continuousAt.mpr fun s ↦ (hy s).continuousAt
  have hz : ∀ s : ℝ, HasDerivAt z (a s * z s) s := fun s ↦
    (hasDerivAt_norm_sq_homeostatic_skew_flow hWa (hy s)).sub_const 1
  have hzt := eq_zero_of_hasDerivAt_mul (continuous_const.mul (hy_cont.norm.pow 2)) hz
    (by simp [z, hy0]) t
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by linarith [sub_eq_zero.mp hzt])

@[simp, grind =]
theorem autonomousReentryField_one_id_add (κ : ℝ) (W_a : Y →L[ℝ] Y) (y : Y) :
    autonomousReentryField 1 κ (ContinuousLinearMap.id ℝ Y + W_a) y =
      W_a y + homeostaticField κ y := by
  rw [autonomousReentryField_def, add_apply, ContinuousLinearMap.id_apply, one_smul]; abel

/-- Exact invariance of the unit sphere `‖y t‖ = 1` for `autonomousReentryField 1 κ (id + W_a)`
when `W_a` is skew-symmetric and symmetric gain `1` balances the unit leak. -/
theorem norm_eq_one_of_autonomous_id_add_skew {κ : ℝ} {W_a : Y →L[ℝ] Y}
    (hWa : ∀ v : Y, ⟪v, W_a v⟫_ℝ = 0) {y : ℝ → Y}
    (hy : ∀ t : ℝ,
      HasDerivAt y (autonomousReentryField 1 κ (ContinuousLinearMap.id ℝ Y + W_a) (y t)) t)
    (hy0 : ‖y 0‖ = 1) (t : ℝ) : ‖y t‖ = 1 :=
  norm_eq_one_of_homeostatic_skew_flow (γ := 1) (κ := κ) hWa
    (fun s ↦ by simpa [autonomousReentryField_one_id_add] using hy s) hy0 t

end RingManifoldDynamics

section PlanarRingWitness

/-- Canonical `2 × 2` skew-symmetric rotation generator on `Fin 2`. -/
def planarSkewMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then 0 else if i < j then -1 else 1

theorem planarSkewMatrix_def :
    planarSkewMatrix = Matrix.of fun i j : Fin 2 ↦ if i = j then 0 else if i < j then -1 else 1 :=
  by rfl

@[simp, grind =]
theorem antisymPart_planarSkewMatrix : antisymPart planarSkewMatrix = planarSkewMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [planarSkewMatrix]

@[simp, grind =]
theorem symPart_planarSkewMatrix : symPart planarSkewMatrix = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [planarSkewMatrix]

/-- Explicit planar periodic trajectory `y(t) = r_*(κ) (cos(γ t) e₀ + sin(γ t) e₁)` on
`EuclideanSpace ℝ (Fin 2)` inhabiting the autonomous FHRN ring manifold. -/
def planarRingOrbit (γ κ t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (intrinsicRingRadius κ * Real.cos (γ * t)) • EuclideanSpace.single 0 1 +
    (intrinsicRingRadius κ * Real.sin (γ * t)) • EuclideanSpace.single 1 1

theorem planarRingOrbit_def (γ κ t : ℝ) :
    planarRingOrbit γ κ t =
      (intrinsicRingRadius κ * Real.cos (γ * t)) • EuclideanSpace.single 0 1 +
        (intrinsicRingRadius κ * Real.sin (γ * t)) • EuclideanSpace.single 1 1 := by rfl

@[simp, grind =]
theorem norm_planarRingOrbit (γ κ t : ℝ) : ‖planarRingOrbit γ κ t‖ = intrinsicRingRadius κ := by
  have hsq : ‖planarRingOrbit γ κ t‖ ^ 2 = intrinsicRingRadius κ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [planarRingOrbit, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul,
      Real.norm_eq_abs, sq_abs]
    norm_num
    linear_combination intrinsicRingRadius κ ^ 2 * Real.cos_sq_add_sin_sq (γ * t)
  exact (sq_eq_sq₀ (norm_nonneg _) (intrinsicRingRadius_nonneg κ)).mp hsq

/-- For `1 ≤ κ`, `planarRingOrbit γ κ` solves the full nonlinear autonomous FHRN neural ODE
generated by `Matrix.toEuclideanCLM planarSkewMatrix` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem hasDerivAt_planarRingOrbit (γ : ℝ) {κ : ℝ} (hκ : 1 ≤ κ) (t : ℝ) :
    HasDerivAt (planarRingOrbit γ κ)
      (autonomousReentryField γ κ
        (Matrix.toEuclideanCLM (𝕜 := ℝ) planarSkewMatrix) (planarRingOrbit γ κ t)) t := by
  let r := intrinsicRingRadius κ
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  have hcos : HasDerivAt (fun s : ℝ ↦ (r * Real.cos (γ * s)) • e₀)
      ((-γ * r * Real.sin (γ * t)) • e₀) t :=
    ((((hasDerivAt_id' t).const_mul γ).cos.const_mul r).congr_deriv (by ring)).smul_const e₀
  have hsin : HasDerivAt (fun s : ℝ ↦ (r * Real.sin (γ * s)) • e₁)
      ((γ * r * Real.cos (γ * t)) • e₁) t :=
    ((((hasDerivAt_id' t).const_mul γ).sin.const_mul r).congr_deriv (by ring)).smul_const e₁
  refine (hcos.add hsin).congr_deriv ?_
  have hrad : -1 + -κ * (r ^ 2 - 1) = 0 := by
    simp only [r]; linarith [one_add_mul_sq_intrinsicRingRadius_sub_one hκ]
  rw [autonomousReentryField_def, homeostaticField_def, norm_planarRingOrbit]
  ext i
  fin_cases i <;> simp [planarRingOrbit, planarSkewMatrix, r, e₀, e₁, Matrix.mulVec]
  · linear_combination (r * Real.cos (γ * t)) * hrad.symm
  · linear_combination (r * Real.sin (γ * t)) * hrad.symm

/-- Non-vacuity witness: for `1 < κ`, `planarRingOrbit γ κ` is a genuine periodic solution of
`IsFHRNSolution` on `EuclideanSpace ℝ (Fin 2)` with `0 < ‖planarRingOrbit γ κ 0‖ < 1`. -/
theorem isFHRNSolution_planarRingOrbit (γ : ℝ) {κ : ℝ} (hκ : 1 < κ) :
    IsFHRNSolution κ (Matrix.toEuclideanCLM (𝕜 := ℝ) planarSkewMatrix)
      (fun z (_ : Unit) (_ : Unit) ↦ γ • z) (fun _ ↦ ()) (fun _ ↦ ()) (planarRingOrbit γ κ) ∧
      0 < ‖planarRingOrbit γ κ 0‖ ∧ ‖planarRingOrbit γ κ 0‖ < 1 :=
  ⟨fun t ↦ by
      rw [← autonomousReentryField_eq_fhrnField]; exact hasDerivAt_planarRingOrbit γ hκ.le t,
    by rw [norm_planarRingOrbit]; exact intrinsicRingRadius_pos hκ,
    by rw [norm_planarRingOrbit]; exact intrinsicRingRadius_lt_one hκ⟩

end PlanarRingWitness

/-! ### Appendix B: From Oja's learning rule to radial homeostasis -/

section OjaEquivalence

/-- Right-hand side `x (w x) - (w x)² w` of Oja's scalar normalized Hebbian weight update. -/
def ojaScalarRHS (x w : ℝ) : ℝ := x * (w * x) - (w * x) ^ 2 * w

theorem ojaScalarRHS_def (x w : ℝ) : ojaScalarRHS x w = x * (w * x) - (w * x) ^ 2 * w := by rfl

/-- Exact cubic factorization `ojaScalarRHS x w = x² w (1 - w²)`. -/
theorem ojaScalarRHS_eq_mul_one_sub_sq (x w : ℝ) :
    ojaScalarRHS x w = x ^ 2 * w * (1 - w ^ 2) := by rw [ojaScalarRHS_def]; ring

@[simp, grind =]
theorem ojaScalarRHS_zero_input (w : ℝ) : ojaScalarRHS 0 w = 0 := by simp [ojaScalarRHS]

@[simp, grind =]
theorem ojaScalarRHS_zero_weight (x : ℝ) : ojaScalarRHS x 0 = 0 := by simp [ojaScalarRHS]

@[simp, grind =]
theorem ojaScalarRHS_one (x : ℝ) : ojaScalarRHS x 1 = 0 := by
  rw [ojaScalarRHS_eq_mul_one_sub_sq]; ring

@[simp, grind =]
theorem ojaScalarRHS_neg_one (x : ℝ) : ojaScalarRHS x (-1) = 0 := by
  rw [ojaScalarRHS_eq_mul_one_sub_sq]; ring

/-- Scalar Oja coordinate transformation: if `w` evolves by `w' = x y - y² w` under constant input
`x` and `y(s) = w(s) x`, then `y' = y (x² - y²)`. -/
theorem hasDerivAt_activation_of_scalar_oja {x : ℝ} {w y : ℝ → ℝ} {t : ℝ}
    (hy : ∀ s : ℝ, y s = w s * x)
    (hw : HasDerivAt w (x * y t - y t ^ 2 * w t) t) :
    HasDerivAt y (y t * (x ^ 2 - y t ^ 2)) t := by
  rw [funext hy]; exact (hw.mul_const x).congr_deriv (by rw [hy t]; ring)

/-- Scalar radial homeostasis from Oja's rule: when `x² = θ²`, `y(s) = w(s) x` satisfies
`y' = -y (y² - θ²)`. -/
theorem hasDerivAt_scalar_homeostasis_of_oja {x θ : ℝ} {w y : ℝ → ℝ} {t : ℝ}
    (hx : x ^ 2 = θ ^ 2) (hy : ∀ s : ℝ, y s = w s * x)
    (hw : HasDerivAt w (x * y t - y t ^ 2 * w t) t) :
    HasDerivAt y (-y t * (y t ^ 2 - θ ^ 2)) t :=
  (hasDerivAt_activation_of_scalar_oja hy hw).congr_deriv (by rw [hx]; ring)

/-- On `ℝ`, scalar Oja weight normalization with `x² = θ²` induces `homeostaticFieldRadius 1 θ`
on `y(s) = w(s) x`. -/
theorem hasDerivAt_homeostaticFieldRadius_of_scalar_oja {x θ : ℝ} {w y : ℝ → ℝ} {t : ℝ}
    (hx : x ^ 2 = θ ^ 2) (hy : ∀ s : ℝ, y s = w s * x)
    (hw : HasDerivAt w (x * y t - y t ^ 2 * w t) t) :
    HasDerivAt y (homeostaticFieldRadius 1 θ (y t)) t :=
  (hasDerivAt_scalar_homeostasis_of_oja hx hy hw).congr_deriv (by
    rw [homeostaticFieldRadius_def, Real.norm_eq_abs, sq_abs, smul_eq_mul]; ring)

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Operator-valued Oja Hebbian-normalization vector field
`κ • ((innerSL ℝ x).smulRight (W x) - ‖W x‖² • W)` on `X →L[ℝ] Y`. -/
def ojaSynapticField (κ : ℝ) (x : X) (W : X →L[ℝ] Y) : X →L[ℝ] Y :=
  κ • ((innerSL ℝ x).smulRight (W x) - ‖W x‖ ^ 2 • W)

theorem ojaSynapticField_def (κ : ℝ) (x : X) (W : X →L[ℝ] Y) :
    ojaSynapticField κ x W = κ • ((innerSL ℝ x).smulRight (W x) - ‖W x‖ ^ 2 • W) := by rfl

@[simp, grind =]
theorem ojaSynapticField_apply_self (κ : ℝ) (x : X) (W : X →L[ℝ] Y) :
    ojaSynapticField κ x W x = homeostaticFieldRadius κ ‖x‖ (W x) := by
  simp only [ojaSynapticField, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, real_inner_self_eq_norm_sq, homeostaticFieldRadius, ← sub_smul, smul_smul]
  congr 1; ring

/-- Vector Oja coordinate equivalence on real inner product spaces: if `W : ℝ → (X →L[ℝ] Y)`
evolves under Oja's normalized Hebbian rule with fixed input `x` (`‖x‖ = θ`) and `y(s) = W(s) x`,
then `HasDerivAt y (homeostaticFieldRadius κ θ (y t)) t`. -/
theorem hasDerivAt_homeostaticFieldRadius_of_vector_oja {κ θ : ℝ} {x : X} (hx : ‖x‖ = θ)
    {W : ℝ → (X →L[ℝ] Y)} {y : ℝ → Y} {t : ℝ}
    (hy : ∀ s : ℝ, y s = W s x)
    (hW : HasDerivAt W (κ • ((innerSL ℝ x).smulRight (y t) - ‖y t‖ ^ 2 • W t)) t) :
    HasDerivAt y (homeostaticFieldRadius κ θ (y t)) t := by
  rw [funext hy]
  refine (hW.clm_apply (hasDerivAt_const t x)).congr_deriv ?_
  simp only [map_zero, add_zero, smul_apply, sub_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, real_inner_self_eq_norm_sq, hx, ← hy t, homeostaticFieldRadius,
    ← sub_smul, smul_smul]
  congr 1; ring

/-- Unit-norm input specialization (`‖x‖ = 1`): vector Oja synaptic plasticity induces the
canonical FHRN radial homeostatic vector field `homeostaticField κ (y t)`. -/
theorem hasDerivAt_homeostaticField_of_vector_oja {κ : ℝ} {x : X} (hx : ‖x‖ = 1)
    {W : ℝ → (X →L[ℝ] Y)} {y : ℝ → Y} {t : ℝ}
    (hy : ∀ s : ℝ, y s = W s x)
    (hW : HasDerivAt W (κ • ((innerSL ℝ x).smulRight (y t) - ‖y t‖ ^ 2 • W t)) t) :
    HasDerivAt y (homeostaticField κ (y t)) t := by
  rw [homeostaticField_eq_radius_one]
  exact hasDerivAt_homeostaticFieldRadius_of_vector_oja hx hy hW

end OjaEquivalence

end Papers.arxiv_2512_05158
