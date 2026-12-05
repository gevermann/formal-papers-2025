
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Fullana, Alejandro Quirós Rodríguez,
   Vincent Le Chenadec, Taraneh Sayadi, "Adjoint-based optimization of the Rayleigh-Bénard
   instability with melting boundary", arXiv:2503.23831, https://arxiv.org/abs/2503.23831.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# L-BFGS Quasi-Newton Method and Boundary Actuator Bases

Formalizes the numerical optimization method and boundary actuator parametrizations from
Section 4 (`\label{sec:results}`) of Fullana, Quirós Rodríguez, Le Chenadec, and Sayadi
(`arXiv:2503.23831v1`): the limited-memory BFGS (L-BFGS) inverse-Hessian rank-two update
(`Algorithm \ref{alg:LBFGS}`), stopping criteria on relative control change, relative objective
change, and gradient norm, and the two boundary temperature actuator bases (`\eqref{eq:basis1}`,
`\eqref{eq:basis2}`) together with their Case 1 and Case 2 benchmark parameterizations.

## Main declarations

- `Papers.«arxiv-2503.23831».lbfgsMemoryLength`,
  `Papers.«arxiv-2503.23831».scaledIdentityInverseHessian`: default L-BFGS history bound `m = 10`
  and scaled-identity initial inverse Hessian approximation (`Algorithm \ref{alg:LBFGS}`).
- `Papers.«arxiv-2503.23831».bfgsInverseUpdate`, `bfgsInverseUpdate_secant`,
  `bfgsInverseUpdate_isSymmetric`, `bfgsInverseUpdate_posDef`, `bfgsSearchDirection`,
  `bfgsSearchDirection_descent`, `lbfgsInverseHessian`: rank-two BFGS / L-BFGS inverse-Hessian
  update, secant equation `H_new y = s`, symmetry preservation, positive-definiteness preservation
  under the secant curvature condition `0 < ⟪s, y⟫`, and strict descent property.
- `Papers.«arxiv-2503.23831».LBFGSStoppingCriteria`: disjunction of relative control change
  `< 10⁻⁸`, relative objective change `< 10⁻⁸`, and gradient norm `< 10⁻⁶`.
- `Papers.«arxiv-2503.23831».basisOneActuator`, `basisOneActuator_neg_of_ne_zero`,
  `case1TargetA1`, `case1TargetA2`: localized `1 - tanh²(2x)` cooling actuator (`\eqref{eq:basis1}`)
  and Case 1 target coefficients.
- `Papers.«arxiv-2503.23831».basisTwoActuator`, `basisTwoActuator_periodic`,
  `abs_basisTwoActuator_le`, `case2TargetCoeffs`, `basisTwoActuator_case2Target`: `1`-periodic
  trigonometric polynomial actuator (`\eqref{eq:basis2}`) and Case 2 constant-flux (`w = -1`)
  target identity.

## Source correspondence

- `RB.tex` (`\label{sec:results}`):
  - Stopping criteria (lines 553–557): `relControlCriterion`, `relObjectiveCriterion`,
    `gradNormCriterion`, `LBFGSStoppingCriteria`.
  - `Algorithm \ref{alg:LBFGS}` (lines 559–588): `lbfgsMemoryLength`,
    `scaledIdentityInverseHessian`, `bfgsInverseUpdate`, `bfgsInverseUpdate_secant`,
    `bfgsInverseUpdate_isSymmetric`, `bfgsInverseUpdate_posDef`, `bfgsSearchDirection_descent`,
    `lbfgsInverseHessian`.
  - `\eqref{eq:basis1}` and Case 1 setup (lines 591–596): `basisOneActuator`,
    `one_sub_tanh_sq_eq_inv_cosh_sq`, `basisOneActuator_le_neg_abs`,
    `neg_abs_sub_abs_le_basisOneActuator`, `basisOneActuator_neg_of_ne_zero`,
    `case1TargetA1`, `case1TargetA2`, `basisOneActuator_case1_bounds`.
  - `\eqref{eq:basis2}` and Case 2 setup (lines 618–622): `basisTwoActuator`,
    `basisTwoActuator_periodic`, `abs_basisTwoActuator_le`, `case2TargetCoeffs`,
    `basisTwoActuator_case2Target`.
-/

@[expose] public section

open InnerProductSpace

namespace Papers.arxiv_2503_23831

/-! ### 1. L-BFGS Inverse-Hessian Rank-Two Update and Descent Property -/

/-- Default L-BFGS memory length parameter `m = 10` (`Algorithm \ref{alg:LBFGS}`, line 564). -/
def lbfgsMemoryLength : ℕ := 10

/-- Scaled-identity initial inverse Hessian approximation `H₀ v = γ • v` (`RB.tex` line 551). -/
noncomputable def scaledIdentityInverseHessian {d : ℕ} (γ : ℝ) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) :=
  γ • LinearMap.id

@[simp]
lemma scaledIdentityInverseHessian_apply {d : ℕ} (γ : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    scaledIdentityInverseHessian γ v = γ • v := rfl

/-- The scaled-identity initial inverse Hessian approximation is symmetric. -/
theorem scaledIdentityInverseHessian_isSymmetric {d : ℕ} (γ : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (scaledIdentityInverseHessian γ u) v =
      inner ℝ u (scaledIdentityInverseHessian γ v) := by
  simp [inner_smul_left, inner_smul_right]

/-- For `γ > 0`, the scaled-identity initial inverse Hessian approximation is positive definite. -/
theorem scaledIdentityInverseHessian_posDef {d : ℕ} {γ : ℝ} (hγ : 0 < γ)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    0 < inner ℝ (scaledIdentityInverseHessian γ v) v := by
  rw [scaledIdentityInverseHessian_apply, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq]
  exact mul_pos hγ (sq_pos_of_pos (norm_pos_iff.mpr hv))

/-- Rank-two BFGS inverse-Hessian update
`H_new v = (I - ρ s yᵀ) H (I - ρ y sᵀ) v + ρ ⟪s, v⟫ s` with `ρ = (⟪y, s⟫)⁻¹`
(`Algorithm \ref{alg:LBFGS}`). -/
noncomputable def bfgsInverseUpdate {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (s y : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun v :=
    let ρ := (inner ℝ y s)⁻¹
    let w := H (v - (ρ * inner ℝ s v) • y)
    w - (ρ * inner ℝ y w) • s + (ρ * inner ℝ s v) • s
  map_add' u v := by
    dsimp only
    have harg : u + v - ((inner ℝ y s)⁻¹ * inner ℝ s (u + v)) • y =
        (u - ((inner ℝ y s)⁻¹ * inner ℝ s u) • y) +
          (v - ((inner ℝ y s)⁻¹ * inner ℝ s v) • y) := by
      simp only [inner_add_right, mul_add, add_smul]
      abel
    rw [harg, map_add]
    simp only [inner_add_right, mul_add, add_smul]
    abel
  map_smul' c v := by
    dsimp only [RingHom.id_apply]
    have harg : c • v - ((inner ℝ y s)⁻¹ * inner ℝ s (c • v)) • y =
        c • (v - ((inner ℝ y s)⁻¹ * inner ℝ s v) • y) := by
      simp only [inner_smul_right, smul_sub, smul_smul]
      ring_nf
    rw [harg, map_smul]
    simp only [inner_smul_right, smul_sub, smul_add, smul_smul]
    ring_nf

/-- Explicit action of `bfgsInverseUpdate H s y` on a vector `v`. -/
lemma bfgsInverseUpdate_apply {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (s y v : EuclideanSpace ℝ (Fin d)) :
    bfgsInverseUpdate H s y v =
      let ρ := (inner ℝ y s)⁻¹
      let w := H (v - (ρ * inner ℝ s v) • y)
      w - (ρ * inner ℝ y w) • s + (ρ * inner ℝ s v) • s := rfl

private lemma inner_leftFactor_eq_rightFactor {d : ℕ}
    (s y w v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (w - ((inner ℝ y s)⁻¹ * inner ℝ y w) • s) v =
      inner ℝ w (v - ((inner ℝ y s)⁻¹ * inner ℝ s v) • y) := by
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_comm y w]
  ring

/-- Secant equation `H_new y = s` whenever `⟪y, s⟫ ≠ 0`. -/
theorem bfgsInverseUpdate_secant {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    {s y : EuclideanSpace ℝ (Fin d)} (hys : inner ℝ y s ≠ 0) :
    bfgsInverseUpdate H s y y = s := by
  have hsy : inner ℝ s y ≠ 0 := by rwa [real_inner_comm]
  have hcancel : (inner ℝ y s)⁻¹ * inner ℝ s y = 1 := by
    rw [real_inner_comm s y]
    exact inv_mul_cancel₀ hsy
  simp only [bfgsInverseUpdate_apply, hcancel, one_smul, sub_self, map_zero,
    inner_zero_right, mul_zero, zero_smul, zero_add]

/-- Symmetry preservation: if `H` is symmetric with respect to the Euclidean inner product,
then `bfgsInverseUpdate H s y` is also symmetric. -/
theorem bfgsInverseUpdate_isSymmetric {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : ∀ u v, inner ℝ (H u) v = inner ℝ u (H v))
    (s y u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (bfgsInverseUpdate H s y u) v = inner ℝ u (bfgsInverseUpdate H s y v) := by
  simp only [bfgsInverseUpdate_apply, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, inner_smul_left, inner_smul_right, RCLike.conj_to_real]
  rw [hH _ v, ← hH u _, ← hH y _, ← hH y _]
  simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_comm s u]
  rw [hH u v, hH u y, hH y v, real_inner_comm u (H y)]
  ring

/-- Quadratic-form expansion of the rank-two BFGS inverse-Hessian update. -/
theorem bfgsInverseUpdate_quadraticForm {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (s y v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (bfgsInverseUpdate H s y v) v =
      inner ℝ (H (v - ((inner ℝ y s)⁻¹ * inner ℝ s v) • y))
        (v - ((inner ℝ y s)⁻¹ * inner ℝ s v) • y) +
        (inner ℝ y s)⁻¹ * (inner ℝ s v) ^ 2 := by
  simp only [bfgsInverseUpdate_apply]
  rw [inner_add_left, inner_leftFactor_eq_rightFactor, inner_smul_left, RCLike.conj_to_real]
  ring

/-- Positive-definiteness preservation (`Algorithm \ref{alg:LBFGS}`, line 577): if `H` is strictly
positive definite and the secant curvature condition `0 < ⟪s, y⟫` holds, then
`bfgsInverseUpdate H s y` is strictly positive definite. -/
theorem bfgsInverseUpdate_posDef {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : ∀ v ≠ 0, 0 < inner ℝ (H v) v)
    {s y : EuclideanSpace ℝ (Fin d)} (hsy : 0 < inner ℝ s y)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    0 < inner ℝ (bfgsInverseUpdate H s y v) v := by
  have hys : 0 < inner ℝ y s := by rwa [real_inner_comm]
  have hρ : 0 < (inner ℝ y s)⁻¹ := inv_pos.mpr hys
  rw [bfgsInverseUpdate_quadraticForm]
  set u := v - ((inner ℝ y s)⁻¹ * inner ℝ s v) • y
  have hu_nonneg : 0 ≤ inner ℝ (H u) u := by
    by_cases hu : u = 0
    · simp [hu]
    · exact (hH u hu).le
  by_cases hsv : inner ℝ s v = 0
  · have huv : u = v := by simp [u, hsv]
    rw [huv, hsv]
    simpa using hH v hv
  · exact add_pos_of_nonneg_of_pos hu_nonneg (mul_pos hρ (sq_pos_of_ne_zero hsv))

/-- Quasi-Newton search direction `d = -H g` (`Algorithm \ref{alg:LBFGS}`, line 582). -/
noncomputable def bfgsSearchDirection {d : ℕ}
    (H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  -(H g)

/-- Strict descent property: for any positive-definite inverse-Hessian approximation `H` and
nonzero gradient `g`, `d = -H g` satisfies `⟪g, d⟫ < 0`. -/
theorem bfgsSearchDirection_descent {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : ∀ v ≠ 0, 0 < inner ℝ (H v) v)
    {g : EuclideanSpace ℝ (Fin d)} (hg : g ≠ 0) :
    inner ℝ g (bfgsSearchDirection H g) < 0 := by
  unfold bfgsSearchDirection
  rw [inner_neg_right, real_inner_comm]
  exact neg_lt_zero.mpr (hH g hg)

/-- Strict descent direction after a secant-curvature BFGS update (`0 < ⟪s, y⟫`). -/
theorem bfgsInverseUpdate_descent {d : ℕ}
    {H : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH : ∀ v ≠ 0, 0 < inner ℝ (H v) v)
    {s y : EuclideanSpace ℝ (Fin d)} (hsy : 0 < inner ℝ s y)
    {g : EuclideanSpace ℝ (Fin d)} (hg : g ≠ 0) :
    inner ℝ g (bfgsSearchDirection (bfgsInverseUpdate H s y) g) < 0 :=
  bfgsSearchDirection_descent (fun _ hv ↦ bfgsInverseUpdate_posDef hH hsy hv) hg

/-- Recursive L-BFGS inverse-Hessian operator generated from initial approximation `H₀` and a list
of curvature pairs `(s, y)` ordered from newest to oldest (`Algorithm \ref{alg:LBFGS}`). -/
noncomputable def lbfgsInverseHessian {d : ℕ}
    (H₀ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) :
    List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)
  | [] => H₀
  | (s, y) :: rest => bfgsInverseUpdate (lbfgsInverseHessian H₀ rest) s y

/-- Symmetry preservation across all stored L-BFGS curvature pairs. -/
theorem lbfgsInverseHessian_isSymmetric {d : ℕ}
    {H₀ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH₀ : ∀ u v, inner ℝ (H₀ u) v = inner ℝ u (H₀ v))
    (pairs : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (u v : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (lbfgsInverseHessian H₀ pairs u) v =
      inner ℝ u (lbfgsInverseHessian H₀ pairs v) := by
  induction pairs generalizing u v with
  | nil => exact hH₀ u v
  | cons p rest ih =>
    exact bfgsInverseUpdate_isSymmetric (fun a b ↦ ih a b) p.1 p.2 u v

/-- Positive-definiteness preservation across all stored L-BFGS curvature pairs satisfying
the secant curvature condition `0 < ⟪s, y⟫` (`Algorithm \ref{alg:LBFGS}`, line 577). -/
theorem lbfgsInverseHessian_posDef {d : ℕ}
    {H₀ : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)}
    (hH₀ : ∀ v ≠ 0, 0 < inner ℝ (H₀ v) v)
    {pairs : List (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d))}
    (hpairs : ∀ p ∈ pairs, 0 < inner ℝ p.1 p.2)
    {v : EuclideanSpace ℝ (Fin d)} (hv : v ≠ 0) :
    0 < inner ℝ (lbfgsInverseHessian H₀ pairs v) v := by
  induction pairs generalizing v with
  | nil => exact hH₀ v hv
  | cons p rest ih =>
    have hp : 0 < inner ℝ p.1 p.2 := hpairs p List.mem_cons_self
    have hrest : ∀ q ∈ rest, 0 < inner ℝ q.1 q.2 :=
      fun q hq ↦ hpairs q (List.mem_cons_of_mem p hq)
    exact bfgsInverseUpdate_posDef (fun u hu ↦ ih hrest hu) hp hv

/-! ### 2. L-BFGS Stopping Criteria -/

/-- Relative control-variable stopping tolerance `10⁻⁸` (`RB.tex` line 553). -/
noncomputable def relControlTol : ℝ := (10 : ℝ) ^ (-8 : ℤ)

/-- Relative objective-functional stopping tolerance `10⁻⁸` (`RB.tex` line 555). -/
noncomputable def relObjectiveTol : ℝ := (10 : ℝ) ^ (-8 : ℤ)

/-- Gradient-norm stopping tolerance `10⁻⁶` (`RB.tex` line 557). -/
noncomputable def gradNormTol : ℝ := (10 : ℝ) ^ (-6 : ℤ)

/-- Relative difference in control variable `‖wⁿ⁻¹ - wⁿ‖ / ‖wⁿ‖ < 10⁻⁸` with `wⁿ ≠ 0`
(`RB.tex` line 553). -/
def relControlCriterion {d : ℕ} (w_prev w_curr : EuclideanSpace ℝ (Fin d)) : Prop :=
  w_curr ≠ 0 ∧ ‖w_prev - w_curr‖ / ‖w_curr‖ < relControlTol

/-- Relative difference in cost functional `|𝒥ⁿ⁻¹ - 𝒥ⁿ| / |𝒥ⁿ| < 10⁻⁸` with `𝒥ⁿ ≠ 0`
(`RB.tex` line 555). -/
def relObjectiveCriterion (J_prev J_curr : ℝ) : Prop :=
  J_curr ≠ 0 ∧ |J_prev - J_curr| / |J_curr| < relObjectiveTol

/-- Gradient norm criterion `‖∇𝒥ⁿ‖ < 10⁻⁶` (`RB.tex` line 557). -/
def gradNormCriterion {d : ℕ} (gradJ : EuclideanSpace ℝ (Fin d)) : Prop :=
  ‖gradJ‖ < gradNormTol

/-- Combined L-BFGS termination condition (`RB.tex` lines 551–557): fulfilled at iteration `n`
when relative control change `< 10⁻⁸`, relative objective change `< 10⁻⁸`, or gradient norm
`< 10⁻⁶`. -/
def LBFGSStoppingCriteria {d : ℕ}
    (w_prev w_curr : EuclideanSpace ℝ (Fin d)) (J_prev J_curr : ℝ)
    (gradJ : EuclideanSpace ℝ (Fin d)) : Prop :=
  relControlCriterion w_prev w_curr ∨
    relObjectiveCriterion J_prev J_curr ∨
    gradNormCriterion gradJ

@[simp]
lemma lbfgsStoppingCriteria_iff {d : ℕ}
    (w_prev w_curr : EuclideanSpace ℝ (Fin d)) (J_prev J_curr : ℝ)
    (gradJ : EuclideanSpace ℝ (Fin d)) :
    LBFGSStoppingCriteria w_prev w_curr J_prev J_curr gradJ ↔
      relControlCriterion w_prev w_curr ∨
        relObjectiveCriterion J_prev J_curr ∨
        gradNormCriterion gradJ := Iff.rfl

/-- Stopping triggered when the gradient norm falls below `10⁻⁶` (`RB.tex` line 615). -/
theorem lbfgsStoppingCriteria_of_gradNorm {d : ℕ}
    (w_prev w_curr : EuclideanSpace ℝ (Fin d)) (J_prev J_curr : ℝ)
    {gradJ : EuclideanSpace ℝ (Fin d)} (hg : ‖gradJ‖ < gradNormTol) :
    LBFGSStoppingCriteria w_prev w_curr J_prev J_curr gradJ :=
  Or.inr (Or.inr hg)

/-- Exact stationarity `∇𝒥ⁿ = 0` immediately satisfies `LBFGSStoppingCriteria`. -/
theorem lbfgsStoppingCriteria_zero_grad {d : ℕ}
    (w_prev w_curr : EuclideanSpace ℝ (Fin d)) (J_prev J_curr : ℝ) :
    LBFGSStoppingCriteria w_prev w_curr J_prev J_curr 0 := by
  apply lbfgsStoppingCriteria_of_gradNorm
  rw [norm_zero, gradNormTol]
  positivity

/-! ### 3. Boundary Actuator Parametrizations and Test Cases -/

/-- First top-boundary temperature actuator parametrization
`w(x) = -|a₁| - |a₂| (1 - tanh²(2x))` (`\eqref{eq:basis1}`). -/
noncomputable def basisOneActuator (a₁ a₂ x : ℝ) : ℝ :=
  -|a₁| - |a₂| * (1 - Real.tanh (2 * x) ^ 2)

/-- Hyperbolic identity `1 - tanh²(z) = (cosh z)⁻¹ ^ 2`. -/
theorem one_sub_tanh_sq_eq_inv_cosh_sq (z : ℝ) :
    1 - Real.tanh z ^ 2 = (Real.cosh z)⁻¹ ^ 2 := by
  have hcosh : Real.cosh z ≠ 0 := (Real.cosh_pos z).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  field_simp [hcosh]
  linarith [Real.cosh_sq_sub_sinh_sq z]

/-- Positivity `0 < 1 - tanh²(z)` for every real `z`. -/
theorem one_sub_tanh_sq_pos (z : ℝ) : 0 < 1 - Real.tanh z ^ 2 := by
  rw [one_sub_tanh_sq_eq_inv_cosh_sq]
  exact sq_pos_of_pos (inv_pos.mpr (Real.cosh_pos z))

private lemma one_sub_tanh_sq_le_one (z : ℝ) : 1 - Real.tanh z ^ 2 ≤ 1 := by
  linarith [sq_nonneg (Real.tanh z)]

/-- Upper cooling bound `basisOneActuator a₁ a₂ x ≤ -|a₁|` (`\eqref{eq:basis1}`). -/
theorem basisOneActuator_le_neg_abs (a₁ a₂ x : ℝ) :
    basisOneActuator a₁ a₂ x ≤ -|a₁| := by
  unfold basisOneActuator
  have h : 0 ≤ |a₂| * (1 - Real.tanh (2 * x) ^ 2) :=
    mul_nonneg (abs_nonneg a₂) (one_sub_tanh_sq_pos (2 * x)).le
  linarith

/-- Non-positivity `basisOneActuator a₁ a₂ x ≤ 0` for all coefficients `a₁, a₂` and `x ∈ ℝ`. -/
theorem basisOneActuator_nonpos (a₁ a₂ x : ℝ) :
    basisOneActuator a₁ a₂ x ≤ 0 := by
  linarith [basisOneActuator_le_neg_abs a₁ a₂ x, abs_nonneg a₁]

/-- Lower cooling bound `-|a₁| - |a₂| ≤ basisOneActuator a₁ a₂ x` (`\eqref{eq:basis1}`). -/
theorem neg_abs_sub_abs_le_basisOneActuator (a₁ a₂ x : ℝ) :
    -|a₁| - |a₂| ≤ basisOneActuator a₁ a₂ x := by
  unfold basisOneActuator
  have h : |a₂| * (1 - Real.tanh (2 * x) ^ 2) ≤ |a₂| := by
    nlinarith [abs_nonneg a₂, one_sub_tanh_sq_le_one (2 * x)]
  linarith

/-- Strict cooling `basisOneActuator a₁ a₂ x < 0` across the boundary whenever `a₁ ≠ 0 ∨ a₂ ≠ 0`. -/
theorem basisOneActuator_neg_of_ne_zero {a₁ a₂ : ℝ} (ha : a₁ ≠ 0 ∨ a₂ ≠ 0) (x : ℝ) :
    basisOneActuator a₁ a₂ x < 0 := by
  unfold basisOneActuator
  rcases ha with ha₁ | ha₂
  · have h1 : 0 < |a₁| := abs_pos.mpr ha₁
    have h2 : 0 ≤ |a₂| * (1 - Real.tanh (2 * x) ^ 2) :=
      mul_nonneg (abs_nonneg a₂) (one_sub_tanh_sq_pos (2 * x)).le
    linarith
  · have h1 : 0 ≤ |a₁| := abs_nonneg a₁
    have h2 : 0 < |a₂| * (1 - Real.tanh (2 * x) ^ 2) :=
      mul_pos (abs_pos.mpr ha₂) (one_sub_tanh_sq_pos (2 * x))
    linarith

/-- Case 1 desired coefficient `a₁ = 0.3` (`RB.tex` line 596). -/
def case1TargetA1 : ℝ := 0.3

/-- Case 1 desired coefficient `a₂ = 2` (`RB.tex` line 596). -/
def case1TargetA2 : ℝ := 2

/-- Centerline value `w(0) = -2.3` for the Case 1 target actuator. -/
theorem basisOneActuator_case1_at_zero :
    basisOneActuator case1TargetA1 case1TargetA2 0 = -2.3 := by
  unfold basisOneActuator case1TargetA1 case1TargetA2
  norm_num

/-- Uniform cooling range `w(x) ∈ [-2.3, -0.3]` for the Case 1 target actuator. -/
theorem basisOneActuator_case1_bounds (x : ℝ) :
    -2.3 ≤ basisOneActuator case1TargetA1 case1TargetA2 x ∧
      basisOneActuator case1TargetA1 case1TargetA2 x ≤ -0.3 := by
  refine ⟨?_, ?_⟩
  · have h := neg_abs_sub_abs_le_basisOneActuator case1TargetA1 case1TargetA2 x
    norm_num [case1TargetA1, case1TargetA2] at h ⊢
    linarith
  · have h := basisOneActuator_le_neg_abs case1TargetA1 case1TargetA2 x
    norm_num [case1TargetA1] at h ⊢
    linarith

/-- Strict boundary cooling `w(x) < 0` for the Case 1 target actuator. -/
theorem basisOneActuator_case1_neg (x : ℝ) :
    basisOneActuator case1TargetA1 case1TargetA2 x < 0 :=
  basisOneActuator_neg_of_ne_zero (Or.inl (by norm_num [case1TargetA1])) x

/-- Second top-boundary temperature actuator parametrization
`w(x) = ∑_{n=1}^4 a_n sinⁿ(2π x) + ∑_{n=1}^4 a_{n+4} cosⁿ(2π x)` (`\eqref{eq:basis2}`). -/
noncomputable def basisTwoActuator (a : Fin 8 → ℝ) (x : ℝ) : ℝ :=
  ∑ n : Fin 4, a ⟨n, by omega⟩ * Real.sin (2 * Real.pi * x) ^ (n.val + 1) +
    ∑ n : Fin 4, a ⟨n + 4, by omega⟩ * Real.cos (2 * Real.pi * x) ^ (n.val + 1)

/-- Zero coefficients yield the zero initial actuation `w = 0` (`RB.tex` line 622). -/
@[simp]
theorem basisTwoActuator_zero (x : ℝ) :
    basisTwoActuator 0 x = 0 := by
  simp [basisTwoActuator]

/-- `1`-periodicity `basisTwoActuator a (x + 1) = basisTwoActuator a x` (`\eqref{eq:basis2}`). -/
theorem basisTwoActuator_periodic (a : Fin 8 → ℝ) (x : ℝ) :
    basisTwoActuator a (x + 1) = basisTwoActuator a x := by
  have harg : 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi := by ring
  simp only [basisTwoActuator, harg, Real.sin_add_two_pi, Real.cos_add_two_pi]

private lemma sum_fin8_split (f : Fin 8 → ℝ) :
    (∑ n : Fin 4, f ⟨n, by omega⟩) + (∑ n : Fin 4, f ⟨n + 4, by omega⟩) =
      ∑ i : Fin 8, f i := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_eight]
  exact (by ring :
    f 0 + f 1 + f 2 + f 3 + (f 4 + f 5 + f 6 + f 7) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7)

/-- Uniform L¹-coefficient bound `|basisTwoActuator a x| ≤ ∑ i : Fin 8, |a i|`. -/
theorem abs_basisTwoActuator_le (a : Fin 8 → ℝ) (x : ℝ) :
    |basisTwoActuator a x| ≤ ∑ i : Fin 8, |a i| := by
  have hsin : ∀ n : Fin 4,
      |a ⟨n, by omega⟩ * Real.sin (2 * Real.pi * x) ^ (n.val + 1)| ≤ |a ⟨n, by omega⟩| := by
    intro n
    rw [abs_mul, abs_pow]
    have hp : |Real.sin (2 * Real.pi * x)| ^ (n.val + 1) ≤ 1 :=
      pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
    nlinarith [abs_nonneg (a ⟨n, by omega⟩)]
  have hcos : ∀ n : Fin 4,
      |a ⟨n + 4, by omega⟩ * Real.cos (2 * Real.pi * x) ^ (n.val + 1)| ≤
        |a ⟨n + 4, by omega⟩| := by
    intro n
    rw [abs_mul, abs_pow]
    have hp : |Real.cos (2 * Real.pi * x)| ^ (n.val + 1) ≤ 1 :=
      pow_le_one₀ (abs_nonneg _) (Real.abs_cos_le_one _)
    nlinarith [abs_nonneg (a ⟨n + 4, by omega⟩)]
  calc |basisTwoActuator a x|
      ≤ |∑ n : Fin 4, a ⟨n, by omega⟩ * Real.sin (2 * Real.pi * x) ^ (n.val + 1)| +
          |∑ n : Fin 4, a ⟨n + 4, by omega⟩ * Real.cos (2 * Real.pi * x) ^ (n.val + 1)| :=
        abs_add_le _ _
    _ ≤ ∑ n : Fin 4, |a ⟨n, by omega⟩ * Real.sin (2 * Real.pi * x) ^ (n.val + 1)| +
          ∑ n : Fin 4, |a ⟨n + 4, by omega⟩ * Real.cos (2 * Real.pi * x) ^ (n.val + 1)| :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ n : Fin 4, |a ⟨n, by omega⟩| + ∑ n : Fin 4, |a ⟨n + 4, by omega⟩| :=
        add_le_add (Finset.sum_le_sum fun n _ ↦ hsin n) (Finset.sum_le_sum fun n _ ↦ hcos n)
    _ = ∑ i : Fin 8, |a i| := sum_fin8_split fun i ↦ |a i|

/-- Case 2 target coefficients `(0, -1, 0, 0, 0, -1, 0, 0)` realizing constant heat flux
`w(x) = -sin²(2π x) - cos²(2π x) = -1` (`RB.tex` line 622). -/
def case2TargetCoeffs : Fin 8 → ℝ :=
  ![0, -1, 0, 0, 0, -1, 0, 0]

/-- Case 2 constant-flux identity `basisTwoActuator case2TargetCoeffs x = -1`
(`RB.tex` line 622). -/
theorem basisTwoActuator_case2Target (x : ℝ) :
    basisTwoActuator case2TargetCoeffs x = -1 := by
  unfold basisTwoActuator
  rw [Fin.sum_univ_four, Fin.sum_univ_four]
  simp [case2TargetCoeffs]
  linarith [Real.sin_sq_add_cos_sq (2 * Real.pi * x)]

end Papers.arxiv_2503_23831
