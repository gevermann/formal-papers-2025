module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simão Correia, José Natário, Jorge Drumond
   Silva, "Elastic rigid rod in an expanding universe", arXiv:2507.21227 (v1),
   https://arxiv.org/abs/2507.21227. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_21227.Basic
public import Papers.arxiv_2507_21227.ConstantCurvatureEstimates
public import Papers.arxiv_2507_21227.MaximalSolutionIBVP

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Constant Positive Curvature Blow-Up (`0 < K < π²`)

Finite-time blow-up for constant positive curvature `0 < K < π²` in the free-endpoint elastic
rigid rod IBVP (`\label{IBVP}`), formalized under standard Lean axioms from Simão Correia, José
Natário, and Jorge Drumond Silva, *"Elastic rigid rod in an expanding universe"*,
`arXiv:2507.21227v1`.

## Main declarations

- `Papers.«arxiv-2507.21227».ccE`, `ccSqrtK`, `ccK`, `ccDelta`, `ccCapDelta`, `ccAlpha`,
  `ccBeta`, `SatisfiesXYZSystem`, `segmentL_params_of_satisfiesXYZSystem`: algebraic reduction of
  the hyperbolic ODE boundary matching conditions to the `(x, y, z)` inequality system.
- `Papers.«arxiv-2507.21227».not_eventually_6t3_satisfiesXYZ`: disproof showing the
  source choice `(x, y, z) = (t + 6t³, t, 3t)` fails `x - y - ccE x y z < 0` for small `t > 0`.
- `Papers.«arxiv-2507.21227».satisfiesXYZ_4t3_at_one_div_fifty`,
  `exists_constantCurvature_blowup_params`,
  `exists_constantCurvature_lt_pi_sq_blowup_of_bdry_nonpos`: repaired parameter construction at
  `(x, y, z) = (t + 4t³, t, 3t)` (`t = 1/50`) and finite-lifespan bound.
- `Papers.«arxiv-2507.21227».exists_constantCurvature_lt_pi_sq_blowup`,
  `exists_constantCurvature_lt_pi_sq_blowup_sol`: Theorem `\ref{constantcurvature}` asserting
  blow-up for some constant `0 < K < π²` for all maximal solutions (and existence thereof).

## Source correspondence

- `Expanding_rod.tex`, Section 4 (`\label{section4}`, lines 408–642): Theorem
  `\ref{constantcurvature}` (`\label{constantcurvature}`), nonlinear algebraic parameter system
  `\eqref{nonlinearsys}`–`\eqref{ineqs}`.

## Formalization notes

- In the proof of Theorem `\ref{constantcurvature}` (`Expanding_rod.tex:611`), the source takes
  `(x, y, z) = (t + 6t³, t, 3t)` for small `t > 0`. Because
  `ccE(t + 6t³, t, 3t) = (9/2)t³ + O(t⁵) < 6t³`, the inequality `x - y - ccE(x, y, z) < 0`
  (equivalent to `K < π²`) fails for all sufficiently small `t > 0`. Replacing `6t³` by `4t³`
  (`10/3 < 4 < 9/2`) repairs the proof, verified here explicitly at `t = 1/50`.
-/

public section

noncomputable section

namespace Papers.arxiv_2507_21227

open Filter Function Set Topology
open scoped ENNReal Interval

/-! ### 1. Algebraic `(x, y, z)` Parameter System -/

/-- Auxiliary trigonometric-hyperbolic expression `E(x, y, z) = sin y (cosh z / cos x -
cos y / cos² x)` appearing in the algebraic reduction of the ODE matching system. -/
def ccE (x y z : ℝ) : ℝ :=
  Real.sin y * (Real.cosh z / Real.cos x - Real.cos y / Real.cos x ^ 2)

theorem ccE_def (x y z : ℝ) :
    ccE x y z = Real.sin y * (Real.cosh z / Real.cos x - Real.cos y / Real.cos x ^ 2) := by rfl

@[simp]
theorem ccE_apply (x y z : ℝ) :
    ccE x y z = Real.sin y * (Real.cosh z / Real.cos x - Real.cos y / Real.cos x ^ 2) := by rfl

/-- Square root of curvature `√K = π + 2(x - y - E(x, y, z))` parameterized by `(x, y, z)`. -/
def ccSqrtK (x y z : ℝ) : ℝ :=
  Real.pi + 2 * (x - y - ccE x y z)

theorem ccSqrtK_def (x y z : ℝ) :
    ccSqrtK x y z = Real.pi + 2 * (x - y - ccE x y z) := by rfl

@[simp]
theorem ccSqrtK_apply (x y z : ℝ) :
    ccSqrtK x y z = Real.pi + 2 * (x - y - ccE x y z) := by rfl

/-- Constant curvature `K = (ccSqrtK x y z)²` parameterized by `(x, y, z)`. -/
def ccK (x y z : ℝ) : ℝ :=
  ccSqrtK x y z ^ 2

theorem ccK_def (x y z : ℝ) : ccK x y z = ccSqrtK x y z ^ 2 := by rfl

@[simp]
theorem ccK_apply (x y z : ℝ) : ccK x y z = ccSqrtK x y z ^ 2 := by rfl

/-- Segment offset `δ = E(x, y, z) / √K` parameterized by `(x, y, z)`. -/
def ccDelta (x y z : ℝ) : ℝ :=
  ccE x y z / ccSqrtK x y z

theorem ccDelta_def (x y z : ℝ) : ccDelta x y z = ccE x y z / ccSqrtK x y z := by rfl

@[simp]
theorem ccDelta_apply (x y z : ℝ) : ccDelta x y z = ccE x y z / ccSqrtK x y z := by rfl

/-- Segment width `Δ = 2(x - E(x, y, z)) / √K` parameterized by `(x, y, z)`. -/
def ccCapDelta (x y z : ℝ) : ℝ :=
  2 * (x - ccE x y z) / ccSqrtK x y z

theorem ccCapDelta_def (x y z : ℝ) :
    ccCapDelta x y z = 2 * (x - ccE x y z) / ccSqrtK x y z := by rfl

@[simp]
theorem ccCapDelta_apply (x y z : ℝ) :
    ccCapDelta x y z = 2 * (x - ccE x y z) / ccSqrtK x y z := by rfl

/-- Hyperbolic comparison parameter `α = sinh z cos x / sin y` parameterized by `(x, y, z)`. -/
def ccAlpha (x y z : ℝ) : ℝ :=
  Real.sinh z * Real.cos x / Real.sin y

theorem ccAlpha_def (x y z : ℝ) :
    ccAlpha x y z = Real.sinh z * Real.cos x / Real.sin y := by rfl

@[simp]
theorem ccAlpha_apply (x y z : ℝ) :
    ccAlpha x y z = Real.sinh z * Real.cos x / Real.sin y := by rfl

/-- Hyperbolic comparison blow-up time `β = 1/2 + δ + z / (α √K)` parameterized by `(x, y, z)`.
-/
def ccBeta (x y z : ℝ) : ℝ :=
  1 / 2 + ccDelta x y z + z / (ccAlpha x y z * ccSqrtK x y z)

theorem ccBeta_def (x y z : ℝ) :
    ccBeta x y z = 1 / 2 + ccDelta x y z + z / (ccAlpha x y z * ccSqrtK x y z) := by rfl

@[simp]
theorem ccBeta_apply (x y z : ℝ) :
    ccBeta x y z = 1 / 2 + ccDelta x y z + z / (ccAlpha x y z * ccSqrtK x y z) := by rfl

/-- System of strict inequalities in `(x, y, z)` guaranteeing `0 < K < π²`, `0 < δ`, `0 < Δ`,
`δ + Δ < 1/2`, `0 < α`, `1/2 + δ < β < 1/2 + δ + Δ/2`, and the hyperbolic ODE matching
conditions. -/
def SatisfiesXYZSystem (x y z : ℝ) : Prop :=
  0 < x ∧ 0 < y ∧ 0 < z ∧ x < Real.pi / 2 ∧ y < Real.pi / 2 ∧
    x - y - ccE x y z < 0 ∧
    0 < x - ccE x y z ∧
    0 < ccE x y z ∧
    Real.sin y / Real.cos x * (z / Real.sinh z) < x - ccE x y z ∧
    2 * x - ccE x y z < ccSqrtK x y z / 2

theorem satisfiesXYZSystem_def (x y z : ℝ) :
    SatisfiesXYZSystem x y z ↔
      0 < x ∧ 0 < y ∧ 0 < z ∧ x < Real.pi / 2 ∧ y < Real.pi / 2 ∧
        x - y - ccE x y z < 0 ∧ 0 < x - ccE x y z ∧ 0 < ccE x y z ∧
        Real.sin y / Real.cos x * (z / Real.sinh z) < x - ccE x y z ∧
        2 * x - ccE x y z < ccSqrtK x y z / 2 := by
  exact Iff.rfl

@[simp]
theorem satisfiesXYZSystem_iff {x y z : ℝ} :
    SatisfiesXYZSystem x y z ↔
      0 < x ∧ 0 < y ∧ 0 < z ∧ x < Real.pi / 2 ∧ y < Real.pi / 2 ∧
        x - y - ccE x y z < 0 ∧ 0 < x - ccE x y z ∧ 0 < ccE x y z ∧
        Real.sin y / Real.cos x * (z / Real.sinh z) < x - ccE x y z ∧
        2 * x - ccE x y z < ccSqrtK x y z / 2 := by
  exact Iff.rfl

/-- Any triple `(x, y, z)` satisfying `SatisfiesXYZSystem` produces valid constant-curvature
blow-up comparison parameters `(ccK, ccDelta, ccCapDelta, ccAlpha, ccBeta)` meeting all
hypotheses of `not_mem_timeInterval_of_segmentL_ode`. -/
theorem segmentL_params_of_satisfiesXYZSystem {x y z : ℝ} (h : SatisfiesXYZSystem x y z) :
    0 < ccK x y z ∧ ccK x y z < Real.pi ^ 2 ∧
      0 < ccDelta x y z ∧ 0 < ccCapDelta x y z ∧
      ccDelta x y z + ccCapDelta x y z < 1 / 2 ∧ 0 < ccAlpha x y z ∧
      1 / 2 + ccDelta x y z < ccBeta x y z ∧
      ccBeta x y z < 1 / 2 + ccDelta x y z + ccCapDelta x y z / 2 ∧
      hyperbolicODE (ccK x y z) (ccAlpha x y z) (ccBeta x y z) (1 / 2 + ccDelta x y z) =
        Real.log (Real.cos (Real.sqrt (ccK x y z) * ((1 - ccCapDelta x y z) / 2)) /
          Real.cos (Real.sqrt (ccK x y z) *
            ((2 * ccDelta x y z + ccCapDelta x y z) / 2))) ∧
      hyperbolicODEDeriv (ccK x y z) (ccAlpha x y z) (ccBeta x y z) (1 / 2 + ccDelta x y z) =
        -Real.sqrt (ccK x y z) *
            Real.tan (Real.sqrt (ccK x y z) * ((1 - ccCapDelta x y z) / 2)) -
          ccK x y z * ccDelta x y z *
            Real.cos (Real.sqrt (ccK x y z) *
              ((2 * ccDelta x y z + ccCapDelta x y z) / 2)) ^ 2 /
            Real.cos (Real.sqrt (ccK x y z) * ((1 - ccCapDelta x y z) / 2)) ^ 2 := by
  rw [satisfiesXYZSystem_iff] at h
  rcases h with ⟨hx0, hy0, hz0, hxpi, hypi, h_neg, h_xE, h_E, h_ode_lt, h_half⟩
  have hcosx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hxpi⟩
  have hsiny : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy0 (by linarith [Real.pi_pos])
  have hsinhz : 0 < Real.sinh z := Real.sinh_pos_iff.mpr hz0
  have hs_pos : 0 < ccSqrtK x y z := by linarith
  have hs_pi : ccSqrtK x y z < Real.pi := by rw [ccSqrtK_apply]; linarith
  have hK_pos : 0 < ccK x y z := by rw [ccK_apply]; positivity
  have hK_pi : ccK x y z < Real.pi ^ 2 := by
    rw [ccK_apply]; exact sq_lt_sq' (by linarith [Real.pi_pos]) hs_pi
  have hsqrtK : Real.sqrt (ccK x y z) = ccSqrtK x y z := by
    rw [ccK_apply, Real.sqrt_sq hs_pos.le]
  have hδ_pos : 0 < ccDelta x y z := by rw [ccDelta_apply]; exact div_pos h_E hs_pos
  have hΔ_pos : 0 < ccCapDelta x y z := by
    rw [ccCapDelta_apply]; exact div_pos (by linarith) hs_pos
  have hδΔ : ccDelta x y z + ccCapDelta x y z < 1 / 2 := by
    rw [ccDelta_apply, ccCapDelta_apply, ← add_div, div_lt_iff₀ hs_pos]
    linarith
  have hα_pos : 0 < ccAlpha x y z := by rw [ccAlpha_apply]; positivity
  have hβ_lo : 1 / 2 + ccDelta x y z < ccBeta x y z := by
    rw [ccBeta_apply]; linarith [div_pos hz0 (mul_pos hα_pos hs_pos)]
  have hβ_hi : ccBeta x y z < 1 / 2 + ccDelta x y z + ccCapDelta x y z / 2 := by
    rw [ccBeta_apply, ccCapDelta_apply,
      show 2 * (x - ccE x y z) / ccSqrtK x y z / 2 = (x - ccE x y z) / ccSqrtK x y z by ring]
    have hrewrite : z / (ccAlpha x y z * ccSqrtK x y z) =
        (Real.sin y / Real.cos x * (z / Real.sinh z)) / ccSqrtK x y z := by
      rw [ccAlpha_apply]; field_simp [hsinhz.ne', hcosx.ne', hsiny.ne', hs_pos.ne']
    have hdiv : z / (ccAlpha x y z * ccSqrtK x y z) < (x - ccE x y z) / ccSqrtK x y z := by
      rw [hrewrite]; exact div_lt_div_of_pos_right h_ode_lt hs_pos
    linarith
  have hang1 : Real.sqrt (ccK x y z) * ((1 - ccCapDelta x y z) / 2) = Real.pi / 2 - y := by
    rw [hsqrtK, ccCapDelta_apply]
    have hsk : ccSqrtK x y z ≠ 0 := hs_pos.ne'
    field_simp
    rw [ccSqrtK_apply]; ring
  have hang2 :
      Real.sqrt (ccK x y z) * ((2 * ccDelta x y z + ccCapDelta x y z) / 2) = x := by
    rw [hsqrtK, ccDelta_apply, ccCapDelta_apply]
    have hsk : ccSqrtK x y z ≠ 0 := hs_pos.ne'
    field_simp; ring
  have harg_z :
      ccAlpha x y z * Real.sqrt (ccK x y z) * (ccBeta x y z - (1 / 2 + ccDelta x y z)) = z := by
    rw [hsqrtK, ccBeta_apply]
    have h1 : ccAlpha x y z ≠ 0 := hα_pos.ne'
    have h2 : ccSqrtK x y z ≠ 0 := hs_pos.ne'
    field_simp; ring
  have hode_u :
      hyperbolicODE (ccK x y z) (ccAlpha x y z) (ccBeta x y z) (1 / 2 + ccDelta x y z) =
        Real.log (Real.cos (Real.sqrt (ccK x y z) * ((1 - ccCapDelta x y z) / 2)) /
          Real.cos (Real.sqrt (ccK x y z) *
            ((2 * ccDelta x y z + ccCapDelta x y z) / 2))) := by
    rw [hyperbolicODE_apply, harg_z, hang1, hang2, Real.cos_pi_div_two_sub]
    congr 1
    rw [ccAlpha_apply]; field_simp [hsinhz.ne', hcosx.ne', hsiny.ne']
  have hode_du :
      hyperbolicODEDeriv (ccK x y z) (ccAlpha x y z) (ccBeta x y z) (1 / 2 + ccDelta x y z) =
        -Real.sqrt (ccK x y z) *
            Real.tan (Real.sqrt (ccK x y z) * ((1 - ccCapDelta x y z) / 2)) -
          ccK x y z * ccDelta x y z *
            Real.cos (Real.sqrt (ccK x y z) *
              ((2 * ccDelta x y z + ccCapDelta x y z) / 2)) ^ 2 /
            Real.cos (Real.sqrt (ccK x y z) * ((1 - ccCapDelta x y z) / 2)) ^ 2 := by
    rw [hyperbolicODEDeriv_apply, harg_z, hang1, hang2, hsqrtK, Real.tan_eq_sin_div_cos,
      Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, ccAlpha_apply, ccK_apply, ccDelta_apply,
      ccE_apply]
    field_simp [hs_pos.ne', hsinhz.ne', hcosx.ne', hsiny.ne']
    ring
  exact ⟨hK_pos, hK_pi, hδ_pos, hΔ_pos, hδΔ, hα_pos, hβ_lo, hβ_hi, hode_u, hode_du⟩

/-! ### 2. Elementary Trigonometric and Hyperbolic Taylor Bounds -/

private lemma nonneg_on_Ici_of_deriv {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hderiv : ∀ u ≥ 0, HasDerivAt f (f' u) u) (hf' : ∀ u ≥ 0, 0 ≤ f' u)
    {u : ℝ} (hu : 0 ≤ u) : 0 ≤ f u := by
  have hcont : ContinuousOn f (Set.Ici 0) :=
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hcont
      (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ hf' x (interior_subset hx))
  simpa [hf0] using hmono le_rfl hu hu

private lemma nonneg_on_Icc_of_deriv {f f' : ℝ → ℝ} {b : ℝ} (hb : 0 ≤ b) (hf0 : f 0 = 0)
    (hderiv : ∀ u ∈ Set.Icc 0 b, HasDerivAt f (f' u) u)
    (hf' : ∀ u ∈ Set.Icc 0 b, 0 ≤ f' u) {u : ℝ} (hu : u ∈ Set.Icc 0 b) : 0 ≤ f u := by
  have hcont : ContinuousOn f (Set.Icc 0 b) :=
    fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
  have hmono : MonotoneOn f (Set.Icc 0 b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b) hcont
      (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ hf' x (interior_subset hx))
  simpa [hf0] using hmono ⟨le_rfl, hb⟩ hu hu.1

/-- First-order upper bound `sin u ≤ u` for `0 ≤ u`. -/
theorem sin_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.sin u ≤ u := by
  have h := nonneg_on_Ici_of_deriv (f := fun x ↦ x - Real.sin x) (f' := fun x ↦ 1 - Real.cos x)
    (by simp) (fun x _ ↦ (hasDerivAt_id x).sub (Real.hasDerivAt_sin x))
    (fun x _ ↦ sub_nonneg.mpr (Real.cos_le_one x)) hu
  linarith

/-- Second-order lower bound `1 - u² / 2 ≤ cos u` for `0 ≤ u`. -/
theorem one_sub_sq_div_two_le_cos {u : ℝ} (hu : 0 ≤ u) : 1 - u ^ 2 / 2 ≤ Real.cos u := by
  have h := nonneg_on_Ici_of_deriv (f := fun x ↦ Real.cos x - (1 - x ^ 2 / 2))
    (f' := fun x ↦ x - Real.sin x) (by norm_num)
    (fun x _ ↦ ((Real.hasDerivAt_cos x).sub
      ((hasDerivAt_const x 1).sub ((hasDerivAt_pow 2 x).div_const 2))).congr_deriv
      (by norm_num; ring))
    (fun x hx ↦ sub_nonneg.mpr (sin_le_self_of_nonneg hx)) hu
  linarith

/-- Third-order lower bound `u - u³ / 6 ≤ sin u` for `0 ≤ u`. -/
theorem sub_cube_div_six_le_sin {u : ℝ} (hu : 0 ≤ u) : u - u ^ 3 / 6 ≤ Real.sin u := by
  have h := nonneg_on_Ici_of_deriv (f := fun x ↦ Real.sin x - (x - x ^ 3 / 6))
    (f' := fun x ↦ Real.cos x - (1 - x ^ 2 / 2)) (by norm_num)
    (fun x _ ↦ ((Real.hasDerivAt_sin x).sub
      ((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv
      (by norm_num; ring))
    (fun x hx ↦ sub_nonneg.mpr (one_sub_sq_div_two_le_cos hx)) hu
  linarith

/-- Fourth-order upper bound `cos u ≤ 1 - u² / 2 + u⁴ / 24` for `0 ≤ u`. -/
theorem cos_le_taylor4 {u : ℝ} (hu : 0 ≤ u) :
    Real.cos u ≤ 1 - u ^ 2 / 2 + u ^ 4 / 24 := by
  have h := nonneg_on_Ici_of_deriv (f := fun x ↦ 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x)
    (f' := fun x ↦ Real.sin x - (x - x ^ 3 / 6)) (by norm_num)
    (fun x _ ↦ ((((hasDerivAt_const x 1).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x)).congr_deriv
      (by norm_num; ring))
    (fun x hx ↦ sub_nonneg.mpr (sub_cube_div_six_le_sin hx)) hu
  linarith

/-- Fifth-order upper bound `sin u ≤ u - u³ / 6 + u⁵ / 120` for `0 ≤ u`. -/
theorem sin_le_taylor5 {u : ℝ} (hu : 0 ≤ u) :
    Real.sin u ≤ u - u ^ 3 / 6 + u ^ 5 / 120 := by
  have h := nonneg_on_Ici_of_deriv (f := fun x ↦ x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x)
    (f' := fun x ↦ 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x) (by norm_num)
    (fun x _ ↦ ((((hasDerivAt_id x).sub ((hasDerivAt_pow 3 x).div_const 6)).add
      ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x)).congr_deriv
      (by norm_num; ring))
    (fun x hx ↦ sub_nonneg.mpr (cos_le_taylor4 hx)) hu
  linarith

/-- First-order lower bound `u ≤ sinh u` for `0 ≤ u`. -/
theorem self_le_sinh_of_nonneg {u : ℝ} (hu : 0 ≤ u) : u ≤ Real.sinh u := by
  have h := nonneg_on_Ici_of_deriv (f := fun x ↦ Real.sinh x - x) (f' := fun x ↦ Real.cosh x - 1)
    (by simp) (fun x _ ↦ (Real.hasDerivAt_sinh x).sub (hasDerivAt_id x))
    (fun x _ ↦ sub_nonneg.mpr (Real.one_le_cosh x)) hu
  linarith

/-- Second-order lower bound `1 + u² / 2 ≤ cosh u` for `0 ≤ u`. -/
theorem one_add_sq_div_two_le_cosh {u : ℝ} (hu : 0 ≤ u) : 1 + u ^ 2 / 2 ≤ Real.cosh u := by
  have h := nonneg_on_Ici_of_deriv (f := fun x ↦ Real.cosh x - (1 + x ^ 2 / 2))
    (f' := fun x ↦ Real.sinh x - x) (by norm_num)
    (fun x _ ↦ ((Real.hasDerivAt_cosh x).sub
      ((hasDerivAt_const x 1).add ((hasDerivAt_pow 2 x).div_const 2))).congr_deriv
      (by norm_num))
    (fun x hx ↦ sub_nonneg.mpr (self_le_sinh_of_nonneg hx)) hu
  linarith

/-- Third-order lower bound `u + u³ / 6 ≤ sinh u` for `0 ≤ u`. -/
theorem add_cube_div_six_le_sinh {u : ℝ} (hu : 0 ≤ u) : u + u ^ 3 / 6 ≤ Real.sinh u := by
  have h := nonneg_on_Ici_of_deriv (f := fun x ↦ Real.sinh x - (x + x ^ 3 / 6))
    (f' := fun x ↦ Real.cosh x - (1 + x ^ 2 / 2)) (by norm_num)
    (fun x _ ↦ ((Real.hasDerivAt_sinh x).sub
      ((hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 6))).congr_deriv
      (by norm_num; ring))
    (fun x hx ↦ sub_nonneg.mpr (one_add_sq_div_two_le_cosh hx)) hu
  linarith

/-- Crude upper bound `cosh u ≤ 2` on `[0, 1/2]`. -/
theorem cosh_le_two_of_mem {u : ℝ} (hu : u ∈ Set.Icc 0 (1 / 2)) : Real.cosh u ≤ 2 := by
  have h1 : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have h1_pos : 0 < 1 - u := by linarith [hu.2]
  have hexp_pos : Real.exp u ≤ (1 - u)⁻¹ := by
    rw [← inv_inv (Real.exp u), ← Real.exp_neg]
    exact inv_anti₀ h1_pos h1
  have hinv_le : (1 - u)⁻¹ ≤ 2 := by
    rw [inv_le_iff_one_le_mul₀ h1_pos]; linarith [hu.2]
  have hexp_neg : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hu.1])
  rw [Real.cosh_eq]
  linarith

private lemma sinh_le_two_mul_of_mem {u : ℝ} (hu : u ∈ Set.Icc 0 (1 / 2)) :
    Real.sinh u ≤ 2 * u := by
  have h := nonneg_on_Icc_of_deriv (b := 1 / 2) (by norm_num)
    (f := fun x ↦ 2 * x - Real.sinh x) (f' := fun x ↦ 2 - Real.cosh x) (by simp)
    (fun x _ ↦ (((hasDerivAt_id x).const_mul 2).sub (Real.hasDerivAt_sinh x)).congr_deriv
      (by ring))
    (fun x hx ↦ sub_nonneg.mpr (cosh_le_two_of_mem hx)) hu
  linarith

/-- Quadratic upper bound `cosh u ≤ 1 + u²` on `[0, 1/2]`. -/
theorem cosh_le_one_add_sq_of_mem {u : ℝ} (hu : u ∈ Set.Icc 0 (1 / 2)) :
    Real.cosh u ≤ 1 + u ^ 2 := by
  have h := nonneg_on_Icc_of_deriv (b := 1 / 2) (by norm_num)
    (f := fun x ↦ 1 + x ^ 2 - Real.cosh x) (f' := fun x ↦ 2 * x - Real.sinh x) (by simp)
    (fun x _ ↦ (((hasDerivAt_const x 1).add (hasDerivAt_pow 2 x)).sub
      (Real.hasDerivAt_cosh x)).congr_deriv (by norm_num))
    (fun x hx ↦ sub_nonneg.mpr (sinh_le_two_mul_of_mem hx)) hu
  linarith

private lemma sinh_le_add_cube_div_three_of_mem {u : ℝ} (hu : u ∈ Set.Icc 0 (1 / 2)) :
    Real.sinh u ≤ u + u ^ 3 / 3 := by
  have h := nonneg_on_Icc_of_deriv (b := 1 / 2) (by norm_num)
    (f := fun x ↦ x + x ^ 3 / 3 - Real.sinh x) (f' := fun x ↦ 1 + x ^ 2 - Real.cosh x)
    (by simp)
    (fun x _ ↦ (((hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 3)).sub
      (Real.hasDerivAt_sinh x)).congr_deriv (by norm_num))
    (fun x hx ↦ sub_nonneg.mpr (cosh_le_one_add_sq_of_mem hx)) hu
  linarith

/-- Fourth-order upper bound `cosh u ≤ 1 + u² / 2 + u⁴ / 12` on `[0, 1/2]`. -/
theorem cosh_le_taylor4_of_mem {u : ℝ} (hu : u ∈ Set.Icc 0 (1 / 2)) :
    Real.cosh u ≤ 1 + u ^ 2 / 2 + u ^ 4 / 12 := by
  have h := nonneg_on_Icc_of_deriv (b := 1 / 2) (by norm_num)
    (f := fun x ↦ 1 + x ^ 2 / 2 + x ^ 4 / 12 - Real.cosh x)
    (f' := fun x ↦ x + x ^ 3 / 3 - Real.sinh x) (by norm_num)
    (fun x _ ↦ ((((hasDerivAt_const x 1).add ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 4 x).div_const 12)).sub (Real.hasDerivAt_cosh x)).congr_deriv
      (by norm_num; ring))
    (fun x hx ↦ sub_nonneg.mpr (sinh_le_add_cube_div_three_of_mem hx)) hu
  linarith

/-- Fifth-order upper bound `sinh u ≤ u + u³ / 6 + u⁵ / 60` on `[0, 1/2]`. -/
theorem sinh_le_taylor5_of_mem {u : ℝ} (hu : u ∈ Set.Icc 0 (1 / 2)) :
    Real.sinh u ≤ u + u ^ 3 / 6 + u ^ 5 / 60 := by
  have h := nonneg_on_Icc_of_deriv (b := 1 / 2) (by norm_num)
    (f := fun x ↦ x + x ^ 3 / 6 + x ^ 5 / 60 - Real.sinh x)
    (f' := fun x ↦ 1 + x ^ 2 / 2 + x ^ 4 / 12 - Real.cosh x) (by norm_num)
    (fun x _ ↦ ((((hasDerivAt_id x).add ((hasDerivAt_pow 3 x).div_const 6)).add
      ((hasDerivAt_pow 5 x).div_const 60)).sub (Real.hasDerivAt_sinh x)).congr_deriv
      (by norm_num; ring))
    (fun x hx ↦ sub_nonneg.mpr (cosh_le_taylor4_of_mem hx)) hu
  linarith

/-! ### 3. Disproof of the Source `(t + 6t³, t, 3t)` Choice -/

private lemma ccE_6t3_lt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1 / 100) :
    ccE (t + 6 * t ^ 3) t (3 * t) < (51 / 10) * t ^ 3 := by
  set x : ℝ := t + 6 * t ^ 3
  set z : ℝ := 3 * t
  have hx_pos : 0 < x := by dsimp [x]; positivity
  have hx_le : x ≤ 1 / 50 := by
    dsimp [x]
    nlinarith [sq_nonneg t]
  have hcosx_lo : 99 / 100 ≤ Real.cos x := by
    have h1 := one_sub_sq_div_two_le_cos hx_pos.le
    nlinarith
  have hcosx_pos : 0 < Real.cos x := by linarith
  have hx_pi : x ≤ Real.pi := hx_le.trans (by linarith [Real.two_le_pi])
  have ht_pi : t ≤ Real.pi := ht1.le.trans (by linarith [Real.two_le_pi])
  have hcosx_le_cosy : Real.cos x ≤ Real.cos t :=
    Real.strictAntiOn_cos.antitoneOn ⟨ht0.le, ht_pi⟩ ⟨hx_pos.le, hx_pi⟩
      (by dsimp [x]; nlinarith [sq_nonneg t])
  have hcosy_hi : Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := cos_le_taylor4 ht0.le
  have hcosy_lo : 1 - t ^ 2 / 2 ≤ Real.cos t := one_sub_sq_div_two_le_cos ht0.le
  have hz_mem : z ∈ Set.Icc 0 (1 / 2) := ⟨by dsimp [z]; positivity, by dsimp [z]; linarith⟩
  have hcoshz_hi : Real.cosh z ≤ 1 + z ^ 2 / 2 + z ^ 4 / 12 := cosh_le_taylor4_of_mem hz_mem
  have hnum_le : Real.cosh z * Real.cos x - Real.cos t ≤ (46 / 10) * t ^ 2 := by
    have h1 : Real.cosh z * Real.cos x ≤
        (1 + z ^ 2 / 2 + z ^ 4 / 12) * (1 - t ^ 2 / 2 + t ^ 4 / 24) := by
      have hcy_nn : 0 ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by nlinarith [sq_nonneg t]
      have hcz_pos : 0 ≤ Real.cosh z := (Real.cosh_pos z).le
      exact (mul_le_mul_of_nonneg_left (hcosx_le_cosy.trans hcosy_hi) hcz_pos).trans
        (mul_le_mul_of_nonneg_right hcoshz_hi hcy_nn)
    have hpoly : (1 + z ^ 2 / 2 + z ^ 4 / 12) * (1 - t ^ 2 / 2 + t ^ 4 / 24) -
        (1 - t ^ 2 / 2) ≤ (46 / 10) * t ^ 2 := by
      have hsq : t ^ 2 ≤ 1 / 10000 := by nlinarith
      have h4 : t ^ 4 ≤ (1 / 10000) * t ^ 2 := by nlinarith [sq_nonneg t]
      have h6 : 0 ≤ t ^ 6 := pow_nonneg ht0.le 6
      have h8 : t ^ 8 ≤ (1 / 10000) * t ^ 6 := by nlinarith [pow_nonneg ht0.le 6]
      have hid : (1 + z ^ 2 / 2 + z ^ 4 / 12) * (1 - t ^ 2 / 2 + t ^ 4 / 24) -
          (1 - t ^ 2 / 2) =
          (9 / 2) * t ^ 2 + (109 / 24) * t ^ 4 - (51 / 16) * t ^ 6 + (9 / 32) * t ^ 8 := by
        dsimp [z]; ring
      linarith
    linarith
  have hfrac_le : (Real.cosh z * Real.cos x - Real.cos t) / Real.cos x ^ 2 ≤
      ((46 / 10) * t ^ 2) / (99 / 100) ^ 2 := by
    refine (div_le_div_of_nonneg_right hnum_le (sq_nonneg _)).trans
      (div_le_div_of_nonneg_left (by positivity) (by norm_num) ?_)
    nlinarith
  have hsiny_nn : 0 ≤ Real.sin t :=
    Real.sin_nonneg_of_nonneg_of_le_pi ht0.le ht_pi
  have hsiny_le : Real.sin t ≤ t := sin_le_self_of_nonneg ht0.le
  have hE_eq : ccE x t z =
      Real.sin t * ((Real.cosh z * Real.cos x - Real.cos t) / Real.cos x ^ 2) := by
    rw [ccE_apply]; field_simp [hcosx_pos.ne']
  have hE_le : ccE x t z ≤ t * (((46 / 10) * t ^ 2) / (99 / 100) ^ 2) := by
    rw [hE_eq]
    calc Real.sin t * ((Real.cosh z * Real.cos x - Real.cos t) / Real.cos x ^ 2)
        ≤ Real.sin t * (((46 / 10) * t ^ 2) / (99 / 100) ^ 2) :=
          mul_le_mul_of_nonneg_left hfrac_le hsiny_nn
      _ ≤ t * (((46 / 10) * t ^ 2) / (99 / 100) ^ 2) :=
          mul_le_mul_of_nonneg_right hsiny_le (by positivity)
  have ht3 : 0 < t ^ 3 := pow_pos ht0 3
  have hlt : t * (((46 / 10) * t ^ 2) / (99 / 100) ^ 2) < (51 / 10) * t ^ 3 := by
    rw [show t * (((46 / 10) * t ^ 2) / (99 / 100) ^ 2) =
      ((46 / 10) / (99 / 100) ^ 2) * t ^ 3 by ring]
    exact mul_lt_mul_of_pos_right (by norm_num) ht3
  exact hE_le.trans_lt hlt

/-- Disproof of the `(t + 6t³, t, 3t)` ansatz: for every `t₀ > 0`, there exists `t ∈ (0, t₀)`
violating `SatisfiesXYZSystem (t + 6t³) t (3t)` because `ccE(t + 6t³, t, 3t) < (51/10)t³`. -/
theorem not_eventually_6t3_satisfiesXYZ :
    ¬ ∃ t₀ > 0, ∀ t ∈ Set.Ioo 0 t₀, SatisfiesXYZSystem (t + 6 * t ^ 3) t (3 * t) := by
  rintro ⟨t₀, ht₀, h⟩
  let t : ℝ := min (t₀ / 2) (1 / 200)
  have ht_pos : 0 < t := lt_min (half_pos ht₀) (by norm_num)
  have ht_t₀ : t < t₀ := (min_le_left _ _).trans_lt (half_lt_self ht₀)
  have ht_100 : t < 1 / 100 := (min_le_right _ _).trans_lt (by norm_num)
  have hsat := h t ⟨ht_pos, ht_t₀⟩
  rw [satisfiesXYZSystem_iff] at hsat
  rcases hsat with ⟨_, _, _, _, _, h_neg, _⟩
  have hE := ccE_6t3_lt ht_pos ht_100
  have ht3 : 0 < t ^ 3 := pow_pos ht_pos 3
  linarith

/-! ### 4. Repaired `(t + 4t³, t, 3t)` Witness and Finite-Lifespan Bound -/

/-- Explicit verification of `SatisfiesXYZSystem` for `(t + 4t³, t, 3t)` at `t = 1/50`. -/
theorem satisfiesXYZ_4t3_at_one_div_fifty :
    SatisfiesXYZSystem (1 / 50 + 4 * (1 / 50) ^ 3) (1 / 50) (3 * (1 / 50)) := by
  set x : ℝ := 1 / 50 + 4 * (1 / 50) ^ 3
  set y : ℝ := 1 / 50
  set z : ℝ := 3 * (1 / 50)
  have hx0 : 0 < x := by dsimp [x]; norm_num
  have hy0 : 0 < y := by dsimp [y]; norm_num
  have hz0 : 0 < z := by dsimp [z]; norm_num
  have hx1 : x < 1 := by dsimp [x]; norm_num
  have hy1 : y < 1 := by dsimp [y]; norm_num
  have hxpi : x < Real.pi / 2 := by linarith [Real.two_le_pi]
  have hypi : y < Real.pi / 2 := by linarith [Real.two_le_pi]
  have hcosx_lo : 1 - x ^ 2 / 2 ≤ Real.cos x := one_sub_sq_div_two_le_cos hx0.le
  have hcosx_hi : Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := cos_le_taylor4 hx0.le
  have hcosx_pos : 0 < Real.cos x := by
    have h1 : 0 < 1 - x ^ 2 / 2 := by dsimp [x]; norm_num
    exact h1.trans_le hcosx_lo
  have hcosy_lo : 1 - y ^ 2 / 2 ≤ Real.cos y := one_sub_sq_div_two_le_cos hy0.le
  have hcosy_hi : Real.cos y ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 := cos_le_taylor4 hy0.le
  have hsiny_lo : y - y ^ 3 / 6 ≤ Real.sin y := sub_cube_div_six_le_sin hy0.le
  have hsiny_hi : Real.sin y ≤ y - y ^ 3 / 6 + y ^ 5 / 120 := sin_le_taylor5 hy0.le
  have hsiny_pos : 0 < Real.sin y := by
    have h1 : 0 < y - y ^ 3 / 6 := by dsimp [y]; norm_num
    exact h1.trans_le hsiny_lo
  have hcoshz_lo : 1 + z ^ 2 / 2 ≤ Real.cosh z := one_add_sq_div_two_le_cosh hz0.le
  have hcoshz_hi : Real.cosh z ≤ 1 + z ^ 2 / 2 + z ^ 4 / 12 :=
    cosh_le_taylor4_of_mem ⟨hz0.le, by dsimp [z]; norm_num⟩
  have hsinhz_lo : z + z ^ 3 / 6 ≤ Real.sinh z := add_cube_div_six_le_sinh hz0.le
  have hsinhz_pos : 0 < Real.sinh z := Real.sinh_pos_iff.mpr hz0
  have hE_eq : ccE x y z =
      Real.sin y * ((Real.cosh z * Real.cos x - Real.cos y) / Real.cos x ^ 2) := by
    rw [ccE_apply]; field_simp [hcosx_pos.ne']
  have hE_gt : x - y < ccE x y z := by
    have hnum_lo :
        (1 + z ^ 2 / 2) * (1 - x ^ 2 / 2) - (1 - y ^ 2 / 2 + y ^ 4 / 24) ≤
          Real.cosh z * Real.cos x - Real.cos y := by
      have h1 : (1 + z ^ 2 / 2) * (1 - x ^ 2 / 2) ≤ Real.cosh z * Real.cos x := by
        have hcx_nn : 0 ≤ 1 - x ^ 2 / 2 := by dsimp [x]; norm_num
        have hcz_nn : 0 ≤ Real.cosh z := (Real.cosh_pos z).le
        exact (mul_le_mul_of_nonneg_right hcoshz_lo hcx_nn).trans
          (mul_le_mul_of_nonneg_left hcosx_lo hcz_nn)
      linarith
    have hnum_pos : 0 ≤ (1 + z ^ 2 / 2) * (1 - x ^ 2 / 2) - (1 - y ^ 2 / 2 + y ^ 4 / 24) := by
      dsimp [x, y, z]; norm_num
    have hcos_sq_le : Real.cos x ^ 2 ≤ 1 := by nlinarith [Real.cos_le_one x]
    have hfrac_lo :
        (1 + z ^ 2 / 2) * (1 - x ^ 2 / 2) - (1 - y ^ 2 / 2 + y ^ 4 / 24) ≤
          (Real.cosh z * Real.cos x - Real.cos y) / Real.cos x ^ 2 := by
      have hdiv1 :
          (1 + z ^ 2 / 2) * (1 - x ^ 2 / 2) - (1 - y ^ 2 / 2 + y ^ 4 / 24) ≤
            ((1 + z ^ 2 / 2) * (1 - x ^ 2 / 2) - (1 - y ^ 2 / 2 + y ^ 4 / 24)) /
              Real.cos x ^ 2 :=
        (le_div_iff₀ (sq_pos_of_pos hcosx_pos)).mpr (mul_le_of_le_one_right hnum_pos hcos_sq_le)
      exact hdiv1.trans (div_le_div_of_nonneg_right hnum_lo (sq_nonneg _))
    have hprod_lo :
        (y - y ^ 3 / 6) *
            ((1 + z ^ 2 / 2) * (1 - x ^ 2 / 2) - (1 - y ^ 2 / 2 + y ^ 4 / 24)) ≤
          ccE x y z := by
      rw [hE_eq]
      exact (mul_le_mul_of_nonneg_right hsiny_lo hnum_pos).trans
        (mul_le_mul_of_nonneg_left hfrac_lo hsiny_pos.le)
    have hnum_gt : x - y <
        (y - y ^ 3 / 6) *
          ((1 + z ^ 2 / 2) * (1 - x ^ 2 / 2) - (1 - y ^ 2 / 2 + y ^ 4 / 24)) := by
      dsimp [x, y, z]; norm_num
    exact hnum_gt.trans_le hprod_lo
  have hE_pos : 0 < ccE x y z := by
    have hxy : 0 < x - y := by dsimp [x, y]; norm_num
    linarith
  have hE_hi :
      ccE x y z ≤
        (y - y ^ 3 / 6 + y ^ 5 / 120) *
          (((1 + z ^ 2 / 2 + z ^ 4 / 12) * (1 - x ^ 2 / 2 + x ^ 4 / 24) - (1 - y ^ 2 / 2)) /
            (1 - x ^ 2 / 2) ^ 2) := by
    have hnum_hi :
        Real.cosh z * Real.cos x - Real.cos y ≤
          (1 + z ^ 2 / 2 + z ^ 4 / 12) * (1 - x ^ 2 / 2 + x ^ 4 / 24) - (1 - y ^ 2 / 2) := by
      have hcx_nn : 0 ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by dsimp [x]; norm_num
      have hcz_nn : 0 ≤ Real.cosh z := (Real.cosh_pos z).le
      have h1 : Real.cosh z * Real.cos x ≤
          (1 + z ^ 2 / 2 + z ^ 4 / 12) * (1 - x ^ 2 / 2 + x ^ 4 / 24) :=
        (mul_le_mul_of_nonneg_left hcosx_hi hcz_nn).trans
          (mul_le_mul_of_nonneg_right hcoshz_hi hcx_nn)
      linarith
    have hU_nn :
        0 ≤ (1 + z ^ 2 / 2 + z ^ 4 / 12) * (1 - x ^ 2 / 2 + x ^ 4 / 24) - (1 - y ^ 2 / 2) := by
      dsimp [x, y, z]; norm_num
    have hcx_sq_lo : (1 - x ^ 2 / 2) ^ 2 ≤ Real.cos x ^ 2 := by
      have h1 : 0 ≤ 1 - x ^ 2 / 2 := by dsimp [x]; norm_num
      exact pow_le_pow_left₀ h1 hcosx_lo 2
    have hcx_sq_pos : 0 < (1 - x ^ 2 / 2) ^ 2 := by dsimp [x]; norm_num
    have hfrac_hi :
        (Real.cosh z * Real.cos x - Real.cos y) / Real.cos x ^ 2 ≤
          ((1 + z ^ 2 / 2 + z ^ 4 / 12) * (1 - x ^ 2 / 2 + x ^ 4 / 24) - (1 - y ^ 2 / 2)) /
            (1 - x ^ 2 / 2) ^ 2 :=
      (div_le_div_of_nonneg_right hnum_hi (sq_nonneg _)).trans
        (div_le_div_of_nonneg_left hU_nn hcx_sq_pos hcx_sq_lo)
    rw [hE_eq]
    exact (mul_le_mul_of_nonneg_left hfrac_hi hsiny_pos.le).trans
      (mul_le_mul_of_nonneg_right hsiny_hi (div_nonneg hU_nn hcx_sq_pos.le))
  have hterm_hi :
      Real.sin y / Real.cos x * (z / Real.sinh z) ≤
        (y - y ^ 3 / 6 + y ^ 5 / 120) / (1 - x ^ 2 / 2) * (z / (z + z ^ 3 / 6)) := by
    have h1 : Real.sin y / Real.cos x ≤ (y - y ^ 3 / 6 + y ^ 5 / 120) / (1 - x ^ 2 / 2) :=
      div_le_div₀ (by dsimp [y]; norm_num) hsiny_hi (by dsimp [x]; norm_num) hcosx_lo
    have h2 : z / Real.sinh z ≤ z / (z + z ^ 3 / 6) :=
      div_le_div_of_nonneg_left hz0.le (by dsimp [z]; norm_num) hsinhz_lo
    exact mul_le_mul h1 h2 (div_nonneg hz0.le hsinhz_pos.le)
      (div_nonneg (by dsimp [y]; norm_num) (by dsimp [x]; norm_num))
  have hode_lt : Real.sin y / Real.cos x * (z / Real.sinh z) < x - ccE x y z := by
    have hnum_sum :
        (y - y ^ 3 / 6 + y ^ 5 / 120) / (1 - x ^ 2 / 2) * (z / (z + z ^ 3 / 6)) +
          (y - y ^ 3 / 6 + y ^ 5 / 120) *
            (((1 + z ^ 2 / 2 + z ^ 4 / 12) * (1 - x ^ 2 / 2 + x ^ 4 / 24) - (1 - y ^ 2 / 2)) /
              (1 - x ^ 2 / 2) ^ 2) < x := by
      dsimp [x, y, z]; norm_num
    linarith
  have h_xE : 0 < x - ccE x y z :=
    lt_trans (mul_pos (div_pos hsiny_pos hcosx_pos) (div_pos hz0 hsinhz_pos)) hode_lt
  have h_half : 2 * x - ccE x y z < ccSqrtK x y z / 2 := by
    rw [ccSqrtK_apply]
    have hxy1 : x + y < 1 := by dsimp [x, y]; norm_num
    linarith [Real.two_le_pi]
  rw [satisfiesXYZSystem_iff]
  exact ⟨hx0, hy0, hz0, hxpi, hypi, by linarith, h_xE, hE_pos, hode_lt, h_half⟩

/-- Existence of constant-curvature blow-up comparison parameters `(K, δ, Δ, α, β)` with
`0 < K < π²` and exact hyperbolic ODE boundary matching on `segmentL δ Δ`. -/
theorem exists_constantCurvature_blowup_params :
    ∃ K δ Δ α β : ℝ,
      0 < K ∧ K < Real.pi ^ 2 ∧ 0 < δ ∧ 0 < Δ ∧ δ + Δ < 1 / 2 ∧ 0 < α ∧
        1 / 2 + δ < β ∧ β < 1 / 2 + δ + Δ / 2 ∧
        hyperbolicODE K α β (1 / 2 + δ) =
          Real.log (Real.cos (Real.sqrt K * ((1 - Δ) / 2)) /
            Real.cos (Real.sqrt K * ((2 * δ + Δ) / 2))) ∧
        hyperbolicODEDeriv K α β (1 / 2 + δ) =
          -Real.sqrt K * Real.tan (Real.sqrt K * ((1 - Δ) / 2)) -
            K * δ * Real.cos (Real.sqrt K * ((2 * δ + Δ) / 2)) ^ 2 /
              Real.cos (Real.sqrt K * ((1 - Δ) / 2)) ^ 2 := by
  let x : ℝ := 1 / 50 + 4 * (1 / 50) ^ 3
  let y : ℝ := 1 / 50
  let z : ℝ := 3 * (1 / 50)
  exact ⟨ccK x y z, ccDelta x y z, ccCapDelta x y z, ccAlpha x y z, ccBeta x y z,
    segmentL_params_of_satisfiesXYZSystem satisfiesXYZ_4t3_at_one_div_fifty⟩

/-- Finite-lifespan bound for general `C^1` characteristic wave solutions with constant curvature
`0 < K < π²`, zero initial data, and `u(τ, 0) ≤ 0` for `τ ≤ 1`. -/
theorem exists_constantCurvature_lt_pi_sq_blowup_of_bdry_nonpos :
    ∃ K : ℝ, 0 < K ∧ K < Real.pi ^ 2 ∧ ∃ β : ℝ, 0 < β ∧
      ∀ {T : ℝ≥0∞} {u : ℝ × ℝ → ℝ}, 0 < T → ContDiffOn ℝ 1 u (stripDomain T) →
        SatisfiesCharacteristicWaveOn (timeInterval T) (fun _ ↦ K) u →
        (∀ y ∈ rodInterval, u (0, y) = 0) →
        (∀ y ∈ rodInterval, partialTauOn (timeInterval T) u (0, y) = 0) →
        (∀ τ ∈ timeInterval T, τ ≤ 1 → u (τ, 0) ≤ 0) →
        T ≤ ENNReal.ofReal β ∧ T < ⊤ := by
  obtain ⟨K, δ, Δ, α, β, hK0, hKpi, hδ, hΔ, hδΔ, hα, hβ_lo, hβ_hi, hode_u, hode_du⟩ :=
    exists_constantCurvature_blowup_params
  have hβ_pos : 0 < β := by linarith
  refine ⟨K, hK0, hKpi, β, hβ_pos, fun {T u} hT hu hw hinit0 hinit_t hb0 ↦ ?_⟩
  exact lifespan_le_ofReal_of_not_mem_timeInterval hβ_pos.le
    (not_mem_timeInterval_of_segmentL_ode hK0 hKpi hδ hΔ hδΔ hα hβ_lo hβ_hi
      hode_u hode_du hT hu hw hinit0 hinit_t hb0)

/-! ### 5. Finite-Time Blow-Up for Constant Positive Curvature -/

/-- For some constant curvature `0 < K < π²`, every maximal `C^1` characteristic solution `(T, u)`
of the fixed-endpoint rod IBVP has finite lifespan `T < ⊤` and blows up at `T.toReal`. -/
theorem exists_constantCurvature_lt_pi_sq_blowup :
    ∃ K : ℝ, 0 < K ∧ K < Real.pi ^ 2 ∧
      ∀ T u, IsMaximalSolutionIBVP (fun _ ↦ K) T u → T < ⊤ ∧ BlowsUpAt u T.toReal := by
  obtain ⟨K, hK0, hKpi, β, _, hbd⟩ := exists_constantCurvature_lt_pi_sq_blowup_of_bdry_nonpos
  refine ⟨K, hK0, hKpi, fun T u hmax ↦ ?_⟩
  have hsol := hmax.toIsSolution
  have hT_lt : T < ⊤ :=
    (hbd hsol.pos_T hsol.contDiffOn hsol.wave hsol.init_pos hsol.init_vel
      (fun τ hτ _ ↦ (hsol.bdry_left τ hτ).le)).2
  refine ⟨hT_lt, ?_⟩
  rcases isMaximalSolutionIBVP_blowup_alternative continuousOn_const hmax with rfl | hblow
  · exact absurd rfl hT_lt.ne
  · exact hblow

/-- Existence of a maximal `C^1` characteristic solution `(T, u)` blowing up in finite time for
some constant positive curvature `0 < K < π²`. -/
theorem exists_constantCurvature_lt_pi_sq_blowup_sol :
    ∃ K : ℝ, 0 < K ∧ K < Real.pi ^ 2 ∧
      ∃ T u, IsMaximalSolutionIBVP (fun _ ↦ K) T u ∧ T < ⊤ ∧ BlowsUpAt u T.toReal := by
  obtain ⟨K, hK0, hKpi, hfor⟩ := exists_constantCurvature_lt_pi_sq_blowup
  obtain ⟨T, u, hmax⟩ := exists_isMaximalSolutionIBVP (K := fun _ ↦ K) continuousOn_const
  exact ⟨K, hK0, hKpi, T, u, hmax, hfor T u hmax⟩

end Papers.arxiv_2507_21227
