module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Idris Dag, Serkan Uğurluoğlu, Nihat Adar,
   "A time-space B-spline integrator for the Burgers' equation", arXiv:2510.09408,
   https://arxiv.org/abs/2510.09408. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_09408.BurgersPDE
public import Papers.arxiv_2510_09408.BSplineBases

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source Discrepancy Counterexamples and Repaired Statements

Formalizes Lean counterexamples on genuine spline and PDE carriers, together with the corresponding
repaired identities and equivalences, for the mathematical discrepancies in
`spatimequadraticcubicbsplineburiterative.tex`:

1. **Quadratic temporal B-spline prefactor and Table 1**:
   Eq. (4) prints the prefactor `1 / \Delta t` instead of `1 / \Delta t^2` (and writes `t^{i+2}` in
   the third branch); Table 1 shifts column labels left by one index (`t^{j-2}, ..., t^{j+1}`
   instead of `t^{j-1}, ..., t^{j+2}`) and reverses the derivative signs.
2. **Cubic spatial B-spline third branch, Table 2, and Eq. (8a)**:
   Eq. (7) writes `x_{i-1} - x` in the third branch `[x_i, x_{i+1}]` instead of `x_{i+1} - x`,
   producing a jump discontinuity at `x_{i+1}`; Table 2 reverses the first-derivative signs;
   Eq. (8a) writes `\sigma_{i-1}^{j-1}` instead of `\sigma_{i-1}^j`.
3. **Collocation step equation (Eq. (12))**:
   Eq. (12) writes `- 3 \nu \Delta t / (2 h^2)` on `\sigma_{i-1}^j` and `\sigma_{i+1}^j` instead of
   `- 3 \nu \Delta t / h^2`, violating constant steady states when `\nu \neq 0`.
4. **Dirichlet boundary equations (Eq. (13))**:
   The left equation uses `\sigma_0^j + 4\sigma_1^j + \sigma_2^j = U_0` (shifted to `x_1`), and both
   boundary equations omit the previous-step contribution `\delta^{j-1}` from Eq. (6).
5. **Numerical test boundary values (Section 2.1(a)–(b))**:
   Test Problem (a) prescribes `u(1, t) = 0`, whereas the exact formula satisfies `u(1, t) > 0` for
   `t > 0`; Test Problem (b) prescribes `u(0, t) = 1` and `u(1, t) = 0.2`, which are the spatial
   asymptotic limits `x → -∞` and `x → +∞` while exact values lie strictly in `(0.2, 1)`.
6. **Discrete $L_2$ norm formula (Section 2.1)**:
   The printed expression omits the square on `|U_i^j - (U_N)_i^j|` and the mesh step `h`, failing
   positive homogeneity.

## Main declarations

* `printedQuadBSpline`, `printedQuadBSpline_eq_dt_mul_quadBSpline`,
  `printedQuadBSpline_at_grid_eq_dt`, `erratum_eq4_prefactor_counterexample`,
  `erratum_eq4_eq6_counterexample`, `erratum_table1_sign_shift_counterexample`,
  `repaired_table1_values`, `repaired_eq6_grid_identities`
* `printedCubicBSpline`, `erratum_eq7_branch3_discontinuity`, `repaired_cubicBSpline_contDiff`,
  `erratum_table2_deriv_sign_counterexample`, `repaired_table2_values`, `printedEq8aDeriv`,
  `erratum_eq8a_index_counterexample`, `repaired_eq8a_spatial_deriv`
* `printedEq12LHS`, `repairedEq12LHS`, `printedEq12RHS`,
  `erratum_eq12_constant_steady_state_counterexample`, `repaired_eq12_const`,
  `repaired_eq12_iff_burgersResidual`
* `printedEq13Left`, `printedEq13Right`, `erratum_eq13_left_boundary_counterexample`,
  `erratum_eq13_missing_prev_step_counterexample`, `repaired_eq13_left_iff`,
  `repaired_eq13_right_iff`
* `erratum_test_a_right_boundary`, `erratum_test_b_boundary_values`,
  `erratum_test_b_asymptotic_limits`
* `printedDiscreteL2Norm`, `erratum_discrete_l2_norm_counterexample`,
  `repaired_discreteL2Norm_smul`

## Source correspondence

* `spatimequadraticcubicbsplineburiterative.tex`:
  Section 2 (Eqs. (4), (6), (7), (8a), (11), (12), (13); Tables 1 and 2) and Section 2.1
  (discrete error norms; Test Problems (a) and (b), Eqs. (15) and (16)).

## Formalization Notes

See the enumerated items above and the corresponding counterexample and repaired declarations in
this module.
-/

@[expose] public section

namespace Papers.arxiv_2510_09408

open Filter Set Topology

/-! ### 1. Quadratic Temporal B-Spline Prefactor and Table 1 -/

section QuadBSplineErrata

/-- Printed four-branch quadratic B-spline formula with prefactor `1 / dt` in place of `1 / dt ^ 2`
(evaluating the third branch with `gridPoint t₀ dt (j + 2) - t` rather than the `t^{i+2}` index
typo). -/
noncomputable def printedQuadBSpline (t₀ dt : ℝ) (j : ℤ) (t : ℝ) : ℝ :=
  (1 / dt) *
    if gridPoint t₀ dt (j - 1) ≤ t ∧ t ≤ gridPoint t₀ dt j then
      (gridPoint t₀ dt (j + 2) - t) ^ 2 - 3 * (gridPoint t₀ dt (j + 1) - t) ^ 2 +
        3 * (gridPoint t₀ dt j - t) ^ 2
    else if gridPoint t₀ dt j ≤ t ∧ t ≤ gridPoint t₀ dt (j + 1) then
      (gridPoint t₀ dt (j + 2) - t) ^ 2 - 3 * (gridPoint t₀ dt (j + 1) - t) ^ 2
    else if gridPoint t₀ dt (j + 1) ≤ t ∧ t ≤ gridPoint t₀ dt (j + 2) then
      (gridPoint t₀ dt (j + 2) - t) ^ 2
    else 0

/-- Definitional expansion of `printedQuadBSpline`. -/
theorem printedQuadBSpline_def (t₀ dt : ℝ) (j : ℤ) :
    printedQuadBSpline t₀ dt j = fun t ↦
      (1 / dt) *
        if gridPoint t₀ dt (j - 1) ≤ t ∧ t ≤ gridPoint t₀ dt j then
          (gridPoint t₀ dt (j + 2) - t) ^ 2 - 3 * (gridPoint t₀ dt (j + 1) - t) ^ 2 +
            3 * (gridPoint t₀ dt j - t) ^ 2
        else if gridPoint t₀ dt j ≤ t ∧ t ≤ gridPoint t₀ dt (j + 1) then
          (gridPoint t₀ dt (j + 2) - t) ^ 2 - 3 * (gridPoint t₀ dt (j + 1) - t) ^ 2
        else if gridPoint t₀ dt (j + 1) ≤ t ∧ t ≤ gridPoint t₀ dt (j + 2) then
          (gridPoint t₀ dt (j + 2) - t) ^ 2
        else 0 := rfl

/-- Pointwise evaluation of `printedQuadBSpline`. -/
@[simp, grind =]
theorem printedQuadBSpline_apply (t₀ dt : ℝ) (j : ℤ) (t : ℝ) :
    printedQuadBSpline t₀ dt j t =
      (1 / dt) *
        if gridPoint t₀ dt (j - 1) ≤ t ∧ t ≤ gridPoint t₀ dt j then
          (gridPoint t₀ dt (j + 2) - t) ^ 2 - 3 * (gridPoint t₀ dt (j + 1) - t) ^ 2 +
            3 * (gridPoint t₀ dt j - t) ^ 2
        else if gridPoint t₀ dt j ≤ t ∧ t ≤ gridPoint t₀ dt (j + 1) then
          (gridPoint t₀ dt (j + 2) - t) ^ 2 - 3 * (gridPoint t₀ dt (j + 1) - t) ^ 2
        else if gridPoint t₀ dt (j + 1) ≤ t ∧ t ≤ gridPoint t₀ dt (j + 2) then
          (gridPoint t₀ dt (j + 2) - t) ^ 2
        else 0 := rfl

/-- For any positive step `0 < dt`, the printed quadratic B-spline formula equals
`dt * quadBSpline t₀ dt j t`. -/
theorem printedQuadBSpline_eq_dt_mul_quadBSpline {t₀ dt : ℝ} (hdt : 0 < dt) (j : ℤ) (t : ℝ) :
    printedQuadBSpline t₀ dt j t = dt * quadBSpline t₀ dt j t := by
  rw [printedQuadBSpline_apply, quadBSpline_eq_piecewise hdt]
  have hdt0 : dt ≠ 0 := hdt.ne'
  field_simp

/-- At the knot `gridPoint t₀ dt j`, `printedQuadBSpline` evaluates to `dt` rather than `1`. -/
theorem printedQuadBSpline_at_grid_eq_dt {t₀ dt : ℝ} (hdt : 0 < dt) (j : ℤ) :
    printedQuadBSpline t₀ dt j (gridPoint t₀ dt j) = dt := by
  rw [printedQuadBSpline_eq_dt_mul_quadBSpline hdt, quadBSpline_gridPoint hdt j j,
    ite_eq_left (Or.inl rfl), mul_one]

/-- Counterexample to the `1 / dt` prefactor at `t₀ = 0`, `dt = 1 / 2`, `j = 0`:
`printedQuadBSpline 0 (1 / 2) 0 (gridPoint 0 (1 / 2) 0) = 1 / 2 ≠ 1`. -/
theorem erratum_eq4_prefactor_counterexample :
    printedQuadBSpline 0 (1 / 2) 0 (gridPoint 0 (1 / 2) 0) = 1 / 2 ∧
      printedQuadBSpline 0 (1 / 2) 0 (gridPoint 0 (1 / 2) 0) ≠ 1 := by
  have h := printedQuadBSpline_at_grid_eq_dt (t₀ := 0) (by norm_num : (0 : ℝ) < 1 / 2) 0
  exact ⟨h, by linarith⟩

/-- General counterexample to the `1 / dt` prefactor: whenever `0 < dt` and `dt ≠ 1`,
`printedQuadBSpline t₀ dt j (gridPoint t₀ dt j) = dt ≠ 1`. -/
theorem erratum_eq4_prefactor_general_counterexample {t₀ dt : ℝ} (hdt : 0 < dt) (hdt1 : dt ≠ 1)
    (j : ℤ) :
    printedQuadBSpline t₀ dt j (gridPoint t₀ dt j) = dt ∧
      printedQuadBSpline t₀ dt j (gridPoint t₀ dt j) ≠ 1 := by
  have h := printedQuadBSpline_at_grid_eq_dt (t₀ := t₀) hdt j
  exact ⟨h, by rwa [h]⟩

/-- Expansion using `printedQuadBSpline` with unit coefficients `δ = 1` at `dt = 1 / 2` evaluates
to `1` at `t^0`, contradicting the unit-sum grid formula `δ^{j-1} + δ^j = 2`. -/
theorem erratum_eq4_eq6_counterexample :
    (∑ j ∈ Finset.Icc (-1 : ℤ) (1 : ℤ),
        (1 : ℝ) * printedQuadBSpline 0 (1 / 2) j (gridPoint 0 (1 / 2) 0)) = 1 ∧
      (∑ j ∈ Finset.Icc (-1 : ℤ) (1 : ℤ),
        (1 : ℝ) * printedQuadBSpline 0 (1 / 2) j (gridPoint 0 (1 / 2) 0)) ≠ (1 : ℝ) + 1 := by
  have hsum :
      (∑ j ∈ Finset.Icc (-1 : ℤ) (1 : ℤ),
        (1 : ℝ) * printedQuadBSpline 0 (1 / 2) j (gridPoint 0 (1 / 2) 0)) =
      (1 / 2 : ℝ) * timeSplineApprox 0 (1 / 2) 1 (fun _ _ ↦ 1) 0 0 := by
    rw [timeSplineApprox_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [printedQuadBSpline_eq_dt_mul_quadBSpline (by norm_num : (0 : ℝ) < 1 / 2),
      gridPoint_zero]
    ring
  have hval : timeSplineApprox 0 (1 / 2) 1 (fun _ _ ↦ 1) 0 (gridPoint 0 (1 / 2) 0) = 2 := by
    rw [timeSplineApprox_grid (by norm_num : (0 : ℝ) < 1 / 2) _ 0
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)]
    norm_num
  rw [gridPoint_zero] at hval
  have heq :
      (∑ j ∈ Finset.Icc (-1 : ℤ) (1 : ℤ),
        (1 : ℝ) * printedQuadBSpline 0 (1 / 2) j (gridPoint 0 (1 / 2) 0)) = 1 := by
    rw [hsum, hval]
    norm_num
  exact ⟨heq, by linarith⟩

/-- Counterexample showing the column-index shift and derivative-sign reversal in the tabulated
quadratic B-spline nodal values: for normalized `quadBSpline 0 1 0`, the value at `t^{-1}` is `0`
(not `1`), the value at `t^1` is `1` (not `0`), and the derivatives at `t^0` and `t^1` are `2` and
`-2` (not `-2` and `2`). -/
theorem erratum_table1_sign_shift_counterexample :
    quadBSpline 0 1 0 (gridPoint 0 1 (-2)) = 0 ∧
      quadBSpline 0 1 0 (gridPoint 0 1 (-1)) = 0 ∧
      quadBSpline 0 1 0 (gridPoint 0 1 (-1)) ≠ 1 ∧
      quadBSpline 0 1 0 (gridPoint 0 1 0) = 1 ∧
      quadBSpline 0 1 0 (gridPoint 0 1 1) = 1 ∧
      quadBSpline 0 1 0 (gridPoint 0 1 1) ≠ 0 ∧
      deriv (quadBSpline 0 1 0) (gridPoint 0 1 0) = 2 ∧
      deriv (quadBSpline 0 1 0) (gridPoint 0 1 0) ≠ -2 ∧
      deriv (quadBSpline 0 1 0) (gridPoint 0 1 1) = -2 ∧
      deriv (quadBSpline 0 1 0) (gridPoint 0 1 1) ≠ 2 := by
  have hdt : (0 : ℝ) < 1 := zero_lt_one
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [quadBSpline_gridPoint hdt]; simp
  · rw [quadBSpline_gridPoint hdt]; simp
  · rw [quadBSpline_gridPoint hdt]; simp
  · rw [quadBSpline_gridPoint hdt]; simp
  · rw [quadBSpline_gridPoint hdt]; simp
  · rw [quadBSpline_gridPoint hdt]; simp
  · rw [deriv_quadBSpline_gridPoint hdt]; simp
  · rw [deriv_quadBSpline_gridPoint hdt]; norm_num
  · rw [deriv_quadBSpline_gridPoint hdt]; norm_num
  · rw [deriv_quadBSpline_gridPoint hdt]; norm_num

/-- Sharp repaired nodal values and first derivatives of `quadBSpline` at all grid points
`gridPoint t₀ dt k` (`k ∈ {j - 1, j, j + 1, j + 2}` gives values `0, 1, 1, 0` and derivatives
`0, 2 / dt, -2 / dt, 0`). -/
theorem repaired_table1_values {t₀ dt : ℝ} (hdt : 0 < dt) (j k : ℤ) :
    quadBSpline t₀ dt j (gridPoint t₀ dt k) = (if k = j ∨ k = j + 1 then 1 else 0) ∧
      deriv (quadBSpline t₀ dt j) (gridPoint t₀ dt k) =
        (if k = j then 2 / dt else if k = j + 1 then -2 / dt else 0) :=
  ⟨quadBSpline_gridPoint hdt j k, deriv_quadBSpline_gridPoint hdt j k⟩

/-- Sharp repaired nodal evaluation and temporal derivative identities for `timeSplineApprox`
at any grid point `gridPoint t₀ dt k` with `k ∈ Finset.Icc 0 n`. -/
theorem repaired_eq6_grid_identities {t₀ dt : ℝ} (hdt : 0 < dt) {n : ℕ} (δ : ℤ → ℝ → ℝ)
    (x : ℝ) {k : ℤ} (hk : k ∈ Finset.Icc (0 : ℤ) (n : ℤ)) :
    timeSplineApprox t₀ dt n δ x (gridPoint t₀ dt k) = δ (k - 1) x + δ k x ∧
      HasDerivAt (timeSplineApprox t₀ dt n δ x) ((2 / dt) * (-δ (k - 1) x + δ k x))
        (gridPoint t₀ dt k) :=
  ⟨timeSplineApprox_grid hdt δ x hk, hasDerivAt_timeSplineApprox_grid hdt δ x hk⟩

end QuadBSplineErrata

/-! ### 2. Cubic Spatial B-Spline Discontinuity, Table 2 Signs, and Eq. (8a) Index -/

section CubicBSplineErrata

/-- Printed five-branch cubic B-spline formula with `gridPoint x₀ h (i - 1) - x` in the third
branch `[x_i, x_{i+1}]` instead of `gridPoint x₀ h (i + 1) - x`. -/
noncomputable def printedCubicBSpline (x₀ h : ℝ) (i : ℤ) (x : ℝ) : ℝ :=
  (1 / h ^ 3) *
    if gridPoint x₀ h (i - 2) ≤ x ∧ x ≤ gridPoint x₀ h (i - 1) then
      (x - gridPoint x₀ h (i - 2)) ^ 3
    else if gridPoint x₀ h (i - 1) ≤ x ∧ x ≤ gridPoint x₀ h i then
      h ^ 3 + 3 * h ^ 2 * (x - gridPoint x₀ h (i - 1)) +
        3 * h * (x - gridPoint x₀ h (i - 1)) ^ 2 - 3 * (x - gridPoint x₀ h (i - 1)) ^ 3
    else if gridPoint x₀ h i ≤ x ∧ x ≤ gridPoint x₀ h (i + 1) then
      h ^ 3 + 3 * h ^ 2 * (gridPoint x₀ h (i - 1) - x) +
        3 * h * (gridPoint x₀ h (i - 1) - x) ^ 2 - 3 * (gridPoint x₀ h (i - 1) - x) ^ 3
    else if gridPoint x₀ h (i + 1) ≤ x ∧ x ≤ gridPoint x₀ h (i + 2) then
      (gridPoint x₀ h (i + 2) - x) ^ 3
    else 0

/-- Definitional expansion of `printedCubicBSpline`. -/
theorem printedCubicBSpline_def (x₀ h : ℝ) (i : ℤ) :
    printedCubicBSpline x₀ h i = fun x ↦
      (1 / h ^ 3) *
        if gridPoint x₀ h (i - 2) ≤ x ∧ x ≤ gridPoint x₀ h (i - 1) then
          (x - gridPoint x₀ h (i - 2)) ^ 3
        else if gridPoint x₀ h (i - 1) ≤ x ∧ x ≤ gridPoint x₀ h i then
          h ^ 3 + 3 * h ^ 2 * (x - gridPoint x₀ h (i - 1)) +
            3 * h * (x - gridPoint x₀ h (i - 1)) ^ 2 - 3 * (x - gridPoint x₀ h (i - 1)) ^ 3
        else if gridPoint x₀ h i ≤ x ∧ x ≤ gridPoint x₀ h (i + 1) then
          h ^ 3 + 3 * h ^ 2 * (gridPoint x₀ h (i - 1) - x) +
            3 * h * (gridPoint x₀ h (i - 1) - x) ^ 2 - 3 * (gridPoint x₀ h (i - 1) - x) ^ 3
        else if gridPoint x₀ h (i + 1) ≤ x ∧ x ≤ gridPoint x₀ h (i + 2) then
          (gridPoint x₀ h (i + 2) - x) ^ 3
        else 0 := rfl

/-- Pointwise evaluation of `printedCubicBSpline`. -/
@[simp, grind =]
theorem printedCubicBSpline_apply (x₀ h : ℝ) (i : ℤ) (x : ℝ) :
    printedCubicBSpline x₀ h i x =
      (1 / h ^ 3) *
        if gridPoint x₀ h (i - 2) ≤ x ∧ x ≤ gridPoint x₀ h (i - 1) then
          (x - gridPoint x₀ h (i - 2)) ^ 3
        else if gridPoint x₀ h (i - 1) ≤ x ∧ x ≤ gridPoint x₀ h i then
          h ^ 3 + 3 * h ^ 2 * (x - gridPoint x₀ h (i - 1)) +
            3 * h * (x - gridPoint x₀ h (i - 1)) ^ 2 - 3 * (x - gridPoint x₀ h (i - 1)) ^ 3
        else if gridPoint x₀ h i ≤ x ∧ x ≤ gridPoint x₀ h (i + 1) then
          h ^ 3 + 3 * h ^ 2 * (gridPoint x₀ h (i - 1) - x) +
            3 * h * (gridPoint x₀ h (i - 1) - x) ^ 2 - 3 * (gridPoint x₀ h (i - 1) - x) ^ 3
        else if gridPoint x₀ h (i + 1) ≤ x ∧ x ≤ gridPoint x₀ h (i + 2) then
          (gridPoint x₀ h (i + 2) - x) ^ 3
        else 0 := rfl

private lemma printedCubicBSpline_eq_on_Ioo_zero_one {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    printedCubicBSpline 0 1 0 x =
      1 + 3 * (-1 - x) + 3 * (-1 - x) ^ 2 - 3 * (-1 - x) ^ 3 := by
  rw [printedCubicBSpline_apply]
  simp only [gridPoint_apply]
  norm_num
  rw [ite_eq_right (fun h ↦ by linarith [hx.1, h.2]),
    ite_eq_right (fun h ↦ by linarith [hx.1, h.2]),
    ite_eq_left ⟨hx.1.le, hx.2.le⟩]

private lemma printedCubicBSpline_eq_on_Ioo_one_two {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
    printedCubicBSpline 0 1 0 x = (2 - x) ^ 3 := by
  rw [printedCubicBSpline_apply]
  simp only [gridPoint_apply]
  norm_num
  rw [ite_eq_right (fun h ↦ by linarith [hx.1, h.2]),
    ite_eq_right (fun h ↦ by linarith [hx.1, h.2]),
    ite_eq_right (fun h ↦ by linarith [hx.1, h.2]),
    ite_eq_left ⟨hx.1.le, hx.2.le⟩]

/-- Value of `printedCubicBSpline 0 1 0` at `x = 1`. -/
theorem printedCubicBSpline_zero_one_at_one : printedCubicBSpline 0 1 0 1 = 31 := by
  rw [printedCubicBSpline_apply]
  simp only [gridPoint_apply]
  norm_num

/-- Counterexample showing the third-branch discontinuity of `printedCubicBSpline`: for
`x₀ = 0, h = 1, i = 0`, `printedCubicBSpline 0 1 0` has left limit `31` and right limit `1` at
`x = 1`, hence fails continuity at `x = 1` (contradicting global `C^2` regularity). -/
theorem erratum_eq7_branch3_discontinuity :
    Tendsto (printedCubicBSpline 0 1 0) (nhdsWithin 1 (Set.Ioo 0 1)) (𝓝 31) ∧
      Tendsto (printedCubicBSpline 0 1 0) (nhdsWithin 1 (Set.Ioo 1 2)) (𝓝 1) ∧
      ¬ ContinuousAt (printedCubicBSpline 0 1 0) 1 := by
  have hleft_poly :
      Tendsto (fun x : ℝ ↦ 1 + 3 * (-1 - x) + 3 * (-1 - x) ^ 2 - 3 * (-1 - x) ^ 3)
        (nhdsWithin 1 (Set.Ioo 0 1)) (𝓝 31) := by
    have hcont :
        Continuous (fun x : ℝ ↦ 1 + 3 * (-1 - x) + 3 * (-1 - x) ^ 2 - 3 * (-1 - x) ^ 3) := by
      fun_prop
    have heval : (1 : ℝ) + 3 * (-1 - 1) + 3 * (-1 - 1) ^ 2 - 3 * (-1 - 1) ^ 3 = 31 := by
      norm_num
    simpa [heval] using hcont.continuousWithinAt.tendsto (s := Set.Ioo (0 : ℝ) 1) (x := (1 : ℝ))
  have hleft : Tendsto (printedCubicBSpline 0 1 0) (nhdsWithin 1 (Set.Ioo 0 1)) (𝓝 31) := by
    refine hleft_poly.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (printedCubicBSpline_eq_on_Ioo_zero_one hx).symm
  have hright_poly : Tendsto (fun x : ℝ ↦ (2 - x) ^ 3) (nhdsWithin 1 (Set.Ioo 1 2)) (𝓝 1) := by
    have hcont : Continuous (fun x : ℝ ↦ (2 - x) ^ 3) := by fun_prop
    have heval : ((2 : ℝ) - 1) ^ 3 = 1 := by norm_num
    simpa [heval] using hcont.continuousWithinAt.tendsto (s := Set.Ioo (1 : ℝ) 2) (x := (1 : ℝ))
  have hright : Tendsto (printedCubicBSpline 0 1 0) (nhdsWithin 1 (Set.Ioo 1 2)) (𝓝 1) := by
    refine hright_poly.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact (printedCubicBSpline_eq_on_Ioo_one_two hx).symm
  refine ⟨hleft, hright, fun hc ↦ ?_⟩
  have : (nhdsWithin (1 : ℝ) (Set.Ioo 1 2)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num : (1 : ℝ) ≠ 2)]
    exact ⟨le_rfl, by norm_num⟩
  have hc_right : Tendsto (printedCubicBSpline 0 1 0) (nhdsWithin 1 (Set.Ioo 1 2)) (𝓝 31) := by
    rw [← printedCubicBSpline_zero_one_at_one]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have heq : (1 : ℝ) = 31 := tendsto_nhds_unique hright hc_right
  norm_num at heq

/-- Repaired global `C^2` regularity and piecewise formula for `cubicBSpline` using
`gridPoint x₀ h (i + 1) - x` in the third branch. -/
theorem repaired_cubicBSpline_contDiff {x₀ h : ℝ} (hh : 0 < h) (i : ℤ) :
    ContDiff ℝ 2 (cubicBSpline x₀ h i) ∧
      ∀ x : ℝ, cubicBSpline x₀ h i x =
        (1 / h ^ 3) *
          if gridPoint x₀ h (i - 2) ≤ x ∧ x ≤ gridPoint x₀ h (i - 1) then
            (x - gridPoint x₀ h (i - 2)) ^ 3
          else if gridPoint x₀ h (i - 1) ≤ x ∧ x ≤ gridPoint x₀ h i then
            h ^ 3 + 3 * h ^ 2 * (x - gridPoint x₀ h (i - 1)) +
              3 * h * (x - gridPoint x₀ h (i - 1)) ^ 2 - 3 * (x - gridPoint x₀ h (i - 1)) ^ 3
          else if gridPoint x₀ h i ≤ x ∧ x ≤ gridPoint x₀ h (i + 1) then
            h ^ 3 + 3 * h ^ 2 * (gridPoint x₀ h (i + 1) - x) +
              3 * h * (gridPoint x₀ h (i + 1) - x) ^ 2 - 3 * (gridPoint x₀ h (i + 1) - x) ^ 3
          else if gridPoint x₀ h (i + 1) ≤ x ∧ x ≤ gridPoint x₀ h (i + 2) then
            (gridPoint x₀ h (i + 2) - x) ^ 3
          else 0 :=
  ⟨contDiff_two_cubicBSpline x₀ h i, cubicBSpline_eq_piecewise hh i⟩

/-- Counterexample to the tabulated first-derivative signs of the cubic B-spline: for
`cubicBSpline 0 1 0`, the derivatives at `x_{-1}` and `x_1` are `3` and `-3` rather than `-3` and
`3`. -/
theorem erratum_table2_deriv_sign_counterexample :
    deriv (cubicBSpline 0 1 0) (gridPoint 0 1 (-1)) = 3 ∧
      deriv (cubicBSpline 0 1 0) (gridPoint 0 1 (-1)) ≠ -3 ∧
      deriv (cubicBSpline 0 1 0) (gridPoint 0 1 1) = -3 ∧
      deriv (cubicBSpline 0 1 0) (gridPoint 0 1 1) ≠ 3 := by
  have hh : (0 : ℝ) < 1 := zero_lt_one
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [deriv_cubicBSpline_gridPoint hh]; simp
  · rw [deriv_cubicBSpline_gridPoint hh]; norm_num
  · rw [deriv_cubicBSpline_gridPoint hh]; norm_num
  · rw [deriv_cubicBSpline_gridPoint hh]; norm_num

/-- Sharp repaired nodal values, first derivatives, and second derivatives of `cubicBSpline` at
all grid points `gridPoint x₀ h k`. -/
theorem repaired_table2_values {x₀ h : ℝ} (hh : 0 < h) (i k : ℤ) :
    cubicBSpline x₀ h i (gridPoint x₀ h k) =
        (if k = i - 1 ∨ k = i + 1 then 1 else if k = i then 4 else 0) ∧
      deriv (cubicBSpline x₀ h i) (gridPoint x₀ h k) =
        (if k = i - 1 then 3 / h else if k = i + 1 then -3 / h else 0) ∧
      deriv (deriv (cubicBSpline x₀ h i)) (gridPoint x₀ h k) =
        (if k = i - 1 ∨ k = i + 1 then 6 / h ^ 2 else if k = i then -12 / h ^ 2 else 0) :=
  ⟨cubicBSpline_gridPoint hh i k, deriv_cubicBSpline_gridPoint hh i k,
    deriv_deriv_cubicBSpline_gridPoint hh i k⟩

/-- Printed spatial derivative formula `(3 / h) * (-σ (j - 1) (i - 1) + σ j (i + 1))` from the
first time-level spatial derivative equation, containing `σ (j - 1) (i - 1)` in place of
`σ j (i - 1)`. -/
noncomputable def printedEq8aDeriv (h : ℝ) (σ : ℤ → ℤ → ℝ) (i j : ℤ) : ℝ :=
  (3 / h) * (-σ (j - 1) (i - 1) + σ j (i + 1))

/-- Definitional expansion of `printedEq8aDeriv`. -/
theorem printedEq8aDeriv_def (h : ℝ) (σ : ℤ → ℤ → ℝ) (i j : ℤ) :
    printedEq8aDeriv h σ i j = (3 / h) * (-σ (j - 1) (i - 1) + σ j (i + 1)) := rfl

/-- Pointwise evaluation of `printedEq8aDeriv`. -/
@[simp, grind =]
theorem printedEq8aDeriv_apply (h : ℝ) (σ : ℤ → ℤ → ℝ) (i j : ℤ) :
    printedEq8aDeriv h σ i j = (3 / h) * (-σ (j - 1) (i - 1) + σ j (i + 1)) := rfl

/-- Counterexample showing the time-index shift in `printedEq8aDeriv`: with `σ 0 _ = 0` and
`σ 1 (-1) = 1` (all other entries `0`), `printedEq8aDeriv 1 σ 0 1 = 0`, whereas the actual
spatial derivative of `spaceSplineApprox 0 1 2 (σ 1)` at `gridPoint 0 1 0` is `-3`. -/
theorem erratum_eq8a_index_counterexample :
    let σ : ℤ → ℤ → ℝ := fun j k ↦ if j = 1 ∧ k = -1 then 1 else 0
    printedEq8aDeriv 1 σ 0 1 = 0 ∧
      deriv (spaceSplineApprox 0 1 2 (σ 1)) (gridPoint 0 1 0) = -3 ∧
      deriv (spaceSplineApprox 0 1 2 (σ 1)) (gridPoint 0 1 0) ≠ printedEq8aDeriv 1 σ 0 1 := by
  intro σ
  have hderiv : deriv (spaceSplineApprox 0 1 2 (σ 1)) (gridPoint 0 1 0) = -3 := by
    have hd := hasDerivAt_spaceSplineApprox_grid (x₀ := 0) (by norm_num : (0 : ℝ) < 1) (m := 2)
      (σ 1) (k := 0) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    rw [hd.deriv]
    norm_num [σ]
  have hprint : printedEq8aDeriv 1 σ 0 1 = 0 := by
    norm_num [printedEq8aDeriv_apply, σ]
  exact ⟨hprint, hderiv, by rw [hderiv, hprint]; norm_num⟩

/-- Sharp repaired spatial derivative at `gridPoint x₀ h i` using `σ j (i - 1)`. -/
theorem repaired_eq8a_spatial_deriv {x₀ h : ℝ} (hh : 0 < h) {m : ℕ} (σ : ℤ → ℤ → ℝ)
    {i : ℤ} (hi : i ∈ Finset.Icc (0 : ℤ) (m : ℤ)) (j : ℤ) :
    HasDerivAt (spaceSplineApprox x₀ h m (σ j)) ((3 / h) * (-σ j (i - 1) + σ j (i + 1)))
      (gridPoint x₀ h i) :=
  hasDerivAt_spaceSplineApprox_grid hh (σ j) hi

end CubicBSplineErrata

/-! ### 3. Collocation Step Equation (Eq. (12)) Diffusion Prefactor -/

section Eq12Errata

/-- Printed left-hand side of the collocation step equation with `- 3 * ν * dt / (2 * h ^ 2)` on
`sPrev` and `sNext` and `+ 6 * ν * dt / h ^ 2` on `sCurr`. -/
noncomputable def printedEq12LHS (dt h ν δPrev δPrevX δCurrX sPrev sCurr sNext : ℝ) : ℝ :=
  (1 + dt / 2 * δPrevX + dt / 2 * δCurrX - 3 * dt / (2 * h) * δPrev -
      3 * ν * dt / (2 * h ^ 2)) * sPrev +
    (4 + 2 * dt * δPrevX + 2 * dt * δCurrX + 6 * ν * dt / h ^ 2) * sCurr +
    (1 + dt / 2 * δPrevX + dt / 2 * δCurrX + 3 * dt / (2 * h) * δPrev -
      3 * ν * dt / (2 * h ^ 2)) * sNext

/-- Definitional expansion of `printedEq12LHS`. -/
theorem printedEq12LHS_def (dt h ν δPrev δPrevX δCurrX sPrev sCurr sNext : ℝ) :
    printedEq12LHS dt h ν δPrev δPrevX δCurrX sPrev sCurr sNext =
      (1 + dt / 2 * δPrevX + dt / 2 * δCurrX - 3 * dt / (2 * h) * δPrev -
          3 * ν * dt / (2 * h ^ 2)) * sPrev +
        (4 + 2 * dt * δPrevX + 2 * dt * δCurrX + 6 * ν * dt / h ^ 2) * sCurr +
        (1 + dt / 2 * δPrevX + dt / 2 * δCurrX + 3 * dt / (2 * h) * δPrev -
          3 * ν * dt / (2 * h ^ 2)) * sNext := rfl

/-- Pointwise evaluation of `printedEq12LHS`. -/
@[simp, grind =]
theorem printedEq12LHS_apply (dt h ν δPrev δPrevX δCurrX sPrev sCurr sNext : ℝ) :
    printedEq12LHS dt h ν δPrev δPrevX δCurrX sPrev sCurr sNext =
      (1 + dt / 2 * δPrevX + dt / 2 * δCurrX - 3 * dt / (2 * h) * δPrev -
          3 * ν * dt / (2 * h ^ 2)) * sPrev +
        (4 + 2 * dt * δPrevX + 2 * dt * δCurrX + 6 * ν * dt / h ^ 2) * sCurr +
        (1 + dt / 2 * δPrevX + dt / 2 * δCurrX + 3 * dt / (2 * h) * δPrev -
          3 * ν * dt / (2 * h ^ 2)) * sNext := rfl

/-- Repaired left-hand side of the collocation step equation with `- 3 * ν * dt / h ^ 2` on
`sPrev` and `sNext`. -/
noncomputable def repairedEq12LHS (dt h ν δPrev δPrevX δCurrX sPrev sCurr sNext : ℝ) : ℝ :=
  (1 + dt / 2 * δPrevX + dt / 2 * δCurrX - 3 * dt / (2 * h) * δPrev -
      3 * ν * dt / h ^ 2) * sPrev +
    (4 + 2 * dt * δPrevX + 2 * dt * δCurrX + 6 * ν * dt / h ^ 2) * sCurr +
    (1 + dt / 2 * δPrevX + dt / 2 * δCurrX + 3 * dt / (2 * h) * δPrev -
      3 * ν * dt / h ^ 2) * sNext

/-- Definitional expansion of `repairedEq12LHS`. -/
theorem repairedEq12LHS_def (dt h ν δPrev δPrevX δCurrX sPrev sCurr sNext : ℝ) :
    repairedEq12LHS dt h ν δPrev δPrevX δCurrX sPrev sCurr sNext =
      (1 + dt / 2 * δPrevX + dt / 2 * δCurrX - 3 * dt / (2 * h) * δPrev -
          3 * ν * dt / h ^ 2) * sPrev +
        (4 + 2 * dt * δPrevX + 2 * dt * δCurrX + 6 * ν * dt / h ^ 2) * sCurr +
        (1 + dt / 2 * δPrevX + dt / 2 * δCurrX + 3 * dt / (2 * h) * δPrev -
          3 * ν * dt / h ^ 2) * sNext := rfl

/-- Pointwise evaluation of `repairedEq12LHS`. -/
@[simp, grind =]
theorem repairedEq12LHS_apply (dt h ν δPrev δPrevX δCurrX sPrev sCurr sNext : ℝ) :
    repairedEq12LHS dt h ν δPrev δPrevX δCurrX sPrev sCurr sNext =
      (1 + dt / 2 * δPrevX + dt / 2 * δCurrX - 3 * dt / (2 * h) * δPrev -
          3 * ν * dt / h ^ 2) * sPrev +
        (4 + 2 * dt * δPrevX + 2 * dt * δCurrX + 6 * ν * dt / h ^ 2) * sCurr +
        (1 + dt / 2 * δPrevX + dt / 2 * δCurrX + 3 * dt / (2 * h) * δPrev -
          3 * ν * dt / h ^ 2) * sNext := rfl

/-- Right-hand side of the collocation step equation. -/
noncomputable def printedEq12RHS (dt ν δPrev δPrevX δPrevXX : ℝ) : ℝ :=
  δPrev - dt / 2 * δPrev * δPrevX + ν * dt / 2 * δPrevXX

/-- Definitional expansion of `printedEq12RHS`. -/
theorem printedEq12RHS_def (dt ν δPrev δPrevX δPrevXX : ℝ) :
    printedEq12RHS dt ν δPrev δPrevX δPrevXX =
      δPrev - dt / 2 * δPrev * δPrevX + ν * dt / 2 * δPrevXX := rfl

/-- Pointwise evaluation of `printedEq12RHS`. -/
@[simp, grind =]
theorem printedEq12RHS_apply (dt ν δPrev δPrevX δPrevXX : ℝ) :
    printedEq12RHS dt ν δPrev δPrevX δPrevXX =
      δPrev - dt / 2 * δPrev * δPrevX + ν * dt / 2 * δPrevXX := rfl

/-- Counterexample showing that `printedEq12LHS` violates constant steady-state solutions: for
`σ _ _ = 1` on `[0, 1]` with `m = 2, h = 1 / 2, dt = 1 / 10, ν = 1, n = 1`, the space-time
spline evaluates to `12` with zero temporal and spatial derivatives and zero `burgersResidual` at
`(x_1, t^1)`, yet `printedEq12LHS ... = 6 + 6 / 5 ≠ 6 = printedEq12RHS ...`. -/
theorem erratum_eq12_constant_steady_state_counterexample :
    let σ : ℤ → ℤ → ℝ := fun _ _ ↦ 1
    let u := spaceTimeSplineApprox 0 (1 / 10) 1 0 (1 / 2) 2 σ
    let x₁ := gridPoint 0 (1 / 2) 1
    let t₁ := gridPoint 0 (1 / 10) 1
    u x₁ t₁ = 12 ∧
      HasDerivAt (fun τ ↦ u x₁ τ) 0 t₁ ∧
      HasDerivAt (fun ξ ↦ u ξ t₁) 0 x₁ ∧
      HasDerivAt (deriv (fun ξ ↦ u ξ t₁)) 0 x₁ ∧
      burgersResidual 1 u x₁ t₁ = 0 ∧
      printedEq12LHS (1 / 10) (1 / 2) 1 6 0 0 1 1 1 = 6 + 6 / 5 ∧
      printedEq12RHS (1 / 10) 1 6 0 0 = 6 ∧
      printedEq12LHS (1 / 10) (1 / 2) 1 6 0 0 1 1 1 ≠ printedEq12RHS (1 / 10) 1 6 0 0 := by
  intro σ u x₁ t₁
  have hdt : (0 : ℝ) < 1 / 10 := by norm_num
  have hh : (0 : ℝ) < 1 / 2 := by norm_num
  have hi : (1 : ℤ) ∈ Finset.Icc (0 : ℤ) (2 : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hj : (1 : ℤ) ∈ Finset.Icc (0 : ℤ) (1 : ℤ) := Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  have hu : u x₁ t₁ = 12 := by
    have h := spaceTimeSplineApprox_grid (t₀ := 0) hdt (n := 1) (x₀ := 0) hh (m := 2) σ hi hj
    rw [show (σ (1 - 1) (1 - 1) + 4 * σ (1 - 1) 1 + σ (1 - 1) (1 + 1)) +
        (σ 1 (1 - 1) + 4 * σ 1 1 + σ 1 (1 + 1)) = 12 by norm_num [σ]] at h
    exact h
  have hut : HasDerivAt (fun τ ↦ u x₁ τ) 0 t₁ := by
    have h := hasDerivAt_spaceTimeSplineApprox_t_grid (t₀ := 0) hdt (n := 1) (x₀ := 0) hh (m := 2)
      σ hi hj
    rw [show (2 / (1 / 10 : ℝ)) *
        (-(σ (1 - 1) (1 - 1) + 4 * σ (1 - 1) 1 + σ (1 - 1) (1 + 1)) +
          (σ 1 (1 - 1) + 4 * σ 1 1 + σ 1 (1 + 1))) = 0 by norm_num [σ]] at h
    exact h
  have hux : HasDerivAt (fun ξ ↦ u ξ t₁) 0 x₁ := by
    have h := hasDerivAt_spaceTimeSplineApprox_x_grid (t₀ := 0) hdt (n := 1) (x₀ := 0) hh (m := 2)
      σ hi hj
    rw [show (3 / (1 / 2 : ℝ)) * (-σ (1 - 1) (1 - 1) + σ (1 - 1) (1 + 1)) +
        (3 / (1 / 2 : ℝ)) * (-σ 1 (1 - 1) + σ 1 (1 + 1)) = 0 by norm_num [σ]] at h
    exact h
  have huxx : HasDerivAt (deriv (fun ξ ↦ u ξ t₁)) 0 x₁ := by
    have h := hasDerivAt_deriv_spaceTimeSplineApprox_x_grid (t₀ := 0) hdt (n := 1) (x₀ := 0) hh
      (m := 2) σ hi hj
    rw [show (6 / (1 / 2 : ℝ) ^ 2) * (σ (1 - 1) (1 - 1) - 2 * σ (1 - 1) 1 + σ (1 - 1) (1 + 1)) +
        (6 / (1 / 2 : ℝ) ^ 2) * (σ 1 (1 - 1) - 2 * σ 1 1 + σ 1 (1 + 1)) = 0 by norm_num [σ]] at h
    exact h
  have hres : burgersResidual 1 u x₁ t₁ = 0 := by
    rw [burgersResidual_apply, hut.deriv, hux.deriv, huxx.deriv]
    ring
  have hlhs : printedEq12LHS (1 / 10) (1 / 2) 1 6 0 0 1 1 1 = 6 + 6 / 5 := by
    simp only [printedEq12LHS_apply]
    norm_num
  have hrhs : printedEq12RHS (1 / 10) 1 6 0 0 = 6 := by
    simp only [printedEq12RHS_apply]
    norm_num
  refine ⟨hu, hut, hux, huxx, hres, hlhs, hrhs, ?_⟩
  rw [hlhs, hrhs]
  norm_num

/-- Repaired collocation step equation preserves every constant coefficient family `σ _ _ = c` for
all `dt, ν, c` and `h ≠ 0`. -/
theorem repaired_eq12_const (dt h ν c : ℝ) (hh : h ≠ 0) :
    repairedEq12LHS dt h ν (6 * c) 0 0 c c c = 6 * c ∧
      printedEq12RHS dt ν (6 * c) 0 0 = 6 * c := by
  constructor
  · simp only [repairedEq12LHS_apply]
    field_simp
    ring
  · simp only [printedEq12RHS_apply]
    ring

/-- Sharp repaired algebraic equivalence for the collocation step equation: at every interior or
boundary collocation node `(gridPoint x₀ h i, gridPoint t₀ dt j)`, vanishing of `burgersResidual`
for `spaceTimeSplineApprox` is equivalent to `repairedEq12LHS = printedEq12RHS`. -/
theorem repaired_eq12_iff_burgersResidual {t₀ dt x₀ h ν : ℝ} (hdt : 0 < dt) (hh : 0 < h)
    {n m : ℕ} (σ : ℤ → ℤ → ℝ) {i j : ℤ}
    (hi : i ∈ Finset.Icc (0 : ℤ) (m : ℤ)) (hj : j ∈ Finset.Icc (0 : ℤ) (n : ℤ)) :
    burgersResidual ν (spaceTimeSplineApprox t₀ dt n x₀ h m σ)
        (gridPoint x₀ h i) (gridPoint t₀ dt j) = 0 ↔
      repairedEq12LHS dt h ν
          (σ (j - 1) (i - 1) + 4 * σ (j - 1) i + σ (j - 1) (i + 1))
          ((3 / h) * (-σ (j - 1) (i - 1) + σ (j - 1) (i + 1)))
          ((3 / h) * (-σ j (i - 1) + σ j (i + 1)))
          (σ j (i - 1)) (σ j i) (σ j (i + 1)) =
        printedEq12RHS dt ν
          (σ (j - 1) (i - 1) + 4 * σ (j - 1) i + σ (j - 1) (i + 1))
          ((3 / h) * (-σ (j - 1) (i - 1) + σ (j - 1) (i + 1)))
          ((6 / h ^ 2) * (σ (j - 1) (i - 1) - 2 * σ (j - 1) i + σ (j - 1) (i + 1))) := by
  have hu := spaceTimeSplineApprox_grid (t₀ := t₀) hdt (n := n) (x₀ := x₀) hh (m := m) σ hi hj
  have hut :=
    (hasDerivAt_spaceTimeSplineApprox_t_grid (t₀ := t₀) hdt (n := n) (x₀ := x₀) hh (m := m)
      σ hi hj).deriv
  have hux :=
    (hasDerivAt_spaceTimeSplineApprox_x_grid (t₀ := t₀) hdt (n := n) (x₀ := x₀) hh (m := m)
      σ hi hj).deriv
  have huxx :=
    (hasDerivAt_deriv_spaceTimeSplineApprox_x_grid (t₀ := t₀) hdt (n := n) (x₀ := x₀) hh (m := m)
      σ hi hj).deriv
  have hdiff :
      repairedEq12LHS dt h ν
          (σ (j - 1) (i - 1) + 4 * σ (j - 1) i + σ (j - 1) (i + 1))
          ((3 / h) * (-σ (j - 1) (i - 1) + σ (j - 1) (i + 1)))
          ((3 / h) * (-σ j (i - 1) + σ j (i + 1)))
          (σ j (i - 1)) (σ j i) (σ j (i + 1)) -
        printedEq12RHS dt ν
          (σ (j - 1) (i - 1) + 4 * σ (j - 1) i + σ (j - 1) (i + 1))
          ((3 / h) * (-σ (j - 1) (i - 1) + σ (j - 1) (i + 1)))
          ((6 / h ^ 2) * (σ (j - 1) (i - 1) - 2 * σ (j - 1) i + σ (j - 1) (i + 1))) =
      (dt / 2) * burgersResidual ν (spaceTimeSplineApprox t₀ dt n x₀ h m σ)
        (gridPoint x₀ h i) (gridPoint t₀ dt j) := by
    rw [burgersResidual_apply, hu, hut, hux, huxx]
    simp only [repairedEq12LHS_apply, printedEq12RHS_apply]
    have hdt0 : dt ≠ 0 := hdt.ne'
    have hh0 : h ≠ 0 := hh.ne'
    field_simp
    ring
  have hdt2 : dt / 2 ≠ 0 := by positivity
  rw [iff_comm, ← sub_eq_zero, hdiff, mul_eq_zero, or_iff_right hdt2]

end Eq12Errata

/-! ### 4. Boundary Condition Equations (Eq. (13)) -/

section Eq13Errata

/-- Printed left boundary condition `σ j 0 + 4 * σ j 1 + σ j 2 = U₀`, corresponding to the
interior node `x_1` rather than the left endpoint `x_0`, and omitting the previous-step term
`δ^{j-1}`. -/
def printedEq13Left (σ : ℤ → ℤ → ℝ) (j : ℤ) (U₀ : ℝ) : Prop :=
  σ j 0 + 4 * σ j 1 + σ j 2 = U₀

/-- Definitional equality for `printedEq13Left`. -/
theorem printedEq13Left_def (σ : ℤ → ℤ → ℝ) (j : ℤ) (U₀ : ℝ) :
    printedEq13Left σ j U₀ = (σ j 0 + 4 * σ j 1 + σ j 2 = U₀) := rfl

/-- Logical characterization of `printedEq13Left`. -/
@[simp, grind =]
theorem printedEq13Left_iff (σ : ℤ → ℤ → ℝ) (j : ℤ) (U₀ : ℝ) :
    printedEq13Left σ j U₀ ↔ σ j 0 + 4 * σ j 1 + σ j 2 = U₀ := Iff.rfl

/-- Printed right boundary condition `σ j (m - 1) + 4 * σ j m + σ j (m + 1) = Uₘ`, matching the
nodal stencil at `x_m` for time level `j` while omitting the previous-step term `δ^{j-1}`. -/
def printedEq13Right (σ : ℤ → ℤ → ℝ) (m : ℕ) (j : ℤ) (Uₘ : ℝ) : Prop :=
  σ j ((m : ℤ) - 1) + 4 * σ j (m : ℤ) + σ j ((m : ℤ) + 1) = Uₘ

/-- Definitional equality for `printedEq13Right`. -/
theorem printedEq13Right_def (σ : ℤ → ℤ → ℝ) (m : ℕ) (j : ℤ) (Uₘ : ℝ) :
    printedEq13Right σ m j Uₘ =
      (σ j ((m : ℤ) - 1) + 4 * σ j (m : ℤ) + σ j ((m : ℤ) + 1) = Uₘ) := rfl

/-- Logical characterization of `printedEq13Right`. -/
@[simp, grind =]
theorem printedEq13Right_iff (σ : ℤ → ℤ → ℝ) (m : ℕ) (j : ℤ) (Uₘ : ℝ) :
    printedEq13Right σ m j Uₘ ↔
      σ j ((m : ℤ) - 1) + 4 * σ j (m : ℤ) + σ j ((m : ℤ) + 1) = Uₘ := Iff.rfl

/-- Counterexample showing the index shift in `printedEq13Left`: with `m = 2, h = 1 / 2,
dt = 1 / 10, t₀ = 0, x₀ = 0, n = 1`, `σ 0 _ = 0`, and `σ 1 (-1) = 1` (remaining `σ 1 k = 0`),
both `printedEq13Left σ 1 0` and `printedEq13Right σ 2 1 0` hold, yet the space-time approximation
evaluates to `1 ≠ 0` at `(x_0, t^1)`. -/
theorem erratum_eq13_left_boundary_counterexample :
    let σ : ℤ → ℤ → ℝ := fun j k ↦ if j = 1 ∧ k = -1 then 1 else 0
    printedEq13Left σ 1 0 ∧
      printedEq13Right σ 2 1 0 ∧
      spaceTimeSplineApprox 0 (1 / 10) 1 0 (1 / 2) 2 σ
        (gridPoint 0 (1 / 2) 0) (gridPoint 0 (1 / 10) 1) = 1 ∧
      spaceTimeSplineApprox 0 (1 / 10) 1 0 (1 / 2) 2 σ
        (gridPoint 0 (1 / 2) 0) (gridPoint 0 (1 / 10) 1) ≠ 0 := by
  intro σ
  have hleft : printedEq13Left σ 1 0 := by simp [printedEq13Left_iff, σ]
  have hright : printedEq13Right σ 2 1 0 := by simp [printedEq13Right_iff, σ]
  have hu :
      spaceTimeSplineApprox 0 (1 / 10) 1 0 (1 / 2) 2 σ
        (gridPoint 0 (1 / 2) 0) (gridPoint 0 (1 / 10) 1) = 1 := by
    rw [spaceTimeSplineApprox_grid (t₀ := 0) (by norm_num) (n := 1) (x₀ := 0) (by norm_num)
      (m := 2) σ (i := 0) (j := 1)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)]
    norm_num [σ]
  exact ⟨hleft, hright, hu, by rw [hu]; norm_num⟩

/-- Counterexample showing that even after correcting the left index shift to `δ_0^j = U₀`
(`σ j (-1) + 4 * σ j 0 + σ j 1 = U₀`), omitting `δ_0^{j-1}` violates nonzero Dirichlet boundary
conditions: taking `σ 0 _ = 1` and `σ 1 _ = 1 / 6` makes `δ_0^1 = 1` and `δ_2^1 = 1`, yet the
space-time approximation evaluates to `6 + 1 = 7 ≠ 1` at `(x_0, t^1)`. -/
theorem erratum_eq13_missing_prev_step_counterexample :
    let σ : ℤ → ℤ → ℝ := fun j _ ↦ if j = 0 then 1 else 1 / 6
    σ 1 (-1) + 4 * σ 1 0 + σ 1 1 = 1 ∧
      printedEq13Right σ 2 1 1 ∧
      spaceTimeSplineApprox 0 (1 / 10) 1 0 (1 / 2) 2 σ
        (gridPoint 0 (1 / 2) 0) (gridPoint 0 (1 / 10) 1) = 7 ∧
      spaceTimeSplineApprox 0 (1 / 10) 1 0 (1 / 2) 2 σ
        (gridPoint 0 (1 / 2) 0) (gridPoint 0 (1 / 10) 1) ≠ 1 := by
  intro σ
  have hδ0 : σ 1 (-1) + 4 * σ 1 0 + σ 1 1 = 1 := by norm_num [σ]
  have hright : printedEq13Right σ 2 1 1 := by simp [printedEq13Right_iff, σ]; norm_num
  have hu :
      spaceTimeSplineApprox 0 (1 / 10) 1 0 (1 / 2) 2 σ
        (gridPoint 0 (1 / 2) 0) (gridPoint 0 (1 / 10) 1) = 7 := by
    rw [spaceTimeSplineApprox_grid (t₀ := 0) (by norm_num) (n := 1) (x₀ := 0) (by norm_num)
      (m := 2) σ (i := 0) (j := 1)
      (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)]
    norm_num [σ]
  exact ⟨hδ0, hright, hu, by rw [hu]; norm_num⟩

/-- Sharp repaired left boundary equivalence at `x_0 = gridPoint x₀ h 0` and `t^j`:
`U(x_0, t^j) = U₀` holds iff the current spatial spline nodal value `δ_0^j` equals
`U₀ - δ_0^{j-1}`. -/
theorem repaired_eq13_left_iff {t₀ dt x₀ h : ℝ} (hdt : 0 < dt) (hh : 0 < h) {n m : ℕ}
    (σ : ℤ → ℤ → ℝ) {j : ℤ} (hj : j ∈ Finset.Icc (0 : ℤ) (n : ℤ)) (U₀ : ℝ) :
    (spaceTimeSplineApprox t₀ dt n x₀ h m σ (gridPoint x₀ h 0) (gridPoint t₀ dt j) = U₀ ↔
        spaceSplineApprox x₀ h m (σ j) (gridPoint x₀ h 0) =
          U₀ - spaceSplineApprox x₀ h m (σ (j - 1)) (gridPoint x₀ h 0)) ∧
      (spaceTimeSplineApprox t₀ dt n x₀ h m σ (gridPoint x₀ h 0) (gridPoint t₀ dt j) = U₀ ↔
        σ j (-1) + 4 * σ j 0 + σ j 1 =
          U₀ - (σ (j - 1) (-1) + 4 * σ (j - 1) 0 + σ (j - 1) 1)) := by
  have hi0 : (0 : ℤ) ∈ Finset.Icc (0 : ℤ) (m : ℤ) :=
    Finset.mem_Icc.mpr ⟨le_rfl, Int.natCast_nonneg m⟩
  constructor
  · rw [spaceTimeSplineApprox_time_grid hdt x₀ h m σ (gridPoint x₀ h 0) hj]
    constructor <;> intro hU <;> linarith
  · rw [spaceTimeSplineApprox_grid hdt hh σ hi0 hj]
    simp only [zero_sub, zero_add]
    constructor <;> intro hU <;> linarith

/-- Sharp repaired right boundary equivalence at `x_m = gridPoint x₀ h m` and `t^j`:
`U(x_m, t^j) = Uₘ` holds iff the current spatial spline nodal value `δ_m^j` equals
`Uₘ - δ_m^{j-1}`. -/
theorem repaired_eq13_right_iff {t₀ dt x₀ h : ℝ} (hdt : 0 < dt) (hh : 0 < h) {n m : ℕ}
    (σ : ℤ → ℤ → ℝ) {j : ℤ} (hj : j ∈ Finset.Icc (0 : ℤ) (n : ℤ)) (Uₘ : ℝ) :
    (spaceTimeSplineApprox t₀ dt n x₀ h m σ (gridPoint x₀ h (m : ℤ)) (gridPoint t₀ dt j) = Uₘ ↔
        spaceSplineApprox x₀ h m (σ j) (gridPoint x₀ h (m : ℤ)) =
          Uₘ - spaceSplineApprox x₀ h m (σ (j - 1)) (gridPoint x₀ h (m : ℤ))) ∧
      (spaceTimeSplineApprox t₀ dt n x₀ h m σ (gridPoint x₀ h (m : ℤ)) (gridPoint t₀ dt j) = Uₘ ↔
        σ j ((m : ℤ) - 1) + 4 * σ j (m : ℤ) + σ j ((m : ℤ) + 1) =
          Uₘ - (σ (j - 1) ((m : ℤ) - 1) + 4 * σ (j - 1) (m : ℤ) + σ (j - 1) ((m : ℤ) + 1))) := by
  have him : (m : ℤ) ∈ Finset.Icc (0 : ℤ) (m : ℤ) :=
    Finset.mem_Icc.mpr ⟨Int.natCast_nonneg m, le_rfl⟩
  constructor
  · rw [spaceTimeSplineApprox_time_grid hdt x₀ h m σ (gridPoint x₀ h (m : ℤ)) hj]
    constructor <;> intro hU <;> linarith
  · rw [spaceTimeSplineApprox_grid hdt hh σ him hj]
    constructor <;> intro hU <;> linarith

end Eq13Errata

/-! ### 5. Test Problems (a) and (b) Boundary Conditions vs Exact Solutions -/

section TestProblemBoundaryErrata

/-- For Test Problem (a), for every positive viscosity `ν > 0` and time `t ≥ 1`, `shockSolution ν`
is a classical solution of the viscous Burgers' equation on `[0, 1] × [1, ∞)` whose right-boundary
value satisfies `0 < shockSolution ν 1 t` (hence `shockSolution ν 1 t ≠ 0`), whereas the numerical
experiment sets `u(1, t) = 0`. -/
theorem erratum_test_a_right_boundary {ν t : ℝ} (hν : 0 < ν) (ht : 1 ≤ t) :
    IsClassicalBurgersSolutionOn ν (shockSolution ν) (Set.Icc 0 1) (Set.Ici 1) ∧
      0 < shockSolution ν 1 t ∧ shockSolution ν 1 t ≠ 0 := by
  have hpos : 0 < shockSolution ν 1 t := shockSolution_one_pos ν (lt_of_lt_of_le zero_lt_one ht)
  exact ⟨isClassicalBurgersSolutionOn_shockSolution_Icc_Ici hν, hpos, hpos.ne'⟩

/-- For Test Problem (b) with benchmark parameters `α = 2 / 5` (`0.4`), `μ = 3 / 5` (`0.6`), and
`γ = 1 / 8` (`0.125`), the exact travelling front solution satisfies `u(0, t) < 1` and
`1 / 5 < u(1, t)` for all `ν, t : ℝ`, whereas the numerical experiment sets `u(0, t) = 1` and
`u(1, t) = 0.2`. -/
theorem erratum_test_b_boundary_values (ν t : ℝ) :
    frontSolution ν (2 / 5) (3 / 5) (1 / 8) 0 t < 1 ∧
      frontSolution ν (2 / 5) (3 / 5) (1 / 8) 0 t ≠ 1 ∧
      (1 / 5 : ℝ) < frontSolution ν (2 / 5) (3 / 5) (1 / 8) 1 t ∧
      frontSolution ν (2 / 5) (3 / 5) (1 / 8) 1 t ≠ 1 / 5 := by
  have h0 := frontSolution_benchmark_mem_Ioo ν (1 / 8) 0 t
  have h1 := frontSolution_benchmark_mem_Ioo ν (1 / 8) 1 t
  exact ⟨h0.2, h0.2.ne, h1.1, h1.1.ne'⟩

/-- Repaired asymptotic interpretation for Test Problem (b): for `ν > 0`, `frontSolution` solves the
viscous Burgers' equation classically on `ℝ × ℝ` and attains `1` and `1 / 5` (`0.2`) as its
far-field spatial limits `x → -∞` and `x → +∞`. -/
theorem erratum_test_b_asymptotic_limits {ν : ℝ} (hν : 0 < ν) (t : ℝ) :
    IsClassicalBurgersSolutionOn ν (frontSolution ν (2 / 5) (3 / 5) (1 / 8)) Set.univ Set.univ ∧
      Tendsto (fun x ↦ frontSolution ν (2 / 5) (3 / 5) (1 / 8) x t) atBot (𝓝 1) ∧
      Tendsto (fun x ↦ frontSolution ν (2 / 5) (3 / 5) (1 / 8) x t) atTop (𝓝 (1 / 5)) :=
  ⟨isClassicalBurgersSolutionOn_frontSolution hν.ne' (2 / 5) (3 / 5) (1 / 8),
    tendsto_frontSolution_benchmark_atBot hν (1 / 8) t,
    tendsto_frontSolution_benchmark_atTop hν (1 / 8) t⟩

end TestProblemBoundaryErrata

/-! ### 6. Printed Discrete $L_2$ Error Norm Formula -/

section DiscreteL2NormErrata

/-- Printed discrete `L₂` error expression `√(∑ i, |u i - uN i|)` omitting both the square on the
pointwise differences and the spatial step weight `h`. -/
noncomputable def printedDiscreteL2Norm {m : ℕ} (u uN : Fin (m + 1) → ℝ) : ℝ :=
  Real.sqrt (∑ i : Fin (m + 1), |u i - uN i|)

/-- Definitional expansion of `printedDiscreteL2Norm`. -/
theorem printedDiscreteL2Norm_def {m : ℕ} (u uN : Fin (m + 1) → ℝ) :
    printedDiscreteL2Norm u uN = Real.sqrt (∑ i : Fin (m + 1), |u i - uN i|) := rfl

/-- Pointwise evaluation of `printedDiscreteL2Norm`. -/
@[simp, grind =]
theorem printedDiscreteL2Norm_apply {m : ℕ} (u uN : Fin (m + 1) → ℝ) :
    printedDiscreteL2Norm u uN = Real.sqrt (∑ i : Fin (m + 1), |u i - uN i|) := rfl

/-- Counterexample showing `printedDiscreteL2Norm` fails positive homogeneity of a norm and
disagrees with both `unweightedDiscreteL2Norm` and `discreteL2Norm 1`. -/
theorem erratum_discrete_l2_norm_counterexample :
    printedDiscreteL2Norm ![4] ![0] = 2 ∧
      printedDiscreteL2Norm (fun i ↦ 4 * ![1] i) ![0] ≠ 4 * printedDiscreteL2Norm ![1] ![0] ∧
      printedDiscreteL2Norm ![4] ![0] ≠ unweightedDiscreteL2Norm ![4] ![0] ∧
      printedDiscreteL2Norm ![4] ![0] ≠ discreteL2Norm 1 ![4] ![0] := by
  have h1 : printedDiscreteL2Norm ![1] ![0] = 1 := by
    simp [printedDiscreteL2Norm_apply]
  have h4 : printedDiscreteL2Norm ![4] ![0] = 2 := by
    simp only [printedDiscreteL2Norm_apply]
    norm_num
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have h4' : printedDiscreteL2Norm (fun i ↦ 4 * ![1] i) ![0] = 2 := by
    simp only [printedDiscreteL2Norm_apply]
    norm_num
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have hunw : unweightedDiscreteL2Norm ![4] ![0] = 4 := by
    simp only [unweightedDiscreteL2Norm_apply]
    norm_num
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  have hwt : discreteL2Norm 1 ![4] ![0] = 4 := by
    simp only [discreteL2Norm_apply]
    norm_num
    rw [Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  refine ⟨h4, ?_, ?_, ?_⟩
  · rw [h4', h1]; norm_num
  · rw [h4, hunw]; norm_num
  · rw [h4, hwt]; norm_num

/-- Repaired scaling homogeneity for `discreteL2Norm`: scaling both vectors by `c` scales
`discreteL2Norm h` by `|c|`. -/
theorem repaired_discreteL2Norm_smul {m : ℕ} (h c : ℝ) (u uN : Fin (m + 1) → ℝ) :
    discreteL2Norm h (fun i ↦ c * u i) (fun i ↦ c * uN i) = |c| * discreteL2Norm h u uN := by
  rw [discreteL2Norm_def, discreteL2Norm_def]
  have hsum :
      h * ∑ i : Fin (m + 1), (c * u i - c * uN i) ^ 2 =
        c ^ 2 * (h * ∑ i : Fin (m + 1), (u i - uN i) ^ 2) := by
    have hfactor :
        ∑ i : Fin (m + 1), (c * u i - c * uN i) ^ 2 =
          c ^ 2 * ∑ i : Fin (m + 1), (u i - uN i) ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hfactor]
    ring
  rw [hsum, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

end DiscreteL2NormErrata

end Papers.arxiv_2510_09408
