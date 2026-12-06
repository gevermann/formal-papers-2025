module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonio Baeza, Pep Mulet, David Zorío,
   "High Order Extrapolation Techniques for WENO Finite-Difference Schemes Applied to NACA
   Airfoil Profiles", arXiv:2501.17590 (v1), https://arxiv.org/abs/2501.17590v1, DOI:
   https://doi.org/10.1007/978-3-319-63082-3_6. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_17590.ExtrapolationOperators
public import Papers.arxiv_2501_17590.MeshingAndScheme

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Compact

/-!
# Discontinuity Weight Asymptotics, Counterexample for `R < 2 r₀`, and NACA0012 Mach-2 Euler Flow

Formalization under standard Lean axioms of the discontinuous global-weight asymptotics, the
first-order non-oscillatory closest-node fallback, the sharp stencil-length threshold `2 * r₀ ≤ R`
and denominator condition `I_k ≠ 0` (with explicit Lean counterexamples), and the two-dimensional
supersonic Mach-2 compressible Euler (`γ = 7 / 5`) application around NACA0012 on `(8, 4, 2)`.

## Main declarations

- **Counterexamples (`R < 2 * r₀` and `I_k = 0`)**: `erratumJumpCounterexample`,
  `erratumJumpStencilValues`, `tendsto_stencilGlobalWeight_erratumJump`,
  `not_exists_stencilGlobalWeight_erratumJump_sq_bound`,
  `not_exists_stencilGlobalWeight_step_sq_bound`.
- **Repaired `O(h^2)` discontinuous weight bound and `O(h)` shock fallback**:
  `piecewiseJumpProfile`, `stencilGlobalWeight_le_of_lipschitz_and_jump`,
  `exists_stencilGlobalWeight_discontinuous_bound`,
  `exists_weightedExtrapolation_firstOrder_fallback`,
  `exists_stencilGlobalWeight_discontinuous_bound_of_iteratedDeriv_ne_zero`,
  `exists_weightedExtrapolation_firstOrder_fallback_of_iteratedDeriv_ne_zero`,
  `exists_nacaStencil_discontinuous_weight_bound`,
  `exists_nacaStencil_firstOrder_fallback`.
- **NACA0012 airfoil geometry and Mach-2 Euler synthesis**: `naca0012HalfThickness`,
  `naca0012Body`, `naca0012Exterior`, `nacaQuarterChord`, `isGhostCell_nacaQuarterChord`,
  `exists_closestBoundaryPoint_nacaQuarterChord`, `nacaAdiabaticGamma`, `machTwoEulerCons`,
  `isConservationLawSolution_naca0012Exterior_machTwoEulerCons`, `nacaReflectingGhostVel`,
  `nacaReflectingGhostVel_const_tangent`, `nacaReflectingGhostVel_machTwo_horizontal_wall`,
  `nacaBoundaryExtrapolation_weighted_affine`.

## Source correspondence

Corresponds to Section 3 (lines 299–311) and Section 4
(lines 312–353) of `BMZ18.tex` (`arXiv:2501.17590v1`):
- Lines 299–300: discontinuous weight asymptotics `ω = O(h^2)` (`2 * r₀ ≤ R` and `I_k ≠ 0`).
- Lines 305–311: first-order non-oscillatory fallback `u_* = u_{j_0} + O(h)`.
- Lines 312–353: Mach-2 2D Euler (`γ = 7 / 5`) around NACA0012 (`(R, r, r₀) = (8, 4, 2)`).

## Formalization Notes

- **Missing stencil-length condition `2 * r₀ ≤ R` (`BMZ18.tex`, Section 3, lines 299–300)**:
  Combining Figure 1's `R = 3` with Section 4's `r₀ = 2` (`R < 2 * r₀`) on
  `erratumJumpCounterexample` gives `ω(h) → 817 / 961 > 0`
  (`not_exists_stencilGlobalWeight_erratumJump_sq_bound`). Imposing `2 * r₀ ≤ R` and the printed
  formula's denominator non-vanishing `I_k ≠ 0` (necessary via
  `not_exists_stencilGlobalWeight_step_sq_bound`, and automatic for non-flat branches of any finite
  order via `exists_stencilGlobalWeight_discontinuous_bound_of_iteratedDeriv_ne_zero`) restores
  `ω = O(h^2)` and `O(h)` fallback.
-/

public section

open scoped Polynomial

noncomputable section

namespace Papers.arxiv_2501_17590

/-! ### 1. Counterexample to Discontinuous `ω = O(h^2)` When `R < 2 * r₀` -/

/-- Piecewise-linear profile `x` on `(-∞, 0)` and `x + 1` on `[0, ∞)` with a unit jump at `0` and
unit slope on both smooth sides. -/
def erratumJumpCounterexample (x : ℝ) : ℝ :=
  if x < 0 then x else x + 1

/-- Definitional formula for `erratumJumpCounterexample`. -/
theorem erratumJumpCounterexample_def (x : ℝ) :
    erratumJumpCounterexample x = if x < 0 then x else x + 1 := by
  unfold erratumJumpCounterexample; rfl

@[simp, grind =]
theorem erratumJumpCounterexample_of_lt {x : ℝ} (hx : x < 0) :
    erratumJumpCounterexample x = x := by
  rw [erratumJumpCounterexample_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

@[simp, grind =]
theorem erratumJumpCounterexample_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    erratumJumpCounterexample x = x + 1 := by
  rw [erratumJumpCounterexample_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]

@[grind =]
theorem erratumJumpCounterexample_zero : erratumJumpCounterexample 0 = 1 := by simp

/-- `erratumJumpCounterexample` is `C^∞` on `(-∞, 0)`. -/
theorem contDiffOn_erratumJumpCounterexample_Iio :
    ContDiffOn ℝ ⊤ erratumJumpCounterexample (Set.Iio 0) :=
  contDiff_id.contDiffOn.congr fun _ hx ↦ erratumJumpCounterexample_of_lt hx

/-- `erratumJumpCounterexample` is `C^∞` on `[0, ∞)`. -/
theorem contDiffOn_erratumJumpCounterexample_Ici :
    ContDiffOn ℝ ⊤ erratumJumpCounterexample (Set.Ici 0) :=
  (contDiff_id.add contDiff_const).contDiffOn.congr fun _ hx ↦
    erratumJumpCounterexample_of_nonneg hx

/-- For `x < 0`, `erratumJumpCounterexample` has derivative `1` at `x`. -/
theorem hasDerivAt_erratumJumpCounterexample_of_lt {x : ℝ} (hx : x < 0) :
    HasDerivAt erratumJumpCounterexample 1 x :=
  (hasDerivAt_id x).congr_of_eventuallyEq <|
    Filter.eventuallyEq_of_mem (isOpen_Iio.mem_nhds hx) fun _ hy ↦
      erratumJumpCounterexample_of_lt hy

/-- For `x < 0`, `deriv erratumJumpCounterexample x = 1`. -/
theorem deriv_erratumJumpCounterexample_of_lt {x : ℝ} (hx : x < 0) :
    deriv erratumJumpCounterexample x = 1 :=
  (hasDerivAt_erratumJumpCounterexample_of_lt hx).deriv

/-- For `0 < x`, `erratumJumpCounterexample` has derivative `1` at `x`. -/
theorem hasDerivAt_erratumJumpCounterexample_of_gt {x : ℝ} (hx : 0 < x) :
    HasDerivAt erratumJumpCounterexample 1 x :=
  ((hasDerivAt_id x).add_const 1).congr_of_eventuallyEq <|
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hx) fun _ hy ↦
      erratumJumpCounterexample_of_nonneg (le_of_lt hy)

/-- For `0 < x`, `deriv erratumJumpCounterexample x = 1`. -/
theorem deriv_erratumJumpCounterexample_of_gt {x : ℝ} (hx : 0 < x) :
    deriv erratumJumpCounterexample x = 1 :=
  (hasDerivAt_erratumJumpCounterexample_of_gt hx).deriv

/-- On `[0, ∞)`, `erratumJumpCounterexample` has within-set derivative `1` everywhere. -/
theorem derivWithin_erratumJumpCounterexample_Ici {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    derivWithin erratumJumpCounterexample (Set.Ici 0) x = 1 := by
  have hd : HasDerivWithinAt erratumJumpCounterexample 1 (Set.Ici 0) x :=
    (((hasDerivAt_id x).add_const 1).hasDerivWithinAt).congr
      (fun _ hy ↦ erratumJumpCounterexample_of_nonneg hy)
      (erratumJumpCounterexample_of_nonneg hx)
  exact hd.derivWithin (uniqueDiffOn_Ici 0 x hx)

/-- Left-hand limit `0` and right-hand limit `1` of `erratumJumpCounterexample` at `0`. -/
theorem tendsto_erratumJumpCounterexample_zero_sides :
    Filter.Tendsto erratumJumpCounterexample (nhdsWithin 0 (Set.Iio 0)) (nhds 0) ∧
      Filter.Tendsto erratumJumpCounterexample (nhdsWithin 0 (Set.Ici 0)) (nhds 1) := by
  refine ⟨?_, ?_⟩
  · exact (continuous_id.continuousWithinAt).tendsto.congr' <|
      Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hx ↦
        (erratumJumpCounterexample_of_lt hx).symm
  · have hr : Filter.Tendsto (fun x : ℝ ↦ x + 1) (nhdsWithin 0 (Set.Ici 0)) (nhds (0 + 1)) :=
      (continuous_id.add continuous_const).continuousWithinAt.tendsto
    rw [zero_add] at hr
    exact hr.congr' <| Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hx ↦
      (erratumJumpCounterexample_of_nonneg hx).symm

/-- `erratumJumpCounterexample` has a jump discontinuity at `0`. -/
theorem not_continuousAt_erratumJumpCounterexample_zero :
    ¬ ContinuousAt erratumJumpCounterexample 0 := by
  intro hcont
  have hne : (nhdsWithin (0 : ℝ) (Set.Iio 0)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Iio]; exact Set.mem_Iic.mpr le_rfl)
  have h1 : Filter.Tendsto erratumJumpCounterexample (nhdsWithin 0 (Set.Iio 0)) (nhds 1) := by
    simpa only [erratumJumpCounterexample_zero] using
      hcont.tendsto.mono_left nhdsWithin_le_nhds
  linarith [tendsto_nhds_unique tendsto_erratumJumpCounterexample_zero_sides.1 h1]

/-- Sampled 4-point stencil values of `erratumJumpCounterexample` on `x₀(h) = -(3 / 2) * h`. -/
def erratumJumpStencilValues (h : ℝ) (j : Fin 4) : ℝ :=
  erratumJumpCounterexample (uniformStencilNode 3 (-(3 / 2) * h) h j)

/-- Definitional formula for `erratumJumpStencilValues`. -/
theorem erratumJumpStencilValues_def (h : ℝ) (j : Fin 4) :
    erratumJumpStencilValues h j =
      erratumJumpCounterexample (uniformStencilNode 3 (-(3 / 2) * h) h j) := by
  unfold erratumJumpStencilValues; rfl

/-- For `0 < h`, the jump point `0` lies strictly inside `(x_1, x_2) = (-h / 2, h / 2)`, which is
contained in `[x_0, x_3]`. -/
theorem erratumJump_zero_mem_middle_cell {h : ℝ} (hh : 0 < h) :
    (0 : ℝ) ∈ Set.Ioo (uniformStencilNode 3 (-(3 / 2) * h) h 1)
        (uniformStencilNode 3 (-(3 / 2) * h) h 2) ∧
      Set.Ioo (uniformStencilNode 3 (-(3 / 2) * h) h 1)
        (uniformStencilNode 3 (-(3 / 2) * h) h 2) ⊆
      Set.Icc (uniformStencilNode 3 (-(3 / 2) * h) h 0)
        (uniformStencilNode 3 (-(3 / 2) * h) h 3) := by
  have hx0 : uniformStencilNode 3 (-(3 / 2) * h) h 0 = -(3 / 2) * h := by
    rw [uniformStencilNode_zero]
  have hx1 : uniformStencilNode 3 (-(3 / 2) * h) h 1 = -(1 / 2) * h := by
    rw [uniformStencilNode_def]; norm_num; ring
  have hx2 : uniformStencilNode 3 (-(3 / 2) * h) h 2 = (1 / 2) * h := by
    rw [uniformStencilNode_def]; norm_num; ring
  have hx3 : uniformStencilNode 3 (-(3 / 2) * h) h 3 = (3 / 2) * h := by
    rw [uniformStencilNode_def]; norm_num; ring
  rw [hx0, hx1, hx2, hx3]
  exact ⟨⟨by linarith, by linarith⟩, fun z hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩⟩

private theorem erratumJumpStencilValues_shifted {h : ℝ} (hh : 0 < h) :
    (fun i : Fin 4 ↦ erratumJumpStencilValues h i + (3 / 2) * h) =
      ![0, h, 2 * h + 1, 3 * h + 1] := by
  ext i; fin_cases i
  · change erratumJumpStencilValues h 0 + (3 / 2) * h = 0
    rw [erratumJumpStencilValues_def, uniformStencilNode_zero,
      erratumJumpCounterexample_of_lt (by linarith)]; ring
  · change erratumJumpStencilValues h 1 + (3 / 2) * h = h
    have hx1 : uniformStencilNode 3 (-(3 / 2) * h) h 1 = -(1 / 2) * h := by
      rw [uniformStencilNode_def]; norm_num; ring
    rw [erratumJumpStencilValues_def, hx1, erratumJumpCounterexample_of_lt (by linarith)]; ring
  · change erratumJumpStencilValues h 2 + (3 / 2) * h = 2 * h + 1
    have hx2 : uniformStencilNode 3 (-(3 / 2) * h) h 2 = (1 / 2) * h := by
      rw [uniformStencilNode_def]; norm_num; ring
    rw [erratumJumpStencilValues_def, hx2, erratumJumpCounterexample_of_nonneg (by linarith)]; ring
  · change erratumJumpStencilValues h 3 + (3 / 2) * h = 3 * h + 1
    have hx3 : uniformStencilNode 3 (-(3 / 2) * h) h 3 = (3 / 2) * h := by
      rw [uniformStencilNode_def]; norm_num; ring
    rw [erratumJumpStencilValues_def, hx3, erratumJumpCounterexample_of_nonneg (by linarith)]; ring

private lemma integral_affine_sq_zero_two (a b : ℝ) :
    ∫ x in (0 : ℝ)..2, (a * x + b) ^ 2 = (8 / 3) * a ^ 2 + 4 * a * b + 2 * b ^ 2 := by
  let F : ℝ → ℝ := fun x ↦ (1 / 3) * a ^ 2 * x ^ 3 + a * b * x ^ 2 + b ^ 2 * x
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 2, HasDerivAt F ((a * x + b) ^ 2) x := fun x _ ↦ by
    have hd := (((hasDerivAt_pow 3 x).const_mul ((1 / 3) * a ^ 2)).add
      ((hasDerivAt_pow 2 x).const_mul (a * b))).add ((hasDerivAt_id x).const_mul (b ^ 2))
    exact hd.congr_deriv (by push_cast; ring)
  have hint : IntervalIntegrable (fun x : ℝ ↦ (a * x + b) ^ 2) MeasureTheory.volume 0 2 :=
    (((continuous_id.const_mul a).add continuous_const).pow 2).intervalIntegrable 0 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]; ring

/-- Exact polynomial formula `I_0(h) = h^2 + h + 19 / 12` on `(R, r, r₀) = (3, 2, 2)` for `0 < h`.
-/
theorem smoothnessIndicator_erratumJump_zero {h : ℝ} (hh : 0 < h) :
    smoothnessIndicator 3 2 2 (by decide) (-(3 / 2) * h) h (erratumJumpStencilValues h) 0 =
      h ^ 2 + h + 19 / 12 := by
  let v : Fin 4 → ℝ := ![0, h, 2 * h + 1, 3 * h + 1]
  let q₀ : ℝ[X] := Polynomial.C (1 / 2) * Polynomial.X ^ 2 + Polynomial.C (h - 1 / 2) * Polynomial.X
  have hq₀_deg : q₀ ∈ Polynomial.degreeLE ℝ 2 := by
    rw [Polynomial.mem_degreeLE]
    refine (Polynomial.degree_add_le _ _).trans (max_le ?_ ?_)
    · exact Polynomial.degree_C_mul_X_pow_le 2 (1 / 2)
    · simpa only [pow_one] using (Polynomial.degree_C_mul_X_pow_le 1 (h - 1 / 2)).trans
        (by decide : (1 : WithBot ℕ) ≤ 2)
  have hq₀_eq : substencilPoly 3 2 (by decide) 0 1 v 0 = q₀ := by
    symm
    refine substencilPoly_eq_of_eval 3 2 (by decide) 0 zero_lt_one v 0 hq₀_deg fun j ↦ ?_
    fin_cases j <;> simp [q₀, v, substencilNode_apply, substencilIndex_def]; ring
  rw [smoothnessIndicator_eq_zero_one 3 2 2 (by decide) (-(3 / 2) * h) hh,
    ← smoothnessIndicator_add_const 3 2 2 (by decide) 0 zero_lt_one _ ((3 / 2) * h) 0,
    erratumJumpStencilValues_shifted hh, smoothnessIndicator_eq_sum_derivative, hq₀_eq]
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  have hd1 : ∀ x : ℝ, (Polynomial.derivative^[1] q₀).eval x = 1 * x + (h - 1 / 2) := fun x ↦ by
    simp [q₀]; ring
  have hd2 : ∀ x : ℝ, (Polynomial.derivative^[2] q₀).eval x = 0 * x + 1 := fun x ↦ by
    simp [q₀, Function.iterate_succ]; norm_num
  simp only [Nat.cast_ofNat, zero_add, mul_one, one_pow, one_mul]
  simp_rw [hd1, hd2]
  rw [integral_affine_sq_zero_two, integral_affine_sq_zero_two]
  ring

/-- Exact polynomial formula `I_1(h) = h^2 + 3 * h + 43 / 12` on `(R, r, r₀) = (3, 2, 2)` for
`0 < h`. -/
theorem smoothnessIndicator_erratumJump_one {h : ℝ} (hh : 0 < h) :
    smoothnessIndicator 3 2 2 (by decide) (-(3 / 2) * h) h (erratumJumpStencilValues h) 1 =
      h ^ 2 + 3 * h + 43 / 12 := by
  let v : Fin 4 → ℝ := ![0, h, 2 * h + 1, 3 * h + 1]
  let q₁ : ℝ[X] := Polynomial.C (-1 / 2) * Polynomial.X ^ 2 +
    Polynomial.C (h + 5 / 2) * Polynomial.X + Polynomial.C (-2)
  have hq₁_deg : q₁ ∈ Polynomial.degreeLE ℝ 2 := by
    rw [Polynomial.mem_degreeLE]
    refine (Polynomial.degree_add_le _ _).trans (max_le ((Polynomial.degree_add_le _ _).trans
      (max_le (Polynomial.degree_C_mul_X_pow_le 2 (-1 / 2)) ?_)) ?_)
    · simpa only [pow_one] using (Polynomial.degree_C_mul_X_pow_le 1 (h + 5 / 2)).trans
        (by decide : (1 : WithBot ℕ) ≤ 2)
    · exact Polynomial.degree_C_le.trans (by decide : (0 : WithBot ℕ) ≤ 2)
  have hq₁_eq : substencilPoly 3 2 (by decide) 0 1 v 1 = q₁ := by
    symm
    refine substencilPoly_eq_of_eval 3 2 (by decide) 0 zero_lt_one v 1 hq₁_deg fun j ↦ ?_
    fin_cases j <;> simp [q₁, v, substencilNode_apply, substencilIndex_def] <;> ring
  rw [smoothnessIndicator_eq_zero_one 3 2 2 (by decide) (-(3 / 2) * h) hh,
    ← smoothnessIndicator_add_const 3 2 2 (by decide) 0 zero_lt_one _ ((3 / 2) * h) 1,
    erratumJumpStencilValues_shifted hh, smoothnessIndicator_eq_sum_derivative, hq₁_eq]
  have hIcc : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  rw [hIcc, Finset.sum_pair (by decide)]
  have hd1 : ∀ x : ℝ, (Polynomial.derivative^[1] q₁).eval x = (-1) * x + (h + 5 / 2) := fun x ↦ by
    simp [q₁]; ring
  have hd2 : ∀ x : ℝ, (Polynomial.derivative^[2] q₁).eval x = 0 * x + (-1) := fun x ↦ by
    simp [q₁, Function.iterate_succ]; norm_num
  simp only [Nat.cast_ofNat, zero_add, mul_one, one_pow, one_mul]
  simp_rw [hd1, hd2]
  rw [integral_affine_sq_zero_two, integral_affine_sq_zero_two]
  ring

/-- Both substencil smoothness indicators on `(R, r, r₀) = (3, 2, 2)` are strictly positive for
every `0 < h`. -/
theorem smoothnessIndicator_erratumJump_pos {h : ℝ} (hh : 0 < h) (k : Fin 2) :
    0 < smoothnessIndicator 3 2 2 (by decide) (-(3 / 2) * h) h (erratumJumpStencilValues h) k := by
  fin_cases k
  · change 0 < smoothnessIndicator 3 2 2 (by decide) (-(3 / 2) * h) h
      (erratumJumpStencilValues h) 0
    rw [smoothnessIndicator_erratumJump_zero hh]; positivity
  · change 0 < smoothnessIndicator 3 2 2 (by decide) (-(3 / 2) * h) h
      (erratumJumpStencilValues h) 1
    rw [smoothnessIndicator_erratumJump_one hh]; positivity

/-- As `h → 0⁺`, the left substencil smoothness indicator `I_0(h)` converges to `19 / 12`. -/
theorem tendsto_smoothnessIndicator_erratumJump_zero :
    Filter.Tendsto
      (fun h : ℝ ↦ smoothnessIndicator 3 2 2 (by decide) (-(3 / 2) * h) h
        (erratumJumpStencilValues h) 0)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (19 / 12)) := by
  have hp : Filter.Tendsto (fun h : ℝ ↦ h ^ 2 + h + 19 / 12) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((0 : ℝ) ^ 2 + 0 + 19 / 12)) :=
    (((continuous_pow 2).add continuous_id).add continuous_const).continuousWithinAt.tendsto
  rw [show (0 : ℝ) ^ 2 + 0 + 19 / 12 = 19 / 12 by norm_num] at hp
  exact hp.congr' <| Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hh ↦
    (smoothnessIndicator_erratumJump_zero hh).symm

/-- As `h → 0⁺`, the right substencil smoothness indicator `I_1(h)` converges to `43 / 12`. -/
theorem tendsto_smoothnessIndicator_erratumJump_one :
    Filter.Tendsto
      (fun h : ℝ ↦ smoothnessIndicator 3 2 2 (by decide) (-(3 / 2) * h) h
        (erratumJumpStencilValues h) 1)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (43 / 12)) := by
  have hp : Filter.Tendsto (fun h : ℝ ↦ h ^ 2 + 3 * h + 43 / 12) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((0 : ℝ) ^ 2 + 3 * 0 + 43 / 12)) :=
    (((continuous_pow 2).add (continuous_id.const_mul 3)).add
      continuous_const).continuousWithinAt.tendsto
  rw [show (0 : ℝ) ^ 2 + 3 * 0 + 43 / 12 = 43 / 12 by norm_num] at hp
  exact hp.congr' <| Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun _ hh ↦
    (smoothnessIndicator_erratumJump_one hh).symm

/-- As `h → 0⁺`, the global average weight `ω(h)` on `(R, r, r₀) = (3, 2, 2)` converges to the
strictly positive O(1) constant `817 / 961`, rather than `0`. -/
theorem tendsto_stencilGlobalWeight_erratumJump :
    Filter.Tendsto
      (fun h : ℝ ↦ stencilGlobalWeight 3 2 2 (by decide) (-(3 / 2) * h) h
        (erratumJumpStencilValues h))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (817 / 961)) := by
  have h0 := tendsto_smoothnessIndicator_erratumJump_zero
  have h1 := tendsto_smoothnessIndicator_erratumJump_one
  have hsum := h0.add h1
  have hinv := (h0.inv₀ (by norm_num)).add (h1.inv₀ (by norm_num))
  have hprod := hsum.mul hinv
  have hdiv : Filter.Tendsto
      (fun h : ℝ ↦ ((2 : ℕ) : ℝ) ^ 2 /
        ((smoothnessIndicator 3 2 2 (by decide) (-(3 / 2) * h) h (erratumJumpStencilValues h) 0 +
          smoothnessIndicator 3 2 2 (by decide) (-(3 / 2) * h) h (erratumJumpStencilValues h) 1) *
        ((smoothnessIndicator 3 2 2 (by decide) (-(3 / 2) * h) h (erratumJumpStencilValues h) 0)⁻¹ +
          (smoothnessIndicator 3 2 2 (by decide) (-(3 / 2) * h) h
            (erratumJumpStencilValues h) 1)⁻¹)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (((2 : ℕ) : ℝ) ^ 2 / (((19 / 12 : ℝ) + 43 / 12) * ((19 / 12 : ℝ)⁻¹ + (43 / 12)⁻¹)))) :=
    tendsto_const_nhds.div hprod (by norm_num)
  rw [show ((2 : ℕ) : ℝ) ^ 2 / (((19 / 12 : ℝ) + 43 / 12) * ((19 / 12 : ℝ)⁻¹ + (43 / 12)⁻¹)) =
      817 / 961 by norm_num] at hdiv
  refine hdiv.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun h _ ↦ ?_)
  rw [stencilGlobalWeight_def, globalAverageWeight_def, Fin.sum_univ_two, Fin.sum_univ_two]

/-- Refutation of `ω = O(h^2)` across a jump discontinuity when `R < 2 * r₀`: on
`(R, r, r₀) = (3, 2, 2)` and `x₀(h) = -(3 / 2) * h`, no positive constants `C, δ` satisfy
`ω(h) ≤ C * h^2` for all `h ∈ (0, δ)`. -/
theorem not_exists_stencilGlobalWeight_erratumJump_sq_bound :
    ¬ ∃ C > 0, ∃ δ > 0, ∀ h ∈ Set.Ioo (0 : ℝ) δ,
      stencilGlobalWeight 3 2 2 (by decide) (-(3 / 2) * h) h (erratumJumpStencilValues h) ≤
        C * h ^ 2 := by
  rintro ⟨C, hC, δ, hδ, hbound⟩
  have hev_lo : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      (1 / 2 : ℝ) < stencilGlobalWeight 3 2 2 (by decide) (-(3 / 2) * h) h
        (erratumJumpStencilValues h) :=
    tendsto_stencilGlobalWeight_erratumJump.eventually (Ioi_mem_nhds (by norm_num))
  have hlim_zero : Filter.Tendsto (fun h : ℝ ↦ C * h ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa using (((continuous_pow 2).const_mul C).continuousWithinAt (x := (0 : ℝ))).tendsto
  have hev_hi : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0), C * h ^ 2 < 1 / 2 :=
    hlim_zero.eventually (Iio_mem_nhds (by norm_num))
  have hev_Ioo : ∀ᶠ h in nhdsWithin (0 : ℝ) (Set.Ioi 0), h ∈ Set.Ioo (0 : ℝ) δ :=
    Filter.eventually_of_mem
      (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hδ))) fun _ hh ↦ hh
  have hne : (nhdsWithin (0 : ℝ) (Set.Ioi 0)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact Set.mem_Ici.mpr le_rfl)
  obtain ⟨h, ⟨hh_lo, hh_hi⟩, hh_mem⟩ := ((hev_lo.and hev_hi).and hev_Ioo).exists
  linarith [hbound h hh_mem]

/-! ### 2. Repaired `O(h^2)` Discontinuous Weight Bound and `O(h)` First-Order Fallback -/

/-- Explicit quantitative `O(h^2)` upper bound on `stencilGlobalWeight`: whenever all smoothness
indicators are positive, one substencil `k_sm` has `O(L * h)` adjacent differences, and another
substencil `k_jump` contains an adjacent jump of size at least `Δ₀ > 0`, the global average weight
satisfies `ω ≤ K * (L / Δ₀)^2 * h^2` for a constant `K > 0` depending only on `(R, r, r₀)`. -/
theorem stencilGlobalWeight_le_of_lipschitz_and_jump (R r r₀ : ℕ) (hr : 1 ≤ r) (hr₀_pos : 1 ≤ r₀)
    (hr₀ : r₀ ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∀ (x₀ h : ℝ), 0 < h → ∀ (u : Fin (R + 1) → ℝ) (L Δ₀ : ℝ),
      0 ≤ L → 0 < Δ₀ → ∀ (k_sm k_jump : Fin (R - r₀ + 1)),
      (∀ k : Fin (R - r₀ + 1), 0 < smoothnessIndicator R r r₀ hr₀ x₀ h u k) →
      (∀ j : Fin r₀, |u ⟨k_sm.1 + j.1 + 1, by omega⟩ - u ⟨k_sm.1 + j.1, by omega⟩| ≤ L * h) →
      (∃ j₀ : Fin r₀, Δ₀ ≤ |u ⟨k_jump.1 + j₀.1 + 1, by omega⟩ - u ⟨k_jump.1 + j₀.1, by omega⟩|) →
      stencilGlobalWeight R r r₀ hr₀ x₀ h u ≤ K * (L / Δ₀) ^ 2 * h ^ 2 := by
  obtain ⟨α, β, hα, hβ, hquad⟩ :=
    exists_smoothnessIndicator_quadDiff_bounds R r r₀ hr₀ hr hr₀_pos
  have hr₀_cast : (0 : ℝ) < (r₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_cast : (0 : ℝ) < ((R - r₀ + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  let K : ℝ := ((R - r₀ + 1 : ℕ) : ℝ) ^ 2 * (β * (r₀ : ℝ) / α)
  refine ⟨K, by positivity, fun x₀ h hh u L Δ₀ hL hΔ₀ k_sm k_jump hI_pos hLip ⟨j₀, hJump⟩ ↦ ?_⟩
  have hsm_sum : (∑ j : Fin r₀,
        (u ⟨k_sm.1 + j.1 + 1, by omega⟩ - u ⟨k_sm.1 + j.1, by omega⟩) ^ 2) ≤
      (r₀ : ℝ) * (L * h) ^ 2 := by
    calc (∑ j : Fin r₀, (u ⟨k_sm.1 + j.1 + 1, by omega⟩ - u ⟨k_sm.1 + j.1, by omega⟩) ^ 2)
        ≤ ∑ _j : Fin r₀, (L * h) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hLip j) 2
      _ = (r₀ : ℝ) * (L * h) ^ 2 := by simp
  have hI_sm : smoothnessIndicator R r r₀ hr₀ x₀ h u k_sm ≤ β * ((r₀ : ℝ) * (L * h) ^ 2) :=
    (hquad x₀ h hh u k_sm).2.trans (mul_le_mul_of_nonneg_left hsm_sum hβ.le)
  have hjump_sum : Δ₀ ^ 2 ≤ ∑ j : Fin r₀,
      (u ⟨k_jump.1 + j.1 + 1, by omega⟩ - u ⟨k_jump.1 + j.1, by omega⟩) ^ 2 := by
    calc Δ₀ ^ 2 ≤ |u ⟨k_jump.1 + j₀.1 + 1, by omega⟩ - u ⟨k_jump.1 + j₀.1, by omega⟩| ^ 2 :=
          pow_le_pow_left₀ hΔ₀.le hJump 2
      _ = (u ⟨k_jump.1 + j₀.1 + 1, by omega⟩ - u ⟨k_jump.1 + j₀.1, by omega⟩) ^ 2 := sq_abs _
      _ ≤ ∑ j : Fin r₀, (u ⟨k_jump.1 + j.1 + 1, by omega⟩ - u ⟨k_jump.1 + j.1, by omega⟩) ^ 2 :=
          Finset.single_le_sum
            (f := fun j : Fin r₀ ↦
              (u ⟨k_jump.1 + j.1 + 1, by omega⟩ - u ⟨k_jump.1 + j.1, by omega⟩) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j₀)
  have hI_jump : α * Δ₀ ^ 2 ≤ smoothnessIndicator R r r₀ hr₀ x₀ h u k_jump :=
    (mul_le_mul_of_nonneg_left hjump_sum hα.le).trans (hquad x₀ h hh u k_jump).1
  have hdiv : smoothnessIndicator R r r₀ hr₀ x₀ h u k_sm /
        smoothnessIndicator R r r₀ hr₀ x₀ h u k_jump ≤
      (β * ((r₀ : ℝ) * (L * h) ^ 2)) / (α * Δ₀ ^ 2) := by
    calc smoothnessIndicator R r r₀ hr₀ x₀ h u k_sm /
            smoothnessIndicator R r r₀ hr₀ x₀ h u k_jump
        ≤ (β * ((r₀ : ℝ) * (L * h) ^ 2)) / smoothnessIndicator R r r₀ hr₀ x₀ h u k_jump :=
          div_le_div_of_nonneg_right hI_sm (hI_pos k_jump).le
      _ ≤ (β * ((r₀ : ℝ) * (L * h) ^ 2)) / (α * Δ₀ ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hI_jump
  rw [stencilGlobalWeight_def]
  calc globalAverageWeight (smoothnessIndicator R r r₀ hr₀ x₀ h u)
      ≤ ((R - r₀ + 1 : ℕ) : ℝ) ^ 2 *
          (smoothnessIndicator R r r₀ hr₀ x₀ h u k_sm /
            smoothnessIndicator R r r₀ hr₀ x₀ h u k_jump) :=
        globalAverageWeight_le_card_sq_mul_div hI_pos k_sm k_jump
    _ ≤ ((R - r₀ + 1 : ℕ) : ℝ) ^ 2 * ((β * ((r₀ : ℝ) * (L * h) ^ 2)) / (α * Δ₀ ^ 2)) :=
        mul_le_mul_of_nonneg_left hdiv (sq_nonneg _)
    _ = K * (L / Δ₀) ^ 2 * h ^ 2 := by dsimp only [K]; field_simp [hα.ne', hΔ₀.ne']

/-- General piecewise profile taking `gLeft x` for `x < x_d` and `gRight x` for `x ≥ x_d`. -/
def piecewiseJumpProfile (x_d : ℝ) (gLeft gRight : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < x_d then gLeft x else gRight x

/-- Definitional formula for `piecewiseJumpProfile`. -/
theorem piecewiseJumpProfile_def (x_d : ℝ) (gLeft gRight : ℝ → ℝ) (x : ℝ) :
    piecewiseJumpProfile x_d gLeft gRight x = if x < x_d then gLeft x else gRight x := by
  unfold piecewiseJumpProfile; rfl

@[simp, grind =]
theorem piecewiseJumpProfile_of_lt {x_d x : ℝ} (gLeft gRight : ℝ → ℝ) (hx : x < x_d) :
    piecewiseJumpProfile x_d gLeft gRight x = gLeft x := by
  rw [piecewiseJumpProfile_def, ite_eq_left_iff.mpr fun h ↦ absurd hx h]

@[simp, grind =]
theorem piecewiseJumpProfile_of_ge {x_d x : ℝ} (gLeft gRight : ℝ → ℝ) (hx : x_d ≤ x) :
    piecewiseJumpProfile x_d gLeft gRight x = gRight x := by
  rw [piecewiseJumpProfile_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hx)]

/-- `erratumJumpCounterexample` is the canonical `x_d = 0` instance of `piecewiseJumpProfile`. -/
theorem erratumJumpCounterexample_eq_piecewiseJumpProfile (x : ℝ) :
    erratumJumpCounterexample x = piecewiseJumpProfile 0 id (fun t ↦ t + 1) x := by
  unfold erratumJumpCounterexample piecewiseJumpProfile; rfl

private lemma mvt_abs_sub_le {g : ℝ → ℝ} (hg : ContDiff ℝ 1 g) {A B M : ℝ}
    (hM : ∀ y ∈ Set.Icc A B, |deriv g y| ≤ M) {x y : ℝ}
    (hx : x ∈ Set.Icc A B) (hy : y ∈ Set.Icc A B) :
    |g y - g x| ≤ M * |y - x| := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hlt hg.continuous.continuousOn
      (hg.differentiable one_ne_zero).differentiableOn
    have hsub : g y - g x = deriv g c * (y - x) :=
      (eq_div_iff (sub_ne_zero.mpr hlt.ne')).mp hslope |>.symm
    rw [hsub, abs_mul]
    exact mul_le_mul_of_nonneg_right (hM c ⟨hx.1.trans hc.1.le, hc.2.le.trans hy.2⟩) (abs_nonneg _)
  · simp
  · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hgt hg.continuous.continuousOn
      (hg.differentiable one_ne_zero).differentiableOn
    have hsub : g x - g y = deriv g c * (x - y) :=
      (eq_div_iff (sub_ne_zero.mpr hgt.ne')).mp hslope |>.symm
    rw [abs_sub_comm, hsub, abs_mul, abs_sub_comm]
    exact mul_le_mul_of_nonneg_right (hM c ⟨hy.1.trans hc.1.le, hc.2.le.trans hx.2⟩) (abs_nonneg _)

private lemma ne_of_deriv_ne_zero_on_Ioo {g : ℝ → ℝ} (hg : Continuous g)
    (hdg : Differentiable ℝ g) {A B : ℝ}
    (hd : ∀ y ∈ Set.Ioo A B, deriv g y ≠ 0) {x y : ℝ}
    (hA : A ≤ x) (hB : y ≤ B) (hlt : x < y) :
    g x ≠ g y := by
  intro heq
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope g hlt hg.continuousOn hdg.differentiableOn
  rw [heq, sub_self, zero_div] at hslope
  exact hd c ⟨hA.trans_lt hc.1, hc.2.trans_le hB⟩ hslope

/-- Sharp repaired discontinuous weight bound for `2 * r₀ ≤ R`: for any isolated jump profile at
`x_d` with `C^1` branches, nonzero jump `gRight x_d ≠ gLeft x_d`, and relative jump coordinate
`τ ∈ (0, R)` (`x₀(h) = x_d - τ * h`), there exist `δ > 0` and `C > 0` such that for all
`h ∈ (0, δ)`, whenever the denominators `I_k(h)` of `BMZ18.tex` Section 3 are nonzero, every
`I_k(h)` is strictly positive and `stencilGlobalWeight ... ≤ C * h^2`. -/
theorem exists_stencilGlobalWeight_discontinuous_bound (R r r₀ : ℕ) (hr : 1 ≤ r)
    (hr₀_pos : 1 ≤ r₀) (h2r₀ : 2 * r₀ ≤ R) (x_d : ℝ) {gLeft gRight : ℝ → ℝ}
    (hgL : ContDiff ℝ 1 gLeft) (hgR : ContDiff ℝ 1 gRight)
    (hjump : gRight x_d ≠ gLeft x_d) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) (R : ℝ)) :
    ∃ δ > 0, ∃ C > 0, ∀ h ∈ Set.Ioo (0 : ℝ) δ,
      let u_h : Fin (R + 1) → ℝ := fun j ↦
        piecewiseJumpProfile x_d gLeft gRight (uniformStencilNode R (x_d - τ * h) h j)
      (∀ k : Fin (R - r₀ + 1), smoothnessIndicator R r r₀ (by omega) (x_d - τ * h) h u_h k ≠ 0) →
        (∀ k : Fin (R - r₀ + 1),
          0 < smoothnessIndicator R r r₀ (by omega) (x_d - τ * h) h u_h k) ∧
        stencilGlobalWeight R r r₀ (by omega) (x_d - τ * h) h u_h ≤ C * h ^ 2 := by
  have hr₀ : r₀ ≤ R := by omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  let Δ : ℝ := |gRight x_d - gLeft x_d|
  have hΔ_pos : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hjump)
  obtain ⟨ηJL, hηJL_pos, hηJL⟩ := Metric.continuousAt_iff.mp
    (hgL.continuous.continuousAt (x := x_d)) (Δ / 4) (by positivity)
  obtain ⟨ηJR, hηJR_pos, hηJR⟩ := Metric.continuousAt_iff.mp
    (hgR.continuous.continuousAt (x := x_d)) (Δ / 4) (by positivity)
  obtain ⟨ML, hML⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (x_d - (R : ℝ)) (x_d + (R : ℝ))) (hgL.continuous_deriv le_rfl).continuousOn
  obtain ⟨MR, hMR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (x_d - (R : ℝ)) (x_d + (R : ℝ))) (hgR.continuous_deriv le_rfl).continuousOn
  let L : ℝ := max (max ML MR) 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨K, hK_pos, hK_bound⟩ :=
    stencilGlobalWeight_le_of_lipschitz_and_jump R r r₀ hr hr₀_pos hr₀
  let η : ℝ := min (ηJL / 2) (ηJR / 2)
  have hη_pos : 0 < η := by positivity
  let δ : ℝ := min 1 (η / (R : ℝ))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hη_pos hR_pos)
  refine ⟨δ, hδ_pos, K * (L / (Δ / 2)) ^ 2, by positivity, ?_⟩
  intro h hh u_h hI_ne
  have hh_pos : 0 < h := hh.1
  have hh_le_one : h ≤ 1 := hh.2.le.trans (min_le_left _ _)
  have hRh_lt_η : (R : ℝ) * h < η := by
    have hlt := (lt_div_iff₀ hR_pos).mp (hh.2.trans_le (min_le_right _ _))
    linarith
  have hnode_eq : ∀ j : Fin (R + 1),
      uniformStencilNode R (x_d - τ * h) h j = x_d + ((j : ℝ) - τ) * h := fun j ↦ by
    rw [uniformStencilNode_def]; ring
  have hnode_lt_iff : ∀ j : Fin (R + 1),
      uniformStencilNode R (x_d - τ * h) h j < x_d ↔ (j : ℝ) < τ := fun j ↦ by
    rw [hnode_eq]
    exact ⟨fun H ↦ by nlinarith, fun H ↦ by nlinarith⟩
  have hnode_dist : ∀ j : Fin (R + 1),
      |uniformStencilNode R (x_d - τ * h) h j - x_d| ≤ (R : ℝ) * h := fun j ↦ by
    have hj_le : (j : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hsub : |(j : ℝ) - τ| ≤ (R : ℝ) := abs_le.mpr ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    rw [hnode_eq, add_sub_cancel_left, abs_mul, abs_of_pos hh_pos]
    exact mul_le_mul_of_nonneg_right hsub hh_pos.le
  have hnode_Icc_η : ∀ j : Fin (R + 1),
      uniformStencilNode R (x_d - τ * h) h j ∈ Set.Icc (x_d - η) (x_d + η) := fun j ↦ by
    have hd := (hnode_dist j).trans hRh_lt_η.le
    rw [abs_sub_le_iff] at hd; exact ⟨by linarith [hd.2], by linarith [hd.1]⟩
  have hnode_Icc_R : ∀ j : Fin (R + 1),
      uniformStencilNode R (x_d - τ * h) h j ∈ Set.Icc (x_d - (R : ℝ)) (x_d + (R : ℝ)) := fun j ↦ by
    have hd : |uniformStencilNode R (x_d - τ * h) h j - x_d| ≤ (R : ℝ) :=
      (hnode_dist j).trans (by nlinarith)
    rw [abs_sub_le_iff] at hd; exact ⟨by linarith [hd.2], by linarith [hd.1]⟩
  have hjump_sep : ∀ y ∈ Set.Icc (x_d - η) (x_d + η), ∀ z ∈ Set.Icc (x_d - η) (x_d + η),
      Δ / 2 ≤ |gRight z - gLeft y| := fun y hy z hz ↦ by
    have hdy : dist y x_d < ηJL := by
      rw [Real.dist_eq, abs_lt]
      have hη_le : η ≤ ηJL / 2 := min_le_left _ _
      exact ⟨by linarith [hy.1, hηJL_pos], by linarith [hy.2, hηJL_pos]⟩
    have hdz : dist z x_d < ηJR := by
      rw [Real.dist_eq, abs_lt]
      have hη_le : η ≤ ηJR / 2 := min_le_right _ _
      exact ⟨by linarith [hz.1, hηJR_pos], by linarith [hz.2, hηJR_pos]⟩
    have hLy := hηJL hdy; have hRz := hηJR hdz
    rw [Real.dist_eq] at hLy hRz
    have htri : Δ ≤ |gRight z - gLeft y| + |gRight z - gRight x_d| + |gLeft y - gLeft x_d| := by
      calc Δ = |(gRight z - gLeft y) - (gRight z - gRight x_d) + (gLeft y - gLeft x_d)| := by
            dsimp only [Δ]; congr 1; ring
        _ ≤ |(gRight z - gLeft y) - (gRight z - gRight x_d)| + |gLeft y - gLeft x_d| :=
            abs_add_le _ _
        _ ≤ |gRight z - gLeft y| + |gRight z - gRight x_d| + |gLeft y - gLeft x_d| := by
            gcongr; exact abs_sub _ _
    linarith
  have hI_pos : ∀ k : Fin (R - r₀ + 1),
      0 < smoothnessIndicator R r r₀ hr₀ (x_d - τ * h) h u_h k := fun k ↦
    lt_of_le_of_ne (smoothnessIndicator_nonneg R r r₀ hr₀ _ hh_pos.le u_h k) (Ne.symm (hI_ne k))
  refine ⟨hI_pos, ?_⟩
  -- Construct the jump substencil k_jump via m = ⌈τ⌉₊ - 1
  have hceil_pos : 1 ≤ ⌈τ⌉₊ := Nat.ceil_pos.mpr hτ.1
  have hceil_le : ⌈τ⌉₊ ≤ R := Nat.ceil_le.mpr hτ.2.le
  let m : ℕ := ⌈τ⌉₊ - 1
  have hm_lt_R : m < R := by omega
  have hm_lt_τ : (m : ℝ) < τ := by
    by_contra hge; push Not at hge
    have hle := Nat.ceil_le.mpr hge; omega
  have hτ_le_m1 : τ ≤ ((m + 1 : ℕ) : ℝ) := by
    rw [show m + 1 = ⌈τ⌉₊ by omega]; exact Nat.le_ceil τ
  let k_jump : Fin (R - r₀ + 1) :=
    if hm : m ≤ R - r₀ then ⟨m, by omega⟩ else ⟨R - r₀, by omega⟩
  let j₀ : Fin r₀ :=
    if hm : m ≤ R - r₀ then ⟨0, by omega⟩ else ⟨m - (R - r₀), by omega⟩
  have hkj_eq : k_jump.1 + j₀.1 = m := by
    dsimp only [k_jump, j₀]; split_ifs with hm <;> simp only <;> omega
  have hJump : Δ / 2 ≤ |u_h ⟨k_jump.1 + j₀.1 + 1, by omega⟩ - u_h ⟨k_jump.1 + j₀.1, by omega⟩| := by
    have idx0 : (⟨k_jump.1 + j₀.1, by omega⟩ : Fin (R + 1)) = ⟨m, by omega⟩ := Fin.ext hkj_eq
    have idx1 : (⟨k_jump.1 + j₀.1 + 1, by omega⟩ : Fin (R + 1)) = ⟨m + 1, by omega⟩ :=
      Fin.ext (congrArg (· + 1) hkj_eq)
    rw [idx0, idx1]
    have hu0 : u_h ⟨m, by omega⟩ =
        gLeft (uniformStencilNode R (x_d - τ * h) h ⟨m, by omega⟩) :=
      piecewiseJumpProfile_of_lt _ _ ((hnode_lt_iff ⟨m, by omega⟩).mpr hm_lt_τ)
    have hu1 : u_h ⟨m + 1, by omega⟩ =
        gRight (uniformStencilNode R (x_d - τ * h) h ⟨m + 1, by omega⟩) :=
      piecewiseJumpProfile_of_ge _ _ (le_of_not_gt fun H ↦
        not_lt_of_ge hτ_le_m1 ((hnode_lt_iff ⟨m + 1, by omega⟩).mp H))
    rw [hu0, hu1]
    exact hjump_sep _ (hnode_Icc_η ⟨m, by omega⟩) _ (hnode_Icc_η ⟨m + 1, by omega⟩)
  -- Construct the smooth substencil k_sm using 2 * r₀ ≤ R
  have hML_le : ∀ y ∈ Set.Icc (x_d - (R : ℝ)) (x_d + (R : ℝ)), |deriv gLeft y| ≤ L :=
    fun y hy ↦ (Real.norm_eq_abs _ ▸ hML y hy).trans
      ((le_max_left ML MR).trans (le_max_left _ _))
  have hMR_le : ∀ y ∈ Set.Icc (x_d - (R : ℝ)) (x_d + (R : ℝ)), |deriv gRight y| ≤ L :=
    fun y hy ↦ (Real.norm_eq_abs _ ▸ hMR y hy).trans
      ((le_max_right ML MR).trans (le_max_left _ _))
  have hadj_diff : ∀ n : ℕ, (hn : n + 1 ≤ R) →
      |uniformStencilNode R (x_d - τ * h) h ⟨n + 1, by omega⟩ -
        uniformStencilNode R (x_d - τ * h) h ⟨n, by omega⟩| = h := fun n hn ↦ by
    rw [uniformStencilNode_def, uniformStencilNode_def]
    push_cast
    rw [show x_d - τ * h + ((n : ℝ) + 1) * h - (x_d - τ * h + (n : ℝ) * h) = h by ring]
    exact abs_of_pos hh_pos
  by_cases hτ_r₀ : τ ≤ (r₀ : ℝ)
  · let k_sm : Fin (R - r₀ + 1) := ⟨R - r₀, by omega⟩
    have hLip : ∀ j : Fin r₀,
        |u_h ⟨k_sm.1 + j.1 + 1, by omega⟩ - u_h ⟨k_sm.1 + j.1, by omega⟩| ≤ L * h := fun j ↦ by
      have hge0 : τ ≤ ((k_sm.1 + j.1 : ℕ) : ℝ) :=
        hτ_r₀.trans (Nat.cast_le.mpr (by dsimp only [k_sm]; omega))
      have hge1 : τ ≤ ((k_sm.1 + j.1 + 1 : ℕ) : ℝ) :=
        hτ_r₀.trans (Nat.cast_le.mpr (by dsimp only [k_sm]; omega))
      have hu0 : u_h ⟨k_sm.1 + j.1, by omega⟩ =
          gRight (uniformStencilNode R (x_d - τ * h) h ⟨k_sm.1 + j.1, by omega⟩) :=
        piecewiseJumpProfile_of_ge _ _ (le_of_not_gt fun H ↦
          not_lt_of_ge hge0 ((hnode_lt_iff ⟨k_sm.1 + j.1, by omega⟩).mp H))
      have hu1 : u_h ⟨k_sm.1 + j.1 + 1, by omega⟩ =
          gRight (uniformStencilNode R (x_d - τ * h) h ⟨k_sm.1 + j.1 + 1, by omega⟩) :=
        piecewiseJumpProfile_of_ge _ _ (le_of_not_gt fun H ↦
          not_lt_of_ge hge1 ((hnode_lt_iff ⟨k_sm.1 + j.1 + 1, by omega⟩).mp H))
      rw [hu0, hu1]
      exact (mvt_abs_sub_le hgR hMR_le (hnode_Icc_R _) (hnode_Icc_R _)).trans_eq
        (by rw [hadj_diff (k_sm.1 + j.1) (by omega)])
    exact hK_bound (x_d - τ * h) h hh_pos u_h L (Δ / 2) hL_pos.le (half_pos hΔ_pos)
      k_sm k_jump hI_pos hLip ⟨j₀, hJump⟩
  · push Not at hτ_r₀
    let k_sm : Fin (R - r₀ + 1) := ⟨0, by omega⟩
    have hLip : ∀ j : Fin r₀,
        |u_h ⟨k_sm.1 + j.1 + 1, by omega⟩ - u_h ⟨k_sm.1 + j.1, by omega⟩| ≤ L * h := fun j ↦ by
      have hlt0 : ((k_sm.1 + j.1 : ℕ) : ℝ) < τ :=
        (Nat.cast_lt.mpr (by dsimp only [k_sm]; omega : k_sm.1 + j.1 < r₀)).trans hτ_r₀
      have hlt1 : ((k_sm.1 + j.1 + 1 : ℕ) : ℝ) < τ :=
        (Nat.cast_le.mpr (by dsimp only [k_sm]; omega : k_sm.1 + j.1 + 1 ≤ r₀)).trans_lt hτ_r₀
      have hu0 : u_h ⟨k_sm.1 + j.1, by omega⟩ =
          gLeft (uniformStencilNode R (x_d - τ * h) h ⟨k_sm.1 + j.1, by omega⟩) :=
        piecewiseJumpProfile_of_lt _ _ ((hnode_lt_iff ⟨k_sm.1 + j.1, by omega⟩).mpr hlt0)
      have hu1 : u_h ⟨k_sm.1 + j.1 + 1, by omega⟩ =
          gLeft (uniformStencilNode R (x_d - τ * h) h ⟨k_sm.1 + j.1 + 1, by omega⟩) :=
        piecewiseJumpProfile_of_lt _ _ ((hnode_lt_iff ⟨k_sm.1 + j.1 + 1, by omega⟩).mpr hlt1)
      rw [hu0, hu1]
      exact (mvt_abs_sub_le hgL hML_le (hnode_Icc_R _) (hnode_Icc_R _)).trans_eq
        (by rw [hadj_diff (k_sm.1 + j.1) (by omega)])
    exact hK_bound (x_d - τ * h) h hh_pos u_h L (Δ / 2) hL_pos.le (half_pos hΔ_pos)
      k_sm k_jump hI_pos hLip ⟨j₀, hJump⟩

private lemma leastSquaresPoly_finset_sum {R : ℕ} (r : ℕ) (x : Fin (R + 1) → ℝ)
    {ι : Type*} (s : Finset ι) (f : ι → Fin (R + 1) → ℝ) :
    leastSquaresPoly r x (∑ i ∈ s, f i) = ∑ i ∈ s, leastSquaresPoly r x (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty,
      show (0 : Fin (R + 1) → ℝ) = (0 : ℝ) • (0 : Fin (R + 1) → ℝ) by simp,
      leastSquaresPoly_smul, zero_smul]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, leastSquaresPoly_add, ih, Finset.sum_insert ha]

private lemma abs_eval_leastSquaresPoly_zero_one_le (R r : ℕ) (u : Fin (R + 1) → ℝ) (θ B : ℝ)
    (hB : ∀ i : Fin (R + 1), |u i| ≤ B) :
    |(leastSquaresPoly r (uniformStencilNode R 0 1) u).eval θ| ≤
      B * ∑ i : Fin (R + 1),
        |(leastSquaresPoly r (uniformStencilNode R 0 1) (Pi.single i 1)).eval θ| := by
  have hu_eq : u = ∑ i : Fin (R + 1), u i • Pi.single i (1 : ℝ) := by
    ext j; simp [Pi.single_apply]
  have heval : (leastSquaresPoly r (uniformStencilNode R 0 1) u).eval θ =
      ∑ i : Fin (R + 1), u i *
        (leastSquaresPoly r (uniformStencilNode R 0 1) (Pi.single i 1)).eval θ := by
    conv_lhs => rw [hu_eq]
    rw [leastSquaresPoly_finset_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [leastSquaresPoly_smul, Polynomial.eval_smul, smul_eq_mul]
  rw [heval, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hB i) (abs_nonneg _)

/-- First-order `O(h)` non-oscillatory fallback theorem across an isolated jump discontinuity when
`2 * r₀ ≤ R`, `r ≤ R`, and `θ ≤ 0`: extrapolating from `x₀(h) = x_d - τ * h` to the left ghost
coordinate `x_*(h) = x₀(h) + θ * h` suppresses the contaminated least-squares polynomial by
`ω = O(h^2)` and recovers the smooth left branch `gLeft(x_*)` to first order `O(h)`, requiring only
that the denominators `I_k(h)` of `BMZ18.tex` Section 3 are nonzero. -/
theorem exists_weightedExtrapolation_firstOrder_fallback (R r r₀ : ℕ) (hr_pos : 1 ≤ r)
    (hr : r ≤ R) (hr₀_pos : 1 ≤ r₀) (h2r₀ : 2 * r₀ ≤ R) (x_d : ℝ) {gLeft gRight : ℝ → ℝ}
    (hgL : ContDiff ℝ 1 gLeft) (hgR : ContDiff ℝ 1 gRight)
    (hjump : gRight x_d ≠ gLeft x_d) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) (R : ℝ))
    {θ : ℝ} (hθ : θ ≤ 0) :
    ∃ δ > 0, ∃ C' > 0, ∀ h ∈ Set.Ioo (0 : ℝ) δ,
      let u_h : Fin (R + 1) → ℝ := fun j ↦
        piecewiseJumpProfile x_d gLeft gRight (uniformStencilNode R (x_d - τ * h) h j)
      (∀ k : Fin (R - r₀ + 1), smoothnessIndicator R r r₀ (by omega) (x_d - τ * h) h u_h k ≠ 0) →
        |weightedExtrapolation R r r₀ (by omega) (x_d - τ * h) h u_h ((x_d - τ * h) + θ * h) -
            piecewiseJumpProfile x_d gLeft gRight ((x_d - τ * h) + θ * h)| ≤ C' * h := by
  have hr₀ : r₀ ≤ R := by omega
  obtain ⟨δ₂, hδ₂_pos, C₂, hC₂_pos, hω_bound⟩ :=
    exists_stencilGlobalWeight_discontinuous_bound R r r₀ hr_pos hr₀_pos h2r₀ x_d hgL hgR
      hjump hτ
  obtain ⟨BL, hBL⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (x_d - (R : ℝ)) (x_d + (R : ℝ))) hgL.continuous.continuousOn
  obtain ⟨BR, hBR⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (x_d - (R : ℝ)) (x_d + (R : ℝ))) hgR.continuous.continuousOn
  obtain ⟨ML, hML⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Set.Icc (x_d - ((R : ℝ) + |θ|)) x_d) (hgL.continuous_deriv le_rfl).continuousOn
  let B : ℝ := max (max BL BR) 0
  have hB0 : 0 ≤ B := le_max_right _ _
  let Lθ : ℝ := max ML 0
  have hLθ0 : 0 ≤ Lθ := le_max_right _ _
  let Λθ : ℝ := ∑ i : Fin (R + 1),
    |(leastSquaresPoly r (uniformStencilNode R 0 1) (Pi.single i 1)).eval θ|
  have hΛθ0 : 0 ≤ Λθ := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  let δ : ℝ := min δ₂ 1
  let C' : ℝ := max (C₂ * (B * (Λθ + 1)) + Lθ * |θ|) 1
  refine ⟨δ, lt_min hδ₂_pos zero_lt_one, C', lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro h hh u_h hI_ne
  have hh_pos : 0 < h := hh.1
  have hh_le_one : h ≤ 1 := hh.2.le.trans (min_le_right _ _)
  have hh_δ₂ : h ∈ Set.Ioo (0 : ℝ) δ₂ := ⟨hh_pos, hh.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hI_pos, hω_le⟩ := hω_bound h hh_δ₂ hI_ne
  set x₀ := x_d - τ * h
  set xStar := x₀ + θ * h
  have hx₀_lt : x₀ < x_d := by dsimp only [x₀]; nlinarith [hτ.1]
  have hxStar_le_x₀ : xStar ≤ x₀ := by dsimp only [xStar]; nlinarith
  have hxStar_lt : xStar < x_d := hxStar_le_x₀.trans_lt hx₀_lt
  have hj₀ : closestStencilIndex (uniformStencilNode R x₀ h) xStar = 0 :=
    closestStencilIndex_uniformStencilNode_left hh_pos hxStar_le_x₀
  have hu0 : u_h 0 = gLeft x₀ := by
    dsimp only [u_h]; rw [uniformStencilNode_zero, piecewiseJumpProfile_of_lt _ _ hx₀_lt]
  have huStar : piecewiseJumpProfile x_d gLeft gRight xStar = gLeft xStar :=
    piecewiseJumpProfile_of_lt _ _ hxStar_lt
  have hnode_Icc : ∀ j : Fin (R + 1),
      uniformStencilNode R x₀ h j ∈ Set.Icc (x_d - (R : ℝ)) (x_d + (R : ℝ)) := fun j ↦ by
    have hj_le : (j : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    rw [uniformStencilNode_def]; dsimp only [x₀]
    exact ⟨by nlinarith [hτ.2], by nlinarith [hτ.1]⟩
  have hu_bound : ∀ j : Fin (R + 1), |u_h j| ≤ B := fun j ↦ by
    dsimp only [u_h, piecewiseJumpProfile]; split_ifs
    · exact (Real.norm_eq_abs _ ▸ hBL _ (hnode_Icc j)).trans
        ((le_max_left BL BR).trans (le_max_left _ _))
    · exact (Real.norm_eq_abs _ ▸ hBR _ (hnode_Icc j)).trans
        ((le_max_right BL BR).trans (le_max_left _ _))
  have hp_bound : |(leastSquaresPoly r (uniformStencilNode R x₀ h) u_h).eval xStar - gLeft x₀| ≤
      B * (Λθ + 1) := by
    rw [← hu0, leastSquaresPoly_uniformStencilNode_eval_affine hr x₀ hh_pos u_h θ]
    calc |(leastSquaresPoly r (uniformStencilNode R 0 1) u_h).eval θ - u_h 0|
        ≤ |(leastSquaresPoly r (uniformStencilNode R 0 1) u_h).eval θ| + |u_h 0| := abs_sub _ _
      _ ≤ B * Λθ + B := add_le_add
          (abs_eval_leastSquaresPoly_zero_one_le R r u_h θ B hu_bound) (hu_bound 0)
      _ = B * (Λθ + 1) := by ring
  have hω_nn : 0 ≤ stencilGlobalWeight R r r₀ hr₀ x₀ h u_h := by
    rw [stencilGlobalWeight_def]
    exact globalAverageWeight_nonneg fun k ↦ (hI_pos k).le
  have hω_h : stencilGlobalWeight R r r₀ hr₀ x₀ h u_h ≤ C₂ * h := by
    have hsq_le : h ^ 2 ≤ h := by nlinarith
    exact hω_le.trans (mul_le_mul_of_nonneg_left hsq_le hC₂_pos.le)
  have hx₀_Icc : x₀ ∈ Set.Icc (x_d - ((R : ℝ) + |θ|)) x_d := by
    have habs0 : 0 ≤ |θ| := abs_nonneg θ
    dsimp only [x₀]; exact ⟨by nlinarith [hτ.2], by linarith⟩
  have hxStar_Icc : xStar ∈ Set.Icc (x_d - ((R : ℝ) + |θ|)) x_d := by
    have hθ_eq : -θ = |θ| := (abs_of_nonpos hθ).symm
    dsimp only [xStar, x₀]; exact ⟨by nlinarith [hτ.2], hxStar_lt.le⟩
  have hgL_lip : |gLeft x₀ - gLeft xStar| ≤ Lθ * |θ| * h := by
    have hM_sub : ∀ y ∈ Set.Icc (x_d - ((R : ℝ) + |θ|)) x_d, |deriv gLeft y| ≤ Lθ :=
      fun y hy ↦ (Real.norm_eq_abs _ ▸ hML y hy).trans (le_max_left _ _)
    have hdiff : |x₀ - xStar| = |θ| * h := by
      dsimp only [xStar]; rw [show x₀ - (x₀ + θ * h) = (-θ) * h by ring, abs_mul,
        abs_neg, abs_of_pos hh_pos]
    exact (mvt_abs_sub_le hgL hM_sub hxStar_Icc hx₀_Icc).trans_eq (by rw [hdiff]; ring)
  rw [weightedExtrapolation_def, hj₀, hu0, huStar]; dsimp only
  set ω := stencilGlobalWeight R r r₀ hr₀ x₀ h u_h
  set pVal := (leastSquaresPoly r (uniformStencilNode R x₀ h) u_h).eval xStar
  have hdecomp : ω * pVal + (1 - ω) * gLeft x₀ - gLeft xStar =
      ω * (pVal - gLeft x₀) + (gLeft x₀ - gLeft xStar) := by ring
  rw [hdecomp]
  calc |ω * (pVal - gLeft x₀) + (gLeft x₀ - gLeft xStar)|
      ≤ |ω * (pVal - gLeft x₀)| + |gLeft x₀ - gLeft xStar| := abs_add_le _ _
    _ = ω * |pVal - gLeft x₀| + |gLeft x₀ - gLeft xStar| := by rw [abs_mul, abs_of_nonneg hω_nn]
    _ ≤ (C₂ * h) * (B * (Λθ + 1)) + Lθ * |θ| * h :=
        add_le_add (mul_le_mul hω_h hp_bound (abs_nonneg _) (by positivity)) hgL_lip
    _ = (C₂ * (B * (Λθ + 1)) + Lθ * |θ|) * h := by ring
    _ ≤ C' * h := mul_le_mul_of_nonneg_right (le_max_left _ _) hh_pos.le

/-- Specialization of `exists_stencilGlobalWeight_discontinuous_bound` to the `(R, r, r₀) =
(8, 4, 2)` stencil parameters (`2 * 2 = 4 ≤ 8`). -/
theorem exists_nacaStencil_discontinuous_weight_bound (x_d : ℝ) {gLeft gRight : ℝ → ℝ}
    (hgL : ContDiff ℝ 1 gLeft) (hgR : ContDiff ℝ 1 gRight)
    (hjump : gRight x_d ≠ gLeft x_d) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 8) :
    ∃ δ > 0, ∃ C > 0, ∀ h ∈ Set.Ioo (0 : ℝ) δ,
      let u_h : Fin 9 → ℝ := fun j ↦
        piecewiseJumpProfile x_d gLeft gRight (uniformStencilNode 8 (x_d - τ * h) h j)
      (∀ k : Fin 7, smoothnessIndicator 8 4 2 (by decide) (x_d - τ * h) h u_h k ≠ 0) →
        (∀ k : Fin 7, 0 < smoothnessIndicator 8 4 2 (by decide) (x_d - τ * h) h u_h k) ∧
        stencilGlobalWeight 8 4 2 (by decide) (x_d - τ * h) h u_h ≤ C * h ^ 2 :=
  exists_stencilGlobalWeight_discontinuous_bound 8 4 2 (by decide) (by decide) (by decide)
    x_d hgL hgR hjump hτ

/-- Specialization of `exists_weightedExtrapolation_firstOrder_fallback` to the `(R, r, r₀) =
(8, 4, 2)` stencil parameters (`2 * 2 = 4 ≤ 8`). -/
theorem exists_nacaStencil_firstOrder_fallback (x_d : ℝ) {gLeft gRight : ℝ → ℝ}
    (hgL : ContDiff ℝ 1 gLeft) (hgR : ContDiff ℝ 1 gRight)
    (hjump : gRight x_d ≠ gLeft x_d) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) 8) {θ : ℝ} (hθ : θ ≤ 0) :
    ∃ δ > 0, ∃ C' > 0, ∀ h ∈ Set.Ioo (0 : ℝ) δ,
      let u_h : Fin 9 → ℝ := fun j ↦
        piecewiseJumpProfile x_d gLeft gRight (uniformStencilNode 8 (x_d - τ * h) h j)
      (∀ k : Fin 7, smoothnessIndicator 8 4 2 (by decide) (x_d - τ * h) h u_h k ≠ 0) →
        |weightedExtrapolation 8 4 2 (by decide) (x_d - τ * h) h u_h ((x_d - τ * h) + θ * h) -
            piecewiseJumpProfile x_d gLeft gRight ((x_d - τ * h) + θ * h)| ≤ C' * h :=
  exists_weightedExtrapolation_firstOrder_fallback 8 4 2 (by decide) (by decide) (by decide)
    (by decide) x_d hgL hgR hjump hτ hθ

/-- Sharpness counterexample for the `I_k ≠ 0` denominator condition in `BMZ18.tex` Section 3:
on the piecewise-constant step profile `u(x) = 0` (`x < 0`), `u(x) = 1` (`x ≥ 0`) and
`(R, r, r₀) = (8, 4, 2)` (`τ = 3 / 2`), `I₂(h) = 0` hits `1 / 0` in the printed harmonic sum, and
under Lean's totalization `0⁻¹ = 0` the global weight `ω(h)` equals a strictly positive constant
independent of `h`, refuting `ω(h) ≤ C * h^2`. -/
theorem not_exists_stencilGlobalWeight_step_sq_bound :
    let uStep : ℝ → ℝ := piecewiseJumpProfile 0 (fun _ ↦ 0) (fun _ ↦ 1)
    (∀ h : ℝ, 0 < h →
      let u_h : Fin 9 → ℝ := fun j ↦ uStep (uniformStencilNode 8 (-(3 / 2 : ℝ) * h) h j)
      smoothnessIndicator 8 4 2 (by decide) (-(3 / 2 : ℝ) * h) h u_h 2 = 0) ∧
    ¬ ∃ δ > 0, ∃ C > 0, ∀ h ∈ Set.Ioo (0 : ℝ) δ,
      let u_h : Fin 9 → ℝ := fun j ↦ uStep (uniformStencilNode 8 (-(3 / 2 : ℝ) * h) h j)
      stencilGlobalWeight 8 4 2 (by decide) (-(3 / 2 : ℝ) * h) h u_h ≤ C * h ^ 2 := by
  intro uStep
  let u₀ : Fin 9 → ℝ := fun j ↦ if j.1 < 2 then 0 else 1
  have hu_eq : ∀ h : ℝ, 0 < h →
      (fun j : Fin 9 ↦ uStep (uniformStencilNode 8 (-(3 / 2 : ℝ) * h) h j)) = u₀ := by
    intro h hh; ext j
    have hlt : uniformStencilNode 8 (-(3 / 2 : ℝ) * h) h j < 0 ↔ j.1 < 2 := by
      rw [uniformStencilNode_def]
      constructor
      · intro H
        have hlt32 : (j : ℝ) < 3 / 2 := by nlinarith
        have hnat : (j.1 : ℝ) < 2 := hlt32.trans (by norm_num)
        exact_mod_cast hnat
      · intro hj
        have hle1 : (j.1 : ℝ) ≤ 1 := by exact_mod_cast Nat.le_of_lt_succ hj
        nlinarith
    dsimp only [uStep, u₀]
    by_cases hj : j.1 < 2
    · simp only [hj, ite_true, piecewiseJumpProfile_of_lt _ _ (hlt.mpr hj)]
    · simp only [hj, ite_false,
        piecewiseJumpProfile_of_ge _ _ (le_of_not_gt fun H ↦ hj (hlt.mp H))]
  have hI2_zero : smoothnessIndicator 8 4 2 (by decide) 0 1 u₀ 2 = 0 := by
    rw [smoothnessIndicator_eq_zero_iff 8 4 2 (by decide) 0 zero_lt_one (by decide) (by decide)]
    intro j; fin_cases j <;> simp [u₀, substencilIndex_def]
  refine ⟨fun h hh ↦ ?_, ?_⟩
  · dsimp only; rw [hu_eq h hh, smoothnessIndicator_eq_zero_one 8 4 2 (by decide) _ hh, hI2_zero]
  · rintro ⟨δ, hδ, C, hC, hbound⟩
    have hI0_pos : 0 < smoothnessIndicator 8 4 2 (by decide) 0 1 u₀ 0 := by
      refine (smoothnessIndicator_nonneg 8 4 2 (by decide) 0 zero_le_one u₀ 0).lt_of_ne' fun h0 ↦ ?_
      have hc := (smoothnessIndicator_eq_zero_iff 8 4 2 (by decide) 0 zero_lt_one (by decide)
        (by decide) u₀ 0).mp h0 ⟨2, by omega⟩
      simp [u₀, substencilIndex_def] at hc
    set ω₀ := stencilGlobalWeight 8 4 2 (by decide) 0 1 u₀
    have hsum_pos : 0 < ∑ k : Fin 7, smoothnessIndicator 8 4 2 (by decide) 0 1 u₀ k :=
      Finset.sum_pos' (fun k _ ↦ smoothnessIndicator_nonneg 8 4 2 (by decide) 0 zero_le_one u₀ k)
        ⟨0, Finset.mem_univ 0, hI0_pos⟩
    have hinv_pos : 0 < ∑ k : Fin 7, (smoothnessIndicator 8 4 2 (by decide) 0 1 u₀ k)⁻¹ :=
      Finset.sum_pos' (fun k _ ↦ inv_nonneg.mpr
          (smoothnessIndicator_nonneg 8 4 2 (by decide) 0 zero_le_one u₀ k))
        ⟨0, Finset.mem_univ 0, inv_pos.mpr hI0_pos⟩
    have hω₀_pos : 0 < ω₀ := by
      dsimp only [ω₀]
      rw [stencilGlobalWeight_def, globalAverageWeight_def]
      exact div_pos (by positivity) (mul_pos hsum_pos hinv_pos)
    let h := min (δ / 2) (Real.sqrt (ω₀ / (2 * C)))
    have hh_pos : 0 < h := lt_min (half_pos hδ) (Real.sqrt_pos.mpr (by positivity))
    have hh_lt : h < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    have h_sq_le : h ^ 2 ≤ ω₀ / (2 * C) := by
      have h1 : h ≤ Real.sqrt (ω₀ / (2 * C)) := min_le_right _ _
      calc h ^ 2 ≤ (Real.sqrt (ω₀ / (2 * C))) ^ 2 :=
            pow_le_pow_left₀ hh_pos.le h1 2
        _ = ω₀ / (2 * C) := Real.sq_sqrt (by positivity)
    have hCh_lt : C * h ^ 2 < ω₀ := by
      have hle : C * h ^ 2 ≤ ω₀ / 2 :=
        (mul_le_mul_of_nonneg_left h_sq_le hC.le).trans_eq (by field_simp [hC.ne'])
      linarith
    have hb := hbound h ⟨hh_pos, hh_lt⟩
    dsimp only at hb
    rw [hu_eq h hh_pos, stencilGlobalWeight_eq_zero_one 8 4 2 (by decide) _ hh_pos] at hb
    exact absurd (hb.trans_lt hCh_lt) (lt_irrefl ω₀)

private lemma exists_punctured_deriv_ne_zero_of_minimal_order {g : ℝ → ℝ} {m₀ : ℕ}
    (hm₀_pos : 1 ≤ m₀) (hg : ContDiff ℝ (m₀ : ℕ) g) (x_d : ℝ)
    (hzero : ∀ m ∈ Finset.Icc 1 (m₀ - 1), iteratedDeriv m g x_d = 0)
    (hne : iteratedDeriv m₀ g x_d ≠ 0) :
    ∃ η > 0, (∀ x ∈ Set.Ioo (x_d - η) x_d, deriv g x ≠ 0) ∧
      (∀ x ∈ Set.Ioo x_d (x_d + η), deriv g x ≠ 0) := by
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp
    ((hg.continuous_iteratedDeriv m₀ le_rfl).continuousAt (x := x_d))
    |iteratedDeriv m₀ g x_d| (abs_pos.mpr hne)
  have hm₀_nz : ∀ x ∈ Set.Ioo (x_d - η) (x_d + η), iteratedDeriv m₀ g x ≠ 0 := by
    intro x hx h0
    have hdist : dist x x_d < η := by
      rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hlt := hη hdist
    rw [Real.dist_eq, h0, zero_sub, abs_neg] at hlt
    exact lt_irrefl _ hlt
  have hstep : ∀ d : ℕ, d < m₀ →
      (∀ x ∈ Set.Ioo (x_d - η) x_d, iteratedDeriv (m₀ - d) g x ≠ 0) ∧
      (∀ x ∈ Set.Ioo x_d (x_d + η), iteratedDeriv (m₀ - d) g x ≠ 0) := by
    intro d
    induction d with
    | zero =>
      intro _
      refine ⟨fun x hx ↦ hm₀_nz x ⟨hx.1, hx.2.trans (by linarith)⟩,
        fun x hx ↦ hm₀_nz x ⟨(by linarith : x_d - η < x_d).trans hx.1, hx.2⟩⟩
    | succ d ih =>
      intro hd1
      obtain ⟨ihL, ihR⟩ := ih (Nat.lt_of_succ_lt hd1)
      let k : ℕ := m₀ - (d + 1)
      have hk_pos : 1 ≤ k := by omega
      have hk_le : k ≤ m₀ - 1 := by omega
      have hk1_eq : k + 1 = m₀ - d := by omega
      have hk_c1 : ContDiff ℝ 1 (iteratedDeriv k g) :=
        (contDiff_nat_succ_iff_contDiff_one_iteratedDeriv.mp
          (hg.of_le (by exact_mod_cast (by omega : k + 1 ≤ m₀)))).2
      have hk_zero : iteratedDeriv k g x_d = 0 := hzero k (Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩)
      refine ⟨fun x hx h0 ↦ ?_, fun x hx h0 ↦ ?_⟩
      · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (iteratedDeriv k g) hx.2
          hk_c1.continuous.continuousOn (hk_c1.differentiable one_ne_zero).differentiableOn
        rw [hk_zero, h0, sub_self, zero_div] at hslope
        rw [← iteratedDeriv_succ, hk1_eq] at hslope
        exact ihL c ⟨hx.1.trans hc.1, hc.2⟩ hslope
      · obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (iteratedDeriv k g) hx.1
          hk_c1.continuous.continuousOn (hk_c1.differentiable one_ne_zero).differentiableOn
        rw [hk_zero, h0, sub_self, zero_div] at hslope
        rw [← iteratedDeriv_succ, hk1_eq] at hslope
        exact ihR c ⟨hc.1, hc.2.trans hx.2⟩ hslope
  obtain ⟨hL, hR⟩ := hstep (m₀ - 1) (Nat.sub_lt hm₀_pos Nat.zero_lt_one)
  have h1 : m₀ - (m₀ - 1) = 1 := by omega
  rw [h1] at hL hR
  simp only [iteratedDeriv_one] at hL hR
  exact ⟨η, hη_pos, hL, hR⟩

private lemma exists_punctured_deriv_ne_zero_of_iteratedDeriv_ne_zero {g : ℝ → ℝ} {s : ℕ}
    (hg : ContDiff ℝ (max 1 (s + 1) : ℕ) g) (x_d : ℝ) (hne : iteratedDeriv (s + 1) g x_d ≠ 0) :
    ∃ η > 0, (∀ x ∈ Set.Ioo (x_d - η) x_d, deriv g x ≠ 0) ∧
      (∀ x ∈ Set.Ioo x_d (x_d + η), deriv g x ≠ 0) := by
  classical
  let S : Finset ℕ := (Finset.Icc 1 (s + 1)).filter (fun m ↦ iteratedDeriv m g x_d ≠ 0)
  have hs_mem : s + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, hne⟩
  let m₀ := S.min' ⟨s + 1, hs_mem⟩
  have hm₀_mem := Finset.min'_mem S ⟨s + 1, hs_mem⟩
  have hm₀_icc := (Finset.mem_filter.mp hm₀_mem).1
  have hm₀_nz := (Finset.mem_filter.mp hm₀_mem).2
  have hm₀_pos : 1 ≤ m₀ := (Finset.mem_Icc.mp hm₀_icc).1
  have hm₀_le : m₀ ≤ s + 1 := (Finset.mem_Icc.mp hm₀_icc).2
  have hzero : ∀ m ∈ Finset.Icc 1 (m₀ - 1), iteratedDeriv m g x_d = 0 := fun m hm ↦ by
    by_contra hmnz
    have hm_S : m ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1, (Finset.mem_Icc.mp hm).2.trans (by omega)⟩,
        hmnz⟩
    have hle := Finset.min'_le S m hm_S
    have hlt : m ≤ m₀ - 1 := (Finset.mem_Icc.mp hm).2
    omega
  exact exists_punctured_deriv_ne_zero_of_minimal_order hm₀_pos
    (hg.of_le (by exact_mod_cast (hm₀_le.trans (le_max_right 1 (s + 1))))) x_d hzero hm₀_nz

/-- Unconditional discontinuous weight bound for non-flat branches of arbitrary finite order
`sL, sR : ℕ`: whenever `gLeft` (`C^{max 1 (sL + 1)}`) and `gRight` (`C^{max 1 (sR + 1)}`) have
non-vanishing derivatives `iteratedDeriv (sL + 1) gLeft x_d ≠ 0` and
`iteratedDeriv (sR + 1) gRight x_d ≠ 0` (covering `sL = sR = 0` i.e. nonzero first derivatives as
well as higher-order critical points), all `I_k(h)` are unconditionally strictly positive for small
`h > 0` and `ω(h) ≤ C * h^2`. -/
theorem exists_stencilGlobalWeight_discontinuous_bound_of_iteratedDeriv_ne_zero
    (R r r₀ sL sR : ℕ) (hr : 1 ≤ r) (hr₀_pos : 1 ≤ r₀) (h2r₀ : 2 * r₀ ≤ R) (x_d : ℝ)
    {gLeft gRight : ℝ → ℝ}
    (hgL : ContDiff ℝ (max 1 (sL + 1) : ℕ) gLeft)
    (hgR : ContDiff ℝ (max 1 (sR + 1) : ℕ) gRight)
    (hdL : iteratedDeriv (sL + 1) gLeft x_d ≠ 0)
    (hdR : iteratedDeriv (sR + 1) gRight x_d ≠ 0)
    (hjump : gRight x_d ≠ gLeft x_d) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) (R : ℝ)) :
    ∃ δ > 0, ∃ C > 0, ∀ h ∈ Set.Ioo (0 : ℝ) δ,
      let u_h : Fin (R + 1) → ℝ := fun j ↦
        piecewiseJumpProfile x_d gLeft gRight (uniformStencilNode R (x_d - τ * h) h j)
      (∀ k : Fin (R - r₀ + 1), 0 < smoothnessIndicator R r r₀ (by omega) (x_d - τ * h) h u_h k) ∧
        stencilGlobalWeight R r r₀ (by omega) (x_d - τ * h) h u_h ≤ C * h ^ 2 := by
  have hr₀ : r₀ ≤ R := by omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := Nat.cast_pos.mpr (by omega)
  have hgL1 : ContDiff ℝ 1 gLeft := hgL.of_le (by exact_mod_cast le_max_left 1 (sL + 1))
  have hgR1 : ContDiff ℝ 1 gRight := hgR.of_le (by exact_mod_cast le_max_left 1 (sR + 1))
  obtain ⟨δ₀, hδ₀_pos, C, hC_pos, hbound⟩ :=
    exists_stencilGlobalWeight_discontinuous_bound R r r₀ hr hr₀_pos h2r₀ x_d hgL1 hgR1 hjump hτ
  obtain ⟨ηL, hηL_pos, hηL_left, _⟩ :=
    exists_punctured_deriv_ne_zero_of_iteratedDeriv_ne_zero hgL x_d hdL
  obtain ⟨ηR, hηR_pos, _, hηR_right⟩ :=
    exists_punctured_deriv_ne_zero_of_iteratedDeriv_ne_zero hgR x_d hdR
  let Δ : ℝ := |gRight x_d - gLeft x_d|
  have hΔ_pos : 0 < Δ := abs_pos.mpr (sub_ne_zero.mpr hjump)
  obtain ⟨ηJL, hηJL_pos, hηJL⟩ := Metric.continuousAt_iff.mp
    (hgL1.continuous.continuousAt (x := x_d)) (Δ / 4) (by positivity)
  obtain ⟨ηJR, hηJR_pos, hηJR⟩ := Metric.continuousAt_iff.mp
    (hgR1.continuous.continuousAt (x := x_d)) (Δ / 4) (by positivity)
  let η : ℝ := min (min ηL ηR) (min (ηJL / 2) (ηJR / 2))
  have hη_pos : 0 < η := by positivity
  let δ : ℝ := min δ₀ (η / ((R : ℝ) + 1))
  have hδ_pos : 0 < δ := lt_min hδ₀_pos (div_pos hη_pos (by positivity))
  refine ⟨δ, hδ_pos, C, hC_pos, ?_⟩
  intro h hh u_h
  have hh_pos : 0 < h := hh.1
  have hRh_lt_η : (R : ℝ) * h < η := by
    have hlt := (lt_div_iff₀ (by positivity : (0 : ℝ) < (R : ℝ) + 1)).mp
      (hh.2.trans_le (min_le_right _ _))
    nlinarith
  have hnode_eq : ∀ j : Fin (R + 1),
      uniformStencilNode R (x_d - τ * h) h j = x_d + ((j : ℝ) - τ) * h := fun j ↦ by
    rw [uniformStencilNode_def]; ring
  have hnode_lt_iff : ∀ j : Fin (R + 1),
      uniformStencilNode R (x_d - τ * h) h j < x_d ↔ (j : ℝ) < τ := fun j ↦ by
    rw [hnode_eq]; exact ⟨fun H ↦ by nlinarith, fun H ↦ by nlinarith⟩
  have hnode_dist : ∀ j : Fin (R + 1),
      |uniformStencilNode R (x_d - τ * h) h j - x_d| < η := fun j ↦ by
    have hj_le : (j : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have hsub : |(j : ℝ) - τ| ≤ (R : ℝ) := abs_le.mpr ⟨by linarith [hτ.2], by linarith [hτ.1]⟩
    rw [hnode_eq, add_sub_cancel_left, abs_mul, abs_of_pos hh_pos]
    exact (mul_le_mul_of_nonneg_right hsub hh_pos.le).trans_lt hRh_lt_η
  have hI_ne : ∀ k : Fin (R - r₀ + 1),
      smoothnessIndicator R r r₀ hr₀ (x_d - τ * h) h u_h k ≠ 0 := fun k hzero ↦ by
    have hconst := (smoothnessIndicator_eq_zero_iff R r r₀ hr₀ _ hh_pos hr hr₀_pos u_h k).mp hzero
      (Fin.last r₀)
    let a := substencilIndex hr₀ k 0
    let b := substencilIndex hr₀ k (Fin.last r₀)
    have hab_lt : a < b := by simp [Fin.lt_def, a, b]; omega
    have hx_lt : uniformStencilNode R (x_d - τ * h) h a <
        uniformStencilNode R (x_d - τ * h) h b :=
      strictMono_uniformStencilNode R _ hh_pos hab_lt
    have ha_dist := abs_lt.mp (hnode_dist a)
    have hb_dist := abs_lt.mp (hnode_dist b)
    by_cases hb_τ : (b : ℝ) < τ
    · have ha_τ : (a : ℝ) < τ := (Nat.cast_lt.mpr hab_lt).trans hb_τ
      have hua : u_h a = gLeft (uniformStencilNode R (x_d - τ * h) h a) :=
        piecewiseJumpProfile_of_lt _ _ ((hnode_lt_iff a).mpr ha_τ)
      have hub : u_h b = gLeft (uniformStencilNode R (x_d - τ * h) h b) :=
        piecewiseJumpProfile_of_lt _ _ ((hnode_lt_iff b).mpr hb_τ)
      have hη_le : η ≤ ηL := (min_le_left _ _).trans (min_le_left _ _)
      exact ne_of_deriv_ne_zero_on_Ioo hgL1.continuous (hgL1.differentiable one_ne_zero)
        hηL_left (by linarith [ha_dist.1, hη_le]) ((hnode_lt_iff b).mpr hb_τ).le hx_lt
        (hua.symm.trans (hconst.symm.trans hub))
    · push Not at hb_τ
      by_cases ha_τ : (a : ℝ) < τ
      · have hua : u_h a = gLeft (uniformStencilNode R (x_d - τ * h) h a) :=
          piecewiseJumpProfile_of_lt _ _ ((hnode_lt_iff a).mpr ha_τ)
        have hub : u_h b = gRight (uniformStencilNode R (x_d - τ * h) h b) :=
          piecewiseJumpProfile_of_ge _ _ (le_of_not_gt fun H ↦
            not_lt_of_ge hb_τ ((hnode_lt_iff b).mp H))
        have hη_leL : η ≤ ηJL / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have hη_leR : η ≤ ηJR / 2 := (min_le_right _ _).trans (min_le_right _ _)
        have hda : dist (uniformStencilNode R (x_d - τ * h) h a) x_d < ηJL := by
          rw [Real.dist_eq]
          exact (hnode_dist a).trans_le (by linarith [hηJL_pos])
        have hdb : dist (uniformStencilNode R (x_d - τ * h) h b) x_d < ηJR := by
          rw [Real.dist_eq]
          exact (hnode_dist b).trans_le (by linarith [hηJR_pos])
        have hLa := hηJL hda; have hRb := hηJR hdb
        rw [Real.dist_eq] at hLa hRb
        let xa := uniformStencilNode R (x_d - τ * h) h a
        let xb := uniformStencilNode R (x_d - τ * h) h b
        have hsep : Δ ≤ |gRight xb - gLeft xa| + |gRight xb - gRight x_d| +
            |gLeft xa - gLeft x_d| := by
          calc Δ = |(gRight xb - gLeft xa) - (gRight xb - gRight x_d) +
                (gLeft xa - gLeft x_d)| := by
                dsimp only [Δ]; congr 1; ring
            _ ≤ |(gRight xb - gLeft xa) - (gRight xb - gRight x_d)| +
                |gLeft xa - gLeft x_d| := abs_add_le _ _
            _ ≤ |gRight xb - gLeft xa| + |gRight xb - gRight x_d| +
                |gLeft xa - gLeft x_d| := by gcongr; exact abs_sub _ _
        have hcancel : gRight xb - gLeft xa = 0 := by
          rw [← hub, ← hua]; exact sub_eq_zero.mpr hconst
        rw [hcancel, abs_zero, zero_add] at hsep
        linarith [hLa, hRb]
      · push Not at ha_τ
        have ha_ge : x_d ≤ uniformStencilNode R (x_d - τ * h) h a :=
          le_of_not_gt fun H ↦ not_lt_of_ge ha_τ ((hnode_lt_iff a).mp H)
        have hua : u_h a = gRight (uniformStencilNode R (x_d - τ * h) h a) :=
          piecewiseJumpProfile_of_ge _ _ ha_ge
        have hub : u_h b = gRight (uniformStencilNode R (x_d - τ * h) h b) :=
          piecewiseJumpProfile_of_ge _ _ (le_of_not_gt fun H ↦
            not_lt_of_ge hb_τ ((hnode_lt_iff b).mp H))
        have hη_le : η ≤ ηR := (min_le_left _ _).trans (min_le_right _ _)
        exact ne_of_deriv_ne_zero_on_Ioo hgR1.continuous (hgR1.differentiable one_ne_zero)
          hηR_right ha_ge (by linarith [hb_dist.2, hη_le]) hx_lt
          (hua.symm.trans (hconst.symm.trans hub))
  exact hbound h ⟨hh_pos, hh.2.trans_le (min_le_left _ _)⟩ hI_ne

/-- Unconditional first-order `O(h)` non-oscillatory fallback theorem for non-flat branches of
arbitrary finite orders `sL, sR : ℕ`. -/
theorem exists_weightedExtrapolation_firstOrder_fallback_of_iteratedDeriv_ne_zero
    (R r r₀ sL sR : ℕ) (hr_pos : 1 ≤ r) (hr : r ≤ R) (hr₀_pos : 1 ≤ r₀) (h2r₀ : 2 * r₀ ≤ R)
    (x_d : ℝ) {gLeft gRight : ℝ → ℝ}
    (hgL : ContDiff ℝ (max 1 (sL + 1) : ℕ) gLeft)
    (hgR : ContDiff ℝ (max 1 (sR + 1) : ℕ) gRight)
    (hdL : iteratedDeriv (sL + 1) gLeft x_d ≠ 0)
    (hdR : iteratedDeriv (sR + 1) gRight x_d ≠ 0)
    (hjump : gRight x_d ≠ gLeft x_d) {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) (R : ℝ))
    {θ : ℝ} (hθ : θ ≤ 0) :
    ∃ δ > 0, ∃ C' > 0, ∀ h ∈ Set.Ioo (0 : ℝ) δ,
      let u_h : Fin (R + 1) → ℝ := fun j ↦
        piecewiseJumpProfile x_d gLeft gRight (uniformStencilNode R (x_d - τ * h) h j)
      |weightedExtrapolation R r r₀ (by omega) (x_d - τ * h) h u_h ((x_d - τ * h) + θ * h) -
          piecewiseJumpProfile x_d gLeft gRight ((x_d - τ * h) + θ * h)| ≤ C' * h := by
  have hgL1 : ContDiff ℝ 1 gLeft := hgL.of_le (by exact_mod_cast le_max_left 1 (sL + 1))
  have hgR1 : ContDiff ℝ 1 gRight := hgR.of_le (by exact_mod_cast le_max_left 1 (sR + 1))
  obtain ⟨δ₁, hδ₁_pos, _, _, hI⟩ :=
    exists_stencilGlobalWeight_discontinuous_bound_of_iteratedDeriv_ne_zero R r r₀ sL sR hr_pos
      hr₀_pos h2r₀ x_d hgL hgR hdL hdR hjump hτ
  obtain ⟨δ₂, hδ₂_pos, C', hC'_pos, hfb⟩ :=
    exists_weightedExtrapolation_firstOrder_fallback R r r₀ hr_pos hr hr₀_pos h2r₀ x_d hgL1 hgR1
      hjump hτ hθ
  refine ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, C', hC'_pos, ?_⟩
  intro h hh u_h
  have hI_pos := (hI h ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩).1
  exact hfb h ⟨hh.1, hh.2.trans_le (min_le_right _ _)⟩ fun k ↦ (hI_pos k).ne'

/-! ### 3. NACA0012 Airfoil Profile, Exterior Fluid Domain, and Cartesian Ghost-Cell Projection -/

/-- Standard symmetric NACA0012 half-thickness profile
`y_t(x) = (3 / 5) * (0.2969 √x - 0.1260 x - 0.3516 x^2 + 0.2843 x^3 - 0.1015 x^4)` (`t = 0.12`). -/
def naca0012HalfThickness (x : ℝ) : ℝ :=
  (3 / 5) * ((2969 / 10000) * Real.sqrt x - (1260 / 10000) * x -
    (3516 / 10000) * x ^ 2 + (2843 / 10000) * x ^ 3 - (1015 / 10000) * x ^ 4)

/-- Definitional formula for `naca0012HalfThickness`. -/
theorem naca0012HalfThickness_def (x : ℝ) :
    naca0012HalfThickness x =
      (3 / 5) * ((2969 / 10000) * Real.sqrt x - (1260 / 10000) * x -
        (3516 / 10000) * x ^ 2 + (2843 / 10000) * x ^ 3 - (1015 / 10000) * x ^ 4) := by
  unfold naca0012HalfThickness; rfl

@[simp, grind =]
theorem naca0012HalfThickness_zero : naca0012HalfThickness 0 = 0 := by
  rw [naca0012HalfThickness_def, Real.sqrt_zero]; ring

/-- Compact NACA0012 solid airfoil body `{P ∈ ℝ^2 | P_0 ∈ [0, 1] ∧ |P_1| ≤ y_t(P_0)}`. -/
def naca0012Body : Set (EuclideanSpace ℝ (Fin 2)) :=
  {P | P 0 ∈ Set.Icc 0 1 ∧ |P 1| ≤ naca0012HalfThickness (P 0)}

/-- Exterior fluid domain `Ω = naca0012Bodyᶜ` surrounding the NACA0012 airfoil. -/
def naca0012Exterior : Set (EuclideanSpace ℝ (Fin 2)) :=
  naca0012Bodyᶜ

theorem naca0012Body_def :
    naca0012Body = {P | P 0 ∈ Set.Icc 0 1 ∧ |P 1| ≤ naca0012HalfThickness (P 0)} := by
  unfold naca0012Body; rfl

theorem naca0012Exterior_def : naca0012Exterior = naca0012Bodyᶜ := by
  unfold naca0012Exterior; rfl

@[grind =]
theorem mem_naca0012Body_iff {P : EuclideanSpace ℝ (Fin 2)} :
    P ∈ naca0012Body ↔ P 0 ∈ Set.Icc 0 1 ∧ |P 1| ≤ naca0012HalfThickness (P 0) := Iff.rfl

@[simp, grind =]
theorem mem_naca0012Exterior_iff {P : EuclideanSpace ℝ (Fin 2)} :
    P ∈ naca0012Exterior ↔ P ∉ naca0012Body := Iff.rfl

/-- `naca0012HalfThickness` is continuous on `ℝ`. -/
theorem continuous_naca0012HalfThickness : Continuous naca0012HalfThickness := by
  rw [funext naca0012HalfThickness_def]
  exact continuous_const.mul (((((Real.continuous_sqrt.const_mul _).sub
    (continuous_id.const_mul _)).sub ((continuous_pow 2).const_mul _)).add
    ((continuous_pow 3).const_mul _)).sub ((continuous_pow 4).const_mul _))

/-- `naca0012Body` is a closed subset of `ℝ^2`. -/
theorem isClosed_naca0012Body : IsClosed naca0012Body := by
  have hc0 : Continuous (fun P : EuclideanSpace ℝ (Fin 2) ↦ P 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun P : EuclideanSpace ℝ (Fin 2) ↦ P 1) := PiLp.continuous_apply 2 _ 1
  exact (isClosed_Icc.preimage hc0).inter
    (isClosed_le (continuous_abs.comp hc1) (continuous_naca0012HalfThickness.comp hc0))

/-- `naca0012Body` is compact in `ℝ^2`. -/
theorem isCompact_naca0012Body : IsCompact naca0012Body := by
  refine IsCompact.of_isClosed_subset (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2)
    isClosed_naca0012Body fun P hP ↦ ?_
  rw [mem_naca0012Body_iff] at hP
  have hx0 : 0 ≤ P 0 := hP.1.1
  have hx1 : P 0 ≤ 1 := hP.1.2
  have hsqrt : Real.sqrt (P 0) ≤ 1 := Real.sqrt_le_one.mpr hx1
  have hx3 : P 0 ^ 3 ≤ 1 := pow_le_one₀ hx0 hx1
  have hx2_nn : 0 ≤ P 0 ^ 2 := sq_nonneg (P 0)
  have hx4_nn : 0 ≤ P 0 ^ 4 := pow_nonneg hx0 4
  have hyt_le : naca0012HalfThickness (P 0) ≤ 1 := by
    rw [naca0012HalfThickness_def]; linarith
  have hy_abs : |P 1| ≤ 1 := hP.2.trans hyt_le
  have hy_sq : P 1 ^ 2 ≤ 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (P 1)]
  have hx_sq : P 0 ^ 2 ≤ 1 := pow_le_one₀ hx0 hx1
  have hnorm_sq : ‖P‖ ^ 2 ≤ 2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; linarith
  rw [Metric.mem_closedBall, dist_zero_right]
  nlinarith [norm_nonneg P]

/-- The exterior fluid domain `naca0012Exterior` is open in `ℝ^2`. -/
theorem isOpen_naca0012Exterior : IsOpen naca0012Exterior :=
  isClosed_naca0012Body.isOpen_compl

/-- `naca0012Body` is nonempty (contains the leading edge `0`). -/
theorem naca0012Body_nonempty : naca0012Body.Nonempty :=
  ⟨0, ⟨⟨le_rfl, zero_le_one⟩, by simp⟩⟩

/-- `naca0012Exterior` is nonempty (contains `(-1, 0)` upstream of the leading edge). -/
theorem naca0012Exterior_nonempty : naca0012Exterior.Nonempty :=
  ⟨!₂[-1, 0], fun h ↦ by have := h.1.1; norm_num at this⟩

/-- The airfoil boundary `frontier naca0012Exterior` is nonempty. -/
theorem frontier_naca0012Exterior_nonempty : (frontier naca0012Exterior).Nonempty :=
  frontier_nonempty_of_nonempty_of_compl_nonempty naca0012Exterior_nonempty
    (by simpa only [naca0012Exterior_def, compl_compl] using naca0012Body_nonempty)

/-- Quarter-chord interior airfoil point `(1 / 4, 0)`. -/
def nacaQuarterChord : EuclideanSpace ℝ (Fin 2) := !₂[(1 / 4 : ℝ), 0]

theorem nacaQuarterChord_def : nacaQuarterChord = !₂[(1 / 4 : ℝ), 0] := by
  unfold nacaQuarterChord; rfl

@[simp, grind =]
theorem nacaQuarterChord_zero : nacaQuarterChord 0 = 1 / 4 := by
  unfold nacaQuarterChord; rfl

@[simp, grind =]
theorem nacaQuarterChord_one : nacaQuarterChord 1 = 0 := by
  unfold nacaQuarterChord; rfl

/-- At the quarter-chord `x = 1 / 4`, `0 < naca0012HalfThickness (1 / 4) < 1 / 2`. -/
theorem naca0012HalfThickness_quarter_bounds :
    0 < naca0012HalfThickness (1 / 4) ∧ naca0012HalfThickness (1 / 4) < 1 / 2 := by
  have hsqrt : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [naca0012HalfThickness_def, hsqrt]
  constructor <;> norm_num

/-- `nacaQuarterChord` lies strictly in the topological interior of `naca0012Body`. -/
theorem nacaQuarterChord_mem_interior_naca0012Body :
    nacaQuarterChord ∈ interior naca0012Body := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) :=
    {P | P 0 ∈ Set.Ioo 0 1 ∧ |P 1| < naca0012HalfThickness (P 0)}
  have hc0 : Continuous (fun P : EuclideanSpace ℝ (Fin 2) ↦ P 0) := PiLp.continuous_apply 2 _ 0
  have hc1 : Continuous (fun P : EuclideanSpace ℝ (Fin 2) ↦ P 1) := PiLp.continuous_apply 2 _ 1
  have hU_open : IsOpen U := (isOpen_Ioo.preimage hc0).inter
    (isOpen_lt (continuous_abs.comp hc1) (continuous_naca0012HalfThickness.comp hc0))
  have hU_sub : U ⊆ naca0012Body := fun P hP ↦ ⟨Set.Ioo_subset_Icc_self hP.1, hP.2.le⟩
  exact mem_interior.mpr ⟨U, hU_sub, hU_open,
    ⟨by simp [nacaQuarterChord_zero]; norm_num,
      by rw [nacaQuarterChord_zero, nacaQuarterChord_one, abs_zero]
         exact naca0012HalfThickness_quarter_bounds.1⟩⟩

/-- `nacaQuarterChord` does not belong to `closure naca0012Exterior`. -/
theorem nacaQuarterChord_not_mem_closure_naca0012Exterior :
    nacaQuarterChord ∉ closure naca0012Exterior := by
  rw [naca0012Exterior_def, closure_compl]
  exact fun h ↦ h nacaQuarterChord_mem_interior_naca0012Body

/-- On the Cartesian grid `(hx, hy) = (1 / 4, 1 / 4)` with WENO5 stencil half-width `k = 3`,
`nacaQuarterChord` is a genuine ghost cell for `naca0012Exterior`. -/
theorem isGhostCell_nacaQuarterChord :
    IsGhostCell 0 0 (1 / 4) (1 / 4) naca0012Exterior 3 nacaQuarterChord := by
  rw [isGhostCell_iff]
  refine ⟨?_, 1, 0, ?_, -2, by norm_num, by norm_num, Or.inl ?_⟩
  · rw [mem_naca0012Exterior_iff, not_not]
    exact interior_subset nacaQuarterChord_mem_interior_naca0012Body
  · ext α; fin_cases α <;> simp [cartesianNode_zero, cartesianNode_one]
  · rw [mem_naca0012Exterior_iff, mem_naca0012Body_iff]
    intro hmem
    have h0 := hmem.1.1
    simp only [cartesianNode_zero] at h0; norm_num at h0

/-- Existence of a closest airfoil boundary point `P₀ ∈ ∂(naca0012Exterior)` to `nacaQuarterChord`
with `P₀ ≠ nacaQuarterChord` and strictly positive interior normal vector length. -/
theorem exists_closestBoundaryPoint_nacaQuarterChord :
    ∃ P₀, IsClosestBoundaryPoint naca0012Exterior nacaQuarterChord P₀ ∧
      P₀ ≠ nacaQuarterChord ∧ 0 < ‖interiorNormalVec nacaQuarterChord P₀‖ := by
  obtain ⟨P₀, hP₀, _⟩ :=
    exists_isClosestBoundaryPoint frontier_naca0012Exterior_nonempty nacaQuarterChord
  exact ⟨P₀, hP₀, hP₀.ne_of_not_mem_closure nacaQuarterChord_not_mem_closure_naca0012Exterior,
    norm_interiorNormalVec_pos hP₀ nacaQuarterChord_not_mem_closure_naca0012Exterior⟩

/-! ### 4. Supersonic Mach-2 2D Euler Flow (`γ = 7 / 5`) and `(R, r, r₀) = (8, 4, 2)` Synthesis -/

/-- Diatomic-air adiabatic exponent `γ = 7 / 5 = 1.4`. -/
def nacaAdiabaticGamma : ℝ := 7 / 5

/-- Uniform supersonic Mach-2 conservative 2D Euler freestream state `(ρ, m, E)` with unit density
`ρ = 1`, horizontal velocity `(2 √(7 / 5), 0)`, and unit pressure `p = 1` (`E = 5 / 2 + 14 / 5`). -/
def machTwoEulerCons : ℝ × EuclideanSpace ℝ (Fin 2) × ℝ :=
  (1, !₂[2 * Real.sqrt (7 / 5), 0], (5 / 2 : ℝ) + 14 / 5)

theorem nacaAdiabaticGamma_def : nacaAdiabaticGamma = 7 / 5 := by
  unfold nacaAdiabaticGamma; rfl

theorem machTwoEulerCons_def :
    machTwoEulerCons = (1, !₂[2 * Real.sqrt (7 / 5), 0], (5 / 2 : ℝ) + 14 / 5) := by
  unfold machTwoEulerCons; rfl

/-- Strict hyperbolicity exponent condition `1 < nacaAdiabaticGamma`. -/
theorem one_lt_nacaAdiabaticGamma : 1 < nacaAdiabaticGamma := by
  rw [nacaAdiabaticGamma_def]; norm_num

private lemma norm_sq_machTwoMomentum : ‖machTwoEulerCons.2.1‖ ^ 2 = 28 / 5 := by
  rw [machTwoEulerCons_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, Real.sq_sqrt (by norm_num :
    (0 : ℝ) ≤ 7 / 5)]
  norm_num

/-- `machTwoEulerCons` belongs to the physically admissible 2D Euler state space
`CompressibleEuler.eulerAdmissibleSet 2`. -/
theorem machTwoEulerCons_mem_eulerAdmissibleSet :
    machTwoEulerCons ∈ CompressibleEuler.eulerAdmissibleSet 2 := by
  rw [CompressibleEuler.mem_eulerAdmissibleSet_iff, norm_sq_machTwoMomentum]
  rw [machTwoEulerCons_def]; norm_num

/-- Polytropic pressure of `machTwoEulerCons` at `γ = 7 / 5` equals `1`. -/
theorem eulerPressureOfCons_machTwoEulerCons :
    CompressibleEuler.eulerPressureOfCons nacaAdiabaticGamma machTwoEulerCons = 1 := by
  rw [CompressibleEuler.eulerPressureOfCons_def, norm_sq_machTwoMomentum,
    nacaAdiabaticGamma_def, machTwoEulerCons_def]
  norm_num

/-- Exact Mach-2 freestream identity `‖v‖^2 = 4 * (γ * p / ρ)` (`M^2 = 4`) for `machTwoEulerCons`.
-/
theorem norm_velocityOfCons_machTwoEulerCons_sq :
    ‖CompressibleEuler.velocityOfCons machTwoEulerCons‖ ^ 2 =
      4 * (nacaAdiabaticGamma *
        CompressibleEuler.eulerPressureOfCons nacaAdiabaticGamma machTwoEulerCons /
        machTwoEulerCons.1) := by
  have hvel : CompressibleEuler.velocityOfCons machTwoEulerCons = machTwoEulerCons.2.1 := by
    rw [CompressibleEuler.velocityOfCons_def, show machTwoEulerCons.1 = 1 from rfl, inv_one,
      one_smul]
  rw [hvel, norm_sq_machTwoMomentum, eulerPressureOfCons_machTwoEulerCons,
    nacaAdiabaticGamma_def, show machTwoEulerCons.1 = 1 from rfl]
  norm_num

/-- The uniform Mach-2 freestream state `machTwoEulerCons` solves the 2D compressible Euler
conservation laws on `naca0012Exterior`. -/
theorem isConservationLawSolution_naca0012Exterior_machTwoEulerCons :
    IsConservationLawSolution naca0012Exterior (CompressibleEuler.eulerFlux nacaAdiabaticGamma)
      (fun _ ↦ machTwoEulerCons) (fun _ _ ↦ machTwoEulerCons) :=
  isConservationLawSolution_eulerFlux_const nacaAdiabaticGamma naca0012Exterior machTwoEulerCons

/-- Concrete `(R, r, r₀) = (8, 4, 2)` reflecting slip-wall ghost-cell velocity operator for 2D
Euler around the NACA0012 airfoil: extrapolates tangential velocity on `(sN₀, hN)` to `sStarN`
without a boundary condition and extrapolates normal velocity on `(0, Δs)` with `v^n(P_0) = 0` to
the signed ghost coordinate `-‖P - P₀‖`. -/
noncomputable def nacaReflectingGhostVel (sN₀ hN sStarN Δs : ℝ)
    (P₀ P : EuclideanSpace ℝ (Fin 2))
    (vN : Fin 9 → EuclideanSpace ℝ (Fin 2))
    (vP : Fin 8 → EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  reflectingGhostVel 8
    (fun w ↦ weightedExtrapolation 8 4 2 (by decide) sN₀ hN w sStarN)
    (fun w ↦ weightedExtrapolation 8 4 2 (by decide) 0 Δs w (-‖P - P₀‖))
    P₀ P vN vP

/-- Definitional formula for `nacaReflectingGhostVel`. -/
theorem nacaReflectingGhostVel_def (sN₀ hN sStarN Δs : ℝ)
    (P₀ P : EuclideanSpace ℝ (Fin 2))
    (vN : Fin 9 → EuclideanSpace ℝ (Fin 2))
    (vP : Fin 8 → EuclideanSpace ℝ (Fin 2)) :
    nacaReflectingGhostVel sN₀ hN sStarN Δs P₀ P vN vP =
      reflectingGhostVel 8
        (fun w ↦ weightedExtrapolation 8 4 2 (by decide) sN₀ hN w sStarN)
        (fun w ↦ weightedExtrapolation 8 4 2 (by decide) 0 Δs w (-‖P - P₀‖))
        P₀ P vN vP := by
  unfold nacaReflectingGhostVel; rfl

/-- Outward-versus-interior normal orientation invariance of `nacaReflectingGhostVel`: swapping
`(P₀, P) ↦ (P, P₀)` leaves the reconstructed ghost velocity identically unchanged. -/
theorem nacaReflectingGhostVel_swap_points (sN₀ hN sStarN Δs : ℝ)
    (P₀ P : EuclideanSpace ℝ (Fin 2))
    (vN : Fin 9 → EuclideanSpace ℝ (Fin 2))
    (vP : Fin 8 → EuclideanSpace ℝ (Fin 2)) :
    nacaReflectingGhostVel sN₀ hN sStarN Δs P P₀ vN vP =
      nacaReflectingGhostVel sN₀ hN sStarN Δs P₀ P vN vP := by
  rw [nacaReflectingGhostVel_def, nacaReflectingGhostVel_def, norm_sub_rev P₀ P]
  exact reflectingGhostVel_swap_points 8
    (fun w ↦ weightedExtrapolation_neg 8 4 2 (by decide) sN₀ hN w sStarN)
    (fun w ↦ weightedExtrapolation_neg 8 4 2 (by decide) 0 Δs w (-‖P - P₀‖))
    P₀ P vN vP

/-- Exact constant wall-tangent flow reproduction and impermeability: for any `P ≠ P₀`, `0 < hN`,
`0 < Δs`, and wall-tangent velocity `v` (`normalVel P₀ P v = 0`), `nacaReflectingGhostVel` recovers
`v` identically on constant stencils, preserving `normalVel = 0`, kinetic energy, and
`CompressibleEuler.eulerAdmissibleSet 2`. -/
theorem nacaReflectingGhostVel_const_tangent {sN₀ hN sStarN Δs : ℝ} (hhN : 0 < hN) (hΔs : 0 < Δs)
    {P₀ P : EuclideanSpace ℝ (Fin 2)} (hne : P ≠ P₀) {v : EuclideanSpace ℝ (Fin 2)}
    (hvn : normalVel P₀ P v = 0) (ρ E : ℝ) :
    let vGhost := nacaReflectingGhostVel sN₀ hN sStarN Δs P₀ P (fun _ ↦ v) (fun _ ↦ v)
    vGhost = v ∧ normalVel P₀ P vGhost = 0 ∧ ‖vGhost‖ = ‖v‖ ∧
      ((ρ, ρ • vGhost, E) ∈ CompressibleEuler.eulerAdmissibleSet 2 ↔
        (ρ, ρ • v, E) ∈ CompressibleEuler.eulerAdmissibleSet 2) := by
  intro vGhost
  have hcons0 : Fin.cons (α := fun _ : Fin 9 ↦ ℝ) (0 : ℝ) (fun _ : Fin 8 ↦ normalVel P₀ P v) =
      fun _ ↦ (0 : ℝ) := by
    ext j; exact Fin.cases rfl (fun _ ↦ hvn) j
  have hvEq : vGhost = v := by
    dsimp only [vGhost]
    rw [nacaReflectingGhostVel_def, reflectingGhostVel_def, hcons0,
      weightedExtrapolation_const 8 4 2 (by decide) (by decide) sN₀ hhN (tangentialVel P₀ P v)
        sStarN,
      weightedExtrapolation_const 8 4 2 (by decide) (by decide) 0 hΔs 0 (-‖P - P₀‖),
      ← hvn, reconstructReflectingVel_components hne v]
  exact ⟨hvEq, hvEq ▸ hvn, congrArg norm hvEq, by rw [hvEq]⟩

/-- Concrete instantiation on the supersonic Mach-2 freestream state `machTwoEulerCons` across any
horizontal wall tangent (`P₀ 0 = P 0`, `P₀ 1 ≠ P 1`): `nacaReflectingGhostVel` reproduces the
Mach-2 velocity vector and preserves `CompressibleEuler.eulerAdmissibleSet 2`. -/
theorem nacaReflectingGhostVel_machTwo_horizontal_wall {sN₀ hN sStarN Δs : ℝ}
    (hhN : 0 < hN) (hΔs : 0 < Δs) {P₀ P : EuclideanSpace ℝ (Fin 2)}
    (hx_eq : P 0 = P₀ 0) (hy_ne : P 1 ≠ P₀ 1) :
    let vMach := CompressibleEuler.velocityOfCons machTwoEulerCons
    let vGhost := nacaReflectingGhostVel sN₀ hN sStarN Δs P₀ P (fun _ ↦ vMach) (fun _ ↦ vMach)
    vGhost = vMach ∧ normalVel P₀ P vGhost = 0 ∧
      (machTwoEulerCons.1, machTwoEulerCons.1 • vGhost, machTwoEulerCons.2.2) ∈
        CompressibleEuler.eulerAdmissibleSet 2 := by
  intro vMach vGhost
  have hne : P ≠ P₀ := fun h ↦ hy_ne (congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) h)
  have hvn : normalVel P₀ P vMach = 0 := by
    have hv : vMach = !₂[2 * Real.sqrt (7 / 5), 0] := by
      dsimp only [vMach]
      rw [CompressibleEuler.velocityOfCons_def, machTwoEulerCons_def]
      simp
    rw [normalVel_def, unitOutwardNormal_def, hv, PiLp.inner_apply, Fin.sum_univ_two]
    simp [hx_eq]
  obtain ⟨hvEq, hvn0, _, hadm⟩ :=
    nacaReflectingGhostVel_const_tangent hhN hΔs hne hvn machTwoEulerCons.1 machTwoEulerCons.2.2
  refine ⟨hvEq, hvn0, hadm.mpr ?_⟩
  have hm : machTwoEulerCons.1 • vMach = machTwoEulerCons.2.1 :=
    CompressibleEuler.smul_velocityOfCons (by rw [machTwoEulerCons_def]; norm_num)
  rw [hm]
  exact machTwoEulerCons_mem_eulerAdmissibleSet

/-- Full Section 2.2 Steps 1–3 + Section 3 `(R, r, r₀) = (8, 4, 2)` Cartesian ghost-cell pipeline
with `weightedExtrapolation 8 4 2 (by decide)`: reproduces every 2D affine field
`u(x) = c₀ + c₁ x₀ + c₂ x₁` identically at the ghost cell `P` in both Dirichlet and outflow
regimes. -/
theorem nacaBoundaryExtrapolation_weighted_affine (xBar yBar : ℝ) {hx hy Δs : ℝ}
    (hhx : 0 < hx) (hhy : 0 < hy) (hΔs : 0 < Δs) {P P₀ : EuclideanSpace ℝ (Fin 2)}
    (hne : P ≠ P₀) (i₀ : ℤ) (j₀ : Fin 9 → ℤ) (c₀ c₁ c₂ : ℝ) :
    let wOp := weightedExtrapolation 8 4 2 (by decide)
    let u : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ c₀ + c₁ * x 0 + c₂ * x 1
    let uGrid : Fin 9 → Fin 9 → ℝ := fun i j ↦
      u (cartesianGridPatchNode 8 xBar yBar hx hy P P₀ i₀ j₀ i j)
    cartesianBoundaryExtrapolation 8 wOp wOp wOp wOp xBar yBar hx hy P P₀ i₀ j₀ Δs
        (some (u P₀)) uGrid = u P ∧
      cartesianBoundaryExtrapolation 8 wOp wOp wOp wOp xBar yBar hx hy P P₀ i₀ j₀ Δs
        none uGrid = u P := by
  have haff : ∀ x₀ h, 0 < h → ∀ a b xStar,
      weightedExtrapolation 8 4 2 (by decide) x₀ h
        (fun j : Fin 9 ↦ a * (x₀ + (j.1 : ℝ) * h) + b) xStar = a * xStar + b := by
    intro x₀ h hh a b xStar
    simp_rw [← uniformStencilNode_def]
    exact weightedExtrapolation_affine_reproduction 8 4 2 (by decide) (by decide) (by decide)
      (by decide) x₀ hh a b xStar
  exact cartesianBoundaryExtrapolation_affine 8 haff haff haff haff xBar yBar hhx hhy hΔs hne
    i₀ j₀ c₀ c₁ c₂

end Papers.arxiv_2501_17590
