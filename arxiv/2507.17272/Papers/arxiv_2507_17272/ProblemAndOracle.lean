module

public import Papers.arxiv_2507_17272.Preliminaries
public import Papers.arxiv_2507_17272.StarConvex

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# The Constrained Optimization Problem, Linear Oracle, and Frank–Wolfe Trajectory

This module formalizes Section 4 (`The optimization problem`) and Algorithm 1 (`Frank--Wolfe (FW)
algorithm`) of R. Díaz Millán, O. P. Ferreira, and J. Ugon, *"Frank–Wolfe algorithm for star-convex
functions"* (`arXiv:2507.17272v1`), in Lean with standard axioms.

Working on subsets `C` of finite-dimensional Euclidean space `EuclideanSpace ℝ (Fin n)`, it
develops:
1. **Constrained optimal value (`Papers.arxiv_2507_17272.optimalValue`)**: the infimum `f* = sInf
(f '' C)`
   and its attainment and lower-bound properties over `Papers.arxiv_2507_17272.globalMinSet` and
   compact
   nonempty feasible domains.
2. **First-order stationary points (`Papers.arxiv_2507_17272.IsStationaryPointOn`)**: the
variational
   inequality `0 ≤ ⟪gradient f xBar, x - xBar⟫_ℝ` for all `x ∈ C`, its necessity at constrained
   global minimizers on convex domains, counterexample to sufficiency without star-convexity, and
   exact equivalence with global optimality under `Papers.arxiv_2507_17272.IsStarConvexFunOn`.
3. **Linear optimization oracle and scalar gap (`Papers.arxiv_2507_17272.IsLinearOracleOn`,
   `Papers.arxiv_2507_17272.canonicalLinearOracle`, `Papers.arxiv_2507_17272.oracleGap`)**:
   linear-subproblem minimizers
   over `C`, canonical Weierstrass existence on nonempty compact domains, oracle-choice
   invariance of `ω(x) = ⟪gradient f x, p x - x⟫_ℝ`, and exact sign-reversed bridge to
   `TauCeti.frankWolfeGap`.
4. **Nonpositivity, continuity, and stationarity characterization of the oracle gap**: nonpositivity
   `ω(x) ≤ 0`, quantitative local Lipschitz continuity of `ω` on bounded domains under
   `Papers.arxiv_2507_17272.HasLipschitzGradOn`, continuity on compact domains, and the stopping-
   criterion
   equivalences `ω(x) = 0 ↔ IsStationaryPointOn C f x` and
   `ω(x) < 0 ↔ ¬ IsStationaryPointOn C f x`.
5. **Frank–Wolfe search direction, step map, trajectory, and star-convex primal-gap certificate**:
   `Papers.arxiv_2507_17272.fwDirection`, `Papers.arxiv_2507_17272.fwStep`,
   `Papers.arxiv_2507_17272.IsFWTrajectoryOn`, inductive
   convex feasibility, positivity of search-direction norm, gradient norm, and set diameter at
   non-stationary iterates, quadratic step upper bound, and the star-convex suboptimality bound
   `0 ≤ f x - optimalValue C f ≤ |oracleGap f p x|`.

## Main declarations

* **Constrained optimal value**: `Papers.arxiv_2507_17272.optimalValue`,
  `Papers.arxiv_2507_17272.optimalValue_def`,
  `Papers.arxiv_2507_17272.optimalValue_eq_of_mem_globalMinSet`,
  `Papers.arxiv_2507_17272.optimalValue_le_of_mem_of_nonempty_globalMinSet`,
  `Papers.arxiv_2507_17272.optimalValue_le_of_isCompact`,
  `Papers.arxiv_2507_17272.exists_mem_globalMinSet_eq_optimalValue`,
  `Papers.arxiv_2507_17272.mem_globalMinSet_iff_eq_optimalValue`.
* **First-order stationarity**: `Papers.arxiv_2507_17272.IsStationaryPointOn`,
  `Papers.arxiv_2507_17272.isStationaryPointOn_def`,
  `Papers.arxiv_2507_17272.isStationaryPointOn_iff`,
  `Papers.arxiv_2507_17272.IsStationaryPointOn.mem`,
  `Papers.arxiv_2507_17272.IsStationaryPointOn.inner_nonneg`,
  `Papers.arxiv_2507_17272.isStationaryPointOn_of_mem_globalMinSet`,
  `Papers.arxiv_2507_17272.isStationaryPointOn_iff_mem_globalMinSet_of_isStarConvexFunOn`,
  `Papers.arxiv_2507_17272.exists_isStationaryPointOn_not_mem_globalMinSet`.
* **Linear optimization oracle and scalar gap**: `Papers.arxiv_2507_17272.IsLinearOracleOn`,
  `Papers.arxiv_2507_17272.isLinearOracleOn_def`,
  `Papers.arxiv_2507_17272.isLinearOracleOn_iff`,
  `Papers.arxiv_2507_17272.IsLinearOracleOn.mem`,
  `Papers.arxiv_2507_17272.IsLinearOracleOn.inner_le`,
  `Papers.arxiv_2507_17272.canonicalLinearOracle`,
  `Papers.arxiv_2507_17272.canonicalLinearOracle_def`,
  `Papers.arxiv_2507_17272.canonicalLinearOracle_spec`,
  `Papers.arxiv_2507_17272.isLinearOracleOn_canonicalLinearOracle`,
  `Papers.arxiv_2507_17272.exists_isLinearOracleOn`,
  `Papers.arxiv_2507_17272.oracleGap`, `Papers.arxiv_2507_17272.oracleGap_def`,
  `Papers.arxiv_2507_17272.oracleGap_apply`,
  `Papers.arxiv_2507_17272.oracleGap_eq_of_isLinearOracleOn`,
  `Papers.arxiv_2507_17272.oracleGap_eq_neg_frankWolfeGap`.
* **Gap regularity and stopping criterion**: `Papers.arxiv_2507_17272.oracleGap_nonpos`,
  `Papers.arxiv_2507_17272.abs_oracleGap_eq_neg`,
  `Papers.arxiv_2507_17272.abs_oracleGap_sub_le`,
  `Papers.arxiv_2507_17272.continuousOn_oracleGap`,
  `Papers.arxiv_2507_17272.oracleGap_nonpos_and_continuousOn`,
  `Papers.arxiv_2507_17272.oracleGap_eq_zero_iff_isStationaryPointOn`,
  `Papers.arxiv_2507_17272.oracleGap_lt_zero_iff_not_isStationaryPointOn`.
* **Frank–Wolfe step, trajectory, and primal-gap bound**: `Papers.arxiv_2507_17272.fwDirection`,
  `Papers.arxiv_2507_17272.fwDirection_def`, `Papers.arxiv_2507_17272.fwDirection_apply`,
  `Papers.arxiv_2507_17272.inner_gradient_fwDirection`, `Papers.arxiv_2507_17272.fwStep`,
  `Papers.arxiv_2507_17272.fwStep_def`,
  `Papers.arxiv_2507_17272.fwStep_apply`, `Papers.arxiv_2507_17272.fwStep_eq_combo`,
  `Papers.arxiv_2507_17272.fwStep_mem_of_convex`,
  `Papers.arxiv_2507_17272.apply_fwStep_le_of_convex`,
  `Papers.arxiv_2507_17272.IsFWTrajectoryOn`, `Papers.arxiv_2507_17272.isFWTrajectoryOn_def`,
  `Papers.arxiv_2507_17272.isFWTrajectoryOn_iff`,
  `Papers.arxiv_2507_17272.IsFWTrajectoryOn.oracle`,
  `Papers.arxiv_2507_17272.IsFWTrajectoryOn.init_mem`,
  `Papers.arxiv_2507_17272.IsFWTrajectoryOn.step_mem_Ioc`,
  `Papers.arxiv_2507_17272.IsFWTrajectoryOn.step_mem_Icc`,
  `Papers.arxiv_2507_17272.IsFWTrajectoryOn.step_pos`,
  `Papers.arxiv_2507_17272.IsFWTrajectoryOn.step_le_one`,
  `Papers.arxiv_2507_17272.IsFWTrajectoryOn.step_eq`,
  `Papers.arxiv_2507_17272.IsFWTrajectoryOn.mem_of_convex`,
  `Papers.arxiv_2507_17272.IsFWTrajectoryOn.isFrankWolfeSeqOn`,
  `Papers.arxiv_2507_17272.fwDirection_ne_zero_of_oracleGap_lt_zero`,
  `Papers.arxiv_2507_17272.norm_fwDirection_pos_of_oracleGap_lt_zero`,
  `Papers.arxiv_2507_17272.norm_gradient_pos_of_oracleGap_lt_zero`,
  `Papers.arxiv_2507_17272.norm_fwDirection_le_diam`,
  `Papers.arxiv_2507_17272.diam_pos_of_oracleGap_lt_zero`,
  `Papers.arxiv_2507_17272.sub_optimalValue_le_abs_oracleGap`.

## Source correspondence

Read against `0.1StarConvex10July2025.tex` (`arXiv:2507.17272v1`):

* `\label{sec;OptProbl}` and `\label{pr:main}` (Section 4, lines 285–305; Weierstrass attainment of
  `f*` makes `C.Nonempty` explicit): `Papers.arxiv_2507_17272.optimalValue`,
  `Papers.arxiv_2507_17272.optimalValue_eq_of_mem_globalMinSet`,
  `Papers.arxiv_2507_17272.optimalValue_le_of_mem_of_nonempty_globalMinSet`,
  `Papers.arxiv_2507_17272.optimalValue_le_of_isCompact`,
  `Papers.arxiv_2507_17272.exists_mem_globalMinSet_eq_optimalValue`,
  `Papers.arxiv_2507_17272.mem_globalMinSet_iff_eq_optimalValue`.
* `\label{eq:oc}` (Section 4, lines 306–310): `Papers.arxiv_2507_17272.IsStationaryPointOn`,
  `Papers.arxiv_2507_17272.isStationaryPointOn_of_mem_globalMinSet`,
  `Papers.arxiv_2507_17272.isStationaryPointOn_iff_mem_globalMinSet_of_isStarConvexFunOn`,
  `Papers.arxiv_2507_17272.exists_isStationaryPointOn_not_mem_globalMinSet`.
* `\label{eq:LO}` and `\label{eq: opsv}` (Section 4, lines 311–315 & Section 5, lines 348–352):
  `Papers.arxiv_2507_17272.IsLinearOracleOn`, `Papers.arxiv_2507_17272.canonicalLinearOracle`,
  `Papers.arxiv_2507_17272.canonicalLinearOracle_spec`,
  `Papers.arxiv_2507_17272.isLinearOracleOn_canonicalLinearOracle`,
  `Papers.arxiv_2507_17272.exists_isLinearOracleOn`,
  `Papers.arxiv_2507_17272.oracleGap`,
  `Papers.arxiv_2507_17272.oracleGap_eq_of_isLinearOracleOn`,
  `Papers.arxiv_2507_17272.oracleGap_eq_neg_frankWolfeGap`.
* `\label{prop:omega}` (Proposition 4.1, lines 317–333, with Section 4's standing compactness
  hypothesis `IsCompact C` explicit for bounded diameter):
  `Papers.arxiv_2507_17272.oracleGap_nonpos`,
  `Papers.arxiv_2507_17272.abs_oracleGap_eq_neg`,
  `Papers.arxiv_2507_17272.abs_oracleGap_sub_le`,
  `Papers.arxiv_2507_17272.continuousOn_oracleGap`,
  `Papers.arxiv_2507_17272.oracleGap_nonpos_and_continuousOn`.
* `\label{dAlg:CondGdfS}` and `\label{eq:iteration}` (Algorithm 1, lines 344–369) together with the
  star-convex primal-gap inequality (Section 5, lines 488–494 & 605–610):
  `Papers.arxiv_2507_17272.oracleGap_eq_zero_iff_isStationaryPointOn`,
  `Papers.arxiv_2507_17272.oracleGap_lt_zero_iff_not_isStationaryPointOn`,
  `Papers.arxiv_2507_17272.fwDirection`,
  `Papers.arxiv_2507_17272.fwStep`, `Papers.arxiv_2507_17272.fwStep_eq_combo`,
  `Papers.arxiv_2507_17272.fwStep_mem_of_convex`,
  `Papers.arxiv_2507_17272.apply_fwStep_le_of_convex`,
  `Papers.arxiv_2507_17272.IsFWTrajectoryOn`,
  `Papers.arxiv_2507_17272.IsFWTrajectoryOn.mem_of_convex`,
  `Papers.arxiv_2507_17272.IsFWTrajectoryOn.isFrankWolfeSeqOn`,
  `Papers.arxiv_2507_17272.fwDirection_ne_zero_of_oracleGap_lt_zero`,
  `Papers.arxiv_2507_17272.norm_fwDirection_pos_of_oracleGap_lt_zero`,
  `Papers.arxiv_2507_17272.norm_gradient_pos_of_oracleGap_lt_zero`,
  `Papers.arxiv_2507_17272.norm_fwDirection_le_diam`,
  `Papers.arxiv_2507_17272.diam_pos_of_oracleGap_lt_zero`,
  `Papers.arxiv_2507_17272.sub_optimalValue_le_abs_oracleGap`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2507_17272

/-! ### Constrained optimal value -/

section OptimalValue

/-- The constrained optimal objective value `f* = sInf (f '' C)` of `f` over a subset `C` of
`EuclideanSpace ℝ (Fin n)`. -/
def optimalValue {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  sInf (f '' C)

/-- Defining formula for `Papers.arxiv_2507_17272.optimalValue`. -/
theorem optimalValue_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    optimalValue C f = sInf (f '' C) :=
  (rfl)

/-- At any constrained global minimizer `xStar ∈ globalMinSet C f`, `optimalValue C f` equals
`f xStar`. -/
theorem optimalValue_eq_of_mem_globalMinSet {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar ∈ globalMinSet C f) :
    optimalValue C f = f xStar := by
  rw [optimalValue_def]
  exact sInf_image_eq_of_mem_globalMinSet hxStar

/-- Whenever `globalMinSet C f` is nonempty, `optimalValue C f` bounds `f x` from below at every
feasible point `x ∈ C`. -/
theorem optimalValue_le_of_mem_of_nonempty_globalMinSet {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hne : (globalMinSet C f).Nonempty) (hx : x ∈ C) :
    optimalValue C f ≤ f x := by
  rw [optimalValue_def]
  exact sInf_image_le_of_mem_of_nonempty_globalMinSet hne hx

/-- On a compact set `C`, a continuous objective `f` on `C` satisfies `optimalValue C f ≤ f x` at
every feasible point `x ∈ C`. -/
theorem optimalValue_le_of_isCompact {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hcomp : IsCompact C) (hx : x ∈ C) (hcont : ContinuousOn f C) :
    optimalValue C f ≤ f x :=
  optimalValue_le_of_mem_of_nonempty_globalMinSet
    (nonempty_globalMinSet_of_isCompact hcomp ⟨x, hx⟩ hcont) hx

/-- **Weierstrass attainment of the constrained optimal value.** Every continuous function `f` on a
nonempty compact subset `C` of `EuclideanSpace ℝ (Fin n)` attains `optimalValue C f` at some global
minimizer `xStar ∈ globalMinSet C f`. -/
theorem exists_mem_globalMinSet_eq_optimalValue {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hcomp : IsCompact C) (hne : C.Nonempty)
    (hcont : ContinuousOn f C) :
    ∃ xStar ∈ globalMinSet C f, f xStar = optimalValue C f := by
  obtain ⟨xStar, hxStar⟩ := nonempty_globalMinSet_of_isCompact hcomp hne hcont
  exact ⟨xStar, hxStar, (optimalValue_eq_of_mem_globalMinSet hxStar).symm⟩

/-- When `globalMinSet C f` is nonempty, a point `x` belongs to `globalMinSet C f` if and only if
`x ∈ C` and `f x = optimalValue C f`. -/
theorem mem_globalMinSet_iff_eq_optimalValue {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hne : (globalMinSet C f).Nonempty) :
    x ∈ globalMinSet C f ↔ x ∈ C ∧ f x = optimalValue C f := by
  rw [optimalValue_def]
  exact mem_globalMinSet_iff_eq_sInf hne

end OptimalValue

/-! ### First-order stationary points -/

section StationaryPoints

/-- A point `xBar` is a *first-order stationary point* of `f` on `C` if `xBar ∈ C` and
`0 ≤ ⟪gradient f xBar, x - xBar⟫_ℝ` for every feasible point `x ∈ C`. -/
def IsStationaryPointOn {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xBar : EuclideanSpace ℝ (Fin n)) : Prop :=
  xBar ∈ C ∧ ∀ x ∈ C, 0 ≤ ⟪gradient f xBar, x - xBar⟫_ℝ

/-- Defining equivalence for `Papers.arxiv_2507_17272.IsStationaryPointOn`. -/
theorem isStationaryPointOn_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (xBar : EuclideanSpace ℝ (Fin n)) :
    IsStationaryPointOn C f xBar ↔
      xBar ∈ C ∧ ∀ x ∈ C, 0 ≤ ⟪gradient f xBar, x - xBar⟫_ℝ :=
  Iff.rfl

/-- Simp and grind characterization of `Papers.arxiv_2507_17272.IsStationaryPointOn`. -/
@[simp, grind =]
theorem isStationaryPointOn_iff {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)} :
    IsStationaryPointOn C f xBar ↔
      xBar ∈ C ∧ ∀ x ∈ C, 0 ≤ ⟪gradient f xBar, x - xBar⟫_ℝ :=
  Iff.rfl

/-- Feasibility `xBar ∈ C` of a first-order stationary point on `C`. -/
theorem IsStationaryPointOn.mem {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar : EuclideanSpace ℝ (Fin n)}
    (h : IsStationaryPointOn C f xBar) : xBar ∈ C :=
  h.1

/-- First-order variational inequality `0 ≤ ⟪gradient f xBar, x - xBar⟫_ℝ` at a stationary point
`xBar` for any `x ∈ C`. -/
theorem IsStationaryPointOn.inner_nonneg {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xBar x : EuclideanSpace ℝ (Fin n)}
    (h : IsStationaryPointOn C f xBar) (hx : x ∈ C) :
    0 ≤ ⟪gradient f xBar, x - xBar⟫_ℝ :=
  h.2 x hx

/-- **First-order necessary optimality condition on convex sets.** For a differentiable function `f`
on `EuclideanSpace ℝ (Fin n)` and a convex feasible set `C`, every constrained global minimizer
`xStar ∈ globalMinSet C f` is a first-order stationary point of `f` on `C`. -/
theorem isStationaryPointOn_of_mem_globalMinSet {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {xStar : EuclideanSpace ℝ (Fin n)}
    (hC : Convex ℝ C) (hf : Differentiable ℝ f) (hxStar : xStar ∈ globalMinSet C f) :
    IsStationaryPointOn C f xStar := by
  have hxStar_mem : xStar ∈ C := globalMinSet_subset hxStar
  refine ⟨hxStar_mem, fun x hx ↦ ?_⟩
  have hline : HasDerivAt (fun t : ℝ ↦ xStar + t • (x - xStar)) (x - xStar) 0 := by
    simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (x - xStar)).const_add xStar
  have hf_at : HasFDerivAt f (fderiv ℝ f xStar) (xStar + (0 : ℝ) • (x - xStar)) := by
    simpa using (hf xStar).hasFDerivAt
  have hderiv : HasDerivAt (fun t : ℝ ↦ f (xStar + t • (x - xStar)))
      ⟪gradient f xStar, x - xStar⟫_ℝ 0 := by
    rw [inner_gradient_left]
    exact hf_at.comp_hasDerivAt 0 hline
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ * (f (xStar + t • (x - xStar)) - f xStar)) (𝓝[>] 0)
      (𝓝 ⟪gradient f xStar, x - xStar⟫_ℝ) := by
    simpa [zero_add, smul_eq_mul] using hderiv.tendsto_slope_zero_right
  refine ge_of_tendsto htend ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  have hseg : xStar + t • (x - xStar) ∈ C :=
    hC.add_smul_sub_mem hxStar_mem hx (Ioc_subset_Icc_self ht)
  exact mul_nonneg (inv_nonneg.2 ht.1.le)
    (sub_nonneg.2 (apply_le_of_mem_globalMinSet hxStar hseg))

/-- **First-order characterization of global minimizers under star-convexity.** For a differentiable
function `f` that is star-convex on `C`, first-order stationarity on `C` is both necessary and
sufficient for membership in `globalMinSet C f`. -/
theorem isStationaryPointOn_iff_mem_globalMinSet_of_isStarConvexFunOn {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xBar : EuclideanSpace ℝ (Fin n)} (hf : Differentiable ℝ f) (hstar : IsStarConvexFunOn C f) :
    IsStationaryPointOn C f xBar ↔ xBar ∈ globalMinSet C f :=
  ⟨fun hstat ↦
    mem_globalMinSet_of_forall_inner_gradient_nonneg hf hstar hstat.mem
      (fun _ hy ↦ hstat.inner_nonneg hy),
    isStationaryPointOn_of_mem_globalMinSet hstar.convex hf⟩

/-- Without star-convexity, first-order stationarity on a nonempty compact convex set does not
imply global optimality: on `Metric.closedBall 0 1` in `EuclideanSpace ℝ (Fin 1)`, the smooth
concave quadratic `z ↦ -⟪e, z⟫_ℝ ^ 2` has `0` as a stationary point that is not a global
minimizer. -/
theorem exists_isStationaryPointOn_not_mem_globalMinSet :
    ∃ (C : Set (EuclideanSpace ℝ (Fin 1))) (f : EuclideanSpace ℝ (Fin 1) → ℝ)
      (xBar : EuclideanSpace ℝ (Fin 1)),
      IsCompact C ∧ Convex ℝ C ∧ Differentiable ℝ f ∧
        IsStationaryPointOn C f xBar ∧ xBar ∉ globalMinSet C f := by
  let e : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he_norm : ‖e‖ = 1 := by simp [e]
  have he_inner : ⟪e, e⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  let C : Set (EuclideanSpace ℝ (Fin 1)) := Metric.closedBall 0 1
  let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ -⟪e, z⟫_ℝ ^ 2
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin 1), HasGradientAt f ((-2 * ⟪e, z⟫_ℝ) • e) z := by
    intro z
    have hg : HasDerivAt (fun s : ℝ ↦ -s ^ 2) (-2 * ⟪e, z⟫_ℝ) ⟪e, z⟫_ℝ := by
      convert (hasDerivAt_pow 2 ⟪e, z⟫_ℝ).neg using 1
      ring
    have hfd := hg.comp_hasFDerivAt z (innerSL ℝ e).hasFDerivAt
    rw [hasGradientAt_iff_hasFDerivAt]
    convert hfd using 1
    · rfl
    · ext w
      rw [InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real]
      rfl
  have h0C : (0 : EuclideanSpace ℝ (Fin 1)) ∈ C := by simp [C]
  have heC : e ∈ C := by simp [C, Metric.mem_closedBall, he_norm]
  refine ⟨C, f, 0, isCompact_closedBall 0 1, convex_closedBall 0 1,
    fun z ↦ (hgrad z).differentiableAt, ⟨h0C, fun x _ ↦ ?_⟩, fun hmin ↦ ?_⟩
  · rw [(hgrad 0).gradient]
    simp
  · have hle := apply_le_of_mem_globalMinSet hmin heC
    simp only [f, inner_zero_right, he_inner] at hle
    norm_num at hle

end StationaryPoints

/-! ### Linear optimization oracle and scalar gap -/

section LinearOracle

/-- A mapping `p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)` is a *linear optimization
oracle* for `f` on `C` if for every feasible point `x ∈ C`, `p x ∈ C` and `p x` minimizes the
linearized objective `u ↦ ⟪gradient f x, u - x⟫_ℝ` over `u ∈ C`. -/
def IsLinearOracleOn {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ x ∈ C, p x ∈ C ∧ ∀ u ∈ C, ⟪gradient f x, p x - x⟫_ℝ ≤ ⟪gradient f x, u - x⟫_ℝ

/-- Defining equivalence for `Papers.arxiv_2507_17272.IsLinearOracleOn`. -/
theorem isLinearOracleOn_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    IsLinearOracleOn C f p ↔
      ∀ x ∈ C, p x ∈ C ∧ ∀ u ∈ C, ⟪gradient f x, p x - x⟫_ℝ ≤ ⟪gradient f x, u - x⟫_ℝ :=
  Iff.rfl

/-- Simp and grind characterization of `Papers.arxiv_2507_17272.IsLinearOracleOn`. -/
@[simp, grind =]
theorem isLinearOracleOn_iff {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} :
    IsLinearOracleOn C f p ↔
      ∀ x ∈ C, p x ∈ C ∧ ∀ u ∈ C, ⟪gradient f x, p x - x⟫_ℝ ≤ ⟪gradient f x, u - x⟫_ℝ :=
  Iff.rfl

/-- Feasibility `p x ∈ C` of a linear optimization oracle output at `x ∈ C`. -/
theorem IsLinearOracleOn.mem {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hp : IsLinearOracleOn C f p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) :
    p x ∈ C :=
  (hp x hx).1

/-- Linear minimization optimality `⟪gradient f x, p x - x⟫_ℝ ≤ ⟪gradient f x, u - x⟫_ℝ` of `p x`
against every `u ∈ C`. -/
theorem IsLinearOracleOn.inner_le {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hp : IsLinearOracleOn C f p) {x u : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) (hu : u ∈ C) :
    ⟪gradient f x, p x - x⟫_ℝ ≤ ⟪gradient f x, u - x⟫_ℝ :=
  (hp x hx).2 u hu

/-- Canonical linear optimization oracle selecting a minimizer of `u ↦ ⟪gradient f x, u - x⟫_ℝ`
over `C` whenever one exists, and returning `x` otherwise. -/
def canonicalLinearOracle {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  @dite _ (∃ y ∈ C, ∀ u ∈ C, ⟪gradient f x, y - x⟫_ℝ ≤ ⟪gradient f x, u - x⟫_ℝ)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ x)

/-- Defining formula for `Papers.arxiv_2507_17272.canonicalLinearOracle`. -/
theorem canonicalLinearOracle_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    canonicalLinearOracle C f x =
      @dite _ (∃ y ∈ C, ∀ u ∈ C, ⟪gradient f x, y - x⟫_ℝ ≤ ⟪gradient f x, u - x⟫_ℝ)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ x) :=
  (rfl)

/-- On a nonempty compact set `C`, `canonicalLinearOracle C f x` belongs to `C` and minimizes
`u ↦ ⟪gradient f x, u - x⟫_ℝ` over `C` for every query point `x`. -/
theorem canonicalLinearOracle_spec {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompact C) (hne : C.Nonempty) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    canonicalLinearOracle C f x ∈ C ∧
      ∀ u ∈ C, ⟪gradient f x, canonicalLinearOracle C f x - x⟫_ℝ ≤ ⟪gradient f x, u - x⟫_ℝ := by
  have hcont : ContinuousOn (fun u ↦ ⟪gradient f x, u - x⟫_ℝ) C :=
    (continuous_const.inner (continuous_id.sub continuous_const)).continuousOn
  obtain ⟨y, hyC, hy_min⟩ := hcomp.exists_isMinOn hne hcont
  have hex : ∃ y ∈ C, ∀ u ∈ C, ⟪gradient f x, y - x⟫_ℝ ≤ ⟪gradient f x, u - x⟫_ℝ :=
    ⟨y, hyC, fun u hu ↦ isMinOn_iff.mp hy_min u hu⟩
  rw [canonicalLinearOracle_def]
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- On a nonempty compact subset `C` of `EuclideanSpace ℝ (Fin n)`,
`Papers.arxiv_2507_17272.canonicalLinearOracle C f` is a valid linear optimization oracle for `f`
on `C`. -/
theorem isLinearOracleOn_canonicalLinearOracle {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompact C) (hne : C.Nonempty) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    IsLinearOracleOn C f (canonicalLinearOracle C f) :=
  fun x _ ↦ canonicalLinearOracle_spec hcomp hne f x

/-- Existence of a linear optimization oracle for `f` on any nonempty compact subset `C` of
`EuclideanSpace ℝ (Fin n)`. -/
theorem exists_isLinearOracleOn {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    (hcomp : IsCompact C) (hne : C.Nonempty) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∃ p, IsLinearOracleOn C f p :=
  ⟨canonicalLinearOracle C f, isLinearOracleOn_canonicalLinearOracle hcomp hne f⟩

/-- The scalar *oracle gap* `ω(x) = ⟪gradient f x, p x - x⟫_ℝ` associated with an objective `f` and
oracle map `p` at `x`. -/
def oracleGap {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ⟪gradient f x, p x - x⟫_ℝ

/-- Defining formula for `Papers.arxiv_2507_17272.oracleGap`. -/
theorem oracleGap_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    oracleGap f p x = ⟪gradient f x, p x - x⟫_ℝ :=
  (rfl)

/-- Evaluation of `Papers.arxiv_2507_17272.oracleGap`. -/
@[simp, grind =]
theorem oracleGap_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    oracleGap f p x = ⟪gradient f x, p x - x⟫_ℝ :=
  (rfl)

/-- **Oracle-choice invariance of the scalar gap.** Any two linear optimization oracles `p₁` and
`p₂` for `f` on `C` induce the same scalar gap `oracleGap f p₁ x = oracleGap f p₂ x` at every
feasible point `x ∈ C`. -/
theorem oracleGap_eq_of_isLinearOracleOn {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p₁ p₂ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hp₁ : IsLinearOracleOn C f p₁) (hp₂ : IsLinearOracleOn C f p₂) (hx : x ∈ C) :
    oracleGap f p₁ x = oracleGap f p₂ x :=
  le_antisymm (hp₁.inner_le hx (hp₂.mem hx)) (hp₂.inner_le hx (hp₁.mem hx))

/-- **Bridge between `Papers.arxiv_2507_17272.oracleGap` and `TauCeti.frankWolfeGap`.** On a
bounded set `C`
for a differentiable function `f` and linear optimization oracle `p`, the negative-convention
scalar gap `oracleGap f p x` equals
`-TauCeti.frankWolfeGap C (fun y ↦ (fderiv ℝ f y).toLinearMap) x` at every `x ∈ C`. -/
theorem oracleGap_eq_neg_frankWolfeGap {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hbdd : Bornology.IsBounded C) (hf : Differentiable ℝ f)
    (hp : IsLinearOracleOn C f p) (hx : x ∈ C) :
    oracleGap f p x = -TauCeti.frankWolfeGap C (fun y ↦ (fderiv ℝ f y).toLinearMap) x := by
  have hbdd_img : BddAbove ((fun s ↦ (fderiv ℝ f x).toLinearMap (x - s)) '' C) :=
    TauCeti.bddAbove_frankWolfe_image_of_isBounded hbdd f x
  have hge : -oracleGap f p x ≤
      TauCeti.frankWolfeGap C (fun y ↦ (fderiv ℝ f y).toLinearMap) x := by
    have hle := TauCeti.le_frankWolfeGap (df := fun y ↦ (fderiv ℝ f y).toLinearMap)
      hbdd_img (hp.mem hx)
    have hfd : (fderiv ℝ f x).toLinearMap (x - p x) = -oracleGap f p x := by
      change fderiv ℝ f x (x - p x) = -oracleGap f p x
      rw [oracleGap_def, (hf x).hasGradientAt.fderiv_apply,
        show x - p x = -(p x - x) by abel, inner_neg_right]
    rwa [hfd] at hle
  have hle : TauCeti.frankWolfeGap C (fun y ↦ (fderiv ℝ f y).toLinearMap) x ≤
      -oracleGap f p x := by
    refine (TauCeti.frankWolfeGap_le_iff (df := fun y ↦ (fderiv ℝ f y).toLinearMap)
      ⟨x, hx⟩ hbdd_img).2 fun s hs ↦ ?_
    change fderiv ℝ f x (x - s) ≤ -oracleGap f p x
    rw [oracleGap_def, (hf x).hasGradientAt.fderiv_apply,
      show x - s = -(s - x) by abel, inner_neg_right]
    linarith [hp.inner_le hx hs]
  linarith

end LinearOracle

/-! ### Nonpositivity, continuity, and stationarity characterization of the oracle gap -/

section OracleGapProperties

/-- The scalar oracle gap `oracleGap f p x` is nonpositive at every feasible point `x ∈ C`. -/
theorem oracleGap_nonpos {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hp : IsLinearOracleOn C f p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) :
    oracleGap f p x ≤ 0 := by
  simpa [oracleGap_def] using hp.inner_le hx hx

/-- Because `oracleGap f p x ≤ 0` on `C`, its absolute value equals `-oracleGap f p x` at every
`x ∈ C`. -/
theorem abs_oracleGap_eq_neg {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hp : IsLinearOracleOn C f p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) :
    |oracleGap f p x| = -oracleGap f p x :=
  abs_of_nonpos (oracleGap_nonpos hp hx)

/-- **Quantitative local Lipschitz bound for the scalar oracle gap.** On a bounded set `C` where `f`
has an `L`-Lipschitz gradient and `p` is a linear optimization oracle, all `x, y ∈ C` satisfy
`|oracleGap f p x - oracleGap f p y| ≤ (L * Metric.diam C + ‖gradient f x‖) * ‖x - y‖`. -/
theorem abs_oracleGap_sub_le {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hbdd : Bornology.IsBounded C) (hL : HasLipschitzGradOn C L f)
    (hp : IsLinearOracleOn C f p) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) (hy : y ∈ C) :
    |oracleGap f p x - oracleGap f p y| ≤
      (L * Metric.diam C + ‖gradient f x‖) * ‖x - y‖ := by
  rw [abs_sub_le_iff]
  constructor
  · have hopt : oracleGap f p x ≤ ⟪gradient f x, p y - x⟫_ℝ := hp.inner_le hx (hp.mem hy)
    have hdecomp : ⟪gradient f x, p y - x⟫_ℝ - oracleGap f p y =
        ⟪gradient f x - gradient f y, p y - y⟫_ℝ + ⟪gradient f x, y - x⟫_ℝ := by
      rw [oracleGap_def, show p y - x = (p y - y) + (y - x) by abel, inner_add_right,
        inner_sub_left]
      ring
    have hpy_diam : ‖p y - y‖ ≤ Metric.diam C := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hbdd (hp.mem hy) hy
    have hterm1 : ⟪gradient f x - gradient f y, p y - y⟫_ℝ ≤
        L * Metric.diam C * ‖x - y‖ := by
      calc
        ⟪gradient f x - gradient f y, p y - y⟫_ℝ
            ≤ ‖gradient f x - gradient f y‖ * ‖p y - y‖ := real_inner_le_norm _ _
        _ ≤ (L * ‖x - y‖) * Metric.diam C :=
            mul_le_mul (hL.norm_gradient_sub_le hx hy) hpy_diam (norm_nonneg _)
              (mul_nonneg hL.pos.le (norm_nonneg _))
        _ = L * Metric.diam C * ‖x - y‖ := by ring
    have hterm2 : ⟪gradient f x, y - x⟫_ℝ ≤ ‖gradient f x‖ * ‖x - y‖ := by
      calc
        ⟪gradient f x, y - x⟫_ℝ ≤ ‖gradient f x‖ * ‖y - x‖ := real_inner_le_norm _ _
        _ = ‖gradient f x‖ * ‖x - y‖ := by rw [norm_sub_rev]
    linarith
  · have hopt : oracleGap f p y ≤ ⟪gradient f y, p x - y⟫_ℝ := hp.inner_le hy (hp.mem hx)
    have hdecomp : ⟪gradient f y, p x - y⟫_ℝ - oracleGap f p x =
        ⟪gradient f y - gradient f x, p x - y⟫_ℝ + ⟪gradient f x, x - y⟫_ℝ := by
      rw [oracleGap_def, show p x - x = (p x - y) + (y - x) by abel, inner_add_right,
        inner_sub_left, show x - y = -(y - x) by abel, inner_neg_right]
      ring
    have hpx_diam : ‖p x - y‖ ≤ Metric.diam C := by
      rw [← dist_eq_norm]
      exact Metric.dist_le_diam_of_mem hbdd (hp.mem hx) hy
    have hgrad_yx : ‖gradient f y - gradient f x‖ ≤ L * ‖x - y‖ := by
      simpa [norm_sub_rev] using hL.norm_gradient_sub_le hy hx
    have hterm1 : ⟪gradient f y - gradient f x, p x - y⟫_ℝ ≤
        L * Metric.diam C * ‖x - y‖ := by
      calc
        ⟪gradient f y - gradient f x, p x - y⟫_ℝ
            ≤ ‖gradient f y - gradient f x‖ * ‖p x - y‖ := real_inner_le_norm _ _
        _ ≤ (L * ‖x - y‖) * Metric.diam C :=
            mul_le_mul hgrad_yx hpx_diam (norm_nonneg _)
              (mul_nonneg hL.pos.le (norm_nonneg _))
        _ = L * Metric.diam C * ‖x - y‖ := by ring
    have hterm2 : ⟪gradient f x, x - y⟫_ℝ ≤ ‖gradient f x‖ * ‖x - y‖ := real_inner_le_norm _ _
    linarith

/-- **Continuity of the scalar oracle gap on compact domains.** If `C` is compact, `f` has an
`L`-Lipschitz gradient on `C`, and `p` is a linear optimization oracle for `f` on `C`, then
`oracleGap f p` is continuous on `C`. -/
theorem continuousOn_oracleGap {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hcomp : IsCompact C) (hL : HasLipschitzGradOn C L f) (hp : IsLinearOracleOn C f p) :
    ContinuousOn (oracleGap f p) C := by
  intro x hx
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set M : ℝ := L * Metric.diam C + ‖gradient f x‖ + 1
  have hM_pos : 0 < M := by
    have hdiam : 0 ≤ Metric.diam C := Metric.diam_nonneg
    have hLpos : 0 < L := hL.pos
    positivity
  refine ⟨ε / M, div_pos hε hM_pos, fun y hyC hy_dist ↦ ?_⟩
  rw [Real.dist_eq, abs_sub_comm]
  have hle := abs_oracleGap_sub_le hcomp.isBounded hL hp hx hyC
  rw [dist_comm, dist_eq_norm] at hy_dist
  calc
    |oracleGap f p x - oracleGap f p y|
        ≤ (L * Metric.diam C + ‖gradient f x‖) * ‖x - y‖ := hle
    _ ≤ M * ‖x - y‖ := mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hy_dist hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- **Combined nonpositivity and continuity of the scalar oracle gap.** On a compact set `C` where
`f` has an `L`-Lipschitz gradient and `p` is a linear optimization oracle, `oracleGap f p` is
nonpositive at every point of `C` and continuous on `C`. -/
theorem oracleGap_nonpos_and_continuousOn {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hcomp : IsCompact C) (hL : HasLipschitzGradOn C L f) (hp : IsLinearOracleOn C f p) :
    (∀ x ∈ C, oracleGap f p x ≤ 0) ∧ ContinuousOn (oracleGap f p) C :=
  ⟨fun _ hx ↦ oracleGap_nonpos hp hx, continuousOn_oracleGap hcomp hL hp⟩

/-- **Zero-gap stopping criterion.** For a linear optimization oracle `p` of `f` on `C` and a
feasible point `x ∈ C`, `oracleGap f p x = 0` holds if and only if `x` is a first-order stationary
point of `f` on `C`. -/
theorem oracleGap_eq_zero_iff_isStationaryPointOn {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hp : IsLinearOracleOn C f p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) :
    oracleGap f p x = 0 ↔ IsStationaryPointOn C f x := by
  refine ⟨fun h0 ↦ ⟨hx, fun u hu ↦ ?_⟩, fun hstat ↦ ?_⟩
  · have hle := hp.inner_le hx hu
    rw [← oracleGap_def, h0] at hle
    exact hle
  · exact le_antisymm (oracleGap_nonpos hp hx) (hstat.inner_nonneg (hp.mem hx))

/-- **Strict-negativity characterization of non-stationary feasible points.** For a linear
optimization oracle `p` of `f` on `C` and `x ∈ C`, `oracleGap f p x < 0` holds if and only if `x` is
not a first-order stationary point of `f` on `C`. -/
theorem oracleGap_lt_zero_iff_not_isStationaryPointOn {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hp : IsLinearOracleOn C f p) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ C) :
    oracleGap f p x < 0 ↔ ¬ IsStationaryPointOn C f x :=
  (oracleGap_nonpos hp hx).lt_iff_ne.trans
    (oracleGap_eq_zero_iff_isStationaryPointOn hp hx).not

end OracleGapProperties

/-! ### Frank–Wolfe search direction, step map, trajectory, and primal-gap bound -/

section FrankWolfeAlgorithm

/-- The Frank–Wolfe search direction `d(x) = p x - x` pointing from `x` to its oracle vertex
`p x`. -/
def fwDirection {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  p x - x

/-- Defining formula for `Papers.arxiv_2507_17272.fwDirection`. -/
theorem fwDirection_def {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    fwDirection p x = p x - x :=
  (rfl)

/-- Evaluation of `Papers.arxiv_2507_17272.fwDirection`. -/
@[simp, grind =]
theorem fwDirection_apply {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    fwDirection p x = p x - x :=
  (rfl)

/-- Pairing `gradient f x` with `fwDirection p x` yields `oracleGap f p x`. -/
theorem inner_gradient_fwDirection {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    ⟪gradient f x, fwDirection p x⟫_ℝ = oracleGap f p x :=
  (rfl)

/-- Single Frank–Wolfe update `x + lam • fwDirection p x` from `x` with step size `lam`. -/
def fwStep {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : EuclideanSpace ℝ (Fin n) :=
  x + lam • fwDirection p x

/-- Defining formula for `Papers.arxiv_2507_17272.fwStep`. -/
theorem fwStep_def {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    fwStep p x lam = x + lam • fwDirection p x :=
  (rfl)

/-- Evaluation of `Papers.arxiv_2507_17272.fwStep`. -/
@[simp, grind =]
theorem fwStep_apply {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    fwStep p x lam = x + lam • fwDirection p x :=
  (rfl)

/-- Convex-combination form `fwStep p x lam = (1 - lam) • x + lam • p x` of a Frank–Wolfe step. -/
theorem fwStep_eq_combo {n : ℕ} (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (lam : ℝ) :
    fwStep p x lam = (1 - lam) • x + lam • p x := by
  rw [fwStep_def, fwDirection_def]
  module

/-- Feasibility preservation of a single Frank–Wolfe step on a convex set `C` for `lam ∈ [0, 1]`. -/
theorem fwStep_mem_of_convex {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (hC : Convex ℝ C) (hp : IsLinearOracleOn C f p) (hx : x ∈ C)
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    fwStep p x lam ∈ C := by
  rw [fwStep_eq_combo]
  exact hC hx (hp.mem hx) (sub_nonneg.2 hlam.2) hlam.1 (sub_add_cancel 1 lam)

/-- **Quadratic upper bound along a Frank–Wolfe step on a convex domain.** When `C` is convex, `f`
has an `L`-Lipschitz gradient on `C`, `p` is a linear optimization oracle, `x ∈ C`, and
`lam ∈ [0, 1]`, one has
`f (fwStep p x lam) ≤ f x - |oracleGap f p x| * lam + L / 2 * ‖fwDirection p x‖ ^ 2 * lam ^ 2`. -/
theorem apply_fwStep_le_of_convex {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {lam : ℝ}
    (hC : Convex ℝ C) (hL : HasLipschitzGradOn C L f) (hp : IsLinearOracleOn C f p)
    (hx : x ∈ C) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    f (fwStep p x lam) ≤
      f x - |oracleGap f p x| * lam + L / 2 * ‖fwDirection p x‖ ^ 2 * lam ^ 2 := by
  have hstep_mem : x + lam • fwDirection p x ∈ C := fwStep_mem_of_convex hC hp hx hlam
  have hdesc := apply_add_smul_le_of_convex hC hL hx hlam hstep_mem
  rw [← fwStep_def, inner_gradient_fwDirection] at hdesc
  rw [abs_oracleGap_eq_neg hp hx]
  linarith

/-- Predicate stating that `(x, lam)` is an infinite *Frank–Wolfe trajectory* on `C` for objective
`f` and oracle `p`: `p` is a linear optimization oracle for `f` on `C`, `x 0 ∈ C`, and at every
iteration `k`, `lam k ∈ (0, 1]` and `x (k + 1) = fwStep p (x k) (lam k)`. -/
def IsFWTrajectoryOn {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (lam : ℕ → ℝ) : Prop :=
  IsLinearOracleOn C f p ∧ x 0 ∈ C ∧
    ∀ k, lam k ∈ Set.Ioc (0 : ℝ) 1 ∧ x (k + 1) = fwStep p (x k) (lam k)

/-- Defining equivalence for `Papers.arxiv_2507_17272.IsFWTrajectoryOn`. -/
theorem isFWTrajectoryOn_def {n : ℕ} (C : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (lam : ℕ → ℝ) :
    IsFWTrajectoryOn C f p x lam ↔
      IsLinearOracleOn C f p ∧ x 0 ∈ C ∧
        ∀ k, lam k ∈ Set.Ioc (0 : ℝ) 1 ∧ x (k + 1) = fwStep p (x k) (lam k) :=
  Iff.rfl

/-- Simp and grind characterization of `Papers.arxiv_2507_17272.IsFWTrajectoryOn`. -/
@[simp, grind =]
theorem isFWTrajectoryOn_iff {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {lam : ℕ → ℝ} :
    IsFWTrajectoryOn C f p x lam ↔
      IsLinearOracleOn C f p ∧ x 0 ∈ C ∧
        ∀ k, lam k ∈ Set.Ioc (0 : ℝ) 1 ∧ x (k + 1) = fwStep p (x k) (lam k) :=
  Iff.rfl

/-- Extracts `IsLinearOracleOn C f p` from `IsFWTrajectoryOn C f p x lam`. -/
theorem IsFWTrajectoryOn.oracle {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {lam : ℕ → ℝ}
    (htraj : IsFWTrajectoryOn C f p x lam) : IsLinearOracleOn C f p :=
  htraj.1

/-- Initial iterate feasibility `x 0 ∈ C` of a Frank–Wolfe trajectory. -/
theorem IsFWTrajectoryOn.init_mem {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {lam : ℕ → ℝ}
    (htraj : IsFWTrajectoryOn C f p x lam) : x 0 ∈ C :=
  htraj.2.1

/-- Step-size interval membership `lam k ∈ (0, 1]` along a Frank–Wolfe trajectory. -/
theorem IsFWTrajectoryOn.step_mem_Ioc {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {lam : ℕ → ℝ}
    (htraj : IsFWTrajectoryOn C f p x lam) (k : ℕ) : lam k ∈ Set.Ioc (0 : ℝ) 1 :=
  (htraj.2.2 k).1

/-- Closed-interval step-size membership `lam k ∈ [0, 1]` along a Frank–Wolfe trajectory. -/
theorem IsFWTrajectoryOn.step_mem_Icc {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {lam : ℕ → ℝ}
    (htraj : IsFWTrajectoryOn C f p x lam) (k : ℕ) : lam k ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Ioc_subset_Icc_self (htraj.step_mem_Ioc k)

/-- Strict positivity `0 < lam k` of every step size along a Frank–Wolfe trajectory. -/
theorem IsFWTrajectoryOn.step_pos {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {lam : ℕ → ℝ}
    (htraj : IsFWTrajectoryOn C f p x lam) (k : ℕ) : 0 < lam k :=
  (htraj.step_mem_Ioc k).1

/-- Upper bound `lam k ≤ 1` on every step size along a Frank–Wolfe trajectory. -/
theorem IsFWTrajectoryOn.step_le_one {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {lam : ℕ → ℝ}
    (htraj : IsFWTrajectoryOn C f p x lam) (k : ℕ) : lam k ≤ 1 :=
  (htraj.step_mem_Ioc k).2

/-- Iteration update equation `x (k + 1) = fwStep p (x k) (lam k)` along a Frank–Wolfe trajectory.
-/
theorem IsFWTrajectoryOn.step_eq {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {lam : ℕ → ℝ}
    (htraj : IsFWTrajectoryOn C f p x lam) (k : ℕ) : x (k + 1) = fwStep p (x k) (lam k) :=
  (htraj.2.2 k).2

/-- **Inductive feasibility of Frank–Wolfe iterates on convex sets.** If `C` is convex and
`IsFWTrajectoryOn C f p x lam`, then `x k ∈ C` for every `k : ℕ`. -/
theorem IsFWTrajectoryOn.mem_of_convex {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {lam : ℕ → ℝ}
    (hC : Convex ℝ C) (htraj : IsFWTrajectoryOn C f p x lam) (k : ℕ) :
    x k ∈ C := by
  induction k with
  | zero => exact htraj.init_mem
  | succ k ih =>
    rw [htraj.step_eq k]
    exact fwStep_mem_of_convex hC htraj.oracle ih (htraj.step_mem_Icc k)

/-- Every diminishing-stepsize `Papers.arxiv_2507_17272.IsFWTrajectoryOn` trajectory on a convex
set `C` for a
differentiable objective `f` forms an exact (`δ = 0`) `TauCeti.IsFrankWolfeSeqOn` conditional-
gradient sequence. -/
theorem IsFWTrajectoryOn.isFrankWolfeSeqOn {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hC : Convex ℝ C) (hf : Differentiable ℝ f)
    (htraj : IsFWTrajectoryOn C f p x TauCeti.frankWolfeStepSize) (Ccurv : ℝ) :
    TauCeti.IsFrankWolfeSeqOn C Ccurv 0 (fun y ↦ (fderiv ℝ f y).toLinearMap) x := by
  rw [TauCeti.isFrankWolfeSeqOn_iff]
  refine ⟨htraj.mem_of_convex hC, fun k ↦ ?_⟩
  have hxk : x k ∈ C := htraj.mem_of_convex hC k
  refine ⟨p (x k), htraj.oracle.mem hxk, ?_, fun z hz ↦ ?_⟩
  · rw [htraj.step_eq k, fwStep_eq_combo]
  · change fderiv ℝ f (x k) (p (x k) - x k) ≤
      fderiv ℝ f (x k) (z - x k) +
        1 / 2 * TauCeti.frankWolfeStepSize k * 0 * Ccurv
    rw [(hf (x k)).hasGradientAt.fderiv_apply, (hf (x k)).hasGradientAt.fderiv_apply]
    linarith [htraj.oracle.inner_le hxk hz]

/-- At any point `x` with strictly negative oracle gap `oracleGap f p x < 0`, the Frank–Wolfe search
direction `fwDirection p x` is nonzero. -/
theorem fwDirection_ne_zero_of_oracleGap_lt_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hgap : oracleGap f p x < 0) :
    fwDirection p x ≠ 0 := by
  intro h0
  rw [oracleGap_def, ← fwDirection_def, h0, inner_zero_right] at hgap
  exact lt_irrefl 0 hgap

/-- At any point `x` with `oracleGap f p x < 0`, the norm `‖fwDirection p x‖` is strictly
positive. -/
theorem norm_fwDirection_pos_of_oracleGap_lt_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hgap : oracleGap f p x < 0) :
    0 < ‖fwDirection p x‖ :=
  norm_pos_iff.2 (fwDirection_ne_zero_of_oracleGap_lt_zero hgap)

/-- At any point `x` with `oracleGap f p x < 0`, the gradient norm `‖gradient f x‖` is strictly
positive. -/
theorem norm_gradient_pos_of_oracleGap_lt_zero {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (hgap : oracleGap f p x < 0) :
    0 < ‖gradient f x‖ := by
  refine norm_pos_iff.2 fun h0 ↦ ?_
  rw [oracleGap_def, h0, inner_zero_left] at hgap
  exact lt_irrefl 0 hgap

/-- On a bounded set `C` with linear optimization oracle `p`, the search-direction norm
`‖fwDirection p x‖` at any `x ∈ C` is bounded above by `Metric.diam C`. -/
theorem norm_fwDirection_le_diam {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hbdd : Bornology.IsBounded C) (hp : IsLinearOracleOn C f p) (hx : x ∈ C) :
    ‖fwDirection p x‖ ≤ Metric.diam C := by
  rw [fwDirection_def, ← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem hbdd (hp.mem hx) hx

/-- If a bounded set `C` contains a feasible point `x ∈ C` with strictly negative oracle gap
`oracleGap f p x < 0`, then `Metric.diam C` is strictly positive. -/
theorem diam_pos_of_oracleGap_lt_zero {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hbdd : Bornology.IsBounded C) (hp : IsLinearOracleOn C f p) (hx : x ∈ C)
    (hgap : oracleGap f p x < 0) :
    0 < Metric.diam C :=
  (norm_fwDirection_pos_of_oracleGap_lt_zero hgap).trans_le
    (norm_fwDirection_le_diam hbdd hp hx)

/-- **Star-convex primal-suboptimality certificate via the scalar oracle gap.** For a differentiable
function `f` that is star-convex on `C` and a linear optimization oracle `p` for `f` on `C`, every
feasible point `x ∈ C` satisfies `0 ≤ f x - optimalValue C f ≤ |oracleGap f p x|`. -/
theorem sub_optimalValue_le_abs_oracleGap {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {p : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)}
    (hf : Differentiable ℝ f) (hstar : IsStarConvexFunOn C f)
    (hp : IsLinearOracleOn C f p) (hx : x ∈ C) :
    0 ≤ f x - optimalValue C f ∧ f x - optimalValue C f ≤ |oracleGap f p x| := by
  obtain ⟨xStar, hxStar⟩ := hstar.globalMinSet_nonempty
  refine ⟨sub_nonneg.2 (optimalValue_le_of_mem_of_nonempty_globalMinSet ⟨xStar, hxStar⟩ hx), ?_⟩
  have hvar := inner_gradient_le_sub_of_isStarConvexFunOn hf hstar hx hxStar
  rw [← optimalValue_def] at hvar
  have hor := hp.inner_le hx (globalMinSet_subset hxStar)
  rw [← oracleGap_def] at hor
  have habs := abs_oracleGap_eq_neg hp hx
  linarith

end FrankWolfeAlgorithm

end Papers.arxiv_2507_17272

end

end
