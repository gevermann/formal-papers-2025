/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Boetius, Abdelrahman Abdelnaby, Ashok
   Kumar, Stefan Leue, Abdalla Swikir, Fares J. Abu-Dakka, "Stable Robot Motions on Manifolds:
   Learning Lyapunov-Constrained Neural Manifold ODEs", arXiv:2510.05707 (v1),
   https://arxiv.org/abs/2510.05707. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.Riemannian.Basic
public import Papers.arxiv_2510_05707.Defs

import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.NormPow
import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace

/-!
# Equilibrium Consistency and Discontinuity Analysis for Stabilized NODEs

This module formalizes Section 4.3 and Figure 3 of Boetius et al., `arXiv:2510.05707v1`, under
standard Lean axioms using canonical `Mathlib` and `TauCeti` carriers.

## Main declarations

* `Papers.arxiv_2510_05707.manekKolterVectorField`: the Manek--Kolter (2019) stabilized vector
  field for an unconstrained base field `g`.
* `Papers.arxiv_2510_05707.gradient_eq_zero_of_le_dist_sq`,
  `Papers.arxiv_2510_05707.mgradient_eq_zero_of_isLocalMin`: vanishing of the Lyapunov gradient
  at the target equilibrium `x_e`.
* `Papers.arxiv_2510_05707.manekKolter_not_equilibrium_of_ne_zero`,
  `Papers.arxiv_2510_05707.manekKolter_not_quasiGloballyStable_of_ne_zero`,
  `Papers.arxiv_2510_05707.manekKolter_euclidean_not_quasiGloballyStable`: equilibrium and
  stability failure when `g(x_e) ≠ 0`.
* `Papers.arxiv_2510_05707.euclideanStabilizedField`,
  `Papers.arxiv_2510_05707.euclideanStabilizedField_eq_stableVectorField`: the concrete Euclidean
  stabilized vector field and its identification with `stableVectorField 𝓘(ℝ, E)`.
* `Papers.arxiv_2510_05707.not_continuousAt_euclideanStabilizedField_normSq`,
  `Papers.arxiv_2510_05707.not_continuousAt_euclideanStabilizedField_norm`,
  `Papers.arxiv_2510_05707.eulerStep_normSq_overshoot_chattering`,
  `Papers.arxiv_2510_05707.eulerStep_norm_overshoot_chattering`: discontinuity at `x_e` and
  explicit Euler sign-flip chattering in `ℝ²` when `g(x_e) ≠ 0`.
* `Papers.arxiv_2510_05707.snmode_euclidean_norm_le`,
  `Papers.arxiv_2510_05707.snmode_continuousAt_equilibrium`: quantitative norm bound and
  continuity restoration at `x_e` when `g(x_e) = 0`.

## Source correspondence

* `root.tex` (`arXiv:2510.05707v1`):
  * Section 4.3 (`root.tex:810-837`):
    `manekKolterVectorField`, `mgradient_eq_zero_of_isLocalMin`,
    `manekKolter_not_equilibrium_of_ne_zero`, `snmode_continuousAt_equilibrium`.
  * Figure 3 (`root.tex:838-857`):
    `not_continuousAt_euclideanStabilizedField_normSq`,
    `not_continuousAt_euclideanStabilizedField_norm`, `eulerStep_normSq_overshoot_chattering`,
    `eulerStep_norm_overshoot_chattering`.
-/

public section

noncomputable section

open Bundle Filter Manifold Metric Set Topology
open scoped InnerProductSpace Manifold

namespace Papers.arxiv_2510_05707

/-! ### 1. Unconstrained Base Fields and Equilibrium Failure -/

section UnconstrainedManifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

variable (I) in
/-- The Manek--Kolter (2019) Lyapunov-projected vector field for an unconstrained base field `g`
(without enforcing `g(x_e) = 0`). -/
def manekKolterVectorField (g : (x : M) → TangentSpace I x) (V : M → ℝ) (α : ℝ)
    (E_sing : Set M) [DecidablePred (· ∈ E_sing)] (x : M) : TangentSpace I x :=
  stableVectorField I g V α E_sing x

/-- Unfolding lemma for `manekKolterVectorField`. -/
theorem manekKolterVectorField_def (g : (x : M) → TangentSpace I x) (V : M → ℝ) (α : ℝ)
    (E_sing : Set M) [DecidablePred (· ∈ E_sing)] :
    manekKolterVectorField I g V α E_sing = stableVectorField I g V α E_sing := by
  funext x
  rw [manekKolterVectorField]

/-- Evaluation lemma for `manekKolterVectorField`. -/
@[simp]
theorem manekKolterVectorField_apply (g : (x : M) → TangentSpace I x) (V : M → ℝ) (α : ℝ)
    (E_sing : Set M) [DecidablePred (· ∈ E_sing)] (x : M) :
    manekKolterVectorField I g V α E_sing x = stableVectorField I g V α E_sing x := by
  rw [manekKolterVectorField]

/-- At an interior point of a manifold, if `V` is differentiable and has a local minimum at `x_e`,
its Riemannian gradient vanishes at `x_e`. -/
theorem mgradient_eq_zero_of_isLocalMin_of_isInteriorPoint {V : M → ℝ} {x_e : M}
    (hx : I.IsInteriorPoint x_e) (hV : MDifferentiableAt I 𝓘(ℝ) V x_e)
    (hmin : IsLocalMin V x_e) :
    TauCeti.Manifold.mgradient I V x_e = 0 := by
  rw [TauCeti.Manifold.mgradient_eq_zero_iff]
  have hm : IsLocalMin V ((extChartAt I x_e).symm (extChartAt I x_e x_e)) := by
    simpa only [extChartAt_to_inv] using hmin
  have hmin_chart : IsLocalMin (V ∘ (extChartAt I x_e).symm) (extChartAt I x_e x_e) :=
    hm.comp_continuous (continuousAt_extChartAt_symm x_e)
  have hfd : fderivWithin ℝ (writtenInExtChartAt I 𝓘(ℝ) x_e V) (range I)
      (extChartAt I x_e x_e) =
      fderiv ℝ (V ∘ (extChartAt I x_e).symm) (extChartAt I x_e x_e) := by
    simpa only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      Function.id_comp] using fderivWithin_of_mem_nhds (range_mem_nhds_isInteriorPoint hx)
  rw [hV.mvfderiv, hfd, hmin_chart.fderiv_eq_zero]
  rfl

/-- On a boundaryless manifold, a differentiable function with a local minimum at `x_e` has
vanishing Riemannian gradient at `x_e`. -/
theorem mgradient_eq_zero_of_isLocalMin [BoundarylessManifold I M] {V : M → ℝ} {x_e : M}
    (hV : MDifferentiableAt I 𝓘(ℝ) V x_e) (hmin : IsLocalMin V x_e) :
    TauCeti.Manifold.mgradient I V x_e = 0 :=
  mgradient_eq_zero_of_isLocalMin_of_isInteriorPoint BoundarylessManifold.isInteriorPoint hV hmin

/-- Wherever `∇ V x_e = 0` and `x_e ∉ E_sing`, the Manek--Kolter field equals `g x_e`. -/
theorem manekKolterVectorField_eq_base_of_mgradient_eq_zero {g : (x : M) → TangentSpace I x}
    {V : M → ℝ} {α : ℝ} {E_sing : Set M} [DecidablePred (· ∈ E_sing)] {x_e : M}
    (hgrad : TauCeti.Manifold.mgradient I V x_e = 0) (hx : x_e ∉ E_sing) :
    manekKolterVectorField I g V α E_sing x_e = g x_e := by
  rw [manekKolterVectorField_apply, stableVectorField_of_notMem hx, hgrad, smul_zero, sub_zero]

end UnconstrainedManifold

section UnconstrainedEuclidean

/-- Any nonnegative function `V` with `V x_e = 0` and `V x ≤ c₂ * ‖x - x_e‖ ^ 2` has zero
Fréchet derivative at `x_e`. -/
theorem hasFDerivAt_zero_of_le_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : E → ℝ} {x_e : E} {c₂ : ℝ} (hV_nonneg : ∀ x, 0 ≤ V x) (hV_zero : V x_e = 0)
    (hV_upper : ∀ x, V x ≤ c₂ * ‖x - x_e‖ ^ 2) :
    HasFDerivAt V (0 : E →L[ℝ] ℝ) x_e := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
  have hden : 0 < |c₂| + 1 := by positivity
  refine Metric.eventually_nhds_iff.mpr ⟨ε / (|c₂| + 1), div_pos hε hden, fun y hy ↦ ?_⟩
  rw [dist_zero_right] at hy
  rw [zero_apply, sub_zero, hV_zero, sub_zero, Real.norm_eq_abs, abs_of_nonneg (hV_nonneg _)]
  have h1 : V (x_e + y) ≤ |c₂| * ‖y‖ ^ 2 := by
    have hup := hV_upper (x_e + y)
    rw [add_sub_cancel_left] at hup
    exact hup.trans (mul_le_mul_of_nonneg_right (le_abs_self c₂) (sq_nonneg _))
  have h2 : |c₂| * ‖y‖ ≤ ε := by
    have hlt : (|c₂| + 1) * ‖y‖ < ε := (lt_div_iff₀' hden).mp hy
    nlinarith [norm_nonneg y]
  calc V (x_e + y) ≤ |c₂| * ‖y‖ ^ 2 := h1
    _ = (|c₂| * ‖y‖) * ‖y‖ := by ring
    _ ≤ ε * ‖y‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg y)

/-- In a finite-dimensional real inner product space, a nonnegative function with `V x_e = 0` and
`V x ≤ c₂ * ‖x - x_e‖ ^ 2` has zero Euclidean gradient at `x_e`. -/
theorem gradient_eq_zero_of_le_dist_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : E → ℝ} {x_e : E} {c₂ : ℝ}
    (hV_nonneg : ∀ x, 0 ≤ V x) (hV_zero : V x_e = 0)
    (hV_upper : ∀ x, V x ≤ c₂ * ‖x - x_e‖ ^ 2) :
    gradient V x_e = 0 := by
  have hgrad : HasGradientAt V (0 : E) x_e := by
    rw [hasGradientAt_iff_hasFDerivAt, map_zero]
    exact hasFDerivAt_zero_of_le_norm_sq hV_nonneg hV_zero hV_upper
  exact hgrad.gradient

/-- Under `riemannianMetricVectorSpace E`, a nonnegative function with `V x_e = 0` and
`V x ≤ c₂ * ‖x - x_e‖ ^ 2` also has vanishing manifold gradient at `x_e`. -/
theorem mgradient_eq_zero_of_le_dist_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {V : E → ℝ} {x_e : E} {c₂ : ℝ}
    (hV_nonneg : ∀ x, 0 ≤ V x) (hV_zero : V x_e = 0)
    (hV_upper : ∀ x, V x ≤ c₂ * ‖x - x_e‖ ^ 2) :
    TauCeti.Manifold.mgradient 𝓘(ℝ, E) V x_e = 0 := by
  rw [TauCeti.Manifold.mgradient_eq_zero_iff, mvfderiv_eq_fderiv,
    (hasFDerivAt_zero_of_le_norm_sq hV_nonneg hV_zero hV_upper).fderiv,
    ContinuousLinearMap.zero_comp]

end UnconstrainedEuclidean

section StabilityFailure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- If `g x_e ≠ 0`, `mgradient I V x_e = 0`, and `x_e ∉ E_sing`, then `x_e` is not an equilibrium
point of `manekKolterVectorField`. -/
theorem manekKolter_not_equilibrium_of_ne_zero {g : (x : M) → TangentSpace I x} {V : M → ℝ}
    {α : ℝ} {E_sing : Set M} [DecidablePred (· ∈ E_sing)] {x_e : M} (hg : g x_e ≠ 0)
    (hgrad : TauCeti.Manifold.mgradient I V x_e = 0) (hx : x_e ∉ E_sing) :
    ¬ IsEquilibriumPoint I (manekKolterVectorField I g V α E_sing) x_e := by
  rw [isEquilibriumPoint_iff, manekKolterVectorField_eq_base_of_mgradient_eq_zero hgrad hx]
  exact hg

/-- Consequently, when `g x_e ≠ 0`, `mgradient I V x_e = 0`, and `x_e ∉ E_sing`,
`manekKolterVectorField` is not quasi-globally stable at `x_e`. -/
theorem manekKolter_not_quasiGloballyStable_of_ne_zero {g : (x : M) → TangentSpace I x}
    {V : M → ℝ} {α : ℝ} {E_sing : Set M} [DecidablePred (· ∈ E_sing)] {x_e : M}
    (hg : g x_e ≠ 0) (hgrad : TauCeti.Manifold.mgradient I V x_e = 0) (hx : x_e ∉ E_sing) :
    ¬ IsQuasiGloballyStable I (manekKolterVectorField I g V α E_sing) x_e := by
  intro hstab
  rcases isQuasiGloballyStable_iff.mp hstab with ⟨_, _, _, hwith⟩
  rw [isQuasiGloballyStableWith_def] at hwith
  exact manekKolter_not_equilibrium_of_ne_zero hg hgrad hx hwith.1

/-- On a boundaryless manifold, if `V` is differentiable and locally minimized at `x_e`,
`x_e ∉ E_sing`, and `g x_e ≠ 0`, then `manekKolterVectorField` fails quasi-global stability. -/
theorem manekKolter_not_quasiGloballyStable_of_isLocalMin [BoundarylessManifold I M]
    {g : (x : M) → TangentSpace I x} {V : M → ℝ} {α : ℝ} {E_sing : Set M}
    [DecidablePred (· ∈ E_sing)] {x_e : M} (hg : g x_e ≠ 0)
    (hV : MDifferentiableAt I 𝓘(ℝ) V x_e) (hmin : IsLocalMin V x_e) (hx : x_e ∉ E_sing) :
    ¬ IsQuasiGloballyStable I (manekKolterVectorField I g V α E_sing) x_e :=
  manekKolter_not_quasiGloballyStable_of_ne_zero hg (mgradient_eq_zero_of_isLocalMin hV hmin) hx

end StabilityFailure

section EuclideanFailure

/-- On a finite-dimensional real inner product space, a nonnegative `V` with `V x_e = 0` and
`V x ≤ c₂ * ‖x - x_e‖ ^ 2` forces `x_e` to fail both `IsEquilibriumPoint` and
`IsQuasiGloballyStable` whenever `x_e ∉ E_sing` and `g x_e ≠ 0`. -/
theorem manekKolter_euclidean_not_quasiGloballyStable {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {g : E → E} {V : E → ℝ} {α : ℝ}
    {E_sing : Set E} [DecidablePred (· ∈ E_sing)] {x_e : E} {c₂ : ℝ} (hg : g x_e ≠ 0)
    (hV_nonneg : ∀ x, 0 ≤ V x) (hV_zero : V x_e = 0)
    (hV_upper : ∀ x, V x ≤ c₂ * ‖x - x_e‖ ^ 2) (hx : x_e ∉ E_sing) :
    let f := manekKolterVectorField 𝓘(ℝ, E)
      (fun y ↦ (NormedSpace.fromTangentSpace (𝕜 := ℝ) y).symm (g y)) V α E_sing
    ¬ IsEquilibriumPoint 𝓘(ℝ, E) f x_e ∧ ¬ IsQuasiGloballyStable 𝓘(ℝ, E) f x_e := by
  intro f
  have hg' : (NormedSpace.fromTangentSpace (𝕜 := ℝ) x_e).symm (g x_e) ≠ 0 := by
    intro h
    exact hg <| by
      rw [← (NormedSpace.fromTangentSpace (𝕜 := ℝ) x_e).apply_symm_apply (g x_e), h, map_zero]
  have hgrad := mgradient_eq_zero_of_le_dist_sq hV_nonneg hV_zero hV_upper
  exact ⟨manekKolter_not_equilibrium_of_ne_zero hg' hgrad hx,
    manekKolter_not_quasiGloballyStable_of_ne_zero hg' hgrad hx⟩

end EuclideanFailure

/-! ### 2. Concrete Euclidean Stabilized Field, Discontinuity, and Euler Chattering -/

section EuclideanStabilized

/-- Concrete Euclidean Lyapunov-stabilized vector field on an inner product space `E`. -/
def euclideanStabilizedField {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (g : E → E) (V : E → ℝ) (α : ℝ) (E_sing : Set E)
    [DecidablePred (· ∈ E_sing)] (x : E) : E :=
  if x ∈ E_sing then 0
  else g x - (max 0 (⟪gradient V x, g x⟫_ℝ + α * V x) / ‖gradient V x‖ ^ 2) • gradient V x

/-- Unfolding lemma for `euclideanStabilizedField`. -/
theorem euclideanStabilizedField_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (g : E → E) (V : E → ℝ) (α : ℝ) (E_sing : Set E)
    [DecidablePred (· ∈ E_sing)] :
    euclideanStabilizedField g V α E_sing = fun x ↦
      if x ∈ E_sing then 0
      else g x -
        (max 0 (⟪gradient V x, g x⟫_ℝ + α * V x) / ‖gradient V x‖ ^ 2) • gradient V x := by
  funext x
  rw [euclideanStabilizedField]

/-- Evaluation of `euclideanStabilizedField` on `E_sing`. -/
@[simp]
theorem euclideanStabilizedField_of_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {g : E → E} {V : E → ℝ} {α : ℝ} {E_sing : Set E}
    [DecidablePred (· ∈ E_sing)] {x : E} (hx : x ∈ E_sing) :
    euclideanStabilizedField g V α E_sing x = 0 := by
  simp [euclideanStabilizedField_def, hx]

/-- Evaluation of `euclideanStabilizedField` off `E_sing`. -/
theorem euclideanStabilizedField_of_notMem {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {g : E → E} {V : E → ℝ} {α : ℝ}
    {E_sing : Set E} [DecidablePred (· ∈ E_sing)] {x : E} (hx : x ∉ E_sing) :
    euclideanStabilizedField g V α E_sing x =
      g x - (max 0 (⟪gradient V x, g x⟫_ℝ + α * V x) / ‖gradient V x‖ ^ 2) • gradient V x := by
  simp [euclideanStabilizedField_def, hx]

/-- On a finite-dimensional real inner product space with its standard Euclidean metric,
`euclideanStabilizedField` agrees pointwise with `stableVectorField 𝓘(ℝ, E)`. -/
theorem euclideanStabilizedField_eq_stableVectorField {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (g : E → E) (V : E → ℝ) (α : ℝ)
    (E_sing : Set E) [DecidablePred (· ∈ E_sing)] (x : E) :
    euclideanStabilizedField g V α E_sing x =
      NormedSpace.fromTangentSpace x
        (stableVectorField 𝓘(ℝ, E)
          (fun y ↦ (NormedSpace.fromTangentSpace y).symm (g y)) V α E_sing x) := by
  by_cases hx : x ∈ E_sing
  · rw [euclideanStabilizedField_of_mem hx, stableVectorField_of_mem hx, map_zero]
  · rw [euclideanStabilizedField_of_notMem hx, stableVectorField_of_notMem hx,
      map_sub, map_smul, lieDeriv_apply]
    have hgrad : TauCeti.Manifold.mgradient 𝓘(ℝ, E) V x = gradient V x :=
      TauCeti.Manifold.mgradient_eq_gradient_of_eq rfl V x
    have hnorm : ‖TauCeti.Manifold.mgradient 𝓘(ℝ, E) V x‖ = ‖gradient V x‖ :=
      TauCeti.Manifold.norm_mgradient_eq_norm_gradient_of_eq rfl V x
    have hinner :
        inner ℝ (TauCeti.Manifold.mgradient 𝓘(ℝ, E) V x)
          ((NormedSpace.fromTangentSpace x).symm (g x)) = ⟪gradient V x, g x⟫_ℝ := by
      rw [TauCeti.Manifold.inner_tangentSpace_vectorSpace,
        ContinuousLinearEquiv.apply_symm_apply, hgrad]
      rfl
    have hgrad_cast :
        NormedSpace.fromTangentSpace x (TauCeti.Manifold.mgradient 𝓘(ℝ, E) V x) =
          gradient V x := by
      rw [hgrad]
      rfl
    rw [hinner, hnorm, hgrad_cast, ContinuousLinearEquiv.apply_symm_apply]

end EuclideanStabilized

section DiscontinuityPlane

private theorem hasGradientAt_norm_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {x_e x : E} (hx : x ≠ x_e) :
    HasGradientAt (fun y : E ↦ ‖y - x_e‖) (‖x - x_e‖⁻¹ • (x - x_e)) x := by
  have h1 := (TauCeti.hasFDerivAt_norm_of_ne (sub_ne_zero.mpr hx)).comp x
    ((hasFDerivAt_id x).sub_const x_e)
  rw [hasGradientAt_iff_hasFDerivAt]
  refine h1.congr_fderiv ?_
  ext v
  simp [InnerProductSpace.toDual_apply_apply]

private theorem gradient_norm_sub {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {x_e x : E} (hx : x ≠ x_e) :
    gradient (fun y : E ↦ ‖y - x_e‖) x = ‖x - x_e‖⁻¹ • (x - x_e) :=
  (hasGradientAt_norm_sub hx).gradient

/-- Along the `+v₀` ray `x_e + t • v₀` (`t > 0`), the Manek--Kolter field for `V(x) = ‖x - x_e‖ ^ 2`
and `g ≡ v₀ ≠ 0` equals `(-(α * t / 2)) • v₀`. -/
theorem euclideanStabilizedField_normSq_posRay (x_e v₀ : EuclideanSpace ℝ (Fin 2))
    (hv₀ : v₀ ≠ 0) {α : ℝ} (hα : 0 ≤ α) {t : ℝ} (ht : 0 < t) :
    euclideanStabilizedField (fun _ ↦ v₀) (fun x ↦ ‖x - x_e‖ ^ 2) α ∅ (x_e + t • v₀) =
      (-(α * t / 2)) • v₀ := by
  have hgrad : (2 : ℝ) • (t • v₀) = (2 * t) • v₀ := smul_smul _ _ _
  rw [euclideanStabilizedField_of_notMem (Set.notMem_empty _), TauCeti.gradient_norm_sq_sub,
    add_sub_cancel_left, hgrad]
  have hv_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  have hinner : ⟪(2 * t) • v₀, v₀⟫_ℝ + α * ‖t • v₀‖ ^ 2 = (2 * t + α * t ^ 2) * ‖v₀‖ ^ 2 := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_of_nonneg ht.le,
      mul_pow]
    ring
  have hnonneg : 0 ≤ (2 * t + α * t ^ 2) * ‖v₀‖ ^ 2 := by positivity
  have hnsq : ‖(2 * t) • v₀‖ ^ 2 = 4 * t ^ 2 * ‖v₀‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    ring
  rw [hinner, max_eq_right hnonneg, hnsq, smul_smul]
  have hcoeff :
      (2 * t + α * t ^ 2) * ‖v₀‖ ^ 2 / (4 * t ^ 2 * ‖v₀‖ ^ 2) * (2 * t) = 1 + α * t / 2 := by
    field_simp [ht.ne', hv_pos.ne']
    ring
  rw [hcoeff, add_smul, one_smul, sub_add_cancel_left, neg_smul]

/-- Along the `+v₀` ray, the Manek--Kolter field for `V(x) = ‖x - x_e‖ ^ 2` tends to `0` as
`t → 0⁺`. -/
theorem tendsto_euclideanStabilizedField_normSq_posRay (x_e v₀ : EuclideanSpace ℝ (Fin 2))
    (hv₀ : v₀ ≠ 0) {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun t : ℝ ↦
        euclideanStabilizedField (fun _ ↦ v₀) (fun x ↦ ‖x - x_e‖ ^ 2) α ∅ (x_e + t • v₀))
      (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ (-(α * t / 2)) • v₀) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ (-(α * t / 2)) • v₀) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (euclideanStabilizedField_normSq_posRay x_e v₀ hv₀ hα ht).symm

/-- Along the `-v₀` ray `x_e - t • v₀` (`0 < t`, `α * t < 2`), the Manek--Kolter field for
`V(x) = ‖x - x_e‖ ^ 2` equals `v₀`. -/
theorem euclideanStabilizedField_normSq_negRay (x_e v₀ : EuclideanSpace ℝ (Fin 2))
    {α : ℝ} {t : ℝ} (ht : 0 < t) (hαt : α * t < 2) :
    euclideanStabilizedField (fun _ ↦ v₀) (fun x ↦ ‖x - x_e‖ ^ 2) α ∅ (x_e - t • v₀) = v₀ := by
  rw [euclideanStabilizedField_of_notMem (Set.notMem_empty _), TauCeti.gradient_norm_sq_sub]
  have hsub : x_e - t • v₀ - x_e = (-t) • v₀ := by rw [sub_sub_cancel_left, neg_smul]
  have hgrad : (2 : ℝ) • ((-t) • v₀) = (2 * -t) • v₀ := smul_smul _ _ _
  rw [hsub, hgrad]
  have hinner : ⟪(2 * -t) • v₀, v₀⟫_ℝ + α * ‖(-t) • v₀‖ ^ 2 = t * (α * t - 2) * ‖v₀‖ ^ 2 := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      abs_neg, abs_of_pos ht, mul_pow]
    ring
  have hnonpos : t * (α * t - 2) * ‖v₀‖ ^ 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos ht.le (sub_neg.mpr hαt).le)
      (sq_nonneg _)
  rw [hinner, max_eq_left hnonpos, zero_div, zero_smul, sub_zero]

/-- For `V(x) = ‖x - x_e‖ ^ 2` and `g ≡ v₀ ≠ 0`, `euclideanStabilizedField` is discontinuous at
`x_e`. -/
theorem not_continuousAt_euclideanStabilizedField_normSq (x_e v₀ : EuclideanSpace ℝ (Fin 2))
    (hv₀ : v₀ ≠ 0) {α : ℝ} (hα : 0 ≤ α) :
    ¬ ContinuousAt
      (euclideanStabilizedField (fun _ ↦ v₀) (fun x ↦ ‖x - x_e‖ ^ 2) α ∅) x_e := by
  intro hcont
  let f := euclideanStabilizedField (fun _ ↦ v₀) (fun x ↦ ‖x - x_e‖ ^ 2) α ∅
  have hray : Tendsto (fun t : ℝ ↦ x_e + t • v₀) (𝓝[>] 0) (𝓝 x_e) := by
    have hc : Continuous (fun t : ℝ ↦ x_e + t • v₀) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hf_zero : f x_e = 0 := tendsto_nhds_unique (hcont.tendsto.comp hray)
    (tendsto_euclideanStabilizedField_normSq_posRay x_e v₀ hv₀ hα)
  have hf_v₀ : f x_e = v₀ := by
    simp [f, euclideanStabilizedField_of_notMem (Set.notMem_empty x_e),
      TauCeti.gradient_norm_sq_sub]
  exact hv₀ (hf_v₀.symm.trans hf_zero)

/-- Along the `+v₀` ray `x_e + t • v₀` (`t > 0`), the Manek--Kolter field for `V(x) = ‖x - x_e‖`
(`E_sing = {x_e}`) equals `(-(α * t)) • v₀`. -/
theorem euclideanStabilizedField_norm_posRay (x_e v₀ : EuclideanSpace ℝ (Fin 2))
    (hv₀ : v₀ ≠ 0) {α : ℝ} (hα : 0 ≤ α) {t : ℝ} (ht : 0 < t) :
    euclideanStabilizedField (fun _ ↦ v₀) (fun x ↦ ‖x - x_e‖) α {x_e} (x_e + t • v₀) =
      (-(α * t)) • v₀ := by
  have hne : x_e + t • v₀ ≠ x_e := by
    intro h
    have ht0 : t • v₀ = 0 := by simpa using congrArg (· - x_e) h
    rcases smul_eq_zero.mp ht0 with ht' | hv0'
    · exact ht.ne' ht'
    · exact hv₀ hv0'
  rw [euclideanStabilizedField_of_notMem hne, gradient_norm_sub hne, add_sub_cancel_left]
  have hv_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  have hnorm_tv : ‖t • v₀‖ = t * ‖v₀‖ := by rw [norm_smul, Real.norm_of_nonneg ht.le]
  have hgrad : ‖t • v₀‖⁻¹ • (t • v₀) = ‖v₀‖⁻¹ • v₀ := by
    rw [hnorm_tv, smul_smul]
    congr 1
    field_simp [ht.ne', hv_pos.ne']
  have hgrad_norm : ‖‖v₀‖⁻¹ • v₀‖ ^ 2 = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne',
      one_pow]
  have hinner : ⟪‖v₀‖⁻¹ • v₀, v₀⟫_ℝ + α * ‖t • v₀‖ = (1 + α * t) * ‖v₀‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm_tv]
    field_simp [hv_pos.ne']
  rw [hgrad, hinner, max_eq_right (by positivity), hgrad_norm, div_one, smul_smul]
  have hmul : (1 + α * t) * ‖v₀‖ * ‖v₀‖⁻¹ = 1 + α * t := by field_simp [hv_pos.ne']
  rw [hmul, add_smul, one_smul, sub_add_cancel_left, neg_smul]

/-- Along the `+v₀` ray, the Manek--Kolter field for `V(x) = ‖x - x_e‖` tends to `0` as
`t → 0⁺`. -/
theorem tendsto_euclideanStabilizedField_norm_posRay (x_e v₀ : EuclideanSpace ℝ (Fin 2))
    (hv₀ : v₀ ≠ 0) {α : ℝ} (hα : 0 ≤ α) :
    Tendsto (fun t : ℝ ↦
        euclideanStabilizedField (fun _ ↦ v₀) (fun x ↦ ‖x - x_e‖) α {x_e} (x_e + t • v₀))
      (𝓝[>] 0) (𝓝 0) := by
  have hlim : Tendsto (fun t : ℝ ↦ (-(α * t)) • v₀) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun t : ℝ ↦ (-(α * t)) • v₀) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (euclideanStabilizedField_norm_posRay x_e v₀ hv₀ hα ht).symm

/-- Along the `-v₀` ray `x_e - t • v₀` (`0 < t`, `α * t < 1`), the Manek--Kolter field for
`V(x) = ‖x - x_e‖` (`E_sing = {x_e}`) equals `v₀`. -/
theorem euclideanStabilizedField_norm_negRay (x_e v₀ : EuclideanSpace ℝ (Fin 2))
    (hv₀ : v₀ ≠ 0) {α : ℝ} {t : ℝ} (ht : 0 < t) (hαt : α * t < 1) :
    euclideanStabilizedField (fun _ ↦ v₀) (fun x ↦ ‖x - x_e‖) α {x_e} (x_e - t • v₀) = v₀ := by
  have hsub : x_e - t • v₀ - x_e = (-t) • v₀ := by rw [sub_sub_cancel_left, neg_smul]
  have hne : x_e - t • v₀ ≠ x_e := by
    intro h
    rcases smul_eq_zero.mp (by rw [← hsub, h, sub_self]) with h1 | h2
    · exact ht.ne' (neg_eq_zero.mp h1)
    · exact hv₀ h2
  rw [euclideanStabilizedField_of_notMem hne, gradient_norm_sub hne, hsub]
  have hv_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  have hnorm_tv : ‖(-t) • v₀‖ = t * ‖v₀‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht]
  have hgrad : ‖(-t) • v₀‖⁻¹ • ((-t) • v₀) = (-‖v₀‖⁻¹) • v₀ := by
    rw [hnorm_tv, smul_smul]
    congr 1
    field_simp [ht.ne', hv_pos.ne']
  have hinner : ⟪(-‖v₀‖⁻¹) • v₀, v₀⟫_ℝ + α * ‖(-t) • v₀‖ = (α * t - 1) * ‖v₀‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hnorm_tv]
    field_simp [hv_pos.ne']
    ring
  have hnonpos : (α * t - 1) * ‖v₀‖ ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hαt.le) hv_pos.le
  rw [hgrad, hinner, max_eq_left hnonpos, zero_div, zero_smul, sub_zero]

/-- For `V(x) = ‖x - x_e‖` with `E_sing = {x_e}` and `g ≡ v₀ ≠ 0`, `euclideanStabilizedField` is
discontinuous at `x_e`. -/
theorem not_continuousAt_euclideanStabilizedField_norm (x_e v₀ : EuclideanSpace ℝ (Fin 2))
    (hv₀ : v₀ ≠ 0) {α : ℝ} (hα : 0 ≤ α) :
    ¬ ContinuousAt
      (euclideanStabilizedField (fun _ ↦ v₀) (fun x ↦ ‖x - x_e‖) α {x_e}) x_e := by
  intro hcont
  let f := euclideanStabilizedField (fun _ ↦ v₀) (fun x ↦ ‖x - x_e‖) α {x_e}
  have hray : Tendsto (fun t : ℝ ↦ x_e - t • v₀) (𝓝[>] 0) (𝓝 x_e) := by
    have hc : Continuous (fun t : ℝ ↦ x_e - t • v₀) := by fun_prop
    simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
  have hf_zero : f x_e = 0 := euclideanStabilizedField_of_mem (Set.mem_singleton x_e)
  have hlim_val : Tendsto (fun t : ℝ ↦ f (x_e - t • v₀)) (𝓝[>] 0) (𝓝 0) :=
    hf_zero ▸ hcont.tendsto.comp hray
  have hlim_v₀ : Tendsto (fun t : ℝ ↦ f (x_e - t • v₀)) (𝓝[>] 0) (𝓝 v₀) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (by positivity : 0 < 1 / (α + 1))] with t ht
    have hαt : α * t < 1 := calc
      α * t ≤ α * (1 / (α + 1)) := mul_le_mul_of_nonneg_left ht.2.le hα
      _ < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]
        linarith
    exact (euclideanStabilizedField_norm_negRay x_e v₀ hv₀ ht.1 hαt).symm
  exact hv₀ (tendsto_nhds_unique hlim_v₀ hlim_val)

/-- One explicit Euler discretization step of step size `η` for a Euclidean vector field `f`. -/
def explicitEulerStep {E : Type*} [Add E] [SMul ℝ E] (f : E → E) (η : ℝ) (x : E) : E :=
  x + η • f x

/-- Unfolding lemma for `explicitEulerStep`. -/
theorem explicitEulerStep_def {E : Type*} [Add E] [SMul ℝ E] (f : E → E) (η : ℝ) :
    explicitEulerStep f η = fun x ↦ x + η • f x := by
  funext x
  rw [explicitEulerStep]

/-- Evaluation lemma for `explicitEulerStep`. -/
@[simp]
theorem explicitEulerStep_apply {E : Type*} [Add E] [SMul ℝ E] (f : E → E) (η : ℝ) (x : E) :
    explicitEulerStep f η x = x + η • f x := by
  rw [explicitEulerStep]

/-- Explicit Euler overshoot and sign-flip chattering for `V(x) = ‖x - x_e‖ ^ 2`: starting at
`x₀ = x_e - δ • v₀` (`0 < δ`, `α * δ < 2`) with step size `η > δ`, the Euler step `x₁` crosses
`x_e` onto the `+v₀` ray, where the field flips sign into `-v₀`. -/
theorem eulerStep_normSq_overshoot_chattering (x_e v₀ : EuclideanSpace ℝ (Fin 2))
    (hv₀ : v₀ ≠ 0) {α δ η : ℝ} (hα : 0 ≤ α) (hδ : 0 < δ) (hαδ : α * δ < 2) (hη : δ < η) :
    let f := euclideanStabilizedField (fun _ ↦ v₀) (fun x ↦ ‖x - x_e‖ ^ 2) α ∅
    let x₀ := x_e - δ • v₀
    let x₁ := explicitEulerStep f η x₀
    f x₀ = v₀ ∧ x₁ = x_e + (η - δ) • v₀ ∧ f x₁ = (-(α * (η - δ) / 2)) • v₀ ∧
      0 < ⟪f x₀, v₀⟫_ℝ ∧ ⟪f x₁, v₀⟫_ℝ ≤ 0 := by
  intro f x₀ x₁
  have hx₀ : f x₀ = v₀ := euclideanStabilizedField_normSq_negRay x_e v₀ hδ hαδ
  have hx₁ : x₁ = x_e + (η - δ) • v₀ := by
    simp only [x₁, explicitEulerStep_apply, hx₀, x₀]
    rw [sub_smul, sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_comm (-(δ • v₀)), ← add_assoc]
  have hfx₁ : f x₁ = (-(α * (η - δ) / 2)) • v₀ :=
    hx₁ ▸ euclideanStabilizedField_normSq_posRay x_e v₀ hv₀ hα (sub_pos.mpr hη)
  have hv_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  refine ⟨hx₀, hx₁, hfx₁, ?_, ?_⟩
  · rw [hx₀, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos hv_pos
  · rw [hfx₁, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hcoeff : -(α * (η - δ) / 2) ≤ 0 := by
      have : 0 ≤ α * (η - δ) / 2 := by positivity
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg hcoeff (sq_nonneg _)

/-- Explicit Euler overshoot and sign-flip chattering for `V(x) = ‖x - x_e‖` (`E_sing = {x_e}`,
Figure 3): starting at `x₀ = x_e - δ • v₀` (`0 < δ`, `α * δ < 1`) with step size `η > δ`, the
Euler step `x₁` crosses `x_e` onto the `+v₀` ray, where the field flips sign into `-v₀`. -/
theorem eulerStep_norm_overshoot_chattering (x_e v₀ : EuclideanSpace ℝ (Fin 2))
    (hv₀ : v₀ ≠ 0) {α δ η : ℝ} (hα : 0 ≤ α) (hδ : 0 < δ) (hαδ : α * δ < 1) (hη : δ < η) :
    let f := euclideanStabilizedField (fun _ ↦ v₀) (fun x ↦ ‖x - x_e‖) α {x_e}
    let x₀ := x_e - δ • v₀
    let x₁ := explicitEulerStep f η x₀
    f x₀ = v₀ ∧ x₁ = x_e + (η - δ) • v₀ ∧ f x₁ = (-(α * (η - δ))) • v₀ ∧
      0 < ⟪f x₀, v₀⟫_ℝ ∧ ⟪f x₁, v₀⟫_ℝ ≤ 0 := by
  intro f x₀ x₁
  have hx₀ : f x₀ = v₀ := euclideanStabilizedField_norm_negRay x_e v₀ hv₀ hδ hαδ
  have hx₁ : x₁ = x_e + (η - δ) • v₀ := by
    simp only [x₁, explicitEulerStep_apply, hx₀, x₀]
    rw [sub_smul, sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_comm (-(δ • v₀)), ← add_assoc]
  have hfx₁ : f x₁ = (-(α * (η - δ))) • v₀ :=
    hx₁ ▸ euclideanStabilizedField_norm_posRay x_e v₀ hv₀ hα (sub_pos.mpr hη)
  have hv_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  refine ⟨hx₀, hx₁, hfx₁, ?_, ?_⟩
  · rw [hx₀, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos hv_pos
  · rw [hfx₁, real_inner_smul_left, real_inner_self_eq_norm_sq]
    have hcoeff : -(α * (η - δ)) ≤ 0 := by
      have : 0 ≤ α * (η - δ) := by positivity
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg hcoeff (sq_nonneg _)

end DiscontinuityPlane

/-! ### 3. Continuity Restoration with sNMODE (`g(x_e) = 0`) -/

section ContinuityRestoration

/-- Quantitative norm bound for sNMODE on `EuclideanSpace ℝ (Fin d)` when `g x_e = 0`,
`0 ≤ V x ≤ c₂ * ‖x - x_e‖ ^ 2`, and `c₃ * ‖x - x_e‖ ≤ ‖∇ V x‖` away from `x_e`. -/
theorem snmode_euclidean_norm_le {d : ℕ} {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ} {E_sing : Set (EuclideanSpace ℝ (Fin d))}
    [DecidablePred (· ∈ E_sing)] {x_e : EuclideanSpace ℝ (Fin d)} {c₂ c₃ : ℝ} (hc₃ : 0 < c₃)
    (hα : 0 ≤ α) (hg_eq : g x_e = 0) (hV_nonneg : ∀ x, 0 ≤ V x)
    (hV_upper : ∀ x, V x ≤ c₂ * ‖x - x_e‖ ^ 2)
    (hV_grad : ∀ x ≠ x_e, c₃ * ‖x - x_e‖ ≤ ‖gradient V x‖)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖euclideanStabilizedField g V α E_sing x‖ ≤ 2 * ‖g x‖ + α * (c₂ / c₃) * ‖x - x_e‖ := by
  by_cases hsing : x ∈ E_sing
  · rw [euclideanStabilizedField_of_mem hsing, norm_zero]
    rcases eq_or_ne x x_e with rfl | hne
    · simp
    · have hc₂ : 0 ≤ c₂ := nonneg_of_mul_nonneg_left ((hV_nonneg x).trans (hV_upper x))
        (sq_pos_of_pos (norm_sub_pos_iff.mpr hne))
      positivity
  · rw [euclideanStabilizedField_of_notMem hsing]
    rcases eq_or_ne x x_e with rfl | hne
    · have hVx : V x = 0 := by
        have hup := hV_upper x
        rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at hup
        exact le_antisymm hup (hV_nonneg x)
      simp [hg_eq, hVx]
    · have hx_pos : 0 < ‖x - x_e‖ := norm_sub_pos_iff.mpr hne
      have hc₂ : 0 ≤ c₂ :=
        nonneg_of_mul_nonneg_left ((hV_nonneg x).trans (hV_upper x)) (sq_pos_of_pos hx_pos)
      set n := ‖gradient V x‖
      have hn_lo : c₃ * ‖x - x_e‖ ≤ n := hV_grad x hne
      have hn_pos : 0 < n := (mul_pos hc₃ hx_pos).trans_le hn_lo
      set s := max 0 (⟪gradient V x, g x⟫_ℝ + α * V x)
      have hs_le : s ≤ n * ‖g x‖ + α * c₂ * ‖x - x_e‖ ^ 2 := by
        refine max_le (by positivity) ?_
        have hcs : ⟪gradient V x, g x⟫_ℝ ≤ n * ‖g x‖ := real_inner_le_norm _ _
        have hV' : α * V x ≤ α * (c₂ * ‖x - x_e‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hV_upper x) hα
        linarith
      have hproj_norm : ‖(s / n ^ 2) • gradient V x‖ = s / n := by
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (le_max_left _ _) (sq_nonneg n))]
        change s / n ^ 2 * n = s / n
        field_simp [hn_pos.ne']
      have hproj_le : s / n ≤ ‖g x‖ + α * (c₂ / c₃) * ‖x - x_e‖ := by
        have h1 : s / n ≤ (n * ‖g x‖ + α * c₂ * ‖x - x_e‖ ^ 2) / n :=
          div_le_div_of_nonneg_right hs_le hn_pos.le
        have h2 : (n * ‖g x‖ + α * c₂ * ‖x - x_e‖ ^ 2) / n =
            ‖g x‖ + α * c₂ * ‖x - x_e‖ ^ 2 / n := by
          field_simp [hn_pos.ne']
        have h3 : α * c₂ * ‖x - x_e‖ ^ 2 / n ≤
            α * c₂ * ‖x - x_e‖ ^ 2 / (c₃ * ‖x - x_e‖) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hc₃ hx_pos) hn_lo
        have h4 : α * c₂ * ‖x - x_e‖ ^ 2 / (c₃ * ‖x - x_e‖) =
            α * (c₂ / c₃) * ‖x - x_e‖ := by
          field_simp [hc₃.ne', hx_pos.ne']
        linarith
      calc ‖g x - (s / n ^ 2) • gradient V x‖
          ≤ ‖g x‖ + ‖(s / n ^ 2) • gradient V x‖ := norm_sub_le _ _
        _ = ‖g x‖ + s / n := by rw [hproj_norm]
        _ ≤ 2 * ‖g x‖ + α * (c₂ / c₃) * ‖x - x_e‖ := by linarith

/-- Continuity restoration for sNMODE: enforcing `g x_e = 0` for a base field continuous at `x_e`
ensures both `f x_e = 0` and continuity of the stabilized field `f` at `x_e`. -/
theorem snmode_continuousAt_equilibrium {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {V : EuclideanSpace ℝ (Fin d) → ℝ} {α : ℝ} {E_sing : Set (EuclideanSpace ℝ (Fin d))}
    [DecidablePred (· ∈ E_sing)] {x_e : EuclideanSpace ℝ (Fin d)} {c₂ c₃ : ℝ} (hc₃ : 0 < c₃)
    (hα : 0 ≤ α) (hg_eq : g x_e = 0) (hg_cont : ContinuousAt g x_e)
    (hV_nonneg : ∀ x, 0 ≤ V x) (hV_upper : ∀ x, V x ≤ c₂ * ‖x - x_e‖ ^ 2)
    (hV_grad : ∀ x ≠ x_e, c₃ * ‖x - x_e‖ ≤ ‖gradient V x‖) :
    euclideanStabilizedField g V α E_sing x_e = 0 ∧
      ContinuousAt (euclideanStabilizedField g V α E_sing) x_e := by
  have hf_zero : euclideanStabilizedField g V α E_sing x_e = 0 :=
    norm_eq_zero.mp (le_antisymm
      (by simpa [hg_eq] using snmode_euclidean_norm_le hc₃ hα hg_eq hV_nonneg hV_upper hV_grad x_e)
      (norm_nonneg _))
  refine ⟨hf_zero, ?_⟩
  rw [ContinuousAt, hf_zero, tendsto_zero_iff_norm_tendsto_zero]
  have hg_norm : Tendsto (fun x ↦ 2 * ‖g x‖) (𝓝 x_e) (𝓝 0) := by
    have ht : ContinuousAt (fun x ↦ 2 * ‖g x‖) x_e :=
      (continuous_norm.continuousAt.comp hg_cont).const_mul 2
    simpa [hg_eq] using ht.tendsto
  have hx_norm : Tendsto (fun x ↦ α * (c₂ / c₃) * ‖x - x_e‖) (𝓝 x_e) (𝓝 0) := by
    have hc : Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ α * (c₂ / c₃) * ‖x - x_e‖) := by
      fun_prop
    simpa using hc.tendsto x_e
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (by simpa using hg_norm.add hx_norm) (fun _ ↦ norm_nonneg _)
    (snmode_euclidean_norm_le hc₃ hα hg_eq hV_nonneg hV_upper hV_grad)

end ContinuityRestoration

end Papers.arxiv_2510_05707
