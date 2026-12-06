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
public import PaperLib.Geometry.Riemannian.WarpedSphereDiameter
public import Papers.arxiv_2510_05707.Defs
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Exponential
public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.IsManifold.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Curve
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.Riemannian.Basic

/-!
# Unit Quaternion Sphere `S^3` and Numerical MODE Solvers

This module formalizes the unit quaternion sphere example (`S^3`) and the three numerical
manifold ODE (MODE) solvers (Tangent Space, Exp-Step, and Dynamic-Chart) from Boetius et al.,
`arXiv:2510.05707v1`, under standard Lean axioms using canonical `Mathlib`, `TauCeti`, and
`PaperLib` carriers.

## Main declarations

* **Section 3.1 Example 1 (`S^3`)**:
  `Papers.arxiv_2510_05707.Sphere3`, `sphere3_exp_zero`, `sphere3_exp_eq`,
  `sphere3_ambientTangentProj_eq`, `sphere3_mgradient_eq`, `sphere3_lieDeriv_eq`,
  `sphere3_geodesicDist_eq_arccos`.
* **Section 3.3 Numerical MODE solvers**:
  `tsVectorField`, `tsTrajectoryWith`, `tsEulerStep`, `tsTrajectory`, `tsVectorField_zero_of_eq`,
  `tsTrajectory_zero`, `expStepWith`, `expTrajectoryWith`, `expEulerStep`, `expStepEuler`,
  `expEulerTrajectory`, `dcChartVectorField`, `hasDerivAt_chart_comp_of_isMIntegralCurveAt`.

## Source correspondence

* `root.tex` (`arXiv:2510.05707v1`):
  * Section 3.1 (Example 1): `Sphere3` geometry, exponential map, and Lie derivative.
  * Section 3.3 & Section 5: TS, Exp, and DC numerical MODE solvers (both arbitrary one-step
    solvers and the Section 5 forward-Euler specialization).

## Formalization notes

* See `Papers/arxiv_2510_05707/README.md` (`## Formalization Notes`, item 4) for the general
  solver-parameterized TS/Exp-step trajectories, forward-Euler specialization (`root.tex:926`),
  and minor Exp-step interval/notation normalization (`root.tex:440, 451`).
-/

public section

noncomputable section

open Bundle Manifold Metric Set Topology
open scoped ContDiff InnerProductSpace Manifold NNReal TauCeti

namespace Papers.arxiv_2510_05707


section Sphere3Geometry

scoped instance instFactFinrankEuclideanSpaceFin4 :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-- The unit quaternion manifold `S^3 = {x ∈ ℝ^4 | ‖x‖₂ = 1}` equipped with the round
Riemannian metric induced from `EuclideanSpace ℝ (Fin 4)`. -/
abbrev Sphere3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The tangent space of `Sphere3` at any point has dimension `3`. -/
theorem sphere3_finrank_tangentSpace (p : Sphere3) :
    Module.finrank ℝ (TangentSpace (𝓡 3) p) = 3 := by
  rw [TauCeti.finrank_tangentSpace, finrank_euclideanSpace_fin]

/-- The Riemannian exponential map on `S^3` at `0` returns the base point `p`. -/
theorem sphere3_exp_zero (p : Sphere3) :
    TauCeti.Manifold.riemannianExp (𝓡 3) Sphere3 p 0 = p :=
  TauCeti.Manifold.riemannianExp_zero p

/-- The Riemannian exponential map on `S^3` in ambient `ℝ^4` coordinates:
`exp_p(u) = cos ‖u‖ • p + sin ‖u‖ • (‖u‖⁻¹ • dι_p(u))` (reducing to `p` at `u = 0`). -/
theorem sphere3_exp_eq (p : Sphere3) (u : TangentSpace (𝓡 3) p) :
    ((TauCeti.Manifold.riemannianExp (𝓡 3) Sphere3 p u : Sphere3) :
        EuclideanSpace ℝ (Fin 4)) =
      Real.cos ‖u‖ • (p : EuclideanSpace ℝ (Fin 4)) +
        Real.sin ‖u‖ • (‖u‖⁻¹ •
          mvfderiv (𝓡 3) ((↑) : Sphere3 → EuclideanSpace ℝ (Fin 4)) p u) := by
  rw [TauCeti.coe_riemannianExp_sphere, div_eq_mul_inv, mul_smul]

/-- Ambient orthogonal projection onto the tangent space of `S^3` at `x`:
`dι_x (projt_x(w)) = w - ⟪w, x⟫ • x`. -/
theorem sphere3_ambientTangentProj_eq (x : Sphere3) (w : EuclideanSpace ℝ (Fin 4)) :
    mvfderiv (𝓡 3) ((↑) : Sphere3 → EuclideanSpace ℝ (Fin 4)) x
        (ambientTangentProj (𝓡 3) ((↑) : Sphere3 → EuclideanSpace ℝ (Fin 4))
          (fun y ↦ injective_mvfderiv_subtypeVal_sphere y) x w) =
      w - ⟪w, (x : EuclideanSpace ℝ (Fin 4))⟫_ℝ • (x : EuclideanSpace ℝ (Fin 4)) := by
  rw [mvfderiv_ambientTangentProj]
  let T : TangentSpace (𝓡 3) x →ₗ[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (mvfderiv (𝓡 3) ((↑) : Sphere3 → EuclideanSpace ℝ (Fin 4)) x).toLinearMap
  let U : Submodule ℝ (EuclideanSpace ℝ (Fin 4)) := LinearMap.range T
  have hU : U = (ℝ ∙ (x : EuclideanSpace ℝ (Fin 4)))ᗮ := by
    change (mvfderiv (𝓡 3) ((↑) : Sphere3 → EuclideanSpace ℝ (Fin 4)) x).range = _
    exact range_mvfderiv_subtypeVal x
  have hnorm : ‖(x : EuclideanSpace ℝ (Fin 4))‖ = 1 :=
    mem_sphere_zero_iff_norm.mp x.2
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero (K := U) ?_ ?_
  · rw [hU, Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
      inner_smul_right, real_inner_self_eq_norm_sq, hnorm, one_pow, mul_one,
      real_inner_comm, sub_self]
  · intro z hz
    rw [hU, Submodule.mem_orthogonal_singleton_iff_inner_right] at hz
    have hsub : w - (w - ⟪w, (x : EuclideanSpace ℝ (Fin 4))⟫_ℝ •
        (x : EuclideanSpace ℝ (Fin 4))) =
        ⟪w, (x : EuclideanSpace ℝ (Fin 4))⟫_ℝ • (x : EuclideanSpace ℝ (Fin 4)) := by
      abel
    rw [hsub, real_inner_smul_left, hz, mul_zero]

/-- The Riemannian gradient on `S^3` of a scalar function `F_amb ∘ Subtype.val` equals the
ambient tangent projection of `gradient F_amb`. -/
theorem sphere3_mgradient_eq_ambientTangentProj {F_amb : EuclideanSpace ℝ (Fin 4) → ℝ}
    {x : Sphere3} (hF : DifferentiableAt ℝ F_amb (x : EuclideanSpace ℝ (Fin 4))) :
    TauCeti.Manifold.mgradient (𝓡 3)
        (F_amb ∘ ((↑) : Sphere3 → EuclideanSpace ℝ (Fin 4))) x =
      ambientTangentProj (𝓡 3) ((↑) : Sphere3 → EuclideanSpace ℝ (Fin 4))
        (fun y ↦ injective_mvfderiv_subtypeVal_sphere y) x
        (gradient F_amb (x : EuclideanSpace ℝ (Fin 4))) := by
  symm
  rw [TauCeti.Manifold.eq_mgradient_iff]
  intro v
  rw [inner_ambientTangentProj (fun y u ↦ (TauCeti.norm_tangentSpace_sphere y u).symm)]
  rw [inner_gradient_left]
  have hcoe : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
      ((↑) : Sphere3 → EuclideanSpace ℝ (Fin 4)) x :=
    (contMDiff_coe_sphere x).mdifferentiableAt one_ne_zero
  rw [TauCeti.mvfderiv_comp_apply_of_differentiableAt hF hcoe v]

/-- In ambient `ℝ^4` coordinates, the Riemannian gradient of `F_amb ∘ Subtype.val` on `S^3` is
`∇F_amb(x) - ⟪∇F_amb(x), x⟫ • x`. -/
theorem sphere3_mgradient_eq {F_amb : EuclideanSpace ℝ (Fin 4) → ℝ} {x : Sphere3}
    (hF : DifferentiableAt ℝ F_amb (x : EuclideanSpace ℝ (Fin 4))) :
    mvfderiv (𝓡 3) ((↑) : Sphere3 → EuclideanSpace ℝ (Fin 4)) x
        (TauCeti.Manifold.mgradient (𝓡 3)
          (F_amb ∘ ((↑) : Sphere3 → EuclideanSpace ℝ (Fin 4))) x) =
      gradient F_amb (x : EuclideanSpace ℝ (Fin 4)) -
        ⟪gradient F_amb (x : EuclideanSpace ℝ (Fin 4)),
          (x : EuclideanSpace ℝ (Fin 4))⟫_ℝ • (x : EuclideanSpace ℝ (Fin 4)) := by
  rw [sphere3_mgradient_eq_ambientTangentProj hF, sphere3_ambientTangentProj_eq]

/-- Lie derivative formula on `S^3` in ambient `ℝ^4` coordinates:
`L_f(F_amb ∘ Subtype.val)(x) = ⟪∇F_amb(x) - ⟪∇F_amb(x), x⟫ • x, dι_x(f x)⟫`. -/
theorem sphere3_lieDeriv_eq (f : (x : Sphere3) → TangentSpace (𝓡 3) x)
    {F_amb : EuclideanSpace ℝ (Fin 4) → ℝ} {x : Sphere3}
    (hF : DifferentiableAt ℝ F_amb (x : EuclideanSpace ℝ (Fin 4))) :
    lieDeriv (𝓡 3) f (F_amb ∘ ((↑) : Sphere3 → EuclideanSpace ℝ (Fin 4))) x =
      ⟪gradient F_amb (x : EuclideanSpace ℝ (Fin 4)) -
          ⟪gradient F_amb (x : EuclideanSpace ℝ (Fin 4)),
            (x : EuclideanSpace ℝ (Fin 4))⟫_ℝ • (x : EuclideanSpace ℝ (Fin 4)),
        mvfderiv (𝓡 3) ((↑) : Sphere3 → EuclideanSpace ℝ (Fin 4)) x (f x)⟫_ℝ := by
  rw [lieDeriv_apply, TauCeti.inner_tangentSpace_sphere, sphere3_mgradient_eq hF]

/-- Intrinsic Riemannian geodesic distance on `S^3` equals `arccos ⟪x, y⟫`. -/
theorem sphere3_geodesicDist_eq_arccos (x y : Sphere3) :
    (Manifold.riemannianEDist (𝓡 3) x y).toReal =
      Real.arccos ⟪(x : EuclideanSpace ℝ (Fin 4)), (y : EuclideanSpace ℝ (Fin 4))⟫_ℝ := by
  rw [TauCeti.Manifold.riemannianEDist_sphere_eq_arccos (by omega)]
  exact ENNReal.toReal_ofReal (Real.arccos_nonneg _)

end Sphere3Geometry

/-! ### 2. Numerical MODE Solvers: TS, Exp-Step, and Dynamic-Chart (Section 3.3) -/

section NumericalSolvers

section TangentSpaceAndExp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {E_amb : Type*} [NormedAddCommGroup E_amb] [InnerProductSpace ℝ E_amb]

variable (I) in
/-- Vector field in the fixed tangent space `T_{x_r} M` induced by the tangent-space (TS) ODE
`\zeta'(t) = (\mathrm{projt}_{x_r} \circ d\iota \circ f \circ \exp_{x_r})(\zeta(t))`. -/
def tsVectorField (ι : M → E_amb) (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (f : (x : M) → TangentSpace I x) (x_r : M) (v : TangentSpace I x_r) :
    TangentSpace I x_r :=
  ambientTangentProj I ι hι x_r
    (mvfderiv I ι (TauCeti.Manifold.riemannianExp I M x_r v)
      (f (TauCeti.Manifold.riemannianExp I M x_r v)))

/-- Unfolding lemma for `tsVectorField`. -/
theorem tsVectorField_def (ι : M → E_amb) (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (f : (x : M) → TangentSpace I x) (x_r : M) (v : TangentSpace I x_r) :
    tsVectorField I ι hι f x_r v =
      ambientTangentProj I ι hι x_r
        (mvfderiv I ι (TauCeti.Manifold.riemannianExp I M x_r v)
          (f (TauCeti.Manifold.riemannianExp I M x_r v))) := by
  rw [tsVectorField]

/-- At the origin `0 ∈ T_{x_r} M`, the TS vector field recovers `f x_r`. -/
theorem tsVectorField_at_zero [I.Boundaryless] [T2Space M] (ι : M → E_amb)
    (hι : ∀ x, Function.Injective (mvfderiv I ι x)) (f : (x : M) → TangentSpace I x)
    (x_r : M) :
    tsVectorField I ι hι f x_r 0 = f x_r := by
  rw [tsVectorField_def, TauCeti.Manifold.riemannianExp_zero, ambientTangentProj_mvfderiv]

/-- If `x_r` is an equilibrium point of `f`, then `0` is an equilibrium of `tsVectorField`. -/
theorem tsVectorField_zero_of_eq [I.Boundaryless] [T2Space M] (ι : M → E_amb)
    (hι : ∀ x, Function.Injective (mvfderiv I ι x)) {f : (x : M) → TangentSpace I x}
    {x_r : M} (heq : f x_r = 0) :
    tsVectorField I ι hι f x_r 0 = 0 := by
  rw [tsVectorField_at_zero, heq]

variable (I) in
/-- One forward Euler step of size `dt` in `T_{x_r} M` for the TS tangent-space ODE. -/
def tsEulerStep (ι : M → E_amb) (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (f : (x : M) → TangentSpace I x) (x_r : M) (dt : ℝ) (v : TangentSpace I x_r) :
    TangentSpace I x_r :=
  v + dt • tsVectorField I ι hι f x_r v

/-- Unfolding lemma for `tsEulerStep`. -/
theorem tsEulerStep_def (ι : M → E_amb) (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (f : (x : M) → TangentSpace I x) (x_r : M) (dt : ℝ) (v : TangentSpace I x_r) :
    tsEulerStep I ι hι f x_r dt v = v + dt • tsVectorField I ι hι f x_r v := by
  rw [tsEulerStep]

variable (I) in
/-- Discrete TS solver trajectory `\tilde{\xi}_k = \exp_{x_r}(\tilde{\zeta}_k)` starting from
`\tilde{\zeta}_0 = \log_{x_r}(x_0)` on a normal neighborhood `exp_{x_r} '' U`. -/
def tsTrajectory (ι : M → E_amb) (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (f : (x : M) → TangentSpace I x) (x_r : M) (U : Set (TangentSpace I x_r))
    (x₀ : M) (dt : ℝ) (k : ℕ) : M :=
  TauCeti.Manifold.riemannianExp I M x_r
    ((tsEulerStep I ι hι f x_r dt)^[k] (TauCeti.Manifold.riemannianLog I M x_r U x₀))

/-- Unfolding lemma for `tsTrajectory`. -/
theorem tsTrajectory_def (ι : M → E_amb) (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (f : (x : M) → TangentSpace I x) (x_r : M) (U : Set (TangentSpace I x_r))
    (x₀ : M) (dt : ℝ) (k : ℕ) :
    tsTrajectory I ι hι f x_r U x₀ dt k =
      TauCeti.Manifold.riemannianExp I M x_r
        ((tsEulerStep I ι hι f x_r dt)^[k] (TauCeti.Manifold.riemannianLog I M x_r U x₀)) := by
  rw [tsTrajectory]

/-- At step `0`, the TS trajectory recovers `x₀` whenever `x₀ ∈ exp_{x_r} '' U`. -/
@[simp]
theorem tsTrajectory_zero (ι : M → E_amb) (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (f : (x : M) → TangentSpace I x) (x_r : M) (U : Set (TangentSpace I x_r))
    {x₀ : M} (hx₀ : x₀ ∈ TauCeti.Manifold.riemannianExp I M x_r '' U) (dt : ℝ) :
    tsTrajectory I ι hι f x_r U x₀ dt 0 = x₀ := by
  rw [tsTrajectory_def, Function.iterate_zero_apply]
  exact TauCeti.Manifold.riemannianExp_riemannianLog hx₀

/-- Starting at an equilibrium `x_r` on a normal domain `U`, the TS Euler trajectory remains at
`x_r` for every step `k`. -/
theorem tsTrajectory_eq_const_of_eq [I.Boundaryless] [T2Space M] (ι : M → E_amb)
    (hι : ∀ x, Function.Injective (mvfderiv I ι x)) {f : (x : M) → TangentSpace I x}
    {x_r : M} {U : Set (TangentSpace I x_r)}
    (hU : TauCeti.Manifold.IsNormalDomain I M x_r U) (heq : f x_r = 0) (dt : ℝ) (k : ℕ) :
    tsTrajectory I ι hι f x_r U x_r dt k = x_r := by
  have hstep0 : tsEulerStep I ι hι f x_r dt 0 = 0 := by
    rw [tsEulerStep_def, zero_add, tsVectorField_zero_of_eq ι hι heq, smul_zero]
  have hiter : ∀ n, (tsEulerStep I ι hι f x_r dt)^[n] 0 = 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, hstep0]
  rw [tsTrajectory_def, hU.riemannianLog_self, hiter, TauCeti.Manifold.riemannianExp_zero]

variable (I) in
/-- One step of the Exp-step solver using a single forward Euler step in `T_x M` starting at
`\zeta(0) = 0`, mapped back to `M` via `riemannianExp`. -/
def expEulerStep (ι : M → E_amb) (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (f : (x : M) → TangentSpace I x) (dt : ℝ) (x : M) : M :=
  TauCeti.Manifold.riemannianExp I M x (tsEulerStep I ι hι f x dt 0)

/-- Unfolding lemma for `expEulerStep`. -/
theorem expEulerStep_def (ι : M → E_amb) (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (f : (x : M) → TangentSpace I x) (dt : ℝ) (x : M) :
    expEulerStep I ι hι f dt x =
      TauCeti.Manifold.riemannianExp I M x (tsEulerStep I ι hι f x dt 0) := by
  rw [expEulerStep]

/-- The 1-step Exp-step Euler update equals `riemannianExp I M x (dt • f x)`. -/
theorem expStepEuler [I.Boundaryless] [T2Space M] (ι : M → E_amb)
    (hι : ∀ x, Function.Injective (mvfderiv I ι x)) (f : (x : M) → TangentSpace I x)
    (dt : ℝ) (x : M) :
    expEulerStep I ι hι f dt x = TauCeti.Manifold.riemannianExp I M x (dt • f x) := by
  rw [expEulerStep_def, tsEulerStep_def, zero_add, tsVectorField_at_zero]

variable (I) in
/-- Iterated Exp-step Euler trajectory on `M` starting at `x₀`. -/
def expEulerTrajectory (ι : M → E_amb) (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (f : (x : M) → TangentSpace I x) (dt : ℝ) (x₀ : M) (k : ℕ) : M :=
  (expEulerStep I ι hι f dt)^[k] x₀

/-- Unfolding lemma for `expEulerTrajectory`. -/
theorem expEulerTrajectory_def (ι : M → E_amb) (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (f : (x : M) → TangentSpace I x) (dt : ℝ) (x₀ : M) (k : ℕ) :
    expEulerTrajectory I ι hι f dt x₀ k = (expEulerStep I ι hι f dt)^[k] x₀ := by
  rw [expEulerTrajectory]

/-- At step `0`, the Exp-step Euler trajectory starts at `x₀`. -/
@[simp]
theorem expEulerTrajectory_zero (ι : M → E_amb) (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (f : (x : M) → TangentSpace I x) (dt : ℝ) (x₀ : M) :
    expEulerTrajectory I ι hι f dt x₀ 0 = x₀ := by
  rw [expEulerTrajectory_def, Function.iterate_zero_apply]

/-- Step recurrence for `expEulerTrajectory`. -/
theorem expEulerTrajectory_succ [I.Boundaryless] [T2Space M] (ι : M → E_amb)
    (hι : ∀ x, Function.Injective (mvfderiv I ι x)) (f : (x : M) → TangentSpace I x)
    (dt : ℝ) (x₀ : M) (k : ℕ) :
    expEulerTrajectory I ι hι f dt x₀ (k + 1) =
      TauCeti.Manifold.riemannianExp I M (expEulerTrajectory I ι hι f dt x₀ k)
        (dt • f (expEulerTrajectory I ι hι f dt x₀ k)) := by
  rw [expEulerTrajectory_def, Function.iterate_succ_apply', ← expStepEuler ι hι]
  rw [expEulerTrajectory_def]

variable (I) in
/-- General discrete TS solver trajectory `\tilde{\xi}_k = \exp_{x_r}(\tilde{\zeta}_k)`
parameterized by an arbitrary Euclidean ODE step solver `odeStep` (such as Euler or Runge--Kutta)
applied to `tsVectorField I ι hι f x_r` starting from `\tilde{\zeta}_0 = \log_{x_r}(x_0)`. -/
def tsTrajectoryWith (ι : M → E_amb) (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (f : (x : M) → TangentSpace I x) (x_r : M) (U : Set (TangentSpace I x_r))
    (odeStep : (TangentSpace I x_r → TangentSpace I x_r) → ℝ →
      TangentSpace I x_r → TangentSpace I x_r)
    (x₀ : M) (dt : ℝ) (k : ℕ) : M :=
  TauCeti.Manifold.riemannianExp I M x_r
    ((odeStep (tsVectorField I ι hι f x_r) dt)^[k]
      (TauCeti.Manifold.riemannianLog I M x_r U x₀))

/-- Unfolding lemma for `tsTrajectoryWith`. -/
theorem tsTrajectoryWith_def (ι : M → E_amb) (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (f : (x : M) → TangentSpace I x) (x_r : M) (U : Set (TangentSpace I x_r))
    (odeStep : (TangentSpace I x_r → TangentSpace I x_r) → ℝ →
      TangentSpace I x_r → TangentSpace I x_r)
    (x₀ : M) (dt : ℝ) (k : ℕ) :
    tsTrajectoryWith I ι hι f x_r U odeStep x₀ dt k =
      TauCeti.Manifold.riemannianExp I M x_r
        ((odeStep (tsVectorField I ι hι f x_r) dt)^[k]
          (TauCeti.Manifold.riemannianLog I M x_r U x₀)) := by
  rw [tsTrajectoryWith]

/-- At step `0`, `tsTrajectoryWith` recovers `x₀` whenever `x₀ ∈ exp_{x_r} '' U`. -/
@[simp]
theorem tsTrajectoryWith_zero (ι : M → E_amb) (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (f : (x : M) → TangentSpace I x) (x_r : M) (U : Set (TangentSpace I x_r))
    (odeStep : (TangentSpace I x_r → TangentSpace I x_r) → ℝ →
      TangentSpace I x_r → TangentSpace I x_r)
    {x₀ : M} (hx₀ : x₀ ∈ TauCeti.Manifold.riemannianExp I M x_r '' U) (dt : ℝ) :
    tsTrajectoryWith I ι hι f x_r U odeStep x₀ dt 0 = x₀ := by
  rw [tsTrajectoryWith_def, Function.iterate_zero_apply]
  exact TauCeti.Manifold.riemannianExp_riemannianLog hx₀

/-- Any equilibrium-preserving tangent-space solver (`vf 0 = 0 → odeStep vf dt 0 = 0`) leaves
`tsTrajectoryWith` stationary at an equilibrium `x_r`. -/
theorem tsTrajectoryWith_eq_const_of_eq [I.Boundaryless] [T2Space M] (ι : M → E_amb)
    (hι : ∀ x, Function.Injective (mvfderiv I ι x)) {f : (x : M) → TangentSpace I x}
    {x_r : M} {U : Set (TangentSpace I x_r)}
    (odeStep : (TangentSpace I x_r → TangentSpace I x_r) → ℝ →
      TangentSpace I x_r → TangentSpace I x_r)
    (dt : ℝ) (hstep0 : ∀ vf, vf 0 = 0 → odeStep vf dt 0 = 0)
    (hU : TauCeti.Manifold.IsNormalDomain I M x_r U) (heq : f x_r = 0) (k : ℕ) :
    tsTrajectoryWith I ι hι f x_r U odeStep x_r dt k = x_r := by
  have h0 : odeStep (tsVectorField I ι hι f x_r) dt 0 = 0 :=
    hstep0 _ (tsVectorField_zero_of_eq ι hι heq)
  have hiter : ∀ n, (odeStep (tsVectorField I ι hι f x_r) dt)^[n] 0 = 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', ih, h0]
  rw [tsTrajectoryWith_def, hU.riemannianLog_self, hiter, TauCeti.Manifold.riemannianExp_zero]

/-- `tsTrajectory` is the forward-Euler specialization of `tsTrajectoryWith`. -/
theorem tsTrajectory_eq_tsTrajectoryWith (ι : M → E_amb)
    (hι : ∀ x, Function.Injective (mvfderiv I ι x)) (f : (x : M) → TangentSpace I x)
    (x_r : M) (U : Set (TangentSpace I x_r)) (x₀ : M) (dt : ℝ) (k : ℕ) :
    tsTrajectory I ι hι f x_r U x₀ dt k =
      tsTrajectoryWith I ι hι f x_r U (fun vf dt' v ↦ v + dt' • vf v) x₀ dt k := by
  have hstep : tsEulerStep I ι hι f x_r dt =
      (fun v ↦ v + dt • tsVectorField I ι hι f x_r v) := by
    funext v
    rw [tsEulerStep_def]
  rw [tsTrajectory_def, tsTrajectoryWith_def, hstep]

variable (I) in
/-- One step of the general Exp-step solver parameterized by an arbitrary tangent-space numerical
ODE endpoint solver `odeEndpoint` (producing `\tilde{\zeta}_i'` for `\zeta_i(0) = 0`) applied to
`tsVectorField I ι hι f x`. -/
def expStepWith (ι : M → E_amb) (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (f : (x : M) → TangentSpace I x)
    (odeEndpoint : (x : M) → (TangentSpace I x → TangentSpace I x) → ℝ → TangentSpace I x)
    (dt : ℝ) (x : M) : M :=
  TauCeti.Manifold.riemannianExp I M x (odeEndpoint x (tsVectorField I ι hι f x) dt)

/-- Unfolding lemma for `expStepWith`. -/
theorem expStepWith_def (ι : M → E_amb) (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (f : (x : M) → TangentSpace I x)
    (odeEndpoint : (x : M) → (TangentSpace I x → TangentSpace I x) → ℝ → TangentSpace I x)
    (dt : ℝ) (x : M) :
    expStepWith I ι hι f odeEndpoint dt x =
      TauCeti.Manifold.riemannianExp I M x (odeEndpoint x (tsVectorField I ι hι f x) dt) := by
  rw [expStepWith]

variable (I) in
/-- General discrete Exp-step solver trajectory
`\tilde{\xi}_{k+1} = \exp_{\tilde{\xi}_k}(\tilde{\zeta}_k')` parameterized by an arbitrary
tangent-space numerical ODE endpoint solver `odeEndpoint`. -/
def expTrajectoryWith (ι : M → E_amb) (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (f : (x : M) → TangentSpace I x)
    (odeEndpoint : (x : M) → (TangentSpace I x → TangentSpace I x) → ℝ → TangentSpace I x)
    (dt : ℝ) (x₀ : M) (k : ℕ) : M :=
  (expStepWith I ι hι f odeEndpoint dt)^[k] x₀

/-- Unfolding lemma for `expTrajectoryWith`. -/
theorem expTrajectoryWith_def (ι : M → E_amb) (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (f : (x : M) → TangentSpace I x)
    (odeEndpoint : (x : M) → (TangentSpace I x → TangentSpace I x) → ℝ → TangentSpace I x)
    (dt : ℝ) (x₀ : M) (k : ℕ) :
    expTrajectoryWith I ι hι f odeEndpoint dt x₀ k =
      (expStepWith I ι hι f odeEndpoint dt)^[k] x₀ := by
  rw [expTrajectoryWith]

/-- At step `0`, `expTrajectoryWith` starts at `x₀`. -/
@[simp]
theorem expTrajectoryWith_zero (ι : M → E_amb) (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (f : (x : M) → TangentSpace I x)
    (odeEndpoint : (x : M) → (TangentSpace I x → TangentSpace I x) → ℝ → TangentSpace I x)
    (dt : ℝ) (x₀ : M) :
    expTrajectoryWith I ι hι f odeEndpoint dt x₀ 0 = x₀ := by
  rw [expTrajectoryWith_def, Function.iterate_zero_apply]

/-- Step recurrence for `expTrajectoryWith`. -/
theorem expTrajectoryWith_succ (ι : M → E_amb) (hι : ∀ x, Function.Injective (mvfderiv I ι x))
    (f : (x : M) → TangentSpace I x)
    (odeEndpoint : (x : M) → (TangentSpace I x → TangentSpace I x) → ℝ → TangentSpace I x)
    (dt : ℝ) (x₀ : M) (k : ℕ) :
    expTrajectoryWith I ι hι f odeEndpoint dt x₀ (k + 1) =
      TauCeti.Manifold.riemannianExp I M (expTrajectoryWith I ι hι f odeEndpoint dt x₀ k)
        (odeEndpoint (expTrajectoryWith I ι hι f odeEndpoint dt x₀ k)
          (tsVectorField I ι hι f (expTrajectoryWith I ι hι f odeEndpoint dt x₀ k)) dt) := by
  rw [expTrajectoryWith_def, Function.iterate_succ_apply', ← expTrajectoryWith_def,
    expStepWith_def]

/-- Any equilibrium-preserving endpoint solver (`vf 0 = 0 → odeEndpoint x vf dt = 0`) leaves
`expTrajectoryWith` stationary at an equilibrium `x_e`. -/
theorem expTrajectoryWith_eq_const_of_eq [I.Boundaryless] [T2Space M] (ι : M → E_amb)
    (hι : ∀ x, Function.Injective (mvfderiv I ι x)) {f : (x : M) → TangentSpace I x} {x_e : M}
    (odeEndpoint : (x : M) → (TangentSpace I x → TangentSpace I x) → ℝ → TangentSpace I x)
    (dt : ℝ) (hstep0 : ∀ x vf, vf 0 = 0 → odeEndpoint x vf dt = 0)
    (heq : f x_e = 0) (k : ℕ) :
    expTrajectoryWith I ι hι f odeEndpoint dt x_e k = x_e := by
  have hstep : expStepWith I ι hι f odeEndpoint dt x_e = x_e := by
    rw [expStepWith_def, hstep0 x_e _ (tsVectorField_zero_of_eq ι hι heq),
      TauCeti.Manifold.riemannianExp_zero]
  rw [expTrajectoryWith_def]
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', ih, hstep]

/-- `expEulerTrajectory` is the forward-Euler specialization of `expTrajectoryWith`. -/
theorem expEulerTrajectory_eq_expTrajectoryWith (ι : M → E_amb)
    (hι : ∀ x, Function.Injective (mvfderiv I ι x)) (f : (x : M) → TangentSpace I x)
    (dt : ℝ) (x₀ : M) (k : ℕ) :
    expEulerTrajectory I ι hι f dt x₀ k =
      expTrajectoryWith I ι hι f (fun _ vf dt' ↦ dt' • vf 0) dt x₀ k := by
  have hstep : expEulerStep I ι hι f dt =
      expStepWith I ι hι f (fun _ vf dt' ↦ dt' • vf 0) dt := by
    funext x
    rw [expEulerStep_def, tsEulerStep_def, zero_add, expStepWith_def]
  rw [expEulerTrajectory_def, expTrajectoryWith_def, hstep]

end TangentSpaceAndExp

section DynamicChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

variable (I) in
/-- The local chart vector field for the dynamic-chart (DC) method around `p`:
`z ↦ d(extChartAt I p)_{(extChartAt I p).symm z}(f((extChartAt I p).symm z))`. -/
def dcChartVectorField (f : (x : M) → TangentSpace I x) (p : M) (z : E) : E :=
  mfderiv I 𝓘(ℝ, E) (extChartAt I p) ((extChartAt I p).symm z)
    (f ((extChartAt I p).symm z))

/-- Unfolding lemma for `dcChartVectorField`. -/
theorem dcChartVectorField_def (f : (x : M) → TangentSpace I x) (p : M) (z : E) :
    dcChartVectorField I f p z =
      mfderiv I 𝓘(ℝ, E) (extChartAt I p) ((extChartAt I p).symm z)
        (f ((extChartAt I p).symm z)) := by
  rw [dcChartVectorField]

/-- When `I = 𝓘(ℝ, E)` (`H = E`), `dcChartVectorField` pushes `f` forward via `chartAt E p`. -/
theorem dcChartVectorField_eq_chartAt {M' : Type*} [TopologicalSpace M'] [ChartedSpace E M']
    (f : (x : M') → TangentSpace 𝓘(ℝ, E) x) (p : M') (z : E) :
    dcChartVectorField 𝓘(ℝ, E) f p z =
      mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p) ((chartAt E p).symm z)
        (f ((chartAt E p).symm z)) := by
  rw [dcChartVectorField_def]
  rfl

/-- Any manifold integral curve `ξ` of `f` staying inside `(chartAt H p).source` reads in
`extChartAt I p` as a solution of the DC chart ODE. -/
theorem hasDerivAt_extChartAt_comp_of_isMIntegralCurveAt [IsManifold I 1 M]
    {f : (x : M) → TangentSpace I x} {ξ : ℝ → M} {p : M} {t : ℝ}
    (hξ : IsMIntegralCurveAt ξ f t) (hsrc : ξ t ∈ (chartAt H p).source) :
    HasDerivAt ((extChartAt I p) ∘ ξ)
      (dcChartVectorField I f p (((extChartAt I p) ∘ ξ) t)) t := by
  have hsrc' : ξ t ∈ (extChartAt I p).source := extChartAt_source I p ▸ hsrc
  have h := hξ.hasMFDerivAt.hasDerivAt_extChartAt_comp hsrc'
  refine h.congr_deriv ?_
  rw [dcChartVectorField_def, Function.comp_apply, (extChartAt I p).left_inv hsrc']
  rw [← mfderiv_chartAt_eq_tangentCoordChange hsrc,
    ← (hasMFDerivAt_extChartAt (I := I) hsrc).mfderiv]
  rfl

/-- For a boundaryless model `𝓘(ℝ, E)`, an integral curve `ξ` of `f` inside `(chartAt E p).source`
solves the DC ODE `d/dt (chartAt E p (ξ t)) = dcChartVectorField 𝓘(ℝ, E) f p (chartAt E p (ξ t))`.
-/
theorem hasDerivAt_chart_comp_of_isMIntegralCurveAt {M' : Type*} [TopologicalSpace M']
    [ChartedSpace E M'] [IsManifold 𝓘(ℝ, E) 1 M']
    {f : (x : M') → TangentSpace 𝓘(ℝ, E) x} {ξ : ℝ → M'} {p : M'} {t : ℝ}
    (hξ : IsMIntegralCurveAt ξ f t) (hsrc : ξ t ∈ (chartAt E p).source) :
    HasDerivAt ((chartAt E p) ∘ ξ)
      (dcChartVectorField 𝓘(ℝ, E) f p (((chartAt E p) ∘ ξ) t)) t :=
  hasDerivAt_extChartAt_comp_of_isMIntegralCurveAt hξ hsrc

end DynamicChart

end NumericalSolvers


end Papers.arxiv_2510_05707
