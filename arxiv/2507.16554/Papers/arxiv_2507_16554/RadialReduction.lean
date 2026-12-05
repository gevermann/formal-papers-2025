module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladislav V. Kravchenko, L. Estefania
   Murcia-Lozano, Nikolaos Pallikarakis, "Neumann series of Bessel functions in direct and
   inverse spherically symmetric transmission eigenvalue problems", arXiv:2507.16554 (v1),
   https://arxiv.org/abs/2507.16554v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2507_16554.Defs
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2507_16554.LiouvilleTransform
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# 3D Spherically Symmetric Reduction of the Interior Transmission Problem

Formalizes `(trD1)–(trD4)` on `D ⊂ ℝ³`, its radial specialization `(trB1)–(trB4)` on
`Metric.ball 0 1`, `radialLift`, `radialTEPLift`, `radialHelmholtzBallSol`, and the bidirectional
equivalence with `D₀(k) = 0` for the canonical radial ansatz under standard Lean axioms.

## Main declarations

* `IsInteriorTEPSol`, `IsRadialBallTEPSol`, `isRadialBallTEPSol_iff_sphere`: classical
  `C²(D) ∩ C¹(D̄)` formulation of `(trD1)–(trD4)` and `(trB1)–(trB4)` on `ℝ³`.
* `radialLift`, `radialTEPLift`, `radialHelmholtzBallSol`: radial 3D lifts and interior
  Helmholtz solution `c * sinc(k ‖x‖)`.
* `contDiffOn_radialTEPLift`, `laplacian_radialTEPLift_ball`,
  `contDiff_radialHelmholtzBallSol`, `laplacian_radialHelmholtzBallSol`: full `C²` regularity
  (including at `x = 0`) and PDE satisfaction on `Metric.ball 0 1`.
* `isRadialBallTEPSol_of_isTransmissionEigenvalue`,
  `isTransmissionEigenvalue_of_isRadialBallTEPSol`,
  `isTransmissionEigenvalue_iff_exists_radialBallTEPSol`, `ode_of_laplacian_radialLift`:
  equivalence between `D₀(k) = 0` and solvability of `(trB1)–(trB4)` by the canonical radial-lift
  / spherical-Helmholtz pair `(radialTEPLift (radialTEPSol n k), radialHelmholtzBallSol c k)`
  (`c ≠ 0`), together with the PDE-to-ODE reduction for `C²` radial lifts.

## Source correspondence

* `TransmissionEigenvalueProblemWithNsbf_arxiv.tex`
  (`arXiv:2507.16554v1`): Section 1 (`trD1`–`trD4`, lines 103–110) and Section 3
  (`trB1`–`trB4` and `eq:MainSL`–`eq:CharEq`, lines 220–246).
-/

open Complex Filter MeasureTheory Set Topology
open scoped ContDiff Laplacian

namespace Papers.arxiv_2507_16554

public section

local notation "E3" => EuclideanSpace ℝ (Fin 3)

/-! ### Interior Transmission Eigenvalue Problem and Radial Lifting Maps -/

/-- Classical `C²(D) ∩ C¹(D̄)` formulation of `(trD1)–(trD4)`: `Δ w + k² n(x) w = 0` and
`Δ v + k² v = 0` on `D`, with `w = v` and `∂w/∂ν = ∂v/∂ν` (via `fderivWithin` on `closure D`) on
`frontier D`. -/
def IsInteriorTEPSol (D : Set E3) (ν : E3 → E3) (n : E3 → ℝ) (k : ℂ) (w v : E3 → ℂ) : Prop :=
  ContDiffOn ℝ 2 w D ∧ ContDiffOn ℝ 2 v D ∧
    (∀ x ∈ frontier D,
      DifferentiableWithinAt ℝ w (closure D) x ∧ DifferentiableWithinAt ℝ v (closure D) x) ∧
    (∀ x ∈ D, Δ w x + k ^ 2 * (n x : ℂ) * w x = 0) ∧
    (∀ x ∈ D, Δ v x + k ^ 2 * v x = 0) ∧ (∀ x ∈ frontier D, w x = v x) ∧
    (∀ x ∈ frontier D,
      fderivWithin ℝ w (closure D) x (ν x) = fderivWithin ℝ v (closure D) x (ν x))

@[simp, grind =]
theorem isInteriorTEPSol_iff {D : Set E3} {ν : E3 → E3} {n : E3 → ℝ} {k : ℂ} {w v : E3 → ℂ} :
    IsInteriorTEPSol D ν n k w v ↔
      ContDiffOn ℝ 2 w D ∧ ContDiffOn ℝ 2 v D ∧
        (∀ x ∈ frontier D,
          DifferentiableWithinAt ℝ w (closure D) x ∧ DifferentiableWithinAt ℝ v (closure D) x) ∧
        (∀ x ∈ D, Δ w x + k ^ 2 * (n x : ℂ) * w x = 0) ∧
        (∀ x ∈ D, Δ v x + k ^ 2 * v x = 0) ∧ (∀ x ∈ frontier D, w x = v x) ∧
        (∀ x ∈ frontier D,
          fderivWithin ℝ w (closure D) x (ν x) = fderivWithin ℝ v (closure D) x (ν x)) := Iff.rfl

/-- Spherically symmetric interior transmission eigenvalue problem `(trB1)–(trB4)` on
`Metric.ball 0 1` in `ℝ³`, with outward normal `id` and refractive index `x ↦ n ‖x‖`. -/
def IsRadialBallTEPSol (n : ℝ → ℝ) (k : ℂ) (w v : E3 → ℂ) : Prop :=
  IsInteriorTEPSol (Metric.ball (0 : E3) 1) id (fun x ↦ n ‖x‖) k w v

@[simp, grind =]
theorem isRadialBallTEPSol_iff {n : ℝ → ℝ} {k : ℂ} {w v : E3 → ℂ} :
    IsRadialBallTEPSol n k w v ↔
      IsInteriorTEPSol (Metric.ball (0 : E3) 1) id (fun x ↦ n ‖x‖) k w v := Iff.rfl

/-- Frontier of the open unit ball in `EuclideanSpace ℝ (Fin 3)` is the unit sphere. -/
theorem frontier_unitBall : frontier (Metric.ball (0 : E3) 1) = Metric.sphere (0 : E3) 1 :=
  frontier_ball 0 one_ne_zero

/-- Closure of the open unit ball in `EuclideanSpace ℝ (Fin 3)` is the closed unit ball. -/
theorem closure_unitBall : closure (Metric.ball (0 : E3) 1) = Metric.closedBall (0 : E3) 1 :=
  closure_ball 0 one_ne_zero

/-- Unique differentiability on the closed unit ball in `EuclideanSpace ℝ (Fin 3)`. -/
theorem uniqueDiffOn_unitClosedBall : UniqueDiffOn ℝ (Metric.closedBall (0 : E3) 1) :=
  uniqueDiffOn_convex (convex_closedBall 0 1)
    ⟨0, (interior_closedBall (0 : E3) one_ne_zero).symm ▸ Metric.mem_ball_self zero_lt_one⟩

/-- Unit-sphere characterization of `IsRadialBallTEPSol` (`(trB1)–(trB4)`). -/
theorem isRadialBallTEPSol_iff_sphere {n : ℝ → ℝ} {k : ℂ} {w v : E3 → ℂ} :
    IsRadialBallTEPSol n k w v ↔
      ContDiffOn ℝ 2 w (Metric.ball 0 1) ∧ ContDiffOn ℝ 2 v (Metric.ball 0 1) ∧
        (∀ x ∈ Metric.sphere (0 : E3) 1,
          DifferentiableWithinAt ℝ w (Metric.closedBall 0 1) x ∧
            DifferentiableWithinAt ℝ v (Metric.closedBall 0 1) x) ∧
        (∀ x ∈ Metric.ball (0 : E3) 1, Δ w x + k ^ 2 * (n ‖x‖ : ℂ) * w x = 0) ∧
        (∀ x ∈ Metric.ball (0 : E3) 1, Δ v x + k ^ 2 * v x = 0) ∧
        (∀ x ∈ Metric.sphere (0 : E3) 1, w x = v x) ∧
        (∀ x ∈ Metric.sphere (0 : E3) 1, fderivWithin ℝ w (Metric.closedBall 0 1) x x =
          fderivWithin ℝ v (Metric.closedBall 0 1) x x) := by
  simp only [isRadialBallTEPSol_iff, isInteriorTEPSol_iff, frontier_unitBall, closure_unitBall,
    id_eq]

/-- Radial 3D lifting of `y : ℝ → ℂ` with origin value `y0`: `y ‖x‖ / ‖x‖` for `x ≠ 0`, `y0` at
`x = 0`. -/
noncomputable def radialLift (y : ℝ → ℂ) (y0 : ℂ) (x : E3) : ℂ := by
  classical exact if x = 0 then y0 else y ‖x‖ / (‖x‖ : ℂ)

theorem radialLift_def (y : ℝ → ℂ) (y0 : ℂ) : radialLift y y0 = fun x ↦ by
    classical exact if x = 0 then y0 else y ‖x‖ / (‖x‖ : ℂ) := by
  ext x; classical simp [radialLift]

@[simp, grind =]
theorem radialLift_zero (y : ℝ → ℂ) (y0 : ℂ) : radialLift y y0 0 = y0 := by
  classical simp [radialLift]

@[simp, grind =]
theorem radialLift_of_ne_zero (y : ℝ → ℂ) (y0 : ℂ) {x : E3} (hx : x ≠ 0) :
    radialLift y y0 x = y ‖x‖ / (‖x‖ : ℂ) := by classical simp [radialLift, hx]

/-- Normalized radial TEP lifting `w(x) = y(‖x‖) / ‖x‖` extended to `y'(0)` at `x = 0`. -/
noncomputable def radialTEPLift (y : ℝ → ℂ) (x : E3) : ℂ :=
  radialLift y (derivWithin y (Icc 0 1) 0) x

theorem radialTEPLift_def (y : ℝ → ℂ) :
    radialTEPLift y = fun x ↦ radialLift y (derivWithin y (Icc 0 1) 0) x := by
  ext x; simp [radialTEPLift]

@[simp, grind =]
theorem radialTEPLift_zero (y : ℝ → ℂ) : radialTEPLift y 0 = derivWithin y (Icc 0 1) 0 := by
  simp [radialTEPLift]

@[simp, grind =]
theorem radialTEPLift_of_ne_zero (y : ℝ → ℂ) {x : E3} (hx : x ≠ 0) :
    radialTEPLift y x = y ‖x‖ / (‖x‖ : ℂ) := by simp [radialTEPLift, hx]

/-- At `x = 0`, `radialTEPLift (radialTEPSol n k)` equals `1`. -/
theorem radialTEPLift_radialTEPSol_zero {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    (k : ℂ) : radialTEPLift (radialTEPSol n k) 0 = 1 := by
  rw [radialTEPLift_zero, (isRadialTEPSol_iff.mp (isRadialTEPSol_radialTEPSol hn k)).2.2.2]

/-- Spherically symmetric interior Helmholtz solution `v(x) = c * sinc(k ‖x‖)` on `ℝ³`. -/
noncomputable def radialHelmholtzBallSol (c k : ℂ) (x : E3) : ℂ := c * complexSinc (k * (‖x‖ : ℂ))

theorem radialHelmholtzBallSol_def (c k : ℂ) :
    radialHelmholtzBallSol c k = fun x ↦ c * complexSinc (k * (‖x‖ : ℂ)) := by
  ext x; simp [radialHelmholtzBallSol]

@[simp, grind =]
theorem radialHelmholtzBallSol_zero (c k : ℂ) : radialHelmholtzBallSol c k 0 = c := by
  simp [radialHelmholtzBallSol]

/-- On `Metric.sphere 0 1`, `radialHelmholtzBallSol c k x` evaluates to `c * complexSinc k`. -/
theorem radialHelmholtzBallSol_of_sphere (c k : ℂ) {x : E3} (hx : x ∈ Metric.sphere (0 : E3) 1) :
    radialHelmholtzBallSol c k x = c * complexSinc k := by
  rw [mem_sphere_zero_iff_norm] at hx; simp [radialHelmholtzBallSol, hx]

/-! ### 3D Radial Calculus and Laplacian Identities -/

private lemma hasDerivAt_ofReal (t : ℝ) : HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 t := by
  simpa using (hasDerivAt_id t).ofReal_comp

private lemma differentiableAt_deriv_of_contDiffAt {F : ℝ → ℂ} {r : ℝ}
    (hF : ContDiffAt ℝ 2 F r) : DifferentiableAt ℝ (deriv F) r := by
  obtain ⟨f', ⟨u, hu, hff'⟩, hf'⟩ := contDiffAt_succ_iff_hasFDerivAt.mp hF
  have h1 : deriv F =ᶠ[𝓝 r] fun t ↦ f' t 1 :=
    Eventually.mono hu fun t ht ↦ (hff' t ht).hasDerivAt.deriv
  exact h1.differentiableAt_iff.mpr ((ContinuousLinearMap.apply ℝ ℂ (1 : ℝ)).differentiableAt.comp
    _ (hf'.differentiableAt one_ne_zero))

private lemma contDiffAt_laplacian_comp_norm_complex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {F : ℝ → ℂ} {x : E}
    (hF : ContDiffAt ℝ 2 F ‖x‖) (hx : x ≠ 0) : Δ (fun y : E ↦ F ‖y‖) x =
      deriv (deriv F) ‖x‖ + ((Module.finrank ℝ E : ℂ) - 1) * deriv F ‖x‖ / (‖x‖ : ℂ) := by
  have hComp := hF.comp x (contDiffAt_norm ℝ hx)
  have hdF := (hF.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by simp)
  have hdF1 := differentiableAt_deriv_of_contDiffAt hF
  have hL : ∀ L : ℂ →L[ℝ] ℝ, L (Δ (fun y : E ↦ F ‖y‖) x) =
      L (deriv (deriv F) ‖x‖ + ((Module.finrank ℝ E : ℂ) - 1) * deriv F ‖x‖ / (‖x‖ : ℂ)) := by
    intro L; let FL : ℝ → ℝ := fun r ↦ L (F r)
    have hFL : ContDiffAt ℝ 2 FL ‖x‖ := L.contDiff.contDiffAt.comp ‖x‖ hF
    have h1 : deriv FL =ᶠ[𝓝 ‖x‖] fun t ↦ L (deriv F t) :=
      hdF.mono fun t ht ↦ (L.hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt).deriv
    have h2 : deriv (deriv FL) ‖x‖ = L (deriv (deriv F) ‖x‖) := by
      rw [h1.deriv_eq]; exact (L.hasFDerivAt.comp_hasDerivAt ‖x‖ hdF1.hasDerivAt).deriv
    have hL_eq : Δ (fun y : E ↦ FL ‖y‖) x = L (Δ (fun y : E ↦ F ‖y‖) x) := by
      simpa [FL, Function.comp_def] using hComp.laplacian_CLM_comp_left (l := L)
    rw [← hL_eq, hFL.laplacian_comp_norm hx, h2, h1.eq_of_nhds,
      show ((Module.finrank ℝ E : ℂ) - 1) * deriv F ‖x‖ / (‖x‖ : ℂ) =
        (((Module.finrank ℝ E : ℝ) - 1) / ‖x‖) • deriv F ‖x‖ by
        rw [Complex.real_smul]; push_cast; ring, map_add, map_smul, smul_eq_mul]; ring
  exact Complex.ext (hL Complex.reCLM) (hL Complex.imCLM)

/-- Away from the origin, the 3D radial Laplacian of `x ↦ y ‖x‖ / ‖x‖` equals
`y''(‖x‖) / ‖x‖`. -/
theorem laplacian_radialLift_of_ne_zero (y : ℝ → ℂ) (y0 : ℂ) {x : E3} (hx : x ≠ 0)
    (hy : ContDiffAt ℝ 2 y ‖x‖) : Δ (radialLift y y0) x = deriv (deriv y) ‖x‖ / (‖x‖ : ℂ) := by
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hxc : (‖x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  let g : ℝ → ℂ := fun t ↦ y t / (t : ℂ)
  have hg : ContDiffAt ℝ 2 g ‖x‖ := by
    rw [show g = fun t : ℝ ↦ y t * (Complex.ofRealCLM t)⁻¹ by ext t; simp [g, div_eq_mul_inv]]
    exact hy.mul (ContDiffAt.inv Complex.ofRealCLM.contDiff.contDiffAt hxc)
  have hcongr : radialLift y y0 =ᶠ[𝓝 x] fun z : E3 ↦ g ‖z‖ :=
    (eventually_ne_nhds hx).mono fun z hz ↦ by simp [radialLift_of_ne_zero _ _ hz, g]
  rw [(InnerProductSpace.laplacian_congr_nhds hcongr).eq_of_nhds,
    contDiffAt_laplacian_comp_norm_complex hg hx, finrank_euclideanSpace_fin]
  have hd_y := (hy.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt (by simp)
  have hdg : deriv g =ᶠ[𝓝 ‖x‖] fun t : ℝ ↦ (deriv y t * (t : ℂ) - y t) / (t : ℂ) ^ 2 :=
    (hd_y.and (eventually_ne_nhds hr.ne')).mono fun t ⟨hyt, ht0⟩ ↦ ((hyt.hasDerivAt.fun_div
      (hasDerivAt_ofReal t) (Complex.ofReal_ne_zero.mpr ht0)).congr_deriv (by ring)).deriv
  have hd2g : deriv (deriv g) ‖x‖ = (deriv (deriv y) ‖x‖ * (‖x‖ : ℂ) ^ 2 -
      2 * (deriv y ‖x‖ * (‖x‖ : ℂ) - y ‖x‖)) / (‖x‖ : ℂ) ^ 3 := by
    rw [hdg.deriv_eq]
    have hnum := ((differentiableAt_deriv_of_contDiffAt hy).hasDerivAt.fun_mul
      (hasDerivAt_ofReal ‖x‖)).fun_sub hd_y.self_of_nhds.hasDerivAt
    have hden : HasDerivAt (fun s : ℝ ↦ (s : ℂ) ^ 2) (2 * (‖x‖ : ℂ)) ‖x‖ :=
      ((hasDerivAt_ofReal ‖x‖).fun_pow 2).congr_deriv (by simp)
    rw [(hnum.fun_div hden (pow_ne_zero 2 hxc)).deriv]; field_simp [hxc]; ring
  rw [hd2g, hdg.eq_of_nhds]; push_cast; field_simp [hxc]; ring

/-- On the punctured unit ball `Metric.ball 0 1 \ {0}`, any `C²(0, 1)` function `y` lifts to
satisfy `Δ (radialLift y y0) x = y''(‖x‖) / ‖x‖`. -/
theorem laplacian_radialLift_ball {y : ℝ → ℂ} (y0 : ℂ) (hy : ContDiffOn ℝ 2 y (Ioo 0 1))
    {x : E3} (hx : x ∈ Metric.ball (0 : E3) 1 \ {0}) :
    Δ (radialLift y y0) x = deriv (deriv y) ‖x‖ / (‖x‖ : ℂ) :=
  laplacian_radialLift_of_ne_zero y y0 hx.2
    (hy.contDiffAt (isOpen_Ioo.mem_nhds ⟨norm_pos_iff.mpr hx.2, mem_ball_zero_iff.mp hx.1⟩))

private noncomputable def innerComplexSL : E3 →L[ℝ] (E3 →L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ Complex.ofRealCLM.comp (innerSL ℝ x)
      map_add' := fun x y ↦ by ext u; simp
      map_smul' := fun r x ↦ by ext u; simp }
    1 fun x ↦ by
      rw [one_mul]; exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun u ↦ by
        simpa [Complex.norm_real] using abs_real_inner_le_norm x u

@[simp]
private lemma innerComplexSL_apply (x u : E3) : innerComplexSL x u = (inner ℝ x u : ℂ) := rfl

private lemma norm_innerComplexSL_le (x : E3) : ‖innerComplexSL x‖ ≤ ‖x‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x) fun u ↦ by
    simpa [Complex.norm_real] using abs_real_inner_le_norm x u

private lemma continuous_innerOuter :
    Continuous (fun z : E3 ↦ (innerSL ℝ z).smulRight (innerComplexSL z)) :=
  ((ContinuousLinearMap.smulRightL ℝ E3 (E3 →L[ℝ] ℂ)).continuous.comp
    (innerSL ℝ).continuous).clm_apply innerComplexSL.continuous

/-- Fréchet derivative within `Metric.closedBall 0 1` of `radialLift y y0` at `x ∈ sphere 0 1`. -/
theorem hasFDerivWithinAt_radialLift_closedBall {y : ℝ → ℂ} (y0 : ℂ) {y1 : ℂ}
    (hy : HasDerivWithinAt y y1 (Icc 0 1) 1) {x : E3} (hx : x ∈ Metric.sphere (0 : E3) 1) :
    HasFDerivWithinAt (radialLift y y0)
      ((y1 - y 1) • (Complex.ofRealCLM.comp (innerSL ℝ x))) (Metric.closedBall (0 : E3) 1) x := by
  have hxnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hxnorm]; exact one_ne_zero)
  have hslope : HasDerivWithinAt (fun r : ℝ ↦ y r / (r : ℂ)) (y1 - y 1) (Icc 0 1) ‖x‖ := by
    rw [hxnorm]; exact (hy.fun_div (hasDerivAt_ofReal 1).hasDerivWithinAt
      one_ne_zero).congr_deriv (by push_cast; ring)
  have hcomp := hslope.hasFDerivWithinAt.comp x
    (by simpa [hxnorm] using (TauCeti.hasFDerivAt_norm_of_ne hx0).hasFDerivWithinAt)
    fun z hz ↦ ⟨norm_nonneg z, mem_closedBall_zero_iff.mp hz⟩
  refine (hcomp.congr_of_eventuallyEq (eventually_nhdsWithin_of_eventually_nhds <|
    (eventually_ne_nhds hx0).mono fun z hz ↦ radialLift_of_ne_zero y y0 hz)
    (by simp [radialLift_of_ne_zero _ _ hx0])).congr_fderiv ?_
  ext u; simp [Complex.real_smul, mul_comm]

/-- Outward radial derivative of `radialLift y y0` on `Metric.sphere 0 1` within
`Metric.closedBall 0 1` equals `y'(1) - y(1)`. -/
theorem fderivWithin_radialLift_closedBall_apply {y : ℝ → ℂ} (y0 : ℂ) {y1 : ℂ}
    (hy : HasDerivWithinAt y y1 (Icc 0 1) 1) {x : E3} (hx : x ∈ Metric.sphere (0 : E3) 1) :
    fderivWithin ℝ (radialLift y y0) (Metric.closedBall (0 : E3) 1) x x = y1 - y 1 := by
  rw [(hasFDerivWithinAt_radialLift_closedBall y0 hy hx).fderivWithin
    (uniqueDiffOn_unitClosedBall x (Metric.sphere_subset_closedBall hx))]
  simp [mem_sphere_zero_iff_norm.mp hx]

/-- Ray derivative of `t ↦ radialLift y y0 (t • x)` within `[0, 1]` at `t = 1` for
`x ∈ Metric.sphere 0 1`. -/
theorem hasDerivWithinAt_radialLift_ray {y : ℝ → ℂ} (y0 : ℂ) {y1 : ℂ}
    (hy : HasDerivWithinAt y y1 (Icc 0 1) 1) {x : E3} (hx : x ∈ Metric.sphere (0 : E3) 1) :
    HasDerivWithinAt (fun t : ℝ ↦ radialLift y y0 (t • x)) (y1 - y 1) (Icc 0 1) 1 := by
  have hxnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hxnorm]; exact one_ne_zero)
  have hev : (fun t : ℝ ↦ y t / (t : ℂ)) =ᶠ[𝓝[Icc (0 : ℝ) 1] 1]
      fun t : ℝ ↦ radialLift y y0 (t • x) := by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    filter_upwards [isOpen_Ioi.mem_nhds zero_lt_one] with t ht
    rw [radialLift_of_ne_zero _ _ (smul_ne_zero ht.ne' hx0), norm_smul,
      Real.norm_of_nonneg ht.le, hxnorm, mul_one]
  exact ((hy.fun_div (hasDerivAt_ofReal 1).hasDerivWithinAt one_ne_zero).congr_deriv
    (by push_cast; ring)).congr_of_eventuallyEq hev.symm
    (by simp [radialLift_of_ne_zero _ _ hx0, hxnorm])

/-- Unrestricted Fréchet derivative of `radialLift y y0` at `x ∈ Metric.sphere 0 1` when `y` is
differentiable in a two-sided neighborhood of `1`. -/
theorem hasFDerivAt_radialLift_sphere {y : ℝ → ℂ} (y0 : ℂ) {y1 : ℂ}
    (hy : HasDerivAt y y1 1) {x : E3} (hx : x ∈ Metric.sphere (0 : E3) 1) :
    HasFDerivAt (radialLift y y0) ((y1 - y 1) • (Complex.ofRealCLM.comp (innerSL ℝ x))) x := by
  have hxnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hxnorm]; exact one_ne_zero)
  have hslope : HasDerivAt (fun r : ℝ ↦ y r / (r : ℂ)) (y1 - y 1) ‖x‖ := by
    rw [hxnorm]; exact (hy.fun_div (hasDerivAt_ofReal 1) one_ne_zero).congr_deriv
      (by push_cast; ring)
  refine ((hslope.hasFDerivAt.comp x (by
    simpa [hxnorm] using TauCeti.hasFDerivAt_norm_of_ne hx0)).congr_of_eventuallyEq
      ((eventually_ne_nhds hx0).mono fun z hz ↦ radialLift_of_ne_zero y y0 hz)).congr_fderiv ?_
  ext u; simp [Complex.real_smul, mul_comm]

/-- Outward radial Fréchet derivative `fderiv ℝ (radialLift y y0) x x = y1 - y 1` on
`Metric.sphere 0 1` when `y` is differentiable at `1`. -/
theorem fderiv_radialLift_sphere_apply {y : ℝ → ℂ} (y0 : ℂ) {y1 : ℂ}
    (hy : HasDerivAt y y1 1) {x : E3} (hx : x ∈ Metric.sphere (0 : E3) 1) :
    fderiv ℝ (radialLift y y0) x x = y1 - y 1 := by
  rw [(hasFDerivAt_radialLift_sphere y0 hy hx).fderiv]; simp [mem_sphere_zero_iff_norm.mp hx]

/-! ### `C²` Regularity and PDE Satisfaction of the Lifted Radial Solution -/

/-- Any radial TEP solution `y` for an admissible refractive index `n` is `C²` on `(0, 1)`. -/
theorem contDiffOn_of_isRadialTEPSol {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {k : ℂ} {y : ℝ → ℂ} (hy : IsRadialTEPSol n k y) : ContDiffOn ℝ 2 y (Ioo 0 1) := by
  obtain ⟨hy1, hy2, _, _⟩ := isRadialTEPSol_iff.mp hy
  have hy''_c : ContinuousOn (fun r ↦ -k ^ 2 * (n r : ℂ) * y r) (Ioo 0 1) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (hn.continuousOn.mono Ioo_subset_Icc_self))).mul
      fun r hr ↦ (hy1 r (Ioo_subset_Icc_self hr)).continuousWithinAt.mono Ioo_subset_Icc_self
  have hy'_cd1 : ContDiffOn ℝ 1 (derivWithin y (Icc 0 1)) (Ioo 0 1) := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun r hr ↦ ((hy2 r (Ioo_subset_Icc_self hr)).hasDerivAt
      (Icc_mem_nhds hr.1 hr.2)).differentiableAt.differentiableWithinAt, by simp,
      (contDiffOn_zero.mpr hy''_c).congr fun r hr ↦
        ((hy2 r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)).deriv⟩
  rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨fun r hr ↦ ((hy1 r (Ioo_subset_Icc_self hr)).hasDerivAt
    (Icc_mem_nhds hr.1 hr.2)).differentiableAt.differentiableWithinAt, by simp,
    hy'_cd1.congr fun r hr ↦
      ((hy1 r (Ioo_subset_Icc_self hr)).hasDerivAt (Icc_mem_nhds hr.1 hr.2)).deriv⟩

private lemma norm_sub_zero_le_of_deriv_bound (f f' : ℝ → ℂ) {r C : ℝ} (m : ℕ)
    (hf : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' t) (Icc 0 1) t)
    (hf' : ContinuousOn f' (Icc 0 1)) (hf0 : f 0 = 0) (hr : r ∈ Icc (0 : ℝ) 1)
    (hbd : ∀ t ∈ Ioc (0 : ℝ) r, ‖f' t‖ ≤ C * t ^ m) :
    ‖f r‖ ≤ C * r ^ (m + 1) / ((m : ℝ) + 1) := by
  have hsub : Icc (0 : ℝ) r ⊆ Icc 0 1 := Icc_subset_Icc_right hr.2
  have heq := (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
    (fun t ht ↦ (hf t (hsub ht)).continuousWithinAt.mono hsub)
    (fun t ht ↦ (hf t (hsub (Ioo_subset_Icc_self ht))).hasDerivAt
      (Icc_mem_nhds ht.1 (ht.2.trans_le hr.2)))
    ((hf'.mono hsub).intervalIntegrable_of_Icc hr.1)).symm
  rw [hf0, sub_zero] at heq; rw [heq]
  have hg : IntervalIntegrable (fun t : ℝ ↦ C * t ^ m) volume 0 r :=
    (continuous_const.mul (continuous_id.pow m)).intervalIntegrable 0 r
  refine (intervalIntegral.norm_integral_le_of_norm_le hr.1 (Eventually.of_forall hbd) hg).trans_eq
    (by simpa [Nat.succ_ne_zero] using intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦
      (((hasDerivAt_pow (m + 1) t).const_mul C).div_const _).congr_deriv (by
        have hm : ((m : ℝ) + 1) ≠ 0 := by positivity
        push_cast; field_simp [hm])) hg)

private noncomputable def radialPhi (n : ℝ → ℝ) (k : ℂ) (y : ℝ → ℂ) (r : ℝ) : ℂ :=
  if r = 0 then -k ^ 2 * (n 0 : ℂ) / 3
  else ((r : ℂ) * derivWithin y (Icc 0 1) r - y r) / (r : ℂ) ^ 3

private noncomputable def radialPhiDeriv (n : ℝ → ℝ) (k : ℂ) (y : ℝ → ℂ) (r : ℝ) : ℂ :=
  if r = 0 then 0 else ((r : ℂ) ^ 2 * (-k ^ 2 * (n r : ℂ) * y r) -
    3 * ((r : ℂ) * derivWithin y (Icc 0 1) r - y r)) / (r : ℂ) ^ 4

private lemma radialTEPLift_slope_bounds {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {k : ℂ} {y : ℝ → ℂ} (hy : IsRadialTEPSol n k y) :
    (∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (radialPhi n k y) (radialPhiDeriv n k y r) r) ∧
      ContinuousOn (radialPhiDeriv n k y) (Ioo 0 1) ∧ ContinuousOn (radialPhi n k y) (Ico 0 1) ∧
      Tendsto (fun r : ℝ ↦ (r : ℂ) * radialPhiDeriv n k y r) (𝓝[Ioo 0 1] 0) (𝓝 0) ∧
      (∃ M ≥ 0, ∀ r ∈ Ioc (0 : ℝ) 1, ‖y r / (r : ℂ) - 1‖ ≤ M * r ^ 2) := by
  obtain ⟨hy1, hy2, hy0, hdy0⟩ := isRadialTEPSol_iff.mp hy
  let y' := derivWithin y (Icc 0 1); let y'' := fun r : ℝ ↦ -k ^ 2 * (n r : ℂ) * y r
  let c0 := -k ^ 2 * (n 0 : ℂ) / 3
  let y''' : ℝ → ℂ := fun r ↦
    -k ^ 2 * (((derivWithin n (Icc (0 : ℝ) 1) r : ℝ) : ℂ) * y r + (n r : ℂ) * y' r)
  have hy_c : ContinuousOn y (Icc 0 1) := fun r hr ↦ (hy1 r hr).continuousWithinAt
  have hy'_c : ContinuousOn y' (Icc 0 1) := fun r hr ↦ (hy2 r hr).continuousWithinAt
  have hy''_c : ContinuousOn y'' (Icc 0 1) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn hn.continuousOn)).mul hy_c
  have hy'''_c : ContinuousOn y''' (Icc 0 1) := continuousOn_const.mul
    (((Complex.continuous_ofReal.comp_continuousOn hn.continuousOn_derivWithin).mul hy_c).add
      ((Complex.continuous_ofReal.comp_continuousOn hn.continuousOn).mul hy'_c))
  have hy''_d : ∀ r ∈ Icc (0 : ℝ) 1, HasDerivWithinAt y'' (y''' r) (Icc 0 1) r := fun r hr ↦
    (((hn.hasDerivWithinAt hr).ofReal_comp.mul (hy1 r hr)).const_mul (-k ^ 2)).congr
      (fun t _ ↦ by dsimp [y'']; ring) (by dsimp [y''']; ring)
  have hφ_d : ∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt (radialPhi n k y) (radialPhiDeriv n k y r) r := by
    intro r hr; have hr0 := hr.1.ne'; have hrc := Complex.ofReal_ne_zero.mpr hr0
    have hnhds := Icc_mem_nhds hr.1 hr.2
    have hnum := (((hasDerivAt_ofReal r).fun_mul ((hy2 r (Ioo_subset_Icc_self hr)).hasDerivAt
      hnhds)).fun_sub ((hy1 r (Ioo_subset_Icc_self hr)).hasDerivAt hnhds)).congr_deriv
        (by dsimp [y', y'']; ring : 1 * y' r + (r : ℂ) * y'' r - y' r = (r : ℂ) * y'' r)
    have hden : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 3) (3 * (r : ℂ) ^ 2) r :=
      ((hasDerivAt_ofReal r).fun_pow 3).congr_deriv (by simp)
    refine ((hnum.fun_div hden (pow_ne_zero 3 hrc)).congr_of_eventuallyEq ((eventually_ne_nhds
      hr0).mono fun t ht ↦ by simp [radialPhi, ht])).congr_deriv ?_
    simp only [radialPhiDeriv, hr0, ↓reduceIte, y'']; field_simp [hrc]
  have hφ'_c : ContinuousOn (radialPhiDeriv n k y) (Ioo 0 1) := fun r hr ↦ by
    have hco : ContinuousWithinAt (fun t : ℝ ↦ (t : ℂ)) (Ioo 0 1) r :=
      Complex.continuous_ofReal.continuousWithinAt
    refine ((((hco.pow 2).mul ((hy''_c r (Ioo_subset_Icc_self hr)).mono Ioo_subset_Icc_self)).sub
      ((continuousWithinAt_const (b := (3 : ℂ))).mul ((hco.mul ((hy'_c r
        (Ioo_subset_Icc_self hr)).mono Ioo_subset_Icc_self)).sub ((hy_c r
        (Ioo_subset_Icc_self hr)).mono Ioo_subset_Icc_self)))).div (hco.pow 4)
        (pow_ne_zero 4 (Complex.ofReal_ne_zero.mpr hr.1.ne'))).congr_of_eventuallyEq
      (eventually_nhdsWithin_of_forall fun t ht ↦ by simp [radialPhiDeriv, ht.1.ne', y', y''])
      (by simp [radialPhiDeriv, hr.1.ne', y', y''])
  have hy''0 : y'' 0 = 0 := by simp [y'', hy0]
  have hy'''0 : y''' 0 = 3 * c0 := by dsimp [y''', y', c0]; rw [hy0, hdy0]; ring
  have hasymp : ∀ ε > 0, ∃ δ > 0, δ ≤ 1 ∧ ∀ r ∈ Ioc (0 : ℝ) δ,
      ‖radialPhi n k y r - c0‖ ≤ ε ∧ ‖(r : ℂ) * radialPhiDeriv n k y r‖ ≤ 2 * ε := by
    intro ε hε; obtain ⟨δ0, hδ0_pos, hδ0⟩ := Metric.continuousWithinAt_iff.mp
      (hy'''_c 0 ⟨le_rfl, zero_le_one⟩) ε hε
    refine ⟨min (δ0 / 2) 1, lt_min (by linarith) zero_lt_one, min_le_right _ _, fun r hr ↦ ?_⟩
    have hr0 := hr.1; have hr1 := hr.2.trans (min_le_right _ _)
    have hrδ0 : r < δ0 := by have := hr.2.trans (min_le_left _ _); linarith
    have he_bd : ∀ t ∈ Icc (0 : ℝ) r, ‖y'' t - y''' 0 * (t : ℂ)‖ ≤ ε * t := fun t ht ↦ by
      simpa using norm_sub_zero_le_of_deriv_bound (fun s ↦ y'' s - y''' 0 * (s : ℂ))
        (fun s ↦ y''' s - y''' 0) 0 (fun s hs ↦ ((hy''_d s hs).sub
          ((hasDerivAt_ofReal s).hasDerivWithinAt.const_mul _)).congr_deriv (by ring))
        (hy'''_c.sub continuousOn_const) (by simp [hy''0]) ⟨ht.1, ht.2.trans hr1⟩ fun s hs ↦ by
          simpa only [dist_eq_norm, pow_zero, mul_one] using (hδ0 ⟨hs.1.le,
            hs.2.trans (ht.2.trans hr1)⟩ (by rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
                                             exact (hs.2.trans ht.2).trans_lt hrδ0)).le
    have hrem_bd : ‖(r : ℂ) * y' r - y r - c0 * (r : ℂ) ^ 3‖ ≤ ε * r ^ 3 / 3 :=
      (norm_sub_zero_le_of_deriv_bound (fun s : ℝ ↦ (s : ℂ) * y' s - y s - c0 * (s : ℂ) ^ 3)
        (fun t : ℝ ↦ (t : ℂ) * (y'' t - y''' 0 * (t : ℂ))) 2 (fun t ht ↦ by
          have hp3 : HasDerivWithinAt (fun s : ℝ ↦ c0 * (s : ℂ) ^ 3)
              (y''' 0 * (t : ℂ) ^ 2) (Icc 0 1) t :=
            (((hasDerivAt_pow 3 (t : ℂ)).scomp_hasDerivWithinAt t
              (hasDerivAt_ofReal t).hasDerivWithinAt).const_mul c0).congr_deriv
              (by rw [hy'''0, smul_eq_mul]; ring)
          exact ((((hasDerivAt_ofReal t).hasDerivWithinAt.mul (hy2 t ht)).sub (hy1 t ht)).sub
            hp3).congr_deriv (by ring))
        (Complex.continuous_ofReal.continuousOn.mul (hy''_c.sub (continuousOn_const.mul
          Complex.continuous_ofReal.continuousOn))) (by simp [hy0]) ⟨hr0.le, hr1⟩ fun s hs ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
          exact (mul_le_mul_of_nonneg_left (he_bd s ⟨hs.1.le, hs.2⟩) hs.1.le).trans_eq (by ring)
        ).trans_eq (by ring)
    have hrc := Complex.ofReal_ne_zero.mpr hr0.ne'; have hr3 : 0 < r ^ 3 := by positivity
    refine ⟨?_, ?_⟩
    · rw [show radialPhi n k y r - c0 = ((r : ℂ) * y' r - y r - c0 * (r : ℂ) ^ 3) / (r : ℂ) ^ 3 by
          simp only [radialPhi, hr0.ne', ↓reduceIte, y', c0]; field_simp [hrc],
        norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      exact (div_le_div_of_nonneg_right hrem_bd hr3.le).trans
        (by rw [show (ε * r ^ 3 / 3) / r ^ 3 = ε / 3 by field_simp [hr3.ne']]; linarith)
    · rw [show (r : ℂ) * radialPhiDeriv n k y r = ((r : ℂ) ^ 2 * (y'' r - y''' 0 * (r : ℂ)) -
          3 * ((r : ℂ) * y' r - y r - c0 * (r : ℂ) ^ 3)) / (r : ℂ) ^ 3 by
          simp only [radialPhiDeriv, hr0.ne', ↓reduceIte, y', y'', hy'''0]; field_simp [hrc]; ring,
        norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
      have hnum : ‖(r : ℂ) ^ 2 * (y'' r - y''' 0 * (r : ℂ)) -
            3 * ((r : ℂ) * y' r - y r - c0 * (r : ℂ) ^ 3)‖ ≤ 2 * ε * r ^ 3 :=
        (norm_sub_le _ _).trans <| by
          simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le,
            Complex.norm_ofNat]
          have := he_bd r ⟨hr0.le, le_rfl⟩; nlinarith
      exact (div_le_div_of_nonneg_right hnum hr3.le).trans_eq (by field_simp [hr3.ne'])
  refine ⟨hφ_d, hφ'_c, fun r hr ↦ ?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le hr.1 with rfl | hr_pos
    · rw [ContinuousWithinAt, show radialPhi n k y 0 = c0 by simp [radialPhi, c0],
        Metric.tendsto_nhdsWithin_nhds]
      intro ε hε; obtain ⟨δ, hδ_pos, _, hbd⟩ := hasymp (ε / 2) (by positivity)
      refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩; rcases eq_or_lt_of_le ht.1 with rfl | ht0
      · simpa [radialPhi, c0] using hε
      · rw [dist_eq_norm]; exact (hbd t ⟨ht0, (by simpa [Real.dist_eq, abs_of_pos ht0] using
          hdist : t < δ).le⟩).1.trans_lt (half_lt_self hε)
    · exact (hφ_d r ⟨hr_pos, hr.2⟩).continuousAt.continuousWithinAt
  · rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
    obtain ⟨δ, hδ_pos, _, hbd⟩ := hasymp (ε / 3) (by positivity)
    refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩; rw [dist_zero_right]
    exact (hbd t ⟨ht.1, (by simpa [Real.dist_eq, abs_of_pos ht.1] using hdist :
      t < δ).le⟩).2.trans_lt (by linarith)
  · obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hy'''_c
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
    have hb2 : ∀ t ∈ Icc (0 : ℝ) 1, ‖y'' t‖ ≤ M * t := fun t ht ↦ by
      simpa using norm_sub_zero_le_of_deriv_bound y'' y''' 0 hy''_d hy'''_c hy''0 ht
        fun s hs ↦ by simpa using hM s ⟨hs.1.le, hs.2.trans ht.2⟩
    have hb1 : ∀ t ∈ Icc (0 : ℝ) 1, ‖y' t - 1‖ ≤ (M / 2) * t ^ 2 := fun t ht ↦
      (norm_sub_zero_le_of_deriv_bound (fun s ↦ y' s - 1) y'' 1
        (fun s hs ↦ (hy2 s hs).sub_const 1) hy''_c (by dsimp [y']; rw [hdy0, sub_self]) ht
        fun s hs ↦ by simpa using hb2 s ⟨hs.1.le, hs.2.trans ht.2⟩).trans_eq (by ring)
    refine ⟨M / 6, by positivity, fun r hr ↦ ?_⟩
    have hrem : ‖y r - (r : ℂ)‖ ≤ (M / 6) * r ^ 3 :=
      (norm_sub_zero_le_of_deriv_bound (fun t ↦ y t - (t : ℂ)) (fun t ↦ y' t - 1) 2
        (fun t ht ↦ (hy1 t ht).sub (hasDerivAt_ofReal t).hasDerivWithinAt)
        (hy'_c.sub continuousOn_const) (by simp [hy0]) ⟨hr.1.le, hr.2⟩
        fun t ht ↦ hb1 t ⟨ht.1.le, ht.2.trans hr.2⟩).trans_eq (by ring)
    have hrc := Complex.ofReal_ne_zero.mpr hr.1.ne'
    rw [show y r / (r : ℂ) - 1 = (y r - (r : ℂ)) / (r : ℂ) by field_simp [hrc],
      norm_div, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact (div_le_div_of_nonneg_right hrem hr.1.le).trans_eq (by field_simp [hr.1.ne'])

/-- Full `C²` regularity on the entire open unit ball `Metric.ball 0 1` (including at `x = 0`) of
`radialTEPLift y` for any admissible refractive index `n ∈ C¹[0, 1] ∩ W^{2,2}(0, 1)`. -/
theorem contDiffOn_radialTEPLift {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {k : ℂ} {y : ℝ → ℂ} (hy : IsRadialTEPSol n k y) :
    ContDiffOn ℝ 2 (radialTEPLift y) (Metric.ball 0 1) := by
  classical
  let B : Set E3 := Metric.ball (0 : E3) 1; let φ := radialPhi n k y; let φ' := radialPhiDeriv n k y
  let c0 : ℂ := -k ^ 2 * (n 0 : ℂ) / 3
  obtain ⟨hφ_d, hφ'_c, hφ_c, hφ'_lim, ⟨M, _, hy_bd⟩⟩ := radialTEPLift_slope_bounds hn hy
  obtain ⟨hy1, _, _, hdy0⟩ := isRadialTEPSol_iff.mp hy
  let w : E3 → ℂ := radialTEPLift y; let w' : E3 → E3 →L[ℝ] ℂ := fun x ↦ φ ‖x‖ • innerComplexSL x
  let term2 : E3 → E3 →L[ℝ] (E3 →L[ℝ] ℂ) := fun x ↦
    if x = 0 then 0 else (φ' ‖x‖ / (‖x‖ : ℂ)) • ((innerSL ℝ x).smulRight (innerComplexSL x))
  let w'' : E3 → E3 →L[ℝ] (E3 →L[ℝ] ℂ) := fun x ↦ φ ‖x‖ • innerComplexSL + term2 x
  have hw_fd : ∀ x ∈ B, HasFDerivAt w (w' x) x := fun x hx ↦ by
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]; intro ε hε
      refine ⟨min (ε / (M + 1)) 1, lt_min (by positivity) zero_lt_one, fun z hz ↦ ?_⟩
      rcases eq_or_ne z 0 with rfl | hz0
      · simp [hε]
      · have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        have hz_lt : ‖z‖ < min (ε / (M + 1)) 1 := by simpa [dist_zero_right] using hz
        rw [dist_zero_right, Real.norm_of_nonneg (by positivity), sub_zero,
          show w z - w 0 - w' 0 z = y ‖z‖ / (‖z‖ : ℂ) - 1 by
            simp [w, radialTEPLift_of_ne_zero _ hz0, hdy0, w']]
        calc ‖z‖⁻¹ * ‖y ‖z‖ / (‖z‖ : ℂ) - 1‖
            ≤ ‖z‖⁻¹ * (M * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left
              (hy_bd ‖z‖ ⟨hzn_pos, hz_lt.le.trans (min_le_right _ _)⟩) (by positivity)
          _ ≤ (M + 1) * ‖z‖ := by
              rw [show ‖z‖⁻¹ * (M * ‖z‖ ^ 2) = M * ‖z‖ by field_simp [hzn_pos.ne']]
              nlinarith [norm_nonneg z]
          _ < ε := (mul_lt_mul_of_pos_left (hz_lt.trans_le (min_le_left _ _))
              (by positivity)).trans_eq (mul_div_cancel₀ ε (by positivity))
    · have hnorm : ‖x‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.mpr hx0, mem_ball_zero_iff.mp hx⟩
      have hxc := Complex.ofReal_ne_zero.mpr hnorm.1.ne'
      have hslope := (((hy1 ‖x‖ (Ioo_subset_Icc_self hnorm)).hasDerivAt
        (Icc_mem_nhds hnorm.1 hnorm.2)).fun_div (hasDerivAt_ofReal ‖x‖) hxc).congr_deriv
          (by field_simp [hxc] : (derivWithin y (Icc 0 1) ‖x‖ * (‖x‖ : ℂ) - y ‖x‖ * 1) /
            (‖x‖ : ℂ) ^ 2 = ((‖x‖ : ℂ) * derivWithin y (Icc 0 1) ‖x‖ - y ‖x‖) / (‖x‖ : ℂ) ^ 2)
      refine ((hslope.hasFDerivAt.comp x (TauCeti.hasFDerivAt_norm_of_ne hx0)).congr_of_eventuallyEq
        ((eventually_ne_nhds hx0).mono fun z hz ↦ radialTEPLift_of_ne_zero y hz)).congr_fderiv ?_
      ext u; simp only [w', smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, innerComplexSL_apply, coe_innerSL_apply,
        Complex.real_smul, smul_eq_mul, φ, radialPhi, hnorm.1.ne', ↓reduceIte]
      push_cast; field_simp [hxc]
  have hφ_c0 : ContinuousWithinAt (fun z : E3 ↦ φ ‖z‖) B 0 :=
    (by simpa only [norm_zero] using hφ_c 0 ⟨le_rfl, zero_lt_one⟩ :
      ContinuousWithinAt φ (Ico 0 1) ‖(0 : E3)‖).comp
      (continuous_norm (E := E3)).continuousWithinAt fun z hz ↦
        ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩
  have hw'_fd : ∀ x ∈ B, HasFDerivAt w' (w'' x) x := fun x hx ↦ by
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [hasFDerivAt_iff_tendsto, Metric.tendsto_nhds_nhds]; intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhds_nhds.mp (show
        Tendsto (fun z : E3 ↦ φ ‖z‖) (𝓝 0) (𝓝 c0) by
          simpa [ContinuousAt, φ, radialPhi, c0] using
            (hφ_c0.continuousAt (Metric.ball_mem_nhds 0 zero_lt_one)).tendsto) ε hε
      refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩; rcases eq_or_ne z 0 with rfl | hz0
      · simp [hε]
      · have hle : ‖w' z - w' 0 - w'' 0 z‖ ≤ ‖φ ‖z‖ - c0‖ * ‖z‖ := by
          rw [show w' z - w' 0 - w'' 0 z = (φ ‖z‖ - c0) • innerComplexSL z by
            ext u; simp [w', w'', term2, φ, radialPhi, c0, sub_smul]]
          exact (norm_smul _ _).le.trans (mul_le_mul_of_nonneg_left (norm_innerComplexSL_le z)
            (norm_nonneg _))
        have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        rw [dist_zero_right, Real.norm_of_nonneg (by positivity), sub_zero]
        calc ‖z‖⁻¹ * ‖w' z - w' 0 - w'' 0 z‖
            ≤ ‖z‖⁻¹ * (‖φ ‖z‖ - c0‖ * ‖z‖) := mul_le_mul_of_nonneg_left hle (by positivity)
          _ < ε := by rw [show ‖z‖⁻¹ * (‖φ ‖z‖ - c0‖ * ‖z‖) = ‖φ ‖z‖ - c0‖ by
              field_simp [hzn_pos.ne']]; simpa [dist_eq_norm] using hδ hz
    · have hnorm : ‖x‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.mpr hx0, mem_ball_zero_iff.mp hx⟩
      have hφ_fd :
          HasFDerivAt (fun z : E3 ↦ φ ‖z‖) ((φ' ‖x‖ / (‖x‖ : ℂ)) • innerComplexSL x) x := by
        refine ((hφ_d ‖x‖ hnorm).hasFDerivAt.comp x
          (TauCeti.hasFDerivAt_norm_of_ne hx0)).congr_fderiv ?_
        ext u; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
          smul_apply, innerComplexSL_apply, coe_innerSL_apply, Complex.real_smul, smul_eq_mul]
        push_cast; ring
      refine (hφ_fd.smul (innerComplexSL.hasFDerivAt (x := x))).congr_fderiv ?_
      ext u v; simp only [w'', term2, hx0, ↓reduceIte, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, innerComplexSL_apply, coe_innerSL_apply,
        Complex.real_smul, smul_eq_mul]; ring
  have hw''_c : ContinuousOn w'' B := fun x hx ↦ by
    rcases eq_or_ne x 0 with rfl | hx0
    · have h2 : Tendsto term2 (𝓝[B] (0 : E3)) (𝓝 0) := by
        rw [Metric.tendsto_nhdsWithin_nhds]; intro ε hε
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.tendsto_nhdsWithin_nhds.mp hφ'_lim ε hε
        refine ⟨δ, hδ_pos, fun z hz hzd ↦ ?_⟩; rcases eq_or_ne z 0 with rfl | hz0
        · simpa [term2] using hε
        · have hzn_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
          have hnorm_t : ‖term2 z‖ ≤ ‖(‖z‖ : ℂ) * φ' ‖z‖‖ := by
            simp only [term2, hz0, ↓reduceIte, norm_smul, norm_div, Complex.norm_real,
              Real.norm_of_nonneg hzn_pos.le, ContinuousLinearMap.norm_smulRight_apply,
              innerSL_apply_norm]
            refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_innerComplexSL_le z)
              hzn_pos.le) (by positivity)).trans_eq ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hzn_pos.le]
            field_simp [hzn_pos.ne']
          have hlt := hδ ⟨hzn_pos, mem_ball_zero_iff.mp hz⟩ (by
            simpa [Real.dist_eq, abs_of_nonneg hzn_pos.le, dist_zero_right] using hzd)
          rw [dist_zero_right] at hlt ⊢; exact hnorm_t.trans_lt hlt
      exact (hφ_c0.smul continuousWithinAt_const).add
        (by simpa [ContinuousWithinAt, term2] using h2)
    · have hopen : IsOpen (B \ {0}) := Metric.isOpen_ball.sdiff isClosed_singleton
      have hmaps : MapsTo (fun z : E3 ↦ ‖z‖) (B \ {0}) (Ioo 0 1) :=
        fun z hz ↦ ⟨norm_pos_iff.mpr hz.2, mem_ball_zero_iff.mp hz.1⟩
      have hraw_c : ContinuousOn (fun z : E3 ↦ φ ‖z‖ • innerComplexSL +
          (φ' ‖z‖ / (‖z‖ : ℂ)) • ((innerSL ℝ z).smulRight (innerComplexSL z))) (B \ {0}) :=
        (((hφ_c.mono Ioo_subset_Ico_self).comp continuous_norm.continuousOn hmaps).smul
          continuousOn_const).add (((hφ'_c.comp continuous_norm.continuousOn hmaps).div
            (Complex.continuous_ofReal.comp continuous_norm).continuousOn
            fun z hz ↦ Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz.2)).smul
          continuous_innerOuter.continuousOn)
      exact (hraw_c x ⟨hx, hx0⟩).continuousAt (hopen.mem_nhds ⟨hx, hx0⟩)
        |>.continuousWithinAt.congr_of_eventuallyEq (EventuallyEq.symm <|
          (mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds ⟨hx, hx0⟩)) |> eventually_of_mem <|
            fun z hz ↦ by have hz0 : z ≠ 0 := hz.2; simp [w'', term2, hz0])
        (by simp [w'', term2, hx0])
  have hw'_cd1 : ContDiffOn ℝ 1 w' B := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ) + 1 from rfl,
      contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
    exact ⟨fun x hx ↦ (hw'_fd x hx).differentiableAt.differentiableWithinAt, by simp,
      (contDiffOn_zero.mpr hw''_c).congr fun x hx ↦ (hw'_fd x hx).fderiv⟩
  rw [show (2 : ℕ∞ω) = (1 : ℕ) + 1 from rfl,
    contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
  exact ⟨fun x hx ↦ (hw_fd x hx).differentiableAt.differentiableWithinAt, by simp,
    hw'_cd1.congr fun x hx ↦ (hw_fd x hx).fderiv⟩

private lemma eq_zero_at_zero_of_ball_sdiff {F : E3 → ℂ}
    (hF_c : ContinuousWithinAt F (Metric.ball (0 : E3) 1) 0)
    (hF_ne : ∀ z ∈ Metric.ball (0 : E3) 1 \ {0}, F z = 0) : F 0 = 0 := by
  let e0 : E3 := EuclideanSpace.single 0 1; have he0 : ‖e0‖ = 1 := by simp [e0]
  have he0_ne : e0 ≠ 0 := norm_ne_zero_iff.mp (by rw [he0]; exact one_ne_zero)
  have hγ0 : ContinuousAt (fun t : ℝ ↦ t • e0) 0 :=
    (continuous_id.smul continuous_const).continuousAt
  have hγ_tend : Tendsto (fun t : ℝ ↦ t • e0) (𝓝[>] 0) (𝓝[Metric.ball (0 : E3) 1] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using hγ0.tendsto.mono_left nhdsWithin_le_nhds,
      (Ioo_mem_nhdsGT zero_lt_one) |> eventually_of_mem <| fun t ht ↦ by
        rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1.le, he0, mul_one]; exact ht.2⟩
  refine tendsto_nhds_unique (hF_c.tendsto.comp hγ_tend) (tendsto_const_nhds.congr' ?_)
  exact (Ioo_mem_nhdsGT zero_lt_one) |> eventually_of_mem <| fun t ht ↦ (hF_ne (t • e0) ⟨by
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg ht.1.le, he0, mul_one]; exact ht.2,
    smul_ne_zero ht.1.ne' he0_ne⟩).symm

/-- Full PDE satisfaction `Δ (radialTEPLift y) x + k² n(‖x‖) (radialTEPLift y) x = 0` at every
point `x ∈ Metric.ball 0 1` (including `x = 0`). -/
theorem laplacian_radialTEPLift_ball {n : ℝ → ℝ} (hn : IsAdmissibleRefractiveIndex n)
    {k : ℂ} {y : ℝ → ℂ} (hy : IsRadialTEPSol n k y) {x : E3} (hx : x ∈ Metric.ball (0 : E3) 1) :
    Δ (radialTEPLift y) x + k ^ 2 * (n ‖x‖ : ℂ) * radialTEPLift y x = 0 := by
  let B : Set E3 := Metric.ball (0 : E3) 1
  let F : E3 → ℂ := fun z ↦ Δ (radialTEPLift y) z + k ^ 2 * (n ‖z‖ : ℂ) * radialTEPLift y z
  have hF_ball : ∀ z ∈ B \ {0}, F z = 0 := fun z hz ↦ by
    have hzn : ‖z‖ ∈ Ioo (0 : ℝ) 1 := ⟨norm_pos_iff.mpr hz.2, mem_ball_zero_iff.mp hz.1⟩
    have hy1 := (isRadialTEPSol_iff.mp hy).1; have hy2 := (isRadialTEPSol_iff.mp hy).2.1
    have hdy_eq : deriv y =ᶠ[𝓝 ‖z‖] derivWithin y (Icc 0 1) :=
      (isOpen_Ioo.mem_nhds hzn) |> eventually_of_mem <| fun t ht ↦
        ((hy1 t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv
    have hd2y : deriv (deriv y) ‖z‖ = -k ^ 2 * (n ‖z‖ : ℂ) * y ‖z‖ := by
      rw [hdy_eq.deriv_eq]
      exact ((hy2 ‖z‖ (Ioo_subset_Icc_self hzn)).hasDerivAt (Icc_mem_nhds hzn.1 hzn.2)).deriv
    have hzc := Complex.ofReal_ne_zero.mpr hzn.1.ne'
    dsimp [F]; rw [radialTEPLift_def]; dsimp only
    rw [laplacian_radialLift_ball (derivWithin y (Icc 0 1) 0)
      (contDiffOn_of_isRadialTEPSol hn hy) hz, hd2y, radialLift_of_ne_zero _ _ hz.2]
    field_simp [hzc]; ring
  rcases eq_or_ne x 0 with rfl | hx0
  · have hw_cd := contDiffOn_radialTEPLift hn hy
    have hn_c : ContinuousOn (fun z : E3 ↦ (n ‖z‖ : ℂ)) B :=
      Complex.continuous_ofReal.comp_continuousOn (hn.continuousOn.comp continuous_norm.continuousOn
        fun z hz ↦ ⟨norm_nonneg z, (mem_ball_zero_iff.mp hz).le⟩)
    exact eq_zero_at_zero_of_ball_sdiff (((hw_cd.continuousOn_laplacian Metric.isOpen_ball).add
      ((continuousOn_const.mul hn_c).mul hw_cd.continuousOn)) 0 (Metric.mem_ball_self zero_lt_one))
      hF_ball
  · exact hF_ball x ⟨hx, hx0⟩

/-! ### Smoothness, PDE Satisfaction, and Boundary Values of `radialHelmholtzBallSol` -/

private noncomputable def evenSincSeries : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ fun m ↦ (-1 : ℂ) ^ m / ((2 * m + 1).factorial : ℂ)

private noncomputable def evenSinc : ℂ → ℂ := evenSincSeries.sum

private lemma evenSincSeries_radius_eq_top : evenSincSeries.radius = ⊤ := by
  refine FormalMultilinearSeries.ofScalars_radius_eq_top_of_tendsto ℂ _
    (Eventually.of_forall fun m ↦ div_ne_zero (pow_ne_zero m (by norm_num))
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))) ?_
  refine squeeze_zero (fun _ ↦ by positivity) (fun m ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
  rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div, Complex.norm_natCast,
    norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div, Complex.norm_natCast,
    inv_div_inv, show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega,
    Nat.factorial_succ (2 * m + 2), Nat.factorial_succ (2 * m + 1)]
  have h1 : ((2 * m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have h2 : ((2 * m + 3 : ℕ) : ℝ) ≠ 0 := by positivity
  have h3 : ((2 * m + 1).factorial : ℝ) ≠ 0 := by positivity
  push_cast at h1 h2 ⊢
  calc ((2 * m + 1).factorial : ℝ) /
        (((2 * (m : ℝ) + 2 + 1) * ((2 * (m : ℝ) + 1 + 1) * ((2 * m + 1).factorial : ℝ))))
      = ((2 * (m : ℝ) + 2) * (2 * (m : ℝ) + 3))⁻¹ := by field_simp [h1, h2, h3]; ring
    _ ≤ ((m : ℝ) + 1)⁻¹ := by rw [inv_le_inv₀ (by positivity) (by positivity)]; nlinarith
    _ = 1 / ((m : ℝ) + 1) := (one_div _).symm

private lemma evenSinc_sq (z : ℂ) : evenSinc (z ^ 2) = complexSinc z := by
  have hsum : HasSum (fun m : ℕ ↦ evenSincSeries m fun _ ↦ z ^ 2) (evenSinc (z ^ 2)) :=
    evenSincSeries.hasSum (by rw [evenSincSeries_radius_eq_top]; simp)
  rcases eq_or_ne z 0 with rfl | hz
  · have h0 : HasSum (fun m : ℕ ↦ evenSincSeries m fun _ ↦ (0 : ℂ) ^ 2) 1 := by
      rw [show (1 : ℂ) = evenSincSeries 0 fun _ ↦ (0 : ℂ) ^ 2 by simp [evenSincSeries]]
      exact hasSum_single (0 : ℕ) fun m hm ↦ by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm; simp [evenSincSeries]
    rw [hsum.unique h0]; simp
  · refine mul_left_cancel₀ hz ?_; rw [mul_complexSinc]
    refine ((Complex.hasSum_sin z).unique ?_).symm
    convert hsum.mul_left z using 1; ext m
    simp only [evenSincSeries, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
    rw [← pow_mul, pow_succ', mul_div_assoc]; ring

/-- Global `C^∞` smoothness of `radialHelmholtzBallSol c k` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem contDiff_radialHelmholtzBallSol (c k : ℂ) :
    ContDiff ℝ ⊤ (radialHelmholtzBallSol c k) := by
  rw [show radialHelmholtzBallSol c k =
      fun x : E3 ↦ c * evenSinc (k ^ 2 * ((‖x‖ ^ 2 : ℝ) : ℂ)) by
    ext x; simp only [radialHelmholtzBallSol_def, ← evenSinc_sq (k * (‖x‖ : ℂ))]
    congr 2; push_cast; ring]
  have han : AnalyticOnNhd ℂ evenSinc univ := fun w _ ↦
    (evenSincSeries.hasFPowerSeriesOnBall
      (evenSincSeries_radius_eq_top ▸ ENNReal.zero_lt_top)).analyticAt_of_mem
      (by rw [evenSincSeries_radius_eq_top]; simp)
  exact contDiff_const.mul ((han.restrictScalars (𝕜 := ℝ)).contDiff.comp
    (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_norm_sq ℝ))))

private noncomputable def radialHelmholtz1D (c k : ℂ) (r : ℝ) : ℂ :=
  c * (r : ℂ) * complexSinc (k * (r : ℂ))

private lemma hasDerivAt_radialHelmholtz1D (c k : ℂ) (r : ℝ) :
    HasDerivAt (radialHelmholtz1D c k) (c * Complex.cos (k * (r : ℂ))) r := by
  by_cases hk : k = 0
  · subst hk; rw [show radialHelmholtz1D c 0 = fun t : ℝ ↦ c * (t : ℂ) by
      ext t; simp [radialHelmholtz1D]]; simpa using (hasDerivAt_ofReal r).const_mul c
  · rw [show radialHelmholtz1D c k = fun t : ℝ ↦ (c / k) * Complex.sin (k * (t : ℂ)) by
      ext t; rw [radialHelmholtz1D, ← mul_complexSinc (k * (t : ℂ))]; field_simp [hk]]
    have hsin : HasDerivAt (fun t : ℝ ↦ Complex.sin (k * (t : ℂ)))
        (k * Complex.cos (k * (r : ℂ))) r := by
      simpa [Function.comp_def, smul_eq_mul, mul_comm] using
        (Complex.hasDerivAt_sin (k * (r : ℂ))).scomp r ((hasDerivAt_ofReal r).const_mul k)
    exact (hsin.const_mul (c / k)).congr_deriv (by field_simp [hk])

private lemma contDiff_radialHelmholtz1D (c k : ℂ) : ContDiff ℝ 2 (radialHelmholtz1D c k) := by
  have hcos : ContDiff ℝ 1 (fun r : ℝ ↦ c * Complex.cos (k * (r : ℂ))) :=
    contDiff_const.mul ((Complex.analyticOnNhd_cos.restrictScalars (𝕜 := ℝ)).contDiff.comp
      (contDiff_const.mul Complex.ofRealCLM.contDiff))
  rw [← contDiffOn_univ, show (2 : ℕ∞ω) = (1 : ℕ) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_univ]
  exact ⟨fun r _ ↦ (hasDerivAt_radialHelmholtz1D c k r).differentiableAt.differentiableWithinAt,
    by simp, (funext fun r ↦ (hasDerivAt_radialHelmholtz1D c k r).deriv) ▸ hcos.contDiffOn⟩

private lemma radialHelmholtzBallSol_eventuallyEq_radialLift (c k : ℂ) {z : E3} (hz : z ≠ 0) :
    radialHelmholtzBallSol c k =ᶠ[𝓝 z] radialLift (radialHelmholtz1D c k) c :=
  (eventually_ne_nhds hz).mono fun w hw ↦ by
    have hwc := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
    simp [radialHelmholtzBallSol, radialLift_of_ne_zero _ _ hw, radialHelmholtz1D]; field_simp [hwc]

/-- Global Helmholtz PDE satisfaction `Δ (radialHelmholtzBallSol c k) x + k² v(x) = 0` on
`EuclideanSpace ℝ (Fin 3)` (including `x = 0`). -/
theorem laplacian_radialHelmholtzBallSol (c k : ℂ) (x : E3) :
    Δ (radialHelmholtzBallSol c k) x + k ^ 2 * radialHelmholtzBallSol c k x = 0 := by
  let F : E3 → ℂ := fun z ↦ Δ (radialHelmholtzBallSol c k) z + k ^ 2 * radialHelmholtzBallSol c k z
  have hF_ne : ∀ z : E3, z ≠ 0 → F z = 0 := fun z hz ↦ by
    have hlap := (InnerProductSpace.laplacian_congr_nhds
      (radialHelmholtzBallSol_eventuallyEq_radialLift c k hz)).eq_of_nhds
    rw [laplacian_radialLift_of_ne_zero (radialHelmholtz1D c k) c hz
      (contDiff_radialHelmholtz1D c k).contDiffAt] at hlap
    have hd2 : deriv (deriv (radialHelmholtz1D c k)) ‖z‖ = -k ^ 2 * radialHelmholtz1D c k ‖z‖ := by
      rw [funext fun r ↦ (hasDerivAt_radialHelmholtz1D c k r).deriv]
      have hcos : HasDerivAt (fun t : ℝ ↦ c * Complex.cos (k * (t : ℂ)))
          (c * (k * -Complex.sin (k * (‖z‖ : ℂ)))) ‖z‖ := by
        simpa [Function.comp_def, smul_eq_mul] using ((Complex.hasDerivAt_cos
          (k * (‖z‖ : ℂ))).scomp ‖z‖ ((hasDerivAt_ofReal ‖z‖).const_mul k)).const_mul c
      rw [hcos.deriv, radialHelmholtz1D, ← mul_complexSinc (k * (‖z‖ : ℂ))]; ring
    have hzc := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
    dsimp [F]; rw [hlap, hd2, radialHelmholtz1D, radialHelmholtzBallSol]; field_simp [hzc]; ring
  rcases eq_or_ne x 0 with rfl | hx0
  · have hv_cd := (contDiff_radialHelmholtzBallSol c k).of_le (by simp : (2 : ℕ∞ω) ≤ ⊤)
    exact eq_zero_at_zero_of_ball_sdiff (hv_cd.continuous_laplacian.add
      (continuous_const.mul hv_cd.continuous) |>.continuousAt.continuousWithinAt)
      fun z hz ↦ hF_ne z hz.2
  · exact hF_ne x hx0

/-- Outward radial Fréchet derivative of `radialHelmholtzBallSol c k` on `Metric.sphere 0 1` equals
`c * cos k - c * sinc k`. -/
theorem fderiv_radialHelmholtzBallSol_sphere (c k : ℂ) {x : E3}
    (hx : x ∈ Metric.sphere (0 : E3) 1) :
    fderiv ℝ (radialHelmholtzBallSol c k) x x = c * Complex.cos k - c * complexSinc k := by
  have hx0 : x ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [mem_sphere_zero_iff_norm.mp hx]; exact one_ne_zero)
  rw [(radialHelmholtzBallSol_eventuallyEq_radialLift c k hx0).fderiv_eq,
    fderiv_radialLift_sphere_apply c (hasDerivAt_radialHelmholtz1D c k 1) hx]
  simp [radialHelmholtz1D]

/-- Outward radial Fréchet derivative within `Metric.closedBall 0 1` of
`radialHelmholtzBallSol c k` at `x ∈ Metric.sphere 0 1`. -/
theorem fderivWithin_radialHelmholtzBallSol_closedBall (c k : ℂ) {x : E3}
    (hx : x ∈ Metric.sphere (0 : E3) 1) :
    fderivWithin ℝ (radialHelmholtzBallSol c k) (Metric.closedBall (0 : E3) 1) x x =
      c * Complex.cos k - c * complexSinc k := by
  rw [(((contDiff_radialHelmholtzBallSol c k).differentiable (by simp)).differentiableAt
    ).fderivWithin (uniqueDiffOn_unitClosedBall x (Metric.sphere_subset_closedBall hx))]
  exact fderiv_radialHelmholtzBallSol_sphere c k hx

/-! ### Equivalence of `IsRadialBallTEPSol` (`trB1`–`trB4`) and `IsTransmissionEigenvalue` -/

private lemma complexSinc_ne_zero_or_cos_ne_zero (k : ℂ) :
    complexSinc k ≠ 0 ∨ Complex.cos k ≠ 0 := by
  by_contra h; push Not at h
  rcases eq_or_ne k 0 with rfl | _
  · exact (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using h.1)
  · have h1 := Complex.sin_sq_add_cos_sq k
    rw [show Complex.sin k = 0 by rw [← mul_complexSinc k, h.1, mul_zero], h.2] at h1
    norm_num at h1

private lemma radialTEPSol_end_or_deriv_ne_zero {n : ℝ → ℝ}
    (hn : IsAdmissibleRefractiveIndex n) (k : ℂ) :
    radialTEPSol n k 1 ≠ 0 ∨ derivWithin (radialTEPSol n k) (Icc 0 1) 1 ≠ 0 := by
  by_contra h; push Not at h
  obtain ⟨hy1, hy2, hy0, hdy0⟩ := isRadialTEPSol_iff.mp (isRadialTEPSol_radialTEPSol hn k)
  let δ := liouvilleDelta n; have hδ := liouvilleDelta_pos hn
  have hq0 : (fun ζ ↦ -((Real.rpow (n (liouvilleRadius n ζ)) (-(1 / 4 : ℝ)) : ℝ) : ℂ) *
      derivWithin (radialTEPSol n k) (Icc 0 1) (liouvilleRadius n ζ) +
      ((-derivWithin n (Icc (0 : ℝ) 1) (liouvilleRadius n ζ) /
      (4 * Real.rpow (n (liouvilleRadius n ζ)) (5 / 4 : ℝ)) : ℝ) : ℂ) *
      radialTEPSol n k (liouvilleRadius n ζ) -
      (slPrimitive (liouvillePotential n) ζ : ℂ) *
      (radialTEPSol n k (liouvilleRadius n ζ) *
      ((Real.rpow (n (liouvilleRadius n ζ)) (1 / 4 : ℝ) : ℝ) : ℂ))) 0 = 0 := by
    simp [liouvilleRadius_zero hn, h.1, h.2]
  have hq_delta := ((SingularSturmLiouville.eq_of_isSturmLiouvilleSol
    (memLp_slPrimitive hδ.le (memLp_liouvillePotential hn))
    (isSturmLiouvilleSol_liouvillePullback hn hy1 hy2)
    (SingularSturmLiouville.IsSturmLiouvilleSol.zero hδ.le)
    (by simp [liouvilleRadius_zero hn, h.1]) hq0) δ ⟨hδ.le, le_rfl⟩).2
  simp only [Pi.zero_apply, δ, liouvilleRadius_delta hn, hy0, hdy0, mul_one, mul_zero,
    zero_mul, add_zero, sub_zero, neg_eq_zero] at hq_delta
  exact (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos
    (hn.pos ⟨le_rfl, zero_le_one⟩) _).ne') hq_delta

/-- Forward radial reduction (`D₀(k) = 0` implies `(trB1)–(trB4)`): if `k` is a special
transmission eigenvalue for `n`, then `w = radialTEPLift (radialTEPSol n k)` and
`v = radialHelmholtzBallSol c k` (for some `c ≠ 0`) satisfy `IsRadialBallTEPSol` with
`w(0) = 1`. -/
theorem isRadialBallTEPSol_of_isTransmissionEigenvalue {n : ℝ → ℝ}
    (hn : IsAdmissibleRefractiveIndex n) {k : ℂ} (hk : IsTransmissionEigenvalue n k) :
    (∃ c : ℂ, c ≠ 0 ∧
      IsRadialBallTEPSol n k (radialTEPLift (radialTEPSol n k))
        (radialHelmholtzBallSol c k)) ∧
      radialTEPLift (radialTEPSol n k) 0 = 1 := by
  classical
  have hy := isRadialTEPSol_radialTEPSol hn k; let y := radialTEPSol n k
  rw [isTransmissionEigenvalue_iff, charFuncD0_apply] at hk
  have hD0 : complexSinc k * derivWithin y (Icc 0 1) 1 - Complex.cos k * y 1 = 0 := hk
  let c : ℂ := if complexSinc k = 0 then derivWithin y (Icc 0 1) 1 / Complex.cos k
    else y 1 / complexSinc k
  have hc_sinc : c * complexSinc k = y 1 := by
    by_cases hs : complexSinc k = 0
    · simp only [c, hs, ↓reduceIte, mul_zero]
      rw [hs, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hD0
      exact (hD0.resolve_left ((complexSinc_ne_zero_or_cos_ne_zero k).resolve_left
        (not_not.mpr hs))).symm
    · simp only [c, hs, ↓reduceIte]; field_simp [hs]
  have hc_cos : c * Complex.cos k = derivWithin y (Icc 0 1) 1 := by
    by_cases hs : complexSinc k = 0
    · have hcos := (complexSinc_ne_zero_or_cos_ne_zero k).resolve_left (not_not.mpr hs)
      simp only [c, hs, ↓reduceIte]; field_simp [hcos]
    · simp only [c, hs, ↓reduceIte]
      have heq : y 1 * Complex.cos k = complexSinc k * derivWithin y (Icc 0 1) 1 := by
        linear_combination -hD0
      field_simp [hs]; exact heq
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    rw [hc0, zero_mul] at hc_sinc hc_cos
    exact (radialTEPSol_end_or_deriv_ne_zero hn k).elim (· hc_sinc.symm) (· hc_cos.symm)
  refine ⟨⟨c, hc_ne, ?_⟩, radialTEPLift_radialTEPSol_zero hn k⟩
  rw [isRadialBallTEPSol_iff_sphere]
  refine ⟨contDiffOn_radialTEPLift hn hy,
    (contDiff_radialHelmholtzBallSol c k).contDiffOn.of_le (by simp), fun x hx ↦ ?_,
    fun x hx ↦ laplacian_radialTEPLift_ball hn hy hx,
    fun x _ ↦ laplacian_radialHelmholtzBallSol c k x, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have hdy := (isRadialTEPSol_iff.mp hy).1 1 ⟨zero_le_one, le_rfl⟩
    exact ⟨(hasFDerivWithinAt_radialLift_closedBall (derivWithin y (Icc 0 1) 0) hdy hx
      |>.differentiableWithinAt),
      ((contDiff_radialHelmholtzBallSol c k).differentiable (by simp)).differentiableAt
        |>.differentiableWithinAt⟩
  · have hxnorm : ‖x‖ = 1 := mem_sphere_zero_iff_norm.mp hx
    have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hxnorm]; exact one_ne_zero)
    rw [radialTEPLift_of_ne_zero _ hx0, hxnorm, radialHelmholtzBallSol_of_sphere _ _ hx]
    simp only [Complex.ofReal_one, div_one]; exact hc_sinc.symm
  · have hdy := (isRadialTEPSol_iff.mp hy).1 1 ⟨zero_le_one, le_rfl⟩
    rw [radialTEPLift_def, fderivWithin_radialLift_closedBall_apply _ hdy hx,
      fderivWithin_radialHelmholtzBallSol_closedBall c k hx, hc_sinc, hc_cos]

/-- Converse radial reduction (`(trB1)–(trB4)` implies `D₀(k) = 0`): if `(radialTEPLift y,
radialHelmholtzBallSol c k)` solves `IsRadialBallTEPSol n k` with `IsRadialTEPSol n k y`, then `k`
is a special transmission eigenvalue of `n`. -/
theorem isTransmissionEigenvalue_of_isRadialBallTEPSol {n : ℝ → ℝ}
    (hn : IsAdmissibleRefractiveIndex n) {k c : ℂ} {y : ℝ → ℂ}
    (hy : IsRadialTEPSol n k y)
    (hsol : IsRadialBallTEPSol n k (radialTEPLift y) (radialHelmholtzBallSol c k)) :
    IsTransmissionEigenvalue n k := by
  obtain ⟨_, _, _, _, _, hbd_val, hbd_der⟩ := isRadialBallTEPSol_iff_sphere.mp hsol
  let e : E3 := EuclideanSpace.single 0 1; have he_norm : ‖e‖ = 1 := by simp [e]
  have he_sph : e ∈ Metric.sphere (0 : E3) 1 := mem_sphere_zero_iff_norm.mpr he_norm
  have he0 : e ≠ 0 := norm_ne_zero_iff.mp (by rw [he_norm]; exact one_ne_zero)
  have hval : y 1 = c * complexSinc k := by
    have h := hbd_val e he_sph
    rw [radialTEPLift_of_ne_zero _ he0, he_norm, radialHelmholtzBallSol_of_sphere _ _ he_sph] at h
    simpa using h
  have hder : derivWithin y (Icc 0 1) 1 = c * Complex.cos k := by
    have h := hbd_der e he_sph; have hdy := (isRadialTEPSol_iff.mp hy).1 1 ⟨zero_le_one, le_rfl⟩
    rw [radialTEPLift_def, fderivWithin_radialLift_closedBall_apply _ hdy he_sph,
      fderivWithin_radialHelmholtzBallSol_closedBall c k he_sph] at h
    linear_combination h + hval
  rw [isTransmissionEigenvalue_iff, charFuncD0_eq_of_isRadialTEPSol hn hy, hval, hder]; ring

/-- Bidirectional characterization: `k` is a special transmission eigenvalue (`D₀(k) = 0`) if and
only if `(radialTEPLift (radialTEPSol n k), radialHelmholtzBallSol c k)` solves `(trB1)–(trB4)` for
some `c ≠ 0`. -/
theorem isTransmissionEigenvalue_iff_exists_radialBallTEPSol {n : ℝ → ℝ}
    (hn : IsAdmissibleRefractiveIndex n) (k : ℂ) :
    IsTransmissionEigenvalue n k ↔
      ∃ c : ℂ, c ≠ 0 ∧
        IsRadialBallTEPSol n k (radialTEPLift (radialTEPSol n k))
          (radialHelmholtzBallSol c k) :=
  ⟨fun hk ↦ (isRadialBallTEPSol_of_isTransmissionEigenvalue hn hk).1,
   fun ⟨_, _, hsol⟩ ↦ isTransmissionEigenvalue_of_isRadialBallTEPSol hn
     (isRadialTEPSol_radialTEPSol hn k) hsol⟩

/-- Radial PDE-to-ODE reduction on `(0, 1)`: if `y` is `C²(0, 1)` and its 3D radial lift satisfies
`Δ (radialLift y y0) + k² n(‖x‖) (radialLift y y0) = 0` on `Metric.ball 0 1 \ {0}`, then `y` solves
`y''(r) + k² n(r) y(r) = 0` for every `r ∈ (0, 1)`. -/
theorem ode_of_laplacian_radialLift {n : ℝ → ℝ} {k y0 : ℂ} {y : ℝ → ℂ}
    (hy : ContDiffOn ℝ 2 y (Ioo 0 1))
    (hpde : ∀ x ∈ Metric.ball (0 : E3) 1 \ {0},
      Δ (radialLift y y0) x + k ^ 2 * (n ‖x‖ : ℂ) * radialLift y y0 x = 0)
    {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    deriv (deriv y) r + k ^ 2 * (n r : ℂ) * y r = 0 := by
  let e0 : E3 := EuclideanSpace.single 0 1; have he0 : ‖e0‖ = 1 := by simp [e0]
  let x : E3 := r • e0
  have hx_norm : ‖x‖ = r := by rw [norm_smul, Real.norm_of_nonneg hr.1.le, he0, mul_one]
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (by rw [hx_norm]; exact hr.1.ne')
  have hx_mem : x ∈ Metric.ball (0 : E3) 1 \ {0} :=
    ⟨mem_ball_zero_iff.mpr (by rw [hx_norm]; exact hr.2), hx0⟩
  have heq := hpde x hx_mem
  rw [laplacian_radialLift_ball y0 hy hx_mem, radialLift_of_ne_zero _ _ hx0, hx_norm] at heq
  have hrc := Complex.ofReal_ne_zero.mpr hr.1.ne'
  field_simp [hrc] at heq; simpa using heq

end

end Papers.arxiv_2507_16554
