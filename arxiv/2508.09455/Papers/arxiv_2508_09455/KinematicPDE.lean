module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua A. McGinnis, Xinbo Li, Toshiyuki
   Ogawa, Yoichiro Mori, "Isochronal Phase Reduction and Speed Correction of a Pulse in a
   Stochastic Kinematic Model", arXiv:2508.09455 (v1), https://arxiv.org/abs/2508.09455v1, DOI:
   https://doi.org/10.1137/25m1787720. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2508_09455.SpatialNoise
public import Papers.arxiv_2508_09455.TorusCoordinates

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Deterministic and Transformed Kinematic PDEs and Noise Shift Invariance

Deterministic and comoving kinematic PDEs on `AddCircle L`, stationary pulse manifold `𝒮`,
boundary-fixing pullback PDEs in `(x_+, x_-)` and `(θ, ρ)` coordinates, stationarity/decoupling
along `𝒮`, and distributional shift invariance of the transformed periodic Fourier noise.

## Main declarations

* **Deterministic & comoving PDEs**: `kinematicReaction`, `forwardDeriv`, `IsKinematicPulseSol`,
  `IsComovingKinematicSol`, `IsStationaryPulseProfile`, `comovingPulseManifold`,
  `isKinematicPulseSol_of_comoving`, `isComovingKinematicSol_of_stationaryPulse`,
  `isKinematicPulseSol_of_stationaryPulse`, `isStationaryPulseProfile_translate`,
  `isStationaryPulseProfile_sin`.
* **Pullback & midpoint-width PDEs**: `boundaryFixPullback`, `pullback_pde_compact`,
  `pullback_pde_excited_explicit`, `pullback_pde_relax_explicit`, `kinematicRhsWExcited`,
  `kinematicRhsWRelax`, `kinematicMidpointRhsTheta`, `kinematicMidpointRhsRho`,
  `kinematicMidpointRhsW`, `pullback_pde_midpoint_w`, `pullback_pde_midpoint_theta`,
  `pullback_pde_midpoint_rho`, `transformedPulseManifold`,
  `kinematicMidpointRhs_eq_zero_on_transformedPulseManifold`.
* **Transformed noise shift invariance**: `spatialNoiseTrunc_boundaryFixInv_eq_shifted_add`,
  `spatialNoiseTrunc_boundaryFixInv_eq_rotated`, `hasLaw_spatialNoiseTrunc_boundaryFixInv_*`,
  `integral_spatialNoiseTrunc_boundaryFixInv_mul_*`.

## Source correspondence
Anchored to `main.tex` (`arXiv:2508.09455v1`), Section 2:
`\label{PDE:Kin_Det}` (lines 379–394), `\label{PDE:Kin_Sto_co_move}` & `\label{Center_m}`
(433–462),
`\label{PDE:Kin_Sto_co_move_transformed}` (507–591), `\label{SPDE:Fully_fully_Transformed}`
(606–635), and transformed noise shift invariance (546–551, 637–665).

## Formalization Notes
None in the results formalized in this module.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2508_09455

open Set Filter Topology MeasureTheory ProbabilityTheory
open scoped NNReal Topology ProbabilityTheory

/-! ### 1. Piecewise reaction, forward derivative, and pullback calculus -/
section ReactionAndForwardDeriv
variable {L : ℝ} (hL : 0 < L)

/-- Piecewise reaction rate `g_E(u)` on `E_{(x_-, x_+)}` and `g_R(u)` elsewhere on `AddCircle L`. -/
def kinematicReaction (gE gR : ℝ → ℝ) (xMinus xPlus x : AddCircle L) (u : ℝ) : ℝ :=
  if 0 < modL hL (x - xMinus) ∧ modL hL (x - xMinus) < modL hL (xPlus - xMinus) then gE u else gR u
theorem kinematicReaction_def (gE gR : ℝ → ℝ) (xMinus xPlus x : AddCircle L) (u : ℝ) :
    kinematicReaction hL gE gR xMinus xPlus x u =
      if 0 < modL hL (x - xMinus) ∧ modL hL (x - xMinus) < modL hL (xPlus - xMinus) then
        gE u else gR u := rfl
@[simp] theorem kinematicReaction_of_mem_excited (gE gR : ℝ → ℝ) {xMinus xPlus x : AddCircle L}
    (hx : x ∈ excitedRegion hL xMinus xPlus) (u : ℝ) :
    kinematicReaction hL gE gR xMinus xPlus x u = gE u := by
  simp only [kinematicReaction_def, (excitedRegion_mem_iff_modL_sub hL xMinus xPlus x).mp hx,
    and_self, ↓reduceIte]
@[simp] theorem kinematicReaction_of_not_mem_excited (gE gR : ℝ → ℝ) {xMinus xPlus x : AddCircle L}
    (hx : x ∉ excitedRegion hL xMinus xPlus) (u : ℝ) :
    kinematicReaction hL gE gR xMinus xPlus x u = gR u := by
  simp only [kinematicReaction_def, ← excitedRegion_mem_iff_modL_sub, hx, ↓reduceIte]
@[simp] theorem kinematicReaction_of_mem_relax (gE gR : ℝ → ℝ) {xMinus xPlus x : AddCircle L}
    (hne : xPlus ≠ xMinus) (hx : x ∈ relaxRegion hL xMinus xPlus) (u : ℝ) :
    kinematicReaction hL gE gR xMinus xPlus x u = gR u :=
  kinematicReaction_of_not_mem_excited hL gE gR
    (Set.disjoint_right.mp (disjoint_excitedRegion_relaxRegion hL hne) hx) u

private lemma mem_excitedRegion_sub_iff (xMinus xPlus x s : AddCircle L) :
    x - s ∈ excitedRegion hL xMinus xPlus ↔ x ∈ excitedRegion hL (xMinus + s) (xPlus + s) := by
  simp only [excitedRegion_mem_iff_modL_sub, sub_sub, add_comm s, add_sub_add_right_eq_sub]
private lemma mem_relaxRegion_sub_iff (xMinus xPlus x s : AddCircle L) :
    x - s ∈ relaxRegion hL xMinus xPlus ↔ x ∈ relaxRegion hL (xMinus + s) (xPlus + s) := by
  simp only [relaxRegion_mem_iff_modL_sub, sub_sub, add_comm s, add_sub_add_right_eq_sub]
end ReactionAndForwardDeriv

/-- Right-sided (forward) spatial derivative `∂_x^+ f(x) = lim_{h → 0^+} (f(x+h) - f(x)) / h`. -/
def forwardDeriv (f : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin f (Ici x) x
theorem forwardDeriv_def (f : ℝ → ℝ) (x : ℝ) : forwardDeriv f x = derivWithin f (Ici x) x := rfl
/-- Evaluation of `forwardDeriv` from a right-sided `HasDerivWithinAt` witness. -/
theorem forwardDeriv_eq_of_hasDerivWithinAt {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivWithinAt f f' (Ici x) x) : forwardDeriv f x = f' :=
  hf.derivWithin (uniqueDiffWithinAt_Ici x)
/-- At any point of two-sided differentiability, `forwardDeriv` agrees with `deriv`. -/
theorem forwardDeriv_eq_deriv {f : ℝ → ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    forwardDeriv f x = deriv f x :=
  forwardDeriv_eq_of_hasDerivWithinAt hf.hasDerivAt.hasDerivWithinAt

section PullbackCalculus
/-- Joint differentiability at `(t, x)` with partial derivatives `wt`, `wx` gives the explicit
Fréchet derivative `wt • fst + wx • snd`. -/
theorem hasFDerivAt_of_differentiableAt_partials {W : ℝ → ℝ → ℝ} {t x wt wx : ℝ}
    (hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ W p.1 p.2) (t, x))
    (hwt : HasDerivAt (fun s ↦ W s x) wt t) (hwx : HasDerivAt (fun u ↦ W t u) wx x) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ W p.1 p.2)
      (wt • ContinuousLinearMap.fst ℝ ℝ ℝ + wx • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, x) := by
  have hF := hdiff.hasFDerivAt; set D := fderiv ℝ (fun p : ℝ × ℝ ↦ W p.1 p.2) (t, x)
  have h1' := hF.comp_hasDerivAt t ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))
  have h2' := hF.comp_hasDerivAt x ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))
  have h1 : D (1, 0) = wt := (show HasDerivAt (fun s ↦ W s x) (D (1, 0)) t from h1').unique hwt
  have h2 : D (0, 1) = wx := (show HasDerivAt (fun u ↦ W t u) (D (0, 1)) x from h2').unique hwx
  suffices hD : D = wt • ContinuousLinearMap.fst ℝ ℝ ℝ + wx • ContinuousLinearMap.snd ℝ ℝ ℝ from
    hD ▸ hF
  refine ContinuousLinearMap.ext fun p ↦ ?_
  calc D p = D (p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ))) := by congr 1; ext <;> simp
    _ = _ := by rw [map_add, map_smul, map_smul, h1, h2]; simp [mul_comm]

/-- Spatial chain rule `∂_ξ ŵ = (∂_x w)(x(ξ)) * ∂_ξ x(ξ)`. -/
theorem hasDerivAt_pullback_space {L : ℝ} {w : AddCircle L → ℝ} {x : ℝ → ℝ} {wx xξ ξ : ℝ}
    (hw : HasDerivAt (fun u : ℝ ↦ w (u : AddCircle L)) wx (x ξ)) (hx : HasDerivAt x xξ ξ) :
    HasDerivAt (fun s ↦ w (x s : AddCircle L)) (wx * xξ) ξ := hw.comp ξ hx

/-- Temporal total derivative `∂_t (W(t, x(t))) = W_t + W_x * x'(t)`. -/
theorem hasDerivAt_pullback_time {W : ℝ → ℝ → ℝ} {x : ℝ → ℝ} {wt wx x' t : ℝ}
    (hF : HasFDerivAt (fun p : ℝ × ℝ ↦ W p.1 p.2)
      (wt • ContinuousLinearMap.fst ℝ ℝ ℝ + wx • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, x t))
    (hx : HasDerivAt x x' t) : HasDerivAt (fun s ↦ W s (x s)) (wt + wx * x') t := by
  have hcomp := hF.comp_hasDerivAt t ((hasDerivAt_id t).prodMk hx)
  change HasDerivAt (fun s ↦ W s (x s)) _ t at hcomp
  simpa [mul_comm wx x'] using hcomp

/-- Compact transformed kinematic PDE (`\label{PDE:Kin_Sto_co_move_transformed}`, line 532):
`ŵ_t = ŵ_ξ * ((c₀ + x') / x_ξ) + g`. -/
theorem pullback_pde_compact {L : ℝ} {w : ℝ → AddCircle L → ℝ} {X : ℝ → ℝ → ℝ}
    {t ξ c₀ gVal wx x' xξ : ℝ} (hxξ : xξ ≠ 0)
    (hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ w p.1 (p.2 : AddCircle L)) (t, X t ξ))
    (hwt : HasDerivAt (fun s ↦ w s (X t ξ : AddCircle L)) (c₀ * wx + gVal) t)
    (hwx : HasDerivAt (fun u : ℝ ↦ w t (u : AddCircle L)) wx (X t ξ))
    (hXt : HasDerivAt (fun s ↦ X s ξ) x' t) (hXξ : HasDerivAt (fun η ↦ X t η) xξ ξ) :
    HasDerivAt (fun η ↦ w t (X t η : AddCircle L)) (wx * xξ) ξ ∧
      HasDerivAt (fun s ↦ w s (X s ξ : AddCircle L)) ((wx * xξ) * ((c₀ + x') / xξ) + gVal) t :=
  ⟨hasDerivAt_pullback_space hwx hXξ,
    (show (c₀ * wx + gVal) + wx * x' = (wx * xξ) * ((c₀ + x') / xξ) + gVal by field_simp; ring) ▸
      hasDerivAt_pullback_time (W := fun s u ↦ w s (u : AddCircle L))
        (hasFDerivAt_of_differentiableAt_partials (W := fun s u ↦ w s (u : AddCircle L))
          hdiff hwt hwx) hXt⟩

private lemma differentiableAt_addCircle_of_coe_eq {L : ℝ} {w : ℝ → AddCircle L → ℝ} {t u₁ u₂ : ℝ}
    (hu : (u₁ : AddCircle L) = (u₂ : AddCircle L))
    (hd : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ w p.1 (p.2 : AddCircle L)) (t, u₁)) :
    DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ w p.1 (p.2 : AddCircle L)) (t, u₂) := by
  have h0 : ((u₁ - u₂ : ℝ) : AddCircle L) = 0 := by rw [QuotientAddGroup.mk_sub, hu, sub_self]
  have hshift : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ (p.1, p.2 + (u₁ - u₂))) (t, u₂) :=
    differentiableAt_fst.prodMk (differentiableAt_snd.add (differentiableAt_const _))
  refine ((show (t, u₂ + (u₁ - u₂)) = (t, u₁) by simp) ▸ hd).comp (t, u₂) hshift
    |>.congr_of_eventuallyEq (Eventually.of_forall fun p ↦ by
      dsimp only [Function.comp_apply]; rw [QuotientAddGroup.mk_add, h0, add_zero])
end PullbackCalculus

/-! ### 2. Kinematic PDE solutions, comoving frame, stationary pulses, and manifold `𝒮` -/
section KinematicPDEs
variable {L : ℝ} (hL : 0 < L)

/-- Solution `(w, x_-, x_+)` of the deterministic kinematic PDE. -/
structure IsKinematicPulseSol (gE gR c : ℝ → ℝ) (w : ℝ → AddCircle L → ℝ)
    (xMinus xPlus : ℝ → ℝ) : Prop where
  /-- Moving interfaces remain distinct on `AddCircle L`. -/
  interfaces_ne : ∀ t, (xPlus t : AddCircle L) ≠ (xMinus t : AddCircle L)
  /-- Excited-region ODE `∂_t w = g_E(w)` on `E_{(x_-(t), x_+(t))}`. -/
  excited_eq : ∀ t (x : AddCircle L), x ∈ excitedRegion hL (xMinus t) (xPlus t) →
    HasDerivAt (fun s ↦ w s x) (gE (w t x)) t
  /-- Relaxation-region ODE `∂_t w = g_R(w)` on `R_{(x_-(t), x_+(t))}`. -/
  relax_eq : ∀ t (x : AddCircle L), x ∈ relaxRegion hL (xMinus t) (xPlus t) →
    HasDerivAt (fun s ↦ w s x) (gR (w t x)) t
  /-- Front interface speed `dx_+ / dt = c(w(t, x_+(t)))`. -/
  xPlus_deriv : ∀ t, HasDerivAt xPlus (c (w t (xPlus t : AddCircle L))) t
  /-- Back interface speed `dx_- / dt = -c(w(t, x_-(t)))`. -/
  xMinus_deriv : ∀ t, HasDerivAt xMinus (-c (w t (xMinus t : AddCircle L))) t

/-- Deterministic comoving-frame kinematic PDE solution. -/
structure IsComovingKinematicSol (gE gR c : ℝ → ℝ) (c₀ : ℝ) (w : ℝ → AddCircle L → ℝ)
    (xMinus xPlus : ℝ → ℝ) : Prop where
  /-- Moving interfaces remain distinct on `AddCircle L`. -/
  interfaces_ne : ∀ t, (xPlus t : AddCircle L) ≠ (xMinus t : AddCircle L)
  /-- Comoving PDE `∂_t w = c₀ ∂_x w + g_E(w)` on `E_{(x_-(t), x_+(t))}`. -/
  excited_eq : ∀ t (x : ℝ), (x : AddCircle L) ∈ excitedRegion hL (xMinus t) (xPlus t) →
    ∃ wx : ℝ, HasDerivAt (fun y : ℝ ↦ w t (y : AddCircle L)) wx x ∧
      HasDerivAt (fun s ↦ w s (x : AddCircle L)) (c₀ * wx + gE (w t (x : AddCircle L))) t
  /-- Comoving PDE `∂_t w = c₀ ∂_x w + g_R(w)` on `R_{(x_-(t), x_+(t))}`. -/
  relax_eq : ∀ t (x : ℝ), (x : AddCircle L) ∈ relaxRegion hL (xMinus t) (xPlus t) →
    ∃ wx : ℝ, HasDerivAt (fun y : ℝ ↦ w t (y : AddCircle L)) wx x ∧
      HasDerivAt (fun s ↦ w s (x : AddCircle L)) (c₀ * wx + gR (w t (x : AddCircle L))) t
  /-- Comoving front speed `dx_+ / dt = c(w(t, x_+(t))) - c₀`. -/
  xPlus_deriv : ∀ t, HasDerivAt xPlus (c (w t (xPlus t : AddCircle L)) - c₀) t
  /-- Comoving back speed `dx_- / dt = -c(w(t, x_-(t))) - c₀`. -/
  xMinus_deriv : ∀ t, HasDerivAt xMinus (-c (w t (xMinus t : AddCircle L)) - c₀) t

/-- Stationary pulse profile `(w_*, x_{-,*}, x_{+,*})` with wave speed `c₀` (lines 435, 586). -/
structure IsStationaryPulseProfile (gE gR c : ℝ → ℝ) (c₀ : ℝ)
    (wStar : AddCircle L → ℝ) (xMinusStar xPlusStar : AddCircle L) : Prop where
  /-- Reference interfaces are distinct on `AddCircle L`. -/
  interfaces_ne : xPlusStar ≠ xMinusStar
  /-- Stationary ODE `c₀ ∂_x w_* + g_E(w_*) = 0` on `E_*`. -/
  excited_eq : ∀ x : ℝ, (x : AddCircle L) ∈ excitedRegion hL xMinusStar xPlusStar →
    ∃ wx : ℝ, HasDerivAt (fun y : ℝ ↦ wStar (y : AddCircle L)) wx x ∧
      c₀ * wx + gE (wStar (x : AddCircle L)) = 0
  /-- Stationary ODE `c₀ ∂_x w_* + g_R(w_*) = 0` on `R_*`. -/
  relax_eq : ∀ x : ℝ, (x : AddCircle L) ∈ relaxRegion hL xMinusStar xPlusStar →
    ∃ wx : ℝ, HasDerivAt (fun y : ℝ ↦ wStar (y : AddCircle L)) wx x ∧
      c₀ * wx + gR (wStar (x : AddCircle L)) = 0
  /-- Front interface speed matching `c(w_*(x_{+,*})) = c₀`. -/
  speed_xPlus : c (wStar xPlusStar) = c₀
  /-- Back interface speed matching `-c(w_*(x_{-,*})) = c₀`. -/
  speed_xMinus : -c (wStar xMinusStar) = c₀

variable {gE gR c : ℝ → ℝ} {c₀ : ℝ}

/-- Transforming a comoving-frame solution back to the lab frame via `w(t, x) = w_co(t, x - c₀ t)`
and `x_±(t) = x_{±,co}(t) + c₀ t` solves `\label{PDE:Kin_Det}`. -/
theorem isKinematicPulseSol_of_comoving {wCo : ℝ → AddCircle L → ℝ} {xMinusCo xPlusCo : ℝ → ℝ}
    (hsol : IsComovingKinematicSol hL gE gR c c₀ wCo xMinusCo xPlusCo)
    (hdiff : ∀ t (y : ℝ), (y : AddCircle L) ∈ excitedRegion hL (xMinusCo t) (xPlusCo t) ∪
      relaxRegion hL (xMinusCo t) (xPlusCo t) →
      DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ wCo p.1 (p.2 : AddCircle L)) (t, y)) :
    IsKinematicPulseSol hL gE gR c (fun t x ↦ wCo t (x - ((c₀ * t : ℝ) : AddCircle L)))
      (fun t ↦ xMinusCo t + c₀ * t) (fun t ↦ xPlusCo t + c₀ * t) := by
  have hy (t : ℝ) (x : AddCircle L) :
      ((modL hL x - c₀ * t : ℝ) : AddCircle L) = x - ((c₀ * t : ℝ) : AddCircle L) := by
    rw [QuotientAddGroup.mk_sub, coe_modL]
  have hpull {t : ℝ} {x : AddCircle L} {gVal wx : ℝ}
      (hd : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ wCo p.1 (p.2 : AddCircle L))
        (t, modL hL x - c₀ * t))
      (hwx : HasDerivAt (fun u : ℝ ↦ wCo t (u : AddCircle L)) wx (modL hL x - c₀ * t))
      (hwt : HasDerivAt (fun s ↦ wCo s ((modL hL x - c₀ * t : ℝ) : AddCircle L))
        (c₀ * wx + gVal) t) :
      HasDerivAt (fun s ↦ wCo s (x - ((c₀ * s : ℝ) : AddCircle L))) gVal t := by
    have ht := hasDerivAt_pullback_time (W := fun s u ↦ wCo s (u : AddCircle L))
      (hasFDerivAt_of_differentiableAt_partials (W := fun s u ↦ wCo s (u : AddCircle L)) hd hwt hwx)
      (by simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul c₀).const_sub (modL hL x))
    rw [show (fun s ↦ wCo s ((modL hL x - c₀ * s : ℝ) : AddCircle L)) =
        (fun s ↦ wCo s (x - ((c₀ * s : ℝ) : AddCircle L))) from funext fun s ↦ by rw [hy]] at ht
    convert ht using 1; ring
  refine ⟨fun t h ↦ hsol.interfaces_ne t (by simpa [QuotientAddGroup.mk_add] using h),
    fun t x hx ↦ ?_, fun t x hx ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hx' : ((modL hL x - c₀ * t : ℝ) : AddCircle L) ∈
        excitedRegion hL (xMinusCo t) (xPlusCo t) := by
      rwa [hy, mem_excitedRegion_sub_iff, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add]
    obtain ⟨wx, hwx, hwt⟩ := hsol.excited_eq t _ hx'
    exact hy t x ▸ hpull (hdiff t _ (Or.inl hx')) hwx hwt
  · have hx' : ((modL hL x - c₀ * t : ℝ) : AddCircle L) ∈
        relaxRegion hL (xMinusCo t) (xPlusCo t) := by
      rwa [hy, mem_relaxRegion_sub_iff, ← QuotientAddGroup.mk_add, ← QuotientAddGroup.mk_add]
    obtain ⟨wx, hwx, hwt⟩ := hsol.relax_eq t _ hx'
    exact hy t x ▸ hpull (hdiff t _ (Or.inr hx')) hwx hwt
  · simpa [QuotientAddGroup.mk_add] using
      (hsol.xPlus_deriv t).fun_add ((hasDerivAt_id t).const_mul c₀)
  · simpa [QuotientAddGroup.mk_add] using
      (hsol.xMinus_deriv t).fun_add ((hasDerivAt_id t).const_mul c₀)

/-- Every stationary pulse profile gives a constant-in-time solution of the comoving PDE. -/
theorem isComovingKinematicSol_of_stationaryPulse {wStar : AddCircle L → ℝ}
    {xMinusStar xPlusStar : AddCircle L}
    (hstat : IsStationaryPulseProfile hL gE gR c c₀ wStar xMinusStar xPlusStar)
    {xMinus₀ xPlus₀ : ℝ} (hxM : (xMinus₀ : AddCircle L) = xMinusStar)
    (hxP : (xPlus₀ : AddCircle L) = xPlusStar) :
    IsComovingKinematicSol hL gE gR c c₀
      (fun _ x ↦ wStar x) (fun _ ↦ xMinus₀) (fun _ ↦ xPlus₀) where
  interfaces_ne _ := by rw [hxP, hxM]; exact hstat.interfaces_ne
  excited_eq t x hx := let ⟨wx, hwx, heq⟩ := hstat.excited_eq x (by rwa [← hxM, ← hxP])
    ⟨wx, hwx, by rw [heq]; exact hasDerivAt_const t _⟩
  relax_eq t x hx := let ⟨wx, hwx, heq⟩ := hstat.relax_eq x (by rwa [← hxM, ← hxP])
    ⟨wx, hwx, by rw [heq]; exact hasDerivAt_const t _⟩
  xPlus_deriv t := by rw [hxP, hstat.speed_xPlus, sub_self]; exact hasDerivAt_const t xPlus₀
  xMinus_deriv t := by rw [hxM, hstat.speed_xMinus, sub_self]; exact hasDerivAt_const t xMinus₀

/-- Every stationary pulse profile generates a traveling pulse solution of `\label{PDE:Kin_Det}`. -/
theorem isKinematicPulseSol_of_stationaryPulse {wStar : AddCircle L → ℝ}
    {xMinusStar xPlusStar : AddCircle L}
    (hstat : IsStationaryPulseProfile hL gE gR c c₀ wStar xMinusStar xPlusStar)
    {xMinus₀ xPlus₀ : ℝ} (hxM : (xMinus₀ : AddCircle L) = xMinusStar)
    (hxP : (xPlus₀ : AddCircle L) = xPlusStar) :
    IsKinematicPulseSol hL gE gR c (fun t x ↦ wStar (x - ((c₀ * t : ℝ) : AddCircle L)))
      (fun t ↦ xMinus₀ + c₀ * t) (fun t ↦ xPlus₀ + c₀ * t) :=
  isKinematicPulseSol_of_comoving hL (isComovingKinematicSol_of_stationaryPulse hL hstat hxM hxP)
    fun t y hy ↦ DifferentiableAt.comp (t, y) (g := fun u : ℝ ↦ wStar (u : AddCircle L))
      (f := Prod.snd) ((hxM ▸ hxP ▸ hy).elim
        (fun h ↦ (hstat.excited_eq y h).choose_spec.1.differentiableAt)
        (fun h ↦ (hstat.relax_eq y h).choose_spec.1.differentiableAt)) differentiableAt_snd

/-- One-dimensional manifold of stationary translated pulses `𝒮`. -/
def comovingPulseManifold {L : ℝ} (wStar : AddCircle L → ℝ) (xMinusStar xPlusStar : AddCircle L) :
    Set ((AddCircle L → ℝ) × AddCircle L × AddCircle L) :=
  {p | ∃ s : AddCircle L, p = (fun x ↦ wStar (x - s), xMinusStar + s, xPlusStar + s)}
theorem comovingPulseManifold_def {L : ℝ} (wStar : AddCircle L → ℝ)
    (xMinusStar xPlusStar : AddCircle L) :
    comovingPulseManifold wStar xMinusStar xPlusStar =
      {p | ∃ s : AddCircle L, p = (fun x ↦ wStar (x - s), xMinusStar + s, xPlusStar + s)} := rfl
@[simp] theorem mem_comovingPulseManifold_iff {L : ℝ} (wStar : AddCircle L → ℝ)
    (xMinusStar xPlusStar : AddCircle L) (p : (AddCircle L → ℝ) × AddCircle L × AddCircle L) :
    p ∈ comovingPulseManifold wStar xMinusStar xPlusStar ↔
      ∃ s : AddCircle L, p = (fun x ↦ wStar (x - s), xMinusStar + s, xPlusStar + s) := Iff.rfl

/-- Spatial translation invariance of stationary pulse profiles on `AddCircle L`. -/
theorem isStationaryPulseProfile_translate {wStar : AddCircle L → ℝ}
    {xMinusStar xPlusStar : AddCircle L}
    (hstat : IsStationaryPulseProfile hL gE gR c c₀ wStar xMinusStar xPlusStar) (s : AddCircle L) :
    IsStationaryPulseProfile hL gE gR c c₀ (fun x ↦ wStar (x - s)) (xMinusStar + s)
      (xPlusStar + s) := by
  have hs (x : ℝ) : ((x - modL hL s : ℝ) : AddCircle L) = (x : AddCircle L) - s := by
    rw [QuotientAddGroup.mk_sub, coe_modL]
  have hshift {x wx : ℝ}
      (hwx : HasDerivAt (fun y : ℝ ↦ wStar (y : AddCircle L)) wx (x - modL hL s)) :
      HasDerivAt (fun y : ℝ ↦ wStar ((y : AddCircle L) - s)) wx x := by
    simpa only [Function.comp_def, id_eq, mul_one, hs] using
      hwx.comp x ((hasDerivAt_id x).sub_const (modL hL s))
  refine ⟨fun h ↦ hstat.interfaces_ne (add_right_cancel h), fun x hx ↦ ?_, fun x hx ↦ ?_,
    by simpa only [add_sub_cancel_right] using hstat.speed_xPlus,
    by simpa only [add_sub_cancel_right] using hstat.speed_xMinus⟩
  · obtain ⟨wx, hwx, heq⟩ := hstat.excited_eq _ (by rwa [hs, mem_excitedRegion_sub_iff])
    exact ⟨wx, hshift hwx, by rwa [← hs]⟩
  · obtain ⟨wx, hwx, heq⟩ := hstat.relax_eq _ (by rwa [hs, mem_relaxRegion_sub_iff])
    exact ⟨wx, hshift hwx, by rwa [← hs]⟩

/-- Every point on the stationary comoving manifold `𝒮` is a stationary pulse profile. -/
theorem isStationaryPulseProfile_of_mem_comovingPulseManifold {wStar : AddCircle L → ℝ}
    {xMinusStar xPlusStar : AddCircle L}
    (hstat : IsStationaryPulseProfile hL gE gR c c₀ wStar xMinusStar xPlusStar)
    {p : (AddCircle L → ℝ) × AddCircle L × AddCircle L}
    (hp : p ∈ comovingPulseManifold wStar xMinusStar xPlusStar) :
    IsStationaryPulseProfile hL gE gR c c₀ p.1 p.2.1 p.2.2 := by
  obtain ⟨s, rfl⟩ := hp; exact isStationaryPulseProfile_translate hL hstat s
end KinematicPDEs

/-- Non-vacuity witness: `sin` on `AddCircle (2 π)` with interfaces `±π / 2`, speed `c₀ = 1`,
`c = id`, `g_E(u) = -√(1 - u²)`, `g_R(u) = √(1 - u²)` is a non-constant stationary pulse. -/
theorem isStationaryPulseProfile_sin :
    IsStationaryPulseProfile Real.two_pi_pos (fun u ↦ -Real.sqrt (1 - u ^ 2))
      (fun u ↦ Real.sqrt (1 - u ^ 2)) id 1 Real.sin_periodic.lift
      ((-Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi))
      ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) := by
  have h2pi := Real.two_pi_pos
  have hpiM : Real.pi ∈ Ico 0 (2 * Real.pi) := ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
  have hsubE : ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) -
      ((-Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) = (Real.pi : AddCircle (2 * Real.pi)) := by
    rw [← QuotientAddGroup.mk_sub]; congr 1; ring
  have hsubR : ((-Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) -
      ((Real.pi / 2 : ℝ) : AddCircle (2 * Real.pi)) = (Real.pi : AddCircle (2 * Real.pi)) := by
    rw [← QuotientAddGroup.mk_sub, show (-Real.pi / 2 - Real.pi / 2 : ℝ) = Real.pi - 2 * Real.pi
      by ring, QuotientAddGroup.mk_sub, AddCircle.coe_period, sub_zero]
  have hlift (a x : ℝ) :
      Real.cos x = Real.cos (a + modL h2pi ((x : AddCircle (2 * Real.pi)) - (a : AddCircle _))) :=
    congrArg Real.cos_periodic.lift (by rw [QuotientAddGroup.mk_add, coe_modL, add_sub_cancel] :
      (x : AddCircle (2 * Real.pi)) = ((a + modL h2pi ((x : AddCircle _) - (a : AddCircle _)) : ℝ) :
        AddCircle _))
  refine ⟨fun h ↦ Real.pi_pos.ne' (by rw [← modL_coe_of_mem h2pi hpiM, ← hsubE, h, sub_self,
      modL_zero]), fun x hx ↦ ⟨Real.cos x, Real.hasDerivAt_sin x, ?_⟩,
    fun x hx ↦ ⟨Real.cos x, Real.hasDerivAt_sin x, ?_⟩, Real.sin_pi_div_two, by
    change -Real.sin (-Real.pi / 2) = 1; rw [neg_div, Real.sin_neg, neg_neg, Real.sin_pi_div_two]⟩
  · have ht := (excitedRegion_mem_iff_modL_sub h2pi _ _ _).mp hx
    rw [hsubE, modL_coe_of_mem h2pi hpiM] at ht
    have hpos : 0 ≤ Real.cos x := by
      rw [hlift (-Real.pi / 2) x, add_comm, neg_div, ← sub_eq_add_neg, Real.cos_sub_pi_div_two,
        ← neg_div]; exact (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).le
    change 1 * Real.cos x + -Real.sqrt (1 - Real.sin x ^ 2) = 0
    rw [← Real.cos_sq', Real.sqrt_sq hpos]; ring
  · have ht := (relaxRegion_mem_iff_modL_sub h2pi _ _ _).mp hx
    rw [hsubR, modL_coe_of_mem h2pi hpiM] at ht
    have hneg : 0 ≤ -Real.cos x := by
      rw [hlift (Real.pi / 2) x, add_comm, Real.cos_add_pi_div_two, neg_neg]
      exact (Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2).le
    change 1 * Real.cos x + Real.sqrt (1 - Real.sin x ^ 2) = 0
    rw [← Real.cos_sq', show Real.cos x ^ 2 = (-Real.cos x) ^ 2 by ring, Real.sqrt_sq hneg]; ring

/-! ### 3. Boundary-fixing pullback and explicit piecewise transformed PDE -/
section ExplicitTransformedPDE
variable {L : ℝ} (hL : 0 < L)

/-- Boundary-fixing pullback `ŵ(t, ξ) = w(t, x(ξ, x_+(t), x_-(t)))` (line 508). -/
def boundaryFixPullback (xMinusStar xPlusStar : AddCircle L)
    (w : ℝ → AddCircle L → ℝ) (xMinus xPlus : ℝ → ℝ) (t : ℝ) (ξ : AddCircle L) : ℝ :=
  w t (boundaryFixInv hL xMinusStar xPlusStar (xMinus t : AddCircle L) (xPlus t : AddCircle L) ξ)
theorem boundaryFixPullback_def (xMinusStar xPlusStar : AddCircle L)
    (w : ℝ → AddCircle L → ℝ) (xMinus xPlus : ℝ → ℝ) (t : ℝ) (ξ : AddCircle L) :
    boundaryFixPullback hL xMinusStar xPlusStar w xMinus xPlus t ξ =
      w t (boundaryFixInv hL xMinusStar xPlusStar (xMinus t) (xPlus t) ξ) := rfl
@[simp] theorem boundaryFixPullback_xMinusStar (xMinusStar xPlusStar : AddCircle L)
    (w : ℝ → AddCircle L → ℝ) (xMinus xPlus : ℝ → ℝ) (t : ℝ) :
    boundaryFixPullback hL xMinusStar xPlusStar w xMinus xPlus t xMinusStar =
      w t (xMinus t : AddCircle L) := by
  rw [boundaryFixPullback_def, boundaryFixInv_def, boundaryFixMap_xMinus]
theorem boundaryFixPullback_xPlusStar {xMinusStar xPlusStar : AddCircle L}
    (hStar : xPlusStar ≠ xMinusStar) (w : ℝ → AddCircle L → ℝ) (xMinus xPlus : ℝ → ℝ) (t : ℝ) :
    boundaryFixPullback hL xMinusStar xPlusStar w xMinus xPlus t xPlusStar =
      w t (xPlus t : AddCircle L) := by
  rw [boundaryFixPullback_def, boundaryFixInv_def, boundaryFixMap_xPlus hL hStar]

private lemma pullback_pde_of_local_lift {w : ℝ → AddCircle L → ℝ} {xMinus xPlus : ℝ → ℝ}
    {xMinusStar xPlusStar : AddCircle L} {X : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    {t ξ c₀ wx x' xξ dStar xBaseStar : ℝ} (hxξ : xξ ≠ 0) (hξIoo : ξ - xBaseStar ∈ Ioo 0 dStar)
    (hXcoe : ∀ s {η}, η - xBaseStar ∈ Ioo 0 dStar → (X s η : AddCircle L) =
      boundaryFixInv hL xMinusStar xPlusStar (xMinus s) (xPlus s) (η : AddCircle L))
    (hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ w p.1 (p.2 : AddCircle L))
      (t, modL hL (boundaryFixInv hL xMinusStar xPlusStar (xMinus t) (xPlus t) ↑ξ)))
    (hwx : HasDerivAt (fun u : ℝ ↦ w t (u : AddCircle L)) wx (X t ξ))
    (hwt : HasDerivAt (fun s ↦ w s (X t ξ : AddCircle L)) (c₀ * wx + g (w t (X t ξ))) t)
    (hXt : HasDerivAt (fun s ↦ X s ξ) x' t) (hXξ : HasDerivAt (fun η ↦ X t η) xξ ξ) :
    let wHat := boundaryFixPullback hL xMinusStar xPlusStar w xMinus xPlus
    HasDerivAt (fun η : ℝ ↦ wHat t (η : AddCircle L)) (wx * xξ) ξ ∧
      HasDerivAt (fun s ↦ wHat s (ξ : AddCircle L))
        (((c₀ + x') / xξ) * (wx * xξ) + g (wHat t (ξ : AddCircle L))) t := by
  intro wHat
  obtain ⟨hS, hT⟩ := pullback_pde_compact hxξ
    (differentiableAt_addCircle_of_coe_eq (by rw [coe_modL, hXcoe t hξIoo]) hdiff) hwt hwx hXt hXξ
  have hev : ∀ᶠ η in 𝓝 ξ, η - xBaseStar ∈ Ioo 0 dStar :=
    (continuousAt_id.sub continuousAt_const).preimage_mem_nhds (isOpen_Ioo.mem_nhds hξIoo)
  refine ⟨hS.congr_of_eventuallyEq (hev.mono fun η hη ↦ by simp [wHat, boundaryFixPullback,
    hXcoe t hη]), ?_⟩
  rw [show (fun s ↦ wHat s (ξ : AddCircle L)) = (fun s ↦ w s (X s ξ : AddCircle L)) from
    funext fun s ↦ by simp [wHat, boundaryFixPullback, hXcoe s hξIoo]]
  rw [show w t (X t ξ : AddCircle L) = wHat t (ξ : AddCircle L) by
    simp [wHat, boundaryFixPullback, hXcoe t hξIoo]] at hT
  convert hT using 1; ring

variable {gE gR c : ℝ → ℝ} {c₀ : ℝ} {w : ℝ → AddCircle L → ℝ} {xMinus xPlus : ℝ → ℝ}
  {xMinusStar xPlusStar : AddCircle L}

/-- Explicit excited-region boundary-fixed PDE (lines 559, 565, 573 of `main.tex`). -/
theorem pullback_pde_excited_explicit (hsol : IsComovingKinematicSol hL gE gR c c₀ w xMinus xPlus)
    (hStar : xPlusStar ≠ xMinusStar) {t ξ : ℝ}
    (hξ : (ξ : AddCircle L) ∈ excitedRegion hL xMinusStar xPlusStar)
    (hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ w p.1 (p.2 : AddCircle L))
      (t, modL hL (boundaryFixInv hL xMinusStar xPlusStar (xMinus t) (xPlus t) ↑ξ))) :
    let wHat := boundaryFixPullback hL xMinusStar xPlusStar w xMinus xPlus
    ∃ wHatξ : ℝ, HasDerivAt (fun η : ℝ ↦ wHat t (η : AddCircle L)) wHatξ ξ ∧
      HasDerivAt (fun s ↦ wHat s (ξ : AddCircle L))
        ((modL hL ((ξ : AddCircle L) - xMinusStar) *
            (c (wHat t xPlusStar) + c (wHat t xMinusStar)) /
            modL hL ((xPlus t : AddCircle L) - (xMinus t : AddCircle L)) -
          c (wHat t xMinusStar) * modL hL (xPlusStar - xMinusStar) /
            modL hL ((xPlus t : AddCircle L) - (xMinus t : AddCircle L))) * wHatξ +
          gE (wHat t (ξ : AddCircle L))) t := by
  intro wHat; set dStar := modL hL (xPlusStar - xMinusStar)
  set dMov : ℝ → ℝ := fun s ↦ modL hL ((xPlus s : AddCircle L) - (xMinus s : AddCircle L))
  set xMS : ℝ := ξ - modL hL ((ξ : AddCircle L) - xMinusStar)
  have hxMS : (xMS : AddCircle L) = xMinusStar := by
    simp only [xMS, QuotientAddGroup.mk_sub, coe_modL, sub_sub_cancel]
  have hsub : ξ - xMS = modL hL ((ξ : AddCircle L) - xMinusStar) := by dsimp only [xMS]; ring
  set X : ℝ → ℝ → ℝ := fun s η ↦ invCoordExcitedReal dStar (dMov s) (xMinus s) xMS η
  have hXcoe (s) {η} (hη : η - xMS ∈ Ioo 0 dStar) : (X s η : AddCircle L) =
      boundaryFixInv hL xMinusStar xPlusStar (xMinus s) (xPlus s) (η : AddCircle L) :=
    coe_invCoordExcitedReal_eq_boundaryFixInv hL rfl hxMS hη
  have hmem : (X t ξ : AddCircle L) ∈ excitedRegion hL (xMinus t) (xPlus t) := by
    rw [hXcoe t (hsub ▸ hξ), boundaryFixInv_def]
    exact mapsTo_boundaryFixMap_excited hL (hsol.interfaces_ne t) hξ
  obtain ⟨wx, hwx, hwt⟩ := hsol.excited_eq t (X t ξ) hmem
  have hd1 := ((modL_pos_iff hL).mpr (sub_ne_zero.mpr hStar)).ne'
  have hd2 := ((modL_pos_iff hL).mpr (sub_ne_zero.mpr (hsol.interfaces_ne t))).ne'
  obtain ⟨hS, hT⟩ := pullback_pde_of_local_lift hL (div_ne_zero hd2 hd1) (hsub ▸ hξ) hXcoe hdiff
    hwx hwt (hasDerivAt_invCoordExcited_time hL (hsol.xPlus_deriv t) (hsol.xMinus_deriv t)
      (hsol.interfaces_ne t) dStar xMS ξ)
    (hasDerivAt_invCoordExcited_xi dStar (dMov t) (xMinus t) xMS ξ)
  refine ⟨wx * (dMov t / dStar), hS, ?_⟩; convert hT using 1; dsimp only [wHat, dStar, dMov]
  rw [boundaryFixPullback_xPlusStar hL hStar, boundaryFixPullback_xMinusStar, hsub]
  field_simp; ring

/-- Explicit relaxation-region boundary-fixed PDE (lines 561, 568, 576 of `main.tex`). -/
theorem pullback_pde_relax_explicit (hsol : IsComovingKinematicSol hL gE gR c c₀ w xMinus xPlus)
    (hStar : xPlusStar ≠ xMinusStar) {t ξ : ℝ}
    (hξ : (ξ : AddCircle L) ∈ relaxRegion hL xMinusStar xPlusStar)
    (hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ w p.1 (p.2 : AddCircle L))
      (t, modL hL (boundaryFixInv hL xMinusStar xPlusStar (xMinus t) (xPlus t) ↑ξ))) :
    let wHat := boundaryFixPullback hL xMinusStar xPlusStar w xMinus xPlus
    ∃ wHatξ : ℝ, HasDerivAt (fun η : ℝ ↦ wHat t (η : AddCircle L)) wHatξ ξ ∧
      HasDerivAt (fun s ↦ wHat s (ξ : AddCircle L))
        ((-modL hL ((ξ : AddCircle L) - xPlusStar) *
            (c (wHat t xPlusStar) + c (wHat t xMinusStar)) /
            modL hL ((xMinus t : AddCircle L) - (xPlus t : AddCircle L)) +
          c (wHat t xPlusStar) * modL hL (xMinusStar - xPlusStar) /
            modL hL ((xMinus t : AddCircle L) - (xPlus t : AddCircle L))) * wHatξ +
          gR (wHat t (ξ : AddCircle L))) t := by
  intro wHat; set dStarR := modL hL (xMinusStar - xPlusStar)
  set dMovR : ℝ → ℝ := fun s ↦ modL hL ((xMinus s : AddCircle L) - (xPlus s : AddCircle L))
  set xPS : ℝ := ξ - modL hL ((ξ : AddCircle L) - xPlusStar)
  have hxPS : (xPS : AddCircle L) = xPlusStar := by
    simp only [xPS, QuotientAddGroup.mk_sub, coe_modL, sub_sub_cancel]
  have hsub : ξ - xPS = modL hL ((ξ : AddCircle L) - xPlusStar) := by dsimp only [xPS]; ring
  set X : ℝ → ℝ → ℝ := fun s η ↦ invCoordRelaxReal dStarR (dMovR s) (xPlus s) xPS η
  have hXcoe (s) {η} (hη : η - xPS ∈ Ioo 0 dStarR) : (X s η : AddCircle L) =
      boundaryFixInv hL xMinusStar xPlusStar (xMinus s) (xPlus s) (η : AddCircle L) :=
    coe_invCoordRelaxReal_eq_boundaryFixInv hL hStar rfl hxPS hη
  have hmem : (X t ξ : AddCircle L) ∈ relaxRegion hL (xMinus t) (xPlus t) := by
    rw [hXcoe t (hsub ▸ hξ), boundaryFixInv_def]
    exact mapsTo_boundaryFixMap_relax hL (hsol.interfaces_ne t) hStar hξ
  obtain ⟨wx, hwx, hwt⟩ := hsol.relax_eq t (X t ξ) hmem
  have hd1 := ((modL_pos_iff hL).mpr (sub_ne_zero.mpr hStar.symm)).ne'
  have hd2 := ((modL_pos_iff hL).mpr (sub_ne_zero.mpr (hsol.interfaces_ne t).symm)).ne'
  obtain ⟨hS, hT⟩ := pullback_pde_of_local_lift hL (div_ne_zero hd2 hd1) (hsub ▸ hξ) hXcoe hdiff
    hwx hwt (hasDerivAt_invCoordRelax_time hL (hsol.xPlus_deriv t) (hsol.xMinus_deriv t)
      (hsol.interfaces_ne t) dStarR xPS ξ)
    (hasDerivAt_invCoordRelax_xi dStarR (dMovR t) (xPlus t) xPS ξ)
  refine ⟨wx * (dMovR t / dStarR), hS, ?_⟩; convert hT using 1; dsimp only [wHat, dStarR, dMovR]
  rw [boundaryFixPullback_xPlusStar hL hStar, boundaryFixPullback_xMinusStar, hsub]
  field_simp; ring
end ExplicitTransformedPDE

/-! ### 4. Midpoint-width decoupled transformed PDE operators and stationary manifold -/
section MidpointWidthOperator
/-- Excited-region drift RHS for `ŵ` in midpoint-width coordinates (lines 611, 619). -/
def kinematicRhsWExcited (c gE : ℝ → ℝ) (ρStar dE wPlus wMinus w wDeriv ρ : ℝ) : ℝ :=
  (dE * (c wPlus + c wMinus) / (2 * ρ) - c wMinus * ρStar / ρ) * wDeriv + gE w
theorem kinematicRhsWExcited_def (c gE : ℝ → ℝ) (ρStar dE wPlus wMinus w wDeriv ρ : ℝ) :
    kinematicRhsWExcited c gE ρStar dE wPlus wMinus w wDeriv ρ =
      (dE * (c wPlus + c wMinus) / (2 * ρ) - c wMinus * ρStar / ρ) * wDeriv + gE w := rfl
/-- Relaxation-region drift RHS for `ŵ` in midpoint-width coordinates (lines 614, 621). -/
def kinematicRhsWRelax (L : ℝ) (c gR : ℝ → ℝ) (ρStar dR wPlus wMinus w wDeriv ρ : ℝ) : ℝ :=
  (-dR * (c wPlus + c wMinus) / (L - 2 * ρ) + c wPlus * (L - 2 * ρStar) / (L - 2 * ρ)) * wDeriv +
    gR w
theorem kinematicRhsWRelax_def (L : ℝ) (c gR : ℝ → ℝ) (ρStar dR wPlus wMinus w wDeriv ρ : ℝ) :
    kinematicRhsWRelax L c gR ρStar dR wPlus wMinus w wDeriv ρ =
      (-dR * (c wPlus + c wMinus) / (L - 2 * ρ) +
        c wPlus * (L - 2 * ρStar) / (L - 2 * ρ)) * wDeriv + gR w := rfl
/-- Drift RHS for the midpoint `θ` (`\label{SPDE:Fully_fully_Transformed}`, line 625). -/
def kinematicMidpointRhsTheta (c : ℝ → ℝ) (c₀ wPlus wMinus : ℝ) : ℝ := (c wPlus - c wMinus) / 2 - c₀
theorem kinematicMidpointRhsTheta_def (c : ℝ → ℝ) (c₀ wPlus wMinus : ℝ) :
    kinematicMidpointRhsTheta c c₀ wPlus wMinus = (c wPlus - c wMinus) / 2 - c₀ := rfl
/-- Drift RHS for the half-width `ρ` (`\label{SPDE:Fully_fully_Transformed}`, line 627). -/
def kinematicMidpointRhsRho (c : ℝ → ℝ) (wPlus wMinus : ℝ) : ℝ := (c wPlus + c wMinus) / 2
theorem kinematicMidpointRhsRho_def (c : ℝ → ℝ) (wPlus wMinus : ℝ) :
    kinematicMidpointRhsRho c wPlus wMinus = (c wPlus + c wMinus) / 2 := rfl

variable {L : ℝ} (hL : 0 < L)

/-- Full piecewise drift RHS for `ŵ` in `(ŵ, θ, ρ)` coordinates (independent of `θ`). -/
def kinematicMidpointRhsW (c gE gR : ℝ → ℝ) (xMinusStar xPlusStar : AddCircle L)
    (wHat wHatDeriv : AddCircle L → ℝ) (ρ : ℝ) (ξ : AddCircle L) : ℝ :=
  if 0 < modL hL (ξ - xMinusStar) ∧ modL hL (ξ - xMinusStar) < modL hL (xPlusStar - xMinusStar) then
    kinematicRhsWExcited c gE (halfWidthCoord hL xMinusStar xPlusStar) (modL hL (ξ - xMinusStar))
      (wHat xPlusStar) (wHat xMinusStar) (wHat ξ) (wHatDeriv ξ) ρ
  else kinematicRhsWRelax L c gR (halfWidthCoord hL xMinusStar xPlusStar) (modL hL (ξ - xPlusStar))
    (wHat xPlusStar) (wHat xMinusStar) (wHat ξ) (wHatDeriv ξ) ρ
theorem kinematicMidpointRhsW_def (c gE gR : ℝ → ℝ) (xMinusStar xPlusStar : AddCircle L)
    (wHat wHatDeriv : AddCircle L → ℝ) (ρ : ℝ) (ξ : AddCircle L) :
    kinematicMidpointRhsW hL c gE gR xMinusStar xPlusStar wHat wHatDeriv ρ ξ =
      if 0 < modL hL (ξ - xMinusStar) ∧
          modL hL (ξ - xMinusStar) < modL hL (xPlusStar - xMinusStar) then
        kinematicRhsWExcited c gE (halfWidthCoord hL xMinusStar xPlusStar)
          (modL hL (ξ - xMinusStar)) (wHat xPlusStar) (wHat xMinusStar) (wHat ξ) (wHatDeriv ξ) ρ
      else kinematicRhsWRelax L c gR (halfWidthCoord hL xMinusStar xPlusStar)
        (modL hL (ξ - xPlusStar)) (wHat xPlusStar) (wHat xMinusStar) (wHat ξ) (wHatDeriv ξ) ρ := rfl
@[simp] theorem kinematicMidpointRhsW_excited (c gE gR : ℝ → ℝ)
    {xMinusStar xPlusStar ξ : AddCircle L} (hξ : ξ ∈ excitedRegion hL xMinusStar xPlusStar)
    (wHat wHatDeriv : AddCircle L → ℝ) (ρ : ℝ) :
    kinematicMidpointRhsW hL c gE gR xMinusStar xPlusStar wHat wHatDeriv ρ ξ =
      kinematicRhsWExcited c gE (halfWidthCoord hL xMinusStar xPlusStar) (modL hL (ξ - xMinusStar))
        (wHat xPlusStar) (wHat xMinusStar) (wHat ξ) (wHatDeriv ξ) ρ := by
  simp only [kinematicMidpointRhsW_def,
    (excitedRegion_mem_iff_modL_sub hL xMinusStar xPlusStar ξ).mp hξ, and_self, ↓reduceIte]
@[simp] theorem kinematicMidpointRhsW_relax (c gE gR : ℝ → ℝ)
    {xMinusStar xPlusStar ξ : AddCircle L} (hStar : xPlusStar ≠ xMinusStar)
    (hξ : ξ ∈ relaxRegion hL xMinusStar xPlusStar) (wHat wHatDeriv : AddCircle L → ℝ) (ρ : ℝ) :
    kinematicMidpointRhsW hL c gE gR xMinusStar xPlusStar wHat wHatDeriv ρ ξ =
      kinematicRhsWRelax L c gR (halfWidthCoord hL xMinusStar xPlusStar) (modL hL (ξ - xPlusStar))
        (wHat xPlusStar) (wHat xMinusStar) (wHat ξ) (wHatDeriv ξ) ρ := by
  have hnot := Set.disjoint_right.mp (disjoint_excitedRegion_relaxRegion hL hStar) hξ
  simp only [kinematicMidpointRhsW_def, ← excitedRegion_mem_iff_modL_sub, hnot, ↓reduceIte]

/-- Algebraic equivalence on `E_*` between `(x_+, x_-)` boundary-fixed PDE and `(θ, ρ)` form. -/
theorem kinematicRhsWExcited_eq_boundaryFixed (c gE : ℝ → ℝ)
    (xMinusStar xPlusStar xMinus xPlus : AddCircle L) (dE wPlus wMinus w wDeriv : ℝ) :
    kinematicRhsWExcited c gE (halfWidthCoord hL xMinusStar xPlusStar) dE
        wPlus wMinus w wDeriv (halfWidthCoord hL xMinus xPlus) =
      (dE * (c wPlus + c wMinus) / modL hL (xPlus - xMinus) -
        c wMinus * modL hL (xPlusStar - xMinusStar) / modL hL (xPlus - xMinus)) * wDeriv +
        gE w := by
  rw [kinematicRhsWExcited_def, halfWidthCoord_def, halfWidthCoord_def,
    show 2 * (modL hL (xPlus - xMinus) / 2) = modL hL (xPlus - xMinus) by ring,
    mul_div_assoc (c wMinus), div_div_div_cancel_right₀ two_ne_zero, ← mul_div_assoc]

/-- Algebraic equivalence on `R_*` between `(x_+, x_-)` boundary-fixed PDE and `(θ, ρ)` form. -/
theorem kinematicRhsWRelax_eq_boundaryFixed (c gR : ℝ → ℝ)
    {xMinusStar xPlusStar xMinus xPlus : AddCircle L}
    (hStar : xPlusStar ≠ xMinusStar) (hMov : xPlus ≠ xMinus) (dR wPlus wMinus w wDeriv : ℝ) :
    kinematicRhsWRelax L c gR (halfWidthCoord hL xMinusStar xPlusStar) dR
        wPlus wMinus w wDeriv (halfWidthCoord hL xMinus xPlus) =
      (-dR * (c wPlus + c wMinus) / modL hL (xMinus - xPlus) +
        c wPlus * modL hL (xMinusStar - xPlusStar) / modL hL (xMinus - xPlus)) * wDeriv +
        gR w := by
  rw [kinematicRhsWRelax_def, show L - 2 * halfWidthCoord hL xMinus xPlus = modL hL (xMinus - xPlus)
      by rw [halfWidthCoord_def]; linarith [modL_sub_add_modL_sub_symm hL hMov],
    show L - 2 * halfWidthCoord hL xMinusStar xPlusStar = modL hL (xMinusStar - xPlusStar)
      by rw [halfWidthCoord_def]; linarith [modL_sub_add_modL_sub_symm hL hStar]]

section TransformedSystem
variable {gE gR c : ℝ → ℝ} {c₀ : ℝ} {w : ℝ → AddCircle L → ℝ} {xMinus xPlus : ℝ → ℝ}
  {xMinusStar xPlusStar : AddCircle L}

/-- Full midpoint-width transformed PDE for `ŵ`. -/
theorem pullback_pde_midpoint_w (hsol : IsComovingKinematicSol hL gE gR c c₀ w xMinus xPlus)
    (hStar : xPlusStar ≠ xMinusStar) {t ξ : ℝ}
    (hξ : (ξ : AddCircle L) ∈ excitedRegion hL xMinusStar xPlusStar ∪
      relaxRegion hL xMinusStar xPlusStar)
    (hdiff : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ w p.1 (p.2 : AddCircle L))
      (t, modL hL (boundaryFixInv hL xMinusStar xPlusStar (xMinus t) (xPlus t) ↑ξ))) :
    let wHat := boundaryFixPullback hL xMinusStar xPlusStar w xMinus xPlus
    ∃ wHatξ : ℝ, HasDerivAt (fun η : ℝ ↦ wHat t (η : AddCircle L)) wHatξ ξ ∧
      HasDerivAt (fun s ↦ wHat s (ξ : AddCircle L))
        (kinematicMidpointRhsW hL c gE gR xMinusStar xPlusStar (wHat t) (fun _ ↦ wHatξ)
          (halfWidthCoord hL (xMinus t) (xPlus t)) (ξ : AddCircle L)) t := by
  intro wHat; rcases hξ with hξE | hξR
  · obtain ⟨wHatξ, hS, hT⟩ := pullback_pde_excited_explicit hL hsol hStar hξE hdiff
    exact ⟨wHatξ, hS, by rwa [kinematicMidpointRhsW_excited hL c gE gR hξE,
      kinematicRhsWExcited_eq_boundaryFixed]⟩
  · obtain ⟨wHatξ, hS, hT⟩ := pullback_pde_relax_explicit hL hsol hStar hξR hdiff
    exact ⟨wHatξ, hS, by rwa [kinematicMidpointRhsW_relax hL c gE gR hStar hξR,
      kinematicRhsWRelax_eq_boundaryFixed hL c gR hStar (hsol.interfaces_ne t)]⟩

/-- Midpoint ODE `dθ / dt = kinematicMidpointRhsTheta` in transformed coordinates (line 625). -/
theorem pullback_pde_midpoint_theta (hsol : IsComovingKinematicSol hL gE gR c c₀ w xMinus xPlus)
    (hStar : xPlusStar ≠ xMinusStar) (t : ℝ) :
    let wHat := boundaryFixPullback hL xMinusStar xPlusStar w xMinus xPlus
    HasDerivAt (fun s ↦ xMinus s + halfWidthCoord hL (xMinus s) (xPlus s))
      (kinematicMidpointRhsTheta c c₀ (wHat t xPlusStar) (wHat t xMinusStar)) t := by
  dsimp only; rw [kinematicMidpointRhsTheta_def, boundaryFixPullback_xPlusStar hL hStar,
    boundaryFixPullback_xMinusStar]
  exact hasDerivAt_midpoint hL (hsol.xPlus_deriv t) (hsol.xMinus_deriv t) (hsol.interfaces_ne t)

/-- Half-width ODE `dρ / dt = kinematicMidpointRhsRho` in transformed coordinates (line 627). -/
theorem pullback_pde_midpoint_rho (hsol : IsComovingKinematicSol hL gE gR c c₀ w xMinus xPlus)
    (hStar : xPlusStar ≠ xMinusStar) (t : ℝ) :
    let wHat := boundaryFixPullback hL xMinusStar xPlusStar w xMinus xPlus
    HasDerivAt (fun s ↦ halfWidthCoord hL (xMinus s : AddCircle L) (xPlus s : AddCircle L))
      (kinematicMidpointRhsRho c (wHat t xPlusStar) (wHat t xMinusStar)) t := by
  dsimp only; rw [kinematicMidpointRhsRho_def, boundaryFixPullback_xPlusStar hL hStar,
    boundaryFixPullback_xMinusStar]
  exact hasDerivAt_halfWidth hL (hsol.xPlus_deriv t) (hsol.xMinus_deriv t) (hsol.interfaces_ne t)

/-- At any stationary pulse profile `(w_*, x_{-,*}, x_{+,*})` with `ρ_* = halfWidthCoord`, all
three midpoint-width drift operators vanish identically (lines 541–543, 585–588, 632–635). -/
theorem kinematicMidpointRhs_stationary_eq_zero {wStar wStarDeriv : AddCircle L → ℝ}
    (hstat : IsStationaryPulseProfile hL gE gR c c₀ wStar xMinusStar xPlusStar)
    (hwDeriv : ∀ ξ : ℝ, (ξ : AddCircle L) ∈ excitedRegion hL xMinusStar xPlusStar ∪
      relaxRegion hL xMinusStar xPlusStar →
      HasDerivAt (fun y : ℝ ↦ wStar (y : AddCircle L)) (wStarDeriv (ξ : AddCircle L)) ξ) :
    kinematicMidpointRhsTheta c c₀ (wStar xPlusStar) (wStar xMinusStar) = 0 ∧
      kinematicMidpointRhsRho c (wStar xPlusStar) (wStar xMinusStar) = 0 ∧
      ∀ ξ ∈ excitedRegion hL xMinusStar xPlusStar ∪ relaxRegion hL xMinusStar xPlusStar,
        kinematicMidpointRhsW hL c gE gR xMinusStar xPlusStar wStar wStarDeriv
          (halfWidthCoord hL xMinusStar xPlusStar) ξ = 0 := by
  have hcM : c (wStar xMinusStar) = -c₀ := by linarith [hstat.speed_xMinus]
  have hρIoo := halfWidthCoord_mem_Ioo hL hstat.interfaces_ne
  refine ⟨by rw [kinematicMidpointRhsTheta_def, hstat.speed_xPlus, hcM]; ring,
    by rw [kinematicMidpointRhsRho_def, hstat.speed_xPlus, hcM]; ring, fun ξ hξ ↦ ?_⟩
  set y : ℝ := modL hL ξ; have hy : (y : AddCircle L) = ξ := coe_modL hL ξ
  have hwd := hy ▸ hwDeriv y (hy ▸ hξ)
  rcases hξ with hξE | hξR
  · obtain ⟨wx, hwx, heq⟩ := hstat.excited_eq y (hy ▸ hξE)
    rw [kinematicMidpointRhsW_excited hL c gE gR hξE, kinematicRhsWExcited_def, hstat.speed_xPlus,
      hcM, hwd.unique hwx, ← hy]; have := hρIoo.1.ne'; convert heq using 1; field_simp; ring
  · obtain ⟨wx, hwx, heq⟩ := hstat.relax_eq y (hy ▸ hξR)
    rw [kinematicMidpointRhsW_relax hL c gE gR hstat.interfaces_ne hξR, kinematicRhsWRelax_def,
      hstat.speed_xPlus, hcM, hwd.unique hwx, ← hy]
    have : L - 2 * halfWidthCoord hL xMinusStar xPlusStar ≠ 0 := by linarith [hρIoo.2]
    convert heq using 1; field_simp; ring
end TransformedSystem

/-- Stationary manifold `𝒮 = {(w_*, θ, ρ_*) | θ ∈ AddCircle L}` in transformed coords (633). -/
def transformedPulseManifold {L : ℝ} (wStar : AddCircle L → ℝ) (ρStar : ℝ) :
    Set ((AddCircle L → ℝ) × AddCircle L × ℝ) := {p | p.1 = wStar ∧ p.2.2 = ρStar}
theorem transformedPulseManifold_def {L : ℝ} (wStar : AddCircle L → ℝ) (ρStar : ℝ) :
    transformedPulseManifold wStar ρStar = {p | p.1 = wStar ∧ p.2.2 = ρStar} := rfl
@[simp] theorem mem_transformedPulseManifold_iff {L : ℝ} (wStar : AddCircle L → ℝ) (ρStar : ℝ)
    (p : (AddCircle L → ℝ) × AddCircle L × ℝ) :
    p ∈ transformedPulseManifold wStar ρStar ↔ p.1 = wStar ∧ p.2.2 = ρStar := Iff.rfl

/-- Decoupling along `𝒮` (lines 632–635): for every `(w_*, θ, ρ_*) ∈ transformedPulseManifold`,
all three `θ`-independent transformed drift operators vanish identically. -/
theorem kinematicMidpointRhs_eq_zero_on_transformedPulseManifold {gE gR c : ℝ → ℝ} {c₀ : ℝ}
    {wStar wStarDeriv : AddCircle L → ℝ} {xMinusStar xPlusStar : AddCircle L}
    (hstat : IsStationaryPulseProfile hL gE gR c c₀ wStar xMinusStar xPlusStar)
    (hwDeriv : ∀ ξ : ℝ, (ξ : AddCircle L) ∈ excitedRegion hL xMinusStar xPlusStar ∪
      relaxRegion hL xMinusStar xPlusStar →
      HasDerivAt (fun y : ℝ ↦ wStar (y : AddCircle L)) (wStarDeriv (ξ : AddCircle L)) ξ)
    {p : (AddCircle L → ℝ) × AddCircle L × ℝ}
    (hp : p ∈ transformedPulseManifold wStar (halfWidthCoord hL xMinusStar xPlusStar)) :
    kinematicMidpointRhsTheta c c₀ (p.1 xPlusStar) (p.1 xMinusStar) = 0 ∧
      kinematicMidpointRhsRho c (p.1 xPlusStar) (p.1 xMinusStar) = 0 ∧
      ∀ ξ ∈ excitedRegion hL xMinusStar xPlusStar ∪ relaxRegion hL xMinusStar xPlusStar,
        kinematicMidpointRhsW hL c gE gR xMinusStar xPlusStar p.1 wStarDeriv p.2.2 ξ = 0 := by
  rw [hp.1, hp.2]; exact kinematicMidpointRhs_stationary_eq_zero hL hstat hwDeriv
end MidpointWidthOperator

/-! ### 5. Transformed noise shift invariance bridge to `SpatialNoise` -/
section TransformedNoise
variable {Ω : Type*} {L : ℝ} (hL : 0 < L) {xMinusStar xPlusStar : AddCircle L}

private lemma spatialNoiseTrunc_eq_of_coe_eq (hL : 0 < L) {x y : ℝ}
    (hxy : (x : AddCircle L) = (y : AddCircle L)) (a : ℕ → ℝ) (W : ℕ → ℝ≥0 → Ω → ℝ) (N : ℕ)
    (t : ℝ≥0) (ω : Ω) : spatialNoiseTrunc L a W N t x ω = spatialNoiseTrunc L a W N t y ω := by
  obtain ⟨m, hm⟩ := (QuotientAddGroup.eq_zero_iff (x - y)).mp
    (show ((x - y : ℝ) : AddCircle L) = 0 by rw [QuotientAddGroup.mk_sub, hxy, sub_self])
  have hx : x = y + (m : ℝ) * L := by
    linarith [show (m : ℝ) * L = x - y by simpa [zsmul_eq_mul] using hm]
  rw [spatialNoiseTrunc_def, spatialNoiseTrunc_def]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show 2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x / L = 2 * Real.pi * ((k + 1 : ℕ) : ℝ) * y / L +
      (((k + 1 : ℕ) : ℤ) * m : ℤ) * (2 * Real.pi) by rw [hx]; have := hL.ne'; push_cast; field_simp,
    Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

/-- Pointwise separation of `θ` in `Ŵ_N(t, ξ)` (lines 549, 641–651):
`W_N(t, x(ξ, θ + ρ, θ - ρ)) = W_N(t, x(ξ, ρ) + (θ)_L)`. -/
theorem spatialNoiseTrunc_boundaryFixInv_eq_shifted_add (hStar : xPlusStar ≠ xMinusStar)
    (θ : AddCircle L) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 (L / 2)) (a : ℕ → ℝ) (W : ℕ → ℝ≥0 → Ω → ℝ)
    (N : ℕ) (t : ℝ≥0) (ξ : AddCircle L) (ω : Ω) :
    spatialNoiseTrunc L a W N t (modL hL (boundaryFixInv hL xMinusStar xPlusStar
        (θ - (ρ : AddCircle L)) (θ + (ρ : AddCircle L)) ξ)) ω =
      spatialNoiseTrunc L a W N t (shiftedInvCoord hL xMinusStar xPlusStar ρ ξ + modL hL θ) ω := by
  rw [spatialNoiseTrunc_def, spatialNoiseTrunc_def]; congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [sin_fourierMode_boundaryFixInv_eq_shifted hL θ (k + 1) hStar hρ ξ,
    cos_fourierMode_boundaryFixInv_eq_shifted hL θ (k + 1) hStar hρ ξ]

/-- Orthogonal mode-rotation form of the transformed noise `Ŵ_N(t, ξ)` (line 651). -/
theorem spatialNoiseTrunc_boundaryFixInv_eq_rotated (hStar : xPlusStar ≠ xMinusStar)
    (θ : AddCircle L) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 (L / 2)) (a : ℕ → ℝ) (W : ℕ → ℝ≥0 → Ω → ℝ)
    (N : ℕ) (t : ℝ≥0) (ξ : AddCircle L) (ω : Ω) :
    spatialNoiseTrunc L a W N t (modL hL (boundaryFixInv hL xMinusStar xPlusStar
        (θ - (ρ : AddCircle L)) (θ + (ρ : AddCircle L)) ξ)) ω =
      spatialNoiseTrunc L a (rotatedSpatialModes L (modL hL θ) W) N t
        (shiftedInvCoord hL xMinusStar xPlusStar ρ ξ) ω :=
  (spatialNoiseTrunc_boundaryFixInv_eq_shifted_add hL hStar θ hρ a W N t ξ ω).trans
    (spatialNoiseTrunc_add_eq_rotated L a W N t _ (modL hL θ) ω)

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
variable {W : ℕ → ℝ≥0 → Ω → ℝ} {t : ℝ≥0}

/-- Gaussian law of `Ŵ_N(t, ξ)` agrees with the `θ`-independent shifted noise `W_N(t, x(ξ, ρ))`. -/
theorem hasLaw_spatialNoiseTrunc_boundaryFixInv_eq_shifted (θ : AddCircle L) (ρ : ℝ) (a : ℕ → ℝ)
    (hW : ∀ k, IsPreBrownianReal (W k) P) (hind : iIndepFun (fun k ω ↦ W k t ω) P)
    (N : ℕ) (ξ : AddCircle L) :
    HasLaw (spatialNoiseTrunc L a W N t (modL hL (boundaryFixInv hL xMinusStar xPlusStar
        (θ - (ρ : AddCircle L)) (θ + (ρ : AddCircle L)) ξ)))
      (P.map (spatialNoiseTrunc L a W N t (shiftedInvCoord hL xMinusStar xPlusStar ρ ξ))) P :=
  (hasLaw_spatialNoiseTrunc L a hW hind N _).map_eq.symm ▸
    hasLaw_spatialNoiseTrunc L a hW hind N _

/-- At `ρ = ρ_*`, `Ŵ_N(t, ξ)` has the exact same Gaussian law as `W_N(t, (ξ - θ_*)_L)` (664). -/
theorem hasLaw_spatialNoiseTrunc_boundaryFixInv_at_ref (θ : AddCircle L) (a : ℕ → ℝ)
    (hW : ∀ k, IsPreBrownianReal (W k) P) (hind : iIndepFun (fun k ω ↦ W k t ω) P)
    (N : ℕ) (ξ : AddCircle L) :
    HasLaw (spatialNoiseTrunc L a W N t (modL hL (boundaryFixInv hL xMinusStar xPlusStar
        (θ - (halfWidthCoord hL xMinusStar xPlusStar : AddCircle L))
        (θ + (halfWidthCoord hL xMinusStar xPlusStar : AddCircle L)) ξ)))
      (P.map (spatialNoiseTrunc L a W N t (modL hL (ξ - midpointCoord hL xMinusStar xPlusStar))))
      P :=
  (hasLaw_spatialNoiseTrunc L a hW hind N _).map_eq.symm ▸
    hasLaw_spatialNoiseTrunc L a hW hind N _

/-- Exact two-point covariance of `Ŵ_N(t, ξ)` is independent of `θ` and equals the two-point
covariance of `W_N(t, x(ξ, ρ))` (line 651). -/
theorem integral_spatialNoiseTrunc_boundaryFixInv_mul_eq_shifted
    (hStar : xPlusStar ≠ xMinusStar) (θ : AddCircle L) {ρ : ℝ} (hρ : ρ ∈ Ioo 0 (L / 2))
    (a : ℕ → ℝ) (hW : ∀ k, IsPreBrownianReal (W k) P) (hind : iIndepFun (fun k ω ↦ W k t ω) P)
    (N : ℕ) (ξ₁ ξ₂ : AddCircle L) :
    ∫ ω, spatialNoiseTrunc L a W N t (modL hL (boundaryFixInv hL xMinusStar xPlusStar
          (θ - (ρ : AddCircle L)) (θ + (ρ : AddCircle L)) ξ₁)) ω *
        spatialNoiseTrunc L a W N t (modL hL (boundaryFixInv hL xMinusStar xPlusStar
          (θ - (ρ : AddCircle L)) (θ + (ρ : AddCircle L)) ξ₂)) ω ∂P =
      ∫ ω, spatialNoiseTrunc L a W N t (shiftedInvCoord hL xMinusStar xPlusStar ρ ξ₁) ω *
        spatialNoiseTrunc L a W N t (shiftedInvCoord hL xMinusStar xPlusStar ρ ξ₂) ω ∂P := by
  simp_rw [spatialNoiseTrunc_boundaryFixInv_eq_shifted_add hL hStar θ hρ]
  exact integral_spatialNoiseTrunc_shift_mul L a hW hind N _ _ (modL hL θ)

/-- At `ρ = ρ_*`, the two-point covariance of `Ŵ_N(t, ξ)` is independent of `θ` and agrees with
`W_N(t, (ξ - θ_*)_L)` (line 664 of `main.tex`). -/
theorem integral_spatialNoiseTrunc_boundaryFixInv_mul_at_ref
    (hStar : xPlusStar ≠ xMinusStar) (θ : AddCircle L) (a : ℕ → ℝ)
    (hW : ∀ k, IsPreBrownianReal (W k) P) (hind : iIndepFun (fun k ω ↦ W k t ω) P)
    (N : ℕ) (ξ₁ ξ₂ : AddCircle L) :
    ∫ ω, spatialNoiseTrunc L a W N t (modL hL (boundaryFixInv hL xMinusStar xPlusStar
          (θ - (halfWidthCoord hL xMinusStar xPlusStar : AddCircle L))
          (θ + (halfWidthCoord hL xMinusStar xPlusStar : AddCircle L)) ξ₁)) ω *
        spatialNoiseTrunc L a W N t (modL hL (boundaryFixInv hL xMinusStar xPlusStar
          (θ - (halfWidthCoord hL xMinusStar xPlusStar : AddCircle L))
          (θ + (halfWidthCoord hL xMinusStar xPlusStar : AddCircle L)) ξ₂)) ω ∂P =
      ∫ ω, spatialNoiseTrunc L a W N t
          (modL hL (ξ₁ - midpointCoord hL xMinusStar xPlusStar)) ω *
        spatialNoiseTrunc L a W N t
          (modL hL (ξ₂ - midpointCoord hL xMinusStar xPlusStar)) ω ∂P := by
  rw [integral_spatialNoiseTrunc_boundaryFixInv_mul_eq_shifted hL hStar θ
    (halfWidthCoord_mem_Ioo hL hStar) a hW hind N ξ₁ ξ₂]
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_); dsimp only
  rw [spatialNoiseTrunc_eq_of_coe_eq hL ((shiftedInvCoord_at_ref_coe hL hStar ξ₁).trans
      (coe_modL hL _).symm),
    spatialNoiseTrunc_eq_of_coe_eq hL ((shiftedInvCoord_at_ref_coe hL hStar ξ₂).trans
      (coe_modL hL _).symm)]
end TransformedNoise

end Papers.arxiv_2508_09455
