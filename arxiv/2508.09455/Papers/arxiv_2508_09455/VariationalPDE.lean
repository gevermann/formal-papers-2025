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

public import Papers.arxiv_2508_09455.KinematicPDE
public import Papers.arxiv_2508_09455.PiecewiseLinearPulse

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# First- and Second-Variation PDEs and McKean–Keener Benchmark Instantiation

Formalization of `main.tex` (`arXiv:2508.09455v1`), Section 3.1
(lines 776–882) and its end-to-end instantiation on the Section 4 / Figure 1 piecewise-linear
McKean–Keener stationary pulse (`L = 10, α = 1/5, γ = 1/3`).

## Main declarations

* **First-variation PDE**: block linear operators
  `firstVarL11Excited`, `firstVarL12Excited`, `firstVarL11Relax`, `firstVarL12Relax`,
  `firstVarL21`, torus operator `firstVarRhsW`, and exact differentiation theorems
  `hasDerivAt_kinematicRhsWExcited_firstVar`, `hasDerivAt_kinematicRhsWRelax_firstVar`,
  `hasDerivAt_kinematicMidpointRhsRho_firstVar`, and `hasDerivAt_kinematicMidpointRhsW_firstVar`.
* **Second-variation PDE**: exact 18-term quadratic forcing
  `secondVarForcingExcited`, `secondVarForcingRelax`, `secondVarForcingRho`, torus operator
  `secondVarForcingW`, and exact second-derivative derivations
  `half_secondDeriv_kinematicRhsWExcited`, `half_secondDeriv_kinematicRhsWRelax`,
  `half_secondDeriv_kinematicMidpointRhsRho`, and `half_secondDeriv_kinematicMidpointRhsW`.
* **McKean–Keener bridge and joint non-vacuity**: `isStationaryPulseProfile_of_piecewiseLinear`
  and `benchmark_pulse_satisfies_kinematic_and_variational`, instantiating
  `IsStationaryPulseProfile`, `IsComovingKinematicSol`, `IsKinematicPulseSol`, stationary
  vanishing of the midpoint-width drift operators, and both variational PDE derivations on the
  Section 4 / Figure 1 benchmark pulse.

## Source correspondence
Anchored to `main.tex` (`arXiv:2508.09455v1`):
`\label{E:First_derivative}` (lines 778–780), `\label{PDE:First_Derivative}` (784–829),
`\label{half}` and `\label{PDE:Second_Derivative}` (831–882), and Section 4 / Figure 1 (1004–1040).

## Formalization Notes
None in the results formalized in this module; all 18 second-variation forcing terms in
`\label{PDE:Second_Derivative}` match the exact second derivative of
`\label{SPDE:Fully_fully_Transformed}`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2508_09455

open Filter Set Topology

/-! ### 1. First-variation operators and PDE derivation -/
section FirstVariationPDE

/-- Excited-region block operator `ℒ_{1,1}` (`\label{PDE:First_Derivative}`, 789, 796, 804). -/
def firstVarL11Excited (c₀ c'Plus c'Minus gE' ρStar dE wStarDeriv vPlus vMinus v vDeriv : ℝ) : ℝ :=
  c₀ * vDeriv - c'Minus * vMinus * wStarDeriv +
    dE * (c'Plus * vPlus + c'Minus * vMinus) / (2 * ρStar) * wStarDeriv + gE' * v

theorem firstVarL11Excited_def (c₀ c'Plus c'Minus gE' ρStar dE wStarDeriv vPlus vMinus v vDeriv :
    ℝ) : firstVarL11Excited c₀ c'Plus c'Minus gE' ρStar dE wStarDeriv vPlus vMinus v vDeriv =
    c₀ * vDeriv - c'Minus * vMinus * wStarDeriv +
      dE * (c'Plus * vPlus + c'Minus * vMinus) / (2 * ρStar) * wStarDeriv + gE' * v := rfl

/-- Excited-region block operator `ℒ_{1,2}` (`\label{PDE:First_Derivative}`, line 789). -/
def firstVarL12Excited (c₀ ρStar wStarDeriv r : ℝ) : ℝ := -(c₀ * r / ρStar) * wStarDeriv

theorem firstVarL12Excited_def (c₀ ρStar wStarDeriv r : ℝ) :
    firstVarL12Excited c₀ ρStar wStarDeriv r = -(c₀ * r / ρStar) * wStarDeriv := rfl

/-- Relaxation-region block operator `ℒ_{1,1}` (`\label{PDE:First_Derivative}`, 792, 798, 807). -/
def firstVarL11Relax (L c₀ c'Plus c'Minus gR' ρStar dR wStarDeriv vPlus vMinus v vDeriv : ℝ) : ℝ :=
  c₀ * vDeriv + c'Plus * vPlus * wStarDeriv -
    dR * (c'Plus * vPlus + c'Minus * vMinus) / (L - 2 * ρStar) * wStarDeriv + gR' * v

theorem firstVarL11Relax_def (L c₀ c'Plus c'Minus gR' ρStar dR wStarDeriv vPlus vMinus v vDeriv :
    ℝ) : firstVarL11Relax L c₀ c'Plus c'Minus gR' ρStar dR wStarDeriv vPlus vMinus v vDeriv =
    c₀ * vDeriv + c'Plus * vPlus * wStarDeriv -
      dR * (c'Plus * vPlus + c'Minus * vMinus) / (L - 2 * ρStar) * wStarDeriv + gR' * v := rfl

/-- Relaxation-region block operator `ℒ_{1,2}` (`\label{PDE:First_Derivative}`, line 792). -/
def firstVarL12Relax (L c₀ ρStar wStarDeriv r : ℝ) : ℝ :=
  (2 * c₀ * r / (L - 2 * ρStar)) * wStarDeriv

theorem firstVarL12Relax_def (L c₀ ρStar wStarDeriv r : ℝ) :
    firstVarL12Relax L c₀ ρStar wStarDeriv r = (2 * c₀ * r / (L - 2 * ρStar)) * wStarDeriv := rfl

/-- Half-width first-variation operator `ℒ_{2,1}` (`\label{PDE:First_Derivative}`, line 811). -/
def firstVarL21 (c'Plus c'Minus vPlus vMinus : ℝ) : ℝ := (c'Plus * vPlus + c'Minus * vMinus) / 2

theorem firstVarL21_def (c'Plus c'Minus vPlus vMinus : ℝ) :
    firstVarL21 c'Plus c'Minus vPlus vMinus = (c'Plus * vPlus + c'Minus * vMinus) / 2 := rfl

section FirstVarTorusOp
variable {L : ℝ} (hL : 0 < L) (c₀ c'Plus c'Minus : ℝ) (gE' gR' : ℝ → ℝ)
  (wStar wStarDeriv v vDeriv : AddCircle L → ℝ) (r : ℝ)

/-- Torus-level piecewise linearized RHS `ℒ_{1,1} v + ℒ_{1,2} r` on `AddCircle L`. -/
def firstVarRhsW (xMinusStar xPlusStar ξ : AddCircle L) : ℝ :=
  if 0 < modL hL (ξ - xMinusStar) ∧ modL hL (ξ - xMinusStar) < modL hL (xPlusStar - xMinusStar)
  then firstVarL11Excited c₀ c'Plus c'Minus (gE' (wStar ξ)) (halfWidthCoord hL xMinusStar xPlusStar)
      (modL hL (ξ - xMinusStar)) (wStarDeriv ξ) (v xPlusStar) (v xMinusStar) (v ξ) (vDeriv ξ) +
    firstVarL12Excited c₀ (halfWidthCoord hL xMinusStar xPlusStar) (wStarDeriv ξ) r
  else firstVarL11Relax L c₀ c'Plus c'Minus (gR' (wStar ξ)) (halfWidthCoord hL xMinusStar xPlusStar)
      (modL hL (ξ - xPlusStar)) (wStarDeriv ξ) (v xPlusStar) (v xMinusStar) (v ξ) (vDeriv ξ) +
    firstVarL12Relax L c₀ (halfWidthCoord hL xMinusStar xPlusStar) (wStarDeriv ξ) r

theorem firstVarRhsW_def (xMinusStar xPlusStar ξ : AddCircle L) :
    firstVarRhsW hL c₀ c'Plus c'Minus gE' gR' wStar wStarDeriv v vDeriv r xMinusStar xPlusStar ξ =
      if 0 < modL hL (ξ - xMinusStar) ∧
          modL hL (ξ - xMinusStar) < modL hL (xPlusStar - xMinusStar)
      then firstVarL11Excited c₀ c'Plus c'Minus (gE' (wStar ξ))
            (halfWidthCoord hL xMinusStar xPlusStar) (modL hL (ξ - xMinusStar)) (wStarDeriv ξ)
            (v xPlusStar) (v xMinusStar) (v ξ) (vDeriv ξ) +
          firstVarL12Excited c₀ (halfWidthCoord hL xMinusStar xPlusStar) (wStarDeriv ξ) r
      else firstVarL11Relax L c₀ c'Plus c'Minus (gR' (wStar ξ))
            (halfWidthCoord hL xMinusStar xPlusStar) (modL hL (ξ - xPlusStar)) (wStarDeriv ξ)
            (v xPlusStar) (v xMinusStar) (v ξ) (vDeriv ξ) +
          firstVarL12Relax L c₀ (halfWidthCoord hL xMinusStar xPlusStar) (wStarDeriv ξ) r := rfl

@[simp] theorem firstVarRhsW_excited {xMinusStar xPlusStar ξ : AddCircle L}
    (hξ : ξ ∈ excitedRegion hL xMinusStar xPlusStar) :
    firstVarRhsW hL c₀ c'Plus c'Minus gE' gR' wStar wStarDeriv v vDeriv r xMinusStar xPlusStar ξ =
      firstVarL11Excited c₀ c'Plus c'Minus (gE' (wStar ξ)) (halfWidthCoord hL xMinusStar xPlusStar)
          (modL hL (ξ - xMinusStar)) (wStarDeriv ξ) (v xPlusStar) (v xMinusStar) (v ξ) (vDeriv ξ) +
        firstVarL12Excited c₀ (halfWidthCoord hL xMinusStar xPlusStar) (wStarDeriv ξ) r := by
  simp only [firstVarRhsW, (excitedRegion_mem_iff_modL_sub hL xMinusStar xPlusStar ξ).mp hξ,
    and_self, ↓reduceIte]

@[simp] theorem firstVarRhsW_relax {xMinusStar xPlusStar ξ : AddCircle L}
    (hStar : xPlusStar ≠ xMinusStar) (hξ : ξ ∈ relaxRegion hL xMinusStar xPlusStar) :
    firstVarRhsW hL c₀ c'Plus c'Minus gE' gR' wStar wStarDeriv v vDeriv r xMinusStar xPlusStar ξ =
      firstVarL11Relax L c₀ c'Plus c'Minus (gR' (wStar ξ)) (halfWidthCoord hL xMinusStar xPlusStar)
          (modL hL (ξ - xPlusStar)) (wStarDeriv ξ) (v xPlusStar) (v xMinusStar) (v ξ) (vDeriv ξ) +
        firstVarL12Relax L c₀ (halfWidthCoord hL xMinusStar xPlusStar) (wStarDeriv ξ) r := by
  simp only [firstVarRhsW, ← excitedRegion_mem_iff_modL_sub,
    Set.disjoint_right.mp (disjoint_excitedRegion_relaxRegion hL hStar) hξ, ↓reduceIte]
end FirstVarTorusOp

private lemma hasDerivAt_quad (a₀ a₁ a₂ ε : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a₀ + t * a₁ + t ^ 2 * a₂) (a₁ + 2 * a₂ * ε) ε :=
  (by simpa only [one_mul] using ((hasDerivAt_id' ε).mul_const a₁).const_add a₀ :
    HasDerivAt (fun t : ℝ ↦ a₀ + t * a₁) a₁ ε).fun_add
    (by convert ((hasDerivAt_pow 2 ε).mul_const a₂) using 1; ring)

private lemma hasDerivAt_quad_zero (a₀ a₁ a₂ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a₀ + t * a₁ + t ^ 2 * a₂) a₁ 0 := by
  simpa only [mul_zero, add_zero] using hasDerivAt_quad a₀ a₁ a₂ 0

private lemma hasDerivAt_comp_quad_zero {f : ℝ → ℝ} {f' a₀ a₁ a₂ : ℝ} (hf : HasDerivAt f f' a₀) :
    HasDerivAt (fun t : ℝ ↦ f (a₀ + t * a₁ + t ^ 2 * a₂)) (f' * a₁) 0 :=
  ((show a₀ + (0 : ℝ) * a₁ + (0 : ℝ) ^ 2 * a₂ = a₀ by ring) ▸ hf).comp 0
    (hasDerivAt_quad_zero a₀ a₁ a₂)

private lemma excited_rhs_eq (dE ρStar a b r : ℝ) :
    dE * (a + b) / (2 * r) - b * ρStar / r = (dE * a + (dE - 2 * ρStar) * b) / (0 + 2 * r) := by
  by_cases h : r = 0 <;> [simp [h]; (field_simp; ring)]

private lemma relax_rhs_eq (L dR ρStar a b r : ℝ) :
    -dR * (a + b) / (L - 2 * r) + a * (L - 2 * ρStar) / (L - 2 * r) =
      ((L - 2 * ρStar - dR) * a + (-dR) * b) / (L + (-2) * r) := by
  rw [← add_div, show L - 2 * r = L + (-2) * r by ring]; congr 1; ring

section FirstVarTheorems
variable {c : ℝ → ℝ} {c₀ c'Plus c'Minus ρStar wPlus wMinus w wStarDeriv
  vPlus vMinus v vDeriv νPlus νMinus ν νDeriv r z : ℝ}
  (hdcP : HasDerivAt c c'Plus wPlus) (hdcM : HasDerivAt c c'Minus wMinus)
include hdcP hdcM

private lemma hasDerivAt_affine_quot_rhs {g : ℝ → ℝ} {a b d₀ d₁ g' : ℝ}
    (hD0 : d₀ + d₁ * ρStar ≠ 0) (hdg : HasDerivAt g g' w) :
    HasDerivAt (fun ε : ℝ ↦ (a * c (wPlus + ε * vPlus + ε ^ 2 * νPlus) +
        b * c (wMinus + ε * vMinus + ε ^ 2 * νMinus)) /
        (d₀ + d₁ * (ρStar + ε * r + ε ^ 2 * z)) * (wStarDeriv + ε * vDeriv + ε ^ 2 * νDeriv) +
        g (w + ε * v + ε ^ 2 * ν))
      ((((a * (c'Plus * vPlus) + b * (c'Minus * vMinus)) * (d₀ + d₁ * ρStar) -
            (a * c wPlus + b * c wMinus) * (d₁ * r)) / (d₀ + d₁ * ρStar) ^ 2) * wStarDeriv +
          (a * c wPlus + b * c wMinus) / (d₀ + d₁ * ρStar) * vDeriv + g' * v) 0 := by
  refine ((((((hasDerivAt_comp_quad_zero (a₁ := vPlus) (a₂ := νPlus) hdcP).const_mul a).fun_add
      ((hasDerivAt_comp_quad_zero (a₁ := vMinus) (a₂ := νMinus) hdcM).const_mul b)).fun_div
    (((hasDerivAt_quad_zero ρStar r z).const_mul d₁).const_add d₀) (by simpa using hD0)).fun_mul
    (hasDerivAt_quad_zero wStarDeriv vDeriv νDeriv)).fun_add
    (hasDerivAt_comp_quad_zero (a₁ := v) (a₂ := ν) hdg)).congr_deriv ?_
  simp only [zero_mul, sq, add_zero]

/-- Exact first-variation derivation on `E_*` (`\label{PDE:First_Derivative}`, lines 789–804). -/
theorem hasDerivAt_kinematicRhsWExcited_firstVar {gE : ℝ → ℝ} {gE' dE : ℝ}
    (hρ : ρStar ≠ 0) (hcP : c wPlus = c₀) (hcM : c wMinus = -c₀) (hdgE : HasDerivAt gE gE' w) :
    HasDerivAt (fun ε : ℝ ↦ kinematicRhsWExcited c gE ρStar dE
        (wPlus + ε * vPlus + ε ^ 2 * νPlus) (wMinus + ε * vMinus + ε ^ 2 * νMinus)
        (w + ε * v + ε ^ 2 * ν) (wStarDeriv + ε * vDeriv + ε ^ 2 * νDeriv)
        (ρStar + ε * r + ε ^ 2 * z))
      (firstVarL11Excited c₀ c'Plus c'Minus gE' ρStar dE wStarDeriv vPlus vMinus v vDeriv +
        firstVarL12Excited c₀ ρStar wStarDeriv r) 0 := by
  simp_rw [kinematicRhsWExcited_def, excited_rhs_eq]
  refine (hasDerivAt_affine_quot_rhs hdcP hdcM (by simp [hρ]) hdgE).congr_deriv ?_
  simp only [hcP, hcM, firstVarL11Excited_def, firstVarL12Excited_def]; field_simp; ring

/-- Exact first-variation derivation on `R_*` (`\label{PDE:First_Derivative}`, lines 792–807). -/
theorem hasDerivAt_kinematicRhsWRelax_firstVar {L : ℝ} {gR : ℝ → ℝ} {gR' dR : ℝ}
    (hD : L - 2 * ρStar ≠ 0) (hcP : c wPlus = c₀) (hcM : c wMinus = -c₀)
    (hdgR : HasDerivAt gR gR' w) :
    HasDerivAt (fun ε : ℝ ↦ kinematicRhsWRelax L c gR ρStar dR
        (wPlus + ε * vPlus + ε ^ 2 * νPlus) (wMinus + ε * vMinus + ε ^ 2 * νMinus)
        (w + ε * v + ε ^ 2 * ν) (wStarDeriv + ε * vDeriv + ε ^ 2 * νDeriv)
        (ρStar + ε * r + ε ^ 2 * z))
      (firstVarL11Relax L c₀ c'Plus c'Minus gR' ρStar dR wStarDeriv vPlus vMinus v vDeriv +
        firstVarL12Relax L c₀ ρStar wStarDeriv r) 0 := by
  simp_rw [kinematicRhsWRelax_def, relax_rhs_eq]
  refine (hasDerivAt_affine_quot_rhs hdcP hdcM (by rwa [neg_mul, ← sub_eq_add_neg])
    hdgR).congr_deriv ?_
  simp only [hcP, hcM, neg_mul, ← sub_eq_add_neg, firstVarL11Relax_def, firstVarL12Relax_def]
  field_simp; ring

/-- Exact first-variation derivation of `kinematicMidpointRhsRho`, yielding `ℒ_{2,1} v` (811). -/
theorem hasDerivAt_kinematicMidpointRhsRho_firstVar :
    HasDerivAt (fun ε : ℝ ↦ kinematicMidpointRhsRho c
        (wPlus + ε * vPlus + ε ^ 2 * νPlus) (wMinus + ε * vMinus + ε ^ 2 * νMinus))
      (firstVarL21 c'Plus c'Minus vPlus vMinus) 0 := by
  simpa only [kinematicMidpointRhsRho_def, firstVarL21_def] using
    ((hasDerivAt_comp_quad_zero (a₁ := vPlus) (a₂ := νPlus) hdcP).fun_add
      (hasDerivAt_comp_quad_zero (a₁ := vMinus) (a₂ := νMinus) hdcM)).div_const 2
end FirstVarTheorems

/-- Torus-level first-variation derivation of `kinematicMidpointRhsW` on `E_* ∪ R_*`. -/
theorem hasDerivAt_kinematicMidpointRhsW_firstVar {L : ℝ} (hL : 0 < L)
    {c gE gR gE' gR' : ℝ → ℝ} {c₀ c'Plus c'Minus r z : ℝ} {xMinusStar xPlusStar ξ : AddCircle L}
    {wStar wStarDeriv v vDeriv ν νDeriv : AddCircle L → ℝ} (hStar : xPlusStar ≠ xMinusStar)
    (hξ : ξ ∈ excitedRegion hL xMinusStar xPlusStar ∪ relaxRegion hL xMinusStar xPlusStar)
    (hcP : c (wStar xPlusStar) = c₀) (hcM : c (wStar xMinusStar) = -c₀)
    (hdcP : HasDerivAt c c'Plus (wStar xPlusStar)) (hdcM : HasDerivAt c c'Minus (wStar xMinusStar))
    (hdgE : ξ ∈ excitedRegion hL xMinusStar xPlusStar → HasDerivAt gE (gE' (wStar ξ)) (wStar ξ))
    (hdgR : ξ ∈ relaxRegion hL xMinusStar xPlusStar → HasDerivAt gR (gR' (wStar ξ)) (wStar ξ)) :
    HasDerivAt (fun ε : ℝ ↦ kinematicMidpointRhsW hL c gE gR xMinusStar xPlusStar
        (wStar + ε • v + ε ^ 2 • ν) (wStarDeriv + ε • vDeriv + ε ^ 2 • νDeriv)
        (halfWidthCoord hL xMinusStar xPlusStar + ε * r + ε ^ 2 * z) ξ)
      (firstVarRhsW hL c₀ c'Plus c'Minus gE' gR' wStar wStarDeriv v vDeriv r xMinusStar xPlusStar
        ξ) 0 := by
  have hρIoo := halfWidthCoord_mem_Ioo hL hStar; rcases hξ with hξE | hξR
  · simp_rw [kinematicMidpointRhsW_excited hL c gE gR hξE,
      firstVarRhsW_excited hL c₀ _ _ gE' gR' _ _ _ _ _ hξE]
    exact hasDerivAt_kinematicRhsWExcited_firstVar hdcP hdcM hρIoo.1.ne' hcP hcM (hdgE hξE)
  · simp_rw [kinematicMidpointRhsW_relax hL c gE gR hStar hξR,
      firstVarRhsW_relax hL c₀ _ _ gE' gR' _ _ _ _ _ hStar hξR]
    exact hasDerivAt_kinematicRhsWRelax_firstVar hdcP hdcM (by linarith [hρIoo.2]) hcP hcM
      (hdgR hξR)
end FirstVariationPDE

/-! ### 2. Second-variation 18-term forcing and PDE derivation -/
section SecondVariationPDE

/-- Excited-region 9-term quadratic forcing (`\label{PDE:Second_Derivative}`, lines 841–869). -/
def secondVarForcingExcited (c₀ c'Plus c'Minus c''Plus c''Minus gE'' ρStar dE wStarDeriv vPlus
    vMinus v vDeriv r : ℝ) : ℝ :=
  (1 / 2) * (dE * (c''Plus * vPlus ^ 2 + c''Minus * vMinus ^ 2) / (2 * ρStar) * wStarDeriv +
    2 * (ρStar * vDeriv - r * wStarDeriv) *
      (dE * (c'Plus * vPlus + c'Minus * vMinus) / (2 * ρStar ^ 2)) -
    2 * c'Minus * vMinus * vDeriv - c''Minus * vMinus ^ 2 * wStarDeriv +
    2 * c'Minus * (r / ρStar) * vMinus * wStarDeriv - 2 * c₀ * (r / ρStar) * vDeriv +
    2 * c₀ * (r ^ 2 / ρStar ^ 2) * wStarDeriv + gE'' * v ^ 2)

theorem secondVarForcingExcited_def (c₀ c'Plus c'Minus c''Plus c''Minus gE'' ρStar dE wStarDeriv
    vPlus vMinus v vDeriv r : ℝ) :
    secondVarForcingExcited c₀ c'Plus c'Minus c''Plus c''Minus gE'' ρStar dE wStarDeriv vPlus vMinus
        v vDeriv r = (1 / 2) * (dE * (c''Plus * vPlus ^ 2 + c''Minus * vMinus ^ 2) / (2 * ρStar) *
          wStarDeriv + 2 * (ρStar * vDeriv - r * wStarDeriv) *
          (dE * (c'Plus * vPlus + c'Minus * vMinus) / (2 * ρStar ^ 2)) -
        2 * c'Minus * vMinus * vDeriv - c''Minus * vMinus ^ 2 * wStarDeriv +
        2 * c'Minus * (r / ρStar) * vMinus * wStarDeriv - 2 * c₀ * (r / ρStar) * vDeriv +
        2 * c₀ * (r ^ 2 / ρStar ^ 2) * wStarDeriv + gE'' * v ^ 2) := rfl

/-- Relaxation-region 9-term quadratic forcing (`\label{PDE:Second_Derivative}`, lines 843–871). -/
def secondVarForcingRelax (L c₀ c'Plus c'Minus c''Plus c''Minus gR'' ρStar dR wStarDeriv vPlus
    vMinus v vDeriv r : ℝ) : ℝ :=
  (1 / 2) * (-(dR * (c''Plus * vPlus ^ 2 + c''Minus * vMinus ^ 2) / (L - 2 * ρStar) * wStarDeriv) -
    2 * ((L - 2 * ρStar) * vDeriv + 2 * r * wStarDeriv) *
      (dR * (c'Plus * vPlus + c'Minus * vMinus) / (L - 2 * ρStar) ^ 2) +
    2 * c'Plus * vPlus * vDeriv + c''Plus * vPlus ^ 2 * wStarDeriv +
    4 * c'Plus * (r / (L - 2 * ρStar)) * vPlus * wStarDeriv +
    4 * c₀ * (r / (L - 2 * ρStar)) * vDeriv +
    8 * c₀ * (r ^ 2 / (L - 2 * ρStar) ^ 2) * wStarDeriv + gR'' * v ^ 2)

theorem secondVarForcingRelax_def (L c₀ c'Plus c'Minus c''Plus c''Minus gR'' ρStar dR wStarDeriv
    vPlus vMinus v vDeriv r : ℝ) :
    secondVarForcingRelax L c₀ c'Plus c'Minus c''Plus c''Minus gR'' ρStar dR wStarDeriv vPlus vMinus
        v vDeriv r = (1 / 2) * (-(dR * (c''Plus * vPlus ^ 2 + c''Minus * vMinus ^ 2) /
          (L - 2 * ρStar) * wStarDeriv) - 2 * ((L - 2 * ρStar) * vDeriv + 2 * r * wStarDeriv) *
          (dR * (c'Plus * vPlus + c'Minus * vMinus) / (L - 2 * ρStar) ^ 2) +
        2 * c'Plus * vPlus * vDeriv + c''Plus * vPlus ^ 2 * wStarDeriv +
        4 * c'Plus * (r / (L - 2 * ρStar)) * vPlus * wStarDeriv + 4 * c₀ * (r / (L - 2 * ρStar)) *
          vDeriv + 8 * c₀ * (r ^ 2 / (L - 2 * ρStar) ^ 2) * wStarDeriv + gR'' * v ^ 2) := rfl

/-- Half-width second-variation forcing `(c''_+ v_+² + c''_- v_-²) / 4` (line 875). -/
def secondVarForcingRho (c''Plus c''Minus vPlus vMinus : ℝ) : ℝ :=
  (c''Plus * vPlus ^ 2 + c''Minus * vMinus ^ 2) / 4

theorem secondVarForcingRho_def (c''Plus c''Minus vPlus vMinus : ℝ) :
    secondVarForcingRho c''Plus c''Minus vPlus vMinus =
      (c''Plus * vPlus ^ 2 + c''Minus * vMinus ^ 2) / 4 := rfl

section SecondVarTorusOp
variable {L : ℝ} (hL : 0 < L) (c₀ c'Plus c'Minus c''Plus c''Minus : ℝ) (gE'' gR'' : ℝ → ℝ)
  (wStar wStarDeriv v vDeriv : AddCircle L → ℝ) (r : ℝ)

/-- Torus-level piecewise second-variation quadratic forcing on `AddCircle L`. -/
def secondVarForcingW (xMinusStar xPlusStar ξ : AddCircle L) : ℝ :=
  if 0 < modL hL (ξ - xMinusStar) ∧ modL hL (ξ - xMinusStar) < modL hL (xPlusStar - xMinusStar)
  then secondVarForcingExcited c₀ c'Plus c'Minus c''Plus c''Minus (gE'' (wStar ξ))
    (halfWidthCoord hL xMinusStar xPlusStar) (modL hL (ξ - xMinusStar)) (wStarDeriv ξ)
    (v xPlusStar) (v xMinusStar) (v ξ) (vDeriv ξ) r
  else secondVarForcingRelax L c₀ c'Plus c'Minus c''Plus c''Minus (gR'' (wStar ξ))
    (halfWidthCoord hL xMinusStar xPlusStar) (modL hL (ξ - xPlusStar)) (wStarDeriv ξ)
    (v xPlusStar) (v xMinusStar) (v ξ) (vDeriv ξ) r

theorem secondVarForcingW_def (xMinusStar xPlusStar ξ : AddCircle L) :
    secondVarForcingW hL c₀ c'Plus c'Minus c''Plus c''Minus gE'' gR'' wStar wStarDeriv v vDeriv r
        xMinusStar xPlusStar ξ =
      if 0 < modL hL (ξ - xMinusStar) ∧
          modL hL (ξ - xMinusStar) < modL hL (xPlusStar - xMinusStar)
      then secondVarForcingExcited c₀ c'Plus c'Minus c''Plus c''Minus (gE'' (wStar ξ))
        (halfWidthCoord hL xMinusStar xPlusStar) (modL hL (ξ - xMinusStar)) (wStarDeriv ξ)
        (v xPlusStar) (v xMinusStar) (v ξ) (vDeriv ξ) r
      else secondVarForcingRelax L c₀ c'Plus c'Minus c''Plus c''Minus (gR'' (wStar ξ))
        (halfWidthCoord hL xMinusStar xPlusStar) (modL hL (ξ - xPlusStar)) (wStarDeriv ξ)
        (v xPlusStar) (v xMinusStar) (v ξ) (vDeriv ξ) r := rfl

@[simp] theorem secondVarForcingW_excited {xMinusStar xPlusStar ξ : AddCircle L}
    (hξ : ξ ∈ excitedRegion hL xMinusStar xPlusStar) :
    secondVarForcingW hL c₀ c'Plus c'Minus c''Plus c''Minus gE'' gR'' wStar wStarDeriv v vDeriv r
        xMinusStar xPlusStar ξ =
      secondVarForcingExcited c₀ c'Plus c'Minus c''Plus c''Minus (gE'' (wStar ξ))
        (halfWidthCoord hL xMinusStar xPlusStar) (modL hL (ξ - xMinusStar)) (wStarDeriv ξ)
        (v xPlusStar) (v xMinusStar) (v ξ) (vDeriv ξ) r := by
  simp only [secondVarForcingW,
    (excitedRegion_mem_iff_modL_sub hL xMinusStar xPlusStar ξ).mp hξ, and_self, ↓reduceIte]

@[simp] theorem secondVarForcingW_relax {xMinusStar xPlusStar ξ : AddCircle L}
    (hStar : xPlusStar ≠ xMinusStar) (hξ : ξ ∈ relaxRegion hL xMinusStar xPlusStar) :
    secondVarForcingW hL c₀ c'Plus c'Minus c''Plus c''Minus gE'' gR'' wStar wStarDeriv v vDeriv r
        xMinusStar xPlusStar ξ =
      secondVarForcingRelax L c₀ c'Plus c'Minus c''Plus c''Minus (gR'' (wStar ξ))
        (halfWidthCoord hL xMinusStar xPlusStar) (modL hL (ξ - xPlusStar)) (wStarDeriv ξ)
        (v xPlusStar) (v xMinusStar) (v ξ) (vDeriv ξ) r := by
  simp only [secondVarForcingW, ← excitedRegion_mem_iff_modL_sub,
    Set.disjoint_right.mp (disjoint_excitedRegion_relaxRegion hL hStar) hξ, ↓reduceIte]
end SecondVarTorusOp

private lemma hasDerivAt_lin_zero (a₁ a₂ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a₁ + 2 * a₂ * t) (2 * a₂) 0 := by
  simpa only [mul_one] using ((hasDerivAt_id' (0 : ℝ)).const_mul (2 * a₂)).const_add a₁

private lemma hasDerivAt_comp_quad_eventually {f f' : ℝ → ℝ} {a₀ a₁ a₂ : ℝ}
    (hf : ∀ᶠ u in 𝓝 a₀, HasDerivAt f (f' u) u) : ∀ᶠ ε in 𝓝 (0 : ℝ), HasDerivAt
      (fun t : ℝ ↦ f (a₀ + t * a₁ + t ^ 2 * a₂))
      (f' (a₀ + ε * a₁ + ε ^ 2 * a₂) * (a₁ + 2 * a₂ * ε)) ε :=
  ((hasDerivAt_quad_zero a₀ a₁ a₂).continuousAt.eventually
    ((show a₀ + (0 : ℝ) * a₁ + (0 : ℝ) ^ 2 * a₂ = a₀ by ring).symm ▸ hf)).mono
    fun ε hε ↦ hε.comp ε (hasDerivAt_quad a₀ a₁ a₂ ε)

private lemma hasDerivAt_comp_quad_deriv_zero {f' : ℝ → ℝ} {f'' a₀ a₁ a₂ : ℝ}
    (hf' : HasDerivAt f' f'' a₀) : HasDerivAt
      (fun t : ℝ ↦ f' (a₀ + t * a₁ + t ^ 2 * a₂) * (a₁ + 2 * a₂ * t))
      (f'' * a₁ ^ 2 + f' a₀ * (2 * a₂)) 0 := by
  refine ((hasDerivAt_comp_quad_zero (a₁ := a₁) (a₂ := a₂) hf').fun_mul
    (hasDerivAt_lin_zero a₁ a₂)).congr_deriv ?_; simp only [zero_mul, sq, add_zero, mul_zero]; ring

section SecondVarTheorems
variable {c c' : ℝ → ℝ} {c₀ c''Plus c''Minus ρStar wPlus wMinus w wStarDeriv
  vPlus vMinus v vDeriv νPlus νMinus ν νDeriv r z : ℝ}
  (hdcP : ∀ᶠ u in 𝓝 wPlus, HasDerivAt c (c' u) u) (hdc'P : HasDerivAt c' c''Plus wPlus)
  (hdcM : ∀ᶠ u in 𝓝 wMinus, HasDerivAt c (c' u) u) (hdc'M : HasDerivAt c' c''Minus wMinus)
include hdcP hdc'P hdcM hdc'M

private lemma secondDeriv_affine_quot_rhs {g g' : ℝ → ℝ} {a b d₀ d₁ g'' : ℝ}
    (hD0 : d₀ + d₁ * ρStar ≠ 0) (hdg : ∀ᶠ u in 𝓝 w, HasDerivAt g (g' u) u)
    (hdg' : HasDerivAt g' g'' w) :
    let N0 := a * c wPlus + b * c wMinus; let D0 := d₀ + d₁ * ρStar
    let N1 := a * (c' wPlus * vPlus) + b * (c' wMinus * vMinus); let D1 := d₁ * r
    let N2 := a * (c''Plus * vPlus ^ 2 + c' wPlus * (2 * νPlus)) +
      b * (c''Minus * vMinus ^ 2 + c' wMinus * (2 * νMinus))
    deriv (deriv (fun ε : ℝ ↦ (a * c (wPlus + ε * vPlus + ε ^ 2 * νPlus) +
        b * c (wMinus + ε * vMinus + ε ^ 2 * νMinus)) /
        (d₀ + d₁ * (ρStar + ε * r + ε ^ 2 * z)) * (wStarDeriv + ε * vDeriv + ε ^ 2 * νDeriv) +
        g (w + ε * v + ε ^ 2 * ν))) 0 =
      ((N2 * D0 - N0 * (d₁ * (2 * z))) * D0 ^ 2 - (N1 * D0 - N0 * D1) * (2 * D0 * D1)) /
        (D0 ^ 2) ^ 2 * wStarDeriv + 2 * ((N1 * D0 - N0 * D1) / D0 ^ 2) * vDeriv +
        N0 / D0 * (2 * νDeriv) + (g'' * v ^ 2 + g' w * (2 * ν)) := by
  set N := fun ε ↦ a * c (wPlus + ε * vPlus + ε ^ 2 * νPlus) +
    b * c (wMinus + ε * vMinus + ε ^ 2 * νMinus)
  set N' := fun ε ↦ a * (c' (wPlus + ε * vPlus + ε ^ 2 * νPlus) * (vPlus + 2 * νPlus * ε)) +
    b * (c' (wMinus + ε * vMinus + ε ^ 2 * νMinus) * (vMinus + 2 * νMinus * ε))
  set D := fun ε ↦ d₀ + d₁ * (ρStar + ε * r + ε ^ 2 * z); set D' := fun ε ↦ d₁ * (r + 2 * z * ε)
  set W := fun ε ↦ wStarDeriv + ε * vDeriv + ε ^ 2 * νDeriv
  have hN : ∀ᶠ ε in 𝓝 (0 : ℝ), HasDerivAt N (N' ε) ε :=
    ((hasDerivAt_comp_quad_eventually (a₁ := vPlus) (a₂ := νPlus) hdcP).and
      (hasDerivAt_comp_quad_eventually (a₁ := vMinus) (a₂ := νMinus) hdcM)).mono fun _ ⟨h1, h2⟩ ↦
      (h1.const_mul a).fun_add (h2.const_mul b)
  have hD : ∀ᶠ ε in 𝓝 (0 : ℝ), HasDerivAt D (D' ε) ε :=
    Eventually.of_forall fun ε ↦ ((hasDerivAt_quad ρStar r z ε).const_mul d₁).const_add d₀
  have hW : ∀ᶠ ε in 𝓝 (0 : ℝ), HasDerivAt W (vDeriv + 2 * νDeriv * ε) ε :=
    Eventually.of_forall fun ε ↦ hasDerivAt_quad wStarDeriv vDeriv νDeriv ε
  have hD0' : D 0 ≠ 0 := by simpa [D] using hD0
  have hQ := (hN.and (hD.and (hD.self_of_nhds.continuousAt.eventually_ne hD0'))).mono
    fun _ ⟨h1, h2, h3⟩ ↦ h1.fun_div h2 h3
  have hF : deriv (fun t ↦ N t / D t * W t + g (w + t * v + t ^ 2 * ν)) =ᶠ[𝓝 (0 : ℝ)] fun ε ↦
      (N' ε * D ε - N ε * D' ε) / D ε ^ 2 * W ε + N ε / D ε * (vDeriv + 2 * νDeriv * ε) +
        g' (w + ε * v + ε ^ 2 * ν) * (v + 2 * ν * ε) :=
    (hQ.and (hW.and (hasDerivAt_comp_quad_eventually (a₁ := v) (a₂ := ν) hdg))).mono
      fun _ ⟨h1, h2, h3⟩ ↦ ((h1.fun_mul h2).fun_add h3).deriv
  have hQ'0 := (((((hasDerivAt_comp_quad_deriv_zero (a₁ := vPlus) (a₂ := νPlus) hdc'P).const_mul
    a).fun_add ((hasDerivAt_comp_quad_deriv_zero (a₁ := vMinus) (a₂ := νMinus) hdc'M).const_mul
    b)).fun_mul hD.self_of_nhds).fun_sub (hN.self_of_nhds.fun_mul
    ((hasDerivAt_lin_zero r z).const_mul d₁))).fun_div (hD.self_of_nhds.fun_pow 2)
    (pow_ne_zero 2 hD0')
  change deriv (deriv (fun t ↦ N t / D t * W t + g (w + t * v + t ^ 2 * ν))) 0 = _
  rw [hF.deriv_eq, (((hQ'0.fun_mul hW.self_of_nhds).fun_add (hQ.self_of_nhds.fun_mul
    (hasDerivAt_lin_zero vDeriv νDeriv))).fun_add
    (hasDerivAt_comp_quad_deriv_zero (a₁ := v) (a₂ := ν) hdg')).deriv]
  simp only [N, N', D, D', W, zero_mul, sq, add_zero, mul_zero]; ring

/-- Exact 9-term second-variation derivation on `E_*`. -/
theorem half_secondDeriv_kinematicRhsWExcited {gE gE' : ℝ → ℝ} {gE'' dE : ℝ}
    (hρ : ρStar ≠ 0) (hcP : c wPlus = c₀) (hcM : c wMinus = -c₀)
    (hdgE : ∀ᶠ u in 𝓝 w, HasDerivAt gE (gE' u) u) (hdgE' : HasDerivAt gE' gE'' w) :
    (1 / 2) * deriv (deriv (fun ε : ℝ ↦ kinematicRhsWExcited c gE ρStar dE
        (wPlus + ε * vPlus + ε ^ 2 * νPlus) (wMinus + ε * vMinus + ε ^ 2 * νMinus)
        (w + ε * v + ε ^ 2 * ν) (wStarDeriv + ε * vDeriv + ε ^ 2 * νDeriv)
        (ρStar + ε * r + ε ^ 2 * z))) 0 =
      firstVarL11Excited c₀ (c' wPlus) (c' wMinus) (gE' w) ρStar dE wStarDeriv νPlus νMinus ν
          νDeriv + firstVarL12Excited c₀ ρStar wStarDeriv z +
        secondVarForcingExcited c₀ (c' wPlus) (c' wMinus) c''Plus c''Minus gE'' ρStar dE wStarDeriv
          vPlus vMinus v vDeriv r := by
  simp_rw [kinematicRhsWExcited_def, excited_rhs_eq]
  rw [secondDeriv_affine_quot_rhs hdcP hdc'P hdcM hdc'M (by simp [hρ]) hdgE hdgE']
  simp only [hcP, hcM, firstVarL11Excited_def, firstVarL12Excited_def, secondVarForcingExcited_def]
  field_simp; ring

/-- Exact 9-term second-variation derivation on `R_*`. -/
theorem half_secondDeriv_kinematicRhsWRelax {L : ℝ} {gR gR' : ℝ → ℝ} {gR'' dR : ℝ}
    (hden : L - 2 * ρStar ≠ 0) (hcP : c wPlus = c₀) (hcM : c wMinus = -c₀)
    (hdgR : ∀ᶠ u in 𝓝 w, HasDerivAt gR (gR' u) u) (hdgR' : HasDerivAt gR' gR'' w) :
    (1 / 2) * deriv (deriv (fun ε : ℝ ↦ kinematicRhsWRelax L c gR ρStar dR
        (wPlus + ε * vPlus + ε ^ 2 * νPlus) (wMinus + ε * vMinus + ε ^ 2 * νMinus)
        (w + ε * v + ε ^ 2 * ν) (wStarDeriv + ε * vDeriv + ε ^ 2 * νDeriv)
        (ρStar + ε * r + ε ^ 2 * z))) 0 =
      firstVarL11Relax L c₀ (c' wPlus) (c' wMinus) (gR' w) ρStar dR wStarDeriv νPlus νMinus ν
          νDeriv + firstVarL12Relax L c₀ ρStar wStarDeriv z +
        secondVarForcingRelax L c₀ (c' wPlus) (c' wMinus) c''Plus c''Minus gR'' ρStar dR wStarDeriv
          vPlus vMinus v vDeriv r := by
  simp_rw [kinematicRhsWRelax_def, relax_rhs_eq]
  rw [secondDeriv_affine_quot_rhs hdcP hdc'P hdcM hdc'M (by rwa [neg_mul, ← sub_eq_add_neg])
    hdgR hdgR']
  simp only [hcP, hcM, neg_mul, ← sub_eq_add_neg, firstVarL11Relax_def, firstVarL12Relax_def,
    secondVarForcingRelax_def]
  field_simp; ring

/-- Exact second-variation derivation of `kinematicMidpointRhsRho` (line 875). -/
theorem half_secondDeriv_kinematicMidpointRhsRho :
    (1 / 2) * deriv (deriv (fun ε : ℝ ↦ kinematicMidpointRhsRho c
        (wPlus + ε * vPlus + ε ^ 2 * νPlus) (wMinus + ε * vMinus + ε ^ 2 * νMinus))) 0 =
      firstVarL21 (c' wPlus) (c' wMinus) νPlus νMinus +
        secondVarForcingRho c''Plus c''Minus vPlus vMinus := by
  have hF : deriv (fun t ↦ kinematicMidpointRhsRho c (wPlus + t * vPlus + t ^ 2 * νPlus)
        (wMinus + t * vMinus + t ^ 2 * νMinus)) =ᶠ[𝓝 (0 : ℝ)] fun ε ↦
      (c' (wPlus + ε * vPlus + ε ^ 2 * νPlus) * (vPlus + 2 * νPlus * ε) +
        c' (wMinus + ε * vMinus + ε ^ 2 * νMinus) * (vMinus + 2 * νMinus * ε)) / 2 :=
    ((hasDerivAt_comp_quad_eventually (a₁ := vPlus) (a₂ := νPlus) hdcP).and
      (hasDerivAt_comp_quad_eventually (a₁ := vMinus) (a₂ := νMinus) hdcM)).mono fun _ ⟨h1, h2⟩ ↦ by
      simpa only [kinematicMidpointRhsRho_def] using ((h1.fun_add h2).div_const 2).deriv
  rw [hF.deriv_eq, (((hasDerivAt_comp_quad_deriv_zero (a₁ := vPlus) (a₂ := νPlus) hdc'P).fun_add
    (hasDerivAt_comp_quad_deriv_zero (a₁ := vMinus) (a₂ := νMinus) hdc'M)).div_const 2).deriv,
    firstVarL21_def, secondVarForcingRho_def]; ring
end SecondVarTheorems

/-- Torus-level second-variation derivation of `kinematicMidpointRhsW` on `E_* ∪ R_*`. -/
theorem half_secondDeriv_kinematicMidpointRhsW {L : ℝ} (hL : 0 < L)
    {c c' gE gE' gE'' gR gR' gR'' : ℝ → ℝ} {c₀ c''Plus c''Minus r z : ℝ}
    {xMinusStar xPlusStar ξ : AddCircle L} {wStar wStarDeriv v vDeriv ν νDeriv : AddCircle L → ℝ}
    (hStar : xPlusStar ≠ xMinusStar)
    (hξ : ξ ∈ excitedRegion hL xMinusStar xPlusStar ∪ relaxRegion hL xMinusStar xPlusStar)
    (hcP : c (wStar xPlusStar) = c₀) (hcM : c (wStar xMinusStar) = -c₀)
    (hdcP : ∀ᶠ u in 𝓝 (wStar xPlusStar), HasDerivAt c (c' u) u)
    (hdc'P : HasDerivAt c' c''Plus (wStar xPlusStar))
    (hdcM : ∀ᶠ u in 𝓝 (wStar xMinusStar), HasDerivAt c (c' u) u)
    (hdc'M : HasDerivAt c' c''Minus (wStar xMinusStar))
    (hdgE : ξ ∈ excitedRegion hL xMinusStar xPlusStar →
      (∀ᶠ u in 𝓝 (wStar ξ), HasDerivAt gE (gE' u) u) ∧ HasDerivAt gE' (gE'' (wStar ξ)) (wStar ξ))
    (hdgR : ξ ∈ relaxRegion hL xMinusStar xPlusStar →
      (∀ᶠ u in 𝓝 (wStar ξ), HasDerivAt gR (gR' u) u) ∧ HasDerivAt gR' (gR'' (wStar ξ)) (wStar ξ)) :
    (1 / 2) * deriv (deriv (fun ε : ℝ ↦ kinematicMidpointRhsW hL c gE gR xMinusStar xPlusStar
        (wStar + ε • v + ε ^ 2 • ν) (wStarDeriv + ε • vDeriv + ε ^ 2 • νDeriv)
        (halfWidthCoord hL xMinusStar xPlusStar + ε * r + ε ^ 2 * z) ξ)) 0 =
      firstVarRhsW hL c₀ (c' (wStar xPlusStar)) (c' (wStar xMinusStar)) gE' gR'
          wStar wStarDeriv ν νDeriv z xMinusStar xPlusStar ξ +
        secondVarForcingW hL c₀ (c' (wStar xPlusStar)) (c' (wStar xMinusStar)) c''Plus c''Minus
          gE'' gR'' wStar wStarDeriv v vDeriv r xMinusStar xPlusStar ξ := by
  have hρIoo := halfWidthCoord_mem_Ioo hL hStar; rcases hξ with hξE | hξR
  · simp_rw [kinematicMidpointRhsW_excited hL c gE gR hξE,
      firstVarRhsW_excited hL c₀ _ _ gE' gR' _ _ _ _ _ hξE,
      secondVarForcingW_excited hL c₀ _ _ _ _ gE'' gR'' _ _ _ _ _ hξE]
    exact half_secondDeriv_kinematicRhsWExcited hdcP hdc'P hdcM hdc'M hρIoo.1.ne' hcP hcM
      (hdgE hξE).1 (hdgE hξE).2
  · simp_rw [kinematicMidpointRhsW_relax hL c gE gR hStar hξR,
      firstVarRhsW_relax hL c₀ _ _ gE' gR' _ _ _ _ _ hStar hξR,
      secondVarForcingW_relax hL c₀ _ _ _ _ gE'' gR'' _ _ _ _ _ hStar hξR]
    exact half_secondDeriv_kinematicRhsWRelax hdcP hdc'P hdcM hdc'M (by linarith [hρIoo.2]) hcP hcM
      (hdgR hξR).1 (hdgR hξR).2
end SecondVariationPDE

/-! ### 3. End-to-end McKean–Keener bridge and benchmark joint non-vacuity instantiation -/
section BenchmarkInstantiation

private lemma hasDerivAt_circle_of_modL {L : ℝ} (hL : 0 < L) {w : AddCircle L → ℝ} {x d : ℝ}
    (h : HasDerivAt (fun s : ℝ ↦ w (s : AddCircle L)) d (modL hL (x : AddCircle L))) :
    HasDerivAt (fun s : ℝ ↦ w (s : AddCircle L)) d x := by
  set c := modL hL (x : AddCircle L) - x
  have hc : (c : AddCircle L) = 0 := by
    change ((modL hL ↑x - x : ℝ) : AddCircle L) = 0
    rw [QuotientAddGroup.mk_sub, coe_modL, sub_self]
  have h' : HasDerivAt (fun s : ℝ ↦ w (s : AddCircle L)) d (x + c) :=
    (show x + c = modL hL (x : AddCircle L) by dsimp only [c]; ring).symm ▸ h
  exact (by simpa only [Function.comp_def, mul_one] using h'.comp x ((hasDerivAt_id' x).add_const c)
    : HasDerivAt (fun s : ℝ ↦ w ↑(s + c)) d x).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by dsimp only; rw [QuotientAddGroup.mk_add, hc, add_zero])

/-- Any piecewise-linear McKean–Keener stationary pulse from `PiecewiseLinearPulse` is an
`IsStationaryPulseProfile` on `AddCircle L` with explicit spatial derivative on `E_* ∪ R_*`. -/
theorem isStationaryPulseProfile_of_piecewiseLinear {L α γ c₀ xMinusStar : ℝ} (hL : 0 < L)
    (hc₀ : 0 < c₀) (hxM : xMinusStar ∈ Ioo 0 L) {wStar : AddCircle L → ℝ}
    (hcP : keenerSpeed α (wStar 0) = c₀)
    (hcM : -keenerSpeed α (wStar (xMinusStar : AddCircle L)) = c₀)
    (hdR : ∀ r ∈ Ioo 0 xMinusStar, HasDerivAt (fun s : ℝ ↦ wStar (s : AddCircle L))
      (-reactionR γ (wStar (r : AddCircle L)) / c₀) r)
    (hdE : ∀ r ∈ Ioo xMinusStar L, HasDerivAt (fun s : ℝ ↦ wStar (s : AddCircle L))
      (-reactionE γ (wStar (r : AddCircle L)) / c₀) r) :
    let xM : AddCircle L := (xMinusStar : AddCircle L)
    let wStarDeriv : AddCircle L → ℝ := fun ξ ↦
      if 0 < modL hL (ξ - xM) ∧ modL hL (ξ - xM) < modL hL (0 - xM) then
        -reactionE γ (wStar ξ) / c₀ else -reactionR γ (wStar ξ) / c₀
    IsStationaryPulseProfile hL (reactionE γ) (reactionR γ) (keenerSpeed α) c₀ wStar xM 0 ∧
      (∀ ξ : ℝ, (ξ : AddCircle L) ∈ excitedRegion hL xM 0 ∪ relaxRegion hL xM 0 →
        HasDerivAt (fun s : ℝ ↦ wStar (s : AddCircle L)) (wStarDeriv (ξ : AddCircle L)) ξ) := by
  intro xM wStarDeriv
  have hmodXM : modL hL xM = xMinusStar := modL_coe_of_mem hL ⟨hxM.1.le, hxM.2⟩
  have hne : (0 : AddCircle L) ≠ xM := fun h ↦ by
    have := hmodXM; rw [← h, modL_zero] at this; linarith [hxM.1]
  have hd_at_E (x : ℝ) (hx : (x : AddCircle L) ∈ excitedRegion hL xM 0) :
      HasDerivAt (fun s : ℝ ↦ wStar (s : AddCircle L)) (-reactionE γ (wStar ↑x) / c₀) x := by
    have h := hdE _ ⟨lt_of_not_ge fun hle ↦
      Set.disjoint_left.mp (disjoint_excitedRegion_relaxRegion hL hne) hx (by
        rw [← coe_modL hL ↑x]; exact coe_mem_relaxRegion_zero hL hxM
          ⟨lt_of_le_of_ne (modL_nonneg hL _) fun h0 ↦ lt_irrefl _
              ((show (x : AddCircle L) = 0 by rw [← coe_modL hL ↑x, ← h0]; rfl) ▸ hx.2),
            lt_of_le_of_ne hle fun hM ↦ lt_irrefl _ (by
              have hpos := hx.1; rwa [show (x : AddCircle L) = xM by rw [← coe_modL hL ↑x, hM],
                sub_self, modL_zero] at hpos)⟩), modL_lt hL _⟩
    rw [coe_modL hL ↑x] at h; exact hasDerivAt_circle_of_modL hL h
  have hd_at_R (x : ℝ) (hx : (x : AddCircle L) ∈ relaxRegion hL xM 0) :
      HasDerivAt (fun s : ℝ ↦ wStar (s : AddCircle L)) (-reactionR γ (wStar ↑x) / c₀) x := by
    have h := hdR _ (by
      rw [mem_Ioo]; simpa only [relaxRegion_mem_iff_modL_sub, sub_zero, hmodXM] using hx)
    rw [coe_modL hL ↑x] at h; exact hasDerivAt_circle_of_modL hL h
  refine ⟨⟨hne, fun x hx ↦ ⟨_, hd_at_E x hx, by have := hc₀.ne'; field_simp; ring⟩,
    fun x hx ↦ ⟨_, hd_at_R x hx, by have := hc₀.ne'; field_simp; ring⟩, hcP, hcM⟩, fun x hx ↦ ?_⟩
  rcases hx with hE | hR
  · simp only [wStarDeriv, (excitedRegion_mem_iff_modL_sub hL xM 0 _).mp hE, and_self, ↓reduceIte]
    exact hd_at_E x hE
  · simp only [wStarDeriv, ← excitedRegion_mem_iff_modL_sub,
      Set.disjoint_right.mp (disjoint_excitedRegion_relaxRegion hL hne) hR, ↓reduceIte]
    exact hd_at_R x hR

/-- Intended-domain joint non-vacuity instantiation at the Section 4 / Figure 1 benchmark
(`L = 10, α = 1/5, γ = 1/3`): the McKean–Keener pulse on `AddCircle 10` satisfies
`IsStationaryPulseProfile`, `IsComovingKinematicSol`, and `IsKinematicPulseSol`, vanishes under all
three midpoint-width drift operators on `E_* ∪ R_*`, and satisfies both 1st- and 2nd-variation PDE
derivations with explicit Keener/McKean derivatives. -/
theorem benchmark_pulse_satisfies_kinematic_and_variational :
    let hL : (0 : ℝ) < 10 := by norm_num
    let c := keenerSpeed (1 / 5); let gE := reactionE (1 / 3); let gR := reactionR (1 / 3)
    ∃ (c₀ xMinusStar : ℝ) (wStar : C(AddCircle (10 : ℝ), ℝ)) (wStarDeriv : AddCircle (10 : ℝ) → ℝ),
      let xM : AddCircle (10 : ℝ) := (xMinusStar : AddCircle (10 : ℝ))
      let ρStar := halfWidthCoord hL xM 0
      let c'P := keenerSpeedDeriv (1 / 5) (wStar 0); let c'M := keenerSpeedDeriv (1 / 5) (wStar xM)
      let c''P := keenerSpeedSecondDeriv (1 / 5) (wStar 0)
      let c''M := keenerSpeedSecondDeriv (1 / 5) (wStar xM)
      0 < c₀ ∧ xMinusStar ∈ Ioo 0 10 ∧ (0 : AddCircle (10 : ℝ)) ≠ xM ∧ wStar 0 < wStar xM ∧
      (excitedRegion hL xM 0).Nonempty ∧ (relaxRegion hL xM 0).Nonempty ∧
      IsStationaryPulseProfile hL gE gR c c₀ wStar xM 0 ∧
      IsComovingKinematicSol hL gE gR c c₀ (fun _ x ↦ wStar x) (fun _ ↦ xMinusStar) (fun _ ↦ 0) ∧
      IsKinematicPulseSol hL gE gR c (fun t x ↦ wStar (x - ((c₀ * t : ℝ) : AddCircle (10 : ℝ))))
        (fun t ↦ xMinusStar + c₀ * t) (fun t ↦ 0 + c₀ * t) ∧
      kinematicMidpointRhsTheta c c₀ (wStar 0) (wStar xM) = 0 ∧
      kinematicMidpointRhsRho c (wStar 0) (wStar xM) = 0 ∧
      (∀ ξ ∈ excitedRegion hL xM 0 ∪ relaxRegion hL xM 0,
        kinematicMidpointRhsW hL c gE gR xM 0 wStar wStarDeriv ρStar ξ = 0) ∧
      (∀ (v vDeriv ν νDeriv : AddCircle (10 : ℝ) → ℝ) (r z : ℝ),
        let Fρ : ℝ → ℝ := fun ε ↦ kinematicMidpointRhsRho c
          (wStar 0 + ε * v 0 + ε ^ 2 * ν 0) (wStar xM + ε * v xM + ε ^ 2 * ν xM)
        let FW : AddCircle (10 : ℝ) → ℝ → ℝ := fun ξ ε ↦ kinematicMidpointRhsW hL c gE gR xM 0
          (wStar + ε • v + ε ^ 2 • ν) (wStarDeriv + ε • vDeriv + ε ^ 2 • νDeriv)
          (ρStar + ε * r + ε ^ 2 * z) ξ
        HasDerivAt Fρ (firstVarL21 c'P c'M (v 0) (v xM)) 0 ∧
        (1 / 2) * deriv (deriv Fρ) 0 =
          firstVarL21 c'P c'M (ν 0) (ν xM) + secondVarForcingRho c''P c''M (v 0) (v xM) ∧
        (∀ ξ ∈ excitedRegion hL xM 0 ∪ relaxRegion hL xM 0,
          HasDerivAt (FW ξ) (firstVarRhsW hL c₀ c'P c'M (fun _ ↦ -(4 / 3)) (fun _ ↦ -(4 / 3))
            wStar wStarDeriv v vDeriv r xM 0 ξ) 0 ∧
          (1 / 2) * deriv (deriv (FW ξ)) 0 =
            firstVarRhsW hL c₀ c'P c'M (fun _ ↦ -(4 / 3)) (fun _ ↦ -(4 / 3))
                wStar wStarDeriv ν νDeriv z xM 0 ξ +
              secondVarForcingW hL c₀ c'P c'M c''P c''M (fun _ ↦ 0) (fun _ ↦ 0)
                wStar wStarDeriv v vDeriv r xM 0 ξ)) := by
  intro hL c gE gR
  obtain ⟨c₀, xMinusStar, wStar, hc₀, hxM, hw0, hcP, hwxM, hcM, hdR, hdE⟩ :=
    exists_benchmark_stationaryPulse
  set xM : AddCircle (10 : ℝ) := (xMinusStar : AddCircle (10 : ℝ))
  set wStarDeriv : AddCircle (10 : ℝ) → ℝ := fun ξ ↦
    if 0 < modL hL (ξ - xM) ∧ modL hL (ξ - xM) < modL hL (0 - xM) then
      -gE (wStar ξ) / c₀ else -gR (wStar ξ) / c₀
  obtain ⟨hstat, hwDeriv⟩ := isStationaryPulseProfile_of_piecewiseLinear hL hc₀ hxM hcP hcM
    (fun r hr ↦ (hdR r hr).1) (fun r hr ↦ (hdE r hr).1)
  obtain ⟨hTheta0, hRho0, hW0⟩ :=
    kinematicMidpointRhs_stationary_eq_zero (wStarDeriv := wStarDeriv) hL hstat hwDeriv
  have hw0_mem := hw0 ▸ interfaceValPlus_mem_Ioo (1 / 5) c₀
  have hwxM_mem := hwxM ▸ interfaceValMinus_mem_Ioo (1 / 5) c₀
  have hdcP_ev := Eventually.mono (isOpen_Ioo.mem_nhds hw0_mem) fun _ ↦ hasDerivAt_keenerSpeed
  have hdcM_ev := Eventually.mono (isOpen_Ioo.mem_nhds hwxM_mem) fun _ ↦ hasDerivAt_keenerSpeed
  have hE_d (u : ℝ) : HasDerivAt gE (-(4 / 3)) u := by
    convert hasDerivAt_reactionE (1 / 3) u using 1; norm_num
  have hR_d (u : ℝ) : HasDerivAt gR (-(4 / 3)) u := by
    convert hasDerivAt_reactionR (1 / 3) u using 1; norm_num
  exact ⟨c₀, xMinusStar, wStar, wStarDeriv, hc₀, hxM, hstat.interfaces_ne,
    by rw [hw0, hwxM]; exact interfaceValPlus_lt_interfaceValMinus (1 / 5) hc₀,
    (isConnected_excitedRegion hL hstat.interfaces_ne).nonempty,
    (isConnected_relaxRegion hL hstat.interfaces_ne).nonempty, hstat,
    isComovingKinematicSol_of_stationaryPulse hL hstat rfl (AddCircle.coe_zero _),
    isKinematicPulseSol_of_stationaryPulse hL hstat rfl (AddCircle.coe_zero _),
    hTheta0, hRho0, hW0,
    fun v vDeriv ν νDeriv r z ↦ ⟨hasDerivAt_kinematicMidpointRhsRho_firstVar
        (hasDerivAt_keenerSpeed hw0_mem) (hasDerivAt_keenerSpeed hwxM_mem),
      half_secondDeriv_kinematicMidpointRhsRho hdcP_ev (hasDerivAt_keenerSpeedDeriv hw0_mem)
        hdcM_ev (hasDerivAt_keenerSpeedDeriv hwxM_mem),
      fun ξ hξ ↦ ⟨hasDerivAt_kinematicMidpointRhsW_firstVar hL hstat.interfaces_ne hξ hcP
          (by linarith) (hasDerivAt_keenerSpeed hw0_mem) (hasDerivAt_keenerSpeed hwxM_mem)
          (fun _ ↦ hE_d (wStar ξ)) (fun _ ↦ hR_d (wStar ξ)),
        half_secondDeriv_kinematicMidpointRhsW hL hstat.interfaces_ne hξ hcP (by linarith)
          hdcP_ev (hasDerivAt_keenerSpeedDeriv hw0_mem) hdcM_ev
          (hasDerivAt_keenerSpeedDeriv hwxM_mem)
          (fun _ ↦ ⟨Eventually.of_forall hE_d, hasDerivAt_const (wStar ξ) _⟩)
          (fun _ ↦ ⟨Eventually.of_forall hR_d, hasDerivAt_const (wStar ξ) _⟩)⟩⟩⟩
end BenchmarkInstantiation

end Papers.arxiv_2508_09455
