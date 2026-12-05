module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sultan Aitzhan, Benjamin F. Akers, David M.
   Ambrose, "Coherent Structures in Flame Fronts", arXiv:2507.20918,
   https://arxiv.org/abs/2507.20918. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20918.CosineNemytskii
public import Papers.arxiv_2507_20918.CurveReconstruction
public import Papers.arxiv_2507_20918.DispersionPolynomial
public import Papers.arxiv_2507_20918.LinearizedOperator

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Coordinate-Free Bifurcation Operators, Domain Regularity, and Crandall–Rabinowitz Verification

Formalizes the Banach-space nonlinear and linear coordinate-free traveling-wave operators on
$H^3_{\mathrm{odd}} \times \mathbb{R} \to L^2_{\mathrm{even}}$ from Section 3
(`\label{existenceSection}`, `\label{firstExistenceTheorem}`, `\label{secondExistenceTheorem}`)
of Sultan Aitzhan, Benjamin F. Akers, and David M. Ambrose, *Coherent Structures in Flame Fronts*
(`Traveling_Flames-arxiv.tex`, `arXiv:2507.20918v1`), together with
their open positivity domain `flameOpenDomain`, polynomial-in-`meanCos` smooth extensions, spatial
linearizations, transversality derivatives, Crandall–Rabinowitz simple-eigenvalue verification, and
source-discrepancy witnesses.

All declarations reside in `namespace Papers.arxiv_2507_20918` and rely only on standard Lean
axioms.

## Main declarations

- **Open domain and length-denominator obstruction witnesses**: `flameOpenDomain`,
  `isOpen_flameOpenDomain`, `exists_h3Odd_integral_cos_eq_zero`,
  `exists_h3Odd_not_exists_length_mul_integral_cos`.
- **Coordinate-free operators, shifted maps, and smooth representations**: `linModelMap`,
  `nonlinModelMap`, `nonlinRecastModelMap`,
  `exists_mem_flameOpenDomain_nonlinRecastModelMap_ne_nonlinModelMap`, `linShiftedOp`,
  `nonlinShiftedOp`, `nonlinRecastShiftedOp`, `linSmoothMap`, `nonlinGenSmoothMap`,
  `nonlinSmoothMap`, `nonlinRecastSmoothMap`, `inv_curveArclengthElem_eq_meanCos`,
  `eqOn_linShiftedOp_linSmoothMap`, `eqOn_nonlinShiftedOp_nonlinSmoothMap`,
  `eqOn_nonlinRecastShiftedOp_nonlinRecastSmoothMap`, `contDiffOn_linShiftedOp`,
  `contDiffOn_nonlinShiftedOp`, `contDiffOn_nonlinRecastShiftedOp`.
- **Linearizations, transversality, and Crandall–Rabinowitz verification**:
  `spatialFDeriv_linShiftedOp`, `spatialFDeriv_nonlinShiftedOp`,
  `spatialFDeriv_nonlinRecastShiftedOp`, `deriv_spatialFDeriv_linShiftedOp`,
  `isCrandallRabinowitzAt_linShiftedOp`, `isCrandallRabinowitzAt_nonlinShiftedOp`,
  `isCrandallRabinowitzAt_nonlinRecastShiftedOp`.

## Source correspondence

- `Traveling_Flames-arxiv.tex` (`arXiv:2507.20918v1`):
  - Section 3 (`\label{existenceSection}`): nonlinear map `F` (lines 274–279 and
    `\eqref{NonLinModel}` variant with `1 + \alpha / 2`), linear map `G` (line 434), open-domain
    $C^\infty$ regularity (`contDiffOn_nonlinShiftedOp`, `contDiffOn_linShiftedOp`), spatial
    linearizations (`spatialFDeriv_nonlinShiftedOp`, `spatialFDeriv_linShiftedOp`), and
    Crandall–Rabinowitz simple-eigenvalue verification (`isCrandallRabinowitzAt_nonlinShiftedOp`,
    `isCrandallRabinowitzAt_nonlinRecastShiftedOp`, `isCrandallRabinowitzAt_linShiftedOp`).
-/

public section

noncomputable section

open Bifurcation Filter MeasureTheory Set TauCeti Topology
open scoped ContDiff Real

namespace Papers.arxiv_2507_20918

/-! ### 1. Open Domain, Coordinate-Free Flame Operators, and Smooth Regularity -/

section FlameMaps

/-- Open domain `{ (θ, β) ∈ H^3_odd × ℝ | 0 < meanCos θ }` on which the period curve length
`L = 4π² / ∫₀^{2π} cos(θ)` and arclength element `s_σ = L / (2π)` are positive and finite. -/
@[expose] def flameOpenDomain : Set (H3Odd × ℝ) := {u | 0 < meanCos u.1}

/-- Definitional unfolding of `flameOpenDomain`. -/
theorem flameOpenDomain_def : flameOpenDomain = {u : H3Odd × ℝ | 0 < meanCos u.1} := rfl

/-- Membership characterization for `flameOpenDomain`. -/
@[simp, grind =]
theorem mem_flameOpenDomain_iff {u : H3Odd × ℝ} : u ∈ flameOpenDomain ↔ 0 < meanCos u.1 := Iff.rfl

/-- `flameOpenDomain` is open in `H^3_odd × ℝ`. -/
theorem isOpen_flameOpenDomain : IsOpen flameOpenDomain :=
  isOpen_lt continuous_const (contDiff_meanCos.continuous.comp continuous_fst)

/-- `(0, 1)` lies in `flameOpenDomain`. -/
theorem zero_one_mem_flameOpenDomain : ((0 : H3Odd), (1 : ℝ)) ∈ flameOpenDomain := by
  simp [flameOpenDomain_def]

/-- `(0, 0)` lies in `flameOpenDomain`. -/
theorem zero_zero_mem_flameOpenDomain : ((0 : H3Odd), (0 : ℝ)) ∈ flameOpenDomain := by
  simp [flameOpenDomain_def]

/-- Witness on `H^3_odd` showing that the period-length integral
`∫₀^{2π} cos(evalReal θ σ) dσ` vanishes at `c • sinMode 1` for some `c ∈ (0, π)`. -/
theorem exists_h3Odd_integral_cos_eq_zero :
    ∃ θ : H3Odd, ∫ σ in (0 : ℝ)..(2 * Real.pi), Real.cos (evalReal θ σ) = 0 := by
  obtain ⟨c, _, hc⟩ := exists_sinMode_meanCos_eq_zero
  refine ⟨c • sinMode 1, ?_⟩
  have h := meanCos_eq_integral (c • sinMode 1)
  rw [hc, eq_comm, mul_eq_zero] at h
  exact h.resolve_left (inv_ne_zero Real.two_pi_pos.ne')

/-- Totalization-free obstruction witness: there exists `θ : H3Odd` at which the period-length
relation `L * ∫₀^{2π} cos(θ(σ)) dσ = 4 π^2` has no real solution `L`. -/
theorem exists_h3Odd_not_exists_length_mul_integral_cos :
    ∃ θ : H3Odd, ¬ ∃ L : ℝ,
      L * (∫ σ in (0 : ℝ)..(2 * Real.pi), Real.cos (evalReal θ σ)) = 4 * Real.pi ^ 2 := by
  obtain ⟨θ, hθ⟩ := exists_h3Odd_integral_cos_eq_zero
  refine ⟨θ, fun ⟨L, hL⟩ ↦ ?_⟩
  rw [hθ, mul_zero] at hL
  linarith [show 0 < 4 * Real.pi ^ 2 by positivity]

/-- Linear-velocity traveling-wave operator `G(θ, β; α)`:
`1 + (α - 1) θ_σ / s_σ + 4 θ_{σσσ} / s_σ^3 - β cos(θ)`, with
`s_σ = curveArclengthElem (evalReal θ)`. -/
def linModelMap (α : ℝ) (u : H3Odd × ℝ) : L2Even :=
  let sσ := curveArclengthElem (evalReal u.1)
  constL2Even 1 + ((α - 1) / sσ) • derivH3OddToL2 u.1 + (4 / sσ ^ 3) • deriv3H3Odd u.1 -
    u.2 • cosH3Odd u.1

/-- Nonlinear-velocity traveling-wave operator `F(θ, β; α)` with quadratic curvature coefficient
`1 + α / 2`. -/
def nonlinModelMap (α : ℝ) (u : H3Odd × ℝ) : L2Even :=
  let sσ := curveArclengthElem (evalReal u.1)
  let θσ2 : L2Even := inclH2EvenToL2 (mulH2Even (derivH3Odd u.1) (derivH3Odd u.1))
  let θσ3 : L2Even := inclH2EvenToL2
    (mulH2Even (derivH3Odd u.1) (mulH2Even (derivH3Odd u.1) (derivH3Odd u.1)))
  constL2Even 1 + ((α - 1) / sσ) • derivH3OddToL2 u.1 + ((1 + α / 2) / sσ ^ 2) • θσ2 +
    ((2 * α + 5 * α ^ 2 - α ^ 3 / 3) / sσ ^ 3) • θσ3 +
    ((α ^ 2 * (α + 3)) / sσ ^ 3) • deriv3H3Odd u.1 - u.2 • cosH3Odd u.1

/-- Recast nonlinear-velocity traveling-wave operator `F(θ, β; α)` with quadratic curvature
coefficient `1 + α^2 / 2`. -/
def nonlinRecastModelMap (α : ℝ) (u : H3Odd × ℝ) : L2Even :=
  let sσ := curveArclengthElem (evalReal u.1)
  let θσ2 : L2Even := inclH2EvenToL2 (mulH2Even (derivH3Odd u.1) (derivH3Odd u.1))
  let θσ3 : L2Even := inclH2EvenToL2
    (mulH2Even (derivH3Odd u.1) (mulH2Even (derivH3Odd u.1) (derivH3Odd u.1)))
  constL2Even 1 + ((α - 1) / sσ) • derivH3OddToL2 u.1 + ((1 + α ^ 2 / 2) / sσ ^ 2) • θσ2 +
    ((2 * α + 5 * α ^ 2 - α ^ 3 / 3) / sσ ^ 3) • θσ3 +
    ((α ^ 2 * (α + 3)) / sσ ^ 3) • deriv3H3Odd u.1 - u.2 • cosH3Odd u.1

/-- Definitional unfolding of `linModelMap`. -/
theorem linModelMap_def (α : ℝ) (u : H3Odd × ℝ) :
    linModelMap α u =
      let sσ := curveArclengthElem (evalReal u.1)
      constL2Even 1 + ((α - 1) / sσ) • derivH3OddToL2 u.1 + (4 / sσ ^ 3) • deriv3H3Odd u.1 -
        u.2 • cosH3Odd u.1 := (rfl)

/-- Definitional unfolding of `nonlinModelMap`. -/
theorem nonlinModelMap_def (α : ℝ) (u : H3Odd × ℝ) :
    nonlinModelMap α u =
      let sσ := curveArclengthElem (evalReal u.1)
      let θσ2 : L2Even := inclH2EvenToL2 (mulH2Even (derivH3Odd u.1) (derivH3Odd u.1))
      let θσ3 : L2Even := inclH2EvenToL2
        (mulH2Even (derivH3Odd u.1) (mulH2Even (derivH3Odd u.1) (derivH3Odd u.1)))
      constL2Even 1 + ((α - 1) / sσ) • derivH3OddToL2 u.1 + ((1 + α / 2) / sσ ^ 2) • θσ2 +
        ((2 * α + 5 * α ^ 2 - α ^ 3 / 3) / sσ ^ 3) • θσ3 +
        ((α ^ 2 * (α + 3)) / sσ ^ 3) • deriv3H3Odd u.1 - u.2 • cosH3Odd u.1 := (rfl)

/-- Definitional unfolding of `nonlinRecastModelMap`. -/
theorem nonlinRecastModelMap_def (α : ℝ) (u : H3Odd × ℝ) :
    nonlinRecastModelMap α u =
      let sσ := curveArclengthElem (evalReal u.1)
      let θσ2 : L2Even := inclH2EvenToL2 (mulH2Even (derivH3Odd u.1) (derivH3Odd u.1))
      let θσ3 : L2Even := inclH2EvenToL2
        (mulH2Even (derivH3Odd u.1) (mulH2Even (derivH3Odd u.1) (derivH3Odd u.1)))
      constL2Even 1 + ((α - 1) / sσ) • derivH3OddToL2 u.1 + ((1 + α ^ 2 / 2) / sσ ^ 2) • θσ2 +
        ((2 * α + 5 * α ^ 2 - α ^ 3 / 3) / sσ ^ 3) • θσ3 +
        ((α ^ 2 * (α + 3)) / sσ ^ 3) • deriv3H3Odd u.1 - u.2 • cosH3Odd u.1 := (rfl)

/-- Shifted linear operator `(α, (θ, γ)) ↦ linModelMap α (θ, 1 + γ)` vanishing on `(α, (0, 0))`. -/
@[expose] def linShiftedOp (p : ℝ × (H3Odd × ℝ)) : L2Even := linModelMap p.1 (p.2.1, 1 + p.2.2)

/-- Shifted nonlinear operator `(α, (θ, γ)) ↦ nonlinModelMap α (θ, 1 + γ)`. -/
@[expose] def nonlinShiftedOp (p : ℝ × (H3Odd × ℝ)) : L2Even :=
  nonlinModelMap p.1 (p.2.1, 1 + p.2.2)

/-- Shifted recast nonlinear operator `(α, (θ, γ)) ↦ nonlinRecastModelMap α (θ, 1 + γ)`. -/
@[expose] def nonlinRecastShiftedOp (p : ℝ × (H3Odd × ℝ)) : L2Even :=
  nonlinRecastModelMap p.1 (p.2.1, 1 + p.2.2)

/-- Definitional unfolding of `linShiftedOp`. -/
theorem linShiftedOp_def (p : ℝ × (H3Odd × ℝ)) :
    linShiftedOp p = linModelMap p.1 (p.2.1, 1 + p.2.2) := (rfl)

/-- Definitional unfolding of `nonlinShiftedOp`. -/
theorem nonlinShiftedOp_def (p : ℝ × (H3Odd × ℝ)) :
    nonlinShiftedOp p = nonlinModelMap p.1 (p.2.1, 1 + p.2.2) := (rfl)

/-- Definitional unfolding of `nonlinRecastShiftedOp`. -/
theorem nonlinRecastShiftedOp_def (p : ℝ × (H3Odd × ℝ)) :
    nonlinRecastShiftedOp p = nonlinRecastModelMap p.1 (p.2.1, 1 + p.2.2) := (rfl)

/-- Globally smooth (`C^∞`) polynomial-in-`meanCos` representation of `linShiftedOp`, replacing
`s_σ⁻¹` by `meanCos θ`. -/
def linSmoothMap (p : ℝ × (H3Odd × ℝ)) : L2Even :=
  let m := meanCos p.2.1
  constL2Even 1 + ((p.1 - 1) * m) • derivH3OddToL2 p.2.1 + (4 * m ^ 3) • deriv3H3Odd p.2.1 -
    (1 + p.2.2) • cosH3Odd p.2.1

/-- Definitional unfolding of `linSmoothMap`. -/
theorem linSmoothMap_def (p : ℝ × (H3Odd × ℝ)) :
    linSmoothMap p =
      let m := meanCos p.2.1
      constL2Even 1 + ((p.1 - 1) * m) • derivH3OddToL2 p.2.1 + (4 * m ^ 3) • deriv3H3Odd p.2.1 -
        (1 + p.2.2) • cosH3Odd p.2.1 := (rfl)

/-- Parametric globally smooth (`C^∞`) polynomial-in-`meanCos` nonlinear operator with quadratic
curvature coefficient `qcoeff α`. -/
def nonlinGenSmoothMap (qcoeff : ℝ → ℝ) (p : ℝ × (H3Odd × ℝ)) : L2Even :=
  let m := meanCos p.2.1
  let θσ2 : L2Even := inclH2EvenToL2 (mulH2Even (derivH3Odd p.2.1) (derivH3Odd p.2.1))
  let θσ3 : L2Even := inclH2EvenToL2
    (mulH2Even (derivH3Odd p.2.1) (mulH2Even (derivH3Odd p.2.1) (derivH3Odd p.2.1)))
  constL2Even 1 + ((p.1 - 1) * m) • derivH3OddToL2 p.2.1 + (qcoeff p.1 * m ^ 2) • θσ2 +
    ((2 * p.1 + 5 * p.1 ^ 2 - p.1 ^ 3 / 3) * m ^ 3) • θσ3 +
    (p.1 ^ 2 * (p.1 + 3) * m ^ 3) • deriv3H3Odd p.2.1 - (1 + p.2.2) • cosH3Odd p.2.1

/-- Definitional unfolding of `nonlinGenSmoothMap`. -/
theorem nonlinGenSmoothMap_def (qcoeff : ℝ → ℝ) (p : ℝ × (H3Odd × ℝ)) :
    nonlinGenSmoothMap qcoeff p =
      let m := meanCos p.2.1
      let θσ2 : L2Even := inclH2EvenToL2 (mulH2Even (derivH3Odd p.2.1) (derivH3Odd p.2.1))
      let θσ3 : L2Even := inclH2EvenToL2
        (mulH2Even (derivH3Odd p.2.1) (mulH2Even (derivH3Odd p.2.1) (derivH3Odd p.2.1)))
      constL2Even 1 + ((p.1 - 1) * m) • derivH3OddToL2 p.2.1 + (qcoeff p.1 * m ^ 2) • θσ2 +
        ((2 * p.1 + 5 * p.1 ^ 2 - p.1 ^ 3 / 3) * m ^ 3) • θσ3 +
        (p.1 ^ 2 * (p.1 + 3) * m ^ 3) • deriv3H3Odd p.2.1 - (1 + p.2.2) • cosH3Odd p.2.1 := (rfl)

/-- Globally smooth (`C^∞`) polynomial-in-`meanCos` representation of `nonlinShiftedOp`. -/
def nonlinSmoothMap (p : ℝ × (H3Odd × ℝ)) : L2Even := nonlinGenSmoothMap (fun α ↦ 1 + α / 2) p

/-- Definitional unfolding of `nonlinSmoothMap`. -/
theorem nonlinSmoothMap_def (p : ℝ × (H3Odd × ℝ)) :
    nonlinSmoothMap p = nonlinGenSmoothMap (fun α ↦ 1 + α / 2) p := (rfl)

/-- Globally smooth (`C^∞`) polynomial-in-`meanCos` representation of `nonlinRecastShiftedOp`. -/
def nonlinRecastSmoothMap (p : ℝ × (H3Odd × ℝ)) : L2Even :=
  nonlinGenSmoothMap (fun α ↦ 1 + α ^ 2 / 2) p

/-- Definitional unfolding of `nonlinRecastSmoothMap`. -/
theorem nonlinRecastSmoothMap_def (p : ℝ × (H3Odd × ℝ)) :
    nonlinRecastSmoothMap p = nonlinGenSmoothMap (fun α ↦ 1 + α ^ 2 / 2) p := (rfl)

/-- Inverse arclength element identity `(curveArclengthElem (evalReal θ))⁻¹ = meanCos θ`. -/
theorem inv_curveArclengthElem_eq_meanCos (θ : H3Odd) :
    (curveArclengthElem (evalReal θ))⁻¹ = meanCos θ := by
  rw [curveArclengthElem_def, inv_div, meanCos_eq_integral]; ring

/-- `linShiftedOp` agrees with `linSmoothMap` on `Set.univ ×ˢ flameOpenDomain`. -/
theorem eqOn_linShiftedOp_linSmoothMap :
    Set.EqOn linShiftedOp linSmoothMap (Set.univ ×ˢ flameOpenDomain) := fun ⟨_, _, _⟩ _ ↦ by
  simp only [linShiftedOp_def, linModelMap_def, linSmoothMap_def, div_eq_mul_inv, ← inv_pow,
    inv_curveArclengthElem_eq_meanCos]

/-- `nonlinShiftedOp` agrees with `nonlinSmoothMap` on `Set.univ ×ˢ flameOpenDomain`. -/
theorem eqOn_nonlinShiftedOp_nonlinSmoothMap :
    Set.EqOn nonlinShiftedOp nonlinSmoothMap (Set.univ ×ˢ flameOpenDomain) := fun ⟨_, _, _⟩ _ ↦ by
  simp only [nonlinShiftedOp_def, nonlinModelMap_def, nonlinSmoothMap_def, nonlinGenSmoothMap_def,
    div_eq_mul_inv, ← inv_pow, inv_curveArclengthElem_eq_meanCos]

/-- `nonlinRecastShiftedOp` agrees with `nonlinRecastSmoothMap` on `Set.univ ×ˢ flameOpenDomain`. -/
theorem eqOn_nonlinRecastShiftedOp_nonlinRecastSmoothMap :
    Set.EqOn nonlinRecastShiftedOp nonlinRecastSmoothMap (Set.univ ×ˢ flameOpenDomain) :=
  fun ⟨_, _, _⟩ _ ↦ by
    simp only [nonlinRecastShiftedOp_def, nonlinRecastModelMap_def, nonlinRecastSmoothMap_def,
      nonlinGenSmoothMap_def, div_eq_mul_inv, ← inv_pow, inv_curveArclengthElem_eq_meanCos]

/-- On `flameOpenDomain` at the bifurcation parameter `flameAlpha0 1`, there exists
`u ∈ flameOpenDomain` such that `nonlinRecastModelMap (flameAlpha0 1) u ≠
nonlinModelMap (flameAlpha0 1) u`. -/
theorem exists_mem_flameOpenDomain_nonlinRecastModelMap_ne_nonlinModelMap :
    ∃ u ∈ flameOpenDomain,
      nonlinRecastModelMap (flameAlpha0 1) u ≠ nonlinModelMap (flameAlpha0 1) u := by
  let θ₀ : H3Odd := (1 / 2 : ℝ) • sinMode 1
  let u : H3Odd × ℝ := (θ₀, 1)
  have hu : u ∈ flameOpenDomain := by
    rw [mem_flameOpenDomain_iff, meanCos_eq_integral]
    have hcos_half : 0 < Real.cos (1 / 2) :=
      Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.two_le_pi], by linarith [Real.two_le_pi]⟩
    have hcont : Continuous fun σ : ℝ ↦ Real.cos (evalReal θ₀ σ) :=
      Real.continuous_cos.comp (evalReal θ₀).continuous
    have hge : ∀ σ : ℝ, Real.cos (1 / 2) ≤ Real.cos (evalReal θ₀ σ) := fun σ ↦ by
      have hev : evalReal θ₀ σ = (1 / 2 : ℝ) * Real.sin σ := by simp [θ₀]
      have habs : |(1 / 2 : ℝ) * Real.sin σ| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg (by norm_num)]
        exact mul_le_of_le_one_right (by norm_num) (Real.abs_sin_le_one σ)
      rw [hev]
      calc Real.cos (1 / 2)
          ≤ Real.cos (|(1 / 2 : ℝ) * Real.sin σ|) :=
            Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.two_le_pi]) habs
        _ = Real.cos ((1 / 2 : ℝ) * Real.sin σ) := Real.cos_abs _
    have hint_ge := intervalIntegral.integral_mono_on (μ := volume) Real.two_pi_pos.le
      ((continuous_const : Continuous fun _ : ℝ ↦ Real.cos (1 / 2)).intervalIntegrable
        0 (2 * Real.pi))
      (hcont.intervalIntegrable 0 (2 * Real.pi)) fun σ _ ↦ hge σ
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_ge
    exact mul_pos (inv_pos.mpr Real.two_pi_pos)
      (lt_of_lt_of_le (mul_pos Real.two_pi_pos hcos_half) hint_ge)
  refine ⟨u, hu, fun heq ↦ ?_⟩
  let α₀ := flameAlpha0 1
  let sσ := curveArclengthElem (evalReal θ₀)
  let w : H2Even := mulH2Even (derivH3Odd θ₀) (derivH3Odd θ₀)
  let θσ2 : L2Even := inclH2EvenToL2 w
  have hsub : nonlinRecastModelMap α₀ u - nonlinModelMap α₀ u =
      (((1 + α₀ ^ 2 / 2) / sσ ^ 2) - ((1 + α₀ / 2) / sσ ^ 2)) • θσ2 := by
    rw [nonlinRecastModelMap_def, nonlinModelMap_def]; dsimp only [u, sσ, w, θσ2]; rw [sub_smul]
    abel
  have hsc_eq : ((1 + α₀ ^ 2 / 2) / sσ ^ 2) - ((1 + α₀ / 2) / sσ ^ 2) =
      ((α₀ ^ 2 - α₀) / 2) * (meanCos θ₀) ^ 2 := by
    simp only [sσ, div_eq_mul_inv, ← inv_pow, inv_curveArclengthElem_eq_meanCos]; ring
  have hα₀_lt : α₀ < -3 := flameAlpha0_lt_neg_three (by norm_num : 1 ≤ 1)
  have hsc_pos : 0 < ((α₀ ^ 2 - α₀) / 2) * (meanCos θ₀) ^ 2 :=
    mul_pos (by nlinarith) (pow_pos hu 2)
  rw [heq, sub_self, hsc_eq, eq_comm, smul_eq_zero] at hsub
  have hθσ2 : θσ2 = 0 := hsub.resolve_left hsc_pos.ne'
  have hw0 : w.1 = 0 := by ext n; simpa [θσ2] using congrArg (fun x : L2Even ↦ x.1.coeff n) hθσ2
  have hpt0 : CircleSobolev.toContinuousMap (2 * Real.pi) (show (1 / 2 : ℝ) < 2 by norm_num)
      w.1 ((0 : ℝ) : AddCircle (2 * Real.pi)) = 0 := by simp [hw0]
  rw [toContinuousMap_mulH2Even, mul_self_eq_zero] at hpt0
  have hd0_zero : evalRealDeriv θ₀ 0 = 0 := by rw [evalRealDeriv_apply, hpt0, Complex.zero_re]
  have hfun : (evalReal θ₀ : ℝ → ℝ) = fun σ ↦ (1 / 2 : ℝ) * Real.sin σ := by ext σ; simp [θ₀]
  have hd1 := hasDerivAt_evalReal θ₀ 0; rw [hfun] at hd1
  have hd2 : HasDerivAt (fun σ : ℝ ↦ (1 / 2 : ℝ) * Real.sin σ) ((1 / 2 : ℝ) * Real.cos 0) 0 :=
    (Real.hasDerivAt_sin 0).const_mul (1 / 2)
  have hd0_half : evalRealDeriv θ₀ 0 = 1 / 2 := by simpa using hd1.unique hd2
  linarith

private lemma contDiff_paramMeanCos :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (H3Odd × ℝ) ↦ meanCos p.2.1) :=
  (contDiff_meanCos.comp (contDiff_fst.comp contDiff_snd)).of_le le_top
private lemma contDiff_paramCosH3Odd :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (H3Odd × ℝ) ↦ cosH3Odd p.2.1) :=
  (contDiff_cosH3Odd.comp (contDiff_fst.comp contDiff_snd)).of_le le_top
private lemma contDiff_paramDeriv1 :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (H3Odd × ℝ) ↦ derivH3OddToL2 p.2.1) :=
  (derivH3OddToL2.contDiff.comp (contDiff_fst.comp contDiff_snd)).of_le le_top
private lemma contDiff_paramDeriv3 :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (H3Odd × ℝ) ↦ deriv3H3Odd p.2.1) :=
  (deriv3H3Odd.contDiff.comp (contDiff_fst.comp contDiff_snd)).of_le le_top
private lemma contDiff_paramAlpha : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (H3Odd × ℝ) ↦ p.1) :=
  contDiff_fst.of_le le_top
private lemma contDiff_paramGamma : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (H3Odd × ℝ) ↦ p.2.2) :=
  (contDiff_snd.comp contDiff_snd).of_le le_top

private lemma contDiff_θσ2 :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (H3Odd × ℝ) ↦
      inclH2EvenToL2 (mulH2Even (derivH3Odd p.2.1) (derivH3Odd p.2.1))) :=
  have hθσ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (H3Odd × ℝ) ↦ derivH3Odd p.2.1) :=
    (derivH3Odd.contDiff.comp (contDiff_fst.comp contDiff_snd)).of_le le_top
  (inclH2EvenToL2.contDiff.of_le le_top).comp
    (mulH2Even.isBoundedBilinearMap.contDiff.comp (hθσ.prodMk hθσ))

private lemma contDiff_θσ3 :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (H3Odd × ℝ) ↦
      inclH2EvenToL2
        (mulH2Even (derivH3Odd p.2.1) (mulH2Even (derivH3Odd p.2.1) (derivH3Odd p.2.1)))) :=
  have hθσ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (H3Odd × ℝ) ↦ derivH3Odd p.2.1) :=
    (derivH3Odd.contDiff.comp (contDiff_fst.comp contDiff_snd)).of_le le_top
  have hq : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (H3Odd × ℝ) ↦ mulH2Even (derivH3Odd p.2.1) (derivH3Odd p.2.1)) :=
    (mulH2Even.isBoundedBilinearMap.contDiff.of_le le_top).comp (hθσ.prodMk hθσ)
  (inclH2EvenToL2.contDiff.of_le le_top).comp
    ((mulH2Even.isBoundedBilinearMap.contDiff.of_le le_top).comp (hθσ.prodMk hq))

/-- `linSmoothMap` is `C^∞` everywhere on `ℝ × (H^3_odd × ℝ)`. -/
theorem contDiff_linSmoothMap : ContDiff ℝ (⊤ : ℕ∞) linSmoothMap := by
  rw [funext linSmoothMap_def]
  exact (((contDiff_const.add (((contDiff_paramAlpha.sub contDiff_const).mul
    contDiff_paramMeanCos).smul contDiff_paramDeriv1)).add
    ((contDiff_const.mul (contDiff_paramMeanCos.pow 3)).smul contDiff_paramDeriv3)).sub
    ((contDiff_const.add contDiff_paramGamma).smul contDiff_paramCosH3Odd))

private lemma contDiff_nonlinGenSmoothMap {qcoeff : ℝ → ℝ} (hq : ContDiff ℝ (⊤ : ℕ∞) qcoeff) :
    ContDiff ℝ (⊤ : ℕ∞) (nonlinGenSmoothMap qcoeff) := by
  rw [funext (nonlinGenSmoothMap_def qcoeff)]
  have hc2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × (H3Odd × ℝ) ↦ qcoeff p.1 * meanCos p.2.1 ^ 2) :=
    (hq.comp contDiff_paramAlpha).mul (contDiff_paramMeanCos.pow 2)
  have hc3 : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (H3Odd × ℝ) ↦ (2 * p.1 + 5 * p.1 ^ 2 - p.1 ^ 3 / 3) * meanCos p.2.1 ^ 3) :=
    (((contDiff_const.mul contDiff_paramAlpha).add
      (contDiff_const.mul (contDiff_paramAlpha.pow 2))).sub
      ((contDiff_paramAlpha.pow 3).div_const 3)).mul (contDiff_paramMeanCos.pow 3)
  have hcd3 : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × (H3Odd × ℝ) ↦ p.1 ^ 2 * (p.1 + 3) * meanCos p.2.1 ^ 3) :=
    ((contDiff_paramAlpha.pow 2).mul (contDiff_paramAlpha.add contDiff_const)).mul
      (contDiff_paramMeanCos.pow 3)
  exact (((((contDiff_const.add (((contDiff_paramAlpha.sub contDiff_const).mul
    contDiff_paramMeanCos).smul contDiff_paramDeriv1)).add
    (hc2.smul contDiff_θσ2)).add (hc3.smul contDiff_θσ3)).add
    (hcd3.smul contDiff_paramDeriv3)).sub
    ((contDiff_const.add contDiff_paramGamma).smul contDiff_paramCosH3Odd))

/-- `nonlinSmoothMap` is `C^∞` everywhere on `ℝ × (H^3_odd × ℝ)`. -/
theorem contDiff_nonlinSmoothMap : ContDiff ℝ (⊤ : ℕ∞) nonlinSmoothMap := by
  rw [funext nonlinSmoothMap_def]
  exact contDiff_nonlinGenSmoothMap (contDiff_const.add (contDiff_id.div_const 2))

/-- `nonlinRecastSmoothMap` is `C^∞` everywhere on `ℝ × (H^3_odd × ℝ)`. -/
theorem contDiff_nonlinRecastSmoothMap : ContDiff ℝ (⊤ : ℕ∞) nonlinRecastSmoothMap := by
  rw [funext nonlinRecastSmoothMap_def]
  exact contDiff_nonlinGenSmoothMap (contDiff_const.add ((contDiff_id.pow 2).div_const 2))

/-- `linShiftedOp` is `C^∞` on the open neighborhood `ℝ × flameOpenDomain`. -/
theorem contDiffOn_linShiftedOp :
    ContDiffOn ℝ (⊤ : ℕ∞) linShiftedOp (Set.univ ×ˢ flameOpenDomain) :=
  contDiff_linSmoothMap.contDiffOn.congr eqOn_linShiftedOp_linSmoothMap

/-- `nonlinShiftedOp` is `C^∞` on the open neighborhood `ℝ × flameOpenDomain`. -/
theorem contDiffOn_nonlinShiftedOp :
    ContDiffOn ℝ (⊤ : ℕ∞) nonlinShiftedOp (Set.univ ×ˢ flameOpenDomain) :=
  contDiff_nonlinSmoothMap.contDiffOn.congr eqOn_nonlinShiftedOp_nonlinSmoothMap

/-- `nonlinRecastShiftedOp` is `C^∞` on the open neighborhood `ℝ × flameOpenDomain`. -/
theorem contDiffOn_nonlinRecastShiftedOp :
    ContDiffOn ℝ (⊤ : ℕ∞) nonlinRecastShiftedOp (Set.univ ×ˢ flameOpenDomain) :=
  contDiff_nonlinRecastSmoothMap.contDiffOn.congr eqOn_nonlinRecastShiftedOp_nonlinRecastSmoothMap

/-- Trivial branch vanishing: `linShiftedOp (α, (0, 0)) = 0` for all `α : ℝ`. -/
@[simp]
theorem linShiftedOp_zero (α : ℝ) : linShiftedOp (α, (0, 0)) = 0 := by
  simp [linShiftedOp_def, linModelMap_def]

/-- Trivial branch vanishing: `nonlinShiftedOp (α, (0, 0)) = 0` for all `α : ℝ`. -/
@[simp]
theorem nonlinShiftedOp_zero (α : ℝ) : nonlinShiftedOp (α, (0, 0)) = 0 := by
  simp [nonlinShiftedOp_def, nonlinModelMap_def]

/-- Trivial branch vanishing: `nonlinRecastShiftedOp (α, (0, 0)) = 0` for all `α : ℝ`. -/
@[simp]
theorem nonlinRecastShiftedOp_zero (α : ℝ) : nonlinRecastShiftedOp (α, (0, 0)) = 0 := by
  simp [nonlinRecastShiftedOp_def, nonlinRecastModelMap_def]

end FlameMaps

/-! ### 2. Spatial Linearizations, Transversality, and Crandall–Rabinowitz Verification -/

section LinearizationAndCR

private lemma hasFDerivAt_smul_linear_at_zero {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s : ℝ × E → ℝ} {s' : (ℝ × E) →L[ℝ] ℝ} {α : ℝ}
    (hs : HasFDerivAt s s' (α, 0)) (L : E →L[ℝ] Y) :
    HasFDerivAt (fun p : ℝ × E ↦ s p • L p.2)
      ((s (α, 0) • L).comp (ContinuousLinearMap.snd ℝ ℝ E)) (α, 0) := by
  have hL : HasFDerivAt (fun p : ℝ × E ↦ L p.2) (L.comp (ContinuousLinearMap.snd ℝ ℝ E)) (α, 0) :=
    L.hasFDerivAt.comp (α, (0 : E)) (hasFDerivAt_snd (𝕜 := ℝ))
  refine (hs.fun_smul hL).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨_, _⟩; simp
private lemma hasFDerivAt_smul_quad_at_zero {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {s : ℝ × E → ℝ} {s' : (ℝ × E) →L[ℝ] ℝ} {Q : E → Y} {α : ℝ}
    (hs : HasFDerivAt s s' (α, 0)) (hQ0 : Q 0 = 0)
    (hQd : HasFDerivAt Q (0 : E →L[ℝ] Y) 0) :
    HasFDerivAt (fun p : ℝ × E ↦ s p • Q p.2) (0 : (ℝ × E) →L[ℝ] Y) (α, 0) := by
  have hQp : HasFDerivAt (fun p : ℝ × E ↦ Q p.2) (0 : (ℝ × E) →L[ℝ] Y) (α, 0) := by
    simpa only [Function.comp_def, ContinuousLinearMap.zero_comp] using
      hQd.comp (α, (0 : E)) (hasFDerivAt_snd (𝕜 := ℝ))
  refine (hs.fun_smul hQp).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨_, _⟩; simp [hQ0]
private lemma hasFDerivAt_mul_derivH3Odd_sq_zero :
    HasFDerivAt (fun v : H3Odd ↦ mulH2Even (derivH3Odd v) (derivH3Odd v))
      (0 : H3Odd →L[ℝ] H2Even) 0 := by
  have hp := (derivH3Odd.hasFDerivAt (x := (0 : H3Odd))).prodMk
    (derivH3Odd.hasFDerivAt (x := (0 : H3Odd)))
  have hbil := mulH2Even.isBoundedBilinearMap.hasFDerivAt ((0 : H2Even), (0 : H2Even))
  rw [show ((0 : H2Even), (0 : H2Even)) = (derivH3Odd 0, derivH3Odd 0) by simp] at hbil
  refine (hbil.comp (0 : H3Odd) hp).congr_fderiv ?_
  ext v; simp
private lemma hasFDerivAt_θσ2_zero :
    HasFDerivAt (fun v : H3Odd ↦ inclH2EvenToL2 (mulH2Even (derivH3Odd v) (derivH3Odd v)))
      (0 : H3Odd →L[ℝ] L2Even) 0 := by
  simpa only [Function.comp_def, ContinuousLinearMap.comp_zero] using
    inclH2EvenToL2.hasFDerivAt.comp (0 : H3Odd) hasFDerivAt_mul_derivH3Odd_sq_zero
private lemma hasFDerivAt_θσ3_zero :
    HasFDerivAt
      (fun v : H3Odd ↦
        inclH2EvenToL2 (mulH2Even (derivH3Odd v) (mulH2Even (derivH3Odd v) (derivH3Odd v))))
      (0 : H3Odd →L[ℝ] L2Even) 0 := by
  have hc : HasFDerivAt
      (fun v : H3Odd ↦ mulH2Even (derivH3Odd v) (mulH2Even (derivH3Odd v) (derivH3Odd v)))
      (0 : H3Odd →L[ℝ] H2Even) 0 := by
    have hp := (derivH3Odd.hasFDerivAt (x := (0 : H3Odd))).prodMk hasFDerivAt_mul_derivH3Odd_sq_zero
    have hbil := mulH2Even.isBoundedBilinearMap.hasFDerivAt ((0 : H2Even), (0 : H2Even))
    rw [show ((0 : H2Even), (0 : H2Even)) =
      (derivH3Odd 0, mulH2Even (derivH3Odd 0) (derivH3Odd 0)) by simp] at hbil
    refine (hbil.comp (0 : H3Odd) hp).congr_fderiv ?_
    ext v; simp
  simpa only [Function.comp_def, ContinuousLinearMap.comp_zero] using
    inclH2EvenToL2.hasFDerivAt.comp (0 : H3Odd) hc
private lemma hasFDerivAt_paramMeanCos_zero (α : ℝ) :
    HasFDerivAt (fun p : ℝ × (H3Odd × ℝ) ↦ meanCos p.2.1)
      (0 : (ℝ × (H3Odd × ℝ)) →L[ℝ] ℝ) (α, (0, 0)) := by
  simpa only [Function.comp_def, ContinuousLinearMap.zero_comp] using
    hasFDerivAt_meanCos_zero.comp (α, ((0 : H3Odd), (0 : ℝ)))
      ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := H3Odd × ℝ)).fst)
private lemma hasFDerivAt_cos_term_zero (α : ℝ) :
    HasFDerivAt (fun p : ℝ × (H3Odd × ℝ) ↦ (1 + p.2.2) • cosH3Odd p.2.1)
      (constL2Even.comp ((ContinuousLinearMap.snd ℝ H3Odd ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (H3Odd × ℝ)))) (α, (0, 0)) := by
  have hs : HasFDerivAt (fun p : ℝ × (H3Odd × ℝ) ↦ (1 : ℝ) + p.2.2)
      ((ContinuousLinearMap.snd ℝ H3Odd ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (H3Odd × ℝ)))
      (α, (0, 0)) :=
    ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := H3Odd × ℝ)).snd).const_add (1 : ℝ)
  have hc : HasFDerivAt (fun p : ℝ × (H3Odd × ℝ) ↦ cosH3Odd p.2.1)
      (0 : (ℝ × (H3Odd × ℝ)) →L[ℝ] L2Even) (α, (0, 0)) := by
    simpa only [Function.comp_def, ContinuousLinearMap.zero_comp] using
      hasFDerivAt_cosH3Odd_zero.comp (α, ((0 : H3Odd), (0 : ℝ)))
        ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := H3Odd × ℝ)).fst)
  refine (hs.fun_smul hc).congr_fderiv ?_
  apply ContinuousLinearMap.ext; rintro ⟨dα, dv, dγ⟩; simp only [cosH3Odd_zero]
  change (1 + (0 : ℝ)) • (0 : L2Even) + dγ • constL2Even 1 = constL2Even dγ
  rw [smul_zero, zero_add, ← map_smul, smul_eq_mul, mul_one]

private lemma spatialFDeriv_linSmoothMap (α : ℝ) :
    spatialFDeriv (𝕜 := ℝ) linSmoothMap 0 α = flameLinearOp (α - 1) 4 := by
  have hα : HasFDerivAt (fun p : ℝ × (H3Odd × ℝ) ↦ p.1)
      (ContinuousLinearMap.fst ℝ ℝ (H3Odd × ℝ)) (α, (0, 0)) :=
    hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := H3Odd × ℝ)
  have hm := hasFDerivAt_paramMeanCos_zero α
  have ht1 := hasFDerivAt_smul_linear_at_zero ((hα.sub_const (1 : ℝ)).fun_mul hm)
    (derivH3OddToL2.comp (ContinuousLinearMap.fst ℝ H3Odd ℝ))
  have ht3 := hasFDerivAt_smul_linear_at_zero ((hm.pow 3).const_mul (4 : ℝ))
    (deriv3H3Odd.comp (ContinuousLinearMap.fst ℝ H3Odd ℝ))
  have hc0 : HasFDerivAt (fun _ : ℝ × (H3Odd × ℝ) ↦ constL2Even 1)
      (0 : (ℝ × (H3Odd × ℝ)) →L[ℝ] L2Even) (α, (0, 0)) :=
    hasFDerivAt_const (constL2Even 1) (α, ((0 : H3Odd), (0 : ℝ)))
  have hsum : HasFDerivAt linSmoothMap _ (α, (0 : H3Odd × ℝ)) :=
    (((hc0.fun_add ht1).fun_add ht3).fun_sub (hasFDerivAt_cos_term_zero α)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hfderiv : fderiv ℝ linSmoothMap (α, (0 : H3Odd × ℝ)) =
      (flameLinearOp (α - 1) 4).comp (ContinuousLinearMap.snd ℝ ℝ (H3Odd × ℝ)) := by
    rw [hsum.fderiv]; apply ContinuousLinearMap.ext; rintro ⟨dα, dv, dγ⟩; simp [flameLinearOp_apply]
  rw [spatialFDeriv_def, hfderiv, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.snd_comp_inr, ContinuousLinearMap.comp_id]

private lemma spatialFDeriv_nonlinGenSmoothMap (α : ℝ)
    {qcoeff : ℝ → ℝ} {q' : ℝ} (hq : HasDerivAt qcoeff q' α) :
    spatialFDeriv (𝕜 := ℝ) (nonlinGenSmoothMap qcoeff) 0 α =
      flameLinearOp (α - 1) (α ^ 2 * (α + 3)) := by
  have hm := hasFDerivAt_paramMeanCos_zero α
  have hα : HasFDerivAt (fun p : ℝ × (H3Odd × ℝ) ↦ p.1)
      (ContinuousLinearMap.fst ℝ ℝ (H3Odd × ℝ)) (α, (0, 0)) :=
    hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := H3Odd × ℝ)
  have hc2 := (hq.hasFDerivAt.comp (α, ((0 : H3Odd), (0 : ℝ))) hα).fun_mul (hm.pow 2)
  have hc3 := (((hα.const_mul 2).fun_add ((hα.pow 2).const_mul 5)).fun_sub
    ((hα.pow 3).mul_const (3⁻¹ : ℝ))).fun_mul (hm.pow 3)
  have hcd3 := ((hα.pow 2).fun_mul (hα.add_const (3 : ℝ))).fun_mul (hm.pow 3)
  have ht1 := hasFDerivAt_smul_linear_at_zero ((hα.sub_const (1 : ℝ)).fun_mul hm)
    (derivH3OddToL2.comp (ContinuousLinearMap.fst ℝ H3Odd ℝ))
  have ht2 := hasFDerivAt_smul_quad_at_zero hc2 (by simp)
    (hasFDerivAt_θσ2_zero.comp (0 : H3Odd × ℝ) (hasFDerivAt_fst (𝕜 := ℝ) (E := H3Odd) (F := ℝ)))
  have ht3 := hasFDerivAt_smul_quad_at_zero hc3 (by simp)
    (hasFDerivAt_θσ3_zero.comp (0 : H3Odd × ℝ) (hasFDerivAt_fst (𝕜 := ℝ) (E := H3Odd) (F := ℝ)))
  have htd3 := hasFDerivAt_smul_linear_at_zero hcd3
    (deriv3H3Odd.comp (ContinuousLinearMap.fst ℝ H3Odd ℝ))
  have hc0 : HasFDerivAt (fun _ : ℝ × (H3Odd × ℝ) ↦ constL2Even 1)
      (0 : (ℝ × (H3Odd × ℝ)) →L[ℝ] L2Even) (α, (0, 0)) :=
    hasFDerivAt_const (constL2Even 1) (α, ((0 : H3Odd), (0 : ℝ)))
  have hsum : HasFDerivAt (nonlinGenSmoothMap qcoeff) _ (α, (0 : H3Odd × ℝ)) :=
    (((((hc0.fun_add ht1).fun_add ht2).fun_add ht3).fun_add htd3).fun_sub
      (hasFDerivAt_cos_term_zero α)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun p ↦ by simp [nonlinGenSmoothMap_def, div_eq_mul_inv])
  have hfderiv : fderiv ℝ (nonlinGenSmoothMap qcoeff) (α, (0 : H3Odd × ℝ)) =
      (flameLinearOp (α - 1) (α ^ 2 * (α + 3))).comp (ContinuousLinearMap.snd ℝ ℝ (H3Odd × ℝ)) := by
    rw [hsum.fderiv]; apply ContinuousLinearMap.ext; rintro ⟨dα, dv, dγ⟩; simp [flameLinearOp_apply]
  rw [spatialFDeriv_def, hfderiv, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.snd_comp_inr, ContinuousLinearMap.comp_id]

private lemma spatialFDeriv_nonlinSmoothMap (α : ℝ) :
    spatialFDeriv (𝕜 := ℝ) nonlinSmoothMap 0 α =
      flameLinearOp (α - 1) (α ^ 2 * (α + 3)) := by
  rw [funext nonlinSmoothMap_def]
  exact spatialFDeriv_nonlinGenSmoothMap α
    ((hasDerivAt_const α (1 : ℝ)).add ((hasDerivAt_id α).div_const 2))

private lemma spatialFDeriv_nonlinRecastSmoothMap (α : ℝ) :
    spatialFDeriv (𝕜 := ℝ) nonlinRecastSmoothMap 0 α =
      flameLinearOp (α - 1) (α ^ 2 * (α + 3)) := by
  rw [funext nonlinRecastSmoothMap_def]
  exact spatialFDeriv_nonlinGenSmoothMap α
    ((hasDerivAt_const α (1 : ℝ)).add ((hasDerivAt_pow 2 α).div_const 2))

/-- Spatial linearization of `linShiftedOp` at `(α, (0, 0))`: `flameLinearOp (α - 1) 4`. -/
theorem spatialFDeriv_linShiftedOp (α : ℝ) :
    spatialFDeriv (𝕜 := ℝ) linShiftedOp 0 α = flameLinearOp (α - 1) 4 := by
  have heq : linShiftedOp =ᶠ[𝓝 (α, (0 : H3Odd × ℝ))] linSmoothMap :=
    Filter.eventuallyEq_of_mem
      ((isOpen_univ.prod isOpen_flameOpenDomain).mem_nhds ⟨trivial, zero_zero_mem_flameOpenDomain⟩)
      eqOn_linShiftedOp_linSmoothMap
  rw [spatialFDeriv_def, heq.fderiv_eq, ← spatialFDeriv_def, spatialFDeriv_linSmoothMap]

/-- Spatial linearization of `nonlinShiftedOp` at `(α, (0, 0))`:
`flameLinearOp (α - 1) (α^2 (α + 3))`. -/
theorem spatialFDeriv_nonlinShiftedOp (α : ℝ) :
    spatialFDeriv (𝕜 := ℝ) nonlinShiftedOp 0 α =
      flameLinearOp (α - 1) (α ^ 2 * (α + 3)) := by
  have heq : nonlinShiftedOp =ᶠ[𝓝 (α, (0 : H3Odd × ℝ))] nonlinSmoothMap :=
    Filter.eventuallyEq_of_mem
      ((isOpen_univ.prod isOpen_flameOpenDomain).mem_nhds ⟨trivial, zero_zero_mem_flameOpenDomain⟩)
      eqOn_nonlinShiftedOp_nonlinSmoothMap
  rw [spatialFDeriv_def, heq.fderiv_eq, ← spatialFDeriv_def, spatialFDeriv_nonlinSmoothMap]

/-- Spatial linearization of `nonlinRecastShiftedOp` at `(α, (0, 0))`:
`flameLinearOp (α - 1) (α^2 (α + 3))`. -/
theorem spatialFDeriv_nonlinRecastShiftedOp (α : ℝ) :
    spatialFDeriv (𝕜 := ℝ) nonlinRecastShiftedOp 0 α =
      flameLinearOp (α - 1) (α ^ 2 * (α + 3)) := by
  have heq : nonlinRecastShiftedOp =ᶠ[𝓝 (α, (0 : H3Odd × ℝ))] nonlinRecastSmoothMap :=
    Filter.eventuallyEq_of_mem
      ((isOpen_univ.prod isOpen_flameOpenDomain).mem_nhds ⟨trivial, zero_zero_mem_flameOpenDomain⟩)
      eqOn_nonlinRecastShiftedOp_nonlinRecastSmoothMap
  rw [spatialFDeriv_def, heq.fderiv_eq, ← spatialFDeriv_def, spatialFDeriv_nonlinRecastSmoothMap]

/-- Parameter derivative of the spatial linearization of `linShiftedOp` at `α`: `(v, γ) ↦ v_σ`. -/
theorem deriv_spatialFDeriv_linShiftedOp (α : ℝ) :
    _root_.deriv (spatialFDeriv (𝕜 := ℝ) linShiftedOp 0) α =
      derivH3OddToL2.comp (ContinuousLinearMap.fst ℝ H3Odd ℝ) := by
  rw [funext spatialFDeriv_linShiftedOp]
  let D1 : (H3Odd × ℝ) →L[ℝ] L2Even := derivH3OddToL2.comp (ContinuousLinearMap.fst ℝ H3Odd ℝ)
  let C₀ : (H3Odd × ℝ) →L[ℝ] L2Even :=
    (4 : ℝ) • deriv3H3Odd.comp (ContinuousLinearMap.fst ℝ H3Odd ℝ) -
      constL2Even.comp (ContinuousLinearMap.snd ℝ H3Odd ℝ)
  have heq : (fun t : ℝ ↦ flameLinearOp (t - 1) 4) = fun t : ℝ ↦ (t - 1) • D1 + C₀ := by
    ext1 t; apply ContinuousLinearMap.ext; rintro ⟨v, γ⟩; simp [flameLinearOp_apply, D1, C₀]; abel
  rw [heq]
  have hsub : HasDerivAt (fun t : ℝ ↦ t - 1) 1 α := by simpa using (hasDerivAt_id α).sub_const 1
  exact (by simpa using (hsub.smul_const D1).add_const C₀ :
    HasDerivAt (fun t : ℝ ↦ (t - 1) • D1 + C₀) D1 α).deriv

/-- The linear flame-front operator `linShiftedOp` satisfies `IsCrandallRabinowitzAt` at
`α₁ = 4 k₀^2 + 1` along `(sinMode k₀, 0)` for every `k₀ ≥ 1`. -/
theorem isCrandallRabinowitzAt_linShiftedOp {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    IsCrandallRabinowitzAt linShiftedOp (4 * (k₀ : ℝ) ^ 2 + 1) (sinMode k₀, 0) := by
  let α₁ : ℝ := 4 * (k₀ : ℝ) ^ 2 + 1
  have hc2 : ContDiffAt ℝ 2 linShiftedOp (α₁, (0, 0)) :=
    (contDiffOn_linShiftedOp.contDiffAt
      ((isOpen_univ.prod isOpen_flameOpenDomain).mem_nhds
        ⟨trivial, zero_zero_mem_flameOpenDomain⟩)).of_le (by simp)
  have hsp : spatialFDeriv (𝕜 := ℝ) linShiftedOp 0 α₁ = flameLinearOp (α₁ - 1) 4 :=
    spatialFDeriv_linShiftedOp α₁
  have hroot : α₁ - 1 = 4 * (k₀ : ℝ) ^ 2 := by simp [α₁]
  obtain ⟨hcl, hrk, _⟩ := range_flameLinearOp_codim_one hk₀ (by norm_num) hroot
  have hker := ker_flameLinearOp_eq_span hk₀ (by norm_num) hroot
  have hv0 : (sinMode k₀, (0 : ℝ)) ≠ 0 := by simp [sinMode_ne_zero hk₀]
  refine ⟨hc2, Filter.Eventually.of_forall linShiftedOp_zero, hv0, by rw [hsp, hker],
    by rw [hsp]; exact hcl, by rw [hsp]; exact hrk, ?_⟩
  rw [deriv_spatialFDeriv_linShiftedOp α₁, hsp, range_flameLinearOp_eq_ker hk₀ (by norm_num) hroot]
  change cosCoeffEven k₀ (derivH3OddToL2 (sinMode k₀)) ≠ 0
  rw [derivH3OddToL2_sinMode, map_smul, cosCoeffEven_cosMode]
  have hk0 : (k₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : k₀ ≠ 0)
  simp [hk0]

private theorem isCrandallRabinowitzAt_nonlin_aux {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    {F : ℝ × (H3Odd × ℝ) → L2Even}
    (hF_cd : ContDiffOn ℝ (⊤ : ℕ∞) F (Set.univ ×ˢ flameOpenDomain))
    (hF_zero : ∀ α, F (α, (0, 0)) = 0)
    (hF_sp : ∀ α, spatialFDeriv (𝕜 := ℝ) F 0 α = flameLinearOp (α - 1) (α ^ 2 * (α + 3))) :
    IsCrandallRabinowitzAt F (flameAlpha0 k₀) (sinMode k₀, 0) := by
  let α₀ := flameAlpha0 k₀
  have hc2 : ContDiffAt ℝ 2 F (α₀, (0, 0)) :=
    (hF_cd.contDiffAt
      ((isOpen_univ.prod isOpen_flameOpenDomain).mem_nhds
        ⟨trivial, zero_zero_mem_flameOpenDomain⟩)).of_le (by simp)
  have hlt : α₀ < -3 := flameAlpha0_lt_neg_three hk₀
  have hc₃ : α₀ ^ 2 * (α₀ + 3) ≠ 0 := mul_ne_zero (pow_ne_zero 2 (by linarith)) (by linarith)
  have hroot : α₀ - 1 = (α₀ ^ 2 * (α₀ + 3)) * (k₀ : ℝ) ^ 2 := by
    have hq := flameCubicEval_flameAlpha0 hk₀; rw [flameCubicEval_def] at hq; linarith
  obtain ⟨hcl, hrk, _⟩ := range_flameLinearOp_codim_one hk₀ hc₃ hroot
  have hker := ker_flameLinearOp_eq_span hk₀ hc₃ hroot
  have hv0 : (sinMode k₀, (0 : ℝ)) ≠ 0 := by simp [sinMode_ne_zero hk₀]
  let D1 : (H3Odd × ℝ) →L[ℝ] L2Even := derivH3OddToL2.comp (ContinuousLinearMap.fst ℝ H3Odd ℝ)
  let D3 : (H3Odd × ℝ) →L[ℝ] L2Even := deriv3H3Odd.comp (ContinuousLinearMap.fst ℝ H3Odd ℝ)
  have hd_sp : _root_.deriv (spatialFDeriv (𝕜 := ℝ) F 0) α₀ =
      D1 + (3 * α₀ * (α₀ + 2)) • D3 := by
    rw [funext hF_sp]
    let C0 : (H3Odd × ℝ) →L[ℝ] L2Even := constL2Even.comp (ContinuousLinearMap.snd ℝ H3Odd ℝ)
    have heq : (fun α : ℝ ↦ flameLinearOp (α - 1) (α ^ 2 * (α + 3))) =
        fun α : ℝ ↦ (α - 1) • D1 + (α ^ 2 * (α + 3)) • D3 - C0 := by
      ext1 α; apply ContinuousLinearMap.ext; rintro ⟨v, γ⟩; simp [flameLinearOp_apply, D1, D3, C0]
    rw [heq]
    have h1 : HasDerivAt (fun α : ℝ ↦ α - 1) 1 α₀ := by simpa using (hasDerivAt_id α₀).sub_const 1
    have h3 : HasDerivAt (fun α : ℝ ↦ α ^ 2 * (α + 3)) (3 * α₀ * (α₀ + 2)) α₀ :=
      ((hasDerivAt_pow 2 α₀).mul ((hasDerivAt_id α₀).add_const 3)).congr_deriv (by dsimp; ring)
    have hd : HasDerivAt (fun α : ℝ ↦ (α - 1) • D1 + (α ^ 2 * (α + 3)) • D3 - C0)
        (D1 + (3 * α₀ * (α₀ + 2)) • D3) α₀ := by
      simpa using ((h1.smul_const D1).add (h3.smul_const D3)).sub_const C0
    exact hd.deriv
  refine ⟨hc2, Filter.Eventually.of_forall hF_zero, hv0, by rw [hF_sp, hker],
    by rw [hF_sp]; exact hcl, by rw [hF_sp]; exact hrk, ?_⟩
  rw [hd_sp, hF_sp, range_flameLinearOp_eq_ker hk₀ hc₃ hroot]
  change cosCoeffEven k₀ (derivH3OddToL2 (sinMode k₀) +
    (3 * α₀ * (α₀ + 2)) • deriv3H3Odd (sinMode k₀)) ≠ 0
  rw [derivH3OddToL2_sinMode, deriv3H3Odd_sinMode, map_add, map_smul, map_smul, map_smul]
  simp only [cosCoeffEven_cosMode, ↓reduceIte, smul_eq_mul]
  have htr : (flameTransversalPoly k₀).eval α₀ ≠ 0 :=
    flameTransversalPoly_eval_flameAlpha0_ne_zero hk₀
  have htrans_eq : (k₀ : ℝ) * 1 + (3 * α₀ * (α₀ + 2)) * (-(k₀ : ℝ) ^ 3 * 1) =
      -(k₀ : ℝ) * (flameTransversalPoly k₀).eval α₀ := by rw [flameTransversalPoly_eval]; ring
  rw [htrans_eq]
  have hk0 : (k₀ : ℝ) ≠ 0 := by exact_mod_cast (by omega : k₀ ≠ 0)
  exact mul_ne_zero (neg_ne_zero.mpr hk0) htr

/-- The nonlinear flame-front operator `nonlinShiftedOp` satisfies `IsCrandallRabinowitzAt` at
`flameAlpha0 k₀` along `(sinMode k₀, 0)` for every `k₀ ≥ 1`. -/
theorem isCrandallRabinowitzAt_nonlinShiftedOp {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    IsCrandallRabinowitzAt nonlinShiftedOp (flameAlpha0 k₀) (sinMode k₀, 0) :=
  isCrandallRabinowitzAt_nonlin_aux hk₀ contDiffOn_nonlinShiftedOp nonlinShiftedOp_zero
    spatialFDeriv_nonlinShiftedOp

/-- The recast nonlinear operator `nonlinRecastShiftedOp` satisfies `IsCrandallRabinowitzAt` at
`flameAlpha0 k₀` along `(sinMode k₀, 0)` for every `k₀ ≥ 1`. -/
theorem isCrandallRabinowitzAt_nonlinRecastShiftedOp {k₀ : ℕ} (hk₀ : 1 ≤ k₀) :
    IsCrandallRabinowitzAt nonlinRecastShiftedOp (flameAlpha0 k₀) (sinMode k₀, 0) :=
  isCrandallRabinowitzAt_nonlin_aux hk₀ contDiffOn_nonlinRecastShiftedOp
    nonlinRecastShiftedOp_zero spatialFDeriv_nonlinRecastShiftedOp

end LinearizationAndCR

end Papers.arxiv_2507_20918
