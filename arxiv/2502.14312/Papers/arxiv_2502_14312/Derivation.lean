module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isidora Rapajić, Srboljub Simić, Endre
   Süli, "Modelling Capillary Rise with a Slip Boundary Condition: Well-posedness and Long-time
   Dynamics of Solutions to Washburn's Equation", arXiv:2502.14312,
   https://arxiv.org/abs/2502.14312, DOI: https://doi.org/10.1016/j.physd.2025. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.PipeFlow.Momentum
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2502_14312.CylindricalFlow

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Capillary Rise with Slip: Poiseuille Flow, Global Momentum Balance, and Washburn ODE

This module completes the continuum-mechanical derivation of the dimensional Washburn equation
with a Navier slip boundary condition in a circular cylindrical pipe of constant radius `R`,
building on `Papers.arxiv_2502_14312.CylindricalFlow` and following Rapajić, Simić, and Süli
(`arXiv:2502.14312`, Sections 2.3–2.4 and Appendices B.2–B.4).

1. **Poiseuille profile, slip parameter, and mean velocity**: `poiseuilleVelocity`, `slipParameter`,
   and `meanAxialVelocity` over `PipeFlow.crossSectionArea (2 * R)`, proving
   `meanAxialVelocity_poiseuille` and connecting to `PipeFlow.massFlowRate`.
2. **Global momentum balance and Acheson traction**: `achesonTraction`, local base/wall tractions,
   exact Bochner integrals for momentum rate of change, gravitational body force, bottom/top base
   tractions, lateral wall traction (`wall_pressure_integral_eq_zero`), and total contact force.
3. **Dimensional Washburn equation, Jurin equilibrium height, and physical witness**:
   `capillaryPressureDrop`, `jurinHeight`, `IsDimensionalWashburnSol`, the exact equivalence with
   global momentum balance (`globalMomentumBalance_iff_dimensionalWashburnODE`), uniqueness of
   the stationary equilibrium solution `jurinHeight` independent of `β`, and concrete witnesses.

## Main declarations

- `CapillaryRiseWithSlip.poiseuilleVelocity`, `CapillaryRiseWithSlip.slipParameter`,
  `CapillaryRiseWithSlip.meanAxialVelocity`, `CapillaryRiseWithSlip.meanAxialVelocity_poiseuille`,
  `CapillaryRiseWithSlip.massFlowRate_meanAxialVelocity`,
  `CapillaryRiseWithSlip.massFlowRate_poiseuille`.
- `CapillaryRiseWithSlip.achesonTraction`, `CapillaryRiseWithSlip.bottomTraction`,
  `CapillaryRiseWithSlip.wallTraction`, `CapillaryRiseWithSlip.topTraction`,
  `CapillaryRiseWithSlip.pipeMomentumIntegral`, `CapillaryRiseWithSlip.pipeBodyForceIntegral`,
  `CapillaryRiseWithSlip.bottomTractionIntegral_eq`,
  `CapillaryRiseWithSlip.topTractionIntegral_eq`,
  `CapillaryRiseWithSlip.appendixB_bottomTraction_ne_paper_formula`,
  `CapillaryRiseWithSlip.appendixB_topTraction_ne_paper_formula`,
  `CapillaryRiseWithSlip.wall_pressure_integral_eq_zero`,
  `CapillaryRiseWithSlip.wallTractionIntegral_poiseuille_eq`,
  `CapillaryRiseWithSlip.totalSurfaceTraction_poiseuille_eq`.
- `CapillaryRiseWithSlip.capillaryPressureDrop`, `CapillaryRiseWithSlip.jurinHeight`,
  `CapillaryRiseWithSlip.IsDimensionalWashburnSol`,
  `CapillaryRiseWithSlip.globalMomentumBalance_iff_dimensionalWashburnODE`,
  `CapillaryRiseWithSlip.stationary_isDimensionalWashburnSol_unique`,
  `CapillaryRiseWithSlip.isDimensionalWashburnSol_const_iff`,
  `CapillaryRiseWithSlip.isDimensionalWashburnSol_witness`,
  `CapillaryRiseWithSlip.not_isDimensionalWashburnSol_const_ne`.

## Source correspondence

- `CapillaryRiseWithSlip.tex` (`arXiv:2502.14312`):
  - Section 2:
    - `\label{eq::Poiseuille}`: `poiseuilleVelocity`.
    - `\label{eq::slipParameter}`, `\label{eq::MeanVelocity}`: `slipParameter`,
      `meanAxialVelocity`, `meanAxialVelocity_poiseuille`.
    - `\label{eq::v-hRelation}`, `\label{eq::WashburnPrep}`:
      `derivWithin_pipeMomentumIntegral_poiseuille`, `totalSurfaceTraction_poiseuille_eq`,
      `pipeBodyForceIntegral_eq`.
    - `\label{eq::dimensionalWashburn}`: `capillaryPressureDrop`, `IsDimensionalWashburnSol`,
      `globalMomentumBalance_iff_dimensionalWashburnODE`.
    - `\label{eq::Jurin_height}`: `jurinHeight`, `jurinHeight_pos`,
      `stationary_isDimensionalWashburnSol_unique`, `isDimensionalWashburnSol_const_iff`.
    - `\label{eq::InitCond_Dimensional}`: `IsDimensionalWashburnSol` (`h 0 = h₀`,
      `derivWithin h (Ici 0) 0 = 0`).
  - Appendix B.2: `meanAxialVelocity_poiseuille`.
  - Appendix B.3:
    `pipeMomentumIntegral_poiseuille`, `derivWithin_pipeMomentumIntegral_poiseuille`,
    `pipeBodyForceIntegral_eq`, `achesonTraction`, `bottomTraction`, `wallTraction`,
    `topTraction`, `bottomTractionIntegral_eq`, `topTractionIntegral_eq`,
    `wall_pressure_integral_eq_zero`, `wallTractionIntegral_poiseuille_eq`,
    `totalSurfaceTraction_poiseuille_eq`.
  - Appendix B.4:
    `globalMomentumBalance_iff_dimensionalWashburnODE`.

## Formalization Notes

- **Appendix B.3.2 (lines 1275–1276, statement discrepancy)**: When evaluating the base traction
  integrals $\int_{\partial \mathcal{P}_{t1}} \mathbf{t}_1(\mathbf{n}_1)\,\mathrm{d}S_1$ and
  $\int_{\partial \mathcal{P}_{t3}} \mathbf{t}_3(\mathbf{n}_3)\,\mathrm{d}S_3$, the printed
  equations replace the angular integral of the radial shear vector
  $\int_0^{2\pi} \mathbf{e}_r\,\mathrm{d}\varphi = \mathbf{0}$ by $2\pi \mathbf{e}_z$, producing
  spurious axial viscous terms $\mp 2\pi \mu (\int_0^R r\,\partial_r v_z\,\mathrm{d}r)\mathbf{e}_z$.
  The actual bottom and top base traction integrals equal $R^2 \pi p(0)\mathbf{e}_z$ and
  $-R^2 \pi p(h(t))\mathbf{e}_z$ (`bottomTractionIntegral_eq`, `topTractionIntegral_eq`), and
  differ from the printed expressions whenever $R > 0$, $\mu \neq 0$, and $v \neq 0$
  (`appendixB_bottomTraction_ne_paper_formula`, `appendixB_topTraction_ne_paper_formula`). The two
  spurious terms cancel when added in the combined base-force expression on line 1281
  (`bottom_add_top_tractionIntegral_eq`), leaving the downstream Washburn equation unaffected.
-/

@[expose] public section

namespace CapillaryRiseWithSlip

open MeasureTheory Set PaperLib

/-! ### 1. Poiseuille Velocity, Slip Parameter, and Mean Velocity (Sec 2.3, Appendix B.2) -/

section PoiseuilleFlow

/-- Poiseuille axial velocity profile with Navier slip length `L` and pipe radius `R`
(`eq::Poiseuille`): `v_z(r) = v * (1 - r^2 / R^2 + 2 * L / R)`. -/
noncomputable def poiseuilleVelocity (v R L r : ℝ) : ℝ :=
  v * (1 - r ^ 2 / R ^ 2 + 2 * L / R)

/-- Definitional expansion of `poiseuilleVelocity`. -/
theorem poiseuilleVelocity_def (v R L r : ℝ) :
    poiseuilleVelocity v R L r = v * (1 - r ^ 2 / R ^ 2 + 2 * L / R) := rfl

@[simp, grind =]
theorem poiseuilleVelocity_zero_vel (R L r : ℝ) : poiseuilleVelocity 0 R L r = 0 := by
  simp [poiseuilleVelocity_def]

@[simp, grind =]
theorem poiseuilleVelocity_at_zero (v R L : ℝ) :
    poiseuilleVelocity v R L 0 = v * (1 + 2 * L / R) := by
  simp [poiseuilleVelocity_def]

theorem poiseuilleVelocity_at_wall {R : ℝ} (hR : R ≠ 0) (v L : ℝ) :
    poiseuilleVelocity v R L R = v * (2 * L / R) := by
  rw [poiseuilleVelocity_def, div_self (pow_ne_zero 2 hR)]
  ring

theorem poiseuilleVelocity_at_wall_noSlip {R : ℝ} (hR : R ≠ 0) (v : ℝ) :
    poiseuilleVelocity v R 0 R = 0 := by
  rw [poiseuilleVelocity_at_wall hR]
  simp

/-- Radial derivative of the Poiseuille profile: `HasDerivAt`. -/
theorem hasDerivAt_poiseuilleVelocity (v R L r : ℝ) :
    HasDerivAt (poiseuilleVelocity v R L) (-2 * v * r / R ^ 2) r := by
  have hfn : poiseuilleVelocity v R L = fun s ↦ v * (1 + 2 * L / R) - (v / R ^ 2) * s ^ 2 := by
    ext s
    rw [poiseuilleVelocity_def]
    ring
  rw [hfn]
  have hpow : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hlin := (hasDerivAt_const r (v * (1 + 2 * L / R))).sub (hpow.const_mul (v / R ^ 2))
  convert hlin using 1
  ring

/-- Radial derivative `∂_r v_z = -2 v r / R^2` of the Poiseuille profile. -/
theorem deriv_poiseuilleVelocity (v R L r : ℝ) :
    deriv (poiseuilleVelocity v R L) r = -2 * v * r / R ^ 2 :=
  (hasDerivAt_poiseuilleVelocity v R L r).deriv

/-- Radial derivative of the Poiseuille profile evaluated at the pipe wall `r = R` (`R ≠ 0`). -/
theorem deriv_poiseuilleVelocity_at_wall {R : ℝ} (hR : R ≠ 0) (v L : ℝ) :
    deriv (poiseuilleVelocity v R L) R = -2 * v / R := by
  rw [deriv_poiseuilleVelocity]
  field_simp

/-- Nondimensional Navier slip parameter `β = (1 + 4 L / R)⁻¹` (`eq::slipParameter`). -/
noncomputable def slipParameter (L R : ℝ) : ℝ :=
  (1 + 4 * L / R)⁻¹

/-- Definitional expansion of `slipParameter`. -/
theorem slipParameter_def (L R : ℝ) :
    slipParameter L R = (1 + 4 * L / R)⁻¹ := rfl

@[simp, grind =]
theorem slipParameter_zero_left (R : ℝ) : slipParameter 0 R = 1 := by
  simp [slipParameter_def]

/-- Strict positivity of `slipParameter L R` for `0 ≤ L` and `0 < R`. -/
theorem slipParameter_pos {L R : ℝ} (hL : 0 ≤ L) (hR : 0 < R) : 0 < slipParameter L R := by
  rw [slipParameter_def]
  positivity

/-- Nonzero guard for `slipParameter L R` for `0 ≤ L` and `0 < R`. -/
theorem slipParameter_ne_zero {L R : ℝ} (hL : 0 ≤ L) (hR : 0 < R) : slipParameter L R ≠ 0 :=
  (slipParameter_pos hL hR).ne'

/-- Upper bound `β ≤ 1` for `0 ≤ L` and `0 < R`, with equality in the no-slip case `L = 0`. -/
theorem slipParameter_le_one {L R : ℝ} (hL : 0 ≤ L) (hR : 0 < R) : slipParameter L R ≤ 1 := by
  rw [slipParameter_def]
  have hden : 1 ≤ 1 + 4 * L / R := by
    have hnonneg : 0 ≤ 4 * L / R := by positivity
    linarith
  exact inv_le_one_of_one_le₀ hden

/-- Strict bound `β < 1` when slip length `L > 0` and radius `R > 0`. -/
theorem slipParameter_lt_one {L R : ℝ} (hL : 0 < L) (hR : 0 < R) : slipParameter L R < 1 := by
  rw [slipParameter_def]
  have hden : 1 < 1 + 4 * L / R := by
    have hpos : 0 < 4 * L / R := by positivity
    linarith
  exact inv_lt_one_of_one_lt₀ hden

/-- Circular cross-sectional area of a pipe of radius `R` expressed via
`PipeFlow.crossSectionArea (2 * R) = π R^2`. -/
theorem crossSectionArea_two_mul (R : ℝ) :
    PipeFlow.crossSectionArea (2 * R) = Real.pi * R ^ 2 := by
  rw [PipeFlow.crossSectionArea_def]
  ring

/-- Mean axial velocity `v̄` over the circular cross section of radius `R` (`eq::MeanVelocity`):
`v̄ = (PipeFlow.crossSectionArea (2 * R))⁻¹ * ∫ φ in 0..(2*π), ∫ r in 0..R, vz r φ * r`. -/
noncomputable def meanAxialVelocity (R : ℝ) (vz : ℝ → ℝ → ℝ) : ℝ :=
  (PipeFlow.crossSectionArea (2 * R))⁻¹ *
    ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..R, vz r φ * r

/-- Definitional expansion of `meanAxialVelocity`. -/
theorem meanAxialVelocity_def (R : ℝ) (vz : ℝ → ℝ → ℝ) :
    meanAxialVelocity R vz = (PipeFlow.crossSectionArea (2 * R))⁻¹ *
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..R, vz r φ * r := rfl

/-- Exact evaluation of the mean axial velocity for the Poiseuille profile (`eq::MeanVelocity`,
`MeanVelocity`): `v̄ = v / (2 * β)` for `0 < R`. -/
theorem meanAxialVelocity_poiseuille {R : ℝ} (hR : 0 < R) (v L : ℝ) :
    meanAxialVelocity R (fun r _ ↦ poiseuilleVelocity v R L r) =
      v / (2 * slipParameter L R) := by
  let F : ℝ → ℝ := fun r ↦ v * ((1 + 2 * L / R) * r ^ 2 / 2 - r ^ 4 / (4 * R ^ 2))
  have hF : ∀ r ∈ uIcc (0 : ℝ) R, HasDerivAt F (poiseuilleVelocity v R L r * r) r := by
    intro r _
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
      simpa using hasDerivAt_pow 2 r
    have h4 : HasDerivAt (fun s : ℝ ↦ s ^ 4) (4 * r ^ 3) r := by
      simpa using hasDerivAt_pow 4 r
    have hcomb : HasDerivAt F (v * ((1 + 2 * L / R) * (2 * r) / 2 - 4 * r ^ 3 / (4 * R ^ 2))) r :=
      (((h2.const_mul (1 + 2 * L / R)).div_const 2).sub
        (h4.div_const (4 * R ^ 2))).const_mul v
    convert hcomb using 1
    rw [poiseuilleVelocity_def]
    ring
  have hint_r : IntervalIntegrable (fun r ↦ poiseuilleVelocity v R L r * r) volume 0 R := by
    refine Continuous.intervalIntegrable ?_ 0 R
    simp only [poiseuilleVelocity_def]
    fun_prop
  have hr_val : ∫ r in (0 : ℝ)..R, poiseuilleVelocity v R L r * r =
      v * ((1 + 2 * L / R) * R ^ 2 / 2 - R ^ 4 / (4 * R ^ 2)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_r]
    simp [F]
  rw [meanAxialVelocity_def, crossSectionArea_two_mul,
    intervalIntegral.integral_congr (fun _ _ ↦ hr_val), intervalIntegral.integral_const,
    sub_zero, smul_eq_mul, slipParameter_def]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp [hR.ne', hpi]
  ring

/-- Solving for the centerline Poiseuille velocity parameter `v` in terms of `v̄` when
`0 ≤ L` and `0 < R`: `v = 2 * β * v̄`. -/
theorem poiseuille_vel_eq_two_mul_slip_mean {R L : ℝ} (hL : 0 ≤ L) (hR : 0 < R) (v : ℝ) :
    v = 2 * slipParameter L R *
      meanAxialVelocity R (fun r _ ↦ poiseuilleVelocity v R L r) := by
  rw [meanAxialVelocity_poiseuille hR v L]
  have hβ : slipParameter L R ≠ 0 := slipParameter_ne_zero hL hR
  field_simp

/-- Wall shear derivative expressed via the mean axial velocity:
`∂_r v_z(R) = -4 * β * v̄ / R` (`eq::surfaceForce` derivation). -/
theorem deriv_poiseuilleVelocity_at_wall_eq_mean {R L : ℝ} (hL : 0 ≤ L) (hR : 0 < R) (v : ℝ) :
    deriv (poiseuilleVelocity v R L) R =
      -4 * slipParameter L R *
        meanAxialVelocity R (fun r _ ↦ poiseuilleVelocity v R L r) / R := by
  rw [deriv_poiseuilleVelocity_at_wall hR.ne']
  conv_lhs => rw [poiseuille_vel_eq_two_mul_slip_mean hL hR v]
  ring

/-- Connection between `PipeFlow.massFlowRate` at diameter `2 * R` and the cross-sectional
integral in `meanAxialVelocity` for `0 < R`. -/
theorem massFlowRate_meanAxialVelocity {R : ℝ} (hR : 0 < R) (ρ : ℝ) (vz : ℝ → ℝ → ℝ) :
    PipeFlow.massFlowRate ρ (meanAxialVelocity R vz) (2 * R) =
      ρ * ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..R, vz r φ * r := by
  rw [PipeFlow.massFlowRate_def, meanAxialVelocity_def]
  have hA : PipeFlow.crossSectionArea (2 * R) ≠ 0 :=
    (PipeFlow.crossSectionArea_pos (by linarith)).ne'
  field_simp

/-- Mass flow rate of a Poiseuille pipe flow expressed via `slipParameter`. -/
theorem massFlowRate_poiseuille {R : ℝ} (hR : 0 < R) (ρ v L : ℝ) :
    PipeFlow.massFlowRate ρ (meanAxialVelocity R (fun r _ ↦ poiseuilleVelocity v R L r))
        (2 * R) =
      ρ * Real.pi * R ^ 2 * (v / (2 * slipParameter L R)) := by
  rw [PipeFlow.massFlowRate_def, crossSectionArea_two_mul, meanAxialVelocity_poiseuille hR v L]
  ring

end PoiseuilleFlow

/-! ### 4. Global Momentum Balance, Acheson Traction, and Appendix B.3 (Sec 2.4, Appendix B.3) -/

section GlobalMomentum

/-- Acheson boundary traction formula for an incompressible Newtonian fluid (`eq::StressAcheson`):
`t(n) = -p n + μ [2 (n · ∇) v + n × (∇ × v)]`. -/
def achesonTraction (p μ : ℝ) (n gradVn curlV : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  -p • n + μ • ((2 : ℝ) • gradVn + vecCross n curlV)

/-- Definitional expansion of `achesonTraction`. -/
theorem achesonTraction_def (p μ : ℝ) (n gradVn curlV : EuclideanSpace ℝ (Fin 3)) :
    achesonTraction p μ n gradVn curlV =
      -p • n + μ • ((2 : ℝ) • gradVn + vecCross n curlV) := rfl

/-- Local traction `t₁` on the bottom base `∂𝒫_{t1}` (`n₁ = -e_z`, `z = 0`). -/
noncomputable def bottomTraction (p0 μ dvzdr φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  achesonTraction p0 μ (-cylAxialVec) 0 ((-dvzdr) • cylAzimuthVec φ)

/-- Local traction `t₂` on the vertical wall `∂𝒫_{t2}` (`n₂ = e_r(φ)`, `r = R`). -/
noncomputable def wallTraction (pz μ dvzR φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  achesonTraction pz μ (cylRadialVec φ) (dvzR • cylAxialVec) ((-dvzR) • cylAzimuthVec φ)

/-- Local traction `t₃` on the top base `∂𝒫_{t3}` (`n₃ = e_z`, `z = h(t)`). -/
noncomputable def topTraction (ph μ dvzdr φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  achesonTraction ph μ cylAxialVec 0 ((-dvzdr) • cylAzimuthVec φ)

/-- Simplified formula `t₁(n₁) = p(0) e_z - μ (∂_r v_z) e_r(φ)`. -/
theorem bottomTraction_eq (p0 μ dvzdr φ : ℝ) :
    bottomTraction p0 μ dvzdr φ = p0 • cylAxialVec - (μ * dvzdr) • cylRadialVec φ := by
  rw [bottomTraction, achesonTraction_def, smul_zero, zero_add, vecCross_neg_left,
    vecCross_smul_right, vecCross_cylAxialVec_cylAzimuthVec]
  simp only [smul_neg, neg_smul, neg_neg, smul_smul, sub_eq_add_neg]

/-- Simplified formula `t₂(n₂) = -p(z) e_r(φ) + μ (∂_r v_z(R)) e_z`. -/
theorem wallTraction_eq (pz μ dvzR φ : ℝ) :
    wallTraction pz μ dvzR φ = -(pz • cylRadialVec φ) + (μ * dvzR) • cylAxialVec := by
  rw [wallTraction, achesonTraction_def, vecCross_smul_right,
    vecCross_cylRadialVec_cylAzimuthVec, smul_smul, neg_smul, smul_add, smul_smul, smul_smul,
    ← add_smul]
  congr 1
  ring_nf

/-- Simplified formula `t₃(n₃) = -p(h(t)) e_z + μ (∂_r v_z) e_r(φ)`. -/
theorem topTraction_eq (ph μ dvzdr φ : ℝ) :
    topTraction ph μ dvzdr φ = -(ph • cylAxialVec) + (μ * dvzdr) • cylRadialVec φ := by
  rw [topTraction, achesonTraction_def, smul_zero, zero_add, vecCross_smul_right,
    vecCross_cylAxialVec_cylAzimuthVec]
  simp only [smul_neg, neg_smul, neg_neg, smul_smul]

/-- Pointwise cancellation of viscous radial terms between bottom and top base tractions. -/
theorem bottomTraction_add_topTraction (p0 ph μ dvzdr φ : ℝ) :
    bottomTraction p0 μ dvzdr φ + topTraction ph μ dvzdr φ = (p0 - ph) • cylAxialVec := by
  rw [bottomTraction_eq, topTraction_eq, sub_smul]
  abel

/-- Angular average of the rotating radial unit vector vanishes:
`∫ φ in 0..(2π), e_r(φ) = 0`. -/
@[simp, grind =]
theorem integral_cylRadialVec_zero_two_pi :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), cylRadialVec φ = 0 := by
  have hfn : cylRadialVec = fun φ ↦ Real.cos φ • cartEx + Real.sin φ • cartEy :=
    funext cylRadialVec_eq
  rw [hfn, intervalIntegral.integral_add]
  · rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
      integral_cos, integral_sin]
    simp [Real.sin_two_pi, Real.cos_two_pi]
  · exact Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  · exact Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)

/-- Volume integral of the fluid linear momentum `∫_{𝒫_t} ρ v_z(r, φ) e_z dV`. -/
noncomputable def pipeMomentumIntegral (ρ R H : ℝ) (vz : ℝ → ℝ → ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  ∫ _ in (0 : ℝ)..H, ∫ r in (0 : ℝ)..R, ∫ φ in (0 : ℝ)..(2 * Real.pi),
    r • (ρ * vz r φ) • cylAxialVec

/-- Definitional expansion of `pipeMomentumIntegral`. -/
theorem pipeMomentumIntegral_def (ρ R H : ℝ) (vz : ℝ → ℝ → ℝ) :
    pipeMomentumIntegral ρ R H vz =
      ∫ _ in (0 : ℝ)..H, ∫ r in (0 : ℝ)..R, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        r • (ρ * vz r φ) • cylAxialVec := rfl

/-- Evaluation of the fluid momentum integral for any axisymmetric velocity profile `vz r`
(`MomentumGlobal`): `∫_{𝒫_t} K dV = (ρ R^2 π H v̄) e_z`. -/
theorem pipeMomentumIntegral_axisymmetric {R : ℝ} (hR : 0 < R) (ρ H : ℝ) (vz : ℝ → ℝ) :
    pipeMomentumIntegral ρ R H (fun r _ ↦ vz r) =
      (ρ * R ^ 2 * Real.pi * H * meanAxialVelocity R (fun r _ ↦ vz r)) • cylAxialVec := by
  rw [pipeMomentumIntegral_def]
  have hφ : ∀ r : ℝ,
      (∫ _ in (0 : ℝ)..(2 * Real.pi), r • (ρ * vz r) • cylAxialVec) =
        (2 * Real.pi * ρ * (vz r * r)) • cylAxialVec := fun r ↦ by
    rw [intervalIntegral.integral_const, sub_zero, smul_smul, smul_smul]
    congr 1
    ring
  simp_rw [hφ]
  rw [intervalIntegral.integral_smul_const]
  have hr_eq : (∫ r in (0 : ℝ)..R, 2 * Real.pi * ρ * (vz r * r)) =
      2 * Real.pi * ρ * ∫ r in (0 : ℝ)..R, vz r * r :=
    intervalIntegral.integral_const_mul _ _
  rw [hr_eq, intervalIntegral.integral_const, sub_zero, smul_smul]
  rw [meanAxialVelocity_def, crossSectionArea_two_mul]
  have hφ_mean : (∫ _ in (0 : ℝ)..(2 * Real.pi), ∫ r in (0 : ℝ)..R, vz r * r) =
      2 * Real.pi * ∫ r in (0 : ℝ)..R, vz r * r := by
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [hφ_mean]
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  congr 1
  field_simp [hR.ne', hpi]

/-- Evaluation of `pipeMomentumIntegral` for the Poiseuille velocity profile (`MomentumGlobal`). -/
theorem pipeMomentumIntegral_poiseuille {R : ℝ} (hR : 0 < R) (ρ H v L : ℝ) :
    pipeMomentumIntegral ρ R H (fun r _ ↦ poiseuilleVelocity v R L r) =
      (ρ * R ^ 2 * Real.pi * H * (v / (2 * slipParameter L R))) • cylAxialVec := by
  rw [pipeMomentumIntegral_axisymmetric hR, meanAxialVelocity_poiseuille hR v L]

/-- Rate of change of fluid momentum along `Ici 0` (`eq::WashburnPrep` LHS, `MomentumGlobal`):
`d/dt ∫_{𝒫_t} K dV = ρ R^2 π d/dt [h(t) v̄(t)] e_z`. -/
theorem derivWithin_pipeMomentumIntegral_poiseuille {R : ℝ} (hR : 0 < R)
    (ρ L : ℝ) {h v vBar : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ici 0)
    (hvBar : ∀ s ∈ Ici 0,
      meanAxialVelocity R (fun r _ ↦ poiseuilleVelocity (v s) R L r) = vBar s)
    (hdiff : DifferentiableWithinAt ℝ (fun s ↦ h s * vBar s) (Ici 0) t) :
    derivWithin (fun s ↦
        pipeMomentumIntegral ρ R (h s) (fun r _ ↦ poiseuilleVelocity (v s) R L r)) (Ici 0) t =
      (ρ * R ^ 2 * Real.pi * derivWithin (fun s ↦ h s * vBar s) (Ici 0) t) • cylAxialVec := by
  have hcongr : Set.EqOn
      (fun s ↦ pipeMomentumIntegral ρ R (h s) (fun r _ ↦ poiseuilleVelocity (v s) R L r))
      (fun s ↦ (ρ * R ^ 2 * Real.pi * (h s * vBar s)) • cylAxialVec) (Ici 0) := by
    intro s hs
    dsimp only
    rw [pipeMomentumIntegral_axisymmetric hR ρ (h s) (poiseuilleVelocity (v s) R L), hvBar s hs]
    congr 1
    ring
  rw [derivWithin_congr hcongr (hcongr ht)]
  have hsmul : DifferentiableWithinAt ℝ (fun s ↦ ρ * R ^ 2 * Real.pi * (h s * vBar s))
      (Ici 0) t := hdiff.const_mul (ρ * R ^ 2 * Real.pi)
  rw [derivWithin_smul_const hsmul cylAxialVec,
    derivWithin_const_mul (ρ * R ^ 2 * Real.pi) hdiff]

/-- Gravitational body force integral `∫_{𝒫_t} ρ (-g e_z) dV` over the fluid column. -/
noncomputable def pipeBodyForceIntegral (ρ g R H : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  ∫ _ in (0 : ℝ)..H, ∫ r in (0 : ℝ)..R, ∫ _ in (0 : ℝ)..(2 * Real.pi),
    r • (ρ • ((-g) • cylAxialVec))

/-- Definitional expansion of `pipeBodyForceIntegral`. -/
theorem pipeBodyForceIntegral_def (ρ g R H : ℝ) :
    pipeBodyForceIntegral ρ g R H =
      ∫ _ in (0 : ℝ)..H, ∫ r in (0 : ℝ)..R, ∫ _ in (0 : ℝ)..(2 * Real.pi),
        r • (ρ • ((-g) • cylAxialVec)) := rfl

/-- Exact evaluation of the gravitational body force integral (`eq::bodyForce`):
`∫_{𝒫_t} ρ b dV = (-ρ g R^2 π H) e_z`. -/
theorem pipeBodyForceIntegral_eq (ρ g R H : ℝ) :
    pipeBodyForceIntegral ρ g R H = (-ρ * g * R ^ 2 * Real.pi * H) • cylAxialVec := by
  rw [pipeBodyForceIntegral_def]
  have hφ : ∀ r : ℝ, (∫ _ in (0 : ℝ)..(2 * Real.pi), r • (ρ • ((-g) • cylAxialVec))) =
      (-2 * Real.pi * ρ * g * r) • cylAxialVec := fun r ↦ by
    rw [intervalIntegral.integral_const, sub_zero, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  simp_rw [hφ]
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul, integral_id]
  rw [intervalIntegral.integral_const, sub_zero, smul_smul]
  congr 1
  ring

/-- Exact bottom base traction integral over `∂𝒫_{t1}`:
`∫ r in 0..R, ∫ φ in 0..(2π), r • t₁(r, φ) = (R^2 π p(0)) e_z`. -/
theorem bottomTractionIntegral_eq (p0 μ R : ℝ) (dvzdr : ℝ → ℝ) :
    ∫ r in (0 : ℝ)..R, ∫ φ in (0 : ℝ)..(2 * Real.pi), r • bottomTraction p0 μ (dvzdr r) φ =
      (R ^ 2 * Real.pi * p0) • cylAxialVec := by
  have hinner : ∀ r : ℝ,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), r • bottomTraction p0 μ (dvzdr r) φ) =
        (2 * Real.pi * p0 * r) • cylAxialVec := by
    intro r
    have hfun : (fun φ ↦ r • bottomTraction p0 μ (dvzdr r) φ) =
        fun φ ↦ (r * p0) • cylAxialVec - (r * (μ * dvzdr r)) • cylRadialVec φ := by
      ext φ
      rw [bottomTraction_eq, smul_sub, smul_smul, smul_smul]
    rw [hfun, intervalIntegral.integral_sub]
    · rw [intervalIntegral.integral_const, sub_zero, smul_smul,
        intervalIntegral.integral_smul, integral_cylRadialVec_zero_two_pi, smul_zero, sub_zero]
      congr 1
      ring
    · exact intervalIntegrable_const
    · exact ((continuous_const : Continuous (fun _ : ℝ ↦ r * (μ * dvzdr r))).smul
        continuous_cylRadialVec).intervalIntegrable 0 (2 * Real.pi)
  simp_rw [hinner]
  rw [intervalIntegral.integral_smul_const, intervalIntegral.integral_const_mul, integral_id]
  congr 1
  ring

/-- Exact top base traction integral over `∂𝒫_{t3}`:
`∫ r in 0..R, ∫ φ in 0..(2π), r • t₃(r, φ) = -(R^2 π p(h(t))) e_z`. -/
theorem topTractionIntegral_eq (ph μ R : ℝ) (dvzdr : ℝ → ℝ) :
    ∫ r in (0 : ℝ)..R, ∫ φ in (0 : ℝ)..(2 * Real.pi), r • topTraction ph μ (dvzdr r) φ =
      -(R ^ 2 * Real.pi * ph) • cylAxialVec := by
  have hinner : ∀ r : ℝ,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), r • topTraction ph μ (dvzdr r) φ) =
        -(2 * Real.pi * ph * r) • cylAxialVec := by
    intro r
    have hfun : (fun φ ↦ r • topTraction ph μ (dvzdr r) φ) =
        fun φ ↦ -(r * ph) • cylAxialVec + (r * (μ * dvzdr r)) • cylRadialVec φ := by
      ext φ
      rw [topTraction_eq, smul_add, smul_neg, smul_smul, smul_smul, neg_smul]
    rw [hfun, intervalIntegral.integral_add]
    · rw [intervalIntegral.integral_const, sub_zero, smul_smul,
        intervalIntegral.integral_smul, integral_cylRadialVec_zero_two_pi, smul_zero, add_zero]
      congr 1
      ring
    · exact intervalIntegrable_const
    · exact ((continuous_const : Continuous (fun _ : ℝ ↦ r * (μ * dvzdr r))).smul
        continuous_cylRadialVec).intervalIntegrable 0 (2 * Real.pi)
  simp_rw [hinner]
  rw [intervalIntegral.integral_smul_const]
  have hfn : (fun r : ℝ ↦ -(2 * Real.pi * ph * r)) = fun r ↦ (-2 * Real.pi * ph) * r := by
    ext r; ring
  rw [hfn, intervalIntegral.integral_const_mul, integral_id]
  congr 1
  ring

/-- Combined bottom and top base traction force:
`∫ t₁ dS₁ + ∫ t₃ dS₃ = R^2 π [p(0) - p(h(t))] e_z`. -/
theorem bottom_add_top_tractionIntegral_eq (p0 ph μ R : ℝ) (dvzdr : ℝ → ℝ) :
    (∫ r in (0 : ℝ)..R, ∫ φ in (0 : ℝ)..(2 * Real.pi), r • bottomTraction p0 μ (dvzdr r) φ) +
        (∫ r in (0 : ℝ)..R, ∫ φ in (0 : ℝ)..(2 * Real.pi), r • topTraction ph μ (dvzdr r) φ) =
      (R ^ 2 * Real.pi * (p0 - ph)) • cylAxialVec := by
  rw [bottomTractionIntegral_eq, topTractionIntegral_eq, ← add_smul]
  congr 1
  ring

private lemma radial_shear_integral_poiseuille {R : ℝ} (hR : R ≠ 0) (v L : ℝ) :
    ∫ r in (0 : ℝ)..R, r * deriv (poiseuilleVelocity v R L) r = -2 * v * R / 3 := by
  have hfun : (fun r ↦ r * deriv (poiseuilleVelocity v R L) r) =
      fun r ↦ (-2 * v / R ^ 2) * r ^ 2 := by
    ext r
    rw [deriv_poiseuilleVelocity]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_pow]
  field_simp
  norm_num

/-- Base traction discrepancy check on the bottom base: `(R^2 π p(0)) e_z -
(2π μ ∫_0^R r ∂_r v_z dr) e_z` differs from the actual bottom base integral whenever `0 < R`,
`μ ≠ 0`, and `v ≠ 0`, because `r • (-(μ ∂_r v_z) e_r(φ))` integrates to `0` over `φ ∈ [0, 2π]`.
-/
theorem appendixB_bottomTraction_ne_paper_formula {R μ v : ℝ} (hR : 0 < R) (hμ : μ ≠ 0)
    (hv : v ≠ 0) (L : ℝ) (p : ℝ → ℝ) :
    (∫ r in (0 : ℝ)..R, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        r • bottomTraction (p 0) μ (deriv (poiseuilleVelocity v R L) r) φ) ≠
      (R ^ 2 * Real.pi * p 0) • cylAxialVec -
        (2 * Real.pi * μ * ∫ r in (0 : ℝ)..R, r * deriv (poiseuilleVelocity v R L) r) •
          cylAxialVec := by
  rw [bottomTractionIntegral_eq, radial_shear_integral_poiseuille hR.ne']
  intro heq
  have hzero : (2 * Real.pi * μ * (-2 * v * R / 3)) • cylAxialVec = (0 : ℝ) • cylAxialVec := by
    rw [zero_smul]
    calc (2 * Real.pi * μ * (-2 * v * R / 3)) • cylAxialVec
        = (R ^ 2 * Real.pi * p 0) • cylAxialVec -
            ((R ^ 2 * Real.pi * p 0) • cylAxialVec -
              (2 * Real.pi * μ * (-2 * v * R / 3)) • cylAxialVec) := by abel
      _ = (R ^ 2 * Real.pi * p 0) • cylAxialVec - (R ^ 2 * Real.pi * p 0) • cylAxialVec := by
          rw [← heq]
      _ = 0 := sub_self _
  have hsc := cylAxialVec_smul_inj hzero
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hprod : 2 * Real.pi * μ * (-2 * v * R / 3) ≠ 0 := by
    intro h0
    have hmul : Real.pi * μ * v * R = 0 := by linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hpi hμ) hv) hR.ne' hmul
  exact hprod hsc

/-- Base traction discrepancy check on the top base: `-(R^2 π p(H)) e_z +
(2π μ ∫_0^R r ∂_r v_z dr) e_z` differs from the actual top base integral whenever `0 < R`,
`μ ≠ 0`, and `v ≠ 0`. -/
theorem appendixB_topTraction_ne_paper_formula {R μ v : ℝ} (hR : 0 < R) (hμ : μ ≠ 0)
    (hv : v ≠ 0) (L H : ℝ) (p : ℝ → ℝ) :
    (∫ r in (0 : ℝ)..R, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        r • topTraction (p H) μ (deriv (poiseuilleVelocity v R L) r) φ) ≠
      -(R ^ 2 * Real.pi * p H) • cylAxialVec +
        (2 * Real.pi * μ * ∫ r in (0 : ℝ)..R, r * deriv (poiseuilleVelocity v R L) r) •
          cylAxialVec := by
  rw [topTractionIntegral_eq, radial_shear_integral_poiseuille hR.ne']
  intro heq
  have hzero : (2 * Real.pi * μ * (-2 * v * R / 3)) • cylAxialVec = (0 : ℝ) • cylAxialVec := by
    rw [zero_smul]
    calc (2 * Real.pi * μ * (-2 * v * R / 3)) • cylAxialVec
        = (-(R ^ 2 * Real.pi * p H) • cylAxialVec +
            (2 * Real.pi * μ * (-2 * v * R / 3)) • cylAxialVec) -
            (-(R ^ 2 * Real.pi * p H) • cylAxialVec) := by abel
      _ = (-(R ^ 2 * Real.pi * p H) • cylAxialVec) -
            (-(R ^ 2 * Real.pi * p H) • cylAxialVec) := by rw [← heq]
      _ = 0 := sub_self _
  have hsc := cylAxialVec_smul_inj hzero
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h2vR : 2 * Real.pi * μ * (-2 * v * R / 3) ≠ 0 := by
    intro h0
    have hmul : Real.pi * μ * v * R = 0 := by linarith
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hpi hμ) hv) hR.ne' hmul
  exact h2vR hsc

/-- Lateral wall pressure integral vanishes by axial symmetry (`z`-outer form):
`∫ z in 0..H, ∫ φ in 0..(2π), (R * p(z)) • e_r(φ) = 0`. -/
theorem wall_pressure_integral_eq_zero (R H : ℝ) (p : ℝ → ℝ) :
    ∫ z in (0 : ℝ)..H, ∫ φ in (0 : ℝ)..(2 * Real.pi), (R * p z) • cylRadialVec φ = 0 := by
  have hinner : ∀ z : ℝ,
      (∫ φ in (0 : ℝ)..(2 * Real.pi), (R * p z) • cylRadialVec φ) = 0 := fun z ↦ by
    rw [intervalIntegral.integral_smul, integral_cylRadialVec_zero_two_pi, smul_zero]
  simp [hinner]

/-- Lateral wall pressure integral vanishes by axial symmetry (`φ`-outer form):
`∫ φ in 0..(2π), ∫ z in 0..H, (R * p(z)) • e_r(φ) = 0`. -/
theorem wall_pressure_integral_swap_eq_zero (R H : ℝ) (p : ℝ → ℝ) :
    ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ z in (0 : ℝ)..H, (R * p z) • cylRadialVec φ = 0 := by
  have hinner : ∀ φ : ℝ,
      (∫ z in (0 : ℝ)..H, (R * p z) • cylRadialVec φ) =
        (∫ z in (0 : ℝ)..H, R * p z) • cylRadialVec φ := fun φ ↦
    intervalIntegral.integral_smul_const _ _
  simp_rw [hinner, intervalIntegral.integral_smul, integral_cylRadialVec_zero_two_pi, smul_zero]

/-- Lateral wall traction integral for Poiseuille flow over `∂𝒫_{t2}`:
`∫ z in 0..H, ∫ φ in 0..(2π), R • t₂(R, φ, z) = (-8 μ π β H v̄) e_z`. -/
theorem wallTractionIntegral_poiseuille_eq {R L : ℝ} (hL : 0 ≤ L) (hR : 0 < R)
    (μ H v : ℝ) (p : ℝ → ℝ) :
    ∫ z in (0 : ℝ)..H, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        R • wallTraction (p z) μ (deriv (poiseuilleVelocity v R L) R) φ =
      (-8 * μ * Real.pi * slipParameter L R * H *
        meanAxialVelocity R (fun r _ ↦ poiseuilleVelocity v R L r)) • cylAxialVec := by
  have hinner : ∀ z : ℝ,
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        R • wallTraction (p z) μ (deriv (poiseuilleVelocity v R L) R) φ) =
        (2 * Real.pi * R * μ * deriv (poiseuilleVelocity v R L) R) • cylAxialVec := by
    intro z
    have hfun : (fun φ ↦ R • wallTraction (p z) μ (deriv (poiseuilleVelocity v R L) R) φ) =
        fun φ ↦ -((R * p z) • cylRadialVec φ) +
          (R * (μ * deriv (poiseuilleVelocity v R L) R)) • cylAxialVec := by
      ext φ
      rw [wallTraction_eq, smul_add, smul_neg, smul_smul, smul_smul]
    rw [hfun, intervalIntegral.integral_add]
    · rw [intervalIntegral.integral_neg, intervalIntegral.integral_smul,
        integral_cylRadialVec_zero_two_pi, smul_zero, neg_zero, zero_add,
        intervalIntegral.integral_const, sub_zero, smul_smul]
      congr 1
      ring
    · exact (((continuous_const : Continuous (fun _ : ℝ ↦ R * p z)).smul
        continuous_cylRadialVec).neg).intervalIntegrable 0 (2 * Real.pi)
    · exact intervalIntegrable_const
  simp_rw [hinner]
  rw [intervalIntegral.integral_const, sub_zero, smul_smul,
    deriv_poiseuilleVelocity_at_wall_eq_mean hL hR v]
  congr 1
  field_simp [hR.ne']
  ring

/-- Total contact force integral `F_s` over `∂𝒫_t = ∂𝒫_{t1} ∪ ∂𝒫_{t2} ∪ ∂𝒫_{t3}`
(`eq::WashburnPrep`, `eq::surfaceForce`):
`∫_{∂𝒫_t} t(n) dS = -R^2 π [p(H) - p(0)] e_z - 8 μ π β H v̄ e_z`. -/
theorem totalSurfaceTraction_poiseuille_eq {R L : ℝ} (hL : 0 ≤ L) (hR : 0 < R)
    (μ H v : ℝ) (p : ℝ → ℝ) :
    (∫ r in (0 : ℝ)..R, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        r • bottomTraction (p 0) μ (deriv (poiseuilleVelocity v R L) r) φ) +
      (∫ z in (0 : ℝ)..H, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        R • wallTraction (p z) μ (deriv (poiseuilleVelocity v R L) R) φ) +
      (∫ r in (0 : ℝ)..R, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        r • topTraction (p H) μ (deriv (poiseuilleVelocity v R L) r) φ) =
      (-R ^ 2 * Real.pi * (p H - p 0) - 8 * μ * Real.pi * slipParameter L R * H *
        meanAxialVelocity R (fun r _ ↦ poiseuilleVelocity v R L r)) • cylAxialVec := by
  rw [add_right_comm, bottom_add_top_tractionIntegral_eq, wallTractionIntegral_poiseuille_eq hL hR,
    ← add_smul]
  congr 1
  ring

end GlobalMomentum

/-! ### 3. Dimensional Washburn Equation, Jurin Height, and Witnesses (Sec 2.4, Appendix B.4) -/

section DimensionalWashburn

/-- Capillary pressure drop `p(0) - p(h(t)) = 2 γ cos θ / R` balancing vertical surface tension
over the cross-sectional area `π R^2`. -/
noncomputable def capillaryPressureDrop (γ θ R : ℝ) : ℝ :=
  2 * γ * Real.cos θ / R

/-- Definitional expansion of `capillaryPressureDrop`. -/
theorem capillaryPressureDrop_def (γ θ R : ℝ) :
    capillaryPressureDrop γ θ R = 2 * γ * Real.cos θ / R := rfl

/-- Positivity of `capillaryPressureDrop` under positive surface tension, radius, and `cos θ > 0`.
-/
theorem capillaryPressureDrop_pos {γ θ R : ℝ} (hγ : 0 < γ) (hθ : 0 < Real.cos θ) (hR : 0 < R) :
    0 < capillaryPressureDrop γ θ R := by
  rw [capillaryPressureDrop_def]
  positivity

/-- Jurin equilibrium capillary height `h_e = 2 γ cos θ / (ρ g R)` (`eq::Jurin_height`). -/
noncomputable def jurinHeight (ρ g R γ θ : ℝ) : ℝ :=
  2 * γ * Real.cos θ / (ρ * g * R)

/-- Definitional expansion of `jurinHeight`. -/
theorem jurinHeight_def (ρ g R γ θ : ℝ) :
    jurinHeight ρ g R γ θ = 2 * γ * Real.cos θ / (ρ * g * R) := rfl

/-- Positivity of `jurinHeight` under positive physical parameters. -/
theorem jurinHeight_pos {ρ g R γ θ : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hR : 0 < R)
    (hγ : 0 < γ) (hθ : 0 < Real.cos θ) :
    0 < jurinHeight ρ g R γ θ := by
  rw [jurinHeight_def]
  positivity

/-- Solution predicate for the dimensional Washburn initial-value problem on `[0, ∞)`
(`eq::dimensionalWashburn`, `eq::InitCond_Dimensional`):
`d/dt [ρ h(t) h'(t)] + (8 μ β / R^2) h(t) h'(t) + ρ g h(t) = 2 γ cos θ / R`
with `h(0) = h₀ ≥ 0`, `h'(0) = 0`, `h ≥ 0`, `h ∈ C^2([0, ∞))`, and positive physical parameters. -/
def IsDimensionalWashburnSol (ρ μ β g R γ θ h₀ : ℝ) (h : ℝ → ℝ) : Prop :=
  0 < ρ ∧ 0 < μ ∧ 0 < β ∧ 0 < g ∧ 0 < R ∧ 0 < γ ∧ 0 < Real.cos θ ∧
  0 ≤ h₀ ∧ (∀ t ∈ Ici 0, 0 ≤ h t) ∧
  ContDiffOn ℝ 2 h (Ici 0) ∧
  h 0 = h₀ ∧ derivWithin h (Ici 0) 0 = 0 ∧
  ∀ t ∈ Ici 0,
    derivWithin (fun s ↦ ρ * h s * derivWithin h (Ici 0) s) (Ici 0) t +
      (8 * μ * β / R ^ 2) * h t * derivWithin h (Ici 0) t +
      ρ * g * h t = capillaryPressureDrop γ θ R

/-- Definitional expansion of `IsDimensionalWashburnSol`. -/
theorem isDimensionalWashburnSol_def (ρ μ β g R γ θ h₀ : ℝ) (h : ℝ → ℝ) :
    IsDimensionalWashburnSol ρ μ β g R γ θ h₀ h ↔
      0 < ρ ∧ 0 < μ ∧ 0 < β ∧ 0 < g ∧ 0 < R ∧ 0 < γ ∧ 0 < Real.cos θ ∧
      0 ≤ h₀ ∧ (∀ t ∈ Ici 0, 0 ≤ h t) ∧
      ContDiffOn ℝ 2 h (Ici 0) ∧
      h 0 = h₀ ∧ derivWithin h (Ici 0) 0 = 0 ∧
      ∀ t ∈ Ici 0,
        derivWithin (fun s ↦ ρ * h s * derivWithin h (Ici 0) s) (Ici 0) t +
          (8 * μ * β / R ^ 2) * h t * derivWithin h (Ici 0) t +
          ρ * g * h t = capillaryPressureDrop γ θ R := Iff.rfl

@[simp, grind =]
theorem isDimensionalWashburnSol_iff (ρ μ β g R γ θ h₀ : ℝ) (h : ℝ → ℝ) :
    IsDimensionalWashburnSol ρ μ β g R γ θ h₀ h ↔
      0 < ρ ∧ 0 < μ ∧ 0 < β ∧ 0 < g ∧ 0 < R ∧ 0 < γ ∧ 0 < Real.cos θ ∧
      0 ≤ h₀ ∧ (∀ t ∈ Ici 0, 0 ≤ h t) ∧
      ContDiffOn ℝ 2 h (Ici 0) ∧
      h 0 = h₀ ∧ derivWithin h (Ici 0) 0 = 0 ∧
      ∀ t ∈ Ici 0,
        derivWithin (fun s ↦ ρ * h s * derivWithin h (Ici 0) s) (Ici 0) t +
          (8 * μ * β / R ^ 2) * h t * derivWithin h (Ici 0) t +
          ρ * g * h t = capillaryPressureDrop γ θ R := Iff.rfl

/-- Product-rule expansion of the inertial term `d/dt [ρ h(t) h'(t)]` for `h ∈ C^2([0, ∞))`. -/
theorem washburn_ode_expanded {ρ : ℝ} {h : ℝ → ℝ} (hc2 : ContDiffOn ℝ 2 h (Ici 0))
    {t : ℝ} (ht : t ∈ Ici 0) :
    derivWithin (fun s ↦ ρ * h s * derivWithin h (Ici 0) s) (Ici 0) t =
      ρ * (derivWithin h (Ici 0) t ^ 2 +
        h t * derivWithin (derivWithin h (Ici 0)) (Ici 0) t) := by
  have hc1 : ContDiffOn ℝ 1 h (Ici 0) := hc2.of_le (by norm_num)
  have hd_h : DifferentiableWithinAt ℝ h (Ici 0) t :=
    hc1.differentiableOn one_ne_zero t ht
  have hc1_d : ContDiffOn ℝ 1 (derivWithin h (Ici 0)) (Ici 0) :=
    hc2.derivWithin (uniqueDiffOn_Ici 0) (by norm_num)
  have hd_dh : DifferentiableWithinAt ℝ (derivWithin h (Ici 0)) (Ici 0) t :=
    hc1_d.differentiableOn one_ne_zero t ht
  have hfn : (fun s ↦ ρ * h s * derivWithin h (Ici 0) s) =
      fun s ↦ ρ * (h s * derivWithin h (Ici 0) s) := by
    ext s
    ring
  have hd_prod : HasDerivWithinAt (fun s ↦ h s * derivWithin h (Ici 0) s)
      (derivWithin h (Ici 0) t * derivWithin h (Ici 0) t +
        h t * derivWithin (derivWithin h (Ici 0)) (Ici 0) t) (Ici 0) t :=
    hd_h.hasDerivWithinAt.mul hd_dh.hasDerivWithinAt
  rw [hfn, (hd_prod.const_mul ρ).derivWithin (uniqueDiffOn_Ici 0 t ht)]
  ring

/-- Equivalence between the 3D global momentum balance (`eq::MomentumBalanceGlobal`) for
Poiseuille flow with `v̄ = h'` and capillary pressure drop `p(0) - p(h(t)) = 2 γ cos θ / R`, and
the dimensional Washburn ODE (`eq::dimensionalWashburn`, `Washburn`). -/
theorem globalMomentumBalance_iff_dimensionalWashburnODE
    {R L : ℝ} (hL : 0 ≤ L) (hR : 0 < R)
    (ρ μ g γ θ : ℝ) {h v : ℝ → ℝ} {p : ℝ → ℝ}
    (hc2 : ContDiffOn ℝ 2 h (Ici 0))
    (hvBar : ∀ s ∈ Ici 0,
      meanAxialVelocity R (fun r _ ↦ poiseuilleVelocity (v s) R L r) = derivWithin h (Ici 0) s)
    {t : ℝ} (ht : t ∈ Ici 0)
    (hp : p 0 - p (h t) = capillaryPressureDrop γ θ R) :
    derivWithin (fun s ↦
        pipeMomentumIntegral ρ R (h s) (fun r _ ↦ poiseuilleVelocity (v s) R L r)) (Ici 0) t =
      ((∫ r in (0 : ℝ)..R, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          r • bottomTraction (p 0) μ (deriv (poiseuilleVelocity (v t) R L) r) φ) +
        (∫ z in (0 : ℝ)..(h t), ∫ φ in (0 : ℝ)..(2 * Real.pi),
          R • wallTraction (p z) μ (deriv (poiseuilleVelocity (v t) R L) R) φ) +
        (∫ r in (0 : ℝ)..R, ∫ φ in (0 : ℝ)..(2 * Real.pi),
          r • topTraction (p (h t)) μ (deriv (poiseuilleVelocity (v t) R L) r) φ)) +
        pipeBodyForceIntegral ρ g R (h t) ↔
    derivWithin (fun s ↦ ρ * h s * derivWithin h (Ici 0) s) (Ici 0) t +
      (8 * μ * slipParameter L R / R ^ 2) * h t * derivWithin h (Ici 0) t +
      ρ * g * h t = capillaryPressureDrop γ θ R := by
  have hc1 : ContDiffOn ℝ 1 h (Ici 0) := hc2.of_le (by norm_num)
  have hd_h : DifferentiableWithinAt ℝ h (Ici 0) t :=
    hc1.differentiableOn one_ne_zero t ht
  have hc1_d : ContDiffOn ℝ 1 (derivWithin h (Ici 0)) (Ici 0) :=
    hc2.derivWithin (uniqueDiffOn_Ici 0) (by norm_num)
  have hd_dh : DifferentiableWithinAt ℝ (derivWithin h (Ici 0)) (Ici 0) t :=
    hc1_d.differentiableOn one_ne_zero t ht
  have hprod_diff : DifferentiableWithinAt ℝ (fun s ↦ h s * derivWithin h (Ici 0) s) (Ici 0) t :=
    hd_h.mul hd_dh
  have hLhs := derivWithin_pipeMomentumIntegral_poiseuille hR ρ L ht hvBar hprod_diff
  have hSurf := totalSurfaceTraction_poiseuille_eq hL hR μ (h t) (v t) p
  have hBody := pipeBodyForceIntegral_eq ρ g R (h t)
  rw [hvBar t ht] at hSurf
  have hp_sub : p (h t) - p 0 = -capillaryPressureDrop γ θ R := by linarith
  have hInert :
      derivWithin (fun s ↦ ρ * h s * derivWithin h (Ici 0) s) (Ici 0) t =
        ρ * derivWithin (fun s ↦ h s * derivWithin h (Ici 0) s) (Ici 0) t := by
    have hfn : (fun s ↦ ρ * h s * derivWithin h (Ici 0) s) =
        fun s ↦ ρ * (h s * derivWithin h (Ici 0) s) := funext fun s ↦ by ring
    rw [hfn, (hprod_diff.hasDerivWithinAt.const_mul ρ).derivWithin (uniqueDiffOn_Ici 0 t ht)]
  rw [hLhs, hSurf, hBody, ← add_smul, hp_sub]
  constructor
  · intro heq
    have hsc := cylAxialVec_smul_inj heq
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    rw [hInert]
    have hcancel :
        R ^ 2 * Real.pi * (ρ * derivWithin (fun s ↦ h s * derivWithin h (Ici 0) s) (Ici 0) t +
          (8 * μ * slipParameter L R / R ^ 2) * h t * derivWithin h (Ici 0) t +
          ρ * g * h t) =
        R ^ 2 * Real.pi * capillaryPressureDrop γ θ R := by
      calc
        R ^ 2 * Real.pi * (ρ * derivWithin (fun s ↦ h s * derivWithin h (Ici 0) s) (Ici 0) t +
            (8 * μ * slipParameter L R / R ^ 2) * h t * derivWithin h (Ici 0) t +
            ρ * g * h t)
          = ρ * R ^ 2 * Real.pi * derivWithin (fun s ↦ h s * derivWithin h (Ici 0) s) (Ici 0) t +
              8 * μ * Real.pi * slipParameter L R * h t * derivWithin h (Ici 0) t +
              ρ * g * R ^ 2 * Real.pi * h t := by
            field_simp [hR.ne']
        _ = R ^ 2 * Real.pi * capillaryPressureDrop γ θ R := by linarith
    exact mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 hR.ne') hpi) hcancel
  · intro hode
    rw [hInert] at hode
    congr 1
    have hmul :
        R ^ 2 * Real.pi * (ρ * derivWithin (fun s ↦ h s * derivWithin h (Ici 0) s) (Ici 0) t +
          (8 * μ * slipParameter L R / R ^ 2) * h t * derivWithin h (Ici 0) t +
          ρ * g * h t) =
        R ^ 2 * Real.pi * capillaryPressureDrop γ θ R := by
      rw [hode]
    have hlin :
        ρ * R ^ 2 * Real.pi * derivWithin (fun s ↦ h s * derivWithin h (Ici 0) s) (Ici 0) t +
          8 * μ * Real.pi * slipParameter L R * h t * derivWithin h (Ici 0) t +
          ρ * g * R ^ 2 * Real.pi * h t =
        R ^ 2 * Real.pi * capillaryPressureDrop γ θ R := by
      calc
        ρ * R ^ 2 * Real.pi * derivWithin (fun s ↦ h s * derivWithin h (Ici 0) s) (Ici 0) t +
            8 * μ * Real.pi * slipParameter L R * h t * derivWithin h (Ici 0) t +
            ρ * g * R ^ 2 * Real.pi * h t
          = R ^ 2 * Real.pi *
              (ρ * derivWithin (fun s ↦ h s * derivWithin h (Ici 0) s) (Ici 0) t +
                (8 * μ * slipParameter L R / R ^ 2) * h t * derivWithin h (Ici 0) t +
                ρ * g * h t) := by
            field_simp [hR.ne']
        _ = R ^ 2 * Real.pi * capillaryPressureDrop γ θ R := hmul
    linarith

/-- Uniqueness of stationary solutions `h ≡ c` (`eq::Jurin_height`): any constant solution
satisfying `IsDimensionalWashburnSol` equals `jurinHeight ρ g R γ θ` (independent of `β`). -/
theorem stationary_isDimensionalWashburnSol_unique {ρ μ β g R γ θ h₀ c : ℝ}
    (hsol : IsDimensionalWashburnSol ρ μ β g R γ θ h₀ (fun _ ↦ c)) :
    c = jurinHeight ρ g R γ θ := by
  rcases hsol with ⟨hρ, _, _, hg, hR, _, _, _, _, _, _, _, hode⟩
  have h0 := hode 0 (mem_Ici.mpr le_rfl)
  have hd0 : derivWithin (fun _ : ℝ ↦ c) (Ici 0) = 0 := derivWithin_const (Ici 0) c
  have hd0_zero : derivWithin (fun s : ℝ ↦ ρ * c * derivWithin (fun _ : ℝ ↦ c) (Ici 0) s)
      (Ici 0) = 0 := by
    simp only [hd0, Pi.zero_apply, mul_zero]
    exact derivWithin_const (Ici 0) (0 : ℝ)
  rw [hd0_zero, hd0] at h0
  simp only [Pi.zero_apply, mul_zero, zero_add] at h0
  rw [jurinHeight_def]
  rw [capillaryPressureDrop_def] at h0
  have hc : c = (ρ * g * c) / (ρ * g) := by field_simp [hρ.ne', hg.ne']
  rw [hc, h0]
  field_simp [hρ.ne', hg.ne', hR.ne']

/-- Characterization of stationary solutions (`eq::Jurin_height`): a constant function `fun _ ↦ c`
satisfies `IsDimensionalWashburnSol ρ μ β g R γ θ h₀` iff `c = jurinHeight ρ g R γ θ` and
`h₀ = jurinHeight ρ g R γ θ` (with the standard parameter positivity guards). -/
theorem isDimensionalWashburnSol_const_iff {ρ μ β g R γ θ h₀ c : ℝ}
    (hρ : 0 < ρ) (hμ : 0 < μ) (hβ : 0 < β) (hg : 0 < g) (hR : 0 < R)
    (hγ : 0 < γ) (hθ : 0 < Real.cos θ) (hh₀ : 0 ≤ h₀) :
    IsDimensionalWashburnSol ρ μ β g R γ θ h₀ (fun _ ↦ c) ↔
      c = jurinHeight ρ g R γ θ ∧ h₀ = jurinHeight ρ g R γ θ := by
  constructor
  · intro hsol
    have heq : c = jurinHeight ρ g R γ θ := stationary_isDimensionalWashburnSol_unique hsol
    have hh : c = h₀ := hsol.2.2.2.2.2.2.2.2.2.2.1
    exact ⟨heq, hh.symm.trans heq⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨hρ, hμ, hβ, hg, hR, hγ, hθ, hh₀, ?_, contDiffOn_const, rfl, ?_, fun t _ ↦ ?_⟩
    · intro t _
      exact (jurinHeight_pos hρ hg hR hγ hθ).le
    · have hd0 : derivWithin (fun _ : ℝ ↦ jurinHeight ρ g R γ θ) (Ici 0) = 0 :=
        derivWithin_const (Ici 0) (jurinHeight ρ g R γ θ)
      rw [hd0]
      rfl
    · have hd0 : derivWithin (fun _ : ℝ ↦ jurinHeight ρ g R γ θ) (Ici 0) = 0 :=
        derivWithin_const (Ici 0) (jurinHeight ρ g R γ θ)
      have hd0_zero :
          derivWithin (fun s : ℝ ↦
            ρ * jurinHeight ρ g R γ θ * derivWithin (fun _ : ℝ ↦ jurinHeight ρ g R γ θ) (Ici 0) s)
            (Ici 0) = 0 := by
        simp only [hd0, Pi.zero_apply, mul_zero]
        exact derivWithin_const (Ici 0) (0 : ℝ)
      rw [hd0_zero, hd0]
      simp only [Pi.zero_apply, mul_zero, zero_add]
      rw [jurinHeight_def, capillaryPressureDrop_def]
      field_simp [hρ.ne', hg.ne']

/-- Positive non-vacuity witness on genuine physical parameters:
`ρ = 1, μ = 1, L = 1, R = 1, g = 1, γ = 1, θ = 0, β = 1/5, h ≡ 2` satisfies
`IsDimensionalWashburnSol`. -/
theorem isDimensionalWashburnSol_witness :
    slipParameter 1 1 = 1 / 5 ∧
      IsDimensionalWashburnSol 1 1 (slipParameter 1 1) 1 1 1 0 2 (fun _ ↦ 2) := by
  have hβ : slipParameter 1 1 = 1 / 5 := by
    rw [slipParameter_def]
    norm_num
  have hJ : jurinHeight 1 1 1 1 0 = 2 := by
    rw [jurinHeight_def, Real.cos_zero]
    norm_num
  refine ⟨hβ, ?_⟩
  rw [isDimensionalWashburnSol_const_iff (by norm_num) (by norm_num) (by rw [hβ]; norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by simp) (by norm_num)]
  exact ⟨hJ.symm, hJ.symm⟩

/-- Negative non-tautology witness: with the same physical parameters, `h ≡ 1` fails
`IsDimensionalWashburnSol`. -/
theorem not_isDimensionalWashburnSol_const_ne :
    ¬ IsDimensionalWashburnSol 1 1 (slipParameter 1 1) 1 1 1 0 1 (fun _ ↦ 1) := by
  intro hsol
  have heq := stationary_isDimensionalWashburnSol_unique hsol
  rw [jurinHeight_def, Real.cos_zero] at heq
  norm_num at heq

end DimensionalWashburn

end CapillaryRiseWithSlip
