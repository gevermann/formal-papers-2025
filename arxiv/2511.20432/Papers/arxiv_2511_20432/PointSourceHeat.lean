module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yang Yang, Ye Ji, Matthias Möller, Can
   Ayas, "Efficient thermal simulation in metal additive manufacturing via semi-analytical
   isogeometric analysis", arXiv:2511.20432, https://arxiv.org/abs/2511.20432. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Biharmonic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Analytical Point-Source Temperature Field for Semi-Analytical IGA Thermal Modeling

This module formalizes the thermophysical medium model, transient heat-conduction equivalence,
analytical point-source temperature field, and superposed discrete laser-scan field on
`EuclideanSpace ℝ (Fin 3)` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2511_20432.ThermalMedium`, `ThermalMedium.thermalDiffusivity`,
  `ThermalMedium.thermalDiffusivity_pos`,
  `ThermalMedium.density_mul_specificHeat_mul_diffusivity`, and `ti6Al4VMedium`: homogeneous
  isotropic medium parameters (`ρ`, `c_p`, `k`), thermal diffusivity `α = k / (ρ c_p)`, and the
  Ti–6Al–4V benchmark instantiation.
- `Papers.arxiv_2511_20432.PointHeatSource`, `PointHeatSource.depositedEnergy`,
  `PointHeatSource.modifiedTime`, `PointHeatSource.modifiedTime_lt_activationTime`, and
  `singleLaserPulse`: point heat source parameters, deposited energy `E = A P Δt`, shifted
  activation time `τ = t_act - r² / (8α)`, and the single-pulse benchmark instantiation.
- `Papers.arxiv_2511_20432.heaviside`, `pointSourceTemp`, `superposedSourceTemp`,
  `pointSourceTemp_eq_of_gt`, `pointSourceTemp_eq_zero_of_le`,
  `pointSourceTemp_congr_heaviside_nonneg`, and `superposedSourceTemp_eq_sum_all`: the
  closed-form three-dimensional point-source temperature field, its bridge to
  `TauCeti.heatKernel`, and causal truncation of superposed sources.
- `Papers.arxiv_2511_20432.heat_conduction_iff_linear_heat`: equivalence between the
  conservative Fourier heat-conduction form and the constant-coefficient linear heat equation.
- `Papers.arxiv_2511_20432.contDiff_pointSourceTemp_space`,
  `hasDerivAt_pointSourceTemp_time`, `heat_eq_pointSourceTemp`, and
  `heat_eq_superposedSourceTemp`: spatial smoothness and exact satisfaction of the homogeneous
  3D heat equation by single and superposed analytical point sources.
- `Papers.arxiv_2511_20432.gradient_pointSourceTemp`, `pointSourceTemp_nonneg`,
  `pointSourceTemp_pos_of_pos`, `pointSourceTemp_le_peak`, `integral_pointSourceTemp`,
  `integral_superposedSourceTemp`, `normalDeriv_pointSourceTemp_eq_zero_of_plane`,
  `normalDeriv_superposedSourceTemp_eq_zero_of_plane`,
  `superposedSourceTemp_zero_of_modifiedTime_nonneg`, and
  `pointSourceTemp_pos_at_zero_of_activation_zero`: spatial gradient, positivity and peak bounds,
  conserved total thermal energy over `ℝ³`, intrinsic top-surface adiabatic normal-derivative
  vanishing on `x 2 = s.position 2`, and initial-time behavior at `t = 0`.

## Source correspondence

From `elsarticle-template-num.tex`:
- Section 2:
  - `\label{eq:heat-conduction}` and `\label{eq:linear-heat}`: `ThermalMedium`,
    `ThermalMedium.thermalDiffusivity`, `heat_conduction_iff_linear_heat`.
- Section 2.1 (Temperature Decomposition):
  - `\label{eq:sum-of-point-temp}`: `superposedSourceTemp`, `superposedSourceTemp_eq_sum_all`,
    `heat_eq_superposedSourceTemp`.
  - `\label{eq:semi-temperature}`: `PointHeatSource`, `PointHeatSource.depositedEnergy`,
    `PointHeatSource.modifiedTime`, `heaviside`, `pointSourceTemp`, `pointSourceTemp_eq_of_gt`,
    `pointSourceTemp_eq_zero_of_le`, `heat_eq_pointSourceTemp`,
    `normalDeriv_pointSourceTemp_eq_zero_of_plane`,
    `normalDeriv_superposedSourceTemp_eq_zero_of_plane`.
  - Initial condition remark `T̃(x, 0) = 0`: holds when `0 ≤ modifiedTime`
    (`superposedSourceTemp_zero_of_modifiedTime_nonneg`), whereas activation right at
    `activationTime = 0` yields `modifiedTime < 0` and strictly positive `T̃(x, 0)`
    (`pointSourceTemp_pos_at_zero_of_activation_zero`).
- Section 3.1 (Single heat source comparison):
  - `\label{tb:ti6al4v-thermal-properties}`: `ti6Al4VMedium`.
  - Single-pulse laser parameters: `singleLaserPulse`, `singleLaserPulse_depositedEnergy`,
    `singleLaserPulse_modifiedTime_lt_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE
export PaperLib.Analysis.PDE (spatialDiv spatialGrad)
end TauCeti.PDE

namespace Papers.arxiv_2511_20432

open Filter InnerProductSpace Laplacian MeasureTheory PaperLib.Analysis.PDE Real
open scoped Gradient Topology

/-! ### Thermophysical Medium and Point Heat Source Parameters -/

/-- Thermophysical parameters `(ρ, c_p, k)` of a homogeneous isotropic solid medium, with strict
positivity of density, specific heat capacity, and thermal conductivity. -/
@[ext]
structure ThermalMedium where
  /-- Mass density `ρ > 0`. -/
  density : ℝ
  /-- Specific heat capacity `c_p > 0`. -/
  specificHeat : ℝ
  /-- Thermal conductivity `k > 0`. -/
  conductivity : ℝ
  /-- Strict positivity of mass density. -/
  density_pos : 0 < density
  /-- Strict positivity of specific heat capacity. -/
  specificHeat_pos : 0 < specificHeat
  /-- Strict positivity of thermal conductivity. -/
  conductivity_pos : 0 < conductivity

namespace ThermalMedium

/-- Thermal diffusivity `α = k / (ρ c_p)` of the medium. -/
def thermalDiffusivity (m : ThermalMedium) : ℝ :=
  m.conductivity / (m.density * m.specificHeat)

/-- Definitional unfolding of `thermalDiffusivity`. -/
theorem thermalDiffusivity_def (m : ThermalMedium) :
    m.thermalDiffusivity = m.conductivity / (m.density * m.specificHeat) := rfl

/-- The volumetric heat capacity `ρ c_p` of a medium is strictly positive. -/
theorem density_mul_specificHeat_pos (m : ThermalMedium) :
    0 < m.density * m.specificHeat :=
  mul_pos m.density_pos m.specificHeat_pos

/-- The thermal diffusivity `α = k / (ρ c_p)` is strictly positive. -/
theorem thermalDiffusivity_pos (m : ThermalMedium) : 0 < m.thermalDiffusivity :=
  div_pos m.conductivity_pos m.density_mul_specificHeat_pos

/-- Fundamental constitutive relation `ρ c_p α = k`. -/
theorem density_mul_specificHeat_mul_diffusivity (m : ThermalMedium) :
    m.density * m.specificHeat * m.thermalDiffusivity = m.conductivity := by
  rw [thermalDiffusivity, mul_div_cancel₀ _ m.density_mul_specificHeat_pos.ne']

end ThermalMedium

/-- Ti–6Al–4V material properties (`k = 42 W/(m·K)`, `c_p = 990 J/(kg·K)`,
`ρ = 4420 kg/m³`). -/
def ti6Al4VMedium : ThermalMedium where
  density := 4420
  specificHeat := 990
  conductivity := 42
  density_pos := by norm_num
  specificHeat_pos := by norm_num
  conductivity_pos := by norm_num

/-- Discrete point heat source representing a short laser pulse in three-dimensional space. -/
@[ext]
structure PointHeatSource where
  /-- Spatial position `x^(I) ∈ ℝ³` of the point heat source. -/
  position : EuclideanSpace ℝ (Fin 3)
  /-- Activation time `t^(I)` of the pulse. -/
  activationTime : ℝ
  /-- Laser power `P ≥ 0`. -/
  power : ℝ
  /-- Temporal pulse duration `Δt > 0`. -/
  pulseDuration : ℝ
  /-- Powder-bed absorptivity `A ≥ 0`. -/
  absorptivity : ℝ
  /-- Laser spot radius `r > 0`. -/
  spotRadius : ℝ
  /-- Nonnegativity of laser power. -/
  power_nonneg : 0 ≤ power
  /-- Strict positivity of pulse duration. -/
  pulseDuration_pos : 0 < pulseDuration
  /-- Nonnegativity of absorptivity. -/
  absorptivity_nonneg : 0 ≤ absorptivity
  /-- Strict positivity of laser spot radius. -/
  spotRadius_pos : 0 < spotRadius

namespace PointHeatSource

/-- Thermal energy `E = A P Δt` deposited by a discrete point source. -/
def depositedEnergy (s : PointHeatSource) : ℝ :=
  s.absorptivity * s.power * s.pulseDuration

/-- Definitional unfolding of `depositedEnergy`. -/
theorem depositedEnergy_def (s : PointHeatSource) :
    s.depositedEnergy = s.absorptivity * s.power * s.pulseDuration := rfl

/-- The deposited energy of a point source is nonnegative. -/
theorem depositedEnergy_nonneg (s : PointHeatSource) : 0 ≤ s.depositedEnergy :=
  mul_nonneg (mul_nonneg s.absorptivity_nonneg s.power_nonneg) s.pulseDuration_pos.le

/-- The deposited energy is strictly positive when both absorptivity and power are positive. -/
theorem depositedEnergy_pos (s : PointHeatSource) (hA : 0 < s.absorptivity)
    (hP : 0 < s.power) : 0 < s.depositedEnergy :=
  mul_pos (mul_pos hA hP) s.pulseDuration_pos

/-- Regularized modified activation time `τ = t_act - r² / (8α)`, accounting for the finite
laser spot radius `r`. -/
def modifiedTime (m : ThermalMedium) (s : PointHeatSource) : ℝ :=
  s.activationTime - s.spotRadius ^ 2 / (8 * m.thermalDiffusivity)

/-- Definitional unfolding of `modifiedTime`. -/
theorem modifiedTime_def (m : ThermalMedium) (s : PointHeatSource) :
    s.modifiedTime m = s.activationTime - s.spotRadius ^ 2 / (8 * m.thermalDiffusivity) := rfl

/-- Because `r > 0` and `α > 0`, the modified time precedes the activation time strictly. -/
theorem modifiedTime_lt_activationTime (m : ThermalMedium) (s : PointHeatSource) :
    s.modifiedTime m < s.activationTime := by
  have hshift : 0 < s.spotRadius ^ 2 / (8 * m.thermalDiffusivity) :=
    div_pos (sq_pos_of_pos s.spotRadius_pos) (mul_pos (by norm_num) m.thermalDiffusivity_pos)
  rw [modifiedTime]
  linarith

end PointHeatSource

/-- Single-pulse laser heat source benchmark parameters (`P = 82.5 W`, `Δt = 1e-5 s`, `A = 0.77`,
`r = 2e-5 m`, `t_act = 0`), placed at the origin of the top-surface reference frame. -/
def singleLaserPulse : PointHeatSource where
  position := 0
  activationTime := 0
  power := 82.5
  pulseDuration := 1e-5
  absorptivity := 0.77
  spotRadius := 2e-5
  power_nonneg := by norm_num
  pulseDuration_pos := by norm_num
  absorptivity_nonneg := by norm_num
  spotRadius_pos := by norm_num

/-- Exact deposited energy `0.77 * 82.5 * 1e-5 = 6.3525e-4` of the single-pulse benchmark. -/
theorem singleLaserPulse_depositedEnergy :
    singleLaserPulse.depositedEnergy = 6.3525e-4 := by
  rw [PointHeatSource.depositedEnergy]
  dsimp [singleLaserPulse]
  norm_num

/-- For the single-pulse benchmark on Ti–6Al–4V, `activationTime = 0` yields `modifiedTime < 0`. -/
theorem singleLaserPulse_modifiedTime_lt_zero :
    singleLaserPulse.modifiedTime ti6Al4VMedium < 0 := by
  have h := singleLaserPulse.modifiedTime_lt_activationTime ti6Al4VMedium
  simpa [singleLaserPulse] using h

/-! ### Point-Source and Superposed Analytical Temperature Fields -/

/-- Causal Heaviside step function `H(s) = 1` for `s > 0` and `0` for `s ≤ 0`. -/
def heaviside (s : ℝ) : ℝ :=
  if 0 < s then 1 else 0

/-- Definitional unfolding of `heaviside`. -/
theorem heaviside_def (s : ℝ) : heaviside s = if 0 < s then 1 else 0 := rfl

/-- `heaviside s = 1` when `0 < s`. -/
@[simp]
theorem heaviside_of_pos {s : ℝ} (hs : 0 < s) : heaviside s = 1 :=
  ite_eq_left_iff.mpr fun h ↦ absurd hs h

/-- `heaviside s = 0` when `s ≤ 0`. -/
@[simp]
theorem heaviside_of_nonpos {s : ℝ} (hs : s ≤ 0) : heaviside s = 0 :=
  ite_eq_right_iff.mpr fun h ↦ absurd h (not_lt.mpr hs)

/-- `heaviside` takes values in `[0, 1]`. -/
theorem heaviside_nonneg (s : ℝ) : 0 ≤ heaviside s := by
  unfold heaviside
  split_ifs <;> norm_num

/-- Closed-form analytical temperature contribution `T̃^(I)(x, t)` of a point heat source `s` in
a medium `m`. -/
def pointSourceTemp (m : ThermalMedium) (s : PointHeatSource) (x : EuclideanSpace ℝ (Fin 3))
    (t : ℝ) : ℝ :=
  (s.depositedEnergy /
    (m.density * m.specificHeat *
      (4 * Real.pi * m.thermalDiffusivity * (t - s.modifiedTime m)) ^ ((3 : ℝ) / 2))) *
    Real.exp (-‖x - s.position‖ ^ 2 / (4 * m.thermalDiffusivity * (t - s.modifiedTime m))) *
    heaviside (t - s.modifiedTime m)

/-- Definitional unfolding of `pointSourceTemp`. -/
theorem pointSourceTemp_def (m : ThermalMedium) (s : PointHeatSource)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    pointSourceTemp m s x t =
      (s.depositedEnergy /
        (m.density * m.specificHeat *
          (4 * Real.pi * m.thermalDiffusivity * (t - s.modifiedTime m)) ^ ((3 : ℝ) / 2))) *
        Real.exp (-‖x - s.position‖ ^ 2 / (4 * m.thermalDiffusivity * (t - s.modifiedTime m))) *
        heaviside (t - s.modifiedTime m) := rfl

/-- Superposition `T̃(x, t)` of the first `K ≤ N` point heat sources from an `N`-source array. -/
def superposedSourceTemp (m : ThermalMedium) {N : ℕ} (sources : Fin N → PointHeatSource)
    (K : ℕ) (hK : K ≤ N) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) : ℝ :=
  ∑ i : Fin K, pointSourceTemp m (sources ⟨i.1, Nat.lt_of_lt_of_le i.2 hK⟩) x t

/-- Definitional unfolding of `superposedSourceTemp`. -/
theorem superposedSourceTemp_def (m : ThermalMedium) {N : ℕ}
    (sources : Fin N → PointHeatSource) (K : ℕ) (hK : K ≤ N)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    superposedSourceTemp m sources K hK x t =
      ∑ i : Fin K, pointSourceTemp m (sources ⟨i.1, Nat.lt_of_lt_of_le i.2 hK⟩) x t := rfl

/-- For `t > s.modifiedTime m`, the analytical point-source temperature equals
`(E / (ρ c_p)) * K_{α (t - τ)}(x - x^(I))`, where `K` is `TauCeti.heatKernel` on `ℝ³`. -/
theorem pointSourceTemp_eq_of_gt {m : ThermalMedium} {s : PointHeatSource}
    {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ht : s.modifiedTime m < t) :
    pointSourceTemp m s x t =
      (s.depositedEnergy / (m.density * m.specificHeat)) *
        TauCeti.heatKernel (m.thermalDiffusivity * (t - s.modifiedTime m)) (x - s.position) := by
  have hdt : 0 < t - s.modifiedTime m := sub_pos.mpr ht
  have hτ : 0 < m.thermalDiffusivity * (t - s.modifiedTime m) :=
    mul_pos m.thermalDiffusivity_pos hdt
  have h4πτ : 0 < 4 * Real.pi * (m.thermalDiffusivity * (t - s.modifiedTime m)) := by positivity
  rw [pointSourceTemp_def, heaviside_of_pos hdt, mul_one, TauCeti.heatKernel_apply,
    finrank_euclideanSpace_fin]
  simp only [Nat.cast_ofNat]
  have hrpow :
      (4 * Real.pi * (m.thermalDiffusivity * (t - s.modifiedTime m))) ^ (-(3 : ℝ) / 2) =
        ((4 * Real.pi * m.thermalDiffusivity * (t - s.modifiedTime m)) ^ ((3 : ℝ) / 2))⁻¹ := by
    rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg h4πτ.le,
      show 4 * Real.pi * (m.thermalDiffusivity * (t - s.modifiedTime m)) =
        4 * Real.pi * m.thermalDiffusivity * (t - s.modifiedTime m) by ring]
  rw [hrpow]
  have hexp :
      -‖x - s.position‖ ^ 2 / (4 * m.thermalDiffusivity * (t - s.modifiedTime m)) =
        -‖x - s.position‖ ^ 2 / (4 * (m.thermalDiffusivity * (t - s.modifiedTime m))) := by
    ring
  rw [hexp]
  ring

/-- For `t ≤ s.modifiedTime m`, the causal step function vanishes so `pointSourceTemp m s x t = 0`.
-/
theorem pointSourceTemp_eq_zero_of_le {m : ThermalMedium} {s : PointHeatSource}
    {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ht : t ≤ s.modifiedTime m) :
    pointSourceTemp m s x t = 0 := by
  rw [pointSourceTemp_def, heaviside_of_nonpos (sub_nonpos.mpr ht), mul_zero]

/-- Replacing the strict Heaviside `0 < s` by the weak step `0 ≤ s` produces the exact same
function everywhere in `t : ℝ`, because at `t = s.modifiedTime m` the prefactor vanishes under
division by zero. -/
theorem pointSourceTemp_congr_heaviside_nonneg (m : ThermalMedium) (s : PointHeatSource)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    pointSourceTemp m s x t =
      (s.depositedEnergy /
        (m.density * m.specificHeat *
          (4 * Real.pi * m.thermalDiffusivity * (t - s.modifiedTime m)) ^ ((3 : ℝ) / 2))) *
        Real.exp (-‖x - s.position‖ ^ 2 / (4 * m.thermalDiffusivity * (t - s.modifiedTime m))) *
        (if 0 ≤ t - s.modifiedTime m then (1 : ℝ) else 0) := by
  rcases lt_trichotomy t (s.modifiedTime m) with hlt | rfl | hgt
  · rw [pointSourceTemp_eq_zero_of_le hlt.le]
    split_ifs with h
    · linarith
    · ring
  · simp only [pointSourceTemp_def, sub_self, mul_zero, le_refl, ↓reduceIte, mul_one]
    rw [Real.zero_rpow (by norm_num), mul_zero, div_zero, zero_mul, heaviside_of_nonpos le_rfl,
      mul_zero]
  · have hpos : 0 < t - s.modifiedTime m := sub_pos.mpr hgt
    rw [pointSourceTemp_def, heaviside_of_pos hpos]
    split_ifs with h
    · rfl
    · exact absurd hpos.le h

/-- Causal truncation: when all sources with index `i ≥ K` have `t ≤ (sources i).modifiedTime m`,
the `K`-term superposition agrees with the full `N`-term sum. -/
theorem superposedSourceTemp_eq_sum_all (m : ThermalMedium) {N : ℕ}
    (sources : Fin N → PointHeatSource) (K : ℕ) (hK : K ≤ N)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hcausal : ∀ i : Fin N, K ≤ i.1 → t ≤ (sources i).modifiedTime m) :
    superposedSourceTemp m sources K hK x t =
      ∑ i : Fin N, pointSourceTemp m (sources i) x t := by
  rw [superposedSourceTemp_def]
  have hmap :
      (∑ i : Fin K, pointSourceTemp m (sources ⟨i.1, Nat.lt_of_lt_of_le i.2 hK⟩) x t) =
        ∑ j ∈ Finset.univ.map (Fin.castLEEmb hK), pointSourceTemp m (sources j) x t := by
    rw [Finset.sum_map]
    rfl
  rw [hmap]
  refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
  have hge : K ≤ j.1 := by
    by_contra hlt
    have hjK : j.1 < K := not_le.mp hlt
    exact hj (Finset.mem_map.mpr ⟨⟨j.1, hjK⟩, Finset.mem_univ _, rfl⟩)
  exact pointSourceTemp_eq_zero_of_le (hcausal j hge)

/-! ### Equivalence Between Conservative and Linear Heat Conduction Equations -/

/-- Equivalence between the conservative heat-conduction form
`ρ c_p ∂_t T = ∇ · (k ∇ T) + Q` and the constant-coefficient linear heat equation
`∂_t T = α Δ T + Q / (ρ c_p)` for a spatially `C²` temperature field `u` at `x`. -/
theorem heat_conduction_iff_linear_heat (m : ThermalMedium)
    {u : EuclideanSpace ℝ (Fin 3) → ℝ} {x : EuclideanSpace ℝ (Fin 3)}
    (hu : ContDiffAt ℝ 2 u x) (dtT Q : ℝ) :
    m.density * m.specificHeat * dtT =
        TauCeti.PDE.spatialDiv (fun y ↦ m.conductivity • TauCeti.PDE.spatialGrad u y) x + Q ↔
      dtT = m.thermalDiffusivity * Laplacian.laplacian u x + Q / (m.density * m.specificHeat) := by
  have hgrad_eq : spatialGrad u = ∇ u :=
    funext fun y ↦ spatialGrad_eq_gradient u y
  have hgrad_diff : DifferentiableAt ℝ (spatialGrad u) x := by
    rw [hgrad_eq]
    exact (hu.gradient_right (by norm_num)).differentiableAt one_ne_zero
  have hconst_grad : spatialGrad (fun _ ↦ m.conductivity) x = 0 := by
    ext i
    rw [spatialGrad_apply, partialDeriv_const]
    rfl
  have hdiv :
      spatialDiv (fun y ↦ m.conductivity • spatialGrad u y) x =
        m.conductivity * Laplacian.laplacian u x := by
    rw [spatialDiv_smul (differentiableAt_const m.conductivity) hgrad_diff,
      hconst_grad, inner_zero_left, zero_add, spatialDiv_spatialGrad hu]
  have hcap : m.density * m.specificHeat ≠ 0 := m.density_mul_specificHeat_pos.ne'
  rw [hdiv]
  constructor
  · intro h
    calc dtT = (m.density * m.specificHeat * dtT) / (m.density * m.specificHeat) := by
          rw [mul_div_cancel_left₀ _ hcap]
      _ = (m.conductivity * Laplacian.laplacian u x + Q) / (m.density * m.specificHeat) := by
          rw [h]
      _ = m.thermalDiffusivity * Laplacian.laplacian u x + Q / (m.density * m.specificHeat) := by
          rw [ThermalMedium.thermalDiffusivity_def]
          ring
  · intro h
    calc m.density * m.specificHeat * dtT
        = m.density * m.specificHeat *
            (m.thermalDiffusivity * Laplacian.laplacian u x +
              Q / (m.density * m.specificHeat)) := by
          rw [h]
      _ = m.conductivity * Laplacian.laplacian u x + Q := by
          rw [mul_add, ← mul_assoc, m.density_mul_specificHeat_mul_diffusivity,
            mul_div_cancel₀ _ hcap]

/-! ### Smoothness and Exact Homogeneous Heat Equation -/

/-- For every time `t : ℝ`, `x ↦ pointSourceTemp m s x t` is `C^∞` on `ℝ³`. -/
theorem contDiff_pointSourceTemp_space (m : ThermalMedium) (s : PointHeatSource) (t : ℝ) :
    ContDiff ℝ ⊤ (fun x ↦ pointSourceTemp m s x t) := by
  rcases le_or_gt t (s.modifiedTime m) with hle | hgt
  · have hzero : (fun x ↦ pointSourceTemp m s x t) = fun _ ↦ (0 : ℝ) :=
      funext fun x ↦ pointSourceTemp_eq_zero_of_le hle
    rw [hzero]
    exact contDiff_const
  · have hfun :
        (fun x ↦ pointSourceTemp m s x t) =
          fun x ↦ (s.depositedEnergy / (m.density * m.specificHeat)) *
            TauCeti.heatKernel (m.thermalDiffusivity * (t - s.modifiedTime m)) (x - s.position) :=
      funext fun x ↦ pointSourceTemp_eq_of_gt hgt
    rw [hfun]
    refine contDiff_const.mul ?_
    exact (TauCeti.contDiff_heatKernel _).comp (contDiff_id.sub contDiff_const)

/-- For every time `t : ℝ`, `x ↦ superposedSourceTemp m sources K hK x t` is `C^∞` on `ℝ³`. -/
theorem contDiff_superposedSourceTemp_space (m : ThermalMedium) {N : ℕ}
    (sources : Fin N → PointHeatSource) (K : ℕ) (hK : K ≤ N) (t : ℝ) :
    ContDiff ℝ ⊤ (fun x ↦ superposedSourceTemp m sources K hK x t) :=
  ContDiff.sum fun i _ ↦
    contDiff_pointSourceTemp_space m (sources ⟨i.1, Nat.lt_of_lt_of_le i.2 hK⟩) t

private lemma laplacian_pointSourceTemp_eq {m : ThermalMedium} {s : PointHeatSource}
    {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ht : s.modifiedTime m < t) :
    Δ (fun y ↦ pointSourceTemp m s y t) x =
      (s.depositedEnergy / (m.density * m.specificHeat)) *
        Δ (TauCeti.heatKernel (m.thermalDiffusivity * (t - s.modifiedTime m)) :
          EuclideanSpace ℝ (Fin 3) → ℝ) (x - s.position) := by
  set c : ℝ := s.depositedEnergy / (m.density * m.specificHeat)
  set τ : ℝ := m.thermalDiffusivity * (t - s.modifiedTime m)
  have hfun :
      (fun y ↦ pointSourceTemp m s y t) = c • fun y ↦ TauCeti.heatKernel τ (y + -s.position) := by
    funext y
    rw [Pi.smul_apply, smul_eq_mul, ← sub_eq_add_neg]
    exact pointSourceTemp_eq_of_gt ht
  have hcd : ContDiffAt ℝ 2 (fun y ↦ TauCeti.heatKernel τ (y + -s.position)) x :=
    ((TauCeti.contDiff_heatKernel (k := 2) τ).comp (contDiff_id.add contDiff_const)).contDiffAt
  rw [hfun, laplacian_smul c hcd, smul_eq_mul,
    TauCeti.laplacian_comp_add_right (TauCeti.heatKernel τ : EuclideanSpace ℝ (Fin 3) → ℝ),
    sub_eq_add_neg]

/-- For `t > s.modifiedTime m`, `pointSourceTemp` satisfies the exact time-derivative heat
equation `∂_t T̃ = α Δ T̃`. -/
theorem hasDerivAt_pointSourceTemp_time {m : ThermalMedium} {s : PointHeatSource}
    {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ht : s.modifiedTime m < t) :
    HasDerivAt (fun τ ↦ pointSourceTemp m s x τ)
      (m.thermalDiffusivity * Laplacian.laplacian (fun y ↦ pointSourceTemp m s y t) x) t := by
  set c : ℝ := s.depositedEnergy / (m.density * m.specificHeat)
  set τ₀ : ℝ := s.modifiedTime m
  have hτ : 0 < m.thermalDiffusivity * (t - τ₀) :=
    mul_pos m.thermalDiffusivity_pos (sub_pos.mpr ht)
  have hev :
      (fun τ ↦ pointSourceTemp m s x τ) =ᶠ[𝓝 t]
        fun τ ↦ c * TauCeti.heatKernel (m.thermalDiffusivity * (τ - τ₀)) (x - s.position) := by
    filter_upwards [Ioi_mem_nhds ht] with τ hτ_gt
    exact pointSourceTemp_eq_of_gt hτ_gt
  have hker := TauCeti.hasDerivAt_heatKernel hτ (x - s.position)
  have harg :
      HasDerivAt (fun τ ↦ m.thermalDiffusivity * (τ - τ₀)) m.thermalDiffusivity t := by
    simpa using ((hasDerivAt_id t).sub_const τ₀).const_mul m.thermalDiffusivity
  have hcomp := (hker.comp t harg).const_mul c
  refine (hcomp.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [laplacian_pointSourceTemp_eq ht]
  ring

/-- For `t > s.modifiedTime m`, `pointSourceTemp` satisfies the homogeneous 3D heat equation
`ρ c_p ∂_t T̃ = k Δ T̃`. -/
theorem heat_eq_pointSourceTemp {m : ThermalMedium} {s : PointHeatSource}
    {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ht : s.modifiedTime m < t) :
    m.density * m.specificHeat * deriv (fun τ ↦ pointSourceTemp m s x τ) t =
      m.conductivity * Laplacian.laplacian (fun y ↦ pointSourceTemp m s y t) x := by
  rw [(hasDerivAt_pointSourceTemp_time ht).deriv, ← mul_assoc,
    m.density_mul_specificHeat_mul_diffusivity]

private lemma laplacian_sum_of_contDiff {ι : Type*} (S : Finset ι)
    (f : ι → EuclideanSpace ℝ (Fin 3) → ℝ)
    (hf : ∀ i ∈ S, ContDiff ℝ ⊤ (f i)) (x : EuclideanSpace ℝ (Fin 3)) :
    Δ (fun y ↦ ∑ i ∈ S, f i y) x = ∑ i ∈ S, Δ (f i) x := by
  have hsum_cd : ContDiffAt ℝ 2 (fun y ↦ ∑ i ∈ S, f i y) x :=
    ((ContDiff.sum fun i hi ↦ hf i hi).of_le (by simp)).contDiffAt
  have hi_cd : ∀ i ∈ S, ContDiffAt ℝ 2 (f i) x := fun i hi ↦
    ((hf i hi).of_le (by simp)).contDiffAt
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hsum_cd]
  have hpd_sum :
      ∀ j : Fin 3,
        partialDeriv j (partialDeriv j (fun y ↦ ∑ i ∈ S, f i y)) x =
          ∑ i ∈ S, partialDeriv j (partialDeriv j (f i)) x := by
    intro j
    have hinner :
        partialDeriv j (fun y ↦ ∑ i ∈ S, f i y) =
          fun y ↦ ∑ i ∈ S, partialDeriv j (f i) y := by
      funext y
      exact partialDeriv_sum S j fun i hi ↦
        (hf i hi).differentiable (by simp) y
    rw [hinner]
    exact partialDeriv_sum S j fun i hi ↦
      ((hi_cd i hi).partialDeriv (m := 1) (by norm_num) j).differentiableAt (by simp)
  simp_rw [hpd_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt (hi_cd i hi)]

/-- When all `K` summed sources satisfy `(sources i).modifiedTime m < t`, the superposed
temperature field satisfies `ρ c_p ∂_t T̃ = k Δ T̃` on `ℝ³`. -/
theorem heat_eq_superposedSourceTemp (m : ThermalMedium) {N : ℕ}
    (sources : Fin N → PointHeatSource) (K : ℕ) (hK : K ≤ N)
    {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hact : ∀ i : Fin K, (sources ⟨i.1, Nat.lt_of_lt_of_le i.2 hK⟩).modifiedTime m < t) :
    m.density * m.specificHeat *
        deriv (fun τ ↦ superposedSourceTemp m sources K hK x τ) t =
      m.conductivity *
        Laplacian.laplacian (fun y ↦ superposedSourceTemp m sources K hK y t) x := by
  let f : Fin K → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ :=
    fun i y τ ↦ pointSourceTemp m (sources ⟨i.1, Nat.lt_of_lt_of_le i.2 hK⟩) y τ
  have hfun_t :
      (fun τ ↦ superposedSourceTemp m sources K hK x τ) = fun τ ↦ ∑ i : Fin K, f i x τ := rfl
  have hfun_x :
      (fun y ↦ superposedSourceTemp m sources K hK y t) = fun y ↦ ∑ i : Fin K, f i y t := rfl
  have hderiv :
      HasDerivAt (fun τ ↦ ∑ i : Fin K, f i x τ)
        (∑ i : Fin K, m.thermalDiffusivity * Δ (fun y ↦ f i y t) x) t :=
    HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_pointSourceTemp_time (hact i)
  have hΔ :
      Δ (fun y ↦ ∑ i : Fin K, f i y t) x = ∑ i : Fin K, Δ (fun y ↦ f i y t) x :=
    laplacian_sum_of_contDiff Finset.univ (fun i y ↦ f i y t)
      (fun i _ ↦ contDiff_pointSourceTemp_space m _ t) x
  rw [hfun_t, hfun_x, hderiv.deriv, hΔ, ← Finset.mul_sum, ← mul_assoc,
    m.density_mul_specificHeat_mul_diffusivity]

/-! ### Spatial Gradient, Positivity, Energy Conservation, and Boundary Properties -/

/-- Exact spatial gradient of a single point-source temperature field for `t > s.modifiedTime m`. -/
theorem gradient_pointSourceTemp {m : ThermalMedium} {s : PointHeatSource}
    {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (ht : s.modifiedTime m < t) :
    ∇ (fun y ↦ pointSourceTemp m s y t) x =
      (-(pointSourceTemp m s x t) /
        (2 * m.thermalDiffusivity * (t - s.modifiedTime m))) • (x - s.position) := by
  set τ : ℝ := m.thermalDiffusivity * (t - s.modifiedTime m)
  set c : ℝ :=
    (s.depositedEnergy / (m.density * m.specificHeat)) *
      (4 * Real.pi * τ) ^ (-(3 : ℝ) / 2)
  have hτ : 0 < τ := mul_pos m.thermalDiffusivity_pos (sub_pos.mpr ht)
  have hfun :
      (fun y ↦ pointSourceTemp m s y t) =
        (fun r ↦ c * Real.exp (-r / (4 * τ))) ∘ (fun y ↦ ‖y - s.position‖ ^ 2) := by
    funext y
    rw [Function.comp_apply, pointSourceTemp_eq_of_gt ht, TauCeti.heatKernel_apply,
      finrank_euclideanSpace_fin]
    simp only [Nat.cast_ofNat]
    dsimp only [c, τ]
    ring
  have houter :
      HasDerivAt (fun r ↦ c * Real.exp (-r / (4 * τ)))
        (-(4 * τ)⁻¹ * (c * Real.exp (-‖x - s.position‖ ^ 2 / (4 * τ))))
        (‖x - s.position‖ ^ 2) := by
    have hexp :
        HasDerivAt (fun r ↦ Real.exp (-r / (4 * τ)))
          (Real.exp (-‖x - s.position‖ ^ 2 / (4 * τ)) * (-(4 * τ)⁻¹))
          (‖x - s.position‖ ^ 2) := by
      have hlin : HasDerivAt (fun r ↦ -r / (4 * τ)) (-(4 * τ)⁻¹) (‖x - s.position‖ ^ 2) := by
        simpa [neg_div, div_eq_mul_inv] using
          ((hasDerivAt_id (‖x - s.position‖ ^ 2)).neg.div_const (4 * τ))
      exact hlin.exp
    refine (hexp.const_mul c).congr_deriv ?_
    ring
  have hgrad :=
    HasDerivAt.comp_hasGradientAt (g := fun y ↦ ‖y - s.position‖ ^ 2) houter
      (TauCeti.hasGradientAt_norm_sq_sub s.position x)
  rw [hfun, hgrad.gradient, smul_smul]
  have hval :
      c * Real.exp (-‖x - s.position‖ ^ 2 / (4 * τ)) = pointSourceTemp m s x t := by
    rw [pointSourceTemp_eq_of_gt ht, TauCeti.heatKernel_apply, finrank_euclideanSpace_fin]
    simp only [Nat.cast_ofNat]
    dsimp only [c, τ]
    ring
  rw [hval]
  congr 1
  have hτne : τ ≠ 0 := hτ.ne'
  dsimp only [τ]
  field_simp
  ring

/-- The analytical point-source temperature is everywhere nonnegative. -/
theorem pointSourceTemp_nonneg (m : ThermalMedium) (s : PointHeatSource)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    0 ≤ pointSourceTemp m s x t := by
  rcases le_or_gt t (s.modifiedTime m) with hle | hgt
  · rw [pointSourceTemp_eq_zero_of_le hle]
  · rw [pointSourceTemp_eq_of_gt hgt]
    have hE : 0 ≤ s.depositedEnergy := s.depositedEnergy_nonneg
    have hcap : 0 < m.density * m.specificHeat := m.density_mul_specificHeat_pos
    have hker := (TauCeti.heatKernel_pos (mul_pos m.thermalDiffusivity_pos (sub_pos.mpr hgt))
      (x - s.position)).le
    exact mul_nonneg (div_nonneg hE hcap.le) hker

/-- When `0 < s.depositedEnergy` and `t > s.modifiedTime m`, the point-source temperature is
strictly positive everywhere on `ℝ³`. -/
theorem pointSourceTemp_pos_of_pos {m : ThermalMedium} {s : PointHeatSource}
    (hE : 0 < s.depositedEnergy) {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (ht : s.modifiedTime m < t) :
    0 < pointSourceTemp m s x t := by
  rw [pointSourceTemp_eq_of_gt ht]
  exact mul_pos (div_pos hE m.density_mul_specificHeat_pos)
    (TauCeti.heatKernel_pos (mul_pos m.thermalDiffusivity_pos (sub_pos.mpr ht)) _)

/-- At any time `t : ℝ`, the point-source temperature is maximized at the source location
`s.position`. -/
theorem pointSourceTemp_le_peak (m : ThermalMedium) (s : PointHeatSource)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    pointSourceTemp m s x t ≤ pointSourceTemp m s s.position t := by
  rcases le_or_gt t (s.modifiedTime m) with hle | hgt
  · rw [pointSourceTemp_eq_zero_of_le hle, pointSourceTemp_eq_zero_of_le hle]
  · rw [pointSourceTemp_eq_of_gt hgt, pointSourceTemp_eq_of_gt hgt, sub_self]
    have hτ : 0 < m.thermalDiffusivity * (t - s.modifiedTime m) :=
      mul_pos m.thermalDiffusivity_pos (sub_pos.mpr hgt)
    have hpre : 0 ≤ s.depositedEnergy / (m.density * m.specificHeat) :=
      div_nonneg s.depositedEnergy_nonneg m.density_mul_specificHeat_pos.le
    refine mul_le_mul_of_nonneg_left ?_ hpre
    simpa [TauCeti.heatKernel_apply] using TauCeti.heatKernel_le hτ (x - s.position)

/-- Integrability of `x ↦ pointSourceTemp m s x t` on `ℝ³` for all `t : ℝ`. -/
theorem integrable_pointSourceTemp (m : ThermalMedium) (s : PointHeatSource) (t : ℝ) :
    Integrable (fun x ↦ pointSourceTemp m s x t) := by
  rcases le_or_gt t (s.modifiedTime m) with hle | hgt
  · have hzero : (fun x ↦ pointSourceTemp m s x t) = 0 :=
      funext fun x ↦ pointSourceTemp_eq_zero_of_le hle
    rw [hzero]
    exact integrable_zero _ _ _
  · have hfun :
        (fun x ↦ pointSourceTemp m s x t) =
          fun x ↦ (s.depositedEnergy / (m.density * m.specificHeat)) *
            TauCeti.heatKernel (m.thermalDiffusivity * (t - s.modifiedTime m)) (x - s.position) :=
      funext fun x ↦ pointSourceTemp_eq_of_gt hgt
    rw [hfun]
    have hτ : 0 < m.thermalDiffusivity * (t - s.modifiedTime m) :=
      mul_pos m.thermalDiffusivity_pos (sub_pos.mpr hgt)
    exact ((TauCeti.integrable_heatKernel hτ).comp_sub_right s.position).const_mul _

/-- Conservation of total thermal energy for a single point heat source: for `t > s.modifiedTime m`,
`∫ x, pointSourceTemp m s x t = s.depositedEnergy / (m.density * m.specificHeat)`. -/
theorem integral_pointSourceTemp {m : ThermalMedium} {s : PointHeatSource} {t : ℝ}
    (ht : s.modifiedTime m < t) :
    ∫ x : EuclideanSpace ℝ (Fin 3), pointSourceTemp m s x t =
      s.depositedEnergy / (m.density * m.specificHeat) := by
  have hfun :
      (fun x ↦ pointSourceTemp m s x t) =
        fun x ↦ (s.depositedEnergy / (m.density * m.specificHeat)) *
          TauCeti.heatKernel (m.thermalDiffusivity * (t - s.modifiedTime m)) (x - s.position) :=
    funext fun x ↦ pointSourceTemp_eq_of_gt ht
  have hτ : 0 < m.thermalDiffusivity * (t - s.modifiedTime m) :=
    mul_pos m.thermalDiffusivity_pos (sub_pos.mpr ht)
  rw [hfun, integral_const_mul,
    integral_sub_right_eq_self (TauCeti.heatKernel (m.thermalDiffusivity * (t - s.modifiedTime m)))
      s.position,
    TauCeti.integral_heatKernel hτ, mul_one]

/-- Conservation of total thermal energy for a superposed field of `K` active point sources. -/
theorem integral_superposedSourceTemp (m : ThermalMedium) {N : ℕ}
    (sources : Fin N → PointHeatSource) (K : ℕ) (hK : K ≤ N) {t : ℝ}
    (hact : ∀ i : Fin K, (sources ⟨i.1, Nat.lt_of_lt_of_le i.2 hK⟩).modifiedTime m < t) :
    ∫ x : EuclideanSpace ℝ (Fin 3), superposedSourceTemp m sources K hK x t =
      (∑ i : Fin K, (sources ⟨i.1, Nat.lt_of_lt_of_le i.2 hK⟩).depositedEnergy) /
        (m.density * m.specificHeat) := by
  simp_rw [superposedSourceTemp_def]
  rw [integral_finsetSum _ fun i _ ↦ integrable_pointSourceTemp m _ t, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ integral_pointSourceTemp (hact i)

/-- Intrinsic adiabatic top-surface property for a single point source: when `x 2 = s.position 2`,
the normal derivative along the vertical unit vector `e₂` vanishes identically for all `t`. -/
theorem normalDeriv_pointSourceTemp_eq_zero_of_plane (m : ThermalMedium) (s : PointHeatSource)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) (hx : x 2 = s.position 2) :
    ⟪∇ (fun y ↦ pointSourceTemp m s y t) x, EuclideanSpace.single (2 : Fin 3) 1⟫_ℝ = 0 := by
  rcases le_or_gt t (s.modifiedTime m) with hle | hgt
  · have hzero : (fun y ↦ pointSourceTemp m s y t) = fun _ ↦ (0 : ℝ) :=
      funext fun y ↦ pointSourceTemp_eq_zero_of_le hle
    rw [hzero, gradient_fun_const, inner_zero_left]
  · rw [gradient_pointSourceTemp hgt, inner_smul_left, real_inner_comm,
      EuclideanSpace.inner_single_left, PiLp.sub_apply, hx, sub_self]
    simp

/-- Intrinsic adiabatic top-surface property for a superposed field: whenever `x 2` equals the
build-direction coordinate of every active point source, the normal derivative along `e₂` vanishes
for all `t`. -/
theorem normalDeriv_superposedSourceTemp_eq_zero_of_plane (m : ThermalMedium) {N : ℕ}
    (sources : Fin N → PointHeatSource) (K : ℕ) (hK : K ≤ N)
    (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ)
    (hx : ∀ i : Fin K, x 2 = (sources ⟨i.1, Nat.lt_of_lt_of_le i.2 hK⟩).position 2) :
    ⟪∇ (fun y ↦ superposedSourceTemp m sources K hK y t) x,
      EuclideanSpace.single (2 : Fin 3) 1⟫_ℝ = 0 := by
  have hdiff :
      ∀ i ∈ (Finset.univ : Finset (Fin K)),
        DifferentiableAt ℝ
          (fun y ↦ pointSourceTemp m (sources ⟨i.1, Nat.lt_of_lt_of_le i.2 hK⟩) y t) x :=
    fun i _ ↦ (contDiff_pointSourceTemp_space m _ t).differentiable (by simp) x
  have hgrad_sum :
      ∇ (fun y ↦ superposedSourceTemp m sources K hK y t) x =
        ∑ i : Fin K,
          ∇ (fun y ↦ pointSourceTemp m (sources ⟨i.1, Nat.lt_of_lt_of_le i.2 hK⟩) y t) x := by
    rw [gradient, show (fun y ↦ superposedSourceTemp m sources K hK y t) =
        fun y ↦ ∑ i : Fin K,
          pointSourceTemp m (sources ⟨i.1, Nat.lt_of_lt_of_le i.2 hK⟩) y t by
      funext y; rfl]
    rw [fderiv_fun_sum hdiff, map_sum]
    rfl
  rw [hgrad_sum, sum_inner]
  exact Finset.sum_eq_zero fun i _ ↦
    normalDeriv_pointSourceTemp_eq_zero_of_plane m _ x t (hx i)

/-- If every summed source has nonnegative modified time `0 ≤ (sources i).modifiedTime m`, then
the superposed analytical temperature vanishes identically at `t = 0`. -/
theorem superposedSourceTemp_zero_of_modifiedTime_nonneg (m : ThermalMedium) {N : ℕ}
    (sources : Fin N → PointHeatSource) (K : ℕ) (hK : K ≤ N)
    (x : EuclideanSpace ℝ (Fin 3))
    (hτ : ∀ i : Fin K, 0 ≤ (sources ⟨i.1, Nat.lt_of_lt_of_le i.2 hK⟩).modifiedTime m) :
    superposedSourceTemp m sources K hK x 0 = 0 := by
  rw [superposedSourceTemp_def]
  exact Finset.sum_eq_zero fun i _ ↦ pointSourceTemp_eq_zero_of_le (hτ i)

/-- If a source with positive deposited energy is activated at `t = 0`, its modified time is
strictly negative, so `pointSourceTemp m s x 0 > 0` everywhere on `ℝ³`. -/
theorem pointSourceTemp_pos_at_zero_of_activation_zero (m : ThermalMedium) (s : PointHeatSource)
    (hact : s.activationTime = 0) (hE : 0 < s.depositedEnergy)
    (x : EuclideanSpace ℝ (Fin 3)) :
    0 < pointSourceTemp m s x 0 := by
  have hτ : s.modifiedTime m < 0 := by
    simpa [hact] using s.modifiedTime_lt_activationTime m
  exact pointSourceTemp_pos_of_pos hE hτ

end Papers.arxiv_2511_20432
