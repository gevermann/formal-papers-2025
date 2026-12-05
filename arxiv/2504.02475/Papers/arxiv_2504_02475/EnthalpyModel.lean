module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Hötten, Jenny Niebsch, Ronny Ramlau,
   Walter Zulehner, "Heat Conduction with Phase Change in Permafrost Modules of Vegetation
   Models", arXiv:2504.02475, https://arxiv.org/abs/2504.02475. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith

/-!
# Mathematical Model: Classical Stefan and Weak Enthalpy Formulations

Formalization of Section 2 (`\section{Mathematical model}`) of David Hötten, Jenny Niebsch,
Ronny Ramlau, and Walter Zulehner, *"Heat Conduction with Phase Change in Permafrost Modules
of Vegetation Models"* (`arXiv:2504.02475v1`), together with the flux-potential continuity
property used in Section 4.3.

## Main declarations

- `spacetimeDomain`, `SoilThermalData`: the open 1D soil-column spacetime cylinder
  `G := (0, D) × (0, T)` and spatially heterogeneous frozen/mushy/unfrozen thermal parameters.
- `frozenRegion`, `unfrozenRegion`, `IsClassicalStefanSolution`: the classical two-phase
  Stefan problem (`eq:partition_of_G_Stefan`, `eq:Stefan_StefCond`) with moving phase interface
  `X : [0, T] → (0, D)`.
- `enthalpyTemp`, `soilEnthalpyTemp`, `continuous_enthalpyTemp`, `monotone_enthalpyTemp`,
  `enthalpyTemp_neg_iff`, `enthalpyTemp_eq_zero_iff`, `enthalpyTemp_pos_iff`: the piecewise
  affine enthalpy-to-temperature relation `β(e, x)` (`eq:t(e)_acrossphase`), its continuity,
  monotonicity, and phase characterizations.
- `thermalCond`, `soilThermalCond`, `continuous_thermalCond_mul_enthalpyTemp`: the piecewise
  constant thermal conductivity `k(u, x)` and continuity of the flux potential
  `k(β(e, x), x) β(e, x)` across phase transitions.
- `IsWeakEnthalpySolution`: the weak enthalpy formulation (`eq:steafweak_main`) on `G` with
  Dirichlet surface forcing and zero-flux bottom boundary condition.
- `samplePermafrostSoil`: non-vacuity witness with distinct frozen, mushy, and unfrozen
  parameters.

## Source correspondence

- Spacetime domain and soil thermal parameters: `main.tex`
  (lines 91–101).
- Classical two-phase Stefan problem (`eq:partition_of_G_Stefan`, `eq:Stefan_StefCond`):
  `main.tex` (lines 102–127).
- Enthalpy–temperature relation (`eq:t(e)_acrossphase`):
  `main.tex` (lines 131–143).
- Piecewise thermal conductivity and flux-potential continuity:
  `main.tex` (lines 145–153 and line 620).
- Weak enthalpy formulation (`eq:steafweak_main`):
  `main.tex` (lines 164–174).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_02475

open MeasureTheory Set Topology

/-! ### Spacetime Domain and Soil Thermal Parameters -/

/-- The open spacetime domain `G := (0, D) × (0, T)` for a 1D vertical soil column of maximum
depth `D` over total simulation duration `T`. -/
def spacetimeDomain (D T : ℝ) : Set (ℝ × ℝ) :=
  Ioo 0 D ×ˢ Ioo 0 T

/-- Definitional unfolding of `spacetimeDomain`. -/
theorem spacetimeDomain_def (D T : ℝ) :
    spacetimeDomain D T = Ioo 0 D ×ˢ Ioo 0 T :=
  rfl

/-- Membership characterization for `spacetimeDomain D T`. -/
@[simp]
theorem mem_spacetimeDomain {D T : ℝ} {p : ℝ × ℝ} :
    p ∈ spacetimeDomain D T ↔ p.1 ∈ Ioo 0 D ∧ p.2 ∈ Ioo 0 T :=
  mem_prod

/-- The spatial coordinate of any point in `spacetimeDomain D T` lies in `(0, D)`. -/
theorem fst_mem_of_mem_spacetimeDomain {D T : ℝ} {p : ℝ × ℝ} (hp : p ∈ spacetimeDomain D T) :
    p.1 ∈ Ioo 0 D :=
  (mem_spacetimeDomain.mp hp).1

/-- The temporal coordinate of any point in `spacetimeDomain D T` lies in `(0, T)`. -/
theorem snd_mem_of_mem_spacetimeDomain {D T : ℝ} {p : ℝ × ℝ} (hp : p ∈ spacetimeDomain D T) :
    p.2 ∈ Ioo 0 T :=
  (mem_spacetimeDomain.mp hp).2

/-- When `0 < D` and `0 < T`, the spacetime domain `G = (0, D) × (0, T)` is nonempty. -/
theorem nonempty_spacetimeDomain {D T : ℝ} (hD : 0 < D) (hT : 0 < T) :
    (spacetimeDomain D T).Nonempty :=
  ⟨(D / 2, T / 2), mem_spacetimeDomain.mpr ⟨⟨half_pos hD, half_lt_self hD⟩,
    ⟨half_pos hT, half_lt_self hT⟩⟩⟩

/-- Spatially heterogeneous soil thermal parameters, spacetime bounds, and boundary/initial
data for 1D heat conduction with phase change in a permafrost column. -/
@[ext]
structure SoilThermalData where
  /-- Maximum depth `D` of the soil column. -/
  D : ℝ
  /-- Total simulation duration `T`. -/
  T : ℝ
  /-- Positivity of soil column depth `D`. -/
  hD : 0 < D
  /-- Positivity of simulation duration `T`. -/
  hT : 0 < T
  /-- Frozen volumetric heat capacity `c_f(x)`. -/
  c_f : ℝ → ℝ
  /-- Unfrozen volumetric heat capacity `c_u(x)`. -/
  c_u : ℝ → ℝ
  /-- Frozen thermal conductivity `k_f(x)`. -/
  k_f : ℝ → ℝ
  /-- Mushy-zone thermal conductivity `k_m(x)`. -/
  k_m : ℝ → ℝ
  /-- Unfrozen thermal conductivity `k_u(x)`. -/
  k_u : ℝ → ℝ
  /-- Volumetric latent heat of fusion `L(x)`. -/
  L : ℝ → ℝ
  /-- Pointwise positivity of `c_f(x)` on `(0, D)`. -/
  hc_f : ∀ x ∈ Ioo 0 D, 0 < c_f x
  /-- Pointwise positivity of `c_u(x)` on `(0, D)`. -/
  hc_u : ∀ x ∈ Ioo 0 D, 0 < c_u x
  /-- Pointwise positivity of `k_f(x)` on `(0, D)`. -/
  hk_f : ∀ x ∈ Ioo 0 D, 0 < k_f x
  /-- Pointwise positivity of `k_m(x)` on `(0, D)`. -/
  hk_m : ∀ x ∈ Ioo 0 D, 0 < k_m x
  /-- Pointwise positivity of `k_u(x)` on `(0, D)`. -/
  hk_u : ∀ x ∈ Ioo 0 D, 0 < k_u x
  /-- Pointwise positivity of `L(x)` on `(0, D)`. -/
  hL : ∀ x ∈ Ioo 0 D, 0 < L x
  /-- Dirichlet surface temperature boundary condition `s(t)` at `x = 0`. -/
  s : ℝ → ℝ
  /-- Initial volumetric enthalpy `e₀(x)` at `t = 0`. -/
  e₀ : ℝ → ℝ

/-! ### Classical Two-Phase Stefan Problem -/

/-- The frozen region `G⁻ := {(x, t) ∈ G | x < X(t)}` separated by the phase interface `X`
(`eq:partition_of_G_Stefan`). -/
def frozenRegion (D T : ℝ) (X : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p ∈ spacetimeDomain D T | p.1 < X p.2}

/-- The unfrozen region `G⁺ := {(x, t) ∈ G | X(t) < x}` separated by the phase interface `X`
(`eq:partition_of_G_Stefan`). -/
def unfrozenRegion (D T : ℝ) (X : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p ∈ spacetimeDomain D T | X p.2 < p.1}

/-- Definitional unfolding of `frozenRegion`. -/
theorem frozenRegion_def (D T : ℝ) (X : ℝ → ℝ) :
    frozenRegion D T X = {p ∈ spacetimeDomain D T | p.1 < X p.2} :=
  rfl

/-- Definitional unfolding of `unfrozenRegion`. -/
theorem unfrozenRegion_def (D T : ℝ) (X : ℝ → ℝ) :
    unfrozenRegion D T X = {p ∈ spacetimeDomain D T | X p.2 < p.1} :=
  rfl

/-- Membership characterization for `frozenRegion D T X`. -/
@[simp]
theorem mem_frozenRegion {D T : ℝ} {X : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ frozenRegion D T X ↔ p ∈ spacetimeDomain D T ∧ p.1 < X p.2 :=
  Iff.rfl

/-- Membership characterization for `unfrozenRegion D T X`. -/
@[simp]
theorem mem_unfrozenRegion {D T : ℝ} {X : ℝ → ℝ} {p : ℝ × ℝ} :
    p ∈ unfrozenRegion D T X ↔ p ∈ spacetimeDomain D T ∧ X p.2 < p.1 :=
  Iff.rfl

/-- The frozen region `G⁻` is a subset of the spacetime domain `G`. -/
theorem frozenRegion_subset_spacetimeDomain (D T : ℝ) (X : ℝ → ℝ) :
    frozenRegion D T X ⊆ spacetimeDomain D T :=
  fun _ hp ↦ hp.1

/-- The unfrozen region `G⁺` is a subset of the spacetime domain `G`. -/
theorem unfrozenRegion_subset_spacetimeDomain (D T : ℝ) (X : ℝ → ℝ) :
    unfrozenRegion D T X ⊆ spacetimeDomain D T :=
  fun _ hp ↦ hp.1

/-- The frozen region `G⁻` and unfrozen region `G⁺` are disjoint. -/
theorem disjoint_frozenRegion_unfrozenRegion (D T : ℝ) (X : ℝ → ℝ) :
    Disjoint (frozenRegion D T X) (unfrozenRegion D T X) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  exact lt_asymm hp₁.2 hp₂.2

/-- The moving interface `x = X(t)` partitions `G` into `G⁻`, `G⁺`, and the interface locus. -/
theorem spacetimeDomain_eq_union_interface (D T : ℝ) (X : ℝ → ℝ) :
    spacetimeDomain D T =
      frozenRegion D T X ∪ unfrozenRegion D T X ∪ {p ∈ spacetimeDomain D T | p.1 = X p.2} := by
  ext p
  simp only [mem_union, mem_frozenRegion, mem_unfrozenRegion, mem_ofPred_eq]
  constructor
  · intro hp
    rcases lt_trichotomy p.1 (X p.2) with hlt | heq | hgt
    · exact Or.inl (Or.inl ⟨hp, hlt⟩)
    · exact Or.inr ⟨hp, heq⟩
    · exact Or.inl (Or.inr ⟨hp, hgt⟩)
  · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | ⟨hp, _⟩) <;> exact hp

/-- Classical two-phase Stefan problem (`eq:partition_of_G_Stefan`, `eq:Stefan_StefCond`,
citing Alexiades & Solomon 1993): `(X, u)` is a classical solution if `u₀ > 0` on `(0, D)`,
`s < 0` on `[0, T]`, `X` is differentiable on `[0, T]` with `X(0) = 0` and `X(t) ∈ (0, D)` on
`(0, T]`, the heat equations hold in `G⁻` and `G⁺`, `u(X(t), t) = 0`, the Stefan jump
condition holds at `x = X(t)` for `t ∈ (0, T)`, and the Dirichlet/Neumann/initial conditions
hold. -/
def IsClassicalStefanSolution (data : SoilThermalData) (u₀ : ℝ → ℝ) (X : ℝ → ℝ)
    (u : ℝ × ℝ → ℝ) : Prop :=
  (∀ x ∈ Ioo 0 data.D, 0 < u₀ x) ∧
    (∀ t ∈ Icc 0 data.T, data.s t < 0) ∧
    DifferentiableOn ℝ X (Icc 0 data.T) ∧
    (∀ t ∈ Ioc 0 data.T, X t ∈ Ioo 0 data.D) ∧
    X 0 = 0 ∧
    (∀ p ∈ frozenRegion data.D data.T X,
      data.c_f p.1 * deriv (fun τ ↦ u (p.1, τ)) p.2 =
        deriv (fun ξ ↦ data.k_f ξ * deriv (fun ζ ↦ u (ζ, p.2)) ξ) p.1) ∧
    (∀ p ∈ unfrozenRegion data.D data.T X,
      data.c_u p.1 * deriv (fun τ ↦ u (p.1, τ)) p.2 =
        deriv (fun ξ ↦ data.k_u ξ * deriv (fun ζ ↦ u (ζ, p.2)) ξ) p.1) ∧
    (∀ t ∈ Icc 0 data.T, u (X t, t) = 0) ∧
    (∀ t ∈ Ioo 0 data.T,
      data.L (X t) * deriv X t =
        data.k_f (X t) * derivWithin (fun ξ ↦ u (ξ, t)) (Iio (X t)) (X t) -
          data.k_u (X t) * derivWithin (fun ξ ↦ u (ξ, t)) (Ioi (X t)) (X t)) ∧
    (∀ t ∈ Icc 0 data.T, u (0, t) = data.s t ∧ deriv (fun x ↦ u (x, t)) data.D = 0) ∧
    (∀ x ∈ Ioo 0 data.D, u (x, 0) = u₀ x)

/-! ### Enthalpy–Temperature Constitutive Relation -/

/-- Piecewise affine enthalpy-to-temperature constitutive relation (`eq:t(e)_acrossphase`):
returns `e / cf` in the frozen regime `e ≤ 0`, `0` in the mushy regime `0 < e < L`, and
`(e - L) / cu` in the unfrozen regime `e ≥ L`. -/
noncomputable def enthalpyTemp (cf cu L e : ℝ) : ℝ :=
  if e ≤ 0 then e / cf else if e < L then 0 else (e - L) / cu

/-- Spatially indexed enthalpy-to-temperature map `β(e, x)` (`eq:t(e)_acrossphase`) evaluated
using the soil parameters at depth `x`. -/
noncomputable def soilEnthalpyTemp (data : SoilThermalData) (e x : ℝ) : ℝ :=
  enthalpyTemp (data.c_f x) (data.c_u x) (data.L x) e

/-- Definitional unfolding of `enthalpyTemp`. -/
theorem enthalpyTemp_def (cf cu L e : ℝ) :
    enthalpyTemp cf cu L e =
      if e ≤ 0 then e / cf else if e < L then 0 else (e - L) / cu :=
  rfl

/-- In the frozen regime `e ≤ 0`, `enthalpyTemp cf cu L e = e / cf`. -/
@[simp]
theorem enthalpyTemp_of_nonpos {cf cu L e : ℝ} (he : e ≤ 0) :
    enthalpyTemp cf cu L e = e / cf :=
  ite_eq_left he

/-- In the mushy regime `0 < e < L`, `enthalpyTemp cf cu L e = 0`. -/
@[simp]
theorem enthalpyTemp_of_pos_of_lt {cf cu L e : ℝ} (he₀ : 0 < e) (heL : e < L) :
    enthalpyTemp cf cu L e = 0 := by
  rw [enthalpyTemp_def, ite_eq_right (not_le.mpr he₀), ite_eq_left heL]

/-- In the unfrozen regime `L ≤ e` (with `0 < L`), `enthalpyTemp cf cu L e = (e - L) / cu`. -/
@[simp]
theorem enthalpyTemp_of_ge {cf cu L e : ℝ} (hL : 0 < L) (he : L ≤ e) :
    enthalpyTemp cf cu L e = (e - L) / cu := by
  have he₀ : ¬ e ≤ 0 := not_le.mpr (lt_of_lt_of_le hL he)
  rw [enthalpyTemp_def, ite_eq_right he₀, ite_eq_right (not_lt.mpr he)]

/-- At zero enthalpy `e = 0`, `enthalpyTemp cf cu L 0 = 0`. -/
theorem enthalpyTemp_zero (cf cu L : ℝ) :
    enthalpyTemp cf cu L 0 = 0 := by
  simp

/-- At the latent heat threshold `e = L` (with `0 < L`), `enthalpyTemp cf cu L L = 0`. -/
theorem enthalpyTemp_latent {cf cu L : ℝ} (hL : 0 < L) :
    enthalpyTemp cf cu L L = 0 := by
  simp [hL]

/-- Definitional unfolding of `soilEnthalpyTemp`. -/
theorem soilEnthalpyTemp_def (data : SoilThermalData) (e x : ℝ) :
    soilEnthalpyTemp data e x = enthalpyTemp (data.c_f x) (data.c_u x) (data.L x) e :=
  rfl

/-- In the frozen regime `e ≤ 0`, `soilEnthalpyTemp data e x = e / data.c_f x`. -/
theorem soilEnthalpyTemp_of_nonpos (data : SoilThermalData) {e : ℝ} (he : e ≤ 0) (x : ℝ) :
    soilEnthalpyTemp data e x = e / data.c_f x :=
  enthalpyTemp_of_nonpos he

/-- In the mushy regime `0 < e < data.L x`, `soilEnthalpyTemp data e x = 0`. -/
theorem soilEnthalpyTemp_of_pos_of_lt (data : SoilThermalData) {e x : ℝ} (he₀ : 0 < e)
    (heL : e < data.L x) :
    soilEnthalpyTemp data e x = 0 :=
  enthalpyTemp_of_pos_of_lt he₀ heL

/-- In the unfrozen regime `data.L x ≤ e` on `(0, D)`,
`soilEnthalpyTemp data e x = (e - data.L x) / data.c_u x`. -/
theorem soilEnthalpyTemp_of_ge (data : SoilThermalData) {e x : ℝ} (hx : x ∈ Ioo 0 data.D)
    (he : data.L x ≤ e) :
    soilEnthalpyTemp data e x = (e - data.L x) / data.c_u x :=
  enthalpyTemp_of_ge (data.hL x hx) he

/-- Continuity of `enthalpyTemp cf cu L` for positive heat capacities and latent heat,
gluing the frozen, mushy, and unfrozen branches at `e = 0` and `e = L`. -/
theorem continuous_enthalpyTemp {cf cu L : ℝ} (_hcf : 0 < cf) (_hcu : 0 < cu) (hL : 0 < L) :
    Continuous (enthalpyTemp cf cu L) := by
  let g : ℝ → ℝ := fun e ↦ if e ≤ L then 0 else (e - L) / cu
  have hg : Continuous g := by
    refine Continuous.if ?_ continuous_const ((continuous_id.sub continuous_const).div_const cu)
    intro e he
    change e ∈ frontier (Iic L) at he
    rw [frontier_Iic, mem_singleton_iff] at he
    simp [he]
  have hfg : Continuous (fun e ↦ if e ≤ 0 then e / cf else g e) := by
    refine Continuous.if ?_ (continuous_id.div_const cf) hg
    intro e he
    change e ∈ frontier (Iic 0) at he
    rw [frontier_Iic, mem_singleton_iff] at he
    subst he
    simp [g, hL.le]
  convert hfg using 1
  ext e
  simp only [enthalpyTemp_def, g]
  rcases le_total e 0 with he₀ | he₀
  · rw [ite_eq_left he₀, ite_eq_left he₀]
  · rcases eq_or_lt_of_le he₀ with rfl | he₀'
    · simp
    · rw [ite_eq_right (not_le.mpr he₀'), ite_eq_right (not_le.mpr he₀')]
      rcases lt_or_ge e L with heL | heL
      · rw [ite_eq_left heL, ite_eq_left heL.le]
      · rcases eq_or_lt_of_le heL with rfl | heL'
        · simp
        · rw [ite_eq_right (not_lt.mpr heL'.le), ite_eq_right (not_le.mpr heL')]

/-- For every depth `x ∈ (0, D)`, `e ↦ soilEnthalpyTemp data e x` is continuous. -/
theorem continuous_soilEnthalpyTemp (data : SoilThermalData) {x : ℝ} (hx : x ∈ Ioo 0 data.D) :
    Continuous fun e ↦ soilEnthalpyTemp data e x :=
  continuous_enthalpyTemp (data.hc_f x hx) (data.hc_u x hx) (data.hL x hx)

/-- Monotonicity of `enthalpyTemp cf cu L` for positive heat capacities and latent heat. -/
theorem monotone_enthalpyTemp {cf cu L : ℝ} (hcf : 0 < cf) (hcu : 0 < cu) (hL : 0 < L) :
    Monotone (enthalpyTemp cf cu L) := by
  intro a b hab
  rcases le_total a 0 with ha₀ | ha₀
  · rw [enthalpyTemp_of_nonpos ha₀]
    rcases le_total b 0 with hb₀ | hb₀
    · rw [enthalpyTemp_of_nonpos hb₀]
      exact div_le_div_of_nonneg_right hab hcf.le
    · refine le_trans (div_nonpos_of_nonpos_of_nonneg ha₀ hcf.le) ?_
      rcases le_total b L with hbL | hbL
      · rcases eq_or_lt_of_le hb₀ with rfl | hb₀'
        · simp
        · rcases eq_or_lt_of_le hbL with rfl | hbL'
          · simp [hL]
          · rw [enthalpyTemp_of_pos_of_lt hb₀' hbL']
      · rw [enthalpyTemp_of_ge hL hbL]
        exact div_nonneg (sub_nonneg.mpr hbL) hcu.le
  · rcases le_total a L with haL | haL
    · have ha_eq : enthalpyTemp cf cu L a = 0 := by
        rcases eq_or_lt_of_le ha₀ with rfl | ha₀'
        · simp
        · rcases eq_or_lt_of_le haL with rfl | haL'
          · simp [hL]
          · exact enthalpyTemp_of_pos_of_lt ha₀' haL'
      rw [ha_eq]
      rcases le_total b L with hbL | hbL
      · rcases eq_or_lt_of_le (ha₀.trans hab) with hb₀ | hb₀'
        · simp [← hb₀]
        · rcases eq_or_lt_of_le hbL with rfl | hbL'
          · simp [hL]
          · rw [enthalpyTemp_of_pos_of_lt hb₀' hbL']
      · rw [enthalpyTemp_of_ge hL hbL]
        exact div_nonneg (sub_nonneg.mpr hbL) hcu.le
    · rw [enthalpyTemp_of_ge hL haL, enthalpyTemp_of_ge hL (haL.trans hab)]
      exact div_le_div_of_nonneg_right (sub_le_sub_right hab L) hcu.le

/-- For every depth `x ∈ (0, D)`, `e ↦ soilEnthalpyTemp data e x` is monotone. -/
theorem monotone_soilEnthalpyTemp (data : SoilThermalData) {x : ℝ} (hx : x ∈ Ioo 0 data.D) :
    Monotone fun e ↦ soilEnthalpyTemp data e x :=
  monotone_enthalpyTemp (data.hc_f x hx) (data.hc_u x hx) (data.hL x hx)

/-- Negative temperature characterizes the frozen enthalpy phase `e < 0`. -/
theorem enthalpyTemp_neg_iff {cf cu L e : ℝ} (hcf : 0 < cf) (hcu : 0 < cu) :
    enthalpyTemp cf cu L e < 0 ↔ e < 0 := by
  simp only [enthalpyTemp_def]
  split_ifs with he₀ heL
  · rcases lt_or_eq_of_le he₀ with hlt | rfl
    · exact ⟨fun _ ↦ hlt, fun _ ↦ div_neg_of_neg_of_pos hlt hcf⟩
    · simp
  · exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h.le he₀⟩
  · constructor
    · intro h
      have hnonneg : 0 ≤ (e - L) / cu := div_nonneg (sub_nonneg.mpr (not_lt.mp heL)) hcu.le
      linarith
    · intro h
      linarith

/-- Zero temperature characterizes the closed mushy enthalpy interval `e ∈ [0, L]`. -/
theorem enthalpyTemp_eq_zero_iff {cf cu L e : ℝ} (hcf : 0 < cf) (hcu : 0 < cu) (hL : 0 < L) :
    enthalpyTemp cf cu L e = 0 ↔ e ∈ Icc 0 L := by
  simp only [enthalpyTemp_def, mem_Icc]
  split_ifs with he₀ heL
  · rw [div_eq_zero_iff]
    constructor
    · rintro (rfl | hcf0)
      · exact ⟨le_rfl, hL.le⟩
      · exact absurd hcf0 hcf.ne'
    · rintro ⟨he0, _⟩
      exact Or.inl (le_antisymm he₀ he0)
  · exact ⟨fun _ ↦ ⟨(not_le.mp he₀).le, heL.le⟩, fun _ ↦ rfl⟩
  · rw [div_eq_zero_iff]
    constructor
    · rintro (heL0 | hcu0)
      · have heq : e = L := sub_eq_zero.mp heL0
        exact ⟨heq ▸ hL.le, heq.le⟩
      · exact absurd hcu0 hcu.ne'
    · rintro ⟨_, heL'⟩
      exact Or.inl (sub_eq_zero.mpr (le_antisymm heL' (not_lt.mp heL)))

/-- Strictly positive temperature characterizes the unfrozen enthalpy phase `L < e`. -/
theorem enthalpyTemp_pos_iff {cf cu L e : ℝ} (hcf : 0 < cf) (hcu : 0 < cu) (hL : 0 < L) :
    0 < enthalpyTemp cf cu L e ↔ L < e := by
  simp only [enthalpyTemp_def]
  split_ifs with he₀ heL
  · constructor
    · intro h
      have hnonpos : e / cf ≤ 0 := div_nonpos_of_nonpos_of_nonneg he₀ hcf.le
      linarith
    · intro h
      linarith
  · exact ⟨fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h (not_lt.mpr heL.le)⟩
  · rw [div_pos_iff]
    constructor
    · rintro (⟨h1, _⟩ | ⟨_, h2⟩) <;> linarith
    · intro h
      exact Or.inl ⟨sub_pos.mpr h, hcu⟩

/-- Nonpositive temperature characterizes `e ≤ L`. -/
theorem enthalpyTemp_nonpos_iff {cf cu L e : ℝ} (hcf : 0 < cf) (hcu : 0 < cu) (hL : 0 < L) :
    enthalpyTemp cf cu L e ≤ 0 ↔ e ≤ L := by
  rw [← not_lt, enthalpyTemp_pos_iff hcf hcu hL, not_lt]

/-- Nonnegative temperature characterizes `0 ≤ e`. -/
theorem enthalpyTemp_nonneg_iff {cf cu L e : ℝ} (hcf : 0 < cf) (hcu : 0 < cu) :
    0 ≤ enthalpyTemp cf cu L e ↔ 0 ≤ e := by
  rw [← not_lt, enthalpyTemp_neg_iff hcf hcu, not_lt]

/-! ### Piecewise Thermal Conductivity and Flux-Potential Continuity -/

/-- Piecewise constant thermal conductivity `k(u, x)` taking values `kf` for `u < 0`
(frozen), `km` for `u = 0` (mushy), and `ku` for `u > 0` (unfrozen) (lines 146–153). -/
noncomputable def thermalCond (kf km ku u : ℝ) : ℝ :=
  if u < 0 then kf else if u = 0 then km else ku

/-- Spatially indexed thermal conductivity `k(u, x)` evaluated at depth `x`. -/
noncomputable def soilThermalCond (data : SoilThermalData) (u x : ℝ) : ℝ :=
  thermalCond (data.k_f x) (data.k_m x) (data.k_u x) u

/-- Definitional unfolding of `thermalCond`. -/
theorem thermalCond_def (kf km ku u : ℝ) :
    thermalCond kf km ku u = if u < 0 then kf else if u = 0 then km else ku :=
  rfl

/-- In the frozen state `u < 0`, `thermalCond kf km ku u = kf`. -/
@[simp]
theorem thermalCond_of_neg {kf km ku u : ℝ} (hu : u < 0) :
    thermalCond kf km ku u = kf :=
  ite_eq_left hu

/-- At the phase-change temperature `u = 0`, `thermalCond kf km ku 0 = km`. -/
@[simp]
theorem thermalCond_zero (kf km ku : ℝ) :
    thermalCond kf km ku 0 = km := by
  rw [thermalCond_def, ite_eq_right (lt_irrefl 0), ite_eq_left rfl]

/-- In the unfrozen state `0 < u`, `thermalCond kf km ku u = ku`. -/
@[simp]
theorem thermalCond_of_pos {kf km ku u : ℝ} (hu : 0 < u) :
    thermalCond kf km ku u = ku := by
  rw [thermalCond_def, ite_eq_right (not_lt.mpr hu.le), ite_eq_right hu.ne']

/-- Positivity of `thermalCond kf km ku u` whenever `kf`, `km`, and `ku` are positive. -/
theorem thermalCond_pos {kf km ku u : ℝ} (hkf : 0 < kf) (hkm : 0 < km) (hku : 0 < ku) :
    0 < thermalCond kf km ku u := by
  rw [thermalCond_def]
  split_ifs <;> assumption

/-- Definitional unfolding of `soilThermalCond`. -/
theorem soilThermalCond_def (data : SoilThermalData) (u x : ℝ) :
    soilThermalCond data u x = thermalCond (data.k_f x) (data.k_m x) (data.k_u x) u :=
  rfl

/-- In the frozen state `u < 0`, `soilThermalCond data u x = data.k_f x`. -/
theorem soilThermalCond_of_neg (data : SoilThermalData) {u : ℝ} (hu : u < 0) (x : ℝ) :
    soilThermalCond data u x = data.k_f x :=
  thermalCond_of_neg hu

/-- At `u = 0`, `soilThermalCond data 0 x = data.k_m x`. -/
theorem soilThermalCond_zero (data : SoilThermalData) (x : ℝ) :
    soilThermalCond data 0 x = data.k_m x :=
  thermalCond_zero _ _ _

/-- In the unfrozen state `0 < u`, `soilThermalCond data u x = data.k_u x`. -/
theorem soilThermalCond_of_pos (data : SoilThermalData) {u : ℝ} (hu : 0 < u) (x : ℝ) :
    soilThermalCond data u x = data.k_u x :=
  thermalCond_of_pos hu

/-- Positivity of `soilThermalCond data u x` for all `x ∈ (0, D)`. -/
theorem soilThermalCond_pos (data : SoilThermalData) (u : ℝ) {x : ℝ} (hx : x ∈ Ioo 0 data.D) :
    0 < soilThermalCond data u x :=
  thermalCond_pos (data.hk_f x hx) (data.hk_m x hx) (data.hk_u x hx)

/-- Piecewise representation of the flux potential `k(β(e)) β(e)`: multiplying `k(u)` by `u`
annihilates the jump discontinuity at `u = 0` (`e ∈ [0, L]`). -/
theorem thermalCond_mul_enthalpyTemp_eq_piecewise {kf km ku cf cu L : ℝ}
    (hcf : 0 < cf) (hcu : 0 < cu) (hL : 0 < L) (e : ℝ) :
    thermalCond kf km ku (enthalpyTemp cf cu L e) * enthalpyTemp cf cu L e =
      if e ≤ 0 then kf * (e / cf) else if e ≤ L then 0 else ku * ((e - L) / cu) := by
  rcases lt_trichotomy e 0 with he₀ | rfl | he₀
  · have hu : enthalpyTemp cf cu L e < 0 :=
      (enthalpyTemp_neg_iff hcf hcu).mpr he₀
    rw [thermalCond_of_neg hu, enthalpyTemp_of_nonpos he₀.le, ite_eq_left he₀.le]
  · simp
  · rcases lt_trichotomy e L with heL | rfl | heL
    · rw [enthalpyTemp_of_pos_of_lt he₀ heL, mul_zero,
        ite_eq_right (not_le.mpr he₀), ite_eq_left heL.le]
    · simp [hL]
    · have hu : 0 < enthalpyTemp cf cu L e :=
        (enthalpyTemp_pos_iff hcf hcu hL).mpr heL
      rw [thermalCond_of_pos hu, enthalpyTemp_of_ge hL heL.le,
        ite_eq_right (not_le.mpr he₀), ite_eq_right (not_le.mpr heL)]

/-- Flux-potential continuity (`line 620`): although `thermalCond kf km ku` is discontinuous
at `u = 0`, the composed flux potential `e ↦ k(β(e)) β(e)` is continuous on `ℝ` because both
one-sided limits at `e = 0` and `e = L` vanish. -/
theorem continuous_thermalCond_mul_enthalpyTemp {kf km ku cf cu L : ℝ}
    (hcf : 0 < cf) (hcu : 0 < cu) (hL : 0 < L) :
    Continuous fun e ↦ thermalCond kf km ku (enthalpyTemp cf cu L e) * enthalpyTemp cf cu L e := by
  let g : ℝ → ℝ := fun e ↦ if e ≤ L then 0 else ku * ((e - L) / cu)
  have hg : Continuous g := by
    refine Continuous.if ?_ continuous_const
      (continuous_const.mul ((continuous_id.sub continuous_const).div_const cu))
    intro e he
    change e ∈ frontier (Iic L) at he
    rw [frontier_Iic, mem_singleton_iff] at he
    simp [he]
  have hfg : Continuous (fun e ↦ if e ≤ 0 then kf * (e / cf) else g e) := by
    refine Continuous.if ?_ (continuous_const.mul (continuous_id.div_const cf)) hg
    intro e he
    change e ∈ frontier (Iic 0) at he
    rw [frontier_Iic, mem_singleton_iff] at he
    subst he
    simp [g, hL.le]
  convert hfg using 1
  ext e
  exact thermalCond_mul_enthalpyTemp_eq_piecewise hcf hcu hL e

/-- Spatially indexed flux-potential continuity at every depth `x ∈ (0, D)`. -/
theorem continuous_soilThermalCond_mul_soilEnthalpyTemp (data : SoilThermalData) {x : ℝ}
    (hx : x ∈ Ioo 0 data.D) :
    Continuous fun e ↦
      soilThermalCond data (soilEnthalpyTemp data e x) x * soilEnthalpyTemp data e x :=
  continuous_thermalCond_mul_enthalpyTemp (data.hc_f x hx) (data.hc_u x hx) (data.hL x hx)

/-! ### Weak Enthalpy Formulation -/

/-- Weak enthalpy formulation of the 1D Stefan problem (`eq:steafweak_main`, citing Visintin
2008): `u(0, t) = s(t)` on `[0, T]`, `u(x, t) = β(e(x, t), x)` almost everywhere on `G`, and
the variational identity holds against every `C¹` test function `φ` satisfying `φ(x, T) = 0`
and `φ(0, t) = 0`. -/
def IsWeakEnthalpySolution (data : SoilThermalData) (e u : ℝ × ℝ → ℝ) : Prop :=
  (∀ t ∈ Icc 0 data.T, u (0, t) = data.s t) ∧
    (∀ᵐ p ∂(volume.restrict (spacetimeDomain data.D data.T)),
      u p = soilEnthalpyTemp data (e p) p.1) ∧
    ∀ φ : ℝ × ℝ → ℝ, ContDiff ℝ 1 φ →
      (∀ x : ℝ, φ (x, data.T) = 0) → (∀ t : ℝ, φ (0, t) = 0) →
      ∫ t in (0 : ℝ)..data.T, ∫ x in (0 : ℝ)..data.D,
        (e (x, t) * deriv (fun τ ↦ φ (x, τ)) t -
          soilThermalCond data (u (x, t)) x * deriv (fun ξ ↦ u (ξ, t)) x *
            deriv (fun ξ ↦ φ (ξ, t)) x) =
      - ∫ x in (0 : ℝ)..data.D, data.e₀ x * φ (x, 0)

/-- Consistency and non-vacuity of `IsWeakEnthalpySolution` in an isothermal mushy-zone
equilibrium: when `s ≡ 0`, `e₀ ≡ e_m`, and `0 < e_m < L(x)` on `(0, D)`, the constant enthalpy
field `e ≡ e_m` and zero temperature field `u ≡ 0` form a weak enthalpy solution. -/
theorem isWeakEnthalpySolution_mushy_equilibrium (data : SoilThermalData) (e_m : ℝ)
    (he₀ : 0 < e_m) (heL : ∀ x ∈ Ioo 0 data.D, e_m < data.L x)
    (hs : ∀ t ∈ Icc 0 data.T, data.s t = 0) (hinit : ∀ x : ℝ, data.e₀ x = e_m) :
    IsWeakEnthalpySolution data (fun _ ↦ e_m) (fun _ ↦ 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    exact (hs t ht).symm
  · rw [spacetimeDomain_def, ae_restrict_iff' (measurableSet_Ioo.prod measurableSet_Ioo)]
    filter_upwards with p hp
    exact (soilEnthalpyTemp_of_pos_of_lt data he₀ (heL p.1 hp.1)).symm
  · intro φ hφ hφT _hφ0
    have hφ_diff : Differentiable ℝ φ := hφ.differentiable one_ne_zero
    have hφ_cont_fderiv : Continuous (fderiv ℝ φ) := hφ.continuous_fderiv one_ne_zero
    have hderiv_eq : ∀ x t : ℝ,
        deriv (fun τ ↦ φ (x, τ)) t = fderiv ℝ φ (x, t) (0, 1) := by
      intro x t
      have hline : HasDerivAt (fun τ : ℝ ↦ (x, τ)) (0, 1) t :=
        (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
      exact ((hφ_diff (x, t)).hasFDerivAt.comp_hasDerivAt t hline).deriv
    have hderiv_cont : Continuous (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ φ (p.1, τ)) p.2) := by
      have : (fun p : ℝ × ℝ ↦ deriv (fun τ ↦ φ (p.1, τ)) p.2) =
          fun p : ℝ × ℝ ↦ fderiv ℝ φ p (0, 1) := by
        ext ⟨x, t⟩
        exact hderiv_eq x t
      rw [this]
      exact hφ_cont_fderiv.clm_apply continuous_const
    have hswap :
        (∫ t in (0 : ℝ)..data.T, ∫ x in (0 : ℝ)..data.D,
          (e_m * deriv (fun τ ↦ φ (x, τ)) t -
            soilThermalCond data 0 x * deriv (fun _ : ℝ ↦ (0 : ℝ)) x *
              deriv (fun ξ ↦ φ (ξ, t)) x)) =
          ∫ x in (0 : ℝ)..data.D, ∫ t in (0 : ℝ)..data.T,
            e_m * deriv (fun τ ↦ φ (x, τ)) t := by
      simp only [deriv_const', mul_zero, zero_mul, sub_zero,
        intervalIntegral.integral_of_le data.hT.le, intervalIntegral.integral_of_le data.hD.le]
      rw [MeasureTheory.integral_integral_swap]
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact ((continuous_const.mul
        (hderiv_cont.comp continuous_swap)).continuousOn.integrableOn_compact
        (μ := volume) (isCompact_Icc.prod isCompact_Icc)).mono_set
        (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    rw [hswap]
    have hinner : ∀ x : ℝ,
        (∫ t in (0 : ℝ)..data.T, e_m * deriv (fun τ ↦ φ (x, τ)) t) = - (e_m * φ (x, 0)) := by
      intro x
      rw [intervalIntegral.integral_const_mul]
      have hftc :
          (∫ t in (0 : ℝ)..data.T, deriv (fun τ ↦ φ (x, τ)) t) = φ (x, data.T) - φ (x, 0) := by
        refine intervalIntegral.integral_deriv_eq_sub ?_ ?_
        · intro t _
          exact (hφ_diff.comp (differentiable_const x |>.prodMk differentiable_id)).differentiableAt
        · exact (hderiv_cont.comp (continuous_const.prodMk continuous_id)).intervalIntegrable
            0 data.T
      rw [hftc, hφT x, zero_sub, mul_neg]
    simp_rw [hinner, hinit, intervalIntegral.integral_neg]

/-! ### Non-Vacuity Witness -/

/-- Concrete permafrost soil thermal parameter set on a 13-meter soil column over duration `1`,
with distinct frozen, mushy, and unfrozen conductivities (`2.2`, `1.4`, `0.6` W/(m·K)) and
heat capacities (`1.9e6`, `2.9e6` J/(m³·K)). -/
noncomputable def samplePermafrostSoil : SoilThermalData where
  D := 13
  T := 1
  hD := by norm_num
  hT := by norm_num
  c_f := fun _ ↦ 1900000
  c_u := fun _ ↦ 2900000
  k_f := fun _ ↦ 2.2
  k_m := fun _ ↦ 1.4
  k_u := fun _ ↦ 0.6
  L := fun _ ↦ 150000000
  hc_f := fun _ _ ↦ by norm_num
  hc_u := fun _ _ ↦ by norm_num
  hk_f := fun _ _ ↦ by norm_num
  hk_m := fun _ _ ↦ by norm_num
  hk_u := fun _ _ ↦ by norm_num
  hL := fun _ _ ↦ by norm_num
  s := fun _ ↦ 0
  e₀ := fun _ ↦ 75000000

/-- The frozen, mushy, and unfrozen parameters of `samplePermafrostSoil` are pairwise distinct. -/
theorem samplePermafrostSoil_distinct_phases :
    samplePermafrostSoil.k_f 1 ≠ samplePermafrostSoil.k_m 1 ∧
      samplePermafrostSoil.k_m 1 ≠ samplePermafrostSoil.k_u 1 ∧
      samplePermafrostSoil.k_f 1 ≠ samplePermafrostSoil.k_u 1 ∧
      samplePermafrostSoil.c_f 1 ≠ samplePermafrostSoil.c_u 1 := by
  simp only [samplePermafrostSoil]
  norm_num

/-- Non-vacuity check: `soilEnthalpyTemp samplePermafrostSoil · 1` is continuous on `ℝ`. -/
theorem samplePermafrostSoil_enthalpyTemp_continuous :
    Continuous fun e ↦ soilEnthalpyTemp samplePermafrostSoil e 1 :=
  continuous_soilEnthalpyTemp samplePermafrostSoil
    ⟨by norm_num, by simp only [samplePermafrostSoil]; norm_num⟩

/-- Non-vacuity check: `soilEnthalpyTemp samplePermafrostSoil · 1` is monotone on `ℝ`. -/
theorem samplePermafrostSoil_enthalpyTemp_monotone :
    Monotone fun e ↦ soilEnthalpyTemp samplePermafrostSoil e 1 :=
  monotone_soilEnthalpyTemp samplePermafrostSoil
    ⟨by norm_num, by simp only [samplePermafrostSoil]; norm_num⟩

/-- Non-vacuity check: the flux potential of `samplePermafrostSoil` at depth `x = 1` is
continuous across both phase transitions `e = 0` and `e = 1.5 × 10⁸`. -/
theorem samplePermafrostSoil_fluxPotential_continuous :
    Continuous fun e ↦
      soilThermalCond samplePermafrostSoil (soilEnthalpyTemp samplePermafrostSoil e 1) 1 *
        soilEnthalpyTemp samplePermafrostSoil e 1 :=
  continuous_soilThermalCond_mul_soilEnthalpyTemp samplePermafrostSoil
    ⟨by norm_num, by simp only [samplePermafrostSoil]; norm_num⟩

/-- Non-vacuity check: `IsWeakEnthalpySolution` is inhabited by the mushy-zone equilibrium on
`samplePermafrostSoil`. -/
theorem samplePermafrostSoil_weakSolution_nonempty :
    ∃ e u, IsWeakEnthalpySolution samplePermafrostSoil e u :=
  ⟨fun _ ↦ 75000000, fun _ ↦ 0,
    isWeakEnthalpySolution_mushy_equilibrium samplePermafrostSoil 75000000
      (by norm_num) (fun _ _ ↦ by simp [samplePermafrostSoil]; norm_num)
      (fun _ _ ↦ rfl) (fun _ ↦ rfl)⟩

end Papers.arxiv_2504_02475
