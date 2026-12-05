module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Hammerl, Wen-long Jin, Ravi
   Seshadri, Thomas Kjær Rasmussen, Otto Anker Nielsen, "Risk Aware Reservoir Control for Safer
   Urban Traffic Networks", arXiv:2508.06790, https://arxiv.org/abs/2508.06790. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Fintype.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.Convex.Between
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Generalized Bathtub Model and Two-Reservoir Network Dynamics

This module formalizes the traffic network representation, speed-density relationships,
Generalized Bathtub conservation laws, and two-reservoir demand, routing, and gating mechanics
from *Risk Aware Reservoir Control for Safer Urban Traffic Networks* (`arXiv:2508.06790`).

## Main declarations

* `Papers.arxiv_2508_06790.Reservoir`, `Reservoir.other`, `sum_reservoir_univ`,
  `Reservoir.forall_iff`: two-reservoir index (`A`, `B`) with involution and finite-sum APIs.
* `networkFlow`, `triangularSpeed`, `trapezoidalSpeed`, `IsRegularSpeedDensity`,
  `greenshieldsSpeed`, `copenhagenCritA`, `copenhagenSpeedA`, `copenhagenCritB`,
  `copenhagenSpeedB`: macroscopic speed-density laws, Network Fundamental Diagrams, concavity of
  triangular and trapezoidal flow-density curves, smooth structural MFD predicate with
  Greenshields witness, and calibrated Copenhagen Zone A / Zone B triangular MFDs.
* `bathtubDiscreteStep`, `tendsto_bathtubDiscreteStep_sub_div`, `expActiveTrips`,
  `expInflowTail`, `bathtubExpOutflow`, `expActiveTrips_transport_pde_iff`,
  `hazard_rate_eq_inv_iff_exp`: discrete-to-continuous bathtub transport PDE limit,
  negative-exponential trip-length ODE reduction, and exponential tail characterization.
* `reservoirDensity`, `demand_bounds_of_forecast_error`, `IsODShareMatrix`, `detourShare`,
  `effectiveDemandAB`, `effectiveDemandBA`, `effectiveInterDemand`, `gateUpperBound`,
  `GatedControl`, `IsAdmissibleGate`, `admissibleGateSet`, `occupancyDriftA`,
  `occupancyDriftB`, `occupancyDrift`, `occupancyDriftA_add_B`,
  `total_occupancy_integral_conservation`: two-reservoir density, forecast demand envelopes,
  logistic detour shares (with derivative and global Lipschitz bound), inter-district flow
  requests, compact convex admissible control boxes, and gating-cancellation mass conservation.

## Source correspondence

* `trb_template.tex`:
  * Section 2 (`\label{sec:framework}`, lines 96–162, 221–231): `\label{eq:speed}`, triangular
    and trapezoidal MFDs (lines 112–124), two-reservoir partition, demand forecast bounds, OD
    shares, logistic
    detour fractions, admissible gated flows (`\mathcal{U}(t)`), `\label{eq:dNb}`.
  * Section 3 (`\label{sec:control}`, line 309): MPC admissible control constraint `\mathcal{U}(t)`.
  * Section 4 (`\label{sec:analytical}`, lines 399–400, 425–447): structural speed-density
    assumptions and negative-exponential trip-length reduction (`Jin2020`).
  * Section 5, Subsection 5.2 (`\label{sec:numerical}`, lines 675–693): calibrated Copenhagen Zone
    A and Zone B triangular speed-density functions.

## Formalization Notes

None for the definitions and theorems formalized in this module.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2508_06790

/-! ### 1. Two-Reservoir Index -/

/-- Index type for the two interacting urban traffic reservoirs: urban core (`A`) and
peripheral motorway network (`B`). -/
inductive Reservoir : Type
  | A : Reservoir
  | B : Reservoir
  deriving DecidableEq, Repr

/-- Finite enumeration `{.A, .B}` of the two traffic reservoirs. -/
instance : Fintype Reservoir where
  elems := {.A, .B}
  complete r := by cases r <;> simp
lemma reservoir_univ : (Finset.univ : Finset Reservoir) = {.A, .B} := rfl
/-- The complementary reservoir (`A ↦ B`, `B ↦ A`). -/
def Reservoir.other : Reservoir → Reservoir
  | .A => .B
  | .B => .A
lemma Reservoir.other_def (r : Reservoir) :
    r.other = match r with | .A => .B | .B => .A := rfl
@[simp, grind =] lemma Reservoir.other_A : Reservoir.other .A = .B := rfl
@[simp, grind =] lemma Reservoir.other_B : Reservoir.other .B = .A := rfl
@[simp, grind =] lemma Reservoir.other_other (r : Reservoir) : r.other.other = r := by
  cases r <;> rfl
@[simp] lemma Reservoir.other_ne_self (r : Reservoir) : r.other ≠ r := by cases r <;> decide
@[simp] lemma Reservoir.self_ne_other (r : Reservoir) : r ≠ r.other := by cases r <;> decide
lemma Reservoir.eq_or_eq (r : Reservoir) : r = .A ∨ r = .B := by cases r <;> simp
lemma Reservoir.forall_iff (P : Reservoir → Prop) : (∀ r : Reservoir, P r) ↔ P .A ∧ P .B :=
  ⟨fun h => ⟨h .A, h .B⟩, fun h r => by cases r with | A => exact h.1 | B => exact h.2⟩
lemma Reservoir.exists_iff (P : Reservoir → Prop) : (∃ r : Reservoir, P r) ↔ P .A ∨ P .B :=
  ⟨fun ⟨r, hr⟩ => by cases r <;> [exact Or.inl hr; exact Or.inr hr],
    fun h => h.elim (fun hA => ⟨.A, hA⟩) (fun hB => ⟨.B, hB⟩)⟩
@[simp] lemma sum_reservoir_univ {α : Type*} [AddCommMonoid α] (f : Reservoir → α) :
    ∑ r : Reservoir, f r = f .A + f .B := by
  have hne : (.A : Reservoir) ≠ .B := by decide
  rw [reservoir_univ, Finset.sum_insert (by simp [hne]), Finset.sum_singleton]

/-! ### 2. Speed-Density Laws & Network Fundamental Diagram -/

/-- Network Fundamental Diagram flow-density map $Q(\rho) = \rho \cdot V(\rho)$. -/
def networkFlow (V : ℝ → ℝ) (ρ : ℝ) : ℝ := ρ * V ρ

lemma networkFlow_def (V : ℝ → ℝ) (ρ : ℝ) : networkFlow V ρ = ρ * V ρ := rfl

@[simp, grind =]
lemma networkFlow_apply (V : ℝ → ℝ) (ρ : ℝ) : networkFlow V ρ = ρ * V ρ := rfl

lemma networkFlow_zero (V : ℝ → ℝ) : networkFlow V 0 = 0 := by simp

lemma networkFlow_nonneg {V : ℝ → ℝ} {ρ : ℝ} (hρ : 0 ≤ ρ) (hV : 0 ≤ V ρ) :
    0 ≤ networkFlow V ρ :=
  mul_nonneg hρ hV

lemma networkFlow_smul (c : ℝ) (V : ℝ → ℝ) (ρ : ℝ) :
    networkFlow (fun x => c * V x) ρ = c * networkFlow V ρ := by
  simp [networkFlow]; ring

lemma hasDerivAt_networkFlow {V : ℝ → ℝ} {ρ V' : ℝ} (hV : HasDerivAt V V' ρ) :
    HasDerivAt (networkFlow V) (V ρ + ρ * V') ρ := by
  have hmul := (hasDerivAt_id' ρ).fun_mul hV
  exact hmul.congr_deriv (by ring)

private lemma continuousAt_of_Iic_Ici {f : ℝ → ℝ} {a : ℝ}
    (hleft : ContinuousWithinAt f (Iic a) a)
    (hright : ContinuousWithinAt f (Ici a) a) : ContinuousAt f a := by
  rw [← continuousWithinAt_univ, ← Iic_union_Ici (a := a)]
  exact hleft.union hright

private lemma concaveOn_min {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : ConcaveOn ℝ s f) (hg : ConcaveOn ℝ s g) :
    ConcaveOn ℝ s (fun x => min (f x) (g x)) := by
  refine ⟨hf.1, fun x hx y hy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul]
  refine le_min ?_ ?_
  · calc
      a * min (f x) (g x) + b * min (f y) (g y)
          ≤ a * f x + b * f y := by gcongr <;> apply min_le_left
      _ ≤ f (a * x + b * y) := hf.2 hx hy ha hb hab
  · calc
      a * min (f x) (g x) + b * min (f y) (g y)
          ≤ a * g x + b * g y := by gcongr <;> apply min_le_right
      _ ≤ g (a * x + b * y) := hg.2 hx hy ha hb hab

private lemma concaveOn_affine (c d : ℝ) {s : Set ℝ} (hs : Convex ℝ s) :
    ConcaveOn ℝ s (fun x : ℝ => c * x + d) := by
  refine ⟨hs, fun x _ y _ a b _ _ hab => ?_⟩
  simp only [smul_eq_mul]
  have h : a * (c * x + d) + b * (c * y + d) = c * (a * x + b * y) + (a + b) * d := by ring
  rw [h, hab, one_mul]

/-- Triangular MFD speed-density function with free-flow speed `vf`, wave speed `w`, critical
density `ρc`, and jam density `ρj`. -/
noncomputable def triangularSpeed (vf w ρc ρj ρ : ℝ) : ℝ :=
  if ρ ≤ ρc then vf else w * (ρj - ρ) / ρ

lemma triangularSpeed_def (vf w ρc ρj ρ : ℝ) :
    triangularSpeed vf w ρc ρj ρ = if ρ ≤ ρc then vf else w * (ρj - ρ) / ρ := rfl

@[simp, grind =]
lemma triangularSpeed_apply (vf w ρc ρj ρ : ℝ) :
    triangularSpeed vf w ρc ρj ρ = if ρ ≤ ρc then vf else w * (ρj - ρ) / ρ := rfl

lemma triangularSpeed_of_le {vf w ρc ρj ρ : ℝ} (h : ρ ≤ ρc) :
    triangularSpeed vf w ρc ρj ρ = vf := by
  simp [triangularSpeed, h]

lemma triangularSpeed_of_gt {vf w ρc ρj ρ : ℝ} (h : ρc < ρ) :
    triangularSpeed vf w ρc ρj ρ = w * (ρj - ρ) / ρ := by
  simp [triangularSpeed, not_le.mpr h]

lemma triangularSpeed_zero {vf w ρc ρj : ℝ} (hρc : 0 ≤ ρc) :
    triangularSpeed vf w ρc ρj 0 = vf :=
  triangularSpeed_of_le hρc

lemma triangularSpeed_jam {vf w ρc ρj : ℝ} (hρc : ρc < ρj) :
    triangularSpeed vf w ρc ρj ρj = 0 := by
  rw [triangularSpeed_of_gt hρc, sub_self, mul_zero, zero_div]

lemma triangularSpeed_nonneg {vf w ρc ρj ρ : ℝ}
    (hvf : 0 ≤ vf) (hw : 0 ≤ w) (hρ0 : 0 ≤ ρ) (hρj : ρ ≤ ρj) :
    0 ≤ triangularSpeed vf w ρc ρj ρ := by
  rw [triangularSpeed_apply]
  split_ifs
  · exact hvf
  · exact div_nonneg (mul_nonneg hw (sub_nonneg.mpr hρj)) hρ0

/-- Continuity of the triangular speed-density curve at `ρ = ρc > 0` holds if and only if the
free-flow and congested flow branches match at `ρc`, i.e., `vf * ρc = w * (ρj - ρc)`. -/
theorem continuousAt_triangularSpeed_iff {vf w ρc ρj : ℝ} (hρc : 0 < ρc) :
    ContinuousAt (triangularSpeed vf w ρc ρj) ρc ↔ vf * ρc = w * (ρj - ρc) := by
  have heq : vf * ρc = w * (ρj - ρc) ↔ vf = w * (ρj - ρc) / ρc :=
    (eq_div_iff hρc.ne').symm
  rw [heq]
  constructor
  · intro hcont
    have htend : Tendsto (fun ρ => w * (ρj - ρ) / ρ) (𝓝[>] ρc)
        (𝓝 (w * (ρj - ρc) / ρc)) :=
      (ContinuousAt.div (by fun_prop) continuousAt_id hρc.ne').continuousWithinAt
    have htend' : Tendsto (triangularSpeed vf w ρc ρj) (𝓝[>] ρc) (𝓝 vf) := by
      simpa [triangularSpeed_of_le le_rfl] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    have htend'' : Tendsto (fun ρ => w * (ρj - ρ) / ρ) (𝓝[>] ρc) (𝓝 vf) :=
      htend'.congr' (eventually_nhdsWithin_of_forall fun ρ hρ =>
        triangularSpeed_of_gt (mem_Ioi.mp hρ))
    exact tendsto_nhds_unique htend'' htend
  · intro hval
    have hleft : ContinuousWithinAt (triangularSpeed vf w ρc ρj) (Iic ρc) ρc :=
      continuousWithinAt_const.congr
        (fun ρ hρ => triangularSpeed_of_le hρ) (triangularSpeed_of_le le_rfl)
    have hright : ContinuousWithinAt (triangularSpeed vf w ρc ρj) (Ici ρc) ρc := by
      have hc : ContinuousWithinAt (fun ρ => w * (ρj - ρ) / ρ) (Ici ρc) ρc :=
        (ContinuousAt.div (by fun_prop) continuousAt_id hρc.ne').continuousWithinAt
      refine hc.congr_of_eventuallyEq ?_ (by rw [triangularSpeed_of_le le_rfl, hval])
      filter_upwards [self_mem_nhdsWithin] with ρ hρ
      rcases eq_or_lt_of_le hρ with rfl | hlt
      · rw [triangularSpeed_of_le le_rfl, hval]
      · exact triangularSpeed_of_gt hlt
    exact continuousAt_of_Iic_Ici hleft hright

/-- Continuity of the triangular speed-density curve on `[0, ρj]` under
`vf * ρc = w * (ρj - ρc)`. -/
theorem continuousOn_triangularSpeed {vf w ρc ρj : ℝ}
    (hρc : 0 < ρc) (hmatch : vf * ρc = w * (ρj - ρc)) :
    ContinuousOn (triangularSpeed vf w ρc ρj) (Icc 0 ρj) := by
  intro ρ _
  rcases lt_trichotomy ρ ρc with hlt | rfl | hgt
  · have hmem : Iio ρc ∈ 𝓝 ρ := Iio_mem_nhds hlt
    exact ((continuousAt_const (y := vf)).congr_of_eventuallyEq
      (Eventually.mono hmem fun x hx =>
        triangularSpeed_of_le (le_of_lt (mem_Iio.mp hx)))).continuousWithinAt
  · exact ((continuousAt_triangularSpeed_iff hρc).mpr hmatch).continuousWithinAt
  · have hmem : Ioi ρc ∈ 𝓝 ρ := Ioi_mem_nhds hgt
    have hρ0 : ρ ≠ 0 := (hρc.trans hgt).ne'
    have hc : ContinuousAt (fun x => w * (ρj - x) / x) ρ :=
      ContinuousAt.div (by fun_prop) continuousAt_id hρ0
    exact (hc.congr_of_eventuallyEq
      (Eventually.mono hmem fun x hx =>
        triangularSpeed_of_gt (mem_Ioi.mp hx))).continuousWithinAt
/-- Monotone non-increase of the triangular speed-density curve on `[0, ρj]`. -/
theorem antitoneOn_triangularSpeed {vf w ρc ρj : ℝ}
    (hρc : 0 < ρc) (hρj : ρc ≤ ρj) (hw : 0 ≤ w)
    (hmatch : vf * ρc = w * (ρj - ρc)) :
    AntitoneOn (triangularSpeed vf w ρc ρj) (Icc 0 ρj) := by
  intro x _ y _ hxy
  have hwρj : 0 ≤ w * ρj := mul_nonneg hw (hρc.le.trans hρj)
  have hcongested : ∀ {u v : ℝ}, ρc ≤ u → u ≤ v → w * (ρj - v) / v ≤ w * (ρj - u) / u := by
    intro u v hu huv
    have hu0 : 0 < u := hρc.trans_le hu
    have hv0 : 0 < v := hu0.trans_le huv
    rw [div_le_div_iff₀ hv0 hu0]
    nlinarith [mul_nonneg hwρj (sub_nonneg.mpr huv)]
  rcases le_or_gt x ρc with hxle | hxgt <;> rcases le_or_gt y ρc with hyle | hygt
  · rw [triangularSpeed_of_le hyle, triangularSpeed_of_le hxle]
  · rw [triangularSpeed_of_gt hygt, triangularSpeed_of_le hxle]
    have hvf_eq : vf = w * (ρj - ρc) / ρc := (eq_div_iff hρc.ne').mpr hmatch
    rw [hvf_eq]; exact hcongested le_rfl hygt.le
  · exact absurd (hxy.trans hyle) (not_le.mpr hxgt)
  · rw [triangularSpeed_of_gt hygt, triangularSpeed_of_gt hxgt]; exact hcongested hxgt.le hxy
lemma networkFlow_triangularSpeed_of_le {vf w ρc ρj ρ : ℝ} (h : ρ ≤ ρc) :
    networkFlow (triangularSpeed vf w ρc ρj) ρ = vf * ρ := by
  rw [networkFlow_apply, triangularSpeed_of_le h, mul_comm]
lemma networkFlow_triangularSpeed_of_gt {vf w ρc ρj ρ : ℝ} (hρc : 0 ≤ ρc) (h : ρc < ρ) :
    networkFlow (triangularSpeed vf w ρc ρj) ρ = w * (ρj - ρ) := by
  have hρ0 : ρ ≠ 0 := (hρc.trans_lt h).ne'
  rw [networkFlow_apply, triangularSpeed_of_gt h, mul_div_cancel₀ _ hρ0]
/-- Representation of the triangular NFD flow as `min (vf * ρ) (w * (ρj - ρ))`. -/
theorem networkFlow_triangularSpeed_eq_min {vf w ρc ρj ρ : ℝ}
    (hρc : 0 ≤ ρc) (hvf : 0 ≤ vf) (hw : 0 ≤ w)
    (hmatch : vf * ρc = w * (ρj - ρc)) :
    networkFlow (triangularSpeed vf w ρc ρj) ρ = min (vf * ρ) (w * (ρj - ρ)) := by
  rcases le_or_gt ρ ρc with hle | hgt
  · rw [networkFlow_triangularSpeed_of_le hle, min_eq_left]; nlinarith
  · rw [networkFlow_triangularSpeed_of_gt hρc hgt, min_eq_right]; nlinarith
/-- Concavity of the triangular NFD flow-density curve on `[0, ρj]`. -/
theorem concaveOn_networkFlow_triangularSpeed {vf w ρc ρj : ℝ}
    (hρc : 0 ≤ ρc) (hvf : 0 ≤ vf) (hw : 0 ≤ w) (hmatch : vf * ρc = w * (ρj - ρc)) :
    ConcaveOn ℝ (Icc 0 ρj) (networkFlow (triangularSpeed vf w ρc ρj)) := by
  have hcon : ConcaveOn ℝ (Icc 0 ρj) (fun ρ => min (vf * ρ) (w * (ρj - ρ))) := by
    refine concaveOn_min (by simpa using concaveOn_affine vf 0 (convex_Icc 0 ρj)) ?_
    have hlin : (fun ρ : ℝ => w * (ρj - ρ)) = fun ρ => (-w) * ρ + w * ρj := by ext ρ; ring
    rw [hlin]; exact concaveOn_affine (-w) (w * ρj) (convex_Icc 0 ρj)
  exact hcon.congr fun _ _ => (networkFlow_triangularSpeed_eq_min hρc hvf hw hmatch).symm
lemma networkFlow_triangularSpeed_at_crit (vf w ρc ρj : ℝ) :
    networkFlow (triangularSpeed vf w ρc ρj) ρc = vf * ρc :=
  networkFlow_triangularSpeed_of_le le_rfl
/-- Upper bound `Q(ρ) ≤ vf * ρc` on the triangular NFD flow-density curve. -/
theorem networkFlow_triangularSpeed_le_max {vf w ρc ρj ρ : ℝ}
    (hρc : 0 ≤ ρc) (hvf : 0 ≤ vf) (hw : 0 ≤ w)
    (hmatch : vf * ρc = w * (ρj - ρc)) :
    networkFlow (triangularSpeed vf w ρc ρj) ρ ≤ vf * ρc := by
  rw [networkFlow_triangularSpeed_eq_min hρc hvf hw hmatch]
  rcases le_or_gt ρ ρc with hle | hgt
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left hle hvf)
  · calc
      min (vf * ρ) (w * (ρj - ρ)) ≤ w * (ρj - ρ) := min_le_right _ _
      _ ≤ w * (ρj - ρc) := mul_le_mul_of_nonneg_left (sub_le_sub_left hgt.le ρj) hw
      _ = vf * ρc := hmatch.symm
/-- Global maximum of the triangular NFD flow-density curve at critical density `ρc`. -/
theorem isMaxOn_networkFlow_triangularSpeed {vf w ρc ρj : ℝ}
    (hρc : 0 ≤ ρc) (hvf : 0 ≤ vf) (hw : 0 ≤ w) (hmatch : vf * ρc = w * (ρj - ρc)) :
    IsMaxOn (networkFlow (triangularSpeed vf w ρc ρj)) (Icc 0 ρj) ρc := by
  intro ρ _; rw [mem_ofPred_eq, networkFlow_triangularSpeed_at_crit]
  exact networkFlow_triangularSpeed_le_max hρc hvf hw hmatch
/-- Trapezoidal MFD speed-density function with free-flow speed `vf`, capacity flow `qmax`,
wave speed `w`, lower and upper critical densities `ρ1 ≤ ρ2`, and jam density `ρj`. -/
noncomputable def trapezoidalSpeed (vf qmax w ρ1 ρ2 ρj ρ : ℝ) : ℝ :=
  if ρ ≤ ρ1 then vf else if ρ < ρ2 then qmax / ρ else w * (ρj - ρ) / ρ
lemma trapezoidalSpeed_def (vf qmax w ρ1 ρ2 ρj ρ : ℝ) :
    trapezoidalSpeed vf qmax w ρ1 ρ2 ρj ρ =
      if ρ ≤ ρ1 then vf else if ρ < ρ2 then qmax / ρ else w * (ρj - ρ) / ρ := rfl
@[simp, grind =] lemma trapezoidalSpeed_apply (vf qmax w ρ1 ρ2 ρj ρ : ℝ) :
    trapezoidalSpeed vf qmax w ρ1 ρ2 ρj ρ =
      if ρ ≤ ρ1 then vf else if ρ < ρ2 then qmax / ρ else w * (ρj - ρ) / ρ := rfl
lemma trapezoidalSpeed_eq_triangularSpeed {vf w ρc ρj ρ : ℝ} :
    trapezoidalSpeed vf (vf * ρc) w ρc ρc ρj ρ = triangularSpeed vf w ρc ρj ρ := by
  simp only [trapezoidalSpeed, triangularSpeed]
  split_ifs with h1 h2
  · rfl
  · exact absurd h2 (not_lt.mpr (le_of_not_ge h1))
  · rfl
lemma trapezoidalSpeed_zero {vf qmax w ρ1 ρ2 ρj : ℝ} (hρ1 : 0 ≤ ρ1) :
    trapezoidalSpeed vf qmax w ρ1 ρ2 ρj 0 = vf := by simp [trapezoidalSpeed, hρ1]
lemma trapezoidalSpeed_jam {vf qmax w ρ1 ρ2 ρj : ℝ}
    (hρ1 : ρ1 < ρj) (hρ2 : ρ2 ≤ ρj) : trapezoidalSpeed vf qmax w ρ1 ρ2 ρj ρj = 0 := by
  simp [trapezoidalSpeed, not_le.mpr hρ1, not_lt.mpr hρ2]
lemma trapezoidalSpeed_nonneg {vf qmax w ρ1 ρ2 ρj ρ : ℝ}
    (hvf : 0 ≤ vf) (hq : 0 ≤ qmax) (hw : 0 ≤ w) (hρ0 : 0 ≤ ρ) (hρj : ρ ≤ ρj) :
    0 ≤ trapezoidalSpeed vf qmax w ρ1 ρ2 ρj ρ := by
  rw [trapezoidalSpeed_apply]; split_ifs
  · exact hvf
  · exact div_nonneg hq hρ0
  · exact div_nonneg (mul_nonneg hw (sub_nonneg.mpr hρj)) hρ0
/-- Representation of the trapezoidal NFD flow as `min (vf * ρ) (min qmax (w * (ρj - ρ)))`. -/
theorem networkFlow_trapezoidalSpeed_eq_min {vf qmax w ρ1 ρ2 ρj ρ : ℝ}
    (hρ1 : 0 ≤ ρ1) (hρ12 : ρ1 ≤ ρ2) (hvf : 0 ≤ vf) (hw : 0 ≤ w)
    (hmatch1 : vf * ρ1 = qmax) (hmatch2 : w * (ρj - ρ2) = qmax) :
    networkFlow (trapezoidalSpeed vf qmax w ρ1 ρ2 ρj) ρ =
      min (vf * ρ) (min qmax (w * (ρj - ρ))) := by
  rw [networkFlow_apply, trapezoidalSpeed_apply]; split_ifs with h1 h2
  · rw [mul_comm]
    have hq1 : vf * ρ ≤ qmax := (mul_le_mul_of_nonneg_left h1 hvf).trans_eq hmatch1
    have hq2 : vf * ρ ≤ w * (ρj - ρ) := hq1.trans (hmatch2.symm.trans_le
      (mul_le_mul_of_nonneg_left (sub_le_sub_left (h1.trans hρ12) ρj) hw))
    exact (min_eq_left (le_min hq1 hq2)).symm
  · have hρ0 : ρ ≠ 0 := (hρ1.trans_lt (not_le.mp h1)).ne'
    rw [mul_div_cancel₀ _ hρ0]
    have hq1 : qmax ≤ vf * ρ :=
      hmatch1.symm.trans_le (mul_le_mul_of_nonneg_left (not_le.mp h1).le hvf)
    have hq2 : qmax ≤ w * (ρj - ρ) :=
      hmatch2.symm.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_left h2.le ρj) hw)
    rw [min_eq_left hq2, min_eq_right hq1]
  · have hρ0 : ρ ≠ 0 := (hρ1.trans_lt (not_le.mp h1)).ne'
    rw [mul_div_cancel₀ _ hρ0]; have hle2 : ρ2 ≤ ρ := not_lt.mp h2
    have hq2 : w * (ρj - ρ) ≤ qmax :=
      (mul_le_mul_of_nonneg_left (sub_le_sub_left hle2 ρj) hw).trans_eq hmatch2
    have hq1 : w * (ρj - ρ) ≤ vf * ρ :=
      hq2.trans (hmatch1.symm.trans_le (mul_le_mul_of_nonneg_left (hρ12.trans hle2) hvf))
    rw [min_eq_right hq2, min_eq_right hq1]
/-- Concavity of the trapezoidal NFD flow-density curve on `[0, ρj]`. -/
theorem concaveOn_networkFlow_trapezoidalSpeed {vf qmax w ρ1 ρ2 ρj : ℝ}
    (hρ1 : 0 ≤ ρ1) (hρ12 : ρ1 ≤ ρ2) (hvf : 0 ≤ vf) (hw : 0 ≤ w)
    (hmatch1 : vf * ρ1 = qmax) (hmatch2 : w * (ρj - ρ2) = qmax) :
    ConcaveOn ℝ (Icc 0 ρj) (networkFlow (trapezoidalSpeed vf qmax w ρ1 ρ2 ρj)) := by
  have hcon : ConcaveOn ℝ (Icc 0 ρj) (fun ρ => min (vf * ρ) (min qmax (w * (ρj - ρ)))) := by
    refine concaveOn_min (by simpa using concaveOn_affine vf 0 (convex_Icc 0 ρj)) ?_
    refine concaveOn_min (concaveOn_const qmax (convex_Icc 0 ρj)) ?_
    have hlin : (fun ρ : ℝ => w * (ρj - ρ)) = fun ρ => (-w) * ρ + w * ρj := by ext ρ; ring
    rw [hlin]; exact concaveOn_affine (-w) (w * ρj) (convex_Icc 0 ρj)
  exact hcon.congr fun _ _ =>
    (networkFlow_trapezoidalSpeed_eq_min hρ1 hρ12 hvf hw hmatch1 hmatch2).symm
private lemma continuousAt_trapezoidalSpeed_left {vf qmax w ρ1 ρ2 ρj : ℝ}
    (hρ1 : 0 < ρ1) (h12 : ρ1 < ρ2) (hmatch1 : vf * ρ1 = qmax) :
    ContinuousAt (trapezoidalSpeed vf qmax w ρ1 ρ2 ρj) ρ1 := by
  have hleft : ContinuousWithinAt (trapezoidalSpeed vf qmax w ρ1 ρ2 ρj) (Iic ρ1) ρ1 :=
    (continuousWithinAt_const (b := vf)).congr
      (fun x hx => by rw [trapezoidalSpeed_apply]; split_ifs <;> linarith [mem_Iic.mp hx])
      (by rw [trapezoidalSpeed_apply]; split_ifs <;> linarith)
  have hright : ContinuousWithinAt (trapezoidalSpeed vf qmax w ρ1 ρ2 ρj) (Ici ρ1) ρ1 := by
    have hc : ContinuousWithinAt (fun x => qmax / x) (Ici ρ1) ρ1 :=
      (ContinuousAt.div continuousAt_const continuousAt_id hρ1.ne').continuousWithinAt
    have hmem : Iio ρ2 ∈ 𝓝[Ici ρ1] ρ1 := nhdsWithin_le_nhds (Iio_mem_nhds h12)
    refine hc.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, hmem] with x hx1 hx2
      rw [trapezoidalSpeed_apply]
      rcases eq_or_lt_of_le (mem_Ici.mp hx1) with rfl | hgt
      · simp [← hmatch1, mul_div_cancel_right₀ _ hρ1.ne']
      · split_ifs <;> linarith [mem_Iio.mp hx2]
    · rw [trapezoidalSpeed_apply]; simp [← hmatch1, mul_div_cancel_right₀ _ hρ1.ne']
  exact continuousAt_of_Iic_Ici hleft hright
private lemma continuousAt_trapezoidalSpeed_right {vf qmax w ρ1 ρ2 ρj : ℝ}
    (hρ1 : 0 < ρ1) (h12 : ρ1 < ρ2) (hmatch2 : w * (ρj - ρ2) = qmax) :
    ContinuousAt (trapezoidalSpeed vf qmax w ρ1 ρ2 ρj) ρ2 := by
  have hρ20 : ρ2 ≠ 0 := (hρ1.trans h12).ne'
  have hleft : ContinuousWithinAt (trapezoidalSpeed vf qmax w ρ1 ρ2 ρj) (Iic ρ2) ρ2 := by
    have hc : ContinuousWithinAt (fun x => qmax / x) (Iic ρ2) ρ2 :=
      (ContinuousAt.div continuousAt_const continuousAt_id hρ20).continuousWithinAt
    have hmem : Ioi ρ1 ∈ 𝓝[Iic ρ2] ρ2 := nhdsWithin_le_nhds (Ioi_mem_nhds h12)
    refine hc.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin, hmem] with x hx1 hx2
      rw [trapezoidalSpeed_apply]
      rcases eq_or_lt_of_le (mem_Iic.mp hx1) with rfl | hlt
      · split_ifs
        · linarith
        · linarith
        · rw [hmatch2]
      · split_ifs <;> linarith [mem_Ioi.mp hx2]
    · rw [trapezoidalSpeed_apply]; split_ifs <;> first | linarith | rw [hmatch2]
  have hright : ContinuousWithinAt (trapezoidalSpeed vf qmax w ρ1 ρ2 ρj) (Ici ρ2) ρ2 := by
    have hc : ContinuousWithinAt (fun x => w * (ρj - x) / x) (Ici ρ2) ρ2 :=
      (ContinuousAt.div (by fun_prop) continuousAt_id hρ20).continuousWithinAt
    refine hc.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx
      rw [trapezoidalSpeed_apply]; split_ifs <;> linarith [mem_Ici.mp hx]
    · rw [trapezoidalSpeed_apply]; split_ifs <;> linarith
  exact continuousAt_of_Iic_Ici hleft hright
/-- Continuity of the trapezoidal speed-density curve on `[0, ρj]` under matching conditions. -/
theorem continuousOn_trapezoidalSpeed {vf qmax w ρ1 ρ2 ρj : ℝ}
    (hρ1 : 0 < ρ1) (hρ12 : ρ1 ≤ ρ2)
    (hmatch1 : vf * ρ1 = qmax) (hmatch2 : w * (ρj - ρ2) = qmax) :
    ContinuousOn (trapezoidalSpeed vf qmax w ρ1 ρ2 ρj) (Icc 0 ρj) := by
  rcases eq_or_lt_of_le hρ12 with rfl | h12
  · rw [← hmatch1] at hmatch2 ⊢
    have htri := continuousOn_triangularSpeed (vf := vf) (w := w) (ρj := ρj) hρ1 hmatch2.symm
    exact htri.congr fun ρ _ => trapezoidalSpeed_eq_triangularSpeed
  · intro ρ _
    rcases lt_trichotomy ρ ρ1 with hlt1 | rfl | hgt1
    · have hmem : Iio ρ1 ∈ 𝓝 ρ := Iio_mem_nhds hlt1
      exact ((continuousAt_const (y := vf)).congr_of_eventuallyEq
        (Eventually.mono hmem fun x hx => by
          rw [trapezoidalSpeed_apply]; split_ifs <;> linarith [mem_Iio.mp hx])).continuousWithinAt
    · exact (continuousAt_trapezoidalSpeed_left hρ1 h12 hmatch1).continuousWithinAt
    · rcases lt_trichotomy ρ ρ2 with hlt2 | rfl | hgt2
      · have hmem : Ioo ρ1 ρ2 ∈ 𝓝 ρ := Ioo_mem_nhds hgt1 hlt2
        have hρ0 : ρ ≠ 0 := (hρ1.trans hgt1).ne'
        have hc : ContinuousAt (fun x => qmax / x) ρ :=
          ContinuousAt.div continuousAt_const continuousAt_id hρ0
        exact (hc.congr_of_eventuallyEq (Eventually.mono hmem fun x hx => by
          rw [trapezoidalSpeed_apply]; split_ifs <;> linarith [hx.1, hx.2])).continuousWithinAt
      · exact (continuousAt_trapezoidalSpeed_right hρ1 h12 hmatch2).continuousWithinAt
      · have hmem : Ioi ρ2 ∈ 𝓝 ρ := Ioi_mem_nhds hgt2
        have hρ0 : ρ ≠ 0 := (hρ1.trans (lt_trans h12 hgt2)).ne'
        have hc : ContinuousAt (fun x => w * (ρj - x) / x) ρ :=
          ContinuousAt.div (by fun_prop) continuousAt_id hρ0
        exact (hc.congr_of_eventuallyEq (Eventually.mono hmem fun x hx => by
          rw [trapezoidalSpeed_apply]; split_ifs <;> linarith [mem_Ioi.mp hx])).continuousWithinAt
/-- Monotone non-increase of the trapezoidal speed-density curve on `[0, ρj]`. -/
theorem antitoneOn_trapezoidalSpeed {vf qmax w ρ1 ρ2 ρj : ℝ}
    (hρ1 : 0 < ρ1) (hρ12 : ρ1 ≤ ρ2) (hρ2j : ρ2 ≤ ρj)
    (hvf : 0 ≤ vf) (hq : 0 ≤ qmax) (hw : 0 ≤ w)
    (hmatch1 : vf * ρ1 = qmax) (hmatch2 : w * (ρj - ρ2) = qmax) :
    AntitoneOn (trapezoidalSpeed vf qmax w ρ1 ρ2 ρj) (Icc 0 ρj) := by
  intro x _ y _ hxy
  have hq_le : ∀ {z : ℝ}, ρ1 < z → qmax / z ≤ vf := fun {z} hz =>
    (div_le_iff₀ (hρ1.trans hz)).mpr (hmatch1.symm.trans_le (mul_le_mul_of_nonneg_left hz.le hvf))
  have hw_le_q : ∀ {z : ℝ}, ρ2 ≤ z → w * (ρj - z) / z ≤ qmax / z := fun {z} hz =>
    div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (sub_le_sub_left hz ρj) hw).trans_eq hmatch2)
      (hρ1.le.trans (hρ12.trans hz))
  have hw_anti : ∀ {u v : ℝ}, ρ2 ≤ u → u ≤ v → w * (ρj - v) / v ≤ w * (ρj - u) / u := by
    intro u v hu huv
    have hu0 : 0 < u := hρ1.trans_le (hρ12.trans hu); have hv0 : 0 < v := hu0.trans_le huv
    have hwρj : 0 ≤ w * ρj := mul_nonneg hw (hρ1.le.trans (hρ12.trans hρ2j))
    rw [div_le_div_iff₀ hv0 hu0]; nlinarith [mul_nonneg hwρj (sub_nonneg.mpr huv)]
  rcases le_or_gt x ρ1 with hx1 | hx1 <;> rcases le_or_gt y ρ1 with hy1 | hy1
  · simp [trapezoidalSpeed, hx1, hy1]
  · rcases lt_or_ge y ρ2 with hy2 | hy2
    · simp only [trapezoidalSpeed, hx1, ite_true, not_le.mpr hy1, hy2, ite_false]; exact hq_le hy1
    · simp only [trapezoidalSpeed, hx1, ite_true, not_le.mpr hy1, not_lt.mpr hy2, ite_false]
      exact (hw_le_q hy2).trans (hq_le hy1)
  · exact absurd (hxy.trans hy1) (not_le.mpr hx1)
  · rcases lt_or_ge x ρ2 with hx2 | hx2 <;> rcases lt_or_ge y ρ2 with hy2 | hy2
    · simp only [trapezoidalSpeed, not_le.mpr hx1, not_le.mpr hy1, hx2, hy2, ite_false, ite_true]
      exact div_le_div_of_nonneg_left hq (hρ1.trans hx1) hxy
    · simp only [trapezoidalSpeed, not_le.mpr hx1, not_le.mpr hy1, hx2, not_lt.mpr hy2,
        ite_false, ite_true]
      exact (hw_le_q hy2).trans (div_le_div_of_nonneg_left hq (hρ1.trans hx1) hxy)
    · exact absurd (hxy.trans_lt hy2) (not_lt.mpr hx2)
    · simp only [trapezoidalSpeed, not_le.mpr hx1, not_le.mpr hy1, not_lt.mpr hx2,
        not_lt.mpr hy2, ite_false]
      exact hw_anti hx2 hxy
lemma networkFlow_trapezoidalSpeed_eq_max_on {vf qmax w ρ1 ρ2 ρj ρ : ℝ}
    (hρ1 : 0 < ρ1) (hmatch1 : vf * ρ1 = qmax) (hmatch2 : w * (ρj - ρ2) = qmax)
    (hmem : ρ ∈ Icc ρ1 ρ2) :
    networkFlow (trapezoidalSpeed vf qmax w ρ1 ρ2 ρj) ρ = qmax := by
  have hρ0 : 0 < ρ := hρ1.trans_le hmem.1
  rw [networkFlow_apply, trapezoidalSpeed_apply]
  rcases eq_or_lt_of_le hmem.1 with rfl | hgt1
  · simp [mul_comm, hmatch1]
  · simp only [not_le.mpr hgt1, ite_false]
    rcases eq_or_lt_of_le hmem.2 with rfl | hlt2
    · simp [mul_div_cancel₀ _ hρ0.ne', hmatch2]
    · simp [hlt2, mul_div_cancel₀ _ hρ0.ne']
/-- Upper bound `Q(ρ) ≤ qmax` on the trapezoidal NFD flow-density curve. -/
theorem networkFlow_trapezoidalSpeed_le_max {vf qmax w ρ1 ρ2 ρj ρ : ℝ}
    (hρ1 : 0 ≤ ρ1) (hρ12 : ρ1 ≤ ρ2) (hvf : 0 ≤ vf) (hw : 0 ≤ w)
    (hmatch1 : vf * ρ1 = qmax) (hmatch2 : w * (ρj - ρ2) = qmax) :
    networkFlow (trapezoidalSpeed vf qmax w ρ1 ρ2 ρj) ρ ≤ qmax := by
  rw [networkFlow_trapezoidalSpeed_eq_min hρ1 hρ12 hvf hw hmatch1 hmatch2]
  exact (min_le_right _ _).trans (min_le_left _ _)
/-- Global maximum of the trapezoidal NFD flow-density curve on the plateau `[ρ1, ρ2]`. -/
theorem isMaxOn_networkFlow_trapezoidalSpeed {vf qmax w ρ1 ρ2 ρj ρ : ℝ}
    (hρ1 : 0 < ρ1) (hρ12 : ρ1 ≤ ρ2) (hvf : 0 ≤ vf) (hw : 0 ≤ w)
    (hmatch1 : vf * ρ1 = qmax) (hmatch2 : w * (ρj - ρ2) = qmax)
    (hmem : ρ ∈ Icc ρ1 ρ2) :
    IsMaxOn (networkFlow (trapezoidalSpeed vf qmax w ρ1 ρ2 ρj)) (Icc 0 ρj) ρ := by
  intro x _; rw [mem_ofPred_eq, networkFlow_trapezoidalSpeed_eq_max_on hρ1 hmatch1 hmatch2 hmem]
  exact networkFlow_trapezoidalSpeed_le_max hρ1.le hρ12 hvf hw hmatch1 hmatch2
/-- Regular structural speed-density relationship:
`V` is `C¹`, nonnegative, antitone on `[0, ρj]`, strictly decreasing on `[ρc, ρj]`, satisfies
boundary values `V 0 = vf` and `V ρj = 0`, and induces a concave NFD `Q(ρ) = ρ · V(ρ)`. -/
@[mk_iff]
structure IsRegularSpeedDensity (V : ℝ → ℝ) (vf ρc ρj : ℝ) : Prop where
  /-- Nonnegativity of critical density `ρc`. -/ critical_nonneg : 0 ≤ ρc
  /-- Critical density lies strictly below jam density `ρj`. -/ critical_lt_jam : ρc < ρj
  /-- Strict positivity of free-flow speed `vf`. -/ vf_pos : 0 < vf
  /-- Zero-density boundary value `V 0 = vf`. -/ at_zero : V 0 = vf
  /-- Jam-density boundary value `V ρj = 0`. -/ at_jam : V ρj = 0
  /-- Nonnegativity of speed on `[0, ρj]`. -/ nonneg : ∀ ρ ∈ Icc 0 ρj, 0 ≤ V ρ
  /-- Continuous differentiability of `V` on `[0, ρj]`. -/ contDiffOn : ContDiffOn ℝ 1 V (Icc 0 ρj)
  /-- Non-increase of `V` across `[0, ρj]`. -/ antitoneOn : AntitoneOn V (Icc 0 ρj)
  /-- Strict decrease of `V` on congested densities `[ρc, ρj]`. -/
  strictAntiOn : StrictAntiOn V (Icc ρc ρj)
  /-- Concavity of the induced NFD flow `ρ ↦ ρ V(ρ)` on `[0, ρj]`. -/
  concaveOn_flow : ConcaveOn ℝ (Icc 0 ρj) (networkFlow V)
lemma IsRegularSpeedDensity.jam_pos {V : ℝ → ℝ} {vf ρc ρj : ℝ}
    (hV : IsRegularSpeedDensity V vf ρc ρj) : 0 < ρj :=
  lt_of_le_of_lt hV.critical_nonneg hV.critical_lt_jam
lemma IsRegularSpeedDensity.continuousOn {V : ℝ → ℝ} {vf ρc ρj : ℝ}
    (hV : IsRegularSpeedDensity V vf ρc ρj) : ContinuousOn V (Icc 0 ρj) :=
  hV.contDiffOn.continuousOn
lemma IsRegularSpeedDensity.le_vf {V : ℝ → ℝ} {vf ρc ρj ρ : ℝ}
    (hV : IsRegularSpeedDensity V vf ρc ρj) (hρ : ρ ∈ Icc 0 ρj) : V ρ ≤ vf := by
  rw [← hV.at_zero]; exact hV.antitoneOn ⟨le_rfl, hV.jam_pos.le⟩ hρ hρ.1
lemma IsRegularSpeedDensity.pos_of_lt_jam {V : ℝ → ℝ} {vf ρc ρj ρ : ℝ}
    (hV : IsRegularSpeedDensity V vf ρc ρj) (hρ0 : 0 ≤ ρ) (hρj : ρ < ρj) : 0 < V ρ := by
  rcases le_or_gt ρ ρc with hle | hgt
  · have hc_lt : V ρj < V ρc :=
      hV.strictAntiOn ⟨le_rfl, hV.critical_lt_jam.le⟩ ⟨hV.critical_lt_jam.le, le_rfl⟩
        hV.critical_lt_jam
    have hle_c : V ρc ≤ V ρ :=
      hV.antitoneOn ⟨hρ0, hρj.le⟩ ⟨hV.critical_nonneg, hV.critical_lt_jam.le⟩ hle
    rw [hV.at_jam] at hc_lt; exact hc_lt.trans_le hle_c
  · have hlt : V ρj < V ρ := hV.strictAntiOn ⟨hgt.le, hρj.le⟩ ⟨hV.critical_lt_jam.le, le_rfl⟩ hρj
    rwa [hV.at_jam] at hlt
/-- Greenshields linear speed-density function $V(\rho) = v_f (1 - \rho / \rho_j)$. -/
noncomputable def greenshieldsSpeed (vf ρj ρ : ℝ) : ℝ := vf * (1 - ρ / ρj)
lemma greenshieldsSpeed_def (vf ρj ρ : ℝ) :
    greenshieldsSpeed vf ρj ρ = vf * (1 - ρ / ρj) := rfl
@[simp, grind =] lemma greenshieldsSpeed_apply (vf ρj ρ : ℝ) :
    greenshieldsSpeed vf ρj ρ = vf * (1 - ρ / ρj) := rfl
/-- Strict concavity of the Greenshields quadratic NFD flow-density curve on `[0, ρj]`. -/
theorem strictConcaveOn_networkFlow_greenshields {vf ρj : ℝ}
    (hvf : 0 < vf) (hρj : 0 < ρj) :
    StrictConcaveOn ℝ (Icc 0 ρj) (networkFlow (greenshieldsSpeed vf ρj)) := by
  refine ⟨convex_Icc 0 ρj, fun x _ y _ hxy a b ha hb hab => ?_⟩
  simp only [smul_eq_mul, networkFlow_apply, greenshieldsSpeed_apply]
  have hdiff :
      (a * x + b * y) * (vf * (1 - (a * x + b * y) / ρj)) -
        (a * (x * (vf * (1 - x / ρj))) + b * (y * (vf * (1 - y / ρj)))) =
      (vf / ρj) * a * b * (x - y) ^ 2 := by
    have hρj0 : ρj ≠ 0 := hρj.ne'; have h1 : b = 1 - a := by linarith
    subst h1; field_simp; ring
  have hsub : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hpos : 0 < (vf / ρj) * a * b * (x - y) ^ 2 := by positivity
  linarith
/-- Greenshields speed-density law satisfies `IsRegularSpeedDensity` on `[0, ρj]` with `ρc = 0`. -/
theorem isRegularSpeedDensity_greenshields {vf ρj : ℝ} (hvf : 0 < vf) (hρj : 0 < ρj) :
    IsRegularSpeedDensity (greenshieldsSpeed vf ρj) vf 0 ρj := by
  refine
    { critical_nonneg := le_rfl
      critical_lt_jam := hρj
      vf_pos := hvf
      at_zero := by simp
      at_jam := by simp [div_self hρj.ne']
      nonneg := fun ρ hρ => mul_nonneg hvf.le (sub_nonneg.mpr ((div_le_one hρj).mpr hρ.2))
      contDiffOn := by
        have hc : ContDiff ℝ 1 (greenshieldsSpeed vf ρj) := by unfold greenshieldsSpeed; fun_prop
        exact hc.contDiffOn
      antitoneOn := fun x _ y _ hxy => by dsimp only [greenshieldsSpeed]; gcongr
      strictAntiOn := fun x _ y _ hxy => by dsimp only [greenshieldsSpeed]; gcongr
      concaveOn_flow := (strictConcaveOn_networkFlow_greenshields hvf hρj).concaveOn }
/-- Exact critical density for Copenhagen Zone A (urban core):
$\rho_{c,A} = 180 \cdot 11.72 / (35 + 11.72) \approx 45.14$. -/
noncomputable def copenhagenCritA : ℝ := 180 * (1172 / 100) / (35 + 1172 / 100)
/-- Calibrated triangular speed-density function $v_A(\rho)$ for Copenhagen Zone A. -/
noncomputable def copenhagenSpeedA (ρ : ℝ) : ℝ :=
  triangularSpeed 35 (1172 / 100) copenhagenCritA 180 ρ
/-- Exact critical density for Copenhagen Zone B (metropolitan motorway ring):
$\rho_{c,B} = 140 \cdot 20.91 / (85 + 20.91) \approx 27.65$. -/
noncomputable def copenhagenCritB : ℝ := 140 * (2091 / 100) / (85 + 2091 / 100)
/-- Calibrated triangular speed-density function $v_{BA}(\rho)$ for Copenhagen Zone B. -/
noncomputable def copenhagenSpeedB (ρ : ℝ) : ℝ :=
  triangularSpeed 85 (2091 / 100) copenhagenCritB 140 ρ
/-- Positivity and sub-jam bounds `0 < copenhagenCritA < 180`. -/
lemma copenhagenCritA_bounds : 0 < copenhagenCritA ∧ copenhagenCritA < 180 := by
  unfold copenhagenCritA; constructor <;> norm_num
/-- Approximation check `|copenhagenCritA - 45.14| < 0.02`. -/
lemma copenhagenCritA_approx : |copenhagenCritA - 4514 / 100| < 2 / 100 := by
  unfold copenhagenCritA; norm_num
/-- Triangular branch-matching identity for Copenhagen Zone A at `copenhagenCritA`. -/
lemma copenhagenCritA_match :
    35 * copenhagenCritA = (1172 / 100) * (180 - copenhagenCritA) := by
  unfold copenhagenCritA; norm_num
/-- Positivity and sub-jam bounds `0 < copenhagenCritB < 140`. -/
lemma copenhagenCritB_bounds : 0 < copenhagenCritB ∧ copenhagenCritB < 140 := by
  unfold copenhagenCritB; constructor <;> norm_num
/-- Approximation check `|copenhagenCritB - 27.65| < 0.01`. -/
lemma copenhagenCritB_approx : |copenhagenCritB - 2765 / 100| < 1 / 100 := by
  unfold copenhagenCritB; norm_num
/-- Triangular branch-matching identity for Copenhagen Zone B at `copenhagenCritB`. -/
lemma copenhagenCritB_match :
    85 * copenhagenCritB = (2091 / 100) * (140 - copenhagenCritB) := by
  unfold copenhagenCritB; norm_num
/-- Continuity of Copenhagen Zone A speed-density curve on `[0, 180]`. -/
theorem continuousOn_copenhagenSpeedA : ContinuousOn copenhagenSpeedA (Icc 0 180) :=
  continuousOn_triangularSpeed copenhagenCritA_bounds.1 copenhagenCritA_match
/-- Monotone non-increase of Copenhagen Zone A speed-density curve on `[0, 180]`. -/
theorem antitoneOn_copenhagenSpeedA : AntitoneOn copenhagenSpeedA (Icc 0 180) :=
  antitoneOn_triangularSpeed copenhagenCritA_bounds.1 copenhagenCritA_bounds.2.le
    (by norm_num) copenhagenCritA_match
/-- Concavity of Copenhagen Zone A NFD flow-density curve on `[0, 180]`. -/
theorem concaveOn_networkFlow_copenhagenSpeedA :
    ConcaveOn ℝ (Icc 0 180) (networkFlow copenhagenSpeedA) :=
  concaveOn_networkFlow_triangularSpeed copenhagenCritA_bounds.1.le (by norm_num) (by norm_num)
    copenhagenCritA_match
/-- Continuity of Copenhagen Zone B speed-density curve on `[0, 140]`. -/
theorem continuousOn_copenhagenSpeedB : ContinuousOn copenhagenSpeedB (Icc 0 140) :=
  continuousOn_triangularSpeed copenhagenCritB_bounds.1 copenhagenCritB_match
/-- Monotone non-increase of Copenhagen Zone B speed-density curve on `[0, 140]`. -/
theorem antitoneOn_copenhagenSpeedB : AntitoneOn copenhagenSpeedB (Icc 0 140) :=
  antitoneOn_triangularSpeed copenhagenCritB_bounds.1 copenhagenCritB_bounds.2.le
    (by norm_num) copenhagenCritB_match
/-- Concavity of Copenhagen Zone B NFD flow-density curve on `[0, 140]`. -/
theorem concaveOn_networkFlow_copenhagenSpeedB :
    ConcaveOn ℝ (Icc 0 140) (networkFlow copenhagenSpeedB) :=
  concaveOn_networkFlow_triangularSpeed copenhagenCritB_bounds.1.le (by norm_num) (by norm_num)
    copenhagenCritB_match

/-! ### 3. Generalized Bathtub Transport Conservation & Exponential Trip-Length Reduction -/

/-- Discrete-time Generalized Bathtub conservation step
$\delta(t, x + v(t)\Delta t) + f(t, x)\Delta t$. -/
def bathtubDiscreteStep (δ f : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (t Δt x : ℝ) : ℝ :=
  δ t (x + v t * Δt) + f t x * Δt

lemma bathtubDiscreteStep_def (δ f : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (t Δt x : ℝ) :
    bathtubDiscreteStep δ f v t Δt x = δ t (x + v t * Δt) + f t x * Δt := rfl

@[simp, grind =]
lemma bathtubDiscreteStep_apply (δ f : ℝ → ℝ → ℝ) (v : ℝ → ℝ) (t Δt x : ℝ) :
    bathtubDiscreteStep δ f v t Δt x = δ t (x + v t * Δt) + f t x * Δt := rfl

/-- Taking $\Delta t \to 0$ in the discrete-time Generalized Bathtub conservation step yields the
transport residual $(\partial_t \delta - V(\delta(t,0)) \partial_x \delta) - f(t,x)$. -/
theorem tendsto_bathtubDiscreteStep_sub_div {δ f : ℝ → ℝ → ℝ} {V : ℝ → ℝ} {t x dtδ dxδ : ℝ}
    (hδ : HasFDerivAt (fun p : ℝ × ℝ => δ p.1 p.2)
      (dtδ • ContinuousLinearMap.fst ℝ ℝ ℝ + dxδ • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, x)) :
    Tendsto
      (fun Δt =>
        (δ (t + Δt) x - bathtubDiscreteStep δ f (fun s => V (δ s 0)) t Δt x) / Δt)
      (𝓝[≠] 0)
      (𝓝 ((dtδ - V (δ t 0) * dxδ) - f t x)) := by
  have hc1 : HasDerivAt (fun Δt : ℝ => (t + Δt, x)) ((1 : ℝ), (0 : ℝ)) 0 := by
    change HasFDerivAtFilter (fun Δt : ℝ => (t + Δt, x)) _ _
    convert ((hasDerivAt_id' (0 : ℝ)).const_add t).prodMk (hasDerivAt_const (0 : ℝ) x)
    ext <;> simp
  have hδ' : HasFDerivAt (fun p : ℝ × ℝ => δ p.1 p.2)
      (dtδ • ContinuousLinearMap.fst ℝ ℝ ℝ + dxδ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (t + 0, x) := by simpa using hδ
  have h1 := hδ'.comp_hasDerivAt (0 : ℝ) hc1
  have hc2 : HasDerivAt (fun Δt : ℝ => (t, x + V (δ t 0) * Δt)) ((0 : ℝ), V (δ t 0)) 0 := by
    change HasFDerivAtFilter (fun Δt : ℝ => (t, x + V (δ t 0) * Δt)) _ _
    convert (hasDerivAt_const (0 : ℝ) t).prodMk
      (((hasDerivAt_id' (0 : ℝ)).const_mul (V (δ t 0))).const_add x)
    ext <;> simp
  have hδ'' : HasFDerivAt (fun p : ℝ × ℝ => δ p.1 p.2)
      (dtδ • ContinuousLinearMap.fst ℝ ℝ ℝ + dxδ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (t, x + V (δ t 0) * 0) := by simpa using hδ
  have h2 := hδ''.comp_hasDerivAt (0 : ℝ) hc2
  have h3 := (hasDerivAt_id' (0 : ℝ)).const_mul (f t x)
  have hsl := (h1.sub (h2.add h3)).tendsto_slope_zero
  have heq :
      ((dtδ • ContinuousLinearMap.fst ℝ ℝ ℝ + dxδ • ContinuousLinearMap.snd ℝ ℝ ℝ)
          ((1 : ℝ), (0 : ℝ)) -
        ((dtδ • ContinuousLinearMap.fst ℝ ℝ ℝ + dxδ • ContinuousLinearMap.snd ℝ ℝ ℝ)
            ((0 : ℝ), V (δ t 0)) +
          f t x * 1)) =
        (dtδ - V (δ t 0) * dxδ) - f t x := by
    simp only [add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
    ring
  rw [heq] at hsl
  simpa [div_eq_inv_mul, bathtubDiscreteStep] using hsl

/-- Exact first-order vanishing of the discrete bathtub step residual is equivalent to the
transport PDE $\partial_t \delta(t,x) - V(\delta(t,0)) \partial_x \delta(t,x) = f(t,x)$. -/
theorem tendsto_bathtubDiscreteStep_zero_iff {δ f : ℝ → ℝ → ℝ} {V : ℝ → ℝ} {t x dtδ dxδ : ℝ}
    (hδ : HasFDerivAt (fun p : ℝ × ℝ => δ p.1 p.2)
      (dtδ • ContinuousLinearMap.fst ℝ ℝ ℝ + dxδ • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, x)) :
    Tendsto
      (fun Δt =>
        (δ (t + Δt) x - bathtubDiscreteStep δ f (fun s => V (δ s 0)) t Δt x) / Δt)
      (𝓝[≠] 0) (𝓝 0) ↔
    dtδ - V (δ t 0) * dxδ = f t x := by
  constructor
  · intro ht0
    have heq := tendsto_nhds_unique (tendsto_bathtubDiscreteStep_sub_div hδ) ht0
    linarith
  · intro hpde
    have hlim := tendsto_bathtubDiscreteStep_sub_div (f := f) (V := V) hδ
    rwa [hpde, sub_self] at hlim

/-- Active trip tail $\delta(t, x) = n(t) \exp(-x/B)$ for negative-exponential trip lengths. -/
noncomputable def expActiveTrips (B : ℝ) (n : ℝ → ℝ) (t x : ℝ) : ℝ := n t * Real.exp (-x / B)

lemma expActiveTrips_def (B : ℝ) (n : ℝ → ℝ) (t x : ℝ) :
    expActiveTrips B n t x = n t * Real.exp (-x / B) := rfl

@[simp, grind =]
lemma expActiveTrips_apply (B : ℝ) (n : ℝ → ℝ) (t x : ℝ) :
    expActiveTrips B n t x = n t * Real.exp (-x / B) := rfl

lemma expActiveTrips_zero (B : ℝ) (n : ℝ → ℝ) (t : ℝ) :
    expActiveTrips B n t 0 = n t := by simp

/-- Cumulative exogenous inflow tail $f(t, x) = F(t) \exp(-x/B)$. -/
noncomputable def expInflowTail (B : ℝ) (F : ℝ → ℝ) (t x : ℝ) : ℝ := F t * Real.exp (-x / B)

lemma expInflowTail_def (B : ℝ) (F : ℝ → ℝ) (t x : ℝ) :
    expInflowTail B F t x = F t * Real.exp (-x / B) := rfl

@[simp, grind =]
lemma expInflowTail_apply (B : ℝ) (F : ℝ → ℝ) (t x : ℝ) :
    expInflowTail B F t x = F t * Real.exp (-x / B) := rfl

/-- Exponential-reduction outflow rate $g(n) = \frac{1}{B} \cdot n \cdot V(n)$. -/
noncomputable def bathtubExpOutflow (B : ℝ) (V : ℝ → ℝ) (n : ℝ) : ℝ := (1 / B) * n * V n

lemma bathtubExpOutflow_def (B : ℝ) (V : ℝ → ℝ) (n : ℝ) :
    bathtubExpOutflow B V n = (1 / B) * n * V n := rfl

@[simp, grind =]
lemma bathtubExpOutflow_apply (B : ℝ) (V : ℝ → ℝ) (n : ℝ) :
    bathtubExpOutflow B V n = (1 / B) * n * V n := rfl

lemma hasDerivAt_expActiveTrips_space (B : ℝ) (n : ℝ → ℝ) (t x : ℝ) :
    HasDerivAt (fun y => expActiveTrips B n t y)
      (-(1 / B) * n t * Real.exp (-x / B)) x := by
  have hlin : HasDerivAt (fun y : ℝ => -y / B) (-(1 / B)) x := by
    have h : (fun y : ℝ => -y / B) = fun y => (-(1 / B)) * y := by ext y; ring
    rw [h]
    simpa using (hasDerivAt_id x).const_mul (-(1 / B))
  have hexp : HasDerivAt (fun y => Real.exp (-y / B)) (-(1 / B) * Real.exp (-x / B)) x :=
    (hlin.exp).congr_deriv (by ring)
  exact (hexp.const_mul (n t)).congr_deriv (by ring)

lemma expActiveTrips_hazard_at_zero {B : ℝ} {n : ℝ → ℝ} {t : ℝ} (hn : n t ≠ 0) :
    -(deriv (fun y => expActiveTrips B n t y) 0) / expActiveTrips B n t 0 = 1 / B := by
  rw [(hasDerivAt_expActiveTrips_space B n t 0).deriv, expActiveTrips_zero]
  simp only [neg_zero, zero_div, Real.exp_zero, mul_one, neg_mul, neg_neg]
  field_simp

lemma hasFDerivAt_expActiveTrips {B : ℝ} {n : ℝ → ℝ} {t x n' : ℝ}
    (hn : HasDerivAt n n' t) :
    HasFDerivAt (fun p : ℝ × ℝ => expActiveTrips B n p.1 p.2)
      ((n' * Real.exp (-x / B)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (-(1 / B) * n t * Real.exp (-x / B)) • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (t, x) := by
  have h1 : HasFDerivAt (fun p : ℝ × ℝ => n p.1)
      (n' • ContinuousLinearMap.fst ℝ ℝ ℝ) (t, x) := by
    refine (hn.hasFDerivAt.comp (t, x) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    simp [smul_eq_mul, mul_comm]
  have hlin : HasFDerivAt (fun p : ℝ × ℝ => -p.2 / B)
      ((-(1 / B)) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, x) := by
    have h : (fun p : ℝ × ℝ => -p.2 / B) =
        ((-(1 / B)) • ContinuousLinearMap.snd ℝ ℝ ℝ : ℝ × ℝ →L[ℝ] ℝ) := by
      apply funext
      rintro ⟨u, v⟩
      simp [div_eq_mul_inv, mul_comm]
    rw [h]
    exact ContinuousLinearMap.hasFDerivAt _
  have h2 : HasFDerivAt (fun p : ℝ × ℝ => Real.exp (-p.2 / B))
      ((Real.exp (-x / B) * (-(1 / B))) • ContinuousLinearMap.snd ℝ ℝ ℝ) (t, x) := by
    simpa [smul_smul] using hlin.exp
  have hprod := h1.mul h2
  refine hprod.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨u, v⟩
  simp only [ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    add_apply, smul_apply, smul_eq_mul]
  ring

/-- Under negative-exponential remaining trip-length tails $\delta(t, x) = n(t) \exp(-x/B)$ and
$f(t, x) = F(t) \exp(-x/B)$, the Generalized Bathtub transport PDE holds on $[0, \infty)$ if and
only if $n(t)$ satisfies the scalar bathtub ODE $\dot{n}(t) = F(t) - \frac{1}{B} n(t) V(n(t))$. -/
theorem expActiveTrips_transport_pde_iff {B : ℝ} {n F : ℝ → ℝ} {V : ℝ → ℝ} {t n' : ℝ} :
    (∀ x : ℝ, 0 ≤ x →
      n' * Real.exp (-x / B) -
        V (expActiveTrips B n t 0) * (-(1 / B) * n t * Real.exp (-x / B)) =
      expInflowTail B F t x) ↔
    n' = F t - bathtubExpOutflow B V (n t) := by
  constructor
  · intro hpde
    have h0 := hpde 0 le_rfl
    simp only [neg_zero, zero_div, Real.exp_zero, mul_one, expActiveTrips_zero,
      expInflowTail_apply] at h0
    rw [bathtubExpOutflow_apply]
    linarith
  · intro hode x _
    rw [expActiveTrips_zero, expInflowTail_apply, hode, bathtubExpOutflow_apply]
    ring

/-- Spatial exponential characterization: for a positive differentiable normalized tail function
$\Phi$ on $[0, \infty)$ with $\Phi(0) = 1$, the hazard / completion fraction $-\Phi'(x)/\Phi(x)$
is identically $1/B$ on $[0, \infty)$ if and only if $\Phi(x) = \exp(-x/B)$ on $[0, \infty)$. -/
theorem hazard_rate_eq_inv_iff_exp {Φ Φ' : ℝ → ℝ} {B : ℝ}
    (hΦ0 : Φ 0 = 1) (hΦpos : ∀ x ∈ Ici (0 : ℝ), 0 < Φ x)
    (hΦ : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt Φ (Φ' x) (Ici 0) x) :
    (∀ x ∈ Ici (0 : ℝ), -Φ' x / Φ x = 1 / B) ↔
      (∀ x ∈ Ici (0 : ℝ), Φ x = Real.exp (-x / B)) := by
  constructor
  · intro hhaz x hx
    let g : ℝ → ℝ := fun y => Φ y * Real.exp (y / B)
    have hg : ∀ y ∈ Ici (0 : ℝ), HasDerivWithinAt g 0 (Ici 0) y := by
      intro y hy
      have hexp : HasDerivWithinAt (fun z : ℝ => Real.exp (z / B))
          ((1 / B) * Real.exp (y / B)) (Ici 0) y := by
        have hlin : HasDerivWithinAt (fun z : ℝ => z / B) (1 / B) (Ici 0) y := by
          have h : (fun z : ℝ => z / B) = fun z => (1 / B) * z := by ext z; ring
          rw [h]
          simpa using (hasDerivWithinAt_id y (Ici 0)).const_mul (1 / B)
        exact (hlin.exp).congr_deriv (by ring)
      have hmul := (hΦ y hy).mul hexp
      have hzero : Φ' y * Real.exp (y / B) + Φ y * ((1 / B) * Real.exp (y / B)) = 0 := by
        have hhy := hhaz y hy
        have hΦy : Φ y ≠ 0 := (hΦpos y hy).ne'
        have hΦ' : Φ' y = -(1 / B) * Φ y := by
          rw [div_eq_iff hΦy] at hhy
          linarith
        rw [hΦ']
        ring
      rwa [hzero] at hmul
    have hconst : ‖g x - g 0‖ ≤ 0 * ‖x - 0‖ :=
      (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hg
        (fun y _ => by simp) (mem_Ici.mpr le_rfl) hx
    have hgx : g x = g 0 := by
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hconst
      exact hconst
    have hprod : Φ x * Real.exp (x / B) = 1 := by
      simpa [g, hΦ0] using hgx
    calc
      Φ x = Φ x * Real.exp (x / B) * Real.exp (-x / B) := by
        rw [mul_assoc, ← Real.exp_add, neg_div, add_neg_cancel, Real.exp_zero, mul_one]
      _ = Real.exp (-x / B) := by rw [hprod, one_mul]
  · intro hexp x hx
    have hderiv_exp : HasDerivWithinAt (fun y : ℝ => Real.exp (-y / B))
        (-(1 / B) * Real.exp (-x / B)) (Ici 0) x := by
      have hlin : HasDerivWithinAt (fun y : ℝ => -y / B) (-(1 / B)) (Ici 0) x := by
        have h : (fun y : ℝ => -y / B) = fun y => (-(1 / B)) * y := by ext y; ring
        rw [h]
        simpa using (hasDerivWithinAt_id x (Ici 0)).const_mul (-(1 / B))
      exact (hlin.exp).congr_deriv (by ring)
    have heq_on : EqOn Φ (fun y => Real.exp (-y / B)) (Ici 0) := fun y hy => hexp y hy
    have hΦx : HasDerivWithinAt Φ (-(1 / B) * Real.exp (-x / B)) (Ici 0) x :=
      hderiv_exp.congr heq_on (hexp x hx)
    have hΦ'eq : Φ' x = -(1 / B) * Real.exp (-x / B) :=
      (uniqueDiffOn_Ici (0 : ℝ) x hx).eq_deriv _ (hΦ x hx) hΦx
    rw [hΦ'eq, hexp x hx]
    have hexp_ne : Real.exp (-x / B) ≠ 0 := Real.exp_ne_zero _
    field_simp

/-! ### 4. Two-Reservoir Demand, Logistic Detours, Gating Controls & Conservation -/

/-- Vehicle density $\rho_r = N_r / L_r$ in reservoir $r$. -/
noncomputable def reservoirDensity (L N : Reservoir → ℝ) (r : Reservoir) : ℝ := N r / L r

lemma reservoirDensity_def (L N : Reservoir → ℝ) (r : Reservoir) :
    reservoirDensity L N r = N r / L r := rfl

@[simp, grind =]
lemma reservoirDensity_apply (L N : Reservoir → ℝ) (r : Reservoir) :
    reservoirDensity L N r = N r / L r := rfl

lemma reservoirDensity_nonneg {L N : Reservoir → ℝ} {r : Reservoir}
    (hL : 0 ≤ L r) (hN : 0 ≤ N r) : 0 ≤ reservoirDensity L N r :=
  div_nonneg hN hL

lemma reservoirDensity_le_iff {L N : Reservoir → ℝ} {r : Reservoir} {ρj : ℝ}
    (hL : 0 < L r) :
    reservoirDensity L N r ≤ ρj ↔ N r ≤ ρj * L r :=
  div_le_iff₀ hL

/-- Normalized lane supply $L_r / (L_A + L_B)$. -/
noncomputable def normalizedLaneSupply (L : Reservoir → ℝ) (r : Reservoir) : ℝ :=
  L r / (L .A + L .B)

lemma sum_normalizedLaneSupply {L : Reservoir → ℝ} (hL : L .A + L .B ≠ 0) :
    ∑ r : Reservoir, normalizedLaneSupply L r = 1 := by
  simp only [sum_reservoir_univ, normalizedLaneSupply]
  rw [← add_div, div_self hL]

/-- Sharp two-sided demand envelope from bounded forecast error $|D_r(t) - \widehat{D}_r(t)| \le
\varepsilon_D$ and uniform envelope $0 \le D_r(t) \le \overline{D}_r$. -/
theorem demand_bounds_of_forecast_error {D Dhat : Reservoir → ℝ → ℝ} {εD : ℝ}
    {Dbar : Reservoir → ℝ}
    (herr : ∀ r t, |D r t - Dhat r t| ≤ εD)
    (hbound : ∀ r t, 0 ≤ D r t ∧ D r t ≤ Dbar r)
    (r : Reservoir) (t : ℝ) :
    max 0 (Dhat r t - εD) ≤ D r t ∧ D r t ≤ min (Dbar r) (Dhat r t + εD) := by
  have h1 := abs_le.mp (herr r t)
  have h2 := hbound r t
  exact ⟨max_le h2.1 (by linarith), le_min h2.2 (by linarith)⟩

/-- Row-stochastic origin-destination share matrix $\Omega = [\omega_{rs}]$. -/
@[mk_iff]
structure IsODShareMatrix (ω : Reservoir → Reservoir → ℝ) : Prop where
  /-- Nonnegativity of each origin-destination trip share $\omega_{rs} \ge 0$. -/
  nonneg : ∀ r s, 0 ≤ ω r s
  /-- Row-stochastic conservation $\omega_{rA} + \omega_{rB} = 1$ for each origin reservoir `r`. -/
  row_sum : ∀ r, ω r .A + ω r .B = 1

lemma IsODShareMatrix.row_sum_univ {ω : Reservoir → Reservoir → ℝ}
    (hω : IsODShareMatrix ω) (r : Reservoir) :
    ∑ s : Reservoir, ω r s = 1 := by
  simpa using hω.row_sum r

lemma IsODShareMatrix.sum_self_other {ω : Reservoir → Reservoir → ℝ}
    (hω : IsODShareMatrix ω) (r : Reservoir) :
    ω r r + ω r r.other = 1 := by
  cases r
  · exact hω.row_sum .A
  · rw [Reservoir.other_B, add_comm]
    exact hω.row_sum .B

lemma IsODShareMatrix.le_one {ω : Reservoir → Reservoir → ℝ}
    (hω : IsODShareMatrix ω) (r s : Reservoir) :
    ω r s ≤ 1 := by
  have hsum := hω.row_sum r
  cases s
  · linarith [hω.nonneg r .B]
  · linarith [hω.nonneg r .A]

/-- Logistic detour share $\delta_A = \frac{1}{1 + \exp(\kappa_\delta (v_A - v_B))}$ representing
the fraction of intra-district trips detouring through the complementary reservoir. -/
noncomputable def detourShare (κδ vA vB : ℝ) : ℝ := 1 / (1 + Real.exp (κδ * (vA - vB)))

lemma detourShare_def (κδ vA vB : ℝ) :
    detourShare κδ vA vB = 1 / (1 + Real.exp (κδ * (vA - vB))) := rfl

@[simp, grind =]
lemma detourShare_apply (κδ vA vB : ℝ) :
    detourShare κδ vA vB = 1 / (1 + Real.exp (κδ * (vA - vB))) := rfl

lemma detourShare_pos (κδ vA vB : ℝ) : 0 < detourShare κδ vA vB := by
  rw [detourShare_apply]
  positivity

lemma detourShare_lt_one (κδ vA vB : ℝ) : detourShare κδ vA vB < 1 := by
  rw [detourShare_apply, div_lt_one (by positivity)]
  linarith [Real.exp_pos (κδ * (vA - vB))]

lemma detourShare_mem_Ioo (κδ vA vB : ℝ) : detourShare κδ vA vB ∈ Ioo 0 1 :=
  ⟨detourShare_pos κδ vA vB, detourShare_lt_one κδ vA vB⟩

lemma detourShare_add_swap (κδ vA vB : ℝ) :
    detourShare κδ vA vB + detourShare κδ vB vA = 1 := by
  simp only [detourShare_apply]
  have hneg : κδ * (vB - vA) = -(κδ * (vA - vB)) := by ring
  rw [hneg, Real.exp_neg]
  have he : Real.exp (κδ * (vA - vB)) ≠ 0 := Real.exp_ne_zero _
  have hp : 1 + Real.exp (κδ * (vA - vB)) ≠ 0 := by positivity
  have hp' : 1 + (Real.exp (κδ * (vA - vB)))⁻¹ ≠ 0 := by positivity
  field_simp
  ring

lemma detourShare_self (κδ v : ℝ) : detourShare κδ v v = 1 / 2 := by
  simp [detourShare]; norm_num

lemma detourShare_zero_elasticity (vA vB : ℝ) : detourShare 0 vA vB = 1 / 2 := by
  simp [detourShare]; norm_num

lemma detourShare_strictAnti_diff {κδ : ℝ} (hκ : 0 < κδ) :
    StrictAnti (fun diff : ℝ => 1 / (1 + Real.exp (κδ * diff))) := by
  intro x y hxy
  refine one_div_lt_one_div_of_lt (by positivity) ?_
  gcongr

lemma detourShare_half_lt_of_lt {κδ vA vB : ℝ} (hκ : 0 < κδ) (hv : vA < vB) :
    1 / 2 < detourShare κδ vA vB := by
  have hlt : vA - vB < 0 := sub_neg.mpr hv
  have h0 : (1 / 2 : ℝ) = 1 / (1 + Real.exp (κδ * 0)) := by norm_num
  rw [h0, detourShare_apply]
  exact detourShare_strictAnti_diff hκ hlt

lemma hasDerivAt_detourShare_diff (κδ x : ℝ) :
    HasDerivAt (fun z => 1 / (1 + Real.exp (κδ * z)))
      (-κδ * (1 / (1 + Real.exp (κδ * x))) * (1 - 1 / (1 + Real.exp (κδ * x)))) x := by
  have hlin : HasDerivAt (fun z : ℝ => κδ * z) κδ x := by
    simpa using (hasDerivAt_id' x).const_mul κδ
  have hden : HasDerivAt (fun z : ℝ => 1 + Real.exp (κδ * z))
      (κδ * Real.exp (κδ * x)) x := by
    simpa [mul_comm] using (hlin.exp).const_add 1
  have hpos : 1 + Real.exp (κδ * x) ≠ 0 := by positivity
  have hdiv := (hasDerivAt_const x (1 : ℝ)).div hden hpos
  refine hdiv.congr_deriv ?_
  field_simp
  ring

lemma hasDerivAt_detourShare_left (κδ vA vB : ℝ) :
    HasDerivAt (fun v => detourShare κδ v vB)
      (-κδ * detourShare κδ vA vB * (1 - detourShare κδ vA vB)) vA := by
  have hsub : HasDerivAt (fun v : ℝ => v - vB) 1 vA := (hasDerivAt_id' vA).sub_const vB
  have hcomp : HasDerivAt ((fun z => 1 / (1 + Real.exp (κδ * z))) ∘ fun v => v - vB) _ vA :=
    (hasDerivAt_detourShare_diff κδ (vA - vB)).comp vA hsub
  refine hcomp.congr_deriv ?_
  simp only [detourShare_apply]
  ring

lemma hasDerivAt_detourShare_right (κδ vA vB : ℝ) :
    HasDerivAt (fun v => detourShare κδ vA v)
      (κδ * detourShare κδ vA vB * (1 - detourShare κδ vA vB)) vB := by
  have hsub : HasDerivAt (fun v : ℝ => vA - v) (-1) vB := (hasDerivAt_id' vB).const_sub vA
  have hcomp : HasDerivAt (fun v => 1 / (1 + Real.exp (κδ * (vA - v)))) _ vB :=
    (hasDerivAt_detourShare_diff κδ (vA - vB)).comp vB hsub
  refine hcomp.congr_deriv ?_
  simp only [detourShare_apply]
  ring

/-- Global Lipschitz bound `|κδ| / 4` for the logistic detour map `x ↦ 1 / (1 + exp(κδ * x))`. -/
theorem lipschitzWith_detourShare_diff (κδ : ℝ) :
    LipschitzWith ⟨|κδ| / 4, by positivity⟩ (fun x : ℝ => 1 / (1 + Real.exp (κδ * x))) := by
  let C : NNReal := ⟨|κδ| / 4, by positivity⟩
  refine lipschitzWith_of_nnNorm_deriv_le (C := C)
    (fun x => (hasDerivAt_detourShare_diff κδ x).differentiableAt) (fun x => ?_)
  rw [(hasDerivAt_detourShare_diff κδ x).deriv, ← NNReal.coe_le_coe, coe_nnNorm, Real.norm_eq_abs]
  set p := 1 / (1 + Real.exp (κδ * x))
  have hp0 : 0 < p := by dsimp [p]; positivity
  have hp1 : p < 1 := by
    dsimp [p]
    rw [div_lt_one (by positivity)]
    linarith [Real.exp_pos (κδ * x)]
  have hp_quad : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (2 * p - 1)]
  calc
    |-κδ * p * (1 - p)| = |κδ| * (p * (1 - p)) := by
      rw [mul_assoc, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg hp0.le (sub_nonneg.mpr hp1.le))]
    _ ≤ |κδ| * (1 / 4) := mul_le_mul_of_nonneg_left hp_quad (abs_nonneg κδ)
    _ = (C : ℝ) := by change |κδ| * (1 / 4) = |κδ| / 4; ring

/-- Joint Lipschitz bound for `detourShare κδ vA vB` with respect to both reservoir speeds. -/
theorem abs_detourShare_sub_le (κδ vA₁ vB₁ vA₂ vB₂ : ℝ) :
    |detourShare κδ vA₁ vB₁ - detourShare κδ vA₂ vB₂| ≤
      (|κδ| / 4) * (|vA₁ - vA₂| + |vB₁ - vB₂|) := by
  have hlip := (lipschitzWith_detourShare_diff κδ).dist_le_mul (vA₁ - vB₁) (vA₂ - vB₂)
  simp only [Real.dist_eq, ← detourShare_apply] at hlip
  have htri : |vA₁ - vB₁ - (vA₂ - vB₂)| ≤ |vA₁ - vA₂| + |vB₁ - vB₂| := by
    have heq : vA₁ - vB₁ - (vA₂ - vB₂) = (vA₁ - vA₂) + (vB₂ - vB₁) := by ring
    rw [heq]
    calc
      |(vA₁ - vA₂) + (vB₂ - vB₁)| ≤ |vA₁ - vA₂| + |vB₂ - vB₁| := abs_add_le _ _
      _ = |vA₁ - vA₂| + |vB₁ - vB₂| := by rw [abs_sub_comm vB₂ vB₁]
  exact hlip.trans (mul_le_mul_of_nonneg_left htri (div_nonneg (abs_nonneg κδ) (by norm_num)))

/-- Effective inter-district flow request $d_{AB} = (\omega_{AB} + \delta_A \omega_{AA}) D_A$. -/
noncomputable def effectiveDemandAB (ω : Reservoir → Reservoir → ℝ) (κδ vA vB DA : ℝ) : ℝ :=
  (ω .A .B + detourShare κδ vA vB * ω .A .A) * DA

lemma effectiveDemandAB_def (ω : Reservoir → Reservoir → ℝ) (κδ vA vB DA : ℝ) :
    effectiveDemandAB ω κδ vA vB DA = (ω .A .B + detourShare κδ vA vB * ω .A .A) * DA := rfl

@[simp, grind =]
lemma effectiveDemandAB_apply (ω : Reservoir → Reservoir → ℝ) (κδ vA vB DA : ℝ) :
    effectiveDemandAB ω κδ vA vB DA = (ω .A .B + detourShare κδ vA vB * ω .A .A) * DA := rfl

/-- Effective inter-district flow request $d_{BA} = (\omega_{BA} + \delta_B \omega_{BB}) D_B$. -/
noncomputable def effectiveDemandBA (ω : Reservoir → Reservoir → ℝ) (κδ vA vB DB : ℝ) : ℝ :=
  (ω .B .A + detourShare κδ vB vA * ω .B .B) * DB

lemma effectiveDemandBA_def (ω : Reservoir → Reservoir → ℝ) (κδ vA vB DB : ℝ) :
    effectiveDemandBA ω κδ vA vB DB = (ω .B .A + detourShare κδ vB vA * ω .B .B) * DB := rfl

@[simp, grind =]
lemma effectiveDemandBA_apply (ω : Reservoir → Reservoir → ℝ) (κδ vA vB DB : ℝ) :
    effectiveDemandBA ω κδ vA vB DB = (ω .B .A + detourShare κδ vB vA * ω .B .B) * DB := rfl

/-- Unified effective inter-district flow request leaving reservoir `r`. -/
noncomputable def effectiveInterDemand (ω : Reservoir → Reservoir → ℝ) (κδ : ℝ)
    (v D : Reservoir → ℝ) (r : Reservoir) : ℝ :=
  (ω r r.other + detourShare κδ (v r) (v r.other) * ω r r) * D r

lemma effectiveInterDemand_def (ω : Reservoir → Reservoir → ℝ) (κδ : ℝ)
    (v D : Reservoir → ℝ) (r : Reservoir) :
    effectiveInterDemand ω κδ v D r =
      (ω r r.other + detourShare κδ (v r) (v r.other) * ω r r) * D r := rfl

@[simp, grind =]
lemma effectiveInterDemand_apply (ω : Reservoir → Reservoir → ℝ) (κδ : ℝ)
    (v D : Reservoir → ℝ) (r : Reservoir) :
    effectiveInterDemand ω κδ v D r =
      (ω r r.other + detourShare κδ (v r) (v r.other) * ω r r) * D r := rfl

@[simp]
lemma effectiveInterDemand_A (ω : Reservoir → Reservoir → ℝ) (κδ : ℝ)
    (v D : Reservoir → ℝ) :
    effectiveInterDemand ω κδ v D .A =
      effectiveDemandAB ω κδ (v .A) (v .B) (D .A) := rfl

@[simp]
lemma effectiveInterDemand_B (ω : Reservoir → Reservoir → ℝ) (κδ : ℝ)
    (v D : Reservoir → ℝ) :
    effectiveInterDemand ω κδ v D .B =
      effectiveDemandBA ω κδ (v .A) (v .B) (D .B) := rfl

/-- No-detour baseline inter-district demand $\omega_{r, r^{\mathrm{other}}} D_r$. -/
def noDetourInterDemand (ω : Reservoir → Reservoir → ℝ) (D : Reservoir → ℝ)
    (r : Reservoir) : ℝ :=
  ω r r.other * D r

lemma noDetourInterDemand_def (ω : Reservoir → Reservoir → ℝ) (D : Reservoir → ℝ)
    (r : Reservoir) :
    noDetourInterDemand ω D r = ω r r.other * D r := rfl

@[simp, grind =]
lemma noDetourInterDemand_apply (ω : Reservoir → Reservoir → ℝ) (D : Reservoir → ℝ)
    (r : Reservoir) :
    noDetourInterDemand ω D r = ω r r.other * D r := rfl

lemma noDetourInterDemand_le_effectiveInterDemand {ω : Reservoir → Reservoir → ℝ}
    {κδ : ℝ} {v D : Reservoir → ℝ} {r : Reservoir}
    (hω : 0 ≤ ω r r) (hD : 0 ≤ D r) :
    noDetourInterDemand ω D r ≤ effectiveInterDemand ω κδ v D r := by
  rw [noDetourInterDemand_apply, effectiveInterDemand_apply]
  refine mul_le_mul_of_nonneg_right ?_ hD
  linarith [mul_nonneg (detourShare_pos κδ (v r) (v r.other)).le hω]

lemma effectiveInterDemand_nonneg {ω : Reservoir → Reservoir → ℝ}
    (hω : IsODShareMatrix ω) {κδ : ℝ} {v D : Reservoir → ℝ} {r : Reservoir}
    (hD : 0 ≤ D r) :
    0 ≤ effectiveInterDemand ω κδ v D r := by
  rw [effectiveInterDemand_apply]
  refine mul_nonneg ?_ hD
  exact add_nonneg (hω.nonneg r r.other)
    (mul_nonneg (detourShare_pos κδ (v r) (v r.other)).le (hω.nonneg r r))

lemma effectiveInterDemand_le_demand {ω : Reservoir → Reservoir → ℝ}
    (hω : IsODShareMatrix ω) {κδ : ℝ} {v D : Reservoir → ℝ} {r : Reservoir}
    (hD : 0 ≤ D r) :
    effectiveInterDemand ω κδ v D r ≤ D r := by
  rw [effectiveInterDemand_apply]
  have hcoef : ω r r.other + detourShare κδ (v r) (v r.other) * ω r r ≤ 1 := by
    calc
      ω r r.other + detourShare κδ (v r) (v r.other) * ω r r
          ≤ ω r r.other + 1 * ω r r := by
            gcongr
            · exact hω.nonneg r r
            · exact (detourShare_lt_one κδ (v r) (v r.other)).le
      _ = ω r r + ω r r.other := by ring
      _ = 1 := hω.sum_self_other r
  simpa [one_mul] using mul_le_mul_of_nonneg_right hcoef hD

/-- Upper gating limit $\min(\bar u_{rs}, d_{rs})$. -/
def gateUpperBound (ubar d : ℝ) : ℝ := min ubar d

lemma gateUpperBound_def (ubar d : ℝ) : gateUpperBound ubar d = min ubar d := rfl

@[simp, grind =]
lemma gateUpperBound_apply (ubar d : ℝ) : gateUpperBound ubar d = min ubar d := rfl

/-- Explicit pair representation `(uAB, uBA)` of the inter-reservoir gating controls. -/
@[ext]
structure GatedControl : Type where
  /-- Gated inter-reservoir flow from reservoir `A` to reservoir `B`. -/
  uAB : ℝ
  /-- Gated inter-reservoir flow from reservoir `B` to reservoir `A`. -/
  uBA : ℝ

/-- View a `GatedControl` pair as a function `Reservoir → ℝ` (`A ↦ uAB`, `B ↦ uBA`). -/
def GatedControl.toFun (u : GatedControl) : Reservoir → ℝ
  | .A => u.uAB
  | .B => u.uBA

/-- Construct a `GatedControl` pair from a function `Reservoir → ℝ`. -/
def GatedControl.ofFun (u : Reservoir → ℝ) : GatedControl := ⟨u .A, u .B⟩

@[simp, grind =]
lemma GatedControl.toFun_A (u : GatedControl) : u.toFun .A = u.uAB := rfl

@[simp, grind =]
lemma GatedControl.toFun_B (u : GatedControl) : u.toFun .B = u.uBA := rfl

@[simp, grind =]
lemma GatedControl.ofFun_uAB (u : Reservoir → ℝ) : (GatedControl.ofFun u).uAB = u .A := rfl

@[simp, grind =]
lemma GatedControl.ofFun_uBA (u : Reservoir → ℝ) : (GatedControl.ofFun u).uBA = u .B := rfl

@[simp]
lemma GatedControl.ofFun_toFun (u : GatedControl) :
    GatedControl.ofFun u.toFun = u := by
  ext <;> rfl

@[simp]
lemma GatedControl.toFun_ofFun (u : Reservoir → ℝ) :
    (GatedControl.ofFun u).toFun = u := by
  funext r
  cases r <;> rfl

/-- Instantaneous admissibility predicate $0 \le u_{rs}(t) \le \min\{\bar u_{rs}, d_{rs}(t)\}$
where `u .A t` represents $u_{AB}(t)$ and `u .B t` represents $u_{BA}(t)$. -/
def IsAdmissibleGate (ubar : Reservoir → ℝ) (d : Reservoir → ℝ → ℝ)
    (t : ℝ) (u : Reservoir → ℝ → ℝ) : Prop :=
  ∀ r : Reservoir, 0 ≤ u r t ∧ u r t ≤ gateUpperBound (ubar r) (d r t)

lemma isAdmissibleGate_def (ubar : Reservoir → ℝ) (d : Reservoir → ℝ → ℝ)
    (t : ℝ) (u : Reservoir → ℝ → ℝ) :
    IsAdmissibleGate ubar d t u ↔
      ∀ r : Reservoir, 0 ≤ u r t ∧ u r t ≤ gateUpperBound (ubar r) (d r t) :=
  Iff.rfl

@[simp, grind =]
lemma isAdmissibleGate_iff (ubar : Reservoir → ℝ) (d : Reservoir → ℝ → ℝ)
    (t : ℝ) (u : Reservoir → ℝ → ℝ) :
    IsAdmissibleGate ubar d t u ↔
      (0 ≤ u .A t ∧ u .A t ≤ min (ubar .A) (d .A t)) ∧
      (0 ≤ u .B t ∧ u .B t ≤ min (ubar .B) (d .B t)) := by
  simp [IsAdmissibleGate, Reservoir.forall_iff, gateUpperBound]

lemma isAdmissibleGate_zero {ubar : Reservoir → ℝ} {d : Reservoir → ℝ → ℝ} {t : ℝ}
    (hubar : ∀ r, 0 ≤ ubar r) (hd : ∀ r, 0 ≤ d r t) :
    IsAdmissibleGate ubar d t (fun _ _ => 0) :=
  fun r => ⟨le_rfl, le_min (hubar r) (hd r)⟩

/-- Instantaneous admissible control box $\mathcal{U}(t) \subset (\mathcal{R} \to \mathbb{R})$. -/
def admissibleGateSet (ubar d : Reservoir → ℝ) : Set (Reservoir → ℝ) :=
  {u | ∀ r : Reservoir, 0 ≤ u r ∧ u r ≤ gateUpperBound (ubar r) (d r)}

lemma mem_admissibleGateSet_iff (ubar d u : Reservoir → ℝ) :
    u ∈ admissibleGateSet ubar d ↔
      ∀ r : Reservoir, 0 ≤ u r ∧ u r ≤ gateUpperBound (ubar r) (d r) :=
  Iff.rfl

lemma isAdmissibleGate_iff_mem_set (ubar : Reservoir → ℝ) (d : Reservoir → ℝ → ℝ)
    (t : ℝ) (u : Reservoir → ℝ → ℝ) :
    IsAdmissibleGate ubar d t u ↔ (fun r => u r t) ∈ admissibleGateSet ubar (fun r => d r t) :=
  Iff.rfl

lemma admissibleGateSet_eq_pi (ubar d : Reservoir → ℝ) :
    admissibleGateSet ubar d = Set.pi univ (fun r => Icc 0 (gateUpperBound (ubar r) (d r))) := by
  ext u
  simp only [admissibleGateSet, Set.mem_pi, mem_univ, true_implies, mem_Icc, mem_ofPred_eq]

/-- The instantaneous admissible gate box `admissibleGateSet ubar d` is convex. -/
theorem convex_admissibleGateSet (ubar d : Reservoir → ℝ) :
    Convex ℝ (admissibleGateSet ubar d) := by
  rw [admissibleGateSet_eq_pi]
  exact convex_pi fun r _ => convex_Icc 0 (gateUpperBound (ubar r) (d r))

/-- The instantaneous admissible gate box `admissibleGateSet ubar d` is compact. -/
theorem isCompact_admissibleGateSet (ubar d : Reservoir → ℝ) :
    IsCompact (admissibleGateSet ubar d) := by
  rw [admissibleGateSet_eq_pi]
  exact isCompact_univ_pi fun r => isCompact_Icc

/-- The instantaneous admissible gate box `admissibleGateSet ubar d` is nonempty whenever capacities
and effective demands are nonnegative. -/
theorem nonempty_admissibleGateSet {ubar d : Reservoir → ℝ}
    (hubar : ∀ r, 0 ≤ ubar r) (hd : ∀ r, 0 ≤ d r) :
    (admissibleGateSet ubar d).Nonempty :=
  ⟨0, fun r => ⟨le_rfl, le_min (hubar r) (hd r)⟩⟩

/-- Admissible control box in $\mathbb{R} \times \mathbb{R}$ for $(u_{AB}, u_{BA})$. -/
def admissibleControlPairSet (ubarA ubarB dAB dBA : ℝ) : Set (ℝ × ℝ) :=
  Icc 0 (gateUpperBound ubarA dAB) ×ˢ Icc 0 (gateUpperBound ubarB dBA)

/-- The pair admissible control box `admissibleControlPairSet ubarA ubarB dAB dBA` is convex. -/
theorem convex_admissibleControlPairSet (ubarA ubarB dAB dBA : ℝ) :
    Convex ℝ (admissibleControlPairSet ubarA ubarB dAB dBA) :=
  (convex_Icc _ _).prod (convex_Icc _ _)

/-- The pair admissible control box `admissibleControlPairSet ubarA ubarB dAB dBA` is compact. -/
theorem isCompact_admissibleControlPairSet (ubarA ubarB dAB dBA : ℝ) :
    IsCompact (admissibleControlPairSet ubarA ubarB dAB dBA) :=
  isCompact_Icc.prod isCompact_Icc

/-- The pair admissible control box `admissibleControlPairSet ubarA ubarB dAB dBA` is nonempty when
all upper capacities and demands are nonnegative. -/
theorem nonempty_admissibleControlPairSet {ubarA ubarB dAB dBA : ℝ}
    (hA1 : 0 ≤ ubarA) (hA2 : 0 ≤ dAB) (hB1 : 0 ≤ ubarB) (hB2 : 0 ≤ dBA) :
    (admissibleControlPairSet ubarA ubarB dAB dBA).Nonempty :=
  ⟨(0, 0), ⟨⟨le_rfl, le_min hA1 hA2⟩, ⟨le_rfl, le_min hB1 hB2⟩⟩⟩

/-- Conservation ODE right-hand side for Reservoir A:
$\dot{N}_A = D_A - g_A - u_{AB} + u_{BA}$. -/
def occupancyDriftA (DA gA uAB uBA : ℝ) : ℝ := DA - gA - uAB + uBA

lemma occupancyDriftA_def (DA gA uAB uBA : ℝ) :
    occupancyDriftA DA gA uAB uBA = DA - gA - uAB + uBA := rfl

@[simp, grind =]
lemma occupancyDriftA_apply (DA gA uAB uBA : ℝ) :
    occupancyDriftA DA gA uAB uBA = DA - gA - uAB + uBA := rfl

/-- Conservation ODE right-hand side for Reservoir B:
$\dot{N}_B = D_B - g_B + u_{AB} - u_{BA}$. -/
def occupancyDriftB (DB gB uAB uBA : ℝ) : ℝ := DB - gB + uAB - uBA

lemma occupancyDriftB_def (DB gB uAB uBA : ℝ) :
    occupancyDriftB DB gB uAB uBA = DB - gB + uAB - uBA := rfl

@[simp, grind =]
lemma occupancyDriftB_apply (DB gB uAB uBA : ℝ) :
    occupancyDriftB DB gB uAB uBA = DB - gB + uAB - uBA := rfl

/-- Unified conservation ODE right-hand side for reservoir `r`:
$\dot{N}_r = D_r - g_r - u_{r, r^{\mathrm{other}}} + u_{r^{\mathrm{other}}, r}$. -/
def occupancyDrift (D g u : Reservoir → ℝ) (r : Reservoir) : ℝ :=
  D r - g r - u r + u r.other

lemma occupancyDrift_def (D g u : Reservoir → ℝ) (r : Reservoir) :
    occupancyDrift D g u r = D r - g r - u r + u r.other := rfl

@[simp, grind =]
lemma occupancyDrift_apply (D g u : Reservoir → ℝ) (r : Reservoir) :
    occupancyDrift D g u r = D r - g r - u r + u r.other := rfl

lemma occupancyDrift_A (D g u : Reservoir → ℝ) :
    occupancyDrift D g u .A = occupancyDriftA (D .A) (g .A) (u .A) (u .B) := rfl

lemma occupancyDrift_B (D g u : Reservoir → ℝ) :
    occupancyDrift D g u .B = occupancyDriftB (D .B) (g .B) (u .A) (u .B) := by
  simp [occupancyDrift, occupancyDriftB]
  ring

/-- Gating controls cancel identically in the instantaneous total network occupancy rate:
$\dot{N}_A + \dot{N}_B = (D_A + D_B) - (g_A + g_B)$. -/
theorem occupancyDriftA_add_B (DA DB gA gB uAB uBA : ℝ) :
    occupancyDriftA DA gA uAB uBA + occupancyDriftB DB gB uAB uBA = (DA + DB) - (gA + gB) := by
  simp only [occupancyDriftA, occupancyDriftB]
  ring

/-- Total instantaneous network accumulation rate across both reservoirs equals exogenous total
demand minus total discharge, independent of inter-reservoir gating. -/
theorem sum_occupancyDrift (D g u : Reservoir → ℝ) :
    ∑ r : Reservoir, occupancyDrift D g u r = (D .A + D .B) - (g .A + g .B) := by
  rw [sum_reservoir_univ, occupancyDrift_A, occupancyDrift_B, occupancyDriftA_add_B]

/-- Integral mass conservation on `[0, T]`: inter-reservoir gating drops out of total network
accumulation over any horizon `[0, T]`. -/
theorem total_occupancy_integral_conservation
    {NA NB DA DB gA gB uAB uBA : ℝ → ℝ} {T : ℝ}
    (hA : ∀ t ∈ uIcc 0 T,
      HasDerivAt NA (occupancyDriftA (DA t) (gA t) (uAB t) (uBA t)) t)
    (hB : ∀ t ∈ uIcc 0 T,
      HasDerivAt NB (occupancyDriftB (DB t) (gB t) (uAB t) (uBA t)) t)
    (hi : IntervalIntegrable (fun t => DA t + DB t - gA t - gB t)
      MeasureTheory.volume 0 T) :
    (NA T + NB T) - (NA 0 + NB 0) =
      ∫ t in (0 : ℝ)..T, (DA t + DB t - gA t - gB t) := by
  have hsum : ∀ t ∈ uIcc 0 T,
      HasDerivAt (fun s => NA s + NB s) (DA t + DB t - gA t - gB t) t := by
    intro t ht
    have hadd := (hA t ht).add (hB t ht)
    rwa [occupancyDriftA_add_B, show DA t + DB t - (gA t + gB t) =
      DA t + DB t - gA t - gB t by ring] at hadd
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hsum hi).symm

end Papers.arxiv_2508_06790
