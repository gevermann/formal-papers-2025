module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grzegorz Jamróz and Rafał Kucharski,
   "Detection of coordinated fleet vehicles in route choice urban games. Part I. Inverse fleet
   assignment theory", arXiv:2506.22966 (v1), https://arxiv.org/abs/2506.22966. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Fleet Assignment Operators and Feasible Flow Geometry

This module develops the foundational carriers, objective functionals, feasible flow simplices,
route and link fleet assignment operators, forward continuity properties, positive-definiteness
conditions, and introductory operator-image examples for coordinated vehicle routing in urban
traffic networks.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2506.22966»`:

* `Papers.«arxiv-2506.22966».flowSum`, `IsNonnegFlow`, `FlowLE`, `feasibleFlows`,
  `convex_feasibleFlows`, `isCompact_feasibleFlows`: total flow functional, componentwise
  nonnegativity and partial order, and convexity and compactness of the feasible route-flow simplex.
* `Papers.«arxiv-2506.22966».totalTravelTime`, `systemOptCost`, `fleetObj`: inner-product
  travel-time functionals and the parameterized myopic fleet objective, together with continuity,
  Lipschitz, and directional-derivative APIs.
* `Papers.«arxiv-2506.22966».routeFleetAssign`, `localRouteFleetAssign`, `totalFlowAssign`: global,
  local, and total-flow route assignment operators.
* `Papers.«arxiv-2506.22966».IsIncidenceMatrix`, `routeToLink`, `depLinkRouteDelay`,
  `indepLinkDelayVec`, `indepLinkRouteDelay`, `feasibleLinkFlows`, `linkFleetAssign`: link-route
  conversion, dependent and independent link-additive delays, feasible link flows, and the link
  fleet assignment operator.
* `Papers.«arxiv-2506.22966».IsStrictLocalFleetMin`, `restrictedRouteFleetAssign`: strict local
  fleet minimizers and localized forward stability.
* `Papers.«arxiv-2506.22966».IsPosDefOp`, `IsZeroSumPosDefOp`: positive definiteness on the ambient
  Euclidean space and on zero-sum feasible directions.

## Source correspondence

Formalizes foundational definitions, propositions, remarks, corollaries, and examples from
`arXiv:2506.22966v1`:

* Sections 1.1–1.2 (`\label{Sec_FOF}`, `\label{eq_obj}`) and Section 2.1 (`\label{eq_objective}`,
  `\label{Rem_continuity}`): `flowSum`, `IsNonnegFlow`, `FlowLE`, `feasibleFlows`,
  `totalTravelTime`, `systemOptCost`, `fleetObj`, `continuous_fleetObj_uncurry`,
  `lipschitzOnWith_fleetObj`, `hasDerivAt_fleetObj_line`.
* Section 1.3 (`\label{ex_social}`, `\label{ex_altruistic}`) and Section 3.4:
  `sub_mem_routeFleetAssign_social`, `totalFlowAssign_social_eq_singleton_iff`,
  `exists_social_nonunique_inverse`, `routeFleetAssign_altruistic_first`,
  `routeFleetAssign_altruistic_second`, `totalFlowAssign_altruistic_nonunique`,
  `routeFleetAssign_zero_qCRV`, `biUnion_totalFlowAssign_zero_qCRV`, `routeFleetAssign_zero_hdv`.
* Section 2.2 (`\label{def_linkassignoper}`, `\label{Prop_convexity}`, `\label{Prop_continuityFA}`)
  and Section 3.1 (`\label{def_posdef}`, `\label{rem_feasibledir}`, `\label{def_linkadditive}`,
  `\label{def_deplinkadd}`): `routeFleetAssign`, `totalFlowAssign`, `IsIncidenceMatrix`,
  `routeToLink`, `depLinkRouteDelay`, `indepLinkRouteDelay`, `feasibleLinkFlows`,
  `linkFleetAssign`, `convex_feasibleFlows`, `convex_feasibleLinkFlows`,
  `routeFleetAssign_nonempty`, `routeFleetAssign_nonempty_of_continuousOn`,
  `linkFleetAssign_nonempty`, `linkFleetAssign_nonempty_of_continuousOn`,
  `linkFleetAssign_routeToLink_eq`,
  `linkFleetAssign_eq_singleton_of_routeFleetAssign_eq_singleton`, `IsStrictLocalFleetMin`,
  `eventually_norm_sub_lt_of_mem_restrictedRouteFleetAssign`,
  `eventually_norm_sub_lt_of_mem_restrictedRouteFleetAssign_of_continuousOn`,
  `routeFleetAssign_tendsto_of_eq_singleton`, `IsPosDefOp`, `IsZeroSumPosDefOp`,
  `inner_eq_inner_symmPart`.
-/

@[expose] public section

namespace Papers.arxiv_2506_22966

open Filter Set WithLp
open scoped Topology NNReal

/-! ### 1. Flow geometry and the feasible simplex -/

section FlowOrder

variable {ι : Type*}

/-- A flow vector `q` is componentwise nonnegative (`0 ≤ qᵢ` for every coordinate `i`). -/
def IsNonnegFlow (q : EuclideanSpace ℝ ι) : Prop := ∀ i, 0 ≤ q.ofLp i

theorem isNonnegFlow_def (q : EuclideanSpace ℝ ι) : IsNonnegFlow q = ∀ i, 0 ≤ q.ofLp i := rfl

@[simp, grind =]
theorem isNonnegFlow_iff {q : EuclideanSpace ℝ ι} : IsNonnegFlow q ↔ ∀ i, 0 ≤ q.ofLp i := Iff.rfl

/-- The zero flow vector is componentwise nonnegative. -/
theorem isNonnegFlow_zero : IsNonnegFlow (0 : EuclideanSpace ℝ ι) := fun _ ↦ le_rfl

/-- Componentwise nonnegativity is closed under vector addition. -/
theorem IsNonnegFlow.add {p q : EuclideanSpace ℝ ι} (hp : IsNonnegFlow p) (hq : IsNonnegFlow q) :
    IsNonnegFlow (p + q) := fun i ↦ add_nonneg (hp i) (hq i)

/-- Componentwise nonnegativity is closed under nonnegative scalar multiplication. -/
theorem IsNonnegFlow.smul {c : ℝ} {q : EuclideanSpace ℝ ι} (hc : 0 ≤ c) (hq : IsNonnegFlow q) :
    IsNonnegFlow (c • q) := fun i ↦ mul_nonneg hc (hq i)

/-- A nonnegative coordinate basis flow is componentwise nonnegative. -/
theorem IsNonnegFlow.single [DecidableEq ι] (i : ι) {c : ℝ} (hc : 0 ≤ c) :
    IsNonnegFlow (EuclideanSpace.single i c) := by
  intro j; by_cases hji : j = i
  · subst hji; simpa
  · simp [hji]

/-- The nonnegative orthant `{q | IsNonnegFlow q}` is closed in `EuclideanSpace ℝ ι`. -/
theorem isClosed_setOf_isNonnegFlow : IsClosed {q : EuclideanSpace ℝ ι | IsNonnegFlow q} := by
  have heq : {q : EuclideanSpace ℝ ι | IsNonnegFlow q} =
      ⋂ i : ι, {q : EuclideanSpace ℝ ι | 0 ≤ (EuclideanSpace.proj (𝕜 := ℝ) i) q} := by ext q; simp
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i).continuous

/-- Componentwise partial order on flow vectors (`qᵢ ≤ q'ᵢ` for every coordinate `i`). -/
def FlowLE (q q' : EuclideanSpace ℝ ι) : Prop := ∀ i, q.ofLp i ≤ q'.ofLp i

theorem flowLE_def (q q' : EuclideanSpace ℝ ι) : FlowLE q q' = ∀ i, q.ofLp i ≤ q'.ofLp i := rfl

@[simp, grind =]
theorem flowLE_iff {q q' : EuclideanSpace ℝ ι} : FlowLE q q' ↔ ∀ i, q.ofLp i ≤ q'.ofLp i := Iff.rfl

/-- Reflexivity of the componentwise flow order. -/
theorem flowLE_refl (q : EuclideanSpace ℝ ι) : FlowLE q q := fun _ ↦ le_rfl

/-- Transitivity of the componentwise flow order. -/
theorem FlowLE.trans {p q r : EuclideanSpace ℝ ι} (hpq : FlowLE p q) (hqr : FlowLE q r) :
    FlowLE p r := fun i ↦ le_trans (hpq i) (hqr i)

/-- Antisymmetry of the componentwise flow order. -/
theorem FlowLE.antisymm {p q : EuclideanSpace ℝ ι} (hpq : FlowLE p q) (hqp : FlowLE q p) : p = q :=
  PiLp.ext fun i ↦ le_antisymm (hpq i) (hqp i)

/-- `FlowLE 0 q` is equivalent to `IsNonnegFlow q`. -/
theorem flowLE_zero_iff {q : EuclideanSpace ℝ ι} : FlowLE 0 q ↔ IsNonnegFlow q := by simp

/-- Componentwise order `FlowLE q q'` is equivalent to nonnegativity of `q' - q`. -/
theorem flowLE_iff_isNonnegFlow_sub {q q' : EuclideanSpace ℝ ι} :
    FlowLE q q' ↔ IsNonnegFlow (q' - q) := by simp [sub_nonneg]

end FlowOrder

section FlowSum

variable {ι : Type*} [Fintype ι]

/-- The total flow `∑ i, qᵢ` of a Euclidean flow vector `q`. -/
noncomputable def flowSum (q : EuclideanSpace ℝ ι) : ℝ := ∑ i, q.ofLp i

theorem flowSum_def (q : EuclideanSpace ℝ ι) : flowSum q = ∑ i, q.ofLp i := rfl

@[simp, grind =]
theorem flowSum_zero : flowSum (0 : EuclideanSpace ℝ ι) = 0 := by simp [flowSum_def]

@[simp, grind =]
theorem flowSum_add (p q : EuclideanSpace ℝ ι) : flowSum (p + q) = flowSum p + flowSum q := by
  simp [flowSum_def, Finset.sum_add_distrib]

@[simp, grind =]
theorem flowSum_sub (p q : EuclideanSpace ℝ ι) : flowSum (p - q) = flowSum p - flowSum q := by
  simp [flowSum_def, Finset.sum_sub_distrib]

@[simp, grind =]
theorem flowSum_neg (q : EuclideanSpace ℝ ι) : flowSum (-q) = -flowSum q := by simp [flowSum_def]

@[simp, grind =]
theorem flowSum_smul (c : ℝ) (q : EuclideanSpace ℝ ι) : flowSum (c • q) = c * flowSum q := by
  simp [flowSum_def, Finset.mul_sum]

@[simp, grind =] theorem flowSum_single [DecidableEq ι] (i : ι) (c : ℝ) :
    flowSum (EuclideanSpace.single i c) = c := by simp [flowSum_def]

/-- Every componentwise nonnegative flow has nonnegative total flow. -/
theorem IsNonnegFlow.flowSum_nonneg {q : EuclideanSpace ℝ ι} (hq : IsNonnegFlow q) :
    0 ≤ flowSum q := Finset.sum_nonneg fun i _ ↦ hq i

/-- Every coordinate of a nonnegative flow is bounded above by its total flow. -/
theorem IsNonnegFlow.coord_le_flowSum {q : EuclideanSpace ℝ ι} (hq : IsNonnegFlow q) (i : ι) :
    q.ofLp i ≤ flowSum q := Finset.single_le_sum (fun j _ ↦ hq j) (Finset.mem_univ i)

end FlowSum

section FeasibleSimplex

/-- `flowSum` bundled as a continuous `ℝ`-linear functional on `EuclideanSpace ℝ ι`. -/
noncomputable def flowSumCLM (ι : Type*) [Fintype ι] : EuclideanSpace ℝ ι →L[ℝ] ℝ :=
  ∑ i : ι, EuclideanSpace.proj i

theorem flowSumCLM_def (ι : Type*) [Fintype ι] :
    flowSumCLM ι = ∑ i : ι, EuclideanSpace.proj i := rfl

@[simp, grind =] theorem flowSumCLM_apply {ι : Type*} [Fintype ι] (q : EuclideanSpace ℝ ι) :
    flowSumCLM ι q = flowSum q := by simp [flowSumCLM_def, flowSum_def]

private theorem coe_flowSumCLM {ι : Type*} [Fintype ι] :
    (⇑(flowSumCLM ι) : EuclideanSpace ℝ ι → ℝ) = flowSum := by ext q; exact flowSumCLM_apply q

/-- `flowSum` is continuous on `EuclideanSpace ℝ ι`. -/
theorem continuous_flowSum {ι : Type*} [Fintype ι] :
    Continuous (flowSum : EuclideanSpace ℝ ι → ℝ) := by
  rw [← coe_flowSumCLM]; exact (flowSumCLM ι).continuous

/-- `flowSum` has Fréchet derivative `flowSumCLM ι` at every flow vector `q`. -/
theorem hasFDerivAt_flowSum {ι : Type*} [Fintype ι] (q : EuclideanSpace ℝ ι) :
    HasFDerivAt flowSum (flowSumCLM ι) q := by
  rw [← coe_flowSumCLM]; exact (flowSumCLM ι).hasFDerivAt

/-- The feasible simplex of nonnegative flow vectors on `ι` with total flow `qCRV`. -/
noncomputable def feasibleFlows (ι : Type*) [Fintype ι] (qCRV : ℝ) : Set (EuclideanSpace ℝ ι) :=
  {f | IsNonnegFlow f ∧ flowSum f = qCRV}

theorem feasibleFlows_def (ι : Type*) [Fintype ι] (qCRV : ℝ) :
    feasibleFlows ι qCRV = {f | IsNonnegFlow f ∧ flowSum f = qCRV} := rfl

@[simp, grind =]
theorem mem_feasibleFlows_iff {ι : Type*} [Fintype ι] {qCRV : ℝ} {f : EuclideanSpace ℝ ι} :
    f ∈ feasibleFlows ι qCRV ↔ IsNonnegFlow f ∧ flowSum f = qCRV := Iff.rfl

/-- If `feasibleFlows ι qCRV` contains an element, then `0 ≤ qCRV`. -/
theorem nonneg_of_mem_feasibleFlows {ι : Type*} [Fintype ι] {qCRV : ℝ} {f : EuclideanSpace ℝ ι}
    (hf : f ∈ feasibleFlows ι qCRV) : 0 ≤ qCRV := hf.2 ▸ hf.1.flowSum_nonneg

/-- The feasible route-flow simplex `feasibleFlows ι qCRV` is convex. -/
theorem convex_feasibleFlows (ι : Type*) [Fintype ι] (qCRV : ℝ) :
    Convex ℝ (feasibleFlows ι qCRV) := by
  intro f₁ hf₁ f₂ hf₂ a b ha hb hab
  refine ⟨(hf₁.1.smul ha).add (hf₂.1.smul hb), ?_⟩
  rw [flowSum_add, flowSum_smul, flowSum_smul, hf₁.2, hf₂.2, ← add_mul, hab, one_mul]

/-- The feasible route-flow simplex `feasibleFlows ι qCRV` is closed. -/
theorem isClosed_feasibleFlows (ι : Type*) [Fintype ι] (qCRV : ℝ) :
    IsClosed (feasibleFlows ι qCRV) :=
  isClosed_setOf_isNonnegFlow.inter (isClosed_eq continuous_flowSum continuous_const)

/-- Every feasible flow `f ∈ feasibleFlows ι qCRV` has Euclidean norm at most `qCRV`. -/
theorem norm_le_of_mem_feasibleFlows {ι : Type*} [Fintype ι] {qCRV : ℝ} {f : EuclideanSpace ℝ ι}
    (hf : f ∈ feasibleFlows ι qCRV) : ‖f‖ ≤ qCRV := by
  have hq : 0 ≤ qCRV := nonneg_of_mem_feasibleFlows hf
  rw [← sq_le_sq₀ (norm_nonneg f) hq, EuclideanSpace.real_norm_sq_eq, ← hf.2, sq,
    flowSum_def, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [sq]; exact mul_le_mul_of_nonneg_left (hf.1.coord_le_flowSum i) (hf.1 i)

/-- The feasible route-flow simplex `feasibleFlows ι qCRV` is metrically bounded. -/
theorem isBounded_feasibleFlows (ι : Type*) [Fintype ι] (qCRV : ℝ) :
    Bornology.IsBounded (feasibleFlows ι qCRV) := by
  refine Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℝ ι)) (r := max qCRV 0) |>.subset ?_
  intro f hf; simp only [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_of_mem_feasibleFlows hf).trans (le_max_left qCRV 0)

/-- The feasible route-flow simplex `feasibleFlows ι qCRV` is compact. -/
theorem isCompact_feasibleFlows (ι : Type*) [Fintype ι] (qCRV : ℝ) :
    IsCompact (feasibleFlows ι qCRV) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_feasibleFlows ι qCRV) (isBounded_feasibleFlows ι qCRV)

/-- Concentrating total flow `qCRV ≥ 0` on a single coordinate `i` yields a feasible flow. -/
theorem single_mem_feasibleFlows {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) {qCRV : ℝ}
    (hq : 0 ≤ qCRV) : EuclideanSpace.single i qCRV ∈ feasibleFlows ι qCRV :=
  ⟨IsNonnegFlow.single i hq, flowSum_single i qCRV⟩

/-- On a nonempty index type `ι`, `feasibleFlows ι qCRV` is nonempty if and only if `0 ≤ qCRV`. -/
theorem feasibleFlows_nonempty_iff (ι : Type*) [Fintype ι] [Nonempty ι] (qCRV : ℝ) :
    (feasibleFlows ι qCRV).Nonempty ↔ 0 ≤ qCRV := by
  constructor
  · rintro ⟨f, hf⟩; exact nonneg_of_mem_feasibleFlows hf
  · intro hq; classical
    exact ⟨EuclideanSpace.single (Classical.arbitrary ι) qCRV,
      single_mem_feasibleFlows (Classical.arbitrary ι) hq⟩

@[simp] theorem feasibleFlows_zero (ι : Type*) [Fintype ι] : feasibleFlows ι 0 = {0} := by
  ext f; exact ⟨fun hf ↦ norm_le_zero_iff.mp (norm_le_of_mem_feasibleFlows hf), by rintro rfl; simp⟩

end FeasibleSimplex

/-! ### 2. Fleet objective function, regularity, and directional derivatives -/

section FleetObjective

variable {ι : Type*} [Fintype ι]

/-- Total travel time `⟨flow, t tot⟩` experienced by subflow `flow` under total network flow `tot`
and delay map `t`. -/
noncomputable def totalTravelTime (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (flow tot : EuclideanSpace ℝ ι) : ℝ := inner ℝ flow (t tot)

theorem totalTravelTime_def (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (flow tot : EuclideanSpace ℝ ι) : totalTravelTime t flow tot = inner ℝ flow (t tot) := rfl

/-- Coordinate-sum expansion of `totalTravelTime`. -/
theorem totalTravelTime_eq_sum (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (flow tot : EuclideanSpace ℝ ι) :
    totalTravelTime t flow tot = ∑ i, flow.ofLp i * (t tot).ofLp i := by
  simp [totalTravelTime_def, PiLp.inner_apply, mul_comm]

@[simp, grind =] theorem totalTravelTime_zero_left (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (tot : EuclideanSpace ℝ ι) : totalTravelTime t 0 tot = 0 := by simp [totalTravelTime_def]

/-- Linearity of `totalTravelTime` in the subflow argument under addition. -/
theorem totalTravelTime_add_left (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (p q tot : EuclideanSpace ℝ ι) :
    totalTravelTime t (p + q) tot = totalTravelTime t p tot + totalTravelTime t q tot :=
  inner_add_left p q (t tot)

/-- Linearity of `totalTravelTime` in the subflow argument under scalar multiplication. -/
theorem totalTravelTime_smul_left (c : ℝ) (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (flow tot : EuclideanSpace ℝ ι) :
    totalTravelTime t (c • flow) tot = c * totalTravelTime t flow tot :=
  real_inner_smul_left flow (t tot) c

/-- System-optimum total travel time `⟨q, t q⟩` of total flow `q` under delay map `t`. -/
noncomputable def systemOptCost (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (q : EuclideanSpace ℝ ι) : ℝ := inner ℝ q (t q)

theorem systemOptCost_def (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (q : EuclideanSpace ℝ ι) : systemOptCost t q = inner ℝ q (t q) := rfl

/-- `systemOptCost t q` coincides with `totalTravelTime t q q`. -/
theorem systemOptCost_eq_totalTravelTime (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (q : EuclideanSpace ℝ ι) : systemOptCost t q = totalTravelTime t q q := rfl

/-- Coordinate-sum expansion of `systemOptCost`. -/
theorem systemOptCost_eq_sum (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (q : EuclideanSpace ℝ ι) : systemOptCost t q = ∑ i, q.ofLp i * (t q).ofLp i :=
  totalTravelTime_eq_sum t q q

@[simp, grind =] theorem systemOptCost_zero (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    systemOptCost t 0 = 0 := by simp [systemOptCost_def]

/-- Parameterized myopic fleet objective `⟨lamHDV • h + lamCRV • f, t (h + f)⟩` for human-driven
flow `h`, coordinated fleet flow `f`, behavioral weights `(lamHDV, lamCRV)`, and delay map `t`. -/
noncomputable def fleetObj (lamHDV lamCRV : ℝ)
    (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (h f : EuclideanSpace ℝ ι) : ℝ :=
  inner ℝ (lamHDV • h + lamCRV • f) (t (h + f))

theorem fleetObj_def (lamHDV lamCRV : ℝ) (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (h f : EuclideanSpace ℝ ι) :
    fleetObj lamHDV lamCRV t h f = inner ℝ (lamHDV • h + lamCRV • f) (t (h + f)) := rfl

/-- Coordinate-sum expansion of `fleetObj`. -/
theorem fleetObj_eq_sum (lamHDV lamCRV : ℝ) (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (h f : EuclideanSpace ℝ ι) : fleetObj lamHDV lamCRV t h f =
      ∑ i, (lamHDV * h.ofLp i + lamCRV * f.ofLp i) * (t (h + f)).ofLp i := by
  simp [fleetObj_def, PiLp.inner_apply, mul_comm]

/-- Decomposition of `fleetObj` as a weighted combination of human-driven and fleet travel times. -/
theorem fleetObj_eq_totalTravelTime (lamHDV lamCRV : ℝ)
    (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (h f : EuclideanSpace ℝ ι) :
    fleetObj lamHDV lamCRV t h f =
      lamHDV * totalTravelTime t h (h + f) + lamCRV * totalTravelTime t f (h + f) := by
  rw [fleetObj_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    totalTravelTime_def, totalTravelTime_def]

@[simp, grind =] theorem fleetObj_zero_zero (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (h f : EuclideanSpace ℝ ι) : fleetObj 0 0 t h f = 0 := by simp [fleetObj_def]

/-- For the social strategy `(1, 1)`, the fleet objective equals `systemOptCost t (h + f)`. -/
theorem fleetObj_social (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (h f : EuclideanSpace ℝ ι) : fleetObj 1 1 t h f = systemOptCost t (h + f) := by
  simp [fleetObj_def, systemOptCost_def]

/-- For the selfish strategy `(0, 1)`, the fleet objective equals the fleet's own travel time. -/
theorem fleetObj_selfish (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (h f : EuclideanSpace ℝ ι) : fleetObj 0 1 t h f = totalTravelTime t f (h + f) := by
  simp [fleetObj_def, totalTravelTime_def]

/-- For the altruistic strategy `(1, 0)`, the fleet objective equals the HDVs' travel time. -/
theorem fleetObj_altruistic (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (h f : EuclideanSpace ℝ ι) : fleetObj 1 0 t h f = totalTravelTime t h (h + f) := by
  simp [fleetObj_def, totalTravelTime_def]

/-- For the malicious strategy `(-1, 0)`, the fleet objective is the negated HDV travel time. -/
theorem fleetObj_malicious (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (h f : EuclideanSpace ℝ ι) : fleetObj (-1) 0 t h f = -totalTravelTime t h (h + f) := by
  simp [fleetObj_def, totalTravelTime_def]

/-- For the disruptive strategy `(-1, 1)`, the fleet objective is the difference between fleet and
HDV travel times. -/
theorem fleetObj_disruptive (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (h f : EuclideanSpace ℝ ι) :
    fleetObj (-1) 1 t h f = totalTravelTime t f (h + f) - totalTravelTime t h (h + f) := by
  rw [fleetObj_eq_totalTravelTime]; ring

/-- With zero human-driven flow `h = 0`, `fleetObj` scales `systemOptCost` by `lamCRV`. -/
theorem fleetObj_zero_hdv (lamHDV lamCRV : ℝ) (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (f : EuclideanSpace ℝ ι) : fleetObj lamHDV lamCRV t 0 f = lamCRV * systemOptCost t f := by
  simp [fleetObj_def, systemOptCost_def, real_inner_smul_left]

/-- Directional derivative of `δ ↦ fleetObj lamHDV lamCRV t h (f + δ • g)` at `δ = 0` when `t` has
Fréchet derivative `Dt` at `h + f`. -/
theorem hasDerivAt_fleetObj_line (lamHDV lamCRV : ℝ)
    {t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {Dt : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    {h f : EuclideanSpace ℝ ι} (ht : HasFDerivAt t Dt (h + f)) (g : EuclideanSpace ℝ ι) :
    HasDerivAt (fun δ : ℝ ↦ fleetObj lamHDV lamCRV t h (f + δ • g))
      (lamCRV * inner ℝ g (t (h + f)) + inner ℝ (lamHDV • h + lamCRV • f) (Dt g)) 0 := by
  have hu : HasDerivAt (fun δ : ℝ ↦ lamHDV • h + lamCRV • (f + δ • g)) (lamCRV • g) 0 := by
    convert ((hasDerivAt_id (0 : ℝ)).smul_const (lamCRV • g)).const_add (lamHDV • h + lamCRV • f)
      using 1
    · ext δ; simp [smul_add, smul_smul, mul_comm lamCRV, add_assoc]
    · simp
  have hv : HasDerivAt (fun δ : ℝ ↦ t (h + (f + δ • g))) (Dt g) 0 := by
    have haff : HasDerivAt (fun δ : ℝ ↦ h + (f + δ • g)) g 0 := by
      convert ((hasDerivAt_id (0 : ℝ)).smul_const g).const_add (h + f) using 1
      · ext δ; simp [add_assoc]
      · simp
    have ht0 : HasFDerivAt t Dt (h + (f + (0 : ℝ) • g)) := by simpa using ht
    exact ht0.comp_hasDerivAt (0 : ℝ) haff
  convert hu.inner ℝ hv using 1
  · ext δ; simp [fleetObj_def, smul_add]
  · simp [real_inner_smul_left, add_comm]

/-- Rearranged directional derivative of `δ ↦ fleetObj lamHDV lamCRV t (q - f) (f + δ • g)` at
`δ = 0` in terms of total flow `q` and fleet flow `f`. -/
theorem hasDerivAt_fleetObj_sub_line (lamHDV lamCRV : ℝ)
    {t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {Dt : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    {q : EuclideanSpace ℝ ι} (ht : HasFDerivAt t Dt q) (f g : EuclideanSpace ℝ ι) :
    HasDerivAt (fun δ : ℝ ↦ fleetObj lamHDV lamCRV t (q - f) (f + δ • g))
      (lamCRV * inner ℝ g (t q) + inner ℝ ((lamCRV - lamHDV) • f + lamHDV • q) (Dt g)) 0 := by
  have ht' : HasFDerivAt t Dt (q - f + f) := by simpa [sub_add_cancel] using ht
  have hw : lamHDV • (q - f) + lamCRV • f = (lamCRV - lamHDV) • f + lamHDV • q := by
    ext i; simp; ring
  simpa [sub_add_cancel, hw] using hasDerivAt_fleetObj_line lamHDV lamCRV ht' g

/-- Joint continuity of `(h, f) ↦ fleetObj lamHDV lamCRV t h f` from continuity of `t`. -/
theorem continuous_fleetObj_uncurry (lamHDV lamCRV : ℝ)
    {t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (ht : Continuous t) :
    Continuous (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      fleetObj lamHDV lamCRV t p.1 p.2) := by
  refine Continuous.inner ?_ (ht.comp (continuous_fst.add continuous_snd))
  exact (continuous_fst.const_smul lamHDV).add (continuous_snd.const_smul lamCRV)

/-- Continuity of `f ↦ fleetObj lamHDV lamCRV t h f` from continuity of `t`. -/
theorem continuous_fleetObj (lamHDV lamCRV : ℝ)
    {t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (ht : Continuous t) (h : EuclideanSpace ℝ ι) :
    Continuous (fleetObj lamHDV lamCRV t h) :=
  (continuous_fleetObj_uncurry lamHDV lamCRV ht).comp
    ((continuous_const : Continuous fun _ : EuclideanSpace ℝ ι ↦ h).prodMk continuous_id)

/-- Joint `ContinuousOn` regularity of `(h, f) ↦ fleetObj lamHDV lamCRV t h f` on `s` whenever
`t` is continuous on `(fun p ↦ p.1 + p.2) '' s`. -/
theorem continuousOn_fleetObj_uncurry (lamHDV lamCRV : ℝ)
    {t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {s : Set (EuclideanSpace ℝ ι × EuclideanSpace ℝ ι)}
    (ht : ContinuousOn t ((fun p ↦ p.1 + p.2) '' s)) :
    ContinuousOn (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦
      fleetObj lamHDV lamCRV t p.1 p.2) s := by
  refine ContinuousOn.inner ?_ (ht.comp (continuous_fst.add continuous_snd).continuousOn
    (mapsTo_image (fun p : EuclideanSpace ℝ ι × EuclideanSpace ℝ ι ↦ p.1 + p.2) s))
  exact ((continuous_fst.const_smul lamHDV).add (continuous_snd.const_smul lamCRV)).continuousOn

/-- `ContinuousOn` regularity of `f ↦ fleetObj lamHDV lamCRV t h f` on `s` whenever `t` is
continuous on `(h + ·) '' s`. -/
theorem continuousOn_fleetObj (lamHDV lamCRV : ℝ)
    {t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    {h : EuclideanSpace ℝ ι} {s : Set (EuclideanSpace ℝ ι)}
    (ht : ContinuousOn t ((h + ·) '' s)) :
    ContinuousOn (fleetObj lamHDV lamCRV t h) s := by
  refine ContinuousOn.inner ?_
    (ht.comp (continuous_id.const_add h).continuousOn (mapsTo_image (h + ·) s))
  exact ((continuous_id.const_smul lamCRV).const_add (lamHDV • h)).continuousOn

/-- If `t` is `K`-Lipschitz and `0 ≤ qCRV`, then `f ↦ fleetObj lamHDV lamCRV t h f` is Lipschitz on
`feasibleFlows ι qCRV` with an explicit constant in terms of `K`, `‖h‖`, `‖t h‖`, and `qCRV`. -/
theorem lipschitzOnWith_fleetObj (lamHDV lamCRV : ℝ) {qCRV : ℝ} (hq : 0 ≤ qCRV)
    {K : ℝ≥0} {t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (ht : LipschitzWith K t)
    (h : EuclideanSpace ℝ ι) :
    LipschitzOnWith
      (‖lamCRV‖₊ * (‖t h‖₊ + K * ‖qCRV‖₊) + (‖lamHDV‖₊ * ‖h‖₊ + ‖lamCRV‖₊ * ‖qCRV‖₊) * K)
      (fleetObj lamHDV lamCRV t h) (feasibleFlows ι qCRV) := by
  refine LipschitzOnWith.of_dist_le_mul fun f₁ hf₁ f₂ hf₂ ↦ ?_
  have hf₁_norm : ‖f₁‖ ≤ qCRV := norm_le_of_mem_feasibleFlows hf₁
  have hf₂_norm : ‖f₂‖ ≤ qCRV := norm_le_of_mem_feasibleFlows hf₂
  let u₁ : EuclideanSpace ℝ ι := lamHDV • h + lamCRV • f₁
  let u₂ : EuclideanSpace ℝ ι := lamHDV • h + lamCRV • f₂
  have hu_diff : u₁ - u₂ = lamCRV • (f₁ - f₂) := by ext i; simp [u₁, u₂]; ring
  have hdecomp : fleetObj lamHDV lamCRV t h f₁ - fleetObj lamHDV lamCRV t h f₂ =
      inner ℝ (u₁ - u₂) (t (h + f₁)) + inner ℝ u₂ (t (h + f₁) - t (h + f₂)) := by
    simp only [fleetObj_def, u₁, u₂, inner_sub_left, inner_sub_right]; ring
  have hth₁ : ‖t (h + f₁)‖ ≤ ‖t h‖ + (K : ℝ) * qCRV := by
    have hlip₁ : ‖t (h + f₁) - t h‖ ≤ (K : ℝ) * ‖f₁‖ := by
      simpa [dist_eq_norm] using ht.dist_le_mul (h + f₁) h
    calc
      ‖t (h + f₁)‖ = ‖t h + (t (h + f₁) - t h)‖ := by abel_nf
      _ ≤ ‖t h‖ + ‖t (h + f₁) - t h‖ := norm_add_le _ _
      _ ≤ ‖t h‖ + (K : ℝ) * ‖f₁‖ := by gcongr
      _ ≤ ‖t h‖ + (K : ℝ) * qCRV := by gcongr
  have hu₂_norm : ‖u₂‖ ≤ ‖lamHDV‖ * ‖h‖ + ‖lamCRV‖ * qCRV := by
    calc
      ‖u₂‖ ≤ ‖lamHDV • h‖ + ‖lamCRV • f₂‖ := norm_add_le _ _
      _ = ‖lamHDV‖ * ‖h‖ + ‖lamCRV‖ * ‖f₂‖ := by rw [norm_smul, norm_smul]
      _ ≤ ‖lamHDV‖ * ‖h‖ + ‖lamCRV‖ * qCRV := by gcongr
  have htdiff : ‖t (h + f₁) - t (h + f₂)‖ ≤ (K : ℝ) * dist f₁ f₂ := by
    simpa [dist_eq_norm, add_sub_add_left_eq_sub] using ht.dist_le_mul (h + f₁) (h + f₂)
  rw [Real.dist_eq, ← Real.norm_eq_abs, hdecomp]
  calc
    ‖inner ℝ (u₁ - u₂) (t (h + f₁)) + inner ℝ u₂ (t (h + f₁) - t (h + f₂))‖
        ≤ ‖inner ℝ (u₁ - u₂) (t (h + f₁))‖ + ‖inner ℝ u₂ (t (h + f₁) - t (h + f₂))‖ :=
          norm_add_le _ _
    _ ≤ ‖u₁ - u₂‖ * ‖t (h + f₁)‖ + ‖u₂‖ * ‖t (h + f₁) - t (h + f₂)‖ :=
          add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
    _ = (‖lamCRV‖ * dist f₁ f₂) * ‖t (h + f₁)‖ + ‖u₂‖ * ‖t (h + f₁) - t (h + f₂)‖ := by
          rw [hu_diff, norm_smul, dist_eq_norm]
    _ ≤ (‖lamCRV‖ * dist f₁ f₂) * (‖t h‖ + (K : ℝ) * qCRV) +
          (‖lamHDV‖ * ‖h‖ + ‖lamCRV‖ * qCRV) * ((K : ℝ) * dist f₁ f₂) := by gcongr
    _ = ↑(‖lamCRV‖₊ * (‖t h‖₊ + K * ‖qCRV‖₊) +
          (‖lamHDV‖₊ * ‖h‖₊ + ‖lamCRV‖₊ * ‖qCRV‖₊) * K) * dist f₁ f₂ := by
          simp only [NNReal.coe_add, NNReal.coe_mul, coe_nnNorm, Real.norm_of_nonneg hq]
          ring

end FleetObjective

/-! ### 3. Route and link fleet assignment operators -/

section RouteOperators

variable {ι : Type*} [Fintype ι]

/-- Route fleet assignment operator `G(h)`: global minimizers of `fleetObj lamHDV lamCRV t h` over
the feasible route-flow simplex `feasibleFlows ι qCRV`. -/
noncomputable def routeFleetAssign (lamHDV lamCRV qCRV : ℝ)
    (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (h : EuclideanSpace ℝ ι) :
    Set (EuclideanSpace ℝ ι) :=
  {f ∈ feasibleFlows ι qCRV | IsMinOn (fleetObj lamHDV lamCRV t h) (feasibleFlows ι qCRV) f}

theorem routeFleetAssign_def (lamHDV lamCRV qCRV : ℝ)
    (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (h : EuclideanSpace ℝ ι) :
    routeFleetAssign lamHDV lamCRV qCRV t h =
      {f ∈ feasibleFlows ι qCRV |
        IsMinOn (fleetObj lamHDV lamCRV t h) (feasibleFlows ι qCRV) f} := rfl

@[simp, grind =]
theorem mem_routeFleetAssign_iff {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {h f : EuclideanSpace ℝ ι} :
    f ∈ routeFleetAssign lamHDV lamCRV qCRV t h ↔
      f ∈ feasibleFlows ι qCRV ∧ IsMinOn (fleetObj lamHDV lamCRV t h) (feasibleFlows ι qCRV) f :=
  Iff.rfl

/-- Explicit pointwise-inequality characterization of membership in `routeFleetAssign`. -/
theorem mem_routeFleetAssign_iff_forall {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {h f : EuclideanSpace ℝ ι} :
    f ∈ routeFleetAssign lamHDV lamCRV qCRV t h ↔
      f ∈ feasibleFlows ι qCRV ∧
        ∀ f' ∈ feasibleFlows ι qCRV,
          fleetObj lamHDV lamCRV t h f ≤ fleetObj lamHDV lamCRV t h f' := by
  rw [mem_routeFleetAssign_iff, isMinOn_iff]

/-- Every route fleet assignment belongs to `feasibleFlows ι qCRV`. -/
theorem routeFleetAssign_subset_feasibleFlows (lamHDV lamCRV qCRV : ℝ)
    (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (h : EuclideanSpace ℝ ι) :
    routeFleetAssign lamHDV lamCRV qCRV t h ⊆ feasibleFlows ι qCRV :=
  fun _ hf ↦ hf.1

/-- Local route fleet assignment operator: local minimizers of `fleetObj lamHDV lamCRV t h` within
`feasibleFlows ι qCRV`. -/
noncomputable def localRouteFleetAssign (lamHDV lamCRV qCRV : ℝ)
    (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (h : EuclideanSpace ℝ ι) :
    Set (EuclideanSpace ℝ ι) :=
  {f ∈ feasibleFlows ι qCRV | IsLocalMinOn (fleetObj lamHDV lamCRV t h) (feasibleFlows ι qCRV) f}

theorem localRouteFleetAssign_def (lamHDV lamCRV qCRV : ℝ)
    (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (h : EuclideanSpace ℝ ι) :
    localRouteFleetAssign lamHDV lamCRV qCRV t h =
      {f ∈ feasibleFlows ι qCRV |
        IsLocalMinOn (fleetObj lamHDV lamCRV t h) (feasibleFlows ι qCRV) f} := rfl

@[simp, grind =]
theorem mem_localRouteFleetAssign_iff {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {h f : EuclideanSpace ℝ ι} :
    f ∈ localRouteFleetAssign lamHDV lamCRV qCRV t h ↔
      f ∈ feasibleFlows ι qCRV ∧
        IsLocalMinOn (fleetObj lamHDV lamCRV t h) (feasibleFlows ι qCRV) f :=
  Iff.rfl

/-- Every global route fleet minimizer is a local route fleet minimizer. -/
theorem routeFleetAssign_subset_localRouteFleetAssign (lamHDV lamCRV qCRV : ℝ)
    (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (h : EuclideanSpace ℝ ι) :
    routeFleetAssign lamHDV lamCRV qCRV t h ⊆ localRouteFleetAssign lamHDV lamCRV qCRV t h :=
  fun _ hf ↦ ⟨hf.1, hf.2.isLocalMinOn⟩

/-- Total-flow operator `H(h) = h + G(h)` mapping an HDV route flow `h` to the set of resulting
combined flows `h + f` as `f` ranges over `routeFleetAssign lamHDV lamCRV qCRV t h`. -/
noncomputable def totalFlowAssign (lamHDV lamCRV qCRV : ℝ)
    (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (h : EuclideanSpace ℝ ι) :
    Set (EuclideanSpace ℝ ι) :=
  (h + ·) '' routeFleetAssign lamHDV lamCRV qCRV t h

theorem totalFlowAssign_def (lamHDV lamCRV qCRV : ℝ)
    (t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (h : EuclideanSpace ℝ ι) :
    totalFlowAssign lamHDV lamCRV qCRV t h =
      (h + ·) '' routeFleetAssign lamHDV lamCRV qCRV t h := rfl

@[simp, grind =]
theorem mem_totalFlowAssign_iff {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {h q : EuclideanSpace ℝ ι} :
    q ∈ totalFlowAssign lamHDV lamCRV qCRV t h ↔
      q - h ∈ routeFleetAssign lamHDV lamCRV qCRV t h := by
  rw [totalFlowAssign_def]
  exact ⟨by rintro ⟨f, hf, rfl⟩; simpa [add_sub_cancel_left] using hf,
    fun hq ↦ ⟨q - h, hq, add_sub_cancel h q⟩⟩

/-- Existential characterization of membership in `totalFlowAssign`. -/
theorem mem_totalFlowAssign_iff_exists {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {h q : EuclideanSpace ℝ ι} :
    q ∈ totalFlowAssign lamHDV lamCRV qCRV t h ↔
      ∃ f ∈ routeFleetAssign lamHDV lamCRV qCRV t h, h + f = q :=
  Iff.rfl

/-- For a continuous route delay map `t`, nonempty index set `ι`, and `0 ≤ qCRV`, the route fleet
assignment set `routeFleetAssign lamHDV lamCRV qCRV t h` is nonempty for every HDV flow `h`. -/
theorem routeFleetAssign_nonempty [Nonempty ι] {qCRV : ℝ} (hq : 0 ≤ qCRV) (lamHDV lamCRV : ℝ)
    {t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (ht : Continuous t)
    (h : EuclideanSpace ℝ ι) :
    (routeFleetAssign lamHDV lamCRV qCRV t h).Nonempty := by
  obtain ⟨f, hf, hmin⟩ := (isCompact_feasibleFlows ι qCRV).exists_isMinOn
    ((feasibleFlows_nonempty_iff ι qCRV).mpr hq)
    (continuous_fleetObj lamHDV lamCRV ht h).continuousOn
  exact ⟨f, hf, hmin⟩

/-- For a route delay map `t` continuous on `{q | IsNonnegFlow q}`, nonempty index set `ι`,
`0 ≤ qCRV`, and nonnegative HDV flow `h`, `routeFleetAssign lamHDV lamCRV qCRV t h` is nonempty. -/
theorem routeFleetAssign_nonempty_of_continuousOn [Nonempty ι] {qCRV : ℝ} (hq : 0 ≤ qCRV)
    (lamHDV lamCRV : ℝ) {t : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (ht : ContinuousOn t {q | IsNonnegFlow q}) {h : EuclideanSpace ℝ ι} (hh : IsNonnegFlow h) :
    (routeFleetAssign lamHDV lamCRV qCRV t h).Nonempty := by
  have hcont : ContinuousOn (fleetObj lamHDV lamCRV t h) (feasibleFlows ι qCRV) :=
    continuousOn_fleetObj lamHDV lamCRV (ht.mono fun _ ⟨f, hf, heq⟩ ↦ heq ▸ hh.add hf.1)
  obtain ⟨f, hf, hmin⟩ := (isCompact_feasibleFlows ι qCRV).exists_isMinOn
    ((feasibleFlows_nonempty_iff ι qCRV).mpr hq) hcont
  exact ⟨f, hf, hmin⟩

end RouteOperators

section IncidenceAndIndepVec

/-- A matrix `I : Matrix R A ℝ` is a `{0, 1}`-valued route-link incidence matrix. -/
def IsIncidenceMatrix {R A : Type*} (I : Matrix R A ℝ) : Prop := ∀ r α, I r α = 0 ∨ I r α = 1

theorem isIncidenceMatrix_def {R A : Type*} (I : Matrix R A ℝ) :
    IsIncidenceMatrix I = ∀ r α, I r α = 0 ∨ I r α = 1 := rfl

@[simp, grind =]
theorem isIncidenceMatrix_iff {R A : Type*} {I : Matrix R A ℝ} :
    IsIncidenceMatrix I ↔ ∀ r α, I r α = 0 ∨ I r α = 1 := Iff.rfl

/-- Every entry of a `{0, 1}` incidence matrix is nonnegative. -/
theorem IsIncidenceMatrix.entry_nonneg {R A : Type*} {I : Matrix R A ℝ}
    (hI : IsIncidenceMatrix I) (r : R) (α : A) : 0 ≤ I r α := by
  rcases hI r α with h | h <;> simp [h]

/-- Separable (independent) link delay vector field `(indepLinkDelayVec τ a)_α = τ α a_α`. -/
def indepLinkDelayVec {A : Type*} (τ : A → ℝ → ℝ) (a : EuclideanSpace ℝ A) :
    EuclideanSpace ℝ A :=
  toLp 2 (fun α ↦ τ α (a.ofLp α))

theorem indepLinkDelayVec_def {A : Type*} (τ : A → ℝ → ℝ) (a : EuclideanSpace ℝ A) :
    indepLinkDelayVec τ a = toLp 2 (fun α ↦ τ α (a.ofLp α)) := rfl

@[simp, grind =]
theorem indepLinkDelayVec_ofLp_apply {A : Type*} (τ : A → ℝ → ℝ)
    (a : EuclideanSpace ℝ A) (α : A) :
    (indepLinkDelayVec τ a).ofLp α = τ α (a.ofLp α) := rfl

/-- Continuity of `indepLinkDelayVec τ` when every coordinate link delay `τ α` is continuous. -/
theorem continuous_indepLinkDelayVec {A : Type*} {τ : A → ℝ → ℝ}
    (hτ : ∀ α, Continuous (τ α)) : Continuous (indepLinkDelayVec τ) :=
  (PiLp.continuous_toLp 2 (fun _ : A ↦ ℝ)).comp
    (continuous_pi fun α ↦ (hτ α).comp (PiLp.continuous_apply 2 (fun _ : A ↦ ℝ) α))

end IncidenceAndIndepVec

section LinkOperators

variable {R A : Type*} [Fintype R] [Fintype A]

/-- Route-flow to link-flow conversion operator `Λ : EuclideanSpace ℝ R →L[ℝ] EuclideanSpace ℝ A`
given by `(Λ q)_α = ∑ r, I r α * q_r`. -/
noncomputable def routeToLink (I : Matrix R A ℝ) : EuclideanSpace ℝ R →L[ℝ] EuclideanSpace ℝ A :=
  LinearMap.toContinuousLinearMap
    { toFun := fun q ↦ toLp 2 (fun α ↦ ∑ r, I r α * q.ofLp r)
      map_add' := fun p q ↦ by ext α; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c q ↦ by ext α; simp [mul_left_comm, Finset.mul_sum] }

theorem routeToLink_def (I : Matrix R A ℝ) (q : EuclideanSpace ℝ R) :
    routeToLink I q = toLp 2 (fun α ↦ ∑ r, I r α * q.ofLp r) := rfl

@[simp, grind =]
theorem routeToLink_ofLp_apply (I : Matrix R A ℝ) (q : EuclideanSpace ℝ R) (α : A) :
    (routeToLink I q).ofLp α = ∑ r, I r α * q.ofLp r := rfl

/-- Under a `{0, 1}` incidence matrix, `routeToLink I` maps nonnegative route flows to nonnegative
link flows. -/
theorem IsIncidenceMatrix.isNonnegFlow_routeToLink {I : Matrix R A ℝ} (hI : IsIncidenceMatrix I)
    {q : EuclideanSpace ℝ R} (hq : IsNonnegFlow q) : IsNonnegFlow (routeToLink I q) :=
  fun α ↦ Finset.sum_nonneg fun r _ ↦ mul_nonneg (hI.entry_nonneg r α) (hq r)

/-- Route delay map `(depLinkRouteDelay I τ q)_r = ∑ α, I r α * (τ (routeToLink I q))_α` induced by
a general (possibly interdependent) link delay vector field `τ`. -/
noncomputable def depLinkRouteDelay (I : Matrix R A ℝ)
    (τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A) (q : EuclideanSpace ℝ R) :
    EuclideanSpace ℝ R :=
  toLp 2 (fun r ↦ ∑ α, I r α * (τ (routeToLink I q)).ofLp α)

theorem depLinkRouteDelay_def (I : Matrix R A ℝ)
    (τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A) (q : EuclideanSpace ℝ R) :
    depLinkRouteDelay I τ q = toLp 2 (fun r ↦ ∑ α, I r α * (τ (routeToLink I q)).ofLp α) := rfl

@[simp, grind =]
theorem depLinkRouteDelay_ofLp_apply (I : Matrix R A ℝ)
    (τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A) (q : EuclideanSpace ℝ R) (r : R) :
    (depLinkRouteDelay I τ q).ofLp r = ∑ α, I r α * (τ (routeToLink I q)).ofLp α := rfl

/-- Adjoint identity `⟨u, depLinkRouteDelay I τ q⟩ = ⟨routeToLink I u, τ (routeToLink I q)⟩`
relating route-space and link-space travel-time inner products. -/
theorem inner_depLinkRouteDelay_eq (I : Matrix R A ℝ)
    (τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A) (u q : EuclideanSpace ℝ R) :
    inner ℝ u (depLinkRouteDelay I τ q) = inner ℝ (routeToLink I u) (τ (routeToLink I q)) := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    depLinkRouteDelay_ofLp_apply, routeToLink_ofLp_apply]
  calc
    ∑ r, (∑ α, I r α * (τ (routeToLink I q)).ofLp α) * u.ofLp r
        = ∑ r, ∑ α, (τ (routeToLink I q)).ofLp α * (I r α * u.ofLp r) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun α _ ↦ by ring
    _ = ∑ α, ∑ r, (τ (routeToLink I q)).ofLp α * (I r α * u.ofLp r) := Finset.sum_comm
    _ = ∑ α, (τ (routeToLink I q)).ofLp α * ∑ r, I r α * u.ofLp r :=
          Finset.sum_congr rfl fun α _ ↦ (Finset.mul_sum _ _ _).symm

/-- `depLinkRouteDelay I τ` equals `(routeToLink I).adjoint ∘ τ ∘ routeToLink I`. -/
theorem depLinkRouteDelay_eq_adjoint (I : Matrix R A ℝ)
    (τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A) (q : EuclideanSpace ℝ R) :
    depLinkRouteDelay I τ q = (routeToLink I).adjoint (τ (routeToLink I q)) := by
  refine ext_inner_left ℝ fun u ↦ ?_
  rw [inner_depLinkRouteDelay_eq, ContinuousLinearMap.adjoint_inner_right]

/-- Continuity of `depLinkRouteDelay I τ` from continuity of the link delay map `τ`. -/
theorem continuous_depLinkRouteDelay (I : Matrix R A ℝ)
    {τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A} (hτ : Continuous τ) :
    Continuous (depLinkRouteDelay I τ) := by
  have heq : depLinkRouteDelay I τ = fun q ↦ (routeToLink I).adjoint (τ (routeToLink I q)) :=
    funext (depLinkRouteDelay_eq_adjoint I τ)
  rw [heq]
  exact (routeToLink I).adjoint.continuous.comp (hτ.comp (routeToLink I).continuous)

/-- In a dependent link-additive system, the route-space fleet objective equals the link-space
fleet objective evaluated at the converted link flows `(routeToLink I h, routeToLink I f)`. -/
theorem fleetObj_depLinkRouteDelay_eq (I : Matrix R A ℝ) (lamHDV lamCRV : ℝ)
    (τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A) (h f : EuclideanSpace ℝ R) :
    fleetObj lamHDV lamCRV (depLinkRouteDelay I τ) h f =
      fleetObj lamHDV lamCRV τ (routeToLink I h) (routeToLink I f) := by
  rw [fleetObj_def, fleetObj_def, inner_depLinkRouteDelay_eq, map_add, map_smul, map_smul, map_add]

/-- Separable link-additive route delay map
`(indepLinkRouteDelay I τ q)_r = ∑ α, I r α * τ α ((routeToLink I q)_α)`. -/
noncomputable def indepLinkRouteDelay (I : Matrix R A ℝ) (τ : A → ℝ → ℝ)
    (q : EuclideanSpace ℝ R) : EuclideanSpace ℝ R :=
  depLinkRouteDelay I (indepLinkDelayVec τ) q

theorem indepLinkRouteDelay_def (I : Matrix R A ℝ) (τ : A → ℝ → ℝ) :
    indepLinkRouteDelay I τ = depLinkRouteDelay I (indepLinkDelayVec τ) := rfl

@[simp, grind =]
theorem indepLinkRouteDelay_ofLp_apply (I : Matrix R A ℝ) (τ : A → ℝ → ℝ)
    (q : EuclideanSpace ℝ R) (r : R) :
    (indepLinkRouteDelay I τ q).ofLp r = ∑ α, I r α * τ α ((routeToLink I q).ofLp α) := rfl

/-- Link-sum expansion of `fleetObj` in a separable link-additive travel system. -/
theorem fleetObj_indepLinkRouteDelay_eq (I : Matrix R A ℝ) (lamHDV lamCRV : ℝ)
    (τ : A → ℝ → ℝ) (h f : EuclideanSpace ℝ R) :
    fleetObj lamHDV lamCRV (indepLinkRouteDelay I τ) h f =
      ∑ α, (lamHDV * (routeToLink I h).ofLp α + lamCRV * (routeToLink I f).ofLp α) *
        τ α ((routeToLink I h).ofLp α + (routeToLink I f).ofLp α) := by
  rw [indepLinkRouteDelay_def, fleetObj_depLinkRouteDelay_eq, fleetObj_eq_sum]; simp

/-- Realizable fleet link flows `Λ(feasibleFlows R qCRV)` arising from feasible fleet route flows
of total size `qCRV`. -/
noncomputable def feasibleLinkFlows (I : Matrix R A ℝ) (qCRV : ℝ) : Set (EuclideanSpace ℝ A) :=
  routeToLink I '' feasibleFlows R qCRV

theorem feasibleLinkFlows_def (I : Matrix R A ℝ) (qCRV : ℝ) :
    feasibleLinkFlows I qCRV = routeToLink I '' feasibleFlows R qCRV := rfl

@[simp, grind =]
theorem mem_feasibleLinkFlows_iff {I : Matrix R A ℝ} {qCRV : ℝ} {φ : EuclideanSpace ℝ A} :
    φ ∈ feasibleLinkFlows I qCRV ↔ ∃ f ∈ feasibleFlows R qCRV, routeToLink I f = φ := Iff.rfl

/-- Under a `{0, 1}` incidence matrix, every realizable fleet link flow is componentwise
nonnegative. -/
theorem IsIncidenceMatrix.isNonnegFlow_of_mem_feasibleLinkFlows
    {I : Matrix R A ℝ} (hI : IsIncidenceMatrix I) {qCRV : ℝ} {φ : EuclideanSpace ℝ A}
    (hφ : φ ∈ feasibleLinkFlows I qCRV) : IsNonnegFlow φ := by
  rcases hφ with ⟨f, hf, rfl⟩
  exact hI.isNonnegFlow_routeToLink hf.1

/-- Link fleet assignment operator `Γ(η)`: global minimizers of the link-space fleet objective
`fleetObj lamHDV lamCRV τ η` over `feasibleLinkFlows I qCRV`. -/
noncomputable def linkFleetAssign (I : Matrix R A ℝ) (lamHDV lamCRV qCRV : ℝ)
    (τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A) (η : EuclideanSpace ℝ A) :
    Set (EuclideanSpace ℝ A) :=
  {φ ∈ feasibleLinkFlows I qCRV |
    IsMinOn (fleetObj lamHDV lamCRV τ η) (feasibleLinkFlows I qCRV) φ}

theorem linkFleetAssign_def (I : Matrix R A ℝ) (lamHDV lamCRV qCRV : ℝ)
    (τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A) (η : EuclideanSpace ℝ A) :
    linkFleetAssign I lamHDV lamCRV qCRV τ η =
      {φ ∈ feasibleLinkFlows I qCRV |
        IsMinOn (fleetObj lamHDV lamCRV τ η) (feasibleLinkFlows I qCRV) φ} := rfl

@[simp, grind =]
theorem mem_linkFleetAssign_iff {I : Matrix R A ℝ} {lamHDV lamCRV qCRV : ℝ}
    {τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A} {η φ : EuclideanSpace ℝ A} :
    φ ∈ linkFleetAssign I lamHDV lamCRV qCRV τ η ↔
      φ ∈ feasibleLinkFlows I qCRV ∧
        IsMinOn (fleetObj lamHDV lamCRV τ η) (feasibleLinkFlows I qCRV) φ := Iff.rfl

/-- The set `feasibleLinkFlows I qCRV` of realizable fleet link flows is convex. -/
theorem convex_feasibleLinkFlows (I : Matrix R A ℝ) (qCRV : ℝ) :
    Convex ℝ (feasibleLinkFlows I qCRV) :=
  (convex_feasibleFlows R qCRV).linear_image (routeToLink I).toLinearMap

/-- The set `feasibleLinkFlows I qCRV` of realizable fleet link flows is compact. -/
theorem isCompact_feasibleLinkFlows (I : Matrix R A ℝ) (qCRV : ℝ) :
    IsCompact (feasibleLinkFlows I qCRV) :=
  (isCompact_feasibleFlows R qCRV).image (routeToLink I).continuous

/-- On a nonempty route set `R`, `feasibleLinkFlows I qCRV` is nonempty if and only if
`0 ≤ qCRV`. -/
theorem feasibleLinkFlows_nonempty_iff [Nonempty R] (I : Matrix R A ℝ) (qCRV : ℝ) :
    (feasibleLinkFlows I qCRV).Nonempty ↔ 0 ≤ qCRV := by
  rw [feasibleLinkFlows_def, Set.image_nonempty, feasibleFlows_nonempty_iff]

/-- For a continuous link delay map `τ`, nonempty route set `R`, and `0 ≤ qCRV`, the link fleet
assignment set `linkFleetAssign I lamHDV lamCRV qCRV τ η` is nonempty for every `η`. -/
theorem linkFleetAssign_nonempty [Nonempty R] (I : Matrix R A ℝ) {qCRV : ℝ} (hq : 0 ≤ qCRV)
    (lamHDV lamCRV : ℝ) {τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A} (hτ : Continuous τ)
    (η : EuclideanSpace ℝ A) :
    (linkFleetAssign I lamHDV lamCRV qCRV τ η).Nonempty := by
  obtain ⟨φ, hφ, hmin⟩ := (isCompact_feasibleLinkFlows I qCRV).exists_isMinOn
    ((feasibleLinkFlows_nonempty_iff I qCRV).mpr hq)
    (continuous_fleetObj lamHDV lamCRV hτ η).continuousOn
  exact ⟨φ, hφ, hmin⟩

/-- Under a `{0, 1}` incidence matrix `I`, nonempty route set `R`, `0 ≤ qCRV`, link delay map `τ`
continuous on `{a | IsNonnegFlow a}`, and nonnegative HDV link flow `η`, the link fleet assignment
set `linkFleetAssign I lamHDV lamCRV qCRV τ η` is nonempty. -/
theorem linkFleetAssign_nonempty_of_continuousOn [Nonempty R] {I : Matrix R A ℝ}
    (hI : IsIncidenceMatrix I) {qCRV : ℝ} (hq : 0 ≤ qCRV) (lamHDV lamCRV : ℝ)
    {τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A} (hτ : ContinuousOn τ {a | IsNonnegFlow a})
    {η : EuclideanSpace ℝ A} (hη : IsNonnegFlow η) :
    (linkFleetAssign I lamHDV lamCRV qCRV τ η).Nonempty := by
  have hcont : ContinuousOn (fleetObj lamHDV lamCRV τ η) (feasibleLinkFlows I qCRV) :=
    continuousOn_fleetObj lamHDV lamCRV
      (hτ.mono fun _ ⟨φ, hφ, heq⟩ ↦ heq ▸ hη.add (hI.isNonnegFlow_of_mem_feasibleLinkFlows hφ))
  obtain ⟨φ, hφ, hmin⟩ := (isCompact_feasibleLinkFlows I qCRV).exists_isMinOn
    ((feasibleLinkFlows_nonempty_iff I qCRV).mpr hq) hcont
  exact ⟨φ, hφ, hmin⟩

/-- At any realizable HDV link flow `routeToLink I h`, the link fleet assignment set equals the
image under `routeToLink I` of the route fleet assignment set for `depLinkRouteDelay I τ`. -/
theorem linkFleetAssign_routeToLink_eq (I : Matrix R A ℝ) (lamHDV lamCRV qCRV : ℝ)
    (τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A) (h : EuclideanSpace ℝ R) :
    linkFleetAssign I lamHDV lamCRV qCRV τ (routeToLink I h) =
      routeToLink I '' routeFleetAssign lamHDV lamCRV qCRV (depLinkRouteDelay I τ) h := by
  ext φ
  simp only [mem_linkFleetAssign_iff, isMinOn_iff, mem_feasibleLinkFlows_iff, Set.mem_image,
    mem_routeFleetAssign_iff_forall]
  constructor
  · rintro ⟨⟨f, hf, rfl⟩, hmin⟩
    refine ⟨f, ⟨hf, fun f' hf' ↦ ?_⟩, rfl⟩
    rw [fleetObj_depLinkRouteDelay_eq, fleetObj_depLinkRouteDelay_eq]
    exact hmin (routeToLink I f') ⟨f', hf', rfl⟩
  · rintro ⟨f, ⟨hf, hmin⟩, rfl⟩
    refine ⟨⟨f, hf, rfl⟩, ?_⟩
    rintro _ ⟨f', hf', rfl⟩
    rw [← fleetObj_depLinkRouteDelay_eq, ← fleetObj_depLinkRouteDelay_eq]
    exact hmin f' hf'

/-- If the route fleet assignment set at `h` under `depLinkRouteDelay I τ` is a singleton `{f}`,
then the corresponding link fleet assignment set at `routeToLink I h` is `{routeToLink I f}`. -/
theorem linkFleetAssign_eq_singleton_of_routeFleetAssign_eq_singleton
    (I : Matrix R A ℝ) (lamHDV lamCRV qCRV : ℝ)
    (τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A) {h f : EuclideanSpace ℝ R}
    (hG : routeFleetAssign lamHDV lamCRV qCRV (depLinkRouteDelay I τ) h = {f}) :
    linkFleetAssign I lamHDV lamCRV qCRV τ (routeToLink I h) = {routeToLink I f} := by
  rw [linkFleetAssign_routeToLink_eq, hG, Set.image_singleton]

end LinkOperators

/-! ### 4. Strict local minimizers and forward continuity -/

section ForwardContinuity

variable {R : Type*} [Fintype R]

/-- `f` is a strict local minimizer of `fleetObj lamHDV lamCRV t h` on `feasibleFlows R qCRV`. -/
def IsStrictLocalFleetMin (lamHDV lamCRV qCRV : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (h f : EuclideanSpace ℝ R) : Prop :=
  f ∈ feasibleFlows R qCRV ∧
    ∃ ε > 0, ∀ f' ∈ feasibleFlows R qCRV, f' ≠ f → ‖f' - f‖ < ε →
      fleetObj lamHDV lamCRV t h f < fleetObj lamHDV lamCRV t h f'

theorem isStrictLocalFleetMin_def (lamHDV lamCRV qCRV : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (h f : EuclideanSpace ℝ R) :
    IsStrictLocalFleetMin lamHDV lamCRV qCRV t h f =
      (f ∈ feasibleFlows R qCRV ∧
        ∃ ε > 0, ∀ f' ∈ feasibleFlows R qCRV, f' ≠ f → ‖f' - f‖ < ε →
          fleetObj lamHDV lamCRV t h f < fleetObj lamHDV lamCRV t h f') := rfl

@[simp, grind =]
theorem isStrictLocalFleetMin_iff {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {h f : EuclideanSpace ℝ R} :
    IsStrictLocalFleetMin lamHDV lamCRV qCRV t h f ↔
      f ∈ feasibleFlows R qCRV ∧
        ∃ ε > 0, ∀ f' ∈ feasibleFlows R qCRV, f' ≠ f → ‖f' - f‖ < ε →
          fleetObj lamHDV lamCRV t h f < fleetObj lamHDV lamCRV t h f' := Iff.rfl

/-- Every strict local fleet minimizer belongs to `localRouteFleetAssign`. -/
theorem IsStrictLocalFleetMin.mem_localRouteFleetAssign {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {h f : EuclideanSpace ℝ R}
    (hmin : IsStrictLocalFleetMin lamHDV lamCRV qCRV t h f) :
    f ∈ localRouteFleetAssign lamHDV lamCRV qCRV t h := by
  rcases hmin with ⟨hf, ε, hε, hlt⟩
  refine ⟨hf, ?_⟩
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds f hε] with f' hf'_ball hf'_feas
  by_cases hne : f' = f
  · subst hne; exact le_rfl
  · exact (hlt f' hf'_feas hne (Metric.mem_ball.mp hf'_ball)).le

/-- Restricted route fleet assignment operator `G^{loc, K}(h)`: global minimizers of
`fleetObj lamHDV lamCRV t h` over a prescribed subset `K` of route flows. -/
noncomputable def restrictedRouteFleetAssign (K : Set (EuclideanSpace ℝ R))
    (lamHDV lamCRV : ℝ) (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R)
    (h : EuclideanSpace ℝ R) : Set (EuclideanSpace ℝ R) :=
  {f ∈ K | IsMinOn (fleetObj lamHDV lamCRV t h) K f}

theorem restrictedRouteFleetAssign_def (K : Set (EuclideanSpace ℝ R))
    (lamHDV lamCRV : ℝ) (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R)
    (h : EuclideanSpace ℝ R) :
    restrictedRouteFleetAssign K lamHDV lamCRV t h =
      {f ∈ K | IsMinOn (fleetObj lamHDV lamCRV t h) K f} := rfl

@[simp, grind =]
theorem mem_restrictedRouteFleetAssign_iff {K : Set (EuclideanSpace ℝ R)}
    {lamHDV lamCRV : ℝ} {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R}
    {h f : EuclideanSpace ℝ R} :
    f ∈ restrictedRouteFleetAssign K lamHDV lamCRV t h ↔
      f ∈ K ∧ IsMinOn (fleetObj lamHDV lamCRV t h) K f := Iff.rfl

@[simp]
theorem restrictedRouteFleetAssign_feasibleFlows (lamHDV lamCRV qCRV : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (h : EuclideanSpace ℝ R) :
    restrictedRouteFleetAssign (feasibleFlows R qCRV) lamHDV lamCRV t h =
      routeFleetAssign lamHDV lamCRV qCRV t h := rfl

/-- If `f ∈ K` strictly minimizes `fleetObj lamHDV lamCRV t h` on `K`, then
`restrictedRouteFleetAssign K lamHDV lamCRV t h = {f}`. -/
theorem restrictedRouteFleetAssign_eq_singleton_of_strict {K : Set (EuclideanSpace ℝ R)}
    {lamHDV lamCRV : ℝ} {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R}
    {h f : EuclideanSpace ℝ R} (hfK : f ∈ K)
    (hstrict : ∀ f' ∈ K, f' ≠ f → fleetObj lamHDV lamCRV t h f < fleetObj lamHDV lamCRV t h f') :
    restrictedRouteFleetAssign K lamHDV lamCRV t h = {f} := by
  ext f'
  simp only [mem_restrictedRouteFleetAssign_iff, isMinOn_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hf'K, hmin⟩
    by_contra hne
    exact (hstrict f' hf'K hne).not_ge (hmin f hfK)
  · rintro rfl
    refine ⟨hfK, fun g hgK ↦ ?_⟩
    by_cases hne : g = f'
    · subst hne; exact le_rfl
    · exact (hstrict g hgK hne).le

/-- Every strict local fleet minimizer `f` admits a closed ball intersection
`K = feasibleFlows R qCRV ∩ Metric.closedBall f r` (`r > 0`) on which `f` is the unique strict
minimizer. -/
theorem IsStrictLocalFleetMin.exists_closedBall_neighborhood {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {h f : EuclideanSpace ℝ R}
    (hmin : IsStrictLocalFleetMin lamHDV lamCRV qCRV t h f) :
    ∃ r > 0,
      let K := feasibleFlows R qCRV ∩ Metric.closedBall f r
      K ⊆ feasibleFlows R qCRV ∧
        IsClosed K ∧
        f ∈ K ∧
        (∀ f' ∈ K, f' ≠ f → fleetObj lamHDV lamCRV t h f < fleetObj lamHDV lamCRV t h f') ∧
        restrictedRouteFleetAssign K lamHDV lamCRV t h = {f} := by
  rcases hmin with ⟨hf, ε, hε, hlt⟩
  refine ⟨ε / 2, half_pos hε, ?_⟩
  let K := feasibleFlows R qCRV ∩ Metric.closedBall f (ε / 2)
  have hfK : f ∈ K := ⟨hf, Metric.mem_closedBall_self (half_pos hε).le⟩
  have hstrict :
      ∀ f' ∈ K, f' ≠ f → fleetObj lamHDV lamCRV t h f < fleetObj lamHDV lamCRV t h f' := by
    intro f' hf'K hne
    have hle : ‖f' - f‖ ≤ ε / 2 := by simpa [dist_eq_norm] using Metric.mem_closedBall.mp hf'K.2
    exact hlt f' hf'K.1 hne (by linarith)
  exact ⟨Set.inter_subset_left,
    (isClosed_feasibleFlows R qCRV).inter Metric.isClosed_closedBall,
    hfK, hstrict, restrictedRouteFleetAssign_eq_singleton_of_strict hfK hstrict⟩

private theorem eventually_norm_sub_lt_restricted_aux
    {P K : Set (EuclideanSpace ℝ R)} {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R}
    (ht : ContinuousOn t
      ((fun p : EuclideanSpace ℝ R × EuclideanSpace ℝ R ↦ p.1 + p.2) '' (P ×ˢ K)))
    (hKsub : K ⊆ feasibleFlows R qCRV) (hKclosed : IsClosed K)
    {h f : EuclideanSpace ℝ R} (hh : h ∈ P) (hfK : f ∈ K)
    (hstrict : ∀ f' ∈ K, f' ≠ f → fleetObj lamHDV lamCRV t h f < fleetObj lamHDV lamCRV t h f')
    {hSeq : ℕ → EuclideanSpace ℝ R} (hhSeq : ∀ n, hSeq n ∈ P) (hlim : Tendsto hSeq atTop (𝓝 h)) :
    (∀ n, (restrictedRouteFleetAssign K lamHDV lamCRV t (hSeq n)).Nonempty) ∧
      ∀ δ > 0, ∀ᶠ n in atTop,
        ∀ fn ∈ restrictedRouteFleetAssign K lamHDV lamCRV t (hSeq n), ‖fn - f‖ < δ := by
  have hKcompact : IsCompact K :=
    (isCompact_feasibleFlows R qCRV).of_isClosed_subset hKclosed hKsub
  refine ⟨fun n ↦ ?_, fun δ hδ ↦ ?_⟩
  · have hcont : ContinuousOn (fleetObj lamHDV lamCRV t (hSeq n)) K :=
      continuousOn_fleetObj lamHDV lamCRV
        (ht.mono fun _ ⟨g, hg, heq⟩ ↦ ⟨(hSeq n, g), ⟨hhSeq n, hg⟩, heq⟩)
    obtain ⟨fn, hfnK, hfnMin⟩ := hKcompact.exists_isMinOn ⟨f, hfK⟩ hcont
    exact ⟨fn, hfnK, hfnMin⟩
  · classical
    let S : Set (EuclideanSpace ℝ R) := K \ Metric.ball f δ
    let ψ : EuclideanSpace ℝ R × EuclideanSpace ℝ R → ℝ :=
      fun p ↦ fleetObj lamHDV lamCRV t p.1 p.2
    let g : EuclideanSpace ℝ R × EuclideanSpace ℝ R → EuclideanSpace ℝ R × EuclideanSpace ℝ R :=
      fun p ↦ (p.1, f)
    let Φ : EuclideanSpace ℝ R × EuclideanSpace ℝ R → ℝ := fun p ↦ ψ p - ψ (g p)
    have hψ : ContinuousOn ψ (P ×ˢ K) := continuousOn_fleetObj_uncurry lamHDV lamCRV ht
    have hg : Continuous g := continuous_fst.prodMk continuous_const
    have hΦcont : ContinuousOn Φ (P ×ˢ K) :=
      hψ.sub (hψ.comp hg.continuousOn fun _ hp ↦ ⟨hp.1, hfK⟩)
    have hnhds : ∀ x : S, ∃ U V : Set (EuclideanSpace ℝ R),
        IsOpen U ∧ IsOpen V ∧ h ∈ U ∧ (x : EuclideanSpace ℝ R) ∈ V ∧
          (U ×ˢ V) ∩ (P ×ˢ K) ⊆ {p | 0 < Φ p} := by
      rintro ⟨x, hxK, hxball⟩
      have hxne : x ≠ f := fun hxf ↦ hxball (hxf ▸ Metric.mem_ball_self hδ)
      have hmem := hΦcont (h, x) ⟨hh, hxK⟩ (isOpen_Ioi.mem_nhds (sub_pos.mpr (hstrict x hxK hxne)))
      obtain ⟨W, hWopen, hhxW, hWsub⟩ := mem_nhdsWithin.mp hmem
      obtain ⟨U, V, hU, hV, hhU, hxV, hUV⟩ := isOpen_prod_iff.mp hWopen h x hhxW
      exact ⟨U, V, hU, hV, hhU, hxV, (Set.inter_subset_inter_left _ hUV).trans hWsub⟩
    choose U V hUopen hVopen hhU hxV hUV using hnhds
    obtain ⟨F, hFcover⟩ := (hKcompact.diff Metric.isOpen_ball).elim_finite_subcover V hVopen
      fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩
    have hUmem : (⋂ x ∈ F, U x) ∈ 𝓝 h :=
      (isOpen_biInter_finset fun x _ ↦ hUopen x).mem_nhds (Set.mem_iInter₂.mpr fun x _ ↦ hhU x)
    filter_upwards [hlim.eventually hUmem] with n hn fn hfn
    by_contra hnot
    have hfnS : fn ∈ S := ⟨hfn.1, by simpa [Metric.mem_ball, dist_eq_norm] using hnot⟩
    obtain ⟨x, hxF, hfnV⟩ := Set.mem_iUnion₂.mp (hFcover hfnS)
    have hpos : 0 < Φ (hSeq n, fn) :=
      hUV x ⟨⟨Set.mem_iInter₂.mp hn x hxF, hfnV⟩, ⟨hhSeq n, hfn.1⟩⟩
    exact (sub_pos.mp hpos).not_ge (isMinOn_iff.mp hfn.2 f hfK)

/-- Forward stability of `restrictedRouteFleetAssign` around a strict minimizer on a closed subset
`K ⊆ feasibleFlows R qCRV`: for any sequence `hSeq → h`, each restricted assignment set is
nonempty and eventually contained in every `δ`-ball around `f`. -/
theorem eventually_norm_sub_lt_of_mem_restrictedRouteFleetAssign
    {K : Set (EuclideanSpace ℝ R)} {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : Continuous t)
    (hKsub : K ⊆ feasibleFlows R qCRV) (hKclosed : IsClosed K)
    {h f : EuclideanSpace ℝ R} (hfK : f ∈ K)
    (hstrict : ∀ f' ∈ K, f' ≠ f → fleetObj lamHDV lamCRV t h f < fleetObj lamHDV lamCRV t h f')
    {hSeq : ℕ → EuclideanSpace ℝ R} (hlim : Tendsto hSeq atTop (𝓝 h)) :
    (∀ n, (restrictedRouteFleetAssign K lamHDV lamCRV t (hSeq n)).Nonempty) ∧
      ∀ δ > 0, ∀ᶠ n in atTop,
        ∀ fn ∈ restrictedRouteFleetAssign K lamHDV lamCRV t (hSeq n), ‖fn - f‖ < δ :=
  eventually_norm_sub_lt_restricted_aux ht.continuousOn hKsub hKclosed (Set.mem_univ h) hfK
    hstrict (fun n ↦ Set.mem_univ (hSeq n)) hlim

/-- Nonnegative-orthant forward stability of `restrictedRouteFleetAssign` around a strict minimizer
on a closed subset `K ⊆ feasibleFlows R qCRV`: when `t` is continuous on `{q | IsNonnegFlow q}` and
`hSeq → h` within nonnegative HDV flows, each restricted assignment set is nonempty and eventually
contained in every `δ`-ball around `f`. -/
theorem eventually_norm_sub_lt_of_mem_restrictedRouteFleetAssign_of_continuousOn
    {K : Set (EuclideanSpace ℝ R)} {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : ContinuousOn t {q | IsNonnegFlow q})
    (hKsub : K ⊆ feasibleFlows R qCRV) (hKclosed : IsClosed K)
    {h f : EuclideanSpace ℝ R} (hh : IsNonnegFlow h) (hfK : f ∈ K)
    (hstrict : ∀ f' ∈ K, f' ≠ f → fleetObj lamHDV lamCRV t h f < fleetObj lamHDV lamCRV t h f')
    {hSeq : ℕ → EuclideanSpace ℝ R} (hhSeq : ∀ n, IsNonnegFlow (hSeq n))
    (hlim : Tendsto hSeq atTop (𝓝 h)) :
    (∀ n, (restrictedRouteFleetAssign K lamHDV lamCRV t (hSeq n)).Nonempty) ∧
      ∀ δ > 0, ∀ᶠ n in atTop,
        ∀ fn ∈ restrictedRouteFleetAssign K lamHDV lamCRV t (hSeq n), ‖fn - f‖ < δ := by
  refine eventually_norm_sub_lt_restricted_aux (P := {q | IsNonnegFlow q}) (ht.mono ?_)
    hKsub hKclosed hh hfK hstrict hhSeq hlim
  rintro _ ⟨⟨p₁, p₂⟩, ⟨hp₁, hp₂⟩, rfl⟩
  exact hp₁.add (hKsub hp₂).1

/-- Any selection `fn n ∈ restrictedRouteFleetAssign K lamHDV lamCRV t (hSeq n)` converges to the
strict minimizer `f` on `K` whenever `hSeq → h` and `t` is continuous. -/
theorem tendsto_selection_of_mem_restrictedRouteFleetAssign
    {K : Set (EuclideanSpace ℝ R)} {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : Continuous t)
    (hKsub : K ⊆ feasibleFlows R qCRV) (hKclosed : IsClosed K)
    {h f : EuclideanSpace ℝ R} (hfK : f ∈ K)
    (hstrict : ∀ f' ∈ K, f' ≠ f → fleetObj lamHDV lamCRV t h f < fleetObj lamHDV lamCRV t h f')
    {hSeq fn : ℕ → EuclideanSpace ℝ R} (hlim : Tendsto hSeq atTop (𝓝 h))
    (hfn : ∀ n, fn n ∈ restrictedRouteFleetAssign K lamHDV lamCRV t (hSeq n)) :
    Tendsto fn atTop (𝓝 f) := by
  have hev := (eventually_norm_sub_lt_of_mem_restrictedRouteFleetAssign
    ht hKsub hKclosed hfK hstrict hlim).2
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev ε hε)
  exact ⟨N, fun n hn ↦ by simpa [dist_eq_norm] using hN n hn (fn n) (hfn n)⟩

/-- Global continuity of the route fleet assignment operator when `routeFleetAssign` at `h` is a
singleton `{f}`: for any `hSeq → h`, `routeFleetAssign` at `hSeq n` is nonempty and eventually
contained in every `δ`-ball around `f`. -/
theorem routeFleetAssign_tendsto_of_eq_singleton {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : Continuous t)
    {h f : EuclideanSpace ℝ R} (huniq : routeFleetAssign lamHDV lamCRV qCRV t h = {f})
    {hSeq : ℕ → EuclideanSpace ℝ R} (hlim : Tendsto hSeq atTop (𝓝 h)) :
    (∀ n, (routeFleetAssign lamHDV lamCRV qCRV t (hSeq n)).Nonempty) ∧
      ∀ δ > 0, ∀ᶠ n in atTop,
        ∀ fn ∈ routeFleetAssign lamHDV lamCRV qCRV t (hSeq n), ‖fn - f‖ < δ := by
  have hf_mem : f ∈ routeFleetAssign lamHDV lamCRV qCRV t h := by simp [huniq]
  have hstrict : ∀ f' ∈ feasibleFlows R qCRV, f' ≠ f →
      fleetObj lamHDV lamCRV t h f < fleetObj lamHDV lamCRV t h f' := by
    intro f' hf' hne
    refine lt_of_le_of_ne (isMinOn_iff.mp hf_mem.2 f' hf') fun heq ↦ hne ?_
    have hf'_mem : f' ∈ routeFleetAssign lamHDV lamCRV qCRV t h :=
      ⟨hf', isMinOn_iff.mpr fun g hg ↦ heq ▸ isMinOn_iff.mp hf_mem.2 g hg⟩
    simpa [huniq] using hf'_mem
  simpa only [restrictedRouteFleetAssign_feasibleFlows] using
    eventually_norm_sub_lt_of_mem_restrictedRouteFleetAssign ht Subset.rfl
      (isClosed_feasibleFlows R qCRV) hf_mem.1 hstrict hlim

/-- Under a unique global route fleet minimizer `routeFleetAssign lamHDV lamCRV qCRV t h = {f}` and
continuous `t`, every selection `fn n ∈ routeFleetAssign lamHDV lamCRV qCRV t (hSeq n)` along
`hSeq → h` converges to `f`. -/
theorem tendsto_selection_of_routeFleetAssign_eq_singleton {lamHDV lamCRV qCRV : ℝ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : Continuous t)
    {h f : EuclideanSpace ℝ R} (huniq : routeFleetAssign lamHDV lamCRV qCRV t h = {f})
    {hSeq fn : ℕ → EuclideanSpace ℝ R} (hlim : Tendsto hSeq atTop (𝓝 h))
    (hfn : ∀ n, fn n ∈ routeFleetAssign lamHDV lamCRV qCRV t (hSeq n)) :
    Tendsto fn atTop (𝓝 f) := by
  have hev := (routeFleetAssign_tendsto_of_eq_singleton ht huniq hlim).2
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hev ε hε)
  exact ⟨N, fun n hn ↦ by simpa [dist_eq_norm] using hN n hn (fn n) (hfn n)⟩

/-- If `fleetObj lamHDV lamCRV t h` is continuous and strictly convex on `feasibleFlows R qCRV`
with `0 ≤ qCRV` and nonempty `R`, then `routeFleetAssign lamHDV lamCRV qCRV t h` is a singleton. -/
theorem exists_routeFleetAssign_eq_singleton_of_strictConvexOn [Nonempty R]
    {lamHDV lamCRV qCRV : ℝ} (hq : 0 ≤ qCRV)
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {h : EuclideanSpace ℝ R}
    (ht : ContinuousOn (fleetObj lamHDV lamCRV t h) (feasibleFlows R qCRV))
    (hconv : StrictConvexOn ℝ (feasibleFlows R qCRV) (fleetObj lamHDV lamCRV t h)) :
    ∃ f, routeFleetAssign lamHDV lamCRV qCRV t h = {f} := by
  obtain ⟨f, hf, hmin⟩ := (isCompact_feasibleFlows R qCRV).exists_isMinOn
    ((feasibleFlows_nonempty_iff R qCRV).mpr hq) ht
  refine ⟨f, Set.eq_singleton_iff_unique_mem.mpr ⟨⟨hf, hmin⟩, fun f' hf' ↦ ?_⟩⟩
  by_contra hne
  let m : EuclideanSpace ℝ R := (1 / 2 : ℝ) • f + (1 / 2 : ℝ) • f'
  have hm_feas : m ∈ feasibleFlows R qCRV :=
    convex_feasibleFlows R qCRV hf hf'.1 (by positivity) (by positivity) (by norm_num)
  have hlt := hconv.2 hf hf'.1 (Ne.symm hne)
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hlt
  have hle₁ : fleetObj lamHDV lamCRV t h f ≤ fleetObj lamHDV lamCRV t h m :=
    isMinOn_iff.mp hmin m hm_feas
  have hle₂ : fleetObj lamHDV lamCRV t h f' ≤ fleetObj lamHDV lamCRV t h m :=
    isMinOn_iff.mp hf'.2 m hm_feas
  dsimp only [m] at hle₁ hle₂
  linarith

end ForwardContinuity

/-! ### 5. Positive-definiteness operators -/

section PositiveDefinite

variable {ι : Type*} [Fintype ι]

/-- A continuous linear operator `L` on `EuclideanSpace ℝ ι` is positive definite (not necessarily
self-adjoint) if `0 < ⟨v, L v⟩` for every nonzero vector `v`. -/
def IsPosDefOp (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) : Prop :=
  ∀ v ≠ 0, 0 < inner ℝ v (L v)

theorem isPosDefOp_def (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    IsPosDefOp L = ∀ v ≠ 0, 0 < inner ℝ v (L v) := rfl

@[simp, grind =]
theorem isPosDefOp_iff {L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} :
    IsPosDefOp L ↔ ∀ v ≠ 0, 0 < inner ℝ v (L v) := Iff.rfl

/-- A continuous linear operator `L` on `EuclideanSpace ℝ ι` is positive definite on zero-sum
feasible directions if `0 < ⟨g, L g⟩` for every nonzero vector `g` with `flowSum g = 0`. -/
def IsZeroSumPosDefOp (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) : Prop :=
  ∀ g ≠ 0, flowSum g = 0 → 0 < inner ℝ g (L g)

theorem isZeroSumPosDefOp_def (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    IsZeroSumPosDefOp L = ∀ g ≠ 0, flowSum g = 0 → 0 < inner ℝ g (L g) := rfl

@[simp, grind =]
theorem isZeroSumPosDefOp_iff {L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι} :
    IsZeroSumPosDefOp L ↔ ∀ g ≠ 0, flowSum g = 0 → 0 < inner ℝ g (L g) := Iff.rfl

/-- Full positive definiteness implies positive definiteness on zero-sum feasible directions. -/
theorem IsPosDefOp.isZeroSumPosDefOp {L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (hL : IsPosDefOp L) : IsZeroSumPosDefOp L :=
  fun g hg _ ↦ hL g hg

private theorem inner_adjoint_eq_self (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ ι) : inner ℝ v (L.adjoint v) = inner ℝ v (L v) := by
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

/-- The quadratic form `⟨v, L v⟩` of any continuous linear operator `L` coincides with that of its
symmetric part `(1 / 2) • (L + L.adjoint)`. -/
theorem inner_eq_inner_symmPart (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (v : EuclideanSpace ℝ ι) :
    inner ℝ v (L v) = inner ℝ v (((1 / 2 : ℝ) • (L + L.adjoint)) v) := by
  change inner ℝ v (L v) = inner ℝ v ((1 / 2 : ℝ) • (L v + L.adjoint v))
  rw [real_inner_smul_right, inner_add_right, inner_adjoint_eq_self]
  ring

/-- Positive definiteness of `L` is equivalent to positive definiteness of its symmetric part
`(1 / 2) • (L + L.adjoint)`. -/
theorem isPosDefOp_iff_symmPart (L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι) :
    IsPosDefOp L ↔ IsPosDefOp ((1 / 2 : ℝ) • (L + L.adjoint)) := by
  simp_rw [isPosDefOp_iff, ← inner_eq_inner_symmPart]

end PositiveDefinite

/-! ### 6. Introductory and operator-image examples -/

section Examples

/-- Under the social strategy `(1, 1)`, if `qSO` minimizes `systemOptCost t` on
`feasibleFlows R qTot`, then for any nonnegative HDV flow `h` with `FlowLE h qSO` and
`flowSum h = qTot - qCRV`, the residual flow `qSO - h` is an optimal fleet assignment at `h`. -/
theorem sub_mem_routeFleetAssign_social {R : Type*} [Fintype R]
    {qTot qCRV : ℝ} {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R}
    {qSO h : EuclideanSpace ℝ R} (hqSO : qSO ∈ feasibleFlows R qTot)
    (hSO : IsMinOn (systemOptCost t) (feasibleFlows R qTot) qSO)
    (hh_nonneg : IsNonnegFlow h) (hh_le : FlowLE h qSO) (hh_sum : flowSum h = qTot - qCRV) :
    qSO - h ∈ routeFleetAssign 1 1 qCRV t h := by
  rw [mem_routeFleetAssign_iff_forall]
  refine ⟨⟨flowLE_iff_isNonnegFlow_sub.mp hh_le, ?_⟩, fun f' hf' ↦ ?_⟩
  · rw [flowSum_sub, hqSO.2, hh_sum]; ring
  · rw [fleetObj_social, fleetObj_social, add_sub_cancel]
    refine isMinOn_iff.mp hSO (h + f') ⟨hh_nonneg.add hf'.1, ?_⟩
    rw [flowSum_add, hh_sum, hf'.2]; ring

/-- Under the social strategy `(1, 1)`, every nonnegative HDV flow `h` with `FlowLE h qSO` and
`flowSum h = qTot - qCRV` achieves the system-optimal total flow `qSO ∈ totalFlowAssign`. -/
theorem mem_totalFlowAssign_social {R : Type*} [Fintype R]
    {qTot qCRV : ℝ} {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R}
    {qSO h : EuclideanSpace ℝ R} (hqSO : qSO ∈ feasibleFlows R qTot)
    (hSO : IsMinOn (systemOptCost t) (feasibleFlows R qTot) qSO)
    (hh_nonneg : IsNonnegFlow h) (hh_le : FlowLE h qSO) (hh_sum : flowSum h = qTot - qCRV) :
    qSO ∈ totalFlowAssign 1 1 qCRV t h :=
  mem_totalFlowAssign_iff.mpr (sub_mem_routeFleetAssign_social hqSO hSO hh_nonneg hh_le hh_sum)

/-- For a social fleet `(1, 1)` and `h ∈ feasibleFlows R (qTot - qCRV)`, a system optimum
`qSO ∈ feasibleFlows R qTot` lies in `totalFlowAssign 1 1 qCRV t h` iff `FlowLE h qSO`. -/
theorem mem_totalFlowAssign_social_iff {R : Type*} [Fintype R]
    {qTot qCRV : ℝ} {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R}
    {qSO h : EuclideanSpace ℝ R} (hqSO : qSO ∈ feasibleFlows R qTot)
    (hSO : IsMinOn (systemOptCost t) (feasibleFlows R qTot) qSO)
    (hh : h ∈ feasibleFlows R (qTot - qCRV)) :
    qSO ∈ totalFlowAssign 1 1 qCRV t h ↔ FlowLE h qSO :=
  ⟨fun hmem ↦ flowLE_iff_isNonnegFlow_sub.mpr (mem_totalFlowAssign_iff.mp hmem).1.1,
    fun hle ↦ mem_totalFlowAssign_social hqSO hSO hh.1 hle hh.2⟩

/-- If `qSO` is the unique minimizer of `systemOptCost t` on `feasibleFlows R qTot`, then for
`h ∈ feasibleFlows R (qTot - qCRV)` the social total-flow image `totalFlowAssign 1 1 qCRV t h`
equals `{qSO}` if and only if `FlowLE h qSO`. -/
theorem totalFlowAssign_social_eq_singleton_iff {R : Type*} [Fintype R]
    {qTot qCRV : ℝ} {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R}
    {qSO h : EuclideanSpace ℝ R} (hqSO : qSO ∈ feasibleFlows R qTot)
    (hSO : IsMinOn (systemOptCost t) (feasibleFlows R qTot) qSO)
    (huniq : ∀ q ∈ feasibleFlows R qTot,
      IsMinOn (systemOptCost t) (feasibleFlows R qTot) q → q = qSO)
    (hh : h ∈ feasibleFlows R (qTot - qCRV)) :
    totalFlowAssign 1 1 qCRV t h = {qSO} ↔ FlowLE h qSO := by
  constructor
  · intro heq
    exact (mem_totalFlowAssign_social_iff hqSO hSO hh).mp (by simp [heq])
  · intro hle
    refine Set.eq_singleton_iff_unique_mem.mpr
      ⟨mem_totalFlowAssign_social hqSO hSO hh.1 hle hh.2, ?_⟩
    rintro q ⟨f, hf, rfl⟩
    have hhf_feas : h + f ∈ feasibleFlows R qTot :=
      ⟨hh.1.add hf.1.1, by rw [flowSum_add, hh.2, hf.1.2]; ring⟩
    have hqSO_sub : qSO - h ∈ feasibleFlows R qCRV :=
      ⟨flowLE_iff_isNonnegFlow_sub.mp hle, by rw [flowSum_sub, hqSO.2, hh.2]; ring⟩
    have hcost_le : systemOptCost t (h + f) ≤ systemOptCost t qSO := by
      simpa [fleetObj_social, add_sub_cancel] using isMinOn_iff.mp hf.2 (qSO - h) hqSO_sub
    exact huniq (h + f) hhf_feas
      (isMinOn_iff.mpr fun q' hq' ↦ hcost_le.trans (isMinOn_iff.mp hSO q' hq'))

/-- Concrete two-route symmetric network under the social strategy `(1, 1)` where the unique system
optimum `qSO = (50, 50)` arises from two distinct feasible HDV flows `h₁ ≠ h₂`. -/
theorem exists_social_nonunique_inverse :
    let t := indepLinkDelayVec (fun _ : Fin 2 ↦ fun x : ℝ ↦ 1 + x)
    let qSO : EuclideanSpace ℝ (Fin 2) := !₂[50, 50]
    let h₁ : EuclideanSpace ℝ (Fin 2) := !₂[40, 30]
    let h₂ : EuclideanSpace ℝ (Fin 2) := !₂[30, 40]
    qSO ∈ feasibleFlows (Fin 2) 100 ∧
      IsMinOn (systemOptCost t) (feasibleFlows (Fin 2) 100) qSO ∧
      h₁ ∈ feasibleFlows (Fin 2) 70 ∧
      h₂ ∈ feasibleFlows (Fin 2) 70 ∧
      h₁ ≠ h₂ ∧
      qSO ∈ totalFlowAssign 1 1 30 t h₁ ∩ totalFlowAssign 1 1 30 t h₂ := by
  intro t qSO h₁ h₂
  have hqSO : qSO ∈ feasibleFlows (Fin 2) 100 := by
    rw [mem_feasibleFlows_iff, isNonnegFlow_iff, Fin.forall_fin_two, flowSum_def, Fin.sum_univ_two]
    simp [qSO]; norm_num
  have hSO : IsMinOn (systemOptCost t) (feasibleFlows (Fin 2) 100) qSO := by
    rw [isMinOn_iff]; intro q hq
    have hsum : q.ofLp 0 + q.ofLp 1 = 100 := by
      simpa [flowSum_def, Fin.sum_univ_two] using hq.2
    have hq1 : q.ofLp 1 = 100 - q.ofLp 0 := by linarith
    simp only [systemOptCost_eq_sum, Fin.sum_univ_two, t, qSO, indepLinkDelayVec_ofLp_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    have hsq : 0 ≤ 2 * (q.ofLp 0 - 50) ^ 2 := by positivity
    rw [hq1]; linarith
  have hh₁ : h₁ ∈ feasibleFlows (Fin 2) 70 := by
    rw [mem_feasibleFlows_iff, isNonnegFlow_iff, Fin.forall_fin_two, flowSum_def, Fin.sum_univ_two]
    simp [h₁]; norm_num
  have hh₂ : h₂ ∈ feasibleFlows (Fin 2) 70 := by
    rw [mem_feasibleFlows_iff, isNonnegFlow_iff, Fin.forall_fin_two, flowSum_def, Fin.sum_univ_two]
    simp [h₂]; norm_num
  have hle₁ : FlowLE h₁ qSO := by rw [flowLE_iff, Fin.forall_fin_two]; simp [h₁, qSO]; norm_num
  have hle₂ : FlowLE h₂ qSO := by rw [flowLE_iff, Fin.forall_fin_two]; simp [h₂, qSO]; norm_num
  have hne : h₁ ≠ h₂ := fun heq ↦ by
    have h0 : h₁.ofLp 0 = h₂.ofLp 0 := congrArg (fun v ↦ v.ofLp 0) heq
    simp [h₁, h₂] at h0
  exact ⟨hqSO, hSO, hh₁, hh₂, hne,
    ⟨mem_totalFlowAssign_social hqSO hSO hh₁.1 hle₁ (by linarith [hh₁.2]),
      mem_totalFlowAssign_social hqSO hSO hh₂.1 hle₂ (by linarith [hh₂.2])⟩⟩

private theorem routeFleetAssign_altruistic_eq_single {R : Type*} [Fintype R] [DecidableEq R]
    {τ : R → ℝ → ℝ} (hmono : ∀ r, StrictMono (τ r)) {qCRV : ℝ} (hq : 0 ≤ qCRV)
    {h : EuclideanSpace ℝ R} {r₀ : R} (hr₀ : h.ofLp r₀ = 0)
    (hpos : ∀ r, r ≠ r₀ → 0 < h.ofLp r) :
    routeFleetAssign 1 0 qCRV (indepLinkDelayVec τ) h = {EuclideanSpace.single r₀ qCRV} := by
  let f₀ : EuclideanSpace ℝ R := EuclideanSpace.single r₀ qCRV
  have hf₀ : f₀ ∈ feasibleFlows R qCRV := single_mem_feasibleFlows r₀ hq
  have hterm_le : ∀ f : EuclideanSpace ℝ R, IsNonnegFlow f → ∀ r : R,
      h.ofLp r * τ r ((h + f₀).ofLp r) ≤ h.ofLp r * τ r ((h + f).ofLp r) := by
    intro f hf r
    by_cases hr : r = r₀
    · subst hr; simp [hr₀]
    · have hf₀r : (h + f₀).ofLp r = h.ofLp r := by simp [f₀, hr]
      rw [hf₀r]
      exact mul_le_mul_of_nonneg_left
        ((hmono r).monotone (by simpa using hf r)) (hpos r hr).le
  ext f
  simp only [mem_routeFleetAssign_iff_forall, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hf, hmin⟩
    have hle := hmin f₀ hf₀
    simp only [fleetObj_eq_sum, one_mul, zero_mul, add_zero, indepLinkDelayVec_ofLp_apply] at hle
    have hsum_zero : ∑ r : R,
        (h.ofLp r * τ r ((h + f).ofLp r) - h.ofLp r * τ r ((h + f₀).ofLp r)) = 0 := by
      refine le_antisymm ?_ (Finset.sum_nonneg fun r _ ↦ sub_nonneg.mpr (hterm_le f hf.1 r))
      rw [Finset.sum_sub_distrib, sub_nonpos]; exact hle
    have hzero_all := (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
      sub_nonneg.mpr (hterm_le f hf.1 r)).mp hsum_zero
    have hfr_zero : ∀ r, r ≠ r₀ → f.ofLp r = 0 := by
      intro r hr
      have heq_mul := sub_eq_zero.mp (hzero_all r (Finset.mem_univ r))
      have heq_τ : τ r ((h + f).ofLp r) = τ r ((h + f₀).ofLp r) :=
        mul_left_cancel₀ (hpos r hr).ne' heq_mul
      have harg := (hmono r).injective heq_τ
      simp only [PiLp.add_apply, f₀, PiLp.single_apply, hr, ↓reduceIte, add_zero] at harg
      linarith
    have hfr₀ : f.ofLp r₀ = qCRV := by
      have hsum := hf.2
      rw [flowSum_def, Finset.sum_eq_single r₀ (fun r _ hr ↦ hfr_zero r hr)
        (fun hmem ↦ absurd (Finset.mem_univ r₀) hmem)] at hsum
      exact hsum
    ext r
    by_cases hr : r = r₀
    · subst hr; simp [hfr₀]
    · simp [hr, hfr_zero r hr]
  · rintro rfl
    refine ⟨hf₀, fun f' hf' ↦ ?_⟩
    simp only [fleetObj_eq_sum, one_mul, zero_mul, add_zero, indepLinkDelayVec_ofLp_apply]
    exact Finset.sum_le_sum fun r _ ↦ hterm_le f' hf'.1 r

/-- On three independent routes with strictly increasing route delays `τ`, an altruistic fleet
`(1, 0)` of size `30` facing HDV flow `(30, 0, 40)` uniquely assigns `(0, 30, 0)`. -/
theorem routeFleetAssign_altruistic_first {τ : Fin 3 → ℝ → ℝ}
    (hmono : ∀ r, StrictMono (τ r)) :
    routeFleetAssign 1 0 30 (indepLinkDelayVec τ) !₂[30, 0, 40] = {!₂[0, 30, 0]} := by
  rw [routeFleetAssign_altruistic_eq_single hmono (by norm_num) (r₀ := 1) (by simp) ?_]
  · refine congrArg Set.singleton ?_; ext i; fin_cases i <;> simp
  · intro r hr; fin_cases r <;> simp_all

/-- On three independent routes with strictly increasing route delays `τ`, an altruistic fleet
`(1, 0)` of size `30` facing HDV flow `(0, 30, 40)` uniquely assigns `(30, 0, 0)`. -/
theorem routeFleetAssign_altruistic_second {τ : Fin 3 → ℝ → ℝ}
    (hmono : ∀ r, StrictMono (τ r)) :
    routeFleetAssign 1 0 30 (indepLinkDelayVec τ) !₂[0, 30, 40] = {!₂[30, 0, 0]} := by
  rw [routeFleetAssign_altruistic_eq_single hmono (by norm_num) (r₀ := 0) (by simp) ?_]
  · refine congrArg Set.singleton ?_; ext i; fin_cases i <;> simp
  · intro r hr; fin_cases r <;> simp_all

/-- Under the altruistic strategy `(1, 0)` with fleet size `30` and strictly increasing independent
route delays `τ`, the total flow `(30, 30, 40)` arises from two distinct HDV flows `(30, 0, 40)`
and `(0, 30, 40)`. -/
theorem totalFlowAssign_altruistic_nonunique {τ : Fin 3 → ℝ → ℝ}
    (hmono : ∀ r, StrictMono (τ r)) :
    totalFlowAssign 1 0 30 (indepLinkDelayVec τ) !₂[30, 0, 40] = {!₂[30, 30, 40]} ∧
      totalFlowAssign 1 0 30 (indepLinkDelayVec τ) !₂[0, 30, 40] = {!₂[30, 30, 40]} ∧
      (!₂[30, 0, 40] : EuclideanSpace ℝ (Fin 3)) ≠ !₂[0, 30, 40] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [totalFlowAssign_def, routeFleetAssign_altruistic_first hmono, Set.image_singleton]
    refine congrArg Set.singleton ?_; ext i; fin_cases i <;> norm_num
  · rw [totalFlowAssign_def, routeFleetAssign_altruistic_second hmono, Set.image_singleton]
    refine congrArg Set.singleton ?_; ext i; fin_cases i <;> norm_num
  · intro heq
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) heq
    norm_num at h0

/-- When the fleet size is `qCRV = 0`, `routeFleetAssign lamHDV lamCRV 0 t h` is `{0}`. -/
@[simp] theorem routeFleetAssign_zero_qCRV {R : Type*} [Fintype R] (lamHDV lamCRV : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (h : EuclideanSpace ℝ R) :
    routeFleetAssign lamHDV lamCRV 0 t h = {0} := by
  ext f; simp +contextual [routeFleetAssign_def, isMinOn_iff]

/-- When the fleet size is `qCRV = 0`, `totalFlowAssign lamHDV lamCRV 0 t h` is `{h}`. -/
@[simp] theorem totalFlowAssign_zero_qCRV {R : Type*} [Fintype R] (lamHDV lamCRV : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (h : EuclideanSpace ℝ R) :
    totalFlowAssign lamHDV lamCRV 0 t h = {h} := by simp [totalFlowAssign_def]

/-- With `qCRV = 0`, the image of `feasibleFlows R qTot` under `totalFlowAssign` equals
`feasibleFlows R qTot`. -/
theorem biUnion_totalFlowAssign_zero_qCRV {R : Type*} [Fintype R]
    (lamHDV lamCRV qTot : ℝ) (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) :
    ⋃ h ∈ feasibleFlows R qTot, totalFlowAssign lamHDV lamCRV 0 t h = feasibleFlows R qTot := by
  ext q; simp

/-- With zero human-driven flow `h = 0` and positive fleet weight `0 < lamCRV`, `routeFleetAssign`
coincides with the set of system-optimum minimizers of `systemOptCost t` on
`feasibleFlows R qCRV`. -/
theorem routeFleetAssign_zero_hdv {R : Type*} [Fintype R]
    {lamCRV : ℝ} (lamHDV qCRV : ℝ) (hlam : 0 < lamCRV)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) :
    routeFleetAssign lamHDV lamCRV qCRV t 0 =
      {f ∈ feasibleFlows R qCRV | IsMinOn (systemOptCost t) (feasibleFlows R qCRV) f} := by
  ext f
  simp only [mem_routeFleetAssign_iff, Set.mem_ofPred, isMinOn_iff, fleetObj_zero_hdv,
    mul_le_mul_iff_of_pos_left hlam]

end Examples

end Papers.arxiv_2506_22966
