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

public import Papers.arxiv_2506_22966.BPRConvexity
public import Papers.arxiv_2506_22966.NetworkExamples

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Deriv

/-!
# Multi-Unit and Multi-OD Inverse Fleet Assignment Theory

This module extends continuous inverse fleet assignment theory to systems of multiple traffic units
controlled by coordinated route-choice vehicles (CRVs), formalizing Section 3.2 of
`arXiv:2506.22966v1` under standard Lean axioms (`TwoUnitExamples.lean` covers Appendix C.4). Each
unit `s : S` specifies `(origin, dest, qCRV, Routes)`; concatenating unit flows in
`EuclideanSpace ℝ (Σ s, R_s s)` yields product-simplex feasible sets, multi-unit forward and
inverse fleet operators, and unitwise zero-sum positive definiteness.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2506.22966»`:

* `Papers.«arxiv-2506.22966».CRVUnit`, `Papers.«arxiv-2506.22966».unitFlowSum`,
  `Papers.«arxiv-2506.22966».multiUnitFeasibleFlows`, `Papers.«arxiv-2506.22966».singleUnitEquiv`:
  CRV-controlled units, per-unit flow sums, product simplices, and single-unit equivalence.
* `Papers.«arxiv-2506.22966».multiUnitRouteFleetAssign`, `multiUnitLocalRouteFleetAssign`,
  `multiUnitTotalFlowAssign`, `multiUnitInverseCRVSet`, `multiUnitInverseHDVSet`,
  `Papers.«arxiv-2506.22966».IsMultiUnitZeroSumPosDefOp`: multi-unit operators and unitwise
  zero-sum positive definiteness.
* `Papers.«arxiv-2506.22966».eq_of_mem_multiUnitLocalRouteFleetAssign_sub`,
  `Papers.«arxiv-2506.22966».subsingleton_multiUnitInverseCRVSet_of_isMultiUnitZeroSumPosDefOp`,
  `Papers.«arxiv-2506.22966».subsingleton_multiUnitInverseCRVSet`,
  `Papers.«arxiv-2506.22966».CRVUnit.subsingleton_multiUnitInverseCRVSet`,
  `Papers.«arxiv-2506.22966».CRVUnit.subsingleton_multiUnitInverseCRVSet_of_isPosDefOp`,
  `Papers.«arxiv-2506.22966».CRVUnit.subsingleton_multiUnitInverseHDVSet`,
  `forall_subsingleton_multiUnitInverseCRVSet_iff_disjoint_totalFlowAssign`,
  `CRVUnit.forall_subsingleton_multiUnitInverseCRVSet_iff_disjoint_totalFlowAssign`: multi-OD
  inverse uniqueness and equivalence with fiber disjointness of `H`.
* `Papers.«arxiv-2506.22966».quadBPR_reg`, `not_injective_routeFleetAssign_malicious`,
  `Papers.«arxiv-2506.22966».not_injective_routeFleetAssign_selfish`: `quadBPR` regularity and
  counterexamples to injectivity of `G` at fixed HDV demand under `lamHDV < lamCRV`.
* `routeToLink_eq_of_mem_multiUnitLocalRouteFleetAssign_indepLinkRouteDelay`,
  `Papers.«arxiv-2506.22966».subsingleton_image_routeToLink_multiUnitInverseCRVSet`,
  `Papers.«arxiv-2506.22966».CRVUnit.subsingleton_image_routeToLink_multiUnitInverseCRVSet`,
  `Papers.«arxiv-2506.22966».multiUnitFeasibleLinkFlows`, `multiUnitLinkFleetAssign`,
  `Papers.«arxiv-2506.22966».subsingleton_inverse_multiUnitLinkFleetAssign`: multi-OD link-flow
  inverse uniqueness for linearly dependent routes and dependent link-additive systems.

## Source correspondence

Formalizes Section 3.2 (`\label{Sec_Gen}`, Definitions 36–37, Theorem 38 `\label{th_generalize}`,
Remark 39) of `arXiv:2506.22966v1` in `namespace Papers.«arxiv-2506.22966»` under standard Lean
axioms (`Papers.«arxiv-2506.22966».TwoUnitExamples` formalizes Appendix C.4 `\label{Fig_2rs}`):

* Section 3.2, Definitions 36–37: `CRVUnit`, `unitFlowSum`, `multiUnitFeasibleFlows`,
  `convex_multiUnitFeasibleFlows`, `isCompact_multiUnitFeasibleFlows`,
  `multiUnitFeasibleFlows_nonempty_iff`, `singleUnitEquiv`.
* Section 3.2, Theorem 38 (`\label{th_generalize}`): `IsMultiUnitZeroSumPosDefOp`,
  `IsPosDefOp.isMultiUnitZeroSumPosDefOp`, `eq_of_mem_multiUnitLocalRouteFleetAssign_sub`,
  `subsingleton_multiUnitInverseCRVSet_of_isMultiUnitZeroSumPosDefOp`,
  `subsingleton_multiUnitInverseCRVSet`, `CRVUnit.subsingleton_multiUnitInverseCRVSet`,
  `CRVUnit.subsingleton_multiUnitInverseCRVSet_of_isPosDefOp`,
  `CRVUnit.subsingleton_multiUnitInverseHDVSet`,
  `forall_subsingleton_multiUnitInverseCRVSet_iff_disjoint_totalFlowAssign`,
  `CRVUnit.forall_subsingleton_multiUnitInverseCRVSet_iff_disjoint_totalFlowAssign`,
  `not_injective_routeFleetAssign_malicious`, `not_injective_routeFleetAssign_selfish`.
* Section 3.2, Remark 39:
  `routeToLink_eq_of_mem_multiUnitLocalRouteFleetAssign_indepLinkRouteDelay`,
  `subsingleton_image_routeToLink_multiUnitInverseCRVSet`,
  `CRVUnit.subsingleton_image_routeToLink_multiUnitInverseCRVSet`,
  `routeToLink_eq_of_same_total_linkFlow_multiUnit`, `multiUnitFeasibleLinkFlows`,
  `multiUnitLinkFleetAssign`, `subsingleton_inverse_multiUnitLinkFleetAssign`,
  `subsingleton_inverse_multiUnitLinkFleetAssign_indepLinkDelayVec`.
-/

@[expose] public section

namespace Papers.arxiv_2506_22966

open Filter Set WithLp
open scoped Topology

/-! ### 1. Multi-unit traffic decomposition, feasible product simplices, and operators -/

section MultiUnitDefs

/-- A basic unit of traffic controlled by CRVs (`u_s = (o_s, d_s, q^{CRV,s}, R_s)`), consisting of
an origin node `origin`, a destination node `dest`, a prescribed CRV fleet size `qCRV`, and a route
index type `Routes` available to vehicles within the unit. Two units may share the same origin and
destination while differing in their available route sets. -/
structure CRVUnit (V : Type*) where
  /-- Origin node of the CRV-controlled traffic unit. -/
  origin : V
  /-- Destination node of the CRV-controlled traffic unit. -/
  dest : V
  /-- Prescribed total CRV flow controlled on the unit. -/
  qCRV : ℝ
  /-- Type indexing the routes available to vehicles within the unit. -/
  Routes : Type*

section UnitFlowSum

variable {S : Type*} {R_s : S → Type*} [∀ s, Fintype (R_s s)]

/-- Total flow `∑ r : R_s s, q_{s, r}` carried on unit `s` by a concatenated multi-unit route flow
`q : EuclideanSpace ℝ (Σ s, R_s s)`. -/
noncomputable def unitFlowSum (q : EuclideanSpace ℝ (Σ s, R_s s)) (s : S) : ℝ :=
  ∑ r : R_s s, q.ofLp ⟨s, r⟩

theorem unitFlowSum_def (q : EuclideanSpace ℝ (Σ s, R_s s)) (s : S) :
    unitFlowSum q s = ∑ r : R_s s, q.ofLp ⟨s, r⟩ := rfl

@[simp, grind =] theorem unitFlowSum_zero (s : S) :
    unitFlowSum (0 : EuclideanSpace ℝ (Σ s, R_s s)) s = 0 := by simp [unitFlowSum_def]

@[simp, grind =] theorem unitFlowSum_add (p q : EuclideanSpace ℝ (Σ s, R_s s)) (s : S) :
    unitFlowSum (p + q) s = unitFlowSum p s + unitFlowSum q s := by
  simp [unitFlowSum_def, Finset.sum_add_distrib]

@[simp, grind =] theorem unitFlowSum_sub (p q : EuclideanSpace ℝ (Σ s, R_s s)) (s : S) :
    unitFlowSum (p - q) s = unitFlowSum p s - unitFlowSum q s := by
  simp [unitFlowSum_def, Finset.sum_sub_distrib]

@[simp, grind =] theorem unitFlowSum_neg (q : EuclideanSpace ℝ (Σ s, R_s s)) (s : S) :
    unitFlowSum (-q) s = -unitFlowSum q s := by simp [unitFlowSum_def]

@[simp, grind =] theorem unitFlowSum_smul (c : ℝ) (q : EuclideanSpace ℝ (Σ s, R_s s)) (s : S) :
    unitFlowSum (c • q) s = c * unitFlowSum q s := by simp [unitFlowSum_def, Finset.mul_sum]

/-- Every componentwise nonnegative multi-unit flow has nonnegative flow sum on each unit. -/
theorem IsNonnegFlow.unitFlowSum_nonneg {q : EuclideanSpace ℝ (Σ s, R_s s)}
    (hq : IsNonnegFlow q) (s : S) : 0 ≤ unitFlowSum q s :=
  Finset.sum_nonneg fun r _ ↦ isNonnegFlow_iff.mp hq ⟨s, r⟩

/-- Total flow across all units equals the sum of per-unit flow sums. -/
theorem flowSum_eq_sum_unitFlowSum [Fintype S] (q : EuclideanSpace ℝ (Σ s, R_s s)) :
    flowSum q = ∑ s : S, unitFlowSum q s := by
  simp [flowSum_def, unitFlowSum_def, Fintype.sum_sigma]

end UnitFlowSum

section MultiUnitFeasible

variable {S : Type*} {R_s : S → Type*} [∀ s, Fintype (R_s s)]

/-- Multi-unit feasible CRV route-flow set: componentwise nonnegative concatenated route flows `f`
satisfying `unitFlowSum f s = qCRV s` for every unit `s : S`. -/
noncomputable def multiUnitFeasibleFlows (R_s : S → Type*) [∀ s, Fintype (R_s s)]
    (qCRV : S → ℝ) : Set (EuclideanSpace ℝ (Σ s, R_s s)) :=
  {f | IsNonnegFlow f ∧ ∀ s, unitFlowSum f s = qCRV s}

theorem multiUnitFeasibleFlows_def (R_s : S → Type*) [∀ s, Fintype (R_s s)] (qCRV : S → ℝ) :
    multiUnitFeasibleFlows R_s qCRV = {f | IsNonnegFlow f ∧ ∀ s, unitFlowSum f s = qCRV s} := rfl

@[simp, grind =] theorem mem_multiUnitFeasibleFlows_iff {qCRV : S → ℝ}
    {f : EuclideanSpace ℝ (Σ s, R_s s)} :
    f ∈ multiUnitFeasibleFlows R_s qCRV ↔ IsNonnegFlow f ∧ ∀ s, unitFlowSum f s = qCRV s := Iff.rfl

/-- If `multiUnitFeasibleFlows R_s qCRV` contains an element, then `0 ≤ qCRV s` for every `s`. -/
theorem nonneg_of_mem_multiUnitFeasibleFlows {qCRV : S → ℝ}
    {f : EuclideanSpace ℝ (Σ s, R_s s)} (hf : f ∈ multiUnitFeasibleFlows R_s qCRV) (s : S) :
    0 ≤ qCRV s := hf.2 s ▸ hf.1.unitFlowSum_nonneg s

/-- The multi-unit feasible route-flow set `multiUnitFeasibleFlows R_s qCRV` is convex. -/
theorem convex_multiUnitFeasibleFlows (R_s : S → Type*) [∀ s, Fintype (R_s s)]
    (qCRV : S → ℝ) : Convex ℝ (multiUnitFeasibleFlows R_s qCRV) := by
  rintro f₁ ⟨h₁_nn, h₁_sum⟩ f₂ ⟨h₂_nn, h₂_sum⟩ a b ha hb hab
  refine ⟨(h₁_nn.smul ha).add (h₂_nn.smul hb), fun s ↦ ?_⟩
  rw [unitFlowSum_add, unitFlowSum_smul, unitFlowSum_smul, h₁_sum s, h₂_sum s, ← add_mul, hab,
    one_mul]

/-- When every unit `s` has at least one available route, `multiUnitFeasibleFlows R_s qCRV` is
nonempty if and only if `0 ≤ qCRV s` for every `s : S`. -/
theorem multiUnitFeasibleFlows_nonempty_iff [∀ s, Nonempty (R_s s)] (qCRV : S → ℝ) :
    (multiUnitFeasibleFlows R_s qCRV).Nonempty ↔ ∀ s, 0 ≤ qCRV s := by
  refine ⟨fun ⟨_, hf⟩ s ↦ nonneg_of_mem_multiUnitFeasibleFlows hf s, fun hq ↦ ?_⟩
  classical
  choose r₀ _ using fun s : S ↦ (⟨Classical.arbitrary (R_s s), trivial⟩ : ∃ _ : R_s s, True)
  refine ⟨toLp 2 (fun p : Σ s, R_s s ↦ if p.2 = r₀ p.1 then qCRV p.1 else 0),
    isNonnegFlow_iff.mpr fun ⟨s, r⟩ ↦ ?_, fun s ↦ by simp [unitFlowSum_def]⟩
  dsimp; split_ifs; exacts [hq s, le_rfl]

end MultiUnitFeasible

section MultiUnitCompact

/-- Every multi-unit feasible flow lies in the aggregate simplex of size `∑ s, qCRV s`. -/
theorem multiUnitFeasibleFlows_subset_feasibleFlows {S : Type*} {R_s : S → Type*} [Fintype S]
    [∀ s, Fintype (R_s s)] (qCRV : S → ℝ) :
    multiUnitFeasibleFlows R_s qCRV ⊆ feasibleFlows (Σ s, R_s s) (∑ s, qCRV s) := by
  rintro f ⟨hf_nn, hf_sum⟩
  exact ⟨hf_nn, (flowSum_eq_sum_unitFlowSum f).trans (Finset.sum_congr rfl fun s _ ↦ hf_sum s)⟩

/-- `multiUnitFeasibleFlows R_s qCRV` is closed in `EuclideanSpace ℝ (Σ s, R_s s)`. -/
theorem isClosed_multiUnitFeasibleFlows {S : Type*} (R_s : S → Type*)
    [∀ s, Fintype (R_s s)] (qCRV : S → ℝ) : IsClosed (multiUnitFeasibleFlows R_s qCRV) := by
  have heq : multiUnitFeasibleFlows R_s qCRV =
      {f | IsNonnegFlow f} ∩ ⋂ s : S, {f | (∑ r : R_s s, f.ofLp ⟨s, r⟩) = qCRV s} := by
    ext f; simp [unitFlowSum_def]
  rw [heq]
  refine isClosed_setOf_isNonnegFlow.inter <|
    isClosed_iInter fun s ↦ isClosed_eq ?_ continuous_const
  classical
  exact Finset.induction_on (Finset.univ : Finset (R_s s)) continuous_const fun r u hr ih ↦ by
    simp_rw [Finset.sum_insert hr]
    exact (PiLp.continuous_apply 2 (fun _ : Σ s, R_s s ↦ ℝ) ⟨s, r⟩).add ih

/-- `multiUnitFeasibleFlows R_s qCRV` is compact in `EuclideanSpace ℝ (Σ s, R_s s)`. -/
theorem isCompact_multiUnitFeasibleFlows {S : Type*} (R_s : S → Type*) [Finite S]
    [∀ s, Fintype (R_s s)] (qCRV : S → ℝ) : IsCompact (multiUnitFeasibleFlows R_s qCRV) := by
  cases nonempty_fintype S
  exact (isCompact_feasibleFlows (Σ s, R_s s) (∑ s, qCRV s)).of_isClosed_subset
    (isClosed_multiUnitFeasibleFlows R_s qCRV) (multiUnitFeasibleFlows_subset_feasibleFlows qCRV)

/-- Canonical linear isometry identifying a single-unit route space `EuclideanSpace ℝ (Σ _ : Unit,
R)` with `EuclideanSpace ℝ R`. -/
noncomputable def singleUnitEquiv (R : Type*) [Fintype R] :
    EuclideanSpace ℝ (Σ _ : Unit, R) ≃ₗᵢ[ℝ] EuclideanSpace ℝ R where
  toFun q := toLp 2 fun r ↦ q.ofLp ⟨(), r⟩
  invFun q := toLp 2 fun p ↦ q.ofLp p.2
  left_inv _ := by ext ⟨⟨⟩, _⟩; rfl
  right_inv _ := by ext _; rfl
  map_add' _ _ := by ext _; rfl
  map_smul' _ _ := by ext _; rfl
  norm_map' _ := by simp [PiLp.norm_eq_of_L2, Fintype.sum_sigma]

theorem singleUnitEquiv_def (R : Type*) [Fintype R] (q : EuclideanSpace ℝ (Σ _ : Unit, R)) :
    singleUnitEquiv R q = toLp 2 fun r ↦ q.ofLp ⟨(), r⟩ := rfl

@[simp, grind =] theorem singleUnitEquiv_ofLp_apply {R : Type*} [Fintype R]
    (q : EuclideanSpace ℝ (Σ _ : Unit, R)) (r : R) :
    (singleUnitEquiv R q).ofLp r = q.ofLp ⟨(), r⟩ := rfl

@[simp, grind =] theorem singleUnitEquiv_symm_ofLp_apply {R : Type*} [Fintype R]
    (q : EuclideanSpace ℝ R) (u : Unit) (r : R) :
    ((singleUnitEquiv R).symm q).ofLp ⟨u, r⟩ = q.ofLp r := rfl

/-- On `S = Unit`, `unitFlowSum` agrees with `flowSum` under `singleUnitEquiv`. -/
@[simp, grind =] theorem unitFlowSum_singleUnit {R : Type*} [Fintype R]
    (q : EuclideanSpace ℝ (Σ _ : Unit, R)) (u : Unit) :
    unitFlowSum q u = flowSum (singleUnitEquiv R q) := by
  cases u; simp [unitFlowSum_def, flowSum_def]

/-- On `S = Unit`, `singleUnitEquiv R` maps `multiUnitFeasibleFlows` onto `feasibleFlows`. -/
theorem image_singleUnitEquiv_multiUnitFeasibleFlows (R : Type*) [Fintype R] (qCRV : Unit → ℝ) :
    singleUnitEquiv R '' multiUnitFeasibleFlows (fun _ : Unit ↦ R) qCRV =
      feasibleFlows R (qCRV ()) := by
  ext f; simp only [Set.mem_image, mem_multiUnitFeasibleFlows_iff, mem_feasibleFlows_iff]
  exact ⟨fun ⟨g, ⟨hg_nn, hg_sum⟩, hgf⟩ ↦ hgf ▸
      ⟨isNonnegFlow_iff.mpr fun r ↦ isNonnegFlow_iff.mp hg_nn ⟨(), r⟩, by simpa using hg_sum ()⟩,
    fun ⟨hf_nn, hf_sum⟩ ↦ ⟨(singleUnitEquiv R).symm f,
      ⟨isNonnegFlow_iff.mpr fun ⟨_, r⟩ ↦ isNonnegFlow_iff.mp hf_nn r,
        fun ⟨⟩ ↦ by simpa [unitFlowSum_def, flowSum_def] using hf_sum⟩,
      (singleUnitEquiv R).apply_symm_apply f⟩⟩

end MultiUnitCompact

section MultiUnitSimplexAndOperators

variable {S : Type*} {R_s : S → Type*} [Fintype S] [∀ s, Fintype (R_s s)]

/-- Multi-unit route fleet assignment operator `G(h)`. -/
noncomputable def multiUnitRouteFleetAssign (lamHDV lamCRV : ℝ) (qCRV : S → ℝ)
    (t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s))
    (h : EuclideanSpace ℝ (Σ s, R_s s)) : Set (EuclideanSpace ℝ (Σ s, R_s s)) :=
  {f ∈ multiUnitFeasibleFlows R_s qCRV |
    IsMinOn (fleetObj lamHDV lamCRV t h) (multiUnitFeasibleFlows R_s qCRV) f}

theorem multiUnitRouteFleetAssign_def (lamHDV lamCRV : ℝ) (qCRV : S → ℝ)
    (t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s))
    (h : EuclideanSpace ℝ (Σ s, R_s s)) :
    multiUnitRouteFleetAssign lamHDV lamCRV qCRV t h =
      {f ∈ multiUnitFeasibleFlows R_s qCRV |
        IsMinOn (fleetObj lamHDV lamCRV t h) (multiUnitFeasibleFlows R_s qCRV) f} := rfl

@[simp, grind =] theorem mem_multiUnitRouteFleetAssign_iff {lamHDV lamCRV : ℝ} {qCRV : S → ℝ}
    {t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s)}
    {h f : EuclideanSpace ℝ (Σ s, R_s s)} :
    f ∈ multiUnitRouteFleetAssign lamHDV lamCRV qCRV t h ↔
      f ∈ multiUnitFeasibleFlows R_s qCRV ∧
        IsMinOn (fleetObj lamHDV lamCRV t h) (multiUnitFeasibleFlows R_s qCRV) f := Iff.rfl

/-- Pointwise-inequality characterization of membership in `multiUnitRouteFleetAssign`. -/
theorem mem_multiUnitRouteFleetAssign_iff_forall {lamHDV lamCRV : ℝ} {qCRV : S → ℝ}
    {t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s)}
    {h f : EuclideanSpace ℝ (Σ s, R_s s)} :
    f ∈ multiUnitRouteFleetAssign lamHDV lamCRV qCRV t h ↔
      f ∈ multiUnitFeasibleFlows R_s qCRV ∧
        ∀ f' ∈ multiUnitFeasibleFlows R_s qCRV,
          fleetObj lamHDV lamCRV t h f ≤ fleetObj lamHDV lamCRV t h f' := by
  rw [mem_multiUnitRouteFleetAssign_iff, isMinOn_iff]

/-- On a single unit `S = Unit`, `multiUnitRouteFleetAssign` corresponds under `singleUnitEquiv` to
`routeFleetAssign`. -/
theorem image_singleUnitEquiv_multiUnitRouteFleetAssign {R : Type*} [Fintype R]
    (lamHDV lamCRV : ℝ) (qCRV : Unit → ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (h : EuclideanSpace ℝ R) :
    singleUnitEquiv R '' multiUnitRouteFleetAssign lamHDV lamCRV qCRV
      (fun q ↦ (singleUnitEquiv R).symm (t (singleUnitEquiv R q))) ((singleUnitEquiv R).symm h) =
      routeFleetAssign lamHDV lamCRV (qCRV ()) t h := by
  have hobj : ∀ f : EuclideanSpace ℝ (Σ _ : Unit, R),
      fleetObj lamHDV lamCRV (fun q ↦ (singleUnitEquiv R).symm (t (singleUnitEquiv R q)))
        ((singleUnitEquiv R).symm h) f = fleetObj lamHDV lamCRV t h (singleUnitEquiv R f) := by
    intro f; rw [fleetObj_def, fleetObj_def]
    rw [← (singleUnitEquiv R).inner_map_map, map_add, map_smul, map_smul, map_add,
      LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]
  ext f; simp only [Set.mem_image, mem_multiUnitRouteFleetAssign_iff_forall,
    mem_routeFleetAssign_iff_forall]
  refine ⟨?_, ?_⟩
  · rintro ⟨g, ⟨hg_feas, hg_min⟩, rfl⟩
    refine ⟨by rw [← image_singleUnitEquiv_multiUnitFeasibleFlows]; exact ⟨g, hg_feas, rfl⟩,
      fun f' hf' ↦ ?_⟩
    rw [← image_singleUnitEquiv_multiUnitFeasibleFlows] at hf'
    rcases hf' with ⟨g', hg'_feas, rfl⟩; simpa [hobj] using hg_min g' hg'_feas
  · rintro ⟨hf_feas, hf_min⟩
    rw [← image_singleUnitEquiv_multiUnitFeasibleFlows] at hf_feas
    rcases hf_feas with ⟨g, hg_feas, rfl⟩
    refine ⟨g, ⟨hg_feas, fun g' hg'_feas ↦ ?_⟩, rfl⟩
    rw [hobj, hobj]; refine hf_min (singleUnitEquiv R g') ?_
    rw [← image_singleUnitEquiv_multiUnitFeasibleFlows]; exact ⟨g', hg'_feas, rfl⟩

/-- Multi-unit local route fleet assignment operator. -/
noncomputable def multiUnitLocalRouteFleetAssign (lamHDV lamCRV : ℝ) (qCRV : S → ℝ)
    (t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s))
    (h : EuclideanSpace ℝ (Σ s, R_s s)) : Set (EuclideanSpace ℝ (Σ s, R_s s)) :=
  {f ∈ multiUnitFeasibleFlows R_s qCRV |
    IsLocalMinOn (fleetObj lamHDV lamCRV t h) (multiUnitFeasibleFlows R_s qCRV) f}

theorem multiUnitLocalRouteFleetAssign_def (lamHDV lamCRV : ℝ) (qCRV : S → ℝ)
    (t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s))
    (h : EuclideanSpace ℝ (Σ s, R_s s)) :
    multiUnitLocalRouteFleetAssign lamHDV lamCRV qCRV t h =
      {f ∈ multiUnitFeasibleFlows R_s qCRV |
        IsLocalMinOn (fleetObj lamHDV lamCRV t h) (multiUnitFeasibleFlows R_s qCRV) f} := rfl

@[simp, grind =] theorem mem_multiUnitLocalRouteFleetAssign_iff {lamHDV lamCRV : ℝ} {qCRV : S → ℝ}
    {t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s)}
    {h f : EuclideanSpace ℝ (Σ s, R_s s)} :
    f ∈ multiUnitLocalRouteFleetAssign lamHDV lamCRV qCRV t h ↔
      f ∈ multiUnitFeasibleFlows R_s qCRV ∧
        IsLocalMinOn (fleetObj lamHDV lamCRV t h) (multiUnitFeasibleFlows R_s qCRV) f := Iff.rfl

/-- Every multi-unit global route fleet minimizer is a local minimizer. -/
theorem multiUnitRouteFleetAssign_subset_local (lamHDV lamCRV : ℝ) (qCRV : S → ℝ)
    (t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s))
    (h : EuclideanSpace ℝ (Σ s, R_s s)) :
    multiUnitRouteFleetAssign lamHDV lamCRV qCRV t h ⊆
      multiUnitLocalRouteFleetAssign lamHDV lamCRV qCRV t h := fun _ hf ↦ ⟨hf.1, hf.2.isLocalMinOn⟩

/-- Multi-unit total-flow operator `H(h) = h + G(h)`. -/
noncomputable def multiUnitTotalFlowAssign (lamHDV lamCRV : ℝ) (qCRV : S → ℝ)
    (t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s))
    (h : EuclideanSpace ℝ (Σ s, R_s s)) : Set (EuclideanSpace ℝ (Σ s, R_s s)) :=
  (h + ·) '' multiUnitRouteFleetAssign lamHDV lamCRV qCRV t h

theorem multiUnitTotalFlowAssign_def (lamHDV lamCRV : ℝ) (qCRV : S → ℝ)
    (t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s))
    (h : EuclideanSpace ℝ (Σ s, R_s s)) :
    multiUnitTotalFlowAssign lamHDV lamCRV qCRV t h =
      (h + ·) '' multiUnitRouteFleetAssign lamHDV lamCRV qCRV t h := rfl

@[simp, grind =] theorem mem_multiUnitTotalFlowAssign_iff {lamHDV lamCRV : ℝ} {qCRV : S → ℝ}
    {t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s)}
    {h q : EuclideanSpace ℝ (Σ s, R_s s)} :
    q ∈ multiUnitTotalFlowAssign lamHDV lamCRV qCRV t h ↔
      q - h ∈ multiUnitRouteFleetAssign lamHDV lamCRV qCRV t h :=
  ⟨by rintro ⟨f, hf, rfl⟩; simpa [add_sub_cancel_left] using hf,
    fun hq ↦ ⟨q - h, hq, add_sub_cancel h q⟩⟩

/-- Multi-unit route fleet assignment is nonempty when `∀ s, Nonempty (R_s s)`, `∀ s, 0 ≤ qCRV s`,
and `Continuous t`. -/
theorem multiUnitRouteFleetAssign_nonempty [∀ s, Nonempty (R_s s)] {qCRV : S → ℝ}
    (hq : ∀ s, 0 ≤ qCRV s) (lamHDV lamCRV : ℝ)
    {t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s)} (ht : Continuous t)
    (h : EuclideanSpace ℝ (Σ s, R_s s)) :
    (multiUnitRouteFleetAssign lamHDV lamCRV qCRV t h).Nonempty := by
  obtain ⟨f, hf, hmin⟩ := (isCompact_multiUnitFeasibleFlows R_s qCRV).exists_isMinOn
    ((multiUnitFeasibleFlows_nonempty_iff qCRV).mpr hq)
    (continuous_fleetObj lamHDV lamCRV ht h).continuousOn
  exact ⟨f, hf, hmin⟩

/-- Multi-unit inverse fleet flow solution set `(I - H⁻¹)(q)`. -/
noncomputable def multiUnitInverseCRVSet (lamHDV lamCRV : ℝ) (qCRV : S → ℝ)
    (t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s))
    (q : EuclideanSpace ℝ (Σ s, R_s s)) : Set (EuclideanSpace ℝ (Σ s, R_s s)) :=
  {f | IsNonnegFlow (q - f) ∧ f ∈ multiUnitRouteFleetAssign lamHDV lamCRV qCRV t (q - f)}

theorem multiUnitInverseCRVSet_def (lamHDV lamCRV : ℝ) (qCRV : S → ℝ)
    (t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s))
    (q : EuclideanSpace ℝ (Σ s, R_s s)) :
    multiUnitInverseCRVSet lamHDV lamCRV qCRV t q =
      {f | IsNonnegFlow (q - f) ∧ f ∈ multiUnitRouteFleetAssign lamHDV lamCRV qCRV t (q - f)} := rfl

@[simp, grind =] theorem mem_multiUnitInverseCRVSet_iff {lamHDV lamCRV : ℝ} {qCRV : S → ℝ}
    {t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s)}
    {q f : EuclideanSpace ℝ (Σ s, R_s s)} :
    f ∈ multiUnitInverseCRVSet lamHDV lamCRV qCRV t q ↔
      IsNonnegFlow (q - f) ∧ f ∈ multiUnitRouteFleetAssign lamHDV lamCRV qCRV t (q - f) := Iff.rfl

/-- Multi-unit inverse human-driven flow solution set `H⁻¹(q)`. -/
noncomputable def multiUnitInverseHDVSet (lamHDV lamCRV : ℝ) (qCRV : S → ℝ)
    (t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s))
    (q : EuclideanSpace ℝ (Σ s, R_s s)) : Set (EuclideanSpace ℝ (Σ s, R_s s)) :=
  {h | IsNonnegFlow h ∧ q ∈ multiUnitTotalFlowAssign lamHDV lamCRV qCRV t h}

theorem multiUnitInverseHDVSet_def (lamHDV lamCRV : ℝ) (qCRV : S → ℝ)
    (t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s))
    (q : EuclideanSpace ℝ (Σ s, R_s s)) :
    multiUnitInverseHDVSet lamHDV lamCRV qCRV t q =
      {h | IsNonnegFlow h ∧ q ∈ multiUnitTotalFlowAssign lamHDV lamCRV qCRV t h} := rfl

@[simp, grind =] theorem mem_multiUnitInverseHDVSet_iff {lamHDV lamCRV : ℝ} {qCRV : S → ℝ}
    {t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s)}
    {q h : EuclideanSpace ℝ (Σ s, R_s s)} :
    h ∈ multiUnitInverseHDVSet lamHDV lamCRV qCRV t q ↔
      IsNonnegFlow h ∧ q ∈ multiUnitTotalFlowAssign lamHDV lamCRV qCRV t h := Iff.rfl

/-- `h ∈ multiUnitInverseHDVSet` at `q` iff `q - h ∈ multiUnitInverseCRVSet` at `q`. -/
theorem mem_multiUnitInverseHDVSet_iff_sub_mem {lamHDV lamCRV : ℝ} {qCRV : S → ℝ}
    {t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s)}
    {q h : EuclideanSpace ℝ (Σ s, R_s s)} :
    h ∈ multiUnitInverseHDVSet lamHDV lamCRV qCRV t q ↔
      q - h ∈ multiUnitInverseCRVSet lamHDV lamCRV qCRV t q := by
  rw [mem_multiUnitInverseHDVSet_iff, mem_multiUnitTotalFlowAssign_iff,
    mem_multiUnitInverseCRVSet_iff, sub_sub_cancel]

/-- Equivalence between `multiUnitInverseCRVSet` and `multiUnitInverseHDVSet` each having at most
one element at `q`. -/
theorem subsingleton_multiUnitInverseCRVSet_iff_hdv (lamHDV lamCRV : ℝ) (qCRV : S → ℝ)
    (t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s))
    (q : EuclideanSpace ℝ (Σ s, R_s s)) :
    (multiUnitInverseCRVSet lamHDV lamCRV qCRV t q).Subsingleton ↔
      (multiUnitInverseHDVSet lamHDV lamCRV qCRV t q).Subsingleton := by
  refine ⟨fun hsub h₁ hh₁ h₂ hh₂ ↦ sub_right_inj.mp (hsub
    (mem_multiUnitInverseHDVSet_iff_sub_mem.mp hh₁)
    (mem_multiUnitInverseHDVSet_iff_sub_mem.mp hh₂)), fun hsub f₁ hf₁ f₂ hf₂ ↦ sub_right_inj.mp
      (hsub (by rwa [mem_multiUnitInverseHDVSet_iff_sub_mem, sub_sub_cancel])
        (by rwa [mem_multiUnitInverseHDVSet_iff_sub_mem, sub_sub_cancel]))⟩

/-- If `multiUnitInverseCRVSet` at `q` has a member, then `qCRV s ≤ unitFlowSum q s` for all `s`. -/
theorem qCRV_le_unitFlowSum_of_mem_multiUnitInverseCRVSet {lamHDV lamCRV : ℝ} {qCRV : S → ℝ}
    {t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s)}
    {q f : EuclideanSpace ℝ (Σ s, R_s s)}
    (hf : f ∈ multiUnitInverseCRVSet lamHDV lamCRV qCRV t q) (s : S) :
    qCRV s ≤ unitFlowSum q s := by
  have hnn := hf.1.unitFlowSum_nonneg s
  rw [unitFlowSum_sub, (mem_multiUnitFeasibleFlows_iff.mp
    (mem_multiUnitRouteFleetAssign_iff.mp hf.2).1).2 s] at hnn
  linarith

/-- Positive definiteness on multi-unit zero-sum directions (`∀ s, unitFlowSum g s = 0`). -/
def IsMultiUnitZeroSumPosDefOp
    (L : EuclideanSpace ℝ (Σ s, R_s s) →L[ℝ] EuclideanSpace ℝ (Σ s, R_s s)) : Prop :=
  ∀ g ≠ 0, (∀ s, unitFlowSum g s = 0) → 0 < inner ℝ g (L g)

theorem isMultiUnitZeroSumPosDefOp_def
    (L : EuclideanSpace ℝ (Σ s, R_s s) →L[ℝ] EuclideanSpace ℝ (Σ s, R_s s)) :
    IsMultiUnitZeroSumPosDefOp L = ∀ g ≠ 0, (∀ s, unitFlowSum g s = 0) → 0 < inner ℝ g (L g) := rfl

@[simp, grind =] theorem isMultiUnitZeroSumPosDefOp_iff
    {L : EuclideanSpace ℝ (Σ s, R_s s) →L[ℝ] EuclideanSpace ℝ (Σ s, R_s s)} :
    IsMultiUnitZeroSumPosDefOp L ↔ ∀ g ≠ 0, (∀ s, unitFlowSum g s = 0) → 0 < inner ℝ g (L g) :=
  Iff.rfl

/-- Full positive definiteness implies positive definiteness on multi-unit zero-sum directions. -/
theorem IsPosDefOp.isMultiUnitZeroSumPosDefOp
    {L : EuclideanSpace ℝ (Σ s, R_s s) →L[ℝ] EuclideanSpace ℝ (Σ s, R_s s)}
    (hL : IsPosDefOp L) : IsMultiUnitZeroSumPosDefOp L := fun g hg _ ↦ isPosDefOp_iff.mp hL g hg

/-- Aggregate zero-sum positive definiteness implies multi-unit zero-sum positive definiteness. -/
theorem IsZeroSumPosDefOp.isMultiUnitZeroSumPosDefOp
    {L : EuclideanSpace ℝ (Σ s, R_s s) →L[ℝ] EuclideanSpace ℝ (Σ s, R_s s)}
    (hL : IsZeroSumPosDefOp L) : IsMultiUnitZeroSumPosDefOp L := fun g hg hunit ↦
  isZeroSumPosDefOp_iff.mp hL g hg <|
    (flowSum_eq_sum_unitFlowSum g).trans (Finset.sum_eq_zero fun s _ ↦ hunit s)

end MultiUnitSimplexAndOperators

end MultiUnitDefs

/-! ### 2. Multi-OD inverse fleet assignment theorem, fiber disjointness, and link extensions -/

section MultiUnitInverseTheorem

variable {S : Type*} {R_s : S → Type*} [Fintype S] [∀ s, Fintype (R_s s)]

/-- First-order variational inequality for a multi-unit local route fleet minimizer `f` at `h`. -/
theorem first_order_opt_multiUnitLocalRouteFleetAssign {lamHDV lamCRV : ℝ} {qCRV : S → ℝ}
    {t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s)}
    {Dt : EuclideanSpace ℝ (Σ s, R_s s) →L[ℝ] EuclideanSpace ℝ (Σ s, R_s s)}
    {h f f' : EuclideanSpace ℝ (Σ s, R_s s)} (ht : HasFDerivAt t Dt (h + f))
    (hf : f ∈ multiUnitLocalRouteFleetAssign lamHDV lamCRV qCRV t h)
    (hf' : f' ∈ multiUnitFeasibleFlows R_s qCRV) :
    0 ≤ lamCRV * inner ℝ (f' - f) (t (h + f)) +
      inner ℝ (lamHDV • h + lamCRV • f) (Dt (f' - f)) := by
  obtain ⟨hf_feas, hmin⟩ := mem_multiUnitLocalRouteFleetAssign_iff.mp hf
  let γ : ℝ → EuclideanSpace ℝ (Σ s, R_s s) := fun δ ↦ f + δ • (f' - f)
  have hmaps : MapsTo γ (Icc (0 : ℝ) 1) (multiUnitFeasibleFlows R_s qCRV) := fun δ hδ ↦ by
    have hconv_eq : γ δ = (1 - δ) • f + δ • f' := by ext p; simp [γ]; ring
    rw [hconv_eq]; exact convex_multiUnitFeasibleFlows R_s qCRV hf_feas hf'
      (sub_nonneg.mpr hδ.2) hδ.1 (sub_add_cancel 1 δ)
  have h0 : γ 0 = f := by simp [γ]
  have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγ_tendsto : Tendsto γ (𝓝[Icc (0 : ℝ) 1] 0) (𝓝[multiUnitFeasibleFlows R_s qCRV] f) :=
    h0 ▸ hγ_cont.continuousWithinAt.tendsto_nhdsWithin hmaps
  have hmin_nhds := eventually_nhdsWithin_iff.mp
    (by simpa [h0] using hγ_tendsto.eventually hmin :
      ∀ᶠ δ in 𝓝[Icc (0 : ℝ) 1] (0 : ℝ),
        fleetObj lamHDV lamCRV t h (γ 0) ≤ fleetObj lamHDV lamCRV t h (γ δ))
  have hderiv := hasDerivAt_fleetObj_line lamHDV lamCRV ht (f' - f)
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left (nhdsGT_le_nhdsNE 0)) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one, nhdsWithin_le_nhds hmin_nhds] with δ hδ hle
  rw [slope_def_field, sub_zero]
  exact div_nonneg (sub_nonneg.mpr (hle (Ioo_subset_Icc_self hδ))) hδ.1.le

/-- First-order variational inequality in terms of total flow `q` and multi-unit local minimizer
`f ∈ multiUnitLocalRouteFleetAssign lamHDV lamCRV qCRV t (q - f)`. -/
theorem first_order_opt_sub_multiUnitLocalRouteFleetAssign {lamHDV lamCRV : ℝ} {qCRV : S → ℝ}
    {t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s)}
    {Dt : EuclideanSpace ℝ (Σ s, R_s s) →L[ℝ] EuclideanSpace ℝ (Σ s, R_s s)}
    {q f f' : EuclideanSpace ℝ (Σ s, R_s s)} (ht : HasFDerivAt t Dt q)
    (hf : f ∈ multiUnitLocalRouteFleetAssign lamHDV lamCRV qCRV t (q - f))
    (hf' : f' ∈ multiUnitFeasibleFlows R_s qCRV) :
    0 ≤ lamCRV * inner ℝ (f' - f) (t q) +
      inner ℝ ((lamCRV - lamHDV) • f + lamHDV • q) (Dt (f' - f)) := by
  have ht' : HasFDerivAt t Dt (q - f + f) := by simpa [sub_add_cancel] using ht
  have hw : lamHDV • (q - f) + lamCRV • f = (lamCRV - lamHDV) • f + lamHDV • q := by
    ext p; simp; ring
  simpa [sub_add_cancel, hw] using first_order_opt_multiUnitLocalRouteFleetAssign ht' hf hf'

/-- Variational inequality `(lamCRV - lamHDV) * ⟨f₂ - f₁, Dt (f₂ - f₁)⟩ ≤ 0` for two multi-unit
local route fleet minimizers generating the same total flow `q`. -/
theorem nonpos_mul_inner_of_mem_multiUnitLocalRouteFleetAssign_sub
    {lamHDV lamCRV : ℝ} {qCRV : S → ℝ}
    {t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s)}
    {Dt : EuclideanSpace ℝ (Σ s, R_s s) →L[ℝ] EuclideanSpace ℝ (Σ s, R_s s)}
    {q f₁ f₂ : EuclideanSpace ℝ (Σ s, R_s s)} (ht : HasFDerivAt t Dt q)
    (hf₁ : f₁ ∈ multiUnitLocalRouteFleetAssign lamHDV lamCRV qCRV t (q - f₁))
    (hf₂ : f₂ ∈ multiUnitLocalRouteFleetAssign lamHDV lamCRV qCRV t (q - f₂)) :
    (lamCRV - lamHDV) * inner ℝ (f₂ - f₁) (Dt (f₂ - f₁)) ≤ 0 := by
  have h1 := first_order_opt_sub_multiUnitLocalRouteFleetAssign ht hf₁ hf₂.1
  have h2 := first_order_opt_sub_multiUnitLocalRouteFleetAssign ht hf₂ hf₁.1
  rw [(neg_sub f₂ f₁).symm, map_neg, inner_neg_left, inner_neg_right] at h2
  simp only [inner_add_left, real_inner_smul_left] at h1 h2
  have heq : (lamCRV - lamHDV) * inner ℝ f₁ (Dt (f₂ - f₁)) -
      (lamCRV - lamHDV) * inner ℝ f₂ (Dt (f₂ - f₁)) =
      -((lamCRV - lamHDV) * inner ℝ (f₂ - f₁) (Dt (f₂ - f₁))) := by rw [inner_sub_left]; ring
  linarith

/-- Multi-OD local inverse uniqueness on unitwise zero-sum feasible directions. -/
theorem eq_of_mem_multiUnitLocalRouteFleetAssign_sub {lamHDV lamCRV : ℝ} {qCRV : S → ℝ}
    (hlam : lamHDV < lamCRV) {t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s)}
    {Dt : EuclideanSpace ℝ (Σ s, R_s s) →L[ℝ] EuclideanSpace ℝ (Σ s, R_s s)}
    {q f₁ f₂ : EuclideanSpace ℝ (Σ s, R_s s)} (ht : HasFDerivAt t Dt q)
    (hpos : IsMultiUnitZeroSumPosDefOp Dt)
    (hf₁ : f₁ ∈ multiUnitLocalRouteFleetAssign lamHDV lamCRV qCRV t (q - f₁))
    (hf₂ : f₂ ∈ multiUnitLocalRouteFleetAssign lamHDV lamCRV qCRV t (q - f₂)) :
    f₁ = f₂ := by
  by_contra hne
  have hg_sum : ∀ s, unitFlowSum (f₂ - f₁) s = 0 := fun s ↦ by
    rw [unitFlowSum_sub, hf₂.1.2 s, hf₁.1.2 s, sub_self]
  exact (mul_pos (sub_pos.mpr hlam)
    (isMultiUnitZeroSumPosDefOp_iff.mp hpos (f₂ - f₁) (sub_ne_zero.mpr (Ne.symm hne))
      hg_sum)).not_ge (nonpos_mul_inner_of_mem_multiUnitLocalRouteFleetAssign_sub ht hf₁ hf₂)

/-- Multi-OD global inverse uniqueness on unitwise zero-sum feasible directions. -/
theorem eq_of_mem_multiUnitRouteFleetAssign_sub {lamHDV lamCRV : ℝ} {qCRV : S → ℝ}
    (hlam : lamHDV < lamCRV) {t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s)}
    {Dt : EuclideanSpace ℝ (Σ s, R_s s) →L[ℝ] EuclideanSpace ℝ (Σ s, R_s s)}
    {q f₁ f₂ : EuclideanSpace ℝ (Σ s, R_s s)} (ht : HasFDerivAt t Dt q)
    (hpos : IsMultiUnitZeroSumPosDefOp Dt)
    (hf₁ : f₁ ∈ multiUnitRouteFleetAssign lamHDV lamCRV qCRV t (q - f₁))
    (hf₂ : f₂ ∈ multiUnitRouteFleetAssign lamHDV lamCRV qCRV t (q - f₂)) :
    f₁ = f₂ :=
  eq_of_mem_multiUnitLocalRouteFleetAssign_sub hlam ht hpos
    (multiUnitRouteFleetAssign_subset_local _ _ _ _ _ hf₁)
    (multiUnitRouteFleetAssign_subset_local _ _ _ _ _ hf₂)

/-- Multi-OD inverse fleet assignment theorem (`multiUnitInverseCRVSet` formulation). -/
theorem subsingleton_multiUnitInverseCRVSet_of_isMultiUnitZeroSumPosDefOp
    {lamHDV lamCRV : ℝ} (hlam : lamHDV < lamCRV) (qCRV : S → ℝ)
    {t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s)}
    {q : EuclideanSpace ℝ (Σ s, R_s s)} (ht : DifferentiableAt ℝ t q)
    (hpos : IsMultiUnitZeroSumPosDefOp (fderiv ℝ t q)) :
    (multiUnitInverseCRVSet lamHDV lamCRV qCRV t q).Subsingleton :=
  fun _ hf₁ _ hf₂ ↦ eq_of_mem_multiUnitRouteFleetAssign_sub hlam ht.hasFDerivAt hpos hf₁.2 hf₂.2

/-- Multi-OD inverse HDV flow uniqueness under unitwise zero-sum positive definiteness. -/
theorem subsingleton_multiUnitInverseHDVSet_of_isMultiUnitZeroSumPosDefOp
    {lamHDV lamCRV : ℝ} (hlam : lamHDV < lamCRV) (qCRV : S → ℝ)
    {t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s)}
    {q : EuclideanSpace ℝ (Σ s, R_s s)} (ht : DifferentiableAt ℝ t q)
    (hpos : IsMultiUnitZeroSumPosDefOp (fderiv ℝ t q)) :
    (multiUnitInverseHDVSet lamHDV lamCRV qCRV t q).Subsingleton :=
  (subsingleton_multiUnitInverseCRVSet_iff_hdv lamHDV lamCRV qCRV t q).mp
    (subsingleton_multiUnitInverseCRVSet_of_isMultiUnitZeroSumPosDefOp hlam qCRV ht hpos)

/-- Multi-OD inverse fleet assignment theorem under full positive definiteness of `fderiv ℝ t q`. -/
theorem subsingleton_multiUnitInverseCRVSet {lamHDV lamCRV : ℝ} (hlam : lamHDV < lamCRV)
    (qCRV : S → ℝ) {t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s)}
    {q : EuclideanSpace ℝ (Σ s, R_s s)} (ht : DifferentiableAt ℝ t q)
    (hpos : IsPosDefOp (fderiv ℝ t q)) :
    (multiUnitInverseCRVSet lamHDV lamCRV qCRV t q).Subsingleton :=
  subsingleton_multiUnitInverseCRVSet_of_isMultiUnitZeroSumPosDefOp hlam qCRV ht
    hpos.isMultiUnitZeroSumPosDefOp

/-- Multi-OD inverse HDV flow uniqueness under full positive definiteness of `fderiv ℝ t q`. -/
theorem subsingleton_multiUnitInverseHDVSet {lamHDV lamCRV : ℝ} (hlam : lamHDV < lamCRV)
    (qCRV : S → ℝ) {t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s)}
    {q : EuclideanSpace ℝ (Σ s, R_s s)} (ht : DifferentiableAt ℝ t q)
    (hpos : IsPosDefOp (fderiv ℝ t q)) :
    (multiUnitInverseHDVSet lamHDV lamCRV qCRV t q).Subsingleton :=
  subsingleton_multiUnitInverseHDVSet_of_isMultiUnitZeroSumPosDefOp hlam qCRV ht
    hpos.isMultiUnitZeroSumPosDefOp

/-- Single-valuedness of `q ↦ qCRV` across all total flows `q` is equivalent to fiber disjointness
of the **total-flow** operator `H` (`multiUnitTotalFlowAssign`), rather than of `G`. -/
theorem forall_subsingleton_multiUnitInverseCRVSet_iff_disjoint_totalFlowAssign
    (lamHDV lamCRV : ℝ) (qCRV : S → ℝ)
    (t : EuclideanSpace ℝ (Σ s, R_s s) → EuclideanSpace ℝ (Σ s, R_s s)) :
    (∀ q, (multiUnitInverseCRVSet lamHDV lamCRV qCRV t q).Subsingleton) ↔
      ∀ h₁ h₂, IsNonnegFlow h₁ → IsNonnegFlow h₂ →
        (multiUnitTotalFlowAssign lamHDV lamCRV qCRV t h₁ ∩
          multiUnitTotalFlowAssign lamHDV lamCRV qCRV t h₂).Nonempty → h₁ = h₂ :=
  ⟨fun hall _ _ hh₁ hh₂ ⟨q, hq₁, hq₂⟩ ↦
    (subsingleton_multiUnitInverseCRVSet_iff_hdv lamHDV lamCRV qCRV t q).mp (hall q)
      ⟨hh₁, hq₁⟩ ⟨hh₂, hq₂⟩,
    fun hdisj q _ hf₁ _ hf₂ ↦
      (subsingleton_multiUnitInverseCRVSet_iff_hdv lamHDV lamCRV qCRV t q).mpr
        (fun _ hh₁ _ hh₂ ↦ hdisj _ _ hh₁.1 hh₂.1 ⟨q, hh₁.2, hh₂.2⟩) hf₁ hf₂⟩

end MultiUnitInverseTheorem

namespace CRVUnit

/-- Multi-OD inverse fleet assignment theorem indexed by `u : S → CRVUnit V` under unitwise
zero-sum positive definiteness of `fderiv ℝ t q`. -/
theorem subsingleton_multiUnitInverseCRVSet {V S : Type*} [Fintype S] (u : S → CRVUnit V)
    [∀ s, Fintype (u s).Routes] {lamHDV lamCRV : ℝ} (hlam : lamHDV < lamCRV)
    {t : EuclideanSpace ℝ (Σ s, (u s).Routes) → EuclideanSpace ℝ (Σ s, (u s).Routes)}
    {q : EuclideanSpace ℝ (Σ s, (u s).Routes)} (ht : DifferentiableAt ℝ t q)
    (hpos : IsMultiUnitZeroSumPosDefOp (fderiv ℝ t q)) :
    (multiUnitInverseCRVSet lamHDV lamCRV (fun s ↦ (u s).qCRV) t q).Subsingleton :=
  subsingleton_multiUnitInverseCRVSet_of_isMultiUnitZeroSumPosDefOp hlam (fun s ↦ (u s).qCRV) ht
    hpos

/-- Multi-OD inverse fleet assignment theorem indexed by `u : S → CRVUnit V` under ambient
positive definiteness of `fderiv ℝ t q`. -/
theorem subsingleton_multiUnitInverseCRVSet_of_isPosDefOp {V S : Type*} [Fintype S]
    (u : S → CRVUnit V) [∀ s, Fintype (u s).Routes] {lamHDV lamCRV : ℝ} (hlam : lamHDV < lamCRV)
    {t : EuclideanSpace ℝ (Σ s, (u s).Routes) → EuclideanSpace ℝ (Σ s, (u s).Routes)}
    {q : EuclideanSpace ℝ (Σ s, (u s).Routes)} (ht : DifferentiableAt ℝ t q)
    (hpos : IsPosDefOp (fderiv ℝ t q)) :
    (multiUnitInverseCRVSet lamHDV lamCRV (fun s ↦ (u s).qCRV) t q).Subsingleton :=
  subsingleton_multiUnitInverseCRVSet u hlam ht hpos.isMultiUnitZeroSumPosDefOp

/-- Multi-OD inverse HDV flow uniqueness indexed by `u : S → CRVUnit V` under unitwise zero-sum
positive definiteness of `fderiv ℝ t q`. -/
theorem subsingleton_multiUnitInverseHDVSet {V S : Type*} [Fintype S] (u : S → CRVUnit V)
    [∀ s, Fintype (u s).Routes] {lamHDV lamCRV : ℝ} (hlam : lamHDV < lamCRV)
    {t : EuclideanSpace ℝ (Σ s, (u s).Routes) → EuclideanSpace ℝ (Σ s, (u s).Routes)}
    {q : EuclideanSpace ℝ (Σ s, (u s).Routes)} (ht : DifferentiableAt ℝ t q)
    (hpos : IsMultiUnitZeroSumPosDefOp (fderiv ℝ t q)) :
    (multiUnitInverseHDVSet lamHDV lamCRV (fun s ↦ (u s).qCRV) t q).Subsingleton :=
  subsingleton_multiUnitInverseHDVSet_of_isMultiUnitZeroSumPosDefOp hlam (fun s ↦ (u s).qCRV) ht
    hpos

/-- Equivalence between single-valuedness of `q ↦ qCRV` and fiber disjointness of the multi-unit
total-flow operator `H` indexed by `u : S → CRVUnit V`. -/
theorem forall_subsingleton_multiUnitInverseCRVSet_iff_disjoint_totalFlowAssign
    {V S : Type*} [Fintype S] (u : S → CRVUnit V) [∀ s, Fintype (u s).Routes]
    (lamHDV lamCRV : ℝ)
    (t : EuclideanSpace ℝ (Σ s, (u s).Routes) → EuclideanSpace ℝ (Σ s, (u s).Routes)) :
    (∀ q, (multiUnitInverseCRVSet lamHDV lamCRV (fun s ↦ (u s).qCRV) t q).Subsingleton) ↔
      ∀ h₁ h₂, IsNonnegFlow h₁ → IsNonnegFlow h₂ →
        (multiUnitTotalFlowAssign lamHDV lamCRV (fun s ↦ (u s).qCRV) t h₁ ∩
          multiUnitTotalFlowAssign lamHDV lamCRV (fun s ↦ (u s).qCRV) t h₂).Nonempty →
        h₁ = h₂ :=
  ⟨fun hall _ _ hh₁ hh₂ ⟨q, hq₁, hq₂⟩ ↦
    (subsingleton_multiUnitInverseCRVSet_iff_hdv lamHDV lamCRV (fun s ↦ (u s).qCRV) t q).mp
      (hall q) ⟨hh₁, hq₁⟩ ⟨hh₂, hq₂⟩,
    fun hdisj q _ hf₁ _ hf₂ ↦
      (subsingleton_multiUnitInverseCRVSet_iff_hdv lamHDV lamCRV (fun s ↦ (u s).qCRV) t q).mpr
        (fun _ hh₁ _ hh₂ ↦ hdisj _ _ hh₁.1 hh₂.1 ⟨q, hh₁.2, hh₂.2⟩) hf₁ hf₂⟩

end CRVUnit

/-! ### 3. Counterexamples to injectivity of `G` and multi-OD link-additive theorems -/

section NonInjectivityAndLinkExtensions

/-- Smoothness, strict monotonicity, and strict convexity of `quadBPR` on `Set.Ici 0`. -/
theorem quadBPR_reg :
    ContDiff ℝ ⊤ quadBPR ∧ StrictMonoOn quadBPR (Ici 0) ∧ StrictConvexOn ℝ (Ici 0) quadBPR := by
  refine ⟨ContDiff.add contDiff_const (contDiff_id.pow 2),
    fun x hx y hy hxy ↦ by simp only [mem_Ici] at hx hy; simp only [quadBPR_apply]; nlinarith,
    strictConvexOn_of_deriv2_pos' (convex_Ici 0)
      (continuous_const.add (continuous_pow 2)).continuousOn fun x _ ↦ ?_⟩
  have hd1 : deriv quadBPR = fun z : ℝ ↦ 2 * z := funext fun z ↦ by
    have h : HasDerivAt quadBPR (2 * z) z := by
      rw [quadBPR_def]; simpa [pow_one] using (hasDerivAt_pow 2 z).const_add 1
    exact h.deriv
  have hd2 : HasDerivAt (deriv quadBPR) 2 x := by
    rw [hd1]; simpa using (hasDerivAt_id x).const_mul 2
  change 0 < deriv (deriv quadBPR) x; rw [hd2.deriv]; norm_num

private lemma routeFleetAssign_malicious_quadBPR_eq_corner {a b : ℝ} (hab : b < a)
    (hsum : a + b = 50) :
    routeFleetAssign (-1) 0 50 (indepLinkDelayVec fun _ : Fin 2 ↦ quadBPR) (vec2 a b) =
      {vec2 50 0} := by
  have hf₀ : vec2 50 0 ∈ feasibleFlows (Fin 2) 50 := by rw [mem_feasibleFlows_vec2_iff]; norm_num
  have hfact : ∀ x y : ℝ, x + y = 50 →
      (-1 * a + 0 * x) * (1 + (a + x) ^ 2) + (-1 * b + 0 * y) * (1 + (b + y) ^ 2) -
        ((-1 * a + 0 * 50) * (1 + (a + 50) ^ 2) + (-1 * b + 0 * 0) * (1 + (b + 0) ^ 2)) =
      y * (2 * (a - b) * (a + b) + 100 * a - (a + b) * y) := by
    intro x y hxy; rw [show x = 50 - y by linarith]; ring
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨?_, fun f hf ↦ ?_⟩
  · rw [mem_routeFleetAssign_iff_forall]; refine ⟨hf₀, fun f' hf' ↦ ?_⟩
    have hf'0 : 0 ≤ f'.ofLp 0 := isNonnegFlow_iff.mp hf'.1 0
    have hf'1 : 0 ≤ f'.ofLp 1 := isNonnegFlow_iff.mp hf'.1 1
    have hf's : f'.ofLp 0 + f'.ofLp 1 = 50 := by simpa [flowSum_def, Fin.sum_univ_two] using hf'.2
    simp only [fleetObj_indepLinkDelayVec_eq_sum, Fin.sum_univ_two, singleLinkObj_def,
      quadBPR_apply, vec2_ofLp_zero, vec2_ofLp_one]
    have hd := hfact (f'.ofLp 0) (f'.ofLp 1) hf's; rw [hsum] at hd; nlinarith
  · rw [mem_routeFleetAssign_iff_forall] at hf
    have hf0 : 0 ≤ f.ofLp 0 := isNonnegFlow_iff.mp hf.1.1 0
    have hf1 : 0 ≤ f.ofLp 1 := isNonnegFlow_iff.mp hf.1.1 1
    have hfs : f.ofLp 0 + f.ofLp 1 = 50 := by simpa [flowSum_def, Fin.sum_univ_two] using hf.1.2
    have hle := hf.2 (vec2 50 0) hf₀
    simp only [fleetObj_indepLinkDelayVec_eq_sum, Fin.sum_univ_two, singleLinkObj_def,
      quadBPR_apply, vec2_ofLp_zero, vec2_ofLp_one] at hle
    have hd := hfact (f.ofLp 0) (f.ofLp 1) hfs; rw [hsum] at hd
    have hy0 : f.ofLp 1 = 0 := by nlinarith
    have hx50 : f.ofLp 0 = 50 := by linarith
    ext i; fin_cases i <;> simp [hx50, hy0]

/-- Malicious-strategy counterexample (`lamHDV = -1 < 0 = lamCRV`, `qCRV = 50`) to injectivity of
`G` (`routeFleetAssign`) under `quadBPR`: `vec2 26 24 ≠ vec2 27 23` both have total HDV demand `50`
and both map to `{vec2 50 0}`. -/
theorem not_injective_routeFleetAssign_malicious :
    let t := indepLinkDelayVec fun _ : Fin 2 ↦ quadBPR
    (-1 : ℝ) < 0 ∧ ContDiff ℝ ⊤ quadBPR ∧ StrictMonoOn quadBPR (Ici 0) ∧
      StrictConvexOn ℝ (Ici 0) quadBPR ∧
      vec2 26 24 ∈ feasibleFlows (Fin 2) 50 ∧ vec2 27 23 ∈ feasibleFlows (Fin 2) 50 ∧
      vec2 26 24 ≠ vec2 27 23 ∧
      routeFleetAssign (-1) 0 50 t (vec2 26 24) = {vec2 50 0} ∧
      routeFleetAssign (-1) 0 50 t (vec2 27 23) = {vec2 50 0} :=
  ⟨by norm_num, quadBPR_reg.1, quadBPR_reg.2.1, quadBPR_reg.2.2,
    by rw [mem_feasibleFlows_vec2_iff]; norm_num, by rw [mem_feasibleFlows_vec2_iff]; norm_num,
    by rw [ne_eq, vec2_eq_iff]; norm_num,
    routeFleetAssign_malicious_quadBPR_eq_corner (by norm_num) (by norm_num),
    routeFleetAssign_malicious_quadBPR_eq_corner (by norm_num) (by norm_num)⟩

private lemma routeFleetAssign_selfish_quadBPR_eq_corner {a b : ℝ} (ha : 0 ≤ a)
    (hab : a + 20 ≤ b) :
    routeFleetAssign 0 1 10 (indepLinkDelayVec fun _ : Fin 2 ↦ quadBPR) (vec2 a b) =
      {vec2 10 0} := by
  have hf₀ : vec2 10 0 ∈ feasibleFlows (Fin 2) 10 := by rw [mem_feasibleFlows_vec2_iff]; norm_num
  have hfact : ∀ x y : ℝ, x + y = 10 →
      (0 * a + 1 * x) * (1 + (a + x) ^ 2) + (0 * b + 1 * y) * (1 + (b + y) ^ 2) -
        ((0 * a + 1 * 10) * (1 + (a + 10) ^ 2) + (0 * b + 1 * 0) * (1 + (b + 0) ^ 2)) =
      y * ((b ^ 2 - (a + 20) ^ 2 + 100) + (2 * b + 2 * a + 30) * y) := by
    intro x y hxy; rw [show x = 10 - y by linarith]; ring
  have hb_sq : (a + 20) ^ 2 ≤ b ^ 2 := by nlinarith
  refine Set.eq_singleton_iff_unique_mem.mpr ⟨?_, fun f hf ↦ ?_⟩
  · rw [mem_routeFleetAssign_iff_forall]; refine ⟨hf₀, fun f' hf' ↦ ?_⟩
    have hf'1 : 0 ≤ f'.ofLp 1 := isNonnegFlow_iff.mp hf'.1 1
    have hf's : f'.ofLp 0 + f'.ofLp 1 = 10 := by simpa [flowSum_def, Fin.sum_univ_two] using hf'.2
    simp only [fleetObj_indepLinkDelayVec_eq_sum, Fin.sum_univ_two, singleLinkObj_def,
      quadBPR_apply, vec2_ofLp_zero, vec2_ofLp_one]
    have hd := hfact (f'.ofLp 0) (f'.ofLp 1) hf's
    have hnn := mul_nonneg hf'1 (show 0 ≤ (b ^ 2 - (a + 20) ^ 2 + 100) +
      (2 * b + 2 * a + 30) * f'.ofLp 1 by nlinarith)
    linarith
  · rw [mem_routeFleetAssign_iff_forall] at hf
    have hf1 : 0 ≤ f.ofLp 1 := isNonnegFlow_iff.mp hf.1.1 1
    have hfs : f.ofLp 0 + f.ofLp 1 = 10 := by simpa [flowSum_def, Fin.sum_univ_two] using hf.1.2
    have hle := hf.2 (vec2 10 0) hf₀
    simp only [fleetObj_indepLinkDelayVec_eq_sum, Fin.sum_univ_two, singleLinkObj_def,
      quadBPR_apply, vec2_ofLp_zero, vec2_ofLp_one] at hle
    have hd := hfact (f.ofLp 0) (f.ofLp 1) hfs
    have hpos : 0 < (b ^ 2 - (a + 20) ^ 2 + 100) + (2 * b + 2 * a + 30) * f.ofLp 1 := by nlinarith
    have hy0 : f.ofLp 1 = 0 := by nlinarith
    have hx10 : f.ofLp 0 = 10 := by linarith
    ext i; fin_cases i <;> simp [hx10, hy0]

/-- Selfish-strategy counterexample (`lamHDV = 0 < 1 = lamCRV`, `qCRV = 10`) to injectivity of `G`
(`routeFleetAssign`) under `quadBPR`: `vec2 0 40 ≠ vec2 1 39` both have total HDV demand `40` and
both map to `{vec2 10 0}`. -/
theorem not_injective_routeFleetAssign_selfish :
    let t := indepLinkDelayVec fun _ : Fin 2 ↦ quadBPR
    (0 : ℝ) < 1 ∧ ContDiff ℝ ⊤ quadBPR ∧ StrictMonoOn quadBPR (Ici 0) ∧
      StrictConvexOn ℝ (Ici 0) quadBPR ∧
      vec2 0 40 ∈ feasibleFlows (Fin 2) 40 ∧ vec2 1 39 ∈ feasibleFlows (Fin 2) 40 ∧
      vec2 0 40 ≠ vec2 1 39 ∧
      routeFleetAssign 0 1 10 t (vec2 0 40) = {vec2 10 0} ∧
      routeFleetAssign 0 1 10 t (vec2 1 39) = {vec2 10 0} :=
  ⟨zero_lt_one, quadBPR_reg.1, quadBPR_reg.2.1, quadBPR_reg.2.2,
    by rw [mem_feasibleFlows_vec2_iff]; norm_num, by rw [mem_feasibleFlows_vec2_iff]; norm_num,
    by rw [ne_eq, vec2_eq_iff]; norm_num,
    routeFleetAssign_selfish_quadBPR_eq_corner le_rfl (by norm_num),
    routeFleetAssign_selfish_quadBPR_eq_corner (by norm_num) (by norm_num)⟩

/-- Single-unit (`S = Unit`) `multiUnitRouteFleetAssign` version of the selfish non-injectivity
counterexample. -/
theorem not_injective_multiUnitRouteFleetAssign_selfish :
    let t0 := indepLinkDelayVec fun _ : Fin 2 ↦ quadBPR
    let t : EuclideanSpace ℝ (Σ _ : Unit, Fin 2) → EuclideanSpace ℝ (Σ _ : Unit, Fin 2) :=
      fun q ↦ (singleUnitEquiv (Fin 2)).symm (t0 (singleUnitEquiv (Fin 2) q))
    let h₁ := (singleUnitEquiv (Fin 2)).symm (vec2 0 40)
    let h₂ := (singleUnitEquiv (Fin 2)).symm (vec2 1 39)
    h₁ ∈ multiUnitFeasibleFlows (fun _ : Unit ↦ Fin 2) (fun _ ↦ 40) ∧
      h₂ ∈ multiUnitFeasibleFlows (fun _ : Unit ↦ Fin 2) (fun _ ↦ 40) ∧ h₁ ≠ h₂ ∧
      multiUnitRouteFleetAssign 0 1 (fun _ : Unit ↦ 10) t h₁ =
        multiUnitRouteFleetAssign 0 1 (fun _ : Unit ↦ 10) t h₂ := by
  intro t0 t h₁ h₂
  have h1_eq := image_singleUnitEquiv_multiUnitRouteFleetAssign 0 1 (fun _ : Unit ↦ 10) t0
    (vec2 0 40)
  have h2_eq := image_singleUnitEquiv_multiUnitRouteFleetAssign 0 1 (fun _ : Unit ↦ 10) t0
    (vec2 1 39)
  rw [routeFleetAssign_selfish_quadBPR_eq_corner le_rfl (by norm_num)] at h1_eq
  rw [routeFleetAssign_selfish_quadBPR_eq_corner (by norm_num) (by norm_num)] at h2_eq
  refine ⟨⟨isNonnegFlow_iff.mpr fun ⟨_, r⟩ ↦ by fin_cases r <;> simp [h₁], fun ⟨⟩ ↦ by simp [h₁]⟩,
    ⟨isNonnegFlow_iff.mpr fun ⟨_, r⟩ ↦ by fin_cases r <;> simp [h₂],
      fun ⟨⟩ ↦ by simp [h₂]; norm_num⟩, fun heq ↦ ?_,
    Set.image_injective.mpr (singleUnitEquiv (Fin 2)).injective (h1_eq.trans h2_eq.symm)⟩
  have hv : vec2 0 40 = vec2 1 39 := by simpa [h₁, h₂] using congrArg (singleUnitEquiv (Fin 2)) heq
  rw [vec2_eq_iff] at hv; norm_num at hv

section MultiUnitLinkAdditive

variable {S A : Type*} {R_s : S → Type*} [Fintype S] [∀ s, Fintype (R_s s)] [Fintype A]

/-- Multi-OD link-flow inverse uniqueness for linearly dependent routes (local-minimizer form). -/
theorem routeToLink_eq_of_mem_multiUnitLocalRouteFleetAssign_indepLinkRouteDelay
    (I : Matrix (Σ s, R_s s) A ℝ) {lamHDV lamCRV : ℝ} {qCRV : S → ℝ} (hlam : lamHDV < lamCRV)
    {τ : A → ℝ → ℝ} {q f₁ f₂ : EuclideanSpace ℝ (Σ s, R_s s)}
    (hτ : ∀ α : A, DifferentiableAt ℝ (τ α) ((routeToLink I q).ofLp α))
    (hd : ∀ α : A, 0 < deriv (τ α) ((routeToLink I q).ofLp α))
    (hf₁ : f₁ ∈ multiUnitLocalRouteFleetAssign lamHDV lamCRV qCRV (indepLinkRouteDelay I τ)
      (q - f₁))
    (hf₂ : f₂ ∈ multiUnitLocalRouteFleetAssign lamHDV lamCRV qCRV (indepLinkRouteDelay I τ)
      (q - f₂)) :
    routeToLink I f₁ = routeToLink I f₂ := by
  have ht := (differentiableAt_indepLinkRouteDelay I hτ).hasFDerivAt
  have hnonpos := nonpos_mul_inner_of_mem_multiUnitLocalRouteFleetAssign_sub ht hf₁ hf₂
  have hquad_nonpos : inner ℝ (f₂ - f₁) (fderiv ℝ (indepLinkRouteDelay I τ) q (f₂ - f₁)) ≤ 0 := by
    by_contra! hpos; exact (mul_pos (sub_pos.mpr hlam) hpos).not_ge hnonpos
  rw [inner_fderiv_indepLinkRouteDelay I hτ] at hquad_nonpos
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun α _ ↦
    mul_nonneg (hd α).le (sq_nonneg _)).mp
    (le_antisymm hquad_nonpos (Finset.sum_nonneg fun α _ ↦ mul_nonneg (hd α).le (sq_nonneg _)))
  have hsub_zero : routeToLink I (f₂ - f₁) = 0 := by
    ext α
    simpa using sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (hall α (Finset.mem_univ α))).resolve_left (hd α).ne')
  rw [map_sub, sub_eq_zero] at hsub_zero; exact hsub_zero.symm

/-- Global-minimizer form of multi-OD link-flow inverse uniqueness for separable link-additive
systems. -/
theorem routeToLink_eq_of_mem_multiUnitRouteFleetAssign_indepLinkRouteDelay
    (I : Matrix (Σ s, R_s s) A ℝ) {lamHDV lamCRV : ℝ} {qCRV : S → ℝ} (hlam : lamHDV < lamCRV)
    {τ : A → ℝ → ℝ} {q f₁ f₂ : EuclideanSpace ℝ (Σ s, R_s s)}
    (hτ : ∀ α : A, DifferentiableAt ℝ (τ α) ((routeToLink I q).ofLp α))
    (hd : ∀ α : A, 0 < deriv (τ α) ((routeToLink I q).ofLp α))
    (hf₁ : f₁ ∈ multiUnitRouteFleetAssign lamHDV lamCRV qCRV (indepLinkRouteDelay I τ) (q - f₁))
    (hf₂ : f₂ ∈ multiUnitRouteFleetAssign lamHDV lamCRV qCRV (indepLinkRouteDelay I τ) (q - f₂)) :
    routeToLink I f₁ = routeToLink I f₂ :=
  routeToLink_eq_of_mem_multiUnitLocalRouteFleetAssign_indepLinkRouteDelay I hlam hτ hd
    (multiUnitRouteFleetAssign_subset_local _ _ _ _ _ hf₁)
    (multiUnitRouteFleetAssign_subset_local _ _ _ _ _ hf₂)

/-- Under `lamHDV < lamCRV` and strictly positive link-delay derivatives at `routeToLink I q`, the
image under `routeToLink I` of `multiUnitInverseCRVSet` at `q` has at most one element. -/
theorem subsingleton_image_routeToLink_multiUnitInverseCRVSet
    (I : Matrix (Σ s, R_s s) A ℝ) {lamHDV lamCRV : ℝ} (hlam : lamHDV < lamCRV) (qCRV : S → ℝ)
    {τ : A → ℝ → ℝ} {q : EuclideanSpace ℝ (Σ s, R_s s)}
    (hτ : ∀ α : A, DifferentiableAt ℝ (τ α) ((routeToLink I q).ofLp α))
    (hd : ∀ α : A, 0 < deriv (τ α) ((routeToLink I q).ofLp α)) :
    (routeToLink I ''
      multiUnitInverseCRVSet lamHDV lamCRV qCRV (indepLinkRouteDelay I τ) q).Subsingleton := by
  rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩
  exact routeToLink_eq_of_mem_multiUnitRouteFleetAssign_indepLinkRouteDelay I hlam hτ hd
    (mem_multiUnitInverseCRVSet_iff.mp hf₁).2 (mem_multiUnitInverseCRVSet_iff.mp hf₂).2

/-- Total-link-flow form of multi-OD link-flow inverse uniqueness: if `routeToLink I q₁ = a` and
`routeToLink I q₂ = a`, `lamHDV < lamCRV`, and `0 < deriv (τ α) (a_α)` for every differentiable
link delay `τ α`, then any two multi-unit local fleet route minimizers at `q₁` and `q₂` induce the
same CRV link flow `routeToLink I f₁ = routeToLink I f₂`. -/
theorem routeToLink_eq_of_same_total_linkFlow_multiUnit
    (I : Matrix (Σ s, R_s s) A ℝ) {lamHDV lamCRV : ℝ} {qCRV : S → ℝ} (hlam : lamHDV < lamCRV)
    {τ : A → ℝ → ℝ} {q₁ q₂ f₁ f₂ : EuclideanSpace ℝ (Σ s, R_s s)} {a : EuclideanSpace ℝ A}
    (hq₁ : routeToLink I q₁ = a) (hq₂ : routeToLink I q₂ = a)
    (hτ : ∀ α : A, DifferentiableAt ℝ (τ α) (a.ofLp α))
    (hd : ∀ α : A, 0 < deriv (τ α) (a.ofLp α))
    (hf₁ : f₁ ∈ multiUnitLocalRouteFleetAssign lamHDV lamCRV qCRV (indepLinkRouteDelay I τ)
      (q₁ - f₁))
    (hf₂ : f₂ ∈ multiUnitLocalRouteFleetAssign lamHDV lamCRV qCRV (indepLinkRouteDelay I τ)
      (q₂ - f₂)) :
    routeToLink I f₁ = routeToLink I f₂ := by
  have hτ₁ (α : A) : DifferentiableAt ℝ (τ α) ((routeToLink I q₁).ofLp α) := hq₁ ▸ hτ α
  have hτ₂ (α : A) : DifferentiableAt ℝ (τ α) ((routeToLink I q₂).ofLp α) := hq₂ ▸ hτ α
  let Dt := ∑ α : A, deriv (τ α) (a.ofLp α) • linkRankOneOp I α
  have ht₁ : HasFDerivAt (indepLinkRouteDelay I τ) Dt q₁ := by
    simpa [Dt, hq₁] using hasFDerivAt_indepLinkRouteDelay_of_differentiableAt I hτ₁
  have ht₂ : HasFDerivAt (indepLinkRouteDelay I τ) Dt q₂ := by
    simpa [Dt, hq₂] using hasFDerivAt_indepLinkRouteDelay_of_differentiableAt I hτ₂
  have hdelay_eq : indepLinkRouteDelay I τ q₁ = indepLinkRouteDelay I τ q₂ := by
    ext r; simp [hq₁, hq₂]
  have hq_inner : inner ℝ (q₁ - q₂) (Dt (f₂ - f₁)) = 0 := by
    rw [sum_apply, inner_sum]; refine Finset.sum_eq_zero fun α _ ↦ ?_
    rw [smul_apply, real_inner_smul_right, inner_linkRankOneOp, map_sub,
      hq₁, hq₂, sub_self, PiLp.zero_apply, zero_mul, mul_zero]
  have h1 := first_order_opt_sub_multiUnitLocalRouteFleetAssign ht₁ hf₁ hf₂.1
  have h2 := first_order_opt_sub_multiUnitLocalRouteFleetAssign ht₂ hf₂ hf₁.1
  rw [← hdelay_eq, (neg_sub f₂ f₁).symm, map_neg, inner_neg_left, inner_neg_right] at h2
  simp only [inner_add_left, real_inner_smul_left] at h1 h2
  have hcomb : (lamCRV - lamHDV) * inner ℝ (f₂ - f₁) (Dt (f₂ - f₁)) ≤ 0 := by
    have hdiff_f : (lamCRV - lamHDV) * inner ℝ f₁ (Dt (f₂ - f₁)) -
        (lamCRV - lamHDV) * inner ℝ f₂ (Dt (f₂ - f₁)) =
        -((lamCRV - lamHDV) * inner ℝ (f₂ - f₁) (Dt (f₂ - f₁))) := by rw [inner_sub_left]; ring
    have hdiff_q : lamHDV * inner ℝ q₁ (Dt (f₂ - f₁)) - lamHDV * inner ℝ q₂ (Dt (f₂ - f₁)) =
        0 := by rw [← mul_sub, ← inner_sub_left, hq_inner, mul_zero]
    linarith
  have hquad_nonpos : inner ℝ (f₂ - f₁) (Dt (f₂ - f₁)) ≤ 0 := by
    by_contra! hpos; exact (mul_pos (sub_pos.mpr hlam) hpos).not_ge hcomb
  have hDt_eq : Dt = fderiv ℝ (indepLinkRouteDelay I τ) q₁ := by
    simpa [Dt, hq₁] using (fderiv_indepLinkRouteDelay I hτ₁).symm
  rw [hDt_eq, inner_fderiv_indepLinkRouteDelay I hτ₁, hq₁] at hquad_nonpos
  have hall := (Finset.sum_eq_zero_iff_of_nonneg fun α _ ↦
    mul_nonneg (hd α).le (sq_nonneg _)).mp
    (le_antisymm hquad_nonpos (Finset.sum_nonneg fun α _ ↦ mul_nonneg (hd α).le (sq_nonneg _)))
  have hsub_zero : routeToLink I (f₂ - f₁) = 0 := by
    ext α; simpa using sq_eq_zero_iff.mp
      ((mul_eq_zero.mp (hall α (Finset.mem_univ α))).resolve_left (hd α).ne')
  rw [map_sub, sub_eq_zero] at hsub_zero; exact hsub_zero.symm

/-- Realizable multi-unit fleet link flows `Λ(multiUnitFeasibleFlows R_s qCRV)`. -/
noncomputable def multiUnitFeasibleLinkFlows (I : Matrix (Σ s, R_s s) A ℝ) (qCRV : S → ℝ) :
    Set (EuclideanSpace ℝ A) := routeToLink I '' multiUnitFeasibleFlows R_s qCRV

theorem multiUnitFeasibleLinkFlows_def (I : Matrix (Σ s, R_s s) A ℝ) (qCRV : S → ℝ) :
    multiUnitFeasibleLinkFlows I qCRV = routeToLink I '' multiUnitFeasibleFlows R_s qCRV := rfl

@[simp, grind =] theorem mem_multiUnitFeasibleLinkFlows_iff {I : Matrix (Σ s, R_s s) A ℝ}
    {qCRV : S → ℝ} {φ : EuclideanSpace ℝ A} :
    φ ∈ multiUnitFeasibleLinkFlows I qCRV ↔
      ∃ f ∈ multiUnitFeasibleFlows R_s qCRV, routeToLink I f = φ := Iff.rfl

/-- `multiUnitFeasibleLinkFlows I qCRV` is convex. -/
theorem convex_multiUnitFeasibleLinkFlows (I : Matrix (Σ s, R_s s) A ℝ) (qCRV : S → ℝ) :
    Convex ℝ (multiUnitFeasibleLinkFlows I qCRV) :=
  (convex_multiUnitFeasibleFlows R_s qCRV).linear_image (routeToLink I).toLinearMap

/-- `multiUnitFeasibleLinkFlows I qCRV` is compact. -/
theorem isCompact_multiUnitFeasibleLinkFlows (I : Matrix (Σ s, R_s s) A ℝ) (qCRV : S → ℝ) :
    IsCompact (multiUnitFeasibleLinkFlows I qCRV) :=
  (isCompact_multiUnitFeasibleFlows R_s qCRV).image (routeToLink I).continuous

/-- Multi-unit link fleet assignment operator `Γ(η)`. -/
noncomputable def multiUnitLinkFleetAssign (I : Matrix (Σ s, R_s s) A ℝ) (lamHDV lamCRV : ℝ)
    (qCRV : S → ℝ) (τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A) (η : EuclideanSpace ℝ A) :
    Set (EuclideanSpace ℝ A) :=
  {φ ∈ multiUnitFeasibleLinkFlows I qCRV |
    IsMinOn (fleetObj lamHDV lamCRV τ η) (multiUnitFeasibleLinkFlows I qCRV) φ}

theorem multiUnitLinkFleetAssign_def (I : Matrix (Σ s, R_s s) A ℝ) (lamHDV lamCRV : ℝ)
    (qCRV : S → ℝ) (τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A) (η : EuclideanSpace ℝ A) :
    multiUnitLinkFleetAssign I lamHDV lamCRV qCRV τ η =
      {φ ∈ multiUnitFeasibleLinkFlows I qCRV |
        IsMinOn (fleetObj lamHDV lamCRV τ η) (multiUnitFeasibleLinkFlows I qCRV) φ} := rfl

@[simp, grind =] theorem mem_multiUnitLinkFleetAssign_iff {I : Matrix (Σ s, R_s s) A ℝ}
    {lamHDV lamCRV : ℝ} {qCRV : S → ℝ} {τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A}
    {η φ : EuclideanSpace ℝ A} :
    φ ∈ multiUnitLinkFleetAssign I lamHDV lamCRV qCRV τ η ↔
      φ ∈ multiUnitFeasibleLinkFlows I qCRV ∧
        IsMinOn (fleetObj lamHDV lamCRV τ η) (multiUnitFeasibleLinkFlows I qCRV) φ := Iff.rfl

/-- First-order variational inequality for a multi-unit link-space fleet minimizer. -/
theorem first_order_opt_sub_multiUnitLinkFleetAssign (I : Matrix (Σ s, R_s s) A ℝ)
    {lamHDV lamCRV : ℝ} {qCRV : S → ℝ} {τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A}
    {Dτ : EuclideanSpace ℝ A →L[ℝ] EuclideanSpace ℝ A}
    {a φ φ' : EuclideanSpace ℝ A} (hτ : HasFDerivAt τ Dτ a)
    (hφ : φ ∈ multiUnitLinkFleetAssign I lamHDV lamCRV qCRV τ (a - φ))
    (hφ' : φ' ∈ multiUnitFeasibleLinkFlows I qCRV) :
    0 ≤ lamCRV * inner ℝ (φ' - φ) (τ a) +
      inner ℝ ((lamCRV - lamHDV) • φ + lamHDV • a) (Dτ (φ' - φ)) := by
  obtain ⟨hφ_feas, hmin⟩ := mem_multiUnitLinkFleetAssign_iff.mp hφ
  let ψ : ℝ → ℝ := fun δ ↦ fleetObj lamHDV lamCRV τ (a - φ) (φ + δ • (φ' - φ))
  have hderiv := hasDerivAt_fleetObj_sub_line lamHDV lamCRV hτ φ (φ' - φ)
  have hslope_nonneg : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 ≤ slope ψ 0 δ := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with δ hδ
    have hseg : φ + δ • (φ' - φ) ∈ multiUnitFeasibleLinkFlows I qCRV := by
      have hconv_eq : φ + δ • (φ' - φ) = (1 - δ) • φ + δ • φ' := by ext α; simp; ring
      rw [hconv_eq]; exact convex_multiUnitFeasibleLinkFlows I qCRV hφ_feas hφ'
        (sub_nonneg.mpr hδ.2.le) hδ.1.le (sub_add_cancel 1 δ)
    have hle : ψ 0 ≤ ψ δ := by simpa [ψ] using isMinOn_iff.mp hmin (φ + δ • (φ' - φ)) hseg
    rw [slope_def_field, sub_zero]; exact div_nonneg (sub_nonneg.mpr hle) hδ.1.le
  exact ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hderiv).mono_left (nhdsGT_le_nhdsNE 0))
    hslope_nonneg

/-- Uniqueness of optimal multi-unit fleet link flows generating total link flow `a` when
`lamHDV < lamCRV`, `HasFDerivAt τ Dτ a`, and `IsPosDefOp Dτ`. -/
theorem eq_of_mem_multiUnitLinkFleetAssign_sub (I : Matrix (Σ s, R_s s) A ℝ)
    {lamHDV lamCRV : ℝ} {qCRV : S → ℝ} (hlam : lamHDV < lamCRV)
    {τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A}
    {Dτ : EuclideanSpace ℝ A →L[ℝ] EuclideanSpace ℝ A}
    {a φ₁ φ₂ : EuclideanSpace ℝ A} (hτ : HasFDerivAt τ Dτ a) (hpos : IsPosDefOp Dτ)
    (hφ₁ : φ₁ ∈ multiUnitLinkFleetAssign I lamHDV lamCRV qCRV τ (a - φ₁))
    (hφ₂ : φ₂ ∈ multiUnitLinkFleetAssign I lamHDV lamCRV qCRV τ (a - φ₂)) :
    φ₁ = φ₂ := by
  by_contra hne
  have h1 := first_order_opt_sub_multiUnitLinkFleetAssign I hτ hφ₁
    (mem_multiUnitLinkFleetAssign_iff.mp hφ₂).1
  have h2 := first_order_opt_sub_multiUnitLinkFleetAssign I hτ hφ₂
    (mem_multiUnitLinkFleetAssign_iff.mp hφ₁).1
  rw [(neg_sub φ₂ φ₁).symm, map_neg, inner_neg_left, inner_neg_right] at h2
  simp only [inner_add_left, real_inner_smul_left] at h1 h2
  have hnonpos : (lamCRV - lamHDV) * inner ℝ (φ₂ - φ₁) (Dτ (φ₂ - φ₁)) ≤ 0 := by
    have heq : (lamCRV - lamHDV) * inner ℝ φ₁ (Dτ (φ₂ - φ₁)) -
        (lamCRV - lamHDV) * inner ℝ φ₂ (Dτ (φ₂ - φ₁)) =
        -((lamCRV - lamHDV) * inner ℝ (φ₂ - φ₁) (Dτ (φ₂ - φ₁))) := by rw [inner_sub_left]; ring
    linarith
  exact (mul_pos (sub_pos.mpr hlam)
    (isPosDefOp_iff.mp hpos (φ₂ - φ₁) (sub_ne_zero.mpr (Ne.symm hne)))).not_ge hnonpos

/-- Multi-OD inverse fleet assignment theorem for dependent link-additive systems: if
`lamHDV < lamCRV`, `DifferentiableAt ℝ τ a`, and `IsPosDefOp (fderiv ℝ τ a)`, then at most one
realizable multi-unit fleet link flow `aCRV ≤ a` satisfies
`aCRV ∈ multiUnitLinkFleetAssign I lamHDV lamCRV qCRV τ (a - aCRV)`. -/
theorem subsingleton_inverse_multiUnitLinkFleetAssign (I : Matrix (Σ s, R_s s) A ℝ)
    {lamHDV lamCRV : ℝ} (hlam : lamHDV < lamCRV) (qCRV : S → ℝ)
    {τ : EuclideanSpace ℝ A → EuclideanSpace ℝ A} {a : EuclideanSpace ℝ A}
    (hτ : DifferentiableAt ℝ τ a) (hpos : IsPosDefOp (fderiv ℝ τ a)) :
    {aCRV : EuclideanSpace ℝ A |
      FlowLE aCRV a ∧
        aCRV ∈ multiUnitLinkFleetAssign I lamHDV lamCRV qCRV τ (a - aCRV)}.Subsingleton :=
  fun _ h₁ _ h₂ ↦ eq_of_mem_multiUnitLinkFleetAssign_sub I hlam hτ.hasFDerivAt hpos h₁.2 h₂.2

/-- Separable link-space corollary of multi-OD link-flow inverse uniqueness. -/
theorem subsingleton_inverse_multiUnitLinkFleetAssign_indepLinkDelayVec
    (I : Matrix (Σ s, R_s s) A ℝ) {lamHDV lamCRV : ℝ} (hlam : lamHDV < lamCRV) (qCRV : S → ℝ)
    {τ : A → ℝ → ℝ} {a : EuclideanSpace ℝ A}
    (hτ : ∀ α : A, DifferentiableAt ℝ (τ α) (a.ofLp α))
    (hd : ∀ α : A, 0 < deriv (τ α) (a.ofLp α)) :
    {aCRV : EuclideanSpace ℝ A |
      FlowLE aCRV a ∧
        aCRV ∈ multiUnitLinkFleetAssign I lamHDV lamCRV qCRV (indepLinkDelayVec τ)
          (a - aCRV)}.Subsingleton :=
  subsingleton_inverse_multiUnitLinkFleetAssign I hlam qCRV (differentiableAt_indepLinkDelayVec hτ)
    ((isPosDefOp_fderiv_indepLinkDelayVec_iff hτ).mpr hd)

end MultiUnitLinkAdditive

namespace CRVUnit

/-- Multi-OD link-flow inverse uniqueness indexed by `u : S → CRVUnit V` under `lamHDV < lamCRV`
and strictly positive link-delay derivatives at `routeToLink I q`. -/
theorem subsingleton_image_routeToLink_multiUnitInverseCRVSet
    {V S A : Type*} [Fintype S] (u : S → CRVUnit V) [∀ s, Fintype (u s).Routes] [Fintype A]
    (I : Matrix (Σ s, (u s).Routes) A ℝ) {lamHDV lamCRV : ℝ} (hlam : lamHDV < lamCRV)
    {τ : A → ℝ → ℝ} {q : EuclideanSpace ℝ (Σ s, (u s).Routes)}
    (hτ : ∀ α : A, DifferentiableAt ℝ (τ α) ((routeToLink I q).ofLp α))
    (hd : ∀ α : A, 0 < deriv (τ α) ((routeToLink I q).ofLp α)) :
    (routeToLink I ''
      multiUnitInverseCRVSet lamHDV lamCRV (fun s ↦ (u s).qCRV)
        (indepLinkRouteDelay I τ) q).Subsingleton := by
  rintro _ ⟨f₁, hf₁, rfl⟩ _ ⟨f₂, hf₂, rfl⟩
  exact routeToLink_eq_of_mem_multiUnitRouteFleetAssign_indepLinkRouteDelay I hlam hτ hd
    (mem_multiUnitInverseCRVSet_iff.mp hf₁).2 (mem_multiUnitInverseCRVSet_iff.mp hf₂).2

end CRVUnit

end NonInjectivityAndLinkExtensions

end Papers.arxiv_2506_22966
