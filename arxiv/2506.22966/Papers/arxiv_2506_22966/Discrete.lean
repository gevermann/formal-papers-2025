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

public import Papers.arxiv_2506_22966.InverseTheorem

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Discrete Detection Pipeline and Integer Fleet Assignment Examples

This module analyzes the discrete (integer-valued) vehicle routing counterpart of the inverse fleet
assignment theory from `Papers.«arxiv-2506.22966».InverseTheorem`. We prove metric-projection
recovery error bounds for the rounded-continuous detection pipeline (both for global minimizers via
`inverseHDVOp` and directly for continuous local minimizers), define integer feasible flows,
discrete fleet assignments, discrete total-flow operator images, and discrete inverse sets, prove
discrete nonuniqueness under the selfish strategy on two equivalent routes alongside continuous
inverse uniqueness under `C¹` delay differentiability at the operating point, establish corner
attainment for convex delays and continuous-discrete coincidence under strictly convex delays with
positive human-driven flows for the malicious strategy, and formalize the degenerate discrete
operator-image identities for zero fleet size and zero human-driven flow.

## Main declarations

All declarations reside in `namespace Papers.«arxiv-2506.22966»`:

* `discrete_inverse_error_bound`, `discrete_inverse_error_bound_inverseHDVOp`,
  `discrete_local_inverse_error_bound`: metric-projection recovery error bounds for rounded
  continuous global and local fleet assignments.
* `discreteFeasibleFlows`, `discreteRouteFleetAssign`, `discreteTotalFlowAssign`,
  `discreteInverseCRVSet`: integer feasible flows, discrete fleet route assignment minimizers,
  discrete total-flow operator images, and discrete inverse fleet solution set.
* `inverseCRVSet_selfish_two_equiv_routes`, `discreteRouteFleetAssign_selfish_two_equiv_routes`:
  continuous inverse uniqueness at `(9.5, 9.5)` versus discrete nonuniqueness (`(9, 10)` and
  `(10, 9)`) for two equivalent routes under the selfish strategy.
* `corner_mem_routeFleetAssign_malicious`, `mem_discreteRouteFleetAssign_of_corner_malicious`,
  `routeFleetAssign_malicious_eq_discreteRouteFleetAssign`,
  `discreteInverseCRVSet_malicious_eq_inverseCRVSet`: corner attainment for convex delays and
  continuous-discrete coincidence for strictly convex delays under the malicious strategy.
* `discreteRouteFleetAssign_zero_qCRV`, `biUnion_discreteTotalFlowAssign_zero_qCRV`,
  `discreteRouteFleetAssign_zero_hdv`: discrete operator-image identities for zero fleet vehicles
  and zero human-driven vehicles.

## Source correspondence

Formalizes Sections 3.3–3.4 (`\label{Sec_discrete}`) of `arXiv:2506.22966v1`:

* Section 3.3, rounded continuous pipeline and recovery error bound:
  `discrete_inverse_error_bound`, `discrete_inverse_error_bound_inverseHDVOp`,
  `discrete_local_inverse_error_bound`.
* Section 3.3, discrete vs. continuous selfish example (`q = (50, 50)`, `qCRV = 19`):
  `inverseCRVSet_selfish_two_equiv_routes`, `discreteRouteFleetAssign_selfish_two_equiv_routes`.
* Section 3.3, discrete vs. continuous malicious example:
  `corner_mem_routeFleetAssign_malicious`, `mem_discreteRouteFleetAssign_of_corner_malicious`,
  `routeFleetAssign_malicious_eq_discreteRouteFleetAssign`,
  `discreteInverseCRVSet_malicious_eq_inverseCRVSet`.
* Section 3.4, discrete assignment operator images in degenerate regimes:
  `discreteTotalFlowAssign`, `discreteRouteFleetAssign_zero_qCRV`,
  `biUnion_discreteTotalFlowAssign_zero_qCRV`, `discreteRouteFleetAssign_zero_hdv`.
-/

@[expose] public section

namespace Papers.arxiv_2506_22966

open Filter Set WithLp
open scoped Topology NNReal

section DiscretePipeline

/-- Metric-projection recovery bound for the rounded continuous assignment pipeline: if `Hinv` is
`L`-Lipschitz on `S`, the continuous total flow `h + qCRV_cont` lies in `S` with
`Hinv (h + qCRV_cont) = h`, and `qCity ∈ S` minimizes distance to `q = h + qCRV_int` on `S`, then
`‖Hinv qCity - h‖ ≤ 2 * (L : ℝ) * ‖qCRV_int - qCRV_cont‖`. -/
theorem discrete_inverse_error_bound {E : Type*} [NormedAddCommGroup E]
    {L : ℝ≥0} {Hinv : E → E} {S : Set E} (hLip : LipschitzOnWith L Hinv S)
    {h qCRV_cont qCRV_int qCity : E}
    (hcont_mem : h + qCRV_cont ∈ S) (hinv_eq : Hinv (h + qCRV_cont) = h)
    (hcity_mem : qCity ∈ S)
    (hcity_min : ∀ r ∈ S, ‖qCity - (h + qCRV_int)‖ ≤ ‖r - (h + qCRV_int)‖) :
    ‖Hinv qCity - h‖ ≤ 2 * (L : ℝ) * ‖qCRV_int - qCRV_cont‖ := by
  have hL_lip : ‖Hinv qCity - Hinv (h + qCRV_cont)‖ ≤ (L : ℝ) * ‖qCity - (h + qCRV_cont)‖ := by
    simpa [dist_eq_norm] using hLip.dist_le_mul qCity hcity_mem (h + qCRV_cont) hcont_mem
  have hproj : ‖qCity - (h + qCRV_int)‖ ≤ ‖qCRV_cont - qCRV_int‖ := by
    have h1 := hcity_min (h + qCRV_cont) hcont_mem
    rwa [show (h + qCRV_cont) - (h + qCRV_int) = qCRV_cont - qCRV_int by abel] at h1
  have htri : ‖qCity - (h + qCRV_cont)‖ ≤ 2 * ‖qCRV_int - qCRV_cont‖ := by
    have hsplit : qCity - (h + qCRV_cont) =
        (qCity - (h + qCRV_int)) + (qCRV_int - qCRV_cont) := by abel
    calc ‖qCity - (h + qCRV_cont)‖ =
          ‖(qCity - (h + qCRV_int)) + (qCRV_int - qCRV_cont)‖ := by rw [hsplit]
      _ ≤ ‖qCity - (h + qCRV_int)‖ + ‖qCRV_int - qCRV_cont‖ := norm_add_le _ _
      _ ≤ ‖qCRV_cont - qCRV_int‖ + ‖qCRV_int - qCRV_cont‖ := by gcongr
      _ = 2 * ‖qCRV_int - qCRV_cont‖ := by rw [norm_sub_rev]; ring
  calc ‖Hinv qCity - h‖ = ‖Hinv qCity - Hinv (h + qCRV_cont)‖ := by rw [hinv_eq]
    _ ≤ (L : ℝ) * ‖qCity - (h + qCRV_cont)‖ := hL_lip
    _ ≤ (L : ℝ) * (2 * ‖qCRV_int - qCRV_cont‖) := by gcongr
    _ = 2 * (L : ℝ) * ‖qCRV_int - qCRV_cont‖ := by ring

/-- Specialization of the rounded-continuous detection error bound to `inverseHDVOp` on
`achievableTotalFlows lamHDV lamCRV qCRV qTot t` under `C²` delays, `lamHDV < lamCRV`, and
positive-definite `fderiv ℝ t` on `feasibleFlows R qTot`. -/
theorem discrete_inverse_error_bound_inverseHDVOp {R : Type*} [Fintype R]
    {lamHDV lamCRV qCRV qTot : ℝ} (hlam : lamHDV < lamCRV)
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : ContDiff ℝ 2 t)
    (hpos : ∀ q ∈ feasibleFlows R qTot, IsPosDefOp (fderiv ℝ t q))
    {h qCRV_cont qCRV_int qCity : EuclideanSpace ℝ R}
    (hh_nonneg : IsNonnegFlow h) (hh_sum : flowSum h = qTot - qCRV)
    (hcont_mem : qCRV_cont ∈ routeFleetAssign lamHDV lamCRV qCRV t h)
    (hcity_mem : qCity ∈ achievableTotalFlows lamHDV lamCRV qCRV qTot t)
    (hcity_min : ∀ r ∈ achievableTotalFlows lamHDV lamCRV qCRV qTot t,
      ‖qCity - (h + qCRV_int)‖ ≤ ‖r - (h + qCRV_int)‖) :
    ‖inverseHDVOp lamHDV lamCRV qCRV t qCity - h‖ ≤
      2 * (1 + (inverseLipConst lamHDV lamCRV qCRV qTot t : ℝ)) * ‖qCRV_int - qCRV_cont‖ := by
  have hqCRV_feas : qCRV_cont ∈ feasibleFlows R qCRV := (mem_routeFleetAssign_iff.mp hcont_mem).1
  have htot_feas : h + qCRV_cont ∈ feasibleFlows R qTot :=
    ⟨hh_nonneg.add (mem_feasibleFlows_iff.mp hqCRV_feas).1,
      by rw [flowSum_add, hh_sum, (mem_feasibleFlows_iff.mp hqCRV_feas).2, sub_add_cancel]⟩
  have hcrv_mem : qCRV_cont ∈ inverseCRVSet lamHDV lamCRV qCRV t (h + qCRV_cont) :=
    ⟨by simpa [add_sub_cancel_right] using hh_nonneg,
      by simpa [add_sub_cancel_right] using hcont_mem⟩
  have hhdv_mem : h ∈ inverseHDVSet lamHDV lamCRV qCRV t (h + qCRV_cont) :=
    ⟨hh_nonneg, mem_totalFlowAssign_iff.mpr (by simpa [add_sub_cancel_left] using hcont_mem)⟩
  have hinv_eq : inverseHDVOp lamHDV lamCRV qCRV t (h + qCRV_cont) = h :=
    inverseHDVOp_eq_of_subsingleton
      (subsingleton_inverseHDVSet hlam qCRV ((ht.of_le (by norm_num)).differentiable one_ne_zero _)
        (hpos _ htot_feas)) hhdv_mem
  simpa using discrete_inverse_error_bound (lipschitzOnWith_inverseHDVOp hlam qCRV qTot ht hpos)
    ⟨htot_feas, ⟨qCRV_cont, hcrv_mem⟩⟩ hinv_eq hcity_mem hcity_min

/-- Local-minimizer rounded-continuous detection error bound: when the fleet controller selects a
continuous local minimizer `qCRV_cont ∈ localRouteFleetAssign lamHDV lamCRV qCRV t h` and rounds it
to `qCRV_int`, and the city projects `h + qCRV_int` onto a total flow `qCity ∈ feasibleFlows R qTot`
admitting a local-minimizer decomposition `(qCity - fCity, fCity)`, the recovered human-driven flow
`qCity - fCity` lies within `2 * (1 + inverseLipConst ...) * ‖qCRV_int - qCRV_cont‖` of `h`. -/
theorem discrete_local_inverse_error_bound {R : Type*} [Fintype R]
    [Nontrivial (EuclideanSpace ℝ R)]
    {lamHDV lamCRV qCRV qTot : ℝ} (hlam : lamHDV < lamCRV) (hqCRV : 0 ≤ qCRV)
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} (ht : ContDiff ℝ 2 t)
    (hpos : ∀ q ∈ feasibleFlows R qTot, IsPosDefOp (fderiv ℝ t q))
    {h qCRV_cont qCRV_int qCity fCity : EuclideanSpace ℝ R}
    (hh_nonneg : IsNonnegFlow h) (hh_sum : flowSum h = qTot - qCRV)
    (hcont_mem : qCRV_cont ∈ localRouteFleetAssign lamHDV lamCRV qCRV t h)
    (hqCity_feas : qCity ∈ feasibleFlows R qTot)
    (hfCity_nonneg : IsNonnegFlow (qCity - fCity))
    (hfCity_mem : fCity ∈ localRouteFleetAssign lamHDV lamCRV qCRV t (qCity - fCity))
    (hcity_min : ‖qCity - (h + qCRV_int)‖ ≤ ‖(h + qCRV_cont) - (h + qCRV_int)‖) :
    ‖(qCity - fCity) - h‖ ≤
      2 * (1 + (inverseLipConst lamHDV lamCRV qCRV qTot t : ℝ)) * ‖qCRV_int - qCRV_cont‖ := by
  let K : ℝ := (inverseLipConst lamHDV lamCRV qCRV qTot t : ℝ)
  have hK_nonneg : 0 ≤ 1 + K := by positivity
  have ht1 : ContDiff ℝ 1 t := ht.of_le (by norm_num)
  have hqCRV_feas : qCRV_cont ∈ feasibleFlows R qCRV := hcont_mem.1
  have htot_feas : h + qCRV_cont ∈ feasibleFlows R qTot :=
    ⟨hh_nonneg.add (mem_feasibleFlows_iff.mp hqCRV_feas).1,
      by rw [flowSum_add, hh_sum, (mem_feasibleFlows_iff.mp hqCRV_feas).2, sub_add_cancel]⟩
  have hcont_sub : qCRV_cont ∈
      localRouteFleetAssign lamHDV lamCRV qCRV t ((h + qCRV_cont) - qCRV_cont) := by
    simpa [add_sub_cancel_right] using hcont_mem
  have hcity_feas' : qCity ∈ feasibleFlows R qTot :=
    ⟨sub_add_cancel qCity fCity ▸ hfCity_nonneg.add
        (mem_feasibleFlows_iff.mp (mem_localRouteFleetAssign_iff.mp hfCity_mem).1).1,
      (mem_feasibleFlows_iff.mp hqCity_feas).2⟩
  have hf_lip : ‖fCity - qCRV_cont‖ ≤ K * ‖qCity - (h + qCRV_cont)‖ := by
    dsimp only [K]; rw [coe_inverseLipConst hlam hqCRV ⟨qCity, hcity_feas'⟩ ht hpos]
    exact norm_sub_le_of_mem_localRouteFleetAssign_sub hlam
      (rayleighModulus_pos ⟨qCity, hcity_feas'⟩ ht1 hpos) ht
      (fun _ hq g _ ↦ rayleighModulus_mul_norm_sq_le ht1 hq g)
      hcity_feas' htot_feas hfCity_mem hcont_sub
  have hhdv_lip : ‖(qCity - fCity) - h‖ ≤ (1 + K) * ‖qCity - (h + qCRV_cont)‖ := by
    calc ‖(qCity - fCity) - h‖
          = ‖(qCity - (h + qCRV_cont)) - (fCity - qCRV_cont)‖ := by congr 1; abel
      _ ≤ ‖qCity - (h + qCRV_cont)‖ + ‖fCity - qCRV_cont‖ := norm_sub_le _ _
      _ ≤ ‖qCity - (h + qCRV_cont)‖ + K * ‖qCity - (h + qCRV_cont)‖ := by gcongr
      _ = (1 + K) * ‖qCity - (h + qCRV_cont)‖ := by ring
  have hproj : ‖qCity - (h + qCRV_int)‖ ≤ ‖qCRV_int - qCRV_cont‖ := by
    calc ‖qCity - (h + qCRV_int)‖ ≤ ‖(h + qCRV_cont) - (h + qCRV_int)‖ := hcity_min
      _ = ‖qCRV_int - qCRV_cont‖ := by
          rw [show (h + qCRV_cont) - (h + qCRV_int) = qCRV_cont - qCRV_int by abel, norm_sub_rev]
  have htri : ‖qCity - (h + qCRV_cont)‖ ≤ 2 * ‖qCRV_int - qCRV_cont‖ := by
    calc ‖qCity - (h + qCRV_cont)‖
          = ‖(qCity - (h + qCRV_int)) + (qCRV_int - qCRV_cont)‖ := by congr 1; abel
      _ ≤ ‖qCity - (h + qCRV_int)‖ + ‖qCRV_int - qCRV_cont‖ := norm_add_le _ _
      _ ≤ ‖qCRV_int - qCRV_cont‖ + ‖qCRV_int - qCRV_cont‖ := by gcongr
      _ = 2 * ‖qCRV_int - qCRV_cont‖ := by ring
  calc ‖(qCity - fCity) - h‖ ≤ (1 + K) * ‖qCity - (h + qCRV_cont)‖ := hhdv_lip
    _ ≤ (1 + K) * (2 * ‖qCRV_int - qCRV_cont‖) := mul_le_mul_of_nonneg_left htri hK_nonneg
    _ = 2 * (1 + K) * ‖qCRV_int - qCRV_cont‖ := by ring

section DiscreteSets

variable (R : Type*) [Fintype R]

/-- Discrete integer feasible flows of total integer fleet size `qCRV : ℕ`. -/
noncomputable def discreteFeasibleFlows (qCRV : ℕ) : Set (EuclideanSpace ℝ R) :=
  {f ∈ feasibleFlows R (qCRV : ℝ) | ∀ r, ∃ n : ℕ, f.ofLp r = (n : ℝ)}

theorem discreteFeasibleFlows_def (qCRV : ℕ) :
    discreteFeasibleFlows R qCRV =
      {f ∈ feasibleFlows R (qCRV : ℝ) | ∀ r, ∃ n : ℕ, f.ofLp r = (n : ℝ)} := rfl

/-- Every discrete integer feasible flow belongs to `feasibleFlows R (qCRV : ℝ)`. -/
theorem discreteFeasibleFlows_subset_feasibleFlows (qCRV : ℕ) :
    discreteFeasibleFlows R qCRV ⊆ feasibleFlows R (qCRV : ℝ) := fun _ hf ↦ hf.1

end DiscreteSets

section DiscreteOps

variable {R : Type*} [Fintype R]

@[simp, grind =]
theorem mem_discreteFeasibleFlows_iff {qCRV : ℕ} {f : EuclideanSpace ℝ R} :
    f ∈ discreteFeasibleFlows R qCRV ↔
      f ∈ feasibleFlows R (qCRV : ℝ) ∧ ∀ r, ∃ n : ℕ, f.ofLp r = (n : ℝ) := Iff.rfl

/-- Discrete route fleet assignment operator: global minimizers of `fleetObj lamHDV lamCRV t h`
over the integer feasible simplex `discreteFeasibleFlows R qCRV`. -/
noncomputable def discreteRouteFleetAssign (lamHDV lamCRV : ℝ) (qCRV : ℕ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (h : EuclideanSpace ℝ R) :
    Set (EuclideanSpace ℝ R) :=
  {f ∈ discreteFeasibleFlows R qCRV |
    IsMinOn (fleetObj lamHDV lamCRV t h) (discreteFeasibleFlows R qCRV) f}

theorem discreteRouteFleetAssign_def (lamHDV lamCRV : ℝ) (qCRV : ℕ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (h : EuclideanSpace ℝ R) :
    discreteRouteFleetAssign lamHDV lamCRV qCRV t h =
      {f ∈ discreteFeasibleFlows R qCRV |
        IsMinOn (fleetObj lamHDV lamCRV t h) (discreteFeasibleFlows R qCRV) f} := rfl

@[simp, grind =]
theorem mem_discreteRouteFleetAssign_iff {lamHDV lamCRV : ℝ} {qCRV : ℕ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {h f : EuclideanSpace ℝ R} :
    f ∈ discreteRouteFleetAssign lamHDV lamCRV qCRV t h ↔
      f ∈ discreteFeasibleFlows R qCRV ∧
        IsMinOn (fleetObj lamHDV lamCRV t h) (discreteFeasibleFlows R qCRV) f := Iff.rfl

/-- Discrete total-flow assignment operator `H(h) = h + G(h)` mapping an HDV route flow `h` to the
set of combined route flows `h + f` as `f` ranges over
`discreteRouteFleetAssign lamHDV lamCRV qCRV t h`. -/
noncomputable def discreteTotalFlowAssign (lamHDV lamCRV : ℝ) (qCRV : ℕ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (h : EuclideanSpace ℝ R) :
    Set (EuclideanSpace ℝ R) :=
  (h + ·) '' discreteRouteFleetAssign lamHDV lamCRV qCRV t h

theorem discreteTotalFlowAssign_def (lamHDV lamCRV : ℝ) (qCRV : ℕ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (h : EuclideanSpace ℝ R) :
    discreteTotalFlowAssign lamHDV lamCRV qCRV t h =
      (h + ·) '' discreteRouteFleetAssign lamHDV lamCRV qCRV t h := rfl

@[simp, grind =]
theorem mem_discreteTotalFlowAssign_iff {lamHDV lamCRV : ℝ} {qCRV : ℕ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {h q : EuclideanSpace ℝ R} :
    q ∈ discreteTotalFlowAssign lamHDV lamCRV qCRV t h ↔
      q - h ∈ discreteRouteFleetAssign lamHDV lamCRV qCRV t h := by
  rw [discreteTotalFlowAssign_def]
  exact ⟨by rintro ⟨f, hf, rfl⟩; simpa [add_sub_cancel_left] using hf,
    fun hq ↦ ⟨q - h, hq, add_sub_cancel h q⟩⟩

/-- Discrete inverse fleet flow set: integer feasible flows `f ∈ discreteFeasibleFlows R qCRV` with
nonnegative residual human-driven flow `q - f` such that
`f ∈ discreteRouteFleetAssign lamHDV lamCRV qCRV t (q - f)`. -/
noncomputable def discreteInverseCRVSet (lamHDV lamCRV : ℝ) (qCRV : ℕ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (q : EuclideanSpace ℝ R) :
    Set (EuclideanSpace ℝ R) :=
  {f | IsNonnegFlow (q - f) ∧ f ∈ discreteRouteFleetAssign lamHDV lamCRV qCRV t (q - f)}

theorem discreteInverseCRVSet_def (lamHDV lamCRV : ℝ) (qCRV : ℕ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (q : EuclideanSpace ℝ R) :
    discreteInverseCRVSet lamHDV lamCRV qCRV t q =
      {f | IsNonnegFlow (q - f) ∧ f ∈ discreteRouteFleetAssign lamHDV lamCRV qCRV t (q - f)} := rfl

@[simp, grind =]
theorem mem_discreteInverseCRVSet_iff {lamHDV lamCRV : ℝ} {qCRV : ℕ}
    {t : EuclideanSpace ℝ R → EuclideanSpace ℝ R} {q f : EuclideanSpace ℝ R} :
    f ∈ discreteInverseCRVSet lamHDV lamCRV qCRV t q ↔
      IsNonnegFlow (q - f) ∧ f ∈ discreteRouteFleetAssign lamHDV lamCRV qCRV t (q - f) := Iff.rfl

end DiscreteOps

/-- Continuous inverse solution for two equivalent independent routes under the selfish strategy
`(0, 1)` with total flow `(50, 50)` and `qCRV = 19`: when `t` is strictly increasing and convex on
`[0, ∞)` and differentiable at `50`, `inverseCRVSet 0 1 19 ... !₂[50, 50] = {!₂[9.5, 9.5]}`. -/
theorem inverseCRVSet_selfish_two_equiv_routes {t : ℝ → ℝ}
    (ht_mono : StrictMonoOn t (Ici 0)) (ht_conv : ConvexOn ℝ (Ici 0) t)
    (ht_diff : DifferentiableAt ℝ t 50) :
    inverseCRVSet 0 1 19 (indepLinkDelayVec (fun _ : Fin 2 ↦ t)) !₂[50, 50] =
      {!₂[9.5, 9.5]} := by
  let vecT := indepLinkDelayVec (fun _ : Fin 2 ↦ t)
  let q : EuclideanSpace ℝ (Fin 2) := !₂[50, 50]
  let f₀ : EuclideanSpace ℝ (Fin 2) := !₂[9.5, 9.5]
  have hf₀_feas : f₀ ∈ feasibleFlows (Fin 2) 19 := by
    rw [mem_feasibleFlows_iff, isNonnegFlow_iff, Fin.forall_fin_two, flowSum_def, Fin.sum_univ_two]
    simp [f₀]; norm_num
  have hq_sub_nonneg : IsNonnegFlow (q - f₀) := by
    rw [isNonnegFlow_iff, Fin.forall_fin_two]; simp [q, f₀]; norm_num
  have hf₀_min : IsMinOn (fleetObj 0 1 vecT (q - f₀)) (feasibleFlows (Fin 2) 19) f₀ := by
    rw [isMinOn_iff]
    intro f' hf'
    have hsum' : f'.ofLp 0 + f'.ofLp 1 = 19 := by
      simpa [flowSum_def, Fin.sum_univ_two] using (mem_feasibleFlows_iff.mp hf').2
    have h50_mem : (50 : ℝ) ∈ Ici (0 : ℝ) := by norm_num
    have hbound : ∀ x : ℝ, 0 ≤ x →
        (x - 9.5) * t 50 + 9.5 * deriv t 50 * (x - 9.5) ≤ x * t (40.5 + x) - 9.5 * t 50 := by
      intro x hx
      have hx_mem : (40.5 + x : ℝ) ∈ Ici (0 : ℝ) := by simp only [mem_Ici]; linarith
      have hconv_ge : t 50 + deriv t 50 * ((40.5 + x) - 50) ≤ t (40.5 + x) := by
        rcases lt_trichotomy 50 (40.5 + x) with hlt | heq | hgt
        · have hsl := ConvexOn.deriv_le_slope ht_conv h50_mem hx_mem hlt ht_diff
          rw [slope_def_field] at hsl; linarith [(le_div_iff₀ (sub_pos.mpr hlt)).mp hsl]
        · rw [← heq]; ring_nf; exact le_rfl
        · have hsl := ConvexOn.slope_le_deriv ht_conv hx_mem h50_mem hgt ht_diff
          rw [slope_def_field] at hsl; have hm := (div_le_iff₀ (sub_pos.mpr hgt)).mp hsl; linarith
      rw [show 40.5 + x - 50 = x - 9.5 by ring] at hconv_ge
      have hmono : 0 ≤ (x - 9.5) * (t (40.5 + x) - t 50) := by
        rcases le_total 9.5 x with hge | hle
        · exact mul_nonneg (sub_nonneg.mpr hge)
            (sub_nonneg.mpr (ht_mono.monotoneOn h50_mem hx_mem (by linarith)))
        · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hle)
            (sub_nonpos.mpr (ht_mono.monotoneOn hx_mem h50_mem (by linarith)))
      have h95 : 9.5 * deriv t 50 * (x - 9.5) ≤ 9.5 * (t (40.5 + x) - t 50) := by nlinarith
      nlinarith
    have hb0 := hbound (f'.ofLp 0) ((mem_feasibleFlows_iff.mp hf').1 0)
    have hb1 := hbound (f'.ofLp 1) ((mem_feasibleFlows_iff.mp hf').1 1)
    have hf₀_val : fleetObj 0 1 vecT (q - f₀) f₀ = 9.5 * t 50 + 9.5 * t 50 := by
      simp [fleetObj_eq_sum, Fin.sum_univ_two, vecT, q, f₀]
    have hf'_val : fleetObj 0 1 vecT (q - f₀) f' =
        f'.ofLp 0 * t (40.5 + f'.ofLp 0) + f'.ofLp 1 * t (40.5 + f'.ofLp 1) := by
      simp [fleetObj_eq_sum, Fin.sum_univ_two, vecT, q, f₀]; ring_nf
    rw [hf₀_val, hf'_val]
    have hsum95 : (f'.ofLp 0 - 9.5) + (f'.ofLp 1 - 9.5) = 0 := by linarith
    have hcomb : ((f'.ofLp 0 - 9.5) * t 50 + 9.5 * deriv t 50 * (f'.ofLp 0 - 9.5)) +
        ((f'.ofLp 1 - 9.5) * t 50 + 9.5 * deriv t 50 * (f'.ofLp 1 - 9.5)) = 0 := by
      linear_combination (t 50 + 9.5 * deriv t 50) * hsum95
    linarith
  have hf₀_inv : f₀ ∈ inverseCRVSet 0 1 19 vecT q := ⟨hq_sub_nonneg, hf₀_feas, hf₀_min⟩
  have hderiv_pos : 0 < deriv t 50 := by
    have hlt := ht_mono (by norm_num : (49 : ℝ) ∈ Ici 0) (by norm_num : (50 : ℝ) ∈ Ici 0)
      (by norm_num)
    have hle := ConvexOn.slope_le_deriv ht_conv (by norm_num : (49 : ℝ) ∈ Ici 0)
      (by norm_num : (50 : ℝ) ∈ Ici 0) (by norm_num) ht_diff
    rw [slope_def_field] at hle; linarith
  have hfderiv_vec : HasFDerivAt vecT (deriv t 50 • ContinuousLinearMap.id ℝ _) q := by
    rw [← hasFDerivWithinAt_univ, hasFDerivWithinAt_euclidean]
    intro i; rw [hasFDerivWithinAt_univ]
    have hcoord : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (vecT x).ofLp i) =
        t ∘ (EuclideanSpace.proj (𝕜 := ℝ) i) := by ext x; simp [vecT]
    rw [hcoord]
    have hq_i : (EuclideanSpace.proj (𝕜 := ℝ) i) q = 50 := by fin_cases i <;> simp [q]
    have hdiff_i : DifferentiableAt ℝ t ((EuclideanSpace.proj (𝕜 := ℝ) i) q) := by
      rw [hq_i]; exact ht_diff
    have hder := hdiff_i.hasDerivAt.comp_hasFDerivAt q (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
    rw [hq_i] at hder
    convert hder using 1
    ext v; simp [smul_apply]
  have hpos_op : IsPosDefOp (fderiv ℝ vecT q) := by
    rw [hfderiv_vec.fderiv, isPosDefOp_iff]
    intro v hv
    rw [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq]
    exact mul_pos hderiv_pos (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))
  have hsub := subsingleton_inverseCRVSet zero_lt_one 19 hfderiv_vec.differentiableAt hpos_op
  exact Set.eq_singleton_iff_unique_mem.mpr ⟨hf₀_inv, fun f hf ↦ hsub hf hf₀_inv⟩

private lemma discrete_two_equiv_obj_le {t : ℝ → ℝ} (ht_mono : StrictMonoOn t (Ici 0))
    (ht_conv : ConvexOn ℝ (Ici 0) t) {n : ℕ} (hn : n ≤ 19) :
    (9 : ℝ) * t 50 + (10 : ℝ) * t 50 ≤
      (n : ℝ) * t (41 + n) + (19 - n : ℝ) * t (40 + (19 - n)) := by
  have h50_mem : (50 : ℝ) ∈ Ici (0 : ℝ) := by norm_num
  rcases le_or_gt n 9 with hle9 | hgt9
  · by_cases h9 : n = 9
    · subst h9; norm_num
    · have hn_lt9r : (n : ℝ) < 9 := by exact_mod_cast (lt_of_le_of_ne hle9 h9)
      have hn_le19r : (n : ℝ) ≤ 19 := by exact_mod_cast hn
      have hx1_mem : (41 + (n : ℝ) : ℝ) ∈ Ici (0 : ℝ) := by simp only [mem_Ici]; positivity
      have hx2_mem : (40 + (19 - (n : ℝ)) : ℝ) ∈ Ici (0 : ℝ) := by simp only [mem_Ici]; linarith
      have hslope := ConvexOn.slope_mono_adjacent ht_conv hx1_mem hx2_mem
        (by linarith : (41 + (n : ℝ)) < 50) (by linarith : 50 < 40 + (19 - (n : ℝ)))
      rw [show 50 - (41 + (n : ℝ)) = 9 - n by ring,
        show 40 + (19 - (n : ℝ)) - 50 = 9 - n by ring] at hslope
      have ht_le : t 50 - t (41 + n) ≤ t (40 + (19 - n)) - t 50 :=
        (div_le_div_iff_of_pos_right (by linarith : 0 < 9 - (n : ℝ))).mp hslope
      have ht_inc : t 50 ≤ t (40 + (19 - n)) := ht_mono.monotoneOn h50_mem hx2_mem (by linarith)
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
  · have hn_ge10r : (10 : ℝ) ≤ n := by exact_mod_cast hgt9
    have hn_le19 : (n : ℝ) ≤ 19 := by exact_mod_cast hn
    have hx1_mem : (40 + (19 - (n : ℝ)) : ℝ) ∈ Ici (0 : ℝ) := by simp only [mem_Ici]; linarith
    have hx2_mem : (41 + (n : ℝ) : ℝ) ∈ Ici (0 : ℝ) := by simp only [mem_Ici]; positivity
    have hslope := ConvexOn.slope_mono_adjacent ht_conv hx1_mem hx2_mem
      (by linarith : 40 + (19 - (n : ℝ)) < 50) (by linarith : 50 < 41 + (n : ℝ))
    rw [show 50 - (40 + (19 - (n : ℝ))) = n - 9 by ring,
      show 41 + (n : ℝ) - 50 = n - 9 by ring] at hslope
    have ht_le : t 50 - t (40 + (19 - n)) ≤ t (41 + n) - t 50 :=
      (div_le_div_iff_of_pos_right (by linarith : 0 < (n : ℝ) - 9)).mp hslope
    have ht_inc : t 50 ≤ t (41 + n) := ht_mono.monotoneOn h50_mem hx2_mem (by linarith)
    have hrem0 : 0 ≤ 19 - (n : ℝ) := by linarith
    have hdiff_nonneg : 0 ≤ (n : ℝ) - (19 - n) := by linarith
    have ht_sub_ge : 0 ≤ t (41 + n) - t 50 := sub_nonneg.mpr ht_inc
    nlinarith

/-- Nonuniqueness of the discrete inverse assignment on two equivalent independent routes under the
selfish strategy `(0, 1)` with `qCRV = 19` and total flow `(50, 50)`: both `(9, 10)` and `(10, 9)`
belong to `discreteInverseCRVSet 0 1 19 ... !₂[50, 50]` (arising from distinct HDV flows
`(41, 40)` and `(40, 41)`). -/
theorem discreteRouteFleetAssign_selfish_two_equiv_routes {t : ℝ → ℝ}
    (ht_mono : StrictMonoOn t (Ici 0)) (ht_conv : ConvexOn ℝ (Ici 0) t) :
    let vecT := indepLinkDelayVec (fun _ : Fin 2 ↦ t)
    (!₂[9, 10] : EuclideanSpace ℝ (Fin 2)) ∈ discreteRouteFleetAssign 0 1 19 vecT !₂[41, 40] ∧
      (!₂[10, 9] : EuclideanSpace ℝ (Fin 2)) ∈
        discreteRouteFleetAssign 0 1 19 vecT !₂[40, 41] ∧
      (!₂[9, 10] : EuclideanSpace ℝ (Fin 2)) ∈ discreteInverseCRVSet 0 1 19 vecT !₂[50, 50] ∧
      (!₂[10, 9] : EuclideanSpace ℝ (Fin 2)) ∈ discreteInverseCRVSet 0 1 19 vecT !₂[50, 50] ∧
      (!₂[41, 40] : EuclideanSpace ℝ (Fin 2)) + !₂[9, 10] = !₂[50, 50] ∧
      (!₂[40, 41] : EuclideanSpace ℝ (Fin 2)) + !₂[10, 9] = !₂[50, 50] ∧
      (!₂[9, 10] : EuclideanSpace ℝ (Fin 2)) ≠ !₂[10, 9] := by
  intro vecT
  have h1 : (!₂[9, 10] : EuclideanSpace ℝ (Fin 2)) ∈
      discreteRouteFleetAssign 0 1 19 vecT !₂[41, 40] := by
    refine ⟨⟨?_, fun r ↦ ?_⟩, ?_⟩
    · rw [mem_feasibleFlows_iff, isNonnegFlow_iff, Fin.forall_fin_two, flowSum_def,
        Fin.sum_univ_two]
      norm_num
    · fin_cases r <;> [exact ⟨9, by simp⟩; exact ⟨10, by simp⟩]
    · rw [isMinOn_iff]
      rintro f ⟨hf_feas, hf_int⟩
      obtain ⟨n₀, hn₀⟩ := hf_int 0; obtain ⟨n₁, hn₁⟩ := hf_int 1
      have hsum : (n₀ : ℝ) + n₁ = 19 := by
        have hs := (mem_feasibleFlows_iff.mp hf_feas).2
        rw [flowSum_def, Fin.sum_univ_two, hn₀, hn₁] at hs; exact hs
      have hn_sum : n₀ + n₁ = 19 := by exact_mod_cast hsum
      have hn1_eq : n₁ = 19 - n₀ := by omega
      have hobj_l : fleetObj 0 1 vecT !₂[41, 40] !₂[9, 10] = 9 * t 50 + 10 * t 50 := by
        simp [fleetObj_eq_sum, Fin.sum_univ_two, vecT]; norm_num
      have hobj_r : fleetObj 0 1 vecT !₂[41, 40] f =
          (n₀ : ℝ) * t (41 + n₀) + (19 - n₀ : ℝ) * t (40 + (19 - n₀)) := by
        simp only [fleetObj_eq_sum, Fin.sum_univ_two, vecT, zero_mul, one_mul, zero_add,
          indepLinkDelayVec_ofLp_apply, PiLp.add_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, hn₀, hn₁, hn1_eq]
        rw [Nat.cast_sub (by omega : n₀ ≤ 19), Nat.cast_ofNat]
      rw [hobj_l, hobj_r]
      exact discrete_two_equiv_obj_le ht_mono ht_conv (by omega)
  have h2 : (!₂[10, 9] : EuclideanSpace ℝ (Fin 2)) ∈
      discreteRouteFleetAssign 0 1 19 vecT !₂[40, 41] := by
    refine ⟨⟨?_, fun r ↦ ?_⟩, ?_⟩
    · rw [mem_feasibleFlows_iff, isNonnegFlow_iff, Fin.forall_fin_two, flowSum_def,
        Fin.sum_univ_two]
      norm_num
    · fin_cases r <;> [exact ⟨10, by simp⟩; exact ⟨9, by simp⟩]
    · rw [isMinOn_iff]
      rintro f ⟨hf_feas, hf_int⟩
      obtain ⟨n₀, hn₀⟩ := hf_int 0; obtain ⟨n₁, hn₁⟩ := hf_int 1
      have hsum : (n₀ : ℝ) + n₁ = 19 := by
        have hs := (mem_feasibleFlows_iff.mp hf_feas).2
        rw [flowSum_def, Fin.sum_univ_two, hn₀, hn₁] at hs; exact hs
      have hn_sum : n₀ + n₁ = 19 := by exact_mod_cast hsum
      have hn0_eq : n₀ = 19 - n₁ := by omega
      have hobj_l : fleetObj 0 1 vecT !₂[40, 41] !₂[10, 9] = 9 * t 50 + 10 * t 50 := by
        simp [fleetObj_eq_sum, Fin.sum_univ_two, vecT]; norm_num; ring
      have hobj_r : fleetObj 0 1 vecT !₂[40, 41] f =
          (n₁ : ℝ) * t (41 + n₁) + (19 - n₁ : ℝ) * t (40 + (19 - n₁)) := by
        simp only [fleetObj_eq_sum, Fin.sum_univ_two, vecT, zero_mul, one_mul, zero_add,
          indepLinkDelayVec_ofLp_apply, PiLp.add_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, hn₀, hn₁, hn0_eq]
        rw [Nat.cast_sub (by omega : n₁ ≤ 19), Nat.cast_ofNat]; ring_nf
      rw [hobj_l, hobj_r]
      exact discrete_two_equiv_obj_le ht_mono ht_conv (by omega)
  have hsub1 : (!₂[50, 50] : EuclideanSpace ℝ (Fin 2)) - !₂[9, 10] = !₂[41, 40] := by
    ext i; fin_cases i <;> norm_num
  have hsub2 : (!₂[50, 50] : EuclideanSpace ℝ (Fin 2)) - !₂[10, 9] = !₂[40, 41] := by
    ext i; fin_cases i <;> norm_num
  refine ⟨h1, h2,
    ⟨by rw [isNonnegFlow_iff, Fin.forall_fin_two]; simp; norm_num, by rw [hsub1]; exact h1⟩,
    ⟨by rw [isNonnegFlow_iff, Fin.forall_fin_two]; simp; norm_num, by rw [hsub2]; exact h2⟩,
    by ext i; fin_cases i <;> norm_num, by ext i; fin_cases i <;> norm_num,
    fun heq ↦ by
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v.ofLp 0) heq
      norm_num at h0⟩

private lemma corner_mem_discreteFeasibleFlows (qCRV : ℕ) (r₀ : Fin 2) :
    EuclideanSpace.single r₀ (qCRV : ℝ) ∈ discreteFeasibleFlows (Fin 2) qCRV := by
  refine ⟨single_mem_feasibleFlows r₀ (Nat.cast_nonneg qCRV), fun r ↦ ?_⟩
  by_cases hr : r = r₀
  · subst hr; exact ⟨qCRV, by simp⟩
  · exact ⟨0, by simp [hr]⟩

/-- For two independent routes under the malicious strategy `(-1, 0)` with convex route delays
`τ` on `[0, ∞)` and nonnegative HDV flow `h`, at least one of the corners `(qCRV, 0)` or
`(0, qCRV)` belongs to `routeFleetAssign (-1) 0 qCRV (indepLinkDelayVec τ) h`. -/
theorem corner_mem_routeFleetAssign_malicious {τ : Fin 2 → ℝ → ℝ}
    (hconv : ∀ r, ConvexOn ℝ (Ici 0) (τ r)) (qCRV : ℕ)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : IsNonnegFlow h) :
    EuclideanSpace.single (0 : Fin 2) (qCRV : ℝ) ∈
        routeFleetAssign (-1) 0 (qCRV : ℝ) (indepLinkDelayVec τ) h ∨
      EuclideanSpace.single (1 : Fin 2) (qCRV : ℝ) ∈
        routeFleetAssign (-1) 0 (qCRV : ℝ) (indepLinkDelayVec τ) h := by
  let vecT := indepLinkDelayVec τ
  let c0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (qCRV : ℝ)
  let c1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (qCRV : ℝ)
  have hc0_feas : c0 ∈ feasibleFlows (Fin 2) (qCRV : ℝ) :=
    single_mem_feasibleFlows 0 (Nat.cast_nonneg qCRV)
  have hc1_feas : c1 ∈ feasibleFlows (Fin 2) (qCRV : ℝ) :=
    single_mem_feasibleFlows 1 (Nat.cast_nonneg qCRV)
  have hconcave_ge : ∀ f ∈ feasibleFlows (Fin 2) (qCRV : ℝ),
      min (fleetObj (-1) 0 vecT h c0) (fleetObj (-1) 0 vecT h c1) ≤
        fleetObj (-1) 0 vecT h f := by
    intro f hf
    rcases eq_or_lt_of_le (Nat.cast_nonneg qCRV : (0 : ℝ) ≤ qCRV) with hq0 | hq_pos
    · have hf_eq : f = 0 :=
        norm_le_zero_iff.mp (by simpa [← hq0] using norm_le_of_mem_feasibleFlows hf)
      have hc0_eq : c0 = 0 := by simp [c0, ← hq0]
      rw [hf_eq, ← hc0_eq]; exact min_le_left _ _
    · have hsum : f.ofLp 0 + f.ofLp 1 = (qCRV : ℝ) := by
        simpa [flowSum_def, Fin.sum_univ_two] using (mem_feasibleFlows_iff.mp hf).2
      let a : ℝ := f.ofLp 0 / (qCRV : ℝ)
      let b : ℝ := f.ofLp 1 / (qCRV : ℝ)
      have ha : 0 ≤ a := div_nonneg ((mem_feasibleFlows_iff.mp hf).1 0) hq_pos.le
      have hb : 0 ≤ b := div_nonneg ((mem_feasibleFlows_iff.mp hf).1 1) hq_pos.le
      have hab : a + b = 1 := by dsimp [a, b]; rw [← add_div, hsum, div_self hq_pos.ne']
      have hc_τ0 := (hconv 0).2 (by simp only [mem_Ici]; exact add_nonneg (hh 0) hq_pos.le)
        (hh 0) ha hb hab
      have hc_τ1 := (hconv 1).2 (hh 1)
        (by simp only [mem_Ici]; exact add_nonneg (hh 1) hq_pos.le) ha hb hab
      have harg0 : a • (h.ofLp 0 + (qCRV : ℝ)) + b • h.ofLp 0 = h.ofLp 0 + f.ofLp 0 := by
        dsimp [a, b]; field_simp [hq_pos.ne']; linear_combination h.ofLp 0 * hsum
      have harg1 : a • h.ofLp 1 + b • (h.ofLp 1 + (qCRV : ℝ)) = h.ofLp 1 + f.ofLp 1 := by
        dsimp [a, b]; field_simp [hq_pos.ne']; linear_combination h.ofLp 1 * hsum
      rw [harg0] at hc_τ0; rw [harg1] at hc_τ1
      have hobj_le : a * fleetObj (-1) 0 vecT h c0 + b * fleetObj (-1) 0 vecT h c1 ≤
          fleetObj (-1) 0 vecT h f := by
        have hsum_obj : fleetObj (-1) 0 vecT h f =
            -h.ofLp 0 * τ 0 (h.ofLp 0 + f.ofLp 0) - h.ofLp 1 * τ 1 (h.ofLp 1 + f.ofLp 1) := by
          simp [fleetObj_eq_sum, Fin.sum_univ_two, vecT]; ring
        have hsum_c0 : fleetObj (-1) 0 vecT h c0 =
            -h.ofLp 0 * τ 0 (h.ofLp 0 + qCRV) - h.ofLp 1 * τ 1 (h.ofLp 1) := by
          simp [fleetObj_eq_sum, Fin.sum_univ_two, vecT, c0]; ring
        have hsum_c1 : fleetObj (-1) 0 vecT h c1 =
            -h.ofLp 0 * τ 0 (h.ofLp 0) - h.ofLp 1 * τ 1 (h.ofLp 1 + qCRV) := by
          simp [fleetObj_eq_sum, Fin.sum_univ_two, vecT, c1]; ring
        rw [hsum_obj, hsum_c0, hsum_c1]
        have hm0 : h.ofLp 0 * τ 0 (h.ofLp 0 + f.ofLp 0) ≤
            h.ofLp 0 * (a * τ 0 (h.ofLp 0 + qCRV) + b * τ 0 (h.ofLp 0)) :=
          mul_le_mul_of_nonneg_left (by simpa [smul_eq_mul] using hc_τ0) (hh 0)
        have hm1 : h.ofLp 1 * τ 1 (h.ofLp 1 + f.ofLp 1) ≤
            h.ofLp 1 * (a * τ 1 (h.ofLp 1) + b * τ 1 (h.ofLp 1 + qCRV)) :=
          mul_le_mul_of_nonneg_left (by simpa [smul_eq_mul] using hc_τ1) (hh 1)
        linarith
      have hmin_le : min (fleetObj (-1) 0 vecT h c0) (fleetObj (-1) 0 vecT h c1) ≤
          a * fleetObj (-1) 0 vecT h c0 + b * fleetObj (-1) 0 vecT h c1 := by
        calc min (fleetObj (-1) 0 vecT h c0) (fleetObj (-1) 0 vecT h c1)
              = a * min (fleetObj (-1) 0 vecT h c0) (fleetObj (-1) 0 vecT h c1) +
                b * min (fleetObj (-1) 0 vecT h c0) (fleetObj (-1) 0 vecT h c1) := by
                rw [← add_mul, hab, one_mul]
          _ ≤ a * fleetObj (-1) 0 vecT h c0 + b * fleetObj (-1) 0 vecT h c1 := by
                gcongr <;> [exact min_le_left _ _; exact min_le_right _ _]
      exact hmin_le.trans hobj_le
  rcases le_total (fleetObj (-1) 0 vecT h c0) (fleetObj (-1) 0 vecT h c1) with h01 | h10
  · left; exact ⟨hc0_feas, isMinOn_iff.mpr fun f hf ↦ by
      simpa [min_eq_left h01] using hconcave_ge f hf⟩
  · right; exact ⟨hc1_feas, isMinOn_iff.mpr fun f hf ↦ by
      simpa [min_eq_right h10] using hconcave_ge f hf⟩

/-- Every corner minimizer `(qCRV, 0)` or `(0, qCRV)` in `routeFleetAssign (-1) 0 qCRV t h`
belongs to `discreteRouteFleetAssign (-1) 0 qCRV t h`. -/
theorem mem_discreteRouteFleetAssign_of_corner_malicious (qCRV : ℕ)
    (t : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (h : EuclideanSpace ℝ (Fin 2))
    (r₀ : Fin 2)
    (hc : EuclideanSpace.single r₀ (qCRV : ℝ) ∈ routeFleetAssign (-1) 0 (qCRV : ℝ) t h) :
    EuclideanSpace.single r₀ (qCRV : ℝ) ∈ discreteRouteFleetAssign (-1) 0 qCRV t h :=
  ⟨corner_mem_discreteFeasibleFlows qCRV r₀,
    isMinOn_iff.mpr fun f hf ↦ isMinOn_iff.mp (mem_routeFleetAssign_iff.mp hc).2 f hf.1⟩

/-- For strictly convex delays `τ` on `[0, ∞)`, positive HDV flows `0 < h.ofLp r`, and `qCRV : ℕ`,
every continuous malicious minimizer in `routeFleetAssign (-1) 0 qCRV (indepLinkDelayVec τ) h`
is a corner `(qCRV, 0)` or `(0, qCRV)` and hence integer-valued, so `routeFleetAssign` and
`discreteRouteFleetAssign` coincide. -/
theorem routeFleetAssign_malicious_eq_discreteRouteFleetAssign {τ : Fin 2 → ℝ → ℝ}
    (hstrict : ∀ r, StrictConvexOn ℝ (Ici 0) (τ r)) (qCRV : ℕ)
    {h : EuclideanSpace ℝ (Fin 2)} (hh : ∀ r, 0 < h.ofLp r) :
    routeFleetAssign (-1) 0 (qCRV : ℝ) (indepLinkDelayVec τ) h =
      discreteRouteFleetAssign (-1) 0 qCRV (indepLinkDelayVec τ) h := by
  let vecT := indepLinkDelayVec τ
  have hconv : ∀ r, ConvexOn ℝ (Ici 0) (τ r) := fun r ↦ (hstrict r).convexOn
  have hh_nonneg : IsNonnegFlow h := fun r ↦ (hh r).le
  have hcorner_sub : ∀ f ∈ routeFleetAssign (-1) 0 (qCRV : ℝ) vecT h,
      f = EuclideanSpace.single (0 : Fin 2) (qCRV : ℝ) ∨
        f = EuclideanSpace.single (1 : Fin 2) (qCRV : ℝ) := by
    intro f hf
    rcases eq_or_lt_of_le (Nat.cast_nonneg qCRV : (0 : ℝ) ≤ qCRV) with hq0 | hq_pos
    · left
      have hf_eq : f = 0 :=
        norm_le_zero_iff.mp (by simpa [← hq0] using norm_le_of_mem_feasibleFlows hf.1)
      have hq_nat0 : qCRV = 0 := Nat.cast_eq_zero.mp hq0.symm
      rw [hf_eq, hq_nat0]; ext i; simp
    · by_contra hneither
      push Not at hneither
      have hsum : f.ofLp 0 + f.ofLp 1 = (qCRV : ℝ) := by
        simpa [flowSum_def, Fin.sum_univ_two] using hf.1.2
      have hf0_pos : 0 < f.ofLp 0 := lt_of_le_of_ne (hf.1.1 0) fun h0 ↦
        hneither.2 (by ext i; fin_cases i <;> simp <;> linarith)
      have hf1_pos : 0 < f.ofLp 1 := lt_of_le_of_ne (hf.1.1 1) fun h1 ↦
        hneither.1 (by ext i; fin_cases i <;> simp <;> linarith)
      let a : ℝ := f.ofLp 0 / (qCRV : ℝ)
      let b : ℝ := f.ofLp 1 / (qCRV : ℝ)
      have ha : 0 < a := div_pos hf0_pos hq_pos
      have hb : 0 < b := div_pos hf1_pos hq_pos
      have hab : a + b = 1 := by dsimp [a, b]; rw [← add_div, hsum, div_self hq_pos.ne']
      have hlt0 := (hstrict 0).2
        (by simp only [mem_Ici]; exact add_nonneg (hh_nonneg 0) hq_pos.le)
        (hh_nonneg 0) (by linarith) ha hb hab
      have hlt1 := (hstrict 1).2 (hh_nonneg 1)
        (by simp only [mem_Ici]; exact add_nonneg (hh_nonneg 1) hq_pos.le)
        (by linarith) ha hb hab
      have harg0 : a • (h.ofLp 0 + (qCRV : ℝ)) + b • h.ofLp 0 = h.ofLp 0 + f.ofLp 0 := by
        dsimp [a, b]; field_simp [hq_pos.ne']; linear_combination h.ofLp 0 * hsum
      have harg1 : a • h.ofLp 1 + b • (h.ofLp 1 + (qCRV : ℝ)) = h.ofLp 1 + f.ofLp 1 := by
        dsimp [a, b]; field_simp [hq_pos.ne']; linear_combination h.ofLp 1 * hsum
      rw [harg0] at hlt0; rw [harg1] at hlt1
      let c0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (qCRV : ℝ)
      let c1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (qCRV : ℝ)
      have hm0 : h.ofLp 0 * τ 0 (h.ofLp 0 + f.ofLp 0) <
          h.ofLp 0 * (a * τ 0 (h.ofLp 0 + qCRV) + b * τ 0 (h.ofLp 0)) :=
        mul_lt_mul_of_pos_left (by simpa [smul_eq_mul] using hlt0) (hh 0)
      have hm1 : h.ofLp 1 * τ 1 (h.ofLp 1 + f.ofLp 1) <
          h.ofLp 1 * (a * τ 1 (h.ofLp 1) + b * τ 1 (h.ofLp 1 + qCRV)) :=
        mul_lt_mul_of_pos_left (by simpa [smul_eq_mul] using hlt1) (hh 1)
      have hstrict_comb :
          a * fleetObj (-1) 0 vecT h c0 + b * fleetObj (-1) 0 vecT h c1 <
            fleetObj (-1) 0 vecT h f := by
        have hsum_obj : fleetObj (-1) 0 vecT h f =
            -h.ofLp 0 * τ 0 (h.ofLp 0 + f.ofLp 0) - h.ofLp 1 * τ 1 (h.ofLp 1 + f.ofLp 1) := by
          simp [fleetObj_eq_sum, Fin.sum_univ_two, vecT]; ring
        have hsum_c0 : fleetObj (-1) 0 vecT h c0 =
            -h.ofLp 0 * τ 0 (h.ofLp 0 + qCRV) - h.ofLp 1 * τ 1 (h.ofLp 1) := by
          simp [fleetObj_eq_sum, Fin.sum_univ_two, vecT, c0]; ring
        have hsum_c1 : fleetObj (-1) 0 vecT h c1 =
            -h.ofLp 0 * τ 0 (h.ofLp 0) - h.ofLp 1 * τ 1 (h.ofLp 1 + qCRV) := by
          simp [fleetObj_eq_sum, Fin.sum_univ_two, vecT, c1]; ring
        rw [hsum_obj, hsum_c0, hsum_c1]; linarith
      have hf_c0 : fleetObj (-1) 0 vecT h f ≤ fleetObj (-1) 0 vecT h c0 :=
        isMinOn_iff.mp hf.2 c0 (single_mem_feasibleFlows 0 (Nat.cast_nonneg qCRV))
      have hf_c1 : fleetObj (-1) 0 vecT h f ≤ fleetObj (-1) 0 vecT h c1 :=
        isMinOn_iff.mp hf.2 c1 (single_mem_feasibleFlows 1 (Nat.cast_nonneg qCRV))
      have hge_comb : fleetObj (-1) 0 vecT h f ≤
          a * fleetObj (-1) 0 vecT h c0 + b * fleetObj (-1) 0 vecT h c1 := by
        calc fleetObj (-1) 0 vecT h f
              = a * fleetObj (-1) 0 vecT h f + b * fleetObj (-1) 0 vecT h f := by
                rw [← add_mul, hab, one_mul]
          _ ≤ a * fleetObj (-1) 0 vecT h c0 + b * fleetObj (-1) 0 vecT h c1 := by gcongr
      linarith
  ext f
  constructor
  · intro hf
    rcases hcorner_sub f hf with rfl | rfl
    · exact mem_discreteRouteFleetAssign_of_corner_malicious qCRV vecT h 0 hf
    · exact mem_discreteRouteFleetAssign_of_corner_malicious qCRV vecT h 1 hf
  · rintro ⟨hf_disc, hmin_disc⟩
    rcases corner_mem_routeFleetAssign_malicious hconv qCRV hh_nonneg with hc0_cont | hc1_cont
    · have hc0_le : fleetObj (-1) 0 vecT h f ≤
          fleetObj (-1) 0 vecT h (EuclideanSpace.single 0 (qCRV : ℝ)) :=
        isMinOn_iff.mp hmin_disc _ (corner_mem_discreteFeasibleFlows qCRV 0)
      exact ⟨hf_disc.1, isMinOn_iff.mpr fun f' hf' ↦
        hc0_le.trans (isMinOn_iff.mp (mem_routeFleetAssign_iff.mp hc0_cont).2 f' hf')⟩
    · have hc1_le : fleetObj (-1) 0 vecT h f ≤
          fleetObj (-1) 0 vecT h (EuclideanSpace.single 1 (qCRV : ℝ)) :=
        isMinOn_iff.mp hmin_disc _ (corner_mem_discreteFeasibleFlows qCRV 1)
      exact ⟨hf_disc.1, isMinOn_iff.mpr fun f' hf' ↦
        hc1_le.trans (isMinOn_iff.mp (mem_routeFleetAssign_iff.mp hc1_cont).2 f' hf')⟩

/-- For two routes with strictly convex route delays `τ` on `[0, ∞)`, `qCRV : ℕ`, and any total
flow `q` whose coordinates satisfy `(qCRV : ℝ) < q.ofLp r` (so that every feasible decomposition
leaves strictly positive HDV flow on both routes), the discrete and continuous malicious inverse
sets coincide: `discreteInverseCRVSet (-1) 0 qCRV vecT q = inverseCRVSet (-1) 0 qCRV vecT q`. -/
theorem discreteInverseCRVSet_malicious_eq_inverseCRVSet {τ : Fin 2 → ℝ → ℝ}
    (hstrict : ∀ r, StrictConvexOn ℝ (Ici 0) (τ r)) (qCRV : ℕ)
    {q : EuclideanSpace ℝ (Fin 2)} (hq_gt : ∀ r, (qCRV : ℝ) < q.ofLp r) :
    discreteInverseCRVSet (-1) 0 qCRV (indepLinkDelayVec τ) q =
      inverseCRVSet (-1) 0 (qCRV : ℝ) (indepLinkDelayVec τ) q := by
  ext f
  simp only [mem_discreteInverseCRVSet_iff, mem_inverseCRVSet_iff]
  constructor
  · rintro ⟨hq_sub, hf_disc⟩
    have hf_le : ∀ r, f.ofLp r ≤ (qCRV : ℝ) := fun r ↦ by
      have hfeas := hf_disc.1.1
      rw [← (mem_feasibleFlows_iff.mp hfeas).2]
      exact (mem_feasibleFlows_iff.mp hfeas).1.coord_le_flowSum r
    have hh_pos : ∀ r, 0 < (q - f).ofLp r := fun r ↦ by
      have := hq_gt r; have := hf_le r; simp only [PiLp.sub_apply]; linarith
    rw [← routeFleetAssign_malicious_eq_discreteRouteFleetAssign hstrict qCRV hh_pos] at hf_disc
    exact ⟨hq_sub, hf_disc⟩
  · rintro ⟨hq_sub, hf_cont⟩
    have hf_le : ∀ r, f.ofLp r ≤ (qCRV : ℝ) := fun r ↦ by
      have hfeas := hf_cont.1
      rw [← (mem_feasibleFlows_iff.mp hfeas).2]
      exact (mem_feasibleFlows_iff.mp hfeas).1.coord_le_flowSum r
    have hh_pos : ∀ r, 0 < (q - f).ofLp r := fun r ↦ by
      have := hq_gt r; have := hf_le r; simp only [PiLp.sub_apply]; linarith
    rw [routeFleetAssign_malicious_eq_discreteRouteFleetAssign hstrict qCRV hh_pos] at hf_cont
    exact ⟨hq_sub, hf_cont⟩

@[simp] private theorem discreteFeasibleFlows_zero (R : Type*) [Fintype R] :
    discreteFeasibleFlows R 0 = {0} := by
  ext f; simp only [mem_discreteFeasibleFlows_iff, Nat.cast_zero, feasibleFlows_zero,
    Set.mem_singleton_iff, and_iff_left_iff_imp]; rintro rfl r; exact ⟨0, by simp⟩

/-- When the integer fleet size is `0`, `discreteRouteFleetAssign lamHDV lamCRV 0 t h` is `{0}`. -/
@[simp] theorem discreteRouteFleetAssign_zero_qCRV {R : Type*} [Fintype R] (lamHDV lamCRV : ℝ)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) (h : EuclideanSpace ℝ R) :
    discreteRouteFleetAssign lamHDV lamCRV 0 t h = {0} := by
  ext f; simp +contextual [discreteRouteFleetAssign_def, isMinOn_iff]

/-- With `qCRV = 0`, the image of `discreteFeasibleFlows R qTot` under `discreteTotalFlowAssign`
equals `discreteFeasibleFlows R qTot`. -/
theorem biUnion_discreteTotalFlowAssign_zero_qCRV {R : Type*} [Fintype R]
    (lamHDV lamCRV : ℝ) (qTot : ℕ) (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) :
    ⋃ h ∈ discreteFeasibleFlows R qTot, discreteTotalFlowAssign lamHDV lamCRV 0 t h =
      discreteFeasibleFlows R qTot := by
  ext q; simp [sub_eq_zero]

/-- With zero human-driven flow `h = 0` and `0 < lamCRV`, `discreteRouteFleetAssign` coincides with
the integer minimizers of `systemOptCost t` on `discreteFeasibleFlows R qCRV`. -/
theorem discreteRouteFleetAssign_zero_hdv {R : Type*} [Fintype R]
    {lamCRV : ℝ} (lamHDV : ℝ) (qCRV : ℕ) (hlam : 0 < lamCRV)
    (t : EuclideanSpace ℝ R → EuclideanSpace ℝ R) :
    discreteRouteFleetAssign lamHDV lamCRV qCRV t 0 =
      {f ∈ discreteFeasibleFlows R qCRV |
        IsMinOn (systemOptCost t) (discreteFeasibleFlows R qCRV) f} := by
  ext f; simp only [mem_discreteRouteFleetAssign_iff, Set.mem_ofPred, isMinOn_iff,
    fleetObj_zero_hdv, mul_le_mul_iff_of_pos_left hlam]

end DiscretePipeline

end Papers.arxiv_2506_22966
