/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ugo Rosolia, Marc Bataillou Almagro, George
   Iosifidis, Martin Gross, Georgios Paschos, "Speed-Aware Network Design: A Parametric
   Optimization Approach", arXiv:2506.20216, https://arxiv.org/abs/2506.20216v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2506_20216/README.md.
-/

public import Papers.arxiv_2506_20216.ParametricMILP
import Mathlib.Algebra.BigOperators.Fin

/-!
# Concrete Middle-Mile Network Benchmarks and Parametric Tradeoff Witnesses

Concrete middle-mile transportation networks verifying the Venn coverage formula, 2D parametric
concave interpolation, hub consolidation versus speed-paths, and strict `γ`-tradeoff non-vacuity
across `P₁`, `P₂`, and the MILP reformulation of Rosolia et al. (`arXiv:2506.20216v1`):
1. **Venn 2-origin coverage and 2D interpolation** (`vennNet`, `vennDemand`, `vennInv`): 4-vertex
   network (`60` and `50` items, `20` overlap, `90` union), proving `vennTwoOrigin_coverageFun_eq`,
   `vennParamCoverage_vertices`, and strict midpoint separation `50 < 55`.
2. **Three-origin, three-destination hub consolidation vs speed-paths** (`hubNet`, `hubDemand`,
   `hubInv`): 7-vertex, 9-commodity network (`v_k = 1/3`, stocks `10, 5, 5`), proving the `9`-,
   `7`-, `6`-, and `8`-truck benchmarks and global optimality across `P₁`, `P₂`, and `MILP` at
   `γ = 0` (`optVal = 6`) and `γ = 1` (`optVal = -22`, forcing `0 < coverage` and `6 < cost`).

## Source correspondence
Section 1 (`\label{fig:high_level}`, `sec1-introduction.tex:22–39`), Section 3.2
(`\label{fig:example_counting_gv}`, `\eqref{eq:example-Ud}`, `sec3-model.tex:28–60`), and
Section 4.1 (`\label{fig:2d_interpolation_example}`, `sec4-solution.tex:5–23`) of
`arXiv:2506.20216v1`.

## Formalization Notes
None.
-/

@[expose] public section

open BigOperators Finset Optimization.ConcaveClosure TauCeti

namespace Papers.arxiv_2506_20216

/-! ### 1. Benchmark 1: Two-Origin Venn Coverage and 2D Parametric Interpolation -/

/-- Directed-link adjacency predicate for the 4-vertex Venn benchmark network on `Fin 4`. -/
def isVennArc (u v : Fin 4) : Bool :=
  (u == 0 && v == 3) || (u == 1 && v == 3) || (u == 0 && v == 2) || (u == 1 && v == 2) ||
    (u == 2 && v == 3)

/-- Directed link type between vertices `u, v : Fin 4` in the 4-vertex Venn benchmark network. -/
abbrev VennHom (u v : Fin 4) : Type := {u0 : Unit // u0 = () ∧ isVennArc u v = true}

/-- Concrete 4-vertex network (`{0, 1}` origins, `{2}` hub, `{3}` destination, `T_max = 8`). -/
noncomputable def vennNet : TransportNetwork (Fin 4) VennHom :=
  { origins := {0, 1}, destinations := {3}, hubs := {2}
    origins_disjoint_destinations := by decide, origins_disjoint_hubs := by decide
    destinations_disjoint_hubs := by decide, univ_eq_union := by decide
    truckCost := fun _ _ _ ↦ 1, truckCapacity := fun _ _ _ ↦ 1
    truckCapacity_nonneg := fun _ ↦ by norm_num
    transitTime := fun u v _ ↦ if u ≠ 2 ∧ v = 3 then 4 else 6
    transitTime_nonneg := fun _ ↦ by split_ifs <;> norm_num
    maxTransitTime := 8, maxTransitTime_nonneg := by norm_num }

/-- Two-commodity demand catalog on `vennNet` (`true` = direct short, `false` = via hub `2`). -/
noncomputable def vennDemand : CommodityDemand vennNet (Fin 2) :=
  { origin := fun k ↦ ⟨k.1, by omega⟩, dest := fun _ ↦ 3
    origin_mem := fun k ↦ by fin_cases k <;> decide, dest_mem := fun _ ↦ by decide
    pair_injective := fun _ _ h ↦ Fin.ext (Fin.mk.inj (Prod.mk.inj h).1)
    volume := fun _ ↦ 1 / 2, volume_nonneg := fun _ ↦ by norm_num
    PathId := fun _ ↦ Bool, pathId_fintype := fun _ ↦ inferInstance
    pathId_decidableEq := fun _ ↦ inferInstance, pathId_nonempty := fun _ ↦ ⟨true⟩
    pathWalk := fun k b ↦ if b then (ArrowWalk.nil (⟨k.1, by omega⟩ : Fin 4)).cons
        (⟨(), rfl, by fin_cases k <;> rfl⟩ : VennHom ⟨k.1, by omega⟩ 3)
      else ((ArrowWalk.nil (⟨k.1, by omega⟩ : Fin 4)).cons
        (⟨(), rfl, by fin_cases k <;> rfl⟩ : VennHom ⟨k.1, by omega⟩ 2)).cons (⟨(), rfl, rfl⟩ : _)
    pathWalk_isPath := fun k b ↦ by rw [ArrowWalk.isPath_def]; fin_cases k <;> cases b <;> decide
    pathWalk_injective := fun _ b₁ b₂ h ↦ by
      cases b₁ <;> cases b₂ <;> first | rfl | (have hl := congrArg ArrowWalk.length h; simp at hl) }

/-- First origin node `0` in `vennNet.origins`. -/
def vennOrigin0 : ↥vennNet.origins := ⟨0, by decide⟩
/-- Second origin node `1` in `vennNet.origins`. -/
def vennOrigin1 : ↥vennNet.origins := ⟨1, by decide⟩
/-- Overlapping two-origin inventory on `Fin 90` (`60` and `50` items, `20` overlap, `90` union). -/
def vennInv : OriginInventory vennNet (Fin 90) :=
  ⟨fun o ↦ if o = vennOrigin0 then Finset.univ.filter (·.1 < 60) else Finset.univ.filter (40 ≤ ·.1)⟩

/-- On `vennDemand`, an active path is short (transit time `< 8`) iff it is direct (`b = true`). -/
theorem vennDemand_isShortWalk_iff (k : Fin 2) (b : Bool) :
    IsShortWalk vennNet (vennDemand.pathWalk k b) ↔ b = true := by
  rw [isShortWalk_iff]; fin_cases k <;> cases b <;> simp [vennDemand, vennNet] <;> norm_num

/-- Cardinalities of the individual, union, and intersection item sets in `vennInv`. -/
theorem vennInv_stock_cards :
    (vennInv.stock vennOrigin0).card = 60 ∧ (vennInv.stock vennOrigin1).card = 50 ∧
      (vennInv.stock vennOrigin0 ∪ vennInv.stock vennOrigin1).card = 90 ∧
      (vennInv.stock vennOrigin0 ∩ vennInv.stock vennOrigin1).card = 20 := by
  have hne : vennOrigin1 ≠ vennOrigin0 := by decide
  have h0 : (vennInv.stock vennOrigin0).card = 60 := by
    rw [show vennInv.stock vennOrigin0 = Finset.univ.map
      ⟨fun j : Fin 60 ↦ (⟨j.1, by omega⟩ : Fin 90), fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ from by
      ext x; simp only [vennInv, ↓reduceIte, mem_filter, mem_univ, true_and, mem_map]
      exact ⟨fun hx ↦ ⟨⟨x.1, hx⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.2⟩, card_map, card_univ,
      Fintype.card_fin]
  have h1 : (vennInv.stock vennOrigin1).card = 50 := by
    rw [show vennInv.stock vennOrigin1 = Finset.univ.map
      ⟨fun j : Fin 50 ↦ (⟨j.1 + 40, by omega⟩ : Fin 90),
        fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)⟩ from by
      ext x; simp only [vennInv, hne, ↓reduceIte, mem_filter, mem_univ, true_and, mem_map]
      exact ⟨fun hx ↦ ⟨⟨x.1 - 40, by omega⟩, Fin.ext (by change x.1 - 40 + 40 = x.1; omega)⟩,
        by rintro ⟨j, rfl⟩; change 40 ≤ j.1 + 40; omega⟩, card_map, card_univ, Fintype.card_fin]
  have hu : (vennInv.stock vennOrigin0 ∪ vennInv.stock vennOrigin1).card = 90 := by
    rw [show vennInv.stock vennOrigin0 ∪ vennInv.stock vennOrigin1 = Finset.univ from by
      ext x; simp only [vennInv, hne, ↓reduceIte, mem_union, mem_filter, mem_univ, true_and,
        iff_true]; omega, card_univ, Fintype.card_fin]
  have hc := card_union_add_card_inter (vennInv.stock vennOrigin0) (vennInv.stock vennOrigin1)
  exact ⟨h0, h1, hu, by omega⟩

private lemma vennOriginsFor_three : originsFor vennDemand 3 = {vennOrigin0, vennOrigin1} := by
  ext ⟨v, hv⟩; rw [mem_originsFor_iff]; fin_cases v
  · simp only [Fin.zero_eta, Fin.isValue, Fin.exists_fin_two, vennDemand]
    exact ⟨fun _ ↦ mem_insert_self _ _, fun _ ↦ Or.inl ⟨rfl, trivial⟩⟩
  · simp only [Fin.mk_one, Fin.isValue, Fin.exists_fin_two, vennDemand]
    exact ⟨fun _ ↦ mem_insert_of_mem (mem_singleton_self _), fun _ ↦ Or.inr ⟨rfl, trivial⟩⟩
  all_goals simp [vennNet] at hv

/-- Exact two-origin Venn multilinear coverage formula on `vennNet`. -/
theorem vennTwoOrigin_coverageFun_eq (z : ↥vennNet.origins → ℝ) :
    coverageFun vennDemand vennInv 3 z = 60 * z vennOrigin0 * (1 - z vennOrigin1) +
      50 * z vennOrigin1 * (1 - z vennOrigin0) + 90 * z vennOrigin0 * z vennOrigin1 := by
  rw [coverageFun_twoOrigins vennDemand vennInv 3 (by decide) vennOriginsFor_three z]
  obtain ⟨h0, h1, hu, _⟩ := vennInv_stock_cards; rw [h0, h1, hu]; norm_num

/-- On all four binary vertices of `{0, 1}^2`, `paramCoverage` evaluates to `0, 60, 50, 90`. -/
theorem vennParamCoverage_vertices :
    paramCoverage vennDemand vennInv 3 0 = 0 ∧
      paramCoverage vennDemand vennInv 3 (originUnitVec vennOrigin0) = 60 ∧
      paramCoverage vennDemand vennInv 3 (originUnitVec vennOrigin1) = 50 ∧
      paramCoverage vennDemand vennInv 3 (fun _ ↦ 1) = 90 := by
  have hne : vennOrigin0 ≠ vennOrigin1 := by decide
  have hb0 : ∀ o : ↥vennNet.origins, (0 : ↥vennNet.origins → ℝ) o = 0 ∨
      (0 : ↥vennNet.origins → ℝ) o = 1 := fun _ ↦ Or.inl rfl
  have hbu : ∀ o₀ o : ↥vennNet.origins, originUnitVec o₀ o = 0 ∨ originUnitVec o₀ o = 1 :=
    fun o₀ o ↦ by rw [originUnitVec_apply]; by_cases h : o = o₀ <;> simp [h]
  rw [← prop1_paramCoverage_exact_binary vennDemand vennInv 3 hb0,
    ← prop1_paramCoverage_exact_binary vennDemand vennInv 3 (hbu vennOrigin0),
    ← prop1_paramCoverage_exact_binary vennDemand vennInv 3 (hbu vennOrigin1),
    ← prop1_paramCoverage_exact_binary vennDemand vennInv 3 (fun _ ↦ Or.inr rfl)]
  simp [vennTwoOrigin_coverageFun_eq, hne, hne.symm]

/-- Fractional midpoint `(1/2, 1/2)` in the two-origin speed-variable cube `[0, 1]^2`. -/
noncomputable def vennMidpoint : ↥vennNet.origins → ℝ := fun _ ↦ 1 / 2
/-- At the fractional midpoint `(1/2, 1/2)`, the multilinear coverage function evaluates to `50`. -/
theorem vennCoverageFun_midpoint : coverageFun vennDemand vennInv 3 vennMidpoint = 50 := by
  rw [vennTwoOrigin_coverageFun_eq]; norm_num [vennMidpoint]

private lemma sum_venn_bool (f : (↥vennNet.origins → Bool) → ℝ) :
    (∑ b : ↥vennNet.origins → Bool, f b) = f (fun _ ↦ false) +
      f (fun o ↦ decide (o = vennOrigin0)) + f (fun o ↦ decide (o = vennOrigin1)) +
      f (fun _ ↦ true) := by
  rw [show (Finset.univ : Finset (↥vennNet.origins → Bool)) = {(fun _ ↦ false),
    (fun o ↦ decide (o = vennOrigin0)), (fun o ↦ decide (o = vennOrigin1)), (fun _ ↦ true)}
    by decide, sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_singleton]; ring

/-- At the fractional midpoint `(1/2, 1/2)`, `paramCoverage` evaluates to `55`. -/
theorem vennParamCoverage_midpoint : paramCoverage vennDemand vennInv 3 vennMidpoint = 55 := by
  have hne : vennOrigin0 ≠ vennOrigin1 := by decide
  have hmid : vennMidpoint ∈ Set.pi Set.univ fun _ : ↥vennNet.origins ↦ Set.Icc (0 : ℝ) 1 :=
    fun _ _ ↦ by simp [vennMidpoint]; norm_num
  let α₀ (b : ↥vennNet.origins → Bool) : ℝ := if b vennOrigin0 != b vennOrigin1 then 1 / 2 else 0
  have hα₀ : α₀ ∈ simplexCombSet (hypercubeVertex (O := ↥vennNet.origins)) vennMidpoint := by
    rw [mem_simplexCombSet_iff]
    refine ⟨fun b ↦ by dsimp [α₀]; split_ifs <;> norm_num,
      by rw [sum_venn_bool]; simp [α₀, hne, hne.symm]; norm_num, funext fun ⟨v, hv⟩ ↦ ?_⟩
    rw [Finset.sum_apply, sum_venn_bool]; fin_cases v <;> simp [vennNet] at hv <;>
      simp [α₀, vennMidpoint, hypercubeVertex_apply, vennOrigin0, vennOrigin1]
  have hge : 55 ≤ paramCoverage vennDemand vennInv 3 vennMidpoint := by
    rw [paramCoverage_eq_concaveClosure]
    refine (?_ : _ = (55 : ℝ)) ▸ le_concaveClosure_of_mem _
      (fun b ↦ coverageFun vennDemand vennInv 3 (hypercubeVertex b)) hα₀
    rw [sum_venn_bool]; simp only [α₀, bne, vennTwoOrigin_coverageFun_eq, hypercubeVertex_apply,
      decide_true, ↓reduceIte, decide_eq_true_eq, hne, hne.symm]; norm_num
  obtain ⟨α, hα_mem, hα_eq⟩ := exists_attains_paramCoverage vennDemand vennInv 3 hmid
  rcases mem_simplexCombSet_iff.mp hα_mem with ⟨hα_nn, _, hα_bary⟩
  have hc0 := congrFun hα_bary vennOrigin0; have hc1 := congrFun hα_bary vennOrigin1
  rw [Finset.sum_apply, sum_venn_bool] at hc0 hc1
  simp [vennMidpoint, hypercubeVertex_apply, hne, hne.symm] at hc0 hc1
  rw [hα_eq, sum_venn_bool] at hge ⊢; have hnn := hα_nn (fun _ ↦ true)
  simp only [vennTwoOrigin_coverageFun_eq, hypercubeVertex_apply, Bool.false_eq_true, decide_true,
    ↓reduceIte, decide_eq_true_eq, hne, hne.symm] at hge ⊢; linarith

/-- Strict midpoint separation `coverageFun < paramCoverage` (`50 < 55`) on `vennNet`. -/
theorem vennCoverageFun_lt_paramCoverage_midpoint :
    coverageFun vennDemand vennInv 3 vennMidpoint <
      paramCoverage vennDemand vennInv 3 vennMidpoint := by
  rw [vennCoverageFun_midpoint, vennParamCoverage_midpoint]; norm_num

/-! ### 2. Benchmark 2: Three-Origin, Three-Destination Hub Consolidation vs Speed-Paths -/

/-- Directed-link adjacency predicate for the 7-vertex middle-mile network. -/
def isHubArc (u v : Fin 7) : Bool :=
  (decide (u.1 < 3) && (decide (3 ≤ v.1) && decide (v.1 < 6))) ||
    (decide (u.1 < 3) && (v == 6)) || ((u == 6) && (decide (3 ≤ v.1) && decide (v.1 < 6)))

/-- Directed link type between vertices `u, v : Fin 7` in the 7-vertex hub-consolidation network. -/
abbrev HubHom (u v : Fin 7) : Type := {u0 : Unit // u0 = () ∧ isHubArc u v = true}

/-- Seven-vertex middle-mile network (`{0,1,2}` origins, `{3,4,5}` destinations, `{6}` hub). -/
noncomputable def hubNet : TransportNetwork (Fin 7) HubHom :=
  { origins := {0, 1, 2}, destinations := {3, 4, 5}, hubs := {6}
    origins_disjoint_destinations := by decide, origins_disjoint_hubs := by decide
    destinations_disjoint_hubs := by decide, univ_eq_union := by decide
    truckCost := fun _ _ _ ↦ 1, truckCapacity := fun _ _ _ ↦ 1
    truckCapacity_nonneg := fun _ ↦ by norm_num
    transitTime := fun u v _ ↦ if u.1 < 3 ∧ v.1 < 6 then 5 else 6
    transitTime_nonneg := fun _ ↦ by split_ifs <;> norm_num
    maxTransitTime := 8, maxTransitTime_nonneg := by norm_num }

/-- Nine-commodity demand catalog on `hubNet` (`K = Fin 3 × Fin 3`, volume `1/3` each). -/
noncomputable def hubDemand : CommodityDemand hubNet (Fin 3 × Fin 3) :=
  { origin := fun k ↦ ⟨k.1.1, by omega⟩, dest := fun k ↦ ⟨k.2.1 + 3, by omega⟩
    origin_mem := fun ⟨i, _⟩ ↦ by fin_cases i <;> simp [hubNet]
    dest_mem := fun ⟨_, j⟩ ↦ by fin_cases j <;> simp [hubNet]
    pair_injective := fun _ _ h ↦
      have h1 := Fin.mk.inj (Prod.mk.inj h).1; have h2 := Fin.mk.inj (Prod.mk.inj h).2
      Prod.ext (Fin.ext h1) (Fin.ext (by omega))
    volume := fun _ ↦ 1 / 3, volume_nonneg := fun _ ↦ by norm_num
    PathId := fun _ ↦ Bool, pathId_fintype := fun _ ↦ inferInstance
    pathId_decidableEq := fun _ ↦ inferInstance, pathId_nonempty := fun _ ↦ ⟨true⟩
    pathWalk := fun ⟨i, j⟩ b ↦ if b then (ArrowWalk.nil (⟨i.1, by omega⟩ : Fin 7)).cons
        (⟨(), rfl, by fin_cases i <;> fin_cases j <;> rfl⟩ :
          HubHom ⟨i.1, by omega⟩ ⟨j.1 + 3, by omega⟩)
      else ((ArrowWalk.nil (⟨i.1, by omega⟩ : Fin 7)).cons
        (⟨(), rfl, by fin_cases i <;> rfl⟩ : HubHom ⟨i.1, by omega⟩ 6)).cons
        (⟨(), rfl, by fin_cases j <;> rfl⟩ : HubHom 6 ⟨j.1 + 3, by omega⟩)
    pathWalk_isPath := fun ⟨i, j⟩ b ↦ by
      rw [ArrowWalk.isPath_def]; fin_cases i <;> fin_cases j <;> cases b <;> decide
    pathWalk_injective := fun _ b₁ b₂ h ↦ by
      cases b₁ <;> cases b₂ <;> first | rfl | (have hl := congrArg ArrowWalk.length h; simp at hl) }

private abbrev hubOrigVertex (i : Fin 3) : Fin 7 := ⟨i.1, by omega⟩
private abbrev hubDestVertex (j : Fin 3) : Fin 7 := ⟨j.1 + 3, by omega⟩
private def hubDirectArc (i j : Fin 3) : HubHom (hubOrigVertex i) (hubDestVertex j) :=
  ⟨(), rfl, by fin_cases i <;> fin_cases j <;> rfl⟩
private def hubToHubArc (i : Fin 3) : HubHom (hubOrigVertex i) 6 :=
  ⟨(), rfl, by fin_cases i <;> rfl⟩
private def hubFromHubArc (j : Fin 3) : HubHom 6 (hubDestVertex j) :=
  ⟨(), rfl, by fin_cases j <;> rfl⟩

/-- First origin node `0` in `hubNet.origins` (full 10-item warehouse). -/
def hubOrigin0 : ↥hubNet.origins := ⟨0, by decide⟩
/-- Second origin node `1` in `hubNet.origins` (5-item warehouse `{0, 1, 2, 3, 4}`). -/
def hubOrigin1 : ↥hubNet.origins := ⟨1, by decide⟩
/-- Third origin node `2` in `hubNet.origins` (5-item warehouse `{5, 6, 7, 8, 9}`). -/
def hubOrigin2 : ↥hubNet.origins := ⟨2, by decide⟩
/-- Overlapping three-origin inventory on `Fin 10` (`10`, `5`, and `5` items). -/
def hubInv : OriginInventory hubNet (Fin 10) :=
  ⟨fun o ↦ if o = hubOrigin0 then Finset.univ else if o = hubOrigin1 then
    Finset.univ.filter (·.1 < 5) else Finset.univ.filter (5 ≤ ·.1)⟩

/-- Inclusion and cardinality properties of `hubInv` (`5, 5 ⊆ 10`, partitioning `Fin 10`). -/
theorem hubInv_subset_and_cards :
    hubInv.stock hubOrigin1 ⊆ hubInv.stock hubOrigin0 ∧
      hubInv.stock hubOrigin2 ⊆ hubInv.stock hubOrigin0 ∧ (hubInv.stock hubOrigin0).card = 10 ∧
      (hubInv.stock hubOrigin1).card = 5 ∧ (hubInv.stock hubOrigin2).card = 5 ∧
      hubInv.stock hubOrigin1 ∪ hubInv.stock hubOrigin2 = Finset.univ :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Routing choice assigning all `9` commodities to their direct speed-paths (`9` trucks). -/
def allDirectChoice : Fin 3 × Fin 3 → Bool := fun _ ↦ true
/-- Routing choice routing `(0, 0)` directly and consolidating the other `8` via hub `6`. -/
def sevenTruckChoice : Fin 3 × Fin 3 → Bool := fun k ↦ decide (k = (0, 0))
/-- Routing choice consolidating all `9` commodities through hub `6` (`6` trucks total). -/
def allHubChoice : Fin 3 × Fin 3 → Bool := fun _ ↦ false
/-- Routing choice connecting `hubOrigin0` via speed-paths and consolidating `hubOrigin1, 2`. -/
def origin1SpeedChoice : Fin 3 × Fin 3 → Bool := fun k ↦ decide (k.1 = 0)

/-- Binary path-selection vector induced by a Boolean routing choice `c` on `hubDemand`. -/
noncomputable def hubPathSel (c : Fin 3 × Fin 3 → Bool) : ∀ k, hubDemand.PathId k → ℝ :=
  pathSelOfChoice hubDemand c
/-- Canonical minimal integer truck deployment induced by routing choice `c` on `hubNet`. -/
noncomputable def hubTrucks (c : Fin 3 × Fin 3 → Bool) : TauCeti.Assignment HubHom ℕ :=
  minTrucksForFlow hubNet (arcFlow hubDemand (hubPathSel c))
/-- Dependent Next-Day Delivery speed variables induced by routing choice `c` on `hubDemand`. -/
noncomputable def hubSpeed (c : Fin 3 × Fin 3 → Bool) : Fin 7 → ↥hubNet.origins → ℝ :=
  speedVarOfPathSel hubDemand (hubPathSel c)
/-- Canonical vertex simplex weights induced by routing choice `c` for the MILP reformulation. -/
noncomputable def hubSimplexWeight (c : Fin 3 × Fin 3 → Bool) :
    Fin 7 → (↥hubNet.origins → Bool) → ℝ := fun d ↦ Pi.single (boolOfBinaryVec (hubSpeed c d)) 1

private lemma hubCap_pos : ∀ u v (e : HubHom u v), 0 < hubNet.truckCapacity e :=
  fun _ _ _ ↦ by simp [hubNet]
private lemma hubCost_nonneg : ∀ u v (e : HubHom u v), 0 ≤ hubNet.truckCost e :=
  fun _ _ _ ↦ by simp [hubNet]
private lemma hubPathSel_true (c : Fin 3 × Fin 3 → Bool) (k : Fin 3 × Fin 3) :
    hubPathSel c k (true : hubDemand.PathId k) = if c k then 1 else 0 := by
  classical change (if true = c k then (1 : ℝ) else 0) = _; cases c k <;> simp
private lemma hubPathSel_false (c : Fin 3 × Fin 3 → Bool) (k : Fin 3 × Fin 3) :
    hubPathSel c k (false : hubDemand.PathId k) = if c k then 0 else 1 := by
  classical change (if false = c k then (1 : ℝ) else 0) = _; cases c k <;> simp
private lemma hubChoice_isFeasibleP2 (c : Fin 3 × Fin 3 → Bool) :
    IsFeasibleP2 hubDemand (hubPathSel c) (hubTrucks c) (hubSpeed c) :=
  ⟨isBinaryPathSel_pathSelOfChoice hubDemand c,
    fun _ _ e ↦ flow_le_truckCapacity_mul_minTrucks hubNet hubCap_pos _ e,
    fun d _ o ↦ speedVarOfPathSel_binary hubDemand
      (isBinaryPathSel_pathSelOfChoice hubDemand c) d o,
    fun k ↦ speedVarOfPathSel_commodity hubDemand (hubPathSel c) k⟩
private lemma sum_hubHom_zero {u v : Fin 7} (h : isHubArc u v = false) (F : HubHom u v → ℝ) :
    (∑ e : HubHom u v, F e) = 0 := Finset.sum_eq_zero fun ⟨_, _, he⟩ _ ↦ by simp [h] at he
private lemma sum_hubHom_single {u v : Fin 7} (e₀ : HubHom u v) (F : HubHom u v → ℝ) :
    (∑ e : HubHom u v, F e) = F e₀ := by
  have hsub : Subsingleton (HubHom u v) := ⟨fun ⟨⟨⟩, _, _⟩ ⟨⟨⟩, _, _⟩ ↦ rfl⟩
  rw [show (Finset.univ : Finset (HubHom u v)) = {e₀} by ext e; simp [hsub.elim e e₀],
    sum_singleton]

private lemma hubSum_eq (F : ∀ u v : Fin 7, HubHom u v → ℝ) :
    (∑ u : Fin 7, ∑ v : Fin 7, ∑ e : HubHom u v, F u v e) =
      (∑ i : Fin 3, ∑ j : Fin 3, F _ _ (hubDirectArc i j)) +
        (∑ i : Fin 3, F _ _ (hubToHubArc i)) + (∑ j : Fin 3, F _ _ (hubFromHubArc j)) := by
  have horig : ∀ i : Fin 3, (∑ v : Fin 7, ∑ e : HubHom (hubOrigVertex i) v, F _ v e) =
      (∑ j : Fin 3, F _ _ (hubDirectArc i j)) + F _ _ (hubToHubArc i) := fun i ↦ by
    rw [Fin.sum_univ_seven, Fin.sum_univ_three, sum_hubHom_zero (by fin_cases i <;> rfl),
      sum_hubHom_zero (by fin_cases i <;> rfl), sum_hubHom_zero (by fin_cases i <;> rfl),
      show (3 : Fin 7) = hubDestVertex 0 from rfl, show (4 : Fin 7) = hubDestVertex 1 from rfl,
      show (5 : Fin 7) = hubDestVertex 2 from rfl, sum_hubHom_single (hubDirectArc i 0),
      sum_hubHom_single (hubDirectArc i 1), sum_hubHom_single (hubDirectArc i 2),
      sum_hubHom_single (hubToHubArc i)]; ring
  have hdest : ∀ u : Fin 7, 3 ≤ u.1 → u.1 < 6 → (∑ v : Fin 7, ∑ e : HubHom u v, F u v e) = 0 :=
    fun u h3 h6 ↦ Finset.sum_eq_zero fun v _ ↦
      sum_hubHom_zero (by fin_cases u <;> simp at h3 h6 <;> fin_cases v <;> rfl) _
  have hhub : (∑ v : Fin 7, ∑ e : HubHom 6 v, F 6 v e) = ∑ j : Fin 3, F _ _ (hubFromHubArc j) := by
    rw [Fin.sum_univ_seven, Fin.sum_univ_three, sum_hubHom_zero rfl, sum_hubHom_zero rfl,
      sum_hubHom_zero rfl, show (3 : Fin 7) = hubDestVertex 0 from rfl,
      show (4 : Fin 7) = hubDestVertex 1 from rfl, show (5 : Fin 7) = hubDestVertex 2 from rfl,
      sum_hubHom_single (hubFromHubArc 0), sum_hubHom_single (hubFromHubArc 1),
      sum_hubHom_single (hubFromHubArc 2), sum_hubHom_zero rfl]; ring
  rw [Fin.sum_univ_seven, show (0 : Fin 7) = hubOrigVertex 0 from rfl,
    show (1 : Fin 7) = hubOrigVertex 1 from rfl, show (2 : Fin 7) = hubOrigVertex 2 from rfl,
    horig 0, horig 1, horig 2, hdest 3 (by decide) (by decide), hdest 4 (by decide) (by decide),
    hdest 5 (by decide) (by decide), hhub]; simp only [Fin.sum_univ_three]; ring

private lemma arcFlow_hub_eq (x : ∀ k, hubDemand.PathId k → ℝ) {u v : Fin 7} (e : HubHom u v) :
    arcFlow hubDemand x e = ∑ i : Fin 3, ∑ j : Fin 3,
      ((if (⟨u, v, e⟩ : Σ a b, HubHom a b) ∈
          (hubDemand.pathWalk (i, j) (true : hubDemand.PathId (i, j))).arrows
        then (1 / 3 : ℝ) * x (i, j) (true : hubDemand.PathId (i, j)) else 0) +
      (if (⟨u, v, e⟩ : Σ a b, HubHom a b) ∈
          (hubDemand.pathWalk (i, j) (false : hubDemand.PathId (i, j))).arrows
        then (1 / 3 : ℝ) * x (i, j) (false : hubDemand.PathId (i, j)) else 0)) := by
  rw [arcFlow_eq_sum_pathsTraversing, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hsum : ∀ f : hubDemand.PathId (i, j) → ℝ,
      (∑ p, f p) = f (true : hubDemand.PathId (i, j)) + f (false : hubDemand.PathId (i, j)) :=
    Fintype.sum_bool
  rw [pathsTraversing_def, sum_filter, hsum]; rfl

private lemma ceil_hub_sum (b0 b1 b2 : Bool) :
    (Nat.ceil ((1 / 3 : ℝ) * (if b0 then 0 else 1) + 1 / 3 * (if b1 then 0 else 1) +
      1 / 3 * (if b2 then 0 else 1)) : ℝ) = ((if b0 && b1 && b2 then 0 else 1 : ℕ) : ℝ) := by
  have h1 : Nat.ceil (1 / 3 : ℝ) = 1 := by rw [Nat.ceil_eq_iff (by decide)]; norm_num
  have h2 : Nat.ceil (2 / 3 : ℝ) = 1 := by rw [Nat.ceil_eq_iff (by decide)]; norm_num
  cases b0 <;> cases b1 <;> cases b2 <;> norm_num [h1, h2]

private lemma hubTruckCost_choice_eq (c : Fin 3 × Fin 3 → Bool) :
    truckDeploymentCost hubNet (hubTrucks c) =
      (((∑ i : Fin 3, ∑ j : Fin 3, if c (i, j) then 1 else 0) +
        (∑ i : Fin 3, if c (i, 0) && c (i, 1) && c (i, 2) then 0 else 1) +
        (∑ j : Fin 3, if c (0, j) && c (1, j) && c (2, j) then 0 else 1) : ℕ) : ℝ) := by
  have h1 : Nat.ceil (1 / 3 : ℝ) = 1 := by rw [Nat.ceil_eq_iff (by decide)]; norm_num
  have htc : ∀ {u v} (e : HubHom u v), hubNet.truckCost e * (hubTrucks c e : ℝ) =
      (Nat.ceil (arcFlow hubDemand (hubPathSel c) e) : ℝ) := fun e ↦ by
    rw [hubTrucks, minTrucksForFlow_def]
    change 1 * (Nat.ceil (arcFlow hubDemand (hubPathSel c) e / 1) : ℝ) = _; rw [one_mul, div_one]
  rw [truckDeploymentCost_def, hubSum_eq]; simp_rw [htc]
  have hdir : ∀ i j : Fin 3, (Nat.ceil (arcFlow hubDemand (hubPathSel c) (hubDirectArc i j)) : ℝ) =
      ((if c (i, j) then 1 else 0 : ℕ) : ℝ) := fun i j ↦ by
    rw [show arcFlow hubDemand (hubPathSel c) (hubDirectArc i j) =
      (1 / 3 : ℝ) * hubPathSel c (i, j) (true : hubDemand.PathId (i, j)) from by
      rw [arcFlow_hub_eq]; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, hubDemand,
        hubOrigVertex, hubDestVertex, hubDirectArc],
      hubPathSel_true]; cases c (i, j) <;> norm_num [h1]
  have hto : ∀ i : Fin 3, (Nat.ceil (arcFlow hubDemand (hubPathSel c) (hubToHubArc i)) : ℝ) =
      ((if c (i, 0) && c (i, 1) && c (i, 2) then 0 else 1 : ℕ) : ℝ) := fun i ↦ by
    rw [show arcFlow hubDemand (hubPathSel c) (hubToHubArc i) =
      ∑ j : Fin 3, (1 / 3 : ℝ) * hubPathSel c (i, j) (false : hubDemand.PathId (i, j)) from by
      rw [arcFlow_hub_eq, Fin.sum_univ_three]; fin_cases i <;> simp [Fin.sum_univ_three, hubDemand,
        hubOrigVertex, hubToHubArc],
      Fin.sum_univ_three, hubPathSel_false, hubPathSel_false, hubPathSel_false, ceil_hub_sum]
  have hfrom : ∀ j : Fin 3, (Nat.ceil (arcFlow hubDemand (hubPathSel c) (hubFromHubArc j)) : ℝ) =
      ((if c (0, j) && c (1, j) && c (2, j) then 0 else 1 : ℕ) : ℝ) := fun j ↦ by
    rw [show arcFlow hubDemand (hubPathSel c) (hubFromHubArc j) =
      ∑ i : Fin 3, (1 / 3 : ℝ) * hubPathSel c (i, j) (false : hubDemand.PathId (i, j)) from by
      rw [arcFlow_hub_eq, Fin.sum_univ_three]; fin_cases j <;> simp [Fin.sum_univ_three, hubDemand,
        hubDestVertex, hubFromHubArc],
      Fin.sum_univ_three, hubPathSel_false, hubPathSel_false, hubPathSel_false, ceil_hub_sum]
  simp_rw [hdir, hto, hfrom]; push_cast; rfl

private lemma hubSpeed_eval (c : Fin 3 × Fin 3 → Bool) (i j : Fin 3) :
    hubSpeed c (hubDestVertex j) ⟨hubOrigVertex i, by fin_cases i <;> decide⟩ =
      if c (i, j) then 1 else 0 := by
  have hcomm := speedVarOfPathSel_commodity hubDemand (hubPathSel c) (i, j)
  change hubSpeed c (hubDestVertex j) ⟨hubOrigVertex i, _⟩ = _ at hcomm
  have hsw1 : pathShortWeight hubDemand (i, j) (true : hubDemand.PathId (i, j)) = 1 := by
    change shortWalkWeight hubNet (hubDemand.pathWalk (i, j) true) = 1
    rw [shortWalkWeight_eq_one_iff, isShortWalk_iff]
    fin_cases i <;> fin_cases j <;> simp [hubDemand, hubNet] <;> norm_num
  have hsw0 : pathShortWeight hubDemand (i, j) (false : hubDemand.PathId (i, j)) = 0 := by
    change shortWalkWeight hubNet (hubDemand.pathWalk (i, j) false) = 0
    rw [shortWalkWeight_eq_zero_iff, isShortWalk_iff]
    fin_cases i <;> fin_cases j <;> simp [hubDemand, hubNet] <;> norm_num
  have hsum : ∀ f : hubDemand.PathId (i, j) → ℝ,
      (∑ p, f p) = f (true : hubDemand.PathId (i, j)) + f (false : hubDemand.PathId (i, j)) :=
    Fintype.sum_bool
  rw [hcomm, hsum, hsw1, hsw0, hubPathSel_true]; simp

private lemma hubTotalCoverage_choice_eq (c : Fin 3 × Fin 3 → Bool) :
    totalCoverage hubDemand hubInv (hubSpeed c) =
      ((∑ j : Fin 3, if c (0, j) || (c (1, j) && c (2, j)) then 10
        else if c (1, j) || c (2, j) then 5 else 0 : ℕ) : ℝ) := by
  have horig : ∀ j : Fin 3, originsFor hubDemand (hubDestVertex j) = Finset.univ := fun j ↦ by
    ext ⟨v, hv⟩; rw [mem_originsFor_iff]; simp only [mem_univ, iff_true]
    fin_cases v <;> simp [hubNet] at hv
    exacts [⟨(0, j), rfl, rfl⟩, ⟨(1, j), rfl, rfl⟩, ⟨(2, j), rfl, rfl⟩]
  have h10 : ∀ b : Bool, ((if b then (1 : ℝ) else 0) = 1) ↔ b = true := fun b ↦ by cases b <;> simp
  have hdest_cov : ∀ j : Fin 3,
      coverageFun hubDemand hubInv (hubDestVertex j) (hubSpeed c (hubDestVertex j)) =
        ((if c (0, j) || (c (1, j) && c (2, j)) then 10
          else if c (1, j) || c (2, j) then 5 else 0 : ℕ) : ℝ) := fun j ↦ by
    have hzbin : ∀ o, hubSpeed c (hubDestVertex j) o = 0 ∨ hubSpeed c (hubDestVertex j) o = 1 :=
      speedVarOfPathSel_binary hubDemand (isBinaryPathSel_pathSelOfChoice hubDemand c)
        (hubDestVertex j)
    have hs0 : hubSpeed c (hubDestVertex j) hubOrigin0 = _ := hubSpeed_eval c 0 j
    have hs1 : hubSpeed c (hubDestVertex j) hubOrigin1 = _ := hubSpeed_eval c 1 j
    have hs2 : hubSpeed c (hubDestVertex j) hubOrigin2 = _ := hubSpeed_eval c 2 j
    rw [coverageFun_binary hubDemand hubInv (hubDestVertex j) hzbin, horig j,
      show (Finset.univ : Finset ↥hubNet.origins) = {hubOrigin0, hubOrigin1, hubOrigin2} by decide,
      filter_insert, filter_insert, filter_singleton, hs0, hs1, hs2, uniqueItemCount_def,
      subsetUniqueItems_def]; simp_rw [h10]
    exact congrArg Nat.cast (by cases c (0, j) <;> cases c (1, j) <;> cases c (2, j) <;> decide)
  rw [totalCoverage_def, show hubNet.destinations =
      {hubDestVertex 0, hubDestVertex 1, hubDestVertex 2} by decide, sum_insert (by decide),
    sum_insert (by decide), sum_singleton, hdest_cov 0, hdest_cov 1, hdest_cov 2,
    Fin.sum_univ_three]; push_cast; ring

/-- Direct speed-path routing (`allDirectChoice`) deploys `9` trucks and covers `30` items. -/
theorem allDirectChoice_cost_and_coverage :
    IsFeasibleP2 hubDemand (hubPathSel allDirectChoice) (hubTrucks allDirectChoice)
      (hubSpeed allDirectChoice) ∧ truckDeploymentCost hubNet (hubTrucks allDirectChoice) = 9 ∧
      totalCoverage hubDemand hubInv (hubSpeed allDirectChoice) = 30 :=
  ⟨hubChoice_isFeasibleP2 _, by rw [hubTruckCost_choice_eq]; exact_mod_cast (by decide),
    by rw [hubTotalCoverage_choice_eq]; exact_mod_cast (by decide)⟩

/-- Consolidating `8` commodities via hub `6` (`sevenTruckChoice`) deploys `7` trucks (`7 < 9`). -/
theorem sevenTruckChoice_cost :
    IsFeasibleP2 hubDemand (hubPathSel sevenTruckChoice) (hubTrucks sevenTruckChoice)
      (hubSpeed sevenTruckChoice) ∧ truckDeploymentCost hubNet (hubTrucks sevenTruckChoice) = 7 :=
  ⟨hubChoice_isFeasibleP2 _, by rw [hubTruckCost_choice_eq]; exact_mod_cast (by decide)⟩

/-- Pure hub consolidation (`allHubChoice`) deploys `6` trucks and yields `0` NDD coverage. -/
theorem allHubChoice_cost_and_coverage :
    IsFeasibleP2 hubDemand (hubPathSel allHubChoice) (hubTrucks allHubChoice)
      (hubSpeed allHubChoice) ∧ truckDeploymentCost hubNet (hubTrucks allHubChoice) = 6 ∧
      totalCoverage hubDemand hubInv (hubSpeed allHubChoice) = 0 :=
  ⟨hubChoice_isFeasibleP2 _, by rw [hubTruckCost_choice_eq]; exact_mod_cast (by decide),
    by rw [hubTotalCoverage_choice_eq]; exact_mod_cast (by decide)⟩

/-- Speed-paths from `hubOrigin0` plus hub consolidation for `hubOrigin1, 2` (`origin1SpeedChoice`)
deploys `8` trucks (`8 < 9`) while achieving full `30`-item NDD coverage. -/
theorem origin1SpeedChoice_cost_and_coverage :
    IsFeasibleP2 hubDemand (hubPathSel origin1SpeedChoice) (hubTrucks origin1SpeedChoice)
      (hubSpeed origin1SpeedChoice) ∧
      truckDeploymentCost hubNet (hubTrucks origin1SpeedChoice) = 8 ∧
      totalCoverage hubDemand hubInv (hubSpeed origin1SpeedChoice) = 30 :=
  ⟨hubChoice_isFeasibleP2 _, by rw [hubTruckCost_choice_eq]; exact_mod_cast (by decide),
    by rw [hubTotalCoverage_choice_eq]; exact_mod_cast (by decide)⟩

/-- Total Next-Day Delivery coverage on `hubNet` is at most `30` across all binary speed vectors. -/
theorem hubTotalCoverage_le_thirty {z : Fin 7 → ↥hubNet.origins → ℝ}
    (hz : ∀ d ∈ hubNet.destinations, ∀ o : ↥hubNet.origins, z d o = 0 ∨ z d o = 1) :
    totalCoverage hubDemand hubInv z ≤ 30 := by
  rw [totalCoverage_def]; have hcard : hubNet.destinations.card = 3 := by decide
  have hle : ∀ d ∈ hubNet.destinations, coverageFun hubDemand hubInv d (z d) ≤ 10 := fun d hd ↦ by
    rw [coverageFun_binary hubDemand hubInv d (hz d hd)]
    exact_mod_cast (uniqueItemCount_def hubInv _ ▸ (card_le_univ _).trans (by simp))
  exact (Finset.sum_le_sum hle).trans (by simp [hcard]; norm_num)

private lemma hubTruckCost_lower_bounds (c : Fin 3 × Fin 3 → Bool) :
    6 ≤ truckDeploymentCost hubNet (hubTrucks c) ∧
      ((∃ k, c k = true) → 7 ≤ truckDeploymentCost hubNet (hubTrucks c)) ∧
      ((∀ j : Fin 3, c (0, j) = true ∨ (c (1, j) = true ∧ c (2, j) = true)) →
        8 ≤ truckDeploymentCost hubNet (hubTrucks c)) := by
  have hbd : ∀ x y z : Bool, 3 ≤ (if x then 1 else 0) + (if y then 1 else 0) +
      (if z then 1 else 0) + 3 * (if x && y && z then 0 else 1) := by decide
  have hle2 : ∀ x y z : Bool, (if x then 1 else 0) + (if y then 1 else 0) +
      (if z then 1 else 0) ≤ 2 → (if x && y && z then 0 else 1) = 1 := by decide
  let b : Fin 3 → Fin 3 → ℕ := fun i j ↦ if c (i, j) then 1 else 0
  let rH : Fin 3 → ℕ := fun i ↦ if c (i, 0) && c (i, 1) && c (i, 2) then 0 else 1
  let cH : Fin 3 → ℕ := fun j ↦ if c (0, j) && c (1, j) && c (2, j) then 0 else 1
  let kN := ∑ i : Fin 3, ∑ j : Fin 3, b i j
  let rN := ∑ i : Fin 3, rH i; let cN := ∑ j : Fin 3, cH j
  rw [hubTruckCost_choice_eq c]
  change (6 : ℝ) ≤ ((kN + rN + cN : ℕ) : ℝ) ∧
    ((∃ k, c k = true) → (7 : ℝ) ≤ ((kN + rN + cN : ℕ) : ℝ)) ∧
    ((∀ j : Fin 3, c (0, j) = true ∨ (c (1, j) = true ∧ c (2, j) = true)) →
      (8 : ℝ) ≤ ((kN + rN + cN : ℕ) : ℝ))
  have hk_r : kN = (b 0 0 + b 0 1 + b 0 2) + (b 1 0 + b 1 1 + b 1 2) +
      (b 2 0 + b 2 1 + b 2 2) := by simp only [kN, Fin.sum_univ_three]
  have hr_eq := Fin.sum_univ_three rH; have hc_eq := Fin.sum_univ_three cH
  have : 3 ≤ b 0 0 + b 0 1 + b 0 2 + 3 * rH 0 := hbd _ _ _
  have : 3 ≤ b 1 0 + b 1 1 + b 1 2 + 3 * rH 1 := hbd _ _ _
  have : 3 ≤ b 2 0 + b 2 1 + b 2 2 + 3 * rH 2 := hbd _ _ _
  have : 3 ≤ b 0 0 + b 1 0 + b 2 0 + 3 * cH 0 := hbd _ _ _
  have : 3 ≤ b 0 1 + b 1 1 + b 2 1 + 3 * cH 1 := hbd _ _ _
  have : 3 ≤ b 0 2 + b 1 2 + b 2 2 + 3 * cH 2 := hbd _ _ _
  refine ⟨by exact_mod_cast (by omega : 6 ≤ kN + rN + cN), fun ⟨⟨i₀, j₀⟩, ht⟩ ↦ ?_, fun hf ↦ ?_⟩
  · have hb1 : b i₀ j₀ = 1 := by simp [b, ht]
    have h2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    have hpos : 1 ≤ kN := by
      fin_cases i₀ <;> fin_cases j₀ <;> simp only [Fin.zero_eta, Fin.mk_one, h2, Fin.isValue] at hb1
        <;> omega
    exact_mod_cast (by omega : 7 ≤ kN + rN + cN)
  · have hcp : ∀ j : Fin 3, 1 ≤ b 0 j + b 1 j + b 2 j := fun j ↦ by
      have hj := hf j; cases h0 : c (0, j) <;> cases h1 : c (1, j) <;> cases h2 : c (2, j) <;>
        simp [b, h0, h1, h2] at hj ⊢
    have := hcp 0; have := hcp 1; have := hcp 2
    by_cases hk4 : 4 ≤ kN
    · exact_mod_cast (by omega : 8 ≤ kN + rN + cN)
    · have : cH 0 = 1 := hle2 _ _ _ (by change b 0 0 + b 1 0 + b 2 0 ≤ 2; omega)
      have : cH 1 = 1 := hle2 _ _ _ (by change b 0 1 + b 1 1 + b 2 1 ≤ 2; omega)
      have : cH 2 = 1 := hle2 _ _ _ (by change b 0 2 + b 1 2 + b 2 2 ≤ 2; omega)
      exact_mod_cast (by omega : 8 ≤ kN + rN + cN)

private noncomputable def hubActiveChoice {x : ∀ k, hubDemand.PathId k → ℝ}
    (hx : IsBinaryPathSel hubDemand x) : Fin 3 × Fin 3 → Bool := activePath hubDemand hx
private lemma hubFeasibleP1_cost_ge_choice {x : ∀ k, hubDemand.PathId k → ℝ}
    {y : TauCeti.Assignment HubHom ℕ} (hfeas : IsFeasibleP1 hubDemand x y) :
    truckDeploymentCost hubNet (hubTrucks (hubActiveChoice hfeas.1)) ≤
      truckDeploymentCost hubNet y := by
  have hxeq : x = hubPathSel (hubActiveChoice hfeas.1) :=
    eq_pathSelOfChoice_of_isBinaryPathSel hubDemand hfeas.1
  exact Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun e _ ↦
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
      (minTrucksForFlow_le hubNet hubCap_pos (fun a b e' ↦ hxeq ▸ hfeas.2 a b e') e))
      (hubCost_nonneg u v e)
private lemma hubFeasibleP2_coverage_eq_choice {x : ∀ k, hubDemand.PathId k → ℝ}
    {y : TauCeti.Assignment HubHom ℕ} {z : Fin 7 → ↥hubNet.origins → ℝ}
    (hfeas : IsFeasibleP2 hubDemand x y z) :
    totalCoverage hubDemand hubInv (hubSpeed (hubActiveChoice hfeas.1)) =
      totalCoverage hubDemand hubInv z := by
  let c := hubActiveChoice hfeas.1
  have hxeq : x = hubPathSel c := eq_pathSelOfChoice_of_isBinaryPathSel hubDemand hfeas.1
  rw [totalCoverage_def, totalCoverage_def]
  refine Finset.sum_congr rfl fun d _ ↦
    coverageFun_congr_originsFor hubDemand hubInv d fun o ho ↦ ?_
  set k := commodityOfOrigin hubDemand d o ho
  have hspec := commodityOfOrigin_spec hubDemand d o ho
  rw [← (Subtype.ext hspec.1 : (⟨hubDemand.origin k, hubDemand.origin_mem k⟩ : ↥hubNet.origins) =
    o), ← hspec.2]
  change speedVarOfPathSel hubDemand (hubPathSel c) (hubDemand.dest k) _ = _
  rw [speedVarOfPathSel_commodity, hfeas.2.2.2 k, hxeq]

/-- At `γ = 0`, pure hub consolidation (`allHubChoice`) is globally optimal for `P₁`, `P₂`, and
the MILP reformulation, achieving optimal objective value `6`. -/
theorem allHubChoice_optimal_gamma_zero :
    IsOptimalP1 hubDemand (hubPathSel allHubChoice) (hubTrucks allHubChoice) ∧
      IsOptimalP2 hubDemand hubInv 0 (hubPathSel allHubChoice) (hubTrucks allHubChoice)
        (hubSpeed allHubChoice) ∧
      IsOptimalMILP hubDemand hubInv 0 (hubPathSel allHubChoice) (hubTrucks allHubChoice)
        (hubSpeed allHubChoice) (hubSimplexWeight allHubChoice) ∧
      optCostP1 hubDemand = 6 ∧ optValP2 hubDemand hubInv 0 = 6 ∧
      optValMILP hubDemand hubInv 0 = 6 := by
  obtain ⟨hfeasP2, hcost6, _⟩ := allHubChoice_cost_and_coverage
  have hoptP1 : IsOptimalP1 hubDemand (hubPathSel allHubChoice) (hubTrucks allHubChoice) :=
    ⟨⟨hfeasP2.1, hfeasP2.2.1⟩, fun _ _ hfeas' ↦ hcost6.symm ▸
      (hubTruckCost_lower_bounds (hubActiveChoice hfeas'.1)).1.trans
        (hubFeasibleP1_cost_ge_choice hfeas')⟩
  have hoptP2 := (isOptimalP2_zero_iff hubDemand hubInv _ _ _).mpr ⟨hfeasP2, hoptP1⟩
  have hoptMILP := (isOptimalMILP_iff hubDemand hubInv 0 _ _ _ _).mpr ⟨hoptP2, fun _ _ ↦ rfl⟩
  have hvalP1 : optCostP1 hubDemand = 6 := by
    rw [optCostP1_def]; exact IsLeast.csInf_eq ⟨⟨_, _, hoptP1.1, hcost6⟩,
      by rintro _ ⟨x', y', hf, rfl⟩; exact hcost6 ▸ hoptP1.2 x' y' hf⟩
  have hvalP2 : optValP2 hubDemand hubInv 0 = 6 := by rw [optValP2_zero_eq_optCostP1, hvalP1]
  exact ⟨hoptP1, hoptP2, hoptMILP, hvalP1, hvalP2, by rw [optValMILP_eq_optValP2, hvalP2]⟩

/-- At `γ = 1`, `origin1SpeedChoice` (`8` trucks, `30` covered items) is globally optimal for both
`P₂` and the MILP reformulation, achieving optimal objective value `-22`. -/
theorem origin1SpeedChoice_optimal_gamma_one :
    IsOptimalP2 hubDemand hubInv 1 (hubPathSel origin1SpeedChoice) (hubTrucks origin1SpeedChoice)
        (hubSpeed origin1SpeedChoice) ∧
      IsOptimalMILP hubDemand hubInv 1 (hubPathSel origin1SpeedChoice)
        (hubTrucks origin1SpeedChoice) (hubSpeed origin1SpeedChoice)
        (hubSimplexWeight origin1SpeedChoice) ∧
      optValP2 hubDemand hubInv 1 = -22 ∧ optValMILP hubDemand hubInv 1 = -22 := by
  obtain ⟨hfeas₀, hcost8, hcov30⟩ := origin1SpeedChoice_cost_and_coverage
  have hobj₀ : objP2 hubDemand hubInv 1 (hubTrucks origin1SpeedChoice)
      (hubSpeed origin1SpeedChoice) = -22 := by rw [objP2_def, hcost8, hcov30]; norm_num
  have hoptP2 : IsOptimalP2 hubDemand hubInv 1 (hubPathSel origin1SpeedChoice)
      (hubTrucks origin1SpeedChoice) (hubSpeed origin1SpeedChoice) := by
    refine ⟨hfeas₀, fun x' y' z' hfeas' ↦ ?_⟩
    rw [hobj₀, objP2_def, one_mul, ← hubFeasibleP2_coverage_eq_choice hfeas']
    let c := hubActiveChoice hfeas'.1
    have hcost_ge : truckDeploymentCost hubNet (hubTrucks c) ≤ truckDeploymentCost hubNet y' :=
      hubFeasibleP1_cost_ge_choice ⟨hfeas'.1, hfeas'.2.1⟩
    by_cases hfull : ∀ j : Fin 3, c (0, j) = true ∨ (c (1, j) = true ∧ c (2, j) = true)
    · have hc8 := (hubTruckCost_lower_bounds c).2.2 hfull
      have hcov_le : totalCoverage hubDemand hubInv (hubSpeed c) ≤ 30 :=
        hubTotalCoverage_le_thirty fun d _ o ↦
          speedVarOfPathSel_binary hubDemand (isBinaryPathSel_pathSelOfChoice hubDemand c) d o
      linarith
    · push Not at hfull; obtain ⟨j₀, hj₀⟩ := hfull; have hc6 := (hubTruckCost_lower_bounds c).1
      have hcov25 : totalCoverage hubDemand hubInv (hubSpeed c) ≤ 25 := by
        rw [hubTotalCoverage_choice_eq]; simp only [Fin.sum_univ_three]
        have h10 : ∀ j : Fin 3, (if c (0, j) || (c (1, j) && c (2, j)) then 10
            else if c (1, j) || c (2, j) then 5 else 0) ≤ 10 := fun _ ↦ by split_ifs <;> decide
        have h5 : (if c (0, j₀) || (c (1, j₀) && c (2, j₀)) then 10
            else if c (1, j₀) || c (2, j₀) then 5 else 0) ≤ 5 := by
          cases h0 : c (0, j₀) <;> cases h1 : c (1, j₀) <;> cases h2 : c (2, j₀) <;>
            simp [h0, h1, h2] at hj₀ ⊢
        have hfin2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
        have := h10 0; have := h10 1; have := h10 2
        fin_cases j₀ <;> simp only [Fin.zero_eta, Fin.mk_one, hfin2, Fin.isValue] at h5 <;>
          exact_mod_cast (by omega)
      linarith
  have hoptMILP := (isOptimalMILP_iff hubDemand hubInv 1 _ _ _ _).mpr ⟨hoptP2, fun _ _ ↦ rfl⟩
  have hvalP2 : optValP2 hubDemand hubInv 1 = -22 := by
    rw [optValP2_def]; exact IsLeast.csInf_eq ⟨⟨_, _, _, hoptP2.1, hobj₀⟩,
      by rintro _ ⟨x', y', z', hf, rfl⟩; exact hobj₀ ▸ hoptP2.2 x' y' z' hf⟩
  exact ⟨hoptP2, hoptMILP, hvalP2, by rw [optValMILP_eq_optValP2, hvalP2]⟩

/-- Joint non-vacuity and strict `γ`-shift at `γ = 1`: `P₂` attains an optimal solution, and every
optimal solution at `γ = 1` achieves `0 < totalCoverage` and `6 < truckDeploymentCost`. -/
theorem hubOptimalP2_gamma_one_strict_tradeoff :
    (∃ x y z, IsOptimalP2 hubDemand hubInv 1 x y z) ∧
      ∀ x y z, IsOptimalP2 hubDemand hubInv 1 x y z →
        0 < totalCoverage hubDemand hubInv z ∧ 6 < truckDeploymentCost hubNet y := by
  refine ⟨exists_isOptimalP2 hubDemand hubInv 1 hubCost_nonneg hubCap_pos, fun x y z hopt ↦ ?_⟩
  obtain ⟨hopt₁, _, _, _⟩ := origin1SpeedChoice_optimal_gamma_one
  obtain ⟨_, hcost8, hcov30⟩ := origin1SpeedChoice_cost_and_coverage
  have hle := hopt.2 _ _ _ hopt₁.1; rw [objP2_def, objP2_def, hcost8, hcov30] at hle
  let c := hubActiveChoice hopt.1.1
  have hcost_ge : truckDeploymentCost hubNet (hubTrucks c) ≤ truckDeploymentCost hubNet y :=
    hubFeasibleP1_cost_ge_choice ⟨hopt.1.1, hopt.1.2.1⟩
  have hcov_eq : totalCoverage hubDemand hubInv (hubSpeed c) = totalCoverage hubDemand hubInv z :=
    hubFeasibleP2_coverage_eq_choice hopt.1
  have hc6 := (hubTruckCost_lower_bounds c).1
  have hcov_pos : 0 < totalCoverage hubDemand hubInv z := by linarith
  have hex_true : ∃ k, c k = true := by
    by_contra hno; push Not at hno
    have hc_eq : c = allHubChoice := funext fun k ↦ Bool.eq_false_iff.mpr (hno k)
    rw [← hcov_eq, hc_eq, allHubChoice_cost_and_coverage.2.2] at hcov_pos; linarith
  have hc7 := (hubTruckCost_lower_bounds c).2.1 hex_true
  exact ⟨hcov_pos, by linarith⟩

end Papers.arxiv_2506_20216
