module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyang Zhao, Mingyu Xiao, "An Improved
   Approximation Algorithm for the Capacitated Arc Routing Problem", arXiv:2508.05471,
   https://arxiv.org/abs/2508.05471. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_05471.JITP
public import Papers.arxiv_2508_05471.Matching
public import Papers.arxiv_2508_05471.SpanningTree
import CslibFrontier.Algorithms.Lean.Euler.Circuit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Rural Postman Problem Tours, Algorithm 1, and Cost Bounds (Lemmas 3, 4, and 8)

This module constructs the two Rural Postman Problem (RPP) tours `H₁` and `H₂`, defines
Algorithm 1, and proves Lemmas 3, 4, and 8
of Jingyang Zhao and Mingyu Xiao, *An Improved Approximation Algorithm for the Capacitated Arc
Routing Problem* (`arXiv:2508.05471`).

Both parametric variants (accepting any minimum-cost perfect matching subroutine `M*`, `M`) and
unconditional instantiations via `minPerfectMatchingReal` are provided, mirroring the pattern of
`CslibFrontier.Algorithms.Lean.TSP.Christofides`.

## Main definitions

* `Papers.arxiv_2508_05471.CARPInstance.oddVertsMST`: odd-degree vertices of the constrained MST
  `T*`.
* `Papers.arxiv_2508_05471.CARPInstance.rppTourH1With`, `rppTourH1`: the `3/2`-approximate RPP
  tour `H₁` built from `T*`, a minimum-cost matching `M*` on odd-degree vertices of `T*`,
  Hierholzer's Euler circuit, and `E*`-preserving shortcutting.
* `Papers.arxiv_2508_05471.CARPInstance.rppTourH2With`, `rppTourH2`: the second RPP tour `H₂`
  built from `E*`, a minimum-cost matching `M` on `G[V]`, a doubled minimum connecting edge set `F`,
  Hierholzer's Euler circuit, and `E*`-preserving shortcutting.
* `CARPInstance.carpAlgorithmWith`, `carpAlgorithm`: **Algorithm 1**, applying JITP to the
  shorter of `H₁` and `H₂`.

## Main results

* `CARPInstance.rppTourH1With_isRPPTour`, `CARPInstance.rppTourH2With_isRPPTour`: feasibility of
  `H₁` and `H₂`.
* `CARPInstance.walkCost_rppTourH1With_le_mst_add_half_rpp`, `CARPInstance.walkCost_rppTourH1_le`:
  **Lemma 3**, `c(H₁) ≤ MST + (1/2) c(H*) ≤ MST + (1/2) OPT`.
* `CARPInstance.customersCost_add_matchingCost_le_opt`,
  `CARPInstance.totalWeight_connectEdges_le`, `CARPInstance.walkCost_rppTourH2_le`:
  **Lemma 4**, `c(H₂) ≤ OPT + 2 MST - 2 c(E*)`.
* `CARPInstance.walkCost_rppTourH1With_le_rpp2_bound`, `CARPInstance.walkCost_rppTourH1_le_rpp2`:
  **Lemma 8**, `c(H₁) ≤ OPT + 2 MST - 2 c(E*)`.
* `CARPInstance.carpAlgorithm_isValid`, `CARPInstance.solCost_carpAlgorithm_le`: feasibility and
  JITP cost bound of Algorithm 1.
-/

public section

namespace Papers.arxiv_2508_05471

open Cslib.Algorithms.Lean.Euler Cslib.Algorithms.Lean.Kruskal
  Cslib.Algorithms.Lean.VertexCover Cslib.DataStructure.DisjointSet

namespace CARPInstance

variable {V : Type*} [Fintype V] [DecidableEq V] (I : CARPInstance V)

/-! ### Auxiliary vertex lists and edge conversions -/

/-- Restricted cost function on `V` induced by `I.cost` on `Option V`. -/
def costV (u v : V) : ℝ :=
  I.cost (some u) (some v)

/-- Nonnegativity of `I.costV`. -/
theorem costV_nonneg (u v : V) : 0 ≤ I.costV u v :=
  I.cost_nonneg (some u) (some v)

/-- Symmetry of `I.costV`. -/
theorem costV_symm (u v : V) : I.costV u v = I.costV v u :=
  I.cost_symm (some u) (some v)

/-- Duplicate-free enumeration of all vertices in `V ∪ {v₀}`. -/
noncomputable def allVertsOpt : List (Option V) :=
  (List.finRange (Fintype.card (Option V))).map I.vEquiv.symm

/-- `I.allVertsOpt` has no duplicates. -/
theorem nodup_allVertsOpt : I.allVertsOpt.Nodup :=
  (List.nodup_finRange _).map I.vEquiv.symm.injective

/-- Every vertex of `Option V` belongs to `I.allVertsOpt`. -/
theorem mem_allVertsOpt (x : Option V) : x ∈ I.allVertsOpt :=
  List.mem_map.mpr ⟨I.vEquiv x, List.mem_finRange _, I.vEquiv.symm_apply_apply x⟩

/-- Duplicate-free enumeration of all customer vertices `V`. -/
noncomputable def allVertsV (_ : CARPInstance V) : List V :=
  (Finset.univ : Finset V).toList

/-- `I.allVertsV` has no duplicates. -/
theorem nodup_allVertsV : I.allVertsV.Nodup :=
  Finset.nodup_toList _

/-- Every vertex of `V` belongs to `I.allVertsV`. -/
theorem mem_allVertsV (v : V) : v ∈ I.allVertsV :=
  Finset.mem_toList.mpr (Finset.mem_univ v)

/-- `I.allVertsV` has even length (`|V| = 2 |E*|`). -/
theorem even_length_allVertsV : Even I.allVertsV.length := by
  refine ⟨I.customers.card, ?_⟩
  rw [allVertsV, Finset.length_toList, Finset.card_univ, I.card_eq_two_mul_customers]
  omega

/-- Convert a `WeightedEdge` on `Fin (card (Option V))` into an edge on `Option V`. -/
noncomputable def toOptEdge (e : WeightedEdge (Fintype.card (Option V)) ℝ) : Option V × Option V :=
  (I.vEquiv.symm e.u, I.vEquiv.symm e.v)

/-- If every weighted edge `e ∈ L` has `e.weight = I.wFin e.sym2`, then mapping `toOptEdge`
preserves total cost. -/
theorem matchingCost_map_toOptEdge {L : List (WeightedEdge (Fintype.card (Option V)) ℝ)}
    (hw : ∀ e ∈ L, e.weight = I.wFin e.sym2) :
    matchingCost I.cost (L.map I.toOptEdge) = totalWeight L := by
  induction L with
  | nil => simp [totalWeight]
  | cons e rest ih =>
    rw [List.map_cons, matchingCost_cons, totalWeight, List.map_cons, List.sum_cons,
      ← totalWeight, ih (fun f hf => hw f (List.mem_cons_of_mem _ hf))]
    have he : e.weight = I.wFin e.sym2 := hw e List.mem_cons_self
    have hcost : I.cost (I.toOptEdge e).1 (I.toOptEdge e).2 = e.weight := by
      rw [he, toOptEdge, WeightedEdge.sym2_eq, I.wFin_mk]
    rw [hcost]

/-- Edge list of customer edges `E*` in `Option V × Option V`. -/
noncomputable def customerEdgeList : List (Option V × Option V) :=
  I.customerWeightedEdges.map I.toOptEdge

/-- Edge list of the constrained MST `T* = E* ++ E'` in `Option V × Option V`. -/
noncomputable def mstEdgeList : List (Option V × Option V) :=
  I.mstAllEdges.map I.toOptEdge

/-- Edge list of the extra MST edges `E'` in `Option V × Option V`. -/
noncomputable def mstExtraEdgeList : List (Option V × Option V) :=
  I.mstExtraEdges.map I.toOptEdge

/-- `I.mstEdgeList` is `I.customerEdgeList ++ I.mstExtraEdgeList`. -/
theorem mstEdgeList_eq_append :
    I.mstEdgeList = I.customerEdgeList ++ I.mstExtraEdgeList := by
  rw [mstEdgeList, I.mstAllEdges_eq, List.map_append, customerEdgeList, mstExtraEdgeList]

/-- Cost of `I.customerEdgeList` equals `I.customersCost I.customers`. -/
theorem matchingCost_customerEdgeList :
    matchingCost I.cost I.customerEdgeList = I.customersCost I.customers := by
  rw [customerEdgeList,
    I.matchingCost_map_toOptEdge (fun _ h => I.customerWeightedEdges_weight h),
    I.totalWeight_customerWeightedEdges]

/-- Cost of `I.mstEdgeList` equals `I.mstCost`. -/
theorem matchingCost_mstEdgeList : matchingCost I.cost I.mstEdgeList = I.mstCost := by
  rw [mstEdgeList,
    I.matchingCost_map_toOptEdge (fun _ h => I.mstAllEdges_weight h),
    I.totalWeight_mstAllEdges_eq_mstCost]

/-- Cost of `I.mstExtraEdgeList` equals `I.mstCost - I.customersCost I.customers`. -/
theorem matchingCost_mstExtraEdgeList :
    matchingCost I.cost I.mstExtraEdgeList = I.mstCost - I.customersCost I.customers := by
  rw [mstExtraEdgeList,
    I.matchingCost_map_toOptEdge (fun _ h => I.mstExtraEdges_weight h),
    I.totalWeight_mstExtraEdges_eq]

/-- Every customer edge `e ∈ I.customers` appears in `I.customerEdgeList.map undirected`. -/
theorem mem_map_undirected_customerEdgeList {e : Sym2 V} (he : e ∈ I.customers) :
    e.map some ∈ I.customerEdgeList.map undirected := by
  have hmem := I.mem_map_sym2_customerWeightedEdges.mpr ⟨e, he, rfl⟩
  obtain ⟨we, hwe, hsym⟩ := List.mem_map.mp hmem
  refine List.mem_map.mpr ⟨I.toOptEdge we, List.mem_map.mpr ⟨we, hwe, rfl⟩, ?_⟩
  have h1 : undirected (I.toOptEdge we) = we.sym2.map I.vEquiv.symm := by
    rw [toOptEdge, undirected, WeightedEdge.sym2_eq]
    rfl
  rw [h1, hsym, Sym2.map_map]
  simp

/-- Degree of the depot `none` in `I.customerEdgeList` is `0`. -/
theorem degree_customerEdgeList_none : degree I.customerEdgeList none = 0 := by
  have hzero : ∀ e ∈ I.customerEdgeList, ends none e = 0 := by
    intro e he
    obtain ⟨we, hwe, rfl⟩ := List.mem_map.mp he
    rw [I.customerWeightedEdges_eq] at hwe
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hwe
    simp only [toOptEdge, Equiv.symm_apply_apply, ends]
    simp
  rw [degree]
  exact List.sum_eq_zero fun r hr => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
    exact hzero e he

/-- Degree of every customer vertex `some v` in `I.customerEdgeList` is `1`. -/
theorem degree_customerEdgeList_some (v : V) : degree I.customerEdgeList (some v) = 1 := by
  have hmap : I.customerEdgeList.map (ends (some v)) =
      I.customers.toList.map fun c => if v ∈ c then 1 else 0 := by
    rw [customerEdgeList, I.customerWeightedEdges_eq, List.map_map, List.map_map]
    refine List.map_congr_left fun c hc => ?_
    have hc' : c ∈ I.customers := Finset.mem_toList.mp hc
    have hloopless : c.out.1 ≠ c.out.2 := by
      intro heq
      have hout : s(c.out.1, c.out.2) = c := Quot.out_eq c
      exact I.customers_loopless c hc' (by rw [← hout, heq]; exact Sym2.mk_isDiag_iff.mpr rfl)
    have hout : s(c.out.1, c.out.2) = c := Quot.out_eq c
    simp only [Function.comp_apply, toOptEdge, Equiv.symm_apply_apply, ends, Option.some.injEq]
    have hmem_iff : v ∈ c ↔ v = c.out.1 ∨ v = c.out.2 := by
      conv_lhs => rw [← hout]
      exact Sym2.mem_iff
    by_cases h1 : v = c.out.1
    · have h2 : v ≠ c.out.2 := fun h => hloopless (h1.symm.trans h)
      have hv : v ∈ c := hmem_iff.mpr (Or.inl h1)
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left hv]
    · by_cases h2 : v = c.out.2
      · have hv : v ∈ c := hmem_iff.mpr (Or.inr h2)
        rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left hv]
      · have hv : v ∉ c := fun h => (hmem_iff.mp h).elim h1 h2
        rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right hv]
  rw [degree, hmap]
  have hnod : I.customers.toList.Nodup := Finset.nodup_toList I.customers
  have hsum_eq : ∀ L : List (Sym2 V), L.Nodup →
      (L.map fun c => if v ∈ c then (1 : ℕ) else 0).sum =
        ∑ c ∈ L.toFinset, if v ∈ c then (1 : ℕ) else 0 := by
    intro L hL
    induction L with
    | nil => simp
    | cons a rest ih =>
      rw [List.nodup_cons] at hL
      rw [List.map_cons, List.sum_cons, List.toFinset_cons,
        Finset.sum_insert (by simpa [List.mem_toFinset] using hL.1), ih hL.2]
  rw [hsum_eq _ hnod]
  have htf : I.customers.toList.toFinset = I.customers := by ext x; simp
  rw [htf, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul, mul_one]
  have hfilt : I.customers.filter (fun c => v ∈ c) = {I.customerEdge v} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_singleton]
    exact ⟨fun ⟨hc, hv⟩ => I.eq_customerEdge_of_mem hc hv,
      fun h => h ▸ ⟨I.customerEdge_mem v, I.mem_customerEdge v⟩⟩
  rw [hfilt, Finset.card_singleton]

/-- Lift a matching on `V` to `Option V`. -/
def liftMatching {α : Type*} (M : List (α × α)) : List (Option α × Option α) :=
  M.map fun e => (some e.1, some e.2)

/-- Cost of a lifted matching equals its cost under `I.costV`. -/
theorem matchingCost_liftMatching (M : List (V × V)) :
    matchingCost I.cost (liftMatching M) = matchingCost I.costV M := by
  rw [liftMatching, matchingCost_eq_sum, List.map_map, matchingCost_eq_sum]
  rfl

/-- Endpoints of a lifted matching are the lifted endpoints. -/
theorem endpoints_liftMatching {α : Type*} (M : List (α × α)) :
    endpoints (liftMatching M) = (endpoints M).map some := by
  induction M with
  | nil => rfl
  | cons e rest ih =>
    rw [liftMatching, List.map_cons, endpoints, ← liftMatching, ih]
    rfl

/-- For any perfect matching `M` on `I.allVertsV`, every `x : Option V` has the same degree in
`liftMatching M` as in `I.customerEdgeList` (`0` at `none`, `1` at `some v`). -/
theorem degree_liftMatching_eq_customerEdgeList {M : List (V × V)}
    (hM : (endpoints M).Perm I.allVertsV) (x : Option V) :
    degree (liftMatching M) x = degree I.customerEdgeList x := by
  rw [degree_eq_count_endpoints, endpoints_liftMatching]
  have hperm : ((endpoints M).map some).Perm (I.allVertsV.map some) := hM.map some
  rw [@List.Perm.count_eq _ instBEqOfDecidableEq _ _ hperm x]
  cases x with
  | none =>
    rw [I.degree_customerEdgeList_none, @List.count_eq_zero _ instBEqOfDecidableEq _]
    simp
  | some v =>
    rw [I.degree_customerEdgeList_some v,
      @List.Nodup.count _ instBEqOfDecidableEq _ _ _
        (I.nodup_allVertsV.map (Option.some_injective V)),
      ite_eq_left (List.mem_map.mpr ⟨v, I.mem_allVertsV v, rfl⟩)]

/-- Connectivity transport: if `edgePartition L` has `1` component, then every two vertices of
`Option V` are connected by `EqvGen` along `L.map I.toOptEdge`. -/
theorem eqvGen_map_toOptEdge_of_numComponents_one
    {L : List (WeightedEdge (Fintype.card (Option V)) ℝ)}
    (h1 : (edgePartition L).numComponents = 1) (x y : Option V) :
    Relation.EqvGen (fun a b => (a, b) ∈ L.map I.toOptEdge) x y := by
  have hrel : (edgePartition L).rel (I.vEquiv x) (I.vEquiv y) = true :=
    Partition.classOf_eq_iff.mp (Finset.card_le_one_iff.mp h1.le
      ((edgePartition L).classOf_mem_components _) ((edgePartition L).classOf_mem_components _))
  rw [rel_edgePartition_iff_eqvGen] at hrel
  have hmap : ∀ a b : Fin (Fintype.card (Option V)),
      Relation.EqvGen (fun u v => ∃ e ∈ L, u = e.u ∧ v = e.v) a b →
      Relation.EqvGen (fun u v => (u, v) ∈ L.map I.toOptEdge)
        (I.vEquiv.symm a) (I.vEquiv.symm b) := by
    intro a b hab
    induction hab with
    | rel u v huv =>
      obtain ⟨e, he, rfl, rfl⟩ := huv
      exact Relation.EqvGen.rel _ _ (List.mem_map.mpr ⟨e, he, rfl⟩)
    | refl u => exact Relation.EqvGen.refl _
    | symm u v _ ih => exact Relation.EqvGen.symm _ _ ih
    | trans u v w _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  have hres := hmap (I.vEquiv x) (I.vEquiv y) hrel
  simpa only [Equiv.symm_apply_apply] using hres

/-! ### Tour `H₁` and Lemma 3 -/

/-- Odd-degree vertices of the constrained MST `T*` (in `Option V`). -/
noncomputable def oddVertsMST : List (Option V) :=
  I.allVertsOpt.filter fun x => Odd (degree I.mstEdgeList x)

/-- `I.oddVertsMST` has no duplicates. -/
theorem nodup_oddVertsMST : I.oddVertsMST.Nodup :=
  I.nodup_allVertsOpt.filter _

/-- Membership characterization for `I.oddVertsMST`. -/
theorem mem_oddVertsMST {x : Option V} :
    x ∈ I.oddVertsMST ↔ Odd (degree I.mstEdgeList x) := by
  simp [oddVertsMST, I.mem_allVertsOpt]

/-- Handshake lemma: `I.oddVertsMST` has even length. -/
theorem even_length_oddVertsMST : Even I.oddVertsMST.length :=
  even_length_filter_odd_degree I.nodup_allVertsOpt fun _ _ =>
    ⟨I.mem_allVertsOpt _, I.mem_allVertsOpt _⟩

/-- Parametric `3/2`-approximate RPP tour `H₁` given any perfect matching `Mstar` on the odd-degree
vertices of `T*`: form the Eulerian multigraph `T* ∪ M*`, take Hierholzer's Euler circuit from
`v₀`, and shortcut it preserving all customer edges `E*`. -/
noncomputable def rppTourH1With (Mstar : List (Option V × Option V)) : List (Option V) :=
  tourOfPairs (shortcutTourPairs I.customers (eulerCircuit (I.mstEdgeList ++ Mstar) none))

/-- Default instantiation of `H₁` using `minPerfectMatchingReal` on `I.oddVertsMST`. -/
noncomputable def rppTourH1 : List (Option V) :=
  I.rppTourH1With (minPerfectMatchingReal I.cost I.oddVertsMST.length I.oddVertsMST)

/-- Helper: `eulerCircuit (I.mstEdgeList ++ Mstar) none` is an Euler circuit whenever `Mstar` is a
perfect matching on `I.oddVertsMST`. -/
private theorem isEulerCircuit_H1 {Mstar : List (Option V × Option V)}
    (hM : (endpoints Mstar).Perm I.oddVertsMST) :
    IsEulerCircuit (I.mstEdgeList ++ Mstar) none (eulerCircuit (I.mstEdgeList ++ Mstar) none) := by
  refine isEulerCircuit_eulerCircuit (fun x => ?_) (fun e _ => ?_)
  · rw [degree_append, degree_eq_count_endpoints Mstar,
      @List.Perm.count_eq _ instBEqOfDecidableEq _ _ hM x,
      @List.Nodup.count _ instBEqOfDecidableEq _ _ _ I.nodup_oddVertsMST]
    by_cases h : Odd (degree I.mstEdgeList x)
    · rw [ite_eq_left (I.mem_oddVertsMST.mpr h)]
      exact h.add_one
    · rw [ite_eq_right (mt I.mem_oddVertsMST.mp h), Nat.add_zero]
      exact Nat.not_odd_iff_even.mp h
  · exact Relation.EqvGen.mono (fun _ _ hab => List.mem_append_left _ hab) _ _
      (I.eqvGen_map_toOptEdge_of_numComponents_one I.mstAllEdges_numComponents e.1 none)

/-- `I.rppTourH1With Mstar` is a valid RPP tour for any perfect matching `Mstar` on `oddVertsMST`.
-/
theorem rppTourH1With_isRPPTour {Mstar : List (Option V × Option V)}
    (hM : (endpoints Mstar).Perm I.oddVertsMST) :
    I.IsRPPTour (I.rppTourH1With Mstar) := by
  have heul := I.isEulerCircuit_H1 hM
  set w := eulerCircuit (I.mstEdgeList ++ Mstar) none
  refine ⟨isTour_tourOfPairs _, fun e he => ?_⟩
  rw [rppTourH1With, I.tourCustomers_shortcutTourPairs (Finset.Subset.refl I.customers) w,
    Finset.mem_inter]
  refine ⟨he, ?_⟩
  have hmem_e : e.map some ∈ (I.mstEdgeList ++ Mstar).map undirected := by
    rw [mstEdgeList_eq_append, List.append_assoc, List.map_append]
    exact List.mem_append_left _ (I.mem_map_undirected_customerEdgeList he)
  have hmem_w : e.map some ∈ w.consecutivePairs.map undirected := heul.perm.symm.subset hmem_e
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem_w
  exact I.mem_tourCustomers_iff.mpr ⟨he, p, hp, hpe⟩

/-- `I.rppTourH1` is a valid RPP tour. -/
theorem rppTourH1_isRPPTour : I.IsRPPTour I.rppTourH1 :=
  I.rppTourH1With_isRPPTour
    (minPerfectMatchingReal_spec I.cost_symm I.even_length_oddVertsMST).endpoints_perm

/-- Cost bound of `H₁` in terms of `MST` and `c(M*)`: `c(H₁) ≤ MST + c(M*)`. -/
theorem walkCost_rppTourH1With_le_mst_add_matching {Mstar : List (Option V × Option V)}
    (hM : (endpoints Mstar).Perm I.oddVertsMST) :
    walkCost I.cost (I.rppTourH1With Mstar) ≤ I.mstCost + matchingCost I.cost Mstar := by
  have heul := I.isEulerCircuit_H1 hM
  set w := eulerCircuit (I.mstEdgeList ++ Mstar) none
  have hw_tour : IsTour w := ⟨heul.head, heul.getLast⟩
  have h1 := I.walkCost_shortcutTourPairs_le (E' := I.customers) hw_tour
  have h2 : walkCost I.cost w = matchingCost I.cost (I.mstEdgeList ++ Mstar) := by
    rw [walkCost_eq_sum, matchingCost_eq_sum]
    exact sum_map_consecutivePairs_eq I.cost_symm heul
  rw [matchingCost_append, I.matchingCost_mstEdgeList] at h2
  rw [rppTourH1With]
  linarith

/-- Christofides bound on `M*`: twice the cost of any minimum-cost perfect matching on
`oddVertsMST` is at most the optimal RPP tour cost `c(H*)`. -/
theorem two_mul_matchingCost_oddVertsMST_le_optRPPCost {Mstar : List (Option V × Option V)}
    (hM : IsMinPerfectMatchingOn I.cost I.oddVertsMST Mstar) :
    2 * matchingCost I.cost Mstar ≤ I.optRPPCost := by
  obtain ⟨seq, hseq, hopt⟩ := I.exists_optimal_canonical_rpp
  let q : List (Option V) := none :: seq.flatMap fun p => [some p.1, some p.2]
  have hq_head : q.head? = some none := rfl
  have hq_nodup : q.Nodup := by
    rw [List.nodup_cons]
    refine ⟨by simp [List.mem_flatMap], ?_⟩
    have hmap : ∀ L : List (V × V), L.flatMap (fun p => [some p.1, some p.2]) =
        (L.flatMap fun p => [p.1, p.2]).map some := by
      intro L
      induction L with
      | nil => rfl
      | cons p rest ih => simp [List.flatMap_cons, ih]
    rw [hmap seq]
    exact hseq.canonical.nodup_vertices.map (Option.some_injective V)
  have hOq : ∀ x ∈ I.oddVertsMST, x ∈ q := by
    intro x _
    cases x with
    | none => exact List.mem_cons_self
    | some v =>
      have hcov := hseq.covers (I.customerEdge v) (I.customerEdge_mem v)
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hcov
      have hv : v ∈ s(p.1, p.2) := hpe.symm ▸ I.mem_customerEdge v
      refine List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨p, hp, ?_⟩)
      rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
  have hbound := two_mul_matchingCost_le_walkCost I.cost_nonneg I.cost_triangle
    I.nodup_oddVertsMST hM hq_head hq_nodup hOq
  have htp : q ++ [none] = tourOfPairs seq := rfl
  rw [htp, hopt] at hbound
  exact hbound

/-- **Lemma 3 — RPP form**: for any minimum-cost perfect matching `M*` on the
odd-degree vertices of `T*`, `c(H₁) ≤ MST + (1/2) c(H*)`. -/
theorem walkCost_rppTourH1With_le_mst_add_half_rpp {Mstar : List (Option V × Option V)}
    (hM : IsMinPerfectMatchingOn I.cost I.oddVertsMST Mstar) :
    walkCost I.cost (I.rppTourH1With Mstar) ≤ I.mstCost + (1 / 2 : ℝ) * I.optRPPCost := by
  have h1 := I.walkCost_rppTourH1With_le_mst_add_matching hM.endpoints_perm
  have h2 := I.two_mul_matchingCost_oddVertsMST_le_optRPPCost hM
  linarith

/-- **Lemma 3 — CARP form (parametric)**:
`c(H₁) ≤ MST + (1/2) OPT`. -/
theorem walkCost_rppTourH1With_le {Mstar : List (Option V × Option V)}
    (hM : IsMinPerfectMatchingOn I.cost I.oddVertsMST Mstar) :
    walkCost I.cost (I.rppTourH1With Mstar) ≤ I.mstCost + (1 / 2 : ℝ) * I.optCARPCost := by
  have h1 := I.walkCost_rppTourH1With_le_mst_add_half_rpp hM
  have h2 := I.optRPPCost_le_optCARPCost
  linarith

/-- **Lemma 3**: `c(H₁) ≤ MST + (1/2) OPT` for the default tour `I.rppTourH1`. -/
theorem walkCost_rppTourH1_le :
    walkCost I.cost I.rppTourH1 ≤ I.mstCost + (1 / 2 : ℝ) * I.optCARPCost :=
  I.walkCost_rppTourH1With_le (minPerfectMatchingReal_spec I.cost_symm I.even_length_oddVertsMST)

/-! ### Tour `H₂` and Lemma 4 -/

/-- Weighted edges on `Fin (card (Option V))` representing a lifted matching `M` on `V`. -/
noncomputable def matchingWeightedEdges (M : List (V × V)) :
    List (WeightedEdge (Fintype.card (Option V)) ℝ) :=
  M.map fun p => ⟨I.vEquiv (some p.1), I.vEquiv (some p.2), I.cost (some p.1) (some p.2)⟩

/-- Minimum-cost connecting edge set `F` (as weighted edges) connecting all components of
`G' = (V ∪ {v₀}, E* ∪ M)` via Kruskal's algorithm. -/
noncomputable def connectWeightedEdges (M : List (V × V)) :
    List (WeightedEdge (Fintype.card (Option V)) ℝ) :=
  let _ := Classical.decRel (α := ℝ) (· ≤ ·)
  kruskalScan (edgePartition (I.customerWeightedEdges ++ I.matchingWeightedEdges M))
    (sortEdges I.allWeightedEdges)

/-- Edge list `F` in `Option V × Option V`. -/
noncomputable def connectEdgeList (M : List (V × V)) : List (Option V × Option V) :=
  (I.connectWeightedEdges M).map I.toOptEdge

/-- Every edge of `I.connectWeightedEdges M` has weight `I.wFin e.sym2`. -/
theorem connectWeightedEdges_weight (M : List (V × V))
    {e : WeightedEdge (Fintype.card (Option V)) ℝ} (he : e ∈ I.connectWeightedEdges M) :
    e.weight = I.wFin e.sym2 := by
  classical
  have hsub : e ∈ I.allWeightedEdges := by
    have h1 := (kruskalScan_sublist
      (edgePartition (I.customerWeightedEdges ++ I.matchingWeightedEdges M))
      (@sortEdges _ ℝ _ (Classical.decRel _) I.allWeightedEdges)).subset he
    exact (@sortEdges_perm _ ℝ _ (Classical.decRel _) I.allWeightedEdges).subset h1
  exact I.allWeightedEdges_weight hsub

/-- Cost of `I.connectEdgeList M` equals `totalWeight (I.connectWeightedEdges M)`. -/
theorem matchingCost_connectEdgeList (M : List (V × V)) :
    matchingCost I.cost (I.connectEdgeList M) = totalWeight (I.connectWeightedEdges M) :=
  I.matchingCost_map_toOptEdge fun _ h => I.connectWeightedEdges_weight M h

/-- **Equation (3) of Lemma 4**: the minimum connecting edge set `F` of `G'` has
cost at most `MST - c(E*)`. -/
theorem totalWeight_connectWeightedEdges_le (M : List (V × V)) :
    totalWeight (I.connectWeightedEdges M) ≤ I.mstCost - I.customersCost I.customers := by
  classical
  let pG' := edgePartition (I.customerWeightedEdges ++ I.matchingWeightedEdges M)
  let K := kruskalScan pG' I.mstExtraEdges
  have hK_sub : K.Subperm (@sortEdges _ ℝ _ (Classical.decRel _) I.allWeightedEdges) := by
    have h1 : K.Subperm I.mstExtraEdges := (kruskalScan_sublist pG' _).subperm
    have h2 : I.mstExtraEdges.Subperm (@sortEdges _ ℝ _ (Classical.decRel _) I.allWeightedEdges) :=
      I.mstExtraEdges_sublist_sortEdges.subperm
    exact h1.trans h2
  have hK_part : edgePartitionFrom pG' K =
      edgePartitionFrom pG' (@sortEdges _ ℝ _ (Classical.decRel _) I.allWeightedEdges) := by
    have h1 : (edgePartitionFrom pG' K).numComponents = 1 := by
      rw [edgePartitionFrom_kruskalScan]
      have hperm_edges :
          ((I.customerWeightedEdges ++ I.matchingWeightedEdges M) ++ I.mstExtraEdges).Perm
            (I.mstAllEdges ++ I.matchingWeightedEdges M) := by
        rw [I.mstAllEdges_eq, List.append_assoc, List.append_assoc]
        exact List.Perm.append_left _ List.perm_append_comm
      have heq_p : edgePartitionFrom pG' I.mstExtraEdges =
          edgePartitionFrom (edgePartition I.mstAllEdges) (I.matchingWeightedEdges M) := by
        change edgePartitionFrom
          (edgePartitionFrom (Partition.discrete _)
            (I.customerWeightedEdges ++ I.matchingWeightedEdges M)) I.mstExtraEdges =
          edgePartitionFrom
            (edgePartitionFrom (Partition.discrete _) I.mstAllEdges) (I.matchingWeightedEdges M)
        rw [← edgePartitionFrom_append, ← edgePartitionFrom_append]
        exact Perm.edgePartitionFrom_eq hperm_edges _
      rw [heq_p]
      have hrel_all : ∀ x y : Fin (Fintype.card (Option V)),
          (edgePartitionFrom (edgePartition I.mstAllEdges) (I.matchingWeightedEdges M)).rel x y =
            true := by
        intro x y
        rw [rel_edgePartitionFrom_iff_eqvGen]
        have h1' : (edgePartition I.mstAllEdges).rel x y = true :=
          Partition.classOf_eq_iff.mp (Finset.card_le_one_iff.mp I.mstAllEdges_numComponents.le
            ((edgePartition I.mstAllEdges).classOf_mem_components x)
            ((edgePartition I.mstAllEdges).classOf_mem_components y))
        exact Relation.EqvGen.rel _ _ (Or.inl h1')
      have hcomp : (edgePartitionFrom (edgePartition I.mstAllEdges)
          (I.matchingWeightedEdges M)).components =
          {(edgePartitionFrom (edgePartition I.mstAllEdges)
            (I.matchingWeightedEdges M)).classOf (I.vEquiv none)} := by
        ext c
        simp only [Partition.mem_components, Finset.mem_singleton]
        exact ⟨fun ⟨x, hx⟩ => hx ▸ Partition.classOf_eq_iff.mpr (hrel_all x (I.vEquiv none)),
          fun h => ⟨I.vEquiv none, h.symm⟩⟩
      rw [Partition.numComponents, hcomp, Finset.card_singleton]
    have h2 : (edgePartitionFrom pG'
        (@sortEdges _ ℝ _ (Classical.decRel _) I.allWeightedEdges)).numComponents = 1 := by
      rw [Perm.edgePartitionFrom_eq (@sortEdges_perm _ ℝ _ (Classical.decRel _) I.allWeightedEdges)]
      exact I.numComponents_edgePartitionFrom_allWeightedEdges pG'
    have hall : ∀ q : Partition (Fintype.card (Option V)), q.numComponents = 1 →
        ∀ x y, q.rel x y = true := fun q hq x y =>
      Partition.classOf_eq_iff.mp (Finset.card_le_one_iff.mp hq.le
        (q.classOf_mem_components x) (q.classOf_mem_components y))
    ext x y
    rw [hall _ h1 x y, hall _ h2 x y]
  have hsf : IsSpanningForestFrom pG'
      (@sortEdges _ ℝ _ (Classical.decRel _) I.allWeightedEdges) K :=
    ⟨hK_sub, kruskalScan_isAcyclicFrom pG' _, hK_part⟩
  have hopt : totalWeight (I.connectWeightedEdges M) ≤ totalWeight K :=
    totalWeight_kruskalScan_le pG' (@sortEdges_sorted _ ℝ _ I.allWeightedEdges) hsf
  have hKle : totalWeight K ≤ totalWeight I.mstExtraEdges :=
    Sublist.totalWeight_le (kruskalScan_sublist pG' _) fun e he => by
      rw [I.mstExtraEdges_weight he]
      exact I.wFin_nonneg _
  rw [← I.totalWeight_mstExtraEdges_eq]
  exact hopt.trans hKle

/-- Helper for Eq. (2) of Lemma 4: given a canonical tour `[(u₁, v₁), ..., (u_l, v_l)]`, build
the complementary perfect matching `[(v₁, u₂), ..., (v_{l-1}, u_l), (v_l, u₁)]` on its customer
vertices obtained by shortcutting out the depot `v₀`. -/
private def tourCompMatchingGo {α : Type*} : α → α → List (α × α) → List (α × α)
  | u₁, v, [] => [(v, u₁)]
  | u₁, v, (u', v') :: rest => (v, u') :: tourCompMatchingGo u₁ v' rest

/-- Complementary perfect matching on the customer vertices of a canonical tour `seq`. -/
def tourComplementaryMatching {α : Type*} : List (α × α) → List (α × α)
  | [] => []
  | (u₁, v₁) :: rest => tourCompMatchingGo u₁ v₁ rest

private theorem endpoints_tourCompMatchingGo {α : Type*} (u₁ v : α) (rest : List (α × α)) :
    (endpoints (tourCompMatchingGo u₁ v rest)).Perm
      (u₁ :: v :: rest.flatMap fun p => [p.1, p.2]) := by
  induction rest generalizing v with
  | nil =>
    simp only [tourCompMatchingGo, endpoints, List.flatMap_nil]
    exact List.Perm.swap _ _ _
  | cons p rest ih =>
    simp only [tourCompMatchingGo, endpoints, List.flatMap_cons, List.cons_append, List.nil_append]
    have h1 := ih p.2
    -- Goal: `(v :: p.1 :: endpoints (go u₁ p.2 rest)).Perm (u₁ :: v :: p.1 :: p.2 :: ...)`
    have h2 : (v :: p.1 :: endpoints (tourCompMatchingGo u₁ p.2 rest)).Perm
        (v :: p.1 :: u₁ :: p.2 :: rest.flatMap fun q => [q.1, q.2]) :=
      (h1.cons p.1).cons v
    refine h2.trans ?_
    exact ((List.Perm.swap u₁ p.1 _).cons v).trans (List.Perm.swap u₁ v _)

/-- Endpoints of `tourComplementaryMatching seq` permute `seq.flatMap (fun p => [p.1, p.2])`. -/
theorem endpoints_tourComplementaryMatching_perm {α : Type*} (seq : List (α × α)) :
    (endpoints (tourComplementaryMatching seq)).Perm (seq.flatMap fun p => [p.1, p.2]) := by
  cases seq with
  | nil => rfl
  | cons p rest =>
    simpa [tourComplementaryMatching, List.flatMap_cons] using
      endpoints_tourCompMatchingGo p.1 p.2 rest

private theorem cost_tourCompMatchingGo_le (u₁ v : V) (rest : List (V × V)) :
    matchingCost I.costV (tourCompMatchingGo u₁ v rest) +
      (rest.map fun p => I.cost (some p.1) (some p.2)).sum ≤
      I.cost none (some u₁) +
        walkCost I.cost (some v :: (rest.flatMap (fun p => [some p.1, some p.2]) ++ [none])) := by
  induction rest generalizing v with
  | nil =>
    simp only [tourCompMatchingGo, matchingCost_cons, matchingCost_nil, add_zero, List.map_nil,
      List.sum_nil, List.flatMap_nil, List.nil_append, walkCost_cons_cons, walkCost_singleton,
      costV]
    have htri := I.cost_triangle (some v) none (some u₁)
    linarith
  | cons p rest ih =>
    simp only [tourCompMatchingGo, matchingCost_cons, List.map_cons, List.sum_cons,
      List.flatMap_cons, List.cons_append, List.nil_append, walkCost_cons_cons, costV]
    have hih := ih p.2
    linarith

/-- For any canonical tour `seq`, the sum of its customer edge costs and its complementary matching
cost is at most the tour cost `walkCost I.cost (tourOfPairs seq)`. -/
theorem customersCost_add_tourComplementaryMatching_le {seq : List (V × V)}
    (hcan : I.IsCanonicalTour seq) :
    I.customersCost (tourEdgeSet seq) + matchingCost I.costV (tourComplementaryMatching seq) ≤
      walkCost I.cost (tourOfPairs seq) := by
  have hsum_cust : I.customersCost (tourEdgeSet seq) =
      (seq.map fun p => I.cost (some p.1) (some p.2)).sum := by
    rw [I.customersCost_eq_sum, sum_tourEdgeSet_of_nodup I.edgeCost hcan.nodup_edges]
    congr 1
    exact List.map_congr_left fun p _ => I.edgeCost_mk p.1 p.2
  rw [hsum_cust]
  cases seq with
  | nil =>
    simp [tourComplementaryMatching, tourOfPairs_nil, walkCost_cons_cons, walkCost_singleton,
      I.cost_self]
  | cons p rest =>
    simp only [tourComplementaryMatching, List.map_cons, List.sum_cons, tourOfPairs_cons,
      walkCost_cons_cons]
    have hgo := I.cost_tourCompMatchingGo_le p.1 p.2 rest
    linarith

/-- **Equation (2) of Lemma 4**: for any minimum-cost perfect matching `M` in
`G[V]`, `c(E*) + c(M) ≤ OPT`. -/
theorem customersCost_add_matchingCost_le_opt {M : List (V × V)}
    (hM : IsMinPerfectMatchingOn I.costV I.allVertsV M) :
    I.customersCost I.customers + matchingCost I.costV M ≤ I.optCARPCost := by
  obtain ⟨seqs, hsol, hopt⟩ := I.exists_optimal_canonical_solution
  let Mopt : List (V × V) := seqs.flatMap tourComplementaryMatching
  have hMopt_perm : (endpoints Mopt).Perm I.allVertsV := by
    have hflat_perm : (endpoints Mopt).Perm
        (seqs.flatMap fun s => s.flatMap fun p => [p.1, p.2]) := by
      have haux : ∀ L : List (List (V × V)),
          (endpoints (L.flatMap tourComplementaryMatching)).Perm
            (L.flatMap fun s => s.flatMap fun p => [p.1, p.2]) := by
        intro L
        induction L with
        | nil => rfl
        | cons s rest ih =>
          simp only [List.flatMap_cons, endpoints_append]
          exact (endpoints_tourComplementaryMatching_perm s).append ih
      exact haux seqs
    -- Show `allSeqVerts := seqs.flatMap (fun s => s.flatMap (fun p => [p.1, p.2]))` is `Nodup`
    -- and contains every `v : V`.
    let allSeqVerts := seqs.flatMap fun s => s.flatMap fun p => [p.1, p.2]
    have hnod : allSeqVerts.Nodup := by
      have hpw : seqs.Pairwise
          (fun s₁ s₂ => ∀ x, x ∈ tourVertices s₁ ∧ x ∈ tourVertices s₂ ↔ x = none) :=
        hsol.pairwise_inter_vertices.imp fun h x => by
          simpa [Finset.mem_inter, Finset.mem_singleton] using Finset.ext_iff.mp h x
      have hcan := fun s hs => (hsol.all_canonical s hs).2
      have haux : ∀ L : List (List (V × V)), (∀ s ∈ L, I.IsCanonicalTour s) →
          L.Pairwise (fun s₁ s₂ => ∀ x, x ∈ tourVertices s₁ ∧ x ∈ tourVertices s₂ ↔ x = none) →
          (L.flatMap fun s => s.flatMap fun p => [p.1, p.2]).Nodup := by
        intro L
        induction L with
        | nil => intro _ _; simp
        | cons s rest ih =>
          intro hc hp
          rw [List.pairwise_cons] at hp
          rw [List.flatMap_cons, List.nodup_append]
          refine ⟨(hc s List.mem_cons_self).nodup_vertices,
            ih (fun t ht => hc t (List.mem_cons_of_mem _ ht)) hp.2, ?_⟩
          intro v hv1 t hv2
          obtain ⟨r, hr, hvr⟩ := List.mem_flatMap.mp hv2
          intro heq
          subst heq
          have hv_s : some v ∈ tourVertices s := by
            obtain ⟨p, hp_mem, hvp⟩ := List.mem_flatMap.mp hv1
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hvp
            rcases hvp with rfl | rfl
            · exact (mem_tourVertices_of_mem hp_mem).1
            · exact (mem_tourVertices_of_mem hp_mem).2
          have hv_r : some v ∈ tourVertices r := by
            obtain ⟨p, hp_mem, hvp⟩ := List.mem_flatMap.mp hvr
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hvp
            rcases hvp with rfl | rfl
            · exact (mem_tourVertices_of_mem hp_mem).1
            · exact (mem_tourVertices_of_mem hp_mem).2
          have hnone : (some v : Option V) = none := (hp.1 r hr (some v)).mp ⟨hv_s, hv_r⟩
          exact Option.some_ne_none v hnone
      exact haux seqs hcan hpw
    have hall : ∀ v : V, v ∈ allSeqVerts := by
      intro v
      obtain ⟨T, hT, heT⟩ := hsol.isValid.covers_all (I.customerEdge v) (I.customerEdge_mem v)
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hT
      rw [I.tourCustomers_tourOfPairs (hsol.all_canonical s hs).2, mem_tourEdgeSet_iff] at heT
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp heT
      refine List.mem_flatMap.mpr ⟨s, hs, List.mem_flatMap.mpr ⟨p, hp, ?_⟩⟩
      have hv : v ∈ s(p.1, p.2) := hpe.symm ▸ I.mem_customerEdge v
      rcases Sym2.mem_iff.mp hv with rfl | rfl <;> simp
    have hperm2 : allSeqVerts.Perm I.allVertsV :=
      (List.perm_ext_iff_of_nodup hnod I.nodup_allVertsV).mpr fun v =>
        ⟨fun _ => I.mem_allVertsV v, fun _ => hall v⟩
    exact hflat_perm.trans hperm2
  have hM_le : matchingCost I.costV M ≤ matchingCost I.costV Mopt := hM.is_min Mopt hMopt_perm
  have hMopt_sum : matchingCost I.costV Mopt =
      (seqs.map fun s => matchingCost I.costV (tourComplementaryMatching s)).sum := by
    have haux : ∀ L : List (List (V × V)),
        matchingCost I.costV (L.flatMap tourComplementaryMatching) =
          (L.map fun s => matchingCost I.costV (tourComplementaryMatching s)).sum := by
      intro L
      induction L with
      | nil => simp
      | cons s rest ih =>
        rw [List.flatMap_cons, matchingCost_append, List.map_cons, List.sum_cons, ih]
    exact haux seqs
  have hsum_le :
      (seqs.map fun s => I.customersCost (tourEdgeSet s)).sum +
        (seqs.map fun s => matchingCost I.costV (tourComplementaryMatching s)).sum ≤
        I.solCost (seqs.map tourOfPairs) := by
    rw [I.solCost_eq_sum, List.map_map]
    have hcan := fun s hs => (hsol.all_canonical s hs).2
    have haux : ∀ L : List (List (V × V)), (∀ s ∈ L, I.IsCanonicalTour s) →
        (L.map fun s => I.customersCost (tourEdgeSet s)).sum +
          (L.map fun s => matchingCost I.costV (tourComplementaryMatching s)).sum ≤
          (L.map (walkCost I.cost ∘ tourOfPairs)).sum := by
      intro L hL
      induction L with
      | nil => simp
      | cons s rest ih =>
        simp only [List.map_cons, List.sum_cons, Function.comp_apply]
        have hs := I.customersCost_add_tourComplementaryMatching_le (hL s List.mem_cons_self)
        have hr := ih fun t ht => hL t (List.mem_cons_of_mem _ ht)
        linarith
    exact haux seqs hcan
  rw [I.customersCost_eq_sum_canonical hsol, ← hopt]
  linarith

/-- Parametric second RPP tour `H₂` built from a perfect matching `M` on `V`: take `E* ∪ M` plus
two copies of the minimum connecting edge set `F`, compute Hierholzer's Euler circuit from `v₀`,
and shortcut it preserving all customer edges `E*`. -/
noncomputable def rppTourH2With (M : List (V × V)) : List (Option V) :=
  let G2 := (I.customerEdgeList ++ liftMatching M) ++
    (I.connectEdgeList M ++ I.connectEdgeList M)
  tourOfPairs (shortcutTourPairs I.customers (eulerCircuit G2 none))

/-- Default instantiation of `H₂` using `minPerfectMatchingReal` on `I.allVertsV`. -/
noncomputable def rppTourH2 : List (Option V) :=
  I.rppTourH2With (minPerfectMatchingReal I.costV I.allVertsV.length I.allVertsV)

/-- Helper: the Eulerian multigraph `G₂ = E* ∪ M ∪ F ∪ F` admits an Euler circuit from `none`. -/
private theorem isEulerCircuit_H2 {M : List (V × V)} (hM : (endpoints M).Perm I.allVertsV) :
    let G2 := (I.customerEdgeList ++ liftMatching M) ++
      (I.connectEdgeList M ++ I.connectEdgeList M)
    IsEulerCircuit G2 none (eulerCircuit G2 none) := by
  intro G2
  refine isEulerCircuit_eulerCircuit (fun x => ?_) (fun e _ => ?_)
  · simp only [G2, degree_append]
    rw [I.degree_liftMatching_eq_customerEdgeList hM x]
    exact ⟨degree I.customerEdgeList x + degree (I.connectEdgeList M) x, by omega⟩
  · -- Connectivity from `(edgePartition (E* ++ M ++ F)).numComponents = 1`.
    let L := (I.customerWeightedEdges ++ I.matchingWeightedEdges M) ++ I.connectWeightedEdges M
    have hnum : (edgePartition L).numComponents = 1 := by
      have hpart : edgePartition L =
          edgePartitionFrom (edgePartition (I.customerWeightedEdges ++ I.matchingWeightedEdges M))
            (I.connectWeightedEdges M) := by
        rw [edgePartition, edgePartitionFrom_append]
        rfl
      rw [hpart, connectWeightedEdges, edgePartitionFrom_kruskalScan,
        Perm.edgePartitionFrom_eq (@sortEdges_perm _ ℝ _ (Classical.decRel _) I.allWeightedEdges)]
      exact I.numComponents_edgePartitionFrom_allWeightedEdges _
    have hL_eq : L.map I.toOptEdge =
        (I.customerEdgeList ++ liftMatching M) ++ I.connectEdgeList M := by
      simp only [L, List.map_append, customerEdgeList, connectEdgeList]
      congr 1
      congr 1
      rw [matchingWeightedEdges, liftMatching, List.map_map]
      refine List.map_congr_left fun p _ => ?_
      simp [toOptEdge]
    have hreach := I.eqvGen_map_toOptEdge_of_numComponents_one hnum e.1 none
    rw [hL_eq] at hreach
    refine Relation.EqvGen.mono (fun a b hab => ?_) _ _ hreach
    simp only [G2, List.mem_append] at hab ⊢
    rcases hab with h1 | h2
    · exact Or.inl h1
    · exact Or.inr (Or.inl h2)

/-- `I.rppTourH2With M` is a valid RPP tour for any perfect matching `M` on `I.allVertsV`. -/
theorem rppTourH2With_isRPPTour {M : List (V × V)} (hM : (endpoints M).Perm I.allVertsV) :
    I.IsRPPTour (I.rppTourH2With M) := by
  have heul := I.isEulerCircuit_H2 hM
  set G2 := (I.customerEdgeList ++ liftMatching M) ++
    (I.connectEdgeList M ++ I.connectEdgeList M)
  set w := eulerCircuit G2 none
  refine ⟨isTour_tourOfPairs _, fun e he => ?_⟩
  rw [rppTourH2With, I.tourCustomers_shortcutTourPairs (Finset.Subset.refl I.customers) w,
    Finset.mem_inter]
  refine ⟨he, ?_⟩
  have hmem_e : e.map some ∈ G2.map undirected := by
    simp only [G2, List.map_append]
    exact List.mem_append_left _ (List.mem_append_left _ (I.mem_map_undirected_customerEdgeList he))
  have hmem_w : e.map some ∈ w.consecutivePairs.map undirected := heul.perm.symm.subset hmem_e
  obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hmem_w
  exact I.mem_tourCustomers_iff.mpr ⟨he, p, hp, hpe⟩

/-- `I.rppTourH2` is a valid RPP tour. -/
theorem rppTourH2_isRPPTour : I.IsRPPTour I.rppTourH2 :=
  I.rppTourH2With_isRPPTour
    (minPerfectMatchingReal_spec I.costV_symm I.even_length_allVertsV).endpoints_perm

/-- **Equation (1) of Lemma 4**: `c(H₂) ≤ c(E*) + c(M) + 2 c(F)`. -/
theorem walkCost_rppTourH2With_le_sum {M : List (V × V)} (hM : (endpoints M).Perm I.allVertsV) :
    walkCost I.cost (I.rppTourH2With M) ≤
      I.customersCost I.customers + matchingCost I.costV M +
        2 * totalWeight (I.connectWeightedEdges M) := by
  have heul := I.isEulerCircuit_H2 hM
  set G2 := (I.customerEdgeList ++ liftMatching M) ++
    (I.connectEdgeList M ++ I.connectEdgeList M)
  set w := eulerCircuit G2 none
  have hw_tour : IsTour w := ⟨heul.head, heul.getLast⟩
  have h1 := I.walkCost_shortcutTourPairs_le (E' := I.customers) hw_tour
  have h2 : walkCost I.cost w = matchingCost I.cost G2 := by
    rw [walkCost_eq_sum, matchingCost_eq_sum]
    exact sum_map_consecutivePairs_eq I.cost_symm heul
  have h3 : matchingCost I.cost G2 =
      I.customersCost I.customers + matchingCost I.costV M +
        2 * totalWeight (I.connectWeightedEdges M) := by
    simp only [G2, matchingCost_append, I.matchingCost_customerEdgeList,
      I.matchingCost_liftMatching, I.matchingCost_connectEdgeList]
    ring
  rw [rppTourH2With]
  linarith

/-- **Lemma 4 (`\label{rpp2}`, parametric)**: for any minimum-cost perfect matching `M` in `G[V]`,
`c(H₂) ≤ OPT + 2 MST - 2 c(E*)`. -/
theorem walkCost_rppTourH2With_le {M : List (V × V)}
    (hM : IsMinPerfectMatchingOn I.costV I.allVertsV M) :
    walkCost I.cost (I.rppTourH2With M) ≤
      I.optCARPCost + 2 * I.mstCost - 2 * I.customersCost I.customers := by
  have h1 := I.walkCost_rppTourH2With_le_sum hM.endpoints_perm
  have h2 := I.customersCost_add_matchingCost_le_opt hM
  have h3 := I.totalWeight_connectWeightedEdges_le M
  linarith

/-- **Lemma 4**: `c(H₂) ≤ OPT + 2 MST - 2 c(E*)` for the default tour
`I.rppTourH2`. -/
theorem walkCost_rppTourH2_le :
    walkCost I.cost I.rppTourH2 ≤
      I.optCARPCost + 2 * I.mstCost - 2 * I.customersCost I.customers :=
  I.walkCost_rppTourH2With_le (minPerfectMatchingReal_spec I.costV_symm I.even_length_allVertsV)

/-! ### Lemma 8 (`\label{rpp3}`, Section 6): `H₁` alone satisfies the `H₂` bound -/

/-- **Lemma 8 (`\label{rpp3}`, parametric)**: for any minimum-cost perfect matching `M*` on the
odd-degree vertices of `T*`, `c(H₁) ≤ OPT + 2 MST - 2 c(E*)`. -/
theorem walkCost_rppTourH1With_le_rpp2_bound {Mstar : List (Option V × Option V)}
    (hMstar : IsMinPerfectMatchingOn I.cost I.oddVertsMST Mstar) :
    walkCost I.cost (I.rppTourH1With Mstar) ≤
      I.optCARPCost + 2 * I.mstCost - 2 * I.customersCost I.customers := by
  -- Let `M` be a minimum-cost perfect matching in `G[V]` and form `Q = liftM ++ E'`.
  let M := minPerfectMatchingReal I.costV I.allVertsV.length I.allVertsV
  have hM : IsMinPerfectMatchingOn I.costV I.allVertsV M :=
    minPerfectMatchingReal_spec I.costV_symm I.even_length_allVertsV
  let Q : List (Option V × Option V) := liftMatching M ++ I.mstExtraEdgeList
  -- Every vertex has the exact same degree in `Q` as in `T* = E* ++ E'`.
  have hdeg_eq : ∀ x : Option V, degree Q x = degree I.mstEdgeList x := by
    intro x
    rw [mstEdgeList_eq_append, degree_append, degree_append,
      I.degree_liftMatching_eq_customerEdgeList hM.endpoints_perm x]
  have hodd_eq : (I.allVertsOpt.filter fun x => Odd (degree Q x)) = I.oddVertsMST := by
    simp only [oddVertsMST, hdeg_eq]
  -- Apply the metric T-join matching lemma to `Q`.
  obtain ⟨M', hM'_perm, hM'_cost⟩ :=
    exists_matching_le_tjoin_cost I.cost_nonneg I.cost_self I.cost_symm I.cost_triangle
      I.nodup_allVertsOpt Q.length Q le_rfl (fun _ _ => ⟨I.mem_allVertsOpt _, I.mem_allVertsOpt _⟩)
  rw [hodd_eq] at hM'_perm
  have hMstar_le : matchingCost I.cost Mstar ≤ matchingCost I.cost Q :=
    (hMstar.is_min M' hM'_perm).trans hM'_cost
  have hQ_cost : matchingCost I.cost Q =
      matchingCost I.costV M + (I.mstCost - I.customersCost I.customers) := by
    rw [matchingCost_append, I.matchingCost_liftMatching, I.matchingCost_mstExtraEdgeList]
  have h1 := I.walkCost_rppTourH1With_le_mst_add_matching hMstar.endpoints_perm
  have h2 := I.customersCost_add_matchingCost_le_opt hM
  linarith

/-- **Lemma 8**: `c(H₁) ≤ OPT + 2 MST - 2 c(E*)` for the default tour
`I.rppTourH1`. -/
theorem walkCost_rppTourH1_le_rpp2 :
    walkCost I.cost I.rppTourH1 ≤
      I.optCARPCost + 2 * I.mstCost - 2 * I.customersCost I.customers :=
  I.walkCost_rppTourH1With_le_rpp2_bound
    (minPerfectMatchingReal_spec I.cost_symm I.even_length_oddVertsMST)

/-! ### Algorithm 1 -/

/-- **Algorithm 1 (`\label{alg}`, parametric)**: construct `H₁` (from `M*`) and `H₂` (from `M`),
select the shorter tour `H ∈ {H₁, H₂}`, and return `I.jitp H`. -/
noncomputable def carpAlgorithmWith (Mstar : List (Option V × Option V)) (M : List (V × V)) :
    List (List (Option V)) :=
  let H1 := I.rppTourH1With Mstar
  let H2 := I.rppTourH2With M
  let _ := Classical.propDecidable (walkCost I.cost H1 ≤ walkCost I.cost H2)
  I.jitp (if walkCost I.cost H1 ≤ walkCost I.cost H2 then H1 else H2)

/-- **Algorithm 1**: unconditional instantiation of Algorithm 1 using
`minPerfectMatchingReal` for the two matching steps. -/
noncomputable def carpAlgorithm : List (List (Option V)) :=
  I.carpAlgorithmWith
    (minPerfectMatchingReal I.cost I.oddVertsMST.length I.oddVertsMST)
    (minPerfectMatchingReal I.costV I.allVertsV.length I.allVertsV)

/-- Feasibility of `I.carpAlgorithmWith Mstar M` for unit-demand CARP. -/
theorem carpAlgorithmWith_isValid (hu : I.IsUnitDemand) {Mstar : List (Option V × Option V)}
    {M : List (V × V)} (hMstar : (endpoints Mstar).Perm I.oddVertsMST)
    (hM : (endpoints M).Perm I.allVertsV) :
    I.IsValidCARPSolution (I.carpAlgorithmWith Mstar M) := by
  classical
  dsimp only [carpAlgorithmWith]
  split_ifs
  · exact I.jitp_isValid hu (I.rppTourH1With_isRPPTour hMstar)
  · exact I.jitp_isValid hu (I.rppTourH2With_isRPPTour hM)

/-- Feasibility of Algorithm 1 (`I.carpAlgorithm`) for unit-demand CARP. -/
theorem carpAlgorithm_isValid (hu : I.IsUnitDemand) :
    I.IsValidCARPSolution I.carpAlgorithm :=
  I.carpAlgorithmWith_isValid hu
    (minPerfectMatchingReal_spec I.cost_symm I.even_length_oddVertsMST).endpoints_perm
    (minPerfectMatchingReal_spec I.costV_symm I.even_length_allVertsV).endpoints_perm

/-- Combined JITP + min-tour bound for `I.carpAlgorithmWith Mstar M`. -/
theorem solCost_carpAlgorithmWith_le {Mstar : List (Option V × Option V)} {M : List (V × V)}
    (hMstar : IsMinPerfectMatchingOn I.cost I.oddVertsMST Mstar)
    (hM : IsMinPerfectMatchingOn I.costV I.allVertsV M) :
    I.solCost (I.carpAlgorithmWith Mstar M) ≤
      (2 / (I.capacity : ℝ)) * I.delta I.customers +
        (((I.capacity : ℝ) - 1) / (I.capacity : ℝ)) *
          min (I.mstCost + (1 / 2 : ℝ) * I.optCARPCost)
            (I.optCARPCost + 2 * I.mstCost - 2 * I.customersCost I.customers) := by
  classical
  have hk_pos : (0 : ℝ) < (I.capacity : ℝ) := by exact_mod_cast I.capacity_pos
  have hcoeff_nn : 0 ≤ ((I.capacity : ℝ) - 1) / (I.capacity : ℝ) := by
    have h1 : (1 : ℝ) ≤ (I.capacity : ℝ) := by exact_mod_cast I.capacity_pos
    exact div_nonneg (by linarith) hk_pos.le
  have hH1 := I.walkCost_rppTourH1With_le hMstar
  have hH2 := I.walkCost_rppTourH2With_le hM
  dsimp only [carpAlgorithmWith]
  split_ifs with hle
  · have hj := I.solCost_jitp_le (I.rppTourH1With_isRPPTour hMstar.endpoints_perm)
    have hmin : walkCost I.cost (I.rppTourH1With Mstar) ≤
        min (I.mstCost + (1 / 2 : ℝ) * I.optCARPCost)
          (I.optCARPCost + 2 * I.mstCost - 2 * I.customersCost I.customers) :=
      le_min hH1 (hle.trans hH2)
    have hmul := mul_le_mul_of_nonneg_left hmin hcoeff_nn
    linarith
  · have hj := I.solCost_jitp_le (I.rppTourH2With_isRPPTour hM.endpoints_perm)
    have hgt : walkCost I.cost (I.rppTourH2With M) ≤ walkCost I.cost (I.rppTourH1With Mstar) :=
      le_of_not_ge hle
    have hmin : walkCost I.cost (I.rppTourH2With M) ≤
        min (I.mstCost + (1 / 2 : ℝ) * I.optCARPCost)
          (I.optCARPCost + 2 * I.mstCost - 2 * I.customersCost I.customers) :=
      le_min (hgt.trans hH1) hH2
    have hmul := mul_le_mul_of_nonneg_left hmin hcoeff_nn
    linarith

/-- Combined JITP + min-tour bound for Algorithm 1 (`I.carpAlgorithm`). -/
theorem solCost_carpAlgorithm_le :
    I.solCost I.carpAlgorithm ≤
      (2 / (I.capacity : ℝ)) * I.delta I.customers +
        (((I.capacity : ℝ) - 1) / (I.capacity : ℝ)) *
          min (I.mstCost + (1 / 2 : ℝ) * I.optCARPCost)
            (I.optCARPCost + 2 * I.mstCost - 2 * I.customersCost I.customers) :=
  I.solCost_carpAlgorithmWith_le
    (minPerfectMatchingReal_spec I.cost_symm I.even_length_oddVertsMST)
    (minPerfectMatchingReal_spec I.costV_symm I.even_length_allVertsV)

/-- Single-tour JITP bound for `I.jitp (I.rppTourH1With Mstar)` (Section 6, combining Lemmas 1, 3,
and 8): `H₁` alone achieves the exact same upper bound as Algorithm 1. -/
theorem solCost_jitp_rppTourH1With_le {Mstar : List (Option V × Option V)}
    (hMstar : IsMinPerfectMatchingOn I.cost I.oddVertsMST Mstar) :
    I.solCost (I.jitp (I.rppTourH1With Mstar)) ≤
      (2 / (I.capacity : ℝ)) * I.delta I.customers +
        (((I.capacity : ℝ) - 1) / (I.capacity : ℝ)) *
          min (I.mstCost + (1 / 2 : ℝ) * I.optCARPCost)
            (I.optCARPCost + 2 * I.mstCost - 2 * I.customersCost I.customers) := by
  have hk_pos : (0 : ℝ) < (I.capacity : ℝ) := by exact_mod_cast I.capacity_pos
  have hcoeff_nn : 0 ≤ ((I.capacity : ℝ) - 1) / (I.capacity : ℝ) := by
    have h1 : (1 : ℝ) ≤ (I.capacity : ℝ) := by exact_mod_cast I.capacity_pos
    exact div_nonneg (by linarith) hk_pos.le
  have hj := I.solCost_jitp_le (I.rppTourH1With_isRPPTour hMstar.endpoints_perm)
  have hmin : walkCost I.cost (I.rppTourH1With Mstar) ≤
      min (I.mstCost + (1 / 2 : ℝ) * I.optCARPCost)
        (I.optCARPCost + 2 * I.mstCost - 2 * I.customersCost I.customers) :=
    le_min (I.walkCost_rppTourH1With_le hMstar) (I.walkCost_rppTourH1With_le_rpp2_bound hMstar)
  have hmul := mul_le_mul_of_nonneg_left hmin hcoeff_nn
  linarith

/-- Single-tour JITP bound for `I.jitp I.rppTourH1` (Section 6). -/
theorem solCost_jitp_rppTourH1_le :
    I.solCost (I.jitp I.rppTourH1) ≤
      (2 / (I.capacity : ℝ)) * I.delta I.customers +
        (((I.capacity : ℝ) - 1) / (I.capacity : ℝ)) *
          min (I.mstCost + (1 / 2 : ℝ) * I.optCARPCost)
            (I.optCARPCost + 2 * I.mstCost - 2 * I.customersCost I.customers) :=
  I.solCost_jitp_rppTourH1With_le
    (minPerfectMatchingReal_spec I.cost_symm I.even_length_oddVertsMST)

end CARPInstance

end Papers.arxiv_2508_05471
