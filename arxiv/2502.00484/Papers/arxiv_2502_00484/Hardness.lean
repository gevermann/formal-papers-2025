module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laurent Gourvès, Michael Lampis, Nikolaos
   Melissinos, Aris Pagourtzis, "Satisfactory Budget Division", arXiv:2502.00484,
   https://arxiv.org/abs/2502.00484. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import Papers.arxiv_2502_00484.ComputationalModel
public import Papers.arxiv_2502_00484.GuaranteedFraction
public import Papers.arxiv_2502_00484.MinimumBudget
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sections 4 & 5: Strong NP-Completeness, Optimization NP-Hardness, and Tractable Thresholds

This module proves all computational hardness and extreme-threshold polynomial-time results of
Sections 4 and 5 of Gourvès, Lampis, Melissinos, and Pagourtzis (`arXiv:2502.00484`) as certified
multi-tape Turing-machine complexity theorems under standard Lean axioms (via `CslibFrontier`'s
Cook–Levin theorem, `IndependentSet_npComplete`, and `VertexCover_npComplete`):

* **Section 4 Tractable Extremes** (`techreport.tex:829-832`): `allAgentsSatOne_mem_P` and
  `allAgentsSatAll_mem_P`.
* **Theorem 4** (`\label{thm:mminus1h}`, `techreport.tex:847-858`):
  `allAgentsSatAllButOne_strongly_npComplete` (`NPComplete encRatBudgetUnary AllAgentsSatAllButOne`)
  and `allAgentsSatAllButOne_npComplete` (`NPComplete encRatBudgetInstance AllAgentsSatAllButOne`).
* **Theorem 6** (`\label{thm:mminus2}`, `techreport.tex:1035-1070`):
  `tightAllAgentsSatAllBut_strongly_npComplete`, `tightAllAgentsSatAllBut_npComplete`,
  `allAgentsSatAllBut_strongly_npComplete`, and `allAgentsSatAllBut_npComplete` — for every fixed
  `c ≥ 2`, `ALL-AGENTS-SAT(m - c)` is strongly NP-complete, even on tight instances.
* **Theorem 7** (`techreport.tex:1237-1286`): `tightMinBudgetSatHalf_strongly_npComplete`,
  `minBudgetSatHalf_npComplete`, and `P_eq_NP_of_polyTime_minBudget_half` — finding the minimum
  total budget to satisfy all agents when `τ = m / 2` is strongly NP-hard (even on tight instances).
* **Theorem 9** (`\label{thm:5.3}`, `techreport.tex:1366-1375`):
  `tightMinBudgetSatAllButOne_strongly_npComplete`, `minBudgetSatAllButOne_npComplete`, and
  `P_eq_NP_of_polyTime_minBudget_allButOne` — finding the minimum total budget when `τ = m - 1` is
  strongly NP-hard (even on tight instances).
* **Theorem 11** (`\label{m_egal_one}`, `techreport.tex:1400-1412`):
  `tightMinBudgetSatOne_strongly_npComplete`, `minBudgetSatOne_npComplete`, and
  `P_eq_NP_of_polyTime_minBudget_one` — finding the minimum total budget when `τ = 1` is strongly
  NP-hard (even on tight instances).
* **Section 5.3 Tractable Extreme (`τ = m`)** (`techreport.tex:1424`, Table 4):
  `computableInPolyTime_ratColMaxAlloc`, `ratColMaxAlloc_optimal`, and `minBudgetSatAll_mem_P`.
-/

public section

namespace Papers.arxiv_2502_00484

open Cslib Cslib.Complexity Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime

/-! ### Tractable extreme thresholds (`τ = 1` for `ALL-AGENTS-SAT`, `τ = m` for both problems) -/

/-- `ALL-AGENTS-SAT(1)` is decidable in polynomial time (`techreport.tex:829-830`): by
Proposition 1, an encoded instance belongs to `AllAgentsSatOne` iff it is valid and has `m ≥ 1`. -/
theorem allAgentsSatOne_mem_P : AllAgentsSatOne ∈ P encRatBudgetInstance := by
  let dec : RatBudgetInstance → Bool := fun I => I.isValidBool && decide (1 ≤ I.numProjects)
  have hdec : ComputableInPolyTime dec encRatBudgetInstance encBool :=
    bool_and' RatBudgetInstance.computableInPolyTime_isValidBool
      (unary_le' (const 1) (encRatBudgetInstance_numProjects_polyTime id'))
  refine ⟨dec, hdec, fun I => ?_⟩
  simp only [mem_allAgentsSatOne_iff, dec, Bool.and_eq_true,
    RatBudgetInstance.isValidBool_eq_true_iff, decide_eq_true_eq]
  exact ⟨fun ⟨hv, hm, _⟩ => ⟨hv, hm⟩, fun ⟨hv, hm⟩ => ⟨hv, hm, allAgentsSat_one hm _⟩⟩

/-- Computable columnwise maximum allocation `x_j = max_{i ∈ N} d^i_j` (defaulting to `0` when
`n = 0`) for `τ = m` (`techreport.tex:831, 1424`). -/
def ratColMaxAlloc (I : RatBudgetInstance) : List ℚ :=
  (List.range I.numProjects).map fun j =>
    (I.demands.map fun row => row.getD j 0).foldl max 0

/-- `ratColMaxAlloc` is computable in polynomial time under binary encoding `encRatBudgetInstance`.
-/
@[fun_prop]
theorem computableInPolyTime_ratColMaxAlloc :
    ComputableInPolyTime ratColMaxAlloc encRatBudgetInstance (encList encRat) := by
  unfold ratColMaxAlloc
  have hrng : ComputableInPolyTime (fun I : RatBudgetInstance => List.range I.numProjects)
      encRatBudgetInstance (encList encUnary) :=
    range.comp (encRatBudgetInstance_numProjects_polyTime id')
  refine mapWithInput hrng ?_
  have hdem : ComputableInPolyTime (fun p : RatBudgetInstance × ℕ => p.1.demands)
      (encPair encRatBudgetInstance encUnary) (encList (encList encRat)) :=
    encRatBudgetInstance_demands_polyTime (fst _ _)
  have hcol : ComputableInPolyTime
      (fun p : RatBudgetInstance × ℕ => p.1.demands.map fun row => row.getD p.2 0)
      (encPair encRatBudgetInstance encUnary) (encList encRat) :=
    mapWithInput hdem (listGetDWithInput (snd _ _) (fst _ _).snd' 0)
  exact computableInPolyTime_rat_listMax0.comp hcol

private lemma foldl_max_ge_of_mem {l : List ℚ} {a q : ℚ} (hq : q ∈ l) :
    q ≤ l.foldl max a := by
  induction l generalizing a with
  | nil => simp at hq
  | cons x xs ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp hq with rfl | hmem
    · have hle : ∀ (ys : List ℚ) (b : ℚ), b ≤ ys.foldl max b := by
        intro ys; induction ys with
        | nil => intro b; exact le_rfl
        | cons y ys ihy => intro b; exact (le_max_left b y).trans (ihy (max b y))
      exact (le_max_right a q).trans (hle xs (max a q))
    · exact ih hmem

private lemma foldl_max_le {l : List ℚ} {a B : ℚ} (ha : a ≤ B) (hl : ∀ q ∈ l, q ≤ B) :
    l.foldl max a ≤ B := by
  induction l generalizing a with
  | nil => exact ha
  | cons x xs ih =>
    exact ih (max_le ha (hl x List.mem_cons_self)) fun q hq => hl q (List.mem_cons_of_mem _ hq)

/-- Agreement of `ratColMaxAlloc I` with the exact real optimizer `colMaxAlloc (I.toRealInstance h)`
for every valid `I : RatBudgetInstance`. -/
theorem ratColMaxAlloc_eq_colMaxAlloc {I : RatBudgetInstance} (h : I.IsValid) :
    (ratColMaxAlloc I).length = I.numProjects ∧
    (∀ j : Fin I.numProjects,
      (((ratColMaxAlloc I).getD j.val 0 : ℚ) : ℝ) = colMaxAlloc (I.toRealInstance h) j) ∧
    (((ratColMaxAlloc I).sum : ℚ) : ℝ) =
      (I.toRealInstance h).minTotalBudget (I.numProjects : ℝ) := by
  have hlen : (ratColMaxAlloc I).length = I.numProjects := by simp [ratColMaxAlloc]
  have hget : ∀ j : Fin I.numProjects,
      (ratColMaxAlloc I).getD j.val 0 =
        (I.demands.map fun row => row.getD j.val 0).foldl max 0 := by
    intro j
    simp [ratColMaxAlloc, List.getD_eq_getElem?_getD, j.isLt]
  let y : Fin I.numProjects → ℝ :=
    RatBudgetInstance.listToRealAlloc I.numProjects (ratColMaxAlloc I)
  have hya : IsAllocation y := by
    intro j
    change (0 : ℝ) ≤ (((ratColMaxAlloc I).getD j.val 0 : ℚ) : ℝ)
    rw [hget j]
    have h0 : (0 : ℚ) ≤ (I.demands.map fun row => row.getD j.val 0).foldl max 0 := by
      have haux : ∀ (l : List ℚ) (b : ℚ), b ≤ l.foldl max b := by
        intro l; induction l with
        | nil => intro b; exact le_rfl
        | cons z zs ih => intro b; exact (le_max_left b z).trans (ih (max b z))
      exact haux _ 0
    exact_mod_cast h0
  have hys : (I.toRealInstance h).SatisfiesAll (I.numProjects : ℝ) y := by
    intro i
    rw [BudgetDivisionInstance.satisfies_iff_covers, covers_all_iff]
    intro j
    change _ ≤ (((ratColMaxAlloc I).getD j.val 0 : ℚ) : ℝ)
    rw [hget j, RatBudgetInstance.toRealInstance_demand,
      RatBudgetInstance.demandAt_eq_row_getD i.isLt]
    have hmem : I.demands[i.val].getD j.val 0 ∈ I.demands.map (fun row => row.getD j.val 0) :=
      List.mem_map_of_mem (List.getElem_mem i.isLt)
    exact_mod_cast foldl_max_ge_of_mem (a := (0 : ℚ)) hmem
  obtain ⟨hca, hcs, hcmin, _⟩ := colMaxAlloc_optimal_all (I.toRealInstance h)
  have hle_col : ∀ j : Fin I.numProjects, y j ≤ colMaxAlloc (I.toRealInstance h) j := by
    intro j
    change (((ratColMaxAlloc I).getD j.val 0 : ℚ) : ℝ) ≤ _
    rw [hget j]
    let col : List ℚ := I.demands.map fun row : List ℚ => row.getD j.val 0
    have hle_r : ∀ q ∈ col, (q : ℝ) ≤ colMaxAlloc (I.toRealInstance h) j := by
      intro q hq
      obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hq
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hrow
      have hsat_i := covers_all_iff.mp (hcs ⟨i, hi⟩) j
      rwa [RatBudgetInstance.toRealInstance_demand,
        RatBudgetInstance.demandAt_eq_row_getD hi] at hsat_i
    have haux : ∀ (l : List ℚ) (acc : ℚ), (acc : ℝ) ≤ colMaxAlloc (I.toRealInstance h) j →
        (∀ q ∈ l, (q : ℝ) ≤ colMaxAlloc (I.toRealInstance h) j) →
        ((l.foldl max acc : ℚ) : ℝ) ≤ colMaxAlloc (I.toRealInstance h) j := by
      intro l; induction l with
      | nil => intro acc ha _; exact ha
      | cons x xs ih =>
        intro acc ha hl
        refine ih (max acc x) ?_ (fun q hq => hl q (List.mem_cons_of_mem _ hq))
        rw [Rat.cast_max]; exact max_le ha (hl x List.mem_cons_self)
    exact haux col 0 (by simpa using hca j) hle_r
  have hsum_ge : totalBudget (colMaxAlloc (I.toRealInstance h)) ≤ totalBudget y := by
    rw [hcmin]
    exact ((I.toRealInstance h).minTotalBudget_le_iff le_rfl).mpr ⟨y, hya, le_rfl, hys⟩
  have hdiff_zero : ∑ j : Fin I.numProjects, (colMaxAlloc (I.toRealInstance h) j - y j) = 0 := by
    refine le_antisymm ?_ (Finset.sum_nonneg fun j _ => sub_nonneg.mpr (hle_col j))
    rw [Finset.sum_sub_distrib, ← totalBudget_eq_sum, ← totalBudget_eq_sum]
    linarith
  have hcoord : ∀ j : Fin I.numProjects,
      (((ratColMaxAlloc I).getD j.val 0 : ℚ) : ℝ) = colMaxAlloc (I.toRealInstance h) j := by
    intro j
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun r _ => sub_nonneg.mpr (hle_col r))).mp
      hdiff_zero j (Finset.mem_univ j)
    exact (sub_eq_zero.mp h0).symm
  refine ⟨hlen, hcoord, ?_⟩
  rw [← RatBudgetInstance.totalBudget_listToRealAlloc hlen, ← hcmin]
  congr 1
  funext j
  exact hcoord j

/-- **Section 5.3 (`τ = m` polynomial-time optimality)** (`techreport.tex:1424`, Table 4): for
`τ = m`, both the optimal allocation `ratColMaxAlloc` and the exact minimum total budget
`(ratColMaxAlloc I).sum` are computable in polynomial time. -/
theorem computableInPolyTime_minBudgetAll :
    ComputableInPolyTime (fun I : RatBudgetInstance => (ratColMaxAlloc I).sum)
      encRatBudgetInstance encRat ∧
    ∀ (I : RatBudgetInstance) (h : I.IsValid),
      (((ratColMaxAlloc I).sum : ℚ) : ℝ) =
        (I.toRealInstance h).minTotalBudget (I.numProjects : ℝ) :=
  ⟨computableInPolyTime_rat_listSum' computableInPolyTime_ratColMaxAlloc,
    fun _ h => (ratColMaxAlloc_eq_colMaxAlloc h).2.2⟩

/-- `ALL-AGENTS-SAT(m)` belongs to `P` (`techreport.tex:830-832`). -/
theorem allAgentsSatAll_mem_P : AllAgentsSatAll ∈ P encRatBudgetInstance := by
  let dec : RatBudgetInstance → Bool := fun I =>
    I.isValidBool && decide ((ratColMaxAlloc I).sum ≤ 1)
  have hdec : ComputableInPolyTime dec encRatBudgetInstance encBool :=
    bool_and' RatBudgetInstance.computableInPolyTime_isValidBool
      (rat_le' (computableInPolyTime_rat_listSum' computableInPolyTime_ratColMaxAlloc) (const 1))
  refine ⟨dec, hdec, fun I => ?_⟩
  simp only [mem_allAgentsSatAll_iff, dec, Bool.and_eq_true,
    RatBudgetInstance.isValidBool_eq_true_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨hv, hsat⟩
    refine ⟨hv, ?_⟩
    have hle := (colMaxAlloc_optimal_all (I.toRealInstance hv)).2.2.2.mp hsat
    rw [(colMaxAlloc_optimal_all (I.toRealInstance hv)).2.2.1,
      ← (ratColMaxAlloc_eq_colMaxAlloc hv).2.2] at hle
    exact_mod_cast hle
  · rintro ⟨hv, hle⟩
    refine ⟨hv, (colMaxAlloc_optimal_all (I.toRealInstance hv)).2.2.2.mpr ?_⟩
    rw [(colMaxAlloc_optimal_all (I.toRealInstance hv)).2.2.1,
      ← (ratColMaxAlloc_eq_colMaxAlloc hv).2.2]
    exact_mod_cast hle

/-- `MIN-BUDGET-SAT(m)` belongs to `P` (`techreport.tex:1424`, Table 4). -/
theorem minBudgetSatAll_mem_P : MinBudgetSatAll ∈ P encMinBudgetInstance := by
  let dec : MinBudgetInstance → Bool := fun M =>
    M.inst.isValidBool && decide ((ratColMaxAlloc M.inst).sum ≤ M.budget)
  have hI : ComputableInPolyTime MinBudgetInstance.inst encMinBudgetInstance encRatBudgetInstance :=
    encMinBudgetInstance_inst_polyTime id'
  have hB : ComputableInPolyTime MinBudgetInstance.budget encMinBudgetInstance encRat :=
    encMinBudgetInstance_budget_polyTime id'
  have hdec : ComputableInPolyTime dec encMinBudgetInstance encBool :=
    bool_and' (RatBudgetInstance.computableInPolyTime_isValidBool.comp hI)
      (rat_le' ((computableInPolyTime_rat_listSum' computableInPolyTime_ratColMaxAlloc).comp hI) hB)
  refine ⟨dec, hdec, fun M => ?_⟩
  simp only [mem_minBudgetSatAll_iff, dec, Bool.and_eq_true,
    RatBudgetInstance.isValidBool_eq_true_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨hv, hmb⟩
    refine ⟨hv, ?_⟩
    have hle : (M.inst.toRealInstance hv).minTotalBudget (M.inst.numProjects : ℝ) ≤
        (M.budget : ℝ) := ((M.inst.toRealInstance hv).minTotalBudget_le_iff le_rfl).mpr hmb
    rw [← (ratColMaxAlloc_eq_colMaxAlloc hv).2.2] at hle
    exact_mod_cast hle
  · rintro ⟨hv, hle⟩
    refine ⟨hv, ((M.inst.toRealInstance hv).minTotalBudget_le_iff le_rfl).mp ?_⟩
    rw [← (ratColMaxAlloc_eq_colMaxAlloc hv).2.2]
    exact_mod_cast hle

/-! ### Normalized unary-indexed simple graphs & padded reductions from VC / IS -/

/-- Canonical list of undirected edges `(u, v)` with `0 ≤ u < v < G.distinctVertices.length`
representing `G.induced`. -/
def graphIndexEdges (G : Graph) : List (ℕ × ℕ) :=
  let vs := G.distinctVertices
  let n := vs.length
  (List.range n).flatMap fun u =>
    ((List.range n).filter fun v =>
      decide (u < v) && G.adjBool (vs.getD u 0) (vs.getD v 0)).map fun v => (u, v)

theorem mem_graphIndexEdges {G : Graph} {e : ℕ × ℕ} :
    e ∈ graphIndexEdges G ↔
      e.1 < e.2 ∧ e.2 < G.distinctVertices.length ∧
        G.toSimpleGraph.Adj (G.distinctVertices.getD e.1 0) (G.distinctVertices.getD e.2 0) := by
  rcases e with ⟨u, v⟩
  simp only [graphIndexEdges, List.mem_flatMap, List.mem_range, List.mem_map, List.mem_filter,
    Bool.and_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨u', _, v', ⟨hv', hlt, hadj⟩, rfl, rfl⟩
    exact ⟨hlt, hv', hadj⟩
  · rintro ⟨hlt, hv, hadj⟩
    exact ⟨u, hlt.trans hv, v, ⟨hv, hlt, hadj⟩, rfl, rfl⟩

theorem computableInPolyTime_graphIndexEdges :
    ComputableInPolyTime graphIndexEdges encGraph (encList (encPair encUnary encUnary)) := by
  unfold graphIndexEdges
  have hvs := Graph.computableInPolyTime_distinctVertices
  have hn : ComputableInPolyTime (fun G : Graph => G.distinctVertices.length) encGraph encUnary :=
    (length_list encNat).comp hvs
  refine flatMapWithInput (range.comp hn) ?_
  have hG1 := fst encGraph encUnary
  have hu1 := snd encGraph encUnary
  have hflt : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        (List.range p.1.distinctVertices.length).filter fun v =>
          decide (p.2 < v) &&
            p.1.adjBool (p.1.distinctVertices.getD p.2 0) (p.1.distinctVertices.getD v 0))
      (encPair encGraph encUnary) (encList encUnary) := by
    refine filterWithInput (range.comp (hn.comp hG1)) ?_
    have hG2 := (fst (encPair encGraph encUnary) encUnary).fst'
    have hu2 := (fst (encPair encGraph encUnary) encUnary).snd'
    have hv2 := snd (encPair encGraph encUnary) encUnary
    have hvu := listGetDWithInput (hvs.comp hG2) hu2 0
    have hvv := listGetDWithInput (hvs.comp hG2) hv2 0
    exact bool_and' (unary_lt' hu2 hv2) (Graph.computableInPolyTime_adjBool_comp hG2 hvu hvv)
  exact mapWithInput hflt ((hu1.comp (fst _ _)).prod (snd _ _))

/-- Vertex cover predicate on a normalized `n`-vertex edge list `es`. -/
@[expose]
def IndexedVC (n : ℕ) (es : List (ℕ × ℕ)) (k : ℕ) : Prop :=
  k ≤ n ∧ ∃ S : Finset (Fin n), S.card ≤ k ∧
    ∀ e ∈ es, ∀ (hu : e.1 < n) (hv : e.2 < n), ⟨e.1, hu⟩ ∈ S ∨ ⟨e.2, hv⟩ ∈ S

/-- Exact equivalence between `Cslib.Complexity.VertexCover` and `IndexedVC`. -/
private lemma mem_VertexCover_iff_indexedVC (x : VertexCoverInstance) :
    x ∈ VertexCover ↔
      IndexedVC x.graph.distinctVertices.length (graphIndexEdges x.graph) x.k := by
  classical
  set G := x.graph
  set vs := G.distinctVertices
  set n := vs.length
  rw [mem_VertexCover_iff_exists_card_le, ← G.length_distinctVertices]
  refine and_congr_right fun _ => ?_
  have hnodup : vs.Nodup := G.nodup_distinctVertices
  let toVert : Fin n ↪ ℕ :=
    ⟨fun i => vs.getD i.val 0, fun i j h => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt,
        List.getElem?_eq_getElem j.isLt, Option.getD_some] at h
      exact Fin.ext ((hnodup.getElem_inj_iff (hi := i.isLt) (hj := j.isLt)).mp h)⟩
  constructor
  · rintro ⟨T, hTV, hcov, hcard⟩
    let S : Finset (Fin n) := Finset.univ.filter fun i : Fin n => toVert i ∈ T
    have hmap_sub : S.map toVert ⊆ T := by
      intro w hw
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hw
      exact (Finset.mem_filter.mp hi).2
    refine ⟨S, by rw [← Finset.card_map toVert]; exact (Finset.card_le_card hmap_sub).trans hcard,
      fun e he hu hv => ?_⟩
    obtain ⟨_, _, hadj⟩ := mem_graphIndexEdges.mp he
    have hmu : vs.getD e.1 0 ∈ G.vertices := G.mem_distinctVertices.mp (by
      have hu' : e.1 < vs.length := hu
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu', Option.getD_some]
      exact List.getElem_mem hu')
    have hmv : vs.getD e.2 0 ∈ G.vertices := G.mem_distinctVertices.mp (by
      have hv' : e.2 < vs.length := hv
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv', Option.getD_some]
      exact List.getElem_mem hv')
    rcases hcov _ hmu _ hmv hadj with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  · rintro ⟨S, hcard, hcov⟩
    refine ⟨S.map toVert, ?_, ?_, by rw [Finset.card_map]; exact hcard⟩
    · intro w hw
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hw
      have hi' : i.val < vs.length := i.isLt
      exact G.mem_distinctVertices.mp (by
        change vs.getD i.val 0 ∈ vs
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some]
        exact List.getElem_mem hi')
    · intro u hu v hv hadj
      obtain ⟨iu, hiu, rfl⟩ := List.getElem_of_mem (G.mem_distinctVertices.mpr hu)
      obtain ⟨iv, hiv, rfl⟩ := List.getElem_of_mem (G.mem_distinctVertices.mpr hv)
      have hne : iu ≠ iv := fun h => by subst h; exact hadj.ne rfl
      have hgu : vs.getD iu 0 = G.distinctVertices[iu] := by
        change vs.getD iu 0 = vs[iu]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiu, Option.getD_some]
      have hgv : vs.getD iv 0 = G.distinctVertices[iv] := by
        change vs.getD iv 0 = vs[iv]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiv, Option.getD_some]
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hmem : (iu, iv) ∈ graphIndexEdges G :=
          mem_graphIndexEdges.mpr ⟨hlt, hiv, by rwa [hgu, hgv]⟩
        rcases hcov (iu, iv) hmem hiu hiv with h1 | h2
        · exact Or.inl (hgu ▸ Finset.mem_map_of_mem toVert h1)
        · exact Or.inr (hgv ▸ Finset.mem_map_of_mem toVert h2)
      · have hmem : (iv, iu) ∈ graphIndexEdges G :=
          mem_graphIndexEdges.mpr ⟨hgt, hiu, by rw [hgv, hgu]; exact hadj.symm⟩
        rcases hcov (iv, iu) hmem hiv hiu with h1 | h2
        · exact Or.inr (hgv ▸ Finset.mem_map_of_mem toVert h1)
        · exact Or.inl (hgu ▸ Finset.mem_map_of_mem toVert h2)

/-- Disjoint-edge padding of a normalized graph `(n, es)` by `p` fresh matching edges
`(n + 2t, n + 2t + 1)` (`0 ≤ t < p`). -/
private def padVCEdges (n : ℕ) (es : List (ℕ × ℕ)) (p : ℕ) : List (ℕ × ℕ) :=
  es ++ (List.range p).map fun t => (n + 2 * t, n + 2 * t + 1)

private lemma padVCEdges_wf {n p : ℕ} {es : List (ℕ × ℕ)} (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    ∀ e ∈ padVCEdges n es p, e.1 < e.2 ∧ e.2 < n + 2 * p := by
  intro e he
  rcases List.mem_append.mp he with h1 | h2
  · obtain ⟨a, b⟩ := hes e h1; exact ⟨a, by omega⟩
  · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h2
    have htl : t < p := List.mem_range.mp ht
    exact ⟨by omega, by omega⟩

private lemma indexedVC_padVCEdges_iff_of_wf {n k p : ℕ} {es : List (ℕ × ℕ)} (hk : k ≤ n)
    (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    IndexedVC (n + 2 * p) (padVCEdges n es p) (k + p) ↔ IndexedVC n es k := by
  classical
  let leftEmb : Fin n ↪ Fin (n + 2 * p) :=
    ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
  constructor
  · rintro ⟨_, S', hcard', hcov'⟩
    let matchFn : Fin p → Fin (n + 2 * p) := fun t =>
      if (⟨n + 2 * t.val, by omega⟩ : Fin (n + 2 * p)) ∈ S' then
        ⟨n + 2 * t.val, by omega⟩
      else
        ⟨n + 2 * t.val + 1, by omega⟩
    have hmatch_val : ∀ t : Fin p,
        (matchFn t).val = n + 2 * t.val ∨ (matchFn t).val = n + 2 * t.val + 1 := fun t => by
      dsimp [matchFn]; split_ifs <;> simp
    let matchEmb : Fin p ↪ Fin (n + 2 * p) :=
      ⟨matchFn, fun a b h => Fin.ext (by
        have hv := congrArg Fin.val h
        rcases hmatch_val a with ha | ha <;> rcases hmatch_val b with hb | hb <;> omega)⟩
    let S : Finset (Fin n) := Finset.univ.filter fun i => leftEmb i ∈ S'
    have hsub : S.map leftEmb ∪ Finset.univ.map matchEmb ⊆ S' := by
      intro w hw
      rcases Finset.mem_union.mp hw with h1 | h2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp h1
        exact (Finset.mem_filter.mp hi).2
      · obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp h2
        change matchFn t ∈ S'
        dsimp [matchFn]
        split_ifs with hmem
        · exact hmem
        · have hedge : (n + 2 * t.val, n + 2 * t.val + 1) ∈ padVCEdges n es p :=
            List.mem_append_right _ (List.mem_map.mpr ⟨t.val, List.mem_range.mpr t.isLt, rfl⟩)
          exact (hcov' _ hedge (by omega) (by omega)).resolve_left hmem
    have hdisj : Disjoint (S.map leftEmb) (Finset.univ.map matchEmb) := by
      rw [Finset.disjoint_left]
      intro w h1 h2
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp h1
      obtain ⟨t, _, heq⟩ := Finset.mem_map.mp h2
      have hv : (matchFn t).val = i.val := congrArg Fin.val heq
      have := i.isLt
      rcases hmatch_val t with ht | ht <;> omega
    have hScard : S.card + p ≤ k + p := by
      calc
        S.card + p = (S.map leftEmb ∪ Finset.univ.map matchEmb).card := by
          rw [Finset.card_union_of_disjoint hdisj, Finset.card_map, Finset.card_map,
            Finset.card_univ, Fintype.card_fin]
        _ ≤ S'.card := Finset.card_le_card hsub
        _ ≤ k + p := hcard'
    refine ⟨hk, S, by omega, fun e he hu hv => ?_⟩
    rcases hcov' e (List.mem_append_left _ he) (by omega) (by omega) with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩)
  · rintro ⟨_, S, hcard, hcov⟩
    let padEmb : Fin p ↪ Fin (n + 2 * p) :=
      ⟨fun t => ⟨n + 2 * t.val, by omega⟩,
        fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
    let S' : Finset (Fin (n + 2 * p)) := S.map leftEmb ∪ Finset.univ.map padEmb
    have hcard' : S'.card ≤ k + p :=
      (Finset.card_union_le _ _).trans (by simp; omega)
    refine ⟨by omega, S', hcard', fun e he _ _ => ?_⟩
    rcases List.mem_append.mp he with h1 | h2
    · obtain ⟨hlt, hv⟩ := hes e h1
      rcases hcov e h1 (hlt.trans hv) hv with ha | hb
      · exact Or.inl (Finset.mem_union_left _ (Finset.mem_map_of_mem leftEmb ha))
      · exact Or.inr (Finset.mem_union_left _ (Finset.mem_map_of_mem leftEmb hb))
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.mp h2
      exact Or.inl (Finset.mem_union_right _
        (Finset.mem_map.mpr ⟨⟨t, List.mem_range.mp ht⟩, Finset.mem_univ _, rfl⟩))

private lemma not_indexedVC_matching (p : ℕ) :
    ¬ IndexedVC (2 * (p + 1)) (padVCEdges 0 [] (p + 1)) p := by
  classical
  rintro ⟨_, S', hcard', hcov'⟩
  let matchFn : Fin (p + 1) → Fin (2 * (p + 1)) := fun t =>
    if (⟨2 * t.val, by omega⟩ : Fin (2 * (p + 1))) ∈ S' then
      ⟨2 * t.val, by omega⟩
    else
      ⟨2 * t.val + 1, by omega⟩
  have hmatch_val : ∀ t : Fin (p + 1),
      (matchFn t).val = 2 * t.val ∨ (matchFn t).val = 2 * t.val + 1 := fun t => by
    dsimp [matchFn]; split_ifs <;> simp
  let matchEmb : Fin (p + 1) ↪ Fin (2 * (p + 1)) :=
    ⟨matchFn, fun a b h => Fin.ext (by
      have hv := congrArg Fin.val h
      rcases hmatch_val a with ha | ha <;> rcases hmatch_val b with hb | hb <;> omega)⟩
  have hsub : Finset.univ.map matchEmb ⊆ S' := by
    intro w hw
    obtain ⟨t, _, rfl⟩ := Finset.mem_map.mp hw
    change matchFn t ∈ S'
    dsimp [matchFn]
    split_ifs with hmem
    · exact hmem
    · have hedge : (0 + 2 * t.val, 0 + 2 * t.val + 1) ∈ padVCEdges 0 [] (p + 1) :=
        List.mem_append_right _ (List.mem_map.mpr ⟨t.val, List.mem_range.mpr t.isLt, rfl⟩)
      simp only [zero_add] at hedge
      exact (hcov' _ hedge (by omega) (by omega)).resolve_left hmem
  have hc := (Finset.card_le_card hsub).trans hcard'
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hc
  omega

/-- Packaged polynomial-time preprocessor `normVC p : VertexCoverInstance → (ℕ × ℕ) × List (ℕ × ℕ)`
returning `((N', k'), es')` in unary encoding such that `p ≤ k' ≤ N'`, `2 * p ≤ N'`, `es'` is a
nonempty well-formed edge list on `Fin N'`, and `x ∈ VertexCover ↔ IndexedVC N' es' k'`. -/
def normVC (p : ℕ) (x : VertexCoverInstance) : (ℕ × ℕ) × List (ℕ × ℕ) :=
  let n := x.graph.distinctVertices.length
  let kmin := Cslib.BitString.boundedBinaryValue n (encNat x.k).reverse
  if kmin == x.k then
    ((n + 2 * p, kmin + p), padVCEdges n (graphIndexEdges x.graph) p)
  else
    ((2 * (p + 1), p), padVCEdges 0 [] (p + 1))

/-- Unary multi-tape Turing machine encoding of a normalized graph `((N', k'), es')`. -/
abbrev encNormGraph : ((ℕ × ℕ) × List (ℕ × ℕ)) ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encList (encPair encUnary encUnary))

theorem computableInPolyTime_normVC (p : ℕ) :
    ComputableInPolyTime (normVC p) encVertexCoverInstance encNormGraph := by
  unfold normVC
  have hG : ComputableInPolyTime VertexCoverInstance.graph encVertexCoverInstance encGraph :=
    encVertexCoverInstance_graph_polyTime id'
  have hk : ComputableInPolyTime VertexCoverInstance.k encVertexCoverInstance encNat :=
    encVertexCoverInstance_k_polyTime id'
  have hn : ComputableInPolyTime
      (fun x : VertexCoverInstance => x.graph.distinctVertices.length)
      encVertexCoverInstance encUnary :=
    (length_list encNat).comp (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hkmin : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length (encNat x.k).reverse)
      encVertexCoverInstance encUnary :=
    bitsBoundedBinaryValueWithInput hn (bitsReverse.comp (encoding_comp hk))
  have hcond := ComputableInPolyTime.beq (unary_to_binary.comp hkmin) hk
  have hpad : ComputableInPolyTime
      (fun x : VertexCoverInstance => padVCEdges x.graph.distinctVertices.length
        (graphIndexEdges x.graph) p)
      encVertexCoverInstance (encList (encPair encUnary encUnary)) := by
    unfold padVCEdges
    refine listAppend' (computableInPolyTime_graphIndexEdges.comp hG) ?_
    refine mapWithInput (range.comp (const p)) ?_
    have hn' := hn.comp (fst encVertexCoverInstance encUnary)
    have ht := snd encVertexCoverInstance encUnary
    have h2t := unary_mul' (const 2) ht
    exact (unary_add' hn' h2t).prod (unary_add' (unary_add' hn' h2t) (const 1))
  have hthen : ComputableInPolyTime
      (fun x : VertexCoverInstance =>
        ((x.graph.distinctVertices.length + 2 * p,
          Cslib.BitString.boundedBinaryValue x.graph.distinctVertices.length (encNat x.k).reverse +
            p),
          padVCEdges x.graph.distinctVertices.length (graphIndexEdges x.graph) p))
      encVertexCoverInstance encNormGraph :=
    ((unary_add' hn (const (2 * p))).prod (unary_add' hkmin (const p))).prod hpad
  exact ite hcond hthen (const ((2 * (p + 1), p), padVCEdges 0 [] (p + 1)))

theorem normVC_spec (p : ℕ) (x : VertexCoverInstance) :
    let ((N, k), es) := normVC p x
    p ≤ k ∧ k ≤ N ∧ 2 * p ≤ N ∧ p ≤ es.length ∧
      (∀ e ∈ es, e.1 < e.2 ∧ e.2 < N) ∧
      (x ∈ VertexCover ↔ IndexedVC N es k) := by
  unfold normVC
  set n := x.graph.distinctVertices.length
  have hkmin_eq : Cslib.BitString.boundedBinaryValue n (encNat x.k).reverse = min n x.k := by
    rw [encNat_apply, Cslib.BitString.boundedBinaryValue_eq,
      Cslib.BitString.binaryValue_reverse_bits]
  have hes_wf : ∀ e ∈ graphIndexEdges x.graph, e.1 < e.2 ∧ e.2 < n :=
    fun _ he => ⟨(mem_graphIndexEdges.mp he).1, (mem_graphIndexEdges.mp he).2.1⟩
  dsimp only
  by_cases hle : x.k ≤ n
  · have hmin : min n x.k = x.k := Nat.min_eq_right hle
    have hbeq : (Cslib.BitString.boundedBinaryValue n (encNat x.k).reverse == x.k) = true :=
      beq_iff_eq.mpr (hkmin_eq.trans hmin)
    rw [ite_eq_left hbeq, hkmin_eq, hmin]
    dsimp only
    refine ⟨by omega, by omega, by omega, by simp [padVCEdges], padVCEdges_wf hes_wf, ?_⟩
    rw [mem_VertexCover_iff_indexedVC]
    exact (indexedVC_padVCEdges_iff_of_wf hle hes_wf).symm
  · have hbeq : (Cslib.BitString.boundedBinaryValue n (encNat x.k).reverse == x.k) = false := by
      rw [hkmin_eq, beq_eq_false_iff_ne]; omega
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
    refine ⟨le_rfl, by omega, by omega, by simp [padVCEdges],
      by simpa using padVCEdges_wf (n := 0) (es := []) (p := p + 1) (fun _ h => nomatch h), ?_⟩
    refine iff_of_false ?_ (not_indexedVC_matching p)
    rw [mem_VertexCover_iff_indexedVC]
    exact fun h => hle h.1

/-! ### Helper for exact row sums of two-hot + constant demand vectors -/

theorem list_sum_range_twoHot (N u v : ℕ) (hu : u < v) (hv : v < N) (a b : ℚ) :
    ((List.range N).map fun j => if j == u || j == v then a else b).sum =
      2 * a + ((N - 2 : ℕ) : ℚ) * b := by
  classical
  have hsum_fin :
      ((List.range N).map fun j => if j == u || j == v then a else b).sum =
        ∑ j : Fin N, (if j.val = u ∨ j.val = v then a else b) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => if j = u ∨ j = v then a else b)]
    have haux : ∀ m : ℕ,
        ((List.range m).map fun j => if j == u || j == v then a else b).sum =
          ∑ j ∈ Finset.range m, (if j = u ∨ j = v then a else b) := by
      intro m; induction m with
      | zero => simp
      | succ r ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
        simp [Bool.or_eq_true, beq_iff_eq]
    exact haux N
  rw [hsum_fin]
  let fu : Fin N := ⟨u, hu.trans hv⟩
  let fv : Fin N := ⟨v, hv⟩
  have hne : fu ≠ fv := fun h => by have := congrArg Fin.val h; dsimp [fu, fv] at this; omega
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ fu),
    ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ fv⟩)]
  have hrest :
      ∑ j ∈ (Finset.univ.erase fu).erase fv, (if j.val = u ∨ j.val = v then a else b) =
        ((N - 2 : ℕ) : ℚ) * b := by
    have hcongr :
        ∑ j ∈ (Finset.univ.erase fu).erase fv, (if j.val = u ∨ j.val = v then a else b) =
          ∑ _j ∈ (Finset.univ.erase fu).erase fv, b := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjv : j.val ≠ v := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hju : j.val ≠ u := fun h =>
        (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1 (Fin.ext h)
      simp [hju, hjv]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard : ((Finset.univ.erase fu).erase fv).card = N - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ fv⟩),
        Finset.card_erase_of_mem (Finset.mem_univ fu), Finset.card_univ, Fintype.card_fin]
      omega
    rw [hcard]
  rw [hrest]
  simp only [fu, fv, true_or, or_true, ↓reduceIte]
  ring

/-! ### Section 4.1: Theorem 4 (`ALL-AGENTS-SAT(m - 1)` is strongly NP-complete) -/

/-- Polynomial-time reduction from `VertexCover` to `AllAgentsSatAllButOne` in unary numerical
encoding (`techreport.tex:851-858`). -/
def reduceVCToAllButOne (x : VertexCoverInstance) : RatBudgetInstance :=
  let ((N, k), es) := normVC 2 x
  { numProjects := N
    demands := es.map fun e =>
      (List.range N).map fun j => if j == e.1 || j == e.2 then (1 : ℚ) / (k : ℚ) else 0 }

/-- `reduceVCToAllButOne` runs in polynomial time from `encVertexCoverInstance` to
`encRatBudgetUnary`. -/
theorem computableInPolyTime_reduceVCToAllButOne :
    ComputableInPolyTime reduceVCToAllButOne encVertexCoverInstance encRatBudgetUnary := by
  have hbuild : ComputableInPolyTime
      (fun g : (ℕ × ℕ) × List (ℕ × ℕ) =>
        (⟨g.1.1, g.2.map fun e =>
          (List.range g.1.1).map fun j =>
            if j == e.1 || j == e.2 then (1 : ℚ) / (g.1.2 : ℚ) else (0 : ℚ) / (1 : ℚ)⟩
          : RatBudgetInstance))
      encNormGraph encRatBudgetUnary := by
    have hN : ComputableInPolyTime (fun g : (ℕ × ℕ) × List (ℕ × ℕ) => g.1.1)
        encNormGraph encUnary := (fst _ _).fst'
    have hes : ComputableInPolyTime (fun g : (ℕ × ℕ) × List (ℕ × ℕ) => g.2)
        encNormGraph (encList (encPair encUnary encUnary)) := snd _ _
    refine encRatBudgetUnary_mk_polyTime hN (mapWithInput hes ?_)
    let enc1 := encPair encNormGraph (encPair encUnary encUnary)
    have hN1 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ) => p.1.1.1)
        enc1 encUnary := (fst _ _).fst'.fst'
    refine mapWithInput (range.comp hN1) ?_
    let enc2 := encPair enc1 encUnary
    have hj : ComputableInPolyTime (fun q : (((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => q.2)
        enc2 encUnary := snd _ _
    have hu : ComputableInPolyTime (fun q : (((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => q.1.2.1)
        enc2 encUnary := (fst _ _).snd'.fst'
    have hv : ComputableInPolyTime (fun q : (((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => q.1.2.2)
        enc2 encUnary := (fst _ _).snd'.snd'
    have hk2 : ComputableInPolyTime
        (fun q : (((ℕ × ℕ) × List (ℕ × ℕ)) × (ℕ × ℕ)) × ℕ => q.1.1.1.2)
        enc2 encUnary := (fst _ _).fst'.fst'.snd'
    exact ite (bool_or' (unary_beq hj hu) (unary_beq hj hv))
      (computableInPolyTime_ratUnary_divNat' (const 1) hk2)
      (computableInPolyTime_ratUnary_divNat' (const 0) (const 1))
  exact (hbuild.comp (computableInPolyTime_normVC 2)).of_enc_eq fun x => by
    simp [reduceVCToAllButOne]

/-- Correctness of `reduceVCToAllButOne` (`techreport.tex:853-857`). -/
theorem reduceVCToAllButOne_mem_iff (x : VertexCoverInstance) :
    reduceVCToAllButOne x ∈ AllAgentsSatAllButOne ↔ x ∈ VertexCover := by
  classical
  have hspec := normVC_spec 2 x
  rcases hnv : normVC 2 x with ⟨⟨N, k⟩, es⟩
  simp only [hnv] at hspec
  rcases hspec with ⟨hk2, hkN, hN4, _, hes_wf, hvc_iff⟩
  have hm_eq : (reduceVCToAllButOne x).numProjects = N := by simp [reduceVCToAllButOne, hnv]
  have hvalid : (reduceVCToAllButOne x).IsValid := by
    intro row hrow
    simp only [reduceVCToAllButOne, hnv, List.mem_map] at hrow ⊢
    obtain ⟨e, he, rfl⟩ := hrow
    obtain ⟨hlt, hv⟩ := hes_wf e he
    refine ⟨by simp, fun q hq => ?_, ?_⟩
    · obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
      split_ifs <;> positivity
    · rw [list_sum_range_twoHot N e.1 e.2 hlt hv, mul_zero, add_zero, mul_one_div]
      refine (div_le_one (by positivity)).mpr ?_
      exact_mod_cast hk2
  have hkr : (0 : ℝ) < (k : ℝ) := by positivity
  rw [hvc_iff]
  constructor
  · rintro ⟨hv, _, xalloc, ⟨hxa, hxb⟩, hsat⟩
    let toI : Fin N ↪ Fin (reduceVCToAllButOne x).numProjects :=
      ⟨fun u => ⟨u.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
    let S : Finset (Fin N) := Finset.univ.filter fun j : Fin N => (1 : ℝ) / (k : ℝ) ≤ xalloc (toI j)
    have hcard : S.card ≤ k := by
      have hmul : (S.card : ℝ) * (1 / (k : ℝ)) ≤ 1 := by
        calc
          (S.card : ℝ) * (1 / (k : ℝ)) = ∑ _j ∈ S, ((1 : ℝ) / (k : ℝ)) := by simp
          _ ≤ ∑ j ∈ S, xalloc (toI j) := Finset.sum_le_sum fun j hj => (Finset.mem_filter.mp hj).2
          _ = ∑ j ∈ S.map toI, xalloc j := (Finset.sum_map S toI xalloc).symm
          _ ≤ ∑ j, xalloc j := Finset.sum_le_univ_sum_of_nonneg hxa
          _ = totalBudget xalloc := (totalBudget_eq_sum xalloc).symm
          _ ≤ 1 := hxb
      have hsr : (S.card : ℝ) ≤ (k : ℝ) := by
        rw [mul_one_div, div_le_one hkr] at hmul; exact hmul
      exact_mod_cast hsr
    refine ⟨hkN, S, hcard, fun e he hu hv_lt => ?_⟩
    obtain ⟨idx, hidx, he_eq⟩ := List.getElem_of_mem he
    have hna : idx < (reduceVCToAllButOne x).numAgents := by
      simpa [RatBudgetInstance.numAgents_eq_length, reduceVCToAllButOne, hnv] using hidx
    have hsi := hsat ⟨idx, hna⟩
    rw [BudgetDivisionInstance.satisfies_iff_covers, Nat.cast_one, covers_allButOne_iff] at hsi
    by_contra hboth
    push Not at hboth
    let ju : Fin (reduceVCToAllButOne x).numProjects := toI ⟨e.1, hu⟩
    let jv : Fin (reduceVCToAllButOne x).numProjects := toI ⟨e.2, hv_lt⟩
    have h1 : xalloc ju < 1 / (k : ℝ) :=
      not_le.mp fun hle => hboth.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    have h2 : xalloc jv < 1 / (k : ℝ) :=
      not_le.mp fun hle => hboth.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
    have hjuv : ju ≠ jv := fun h => (hes_wf e he).1.ne (congrArg Fin.val h)
    have hdem_at : ∀ t (ht : t < N), t = e.1 ∨ t = e.2 →
        ((reduceVCToAllButOne x).toRealInstance hv).demand ⟨idx, hna⟩ (toI ⟨t, ht⟩) =
          1 / (k : ℝ) := by
      intro t ht hte
      rw [RatBudgetInstance.toRealInstance_demand,
        RatBudgetInstance.demandAt_eq_getElem hv hna (by dsimp [toI]; omega)]
      have hte' : (toI ⟨t, ht⟩).val = e.1 ∨ (toI ⟨t, ht⟩).val = e.2 := hte
      simp only [reduceVCToAllButOne, hnv, he_eq, List.getElem_map, List.getElem_range,
        Bool.or_eq_true, beq_iff_eq]
      split_ifs with hc
      · simp
      · exact absurd hte' hc
    have hsub : ({ju, jv} : Finset _) ⊆ Finset.univ.filter (fun j =>
        xalloc j < ((reduceVCToAllButOne x).toRealInstance hv).demand ⟨idx, hna⟩ j) := by
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hdem_at e.1 hu (Or.inl rfl)]⟩
      · rw [Finset.mem_singleton.mp hj']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [hdem_at e.2 hv_lt (Or.inr rfl)]⟩
    have hc := (Finset.card_le_card hsub).trans hsi
    rw [Finset.card_pair hjuv] at hc
    omega
  · rintro ⟨_, S, hcard, hcov⟩
    refine ⟨hvalid, by omega, ?_⟩
    let xalloc : Fin (reduceVCToAllButOne x).numProjects → ℝ := fun j =>
      if (⟨j.val, by have := j.isLt; omega⟩ : Fin N) ∈ S then (1 : ℝ) / (k : ℝ) else 0
    have hxa : IsAllocation xalloc := fun j => by dsimp [xalloc]; split_ifs <;> positivity
    have hxb : totalBudget xalloc ≤ 1 := by
      rw [totalBudget_eq_sum]
      let eqv : Fin (reduceVCToAllButOne x).numProjects ≃ Fin N := finCongr hm_eq
      have hsum_eq : ∑ j, xalloc j = (S.card : ℝ) * (1 / (k : ℝ)) := by
        rw [← Equiv.sum_comp eqv.symm]; simp [xalloc, eqv]
      rw [hsum_eq, mul_one_div, div_le_one hkr]
      exact_mod_cast hcard
    refine ⟨xalloc, ⟨hxa, hxb⟩, fun i => ?_⟩
    rw [BudgetDivisionInstance.satisfies_iff_covers, Nat.cast_one, covers_allButOne_iff]
    have hi_es : i.val < es.length := by
      simpa [RatBudgetInstance.numAgents_eq_length, reduceVCToAllButOne, hnv] using i.isLt
    let e := es[i.val]
    obtain ⟨hlt, hv_lt⟩ := hes_wf e (List.getElem_mem hi_es)
    have hu_lt : e.1 < N := hlt.trans hv_lt
    have hdem_j : ∀ j : Fin (reduceVCToAllButOne x).numProjects,
        ((reduceVCToAllButOne x).toRealInstance hvalid).demand i j =
          if j.val = e.1 ∨ j.val = e.2 then (1 : ℝ) / (k : ℝ) else 0 := by
      intro j
      rw [RatBudgetInstance.toRealInstance_demand,
        RatBudgetInstance.demandAt_eq_getElem hvalid i.isLt j.isLt]
      simp only [reduceVCToAllButOne, hnv, List.getElem_map, List.getElem_range, Bool.or_eq_true,
        beq_iff_eq]
      split_ifs <;> simp
    rcases hcov e (List.getElem_mem hi_es) hu_lt hv_lt with hSu | hSv
    · let bad : Fin (reduceVCToAllButOne x).numProjects := ⟨e.2, by omega⟩
      refine (Finset.card_le_card (t := {bad}) fun j hj => ?_).trans (by simp)
      have hlt_j := (Finset.mem_filter.mp hj).2
      rw [hdem_j j] at hlt_j
      by_cases hje : j.val = e.1 ∨ j.val = e.2
      · rcases hje with h1 | h2
        · exfalso; simp [xalloc, hSu, h1] at hlt_j
        · exact Finset.mem_singleton.mpr (Fin.ext h2)
      · rw [ite_eq_right hje] at hlt_j; linarith [hxa j]
    · let bad : Fin (reduceVCToAllButOne x).numProjects := ⟨e.1, by omega⟩
      refine (Finset.card_le_card (t := {bad}) fun j hj => ?_).trans (by simp)
      have hlt_j := (Finset.mem_filter.mp hj).2
      rw [hdem_j j] at hlt_j
      by_cases hje : j.val = e.1 ∨ j.val = e.2
      · rcases hje with h1 | h2
        · exact Finset.mem_singleton.mpr (Fin.ext h1)
        · exfalso; simp [xalloc, hSv, h2] at hlt_j
      · rw [ite_eq_right hje] at hlt_j; linarith [hxa j]

/-- **Theorem 4 (strong NP-completeness)** (`\label{thm:mminus1h}`, `techreport.tex:847-849`):
`ALL-AGENTS-SAT(m - 1)` is strongly NP-complete (i.e., `NPComplete` under the unary numerical
encoding `encRatBudgetUnary`). -/
theorem allAgentsSatAllButOne_strongly_npComplete :
    NPComplete encRatBudgetUnary AllAgentsSatAllButOne :=
  ⟨(mem_NP_allAgentsSatAllBut 1).2,
    VertexCover_npHard.trans
      ⟨reduceVCToAllButOne, computableInPolyTime_reduceVCToAllButOne,
        fun x => (reduceVCToAllButOne_mem_iff x).symm⟩⟩

/-- **Theorem 4 (binary NP-completeness)** (`\label{thm:mminus1h}`, `techreport.tex:847-849`):
`ALL-AGENTS-SAT(m - 1)` is NP-complete under standard binary rational encoding. -/
theorem allAgentsSatAllButOne_npComplete :
    NPComplete encRatBudgetInstance AllAgentsSatAllButOne :=
  ⟨(mem_NP_allAgentsSatAllBut 1).1,
    npHard_binary_of_unary allAgentsSatAllButOne_strongly_npComplete.2⟩

/-! ### Section 4.3: Theorem 6 (`ALL-AGENTS-SAT(m - c)` is strongly NP-complete on tight instances)
-/

/-- Polynomial-time reduction from `VertexCover` to tight `ALL-AGENTS-SAT(m - c)` for any fixed
`c ≥ 2` (`techreport.tex:1042-1070`): creates `m = N + (c - 1) |E|` projects and `|E|` tight agents,
each demanding `1 / k` on its two edge endpoints and `(k - 2) / ((c - 1) k) > 1 / k` on its `c - 1`
private projects. -/
def reduceVCToTightAllBut (c : ℕ) (x : VertexCoverInstance) : RatBudgetInstance :=
  let ((N, k), es) := normVC (c + 2) x
  let E := es.length
  let cm1 := c - 1
  let m := N + E * cm1
  { numProjects := m
    demands := (List.range E).map fun idx =>
      let e := es.getD idx (0, 0)
      ((List.range N).map fun j => if j == e.1 || j == e.2 then (1 : ℚ) / (k : ℚ) else 0) ++
      ((List.range (E * cm1)).map fun r =>
        if decide (idx * cm1 ≤ r) && decide (r < idx * cm1 + cm1) then
          ((k - 2 : ℕ) : ℚ) / ((cm1 * k : ℕ) : ℚ)
        else 0) }

/-- `reduceVCToTightAllBut c` runs in polynomial time from `encVertexCoverInstance` to
`encRatBudgetUnary`. -/
theorem computableInPolyTime_reduceVCToTightAllBut (c : ℕ) :
    ComputableInPolyTime (reduceVCToTightAllBut c) encVertexCoverInstance encRatBudgetUnary := by
  let cm1 := c - 1
  have hbuild : ComputableInPolyTime
      (fun g : (ℕ × ℕ) × List (ℕ × ℕ) =>
        let N := g.1.1
        let k := g.1.2
        let es := g.2
        let E := es.length
        (⟨N + E * cm1, (List.range E).map fun idx =>
          let e := es.getD idx (0, 0)
          ((List.range N).map fun j =>
            if j == e.1 || j == e.2 then (1 : ℚ) / (k : ℚ) else (0 : ℚ) / (1 : ℚ)) ++
          ((List.range (E * cm1)).map fun r =>
            if decide (idx * cm1 ≤ r) && decide (r < idx * cm1 + cm1) then
              ((k - 2 : ℕ) : ℚ) / ((cm1 * k : ℕ) : ℚ)
            else (0 : ℚ) / (1 : ℚ))⟩ : RatBudgetInstance))
      encNormGraph encRatBudgetUnary := by
    have hN : ComputableInPolyTime (fun g : (ℕ × ℕ) × List (ℕ × ℕ) => g.1.1)
        encNormGraph encUnary := (fst _ _).fst'
    have hes : ComputableInPolyTime (fun g : (ℕ × ℕ) × List (ℕ × ℕ) => g.2)
        encNormGraph (encList (encPair encUnary encUnary)) := snd _ _
    have hE : ComputableInPolyTime (fun g : (ℕ × ℕ) × List (ℕ × ℕ) => g.2.length)
        encNormGraph encUnary := (length_list _).comp hes
    have hEcm := unary_mul' hE (const cm1)
    refine encRatBudgetUnary_mk_polyTime (unary_add' hN hEcm) (mapWithInput (range.comp hE) ?_)
    let enc1 := encPair encNormGraph encUnary
    have hg1 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ => p.1)
        enc1 encNormGraph := fst _ _
    have hidx1 : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ => p.2)
        enc1 encUnary := snd _ _
    have he1 := listGetDWithInput (hes.comp hg1) hidx1 (0, 0)
    have hpart1 : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ =>
          (List.range p.1.1.1).map fun j =>
            if j == (p.1.2.getD p.2 (0, 0)).1 || j == (p.1.2.getD p.2 (0, 0)).2 then
              (1 : ℚ) / (p.1.1.2 : ℚ)
            else (0 : ℚ) / (1 : ℚ))
        enc1 (encList encRatUnary) := by
      refine mapWithInput (range.comp (hN.comp hg1)) ?_
      have hp2 := fst enc1 encUnary
      have hj2 := snd enc1 encUnary
      have he2 := he1.comp hp2
      have hk2 : ComputableInPolyTime (fun q : (((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ => q.1.1.1.2)
          (encPair enc1 encUnary) encUnary := (fst _ _).fst'.fst'.snd'
      exact ite (bool_or' (unary_beq hj2 he2.fst') (unary_beq hj2 he2.snd'))
        (computableInPolyTime_ratUnary_divNat' (const 1) hk2)
        (computableInPolyTime_ratUnary_divNat' (const 0) (const 1))
    have hpart2 : ComputableInPolyTime
        (fun p : ((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ =>
          (List.range (p.1.2.length * cm1)).map fun r =>
            if decide (p.2 * cm1 ≤ r) && decide (r < p.2 * cm1 + cm1) then
              ((p.1.1.2 - 2 : ℕ) : ℚ) / ((cm1 * p.1.1.2 : ℕ) : ℚ)
            else (0 : ℚ) / (1 : ℚ))
        enc1 (encList encRatUnary) := by
      refine mapWithInput (range.comp (hEcm.comp hg1)) ?_
      have hidx2 : ComputableInPolyTime (fun q : (((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ => q.1.2)
          (encPair enc1 encUnary) encUnary := (fst _ _).snd'
      have hr2 := snd enc1 encUnary
      have hk2 : ComputableInPolyTime (fun q : (((ℕ × ℕ) × List (ℕ × ℕ)) × ℕ) × ℕ => q.1.1.1.2)
          (encPair enc1 encUnary) encUnary := (fst _ _).fst'.fst'.snd'
      have hlo := unary_mul' hidx2 (const cm1)
      have hcond := bool_and' (unary_le' hlo hr2) (unary_lt' hr2 (unary_add' hlo (const cm1)))
      exact ite hcond
        (computableInPolyTime_ratUnary_divNat' (unary_sub' hk2 (const 2))
          (unary_mul' (const cm1) hk2))
        (computableInPolyTime_ratUnary_divNat' (const 0) (const 1))
    exact listAppend' hpart1 hpart2
  exact (hbuild.comp (computableInPolyTime_normVC (c + 2))).of_enc_eq fun x => by
    simp [reduceVCToTightAllBut, cm1]

private lemma list_sum_range_block (total start len : ℕ) (hfit : start + len ≤ total) (w : ℚ) :
    ((List.range total).map fun r =>
      if decide (start ≤ r) && decide (r < start + len) then w else 0).sum = (len : ℚ) * w := by
  induction total generalizing len with
  | zero =>
    have hl0 : len = 0 := by omega
    subst hl0; simp
  | succ t ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    by_cases hlt : start + len ≤ t
    · rw [ih len hlt]
      have hfalse : ¬ (start ≤ t ∧ t < start + len) := by omega
      simp [Bool.and_eq_true, hfalse]
    · have heq : start + len = t + 1 := by omega
      rcases len with _ | l
      · have h0 : ∀ r : ℕ, ¬ (start ≤ r ∧ r < start) := by omega
        simp [Bool.and_eq_true, h0]
      · have hfit' : start + l ≤ t := by omega
        have hstep :
            ((List.range t).map fun r =>
              if decide (start ≤ r) && decide (r < start + (l + 1)) then w else 0) =
            ((List.range t).map fun r =>
              if decide (start ≤ r) && decide (r < start + l) then w else 0) := by
          refine List.map_congr_left fun r hr => ?_
          have hrt : r < t := List.mem_range.mp hr
          have hiff : (start ≤ r ∧ r < start + (l + 1)) ↔ (start ≤ r ∧ r < start + l) := by omega
          by_cases hc : start ≤ r ∧ r < start + l
          · simp [hc, hiff.mpr hc]
          · have hc' : ¬ (start ≤ r ∧ r < start + (l + 1)) := fun h => hc (hiff.mp h)
            simp [Bool.and_eq_true, hc, hc']
        rw [hstep, ih l hfit']
        have htrue : start ≤ t ∧ t < start + (l + 1) := by omega
        simp [htrue]
        ring

/-- Correctness of `reduceVCToTightAllBut c` (`techreport.tex:1049-1070`): the output is always
tight and has `m ≥ c`, so membership in `TightAllAgentsSatAllBut c`, `AllAgentsSatAllBut c`, and
`VertexCover` all coincide. -/
theorem reduceVCToTightAllBut_mem_iff {c : ℕ} (hc : 2 ≤ c) (x : VertexCoverInstance) :
    (reduceVCToTightAllBut c x).IsTight ∧
    c ≤ (reduceVCToTightAllBut c x).numProjects ∧
    (reduceVCToTightAllBut c x ∈ TightAllAgentsSatAllBut c ↔ x ∈ VertexCover) ∧
    (reduceVCToTightAllBut c x ∈ AllAgentsSatAllBut c ↔ x ∈ VertexCover) := by
  classical
  have hspec := normVC_spec (c + 2) x
  rcases hnv : normVC (c + 2) x with ⟨⟨N, k⟩, es⟩
  simp only [hnv] at hspec
  rcases hspec with ⟨hkc, hkN, hNc, hE_ge, hes_wf, hvc_iff⟩
  set E := es.length
  set cm1 := c - 1
  set m := N + E * cm1
  have hcm1_pos : 0 < cm1 := by omega
  have hk_pos : 0 < k := by omega
  have hpriv_val : ((k - 2 : ℕ) : ℝ) / ((cm1 * k : ℕ) : ℝ) > (1 : ℝ) / (k : ℝ) := by
    have hkr : (0 : ℝ) < (k : ℝ) := by positivity
    have hcmr : (0 : ℝ) < (cm1 : ℝ) := by positivity
    have hckr : (0 : ℝ) < ((cm1 * k : ℕ) : ℝ) := by positivity
    rw [gt_iff_lt, div_lt_div_iff₀ hkr hckr]
    have hlt_nat : cm1 < k - 2 := by omega
    have hlt_r : (cm1 : ℝ) < ((k - 2 : ℕ) : ℝ) := by exact_mod_cast hlt_nat
    push_cast
    nlinarith
  have hrow_sum : ∀ idx < E,
      (((List.range N).map fun j =>
          if j == (es.getD idx (0, 0)).1 || j == (es.getD idx (0, 0)).2 then (1 : ℚ) / k else 0) ++
       ((List.range (E * cm1)).map fun r =>
          if decide (idx * cm1 ≤ r) && decide (r < idx * cm1 + cm1) then
            ((k - 2 : ℕ) : ℚ) / ((cm1 * k : ℕ) : ℚ) else 0)).sum = 1 := by
    intro idx hidx
    have hge : es.getD idx (0, 0) = es[idx] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
    obtain ⟨hlt, hv⟩ := hes_wf es[idx] (List.getElem_mem hidx)
    rw [List.sum_append, hge, list_sum_range_twoHot N es[idx].1 es[idx].2 hlt hv, mul_zero,
      add_zero, list_sum_range_block (E * cm1) (idx * cm1) cm1 (by
        have h1 : idx + 1 ≤ E := hidx
        calc idx * cm1 + cm1 = (idx + 1) * cm1 := by ring
          _ ≤ E * cm1 := Nat.mul_le_mul_right cm1 h1)]
    have hk_ne : (k : ℚ) ≠ 0 := by positivity
    have hcm_ne : (cm1 : ℚ) ≠ 0 := by positivity
    have hsub : ((k - 2 : ℕ) : ℚ) = (k : ℚ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ k)]; norm_num
    rw [hsub, Nat.cast_mul]
    field_simp
    ring
  set I := reduceVCToTightAllBut c x
  have htight : I.IsTight := by
    refine ⟨fun row hrow => ?_, fun row hrow => ?_⟩
    · simp only [I, reduceVCToTightAllBut, hnv, List.mem_map, List.mem_range] at hrow ⊢
      obtain ⟨idx, hidx, rfl⟩ := hrow
      refine ⟨by simp, fun q hq => ?_, (hrow_sum idx hidx).le⟩
      rcases List.mem_append.mp hq with h1 | h2
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h1; split_ifs <;> positivity
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp h2; split_ifs <;> positivity
    · simp only [I, reduceVCToTightAllBut, hnv, List.mem_map, List.mem_range] at hrow
      obtain ⟨idx, hidx, rfl⟩ := hrow
      exact hrow_sum idx hidx
  have hmc : c ≤ I.numProjects := by
    simp only [I, reduceVCToTightAllBut, hnv]; omega
  have hm_eq : I.numProjects = m := by
    simp [I, reduceVCToTightAllBut, hnv, m, E, cm1]
  have hna_eq : I.numAgents = E := by
    simp [I, RatBudgetInstance.numAgents_eq_length, reduceVCToTightAllBut, hnv, E]
  have hv0 : I.IsValid := htight.1
  have hdem_formula : ∀ (hv : I.IsValid) (idx : Fin E) (j : Fin m)
      (hi : idx.val < I.numAgents) (hj : j.val < I.numProjects),
      (I.toRealInstance hv).demand ⟨idx.val, hi⟩ ⟨j.val, hj⟩ =
        if j.val < N then
          (if j.val = es[idx.val].1 ∨ j.val = es[idx.val].2 then (1 : ℝ) / (k : ℝ) else 0)
        else if idx.val * cm1 ≤ j.val - N ∧ j.val - N < idx.val * cm1 + cm1 then
          ((k - 2 : ℕ) : ℝ) / ((cm1 * k : ℕ) : ℝ)
        else 0 := by
    intro hv idx j hi hj
    rw [RatBudgetInstance.toRealInstance_demand, RatBudgetInstance.demandAt_eq_getElem hv hi hj]
    have hge : es.getD idx.val (0, 0) = es[idx.val] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem idx.isLt]
    simp only [I, reduceVCToTightAllBut, hnv, List.getElem_map, List.getElem_range]
    by_cases hjN : j.val < N
    · rw [List.getElem_append_left (by simp [hjN]), ite_eq_left hjN]
      simp only [List.getElem_map, List.getElem_range, hge, Bool.or_eq_true, beq_iff_eq]
      split_ifs <;> simp
    · rw [List.getElem_append_right (by simp; omega), ite_eq_right hjN]
      simp only [List.length_map, List.length_range, List.getElem_map, List.getElem_range,
        Bool.and_eq_true, decide_eq_true_eq]
      split_ifs <;> simp [cm1]
  have hcore : (I.toRealInstance htight.1).AllAgentsSat ((I.numProjects : ℝ) - (c : ℝ)) ↔
      IndexedVC N es k := by
    constructor
    · rintro ⟨xalloc, ⟨hxa, hxb⟩, hsat⟩
      let y : Fin m → ℝ := fun j => xalloc ⟨j.val, hm_eq.symm ▸ j.isLt⟩
      have hya : ∀ j : Fin m, 0 ≤ y j := fun j => hxa _
      have hyb : ∑ j : Fin m, y j ≤ 1 := by
        have hsum : ∑ j : Fin m, y j = totalBudget xalloc := by
          rw [totalBudget_eq_sum]
          refine Finset.sum_bij (fun j _ => (⟨j.val, hm_eq.symm ▸ j.isLt⟩ : Fin I.numProjects))
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun b _ => ⟨⟨b.val, hm_eq ▸ b.isLt⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        exact hsum.trans_le hxb
      let S₀ : Finset (Fin N) :=
        Finset.univ.filter fun u : Fin N => (1 : ℝ) / (k : ℝ) ≤ y ⟨u.val, by omega⟩
      let pset (idx : Fin E) : Finset (Fin m) :=
        Finset.univ.filter fun j : Fin m =>
          N ≤ j.val ∧ idx.val * cm1 ≤ j.val - N ∧ j.val - N < idx.val * cm1 + cm1
      have hpset_card : ∀ idx : Fin E, (pset idx).card = cm1 := by
        intro idx
        have hfit : idx.val * cm1 + cm1 ≤ E * cm1 := by
          have h1 : idx.val + 1 ≤ E := idx.isLt
          calc idx.val * cm1 + cm1 = (idx.val + 1) * cm1 := by ring
            _ ≤ E * cm1 := Nat.mul_le_mul_right cm1 h1
        rw [← Finset.card_range cm1]
        refine Finset.card_bij (s := pset idx) (t := Finset.range cm1)
          (fun (j : Fin m) _ => j.val - N - idx.val * cm1)
          (fun j hj => by
            have hp : N ≤ j.val ∧ idx.val * cm1 ≤ j.val - N ∧ j.val - N < idx.val * cm1 + cm1 :=
              (Finset.mem_filter.mp hj).2
            exact Finset.mem_range.mpr (by omega))
          (fun a ha b hb h => by
            have pa : N ≤ a.val ∧ idx.val * cm1 ≤ a.val - N ∧ a.val - N < idx.val * cm1 + cm1 :=
              (Finset.mem_filter.mp ha).2
            have pb : N ≤ b.val ∧ idx.val * cm1 ≤ b.val - N ∧ b.val - N < idx.val * cm1 + cm1 :=
              (Finset.mem_filter.mp hb).2
            exact Fin.ext (by omega))
          (fun r hr => by
            have hrl : r < cm1 := Finset.mem_range.mp hr
            refine ⟨⟨N + idx.val * cm1 + r, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only []; omega⟩,
              by simp only []; omega⟩)
      -- Uncovered edges `T`: each must have at least one private project covered!
      let T : Finset (Fin E) := Finset.univ.filter fun idx : Fin E =>
        let e := es[idx.val]
        let hwf := hes_wf e (List.getElem_mem idx.isLt)
        (⟨e.1, hwf.1.trans hwf.2⟩ : Fin N) ∉ S₀ ∧ (⟨e.2, hwf.2⟩ : Fin N) ∉ S₀
      have hT_priv : ∀ idx ∈ T, (1 : ℝ) / (k : ℝ) ≤ ∑ j ∈ pset idx, y j := by
        intro idx hidx
        obtain ⟨hnot1, hnot2⟩ := (Finset.mem_filter.mp hidx).2
        obtain ⟨hlt_e, hv_e⟩ := hes_wf es[idx.val] (List.getElem_mem idx.isLt)
        have hu_e : es[idx.val].1 < N := hlt_e.trans hv_e
        have hsi := hsat ⟨idx.val, hna_eq.symm ▸ idx.isLt⟩
        rw [BudgetDivisionInstance.satisfies_iff_covers, covers_iff] at hsi
        have hpart := coverCount_add_card_lt xalloc
          ((I.toRealInstance htight.1).demand ⟨idx.val, hna_eq.symm ▸ idx.isLt⟩)
        have hfail_le : (Finset.univ.filter fun j : Fin I.numProjects =>
            xalloc j < (I.toRealInstance htight.1).demand ⟨idx.val,
              hna_eq.symm ▸ idx.isLt⟩ j).card ≤
              c := by
          set dvec := (I.toRealInstance htight.1).demand ⟨idx.val, hna_eq.symm ▸ idx.isLt⟩
          set G := Finset.univ.filter fun j : Fin I.numProjects => xalloc j < dvec j
          have hsi' : (m : ℝ) - (c : ℝ) ≤ (coverCount xalloc dvec : ℝ) := by
            simpa [hm_eq] using hsi
          have hp' : (coverCount xalloc dvec : ℝ) + (G.card : ℝ) = (m : ℝ) := by
            rw [← hm_eq]; exact_mod_cast hpart
          have hle_r : (G.card : ℝ) ≤ (c : ℝ) := by linarith
          exact_mod_cast hle_r
        -- If all `cm1` projects in `pset idx` failed, together with `e.1` and `e.2` we get
        -- `cm1 + 2 = c + 1` failed projects, contradiction!
        have hex_p : ∃ jp ∈ pset idx, ((k - 2 : ℕ) : ℝ) / ((cm1 * k : ℕ) : ℝ) ≤ y jp := by
          by_contra hall_lt
          push Not at hall_lt
          let ju : Fin m := ⟨es[idx.val].1, by omega⟩
          let jv : Fin m := ⟨es[idx.val].2, by omega⟩
          let badm : Finset (Fin m) := insert ju (insert jv (pset idx))
          have hju_not : ju ∉ insert jv (pset idx) := by
            simp only [Finset.mem_insert, Fin.ext_iff, ju, jv, pset, Finset.mem_filter,
              Finset.mem_univ, true_and]
            omega
          have hjv_not : jv ∉ pset idx := by
            simp only [pset, Finset.mem_filter, Finset.mem_univ, true_and, jv]; omega
          have hbad_card : badm.card = c + 1 := by
            rw [Finset.card_insert_of_notMem hju_not, Finset.card_insert_of_notMem hjv_not,
              hpset_card idx]
            omega
          let toI : Fin m ↪ Fin I.numProjects :=
            ⟨fun j => ⟨j.val, hm_eq.symm ▸ j.isLt⟩,
              fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
          have hsub : badm.map toI ⊆ Finset.univ.filter (fun j : Fin I.numProjects =>
              xalloc j < (I.toRealInstance htight.1).demand ⟨idx.val,
                hna_eq.symm ▸ idx.isLt⟩ j) := by
            intro j' hj'
            obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp hj'
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            change y j < (I.toRealInstance hv0).demand ⟨idx.val, hna_eq.symm ▸ idx.isLt⟩
              ⟨j.val, hm_eq.symm ▸ j.isLt⟩
            rw [hdem_formula hv0 idx j]
            rcases Finset.mem_insert.mp hj with rfl | hj2
            · simp only [ju, hu_e, true_or, ↓reduceIte]
              exact not_le.mp fun hle => hnot1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
            · rcases Finset.mem_insert.mp hj2 with rfl | hjp
              · simp only [jv, hv_e, or_true, ↓reduceIte]
                exact not_le.mp fun hle => hnot2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
              · have hp := (Finset.mem_filter.mp hjp).2
                rw [ite_eq_right (show ¬ j.val < N by omega), ite_eq_left ⟨hp.2.1, hp.2.2⟩]
                exact hall_lt j hjp
          have hcc := (Finset.card_le_card hsub).trans hfail_le
          rw [Finset.card_map, hbad_card] at hcc
          omega
        obtain ⟨jp, hjp, hge_p⟩ := hex_p
        exact hpriv_val.le.trans
          (hge_p.trans (Finset.single_le_sum (fun j _ => hya j) hjp))
      -- Sum over `S₀` and `biUnion T pset` is disjoint and bounded by `∑ y ≤ 1`.
      let leftEmb : Fin N ↪ Fin m :=
        ⟨fun u => ⟨u.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hpdisj : (T : Set (Fin E)).PairwiseDisjoint pset := by
        intro a _ b _ hab
        change Disjoint (pset a) (pset b)
        rw [Finset.disjoint_left]
        intro j ha hb
        have pa := (Finset.mem_filter.mp ha).2
        have pb := (Finset.mem_filter.mp hb).2
        have hne : a.val ≠ b.val := fun h => hab (Fin.ext h)
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have : a.val * cm1 + cm1 ≤ b.val * cm1 := by
            calc a.val * cm1 + cm1 = (a.val + 1) * cm1 := by ring
              _ ≤ b.val * cm1 := Nat.mul_le_mul_right cm1 hlt
          omega
        · have : b.val * cm1 + cm1 ≤ a.val * cm1 := by
            calc b.val * cm1 + cm1 = (b.val + 1) * cm1 := by ring
              _ ≤ a.val * cm1 := Nat.mul_le_mul_right cm1 hgt
          omega
      have hdisj_ST : Disjoint (S₀.map leftEmb) (T.biUnion pset) := by
        rw [Finset.disjoint_left]
        intro j h1 h2
        obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp h1
        obtain ⟨idx, _, hjp⟩ := Finset.mem_biUnion.mp h2
        have hgeN : N ≤ (leftEmb u).val := (Finset.mem_filter.mp hjp).2.1
        change N ≤ u.val at hgeN
        exact absurd u.isLt (not_lt.mpr hgeN)
      have hbudget_ST : ((S₀.card + T.card : ℕ) : ℝ) * (1 / (k : ℝ)) ≤ 1 := by
        have hS_sum : (S₀.card : ℝ) * (1 / (k : ℝ)) ≤ ∑ j ∈ S₀.map leftEmb, y j := by
          rw [Finset.sum_map]
          calc
            (S₀.card : ℝ) * (1 / (k : ℝ)) = ∑ _u ∈ S₀, ((1 : ℝ) / (k : ℝ)) := by simp
            _ ≤ ∑ u ∈ S₀, y (leftEmb u) :=
              Finset.sum_le_sum fun u hu => (Finset.mem_filter.mp hu).2
        have hT_sum : (T.card : ℝ) * (1 / (k : ℝ)) ≤ ∑ j ∈ T.biUnion pset, y j := by
          rw [Finset.sum_biUnion hpdisj]
          calc
            (T.card : ℝ) * (1 / (k : ℝ)) = ∑ _idx ∈ T, ((1 : ℝ) / (k : ℝ)) := by simp
            _ ≤ ∑ idx ∈ T, ∑ j ∈ pset idx, y j := Finset.sum_le_sum hT_priv
        have htot_sub :
            (∑ j ∈ S₀.map leftEmb, y j) + (∑ j ∈ T.biUnion pset, y j) ≤ 1 := by
          rw [← Finset.sum_union hdisj_ST]
          exact (Finset.sum_le_univ_sum_of_nonneg hya).trans hyb
        push_cast
        linarith
      have hcard_ST : S₀.card + T.card ≤ k := by
        have hkr : (0 : ℝ) < (k : ℝ) := by positivity
        have hr : ((S₀.card + T.card : ℕ) : ℝ) ≤ (k : ℝ) := by
          rw [mul_one_div, div_le_one hkr] at hbudget_ST; exact hbudget_ST
        exact_mod_cast hr
      let pick : Fin E → Fin N := fun idx =>
        ⟨es[idx.val].1,
          (hes_wf es[idx.val] (List.getElem_mem idx.isLt)).1.trans
            (hes_wf es[idx.val] (List.getElem_mem idx.isLt)).2⟩
      let S : Finset (Fin N) := S₀ ∪ T.image pick
      have hScard : S.card ≤ k :=
        (Finset.card_union_le _ _).trans
          ((Nat.add_le_add_left Finset.card_image_le _).trans hcard_ST)
      refine ⟨hkN, S, hScard, fun e he hu hv_e => ?_⟩
      obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem he
      by_cases h1 : (⟨es[idx].1, hu⟩ : Fin N) ∈ S₀
      · exact Or.inl (Finset.mem_union_left _ h1)
      · by_cases h2 : (⟨es[idx].2, hv_e⟩ : Fin N) ∈ S₀
        · exact Or.inr (Finset.mem_union_left _ h2)
        · have hmemT : (⟨idx, hidx⟩ : Fin E) ∈ T :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩
          exact Or.inl (Finset.mem_union_right _ (Finset.mem_image_of_mem pick hmemT))
    · rintro ⟨_, S, hcard, hcov⟩
      let xalloc : Fin I.numProjects → ℝ := fun j =>
        if hj : j.val < N then (if (⟨j.val, hj⟩ : Fin N) ∈ S then (1 : ℝ) / (k : ℝ) else 0) else 0
      have hxa : IsAllocation xalloc := fun j => by
        dsimp [xalloc]; split_ifs <;> positivity
      have hxb : totalBudget xalloc ≤ 1 := by
        rw [totalBudget_eq_sum]
        let leftEmb : Fin N ↪ Fin I.numProjects :=
          ⟨fun u => ⟨u.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        have hzero : ∀ j : Fin I.numProjects, j ∉ S.map leftEmb → xalloc j = 0 := by
          intro j hj
          dsimp [xalloc]
          split_ifs with hlt hmem
          · exfalso; exact hj (Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, hmem, rfl⟩)
          · rfl
          · rfl
        rw [← Finset.sum_subset (Finset.subset_univ (S.map leftEmb)) (fun j _ hj => hzero j hj),
          Finset.sum_map]
        have hcongr : ∑ u ∈ S, xalloc (leftEmb u) = (S.card : ℝ) * (1 / (k : ℝ)) := by
          have : ∀ u ∈ S, xalloc (leftEmb u) = (1 : ℝ) / (k : ℝ) := fun u hu => by
            change (if hlt : u.val < N then
              (if (⟨u.val, hlt⟩ : Fin N) ∈ S then (1 : ℝ) / (k : ℝ) else 0) else 0) = _
            rw [dite_eq_left u.isLt, ite_eq_left hu]
          rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
        rw [hcongr, mul_one_div, div_le_one (by positivity)]
        exact_mod_cast hcard
      refine ⟨xalloc, ⟨hxa, hxb⟩, fun i => ?_⟩
      rw [BudgetDivisionInstance.satisfies_iff_covers, covers_iff]
      have hpart := coverCount_add_card_lt xalloc ((I.toRealInstance htight.1).demand i)
      set F := Finset.univ.filter fun j : Fin I.numProjects =>
        xalloc j < (I.toRealInstance htight.1).demand i j
      suffices hfail : F.card ≤ c by
        have hp' : (coverCount xalloc ((I.toRealInstance htight.1).demand i) : ℝ) + (F.card : ℝ) =
            (I.numProjects : ℝ) := by exact_mod_cast hpart
        have hf' : (F.card : ℝ) ≤ (c : ℝ) := by exact_mod_cast hfail
        linarith
      let idx : Fin E := ⟨i.val, hna_eq ▸ i.isLt⟩
      obtain ⟨hlt_e, hv_e⟩ := hes_wf es[idx.val] (List.getElem_mem idx.isLt)
      have hu_e : es[idx.val].1 < N := hlt_e.trans hv_e
      let pblock : Finset (Fin I.numProjects) := Finset.univ.filter fun j =>
        N ≤ j.val ∧ idx.val * cm1 ≤ j.val - N ∧ j.val - N < idx.val * cm1 + cm1
      have hpblock_card : pblock.card = cm1 := by
        have hfit : idx.val * cm1 + cm1 ≤ E * cm1 := by
          have h1 : idx.val + 1 ≤ E := idx.isLt
          calc idx.val * cm1 + cm1 = (idx.val + 1) * cm1 := by ring
            _ ≤ E * cm1 := Nat.mul_le_mul_right cm1 h1
        rw [← Finset.card_range cm1]
        refine Finset.card_bij (s := pblock) (t := Finset.range cm1)
          (fun (j : Fin I.numProjects) _ => j.val - N - idx.val * cm1)
          (fun j hj => by
            have hp : N ≤ j.val ∧ idx.val * cm1 ≤ j.val - N ∧ j.val - N < idx.val * cm1 + cm1 :=
              (Finset.mem_filter.mp hj).2
            exact Finset.mem_range.mpr (by omega))
          (fun a ha b hb h => by
            have pa : N ≤ a.val ∧ idx.val * cm1 ≤ a.val - N ∧ a.val - N < idx.val * cm1 + cm1 :=
              (Finset.mem_filter.mp ha).2
            have pb : N ≤ b.val ∧ idx.val * cm1 ≤ b.val - N ∧ b.val - N < idx.val * cm1 + cm1 :=
              (Finset.mem_filter.mp hb).2
            exact Fin.ext (by omega))
          (fun r hr => by
            have hrl : r < cm1 := Finset.mem_range.mp hr
            refine ⟨⟨N + idx.val * cm1 + r, by omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp only []; omega⟩,
              by simp only []; omega⟩)
      rcases hcov es[idx.val] (List.getElem_mem idx.isLt) hu_e hv_e with hSu | hSv
      · let other : Fin I.numProjects := ⟨es[idx.val].2, by omega⟩
        refine (Finset.card_le_card (t := insert other pblock) fun j hj => ?_).trans
          ((Finset.card_insert_le _ _).trans (by rw [hpblock_card]; omega))
        have hlt_j := (Finset.mem_filter.mp hj).2
        have hj_m : j.val < m := by have := j.isLt; omega
        rw [show i = ⟨idx.val, i.isLt⟩ from rfl,
          show j = ⟨j.val, j.isLt⟩ from rfl,
          hdem_formula htight.1 idx ⟨j.val, hj_m⟩ i.isLt j.isLt] at hlt_j
        dsimp only at hlt_j
        by_cases hjN : j.val < N
        · rw [ite_eq_left hjN] at hlt_j
          by_cases hje : j.val = es[idx.val].1 ∨ j.val = es[idx.val].2
          · rcases hje with h1 | h2
            · exfalso
              have hx1 : xalloc j = (1 : ℝ) / k := by
                dsimp [xalloc]; rw [dite_eq_left hjN, ite_eq_left (by convert hSu)]
              rw [hx1, ite_eq_left (Or.inl h1)] at hlt_j
              exact lt_irrefl _ hlt_j
            · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h2))
          · rw [ite_eq_right hje] at hlt_j; linarith [hxa j]
        · rw [ite_eq_right hjN] at hlt_j
          by_cases hpr : idx.val * cm1 ≤ j.val - N ∧ j.val - N < idx.val * cm1 + cm1
          · exact Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hpr⟩)
          · rw [ite_eq_right hpr] at hlt_j; linarith [hxa j]
      · let other : Fin I.numProjects := ⟨es[idx.val].1, by omega⟩
        refine (Finset.card_le_card (t := insert other pblock) fun j hj => ?_).trans
          ((Finset.card_insert_le _ _).trans (by rw [hpblock_card]; omega))
        have hlt_j := (Finset.mem_filter.mp hj).2
        have hj_m : j.val < m := by have := j.isLt; omega
        rw [show i = ⟨idx.val, i.isLt⟩ from rfl,
          show j = ⟨j.val, j.isLt⟩ from rfl,
          hdem_formula htight.1 idx ⟨j.val, hj_m⟩ i.isLt j.isLt] at hlt_j
        dsimp only at hlt_j
        by_cases hjN : j.val < N
        · rw [ite_eq_left hjN] at hlt_j
          by_cases hje : j.val = es[idx.val].1 ∨ j.val = es[idx.val].2
          · rcases hje with h1 | h2
            · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h1))
            · exfalso
              have hx2 : xalloc j = (1 : ℝ) / k := by
                dsimp [xalloc]; rw [dite_eq_left hjN, ite_eq_left (by convert hSv)]
              rw [hx2, ite_eq_left (Or.inr h2)] at hlt_j
              exact lt_irrefl _ hlt_j
          · rw [ite_eq_right hje] at hlt_j; linarith [hxa j]
        · rw [ite_eq_right hjN] at hlt_j
          by_cases hpr : idx.val * cm1 ≤ j.val - N ∧ j.val - N < idx.val * cm1 + cm1
          · exact Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, hpr⟩)
          · rw [ite_eq_right hpr] at hlt_j; linarith [hxa j]
  refine ⟨htight, hmc, ?_, ?_⟩
  · rw [hvc_iff, ← hcore]
    exact ⟨fun ⟨_, _, _, hs⟩ => hs, fun hs => ⟨htight.1, htight, hmc, hs⟩⟩
  · rw [hvc_iff, ← hcore]
    exact ⟨fun ⟨_, _, hs⟩ => hs, fun hs => ⟨htight.1, hmc, hs⟩⟩

/-- **Theorem 6 (strong NP-completeness on tight instances)** (`\label{thm:mminus2}`,
`techreport.tex:1035-1037`): for every fixed constant `c ≥ 2`, `ALL-AGENTS-SAT(m - c)` is strongly
NP-complete, even on tight instances. -/
theorem tightAllAgentsSatAllBut_strongly_npComplete {c : ℕ} (hc : 2 ≤ c) :
    NPComplete encRatBudgetUnary (TightAllAgentsSatAllBut c) :=
  ⟨(mem_NP_tightAllAgentsSatAllBut c).2,
    VertexCover_npHard.trans
      ⟨reduceVCToTightAllBut c, computableInPolyTime_reduceVCToTightAllBut c,
        fun x => (reduceVCToTightAllBut_mem_iff hc x).2.2.1.symm⟩⟩

/-- **Theorem 6 (binary NP-completeness on tight instances)** (`\label{thm:mminus2}`,
`techreport.tex:1035-1037`). -/
theorem tightAllAgentsSatAllBut_npComplete {c : ℕ} (hc : 2 ≤ c) :
    NPComplete encRatBudgetInstance (TightAllAgentsSatAllBut c) :=
  ⟨(mem_NP_tightAllAgentsSatAllBut c).1,
    npHard_binary_of_unary (tightAllAgentsSatAllBut_strongly_npComplete hc).2⟩

/-- **Theorem 6 (general instances, strong & binary NP-completeness)** (`\label{thm:mminus2}`,
`techreport.tex:1035-1037`). -/
theorem allAgentsSatAllBut_strongly_npComplete {c : ℕ} (hc : 2 ≤ c) :
    NPComplete encRatBudgetUnary (AllAgentsSatAllBut c) ∧
      NPComplete encRatBudgetInstance (AllAgentsSatAllBut c) := by
  have hs : NPHard encRatBudgetUnary (AllAgentsSatAllBut c) :=
    VertexCover_npHard.trans
      ⟨reduceVCToTightAllBut c, computableInPolyTime_reduceVCToTightAllBut c,
        fun x => (reduceVCToTightAllBut_mem_iff hc x).2.2.2.symm⟩
  exact ⟨⟨(mem_NP_allAgentsSatAllBut c).2, hs⟩,
    ⟨(mem_NP_allAgentsSatAllBut c).1, npHard_binary_of_unary hs⟩⟩

end Papers.arxiv_2502_00484
