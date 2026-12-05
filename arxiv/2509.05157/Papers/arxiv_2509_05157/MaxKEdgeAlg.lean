module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Monika Henzinger, Evangelos Kosinas, Robin
   Münk, Harald Räcke, "Efficient Contractions of Dynamic Graphs -- with Applications",
   arXiv:2509.05157, https://arxiv.org/abs/2509.05157, DOI:
   https://doi.org/10.4230/LIPIcs.ESA.2025.36. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_05157.MaxKEdgePeel
import Papers.arxiv_2509_05157.Cactus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Section 5.2 Core Algorithm: Unified Randomized Analysis of Algorithm 3 (`alg3_master`)

This module formalizes the randomized multi-round execution of Algorithm 3
(`main.tex`, lines 598–635) over any global amortized (or
worst-case, with `Φ = 0`) dynamic graph data structure supporting component-level NMC sparsifier
queries (`SupportsCompNMCQueryAmortized`).

## Main definitions

* `alg3CompReliability`: per-component reliability exponent `(c + 2) * (log₂ n + 1)` guaranteeing
  failure probability `≤ 1 / n ^ (c + 2)` on every active component of size `≥ 2`.

## Main results

* `isPolyLog_alg3CompReliability`, `sparsifierQueryFactor_mono_right`: polylogarithmic growth and
  monotonicity of the per-component NMC query factor.
* `alg3_master`: unified randomized correctness, graph restoration, failure-probability
  (`≤ 1 / n ^ c`), and exact amortized cost analysis of Algorithm 3 across all `≤ n / (k + 1) + 1`
  rounds, simultaneously serving static (`theorem_computingmaximal`, `corollary_mult`) and dynamic
  (`theorem_dynamicsubgraphs`) applications.
-/

public section

namespace Papers.arxiv_2509_05157

open Finset
open scoped ENNReal
open Cslib.Multigraph Cslib.WeightedCut Cslib.Probability Cslib.DataStructure

section Alg3Master

/-- Per-component reliability parameter `(c + 2) * (log₂ n + 1)` guaranteeing failure probability
`≤ 1 / n ^ (c + 2)` on every active component of size `≥ 2`. -/
def alg3CompReliability (c n : ℕ) : ℕ :=
  (c + 2) * (Nat.log 2 n + 1)

/-- Exact formula for `alg3CompReliability`. -/
theorem alg3CompReliability_eq (c n : ℕ) :
    alg3CompReliability c n = (c + 2) * (Nat.log 2 n + 1) := by
  unfold alg3CompReliability; rfl

/-- `alg3CompReliability c` is polylogarithmic for every fixed `c`. -/
theorem isPolyLog_alg3CompReliability (c : ℕ) : IsPolyLog (alg3CompReliability c) := by
  unfold alg3CompReliability
  exact (isPolyLog_const (c + 2)).mul isPolyLog_log

/-- `sparsifierQueryFactor c_r s` is monotonic in `s ≤ n`. -/
theorem sparsifierQueryFactor_mono_right {c_r s n : ℕ} (hs : s ≤ n) :
    sparsifierQueryFactor c_r s ≤ sparsifierQueryFactor c_r n := by
  rw [sparsifierQueryFactor_eq, sparsifierQueryFactor_eq, votingNumSamples_eq, votingNumSamples_eq]
  have hlog : Nat.log 2 s ≤ Nat.log 2 n := Nat.log_mono_right hs
  have h1 : 131072 * (c_r + 3) * (Nat.log 2 s + 1) + 1 ≤
      131072 * (c_r + 3) * (Nat.log 2 n + 1) + 1 :=
    Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right hlog 1)) 1
  exact Nat.mul_le_mul (Nat.mul_le_mul_right _ h1) (Nat.add_le_add_right hlog 1)

/-- Helper: adjacency in `DynamicGraphState.toSimpleGraph` iff membership in `G.edges`. -/
private theorem dyn_adj_iff {n : ℕ} (G : DynamicGraphState n) (u v : Fin n) :
    G.toSimpleGraph.Adj u v ↔ s(u, v) ∈ G.edges := by
  rw [← SimpleGraph.mem_edgeSet, ← SimpleGraph.mem_edgeFinset, G.toSimpleGraph_edgeFinset]

/-- Extensionality for `DynamicGraphState n`. -/
private theorem dynState_ext {n : ℕ} {G₁ G₂ : DynamicGraphState n}
    (h : G₁.edges = G₂.edges) : G₁ = G₂ := by
  cases G₁; cases G₂; congr

/-- For `2 ≤ s` and `2 ≤ n`, `1 / s ^ alg3CompReliability c n ≤ 1 / n ^ (c + 2)` in `ℝ≥0∞`. -/
private theorem inv_pow_comp_le {s n c : ℕ} (hs : 2 ≤ s) :
    (1 : ℝ≥0∞) / ((s ^ alg3CompReliability c n : ℕ) : ℝ≥0∞) ≤
      (1 : ℝ≥0∞) / ((n ^ (c + 2) : ℕ) : ℝ≥0∞) := by
  have hbase : n ≤ s ^ (Nat.log 2 n + 1) :=
    (Nat.lt_pow_succ_log_self (by norm_num) n).le.trans (Nat.pow_le_pow_left hs _)
  have hpow : n ^ (c + 2) ≤ s ^ alg3CompReliability c n := by
    rw [alg3CompReliability_eq, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left hbase (c + 2)
  exact ENNReal.div_le_div_left (Nat.cast_le.mpr hpow) 1

/-- Internal state carried through the randomized execution of Algorithm 3. -/
private structure Alg3State (n : ℕ) (C : Type) where
  nextActive : List (Finset (Fin n))
  done : Finset (Finset (Fin n))
  curG : DynamicGraphState n
  curC : C
  delEdges : Finset (Sym2 (Fin n))
  peelCount : ℕ
  cutCount : ℕ
  nmcMcCost : ℕ
  updCost : ℕ

/-- Mid-round invariant during round `r` with remaining active list `todo`. -/
private structure Alg3MidInv {n k U_upd B_v : ℕ} {C τ : Type}
    {exec : Execution (dynamicGraphSpec n) C τ}
    (R : StateTransitionImpl (dynamicGraphSpec n) exec) (Φ : DynamicGraphState n → C → ℕ)
    (G₀ : DynamicGraphState n) (c₀ : C) (r : ℕ) (todo : List (Finset (Fin n)))
    (st : Alg3State n C) : Prop where
  rep : R.rep st.curG st.curC
  del_sub : st.delEdges ⊆ G₀.edges
  cur_eq : st.curG.edges = G₀.edges \ st.delEdges
  disj_all : (todo ++ st.nextActive).Pairwise Disjoint
  nonempty_all : ∀ S ∈ todo ++ st.nextActive, S.Nonempty
  todo_size : ∀ S ∈ todo, S.card + r * (k + 1) ≤ n
  next_size : ∀ S ∈ st.nextActive, S.card + (r + 1) * (k + 1) ≤ n
  closed_all : ∀ S ∈ todo ++ st.nextActive, IsKEdgeClosed (adjWeight G₀.toSimpleGraph) k S
  isolated_all : ∀ S ∈ todo ++ st.nextActive, IsEdgeIsolated st.curG.toSimpleGraph S
  induced_all : ∀ S ∈ todo ++ st.nextActive, ∀ u ∈ S, ∀ v ∈ S,
    st.curG.toSimpleGraph.Adj u v ↔ G₀.toSimpleGraph.Adj u v
  done_max : ∀ T ∈ st.done, IsMaximalKEdgeConnected (adjWeight G₀.toSimpleGraph) k T
  cover : (todo ++ st.nextActive).toFinset.biUnion id ∪ st.done.biUnion id = Finset.univ
  disj_done : Disjoint ((todo ++ st.nextActive).toFinset.biUnion id) (st.done.biUnion id)
  del_card_le : st.delEdges.card ≤ st.peelCount + st.cutCount
  peel_inv : st.peelCount +
    ((todo.map Finset.card).sum + (st.nextActive.map Finset.card).sum) * (k - 1) ≤ n * (k - 1)
  cut_inv : st.cutCount + (todo.map fun S => S.card - (k + 1)).sum +
    (st.nextActive.map fun S => S.card - (k + 1)).sum ≤ n
  cost_inv : st.updCost + st.nmcMcCost + Φ st.curG st.curC ≤
    st.delEdges.card * U_upd +
      (if k < n then (r * n + (n - (todo.map Finset.card).sum)) * B_v else 0) + Φ G₀ c₀

/-- Sum of cardinalities of a pairwise-disjoint list equals the cardinality of their union. -/
private theorem list_sum_card_eq_biUnion {n : ℕ} :
    ∀ L : List (Finset (Fin n)), L.Pairwise Disjoint →
      (L.map Finset.card).sum = (L.toFinset.biUnion id).card
  | [], _ => by simp
  | S :: rest, hpw => by
    rw [List.pairwise_cons] at hpw
    have ih := list_sum_card_eq_biUnion rest hpw.2
    simp only [List.map_cons, List.sum_cons, List.toFinset_cons, Finset.biUnion_insert, id_eq]
    have hdisj : Disjoint S (rest.toFinset.biUnion id) := by
      rw [Finset.disjoint_biUnion_right]
      intro T hT
      exact hpw.1 T (List.mem_toFinset.mp hT)
    rw [Finset.card_union_of_disjoint hdisj, ih]

/-- Sum of cardinalities of a pairwise-disjoint list of subsets of `Fin n` is at most `n`. -/
private theorem list_sum_card_le {n : ℕ} {L : List (Finset (Fin n))} (hpw : L.Pairwise Disjoint) :
    (L.map Finset.card).sum ≤ n := by
  rw [list_sum_card_eq_biUnion L hpw]
  exact (Finset.card_le_univ _).trans (by rw [Fintype.card_fin])

/-- A list of nonempty subsets has length at most the sum of their cardinalities. -/
private theorem list_length_le_sum_card {n : ℕ} :
    ∀ L : List (Finset (Fin n)), (∀ S ∈ L, S.Nonempty) → L.length ≤ (L.map Finset.card).sum
  | [], _ => by simp
  | S :: rest, hne => by
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have h1 : 1 ≤ S.card := Finset.card_pos.mpr (hne S (List.mem_cons_self ..))
    have h2 := list_length_le_sum_card rest (fun T hT => hne T (List.mem_cons_of_mem S hT))
    omega

/-- `PMF.pure x` has outer measure `0` on `{y | ¬Q y}` whenever `Q x` holds. -/
private theorem pmf_pure_fail_zero {α : Type*} {x : α} {Q : α → Prop} (hx : Q x) :
    (PMF.pure x).toOuterMeasure {y | ¬Q y} = 0 := by
  rw [PMF.toOuterMeasure_apply, tsum_eq_zero_iff]
  intro y
  by_cases hy : y = x
  · subst hy
    have hnot : y ∉ {z | ¬Q z} := by simpa [Set.mem_ofPred_eq] using hx
    rw [Set.indicator_of_notMem hnot]
  · simp [PMF.pure_apply, hy]

/-- Deleting an edge set `E_del` whose endpoints all lie inside `S` preserves edge-isolation and
induced adjacency of every disjoint subset `T`. -/
private theorem delete_inside_preserves_other {n : ℕ} {G₀ G G' : DynamicGraphState n}
    {S T : Finset (Fin n)} {E_del : Finset (Sym2 (Fin n))}
    (hG' : G'.edges = G.edges \ E_del) (hdisj : Disjoint S T)
    (hE_in : ∀ e ∈ E_del, ∀ x ∈ e, x ∈ S)
    (hisoT : IsEdgeIsolated G.toSimpleGraph T)
    (hindT : ∀ u ∈ T, ∀ v ∈ T, G.toSimpleGraph.Adj u v ↔ G₀.toSimpleGraph.Adj u v) :
    IsEdgeIsolated G'.toSimpleGraph T ∧
      (∀ u ∈ T, ∀ v ∈ T, G'.toSimpleGraph.Adj u v ↔ G₀.toSimpleGraph.Adj u v) := by
  refine ⟨isEdgeIsolated_iff.mpr fun u huT v hvT hadj => ?_, fun u huT v hvT => ?_⟩
  · have he : s(u, v) ∈ G.edges := (Finset.mem_sdiff.mp (hG' ▸ (dyn_adj_iff G' u v).mp hadj)).1
    exact isEdgeIsolated_iff.mp hisoT u huT v hvT ((dyn_adj_iff G u v).mpr he)
  · rw [dyn_adj_iff G' u v, hG', Finset.mem_sdiff, ← dyn_adj_iff G u v, hindT u huT v hvT]
    refine ⟨And.left, fun h => ⟨h, fun hmem => ?_⟩⟩
    exact Finset.disjoint_left.mp hdisj (hE_in _ hmem u (Sym2.mem_mk_left u v)) huT

/-- `inducedWeight` agrees on `S_p` whenever `G₁` and `G₀` have the same induced edges on `S_p`. -/
private theorem inducedWeight_eq_of_adj_iff {n : ℕ} {G₁ G₀ : SimpleGraph (Fin n)}
    [DecidableRel G₁.Adj] [DecidableRel G₀.Adj] {S_p : Finset (Fin n)}
    (hiff : ∀ u ∈ S_p, ∀ v ∈ S_p, G₁.Adj u v ↔ G₀.Adj u v) :
    inducedWeight (adjWeight G₁) S_p = inducedWeight (adjWeight G₀) S_p := by
  funext u v
  rw [inducedWeight_eq, inducedWeight_eq]
  by_cases h : G₀.Adj u.1 v.1
  · rw [adjWeight_of_adj ((hiff u.1 u.2 v.1 v.2).mpr h), adjWeight_of_adj h]
  · rw [adjWeight_of_not_adj (mt (hiff u.1 u.2 v.1 v.2).mp h), adjWeight_of_not_adj h]

/-- Helper for set difference of a union: `(A \ B) \ C = A \ (B ∪ C)`. -/
private theorem sdiff_sdiff_eq_sdiff_union {α : Type*} [DecidableEq α] (A B C : Finset α) :
    (A \ B) \ C = A \ (B ∪ C) := by
  ext x; simp only [Finset.mem_sdiff, Finset.mem_union]; tauto

/-- Shared list-cardinality, covering, and disjointness facts for `Alg3MidInv` on `S :: rest`. -/
private theorem alg3MidInv_cons_facts {n k U_upd B_v r : ℕ} {C τ : Type}
    {exec : Execution (dynamicGraphSpec n) C τ}
    {R : StateTransitionImpl (dynamicGraphSpec n) exec} {Φ : DynamicGraphState n → C → ℕ}
    {G₀ : DynamicGraphState n} {c₀ : C} {S : Finset (Fin n)} {rest : List (Finset (Fin n))}
    {st : Alg3State n C}
    (hInv : Alg3MidInv (k := k) (U_upd := U_upd) (B_v := B_v) R Φ G₀ c₀ r (S :: rest) st) :
    ((S :: rest).map Finset.card).sum = S.card + (rest.map Finset.card).sum ∧
    n - (rest.map Finset.card).sum = (n - ((S :: rest).map Finset.card).sum) + S.card ∧
    (rest ++ st.nextActive).toFinset.biUnion id ∪ S ∪ st.done.biUnion id = Finset.univ ∧
    Disjoint S (st.done.biUnion id) ∧
    Disjoint ((rest ++ st.nextActive).toFinset.biUnion id) (st.done.biUnion id) ∧
    Disjoint S ((rest ++ st.nextActive).toFinset.biUnion id) := by
  have hdisj_cons := List.pairwise_cons.mp hInv.disj_all
  have hsum_todo_le : ((S :: rest).map Finset.card).sum ≤ n :=
    list_sum_card_le (List.pairwise_append.mp hInv.disj_all).1
  have hsum_cons : ((S :: rest).map Finset.card).sum = S.card + (rest.map Finset.card).sum := by
    simp
  have hdiff_todo : n - (rest.map Finset.card).sum =
      (n - ((S :: rest).map Finset.card).sum) + S.card := by omega
  have hcov_split :
      (rest ++ st.nextActive).toFinset.biUnion id ∪ S ∪ st.done.biUnion id = Finset.univ := by
    have h1 := hInv.cover
    simp only [List.cons_append, List.toFinset_cons, Finset.biUnion_insert, id_eq] at h1
    rw [← h1]; ext x; simp only [Finset.mem_union]; tauto
  have hdisj_done : Disjoint S (st.done.biUnion id) ∧
      Disjoint ((rest ++ st.nextActive).toFinset.biUnion id) (st.done.biUnion id) := by
    have h1 := hInv.disj_done
    simp only [List.cons_append, List.toFinset_cons, Finset.biUnion_insert, id_eq,
      Finset.disjoint_union_left] at h1
    exact h1
  have hdisj_S_other_bi : Disjoint S ((rest ++ st.nextActive).toFinset.biUnion id) := by
    rw [Finset.disjoint_biUnion_right]
    intro T hT; exact hdisj_cons.1 T (List.mem_toFinset.mp hT)
  exact ⟨hsum_cons, hdiff_todo, hcov_split, hdisj_done.1, hdisj_done.2, hdisj_S_other_bi⟩

/-- Certified-maximal branch of `alg3CompStep_exists`. -/
private theorem alg3_branch_maximal {n k U_upd B_v r : ℕ} {C τ : Type}
    {exec : Execution (dynamicGraphSpec n) C τ}
    {R : StateTransitionImpl (dynamicGraphSpec n) exec} {Φ : DynamicGraphState n → C → ℕ}
    {G₀ G₁ : DynamicGraphState n} {c₀ c₁ c₂ : C} {S S_p : Finset (Fin n)}
    {peeled : Finset (Finset (Fin n))} {E_peel : Finset (Sym2 (Fin n))}
    {rest : List (Finset (Fin n))} {st : Alg3State n C}
    {cost_peel cost_nmc cost_mc : ℕ}
    (hInv : Alg3MidInv (k := k) (U_upd := U_upd) (B_v := B_v) R Φ G₀ c₀ r (S :: rest) st)
    (hk_lt_n : k < n) (hSp_sub : S_p ⊆ S) (hSp_union : S_p ∪ peeled.biUnion id = S)
    (hEpeel_card : E_peel.card ≤ (S.card - S_p.card) * (k - 1))
    (hr₂ : R.rep G₁ c₂) (hdel1_sub : st.delEdges ∪ E_peel ⊆ G₀.edges)
    (hG₁_eq : G₁.edges = G₀.edges \ (st.delEdges ∪ E_peel))
    (hdel1_card : (st.delEdges ∪ E_peel).card = st.delEdges.card + E_peel.card)
    (hpeel_max : ∀ T ∈ peeled, IsMaximalKEdgeConnected (adjWeight G₀.toSimpleGraph) k T)
    (hmax : IsMaximalKEdgeConnected (adjWeight G₀.toSimpleGraph) k S_p)
    (hother_G₁ : ∀ T ∈ rest ++ st.nextActive,
      IsEdgeIsolated G₁.toSimpleGraph T ∧
      (∀ u ∈ T, ∀ v ∈ T, G₁.toSimpleGraph.Adj u v ↔ G₀.toSimpleGraph.Adj u v))
    (hcost_peel : cost_peel + Φ G₁ c₁ ≤ E_peel.card * U_upd + Φ st.curG st.curC)
    (hcomb_cost : cost_nmc + cost_mc + Φ G₁ c₂ ≤ B_v * S_p.card + Φ G₁ c₁) :
    ∃ st' : Alg3State n C,
      Alg3MidInv (k := k) (U_upd := U_upd) (B_v := B_v) R Φ G₀ c₀ r rest st' := by
  have hdisj_cons := List.pairwise_cons.mp hInv.disj_all
  obtain ⟨hsum_cons, hdiff_todo, hcov_split, _, hdisj_other_done, hdisj_S_other_bi⟩ :=
    alg3MidInv_cons_facts hInv
  have hSp_le_S : S_p.card ≤ S.card := Finset.card_le_card hSp_sub
  have hBv_le : B_v * S_p.card ≤ S.card * B_v :=
    (Nat.mul_le_mul_left B_v hSp_le_S).trans (le_of_eq (mul_comm B_v S.card))
  refine ⟨⟨st.nextActive, insert S_p (st.done ∪ peeled), G₁, c₂,
      st.delEdges ∪ E_peel, st.peelCount + E_peel.card, st.cutCount,
      st.nmcMcCost + cost_nmc + cost_mc, st.updCost + cost_peel⟩, ?_⟩
  refine {
    rep := hr₂
    del_sub := hdel1_sub
    cur_eq := hG₁_eq
    disj_all := hdisj_cons.2
    nonempty_all := fun T hT => hInv.nonempty_all T (List.mem_cons_of_mem S hT)
    todo_size := fun T hT => hInv.todo_size T (List.mem_cons_of_mem S hT)
    next_size := hInv.next_size
    closed_all := fun T hT => hInv.closed_all T (List.mem_cons_of_mem S hT)
    isolated_all := fun T hT => (hother_G₁ T hT).1
    induced_all := fun T hT => (hother_G₁ T hT).2
    done_max := fun T hT => by
      rcases Finset.mem_insert.mp hT with rfl | hT'
      · exact hmax
      · rcases Finset.mem_union.mp hT' with hd | hp
        · exact hInv.done_max T hd
        · exact hpeel_max T hp
    cover := by
      dsimp only
      rw [Finset.biUnion_insert, Finset.union_biUnion, id_eq, ← hcov_split, ← hSp_union]
      ext x; simp only [Finset.mem_union]; tauto
    disj_done := by
      dsimp only
      rw [Finset.biUnion_insert, Finset.union_biUnion, id_eq,
        Finset.disjoint_union_right, Finset.disjoint_union_right]
      exact ⟨(hdisj_S_other_bi.mono_left hSp_sub).symm, hdisj_other_done,
        (hdisj_S_other_bi.mono_left (hSp_union ▸ Finset.subset_union_right)).symm⟩
    del_card_le := by dsimp only; have := hInv.del_card_le; omega
    peel_inv := by
      dsimp only
      have hpi := hInv.peel_inv
      rw [hsum_cons] at hpi
      have h1 : (S.card - S_p.card) * (k - 1) ≤ S.card * (k - 1) :=
        Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      have h2 : (S.card + (rest.map Finset.card).sum +
          (st.nextActive.map Finset.card).sum) * (k - 1) =
          S.card * (k - 1) + ((rest.map Finset.card).sum +
          (st.nextActive.map Finset.card).sum) * (k - 1) := by ring
      omega
    cut_inv := by
      dsimp only
      have hci := hInv.cut_inv
      simp only [List.map_cons, List.sum_cons] at hci
      omega
    cost_inv := by
      dsimp only
      have hci := hInv.cost_inv
      simp only [hk_lt_n, ↓reduceIte] at hci ⊢
      rw [hdel1_card, add_mul, hdiff_todo]
      have : (r * n + (n - ((S :: rest).map Finset.card).sum + S.card)) * B_v =
          (r * n + (n - ((S :: rest).map Finset.card).sum)) * B_v + S.card * B_v := by ring
      omega
  }

/-- Cut-split branch of `alg3CompStep_exists`. -/
private theorem alg3_branch_split {n k U_upd B_v r : ℕ} {C τ : Type}
    {exec : Execution (dynamicGraphSpec n) C τ}
    (R : StateTransitionImpl (dynamicGraphSpec n) exec) {w : τ → ℕ}
    {Φ : DynamicGraphState n → C → ℕ}
    (hA : Amortized R w Φ (fun _ _ => U_upd))
    {G₀ G₁ : DynamicGraphState n} {c₀ c₁ c₂ : C} {S S_p A : Finset (Fin n)}
    {peeled : Finset (Finset (Fin n))} {E_peel E_cut : Finset (Sym2 (Fin n))}
    {rest : List (Finset (Fin n))} {st : Alg3State n C}
    {cost_peel cost_nmc cost_mc : ℕ}
    (hInv : Alg3MidInv (k := k) (U_upd := U_upd) (B_v := B_v) R Φ G₀ c₀ r (S :: rest) st)
    (hk_lt_n : k < n) (hSp_sub : S_p ⊆ S) (hSp_union : S_p ∪ peeled.biUnion id = S)
    (hSp_disj_peel : Disjoint S_p (peeled.biUnion id))
    (hEpeel_card : E_peel.card ≤ (S.card - S_p.card) * (k - 1))
    (hr₂ : R.rep G₁ c₂) (hdel1_sub : st.delEdges ∪ E_peel ⊆ G₀.edges)
    (hG₁_eq : G₁.edges = G₀.edges \ (st.delEdges ∪ E_peel))
    (hdel1_card : (st.delEdges ∪ E_peel).card = st.delEdges.card + E_peel.card)
    (hiso₁ : IsEdgeIsolated G₁.toSimpleGraph S_p)
    (hG₁_adj_Sp : ∀ u ∈ S_p, ∀ v ∈ S_p, G₁.toSimpleGraph.Adj u v ↔ G₀.toSimpleGraph.Adj u v)
    (hpeel_max : ∀ T ∈ peeled, IsMaximalKEdgeConnected (adjWeight G₀.toSimpleGraph) k T)
    (hother_G₁ : ∀ T ∈ rest ++ st.nextActive,
      IsEdgeIsolated G₁.toSimpleGraph T ∧
      (∀ u ∈ T, ∀ v ∈ T, G₁.toSimpleGraph.Adj u v ↔ G₀.toSimpleGraph.Adj u v))
    (hcost_peel : cost_peel + Φ G₁ c₁ ≤ E_peel.card * U_upd + Φ st.curG st.curC)
    (hcomb_cost : cost_nmc + cost_mc + Φ G₁ c₂ ≤ B_v * S_p.card + Φ G₁ c₁)
    (hASp : A ⊆ S_p) (hAcard : k + 1 ≤ A.card) (hBcard : k + 1 ≤ (S_p \ A).card)
    (hAcl : IsKEdgeClosed (adjWeight G₀.toSimpleGraph) k A)
    (hBcl : IsKEdgeClosed (adjWeight G₀.toSimpleGraph) k (S_p \ A))
    (hEcut_G₀ : E_cut ⊆ G₀.toSimpleGraph.edgeFinset) (hEcut_lt : E_cut.card < k)
    (hEcut_mem : ∀ e ∈ E_cut, ∃ u ∈ A, ∃ v ∈ S_p \ A, e = s(u, v))
    (hEcut_cov : ∀ u ∈ A, ∀ v ∈ S_p \ A, G₀.toSimpleGraph.Adj u v → s(u, v) ∈ E_cut) :
    ∃ st' : Alg3State n C,
      Alg3MidInv (k := k) (U_upd := U_upd) (B_v := B_v) R Φ G₀ c₀ r rest st' := by
  have hdisj_cons := List.pairwise_cons.mp hInv.disj_all
  have hdisj_S_other : ∀ T ∈ rest ++ st.nextActive, Disjoint S T := hdisj_cons.1
  have hpw_other : (rest ++ st.nextActive).Pairwise Disjoint := hdisj_cons.2
  obtain ⟨_, hdiff_todo, hcov_split, hdisj_S_done, hdisj_other_done, hdisj_S_other_bi⟩ :=
    alg3MidInv_cons_facts hInv
  have hSp_le_S : S_p.card ≤ S.card := Finset.card_le_card hSp_sub
  have hBv_le : B_v * S_p.card ≤ S.card * B_v :=
    (Nat.mul_le_mul_left B_v hSp_le_S).trans (le_of_eq (mul_comm B_v S.card))
  have hEcut_sub : E_cut ⊆ G₁.edges := by
    intro e he
    obtain ⟨u, huA, v, hvSA, rfl⟩ := hEcut_mem e he
    have hadj₀ : G₀.toSimpleGraph.Adj u v := SimpleGraph.mem_edgeFinset.mp (hEcut_G₀ he)
    exact (dyn_adj_iff G₁ u v).mp
      ((hG₁_adj_Sp u (hASp huA) v (Finset.mem_sdiff.mp hvSA).1).mpr hadj₀)
  obtain ⟨G₂, c₃, cost_cut, hG₂_edges, hr₃, hcost_cut⟩ :=
    dynamicGraph_deleteMany_amortized R hA hr₂ E_cut hEcut_sub
  have hEcut_subG₀ : E_cut ⊆ G₀.edges := G₀.toSimpleGraph_edgeFinset ▸ hEcut_G₀
  have hdel2_sub : (st.delEdges ∪ E_peel) ∪ E_cut ⊆ G₀.edges :=
    Finset.union_subset hdel1_sub hEcut_subG₀
  have hG₂_eq : G₂.edges = G₀.edges \ ((st.delEdges ∪ E_peel) ∪ E_cut) := by
    rw [hG₂_edges, hG₁_eq, sdiff_sdiff_eq_sdiff_union]
  have hEcut_disj : Disjoint (st.delEdges ∪ E_peel) E_cut := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hm := hEcut_sub he2; rw [hG₁_eq, Finset.mem_sdiff] at hm; exact hm.2 he1
  have hdel2_card :
      ((st.delEdges ∪ E_peel) ∪ E_cut).card =
        st.delEdges.card + E_peel.card + E_cut.card := by
    rw [Finset.card_union_of_disjoint hEcut_disj, hdel1_card]
  have hEcut_in_S : ∀ e ∈ E_cut, ∀ x ∈ e, x ∈ S := by
    intro e he x hx
    obtain ⟨u, huA, v, hvSA, rfl⟩ := hEcut_mem e he
    rcases Sym2.mem_iff.mp hx with rfl | rfl
    · exact hSp_sub (hASp huA)
    · exact hSp_sub (Finset.mem_sdiff.mp hvSA).1
  have hother_G₂ : ∀ T ∈ rest ++ st.nextActive,
      IsEdgeIsolated G₂.toSimpleGraph T ∧
      (∀ u ∈ T, ∀ v ∈ T, G₂.toSimpleGraph.Adj u v ↔ G₀.toSimpleGraph.Adj u v) := fun T hT =>
    delete_inside_preserves_other hG₂_edges (hdisj_S_other T hT) hEcut_in_S
      (hother_G₁ T hT).1 (hother_G₁ T hT).2
  have hA_iso : IsEdgeIsolated G₂.toSimpleGraph A := by
    refine isEdgeIsolated_iff.mpr fun u huA v hvA hadj => ?_
    have hmem₂ := (dyn_adj_iff G₂ u v).mp hadj
    rw [hG₂_edges, Finset.mem_sdiff] at hmem₂
    have hadj₁ : G₁.toSimpleGraph.Adj u v := (dyn_adj_iff G₁ u v).mpr hmem₂.1
    have hvSp : v ∈ S_p := by
      by_contra hnv; exact isEdgeIsolated_iff.mp hiso₁ u (hASp huA) v hnv hadj₁
    have hadj₀ : G₀.toSimpleGraph.Adj u v := (hG₁_adj_Sp u (hASp huA) v hvSp).mp hadj₁
    exact hmem₂.2 (hEcut_cov u huA v (Finset.mem_sdiff.mpr ⟨hvSp, hvA⟩) hadj₀)
  have hB_iso : IsEdgeIsolated G₂.toSimpleGraph (S_p \ A) := by
    refine isEdgeIsolated_iff.mpr fun u huB v hvB hadj => ?_
    have hmem₂ := (dyn_adj_iff G₂ u v).mp hadj
    rw [hG₂_edges, Finset.mem_sdiff] at hmem₂
    have hadj₁ : G₁.toSimpleGraph.Adj u v := (dyn_adj_iff G₁ u v).mpr hmem₂.1
    have hvSp : v ∈ S_p := by
      by_contra hnv
      exact isEdgeIsolated_iff.mp hiso₁ u (Finset.mem_sdiff.mp huB).1 v hnv hadj₁
    have hvA : v ∈ A := by
      by_contra hnvA; exact hvB (Finset.mem_sdiff.mpr ⟨hvSp, hnvA⟩)
    have hadj₀ : G₀.toSimpleGraph.Adj v u :=
      (hG₁_adj_Sp v hvSp u (Finset.mem_sdiff.mp huB).1).mp hadj₁.symm
    exact hmem₂.2 (Sym2.eq_swap ▸ hEcut_cov v hvA u huB hadj₀)
  have hA_ind : ∀ u ∈ A, ∀ v ∈ A,
      G₂.toSimpleGraph.Adj u v ↔ G₀.toSimpleGraph.Adj u v := by
    intro u hu v hv
    rw [dyn_adj_iff G₂ u v, hG₂_edges, Finset.mem_sdiff, ← dyn_adj_iff G₁ u v,
      hG₁_adj_Sp u (hASp hu) v (hASp hv)]
    refine ⟨And.left, fun h => ⟨h, fun hmem => ?_⟩⟩
    obtain ⟨a, _, b, hbSA, heq⟩ := hEcut_mem _ hmem
    rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨rfl, _⟩
    · exact (Finset.mem_sdiff.mp hbSA).2 hv
    · exact (Finset.mem_sdiff.mp hbSA).2 hu
  have hB_ind : ∀ u ∈ S_p \ A, ∀ v ∈ S_p \ A,
      G₂.toSimpleGraph.Adj u v ↔ G₀.toSimpleGraph.Adj u v := by
    intro u hu v hv
    rw [dyn_adj_iff G₂ u v, hG₂_edges, Finset.mem_sdiff, ← dyn_adj_iff G₁ u v,
      hG₁_adj_Sp u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1]
    refine ⟨And.left, fun h => ⟨h, fun hmem => ?_⟩⟩
    obtain ⟨a, haA, _, _, heq⟩ := hEcut_mem _ hmem
    rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨_, rfl⟩
    · exact (Finset.mem_sdiff.mp hu).2 haA
    · exact (Finset.mem_sdiff.mp hv).2 haA
  have hAB_card : A.card + (S_p \ A).card = S_p.card := by
    have h1 := Finset.card_sdiff_add_card_eq_card hASp; omega
  have hS_size := hInv.todo_size S (List.mem_cons_self ..)
  refine ⟨⟨A :: (S_p \ A) :: st.nextActive, st.done ∪ peeled, G₂, c₃,
      (st.delEdges ∪ E_peel) ∪ E_cut, st.peelCount + E_peel.card,
      st.cutCount + E_cut.card, st.nmcMcCost + cost_nmc + cost_mc,
      st.updCost + cost_peel + cost_cut⟩, ?_⟩
  refine {
    rep := hr₃
    del_sub := hdel2_sub
    cur_eq := hG₂_eq
    disj_all := by
      rw [List.pairwise_append]
      have hpw_split := List.pairwise_append.mp hpw_other
      refine ⟨hpw_split.1, ?_, fun T hT U hU => ?_⟩
      · rw [List.pairwise_cons, List.pairwise_cons]
        refine ⟨fun U hU => ?_, fun U hU => ?_, hpw_split.2.1⟩
        · rcases List.mem_cons.mp hU with rfl | hUn
          · exact disjoint_sdiff_self_right
          · exact (hdisj_S_other U (List.mem_append_right rest hUn)).mono_left
              (hASp.trans hSp_sub)
        · exact (hdisj_S_other U (List.mem_append_right rest hU)).mono_left
            (Finset.sdiff_subset.trans hSp_sub)
      · rcases List.mem_cons.mp hU with rfl | hU1
        · exact (hdisj_S_other T (List.mem_append_left _ hT)).symm.mono_right
            (hASp.trans hSp_sub)
        · rcases List.mem_cons.mp hU1 with rfl | hUn
          · exact (hdisj_S_other T (List.mem_append_left _ hT)).symm.mono_right
              (Finset.sdiff_subset.trans hSp_sub)
          · exact hpw_split.2.2 T hT U hUn
    nonempty_all := fun T hT => by
      rcases List.mem_append.mp hT with hTr | hTn
      · exact hInv.nonempty_all T (List.mem_cons_of_mem S (List.mem_append_left _ hTr))
      · rcases List.mem_cons.mp hTn with rfl | hTn1
        · exact Finset.card_pos.mp (by omega)
        · rcases List.mem_cons.mp hTn1 with rfl | hTn2
          · exact Finset.card_pos.mp (by omega)
          · exact hInv.nonempty_all T (List.mem_cons_of_mem S (List.mem_append_right _ hTn2))
    todo_size := fun T hT => hInv.todo_size T (List.mem_cons_of_mem S hT)
    next_size := fun T hT => by
      have hrk : (r + 1) * (k + 1) = r * (k + 1) + (k + 1) := by ring
      rcases List.mem_cons.mp hT with rfl | hT1
      · rw [hrk]; omega
      · rcases List.mem_cons.mp hT1 with rfl | hT2
        · rw [hrk]; omega
        · exact hInv.next_size T hT2
    closed_all := fun T hT => by
      rcases List.mem_append.mp hT with hTr | hTn
      · exact hInv.closed_all T (List.mem_cons_of_mem S (List.mem_append_left _ hTr))
      · rcases List.mem_cons.mp hTn with rfl | hTn1
        · exact hAcl
        · rcases List.mem_cons.mp hTn1 with rfl | hTn2
          · exact hBcl
          · exact hInv.closed_all T (List.mem_cons_of_mem S (List.mem_append_right _ hTn2))
    isolated_all := fun T hT => by
      rcases List.mem_append.mp hT with hTr | hTn
      · exact (hother_G₂ T (List.mem_append_left _ hTr)).1
      · rcases List.mem_cons.mp hTn with rfl | hTn1
        · exact hA_iso
        · rcases List.mem_cons.mp hTn1 with rfl | hTn2
          · exact hB_iso
          · exact (hother_G₂ T (List.mem_append_right _ hTn2)).1
    induced_all := fun T hT => by
      rcases List.mem_append.mp hT with hTr | hTn
      · exact (hother_G₂ T (List.mem_append_left _ hTr)).2
      · rcases List.mem_cons.mp hTn with rfl | hTn1
        · exact hA_ind
        · rcases List.mem_cons.mp hTn1 with rfl | hTn2
          · exact hB_ind
          · exact (hother_G₂ T (List.mem_append_right _ hTn2)).2
    done_max := fun T hT => by
      rcases Finset.mem_union.mp hT with hd | hp
      · exact hInv.done_max T hd
      · exact hpeel_max T hp
    cover := by
      dsimp only
      have hAB_u : A ∪ (S_p \ A) = S_p := Finset.union_sdiff_of_subset hASp
      have hbi : (rest ++ A :: (S_p \ A) :: st.nextActive).toFinset.biUnion id =
          (rest ++ st.nextActive).toFinset.biUnion id ∪ (A ∪ (S_p \ A)) := by
        ext x
        simp only [Finset.mem_biUnion, List.mem_toFinset, List.mem_append, List.mem_cons,
          Finset.mem_union, id_eq]
        constructor
        · rintro ⟨T, hTr | rfl | rfl | hTn, hxT⟩
          · exact Or.inl ⟨T, Or.inl hTr, hxT⟩
          · exact Or.inr (Or.inl hxT)
          · exact Or.inr (Or.inr hxT)
          · exact Or.inl ⟨T, Or.inr hTn, hxT⟩
        · rintro (⟨T, hTr | hTn, hxT⟩ | hxA | hxB)
          · exact ⟨T, Or.inl hTr, hxT⟩
          · exact ⟨T, Or.inr (Or.inr (Or.inr hTn)), hxT⟩
          · exact ⟨A, Or.inr (Or.inl rfl), hxA⟩
          · exact ⟨S_p \ A, Or.inr (Or.inr (Or.inl rfl)), hxB⟩
      rw [hAB_u] at hbi
      rw [hbi, Finset.union_biUnion, ← hcov_split, ← hSp_union]
      ext x; simp only [Finset.mem_union]; tauto
    disj_done := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_biUnion] at hx1 hx2
      obtain ⟨T, hT, hxT⟩ := hx1
      obtain ⟨U, hU, hxU⟩ := hx2
      have hT_cases : T ∈ rest ++ st.nextActive ∨ T = A ∨ T = S_p \ A := by
        rw [List.mem_toFinset, List.mem_append] at hT
        rcases hT with hTr | hTn
        · exact Or.inl (List.mem_append_left _ hTr)
        · rcases List.mem_cons.mp hTn with rfl | hTn1
          · exact Or.inr (Or.inl rfl)
          · rcases List.mem_cons.mp hTn1 with rfl | hTn2
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl (List.mem_append_right _ hTn2)
      rcases Finset.mem_union.mp hU with hUd | hUp
      · rcases hT_cases with hTo | rfl | rfl
        · exact Finset.disjoint_left.mp hdisj_other_done
            (Finset.mem_biUnion.mpr ⟨T, List.mem_toFinset.mpr hTo, hxT⟩)
            (Finset.mem_biUnion.mpr ⟨U, hUd, hxU⟩)
        · exact Finset.disjoint_left.mp hdisj_S_done (hSp_sub (hASp hxT))
            (Finset.mem_biUnion.mpr ⟨U, hUd, hxU⟩)
        · exact Finset.disjoint_left.mp hdisj_S_done (hSp_sub (Finset.mem_sdiff.mp hxT).1)
            (Finset.mem_biUnion.mpr ⟨U, hUd, hxU⟩)
      · rcases hT_cases with hTo | rfl | rfl
        · exact Finset.disjoint_left.mp hdisj_S_other_bi
            (hSp_union ▸ Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨U, hUp, hxU⟩))
            (Finset.mem_biUnion.mpr ⟨T, List.mem_toFinset.mpr hTo, hxT⟩)
        · exact Finset.disjoint_left.mp hSp_disj_peel (hASp hxT)
            (Finset.mem_biUnion.mpr ⟨U, hUp, hxU⟩)
        · exact Finset.disjoint_left.mp hSp_disj_peel (Finset.mem_sdiff.mp hxT).1
            (Finset.mem_biUnion.mpr ⟨U, hUp, hxU⟩)
    del_card_le := by dsimp only; have := hInv.del_card_le; omega
    peel_inv := by
      dsimp only
      have hpi := hInv.peel_inv
      simp only [List.map_cons, List.sum_cons] at hpi ⊢
      have hsum_eq : (S.card - S_p.card) * (k - 1) +
          ((rest.map Finset.card).sum + (A.card + ((S_p \ A).card +
            (st.nextActive.map Finset.card).sum))) * (k - 1) =
          (S.card + (rest.map Finset.card).sum + (st.nextActive.map Finset.card).sum) *
            (k - 1) := by
        rw [← add_mul]; congr 1; omega
      omega
    cut_inv := by
      dsimp only
      have hci := hInv.cut_inv
      simp only [List.map_cons, List.sum_cons] at hci ⊢
      omega
    cost_inv := by
      dsimp only
      have hci := hInv.cost_inv
      simp only [hk_lt_n, ↓reduceIte] at hci ⊢
      rw [hdel2_card, add_mul, add_mul, hdiff_todo]
      have : (r * n + (n - ((S :: rest).map Finset.card).sum + S.card)) * B_v =
          (r * n + (n - ((S :: rest).map Finset.card).sum)) * B_v + S.card * B_v := by ring
      omega
  }

/-- Single randomized component step of Algorithm 3 (`main.tex:621–633`), preserving `Alg3MidInv`
with failure probability at most `1 / n ^ (c + 2)`. -/
private theorem alg3CompStep_exists {n k c U_upd U_fac T_mc_bound r : ℕ}
    (hk : 1 ≤ k) (hc : 1 ≤ c)
    {T_mc : ℕ → ℕ} (S_mc : StaticMinCutSolver T_mc)
    (hT_mc : ∀ m, m ≤ 1024 * (1045 + 2 * alg3CompReliability c n) * n → T_mc m ≤ T_mc_bound)
    {C τ : Type} {exec : Execution (dynamicGraphSpec n) C τ}
    (R : StateTransitionImpl (dynamicGraphSpec n) exec) {w : τ → ℕ}
    {Φ : DynamicGraphState n → C → ℕ}
    (hA : Amortized R w Φ (fun _ _ => U_upd))
    (hCompQ : SupportsCompNMCQueryAmortized R Φ U_fac)
    {G₀ : DynamicGraphState n} {c₀ : C} {S : Finset (Fin n)} {rest : List (Finset (Fin n))}
    {st : Alg3State n C}
    (hInv : Alg3MidInv (k := k) (U_upd := U_upd)
      (B_v := sparsifierQueryFactor (alg3CompReliability c n) n * U_fac +
        T_mc_bound * (1024 * (1045 + 2 * alg3CompReliability c n) + 1))
      R Φ G₀ c₀ r (S :: rest) st) :
    ∃ μ : PMF (Alg3State n C),
      μ.toOuterMeasure
        {st' | ¬Alg3MidInv (k := k) (U_upd := U_upd)
          (B_v := sparsifierQueryFactor (alg3CompReliability c n) n * U_fac +
            T_mc_bound * (1024 * (1045 + 2 * alg3CompReliability c n) + 1))
          R Φ G₀ c₀ r rest st'} ≤
        (1 : ℝ≥0∞) / ((n ^ (c + 2) : ℕ) : ℝ≥0∞) := by
  classical
  set B_v := sparsifierQueryFactor (alg3CompReliability c n) n * U_fac +
    T_mc_bound * (1024 * (1045 + 2 * alg3CompReliability c n) + 1)
  have hS_mem : S ∈ (S :: rest) ++ st.nextActive := List.mem_cons_self ..
  have hisoS : IsEdgeIsolated st.curG.toSimpleGraph S := hInv.isolated_all S hS_mem
  have hindS : ∀ u ∈ S, ∀ v ∈ S, st.curG.toSimpleGraph.Adj u v ↔ G₀.toSimpleGraph.Adj u v :=
    hInv.induced_all S hS_mem
  have hclS : IsKEdgeClosed (adjWeight G₀.toSimpleGraph) k S := hInv.closed_all S hS_mem
  have hdisj_cons := List.pairwise_cons.mp hInv.disj_all
  have hdisj_S_other : ∀ T ∈ rest ++ st.nextActive, Disjoint S T := hdisj_cons.1
  have hpw_other : (rest ++ st.nextActive).Pairwise Disjoint := hdisj_cons.2
  obtain ⟨hsum_cons, hdiff_todo, hcov_split, hdisj_S_done, hdisj_other_done, hdisj_S_other_bi⟩ :=
    alg3MidInv_cons_facts hInv
  have hps := peelLoop_spec G₀.toSimpleGraph k S
  generalize hpeel_eq : peelLoop G₀.toSimpleGraph k S = peelRes at hps
  rcases peelRes with ⟨S_p, peeled, E_peel⟩
  dsimp only at hps
  have hE_sub : E_peel ⊆ st.curG.edges := by
    intro e he
    obtain ⟨heG₀, hxS, _⟩ := hps.2.2.2.2.1 e he
    induction e using Sym2.ind with
    | _ u v =>
      have hadj₀ : G₀.toSimpleGraph.Adj u v := SimpleGraph.mem_edgeFinset.mp heG₀
      exact (dyn_adj_iff st.curG u v).mp
        ((hindS u (hxS u (Sym2.mem_mk_left u v)) v (hxS v (Sym2.mem_mk_right u v))).mpr hadj₀)
  obtain ⟨G₁, c₁, cost_peel, hG₁_edges, hr₁, hcost_peel⟩ :=
    dynamicGraph_deleteMany_amortized R hA hInv.rep E_peel hE_sub
  have hEpeel_subG₀ : E_peel ⊆ G₀.edges := by
    intro e he; exact G₀.toSimpleGraph_edgeFinset ▸ (hps.2.2.2.2.1 e he).1
  have hdel1_sub : st.delEdges ∪ E_peel ⊆ G₀.edges := Finset.union_subset hInv.del_sub hEpeel_subG₀
  have hG₁_eq : G₁.edges = G₀.edges \ (st.delEdges ∪ E_peel) := by
    rw [hG₁_edges, hInv.cur_eq, sdiff_sdiff_eq_sdiff_union]
  have hEpeel_disj : Disjoint st.delEdges E_peel := by
    rw [Finset.disjoint_left]
    intro e he1 he2
    have hm := hE_sub he2; rw [hInv.cur_eq, Finset.mem_sdiff] at hm; exact hm.2 he1
  have hdel1_card : (st.delEdges ∪ E_peel).card = st.delEdges.card + E_peel.card :=
    Finset.card_union_of_disjoint hEpeel_disj
  have hpeel_max : ∀ T ∈ peeled, IsMaximalKEdgeConnected (adjWeight G₀.toSimpleGraph) k T :=
    (hps.2.2.2.2.2.2.2.1 hclS).2
  have hSp_cl : IsKEdgeClosed (adjWeight G₀.toSimpleGraph) k S_p :=
    (hps.2.2.2.2.2.2.2.1 hclS).1
  have hother_G₁ : ∀ T ∈ rest ++ st.nextActive,
      IsEdgeIsolated G₁.toSimpleGraph T ∧
      (∀ u ∈ T, ∀ v ∈ T, G₁.toSimpleGraph.Adj u v ↔ G₀.toSimpleGraph.Adj u v) := fun T hT =>
    delete_inside_preserves_other hG₁_edges (hdisj_S_other T hT)
      (fun e he => (hps.2.2.2.2.1 e he).2.1)
      (hInv.isolated_all T (List.mem_cons_of_mem S hT))
      (hInv.induced_all T (List.mem_cons_of_mem S hT))
  have hS_le_n : S.card ≤ n := (Finset.card_le_univ S).trans (by rw [Fintype.card_fin])
  have hSp_le_S : S_p.card ≤ S.card := Finset.card_le_card hps.1
  have hSp_le_n : S_p.card ≤ n := hSp_le_S.trans hS_le_n
  by_cases hSp2 : 2 ≤ S_p.card
  · have hk_lt_n : k < n := by
      have hbig := hps.2.2.2.2.2.2.2.2 (Finset.card_pos.mp (by omega)) hk
      omega
    set G_S := inducedGraphOnFin G₁.toSimpleGraph S_p
    set δ_S := G_S.minDegree
    have hG₁_adj_Sp : ∀ u ∈ S_p, ∀ v ∈ S_p,
        G₁.toSimpleGraph.Adj u v ↔ G₀.toSimpleGraph.Adj u v := by
      intro u hu v hv
      rw [dyn_adj_iff G₁ u v, hG₁_edges, Finset.mem_sdiff, ← dyn_adj_iff st.curG u v,
        hindS u (hps.1 hu) v (hps.1 hv)]
      refine ⟨And.left, fun h => ⟨h, fun hmem => ?_⟩⟩
      obtain ⟨x, hxmem, hxnot⟩ := (hps.2.2.2.2.1 _ hmem).2.2
      rcases Sym2.mem_iff.mp hxmem with rfl | rfl <;> contradiction
    have hmin₁ : ∀ v ∈ S_p, k ≤ crossWeight (adjWeight G₁.toSimpleGraph) {v} (S_p \ {v}) := by
      intro v hv
      have hEq : crossWeight (adjWeight G₁.toSimpleGraph) {v} (S_p \ {v}) =
          crossWeight (adjWeight G₀.toSimpleGraph) {v} (S_p \ {v}) := by
        rw [crossWeight_eq_sum, crossWeight_eq_sum]
        refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
        have haS : a ∈ S_p := by rwa [Finset.mem_singleton.mp ha]
        have hbS : b ∈ S_p := (Finset.mem_sdiff.mp hb).1
        by_cases h : G₀.toSimpleGraph.Adj a b
        · rw [adjWeight_of_adj ((hG₁_adj_Sp a haS b hbS).mpr h), adjWeight_of_adj h]
        · rw [adjWeight_of_not_adj (mt (hG₁_adj_Sp a haS b hbS).mp h), adjWeight_of_not_adj h]
      rw [hEq]; exact hps.2.1 v hv
    have hδ : 1 ≤ δ_S := hk.trans (k_le_inducedGraphOnFin_minDegree G₁.toSimpleGraph S_p hSp2 hmin₁)
    have hminG : ∀ v : Fin S_p.card, δ_S ≤ G_S.degree v := fun v => G_S.minDegree_le_degree v
    set c_comp := alg3CompReliability c n
    have hc_comp : 1 ≤ c_comp := by
      dsimp only [c_comp]; rw [alg3CompReliability_eq]
      exact Nat.mul_pos (by omega) (Nat.succ_pos _)
    have hiso₁ : IsEdgeIsolated G₁.toSimpleGraph S_p := by
      refine isEdgeIsolated_iff.mpr fun u hu v hv hadj => ?_
      have hmem₁ := (dyn_adj_iff G₁ u v).mp hadj
      rw [hG₁_edges, Finset.mem_sdiff] at hmem₁
      have hadj_cur : st.curG.toSimpleGraph.Adj u v := (dyn_adj_iff st.curG u v).mpr hmem₁.1
      have hvS : v ∈ S := by
        by_contra hnv
        exact isEdgeIsolated_iff.mp hisoS u (hps.1 hu) v hnv hadj_cur
      have hadj₀ : G₀.toSimpleGraph.Adj u v := (hindS u (hps.1 hu) v hvS).mp hadj_cur
      exact hmem₁.2 (hps.2.2.2.2.2.1 u (hps.1 hu) v hvS hadj₀ (Or.inr hv))
    obtain ⟨hprob_S, hdet_S⟩ := hCompQ.query S_p hr₁ hiso₁ hSp2 hδ rfl hc_comp
    have hgood_next : ∀ ω : Fin (votingNumSamples S_p.card c_comp) → TwoOutChoice G_S,
        VotingSparsifierGood G_S δ_S c_comp ω →
        ∃ st' : Alg3State n C,
          Alg3MidInv (k := k) (U_upd := U_upd) (B_v := B_v) R Φ G₀ c₀ r rest st' := by
      intro ω hgood
      obtain ⟨E_con, E_out, c₂, cost_nmc, _, hEout_eq, hr₂, hEout_card, hnmc₁, hcost_nmc⟩ :=
        hdet_S ω hgood
      have hW_eq : inducedWeight (adjWeight G₁.toSimpleGraph) S_p =
          inducedWeight (adjWeight G₀.toSimpleGraph) S_p :=
        inducedWeight_eq_of_adj_iff hG₁_adj_Sp
      have hnmc₀ : IsNMCSparsifier (inducedWeight (adjWeight G₀.toSimpleGraph) S_p)
          (contractMap id (E_con : Set (Sym2 (Fin S_p.card))) ∘ (compEquiv S_p).symm)
          (contractedWeight id G_S.edgeFinset (E_con : Set (Sym2 (Fin S_p.card)))) :=
        hW_eq ▸ hnmc₁
      obtain ⟨cost_mc, hcost_mc_raw, hbranch⟩ :=
        component_step_of_nmc hSp2 hSp_cl hps.2.1 hnmc₀ S_mc
      have hm_hat_le :
          totalDoubledWeight (contractedWeight id G_S.edgeFinset
            (E_con : Set (Sym2 (Fin S_p.card)))) / 2 ≤
            1024 * (1045 + 2 * c_comp) * S_p.card := by
        have h1 := totalDoubledWeight_contracted_le_card
          (E_all := G_S.edgeFinset) (E_con := E_con)
        rw [← hEout_eq] at h1
        exact h1.trans hEout_card
      have hcost_mc_le : cost_mc ≤ T_mc_bound * (1024 * (1045 + 2 * c_comp) + 1) * S_p.card := by
        have hTle := hT_mc _ (hm_hat_le.trans (Nat.mul_le_mul_left _ hSp_le_n))
        have hm1 : totalDoubledWeight (contractedWeight id G_S.edgeFinset
            (E_con : Set (Sym2 (Fin S_p.card)))) / 2 + 1 ≤
            (1024 * (1045 + 2 * c_comp) + 1) * S_p.card := by
          rw [add_mul, one_mul]; omega
        calc cost_mc ≤ T_mc _ * (_ + 1) := hcost_mc_raw
          _ ≤ T_mc_bound * ((1024 * (1045 + 2 * c_comp) + 1) * S_p.card) :=
              Nat.mul_le_mul hTle hm1
          _ = T_mc_bound * (1024 * (1045 + 2 * c_comp) + 1) * S_p.card := by ring
      have hcost_nmc_le :
          cost_nmc + Φ G₁ c₂ ≤
            sparsifierQueryFactor c_comp n * U_fac * S_p.card + Φ G₁ c₁ := by
        have hsp_mono := sparsifierQueryFactor_mono_right (c_r := c_comp) hSp_le_n
        have hmul : sparsifierQueryFactor c_comp S_p.card * S_p.card * U_fac ≤
            sparsifierQueryFactor c_comp n * U_fac * S_p.card := by
          calc sparsifierQueryFactor c_comp S_p.card * S_p.card * U_fac
              = sparsifierQueryFactor c_comp S_p.card * U_fac * S_p.card := by ring
            _ ≤ sparsifierQueryFactor c_comp n * U_fac * S_p.card :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsp_mono)
        omega
      have hcomb_cost : cost_nmc + cost_mc + Φ G₁ c₂ ≤ B_v * S_p.card + Φ G₁ c₁ := by
        have hBv : B_v * S_p.card =
            sparsifierQueryFactor c_comp n * U_fac * S_p.card +
              T_mc_bound * (1024 * (1045 + 2 * c_comp) + 1) * S_p.card := by
          dsimp only [B_v]; ring
        omega
      rcases hbranch with hmax | ⟨A, E_cut, hASp, hAcard, hBcard, hAcl, hBcl,
        hEcut_G₀, hEcut_lt, hEcut_mem, hEcut_cov⟩
      · exact alg3_branch_maximal hInv hk_lt_n hps.1 hps.2.2.1 hps.2.2.2.2.2.2.1 hr₂ hdel1_sub
          hG₁_eq hdel1_card hpeel_max hmax hother_G₁ hcost_peel hcomb_cost
      · exact alg3_branch_split R hA hInv hk_lt_n hps.1 hps.2.2.1 hps.2.2.2.1 hps.2.2.2.2.2.2.1
          hr₂ hdel1_sub hG₁_eq hdel1_card hiso₁ hG₁_adj_Sp hpeel_max hother_G₁ hcost_peel
          hcomb_cost hASp hAcard hBcard hAcl hBcl hEcut_G₀ hEcut_lt hEcut_mem hEcut_cov
    let f : (Fin (votingNumSamples S_p.card c_comp) → TwoOutChoice G_S) → PMF (Alg3State n C) :=
      fun ω =>
        if hgood : VotingSparsifierGood G_S δ_S c_comp ω then
          PMF.pure (hgood_next ω hgood).choose
        else
          PMF.pure st
    refine ⟨(PMF.iid (twoOutPMF G_S hδ hminG) (votingNumSamples S_p.card c_comp)).bind f, ?_⟩
    have hbind := pmf_bind_fail_le
      (PMF.iid (twoOutPMF G_S hδ hminG) (votingNumSamples S_p.card c_comp)) f
      (VotingSparsifierGood G_S δ_S c_comp)
      (Alg3MidInv (k := k) (U_upd := U_upd) (B_v := B_v) R Φ G₀ c₀ r rest)
      ((1 : ℝ≥0∞) / ((n ^ (c + 2) : ℕ) : ℝ≥0∞)) 0
      (hprob_S.trans (inv_pow_comp_le hSp2))
    rw [add_zero] at hbind
    refine hbind fun ω hgood => ?_
    dsimp only [f]
    rw [dite_eq_left_of_eq_true (eq_true hgood),
      pmf_pure_fail_zero (hgood_next ω hgood).choose_spec]
  · have hSp_empty : S_p = ∅ := by
      by_contra hne
      have hbig := hps.2.2.2.2.2.2.2.2 (Finset.nonempty_iff_ne_empty.mpr hne) hk
      omega
    let st' : Alg3State n C :=
      ⟨st.nextActive, st.done ∪ peeled, G₁, c₁, st.delEdges ∪ E_peel,
        st.peelCount + E_peel.card, st.cutCount, st.nmcMcCost, st.updCost + cost_peel⟩
    have hInv' : Alg3MidInv (k := k) (U_upd := U_upd) (B_v := B_v) R Φ G₀ c₀ r rest st' := {
      rep := hr₁
      del_sub := hdel1_sub
      cur_eq := hG₁_eq
      disj_all := hpw_other
      nonempty_all := fun T hT => hInv.nonempty_all T (List.mem_cons_of_mem S hT)
      todo_size := fun T hT => hInv.todo_size T (List.mem_cons_of_mem S hT)
      next_size := hInv.next_size
      closed_all := fun T hT => hInv.closed_all T (List.mem_cons_of_mem S hT)
      isolated_all := fun T hT => (hother_G₁ T hT).1
      induced_all := fun T hT => (hother_G₁ T hT).2
      done_max := fun T hT => by
        rcases Finset.mem_union.mp hT with hd | hp
        · exact hInv.done_max T hd
        · exact hpeel_max T hp
      cover := by
        dsimp only [st']
        rw [Finset.union_biUnion, ← hcov_split, ← hps.2.2.1, hSp_empty, Finset.empty_union]
        ext x; simp only [Finset.mem_union]; tauto
      disj_done := by
        dsimp only [st']
        rw [Finset.union_biUnion, Finset.disjoint_union_right]
        exact ⟨hdisj_other_done,
          (hdisj_S_other_bi.mono_left (hps.2.2.1 ▸ Finset.subset_union_right)).symm⟩
      del_card_le := by dsimp only [st']; have := hInv.del_card_le; omega
      peel_inv := by
        dsimp only [st']
        have hpeel_bd := hps.2.2.2.2.2.2.1
        rw [hSp_empty, Finset.card_empty, Nat.sub_zero] at hpeel_bd
        have hpi := hInv.peel_inv
        rw [hsum_cons] at hpi
        have h2 : (S.card + (rest.map Finset.card).sum +
            (st.nextActive.map Finset.card).sum) * (k - 1) =
            S.card * (k - 1) + ((rest.map Finset.card).sum +
            (st.nextActive.map Finset.card).sum) * (k - 1) := by ring
        omega
      cut_inv := by
        dsimp only [st']
        have hci := hInv.cut_inv
        simp only [List.map_cons, List.sum_cons] at hci
        omega
      cost_inv := by
        dsimp only [st']
        have hci := hInv.cost_inv
        rw [hdel1_card, add_mul]
        by_cases hkn : k < n
        · simp only [hkn, ↓reduceIte] at hci ⊢
          rw [hdiff_todo]
          have : (r * n + (n - ((S :: rest).map Finset.card).sum + S.card)) * B_v =
              (r * n + (n - ((S :: rest).map Finset.card).sum)) * B_v + S.card * B_v := by ring
          omega
        · simp only [hkn, ↓reduceIte] at hci ⊢
          omega
    }
    exact ⟨PMF.pure st', by rw [pmf_pure_fail_zero hInv']; exact bot_le⟩

/-- One-round union bound across an active list `todo`. -/
private theorem alg3ProcessList_exists {n k c U_upd U_fac T_mc_bound r : ℕ}
    (hk : 1 ≤ k) (hc : 1 ≤ c)
    {T_mc : ℕ → ℕ} (S_mc : StaticMinCutSolver T_mc)
    (hT_mc : ∀ m, m ≤ 1024 * (1045 + 2 * alg3CompReliability c n) * n → T_mc m ≤ T_mc_bound)
    {C τ : Type} {exec : Execution (dynamicGraphSpec n) C τ}
    (R : StateTransitionImpl (dynamicGraphSpec n) exec) {w : τ → ℕ}
    {Φ : DynamicGraphState n → C → ℕ}
    (hA : Amortized R w Φ (fun _ _ => U_upd))
    (hCompQ : SupportsCompNMCQueryAmortized R Φ U_fac)
    {G₀ : DynamicGraphState n} {c₀ : C} :
    ∀ (todo : List (Finset (Fin n))) (st : Alg3State n C),
      Alg3MidInv (k := k) (U_upd := U_upd)
        (B_v := sparsifierQueryFactor (alg3CompReliability c n) n * U_fac +
          T_mc_bound * (1024 * (1045 + 2 * alg3CompReliability c n) + 1))
        R Φ G₀ c₀ r todo st →
      ∃ μ : PMF (Alg3State n C),
        μ.toOuterMeasure
          {st' | ¬Alg3MidInv (k := k) (U_upd := U_upd)
            (B_v := sparsifierQueryFactor (alg3CompReliability c n) n * U_fac +
              T_mc_bound * (1024 * (1045 + 2 * alg3CompReliability c n) + 1))
            R Φ G₀ c₀ r [] st'} ≤
          (todo.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / ((n ^ (c + 2) : ℕ) : ℝ≥0∞))
  | [], st, hInv => ⟨PMF.pure st, by simp [pmf_pure_fail_zero hInv]⟩
  | S :: rest, st, hInv => by
    classical
    obtain ⟨μ₁, hμ₁⟩ := alg3CompStep_exists hk hc S_mc hT_mc R hA hCompQ hInv
    let f : Alg3State n C → PMF (Alg3State n C) := fun st₁ =>
      if h : Alg3MidInv (k := k) (U_upd := U_upd)
          (B_v := sparsifierQueryFactor (alg3CompReliability c n) n * U_fac +
            T_mc_bound * (1024 * (1045 + 2 * alg3CompReliability c n) + 1))
          R Φ G₀ c₀ r rest st₁ then
        (alg3ProcessList_exists hk hc S_mc hT_mc R hA hCompQ rest st₁ h).choose
      else
        PMF.pure st₁
    refine ⟨μ₁.bind f, ?_⟩
    have hbind := pmf_bind_fail_le μ₁ f
      (Alg3MidInv (k := k) (U_upd := U_upd)
        (B_v := sparsifierQueryFactor (alg3CompReliability c n) n * U_fac +
          T_mc_bound * (1024 * (1045 + 2 * alg3CompReliability c n) + 1))
        R Φ G₀ c₀ r rest)
      (Alg3MidInv (k := k) (U_upd := U_upd)
        (B_v := sparsifierQueryFactor (alg3CompReliability c n) n * U_fac +
          T_mc_bound * (1024 * (1045 + 2 * alg3CompReliability c n) + 1))
        R Φ G₀ c₀ r [])
      ((1 : ℝ≥0∞) / ((n ^ (c + 2) : ℕ) : ℝ≥0∞))
      ((rest.length : ℝ≥0∞) * ((1 : ℝ≥0∞) / ((n ^ (c + 2) : ℕ) : ℝ≥0∞)))
      hμ₁
      (fun st₁ hInv₁ => by
        dsimp only [f]
        rw [dite_eq_left_of_eq_true (eq_true hInv₁)]
        exact (alg3ProcessList_exists hk hc S_mc hT_mc R hA hCompQ rest st₁ hInv₁).choose_spec)
    refine hbind.trans (le_of_eq ?_)
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
    ring

/-- Round transition from the end of round `r` (`todo = []`) to the start of round `r + 1`. -/
private theorem alg3MidInv_next_round {n k U_upd B_v r : ℕ} {C τ : Type}
    {exec : Execution (dynamicGraphSpec n) C τ}
    {R : StateTransitionImpl (dynamicGraphSpec n) exec} {Φ : DynamicGraphState n → C → ℕ}
    {G₀ : DynamicGraphState n} {c₀ : C} {st : Alg3State n C}
    (hInv : Alg3MidInv (k := k) (U_upd := U_upd) (B_v := B_v) R Φ G₀ c₀ r [] st) :
    Alg3MidInv (k := k) (U_upd := U_upd) (B_v := B_v) R Φ G₀ c₀ (r + 1) st.nextActive
      { st with nextActive := [] } := {
  rep := hInv.rep
  del_sub := hInv.del_sub
  cur_eq := hInv.cur_eq
  disj_all := by simpa using hInv.disj_all
  nonempty_all := by simpa using hInv.nonempty_all
  todo_size := hInv.next_size
  next_size := fun _ h => nomatch h
  closed_all := by simpa using hInv.closed_all
  isolated_all := by simpa using hInv.isolated_all
  induced_all := by simpa using hInv.induced_all
  done_max := hInv.done_max
  cover := by simpa using hInv.cover
  disj_done := by simpa using hInv.disj_done
  del_card_le := hInv.del_card_le
  peel_inv := by have := hInv.peel_inv; simpa [add_comm] using this
  cut_inv := by have := hInv.cut_inv; simpa using this
  cost_inv := by
    have hci := hInv.cost_inv
    by_cases hkn : k < n
    · simp only [hkn, ↓reduceIte, List.map_nil, List.sum_nil, Nat.sub_zero] at hci ⊢
      have hmul : (r * n + n) * B_v ≤
          ((r + 1) * n + (n - (st.nextActive.map Finset.card).sum)) * B_v := by
        refine Nat.mul_le_mul_right B_v ?_
        have : (r + 1) * n = r * n + n := by ring
        omega
      omega
    · simp only [hkn, ↓reduceIte] at hci ⊢
      exact hci
}

/-- Multi-round existence and union bound for `t ≥ 1` rounds of Algorithm 3. -/
private theorem alg3Rounds_exists {n k c U_upd U_fac T_mc_bound : ℕ}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hc : 1 ≤ c)
    {T_mc : ℕ → ℕ} (S_mc : StaticMinCutSolver T_mc)
    (hT_mc : ∀ m, m ≤ 1024 * (1045 + 2 * alg3CompReliability c n) * n → T_mc m ≤ T_mc_bound)
    {C τ : Type} {exec : Execution (dynamicGraphSpec n) C τ}
    (R : StateTransitionImpl (dynamicGraphSpec n) exec) {w : τ → ℕ}
    {Φ : DynamicGraphState n → C → ℕ}
    (hA : Amortized R w Φ (fun _ _ => U_upd))
    (hCompQ : SupportsCompNMCQueryAmortized R Φ U_fac)
    {G₀ : DynamicGraphState n} {c₀ : C} (hr₀ : R.rep G₀ c₀) :
    ∀ t : ℕ, 1 ≤ t →
      ∃ μ : PMF (Alg3State n C),
        μ.toOuterMeasure
          {st' | ¬Alg3MidInv (k := k) (U_upd := U_upd)
            (B_v := sparsifierQueryFactor (alg3CompReliability c n) n * U_fac +
              T_mc_bound * (1024 * (1045 + 2 * alg3CompReliability c n) + 1))
            R Φ G₀ c₀ (t - 1) [] st'} ≤
          (t : ℝ≥0∞) * ((n : ℝ≥0∞) * ((1 : ℝ≥0∞) / ((n ^ (c + 2) : ℕ) : ℝ≥0∞))) := by
  classical
  intro t ht
  induction t with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · let st₀ : Alg3State n C := ⟨[], ∅, G₀, c₀, ∅, 0, 0, 0, 0⟩
      have hInv0 : Alg3MidInv (k := k) (U_upd := U_upd)
          (B_v := sparsifierQueryFactor (alg3CompReliability c n) n * U_fac +
            T_mc_bound * (1024 * (1045 + 2 * alg3CompReliability c n) + 1))
          R Φ G₀ c₀ 0 [Finset.univ] st₀ := {
        rep := hr₀
        del_sub := Finset.empty_subset _
        cur_eq := by simp [st₀]
        disj_all := by simp [st₀]
        nonempty_all := fun S hS => by
          simp only [st₀, List.append_nil, List.mem_singleton] at hS; subst hS
          exact Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
        todo_size := fun S hS => by
          rw [List.mem_singleton] at hS; subst hS; simp [Fintype.card_fin]
        next_size := fun _ h => nomatch h
        closed_all := fun S hS => by
          simp only [st₀, List.append_nil, List.mem_singleton] at hS; subst hS
          exact isKEdgeClosed_univ _ k
        isolated_all := fun S hS => by
          simp only [st₀, List.append_nil, List.mem_singleton] at hS; subst hS
          exact isEdgeIsolated_iff.mpr fun _ _ v hv => absurd (Finset.mem_univ v) hv
        induced_all := fun _ _ _ _ _ _ => Iff.rfl
        done_max := fun _ h => nomatch h
        cover := by simp [st₀]
        disj_done := by simp [st₀]
        del_card_le := by simp [st₀]
        peel_inv := by simp [st₀, Fintype.card_fin]
        cut_inv := by simp [st₀, Fintype.card_fin]
        cost_inv := by simp [st₀, Fintype.card_fin]
      }
      obtain ⟨μ, hμ⟩ := alg3ProcessList_exists hk hc S_mc hT_mc R hA hCompQ [Finset.univ] st₀ hInv0
      refine ⟨μ, hμ.trans ?_⟩
      simp only [List.length_singleton, Nat.cast_one, one_mul, Nat.zero_add]
      have hn1 : (1 : ℝ≥0∞) ≤ (n : ℝ≥0∞) := by exact_mod_cast (by omega : 1 ≤ n)
      calc (1 : ℝ≥0∞) / ((n ^ (c + 2) : ℕ) : ℝ≥0∞)
          = 1 * ((1 : ℝ≥0∞) / ((n ^ (c + 2) : ℕ) : ℝ≥0∞)) := (one_mul _).symm
        _ ≤ (n : ℝ≥0∞) * ((1 : ℝ≥0∞) / ((n ^ (c + 2) : ℕ) : ℝ≥0∞)) :=
            mul_le_mul_left hn1 _
    · have hm1 : 1 ≤ m := Nat.pos_of_ne_zero hm0
      obtain ⟨μ_prev, hμ_prev⟩ := ih hm1
      have hsub : m - 1 + 1 = m := by omega
      let f : Alg3State n C → PMF (Alg3State n C) := fun st₁ =>
        if h : Alg3MidInv (k := k) (U_upd := U_upd)
            (B_v := sparsifierQueryFactor (alg3CompReliability c n) n * U_fac +
              T_mc_bound * (1024 * (1045 + 2 * alg3CompReliability c n) + 1))
            R Φ G₀ c₀ (m - 1) [] st₁ then
          (alg3ProcessList_exists hk hc S_mc hT_mc R hA hCompQ st₁.nextActive
            { st₁ with nextActive := [] } (hsub ▸ alg3MidInv_next_round h)).choose
        else
          PMF.pure st₁
      refine ⟨μ_prev.bind f, ?_⟩
      have hbind := pmf_bind_fail_le μ_prev f
        (Alg3MidInv (k := k) (U_upd := U_upd)
          (B_v := sparsifierQueryFactor (alg3CompReliability c n) n * U_fac +
            T_mc_bound * (1024 * (1045 + 2 * alg3CompReliability c n) + 1))
          R Φ G₀ c₀ (m - 1) [])
        (Alg3MidInv (k := k) (U_upd := U_upd)
          (B_v := sparsifierQueryFactor (alg3CompReliability c n) n * U_fac +
            T_mc_bound * (1024 * (1045 + 2 * alg3CompReliability c n) + 1))
          R Φ G₀ c₀ m [])
        ((m : ℝ≥0∞) * ((n : ℝ≥0∞) * ((1 : ℝ≥0∞) / ((n ^ (c + 2) : ℕ) : ℝ≥0∞))))
        ((n : ℝ≥0∞) * ((1 : ℝ≥0∞) / ((n ^ (c + 2) : ℕ) : ℝ≥0∞)))
        hμ_prev
      refine (hbind fun st₁ hInv₁ => ?_).trans (le_of_eq ?_)
      · dsimp only [f]
        rw [dite_eq_left_of_eq_true (eq_true hInv₁)]
        have hstep := (alg3ProcessList_exists hk hc S_mc hT_mc R hA hCompQ st₁.nextActive
          { st₁ with nextActive := [] } (hsub ▸ alg3MidInv_next_round hInv₁)).choose_spec
        have hlen : st₁.nextActive.length ≤ n :=
          (list_length_le_sum_card st₁.nextActive (by simpa using hInv₁.nonempty_all)).trans
            (list_sum_card_le (by simpa using hInv₁.disj_all))
        exact hstep.trans (mul_le_mul_left (Nat.cast_le.mpr hlen) _)
      · simp only [Nat.cast_add, Nat.cast_one]
        ring

/-- **Unified Algorithm 3 Master Theorem (`main.tex`,
lines 598–635)**:
Given any amortized (or worst-case, with `Φ = 0`) dynamic graph structure `R` on `Fin n` (`n ≥ 2`)
supporting edge updates in amortized cost `U_upd` and component-level NMC sparsifier queries in
cost `sparsifierQueryFactor c_comp |S| * |S| * U_fac`, together with any `StaticMinCutSolver T_mc`
bounded by `T_mc_bound` on sparsifiers of size `≤ 1024 * (1045 + 2 * c_comp) * n`, Algorithm 3
produces a `PMF` over `(P, c_end, cost)` such that with probability at least `1 - 1 / n ^ c`:
* `P = maximalKEdgePartition (adjWeight G₀.toSimpleGraph) k`,
* `R.rep G₀ c_end` (the dynamic graph is restored to `G₀`), and
* `cost + Φ G₀ c_end ≤ 2 * min G₀.edges.card (n * k) * U_upd +
    (if k < n then 2 * B_v * (n ^ 2 / k) else 0) + Φ G₀ c₀`. -/
theorem alg3_master {n k c U_upd U_fac T_mc_bound : ℕ}
    (hn : 2 ≤ n) (hk : 1 ≤ k) (hc : 1 ≤ c)
    {T_mc : ℕ → ℕ} (S_mc : StaticMinCutSolver T_mc)
    (hT_mc : ∀ m, m ≤ 1024 * (1045 + 2 * alg3CompReliability c n) * n → T_mc m ≤ T_mc_bound)
    {C τ : Type} {exec : Execution (dynamicGraphSpec n) C τ}
    (R : StateTransitionImpl (dynamicGraphSpec n) exec) {w : τ → ℕ}
    {Φ : DynamicGraphState n → C → ℕ}
    (hA : Amortized R w Φ (fun _ _ => U_upd))
    (hCompQ : SupportsCompNMCQueryAmortized R Φ U_fac)
    {G₀ : DynamicGraphState n} {c₀ : C} (hr₀ : R.rep G₀ c₀) :
    let B_v := sparsifierQueryFactor (alg3CompReliability c n) n * U_fac +
      T_mc_bound * (1024 * (1045 + 2 * alg3CompReliability c n) + 1)
    ∃ μ : PMF (Finset (Finset (Fin n)) × C × ℕ),
      μ.toOuterMeasure {r | ¬(
        r.1 = maximalKEdgePartition (adjWeight G₀.toSimpleGraph) k ∧
        R.rep G₀ r.2.1 ∧
        r.2.2 + Φ G₀ r.2.1 ≤
          2 * min G₀.edges.card (n * k) * U_upd +
            (if k < n then 2 * B_v * (n ^ 2 / k) else 0) + Φ G₀ c₀)} ≤
        (1 : ℝ≥0∞) / ((n ^ c : ℕ) : ℝ≥0∞) := by
  classical
  intro B_v
  let R_max := n / (k + 1) + 1
  obtain ⟨μ_run, hrun_prob⟩ :=
    alg3Rounds_exists hn hk hc S_mc hT_mc R hA hCompQ hr₀ R_max (Nat.succ_pos _)
  have hRmax_le_n : R_max ≤ n := by
    have hdiv : n / (k + 1) ≤ n / 2 := Nat.div_le_div_left (by omega) (by norm_num)
    omega
  have hprob_total :
      (R_max : ℝ≥0∞) * ((n : ℝ≥0∞) * ((1 : ℝ≥0∞) / ((n ^ (c + 2) : ℕ) : ℝ≥0∞))) ≤
        (1 : ℝ≥0∞) / ((n ^ c : ℕ) : ℝ≥0∞) := by
    calc (R_max : ℝ≥0∞) * ((n : ℝ≥0∞) * ((1 : ℝ≥0∞) / ((n ^ (c + 2) : ℕ) : ℝ≥0∞)))
        ≤ (n : ℝ≥0∞) * ((n : ℝ≥0∞) * ((1 : ℝ≥0∞) / ((n ^ (c + 2) : ℕ) : ℝ≥0∞))) :=
          mul_le_mul_left (Nat.cast_le.mpr hRmax_le_n) _
      _ = (1 : ℝ≥0∞) / ((n ^ c : ℕ) : ℝ≥0∞) := by
          have hn0 : (n : ℝ≥0∞) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
          have hntop : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
          have hnn0 : (n : ℝ≥0∞) * (n : ℝ≥0∞) ≠ 0 := mul_ne_zero hn0 hn0
          have hnn_top : (n : ℝ≥0∞) * (n : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top hntop hntop
          let nn : ℝ≥0∞ := (n : ℝ≥0∞) * (n : ℝ≥0∞)
          have hpow : ((n ^ (c + 2) : ℕ) : ℝ≥0∞) = nn * ((n ^ c : ℕ) : ℝ≥0∞) := by
            dsimp only [nn]; push_cast [pow_add, pow_two]; ring
          rw [hpow, ← mul_assoc]
          change nn * (1 / (nn * ((n ^ c : ℕ) : ℝ≥0∞))) = 1 / ((n ^ c : ℕ) : ℝ≥0∞)
          rw [mul_one_div, show nn / (nn * ((n ^ c : ℕ) : ℝ≥0∞)) =
            (nn * 1) / (nn * ((n ^ c : ℕ) : ℝ≥0∞)) by rw [mul_one],
            ENNReal.mul_div_mul_left _ _ hnn0 hnn_top]
  have hrestore : ∀ st : Alg3State n C,
      Alg3MidInv (k := k) (U_upd := U_upd) (B_v := B_v) R Φ G₀ c₀ (R_max - 1) [] st →
      ∃ r : Finset (Finset (Fin n)) × C × ℕ,
        r.1 = maximalKEdgePartition (adjWeight G₀.toSimpleGraph) k ∧
        R.rep G₀ r.2.1 ∧
        r.2.2 + Φ G₀ r.2.1 ≤
          2 * min G₀.edges.card (n * k) * U_upd +
            (if k < n then 2 * B_v * (n ^ 2 / k) else 0) + Φ G₀ c₀ := by
    intro st hInv
    have hloop : ∀ e ∈ st.delEdges, ¬e.IsDiag := fun e he => G₀.loopless e (hInv.del_sub he)
    have hdisj : Disjoint st.delEdges st.curG.edges := by
      rw [hInv.cur_eq, Finset.disjoint_left]
      intro e he hsd; exact (Finset.mem_sdiff.mp hsd).2 he
    obtain ⟨G_end, c_end, cost_ins, hGend_edges, hr_end, hins_cost⟩ :=
      dynamicGraph_insertMany_amortized R hA hInv.rep st.delEdges hloop hdisj
    have hGend_eq : G_end = G₀ := dynState_ext (by
      rw [hGend_edges, hInv.cur_eq, Finset.sdiff_union_of_subset hInv.del_sub])
    rw [hGend_eq] at hr_end hins_cost
    have hnext_empty : st.nextActive = [] := by
      by_contra hne
      obtain ⟨S, hS⟩ := List.exists_mem_of_ne_nil st.nextActive hne
      have hSpos : 1 ≤ S.card := Finset.card_pos.mpr (hInv.nonempty_all S (by simpa using hS))
      have hSsz := hInv.next_size S hS
      have hsub : R_max - 1 + 1 = R_max := Nat.sub_add_cancel (Nat.succ_pos _)
      rw [hsub] at hSsz
      have hdiv_gt : n < R_max * (k + 1) := by
        dsimp only [R_max]
        have hmod := Nat.div_add_mod n (k + 1)
        have hlt := Nat.mod_lt n (Nat.succ_pos k)
        nlinarith
      omega
    have hP_eq : st.done = maximalKEdgePartition (adjWeight G₀.toSimpleGraph) k := by
      refine eq_maximalKEdgePartition_of_cover hInv.done_max ?_
      have hcov := hInv.cover
      rw [hnext_empty] at hcov
      simpa using hcov
    have hdel_le_min : st.delEdges.card ≤ min G₀.edges.card (n * k) := by
      refine le_min (Finset.card_le_card hInv.del_sub) ?_
      have hpeel_le : st.peelCount ≤ n * (k - 1) := by have := hInv.peel_inv; omega
      have hcut_le : st.cutCount ≤ n := by have := hInv.cut_inv; omega
      have hdel_le := hInv.del_card_le
      have hnk : n * (k - 1) + n = n * k := by
        cases k with
        | zero => omega
        | succ k' => simp [Nat.mul_succ]
      omega
    refine ⟨(st.done, c_end, st.updCost + st.nmcMcCost + cost_ins), hP_eq, hr_end, ?_⟩
    have hci := hInv.cost_inv
    have h2del : st.delEdges.card * U_upd + st.delEdges.card * U_upd =
        2 * st.delEdges.card * U_upd := by ring
    have hdel_mul : 2 * st.delEdges.card * U_upd ≤ 2 * min G₀.edges.card (n * k) * U_upd :=
      Nat.mul_le_mul_right U_upd (Nat.mul_le_mul_left 2 hdel_le_min)
    by_cases hkn : k < n
    · simp only [hkn, ↓reduceIte, List.map_nil, List.sum_nil, Nat.sub_zero] at hci ⊢
      have hR_bound : ((R_max - 1) * n + n) ≤ 2 * (n ^ 2 / k) := by
        have h1 : (R_max - 1) * n + n = R_max * n := by
          have : R_max - 1 + 1 = R_max := Nat.sub_add_cancel (Nat.succ_pos _)
          calc (R_max - 1) * n + n = (R_max - 1 + 1) * n := by ring
            _ = R_max * n := by rw [this]
        rw [h1]
        have h2 : n / (k + 1) * n ≤ n ^ 2 / k := by
          rw [Nat.le_div_iff_mul_le hk]
          have hd : n / (k + 1) * (k + 1) ≤ n := Nat.div_mul_le_self n (k + 1)
          have hdk : n / (k + 1) * k ≤ n := by nlinarith
          calc n / (k + 1) * n * k = (n / (k + 1) * k) * n := by ring
            _ ≤ n * n := Nat.mul_le_mul_right n hdk
            _ = n ^ 2 := (sq n).symm
        have h3 : n ≤ n ^ 2 / k := by
          rw [Nat.le_div_iff_mul_le hk]
          calc n * k ≤ n * n := Nat.mul_le_mul_left n (by omega)
            _ = n ^ 2 := (sq n).symm
        dsimp only [R_max]
        rw [add_mul, one_mul]
        omega
      have hBv_bound : ((R_max - 1) * n + n) * B_v ≤ 2 * B_v * (n ^ 2 / k) := by
        calc ((R_max - 1) * n + n) * B_v ≤ 2 * (n ^ 2 / k) * B_v :=
              Nat.mul_le_mul_right B_v hR_bound
          _ = 2 * B_v * (n ^ 2 / k) := by ring
      omega
    · simp only [hkn, ↓reduceIte] at hci ⊢
      omega
  let restore : Alg3State n C → PMF (Finset (Finset (Fin n)) × C × ℕ) := fun st =>
    if h : Alg3MidInv (k := k) (U_upd := U_upd) (B_v := B_v) R Φ G₀ c₀ (R_max - 1) [] st then
      PMF.pure (hrestore st h).choose
    else
      PMF.pure (st.done, c₀, 0)
  refine ⟨μ_run.bind restore, ?_⟩
  have hbind := pmf_bind_fail_le μ_run restore
    (Alg3MidInv (k := k) (U_upd := U_upd) (B_v := B_v) R Φ G₀ c₀ (R_max - 1) [])
    (fun r => r.1 = maximalKEdgePartition (adjWeight G₀.toSimpleGraph) k ∧
      R.rep G₀ r.2.1 ∧
      r.2.2 + Φ G₀ r.2.1 ≤
        2 * min G₀.edges.card (n * k) * U_upd +
          (if k < n then 2 * B_v * (n ^ 2 / k) else 0) + Φ G₀ c₀)
    ((1 : ℝ≥0∞) / ((n ^ c : ℕ) : ℝ≥0∞)) 0
    (hrun_prob.trans hprob_total)
  rw [add_zero] at hbind
  refine hbind fun st hInv => ?_
  dsimp only [restore]
  rw [dite_eq_left_of_eq_true (eq_true hInv)]
  exact le_of_eq (pmf_pure_fail_zero (Q := fun r : Finset (Finset (Fin n)) × C × ℕ =>
    r.1 = maximalKEdgePartition (adjWeight G₀.toSimpleGraph) k ∧
    R.rep G₀ r.2.1 ∧
    r.2.2 + Φ G₀ r.2.1 ≤
      2 * min G₀.edges.card (n * k) * U_upd +
        (if k < n then 2 * B_v * (n ^ 2 / k) else 0) + Φ G₀ c₀)
    (hrestore st hInv).choose_spec)

end Alg3Master

end Papers.arxiv_2509_05157
