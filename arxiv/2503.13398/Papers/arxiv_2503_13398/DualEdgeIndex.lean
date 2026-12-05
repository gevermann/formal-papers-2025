module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Lou De Carufel, Anil Maheshwari, Saeed
   Odak, Bodhayan Roy, Michiel Smid, Marc Vicuna, "Deciding if a DAG is Interesting is Hard",
   arXiv:2503.13398 (v1), https://arxiv.org/abs/2503.13398v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_13398.KIPHardness
public import Papers.arxiv_2503_13398.PolyTimeCubic

/-!
# Flat Edge-Pair Indexing and Incidence Ranks for Dual Set-Cover

Provides flat pair indexing (`idx = u * G.1 + v`) over `SimpleGraph.encodeFinGraph G` and
characterizes `firstSet`, `secondSet`, `elemSlot`, and `IsCubicFinGraph` on `graphToDualSetCover G`
in terms of prefix-filter counts (`edgeRankBefore`, `incidentRankBefore`) for Section 3 (`thm:kip`)
of De Carufel, Maheshwari, Odak, Roy, Smid, and Vicuna (`arXiv:2503.13398v1`, "Deciding if a DAG is
Interesting is Hard").

## Main declarations

- `Papers.arxiv_2503_13398.isGraphEdgeIdx`
- `Papers.arxiv_2503_13398.edgeRankBefore`
- `Papers.arxiv_2503_13398.incidentRankBefore`
- `Papers.arxiv_2503_13398.graphEdgeList_length_eq`
- `Papers.arxiv_2503_13398.dualConnector_eq_iff`
- `Papers.arxiv_2503_13398.isCubicFinGraph_eq_forall_count`

## Source correspondence

- `main.tex` (Section 3, line 432 and lines 469–496).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_13398

open Computability

private lemma graphEdgeList_def (G : SimpleGraph.FinGraph) :
    graphEdgeList G =
      (by
        classical
        exact (List.finRange G.1).flatMap fun u ↦
          (List.finRange G.1).filterMap fun v ↦
            if u < v ∧ G.2.Adj u v then some (u, v) else none) := rfl

private lemma sortedSetElems_def (H : SetCoverInstance) (j : Fin H.numSets) :
    sortedSetElems H j = (H.sets j).sort (· ≤ ·) := rfl

private lemma coveringSetsList_def (H : SetCoverInstance) (x : Fin H.numElems) :
    coveringSetsList H x =
      (Finset.univ.filter fun j : Fin H.numSets ↦ x ∈ H.sets j).sort (· ≤ ·) := rfl

private lemma isCubicFinGraph_def (G : SimpleGraph.FinGraph) :
    IsCubicFinGraph G =
      (by
        classical
        exact ∀ v : Fin G.1, G.2.degree v = 3) := rfl

/-- Whether flat pair index `idx = u * G.1 + v` (`0 ≤ idx < G.1 * G.1`) encodes an undirected
edge `{u, v}` with `u < v` in `G`. -/
noncomputable def isGraphEdgeIdx (G : SimpleGraph.FinGraph) (idx : ℕ) : Bool :=
  let N := G.1
  decide (idx < N * N) && decide (idx / N < idx % N) &&
    (SimpleGraph.encodeFinGraph G).getD idx false

/-- Definitional unfolding of `isGraphEdgeIdx`. -/
lemma isGraphEdgeIdx_def (G : SimpleGraph.FinGraph) (idx : ℕ) :
    isGraphEdgeIdx G idx =
      (decide (idx < G.1 * G.1) && decide (idx / G.1 < idx % G.1) &&
        (SimpleGraph.encodeFinGraph G).getD idx false) := rfl

/-- Number of edges in `G` strictly preceding flat index `idx`. -/
noncomputable def edgeRankBefore (G : SimpleGraph.FinGraph) (idx : ℕ) : ℕ :=
  ((List.range idx).filter (isGraphEdgeIdx G)).length

/-- Number of edges in `G` incident to vertex `j` strictly preceding flat index `idx`. -/
noncomputable def incidentRankBefore (G : SimpleGraph.FinGraph) (j idx : ℕ) : ℕ :=
  ((List.range idx).filter fun p ↦
    isGraphEdgeIdx G p && (decide (p / G.1 = j) || decide (p % G.1 = j))).length

private def allPairsFin (N : ℕ) : List (Fin N × Fin N) :=
  (List.finRange N).flatMap fun u ↦ (List.finRange N).map fun v ↦ (u, v)

private lemma allPairsFin_length (N : ℕ) : (allPairsFin N).length = N * N := by
  simp [allPairsFin, List.length_flatMap]

private lemma allPairsFin_getElem (N idx : ℕ) (hidx : idx < N * N) :
    (allPairsFin N)[idx]'(by rw [allPairsFin_length]; exact hidx) =
      (⟨idx / N, Nat.div_lt_of_lt_mul (Nat.mul_comm N N ▸ hidx)⟩,
       ⟨idx % N, Nat.mod_lt idx (Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hidx))⟩) := by
  have hlen : ∀ u : Fin N, ((List.finRange N).map fun v ↦ (u, v)).length = N := fun _ ↦ by simp
  have haux : ∀ (L : List (Fin N)) (k : ℕ) (hk : k < L.length) (r : ℕ) (hr : r < N),
      (L.flatMap fun u ↦ (List.finRange N).map fun v ↦ (u, v))[k * N + r]'(by
        rw [List.length_flatMap, List.map_congr_left (fun u _ ↦ hlen u), List.map_const',
          List.sum_replicate, smul_eq_mul]; nlinarith) =
      (L[k]'hk, ⟨r, hr⟩) := by
    intro L
    induction L with
    | nil => intro _ hk; cases hk
    | cons a as ih =>
      intro k hk r hr
      cases k with
      | zero =>
        simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
        rw [List.getElem_append_left (by rw [hlen]; exact hr)]
        simp
      | succ k =>
        simp only [List.flatMap_cons, List.getElem_cons_succ]
        rw [List.getElem_append_right (by rw [hlen]; nlinarith)]
        have hsub : (k + 1) * N + r - N = k * N + r := by rw [Nat.add_one_mul]; omega
        simp only [hlen, hsub]
        exact ih k (Nat.lt_of_succ_lt_succ hk) r hr
  have hN : 0 < N := Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hidx)
  have hdiv : idx / N < (List.finRange N).length := by
    rw [List.length_finRange]; exact Nat.div_lt_of_lt_mul (Nat.mul_comm N N ▸ hidx)
  have hmod : idx % N < N := Nat.mod_lt idx hN
  have hsplit : (idx / N) * N + idx % N = idx := by
    rw [Nat.mul_comm]; exact Nat.div_add_mod idx N
  have h0 := haux (List.finRange N) (idx / N) hdiv (idx % N) hmod
  have h1 : (allPairsFin N)[idx]'(by rw [allPairsFin_length]; exact hidx) =
      ((List.finRange N)[idx / N]'hdiv, ⟨idx % N, hmod⟩) := by
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem]
    conv_lhs => rw [← hsplit]
    rw [← h0]
    dsimp only [allPairsFin]
    exact List.getElem?_eq_getElem _
  rw [h1]
  ext <;> simp

private lemma graphEdgeList_eq_filter_allPairs (G : SimpleGraph.FinGraph) :
    graphEdgeList G =
      (allPairsFin G.1).filter fun p ↦
        let _ := Classical.decRel G.2.Adj
        decide (p.1 < p.2 ∧ G.2.Adj p.1 p.2) := by
  classical
  rw [graphEdgeList_def]; dsimp only [allPairsFin]
  rw [List.filter_flatMap]
  refine List.flatMap_congr fun u _ ↦ ?_
  induction (List.finRange G.1) with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.filterMap_cons, List.map_cons, List.filter_cons]
    by_cases h : u < v ∧ G.2.Adj u v <;> simp [h, ih]

/-- Length of a filtered list expressed via `List.range L.length`. -/
lemma filter_length_range_eq_of_getElem {α : Type*} (L : List α) (P : α → Bool) (Q : ℕ → Bool)
    (hPQ : ∀ k (hk : k < L.length), P (L[k]'hk) = Q k) :
    (L.filter P).length = ((List.range L.length).filter Q).length := by
  induction L using List.reverseRecOn with
  | nil => simp
  | append_singleton xs x ih =>
    rw [List.length_append, List.length_singleton, List.filter_append, List.range_succ,
      List.filter_append]
    simp only [List.length_append, List.filter_cons, List.filter_nil]
    have hlast := hPQ xs.length (by simp)
    simp only [List.getElem_append_right (le_refl xs.length), Nat.sub_self,
      List.getElem_singleton] at hlast
    rw [ih fun k hk ↦ by
      have h := hPQ k (by simp; omega)
      rwa [List.getElem_append_left hk] at h, hlast]
    cases Q xs.length <;> simp

private lemma filter_getElem?_range_eq' {α : Type*} (L : List α) (P : α → Bool) (Q : ℕ → Bool)
    (hPQ : ∀ k (hk : k < L.length), P (L[k]'hk) = Q k) (r : ℕ) :
    (L.filter P)[r]? = (((List.range L.length).filter Q)[r]?).bind fun s ↦ L[s]? := by
  induction L using List.reverseRecOn generalizing r with
  | nil => simp
  | append_singleton xs x ih =>
    rw [List.length_append, List.length_singleton, List.filter_append, List.range_succ,
      List.filter_append]
    have hlast := hPQ xs.length (by simp)
    simp only [List.getElem_append_right (le_refl xs.length), Nat.sub_self,
      List.getElem_singleton] at hlast
    have ih' := ih (fun k hk ↦ by
      have h := hPQ k (by simp; omega)
      rwa [List.getElem_append_left hk] at h) r
    have hlen_eq : (xs.filter P).length = ((List.range xs.length).filter Q).length :=
      filter_length_range_eq_of_getElem xs P Q fun k hk ↦ by
        have h := hPQ k (by simp; omega)
        rwa [List.getElem_append_left hk] at h
    by_cases hr : r < (xs.filter P).length
    · have hr' : r < ((List.range xs.length).filter Q).length := hlen_eq ▸ hr
      rw [List.getElem?_append_left hr, List.getElem?_append_left hr', ih']
      cases hq : ((List.range xs.length).filter Q)[r]? with
      | none => rfl
      | some s =>
        have hs_mem : s ∈ List.range xs.length :=
          (List.mem_filter.mp (List.mem_of_getElem? hq)).1
        have hs_lt : s < xs.length := List.mem_range.mp hs_mem
        simp [List.getElem?_eq_getElem hs_lt,
          List.getElem?_eq_getElem (by simp; omega : s < (xs ++ [x]).length),
          List.getElem_append_left hs_lt]
    · rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega), hlen_eq]
      simp only [List.filter_cons, List.filter_nil, hlast]
      cases Q xs.length with
      | false => simp
      | true =>
        simp only [↓reduceIte]
        cases hsub : r - ((List.range xs.length).filter Q).length <;> simp

private lemma filter_range_getElem?_eq_iff' {Q : ℕ → Bool} {B r s : ℕ}
    (hs : s < B) (hQs : Q s = true) :
    ((List.range B).filter Q)[r]? = some s ↔ ((List.range s).filter Q).length = r := by
  induction B with
  | zero => omega
  | succ B ih =>
    rw [List.range_succ, List.filter_append]
    by_cases hlt : s < B
    · have hnot : some s ∉ ((List.filter Q [B]).map some) := by
        simp only [List.filter_cons, List.filter_nil]
        split_ifs <;> simp; omega
      by_cases hr : r < ((List.range B).filter Q).length
      · rw [List.getElem?_append_left hr, ih hlt]
      · rw [List.getElem?_append_right (by omega)]
        have hnone : ((List.range B).filter Q)[r]? = none := List.getElem?_eq_none (by omega)
        have hne_len : ((List.range s).filter Q).length ≠ r := fun heq ↦ by
          rw [← ih hlt, hnone] at heq; cases heq
        constructor
        · intro h
          exfalso
          apply hnot
          rw [List.mem_map]
          have hmem := List.mem_of_getElem? h
          exact ⟨s, hmem, rfl⟩
        · intro hr_eq
          exact absurd hr_eq hne_len
    · have hseq : s = B := by omega
      subst hseq
      simp only [List.filter_cons_of_pos hQs, List.filter_nil]
      by_cases hr : r < ((List.range s).filter Q).length
      · rw [List.getElem?_append_left hr]
        constructor
        · intro h
          have hmem := List.mem_of_getElem? h
          have hlt' := List.mem_range.mp (List.mem_filter.mp hmem).1
          omega
        · intro hr_eq; omega
      · rw [List.getElem?_append_right (by omega)]
        cases hsub : r - ((List.range s).filter Q).length with
        | zero =>
          simp only [List.getElem?_cons_zero, true_iff]
          omega
        | succ d =>
          simp only [List.getElem?_cons_succ, List.getElem?_nil, reduceCtorEq, false_iff]
          omega

private lemma isGraphEdgeIdx_eq (G : SimpleGraph.FinGraph) (idx : ℕ) (hidx : idx < G.1 * G.1) :
    isGraphEdgeIdx G idx =
      let _ := Classical.decRel G.2.Adj
      decide (((allPairsFin G.1)[idx]'(by rw [allPairsFin_length]; exact hidx)).1 <
        ((allPairsFin G.1)[idx]'(by rw [allPairsFin_length]; exact hidx)).2 ∧
        G.2.Adj ((allPairsFin G.1)[idx]'(by rw [allPairsFin_length]; exact hidx)).1
          ((allPairsFin G.1)[idx]'(by rw [allPairsFin_length]; exact hidx)).2) := by
  classical
  dsimp only [isGraphEdgeIdx]
  have hgetD := encodeFinGraph_getD_eq G
    ⟨idx / G.1, Nat.div_lt_of_lt_mul (Nat.mul_comm G.1 G.1 ▸ hidx)⟩
    ⟨idx % G.1, Nat.mod_lt idx (Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hidx))⟩
  dsimp only at hgetD
  rw [Nat.mul_comm, Nat.div_add_mod] at hgetD
  rw [hgetD, allPairsFin_getElem G.1 idx hidx]
  simp [hidx, Fin.lt_def]

/-- Edge count `(graphEdgeList G).length` expressed as a filtered `List.range (G.1 * G.1)` count. -/
lemma graphEdgeList_length_eq (G : SimpleGraph.FinGraph) :
    (graphEdgeList G).length = ((List.range (G.1 * G.1)).filter (isGraphEdgeIdx G)).length := by
  classical
  rw [graphEdgeList_eq_filter_allPairs,
    filter_length_range_eq_of_getElem _ _ (isGraphEdgeIdx G) (fun k hk ↦ by
      rw [allPairsFin_length] at hk
      exact (isGraphEdgeIdx_eq G k hk).symm), allPairsFin_length]

private lemma filter_lt_eq_take_of_pairwise {α : Type*} [Preorder α]
    [DecidableRel (α := α) (· < ·)] :
    ∀ (L : List α), L.Pairwise (· < ·) → ∀ (p : ℕ) (hp : p < L.length),
      (L.filter fun x ↦ decide (x < L[p]'hp)) = L.take p
  | [], _, _, hp => by simp at hp
  | a :: as, hpw, 0, _ => by
    rw [List.pairwise_cons] at hpw
    rw [List.getElem_cons_zero, List.take_zero, List.filter_eq_nil_iff]
    intro x hx
    simp only [decide_eq_true_eq]
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact lt_irrefl _
    · exact fun hxa ↦ lt_asymm hxa (hpw.1 x hmem)
  | a :: as, hpw, p + 1, hp => by
    rw [List.pairwise_cons] at hpw
    have hp' : p < as.length := Nat.lt_of_succ_lt_succ hp
    have hlt : a < as[p]'hp' := hpw.1 _ (List.getElem_mem hp')
    simp only [List.getElem_cons_succ, List.filter_cons, decide_eq_true hlt, ↓reduceIte,
      List.take_succ_cons]
    rw [filter_lt_eq_take_of_pairwise as hpw.2 p hp']

private lemma filter_range_and_lt {m n : ℕ} (hmn : m ≤ n) (P : ℕ → Bool) :
    ((List.range n).filter fun k ↦ P k && decide (k < m)) =
      (List.range m).filter P := by
  induction n with
  | zero =>
    have hm0 : m = 0 := by omega
    subst hm0; simp
  | succ n ih =>
    rcases eq_or_lt_of_le hmn with rfl | hlt
    · refine List.filter_congr fun k hk ↦ ?_
      simp [List.mem_range.mp hk]
    · rw [List.range_succ, List.filter_append, ih (Nat.le_of_lt_succ hlt)]
      have hnot : ¬ (n < m) := by omega
      simp [hnot]

private lemma take_filter_range {idx B : ℕ} (hle : idx ≤ B) (Q : ℕ → Bool) :
    ((List.range B).filter Q).take (((List.range idx).filter Q).length) =
      (List.range idx).filter Q := by
  induction B with
  | zero =>
    have hi0 : idx = 0 := by omega
    subst hi0; simp
  | succ B ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact List.take_length
    · have ih' := ih (Nat.le_of_lt_succ hlt)
      have hlen : ((List.range idx).filter Q).length ≤ ((List.range B).filter Q).length := by
        have h := congrArg List.length ih'
        rw [List.length_take] at h
        omega
      rw [List.range_succ, List.filter_append, List.take_append_of_le_length hlen, ih']

private lemma elemSlot_eq_incidentRankBefore {G : SimpleGraph.FinGraph} (hG : IsCubicFinGraph G)
    (e : Fin (graphEdgeList G).length) (j : Fin G.1)
    (hj_inc : ((graphEdgeList G)[e.1]'e.2).1 = j ∨ ((graphEdgeList G)[e.1]'e.2).2 = j)
    {idx : ℕ} (hidx_lt : idx < G.1 * G.1)
    (hrank_e : edgeRankBefore G idx = e.1) :
    (elemSlot (graphToDualSetCover G) j e).1 = incidentRankBefore G j.1 idx := by
  let H := graphToDualSetCover G
  let jH : Fin H.numSets := j
  let eH : Fin H.numElems := e
  change (elemSlot H jH eH).1 = incidentRankBefore G j.1 idx
  have hQ : ∀ k (hk : k < (allPairsFin G.1).length),
      (let _ := Classical.decRel G.2.Adj
       decide (((allPairsFin G.1)[k]'hk).1 < ((allPairsFin G.1)[k]'hk).2 ∧
         G.2.Adj ((allPairsFin G.1)[k]'hk).1 ((allPairsFin G.1)[k]'hk).2)) =
        isGraphEdgeIdx G k := by
    intro k hk; rw [allPairsFin_length] at hk; exact (isGraphEdgeIdx_eq G k hk).symm
  have hcard3 : (H.sets jH).card = 3 := dualVertexEdgeSet_card_eq_three hG j
  have hlen3 : (sortedSetElems H jH).length = 3 := sortedSetElems_length_eq_three hcard3
  have he_mem_set : eH ∈ H.sets jH := (mem_dualVertexEdgeSet_iff j e).mpr hj_inc
  have he_mem_L : eH ∈ sortedSetElems H jH :=
    (Finset.mem_sort (r := (· ≤ ·))).mpr he_mem_set
  obtain ⟨p, hp_lt, hp_get⟩ := List.mem_iff_getElem.mp he_mem_L
  have hp_lt3 : p < 3 := by omega
  have hp_slot : (elemSlot H jH eH).1 = p := by
    have hp012 : p = 0 ∨ p = 1 ∨ p = 2 := by omega
    rcases hp012 with rfl | rfl | rfl
    · rw [← hp_get, elemSlot_getElem0 hcard3]; rfl
    · rw [← hp_get, elemSlot_getElem1 hcard3]; rfl
    · rw [← hp_get, elemSlot_getElem2 hcard3]; rfl
  have hsort_lt : (sortedSetElems H jH).Pairwise (· < ·) := by
    have hle : (sortedSetElems H jH).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    have hnd : (sortedSetElems H jH).Nodup := Finset.sort_nodup _ _
    exact (hle.and hnd).imp fun {a b} ⟨hab, hne⟩ ↦ lt_of_le_of_ne hab hne
  have hfilt_L : ((sortedSetElems H jH).filter fun x ↦ decide (x < eH)).length = p := by
    rw [← hp_get, filter_lt_eq_take_of_pairwise _ hsort_lt p hp_lt, List.length_take,
      Nat.min_eq_left (by omega)]
  have hfin_eq : ((sortedSetElems H jH).filter fun x ↦ decide (x < eH)).length =
      ((List.finRange (graphEdgeList G).length).filter fun x ↦
        decide (x ∈ dualVertexEdgeSet G j) && decide (x < e)).length := by
    change ((sortedSetElems H jH).filter fun x ↦ decide (x < eH)).length =
      ((List.finRange H.numElems).filter fun x : Fin H.numElems ↦
        decide (x ∈ H.sets jH) && decide (x < eH)).length
    have hnd1 : ((sortedSetElems H jH).filter fun x ↦ decide (x < eH)).Nodup :=
      (Finset.sort_nodup _ _).filter _
    have hnd2 : ((List.finRange H.numElems).filter fun x : Fin H.numElems ↦
        decide (x ∈ H.sets jH) && decide (x < eH)).Nodup :=
      (List.nodup_finRange _).filter _
    rw [← List.toFinset_card_of_nodup hnd1, ← List.toFinset_card_of_nodup hnd2]
    congr 1; ext x
    simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
      Bool.and_eq_true, decide_eq_true_eq]
    rw [sortedSetElems_def, Finset.mem_sort]
  have hrange_e : ((List.finRange (graphEdgeList G).length).filter fun x ↦
      decide (x ∈ dualVertexEdgeSet G j) && decide (x < e)).length =
      ((List.range e.1).filter fun k ↦
        if hk : k < (graphEdgeList G).length then
          decide (((graphEdgeList G)[k]'hk).1 = j ∨ ((graphEdgeList G)[k]'hk).2 = j)
        else false).length := by
    let P_inc : ℕ → Bool := fun k ↦
      if hk : k < (graphEdgeList G).length then
        decide (((graphEdgeList G)[k]'hk).1 = j ∨ ((graphEdgeList G)[k]'hk).2 = j)
      else false
    rw [filter_length_range_eq_of_getElem (List.finRange (graphEdgeList G).length) _
      (fun k ↦ P_inc k && decide (k < e.1)) (fun k hk ↦ by
        rw [List.length_finRange] at hk
        simp [P_inc, hk, mem_dualVertexEdgeSet_iff, Fin.lt_def]),
      List.length_finRange, filter_range_and_lt (Nat.le_of_lt e.2) P_inc]
  have hsub_list : ((List.range (G.1 * G.1)).filter (isGraphEdgeIdx G)).take e.1 =
      (List.range idx).filter (isGraphEdgeIdx G) := by
    rw [← hrank_e]
    exact take_filter_range (Nat.le_of_lt hidx_lt) (isGraphEdgeIdx G)
  dsimp only [incidentRankBefore]
  have hfilt_twice : ((List.range idx).filter fun p ↦
      isGraphEdgeIdx G p && (decide (p / G.1 = j.1) || decide (p % G.1 = j.1))).length =
      (((List.range idx).filter (isGraphEdgeIdx G)).filter
        fun p ↦ decide (p / G.1 = j.1) || decide (p % G.1 = j.1)).length := by
    congr 1; rw [List.filter_filter]; exact List.filter_congr fun p _ ↦ by simp [Bool.and_comm]
  rw [hfilt_twice, ← hsub_list]
  have he_le : e.1 ≤ ((List.range (G.1 * G.1)).filter (isGraphEdgeIdx G)).length := by
    rw [← graphEdgeList_length_eq]; exact Nat.le_of_lt e.2
  have hfm : ∀ (M : List ℕ) (m : ℕ) (hm : m ≤ M.length),
      ((List.range m).filterMap fun i ↦ M[i]?) = M.take m := by
    intro M m hm
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [List.range_succ, List.filterMap_append, ihm (Nat.le_of_succ_le hm),
        List.take_add_one]
      simp [List.getElem?_eq_getElem (Nat.lt_of_succ_le hm)]
  have htake_eq : ((List.range (G.1 * G.1)).filter (isGraphEdgeIdx G)).take e.1 =
      (List.range e.1).filterMap fun k ↦
        ((List.range (G.1 * G.1)).filter (isGraphEdgeIdx G))[k]? :=
    (hfm ((List.range (G.1 * G.1)).filter (isGraphEdgeIdx G)) e.1 he_le).symm
  rw [htake_eq, List.filter_filterMap]
  have hfm_len : ∀ (m : ℕ) (hm : m ≤ (graphEdgeList G).length),
      ((List.range m).filterMap fun k ↦
        Option.filter (fun p ↦ decide (p / G.1 = j.1) || decide (p % G.1 = j.1))
          (((List.range (G.1 * G.1)).filter (isGraphEdgeIdx G))[k]?)).length =
      ((List.range m).filter fun k ↦
        if hk : k < (graphEdgeList G).length then
          decide (((graphEdgeList G)[k]'hk).1 = j ∨ ((graphEdgeList G)[k]'hk).2 = j)
        else false).length := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ihm =>
      rw [List.range_succ, List.filterMap_append, List.filter_append,
        List.length_append, List.length_append, ihm (Nat.le_of_succ_le hm)]
      congr 1
      have hm_lt : m < (graphEdgeList G).length := hm
      have hm_lt' : m < ((List.range (G.1 * G.1)).filter (isGraphEdgeIdx G)).length := by
        rwa [← graphEdgeList_length_eq]
      have hget_m : some ((graphEdgeList G)[m]'hm_lt) =
          (((List.range (G.1 * G.1)).filter (isGraphEdgeIdx G))[m]?).bind
            fun idx' ↦ (allPairsFin G.1)[idx']? := by
        have h1 : some ((graphEdgeList G)[m]'hm_lt) = (graphEdgeList G)[m]? := by
          rw [List.getElem?_eq_getElem hm_lt]
        have h2 : (graphEdgeList G)[m]? =
            (((List.range (G.1 * G.1)).filter (isGraphEdgeIdx G))[m]?).bind
              fun idx' ↦ (allPairsFin G.1)[idx']? := by
          rw [congrArg (fun L ↦ L[m]?) (graphEdgeList_eq_filter_allPairs G),
            filter_getElem?_range_eq' _ _ _ hQ m, allPairsFin_length]
        exact h1.trans h2
      simp only [List.filterMap_cons, List.filterMap_nil,
        List.filter_cons, List.filter_nil, hm_lt, ↓reduceDIte]
      rw [List.getElem?_eq_getElem hm_lt'] at hget_m ⊢
      simp only [Option.bind_some] at hget_m
      set idx' := ((List.range (G.1 * G.1)).filter (isGraphEdgeIdx G))[m]'hm_lt'
      have hidx'_lt : idx' < G.1 * G.1 :=
        List.mem_range.mp (List.mem_filter.mp (List.getElem_mem hm_lt')).1
      rw [List.getElem?_eq_getElem (by rw [allPairsFin_length]; exact hidx'_lt),
        Option.some.injEq] at hget_m
      have hm_eq : (graphEdgeList G)[m]'hm_lt =
          (⟨idx' / G.1, Nat.div_lt_of_lt_mul (Nat.mul_comm G.1 G.1 ▸ hidx'_lt)⟩,
           ⟨idx' % G.1,
             Nat.mod_lt idx' (Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hidx'_lt))⟩) := by
        rw [hget_m, allPairsFin_getElem G.1 idx' hidx'_lt]
      have hbool_eq : (decide (idx' / G.1 = j.1) || decide (idx' % G.1 = j.1)) =
          decide (((graphEdgeList G)[m]'hm_lt).1 = j ∨
            ((graphEdgeList G)[m]'hm_lt).2 = j) := by
        rw [hm_eq]; simp [Fin.ext_iff]
      simp only [Option.filter_some, hbool_eq]
      cases decide (((graphEdgeList G)[m]'hm_lt).1 = j ∨
        ((graphEdgeList G)[m]'hm_lt).2 = j) <;> simp
  rw [hfm_len e.1 (Nat.le_of_lt e.2), ← hrange_e, ← hfin_eq, hfilt_L, hp_slot]

/-- Characterization of the element-to-set connector in `graphToDualSetCover G` via flat edge
pair indices `idx < G.1 * G.1` for cubic graphs `G`. -/
theorem dualConnector_eq_iff {G : SimpleGraph.FinGraph} (hG : IsCubicFinGraph G)
    (e : Fin (graphEdgeList G).length) (j : Fin G.1) (s' : Fin 4) :
    ((some j = firstSet (graphToDualSetCover G) e ∨ some j = secondSet (graphToDualSetCover G) e) ∧
      s' = (elemSlot (graphToDualSetCover G) j e).castSucc) ↔
    ∃ idx < G.1 * G.1, isGraphEdgeIdx G idx = true ∧
      edgeRankBefore G idx = e.1 ∧
      (idx / G.1 = j.1 ∨ idx % G.1 = j.1) ∧
      incidentRankBefore G j.1 idx = s'.1 := by
  let H := graphToDualSetCover G
  let jH : Fin H.numSets := j
  let eH : Fin H.numElems := e
  change ((some jH = firstSet H eH ∨ some jH = secondSet H eH) ∧
      s' = (elemSlot H jH eH).castSucc) ↔ _
  have hQ : ∀ k (hk : k < (allPairsFin G.1).length),
      (let _ := Classical.decRel G.2.Adj
       decide (((allPairsFin G.1)[k]'hk).1 < ((allPairsFin G.1)[k]'hk).2 ∧
         G.2.Adj ((allPairsFin G.1)[k]'hk).1 ((allPairsFin G.1)[k]'hk).2)) =
        isGraphEdgeIdx G k := by
    intro k hk; rw [allPairsFin_length] at hk; exact (isGraphEdgeIdx_eq G k hk).symm
  let r := e.1
  have hr_lt : r < (graphEdgeList G).length := e.2
  have hget : some ((graphEdgeList G)[r]'hr_lt) =
      (((List.range (G.1 * G.1)).filter (isGraphEdgeIdx G))[r]?).bind
        fun idx ↦ (allPairsFin G.1)[idx]? := by
    have h1 : some ((graphEdgeList G)[r]'hr_lt) = (graphEdgeList G)[r]? := by
      rw [List.getElem?_eq_getElem hr_lt]
    have h2 : (graphEdgeList G)[r]? =
        (((List.range (G.1 * G.1)).filter (isGraphEdgeIdx G))[r]?).bind
          fun idx ↦ (allPairsFin G.1)[idx]? := by
      rw [congrArg (fun L ↦ L[r]?) (graphEdgeList_eq_filter_allPairs G),
        filter_getElem?_range_eq' _ _ _ hQ r, allPairsFin_length]
    exact h1.trans h2
  have hmem_e := mem_graphEdgeList_iff.mp (List.getElem_mem e.2)
  set edge := (graphEdgeList G)[e.1]'e.2
  let v₁ : Fin H.numSets := edge.1
  let v₂ : Fin H.numSets := edge.2
  have hcov : coveringSetsList H eH = [v₁, v₂] := by
    have hpair : ∀ v : Fin H.numSets,
        v ∈ coveringSetsList H eH ↔ v = v₁ ∨ v = v₂ := by
      intro v
      rw [coveringSetsList_def, Finset.mem_sort, Finset.mem_filter]
      change (v ∈ Finset.univ ∧ e ∈ dualVertexEdgeSet G v) ↔ v = v₁ ∨ v = v₂
      rw [and_iff_right (Finset.mem_univ v), mem_dualVertexEdgeSet_iff v e]
      exact or_congr eq_comm eq_comm
    have hnd : (coveringSetsList H eH).Nodup := Finset.sort_nodup _ _
    have hsort : (coveringSetsList H eH).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
    have hlen2 : (coveringSetsList H eH).length = 2 := by
      rw [← List.toFinset_card_of_nodup hnd]
      have hv12 : v₁ ≠ v₂ := Fin.ne_of_lt hmem_e.1
      have hset : (coveringSetsList H eH).toFinset = ({v₁, v₂} : Finset (Fin H.numSets)) := by
        ext v; simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_singleton]
        exact hpair v
      rw [hset, Finset.card_pair hv12]
    match hL : coveringSetsList H eH with
    | [] => rw [hL] at hlen2; simp at hlen2
    | [a] => rw [hL] at hlen2; simp at hlen2
    | a :: b :: c :: rest => rw [hL] at hlen2; simp at hlen2
    | [a, b] =>
      have ha : a = v₁ ∨ a = v₂ := (hpair a).mp (by simp [hL])
      have hb : b = v₁ ∨ b = v₂ := (hpair b).mp (by simp [hL])
      have hab : a ≠ b := by
        rw [hL, List.nodup_cons, List.mem_singleton] at hnd; exact hnd.1
      have hle_ab : a ≤ b := by
        rw [hL, List.pairwise_cons] at hsort; exact hsort.1 b (List.mem_singleton.mpr rfl)
      have hlt_ab : a < b := lt_of_le_of_ne hle_ab hab
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · rfl
      · exact absurd hlt_ab (not_lt_of_gt hmem_e.1)
      · exact absurd rfl hab
  have hsets_iff : (some jH = firstSet H eH ∨ some jH = secondSet H eH) ↔
      (edge.1 = j ∨ edge.2 = j) := by
    rw [firstSet_def, secondSet_def, hcov]
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr h2.symm),
      fun h ↦ h.elim (fun h1 ↦ Or.inl h1.symm) (fun h2 ↦ Or.inr h2.symm)⟩
  constructor
  · rintro ⟨hj_cov, hs'_eq⟩
    have hj_inc : edge.1 = j ∨ edge.2 = j := hsets_iff.mp hj_cov
    cases hq : ((List.range (G.1 * G.1)).filter (isGraphEdgeIdx G))[r]? with
    | none => rw [hq] at hget; simp at hget
    | some idx =>
      rw [hq, Option.bind_some] at hget
      have hidx_mem := List.mem_of_getElem? hq
      have hidx_lt : idx < G.1 * G.1 := List.mem_range.mp (List.mem_filter.mp hidx_mem).1
      have hQidx : isGraphEdgeIdx G idx = true := (List.mem_filter.mp hidx_mem).2
      rw [List.getElem?_eq_getElem (by rw [allPairsFin_length]; exact hidx_lt),
        Option.some.injEq] at hget
      have hedge_eq : edge =
          (⟨idx / G.1, Nat.div_lt_of_lt_mul (Nat.mul_comm G.1 G.1 ▸ hidx_lt)⟩,
           ⟨idx % G.1,
             Nat.mod_lt idx (Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hidx_lt))⟩) := by
        rw [hget, allPairsFin_getElem G.1 idx hidx_lt]
      have hrank_e : edgeRankBefore G idx = e.1 :=
        (filter_range_getElem?_eq_iff' hidx_lt hQidx).mp hq
      refine ⟨idx, hidx_lt, hQidx, hrank_e, ?_, ?_⟩
      · rcases hj_inc with h1 | h2
        · left
          have := congrArg (fun p : Fin G.1 × Fin G.1 ↦ p.1.1) hedge_eq
          simpa [h1] using this.symm
        · right
          have := congrArg (fun p : Fin G.1 × Fin G.1 ↦ p.2.1) hedge_eq
          simpa [h2] using this.symm
      · have hs'_val : s'.1 = (elemSlot (graphToDualSetCover G) j e).1 :=
          congrArg Fin.val hs'_eq
        rw [hs'_val, elemSlot_eq_incidentRankBefore hG e j hj_inc hidx_lt hrank_e]
  · rintro ⟨idx, hidx_lt, hQidx, hrank_e, hj_inc, hrank_s⟩
    have hq : ((List.range (G.1 * G.1)).filter (isGraphEdgeIdx G))[r]? = some idx :=
      (filter_range_getElem?_eq_iff' hidx_lt hQidx).mpr hrank_e
    rw [hq, Option.bind_some, List.getElem?_eq_getElem (by rw [allPairsFin_length]; exact hidx_lt),
      Option.some.injEq] at hget
    have hedge_eq : edge =
        (⟨idx / G.1, Nat.div_lt_of_lt_mul (Nat.mul_comm G.1 G.1 ▸ hidx_lt)⟩,
         ⟨idx % G.1,
           Nat.mod_lt idx (Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at hidx_lt))⟩) := by
      rw [hget, allPairsFin_getElem G.1 idx hidx_lt]
    have hj_inc' : edge.1 = j ∨ edge.2 = j := by
      rcases hj_inc with h1 | h2
      · left; ext; rw [hedge_eq]; exact h1
      · right; ext; rw [hedge_eq]; exact h2
    refine ⟨hsets_iff.mpr hj_inc', ?_⟩
    ext
    have hsl := elemSlot_eq_incidentRankBefore hG e j hj_inc' hidx_lt hrank_e
    change s'.1 = (elemSlot (graphToDualSetCover G) j e).1
    omega

/-- Classical decidability instance for `IsCubicFinGraph`. -/
noncomputable instance instDecidableIsCubicFinGraph (G : SimpleGraph.FinGraph) :
    Decidable (IsCubicFinGraph G) :=
  Classical.propDecidable _

/-- Decidable characterization of `IsCubicFinGraph G` over `SimpleGraph.encodeFinGraph G`. -/
theorem isCubicFinGraph_eq_forall_count (G : SimpleGraph.FinGraph) :
    decide (IsCubicFinGraph G) =
      (List.range G.1).all fun u ↦
        decide (((List.range G.1).filter fun v ↦
          (SimpleGraph.encodeFinGraph G).getD (u * G.1 + v) false).length = 3) := by
  classical
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq, List.all_eq_true, List.mem_range]
  rw [isCubicFinGraph_def]
  constructor
  · intro hreg u hu
    have hdeg : G.2.degree ⟨u, hu⟩ = 3 := hreg ⟨u, hu⟩
    have hnb : G.2.neighborFinset ⟨u, hu⟩ =
        Finset.univ.filter fun v : Fin G.1 ↦ G.2.Adj ⟨u, hu⟩ v := by
      ext v; simp
    have hcard : (Finset.univ.filter fun v : Fin G.1 ↦ G.2.Adj ⟨u, hu⟩ v).card =
        ((List.finRange G.1).filter fun v : Fin G.1 ↦ decide (G.2.Adj ⟨u, hu⟩ v)).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange G.1).filter _)]
      congr 1; ext v; simp
    rw [← hdeg, SimpleGraph.degree, hnb, hcard,
      filter_length_range_eq_of_getElem (List.finRange G.1) _ (fun v ↦
        (SimpleGraph.encodeFinGraph G).getD (u * G.1 + v) false) (fun v hv ↦ by
        have hv' : v < G.1 := by simpa using hv
        rw [encodeFinGraph_getD_eq G ⟨u, hu⟩ ⟨v, hv'⟩]
        simp)]
    rw [List.length_finRange]
  · intro hall ⟨u, hu⟩
    have hlen := hall u hu
    have hnb : G.2.neighborFinset ⟨u, hu⟩ =
        Finset.univ.filter fun v : Fin G.1 ↦ G.2.Adj ⟨u, hu⟩ v := by
      ext v; simp
    have hcard : (Finset.univ.filter fun v : Fin G.1 ↦ G.2.Adj ⟨u, hu⟩ v).card =
        ((List.finRange G.1).filter fun v : Fin G.1 ↦ decide (G.2.Adj ⟨u, hu⟩ v)).length := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_finRange G.1).filter _)]
      congr 1; ext v; simp
    rw [SimpleGraph.degree, hnb, hcard,
      filter_length_range_eq_of_getElem (List.finRange G.1) _ (fun v ↦
        (SimpleGraph.encodeFinGraph G).getD (u * G.1 + v) false) (fun v hv ↦ by
        have hv' : v < G.1 := by simpa using hv
        rw [encodeFinGraph_getD_eq G ⟨u, hu⟩ ⟨v, hv'⟩]
        simp)]
    rw [List.length_finRange]
    exact hlen

end Papers.arxiv_2503_13398
