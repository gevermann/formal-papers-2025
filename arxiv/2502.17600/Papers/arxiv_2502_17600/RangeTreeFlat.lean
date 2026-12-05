module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmad Biniaz, Prosenjit Bose, Chaeyoon
   Chung, Jean-Lou De Carufel, John Iacono, Anil Maheshwari, Saeed Odak, Michiel Smid, Csaba D.
   Tóth, "Closest Pair Queries in Vertical Slabs and Tight Bounds on the Number of Possible
   Answers", arXiv:2502.17600, https://arxiv.org/abs/2502.17600. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_17600.RangeTree

import Mathlib.Tactic.NormNum

/-!
# Append-Only Flat Serialization of Multi-Dimensional Range Trees (`arXiv:2502.17600`, Section 4)

This module flattens an `RTree d` into an append-only node/auxiliary buffer `FlatRR` (`FlatRRNode`,
`serializeRTree`) and proves exact size accounting (`nodes.length = nodeCount`,
`aux.length = auxWords`) and pointer correctness (`FlatMatches`, `serializeRTree_spec`) for the
Real-RAM orthogonal range reporting engine in `RangeReporting`.
-/

public section

namespace Papers.arxiv_2502_17600

/-- Flat 8-word node record for Real-RAM orthogonal range reporting. -/
structure FlatRRNode where
  /-- Coordinate axis indexed by this node. -/
  coord : ℕ
  /-- Minimum coordinate value in this node's subtree. -/
  mn : ℝ
  /-- Maximum coordinate value in this node's subtree. -/
  mx : ℝ
  /-- Number of children of this node. -/
  deg : ℕ
  /-- Starting offset of child indices in `FlatRR.aux`. -/
  chOff : ℕ
  /-- Whether this node lies at the final coordinate level. -/
  isLast : Bool
  /-- Point-list offset (final level) or associated-tree root index (earlier levels). -/
  aux1 : ℕ
  /-- Point-list length (final level) or `0` (earlier levels). -/
  aux2 : ℕ

/-- Flat append-only serialization buffer `(nodes, aux)`. -/
structure FlatRR where
  /-- Array of serialized range-tree nodes. -/
  nodes : List FlatRRNode
  /-- Auxiliary array storing child-index slices and leaf point-index slices. -/
  aux : List ℕ

/-- Append-only serializer for `RTree d` into `FlatRR`. -/
def serializeRTree {d : ℕ} : FlatRR → RTree d → FlatRR × ℕ
  | st, .node c mn mx pts ch none =>
    let r2 := serializeList st ch
    let st2 := r2.1
    let chIdxs := r2.2
    let chOff := st2.aux.length
    let st3 : FlatRR := ⟨st2.nodes, st2.aux ++ chIdxs⟩
    let ids := pts.map Prod.snd
    let st4 : FlatRR := ⟨st3.nodes, st3.aux ++ ids⟩
    let rootIdx := st4.nodes.length
    let nd : FlatRRNode := ⟨c, mn, mx, chIdxs.length, chOff, true, st3.aux.length, ids.length⟩
    (⟨st4.nodes ++ [nd], st4.aux⟩, rootIdx)
  | st, .node c mn mx _ ch (some ta) =>
    let r1 := serializeRTree st ta
    let r2 := serializeList r1.1 ch
    let st2 := r2.1
    let chIdxs := r2.2
    let chOff := st2.aux.length
    let st3 : FlatRR := ⟨st2.nodes, st2.aux ++ chIdxs⟩
    let rootIdx := st3.nodes.length
    let nd : FlatRRNode := ⟨c, mn, mx, chIdxs.length, chOff, false, r1.2, 0⟩
    (⟨st3.nodes ++ [nd], st3.aux⟩, rootIdx)
where
  serializeList (st : FlatRR) : List (RTree d) → FlatRR × List ℕ
    | [] => (st, [])
    | u :: rest =>
      let r1 := serializeRTree st u
      let r2 := serializeList r1.1 rest
      (r2.1, r1.2 :: r2.2)

/-- Semantic correspondence between a flat serialized buffer `fl` at node `idx` and `t : RTree d`.
-/
def FlatMatches {d : ℕ} (fl : FlatRR) : ℕ → RTree d → Prop
  | idx, .node c mn mx pts ch assoc? =>
    ∃ (hidx : idx < fl.nodes.length),
      let nd := fl.nodes[idx]'hidx
      nd.coord = c ∧ nd.mn = mn ∧ nd.mx = mx ∧ nd.deg = ch.length ∧
      ∃ (hch_le : nd.chOff + ch.length ≤ fl.aux.length),
        (∀ i (hi : i < ch.length),
          FlatMatches fl (fl.aux[nd.chOff + i]'(by omega)) (ch[i]'hi)) ∧
        match assoc? with
        | none =>
          nd.isLast = true ∧ nd.aux2 = pts.length ∧
          ∃ (haux_le : nd.aux1 + pts.length ≤ fl.aux.length),
            ∀ i (hi : i < pts.length),
              fl.aux[nd.aux1 + i]'(by omega) = (pts[i]'hi).2
        | some ta =>
          nd.isLast = false ∧ FlatMatches fl nd.aux1 ta
termination_by _ t => sizeOf t
decreasing_by
  · have := List.sizeOf_lt_of_mem (List.getElem_mem hi)
    simp only [RTree.node.sizeOf_spec]; omega
  · simp only [RTree.node.sizeOf_spec, Option.some.sizeOf_spec]; omega

theorem FlatMatches_node {d : ℕ} (fl : FlatRR) (idx c : ℕ) (mn mx : ℝ)
    (pts : List (Point d × ℕ)) (ch : List (RTree d)) (assoc? : Option (RTree d)) :
    FlatMatches fl idx (.node c mn mx pts ch assoc?) ↔
      ∃ (hidx : idx < fl.nodes.length),
        let nd := fl.nodes[idx]'hidx
        nd.coord = c ∧ nd.mn = mn ∧ nd.mx = mx ∧ nd.deg = ch.length ∧
        ∃ (hch_le : nd.chOff + ch.length ≤ fl.aux.length),
          (∀ i (hi : i < ch.length),
            FlatMatches fl (fl.aux[nd.chOff + i]'(by omega)) (ch[i]'hi)) ∧
          match assoc? with
          | none =>
            nd.isLast = true ∧ nd.aux2 = pts.length ∧
            ∃ (haux_le : nd.aux1 + pts.length ≤ fl.aux.length),
              ∀ i (hi : i < pts.length),
                fl.aux[nd.aux1 + i]'(by omega) = (pts[i]'hi).2
          | some ta =>
            nd.isLast = false ∧ FlatMatches fl nd.aux1 ta := by
  rw [FlatMatches.eq_def]
  exact Iff.rfl

/-- Monotonicity of `FlatMatches` under prefix extensions of `nodes` and `aux`. -/
theorem FlatMatches.mono {d : ℕ} {fl fl' : FlatRR}
    (hn : fl.nodes <+: fl'.nodes) (ha : fl.aux <+: fl'.aux) :
    ∀ {idx : ℕ} {t : RTree d}, FlatMatches fl idx t → FlatMatches fl' idx t := by
  intro idx t
  induction t using RTree.ind generalizing idx with
  | node c mn mx pts ch assoc? ihCh ihA =>
    intro hm
    rw [FlatMatches_node] at hm ⊢
    rcases hm with ⟨hidx, hco, hmn, hmx, hdeg, hch_le, hch_m, hassoc⟩
    have hidx' : idx < fl'.nodes.length := lt_of_lt_of_le hidx hn.length_le
    have hnd_eq : fl'.nodes[idx]'hidx' = fl.nodes[idx]'hidx := (hn.getElem hidx).symm
    have hch_le' : (fl'.nodes[idx]'hidx').chOff + ch.length ≤ fl'.aux.length := by
      rw [hnd_eq]; exact le_trans hch_le ha.length_le
    refine ⟨hidx', by rw [hnd_eq]; exact hco, by rw [hnd_eq]; exact hmn,
      by rw [hnd_eq]; exact hmx, by rw [hnd_eq]; exact hdeg, hch_le', ?_, ?_⟩
    · intro i hi
      have haux_lt : (fl.nodes[idx]'hidx).chOff + i < fl.aux.length := by omega
      have haux_lt' : (fl'.nodes[idx]'hidx').chOff + i < fl'.aux.length := by omega
      have haux_eq : fl'.aux[(fl'.nodes[idx]'hidx').chOff + i]'haux_lt' =
          fl.aux[(fl.nodes[idx]'hidx).chOff + i]'haux_lt := by
        simpa [hnd_eq] using (ha.getElem haux_lt).symm
      rw [haux_eq]
      exact ihCh (ch[i]'hi) (List.getElem_mem hi) (hch_m i hi)
    · cases assoc? with
      | none =>
        rcases hassoc with ⟨hlast, hlen, haux_le, hids⟩
        have haux_le' : (fl'.nodes[idx]'hidx').aux1 + pts.length ≤ fl'.aux.length := by
          rw [hnd_eq]; exact le_trans haux_le ha.length_le
        refine ⟨by rw [hnd_eq]; exact hlast, by rw [hnd_eq]; exact hlen, haux_le', fun i hi ↦ ?_⟩
        have hlt : (fl.nodes[idx]'hidx).aux1 + i < fl.aux.length := by omega
        have hlt' : (fl'.nodes[idx]'hidx').aux1 + i < fl'.aux.length := by omega
        have heq : fl'.aux[(fl'.nodes[idx]'hidx').aux1 + i]'hlt' =
            fl.aux[(fl.nodes[idx]'hidx).aux1 + i]'hlt := by
          simpa [hnd_eq] using (ha.getElem hlt).symm
        rw [heq]; exact hids i hi
      | some ta =>
        rcases hassoc with ⟨hlast, hta⟩
        exact ⟨by rw [hnd_eq]; exact hlast, by rw [hnd_eq]; exact ihA ta rfl hta⟩

/-- Combined correctness and exact size accounting of `serializeRTree`. -/
theorem serializeRTree_spec {d : ℕ} :
    ∀ (t : RTree d) (st : FlatRR),
      let res := serializeRTree st t
      st.nodes <+: res.1.nodes ∧
      st.aux <+: res.1.aux ∧
      res.1.nodes.length = st.nodes.length + t.nodeCount ∧
      res.1.aux.length = st.aux.length + t.auxWords ∧
      FlatMatches res.1 res.2 t := by
  intro t
  induction t using RTree.ind with
  | node c mn mx pts ch assoc? ihCh ihA =>
    intro st
    -- Helper for `serializeList`.
    have hlist : ∀ (L : List (RTree d)) (s0 : FlatRR),
        (∀ u ∈ L, ∀ s,
          let r := serializeRTree s u
          s.nodes <+: r.1.nodes ∧ s.aux <+: r.1.aux ∧
          r.1.nodes.length = s.nodes.length + u.nodeCount ∧
          r.1.aux.length = s.aux.length + u.auxWords ∧
          FlatMatches r.1 r.2 u) →
        let r := serializeRTree.serializeList s0 L
        s0.nodes <+: r.1.nodes ∧ s0.aux <+: r.1.aux ∧
        r.1.nodes.length = s0.nodes.length + (L.map RTree.nodeCount).sum ∧
        r.1.aux.length = s0.aux.length + (L.map RTree.auxWords).sum ∧
        ∃ (hlen : r.2.length = L.length),
          ∀ i (hi : i < L.length), FlatMatches r.1 (r.2[i]'(by omega)) (L[i]'hi) := by
      intro L
      induction L with
      | nil =>
        intro s0 _
        dsimp only [serializeRTree.serializeList]
        exact ⟨List.prefix_refl _, List.prefix_refl _, by simp, by simp, rfl,
          fun i hi ↦ by simp at hi⟩
      | cons u rest ihL =>
        intro s0 hL
        dsimp only [serializeRTree.serializeList]
        rcases hL u (by simp) s0 with ⟨hn1, ha1, hnl1, hal1, hm1⟩
        rcases ihL (serializeRTree s0 u).1 (fun v hv ↦ hL v (by simp [hv])) with
          ⟨hn2, ha2, hnl2, hal2, hlen2, hm2⟩
        refine ⟨hn1.trans hn2, ha1.trans ha2, ?_, ?_, by simp [hlen2], fun i hi ↦ ?_⟩
        · simp only [List.map_cons, List.sum_cons]; omega
        · simp only [List.map_cons, List.sum_cons]; omega
        · cases i with
          | zero => exact hm1.mono hn2 ha2
          | succ i' => exact hm2 i' (by simpa using hi)
    -- Split on `assoc?` upfront so `isLast`, `st1`, `assocIdx`, `p4` all reduce cleanly!
    cases assoc? with
    | none =>
      dsimp only [serializeRTree]
      rcases hlist ch st ihCh with ⟨hn2, ha2, hnl2, hal2, hch_len, hch_m⟩
      set r2 := serializeRTree.serializeList st ch
      set st2 := r2.1
      set chIdxs := r2.2
      set chOff := st2.aux.length
      set st3 : FlatRR := ⟨st2.nodes, st2.aux ++ chIdxs⟩
      set ids := pts.map Prod.snd
      set st4 : FlatRR := ⟨st3.nodes, st3.aux ++ ids⟩
      set rootIdx := st4.nodes.length
      set nd : FlatRRNode := ⟨c, mn, mx, chIdxs.length, chOff, true, st3.aux.length, ids.length⟩
      set st5 : FlatRR := ⟨st4.nodes ++ [nd], st4.aux⟩
      have ha_st2_st3 : st2.aux <+: st3.aux := List.prefix_append _ _
      have ha_st3_st4 : st3.aux <+: st4.aux := List.prefix_append _ _
      have hn_st2_st5 : st2.nodes <+: st5.nodes := List.prefix_append _ _
      have ha_st2_st5 : st2.aux <+: st5.aux := ha_st2_st3.trans ha_st3_st4
      have hnd_at : st5.nodes[rootIdx]'(by simp [st5, rootIdx]) = nd := by simp [st5, rootIdx]
      have hch_le5 : nd.chOff + ch.length ≤ st5.aux.length := by
        simp [st5, st4, st3, nd, chOff, hch_len]
      have hids_le5 : nd.aux1 + pts.length ≤ st5.aux.length := by
        simp [st5, st4, nd, ids]
      refine ⟨hn2.trans hn_st2_st5, ha2.trans ha_st2_st5, ?_, ?_, ?_⟩
      · rw [RTree.nodeCount_node]
        simp only [List.length_append, List.length_singleton]
        change st2.nodes.length = _ at hnl2
        omega
      · rw [RTree.auxWords_node]
        simp only [ids, List.length_append, List.length_map]
        change st2.aux.length = _ at hal2
        omega
      · rw [FlatMatches_node]
        refine ⟨by simp [st5, rootIdx], by rw [hnd_at], by rw [hnd_at], by rw [hnd_at],
          by rw [hnd_at]; exact hch_len, by rw [hnd_at]; exact hch_le5, ?_,
          by rw [hnd_at], by rw [hnd_at]; simp [nd, ids], by rw [hnd_at]; exact hids_le5, ?_⟩
        · intro i hi
          have hlt3 : chOff + i < st3.aux.length := by
            dsimp only [st3, chOff]; rw [List.length_append, hch_len]; omega
          have hget3 : st3.aux[chOff + i]'hlt3 = chIdxs[i]'(by omega) := by
            dsimp only [st3, chOff]; rw [List.getElem_append_right (by omega)]; simp
          have hget5 : st5.aux[(st5.nodes[rootIdx]'(by simp [st5, rootIdx])).chOff + i]'(by
              rw [hnd_at]; omega) = chIdxs[i]'(by omega) := by
            simpa [st5, hnd_at, nd, hget3] using (ha_st3_st4.getElem hlt3).symm
          rw [hget5]
          exact (hch_m i hi).mono hn_st2_st5 ha_st2_st5
        · intro i hi
          have hlt5 : (st5.nodes[rootIdx]'(by simp [st5, rootIdx])).aux1 + i < st5.aux.length := by
            rw [hnd_at]; omega
          have hget5 : st5.aux[(st5.nodes[rootIdx]'(by simp [st5, rootIdx])).aux1 + i]'hlt5 =
              (pts[i]'hi).2 := by
            simp only [st5, hnd_at, nd, st4]
            rw [List.getElem_append_right (by omega)]
            simp [ids]
          exact hget5
    | some ta =>
      dsimp only [serializeRTree]
      rcases ihA ta rfl st with ⟨hn1, ha1, hnl1, hal1, hta⟩
      set r1 := serializeRTree st ta
      set st1 := r1.1
      set assocIdx := r1.2
      rcases hlist ch st1 ihCh with ⟨hn2, ha2, hnl2, hal2, hch_len, hch_m⟩
      set r2 := serializeRTree.serializeList st1 ch
      set st2 := r2.1
      set chIdxs := r2.2
      set chOff := st2.aux.length
      set st3 : FlatRR := ⟨st2.nodes, st2.aux ++ chIdxs⟩
      set rootIdx := st3.nodes.length
      set nd : FlatRRNode := ⟨c, mn, mx, chIdxs.length, chOff, false, assocIdx, 0⟩
      set st5 : FlatRR := ⟨st3.nodes ++ [nd], st3.aux⟩
      have ha_st2_st5 : st2.aux <+: st5.aux := List.prefix_append _ _
      have hn_st2_st5 : st2.nodes <+: st5.nodes := List.prefix_append _ _
      have hnd_at : st5.nodes[rootIdx]'(by simp [st5, rootIdx]) = nd := by simp [st5, rootIdx]
      have hch_le5 : nd.chOff + ch.length ≤ st5.aux.length := by
        simp [st5, st3, nd, chOff, hch_len]
      refine ⟨(hn1.trans hn2).trans hn_st2_st5, (ha1.trans ha2).trans ha_st2_st5, ?_, ?_, ?_⟩
      · rw [RTree.nodeCount_node]
        simp only [List.length_append, List.length_singleton]
        change st1.nodes.length = _ at hnl1
        change st2.nodes.length = _ at hnl2
        omega
      · rw [RTree.auxWords_node]
        simp only [List.length_append]
        change st1.aux.length = _ at hal1
        change st2.aux.length = _ at hal2
        omega
      · rw [FlatMatches_node]
        refine ⟨by simp [st5, rootIdx], by rw [hnd_at], by rw [hnd_at], by rw [hnd_at],
          by rw [hnd_at]; exact hch_len, by rw [hnd_at]; exact hch_le5, ?_,
          by rw [hnd_at], ?_⟩
        · intro i hi
          have hlt5 : (st5.nodes[rootIdx]'(by simp [st5, rootIdx])).chOff + i < st5.aux.length := by
            rw [hnd_at]; omega
          have hget5 : st5.aux[(st5.nodes[rootIdx]'(by simp [st5, rootIdx])).chOff + i]'hlt5 =
              chIdxs[i]'(by omega) := by
            simp only [st5, hnd_at, nd, st3, chOff]
            rw [List.getElem_append_right (by omega)]
            simp
          rw [hget5]
          exact (hch_m i hi).mono hn_st2_st5 ha_st2_st5
        · rw [hnd_at]
          exact hta.mono (hn2.trans hn_st2_st5) (ha2.trans ha_st2_st5)

end Papers.arxiv_2502_17600
