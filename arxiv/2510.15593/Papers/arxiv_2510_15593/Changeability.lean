module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Sievers, George Skretas, Georg
   Tennigkeit, "Temporal Graph Reconfiguration for Always-Connected Graphs", arXiv:2510.15593,
   https://arxiv.org/abs/2510.15593. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_15593.ReachabilityPartition
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# `k`-Changeable Edges, `Cross`, and `Change`

Formalization of Section 3 (first subsection, `main.tex:275-346`) of Sievers, Skretas, and
Tennigkeit, *Temporal Graph Reconfiguration for Always-Connected Graphs* (`arXiv:2510.15593`).

## Main definitions

* `TemporalGraph.CanTurnNonBridgeIn`: reachability of a state where `(e, t)` is a non-bridge in
  exactly `k` valid steps.
* `TemporalGraph.IsKChangeable`, `TemporalGraph.IsChangeable`, `TemporalGraph.IsUnchangeable`:
  `k`-changeable, changeable, and unchangeable temporal edges (`main.tex:279-281`).
* `TemporalGraph.strictCross`: the set `Cross(e, t)` of bridges `(e', t')` with `e' ≠ e` whose
  reachability partition is crossed by `e` (excluding `e' = e` so that back-reference
  reconstruction always yields valid non-parallel relabelings; see `README.md`).
* `TemporalGraph.changeLevel`: the iterative BFS levels `Change(k)` (`main.tex:327-334`).
* `TemporalGraph.IsChangeChain`, `TemporalGraph.chainToOps`, `TemporalGraph.applyOps`:
  back-reference chains and shortest reconfiguration sequence reconstruction from `Change`.

## Main results

* `TemporalGraph.isKChangeable_succ_iff` (`lm:reach_part_change`): characterization of
  `(k + 1)`-changeable edges via `k`-changeable crossing edges in their reachability partition.
* `TemporalGraph.unchangeable_of_partition` (`lm:continuity`): continuity of changeable edges.
* `TemporalGraph.mem_changeLevel_iff` (`lm:change`): exact correctness of `Change(k)` for all
  `k : ℕ`, with bound `k < M` (`isKChangeable_lt_edgeCount`) and back-reference sequence validity
  (`applyOps_chainToOps_spec`), plus the `O(M²)` elementary operation count bound
  (`changeAlgorithmWork_le`).
* `TemporalGraph.same_edge_cross_relabel_invalid_example`: concrete 3-vertex, 2-snapshot witness
  demonstrating why `e ≠ e'` is required in `Cross` for valid back-reference reconstruction.
-/

public section

namespace Papers.arxiv_2510_15593

namespace TemporalGraph

universe u

variable {V : Type u} {T : ℕ}

/-- A temporal edge `(e, t)` can be turned into a non-bridge in `k` steps from `G` if there is a
valid reconfiguration sequence of length `k` from `G` to some `G'` in which `(e, t)` is a
non-bridge. -/
def CanTurnNonBridgeIn (G : TemporalGraph V T) (e : Sym2 V) (t : Fin T) (k : ℕ) : Prop :=
  ∃ G' seq, ValidReconfSeq G G' seq ∧ seqLength seq = k ∧ G'.IsNonBridge e t

/-- Characterization of `CanTurnNonBridgeIn`. -/
theorem canTurnNonBridgeIn_iff {G : TemporalGraph V T} {e : Sym2 V} {t : Fin T} {k : ℕ} :
    G.CanTurnNonBridgeIn e t k ↔
      ∃ G' seq, ValidReconfSeq G G' seq ∧ seqLength seq = k ∧ G'.IsNonBridge e t :=
  Iff.rfl

/-- **Definition (`k`-Changeable Edge, `main.tex:279-281`).**
A temporal edge `(e, t) ∈ ℰ` is `k`-changeable if `k` is the minimum length of a valid
reconfiguration sequence transforming `G` into a temporal graph in which `(e, t)` is a
non-bridge. -/
def IsKChangeable (G : TemporalGraph V T) (e : Sym2 V) (t : Fin T) (k : ℕ) : Prop :=
  (e, t) ∈ G.edges ∧ G.CanTurnNonBridgeIn e t k ∧ ∀ l < k, ¬G.CanTurnNonBridgeIn e t l

/-- Characterization of `IsKChangeable`. -/
theorem isKChangeable_iff {G : TemporalGraph V T} {e : Sym2 V} {t : Fin T} {k : ℕ} :
    G.IsKChangeable e t k ↔
      (e, t) ∈ G.edges ∧ G.CanTurnNonBridgeIn e t k ∧ ∀ l < k, ¬G.CanTurnNonBridgeIn e t l :=
  Iff.rfl

/-- A `k`-changeable edge belongs to `G.edges`. -/
theorem IsKChangeable.mem_edges {G : TemporalGraph V T} {e : Sym2 V} {t : Fin T} {k : ℕ}
    (h : G.IsKChangeable e t k) : (e, t) ∈ G.edges :=
  h.1

/-- A `k`-changeable edge can be turned into a non-bridge in `k` steps. -/
theorem IsKChangeable.canTurn {G : TemporalGraph V T} {e : Sym2 V} {t : Fin T} {k : ℕ}
    (h : G.IsKChangeable e t k) : G.CanTurnNonBridgeIn e t k :=
  h.2.1

/-- A `k`-changeable edge cannot be turned into a non-bridge in fewer than `k` steps. -/
theorem IsKChangeable.not_lt {G : TemporalGraph V T} {e : Sym2 V} {t : Fin T} {k : ℕ}
    (h : G.IsKChangeable e t k) {l : ℕ} (hl : l < k) : ¬G.CanTurnNonBridgeIn e t l :=
  h.2.2 l hl

/-- The changeability index `k` of a temporal edge is unique. -/
theorem IsKChangeable.unique {G : TemporalGraph V T} {e : Sym2 V} {t : Fin T} {k₁ k₂ : ℕ}
    (h₁ : G.IsKChangeable e t k₁) (h₂ : G.IsKChangeable e t k₂) : k₁ = k₂ := by
  rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
  · exact (h₂.not_lt hlt h₁.canTurn).elim
  · rfl
  · exact (h₁.not_lt hgt h₂.canTurn).elim

/-- A temporal edge `(e, t)` is *changeable* if it is `k`-changeable for some `k : ℕ`. -/
def IsChangeable (G : TemporalGraph V T) (e : Sym2 V) (t : Fin T) : Prop :=
  ∃ k, G.IsKChangeable e t k

/-- A temporal edge `(e, t) ∈ ℰ` is *unchangeable* if it is not `k`-changeable for any `k : ℕ`. -/
def IsUnchangeable (G : TemporalGraph V T) (e : Sym2 V) (t : Fin T) : Prop :=
  (e, t) ∈ G.edges ∧ ¬G.IsChangeable e t

/-- Characterization of `IsChangeable` via existence of a valid sequence turning `(e, t)` into a
non-bridge. -/
theorem isChangeable_iff_exists_canTurn {G : TemporalGraph V T} {e : Sym2 V} {t : Fin T} :
    G.IsChangeable e t ↔ (e, t) ∈ G.edges ∧ ∃ k, G.CanTurnNonBridgeIn e t k := by
  classical
  constructor
  · rintro ⟨k, h⟩
    exact ⟨h.mem_edges, k, h.canTurn⟩
  · rintro ⟨hmem, hex⟩
    refine ⟨Nat.find hex, hmem, Nat.find_spec hex, fun l hl => Nat.find_min hex hl⟩

/-- Characterization of `IsUnchangeable`. -/
theorem isUnchangeable_iff {G : TemporalGraph V T} {e : Sym2 V} {t : Fin T} :
    G.IsUnchangeable e t ↔ (e, t) ∈ G.edges ∧ ¬G.IsChangeable e t :=
  Iff.rfl

/-- An edge in an always-connected temporal graph is `0`-changeable iff it is a non-bridge. -/
theorem isKChangeable_zero_iff {G : TemporalGraph V T} (hG : G.AlwaysConnected)
    {e : Sym2 V} {t : Fin T} :
    G.IsKChangeable e t 0 ↔ G.IsNonBridge e t := by
  constructor
  · rintro ⟨_, ⟨G', seq, hseq, hlen, hnb⟩, _⟩
    have heq := hseq.eq_of_seqLength_zero hlen
    rwa [heq]
  · intro hnb
    refine ⟨hnb.mem_edges, ⟨G, [G], validReconfSeq_singleton hG, seqLength_singleton G, hnb⟩,
      fun l hl => (Nat.not_lt_zero l hl).elim⟩

/-- If `(e, t) ∈ ℰ` is not `l`-changeable for any `l ≤ k`, then it cannot be turned into a
non-bridge in `≤ k` steps. -/
theorem not_canTurn_of_not_isKChangeable_le {G : TemporalGraph V T} {e : Sym2 V} {t : Fin T}
    {k : ℕ} (hmem : (e, t) ∈ G.edges) (hnot : ∀ l ≤ k, ¬G.IsKChangeable e t l)
    {j : ℕ} (hj : j ≤ k) : ¬G.CanTurnNonBridgeIn e t j := by
  classical
  intro hcan
  have hex : ∃ m, G.CanTurnNonBridgeIn e t m := ⟨j, hcan⟩
  have hmin : Nat.find hex ≤ j := Nat.find_min' hex hcan
  exact hnot (Nat.find hex) (hmin.trans hj)
    ⟨hmem, Nat.find_spec hex, fun l hl => Nat.find_min hex hl⟩

/-- If `(e, t) ∈ ℰ` is not `l`-changeable for any `l ≤ k`, then along any valid reconfiguration
sequence of length `≤ k`, `(e, t)` remains a bridge in every intermediate graph. -/
theorem isBridge_along_seq_of_not_isKChangeable_le {G G' : TemporalGraph V T}
    {seq : List (TemporalGraph V T)} (hseq : ValidReconfSeq G G' seq)
    {e : Sym2 V} {t : Fin T} {k : ℕ} (hmem : (e, t) ∈ G.edges)
    (hnot : ∀ l ≤ k, ¬G.IsKChangeable e t l) (hlen : seqLength seq ≤ k) :
    ∀ i (hi : i < seq.length), seq[i].IsBridge e t := by
  intro i hi
  induction i with
  | zero =>
    rw [hseq.getElem_zero]
    rcases isBridge_or_isNonBridge hmem with hbr | hnb
    · exact hbr
    · have h0 := (isKChangeable_zero_iff hseq.alwaysConnected_src).mpr hnb
      exact (hnot 0 (Nat.zero_le k) h0).elim
  | succ j ih =>
    have hbr_j : seq[j].IsBridge e t := ih (by omega)
    have hstep := hseq.step j hi
    rcases validStep_iff_nonBridge.mp hstep with ⟨_, e', t₁, t₂, hr, hnb'⟩
    have hne : (e, t) ≠ (e', t₁) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact not_isBridge_and_isNonBridge ⟨hbr_j, hnb'⟩
    have hmem_next : (e, t) ∈ seq[j + 1].edges := by
      rw [hr.edges_eq]
      exact Set.mem_insert_of_mem _ ⟨hbr_j.mem_edges, hne⟩
    rcases isBridge_or_isNonBridge hmem_next with hbr_next | hnb_next
    · exact hbr_next
    · exfalso
      have htake := hseq.take hi
      have htake_len : seqLength (seq.take (j + 2)) = j + 1 := seqLength_take hi
      have hj1_le : j + 1 ≤ k := by
        rw [seqLength_eq] at hlen
        omega
      exact not_canTurn_of_not_isKChangeable_le hmem hnot hj1_le
        ⟨seq[j + 1], seq.take (j + 2), htake, htake_len, hnb_next⟩

/-- If `(s(u, v), t)` is a bridge in an always-connected temporal graph `H` and `(s(u, v), t')` is
a non-bridge in `H`, then snapshot `t'` contains another non-bridge `e'' ≠ s(u, v)` crossing the
reachability partition of `(s(u, v), t)`. -/
private theorem exists_strict_crossing_nonBridge_of_same_edge {H : TemporalGraph V T}
    (hH : H.AlwaysConnected) {u v : V} {t t' : Fin T}
    (hbr : H.IsBridge s(u, v) t) (hnb : H.IsNonBridge s(u, v) t') :
    ∃ e'' : Sym2 V, e'' ≠ s(u, v) ∧ H.IsNonBridge e'' t' ∧ H.IsCrossingEdge u v t e'' := by
  classical
  have hadj_uv : (H.snapshot t').Adj u v :=
    (H.snapshot t').mem_edgeSet.mp (mem_edges_iff.mp hnb.mem_edges)
  have hreach_del : ((H.snapshot t').deleteEdges {s(u, v)}).Reachable u v := by
    by_contra hnot
    exact hnb.not_isBridge (SimpleGraph.isBridge_iff.mpr hnot)
  obtain ⟨p, hp⟩ := hreach_del.exists_isPath
  let q : (H.snapshot t').Walk u v := p.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))
  have hfn : ⇑(SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le (G := H.snapshot t') {s(u, v)})) =
      id := funext fun _ => rfl
  have hq_path : q.IsPath := by
    refine SimpleGraph.Walk.IsPath.mk' ?_
    rw [SimpleGraph.Walk.support_map, hfn, List.map_id]
    exact hp.support_nodup
  have hq_not_uv : s(u, v) ∉ q.edges := by
    intro hmem
    rw [SimpleGraph.Walk.edges_map, List.mem_map] at hmem
    rcases hmem with ⟨e₀, he₀, heq⟩
    have he₀' : e₀ ∈ ((H.snapshot t').deleteEdges {s(u, v)}).edgeSet := p.edges_subset_edgeSet he₀
    rw [SimpleGraph.edgeSet_deleteEdges] at he₀'
    rw [hfn, Sym2.map_id, id_eq] at heq
    exact he₀'.2 (heq ▸ Set.mem_singleton _)
  have hcycle : (SimpleGraph.Walk.cons hadj_uv.symm q).IsCycle := by
    refine SimpleGraph.Path.cons_isCycle ⟨q, hq_path⟩ hadj_uv.symm ?_
    simpa only [Sym2.eq_swap] using hq_not_uv
  have hex_edge : ∀ {a b : V} (w : (H.snapshot t').Walk a b),
      a ∈ H.reachComp u s(u, v) t → b ∉ H.reachComp u s(u, v) t →
      ∃ e'' ∈ w.edges, H.IsCrossingEdge u v t e'' := by
    intro a b w ha hb
    induction w with
    | nil => exact (hb ha).elim
    | @cons x y z hxy w' ih =>
      by_cases hy : y ∈ H.reachComp u s(u, v) t
      · rcases ih hy hb with ⟨e'', he'', hcross⟩
        exact ⟨e'', List.mem_cons_of_mem _ he'', hcross⟩
      · refine ⟨s(x, y), List.mem_cons_self, ?_⟩
        rw [isCrossingEdge_mk_iff]
        exact Or.inl ⟨ha, (not_mem_reachComp_iff hH hbr y).mp hy⟩
  have hu_mem : u ∈ H.reachComp u s(u, v) t := mem_reachComp_self H u s(u, v) t
  have hv_not : v ∉ H.reachComp u s(u, v) t :=
    (not_mem_reachComp_iff hH hbr v).mpr (mem_reachComp_self H v s(u, v) t)
  rcases hex_edge q hu_mem hv_not with ⟨e'', he''_mem, hcross⟩
  refine ⟨e'', fun heq => hq_not_uv (heq ▸ he''_mem), ?_, hcross⟩
  refine isNonBridge_iff.mpr ⟨mem_edges_iff.mpr (q.edges_subset_edgeSet he''_mem), ?_⟩
  intro hbr''
  exact hbr''.notMem_edges_of_isCycle hcycle (List.mem_cons_of_mem _ he''_mem)

/-- Sharpened form of Lemma `lm:reach_part_change` requiring strict crossing (`e' ≠ s(u, v)`). -/
theorem isKChangeable_succ_iff_strict {G : TemporalGraph V T}
    {u v : V} {t : Fin T} {k : ℕ}
    (hmem : (s(u, v), t) ∈ G.edges) (hnot : ∀ l ≤ k, ¬G.IsKChangeable s(u, v) t l) :
    G.IsKChangeable s(u, v) t (k + 1) ↔
      ∃ e' t', e' ≠ s(u, v) ∧ G.IsKChangeable e' t' k ∧ G.IsCrossingEdge u v t e' := by
  constructor
  · intro hk1
    rcases hk1.canTurn with ⟨G', seq, hseq, hlen, hnb'⟩
    have hlen_ge : k + 2 = seq.length := by
      have hp := hseq.length_pos
      rw [seqLength_eq] at hlen
      omega
    have hk_lt : k < seq.length := by omega
    have hk1_lt : k + 1 < seq.length := by omega
    have htake := hseq.take hk_lt
    have htake_len : seqLength (seq.take (k + 1)) = k := seqLength_take hk_lt
    have hbr_prefix : ∀ i (hi : i < (seq.take (k + 1)).length),
        (seq.take (k + 1))[i].IsBridge s(u, v) t :=
      isBridge_along_seq_of_not_isKChangeable_le htake hmem hnot (by omega)
    have hbr_le : ∀ i (hi : i ≤ k), (seq[i]'(by omega)).IsBridge s(u, v) t := by
      intro i hi
      have hlen_take : (seq.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
      have hb := hbr_prefix i (by omega)
      simpa only [List.getElem_take] using hb
    have hbr_k : (seq[k]'hk_lt).IsBridge s(u, v) t := hbr_le k le_rfl
    have hlast_step : ValidStep seq[k] seq[k + 1] := hseq.step k hk1_lt
    have hlast_eq : seq[k + 1] = G' := by
      have hl := hseq.getElem_last
      have hidx : seq.length - 1 = k + 1 := by omega
      simpa only [hidx] using hl
    rw [hlast_eq] at hlast_step
    rcases validStep_iff_nonBridge.mp hlast_step with ⟨hGk, e', t', t'', hr, hnb_e'⟩
    have ht''_eq : t'' = t := by
      by_contra hne_t
      have hbr_next : (G'.snapshot t).IsBridge s(u, v) := by
        by_cases ht'_eq : t' = t
        · subst t'
          have hsnap : G'.snapshot t = (seq[k].snapshot t).deleteEdges {e'} := by
            rw [hr.eq_relabelEdge, snapshot_relabelEdge_src _ _ hr.ne_time]
          rw [hsnap]
          exact hbr_k.snapshot_isBridge.anti (SimpleGraph.deleteEdges_le _)
        · have hsnap : G'.snapshot t = seq[k].snapshot t := by
            rw [hr.eq_relabelEdge, snapshot_relabelEdge_other _ _ (Ne.symm ht'_eq) (Ne.symm hne_t)]
          rw [hsnap]
          exact hbr_k.snapshot_isBridge
      exact hnb'.not_isBridge hbr_next
    subst t''
    have hne_e : e' ≠ s(u, v) := by
      intro heq
      subst heq
      exact hr.notMem_dst hbr_k.mem_edges
    have hcross_k : (seq[k]'hk_lt).IsCrossingEdge u v t e' :=
      (relabel_turns_bridge_to_nonBridge_iff hGk hbr_k hr hlast_step.alwaysConnected_dst).mp hnb'
    have hcross_0 : G.IsCrossingEdge u v t e' :=
      (isCrossingEdge_iff_of_validReconfSeq_isBridge htake hbr_prefix).mp hcross_k
    have hmem_e' : (e', t') ∈ G.edges := by
      by_contra hnot_mem
      have hex_step : ∃ i, ∃ hi : i < k, (e', t') ∉ (seq[i]'(by omega)).edges ∧
          (e', t') ∈ (seq[i + 1]'(by omega)).edges := by
        have hind : ∀ m (hm : m ≤ k), (e', t') ∈ (seq[m]'(by omega)).edges →
            ∃ i, ∃ hi : i < m, (e', t') ∉ (seq[i]'(by omega)).edges ∧
              (e', t') ∈ (seq[i + 1]'(by omega)).edges := by
          intro m hm hm_in
          induction m with
          | zero =>
            rw [hseq.getElem_zero] at hm_in
            exact (hnot_mem hm_in).elim
          | succ m ih =>
            by_cases hprev : (e', t') ∈ (seq[m]'(by omega)).edges
            · rcases ih (by omega) hprev with ⟨i, hi, h1, h2⟩
              exact ⟨i, by omega, h1, h2⟩
            · exact ⟨m, Nat.lt_succ_self m, hprev, hm_in⟩
        exact hind k le_rfl hnb_e'.mem_edges
      rcases hex_step with ⟨i, hi, hnotin_i, hin_i1⟩
      have hstep_i := hseq.step i (by omega)
      rcases validStep_iff_nonBridge.mp hstep_i with ⟨hGi, e₀, s₁, s₂, hr_i, hnb_i⟩
      have hpair_eq : (e', t') = (e₀, s₂) := by
        rw [hr_i.edges_eq] at hin_i1
        rcases hin_i1 with heq | ⟨hin_old, _⟩
        · exact heq
        · exact (hnotin_i hin_old).elim
      rcases Prod.mk.inj hpair_eq with ⟨rfl, rfl⟩
      have htake_i := hseq.take (by omega : i < seq.length)
      have hbr_take_i : ∀ j (hj : j < (seq.take (i + 1)).length),
          (seq.take (i + 1))[j].IsBridge s(u, v) t := by
        intro j hj
        have hlen_ti : (seq.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
        simpa only [List.getElem_take] using hbr_le j (by omega)
      have hcross_i : (seq[i]'(by omega)).IsCrossingEdge u v t e' :=
        (isCrossingEdge_iff_of_validReconfSeq_isBridge htake_i hbr_take_i).mpr hcross_0
      have hnotin_t : (e', t) ∉ (seq[i]'(by omega)).edges :=
        not_mem_edges_of_isCrossingEdge (hbr_le i (by omega)) hne_e hcross_i
      have hr_jump : RelabelStep (seq[i]'(by omega))
          ((seq[i]'(by omega)).relabelEdge e' s₁ t) e' s₁ t :=
        relabelStep_iff.mpr ⟨hnb_i.mem_edges, hnotin_t, rfl⟩
      have hconn_jump : ((seq[i]'(by omega)).relabelEdge e' s₁ t).AlwaysConnected :=
        (hr_jump.alwaysConnected_iff_isNonBridge hGi).mpr hnb_i
      have hstep_jump : ValidStep (seq[i]'(by omega)) ((seq[i]'(by omega)).relabelEdge e' s₁ t) :=
        ValidStep.of_relabelStep hGi hconn_jump hr_jump
      have hnb_uv : ((seq[i]'(by omega)).relabelEdge e' s₁ t).IsNonBridge s(u, v) t :=
        (relabel_turns_bridge_to_nonBridge_iff hGi (hbr_le i (by omega)) hr_jump hconn_jump).mpr
          hcross_i
      have hseq_short := htake_i.snoc hstep_jump
      have hshort_len :
          seqLength (seq.take (i + 1) ++ [(seq[i]'(by omega)).relabelEdge e' s₁ t]) = i + 1 := by
        rw [seqLength_snoc_of_pos htake_i.length_pos, seqLength_take (by omega)]
      exact not_canTurn_of_not_isKChangeable_le hmem hnot (by omega : i + 1 ≤ k)
        ⟨_, _, hseq_short, hshort_len, hnb_uv⟩
    refine ⟨e', t', hne_e, ⟨hmem_e', ⟨seq[k], seq.take (k + 1), htake, htake_len, hnb_e'⟩, ?_⟩,
      hcross_0⟩
    intro l hl hcan_l
    rcases hcan_l with ⟨H, seq_l, hseq_l, hlen_l, hnb_l⟩
    have hbr_l : ∀ i (hi : i < seq_l.length), seq_l[i].IsBridge s(u, v) t :=
      isBridge_along_seq_of_not_isKChangeable_le hseq_l hmem hnot (by omega)
    have hbr_H : H.IsBridge s(u, v) t := by
      rw [← hseq_l.getElem_last]
      exact hbr_l _ _
    have hcross_H : H.IsCrossingEdge u v t e' :=
      (isCrossingEdge_iff_of_validReconfSeq_isBridge hseq_l hbr_l).mpr hcross_0
    have hnotin_H : (e', t) ∉ H.edges := not_mem_edges_of_isCrossingEdge hbr_H hne_e hcross_H
    have hr_H : RelabelStep H (H.relabelEdge e' t' t) e' t' t :=
      relabelStep_iff.mpr ⟨hnb_l.mem_edges, hnotin_H, rfl⟩
    have hconn_H' : (H.relabelEdge e' t' t).AlwaysConnected :=
      (hr_H.alwaysConnected_iff_isNonBridge hseq_l.alwaysConnected_dst).mpr hnb_l
    have hnb_uv : (H.relabelEdge e' t' t).IsNonBridge s(u, v) t :=
      (relabel_turns_bridge_to_nonBridge_iff hseq_l.alwaysConnected_dst hbr_H hr_H hconn_H').mpr
        hcross_H
    have hseq_l1 := hseq_l.snoc (ValidStep.of_relabelStep hseq_l.alwaysConnected_dst hconn_H' hr_H)
    have hlen_l1 : seqLength (seq_l ++ [H.relabelEdge e' t' t]) = l + 1 := by
      rw [seqLength_snoc_of_pos hseq_l.length_pos, hlen_l]
    exact not_canTurn_of_not_isKChangeable_le hmem hnot (by omega : l + 1 ≤ k)
      ⟨_, _, hseq_l1, hlen_l1, hnb_uv⟩
  · rintro ⟨e', t', hne_e, hk_e', hcross_0⟩
    rcases hk_e'.canTurn with ⟨H, seq, hseq, hlen, hnb_H⟩
    have hbr_all : ∀ i (hi : i < seq.length), seq[i].IsBridge s(u, v) t :=
      isBridge_along_seq_of_not_isKChangeable_le hseq hmem hnot (by omega)
    have hbr_H : H.IsBridge s(u, v) t := by
      rw [← hseq.getElem_last]
      exact hbr_all _ _
    have hcross_H : H.IsCrossingEdge u v t e' :=
      (isCrossingEdge_iff_of_validReconfSeq_isBridge hseq hbr_all).mpr hcross_0
    have hnotin_H : (e', t) ∉ H.edges := not_mem_edges_of_isCrossingEdge hbr_H hne_e hcross_H
    have hr_H : RelabelStep H (H.relabelEdge e' t' t) e' t' t :=
      relabelStep_iff.mpr ⟨hnb_H.mem_edges, hnotin_H, rfl⟩
    have hconn_H' : (H.relabelEdge e' t' t).AlwaysConnected :=
      (hr_H.alwaysConnected_iff_isNonBridge hseq.alwaysConnected_dst).mpr hnb_H
    have hnb_uv : (H.relabelEdge e' t' t).IsNonBridge s(u, v) t :=
      (relabel_turns_bridge_to_nonBridge_iff hseq.alwaysConnected_dst hbr_H hr_H hconn_H').mpr
        hcross_H
    have hseq1 := hseq.snoc (ValidStep.of_relabelStep hseq.alwaysConnected_dst hconn_H' hr_H)
    have hlen1 : seqLength (seq ++ [H.relabelEdge e' t' t]) = k + 1 := by
      rw [seqLength_snoc_of_pos hseq.length_pos, hlen]
    refine ⟨hmem, ⟨_, _, hseq1, hlen1, hnb_uv⟩, fun l hl => ?_⟩
    exact not_canTurn_of_not_isKChangeable_le hmem hnot (by omega)

/-- **Lemma (`lm:reach_part_change`, Reachability Partition and `k`-changeability,
`main.tex:294-304`).**
Given a temporal graph `G`, `k : ℕ`, and an edge `(s(u, v), t) ∈ ℰ` that is not `l`-changeable for
any `l ≤ k`, `(s(u, v), t)` is `(k + 1)`-changeable iff there exists a `k`-changeable edge
`(e', t')` crossing the reachability partition of `(s(u, v), t)`. -/
theorem isKChangeable_succ_iff {G : TemporalGraph V T}
    {u v : V} {t : Fin T} {k : ℕ}
    (hmem : (s(u, v), t) ∈ G.edges) (hnot : ∀ l ≤ k, ¬G.IsKChangeable s(u, v) t l) :
    G.IsKChangeable s(u, v) t (k + 1) ↔
      ∃ e' t', G.IsKChangeable e' t' k ∧ G.IsCrossingEdge u v t e' := by
  constructor
  · intro hk1
    rcases (isKChangeable_succ_iff_strict hmem hnot).mp hk1 with ⟨e', t', _, hk', hcr⟩
    exact ⟨e', t', hk', hcr⟩
  · rintro ⟨e', t', hk', hcross_0⟩
    by_cases hne : e' = s(u, v)
    · subst e'
      rcases hk'.canTurn with ⟨H, seq, hseq, hlen, hnb_H⟩
      have hbr_all : ∀ i (hi : i < seq.length), seq[i].IsBridge s(u, v) t :=
        isBridge_along_seq_of_not_isKChangeable_le hseq hmem hnot (by omega)
      have hbr_H : H.IsBridge s(u, v) t := by
        rw [← hseq.getElem_last]
        exact hbr_all _ _
      obtain ⟨e'', hne'', hnb'', hcross_H⟩ :=
        exists_strict_crossing_nonBridge_of_same_edge hseq.alwaysConnected_dst hbr_H hnb_H
      have hnotin_H : (e'', t) ∉ H.edges := not_mem_edges_of_isCrossingEdge hbr_H hne'' hcross_H
      have hr_H : RelabelStep H (H.relabelEdge e'' t' t) e'' t' t :=
        relabelStep_iff.mpr ⟨hnb''.mem_edges, hnotin_H, rfl⟩
      have hconn_H' : (H.relabelEdge e'' t' t).AlwaysConnected :=
        (hr_H.alwaysConnected_iff_isNonBridge hseq.alwaysConnected_dst).mpr hnb''
      have hnb_uv : (H.relabelEdge e'' t' t).IsNonBridge s(u, v) t :=
        (relabel_turns_bridge_to_nonBridge_iff hseq.alwaysConnected_dst hbr_H hr_H hconn_H').mpr
          hcross_H
      have hseq1 := hseq.snoc (ValidStep.of_relabelStep hseq.alwaysConnected_dst hconn_H' hr_H)
      have hlen1 : seqLength (seq ++ [H.relabelEdge e'' t' t]) = k + 1 := by
        rw [seqLength_snoc_of_pos hseq.length_pos, hlen]
      refine ⟨hmem, ⟨_, _, hseq1, hlen1, hnb_uv⟩, fun l hl => ?_⟩
      exact not_canTurn_of_not_isKChangeable_le hmem hnot (by omega)
    · exact (isKChangeable_succ_iff_strict hmem hnot).mpr ⟨e', t', hne, hk', hcross_0⟩

/-- **Lemma (`lm:continuity`, Continuity of Changeable Edges, `main.tex:308-317`).**
Given a temporal graph `G` and `k ≥ 1`, if `G.edges` is partitioned into sets `U` and `C` such
that every edge in `U` is not `l`-changeable for any `l ≤ k`, and every edge in `C` is
`l'`-changeable for some `l' ≤ k - 1`, then every edge in `U` is unchangeable. -/
theorem unchangeable_of_partition {G : TemporalGraph V T}
    {k : ℕ} (hk : 0 < k) {U C : Set (Sym2 V × Fin T)}
    (hdisj : Disjoint U C) (hunion : U ∪ C = G.edges)
    (hU : ∀ p ∈ U, ∀ l ≤ k, ¬G.IsKChangeable p.1 p.2 l)
    (hC : ∀ p ∈ C, ∃ l ≤ k - 1, G.IsKChangeable p.1 p.2 l) :
    ∀ p ∈ U, G.IsUnchangeable p.1 p.2 := by
  have hind : ∀ r, k ≤ r → ∀ p ∈ U, ∀ l ≤ r, ¬G.IsKChangeable p.1 p.2 l := by
    intro r hr
    induction r with
    | zero => omega
    | succ m ih =>
      by_cases hkm : k ≤ m
      · have ihm := ih hkm
        intro p hp l hl hchg
        by_cases hlm : l ≤ m
        · exact ihm p hp l hlm hchg
        · have hl_eq : l = m + 1 := by omega
          subst hl_eq
          rcases p with ⟨e, t⟩
          obtain ⟨u, v⟩ := e
          have hmem : (s(u, v), t) ∈ G.edges := hunion ▸ Or.inl hp
          rcases (isKChangeable_succ_iff hmem (ihm (s(u, v), t) hp)).mp hchg with
            ⟨e', t', hm_e', _⟩
          have hmem' : (e', t') ∈ U ∪ C := hunion.symm ▸ hm_e'.mem_edges
          rcases hmem' with hU' | hC'
          · exact ihm (e', t') hU' m le_rfl hm_e'
          · rcases hC (e', t') hC' with ⟨l', hl', hl'_chg⟩
            have heq := hm_e'.unique hl'_chg
            omega
      · have hkm_eq : m + 1 = k := by omega
        subst hkm_eq
        exact hU
  intro p hp
  have _ := hdisj
  refine ⟨hunion ▸ Or.inl hp, ?_⟩
  rintro ⟨r, hr⟩
  by_cases hkr : k ≤ r
  · exact hind r hkr p hp r le_rfl hr
  · exact hU p hp r (by omega) hr

/-- If `G₁` and `G₂` are reconfigurable into each other and `(e, t)` belongs to both, then `(e, t)`
is changeable in `G₁` iff it is changeable in `G₂`. -/
theorem isChangeable_iff_of_reconfigurable {G₁ G₂ : TemporalGraph V T}
    (hrec : Reconfigurable G₁ G₂) {e : Sym2 V} {t : Fin T}
    (h₁ : (e, t) ∈ G₁.edges) (h₂ : (e, t) ∈ G₂.edges) :
    G₁.IsChangeable e t ↔ G₂.IsChangeable e t := by
  have hfwd : ∀ {A B : TemporalGraph V T}, Reconfigurable A B →
      (e, t) ∈ A.edges → (e, t) ∈ B.edges → A.IsChangeable e t → B.IsChangeable e t := by
    intro A B hAB _ hB hchg
    rw [isChangeable_iff_exists_canTurn] at hchg ⊢
    rcases hchg.2 with ⟨k, G', seq, hseq, _, hnb⟩
    rcases reconfigurable_iff.mp hAB.symm with ⟨seqBA, hseqBA⟩
    exact ⟨hB, seqLength (seqBA ++ seq.tail), G', seqBA ++ seq.tail, hseqBA.append hseq, rfl, hnb⟩
  exact ⟨hfwd hrec h₁ h₂, hfwd hrec.symm h₂ h₁⟩

/-- Reconstruct the sequence of relabeling operations `(eᵢ, tᵢ) ↦ (eᵢ, tᵢ₊₁)` (`i = 0, …, k - 1`)
from a back-reference chain `[(e₀, t₀), …, (eₖ, tₖ)]`. -/
def chainToOps : List (Sym2 V × Fin T) → List (Sym2 V × Fin T × Fin T)
  | [] => []
  | [_] => []
  | (e, t) :: (e', t') :: rest => (e, t, t') :: chainToOps ((e', t') :: rest)

/-- Apply a list of relabeling operations `(e, t, t')` to a temporal graph `G`, recording all
intermediate graphs `[G⁰, G¹, …, Gᵏ]`. -/
noncomputable def applyOps (G : TemporalGraph V T) :
    List (Sym2 V × Fin T × Fin T) → List (TemporalGraph V T)
  | [] => [G]
  | (e, t, t') :: ops => G :: applyOps (G.relabelEdge e t t') ops

/-- Length of `applyOps G ops` is `ops.length + 1`. -/
@[simp]
theorem length_applyOps (G : TemporalGraph V T) (ops : List (Sym2 V × Fin T × Fin T)) :
    (applyOps G ops).length = ops.length + 1 := by
  induction ops generalizing G with
  | nil => rfl
  | cons op rest ih =>
    rcases op with ⟨e, t, t'⟩
    simp only [applyOps, List.length_cons, ih]

/-- Sequence length of `applyOps G ops` equals `ops.length`. -/
@[simp]
theorem seqLength_applyOps (G : TemporalGraph V T) (ops : List (Sym2 V × Fin T × Fin T)) :
    seqLength (applyOps G ops) = ops.length := by
  rw [seqLength_eq, length_applyOps, Nat.add_sub_cancel]

/-- Length of `chainToOps chain` is `chain.length - 1`. -/
theorem length_chainToOps (chain : List (Sym2 V × Fin T)) :
    (chainToOps chain).length = chain.length - 1 := by
  induction chain with
  | nil => rfl
  | cons p rest ih =>
    cases rest with
    | nil => rfl
    | cons q tail =>
      simp only [chainToOps, List.length_cons, ih, Nat.add_sub_cancel]

/-- Indexing into `chainToOps`. -/
theorem getElem_chainToOps {chain : List (Sym2 V × Fin T)} {i : ℕ}
    (hi : i < (chainToOps chain).length) :
    (chainToOps chain)[i] =
      ((chain[i]'(by rw [length_chainToOps] at hi; omega)).1,
       (chain[i]'(by rw [length_chainToOps] at hi; omega)).2,
       (chain[i + 1]'(by rw [length_chainToOps] at hi; omega)).2) := by
  induction chain generalizing i with
  | nil => simp only [chainToOps, List.length_nil] at hi; omega
  | cons p rest ih =>
    cases rest with
    | nil => simp only [chainToOps, List.length_nil] at hi; omega
    | cons q tail =>
      rcases p with ⟨e, t⟩
      rcases q with ⟨e', t'⟩
      cases i with
      | zero => rfl
      | succ j =>
        simp only [chainToOps, List.getElem_cons_succ]
        have hj : j < (chainToOps ((e', t') :: tail)).length := by
          simp only [chainToOps, List.length_cons] at hi
          omega
        exact ih hj

/-- Applying `applyOps` to a concatenated list of operations splits at the intermediate graph. -/
theorem applyOps_append (G : TemporalGraph V T) (ops₁ ops₂ : List (Sym2 V × Fin T × Fin T)) :
    applyOps G (ops₁ ++ ops₂) =
      applyOps G ops₁ ++ (applyOps ((applyOps G ops₁).getLast
        (List.ne_nil_of_length_pos (by simp only [length_applyOps]; omega))) ops₂).tail := by
  induction ops₁ generalizing G with
  | nil =>
    simp only [List.nil_append, applyOps, List.getLast_singleton, List.singleton_append]
    cases ops₂ with
    | nil => rfl
    | cons op _ => rcases op with ⟨e, t, t'⟩; rfl
  | cons op rest ih =>
    rcases op with ⟨e, t, t'⟩
    simp only [List.cons_append, applyOps]
    have hne : applyOps (G.relabelEdge e t t') rest ≠ [] :=
      List.ne_nil_of_length_pos (by simp only [length_applyOps]; omega)
    rw [List.getLast_cons hne, ih (G.relabelEdge e t t')]

section FiniteAlgorithms

variable [Fintype V]

/-- **Strict `Cross(e)` (`main.tex:321-325`, repaired with `e' ≠ e`).**
Given a temporal graph `G` and static edge `e`, `strictCross G e` is the set of bridges
`(e', t') ∈ ℰ` with `e' ≠ e` such that `e` is a crossing edge in the reachability partition of
`(e', t')`. Requiring `e' ≠ e` ensures that back-reference reconstruction yields valid non-parallel
relabeling operations (see `same_edge_cross_relabel_invalid_example`). -/
noncomputable def strictCross (G : TemporalGraph V T) (e : Sym2 V) :
    Finset (Sym2 V × Fin T) := by
  classical
  exact G.edgeFinset.filter fun p =>
    p.1 ≠ e ∧ G.IsBridge p.1 p.2 ∧
      Sym2.lift ⟨fun u v => G.IsCrossingEdge u v p.2 e,
        fun _ _ => propext ⟨IsCrossingEdge.symm, IsCrossingEdge.symm⟩⟩ p.1

/-- Membership characterization for `strictCross`. -/
theorem mem_strictCross_iff {G : TemporalGraph V T} {e : Sym2 V}
    {u v : V} {t' : Fin T} :
    (s(u, v), t') ∈ G.strictCross e ↔
      s(u, v) ≠ e ∧ G.IsBridge s(u, v) t' ∧ G.IsCrossingEdge u v t' e := by
  classical
  simp only [strictCross, Finset.mem_filter, mem_edgeFinset, Sym2.lift_mk]
  constructor
  · rintro ⟨_, hne, hbr, hcr⟩
    exact ⟨hne, hbr, hcr⟩
  · rintro ⟨hne, hbr, hcr⟩
    exact ⟨hbr.mem_edges, hne, hbr, hcr⟩

/-- Auxiliary BFS state `(Change(k), ⋃_{l ≤ k} Change(l))` computed by structural recursion on `k`.
-/
private noncomputable def changeLevelPair (G : TemporalGraph V T) :
    ℕ → Finset (Sym2 V × Fin T) × Finset (Sym2 V × Fin T)
  | 0 => by
    classical
    let c0 := G.edgeFinset.filter fun p => G.IsNonBridge p.1 p.2
    exact (c0, c0)
  | k + 1 => by
    classical
    let (curr, seen) := changeLevelPair G k
    let next := (curr.biUnion fun p => G.strictCross p.1) \ seen
    exact (next, seen ∪ next)

/-- **Algorithm `Change` (`main.tex:327-334`).**
`changeLevel G k` computes `Change(k)`: level `0` consists of all non-bridges of `G`, and level
`k + 1` consists of all temporal edges in `strictCross G e` for `(e, t) ∈ changeLevel G k` that
do not appear in `changeLevel G l` for any `l ≤ k`. -/
noncomputable def changeLevel (G : TemporalGraph V T) (k : ℕ) : Finset (Sym2 V × Fin T) :=
  (changeLevelPair G k).1

/-- The cumulative set `(changeLevelPair G k).2` is `⋃_{l ≤ k} changeLevel G l`. -/
private theorem mem_changeLevelPair_snd_iff (G : TemporalGraph V T) :
    ∀ k p, p ∈ (changeLevelPair G k).2 ↔ ∃ l ≤ k, p ∈ G.changeLevel l := by
  classical
  intro k
  induction k with
  | zero =>
    intro p
    simp only [changeLevel, changeLevelPair, Nat.le_zero, exists_eq_left]
  | succ m ih =>
    intro p
    simp only [changeLevel, changeLevelPair, Finset.mem_union]
    constructor
    · rintro (hseen | hnext)
      · rcases (ih p).mp hseen with ⟨l, hl, hpl⟩
        exact ⟨l, Nat.le_succ_of_le hl, hpl⟩
      · exact ⟨m + 1, le_rfl, hnext⟩
    · rintro ⟨l, hl, hpl⟩
      rcases Nat.of_le_succ hl with hle | rfl
      · exact Or.inl ((ih p).mpr ⟨l, hle, hpl⟩)
      · exact Or.inr hpl

/-- Level `0` of `changeLevel` consists of all non-bridges of `G`. -/
theorem mem_changeLevel_zero_iff (G : TemporalGraph V T) (p : Sym2 V × Fin T) :
    p ∈ G.changeLevel 0 ↔ G.IsNonBridge p.1 p.2 := by
  classical
  simp only [changeLevel, changeLevelPair, Finset.mem_filter, mem_edgeFinset]
  exact ⟨fun h => h.2, fun h => ⟨h.mem_edges, h⟩⟩

/-- Level `k + 1` of `changeLevel` consists of edges in `strictCross` of level `k` not in earlier
levels. -/
theorem mem_changeLevel_succ_iff (G : TemporalGraph V T) (k : ℕ) (p : Sym2 V × Fin T) :
    p ∈ G.changeLevel (k + 1) ↔
      (∃ q ∈ G.changeLevel k, p ∈ G.strictCross q.1) ∧ ∀ l ≤ k, p ∉ G.changeLevel l := by
  classical
  simp only [changeLevel, changeLevelPair, Finset.mem_sdiff, Finset.mem_biUnion,
    mem_changeLevelPair_snd_iff, not_exists, not_and]

/-- **Lemma (`lm:change`, correctness part, `main.tex:331-343`).**
For an always-connected temporal graph `G` and every `k : ℕ`, `changeLevel G k` consists of
exactly the `k`-changeable edges of `G`. -/
theorem mem_changeLevel_iff {G : TemporalGraph V T} (hG : G.AlwaysConnected) :
    ∀ k p, p ∈ G.changeLevel k ↔ G.IsKChangeable p.1 p.2 k := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero =>
      intro ⟨e, t⟩
      rw [mem_changeLevel_zero_iff, isKChangeable_zero_iff hG]
    | succ m =>
      intro ⟨e, t⟩
      obtain ⟨u, v⟩ := e
      rw [mem_changeLevel_succ_iff]
      constructor
      · rintro ⟨⟨⟨e', t'⟩, he'm, hcross⟩, hnotprev⟩
        have hnot_le : ∀ l ≤ m, ¬G.IsKChangeable s(u, v) t l := by
          intro l hl hchg
          exact hnotprev l hl ((ih l (Nat.lt_succ_of_le hl) _).mpr hchg)
        rcases mem_strictCross_iff.mp hcross with ⟨hne, hbr, hcr⟩
        have hm_e' : G.IsKChangeable e' t' m := (ih m (Nat.lt_succ_self m) _).mp he'm
        exact (isKChangeable_succ_iff_strict hbr.mem_edges hnot_le).mpr
          ⟨e', t', hne.symm, hm_e', hcr⟩
      · intro hchg
        have hnot_le : ∀ l ≤ m, ¬G.IsKChangeable s(u, v) t l := by
          intro l hl hcl
          have := hchg.unique hcl
          omega
        have hnotprev : ∀ l ≤ m, (s(u, v), t) ∉ G.changeLevel l := by
          intro l hl hmem_l
          exact hnot_le l hl ((ih l (Nat.lt_succ_of_le hl) _).mp hmem_l)
        rcases (isKChangeable_succ_iff_strict hchg.mem_edges hnot_le).mp hchg with
          ⟨e', t', hne, hm_e', hcr⟩
        have hbr : G.IsBridge s(u, v) t := by
          rcases isBridge_or_isNonBridge hchg.mem_edges with hbr | hnb
          · exact hbr
          · exact (hnot_le 0 (Nat.zero_le m) ((isKChangeable_zero_iff hG).mpr hnb)).elim
        refine ⟨⟨(e', t'), (ih m (Nat.lt_succ_self m) _).mpr hm_e', ?_⟩, hnotprev⟩
        exact mem_strictCross_iff.mpr ⟨hne.symm, hbr, hcr⟩

/-- If `changeLevel G k = ∅` for some `k ≥ 1`, then every temporal edge not in `changeLevel G l`
for `l < k` is unchangeable (`lm:continuity` / termination of `lm:change`). -/
theorem unchangeable_of_changeLevel_eq_empty {G : TemporalGraph V T} (hG : G.AlwaysConnected)
    {k : ℕ} (hk : 0 < k) (hempty : G.changeLevel k = ∅)
    {e : Sym2 V} {t : Fin T} (hmem : (e, t) ∈ G.edges)
    (hnot : ∀ l < k, (e, t) ∉ G.changeLevel l) :
    G.IsUnchangeable e t := by
  classical
  let C : Set (Sym2 V × Fin T) := {p | p ∈ G.edges ∧ ∃ l < k, p ∈ G.changeLevel l}
  let U : Set (Sym2 V × Fin T) := {p | p ∈ G.edges ∧ ∀ l < k, p ∉ G.changeLevel l}
  have hdisj : Disjoint U C := by
    rw [Set.disjoint_left]
    rintro p ⟨_, hU⟩ ⟨_, l, hl, hC⟩
    exact hU l hl hC
  have hunion : U ∪ C = G.edges := by
    ext p
    simp only [Set.mem_union, U, C, Set.mem_ofPred_eq]
    by_cases h : ∃ l < k, p ∈ G.changeLevel l
    · exact ⟨fun h' => h'.elim And.left And.left, fun hp => Or.inr ⟨hp, h⟩⟩
    · push Not at h
      exact ⟨fun h' => h'.elim And.left And.left, fun hp => Or.inl ⟨hp, h⟩⟩
  have hU_prop : ∀ p ∈ U, ∀ l ≤ k, ¬G.IsKChangeable p.1 p.2 l := by
    rintro p ⟨_, hUp⟩ l hl hchg
    have hmem_l : p ∈ G.changeLevel l := (mem_changeLevel_iff hG l p).mpr hchg
    rcases lt_or_eq_of_le hl with hlt | rfl
    · exact hUp l hlt hmem_l
    · rw [hempty] at hmem_l
      exact Finset.notMem_empty _ hmem_l
  have hC_prop : ∀ p ∈ C, ∃ l ≤ k - 1, G.IsKChangeable p.1 p.2 l := by
    rintro p ⟨_, l, hl, hmem_l⟩
    exact ⟨l, by omega, (mem_changeLevel_iff hG l p).mp hmem_l⟩
  exact unchangeable_of_partition hk hdisj hunion hU_prop hC_prop (e, t) ⟨hmem, hnot⟩

/-- If `G.changeLevel k` is nonempty, then every earlier level `l ≤ k` is also nonempty. -/
theorem changeLevel_nonempty_of_le {G : TemporalGraph V T} (hG : G.AlwaysConnected)
    {l k : ℕ} (hlk : l ≤ k) (hne : (G.changeLevel k).Nonempty) :
    (G.changeLevel l).Nonempty := by
  induction k with
  | zero =>
    have hl0 : l = 0 := by omega
    subst hl0
    exact hne
  | succ m ih =>
    rcases eq_or_lt_of_le hlk with rfl | hlt
    · exact hne
    · refine ih (by omega) ?_
      rcases hne with ⟨⟨e, t⟩, hmem⟩
      have hchg : G.IsKChangeable e t (m + 1) := (mem_changeLevel_iff hG (m + 1) _).mp hmem
      obtain ⟨u, v⟩ := e
      have hnot_le : ∀ j ≤ m, ¬G.IsKChangeable s(u, v) t j := by
        intro j hj hcj
        have := hchg.unique hcj
        omega
      rcases (isKChangeable_succ_iff_strict hchg.mem_edges hnot_le).mp hchg with
        ⟨e', t', _, hm_e', _⟩
      exact ⟨(e', t'), (mem_changeLevel_iff hG m _).mpr hm_e'⟩

/-- Every `k`-changeable edge in a finite temporal graph satisfies `k < M` (where
`M = G.edgeCount`), so `Change(0), …, Change(M)` covers all changeable edges. -/
theorem isKChangeable_lt_edgeCount {G : TemporalGraph V T} (hG : G.AlwaysConnected)
    {e : Sym2 V} {t : Fin T} {k : ℕ} (hchg : G.IsKChangeable e t k) :
    k < G.edgeCount := by
  classical
  have hne_k : (G.changeLevel k).Nonempty := ⟨(e, t), (mem_changeLevel_iff hG k _).mpr hchg⟩
  have hdisj : Set.PairwiseDisjoint (Finset.range (k + 1) : Set ℕ) G.changeLevel := by
    intro i _ j _ hij
    change Disjoint (G.changeLevel i) (G.changeLevel j)
    rw [Finset.disjoint_left]
    intro p hi hj
    exact hij (((mem_changeLevel_iff hG i p).mp hi).unique ((mem_changeLevel_iff hG j p).mp hj))
  have hsub : (Finset.range (k + 1)).biUnion G.changeLevel ⊆ G.edgeFinset := by
    intro p hp
    rw [Finset.mem_biUnion] at hp
    rcases hp with ⟨l, _, hpl⟩
    exact mem_edgeFinset.mpr ((mem_changeLevel_iff hG l p).mp hpl).mem_edges
  have hcard : k + 1 ≤ G.edgeCount := by
    rw [edgeCount_eq]
    calc k + 1 = ∑ _ ∈ Finset.range (k + 1), 1 := by
          simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      _ ≤ ∑ l ∈ Finset.range (k + 1), (G.changeLevel l).card := by
        refine Finset.sum_le_sum fun l hl => ?_
        exact Finset.card_pos.mpr
          (changeLevel_nonempty_of_le hG (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)) hne_k)
      _ = ((Finset.range (k + 1)).biUnion G.changeLevel).card :=
        (Finset.card_biUnion hdisj).symm
      _ ≤ G.edgeFinset.card := Finset.card_le_card hsub
  omega

/-- A temporal edge is changeable iff it belongs to `changeLevel G k` for some `k < M`. -/
theorem isChangeable_iff_exists_mem_changeLevel {G : TemporalGraph V T} (hG : G.AlwaysConnected)
    {e : Sym2 V} {t : Fin T} :
    G.IsChangeable e t ↔ ∃ k < G.edgeCount, (e, t) ∈ G.changeLevel k := by
  constructor
  · rintro ⟨k, hchg⟩
    exact ⟨k, isKChangeable_lt_edgeCount hG hchg, (mem_changeLevel_iff hG k _).mpr hchg⟩
  · rintro ⟨k, _, hmem⟩
    exact ⟨k, (mem_changeLevel_iff hG k _).mp hmem⟩

/-- Elementary operation count for `Cross` and `Change` (`main.tex:325, 342`):
- Computing `Cross`: for each bridge (at most `M`), one DFS in `𝒢(t') - (e', t')` scanning at most
  `|V| + M` vertices/edges plus scanning all `M` temporal edges.
- Computing `Change`: computing `Change(0)` (`|V| + M`) plus scanning each entry of
  `strictCross G e` at most once across all changeable edges `(e, t)`. -/
noncomputable def changeAlgorithmWork (G : TemporalGraph V T) : ℕ := by
  classical
  exact G.edgeCount * (Fintype.card V + 2 * G.edgeCount) +
    (Fintype.card V + G.edgeCount) +
    ∑ p ∈ (Finset.range G.edgeCount).biUnion G.changeLevel, (G.strictCross p.1).card

/-- Every `strictCross G e` has at most `M` entries (`main.tex:342`). -/
theorem card_strictCross_le_edgeCount (G : TemporalGraph V T) (e : Sym2 V) :
    (G.strictCross e).card ≤ G.edgeCount := by
  classical
  rw [edgeCount_eq]
  exact Finset.card_le_card (Finset.filter_subset _ _)

/-- In an always-connected temporal graph with `T ≥ 1`, `|V| - 1 ≤ M`. -/
theorem card_vertices_pred_le_edgeCount {G : TemporalGraph V T} (hG : G.AlwaysConnected)
    (hT : 0 < T) : Fintype.card V - 1 ≤ G.edgeCount := by
  classical
  let t0 : Fin T := ⟨0, hT⟩
  have hconn := hG.snapshot t0
  have hcard_snap : Fintype.card V - 1 ≤ (G.snapshot t0).edgeFinset.card := by
    have htree := hconn.exists_isTree_le
    rcases htree with ⟨H, hHle, hHtree⟩
    have hHcard : H.edgeFinset.card + 1 = Fintype.card V := hHtree.card_edgeFinset
    have hle : H.edgeFinset.card ≤ (G.snapshot t0).edgeFinset.card :=
      Finset.card_le_card (SimpleGraph.edgeFinset_mono hHle)
    omega
  have hinj : ((G.snapshot t0).edgeFinset.image fun e => (e, t0)) ⊆ G.edgeFinset := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨e, he, rfl⟩
    exact mem_edgeFinset.mpr (mem_edges_iff.mpr (SimpleGraph.mem_edgeFinset.mp he))
  have hcard_img : ((G.snapshot t0).edgeFinset.image fun e => (e, t0)).card =
      (G.snapshot t0).edgeFinset.card :=
    Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1
  have hle_M : (G.snapshot t0).edgeFinset.card ≤ G.edgeCount := by
    rw [edgeCount_eq, ← hcard_img]
    exact Finset.card_le_card hinj
  omega

/-- **Lemma (`lm:change`, `O(M²)` work bound, `main.tex:331-343`).**
For an always-connected temporal graph `G` with `T ≥ 1` and `M ≥ 1` (i.e., `|V| ≥ 2`), the total
elementary work of computing `Cross` and `Change` is at most `8 * M²`. -/
theorem changeAlgorithmWork_le {G : TemporalGraph V T} (hG : G.AlwaysConnected)
    (hT : 0 < T) (hM : 1 ≤ G.edgeCount) :
    G.changeAlgorithmWork ≤ 8 * G.edgeCount ^ 2 := by
  classical
  have hn : Fintype.card V ≤ G.edgeCount + 1 := by
    have := card_vertices_pred_le_edgeCount hG hT
    omega
  have hsub : (Finset.range G.edgeCount).biUnion G.changeLevel ⊆ G.edgeFinset := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨l, _, hpl⟩
    exact mem_edgeFinset.mpr ((mem_changeLevel_iff hG l p).mp hpl).mem_edges
  have hcard_bi : ((Finset.range G.edgeCount).biUnion G.changeLevel).card ≤ G.edgeCount :=
    (Finset.card_le_card hsub).trans_eq (edgeCount_eq G).symm
  have hsum_le : ∑ p ∈ (Finset.range G.edgeCount).biUnion G.changeLevel,
      (G.strictCross p.1).card ≤ G.edgeCount * G.edgeCount := by
    calc ∑ p ∈ (Finset.range G.edgeCount).biUnion G.changeLevel, (G.strictCross p.1).card
        ≤ ∑ _ ∈ (Finset.range G.edgeCount).biUnion G.changeLevel, G.edgeCount :=
          Finset.sum_le_sum fun p _ => card_strictCross_le_edgeCount G p.1
      _ = ((Finset.range G.edgeCount).biUnion G.changeLevel).card * G.edgeCount := by
          simp only [Finset.sum_const, smul_eq_mul]
      _ ≤ G.edgeCount * G.edgeCount := Nat.mul_le_mul_right _ hcard_bi
  have hsq : G.edgeCount ^ 2 = G.edgeCount * G.edgeCount := sq G.edgeCount
  have hwork : G.changeAlgorithmWork =
      G.edgeCount * (Fintype.card V + 2 * G.edgeCount) +
        (Fintype.card V + G.edgeCount) +
        ∑ p ∈ (Finset.range G.edgeCount).biUnion G.changeLevel, (G.strictCross p.1).card := by
    simp only [changeAlgorithmWork]
  rw [hwork]
  nlinarith

/-- A back-reference chain of length `k` from `Change(0)` to `Change(k)`:
a list of `k + 1` temporal edges `[(e₀, t₀), (e₁, t₁), …, (eₖ, tₖ)]` such that `(eᵢ, tᵢ)` is
`i`-changeable and `(eᵢ₊₁, tᵢ₊₁) ∈ strictCross G eᵢ` for all `i < k`. -/
structure IsChangeChain (G : TemporalGraph V T) (chain : List (Sym2 V × Fin T)) : Prop where
  /-- The chain is nonempty. -/
  length_pos : 0 < chain.length
  /-- The `i`-th entry of the chain is `i`-changeable. -/
  isKChangeable_getElem : ∀ i (hi : i < chain.length), G.IsKChangeable chain[i].1 chain[i].2 i
  /-- Each entry crosses the reachability partition of the next entry. -/
  mem_strictCross : ∀ i (hi : i + 1 < chain.length), chain[i + 1] ∈ G.strictCross chain[i].1

/-- Every `k`-changeable edge has a back-reference chain of length `k + 1` in `Change` ending at
`(e, t)`. -/
theorem exists_isChangeChain {G : TemporalGraph V T} (hG : G.AlwaysConnected)
    {e : Sym2 V} {t : Fin T} {k : ℕ} (hchg : G.IsKChangeable e t k) :
    ∃ chain : List (Sym2 V × Fin T),
      G.IsChangeChain chain ∧ chain.length = k + 1 ∧ chain.getLast? = some (e, t) := by
  induction k generalizing e t with
  | zero =>
    refine ⟨[(e, t)], ⟨by simp only [List.length_singleton, Nat.zero_lt_one], ?_, ?_⟩, rfl, rfl⟩
    · intro i hi
      simp only [List.length_singleton] at hi
      have hi0 : i = 0 := by omega
      subst hi0
      exact hchg
    · intro i hi
      simp only [List.length_singleton] at hi
      omega
  | succ m ih =>
    obtain ⟨u, v⟩ := e
    have hnot_le : ∀ l ≤ m, ¬G.IsKChangeable s(u, v) t l := by
      intro l hl hcl
      have := hchg.unique hcl
      omega
    rcases (isKChangeable_succ_iff_strict hchg.mem_edges hnot_le).mp hchg with
      ⟨e', t', hne, hm_e', hcr⟩
    rcases ih hm_e' with ⟨chain, ⟨hpos, hchg_c, hcross_c⟩, hlen_c, hlast_c⟩
    have hbr : G.IsBridge s(u, v) t := by
      rcases isBridge_or_isNonBridge hchg.mem_edges with hbr | hnb
      · exact hbr
      · exact (hnot_le 0 (Nat.zero_le m) ((isKChangeable_zero_iff hG).mpr hnb)).elim
    have hlast_elem : chain[m]'(by omega) = (e', t') := by
      have hne_c : chain ≠ [] := List.ne_nil_of_length_pos hpos
      rw [List.getLast?_eq_some_getLast hne_c, Option.some.injEq,
        List.getLast_eq_getElem] at hlast_c
      simpa only [hlen_c, Nat.add_sub_cancel] using hlast_c
    refine ⟨chain ++ [(s(u, v), t)],
      ⟨by simp only [List.length_append, List.length_singleton]; omega, ?_, ?_⟩,
      by simp only [List.length_append, List.length_singleton, hlen_c], ?_⟩
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hilt : i < chain.length
      · rw [List.getElem_append_left hilt]
        exact hchg_c i hilt
      · have hi_eq : i = m + 1 := by omega
        rw [List.getElem_append_right (by omega)]
        simp only [List.getElem_singleton, hi_eq]
        exact hchg
    · intro i hi
      simp only [List.length_append, List.length_singleton] at hi
      by_cases hilt : i + 1 < chain.length
      · rw [List.getElem_append_left (by omega), List.getElem_append_left hilt]
        exact hcross_c i hilt
      · have hi_eq : i = m := by omega
        rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
        simp only [hi_eq, hlast_elem, List.getElem_singleton]
        exact mem_strictCross_iff.mpr ⟨hne.symm, hbr, hcr⟩
    · simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _), List.getLast?_singleton]

/-- **Back-reference sequence reconstruction (`lm:change`, `main.tex:340`).**
Applying the relabelings extracted from any `IsChangeChain` `[(e₀, t₀), …, (eₖ, tₖ)]` produces a
valid reconfiguration sequence of length `k` from `G` to a graph `G'` in which `(eₖ, tₖ)` is a
non-bridge, and at every step `j < k` the edge `(eⱼ, tⱼ)` is a non-bridge relabeled to
`(eⱼ, tⱼ₊₁)`. -/
theorem applyOps_chainToOps_spec {G : TemporalGraph V T} (hG : G.AlwaysConnected)
    {chain : List (Sym2 V × Fin T)} (hchain : G.IsChangeChain chain) :
    let ops := chainToOps chain
    let seq := applyOps G ops
    ∃ G', ValidReconfSeq G G' seq ∧ seqLength seq = chain.length - 1 ∧
      G'.IsNonBridge (chain[chain.length - 1]'(Nat.sub_lt hchain.length_pos Nat.one_pos)).1
        (chain[chain.length - 1]'(Nat.sub_lt hchain.length_pos Nat.one_pos)).2 ∧
      ∀ j (hj : j < ops.length),
        RelabelStep (seq[j]'(by simp only [seq, length_applyOps]; omega))
          (seq[j + 1]'(by simp only [seq, length_applyOps]; omega))
          ops[j].1 ops[j].2.1 ops[j].2.2 := by
  have hind : ∀ m (hm : m < chain.length),
      let ops := (chainToOps chain).take m
      let seq := applyOps G ops
      ∃ G', ValidReconfSeq G G' seq ∧ seqLength seq = m ∧
        G'.IsNonBridge (chain[m]'hm).1 (chain[m]'hm).2 ∧
        ∀ j (hj : j < ops.length),
          RelabelStep (seq[j]'(by simp only [seq, length_applyOps]; omega))
            (seq[j + 1]'(by simp only [seq, length_applyOps]; omega))
            ops[j].1 ops[j].2.1 ops[j].2.2 := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨G, validReconfSeq_singleton hG, seqLength_singleton G,
        (isKChangeable_zero_iff hG).mp (hchain.isKChangeable_getElem 0 hm), fun j hj => ?_⟩
      simp only [List.take_zero, List.length_nil] at hj
      omega
    | succ r ih =>
      rcases ih (by omega) with ⟨Gr, hseq_r, hlen_r, hnb_r, hrel_r⟩
      have hlen_ops : (chainToOps chain).length = chain.length - 1 := length_chainToOps chain
      have hr_lt : r < (chainToOps chain).length := by omega
      have htake_succ : (chainToOps chain).take (r + 1) =
          (chainToOps chain).take r ++ [(chainToOps chain)[r]'hr_lt] :=
        (List.take_add_one ..).trans (by
          simp only [List.getElem?_eq_getElem hr_lt, Option.toList_some])
      have hop_eq : (chainToOps chain)[r]'hr_lt =
          ((chain[r]'(by omega)).1, (chain[r]'(by omega)).2, (chain[r + 1]'hm).2) :=
        getElem_chainToOps hr_lt
      set er := (chain[r]'(by omega)).1
      set tr := (chain[r]'(by omega)).2
      set tr1 := (chain[r + 1]'hm).2
      have hcross_r : chain[r + 1] ∈ G.strictCross er := hchain.mem_strictCross r hm
      have hchg_r1 : G.IsKChangeable (chain[r + 1]'hm).1 tr1 (r + 1) :=
        hchain.isKChangeable_getElem (r + 1) hm
      have hnot_le : ∀ l ≤ r, ¬G.IsKChangeable (chain[r + 1]'hm).1 tr1 l := by
        intro l hl hcl
        have := hchg_r1.unique hcl
        omega
      have hbr_all : ∀ i (hi : i < (applyOps G ((chainToOps chain).take r)).length),
          (applyOps G ((chainToOps chain).take r))[i].IsBridge (chain[r + 1]'hm).1 tr1 :=
        isBridge_along_seq_of_not_isKChangeable_le hseq_r hchg_r1.mem_edges hnot_le (by omega)
      have hbr_Gr : Gr.IsBridge (chain[r + 1]'hm).1 tr1 := by
        rw [← hseq_r.getElem_last]
        exact hbr_all _ _
      rcases h_er1 : (chain[r + 1]'hm).1 with ⟨u, v⟩
      rw [h_er1] at hbr_Gr hbr_all
      have hcross_r' : (s(u, v), tr1) ∈ G.strictCross er := by
        have hpair : chain[r + 1] = (s(u, v), tr1) := Prod.ext h_er1 rfl
        rwa [← hpair]
      rcases mem_strictCross_iff.mp hcross_r' with ⟨hne_e, _, hcross_0⟩
      have hcross_Gr : Gr.IsCrossingEdge u v tr1 er :=
        (isCrossingEdge_iff_of_validReconfSeq_isBridge hseq_r hbr_all).mpr hcross_0
      have hnotin_Gr : (er, tr1) ∉ Gr.edges :=
        not_mem_edges_of_isCrossingEdge hbr_Gr hne_e.symm hcross_Gr
      have hr_step : RelabelStep Gr (Gr.relabelEdge er tr tr1) er tr tr1 :=
        relabelStep_iff.mpr ⟨hnb_r.mem_edges, hnotin_Gr, rfl⟩
      have hconn_next : (Gr.relabelEdge er tr tr1).AlwaysConnected :=
        (hr_step.alwaysConnected_iff_isNonBridge hseq_r.alwaysConnected_dst).mpr hnb_r
      have hstep_valid : ValidStep Gr (Gr.relabelEdge er tr tr1) :=
        ValidStep.of_relabelStep hseq_r.alwaysConnected_dst hconn_next hr_step
      have hnb_next : (Gr.relabelEdge er tr tr1).IsNonBridge s(u, v) tr1 :=
        (relabel_turns_bridge_to_nonBridge_iff hseq_r.alwaysConnected_dst hbr_Gr hr_step
          hconn_next).mpr hcross_Gr
      have hlast_Gr : (applyOps G ((chainToOps chain).take r)).getLast
          (List.ne_nil_of_length_pos hseq_r.length_pos) = Gr := by
        rw [List.getLast_eq_getElem]
        exact hseq_r.getElem_last
      have hseq_eq : applyOps G ((chainToOps chain).take (r + 1)) =
          applyOps G ((chainToOps chain).take r) ++ [Gr.relabelEdge er tr tr1] := by
        rw [htake_succ, applyOps_append, hlast_Gr, hop_eq]
        rfl
      have hlen_sr : (applyOps G ((chainToOps chain).take r)).length = r + 1 := by
        rw [length_applyOps, List.length_take_of_le (by omega)]
      refine ⟨Gr.relabelEdge er tr tr1, hseq_eq ▸ hseq_r.snoc hstep_valid, ?_, hnb_next, ?_⟩
      · rw [seqLength_applyOps, List.length_take_of_le (by omega)]
      · intro j hj
        have hj_lt : j < r + 1 := by
          rw [List.length_take_of_le (by omega)] at hj
          exact hj
        by_cases hjr : j < r
        · have hj_prev : j < ((chainToOps chain).take r).length := by
            rw [List.length_take_of_le (by omega)]
            exact hjr
          have hrel_j := hrel_r j hj_prev
          have h1 : (applyOps G ((chainToOps chain).take (r + 1)))[j]'(by
              simp only [length_applyOps]; omega) =
              (applyOps G ((chainToOps chain).take r))[j]'(by omega) := by
            simp only [hseq_eq]
            exact List.getElem_append_left (by omega)
          have h2 : (applyOps G ((chainToOps chain).take (r + 1)))[j + 1]'(by
              simp only [length_applyOps]; omega) =
              (applyOps G ((chainToOps chain).take r))[j + 1]'(by omega) := by
            simp only [hseq_eq]
            exact List.getElem_append_left (by omega)
          have h3 : ((chainToOps chain).take (r + 1))[j]'hj =
              ((chainToOps chain).take r)[j]'hj_prev := by
            simp only [List.getElem_take]
          rw [h1, h2, h3]
          exact hrel_j
        · have hj_eq : j = r := by omega
          subst j
          have h1 : (applyOps G ((chainToOps chain).take (r + 1)))[r]'(by
              simp only [length_applyOps]; omega) = Gr := by
            simp only [hseq_eq]
            rw [List.getElem_append_left (by omega)]
            have := hseq_r.getElem_last
            simpa only [hlen_sr, Nat.add_sub_cancel] using this
          have h2 : (applyOps G ((chainToOps chain).take (r + 1)))[r + 1]'(by
              simp only [length_applyOps]; omega) = Gr.relabelEdge er tr tr1 := by
            simp only [hseq_eq]
            rw [List.getElem_append_right (by omega)]
            simp only [hlen_sr, Nat.sub_self, List.getElem_singleton]
          have h3 : ((chainToOps chain).take (r + 1))[r]'hj = (er, tr, tr1) := by
            rw [List.getElem_take, hop_eq]
          rw [h1, h2, h3]
          exact hr_step
  have htake_all : (chainToOps chain).take (chain.length - 1) = chainToOps chain := by
    rw [← length_chainToOps chain, List.take_length]
  simpa only [htake_all] using hind (chain.length - 1) (Nat.sub_lt hchain.length_pos Nat.one_pos)

end FiniteAlgorithms

/-! ### Formalization Note Witness: Why `e ≠ e'` is Needed in `Cross` -/

/-- Three-vertex, two-snapshot always-connected temporal graph witnessing that if `Cross` allowed
the same static edge `e' = e` (`main.tex:202, 321`), a back-reference from `(s(0, 1), 0)` to
`(s(0, 1), 1)` would prescribe the invalid parallel relabeling `(s(0, 1), 1) ↦ (s(0, 1), 0)`.
Snapshot `0` is the path `0 - 1 - 2` and snapshot `1` is the triangle `K₃`. -/
def sameEdgeCrossWitnessGraph : TemporalGraph (Fin 3) 2 where
  snapshot t :=
    if t = 0 then SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)}
    else ⊤

/-- `sameEdgeCrossWitnessGraph` is always-connected, `(s(0, 1), 0)` is a bridge, `(s(0, 1), 1)`
is a non-bridge crossing its reachability partition, yet no `RelabelStep` can relabel
`(s(0, 1), 1) ↦ (s(0, 1), 0)` because `(s(0, 1), 0)` is already present. -/
theorem same_edge_cross_relabel_invalid_example :
    sameEdgeCrossWitnessGraph.AlwaysConnected ∧
      sameEdgeCrossWitnessGraph.IsBridge s((0 : Fin 3), 1) (0 : Fin 2) ∧
      sameEdgeCrossWitnessGraph.IsNonBridge s((0 : Fin 3), 1) (1 : Fin 2) ∧
      sameEdgeCrossWitnessGraph.IsCrossingEdge (0 : Fin 3) 1 (0 : Fin 2) s(0, 1) ∧
      ∀ G',
        ¬RelabelStep sameEdgeCrossWitnessGraph G' s((0 : Fin 3), 1) (1 : Fin 2) (0 : Fin 2) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hadj01 : (sameEdgeCrossWitnessGraph.snapshot 0).Adj 0 1 := by
    simp only [sameEdgeCrossWitnessGraph, ↓reduceIte, SimpleGraph.fromEdgeSet_adj,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨Or.inl trivial, h01⟩
  have hadj12 : (sameEdgeCrossWitnessGraph.snapshot 0).Adj 1 2 := by
    simp only [sameEdgeCrossWitnessGraph, ↓reduceIte, SimpleGraph.fromEdgeSet_adj,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨Or.inr trivial, h12⟩
  have hconn : sameEdgeCrossWitnessGraph.AlwaysConnected := by
    rw [alwaysConnected_iff]
    intro t
    fin_cases t
    · refine { preconnected := fun a b => ?_, nonempty := ⟨0⟩ }
      have hreach0 : ∀ x : Fin 3, (sameEdgeCrossWitnessGraph.snapshot 0).Reachable 0 x := by
        intro x
        fin_cases x
        · exact SimpleGraph.Reachable.refl 0
        · exact hadj01.reachable
        · exact hadj01.reachable.trans hadj12.reachable
      exact (hreach0 a).symm.trans (hreach0 b)
    · refine { preconnected := fun a b => ?_, nonempty := ⟨0⟩ }
      by_cases hab : a = b
      · subst hab; exact SimpleGraph.Reachable.refl a
      · have h10 : (⟨1, by omega⟩ : Fin 2) ≠ 0 := by decide
        exact SimpleGraph.Adj.reachable (by
          simp only [sameEdgeCrossWitnessGraph, h10, ↓reduceIte, SimpleGraph.top_adj]
          exact hab)
  have hbr01 : sameEdgeCrossWitnessGraph.IsBridge s((0 : Fin 3), 1) 0 := by
    refine isBridge_iff.mpr ⟨mem_edges_iff.mpr hadj01, SimpleGraph.isBridge_iff.mpr ?_⟩
    rintro ⟨w⟩
    have hno0 : ∀ y : Fin 3,
        ¬((sameEdgeCrossWitnessGraph.snapshot 0).deleteEdges {s(0, 1)}).Adj 0 y := by
      intro y hadj
      rw [SimpleGraph.deleteEdges_adj] at hadj
      rcases hadj with ⟨h1, h2⟩
      simp only [sameEdgeCrossWitnessGraph, ↓reduceIte, SimpleGraph.fromEdgeSet_adj,
        Set.mem_insert_iff, Set.mem_singleton_iff] at h1
      rcases h1.1 with heq | heq
      · exact h2 heq
      · rcases Sym2.eq_iff.mp heq with ⟨h01', _⟩ | ⟨h02', _⟩
        · exact h01 h01'
        · exact h02 h02'
    cases w with
    | cons hadj _ => exact hno0 _ hadj
  have hnb01 : sameEdgeCrossWitnessGraph.IsNonBridge s((0 : Fin 3), 1) 1 := by
    have hmem1 : (s((0 : Fin 3), 1), (1 : Fin 2)) ∈ sameEdgeCrossWitnessGraph.edges := by
      rw [mem_edges_iff, SimpleGraph.mem_edgeSet]
      simp only [sameEdgeCrossWitnessGraph, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte,
        SimpleGraph.top_adj]
      exact h01
    refine isNonBridge_iff.mpr ⟨hmem1, ?_⟩
    rw [SimpleGraph.isBridge_iff, not_not]
    have h02' : ((sameEdgeCrossWitnessGraph.snapshot 1).deleteEdges {s(0, 1)}).Adj 0 2 := by
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨by simp only [sameEdgeCrossWitnessGraph, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        ↓reduceIte, SimpleGraph.top_adj]; exact h02, ?_⟩
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨_, h21⟩ | ⟨h01', _⟩
      · exact h12 h21.symm
      · exact h01 h01'
    have h21' : ((sameEdgeCrossWitnessGraph.snapshot 1).deleteEdges {s(0, 1)}).Adj 2 1 := by
      rw [SimpleGraph.deleteEdges_adj]
      refine ⟨by simp only [sameEdgeCrossWitnessGraph, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
        ↓reduceIte, SimpleGraph.top_adj]; exact h12.symm, ?_⟩
      intro heq
      rcases Sym2.eq_iff.mp heq with ⟨h20, _⟩ | ⟨h21, _⟩
      · exact h02 h20.symm
      · exact h12 h21.symm
    exact h02'.reachable.trans h21'.reachable
  have hcross : sameEdgeCrossWitnessGraph.IsCrossingEdge (0 : Fin 3) 1 0 s(0, 1) := by
    rw [isCrossingEdge_mk_iff]
    exact Or.inl ⟨mem_reachComp_self _ _ _ _, mem_reachComp_self _ _ _ _⟩
  refine ⟨hconn, hbr01, hnb01, hcross, fun G' hr => hr.notMem_dst hbr01.mem_edges⟩

end TemporalGraph

end Papers.arxiv_2510_15593
