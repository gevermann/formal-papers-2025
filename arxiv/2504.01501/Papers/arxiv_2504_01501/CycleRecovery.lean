module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, L. Sunil Chandran,
   "Vertex-Based Localization of Erdős-Gallai Theorems for Paths and Cycles", arXiv:2504.01501,
   https://arxiv.org/abs/2504.01501. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_01501.CycleLocalization
import Mathlib.Tactic.Linarith

/-!
# Recovery of the Classical Erdős–Gallai Cycle Theorem

This module formalizes the Section 2.1 recovery of the classical Erdős–Gallai cycle theorem
(`main.tex`, `\label{th:clas}` and Equation `eq:clas`) from Theorem 2.2:

- `erdos_gallai_cycle_bound_of_localized`: for every finite nonempty simple graph `G` with
  circumference at most `k` (`k ≥ 2`), `|E(G)| ≤ k (n - 1) / 2`.
- `erdos_gallai_cycle_of_localized`: for `n ≥ 2` and `k ≥ 2`, equality holds if and only if `G` is
  connected and all its blocks are complete graphs of order `k`.
- `not_erdos_gallai_cycle_extremal_iff_of_card_eq_one`: boundary counterexample on `Fin 1` showing
  that for `n = 1` and every `k ≥ 2`, equality holds while the unique block has order `1 ≠ k`.
-/

namespace Papers.arxiv_2504_01501

open SimpleGraph Finset

@[expose] public section

section ClassicalCycleRecovery

variable {V : Type*}

/-- Classical Erdős–Gallai cycle inequality: for every finite nonempty simple graph `G` on
`n = Fintype.card V` vertices with circumference at most `k` (`2 ≤ k`, i.e.,
`G.IsLongCycleFree (k + 1)`), `|E(G)| ≤ k * (n - 1) / 2`. -/
theorem erdos_gallai_cycle_bound_of_localized [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (hfree : G.IsLongCycleFree (k + 1)) :
    (G.edgeFinset.card : ℝ) ≤ (k : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 := by
  classical
  let u := circumferenceVertex G
  have hcw_le_k : ∀ v : V, vertexCycleWeight G v ≤ k := fun v ↦
    (vertexCycleWeight_le_iff G v hk).mpr fun _ c hc _ ↦ Nat.lt_succ_iff.mp (hfree c hc)
  have hsum_le_k : ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v ≤ k * (Fintype.card V - 1) := by
    calc ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v
        ≤ ∑ _v ∈ Finset.univ.erase u, k := Finset.sum_le_sum fun v _ ↦ hcw_le_k v
      _ = (Finset.univ.erase u).card * k := by simp
      _ = k * (Fintype.card V - 1) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Nat.mul_comm]
  have hint_le : 2 * G.edgeFinset.card ≤ k * (Fintype.card V - 1) :=
    (two_mul_card_edgeFinset_le_sum_vertexCycleWeight_sub G u).trans hsum_le_k
  have hn_pos : 1 ≤ Fintype.card V := Fintype.card_pos
  have h1 : (2 : ℝ) * (G.edgeFinset.card : ℝ) ≤ (k : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) := by
    exact_mod_cast hint_le
  rw [Nat.cast_sub hn_pos] at h1
  push_cast at h1
  linarith

/-- Classical Erdős–Gallai cycle theorem: for a finite simple graph `G` on `n = Fintype.card V ≥ 2`
vertices with circumference at most `k` (`2 ≤ k`, i.e., `G.IsLongCycleFree (k + 1)`),
`|E(G)| ≤ k * (n - 1) / 2`, with equality if and only if `G` is connected and all its blocks are
complete graphs of order `k`. (When `n = 1`, equality `0 = k * (1 - 1) / 2` holds for every
`k ≥ 2`, while the unique block has order `1 ≠ k`; see
`not_erdos_gallai_cycle_extremal_iff_of_card_eq_one`.) -/
theorem erdos_gallai_cycle_of_localized [Fintype V] (hV : 2 ≤ Fintype.card V)
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k)
    (hfree : G.IsLongCycleFree (k + 1)) :
    (G.edgeFinset.card : ℝ) ≤ (k : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 ∧
    ((G.edgeFinset.card : ℝ) = (k : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 ↔
      G.Connected ∧ ∀ B : G.BlockVertex, G.IsClique (B : Set V) ∧ (B : Set V).ncard = k) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let u := circumferenceVertex G
  have hc_u : vertexCycleWeight G u = graphCircumference G :=
    vertexCycleWeight_circumferenceVertex G
  have hcw_le_k : ∀ v : V, vertexCycleWeight G v ≤ k := fun v ↦
    (vertexCycleWeight_le_iff G v hk).mpr fun _ c hc _ ↦ Nat.lt_succ_iff.mp (hfree c hc)
  have hsum_le_k : ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v ≤ k * (Fintype.card V - 1) := by
    calc ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v
        ≤ ∑ _v ∈ Finset.univ.erase u, k := Finset.sum_le_sum fun v _ ↦ hcw_le_k v
      _ = (Finset.univ.erase u).card * k := by simp
      _ = k * (Fintype.card V - 1) := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Nat.mul_comm]
  have hn_pos : 1 ≤ Fintype.card V := by omega
  refine ⟨erdos_gallai_cycle_bound_of_localized G hk hfree, ?_⟩
  have heq_iff_nat :
      (G.edgeFinset.card : ℝ) = (k : ℝ) * ((Fintype.card V : ℝ) - 1) / 2 ↔
        2 * G.edgeFinset.card = k * (Fintype.card V - 1) := by
    constructor
    · intro hr
      have h1 : (2 : ℝ) * (G.edgeFinset.card : ℝ) =
          (k : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) := by
        rw [Nat.cast_sub hn_pos]; push_cast; linarith
      exact_mod_cast h1
    · intro hn
      have h1 : (2 : ℝ) * (G.edgeFinset.card : ℝ) =
          (k : ℝ) * ((Fintype.card V - 1 : ℕ) : ℝ) := by exact_mod_cast hn
      rw [Nat.cast_sub hn_pos] at h1
      push_cast at h1
      linarith
  rw [heq_iff_nat]
  constructor
  · intro heq_k
    have heq_sum : 2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v := by
      have := two_mul_card_edgeFinset_le_sum_vertexCycleWeight_sub G u
      omega
    have hpd : IsParentDominatedBlockGraph G :=
      (two_mul_card_edgeFinset_eq_sum_iff_isParentDominatedBlockGraph G hc_u).mp heq_sum
    have hall_k : ∀ v ∈ Finset.univ.erase u, vertexCycleWeight G v = k := by
      have hsum_eq : ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v =
          ∑ _v ∈ Finset.univ.erase u, k := by
        have hconst : ∑ _v ∈ Finset.univ.erase u, k = k * (Fintype.card V - 1) := by
          simp [Finset.card_erase_of_mem (Finset.mem_univ u), Nat.mul_comm]
        omega
      rw [Finset.sum_eq_sum_iff_of_le (fun v _ ↦ hcw_le_k v)] at hsum_eq
      exact hsum_eq
    refine ⟨hpd.1.1, fun B ↦ ⟨hpd.1.2 B.1 B.2, ?_⟩⟩
    obtain ⟨hbg, B₀, hB₀_max, hdom⟩ := hpd
    have hB_le_k : ∀ D : G.BlockVertex, (D : Set V).ncard ≤ k := by
      intro D
      by_cases hD2 : (D : Set V).ncard ≤ 2
      · omega
      · have hD_ge2 : 2 ≤ (D : Set V).ncard := by omega
        obtain ⟨z, hzD⟩ := Set.nonempty_of_ncard_ne_zero (by omega : (D : Set V).ncard ≠ 0)
        exact (block_ncard_le_vertexCycleWeight_of_isClique (hbg.2 D.1 D.2) hD_ge2 hzD).trans
          (hcw_le_k z)
    apply le_antisymm (hB_le_k B)
    by_contra hlt_k
    have htree : G.blockCutGraph.IsTree := G.blockCutGraph_isTree_iff.mpr hbg.1
    let subBlocks : Finset G.BlockVertex :=
      Finset.univ.filter fun D ↦
        ∃ (q : G.blockCutGraph.Walk (.inl B₀) (.inl D)),
          q.IsPath ∧ (.inl B : G.BlockCutVertex) ∈ q.support
    have hB_in_sub : B ∈ subBlocks := by
      simp only [subBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
      obtain ⟨w⟩ := htree.1 (.inl B₀) (.inl B)
      exact ⟨w.bypass, w.bypass_isPath, Walk.end_mem_support _⟩
    obtain ⟨B_deep, hB_deep_mem, hB_deep_max⟩ :=
      Finset.exists_max_image subBlocks
        (fun D ↦ G.blockCutGraph.dist (.inl B₀) (.inl D)) ⟨B, hB_in_sub⟩
    simp only [subBlocks, Finset.mem_filter, Finset.mem_univ, true_and] at hB_deep_mem
    obtain ⟨q_deep, hq_deep, hB_on_q⟩ := hB_deep_mem
    have hB_deep_le_B : (B_deep : Set V).ncard ≤ (B : Set V).ncard := by
      suffices h_walk : ∀ {y : G.BlockCutVertex} (w : G.blockCutGraph.Walk (.inl B₀) y),
          w.IsPath → (.inl B : G.BlockCutVertex) ∈ w.support →
          ∀ (D : G.BlockVertex), y = .inl D → (D : Set V).ncard ≤ (B : Set V).ncard from
        h_walk q_deep hq_deep hB_on_q B_deep rfl
      intro y w
      generalize hn : w.length = n
      induction n using Nat.strong_induction_on generalizing y w with
      | ind n ih =>
        intro hw hB_w D hy
        subst hy
        by_cases hDB : D = B
        · rw [hDB]
        · generalize hrev_eq : w.reverse = wr
          cases wr with
          | nil =>
            have hlen0 : w.length = 0 := by
              have h1 := congrArg Walk.length hrev_eq
              simp only [Walk.length_reverse, Walk.length_nil] at h1
              exact h1
            cases w with
            | nil =>
              simp only [Walk.support_nil, List.mem_singleton, Sum.inl.injEq] at hB_w
              exact absurd hB_w.symm hDB
            | cons _ _ => simp at hlen0
          | @cons _ mid _ hadj_end w₁ =>
            cases mid with
            | inl D' => exact absurd hadj_end (G.not_blockCutGraph_adj_block_block D D')
            | inr c =>
              cases w₁ with
              | @cons _ prev _ hadj_c_prev w₂ =>
                rcases prev with D_prev | c'
                · have hw_eq : w = w₂.reverse.append
                      (Walk.cons hadj_c_prev.symm (Walk.cons hadj_end.symm .nil)) := by
                    have h1 : (Walk.cons hadj_end (Walk.cons hadj_c_prev w₂)).reverse =
                        w₂.reverse.append
                          (Walk.cons hadj_c_prev.symm (Walk.cons hadj_end.symm .nil)) := by
                      rw [Walk.reverse_cons, Walk.reverse_cons]
                      exact (Walk.append_assoc w₂.reverse _ _).symm
                    rw [← h1, ← hrev_eq, Walk.reverse_reverse]
                  have hw₂_rev_path : w₂.reverse.IsPath := by
                    have h1 : w.reverse.IsPath := hw.reverse
                    rw [hrev_eq] at h1
                    exact h1.of_cons.of_cons.reverse
                  have hB_in_w₂ : (.inl B : G.BlockCutVertex) ∈ w₂.reverse.support := by
                    rw [hw_eq, Walk.support_append, List.mem_append] at hB_w
                    rcases hB_w with h1 | h2
                    · exact h1
                    · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons,
                        List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false, false_or] at h2
                      exact absurd (Sum.inl.inj h2).symm hDB
                  have hlen_lt : w₂.reverse.length < n := by
                    have h1 := congrArg Walk.length hrev_eq
                    simp only [Walk.length_reverse, Walk.length_cons] at h1
                    rw [Walk.length_reverse]
                    omega
                  have hprev_le_B := ih w₂.reverse.length hlen_lt w₂.reverse rfl hw₂_rev_path
                    hB_in_w₂ D_prev rfl
                  have hnd_rev : (Walk.cons hadj_end (Walk.cons hadj_c_prev w₂)).support.Nodup := by
                    rw [← hrev_eq]; exact hw.reverse.support_nodup
                  simp only [Walk.support_cons, List.nodup_cons, List.mem_cons] at hnd_rev
                  have hD_ne_prev : (Sum.inl D_prev : G.BlockCutVertex) ≠ Sum.inl D :=
                    fun h ↦ hnd_rev.1 (Or.inr (h ▸ Walk.start_mem_support w₂))
                  have hD_le_prev := hdom D D_prev c w hw
                    (by rw [hw_eq, Walk.support_append, List.mem_append]
                        exact Or.inl (Walk.end_mem_support _))
                    (by rw [hw_eq, Walk.support_append, List.mem_append]; exact Or.inr (by simp))
                    hadj_c_prev.symm hadj_end.symm hD_ne_prev
                  exact hD_le_prev.trans hprev_le_B
                · exact absurd hadj_c_prev (G.not_blockCutGraph_adj_cutVertex_cutVertex c c')
    generalize hrev_deep : q_deep.reverse = wr_d
    cases wr_d with
    | nil =>
      obtain ⟨v₁, hv₁_ne_u⟩ := Fintype.exists_ne_of_one_lt_card hV u
      have hcw_v₁ : vertexCycleWeight G v₁ = k :=
        hall_k v₁ (Finset.mem_erase.mpr ⟨hv₁_ne_u, Finset.mem_univ _⟩)
      obtain ⟨D_any, hv₁D_any, _⟩ := exists_isBlock_mem_two_le_ncard hbg.1 hV v₁
      let blocks_v₁ : Finset G.BlockVertex :=
        Finset.univ.filter fun D : G.BlockVertex ↦ v₁ ∈ (D : Set V)
      have hbl_ne : blocks_v₁.Nonempty :=
        ⟨D_any, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁D_any⟩⟩
      obtain ⟨D₁, hD₁_mem, hD₁_max⟩ :=
        Finset.exists_max_image blocks_v₁ (fun D : G.BlockVertex ↦ (D : Set V).ncard) hbl_ne
      have hv₁D₁ : v₁ ∈ (D₁ : Set V) := (Finset.mem_filter.mp hD₁_mem).2
      have hcw_v₁_le : vertexCycleWeight G v₁ ≤ (B₀ : Set V).ncard :=
        (vertexCycleWeight_le_block_ncard_of_max hbg hV hv₁D₁
          (fun D' hv₁D' ↦ hD₁_max D' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁D'⟩))).trans
          (hB₀_max D₁)
      omega
    | @cons _ mid_d _ hadj_d w_rest =>
      cases mid_d with
      | inl D' => exact absurd hadj_d (G.not_blockCutGraph_adj_block_block B_deep D')
      | inr c_par =>
        have hBd_2 : 2 ≤ (B_deep : Set V).ncard := by
          obtain ⟨a, haB⟩ := B_deep.2.nonempty
          have hiso_a : ¬ G.IsIsolated a := by
            intro hiso
            obtain ⟨z, hza⟩ := Fintype.exists_ne_of_one_lt_card hV a
            obtain ⟨p⟩ := hbg.1 a z
            cases p with
            | nil => exact hza rfl
            | @cons _ y _ hadj _ => exact hiso y hadj
          obtain ⟨b, hbB, hadj⟩ := B_deep.2.exists_adj_of_not_isIsolated_mem hiso_a haB
          have hsub : ({a, b} : Set V) ⊆ B_deep :=
            Set.insert_subset haB (Set.singleton_subset_iff.mpr hbB)
          exact (Set.ncard_pair hadj.ne).symm.trans_le (Set.ncard_le_ncard hsub (Set.toFinite _))
        obtain ⟨z, hzBd, hzc⟩ : ∃ z ∈ (B_deep : Set V), z ≠ (c_par : V) := by
          by_contra hnone
          push Not at hnone
          have hsub1 : (B_deep : Set V) ⊆ {(c_par : V)} :=
            fun y hy ↦ Set.mem_singleton_iff.mpr (hnone y hy)
          have hle1 := Set.ncard_le_ncard hsub1 (Set.toFinite _)
          rw [Set.ncard_singleton] at hle1
          omega
        have hz_not_cut : ¬ G.IsCutVertex z := by
          intro hcut_z
          let cz : G.CutVertex := ⟨z, hcut_z⟩
          obtain ⟨B₁, B₂, hB₁, hB₂, hB₁₂, hz₁, hz₂⟩ := hcut_z.exists_isBlock_ne
          obtain ⟨D_other, hD_other_bl, hz_Do, hDo_ne⟩ :
              ∃ D_other, G.IsBlock D_other ∧ z ∈ D_other ∧ D_other ≠ (B_deep : Set V) := by
            by_cases h1 : B₁ = (B_deep : Set V)
            · exact ⟨B₂, hB₂, hz₂, fun h ↦ hB₁₂ (h1.trans h.symm)⟩
            · exact ⟨B₁, hB₁, hz₁, h1⟩
          let Do_v : G.BlockVertex := ⟨D_other, hD_other_bl⟩
          have hDo_ne_Bd : Do_v ≠ B_deep := fun h ↦ hDo_ne (congrArg Subtype.val h)
          have hadj_Bd_cz : G.blockCutGraph.Adj (.inl B_deep) (.inr cz) :=
            (G.blockCutGraph_adj_block_cutVertex B_deep cz).mpr hzBd
          have hadj_cz_Do : G.blockCutGraph.Adj (.inr cz) (.inl Do_v) :=
            (G.blockCutGraph_adj_cutVertex_block cz Do_v).mpr hz_Do
          have hcz_ne_cpar : (.inr cz : G.BlockCutVertex) ≠ .inr c_par :=
            fun h ↦ hzc (congrArg Subtype.val (Sum.inr.inj h))
          have hcz_not_q : (.inr cz : G.BlockCutVertex) ∉ q_deep.support := by
            intro hmem
            have hq_eq : q_deep = w_rest.reverse.append (Walk.cons hadj_d.symm .nil) := by
              have h1 : (Walk.cons hadj_d w_rest).reverse =
                  w_rest.reverse.append (Walk.cons hadj_d.symm .nil) :=
                Walk.reverse_cons hadj_d w_rest
              rw [← h1, ← hrev_deep, Walk.reverse_reverse]
            rw [hq_eq, Walk.support_append, List.mem_append] at hmem
            rcases hmem with h1 | h2
            · have hwr_path : q_deep.reverse.IsPath := hq_deep.reverse
              rw [hrev_deep] at hwr_path
              have hwrest_path : w_rest.reverse.IsPath := hwr_path.of_cons.reverse
              let hdrop := w_rest.reverse.dropUntil (.inr cz) h1
              let hdrop_ext := hdrop.append (Walk.cons hadj_d.symm .nil)
              have hdrop_path : hdrop_ext.IsPath := by
                refine Walk.IsPath.mk' ?_
                have hsp_ext : hdrop_ext.support =
                    hdrop.support ++ (Walk.cons hadj_d.symm .nil).support.tail :=
                  Walk.support_append hdrop (Walk.cons hadj_d.symm .nil)
                rw [hsp_ext, List.nodup_append]
                refine ⟨(hwrest_path.dropUntil h1).support_nodup, by simp, ?_⟩
                intro a ha b hb hab
                subst hab
                simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
                  List.not_mem_nil, or_false] at hb
                subst hb
                have hnd := hwr_path.support_nodup
                rw [Walk.support_cons, List.nodup_cons] at hnd
                apply hnd.1
                have ha_rev : (.inl B_deep : G.BlockCutVertex) ∈ w_rest.reverse.support :=
                  Walk.support_dropUntil_subset_support _ _ ha
                rw [Walk.support_reverse, List.mem_reverse] at ha_rev
                exact ha_rev
              have h_len := congrArg Walk.length
                (congrArg Subtype.val
                  ((htree.isAcyclic.subsingleton_path (.inr cz) (.inl B_deep)).elim
                    ⟨hdrop_ext, hdrop_path⟩
                    ⟨Walk.cons hadj_Bd_cz.symm .nil,
                      Walk.IsPath.cons .nil (by simp)⟩))
              have hlen_ext : hdrop_ext.length = hdrop.length + 1 := by
                simp [hdrop_ext]
              rw [hlen_ext] at h_len
              simp only [Walk.length_cons, Walk.length_nil] at h_len
              have hdrop_pos : 0 < hdrop.length := by
                by_contra h0
                have hlen0 : hdrop.length = 0 := by omega
                exact hcz_ne_cpar (Walk.eq_of_length_eq_zero hlen0)
              omega
            · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
                List.not_mem_nil, or_false] at h2
              exact absurd h2 (by simp)
          have hDo_not_q : (.inl Do_v : G.BlockCutVertex) ∉ q_deep.support := by
            intro hmem
            let hdrop := q_deep.dropUntil (.inl Do_v) hmem
            have h_eq : hdrop = Walk.cons hadj_cz_Do.symm (Walk.cons hadj_Bd_cz.symm .nil) :=
              congrArg Subtype.val
                ((htree.isAcyclic.subsingleton_path (.inl Do_v) (.inl B_deep)).elim
                  ⟨hdrop, hq_deep.dropUntil hmem⟩
                  ⟨Walk.cons hadj_cz_Do.symm (Walk.cons hadj_Bd_cz.symm .nil),
                    Walk.IsPath.cons (Walk.IsPath.cons .nil (by simp))
                      (by simp only [Walk.support_cons, Walk.support_nil, List.mem_cons,
                            reduceCtorEq, Sum.inl.injEq, List.not_mem_nil, or_false, false_or]
                          exact fun h ↦ hDo_ne_Bd h)⟩)
            have hcz_in_drop : (.inr cz : G.BlockCutVertex) ∈ hdrop.support := by
              rw [h_eq]; simp
            exact hcz_not_q (Walk.support_dropUntil_subset_support q_deep hmem hcz_in_drop)
          let q_ext : G.blockCutGraph.Walk (.inl B₀) (.inl Do_v) :=
            q_deep.append (Walk.cons hadj_Bd_cz (Walk.cons hadj_cz_Do .nil))
          have hq_ext : q_ext.IsPath := by
            refine Walk.IsPath.mk' ?_
            have hsp_qext : q_ext.support =
                q_deep.support ++ (Walk.cons hadj_Bd_cz (Walk.cons hadj_cz_Do .nil)).support.tail :=
              Walk.support_append q_deep _
            rw [hsp_qext, List.nodup_append]
            refine ⟨hq_deep.support_nodup, by simp, ?_⟩
            intro a ha b hb hab
            subst hab
            simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.mem_cons,
              List.not_mem_nil, or_false] at hb
            rcases hb with rfl | rfl
            · exact hcz_not_q ha
            · exact hDo_not_q ha
          have hDo_in_sub : Do_v ∈ subBlocks := by
            simp only [subBlocks, Finset.mem_filter, Finset.mem_univ, true_and]
            refine ⟨q_ext, hq_ext, ?_⟩
            rw [Walk.support_append, List.mem_append]
            exact Or.inl hB_on_q
          have hdist_le := hB_deep_max Do_v hDo_in_sub
          have hdist_eq : G.blockCutGraph.dist (.inl B₀) (.inl Do_v) = q_ext.length := by
            obtain ⟨w, hw_len⟩ := (htree.1 (.inl B₀) (.inl Do_v)).exists_walk_length_eq_dist
            have hw_len' : w.bypass.length = G.blockCutGraph.dist (.inl B₀) (.inl Do_v) :=
              le_antisymm ((Walk.length_bypass_le_length w).trans_eq hw_len)
                (SimpleGraph.dist_le w.bypass)
            rw [(htree.existsUnique_path (.inl B₀) (.inl Do_v)).unique hq_ext w.bypass_isPath]
            exact hw_len'.symm
          have hdist_Bd : G.blockCutGraph.dist (.inl B₀) (.inl B_deep) = q_deep.length := by
            obtain ⟨w, hw_len⟩ := (htree.1 (.inl B₀) (.inl B_deep)).exists_walk_length_eq_dist
            have hw_len' : w.bypass.length = G.blockCutGraph.dist (.inl B₀) (.inl B_deep) :=
              le_antisymm ((Walk.length_bypass_le_length w).trans_eq hw_len)
                (SimpleGraph.dist_le w.bypass)
            rw [(htree.existsUnique_path (.inl B₀) (.inl B_deep)).unique hq_deep w.bypass_isPath]
            exact hw_len'.symm
          have hlen_qext : q_ext.length = q_deep.length + 2 := by
            simp [q_ext]
          omega
        have hcw_z_le : vertexCycleWeight G z ≤ (B_deep : Set V).ncard := by
          refine vertexCycleWeight_le_block_ncard_of_max hbg hV hzBd fun D' hzD' ↦ ?_
          have hD'_eq : (D' : Set V) = (B_deep : Set V) :=
            (not_isCutVertex_iff_existsUnique_isBlock_mem.mp hz_not_cut).unique
              ⟨D'.2, hzD'⟩ ⟨B_deep.2, hzBd⟩
          rw [hD'_eq]
        by_cases hzu : z = u
        · have hc_ne_u : (c_par : V) ≠ u := fun h ↦ hzc (hzu.trans h.symm)
          have hcw_cpar : vertexCycleWeight G (c_par : V) = k :=
            hall_k (c_par : V) (Finset.mem_erase.mpr ⟨hc_ne_u, Finset.mem_univ _⟩)
          have hcw_u_ge : k ≤ vertexCycleWeight G u := by
            rw [← hcw_cpar, hc_u]
            exact vertexCycleWeight_le_graphCircumference G (c_par : V)
          rw [← hzu] at hcw_u_ge
          omega
        · have hcw_z : vertexCycleWeight G z = k :=
            hall_k z (Finset.mem_erase.mpr ⟨hzu, Finset.mem_univ z⟩)
          omega
  · rintro ⟨hconn, hblocks⟩
    have hbg : IsBlockGraph G := ⟨hconn, fun B hB ↦ (hblocks ⟨B, hB⟩).1⟩
    obtain ⟨B₀, _, _⟩ := exists_isBlock_mem_two_le_ncard hconn hV u
    have hpd : IsParentDominatedBlockGraph G :=
      ⟨hbg, B₀, fun B ↦ by rw [(hblocks B).2, (hblocks B₀).2],
        fun B C _ _ _ _ _ _ _ _ ↦ by rw [(hblocks B).2, (hblocks C).2]⟩
    have heq_sum : 2 * G.edgeFinset.card = ∑ v ∈ Finset.univ.erase u, vertexCycleWeight G v :=
      two_mul_card_edgeFinset_eq_sum_of_isParentDominatedBlockGraph G hpd hc_u
    have hall_k : ∀ v ∈ Finset.univ.erase u, vertexCycleWeight G v = k := by
      intro v _
      obtain ⟨B, hvB, _⟩ := exists_isBlock_mem_two_le_ncard hconn hV v
      apply le_antisymm (hcw_le_k v)
      exact (hblocks B).2 ▸ block_ncard_le_vertexCycleWeight_of_isClique (hblocks B).1
        ((hblocks B).2.symm ▸ hk) hvB
    rw [heq_sum, Finset.sum_congr rfl hall_k]
    simp [Finset.card_erase_of_mem (Finset.mem_univ u), Nat.mul_comm]

/-- Counterexample for the `n = 1` boundary case of the classical Erdős–Gallai cycle equality
characterization: on the one-vertex graph `⊥ : SimpleGraph (Fin 1)`, equality
`|E(G)| = k * (1 - 1) / 2` holds for every `k ≥ 2`, while its unique block `{0}` has order
`1 ≠ k`. -/
theorem not_erdos_gallai_cycle_extremal_iff_of_card_eq_one {k : ℕ} (hk : 2 ≤ k) :
    ¬ (((⊥ : SimpleGraph (Fin 1)).edgeFinset.card : ℝ) =
        (k : ℝ) * ((Fintype.card (Fin 1) : ℝ) - 1) / 2 ↔
      (⊥ : SimpleGraph (Fin 1)).Connected ∧
        ∀ B : (⊥ : SimpleGraph (Fin 1)).BlockVertex,
          (⊥ : SimpleGraph (Fin 1)).IsClique (B : Set (Fin 1)) ∧ (B : Set (Fin 1)).ncard = k) := by
  intro hiff
  have hlhs : ((⊥ : SimpleGraph (Fin 1)).edgeFinset.card : ℝ) =
      (k : ℝ) * ((Fintype.card (Fin 1) : ℝ) - 1) / 2 := by simp
  obtain ⟨_, hblocks⟩ := hiff.mp hlhs
  obtain ⟨B, hB, _⟩ := (⊥ : SimpleGraph (Fin 1)).exists_isBlock_mem (0 : Fin 1)
  have hcard1 : B.ncard = 1 := by
    have hsub : B ⊆ Set.univ := Set.subset_univ B
    have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at hle
    have hpos : 0 < B.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨0, ‹(0 : Fin 1) ∈ B›⟩
    omega
  have hBk : ((⟨B, hB⟩ : (⊥ : SimpleGraph (Fin 1)).BlockVertex) : Set (Fin 1)).ncard = k :=
    (hblocks ⟨B, hB⟩).2
  dsimp only at hBk
  omega

end ClassicalCycleRecovery

end

end Papers.arxiv_2504_01501
