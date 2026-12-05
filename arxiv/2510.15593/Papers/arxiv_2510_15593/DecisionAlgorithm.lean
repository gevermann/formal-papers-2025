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

public import Papers.arxiv_2510_15593.Changeability
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Decision Problem, Difference Reduction, and Main Theorem

Formalization of Section 3 (`sec:decision_problem`, `main.tex:255-274, 347-382`) of Sievers,
Skretas, and Tennigkeit, *Temporal Graph Reconfiguration for Always-Connected Graphs*
(`arXiv:2510.15593`).

## Main results

* `TemporalGraph.literal_difference_algorithm_counterexample`: concrete 3-vertex, 3-snapshot
  witness showing that the literal algorithm of `lm:difference` (`main.tex:351`) can prescribe an
  invalid parallel relabeling on `𝒢₂` when `T ≥ 3` and a static edge has multiplicity `≥ 2`.
* `TemporalGraph.decreaseDifference_exists` (`lm:difference`, repaired): given always-connected
  `𝒢₁, 𝒢₂` with equal edge multiplicities and a changeable edge in `ℰ₁ \ ℰ₂`, constructs valid
  reconfiguration sequences `𝒢₁ ⇝ 𝒢₁'` and `𝒢₂ ⇝ 𝒢₂'` of lengths at most `M` with
  `δ(𝒢₁', 𝒢₂') = δ(𝒢₁, 𝒢₂) - 1 < δ(𝒢₁, 𝒢₂)` and `ℰ₁' \ ℰ₂' ⊆ ℰ₁ \ ℰ₂`.
* `TemporalGraph.reconfigurable_iff_all_diff_changeable` (`thm:main_result`): characterization of
  reconfigurability via changeability of all edges in `ℰ₁ \ ℰ₂`.
* `TemporalGraph.exists_validReconfSeq_length_le_two_mul_sq` (`thm:main_result`): existence of a
  valid reconfiguration sequence of length at most `2 M²`.
* `TemporalGraph.differenceAlgorithmWork_le`, `TemporalGraph.mainAlgorithmWork_le`: `O(M²)` and
  `O(M³)` elementary operation bounds.
* `TemporalGraph.nonVacuity_unreconfigurable_example`: non-degenerate negative instance
  (Figure 1.2 style).
-/

public section

namespace Papers.arxiv_2510_15593

namespace TemporalGraph

universe u

variable {V : Type u} {T : ℕ}

/-- If every non-bridge of snapshot `t` in `A` is present in snapshot `t` of `B`, then every
non-bridge of `A` at time `t` is also a non-bridge of `B` at time `t` (`main.tex:362`). -/
theorem isNonBridge_of_nonBridges_subset {A B : TemporalGraph V T} {e : Sym2 V} {t : Fin T}
    (hsub : ∀ f, A.IsNonBridge f t → (f, t) ∈ B.edges)
    (hnb : A.IsNonBridge e t) : B.IsNonBridge e t := by
  obtain ⟨u, v⟩ := e
  have hadjA : (A.snapshot t).Adj u v :=
    (A.snapshot t).mem_edgeSet.mp (mem_edges_iff.mp hnb.mem_edges)
  have hreachA : ((A.snapshot t).deleteEdges {s(u, v)}).Reachable u v := by
    by_contra hnot
    exact hnb.not_isBridge (SimpleGraph.isBridge_iff.mpr hnot)
  obtain ⟨w, c, hc_cyc, hmem_c⟩ :=
    SimpleGraph.adj_and_reachable_delete_edges_iff_exists_cycle.mp ⟨hadjA, hreachA⟩
  have hmemB : (s(u, v), t) ∈ B.edges := hsub s(u, v) hnb
  refine isNonBridge_iff.mpr ⟨hmemB, ?_⟩
  have htransfer : ∀ f ∈ c.edges, f ∈ (B.snapshot t).edgeSet := by
    intro f hf
    have hfA : (f, t) ∈ A.edges := mem_edges_iff.mpr (c.edges_subset_edgeSet hf)
    have hfnb : A.IsNonBridge f t :=
      isNonBridge_iff.mpr ⟨hfA, fun hbr => hbr.notMem_edges_of_isCycle hc_cyc hf⟩
    exact mem_edges_iff.mp (hsub f hfnb)
  let cB : (B.snapshot t).Walk w w := c.transfer (B.snapshot t) htransfer
  have hcB_cyc : cB.IsCycle := hc_cyc.transfer _
  have hmem_cB : s(u, v) ∈ cB.edges := by
    rwa [SimpleGraph.Walk.edges_transfer]
  intro hbrB
  exact hbrB.notMem_edges_of_isCycle hcB_cyc hmem_cB

section FiniteDecision

variable [Fintype V]

/-- Applying the same `RelabelStep` `(e, t) ↦ (e, t')` to both `A` and `B` preserves
`diffEdges A B`. -/
private theorem diffEdges_relabel_both {A A' B B' : TemporalGraph V T}
    {e : Sym2 V} {t t' : Fin T}
    (hrA : RelabelStep A A' e t t') (hrB : RelabelStep B B' e t t') :
    diffEdges A' B' = diffEdges A B := by
  ext p
  simp only [mem_diffEdges, hrA.edges_eq, hrB.edges_eq, Set.mem_insert_iff, Set.mem_sdiff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨(rfl | ⟨hpA, hne⟩), hnotB⟩
    · exact (hnotB (Or.inl rfl)).elim
    · refine ⟨hpA, fun hpB => hnotB (Or.inr ⟨hpB, hne⟩)⟩
  · rintro ⟨hpA, hpB⟩
    have hne_t : p ≠ (e, t) := by
      rintro rfl
      exact hpB hrB.mem_src
    have hne_t' : p ≠ (e, t') := by
      rintro rfl
      exact hrA.notMem_dst hpA
    refine ⟨Or.inr ⟨hpA, hne_t⟩, ?_⟩
    rintro (heq | ⟨hpB', _⟩)
    · exact hne_t' heq
    · exact hpB hpB'

/-- When `(e, t) ∈ A ∩ B`, `(e, t'') ∈ B \ A`, and `(e, t*) ∈ A \ B`, relabeling
`(e, t) ↦ (e, t'')` on `A` and `(e, t) ↦ (e, t*)` on `B` erases `(e, t*)` from `diffEdges A B`. -/
private theorem diffEdges_early_match [DecidableEq V] {A A' B B' : TemporalGraph V T}
    {e : Sym2 V} {t t'' tstar : Fin T}
    (hrA : RelabelStep A A' e t t'') (hrB : RelabelStep B B' e t tstar)
    (ht''B : (e, t'') ∈ B.edges) :
    diffEdges A' B' = (diffEdges A B).erase (e, tstar) := by
  have hne_t''_t : t'' ≠ t := hrA.ne_time.symm
  ext p
  simp only [mem_diffEdges, Finset.mem_erase, hrA.edges_eq, hrB.edges_eq, Set.mem_insert_iff,
    Set.mem_sdiff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨(rfl | ⟨hpA, hne_t⟩), hnotB⟩
    · exfalso
      apply hnotB
      refine Or.inr ⟨ht''B, ?_⟩
      intro heq
      exact hne_t''_t (Prod.mk.inj heq).2
    · refine ⟨fun heq => hnotB (Or.inl heq), hpA, fun hpB => hnotB (Or.inr ⟨hpB, hne_t⟩)⟩
  · rintro ⟨hne_star, hpA, hnotB⟩
    have hne_t : p ≠ (e, t) := by
      rintro rfl
      exact hnotB hrB.mem_src
    refine ⟨Or.inr ⟨hpA, hne_t⟩, ?_⟩
    rintro (heq | ⟨hpB, _⟩)
    · exact hne_star heq
    · exact hnotB hpB

/-- When `(e, t) ∈ A \ B` and `(e, t') ∈ B \ A`, relabeling `(e, t) ↦ (e, t')` on `A` alone erases
`(e, t)` from `diffEdges A B`. -/
private theorem diffEdges_final_match [DecidableEq V] {A A' B : TemporalGraph V T}
    {e : Sym2 V} {t t' : Fin T}
    (hrA : RelabelStep A A' e t t') (ht'B : (e, t') ∈ B.edges) :
    diffEdges A' B = (diffEdges A B).erase (e, t) := by
  ext p
  simp only [mem_diffEdges, Finset.mem_erase, hrA.edges_eq, Set.mem_insert_iff, Set.mem_sdiff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨(rfl | ⟨hpA, hne_t⟩), hnotB⟩
    · exact (hnotB ht'B).elim
    · exact ⟨hne_t, hpA, hnotB⟩
  · rintro ⟨hne_t, hpA, hnotB⟩
    exact ⟨Or.inr ⟨hpA, hne_t⟩, hnotB⟩

/-- **Lemma (`lm:difference`, Sequence for decreasing difference, `main.tex:355-367`, repaired with
early-match branch for multi-copy edges).**
Given always-connected `G₁, G₂` with equal edge multiplicities and at least one changeable edge in
`ℰ₁ \ ℰ₂`, there exist valid reconfiguration sequences `seq₁` (from `G₁` to `G₁'`) and `seq₂` (from
`G₂` to `G₂'`) such that:
1. `diffEdges G₁' G₂' ⊆ diffEdges G₁ G₂`,
2. `diffCount G₁' G₂' = diffCount G₁ G₂ - 1 < diffCount G₁ G₂`,
3. `seqLength seq₁ ≤ G₁.edgeCount`, `seqLength seq₂ ≤ G₁.edgeCount`, and
   `seqLength seq₁ + seqLength seq₂ ≤ 2 * G₁.edgeCount`. -/
theorem decreaseDifference_exists {G₁ G₂ : TemporalGraph V T}
    (h₁ : G₁.AlwaysConnected) (h₂ : G₂.AlwaysConnected)
    (hmult : SameEdgeMultiplicity G₁ G₂)
    (hex : ∃ p ∈ diffEdges G₁ G₂, G₁.IsChangeable p.1 p.2) :
    ∃ (G₁' G₂' : TemporalGraph V T) (seq₁ seq₂ : List (TemporalGraph V T)),
      ValidReconfSeq G₁ G₁' seq₁ ∧
      ValidReconfSeq G₂ G₂' seq₂ ∧
      diffEdges G₁' G₂' ⊆ diffEdges G₁ G₂ ∧
      diffCount G₁' G₂' + 1 = diffCount G₁ G₂ ∧
      seqLength seq₁ ≤ G₁.edgeCount ∧
      seqLength seq₂ ≤ G₁.edgeCount := by
  classical
  have hex_k : ∃ k, ∃ p ∈ diffEdges G₁ G₂, G₁.IsKChangeable p.1 p.2 k := by
    rcases hex with ⟨p, hp, hchg⟩
    rcases (isChangeable_iff_exists_canTurn.mp hchg) with ⟨hmem, hex'⟩
    exact ⟨Nat.find hex', p, hp,
      isKChangeable_iff.mpr ⟨hmem, Nat.find_spec hex', fun l hl => Nat.find_min hex' hl⟩⟩
  set k := Nat.find hex_k
  obtain ⟨⟨e₀, t₀⟩, hp₀, hk₀⟩ := Nat.find_spec hex_k
  have hk_min : ∀ p ∈ diffEdges G₁ G₂, ∀ l < k, ¬G₁.IsKChangeable p.1 p.2 l := by
    intro p hp l hl hchg
    exact Nat.find_min hex_k hl ⟨p, hp, hchg⟩
  have hk_lt_M : k < G₁.edgeCount := isKChangeable_lt_edgeCount h₁ hk₀
  obtain ⟨chain, hchain, hchain_len, hchain_last⟩ := exists_isChangeChain h₁ hk₀
  let ops := chainToOps chain
  have hops_len : ops.length = k := by
    simp only [ops, length_chainToOps, hchain_len, Nat.add_sub_cancel]
    rfl
  obtain ⟨Gk₁, hseq₁_full, hlen₁_full, hnb_last, hrel₁_full⟩ := applyOps_chainToOps_spec h₁ hchain
  have hlast_chain :
      chain[chain.length - 1]'(Nat.sub_lt hchain.length_pos Nat.one_pos) = (e₀, t₀) := by
    have hne : chain ≠ [] := List.ne_nil_of_length_pos hchain.length_pos
    rw [List.getLast?_eq_some_getLast hne, Option.some.injEq,
      List.getLast_eq_getElem] at hchain_last
    exact hchain_last
  rw [hlast_chain] at hnb_last
  have hmirror : ∀ j (hj : j ≤ k),
      (∃ (A B : TemporalGraph V T) (s₁ s₂ : List (TemporalGraph V T)),
        ValidReconfSeq G₁ A s₁ ∧ ValidReconfSeq G₂ B s₂ ∧
        diffEdges A B ⊆ diffEdges G₁ G₂ ∧
        diffCount A B + 1 = diffCount G₁ G₂ ∧
        seqLength s₁ ≤ G₁.edgeCount ∧ seqLength s₂ ≤ G₁.edgeCount) ∨
      (∃ (A B : TemporalGraph V T) (s₁ s₂ : List (TemporalGraph V T)),
        ValidReconfSeq G₁ A s₁ ∧ ValidReconfSeq G₂ B s₂ ∧
        s₁ = (applyOps G₁ ops).take (j + 1) ∧
        seqLength s₁ = j ∧ seqLength s₂ = j ∧
        diffEdges A B = diffEdges G₁ G₂) := by
    intro j hj
    induction j with
    | zero =>
      refine Or.inr ⟨G₁, G₂, [G₁], [G₂], validReconfSeq_singleton h₁,
        validReconfSeq_singleton h₂, ?_, seqLength_singleton G₁, seqLength_singleton G₂, rfl⟩
      have h0 : (applyOps G₁ ops)[0]'(by simp only [length_applyOps]; omega) = G₁ :=
        hseq₁_full.getElem_zero
      cases h : applyOps G₁ ops with
      | nil =>
        have := congrArg List.length h
        simp only [length_applyOps, List.length_nil] at this
        omega
      | cons g gs =>
        simp only [List.take_succ_cons, List.take_zero]
        have hg : g = G₁ := by simpa only [h, List.getElem_cons_zero] using h0
        rw [hg]
    | succ r ih =>
      rcases ih (by omega) with
        hdone | ⟨Ar, Br, s₁r, s₂r, hs₁r, hs₂r, hs₁_eq, hlen₁r, hlen₂r, hdiff_r⟩
      · exact Or.inl hdone
      · have hr_lt : r < ops.length := by omega
        have hstep1 := hrel₁_full r hr_lt
        have hlen_apply : (applyOps G₁ ops).length = k + 1 := by
          rw [length_applyOps, hops_len]
        have hAr_eq : Ar = (applyOps G₁ ops)[r]'(by omega) := by
          have hl := hs₁r.getLast?_eq
          rw [hs₁_eq] at hl
          have hlen_t : ((applyOps G₁ ops).take (r + 1)).length = r + 1 :=
            List.length_take_of_le (by omega)
          have hne_t : (applyOps G₁ ops).take (r + 1) ≠ [] := by
            intro hnil
            have := congrArg List.length hnil
            simp only [List.length_nil] at this
            omega
          rw [List.getLast?_eq_some_getLast hne_t, Option.some.injEq, List.getLast_eq_getElem] at hl
          have hidx : ((applyOps G₁ ops).take (r + 1))[
              ((applyOps G₁ ops).take (r + 1)).length - 1]'(by omega) =
              (applyOps G₁ ops)[r]'(by omega) := by
            simp only [List.getElem_take, hlen_t, Nat.add_sub_cancel]
          exact hl.symm.trans hidx
        set op := ops[r]'hr_lt
        set A_next := (applyOps G₁ ops)[r + 1]'(by omega)
        rw [← hAr_eq] at hstep1
        have hA_next_conn : A_next.AlwaysConnected :=
          hseq₁_full.alwaysConnected_getElem (r + 1) (by simpa only [ops] using
            (by omega : r + 1 < (applyOps G₁ ops).length))
        have hstep1_valid : ValidStep Ar A_next :=
          ValidStep.of_relabelStep hs₁r.alwaysConnected_dst hA_next_conn hstep1
        have hnb_sub : ∀ f, Ar.IsNonBridge f op.2.1 → (f, op.2.1) ∈ Br.edges := by
          intro f hnb_f
          by_contra hnot_Br
          have hmem_diff : (f, op.2.1) ∈ diffEdges G₁ G₂ := by
            rw [← hdiff_r]
            exact mem_diffEdges.mpr ⟨hnb_f.mem_edges, hnot_Br⟩
          have hcan_r : G₁.CanTurnNonBridgeIn f op.2.1 r :=
            canTurnNonBridgeIn_iff.mpr ⟨Ar, s₁r, hs₁r, hlen₁r, hnb_f⟩
          have hmem_G1 : (f, op.2.1) ∈ G₁.edges := (mem_diffEdges.mp hmem_diff).1
          have hex_f : ∃ m, G₁.CanTurnNonBridgeIn f op.2.1 m := ⟨r, hcan_r⟩
          have hfind_le : Nat.find hex_f ≤ r := Nat.find_min' hex_f hcan_r
          exact hk_min (f, op.2.1) hmem_diff (Nat.find hex_f) (by omega)
            (isKChangeable_iff.mpr
              ⟨hmem_G1, Nat.find_spec hex_f, fun l hl => Nat.find_min hex_f hl⟩)
        have hnb_Ar : Ar.IsNonBridge op.1 op.2.1 :=
          (hstep1.alwaysConnected_iff_isNonBridge hs₁r.alwaysConnected_dst).mp hA_next_conn
        have hnb_Br : Br.IsNonBridge op.1 op.2.1 := isNonBridge_of_nonBridges_subset hnb_sub hnb_Ar
        have hmult_r : SameEdgeMultiplicity Ar Br :=
          hs₁r.sameEdgeMultiplicity.symm.trans (hmult.trans hs₂r.sameEdgeMultiplicity)
        by_cases hcol : (op.1, op.2.2) ∈ Br.edges
        · obtain ⟨tstar, htstar_A, htstar_notB⟩ :=
            exists_mem_edges_right_of_mem_diff hmult_r.symm hcol hstep1.notMem_dst
          have hrB_star : RelabelStep Br (Br.relabelEdge op.1 op.2.1 tstar) op.1 op.2.1 tstar :=
            relabelStep_iff.mpr ⟨hnb_Br.mem_edges, htstar_notB, rfl⟩
          have hB_star_conn : (Br.relabelEdge op.1 op.2.1 tstar).AlwaysConnected :=
            (hrB_star.alwaysConnected_iff_isNonBridge hs₂r.alwaysConnected_dst).mpr hnb_Br
          have hstep2_star : ValidStep Br (Br.relabelEdge op.1 op.2.1 tstar) :=
            ValidStep.of_relabelStep hs₂r.alwaysConnected_dst hB_star_conn hrB_star
          have hdiff_new : diffEdges A_next (Br.relabelEdge op.1 op.2.1 tstar) =
              (diffEdges G₁ G₂).erase (op.1, tstar) := by
            rw [diffEdges_early_match hstep1 hrB_star hcol, hdiff_r]
          have hmem_star : (op.1, tstar) ∈ diffEdges G₁ G₂ := by
            rw [← hdiff_r]
            exact mem_diffEdges.mpr ⟨htstar_A, htstar_notB⟩
          refine Or.inl ⟨A_next, Br.relabelEdge op.1 op.2.1 tstar,
            s₁r ++ [A_next], s₂r ++ [Br.relabelEdge op.1 op.2.1 tstar],
            hs₁r.snoc hstep1_valid, hs₂r.snoc hstep2_star, ?_, ?_, ?_, ?_⟩
          · rw [hdiff_new]
            exact Finset.erase_subset _ _
          · rw [diffCount_eq, diffCount_eq, hdiff_new]
            exact Finset.card_erase_add_one hmem_star
          · rw [seqLength_snoc_of_pos hs₁r.length_pos, hlen₁r]
            omega
          · rw [seqLength_snoc_of_pos hs₂r.length_pos, hlen₂r]
            omega
        · have hrB : RelabelStep Br (Br.relabelEdge op.1 op.2.1 op.2.2) op.1 op.2.1 op.2.2 :=
            relabelStep_iff.mpr ⟨hnb_Br.mem_edges, hcol, rfl⟩
          have hB_next_conn : (Br.relabelEdge op.1 op.2.1 op.2.2).AlwaysConnected :=
            (hrB.alwaysConnected_iff_isNonBridge hs₂r.alwaysConnected_dst).mpr hnb_Br
          have hstep2_valid : ValidStep Br (Br.relabelEdge op.1 op.2.1 op.2.2) :=
            ValidStep.of_relabelStep hs₂r.alwaysConnected_dst hB_next_conn hrB
          have htake_eq : (applyOps G₁ ops).take (r + 2) = s₁r ++ [A_next] := by
            rw [hs₁_eq, List.take_add_one]
            simp only [List.getElem?_eq_getElem (by simp only [length_applyOps]; omega :
              r + 1 < (applyOps G₁ ops).length), Option.toList_some, A_next]
          refine Or.inr ⟨A_next, Br.relabelEdge op.1 op.2.1 op.2.2,
            s₁r ++ [A_next], s₂r ++ [Br.relabelEdge op.1 op.2.1 op.2.2],
            hs₁r.snoc hstep1_valid, hs₂r.snoc hstep2_valid, htake_eq.symm, ?_, ?_, ?_⟩
          · rw [seqLength_snoc_of_pos hs₁r.length_pos, hlen₁r]
          · rw [seqLength_snoc_of_pos hs₂r.length_pos, hlen₂r]
          · rw [diffEdges_relabel_both hstep1 hrB, hdiff_r]
  rcases hmirror k le_rfl with
    hdone | ⟨Ak, Bk, s₁k, s₂k, hs₁k, hs₂k, hs₁_eq, hlen₁k, hlen₂k, hdiff_k⟩
  · exact hdone
  · have hAk_eq : Ak = Gk₁ := by
      have htake_all : (applyOps G₁ ops).take (k + 1) = applyOps G₁ ops :=
        List.take_of_length_le (by simp only [length_applyOps, hops_len]; exact le_rfl)
      have h1 := hs₁k.getLast?_eq
      have h2 := hseq₁_full.getLast?_eq
      rw [hs₁_eq, htake_all] at h1
      exact Option.some.inj (h1.symm.trans h2)
    rw [hAk_eq] at hs₁k hdiff_k
    have hmult_k : SameEdgeMultiplicity Gk₁ Bk :=
      hs₁k.sameEdgeMultiplicity.symm.trans (hmult.trans hs₂k.sameEdgeMultiplicity)
    have hp₀_k : (e₀, t₀) ∈ diffEdges Gk₁ Bk := hdiff_k.symm ▸ hp₀
    have ⟨ht₀_A, ht₀_notB⟩ := mem_diffEdges.mp hp₀_k
    obtain ⟨t', ht'_B, ht'_notA⟩ := exists_mem_edges_right_of_mem_diff hmult_k ht₀_A ht₀_notB
    have hr_fin : RelabelStep Gk₁ (Gk₁.relabelEdge e₀ t₀ t') e₀ t₀ t' :=
      relabelStep_iff.mpr ⟨ht₀_A, ht'_notA, rfl⟩
    have hfin_conn : (Gk₁.relabelEdge e₀ t₀ t').AlwaysConnected :=
      (hr_fin.alwaysConnected_iff_isNonBridge hs₁k.alwaysConnected_dst).mpr hnb_last
    have hstep_fin : ValidStep Gk₁ (Gk₁.relabelEdge e₀ t₀ t') :=
      ValidStep.of_relabelStep hs₁k.alwaysConnected_dst hfin_conn hr_fin
    have hdiff_fin : diffEdges (Gk₁.relabelEdge e₀ t₀ t') Bk =
        (diffEdges G₁ G₂).erase (e₀, t₀) := by
      rw [diffEdges_final_match hr_fin ht'_B, hdiff_k]
    refine ⟨Gk₁.relabelEdge e₀ t₀ t', Bk, s₁k ++ [Gk₁.relabelEdge e₀ t₀ t'], s₂k,
      hs₁k.snoc hstep_fin, hs₂k, ?_, ?_, ?_, ?_⟩
    · rw [hdiff_fin]
      exact Finset.erase_subset _ _
    · rw [diffCount_eq, diffCount_eq, hdiff_fin]
      exact Finset.card_erase_add_one hp₀
    · rw [seqLength_snoc_of_pos hs₁k.length_pos, hlen₁k]
      omega
    · rw [hlen₂k]
      omega

/-- **Theorem (`thm:main_result`, length-bounded constructive direction, `main.tex:263-266,
371-381`).**
If `G₁` and `G₂` are always-connected with equal edge multiplicities and every edge in `ℰ₁ \ ℰ₂`
is changeable in `G₁`, then there exists a valid reconfiguration sequence from `G₁` to `G₂` of
length at most `2 * δ(𝒢₁, 𝒢₂) * M ≤ 2 * M²`. -/
theorem exists_validReconfSeq_length_le_two_mul_diff_mul_edgeCount
    {G₁ G₂ : TemporalGraph V T} (h₁ : G₁.AlwaysConnected) (h₂ : G₂.AlwaysConnected)
    (hmult : SameEdgeMultiplicity G₁ G₂)
    (hall : ∀ p ∈ diffEdges G₁ G₂, G₁.IsChangeable p.1 p.2) :
    ∃ seq, ValidReconfSeq G₁ G₂ seq ∧ seqLength seq ≤ 2 * diffCount G₁ G₂ * G₁.edgeCount := by
  suffices hind : ∀ d (G₁ G₂ : TemporalGraph V T), diffCount G₁ G₂ = d →
      G₁.AlwaysConnected → G₂.AlwaysConnected → SameEdgeMultiplicity G₁ G₂ →
      (∀ p ∈ diffEdges G₁ G₂, G₁.IsChangeable p.1 p.2) →
      ∃ seq, ValidReconfSeq G₁ G₂ seq ∧ seqLength seq ≤ 2 * d * G₁.edgeCount by
    exact hind (diffCount G₁ G₂) G₁ G₂ rfl h₁ h₂ hmult hall
  intro d
  induction d with
  | zero =>
    intro G₁ G₂ hd h₁ _ hmult _
    have heq : G₁ = G₂ := (diffCount_eq_zero_iff hmult).mp hd
    subst heq
    exact ⟨[G₁], validReconfSeq_singleton h₁, by simp only [seqLength_singleton, Nat.zero_le]⟩
  | succ d ih =>
    intro G₁ G₂ hd h₁ h₂ hmult hall
    have hne : (diffEdges G₁ G₂).Nonempty := Finset.card_pos.mp (by rw [← diffCount_eq, hd]; omega)
    rcases hne with ⟨p, hp⟩
    obtain ⟨G₁', G₂', s₁, s₂, hs₁, hs₂, hsub, hdiff_dec, hlen₁, hlen₂⟩ :=
      decreaseDifference_exists h₁ h₂ hmult ⟨p, hp, hall p hp⟩
    have hd' : diffCount G₁' G₂' = d := by omega
    have hmult' : SameEdgeMultiplicity G₁' G₂' :=
      hs₁.sameEdgeMultiplicity.symm.trans (hmult.trans hs₂.sameEdgeMultiplicity)
    have hM' : G₁'.edgeCount = G₁.edgeCount := hs₁.edgeCount_eq
    have hall' : ∀ q ∈ diffEdges G₁' G₂', G₁'.IsChangeable q.1 q.2 := by
      intro q hq
      have hq₀ : q ∈ diffEdges G₁ G₂ := hsub hq
      exact (isChangeable_iff_of_reconfigurable (reconfigurable_iff.mpr ⟨s₁, hs₁⟩)
        (mem_diffEdges.mp hq₀).1 (mem_diffEdges.mp hq).1).mp (hall q hq₀)
    obtain ⟨seq_mid, hseq_mid, hlen_mid⟩ :=
      ih G₁' G₂' hd' hs₁.alwaysConnected_dst hs₂.alwaysConnected_dst hmult' hall'
    let seq_full := (s₁ ++ seq_mid.tail) ++ s₂.reverse.tail
    have hseq12 : ValidReconfSeq G₁ G₂' (s₁ ++ seq_mid.tail) := hs₁.append hseq_mid
    have hseq_full : ValidReconfSeq G₁ G₂ seq_full := hseq12.append hs₂.reverse
    refine ⟨seq_full, hseq_full, ?_⟩
    have hlen_full : seqLength seq_full = seqLength s₁ + seqLength seq_mid + seqLength s₂ := by
      rw [seqLength_append_tail hseq12 hs₂.reverse, seqLength_append_tail hs₁ hseq_mid,
        seqLength_reverse]
    rw [hM'] at hlen_mid
    rw [hlen_full]
    linarith

/-- **Theorem (`thm:main_result`, `2 M²` length bound, `main.tex:263-266`).** -/
theorem exists_validReconfSeq_length_le_two_mul_sq {G₁ G₂ : TemporalGraph V T}
    (h₁ : G₁.AlwaysConnected) (h₂ : G₂.AlwaysConnected)
    (hmult : SameEdgeMultiplicity G₁ G₂)
    (hall : ∀ p ∈ diffEdges G₁ G₂, G₁.IsChangeable p.1 p.2) :
    ∃ seq, ValidReconfSeq G₁ G₂ seq ∧ seqLength seq ≤ 2 * G₁.edgeCount ^ 2 := by
  obtain ⟨seq, hseq, hlen⟩ :=
    exists_validReconfSeq_length_le_two_mul_diff_mul_edgeCount h₁ h₂ hmult hall
  have hle : diffCount G₁ G₂ ≤ G₁.edgeCount := diffCount_le_edgeCount G₁ G₂
  have hsq : G₁.edgeCount ^ 2 = G₁.edgeCount * G₁.edgeCount := sq G₁.edgeCount
  refine ⟨seq, hseq, ?_⟩
  nlinarith

/-- **Theorem (`thm:main_result`, iff characterization, `main.tex:263-266, 371-381`).**
For always-connected temporal graphs `G₁` and `G₂` with equal edge multiplicities, there exists a
valid reconfiguration sequence between `G₁` and `G₂` if and only if every edge in `ℰ₁ \ ℰ₂` is
changeable in `G₁`. -/
theorem reconfigurable_iff_all_diff_changeable {G₁ G₂ : TemporalGraph V T}
    (h₁ : G₁.AlwaysConnected) (h₂ : G₂.AlwaysConnected)
    (hmult : SameEdgeMultiplicity G₁ G₂) :
    Reconfigurable G₁ G₂ ↔ ∀ p ∈ diffEdges G₁ G₂, G₁.IsChangeable p.1 p.2 := by
  constructor
  · intro hrec ⟨e, t⟩ hp
    rcases reconfigurable_iff.mp hrec with ⟨seq, hseq⟩
    rcases mem_diffEdges.mp hp with ⟨hin₁, hnot₂⟩
    have hex_rem : ∃ i, ∃ hi : i + 1 < seq.length,
        (e, t) ∈ (seq[i]'(by omega)).edges ∧ (e, t) ∉ (seq[i + 1]'hi).edges := by
      have hind : ∀ m (hm : m < seq.length), (e, t) ∉ (seq[m]'hm).edges →
          ∃ i, ∃ hi : i + 1 < seq.length,
            (e, t) ∈ (seq[i]'(by omega)).edges ∧ (e, t) ∉ (seq[i + 1]'hi).edges := by
        intro m hm hnotm
        induction m with
        | zero =>
          rw [hseq.getElem_zero] at hnotm
          exact (hnotm hin₁).elim
        | succ j ih =>
          by_cases hprev : (e, t) ∈ (seq[j]'(by omega)).edges
          · exact ⟨j, hm, hprev, hnotm⟩
          · exact ih (by omega) hprev
      have hlast_not :
          (e, t) ∉ (seq[seq.length - 1]'(Nat.sub_lt hseq.length_pos Nat.one_pos)).edges := by
        rw [hseq.getElem_last]
        exact hnot₂
      exact hind (seq.length - 1) (Nat.sub_lt hseq.length_pos Nat.one_pos) hlast_not
    rcases hex_rem with ⟨i, hi, hin_i, hnot_i1⟩
    have hstep_i := hseq.step i hi
    rcases validStep_iff_nonBridge.mp hstep_i with ⟨_, e', t', t'', hr, hnb'⟩
    have heq : (e, t) = (e', t') := by
      by_contra hne
      apply hnot_i1
      rw [hr.edges_eq]
      exact Set.mem_insert_of_mem _ ⟨hin_i, hne⟩
    rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
    rw [isChangeable_iff_exists_canTurn]
    exact ⟨hin₁, i, canTurnNonBridgeIn_iff.mpr
      ⟨seq[i]'(by omega), seq.take (i + 1), hseq.take (by omega), seqLength_take (by omega), hnb'⟩⟩
  · intro hall
    obtain ⟨seq, hseq, _⟩ := exists_validReconfSeq_length_le_two_mul_sq h₁ h₂ hmult hall
    exact reconfigurable_iff.mpr ⟨seq, hseq⟩

/-- Elementary work of one call to `lm:difference`: one `Change` computation (`O(M²)`) plus
reconstructing and simulating at most `M` relabeling steps. -/
noncomputable def differenceAlgorithmWork (G : TemporalGraph V T) : ℕ :=
  G.changeAlgorithmWork + 2 * G.edgeCount

/-- **Lemma (`lm:difference`, `O(M²)` work bound, `main.tex:366`).** -/
theorem differenceAlgorithmWork_le {G : TemporalGraph V T} (hG : G.AlwaysConnected)
    (hT : 0 < T) (hM : 1 ≤ G.edgeCount) :
    G.differenceAlgorithmWork ≤ 10 * G.edgeCount ^ 2 := by
  have h1 := changeAlgorithmWork_le hG hT hM
  have h2 : G.edgeCount ≤ G.edgeCount ^ 2 := by
    rw [sq]; exact Nat.le_mul_self _
  unfold differenceAlgorithmWork
  omega

/-- Elementary work of the main reconfiguration algorithm (`thm:main_result`): at most `M` calls
to `lm:difference`, each bounded by `differenceAlgorithmWork`. -/
noncomputable def mainAlgorithmWork (G : TemporalGraph V T) : ℕ :=
  G.edgeCount * G.differenceAlgorithmWork

/-- **Theorem (`thm:main_result`, `O(M³)` work bound, `main.tex:266, 380`).** -/
theorem mainAlgorithmWork_le {G : TemporalGraph V T} (hG : G.AlwaysConnected)
    (hT : 0 < T) (hM : 1 ≤ G.edgeCount) :
    G.mainAlgorithmWork ≤ 10 * G.edgeCount ^ 3 := by
  have h1 := differenceAlgorithmWork_le hG hT hM
  unfold mainAlgorithmWork
  have hpow : G.edgeCount * G.edgeCount ^ 2 = G.edgeCount ^ 3 := by ring
  calc G.edgeCount * G.differenceAlgorithmWork
      ≤ G.edgeCount * (10 * G.edgeCount ^ 2) := Nat.mul_le_mul_left _ h1
    _ = 10 * (G.edgeCount * G.edgeCount ^ 2) := by ring
    _ = 10 * G.edgeCount ^ 3 := by rw [hpow]

end FiniteDecision

/-! ### Formalization Note Counterexample to Literal `lm:difference` Algorithm (`main.tex:351`) -/

/-- Starting 3-vertex, 3-snapshot temporal graph `𝒢₁` for the counterexample to the literal
mirroring step of `lm:difference` (`main.tex:351`):
- `t = 0`: path `0 - 1 - 2` (edges `{0, 1}, {1, 2}`)
- `t = 1`: triangle `K₃` (all three edges)
- `t = 2`: path `1 - 2 - 0` (edges `{1, 2}, {0, 2}`). -/
def diffCounterexampleG1 : TemporalGraph (Fin 3) 3 where
  snapshot t :=
    if t = 0 then SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)}
    else if t = 1 then ⊤
    else SimpleGraph.fromEdgeSet {s(1, 2), s(0, 2)}

/-- Target 3-vertex, 3-snapshot temporal graph `𝒢₂` swapping snapshots `0` and `2` of
`diffCounterexampleG1`. -/
def diffCounterexampleG2 : TemporalGraph (Fin 3) 3 where
  snapshot t :=
    if t = 0 then SimpleGraph.fromEdgeSet {s(1, 2), s(0, 2)}
    else if t = 1 then ⊤
    else SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)}

/-- Helper: path `0 - 1 - 2` on `Fin 3` is connected. -/
private theorem connected_path012 :
    (SimpleGraph.fromEdgeSet ({s((0 : Fin 3), 1), s(1, 2)} : Set (Sym2 (Fin 3)))).Connected := by
  have h01 : (SimpleGraph.fromEdgeSet
      ({s((0 : Fin 3), 1), s(1, 2)} : Set (Sym2 (Fin 3)))).Adj 0 1 := by
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨Set.mem_insert _ _, by decide⟩
  have h12 : (SimpleGraph.fromEdgeSet
      ({s((0 : Fin 3), 1), s(1, 2)} : Set (Sym2 (Fin 3)))).Adj 1 2 := by
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨Set.mem_insert_of_mem _ (Set.mem_singleton _), by decide⟩
  refine { preconnected := fun a b => ?_, nonempty := ⟨0⟩ }
  have hreach : ∀ x : Fin 3,
      (SimpleGraph.fromEdgeSet
        ({s((0 : Fin 3), 1), s(1, 2)} : Set (Sym2 (Fin 3)))).Reachable 0 x := by
    intro x
    fin_cases x
    · exact SimpleGraph.Reachable.refl 0
    · exact h01.reachable
    · exact h01.reachable.trans h12.reachable
  exact (hreach a).symm.trans (hreach b)

/-- Helper: path `1 - 2 - 0` on `Fin 3` is connected. -/
private theorem connected_path120 :
    (SimpleGraph.fromEdgeSet ({s((1 : Fin 3), 2), s(0, 2)} : Set (Sym2 (Fin 3)))).Connected := by
  have h12 : (SimpleGraph.fromEdgeSet
      ({s((1 : Fin 3), 2), s(0, 2)} : Set (Sym2 (Fin 3)))).Adj 1 2 := by
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨Set.mem_insert _ _, by decide⟩
  have h02 : (SimpleGraph.fromEdgeSet
      ({s((1 : Fin 3), 2), s(0, 2)} : Set (Sym2 (Fin 3)))).Adj 0 2 := by
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨Set.mem_insert_of_mem _ (Set.mem_singleton _), by decide⟩
  refine { preconnected := fun a b => ?_, nonempty := ⟨0⟩ }
  have hreach : ∀ x : Fin 3,
      (SimpleGraph.fromEdgeSet
        ({s((1 : Fin 3), 2), s(0, 2)} : Set (Sym2 (Fin 3)))).Reachable 2 x := by
    intro x
    fin_cases x
    · exact h02.symm.reachable
    · exact h12.symm.reachable
    · exact SimpleGraph.Reachable.refl 2
  exact (hreach a).symm.trans (hreach b)

/-- Helper: `⊤` on `Fin 3` is connected. -/
private theorem connected_top_fin3 : (⊤ : SimpleGraph (Fin 3)).Connected := by
  refine { preconnected := fun a b => ?_, nonempty := ⟨0⟩ }
  by_cases hab : a = b
  · subst hab; exact SimpleGraph.Reachable.refl a
  · exact SimpleGraph.Adj.reachable (by rw [SimpleGraph.top_adj]; exact hab)

/-- **Formalization Note Counterexample (`lm:difference`, `main.tex:351`).**
`diffCounterexampleG1` and `diffCounterexampleG2` satisfy all standing hypotheses of the paper
(both are always-connected and have identical edge multiplicities). Moreover:
1. Both edges in `ℰ₁ \ ℰ₂` are bridges (not `0`-changeable), namely `(s(0, 1), 0)` and
   `(s(0, 2), 2)`.
2. For `(s(0, 2), 2)`, the unique strict-crossing `0`-changeable step in `𝒢₁` is
   `(s(0, 1), 1) ↦ (s(0, 1), 2)`, which is NOT a valid `RelabelStep` on `𝒢₂` because
   `(s(0, 1), 2) ∈ ℰ₂` already.
3. Symmetrically, for `(s(0, 1), 0)`, the unique strict-crossing `0`-changeable step in `𝒢₁` is
   `(s(0, 2), 1) ↦ (s(0, 2), 0)`, which is NOT a valid `RelabelStep` on `𝒢₂` because
   `(s(0, 2), 0) ∈ ℰ₂` already.
4. Nevertheless `Reconfigurable diffCounterexampleG1 diffCounterexampleG2` holds (via our
   repaired early-match algorithm, in 3 steps). -/
theorem literal_difference_algorithm_counterexample :
    diffCounterexampleG1.AlwaysConnected ∧
    diffCounterexampleG2.AlwaysConnected ∧
    SameEdgeMultiplicity diffCounterexampleG1 diffCounterexampleG2 ∧
    (s((0 : Fin 3), 1), (0 : Fin 3)) ∈ diffEdges diffCounterexampleG1 diffCounterexampleG2 ∧
    (s((0 : Fin 3), 2), (2 : Fin 3)) ∈ diffEdges diffCounterexampleG1 diffCounterexampleG2 ∧
    diffCounterexampleG1.IsBridge s((0 : Fin 3), 1) (0 : Fin 3) ∧
    diffCounterexampleG1.IsBridge s((0 : Fin 3), 2) (2 : Fin 3) ∧
    (∀ H, ¬RelabelStep diffCounterexampleG2 H s((0 : Fin 3), 1) (1 : Fin 3) (2 : Fin 3)) ∧
    (∀ H, ¬RelabelStep diffCounterexampleG2 H s((0 : Fin 3), 2) (1 : Fin 3) (0 : Fin 3)) ∧
    Reconfigurable diffCounterexampleG1 diffCounterexampleG2 := by
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have hG1_0 : diffCounterexampleG1.snapshot 0 = SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)} := rfl
  have hG1_1 : diffCounterexampleG1.snapshot 1 = ⊤ := by
    simp only [diffCounterexampleG1, h10, ↓reduceIte]
  have hG1_2 : diffCounterexampleG1.snapshot 2 = SimpleGraph.fromEdgeSet {s(1, 2), s(0, 2)} := by
    simp only [diffCounterexampleG1, h20, h21, ↓reduceIte]
  have hG2_0 : diffCounterexampleG2.snapshot 0 = SimpleGraph.fromEdgeSet {s(1, 2), s(0, 2)} := rfl
  have hG2_1 : diffCounterexampleG2.snapshot 1 = ⊤ := by
    simp only [diffCounterexampleG2, h10, ↓reduceIte]
  have hG2_2 : diffCounterexampleG2.snapshot 2 = SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)} := by
    simp only [diffCounterexampleG2, h20, h21, ↓reduceIte]
  have hconn1 : diffCounterexampleG1.AlwaysConnected := by
    rw [alwaysConnected_iff]
    intro t
    fin_cases t
    · exact hG1_0 ▸ connected_path012
    · exact hG1_1 ▸ connected_top_fin3
    · exact hG1_2 ▸ connected_path120
  have hconn2 : diffCounterexampleG2.AlwaysConnected := by
    rw [alwaysConnected_iff]
    intro t
    fin_cases t
    · exact hG2_0 ▸ connected_path120
    · exact hG2_1 ▸ connected_top_fin3
    · exact hG2_2 ▸ connected_path012
  have h01_G1_0 : (s((0 : Fin 3), 1), (0 : Fin 3)) ∈ diffCounterexampleG1.edges := by
    rw [mem_edges_iff, SimpleGraph.mem_edgeSet, hG1_0, SimpleGraph.fromEdgeSet_adj]
    exact ⟨Set.mem_insert _ _, by decide⟩
  have h01_G2_0 : (s((0 : Fin 3), 1), (0 : Fin 3)) ∉ diffCounterexampleG2.edges := by
    rw [mem_edges_iff, SimpleGraph.mem_edgeSet, hG2_0, SimpleGraph.fromEdgeSet_adj]
    rintro ⟨h, _⟩
    rcases h with heq | heq <;>
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp only [Fin.reduceEq] at ha hb
  have h01_G2_2 : (s((0 : Fin 3), 1), (2 : Fin 3)) ∈ diffCounterexampleG2.edges := by
    rw [mem_edges_iff, SimpleGraph.mem_edgeSet, hG2_2, SimpleGraph.fromEdgeSet_adj]
    exact ⟨Set.mem_insert _ _, by decide⟩
  have h02_G1_2 : (s((0 : Fin 3), 2), (2 : Fin 3)) ∈ diffCounterexampleG1.edges := by
    rw [mem_edges_iff, SimpleGraph.mem_edgeSet, hG1_2, SimpleGraph.fromEdgeSet_adj]
    exact ⟨Set.mem_insert_of_mem _ (Set.mem_singleton _), by decide⟩
  have h02_G2_2 : (s((0 : Fin 3), 2), (2 : Fin 3)) ∉ diffCounterexampleG2.edges := by
    rw [mem_edges_iff, SimpleGraph.mem_edgeSet, hG2_2, SimpleGraph.fromEdgeSet_adj]
    rintro ⟨h, _⟩
    rcases h with heq | heq <;>
      rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp only [Fin.reduceEq] at ha hb
  have h02_G2_0 : (s((0 : Fin 3), 2), (0 : Fin 3)) ∈ diffCounterexampleG2.edges := by
    rw [mem_edges_iff, SimpleGraph.mem_edgeSet, hG2_0, SimpleGraph.fromEdgeSet_adj]
    exact ⟨Set.mem_insert_of_mem _ (Set.mem_singleton _), by decide⟩
  have hmult : SameEdgeMultiplicity diffCounterexampleG1 diffCounterexampleG2 := by
    classical
    rw [sameEdgeMultiplicity_iff]
    intro e
    rw [multiplicity_eq, multiplicity_eq]
    refine Finset.card_bij (fun t _ => Equiv.swap (0 : Fin 3) 2 t) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_edges_iff] at ht ⊢
      rcases (by omega : t.val = 0 ∨ t.val = 1 ∨ t.val = 2) with h | h | h
      · have ht0 : t = 0 := Fin.ext h
        subst ht0
        simpa only [Equiv.swap_apply_left, hG2_2, hG1_0] using ht
      · have ht1 : t = 1 := Fin.ext h
        subst ht1
        have hsw : Equiv.swap (0 : Fin 3) 2 1 = 1 :=
          Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
        simpa only [hsw, hG2_1, hG1_1] using ht
      · have ht2 : t = 2 := Fin.ext h
        subst ht2
        simpa only [Equiv.swap_apply_right, hG2_0, hG1_2] using ht
    · intro t₁ _ t₂ _ h
      exact (Equiv.swap (0 : Fin 3) 2).injective h
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_edges_iff] at ht
      refine ⟨Equiv.swap (0 : Fin 3) 2 t, ?_, Equiv.swap_apply_self _ _ _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_edges_iff]
      rcases (by omega : t.val = 0 ∨ t.val = 1 ∨ t.val = 2) with h | h | h
      · have ht0 : t = 0 := Fin.ext h
        subst ht0
        simpa only [Equiv.swap_apply_left, hG1_2, hG2_0] using ht
      · have ht1 : t = 1 := Fin.ext h
        subst ht1
        have hsw : Equiv.swap (0 : Fin 3) 2 1 = 1 :=
          Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
        simpa only [hsw, hG1_1, hG2_1] using ht
      · have ht2 : t = 2 := Fin.ext h
        subst ht2
        simpa only [Equiv.swap_apply_right, hG1_0, hG2_2] using ht
  have hbr1 : diffCounterexampleG1.IsBridge s((0 : Fin 3), 1) (0 : Fin 3) := by
    refine isBridge_iff.mpr ⟨h01_G1_0, SimpleGraph.isBridge_iff.mpr ?_⟩
    rintro ⟨w⟩
    cases w with
    | cons hadj _ =>
      rw [SimpleGraph.deleteEdges_adj, hG1_0, SimpleGraph.fromEdgeSet_adj] at hadj
      rcases hadj with ⟨⟨h1, _⟩, h2⟩
      rcases h1 with heq | heq
      · exact h2 heq
      · rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩ <;> simp only [Fin.reduceEq] at ha
  have hbr2 : diffCounterexampleG1.IsBridge s((0 : Fin 3), 2) (2 : Fin 3) := by
    refine isBridge_iff.mpr ⟨h02_G1_2, SimpleGraph.isBridge_iff.mpr ?_⟩
    rintro ⟨w⟩
    cases w with
    | cons hadj _ =>
      rw [SimpleGraph.deleteEdges_adj, hG1_2, SimpleGraph.fromEdgeSet_adj] at hadj
      rcases hadj with ⟨⟨h1, _⟩, h2⟩
      rcases h1 with heq | heq
      · rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨ha, _⟩ <;> simp only [Fin.reduceEq] at ha
      · exact h2 heq
  have hrec : Reconfigurable diffCounterexampleG1 diffCounterexampleG2 := by
    let M1 := diffCounterexampleG1.relabelEdge s((0 : Fin 3), 1) 1 2
    let M2 := M1.relabelEdge s((0 : Fin 3), 2) 2 0
    have hM1_0 : M1.snapshot 0 = SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)} := by
      rw [snapshot_relabelEdge_other _ _ (by decide) (by decide), hG1_0]
    have hM1_1 : M1.snapshot 1 = SimpleGraph.fromEdgeSet {s(1, 2), s(0, 2)} := by
      rw [snapshot_relabelEdge_src _ _ (by decide), hG1_1]
      ext a b
      rw [SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, SimpleGraph.fromEdgeSet_adj]
      fin_cases a <;> fin_cases b <;> decide
    have hM1_2 : M1.snapshot 2 = ⊤ := by
      rw [snapshot_relabelEdge_dst _ _ (by decide), hG1_2]
      ext a b
      rw [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, SimpleGraph.fromEdgeSet_adj,
        SimpleGraph.top_adj]
      fin_cases a <;> fin_cases b <;> decide
    have hM2_0 : M2.snapshot 0 = ⊤ := by
      rw [snapshot_relabelEdge_dst _ _ (by decide), hM1_0]
      ext a b
      rw [SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, SimpleGraph.fromEdgeSet_adj,
        SimpleGraph.top_adj]
      fin_cases a <;> fin_cases b <;> decide
    have hM2_1 : M2.snapshot 1 = SimpleGraph.fromEdgeSet {s(1, 2), s(0, 2)} := by
      rw [snapshot_relabelEdge_other _ _ (by decide) (by decide), hM1_1]
    have hM2_2 : M2.snapshot 2 = SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)} := by
      rw [snapshot_relabelEdge_src _ _ (by decide), hM1_2]
      ext a b
      rw [SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, SimpleGraph.fromEdgeSet_adj]
      fin_cases a <;> fin_cases b <;> decide
    have hr1 : RelabelStep diffCounterexampleG1 M1 s((0 : Fin 3), 1) 1 2 := by
      refine relabelStep_iff.mpr ⟨?_, ?_, rfl⟩
      · rw [mem_edges_iff, SimpleGraph.mem_edgeSet, hG1_1, SimpleGraph.top_adj]
        decide
      · rw [mem_edges_iff, SimpleGraph.mem_edgeSet, hG1_2, SimpleGraph.fromEdgeSet_adj]
        rintro ⟨h, _⟩
        rcases h with heq | heq <;>
          rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp only [Fin.reduceEq] at ha hb
    have hM1_conn : M1.AlwaysConnected := by
      rw [alwaysConnected_iff]
      intro t
      fin_cases t
      · exact hM1_0 ▸ connected_path012
      · exact hM1_1 ▸ connected_path120
      · exact hM1_2 ▸ connected_top_fin3
    have hr2 : RelabelStep M1 M2 s((0 : Fin 3), 2) 2 0 := by
      refine relabelStep_iff.mpr ⟨?_, ?_, rfl⟩
      · rw [mem_edges_iff, SimpleGraph.mem_edgeSet, hM1_2, SimpleGraph.top_adj]
        decide
      · rw [mem_edges_iff, SimpleGraph.mem_edgeSet, hM1_0, SimpleGraph.fromEdgeSet_adj]
        rintro ⟨h, _⟩
        rcases h with heq | heq <;>
          rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp only [Fin.reduceEq] at ha hb
    have hM2_conn : M2.AlwaysConnected := by
      rw [alwaysConnected_iff]
      intro t
      fin_cases t
      · exact hM2_0 ▸ connected_top_fin3
      · exact hM2_1 ▸ connected_path120
      · exact hM2_2 ▸ connected_path012
    have hr3 : RelabelStep M2 diffCounterexampleG2 s((0 : Fin 3), 1) 0 1 := by
      refine relabelStep_iff.mpr ⟨?_, ?_, ?_⟩
      · rw [mem_edges_iff, SimpleGraph.mem_edgeSet, hM2_0, SimpleGraph.top_adj]
        decide
      · rw [mem_edges_iff, SimpleGraph.mem_edgeSet, hM2_1, SimpleGraph.fromEdgeSet_adj]
        rintro ⟨h, _⟩
        rcases h with heq | heq <;>
          rcases Sym2.eq_iff.mp heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp only [Fin.reduceEq] at ha hb
      · ext t a b
        rcases (by omega : t.val = 0 ∨ t.val = 1 ∨ t.val = 2) with h | h | h
        · have ht0 : t = 0 := Fin.ext h
          subst ht0
          rw [snapshot_relabelEdge_src _ _ (by decide), hM2_0, hG2_0,
            SimpleGraph.deleteEdges_adj, SimpleGraph.top_adj, SimpleGraph.fromEdgeSet_adj]
          fin_cases a <;> fin_cases b <;> decide
        · have ht1 : t = 1 := Fin.ext h
          subst ht1
          rw [snapshot_relabelEdge_dst _ _ (by decide), hM2_1, hG2_1,
            SimpleGraph.sup_adj, SimpleGraph.fromEdgeSet_adj, SimpleGraph.fromEdgeSet_adj,
            SimpleGraph.top_adj]
          fin_cases a <;> fin_cases b <;> decide
        · have ht2 : t = 2 := Fin.ext h
          subst ht2
          rw [snapshot_relabelEdge_other _ _ (by decide) (by decide), hM2_2, hG2_2]
    have hstep1 : ValidStep diffCounterexampleG1 M1 := ValidStep.of_relabelStep hconn1 hM1_conn hr1
    have hstep2 : ValidStep M1 M2 := ValidStep.of_relabelStep hM1_conn hM2_conn hr2
    have hstep3 : ValidStep M2 diffCounterexampleG2 := ValidStep.of_relabelStep hM2_conn hconn2 hr3
    exact reconfigurable_iff.mpr ⟨_, ValidReconfSeq.cons hstep1
      (ValidReconfSeq.cons hstep2 (validReconfSeq_pair hstep3))⟩
  refine ⟨hconn1, hconn2, hmult, mem_diffEdges.mpr ⟨h01_G1_0, h01_G2_0⟩,
    mem_diffEdges.mpr ⟨h02_G1_2, h02_G2_2⟩, hbr1, hbr2,
    fun _ hr => hr.notMem_dst h01_G2_2, fun _ hr => hr.notMem_dst h02_G2_0, hrec⟩

/-! ### Non-Vacuity Witness (Negative Always-Connected Instance, Figure 1.2 Style) -/

/-- Negative non-vacuity witness (Figure 1.2 style): two 4-vertex, 2-snapshot always-connected
temporal graphs with equal edge multiplicities where every snapshot is a spanning tree (path),
so every edge is a bridge and no valid reconfiguration sequence exists. -/
def unreconfigurableWitnessG1 : TemporalGraph (Fin 4) 2 where
  snapshot t :=
    if t = 0 then SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3)}
    else SimpleGraph.fromEdgeSet {s(0, 2), s(2, 1), s(1, 3)}

/-- Target graph swapping the two snapshots of `unreconfigurableWitnessG1`. -/
def unreconfigurableWitnessG2 : TemporalGraph (Fin 4) 2 where
  snapshot t :=
    if t = 0 then SimpleGraph.fromEdgeSet {s(0, 2), s(2, 1), s(1, 3)}
    else SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3)}

/-- `unreconfigurableWitnessG1` and `unreconfigurableWitnessG2` are distinct, always-connected,
have identical edge multiplicities, and admit NO valid reconfiguration sequence. -/
theorem nonVacuity_unreconfigurable_example :
    unreconfigurableWitnessG1.AlwaysConnected ∧
    unreconfigurableWitnessG2.AlwaysConnected ∧
    SameEdgeMultiplicity unreconfigurableWitnessG1 unreconfigurableWitnessG2 ∧
    unreconfigurableWitnessG1 ≠ unreconfigurableWitnessG2 ∧
    ¬Reconfigurable unreconfigurableWitnessG1 unreconfigurableWitnessG2 := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hU1_0 : unreconfigurableWitnessG1.snapshot 0 =
      SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3)} := rfl
  have hU1_1 : unreconfigurableWitnessG1.snapshot 1 =
      SimpleGraph.fromEdgeSet {s(0, 2), s(2, 1), s(1, 3)} := by
    simp only [unreconfigurableWitnessG1, h10, ↓reduceIte]
  have hU2_0 : unreconfigurableWitnessG2.snapshot 0 =
      SimpleGraph.fromEdgeSet {s(0, 2), s(2, 1), s(1, 3)} := rfl
  have hU2_1 : unreconfigurableWitnessG2.snapshot 1 =
      SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3)} := by
    simp only [unreconfigurableWitnessG2, h10, ↓reduceIte]
  have htree0 : (SimpleGraph.fromEdgeSet
      ({s((0 : Fin 4), 1), s(1, 2), s(2, 3)} : Set (Sym2 (Fin 4)))).Connected := by
    have h01 : (SimpleGraph.fromEdgeSet
        ({s((0 : Fin 4), 1), s(1, 2), s(2, 3)} : Set (Sym2 (Fin 4)))).Adj 0 1 := by
      rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert _ _, by decide⟩
    have h12 : (SimpleGraph.fromEdgeSet
        ({s((0 : Fin 4), 1), s(1, 2), s(2, 3)} : Set (Sym2 (Fin 4)))).Adj 1 2 := by
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨Set.mem_insert_of_mem _ (Set.mem_insert _ _), by decide⟩
    have h23 : (SimpleGraph.fromEdgeSet
        ({s((0 : Fin 4), 1), s(1, 2), s(2, 3)} : Set (Sym2 (Fin 4)))).Adj 2 3 := by
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)), by decide⟩
    refine { preconnected := fun a b => ?_, nonempty := ⟨0⟩ }
    have hr : ∀ x : Fin 4, (SimpleGraph.fromEdgeSet
        ({s((0 : Fin 4), 1), s(1, 2), s(2, 3)} : Set (Sym2 (Fin 4)))).Reachable 0 x := by
      intro x
      fin_cases x
      · exact SimpleGraph.Reachable.refl 0
      · exact h01.reachable
      · exact h01.reachable.trans h12.reachable
      · exact (h01.reachable.trans h12.reachable).trans h23.reachable
    exact (hr a).symm.trans (hr b)
  have htree1 : (SimpleGraph.fromEdgeSet
      ({s((0 : Fin 4), 2), s(2, 1), s(1, 3)} : Set (Sym2 (Fin 4)))).Connected := by
    have h02 : (SimpleGraph.fromEdgeSet
        ({s((0 : Fin 4), 2), s(2, 1), s(1, 3)} : Set (Sym2 (Fin 4)))).Adj 0 2 := by
      rw [SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert _ _, by decide⟩
    have h21 : (SimpleGraph.fromEdgeSet
        ({s((0 : Fin 4), 2), s(2, 1), s(1, 3)} : Set (Sym2 (Fin 4)))).Adj 2 1 := by
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨Set.mem_insert_of_mem _ (Set.mem_insert _ _), by decide⟩
    have h13 : (SimpleGraph.fromEdgeSet
        ({s((0 : Fin 4), 2), s(2, 1), s(1, 3)} : Set (Sym2 (Fin 4)))).Adj 1 3 := by
      rw [SimpleGraph.fromEdgeSet_adj]
      exact ⟨Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_singleton _)), by decide⟩
    refine { preconnected := fun a b => ?_, nonempty := ⟨0⟩ }
    have hr : ∀ x : Fin 4, (SimpleGraph.fromEdgeSet
        ({s((0 : Fin 4), 2), s(2, 1), s(1, 3)} : Set (Sym2 (Fin 4)))).Reachable 0 x := by
      intro x
      fin_cases x
      · exact SimpleGraph.Reachable.refl 0
      · exact h02.reachable.trans h21.reachable
      · exact h02.reachable
      · exact (h02.reachable.trans h21.reachable).trans h13.reachable
    exact (hr a).symm.trans (hr b)
  have hconn1 : unreconfigurableWitnessG1.AlwaysConnected := by
    rw [alwaysConnected_iff]
    intro t
    fin_cases t
    · exact hU1_0 ▸ htree0
    · exact hU1_1 ▸ htree1
  have hconn2 : unreconfigurableWitnessG2.AlwaysConnected := by
    rw [alwaysConnected_iff]
    intro t
    fin_cases t
    · exact hU2_0 ▸ htree1
    · exact hU2_1 ▸ htree0
  have hmult : SameEdgeMultiplicity unreconfigurableWitnessG1 unreconfigurableWitnessG2 := by
    classical
    rw [sameEdgeMultiplicity_iff]
    intro e
    rw [multiplicity_eq, multiplicity_eq]
    refine Finset.card_bij (fun t _ => Equiv.swap (0 : Fin 2) 1 t) ?_ ?_ ?_
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_edges_iff] at ht ⊢
      rcases (by omega : t.val = 0 ∨ t.val = 1) with h | h
      · have ht0 : t = 0 := Fin.ext h
        subst ht0
        simpa only [Equiv.swap_apply_left, hU2_1, hU1_0] using ht
      · have ht1 : t = 1 := Fin.ext h
        subst ht1
        simpa only [Equiv.swap_apply_right, hU2_0, hU1_1] using ht
    · intro t₁ _ t₂ _ h
      exact (Equiv.swap (0 : Fin 2) 1).injective h
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_edges_iff] at ht
      refine ⟨Equiv.swap (0 : Fin 2) 1 t, ?_, Equiv.swap_apply_self _ _ _⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_edges_iff]
      rcases (by omega : t.val = 0 ∨ t.val = 1) with h | h
      · have ht0 : t = 0 := Fin.ext h
        subst ht0
        simpa only [Equiv.swap_apply_left, hU1_1, hU2_0] using ht
      · have ht1 : t = 1 := Fin.ext h
        subst ht1
        simpa only [Equiv.swap_apply_right, hU1_0, hU2_1] using ht
  have hne : unreconfigurableWitnessG1 ≠ unreconfigurableWitnessG2 := by
    intro heq
    have h01 : (unreconfigurableWitnessG1.snapshot 0).Adj 0 1 := by
      rw [hU1_0, SimpleGraph.fromEdgeSet_adj]; exact ⟨Set.mem_insert _ _, by decide⟩
    rw [heq, hU2_0, SimpleGraph.fromEdgeSet_adj] at h01
    rcases h01.1 with h | h | h <;>
      rcases Sym2.eq_iff.mp h with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp only [Fin.reduceEq] at ha hb
  have hno_step : ∀ G', ¬ValidStep unreconfigurableWitnessG1 G' := by
    classical
    intro G' hstep
    rcases validStep_iff_nonBridge.mp hstep with ⟨_, e, t, t', _, hnb⟩
    have hconn_del : ((unreconfigurableWitnessG1.snapshot t).deleteEdges {e}).Connected :=
      (connected_deleteEdges_iff_not_isBridge hconn1 hnb.mem_edges).mpr hnb.not_isBridge
    have hcard_del : Fintype.card (Fin 4) ≤
        ((unreconfigurableWitnessG1.snapshot t).deleteEdges {e}).edgeFinset.card + 1 := by
      obtain ⟨H, hHle, hHtree⟩ := hconn_del.exists_isTree_le
      have hHcard : H.edgeFinset.card + 1 = Fintype.card (Fin 4) := hHtree.card_edgeFinset
      have hle : H.edgeFinset.card ≤
          ((unreconfigurableWitnessG1.snapshot t).deleteEdges {e}).edgeFinset.card :=
        Finset.card_le_card (SimpleGraph.edgeFinset_mono hHle)
      omega
    have hcard_orig : (unreconfigurableWitnessG1.snapshot t).edgeFinset.card ≤ 3 := by
      fin_cases t
      · have hsub : (unreconfigurableWitnessG1.snapshot 0).edgeFinset ⊆
            {s((0 : Fin 4), 1), s(1, 2), s(2, 3)} := by
          intro f hf
          rw [SimpleGraph.mem_edgeFinset, hU1_0, SimpleGraph.edgeSet_fromEdgeSet] at hf
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hf.1
        exact (Finset.card_le_card hsub).trans (by decide)
      · have hsub : (unreconfigurableWitnessG1.snapshot 1).edgeFinset ⊆
            {s((0 : Fin 4), 2), s(2, 1), s(1, 3)} := by
          intro f hf
          rw [SimpleGraph.mem_edgeFinset, hU1_1, SimpleGraph.edgeSet_fromEdgeSet] at hf
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hf.1
        exact (Finset.card_le_card hsub).trans (by decide)
    have hcard_eq : ((unreconfigurableWitnessG1.snapshot t).deleteEdges {e}).edgeFinset =
        (unreconfigurableWitnessG1.snapshot t).edgeFinset.erase e := by
      ext f
      simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff,
        Set.mem_singleton_iff, Finset.mem_erase, and_comm]
    have he_mem : e ∈ (unreconfigurableWitnessG1.snapshot t).edgeFinset :=
      SimpleGraph.mem_edgeFinset.mpr (mem_edges_iff.mp hnb.mem_edges)
    have hcard_erase : ((unreconfigurableWitnessG1.snapshot t).edgeFinset.erase e).card + 1 =
        (unreconfigurableWitnessG1.snapshot t).edgeFinset.card :=
      Finset.card_erase_add_one he_mem
    have hfin4 : Fintype.card (Fin 4) = 4 := Fintype.card_fin 4
    rw [hcard_eq] at hcard_del
    omega
  have hnot_rec : ¬Reconfigurable unreconfigurableWitnessG1 unreconfigurableWitnessG2 := by
    intro hrec
    rcases reconfigurable_iff.mp hrec with ⟨seq, hseq⟩
    by_cases hlen : seq.length ≤ 1
    · have h0 : seqLength seq = 0 := by rw [seqLength_eq]; omega
      exact hne (hseq.eq_of_seqLength_zero h0)
    · have hstep0 := hseq.step 0 (by omega)
      rw [hseq.getElem_zero] at hstep0
      exact hno_step _ hstep0
  exact ⟨hconn1, hconn2, hmult, hne, hnot_rec⟩

end TemporalGraph

end Papers.arxiv_2510_15593
