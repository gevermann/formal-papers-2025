module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Simon
   MacLean, "Bell coloring graphs: realizability and reconstruction", arXiv:2512.10177 (v1),
   https://arxiv.org/abs/2512.10177. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Perfection
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Papers.arxiv_2512_10177.Defs
public import Papers.arxiv_2512_10177.CliqueTheorem
import Mathlib.Tactic.FinCases
import Papers.arxiv_2512_10177.CliqueClassification
import Papers.arxiv_2512_10177.CliqueExtension
import Papers.arxiv_2512_10177.DoubleEdgesAndExamples

/-!
# Forbidden Induced Subgraphs and Non-Realizable Graphs for Bell Coloring Graphs

This module formalizes Section 3.2 of `arXiv:2512.10177v1` on forbidden induced subgraphs and
non-realizability results for Bell coloring graphs:
- `isEmpty_bellGraph_iso_diamondGraph` and `isEmpty_bellGraph_iso_completeGraph_four_deleteEdges`
  (`thm:K4-e`): the diamond graph `K₄ - e` is not isomorphic to `bellGraph G k` for any `G` and
  `k`;
- `diamondGraph_isIndContained_bellGraph_bot_three`: `K₄ - e` nonetheless occurs as an induced
  subgraph of `bellGraph (⊥ : SimpleGraph (Fin 3)) 3 ≃g K₅ - e`;
- `isEmpty_embedding_completeGraph_six_deleteEdges` and
  `not_isIndContained_completeGraph_deleteEdges` (`thm:forbidden`): `K₆ - e` and hence `Kₙ - e`
  for all `n ≥ 6` are forbidden induced subgraphs of `bellGraph G k`;
- `k7MinusK22` and `not_isIndContained_k7MinusK22`: `K₇ - K₂,₂` (two copies of `K₅` sharing a
  triangle) is not an induced subgraph of any `bellGraph G k`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_10177

open SimpleGraph

/-! ### Internal Multiset and Graph Helpers -/

private theorem pairwise_disjoint_cons {α : Type*} [GeneralizedBooleanAlgebra α]
    {a : α} {m : Multiset α} :
    (a ::ₘ m).Pairwise Disjoint ↔ m.Pairwise Disjoint ∧ ∀ b ∈ m, Disjoint a b := by
  constructor
  · rintro ⟨l, hl, hp⟩
    have ha : a ∈ l := Multiset.mem_coe.mp (hl ▸ Multiset.mem_cons_self a m)
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem ha
    rw [List.pairwise_append] at hp; obtain ⟨hp₁, hp₂, hp₁₂⟩ := hp
    rw [List.pairwise_cons] at hp₂
    have hm : m = ↑(l₁ ++ l₂) := by
      classical
      refine (Multiset.cons_inj_right a).mp ?_
      rw [hl, ← Multiset.coe_add, ← Multiset.cons_coe, Multiset.add_cons, Multiset.coe_add]
    subst hm
    refine ⟨⟨l₁ ++ l₂, rfl, List.pairwise_append.mpr ⟨hp₁, hp₂.2,
      fun x hx y hy ↦ hp₁₂ x hx y (List.mem_cons_of_mem a hy)⟩⟩, fun b hb ↦ ?_⟩
    rcases List.mem_append.mp (Multiset.mem_coe.mp hb) with hb | hb
    · exact (hp₁₂ b hb a List.mem_cons_self).symm
    · exact hp₂.1 b hb
  · rintro ⟨⟨l, rfl, hp⟩, hdisj⟩
    exact ⟨a :: l, rfl, List.pairwise_cons.mpr ⟨fun b hb ↦ hdisj b (Multiset.mem_coe.mpr hb), hp⟩⟩

private theorem adjAt_pair_empty_of_ne_sing {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {u v : V} (huv : u ≠ v) {R : Multiset (Set V)}
    {P_pair P_sing Q : StablePartition G k}
    (hpair : P_pair.parts = ({u, v} : Set V) ::ₘ ∅ ::ₘ R)
    (hsing : P_sing.parts = ({u} : Set V) ::ₘ ({v} : Set V) ::ₘ R)
    (hu : AdjAt G k u P_pair Q) (hne : Q ≠ P_sing) :
    ∃ (A : Set V) (R' : Multiset (Set V)), A.Nonempty ∧ R = A ::ₘ R' ∧
      Q.parts = ({v} : Set V) ::ₘ ∅ ::ₘ insert u A ::ₘ R' := by
  obtain ⟨V₁, V₂, R₀, _, hu1, _, hP, hQ⟩ := adjAt_iff_exists_parts.mp hu
  have hpart : P_pair.partOf u = ({u, v} : Set V) :=
    P_pair.partOf_eq_of_mem (hpair ▸ Multiset.mem_cons_self _ _) (Set.mem_insert u {v})
  have hins : insert u V₁ = ({u, v} : Set V) :=
    (P_pair.partOf_eq_of_mem (hP ▸ Multiset.mem_cons_self _ _) (Set.mem_insert u V₁)).symm.trans
      hpart
  have hV1 : V₁ = {v} := by
    have hdiff := congr_arg (· \ {u}) hins
    rw [Set.insert_sdiff_self_of_notMem hu1, Set.insert_sdiff_self_of_notMem huv] at hdiff
    exact hdiff
  subst hV1
  have hVR : V₂ ::ₘ R₀ = ∅ ::ₘ R :=
    (Multiset.cons_inj_right ({u, v} : Set V)).mp (by rw [← hins, ← hP, hpair])
  have hV2mem : V₂ ∈ (∅ ::ₘ R : Multiset (Set V)) := hVR ▸ Multiset.mem_cons_self _ _
  rcases Multiset.mem_cons.mp hV2mem with rfl | hV2R
  · have hR₀ : R₀ = R := (Multiset.cons_inj_right (∅ : Set V)).mp hVR
    have hQeq : Q.parts = ({u} : Set V) ::ₘ ({v} : Set V) ::ₘ R := by
      rw [hQ, hR₀, Multiset.cons_swap]; congr 1; ext x; simp
    exact absurd (StablePartition.ext (hQeq.trans hsing.symm)) hne
  · obtain ⟨R', rfl⟩ := Multiset.exists_cons_of_mem hV2R
    have hV2ne : V₂.Nonempty := by
      rw [Set.nonempty_iff_ne_empty]; rintro rfl
      have hR₀ : R₀ = ∅ ::ₘ R' := (Multiset.cons_inj_right (∅ : Set V)).mp hVR
      have hQeq : Q.parts = ({u} : Set V) ::ₘ ({v} : Set V) ::ₘ ∅ ::ₘ R' := by
        rw [hQ, hR₀, Multiset.cons_swap]; congr 1; ext x; simp
      exact hne (StablePartition.ext (hQeq.trans hsing.symm))
    have hR₀ : R₀ = ∅ ::ₘ R' :=
      (Multiset.cons_inj_right V₂).mp (hVR.trans (Multiset.cons_swap ∅ V₂ R'))
    exact ⟨V₂, R', hV2ne, rfl, by rw [hQ, hR₀, Multiset.cons_swap (insert u V₂) ∅]⟩

private theorem not_isTTriangle_of_diamond_iso {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (e : bellGraph G k ≃g diamondGraph) (a b c d : Fin 4)
    (hda : d ≠ a) (hnadj : ¬ diamondGraph.Adj a d)
    (hfull : ∀ x : Fin 4, x = a ∨ x = b ∨ x = c ∨ x = d) :
    ¬ IsTTriangle ({e.symm a, e.symm b, e.symm c} : Set (StablePartition G k)) := by
  intro ht
  obtain ⟨Q, hQnot, hfus⟩ := exists_fusedTTetrahedron_of_isTTriangle ht
  have hi : e Q ≠ a ∧ e Q ≠ b ∧ e Q ≠ c := by
    refine ⟨fun h ↦ hQnot ?_, fun h ↦ hQnot ?_, fun h ↦ hQnot ?_⟩
    · rw [← e.symm_apply_apply Q, h]; simp
    · rw [← e.symm_apply_apply Q, h]; simp
    · rw [← e.symm_apply_apply Q, h]; simp
  have heQ : e Q = d := by
    rcases hfull (e Q) with h | h | h | h
    · exact absurd h hi.1
    · exact absurd h hi.2.1
    · exact absurd h hi.2.2
    · exact h
  have hQd : Q = e.symm d := by rw [← e.symm_apply_apply Q, heQ]
  have hadj : (bellGraph G k).Adj (e.symm a) Q :=
    (isFusedTTetrahedron_iff.mp hfus).1 (Set.mem_insert_of_mem Q (Set.mem_insert _ _))
      (Set.mem_insert Q _) (fun h ↦ hda (e.symm.injective (h.trans hQd)).symm)
  rw [hQd, e.symm.map_adj_iff] at hadj
  exact hnadj hadj

private theorem exists_fifth_of_double_edge_parts {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {Q₁ Q₂ Q₃ Q₄ : StablePartition G k} {u v : V} {R : Multiset (Set V)}
    (huv : u ≠ v) (hRuv : ∀ s ∈ R, u ∉ s ∧ v ∉ s)
    (hQ2 : Q₂.parts = ({u, v} : Set V) ::ₘ ∅ ::ₘ R)
    (hQ3 : Q₃.parts = ({u} : Set V) ::ₘ ({v} : Set V) ::ₘ R)
    (h13 : Q₁ ≠ Q₃) (h43 : Q₄ ≠ Q₃)
    (hu12 : AdjAt G k u Q₁ Q₂) (hv24 : AdjAt G k v Q₂ Q₄) :
    ∃ P₅ : StablePartition G k, P₅ ≠ Q₁ ∧ P₅ ≠ Q₂ ∧ P₅ ≠ Q₃ ∧ P₅ ≠ Q₄ := by
  classical
  obtain ⟨A, R_A, hAne, hRA, hQ1⟩ :=
    adjAt_pair_empty_of_ne_sing huv hQ2 hQ3 hu12.symm h13
  have hQ2' : Q₂.parts = ({v, u} : Set V) ::ₘ ∅ ::ₘ R := by rw [hQ2, Set.pair_comm]
  have hQ3' : Q₃.parts = ({v} : Set V) ::ₘ ({u} : Set V) ::ₘ R := by
    rw [hQ3, Multiset.cons_swap]
  obtain ⟨B, R_B, hBne, hRB, hQ4⟩ :=
    adjAt_pair_empty_of_ne_sing huv.symm hQ2' hQ3' hv24 h43
  have hcR : R.card + 2 = k := by
    have hc := Q₂.card_parts; rw [hQ2, Multiset.card_cons, Multiset.card_cons] at hc; exact hc
  have hpR : R.Pairwise Disjoint :=
    (pairwise_disjoint_cons.mp (pairwise_disjoint_cons.mp (hQ2 ▸ Q₂.pairwise_disjoint)).1).1
  have huv_notadj : ¬ G.Adj u v :=
    Q₂.not_adj_of_mem_same_part (hQ2 ▸ Multiset.mem_cons_self _ _)
      (Set.mem_insert u {v}) (Set.mem_insert_of_mem u rfl)
  have hA_ind : G.IsIndepSet (insert u A) := Q₁.isIndepSet_of_mem
    (hQ1 ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
  have hB_ind : G.IsIndepSet (insert v B) := Q₄.isIndepSet_of_mem
    (hQ4 ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)))
  have huA : u ∉ A := (hRuv A (hRA ▸ Multiset.mem_cons_self _ _)).1
  have hvA : v ∉ A := (hRuv A (hRA ▸ Multiset.mem_cons_self _ _)).2
  have huB : u ∉ B := (hRuv B (hRB ▸ Multiset.mem_cons_self _ _)).1
  have hvB : v ∉ B := (hRuv B (hRB ▸ Multiset.mem_cons_self _ _)).2
  have hQ1v : Q₁.partOf v = {v} :=
    Q₁.partOf_eq_of_mem (hQ1 ▸ Multiset.mem_cons_self _ _) rfl
  have hQ2u : Q₂.partOf u = {u, v} :=
    Q₂.partOf_eq_of_mem (hQ2 ▸ Multiset.mem_cons_self _ _) (Set.mem_insert u {v})
  have hQ3u : Q₃.partOf u = {u} :=
    Q₃.partOf_eq_of_mem (hQ3 ▸ Multiset.mem_cons_self _ _) rfl
  have hQ4u : Q₄.partOf u = {u} :=
    Q₄.partOf_eq_of_mem (hQ4 ▸ Multiset.mem_cons_self _ _) rfl
  by_cases hAB : A = B
  · subst hAB
    have hRA_pair := pairwise_disjoint_cons.mp (hRA ▸ hpR)
    have hRA_uv : ∀ s ∈ R_A, u ∉ s ∧ v ∉ s :=
      fun s hs ↦ hRuv s (hRA ▸ Multiset.mem_cons_of_mem hs)
    have hcard_RA : R_A.card + 3 = k := by
      have hcA : R.card = R_A.card + 1 := by rw [hRA, Multiset.card_cons]
      omega
    let P₅ : StablePartition G k :=
      { parts := insert u (insert v A) ::ₘ (∅ : Set V) ::ₘ (∅ : Set V) ::ₘ R_A
        card_parts := by rw [Multiset.card_cons, Multiset.card_cons, Multiset.card_cons]; omega
        pairwise_disjoint := by
          rw [pairwise_disjoint_cons]
          refine ⟨pairwise_disjoint_cons.mpr ⟨pairwise_disjoint_cons.mpr
            ⟨hRA_pair.1, fun _ _ ↦ disjoint_bot_left⟩, fun _ _ ↦ disjoint_bot_left⟩,
            fun s hs ↦ ?_⟩
          rcases Multiset.mem_cons.mp hs with rfl | hs
          · exact disjoint_bot_right
          · rcases Multiset.mem_cons.mp hs with rfl | hs
            · exact disjoint_bot_right
            · exact Set.disjoint_insert_left.mpr ⟨(hRA_uv s hs).1,
                Set.disjoint_insert_left.mpr ⟨(hRA_uv s hs).2, hRA_pair.2 s hs⟩⟩
        exists_mem := fun x ↦ by
          obtain ⟨s, hs, hxs⟩ := Q₂.exists_mem x
          rw [hQ2, Multiset.mem_cons, Multiset.mem_cons, hRA, Multiset.mem_cons] at hs
          rcases hs with hs | hs | hs | hs
          · rw [hs] at hxs
            rcases hxs with hxu | hxv
            · rw [hxu]; exact ⟨insert u (insert v A), Multiset.mem_cons_self _ _,
                Set.mem_insert u _⟩
            · rw [Set.mem_singleton_iff.mp hxv]; exact ⟨insert u (insert v A),
                Multiset.mem_cons_self _ _, Set.mem_insert_of_mem u (Set.mem_insert v A)⟩
          · rw [hs] at hxs; exact False.elim hxs
          · rw [hs] at hxs; exact ⟨insert u (insert v A), Multiset.mem_cons_self _ _,
              Set.mem_insert_of_mem u (Set.mem_insert_of_mem v hxs)⟩
          · exact ⟨s, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
              (Multiset.mem_cons_of_mem hs)), hxs⟩
        isIndepSet_of_mem := fun {s} hs ↦ by
          rw [Multiset.mem_cons, Multiset.mem_cons, Multiset.mem_cons] at hs
          rcases hs with rfl | rfl | rfl | hs
          · intro x hx y hy hxy
            rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
            · exact absurd rfl hxy
            · exact huv_notadj
            · exact hA_ind (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hy) hxy
            · exact fun h ↦ huv_notadj h.symm
            · exact absurd rfl hxy
            · exact hB_ind (Set.mem_insert _ _) (Set.mem_insert_of_mem _ hy) hxy
            · exact hA_ind (Set.mem_insert_of_mem _ hx) (Set.mem_insert _ _) hxy
            · exact hB_ind (Set.mem_insert_of_mem _ hx) (Set.mem_insert _ _) hxy
            · exact Q₂.isIndepSet_of_mem (hQ2 ▸ Multiset.mem_cons_of_mem
                (Multiset.mem_cons_of_mem (hRA ▸ Multiset.mem_cons_self _ _))) hx hy hxy
          · exact Set.pairwise_empty _
          · exact Set.pairwise_empty _
          · exact Q₂.isIndepSet_of_mem (hQ2 ▸ Multiset.mem_cons_of_mem
              (Multiset.mem_cons_of_mem (hRA ▸ Multiset.mem_cons_of_mem hs))) }
    have hP5u : P₅.partOf u = insert u (insert v A) :=
      P₅.partOf_eq_of_mem (Multiset.mem_cons_self _ _) (Set.mem_insert u _)
    have hP5v : P₅.partOf v = insert u (insert v A) := P₅.partOf_eq_of_mem
      (Multiset.mem_cons_self _ _) (Set.mem_insert_of_mem u (Set.mem_insert v A))
    obtain ⟨a, ha⟩ := hAne
    refine ⟨P₅,
      fun h ↦ huv (Set.mem_singleton_iff.mp (hQ1v ▸ h ▸ hP5v ▸ Set.mem_insert u _)),
      fun h ↦ (hQ2u ▸ h ▸ hP5u ▸ Set.mem_insert_of_mem u (Set.mem_insert_of_mem v ha)).elim
        (fun h' ↦ huA (h' ▸ ha)) (fun h' ↦ hvA (Set.mem_singleton_iff.mp h' ▸ ha)),
      fun h ↦ huv (Set.mem_singleton_iff.mp
        (hQ3u ▸ h ▸ hP5u ▸ Set.mem_insert_of_mem u (Set.mem_insert v A))).symm,
      fun h ↦ huv (Set.mem_singleton_iff.mp
        (hQ4u ▸ h ▸ hP5u ▸ Set.mem_insert_of_mem u (Set.mem_insert v A))).symm⟩
  · have hB_RA : B ∈ R_A :=
      (Multiset.mem_cons.mp (hRA ▸ hRB ▸ Multiset.mem_cons_self _ _)).resolve_left
        (Ne.symm hAB)
    obtain ⟨R_AB, hR_AB⟩ := Multiset.exists_cons_of_mem hB_RA
    have hR_eq : R = A ::ₘ B ::ₘ R_AB := hRA.trans (by rw [hR_AB])
    have hpRA := pairwise_disjoint_cons.mp (hRA ▸ hpR)
    have hdisjAB : Disjoint A B := hpRA.2 B hB_RA
    have hpRAB := pairwise_disjoint_cons.mp (hR_AB ▸ hpRA.1)
    have hdisj_RAB_A : ∀ s ∈ R_AB, Disjoint A s :=
      fun s hs ↦ hpRA.2 s (hR_AB ▸ Multiset.mem_cons_of_mem hs)
    have hRAB_uv : ∀ s ∈ R_AB, u ∉ s ∧ v ∉ s :=
      fun s hs ↦ hRuv s (hR_eq ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hs))
    have hcard_RAB : R_AB.card + 4 = k := by
      have hcR' : R.card = R_AB.card + 2 := by
        rw [hR_eq, Multiset.card_cons, Multiset.card_cons]
      omega
    let P₅ : StablePartition G k :=
      { parts := insert u A ::ₘ insert v B ::ₘ (∅ : Set V) ::ₘ (∅ : Set V) ::ₘ R_AB
        card_parts := by rw [Multiset.card_cons, Multiset.card_cons, Multiset.card_cons,
          Multiset.card_cons]; omega
        pairwise_disjoint := by
          rw [pairwise_disjoint_cons]
          refine ⟨pairwise_disjoint_cons.mpr ⟨pairwise_disjoint_cons.mpr
            ⟨pairwise_disjoint_cons.mpr ⟨hpRAB.1, fun _ _ ↦ disjoint_bot_left⟩,
              fun _ _ ↦ disjoint_bot_left⟩, fun s hs ↦ ?_⟩, fun s hs ↦ ?_⟩
          · rcases Multiset.mem_cons.mp hs with rfl | hs
            · exact disjoint_bot_right
            · rcases Multiset.mem_cons.mp hs with rfl | hs
              · exact disjoint_bot_right
              · exact Set.disjoint_insert_left.mpr ⟨(hRAB_uv s hs).2, hpRAB.2 s hs⟩
          · rcases Multiset.mem_cons.mp hs with rfl | hs
            · exact Set.disjoint_insert_left.mpr ⟨fun h ↦ h.elim huv huB,
                Set.disjoint_insert_right.mpr ⟨hvA, hdisjAB⟩⟩
            · rcases Multiset.mem_cons.mp hs with rfl | hs
              · exact disjoint_bot_right
              · rcases Multiset.mem_cons.mp hs with rfl | hs
                · exact disjoint_bot_right
                · exact Set.disjoint_insert_left.mpr ⟨(hRAB_uv s hs).1, hdisj_RAB_A s hs⟩
        exists_mem := fun x ↦ by
          obtain ⟨s, hs, hxs⟩ := Q₂.exists_mem x
          rw [hQ2, Multiset.mem_cons, Multiset.mem_cons, hR_eq, Multiset.mem_cons,
            Multiset.mem_cons] at hs
          rcases hs with hs | hs | hs | hs | hs
          · rw [hs] at hxs
            rcases hxs with hxu | hxv
            · rw [hxu]; exact ⟨insert u A, Multiset.mem_cons_self _ _, Set.mem_insert u A⟩
            · rw [Set.mem_singleton_iff.mp hxv]; exact ⟨insert v B,
                Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), Set.mem_insert v B⟩
          · rw [hs] at hxs; exact False.elim hxs
          · rw [hs] at hxs; exact ⟨insert u A, Multiset.mem_cons_self _ _,
              Set.mem_insert_of_mem u hxs⟩
          · rw [hs] at hxs; exact ⟨insert v B,
              Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _), Set.mem_insert_of_mem v hxs⟩
          · exact ⟨s, Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem
              (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem hs))), hxs⟩
        isIndepSet_of_mem := fun {s} hs ↦ by
          rw [Multiset.mem_cons, Multiset.mem_cons, Multiset.mem_cons, Multiset.mem_cons] at hs
          rcases hs with rfl | rfl | rfl | rfl | hs
          · exact hA_ind
          · exact hB_ind
          · exact Set.pairwise_empty _
          · exact Set.pairwise_empty _
          · exact Q₂.isIndepSet_of_mem (hQ2 ▸ Multiset.mem_cons_of_mem
              (Multiset.mem_cons_of_mem (hR_eq ▸ Multiset.mem_cons_of_mem
                (Multiset.mem_cons_of_mem hs)))) }
    have hP5u : P₅.partOf u = insert u A :=
      P₅.partOf_eq_of_mem (Multiset.mem_cons_self _ _) (Set.mem_insert u A)
    have hP5v : P₅.partOf v = insert v B := P₅.partOf_eq_of_mem
      (Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)) (Set.mem_insert v B)
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨b, hb⟩ := hBne
    refine ⟨P₅,
      fun h ↦ hvB (Set.mem_singleton_iff.mp
        (hQ1v ▸ h ▸ hP5v ▸ Set.mem_insert_of_mem v hb) ▸ hb),
      fun h ↦ (hQ2u ▸ h ▸ hP5u ▸ Set.mem_insert_of_mem u ha).elim
        (fun h' ↦ huA (h' ▸ ha)) (fun h' ↦ hvA (Set.mem_singleton_iff.mp h' ▸ ha)),
      fun h ↦ huA (Set.mem_singleton_iff.mp
        (hQ3u ▸ h ▸ hP5u ▸ Set.mem_insert_of_mem u ha) ▸ ha),
      fun h ↦ huA (Set.mem_singleton_iff.mp
        (hQ4u ▸ h ▸ hP5u ▸ Set.mem_insert_of_mem u ha) ▸ ha)⟩

/-! ### Non-Realizability of `K₄ - e` (`thm:K4-e`) -/

/-- Theorem `thm:K4-e` (`diamondGraph` form): the diamond graph `K₄ - e` is not isomorphic to
`bellGraph G k` for any simple graph `G` and natural number `k`. -/
theorem isEmpty_bellGraph_iso_diamondGraph {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    IsEmpty (bellGraph G k ≃g diamondGraph) := by
  classical
  refine ⟨fun e ↦ ?_⟩
  let P₁ := e.symm 0
  let P₂ := e.symm 1
  let P₃ := e.symm 2
  let P₄ := e.symm 3
  have h12 : P₁ ≠ P₂ := fun h ↦ by cases e.symm.injective h
  have h13 : P₁ ≠ P₃ := fun h ↦ by cases e.symm.injective h
  have h14 : P₁ ≠ P₄ := fun h ↦ by cases e.symm.injective h
  have h23 : P₂ ≠ P₃ := fun h ↦ by cases e.symm.injective h
  have h24 : P₂ ≠ P₄ := fun h ↦ by cases e.symm.injective h
  have h34 : P₃ ≠ P₄ := fun h ↦ by cases e.symm.injective h
  have hcl1 : (bellGraph G k).IsClique ({P₁, P₂, P₃} : Set (StablePartition G k)) := by
    intro X hX Y hY hXY
    rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
      first | exact absurd rfl hXY | exact e.symm.map_adj_iff.mpr (by decide)
  have hcl2 : (bellGraph G k).IsClique ({P₂, P₃, P₄} : Set (StablePartition G k)) := by
    intro X hX Y hY hXY
    rcases hX with rfl | rfl | rfl <;> rcases hY with rfl | rfl | rfl <;>
      first | exact absurd rfl hXY | exact e.symm.map_adj_iff.mpr (by decide)
  have hnt1 : ¬ IsTTriangle ({P₁, P₂, P₃} : Set (StablePartition G k)) :=
    not_isTTriangle_of_diamond_iso e 0 1 2 3 (by decide)
      not_adj_diamondGraph_zero_three (by decide)
  have hnt2 : ¬ IsTTriangle ({P₂, P₃, P₄} : Set (StablePartition G k)) := by
    have hset : ({P₂, P₃, P₄} : Set (StablePartition G k)) = {P₄, P₂, P₃} := by
      ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
    rw [hset]
    exact not_isTTriangle_of_diamond_iso e 3 1 2 0 (by decide)
      (fun h ↦ not_adj_diamondGraph_zero_three h.symm) (by decide)
  have hs1 : IsSClique ({P₁, P₂, P₃} : Set (StablePartition G k)) := by
    rcases isSClique_xor_isTClique_of_isClique hcl1 with ⟨hs, _⟩ | ⟨ht, _⟩
    · exact hs
    · exact False.elim (hnt1 (isTTriangle_iff.mpr
        ⟨ht, Set.encard_eq_three.mpr ⟨P₁, P₂, P₃, h12, h13, h23, rfl⟩⟩))
  have hs2 : IsSClique ({P₂, P₃, P₄} : Set (StablePartition G k)) := by
    rcases isSClique_xor_isTClique_of_isClique hcl2 with ⟨hs, _⟩ | ⟨ht, _⟩
    · exact hs
    · exact False.elim (hnt2 (isTTriangle_iff.mpr
        ⟨ht, Set.encard_eq_three.mpr ⟨P₂, P₃, P₄, h23, h24, h34, rfl⟩⟩))
  obtain ⟨u, hu⟩ := (isSClique_iff.mp hs1).2
  obtain ⟨v, hv⟩ := (isSClique_iff.mp hs2).2
  have huv : u ≠ v := by
    rintro rfl
    have hadj14 : (bellGraph G k).Adj P₁ P₄ :=
      ((hu (by simp) (by simp) h12).trans_of_ne (hv (by simp) (by simp) h24) h14).adj
    rw [e.symm.map_adj_iff] at hadj14
    exact not_adj_diamondGraph_zero_three hadj14
  have hu23 : AdjAt G k u P₂ P₃ := hu (by simp) (by simp) h23
  have hv23 : AdjAt G k v P₂ P₃ := hv (by simp) (by simp) h23
  obtain ⟨_, _, R, _, _, hRuv, hdecomp⟩ := adjAt_double_edge_decomp hu23 hv23 huv
  have hfive : ∃ P₅ : StablePartition G k, P₅ ≠ P₁ ∧ P₅ ≠ P₂ ∧ P₅ ≠ P₃ ∧ P₅ ≠ P₄ := by
    rcases hdecomp with ⟨hP2, hP3⟩ | ⟨hP3, hP2⟩
    · exact exists_fifth_of_double_edge_parts huv hRuv hP2 hP3 h13 h34.symm
        (hu (by simp) (by simp) h12) (hv (by simp) (by simp) h24)
    · obtain ⟨P₅, h51, h53, h52, h54⟩ :=
        exists_fifth_of_double_edge_parts huv hRuv hP3 hP2 h12 h24.symm
          (hu (by simp) (by simp) h13) (hv (by simp) (by simp) h34)
      exact ⟨P₅, h51, h52, h53, h54⟩
  obtain ⟨P₅, h51, h52, h53, h54⟩ := hfive
  let _ : Fintype (StablePartition G k) := Fintype.ofEquiv (Fin 4) e.symm.toEquiv
  have hcard4 : Fintype.card (StablePartition G k) = 4 := by
    rw [Fintype.card_congr e.toEquiv, Fintype.card_fin]
  have hle5 : 5 ≤ Fintype.card (StablePartition G k) := by
    let S : Finset (StablePartition G k) := {P₁, P₂, P₃, P₄, P₅}
    have hS5 : S.card = 5 := by
      simp [S, h12, h13, h14, h23, h24, h34, h51.symm, h52.symm, h53.symm, h54.symm]
    exact hS5 ▸ Finset.card_le_univ S
  omega

private def completeFourDeleteEdgesIsoDiamond {a b : Fin 4} (hab : a ≠ b) :
    (completeGraph (Fin 4)).deleteEdges {s(a, b)} ≃g diamondGraph :=
  let σ₁ : Fin 4 ≃ Fin 4 := Equiv.swap a 0
  have hσ1a : σ₁ a = 0 := Equiv.swap_apply_left a 0
  have hσ1b : σ₁ b ≠ 0 := fun h ↦ hab (σ₁.injective (hσ1a.trans h.symm))
  let σ₂ : Fin 4 ≃ Fin 4 := Equiv.swap (σ₁ b) 3
  let σ : Fin 4 ≃ Fin 4 := σ₁.trans σ₂
  have hσa : σ a = 0 := by
    change σ₂ (σ₁ a) = 0
    rw [hσ1a]
    exact Equiv.swap_apply_of_ne_of_ne hσ1b.symm (by decide)
  have hσb : σ b = 3 := Equiv.swap_apply_left (σ₁ b) 3
  { toEquiv := σ
    map_rel_iff' := fun {x y} ↦ by
      simp only [diamondGraph_adj, deleteEdges_adj, top_adj, Set.mem_singleton_iff,
        σ.injective.ne_iff]
      refine and_congr_right fun _ ↦ not_congr ?_
      rw [← hσa, ← hσb, Sym2.eq_iff, σ.injective.eq_iff, σ.injective.eq_iff,
        σ.injective.eq_iff, σ.injective.eq_iff] }

/-- Theorem `thm:K4-e` (edge-deleted `K₄` form): for any distinct `a ≠ b : Fin 4`,
`(completeGraph (Fin 4)).deleteEdges {s(a, b)}` is not isomorphic to `bellGraph G k`. -/
theorem isEmpty_bellGraph_iso_completeGraph_four_deleteEdges {V : Type*}
    (G : SimpleGraph V) (k : ℕ) {a b : Fin 4} (hab : a ≠ b) :
    IsEmpty (bellGraph G k ≃g (completeGraph (Fin 4)).deleteEdges {s(a, b)}) :=
  ⟨fun e ↦ (isEmpty_bellGraph_iso_diamondGraph G k).false
    (e.trans (completeFourDeleteEdgesIsoDiamond hab))⟩

/-! ### Induced Containment of `K₄ - e` in `B₃(K̄₃)` -/

private def diamondEmbeddingK5MinusEdge :
    diamondGraph ↪g (⊤ : SimpleGraph (Fin 5)).deleteEdges {s(0, 4)} where
  toFun := ![0, 1, 2, 4]
  inj' := by decide
  map_rel_iff' := by decide

/-- Although `K₄ - e` is never itself a Bell coloring graph, it appears as an induced subgraph of
`bellGraph (⊥ : SimpleGraph (Fin 3)) 3 ≃g K₅ - e`. -/
theorem diamondGraph_isIndContained_bellGraph_bot_three :
    diamondGraph ⊴ bellGraph (⊥ : SimpleGraph (Fin 3)) 3 :=
  (bellGraphBotFin3ThreeIso.symm.toEmbedding.comp diamondEmbeddingK5MinusEdge).isIndContained

/-! ### Forbidden Induced Subgraphs (`Kₙ - e` for `n ≥ 6` and `K₇ - K₂,₂`) -/

private theorem adj_of_mem_two_five_cliques_inter_three {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {A B : Set (StablePartition G k)}
    (hAcl : (bellGraph G k).IsClique A) (hA5 : 5 ≤ A.encard)
    (hBcl : (bellGraph G k).IsClique B) (hB5 : 5 ≤ B.encard)
    {P₁ P₂ P₃ Q₁ Q₂ : StablePartition G k}
    (h12 : P₁ ≠ P₂) (h13 : P₁ ≠ P₃) (h23 : P₂ ≠ P₃)
    (h1A : P₁ ∈ A) (h2A : P₂ ∈ A) (h3A : P₃ ∈ A)
    (h1B : P₁ ∈ B) (h2B : P₂ ∈ B) (h3B : P₃ ∈ B)
    (hQ1 : Q₁ ∈ A) (hQ2 : Q₂ ∈ B) (hne : Q₁ ≠ Q₂) :
    (bellGraph G k).Adj Q₁ Q₂ := by
  obtain ⟨_, u, hu⟩ := isSClique_iff.mp (isSClique_of_five_le hAcl hA5)
  obtain ⟨_, v, hv⟩ := isSClique_iff.mp (isSClique_of_five_le hBcl hB5)
  have huv : u = v := anchor_uniqueness_triple h23
    (hu h1A h2A h12) (hu h1A h3A h13) (hv h1B h2B h12) (hv h1B h3B h13)
  subst huv
  by_cases hQ1P1 : Q₁ = P₁
  · exact hQ1P1 ▸ hBcl h1B hQ2 (hQ1P1 ▸ hne)
  · by_cases hQ2P1 : Q₂ = P₁
    · exact hQ2P1 ▸ hAcl hQ1 h1A (hQ2P1 ▸ hne)
    · exact ((hu hQ1 h1A hQ1P1).trans_of_ne (hv h1B hQ2 (Ne.symm hQ2P1)) hne).adj

/-- Theorem `thm:forbidden` (base case `n = 6`): `(completeGraph (Fin 6)).deleteEdges {s(a, b)}`
does not embed as an induced subgraph into `bellGraph G k`. -/
theorem isEmpty_embedding_completeGraph_six_deleteEdges {V : Type*}
    (G : SimpleGraph V) (k : ℕ) {a b : Fin 6} (hab : a ≠ b) :
    IsEmpty ((completeGraph (Fin 6)).deleteEdges {s(a, b)} ↪g bellGraph G k) := by
  classical
  refine ⟨fun f ↦ ?_⟩
  let A_idx : Finset (Fin 6) := Finset.univ.erase b
  let B_idx : Finset (Fin 6) := Finset.univ.erase a
  let I_idx : Finset (Fin 6) := (Finset.univ.erase a).erase b
  let A : Set (StablePartition G k) := f '' (A_idx : Set (Fin 6))
  let B : Set (StablePartition G k) := f '' (B_idx : Set (Fin 6))
  have hA_encard : A.encard = 5 := by
    rw [f.injective.injOn.encard_image, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_erase_of_mem (Finset.mem_univ b), Finset.card_fin]; rfl
  have hB_encard : B.encard = 5 := by
    rw [f.injective.injOn.encard_image, Set.encard_coe_eq_coe_finsetCard,
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]; rfl
  have hI_card : I_idx.card = 4 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
      Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
  have hcl_of_avoid : ∀ c ∈ ({a, b} : Set (Fin 6)),
      (bellGraph G k).IsClique (f '' (Finset.univ.erase c : Set (Fin 6))) := by
    rintro c hc _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    have hxc : x ≠ c := (Finset.mem_erase.mp (Finset.mem_coe.mp hx)).1
    have hyc : y ≠ c := (Finset.mem_erase.mp (Finset.mem_coe.mp hy)).1
    refine f.map_rel_iff.mpr (deleteEdges_adj.mpr ⟨fun h ↦ hxy (congr_arg f h),
      fun h ↦ ?_⟩)
    rcases hc with rfl | rfl
    · rcases Sym2.mem_iff.mp ((Set.mem_singleton_iff.mp h) ▸ Sym2.mem_mk_left c b) with rfl | rfl
      exacts [hxc rfl, hyc rfl]
    · rcases Sym2.mem_iff.mp ((Set.mem_singleton_iff.mp h) ▸ Sym2.mem_mk_right a c) with rfl | rfl
      exacts [hxc rfl, hyc rfl]
  have hAcl : (bellGraph G k).IsClique A := hcl_of_avoid b (by simp)
  have hBcl : (bellGraph G k).IsClique B := hcl_of_avoid a (by simp)
  obtain ⟨T_idx, hTI, hT3⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ I_idx.card)
  have hT_enc : (T_idx : Set (Fin 6)).encard = 3 := by
    rw [Set.encard_coe_eq_coe_finsetCard, hT3]; rfl
  obtain ⟨x₁, x₂, x₃, hx12, hx13, hx23, hTeq⟩ := Set.encard_eq_three.mp hT_enc
  have hx_mem : ∀ x ∈ ({x₁, x₂, x₃} : Set (Fin 6)), x ∈ I_idx := fun x hx ↦
    hTI (Finset.mem_coe.mp (hTeq ▸ hx))
  have hx_A : ∀ x ∈ ({x₁, x₂, x₃} : Set (Fin 6)), f x ∈ A := fun x hx ↦
    ⟨x, Finset.mem_coe.mpr (Finset.mem_erase.mpr
      ⟨(Finset.mem_erase.mp (hx_mem x hx)).1, Finset.mem_univ x⟩), rfl⟩
  have hx_B : ∀ x ∈ ({x₁, x₂, x₃} : Set (Fin 6)), f x ∈ B := fun x hx ↦
    ⟨x, Finset.mem_coe.mpr (Finset.mem_erase.mp (hx_mem x hx)).2, rfl⟩
  have haA : f a ∈ A :=
    ⟨a, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hab, Finset.mem_univ a⟩), rfl⟩
  have hbB : f b ∈ B :=
    ⟨b, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩), rfl⟩
  have hadj : (bellGraph G k).Adj (f a) (f b) :=
    adj_of_mem_two_five_cliques_inter_three hAcl (le_of_eq hA_encard.symm)
      hBcl (le_of_eq hB_encard.symm)
      (fun h ↦ hx12 (f.injective h)) (fun h ↦ hx13 (f.injective h))
      (fun h ↦ hx23 (f.injective h))
      (hx_A x₁ (by simp)) (hx_A x₂ (by simp)) (hx_A x₃ (by simp))
      (hx_B x₁ (by simp)) (hx_B x₂ (by simp)) (hx_B x₃ (by simp))
      haA hbB (fun h ↦ hab (f.injective h))
  rw [f.map_rel_iff, deleteEdges_adj] at hadj
  exact hadj.2 (Set.mem_singleton _)

/-- Induced-containment negation for `K₆ - e` in any `bellGraph G k`. -/
theorem not_isIndContained_completeGraph_six_deleteEdges {V : Type*}
    (G : SimpleGraph V) (k : ℕ) {a b : Fin 6} (hab : a ≠ b) :
    ¬ ((completeGraph (Fin 6)).deleteEdges {s(a, b)} ⊴ bellGraph G k) :=
  fun ⟨f⟩ ↦ (isEmpty_embedding_completeGraph_six_deleteEdges G k hab).false f

private def completeSixDeleteZeroOneEmb {n : ℕ} (hn : 6 ≤ n) {a b : Fin n} (hab : a ≠ b) :
    (completeGraph (Fin 6)).deleteEdges {s(0, 1)} ↪g
      (completeGraph (Fin n)).deleteEdges {s(a, b)} :=
  let z : Fin n := ⟨0, by omega⟩
  let o : Fin n := ⟨1, by omega⟩
  have hzo : z ≠ o := by simp [z, o, Fin.ext_iff]
  let σ₁ : Fin n ≃ Fin n := Equiv.swap z a
  have hσ1z : σ₁ z = a := Equiv.swap_apply_left z a
  have hσ1o : σ₁ o ≠ a := fun h ↦ hzo (σ₁.injective (hσ1z.trans h.symm))
  let σ₂ : Fin n ≃ Fin n := Equiv.swap (σ₁ o) b
  let σ : Fin n ≃ Fin n := σ₁.trans σ₂
  have hσz : σ z = a := by
    change σ₂ (σ₁ z) = a
    rw [hσ1z]
    exact Equiv.swap_apply_of_ne_of_ne hσ1o.symm hab
  have hσo : σ o = b := Equiv.swap_apply_left (σ₁ o) b
  let f : Fin 6 → Fin n := fun i ↦ σ ⟨i.1, by omega⟩
  have hf_inj : Function.Injective f := fun i j h ↦
    Fin.ext (Fin.mk.inj (σ.injective h))
  have hf0 : f 0 = a := by simpa [f, z] using hσz
  have hf1 : f 1 = b := by simpa [f, o] using hσo
  { toFun := f
    inj' := hf_inj
    map_rel_iff' := fun {x y} ↦ by
      simp only [deleteEdges_adj, top_adj, Set.mem_singleton_iff]
      change (f x ≠ f y ∧ s(f x, f y) ≠ s(a, b)) ↔ (x ≠ y ∧ s(x, y) ≠ s(0, 1))
      refine and_congr hf_inj.ne_iff (not_congr ?_)
      rw [← hf0, ← hf1, Sym2.eq_iff, Sym2.eq_iff, hf_inj.eq_iff, hf_inj.eq_iff,
        hf_inj.eq_iff, hf_inj.eq_iff] }

/-- Theorem `thm:forbidden` (embedding form, all `n ≥ 6`): for any `n ≥ 6` and `a ≠ b : Fin n`,
`(completeGraph (Fin n)).deleteEdges {s(a, b)}` does not embed as an induced subgraph into
`bellGraph G k`. -/
theorem isEmpty_embedding_completeGraph_deleteEdges {V : Type*}
    (G : SimpleGraph V) (k : ℕ) {n : ℕ} (hn : 6 ≤ n) {a b : Fin n} (hab : a ≠ b) :
    IsEmpty ((completeGraph (Fin n)).deleteEdges {s(a, b)} ↪g bellGraph G k) :=
  ⟨fun f ↦ (isEmpty_embedding_completeGraph_six_deleteEdges G k (by decide : (0 : Fin 6) ≠ 1)).false
    (f.comp (completeSixDeleteZeroOneEmb hn hab))⟩

/-- Theorem `thm:forbidden` (induced-containment form, all `n ≥ 6`): for every `n ≥ 6` and
`a ≠ b : Fin n`, `(completeGraph (Fin n)).deleteEdges {s(a, b)}` is not an induced subgraph of
`bellGraph G k`. -/
theorem not_isIndContained_completeGraph_deleteEdges {V : Type*}
    (G : SimpleGraph V) (k : ℕ) {n : ℕ} (hn : 6 ≤ n) {a b : Fin n} (hab : a ≠ b) :
    ¬ ((completeGraph (Fin n)).deleteEdges {s(a, b)} ⊴ bellGraph G k) :=
  fun ⟨f⟩ ↦ (isEmpty_embedding_completeGraph_deleteEdges G k hn hab).false f

/-- The `7`-vertex graph `K₇ - K₂,₂`, formed by deleting the edges of the `K₂,₂` between
`{0, 1}` and `{5, 6}` from `K₇` (equivalently, two copies of `K₅` sharing a triangle). -/
def k7MinusK22 : SimpleGraph (Fin 7) :=
  (completeGraph (Fin 7)).deleteEdges {s(0, 5), s(0, 6), s(1, 5), s(1, 6)}

/-- Definitional expansion of `k7MinusK22`. -/
theorem k7MinusK22_def :
    k7MinusK22 = (completeGraph (Fin 7)).deleteEdges {s(0, 5), s(0, 6), s(1, 5), s(1, 6)} := by
  rfl

/-- Adjacency characterization of `k7MinusK22`. -/
@[simp, grind =]
theorem k7MinusK22_adj {u v : Fin 7} :
    k7MinusK22.Adj u v ↔
      u ≠ v ∧ s(u, v) ∉ ({s(0, 5), s(0, 6), s(1, 5), s(1, 6)} : Set (Sym2 (Fin 7))) := by
  rw [k7MinusK22_def, deleteEdges_adj, top_adj]

/-- Embedding negation for `K₇ - K₂,₂` into any `bellGraph G k`. -/
theorem isEmpty_embedding_k7MinusK22 {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    IsEmpty (k7MinusK22 ↪g bellGraph G k) := by
  classical
  refine ⟨fun f ↦ ?_⟩
  let A_idx : Finset (Fin 7) := {0, 1, 2, 3, 4}
  let B_idx : Finset (Fin 7) := {2, 3, 4, 5, 6}
  let A : Set (StablePartition G k) := f '' (A_idx : Set (Fin 7))
  let B : Set (StablePartition G k) := f '' (B_idx : Set (Fin 7))
  have hA_encard : A.encard = 5 := by
    rw [f.injective.injOn.encard_image, Set.encard_coe_eq_coe_finsetCard]
    have hc : A_idx.card = 5 := by decide
    rw [hc]; rfl
  have hB_encard : B.encard = 5 := by
    rw [f.injective.injOn.encard_image, Set.encard_coe_eq_coe_finsetCard]
    have hc : B_idx.card = 5 := by decide
    rw [hc]; rfl
  have hA_ok : ∀ x ∈ A_idx, ∀ y ∈ A_idx,
      ¬ (s(x, y) = s(0, 5) ∨ s(x, y) = s(0, 6) ∨ s(x, y) = s(1, 5) ∨ s(x, y) = s(1, 6)) := by
    decide
  have hB_ok : ∀ x ∈ B_idx, ∀ y ∈ B_idx,
      ¬ (s(x, y) = s(0, 5) ∨ s(x, y) = s(0, 6) ∨ s(x, y) = s(1, 5) ∨ s(x, y) = s(1, 6)) := by
    decide
  have hAcl : (bellGraph G k).IsClique A := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact f.map_rel_iff.mpr (k7MinusK22_adj.mpr ⟨fun h ↦ hxy (congr_arg f h),
      hA_ok x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy)⟩)
  have hBcl : (bellGraph G k).IsClique B := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    exact f.map_rel_iff.mpr (k7MinusK22_adj.mpr ⟨fun h ↦ hxy (congr_arg f h),
      hB_ok x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy)⟩)
  have hadj : (bellGraph G k).Adj (f 0) (f 5) :=
    adj_of_mem_two_five_cliques_inter_three hAcl (le_of_eq hA_encard.symm)
      hBcl (le_of_eq hB_encard.symm)
      (fun h ↦ by cases f.injective h) (fun h ↦ by cases f.injective h)
      (fun h ↦ by cases f.injective h)
      ⟨2, Finset.mem_coe.mpr (by decide), rfl⟩ ⟨3, Finset.mem_coe.mpr (by decide), rfl⟩
      ⟨4, Finset.mem_coe.mpr (by decide), rfl⟩ ⟨2, Finset.mem_coe.mpr (by decide), rfl⟩
      ⟨3, Finset.mem_coe.mpr (by decide), rfl⟩ ⟨4, Finset.mem_coe.mpr (by decide), rfl⟩
      ⟨0, Finset.mem_coe.mpr (by decide), rfl⟩ ⟨5, Finset.mem_coe.mpr (by decide), rfl⟩
      (fun h ↦ by cases f.injective h)
  rw [f.map_rel_iff, k7MinusK22_adj] at hadj
  exact hadj.2 (Set.mem_insert _ _)

/-- Remark on `K₇ - K₂,₂`: `k7MinusK22` is not an induced subgraph of any `bellGraph G k`. -/
theorem not_isIndContained_k7MinusK22 {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    ¬ (k7MinusK22 ⊴ bellGraph G k) :=
  fun ⟨f⟩ ↦ (isEmpty_embedding_k7MinusK22 G k).false f

end Papers.arxiv_2512_10177
