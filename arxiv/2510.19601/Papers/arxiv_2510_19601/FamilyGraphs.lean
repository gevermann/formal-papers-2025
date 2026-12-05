module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martín Matamala, "A characterization of
   graphs of diameter two with fewer lines than vertices", arXiv:2510.19601 (v1),
   https://arxiv.org/abs/2510.19601v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_19601.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Exceptional Family Graphs and Backward Direction of Theorem 1 for arXiv:2510.19601

Verification that the ten graphs in the exceptional family `\mathcal{F}` (`InExceptionFamily`)
each have diameter two and strictly fewer lines than vertices, together with the general line
count formulas for complete graphs `K_p`, matched complete graphs `M_{2p}`, and complete
multipartite graphs `K'_{2p}` with parts of size two.

## Main declarations

* Small graphs of diameter two and their line counts:
  `diam_k12Graph`, `ncard_lineSet_k12Graph`,
  `diam_k22Graph`, `ncard_lineSet_k22Graph`,
  `diam_k23Graph`, `ncard_lineSet_k23Graph`,
  `diam_k122Graph`, `ncard_lineSet_k122Graph`,
  `diam_k122PrimeGraph`, `ncard_lineSet_k122PrimeGraph`,
  `diam_k122DoublePrimeGraph`, `ncard_lineSet_k122DoublePrimeGraph`
* General infinite families:
  `ncard_lineSet_completeGraph`,
  `diam_matchedCompleteGraph`, `ncard_lineSet_matchedCompleteGraph`,
  `ncard_lineSet_matchedCompleteGraph_lt_iff`,
  `diam_completeTwoPartGraph`, `ncard_lineSet_completeTwoPartGraph`,
  `ncard_lineSet_completeTwoPartGraph_lt_iff`
* Backward direction of the main theorem:
  `diam_eq_two_and_ncard_lineSet_lt_of_inExceptionFamily`

## Source correspondence

* `main.tex` (`arXiv:2510.19601v1`):
  - Section 1 (lines 47–48): `K_{1,2}` and `K_{2,2}` (`diam_k12Graph`, `ncard_lineSet_k12Graph`,
    `diam_k22Graph`, `ncard_lineSet_k22Graph`)
  - Section 1 (lines 49–67): the four five-vertex graphs `K_{2,3}`, `K_{1,2,2}`, `K_{1,2,2}'`,
    `K_{1,2,2}''` (`diam_k23Graph` through `ncard_lineSet_k122DoublePrimeGraph`)
  - Section 1 (lines 69–76): `K_p` (`ncard_lineSet_completeGraph`), `M_{2p}`
    (`diam_matchedCompleteGraph`, `ncard_lineSet_matchedCompleteGraph`,
    `ncard_lineSet_matchedCompleteGraph_lt_iff`), `K'_{2p}` (`diam_completeTwoPartGraph`,
    `ncard_lineSet_completeTwoPartGraph`, `ncard_lineSet_completeTwoPartGraph_lt_iff`)
  - Theorem `\label{t:main}`, backward direction (lines 76–81):
    `diam_eq_two_and_ncard_lineSet_lt_of_inExceptionFamily`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_19601

open SimpleGraph

section Helpers

private lemma diam_eq_two_of_common_neighbor {V : Type*} {G : SimpleGraph V}
    (hne : ∃ u v : V, u ≠ v ∧ ¬ G.Adj u v)
    (hcn : ∀ u v : V, u ≠ v → ¬ G.Adj u v → ∃ w : V, G.Adj u w ∧ G.Adj w v) :
    G.diam = 2 := by
  refine diam_eq_two_iff_ediam_eq_two.mpr (le_antisymm ?_ ?_)
  · rw [ediam_le_iff]
    intro u v
    by_cases huv : u = v
    · subst v
      simp
    by_cases hadj : G.Adj u v
    · rw [edist_eq_one_iff_adj.mpr hadj]
      decide
    · obtain ⟨w, huw, hwv⟩ := hcn u v huv hadj
      calc G.edist u v
          ≤ G.edist u w + G.edist w v := SimpleGraph.edist_triangle
        _ = 1 + 1 := by rw [edist_eq_one_iff_adj.mpr huw, edist_eq_one_iff_adj.mpr hwv]
        _ = 2 := one_add_one_eq_two
  · obtain ⟨u, v, huv, hnadj⟩ := hne
    refine le_trans ?_ (edist_le_ediam (u := u) (v := v))
    have hpos : 0 < G.edist u v := edist_pos_of_ne huv
    have hne1 : G.edist u v ≠ 1 := by simp [edist_eq_one_iff_adj, hnadj]
    rw [← one_add_one_eq_two]
    exact Order.add_one_le_of_lt (lt_of_le_of_ne (Order.one_le_iff_pos.mpr hpos) hne1.symm)

private def diam2LineProp {V : Type*} (G : SimpleGraph V) (x y z : V) : Prop :=
  z = x ∨ z = y ∨
    (G.Adj x y ∧ ((G.Adj x z ∧ ¬ G.Adj y z) ∨ (G.Adj y z ∧ ¬ G.Adj x z))) ∨
    (¬ G.Adj x y ∧ G.Adj x z ∧ G.Adj y z)

private instance instDecidableDiam2LineProp {V : Type*} (G : SimpleGraph V) [DecidableEq V]
    [DecidableRel G.Adj] (x y z : V) : Decidable (diam2LineProp G x y z) :=
  inferInstanceAs (Decidable
    (z = x ∨ z = y ∨
      (G.Adj x y ∧ ((G.Adj x z ∧ ¬ G.Adj y z) ∨ (G.Adj y z ∧ ¬ G.Adj x z))) ∨
      (¬ G.Adj x y ∧ G.Adj x z ∧ G.Adj y z)))

private lemma mem_graphLine_iff_diam2LineProp {V : Type*} {G : SimpleGraph V}
    (hG : G.diam = 2) {x y z : V} (hxy : x ≠ y) :
    z ∈ graphLine G x y ↔ diam2LineProp G x y z := by
  by_cases hadj : G.Adj x y
  · rw [graphLine_eq_of_adj hG hadj]
    simp only [diam2LineProp, hadj, true_and, not_true_eq_false, false_and, or_false,
      Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_sdiff, mem_neighborSet]
    tauto
  · rw [graphLine_eq_of_not_adj hG hxy hadj]
    simp only [diam2LineProp, hadj, false_and, false_or, not_false_eq_true, true_and,
      Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_inter_iff, mem_neighborSet]
    tauto

private lemma lineSet_eq_univ_singleton {V : Type*} {G : SimpleGraph V}
    (hne : ∃ x y : V, x ≠ y)
    (hall : ∀ x y : V, x ≠ y → graphLine G x y = Set.univ) :
    lineSet G = {Set.univ} := by
  ext L
  simp only [mem_lineSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    exact hall x y hxy
  · rintro rfl
    obtain ⟨x, y, hxy⟩ := hne
    exact ⟨x, y, hxy, (hall x y hxy).symm⟩

private lemma lineSet_eq_four {V : Type*} {G : SimpleGraph V} {s₁ s₂ s₃ s₄ : Set V}
    (hall : ∀ x y : V, x ≠ y → graphLine G x y ∈ ({s₁, s₂, s₃, s₄} : Set (Set V)))
    (h1 : ∃ x y : V, x ≠ y ∧ graphLine G x y = s₁)
    (h2 : ∃ x y : V, x ≠ y ∧ graphLine G x y = s₂)
    (h3 : ∃ x y : V, x ≠ y ∧ graphLine G x y = s₃)
    (h4 : ∃ x y : V, x ≠ y ∧ graphLine G x y = s₄) :
    lineSet G = {s₁, s₂, s₃, s₄} := by
  ext L
  simp only [mem_lineSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨x, y, hxy, rfl⟩
    exact hall x y hxy
  · rintro (rfl | rfl | rfl | rfl)
    · obtain ⟨x, y, hxy, h⟩ := h1; exact ⟨x, y, hxy, h.symm⟩
    · obtain ⟨x, y, hxy, h⟩ := h2; exact ⟨x, y, hxy, h.symm⟩
    · obtain ⟨x, y, hxy, h⟩ := h3; exact ⟨x, y, hxy, h.symm⟩
    · obtain ⟨x, y, hxy, h⟩ := h4; exact ⟨x, y, hxy, h.symm⟩

private lemma ncard_four_of_ne {α : Type*} {a b c d : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Set α).ncard = 4 := by
  rw [Set.ncard_insert_of_notMem (by simp [hab, hac, had]),
    Set.ncard_insert_of_notMem (by simp [hbc, hbd]),
    Set.ncard_pair hcd]

end Helpers

section CompleteBipartite

private lemma diam_completeBipartiteGraph {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    (completeBipartiteGraph (Fin m) (Fin n)).diam = 2 := by
  refine diam_eq_two_of_common_neighbor ?_ ?_
  · refine ⟨Sum.inr ⟨0, by omega⟩, Sum.inr ⟨1, by omega⟩, ?_, ?_⟩
    · simp
    · simp [completeBipartiteGraph_adj]
  · intro u v _ hnadj
    rcases u with a | b <;> rcases v with a' | b'
    · exact ⟨Sum.inr ⟨0, by omega⟩, by simp [completeBipartiteGraph_adj]⟩
    · exact absurd (by simp [completeBipartiteGraph_adj]) hnadj
    · exact absurd (by simp [completeBipartiteGraph_adj]) hnadj
    · exact ⟨Sum.inl ⟨0, by omega⟩, by simp [completeBipartiteGraph_adj]⟩

private lemma graphLine_completeBipartiteGraph_inl_inr {m n : ℕ}
    (hdiam : (completeBipartiteGraph (Fin m) (Fin n)).diam = 2) (a : Fin m) (b : Fin n) :
    graphLine (completeBipartiteGraph (Fin m) (Fin n)) (Sum.inl a) (Sum.inr b) = Set.univ := by
  ext z
  rw [mem_graphLine_iff_diam2LineProp hdiam (by simp)]
  simp only [Set.mem_univ, iff_true]
  rcases z with a' | b'
  · by_cases h : a' = a
    · exact Or.inl (congrArg Sum.inl h)
    · exact Or.inr (Or.inr (Or.inl
        ⟨by simp [completeBipartiteGraph_adj], Or.inr ⟨by simp [completeBipartiteGraph_adj],
          by simp [completeBipartiteGraph_adj]⟩⟩))
  · by_cases h : b' = b
    · exact Or.inr (Or.inl (congrArg Sum.inr h))
    · exact Or.inr (Or.inr (Or.inl
        ⟨by simp [completeBipartiteGraph_adj], Or.inl ⟨by simp [completeBipartiteGraph_adj],
          by simp [completeBipartiteGraph_adj]⟩⟩))

private lemma graphLine_completeBipartiteGraph_inl_inl {m n : ℕ}
    (hdiam : (completeBipartiteGraph (Fin m) (Fin n)).diam = 2) {a₁ a₂ : Fin m} (ha : a₁ ≠ a₂) :
    graphLine (completeBipartiteGraph (Fin m) (Fin n)) (Sum.inl a₁) (Sum.inl a₂) =
      {Sum.inl a₁, Sum.inl a₂} ∪ Set.range Sum.inr := by
  ext z
  rw [mem_graphLine_iff_diam2LineProp hdiam (by simpa)]
  rcases z with a | b <;> simp [diam2LineProp, completeBipartiteGraph_adj]

private lemma graphLine_completeBipartiteGraph_inr_inr {m n : ℕ}
    (hdiam : (completeBipartiteGraph (Fin m) (Fin n)).diam = 2) {b₁ b₂ : Fin n} (hb : b₁ ≠ b₂) :
    graphLine (completeBipartiteGraph (Fin m) (Fin n)) (Sum.inr b₁) (Sum.inr b₂) =
      {Sum.inr b₁, Sum.inr b₂} ∪ Set.range Sum.inl := by
  ext z
  rw [mem_graphLine_iff_diam2LineProp hdiam (by simpa)]
  rcases z with a | b <;> simp [diam2LineProp, completeBipartiteGraph_adj]

/-- The complete bipartite graph `K_{1,2}` has diameter `2`. -/
theorem diam_k12Graph : k12Graph.diam = 2 :=
  diam_completeBipartiteGraph (by omega) (by omega)

/-- The complete bipartite graph `K_{1,2}` has exactly one line (the universal line). -/
theorem ncard_lineSet_k12Graph : (lineSet k12Graph).ncard = 1 := by
  have hset : lineSet k12Graph = {Set.univ} := by
    refine lineSet_eq_univ_singleton ⟨Sum.inl 0, Sum.inr 0, by simp⟩ ?_
    intro x y hxy
    rcases x with a | b <;> rcases y with a' | b'
    · exact absurd (congrArg Sum.inl (Subsingleton.elim a a')) hxy
    · exact graphLine_completeBipartiteGraph_inl_inr diam_k12Graph a b'
    · rw [graphLine_comm]
      exact graphLine_completeBipartiteGraph_inl_inr diam_k12Graph a' b
    · have hb : b ≠ b' := fun h ↦ hxy (congrArg Sum.inr h)
      rw [graphLine_completeBipartiteGraph_inr_inr diam_k12Graph hb]
      ext z
      rcases z with a | c
      · simp
      · fin_cases b <;> fin_cases b' <;> fin_cases c <;> simp_all
  rw [hset, Set.ncard_singleton]

/-- The complete bipartite graph `K_{2,2}` has diameter `2`. -/
theorem diam_k22Graph : k22Graph.diam = 2 :=
  diam_completeBipartiteGraph (by omega) (by omega)

/-- The complete bipartite graph `K_{2,2}` has exactly one line (the universal line). -/
theorem ncard_lineSet_k22Graph : (lineSet k22Graph).ncard = 1 := by
  have hset : lineSet k22Graph = {Set.univ} := by
    refine lineSet_eq_univ_singleton ⟨Sum.inl 0, Sum.inl 1, by simp⟩ ?_
    intro x y hxy
    rcases x with a | b <;> rcases y with a' | b'
    · have ha : a ≠ a' := fun h ↦ hxy (congrArg Sum.inl h)
      rw [graphLine_completeBipartiteGraph_inl_inl diam_k22Graph ha]
      ext z
      rcases z with c | d
      · fin_cases a <;> fin_cases a' <;> fin_cases c <;> simp_all
      · simp
    · exact graphLine_completeBipartiteGraph_inl_inr diam_k22Graph a b'
    · rw [graphLine_comm]
      exact graphLine_completeBipartiteGraph_inl_inr diam_k22Graph a' b
    · have hb : b ≠ b' := fun h ↦ hxy (congrArg Sum.inr h)
      rw [graphLine_completeBipartiteGraph_inr_inr diam_k22Graph hb]
      ext z
      rcases z with c | d
      · simp
      · fin_cases b <;> fin_cases b' <;> fin_cases d <;> simp_all
  rw [hset, Set.ncard_singleton]

/-- The complete bipartite graph `K_{2,3}` has diameter `2`. -/
theorem diam_k23Graph : k23Graph.diam = 2 :=
  diam_completeBipartiteGraph (by omega) (by omega)

/-- The complete bipartite graph `K_{2,3}` has exactly `4` lines. -/
theorem ncard_lineSet_k23Graph : (lineSet k23Graph).ncard = 4 := by
  let s0 : Set (Fin 2 ⊕ Fin 3) := {Sum.inr 0}ᶜ
  let s1 : Set (Fin 2 ⊕ Fin 3) := {Sum.inr 1}ᶜ
  let s2 : Set (Fin 2 ⊕ Fin 3) := {Sum.inr 2}ᶜ
  have hinr : ∀ b b' : Fin 3, b ≠ b' →
      graphLine k23Graph (Sum.inr b) (Sum.inr b') ∈ ({s0, s1, s2} : Set _) := by
    intro b b' hb
    rw [graphLine_completeBipartiteGraph_inr_inr diam_k23Graph hb]
    fin_cases b <;> fin_cases b'
    · exact absurd rfl hb
    · right; right; ext z; rcases z with a | c <;> [simp [s2]; fin_cases c <;> simp [s2]]
    · right; left; ext z; rcases z with a | c <;> [simp [s1]; fin_cases c <;> simp [s1]]
    · right; right; ext z; rcases z with a | c <;> [simp [s2]; fin_cases c <;> simp [s2]]
    · exact absurd rfl hb
    · left; ext z; rcases z with a | c <;> [simp [s0]; fin_cases c <;> simp [s0]]
    · right; left; ext z; rcases z with a | c <;> [simp [s1]; fin_cases c <;> simp [s1]]
    · left; ext z; rcases z with a | c <;> [simp [s0]; fin_cases c <;> simp [s0]]
    · exact absurd rfl hb
  have hset : lineSet k23Graph = {Set.univ, s0, s1, s2} := by
    refine lineSet_eq_four ?_ ?_ ?_ ?_ ?_
    · intro x y hxy
      rcases x with a | b <;> rcases y with a' | b'
      · have ha : a ≠ a' := fun h ↦ hxy (congrArg Sum.inl h)
        left
        rw [graphLine_completeBipartiteGraph_inl_inl diam_k23Graph ha]
        ext z; rcases z with c | d
        · fin_cases a <;> fin_cases a' <;> fin_cases c <;> simp_all
        · simp
      · exact Or.inl (graphLine_completeBipartiteGraph_inl_inr diam_k23Graph a b')
      · rw [graphLine_comm]
        exact Or.inl (graphLine_completeBipartiteGraph_inl_inr diam_k23Graph a' b)
      · exact Or.inr (hinr b b' (fun h ↦ hxy (congrArg Sum.inr h)))
    · exact ⟨Sum.inl 0, Sum.inr 0, by simp,
        graphLine_completeBipartiteGraph_inl_inr diam_k23Graph 0 0⟩
    · refine ⟨Sum.inr 1, Sum.inr 2, by simp, ?_⟩
      rw [graphLine_completeBipartiteGraph_inr_inr diam_k23Graph (by decide)]
      ext z; rcases z with a | c <;> [simp [s0]; fin_cases c <;> simp [s0]]
    · refine ⟨Sum.inr 0, Sum.inr 2, by simp, ?_⟩
      rw [graphLine_completeBipartiteGraph_inr_inr diam_k23Graph (by decide)]
      ext z; rcases z with a | c <;> [simp [s1]; fin_cases c <;> simp [s1]]
    · refine ⟨Sum.inr 0, Sum.inr 1, by simp, ?_⟩
      rw [graphLine_completeBipartiteGraph_inr_inr diam_k23Graph (by decide)]
      ext z; rcases z with a | c <;> [simp [s2]; fin_cases c <;> simp [s2]]
  have hne : ∀ {x y : Fin 3}, x ≠ y → ({Sum.inr x}ᶜ : Set (Fin 2 ⊕ Fin 3)) ≠ {Sum.inr y}ᶜ :=
    fun {x y} hxy h ↦
      have hx : Sum.inr x ∈ ({Sum.inr y}ᶜ : Set (Fin 2 ⊕ Fin 3)) := by simp [hxy]
      (by rw [← h] at hx; simp at hx)
  have huniv : ∀ x : Fin 3, (Set.univ : Set (Fin 2 ⊕ Fin 3)) ≠ {Sum.inr x}ᶜ :=
    fun x h ↦ absurd (by rw [← h]; trivial : Sum.inr x ∈ ({Sum.inr x}ᶜ : Set _)) (by simp)
  rw [hset]
  exact ncard_four_of_ne (huniv 0) (huniv 1) (huniv 2)
    (hne (by decide)) (hne (by decide)) (hne (by decide))

end CompleteBipartite

section FiveVertexGraphs

private lemma k122Graph_adj {u v : Σ i : Fin 3, k122Part i} :
    k122Graph.Adj u v ↔ u.1 ≠ v.1 := by
  change (SimpleGraph.comap Sigma.fst ⊤).Adj u v ↔ u.1 ≠ v.1
  rw [comap_adj, top_adj]

/-- The complete multipartite graph `K_{1,2,2}` has diameter `2`. -/
theorem diam_k122Graph : k122Graph.diam = 2 := by
  refine diam_eq_two_of_common_neighbor ?_ ?_
  · exact ⟨⟨1, 0⟩, ⟨1, 1⟩, by simp, fun h ↦ k122Graph_adj.mp h rfl⟩
  · intro u v _ hnadj
    rcases u with ⟨i, a⟩
    rcases v with ⟨j, b⟩
    have hij : i = j := by
      by_contra hne
      exact hnadj (k122Graph_adj.mpr hne)
    subst j
    fin_cases i
    · exact ⟨⟨1, 0⟩, k122Graph_adj.mpr (by simp), k122Graph_adj.mpr (by simp)⟩
    · exact ⟨⟨0, 0⟩, k122Graph_adj.mpr (by simp), k122Graph_adj.mpr (by simp)⟩
    · exact ⟨⟨0, 0⟩, k122Graph_adj.mpr (by simp), k122Graph_adj.mpr (by simp)⟩

private lemma graphLine_k122Graph_same {u v : Σ i : Fin 3, k122Part i}
    (huv : u ≠ v) (hfst : u.1 = v.1) :
    graphLine k122Graph u v = Set.univ := by
  rcases u with ⟨i, a⟩
  rcases v with ⟨j, b⟩
  dsimp only at hfst
  subst j
  have hi0 : i ≠ 0 := by
    rintro rfl
    exact huv (congrArg (Sigma.mk 0) (Subsingleton.elim a b))
  have hab : a ≠ b := fun h ↦ huv (by subst h; rfl)
  ext z
  rw [mem_graphLine_iff_diam2LineProp diam_k122Graph huv]
  simp only [Set.mem_univ, iff_true]
  rcases z with ⟨k, c⟩
  by_cases hki : k = i
  · subst k
    fin_cases i
    · exact absurd rfl hi0
    · fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [diam2LineProp]
    · fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [diam2LineProp]
  · exact Or.inr (Or.inr (Or.inr ⟨fun h ↦ k122Graph_adj.mp h rfl,
      k122Graph_adj.mpr (Ne.symm hki), k122Graph_adj.mpr (Ne.symm hki)⟩))

private lemma graphLine_k122Graph_diff {u v : Σ i : Fin 3, k122Part i} (hfst : u.1 ≠ v.1) :
    graphLine k122Graph u v = {z | z.1 = u.1 ∨ z.1 = v.1} := by
  have huv : u ≠ v := fun h ↦ hfst (congrArg Sigma.fst h)
  ext z
  rw [mem_graphLine_iff_diam2LineProp diam_k122Graph huv]
  simp only [diam2LineProp, k122Graph_adj, Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | rfl | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨h0, _⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr (not_not.mp h).symm
    · exact Or.inl (not_not.mp h).symm
    · exact absurd hfst h0
  · rintro (hz | hz)
    · refine Or.inr (Or.inr (Or.inl ⟨hfst, Or.inr ⟨?_, ?_⟩⟩))
      · rw [hz]; exact hfst.symm
      · simp [hz]
    · refine Or.inr (Or.inr (Or.inl ⟨hfst, Or.inl ⟨?_, ?_⟩⟩))
      · rw [hz]; exact hfst
      · simp [hz]

/-- The complete multipartite graph `K_{1,2,2}` has exactly `4` lines. -/
theorem ncard_lineSet_k122Graph : (lineSet k122Graph).ncard = 4 := by
  let s12 : Set (Σ i : Fin 3, k122Part i) := {z | z.1 = 1 ∨ z.1 = 2}
  let s01 : Set (Σ i : Fin 3, k122Part i) := {z | z.1 = 0 ∨ z.1 = 1}
  let s02 : Set (Σ i : Fin 3, k122Part i) := {z | z.1 = 0 ∨ z.1 = 2}
  have hset : lineSet k122Graph = {Set.univ, s12, s01, s02} := by
    refine lineSet_eq_four ?_ ?_ ?_ ?_ ?_
    · intro u v huv
      by_cases hfst : u.1 = v.1
      · left; exact graphLine_k122Graph_same huv hfst
      · rw [graphLine_k122Graph_diff hfst]
        rcases u with ⟨i, _⟩
        rcases v with ⟨j, _⟩
        dsimp only at hfst ⊢
        fin_cases i <;> fin_cases j
        · exact absurd rfl hfst
        · right; right; left; rfl
        · right; right; right; rfl
        · right; right; left; ext z; simp [s01]; tauto
        · exact absurd rfl hfst
        · right; left; rfl
        · right; right; right; ext z; simp [s02]; tauto
        · right; left; ext z; simp [s12]; tauto
        · exact absurd rfl hfst
    · exact ⟨⟨1, 0⟩, ⟨1, 1⟩, by simp, graphLine_k122Graph_same (by simp) rfl⟩
    · exact ⟨⟨1, 0⟩, ⟨2, 0⟩, by simp, graphLine_k122Graph_diff (by decide)⟩
    · exact ⟨⟨0, 0⟩, ⟨1, 0⟩, by simp, graphLine_k122Graph_diff (by decide)⟩
    · exact ⟨⟨0, 0⟩, ⟨2, 0⟩, by simp, graphLine_k122Graph_diff (by decide)⟩
  have h0_12 : (⟨0, 0⟩ : Σ i : Fin 3, k122Part i) ∉ s12 := by simp [s12]
  have h1_02 : (⟨1, 0⟩ : Σ i : Fin 3, k122Part i) ∉ s02 := by simp [s02]
  have h2_01 : (⟨2, 0⟩ : Σ i : Fin 3, k122Part i) ∉ s01 := by simp [s01]
  have h0_01 : (⟨0, 0⟩ : Σ i : Fin 3, k122Part i) ∈ s01 := by simp [s01]
  have h0_02 : (⟨0, 0⟩ : Σ i : Fin 3, k122Part i) ∈ s02 := by simp [s02]
  have h2_02 : (⟨2, 0⟩ : Σ i : Fin 3, k122Part i) ∈ s02 := by simp [s02]
  rw [hset]
  exact ncard_four_of_ne
    (fun h ↦ h0_12 (by rw [← h]; trivial)) (fun h ↦ h2_01 (by rw [← h]; trivial))
    (fun h ↦ h1_02 (by rw [← h]; trivial)) (fun h ↦ h0_12 (by rw [h]; exact h0_01))
    (fun h ↦ h0_12 (by rw [h]; exact h0_02)) (fun h ↦ h2_01 (by rw [h]; exact h2_02))

private lemma graphLine_eq_setOf_of_diam2LineProp {V : Type*} {G : SimpleGraph V}
    (hG : G.diam = 2) {x y : V} (hxy : x ≠ y) {p : V → Prop}
    (hp : ∀ z : V, diam2LineProp G x y z ↔ p z) :
    graphLine G x y = {z | p z} := by
  ext z
  rw [mem_graphLine_iff_diam2LineProp hG hxy]
  exact hp z

private lemma ncard_lineSet_eq_four_of_pred {V : Type*} {G : SimpleGraph V} (hG : G.diam = 2)
    {p₁ p₂ p₃ p₄ : V → Prop}
    (hall : ∀ x y : V, x ≠ y →
      (∀ z, diam2LineProp G x y z ↔ p₁ z) ∨ (∀ z, diam2LineProp G x y z ↔ p₂ z) ∨
      (∀ z, diam2LineProp G x y z ↔ p₃ z) ∨ (∀ z, diam2LineProp G x y z ↔ p₄ z))
    (h1 : ∃ x y : V, x ≠ y ∧ ∀ z, diam2LineProp G x y z ↔ p₁ z)
    (h2 : ∃ x y : V, x ≠ y ∧ ∀ z, diam2LineProp G x y z ↔ p₂ z)
    (h3 : ∃ x y : V, x ≠ y ∧ ∀ z, diam2LineProp G x y z ↔ p₃ z)
    (h4 : ∃ x y : V, x ≠ y ∧ ∀ z, diam2LineProp G x y z ↔ p₄ z)
    (h12 : {z | p₁ z} ≠ {z | p₂ z}) (h13 : {z | p₁ z} ≠ {z | p₃ z})
    (h14 : {z | p₁ z} ≠ {z | p₄ z}) (h23 : {z | p₂ z} ≠ {z | p₃ z})
    (h24 : {z | p₂ z} ≠ {z | p₄ z}) (h34 : {z | p₃ z} ≠ {z | p₄ z}) :
    (lineSet G).ncard = 4 := by
  have heq : lineSet G = {{z | p₁ z}, {z | p₂ z}, {z | p₃ z}, {z | p₄ z}} := by
    refine lineSet_eq_four ?_ ?_ ?_ ?_ ?_
    · intro x y hxy
      rcases hall x y hxy with h | h | h | h
      · left; exact graphLine_eq_setOf_of_diam2LineProp hG hxy h
      · right; left; exact graphLine_eq_setOf_of_diam2LineProp hG hxy h
      · right; right; left; exact graphLine_eq_setOf_of_diam2LineProp hG hxy h
      · right; right; right; exact graphLine_eq_setOf_of_diam2LineProp hG hxy h
    · obtain ⟨x, y, hxy, h⟩ := h1; exact ⟨x, y, hxy, graphLine_eq_setOf_of_diam2LineProp hG hxy h⟩
    · obtain ⟨x, y, hxy, h⟩ := h2; exact ⟨x, y, hxy, graphLine_eq_setOf_of_diam2LineProp hG hxy h⟩
    · obtain ⟨x, y, hxy, h⟩ := h3; exact ⟨x, y, hxy, graphLine_eq_setOf_of_diam2LineProp hG hxy h⟩
    · obtain ⟨x, y, hxy, h⟩ := h4; exact ⟨x, y, hxy, graphLine_eq_setOf_of_diam2LineProp hG hxy h⟩
  rw [heq]
  exact ncard_four_of_ne h12 h13 h14 h23 h24 h34

/-- The graph `K_{1,2,2}'` has diameter `2`. -/
theorem diam_k122PrimeGraph : k122PrimeGraph.diam = 2 :=
  diam_eq_two_of_common_neighbor (by decide) (by decide)

/-- The graph `K_{1,2,2}'` has exactly `4` lines. -/
theorem ncard_lineSet_k122PrimeGraph : (lineSet k122PrimeGraph).ncard = 4 := by
  refine ncard_lineSet_eq_four_of_pred diam_k122PrimeGraph (p₁ := fun _ ↦ True)
    (p₂ := fun z ↦ z ≠ 4) (p₃ := fun z ↦ z ≠ 2) (p₄ := fun z ↦ z = 2 ∨ z = 4)
    (by decide)
    ⟨0, 1, by decide, by decide⟩ ⟨0, 2, by decide, by decide⟩
    ⟨0, 4, by decide, by decide⟩ ⟨2, 4, by decide, by decide⟩
    ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intro h; first
    | exact False.elim (by simpa using Set.ext_iff.mp h 4)
    | exact False.elim (by simpa using Set.ext_iff.mp h 2)
    | exact False.elim (by simpa using Set.ext_iff.mp h 0)

/-- The house graph `K_{1,2,2}''` has diameter `2`. -/
theorem diam_k122DoublePrimeGraph : k122DoublePrimeGraph.diam = 2 :=
  diam_eq_two_of_common_neighbor (by decide) (by decide)

/-- The house graph `K_{1,2,2}''` has exactly `4` lines. -/
theorem ncard_lineSet_k122DoublePrimeGraph : (lineSet k122DoublePrimeGraph).ncard = 4 := by
  refine ncard_lineSet_eq_four_of_pred diam_k122DoublePrimeGraph (p₁ := fun _ ↦ True)
    (p₂ := fun z ↦ z = 0 ∨ z = 1 ∨ z = 2) (p₃ := fun z ↦ z = 0 ∨ z = 3 ∨ z = 4)
    (p₄ := fun z ↦ z ≠ 0)
    (by decide)
    ⟨1, 2, by decide, by decide⟩ ⟨0, 1, by decide, by decide⟩
    ⟨0, 3, by decide, by decide⟩ ⟨1, 3, by decide, by decide⟩
    ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intro h; first
    | exact False.elim (by simpa using Set.ext_iff.mp h 3)
    | exact False.elim (by simpa using Set.ext_iff.mp h 1)
    | exact False.elim (by simpa using Set.ext_iff.mp h 0)

end FiveVertexGraphs

section InfiniteFamilies

private lemma graphLine_top {V : Type*} {x y : V} (hxy : x ≠ y) :
    graphLine (⊤ : SimpleGraph V) x y = {x, y} := by
  classical
  have hed : ∀ u v : V, (⊤ : SimpleGraph V).edist u v = if u = v then 0 else 1 := fun u v ↦ by
    split_ifs with h
    · subst h; simp
    · exact edist_eq_one_iff_adj.mpr h
  ext z
  simp only [mem_graphLine_iff_edist, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (⟨_, hs⟩ | ⟨_, hs⟩ | ⟨_, hs⟩) <;>
    · rcases eq_or_ne z x with rfl | hzx
      · exact Or.inl rfl
      rcases eq_or_ne z y with rfl | hzy
      · exact Or.inr rfl
      simp [hed, hxy, hzx, hzy, hzx.symm, hzy.symm, one_add_one_eq_two] at hs
  · rintro (rfl | rfl)
    · exact Or.inl ⟨Adj.reachable hxy, by simp⟩
    · exact Or.inl ⟨Adj.reachable hxy, by simp⟩

/-- The complete graph `K_p` has `p * (p - 1) / 2` lines. -/
theorem ncard_lineSet_completeGraph (p : ℕ) :
    (lineSet (⊤ : SimpleGraph (Fin p))).ncard = p * (p - 1) / 2 := by
  classical
  let pairs := (Finset.univ : Finset (Fin p)).powersetCard 2
  let pairSets : Finset (Set (Fin p)) := pairs.image (fun s : Finset (Fin p) ↦ (s : Set (Fin p)))
  have hset : lineSet (⊤ : SimpleGraph (Fin p)) = (pairSets : Set (Set (Fin p))) := by
    ext L
    simp only [mem_lineSet_iff, Finset.mem_coe, Finset.mem_image, pairSets, pairs,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨x, y, hxy, rfl⟩
      exact ⟨{x, y}, Finset.card_pair hxy, by rw [graphLine_top hxy]; simp⟩
    · rintro ⟨s, hs, rfl⟩
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs
      exact ⟨x, y, hxy, by rw [graphLine_top hxy]; simp⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ Finset.coe_injective,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]

private def bandSet {p : ℕ} (s : Finset (Fin p)) : Set (Fin p × Fin 2) :=
  {z : Fin p × Fin 2 | z.1 ∈ s}

private lemma bandSet_injective {p : ℕ} : Function.Injective (@bandSet p) := by
  intro s₁ s₂ h
  ext k
  simpa [bandSet] using Set.ext_iff.mp h (k, (0 : Fin 2))

private lemma bandSet_ne_univ {p : ℕ} (hp : 3 ≤ p) {s : Finset (Fin p)} (hs : s.card = 2) :
    bandSet s ≠ Set.univ := by
  intro h
  have hk : ∃ k : Fin p, k ∉ s := by
    by_contra hno
    push Not at hno
    have hcard := Finset.card_le_card (fun k (_ : k ∈ (Finset.univ : Finset (Fin p))) ↦ hno k)
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    omega
  obtain ⟨k, hk⟩ := hk
  have hmem : (k, (0 : Fin 2)) ∈ bandSet s := by rw [h]; trivial
  exact hk hmem

private lemma ncard_lineSet_of_bandSet {p : ℕ} (hp : 3 ≤ p) (G : SimpleGraph (Fin p × Fin 2))
    (heq : ∀ x y : Fin p × Fin 2, x ≠ y →
      graphLine G x y = if x.1 = y.1 then Set.univ else bandSet {x.1, y.1}) :
    (lineSet G).ncard = p * (p - 1) / 2 + 1 := by
  classical
  let bands : Finset (Set (Fin p × Fin 2)) :=
    ((Finset.univ : Finset (Fin p)).powersetCard 2).image bandSet
  have hset : lineSet G = insert Set.univ (bands : Set (Set (Fin p × Fin 2))) := by
    ext L
    simp only [mem_lineSet_iff, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_image, bands,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨x, y, hxy, rfl⟩
      rw [heq x y hxy]
      by_cases h1 : x.1 = y.1
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        exact Or.inr ⟨{x.1, y.1}, Finset.card_pair h1, rfl⟩
    · rintro (rfl | ⟨s, hs, rfl⟩)
      · refine ⟨(⟨0, by omega⟩, 0), (⟨0, by omega⟩, 1), by simp, ?_⟩
        rw [heq _ _ (by simp)]
        simp
      · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hs
        refine ⟨(i, 0), (j, 0), by simp [hij], ?_⟩
        rw [heq _ _ (by simp [hij])]
        simp [hij]
  have hnotmem : Set.univ ∉ (bands : Set (Set (Fin p × Fin 2))) := by
    simp only [Finset.mem_coe, Finset.mem_image, bands, Finset.mem_powersetCard,
      Finset.subset_univ, true_and, not_exists, not_and]
    intro s hs hequ
    exact bandSet_ne_univ hp hs hequ
  rw [hset, Set.ncard_insert_of_notMem hnotmem (Finset.finite_toSet bands), Set.ncard_coe_finset,
    Finset.card_image_of_injective _ bandSet_injective, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin, Nat.choose_two_right]

private lemma choose_two_add_one_lt_two_mul_iff {p : ℕ} (hp : 3 ≤ p) :
    p * (p - 1) / 2 + 1 < p * 2 ↔ p = 3 ∨ p = 4 := by
  constructor
  · intro h
    by_contra hne
    have hp5 : 5 ≤ p := by omega
    have hmul : 2 * p * 2 ≤ p * (p - 1) := by
      calc 2 * p * 2 = p * 4 := by rw [Nat.mul_comm p 4]; omega
        _ ≤ p * (p - 1) := Nat.mul_le_mul_left p (by omega)
    have hdiv : 2 * p ≤ p * (p - 1) / 2 := (Nat.le_div_iff_mul_le (by decide)).mpr hmul
    omega
  · rintro (rfl | rfl) <;> decide

private lemma matchedCompleteGraph_adj {p : ℕ} {u v : Fin p × Fin 2} :
    (matchedCompleteGraph p).Adj u v ↔
      (u.1 ≠ v.1 ∧ u.2 = v.2) ∨ (u.2 ≠ v.2 ∧ u.1 = v.1) := by
  change ((⊤ : SimpleGraph (Fin p)) □ (⊤ : SimpleGraph (Fin 2))).Adj u v ↔ _
  rw [boxProd_adj, top_adj, top_adj]

/-- For `p ≥ 2`, the matched complete graph `M_{2p}` has diameter `2`. -/
theorem diam_matchedCompleteGraph {p : ℕ} (hp : 2 ≤ p) :
    (matchedCompleteGraph p).diam = 2 := by
  refine diam_eq_two_of_common_neighbor ?_ ?_
  · refine ⟨(⟨0, by omega⟩, 0), (⟨1, by omega⟩, 1), by simp, fun h ↦ ?_⟩
    rw [matchedCompleteGraph_adj] at h
    simp at h
  · intro u v huv hnadj
    rcases u with ⟨i, a⟩
    rcases v with ⟨j, b⟩
    simp only [matchedCompleteGraph_adj, not_or, not_and] at hnadj
    have hij : i ≠ j := by
      rintro rfl
      exact hnadj.2 (fun hab ↦ huv (by subst hab; rfl)) rfl
    have hab : a ≠ b := by
      rintro rfl
      exact hnadj.1 hij rfl
    exact ⟨(i, b), matchedCompleteGraph_adj.mpr (Or.inr ⟨hab, rfl⟩),
      matchedCompleteGraph_adj.mpr (Or.inl ⟨hij, rfl⟩)⟩

private lemma graphLine_matchedCompleteGraph {p : ℕ} (hp : 2 ≤ p) {x y : Fin p × Fin 2}
    (hxy : x ≠ y) :
    graphLine (matchedCompleteGraph p) x y =
      if x.1 = y.1 then Set.univ else bandSet {x.1, y.1} := by
  rcases x with ⟨i, a⟩
  rcases y with ⟨j, b⟩
  ext z
  rcases z with ⟨k, c⟩
  rw [mem_graphLine_iff_diam2LineProp (diam_matchedCompleteGraph hp) hxy]
  dsimp only
  by_cases hij : i = j
  · subst j
    have hab : a ≠ b := fun h ↦ hxy (by subst h; rfl)
    simp only [↓reduceIte, Set.mem_univ, iff_true, diam2LineProp, matchedCompleteGraph_adj]
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      by_cases hki : k = i <;> simp_all <;> tauto
  · simp only [hij, ↓reduceIte, bandSet, Set.mem_ofPred_eq, Finset.mem_insert,
      Finset.mem_singleton, diam2LineProp, matchedCompleteGraph_adj]
    by_cases hab : a = b
    · subst b
      fin_cases a <;> fin_cases c <;> by_cases hki : k = i <;> by_cases hkj : k = j <;>
        simp_all <;> tauto
    · fin_cases a <;> fin_cases b <;> fin_cases c <;>
        by_cases hki : k = i <;> by_cases hkj : k = j <;> simp_all <;> tauto

/-- For `p ≥ 3`, the matched complete graph `M_{2p}` has `p * (p - 1) / 2 + 1` lines. -/
theorem ncard_lineSet_matchedCompleteGraph {p : ℕ} (hp : 3 ≤ p) :
    (lineSet (matchedCompleteGraph p)).ncard = p * (p - 1) / 2 + 1 :=
  ncard_lineSet_of_bandSet hp (matchedCompleteGraph p)
    (fun _ _ hxy ↦ graphLine_matchedCompleteGraph (by omega) hxy)

/-- For `p ≥ 3`, `M_{2p}` has strictly fewer lines than vertices iff `p = 3` or `p = 4`. -/
theorem ncard_lineSet_matchedCompleteGraph_lt_iff {p : ℕ} (hp : 3 ≤ p) :
    (lineSet (matchedCompleteGraph p)).ncard < Fintype.card (Fin p × Fin 2) ↔ p = 3 ∨ p = 4 := by
  rw [ncard_lineSet_matchedCompleteGraph hp, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact choose_two_add_one_lt_two_mul_iff hp

private lemma completeTwoPartGraph_adj {p : ℕ} {u v : Fin p × Fin 2} :
    (completeTwoPartGraph p).Adj u v ↔ u.1 ≠ v.1 := by
  change (completeEquipartiteGraph p 2).Adj u v ↔ u.1 ≠ v.1
  exact completeEquipartiteGraph_adj

/-- For `p ≥ 2`, the complete multipartite graph `K'_{2p}` with parts of size `2` has diameter
`2`. -/
theorem diam_completeTwoPartGraph {p : ℕ} (hp : 2 ≤ p) :
    (completeTwoPartGraph p).diam = 2 := by
  refine diam_eq_two_of_common_neighbor ?_ ?_
  · exact ⟨(⟨0, by omega⟩, 0), (⟨0, by omega⟩, 1), by simp,
      fun h ↦ completeTwoPartGraph_adj.mp h rfl⟩
  · intro u v _ hnadj
    rcases u with ⟨i, a⟩
    rcases v with ⟨j, b⟩
    simp only [completeTwoPartGraph_adj, not_not] at hnadj
    subst j
    by_cases hi : i = ⟨0, by omega⟩
    · subst i
      have hne : (⟨0, by omega⟩ : Fin p) ≠ ⟨1, by omega⟩ := by
        intro h0
        have hv := congrArg Fin.val h0
        dsimp only at hv
        omega
      exact ⟨(⟨1, by omega⟩, 0), completeTwoPartGraph_adj.mpr hne,
        completeTwoPartGraph_adj.mpr hne.symm⟩
    · exact ⟨(⟨0, by omega⟩, 0), completeTwoPartGraph_adj.mpr hi,
        completeTwoPartGraph_adj.mpr (Ne.symm hi)⟩

private lemma graphLine_completeTwoPartGraph {p : ℕ} (hp : 2 ≤ p) {x y : Fin p × Fin 2}
    (hxy : x ≠ y) :
    graphLine (completeTwoPartGraph p) x y =
      if x.1 = y.1 then Set.univ else bandSet {x.1, y.1} := by
  rcases x with ⟨i, a⟩
  rcases y with ⟨j, b⟩
  ext z
  rcases z with ⟨k, c⟩
  rw [mem_graphLine_iff_diam2LineProp (diam_completeTwoPartGraph hp) hxy]
  dsimp only
  by_cases hij : i = j
  · subst j
    have hab : a ≠ b := fun h ↦ hxy (by subst h; rfl)
    simp only [↓reduceIte, Set.mem_univ, iff_true, diam2LineProp, completeTwoPartGraph_adj]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> by_cases hki : k = i <;> simp_all <;> tauto
  · simp only [hij, ↓reduceIte, bandSet, Set.mem_ofPred_eq, Finset.mem_insert,
      Finset.mem_singleton, diam2LineProp, completeTwoPartGraph_adj]
    constructor
    · rintro (h | h | ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩ | ⟨h0, _⟩)
      · exact Or.inl (congrArg Prod.fst h)
      · exact Or.inr (congrArg Prod.fst h)
      · exact Or.inr (not_not.mp h).symm
      · exact Or.inl (not_not.mp h).symm
      · exact absurd hij h0
    · rintro (rfl | rfl)
      · exact Or.inr (Or.inr (Or.inl ⟨hij, Or.inr ⟨Ne.symm hij, not_not.mpr rfl⟩⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hij, Or.inl ⟨hij, not_not.mpr rfl⟩⟩))

/-- For `p ≥ 3`, the complete multipartite graph `K'_{2p}` with parts of size `2` has
`p * (p - 1) / 2 + 1` lines. -/
theorem ncard_lineSet_completeTwoPartGraph {p : ℕ} (hp : 3 ≤ p) :
    (lineSet (completeTwoPartGraph p)).ncard = p * (p - 1) / 2 + 1 :=
  ncard_lineSet_of_bandSet hp (completeTwoPartGraph p)
    (fun _ _ hxy ↦ graphLine_completeTwoPartGraph (by omega) hxy)

/-- For `p ≥ 3`, `K'_{2p}` has strictly fewer lines than vertices iff `p = 3` or `p = 4`. -/
theorem ncard_lineSet_completeTwoPartGraph_lt_iff {p : ℕ} (hp : 3 ≤ p) :
    (lineSet (completeTwoPartGraph p)).ncard < Fintype.card (Fin p × Fin 2) ↔ p = 3 ∨ p = 4 := by
  rw [ncard_lineSet_completeTwoPartGraph hp, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  exact choose_two_add_one_lt_two_mul_iff hp

end InfiniteFamilies

section MainBackward

private lemma diam_eq_two_and_ncard_lineSet_lt_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hdiam : H.diam = 2) (hlt : (lineSet H).ncard < Fintype.card W) :
    G.diam = 2 ∧ (lineSet G).ncard < Fintype.card V :=
  ⟨(Iso.diam_eq e).symm.trans hdiam, by rw [← Iso.ncard_lineSet_eq e, e.card_eq]; exact hlt⟩

/-- Every graph isomorphic to a member of the exceptional family `\mathcal{F}` has diameter `2`
and strictly fewer lines than vertices. -/
theorem diam_eq_two_and_ncard_lineSet_lt_of_inExceptionFamily {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hF : InExceptionFamily G) :
    G.diam = 2 ∧ (lineSet G).ncard < Fintype.card V := by
  rw [inExceptionFamily_iff] at hF
  rcases hF with h | h | h | h | h | h | h | h | h | h
  · obtain ⟨e⟩ := h
    exact diam_eq_two_and_ncard_lineSet_lt_of_iso e diam_k12Graph
      (by rw [ncard_lineSet_k12Graph]; decide)
  · obtain ⟨e⟩ := h
    exact diam_eq_two_and_ncard_lineSet_lt_of_iso e diam_k22Graph
      (by rw [ncard_lineSet_k22Graph]; decide)
  · obtain ⟨e⟩ := h
    exact diam_eq_two_and_ncard_lineSet_lt_of_iso e diam_k23Graph
      (by rw [ncard_lineSet_k23Graph]; decide)
  · obtain ⟨e⟩ := h
    let instK122 : ∀ i : Fin 3, Fintype (k122Part i) := fun
      | 0 => inferInstance
      | 1 => inferInstance
      | 2 => inferInstance
    have hcard : Fintype.card (Σ i : Fin 3, k122Part i) = 5 := by
      rw [Fintype.card_sigma, Fin.sum_univ_three]
      change Fintype.card (Fin 1) + Fintype.card (Fin 2) + Fintype.card (Fin 2) = 5
      simp
    exact diam_eq_two_and_ncard_lineSet_lt_of_iso e diam_k122Graph
      (by rw [ncard_lineSet_k122Graph, hcard]; decide)
  · obtain ⟨e⟩ := h
    exact diam_eq_two_and_ncard_lineSet_lt_of_iso e diam_k122PrimeGraph
      (by rw [ncard_lineSet_k122PrimeGraph]; decide)
  · obtain ⟨e⟩ := h
    exact diam_eq_two_and_ncard_lineSet_lt_of_iso e diam_k122DoublePrimeGraph
      (by rw [ncard_lineSet_k122DoublePrimeGraph]; decide)
  · obtain ⟨e⟩ := h
    exact diam_eq_two_and_ncard_lineSet_lt_of_iso e (diam_matchedCompleteGraph (by omega))
      ((ncard_lineSet_matchedCompleteGraph_lt_iff (by omega)).mpr (Or.inl rfl))
  · obtain ⟨e⟩ := h
    exact diam_eq_two_and_ncard_lineSet_lt_of_iso e (diam_completeTwoPartGraph (by omega))
      ((ncard_lineSet_completeTwoPartGraph_lt_iff (by omega)).mpr (Or.inl rfl))
  · obtain ⟨e⟩ := h
    exact diam_eq_two_and_ncard_lineSet_lt_of_iso e (diam_matchedCompleteGraph (by omega))
      ((ncard_lineSet_matchedCompleteGraph_lt_iff (by omega)).mpr (Or.inr rfl))
  · obtain ⟨e⟩ := h
    exact diam_eq_two_and_ncard_lineSet_lt_of_iso e (diam_completeTwoPartGraph (by omega))
      ((ncard_lineSet_completeTwoPartGraph_lt_iff (by omega)).mpr (Or.inr rfl))

end MainBackward

end Papers.arxiv_2510_19601
