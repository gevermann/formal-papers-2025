module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wenchong Chen, Mingyuan Rong, Zixiang Xu,
   "Optimal stability results on color-biased Hamilton cycles", arXiv:2507.17739 (v2),
   https://arxiv.org/abs/2507.17739. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_17739.Defs
public import Papers.arxiv_2507_17739.PosaPathForest

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bad Bowtie Surgery and Removal in Dense Edge-Colored Graphs

This module formalizes the Hamilton cycle bowtie-switching surgery and the bad-bowtie removal
theorem in Lean with standard axioms:

1. **Single-bowtie Hamilton cycle surgery**: if a Hamilton cycle `H₁` in `G` contains the three
   edges `v₁v₂`, `v₁v₃`, and `v₄v₅` of a bowtie `B = v₁v₂v₃v₄v₅`, then none of `v₁v₄`, `v₁v₅`, or
   `v₂v₃` lie in `H₁`, and replacing `{v₁v₂, v₁v₃, v₄v₅}` by `{v₂v₃, v₁v₄, v₁v₅}` produces a new
   Hamilton cycle `H₂` whose `k`-colored edge count satisfies
   `|χ⁻¹(k) ∩ E(H₁)| - |χ⁻¹(k) ∩ E(H₂)| = f(B, k)`.
2. **Iterated multi-bowtie surgery and path-forest extension**: given `s` pairwise vertex-disjoint
   bowties, their active edges form a union of `2s` vertex-disjoint paths with `3s` edges; when
   `s = 2m` and each bowtie has `f(Bᵢ, k) ≥ 1`, Pósa's path-forest extension theorem yields two
   Hamilton cycles whose `k`-colored edge counts differ by at least `2m`, forcing one of them to
   have color-bias at least `m`.
3. **Pigeonhole bound and bad-bowtie removal**: in any `n`-vertex `r`-colored graph (`r ≥ 2`) with
   minimum degree at least `n / 2 + 6 r² m` (`m ≥ 1`) in which every Hamilton cycle has color-bias
   strictly less than `m`, every collection of pairwise vertex-disjoint bad bowties has size at
   most `2 r m`; removing a maximal such collection leaves an induced subgraph `G[U]` deleting at
   most `10 r m` vertices and containing no bad bowties.

## Main declarations

* `Papers.arxiv_2507_17739.Bowtie.notMem_edgeSet_of_isHamiltonCycle`: exclusion of the opposite
  bowtie edges `v₁v₄`, `v₁v₅`, and `v₂v₃` from any Hamilton cycle containing `v₁v₂` and `v₁v₃`.
* `Papers.arxiv_2507_17739.Bowtie.exists_isHamiltonCycle_switch`: single-bowtie Hamilton cycle
  replacement and exact signed `colorEdgeCount` shift `B.colorCount χ k`.
* `Papers.arxiv_2507_17739.exists_isHamiltonCycle_multiBowtie_switch`: iterated Hamilton cycle
  surgery across any finite pairwise vertex-disjoint family of bowties.
* `Papers.arxiv_2507_17739.exists_disjoint_bowtie_pathUnion`: construction of the `2s`-component,
  `3s`-edge vertex-disjoint path union realizing the active edges of `s` disjoint bowties.
* `Papers.arxiv_2507_17739.le_max_colorBias_of_colorEdgeCount_sub_ge`: color-bias lower bound
  from per-color edge-count separation between two subgraphs.
* `Papers.arxiv_2507_17739.not_exists_disjoint_bowties_pos_colorCount`: nonexistence of `2m`
  pairwise vertex-disjoint bowties with positive `k`-color count under bounded cycle color-bias.
* `Papers.arxiv_2507_17739.card_disjoint_bad_bowties_le`: pigeonhole upper bound `t ≤ 2 r m` on
  pairwise vertex-disjoint bad bowties.
* `Papers.arxiv_2507_17739.remove_bad_bowties`,
  `Papers.arxiv_2507_17739.remove_bad_bowties_of_eq`: existence of a bad-bowtie-free induced
  subgraph deleting at most `10 r m` vertices.

## Source correspondence

* Section 2.2, Proposition 2.3 (`arxiv_V2.tex` lines 357–405):
  `Papers.arxiv_2507_17739.Bowtie.exists_isHamiltonCycle_switch`,
  `Papers.arxiv_2507_17739.exists_isHamiltonCycle_multiBowtie_switch`,
  `Papers.arxiv_2507_17739.card_disjoint_bad_bowties_le`,
  `Papers.arxiv_2507_17739.remove_bad_bowties`,
  `Papers.arxiv_2507_17739.remove_bad_bowties_of_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2507_17739

open Finset Function SimpleGraph

/-! ### 1. Bowtie Vertex Distinctness, Disjointness, and Induced-Subgraph Lifting -/

section BowtieHelpers

variable {V K : Type*} {G : SimpleGraph V}

/-- All ten vertex-pair inequalities extracted from `B.nodup` for a bowtie `B = v₁v₂v₃v₄v₅`. -/
private lemma bowtie_verts_ne (B : Bowtie G) :
    B.v₁ ≠ B.v₂ ∧ B.v₁ ≠ B.v₃ ∧ B.v₁ ≠ B.v₄ ∧ B.v₁ ≠ B.v₅ ∧
    B.v₂ ≠ B.v₃ ∧ B.v₂ ≠ B.v₄ ∧ B.v₂ ≠ B.v₅ ∧
    B.v₃ ≠ B.v₄ ∧ B.v₃ ≠ B.v₅ ∧ B.v₄ ≠ B.v₅ := by
  have h := B.nodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true] at h
  exact ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2,
    h.2.1.1, h.2.1.2.1, h.2.1.2.2,
    h.2.2.1.1, h.2.2.1.2, h.2.2.2.1⟩

/-- Any finite graph containing a bowtie has at least `5` vertices. -/
private lemma five_le_card_of_bowtie [Fintype V] (B : Bowtie G) : 5 ≤ Fintype.card V := by
  classical
  rw [← B.ncard_vertexSet, Set.ncard_eq_toFinset_card']
  exact Finset.card_le_univ _

/-- The three pre-switch edges `s(v₁, v₂)`, `s(v₁, v₃)`, `s(v₄, v₅)` of `B` are pairwise
distinct. -/
private lemma bowtie_pre_edges_ne (B : Bowtie G) :
    s(B.v₁, B.v₂) ≠ s(B.v₁, B.v₃) ∧
    s(B.v₁, B.v₂) ≠ s(B.v₄, B.v₅) ∧
    s(B.v₁, B.v₃) ≠ s(B.v₄, B.v₅) := by
  have h := bowtie_verts_ne B
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩ <;>
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto

/-- The three post-switch edges `s(v₂, v₃)`, `s(v₁, v₄)`, `s(v₁, v₅)` of `B` are pairwise
distinct. -/
private lemma bowtie_post_edges_ne (B : Bowtie G) :
    s(B.v₂, B.v₃) ≠ s(B.v₁, B.v₄) ∧
    s(B.v₂, B.v₃) ≠ s(B.v₁, B.v₅) ∧
    s(B.v₁, B.v₄) ≠ s(B.v₁, B.v₅) := by
  have h := bowtie_verts_ne B
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_, fun heq ↦ ?_⟩ <;>
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto

/-- If `e = s(x, y)` has `x ∈ B₁.vertexSet`, and `B₁.vertexSet` is disjoint from `B₂.vertexSet`,
then `e` cannot equal any unordered pair of vertices in `B₂.vertexSet`. -/
private lemma ne_edge_of_disjoint_vertexSet {B₁ B₂ : Bowtie G}
    (hdisj : Disjoint B₁.vertexSet B₂.vertexSet) {x y u w : V}
    (hx : x ∈ B₁.vertexSet) (hu : u ∈ B₂.vertexSet) (hw : w ∈ B₂.vertexSet) :
    s(x, y) ≠ s(u, w) := by
  intro heq
  rcases Sym2.eq_iff.mp heq with ⟨rfl, -⟩ | ⟨rfl, -⟩
  · exact Set.disjoint_left.mp hdisj hx hu
  · exact Set.disjoint_left.mp hdisj hx hw

/-- Lift a bowtie in an induced graph `G.induce U` to a bowtie in the ambient graph `G`. -/
private def bowtieOfInduce {U : Set V} (B : Bowtie (G.induce U)) : Bowtie G where
  v₁ := B.v₁.1
  v₂ := B.v₂.1
  v₃ := B.v₃.1
  v₄ := B.v₄.1
  v₅ := B.v₅.1
  nodup := by simpa using B.nodup.map Subtype.val_injective
  adj₁₂ := B.adj₁₂
  adj₁₃ := B.adj₁₃
  adj₁₄ := B.adj₁₄
  adj₁₅ := B.adj₁₅
  adj₂₃ := B.adj₂₃
  adj₄₅ := B.adj₄₅

private lemma bowtieOfInduce_vertexSet_subset {U : Set V} (B : Bowtie (G.induce U)) :
    (bowtieOfInduce B).vertexSet ⊆ U := by
  intro x hx; rw [Bowtie.mem_vertexSet_iff] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  exacts [B.v₁.2, B.v₂.2, B.v₃.2, B.v₄.2, B.v₅.2]

private lemma colorInd_inducedColoring_eq {U : Set V} (χ : G.EdgeLabeling K) (k : K)
    (u v : U) (h : (G.induce U).Adj u v) :
    colorInd (inducedColoring χ U) k u v h = colorInd χ k u.1 v.1 h := by
  by_cases hk : χ.get u.1 v.1 h = k
  · have hk' : (inducedColoring χ U).get u v h = k := (inducedColoring_get χ U u v h).trans hk
    rw [colorInd_eq_one_of_eq hk', colorInd_eq_one_of_eq hk]
  · have hk' : (inducedColoring χ U).get u v h ≠ k := by rwa [inducedColoring_get χ U u v h]
    rw [colorInd_eq_zero_of_ne hk', colorInd_eq_zero_of_ne hk]

private lemma colorCount_bowtieOfInduce {U : Set V} (B : Bowtie (G.induce U))
    (χ : G.EdgeLabeling K) (k : K) :
    (bowtieOfInduce B).colorCount χ k = B.colorCount (inducedColoring χ U) k := by
  rw [Bowtie.colorCount_def, Bowtie.colorCount_def]
  simp only [bowtieOfInduce, colorInd_inducedColoring_eq]

private lemma isBad_bowtieOfInduce_iff {U : Set V} (B : Bowtie (G.induce U))
    (χ : G.EdgeLabeling K) :
    (bowtieOfInduce B).IsBad χ ↔ B.IsBad (inducedColoring χ U) := by
  simp only [Bowtie.isBad_iff, colorCount_bowtieOfInduce]

end BowtieHelpers

/-! ### 2. Single-Bowtie Hamilton Cycle Surgery -/

section SingleBowtieSwitch

variable {V K : Type*} {G : SimpleGraph V}

private lemma mem_edgeSet_toSubgraph_iff {a b : V} {p : G.Walk a b} {e : Sym2 V} :
    e ∈ p.toSubgraph.edgeSet ↔ e ∈ p.edges := by
  induction e using Sym2.ind with | _ x y => exact Walk.adj_toSubgraph_iff_mem_edges

/-- Split any walk `q : G.Walk x y` containing an undirected edge `s(d, e) ∈ q.edges` at one of the
two directed orientations `(d, e)` or `(e, d)`. -/
private lemma exists_split_at_edge {x y d e : V} (q : G.Walk x y) (hmem : s(d, e) ∈ q.edges) :
    (∃ (q₁ : G.Walk x d) (hadj : G.Adj d e) (q₂ : G.Walk e y),
      q = q₁.append (Walk.cons hadj q₂)) ∨
    (∃ (q₁ : G.Walk x e) (hadj : G.Adj e d) (q₂ : G.Walk d y),
      q = q₁.append (Walk.cons hadj q₂)) := by
  induction q with
  | nil => simp at hmem
  | @cons a z _ h q' ih =>
    rw [Walk.edges_cons, List.mem_cons] at hmem
    rcases hmem with heq | hmem'
    · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inl ⟨.nil, h, q', rfl⟩, .inr ⟨.nil, h, q', rfl⟩]
    · rcases ih hmem' with ⟨q₁, hadj, q₂, rfl⟩ | ⟨q₁, hadj, q₂, rfl⟩
      exacts [.inl ⟨Walk.cons h q₁, hadj, q₂, rfl⟩, .inr ⟨Walk.cons h q₁, hadj, q₂, rfl⟩]

/-- Given a bowtie `B` and a Hamilton cycle `H₁` containing `s(B.v₁, B.v₂)` and `s(B.v₁, B.v₃)`,
removing `B.v₁` from `H₁` leaves a path `q : G.Walk B.v₃ B.v₂` of length at least `3` visiting
every vertex of `V \ {B.v₁}` and retaining all other edges of `H₁`. -/
private lemma exists_wing_complement_path [DecidableEq V] (B : Bowtie G) {H₁ : G.Subgraph}
    (hH₁ : IsHamiltonCycle G H₁)
    (h₁₂ : s(B.v₁, B.v₂) ∈ H₁.edgeSet) (h₁₃ : s(B.v₁, B.v₃) ∈ H₁.edgeSet) :
    ∃ q : G.Walk B.v₃ B.v₂,
      q.IsPath ∧ 3 ≤ q.length ∧ B.v₁ ∉ q.support ∧
      (∀ v : V, v ≠ B.v₁ → v ∈ q.support) ∧
      (∀ e : Sym2 V, e ∈ H₁.edgeSet ↔ e = s(B.v₁, B.v₂) ∨ e = s(B.v₁, B.v₃) ∨ e ∈ q.edges) := by
  rw [isHamiltonCycle_def] at hH₁
  obtain ⟨a₀, p₀, hp₀, rfl⟩ := hH₁
  let _ : Fintype V := hp₀.isHamiltonian_tail.fintype
  have hcard5 : 5 ≤ Fintype.card V := five_le_card_of_bowtie B
  have hne := bowtie_verts_ne B
  generalize hc₀_def : p₀.rotate B.v₁ (hp₀.mem_support B.v₁) = c₀
  have hc₀ : c₀.IsHamiltonianCycle := hc₀_def ▸ hp₀.rotate (hp₀.mem_support B.v₁)
  have hc₀_edges : ∀ e : Sym2 V, e ∈ p₀.toSubgraph.edgeSet ↔ e ∈ c₀.edges := fun e ↦
    mem_edgeSet_toSubgraph_iff.trans
      (hc₀_def ▸ (p₀.rotate_edges B.v₁ (hp₀.mem_support B.v₁)).mem_iff.symm)
  have hc₀_len : 5 ≤ c₀.length := hc₀.length_eq ▸ hcard5
  clear hc₀_def
  cases c₀ with
  | nil => simp at hc₀_len
  | @cons _ u₁ _ h_first t₀ =>
    have ht₀_len : 4 ≤ t₀.length := by simp only [Walk.length_cons] at hc₀_len; omega
    have ht₀_nnil : ¬ t₀.Nil := Walk.not_nil_iff_lt_length.mpr (by omega)
    let u₂ : V := t₀.penultimate
    let q₀ : G.Walk u₁ u₂ := t₀.dropLast
    have h_last : G.Adj u₂ B.v₁ := t₀.adj_penultimate ht₀_nnil
    have ht₀_eq : q₀.concat h_last = t₀ := t₀.concat_dropLast h_last
    have hnd_tail : (q₀.support ++ [B.v₁]).Nodup := by
      have hnd := hc₀.isCycle.support_nodup
      rwa [← ht₀_eq, Walk.support_cons, List.tail_cons, Walk.support_concat] at hnd
    rw [List.nodup_append'] at hnd_tail
    have hq₀_path : q₀.IsPath := Walk.IsPath.mk' hnd_tail.1
    have hv₁_not_q₀ : B.v₁ ∉ q₀.support :=
      fun hv₁ ↦ hnd_tail.2.2 hv₁ (List.mem_singleton_self B.v₁)
    have hq₀_len : 3 ≤ q₀.length := by
      have hlen_t₀ : (q₀.concat h_last).length = t₀.length := congrArg Walk.length ht₀_eq
      rw [Walk.length_concat] at hlen_t₀; omega
    have hq₀_span : ∀ v : V, v ≠ B.v₁ → v ∈ q₀.support := fun v hv ↦ by
      have hmem := hc₀.mem_support v
      rw [← ht₀_eq, Walk.support_cons, Walk.support_concat, List.mem_cons, List.mem_append,
        List.mem_singleton] at hmem
      exact hmem.elim (fun h ↦ (hv h).elim) (fun h ↦ h.elim id (fun h' ↦ (hv h').elim))
    have hc₀_decomp_edges : ∀ e : Sym2 V,
        e ∈ (Walk.cons h_first t₀).edges ↔
          e = s(B.v₁, u₁) ∨ e ∈ q₀.edges ∨ e = s(u₂, B.v₁) := fun e ↦ by
      rw [← ht₀_eq, Walk.edges_cons, Walk.edges_concat, List.concat_eq_append,
        List.mem_cons, List.mem_append, List.mem_singleton]
    have hinc_v₁ : ∀ x : V, B.v₁ ≠ x → s(B.v₁, x) ∈ (Walk.cons h_first t₀).edges →
        x = u₁ ∨ x = u₂ := fun x _ hmem ↦ by
      rcases (hc₀_decomp_edges _).mp hmem with heq₁ | hmem_q₀ | heq₂
      · exact (Sym2.eq_iff.mp heq₁).elim (fun h ↦ .inl h.2) (fun h ↦ (h_first.ne h.1).elim)
      · exact (hv₁_not_q₀ (q₀.fst_mem_support_of_mem_edges hmem_q₀)).elim
      · exact (Sym2.eq_iff.mp heq₂).elim (fun h ↦ (h_last.ne h.1.symm).elim) (fun h ↦ .inr h.2)
    have hv₂_choice := hinc_v₁ B.v₂ hne.1 ((hc₀_edges _).mp h₁₂)
    have hv₃_choice := hinc_v₁ B.v₃ hne.2.1 ((hc₀_edges _).mp h₁₃)
    rcases hv₃_choice with h₃eq | h₃eq <;> rcases hv₂_choice with h₂eq | h₂eq
    · exact (hne.2.2.2.2.1 (h₂eq.trans h₃eq.symm)).elim
    · refine ⟨q₀.copy h₃eq.symm h₂eq.symm, by simpa using hq₀_path, by simpa using hq₀_len,
        by simpa using hv₁_not_q₀, fun v hv ↦ by simpa using hq₀_span v hv, fun e ↦ ?_⟩
      rw [hc₀_edges, hc₀_decomp_edges, Walk.edges_copy, h₃eq, h₂eq,
        Sym2.eq_swap (a := u₂) (b := B.v₁)]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ .inr (.inl h1)) (fun h2 ↦ h2.elim (.inr ∘ .inr) .inl),
        fun h ↦ h.elim (.inr ∘ .inr) (fun h2 ↦ h2.elim .inl (.inr ∘ .inl))⟩
    · refine ⟨q₀.reverse.copy h₃eq.symm h₂eq.symm, by simpa using hq₀_path.reverse,
        by simpa using hq₀_len, by simpa using hv₁_not_q₀,
        fun v hv ↦ by simpa using hq₀_span v hv, fun e ↦ ?_⟩
      rw [hc₀_edges, hc₀_decomp_edges, Walk.edges_copy, Walk.edges_reverse, List.mem_reverse,
        h₃eq, h₂eq, Sym2.eq_swap (a := u₂) (b := B.v₁)]
      exact ⟨fun h ↦ h.elim .inl (fun h2 ↦ h2.elim (.inr ∘ .inr) (.inr ∘ .inl)),
        fun h ↦ h.elim .inl (fun h2 ↦ h2.elim (.inr ∘ .inr) (.inr ∘ .inl))⟩
    · exact (hne.2.2.2.2.1 (h₂eq.trans h₃eq.symm)).elim

/-- In any Hamilton cycle `H₁` containing the two incident wing edges `s(B.v₁, B.v₂)` and
`s(B.v₁, B.v₃)` of a bowtie `B = v₁v₂v₃v₄v₅`, none of `s(B.v₁, B.v₄)`, `s(B.v₁, B.v₅)`, or
`s(B.v₂, B.v₃)` belong to `H₁.edgeSet`. -/
theorem Bowtie.notMem_edgeSet_of_isHamiltonCycle [DecidableEq V] (B : Bowtie G) {H₁ : G.Subgraph}
    (hH₁ : IsHamiltonCycle G H₁)
    (h₁₂ : s(B.v₁, B.v₂) ∈ H₁.edgeSet) (h₁₃ : s(B.v₁, B.v₃) ∈ H₁.edgeSet) :
    s(B.v₁, B.v₄) ∉ H₁.edgeSet ∧
    s(B.v₁, B.v₅) ∉ H₁.edgeSet ∧
    s(B.v₂, B.v₃) ∉ H₁.edgeSet := by
  obtain ⟨q, hq_path, hq_len, hv₁_not_q, -, hq_edges⟩ :=
    exists_wing_complement_path B hH₁ h₁₂ h₁₃
  have hne := bowtie_verts_ne B
  refine ⟨fun h₁₄ ↦ ?_, fun h₁₅ ↦ ?_, fun h₂₃ ↦ ?_⟩
  · rcases (hq_edges _).mp h₁₄ with heq | heq | hmem
    · rcases Sym2.eq_iff.mp heq with ⟨-, h⟩ | ⟨h, -⟩ <;> tauto
    · rcases Sym2.eq_iff.mp heq with ⟨-, h⟩ | ⟨h, -⟩ <;> tauto
    · exact hv₁_not_q (q.fst_mem_support_of_mem_edges hmem)
  · rcases (hq_edges _).mp h₁₅ with heq | heq | hmem
    · rcases Sym2.eq_iff.mp heq with ⟨-, h⟩ | ⟨h, -⟩ <;> tauto
    · rcases Sym2.eq_iff.mp heq with ⟨-, h⟩ | ⟨h, -⟩ <;> tauto
    · exact hv₁_not_q (q.fst_mem_support_of_mem_edges hmem)
  · rcases (hq_edges _).mp h₂₃ with heq | heq | hmem
    · rcases Sym2.eq_iff.mp heq with ⟨h, -⟩ | ⟨-, h⟩ <;> tauto
    · rcases Sym2.eq_iff.mp heq with ⟨h, -⟩ | ⟨h, -⟩ <;> tauto
    · rw [Sym2.eq_swap] at hmem
      have hlen1 := hq_path.length_eq_one_of_mem_edges hmem
      omega

/-- Splice `B.v₁` into a split `q = q₁.append (Walk.cons hadj q₂)` along `(u, w)` with
`{u, w} = {B.v₄, B.v₅}` and close `B.v₂ ~ B.v₃` into a Hamiltonian cycle walk. -/
private lemma splice_center_into_split [DecidableEq V] (B : Bowtie G) {H₁ : G.Subgraph}
    {q : G.Walk B.v₃ B.v₂} (hq_path : q.IsPath) (hv₁_not_q : B.v₁ ∉ q.support)
    (hq_span : ∀ v : V, v ≠ B.v₁ → v ∈ q.support) (hq_not_₂₃ : s(B.v₂, B.v₃) ∉ q.edges)
    (hq_edges : ∀ e : Sym2 V, e ∈ H₁.edgeSet ↔
      e = s(B.v₁, B.v₂) ∨ e = s(B.v₁, B.v₃) ∨ e ∈ q.edges)
    {u w : V} (q₁ : G.Walk B.v₃ u) (hadj : G.Adj u w) (q₂ : G.Walk w B.v₂)
    (hq_eq : q = q₁.append (Walk.cons hadj q₂))
    (hu₁ : G.Adj u B.v₁) (h₁w : G.Adj B.v₁ w)
    (huw_eq : s(u, w) = s(B.v₄, B.v₅))
    (hpair_eq : ∀ e : Sym2 V,
      (e = s(u, B.v₁) ∨ e = s(B.v₁, w)) ↔ (e = s(B.v₁, B.v₄) ∨ e = s(B.v₁, B.v₅))) :
    ∃ H₂ : G.Subgraph,
      IsHamiltonCycle G H₂ ∧
      H₂.edgeSet = (H₁.edgeSet \ {s(B.v₁, B.v₂), s(B.v₁, B.v₃), s(B.v₄, B.v₅)}) ∪
        {s(B.v₂, B.v₃), s(B.v₁, B.v₄), s(B.v₁, B.v₅)} := by
  have hne := bowtie_verts_ne B
  have hq_supp : q.support = q₁.support ++ q₂.support := by
    rw [hq_eq, Walk.support_append, Walk.support_cons, List.tail_cons]
  have hnd : (q₁.support ++ q₂.support).Nodup := hq_supp ▸ hq_path.support_nodup
  rw [List.nodup_append'] at hnd
  have hv₁_not_q₁ : B.v₁ ∉ q₁.support :=
    fun h ↦ hv₁_not_q (hq_supp ▸ List.mem_append_left _ h)
  have hv₁_not_q₂ : B.v₁ ∉ q₂.support :=
    fun h ↦ hv₁_not_q (hq_supp ▸ List.mem_append_right _ h)
  let q' : G.Walk B.v₃ B.v₂ := q₁.append (Walk.cons hu₁ (Walk.cons h₁w q₂))
  have hq'_supp : q'.support = q₁.support ++ (B.v₁ :: q₂.support) := by
    simp [q', Walk.support_append]
  have hq'_path : q'.IsPath := by
    rw [Walk.isPath_def, hq'_supp, List.nodup_append']
    refine ⟨hnd.1, List.nodup_cons.mpr ⟨hv₁_not_q₂, hnd.2.1⟩, fun x hx₁ hx₂ ↦ ?_⟩
    rw [List.mem_cons] at hx₂
    rcases hx₂ with rfl | hx₂
    · exact hv₁_not_q₁ hx₁
    · exact hnd.2.2 hx₁ hx₂
  have hq_ed_eq : q.edges = q₁.edges ++ (s(u, w) :: q₂.edges) := by
    rw [hq_eq, Walk.edges_append, Walk.edges_cons]
  have hq'_not_₂₃ : s(B.v₂, B.v₃) ∉ q'.edges := by
    simp only [q', Walk.edges_append, Walk.edges_cons, List.mem_append, List.mem_cons]
    rintro (h₁ | h_u1 | h_1w | h₂)
    · exact hq_not_₂₃ (hq_ed_eq ▸ List.mem_append_left _ h₁)
    · have hpair := (hpair_eq s(B.v₂, B.v₃)).mp (.inl h_u1)
      rcases hpair with heq | heq <;>
        rcases Sym2.eq_iff.mp heq with ⟨h, -⟩ | ⟨-, h⟩ <;> tauto
    · have hpair := (hpair_eq s(B.v₂, B.v₃)).mp (.inr h_1w)
      rcases hpair with heq | heq <;>
        rcases Sym2.eq_iff.mp heq with ⟨h, -⟩ | ⟨-, h⟩ <;> tauto
    · exact hq_not_₂₃ (hq_ed_eq ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h₂))
  let c' : G.Walk B.v₂ B.v₂ := Walk.cons B.adj₂₃ q'
  have hc'_cyc : c'.IsCycle := (Walk.cons_isCycle_iff q' B.adj₂₃).mpr ⟨hq'_path, hq'_not_₂₃⟩
  have hc'_ham : c'.IsHamiltonianCycle := by
    rw [Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support]
    refine ⟨hc'_cyc, fun v ↦ ?_⟩
    rw [Walk.support_cons, List.mem_cons]
    right
    rw [hq'_supp, List.mem_append, List.mem_cons]
    by_cases hv : v = B.v₁
    · exact .inr (.inl hv)
    · rcases List.mem_append.mp (hq_supp ▸ hq_span v hv) with hv₁ | hv₂
      · exact .inl hv₁
      · exact .inr (.inr hv₂)
  have hnd_ed : (q₁.edges ++ (s(u, w) :: q₂.edges)).Nodup :=
    hq_ed_eq ▸ hq_path.isTrail.edges_nodup
  rw [List.nodup_append', List.nodup_cons] at hnd_ed
  have huw_not_q₁ : s(B.v₄, B.v₅) ∉ q₁.edges :=
    fun h ↦ hnd_ed.2.2 (huw_eq ▸ h) List.mem_cons_self
  have huw_not_q₂ : s(B.v₄, B.v₅) ∉ q₂.edges := huw_eq ▸ hnd_ed.2.1.1
  have hsdiff_iff : ∀ e : Sym2 V,
      e ∈ H₁.edgeSet \ {s(B.v₁, B.v₂), s(B.v₁, B.v₃), s(B.v₄, B.v₅)} ↔
        e ∈ q₁.edges ∨ e ∈ q₂.edges := by
    intro e
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    constructor
    · rintro ⟨heH, hne₁₂, hne₁₃, hne₄₅⟩
      have he_q : e ∈ q.edges := ((hq_edges e).mp heH).elim (fun h ↦ (hne₁₂ h).elim)
        (fun h ↦ h.elim (fun h' ↦ (hne₁₃ h').elim) id)
      rw [hq_ed_eq, List.mem_append, List.mem_cons, huw_eq] at he_q
      rcases he_q with h₁ | rfl | h₂
      · exact .inl h₁
      · exact (hne₄₅ rfl).elim
      · exact .inr h₂
    · intro h₁₂_mem
      have he_q : e ∈ q.edges := by
        rw [hq_ed_eq, List.mem_append, List.mem_cons]
        exact h₁₂_mem.elim .inl (fun h₂ ↦ .inr (.inr h₂))
      refine ⟨(hq_edges e).mpr (.inr (.inr he_q)), ?_, ?_, ?_⟩
      · rintro rfl
        exact hv₁_not_q (q.fst_mem_support_of_mem_edges he_q)
      · rintro rfl
        exact hv₁_not_q (q.fst_mem_support_of_mem_edges he_q)
      · rintro rfl
        exact h₁₂_mem.elim huw_not_q₁ huw_not_q₂
  refine ⟨c'.toSubgraph, IsHamiltonCycle.of_isHamiltonianCycle hc'_ham, ?_⟩
  ext e
  rw [mem_edgeSet_toSubgraph_iff]
  simp only [c', q', Walk.edges_cons, Walk.edges_append, List.mem_cons, List.mem_append,
    Set.mem_union, hsdiff_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | h₁ | hu | hw | h₂)
    · exact .inr (.inl rfl)
    · exact .inl (.inl h₁)
    · exact .inr (.inr ((hpair_eq e).mp (.inl hu)))
    · exact .inr (.inr ((hpair_eq e).mp (.inr hw)))
    · exact .inl (.inr h₂)
  · rintro ((h₁ | h₂) | rfl | h₄₅)
    · exact .inr (.inl h₁)
    · exact .inr (.inr (.inr (.inr h₂)))
    · exact .inl rfl
    · rcases (hpair_eq e).mpr h₄₅ with hu | hw
      · exact .inr (.inr (.inl hu))
      · exact .inr (.inr (.inr (.inl hw)))

private lemma ncard_singleton_inter_labelGraph (χ : G.EdgeLabeling K) (k : K) {u v : V}
    (h : G.Adj u v) :
    ((({s(u, v)} : Set (Sym2 V)) ∩ (χ.labelGraph k).edgeSet).ncard : ℤ) =
      colorInd χ k u v h := by
  by_cases hk : χ.get u v h = k
  · have heq : ({s(u, v)} : Set (Sym2 V)) ∩ (χ.labelGraph k).edgeSet = {s(u, v)} := by
      ext e; simp only [Set.mem_inter_iff, Set.mem_singleton_iff, and_iff_left_iff_imp]
      rintro rfl; rw [SimpleGraph.mem_edgeSet, SimpleGraph.EdgeLabeling.labelGraph_adj]
      exact ⟨h, hk⟩
    rw [heq, Set.ncard_singleton, Nat.cast_one, colorInd_eq_one_of_eq hk]
  · have heq : ({s(u, v)} : Set (Sym2 V)) ∩ (χ.labelGraph k).edgeSet = ∅ := by
      ext e
      simp only [Set.mem_inter_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false,
        not_and]
      rintro rfl he; rw [SimpleGraph.mem_edgeSet, SimpleGraph.EdgeLabeling.labelGraph_adj] at he
      exact hk he.2
    rw [heq, Set.ncard_empty, Nat.cast_zero, colorInd_eq_zero_of_ne hk]

private lemma ncard_triple_inter {α : Type*} {e₁ e₂ e₃ : α}
    (h₁₂ : e₁ ≠ e₂) (h₁₃ : e₁ ≠ e₃) (h₂₃ : e₂ ≠ e₃) (S : Set α) :
    (({e₁, e₂, e₃} : Set α) ∩ S).ncard =
      (({e₁} : Set α) ∩ S).ncard + (({e₂} : Set α) ∩ S).ncard + (({e₃} : Set α) ∩ S).ncard := by
  have hfin : ∀ x : α, (({x} : Set α) ∩ S).Finite :=
    fun x ↦ (Set.finite_singleton x).subset Set.inter_subset_left
  have hsplit₁ : ({e₁, e₂, e₃} : Set α) ∩ S =
      (({e₁} : Set α) ∩ S) ∪ (({e₂, e₃} : Set α) ∩ S) := by ext x; simp [or_and_right]
  have hsplit₂ : ({e₂, e₃} : Set α) ∩ S = (({e₂} : Set α) ∩ S) ∪ (({e₃} : Set α) ∩ S) := by
    ext x; simp [or_and_right]
  have hdisj₂ : Disjoint (({e₂} : Set α) ∩ S) (({e₃} : Set α) ∩ S) :=
    Set.disjoint_left.mpr fun _ ⟨h₂, _⟩ ⟨h₃, _⟩ ↦ h₂₃ (h₂.symm.trans h₃)
  have hdisj₁ : Disjoint (({e₁} : Set α) ∩ S) (({e₂, e₃} : Set α) ∩ S) :=
    Set.disjoint_left.mpr fun _ ⟨h₁, _⟩ ⟨h₂₃_mem, _⟩ ↦
      h₂₃_mem.elim (fun h₂ ↦ h₁₂ (h₁.symm.trans h₂)) (fun h₃ ↦ h₁₃ (h₁.symm.trans h₃))
  rw [hsplit₁, Set.ncard_union_eq hdisj₁ (hfin e₁) (hsplit₂ ▸ (hfin e₂).union (hfin e₃)),
    hsplit₂, Set.ncard_union_eq hdisj₂ (hfin e₂) (hfin e₃), add_assoc]

/-- **Single-bowtie Hamilton cycle surgery.** If `B = v₁v₂v₃v₄v₅` is a bowtie in `G` and `H₁` is a
Hamilton cycle of `G` whose edge set contains `s(B.v₁, B.v₂)`, `s(B.v₁, B.v₃)`, and
`s(B.v₄, B.v₅)`, then replacing those three edges by `s(B.v₂, B.v₃)`, `s(B.v₁, B.v₄)`, and
`s(B.v₁, B.v₅)` produces a Hamilton cycle `H₂` of `G` whose `k`-colored edge count under any edge
labeling `χ` satisfies
`(colorEdgeCount χ H₁ k : ℤ) - (colorEdgeCount χ H₂ k : ℤ) = B.colorCount χ k`. -/
theorem Bowtie.exists_isHamiltonCycle_switch [DecidableEq V] (B : Bowtie G) {H₁ : G.Subgraph}
    (hH₁ : IsHamiltonCycle G H₁) (h₁₂ : s(B.v₁, B.v₂) ∈ H₁.edgeSet)
    (h₁₃ : s(B.v₁, B.v₃) ∈ H₁.edgeSet) (h₄₅ : s(B.v₄, B.v₅) ∈ H₁.edgeSet) :
    ∃ H₂ : G.Subgraph,
      IsHamiltonCycle G H₂ ∧
      H₂.edgeSet = (H₁.edgeSet \ {s(B.v₁, B.v₂), s(B.v₁, B.v₃), s(B.v₄, B.v₅)}) ∪
        {s(B.v₂, B.v₃), s(B.v₁, B.v₄), s(B.v₁, B.v₅)} ∧
      ∀ {K : Type*} (χ : G.EdgeLabeling K) (k : K),
        (colorEdgeCount χ H₁ k : ℤ) - (colorEdgeCount χ H₂ k : ℤ) = B.colorCount χ k := by
  have hnot_post := B.notMem_edgeSet_of_isHamiltonCycle hH₁ h₁₂ h₁₃
  obtain ⟨q, hq_path, hq_len, hv₁_not_q, hq_span, hq_edges⟩ :=
    exists_wing_complement_path B hH₁ h₁₂ h₁₃
  have hpre_ne := bowtie_pre_edges_ne B
  have hpost_ne := bowtie_post_edges_ne B
  have h₄₅_q : s(B.v₄, B.v₅) ∈ q.edges :=
    ((hq_edges _).mp h₄₅).elim (fun h ↦ (hpre_ne.2.1 h.symm).elim)
      (fun h ↦ h.elim (fun h' ↦ (hpre_ne.2.2 h'.symm).elim) id)
  have hq_not_₂₃ : s(B.v₂, B.v₃) ∉ q.edges := fun hmem ↦ by
    have := hq_path.length_eq_one_of_mem_edges (Sym2.eq_swap ▸ hmem); omega
  obtain ⟨H₂, hH₂, hH₂_edges⟩ : ∃ H₂ : G.Subgraph,
      IsHamiltonCycle G H₂ ∧
      H₂.edgeSet = (H₁.edgeSet \ {s(B.v₁, B.v₂), s(B.v₁, B.v₃), s(B.v₄, B.v₅)}) ∪
        {s(B.v₂, B.v₃), s(B.v₁, B.v₄), s(B.v₁, B.v₅)} := by
    rcases exists_split_at_edge q h₄₅_q with ⟨q₁, hadj, q₂, hq_eq⟩ | ⟨q₁, hadj, q₂, hq_eq⟩
    · exact splice_center_into_split B hq_path hv₁_not_q hq_span hq_not_₂₃ hq_edges
        q₁ hadj q₂ hq_eq B.adj₁₄.symm B.adj₁₅ rfl
        (fun e ↦ by rw [Sym2.eq_swap (a := B.v₄) (b := B.v₁)])
    · exact splice_center_into_split B hq_path hv₁_not_q hq_span hq_not_₂₃ hq_edges
        q₁ hadj q₂ hq_eq B.adj₁₅.symm B.adj₁₄ Sym2.eq_swap
        (fun e ↦ by rw [Sym2.eq_swap (a := B.v₅) (b := B.v₁), or_comm])
  refine ⟨H₂, hH₂, hH₂_edges, fun {K} χ k ↦ ?_⟩
  obtain ⟨v₀, p₀, hp₀, -⟩ := (isHamiltonCycle_def G H₁).mp hH₁
  let _ : Fintype V := hp₀.isHamiltonian_tail.fintype
  let E₁ : Set (Sym2 V) := {s(B.v₁, B.v₂), s(B.v₁, B.v₃), s(B.v₄, B.v₅)}
  let E₂ : Set (Sym2 V) := {s(B.v₂, B.v₃), s(B.v₁, B.v₄), s(B.v₁, B.v₅)}
  let R : Set (Sym2 V) := H₁.edgeSet \ E₁
  let Ck : Set (Sym2 V) := (χ.labelGraph k).edgeSet
  have hE₁_sub : E₁ ⊆ H₁.edgeSet := by rintro e (rfl | rfl | rfl); exacts [h₁₂, h₁₃, h₄₅]
  have hH₁_eq : H₁.edgeSet = R ∪ E₁ := (Set.sdiff_union_of_subset hE₁_sub).symm
  have hdisj₁ : Disjoint R E₁ := disjoint_sdiff_self_left
  have hdisj₂ : Disjoint R E₂ := Set.disjoint_left.mpr fun e heR heE₂ ↦ by
    rcases heE₂ with rfl | rfl | rfl
    exacts [hnot_post.2.2 heR.1, hnot_post.1 heR.1, hnot_post.2.1 heR.1]
  have hcard₁ : colorEdgeCount χ H₁ k = (R ∩ Ck).ncard + (E₁ ∩ Ck).ncard := by
    rw [colorEdgeCount_def, hH₁_eq, Set.union_inter_distrib_right]
    exact Set.ncard_union_eq (hdisj₁.mono Set.inter_subset_left Set.inter_subset_left)
      (Set.toFinite _) (Set.toFinite _)
  have hcard₂ : colorEdgeCount χ H₂ k = (R ∩ Ck).ncard + (E₂ ∩ Ck).ncard := by
    rw [colorEdgeCount_def, hH₂_edges, Set.union_inter_distrib_right]
    exact Set.ncard_union_eq (hdisj₂.mono Set.inter_subset_left Set.inter_subset_left)
      (Set.toFinite _) (Set.toFinite _)
  have hE₁_int : ((E₁ ∩ Ck).ncard : ℤ) =
      colorInd χ k B.v₁ B.v₂ B.adj₁₂ + colorInd χ k B.v₁ B.v₃ B.adj₁₃ +
        colorInd χ k B.v₄ B.v₅ B.adj₄₅ := by
    dsimp only [E₁]
    rw [ncard_triple_inter hpre_ne.1 hpre_ne.2.1 hpre_ne.2.2 Ck, Nat.cast_add, Nat.cast_add,
      ncard_singleton_inter_labelGraph χ k B.adj₁₂, ncard_singleton_inter_labelGraph χ k B.adj₁₃,
      ncard_singleton_inter_labelGraph χ k B.adj₄₅]
  have hE₂_int : ((E₂ ∩ Ck).ncard : ℤ) =
      colorInd χ k B.v₂ B.v₃ B.adj₂₃ + colorInd χ k B.v₁ B.v₄ B.adj₁₄ +
        colorInd χ k B.v₁ B.v₅ B.adj₁₅ := by
    dsimp only [E₂]
    rw [ncard_triple_inter hpost_ne.1 hpost_ne.2.1 hpost_ne.2.2 Ck, Nat.cast_add, Nat.cast_add,
      ncard_singleton_inter_labelGraph χ k B.adj₂₃, ncard_singleton_inter_labelGraph χ k B.adj₁₄,
      ncard_singleton_inter_labelGraph χ k B.adj₁₅]
  rw [hcard₁, hcard₂, Nat.cast_add, Nat.cast_add, Bowtie.colorCount_def]
  linarith [hE₁_int, hE₂_int]

end SingleBowtieSwitch

/-! ### 3. Iterated Multi-Bowtie Surgery, Disjoint Path Union, and Pigeonhole Bound -/

section MultiBowtieAndPigeonhole

variable {V : Type*} {G : SimpleGraph V}

/-- Inductive prefix step for switching the first `t ≤ s` bowties of a pairwise vertex-disjoint
family `B : Fin s → Bowtie G`. -/
private lemma exists_prefix_multiBowtie_switch [DecidableEq V] {s : ℕ} (B : Fin s → Bowtie G)
    (hdisj : Pairwise fun i j ↦ Disjoint (B i).vertexSet (B j).vertexSet)
    {H₁ : G.Subgraph} (hH₁ : IsHamiltonCycle G H₁)
    (hedges : ∀ i : Fin s,
      s((B i).v₁, (B i).v₂) ∈ H₁.edgeSet ∧
      s((B i).v₁, (B i).v₃) ∈ H₁.edgeSet ∧
      s((B i).v₄, (B i).v₅) ∈ H₁.edgeSet) :
    ∀ t : ℕ, t ≤ s →
      ∃ H₂ : G.Subgraph,
        IsHamiltonCycle G H₂ ∧
        (∀ j : Fin s, t ≤ j.val →
          s((B j).v₁, (B j).v₂) ∈ H₂.edgeSet ∧
          s((B j).v₁, (B j).v₃) ∈ H₂.edgeSet ∧
          s((B j).v₄, (B j).v₅) ∈ H₂.edgeSet) ∧
        (∀ {K : Type*} (χ : G.EdgeLabeling K) (k : K),
          (colorEdgeCount χ H₁ k : ℤ) - (colorEdgeCount χ H₂ k : ℤ) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin s ↦ i.val < t), (B i).colorCount χ k)
  | 0, _ => ⟨H₁, hH₁, fun j _ ↦ hedges j, fun _ _ ↦ by simp⟩
  | t + 1, ht1 => by
      obtain ⟨Ht, hHt, hHt_rem, hHt_diff⟩ :=
        exists_prefix_multiBowtie_switch B hdisj hH₁ hedges t (Nat.le_of_succ_le ht1)
      let i₀ : Fin s := ⟨t, ht1⟩
      have hi₀_edges := hHt_rem i₀ (Nat.le_refl t)
      obtain ⟨H', hH', hH'_edges, hH'_diff⟩ :=
        (B i₀).exists_isHamiltonCycle_switch hHt hi₀_edges.1 hi₀_edges.2.1 hi₀_edges.2.2
      refine ⟨H', hH', fun j hj ↦ ?_, fun {K} χ k ↦ ?_⟩
      · have hj_ne : j ≠ i₀ := by rintro rfl; simp only [i₀] at hj; omega
        have hdj : Disjoint (B j).vertexSet (B i₀).vertexSet := hdisj hj_ne
        have hj_Ht := hHt_rem j (by omega)
        have hnot_in_pre : ∀ x y : V, x ∈ (B j).vertexSet →
            s(x, y) ∉ ({s((B i₀).v₁, (B i₀).v₂), s((B i₀).v₁, (B i₀).v₃),
              s((B i₀).v₄, (B i₀).v₅)} : Set (Sym2 V)) := by
          rintro x y hx (heq | heq | heq)
          · exact ne_edge_of_disjoint_vertexSet hdj hx (by simp) (by simp) heq
          · exact ne_edge_of_disjoint_vertexSet hdj hx (by simp) (by simp) heq
          · exact ne_edge_of_disjoint_vertexSet hdj hx (by simp) (by simp) heq
        rw [hH'_edges]
        exact ⟨.inl ⟨hj_Ht.1, hnot_in_pre _ _ (by simp)⟩,
          .inl ⟨hj_Ht.2.1, hnot_in_pre _ _ (by simp)⟩,
          .inl ⟨hj_Ht.2.2, hnot_in_pre _ _ (by simp)⟩⟩
      · have hfilter_eq : Finset.univ.filter (fun i : Fin s ↦ i.val < t + 1) =
            insert i₀ (Finset.univ.filter (fun i : Fin s ↦ i.val < t)) := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, i₀,
            Fin.ext_iff]
          omega
        have hi₀_not_mem : i₀ ∉ Finset.univ.filter (fun i : Fin s ↦ i.val < t) := by simp [i₀]
        rw [hfilter_eq, Finset.sum_insert hi₀_not_mem]
        linarith [hHt_diff χ k, hH'_diff χ k]

/-- **Iterated multi-bowtie Hamilton cycle surgery.** Given `s` pairwise vertex-disjoint bowties
`B : Fin s → Bowtie G` and a Hamilton cycle `H₁` containing `s((B i).v₁, (B i).v₂)`,
`s((B i).v₁, (B i).v₃)`, and `s((B i).v₄, (B i).v₅)` for every `i`, switching all `s` bowties
produces a Hamilton cycle `H₂` satisfying
`(colorEdgeCount χ H₁ k : ℤ) - (colorEdgeCount χ H₂ k : ℤ) = ∑ i, (B i).colorCount χ k`. -/
theorem exists_isHamiltonCycle_multiBowtie_switch [DecidableEq V] {s : ℕ} (B : Fin s → Bowtie G)
    (hdisj : Pairwise fun i j ↦ Disjoint (B i).vertexSet (B j).vertexSet)
    {H₁ : G.Subgraph} (hH₁ : IsHamiltonCycle G H₁)
    (hedges : ∀ i : Fin s,
      s((B i).v₁, (B i).v₂) ∈ H₁.edgeSet ∧
      s((B i).v₁, (B i).v₃) ∈ H₁.edgeSet ∧
      s((B i).v₄, (B i).v₅) ∈ H₁.edgeSet) :
    ∃ H₂ : G.Subgraph,
      IsHamiltonCycle G H₂ ∧
      ∀ {K : Type*} (χ : G.EdgeLabeling K) (k : K),
        (colorEdgeCount χ H₁ k : ℤ) - (colorEdgeCount χ H₂ k : ℤ) =
          ∑ i : Fin s, (B i).colorCount χ k := by
  obtain ⟨H₂, hH₂, -, hdiff⟩ :=
    exists_prefix_multiBowtie_switch B hdisj hH₁ hedges s (Nat.le_refl s)
  refine ⟨H₂, hH₂, fun {K} χ k ↦ ?_⟩
  have hfilter_univ : Finset.univ.filter (fun i : Fin s ↦ i.val < s) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ ↦ i.isLt
  rw [hdiff χ k, hfilter_univ]

/-- **Path-forest realization of disjoint bowties.** For any `s` pairwise vertex-disjoint bowties
`B : Fin s → Bowtie G`, the `2s` paths `v₂ - v₁ - v₃` (length `2`) and `v₄ - v₅` (length `1`)
assemble into a vertex-disjoint path union `L₁` with `3s` edges whose edge set contains the three
active edges `s((B i).v₁, (B i).v₂)`, `s((B i).v₁, (B i).v₃)`, and `s((B i).v₄, (B i).v₅)` for
every `i`. -/
theorem exists_disjoint_bowtie_pathUnion {s : ℕ} (B : Fin s → Bowtie G)
    (hdisj : Pairwise fun i j ↦ Disjoint (B i).vertexSet (B j).vertexSet) :
    ∃ L₁ : G.Subgraph,
      IsVertexDisjointPathUnion G L₁ ∧
      L₁.edgeSet.ncard = 3 * s ∧
      ∀ i : Fin s,
        s((B i).v₁, (B i).v₂) ∈ L₁.edgeSet ∧
        s((B i).v₁, (B i).v₃) ∈ L₁.edgeSet ∧
        s((B i).v₄, (B i).v₅) ∈ L₁.edgeSet := by
  let u : Fin (s + s) → V := Fin.addCases (fun i ↦ (B i).v₂) (fun i ↦ (B i).v₄)
  let v : Fin (s + s) → V := Fin.addCases (fun i ↦ (B i).v₃) (fun i ↦ (B i).v₅)
  let P : ∀ q : Fin (s + s), G.Walk (u q) (v q) :=
    Fin.addCases (motive := fun q ↦ G.Walk (u q) (v q))
      (fun i ↦ (Walk.cons (B i).adj₁₂.symm (Walk.cons (B i).adj₁₃ .nil)).copy
        (by dsimp [u]; rw [Fin.addCases_left]) (by dsimp [v]; rw [Fin.addCases_left]))
      (fun i ↦ (Walk.cons (B i).adj₄₅ .nil).copy
        (by dsimp [u]; rw [Fin.addCases_right]) (by dsimp [v]; rw [Fin.addCases_right]))
  have hP_path : ∀ q : Fin (s + s), (P q).IsPath := by
    refine Fin.addCases (fun i ↦ ?_) (fun i ↦ ?_)
    · dsimp only [P]
      rw [Fin.addCases_left, Walk.isPath_copy, Walk.isPath_def]
      have hne := bowtie_verts_ne (B i)
      simp [hne.1.symm, hne.2.1, hne.2.2.2.2.1]
    · dsimp only [P]
      rw [Fin.addCases_right, Walk.isPath_copy, Walk.isPath_def]
      have hne := bowtie_verts_ne (B i)
      simp [hne.2.2.2.2.2.2.2.2.2]
  have hsupp_left : ∀ (i : Fin s) (x : V),
      x ∈ (P (Fin.castAdd s i)).support → x ∈ (B i).vertexSet := by
    intro i x hx
    dsimp only [P] at hx
    rw [Fin.addCases_left, Walk.support_copy] at hx
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rw [Bowtie.mem_vertexSet_iff]; tauto
  have hsupp_right : ∀ (i : Fin s) (x : V),
      x ∈ (P (Fin.natAdd s i)).support → x ∈ (B i).vertexSet := by
    intro i x hx
    dsimp only [P] at hx
    rw [Fin.addCases_right, Walk.support_copy] at hx
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rw [Bowtie.mem_vertexSet_iff]; tauto
  have hlr_disj : ∀ i j : Fin s,
      List.Disjoint (P (Fin.castAdd s i)).support (P (Fin.natAdd s j)).support := by
    intro i j x hxL hxR
    by_cases hij : i = j
    · subst hij
      dsimp only [P] at hxL hxR
      rw [Fin.addCases_left, Walk.support_copy] at hxL
      rw [Fin.addCases_right, Walk.support_copy] at hxR
      simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hxL hxR
      have hne := bowtie_verts_ne (B i)
      rcases hxL with rfl | rfl | rfl <;> rcases hxR with h | h <;> tauto
    · exact Set.disjoint_left.mp (hdisj hij) (hsupp_left i x hxL) (hsupp_right j x hxR)
  have hP_disj : Pairwise fun q₁ q₂ ↦ List.Disjoint (P q₁).support (P q₂).support := by
    intro q₁ q₂
    refine Fin.addCases (fun i₁ ↦ ?_) (fun i₁ ↦ ?_) q₁ <;>
      refine Fin.addCases (fun i₂ ↦ ?_) (fun i₂ ↦ ?_) q₂ <;> intro hne
    · exact fun x hx₁ hx₂ ↦ Set.disjoint_left.mp
        (hdisj fun h ↦ hne (congrArg (Fin.castAdd s) h))
        (hsupp_left i₁ x hx₁) (hsupp_left i₂ x hx₂)
    · exact hlr_disj i₁ i₂
    · exact (hlr_disj i₂ i₁).symm
    · exact fun x hx₁ hx₂ ↦ Set.disjoint_left.mp
        (hdisj fun h ↦ hne (congrArg (Fin.natAdd s) h))
        (hsupp_right i₁ x hx₁) (hsupp_right i₂ x hx₂)
  let L₁ : G.Subgraph := ⨆ q, (P q).toSubgraph
  refine ⟨L₁, IsVertexDisjointPathUnion.of_paths P hP_path hP_disj, ?_, fun i ↦ ?_⟩
  · rw [ncard_edgeSet_iSup_of_pairwise_disjoint_paths P hP_path hP_disj, Fin.sum_univ_add]
    have hsum₁ : (∑ i : Fin s, (P (Fin.castAdd s i)).length) = 2 * s := by
      have heq : ∀ i : Fin s, (P (Fin.castAdd s i)).length = 2 := fun i ↦ by
        dsimp only [P]; rw [Fin.addCases_left, Walk.length_copy]; rfl
      simp [heq, mul_comm]
    have hsum₂ : (∑ i : Fin s, (P (Fin.natAdd s i)).length) = s := by
      have heq : ∀ i : Fin s, (P (Fin.natAdd s i)).length = 1 := fun i ↦ by
        dsimp only [P]; rw [Fin.addCases_right, Walk.length_copy]; rfl
      simp [heq]
    rw [hsum₁, hsum₂]; omega
  · have hle_L : (P (Fin.castAdd s i)).toSubgraph ≤ L₁ :=
      le_iSup (fun q ↦ (P q).toSubgraph) (Fin.castAdd s i)
    have hle_R : (P (Fin.natAdd s i)).toSubgraph ≤ L₁ :=
      le_iSup (fun q ↦ (P q).toSubgraph) (Fin.natAdd s i)
    refine ⟨Subgraph.edgeSet_mono hle_L ?_, Subgraph.edgeSet_mono hle_L ?_,
      Subgraph.edgeSet_mono hle_R ?_⟩
    · rw [mem_edgeSet_toSubgraph_iff]; dsimp only [P]
      rw [Fin.addCases_left, Walk.edges_copy]; simp [Sym2.eq_swap]
    · rw [mem_edgeSet_toSubgraph_iff]; dsimp only [P]
      rw [Fin.addCases_left, Walk.edges_copy]; simp
    · rw [mem_edgeSet_toSubgraph_iff]; dsimp only [P]
      rw [Fin.addCases_right, Walk.edges_copy]; simp

/-- **Discrepancy lower bound from per-color edge-count separation.** If two subgraphs `H₁` and `H₂`
differ by at least `2 b` in the number of `k`-colored edges, then at least one of `H₁` or `H₂` has
`colorBias` at least `b`. -/
theorem le_max_colorBias_of_colorEdgeCount_sub_ge [Fintype V] {r : ℕ} [NeZero r]
    (χ : G.EdgeLabeling (Fin r)) {H₁ H₂ : G.Subgraph} {k : Fin r} {b : ℝ}
    (hdiff : 2 * b ≤ (colorEdgeCount χ H₁ k : ℝ) - (colorEdgeCount χ H₂ k : ℝ)) :
    b ≤ max (colorBias χ H₁) (colorBias χ H₂) := by
  have hb₁ := abs_sub_le_colorBias χ H₁ k
  have hb₂ := abs_sub_le_colorBias χ H₂ k
  let μ : ℝ := (Fintype.card V : ℝ) / (r : ℝ)
  rw [le_max_iff]
  by_cases h₁ : b ≤ (colorEdgeCount χ H₁ k : ℝ) - μ
  · exact .inl (h₁.trans ((le_abs_self _).trans hb₁))
  · right
    have h₂ : b ≤ μ - (colorEdgeCount χ H₂ k : ℝ) := by linarith
    have habs₂ : μ - (colorEdgeCount χ H₂ k : ℝ) ≤ |(colorEdgeCount χ H₂ k : ℝ) - μ| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    exact h₂.trans (habs₂.trans hb₂)

/-- **Exclusion of `2m` disjoint `k`-positively-oriented bowties.** In an `r`-colored graph
(`r ≥ 2`) with minimum degree at least `|V| / 2 + 6 r² m` (`m ≥ 1`) in which every Hamilton cycle
has color-bias `< m`, there do not exist `2m` pairwise vertex-disjoint bowties all satisfying
`1 ≤ (B i).colorCount χ k`. -/
theorem not_exists_disjoint_bowties_pos_colorCount [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} [NeZero r] (hr : 2 ≤ r) {m : ℕ}
    (hm : 1 ≤ m) (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    (χ : G.EdgeLabeling (Fin r))
    (hbias : ∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ))
    (k : Fin r) (B : Fin (2 * m) → Bowtie G)
    (hdisj : Pairwise fun i j ↦ Disjoint (B i).vertexSet (B j).vertexSet)
    (hpos : ∀ i : Fin (2 * m), 1 ≤ (B i).colorCount χ k) :
    False := by
  obtain ⟨L₁, hL₁_union, hL₁_card, hL₁_edges⟩ := exists_disjoint_bowtie_pathUnion B hdisj
  have hr2 : 4 ≤ r ^ 2 := by nlinarith
  have h48m : 48 * m ≤ 12 * r ^ 2 * m := by nlinarith
  let C : ℕ := 12 * r ^ 2 * m - 1
  have hC_pos : 1 ≤ C := by omega
  have hL₁_le_C : L₁.edgeSet.ncard ≤ C := by omega
  have hdeg_C : (Fintype.card V : ℝ) / 2 + ((C : ℝ) + 1) / 2 ≤ (G.minDegree : ℝ) := by
    have h12_pos : 1 ≤ 12 * r ^ 2 * m := by omega
    have hC_cast : (C : ℝ) + 1 = 12 * (r : ℝ) ^ 2 * (m : ℝ) := by
      dsimp only [C]; rw [Nat.cast_sub h12_pos]; push_cast; ring
    linarith
  obtain ⟨a, p, hp, hL₁_le⟩ := include_path_forest G hC_pos hdeg_C hL₁_union hL₁_le_C
  let H₁ : G.Subgraph := p.toSubgraph
  have hH₁ : IsHamiltonCycle G H₁ := IsHamiltonCycle.of_isHamiltonianCycle hp
  have hH₁_bowtie_edges : ∀ i : Fin (2 * m),
      s((B i).v₁, (B i).v₂) ∈ H₁.edgeSet ∧
      s((B i).v₁, (B i).v₃) ∈ H₁.edgeSet ∧
      s((B i).v₄, (B i).v₅) ∈ H₁.edgeSet := fun i ↦
    ⟨Subgraph.edgeSet_mono hL₁_le (hL₁_edges i).1,
      Subgraph.edgeSet_mono hL₁_le (hL₁_edges i).2.1,
      Subgraph.edgeSet_mono hL₁_le (hL₁_edges i).2.2⟩
  obtain ⟨H₂, hH₂, hdiff_fn⟩ :=
    exists_isHamiltonCycle_multiBowtie_switch B hdisj hH₁ hH₁_bowtie_edges
  have hdiff_int : (2 * m : ℤ) ≤ (colorEdgeCount χ H₁ k : ℤ) - (colorEdgeCount χ H₂ k : ℤ) := by
    rw [hdiff_fn χ k]
    calc
      (2 * m : ℤ) = ∑ _i : Fin (2 * m), (1 : ℤ) := by simp
      _ ≤ ∑ i : Fin (2 * m), (B i).colorCount χ k := Finset.sum_le_sum fun i _ ↦ hpos i
  have hdiff_real : 2 * (m : ℝ) ≤ (colorEdgeCount χ H₁ k : ℝ) - (colorEdgeCount χ H₂ k : ℝ) := by
    exact_mod_cast hdiff_int
  have hmax_ge := le_max_colorBias_of_colorEdgeCount_sub_ge χ hdiff_real
  have hmax_lt := max_lt (hbias H₁ hH₁) (hbias H₂ hH₂)
  linarith

/-- **Pigeonhole bound on pairwise vertex-disjoint bad bowties.** In an `r`-colored graph (`r ≥ 2`)
with minimum degree at least `|V| / 2 + 6 r² m` (`m ≥ 1`) in which every Hamilton cycle has
color-bias `< m`, any pairwise vertex-disjoint family `B : Fin t → Bowtie G` of bad bowties has
size `t ≤ 2 * r * m`. -/
theorem card_disjoint_bad_bowties_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} [NeZero r] (hr : 2 ≤ r) {m : ℕ}
    (hm : 1 ≤ m) (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    (χ : G.EdgeLabeling (Fin r))
    (hbias : ∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ))
    {t : ℕ} (B : Fin t → Bowtie G)
    (hdisj : Pairwise fun i j ↦ Disjoint (B i).vertexSet (B j).vertexSet)
    (hbad : ∀ i : Fin t, (B i).IsBad χ) :
    t ≤ 2 * r * m := by
  by_contra! hgt
  choose g hg using fun i ↦ (Bowtie.isBad_def (B i) χ).mp (hbad i)
  let fiber (k : Fin r) : Finset (Fin t) := Finset.univ.filter fun i : Fin t ↦ g i = k
  have hex_color : ∃ k : Fin r, 2 * m ≤ (fiber k).card := by
    by_contra! hall_lt
    have hcard_t : t = ∑ k : Fin r, (fiber k).card := by
      have hunion : Finset.univ.biUnion fiber = (Finset.univ : Finset (Fin t)) := by
        ext i; simp [fiber]
      have hpdisj : ((Finset.univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint fiber := by
        intro k₁ _ k₂ _ hne
        change Disjoint (fiber k₁) (fiber k₂)
        rw [Finset.disjoint_left]
        intro i hi₁ hi₂
        exact hne (((Finset.mem_filter.mp hi₁).2).symm.trans (Finset.mem_filter.mp hi₂).2)
      calc
        t = (Finset.univ : Finset (Fin t)).card := (Fintype.card_fin t).symm
        _ = (Finset.univ.biUnion fiber).card := by rw [hunion]
        _ = ∑ k : Fin r, (fiber k).card := Finset.card_biUnion hpdisj
    have hsum_le : ∑ k : Fin r, (fiber k).card ≤ 2 * r * m := by
      calc
        ∑ k : Fin r, (fiber k).card ≤ ∑ _k : Fin r, (2 * m) :=
          Finset.sum_le_sum fun k _ ↦ (hall_lt k).le
        _ = r * (2 * m) := by simp
        _ = 2 * r * m := by ring
    omega
  obtain ⟨k, hk_card⟩ := hex_color
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hk_card
  have hS_fcard : Fintype.card S = 2 * m := (Fintype.card_coe S).trans hS_card
  let emb : Fin (2 * m) ≃ S := (Fintype.equivFinOfCardEq hS_fcard).symm
  have hk_bad : ∀ j : Fin (2 * m), (B (emb j).1).IsColorBad χ k := fun j ↦ by
    have hgj : g (emb j).1 = k := (Finset.mem_filter.mp (hS_sub (emb j).2)).2
    exact hgj ▸ hg (emb j).1
  choose B' hB'_verts hB'_pos using
    fun j ↦ Bowtie.exists_pos_colorCount_of_isColorBad (hk_bad j)
  have hB'_disj : Pairwise fun j₁ j₂ ↦ Disjoint (B' j₁).vertexSet (B' j₂).vertexSet := by
    intro j₁ j₂ hne
    rw [hB'_verts j₁, hB'_verts j₂]
    exact hdisj fun heq ↦ hne (emb.injective (Subtype.ext heq))
  exact not_exists_disjoint_bowties_pos_colorCount G hr hm hdeg χ hbias k B' hB'_disj hB'_pos

end MultiBowtieAndPigeonhole

/-! ### 4. Maximal Disjoint Bad-Bowtie Collection and Removal Theorem -/

section BowtieRemovalTheorem

variable {V : Type*} {G : SimpleGraph V}

/-- The union of `t` pairwise disjoint bowties has cardinality `5 * t`. -/
private lemma ncard_iUnion_bowtie_vertexSet [Finite V] {t : ℕ} (B : Fin t → Bowtie G)
    (hdisj : Pairwise fun i j ↦ Disjoint (B i).vertexSet (B j).vertexSet) :
    (⋃ i : Fin t, (B i).vertexSet).ncard = 5 * t := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let F (i : Fin t) : Finset V := (B i).vertexSet.toFinset
  have hcoe : ((Finset.univ.biUnion F : Finset V) : Set V) = ⋃ i : Fin t, (B i).vertexSet := by
    ext x; simp [F]
  have hpdisj : ((Finset.univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint F := by
    intro i _ j _ hne
    change Disjoint (F i) (F j)
    rw [Finset.disjoint_left]
    intro x hxi hxj
    exact Set.disjoint_left.mp (hdisj hne) (Set.mem_toFinset.mp hxi) (Set.mem_toFinset.mp hxj)
  rw [← hcoe, Set.ncard_coe_finset, Finset.card_biUnion hpdisj]
  have hcard5 : ∀ i : Fin t, (F i).card = 5 := fun i ↦ by
    rw [← Set.ncard_eq_toFinset_card' (B i).vertexSet, (B i).ncard_vertexSet]
  simp [hcard5, mul_comm]

/-- Every finite edge-labeled simple graph admits a maximal-size family of pairwise vertex-disjoint
bad bowties. -/
private lemma exists_maximal_disjoint_bad_bowties [Finite V] {K : Type*} (χ : G.EdgeLabeling K) :
    ∃ (t : ℕ) (B : Fin t → Bowtie G),
      Pairwise (fun i j ↦ Disjoint (B i).vertexSet (B j).vertexSet) ∧
      (∀ i : Fin t, (B i).IsBad χ) ∧
      ∀ B₀ : Bowtie G, B₀.IsBad χ →
        (∀ i : Fin t, Disjoint B₀.vertexSet (B i).vertexSet) → False := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let S : Set ℕ :=
    {t : ℕ | ∃ B : Fin t → Bowtie G,
      Pairwise (fun i j ↦ Disjoint (B i).vertexSet (B j).vertexSet) ∧
      ∀ i : Fin t, (B i).IsBad χ}
  have hS_fin : S.Finite := by
    refine (Set.finite_le_nat (Fintype.card V)).subset ?_
    rintro t ⟨B, hdisj, -⟩
    have h5t : 5 * t ≤ Fintype.card V := by
      rw [← ncard_iUnion_bowtie_vertexSet B hdisj, Set.ncard_eq_toFinset_card']
      exact Finset.card_le_univ _
    change t ≤ Fintype.card V
    omega
  have hS_ne : S.Nonempty := ⟨0, Fin.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
  obtain ⟨t, ⟨⟨B, hdisj, hbad⟩, hmax⟩⟩ := hS_fin.exists_maximal hS_ne
  refine ⟨t, B, hdisj, hbad, fun B₀ hB₀_bad hB₀_disj ↦ ?_⟩
  let B' : Fin (t + 1) → Bowtie G := Fin.cons B₀ B
  have hB'_disj : Pairwise fun i j ↦ Disjoint (B' i).vertexSet (B' j).vertexSet := by
    intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> intro hne
    · exact (hne rfl).elim
    · exact hB₀_disj j'
    · exact (hB₀_disj i').symm
    · exact hdisj (fun h ↦ hne (congrArg Fin.succ h))
  have ht1_mem : t + 1 ∈ S := ⟨B', hB'_disj, Fin.cases hB₀_bad hbad⟩
  have := hmax ht1_mem
  omega

/-- **Bad-bowtie removal theorem.** In any finite `r`-edge-colored graph `G` (`r ≥ 2`) with minimum
degree at least `|V| / 2 + 6 r² m` (`m ≥ 1`) in which every Hamilton cycle has color-bias strictly
less than `m`, there exists a vertex subset `U ⊆ V` deleting at most `10 r m` vertices such that
the induced graph `G.induce U` under `inducedColoring χ U` contains no bad bowties. -/
theorem remove_bad_bowties [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} [NeZero r] (hr : 2 ≤ r) {m : ℕ}
    (hm : 1 ≤ m) (hdeg : (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ) ≤ (G.minDegree : ℝ))
    (χ : G.EdgeLabeling (Fin r))
    (hbias : ∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ)) :
    ∃ U : Set V,
      (Set.univ \ U).ncard ≤ 10 * r * m ∧
      ∀ B : Bowtie (G.induce U), ¬ B.IsBad (inducedColoring χ U) := by
  obtain ⟨t, B, hdisj, hbad, hmax⟩ := exists_maximal_disjoint_bad_bowties χ
  have ht_le : t ≤ 2 * r * m :=
    card_disjoint_bad_bowties_le G hr hm hdeg χ hbias B hdisj hbad
  let W : Set V := ⋃ i : Fin t, (B i).vertexSet
  let U : Set V := Wᶜ
  refine ⟨U, ?_, fun B' hB'_bad ↦ ?_⟩
  · have hdiff_eq : Set.univ \ U = W := by ext x; simp [U]
    rw [hdiff_eq, ncard_iUnion_bowtie_vertexSet B hdisj]
    calc
      5 * t ≤ 5 * (2 * r * m) := Nat.mul_le_mul_left 5 ht_le
      _ = 10 * r * m := by ring
  · have hB₀_bad : (bowtieOfInduce B').IsBad χ := (isBad_bowtieOfInduce_iff B' χ).mpr hB'_bad
    have hB₀_sub : (bowtieOfInduce B').vertexSet ⊆ U := bowtieOfInduce_vertexSet_subset B'
    refine hmax (bowtieOfInduce B') hB₀_bad fun i ↦ ?_
    exact Set.disjoint_left.mpr fun x hx₀ hxi ↦ (hB₀_sub hx₀) (Set.mem_iUnion.mpr ⟨i, hxi⟩)

/-- Specialization of `remove_bad_bowties` when the minimum degree equals `|V| / 2 + 6 r² m`. -/
theorem remove_bad_bowties_of_eq [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} [NeZero r] (hr : 2 ≤ r) {m : ℕ}
    (hm : 1 ≤ m) (hdeg : (G.minDegree : ℝ) = (Fintype.card V : ℝ) / 2 + 6 * (r : ℝ) ^ 2 * (m : ℝ))
    (χ : G.EdgeLabeling (Fin r))
    (hbias : ∀ H : G.Subgraph, IsHamiltonCycle G H → colorBias χ H < (m : ℝ)) :
    ∃ U : Set V,
      (Set.univ \ U).ncard ≤ 10 * r * m ∧
      ∀ B : Bowtie (G.induce U), ¬ B.IsBad (inducedColoring χ U) :=
  remove_bad_bowties G hr hm hdeg.symm.le χ hbias

end BowtieRemovalTheorem

end Papers.arxiv_2507_17739
