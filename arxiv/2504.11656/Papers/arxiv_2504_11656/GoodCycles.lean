module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Francesco Di Braccio, Kyriakos Katsamaktsis, Jie Ma, Alexandru Malekshahian, Ziyuan Zhao,
"Leaf-to-leaf paths and cycles in degree-critical graphs", arXiv:2504.11656 (Combinatorica 46,
2026, 11; DOI: 10.1007/s00493-026-00205-2), https://arxiv.org/abs/2504.11656. Original paper
copyright (c) 2025-2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2504_11656.PartialOrderTrees

import PaperLib.Combinatorics.SimpleGraph.TreeHelly
import PaperLib.Combinatorics.SimpleGraph.TreeSplitting

/-!
# Good Cycles and Logarithmic Cycle-Length Bounds in Degree-Critical Graphs

Formalization of the conclusion of Section 4 (`\label{sect:cycles}`, lines 939–985) and the main
cycle-spectrum theorems (lines 118–135, 696–699) of Di Braccio, Katsamaktsis, Ma, Malekshahian,
and Zhao, *Leaf-to-leaf paths and cycles in degree-critical graphs* (arXiv:2504.11656), proved
under standard Lean axioms:

1. **Good cycles (`goodCycleLengthsSubgraph`, `goodCycleLengths`)**:
   - Finsets of lengths of simple cycles formed as `P₁.append P₂.reverse` for two internally
     vertex-disjoint forward `(u, v)`-walks, with monotonicity, inclusion into
     `SimpleGraph.cycleLengths`, and internal-disjointness characterization
     `isCycle_append_reverse_iff_of_isForwardWalk`.
2. **Good-cycle lower bound in paired fair directed trees**:
   - `lem_C1_counterexample_not_antichain`: concrete `9`-vertex counterexample demonstrating that
     the standalone statement of `\label{lem:C1}` requires the standing Section 4 hypothesis that
     the shared leaf set `L` is an antichain under the ordering poset (`IsForwardAntichain`).
   - `lem_C1_of_forwardNeighbors_le`, `lem_C1`, and `IsKOrdered.lem_C1`: sharp inductive proof of
     `Real.logb 2 L.card / Real.logb 2 Δ ≤ (goodCycleLengthsSubgraph G X (S ⊔ T)).card` under the
     antichain hypothesis and a forward-neighbor bound `≤ Δ` on `S`, specialized both to maximum
     degree `Δ(S) ≤ Δ` and directly to `k`-ordered graphs (`Δ = k`).
3. **Logarithmic cycle-length bounds**:
   - `IsKOrdered.logb_sub_three_div_le_card_cycleLengths` and
     `IsKOrdered.logb_le_card_cycleLengths` in `k`-ordered graphs (`3 ≤ k`, `k + 1 ≤ |V|`).
   - `IsDegreeCritical.logb_sub_three_div_le_card_cycleLengths`,
     `IsDegreeCritical.logb_le_card_cycleLengths`,
     `IsDegreeCritical.logb_sub_three_div_le_card_cycleLengths_three`,
     `IsDegreeCritical.logb_le_card_cycleLengths_three`, and
     `exists_const_logb_le_card_cycleLengths_three` for degree `k`-critical and unconditional
     degree `3`-critical graphs (confirming `SimpleGraph.NarinsPokrovskiySzaboManyCyclesConjecture`
     up to a constant factor).

## Main declarations

- `goodCycleLengthsSubgraph`, `goodCycleLengths`, `goodCycleLengthsSubgraph_def`,
  `goodCycleLengths_def`, `mem_goodCycleLengthsSubgraph_iff`, `mem_goodCycleLengths_iff`,
  `goodCycleLengthsSubgraph_mono`, `goodCycleLengthsSubgraph_subset_goodCycleLengths`,
  `goodCycleLengths_subset_cycleLengths`, `goodCycleLengthsSubgraph_subset_cycleLengths`,
  `goodCycleLengthsSubgraph_subset_cycleLengths_coe`,
  `isCycle_append_reverse_iff_of_isForwardWalk`
- `lem_C1_counterexample_not_antichain`
- `lem_C1_of_forwardNeighbors_le`, `lem_C1`, `IsKOrdered.lem_C1`
- `IsKOrdered.logb_sub_three_div_le_card_cycleLengths`, `IsKOrdered.logb_le_card_cycleLengths`
- `IsDegreeCritical.logb_sub_three_div_le_card_cycleLengths`,
  `IsDegreeCritical.logb_le_card_cycleLengths`,
  `IsDegreeCritical.logb_sub_three_div_le_card_cycleLengths_three`,
  `IsDegreeCritical.logb_le_card_cycleLengths_three`,
  `exists_const_logb_le_card_cycleLengths_three`

## Source correspondence

Corresponds to `main.tex` (arXiv:2504.11656):
- Good cycles `\mathcal{C}_1(G)` (lines 939–940): `goodCycleLengthsSubgraph`, `goodCycleLengths`.
- Lemma `\label{lem:C1}` (lines 942–965): `lem_C1_of_forwardNeighbors_le`, `lem_C1`,
  `IsKOrdered.lem_C1`, and `lem_C1_counterexample_not_antichain`.
- Theorem `\label{thm:ord->uppc(G)}` (lines 696–699, 968–982):
  `IsKOrdered.logb_sub_three_div_le_card_cycleLengths`, `IsKOrdered.logb_le_card_cycleLengths`.
- Theorem `\label{thm:d-3-cCL}` and relation to Conjecture `\label{conj:manycycles}`
  (lines 118–135, 984): `IsDegreeCritical.logb_le_card_cycleLengths`,
  `IsDegreeCritical.logb_le_card_cycleLengths_three`,
  `exists_const_logb_le_card_cycleLengths_three`.

## Formalization Notes

1. **Missing antichain hypothesis in Lemma `\label{lem:C1}` (lines 942–944)**: The standalone
   statement of Lemma `\label{lem:C1}` omits the standing Section 4 context (lines 875, 885, 927)
   that `L` is an antichain under `⪯` (`IsForwardAntichain G X L`). Without this condition, `S`
   and `T` need not be internally vertex-disjoint and can share a cut-vertex separating leaf pairs,
   making `|\mathcal{C}_1(S \cup T)| \ge \log |L| / \log \Delta` false. We verify this via
   `lem_C1_counterexample_not_antichain` on `Fin 9` (`k = 3`, `Δ = 3`, `|L| = 4`), where `(G, X)`
   is `3`-ordered, `S` and `T` are fair forward- and backward-directed trees of radius `2` with
   `Δ(S) = 3` and `L(S) = L(T) = {2, 3, 5, 6}`, yet `goodCycleLengthsSubgraph G X (S ⊔ T) ⊆ {4}`,
   so its cardinality is at most `1 < log₂ 4 / log₂ 3`. Including `IsForwardAntichain G X L`
   (supplied by Lemma `\label{lem:perfect 2tree}` at line 972) restores Lemma `\label{lem:C1}`.
2. **Forward-neighbor vs. full-degree bound in Theorem `\label{thm:ord->uppc(G)}` (line 974)**:
   Line 974 states that in a `k`-ordered graph `(G, X)`, a forward-directed tree `S` has maximum
   degree at most `k`. An internal non-root vertex of `S` can have `1` backward parent edge and `k`
   forward child edges (degree `k + 1` in `S`), whereas at the root of `S` (and of every restricted
   forward-directed subtree `S₀ ≤ S`) every incident edge in `S` is forward, giving degree at most
   `forwardDeg ≤ k`. Proving `lem_C1_of_forwardNeighbors_le` under forward-neighbor control `≤ Δ`
   yields both `lem_C1` (`Δ(S) ≤ Δ`) and `IsKOrdered.lem_C1` (`2 ≤ k`).
-/

public section

namespace Papers.arxiv_2504_11656

open SimpleGraph

/-! ### 1. Good Cycles -/

section GoodCycles

variable {V : Type*}

/-- The finset of lengths of *good cycles* under vertex ordering `X` contained in a subgraph `H`
of `G`: simple cycles of the form `P₁.append P₂.reverse` where `P₁` and `P₂` are forward
`(u, v)`-walks contained in `H`. -/
noncomputable def goodCycleLengthsSubgraph (G : SimpleGraph V) [Fintype V]
    (X : Fin (Fintype.card V) ≃ V) (H : G.Subgraph) : Finset ℕ := by
  classical
  exact (Finset.range (Fintype.card V + 1)).filter fun l ↦
    ∃ (u v : V) (P₁ P₂ : G.Walk u v),
      P₁.toSubgraph ≤ H ∧ P₂.toSubgraph ≤ H ∧
      IsForwardWalk X P₁ ∧ IsForwardWalk X P₂ ∧
      (P₁.append P₂.reverse).IsCycle ∧ (P₁.append P₂.reverse).length = l

/-- The finset of lengths of good cycles in `G` under vertex ordering `X`. -/
noncomputable def goodCycleLengths (G : SimpleGraph V) [Fintype V]
    (X : Fin (Fintype.card V) ≃ V) : Finset ℕ :=
  goodCycleLengthsSubgraph G X ⊤

theorem goodCycleLengthsSubgraph_def (G : SimpleGraph V) [Fintype V]
    (X : Fin (Fintype.card V) ≃ V) (H : G.Subgraph)
    [DecidablePred fun l ↦
      ∃ (u v : V) (P₁ P₂ : G.Walk u v),
        P₁.toSubgraph ≤ H ∧ P₂.toSubgraph ≤ H ∧
        IsForwardWalk X P₁ ∧ IsForwardWalk X P₂ ∧
        (P₁.append P₂.reverse).IsCycle ∧ (P₁.append P₂.reverse).length = l] :
    goodCycleLengthsSubgraph G X H =
      (Finset.range (Fintype.card V + 1)).filter fun l ↦
        ∃ (u v : V) (P₁ P₂ : G.Walk u v),
          P₁.toSubgraph ≤ H ∧ P₂.toSubgraph ≤ H ∧
          IsForwardWalk X P₁ ∧ IsForwardWalk X P₂ ∧
          (P₁.append P₂.reverse).IsCycle ∧ (P₁.append P₂.reverse).length = l := by
  classical
  ext l
  simp [goodCycleLengthsSubgraph]

theorem goodCycleLengths_def (G : SimpleGraph V) [Fintype V]
    (X : Fin (Fintype.card V) ≃ V) :
    goodCycleLengths G X = goodCycleLengthsSubgraph G X ⊤ := by
  rfl

section GoodCyclesAPI

variable {G : SimpleGraph V} [Fintype V] {X : Fin (Fintype.card V) ≃ V}

/-- Membership characterization for `goodCycleLengthsSubgraph`. -/
@[simp, grind =]
theorem mem_goodCycleLengthsSubgraph_iff {H : G.Subgraph} {l : ℕ} :
    l ∈ goodCycleLengthsSubgraph G X H ↔
      ∃ (u v : V) (P₁ P₂ : G.Walk u v),
        P₁.toSubgraph ≤ H ∧ P₂.toSubgraph ≤ H ∧
        IsForwardWalk X P₁ ∧ IsForwardWalk X P₂ ∧
        (P₁.append P₂.reverse).IsCycle ∧ (P₁.append P₂.reverse).length = l := by
  classical
  simp only [goodCycleLengthsSubgraph, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨u, v, P₁, P₂, -, -, -, -, hc, rfl⟩
  have hle : (P₁.append P₂.reverse).support.tail.length ≤ Fintype.card V :=
    hc.support_nodup.length_le_card
  rw [List.length_tail, Walk.length_support, Nat.add_sub_cancel] at hle; omega

/-- Membership characterization for `goodCycleLengths`. -/
@[simp, grind =]
theorem mem_goodCycleLengths_iff {l : ℕ} :
    l ∈ goodCycleLengths G X ↔
      ∃ (u v : V) (P₁ P₂ : G.Walk u v),
        IsForwardWalk X P₁ ∧ IsForwardWalk X P₂ ∧
        (P₁.append P₂.reverse).IsCycle ∧ (P₁.append P₂.reverse).length = l := by
  simp [goodCycleLengths_def]

/-- Monotonicity of `goodCycleLengthsSubgraph` with respect to subgraph inclusion. -/
theorem goodCycleLengthsSubgraph_mono {H₁ H₂ : G.Subgraph} (h : H₁ ≤ H₂) :
    goodCycleLengthsSubgraph G X H₁ ⊆ goodCycleLengthsSubgraph G X H₂ := fun _ hl ↦ by
  obtain ⟨u, v, P₁, P₂, hP₁, hP₂, hf₁, hf₂, hc, hlen⟩ := mem_goodCycleLengthsSubgraph_iff.mp hl
  exact mem_goodCycleLengthsSubgraph_iff.mpr
    ⟨u, v, P₁, P₂, hP₁.trans h, hP₂.trans h, hf₁, hf₂, hc, hlen⟩

/-- Every good cycle length in a subgraph `H` is a good cycle length in `G`. -/
theorem goodCycleLengthsSubgraph_subset_goodCycleLengths (H : G.Subgraph) :
    goodCycleLengthsSubgraph G X H ⊆ goodCycleLengths G X :=
  goodCycleLengthsSubgraph_mono le_top

/-- Every good cycle length in `G` is a cycle length of `G`. -/
theorem goodCycleLengths_subset_cycleLengths :
    goodCycleLengths G X ⊆ cycleLengths G := fun _ hl ↦ by
  obtain ⟨u, _, P₁, P₂, -, -, hc, hlen⟩ := mem_goodCycleLengths_iff.mp hl
  exact mem_cycleLengths_iff.mpr ⟨u, P₁.append P₂.reverse, hc, hlen⟩

/-- Every good cycle length in a subgraph `H` is a cycle length of `G`. -/
theorem goodCycleLengthsSubgraph_subset_cycleLengths (H : G.Subgraph) :
    goodCycleLengthsSubgraph G X H ⊆ cycleLengths G :=
  (goodCycleLengthsSubgraph_subset_goodCycleLengths H).trans goodCycleLengths_subset_cycleLengths

/-- Every good cycle length in a subgraph `H` is a cycle length of `H.coe`. -/
theorem goodCycleLengthsSubgraph_subset_cycleLengths_coe (H : G.Subgraph) [Fintype H.verts] :
    goodCycleLengthsSubgraph G X H ⊆ cycleLengths H.coe := fun _ hl ↦ by
  obtain ⟨u, v, P₁, P₂, hP₁, hP₂, -, -, hc, rfl⟩ := mem_goodCycleLengthsSubgraph_iff.mp hl
  let c := P₁.append P₂.reverse
  have hc_le : c.toSubgraph ≤ H := by
    rw [Walk.toSubgraph_append, Walk.toSubgraph_reverse]; exact sup_le hP₁ hP₂
  let cH := c.mapToSubgraph.map (Subgraph.inclusion hc_le)
  have hcH_map : cH.map H.hom = c := (Walk.map_map _ _ _).trans c.map_mapToSubgraph_hom
  have hc_map : (cH.map H.hom).IsCycle := by rw [hcH_map]; exact hc
  have hcH_cyc : cH.IsCycle := Walk.IsCycle.of_map hc_map
  have hcH_len : cH.length = c.length :=
    (Walk.length_map H.hom cH).symm.trans (congrArg Walk.length hcH_map)
  exact mem_cycleLengths_iff.mpr ⟨_, cH, hcH_cyc, hcH_len⟩

private lemma isForwardWalk_eq_nil_of_same {u : V} {P : G.Walk u u}
    (hP : IsForwardWalk X P) : P = .nil := by
  cases P with
  | nil => rfl
  | cons _ q =>
    simp only [isForwardWalk_cons] at hP
    exact absurd (lt_of_lt_of_le hP.1 (hP.2.le_symm_of_mem_support q.end_mem_support))
      (lt_irrefl _)

private lemma isForwardWalk_length_eq_one_of_edge_endpoints {u v : V} {P : G.Walk u v}
    (hP : IsForwardWalk X P) (he : s(u, v) ∈ P.edges) : P.length = 1 := by
  cases P with
  | nil => simp at he
  | @cons _ w _ _ q =>
    simp only [isForwardWalk_cons] at hP
    simp only [Walk.edges_cons, List.mem_cons] at he
    rcases he with heq | hmem
    · rcases Sym2.eq_iff.mp heq with ⟨-, rfl⟩ | ⟨rfl, -⟩
      · rw [isForwardWalk_eq_nil_of_same hP.2]; rfl
      · exact absurd hP.1 (lt_irrefl _)
    · have hu_mem : u ∈ q.support := Walk.fst_mem_support_of_mem_edges q hmem
      exact absurd (lt_of_lt_of_le hP.1 (hP.2.le_symm_of_mem_support hu_mem)) (lt_irrefl _)

omit [Fintype V] in
private lemma walk_eq_of_length_eq_one {u v : V} {P₁ P₂ : G.Walk u v}
    (h₁ : P₁.length = 1) (h₂ : P₂.length = 1) : P₁ = P₂ := by
  cases P₁ with
  | nil => simp at h₁
  | cons _ q₁ =>
    cases q₁ with
    | cons _ _ => simp at h₁
    | nil =>
      cases P₂ with
      | nil => simp at h₂
      | cons _ q₂ =>
        cases q₂ with
        | cons _ _ => simp at h₂
        | nil => rfl

omit [Fintype V] in
private lemma mem_support_tail_of_ne_start {a b z : V} {p : G.Walk a b}
    (hz : z ∈ p.support) (hne : z ≠ a) : z ∈ p.support.tail := by
  cases p with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at hz; exact absurd hz hne
  | cons _ _ => simp only [Walk.support_cons, List.mem_cons] at hz; exact hz.resolve_left hne

omit [Fintype V] in
private lemma not_mem_support_tail_of_isPath' {a b : V} {p : G.Walk a b} (hp : p.IsPath) :
    a ∉ p.support.tail := by
  cases p with
  | nil => simp
  | cons _ _ =>
    have hnd := hp.support_nodup; simp only [Walk.support_cons, List.nodup_cons] at hnd
    exact hnd.1

/-- For two forward `(u, v)`-walks `P₁` and `P₂`, `P₁.append P₂.reverse` is a simple cycle if and
only if `u ≠ v`, `P₁ ≠ P₂`, and `P₁` and `P₂` share no vertices outside `{u, v}`. -/
theorem isCycle_append_reverse_iff_of_isForwardWalk {u v : V} {P₁ P₂ : G.Walk u v}
    (h₁ : IsForwardWalk X P₁) (h₂ : IsForwardWalk X P₂) :
    (P₁.append P₂.reverse).IsCycle ↔
      u ≠ v ∧ P₁ ≠ P₂ ∧ ∀ z, z ∈ P₁.support → z ∈ P₂.support → z = u ∨ z = v := by
  constructor
  · intro hc
    have huv : u ≠ v := by
      rintro rfl
      rw [isForwardWalk_eq_nil_of_same h₁, isForwardWalk_eq_nil_of_same h₂] at hc
      exact hc.ne_nil rfl
    have hne : P₁ ≠ P₂ := by
      rintro rfl
      cases P₁ with
      | nil => exact huv rfl
      | cons _ _ =>
        have hnd := hc.edges_nodup
        simp only [Walk.reverse_cons, Walk.edges_append, Walk.edges_cons, List.cons_append,
          List.nodup_cons, List.mem_append] at hnd
        exact hnd.1 (Or.inr (Or.inr (List.mem_cons.mpr (Or.inl Sym2.eq_swap))))
    refine ⟨huv, hne, fun z hz₁ hz₂ ↦ ?_⟩
    by_contra hnot; push Not at hnot
    have ht₁ := mem_support_tail_of_ne_start hz₁ hnot.1
    have ht₂ := mem_support_tail_of_ne_start (p := P₂.reverse)
      (by simpa [Walk.support_reverse] using hz₂) hnot.2
    have hnd := hc.support_nodup
    rw [Walk.tail_support_append, List.nodup_append] at hnd
    exact hnd.2.2 z ht₁ z ht₂ rfl
  · rintro ⟨huv, hne, hdisj⟩
    rw [Walk.isCycle_def]
    have hnot_nil : P₁.append P₂.reverse ≠ .nil := by
      cases P₁ with
      | nil => exact absurd rfl huv
      | cons _ _ => simp
    have htail_nd : (P₁.append P₂.reverse).support.tail.Nodup := by
      rw [Walk.tail_support_append, List.nodup_append]
      refine ⟨h₁.isPath.support_nodup.tail, h₂.isPath.reverse.support_nodup.tail,
        fun z hz₁ _ hz₂ hzeq ↦ ?_⟩
      subst hzeq
      rcases hdisj z (List.mem_of_mem_tail hz₁)
          (by simpa [Walk.support_reverse] using List.mem_of_mem_tail hz₂) with rfl | rfl
      · exact not_mem_support_tail_of_isPath' h₁.isPath hz₁
      · exact not_mem_support_tail_of_isPath' h₂.isPath.reverse hz₂
    have htrail : (P₁.append P₂.reverse).IsTrail := by
      rw [Walk.isTrail_def, Walk.edges_append, List.nodup_append]
      refine ⟨h₁.isPath.isTrail.edges_nodup, h₂.isPath.reverse.isTrail.edges_nodup,
        fun e he₁ _ he₂ heeq ↦ ?_⟩
      subst heeq
      rw [Walk.edges_reverse, List.mem_reverse] at he₂
      induction e using Sym2.ind with
      | _ a b =>
        have hadj : G.Adj a b := P₁.adj_of_mem_edges he₁
        have ha := hdisj a (Walk.fst_mem_support_of_mem_edges P₁ he₁)
          (Walk.fst_mem_support_of_mem_edges P₂ he₂)
        have hb := hdisj b (Walk.snd_mem_support_of_mem_edges P₁ he₁)
          (Walk.snd_mem_support_of_mem_edges P₂ he₂)
        have he_uv : s(a, b) = s(u, v) := by
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          · exact absurd rfl hadj.ne
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hadj.ne
        rw [he_uv] at he₁ he₂
        exact hne (walk_eq_of_length_eq_one
          (isForwardWalk_length_eq_one_of_edge_endpoints h₁ he₁)
          (isForwardWalk_length_eq_one_of_edge_endpoints h₂ he₂))
    exact ⟨htrail, hnot_nil, htail_nd⟩

end GoodCyclesAPI

end GoodCycles

/-! ### 2. Erratum Counterexample to `\label{lem:C1}` Without `IsForwardAntichain` -/

section CounterexampleC1

private def ceSAdj (a b : Fin 9) : Bool :=
  (a == 0 && (b == 1 || b == 4)) || (b == 0 && (a == 1 || a == 4)) ||
  (a == 1 && (b == 2 || b == 3)) || (b == 1 && (a == 2 || a == 3)) ||
  (a == 4 && (b == 5 || b == 6)) || (b == 4 && (a == 5 || a == 6))

private def ceTAdj (a b : Fin 9) : Bool :=
  (a == 8 && (b == 4 || b == 7)) || (b == 8 && (a == 4 || a == 7)) ||
  (a == 4 && (b == 2 || b == 3)) || (b == 4 && (a == 2 || a == 3)) ||
  (a == 7 && (b == 5 || b == 6)) || (b == 7 && (a == 5 || a == 6))

private def ceExtraAdj (a b : Fin 9) : Bool :=
  (a == 2 && b == 3) || (b == 2 && a == 3) ||
  (a == 3 && b == 5) || (b == 3 && a == 5) ||
  (a == 5 && b == 6) || (b == 5 && a == 6) ||
  (a == 6 && b == 8) || (b == 6 && a == 8)

private def ceGraph : SimpleGraph (Fin 9) where
  Adj a b := (ceSAdj a b || ceTAdj a b || ceExtraAdj a b) = true
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableRelCeGraphAdj : DecidableRel ceGraph.Adj :=
  fun a b ↦ inferInstanceAs (Decidable ((ceSAdj a b || ceTAdj a b || ceExtraAdj a b) = true))

private def ceSubS : ceGraph.Subgraph where
  verts := {x : Fin 9 | x.val ≤ 6}
  Adj a b := ceSAdj a b = true
  adj_sub {a b} h := by revert a b h; decide
  edge_vert {a b} h := by revert a b h; decide
  symm := ⟨by decide⟩

private def ceSubT : ceGraph.Subgraph where
  verts := {x : Fin 9 | 2 ≤ x.val}
  Adj a b := ceTAdj a b = true
  adj_sub {a b} h := by revert a b h; decide
  edge_vert {a b} h := by revert a b h; decide
  symm := ⟨by decide⟩

private def ceColor (x : Fin 9) : Bool := x == 1 || x == 4 || x == 7

private lemma ceSup_adj_color {a b : Fin 9} (h : (ceSubS ⊔ ceSubT).Adj a b) :
    ceColor b = !ceColor a := by
  have h' : (ceSAdj a b || ceTAdj a b) = true := by
    rcases h with hS | hT
    · change ceSAdj a b = true at hS; simp [hS]
    · change ceTAdj a b = true at hT; simp [hT]
  clear h; revert a b h'; decide

private lemma ceSup_walk_even_of_closed {u v : Fin 9} (p : ceGraph.Walk u v)
    (hp : p.toSubgraph ≤ ceSubS ⊔ ceSubT) :
    (ceColor u = ceColor v) ↔ Even p.length := by
  induction p with
  | nil => simp
  | @cons a b c _ q ih =>
    have hab : (ceSubS ⊔ ceSubT).Adj a b := (le_sup_left.trans hp).2 (by simp)
    have hq : q.toSubgraph ≤ ceSubS ⊔ ceSubT := le_sup_right.trans hp
    have hcol := ceSup_adj_color hab
    rw [Walk.length_cons, Nat.even_add_one, ← ih hq]
    cases hca : ceColor a <;> cases hcc : ceColor c <;> simp_all

private lemma ceSup_fwd_no_jump {a b : Fin 9} (h : (ceSubS ⊔ ceSubT).Adj a b) (hlt : a < b) :
    ¬(a.val < 4 ∧ 4 < b.val) := by
  have h' : (ceSAdj a b || ceTAdj a b) = true := by
    rcases h with hS | hT
    · change ceSAdj a b = true at hS; simp [hS]
    · change ceTAdj a b = true at hT; simp [hT]
  clear h; revert a b h' hlt; decide

private lemma ceSup_fwd_mem_four {u v : Fin 9} (p : ceGraph.Walk u v)
    (hp_sub : p.toSubgraph ≤ ceSubS ⊔ ceSubT)
    (hp_fwd : IsForwardWalk (finCongr (Fintype.card_fin 9)) p)
    (hu : u.val < 4) (hv : 4 < v.val) : (4 : Fin 9) ∈ p.support := by
  induction p with
  | nil => omega
  | @cons a b c _ q ih =>
    simp only [isForwardWalk_cons] at hp_fwd
    have hab : (ceSubS ⊔ ceSubT).Adj a b := (le_sup_left.trans hp_sub).2 (by simp)
    have hno := ceSup_fwd_no_jump hab (by simpa using hp_fwd.1)
    rcases eq_or_lt_of_le (by omega : b.val ≤ 4) with hbeq | hblt
    · have hb4 : b = 4 := Fin.ext hbeq
      subst hb4; exact List.mem_cons_of_mem _ (Walk.start_mem_support q)
    · exact List.mem_cons_of_mem _ (ih (le_sup_right.trans hp_sub) hp_fwd.2 hblt hv)

private instance instDecidableMemCeSubSVerts : DecidablePred (· ∈ ceSubS.verts) :=
  fun x ↦ inferInstanceAs (Decidable (x.val ≤ 6))

private instance instDecidableRelCeSubSCoeAdj : DecidableRel ceSubS.coe.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (ceSAdj a.1 b.1 = true))

private instance instDecidableMemCeSubTVerts : DecidablePred (· ∈ ceSubT.verts) :=
  fun x ↦ inferInstanceAs (Decidable (2 ≤ x.val))

private instance instDecidableRelCeSubTCoeAdj : DecidableRel ceSubT.coe.Adj :=
  fun a b ↦ inferInstanceAs (Decidable (ceTAdj a.1 b.1 = true))

private abbrev vS (x : Fin 9) (hx : x.val ≤ 6 := by decide) : ceSubS.verts := ⟨x, hx⟩
private abbrev vT (x : Fin 9) (hx : 2 ≤ x.val := by decide) : ceSubT.verts := ⟨x, hx⟩
private lemma ceSubS_adj (a b : ceSubS.verts) (h : ceSAdj a.1 b.1 = true) : ceSubS.coe.Adj a b := h
private lemma ceSubT_adj (a b : ceSubT.verts) (h : ceTAdj a.1 b.1 = true) : ceSubT.coe.Adj a b := h

private def cePathS : (w : ceSubS.verts) → ceSubS.coe.Walk (vS 0) w
  | ⟨0, _⟩ => .nil
  | ⟨1, hw⟩ => Walk.cons (ceSubS_adj (vS 0) ⟨1, hw⟩ (by dsimp; decide)) .nil
  | ⟨2, hw⟩ => Walk.cons (ceSubS_adj (vS 0) (vS 1) (by decide))
      (Walk.cons (ceSubS_adj (vS 1) ⟨2, hw⟩ (by dsimp; decide)) .nil)
  | ⟨3, hw⟩ => Walk.cons (ceSubS_adj (vS 0) (vS 1) (by decide))
      (Walk.cons (ceSubS_adj (vS 1) ⟨3, hw⟩ (by dsimp; decide)) .nil)
  | ⟨4, hw⟩ => Walk.cons (ceSubS_adj (vS 0) ⟨4, hw⟩ (by dsimp; decide)) .nil
  | ⟨5, hw⟩ => Walk.cons (ceSubS_adj (vS 0) (vS 4) (by decide))
      (Walk.cons (ceSubS_adj (vS 4) ⟨5, hw⟩ (by dsimp; decide)) .nil)
  | ⟨6, hw⟩ => Walk.cons (ceSubS_adj (vS 0) (vS 4) (by decide))
      (Walk.cons (ceSubS_adj (vS 4) ⟨6, hw⟩ (by dsimp; decide)) .nil)
  | ⟨7, hw⟩ => absurd hw (by decide)
  | ⟨8, hw⟩ => absurd hw (by decide)

private def cePathT : (w : ceSubT.verts) → ceSubT.coe.Walk w (vT 8)
  | ⟨0, hw⟩ => absurd hw (by decide)
  | ⟨1, hw⟩ => absurd hw (by decide)
  | ⟨2, hw⟩ => Walk.cons (ceSubT_adj ⟨2, hw⟩ (vT 4) (by dsimp; decide))
      (Walk.cons (ceSubT_adj (vT 4) (vT 8) (by decide)) .nil)
  | ⟨3, hw⟩ => Walk.cons (ceSubT_adj ⟨3, hw⟩ (vT 4) (by dsimp; decide))
      (Walk.cons (ceSubT_adj (vT 4) (vT 8) (by decide)) .nil)
  | ⟨4, hw⟩ => Walk.cons (ceSubT_adj ⟨4, hw⟩ (vT 8) (by dsimp; decide)) .nil
  | ⟨5, hw⟩ => Walk.cons (ceSubT_adj ⟨5, hw⟩ (vT 7) (by dsimp; decide))
      (Walk.cons (ceSubT_adj (vT 7) (vT 8) (by decide)) .nil)
  | ⟨6, hw⟩ => Walk.cons (ceSubT_adj ⟨6, hw⟩ (vT 7) (by dsimp; decide))
      (Walk.cons (ceSubT_adj (vT 7) (vT 8) (by decide)) .nil)
  | ⟨7, hw⟩ => Walk.cons (ceSubT_adj ⟨7, hw⟩ (vT 8) (by dsimp; decide)) .nil
  | ⟨8, _⟩ => .nil

/-- **Counterexample to the standalone statement of Lemma `\label{lem:C1}` without
`IsForwardAntichain`**: there exist a `3`-ordered `9`-vertex graph `(G, X)`, a leaf finset `L` of
cardinality `4`, a fair forward-directed tree `S` of radius `2` with `Δ(S) ≤ 3`, and a fair
backward-directed tree `T` of radius `2` with `L(S) = L(T) = L`, such that `S ⊔ T` has at most one
good cycle length (`{4}`), strictly smaller than `log₂ |L| / log₂ 3 = 2 / log₂ 3`. -/
theorem lem_C1_counterexample_not_antichain :
    ∃ (G : SimpleGraph (Fin 9)) (_ : DecidableRel G.Adj)
      (X : Fin (Fintype.card (Fin 9)) ≃ Fin 9)
      (L : Finset (Fin 9)) (S T : G.Subgraph)
      (_ : Fintype S.verts) (_ : DecidableRel S.coe.Adj)
      (u v : Fin 9) (qS qT : ℕ),
      IsKOrdered 3 G X ∧ 2 ≤ L.card ∧ ¬IsForwardAntichain G X L ∧
      IsForwardDirected G X S u ∧ IsBackwardDirected G X T v ∧
      IsFairRootedTree G S u qS ∧ IsFairRootedTree G T v qT ∧
      subgraphLeafSet G S = (L : Set (Fin 9)) ∧
      subgraphLeafSet G T = (L : Set (Fin 9)) ∧
      (∀ x : S.verts, S.coe.degree x ≤ 3) ∧
      ((goodCycleLengthsSubgraph G X (S ⊔ T)).card : ℝ) <
        Real.logb 2 (L.card : ℝ) / Real.logb 2 (3 : ℝ) := by
  let X : Fin (Fintype.card (Fin 9)) ≃ Fin 9 := finCongr (Fintype.card_fin 9)
  let L : Finset (Fin 9) := {2, 3, 5, 6}
  have hS_sub : ceSubS.IsSubtree := by
    rw [Subgraph.isSubtree_def, isTree_iff_connected_and_card]
    have : Nonempty ceSubS.verts := ⟨vS 0⟩
    refine ⟨⟨fun a b ↦ (cePathS a).reverse.reachable.trans (cePathS b).reachable⟩, ?_⟩
    rw [← ceSubS.coe.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      Nat.card_eq_fintype_card]; decide
  have hT_sub : ceSubT.IsSubtree := by
    rw [Subgraph.isSubtree_def, isTree_iff_connected_and_card]
    have : Nonempty ceSubT.verts := ⟨vT 8⟩
    refine ⟨⟨fun a b ↦ (cePathT a).reachable.trans (cePathT b).reverse.reachable⟩, ?_⟩
    rw [← ceSubT.coe.coe_edgeFinset, Nat.card_coe_set_eq, Set.ncard_coe_finset,
      Nat.card_eq_fintype_card]; decide
  have hS_path_isPath : ∀ w : ceSubS.verts, (cePathS w).IsPath := by
    rintro ⟨w, hw⟩
    fin_cases w <;>
      first | exact absurd hw (by decide) | simp [cePathS, Walk.isPath_def, Subtype.ext_iff]
  have hT_path_isPath : ∀ w : ceSubT.verts, (cePathT w).IsPath := by
    rintro ⟨w, hw⟩
    fin_cases w <;>
      first | exact absurd hw (by decide) | simp [cePathT, Walk.isPath_def, Subtype.ext_iff]
  have hS_fwd : IsForwardDirected ceGraph X ceSubS 0 := by
    rw [isForwardDirected_def]
    refine ⟨hS_sub, by decide, fun w ↦ ?_, Or.inl ?_⟩
    · rw [← hS_sub.isTree.uniquePath_eq_of_isPath (hS_path_isPath w)]
      rcases w with ⟨w, hw⟩
      fin_cases w <;>
        first
        | exact absurd hw (by decide)
        | (dsimp only [cePathS]; repeat rw [Walk.map_cons]
           rw [Walk.map_nil]; repeat rw [isForwardWalk_cons]
           first
           | exact isForwardWalk_nil
           | (simp only [isForwardWalk_nil, and_true]; dsimp [X]; decide))
    · rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]; decide
  have hT_bwd : IsBackwardDirected ceGraph X ceSubT 8 := by
    rw [isBackwardDirected_iff]
    refine ⟨hT_sub, by decide, fun w ↦ ?_, Or.inl ?_⟩
    · rw [← hT_sub.isTree.uniquePath_eq_of_isPath (hT_path_isPath w)]
      rcases w with ⟨w, hw⟩
      fin_cases w <;>
        first
        | exact absurd hw (by decide)
        | (dsimp only [cePathT]; repeat rw [Walk.map_cons]
           rw [Walk.map_nil]; repeat rw [isForwardWalk_cons]
           first
           | exact isForwardWalk_nil
           | (simp only [isForwardWalk_nil, and_true]; dsimp [X]; decide))
    · rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]; decide
  have hS_leaf : subgraphLeafSet ceGraph ceSubS = (L : Set (Fin 9)) := by
    rw [subgraphLeafSet_eq_image_treeLeaves, treeLeaves_def]
    exact congrArg (fun s : Finset (Fin 9) ↦ (s : Set (Fin 9)))
      (by decide : ((Finset.univ.filter fun v ↦ ceSubS.coe.degree v ≤ 1).image Subtype.val) = L)
  have hT_leaf : subgraphLeafSet ceGraph ceSubT = (L : Set (Fin 9)) := by
    rw [subgraphLeafSet_eq_image_treeLeaves, treeLeaves_def]
    exact congrArg (fun s : Finset (Fin 9) ↦ (s : Set (Fin 9)))
      (by decide : ((Finset.univ.filter fun v ↦ ceSubT.coe.degree v ≤ 1).image Subtype.val) = L)
  have hS_fair : IsFairRootedTree ceGraph ceSubS 0 2 := by
    rw [isFairRootedTree_iff_subgraphLeafSet, hS_leaf]
    refine ⟨hS_sub, by decide, fun w hwL hwS ↦ ?_⟩
    rw [← hS_sub.isTree.uniquePath_length_eq_dist,
      ← hS_sub.isTree.uniquePath_eq_of_isPath (hS_path_isPath ⟨w, hwS⟩)]
    fin_cases w <;> first | exact absurd hwL (by decide) | simp [cePathS]
  have hT_fair : IsFairRootedTree ceGraph ceSubT 8 2 := by
    rw [isFairRootedTree_iff_subgraphLeafSet, hT_leaf]
    refine ⟨hT_sub, by decide, fun w hwL hwT ↦ ?_⟩
    rw [SimpleGraph.dist_comm, ← hT_sub.isTree.uniquePath_length_eq_dist,
      ← hT_sub.isTree.uniquePath_eq_of_isPath (hT_path_isPath ⟨w, hwT⟩)]
    fin_cases w <;> first | exact absurd hwL (by decide) | simp [cePathT]
  have hX_ord : IsKOrdered 3 ceGraph X := by
    rw [isKOrdered_def]
    have hfd : ∀ i : Fin (Fintype.card (Fin 9)), i.val + 2 < Fintype.card (Fin 9) →
        2 ≤ ((ceGraph.neighborFinset (X i)).filter fun y ↦ i < X.symm y).card ∧
          ((ceGraph.neighborFinset (X i)).filter fun y ↦ i < X.symm y).card ≤ 3 := by
      dsimp only [X]; decide
    have hbd : ∀ i : Fin (Fintype.card (Fin 9)), 0 < i.val →
        1 ≤ ((ceGraph.neighborFinset (X i)).filter fun y ↦ X.symm y < i).card := by
      dsimp only [X]; decide
    refine ⟨⟨by decide, by decide⟩, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
    · rw [forwardDeg_def, forwardNeighbors_def]; exact hfd i hi
    · rw [backwardDeg_def, backwardNeighbors_def]; exact hbd i hi
  have hnot_anti : ¬IsForwardAntichain ceGraph X L := by
    intro hanti
    let p25 : ceGraph.Walk 2 5 :=
      Walk.cons (by decide : ceGraph.Adj 2 4) (Walk.cons (by decide : ceGraph.Adj 4 5) Walk.nil)
    exact isForwardAntichain_iff.mp hanti 2 (by decide) 5 (by decide) (by decide)
      ⟨p25, by simp [p25, X]⟩
  have hdegS : ∀ x : ceSubS.verts, ceSubS.coe.degree x ≤ 3 := by decide
  have hmem_le4 : ∀ z : Fin 9, z.val ≤ 4 → z ∈ ({0, 1, 2, 3, 4} : Finset (Fin 9)) := by decide
  have hmem_ge4 : ∀ z : Fin 9, 4 ≤ z.val → z ∈ ({4, 5, 6, 7, 8} : Finset (Fin 9)) := by decide
  have hgood_sub : goodCycleLengthsSubgraph ceGraph X (ceSubS ⊔ ceSubT) ⊆ {4} := by
    intro l hl
    rw [Finset.mem_singleton]
    obtain ⟨u, v, P₁, P₂, hP₁_sub, hP₂_sub, hP₁_fwd, hP₂_fwd, hc, rfl⟩ :=
      mem_goodCycleLengthsSubgraph_iff.mp hl
    obtain ⟨huv, -, hdisj⟩ := (isCycle_append_reverse_iff_of_isForwardWalk hP₁_fwd hP₂_fwd).mp hc
    have huv_lt : u.val < v.val := lt_of_le_of_ne
      (by simpa [X] using hP₁_fwd.le_symm_of_mem_support P₁.end_mem_support)
      (fun h ↦ huv (Fin.ext h))
    have hno_cross : ¬(u.val < 4 ∧ 4 < v.val) := fun ⟨hu4, hv4⟩ ↦ by
      rcases hdisj 4 (ceSup_fwd_mem_four P₁ hP₁_sub hP₁_fwd hu4 hv4)
          (ceSup_fwd_mem_four P₂ hP₂_sub hP₂_fwd hu4 hv4) with h4u | h4v
      · rw [← h4u] at hu4; omega
      · rw [← h4v] at hv4; omega
    let B : Finset (Fin 9) := if v.val ≤ 4 then {0, 1, 2, 3, 4} else {4, 5, 6, 7, 8}
    have hB_card : B.card = 5 := by dsimp only [B]; split_ifs <;> decide
    have hsupp_B : ∀ z ∈ (P₁.append P₂.reverse).support.tail, z ∈ B := by
      intro z hz
      have hz_supp : z ∈ P₁.support ∨ z ∈ P₂.support := by
        simpa [Walk.mem_support_append_iff, Walk.support_reverse] using List.mem_of_mem_tail hz
      have hzu : u.val ≤ z.val := hz_supp.elim
        (fun h ↦ by simpa [X] using hP₁_fwd.le_symm_of_mem_support h)
        (fun h ↦ by simpa [X] using hP₂_fwd.le_symm_of_mem_support h)
      have hzv : z.val ≤ v.val := hz_supp.elim
        (fun h ↦ by simpa [X] using hP₁_fwd.symm_le_of_mem_support h)
        (fun h ↦ by simpa [X] using hP₂_fwd.symm_le_of_mem_support h)
      dsimp only [B]; split_ifs with hv4
      · exact hmem_le4 z (by omega)
      · exact hmem_ge4 z (by omega)
    have hlen_le : (P₁.append P₂.reverse).length ≤ 5 := by
      have hcard_le : (P₁.append P₂.reverse).support.tail.toFinset.card ≤ B.card :=
        Finset.card_le_card fun z hz ↦ hsupp_B z (List.mem_toFinset.mp hz)
      rw [List.toFinset_card_of_nodup hc.support_nodup, List.length_tail, Walk.length_support,
        Nat.add_sub_cancel, hB_card] at hcard_le
      exact hcard_le
    have hc_sub : (P₁.append P₂.reverse).toSubgraph ≤ ceSubS ⊔ ceSubT := by
      rw [Walk.toSubgraph_append, Walk.toSubgraph_reverse]; exact sup_le hP₁_sub hP₂_sub
    obtain ⟨m, hm⟩ := (ceSup_walk_even_of_closed _ hc_sub).mp rfl
    have h3 : 3 ≤ (P₁.append P₂.reverse).length := hc.three_le_length
    omega
  have hcard_le1 : (goodCycleLengthsSubgraph ceGraph X (ceSubS ⊔ ceSubT)).card ≤ 1 :=
    le_trans (Finset.card_le_card hgood_sub) (by simp)
  have hlog3_pos : 0 < Real.logb 2 (3 : ℝ) := Real.logb_pos (by norm_num) (by norm_num)
  have hlog_lt : Real.logb 2 (3 : ℝ) < Real.logb 2 (4 : ℝ) :=
    Real.logb_lt_logb (by norm_num) (by norm_num) (by norm_num)
  have hL_card : L.card = 4 := by decide
  refine ⟨ceGraph, instDecidableRelCeGraphAdj, X, L, ceSubS, ceSubT, inferInstance, inferInstance,
    0, 8, 2, 2, hX_ord, by omega, hnot_anti, hS_fwd, hT_bwd, hS_fair, hT_fair,
    hS_leaf, hT_leaf, hdegS, ?_⟩
  rw [hL_card, Nat.cast_ofNat]
  exact lt_of_le_of_lt (b := (1 : ℝ)) (by exact_mod_cast hcard_le1)
    ((lt_div_iff₀ hlog3_pos).mpr (by linarith))

end CounterexampleC1

/-! ### 3. Good-Cycle Lower Bound in Paired Fair Directed Trees -/

section LemmaC1

variable {V : Type*}

private lemma isTree_mem_uniquePath_of_sector_ne {T : SimpleGraph V} (hT : T.IsTree)
    {o r₁ r₂ z₁ z₂ : V} (hr₁ : T.Adj o r₁) (hr₂ : T.Adj o r₂) (hne : r₁ ≠ r₂)
    (hz₁ : z₁ ∈ T.bridgeReachSet r₁ o) (hz₂ : z₂ ∈ T.bridgeReachSet r₂ o) :
    o ∈ (hT.uniquePath z₁ z₂).support := by
  have hsec₁ : z₁ ∈ hT.sector o r₁ := by rwa [← hT.bridgeReachSet_eq_sector hr₁]
  have hsec₂ : z₂ ∈ hT.sector o r₂ := by rwa [← hT.bridgeReachSet_eq_sector hr₂]
  have hd_or₁ : T.dist o r₁ = 1 := by
    rw [← hT.uniquePath_length_eq_dist, ← hT.uniquePath_eq_of_isPath (Walk.IsPath.of_adj hr₁)]
    rfl
  have hd_or₂ : T.dist o r₂ = 1 := by
    rw [← hT.uniquePath_length_eq_dist, ← hT.uniquePath_eq_of_isPath (Walk.IsPath.of_adj hr₂)]
    rfl
  have hd₁ : T.dist z₁ o = T.dist z₁ r₁ + 1 := by
    have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hsec₁
    rw [hd_or₁, SimpleGraph.dist_comm (u := o) (v := z₁),
      SimpleGraph.dist_comm (u := r₁) (v := z₁)] at hadd
    omega
  have hd₂ : T.dist o z₂ = 1 + T.dist r₂ z₂ := by
    have hadd := hT.dist_add_dist_eq_of_mem_uniquePath_support hsec₂
    rw [hd_or₂] at hadd; exact hadd.symm
  have hd12 := hT.dist_eq_add_two_add_of_mem_bridgeReachSet_neighbor hr₁ hr₂ hne hz₁ hz₂
  exact (hT.isAncestor_iff_dist_add_dist_eq (o := z₁) (u := o) (v := z₂)).mpr (by omega)

private lemma exists_leaf_descendant {G : SimpleGraph V} [Finite V] {S : G.Subgraph}
    (hS : S.IsSubtree) (o x : S.verts) :
    ∃ z : S.verts, z.1 ∈ subgraphLeafSet G S ∧ hS.isTree.IsAncestor o x z := by
  classical
  have : Fintype S.verts := Fintype.ofFinite S.verts
  have : DecidableRel S.coe.Adj := Classical.decRel _
  let A : Finset S.verts := Finset.univ.filter fun z ↦ hS.isTree.IsAncestor o x z
  obtain ⟨z, hzA, hz_max⟩ := A.exists_max_image (fun z ↦ S.coe.dist o z)
    ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hS.isTree.isAncestor_refl o x⟩⟩
  have hxz : hS.isTree.IsAncestor o x z := (Finset.mem_filter.mp hzA).2
  refine ⟨z, ⟨z.2, ?_⟩, hxz⟩
  by_contra hgt
  change ¬(S.coe.neighborSet z).ncard ≤ 1 at hgt
  have hdeg2 : 2 ≤ (S.coe.neighborFinset z).card := by
    rw [card_neighborFinset_eq_degree, ← card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]; omega
  have hex_child : ∃ y : S.verts, hS.isTree.IsChild o z y := by
    by_cases hzo : z = o
    · subst hzo
      obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (S.coe.neighborFinset z).card)
      exact ⟨y, (mem_neighborFinset _ _ _).mp hy, hS.isTree.isAncestor_root z y⟩
    · obtain ⟨y, hyN, hyp⟩ := Finset.exists_mem_ne
        (by omega : 1 < (S.coe.neighborFinset z).card) (hS.isTree.treeParent o z)
      exact ⟨y, ((hS.isTree.adj_iff_isChild_or_isChild (o := o)).mp
        ((mem_neighborFinset _ _ _).mp hyN)).resolve_right
          fun hpar ↦ hyp ((hS.isTree.treeParent_eq_iff hzo).mpr hpar).symm⟩
  obtain ⟨y, hyc⟩ := hex_child
  have hlen : S.coe.dist o y = S.coe.dist o z + 1 := hyc.vertexLength_eq
  have hle := hz_max y
    (Finset.mem_filter.mpr ⟨Finset.mem_univ y, hS.isTree.isAncestor_trans hxz hyc.isAncestor⟩)
  omega

private lemma exists_leaf_mem_bridgeReachSet {G : SimpleGraph V} [Finite V] {S : G.Subgraph}
    (hS : S.IsSubtree) {o r : S.verts} (hor : S.coe.Adj o r) :
    ∃ z : S.verts, z.1 ∈ subgraphLeafSet G S ∧ z ∈ S.coe.bridgeReachSet r o := by
  obtain ⟨z, hzL, hrz⟩ := exists_leaf_descendant hS o r
  exact ⟨z, hzL, by rwa [hS.isTree.bridgeReachSet_eq_sector hor, hS.isTree.mem_sector_iff]⟩

private lemma dist_le_of_isFairRootedTree {G : SimpleGraph V} [Finite V] {S : G.Subgraph}
    {u : V} {q : ℕ} (hfair : IsFairRootedTree G S u q) {x : V} (hx : x ∈ S.verts) :
    S.coe.dist ⟨u, hfair.root_mem_verts⟩ ⟨x, hx⟩ ≤ q := by
  obtain ⟨⟨z, hz⟩, hzL, hxz⟩ :=
    exists_leaf_descendant hfair.isSubtree ⟨u, hfair.root_mem_verts⟩ ⟨x, hx⟩
  have hadd := hfair.isSubtree.isTree.isAncestor_iff_dist_add_dist_eq.mp hxz
  rw [hfair.dist_eq_of_mem_subgraphLeafSet hzL hz] at hadd
  exact Nat.le.intro hadd

private lemma walk_map_hom_toSubgraph_le {G : SimpleGraph V} {H : G.Subgraph}
    {a b : H.verts} (p : H.coe.Walk a b) : (p.map H.hom).toSubgraph ≤ H := by
  induction p with
  | nil => simp [Walk.toSubgraph, G.singletonSubgraph_le_iff]
  | @cons x y _ hadj q ih =>
    simp only [Walk.map_cons, Walk.toSubgraph]
    refine sup_le ⟨?_, fun u v huv ↦ ?_⟩ ih
    · rintro w hw
      simp only [subgraphOfAdj_verts, Set.mem_insert_iff, Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl <;> [exact x.2; exact y.2]
    · rw [subgraphOfAdj_adj] at huv
      rcases Sym2.eq_iff.mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hadj
      · exact hadj.symm

private lemma goodCycle_length_le_two_mul_radii {G : SimpleGraph V} [Fintype V]
    {X : Fin (Fintype.card V) ≃ V} {S T : G.Subgraph} {u v : V} {qS qT : ℕ} {L : Finset V}
    (hL : IsForwardAntichain G X L) (hS_fwd : IsForwardDirected G X S u)
    (hT_bwd : IsBackwardDirected G X T v) (hS_fair : IsFairRootedTree G S u qS)
    (hT_fair : IsFairRootedTree G T v qT)
    (hSL : subgraphLeafSet G S = (L : Set V)) (hTL : subgraphLeafSet G T = (L : Set V))
    {l : ℕ} (hl : l ∈ goodCycleLengthsSubgraph G X (S ⊔ T)) :
    l ≤ 2 * qS + 2 * qT := by
  classical
  have hinter := inter_verts_eq_of_isForwardDirected_of_isBackwardDirected
    hS_fwd hT_bwd hL hSL hTL
  let φ : V → ℕ := fun x ↦
    if hxS : x ∈ S.verts then S.coe.dist ⟨u, hS_fair.root_mem_verts⟩ ⟨x, hxS⟩
    else if hxT : x ∈ T.verts then qS + qT - T.coe.dist ⟨v, hT_fair.root_mem_verts⟩ ⟨x, hxT⟩
    else 0
  have hφ_S : ∀ (x : V) (hxS : x ∈ S.verts),
      φ x = S.coe.dist ⟨u, hS_fair.root_mem_verts⟩ ⟨x, hxS⟩ := fun x hxS ↦ by simp [φ, hxS]
  have hφ_T : ∀ (x : V) (hxT : x ∈ T.verts),
      φ x = qS + qT - T.coe.dist ⟨v, hT_fair.root_mem_verts⟩ ⟨x, hxT⟩ := by
    intro x hxT
    by_cases hxS : x ∈ S.verts
    · have hxL : x ∈ (L : Set V) := hinter ▸ ⟨hxS, hxT⟩
      have hdS := hS_fair.dist_eq_of_mem_subgraphLeafSet (hSL.symm ▸ hxL) hxS
      have hdT := hT_fair.dist_eq_of_mem_subgraphLeafSet (hTL.symm ▸ hxL) hxT
      simp only [φ, hxS, ↓reduceDIte, hdS, hdT]; omega
    · simp [φ, hxS, hxT]
  have hφ_le : ∀ x : V, φ x ≤ qS + qT := fun x ↦ by
    by_cases hxS : x ∈ S.verts
    · have hle := dist_le_of_isFairRootedTree hS_fair hxS
      rw [hφ_S x hxS]; omega
    · dsimp only [φ]; split_ifs <;> omega
  have hφ_step : ∀ {a b : V}, (S ⊔ T).Adj a b → X.symm a < X.symm b → φ b = φ a + 1 := by
    intro a b hab hlt
    rcases hab with hS_adj | hT_adj
    · have haS : a ∈ S.verts := S.edge_vert hS_adj
      have hbS : b ∈ S.verts := S.edge_vert hS_adj.symm
      rw [hφ_S a haS, hφ_S b hbS]
      rcases (hS_fwd.isSubtree.isTree.adj_iff_isChild_or_isChild
          (o := ⟨u, hS_fwd.root_mem_verts⟩)).mp
          (show S.coe.Adj ⟨a, haS⟩ ⟨b, hbS⟩ from hS_adj) with hc | hc
      · exact hc.vertexLength_eq
      · have hanc : ⟨b, hbS⟩ ∈ (hS_fwd.isSubtree.isTree.uniquePath
            ⟨u, hS_fwd.root_mem_verts⟩ ⟨a, haS⟩).support := hc.isAncestor
        have hfwd := hS_fwd.isForwardWalk_uniquePath ⟨a, haS⟩
        rw [← hS_fwd.isSubtree.isTree.uniquePath_append_of_mem_support hanc, Walk.map_append,
          isForwardWalk_append] at hfwd
        exact absurd (lt_of_lt_of_le hlt (hfwd.2.le_symm_of_mem_support (Walk.end_mem_support _)))
          (lt_irrefl _)
    · have haT : a ∈ T.verts := T.edge_vert hT_adj
      have hbT : b ∈ T.verts := T.edge_vert hT_adj.symm
      rw [hφ_T a haT, hφ_T b hbT]
      rcases (hT_bwd.isSubtree.isTree.adj_iff_isChild_or_isChild
          (o := ⟨v, hT_bwd.root_mem_verts⟩)).mp
          (show T.coe.Adj ⟨a, haT⟩ ⟨b, hbT⟩ from hT_adj) with hc | hc
      · have hanc : ⟨a, haT⟩ ∈ (hT_bwd.isSubtree.isTree.uniquePath
            ⟨b, hbT⟩ ⟨v, hT_bwd.root_mem_verts⟩).support := by
          rw [← hT_bwd.isSubtree.isTree.uniquePath_reverse, Walk.support_reverse, List.mem_reverse]
          exact hc.isAncestor
        have hfwd := hT_bwd.isForwardWalk_uniquePath ⟨b, hbT⟩
        rw [← hT_bwd.isSubtree.isTree.uniquePath_append_of_mem_support hanc, Walk.map_append,
          isForwardWalk_append] at hfwd
        exact absurd (lt_of_lt_of_le hlt (hfwd.1.le_symm_of_mem_support (Walk.end_mem_support _)))
          (lt_irrefl _)
      · have hd_eq : T.coe.dist ⟨v, hT_fair.root_mem_verts⟩ ⟨a, haT⟩ =
            T.coe.dist ⟨v, hT_fair.root_mem_verts⟩ ⟨b, hbT⟩ + 1 := hc.vertexLength_eq
        have hd_le := dist_le_of_isFairRootedTree hT_fair haT; omega
  have hwalk_len : ∀ {a b : V} (P : G.Walk a b),
      P.toSubgraph ≤ S ⊔ T → IsForwardWalk X P → P.length ≤ qS + qT := by
    suffices hadd : ∀ {a b : V} (P : G.Walk a b),
        P.toSubgraph ≤ S ⊔ T → IsForwardWalk X P → ¬P.Nil → φ b = φ a + P.length by
      intro a b P hP_sub hP_fwd
      by_cases hnil : P.Nil
      · rw [Walk.length_eq_zero_iff.mpr hnil]; omega
      · have heq := hadd P hP_sub hP_fwd hnil
        have hle := hφ_le b; omega
    intro a b P hP_sub hP_fwd hnil
    induction P with
    | nil => exact absurd Walk.Nil.nil hnil
    | @cons x y z _ q ih =>
      simp only [isForwardWalk_cons] at hP_fwd
      have hxy : (S ⊔ T).Adj x y := (le_sup_left.trans hP_sub).2 (by simp)
      have hstep := hφ_step hxy hP_fwd.1
      by_cases hqnil : q.Nil
      · cases q with
        | nil => simpa using hstep
        | cons _ _ => exact absurd hqnil (by simp)
      · have hq := ih (le_sup_right.trans hP_sub) hP_fwd.2 hqnil
        rw [Walk.length_cons]; omega
  obtain ⟨a, b, P₁, P₂, hP₁_sub, hP₂_sub, hP₁_fwd, hP₂_fwd, -, rfl⟩ :=
    mem_goodCycleLengthsSubgraph_iff.mp hl
  have h1 := hwalk_len P₁ hP₁_sub hP₁_fwd
  have h2 := hwalk_len P₂ hP₂_sub hP₂_fwd
  rw [Walk.length_append, Walk.length_reverse]; omega

private lemma exists_goodCycle_of_leaf_pair {G : SimpleGraph V} [Fintype V]
    {X : Fin (Fintype.card V) ≃ V} {S T : G.Subgraph} {u v : V} {qS qT : ℕ} {L : Finset V}
    (hL : IsForwardAntichain G X L) (hS_fwd : IsForwardDirected G X S u)
    (hT_bwd : IsBackwardDirected G X T v) (hS_fair : IsFairRootedTree G S u qS)
    (hT_fair : IsFairRootedTree G T v qT)
    (hSL : subgraphLeafSet G S = (L : Set V)) (hTL : subgraphLeafSet G T = (L : Set V))
    {x y : V} (hxL : x ∈ L) (hyL : y ∈ L) (hxy : x ≠ y) :
    ∃ l ∈ goodCycleLengthsSubgraph G X (S ⊔ T),
      (∀ (hxS : x ∈ S.verts) (hyS : y ∈ S.verts) (hxT : x ∈ T.verts) (hyT : y ∈ T.verts),
        ⟨u, hS_fwd.root_mem_verts⟩ ∈
          (hS_fwd.isSubtree.isTree.uniquePath ⟨x, hxS⟩ ⟨y, hyS⟩).support →
        ⟨v, hT_bwd.root_mem_verts⟩ ∈
          (hT_bwd.isSubtree.isTree.uniquePath ⟨x, hxT⟩ ⟨y, hyT⟩).support →
        l = 2 * qS + 2 * qT) := by
  classical
  have hinter := inter_verts_eq_of_isForwardDirected_of_isBackwardDirected
    hS_fwd hT_bwd hL hSL hTL
  have hxS : x ∈ S.verts := subgraphLeafSet_subset_verts G S (hSL.symm ▸ hxL)
  have hyS : y ∈ S.verts := subgraphLeafSet_subset_verts G S (hSL.symm ▸ hyL)
  have hxT : x ∈ T.verts := subgraphLeafSet_subset_verts G T (hTL.symm ▸ hxL)
  have hyT : y ∈ T.verts := subgraphLeafSet_subset_verts G T (hTL.symm ▸ hyL)
  let hTS := hS_fwd.isSubtree.isTree
  let hTT := hT_bwd.isSubtree.isTree
  let PS := hTS.pathSubgraph ⟨x, hxS⟩ ⟨y, hyS⟩
  let PT := hTT.pathSubgraph ⟨x, hxT⟩ ⟨y, hyT⟩
  have hPS : PS.IsSubtree := hTS.isSubtree_pathSubgraph ⟨x, hxS⟩ ⟨y, hyS⟩
  have hPT : PT.IsSubtree := hTT.isSubtree_pathSubgraph ⟨x, hxT⟩ ⟨y, hyT⟩
  let u_star : S.verts := hTS.subtreeProj hPS ⟨u, hS_fwd.root_mem_verts⟩
  let v_star : T.verts := hTT.subtreeProj hPT ⟨v, hT_bwd.root_mem_verts⟩
  have hu_on : u_star ∈ (hTS.uniquePath ⟨x, hxS⟩ ⟨y, hyS⟩).support :=
    hTS.mem_verts_pathSubgraph_iff.mp (hTS.subtreeProj_mem_verts hPS _)
  have hv_on : v_star ∈ (hTT.uniquePath ⟨x, hxT⟩ ⟨y, hyT⟩).support :=
    hTT.mem_verts_pathSubgraph_iff.mp (hTT.subtreeProj_mem_verts hPT _)
  let A₁ : G.Walk u_star.1 x := (hTS.uniquePath u_star ⟨x, hxS⟩).map S.hom
  let A₂ : G.Walk u_star.1 y := (hTS.uniquePath u_star ⟨y, hyS⟩).map S.hom
  let B₁ : G.Walk x v_star.1 := (hTT.uniquePath ⟨x, hxT⟩ v_star).map T.hom
  let B₂ : G.Walk y v_star.1 := (hTT.uniquePath ⟨y, hyT⟩ v_star).map T.hom
  have hA₁_fwd : IsForwardWalk X A₁ := by
    have hfull := hS_fwd.isForwardWalk_uniquePath ⟨x, hxS⟩
    have hon := hTS.subtreeProj_mem_uniquePath_support hPS ⟨u, hS_fwd.root_mem_verts⟩
      (hTS.left_mem_verts_pathSubgraph ⟨x, hxS⟩ ⟨y, hyS⟩)
    rw [← hTS.uniquePath_append_of_mem_support hon, Walk.map_append, isForwardWalk_append] at hfull
    exact hfull.2
  have hA₂_fwd : IsForwardWalk X A₂ := by
    have hfull := hS_fwd.isForwardWalk_uniquePath ⟨y, hyS⟩
    have hon := hTS.subtreeProj_mem_uniquePath_support hPS ⟨u, hS_fwd.root_mem_verts⟩
      (hTS.right_mem_verts_pathSubgraph ⟨x, hxS⟩ ⟨y, hyS⟩)
    rw [← hTS.uniquePath_append_of_mem_support hon, Walk.map_append, isForwardWalk_append] at hfull
    exact hfull.2
  have hB₁_fwd : IsForwardWalk X B₁ := by
    have hfull := hT_bwd.isForwardWalk_uniquePath ⟨x, hxT⟩
    have hon : v_star ∈ (hTT.uniquePath ⟨x, hxT⟩ ⟨v, hT_bwd.root_mem_verts⟩).support := by
      rw [← hTT.uniquePath_reverse, Walk.support_reverse, List.mem_reverse]
      exact hTT.subtreeProj_mem_uniquePath_support hPT ⟨v, hT_bwd.root_mem_verts⟩
        (hTT.left_mem_verts_pathSubgraph ⟨x, hxT⟩ ⟨y, hyT⟩)
    rw [← hTT.uniquePath_append_of_mem_support hon, Walk.map_append, isForwardWalk_append] at hfull
    exact hfull.1
  have hB₂_fwd : IsForwardWalk X B₂ := by
    have hfull := hT_bwd.isForwardWalk_uniquePath ⟨y, hyT⟩
    have hon : v_star ∈ (hTT.uniquePath ⟨y, hyT⟩ ⟨v, hT_bwd.root_mem_verts⟩).support := by
      rw [← hTT.uniquePath_reverse, Walk.support_reverse, List.mem_reverse]
      exact hTT.subtreeProj_mem_uniquePath_support hPT ⟨v, hT_bwd.root_mem_verts⟩
        (hTT.right_mem_verts_pathSubgraph ⟨x, hxT⟩ ⟨y, hyT⟩)
    rw [← hTT.uniquePath_append_of_mem_support hon, Walk.map_append, isForwardWalk_append] at hfull
    exact hfull.1
  have hA₁_L : ∀ z ∈ A₁.support, z ∈ L → z = x := fun z hz hzL ↦ by
    by_contra hne
    exact isForwardAntichain_iff.mp hL z hzL x hxL hne ⟨A₁.dropUntil z hz, hA₁_fwd.dropUntil hz⟩
  have hA₂_L : ∀ z ∈ A₂.support, z ∈ L → z = y := fun z hz hzL ↦ by
    by_contra hne
    exact isForwardAntichain_iff.mp hL z hzL y hyL hne ⟨A₂.dropUntil z hz, hA₂_fwd.dropUntil hz⟩
  have hB₁_L : ∀ z ∈ B₁.support, z ∈ L → z = x := fun z hz hzL ↦ by
    by_contra hne
    exact isForwardAntichain_iff.mp hL x hxL z hzL (Ne.symm hne)
      ⟨B₁.takeUntil z hz, hB₁_fwd.takeUntil hz⟩
  have hB₂_L : ∀ z ∈ B₂.support, z ∈ L → z = y := fun z hz hzL ↦ by
    by_contra hne
    exact isForwardAntichain_iff.mp hL y hyL z hzL (Ne.symm hne)
      ⟨B₂.takeUntil z hz, hB₂_fwd.takeUntil hz⟩
  have hu_not_L : u_star.1 ∉ L := fun huL ↦
    hxy ((hA₁_L _ A₁.start_mem_support huL).symm.trans (hA₂_L _ A₂.start_mem_support huL))
  have huv_ne : u_star.1 ≠ v_star.1 := fun heq ↦
    hu_not_L (Finset.mem_coe.mp (hinter ▸ ⟨u_star.2, heq ▸ v_star.2⟩))
  have hA_inter : ∀ z, z ∈ A₁.support → z ∈ A₂.support → z = u_star.1 := by
    intro z hz₁ hz₂
    change z ∈ ((hTS.uniquePath u_star ⟨x, hxS⟩).map S.hom).support at hz₁
    change z ∈ ((hTS.uniquePath u_star ⟨y, hyS⟩).map S.hom).support at hz₂
    rw [Walk.support_map, List.mem_map] at hz₁ hz₂
    obtain ⟨w₁, hw₁, rfl⟩ := hz₁; obtain ⟨w₂, hw₂, hw_eq⟩ := hz₂
    have hw12 : w₂ = w₁ := Subtype.ext hw_eq
    subst hw12
    have hcat :
        ((hTS.uniquePath ⟨x, hxS⟩ u_star).append (hTS.uniquePath u_star ⟨y, hyS⟩)).IsPath := by
      rw [hTS.uniquePath_append_of_mem_support hu_on]; exact hTS.uniquePath_isPath _ _
    rw [Walk.isPath_append] at hcat
    by_contra hne
    have hmem1 : w₂ ∈ (hTS.uniquePath ⟨x, hxS⟩ u_star).support := by
      rw [← hTS.uniquePath_reverse, Walk.support_reverse, List.mem_reverse]; exact hw₁
    exact List.disjoint_left.mp hcat.2.2 hmem1
      (mem_support_tail_of_ne_start hw₂ fun h ↦ hne (congrArg Subtype.val h))
  have hB_inter : ∀ z, z ∈ B₁.support → z ∈ B₂.support → z = v_star.1 := by
    intro z hz₁ hz₂
    change z ∈ ((hTT.uniquePath ⟨x, hxT⟩ v_star).map T.hom).support at hz₁
    change z ∈ ((hTT.uniquePath ⟨y, hyT⟩ v_star).map T.hom).support at hz₂
    rw [Walk.support_map, List.mem_map] at hz₁ hz₂
    obtain ⟨w₁, hw₁, rfl⟩ := hz₁; obtain ⟨w₂, hw₂, hw_eq⟩ := hz₂
    have hw12 : w₂ = w₁ := Subtype.ext hw_eq
    subst hw12
    have hcat :
        ((hTT.uniquePath ⟨x, hxT⟩ v_star).append (hTT.uniquePath v_star ⟨y, hyT⟩)).IsPath := by
      rw [hTT.uniquePath_append_of_mem_support hv_on]; exact hTT.uniquePath_isPath _ _
    rw [Walk.isPath_append] at hcat
    by_contra hne
    have hmem2 : w₂ ∈ (hTT.uniquePath v_star ⟨y, hyT⟩).support := by
      rw [← hTT.uniquePath_reverse, Walk.support_reverse, List.mem_reverse]; exact hw₂
    exact List.disjoint_left.mp hcat.2.2 hw₁
      (mem_support_tail_of_ne_start hmem2 fun h ↦ hne (congrArg Subtype.val h))
  have hS_supp : ∀ {a b : S.verts} {z : V},
      z ∈ ((hTS.uniquePath a b).map S.hom).support → z ∈ S.verts := fun hz ↦ by
    rw [Walk.support_map, List.mem_map] at hz; obtain ⟨w, -, rfl⟩ := hz; exact w.2
  have hT_supp : ∀ {a b : T.verts} {z : V},
      z ∈ ((hTT.uniquePath a b).map T.hom).support → z ∈ T.verts := fun hz ↦ by
    rw [Walk.support_map, List.mem_map] at hz; obtain ⟨w, -, rfl⟩ := hz; exact w.2
  let R₁ : G.Walk u_star.1 v_star.1 := A₁.append B₁
  let R₂ : G.Walk u_star.1 v_star.1 := A₂.append B₂
  have hR₁_fwd : IsForwardWalk X R₁ := isForwardWalk_append.mpr ⟨hA₁_fwd, hB₁_fwd⟩
  have hR₂_fwd : IsForwardWalk X R₂ := isForwardWalk_append.mpr ⟨hA₂_fwd, hB₂_fwd⟩
  have hR_ne : R₁ ≠ R₂ := fun heq ↦ by
    have hx_R₂ : x ∈ R₂.support := by
      rw [← heq]; exact (Walk.mem_support_append_iff A₁ B₁).mpr (Or.inr B₁.start_mem_support)
    rcases (Walk.mem_support_append_iff A₂ B₂).mp hx_R₂ with hxA₂ | hxB₂
    · exact hxy (hA₂_L x hxA₂ hxL)
    · exact hxy (hB₂_L x hxB₂ hxL)
  have hR_disj : ∀ z, z ∈ R₁.support → z ∈ R₂.support → z = u_star.1 ∨ z = v_star.1 := by
    intro z hz₁ hz₂
    rcases (Walk.mem_support_append_iff A₁ B₁).mp hz₁ with hzA₁ | hzB₁ <;>
      rcases (Walk.mem_support_append_iff A₂ B₂).mp hz₂ with hzA₂ | hzB₂
    · exact Or.inl (hA_inter z hzA₁ hzA₂)
    · have hzL : z ∈ L := Finset.mem_coe.mp (hinter ▸ ⟨hS_supp hzA₁, hT_supp hzB₂⟩)
      exact absurd ((hA₁_L z hzA₁ hzL).symm.trans (hB₂_L z hzB₂ hzL)) hxy
    · have hzL : z ∈ L := Finset.mem_coe.mp (hinter ▸ ⟨hS_supp hzA₂, hT_supp hzB₁⟩)
      exact absurd ((hB₁_L z hzB₁ hzL).symm.trans (hA₂_L z hzA₂ hzL)) hxy
    · exact Or.inr (hB_inter z hzB₁ hzB₂)
  have hcyc : (R₁.append R₂.reverse).IsCycle :=
    (isCycle_append_reverse_iff_of_isForwardWalk hR₁_fwd hR₂_fwd).mpr ⟨huv_ne, hR_ne, hR_disj⟩
  have hR₁_sub : R₁.toSubgraph ≤ S ⊔ T := by
    rw [Walk.toSubgraph_append]; exact sup_le_sup (walk_map_hom_toSubgraph_le _)
      (walk_map_hom_toSubgraph_le _)
  have hR₂_sub : R₂.toSubgraph ≤ S ⊔ T := by
    rw [Walk.toSubgraph_append]; exact sup_le_sup (walk_map_hom_toSubgraph_le _)
      (walk_map_hom_toSubgraph_le _)
  refine ⟨(R₁.append R₂.reverse).length,
    mem_goodCycleLengthsSubgraph_iff.mpr ⟨_, _, R₁, R₂, hR₁_sub, hR₂_sub, hR₁_fwd, hR₂_fwd,
      hcyc, rfl⟩,
    fun _ _ _ _ hu_mem hv_mem ↦ ?_⟩
  have hu_eq : u_star = ⟨u, hS_fwd.root_mem_verts⟩ :=
    hTS.subtreeProj_eq_self_of_mem hPS (hTS.mem_verts_pathSubgraph_iff.mpr hu_mem)
  have hv_eq : v_star = ⟨v, hT_bwd.root_mem_verts⟩ :=
    hTT.subtreeProj_eq_self_of_mem hPT (hTT.mem_verts_pathSubgraph_iff.mpr hv_mem)
  have hA₁_len : A₁.length = qS := by
    change ((hTS.uniquePath u_star ⟨x, hxS⟩).map S.hom).length = qS
    rw [Walk.length_map, hTS.uniquePath_length_eq_dist, hu_eq]
    exact hS_fair.dist_eq_of_mem_subgraphLeafSet (hSL.symm ▸ hxL) hxS
  have hA₂_len : A₂.length = qS := by
    change ((hTS.uniquePath u_star ⟨y, hyS⟩).map S.hom).length = qS
    rw [Walk.length_map, hTS.uniquePath_length_eq_dist, hu_eq]
    exact hS_fair.dist_eq_of_mem_subgraphLeafSet (hSL.symm ▸ hyL) hyS
  have hB₁_len : B₁.length = qT := by
    change ((hTT.uniquePath ⟨x, hxT⟩ v_star).map T.hom).length = qT
    rw [Walk.length_map, hTT.uniquePath_length_eq_dist, hv_eq, SimpleGraph.dist_comm]
    exact hT_fair.dist_eq_of_mem_subgraphLeafSet (hTL.symm ▸ hxL) hxT
  have hB₂_len : B₂.length = qT := by
    change ((hTT.uniquePath ⟨y, hyT⟩ v_star).map T.hom).length = qT
    rw [Walk.length_map, hTT.uniquePath_length_eq_dist, hv_eq, SimpleGraph.dist_comm]
    exact hT_fair.dist_eq_of_mem_subgraphLeafSet (hTL.symm ▸ hyL) hyT
  change ((A₁.append B₁).append (A₂.append B₂).reverse).length = 2 * qS + 2 * qT
  rw [Walk.length_append, Walk.length_reverse, Walk.length_append, Walk.length_append,
    hA₁_len, hA₂_len, hB₁_len, hB₂_len]
  omega

private lemma root_two_le_card_and_notMem_leaves {G : SimpleGraph V} [Fintype V]
    {X : Fin (Fintype.card V) ≃ V} {S : G.Subgraph} {u : V} {L : Finset V}
    (hS_fwd : IsForwardDirected G X S u) (hSL : subgraphLeafSet G S = (L : Set V))
    (hL_card : 2 ≤ L.card)
    [Fintype (S.coe.neighborSet ⟨u, hS_fwd.root_mem_verts⟩)] :
    2 ≤ (S.coe.neighborFinset ⟨u, hS_fwd.root_mem_verts⟩).card ∧ u ∉ L := by
  have hS_ne_sing : S.verts ≠ {u} := fun hsing ↦ by
    classical
    have hsub : (L : Set V) ⊆ {u} := by
      rw [← hSL, ← hsing]; exact subgraphLeafSet_subset_verts G S
    have hle1 : L.card ≤ ({u} : Finset V).card :=
      Finset.card_le_card (Finset.coe_subset.mp (by simpa using hsub))
    simp at hle1; omega
  have hnc_eq : (S.coe.neighborSet ⟨u, hS_fwd.root_mem_verts⟩).ncard =
      (S.coe.neighborFinset ⟨u, hS_fwd.root_mem_verts⟩).card := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, neighborFinset_def, Set.toFinset_card]
  have hu_nc2 : 2 ≤ (S.coe.neighborFinset ⟨u, hS_fwd.root_mem_verts⟩).card := by
    have h := hS_fwd.root_ncard_or_verts_eq.resolve_right hS_ne_sing
    omega
  refine ⟨hu_nc2, fun huL ↦ ?_⟩
  have huLeaf : u ∈ subgraphLeafSet G S := hSL.symm ▸ Finset.mem_coe.mpr huL
  have hle1 : (S.coe.neighborSet ⟨u, hS_fwd.root_mem_verts⟩).ncard ≤ 1 := huLeaf.2
  omega

/-- **Good-Cycle Lower Bound under Forward-Neighbor Control (`\label{lem:C1}`, general form)**:
if `L` (`2 ≤ |L|`) is a forward antichain under `X`, `S` and `T` are fair forward- and
backward-directed trees in `G` with leaf set `L`, and every vertex of `S` has at most `Δ` (`2 ≤ Δ`)
forward neighbors in `S`, then `S ⊔ T` contains at least `log₂ |L| / log₂ Δ` distinct good cycle
lengths. -/
theorem lem_C1_of_forwardNeighbors_le {G : SimpleGraph V} [Fintype V]
    {X : Fin (Fintype.card V) ≃ V} {Δ : ℕ} (hΔ : 2 ≤ Δ)
    {L : Finset V} (hL_card : 2 ≤ L.card) (hL : IsForwardAntichain G X L)
    {S T : G.Subgraph} {u v : V} {qS qT : ℕ}
    (hS_fwd : IsForwardDirected G X S u) (hT_bwd : IsBackwardDirected G X T v)
    (hS_fair : IsFairRootedTree G S u qS) (hT_fair : IsFairRootedTree G T v qT)
    (hSL : subgraphLeafSet G S = (L : Set V)) (hTL : subgraphLeafSet G T = (L : Set V))
    (hfwd_le : ∀ x ∈ S.verts, {y ∈ S.neighborSet x | X.symm x < X.symm y}.ncard ≤ Δ) :
    Real.logb 2 (L.card : ℝ) / Real.logb 2 (Δ : ℝ) ≤
      ((goodCycleLengthsSubgraph G X (S ⊔ T)).card : ℝ) := by
  classical
  have hlogΔ_pos : 0 < Real.logb 2 (Δ : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < Δ))
  induction hm : L.card using Nat.strong_induction_on generalizing L S T u v qS qT with
  | ind m ih =>
    by_cases hm_le : m ≤ Δ
    · obtain ⟨x, hxL, y, hyL, hxy⟩ := Finset.one_lt_card.mp (by omega : 1 < L.card)
      obtain ⟨l, hl_mem, -⟩ := exists_goodCycle_of_leaf_pair
        hL hS_fwd hT_bwd hS_fair hT_fair hSL hTL hxL hyL hxy
      have hcard_pos : 1 ≤ (goodCycleLengthsSubgraph G X (S ⊔ T)).card :=
        Finset.card_pos.mpr ⟨l, hl_mem⟩
      have hlog_le : Real.logb 2 (m : ℝ) / Real.logb 2 (Δ : ℝ) ≤ 1 := by
        rw [div_le_one hlogΔ_pos]
        exact Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < m))
          (by exact_mod_cast hm_le)
      exact hlog_le.trans (Nat.one_le_cast.mpr hcard_pos)
    · have hΔ_lt : Δ < m := Nat.lt_of_not_ge hm_le
      let uS : S.verts := ⟨u, hS_fwd.root_mem_verts⟩
      let vT : T.verts := ⟨v, hT_bwd.root_mem_verts⟩
      obtain ⟨hu_nc2, hu_not_L⟩ : 2 ≤ (S.coe.neighborFinset uS).card ∧ u ∉ L :=
        root_two_le_card_and_notMem_leaves hS_fwd hSL hL_card
      obtain ⟨hv_nc2, hv_not_L⟩ : 2 ≤ (T.coe.neighborFinset vT).card ∧ v ∉ L :=
        root_two_le_card_and_notMem_leaves (isBackwardDirected_def G X T v |>.mp hT_bwd) hTL
          hL_card
      have hu_deg_le : (S.coe.neighborFinset uS).card ≤ Δ := by
        have hinj : ((S.coe.neighborFinset uS).image Subtype.val : Set V) ⊆
            {y ∈ S.neighborSet u | X.symm u < X.symm y} := by
          intro y hy
          simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, mem_neighborFinset] at hy
          obtain ⟨r, hadj, rfl⟩ := hy
          have hfwd := hS_fwd.isForwardWalk_uniquePath r
          rw [← hS_fwd.isSubtree.isTree.uniquePath_eq_of_isPath (Walk.IsPath.of_adj hadj)] at hfwd
          exact ⟨hadj, (isForwardWalk_cons.mp hfwd).1⟩
        have hle := (Set.ncard_le_ncard hinj (Set.toFinite _)).trans
          (hfwd_le u hS_fwd.root_mem_verts)
        rwa [Set.ncard_coe_finset, Finset.card_image_of_injective _ Subtype.coe_injective] at hle
      let branchS : S.verts → Finset V := fun r ↦
        L.filter fun w ↦ ∃ hw : w ∈ S.verts, ⟨w, hw⟩ ∈ S.coe.bridgeReachSet r uS
      have hL_sub_biU : L ⊆ (S.coe.neighborFinset uS).biUnion branchS := by
        intro w hwL
        have hwS : w ∈ S.verts := subgraphLeafSet_subset_verts G S (hSL.symm ▸ hwL)
        have hmc : (⟨w, hwS⟩ : S.verts) ∈ ({uS}ᶜ : Set S.verts) := fun h ↦ by
          have hwu : w = u := congrArg Subtype.val h
          exact hu_not_L (hwu ▸ hwL)
        rw [← hS_fwd.isSubtree.isTree.biUnion_bridgeReachSet_neighborSet uS, Set.mem_iUnion₂] at hmc
        obtain ⟨r, hrN, hwr⟩ := hmc
        exact Finset.mem_biUnion.mpr
          ⟨r, (mem_neighborFinset _ _ _).mpr hrN, Finset.mem_filter.mpr ⟨hwL, hwS, hwr⟩⟩
      have hex_r : ∃ r ∈ S.coe.neighborFinset uS, L.card ≤ Δ * (branchS r).card := by
        by_contra hnone; push Not at hnone
        have hsum_le : L.card ≤ ∑ r ∈ S.coe.neighborFinset uS, (branchS r).card :=
          (Finset.card_le_card hL_sub_biU).trans Finset.card_biUnion_le
        have hmul_lt : ∑ r ∈ S.coe.neighborFinset uS, Δ * (branchS r).card <
            ∑ _r ∈ S.coe.neighborFinset uS, L.card :=
          Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp (by omega)) hnone
        rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul] at hmul_lt
        have h1 := Nat.mul_le_mul_left Δ hsum_le
        have h2 := Nat.mul_le_mul_right L.card hu_deg_le
        omega
      obtain ⟨r, hr_mem, hr_big⟩ := hex_r
      have hr_adj : S.coe.Adj uS r := (mem_neighborFinset _ _ _).mp hr_mem
      let L₀ := branchS r
      have hL₀_sub : L₀ ⊆ L := Finset.filter_subset _ _
      have hL₀_two : 2 ≤ L₀.card := by
        by_contra hlt
        have hle := Nat.mul_le_mul_left Δ (by omega : L₀.card ≤ 1)
        dsimp only [L₀] at hle; omega
      obtain ⟨r', hr'_mem, hr'_ne⟩ :=
        Finset.exists_mem_ne (s := S.coe.neighborFinset uS) (by omega) r
      have hr'_adj : S.coe.Adj uS r' := (mem_neighborFinset _ _ _).mp hr'_mem
      obtain ⟨z', hz'_leaf, hz'_br⟩ := exists_leaf_mem_bridgeReachSet hS_fwd.isSubtree hr'_adj
      have hz'_L : z'.1 ∈ L := by simpa [hSL] using hz'_leaf
      have hz'_not_L₀ : z'.1 ∉ L₀ := fun hz'0 ↦ by
        obtain ⟨_, hw_br⟩ := (Finset.mem_filter.mp hz'0).2
        have hdisj := @IsTree.pairwise_disjoint_bridgeReachSet_neighborSet _ _
          hS_fwd.isSubtree.isTree uS ⟨r, hr_adj⟩ ⟨r', hr'_adj⟩
          (fun h ↦ hr'_ne (Subtype.mk.inj h).symm)
        exact Set.disjoint_left.mp hdisj hw_br hz'_br
      have hL₀_lt : L₀.card < m := hm ▸ Finset.card_lt_card
        (Finset.ssubset_iff_subset_ne.mpr ⟨hL₀_sub, fun heq ↦ hz'_not_L₀ (heq ▸ hz'_L)⟩)
      have hL₀_subS : (L₀ : Set V) ⊆ subgraphLeafSet G S := hSL ▸ Finset.coe_subset.mpr hL₀_sub
      have hL₀_subT : (L₀ : Set V) ⊆ subgraphLeafSet G T := hTL ▸ Finset.coe_subset.mpr hL₀_sub
      obtain ⟨S₀, u₀, hu₀, hu₀S, hS₀_le, hS₀_fwd, hS₀_leaf, hS₀_dist⟩ :=
        exists_forwardDirected_subtree_restrict hS_fwd hL₀_subS hL₀_two
      obtain ⟨T₀, v₀, hv₀, hv₀T, hT₀_le, hT₀_fwd_rev, hT₀_leaf, hT₀_dist⟩ :=
        exists_forwardDirected_subtree_restrict (isBackwardDirected_def G X T v |>.mp hT_bwd)
          hL₀_subT hL₀_two
      have hT₀_bwd : IsBackwardDirected G X T₀ v₀ :=
        (isBackwardDirected_def G X T₀ v₀).mpr hT₀_fwd_rev
      let qS₀ := qS - S.coe.dist ⟨u, hS_fwd.root_mem_verts⟩ ⟨u₀, hu₀S⟩
      let qT₀ := qT - T.coe.dist ⟨v, hT_bwd.root_mem_verts⟩ ⟨v₀, hv₀T⟩
      have hS₀_fair : IsFairRootedTree G S₀ u₀ qS₀ :=
        isFairRootedTree_iff_subgraphLeafSet.mpr ⟨hS₀_fwd.isSubtree, hu₀, fun w hwL hwS₀ ↦ by
          have hwL₀ : w ∈ L₀ := by simpa [hS₀_leaf] using hwL
          have hwS := subgraphLeafSet_subset_verts G S (hL₀_subS hwL₀)
          have hadd := (hS₀_dist w hwL₀ hwS₀ hwS).1
          have hd := hS_fair.dist_eq_of_mem_subgraphLeafSet (hL₀_subS hwL₀) hwS; omega⟩
      have hT₀_fair : IsFairRootedTree G T₀ v₀ qT₀ :=
        isFairRootedTree_iff_subgraphLeafSet.mpr ⟨hT₀_bwd.isSubtree, hv₀, fun w hwL hwT₀ ↦ by
          have hwL₀ : w ∈ L₀ := by simpa [hT₀_leaf] using hwL
          have hwT := subgraphLeafSet_subset_verts G T (hL₀_subT hwL₀)
          have hadd := (hT₀_dist w hwL₀ hwT₀ hwT).1
          have hd := hT_fair.dist_eq_of_mem_subgraphLeafSet (hL₀_subT hwL₀) hwT; omega⟩
      have hu₀_ne_u : u₀ ≠ u := by
        rintro rfl
        let uS₀ : S₀.verts := ⟨_, hu₀⟩
        obtain ⟨hu₀_nc2, -⟩ : 2 ≤ (S₀.coe.neighborFinset uS₀).card ∧ _ :=
          root_two_le_card_and_notMem_leaves hS₀_fwd hS₀_leaf hL₀_two
        have hu₀_gt1 : 1 < (S₀.coe.neighborFinset uS₀).card := by omega
        obtain ⟨z₁, hz₁_mem⟩ := Finset.card_pos.mp (by omega : 0 < (S₀.coe.neighborFinset uS₀).card)
        obtain ⟨z₂, hz₂_mem, hz12⟩ := Finset.exists_mem_ne hu₀_gt1 z₁
        obtain ⟨z₀, hz₀_mem, hz₀_ne_r⟩ : ∃ z₀ ∈ S₀.coe.neighborFinset uS₀,
            (⟨z₀.1, hS₀_le.1 z₀.2⟩ : S.verts) ≠ r := by
          by_cases h1 : (⟨z₁.1, hS₀_le.1 z₁.2⟩ : S.verts) = r
          · exact ⟨z₂, hz₂_mem,
              fun h2 ↦ hz12 (Subtype.ext (Subtype.mk.inj (h2.trans h1.symm)))⟩
          · exact ⟨z₁, hz₁_mem, h1⟩
        have hz₀_adj : S₀.coe.Adj uS₀ z₀ := (mem_neighborFinset _ _ _).mp hz₀_mem
        obtain ⟨w₀, hw₀_leaf, hw₀_br⟩ := exists_leaf_mem_bridgeReachSet hS₀_fwd.isSubtree hz₀_adj
        have hw₀_L₀ : w₀.1 ∈ L₀ := by simpa [hS₀_leaf] using hw₀_leaf
        have hw₀_anc₀ : z₀ ∈ (hS₀_fwd.isSubtree.isTree.uniquePath uS₀ w₀).support := by
          rwa [hS₀_fwd.isSubtree.isTree.bridgeReachSet_eq_sector hz₀_adj,
            hS₀_fwd.isSubtree.isTree.mem_sector_iff] at hw₀_br
        let inc := Subgraph.inclusion hS₀_le
        have hpath_eq := hS_fwd.isSubtree.isTree.uniquePath_eq_of_isPath
          ((hS₀_fwd.isSubtree.isTree.uniquePath_isPath uS₀ w₀).map
            (Subgraph.inclusion.injective hS₀_le))
        have hz₀_adj_S : S.coe.Adj uS (inc z₀) := hS₀_le.2 hz₀_adj
        have hw₀_br_z₀ : inc w₀ ∈ S.coe.bridgeReachSet (inc z₀) uS := by
          rw [hS_fwd.isSubtree.isTree.bridgeReachSet_eq_sector hz₀_adj_S,
            hS_fwd.isSubtree.isTree.mem_sector_iff, hS_fwd.isSubtree.isTree.isAncestor_def]
          have hroot_eq : inc uS₀ = uS := rfl
          rw [← hroot_eq, ← hpath_eq, Walk.support_map]
          exact List.mem_map_of_mem hw₀_anc₀
        obtain ⟨_, hw₀_br_r⟩ := (Finset.mem_filter.mp hw₀_L₀).2
        have hdisj := @IsTree.pairwise_disjoint_bridgeReachSet_neighborSet _ _
          hS_fwd.isSubtree.isTree uS ⟨r, hr_adj⟩ ⟨inc z₀, hz₀_adj_S⟩
          (fun h ↦ hz₀_ne_r (Subtype.mk.inj h).symm)
        exact Set.disjoint_left.mp hdisj hw₀_br_r hw₀_br_z₀
      have hdist_u_pos : 1 ≤ S.coe.dist ⟨u, hS_fwd.root_mem_verts⟩ ⟨u₀, hu₀S⟩ :=
        hS_fwd.isSubtree.isTree.connected.pos_dist_of_ne
          fun h ↦ hu₀_ne_u (congrArg Subtype.val h.symm)
      obtain ⟨x₀, hx₀L₀⟩ := Finset.card_pos.mp (by omega : 0 < L₀.card)
      have hqS_pos : 1 ≤ qS := by
        have hx₀S := subgraphLeafSet_subset_verts G S (hL₀_subS hx₀L₀)
        obtain ⟨hadd, hpos⟩ := hS₀_dist x₀ hx₀L₀
          (subgraphLeafSet_subset_verts G S₀ (by rw [hS₀_leaf]; exact hx₀L₀)) hx₀S
        have hd := hS_fair.dist_eq_of_mem_subgraphLeafSet (hL₀_subS hx₀L₀) hx₀S; omega
      have hqS₀_lt : qS₀ < qS := by dsimp only [qS₀]; omega
      have hqT₀_le : qT₀ ≤ qT := Nat.sub_le _ _
      have hfwd_S₀ : ∀ x ∈ S₀.verts, {y ∈ S₀.neighborSet x | X.symm x < X.symm y}.ncard ≤ Δ := by
        intro x hx₀
        have hsub_x : {y ∈ S₀.neighborSet x | X.symm x < X.symm y} ⊆
            {y ∈ S.neighborSet x | X.symm x < X.symm y} :=
          fun _ hy ↦ ⟨Subgraph.neighborSet_subset_of_subgraph hS₀_le x hy.1, hy.2⟩
        exact (Set.ncard_le_ncard hsub_x (Set.toFinite _)).trans (hfwd_le x (hS₀_le.1 hx₀))
      have hih := ih L₀.card hL₀_lt hL₀_two (hL.subset hL₀_sub) hS₀_fwd hT₀_bwd
        hS₀_fair hT₀_fair hS₀_leaf hT₀_leaf hfwd_S₀ rfl
      have hT_branch : ∀ w ∈ L, ∃ s ∈ T.coe.neighborFinset vT,
          ∃ hwT : w ∈ T.verts, ⟨w, hwT⟩ ∈ T.coe.bridgeReachSet s vT := fun w hwL ↦ by
        have hwT : w ∈ T.verts := subgraphLeafSet_subset_verts G T (hTL.symm ▸ hwL)
        have hmc : (⟨w, hwT⟩ : T.verts) ∈ ({vT}ᶜ : Set T.verts) := fun h ↦ by
          have hwv : w = v := congrArg Subtype.val h
          exact hv_not_L (hwv ▸ hwL)
        rw [← hT_bwd.isSubtree.isTree.biUnion_bridgeReachSet_neighborSet vT, Set.mem_iUnion₂] at hmc
        obtain ⟨s, hsN, hws⟩ := hmc
        exact ⟨s, (mem_neighborFinset _ _ _).mpr hsN, hwT, hws⟩
      obtain ⟨s₀, hs₀_mem, hx₀T, hx₀_brT⟩ := hT_branch x₀ (hL₀_sub hx₀L₀)
      obtain ⟨s₁, hs₁_mem, hs10⟩ :=
        Finset.exists_mem_ne (s := T.coe.neighborFinset vT) (by omega) s₀
      have hs₁_adj : T.coe.Adj vT s₁ := (mem_neighborFinset _ _ _).mp hs₁_mem
      obtain ⟨w₁, hw₁_leaf, hw₁_brT⟩ := exists_leaf_mem_bridgeReachSet hT_bwd.isSubtree hs₁_adj
      have hw₁_L : w₁.1 ∈ L := by simpa [hTL] using hw₁_leaf
      obtain ⟨x, hx0, y, hyL, hy_not_0, hxT', hyT', s_x, s_y, hsx_mem, hsy_mem, hsxy,
          hx_brT, hy_brT⟩ : ∃ x ∈ L₀, ∃ y ∈ L, y ∉ L₀ ∧
          ∃ (hxT' : x ∈ T.verts) (hyT' : y ∈ T.verts) (s_x s_y : T.verts),
            s_x ∈ T.coe.neighborFinset vT ∧ s_y ∈ T.coe.neighborFinset vT ∧ s_x ≠ s_y ∧
            ⟨x, hxT'⟩ ∈ T.coe.bridgeReachSet s_x vT ∧
            ⟨y, hyT'⟩ ∈ T.coe.bridgeReachSet s_y vT := by
        by_cases hw₁_0 : w₁.1 ∈ L₀
        · obtain ⟨s_z, hsz_mem, hz'T, hz'_brT⟩ := hT_branch z'.1 hz'_L
          by_cases hsz0 : s_z = s₀
          · exact ⟨w₁.1, hw₁_0, z'.1, hz'_L, hz'_not_L₀, w₁.2, hz'T, s₁, s_z,
              hs₁_mem, hsz_mem, fun h ↦ hs10 (h.trans hsz0), hw₁_brT, hz'_brT⟩
          · exact ⟨x₀, hx₀L₀, z'.1, hz'_L, hz'_not_L₀, hx₀T, hz'T, s₀, s_z,
              hs₀_mem, hsz_mem, Ne.symm hsz0, hx₀_brT, hz'_brT⟩
        · exact ⟨x₀, hx₀L₀, w₁.1, hw₁_L, hw₁_0, hx₀T, w₁.2, s₀, s₁,
            hs₀_mem, hs₁_mem, hs10.symm, hx₀_brT, hw₁_brT⟩
      have hxL : x ∈ L := hL₀_sub hx0
      have hxy_ne : x ≠ y := fun h ↦ hy_not_0 (h ▸ hx0)
      obtain ⟨hxS', hx_brS⟩ := (Finset.mem_filter.mp hx0).2
      obtain ⟨r_y, hry_mem, hy_mem⟩ := Finset.mem_biUnion.mp (hL_sub_biU hyL)
      obtain ⟨-, hyS', hy_brS⟩ := Finset.mem_filter.mp hy_mem
      have hry_ne : r ≠ r_y := fun h ↦ hy_not_0 (Finset.mem_filter.mpr ⟨hyL, hyS', h ▸ hy_brS⟩)
      have hu_mem_xy : uS ∈ (hS_fwd.isSubtree.isTree.uniquePath ⟨x, hxS'⟩ ⟨y, hyS'⟩).support :=
        isTree_mem_uniquePath_of_sector_ne hS_fwd.isSubtree
          hr_adj ((mem_neighborFinset _ _ _).mp hry_mem) hry_ne hx_brS hy_brS
      have hv_mem_xy : vT ∈ (hT_bwd.isSubtree.isTree.uniquePath ⟨x, hxT'⟩ ⟨y, hyT'⟩).support :=
        isTree_mem_uniquePath_of_sector_ne hT_bwd.isSubtree
          ((mem_neighborFinset _ _ _).mp hsx_mem) ((mem_neighborFinset _ _ _).mp hsy_mem)
          hsxy hx_brT hy_brT
      obtain ⟨l_max, hl_max_mem, hl_max_eq⟩ := exists_goodCycle_of_leaf_pair
        hL hS_fwd hT_bwd hS_fair hT_fair hSL hTL hxL hyL hxy_ne
      rw [hl_max_eq hxS' hyS' hxT' hyT' hu_mem_xy hv_mem_xy] at hl_max_mem
      have hnot_mem_0 : 2 * qS + 2 * qT ∉ goodCycleLengthsSubgraph G X (S₀ ⊔ T₀) := fun hmem0 ↦ by
        have hle0 := goodCycle_length_le_two_mul_radii
          (hL.subset hL₀_sub) hS₀_fwd hT₀_bwd hS₀_fair hT₀_fair hS₀_leaf hT₀_leaf hmem0
        omega
      have hcard_step : (goodCycleLengthsSubgraph G X (S₀ ⊔ T₀)).card + 1 ≤
          (goodCycleLengthsSubgraph G X (S ⊔ T)).card := by
        rw [← Finset.card_insert_of_notMem hnot_mem_0]
        exact Finset.card_le_card (Finset.insert_subset_iff.mpr
          ⟨hl_max_mem, goodCycleLengthsSubgraph_mono (sup_le_sup hS₀_le hT₀_le)⟩)
      have hlog_step : Real.logb 2 (L.card : ℝ) ≤
          Real.logb 2 (Δ : ℝ) + Real.logb 2 (L₀.card : ℝ) := by
        calc Real.logb 2 (L.card : ℝ) ≤ Real.logb 2 ((Δ : ℝ) * (L₀.card : ℝ)) :=
              Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast (by omega : 0 < L.card))
                (by exact_mod_cast hr_big)
          _ = Real.logb 2 (Δ : ℝ) + Real.logb 2 (L₀.card : ℝ) :=
              Real.logb_mul (by exact_mod_cast (by omega : Δ ≠ 0))
                (by exact_mod_cast (by omega : L₀.card ≠ 0))
      have hdiv_step : Real.logb 2 (L.card : ℝ) / Real.logb 2 (Δ : ℝ) ≤
          Real.logb 2 (L₀.card : ℝ) / Real.logb 2 (Δ : ℝ) + 1 := by
        rw [div_le_iff₀ hlogΔ_pos, div_add_one (ne_of_gt hlogΔ_pos),
          div_mul_cancel₀ _ (ne_of_gt hlogΔ_pos)]; linarith
      have hcard_real : ((goodCycleLengthsSubgraph G X (S₀ ⊔ T₀)).card : ℝ) + 1 ≤
          ((goodCycleLengthsSubgraph G X (S ⊔ T)).card : ℝ) := by exact_mod_cast hcard_step
      rw [← hm]
      linarith

/-- **Good-Cycle Lower Bound under Maximum-Degree Control**: if `L` (`2 ≤ |L|`) is a forward
antichain under `X`, `S` and `T` are fair forward- and backward-directed trees in `G` with leaf set
`L`, and every vertex of `S` has degree at most `Δ` (`2 ≤ Δ`) in `S`, then `S ⊔ T` contains at
least `log₂ |L| / log₂ Δ` distinct good cycle lengths. -/
theorem lem_C1 {G : SimpleGraph V} [Fintype V]
    {X : Fin (Fintype.card V) ≃ V} {Δ : ℕ} (hΔ : 2 ≤ Δ)
    {L : Finset V} (hL_card : 2 ≤ L.card) (hL : IsForwardAntichain G X L)
    {S T : G.Subgraph} [Fintype S.verts] [DecidableRel S.coe.Adj]
    {u v : V} {qS qT : ℕ}
    (hS_fwd : IsForwardDirected G X S u) (hT_bwd : IsBackwardDirected G X T v)
    (hS_fair : IsFairRootedTree G S u qS) (hT_fair : IsFairRootedTree G T v qT)
    (hSL : subgraphLeafSet G S = (L : Set V)) (hTL : subgraphLeafSet G T = (L : Set V))
    (hdeg : ∀ x : S.verts, S.coe.degree x ≤ Δ) :
    Real.logb 2 (L.card : ℝ) / Real.logb 2 (Δ : ℝ) ≤
      ((goodCycleLengthsSubgraph G X (S ⊔ T)).card : ℝ) := by
  refine lem_C1_of_forwardNeighbors_le hΔ hL_card hL hS_fwd hT_bwd hS_fair hT_fair hSL hTL
    fun x hx ↦ ?_
  calc {y ∈ S.neighborSet x | X.symm x < X.symm y}.ncard
      ≤ (S.neighborSet x).ncard := Set.ncard_le_ncard (fun _ hy ↦ hy.1) (Set.toFinite _)
    _ = (S.coe.neighborSet ⟨x, hx⟩).ncard := by
          rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
            Nat.card_congr (S.coeNeighborSetEquiv ⟨x, hx⟩)]
    _ = S.coe.degree ⟨x, hx⟩ := by
          rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, card_neighborSet_eq_degree]
    _ ≤ Δ := hdeg ⟨x, hx⟩

/-- **Good-Cycle Lower Bound in `k`-Ordered Graphs**: in any `k`-ordered graph `(G, X)` with
`2 ≤ k`, if `L` (`2 ≤ |L|`) is a forward antichain and `S`, `T` are fair forward- and
backward-directed trees with leaf set `L`, then `S ⊔ T` contains at least `log₂ |L| / log₂ k`
distinct good cycle lengths (requiring no extra maximum-degree bound on `S`). -/
theorem IsKOrdered.lem_C1 {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    {k : ℕ} (hk : 2 ≤ k) {X : Fin (Fintype.card V) ≃ V} (hX : IsKOrdered k G X)
    {L : Finset V} (hL_card : 2 ≤ L.card) (hL : IsForwardAntichain G X L)
    {S T : G.Subgraph} {u v : V} {qS qT : ℕ}
    (hS_fwd : IsForwardDirected G X S u) (hT_bwd : IsBackwardDirected G X T v)
    (hS_fair : IsFairRootedTree G S u qS) (hT_fair : IsFairRootedTree G T v qT)
    (hSL : subgraphLeafSet G S = (L : Set V)) (hTL : subgraphLeafSet G T = (L : Set V)) :
    Real.logb 2 (L.card : ℝ) / Real.logb 2 (k : ℝ) ≤
      ((goodCycleLengthsSubgraph G X (S ⊔ T)).card : ℝ) := by
  refine lem_C1_of_forwardNeighbors_le hk hL_card hL hS_fwd hT_bwd hS_fair hT_fair hSL hTL
    fun x _ ↦ ?_
  have hsub : {y ∈ S.neighborSet x | X.symm x < X.symm y} ⊆
      (forwardNeighbors G X (X.symm x) : Set V) := fun y ⟨hyS, hlt⟩ ↦ by
    rw [Finset.mem_coe, mem_forwardNeighbors_iff, X.apply_symm_apply]
    exact ⟨S.adj_sub hyS, hlt⟩
  calc {y ∈ S.neighborSet x | X.symm x < X.symm y}.ncard
      ≤ (forwardNeighbors G X (X.symm x) : Set V).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
    _ = forwardDeg G X (X.symm x) := by rw [Set.ncard_coe_finset, forwardDeg_def]
    _ ≤ k := hX.forwardDeg_le (by omega) (X.symm x)

end LemmaC1

/-! ### 4. Main Cycle-Length Theorems (`\label{thm:ord->uppc(G)}` & `\label{thm:d-3-cCL}`) -/

section MainCycleTheorems

variable {V : Type*}

/-- Sharp cycle-length lower bound in `k`-ordered graphs (`3 ≤ k`, `k + 1 ≤ |V|`):
`(log₂ |V| - 3) / (3 + log₂ k) ≤ |C_G|`. -/
theorem IsKOrdered.logb_sub_three_div_le_card_cycleLengths {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) (hcard : k + 1 ≤ Fintype.card V)
    {X : Fin (Fintype.card V) ≃ V} (hX : IsKOrdered k G X) :
    (Real.logb 2 (Fintype.card V : ℝ) - 3) / (3 + Real.logb 2 (k : ℝ)) ≤
      ((cycleLengths G).card : ℝ) := by
  classical
  obtain ⟨u₀, v₀, p₀, hp₀_fwd, hp₀_len⟩ :=
    hX.exists_forward_walk_length_ge_two (by omega : 3 ≤ Fintype.card V)
  let lengths : Finset ℕ := (Finset.range (Fintype.card V)).filter fun len ↦
    ∃ (u v : V) (q : G.Walk u v), IsForwardWalk X q ∧ q.length = len
  have hp₀_mem : p₀.length ∈ lengths := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr hp₀_fwd.isPath.length_lt, u₀, v₀, p₀, hp₀_fwd, rfl⟩
  let ℓ_max : ℕ := lengths.max' ⟨p₀.length, hp₀_mem⟩
  have hℓ_ge2 : 2 ≤ ℓ_max := hp₀_len.trans (Finset.le_max' lengths _ hp₀_mem)
  obtain ⟨u_m, v_m, P_m, hPm_fwd, hPm_len⟩ :=
    (Finset.mem_filter.mp (Finset.max'_mem lengths ⟨p₀.length, hp₀_mem⟩)).2
  let c : ℕ := ℓ_max + 1
  have hc3 : 3 ≤ c := by omega
  have hno_c : ∀ (u v : V) (p : G.Walk u v), IsForwardWalk X p → p.length ≠ c := fun u v p hp hlen ↦
    have hle := Finset.le_max' lengths p.length
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp.isPath.length_lt, u, v, p, hp, rfl⟩)
    by omega
  have hvine : Real.logb 2 (c : ℝ) - 1 ≤ ((cycleLengths G).card : ℝ) := by
    simpa [c] using hX.logb_le_card_cycleLengths_of_forward_walk hℓ_ge2
      ⟨u_m, v_m, P_m, hPm_fwd, hPm_len⟩
  have hlogk_pos : 0 < Real.logb 2 (k : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < k))
  have hden_pos : 0 < 3 + Real.logb 2 (k : ℝ) := by linarith
  by_cases hbig : c ^ 3 < Fintype.card V
  · obtain ⟨L₀, S₀, T₀, u', v', qS, qT, hL₀_anti, hS₀_fwd, hT₀_bwd, hS₀_fair, hT₀_fair,
        hS₀_leaf, hT₀_leaf, hV_le, hL₀_two, -, -⟩ :=
      lem_perfect_2tree_of_cube_lt hX (by omega : 1 ≤ c) hno_c hbig
    have hC1_good := hX.lem_C1 (by omega : 2 ≤ k) hL₀_two hL₀_anti
      hS₀_fwd hT₀_bwd hS₀_fair hT₀_fair hS₀_leaf hT₀_leaf
    have hsub_card : ((goodCycleLengthsSubgraph G X (S₀ ⊔ T₀)).card : ℝ) ≤
        ((cycleLengths G).card : ℝ) :=
      by exact_mod_cast Finset.card_le_card (goodCycleLengthsSubgraph_subset_cycleLengths (S₀ ⊔ T₀))
    have hC1 : Real.logb 2 (L₀.card : ℝ) ≤ Real.logb 2 (k : ℝ) * ((cycleLengths G).card : ℝ) := by
      have hdiv := hC1_good.trans hsub_card
      rwa [div_le_iff₀ hlogk_pos, mul_comm] at hdiv
    have hlogV : Real.logb 2 (Fintype.card V : ℝ) ≤
        3 * Real.logb 2 (c : ℝ) + Real.logb 2 (L₀.card : ℝ) := by
      calc Real.logb 2 (Fintype.card V : ℝ) ≤ Real.logb 2 (((c : ℝ) ^ 3) * (L₀.card : ℝ)) :=
            Real.logb_le_logb_of_le (by norm_num)
              (by exact_mod_cast (by omega : 0 < Fintype.card V)) (by exact_mod_cast hV_le)
        _ = Real.logb 2 ((c : ℝ) ^ 3) + Real.logb 2 (L₀.card : ℝ) :=
            Real.logb_mul (by positivity) (by exact_mod_cast (by omega : L₀.card ≠ 0))
        _ = 3 * Real.logb 2 (c : ℝ) + Real.logb 2 (L₀.card : ℝ) := by
            rw [Real.logb_pow]; norm_num
    rw [div_le_iff₀ hden_pos]; nlinarith
  · have hV_le : Fintype.card V ≤ c ^ 3 := Nat.le_of_not_lt hbig
    have hlogV : Real.logb 2 (Fintype.card V : ℝ) ≤ 3 * Real.logb 2 (c : ℝ) := by
      calc Real.logb 2 (Fintype.card V : ℝ) ≤ Real.logb 2 ((c : ℝ) ^ 3) :=
            Real.logb_le_logb_of_le (by norm_num)
              (by exact_mod_cast (by omega : 0 < Fintype.card V)) (by exact_mod_cast hV_le)
        _ = 3 * Real.logb 2 (c : ℝ) := by rw [Real.logb_pow]; norm_num
    have hlogc_ge1 : 1 ≤ Real.logb 2 (c : ℝ) := by
      rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
      exact Real.logb_le_logb_of_le (by norm_num) (by norm_num)
        (by exact_mod_cast (by omega : 2 ≤ c))
    rw [div_le_iff₀ hden_pos]; nlinarith

/-- **Cycle-Length Lower Bound in `k`-Ordered Graphs**: every `k`-ordered graph (`3 ≤ k`) on
`n ≥ k + 1` vertices contains cycles of at least `log₂ n / (3 + log₂ k) - 2` distinct lengths. -/
theorem IsKOrdered.logb_le_card_cycleLengths {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) (hcard : k + 1 ≤ Fintype.card V)
    {X : Fin (Fintype.card V) ≃ V} (hX : IsKOrdered k G X) :
    Real.logb 2 (Fintype.card V : ℝ) / (3 + Real.logb 2 (k : ℝ)) - 2 ≤
      ((cycleLengths G).card : ℝ) := by
  have hsharp := hX.logb_sub_three_div_le_card_cycleLengths hk hcard
  have hlogk_pos : 0 < Real.logb 2 (k : ℝ) :=
    Real.logb_pos (by norm_num) (by exact_mod_cast (by omega : 1 < k))
  have hden_pos : 0 < 3 + Real.logb 2 (k : ℝ) := by linarith
  have h3_le : 3 / (3 + Real.logb 2 (k : ℝ)) ≤ 2 := (div_le_iff₀ hden_pos).mpr (by linarith)
  rw [sub_div] at hsharp; linarith

/-- Sharp cycle-length lower bound in degree `k`-critical graphs (`3 ≤ k`, `k + 1 ≤ |V|`):
`(log₂ |V| - 3) / (3 + log₂ k) ≤ |C_G|`. -/
theorem IsDegreeCritical.logb_sub_three_div_le_card_cycleLengths {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) (hcard : k + 1 ≤ Fintype.card V)
    (hG : IsDegreeCritical k G) :
    (Real.logb 2 (Fintype.card V : ℝ) - 3) / (3 + Real.logb 2 (k : ℝ)) ≤
      ((cycleLengths G).card : ℝ) := by
  obtain ⟨X, hX⟩ := exists_isKOrdered hk hcard hG
  exact hX.logb_sub_three_div_le_card_cycleLengths hk hcard

/-- Cycle-length lower bound in degree `k`-critical graphs (`3 ≤ k`, `k + 1 ≤ |V|`):
`log₂ |V| / (3 + log₂ k) - 2 ≤ |C_G|`. -/
theorem IsDegreeCritical.logb_le_card_cycleLengths {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] {k : ℕ} (hk : 3 ≤ k) (hcard : k + 1 ≤ Fintype.card V)
    (hG : IsDegreeCritical k G) :
    Real.logb 2 (Fintype.card V : ℝ) / (3 + Real.logb 2 (k : ℝ)) - 2 ≤
      ((cycleLengths G).card : ℝ) := by
  obtain ⟨X, hX⟩ := exists_isKOrdered hk hcard hG
  exact hX.logb_le_card_cycleLengths hk hcard

/-- Sharp unconditional cycle-length lower bound for every finite degree `3`-critical graph:
`(log₂ |V| - 3) / (3 + log₂ 3) ≤ |C_G|`. -/
theorem IsDegreeCritical.logb_sub_three_div_le_card_cycleLengths_three {G : SimpleGraph V}
    [Fintype V] [DecidableRel G.Adj] (hG : IsDegreeCritical 3 G) :
    (Real.logb 2 (Fintype.card V : ℝ) - 3) / (3 + Real.logb 2 (3 : ℝ)) ≤
      ((cycleLengths G).card : ℝ) := by
  by_cases h4 : 4 ≤ Fintype.card V
  · exact IsDegreeCritical.logb_sub_three_div_le_card_cycleLengths (by decide) h4 hG
  · classical
    have hpos := hG.card_pos (by decide)
    have hedge_eq := ((isDegreeCritical_def 3 G).mp hG).1
    rw [show (3 : ℕ).choose 2 = 3 by decide] at hedge_eq
    have hedge_le : G.edgeFinset.card ≤ (Fintype.card V).choose 2 := by
      rw [← card_edgeFinset_top_eq_card_choose_two (V := V)]
      exact Finset.card_le_card (edgeFinset_mono le_top)
    have hcard1 : Fintype.card V = 1 := by
      rcases (by omega : Fintype.card V = 1 ∨ Fintype.card V = 2 ∨ Fintype.card V = 3) with
        h1 | h2 | h3
      · exact h1
      · rw [h2] at hedge_eq hedge_le; simp at hedge_le; omega
      · rw [h3] at hedge_eq hedge_le; simp at hedge_le; omega
    rw [hcard1, Nat.cast_one, Real.logb_one]
    have hden_pos : 0 < 3 + Real.logb 2 (3 : ℝ) := by
      have := Real.logb_pos (by norm_num : (1 : ℝ) < 2) (by norm_num : (1 : ℝ) < 3); linarith
    exact (div_nonpos_of_nonpos_of_nonneg (by norm_num) (le_of_lt hden_pos)).trans
      (Nat.cast_nonneg _)

/-- **Logarithmic Cycle-Spectrum Theorem for Degree `3`-Critical Graphs**: every finite degree
`3`-critical graph on `n` vertices contains cycles of at least `log₂ n / (3 + log₂ 3) - 2`
distinct lengths. -/
theorem IsDegreeCritical.logb_le_card_cycleLengths_three {G : SimpleGraph V} [Fintype V]
    [DecidableRel G.Adj] (hG : IsDegreeCritical 3 G) :
    Real.logb 2 (Fintype.card V : ℝ) / (3 + Real.logb 2 (3 : ℝ)) - 2 ≤
      ((cycleLengths G).card : ℝ) := by
  have hsharp := IsDegreeCritical.logb_sub_three_div_le_card_cycleLengths_three hG
  have hlog3_pos : 0 < Real.logb 2 (3 : ℝ) := Real.logb_pos (by norm_num) (by norm_num)
  have hden_pos : 0 < 3 + Real.logb 2 (3 : ℝ) := by linarith
  have h3_le : 3 / (3 + Real.logb 2 (3 : ℝ)) ≤ 2 := (div_le_iff₀ hden_pos).mpr (by linarith)
  rw [sub_div] at hsharp; linarith

/-- Existential `O(1)` formulation of the logarithmic cycle-spectrum bound for degree `3`-critical
graphs, confirming `SimpleGraph.NarinsPokrovskiySzaboManyCyclesConjecture` up to the constant
factor `3 * (3 + log₂ 3)`. -/
theorem exists_const_logb_le_card_cycleLengths_three :
    ∃ C : ℝ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsDegreeCritical 3 G →
      Real.logb 2 (Fintype.card V : ℝ) / (3 + Real.logb 2 (3 : ℝ)) - C ≤
        ((cycleLengths G).card : ℝ) :=
  ⟨2, fun _ _ hG ↦ IsDegreeCritical.logb_le_card_cycleLengths_three hG⟩

end MainCycleTheorems

end Papers.arxiv_2504_11656
