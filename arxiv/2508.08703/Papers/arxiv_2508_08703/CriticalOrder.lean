module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ema Skottova, Raphael Steiner, "Critical
   edge sets in vertex-critical graphs", arXiv:2508.08703, https://arxiv.org/abs/2508.08703.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_08703.Defs
public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import PaperLib.Combinatorics.StructuralDecomposition.Modular

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Set.Card

/-!
# Sparse `k`-Chromatic-Critical Graphs of Prescribed Order (`lem:critorder`)

This module formalizes Section 2, Lemma `lem:critorder`, of Skottova and Steiner (*Critical edge
sets in vertex-critical graphs*, `arXiv:2508.08703`), establishing that for every `k ≥ 4` and every
`n ≥ k + 3`, there exists a `k`-chromatic-critical (`SimpleGraph.IsChromaticCritical`) simple graph
on `n` vertices with at most `(k - 2) * n` edges.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2508_08703.isChromaticCritical_join_top_fin_one`: adding a universal vertex to a
  `k`-chromatic-critical graph (`k ≥ 1`) yields a `(k + 1)`-chromatic-critical graph.
- `Papers.arxiv_2508_08703.ncard_edgeSet_join_top_fin_one`: edge count of `G.join ⊤` on `Fin 1`.
- `Papers.arxiv_2508_08703.wheelGraphIsoCycleJoinTop`: isomorphism between `wheelGraph n` and
  `(cycleGraph n).join (⊤ : SimpleGraph (Fin 1))`.
- `Papers.arxiv_2508_08703.isChromaticCritical_wheelGraph`,
  `Papers.arxiv_2508_08703.ncard_edgeSet_wheelGraph`: odd wheels (`n ≥ 3`) are
  `4`-chromatic-critical with `2 * n` edges.
- `Papers.arxiv_2508_08703.HajosVertex`, `Papers.arxiv_2508_08703.hajosJoin`: the Hajós join
  of two simple graphs along chosen edges.
- `Papers.arxiv_2508_08703.isChromaticCritical_hajosJoin`,
  `Papers.arxiv_2508_08703.ncard_edgeSet_hajosJoin`: for `k ≥ 3`, the Hajós join of two
  `k`-chromatic-critical graphs is `k`-chromatic-critical with `|E(G₁)| + |E(G₂)| - 1` edges.
- `Papers.arxiv_2508_08703.exists_isChromaticCritical_order_le_edges`: Lemma `lem:critorder`.
- `Papers.arxiv_2508_08703.hajosJoin_top_four_witness`: non-degenerate intended-domain witness.

## Source correspondence

Corresponds to Section 2 (`sec:deduct`), Lemma `lem:critorder`, of
`main.tex` (`arXiv:2508.08703`).
-/

@[expose] public section

namespace Papers.arxiv_2508_08703

open SimpleGraph Finset

/-! ### 1. Transfer Helpers -/

section Helpers

private lemma isChromaticCritical_succ_iff_vc_ec {V : Type*} {G : SimpleGraph V} {m : ℕ} :
    G.IsChromaticCritical (m + 1) ↔
      ¬ G.Colorable m ∧
        (∀ v : V, (G.induce ({v}ᶜ : Set V)).Colorable m) ∧
        (∀ e ∈ G.edgeSet, (G.deleteEdges {e}).Colorable m) := by
  rw [isChromaticCritical_iff_isVertexCritical_and_isEdgeChromaticCritical,
    isVertexCritical_succ_iff_colorable, isEdgeChromaticCritical_succ_iff_colorable]
  tauto

private lemma iso_ncard_edgeSet {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.edgeSet.ncard = H.edgeSet.ncard := by
  have himg : Sym2.map e '' G.edgeSet = H.edgeSet := by
    ext a
    simp only [Set.mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact e.map_mem_edgeSet_iff.mpr hb
    · intro ha
      refine ⟨Sym2.map e.symm a, e.symm.map_mem_edgeSet_iff.mpr ha, ?_⟩
      induction a using Sym2.ind with
      | _ x y => simp
  rw [← himg, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective)]

private lemma exists_isChromaticCritical_fin_of_card_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k n m : ℕ} (hcard : Fintype.card V = n) (hG : G.IsChromaticCritical k)
    (he : G.edgeSet.ncard ≤ m) :
    ∃ H : SimpleGraph (Fin n), H.IsChromaticCritical k ∧ H.edgeSet.ncard ≤ m := by
  let e : V ≃ Fin n := Fintype.equivFinOfCardEq hcard
  let iso : G ≃g G.comap e.symm := (Iso.comap e.symm G).symm
  refine ⟨G.comap e.symm, hG.of_iso iso, ?_⟩
  rw [← iso_ncard_edgeSet iso]
  exact he

private lemma color_eq_of_colorable_deleteEdges {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hnc : ¬ G.Colorable m) {u v : V} (C : (G.deleteEdges {s(u, v)}).Coloring (Fin m)) :
    C u = C v := by
  by_contra hne
  apply hnc
  refine ⟨Coloring.mk C ?_⟩
  intro a b hab
  by_cases he : s(a, b) = s(u, v)
  · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne
    · exact Ne.symm hne
  · exact C.valid (deleteEdges_adj.mpr ⟨hab, he⟩)

end Helpers

/-! ### 2. Adding a Universal Vertex -/

section UniversalVertex

private lemma join_top_fin_one_not_colorable {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hnc : ¬ G.Colorable m) :
    ¬ (G.join (⊤ : SimpleGraph (Fin 1))).Colorable (m + 1) := by
  rintro ⟨C⟩
  let c₀ : Fin (m + 1) := C (.inr 0)
  have hne : ∀ v : V, C (.inl v) ≠ c₀ := fun v ↦
    C.valid (join_adj_inl_inr v 0)
  let e : {c : Fin (m + 1) // c ≠ c₀} ≃ Fin m :=
    Fintype.equivFinOfCardEq (by simp)
  apply hnc
  refine ⟨Coloring.mk (fun v ↦ e ⟨C (.inl v), hne v⟩) ?_⟩
  intro u v huv
  exact e.injective.ne (Subtype.coe_ne_coe.mp (C.valid (join_adj_inl.mpr huv)))

private lemma join_top_fin_one_colorable_induce_compl_inr {V : Type*} {G : SimpleGraph V}
    {m : ℕ} (hcol : G.Colorable (m + 1)) (j : Fin 1) :
    ((G.join (⊤ : SimpleGraph (Fin 1))).induce ({.inr j}ᶜ : Set (V ⊕ Fin 1))).Colorable
      (m + 1) := by
  obtain ⟨C⟩ := hcol
  let f : ({.inr j}ᶜ : Set (V ⊕ Fin 1)) → Fin (m + 1) := fun x ↦ match x with
    | ⟨.inl v, _⟩ => C v
    | ⟨.inr z, hz⟩ => absurd (congrArg Sum.inr (Subsingleton.elim z j)) hz
  refine ⟨Coloring.mk f ?_⟩
  rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hadj
  rw [induce_adj] at hadj
  rcases x₁ with v₁ | z₁
  · rcases x₂ with v₂ | z₂
    · exact C.valid (join_adj_inl.mp hadj)
    · exact absurd (congrArg Sum.inr (Subsingleton.elim z₂ j)) hx₂
  · exact absurd (congrArg Sum.inr (Subsingleton.elim z₁ j)) hx₁

private lemma join_top_fin_one_colorable_induce_compl_inl {V : Type*} {G : SimpleGraph V}
    {m : ℕ} (hc : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Colorable m) (v : V) :
    ((G.join (⊤ : SimpleGraph (Fin 1))).induce ({.inl v}ᶜ : Set (V ⊕ Fin 1))).Colorable
      (m + 1) := by
  obtain ⟨C⟩ := hc v
  let f : ({.inl v}ᶜ : Set (V ⊕ Fin 1)) → Fin (m + 1) := fun x ↦ match x with
    | ⟨.inl u, hu⟩ => (C ⟨u, fun h ↦ hu (congrArg Sum.inl (Set.mem_singleton_iff.mp h))⟩).castSucc
    | ⟨.inr _, _⟩ => Fin.last m
  refine ⟨Coloring.mk f ?_⟩
  rintro ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩ hadj
  rw [induce_adj] at hadj
  rcases x₁ with u₁ | z₁ <;> rcases x₂ with u₂ | z₂
  · exact Fin.castSucc_injective m |>.ne (C.valid (induce_adj.mpr (join_adj_inl.mp hadj)))
  · exact (Fin.castSucc_lt_last _).ne
  · exact (Fin.castSucc_lt_last _).ne'
  · exact absurd (Subsingleton.elim z₁ z₂) ((⊤ : SimpleGraph (Fin 1)).ne_of_adj
      (join_adj_inr.mp hadj))

private lemma join_top_fin_one_colorable_deleteEdges_inl_inl {V : Type*} {G : SimpleGraph V}
    {m : ℕ} {u v : V} (hc : (G.deleteEdges {s(u, v)}).Colorable m) :
    ((G.join (⊤ : SimpleGraph (Fin 1))).deleteEdges {s(.inl u, .inl v)}).Colorable (m + 1) := by
  obtain ⟨C⟩ := hc
  let f : V ⊕ Fin 1 → Fin (m + 1)
    | .inl w => (C w).castSucc
    | .inr _ => Fin.last m
  refine ⟨Coloring.mk f ?_⟩
  intro x y hxy
  obtain ⟨hadj, hnmem⟩ := deleteEdges_adj.mp hxy
  rcases x with a | z₁ <;> rcases y with b | z₂
  · have hne : s(a, b) ≠ s(u, v) := by
      intro h
      apply hnmem
      change Sym2.map Sum.inl s(a, b) = Sym2.map Sum.inl s(u, v)
      rw [h]
    exact Fin.castSucc_injective m |>.ne
      (C.valid (deleteEdges_adj.mpr ⟨join_adj_inl.mp hadj, hne⟩))
  · exact (Fin.castSucc_lt_last _).ne
  · exact (Fin.castSucc_lt_last _).ne'
  · exact absurd (Subsingleton.elim z₁ z₂) ((⊤ : SimpleGraph (Fin 1)).ne_of_adj
      (join_adj_inr.mp hadj))

private lemma join_top_fin_one_colorable_deleteEdges_inl_inr {V : Type*} {G : SimpleGraph V}
    {m : ℕ} {u : V} (hc : (G.induce ({u}ᶜ : Set V)).Colorable m) (j : Fin 1) :
    ((G.join (⊤ : SimpleGraph (Fin 1))).deleteEdges {s(.inl u, .inr j)}).Colorable (m + 1) := by
  classical
  obtain ⟨C⟩ := hc
  let f : V ⊕ Fin 1 → Fin (m + 1)
    | .inl w => if hw : w = u then Fin.last m else (C ⟨w, hw⟩).castSucc
    | .inr _ => Fin.last m
  refine ⟨Coloring.mk f ?_⟩
  intro x y hxy
  obtain ⟨hadj, hnmem⟩ := deleteEdges_adj.mp hxy
  rcases x with a | z₁ <;> rcases y with b | z₂
  · have hadjG : G.Adj a b := join_adj_inl.mp hadj
    dsimp [f]
    split_ifs with ha hb hb
    · exact absurd (ha.trans hb.symm) (G.ne_of_adj hadjG)
    · exact (Fin.castSucc_lt_last _).ne'
    · exact (Fin.castSucc_lt_last _).ne
    · exact Fin.castSucc_injective m |>.ne (C.valid (induce_adj.mpr hadjG))
  · dsimp [f]
    split_ifs with ha
    · exfalso
      apply hnmem
      rw [Set.mem_singleton_iff, ha, Subsingleton.elim z₂ j]
    · exact (Fin.castSucc_lt_last _).ne
  · dsimp [f]
    split_ifs with hb
    · exfalso
      apply hnmem
      rw [Set.mem_singleton_iff, hb, Subsingleton.elim z₁ j, Sym2.eq_swap]
    · exact (Fin.castSucc_lt_last _).ne'
  · exact absurd (Subsingleton.elim z₁ z₂) ((⊤ : SimpleGraph (Fin 1)).ne_of_adj
      (join_adj_inr.mp hadj))

/-- Adding a universal vertex (`G.join (⊤ : SimpleGraph (Fin 1))`) to a `k`-chromatic-critical
graph (`1 ≤ k`) produces a `(k + 1)`-chromatic-critical graph. -/
theorem isChromaticCritical_join_top_fin_one {V : Type*} {G : SimpleGraph V} {k : ℕ} (hk : 1 ≤ k)
    (hG : G.IsChromaticCritical k) :
    (G.join (⊤ : SimpleGraph (Fin 1))).IsChromaticCritical (k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hcolG : G.Colorable (m + 1) :=
    chromaticNumber_le_iff_colorable.mp hG.chromaticNumber_eq.le
  obtain ⟨hnc, hvc, hec⟩ := isChromaticCritical_succ_iff_vc_ec.mp hG
  refine isChromaticCritical_succ_iff_vc_ec.mpr ⟨join_top_fin_one_not_colorable hnc, ?_, ?_⟩
  · rintro (v | j)
    · exact join_top_fin_one_colorable_induce_compl_inl hvc v
    · exact join_top_fin_one_colorable_induce_compl_inr hcolG j
  · intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : (G.join (⊤ : SimpleGraph (Fin 1))).Adj x y :=
        (G.join (⊤ : SimpleGraph (Fin 1))).mem_edgeSet.mp he
      rcases x with u | j₁ <;> rcases y with v | j₂
      · exact join_top_fin_one_colorable_deleteEdges_inl_inl
          (hec s(u, v) (G.mem_edgeSet.mpr (join_adj_inl.mp hadj)))
      · exact join_top_fin_one_colorable_deleteEdges_inl_inr (hvc u) j₂
      · rw [Sym2.eq_swap]
        exact join_top_fin_one_colorable_deleteEdges_inl_inr (hvc v) j₁
      · exact absurd (Subsingleton.elim j₁ j₂) ((⊤ : SimpleGraph (Fin 1)).ne_of_adj
          (join_adj_inr.mp hadj))

/-- Adding a universal vertex to a graph on a finite vertex type `V` adds `Fintype.card V` edges. -/
theorem ncard_edgeSet_join_top_fin_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    (G.join (⊤ : SimpleGraph (Fin 1))).edgeSet.ncard = G.edgeSet.ncard + Fintype.card V := by
  let J := G.join (⊤ : SimpleGraph (Fin 1))
  let E₁ : Set (Sym2 (V ⊕ Fin 1)) := Sym2.map Sum.inl '' G.edgeSet
  let star : V → Sym2 (V ⊕ Fin 1) := fun v ↦ s(Sum.inl v, Sum.inr (0 : Fin 1))
  let E₂ : Set (Sym2 (V ⊕ Fin 1)) := star '' Set.univ
  have hstar_inj : Function.Injective star := by
    intro u v huv
    rcases Sym2.eq_iff.mp huv with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Sum.inl_injective h1
    · exact absurd h1 Sum.inl_ne_inr
  have hdisj : Disjoint E₁ E₂ := by
    rw [Set.disjoint_left]
    rintro e ⟨b, _, rfl⟩ ⟨v, _, hv⟩
    have hmem : (Sum.inr (0 : Fin 1) : V ⊕ Fin 1) ∈ star v := Sym2.mem_mk_right _ _
    rw [hv] at hmem
    obtain ⟨w, _, hw⟩ := Sym2.mem_map.mp hmem
    exact Sum.inl_ne_inr hw
  have heq : J.edgeSet = E₁ ∪ E₂ := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_edgeSet, Set.mem_union]
      rcases x with u | j₁ <;> rcases y with v | j₂
      · have hnot : s(Sum.inl u, Sum.inl v) ∉ E₂ := by
          rintro ⟨w, _, hw⟩
          have hmem : (Sum.inr (0 : Fin 1) : V ⊕ Fin 1) ∈ star w := Sym2.mem_mk_right _ _
          rw [hw] at hmem
          rcases Sym2.mem_iff.mp hmem with h | h <;> exact Sum.inr_ne_inl h
        have hmem1 : s(Sum.inl u, Sum.inl v) ∈ E₁ ↔ G.Adj u v := by
          constructor
          · rintro ⟨b, hb, hbe⟩
            have hbeq : b = s(u, v) := (Sym2.map.injective Sum.inl_injective)
              (by simpa using hbe)
            exact G.mem_edgeSet.mp (hbeq ▸ hb)
          · intro huv
            exact ⟨s(u, v), G.mem_edgeSet.mpr huv, rfl⟩
        simp [J, hnot, hmem1]
      · have hj₂ : j₂ = 0 := Subsingleton.elim j₂ 0
        subst hj₂
        simp [J, E₂, star]
      · have hj₁ : j₁ = 0 := Subsingleton.elim j₁ 0
        subst hj₁
        simp only [J, join_adj_inr_inl, true_iff]
        exact Or.inr ⟨v, Set.mem_univ v, Sym2.eq_swap⟩
      · have hj₁ : j₁ = 0 := Subsingleton.elim j₁ 0
        have hj₂ : j₂ = 0 := Subsingleton.elim j₂ 0
        subst hj₁ hj₂
        have hn1 : s(Sum.inr (0 : Fin 1), Sum.inr (0 : Fin 1)) ∉ E₁ := by
          rintro ⟨b, _, hbe⟩
          have hmem : (Sum.inl b.out.1 : V ⊕ Fin 1) ∈ Sym2.map Sum.inl b :=
            Sym2.mem_map.mpr ⟨b.out.1, Sym2.out_fst_mem b, rfl⟩
          rw [hbe] at hmem
          rcases Sym2.mem_iff.mp hmem with h | h <;> exact Sum.inl_ne_inr h
        have hn2 : s(Sum.inr (0 : Fin 1), Sum.inr (0 : Fin 1)) ∉ E₂ := by
          rintro ⟨w, _, hw⟩
          have hmem : (Sum.inl w : V ⊕ Fin 1) ∈ star w := Sym2.mem_mk_left _ _
          rw [hw] at hmem
          rcases Sym2.mem_iff.mp hmem with h | h <;> exact Sum.inl_ne_inr h
        simp [J, hn1, hn2]
  change J.edgeSet.ncard = G.edgeSet.ncard + Fintype.card V
  rw [heq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
    Set.ncard_image_of_injective _ hstar_inj, Set.ncard_univ, Nat.card_eq_fintype_card]

end UniversalVertex

/-! ### 3. Wheel Graphs -/

section WheelGraph

/-- Graph isomorphism identifying `wheelGraph n` with
`(cycleGraph n).join (⊤ : SimpleGraph (Fin 1))`, mapping `none` to `.inr 0` and `some i` to
`.inl i`. -/
def wheelGraphIsoCycleJoinTop (n : ℕ) :
    wheelGraph n ≃g (cycleGraph n).join (⊤ : SimpleGraph (Fin 1)) where
  toFun
    | none => .inr 0
    | some i => .inl i
  invFun
    | .inl i => some i
    | .inr _ => none
  left_inv x := by cases x <;> rfl
  right_inv y := by
    rcases y with i | j
    · rfl
    · simp [Subsingleton.elim j 0]
  map_rel_iff' {x y} := by
    cases x <;> cases y <;> simp

@[simp] theorem wheelGraphIsoCycleJoinTop_apply_none (n : ℕ) :
    wheelGraphIsoCycleJoinTop n none = .inr 0 := rfl

@[simp] theorem wheelGraphIsoCycleJoinTop_apply_some (n : ℕ) (i : Fin n) :
    wheelGraphIsoCycleJoinTop n (some i) = .inl i := rfl

@[simp] theorem wheelGraphIsoCycleJoinTop_symm_apply_inl (n : ℕ) (i : Fin n) :
    (wheelGraphIsoCycleJoinTop n).symm (.inl i) = some i := rfl

@[simp] theorem wheelGraphIsoCycleJoinTop_symm_apply_inr (n : ℕ) (j : Fin 1) :
    (wheelGraphIsoCycleJoinTop n).symm (.inr j) = none := rfl

/-- Every odd wheel graph `wheelGraph n` with `3 ≤ n` is `4`-chromatic-critical. -/
theorem isChromaticCritical_wheelGraph {n : ℕ} (hn : Odd n) (hn3 : 3 ≤ n) :
    (wheelGraph n).IsChromaticCritical 4 :=
  (Iso.isChromaticCritical_iff (wheelGraphIsoCycleJoinTop n)).mpr
    (isChromaticCritical_join_top_fin_one (by decide) (isChromaticCritical_cycleGraph_odd hn hn3))

/-- The cycle graph `cycleGraph n` (`3 ≤ n`) has `n` edges. -/
theorem ncard_edgeSet_cycleGraph {n : ℕ} (hn3 : 3 ≤ n) :
    (cycleGraph n).edgeSet.ncard = n := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hsum : 2 * #(cycleGraph (m + 3)).edgeFinset = 2 * (m + 3) := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    simp [SimpleGraph.cycleGraph_degree_three_le]
    ring
  have hcard : #(cycleGraph (m + 3)).edgeFinset = m + 3 := by omega
  rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset, hcard]

/-- The wheel graph `wheelGraph n` (`3 ≤ n`) has `2 * n` edges. -/
theorem ncard_edgeSet_wheelGraph {n : ℕ} (hn3 : 3 ≤ n) :
    (wheelGraph n).edgeSet.ncard = 2 * n := by
  rw [iso_ncard_edgeSet (wheelGraphIsoCycleJoinTop n), ncard_edgeSet_join_top_fin_one,
    ncard_edgeSet_cycleGraph hn3, Fintype.card_fin]
  ring

end WheelGraph

/-! ### 4. Hajós Join -/

section HajosJoin

/-- Vertex type of the Hajós join of graphs on `V₁` and `V₂`, identifying `u₂ : V₂` with
`Sum.inl u₁`. -/
abbrev HajosVertex (V₁ : Type*) {V₂ : Type*} (u₂ : V₂) : Type _ :=
  V₁ ⊕ {y : V₂ // y ≠ u₂}

/-- The **Hajós join** of `G₁` and `G₂` along edges `u₁v₁` and `u₂v₂`: delete `u₁v₁` and `u₂v₂`,
identify `u₁` with `u₂`, and join `v₁` to `v₂`. -/
def hajosJoin {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u₁ v₁ : V₁) (u₂ v₂ : V₂) : SimpleGraph (HajosVertex V₁ u₂) where
  Adj x y := match x, y with
    | .inl a, .inl b => G₁.Adj a b ∧ s(a, b) ≠ s(u₁, v₁)
    | .inr a, .inr b => G₂.Adj a.1 b.1
    | .inl a, .inr b => (a = u₁ ∧ G₂.Adj u₂ b.1 ∧ b.1 ≠ v₂) ∨ (a = v₁ ∧ b.1 = v₂)
    | .inr a, .inl b => (b = u₁ ∧ G₂.Adj u₂ a.1 ∧ a.1 ≠ v₂) ∨ (b = v₁ ∧ a.1 = v₂)
  symm := ⟨by
    rintro (a | a) (b | b) h
    · exact ⟨h.1.symm, fun heq ↦ h.2 (Sym2.eq_swap.trans heq)⟩
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (a | a) h
    · exact G₁.loopless.irrefl a h.1
    · exact G₂.loopless.irrefl a.1 h⟩

/-- Definitional expansion of adjacency in `hajosJoin`. -/
lemma hajosJoin_def {V₁ V₂ : Type*} (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂)
    (u₁ v₁ : V₁) (u₂ v₂ : V₂) :
    (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂).Adj = fun x y ↦ match x, y with
      | .inl a, .inl b => G₁.Adj a b ∧ s(a, b) ≠ s(u₁, v₁)
      | .inr a, .inr b => G₂.Adj a.1 b.1
      | .inl a, .inr b => (a = u₁ ∧ G₂.Adj u₂ b.1 ∧ b.1 ≠ v₂) ∨ (a = v₁ ∧ b.1 = v₂)
      | .inr a, .inl b => (b = u₁ ∧ G₂.Adj u₂ a.1 ∧ a.1 ≠ v₂) ∨ (b = v₁ ∧ a.1 = v₂) := rfl

@[simp, grind =]
theorem hajosJoin_adj_inl_inl {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {u₁ v₁ : V₁} {u₂ v₂ : V₂} {a b : V₁} :
    (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂).Adj (.inl a) (.inl b) ↔ G₁.Adj a b ∧ s(a, b) ≠ s(u₁, v₁) :=
  Iff.rfl

@[simp, grind =]
theorem hajosJoin_adj_inr_inr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {u₁ v₁ : V₁} {u₂ v₂ : V₂} {a b : {y : V₂ // y ≠ u₂}} :
    (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂).Adj (.inr a) (.inr b) ↔ G₂.Adj a.1 b.1 :=
  Iff.rfl

@[simp, grind =]
theorem hajosJoin_adj_inl_inr {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {u₁ v₁ : V₁} {u₂ v₂ : V₂} {a : V₁} {b : {y : V₂ // y ≠ u₂}} :
    (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂).Adj (.inl a) (.inr b) ↔
      (a = u₁ ∧ G₂.Adj u₂ b.1 ∧ b.1 ≠ v₂) ∨ (a = v₁ ∧ b.1 = v₂) :=
  Iff.rfl

@[simp, grind =]
theorem hajosJoin_adj_inr_inl {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {u₁ v₁ : V₁} {u₂ v₂ : V₂} {a : {y : V₂ // y ≠ u₂}} {b : V₁} :
    (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂).Adj (.inr a) (.inl b) ↔
      (b = u₁ ∧ G₂.Adj u₂ a.1 ∧ a.1 ≠ v₂) ∨ (b = v₁ ∧ a.1 = v₂) :=
  Iff.rfl

private lemma isChromaticCritical_exists_two_ne_adj {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (hk : 3 ≤ k) (hG : G.IsChromaticCritical k) (x : V) :
    ∃ y z : V, y ≠ z ∧ G.Adj x y ∧ G.Adj x z := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hm2 : 2 ≤ m := by omega
  obtain ⟨hnc, hvc, hec⟩ := isChromaticCritical_succ_iff_vc_ec.mp hG
  by_contra hno
  push Not at hno
  by_cases hex : ∃ y : V, G.Adj x y
  · obtain ⟨y, hxy⟩ := hex
    have huniq : ∀ z : V, G.Adj x z → z = y := fun z hxz ↦ by
      by_contra hne
      exact hno z y hne hxz hxy
    obtain ⟨C⟩ := hec s(x, y) (G.mem_edgeSet.mpr hxy)
    let cZero : Fin m := ⟨0, by omega⟩
    let cOne : Fin m := ⟨1, by omega⟩
    have hc0 : ∃ c₀ : Fin m, c₀ ≠ C y := by
      by_cases hy0 : C y = cZero
      · refine ⟨cOne, fun heq ↦ ?_⟩
        have hv := congrArg Fin.val (heq.trans hy0)
        simp [cZero, cOne] at hv
      · exact ⟨cZero, Ne.symm hy0⟩
    obtain ⟨c₀, hc₀⟩ := hc0
    apply hnc
    refine ⟨Coloring.mk (fun z ↦ if z = x then c₀ else C z) ?_⟩
    intro a b hab
    split_ifs with ha hb hb
    · exact absurd (ha.trans hb.symm) (G.ne_of_adj hab)
    · subst ha
      rw [huniq b hab]
      exact hc₀
    · subst hb
      rw [huniq a hab.symm]
      exact hc₀.symm
    · have hne : s(a, b) ≠ s(x, y) := by
        intro heq
        have hmem : x ∈ s(a, b) := heq.symm ▸ Sym2.mem_mk_left x y
        rcases Sym2.mem_iff.mp hmem with rfl | rfl
        · exact ha rfl
        · exact hb rfl
      exact C.valid (deleteEdges_adj.mpr ⟨hab, hne⟩)
  · push Not at hex
    obtain ⟨C⟩ := hvc x
    apply hnc
    refine ⟨Coloring.mk (fun z ↦ if hz : z = x then ⟨0, by omega⟩ else C ⟨z, hz⟩) ?_⟩
    intro a b hab
    split_ifs with ha hb hb
    · exact absurd (ha.trans hb.symm) (G.ne_of_adj hab)
    · subst ha
      exact absurd hab (hex b)
    · subst hb
      exact absurd hab.symm (hex a)
    · exact C.valid (induce_adj.mpr hab)

private lemma hajosJoin_forall_exists_adj {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {k : ℕ} (hk : 3 ≤ k) (hG₁ : G₁.IsChromaticCritical k)
    (hG₂ : G₂.IsChromaticCritical k) (u₁ v₁ : V₁) (u₂ v₂ : V₂) (x : HajosVertex V₁ u₂) :
    ∃ y : HajosVertex V₁ u₂, (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂).Adj x y := by
  rcases x with a | ⟨a, ha⟩
  · obtain ⟨b₁, b₂, hbne, h1, h2⟩ := isChromaticCritical_exists_two_ne_adj hk hG₁ a
    by_cases he1 : s(a, b₁) = s(u₁, v₁)
    · have he2 : s(a, b₂) ≠ s(u₁, v₁) := by
        intro h
        apply hbne
        rcases Sym2.eq_iff.mp he1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          rcases Sym2.eq_iff.mp h with ⟨hu, rfl⟩ | ⟨hu, rfl⟩
        · rfl
        · exact hu.symm
        · exact hu.symm
        · rfl
      exact ⟨.inl b₂, hajosJoin_adj_inl_inl.mpr ⟨h2, he2⟩⟩
    · exact ⟨.inl b₁, hajosJoin_adj_inl_inl.mpr ⟨h1, he1⟩⟩
  · obtain ⟨b₁, b₂, hbne, h1, h2⟩ := isChromaticCritical_exists_two_ne_adj hk hG₂ a
    by_cases hb1 : b₁ = u₂
    · have hb2 : b₂ ≠ u₂ := fun h ↦ hbne (hb1.trans h.symm)
      exact ⟨.inr ⟨b₂, hb2⟩, hajosJoin_adj_inr_inr.mpr h2⟩
    · exact ⟨.inr ⟨b₁, hb1⟩, hajosJoin_adj_inr_inr.mpr h1⟩

private lemma hajosJoin_not_colorable {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {m : ℕ} (hnc₁ : ¬ G₁.Colorable m) (hnc₂ : ¬ G₂.Colorable m)
    {u₁ v₁ : V₁} {u₂ v₂ : V₂} (h₂ : G₂.Adj u₂ v₂) :
    ¬ (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂).Colorable m := by
  classical
  rintro ⟨C⟩
  have hv₂ : v₂ ≠ u₂ := (G₂.ne_of_adj h₂).symm
  have hvv : C (.inl v₁) ≠ C (.inr ⟨v₂, hv₂⟩) :=
    C.valid (hajosJoin_adj_inl_inr.mpr (Or.inr ⟨rfl, rfl⟩))
  by_cases huv₁ : C (.inl u₁) = C (.inl v₁)
  · have huv₂ : C (.inl u₁) ≠ C (.inr ⟨v₂, hv₂⟩) := huv₁ ▸ hvv
    apply hnc₂
    refine ⟨Coloring.mk
      (fun y ↦ if hy : y = u₂ then C (.inl u₁) else C (.inr ⟨y, hy⟩)) ?_⟩
    intro a b hab
    split_ifs with ha hb hb
    · exact absurd (ha.trans hb.symm) (G₂.ne_of_adj hab)
    · subst ha
      by_cases hbv : b = v₂
      · subst hbv
        exact huv₂
      · exact C.valid (hajosJoin_adj_inl_inr.mpr (Or.inl ⟨rfl, hab, hbv⟩))
    · subst hb
      by_cases hav : a = v₂
      · subst hav
        exact huv₂.symm
      · exact C.valid (hajosJoin_adj_inr_inl.mpr (Or.inl ⟨rfl, hab.symm, hav⟩))
    · exact C.valid (hajosJoin_adj_inr_inr.mpr hab)
  · apply hnc₁
    refine ⟨Coloring.mk (fun a ↦ C (.inl a)) ?_⟩
    intro a b hab
    by_cases he : s(a, b) = s(u₁, v₁)
    · rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv₁
      · exact Ne.symm huv₁
    · exact C.valid (hajosJoin_adj_inl_inl.mpr ⟨hab, he⟩)

private lemma hajosJoin_colorable_deleteEdges_inl_inl {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {m : ℕ} (hnc₂ : ¬ G₂.Colorable m)
    {u₁ v₁ : V₁} {u₂ v₂ : V₂} (h₁ : G₁.Adj u₁ v₁)
    (hc₂ : (G₂.deleteEdges {s(u₂, v₂)}).Colorable m)
    {a b : V₁} (hne_uv : s(a, b) ≠ s(u₁, v₁))
    (hc₁ : (G₁.deleteEdges {s(a, b)}).Colorable m) :
    ((hajosJoin G₁ G₂ u₁ v₁ u₂ v₂).deleteEdges {s(.inl a, .inl b)}).Colorable m := by
  obtain ⟨c₁⟩ := hc₁
  obtain ⟨c₂⟩ := hc₂
  have hc₁_ne : c₁ u₁ ≠ c₁ v₁ :=
    c₁.valid (deleteEdges_adj.mpr ⟨h₁, hne_uv.symm⟩)
  have hc₂_eq : c₂ u₂ = c₂ v₂ := color_eq_of_colorable_deleteEdges hnc₂ c₂
  let σ : Equiv.Perm (Fin m) := Equiv.swap (c₂ u₂) (c₁ u₁)
  have hσ : σ (c₂ u₂) = c₁ u₁ := Equiv.swap_apply_left _ _
  let f : HajosVertex V₁ u₂ → Fin m
    | .inl z => c₁ z
    | .inr z => σ (c₂ z.1)
  refine ⟨Coloring.mk f ?_⟩
  intro p q hpq
  obtain ⟨hadj, hnmem⟩ := deleteEdges_adj.mp hpq
  have hne_e : s(p, q) ≠ s(.inl a, .inl b) := hnmem
  rcases p with x | x <;> rcases q with y | y
  · obtain ⟨hxy, _⟩ := hajosJoin_adj_inl_inl.mp hadj
    have hxy_ab : s(x, y) ≠ s(a, b) := by
      intro h
      apply hne_e
      change Sym2.map Sum.inl s(x, y) = Sym2.map Sum.inl s(a, b)
      rw [h]
    exact c₁.valid (deleteEdges_adj.mpr ⟨hxy, hxy_ab⟩)
  · rcases hajosJoin_adj_inl_inr.mp hadj with ⟨hx, hux, hyv⟩ | ⟨hx, hyv⟩
    · have hne2 : s(u₂, y.1) ≠ s(u₂, v₂) := by
        intro h
        apply hyv
        rcases Sym2.eq_iff.mp h with ⟨_, hy_eq⟩ | ⟨_, hyu⟩
        · exact hy_eq
        · exact absurd hyu y.2
      change c₁ x ≠ σ (c₂ y.1)
      rw [hx, ← hσ]
      exact σ.injective.ne (c₂.valid (deleteEdges_adj.mpr ⟨hux, hne2⟩))
    · change c₁ x ≠ σ (c₂ y.1)
      rw [hx, hyv, ← hc₂_eq, hσ]
      exact Ne.symm hc₁_ne
  · rcases hajosJoin_adj_inr_inl.mp hadj with ⟨hy, hux, hxv⟩ | ⟨hy, hxv⟩
    · have hne2 : s(u₂, x.1) ≠ s(u₂, v₂) := by
        intro h
        apply hxv
        rcases Sym2.eq_iff.mp h with ⟨_, hx_eq⟩ | ⟨_, hxu⟩
        · exact hx_eq
        · exact absurd hxu x.2
      change σ (c₂ x.1) ≠ c₁ y
      rw [hy, ← hσ]
      exact (σ.injective.ne (c₂.valid (deleteEdges_adj.mpr ⟨hux, hne2⟩))).symm
    · change σ (c₂ x.1) ≠ c₁ y
      rw [hy, hxv, ← hc₂_eq, hσ]
      exact hc₁_ne
  · have hxy : G₂.Adj x.1 y.1 := hajosJoin_adj_inr_inr.mp hadj
    have hne2 : s(x.1, y.1) ≠ s(u₂, v₂) := by
      intro h
      have hmem : u₂ ∈ s(x.1, y.1) := h.symm ▸ Sym2.mem_mk_left u₂ v₂
      rcases Sym2.mem_iff.mp hmem with hxu | hyu
      · exact x.2 hxu.symm
      · exact y.2 hyu.symm
    exact σ.injective.ne (c₂.valid (deleteEdges_adj.mpr ⟨hxy, hne2⟩))

private lemma hajosJoin_colorable_deleteEdges_right {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} {m : ℕ} (hnc₁ : ¬ G₁.Colorable m)
    {u₁ v₁ : V₁} {u₂ v₂ : V₂} (h₂ : G₂.Adj u₂ v₂)
    (hc₁ : (G₁.deleteEdges {s(u₁, v₁)}).Colorable m)
    {e' : Sym2 (HajosVertex V₁ u₂)} {e₂ : Sym2 V₂}
    (hc₂ : (G₂.deleteEdges {e₂}).Colorable m)
    (h_inr : ∀ z₁ z₂ : {y : V₂ // y ≠ u₂}, G₂.Adj z₁.1 z₂.1 →
      s(.inr z₁, .inr z₂) ≠ e' → s(z₁.1, z₂.1) ≠ e₂)
    (h_inl_inr : ∀ z : {y : V₂ // y ≠ u₂}, G₂.Adj u₂ z.1 → z.1 ≠ v₂ →
      s(.inl u₁, .inr z) ≠ e' → s(u₂, z.1) ≠ e₂)
    (h_v : s(.inl v₁, .inr ⟨v₂, (G₂.ne_of_adj h₂).symm⟩) ≠ e' → s(u₂, v₂) ≠ e₂) :
    ((hajosJoin G₁ G₂ u₁ v₁ u₂ v₂).deleteEdges {e'}).Colorable m := by
  obtain ⟨c₁⟩ := hc₁
  obtain ⟨c₂⟩ := hc₂
  have hc₁_eq : c₁ u₁ = c₁ v₁ := color_eq_of_colorable_deleteEdges hnc₁ c₁
  let σ : Equiv.Perm (Fin m) := Equiv.swap (c₂ u₂) (c₁ u₁)
  have hσ : σ (c₂ u₂) = c₁ u₁ := Equiv.swap_apply_left _ _
  let f : HajosVertex V₁ u₂ → Fin m
    | .inl z => c₁ z
    | .inr z => σ (c₂ z.1)
  refine ⟨Coloring.mk f ?_⟩
  intro p q hpq
  obtain ⟨hadj, hnmem⟩ := deleteEdges_adj.mp hpq
  have hne_e' : s(p, q) ≠ e' := hnmem
  rcases p with x | x <;> rcases q with y | y
  · obtain ⟨hxy, hxy_uv⟩ := hajosJoin_adj_inl_inl.mp hadj
    exact c₁.valid (deleteEdges_adj.mpr ⟨hxy, hxy_uv⟩)
  · rcases hajosJoin_adj_inl_inr.mp hadj with ⟨hx, hux, hyv⟩ | ⟨hx, hyv⟩
    · have hne2 : s(u₂, y.1) ≠ e₂ := h_inl_inr y hux hyv (hx ▸ hne_e')
      change c₁ x ≠ σ (c₂ y.1)
      rw [hx, ← hσ]
      exact σ.injective.ne (c₂.valid (deleteEdges_adj.mpr ⟨hux, hne2⟩))
    · have hy_eq : y = ⟨v₂, (G₂.ne_of_adj h₂).symm⟩ := Subtype.ext hyv
      have hne2 : s(u₂, v₂) ≠ e₂ := h_v (hx ▸ hy_eq ▸ hne_e')
      change c₁ x ≠ σ (c₂ y.1)
      rw [hx, hyv, ← hc₁_eq, ← hσ]
      exact σ.injective.ne (c₂.valid (deleteEdges_adj.mpr ⟨h₂, hne2⟩))
  · rcases hajosJoin_adj_inr_inl.mp hadj with ⟨hy, hux, hxv⟩ | ⟨hy, hxv⟩
    · have hne2 : s(u₂, x.1) ≠ e₂ :=
        h_inl_inr x hux hxv (fun h ↦ hne_e' (Sym2.eq_swap.trans (hy ▸ h)))
      change σ (c₂ x.1) ≠ c₁ y
      rw [hy, ← hσ]
      exact (σ.injective.ne (c₂.valid (deleteEdges_adj.mpr ⟨hux, hne2⟩))).symm
    · have hx_eq : x = ⟨v₂, (G₂.ne_of_adj h₂).symm⟩ := Subtype.ext hxv
      have hne2 : s(u₂, v₂) ≠ e₂ := h_v (fun h ↦ hne_e' (Sym2.eq_swap.trans (hy ▸ hx_eq ▸ h)))
      change σ (c₂ x.1) ≠ c₁ y
      rw [hy, hxv, ← hc₁_eq, ← hσ]
      exact (σ.injective.ne (c₂.valid (deleteEdges_adj.mpr ⟨h₂, hne2⟩))).symm
  · have hxy : G₂.Adj x.1 y.1 := hajosJoin_adj_inr_inr.mp hadj
    have hne2 : s(x.1, y.1) ≠ e₂ := h_inr x y hxy hne_e'
    exact σ.injective.ne (c₂.valid (deleteEdges_adj.mpr ⟨hxy, hne2⟩))

/-- For `k ≥ 3`, the Hajós join of two `k`-chromatic-critical graphs along adjacent pairs
`(u₁, v₁)` and `(u₂, v₂)` is `k`-chromatic-critical. -/
theorem isChromaticCritical_hajosJoin {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {k : ℕ} {u₁ v₁ : V₁} {u₂ v₂ : V₂} (hk : 3 ≤ k) (hG₁ : G₁.IsChromaticCritical k)
    (hG₂ : G₂.IsChromaticCritical k) (h₁ : G₁.Adj u₁ v₁) (h₂ : G₂.Adj u₂ v₂) :
    (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂).IsChromaticCritical k := by
  let H := hajosJoin G₁ G₂ u₁ v₁ u₂ v₂
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  obtain ⟨hnc₁, _, hec₁⟩ := isChromaticCritical_succ_iff_vc_ec.mp hG₁
  obtain ⟨hnc₂, _, hec₂⟩ := isChromaticCritical_succ_iff_vc_ec.mp hG₂
  have hc₁_uv : (G₁.deleteEdges {s(u₁, v₁)}).Colorable m :=
    hec₁ s(u₁, v₁) (G₁.mem_edgeSet.mpr h₁)
  have hc₂_uv : (G₂.deleteEdges {s(u₂, v₂)}).Colorable m :=
    hec₂ s(u₂, v₂) (G₂.mem_edgeSet.mpr h₂)
  have hec : H.IsEdgeChromaticCritical (m + 1) := by
    refine isEdgeChromaticCritical_succ_iff_colorable.mpr
      ⟨hajosJoin_not_colorable hnc₁ hnc₂ h₂, fun e he ↦ ?_⟩
    induction e using Sym2.ind with
    | _ x y =>
      have hadj : H.Adj x y := H.mem_edgeSet.mp he
      have step_inl_inr : ∀ (a : V₁) (b : {y : V₂ // y ≠ u₂}),
          H.Adj (.inl a) (.inr b) →
          (H.deleteEdges {s(.inl a, .inr b)}).Colorable m := by
        intro a b hab
        rcases hajosJoin_adj_inl_inr.mp hab with ⟨ha, hub, hbv⟩ | ⟨ha, hbv⟩
        · refine hajosJoin_colorable_deleteEdges_right hnc₁ h₂ hc₁_uv
            (hec₂ s(u₂, b.1) (G₂.mem_edgeSet.mpr hub)) ?_ ?_ ?_
          · intro z₁ z₂ _ _ h
            have hmem : u₂ ∈ s(z₁.1, z₂.1) := h.symm ▸ Sym2.mem_mk_left u₂ b.1
            rcases Sym2.mem_iff.mp hmem with hzu | hzu
            · exact z₁.2 hzu.symm
            · exact z₂.2 hzu.symm
          · intro z _ _ hne h
            apply hne
            rw [ha]
            rcases Sym2.eq_iff.mp h with ⟨_, hzb⟩ | ⟨_, hzu⟩
            · rw [Subtype.ext hzb]
            · exact absurd hzu z.2
          · intro _ h
            apply hbv
            rcases Sym2.eq_iff.mp h with ⟨_, hvb⟩ | ⟨hub, _⟩
            · exact hvb.symm
            · exact absurd hub.symm b.2
        · have hb_eq : b = ⟨v₂, (G₂.ne_of_adj h₂).symm⟩ := Subtype.ext hbv
          refine hajosJoin_colorable_deleteEdges_right hnc₁ h₂ hc₁_uv hc₂_uv ?_ ?_ ?_
          · intro z₁ z₂ _ _ h
            have hmem : u₂ ∈ s(z₁.1, z₂.1) := h.symm ▸ Sym2.mem_mk_left u₂ v₂
            rcases Sym2.mem_iff.mp hmem with hzu | hzu
            · exact z₁.2 hzu.symm
            · exact z₂.2 hzu.symm
          · intro z _ hzv _ h
            apply hzv
            rcases Sym2.eq_iff.mp h with ⟨_, hzv'⟩ | ⟨_, hzu⟩
            · exact hzv'
            · exact absurd hzu z.2
          · intro hne
            exact absurd (by rw [ha, hb_eq]) hne
      rcases x with a | a <;> rcases y with b | b
      · obtain ⟨hab, hne_uv⟩ := hajosJoin_adj_inl_inl.mp hadj
        exact hajosJoin_colorable_deleteEdges_inl_inl hnc₂ h₁ hc₂_uv hne_uv
          (hec₁ s(a, b) (G₁.mem_edgeSet.mpr hab))
      · exact step_inl_inr a b hadj
      · rw [Sym2.eq_swap]
        exact step_inl_inr b a hadj.symm
      · have hab : G₂.Adj a.1 b.1 := hajosJoin_adj_inr_inr.mp hadj
        refine hajosJoin_colorable_deleteEdges_right hnc₁ h₂ hc₁_uv
          (hec₂ s(a.1, b.1) (G₂.mem_edgeSet.mpr hab)) ?_ ?_ ?_
        · intro z₁ z₂ _ hne h
          apply hne
          rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [Subtype.ext h1, Subtype.ext h2]
          · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
        · intro z _ _ _ h
          have hmem : u₂ ∈ s(a.1, b.1) := h ▸ Sym2.mem_mk_left u₂ z.1
          rcases Sym2.mem_iff.mp hmem with hau | hbu
          · exact a.2 hau.symm
          · exact b.2 hbu.symm
        · intro _ h
          have hmem : u₂ ∈ s(a.1, b.1) := h ▸ Sym2.mem_mk_left u₂ v₂
          rcases Sym2.mem_iff.mp hmem with hau | hbu
          · exact a.2 hau.symm
          · exact b.2 hbu.symm
  exact isChromaticCritical_iff_isVertexCritical_and_isEdgeChromaticCritical.mpr
    ⟨hec.isVertexCritical_of_forall_exists_adj
      (hajosJoin_forall_exists_adj hk hG₁ hG₂ u₁ v₁ u₂ v₂), hec⟩

private def hajosEdgeMapFun {V₁ V₂ : Type*} (u₂ : V₂) :
    HajosVertex V₁ u₂ → HajosVertex V₁ u₂ → Sym2 V₁ ⊕ Sym2 V₂
  | .inl a, .inl b => .inl s(a, b)
  | .inr a, .inr b => .inr s(a.1, b.1)
  | .inl _, .inr b => .inr s(u₂, b.1)
  | .inr a, .inl _ => .inr s(u₂, a.1)

private lemma hajosEdgeMapFun_symm {V₁ V₂ : Type*} (u₂ : V₂)
    (x y : HajosVertex V₁ u₂) :
    hajosEdgeMapFun u₂ x y = hajosEdgeMapFun u₂ y x := by
  rcases x with a | a <;> rcases y with b | b
  · simp [hajosEdgeMapFun, Sym2.eq_swap]
  · rfl
  · rfl
  · simp [hajosEdgeMapFun, Sym2.eq_swap]

private def hajosEdgeMap {V₁ V₂ : Type*} (u₂ : V₂) :
    Sym2 (HajosVertex V₁ u₂) → Sym2 V₁ ⊕ Sym2 V₂ :=
  Sym2.lift ⟨hajosEdgeMapFun u₂, hajosEdgeMapFun_symm u₂⟩

private lemma hajosEdgeMap_mk {V₁ V₂ : Type*} (u₂ : V₂) (x y : HajosVertex V₁ u₂) :
    hajosEdgeMap u₂ s(x, y) = hajosEdgeMapFun u₂ x y := rfl

/-- The Hajós join of finite graphs `G₁` and `G₂` along edges `u₁v₁` and `u₂v₂` has exactly
`G₁.edgeSet.ncard + G₂.edgeSet.ncard - 1` edges. -/
theorem ncard_edgeSet_hajosJoin {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {u₁ v₁ : V₁} {u₂ v₂ : V₂}
    (h₁ : G₁.Adj u₁ v₁) (h₂ : G₂.Adj u₂ v₂) :
    (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂).edgeSet.ncard =
      G₁.edgeSet.ncard + G₂.edgeSet.ncard - 1 := by
  let H := hajosJoin G₁ G₂ u₁ v₁ u₂ v₂
  have hv₂ : v₂ ≠ u₂ := (G₂.ne_of_adj h₂).symm
  let e₀ : Sym2 (HajosVertex V₁ u₂) := s(.inl v₁, .inr ⟨v₂, hv₂⟩)
  have he₀ : e₀ ∈ H.edgeSet := H.mem_edgeSet.mpr (hajosJoin_adj_inl_inr.mpr (Or.inr ⟨rfl, rfl⟩))
  let S : Set (Sym2 (HajosVertex V₁ u₂)) := H.edgeSet \ {e₀}
  let E₁' : Set (Sym2 V₁) := G₁.edgeSet \ {s(u₁, v₁)}
  let E₂' : Set (Sym2 V₂) := G₂.edgeSet \ {s(u₂, v₂)}
  let T : Set (Sym2 V₁ ⊕ Sym2 V₂) := Sum.inl '' E₁' ∪ Sum.inr '' E₂'
  have hbij : Set.BijOn (hajosEdgeMap u₂) S T := by
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      induction e using Sym2.ind with
      | _ x y =>
        obtain ⟨hadj_mem, hne0⟩ := he
        have hadj : H.Adj x y := H.mem_edgeSet.mp hadj_mem
        rcases x with a | a <;> rcases y with b | b
        · obtain ⟨hab, hne_uv⟩ := hajosJoin_adj_inl_inl.mp hadj
          exact Or.inl ⟨s(a, b), ⟨G₁.mem_edgeSet.mpr hab, hne_uv⟩, rfl⟩
        · rcases hajosJoin_adj_inl_inr.mp hadj with ⟨_, hub, hbv⟩ | ⟨ha, hbv⟩
          · refine Or.inr ⟨s(u₂, b.1), ⟨G₂.mem_edgeSet.mpr hub, fun h ↦ hbv ?_⟩, rfl⟩
            rcases Sym2.eq_iff.mp h with ⟨_, hbv'⟩ | ⟨_, hbu⟩
            · exact hbv'
            · exact absurd hbu b.2
          · have h_eq : b = ⟨v₂, hv₂⟩ := Subtype.ext hbv
            exact absurd (by rw [ha, h_eq]; exact Set.mem_singleton _) hne0
        · rcases hajosJoin_adj_inr_inl.mp hadj with ⟨_, hua, hav⟩ | ⟨hb, hav⟩
          · refine Or.inr ⟨s(u₂, a.1), ⟨G₂.mem_edgeSet.mpr hua, fun h ↦ hav ?_⟩, rfl⟩
            rcases Sym2.eq_iff.mp h with ⟨_, hav'⟩ | ⟨_, hau⟩
            · exact hav'
            · exact absurd hau a.2
          · have h_eq : a = ⟨v₂, hv₂⟩ := Subtype.ext hav
            exact absurd (by rw [hb, h_eq, Sym2.eq_swap]; exact Set.mem_singleton _) hne0
        · have hab : G₂.Adj a.1 b.1 := hajosJoin_adj_inr_inr.mp hadj
          refine Or.inr ⟨s(a.1, b.1), ⟨G₂.mem_edgeSet.mpr hab, fun h ↦ ?_⟩, rfl⟩
          have hmem : u₂ ∈ s(a.1, b.1) := h.symm ▸ Sym2.mem_mk_left u₂ v₂
          rcases Sym2.mem_iff.mp hmem with hau | hbu
          · exact a.2 hau.symm
          · exact b.2 hbu.symm
    · intro e₁ he₁ e₂ he₂ heq
      induction e₁ using Sym2.ind with
      | _ x₁ y₁ =>
        induction e₂ using Sym2.ind with
        | _ x₂ y₂ =>
          have h1 : H.Adj x₁ y₁ := H.mem_edgeSet.mp he₁.1
          have h2 : H.Adj x₂ y₂ := H.mem_edgeSet.mp he₂.1
          have hn1 : s(x₁, y₁) ≠ e₀ := he₁.2
          have hn2 : s(x₂, y₂) ≠ e₀ := he₂.2
          rcases x₁ with a₁ | a₁ <;> rcases y₁ with b₁ | b₁ <;>
            rcases x₂ with a₂ | a₂ <;> rcases y₂ with b₂ | b₂
          · simp only [hajosEdgeMap_mk, hajosEdgeMapFun, Sum.inl.injEq] at heq
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · rfl
            · exact Sym2.eq_swap
          · simp [hajosEdgeMap_mk, hajosEdgeMapFun] at heq
          · simp [hajosEdgeMap_mk, hajosEdgeMapFun] at heq
          · simp [hajosEdgeMap_mk, hajosEdgeMapFun] at heq
          · simp [hajosEdgeMap_mk, hajosEdgeMapFun] at heq
          · rcases hajosJoin_adj_inl_inr.mp h1 with ⟨ha₁, _, _⟩ | ⟨ha₁, hb₁⟩
            · rcases hajosJoin_adj_inl_inr.mp h2 with ⟨ha₂, _, _⟩ | ⟨ha₂, hb₂⟩
              · simp only [hajosEdgeMap_mk, hajosEdgeMapFun, Sum.inr.injEq] at heq
                rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
                · rw [ha₁, ha₂, Subtype.ext h]
                · exact absurd h.symm b₂.2
              · have h_eq : b₂ = ⟨v₂, hv₂⟩ := Subtype.ext hb₂
                exact absurd (by rw [ha₂, h_eq] : s(.inl a₂, .inr b₂) = e₀) hn2
            · have h_eq : b₁ = ⟨v₂, hv₂⟩ := Subtype.ext hb₁
              exact absurd (by rw [ha₁, h_eq] : s(.inl a₁, .inr b₁) = e₀) hn1
          · rcases hajosJoin_adj_inl_inr.mp h1 with ⟨ha₁, _, _⟩ | ⟨ha₁, hb₁⟩
            · rcases hajosJoin_adj_inr_inl.mp h2 with ⟨hb₂, _, _⟩ | ⟨hb₂, ha₂⟩
              · simp only [hajosEdgeMap_mk, hajosEdgeMapFun, Sum.inr.injEq] at heq
                rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
                · rw [ha₁, hb₂, Subtype.ext h, Sym2.eq_swap]
                · exact absurd h.symm a₂.2
              · have h_eq : a₂ = ⟨v₂, hv₂⟩ := Subtype.ext ha₂
                exact absurd (by rw [hb₂, h_eq, Sym2.eq_swap] : s(.inr a₂, .inl b₂) = e₀) hn2
            · have h_eq : b₁ = ⟨v₂, hv₂⟩ := Subtype.ext hb₁
              exact absurd (by rw [ha₁, h_eq] : s(.inl a₁, .inr b₁) = e₀) hn1
          · simp only [hajosEdgeMap_mk, hajosEdgeMapFun, Sum.inr.injEq] at heq
            have hmem : u₂ ∈ s(a₂.1, b₂.1) := heq ▸ Sym2.mem_mk_left u₂ b₁.1
            rcases Sym2.mem_iff.mp hmem with h | h
            · exact absurd h.symm a₂.2
            · exact absurd h.symm b₂.2
          · simp [hajosEdgeMap_mk, hajosEdgeMapFun] at heq
          · rcases hajosJoin_adj_inr_inl.mp h1 with ⟨hb₁, _, _⟩ | ⟨hb₁, ha₁⟩
            · rcases hajosJoin_adj_inl_inr.mp h2 with ⟨ha₂, _, _⟩ | ⟨ha₂, hb₂⟩
              · simp only [hajosEdgeMap_mk, hajosEdgeMapFun, Sum.inr.injEq] at heq
                rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
                · rw [hb₁, ha₂, Subtype.ext h, Sym2.eq_swap]
                · exact absurd h.symm b₂.2
              · have h_eq : b₂ = ⟨v₂, hv₂⟩ := Subtype.ext hb₂
                exact absurd (by rw [ha₂, h_eq] : s(.inl a₂, .inr b₂) = e₀) hn2
            · have h_eq : a₁ = ⟨v₂, hv₂⟩ := Subtype.ext ha₁
              exact absurd (by rw [hb₁, h_eq, Sym2.eq_swap] : s(.inr a₁, .inl b₁) = e₀) hn1
          · rcases hajosJoin_adj_inr_inl.mp h1 with ⟨hb₁, _, _⟩ | ⟨hb₁, ha₁⟩
            · rcases hajosJoin_adj_inr_inl.mp h2 with ⟨hb₂, _, _⟩ | ⟨hb₂, ha₂⟩
              · simp only [hajosEdgeMap_mk, hajosEdgeMapFun, Sum.inr.injEq] at heq
                rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨h, _⟩
                · rw [hb₁, hb₂, Subtype.ext h]
                · exact absurd h.symm a₂.2
              · have h_eq : a₂ = ⟨v₂, hv₂⟩ := Subtype.ext ha₂
                exact absurd (by rw [hb₂, h_eq, Sym2.eq_swap] : s(.inr a₂, .inl b₂) = e₀) hn2
            · have h_eq : a₁ = ⟨v₂, hv₂⟩ := Subtype.ext ha₁
              exact absurd (by rw [hb₁, h_eq, Sym2.eq_swap] : s(.inr a₁, .inl b₁) = e₀) hn1
          · simp only [hajosEdgeMap_mk, hajosEdgeMapFun, Sum.inr.injEq] at heq
            have hmem : u₂ ∈ s(a₂.1, b₂.1) := heq ▸ Sym2.mem_mk_left u₂ a₁.1
            rcases Sym2.mem_iff.mp hmem with h | h
            · exact absurd h.symm a₂.2
            · exact absurd h.symm b₂.2
          · simp [hajosEdgeMap_mk, hajosEdgeMapFun] at heq
          · simp only [hajosEdgeMap_mk, hajosEdgeMapFun, Sum.inr.injEq] at heq
            have hmem : u₂ ∈ s(a₁.1, b₁.1) := heq.symm ▸ Sym2.mem_mk_left u₂ b₂.1
            rcases Sym2.mem_iff.mp hmem with h | h
            · exact absurd h.symm a₁.2
            · exact absurd h.symm b₁.2
          · simp only [hajosEdgeMap_mk, hajosEdgeMapFun, Sum.inr.injEq] at heq
            have hmem : u₂ ∈ s(a₁.1, b₁.1) := heq.symm ▸ Sym2.mem_mk_left u₂ a₂.1
            rcases Sym2.mem_iff.mp hmem with h | h
            · exact absurd h.symm a₁.2
            · exact absurd h.symm b₁.2
          · simp only [hajosEdgeMap_mk, hajosEdgeMapFun, Sum.inr.injEq] at heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [Subtype.ext h1, Subtype.ext h2]
            · rw [Subtype.ext h1, Subtype.ext h2, Sym2.eq_swap]
    · rintro y (⟨e₁, ⟨he₁_mem, he₁_ne⟩, rfl⟩ | ⟨e₂, ⟨he₂_mem, he₂_ne⟩, rfl⟩)
      · induction e₁ using Sym2.ind with
        | _ a b =>
          refine ⟨s(.inl a, .inl b), ⟨H.mem_edgeSet.mpr (hajosJoin_adj_inl_inl.mpr
            ⟨G₁.mem_edgeSet.mp he₁_mem, he₁_ne⟩), ?_⟩, rfl⟩
          intro h
          have hmem : (Sum.inr ⟨v₂, hv₂⟩ : HajosVertex V₁ u₂) ∈ s(.inl a, .inl b) :=
            h.symm ▸ Sym2.mem_mk_right _ _
          rcases Sym2.mem_iff.mp hmem with ha | hb
          · exact Sum.inl_ne_inr ha.symm
          · exact Sum.inl_ne_inr hb.symm
      · induction e₂ using Sym2.ind with
        | _ a b =>
          have hab : G₂.Adj a b := G₂.mem_edgeSet.mp he₂_mem
          by_cases ha : a = u₂
          · have hbu : b ≠ u₂ := fun h ↦ G₂.ne_of_adj hab (ha.trans h.symm)
            have hub : G₂.Adj u₂ b := ha ▸ hab
            have hbv : b ≠ v₂ := fun h ↦ he₂_ne (by simp [ha, h])
            refine ⟨s(.inl u₁, .inr ⟨b, hbu⟩), ⟨H.mem_edgeSet.mpr
              (hajosJoin_adj_inl_inr.mpr (Or.inl ⟨rfl, hub, hbv⟩)), ?_⟩, ?_⟩
            · intro h
              rcases Sym2.eq_iff.mp h with ⟨huv, _⟩ | ⟨hcontra, _⟩
              · exact G₁.ne_of_adj h₁ (Sum.inl_injective huv)
              · exact Sum.inl_ne_inr hcontra
            · simp [hajosEdgeMap_mk, hajosEdgeMapFun, ha]
          · by_cases hb : b = u₂
            · have hau : a ≠ u₂ := fun h ↦ G₂.ne_of_adj hab (h.trans hb.symm)
              have hua : G₂.Adj u₂ a := hb ▸ hab.symm
              have hav : a ≠ v₂ := fun h ↦ he₂_ne (by simp [hb, h, Sym2.eq_swap])
              refine ⟨s(.inl u₁, .inr ⟨a, hau⟩), ⟨H.mem_edgeSet.mpr
                (hajosJoin_adj_inl_inr.mpr (Or.inl ⟨rfl, hua, hav⟩)), ?_⟩, ?_⟩
              · intro h
                rcases Sym2.eq_iff.mp h with ⟨huv, _⟩ | ⟨hcontra, _⟩
                · exact G₁.ne_of_adj h₁ (Sum.inl_injective huv)
                · exact Sum.inl_ne_inr hcontra
              · simp [hajosEdgeMap_mk, hajosEdgeMapFun, hb, Sym2.eq_swap]
            · refine ⟨s(.inr ⟨a, ha⟩, .inr ⟨b, hb⟩), ⟨H.mem_edgeSet.mpr
                (hajosJoin_adj_inr_inr.mpr hab), ?_⟩, rfl⟩
              intro h
              have hmem : (Sum.inl v₁ : HajosVertex V₁ u₂) ∈
                  s(.inr ⟨a, ha⟩, .inr ⟨b, hb⟩) := h.symm ▸ Sym2.mem_mk_left _ _
              rcases Sym2.mem_iff.mp hmem with h1 | h2
              · exact Sum.inr_ne_inl h1.symm
              · exact Sum.inr_ne_inl h2.symm
  have hS : S.ncard = H.edgeSet.ncard - 1 := by
    rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr he₀) (Set.toFinite _), Set.ncard_singleton]
  have hdisjT : Disjoint (Sum.inl '' E₁') (Sum.inr '' E₂') := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, _, rfl⟩ ⟨_, _, h⟩
    exact Sum.inl_ne_inr h.symm
  have hT : T.ncard = (G₁.edgeSet.ncard - 1) + (G₂.edgeSet.ncard - 1) := by
    rw [Set.ncard_union_eq hdisjT (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ Sum.inl_injective,
      Set.ncard_image_of_injective _ Sum.inr_injective,
      Set.ncard_sdiff (Set.singleton_subset_iff.mpr (G₁.mem_edgeSet.mpr h₁)) (Set.toFinite _),
      Set.ncard_sdiff (Set.singleton_subset_iff.mpr (G₂.mem_edgeSet.mpr h₂)) (Set.toFinite _),
      Set.ncard_singleton, Set.ncard_singleton]
  have hposH : 1 ≤ H.edgeSet.ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨e₀, he₀⟩
  have hpos1 : 1 ≤ G₁.edgeSet.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(u₁, v₁), G₁.mem_edgeSet.mpr h₁⟩
  have hpos2 : 1 ≤ G₂.edgeSet.ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨s(u₂, v₂), G₂.mem_edgeSet.mpr h₂⟩
  have hST : S.ncard = T.ncard := hbij.ncard_eq
  rw [hS, hT] at hST
  change H.edgeSet.ncard = G₁.edgeSet.ncard + G₂.edgeSet.ncard - 1
  omega

/-- Edge-count upper bound for the Hajós join of finite graphs. -/
theorem ncard_edgeSet_hajosJoin_le {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) {u₁ v₁ : V₁} {u₂ v₂ : V₂}
    (h₁ : G₁.Adj u₁ v₁) (h₂ : G₂.Adj u₂ v₂) :
    (hajosJoin G₁ G₂ u₁ v₁ u₂ v₂).edgeSet.ncard ≤
      G₁.edgeSet.ncard + G₂.edgeSet.ncard - 1 :=
  (ncard_edgeSet_hajosJoin G₁ G₂ h₁ h₂).le

end HajosJoin

/-! ### 5. Main Lemma (`lem:critorder`) -/

section MainLemma

private lemma exists_isChromaticCritical_four_order_le_edges {n : ℕ} (hn : 7 ≤ n) :
    ∃ H : SimpleGraph (Fin n), H.IsChromaticCritical 4 ∧ H.edgeSet.ncard ≤ 2 * n := by
  classical
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hodd : Odd (m + m - 1) := ⟨m - 1, by omega⟩
    have h3 : 3 ≤ m + m - 1 := by omega
    have hcard : Fintype.card (Option (Fin (m + m - 1))) = m + m := by
      rw [Fintype.card_option, Fintype.card_fin]
      omega
    exact exists_isChromaticCritical_fin_of_card_eq hcard (isChromaticCritical_wheelGraph hodd h3)
      (by rw [ncard_edgeSet_wheelGraph h3]; omega)
  · have hodd : Odd (2 * m + 1 - 4) := ⟨m - 2, by omega⟩
    have h3 : 3 ≤ 2 * m + 1 - 4 := by omega
    let G₁ := wheelGraph (2 * m + 1 - 4)
    let G₂ : SimpleGraph (Fin 4) := ⊤
    let u₁ : Option (Fin (2 * m + 1 - 4)) := none
    let v₁ : Option (Fin (2 * m + 1 - 4)) := some ⟨0, by omega⟩
    have h₁ : G₁.Adj u₁ v₁ := wheelGraph_adj_none_some _ _
    have h₂ : G₂.Adj (0 : Fin 4) 1 := by decide
    have hG₂_crit : G₂.IsChromaticCritical 4 := by
      simpa [G₂] using (isChromaticCritical_top (V := Fin 4))
    let H := hajosJoin G₁ G₂ u₁ v₁ 0 1
    have hH_crit : H.IsChromaticCritical 4 :=
      isChromaticCritical_hajosJoin (by decide) (isChromaticCritical_wheelGraph hodd h3) hG₂_crit
        h₁ h₂
    have hG₂_edge : G₂.edgeSet.ncard = 6 := by
      rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
        SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
      decide
    have hH_edge : H.edgeSet.ncard ≤ 2 * (2 * m + 1) := by
      rw [ncard_edgeSet_hajosJoin G₁ G₂ h₁ h₂, ncard_edgeSet_wheelGraph h3, hG₂_edge]
      omega
    have hcard_sub : Fintype.card {y : Fin 4 // y ≠ (0 : Fin 4)} = 3 := by decide
    have hcard : Fintype.card (HajosVertex (Option (Fin (2 * m + 1 - 4))) (0 : Fin 4)) =
        2 * m + 1 := by
      rw [Fintype.card_sum, Fintype.card_option, Fintype.card_fin, hcard_sub]
      omega
    exact exists_isChromaticCritical_fin_of_card_eq hcard hH_crit hH_edge

/-- For every `k ≥ 4` and every `n ≥ k + 3`, there exists a `k`-chromatic-critical simple graph on
`n` vertices with at most `(k - 2) * n` edges. -/
theorem exists_isChromaticCritical_order_le_edges {k n : ℕ} (hk : 4 ≤ k) (hn : k + 3 ≤ n) :
    ∃ H : SimpleGraph (Fin n), H.IsChromaticCritical k ∧ H.edgeSet.ncard ≤ (k - 2) * n := by
  obtain ⟨d, rfl⟩ : ∃ d, k = 4 + d := ⟨k - 4, by omega⟩
  clear hk
  induction d generalizing n with
  | zero =>
    simpa using exists_isChromaticCritical_four_order_le_edges hn
  | succ d ih =>
    have hn' : 4 + d + 3 ≤ n - 1 := by omega
    obtain ⟨G, hG_crit, hG_edge⟩ := ih hn'
    let J := G.join (⊤ : SimpleGraph (Fin 1))
    have hJ_crit : J.IsChromaticCritical (4 + (d + 1)) := by
      simpa only [Nat.add_assoc] using isChromaticCritical_join_top_fin_one (by omega) hG_crit
    have hJ_edge : J.edgeSet.ncard ≤ (4 + (d + 1) - 2) * n := by
      rw [ncard_edgeSet_join_top_fin_one, Fintype.card_fin]
      have hsub : 4 + d - 2 = d + 2 := by omega
      have hsub' : 4 + (d + 1) - 2 = d + 3 := by omega
      rw [hsub] at hG_edge
      rw [hsub']
      calc G.edgeSet.ncard + (n - 1)
          ≤ (d + 2) * (n - 1) + (n - 1) := Nat.add_le_add_right hG_edge (n - 1)
        _ = (d + 3) * (n - 1) := by ring
        _ ≤ (d + 3) * n := Nat.mul_le_mul_left (d + 3) (Nat.sub_le n 1)
    have hcard : Fintype.card (Fin (n - 1) ⊕ Fin 1) = n := by
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
      omega
    exact exists_isChromaticCritical_fin_of_card_eq hcard hJ_crit hJ_edge

end MainLemma

/-! ### 6. Non-Degenerate Intended-Domain Witness -/

section Witnesses

/-- Intended-domain witness for `hajosJoin`, `isChromaticCritical_hajosJoin`, and
`ncard_edgeSet_hajosJoin`: the Hajós join of two copies of `K_4` along `(0, 1)` is
`4`-chromatic-critical, has `11` edges, and has an explicit adjacent pair. -/
theorem hajosJoin_top_four_witness :
    (hajosJoin (⊤ : SimpleGraph (Fin 4)) (⊤ : SimpleGraph (Fin 4)) 0 1 0 1).IsChromaticCritical
        4 ∧
      (hajosJoin (⊤ : SimpleGraph (Fin 4)) (⊤ : SimpleGraph (Fin 4)) 0 1 0 1).edgeSet.ncard =
        11 ∧
      ∃ x y : HajosVertex (Fin 4) (0 : Fin 4),
        (hajosJoin (⊤ : SimpleGraph (Fin 4)) (⊤ : SimpleGraph (Fin 4)) 0 1 0 1).Adj x y := by
  have hK4_crit : (⊤ : SimpleGraph (Fin 4)).IsChromaticCritical 4 := by
    simpa using (isChromaticCritical_top (V := Fin 4))
  have hK4_adj : (⊤ : SimpleGraph (Fin 4)).Adj (0 : Fin 4) 1 := by decide
  have hK4_edges : (⊤ : SimpleGraph (Fin 4)).edgeSet.ncard = 6 := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset,
      SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  refine ⟨isChromaticCritical_hajosJoin (by decide) hK4_crit hK4_crit hK4_adj hK4_adj, ?_,
    .inl 1, .inr ⟨1, by decide⟩, hajosJoin_adj_inl_inr.mpr (Or.inr ⟨rfl, rfl⟩)⟩
  rw [ncard_edgeSet_hajosJoin _ _ hK4_adj hK4_adj, hK4_edges]

end Witnesses

end Papers.arxiv_2508_08703
