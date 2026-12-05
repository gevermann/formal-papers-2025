module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Bentert, Pål Grønås Drange, Erlend
   Haugen, "Overlapping Biclustering", arXiv:2505.05213, https://arxiv.org/abs/2505.05213.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_05213.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

/-!
# Structural Lemma 1 and Biclique Assignment Lower Bound (`arXiv:2505.05213`, Section 3)

This module proves Lemma 1 (`lem_noconversion`, `main.tex:362-366`)
and constructs the biclique-cover assignment lower bound (`exists_assign_of_yes`) showing that
every yes-instance `(G, k)` of BEVS or BEOVS induces a biclique assignment of cost at most `k`.
The converse realization and Lemma 2 live in `RealizeAssign.lean`.
-/

public section

namespace Papers.arxiv_2505_05213

open SimpleGraph

/-! ### Lemma 1: No Side-Conversion -/

section Lemma1

variable {V₁ V₂ : Type*}

/-- Remove all same-side edge insertions/deletions from an edit sequence and restrict split
neighborhoods to opposite-side neighbors (`main.tex:375-377`). -/
@[expose] def stripSameSide : EditSeq (V₁ ⊕ V₂) → EditSeq (V₁ ⊕ V₂)
  | [] => []
  | .addEdge u v :: ops =>
      if u.1.isLeft = v.1.isLeft then stripSameSide ops else .addEdge u v :: stripSameSide ops
  | .delEdge u v :: ops =>
      if u.1.isLeft = v.1.isLeft then stripSameSide ops else .delEdge u v :: stripSameSide ops
  | .split x S₁ S₂ :: ops =>
      .split x {y ∈ S₁ | y.1.isLeft ≠ x.1.isLeft} {y ∈ S₂ | y.1.isLeft ≠ x.1.isLeft} ::
        stripSameSide ops

/-- Stripping same-side edge operations never increases sequence length. -/
theorem stripSameSide_length_le (σ : EditSeq (V₁ ⊕ V₂)) :
    (stripSameSide σ).length ≤ σ.length := by
  induction σ with
  | nil => exact le_rfl
  | cons op ops ih =>
    cases op with
    | addEdge u v =>
      dsimp only [stripSameSide]
      split_ifs
      · exact ih.trans (Nat.le_succ _)
      · exact Nat.succ_le_succ ih
    | delEdge u v =>
      dsimp only [stripSameSide]
      split_ifs
      · exact ih.trans (Nat.le_succ _)
      · exact Nat.succ_le_succ ih
    | split x S₁ S₂ =>
      exact Nat.succ_le_succ ih

/-- Two states match on the bipartite restriction when they share active vertices and freshness and
`st'` keeps exactly the opposite-side edges of `st`. -/
private def SameBipState (st st' : GraphState (V₁ ⊕ V₂)) : Prop :=
  st'.verts = st.verts ∧ st'.fresh = st.fresh ∧
  ∀ u v : Copy (V₁ ⊕ V₂), st'.adj.Adj u v ↔ st.adj.Adj u v ∧ u.1.isLeft ≠ v.1.isLeft

private theorem stripSameSide_step {mode : SplitMode} {st st' : GraphState (V₁ ⊕ V₂)}
    (hs : SameBipState st st') (op : EditOp (V₁ ⊕ V₂)) (hop : op.Valid mode st) :
    EditSeq.Valid mode st' (stripSameSide [op]) ∧
    SameBipState (applyOp st op) (applySeq st' (stripSameSide [op])) := by
  obtain ⟨hv, hf, hadj⟩ := hs
  cases op with
  | addEdge u v =>
    dsimp only [stripSameSide]
    split_ifs with hside
    · refine ⟨trivial, hv, hf, fun a b => ?_⟩
      change st'.adj.Adj a b ↔
        (st.adj.Adj a b ∨ u ∈ st.verts ∧ v ∈ st.verts ∧ u ≠ v ∧
          ((a = u ∧ b = v) ∨ (a = v ∧ b = u))) ∧ a.1.isLeft ≠ b.1.isLeft
      rw [hadj a b]
      constructor
      · exact fun ⟨h, hne⟩ => ⟨Or.inl h, hne⟩
      · rintro ⟨h | ⟨_, _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, hne⟩
        · exact ⟨h, hne⟩
        · exact absurd hside hne
        · exact absurd hside.symm hne
    · refine ⟨⟨⟨hv ▸ hop.1, hv ▸ hop.2.1, hop.2.2⟩, trivial⟩, hv, hf, fun a b => ?_⟩
      change (st'.adj.Adj a b ∨ u ∈ st'.verts ∧ v ∈ st'.verts ∧ u ≠ v ∧
          ((a = u ∧ b = v) ∨ (a = v ∧ b = u))) ↔
        (st.adj.Adj a b ∨ u ∈ st.verts ∧ v ∈ st.verts ∧ u ≠ v ∧
          ((a = u ∧ b = v) ∨ (a = v ∧ b = u))) ∧ a.1.isLeft ≠ b.1.isLeft
      rw [hadj a b, hv]
      constructor
      · rintro (⟨h, hne⟩ | ⟨hu, hv', hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
        · exact ⟨Or.inl h, hne⟩
        · exact ⟨Or.inr ⟨hu, hv', hne, Or.inl ⟨rfl, rfl⟩⟩, hside⟩
        · exact ⟨Or.inr ⟨hu, hv', hne, Or.inr ⟨rfl, rfl⟩⟩, Ne.symm hside⟩
      · rintro ⟨h | h, hne⟩
        · exact Or.inl ⟨h, hne⟩
        · exact Or.inr h
  | delEdge u v =>
    dsimp only [stripSameSide]
    split_ifs with hside
    · refine ⟨trivial, hv, hf, fun a b => ?_⟩
      change st'.adj.Adj a b ↔
        (st.adj.Adj a b ∧ ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u))) ∧ a.1.isLeft ≠ b.1.isLeft
      rw [hadj a b]
      constructor
      · rintro ⟨h, hne⟩
        refine ⟨⟨h, ?_⟩, hne⟩
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact hne hside
        · exact hne hside.symm
      · exact fun ⟨⟨h, _⟩, hne⟩ => ⟨h, hne⟩
    · refine ⟨⟨⟨hv ▸ hop.1, hv ▸ hop.2.1, hop.2.2⟩, trivial⟩, hv, hf, fun a b => ?_⟩
      change (st'.adj.Adj a b ∧ ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u))) ↔
        (st.adj.Adj a b ∧ ¬((a = u ∧ b = v) ∨ (a = v ∧ b = u))) ∧ a.1.isLeft ≠ b.1.isLeft
      rw [hadj a b]
      tauto
  | split x S₁ S₂ =>
    dsimp only [stripSameSide]
    have hcov : {y ∈ S₁ | y.1.isLeft ≠ x.1.isLeft} ∪ {y ∈ S₂ | y.1.isLeft ≠ x.1.isLeft} =
        st'.adj.neighborSet x := by
      ext y
      simp only [Set.mem_union, Set.mem_ofPred_eq, SimpleGraph.mem_neighborSet, hadj x y]
      have hy : y ∈ S₁ ∨ y ∈ S₂ ↔ st.adj.Adj x y := by
        have := Set.ext_iff.mp hop.2.1 y
        simpa only [Set.mem_union, SimpleGraph.mem_neighborSet] using this
      constructor
      · rintro (⟨h1, hne⟩ | ⟨h2, hne⟩)
        · exact ⟨hy.mp (Or.inl h1), Ne.symm hne⟩
        · exact ⟨hy.mp (Or.inr h2), Ne.symm hne⟩
      · rintro ⟨hxy, hne⟩
        rcases hy.mpr hxy with h1 | h2
        · exact Or.inl ⟨h1, Ne.symm hne⟩
        · exact Or.inr ⟨h2, Ne.symm hne⟩
    refine ⟨⟨⟨hv ▸ hop.1, hcov, hop.2.2⟩, trivial⟩, ?_, ?_, fun a b => ?_⟩
    · change (st'.verts \ {x}) ∪ {(x.1, st'.fresh), (x.1, st'.fresh + 1)} =
        (st.verts \ {x}) ∪ {(x.1, st.fresh), (x.1, st.fresh + 1)}
      rw [hv, hf]
    · change st'.fresh + 2 = st.fresh + 2
      rw [hf]
    · change (splitAdj st' x {y ∈ S₁ | y.1.isLeft ≠ x.1.isLeft}
          {y ∈ S₂ | y.1.isLeft ≠ x.1.isLeft}).Adj a b ↔
        (splitAdj st x S₁ S₂).Adj a b ∧ a.1.isLeft ≠ b.1.isLeft
      rw [splitAdj_iff, splitAdj_iff, hv, hf]
      simp only [Set.mem_ofPred_eq, hadj a b]
      constructor
      · rintro (⟨ha, hb, hab, hne⟩ | ⟨rfl, hb, h1, hne⟩ | ⟨rfl, ha, h1, hne⟩ |
            ⟨rfl, hb, h2, hne⟩ | ⟨rfl, ha, h2, hne⟩)
        · exact ⟨Or.inl ⟨ha, hb, hab⟩, hne⟩
        · exact ⟨Or.inr (Or.inl ⟨rfl, hb, h1⟩), Ne.symm hne⟩
        · exact ⟨Or.inr (Or.inr (Or.inl ⟨rfl, ha, h1⟩)), hne⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb, h2⟩))), Ne.symm hne⟩
        · exact ⟨Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ha, h2⟩))), hne⟩
      · rintro ⟨⟨ha, hb, hab⟩ | ⟨rfl, hb, h1⟩ | ⟨rfl, ha, h1⟩ |
            ⟨rfl, hb, h2⟩ | ⟨rfl, ha, h2⟩, hne⟩
        · exact Or.inl ⟨ha, hb, hab, hne⟩
        · exact Or.inr (Or.inl ⟨rfl, hb, h1, Ne.symm hne⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, ha, h1, hne⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hb, h2, Ne.symm hne⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ha, h2, hne⟩)))

private theorem stripSameSide_inv {mode : SplitMode} (σ : EditSeq (V₁ ⊕ V₂))
    {st st' : GraphState (V₁ ⊕ V₂)} (hs : SameBipState st st') (hval : EditSeq.Valid mode st σ) :
    EditSeq.Valid mode st' (stripSameSide σ) ∧
    SameBipState (applySeq st σ) (applySeq st' (stripSameSide σ)) := by
  induction σ generalizing st st' with
  | nil => exact ⟨trivial, hs⟩
  | cons op ops ih =>
    have hsplit : stripSameSide (op :: ops) = stripSameSide [op] ++ stripSameSide ops := by
      cases op with
      | addEdge u v => dsimp only [stripSameSide]; split_ifs <;> rfl
      | delEdge u v => dsimp only [stripSameSide]; split_ifs <;> rfl
      | split x S₁ S₂ => rfl
    rw [hsplit, editSeq_valid_append, applySeq_append]
    obtain ⟨hv1, hs1⟩ := stripSameSide_step hs op hval.1
    obtain ⟨hv2, hs2⟩ := ih hs1 hval.2
    exact ⟨⟨hv1, hv2⟩, hs2⟩

/-- Restricting a bicluster graph to edges crossing a fixed 2-coloring preserves being a bicluster
graph (`main.tex:379-386`). -/
theorem bipartiteRestriction_isBiclusterGraph {W : Type*} {H H' : SimpleGraph W}
    (side : W → Bool) (hH : IsBiclusterGraph H)
    (hrel : ∀ u v : W, H'.Adj u v ↔ H.Adj u v ∧ side u ≠ side v) :
    IsBiclusterGraph H' := by
  rw [isBiclusterGraph_iff_c3_p4_free, isEmpty_cycleGraph_three_embedding_iff,
    ← isCograph_iff, isCograph_iff_forall_four] at hH ⊢
  constructor
  · intro a b c ⟨hab, hbc, hca⟩
    have s1 := ((hrel a b).mp hab).2
    have s2 := ((hrel b c).mp hbc).2
    have s3 := ((hrel c a).mp hca).2
    cases ha : side a <;> cases hb : side b <;> cases hc : side c <;> simp_all
  · intro a b c d ⟨hab, hbc, hcd, hnac, hnad, hnbd⟩
    obtain ⟨habH, sab⟩ := (hrel a b).mp hab
    obtain ⟨hbcH, sbc⟩ := (hrel b c).mp hbc
    obtain ⟨hcdH, scd⟩ := (hrel c d).mp hcd
    have sac : side a = side c := by
      cases ha : side a <;> cases hb : side b <;> cases hc : side c <;> simp_all
    have sad : side a ≠ side d := by rw [sac]; exact scd
    have hnadH : ¬H.Adj a d := fun h => hnad ((hrel a d).mpr ⟨h, sad⟩)
    have hnacH : ¬H.Adj a c := fun h => hH.1 a b c ⟨habH, hbcH, h.symm⟩
    have hnbdH : ¬H.Adj b d := fun h => hH.1 b c d ⟨hbcH, hcdH, h.symm⟩
    exact hH.2 a b c d ⟨habH, hbcH, hcdH, hnacH, hnadH, hnbdH⟩

/-- In any bicluster graph whose edges respect a 2-coloring `side : W → Bool`, every connected
component `c` is a biclique with bipartition `{x ∈ c | side x = true}` and
`{x ∈ c | side x = false}`. -/
theorem isBiclique_component_of_side {W : Type*} {H : SimpleGraph W} (side : W → Bool)
    (hbic : IsBiclusterGraph H) (hside : ∀ u v : W, H.Adj u v → side u ≠ side v)
    (c : H.ConnectedComponent) :
    IsBiclique (H.induce c.supp)
      {x : c.supp | side x.1 = true} {x : c.supp | side x.1 = false} := by
  refine ⟨?_, ?_, fun x y => ?_⟩
  · rw [Set.disjoint_left]
    intro x hx1 hx2
    change side x.1 = true at hx1
    change side x.1 = false at hx2
    rw [hx1] at hx2
    exact Bool.noConfusion hx2
  · ext x
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    cases side x.1 <;> simp
  · constructor
    · intro hxy
      have hne : side x.1 ≠ side y.1 := hside x.1 y.1 hxy
      cases hx : side x.1 <;> cases hy : side y.1
      · exact absurd (hx.trans hy.symm) hne
      · exact Or.inr ⟨hx, hy⟩
      · exact Or.inl ⟨hx, hy⟩
      · exact absurd (hx.trans hy.symm) hne
    · intro hxy
      have hne : side x.1 ≠ side y.1 := by
        rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · change side x.1 = true at hx; change side y.1 = false at hy; rw [hx, hy]; decide
        · change side x.1 = false at hx; change side y.1 = true at hy; rw [hx, hy]; decide
      obtain ⟨A, B, hdisj, hunion, hAB⟩ := hbic c
      have hreach : H.Reachable x.1 y.1 := ConnectedComponent.exact (x.2.trans y.2.symm)
      have hrt : Relation.ReflTransGen H.Adj x.1 y.1 :=
        (reachable_iff_reflTransGen x.1 y.1).mp hreach
      have hpar : ∀ w : W, Relation.ReflTransGen H.Adj x.1 w →
          ∀ hw : w ∈ c.supp,
            (side x.1 = side w → (x ∈ A ↔ (⟨w, hw⟩ : c.supp) ∈ A)) ∧
            (side x.1 ≠ side w →
              (x ∈ A ∧ (⟨w, hw⟩ : c.supp) ∈ B) ∨ (x ∈ B ∧ (⟨w, hw⟩ : c.supp) ∈ A)) := by
        intro w hw_rt
        induction hw_rt with
        | refl => intro _; exact ⟨fun _ => Iff.rfl, fun h => absurd rfl h⟩
        | @tail p q _ hpq ih =>
          intro hq
          have hp : p ∈ c.supp := (ConnectedComponent.sound hpq.reachable).trans hq
          have hpq_side : side p ≠ side q := hside p q hpq
          have hpq_AB := (hAB ⟨p, hp⟩ ⟨q, hq⟩).mp hpq
          have hp_mem : (⟨p, hp⟩ : c.supp) ∈ A ∨ (⟨p, hp⟩ : c.supp) ∈ B := by
            have := Set.mem_univ (⟨p, hp⟩ : c.supp); rw [← hunion] at this; exact this
          have hx_mem : x ∈ A ∨ x ∈ B := by
            have := Set.mem_univ x; rw [← hunion] at this; exact this
          obtain ⟨ih_eq, ih_ne⟩ := ih hp
          constructor
          · intro hxq
            have hxp : side x.1 ≠ side p := by rw [hxq]; exact Ne.symm hpq_side
            rcases ih_ne hxp with ⟨hxA, hpB⟩ | ⟨hxB, hpA⟩
            · rcases hpq_AB with ⟨hpA, _⟩ | ⟨_, hqA⟩
              · exact absurd hpA (Set.disjoint_right.mp hdisj hpB)
              · exact iff_of_true hxA hqA
            · rcases hpq_AB with ⟨_, hqB⟩ | ⟨hpB, _⟩
              · exact iff_of_false (Set.disjoint_right.mp hdisj hxB)
                  (Set.disjoint_right.mp hdisj hqB)
              · exact absurd hpA (Set.disjoint_right.mp hdisj hpB)
          · intro hxq
            have hxp : side x.1 = side p := by
              cases h1 : side x.1 <;> cases h2 : side p <;> cases h3 : side q <;> simp_all
            have hiff := ih_eq hxp
            rcases hx_mem with hxA | hxB
            · have hpA := hiff.mp hxA
              rcases hpq_AB with ⟨_, hqB⟩ | ⟨hpB, _⟩
              · exact Or.inl ⟨hxA, hqB⟩
              · exact absurd hpA (Set.disjoint_right.mp hdisj hpB)
            · have hpB : (⟨p, hp⟩ : c.supp) ∈ B := by
                rcases hp_mem with hpA | hpB
                · exact absurd (hiff.mpr hpA) (Set.disjoint_right.mp hdisj hxB)
                · exact hpB
              rcases hpq_AB with ⟨hpA, _⟩ | ⟨_, hqA⟩
              · exact absurd hpA (Set.disjoint_right.mp hdisj hpB)
              · exact Or.inr ⟨hxB, hqA⟩
      exact (hAB x y).mpr ((hpar y.1 hrt y.2).2 hne)

/-- If a valid edit sequence retains its full length under `stripSameSide`, it introduces no
same-side edges when starting from a bipartite state. -/
theorem no_same_side_of_stripSameSide_length_eq {mode : SplitMode}
    {σ : EditSeq (V₁ ⊕ V₂)} {st : GraphState (V₁ ⊕ V₂)}
    (hval : EditSeq.Valid mode st σ) (hlen : (stripSameSide σ).length = σ.length)
    (hs : ∀ a b, st.adj.Adj a b → a.1.isLeft ≠ b.1.isLeft) :
    ∀ a b, (applySeq st σ).adj.Adj a b → a.1.isLeft ≠ b.1.isLeft := by
  induction σ generalizing st with
  | nil => exact hs
  | cons op ops ih =>
    obtain ⟨hop, hops⟩ := hval
    cases op with
    | addEdge u v =>
      dsimp only [stripSameSide] at hlen
      split_ifs at hlen with hside
      · have := stripSameSide_length_le ops; simp at hlen; omega
      · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        refine ih hops hlen fun a b hab => ?_
        rcases hab with hab | ⟨_, _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact hs a b hab
        · exact hside
        · exact Ne.symm hside
    | delEdge u v =>
      dsimp only [stripSameSide] at hlen
      split_ifs at hlen with hside
      · have := stripSameSide_length_le ops; simp at hlen; omega
      · simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        exact ih hops hlen fun a b hab => hs a b hab.1
    | split z S₁ S₂ =>
      dsimp only [stripSameSide] at hlen
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      refine ih hops hlen fun a b hab => ?_
      have hcov : ∀ w, w ∈ S₁ ∨ w ∈ S₂ ↔ st.adj.Adj z w := fun w => by
        have := Set.ext_iff.mp hop.2.1 w
        simpa only [Set.mem_union, SimpleGraph.mem_neighborSet] using this
      rcases hab with ⟨_, _, h⟩ | ⟨rfl, _, h1⟩ | ⟨rfl, _, h1⟩ | ⟨rfl, _, h2⟩ | ⟨rfl, _, h2⟩
      · exact hs a b h
      · exact hs z b ((hcov b).mp (Or.inl h1))
      · exact (hs z a ((hcov a).mp (Or.inl h1))).symm
      · exact hs z b ((hcov b).mp (Or.inr h2))
      · exact (hs z a ((hcov a).mp (Or.inr h2))).symm

/-- **Lemma 1 (`\label{lem:noconversion}`, `main.tex:362-366`)**: for any yes-instance
`(G = (V₁ ⊎ V₂, E), k)` of BEVS or BEOVS, there exists a solution `σ` of length at most `k`
containing no same-side edges in `G_{|σ}`, so that every connected component (biclique)
`H_j = (A_j, B_j)` of `G_{|σ}` satisfies `A'_j ⊆ V₁` and `B'_j ⊆ V₂`. -/
theorem lem_noconversion {mode : SplitMode} {G : SimpleGraph (V₁ ⊕ V₂)}
    (hbip : IsBipartitePartition G) {k : ℕ} (hyes : IsYesInstance mode G k) :
    ∃ σ : EditSeq (V₁ ⊕ V₂),
      IsSolution mode G k σ ∧
      (∀ u v : Copy (V₁ ⊕ V₂),
        (applySeq (GraphState.ofSimpleGraph G) σ).adj.Adj u v → u.1.isLeft ≠ v.1.isLeft) ∧
      (∀ c : (applySeq (GraphState.ofSimpleGraph G) σ).toSimpleGraph.ConnectedComponent,
        IsBiclique ((applySeq (GraphState.ofSimpleGraph G) σ).toSimpleGraph.induce c.supp)
          {x : c.supp | x.1.1.1.isLeft = true} {x : c.supp | x.1.1.1.isLeft = false}) := by
  obtain ⟨σ, hlen, hval, hbic⟩ := hyes
  let st₀ := GraphState.ofSimpleGraph G
  have hs₀ : SameBipState st₀ st₀ :=
    ⟨rfl, rfl, fun u v =>
      ⟨fun huv => ⟨huv, (isBipartitePartition_iff_isLeft_ne.mp hbip) u.1 v.1 huv.2.2⟩,
       fun h => h.1⟩⟩
  obtain ⟨hval', hv', _, hadj'⟩ := stripSameSide_inv σ hs₀ hval
  let st := applySeq st₀ σ
  let st' := applySeq st₀ (stripSameSide σ)
  let eVert : st'.verts → st.verts := fun x => ⟨x.1, hv' ▸ x.2⟩
  have hbic_e : IsBiclusterGraph (st.toSimpleGraph.comap eVert) :=
    hbic.comap_hom_iff eVert fun _ _ => Iff.rfl
  have hbic' : IsBiclusterGraph st'.toSimpleGraph :=
    bipartiteRestriction_isBiclusterGraph (fun x : st'.verts => x.1.1.isLeft) hbic_e fun x y => by
      change st'.adj.Adj x.1 y.1 ↔ st.adj.Adj x.1 y.1 ∧ x.1.1.isLeft ≠ y.1.1.isLeft
      exact hadj' x.1 y.1
  have hno_same : ∀ u v : Copy (V₁ ⊕ V₂), st'.adj.Adj u v → u.1.isLeft ≠ v.1.isLeft :=
    fun u v h => ((hadj' u v).mp h).2
  refine ⟨stripSameSide σ, ⟨(stripSameSide_length_le σ).trans hlen, hval', hbic'⟩, hno_same,
    fun c => isBiclique_component_of_side (fun x : st'.verts => x.1.1.isLeft) hbic'
      (fun u v huv => hno_same u.1 v.1 huv) c⟩

end Lemma1

/-! ### Biclique Cover Assignments and Lower Bound -/

section BicliqueAssignment

variable {V₁ V₂ : Type*}

/-- A biclique cover assignment of `V₁ ⊎ V₂` into bicliques indexed by `ι`: each vertex receives a
nonempty finite set of biclique indices to which its copies belong. -/
@[ext] structure BicliqueAssign (V₁ V₂ ι : Type*) where
  /-- Bicliques containing a copy of each left vertex `u ∈ V₁`. -/
  leftSets : V₁ → Finset ι
  /-- Bicliques containing a copy of each right vertex `v ∈ V₂`. -/
  rightSets : V₂ → Finset ι
  /-- Every left vertex belongs to at least one biclique. -/
  left_nonempty : ∀ u : V₁, (leftSets u).Nonempty
  /-- Every right vertex belongs to at least one biclique. -/
  right_nonempty : ∀ v : V₂, (rightSets v).Nonempty

/-- Under `SplitMode.oneSided` (BEOVS), no right vertex `v ∈ V₂` may be split, so `|rightSets v| =
1`. -/
@[expose] def BicliqueAssign.RespectsMode {ι : Type*} (mode : SplitMode)
    (A : BicliqueAssign V₁ V₂ ι) : Prop :=
  mode = .oneSided → ∀ v : V₂, (A.rightSets v).card = 1

/-- An assignment is *CIS-uniform* on `G` if vertices on the same side with identical open
neighborhoods receive identical biclique sets (`main.tex:399-400`). -/
@[expose] def BicliqueAssign.IsCISUniform {ι : Type*} (G : SimpleGraph (V₁ ⊕ V₂))
    (A : BicliqueAssign V₁ V₂ ι) : Prop :=
  (∀ u₁ u₂ : V₁, G.neighborSet (.inl u₁) = G.neighborSet (.inl u₂) →
    A.leftSets u₁ = A.leftSets u₂) ∧
  (∀ v₁ v₂ : V₂, G.neighborSet (.inr v₁) = G.neighborSet (.inr v₂) →
    A.rightSets v₁ = A.rightSets v₂)

/-- Number of vertex splits on `V₁` induced by `A`. -/
@[expose] def splitCostLeft [Fintype V₁] {ι : Type*} (A : BicliqueAssign V₁ V₂ ι) : ℕ :=
  ∑ u : V₁, ((A.leftSets u).card - 1)

/-- Number of vertex splits on `V₂` induced by `A`. -/
@[expose] def splitCostRight [Fintype V₂] {ι : Type*} (A : BicliqueAssign V₁ V₂ ι) : ℕ :=
  ∑ v : V₂, ((A.rightSets v).card - 1)

/-- Whether the pair `(u, v) ∈ V₁ × V₂` requires an edge addition or edge deletion under `A`. -/
@[expose] def needsEdgeEdit {ι : Type*} [DecidableEq ι] (G : SimpleGraph (V₁ ⊕ V₂))
    (A : BicliqueAssign V₁ V₂ ι) (u : V₁) (v : V₂) : Prop :=
  ¬(G.Adj (.inl u) (.inr v) ↔ (A.leftSets u ∩ A.rightSets v).Nonempty)

/-- Total number of edge edits (additions plus deletions) required by `A` on `G`. -/
@[expose] noncomputable def edgeCost [Fintype V₁] [Fintype V₂] {ι : Type*} [DecidableEq ι]
    (G : SimpleGraph (V₁ ⊕ V₂)) (A : BicliqueAssign V₁ V₂ ι) : ℕ := by
  classical
  exact ∑ u : V₁, ∑ v : V₂, if needsEdgeEdit G A u v then 1 else 0

/-- Total edit cost of a biclique assignment `A` on `G`: splits on `V₁`, splits on `V₂`, and
disagreeing cross-edges. -/
@[expose] noncomputable def assignCost [Fintype V₁] [Fintype V₂] {ι : Type*} [DecidableEq ι]
    (G : SimpleGraph (V₁ ⊕ V₂)) (A : BicliqueAssign V₁ V₂ ι) : ℕ :=
  splitCostLeft A + splitCostRight A + edgeCost G A

/-- Per-vertex cost contribution of a left vertex `u ∈ V₁`: its splits plus incident edge edits. -/
@[expose] noncomputable def vertexCostLeft [Fintype V₂] {ι : Type*} [DecidableEq ι]
    (G : SimpleGraph (V₁ ⊕ V₂)) (A : BicliqueAssign V₁ V₂ ι) (u : V₁) : ℕ := by
  classical
  exact ((A.leftSets u).card - 1) + ∑ v : V₂, if needsEdgeEdit G A u v then 1 else 0

/-- Per-vertex cost contribution of a right vertex `v ∈ V₂`: its splits plus incident edge edits. -/
@[expose] noncomputable def vertexCostRight [Fintype V₁] {ι : Type*} [DecidableEq ι]
    (G : SimpleGraph (V₁ ⊕ V₂)) (A : BicliqueAssign V₁ V₂ ι) (v : V₂) : ℕ := by
  classical
  exact ((A.rightSets v).card - 1) + ∑ u : V₁, if needsEdgeEdit G A u v then 1 else 0

/-- Sum formula for `splitCostLeft`. -/
theorem splitCostLeft_eq_sum [Fintype V₁] {ι : Type*} (A : BicliqueAssign V₁ V₂ ι) :
    splitCostLeft A = ∑ u : V₁, ((A.leftSets u).card - 1) := rfl

/-- Sum formula for `splitCostRight`. -/
theorem splitCostRight_eq_sum [Fintype V₂] {ι : Type*} (A : BicliqueAssign V₁ V₂ ι) :
    splitCostRight A = ∑ v : V₂, ((A.rightSets v).card - 1) := rfl

/-- Characterization of `needsEdgeEdit`. -/
theorem needsEdgeEdit_iff {ι : Type*} [DecidableEq ι] (G : SimpleGraph (V₁ ⊕ V₂))
    (A : BicliqueAssign V₁ V₂ ι) (u : V₁) (v : V₂) :
    needsEdgeEdit G A u v ↔
      ¬(G.Adj (.inl u) (.inr v) ↔ (A.leftSets u ∩ A.rightSets v).Nonempty) := Iff.rfl

/-- Sum formula for `edgeCost`, polymorphic over any decidability instance on `needsEdgeEdit`. -/
theorem edgeCost_eq_sum [Fintype V₁] [Fintype V₂] {ι : Type*} [DecidableEq ι]
    (G : SimpleGraph (V₁ ⊕ V₂)) (A : BicliqueAssign V₁ V₂ ι)
    [∀ u v, Decidable (needsEdgeEdit G A u v)] :
    edgeCost G A = ∑ u : V₁, ∑ v : V₂, if needsEdgeEdit G A u v then 1 else 0 := by
  unfold edgeCost
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h : needsEdgeEdit G A u v
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- Additive decomposition of `assignCost` into left splits, right splits, and edge edits. -/
theorem assignCost_eq_add [Fintype V₁] [Fintype V₂] {ι : Type*} [DecidableEq ι]
    (G : SimpleGraph (V₁ ⊕ V₂)) (A : BicliqueAssign V₁ V₂ ι) :
    assignCost G A = splitCostLeft A + splitCostRight A + edgeCost G A := rfl

/-- Additive formula for `vertexCostLeft`, polymorphic over any decidability instance. -/
theorem vertexCostLeft_eq_add [Fintype V₂] {ι : Type*} [DecidableEq ι]
    (G : SimpleGraph (V₁ ⊕ V₂)) (A : BicliqueAssign V₁ V₂ ι) (u : V₁)
    [∀ v, Decidable (needsEdgeEdit G A u v)] :
    vertexCostLeft G A u =
      ((A.leftSets u).card - 1) + ∑ v : V₂, if needsEdgeEdit G A u v then 1 else 0 := by
  unfold vertexCostLeft
  congr 1
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases h : needsEdgeEdit G A u v
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- Additive formula for `vertexCostRight`, polymorphic over any decidability instance. -/
theorem vertexCostRight_eq_add [Fintype V₁] {ι : Type*} [DecidableEq ι]
    (G : SimpleGraph (V₁ ⊕ V₂)) (A : BicliqueAssign V₁ V₂ ι) (v : V₂)
    [∀ u, Decidable (needsEdgeEdit G A u v)] :
    vertexCostRight G A v =
      ((A.rightSets v).card - 1) + ∑ u : V₁, if needsEdgeEdit G A u v then 1 else 0 := by
  unfold vertexCostRight
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  by_cases h : needsEdgeEdit G A u v
  · rw [ite_eq_left h, ite_eq_left h]
  · rw [ite_eq_right h, ite_eq_right h]

/-- Decomposition of `assignCost` along `V₁`. -/
theorem assignCost_eq_left_sum [Fintype V₁] [Fintype V₂] {ι : Type*} [DecidableEq ι]
    (G : SimpleGraph (V₁ ⊕ V₂)) (A : BicliqueAssign V₁ V₂ ι) :
    assignCost G A = splitCostRight A + ∑ u : V₁, vertexCostLeft G A u := by
  classical
  simp only [assignCost, splitCostLeft, edgeCost, vertexCostLeft, Finset.sum_add_distrib]
  omega

/-- Decomposition of `assignCost` along `V₂`. -/
theorem assignCost_eq_right_sum [Fintype V₁] [Fintype V₂] {ι : Type*} [DecidableEq ι]
    (G : SimpleGraph (V₁ ⊕ V₂)) (A : BicliqueAssign V₁ V₂ ι) :
    assignCost G A = splitCostLeft A + ∑ v : V₂, vertexCostRight G A v := by
  classical
  simp only [assignCost, splitCostRight, edgeCost, vertexCostRight, Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  omega

/-- Reindexing an assignment along an embedding `e : ι₁ ↪ ι₂` preserves cost and mode. -/
@[expose] def BicliqueAssign.map {ι₁ ι₂ : Type*} (e : ι₁ ↪ ι₂) (A : BicliqueAssign V₁ V₂ ι₁) :
    BicliqueAssign V₁ V₂ ι₂ where
  leftSets u := (A.leftSets u).map e
  rightSets v := (A.rightSets v).map e
  left_nonempty u := (A.left_nonempty u).map
  right_nonempty v := (A.right_nonempty v).map

/-- Reindexing along an embedding preserves `RespectsMode`. -/
theorem BicliqueAssign.map_respectsMode {ι₁ ι₂ : Type*} (e : ι₁ ↪ ι₂) {mode : SplitMode}
    {A : BicliqueAssign V₁ V₂ ι₁} (h : A.RespectsMode mode) : (A.map e).RespectsMode mode := by
  intro hm v
  simpa [BicliqueAssign.map] using h hm v

/-- Reindexing along an embedding preserves `assignCost`. -/
theorem BicliqueAssign.assignCost_map [Fintype V₁] [Fintype V₂] {ι₁ ι₂ : Type*}
    [DecidableEq ι₁] [DecidableEq ι₂] (e : ι₁ ↪ ι₂) (G : SimpleGraph (V₁ ⊕ V₂))
    (A : BicliqueAssign V₁ V₂ ι₁) : assignCost G (A.map e) = assignCost G A := by
  classical
  have hinter : ∀ u v, ((A.map e).leftSets u ∩ (A.map e).rightSets v).Nonempty ↔
      (A.leftSets u ∩ A.rightSets v).Nonempty := by
    intro u v
    constructor
    · rintro ⟨j, hj⟩
      simp only [Finset.mem_inter, BicliqueAssign.map, Finset.mem_map] at hj
      obtain ⟨⟨i₁, hi₁, rfl⟩, ⟨i₂, hi₂, heq⟩⟩ := hj
      have h12 : i₂ = i₁ := e.injective heq
      subst h12
      exact ⟨i₂, Finset.mem_inter.mpr ⟨hi₁, hi₂⟩⟩
    · rintro ⟨i, hi⟩
      rw [Finset.mem_inter] at hi
      exact ⟨e i, Finset.mem_inter.mpr
        ⟨Finset.mem_map.mpr ⟨i, hi.1, rfl⟩, Finset.mem_map.mpr ⟨i, hi.2, rfl⟩⟩⟩
  have he : ∀ u v, needsEdgeEdit G (A.map e) u v ↔ needsEdgeEdit G A u v := fun u v => by
    simp only [needsEdgeEdit, hinter u v]
  have hE : edgeCost G (A.map e) = edgeCost G A := by
    simp only [edgeCost]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases h : needsEdgeEdit G (A.map e) u v
    · rw [ite_eq_left h, ite_eq_left ((he u v).mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt (he u v).mpr h)]
  rw [assignCost, assignCost, hE]
  simp only [splitCostLeft, splitCostRight, BicliqueAssign.map, Finset.card_map]

/-- Active vertices stay finite along any edit sequence starting from a finite graph. -/
private theorem finite_verts_applyOp {V : Type*} {st : GraphState V} (hfin : st.verts.Finite)
    (op : EditOp V) : (applyOp st op).verts.Finite := by
  cases op with
  | addEdge _ _ => exact hfin
  | delEdge _ _ => exact hfin
  | split _ _ _ =>
    exact (hfin.subset Set.sdiff_subset).union
      ((Set.finite_singleton _).union (Set.finite_singleton _))

/-- Active vertices stay finite after applying an edit sequence to a finite graph. -/
theorem finite_verts_applySeq {V : Type*} [Finite V] (G : SimpleGraph V) (σ : EditSeq V) :
    (applySeq (GraphState.ofSimpleGraph G) σ).verts.Finite := by
  have h0 : (GraphState.ofSimpleGraph G).verts.Finite := by
    have hsub : (GraphState.ofSimpleGraph G).verts ⊆ Set.range (fun v : V => (v, 0)) := by
      rintro ⟨v, i⟩ hi
      change i = 0 at hi
      exact ⟨v, by rw [hi]⟩
    exact (Set.finite_range _).subset hsub
  have hgen : ∀ (st : GraphState V) (τ : EditSeq V), st.verts.Finite →
      (applySeq st τ).verts.Finite := by
    intro st τ
    induction τ generalizing st with
    | nil => exact id
    | cons op ops ih => exact fun hf => ih (applyOp st op) (finite_verts_applyOp hf op)
  exact hgen _ σ h0

/-- Count of left-vertex splits in `σ`. -/
@[expose] def countSplitsLeft : EditSeq (V₁ ⊕ V₂) → ℕ
  | [] => 0
  | .split x _ _ :: ops => (if x.1.isLeft then 1 else 0) + countSplitsLeft ops
  | _ :: ops => countSplitsLeft ops

/-- Count of right-vertex splits in `σ`. -/
@[expose] def countSplitsRight : EditSeq (V₁ ⊕ V₂) → ℕ
  | [] => 0
  | .split x _ _ :: ops => (if x.1.isLeft then 0 else 1) + countSplitsRight ops
  | _ :: ops => countSplitsRight ops

/-- Count of edge operations (additions and deletions) in `σ`. -/
@[expose] def countEdgeOps : EditSeq (V₁ ⊕ V₂) → ℕ
  | [] => 0
  | .addEdge _ _ :: ops => 1 + countEdgeOps ops
  | .delEdge _ _ :: ops => 1 + countEdgeOps ops
  | .split _ _ _ :: ops => countEdgeOps ops

/-- The three operation counts sum to the sequence length. -/
theorem count_ops_sum (σ : EditSeq (V₁ ⊕ V₂)) :
    countSplitsLeft σ + countSplitsRight σ + countEdgeOps σ = σ.length := by
  induction σ with
  | nil => rfl
  | cons op ops ih =>
    cases op with
    | addEdge _ _ =>
      simp only [countSplitsLeft, countSplitsRight, countEdgeOps, List.length_cons]; omega
    | delEdge _ _ =>
      simp only [countSplitsLeft, countSplitsRight, countEdgeOps, List.length_cons]; omega
    | split x _ _ =>
      simp only [countSplitsLeft, countSplitsRight, countEdgeOps, List.length_cons]
      cases x.1.isLeft <;> simp <;> omega

/-- Stepwise tracking invariant along an edit sequence `σ`: counts exact copy multiplicities and
collects original cross-pairs touched by edge operations. -/
theorem track_editSeq [Fintype V₁] [Fintype V₂] [DecidableEq V₁] [DecidableEq V₂]
    {mode : SplitMode} {G : SimpleGraph (V₁ ⊕ V₂)} (σ : EditSeq (V₁ ⊕ V₂))
    (hval : EditSeq.Valid mode (GraphState.ofSimpleGraph G) σ) :
    let st := applySeq (GraphState.ofSimpleGraph G) σ
    ∃ (Vfin : Finset (Copy (V₁ ⊕ V₂))) (touched : Finset (V₁ × V₂)),
      (∀ x, x ∈ Vfin ↔ x ∈ st.verts) ∧
      (∑ u : V₁, ((Vfin.filter fun x => x.1 = .inl u).card - 1) = countSplitsLeft σ) ∧
      (∑ v : V₂, ((Vfin.filter fun x => x.1 = .inr v).card - 1) = countSplitsRight σ) ∧
      (mode = .oneSided → countSplitsRight σ = 0) ∧
      touched.card ≤ countEdgeOps σ ∧
      (∀ u : V₁, ∀ v : V₂, (u, v) ∉ touched →
        (G.Adj (.inl u) (.inr v) →
          ∃ x ∈ st.verts, ∃ y ∈ st.verts, x.1 = .inl u ∧ y.1 = .inr v ∧ st.adj.Adj x y) ∧
        (¬G.Adj (.inl u) (.inr v) →
          ∀ x ∈ st.verts, ∀ y ∈ st.verts, x.1 = .inl u → y.1 = .inr v → ¬st.adj.Adj x y)) := by
  classical
  suffices hgen : ∀ (τ : EditSeq (V₁ ⊕ V₂)) (st₀ : GraphState (V₁ ⊕ V₂))
      (V₀ : Finset (Copy (V₁ ⊕ V₂))) (T₀ : Finset (V₁ × V₂)) (sL₀ sR₀ e₀ : ℕ),
      EditSeq.Valid mode st₀ τ →
      (∀ x, x ∈ V₀ ↔ x ∈ st₀.verts) →
      (∀ w : V₁ ⊕ V₂, (V₀.filter fun x => x.1 = w).Nonempty) →
      (∑ u : V₁, ((V₀.filter fun x => x.1 = .inl u).card - 1) = sL₀) →
      (∑ v : V₂, ((V₀.filter fun x => x.1 = .inr v).card - 1) = sR₀) →
      T₀.card ≤ e₀ →
      (∀ u : V₁, ∀ v : V₂, (u, v) ∉ T₀ →
        (G.Adj (.inl u) (.inr v) →
          ∃ x ∈ st₀.verts, ∃ y ∈ st₀.verts, x.1 = .inl u ∧ y.1 = .inr v ∧ st₀.adj.Adj x y) ∧
        (¬G.Adj (.inl u) (.inr v) →
          ∀ x ∈ st₀.verts, ∀ y ∈ st₀.verts, x.1 = .inl u → y.1 = .inr v → ¬st₀.adj.Adj x y)) →
      ∃ (Vfin : Finset (Copy (V₁ ⊕ V₂))) (Tfin : Finset (V₁ × V₂)),
        (∀ x, x ∈ Vfin ↔ x ∈ (applySeq st₀ τ).verts) ∧
        (∑ u : V₁, ((Vfin.filter fun x => x.1 = .inl u).card - 1) = sL₀ + countSplitsLeft τ) ∧
        (∑ v : V₂, ((Vfin.filter fun x => x.1 = .inr v).card - 1) = sR₀ + countSplitsRight τ) ∧
        (mode = .oneSided → countSplitsRight τ = 0) ∧
        Tfin.card ≤ e₀ + countEdgeOps τ ∧
        (∀ u : V₁, ∀ v : V₂, (u, v) ∉ Tfin →
          (G.Adj (.inl u) (.inr v) →
            ∃ x ∈ (applySeq st₀ τ).verts, ∃ y ∈ (applySeq st₀ τ).verts,
              x.1 = .inl u ∧ y.1 = .inr v ∧ (applySeq st₀ τ).adj.Adj x y) ∧
          (¬G.Adj (.inl u) (.inr v) →
            ∀ x ∈ (applySeq st₀ τ).verts, ∀ y ∈ (applySeq st₀ τ).verts,
              x.1 = .inl u → y.1 = .inr v → ¬(applySeq st₀ τ).adj.Adj x y)) by
    let V₀ : Finset (Copy (V₁ ⊕ V₂)) := Finset.univ.image fun w => (w, 0)
    have hV₀ : ∀ x, x ∈ V₀ ↔ x ∈ (GraphState.ofSimpleGraph G).verts := by
      intro ⟨w, i⟩
      simp only [V₀, Finset.mem_image, Finset.mem_univ, true_and,
        GraphState.mem_ofSimpleGraph_verts]
      constructor
      · rintro ⟨w', h⟩; exact (Prod.mk.inj h).2.symm
      · intro hi; exact ⟨w, by rw [hi]⟩
    have hfilt : ∀ w : V₁ ⊕ V₂, (V₀.filter fun x => x.1 = w) = {(w, 0)} := by
      intro w
      ext ⟨z, i⟩
      simp only [Finset.mem_filter, hV₀, GraphState.mem_ofSimpleGraph_verts,
        Finset.mem_singleton, Prod.mk.injEq]
      tauto
    obtain ⟨Vfin, Tfin, h1, h2, h3, h4, h5, h6⟩ :=
      hgen σ (GraphState.ofSimpleGraph G) V₀ ∅ 0 0 0 hval hV₀
        (fun w => by rw [hfilt w]; exact Finset.singleton_nonempty _)
        (by simp [hfilt]) (by simp [hfilt]) (by simp)
        (fun u v _ =>
          ⟨fun h => ⟨(.inl u, 0), rfl, (.inr v, 0), rfl, rfl, rfl, ⟨rfl, rfl, h⟩⟩,
           fun h x hx y hy hxu hyv hadj => h (by rw [← hxu, ← hyv]; exact hadj.2.2)⟩)
    exact ⟨Vfin, Tfin, h1, by simpa using h2, by simpa using h3, h4, by simpa using h5, h6⟩
  intro τ
  induction τ with
  | nil =>
    intro st₀ V₀ T₀ sL₀ sR₀ e₀ _ hV₀ _ hL hR he hinv
    exact ⟨V₀, T₀, hV₀, by simpa [countSplitsLeft] using hL,
      by simpa [countSplitsRight] using hR, fun _ => rfl,
      by simpa [countEdgeOps] using he, hinv⟩
  | cons op ops ih =>
    intro st₀ V₀ T₀ sL₀ sR₀ e₀ ⟨hop, hops⟩ hV₀ hne hL hR he hinv
    cases op with
    | addEdge a b =>
      let T₁ : Finset (V₁ × V₂) :=
        match a.1, b.1 with
        | .inl u, .inr v => insert (u, v) T₀
        | .inr v, .inl u => insert (u, v) T₀
        | _, _ => T₀
      have hT₁_card : T₁.card ≤ e₀ + 1 := by
        dsimp only [T₁]
        cases a.1 <;> cases b.1
        · exact he.trans (Nat.le_succ _)
        · exact (Finset.card_insert_le _ _).trans (by omega)
        · exact (Finset.card_insert_le _ _).trans (by omega)
        · exact he.trans (Nat.le_succ _)
      have hT₀_sub : T₀ ⊆ T₁ := by
        dsimp only [T₁]
        cases a.1 <;> cases b.1 <;>
          first | exact Finset.Subset.refl _ | exact Finset.subset_insert _ _
      have hinv₁ : ∀ u : V₁, ∀ v : V₂, (u, v) ∉ T₁ →
          (G.Adj (.inl u) (.inr v) →
            ∃ x ∈ (applyOp st₀ (.addEdge a b)).verts, ∃ y ∈ (applyOp st₀ (.addEdge a b)).verts,
              x.1 = .inl u ∧ y.1 = .inr v ∧ (applyOp st₀ (.addEdge a b)).adj.Adj x y) ∧
          (¬G.Adj (.inl u) (.inr v) →
            ∀ x ∈ (applyOp st₀ (.addEdge a b)).verts, ∀ y ∈ (applyOp st₀ (.addEdge a b)).verts,
              x.1 = .inl u → y.1 = .inr v → ¬(applyOp st₀ (.addEdge a b)).adj.Adj x y) := by
        intro u v huv
        have huv₀ : (u, v) ∉ T₀ := fun h => huv (hT₀_sub h)
        obtain ⟨hpos, hneg⟩ := hinv u v huv₀
        refine ⟨fun hadj => ?_, fun hnad x hx y hy hxu hyv hxy => ?_⟩
        · obtain ⟨x, hx, y, hy, hxu, hyv, hxy⟩ := hpos hadj
          exact ⟨x, hx, y, hy, hxu, hyv, Or.inl hxy⟩
        · rcases hxy with hxy | ⟨_, _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact hneg hnad x hx y hy hxu hyv hxy
          · apply huv
            dsimp only [T₁]
            rw [hxu, hyv]
            exact Finset.mem_insert_self _ _
          · apply huv
            dsimp only [T₁]
            rw [hxu, hyv]
            exact Finset.mem_insert_self _ _
      obtain ⟨Vfin, Tfin, h1, h2, h3, h4, h5, h6⟩ :=
        ih (applyOp st₀ (.addEdge a b)) V₀ T₁ sL₀ sR₀ (e₀ + 1) hops hV₀ hne hL hR hT₁_card hinv₁
      exact ⟨Vfin, Tfin, h1, h2, h3, h4, by simp only [countEdgeOps]; omega, h6⟩
    | delEdge a b =>
      let T₁ : Finset (V₁ × V₂) :=
        match a.1, b.1 with
        | .inl u, .inr v => insert (u, v) T₀
        | .inr v, .inl u => insert (u, v) T₀
        | _, _ => T₀
      have hT₁_card : T₁.card ≤ e₀ + 1 := by
        dsimp only [T₁]
        cases a.1 <;> cases b.1
        · exact he.trans (Nat.le_succ _)
        · exact (Finset.card_insert_le _ _).trans (by omega)
        · exact (Finset.card_insert_le _ _).trans (by omega)
        · exact he.trans (Nat.le_succ _)
      have hT₀_sub : T₀ ⊆ T₁ := by
        dsimp only [T₁]
        cases a.1 <;> cases b.1 <;>
          first | exact Finset.Subset.refl _ | exact Finset.subset_insert _ _
      have hinv₁ : ∀ u : V₁, ∀ v : V₂, (u, v) ∉ T₁ →
          (G.Adj (.inl u) (.inr v) →
            ∃ x ∈ (applyOp st₀ (.delEdge a b)).verts, ∃ y ∈ (applyOp st₀ (.delEdge a b)).verts,
              x.1 = .inl u ∧ y.1 = .inr v ∧ (applyOp st₀ (.delEdge a b)).adj.Adj x y) ∧
          (¬G.Adj (.inl u) (.inr v) →
            ∀ x ∈ (applyOp st₀ (.delEdge a b)).verts, ∀ y ∈ (applyOp st₀ (.delEdge a b)).verts,
              x.1 = .inl u → y.1 = .inr v → ¬(applyOp st₀ (.delEdge a b)).adj.Adj x y) := by
        intro u v huv
        have huv₀ : (u, v) ∉ T₀ := fun h => huv (hT₀_sub h)
        obtain ⟨hpos, hneg⟩ := hinv u v huv₀
        refine ⟨fun hadj => ?_, fun hnad x hx y hy hxu hyv hxy =>
          hneg hnad x hx y hy hxu hyv hxy.1⟩
        obtain ⟨x, hx, y, hy, hxu, hyv, hxy⟩ := hpos hadj
        refine ⟨x, hx, y, hy, hxu, hyv, hxy, ?_⟩
        rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · apply huv
          dsimp only [T₁]
          rw [hxu, hyv]
          exact Finset.mem_insert_self _ _
        · apply huv
          dsimp only [T₁]
          rw [hxu, hyv]
          exact Finset.mem_insert_self _ _
      obtain ⟨Vfin, Tfin, h1, h2, h3, h4, h5, h6⟩ :=
        ih (applyOp st₀ (.delEdge a b)) V₀ T₁ sL₀ sR₀ (e₀ + 1) hops hV₀ hne hL hR hT₁_card hinv₁
      exact ⟨Vfin, Tfin, h1, h2, h3, h4, by simp only [countEdgeOps]; omega, h6⟩
    | split z S₁ S₂ =>
      let z₁ : Copy (V₁ ⊕ V₂) := (z.1, st₀.fresh)
      let z₂ : Copy (V₁ ⊕ V₂) := (z.1, st₀.fresh + 1)
      let V₁' : Finset (Copy (V₁ ⊕ V₂)) := insert z₁ (insert z₂ (V₀.erase z))
      have hz_mem : z ∈ V₀ := (hV₀ z).mpr hop.1
      have hz₁_not : z₁ ∉ V₀ := fun hm =>
        (Nat.lt_irrefl _) (st₀.lt_fresh z.1 st₀.fresh ((hV₀ z₁).mp hm))
      have hz₂_not : z₂ ∉ V₀ := fun hm => by
        have := st₀.lt_fresh z.1 (st₀.fresh + 1) ((hV₀ z₂).mp hm); omega
      have hz₁₂ : z₁ ≠ z₂ := fun h => by
        have := congrArg Prod.snd h; dsimp only [z₁, z₂] at this; omega
      have hV₁' : ∀ x, x ∈ V₁' ↔ x ∈ (applyOp st₀ (.split z S₁ S₂)).verts := by
        intro x
        simp only [V₁', Finset.mem_insert, Finset.mem_erase, hV₀, applyOp_split_verts,
          Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
        tauto
      have hcard_filt : ∀ w : V₁ ⊕ V₂,
          (V₁'.filter fun x => x.1 = w).card =
            (V₀.filter fun x => x.1 = w).card + if w = z.1 then 1 else 0 := by
        intro w
        by_cases hw : w = z.1
        · subst hw
          have heq : (V₁'.filter fun x => x.1 = z.1) =
              insert z₁ (insert z₂ ((V₀.filter fun x => x.1 = z.1).erase z)) := by
            ext x
            simp only [V₁', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, z₁, z₂]
            constructor
            · rintro ⟨rfl | rfl | ⟨hne, hx⟩, hxw⟩
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr ⟨hne, hx, hxw⟩)
            · rintro (rfl | rfl | ⟨hne, hx, hxw⟩)
              · exact ⟨Or.inl rfl, rfl⟩
              · exact ⟨Or.inr (Or.inl rfl), rfl⟩
              · exact ⟨Or.inr (Or.inr ⟨hne, hx⟩), hxw⟩
          rw [heq, ite_eq_left rfl]
          have hz_f : z ∈ V₀.filter fun x => x.1 = z.1 := Finset.mem_filter.mpr ⟨hz_mem, rfl⟩
          have hz₁_f : z₁ ∉ insert z₂ ((V₀.filter fun x => x.1 = z.1).erase z) := by
            simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_filter]
            rintro (h | ⟨_, hm, _⟩)
            · exact hz₁₂ h
            · exact hz₁_not hm
          have hz₂_f : z₂ ∉ (V₀.filter fun x => x.1 = z.1).erase z := fun hm =>
            hz₂_not (Finset.mem_filter.mp (Finset.mem_of_mem_erase hm)).1
          rw [Finset.card_insert_of_notMem hz₁_f, Finset.card_insert_of_notMem hz₂_f,
            Finset.card_erase_of_mem hz_f]
          have hpos : 1 ≤ (V₀.filter fun x => x.1 = z.1).card := Finset.card_pos.mpr ⟨z, hz_f⟩
          omega
        · rw [ite_eq_right hw, Nat.add_zero]
          congr 1
          ext x
          simp only [V₁', Finset.mem_filter, Finset.mem_insert, Finset.mem_erase, z₁, z₂]
          constructor
          · rintro ⟨rfl | rfl | ⟨_, hx⟩, hxw⟩
            · exact absurd hxw.symm hw
            · exact absurd hxw.symm hw
            · exact ⟨hx, hxw⟩
          · rintro ⟨hx, hxw⟩
            refine ⟨Or.inr (Or.inr ⟨?_, hx⟩), hxw⟩
            rintro rfl
            exact hw hxw.symm
      have hne₁ : ∀ w : V₁ ⊕ V₂, (V₁'.filter fun x => x.1 = w).Nonempty := by
        intro w
        rw [← Finset.card_pos, hcard_filt w]
        have := Finset.card_pos.mpr (hne w)
        omega
      have hL₁ : ∑ u : V₁, ((V₁'.filter fun x => x.1 = .inl u).card - 1) =
          sL₀ + if z.1.isLeft then 1 else 0 := by
        cases hz1 : z.1 with
        | inl u₀ =>
          have hsum : ∀ u : V₁, ((V₁'.filter fun x => x.1 = .inl u).card - 1) =
              ((V₀.filter fun x => x.1 = .inl u).card - 1) + if u = u₀ then 1 else 0 := by
            intro u
            rw [hcard_filt (.inl u), hz1]
            have hpos := Finset.card_pos.mpr (hne (.inl u))
            by_cases hu : u = u₀
            · subst hu; simp only [↓reduceIte]; omega
            · have hne' : (Sum.inl u : V₁ ⊕ V₂) ≠ Sum.inl u₀ := fun h => hu (Sum.inl.inj h)
              simp only [ite_eq_right hu, ite_eq_right hne', Nat.add_zero]
          simp_rw [hsum, Finset.sum_add_distrib, hL, Finset.sum_ite_eq', Finset.mem_univ]
          simp
        | inr v₀ =>
          simp only [Sum.isLeft_inr, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
          rw [← hL]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [hcard_filt (.inl u), hz1]
          simp
      have hR₁ : ∑ v : V₂, ((V₁'.filter fun x => x.1 = .inr v).card - 1) =
          sR₀ + if z.1.isLeft then 0 else 1 := by
        cases hz1 : z.1 with
        | inl u₀ =>
          simp only [Sum.isLeft_inl, ↓reduceIte, Nat.add_zero]
          rw [← hR]
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [hcard_filt (.inr v), hz1]
          simp
        | inr v₀ =>
          have hsum : ∀ v : V₂, ((V₁'.filter fun x => x.1 = .inr v).card - 1) =
              ((V₀.filter fun x => x.1 = .inr v).card - 1) + if v = v₀ then 1 else 0 := by
            intro v
            rw [hcard_filt (.inr v), hz1]
            have hpos := Finset.card_pos.mpr (hne (.inr v))
            by_cases hv : v = v₀
            · subst hv; simp only [↓reduceIte]; omega
            · have hne' : (Sum.inr v : V₁ ⊕ V₂) ≠ Sum.inr v₀ := fun h => hv (Sum.inr.inj h)
              simp only [ite_eq_right hv, ite_eq_right hne', Nat.add_zero]
          simp_rw [hsum, Finset.sum_add_distrib, hR, Finset.sum_ite_eq', Finset.mem_univ]
          simp
      have hinv₁ : ∀ u : V₁, ∀ v : V₂, (u, v) ∉ T₀ →
          (G.Adj (.inl u) (.inr v) →
            ∃ x ∈ (applyOp st₀ (.split z S₁ S₂)).verts,
            ∃ y ∈ (applyOp st₀ (.split z S₁ S₂)).verts,
              x.1 = .inl u ∧ y.1 = .inr v ∧ (applyOp st₀ (.split z S₁ S₂)).adj.Adj x y) ∧
          (¬G.Adj (.inl u) (.inr v) →
            ∀ x ∈ (applyOp st₀ (.split z S₁ S₂)).verts,
            ∀ y ∈ (applyOp st₀ (.split z S₁ S₂)).verts,
              x.1 = .inl u → y.1 = .inr v → ¬(applyOp st₀ (.split z S₁ S₂)).adj.Adj x y) := by
        intro u v huv
        obtain ⟨hpos, hneg⟩ := hinv u v huv
        have hcov : ∀ w, w ∈ S₁ ∨ w ∈ S₂ ↔ st₀.adj.Adj z w := fun w => by
          have := Set.ext_iff.mp hop.2.1 w
          simpa only [Set.mem_union, SimpleGraph.mem_neighborSet] using this
        refine ⟨fun hadj => ?_, fun hnad x hx y hy hxu hyv hxy => ?_⟩
        · obtain ⟨x, hx, y, hy, hxu, hyv, hxy⟩ := hpos hadj
          by_cases hxz : x = z
          · subst hxz
            have hyz : y ≠ x := hxy.ne.symm
            rcases (hcov y).mpr hxy with hy1 | hy2
            · exact ⟨z₁, Or.inr (Or.inl rfl), y, Or.inl ⟨hy, hyz⟩, hxu, hyv,
                Or.inr (Or.inl ⟨rfl, ⟨hy, hyz⟩, hy1⟩)⟩
            · exact ⟨z₂, Or.inr (Or.inr rfl), y, Or.inl ⟨hy, hyz⟩, hxu, hyv,
                Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ⟨hy, hyz⟩, hy2⟩)))⟩
          · by_cases hyz : y = z
            · subst hyz
              rcases (hcov x).mpr hxy.symm with hx1 | hx2
              · exact ⟨x, Or.inl ⟨hx, hxz⟩, z₁, Or.inr (Or.inl rfl), hxu, hyv,
                  Or.inr (Or.inr (Or.inl ⟨rfl, ⟨hx, hxz⟩, hx1⟩))⟩
              · exact ⟨x, Or.inl ⟨hx, hxz⟩, z₂, Or.inr (Or.inr rfl), hxu, hyv,
                  Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ⟨hx, hxz⟩, hx2⟩)))⟩
            · exact ⟨x, Or.inl ⟨hx, hxz⟩, y, Or.inl ⟨hy, hyz⟩, hxu, hyv,
                Or.inl ⟨⟨hx, hxz⟩, ⟨hy, hyz⟩, hxy⟩⟩
        · rcases hxy with ⟨⟨hx', _⟩, ⟨hy', _⟩, hxy'⟩ | ⟨rfl, ⟨hy', _⟩, hy1⟩ |
              ⟨rfl, ⟨hx', _⟩, hx1⟩ | ⟨rfl, ⟨hy', _⟩, hy2⟩ | ⟨rfl, ⟨hx', _⟩, hx2⟩
          · exact hneg hnad x hx' y hy' hxu hyv hxy'
          · exact hneg hnad z hop.1 y hy' hxu hyv ((hcov y).mp (Or.inl hy1))
          · exact hneg hnad x hx' z hop.1 hxu hyv ((hcov x).mp (Or.inl hx1)).symm
          · exact hneg hnad z hop.1 y hy' hxu hyv ((hcov y).mp (Or.inr hy2))
          · exact hneg hnad x hx' z hop.1 hxu hyv ((hcov x).mp (Or.inr hx2)).symm
      obtain ⟨Vfin, Tfin, h1, h2, h3, h4, h5, h6⟩ :=
        ih (applyOp st₀ (.split z S₁ S₂)) V₁' T₀
          (sL₀ + if z.1.isLeft then 1 else 0) (sR₀ + if z.1.isLeft then 0 else 1) e₀
          hops hV₁' hne₁ hL₁ hR₁ he hinv₁
      refine ⟨Vfin, Tfin, h1, ?_, ?_, ?_, h5, h6⟩
      · simp only [countSplitsLeft]; omega
      · simp only [countSplitsRight]; omega
      · intro hm
        have hleft := hop.2.2 hm
        simp only [countSplitsRight, hleft, ↓reduceIte, Nat.zero_add]
        exact h4 hm

/-- **Lower bound (`exists_assign_of_yes`)**: every yes-instance `(G, k)` of BEVS or BEOVS induces
a biclique cover assignment of cost at most `k` respecting `mode`. -/
theorem exists_assign_of_yes [Fintype V₁] [Fintype V₂]
    {mode : SplitMode} {G : SimpleGraph (V₁ ⊕ V₂)} (hbip : IsBipartitePartition G) {k : ℕ}
    (hyes : IsYesInstance mode G k) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (A : BicliqueAssign V₁ V₂ ι),
      A.RespectsMode mode ∧ assignCost G A ≤ k := by
  classical
  obtain ⟨σ, ⟨hlen, hval, _⟩, _, hcomp_bic⟩ := lem_noconversion hbip hyes
  let st := applySeq (GraphState.ofSimpleGraph G) σ
  obtain ⟨Vfin, touched, hVfin, hL_eq, hR_eq, hmode_R, hT_card, hT_inv⟩ := track_editSeq σ hval
  have _ : Finite st.verts := (finite_verts_applySeq G σ).to_subtype
  let _ : Fintype st.verts := Fintype.ofFinite _
  let _ : Fintype st.toSimpleGraph.ConnectedComponent := Fintype.ofFinite _
  let eComp := Fintype.equivFin st.toSimpleGraph.ConnectedComponent
  let ι := Fin (Fintype.card st.toSimpleGraph.ConnectedComponent)
  let leftSets : V₁ → Finset ι := fun u =>
    (Vfin.filter fun x => x.1 = .inl u).biUnion fun x =>
      if hx : x ∈ st.verts then {eComp (st.toSimpleGraph.connectedComponentMk ⟨x, hx⟩)} else ∅
  let rightSets : V₂ → Finset ι := fun v =>
    (Vfin.filter fun x => x.1 = .inr v).biUnion fun x =>
      if hx : x ∈ st.verts then {eComp (st.toSimpleGraph.connectedComponentMk ⟨x, hx⟩)} else ∅
  have hmem_left : ∀ u j, j ∈ leftSets u ↔
      ∃ x, ∃ hx : x ∈ st.verts, x.1 = .inl u ∧
        eComp (st.toSimpleGraph.connectedComponentMk ⟨x, hx⟩) = j := by
    intro u j
    simp only [leftSets, Finset.mem_biUnion, Finset.mem_filter, hVfin]
    constructor
    · rintro ⟨x, ⟨hx, hxu⟩, hj⟩
      rw [dite_eq_left hx, Finset.mem_singleton] at hj
      exact ⟨x, hx, hxu, hj.symm⟩
    · rintro ⟨x, hx, hxu, rfl⟩
      exact ⟨x, ⟨hx, hxu⟩, by rw [dite_eq_left hx]; exact Finset.mem_singleton_self _⟩
  have hmem_right : ∀ v j, j ∈ rightSets v ↔
      ∃ y, ∃ hy : y ∈ st.verts, y.1 = .inr v ∧
        eComp (st.toSimpleGraph.connectedComponentMk ⟨y, hy⟩) = j := by
    intro v j
    simp only [rightSets, Finset.mem_biUnion, Finset.mem_filter, hVfin]
    constructor
    · rintro ⟨y, ⟨hy, hyv⟩, hj⟩
      rw [dite_eq_left hy, Finset.mem_singleton] at hj
      exact ⟨y, hy, hyv, hj.symm⟩
    · rintro ⟨y, hy, hyv, rfl⟩
      exact ⟨y, ⟨hy, hyv⟩, by rw [dite_eq_left hy]; exact Finset.mem_singleton_self _⟩
  let A : BicliqueAssign V₁ V₂ ι :=
    { leftSets := leftSets
      rightSets := rightSets
      left_nonempty := fun u => by
        obtain ⟨x, hx, hxu⟩ := exists_copy_applySeq G σ (.inl u)
        exact ⟨eComp (st.toSimpleGraph.connectedComponentMk ⟨x, hx⟩),
          (hmem_left u _).mpr ⟨x, hx, hxu, rfl⟩⟩
      right_nonempty := fun v => by
        obtain ⟨y, hy, hyv⟩ := exists_copy_applySeq G σ (.inr v)
        exact ⟨eComp (st.toSimpleGraph.connectedComponentMk ⟨y, hy⟩),
          (hmem_right v _).mpr ⟨y, hy, hyv, rfl⟩⟩ }
  have hcard_L : ∀ u : V₁, (A.leftSets u).card ≤ (Vfin.filter fun x => x.1 = .inl u).card := by
    intro u
    calc (A.leftSets u).card
        ≤ ∑ x ∈ Vfin.filter fun x => x.1 = .inl u,
            (if hx : x ∈ st.verts then ({eComp (st.toSimpleGraph.connectedComponentMk ⟨x, hx⟩)} :
              Finset ι) else ∅).card := Finset.card_biUnion_le
      _ ≤ ∑ _x ∈ Vfin.filter fun x => x.1 = .inl u, 1 := Finset.sum_le_sum fun x _ => by
          split_ifs <;> simp
      _ = (Vfin.filter fun x => x.1 = .inl u).card := by simp
  have hcard_R : ∀ v : V₂, (A.rightSets v).card ≤ (Vfin.filter fun x => x.1 = .inr v).card := by
    intro v
    calc (A.rightSets v).card
        ≤ ∑ y ∈ Vfin.filter fun x => x.1 = .inr v,
            (if hy : y ∈ st.verts then ({eComp (st.toSimpleGraph.connectedComponentMk ⟨y, hy⟩)} :
              Finset ι) else ∅).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ Vfin.filter fun x => x.1 = .inr v, 1 := Finset.sum_le_sum fun y _ => by
          split_ifs <;> simp
      _ = (Vfin.filter fun x => x.1 = .inr v).card := by simp
  have hmode : A.RespectsMode mode := by
    intro hm v
    have h0 : countSplitsRight σ = 0 := hmode_R hm
    rw [← hR_eq] at h0
    have hv0 : (Vfin.filter fun x => x.1 = .inr v).card - 1 = 0 :=
      (Finset.sum_eq_zero_iff.mp h0) v (Finset.mem_univ v)
    have hpos : 1 ≤ (A.rightSets v).card := Finset.card_pos.mpr (A.right_nonempty v)
    have hle := hcard_R v
    omega
  have hSL : splitCostLeft A ≤ countSplitsLeft σ := by
    rw [← hL_eq]
    exact Finset.sum_le_sum fun u _ => Nat.sub_le_sub_right (hcard_L u) 1
  have hSR : splitCostRight A ≤ countSplitsRight σ := by
    rw [← hR_eq]
    exact Finset.sum_le_sum fun v _ => Nat.sub_le_sub_right (hcard_R v) 1
  have hInter_iff : ∀ u v, (A.leftSets u ∩ A.rightSets v).Nonempty ↔
      ∃ x ∈ st.verts, ∃ y ∈ st.verts, x.1 = .inl u ∧ y.1 = .inr v ∧ st.adj.Adj x y := by
    intro u v
    constructor
    · rintro ⟨j, hj⟩
      rw [Finset.mem_inter] at hj
      obtain ⟨x, hx, hxu, hjx⟩ := (hmem_left u j).mp hj.1
      obtain ⟨y, hy, hyv, hjy⟩ := (hmem_right v j).mp hj.2
      have hce : st.toSimpleGraph.connectedComponentMk ⟨x, hx⟩ =
          st.toSimpleGraph.connectedComponentMk ⟨y, hy⟩ := eComp.injective (hjx.trans hjy.symm)
      let c := st.toSimpleGraph.connectedComponentMk ⟨x, hx⟩
      have hx_c : (⟨x, hx⟩ : st.verts) ∈ c.supp := rfl
      have hy_c : (⟨y, hy⟩ : st.verts) ∈ c.supp := hce.symm
      have hbic_c := (hcomp_bic c).2.2 ⟨⟨x, hx⟩, hx_c⟩ ⟨⟨y, hy⟩, hy_c⟩
      refine ⟨x, hx, y, hy, hxu, hyv, hbic_c.mpr (Or.inl ⟨?_, ?_⟩)⟩
      · change x.1.isLeft = true; rw [hxu]; rfl
      · change y.1.isLeft = false; rw [hyv]; rfl
    · rintro ⟨x, hx, y, hy, hxu, hyv, hxy⟩
      have hce : st.toSimpleGraph.connectedComponentMk ⟨x, hx⟩ =
          st.toSimpleGraph.connectedComponentMk ⟨y, hy⟩ :=
        ConnectedComponent.sound (SimpleGraph.Adj.reachable hxy)
      refine ⟨eComp (st.toSimpleGraph.connectedComponentMk ⟨x, hx⟩), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
      · exact (hmem_left u _).mpr ⟨x, hx, hxu, rfl⟩
      · exact (hmem_right v _).mpr ⟨y, hy, hyv, congrArg eComp hce.symm⟩
  have hE : edgeCost G A ≤ countEdgeOps σ := by
    have hsub : (Finset.univ.filter fun p : V₁ × V₂ => needsEdgeEdit G A p.1 p.2) ⊆ touched := by
      intro ⟨u, v⟩ hp
      rw [Finset.mem_filter] at hp
      by_contra hnt
      obtain ⟨hpos, hneg⟩ := hT_inv u v hnt
      apply hp.2
      rw [hInter_iff u v]
      exact ⟨hpos, fun ⟨x, hx, y, hy, hxu, hyv, hxy⟩ => by
        by_contra hnad; exact hneg hnad x hx y hy hxu hyv hxy⟩
    have hcard_eq : edgeCost G A =
        (Finset.univ.filter fun p : V₁ × V₂ => needsEdgeEdit G A p.1 p.2).card := by
      simp only [edgeCost, Finset.card_filter]
      rw [← Fintype.sum_prod_type']
    rw [hcard_eq]
    exact (Finset.card_le_card hsub).trans hT_card
  refine ⟨ι, inferInstance, inferInstance, A, hmode, ?_⟩
  have hsum := count_ops_sum σ
  dsimp only [assignCost]
  omega

end BicliqueAssignment

end Papers.arxiv_2505_05213
