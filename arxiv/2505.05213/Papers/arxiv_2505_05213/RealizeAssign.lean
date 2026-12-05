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

public import Papers.arxiv_2505_05213.Structural
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# Biclique-Assignment Realization and Structural Lemma 2 (`arXiv:2505.05213`, Section 3)

This module proves the constructive realization of biclique assignments into edit sequences
(`realize_assign`), the exact equivalence `isYesInstance_iff_exists_assign`, critical independent
set uniformization (`exists_cisUniform_assign_le`), and **Lemma 2 (`lem_cis`,
`main.tex:396-401`)**.
-/

public section

namespace Papers.arxiv_2505_05213

open SimpleGraph

section Realization

variable {V₁ V₂ : Type*}

/-- Boolean indicator for whether pair `(u, v)` disagrees between `G` and assignment `A`. -/
private def edgeEditBool {ι : Type*} [DecidableEq ι] (G : SimpleGraph (V₁ ⊕ V₂))
    [DecidableRel G.Adj] (A : BicliqueAssign V₁ V₂ ι) (p : V₁ × V₂) : Bool :=
  decide (G.Adj (.inl p.1) (.inr p.2)) != decide ((A.leftSets p.1 ∩ A.rightSets p.2).Nonempty)

private theorem edgeEditBool_eq_true_iff {ι : Type*} [DecidableEq ι] (G : SimpleGraph (V₁ ⊕ V₂))
    [DecidableRel G.Adj] (A : BicliqueAssign V₁ V₂ ι) (p : V₁ × V₂) :
    edgeEditBool G A p = true ↔ needsEdgeEdit G A p.1 p.2 := by
  rw [needsEdgeEdit_iff]
  dsimp only [edgeEditBool]
  by_cases h1 : G.Adj (.inl p.1) (.inr p.2) <;>
    by_cases h2 : (A.leftSets p.1 ∩ A.rightSets p.2).Nonempty <;> simp [h1, h2]

/-- Phase 1 of realization: perform all needed edge additions and deletions on the initial copies
`(w, 0)`. -/
private def buildEdgeOps {ι : Type*} [DecidableEq ι] (G : SimpleGraph (V₁ ⊕ V₂))
    [DecidableRel G.Adj] (A : BicliqueAssign V₁ V₂ ι) : List (V₁ × V₂) → EditSeq (V₁ ⊕ V₂)
  | [] => []
  | (u, v) :: ps =>
      if G.Adj (.inl u) (.inr v) then
        if (A.leftSets u ∩ A.rightSets v).Nonempty then
          buildEdgeOps G A ps
        else
          .delEdge (.inl u, 0) (.inr v, 0) :: buildEdgeOps G A ps
      else
        if (A.leftSets u ∩ A.rightSets v).Nonempty then
          .addEdge (.inl u, 0) (.inr v, 0) :: buildEdgeOps G A ps
        else
          buildEdgeOps G A ps

private theorem buildEdgeOps_spec {ι : Type*} [DecidableEq ι]
    {mode : SplitMode} {G : SimpleGraph (V₁ ⊕ V₂)} [DecidableRel G.Adj]
    (A : BicliqueAssign V₁ V₂ ι) :
    ∀ (ps : List (V₁ × V₂)) (st : GraphState (V₁ ⊕ V₂)),
      ps.Nodup →
      st.verts = {x | x.2 = 0} →
      (∀ u v, st.adj.Adj u v → u.1.isLeft ≠ v.1.isLeft) →
      (∀ u v, (u, v) ∈ ps → (st.adj.Adj (.inl u, 0) (.inr v, 0) ↔ G.Adj (.inl u) (.inr v))) →
      let σ := buildEdgeOps G A ps
      let st' := applySeq st σ
      EditSeq.Valid mode st σ ∧
      σ.length = (ps.filter (edgeEditBool G A)).length ∧
      st'.verts = st.verts ∧
      st'.fresh = st.fresh ∧
      (∀ u v, st'.adj.Adj u v → u.1.isLeft ≠ v.1.isLeft) ∧
      (∀ u v, (u, v) ∈ ps →
        (st'.adj.Adj (.inl u, 0) (.inr v, 0) ↔ (A.leftSets u ∩ A.rightSets v).Nonempty)) ∧
      (∀ u v, (u, v) ∉ ps →
        (st'.adj.Adj (.inl u, 0) (.inr v, 0) ↔ st.adj.Adj (.inl u, 0) (.inr v, 0))) := by
  intro ps
  induction ps with
  | nil =>
    intro st _ _ hbip _
    refine ⟨trivial, rfl, rfl, rfl, hbip, fun _ _ h => absurd h List.not_mem_nil,
      fun _ _ _ => Iff.rfl⟩
  | cons p ps ih =>
    rcases p with ⟨u₀, v₀⟩
    intro st hnodup hverts hbip hagree
    rw [List.nodup_cons] at hnodup
    obtain ⟨hnotmem, hnodup'⟩ := hnodup
    have hmem_u₀ : (Sum.inl u₀, 0) ∈ st.verts := by rw [hverts]; rfl
    have hmem_v₀ : (Sum.inr v₀, 0) ∈ st.verts := by rw [hverts]; rfl
    have hne_uv : ((Sum.inl u₀, 0) : Copy (V₁ ⊕ V₂)) ≠ (Sum.inr v₀, 0) := by
      intro h; exact Sum.inl_ne_inr (congrArg Prod.fst h)
    dsimp only [buildEdgeOps]
    by_cases hadj : G.Adj (.inl u₀) (.inr v₀)
    · rw [ite_eq_left hadj]
      by_cases hinter : (A.leftSets u₀ ∩ A.rightSets v₀).Nonempty
      · rw [ite_eq_left hinter]
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih st hnodup' hverts hbip fun u v hp =>
          hagree u v (List.mem_cons_of_mem _ hp)
        have hb : edgeEditBool G A (u₀, v₀) = false := by
          simp [edgeEditBool, hadj, hinter]
        refine ⟨h1, ?_, h3, h4, h5, fun u v hp => ?_, fun u v hnp => ?_⟩
        · rw [List.filter_cons_of_neg (by simp [hb])]; exact h2
        · rcases List.mem_cons.mp hp with hEq | hp'
          · cases hEq
            rw [h7 u₀ v₀ hnotmem, hagree u₀ v₀ (List.mem_cons_self ..)]
            exact iff_of_true hadj hinter
          · exact h6 u v hp'
        · exact h7 u v fun h => hnp (List.mem_cons_of_mem _ h)
      · rw [ite_eq_right hinter]
        let st₁ := applyOp st (.delEdge (.inl u₀, 0) (.inr v₀, 0))
        have hbip₁ : ∀ a b, st₁.adj.Adj a b → a.1.isLeft ≠ b.1.isLeft :=
          fun a b h => hbip a b h.1
        have hnot_pair : ∀ {u : V₁} {v : V₂}, (u, v) ≠ (u₀, v₀) →
            ¬(((((Sum.inl u : V₁ ⊕ V₂), 0) = (Sum.inl u₀, 0)) ∧
                (((Sum.inr v : V₁ ⊕ V₂), 0) = (Sum.inr v₀, 0))) ∨
              ((((Sum.inl u : V₁ ⊕ V₂), 0) = (Sum.inr v₀, 0)) ∧
                (((Sum.inr v : V₁ ⊕ V₂), 0) = (Sum.inl u₀, 0)))) := by
          intro u v hne
          rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
          · exact hne (Prod.ext (Sum.inl.inj (congrArg Prod.fst h1))
              (Sum.inr.inj (congrArg Prod.fst h2)))
          · exact Sum.inl_ne_inr (congrArg Prod.fst h1)
        have hagree₁ : ∀ u v, (u, v) ∈ ps →
            (st₁.adj.Adj (.inl u, 0) (.inr v, 0) ↔ G.Adj (.inl u) (.inr v)) := by
          intro u v hp
          have hne : (u, v) ≠ (u₀, v₀) := fun h => hnotmem (h ▸ hp)
          change (st.adj.Adj _ _ ∧ _) ↔ _
          rw [and_iff_left (hnot_pair hne)]
          exact hagree u v (List.mem_cons_of_mem _ hp)
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih st₁ hnodup' hverts hbip₁ hagree₁
        have hb : edgeEditBool G A (u₀, v₀) = true := by
          simp [edgeEditBool, hadj, hinter]
        refine ⟨⟨⟨hmem_u₀, hmem_v₀, hne_uv⟩, h1⟩, ?_, h3, h4, h5, fun u v hp => ?_,
            fun u v hnp => ?_⟩
        · rw [List.filter_cons_of_pos hb, List.length_cons, List.length_cons, h2]
        · rcases List.mem_cons.mp hp with hEq | hp'
          · cases hEq
            rw [applySeq_cons, h7 u₀ v₀ hnotmem]
            exact iff_of_false (fun h => h.2 (Or.inl ⟨rfl, rfl⟩)) hinter
          · exact h6 u v hp'
        · have hne : (u, v) ≠ (u₀, v₀) := fun h => hnp (h ▸ List.mem_cons_self ..)
          rw [applySeq_cons, h7 u v fun h => hnp (List.mem_cons_of_mem _ h)]
          change (st.adj.Adj _ _ ∧ _) ↔ _
          exact and_iff_left (hnot_pair hne)
    · rw [ite_eq_right hadj]
      by_cases hinter : (A.leftSets u₀ ∩ A.rightSets v₀).Nonempty
      · rw [ite_eq_left hinter]
        let st₁ := applyOp st (.addEdge (.inl u₀, 0) (.inr v₀, 0))
        have hbip₁ : ∀ a b, st₁.adj.Adj a b → a.1.isLeft ≠ b.1.isLeft := by
          intro a b h
          rcases h with h | ⟨_, _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact hbip a b h
          · simp
          · simp
        have hnot_pair : ∀ {u : V₁} {v : V₂}, (u, v) ≠ (u₀, v₀) →
            ¬(((((Sum.inl u : V₁ ⊕ V₂), 0) = (Sum.inl u₀, 0)) ∧
                (((Sum.inr v : V₁ ⊕ V₂), 0) = (Sum.inr v₀, 0))) ∨
              ((((Sum.inl u : V₁ ⊕ V₂), 0) = (Sum.inr v₀, 0)) ∧
                (((Sum.inr v : V₁ ⊕ V₂), 0) = (Sum.inl u₀, 0)))) := by
          intro u v hne
          rintro (⟨h1, h2⟩ | ⟨h1, _⟩)
          · exact hne (Prod.ext (Sum.inl.inj (congrArg Prod.fst h1))
              (Sum.inr.inj (congrArg Prod.fst h2)))
          · exact Sum.inl_ne_inr (congrArg Prod.fst h1)
        have hagree₁ : ∀ u v, (u, v) ∈ ps →
            (st₁.adj.Adj (.inl u, 0) (.inr v, 0) ↔ G.Adj (.inl u) (.inr v)) := by
          intro u v hp
          have hne : (u, v) ≠ (u₀, v₀) := fun h => hnotmem (h ▸ hp)
          change (st.adj.Adj _ _ ∨ _) ↔ _
          have hor : (st.adj.Adj (.inl u, 0) (.inr v, 0) ∨
              (Sum.inl u₀, 0) ∈ st.verts ∧ (Sum.inr v₀, 0) ∈ st.verts ∧
                ((Sum.inl u₀, 0) : Copy (V₁ ⊕ V₂)) ≠ (Sum.inr v₀, 0) ∧
                (((((Sum.inl u : V₁ ⊕ V₂), 0) = (Sum.inl u₀, 0)) ∧
                  (((Sum.inr v : V₁ ⊕ V₂), 0) = (Sum.inr v₀, 0))) ∨
                 ((((Sum.inl u : V₁ ⊕ V₂), 0) = (Sum.inr v₀, 0)) ∧
                  (((Sum.inr v : V₁ ⊕ V₂), 0) = (Sum.inl u₀, 0))))) ↔
              st.adj.Adj (.inl u, 0) (.inr v, 0) :=
            ⟨fun h => h.elim id fun h' => absurd h'.2.2.2 (hnot_pair hne), Or.inl⟩
          exact hor.trans (hagree u v (List.mem_cons_of_mem _ hp))
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := ih st₁ hnodup' hverts hbip₁ hagree₁
        have hb : edgeEditBool G A (u₀, v₀) = true := by
          simp [edgeEditBool, hadj, hinter]
        refine ⟨⟨⟨hmem_u₀, hmem_v₀, hne_uv⟩, h1⟩, ?_, h3, h4, h5, fun u v hp => ?_,
            fun u v hnp => ?_⟩
        · rw [List.filter_cons_of_pos hb, List.length_cons, List.length_cons, h2]
        · rcases List.mem_cons.mp hp with hEq | hp'
          · cases hEq
            rw [applySeq_cons, h7 u₀ v₀ hnotmem]
            exact iff_of_true (Or.inr ⟨hmem_u₀, hmem_v₀, hne_uv, Or.inl ⟨rfl, rfl⟩⟩) hinter
          · exact h6 u v hp'
        · have hne : (u, v) ≠ (u₀, v₀) := fun h => hnp (h ▸ List.mem_cons_self ..)
          rw [applySeq_cons, h7 u v fun h => hnp (List.mem_cons_of_mem _ h)]
          change (st.adj.Adj _ _ ∨ _) ↔ _
          exact ⟨fun h => h.elim id fun h' => absurd h'.2.2.2 (hnot_pair hne), Or.inl⟩
      · rw [ite_eq_right hinter]
        obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
          ih st hnodup' hverts hbip fun u v hp => hagree u v (List.mem_cons_of_mem _ hp)
        have hb : edgeEditBool G A (u₀, v₀) = false := by
          simp [edgeEditBool, hadj, hinter]
        refine ⟨h1, ?_, h3, h4, h5, fun u v hp => ?_, fun u v hnp => ?_⟩
        · rw [List.filter_cons_of_neg (by simp [hb])]; exact h2
        · rcases List.mem_cons.mp hp with hEq | hp'
          · cases hEq
            rw [h7 u₀ v₀ hnotmem, hagree u₀ v₀ (List.mem_cons_self ..)]
            exact iff_of_false hadj hinter
          · exact h6 u v hp'
        · exact h7 u v fun h => hnp (List.mem_cons_of_mem _ h)

/-- Target-set invariant for Phase 2 (splitting copies down to singleton target bicliques). -/
private structure TargetInv [Fintype V₁] [Fintype V₂] {ι : Type*} [DecidableEq ι]
    (mode : SplitMode) (A : BicliqueAssign V₁ V₂ ι) (st : GraphState (V₁ ⊕ V₂))
    (Vfin : Finset (Copy (V₁ ⊕ V₂))) (target : Copy (V₁ ⊕ V₂) → Finset ι) : Prop where
  verts_eq : ∀ x, x ∈ Vfin ↔ x ∈ st.verts
  nonempty : ∀ x ∈ Vfin, (target x).Nonempty
  mode_ok : mode = .oneSided → ∀ x ∈ Vfin, x.1.isLeft = false → (target x).card = 1
  disj_copies : ∀ x ∈ Vfin, ∀ y ∈ Vfin, x ≠ y → x.1 = y.1 → Disjoint (target x) (target y)
  union_left : ∀ u : V₁, ∀ j : ι,
    j ∈ A.leftSets u ↔ ∃ x ∈ Vfin, x.1 = .inl u ∧ j ∈ target x
  union_right : ∀ v : V₂, ∀ j : ι,
    j ∈ A.rightSets v ↔ ∃ x ∈ Vfin, x.1 = .inr v ∧ j ∈ target x
  adj_iff : ∀ x ∈ Vfin, ∀ y ∈ Vfin,
    st.adj.Adj x y ↔ x.1.isLeft ≠ y.1.isLeft ∧ (target x ∩ target y).Nonempty

/-- Phase 2 of realization: split all copies with `|(target x)| ≥ 2` in `∑ x, (|target x| - 1)`
steps while maintaining `TargetInv`. -/
private theorem split_to_singletons [Fintype V₁] [Fintype V₂]
    {ι : Type*} [DecidableEq ι] {mode : SplitMode} (A : BicliqueAssign V₁ V₂ ι) :
    ∀ (m : ℕ) (st : GraphState (V₁ ⊕ V₂)) (Vfin : Finset (Copy (V₁ ⊕ V₂)))
      (target : Copy (V₁ ⊕ V₂) → Finset ι),
      TargetInv mode A st Vfin target →
      ∑ x ∈ Vfin, ((target x).card - 1) = m →
      ∃ (σ : EditSeq (V₁ ⊕ V₂)) (Vfin' : Finset (Copy (V₁ ⊕ V₂)))
        (target' : Copy (V₁ ⊕ V₂) → Finset ι),
        σ.length = m ∧
        EditSeq.Valid mode st σ ∧
        TargetInv mode A (applySeq st σ) Vfin' target' ∧
        ∀ x ∈ Vfin', (target' x).card = 1 := by
  classical
  intro m
  induction m with
  | zero =>
    intro st Vfin target hinv hsum
    refine ⟨[], Vfin, target, rfl, trivial, hinv, fun x hx => ?_⟩
    have h0 : (target x).card - 1 = 0 := (Finset.sum_eq_zero_iff.mp hsum) x hx
    have hpos : 1 ≤ (target x).card := Finset.card_pos.mpr (hinv.nonempty x hx)
    omega
  | succ m ih =>
    intro st Vfin target hinv hsum
    have hex : ∃ x ∈ Vfin, 2 ≤ (target x).card := by
      by_contra hall
      push Not at hall
      have h0 : ∑ x ∈ Vfin, ((target x).card - 1) = 0 :=
        Finset.sum_eq_zero fun x hx => by have := hall x hx; omega
      omega
    obtain ⟨z, hz, hz_card⟩ := hex
    obtain ⟨j₀, hj₀⟩ := hinv.nonempty z hz
    let T₁ : Finset ι := {j₀}
    let T₂ : Finset ι := (target z).erase j₀
    have hT₂_ne : T₂.Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hj₀]; omega
    have hT₁₂_union : T₁ ∪ T₂ = target z := Finset.insert_erase hj₀
    have hT₁₂_disj : Disjoint T₁ T₂ :=
      Finset.disjoint_singleton_left.mpr (Finset.notMem_erase j₀ _)
    let S₁ : Set (Copy (V₁ ⊕ V₂)) :=
      {y | y ∈ st.verts ∧ y.1.isLeft ≠ z.1.isLeft ∧ (T₁ ∩ target y).Nonempty}
    let S₂ : Set (Copy (V₁ ⊕ V₂)) :=
      {y | y ∈ st.verts ∧ y.1.isLeft ≠ z.1.isLeft ∧ (T₂ ∩ target y).Nonempty}
    have hcov : S₁ ∪ S₂ = st.adj.neighborSet z := by
      ext y
      simp only [S₁, S₂, Set.mem_union, Set.mem_ofPred_eq, SimpleGraph.mem_neighborSet]
      constructor
      · rintro (⟨hy, hside, ⟨j, hj⟩⟩ | ⟨hy, hside, ⟨j, hj⟩⟩)
        · rw [Finset.mem_inter] at hj
          have hjz : j ∈ target z := hT₁₂_union ▸ Finset.mem_union_left T₂ hj.1
          exact (hinv.adj_iff z hz y ((hinv.verts_eq y).mpr hy)).mpr
            ⟨Ne.symm hside, ⟨j, Finset.mem_inter.mpr ⟨hjz, hj.2⟩⟩⟩
        · rw [Finset.mem_inter] at hj
          have hjz : j ∈ target z := hT₁₂_union ▸ Finset.mem_union_right T₁ hj.1
          exact (hinv.adj_iff z hz y ((hinv.verts_eq y).mpr hy)).mpr
            ⟨Ne.symm hside, ⟨j, Finset.mem_inter.mpr ⟨hjz, hj.2⟩⟩⟩
      · intro hzy
        have hy : y ∈ st.verts := (st.adj_mem z y hzy).2
        obtain ⟨hside, ⟨j, hj⟩⟩ := (hinv.adj_iff z hz y ((hinv.verts_eq y).mpr hy)).mp hzy
        rw [Finset.mem_inter] at hj
        have hj' : j ∈ T₁ ∪ T₂ := hT₁₂_union.symm ▸ hj.1
        rcases Finset.mem_union.mp hj' with hj1 | hj2
        · exact Or.inl ⟨hy, Ne.symm hside, ⟨j, Finset.mem_inter.mpr ⟨hj1, hj.2⟩⟩⟩
        · exact Or.inr ⟨hy, Ne.symm hside, ⟨j, Finset.mem_inter.mpr ⟨hj2, hj.2⟩⟩⟩
    have hop_valid : (EditOp.split z S₁ S₂).Valid mode st := by
      refine ⟨(hinv.verts_eq z).mp hz, hcov, fun hm => ?_⟩
      cases hzl : z.1.isLeft
      · have h1 := hinv.mode_ok hm z hz hzl
        omega
      · rfl
    let z₁ : Copy (V₁ ⊕ V₂) := (z.1, st.fresh)
    let z₂ : Copy (V₁ ⊕ V₂) := (z.1, st.fresh + 1)
    let st₁ := applyOp st (.split z S₁ S₂)
    let V₁' : Finset (Copy (V₁ ⊕ V₂)) := insert z₁ (insert z₂ (Vfin.erase z))
    let target₁ : Copy (V₁ ⊕ V₂) → Finset ι :=
      fun x => if x = z₁ then T₁ else if x = z₂ then T₂ else target x
    have hz₁_not : z₁ ∉ Vfin := fun hm =>
      (Nat.lt_irrefl _) (st.lt_fresh z.1 st.fresh ((hinv.verts_eq z₁).mp hm))
    have hz₂_not : z₂ ∉ Vfin := fun hm => by
      have := st.lt_fresh z.1 (st.fresh + 1) ((hinv.verts_eq z₂).mp hm); omega
    have hz₁₂ : z₁ ≠ z₂ := fun h => by
      have := congrArg Prod.snd h; dsimp only [z₁, z₂] at this; omega
    have hV₁' : ∀ x, x ∈ V₁' ↔ x ∈ st₁.verts := by
      intro x
      simp only [V₁', Finset.mem_insert, Finset.mem_erase, hinv.verts_eq, st₁, applyOp_split_verts,
        Set.mem_union, Set.mem_sdiff, Set.mem_singleton_iff, Set.mem_insert_iff]
      tauto
    have htarget₁_z₁ : target₁ z₁ = T₁ := ite_eq_left rfl
    have htarget₁_z₂ : target₁ z₂ = T₂ := by
      simp [target₁, hz₁₂.symm]
    have htarget₁_old : ∀ x ∈ Vfin, target₁ x = target x := fun x hx => by
      have h1 : x ≠ z₁ := fun h => hz₁_not (h ▸ hx)
      have h2 : x ≠ z₂ := fun h => hz₂_not (h ▸ hx)
      simp only [target₁, ite_eq_right h1, ite_eq_right h2]
    have hinv₁ : TargetInv mode A st₁ V₁' target₁ := by
      refine ⟨hV₁', ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx
        simp only [V₁', Finset.mem_insert, Finset.mem_erase] at hx
        rcases hx with rfl | rfl | ⟨_, hxm⟩
        · rw [htarget₁_z₁]; exact Finset.singleton_nonempty j₀
        · rw [htarget₁_z₂]; exact hT₂_ne
        · rw [htarget₁_old x hxm]; exact hinv.nonempty x hxm
      · intro hm x hx hxr
        simp only [V₁', Finset.mem_insert, Finset.mem_erase] at hx
        rcases hx with rfl | rfl | ⟨_, hxm⟩
        · exact absurd (hinv.mode_ok hm z hz hxr) (by omega)
        · exact absurd (hinv.mode_ok hm z hz hxr) (by omega)
        · rw [htarget₁_old x hxm]; exact hinv.mode_ok hm x hxm hxr
      · intro x hx y hy hxy h1
        simp only [V₁', Finset.mem_insert, Finset.mem_erase] at hx hy
        rcases hx with rfl | rfl | ⟨hxz, hxm⟩ <;> rcases hy with rfl | rfl | ⟨hyz, hym⟩
        · exact absurd rfl hxy
        · rw [htarget₁_z₁, htarget₁_z₂]; exact hT₁₂_disj
        · rw [htarget₁_z₁, htarget₁_old y hym]
          exact (hinv.disj_copies z hz y hym (Ne.symm hyz) h1).mono_left
            (hT₁₂_union ▸ Finset.subset_union_left)
        · rw [htarget₁_z₂, htarget₁_z₁]; exact hT₁₂_disj.symm
        · exact absurd rfl hxy
        · rw [htarget₁_z₂, htarget₁_old y hym]
          exact (hinv.disj_copies z hz y hym (Ne.symm hyz) h1).mono_left
            (hT₁₂_union ▸ Finset.subset_union_right)
        · rw [htarget₁_old x hxm, htarget₁_z₁]
          exact (hinv.disj_copies x hxm z hz hxz h1).mono_right
            (hT₁₂_union ▸ Finset.subset_union_left)
        · rw [htarget₁_old x hxm, htarget₁_z₂]
          exact (hinv.disj_copies x hxm z hz hxz h1).mono_right
            (hT₁₂_union ▸ Finset.subset_union_right)
        · rw [htarget₁_old x hxm, htarget₁_old y hym]
          exact hinv.disj_copies x hxm y hym hxy h1
      · intro u j
        rw [hinv.union_left u j]
        constructor
        · rintro ⟨x, hx, hxu, hj⟩
          by_cases hxz : x = z
          · subst hxz
            have hj' : j ∈ T₁ ∪ T₂ := hT₁₂_union.symm ▸ hj
            rcases Finset.mem_union.mp hj' with hj1 | hj2
            · exact ⟨z₁, Finset.mem_insert_self _ _, hxu, by rwa [htarget₁_z₁]⟩
            · exact ⟨z₂, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hxu,
                by rwa [htarget₁_z₂]⟩
          · exact ⟨x, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hxz, hx⟩)), hxu, by rwa [htarget₁_old x hx]⟩
        · rintro ⟨x, hx, hxu, hj⟩
          simp only [V₁', Finset.mem_insert, Finset.mem_erase] at hx
          rcases hx with rfl | rfl | ⟨_, hxm⟩
          · rw [htarget₁_z₁] at hj
            exact ⟨z, hz, hxu, hT₁₂_union ▸ Finset.mem_union_left T₂ hj⟩
          · rw [htarget₁_z₂] at hj
            exact ⟨z, hz, hxu, hT₁₂_union ▸ Finset.mem_union_right T₁ hj⟩
          · rw [htarget₁_old x hxm] at hj
            exact ⟨x, hxm, hxu, hj⟩
      · intro v j
        rw [hinv.union_right v j]
        constructor
        · rintro ⟨x, hx, hxv, hj⟩
          by_cases hxz : x = z
          · subst hxz
            have hj' : j ∈ T₁ ∪ T₂ := hT₁₂_union.symm ▸ hj
            rcases Finset.mem_union.mp hj' with hj1 | hj2
            · exact ⟨z₁, Finset.mem_insert_self _ _, hxv, by rwa [htarget₁_z₁]⟩
            · exact ⟨z₂, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), hxv,
                by rwa [htarget₁_z₂]⟩
          · exact ⟨x, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hxz, hx⟩)), hxv, by rwa [htarget₁_old x hx]⟩
        · rintro ⟨x, hx, hxv, hj⟩
          simp only [V₁', Finset.mem_insert, Finset.mem_erase] at hx
          rcases hx with rfl | rfl | ⟨_, hxm⟩
          · rw [htarget₁_z₁] at hj
            exact ⟨z, hz, hxv, hT₁₂_union ▸ Finset.mem_union_left T₂ hj⟩
          · rw [htarget₁_z₂] at hj
            exact ⟨z, hz, hxv, hT₁₂_union ▸ Finset.mem_union_right T₁ hj⟩
          · rw [htarget₁_old x hxm] at hj
            exact ⟨x, hxm, hxv, hj⟩
      · intro x hx y hy
        simp only [V₁', Finset.mem_insert, Finset.mem_erase] at hx hy
        change (splitAdj st z S₁ S₂).Adj x y ↔ _
        rw [splitAdj_iff]
        have hx₁_not : z₁ ∉ st.verts := fun hm => hz₁_not ((hinv.verts_eq z₁).mpr hm)
        have hx₂_not : z₂ ∉ st.verts := fun hm => hz₂_not ((hinv.verts_eq z₂).mpr hm)
        rcases hx with rfl | rfl | ⟨hxz, hxm⟩ <;> rcases hy with rfl | rfl | ⟨hyz, hym⟩
        · constructor
          · rintro (⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩)
            · exact absurd h.1 hx₁_not
            · exact absurd h.1 hx₁_not
            · exact absurd h.1 hx₁_not
            · exact absurd h hz₁₂
            · exact absurd h hz₁₂
          · exact fun ⟨h, _⟩ => absurd rfl h
        · constructor
          · rintro (⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩)
            · exact absurd h.1 hx₁_not
            · exact absurd h.1 hx₂_not
            · exact absurd h.symm hz₁₂
            · exact absurd h hz₁₂
            · exact absurd h.1 hx₁_not
          · exact fun ⟨h, _⟩ => absurd rfl h
        · rw [htarget₁_z₁, htarget₁_old y hym]
          have hym_st : y ∈ st.verts := (hinv.verts_eq y).mp hym
          have hy_ne1 : y ≠ z₁ := fun h => hz₁_not (h ▸ hym)
          have hy_ne2 : y ≠ z₂ := fun h => hz₂_not (h ▸ hym)
          constructor
          · rintro (⟨h, _, _⟩ | ⟨_, _, hy1⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩)
            · exact absurd h.1 hx₁_not
            · exact ⟨Ne.symm hy1.2.1, hy1.2.2⟩
            · exact absurd h hy_ne1
            · exact absurd h hz₁₂
            · exact absurd h hy_ne2
          · rintro ⟨hside, hinter⟩
            exact Or.inr (Or.inl ⟨rfl, ⟨hym_st, hyz⟩, hym_st, Ne.symm hside, hinter⟩)
        · constructor
          · rintro (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩ | ⟨h, _, _⟩)
            · exact absurd h.1 hx₂_not
            · exact absurd h hz₁₂.symm
            · exact absurd h.1 hx₂_not
            · exact absurd h.1 hx₁_not
            · exact absurd h hz₁₂
          · exact fun ⟨h, _⟩ => absurd rfl h
        · constructor
          · rintro (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, h, _⟩)
            · exact absurd h.1 hx₂_not
            · exact absurd h hz₁₂.symm
            · exact absurd h hz₁₂.symm
            · exact absurd h.1 hx₂_not
            · exact absurd h.1 hx₂_not
          · exact fun ⟨h, _⟩ => absurd rfl h
        · rw [htarget₁_z₂, htarget₁_old y hym]
          have hym_st : y ∈ st.verts := (hinv.verts_eq y).mp hym
          have hy_ne1 : y ≠ z₁ := fun h => hz₁_not (h ▸ hym)
          have hy_ne2 : y ≠ z₂ := fun h => hz₂_not (h ▸ hym)
          constructor
          · rintro (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, hy2⟩ | ⟨h, _, _⟩)
            · exact absurd h.1 hx₂_not
            · exact absurd h hz₁₂.symm
            · exact absurd h hy_ne1
            · exact ⟨Ne.symm hy2.2.1, hy2.2.2⟩
            · exact absurd h hy_ne2
          · rintro ⟨hside, hinter⟩
            exact Or.inr (Or.inr (Or.inr (Or.inl
              ⟨rfl, ⟨hym_st, hyz⟩, hym_st, Ne.symm hside, hinter⟩)))
        · rw [htarget₁_old x hxm, htarget₁_z₁]
          have hxm_st : x ∈ st.verts := (hinv.verts_eq x).mp hxm
          have hx_ne1 : x ≠ z₁ := fun h => hz₁_not (h ▸ hxm)
          have hx_ne2 : x ≠ z₂ := fun h => hz₂_not (h ▸ hxm)
          constructor
          · rintro (⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨_, _, hx1⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩)
            · exact absurd h.1 hx₁_not
            · exact absurd h hx_ne1
            · exact ⟨hx1.2.1, by simpa only [Finset.inter_comm] using hx1.2.2⟩
            · exact absurd h hx_ne2
            · exact absurd h hz₁₂
          · rintro ⟨hside, hinter⟩
            exact Or.inr (Or.inr (Or.inl ⟨rfl, ⟨hxm_st, hxz⟩, hxm_st, hside,
              by simpa only [Finset.inter_comm] using hinter⟩))
        · rw [htarget₁_old x hxm, htarget₁_z₂]
          have hxm_st : x ∈ st.verts := (hinv.verts_eq x).mp hxm
          have hx_ne1 : x ≠ z₁ := fun h => hz₁_not (h ▸ hxm)
          have hx_ne2 : x ≠ z₂ := fun h => hz₂_not (h ▸ hxm)
          constructor
          · rintro (⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, _, hx2⟩)
            · exact absurd h.1 hx₂_not
            · exact absurd h hx_ne1
            · exact absurd h hz₁₂.symm
            · exact absurd h hx_ne2
            · exact ⟨hx2.2.1, by simpa only [Finset.inter_comm] using hx2.2.2⟩
          · rintro ⟨hside, hinter⟩
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ⟨hxm_st, hxz⟩, hxm_st, hside,
              by simpa only [Finset.inter_comm] using hinter⟩)))
        · rw [htarget₁_old x hxm, htarget₁_old y hym]
          have hxm_st : x ∈ st.verts := (hinv.verts_eq x).mp hxm
          have hym_st : y ∈ st.verts := (hinv.verts_eq y).mp hym
          have hx_ne1 : x ≠ z₁ := fun h => hz₁_not (h ▸ hxm)
          have hx_ne2 : x ≠ z₂ := fun h => hz₂_not (h ▸ hxm)
          have hy_ne1 : y ≠ z₁ := fun h => hz₁_not (h ▸ hym)
          have hy_ne2 : y ≠ z₂ := fun h => hz₂_not (h ▸ hym)
          constructor
          · rintro (⟨_, _, hxy⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩)
            · exact (hinv.adj_iff x hxm y hym).mp hxy
            · exact absurd h hx_ne1
            · exact absurd h hy_ne1
            · exact absurd h hx_ne2
            · exact absurd h hy_ne2
          · intro h
            exact Or.inl ⟨⟨hxm_st, hxz⟩, ⟨hym_st, hyz⟩, (hinv.adj_iff x hxm y hym).mpr h⟩
    have hsum₁ : ∑ x ∈ V₁', ((target₁ x).card - 1) = m := by
      have hz₁_ni : z₁ ∉ insert z₂ (Vfin.erase z) := by
        simp only [Finset.mem_insert, Finset.mem_erase]
        rintro (h | ⟨_, hm⟩)
        · exact hz₁₂ h
        · exact hz₁_not hm
      have hz₂_ni : z₂ ∉ Vfin.erase z := fun hm => hz₂_not (Finset.mem_of_mem_erase hm)
      rw [Finset.sum_insert hz₁_ni, Finset.sum_insert hz₂_ni, htarget₁_z₁, htarget₁_z₂]
      have hrest : ∑ x ∈ Vfin.erase z, ((target₁ x).card - 1) =
          ∑ x ∈ Vfin.erase z, ((target x).card - 1) :=
        Finset.sum_congr rfl fun x hx => by rw [htarget₁_old x (Finset.mem_of_mem_erase hx)]
      rw [hrest]
      have hsplit_sum := Finset.add_sum_erase Vfin (fun x => (target x).card - 1) hz
      have hT₁_card : T₁.card = 1 := Finset.card_singleton j₀
      have hT₂_card : T₂.card = (target z).card - 1 := Finset.card_erase_of_mem hj₀
      omega
    obtain ⟨σ', Vfin', target', hlen', hval', hinv', hsing⟩ := ih st₁ V₁' target₁ hinv₁ hsum₁
    exact ⟨.split z S₁ S₂ :: σ', Vfin', target', by simp [hlen'], ⟨hop_valid, hval'⟩, hinv', hsing⟩

/-- **Realization Theorem (`realize_assign`)**: every biclique assignment `A` respecting `mode` is
realized by a valid edit sequence `σ` of exact length `assignCost G A` whose resulting graph admits
a biclique decomposition `D` indexed by `ι` with `D.left j` containing one copy of each `u ∈ V₁`
with `j ∈ A.leftSets u` and `D.right j` containing one copy of each `v ∈ V₂` with
`j ∈ A.rightSets v`. -/
theorem realize_assign [Fintype V₁] [Fintype V₂]
    {ι : Type*} [DecidableEq ι] {mode : SplitMode} {G : SimpleGraph (V₁ ⊕ V₂)}
    (hbip : IsBipartitePartition G) (A : BicliqueAssign V₁ V₂ ι) (hmode : A.RespectsMode mode) :
    ∃ (σ : EditSeq (V₁ ⊕ V₂))
      (D : BicliqueDecomp (applySeq (GraphState.ofSimpleGraph G) σ).toSimpleGraph ι),
      σ.length = assignCost G A ∧
      EditSeq.Valid mode (GraphState.ofSimpleGraph G) σ ∧
      (∀ (j : ι) (x : (applySeq (GraphState.ofSimpleGraph G) σ).verts),
        x ∈ D.left j → x.1.1.isLeft = true) ∧
      (∀ (j : ι) (x : (applySeq (GraphState.ofSimpleGraph G) σ).verts),
        x ∈ D.right j → x.1.1.isLeft = false) ∧
      (∀ (j : ι) (u : V₁),
        (j ∈ A.leftSets u → ∃! x : (applySeq (GraphState.ofSimpleGraph G) σ).verts,
          x ∈ D.left j ∧ x.1.1 = .inl u) ∧
        (j ∉ A.leftSets u → ∀ x : (applySeq (GraphState.ofSimpleGraph G) σ).verts,
          x ∈ D.left j → x.1.1 ≠ .inl u)) ∧
      (∀ (j : ι) (v : V₂),
        (j ∈ A.rightSets v → ∃! x : (applySeq (GraphState.ofSimpleGraph G) σ).verts,
          x ∈ D.right j ∧ x.1.1 = .inr v) ∧
        (j ∉ A.rightSets v → ∀ x : (applySeq (GraphState.ofSimpleGraph G) σ).verts,
          x ∈ D.right j → x.1.1 ≠ .inr v)) := by
  classical
  let st₀ := GraphState.ofSimpleGraph G
  let ps : List (V₁ × V₂) := (Finset.univ : Finset (V₁ × V₂)).toList
  have hps_nodup : ps.Nodup := Finset.nodup_toList _
  have hps_mem : ∀ p : V₁ × V₂, p ∈ ps := fun p => Finset.mem_toList.mpr (Finset.mem_univ p)
  have hbip₀ : ∀ u v, st₀.adj.Adj u v → u.1.isLeft ≠ v.1.isLeft :=
    fun u v h => (isBipartitePartition_iff_isLeft_ne.mp hbip) u.1 v.1 h.2.2
  have hagree₀ : ∀ u v, (u, v) ∈ ps →
      (st₀.adj.Adj (.inl u, 0) (.inr v, 0) ↔ G.Adj (.inl u) (.inr v)) :=
    fun _ _ _ => ⟨fun h => h.2.2, fun h => ⟨rfl, rfl, h⟩⟩
  let σ₁ := buildEdgeOps G A ps
  obtain ⟨hval₁, hlen₁, hverts₁, _, hbip₁, hadj₁, _⟩ :=
    buildEdgeOps_spec (mode := mode) A ps st₀ hps_nodup rfl hbip₀ hagree₀
  let st₁ := applySeq st₀ σ₁
  let V₁_fin : Finset (Copy (V₁ ⊕ V₂)) := Finset.univ.image fun w : V₁ ⊕ V₂ => (w, 0)
  let target₁ : Copy (V₁ ⊕ V₂) → Finset ι := fun x =>
    match x.1 with
    | .inl u => A.leftSets u
    | .inr v => A.rightSets v
  have hV₁_eq : ∀ x, x ∈ V₁_fin ↔ x ∈ st₁.verts := by
    intro ⟨w, i⟩
    rw [hverts₁]
    simp only [V₁_fin, Finset.mem_image, Finset.mem_univ, true_and, st₀,
      GraphState.mem_ofSimpleGraph_verts]
    constructor
    · rintro ⟨w', h⟩; exact (Prod.mk.inj h).2.symm
    · intro hi; exact ⟨w, by rw [hi]⟩
  have hinv₁ : TargetInv mode A st₁ V₁_fin target₁ := by
    refine ⟨hV₁_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x _
      cases hx : x.1 with
      | inl u => simpa [target₁, hx] using A.left_nonempty u
      | inr v => simpa [target₁, hx] using A.right_nonempty v
    · intro hm x _ hxr
      cases hx : x.1 with
      | inl u => simp [hx] at hxr
      | inr v => simpa [target₁, hx] using hmode hm v
    · intro x hx y hy hxy h1
      have hx0 : x.2 = 0 := by rw [hV₁_eq, hverts₁] at hx; exact hx
      have hy0 : y.2 = 0 := by rw [hV₁_eq, hverts₁] at hy; exact hy
      exact absurd (Prod.ext h1 (hx0.trans hy0.symm)) hxy
    · intro u j
      constructor
      · intro hj
        exact ⟨(.inl u, 0), Finset.mem_image.mpr ⟨.inl u, Finset.mem_univ _, rfl⟩, rfl, hj⟩
      · rintro ⟨x, _, hxu, hj⟩
        simpa [target₁, hxu] using hj
    · intro v j
      constructor
      · intro hj
        exact ⟨(.inr v, 0), Finset.mem_image.mpr ⟨.inr v, Finset.mem_univ _, rfl⟩, rfl, hj⟩
      · rintro ⟨x, _, hxv, hj⟩
        simpa [target₁, hxv] using hj
    · intro x hx y hy
      have hx0 : x.2 = 0 := by rw [hV₁_eq, hverts₁] at hx; exact hx
      have hy0 : y.2 = 0 := by rw [hV₁_eq, hverts₁] at hy; exact hy
      cases hxw : x.1 with
      | inl u =>
        cases hyw : y.1 with
        | inl u' =>
          constructor
          · intro h; exact absurd (by rw [hxw, hyw]; rfl) (hbip₁ x y h)
          · intro ⟨h, _⟩; exact absurd rfl h
        | inr v =>
          have hx_eq : x = (.inl u, 0) := Prod.ext hxw hx0
          have hy_eq : y = (.inr v, 0) := Prod.ext hyw hy0
          rw [hx_eq, hy_eq, hadj₁ u v (hps_mem (u, v))]
          simp [target₁]
      | inr v =>
        cases hyw : y.1 with
        | inl u =>
          have hx_eq : x = (.inr v, 0) := Prod.ext hxw hx0
          have hy_eq : y = (.inl u, 0) := Prod.ext hyw hy0
          rw [hx_eq, hy_eq, st₁.adj.adj_comm, hadj₁ u v (hps_mem (u, v))]
          simp [target₁, Finset.inter_comm]
        | inr v' =>
          constructor
          · intro h; exact absurd (by rw [hxw, hyw]; rfl) (hbip₁ x y h)
          · intro ⟨h, _⟩; exact absurd rfl h
  have hsum_target : ∑ x ∈ V₁_fin, ((target₁ x).card - 1) = splitCostLeft A + splitCostRight A := by
    have hinj : Function.Injective (fun w : V₁ ⊕ V₂ => (w, 0)) := fun _ _ h => congrArg Prod.fst h
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h), Fintype.sum_sum_type]
    rfl
  obtain ⟨σ₂, Vfin, target, hlen₂, hval₂, hinv₂, hsing⟩ :=
    split_to_singletons A (splitCostLeft A + splitCostRight A) st₁ V₁_fin target₁ hinv₁ hsum_target
  let σ := σ₁ ++ σ₂
  let st := applySeq st₀ σ
  have hst_eq : st = applySeq st₁ σ₂ := applySeq_append st₀ σ₁ σ₂
  have hlen₁_eq : σ₁.length = edgeCost G A := by
    rw [hlen₁]
    have hcount : (ps.filter (edgeEditBool G A)).length =
        ((Finset.univ : Finset (V₁ × V₂)).filter fun p => edgeEditBool G A p = true).card := by
      have h1 : (ps.filter (edgeEditBool G A)).length =
          (Multiset.ofList (ps.filter (edgeEditBool G A))).card := (Multiset.coe_card _).symm
      rw [h1]
      congr 1
      change Multiset.ofList (ps.filter fun p => edgeEditBool G A p) =
        Multiset.filter (fun p => edgeEditBool G A p = true) (Finset.univ : Finset (V₁ × V₂)).val
      rw [← Finset.coe_toList (Finset.univ : Finset (V₁ × V₂))]
      change Multiset.ofList (ps.filter (edgeEditBool G A)) =
        Multiset.filter (fun p => edgeEditBool G A p = true) (Multiset.ofList ps)
      rw [Multiset.filter_coe]
      congr 1
    rw [hcount, Finset.card_filter, Fintype.sum_prod_type]
    rw [edgeCost_eq_sum]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
    by_cases h : edgeEditBool G A (u, v) = true
    · rw [ite_eq_left h, ite_eq_left ((edgeEditBool_eq_true_iff G A (u, v)).mp h)]
    · rw [ite_eq_right h, ite_eq_right (mt (edgeEditBool_eq_true_iff G A (u, v)).mpr h)]
  let D : BicliqueDecomp (applySeq st₁ σ₂).toSimpleGraph ι :=
    { left := fun j => {x | x.1.1.isLeft = true ∧ j ∈ target x.1}
      right := fun j => {x | x.1.1.isLeft = false ∧ j ∈ target x.1}
      disjoint_sides := fun j => by
        rw [Set.disjoint_left]
        rintro x ⟨h1, _⟩ ⟨h2, _⟩
        rw [h1] at h2; exact Bool.noConfusion h2
      pairwise_disjoint := fun j₁ j₂ hne => by
        dsimp only
        rw [Set.disjoint_left]
        intro x hx₁ hx₂
        have hxm : x.1 ∈ Vfin := (hinv₂.verts_eq x.1).mpr x.2
        have hj₁ : j₁ ∈ target x.1 := by rcases hx₁ with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
        have hj₂ : j₂ ∈ target x.1 := by rcases hx₂ with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h
        obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (hsing x.1 hxm)
        rw [hj, Finset.mem_singleton] at hj₁ hj₂
        exact hne (hj₁.trans hj₂.symm)
      cover := fun x => by
        have hxm : x.1 ∈ Vfin := (hinv₂.verts_eq x.1).mpr x.2
        obtain ⟨j, hj⟩ := hinv₂.nonempty x.1 hxm
        cases hs : x.1.1.isLeft
        · exact ⟨j, Or.inr ⟨hs, hj⟩⟩
        · exact ⟨j, Or.inl ⟨hs, hj⟩⟩
      adj_iff := fun x y => by
        have hxm : x.1 ∈ Vfin := (hinv₂.verts_eq x.1).mpr x.2
        have hym : y.1 ∈ Vfin := (hinv₂.verts_eq y.1).mpr y.2
        change (applySeq st₁ σ₂).adj.Adj x.1 y.1 ↔ _
        rw [hinv₂.adj_iff x.1 hxm y.1 hym]
        constructor
        · rintro ⟨hside, ⟨j, hj⟩⟩
          rw [Finset.mem_inter] at hj
          cases hx : x.1.1.isLeft <;> cases hy : y.1.1.isLeft
          · exact absurd (hx.trans hy.symm) hside
          · exact ⟨j, Or.inr ⟨⟨hx, hj.1⟩, ⟨hy, hj.2⟩⟩⟩
          · exact ⟨j, Or.inl ⟨⟨hx, hj.1⟩, ⟨hy, hj.2⟩⟩⟩
          · exact absurd (hx.trans hy.symm) hside
        · rintro ⟨j, ⟨⟨hx, hjx⟩, ⟨hy, hjy⟩⟩ | ⟨⟨hx, hjx⟩, ⟨hy, hjy⟩⟩⟩
          · exact ⟨by rw [hx, hy]; decide, ⟨j, Finset.mem_inter.mpr ⟨hjx, hjy⟩⟩⟩
          · exact ⟨by rw [hx, hy]; decide, ⟨j, Finset.mem_inter.mpr ⟨hjx, hjy⟩⟩⟩ }
  have hmain : ∃ (D' : BicliqueDecomp st.toSimpleGraph ι),
      (∀ (j : ι) (x : st.verts), x ∈ D'.left j → x.1.1.isLeft = true) ∧
      (∀ (j : ι) (x : st.verts), x ∈ D'.right j → x.1.1.isLeft = false) ∧
      (∀ (j : ι) (u : V₁),
        (j ∈ A.leftSets u → ∃! x : st.verts, x ∈ D'.left j ∧ x.1.1 = .inl u) ∧
        (j ∉ A.leftSets u → ∀ x : st.verts, x ∈ D'.left j → x.1.1 ≠ .inl u)) ∧
      (∀ (j : ι) (v : V₂),
        (j ∈ A.rightSets v → ∃! x : st.verts, x ∈ D'.right j ∧ x.1.1 = .inr v) ∧
        (j ∉ A.rightSets v → ∀ x : st.verts, x ∈ D'.right j → x.1.1 ≠ .inr v)) := by
    rw [hst_eq]
    refine ⟨D, fun _ _ hx => hx.1, fun _ _ hx => hx.1,
      fun j u => ⟨fun hj => ?_, fun hnj x hx hxu => ?_⟩,
      fun j v => ⟨fun hj => ?_, fun hnj x hx hxv => ?_⟩⟩
    · obtain ⟨x, hxm, hxu, hjx⟩ := (hinv₂.union_left u j).mp hj
      refine ⟨⟨x, (hinv₂.verts_eq x).mp hxm⟩, ⟨⟨by simp [hxu], hjx⟩, hxu⟩, fun y ⟨hyL, hyu⟩ => ?_⟩
      ext1
      by_contra hne
      have hym : y.1 ∈ Vfin := (hinv₂.verts_eq y.1).mpr y.2
      exact Finset.disjoint_left.mp (hinv₂.disj_copies y.1 hym x hxm hne (hyu.trans hxu.symm))
        hyL.2 hjx
    · exact hnj ((hinv₂.union_left u j).mpr ⟨x.1, (hinv₂.verts_eq x.1).mpr x.2, hxu, hx.2⟩)
    · obtain ⟨x, hxm, hxv, hjx⟩ := (hinv₂.union_right v j).mp hj
      refine ⟨⟨x, (hinv₂.verts_eq x).mp hxm⟩, ⟨⟨by simp [hxv], hjx⟩, hxv⟩, fun y ⟨hyR, hyv⟩ => ?_⟩
      ext1
      by_contra hne
      have hym : y.1 ∈ Vfin := (hinv₂.verts_eq y.1).mpr y.2
      exact Finset.disjoint_left.mp (hinv₂.disj_copies y.1 hym x hxm hne (hyv.trans hxv.symm))
        hyR.2 hjx
    · exact hnj ((hinv₂.union_right v j).mpr ⟨x.1, (hinv₂.verts_eq x.1).mpr x.2, hxv, hx.2⟩)
  obtain ⟨D', hL_side, hR_side, hL_uniq, hR_uniq⟩ := hmain
  refine ⟨σ, D', ?_, (editSeq_valid_append mode st₀ σ₁ σ₂).mpr ⟨hval₁, hval₂⟩,
    hL_side, hR_side, hL_uniq, hR_uniq⟩
  simp only [σ, List.length_append, hlen₁_eq, hlen₂, assignCost_eq_add]
  omega

/-- **Exact Biclique-Assignment Characterization**: `(G, k)` is a yes-instance of BEVS or BEOVS iff
there exists a biclique cover assignment of cost at most `k` respecting `mode`. -/
theorem isYesInstance_iff_exists_assign [Fintype V₁] [Fintype V₂]
    {mode : SplitMode} {G : SimpleGraph (V₁ ⊕ V₂)} (hbip : IsBipartitePartition G) (k : ℕ) :
    IsYesInstance mode G k ↔
      ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (A : BicliqueAssign V₁ V₂ ι),
        A.RespectsMode mode ∧ assignCost G A ≤ k := by
  constructor
  · exact exists_assign_of_yes hbip
  · rintro ⟨ι, _, _, A, hmode, hcost⟩
    obtain ⟨σ, D, hlen, hval, _⟩ := realize_assign hbip A hmode
    exact ⟨σ, hlen.le.trans hcost, hval, D.isBiclusterGraph⟩

/-! ### CIS Uniformization & Lemma 2 -/

/-- Replacing each vertex in a critical independent set by a minimum-`vertexCost` representative in
the same critical independent set produces a CIS-uniform assignment of no greater cost
(`main.tex:405-428`). -/
theorem exists_cisUniform_assign_le [Fintype V₁] [Fintype V₂]
    {ι : Type*} [DecidableEq ι] {mode : SplitMode} (G : SimpleGraph (V₁ ⊕ V₂))
    (A : BicliqueAssign V₁ V₂ ι) (hmode : A.RespectsMode mode) :
    ∃ A' : BicliqueAssign V₁ V₂ ι,
      A'.IsCISUniform G ∧ A'.RespectsMode mode ∧ assignCost G A' ≤ assignCost G A := by
  classical
  let clsL : V₁ → Finset V₁ := fun u =>
    Finset.univ.filter fun u' => G.neighborSet (.inl u') = G.neighborSet (.inl u)
  have hclsL_ne : ∀ u : V₁, (clsL u).Nonempty := fun u =>
    ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩
  let pickMinL : (S : Finset V₁) → S.Nonempty → V₁ := fun S hS =>
    (Finset.exists_min_image S (vertexCostLeft G A) hS).choose
  have hpickMinL_congr : ∀ {S₁ S₂ : Finset V₁} (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty),
      S₁ = S₂ → pickMinL S₁ h₁ = pickMinL S₂ h₂ := by
    rintro S _ h₁ h₂ rfl; rfl
  let repL : V₁ → V₁ := fun u => pickMinL (clsL u) (hclsL_ne u)
  have hrepL_mem : ∀ u : V₁, repL u ∈ clsL u := fun u =>
    (Finset.exists_min_image (clsL u) (vertexCostLeft G A) (hclsL_ne u)).choose_spec.1
  have hrepL_min : ∀ u : V₁, ∀ u' ∈ clsL u, vertexCostLeft G A (repL u) ≤ vertexCostLeft G A u' :=
    fun u => (Finset.exists_min_image (clsL u) (vertexCostLeft G A) (hclsL_ne u)).choose_spec.2
  have hrepL_eq : ∀ u₁ u₂ : V₁, G.neighborSet (.inl u₁) = G.neighborSet (.inl u₂) →
      repL u₁ = repL u₂ := fun u₁ u₂ hN =>
    hpickMinL_congr (hclsL_ne u₁) (hclsL_ne u₂) (by ext u'; simp [clsL, hN])
  let A₁ : BicliqueAssign V₁ V₂ ι :=
    { leftSets := fun u => A.leftSets (repL u)
      rightSets := A.rightSets
      left_nonempty := fun u => A.left_nonempty (repL u)
      right_nonempty := A.right_nonempty }
  have hA₁_cost : assignCost G A₁ ≤ assignCost G A := by
    rw [assignCost_eq_left_sum, assignCost_eq_left_sum]
    refine Nat.add_le_add_left (Finset.sum_le_sum fun u _ => ?_) _
    have hN : G.neighborSet (.inl (repL u)) = G.neighborSet (.inl u) :=
      (Finset.mem_filter.mp (hrepL_mem u)).2
    have hveq : vertexCostLeft G A₁ u = vertexCostLeft G A (repL u) := by
      rw [vertexCostLeft_eq_add, vertexCostLeft_eq_add]
      dsimp only [A₁]
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      have hadj_eq : G.Adj (.inl u) (.inr v) ↔ G.Adj (.inl (repL u)) (.inr v) := by
        have := Set.ext_iff.mp hN (.inr v)
        simpa only [SimpleGraph.mem_neighborSet] using this.symm
      have hne_eq : needsEdgeEdit G A₁ u v ↔ needsEdgeEdit G A (repL u) v := by
        simp only [needsEdgeEdit_iff, A₁, hadj_eq]
      by_cases h : needsEdgeEdit G A₁ u v
      · rw [ite_eq_left h, ite_eq_left (hne_eq.mp h)]
      · rw [ite_eq_right h, ite_eq_right (mt hne_eq.mpr h)]
    rw [hveq]
    exact hrepL_min u u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩)
  let clsR : V₂ → Finset V₂ := fun v =>
    Finset.univ.filter fun v' => G.neighborSet (.inr v') = G.neighborSet (.inr v)
  have hclsR_ne : ∀ v : V₂, (clsR v).Nonempty := fun v =>
    ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
  let pickMinR : (S : Finset V₂) → S.Nonempty → V₂ := fun S hS =>
    (Finset.exists_min_image S (vertexCostRight G A₁) hS).choose
  have hpickMinR_congr : ∀ {S₁ S₂ : Finset V₂} (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty),
      S₁ = S₂ → pickMinR S₁ h₁ = pickMinR S₂ h₂ := by
    rintro S _ h₁ h₂ rfl; rfl
  let repR : V₂ → V₂ := fun v => pickMinR (clsR v) (hclsR_ne v)
  have hrepR_mem : ∀ v : V₂, repR v ∈ clsR v := fun v =>
    (Finset.exists_min_image (clsR v) (vertexCostRight G A₁) (hclsR_ne v)).choose_spec.1
  have hrepR_min : ∀ v : V₂, ∀ v' ∈ clsR v,
      vertexCostRight G A₁ (repR v) ≤ vertexCostRight G A₁ v' :=
    fun v => (Finset.exists_min_image (clsR v) (vertexCostRight G A₁) (hclsR_ne v)).choose_spec.2
  have hrepR_eq : ∀ v₁ v₂ : V₂, G.neighborSet (.inr v₁) = G.neighborSet (.inr v₂) →
      repR v₁ = repR v₂ := fun v₁ v₂ hN =>
    hpickMinR_congr (hclsR_ne v₁) (hclsR_ne v₂) (by ext v'; simp [clsR, hN])
  let A₂ : BicliqueAssign V₁ V₂ ι :=
    { leftSets := A₁.leftSets
      rightSets := fun v => A₁.rightSets (repR v)
      left_nonempty := A₁.left_nonempty
      right_nonempty := fun v => A₁.right_nonempty (repR v) }
  have hA₂_cost : assignCost G A₂ ≤ assignCost G A₁ := by
    rw [assignCost_eq_right_sum, assignCost_eq_right_sum]
    refine Nat.add_le_add_left (Finset.sum_le_sum fun v _ => ?_) _
    have hN : G.neighborSet (.inr (repR v)) = G.neighborSet (.inr v) :=
      (Finset.mem_filter.mp (hrepR_mem v)).2
    have hveq : vertexCostRight G A₂ v = vertexCostRight G A₁ (repR v) := by
      rw [vertexCostRight_eq_add, vertexCostRight_eq_add]
      dsimp only [A₂]
      congr 1
      refine Finset.sum_congr rfl fun u _ => ?_
      have hadj_eq : G.Adj (.inl u) (.inr v) ↔ G.Adj (.inl u) (.inr (repR v)) := by
        have := Set.ext_iff.mp hN (.inl u)
        simpa only [SimpleGraph.mem_neighborSet, G.adj_comm] using this.symm
      have hne_eq : needsEdgeEdit G A₂ u v ↔ needsEdgeEdit G A₁ u (repR v) := by
        simp only [needsEdgeEdit_iff, A₂, hadj_eq]
      by_cases h : needsEdgeEdit G A₂ u v
      · rw [ite_eq_left h, ite_eq_left (hne_eq.mp h)]
      · rw [ite_eq_right h, ite_eq_right (mt hne_eq.mpr h)]
    rw [hveq]
    exact hrepR_min v v (Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩)
  refine ⟨A₂, ⟨fun u₁ u₂ hN => by simp [A₂, A₁, hrepL_eq u₁ u₂ hN],
      fun v₁ v₂ hN => by simp [A₂, hrepR_eq v₁ v₂ hN]⟩,
    fun hm v => hmode hm (repR v), hA₂_cost.trans hA₁_cost⟩

/-- **Lemma 2 (`\label{lem:cis}`, `main.tex:396-401`)**: for any finite yes-instance
`(G = (V₁ ⊎ V₂, E), k)` of BEVS or BEOVS, there exists a solution `σ` of length at most `k`
and a biclique decomposition `D` of `G_{|σ}` such that:
1. for each critical independent set `I ⊆ V₁` and each biclique `(A_j, B_j)` in `D`, `B_j`
   contains no copy of any vertex in `I`, and either `A_j` contains exactly one copy of every
   vertex in `I` or `A_j` contains no copy of any vertex in `I`;
2. symmetrically for each critical independent set `I ⊆ V₂` with `A_j` and `B_j` swapped.

Note: as documented in `README.md` (`## Formalization Notes`), this holds unconditionally for
biclique decompositions allowing `K_{r,0}`/`K_{0,r}` (per `main.tex:297-299, 530`), and therefore
in particular for every non-isolated connected component of `G_{|σ}`. -/
theorem lem_cis [Finite V₁] [Finite V₂]
    {mode : SplitMode} {G : SimpleGraph (V₁ ⊕ V₂)} (hbip : IsBipartitePartition G) {k : ℕ}
    (hyes : IsYesInstance mode G k) :
    ∃ (σ : EditSeq (V₁ ⊕ V₂)) (ι : Type) (_ : Fintype ι)
      (D : BicliqueDecomp (applySeq (GraphState.ofSimpleGraph G) σ).toSimpleGraph ι),
      IsSolution mode G k σ ∧
      (∀ (c : CIS G), (∀ w ∈ c.carrier, w.isLeft = true) → ∀ j : ι,
        (∀ x ∈ D.right j, x.1.1 ∉ c.carrier) ∧
        ((∀ w ∈ c.carrier, ∃! x, x ∈ D.left j ∧ x.1.1 = w) ∨
         (∀ x ∈ D.left j, x.1.1 ∉ c.carrier))) ∧
      (∀ (c : CIS G), (∀ w ∈ c.carrier, w.isLeft = false) → ∀ j : ι,
        (∀ x ∈ D.left j, x.1.1 ∉ c.carrier) ∧
        ((∀ w ∈ c.carrier, ∃! x, x ∈ D.right j ∧ x.1.1 = w) ∨
         (∀ x ∈ D.right j, x.1.1 ∉ c.carrier))) := by
  let _ : Fintype V₁ := Fintype.ofFinite V₁
  let _ : Fintype V₂ := Fintype.ofFinite V₂
  obtain ⟨ι, hfin, _, A, hmode, hcost⟩ := exists_assign_of_yes hbip hyes
  obtain ⟨A', hcis, hmode', hcost'⟩ := exists_cisUniform_assign_le G A hmode
  obtain ⟨σ, D, hlen, hval, hL_side, hR_side, hL_uniq, hR_uniq⟩ := realize_assign hbip A' hmode'
  refine ⟨σ, ι, hfin, D, ⟨hlen.le.trans (hcost'.trans hcost), hval, D.isBiclusterGraph⟩, ?_, ?_⟩
  · intro c hcL j
    refine ⟨fun x hxR hxC => by
      have h1 := hR_side j x hxR
      have h2 := hcL x.1.1 hxC
      rw [h1] at h2; exact Bool.noConfusion h2, ?_⟩
    obtain ⟨w₀, hw₀⟩ := c.carrier_nonempty
    cases hw₀_eq : w₀ with
    | inr v₀ =>
      have := hcL w₀ hw₀; simp [hw₀_eq] at this
    | inl u₀ =>
      by_cases hj : j ∈ A'.leftSets u₀
      · refine Or.inl fun w hw => ?_
        cases hw_eq : w with
        | inr v => have := hcL w hw; simp [hw_eq] at this
        | inl u =>
          have hN : G.neighborSet (.inl u) = G.neighborSet (.inl u₀) :=
            (toCIS_eq_iff G (.inl u) (.inl u₀)).mp
              ((hw_eq ▸ hw : toCIS G (.inl u) = c).trans
                (hw₀_eq ▸ hw₀ : toCIS G (.inl u₀) = c).symm)
          have hju : j ∈ A'.leftSets u := by rwa [hcis.1 u u₀ hN]
          exact (hL_uniq j u).1 hju
      · refine Or.inr fun x hxL hxC => ?_
        cases hx_eq : x.1.1 with
        | inr v => have := hcL x.1.1 hxC; simp [hx_eq] at this
        | inl u =>
          have hN : G.neighborSet (.inl u) = G.neighborSet (.inl u₀) :=
            (toCIS_eq_iff G (.inl u) (.inl u₀)).mp
              ((hx_eq ▸ hxC : toCIS G (.inl u) = c).trans
                (hw₀_eq ▸ hw₀ : toCIS G (.inl u₀) = c).symm)
          have hnju : j ∉ A'.leftSets u := by rwa [hcis.1 u u₀ hN]
          exact (hL_uniq j u).2 hnju x hxL hx_eq
  · intro c hcR j
    refine ⟨fun x hxL hxC => by
      have h1 := hL_side j x hxL
      have h2 := hcR x.1.1 hxC
      rw [h1] at h2; exact Bool.noConfusion h2, ?_⟩
    obtain ⟨w₀, hw₀⟩ := c.carrier_nonempty
    cases hw₀_eq : w₀ with
    | inl u₀ =>
      have := hcR w₀ hw₀; simp [hw₀_eq] at this
    | inr v₀ =>
      by_cases hj : j ∈ A'.rightSets v₀
      · refine Or.inl fun w hw => ?_
        cases hw_eq : w with
        | inl u => have := hcR w hw; simp [hw_eq] at this
        | inr v =>
          have hN : G.neighborSet (.inr v) = G.neighborSet (.inr v₀) :=
            (toCIS_eq_iff G (.inr v) (.inr v₀)).mp
              ((hw_eq ▸ hw : toCIS G (.inr v) = c).trans
                (hw₀_eq ▸ hw₀ : toCIS G (.inr v₀) = c).symm)
          have hjv : j ∈ A'.rightSets v := by rwa [hcis.2 v v₀ hN]
          exact (hR_uniq j v).1 hjv
      · refine Or.inr fun x hxR hxC => ?_
        cases hx_eq : x.1.1 with
        | inl u => have := hcR x.1.1 hxC; simp [hx_eq] at this
        | inr v =>
          have hN : G.neighborSet (.inr v) = G.neighborSet (.inr v₀) :=
            (toCIS_eq_iff G (.inr v) (.inr v₀)).mp
              ((hx_eq ▸ hxC : toCIS G (.inr v) = c).trans
                (hw₀_eq ▸ hw₀ : toCIS G (.inr v₀) = c).symm)
          have hnjv : j ∉ A'.rightSets v := by rwa [hcis.2 v v₀ hN]
          exact (hR_uniq j v).2 hnjv x hxR hx_eq

end Realization

end Papers.arxiv_2505_05213
