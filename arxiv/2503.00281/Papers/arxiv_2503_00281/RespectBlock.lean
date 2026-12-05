module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqi Zhou, Zhongyi Zhang, Jiong Guo, "An
   FPT Constant-Factor Approximation Algorithm for Correlation Clustering", arXiv:2503.00281,
   https://arxiv.org/abs/2503.00281. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import Papers.arxiv_2503_00281.Defs
public import Papers.arxiv_2503_00281.CompleteGraphCC

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum

/-!
# Block-Respecting Complete-Graph Correlation Clustering (`arXiv:2503.00281`)

This module implements a deterministic `2α + 2` block-respecting rounding reduction (`respectBlock`)
on complete signed graphs and combines it with `bbcClusterTime` (`α = 17162`) to obtain
`constrainedCompleteClusterTime`, a deterministic `34326`-approximation for complete-graph
correlation clustering constrained to place a specified friendly block `B` in a single cluster
in `O((|V| + 1)^5)` time. This serves as the unconditional standard-axiom constrained complete-graph
subroutine for Algorithm `good_replace_bad` of `arXiv:2503.00281`.

## Main definitions

* `Papers.arxiv_2503_00281.setAllPosWithin`: sets all distinct pairs inside `B` to positive edges.
* `Papers.arxiv_2503_00281.respectBlock`: deterministic rounding of any clustering into a
  `B`-respecting clustering.
* `Papers.arxiv_2503_00281.constrainedCompleteClusterTime`: deterministic `34326`-approximation
  for `B`-respecting complete-graph correlation clustering running in `O((|V| + 1)^5)` time.

## Main results

* `Papers.arxiv_2503_00281.mistakes_respectBlock_le`: universal `2α + 2` rounding bound.
* `Papers.arxiv_2503_00281.constrainedCompleteClusterTime_isRespecting`,
  `Papers.arxiv_2503_00281.constrainedCompleteClusterTime_approx`,
  `Papers.arxiv_2503_00281.constrainedCompleteClusterTime_time_le`.
-/

public section

namespace Papers.arxiv_2503_00281

open Cslib.Algorithms.Lean

section RespectBlock

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Modify a signed graph `G` by setting every pair of distinct vertices inside `B` to be joined
by a positive edge (removing any negative edges inside `B`). -/
def setAllPosWithin (G : SignedGraph V) (B : Finset V) : SignedGraph V where
  pos :=
    { Adj := fun u v => (u ∈ B ∧ v ∈ B ∧ u ≠ v) ∨ (¬ (u ∈ B ∧ v ∈ B) ∧ G.pos.Adj u v)
      symm := ⟨fun _ _ h => by
        rcases h with ⟨hu, hv, hne⟩ | ⟨hnot, hadj⟩
        · exact Or.inl ⟨hv, hu, hne.symm⟩
        · exact Or.inr ⟨fun ⟨hv, hu⟩ => hnot ⟨hu, hv⟩, hadj.symm⟩⟩
      loopless := ⟨fun _ h => by
        rcases h with ⟨_, _, hne⟩ | ⟨_, hadj⟩
        · exact hne rfl
        · exact hadj.ne rfl⟩ }
  neg :=
    { Adj := fun u v => ¬ (u ∈ B ∧ v ∈ B) ∧ G.neg.Adj u v
      symm := ⟨fun _ _ ⟨hnot, hadj⟩ => ⟨fun ⟨hv, hu⟩ => hnot ⟨hu, hv⟩, hadj.symm⟩⟩
      loopless := ⟨fun _ ⟨_, hadj⟩ => hadj.ne rfl⟩ }
  disjoint := by
    rw [disjoint_iff]
    ext u v
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, iff_false]
    rintro ⟨⟨hu, hv, _⟩ | ⟨_, hpos⟩, hnot, hneg⟩
    · exact hnot ⟨hu, hv⟩
    · exact G.not_neg_adj_of_pos hpos hneg

instance instDecidableRelSetAllPosWithinPos (G : SignedGraph V) [DecidableRel G.pos.Adj]
    (B : Finset V) : DecidableRel (setAllPosWithin G B).pos.Adj :=
  fun u v => inferInstanceAs (Decidable ((u ∈ B ∧ v ∈ B ∧ u ≠ v) ∨
    (¬ (u ∈ B ∧ v ∈ B) ∧ G.pos.Adj u v)))

instance instDecidableRelSetAllPosWithinNeg (G : SignedGraph V) [DecidableRel G.neg.Adj]
    (B : Finset V) : DecidableRel (setAllPosWithin G B).neg.Adj :=
  fun u v => inferInstanceAs (Decidable (¬ (u ∈ B ∧ v ∈ B) ∧ G.neg.Adj u v))

omit [Fintype V] [DecidableEq V] in
theorem setAllPosWithin_isComplete (G : SignedGraph V) (B : Finset V) (hG : G.IsComplete) :
    (setAllPosWithin G B).IsComplete := by
  rw [SignedGraph.isComplete_iff]
  intro u v huv
  by_cases hB : u ∈ B ∧ v ∈ B
  · exact Or.inl (Or.inl ⟨hB.1, hB.2, huv⟩)
  · rcases (G.isComplete_iff.mp hG) u v huv with hp | hn
    · exact Or.inl (Or.inr ⟨hB, hp⟩)
    · exact Or.inr ⟨hB, hn⟩

omit [Fintype V] [DecidableEq V] in
theorem setAllPosWithin_bad_pos (G : SignedGraph V) (B : Finset V) :
    ∀ u ∈ B, ∀ v ∈ B, u ≠ v → (setAllPosWithin G B).pos.Adj u v :=
  fun _ hu _ hv hne => Or.inl ⟨hu, hv, hne⟩

/-- On any `B`-respecting clustering `𝒞`, setting all edges within `B` to positive decreases
mistakes by exactly `(G.negEdgesWithin B).card`. -/
theorem mistakes_setAllPosWithin (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] {B : Finset V} {𝒞 : Clustering V} (hresp : IsRespecting B 𝒞) :
    G.mistakes 𝒞 = (setAllPosWithin G B).mistakes 𝒞 + (G.negEdgesWithin B).card := by
  have hpos_eq : G.posMistakes 𝒞 = (setAllPosWithin G B).posMistakes 𝒞 := by
    rw [G.posMistakes_eq_card_filter 𝒞, (setAllPosWithin G B).posMistakes_eq_card_filter 𝒞]
    congr 1
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
        decide_eq_true_eq]
      dsimp only [setAllPosWithin]
      constructor
      · rintro ⟨hadj, hne⟩
        refine ⟨Or.inr ⟨fun ⟨hu, hv⟩ => hne (hresp u hu v hv), hadj⟩, hne⟩
      · rintro ⟨⟨hu, hv, _⟩ | ⟨_, hadj⟩, hne⟩
        · exact absurd (hresp u hu v hv) hne
        · exact ⟨hadj, hne⟩
  have hneg_eq : G.negMistakes 𝒞 =
      (setAllPosWithin G B).negMistakes 𝒞 + (G.negEdgesWithin B).card := by
    rw [G.negMistakes_eq_card_filter 𝒞, (setAllPosWithin G B).negMistakes_eq_card_filter 𝒞]
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
          decide_eq_true_eq, Finset.mem_union, SignedGraph.mem_negEdgesWithin]
        dsimp only [setAllPosWithin]
        constructor
        · rintro ⟨hadj, hsame⟩
          by_cases hB : u ∈ B ∧ v ∈ B
          · refine Or.inr ⟨hadj, fun w hw => ?_⟩
            rcases Sym2.mem_iff.mp hw with hwu | hwv
            · exact hwu ▸ hB.1
            · exact hwv ▸ hB.2
          · exact Or.inl ⟨⟨hB, hadj⟩, hsame⟩
        · rintro (⟨⟨_, hadj⟩, hsame⟩ | ⟨hadj, hmem⟩)
          · exact ⟨hadj, hsame⟩
          · exact ⟨hadj, hresp u (hmem u (Sym2.mem_mk_left u v))
              v (hmem v (Sym2.mem_mk_right u v))⟩
    · rw [Finset.disjoint_left]
      intro e he1 he2
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, SignedGraph.mem_negEdgesWithin]
          at he1 he2
        dsimp only [setAllPosWithin] at he1
        exact he1.1.1 ⟨he2.2 u (Sym2.mem_mk_left u v), he2.2 v (Sym2.mem_mk_right u v)⟩
  rw [G.mistakes_eq_add 𝒞, (setAllPosWithin G B).mistakes_eq_add 𝒞, hpos_eq, hneg_eq]
  omega

theorem optMistakesRespecting_setAllPosWithin (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (B : Finset V) :
    G.optMistakesRespecting B =
      (setAllPosWithin G B).optMistakesRespecting B + (G.negEdgesWithin B).card := by
  obtain ⟨𝒪₁, hresp₁, hopt₁⟩ := G.exists_optClusteringRespecting B
  obtain ⟨𝒪₂, hresp₂, hopt₂⟩ := (setAllPosWithin G B).exists_optClusteringRespecting B
  have hle1 : G.optMistakesRespecting B ≤
      (setAllPosWithin G B).optMistakesRespecting B + (G.negEdgesWithin B).card := by
    rw [← hopt₂, ← mistakes_setAllPosWithin G hresp₂]
    exact G.optMistakesRespecting_le hresp₂
  have hle2 : (setAllPosWithin G B).optMistakesRespecting B + (G.negEdgesWithin B).card ≤
      G.optMistakesRespecting B := by
    rw [← hopt₁, mistakes_setAllPosWithin G hresp₁]
    exact Nat.add_le_add_right ((setAllPosWithin G B).optMistakesRespecting_le hresp₁) _
  omega

/-- Move `B` into a chosen part `Pstar ∈ 𝒞.parts`, shrinking all other parts by `B` and dropping
any that become empty. -/
private def moveIntoCluster (𝒞 : Clustering V) (B Pstar : Finset V) (hPstar : Pstar ∈ 𝒞.parts) :
    Clustering V :=
  let otherParts := ((𝒞.parts.erase Pstar).image (fun P => P \ B)).filter Finset.Nonempty
  let allParts := insert (Pstar ∪ B) otherParts
  Finpartition.ofExistsUnique allParts
    (fun _ _ => Finset.subset_univ _)
    (fun v _ => by
      by_cases hv : v ∈ Pstar ∪ B
      · refine ⟨Pstar ∪ B, ⟨Finset.mem_insert_self _ _, hv⟩, ?_⟩
        rintro Q ⟨hQ, hvQ⟩
        rcases Finset.mem_insert.mp hQ with rfl | hQo
        · rfl
        · exfalso
          obtain ⟨himg, _⟩ := Finset.mem_filter.mp hQo
          obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp himg
          have hPne := (Finset.mem_erase.mp hP).1
          have hPmem := (Finset.mem_erase.mp hP).2
          have hvP := (Finset.mem_sdiff.mp hvQ).1
          have hvB := (Finset.mem_sdiff.mp hvQ).2
          have hvPstar : v ∈ Pstar := (Finset.mem_union.mp hv).resolve_right hvB
          exact Finset.disjoint_left.mp (𝒞.disjoint hPmem hPstar hPne) hvP hvPstar
      · have hvPstar : v ∉ Pstar := fun h => hv (Finset.mem_union_left _ h)
        have hvB : v ∉ B := fun h => hv (Finset.mem_union_right _ h)
        let Pv := 𝒞.part v
        have hPv_mem : Pv ∈ 𝒞.parts := 𝒞.part_mem.mpr (Finset.mem_univ v)
        have hvPv : v ∈ Pv := 𝒞.mem_part (Finset.mem_univ v)
        have hPv_ne : Pv ≠ Pstar := fun h => hvPstar (h ▸ hvPv)
        have hvDiff : v ∈ Pv \ B := Finset.mem_sdiff.mpr ⟨hvPv, hvB⟩
        have hmem : Pv \ B ∈ allParts :=
          Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨Pv, Finset.mem_erase.mpr ⟨hPv_ne, hPv_mem⟩, rfl⟩, ⟨v, hvDiff⟩⟩)
        refine ⟨Pv \ B, ⟨hmem, hvDiff⟩, ?_⟩
        rintro Q ⟨hQ, hvQ⟩
        rcases Finset.mem_insert.mp hQ with rfl | hQo
        · exact absurd hvQ hv
        · obtain ⟨himg, _⟩ := Finset.mem_filter.mp hQo
          obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp himg
          have hPmem := (Finset.mem_erase.mp hP).2
          have hvP := (Finset.mem_sdiff.mp hvQ).1
          exact congrArg (· \ B) (𝒞.part_eq_of_mem hPmem hvP).symm)
    (fun hemp => by
      rcases Finset.mem_insert.mp hemp with h1 | h2
      · have hne : (Pstar ∪ B).Nonempty :=
          (𝒞.nonempty_of_mem_parts hPstar).mono Finset.subset_union_left
        exact hne.ne_empty h1.symm
      · exact Finset.not_nonempty_empty (Finset.mem_filter.mp h2).2)

private theorem moveIntoCluster_parts (𝒞 : Clustering V) (B Pstar : Finset V)
    (hPstar : Pstar ∈ 𝒞.parts) :
    (moveIntoCluster 𝒞 B Pstar hPstar).parts =
      insert (Pstar ∪ B) (((𝒞.parts.erase Pstar).image (fun P => P \ B)).filter Finset.Nonempty) :=
  rfl

/-- Extract a nonempty block `B` into its own cluster, shrinking all existing parts by `B`. -/
private def extractCluster (𝒞 : Clustering V) (B : Finset V) (hBne : B.Nonempty) :
    Clustering V :=
  let otherParts := (𝒞.parts.image (fun P => P \ B)).filter Finset.Nonempty
  let allParts := insert B otherParts
  Finpartition.ofExistsUnique allParts
    (fun _ _ => Finset.subset_univ _)
    (fun v _ => by
      by_cases hvB : v ∈ B
      · refine ⟨B, ⟨Finset.mem_insert_self _ _, hvB⟩, ?_⟩
        rintro Q ⟨hQ, hvQ⟩
        rcases Finset.mem_insert.mp hQ with rfl | hQo
        · rfl
        · obtain ⟨himg, _⟩ := Finset.mem_filter.mp hQo
          obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp himg
          exact absurd hvB (Finset.mem_sdiff.mp hvQ).2
      · let Pv := 𝒞.part v
        have hPv_mem : Pv ∈ 𝒞.parts := 𝒞.part_mem.mpr (Finset.mem_univ v)
        have hvDiff : v ∈ Pv \ B := Finset.mem_sdiff.mpr ⟨𝒞.mem_part (Finset.mem_univ v), hvB⟩
        have hmem : Pv \ B ∈ allParts :=
          Finset.mem_insert_of_mem (Finset.mem_filter.mpr
            ⟨Finset.mem_image.mpr ⟨Pv, hPv_mem, rfl⟩, ⟨v, hvDiff⟩⟩)
        refine ⟨Pv \ B, ⟨hmem, hvDiff⟩, ?_⟩
        rintro Q ⟨hQ, hvQ⟩
        rcases Finset.mem_insert.mp hQ with rfl | hQo
        · exact absurd hvQ hvB
        · obtain ⟨himg, _⟩ := Finset.mem_filter.mp hQo
          obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp himg
          exact congrArg (· \ B) (𝒞.part_eq_of_mem hP (Finset.mem_sdiff.mp hvQ).1).symm)
    (fun hemp => by
      rcases Finset.mem_insert.mp hemp with h1 | h2
      · exact hBne.ne_empty h1.symm
      · exact Finset.not_nonempty_empty (Finset.mem_filter.mp h2).2)

private theorem extractCluster_parts (𝒞 : Clustering V) (B : Finset V) (hBne : B.Nonempty) :
    (extractCluster 𝒞 B hBne).parts =
      insert B ((𝒞.parts.image (fun P => P \ B)).filter Finset.Nonempty) :=
  rfl

/-- Round any clustering `𝒞` into a `B`-respecting clustering by either moving `B` into a part
containing at least half of `B` (when one exists) or extracting `B` as its own cluster. -/
def respectBlock [LinearOrder V] (𝒞 : Clustering V) (B : Finset V) : Clustering V :=
  if hBne : B.Nonempty then
    let bigVerts := B.filter (fun b => B.card ≤ 2 * (𝒞.part b ∩ B).card)
    if hbig : bigVerts.Nonempty then
      let b0 := bigVerts.min' hbig
      moveIntoCluster 𝒞 B (𝒞.part b0) (𝒞.part_mem.mpr (Finset.mem_univ b0))
    else
      extractCluster 𝒞 B hBne
  else
    𝒞

theorem respectBlock_isRespecting [LinearOrder V] (𝒞 : Clustering V) (B : Finset V) :
    IsRespecting B (respectBlock 𝒞 B) := by
  unfold respectBlock
  by_cases hBne : B.Nonempty
  · simp only [hBne, ↓reduceDIte]
    by_cases hbig : (B.filter (fun b => B.card ≤ 2 * (𝒞.part b ∩ B).card)).Nonempty
    · simp only [hbig, ↓reduceDIte]
      set b0 := (B.filter (fun b => B.card ≤ 2 * (𝒞.part b ∩ B).card)).min' hbig
      refine (isRespecting_iff_exists_subset hBne _).mpr
        ⟨𝒞.part b0 ∪ B, ?_, Finset.subset_union_right⟩
      rw [moveIntoCluster_parts]
      exact Finset.mem_insert_self _ _
    · simp only [hbig, ↓reduceDIte]
      refine (isRespecting_iff_exists_subset hBne _).mpr ⟨B, ?_, Finset.Subset.refl B⟩
      rw [extractCluster_parts]
      exact Finset.mem_insert_self _ _
  · simp only [hBne, ↓reduceDIte]
    rw [Finset.not_nonempty_iff_eq_empty] at hBne
    subst hBne
    exact isRespecting_empty 𝒞

omit [Fintype V] [DecidableEq V] in
private theorem card_mul_eq_pos_add_neg_of_complete (G' : SignedGraph V) [DecidableRel G'.pos.Adj]
    [DecidableRel G'.neg.Adj] (hG' : G'.IsComplete) {A W : Finset V} (hdisj : Disjoint A W) :
    A.card * W.card = (G'.posEdgesBetween A W).card + (G'.negEdgesBetween A W).card := by
  classical
  rw [← Finset.card_product, ← Finset.card_union_of_disjoint]
  · congr 1
    ext ⟨a, w⟩
    simp only [Finset.mem_product, Finset.mem_union, SignedGraph.mem_posEdgesBetween,
      SignedGraph.mem_negEdgesBetween]
    constructor
    · rintro ⟨ha, hw⟩
      have hne : a ≠ w := fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hw)
      rcases (G'.isComplete_iff.mp hG') a w hne with hp | hn
      · exact Or.inl ⟨ha, hw, hp⟩
      · exact Or.inr ⟨ha, hw, hn⟩
    · rintro (⟨ha, hw, _⟩ | ⟨ha, hw, _⟩) <;> exact ⟨ha, hw⟩
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [SignedGraph.mem_posEdgesBetween, SignedGraph.mem_negEdgesBetween] at hp1 hp2
    exact G'.not_neg_adj_of_pos hp1.2.2 hp2.2.2

private theorem card_posEdgesBetween_le_posMistakes (G' : SignedGraph V) [DecidableRel G'.pos.Adj]
    {A W : Finset V} (hdisj : Disjoint A W) (𝒦 : Clustering V)
    (hsep : ∀ a ∈ A, ∀ w ∈ W, 𝒦.part a ≠ 𝒦.part w) :
    (G'.posEdgesBetween A W).card ≤ G'.posMistakes 𝒦 := by
  rw [G'.posMistakes_eq_card_filter 𝒦]
  refine Finset.card_le_card_of_injOn (fun p => s(p.1, p.2)) ?_ ?_
  · intro ⟨a, w⟩ hp
    simp only [Finset.mem_coe, SignedGraph.mem_posEdgesBetween, Finset.mem_filter,
      SimpleGraph.mem_edgeFinset, Sym2.lift_mk, decide_eq_true_eq] at hp ⊢
    exact ⟨hp.2.2, hsep a hp.1 w hp.2.1⟩
  · intro ⟨a₁, w₁⟩ hp₁ ⟨a₂, w₂⟩ hp₂ heq
    simp only [Finset.mem_coe, SignedGraph.mem_posEdgesBetween] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨h1, _⟩
    · rfl
    · dsimp only at h1
      exact absurd hp₂.2.1 (Finset.disjoint_left.mp hdisj (h1 ▸ hp₁.1))

private theorem card_negEdgesBetween_le_negMistakes (G' : SignedGraph V) [DecidableRel G'.neg.Adj]
    {A W : Finset V} (hdisj : Disjoint A W) (𝒦 : Clustering V)
    (hsame : ∀ a ∈ A, ∀ w ∈ W, 𝒦.part a = 𝒦.part w) :
    (G'.negEdgesBetween A W).card ≤ G'.negMistakes 𝒦 := by
  rw [G'.negMistakes_eq_card_filter 𝒦]
  refine Finset.card_le_card_of_injOn (fun p => s(p.1, p.2)) ?_ ?_
  · intro ⟨a, w⟩ hp
    simp only [Finset.mem_coe, SignedGraph.mem_negEdgesBetween, Finset.mem_filter,
      SimpleGraph.mem_edgeFinset, Sym2.lift_mk, decide_eq_true_eq] at hp ⊢
    exact ⟨hp.2.2, hsame a hp.1 w hp.2.1⟩
  · intro ⟨a₁, w₁⟩ hp₁ ⟨a₂, w₂⟩ hp₂ heq
    simp only [Finset.mem_coe, SignedGraph.mem_negEdgesBetween] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨h1, _⟩
    · rfl
    · dsimp only at h1
      exact absurd hp₂.2.1 (Finset.disjoint_left.mp hdisj (h1 ▸ hp₁.1))

/-- **Universal `2α + 2` block-respecting rounding theorem**: on any complete signed graph `G'`
where `B` is a positive clique, rounding ANY clustering `𝒞` via `respectBlock 𝒞 B` satisfies
`G'.mistakes (respectBlock 𝒞 B) ≤ 2 * G'.mistakes 𝒞 + 2 * G'.mistakes 𝒪` against every
`B`-respecting clustering `𝒪`. -/
theorem mistakes_respectBlock_le [LinearOrder V] (G' : SignedGraph V) [DecidableRel G'.pos.Adj]
    [DecidableRel G'.neg.Adj] {B : Finset V} (hG' : G'.IsComplete)
    (hBpos : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → G'.pos.Adj u v)
    (𝒞 𝒪 : Clustering V) (h𝒪_resp : IsRespecting B 𝒪) :
    G'.mistakes (respectBlock 𝒞 B) ≤ 2 * G'.mistakes 𝒞 + 2 * G'.mistakes 𝒪 := by
  unfold respectBlock
  by_cases hBne : B.Nonempty
  · simp only [hBne, ↓reduceDIte]
    obtain ⟨b_any, hb_any⟩ := hBne
    set C_B := 𝒪.part b_any
    have h𝒪_part_B : ∀ b ∈ B, 𝒪.part b = C_B := fun b hb => h𝒪_resp b hb b_any hb_any
    by_cases hbig : (B.filter (fun b => B.card ≤ 2 * (𝒞.part b ∩ B).card)).Nonempty
    · -- Case 1: move `B` into `Pstar = 𝒞.part b0` with `|B \ Pstar| ≤ |B ∩ Pstar|`.
      simp only [hbig, ↓reduceDIte]
      set bigVerts := B.filter (fun b => B.card ≤ 2 * (𝒞.part b ∩ B).card)
      set b0 := bigVerts.min' hbig
      have hb0_mem : b0 ∈ bigVerts := Finset.min'_mem bigVerts hbig
      set Pstar := 𝒞.part b0
      have hPstar_mem : Pstar ∈ 𝒞.parts := 𝒞.part_mem.mpr (Finset.mem_univ b0)
      set 𝒞' := moveIntoCluster 𝒞 B Pstar hPstar_mem
      set B_in := Pstar ∩ B
      set B_out := B \ Pstar
      have hBout_le_Bin : B_out.card ≤ B_in.card := by
        have h1 : B_out.card + B_in.card = B.card := by
          calc B_out.card + B_in.card
              = (B \ Pstar).card + (B ∩ Pstar).card := by rw [Finset.inter_comm]
            _ = ((B \ Pstar) ∪ (B ∩ Pstar)).card :=
                (Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter B Pstar)).symm
            _ = B.card := by rw [Finset.sdiff_union_inter]
        have h2 : B.card ≤ 2 * B_in.card := (Finset.mem_filter.mp hb0_mem).2
        omega
      have hpart_in : ∀ x ∈ Pstar ∪ B, 𝒞'.part x = Pstar ∪ B := fun x hx =>
        𝒞'.part_eq_of_mem (by rw [moveIntoCluster_parts]; exact Finset.mem_insert_self _ _) hx
      have hpart_out : ∀ x, x ∉ Pstar ∪ B → 𝒞'.part x = 𝒞.part x \ B := by
        intro x hx
        have hxPstar : x ∉ Pstar := fun h => hx (Finset.mem_union_left _ h)
        have hxB : x ∉ B := fun h => hx (Finset.mem_union_right _ h)
        have hPx_ne : 𝒞.part x ≠ Pstar := fun h => hxPstar (h ▸ 𝒞.mem_part (Finset.mem_univ x))
        have hmem : 𝒞.part x \ B ∈ 𝒞'.parts := by
          rw [moveIntoCluster_parts]
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_image, Finset.mem_erase]
          right
          exact ⟨⟨𝒞.part x, ⟨hPx_ne, 𝒞.part_mem.mpr (Finset.mem_univ x)⟩, rfl⟩,
            ⟨x, Finset.mem_sdiff.mpr ⟨𝒞.mem_part (Finset.mem_univ x), hxB⟩⟩⟩
        exact 𝒞'.part_eq_of_mem hmem (Finset.mem_sdiff.mpr ⟨𝒞.mem_part (Finset.mem_univ x), hxB⟩)
      -- 1a. Negative mistakes of `𝒞'`.
      have hneg_le : G'.negMistakes 𝒞' ≤
          G'.negMistakes 𝒞 + (G'.negEdgesBetween B_out (Pstar \ B)).card := by
        rw [G'.negMistakes_eq_card_filter 𝒞', G'.negMistakes_eq_card_filter 𝒞]
        set E_old := G'.neg.edgeFinset.filter fun e =>
          Sym2.lift ⟨fun u v => decide (𝒞.part u = 𝒞.part v), fun _ _ => by simp [eq_comm]⟩ e = true
        set E_new := (G'.negEdgesBetween B_out (Pstar \ B)).image (fun p => s(p.1, p.2))
        have hcov : (G'.neg.edgeFinset.filter fun e =>
            Sym2.lift ⟨fun u v => decide (𝒞'.part u = 𝒞'.part v),
              fun _ _ => by simp [eq_comm]⟩ e = true) ⊆ E_old ∪ E_new := by
          intro e he
          induction e using Sym2.ind with
          | _ u v =>
            simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
              decide_eq_true_eq] at he
            by_cases hu : u ∈ Pstar ∪ B
            · have hv : v ∈ Pstar ∪ B := by
                have h1 := hpart_in u hu
                rw [he.2] at h1
                exact h1 ▸ 𝒞'.mem_part (Finset.mem_univ v)
              by_cases huP : u ∈ Pstar
              · by_cases hvP : v ∈ Pstar
                · refine Finset.mem_union_left _ ?_
                  simp only [E_old, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
                    decide_eq_true_eq]
                  exact ⟨he.1, (𝒞.part_eq_of_mem hPstar_mem huP).trans
                    (𝒞.part_eq_of_mem hPstar_mem hvP).symm⟩
                · have hvB : v ∈ B := (Finset.mem_union.mp hv).resolve_left hvP
                  by_cases huB : u ∈ B
                  · exact absurd he.1 (G'.not_neg_adj_of_pos (hBpos u huB v hvB he.1.ne))
                  · refine Finset.mem_union_right _
                      (Finset.mem_image.mpr ⟨(v, u), ?_, Sym2.eq_swap⟩)
                    simp only [SignedGraph.mem_negEdgesBetween, B_out, Finset.mem_sdiff]
                    exact ⟨⟨hvB, hvP⟩, ⟨huP, huB⟩, he.1.symm⟩
              · have huB : u ∈ B := (Finset.mem_union.mp hu).resolve_left huP
                by_cases hvB : v ∈ B
                · exact absurd he.1 (G'.not_neg_adj_of_pos (hBpos u huB v hvB he.1.ne))
                · have hvP : v ∈ Pstar := (Finset.mem_union.mp hv).resolve_right hvB
                  refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(u, v), ?_, rfl⟩)
                  simp only [SignedGraph.mem_negEdgesBetween, B_out, Finset.mem_sdiff]
                  exact ⟨⟨huB, huP⟩, ⟨hvP, hvB⟩, he.1⟩
            · refine Finset.mem_union_left _ ?_
              simp only [E_old, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
                decide_eq_true_eq]
              have hv_in : v ∈ 𝒞.part u \ B := by
                have : v ∈ 𝒞'.part v := 𝒞'.mem_part (Finset.mem_univ v)
                rw [← he.2, hpart_out u hu] at this
                exact this
              exact ⟨he.1, ((𝒞.mem_part_iff_part_eq_part (Finset.mem_univ v)
                (Finset.mem_univ u)).mp (Finset.mem_sdiff.mp hv_in).1).symm⟩
        calc _ ≤ (E_old ∪ E_new).card := Finset.card_le_card hcov
          _ ≤ E_old.card + E_new.card := Finset.card_union_le _ _
          _ ≤ E_old.card + (G'.negEdgesBetween B_out (Pstar \ B)).card :=
              Nat.add_le_add_left Finset.card_image_le _
      set W_in := (Pstar \ B) ∩ C_B
      set W_out := (Pstar \ B) \ C_B
      have hPstar_split : Pstar \ B = W_in ∪ W_out := by
        rw [Finset.union_comm, Finset.sdiff_union_inter]
      have hneg_extra : (G'.negEdgesBetween B_out (Pstar \ B)).card ≤
          G'.mistakes 𝒪 + G'.negMistakes 𝒞 := by
        have h1 : (G'.negEdgesBetween B_out (Pstar \ B)).card ≤
            (G'.negEdgesBetween B_out W_in).card + (G'.negEdgesBetween B_out W_out).card := by
          rw [hPstar_split]
          exact G'.card_negEdgesBetween_union_right_le B_out W_in W_out
        have hWin : (G'.negEdgesBetween B_out W_in).card ≤ G'.negMistakes 𝒪 :=
          card_negEdgesBetween_le_negMistakes G'
            (Finset.disjoint_left.mpr fun x hx1 hx2 =>
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).1).2 (Finset.mem_sdiff.mp hx1).1)
            𝒪 (fun a ha w hw => (h𝒪_part_B a (Finset.mem_sdiff.mp ha).1).trans
              ((𝒪.mem_part_iff_part_eq_part (Finset.mem_univ w) (Finset.mem_univ b_any)).mp
                (Finset.mem_inter.mp hw).2).symm)
        have hdisj_in_out : Disjoint B_in W_out :=
          Finset.disjoint_left.mpr fun x hx1 hx2 =>
            (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx2).1).2 (Finset.mem_inter.mp hx1).2
        have hWout :
            (G'.negEdgesBetween B_out W_out).card ≤ G'.posMistakes 𝒪 + G'.negMistakes 𝒞 := by
          calc (G'.negEdgesBetween B_out W_out).card
              ≤ B_out.card * W_out.card := G'.card_negEdgesBetween_le B_out W_out
            _ ≤ B_in.card * W_out.card := Nat.mul_le_mul_right _ hBout_le_Bin
            _ = (G'.posEdgesBetween B_in W_out).card + (G'.negEdgesBetween B_in W_out).card :=
                card_mul_eq_pos_add_neg_of_complete G' hG' hdisj_in_out
            _ ≤ G'.posMistakes 𝒪 + G'.negMistakes 𝒞 := by
                refine Nat.add_le_add ?_ ?_
                · exact card_posEdgesBetween_le_posMistakes G' hdisj_in_out 𝒪 fun a ha w hw h =>
                    (Finset.mem_sdiff.mp hw).2
                      (((h𝒪_part_B a (Finset.mem_inter.mp ha).2).symm.trans h) ▸
                        𝒪.mem_part (Finset.mem_univ w))
                · exact card_negEdgesBetween_le_negMistakes G' hdisj_in_out 𝒞 fun a ha w hw =>
                    (𝒞.part_eq_of_mem hPstar_mem (Finset.mem_inter.mp ha).1).trans
                      (𝒞.part_eq_of_mem hPstar_mem
                        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).1).symm
        rw [G'.mistakes_eq_add 𝒪]
        omega
      -- 1b. Positive mistakes of `𝒞'`.
      set W_all_in := ((Finset.univ \ Pstar) \ B) ∩ C_B
      set W_all_out := ((Finset.univ \ Pstar) \ B) \ C_B
      have hpos_le : G'.posMistakes 𝒞' ≤ G'.posMistakes 𝒞 +
          (G'.posEdgesBetween B_out W_all_out).card +
          (G'.posEdgesBetween B_out W_all_in).card := by
        rw [G'.posMistakes_eq_card_filter 𝒞', G'.posMistakes_eq_card_filter 𝒞]
        set E_old := G'.pos.edgeFinset.filter fun e =>
          Sym2.lift ⟨fun u v => decide (𝒞.part u ≠ 𝒞.part v), fun _ _ => by simp [ne_comm]⟩ e = true
        set E_out := (G'.posEdgesBetween B_out W_all_out).image (fun p => s(p.1, p.2))
        set E_in := (G'.posEdgesBetween B_out W_all_in).image (fun p => s(p.1, p.2))
        have hcov : (G'.pos.edgeFinset.filter fun e =>
            Sym2.lift ⟨fun u v => decide (𝒞'.part u ≠ 𝒞'.part v),
              fun _ _ => by simp [ne_comm]⟩ e = true) ⊆ E_old ∪ (E_out ∪ E_in) := by
          intro e he
          induction e using Sym2.ind with
          | _ u v =>
            simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
              decide_eq_true_eq] at he
            by_cases hsame : 𝒞.part u = 𝒞.part v
            · have hP_ne_Pstar : 𝒞.part u ≠ Pstar := by
                intro hP
                have huP : u ∈ Pstar := hP ▸ 𝒞.mem_part (Finset.mem_univ u)
                have hvP : v ∈ Pstar := (hsame ▸ hP) ▸ 𝒞.mem_part (Finset.mem_univ v)
                exact he.2 ((hpart_in u (Finset.mem_union_left _ huP)).trans
                  (hpart_in v (Finset.mem_union_left _ hvP)).symm)
              have hu_notP : u ∉ Pstar := fun h => hP_ne_Pstar (𝒞.part_eq_of_mem hPstar_mem h)
              have hv_notP : v ∉ Pstar := fun h =>
                hP_ne_Pstar (hsame.trans (𝒞.part_eq_of_mem hPstar_mem h))
              have hnot_both_out : ¬ (u ∉ B ∧ v ∉ B) := by
                rintro ⟨huB, hvB⟩
                have hu' : u ∉ Pstar ∪ B := by simp [hu_notP, huB]
                have hv' : v ∉ Pstar ∪ B := by simp [hv_notP, hvB]
                exact he.2 ((hpart_out u hu').trans (hsame ▸ (hpart_out v hv').symm))
              have hnot_both_in : ¬ (u ∈ B ∧ v ∈ B) := by
                rintro ⟨huB, hvB⟩
                exact he.2 ((hpart_in u (Finset.mem_union_right _ huB)).trans
                  (hpart_in v (Finset.mem_union_right _ hvB)).symm)
              refine Finset.mem_union_right _ ?_
              by_cases huB : u ∈ B
              · have hvB : v ∉ B := fun h => hnot_both_in ⟨huB, h⟩
                have hvW : v ∈ (Finset.univ \ Pstar) \ B := by simp [hv_notP, hvB]
                by_cases hvCB : v ∈ C_B
                · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(u, v),
                    (G'.mem_posEdgesBetween).mpr ⟨Finset.mem_sdiff.mpr ⟨huB, hu_notP⟩,
                      Finset.mem_inter.mpr ⟨hvW, hvCB⟩, he.1⟩, rfl⟩)
                · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(u, v),
                    (G'.mem_posEdgesBetween).mpr ⟨Finset.mem_sdiff.mpr ⟨huB, hu_notP⟩,
                      Finset.mem_sdiff.mpr ⟨hvW, hvCB⟩, he.1⟩, rfl⟩)
              · have hvB : v ∈ B := by by_contra h; exact hnot_both_out ⟨huB, h⟩
                have huW : u ∈ (Finset.univ \ Pstar) \ B := by simp [hu_notP, huB]
                by_cases huCB : u ∈ C_B
                · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(v, u),
                    (G'.mem_posEdgesBetween).mpr ⟨Finset.mem_sdiff.mpr ⟨hvB, hv_notP⟩,
                      Finset.mem_inter.mpr ⟨huW, huCB⟩, he.1.symm⟩, Sym2.eq_swap⟩)
                · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(v, u),
                    (G'.mem_posEdgesBetween).mpr ⟨Finset.mem_sdiff.mpr ⟨hvB, hv_notP⟩,
                      Finset.mem_sdiff.mpr ⟨huW, huCB⟩, he.1.symm⟩, Sym2.eq_swap⟩)
            · refine Finset.mem_union_left _ ?_
              simp only [E_old, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
                decide_eq_true_eq]
              exact ⟨he.1, hsame⟩
        calc _ ≤ (E_old ∪ (E_out ∪ E_in)).card := Finset.card_le_card hcov
          _ ≤ E_old.card + (E_out ∪ E_in).card := Finset.card_union_le _ _
          _ ≤ E_old.card + (E_out.card + E_in.card) :=
              Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ ≤ E_old.card + ((G'.posEdgesBetween B_out W_all_out).card +
                (G'.posEdgesBetween B_out W_all_in).card) :=
              Nat.add_le_add_left (Nat.add_le_add Finset.card_image_le Finset.card_image_le) _
          _ = E_old.card + (G'.posEdgesBetween B_out W_all_out).card +
                (G'.posEdgesBetween B_out W_all_in).card := by omega
      have hpos_out : (G'.posEdgesBetween B_out W_all_out).card ≤ G'.posMistakes 𝒪 :=
        card_posEdgesBetween_le_posMistakes G'
          (Finset.disjoint_left.mpr fun x hx1 hx2 =>
            (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx2).1).2 (Finset.mem_sdiff.mp hx1).1)
          𝒪 (fun a ha w hw h => (Finset.mem_sdiff.mp hw).2
            (((h𝒪_part_B a (Finset.mem_sdiff.mp ha).1).symm.trans h) ▸
              𝒪.mem_part (Finset.mem_univ w)))
      have hdisj_Bin_Win : Disjoint B_in W_all_in :=
        Finset.disjoint_left.mpr fun x hx1 hx2 =>
          (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).1).2 (Finset.mem_inter.mp hx1).2
      have hpos_in : (G'.posEdgesBetween B_out W_all_in).card ≤
          G'.posMistakes 𝒞 + G'.negMistakes 𝒪 := by
        calc (G'.posEdgesBetween B_out W_all_in).card
            ≤ B_out.card * W_all_in.card := G'.card_posEdgesBetween_le B_out W_all_in
          _ ≤ B_in.card * W_all_in.card := Nat.mul_le_mul_right _ hBout_le_Bin
          _ = (G'.posEdgesBetween B_in W_all_in).card + (G'.negEdgesBetween B_in W_all_in).card :=
              card_mul_eq_pos_add_neg_of_complete G' hG' hdisj_Bin_Win
          _ ≤ G'.posMistakes 𝒞 + G'.negMistakes 𝒪 := by
              refine Nat.add_le_add ?_ ?_
              · exact card_posEdgesBetween_le_posMistakes G' hdisj_Bin_Win 𝒞 fun a ha w hw h =>
                  (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_inter.mp hw).1).1).2
                    (((𝒞.part_eq_of_mem hPstar_mem (Finset.mem_inter.mp ha).1).symm.trans h) ▸
                      𝒞.mem_part (Finset.mem_univ w))
              · exact card_negEdgesBetween_le_negMistakes G' hdisj_Bin_Win 𝒪 fun a ha w hw =>
                  (h𝒪_part_B a (Finset.mem_inter.mp ha).2).trans
                    ((𝒪.mem_part_iff_part_eq_part (Finset.mem_univ w) (Finset.mem_univ b_any)).mp
                      (Finset.mem_inter.mp hw).2).symm
      rw [G'.mistakes_eq_add 𝒪] at hneg_extra
      rw [G'.mistakes_eq_add 𝒞', G'.mistakes_eq_add 𝒞, G'.mistakes_eq_add 𝒪]
      omega
    · -- Case 2: extract `B` into its own cluster (`∀ P ∈ 𝒞.parts, 2 * (P ∩ B).card < B.card`).
      simp only [hbig, ↓reduceDIte]
      set bigVerts := B.filter (fun b => B.card ≤ 2 * (𝒞.part b ∩ B).card)
      set 𝒞' := extractCluster 𝒞 B (show B.Nonempty from ⟨b_any, hb_any⟩)
      have hsmall_B : ∀ P ∈ 𝒞.parts, (P ∩ B).card ≤ (B \ P).card := by
        intro P hP
        have hlt : 2 * (P ∩ B).card < B.card := by
          by_cases hne : (P ∩ B).Nonempty
          · obtain ⟨b, hb⟩ := hne
            have hbP := (Finset.mem_inter.mp hb).1
            have hbB := (Finset.mem_inter.mp hb).2
            have hnot : b ∉ bigVerts := fun h => hbig ⟨b, h⟩
            simp only [bigVerts, Finset.mem_filter, hbB, true_and, 𝒞.part_eq_of_mem hP hbP,
              not_le] at hnot
            exact hnot
          · rw [Finset.not_nonempty_iff_eq_empty] at hne
            rw [hne, Finset.card_empty]
            have hpos : 0 < B.card := Finset.card_pos.mpr ⟨b_any, hb_any⟩
            omega
        have hsum : (B \ P).card + (P ∩ B).card = B.card := by
          calc (B \ P).card + (P ∩ B).card
              = (B \ P).card + (B ∩ P).card := by rw [Finset.inter_comm]
            _ = ((B \ P) ∪ (B ∩ P)).card :=
                (Finset.card_union_of_disjoint (Finset.disjoint_sdiff_inter B P)).symm
            _ = B.card := by rw [Finset.sdiff_union_inter]
        omega
      have hpart_B : ∀ x ∈ B, 𝒞'.part x = B := fun x hx =>
        𝒞'.part_eq_of_mem
          (by dsimp only [𝒞']; rw [extractCluster_parts]; exact Finset.mem_insert_self _ _) hx
      have hpart_out : ∀ x, x ∉ B → 𝒞'.part x = 𝒞.part x \ B := by
        intro x hx
        have hmem : 𝒞.part x \ B ∈ 𝒞'.parts := by
          dsimp only [𝒞']
          rw [extractCluster_parts]
          simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_image]
          right
          exact ⟨⟨𝒞.part x, 𝒞.part_mem.mpr (Finset.mem_univ x), rfl⟩,
            ⟨x, Finset.mem_sdiff.mpr ⟨𝒞.mem_part (Finset.mem_univ x), hx⟩⟩⟩
        exact 𝒞'.part_eq_of_mem hmem (Finset.mem_sdiff.mpr ⟨𝒞.mem_part (Finset.mem_univ x), hx⟩)
      have hneg_le : G'.negMistakes 𝒞' ≤ G'.negMistakes 𝒞 := by
        rw [G'.negMistakes_eq_card_filter 𝒞', G'.negMistakes_eq_card_filter 𝒞]
        refine Finset.card_le_card fun e he => ?_
        induction e using Sym2.ind with
        | _ u v =>
          simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
            decide_eq_true_eq] at he ⊢
          refine ⟨he.1, ?_⟩
          by_cases huB : u ∈ B
          · have hvB : v ∈ B := by
              have : v ∈ 𝒞'.part v := 𝒞'.mem_part (Finset.mem_univ v)
              rw [← he.2, hpart_B u huB] at this
              exact this
            exact absurd he.1 (G'.not_neg_adj_of_pos (hBpos u huB v hvB he.1.ne))
          · have hv_in : v ∈ 𝒞.part u \ B := by
              have : v ∈ 𝒞'.part v := 𝒞'.mem_part (Finset.mem_univ v)
              rw [← he.2, hpart_out u huB] at this
              exact this
            exact ((𝒞.mem_part_iff_part_eq_part (Finset.mem_univ v)
              (Finset.mem_univ u)).mp (Finset.mem_sdiff.mp hv_in).1).symm
      set W_out := (Finset.univ \ B) \ C_B
      have hpos_le : G'.posMistakes 𝒞' ≤ G'.posMistakes 𝒞 +
          (G'.posEdgesBetween B W_out).card +
          ∑ P ∈ 𝒞.parts, (G'.posEdgesBetween (P ∩ B) ((P \ B) ∩ C_B)).card := by
        rw [G'.posMistakes_eq_card_filter 𝒞', G'.posMistakes_eq_card_filter 𝒞]
        set E_old := G'.pos.edgeFinset.filter fun e =>
          Sym2.lift ⟨fun u v => decide (𝒞.part u ≠ 𝒞.part v), fun _ _ => by simp [ne_comm]⟩ e = true
        set E_out := (G'.posEdgesBetween B W_out).image (fun p => s(p.1, p.2))
        set E_inP := fun P =>
          (G'.posEdgesBetween (P ∩ B) ((P \ B) ∩ C_B)).image (fun p => s(p.1, p.2))
        have hcov : (G'.pos.edgeFinset.filter fun e =>
            Sym2.lift ⟨fun u v => decide (𝒞'.part u ≠ 𝒞'.part v),
              fun _ _ => by simp [ne_comm]⟩ e = true) ⊆
            E_old ∪ (E_out ∪ 𝒞.parts.biUnion E_inP) := by
          intro e he
          induction e using Sym2.ind with
          | _ u v =>
            simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
              decide_eq_true_eq] at he
            by_cases hsame : 𝒞.part u = 𝒞.part v
            · refine Finset.mem_union_right _ ?_
              have hnot_both_in : ¬ (u ∈ B ∧ v ∈ B) := fun ⟨hu, hv⟩ =>
                he.2 ((hpart_B u hu).trans (hpart_B v hv).symm)
              have hnot_both_out : ¬ (u ∉ B ∧ v ∉ B) := fun ⟨hu, hv⟩ =>
                he.2 ((hpart_out u hu).trans (hsame ▸ (hpart_out v hv).symm))
              by_cases huB : u ∈ B
              · have hvB : v ∉ B := fun h => hnot_both_in ⟨huB, h⟩
                by_cases hvCB : v ∈ C_B
                · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                    ⟨𝒞.part u, 𝒞.part_mem.mpr (Finset.mem_univ u),
                      Finset.mem_image.mpr ⟨(u, v), ?_, rfl⟩⟩)
                  simp only [SignedGraph.mem_posEdgesBetween, Finset.mem_inter, Finset.mem_sdiff]
                  exact ⟨⟨𝒞.mem_part (Finset.mem_univ u), huB⟩,
                    ⟨⟨hsame ▸ 𝒞.mem_part (Finset.mem_univ v), hvB⟩, hvCB⟩, he.1⟩
                · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(u, v), ?_, rfl⟩)
                  simp only [SignedGraph.mem_posEdgesBetween, W_out, Finset.mem_sdiff,
                    Finset.mem_univ, true_and]
                  exact ⟨huB, ⟨hvB, hvCB⟩, he.1⟩
              · have hvB : v ∈ B := by by_contra h; exact hnot_both_out ⟨huB, h⟩
                by_cases huCB : u ∈ C_B
                · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr
                    ⟨𝒞.part v, 𝒞.part_mem.mpr (Finset.mem_univ v),
                      Finset.mem_image.mpr ⟨(v, u), ?_, Sym2.eq_swap⟩⟩)
                  simp only [SignedGraph.mem_posEdgesBetween, Finset.mem_inter, Finset.mem_sdiff]
                  exact ⟨⟨𝒞.mem_part (Finset.mem_univ v), hvB⟩,
                    ⟨⟨hsame.symm ▸ 𝒞.mem_part (Finset.mem_univ u), huB⟩, huCB⟩, he.1.symm⟩
                · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(v, u), ?_, Sym2.eq_swap⟩)
                  simp only [SignedGraph.mem_posEdgesBetween, W_out, Finset.mem_sdiff,
                    Finset.mem_univ, true_and]
                  exact ⟨hvB, ⟨huB, huCB⟩, he.1.symm⟩
            · refine Finset.mem_union_left _ ?_
              simp only [E_old, Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
                decide_eq_true_eq]
              exact ⟨he.1, hsame⟩
        calc _ ≤ (E_old ∪ (E_out ∪ 𝒞.parts.biUnion E_inP)).card := Finset.card_le_card hcov
          _ ≤ E_old.card + (E_out ∪ 𝒞.parts.biUnion E_inP).card := Finset.card_union_le _ _
          _ ≤ E_old.card + (E_out.card + (𝒞.parts.biUnion E_inP).card) :=
              Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ ≤ E_old.card + ((G'.posEdgesBetween B W_out).card +
                ∑ P ∈ 𝒞.parts, (E_inP P).card) :=
              Nat.add_le_add_left (Nat.add_le_add Finset.card_image_le Finset.card_biUnion_le) _
          _ ≤ E_old.card + ((G'.posEdgesBetween B W_out).card +
                ∑ P ∈ 𝒞.parts, (G'.posEdgesBetween (P ∩ B) ((P \ B) ∩ C_B)).card) :=
              Nat.add_le_add_left (Nat.add_le_add_left
                (Finset.sum_le_sum fun _ _ => Finset.card_image_le) _) _
          _ = E_old.card + (G'.posEdgesBetween B W_out).card +
                ∑ P ∈ 𝒞.parts, (G'.posEdgesBetween (P ∩ B) ((P \ B) ∩ C_B)).card := by omega
      have hpos_out : (G'.posEdgesBetween B W_out).card ≤ G'.posMistakes 𝒪 :=
        card_posEdgesBetween_le_posMistakes G'
          (Finset.disjoint_left.mpr fun x hx1 hx2 =>
            (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hx2).1).2 hx1)
          𝒪 (fun a ha w hw h => (Finset.mem_sdiff.mp hw).2
            (((h𝒪_part_B a ha).symm.trans h) ▸ 𝒪.mem_part (Finset.mem_univ w)))
      have hsum_in : ∑ P ∈ 𝒞.parts, (G'.posEdgesBetween (P ∩ B) ((P \ B) ∩ C_B)).card ≤
          G'.posMistakes 𝒞 + G'.negMistakes 𝒪 := by
        have hstep : ∑ P ∈ 𝒞.parts, (G'.posEdgesBetween (P ∩ B) ((P \ B) ∩ C_B)).card ≤
            (∑ P ∈ 𝒞.parts, (G'.posEdgesBetween (B \ P) ((P \ B) ∩ C_B)).card) +
            (∑ P ∈ 𝒞.parts, (G'.negEdgesBetween (B \ P) ((P \ B) ∩ C_B)).card) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun P hP => ?_
          have hdisj : Disjoint (B \ P) ((P \ B) ∩ C_B) :=
            Finset.disjoint_left.mpr fun x hx1 hx2 =>
              (Finset.mem_sdiff.mp (Finset.mem_inter.mp hx2).1).2 (Finset.mem_sdiff.mp hx1).1
          calc (G'.posEdgesBetween (P ∩ B) ((P \ B) ∩ C_B)).card
              ≤ (P ∩ B).card * ((P \ B) ∩ C_B).card := G'.card_posEdgesBetween_le _ _
            _ ≤ (B \ P).card * ((P \ B) ∩ C_B).card := Nat.mul_le_mul_right _ (hsmall_B P hP)
            _ = (G'.posEdgesBetween (B \ P) ((P \ B) ∩ C_B)).card +
                  (G'.negEdgesBetween (B \ P) ((P \ B) ∩ C_B)).card :=
                card_mul_eq_pos_add_neg_of_complete G' hG' hdisj
        have hpos_sum : ∑ P ∈ 𝒞.parts, (G'.posEdgesBetween (B \ P) ((P \ B) ∩ C_B)).card ≤
            G'.posMistakes 𝒞 := by
          rw [G'.posMistakes_eq_card_filter 𝒞]
          let imgP (P : Finset V) : Finset (Sym2 V) :=
            (G'.posEdgesBetween (B \ P) ((P \ B) ∩ C_B)).image (fun p => s(p.1, p.2))
          have hinjP : ∀ P ∈ 𝒞.parts, (imgP P).card =
              (G'.posEdgesBetween (B \ P) ((P \ B) ∩ C_B)).card := by
            intro P _
            refine Finset.card_image_of_injOn fun ⟨a₁, w₁⟩ hp₁ ⟨a₂, w₂⟩ hp₂ heq => ?_
            simp only [Finset.mem_coe, SignedGraph.mem_posEdgesBetween] at hp₁ hp₂
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨h1, _⟩
            · rfl
            · dsimp only at h1
              exact absurd (h1 ▸ (Finset.mem_sdiff.mp hp₁.1).1)
                (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp₂.2.1).1).2
          have hdisj_img : Set.PairwiseDisjoint (𝒞.parts : Set (Finset V)) imgP := by
            intro P₁ hP₁ P₂ hP₂ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro e he₁ he₂
            obtain ⟨⟨a₁, w₁⟩, hp₁, rfl⟩ := Finset.mem_image.mp he₁
            obtain ⟨⟨a₂, w₂⟩, hp₂, heq⟩ := Finset.mem_image.mp he₂
            simp only [SignedGraph.mem_posEdgesBetween, Finset.mem_sdiff, Finset.mem_inter]
              at hp₁ hp₂
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨h1, _⟩
            · exact Finset.disjoint_left.mp (𝒞.disjoint hP₁ hP₂ hne) hp₁.2.1.1.1 hp₂.2.1.1.1
            · dsimp only at h1
              exact hp₁.2.1.1.2 (h1 ▸ hp₂.1.1)
          have hsub_pos : 𝒞.parts.biUnion imgP ⊆ G'.pos.edgeFinset.filter fun e =>
              Sym2.lift ⟨fun u v => decide (𝒞.part u ≠ 𝒞.part v),
                fun _ _ => by simp [ne_comm]⟩ e = true := by
            intro e he
            obtain ⟨P, hP, hmem⟩ := Finset.mem_biUnion.mp he
            obtain ⟨⟨a, w⟩, hp, rfl⟩ := Finset.mem_image.mp hmem
            simp only [SignedGraph.mem_posEdgesBetween, Finset.mem_sdiff, Finset.mem_inter] at hp
            simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
              decide_eq_true_eq]
            refine ⟨hp.2.2, fun h => hp.1.2 ?_⟩
            rw [← 𝒞.part_eq_of_mem hP hp.2.1.1.1, ← h]
            exact 𝒞.mem_part (Finset.mem_univ a)
          calc ∑ P ∈ 𝒞.parts, (G'.posEdgesBetween (B \ P) ((P \ B) ∩ C_B)).card
              = ∑ P ∈ 𝒞.parts, (imgP P).card :=
                Finset.sum_congr rfl fun P hP => (hinjP P hP).symm
            _ = (𝒞.parts.biUnion imgP).card := (Finset.card_biUnion hdisj_img).symm
            _ ≤ _ := Finset.card_le_card hsub_pos
        have hneg_sum : ∑ P ∈ 𝒞.parts, (G'.negEdgesBetween (B \ P) ((P \ B) ∩ C_B)).card ≤
            G'.negMistakes 𝒪 := by
          rw [G'.negMistakes_eq_card_filter 𝒪]
          let imgP (P : Finset V) : Finset (Sym2 V) :=
            (G'.negEdgesBetween (B \ P) ((P \ B) ∩ C_B)).image (fun p => s(p.1, p.2))
          have hinjP : ∀ P ∈ 𝒞.parts, (imgP P).card =
              (G'.negEdgesBetween (B \ P) ((P \ B) ∩ C_B)).card := by
            intro P _
            refine Finset.card_image_of_injOn fun ⟨a₁, w₁⟩ hp₁ ⟨a₂, w₂⟩ hp₂ heq => ?_
            simp only [Finset.mem_coe, SignedGraph.mem_negEdgesBetween] at hp₁ hp₂
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨h1, _⟩
            · rfl
            · dsimp only at h1
              exact absurd (h1 ▸ (Finset.mem_sdiff.mp hp₁.1).1)
                (Finset.mem_sdiff.mp (Finset.mem_inter.mp hp₂.2.1).1).2
          have hdisj_img : Set.PairwiseDisjoint (𝒞.parts : Set (Finset V)) imgP := by
            intro P₁ hP₁ P₂ hP₂ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro e he₁ he₂
            obtain ⟨⟨a₁, w₁⟩, hp₁, rfl⟩ := Finset.mem_image.mp he₁
            obtain ⟨⟨a₂, w₂⟩, hp₂, heq⟩ := Finset.mem_image.mp he₂
            simp only [SignedGraph.mem_negEdgesBetween, Finset.mem_sdiff, Finset.mem_inter]
              at hp₁ hp₂
            rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨h1, _⟩
            · exact Finset.disjoint_left.mp (𝒞.disjoint hP₁ hP₂ hne) hp₁.2.1.1.1 hp₂.2.1.1.1
            · dsimp only at h1
              exact hp₁.2.1.1.2 (h1 ▸ hp₂.1.1)
          have hsub_neg : 𝒞.parts.biUnion imgP ⊆ G'.neg.edgeFinset.filter fun e =>
              Sym2.lift ⟨fun u v => decide (𝒪.part u = 𝒪.part v),
                fun _ _ => by simp [eq_comm]⟩ e = true := by
            intro e he
            obtain ⟨P, _, hmem⟩ := Finset.mem_biUnion.mp he
            obtain ⟨⟨a, w⟩, hp, rfl⟩ := Finset.mem_image.mp hmem
            simp only [SignedGraph.mem_negEdgesBetween, Finset.mem_sdiff, Finset.mem_inter] at hp
            simp only [Finset.mem_filter, SimpleGraph.mem_edgeFinset, Sym2.lift_mk,
              decide_eq_true_eq]
            exact ⟨hp.2.2, (h𝒪_part_B a hp.1.1).trans
              ((𝒪.mem_part_iff_part_eq_part (Finset.mem_univ w) (Finset.mem_univ b_any)).mp
                hp.2.1.2).symm⟩
          calc ∑ P ∈ 𝒞.parts, (G'.negEdgesBetween (B \ P) ((P \ B) ∩ C_B)).card
              = ∑ P ∈ 𝒞.parts, (imgP P).card :=
                Finset.sum_congr rfl fun P hP => (hinjP P hP).symm
            _ = (𝒞.parts.biUnion imgP).card := (Finset.card_biUnion hdisj_img).symm
            _ ≤ _ := Finset.card_le_card hsub_neg
        omega
      rw [G'.mistakes_eq_add 𝒞', G'.mistakes_eq_add 𝒞, G'.mistakes_eq_add 𝒪]
      omega
  · simp only [hBne, ↓reduceDIte]
    omega

/-- **Constrained Complete-Graph Correlation Clustering (`B`-respecting)** inside `TimeM ℕ`:
sets all edges inside `B` to positive, runs `bbcClusterTime`, and rounds with `respectBlock`. -/
def constrainedCompleteClusterTime [LinearOrder V] (G : SignedGraph V) [DecidableRel G.pos.Adj]
    [DecidableRel G.neg.Adj] (B : Finset V) : TimeM ℕ (Clustering V) := do
  TimeM.tick ((Fintype.card V + 1) ^ 2)
  let G' := setAllPosWithin G B
  let 𝒞 ← bbcClusterTime G'
  TimeM.tick ((Fintype.card V + 1) ^ 2)
  pure (respectBlock 𝒞 B)

theorem constrainedCompleteClusterTime_isRespecting [LinearOrder V] (G : SignedGraph V)
    [DecidableRel G.pos.Adj] [DecidableRel G.neg.Adj] (B : Finset V) :
    IsRespecting B (constrainedCompleteClusterTime G B).ret := by
  simp only [constrainedCompleteClusterTime, TimeM.ret_bind, TimeM.ret_pure]
  exact respectBlock_isRespecting _ B

theorem constrainedCompleteClusterTime_time_le [LinearOrder V] (G : SignedGraph V)
    [DecidableRel G.pos.Adj] [DecidableRel G.neg.Adj] (B : Finset V) :
    (constrainedCompleteClusterTime G B).time ≤ 7 * (Fintype.card V + 1) ^ 5 := by
  simp only [constrainedCompleteClusterTime, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
    add_zero]
  set n := Fintype.card V
  have hbbc : (bbcClusterTime (setAllPosWithin G B)).time ≤ 5 * (n + 1) ^ 5 :=
    bbcClusterTime_time_le (setAllPosWithin G B)
  have hpow : (n + 1) ^ 2 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_right (Nat.succ_pos n) (by norm_num)
  omega

/-- **Approximation guarantee of `constrainedCompleteClusterTime`**: on any complete signed graph
`G` and any friendly vertex set `B`,
`G.mistakes (constrainedCompleteClusterTime G B).ret ≤ 34326 * G.optMistakesRespecting B`. -/
theorem constrainedCompleteClusterTime_approx [LinearOrder V] (G : SignedGraph V)
    [DecidableRel G.pos.Adj] [DecidableRel G.neg.Adj] (hG : G.IsComplete) (B : Finset V) :
    G.mistakes (constrainedCompleteClusterTime G B).ret ≤ 34326 * G.optMistakesRespecting B := by
  set G' := setAllPosWithin G B
  set 𝒞 := (bbcClusterTime G').ret
  have hres : (constrainedCompleteClusterTime G B).ret = respectBlock 𝒞 B := by
    simp [constrainedCompleteClusterTime, G', 𝒞]
  rw [hres]
  have hresp : IsRespecting B (respectBlock 𝒞 B) := respectBlock_isRespecting 𝒞 B
  rw [mistakes_setAllPosWithin G hresp, optMistakesRespecting_setAllPosWithin G B]
  obtain ⟨𝒪', h𝒪'_resp, h𝒪'_opt⟩ := G'.exists_optClusteringRespecting B
  have hG'_comp : G'.IsComplete := setAllPosWithin_isComplete G B hG
  have hbbc : G'.mistakes 𝒞 ≤ 17162 * G'.optMistakes := bbcClusterTime_approx G' hG'_comp
  have hopt_le : G'.optMistakes ≤ G'.optMistakesRespecting B := by
    rw [← h𝒪'_opt]
    exact G'.optMistakes_le 𝒪'
  have hround := mistakes_respectBlock_le G' hG'_comp (setAllPosWithin_bad_pos G B) 𝒞 𝒪' h𝒪'_resp
  rw [h𝒪'_opt] at hround
  change G'.mistakes (respectBlock 𝒞 B) + (G.negEdgesWithin B).card ≤
    34326 * (G'.optMistakesRespecting B + (G.negEdgesWithin B).card)
  omega

end RespectBlock

end Papers.arxiv_2503_00281
