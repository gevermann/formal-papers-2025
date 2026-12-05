module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emile Anand, "Rankwidth of Graphs with
   Balanced Separations: Expansion for Dense Graphs", arXiv:2511.13528,
   https://arxiv.org/abs/2511.13528. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_13528.Defs

/-!
# Neighborhood Equivalence Classes and VC-Dimension Bounds (`arXiv:2511.13528`, §3)

Formalizes Section 3 (`\label{sec: equivalence class neighborhood}`, `main.tex:207–225`) of
Emile Anand, *Rankwidth of Graphs with Balanced Separations: Expansion for Dense Graphs*
(`arXiv:2511.13528`):

* **Definition 3.1 (`main.tex:210–213`)**: the `X`-neighborhood equivalence relation
  `SameXNeighborhood G X u v` (`N_G(u) ∩ X = N_G(v) ∩ X`), the trace set family
  `neighborTraceFamily G X Y` of subsets of `X` with VC-dimension `Finset.vcDim`, and the
  Sauer–Shelah polynomial bound `∑_{i=0}^d |X|.choose i` (`sauer_shelah_neighbor_classes`).
* **Cutrank vs. equivalence-class count (`main.tex:214`)**:
  `cutrank G X Y ≤ neighborEquivClassCard G X Y ≤ 2 ^ cutrank G X Y`.
* **Row-basis selection and Lemma 3.1 (`\label{lemma: equivalence class vc}`, `main.tex:217–224`)**:
  existence of a minimal subset `X' ⊆ X` preserving `cutrank G X' Y = cutrank G X Y` with
  `X'.ncard = cutrank G X Y`, and equality `neighborEquivClassCard G X' Y =
  neighborEquivClassCard G X Y`.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2511_13528

open PaperLib
open _root_.SimpleGraph
open scoped Finset

section Section3

variable {V : Type*}

/-- **Definition 3.1 (`main.tex:210–211`)**: Two vertices `u, v` are `X`-neighborhood equivalent
in `G` if `G.neighborSet u ∩ X = G.neighborSet v ∩ X`. -/
@[expose] def SameXNeighborhood (G : SimpleGraph V) (X : Set V) (u v : V) : Prop :=
  G.neighborSet u ∩ X = G.neighborSet v ∩ X

theorem equivalence_sameXNeighborhood (G : SimpleGraph V) (X : Set V) :
    Equivalence (SameXNeighborhood G X) :=
  ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩

/-- **Definition 3.1 (`main.tex:211–212`)**: The family `ℱ = {N_G(y) ∩ X : y ∈ Y}` of subsets of
`X` induced by `Y`. -/
abbrev neighborTraceFamily [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) : Finset (Finset {x // x ∈ X}) :=
  PaperLib.SimpleGraph.neighborTraceFamily G X Y

/-- **Definition 3.1 (`main.tex:214`)**: The number `N_Y` of `X`-neighborhood equivalence classes
among vertices of `Y`. -/
noncomputable abbrev neighborEquivClassCard (G : SimpleGraph V) (X Y : Set V) : ℕ :=
  PaperLib.SimpleGraph.neighborClassCard G X Y

/-- **Definition 3.1, Sauer–Shelah bound (`main.tex:212–213`)**: `|ℱ| ≤ ∑_{k=0}^d |X|.choose k`,
where `d = (neighborTraceFamily G X Y).vcDim`. -/
theorem sauer_shelah_neighbor_classes [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (X Y : Finset V) :
    #(neighborTraceFamily G X Y) ≤
      ∑ k ∈ Finset.Iic (neighborTraceFamily G X Y).vcDim, X.card.choose k :=
  PaperLib.SimpleGraph.card_neighborTraceFamily_le_sum_vcDim G X Y

/-- **Equation (`main.tex:214`)**: `cutrank G X Y ≤ N_Y ≤ 2 ^ cutrank G X Y` (equivalently
`log₂(N_Y) ≤ cutrank(X, Y) ≤ N_Y`). -/
theorem cutrank_and_two_pow_bounds_neighborEquivClassCard [Finite V] (G : SimpleGraph V)
    (X Y : Set V) :
    cutrank G X Y ≤ neighborEquivClassCard G X Y ∧
      neighborEquivClassCard G X Y ≤ 2 ^ cutrank G X Y :=
  ⟨PaperLib.SimpleGraph.cutRankPair_le_neighborClassCard G X Y,
    PaperLib.SimpleGraph.neighborClassCard_le_two_pow_cutRankPair G X Y⟩

/-- **Minimal row-basis subset (`main.tex:217`)**: For any `X, Y : Set V`, there exists a
minimal-cardinality subset `X' ⊆ X` satisfying `cutrank G X' Y = cutrank G X Y`, and its
cardinality equals `cutrank G X Y`. -/
theorem exists_minimal_subset_cutrank_eq [Finite V] (G : SimpleGraph V) (X Y : Set V) :
    ∃ X' ⊆ X, X'.ncard = cutrank G X Y ∧ cutrank G X' Y = cutrank G X Y ∧
      ∀ X'' ⊆ X, cutrank G X'' Y = cutrank G X Y → X'.ncard ≤ X''.ncard := by
  obtain ⟨X', hsub, hcard, hrk⟩ :=
    PaperLib.SimpleGraph.exists_subset_ncard_eq_cutRankPair G X Y
  refine ⟨X', hsub, hcard, hrk, fun X'' _ hrk'' ↦ ?_⟩
  let _ : Fintype X'' := Fintype.ofFinite X''
  let _ : Fintype Y := Fintype.ofFinite Y
  have hrk_eq : PaperLib.SimpleGraph.cutRankPairOver (ZMod 2) G X'' Y = X'.ncard :=
    hrk''.trans hcard.symm
  rw [← hrk_eq, PaperLib.SimpleGraph.cutRankPairOver_eq_rank, ← X''.fintypeCard_eq_ncard]
  exact Matrix.rank_le_card_height _

/-- **Lemma 3.1 (`\label{lemma: equivalence class vc}`, `main.tex:218–224`)**: For any subset
`X' ⊆ X` preserving `cutrank G X' Y = cutrank G X Y` (in particular, any minimal-cardinality
subset `X' ⊆ X` with `X'.ncard = cutrank G X Y`), the number of `X`-neighborhood equivalence
classes on `Y` equals the number of `X'`-neighborhood equivalence classes on `Y`. -/
theorem lemma_3_1_equivalence_class_vc [Finite V] (G : SimpleGraph V) {X' X Y : Set V}
    (hX' : X' ⊆ X) (hrk : cutrank G X' Y = cutrank G X Y) :
    neighborEquivClassCard G X Y = neighborEquivClassCard G X' Y :=
  (PaperLib.SimpleGraph.neighborClassCard_eq_of_cutRankPair_eq G hX' hrk).symm

/-- Non-degenerate joint non-vacuity witness for Section 3 (`Lemma 3.1` and Sauer–Shelah) on
`cycleGraph 5`. -/
theorem exists_nontrivial_lemma_3_1_witness :
    ∃ (G : SimpleGraph (Fin 5)) (X X' Y : Set (Fin 5)),
      IsVertexBipartition X Y ∧ X' ⊆ X ∧ X' ≠ X ∧
      X'.ncard = cutrank G X Y ∧ cutrank G X' Y = cutrank G X Y ∧
      cutrank G X Y = 2 ∧
      neighborEquivClassCard G X Y = neighborEquivClassCard G X' Y := by
  let G := cycleGraph 5
  let Y : Set (Fin 5) := {0, 1}
  let X : Set (Fin 5) := Yᶜ
  have hY2 : Y.ncard = 2 := Set.ncard_pair (by decide)
  have hX3 : X.ncard = 3 := by
    have hs := Set.ncard_add_ncard_compl Y
    rw [hY2, Nat.card_fin] at hs
    dsimp only [X]
    omega
  have hb : IsVertexBipartition X Y :=
    ⟨disjoint_compl_left, Set.compl_union_self Y⟩
  have hrk2 : cutrank G X Y = 2 := by
    change PaperLib.SimpleGraph.cutRankPair G X Y = 2
    rw [PaperLib.SimpleGraph.cutRankPair_symm, PaperLib.SimpleGraph.cutRankPair_compl_right]
    exact SimpleGraph.cutRank_cycleGraph_five_of_ncard_eq_two hY2
  obtain ⟨X', hsub, hcard, hrk, _⟩ := exists_minimal_subset_cutrank_eq G X Y
  have hne : X' ≠ X := by
    intro heq
    rw [heq, hX3, hrk2] at hcard
    omega
  exact ⟨G, X, X', Y, hb, hsub, hne, hcard, hrk, hrk2,
    lemma_3_1_equivalence_class_vc G hsub hrk⟩

end Section3

end Papers.arxiv_2511_13528
