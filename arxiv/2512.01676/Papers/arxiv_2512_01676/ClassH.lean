module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiangdong Ai, Gregory Gutin, Xiangzhou Liu,
   Anders Yeo, Yacong Zhou, "Feedback vertex sets of digraphs with bounded maximum degree",
   arXiv:2512.01676 (v1), https://arxiv.org/abs/2512.01676. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.FeedbackVertexSet
public import PaperLib.Combinatorics.Digraph.Components
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Connectivity
public import PaperLib.Combinatorics.Digraph.RobustExpander

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The Digraph Class $\mathcal{H}$ and Base Digraphs $H_1, H_2, H_3$

This module defines the base digraphs $H_1, H_2, H_3$, establishes their orientation, strong
connectivity, degree, feedback vertex set, transitive-triangle, self-converse, and pairwise
non-isomorphism properties, and defines the recursive digraph class $\mathcal{H}$ together with
its closure under isomorphism and arc reversal, finiteness, nonemptiness, orientation, and weak
connectivity.

## Main declarations

- `H1`, `H2`, `H3` and their degree, orientation, connectivity, feedback vertex set,
  transitive-triangle, self-converse, and non-isomorphism properties.
- `InClassH`, `InClassH.iso`, `inClassH_iso_iff`, `inClassH_H1`, `inClassH_H2`, `inClassH_H3`,
  `InClassH.reverse`, `inClassH_reverse_iff`, `InClassH.finite`, `InClassH.nonempty`,
  `InClassH.isOriented`, `InClassH.connected`.

## Source correspondence

- `main-2.tex` (`arXiv:2512.01676v1`):
  definitions of $H_1, H_2, H_3$ (Figure `\label{H-digraphs}`) and $\mathcal{H}$ (Figure
  `\label{H-example}`).

## Formalization notes

None.
-/

public section

open Finset Function Relation

namespace Papers.arxiv_2512_01676

universe u v

/-! ### Private Helpers -/

section Helpers

private def isoReverse {V : Type u} {W : Type v} {D : Digraph V} {E : Digraph W} (φ : D.Iso E) :
    D.reverse.Iso E.reverse where
  toEquiv := φ.toEquiv
  map_rel_iff' := by intro _ _; exact φ.map_rel_iff

private def isoToSimpleGraphInclusive {V : Type u} {W : Type v} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : D.toSimpleGraphInclusive ≃g E.toSimpleGraphInclusive where
  toEquiv := φ.toEquiv
  map_rel_iff' := by
    simp [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, φ.injective.ne_iff,
      φ.map_rel_iff]


private noncomputable def isoInduceImage {V : Type u} {W : Type v} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) (S : Set V) : (D.induce S).Iso (E.induce (φ '' S)) where
  toEquiv := Equiv.Set.image φ S φ.injective
  map_rel_iff' := by
    intro _ _; simp only [Digraph.induce_adj, Equiv.Set.image_apply]; exact φ.map_rel_iff

private lemma isStronglyConnected_of_fin_cycle {n : ℕ} [NeZero n] {D : Digraph (Fin n)}
    (hstep : ∀ i : Fin n, D.Adj i (i + 1)) : D.IsStronglyConnected := by
  intro u v
  let step : ℕ → Fin n := fun k ↦ ⟨(u.1 + k) % n, Nat.mod_lt _ (NeZero.pos n)⟩
  have hadd : ∀ k : ℕ, ReflTransGen D.Adj u (step k) := by
    intro k; induction k with
    | zero =>
      have h0 : step 0 = u := Fin.ext (by simp [step, Nat.mod_eq_of_lt u.2])
      exact h0 ▸ ReflTransGen.refl
    | succ k ih =>
      have hs : step (k + 1) = step k + 1 :=
        Fin.ext (by simp [step, Fin.val_add, Nat.add_assoc, Nat.add_mod_mod, Nat.mod_add_mod])
      exact hs ▸ ih.tail (hstep (step k))
  have heq : step (v.1 + n - u.1) = v := Fin.ext (by
    have hle : u.1 ≤ v.1 + n := u.2.le.trans (Nat.le_add_left n v.1)
    simp [step, Nat.add_sub_of_le hle, Nat.mod_eq_of_lt v.2])
  exact heq ▸ hadd (v.1 + n - u.1)

private lemma isFeedbackVertexSet_of_rank {V : Type*} {D : Digraph V} {S : Set V} (f : V → ℕ)
    (hf : ∀ u v : V, u ∉ S → v ∉ S → D.Adj u v → f u < f v) : D.IsFeedbackVertexSet S := by
  rw [Digraph.isFeedbackVertexSet_iff]; intro v hvv
  have hlt : ∀ {a b : (Sᶜ : Set V)}, TransGen (D.induce Sᶜ).Adj a b → f a.1 < f b.1 := by
    intro a b hab; induction hab with
    | @single x h => exact hf a.1 x.1 a.2 x.2 (Digraph.induce_adj.mp h)
    | @tail y z _ h ih => exact ih.trans (hf y.1 z.1 y.2 z.2 (Digraph.induce_adj.mp h))
  exact lt_irrefl _ (hlt hvv)

private lemma not_fvs_singleton_cycle3 {V : Type*} {D : Digraph V} {v a b c : V}
    (ha : a ≠ v) (hb : b ≠ v) (hc : c ≠ v) (h : D.Adj a b ∧ D.Adj b c ∧ D.Adj c a) :
    ¬ D.IsFeedbackVertexSet ({v} : Set V) := fun hS ↦ by
  have h1 : (D.induce ({v} : Set V)ᶜ).Adj ⟨a, ha⟩ ⟨b, hb⟩ := Digraph.induce_adj.mpr h.1
  have h2 : (D.induce ({v} : Set V)ᶜ).Adj ⟨b, hb⟩ ⟨c, hc⟩ := Digraph.induce_adj.mpr h.2.1
  have h3 : (D.induce ({v} : Set V)ᶜ).Adj ⟨c, hc⟩ ⟨a, ha⟩ := Digraph.induce_adj.mpr h.2.2
  exact (Digraph.isFeedbackVertexSet_iff.mp hS) ⟨a, ha⟩ (((TransGen.single h1).tail h2).tail h3)

private lemma not_fvs_singleton_cycle4 {V : Type*} {D : Digraph V} {v a b c d : V}
    (ha : a ≠ v) (hb : b ≠ v) (hc : c ≠ v) (hd : d ≠ v)
    (h : D.Adj a b ∧ D.Adj b c ∧ D.Adj c d ∧ D.Adj d a) :
    ¬ D.IsFeedbackVertexSet ({v} : Set V) := fun hS ↦ by
  have h1 : (D.induce ({v} : Set V)ᶜ).Adj ⟨a, ha⟩ ⟨b, hb⟩ := Digraph.induce_adj.mpr h.1
  have h2 : (D.induce ({v} : Set V)ᶜ).Adj ⟨b, hb⟩ ⟨c, hc⟩ := Digraph.induce_adj.mpr h.2.1
  have h3 : (D.induce ({v} : Set V)ᶜ).Adj ⟨c, hc⟩ ⟨d, hd⟩ := Digraph.induce_adj.mpr h.2.2.1
  have h4 : (D.induce ({v} : Set V)ᶜ).Adj ⟨d, hd⟩ ⟨a, ha⟩ := Digraph.induce_adj.mpr h.2.2.2
  exact (Digraph.isFeedbackVertexSet_iff.mp hS) ⟨a, ha⟩
    ((((TransGen.single h1).tail h2).tail h3).tail h4)

private lemma two_le_fvs_of_not_singleton {V : Type*} [Finite V] [Nonempty V] {D : Digraph V}
    (h : ∀ v : V, ¬ D.IsFeedbackVertexSet ({v} : Set V)) : 2 ≤ D.feedbackVertexNumber := by
  obtain ⟨S, hS, hcard⟩ := D.exists_isFeedbackVertexSet_ncard_eq; rw [← hcard]; by_contra hlt
  rcases (Set.ncard_le_one_iff_eq (Set.toFinite S)).mp (by omega) with rfl | ⟨v, rfl⟩
  · exact h (Classical.arbitrary V) (hS.subset (Set.empty_subset _))
  · exact h v hS

private lemma reachable_toSimpleGraphInclusive_induce_val {V : Type u} {D : Digraph V} {S : Set V}
    {a b : S} (h : (D.induce S).toSimpleGraphInclusive.Reachable a b) :
    D.toSimpleGraphInclusive.Reachable a.1 b.1 := by
  obtain ⟨w⟩ := h; induction w with
  | nil => exact .refl _
  | cons hadj _ ih =>
    have hadj' : D.toSimpleGraphInclusive.Adj _ _ :=
      ⟨Subtype.coe_ne_coe.mpr hadj.1, hadj.2.elim (fun h ↦ .inl (Digraph.induce_adj.mp h))
        (fun h ↦ .inr (Digraph.induce_adj.mp h))⟩
    exact (SimpleGraph.Adj.reachable hadj').trans ih

private lemma bridge_not_adj_rl {V : Type u} {D : Digraph V} {S₁ S₂ : Set V} {u v : V}
    (hdisj : Disjoint S₁ S₂) (hu : u ∈ S₁)
    (hcross : ∀ a b : V, ((a ∈ S₁ ∧ b ∈ S₂) ∨ (a ∈ S₂ ∧ b ∈ S₁)) → D.Adj a b → a = u ∧ b = v)
    {a b : V} (ha : a ∈ S₂) (hb : b ∈ S₁) : ¬ D.Adj a b := fun hab ↦
  Set.disjoint_left.mp hdisj hu ((hcross a b (.inr ⟨ha, hb⟩) hab).1 ▸ ha)

end Helpers

/-! ### Section 1: Base Digraphs `H1`, `H2`, `H3` -/

section BaseDigraphs

/-- The directed 3-cycle `H₁` on `Fin 3` (`0 = x, 1 = y, 2 = z`) with arcs `0 → 1 → 2 → 0`. -/
def H1 : Digraph (Fin 3) := Digraph.ofArcSet {(0, 1), (1, 2), (2, 0)}

/-- Definitional unfolding of `H1`. -/
lemma H1_def : H1 = Digraph.ofArcSet {(0, 1), (1, 2), (2, 0)} := by rfl

/-- Adjacency characterization for `H1`. -/
@[simp] theorem H1_adj (u v : Fin 3) :
    H1.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) := by
  simp [H1_def, Digraph.ofArcSet_adj]

/-- The 5-vertex base digraph `H₂` on `Fin 5` (`0 = x, 1 = y, 2 = z, 3 = a, 4 = b`) with arcs
`xy, yz, zx, ab, bx, xa, bz, za`. -/
def H2 : Digraph (Fin 5) :=
  Digraph.ofArcSet {(0, 1), (1, 2), (2, 0), (3, 4), (4, 0), (0, 3), (4, 2), (2, 3)}

/-- Definitional unfolding of `H2`. -/
lemma H2_def :
    H2 = Digraph.ofArcSet {(0, 1), (1, 2), (2, 0), (3, 4), (4, 0), (0, 3), (4, 2), (2, 3)} := by
  rfl

/-- Adjacency characterization for `H2`. -/
@[simp] theorem H2_adj (u v : Fin 5) :
    H2.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 4) ∨
      (u = 4 ∧ v = 0) ∨ (u = 0 ∧ v = 3) ∨ (u = 4 ∧ v = 2) ∨ (u = 2 ∧ v = 3) := by
  simp [H2_def, Digraph.ofArcSet_adj]

/-- The 5-vertex base digraph `H₃` on `Fin 5` (`0 = x, 1 = y, 2 = z, 3 = a, 4 = b`) with arcs
`xy, yz, zx, ab, bx, ya, bz, za`. -/
def H3 : Digraph (Fin 5) :=
  Digraph.ofArcSet {(0, 1), (1, 2), (2, 0), (3, 4), (4, 0), (1, 3), (4, 2), (2, 3)}

/-- Definitional unfolding of `H3`. -/
lemma H3_def :
    H3 = Digraph.ofArcSet {(0, 1), (1, 2), (2, 0), (3, 4), (4, 0), (1, 3), (4, 2), (2, 3)} := by
  rfl

/-- Adjacency characterization for `H3`. -/
@[simp] theorem H3_adj (u v : Fin 5) :
    H3.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨ (u = 3 ∧ v = 4) ∨
      (u = 4 ∧ v = 0) ∨ (u = 1 ∧ v = 3) ∨ (u = 4 ∧ v = 2) ∨ (u = 2 ∧ v = 3) := by
  simp [H3_def, Digraph.ofArcSet_adj]

private instance instDecidableRelH1Adj : DecidableRel H1.Adj :=
  fun u v ↦ decidable_of_iff' _ (H1_adj u v)
private instance instDecidableRelH2Adj : DecidableRel H2.Adj :=
  fun u v ↦ decidable_of_iff' _ (H2_adj u v)
private instance instDecidableRelH3Adj : DecidableRel H3.Adj :=
  fun u v ↦ decidable_of_iff' _ (H3_adj u v)

/-- `H1` is an oriented graph. -/
theorem H1_isOriented : H1.IsOriented := by rw [Digraph.isOriented_iff]; decide
/-- `H2` is an oriented graph. -/
theorem H2_isOriented : H2.IsOriented := by rw [Digraph.isOriented_iff]; decide
/-- `H3` is an oriented graph. -/
theorem H3_isOriented : H3.IsOriented := by rw [Digraph.isOriented_iff]; decide
/-- `H1` is strongly connected. -/
theorem H1_isStronglyConnected : H1.IsStronglyConnected :=
  isStronglyConnected_of_fin_cycle (by decide)
/-- `H2` is strongly connected. -/
theorem H2_isStronglyConnected : H2.IsStronglyConnected :=
  isStronglyConnected_of_fin_cycle (by decide)
/-- `H3` is strongly connected. -/
theorem H3_isStronglyConnected : H3.IsStronglyConnected :=
  isStronglyConnected_of_fin_cycle (by decide)
/-- `H1` has 3 arcs. -/
theorem H1_arcCount : H1.arcCount = 3 := by rw [Digraph.arcCount_eq_card_filter]; decide
/-- `H2` has 8 arcs. -/
theorem H2_arcCount : H2.arcCount = 8 := by rw [Digraph.arcCount_eq_card_filter]; decide
/-- `H3` has 8 arcs. -/
theorem H3_arcCount : H3.arcCount = 8 := by rw [Digraph.arcCount_eq_card_filter]; decide

/-- Every vertex of `H1` has total degree `2`. -/
theorem H1_totalDegree (v : Fin 3) : H1.totalDegree v = 2 := by
  rw [Digraph.totalDegree_def, Digraph.outDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  fin_cases v <;> decide

/-- Exact total degrees of the vertices of `H2` (`0 ↦ 4, 1 ↦ 2, 2 ↦ 4, 3 ↦ 3, 4 ↦ 3`). -/
theorem H2_totalDegree (v : Fin 5) :
    H2.totalDegree v = match v with | 0 => 4 | 1 => 2 | 2 => 4 | 3 => 3 | 4 => 3 := by
  rw [Digraph.totalDegree_def, Digraph.outDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  fin_cases v <;> decide

/-- Exact total degrees of the vertices of `H3` (`0 ↦ 3, 1 ↦ 3, 2 ↦ 4, 3 ↦ 3, 4 ↦ 3`). -/
theorem H3_totalDegree (v : Fin 5) :
    H3.totalDegree v = match v with | 0 => 3 | 1 => 3 | 2 => 4 | 3 => 3 | 4 => 3 := by
  rw [Digraph.totalDegree_def, Digraph.outDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  fin_cases v <;> decide

/-- Vertex `1` (`y`) is the unique vertex of total degree `2` in `H2`. -/
theorem H2_totalDegree_eq_two_iff (v : Fin 5) : H2.totalDegree v = 2 ↔ v = 1 := by
  rw [H2_totalDegree]; fin_cases v <;> decide
/-- Vertices `3` (`a`) and `4` (`b`) are the exact vertices of total degree `3` in `H2`. -/
theorem H2_totalDegree_eq_three_iff (v : Fin 5) : H2.totalDegree v = 3 ↔ v = 3 ∨ v = 4 := by
  rw [H2_totalDegree]; fin_cases v <;> decide
/-- Every vertex of `H3` has total degree at least `3`. -/
theorem H3_three_le_totalDegree (v : Fin 5) : 3 ≤ H3.totalDegree v := by
  rw [H3_totalDegree]; fin_cases v <;> decide

/-- `H1` has maximum total degree `2`. -/
theorem H1_maxTotalDegree : H1.maxTotalDegree = 2 := le_antisymm
  (Digraph.maxTotalDegree_le_iff.mpr fun v ↦ (H1_totalDegree v).le)
  ((H1_totalDegree 0) ▸ H1.totalDegree_le_maxTotalDegree 0)
/-- `H2` has maximum total degree `4`. -/
theorem H2_maxTotalDegree : H2.maxTotalDegree = 4 := le_antisymm
  (Digraph.maxTotalDegree_le_iff.mpr fun v ↦ by rw [H2_totalDegree]; fin_cases v <;> decide)
  (le_trans (by rw [H2_totalDegree]) (H2.totalDegree_le_maxTotalDegree 0))
/-- `H3` has maximum total degree `4`. -/
theorem H3_maxTotalDegree : H3.maxTotalDegree = 4 := le_antisymm
  (Digraph.maxTotalDegree_le_iff.mpr fun v ↦ by rw [H3_totalDegree]; fin_cases v <;> decide)
  (le_trans (by rw [H3_totalDegree]) (H3.totalDegree_le_maxTotalDegree 2))

/-- Every vertex of `H1` has positive out-degree. -/
theorem H1_outDegree_pos (v : Fin 3) : 1 ≤ H1.outDegree v := by
  rw [Digraph.outDegree_eq_card_filter]; fin_cases v <;> decide
/-- Every vertex of `H1` has positive in-degree. -/
theorem H1_inDegree_pos (v : Fin 3) : 1 ≤ H1.inDegree v := by
  rw [Digraph.inDegree_eq_card_filter]; fin_cases v <;> decide
/-- Every vertex of `H2` has positive out-degree. -/
theorem H2_outDegree_pos (v : Fin 5) : 1 ≤ H2.outDegree v := by
  rw [Digraph.outDegree_eq_card_filter]; fin_cases v <;> decide
/-- Every vertex of `H2` has positive in-degree. -/
theorem H2_inDegree_pos (v : Fin 5) : 1 ≤ H2.inDegree v := by
  rw [Digraph.inDegree_eq_card_filter]; fin_cases v <;> decide
/-- Every vertex of `H3` has positive out-degree. -/
theorem H3_outDegree_pos (v : Fin 5) : 1 ≤ H3.outDegree v := by
  rw [Digraph.outDegree_eq_card_filter]; fin_cases v <;> decide
/-- Every vertex of `H3` has positive in-degree. -/
theorem H3_inDegree_pos (v : Fin 5) : 1 ≤ H3.inDegree v := by
  rw [Digraph.inDegree_eq_card_filter]; fin_cases v <;> decide

/-- `H1` has feedback vertex number `1`. -/
theorem H1_fvs : H1.feedbackVertexNumber = 1 :=
  H1_def ▸ (Digraph.feedbackVertexNumber_cycle_fin_three).2.2

/-- Every vertex of `H1` lies in a feedback vertex set of size `1`. -/
theorem H1_exists_fvs_mem (v : Fin 3) :
    ∃ F : Set (Fin 3), H1.IsFeedbackVertexSet F ∧ F.ncard = 1 ∧ v ∈ F := by
  refine ⟨{v}, ?_, Set.ncard_singleton v, Set.mem_singleton v⟩; fin_cases v
  · exact isFeedbackVertexSet_of_rank (fun x ↦ x.val) (by decide)
  · exact isFeedbackVertexSet_of_rank ![1, 2, 0] (by decide)
  · exact isFeedbackVertexSet_of_rank ![0, 1, 2] (by decide)

/-- `{0, 4}` (`{x, b}`) is a feedback vertex set of `H2`. -/
theorem H2_fvs_x_b : H2.IsFeedbackVertexSet ({0, 4} : Set (Fin 5)) :=
  isFeedbackVertexSet_of_rank (fun x ↦ x.val) (by decide)
/-- `{2, 3}` (`{z, a}`) is a feedback vertex set of `H2`. -/
theorem H2_fvs_z_a : H2.IsFeedbackVertexSet ({2, 3} : Set (Fin 5)) :=
  isFeedbackVertexSet_of_rank ![1, 2, 3, 4, 0] (by decide)
/-- `{1, 3}` (`{y, a}`) is a feedback vertex set of `H2`. -/
theorem H2_fvs_y_a : H2.IsFeedbackVertexSet ({1, 3} : Set (Fin 5)) :=
  isFeedbackVertexSet_of_rank ![2, 3, 1, 4, 0] (by decide)
/-- `{1, 4}` (`{y, b}`) is a feedback vertex set of `H2`. -/
theorem H2_fvs_y_b : H2.IsFeedbackVertexSet ({1, 4} : Set (Fin 5)) :=
  isFeedbackVertexSet_of_rank ![1, 3, 0, 2, 4] (by decide)
/-- `{0, 4}` (`{x, b}`) is a feedback vertex set of `H3`. -/
theorem H3_fvs_x_b : H3.IsFeedbackVertexSet ({0, 4} : Set (Fin 5)) :=
  isFeedbackVertexSet_of_rank (fun x ↦ x.val) (by decide)
/-- `{2, 3}` (`{z, a}`) is a feedback vertex set of `H3`. -/
theorem H3_fvs_z_a : H3.IsFeedbackVertexSet ({2, 3} : Set (Fin 5)) :=
  isFeedbackVertexSet_of_rank ![1, 2, 3, 4, 0] (by decide)
/-- `{1, 3}` (`{y, a}`) is a feedback vertex set of `H3`. -/
theorem H3_fvs_y_a : H3.IsFeedbackVertexSet ({1, 3} : Set (Fin 5)) :=
  isFeedbackVertexSet_of_rank ![2, 3, 1, 4, 0] (by decide)

/-- `H2` has feedback vertex number `2`. -/
theorem H2_fvs : H2.feedbackVertexNumber = 2 := by
  refine le_antisymm ((Set.ncard_pair (by decide : (0 : Fin 5) ≠ 4)) ▸
    Digraph.feedbackVertexNumber_le_of_isFeedbackVertexSet H2_fvs_x_b) ?_
  refine two_le_fvs_of_not_singleton fun v ↦ ?_; fin_cases v
  · exact not_fvs_singleton_cycle3 (a := 2) (b := 3) (c := 4)
      (by decide) (by decide) (by decide) (by decide)
  · exact not_fvs_singleton_cycle3 (a := 0) (b := 3) (c := 4)
      (by decide) (by decide) (by decide) (by decide)
  · exact not_fvs_singleton_cycle3 (a := 0) (b := 3) (c := 4)
      (by decide) (by decide) (by decide) (by decide)
  · exact not_fvs_singleton_cycle3 (a := 0) (b := 1) (c := 2)
      (by decide) (by decide) (by decide) (by decide)
  · exact not_fvs_singleton_cycle3 (a := 0) (b := 1) (c := 2)
      (by decide) (by decide) (by decide) (by decide)

/-- `H3` has feedback vertex number `2`. -/
theorem H3_fvs : H3.feedbackVertexNumber = 2 := by
  refine le_antisymm ((Set.ncard_pair (by decide : (0 : Fin 5) ≠ 4)) ▸
    Digraph.feedbackVertexNumber_le_of_isFeedbackVertexSet H3_fvs_x_b) ?_
  refine two_le_fvs_of_not_singleton fun v ↦ ?_; fin_cases v
  · exact not_fvs_singleton_cycle3 (a := 2) (b := 3) (c := 4)
      (by decide) (by decide) (by decide) (by decide)
  · exact not_fvs_singleton_cycle3 (a := 2) (b := 3) (c := 4)
      (by decide) (by decide) (by decide) (by decide)
  · exact not_fvs_singleton_cycle4 (a := 0) (b := 1) (c := 3) (d := 4)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact not_fvs_singleton_cycle3 (a := 0) (b := 1) (c := 2)
      (by decide) (by decide) (by decide) (by decide)
  · exact not_fvs_singleton_cycle3 (a := 0) (b := 1) (c := 2)
      (by decide) (by decide) (by decide) (by decide)

/-- Every vertex of `H2` lies in a feedback vertex set of size `2`. -/
theorem H2_exists_fvs_mem (v : Fin 5) :
    ∃ F : Set (Fin 5), H2.IsFeedbackVertexSet F ∧ F.ncard = 2 ∧ v ∈ F := by
  fin_cases v
  · exact ⟨{0, 4}, H2_fvs_x_b, Set.ncard_pair (by decide), by simp⟩
  · exact ⟨{1, 3}, H2_fvs_y_a, Set.ncard_pair (by decide), by simp⟩
  · exact ⟨{2, 3}, H2_fvs_z_a, Set.ncard_pair (by decide), by simp⟩
  · exact ⟨{2, 3}, H2_fvs_z_a, Set.ncard_pair (by decide), by simp⟩
  · exact ⟨{0, 4}, H2_fvs_x_b, Set.ncard_pair (by decide), by simp⟩

/-- Every vertex of `H3` lies in a feedback vertex set of size `2`. -/
theorem H3_exists_fvs_mem (v : Fin 5) :
    ∃ F : Set (Fin 5), H3.IsFeedbackVertexSet F ∧ F.ncard = 2 ∧ v ∈ F := by
  fin_cases v
  · exact ⟨{0, 4}, H3_fvs_x_b, Set.ncard_pair (by decide), by simp⟩
  · exact ⟨{1, 3}, H3_fvs_y_a, Set.ncard_pair (by decide), by simp⟩
  · exact ⟨{2, 3}, H3_fvs_z_a, Set.ncard_pair (by decide), by simp⟩
  · exact ⟨{2, 3}, H3_fvs_z_a, Set.ncard_pair (by decide), by simp⟩
  · exact ⟨{0, 4}, H3_fvs_x_b, Set.ncard_pair (by decide), by simp⟩

/-- `H2` contains a transitive triangle (`4 → 2 → 0` and `4 → 0`). -/
theorem H2_has_transitive_triangle :
    ∃ a b c : Fin 5, H2.Adj a b ∧ H2.Adj b c ∧ H2.Adj a c :=
  ⟨4, 2, 0, by decide, by decide, by decide⟩

/-- `H3` contains a transitive triangle (`4 → 2 → 0` and `4 → 0`). -/
theorem H3_has_transitive_triangle :
    ∃ a b c : Fin 5, H3.Adj a b ∧ H3.Adj b c ∧ H3.Adj a c :=
  ⟨4, 2, 0, by decide, by decide, by decide⟩

/-- `H1` and `H2` are non-isomorphic. -/
theorem H1_not_iso_H2 : IsEmpty (H1.Iso H2) :=
  ⟨fun φ ↦ by have h := Fintype.card_congr φ.toEquiv; simp at h⟩
/-- `H1` and `H3` are non-isomorphic. -/
theorem H1_not_iso_H3 : IsEmpty (H1.Iso H3) :=
  ⟨fun φ ↦ by have h := Fintype.card_congr φ.toEquiv; simp at h⟩
/-- `H2` and `H3` are non-isomorphic. -/
theorem H2_not_iso_H3 : IsEmpty (H2.Iso H3) := ⟨fun φ ↦ by
  have h1 := (φ.totalDegree_eq 1).trans (H2_totalDegree 1)
  have h2 := H3_three_le_totalDegree (φ 1)
  change H3.totalDegree (φ 1) = 2 at h1
  omega⟩

/-- `H1` is isomorphic to its converse `H1.reverse`. -/
def H1_iso_reverse : H1.Iso H1.reverse where
  toFun := ![0, 2, 1]
  invFun := ![0, 2, 1]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' {u v} := by simp only [Digraph.reverse_adj]; fin_cases u <;> fin_cases v <;> decide

/-- `H2` is isomorphic to its converse `H2.reverse`. -/
def H2_iso_reverse : H2.Iso H2.reverse where
  toFun := ![2, 1, 0, 4, 3]
  invFun := ![2, 1, 0, 4, 3]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' {u v} := by simp only [Digraph.reverse_adj]; fin_cases u <;> fin_cases v <;> decide

/-- `H3` is isomorphic to its converse `H3.reverse`. -/
def H3_iso_reverse : H3.Iso H3.reverse where
  toFun := ![1, 0, 2, 4, 3]
  invFun := ![1, 0, 2, 4, 3]
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl
  map_rel_iff' {u v} := by simp only [Digraph.reverse_adj]; fin_cases u <;> fin_cases v <;> decide

end BaseDigraphs

/-! ### Section 3: Inductive Class `InClassH` and Closure Properties -/

section InClassHDef

/-- The recursive class $\mathcal{H}$ of digraphs generated from `H1`, `H2`, `H3` by joining two
vertex-disjoint digraphs in $\mathcal{H}$ with a single directed arc between them. -/
inductive InClassH : ∀ {V : Type u}, Digraph V → Prop where
  | of_iso_H1 {V : Type u} {D : Digraph V} (h : Nonempty (D.Iso H1)) : InClassH D
  | of_iso_H2 {V : Type u} {D : Digraph V} (h : Nonempty (D.Iso H2)) : InClassH D
  | of_iso_H3 {V : Type u} {D : Digraph V} (h : Nonempty (D.Iso H3)) : InClassH D
  | join {V : Type u} {D : Digraph V} (S₁ S₂ : Set V)
      (hdisj : Disjoint S₁ S₂) (hcov : S₁ ∪ S₂ = Set.univ)
      (u v : V) (hu : u ∈ S₁) (hv : v ∈ S₂) (huv : D.Adj u v)
      (hcross : ∀ a b : V,
        ((a ∈ S₁ ∧ b ∈ S₂) ∨ (a ∈ S₂ ∧ b ∈ S₁)) → D.Adj a b → a = u ∧ b = v)
      (h₁ : InClassH (D.induce S₁)) (h₂ : InClassH (D.induce S₂)) : InClassH D

/-- Membership in `InClassH` is preserved by digraph isomorphism across universes. -/
theorem InClassH.iso {V : Type u} {W : Type v} {D : Digraph V} {E : Digraph W}
    (hD : InClassH D) (φ : D.Iso E) : InClassH E := by
  induction hD generalizing W with
  | of_iso_H1 h => exact .of_iso_H1 ⟨φ.symm.trans h.some⟩
  | of_iso_H2 h => exact .of_iso_H2 ⟨φ.symm.trans h.some⟩
  | of_iso_H3 h => exact .of_iso_H3 ⟨φ.symm.trans h.some⟩
  | join S₁ S₂ hdisj hcov u v hu hv huv hcross _ _ ih₁ ih₂ =>
    refine .join (φ '' S₁) (φ '' S₂) (Set.disjoint_image_of_injective φ.injective hdisj) ?_
      (φ u) (φ v) ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ (φ.map_rel_iff.mpr huv) ?_
      (ih₁ (isoInduceImage φ S₁)) (ih₂ (isoInduceImage φ S₂))
    · rw [← Set.image_union, hcov, Set.image_univ_of_surjective φ.surjective]
    · intro a b hab hadj
      obtain ⟨x, rfl⟩ := φ.surjective a; obtain ⟨y, rfl⟩ := φ.surjective b
      have hxy : (x ∈ S₁ ∧ y ∈ S₂) ∨ (x ∈ S₂ ∧ y ∈ S₁) := by
        rcases hab with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · exact .inl ⟨φ.injective.mem_set_image.mp hx, φ.injective.mem_set_image.mp hy⟩
        · exact .inr ⟨φ.injective.mem_set_image.mp hx, φ.injective.mem_set_image.mp hy⟩
      have ⟨hxu, hyv⟩ := hcross x y hxy (φ.map_rel_iff.mp hadj)
      exact ⟨congrArg φ hxu, congrArg φ hyv⟩

/-- Digraph isomorphism preserves and reflects `InClassH`. -/
theorem inClassH_iso_iff {V : Type u} {W : Type v} {D : Digraph V} {E : Digraph W}
    (φ : D.Iso E) : InClassH D ↔ InClassH E :=
  ⟨fun h ↦ h.iso φ, fun h ↦ h.iso φ.symm⟩

/-- `H1` belongs to `InClassH`. -/
theorem inClassH_H1 : InClassH H1 := .of_iso_H1 ⟨RelIso.refl _⟩
/-- `H2` belongs to `InClassH`. -/
theorem inClassH_H2 : InClassH H2 := .of_iso_H2 ⟨RelIso.refl _⟩
/-- `H3` belongs to `InClassH`. -/
theorem inClassH_H3 : InClassH H3 := .of_iso_H3 ⟨RelIso.refl _⟩

/-- Membership in `InClassH` is closed under arc reversal `D ↦ D.reverse`. -/
theorem InClassH.reverse {V : Type u} {D : Digraph V} (hD : InClassH D) : InClassH D.reverse := by
  induction hD with
  | of_iso_H1 h => exact .of_iso_H1 ⟨(isoReverse h.some).trans H1_iso_reverse.symm⟩
  | of_iso_H2 h => exact .of_iso_H2 ⟨(isoReverse h.some).trans H2_iso_reverse.symm⟩
  | of_iso_H3 h => exact .of_iso_H3 ⟨(isoReverse h.some).trans H3_iso_reverse.symm⟩
  | join S₁ S₂ hdisj hcov u v hu hv huv hcross _ _ ih₁ ih₂ =>
    refine .join S₂ S₁ hdisj.symm (by rw [Set.union_comm, hcov]) v u hv hu huv ?_
      (by simpa [Digraph.reverse_induce] using ih₂)
      (by simpa [Digraph.reverse_induce] using ih₁)
    intro a b hab hba
    have ⟨hbu, hav⟩ := hcross b a (by tauto) hba
    exact ⟨hav, hbu⟩

/-- Arc reversal preserves and reflects `InClassH`. -/
@[simp] theorem inClassH_reverse_iff {V : Type u} {D : Digraph V} :
    InClassH D.reverse ↔ InClassH D :=
  ⟨fun h ↦ by simpa using h.reverse, InClassH.reverse⟩

/-- Every digraph in `InClassH` has a finite vertex set. -/
theorem InClassH.finite {V : Type u} {D : Digraph V} (hD : InClassH D) : Finite V := by
  induction hD with
  | of_iso_H1 h => exact Finite.of_equiv (Fin 3) h.some.symm.toEquiv
  | of_iso_H2 h => exact Finite.of_equiv (Fin 5) h.some.symm.toEquiv
  | of_iso_H3 h => exact Finite.of_equiv (Fin 5) h.some.symm.toEquiv
  | @join V' _ S₁ S₂ _ hcov _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    have hfin : (S₁ ∪ S₂).Finite := Set.Finite.union ih₁ ih₂
    rw [hcov] at hfin; exact Set.finite_univ_iff.mp hfin

/-- Every digraph in `InClassH` has a nonempty vertex set. -/
theorem InClassH.nonempty {V : Type u} {D : Digraph V} (hD : InClassH D) : Nonempty V := by
  induction hD with
  | of_iso_H1 h => exact ⟨h.some.symm 0⟩
  | of_iso_H2 h => exact ⟨h.some.symm 0⟩
  | of_iso_H3 h => exact ⟨h.some.symm 0⟩
  | join _ _ _ _ u _ _ _ _ _ _ _ _ _ => exact ⟨u⟩

/-- Every digraph in `InClassH` is oriented. -/
theorem InClassH.isOriented {V : Type u} {D : Digraph V} (hD : InClassH D) : D.IsOriented := by
  induction hD with
  | of_iso_H1 h => exact h.some.isOriented_iff.mpr H1_isOriented
  | of_iso_H2 h => exact h.some.isOriented_iff.mpr H2_isOriented
  | of_iso_H3 h => exact h.some.isOriented_iff.mpr H3_isOriented
  | @join V' D' S₁ S₂ hdisj hcov u v hu hv _ hcross _ _ ih₁ ih₂ =>
    intro a b hab hba
    rcases (Set.mem_union _ _ _).mp (hcov.symm ▸ Set.mem_univ a) with ha₁ | ha₂ <;>
      rcases (Set.mem_union _ _ _).mp (hcov.symm ▸ Set.mem_univ b) with hb₁ | hb₂
    · exact ih₁ (u := ⟨a, ha₁⟩) (v := ⟨b, hb₁⟩)
        (Digraph.induce_adj.mpr hab) (Digraph.induce_adj.mpr hba)
    · exact bridge_not_adj_rl hdisj hu hcross hb₂ ha₁ hba
    · exact bridge_not_adj_rl hdisj hu hcross ha₂ hb₁ hab
    · exact ih₂ (u := ⟨a, ha₂⟩) (v := ⟨b, hb₂⟩)
        (Digraph.induce_adj.mpr hab) (Digraph.induce_adj.mpr hba)

/-- Every digraph in `InClassH` is weakly connected. -/
theorem InClassH.connected {V : Type u} {D : Digraph V} (hD : InClassH D) :
    D.toSimpleGraphInclusive.Connected := by
  induction hD with
  | of_iso_H1 h =>
    exact (isoToSimpleGraphInclusive h.some).connected_iff.mpr ⟨H1_isStronglyConnected.preconnected⟩
  | of_iso_H2 h =>
    exact (isoToSimpleGraphInclusive h.some).connected_iff.mpr ⟨H2_isStronglyConnected.preconnected⟩
  | of_iso_H3 h =>
    exact (isoToSimpleGraphInclusive h.some).connected_iff.mpr ⟨H3_isStronglyConnected.preconnected⟩
  | @join V' D' S₁ S₂ hdisj hcov u v hu hv huv _ _ _ ih₁ ih₂ =>
    have : Nonempty V' := ⟨u⟩
    refine ⟨fun x y ↦ ?_⟩
    have huv_r : D'.toSimpleGraphInclusive.Reachable u v :=
      SimpleGraph.Adj.reachable ⟨fun h ↦ Set.disjoint_left.mp hdisj hu (h ▸ hv), .inl huv⟩
    have hx : D'.toSimpleGraphInclusive.Reachable x u := by
      rcases (Set.mem_union _ _ _).mp (hcov.symm ▸ Set.mem_univ x) with hx₁ | hx₂
      · exact reachable_toSimpleGraphInclusive_induce_val (ih₁.preconnected ⟨x, hx₁⟩ ⟨u, hu⟩)
      · exact (reachable_toSimpleGraphInclusive_induce_val
          (ih₂.preconnected ⟨x, hx₂⟩ ⟨v, hv⟩)).trans huv_r.symm
    have hy : D'.toSimpleGraphInclusive.Reachable u y := by
      rcases (Set.mem_union _ _ _).mp (hcov.symm ▸ Set.mem_univ y) with hy₁ | hy₂
      · exact reachable_toSimpleGraphInclusive_induce_val (ih₁.preconnected ⟨u, hu⟩ ⟨y, hy₁⟩)
      · exact huv_r.trans
          (reachable_toSimpleGraphInclusive_induce_val (ih₂.preconnected ⟨v, hv⟩ ⟨y, hy₂⟩))
    exact hx.trans hy


end InClassHDef

end Papers.arxiv_2512_01676
