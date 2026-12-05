module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jona Dirks, Nicole Schirrmacher, Sebastian
   Siebertz, Alexandre Vigny, "Weighted Treedepth is NP-complete on Graphs of Bounded Degree",
   arXiv:2510.18584, https://arxiv.org/abs/2510.18584. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_18584.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sigma

/-!
# Blow-Up Equivalence for Weighted Treedepth

This module formalizes the `w`-blow-up construction from the proof of Theorem 1 (`thm:fpt`,
`main.tex:372`): given a finite graph `G` with positive vertex weights `w : V → ℕ`, replacing each
vertex `x` by a clique `V_x` of `w x` vertices and each edge `xy` by a complete bipartite graph
between `V_x` and `V_y` produces an unweighted graph `blowup G w` whose treedepth equals the
weighted treedepth of `(G, w)`.

## Main definitions

* `Papers.arxiv_2510_18584.BlowupVertex`, `Papers.arxiv_2510_18584.blowup`

## Main results

* `Papers.arxiv_2510_18584.treedepth_blowup_eq_weightedTreedepth`:
  `treedepth (blowup G w) = weightedTreedepth G w` whenever `∀ v, 0 < w v`.

## References

* J. Dirks, N. Schirrmacher, S. Siebertz, A. Vigny, *Weighted Treedepth is NP-complete on Graphs of
  Bounded Degree*, arXiv:2510.18584 (2025).
-/

public section

namespace Papers.arxiv_2510_18584

open SimpleGraph

/-- Vertex type of the `w`-blow-up of a graph on `V`: each `v : V` is duplicated `w v` times. -/
abbrev BlowupVertex (V : Type*) (w : V → ℕ) : Type _ :=
  (v : V) × Fin (w v)

/-- The `w`-blow-up of `G` (`main.tex:372`): each fiber `{v} × Fin (w v)` is a clique, and for
every edge `u v` of `G` all edges between the fibers of `u` and `v` are present. -/
def blowup {V : Type*} (G : SimpleGraph V) (w : V → ℕ) : SimpleGraph (BlowupVertex V w) where
  Adj a b := a ≠ b ∧ (a.1 = b.1 ∨ G.Adj a.1 b.1)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm (fun hadj => hadj.symm)⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem blowup_adj {V : Type*} {G : SimpleGraph V} {w : V → ℕ} {a b : BlowupVertex V w} :
    (blowup G w).Adj a b ↔ a ≠ b ∧ (a.1 = b.1 ∨ G.Adj a.1 b.1) := by rfl

/-- Lexicographic lift of a forest order `T` on `V` to `BlowupVertex V w`. -/
private def liftForestOrder {V : Type*} (w : V → ℕ) (T : ForestOrder V) :
    ForestOrder (BlowupVertex V w) where
  le a b := T.le a.1 b.1 ∧ (a.1 = b.1 → a.2.1 ≤ b.2.1)
  lt a b := (T.le a.1 b.1 ∧ (a.1 = b.1 → a.2.1 ≤ b.2.1)) ∧
    ¬(T.le b.1 a.1 ∧ (b.1 = a.1 → b.2.1 ≤ a.2.1))
  le_refl a := ⟨T.le_refl a.1, fun _ => le_rfl⟩
  le_trans a b c hab hbc := by
    refine ⟨T.le_trans a.1 b.1 c.1 hab.1 hbc.1, fun hac => ?_⟩
    have hab1 : a.1 = b.1 := T.le_antisymm a.1 b.1 hab.1 (hac ▸ hbc.1)
    have hbc1 : b.1 = c.1 := hab1.symm.trans hac
    exact (hab.2 hab1).trans (hbc.2 hbc1)
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm a b hab hba := by
    have h1 : a.1 = b.1 := T.le_antisymm a.1 b.1 hab.1 hba.1
    have h2 : a.2.1 = b.2.1 := le_antisymm (hab.2 h1) (hba.2 h1.symm)
    cases a with
    | mk va ia =>
      cases b with
      | mk vb ib =>
        simp only at h1 h2
        subst h1
        exact congrArg (Sigma.mk va) (Fin.ext h2)
  le_total_of_le a b c hac hbc := by
    rcases T.le_total_of_le hac.1 hbc.1 with hab | hba
    · by_cases h1 : a.1 = b.1
      · rcases le_total a.2.1 b.2.1 with h2 | h2
        · exact Or.inl ⟨hab, fun _ => h2⟩
        · exact Or.inr ⟨h1 ▸ T.le_refl a.1, fun _ => h2⟩
      · exact Or.inl ⟨hab, fun h => False.elim (h1 h)⟩
    · by_cases h1 : b.1 = a.1
      · rcases le_total b.2.1 a.2.1 with h2 | h2
        · exact Or.inr ⟨hba, fun _ => h2⟩
        · exact Or.inl ⟨h1 ▸ T.le_refl b.1, fun _ => h2⟩
      · exact Or.inr ⟨hba, fun h => False.elim (h1 h)⟩

/-- **Blow-up treedepth theorem (`main.tex:372`)**: for any finite graph `G` with positive weights
`w : V → ℕ`, the unweighted treedepth of the `w`-blow-up equals the weighted treedepth of `(G, w)`.
-/
theorem treedepth_blowup_eq_weightedTreedepth {V : Type*} [Fintype V] (G : SimpleGraph V)
    (w : V → ℕ) (hw : ∀ v, 0 < w v) :
    treedepth (blowup G w) = weightedTreedepth G w := by
  classical
  rw [treedepth_eq_weightedTreedepth]
  apply le_antisymm
  · rw [weightedTreedepth_le_iff, hasWeightedTreedepthLe_iff]
    obtain ⟨T, hT, hd⟩ := hasWeightedTreedepthLe_iff.mp
      (hasWeightedTreedepthLe_weightedTreedepth G w)
    refine ⟨liftForestOrder w T, ?_, ?_⟩
    · rw [isTreedepthDecomposition_iff]
      intro a b hab
      rcases (blowup_adj.mp hab).2 with h1 | hadj
      · rcases le_total a.2.1 b.2.1 with h2 | h2
        · exact Or.inl ⟨h1 ▸ T.le_refl a.1, fun _ => h2⟩
        · exact Or.inr ⟨h1 ▸ T.le_refl a.1, fun _ => h2⟩
      · rcases (isTreedepthDecomposition_iff.mp hT) hadj with hle | hle
        · exact Or.inl ⟨hle, fun h => False.elim (hadj.ne h)⟩
        · exact Or.inr ⟨hle, fun h => False.elim (hadj.ne h.symm)⟩
    · rw [weightedDepth_le_iff]
      intro b
      rw [pathWeight_eq_sum]
      have hsub : (liftForestOrder w T).closedAncestors b ⊆
          (T.closedAncestors b.1).sigma (fun u => (Finset.univ : Finset (Fin (w u)))) := by
        intro a ha
        rw [ForestOrder.mem_closedAncestors] at ha
        exact Finset.mem_sigma.mpr ⟨ForestOrder.mem_closedAncestors.mpr ha.1, Finset.mem_univ a.2⟩
      calc ∑ _a ∈ (liftForestOrder w T).closedAncestors b, 1
          ≤ ∑ _a ∈ (T.closedAncestors b.1).sigma (fun u => (Finset.univ : Finset (Fin (w u)))),
              1 := Finset.sum_le_sum_of_subset hsub
        _ = ∑ u ∈ T.closedAncestors b.1, w u := by
            rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun u _ => by simp
        _ = pathWeight T w b.1 := (pathWeight_eq_sum T w b.1).symm
        _ ≤ weightedDepth T w := pathWeight_le_weightedDepth T w b.1
        _ ≤ weightedTreedepth G w := hd
  · rw [weightedTreedepth_le_iff, hasWeightedTreedepthLe_iff]
    obtain ⟨T', hT', hd'⟩ := hasWeightedTreedepthLe_iff.mp
      (hasWeightedTreedepthLe_weightedTreedepth (blowup G w) (fun _ => 1))
    have hmax_ex : ∀ v : V, ∃ i : Fin (w v), ∀ j : Fin (w v), T'.le ⟨v, j⟩ ⟨v, i⟩ := by
      intro v
      have : Nonempty (Fin (w v)) := ⟨⟨0, hw v⟩⟩
      obtain ⟨i, -, himax⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (w v)))
        (fun j : Fin (w v) => T'.level ⟨v, j⟩) Finset.univ_nonempty
      refine ⟨i, fun j => ?_⟩
      by_cases hij : j = i
      · subst hij; exact T'.le_refl _
      · have hadj : (blowup G w).Adj ⟨v, j⟩ ⟨v, i⟩ :=
          blowup_adj.mpr ⟨fun h => hij (by injection h), Or.inl rfl⟩
        rcases (isTreedepthDecomposition_iff.mp hT') hadj with hji | hij'
        · exact hji
        · exact False.elim (not_lt_of_ge (himax j (Finset.mem_univ j))
            (T'.level_lt_of_lt hij' (fun h => hij (by injection h with _ h2; exact h2.symm))))
    choose topIdx htop using hmax_ex
    let topEmb : V ↪ BlowupVertex V w :=
      ⟨fun v => ⟨v, topIdx v⟩, fun _ _ h => by injection h⟩
    refine ⟨T'.comap topEmb, ?_, ?_⟩
    · rw [isTreedepthDecomposition_iff]
      intro u v hadj
      have hadj' : (blowup G w).Adj (topEmb u) (topEmb v) :=
        blowup_adj.mpr ⟨fun h => hadj.ne (by injection h), Or.inr hadj⟩
      simpa [ForestOrder.comap_le] using (isTreedepthDecomposition_iff.mp hT') hadj'
    · rw [weightedDepth_le_iff]
      intro v
      rw [pathWeight_eq_sum]
      have hsub : ((T'.comap topEmb).closedAncestors v).sigma
          (fun u => (Finset.univ : Finset (Fin (w u)))) ⊆ T'.closedAncestors (topEmb v) := by
        intro a ha
        rcases Finset.mem_sigma.mp ha with ⟨hu, -⟩
        rw [ForestOrder.mem_closedAncestors, ForestOrder.comap_le] at hu
        exact ForestOrder.mem_closedAncestors.mpr
          (T'.le_trans a (topEmb a.1) (topEmb v) (htop a.1 a.2) hu)
      calc ∑ u ∈ (T'.comap topEmb).closedAncestors v, w u
          = ∑ _a ∈ ((T'.comap topEmb).closedAncestors v).sigma
              (fun u => (Finset.univ : Finset (Fin (w u)))), 1 := by
            rw [Finset.sum_sigma]
            refine Finset.sum_congr rfl fun u _ => by simp
        _ ≤ ∑ _a ∈ T'.closedAncestors (topEmb v), 1 := Finset.sum_le_sum_of_subset hsub
        _ = pathWeight T' (fun _ => 1) (topEmb v) := (pathWeight_eq_sum T' (fun _ => 1) _).symm
        _ ≤ weightedDepth T' (fun _ => 1) := pathWeight_le_weightedDepth T' _ _
        _ ≤ weightedTreedepth (blowup G w) (fun _ => 1) := hd'

end Papers.arxiv_2510_18584
