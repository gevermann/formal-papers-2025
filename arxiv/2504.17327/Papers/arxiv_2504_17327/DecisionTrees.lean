module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivor van der Hoog, Eva Rotenberg, Daniel
   Rutschmann, "Simpler Universally Optimal Dijkstra", arXiv:2504.17327,
   https://arxiv.org/abs/2504.17327. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17327.CompressedDijkstra
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Log
import Mathlib.Logic.Relation

/-!
# Linear Decision Trees and Information-Theoretic Universal Lower Bounds

Formalizes genuine binary (`BinLinearDT`) and 3-way (`TriLinearDT`) affine linear decision trees
for the single-source shortest-path (SSSP) distance ordering problem, and proves:

* `binLinearDT_info_lower_bound` & `triLinearDT_info_lower_bound`: information-theoretic universal
  comparison lower bounds (`2^q ≥ ℓ(G, s)`, `Nat.log 2 ℓ(G, s) ≤ q` for binary trees;
  `3^q ≥ ℓ(G, s)`, `Nat.log 2 ℓ(G, s) ≤ 2 * q` for 3-way trees; `main.tex:460`, `main.tex:672`).
* `binLinearDT_forward_edge_lower_bound` & `triLinearDT_forward_edge_lower_bound`: repaired
  Theorem `\ref{theo:dijkstra_comparison_lower_bound}` (`main.tex:636-641`): for any positive
  weighting `w` with distinct shortest-path distances and any binary (resp. 3-way) linear decision
  tree solving SSSP ordering on `(G, s)`, there exists a positive weighting `w̄` with distinct
  distances on which the tree performs at least `forwardEdgeCount G w s / 3` (resp. `/ 5`)
  comparisons.
-/

public section

namespace Papers.arxiv_2504_17327

universe u

/-! ## Section 1: Binary and 3-way Linear Decision Trees and Information-Theoretic Lower Bounds -/

section LinearDecisionTrees

/-- A binary affine linear decision tree for SSSP distance ordering on `(V, s)`: each internal node
branches on `∑ e : V × V, coeff e * w e.1 e.2 < thresh`. -/
inductive BinLinearDT (V : Type u) (s : V) [Fintype V] [DecidableEq V] where
  | leaf (order : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s})
  | branch (coeff : V × V → ℝ) (thresh : ℝ)
      (ltChild : BinLinearDT V s) (geChild : BinLinearDT V s)

/-- A 3-way affine linear decision tree for SSSP distance ordering on `(V, s)`: each internal node
branches on `<`, `=`, or `>` for `∑ e : V × V, coeff e * w e.1 e.2` against `thresh`. -/
inductive TriLinearDT (V : Type u) (s : V) [Fintype V] [DecidableEq V] where
  | leaf (order : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s})
  | branch (coeff : V × V → ℝ) (thresh : ℝ)
      (ltChild : TriLinearDT V s) (eqChild : TriLinearDT V s) (gtChild : TriLinearDT V s)

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Evaluate a binary linear decision tree on edge weights `w`. -/
noncomputable def BinLinearDT.eval {s : V} :
    BinLinearDT V s → (V → V → ℝ) → (Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s})
  | .leaf L, _ => L
  | .branch c t l r, w =>
    if (∑ e : V × V, c e * w e.1 e.2) < t then l.eval w else r.eval w

/-- Number of linear comparisons performed by a binary linear decision tree on `w`. -/
noncomputable def BinLinearDT.queryCount {s : V} : BinLinearDT V s → (V → V → ℝ) → ℕ
  | .leaf _, _ => 0
  | .branch c t l r, w =>
    1 + if (∑ e : V × V, c e * w e.1 e.2) < t then l.queryCount w else r.queryCount w

/-- Height (maximum root-to-leaf depth) of a binary linear decision tree. -/
def BinLinearDT.depth {s : V} : BinLinearDT V s → ℕ
  | .leaf _ => 0
  | .branch _ _ l r => 1 + max l.depth r.depth

/-- Evaluate a 3-way linear decision tree on edge weights `w`. -/
noncomputable def TriLinearDT.eval {s : V} :
    TriLinearDT V s → (V → V → ℝ) → (Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s})
  | .leaf L, _ => L
  | .branch c t l m r, w =>
    let val := ∑ e : V × V, c e * w e.1 e.2
    if val < t then l.eval w else if val = t then m.eval w else r.eval w

/-- Number of linear comparisons performed by a 3-way linear decision tree on `w`. -/
noncomputable def TriLinearDT.queryCount {s : V} : TriLinearDT V s → (V → V → ℝ) → ℕ
  | .leaf _, _ => 0
  | .branch c t l m r, w =>
    let val := ∑ e : V × V, c e * w e.1 e.2
    1 + if val < t then l.queryCount w else if val = t then m.queryCount w else r.queryCount w

/-- Height (maximum root-to-leaf depth) of a 3-way linear decision tree. -/
def TriLinearDT.depth {s : V} : TriLinearDT V s → ℕ
  | .leaf _ => 0
  | .branch _ _ l m r => 1 + max l.depth (max m.depth r.depth)

/-- A binary linear decision tree solves SSSP distance ordering on `(G, s)`. -/
def BinLinearDT.SolvesSSSP (G : Digraph V) (s : V) (T : BinLinearDT V s) : Prop :=
  ∀ w : V → V → ℝ, IsPosWeight G w → HasDistinctDists G w s → IsDistOrder G w s (T.eval w)

/-- A 3-way linear decision tree solves SSSP distance ordering on `(G, s)`. -/
def TriLinearDT.SolvesSSSP (G : Digraph V) (s : V) (T : TriLinearDT V s) : Prop :=
  ∀ w : V → V → ℝ, IsPosWeight G w → HasDistinctDists G w s → IsDistOrder G w s (T.eval w)

@[simp] theorem BinLinearDT.eval_leaf {s : V}
    (L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s}) (w : V → V → ℝ) :
    (BinLinearDT.leaf L).eval w = L := by
  unfold BinLinearDT.eval; rfl

@[simp] theorem BinLinearDT.eval_branch {s : V} (c : V × V → ℝ) (t : ℝ)
    (l r : BinLinearDT V s) (w : V → V → ℝ) :
    (BinLinearDT.branch c t l r).eval w =
      if (∑ e : V × V, c e * w e.1 e.2) < t then l.eval w else r.eval w := by
  conv_lhs => unfold BinLinearDT.eval

@[simp] theorem BinLinearDT.queryCount_leaf {s : V}
    (L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s}) (w : V → V → ℝ) :
    (BinLinearDT.leaf L).queryCount w = 0 := by
  conv_lhs => unfold BinLinearDT.queryCount

@[simp] theorem BinLinearDT.queryCount_branch {s : V} (c : V × V → ℝ) (t : ℝ)
    (l r : BinLinearDT V s) (w : V → V → ℝ) :
    (BinLinearDT.branch c t l r).queryCount w =
      1 + if (∑ e : V × V, c e * w e.1 e.2) < t then l.queryCount w else r.queryCount w := by
  conv_lhs => unfold BinLinearDT.queryCount

theorem BinLinearDT.solvesSSSP_iff {G : Digraph V} {s : V} {T : BinLinearDT V s} :
    T.SolvesSSSP G s ↔
      ∀ w : V → V → ℝ, IsPosWeight G w → HasDistinctDists G w s → IsDistOrder G w s (T.eval w) := by
  rfl

@[simp] theorem TriLinearDT.eval_leaf {s : V}
    (L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s}) (w : V → V → ℝ) :
    (TriLinearDT.leaf L).eval w = L := by
  conv_lhs => unfold TriLinearDT.eval

@[simp] theorem TriLinearDT.eval_branch {s : V} (c : V × V → ℝ) (t : ℝ)
    (l m r : TriLinearDT V s) (w : V → V → ℝ) :
    (TriLinearDT.branch c t l m r).eval w =
      let val := ∑ e : V × V, c e * w e.1 e.2
      if val < t then l.eval w else if val = t then m.eval w else r.eval w := by
  conv_lhs => unfold TriLinearDT.eval

@[simp] theorem TriLinearDT.queryCount_leaf {s : V}
    (L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s}) (w : V → V → ℝ) :
    (TriLinearDT.leaf L).queryCount w = 0 := by
  conv_lhs => unfold TriLinearDT.queryCount

@[simp] theorem TriLinearDT.queryCount_branch {s : V} (c : V × V → ℝ) (t : ℝ)
    (l m r : TriLinearDT V s) (w : V → V → ℝ) :
    (TriLinearDT.branch c t l m r).queryCount w =
      let val := ∑ e : V × V, c e * w e.1 e.2
      1 + if val < t then l.queryCount w
        else if val = t then m.queryCount w else r.queryCount w := by
  conv_lhs => unfold TriLinearDT.queryCount

theorem TriLinearDT.solvesSSSP_iff {G : Digraph V} {s : V} {T : TriLinearDT V s} :
    T.SolvesSSSP G s ↔
      ∀ w : V → V → ℝ, IsPosWeight G w → HasDistinctDists G w s → IsDistOrder G w s (T.eval w) := by
  rfl

/-- Query count is bounded by tree height. -/
theorem BinLinearDT.queryCount_le_depth {s : V} (T : BinLinearDT V s) (w : V → V → ℝ) :
    T.queryCount w ≤ T.depth := by
  induction T with
  | leaf _ => simp [BinLinearDT.queryCount, BinLinearDT.depth]
  | branch c t l r ihl ihr =>
    simp only [BinLinearDT.queryCount, BinLinearDT.depth]
    split_ifs <;> omega

/-- Query count of a 3-way tree is bounded by tree height. -/
theorem TriLinearDT.queryCount_le_depth {s : V} (T : TriLinearDT V s) (w : V → V → ℝ) :
    T.queryCount w ≤ T.depth := by
  induction T with
  | leaf _ => simp [TriLinearDT.queryCount, TriLinearDT.depth]
  | branch c t l m r ihl ihm ihr =>
    simp only [TriLinearDT.queryCount, TriLinearDT.depth]
    split_ifs <;> omega

/-- A binary tree performing `≤ d` queries on every `w` satisfying `P` outputs at most `2^d`
distinct orderings across `P`. -/
private theorem binLinearDT_card_outputs_le {s : V} (T : BinLinearDT V s) (d : ℕ)
    (P : (V → V → ℝ) → Prop) (hbound : ∀ w, P w → T.queryCount w ≤ d) :
    (@Finset.filter _ (fun L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s} ↦
      ∃ w, P w ∧ T.eval w = L) (Classical.decPred _) Finset.univ).card ≤ 2 ^ d := by
  classical
  suffices (Finset.univ.filter fun L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s} ↦
      ∃ w, P w ∧ T.eval w = L).card ≤ 2 ^ d by
    simpa only [Finset.filter_congr_decidable] using this
  induction T generalizing d P with
  | leaf L =>
    have hsub : (Finset.univ.filter fun L' ↦
        ∃ w, P w ∧ (BinLinearDT.leaf L).eval w = L') ⊆ {L} := by
      intro L' hL'
      obtain ⟨w, _, hEq⟩ := (Finset.mem_filter.mp hL').2
      simp only [BinLinearDT.eval] at hEq
      exact Finset.mem_singleton.mpr hEq.symm
    have h1 : (Finset.univ.filter fun L' ↦
        ∃ w, P w ∧ (BinLinearDT.leaf L).eval w = L').card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    exact h1.trans Nat.one_le_two_pow
  | branch c t l r ihl ihr =>
    by_cases hne : ∃ w, P w
    · obtain ⟨w₀, hw₀⟩ := hne
      have hd1 : 1 ≤ d := by
        have := hbound w₀ hw₀; simp only [BinLinearDT.queryCount] at this; omega
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      let Pl : (V → V → ℝ) → Prop := fun w ↦ P w ∧ (∑ e : V × V, c e * w e.1 e.2) < t
      let Pr : (V → V → ℝ) → Prop := fun w ↦ P w ∧ ¬ (∑ e : V × V, c e * w e.1 e.2) < t
      have hbl : ∀ w, Pl w → l.queryCount w ≤ d' := fun w ⟨hw, hlt⟩ ↦ by
        have := hbound w hw; simp only [BinLinearDT.queryCount, hlt, ↓reduceIte] at this; omega
      have hbr : ∀ w, Pr w → r.queryCount w ≤ d' := fun w ⟨hw, hge⟩ ↦ by
        have := hbound w hw; simp only [BinLinearDT.queryCount, hge, ↓reduceIte] at this; omega
      have hsub : (Finset.univ.filter fun L ↦ ∃ w, P w ∧ (BinLinearDT.branch c t l r).eval w = L) ⊆
          (Finset.univ.filter fun L ↦ ∃ w, Pl w ∧ l.eval w = L) ∪
          (Finset.univ.filter fun L ↦ ∃ w, Pr w ∧ r.eval w = L) := by
        intro L hL
        obtain ⟨w, hw, hEq⟩ := (Finset.mem_filter.mp hL).2
        simp only [BinLinearDT.eval] at hEq
        by_cases hlt : (∑ e : V × V, c e * w e.1 e.2) < t
        · simp only [hlt, ↓reduceIte] at hEq
          exact Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, ⟨hw, hlt⟩, hEq⟩)
        · simp only [hlt, ↓reduceIte] at hEq
          exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, ⟨hw, hlt⟩, hEq⟩)
      have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have hl := ihl d' Pl hbl
      have hr := ihr d' Pr hbr
      rw [pow_succ]; omega
    · have hempty : (Finset.univ.filter fun L ↦
          ∃ w, P w ∧ (BinLinearDT.branch c t l r).eval w = L) = ∅ := by
        ext L; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_exists, not_and]
        intro w hw; exact (hne ⟨w, hw⟩).elim
      rw [hempty, Finset.card_empty]; exact Nat.zero_le _

/-- A 3-way tree performing `≤ d` queries on `P` outputs at most `3^d` distinct orderings on `P`. -/
private theorem triLinearDT_card_outputs_le {s : V} (T : TriLinearDT V s) (d : ℕ)
    (P : (V → V → ℝ) → Prop) (hbound : ∀ w, P w → T.queryCount w ≤ d) :
    (@Finset.filter _ (fun L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s} ↦
      ∃ w, P w ∧ T.eval w = L) (Classical.decPred _) Finset.univ).card ≤ 3 ^ d := by
  classical
  suffices (Finset.univ.filter fun L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s} ↦
      ∃ w, P w ∧ T.eval w = L).card ≤ 3 ^ d by
    simpa only [Finset.filter_congr_decidable] using this
  induction T generalizing d P with
  | leaf L =>
    have hsub : (Finset.univ.filter fun L' ↦
        ∃ w, P w ∧ (TriLinearDT.leaf L).eval w = L') ⊆ {L} := by
      intro L' hL'
      obtain ⟨w, _, hEq⟩ := (Finset.mem_filter.mp hL').2
      simp only [TriLinearDT.eval] at hEq
      exact Finset.mem_singleton.mpr hEq.symm
    have h1 : (Finset.univ.filter fun L' ↦
        ∃ w, P w ∧ (TriLinearDT.leaf L).eval w = L').card ≤ 1 :=
      (Finset.card_le_card hsub).trans (by simp)
    exact h1.trans (Nat.one_le_pow d 3 (by omega))
  | branch c t l m r ihl ihm ihr =>
    by_cases hne : ∃ w, P w
    · obtain ⟨w₀, hw₀⟩ := hne
      have hd1 : 1 ≤ d := by
        have := hbound w₀ hw₀; simp only [TriLinearDT.queryCount] at this; omega
      obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
      let Pl : (V → V → ℝ) → Prop := fun w ↦ P w ∧ (∑ e : V × V, c e * w e.1 e.2) < t
      let Pm : (V → V → ℝ) → Prop := fun w ↦ P w ∧ (∑ e : V × V, c e * w e.1 e.2) = t
      let Pr : (V → V → ℝ) → Prop := fun w ↦ P w ∧ t < (∑ e : V × V, c e * w e.1 e.2)
      have hbl : ∀ w, Pl w → l.queryCount w ≤ d' := fun w ⟨hw, hlt⟩ ↦ by
        have := hbound w hw; simp only [TriLinearDT.queryCount, hlt, ↓reduceIte] at this; omega
      have hbm : ∀ w, Pm w → m.queryCount w ≤ d' := fun w ⟨hw, heq⟩ ↦ by
        have := hbound w hw
        simp only [TriLinearDT.queryCount, heq, lt_irrefl, ↓reduceIte] at this; omega
      have hbr : ∀ w, Pr w → r.queryCount w ≤ d' := fun w ⟨hw, hgt⟩ ↦ by
        have := hbound w hw
        have hnl : ¬ (∑ e : V × V, c e * w e.1 e.2) < t := not_lt_of_gt hgt
        have hne' : (∑ e : V × V, c e * w e.1 e.2) ≠ t := ne_of_gt hgt
        simp only [TriLinearDT.queryCount, hnl, hne', ↓reduceIte] at this; omega
      have hsub :
          (Finset.univ.filter fun L ↦ ∃ w, P w ∧ (TriLinearDT.branch c t l m r).eval w = L) ⊆
          (Finset.univ.filter fun L ↦ ∃ w, Pl w ∧ l.eval w = L) ∪
          (Finset.univ.filter fun L ↦ ∃ w, Pm w ∧ m.eval w = L) ∪
          (Finset.univ.filter fun L ↦ ∃ w, Pr w ∧ r.eval w = L) := by
        intro L hL
        obtain ⟨w, hw, hEq⟩ := (Finset.mem_filter.mp hL).2
        simp only [TriLinearDT.eval] at hEq
        rcases lt_trichotomy (∑ e : V × V, c e * w e.1 e.2) t with hlt | heq | hgt
        · simp only [hlt, ↓reduceIte] at hEq
          exact Finset.mem_union_left _ (Finset.mem_union_left _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, ⟨hw, hlt⟩, hEq⟩))
        · simp only [heq, lt_irrefl, ↓reduceIte] at hEq
          exact Finset.mem_union_left _ (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, ⟨hw, heq⟩, hEq⟩))
        · have hnl : ¬ (∑ e : V × V, c e * w e.1 e.2) < t := not_lt_of_gt hgt
          have hne' : (∑ e : V × V, c e * w e.1 e.2) ≠ t := ne_of_gt hgt
          simp only [hnl, hne', ↓reduceIte] at hEq
          exact Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, ⟨hw, hgt⟩, hEq⟩)
      let Sl := Finset.univ.filter fun L ↦ ∃ w, Pl w ∧ l.eval w = L
      let Sm := Finset.univ.filter fun L ↦ ∃ w, Pm w ∧ m.eval w = L
      let Sr := Finset.univ.filter fun L ↦ ∃ w, Pr w ∧ r.eval w = L
      have hc1 : (Finset.univ.filter fun L ↦
          ∃ w, P w ∧ (TriLinearDT.branch c t l m r).eval w = L).card ≤
          ((Sl ∪ Sm) ∪ Sr).card := Finset.card_le_card hsub
      have hc2 := Finset.card_union_le (Sl ∪ Sm) Sr
      have hc3 := Finset.card_union_le Sl Sm
      have hl : Sl.card ≤ 3 ^ d' := ihl d' Pl hbl
      have hm : Sm.card ≤ 3 ^ d' := ihm d' Pm hbm
      have hr : Sr.card ≤ 3 ^ d' := ihr d' Pr hbr
      rw [pow_succ]; omega
    · have hempty : (Finset.univ.filter fun L ↦
          ∃ w, P w ∧ (TriLinearDT.branch c t l m r).eval w = L) = ∅ := by
        ext L; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_exists, not_and]
        intro w hw; exact (hne ⟨w, hw⟩).elim
      rw [hempty, Finset.card_empty]; exact Nat.zero_le _

/-- Information-theoretic universal lower bound (`main.tex:460`, `main.tex:672`) for binary linear
decision trees: any binary linear decision tree solving SSSP ordering on `(G, s)` must perform at
least `Nat.log 2 (numLinearizations G s)` comparisons (with `numLinearizations G s ≤ 2 ^ q`) on
some valid weighting `w`. -/
theorem binLinearDT_info_lower_bound (G : Digraph V) {s : V} (hreach : AllReachable G s)
    (T : BinLinearDT V s) (hsol : T.SolvesSSSP G s) :
    ∃ w : V → V → ℝ, IsPosWeight G w ∧ HasDistinctDists G w s ∧
      numLinearizations G s ≤ 2 ^ T.queryCount w ∧
      Nat.log 2 (numLinearizations G s) ≤ T.queryCount w := by
  classical
  have hpos_ell : 1 ≤ numLinearizations G s := numLinearizations_pos G hreach
  have hne_lin : (linearizations G s).Nonempty :=
    Finset.card_pos.mp (by rw [← numLinearizations_eq]; omega)
  let pickW (L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s})
      (hL : IsLinearization G s L) : V → V → ℝ :=
    Classical.choose ((isLinearization_iff G).mp hL)
  obtain ⟨L₀, hL₀_mem, hL₀_max⟩ :=
    Finset.exists_max_image (linearizations G s)
      (fun L ↦ if hL : IsLinearization G s L then T.queryCount (pickW L hL) else 0)
      hne_lin
  have hL₀_lin : IsLinearization G s L₀ := (mem_linearizations_iff G s L₀).mp hL₀_mem
  let w₀ := pickW L₀ hL₀_lin
  obtain ⟨hw₀_pos, hw₀_dist, _⟩ := Classical.choose_spec ((isLinearization_iff G).mp hL₀_lin)
  set q₀ := T.queryCount w₀
  let P : (V → V → ℝ) → Prop := fun w ↦
    ∃ L ∈ linearizations G s, ∃ hL : IsLinearization G s L, w = pickW L hL
  have hbound : ∀ w, P w → T.queryCount w ≤ q₀ := by
    rintro w ⟨L, hL_mem, hL_lin, rfl⟩
    have hle := hL₀_max L hL_mem
    simp only [hL_lin, hL₀_lin, ↓reduceDIte] at hle
    exact hle
  have hsub : linearizations G s ⊆ Finset.univ.filter fun L ↦ ∃ w, P w ∧ T.eval w = L := by
    intro L hL_mem
    have hL_lin : IsLinearization G s L := (mem_linearizations_iff G s L).mp hL_mem
    obtain ⟨hw_pos, hw_dist, hw_ord⟩ := Classical.choose_spec ((isLinearization_iff G).mp hL_lin)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, pickW L hL_lin,
      ⟨L, hL_mem, hL_lin, rfl⟩, ?_⟩
    have hT_ord := hsol _ hw_pos hw_dist
    have h1 := distOrder_eq G hw_dist hT_ord
    have h2 := distOrder_eq G hw_dist hw_ord
    exact h1.symm.trans h2
  have hpow : numLinearizations G s ≤ 2 ^ q₀ := by
    rw [numLinearizations_eq]
    exact (Finset.card_le_card hsub).trans (binLinearDT_card_outputs_le T q₀ P hbound)
  refine ⟨w₀, hw₀_pos, hw₀_dist, hpow, ?_⟩
  by_contra hgt; push Not at hgt
  have h1 : 2 ^ (q₀ + 1) ≤ 2 ^ Nat.log 2 (numLinearizations G s) :=
    Nat.pow_le_pow_right (by omega) hgt
  have h2 : 2 ^ Nat.log 2 (numLinearizations G s) ≤ numLinearizations G s :=
    Nat.pow_log_le_self 2 (by omega)
  have h3 : 2 ^ q₀ < 2 ^ (q₀ + 1) := Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self q₀)
  omega

/-- Information-theoretic universal lower bound (`main.tex:460`, `main.tex:672`) for 3-way linear
decision trees: `numLinearizations G s ≤ 3 ^ q` and `Nat.log 2 (numLinearizations G s) ≤ 2 * q`. -/
theorem triLinearDT_info_lower_bound (G : Digraph V) {s : V} (hreach : AllReachable G s)
    (T : TriLinearDT V s) (hsol : T.SolvesSSSP G s) :
    ∃ w : V → V → ℝ, IsPosWeight G w ∧ HasDistinctDists G w s ∧
      numLinearizations G s ≤ 3 ^ T.queryCount w ∧
      Nat.log 2 (numLinearizations G s) ≤ 2 * T.queryCount w := by
  classical
  have hpos_ell : 1 ≤ numLinearizations G s := numLinearizations_pos G hreach
  have hne_lin : (linearizations G s).Nonempty :=
    Finset.card_pos.mp (by rw [← numLinearizations_eq]; omega)
  let pickW (L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s})
      (hL : IsLinearization G s L) : V → V → ℝ :=
    Classical.choose ((isLinearization_iff G).mp hL)
  obtain ⟨L₀, hL₀_mem, hL₀_max⟩ :=
    Finset.exists_max_image (linearizations G s)
      (fun L ↦ if hL : IsLinearization G s L then T.queryCount (pickW L hL) else 0)
      hne_lin
  have hL₀_lin : IsLinearization G s L₀ := (mem_linearizations_iff G s L₀).mp hL₀_mem
  let w₀ := pickW L₀ hL₀_lin
  obtain ⟨hw₀_pos, hw₀_dist, _⟩ := Classical.choose_spec ((isLinearization_iff G).mp hL₀_lin)
  set q₀ := T.queryCount w₀
  let P : (V → V → ℝ) → Prop := fun w ↦
    ∃ L ∈ linearizations G s, ∃ hL : IsLinearization G s L, w = pickW L hL
  have hbound : ∀ w, P w → T.queryCount w ≤ q₀ := by
    rintro w ⟨L, hL_mem, hL_lin, rfl⟩
    have hle := hL₀_max L hL_mem
    simp only [hL_lin, hL₀_lin, ↓reduceDIte] at hle
    exact hle
  have hsub : linearizations G s ⊆ Finset.univ.filter fun L ↦ ∃ w, P w ∧ T.eval w = L := by
    intro L hL_mem
    have hL_lin : IsLinearization G s L := (mem_linearizations_iff G s L).mp hL_mem
    obtain ⟨hw_pos, hw_dist, hw_ord⟩ := Classical.choose_spec ((isLinearization_iff G).mp hL_lin)
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, pickW L hL_lin,
      ⟨L, hL_mem, hL_lin, rfl⟩, ?_⟩
    have hT_ord := hsol _ hw_pos hw_dist
    exact (distOrder_eq G hw_dist hT_ord).symm.trans (distOrder_eq G hw_dist hw_ord)
  have hpow3 : numLinearizations G s ≤ 3 ^ q₀ := by
    rw [numLinearizations_eq]
    exact (Finset.card_le_card hsub).trans (triLinearDT_card_outputs_le T q₀ P hbound)
  have hpow2 : numLinearizations G s ≤ 2 ^ (2 * q₀) := by
    calc numLinearizations G s ≤ 3 ^ q₀ := hpow3
      _ ≤ 4 ^ q₀ := Nat.pow_le_pow_left (by omega) q₀
      _ = (2 ^ 2) ^ q₀ := by norm_num
      _ = 2 ^ (2 * q₀) := by rw [← pow_mul]
  refine ⟨w₀, hw₀_pos, hw₀_dist, hpow3, ?_⟩
  by_contra hgt; push Not at hgt
  have h1 : 2 ^ (2 * q₀ + 1) ≤ 2 ^ Nat.log 2 (numLinearizations G s) :=
    Nat.pow_le_pow_right (by omega) hgt
  have h2 : 2 ^ Nat.log 2 (numLinearizations G s) ≤ numLinearizations G s :=
    Nat.pow_log_le_self 2 (by omega)
  have h3 : 2 ^ (2 * q₀) < 2 ^ (2 * q₀ + 1) :=
    Nat.pow_lt_pow_right (by omega) (Nat.lt_succ_self (2 * q₀))
  omega

end LinearDecisionTrees

/-! ## Section 2: Forward-Edge Rank Helpers and Shortcut Weights -/

section ForwardEdgeLowerBound

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- Rank function `V → ℕ` induced by a distance ordering `L` of `V \ {s}`: `rank s = 0` and
`rank v = (L.symm ⟨v, hv⟩).1 + 1` for `v ≠ s`. -/
def orderRank {s : V} (L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s})
    (v : V) : ℕ :=
  if hv : v = s then 0 else (L.symm ⟨v, hv⟩).1 + 1

theorem orderRank_self {s : V}
    (L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s}) :
    orderRank L s = 0 := by simp [orderRank]

theorem orderRank_lt_card {s : V}
    (L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s}) (v : V) :
    orderRank L v < Fintype.card V := by
  have hcard : Fintype.card {x : V // x ≠ s} + 1 = Fintype.card V := by
    rw [Fintype.card_subtype,
      show Finset.univ.filter (fun x : V ↦ x ≠ s) = Finset.univ.erase s from by ext x; simp,
      Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]
    have := Fintype.card_pos_iff.mpr ⟨s⟩; omega
  unfold orderRank
  split_ifs with hv
  · exact Fintype.card_pos_iff.mpr ⟨s⟩
  · have := (L.symm ⟨v, hv⟩).2; omega

theorem orderRank_injective {s : V}
    (L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s}) :
    Function.Injective (orderRank L) := by
  intro a b hab
  unfold orderRank at hab
  by_cases ha : a = s <;> by_cases hb : b = s <;> simp only [ha, hb, ↓reduceDIte] at hab
  · exact ha.trans hb.symm
  · omega
  · omega
  · have heq : L.symm ⟨a, ha⟩ = L.symm ⟨b, hb⟩ := Fin.ext (by omega)
    exact congrArg Subtype.val (L.symm.injective heq)

theorem orderRank_lt_iff {G : Digraph V} {w : V → V → ℝ}
    (hw : IsPosWeight G w) {s : V} (hreach : AllReachable G s)
    {L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s}}
    (hL : IsDistOrder G w s L) {a b : V} :
    orderRank L a < orderRank L b ↔ spDist G w s a < spDist G w s b := by
  unfold orderRank
  by_cases ha : a = s <;> by_cases hb : b = s <;> simp only [ha, hb, ↓reduceDIte]
  · subst a; subst b; simp
  · subst a
    simp only [Nat.zero_lt_succ, true_iff, spDist_self G hw]
    exact spDist_pos_of_ne G hw (AllReachable.to_reachable G hreach b) (Ne.symm hb)
  · subst b
    simp only [not_lt_zero, false_iff, not_lt, spDist_self G hw]
    exact spDist_nonneg G hw (AllReachable.to_reachable G hreach a)
  · constructor
    · intro hlt
      have hfin : L.symm ⟨a, ha⟩ < L.symm ⟨b, hb⟩ := by
        change (L.symm ⟨a, ha⟩).1 < (L.symm ⟨b, hb⟩).1; omega
      have h := IsDistOrder.strictMono G hL hfin
      simpa using h
    · intro hlt
      have hfin : L.symm ⟨a, ha⟩ < L.symm ⟨b, hb⟩ := by
        by_contra hge
        push Not at hge
        rcases eq_or_lt_of_le hge with heq | hgt
        · have hab : a = b := (congrArg Subtype.val (L.symm.injective heq)).symm
          subst a; linarith
        · have h := IsDistOrder.strictMono G hL hgt
          simp only [Equiv.apply_symm_apply] at h
          linarith
      exact Nat.add_lt_add_right hfin 1

/-- **Part A (adjacent forward edges)**: let `F_adj` be the forward edges `(u, v)` with
`rank(v) = rank(u) + 1`. Selecting the larger parity class of `rank(u)` gives `≥ F_adj.card / 2`
disjoint adjacent pairs whose independent swaps all remain valid linearizations of `(G, s)`,
yielding `2 ^ ((F_adj.card + 1) / 2) ≤ numLinearizations G s`. -/
theorem adj_forward_edges_linearizations_bound {G : Digraph V} {w : V → V → ℝ}
    (hw : IsPosWeight G w) {s : V} (hreach : AllReachable G s) (hdist : HasDistinctDists G w s)
    [DecidablePred fun e : V × V ↦
      IsForwardEdge G w s e.1 e.2 ∧
      orderRank (distOrder G hdist) e.2 = orderRank (distOrder G hdist) e.1 + 1] :
    let L := distOrder G hdist
    let F_adj := Finset.univ.filter fun e : V × V ↦
      IsForwardEdge G w s e.1 e.2 ∧ orderRank L e.2 = orderRank L e.1 + 1
    2 ^ ((F_adj.card + 1) / 2) ≤ numLinearizations G s := by
  classical
  let L := distOrder G hdist
  have hL : IsDistOrder G w s L := distOrder_spec G hdist
  set F_adj := Finset.univ.filter fun e : V × V ↦
    IsForwardEdge G w s e.1 e.2 ∧ orderRank L e.2 = orderRank L e.1 + 1
  suffices 2 ^ ((F_adj.card + 1) / 2) ≤ numLinearizations G s by
    simpa only [Finset.filter_congr_decidable] using this
  obtain ⟨_, _, _, _, _, _, _, _, hts, _, hpar_all⟩ := dijkstraRun_correct G hw hreach
  let par : {v : V // v ≠ s} → V := fun v ↦ Classical.choose (hpar_all v.1 v.2)
  have hpar_eq : ∀ v : {v : V // v ≠ s}, (dijkstraRun G w s).parent v.1 = some (par v) := fun v ↦
    (Classical.choose_spec (hpar_all v.1 v.2)).1
  have hpar_adj : ∀ v : {v : V // v ≠ s}, G.Adj (par v) v.1 := fun v ↦
    (Classical.choose_spec (hpar_all v.1 v.2)).2.1
  have hpar_rank_lt : ∀ v : {v : V // v ≠ s}, orderRank L (par v) < orderRank L v.1 := fun v ↦ by
    have hsp_le : spDist G w s (par v) ≤ spDist G w s v.1 :=
      (Classical.choose_spec (hpar_all v.1 v.2)).2.2.1
    have hts_le : (dijkstraRun G w s).popTimeVal (par v) ≤ (dijkstraRun G w s).pushTimeVal v.1 :=
      (Classical.choose_spec (hpar_all v.1 v.2)).2.2.2
    obtain ⟨a_v, b_v, hap_v, hbp_v, _, hab_v, _⟩ := hts v.1 v.2
    have hne : par v ≠ v.1 := fun h ↦ by
      rw [h, DijkstraState.popTimeVal_eq, DijkstraState.pushTimeVal_eq, hbp_v, hap_v] at hts_le
      simp only [Option.getD_some] at hts_le
      omega
    have hsp_lt : spDist G w s (par v) < spDist G w s v.1 :=
      lt_of_le_of_ne hsp_le fun heq ↦ hne (HasDistinctDists.injective G hdist heq)
    exact (orderRank_lt_iff hw hreach hL).mpr hsp_lt
  -- Every `(u, v) ∈ F_adj` has `1 ≤ orderRank L u` (since `u = s` would force `par v = s`).
  have hF_adj_ge1 : ∀ e ∈ F_adj, 1 ≤ orderRank L e.1 := fun e he ↦ by
    obtain ⟨hfwd, hstep⟩ := (Finset.mem_filter.mp he).2
    by_contra h0
    have hu0 : orderRank L e.1 = 0 := by omega
    have hus : e.1 = s := orderRank_injective L (hu0.trans (orderRank_self L).symm)
    have hvs : e.2 ≠ s := fun h ↦ by rw [h, orderRank_self] at hstep; omega
    have hp_lt := hpar_rank_lt ⟨e.2, hvs⟩
    dsimp only at hp_lt
    have hp0 : orderRank L (par ⟨e.2, hvs⟩) = 0 := by omega
    have hps : par ⟨e.2, hvs⟩ = s := orderRank_injective L (hp0.trans (orderRank_self L).symm)
    have hpar_v := hpar_eq ⟨e.2, hvs⟩
    dsimp only at hpar_v
    rw [hps] at hpar_v
    have hpar_e1 : (dijkstraRun G w s).parent e.2 = some e.1 := hus.symm ▸ hpar_v
    exact ((isForwardEdge_iff G w s e.1 e.2).mp hfwd).2.2 hpar_e1
  -- Split `F_adj` into even and odd `orderRank L e.1`, pick the larger half `S`.
  let F_even := F_adj.filter fun e ↦ orderRank L e.1 % 2 = 0
  let F_odd := F_adj.filter fun e ↦ orderRank L e.1 % 2 = 1
  have hpart : F_adj.card = F_even.card + F_odd.card := by
    have hun : F_adj = F_even ∪ F_odd := by
      ext e; simp only [F_even, F_odd, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h; by_cases h0 : orderRank L e.1 % 2 = 0 <;> [exact Or.inl ⟨h, h0⟩;
          exact Or.inr ⟨h, by omega⟩]
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    have hdisj : Disjoint F_even F_odd := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp h2).2
      omega
    rw [hun, Finset.card_union_of_disjoint hdisj]
  let S := if F_even.card ≥ F_odd.card then F_even else F_odd
  have hS_sub : S ⊆ F_adj := by
    dsimp only [S]; split_ifs <;> exact Finset.filter_subset _ _
  have hS_card : (F_adj.card + 1) / 2 ≤ S.card := by
    dsimp only [S]; split_ifs <;> omega
  have hS_parity : ∀ e₁ ∈ S, ∀ e₂ ∈ S, orderRank L e₁.1 % 2 = orderRank L e₂.1 % 2 := by
    intro e₁ h1 e₂ h2
    dsimp only [S] at h1 h2
    split_ifs at h1 h2
    · rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
    · rw [(Finset.mem_filter.mp h1).2, (Finset.mem_filter.mp h2).2]
  -- Index `S` by the `Fin n`-index of `e.1` (`k = orderRank L e.1 - 1`):
  let n := Fintype.card {v : V // v ≠ s}
  have hS_idx_lt : ∀ e ∈ S, orderRank L e.1 - 1 + 1 < n := fun e he ↦ by
    have h1 := hF_adj_ge1 e (hS_sub he)
    have hstep := (Finset.mem_filter.mp (hS_sub he)).2.2
    have hlt := orderRank_lt_card L e.2
    have hcard : n + 1 = Fintype.card V := by
      dsimp only [n]
      rw [Fintype.card_subtype,
        show Finset.univ.filter (fun x : V ↦ x ≠ s) = Finset.univ.erase s from by ext x; simp,
        Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]
      have := Fintype.card_pos_iff.mpr ⟨s⟩; omega
    omega
  -- Map each subset `I ⊆ S` to a rank function `rk_I : V → ℝ` swapping `(e.1, e.2)` for `e ∈ I`.
  let swapRank (I : Finset (V × V)) (v : V) : ℕ :=
    if ∃ e ∈ I, e.1 = v then orderRank L v + 1
    else if ∃ e ∈ I, e.2 = v then orderRank L v - 1
    else orderRank L v
  have hS_disj_ends : ∀ e₁ ∈ S, ∀ e₂ ∈ S, e₁.1 ≠ e₂.2 := fun e₁ h1 e₂ h2 heq ↦ by
    have hp := hS_parity e₁ h1 e₂ h2
    have hs2 := (Finset.mem_filter.mp (hS_sub h2)).2.2
    rw [← heq] at hs2
    omega
  have hswap_self : ∀ I ⊆ S, swapRank I s = 0 := fun I hI ↦ by
    dsimp only [swapRank]
    have h1 : ¬ ∃ e ∈ I, e.1 = s := by
      rintro ⟨e, he, hs⟩
      have := hF_adj_ge1 e (hS_sub (hI he))
      rw [hs, orderRank_self] at this; omega
    have h2 : ¬ ∃ e ∈ I, e.2 = s := by
      rintro ⟨e, he, hs⟩
      have := (Finset.mem_filter.mp (hS_sub (hI he))).2.2
      rw [hs, orderRank_self] at this; omega
    simp [h1, h2, orderRank_self]
  have hswap_inj : ∀ I ⊆ S, Function.Injective (swapRank I) := by
    intro I hI a b hab
    have hstep_I : ∀ e ∈ I, orderRank L e.2 = orderRank L e.1 + 1 := fun e he ↦
      (Finset.mem_filter.mp (hS_sub (hI he))).2.2
    have hge1_I : ∀ e ∈ I, 1 ≤ orderRank L e.1 := fun e he ↦ hF_adj_ge1 e (hS_sub (hI he))
    -- `swapRank I` is an involution on `orderRank L`-values (each `e ∈ I` swaps `r ↔ r + 1`).
    have hcase : ∀ x : V,
        (∃ e ∈ I, e.1 = x ∧ swapRank I x = orderRank L e.2) ∨
        (∃ e ∈ I, e.2 = x ∧ swapRank I x = orderRank L e.1) ∨
        ((¬ ∃ e ∈ I, e.1 = x) ∧ (¬ ∃ e ∈ I, e.2 = x) ∧ swapRank I x = orderRank L x) := fun x ↦ by
      by_cases h1 : ∃ e ∈ I, e.1 = x
      · obtain ⟨e, he, rfl⟩ := h1
        left; refine ⟨e, he, rfl, ?_⟩
        simp only [swapRank, show ∃ e' ∈ I, e'.1 = e.1 from ⟨e, he, rfl⟩, ↓reduceIte, hstep_I e he]
      · by_cases h2 : ∃ e ∈ I, e.2 = x
        · obtain ⟨e, he, rfl⟩ := h2
          right; left; refine ⟨e, he, rfl, ?_⟩
          simp only [swapRank, h1, show ∃ e' ∈ I, e'.2 = e.2 from ⟨e, he, rfl⟩, ↓reduceIte]
          have := hstep_I e he; omega
        · right; right; exact ⟨h1, h2, by simp only [swapRank, h1, h2, ↓reduceIte]⟩
    -- If `swapRank I x = orderRank L y` with `y` an endpoint of `e ∈ I`, `x` is the other.
    rcases hcase a with ⟨ea, hea, rfl, hswa⟩ | ⟨ea, hea, rfl, hswa⟩ | ⟨hna1, hna2, hswa⟩ <;>
    rcases hcase b with ⟨eb, heb, rfl, hswb⟩ | ⟨eb, heb, rfl, hswb⟩ | ⟨hnb1, hnb2, hswb⟩
    · rw [hswa, hswb] at hab
      have h2 := orderRank_injective L hab
      have h1 : orderRank L ea.1 = orderRank L eb.1 := by
        have := hstep_I ea hea; have := hstep_I eb heb; rw [h2] at *; omega
      exact orderRank_injective L h1
    · rw [hswa, hswb] at hab
      exact (hS_disj_ends eb (hI heb) ea (hI hea) (orderRank_injective L hab.symm)).elim
    · rw [hswa, hswb] at hab
      exact (hnb2 ⟨ea, hea, orderRank_injective L hab⟩).elim
    · rw [hswa, hswb] at hab
      exact (hS_disj_ends ea (hI hea) eb (hI heb) (orderRank_injective L hab)).elim
    · rw [hswa, hswb] at hab
      have h1 := orderRank_injective L hab
      have h2 : orderRank L ea.2 = orderRank L eb.2 := by
        rw [hstep_I ea hea, hstep_I eb heb, h1]
      exact orderRank_injective L h2
    · rw [hswa, hswb] at hab
      exact (hnb1 ⟨ea, hea, orderRank_injective L hab⟩).elim
    · rw [hswa, hswb] at hab
      exact (hna2 ⟨eb, heb, orderRank_injective L hab.symm⟩).elim
    · rw [hswa, hswb] at hab
      exact (hna1 ⟨eb, heb, orderRank_injective L hab.symm⟩).elim
    · rw [hswa, hswb] at hab
      exact orderRank_injective L hab
  -- For every `I ⊆ S`, `swapRank I` strictly increases along every tree edge `(par v, v)`.
  have hswap_par_lt : ∀ I ⊆ S, ∀ v : {v : V // v ≠ s},
      swapRank I (par v) < swapRank I v.1 := by
    intro I hI v
    have hlt := hpar_rank_lt v
    have hne_I : (par v, v.1) ∉ I := fun hmem ↦ by
      have hfwd := (Finset.mem_filter.mp (hS_sub (hI hmem))).2.1
      exact ((isForwardEdge_iff G w s (par v) v.1).mp hfwd).2.2 (hpar_eq v)
    have hstep_I : ∀ e ∈ I, orderRank L e.2 = orderRank L e.1 + 1 := fun e he ↦
      (Finset.mem_filter.mp (hS_sub (hI he))).2.2
    by_cases hp1 : ∃ e ∈ I, e.1 = par v
    · obtain ⟨e₁, he₁, hpe₁⟩ := hp1
      have hswp : swapRank I (par v) = orderRank L (par v) + 1 := by
        simp only [swapRank, show ∃ e ∈ I, e.1 = par v from ⟨e₁, he₁, hpe₁⟩, ↓reduceIte]
      by_cases hv1 : ∃ e ∈ I, e.1 = v.1
      · have hswv : swapRank I v.1 = orderRank L v.1 + 1 := by
          simp only [swapRank, hv1, ↓reduceIte]
        omega
      · by_cases hv2 : ∃ e ∈ I, e.2 = v.1
        · obtain ⟨e₂, he₂, hve₂⟩ := hv2
          have hswv : swapRank I v.1 = orderRank L v.1 - 1 := by
            simp only [swapRank, hv1, show ∃ e ∈ I, e.2 = v.1 from ⟨e₂, he₂, hve₂⟩, ↓reduceIte]
          have hpar_eq_mod := hS_parity e₁ (hI he₁) e₂ (hI he₂)
          have hst2 := hstep_I e₂ he₂
          rw [hpe₁] at hpar_eq_mod; rw [hve₂] at hst2
          by_cases hdiff : orderRank L v.1 = orderRank L (par v) + 1
          · have he₁2 : e₁.2 = v.1 := orderRank_injective L (by rw [hstep_I e₁ he₁, hpe₁]; omega)
            have he₁_eq : e₁ = (par v, v.1) := Prod.ext hpe₁ he₁2
            exact (hne_I (he₁_eq ▸ he₁)).elim
          · omega
        · have hswv : swapRank I v.1 = orderRank L v.1 := by
            simp only [swapRank, hv1, hv2, ↓reduceIte]
          by_cases hdiff : orderRank L v.1 = orderRank L (par v) + 1
          · have he₁2 : e₁.2 = v.1 := orderRank_injective L (by rw [hstep_I e₁ he₁, hpe₁]; omega)
            exact (hv2 ⟨e₁, he₁, he₁2⟩).elim
          · omega
    · have hswp_le : swapRank I (par v) ≤ orderRank L (par v) := by
        dsimp only [swapRank]; split_ifs <;> omega
      by_cases hv1 : ∃ e ∈ I, e.1 = v.1
      · have hswv : swapRank I v.1 = orderRank L v.1 + 1 := by
          simp only [swapRank, hv1, ↓reduceIte]
        omega
      · by_cases hv2 : ∃ e ∈ I, e.2 = v.1
        · obtain ⟨e₂, he₂, hve₂⟩ := hv2
          have hswv : swapRank I v.1 = orderRank L v.1 - 1 := by
            simp only [swapRank, hv1, show ∃ e ∈ I, e.2 = v.1 from ⟨e₂, he₂, hve₂⟩, ↓reduceIte]
          by_cases hdiff : orderRank L v.1 = orderRank L (par v) + 1
          · have he₂1 : e₂.1 = par v :=
              orderRank_injective L (by have := hstep_I e₂ he₂; rw [hve₂] at this; omega)
            exact (hp1 ⟨e₂, he₂, he₂1⟩).elim
          · omega
        · have hswv : swapRank I v.1 = orderRank L v.1 := by
            simp only [swapRank, hv1, hv2, ↓reduceIte]
          omega
  -- Turn each `I ∈ S.powerset` into a distinct linearization `L_I ∈ linearizations G s`!
  have hlin_I : ∀ I ∈ S.powerset,
      ∃ L_I ∈ linearizations G s, ∀ a b : {v : V // v ≠ s},
        L_I.symm a < L_I.symm b ↔ swapRank I a.1 < swapRank I b.1 := by
    intro I hI_mem
    have hI := Finset.mem_powerset.mp hI_mem
    let rkR : V → ℝ := fun v ↦ (swapRank I v : ℝ)
    have hrk_s : rkR s = 0 := by simp [rkR, hswap_self I hI]
    have hrk_nn : ∀ v, 0 ≤ rkR v := fun v ↦ Nat.cast_nonneg _
    have hrk_lt : ∀ v : {v : V // v ≠ s}, rkR (par v) < rkR v.1 := fun v ↦
      Nat.cast_lt.mpr (hswap_par_lt I hI v)
    let M : ℝ := (Fintype.card V : ℝ) + 2
    have hM : ∀ v, rkR v < M := fun v ↦ by
      dsimp only [rkR, M]
      have h1 : swapRank I v ≤ Fintype.card V := by
        have := orderRank_lt_card L v
        dsimp only [swapRank]; split_ifs <;> omega
      have h1R : (swapRank I v : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h1
      linarith
    obtain ⟨w', hw'_pos, _, _, hw'_dist⟩ :=
      spDist_eq_rank_of_arborescence G par hpar_adj rkR hrk_s hrk_nn hrk_lt M hM
    have hw'_inj : Function.Injective (fun v : {v : V // v ≠ s} ↦ spDist G w' s v.1) := by
      intro a b hab
      dsimp only at hab
      rw [hw'_dist a.1, hw'_dist b.1] at hab
      dsimp only [rkR] at hab
      have hnat : swapRank I a.1 = swapRank I b.1 := by exact_mod_cast hab
      exact Subtype.ext (hswap_inj I hI hnat)
    obtain ⟨L_I, hL_I_mono⟩ := exists_sort_equiv hw'_inj
    have hL_I_ord : IsDistOrder G w' s L_I := IsDistOrder.mk G hL_I_mono
    have hL_I_dist : HasDistinctDists G w' s :=
      hasDistinctDists_of_isDistOrder G hw'_pos hreach hL_I_ord
    refine ⟨L_I, (mem_linearizations_iff G s L_I).mpr
      ((isLinearization_iff G).mpr ⟨w', hw'_pos, hL_I_dist, hL_I_ord⟩), fun a b ↦ ?_⟩
    constructor
    · intro hlt
      have h := IsDistOrder.strictMono G hL_I_ord hlt
      simp only [Equiv.apply_symm_apply] at h
      rw [hw'_dist a.1, hw'_dist b.1] at h
      dsimp only [rkR] at h
      exact_mod_cast h
    · intro hlt
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · have hab : a = b := (L_I.symm.injective heq).symm
        rw [hab] at hlt; omega
      · have h := IsDistOrder.strictMono G hL_I_ord hgt
        simp only [Equiv.apply_symm_apply] at h
        rw [hw'_dist a.1, hw'_dist b.1] at h
        dsimp only [rkR] at h
        have : swapRank I b.1 < swapRank I a.1 := by exact_mod_cast h
        omega
  have hpow_le : (S.powerset).card ≤ numLinearizations G s := by
    rw [numLinearizations_eq]
    refine Finset.card_le_card_of_injOn
      (fun I ↦ if hI : I ∈ S.powerset then Classical.choose (hlin_I I hI) else L)
      (fun I hI ↦ by
        simp only [Finset.mem_coe] at hI ⊢
        simp only [hI, ↓reduceDIte]
        exact (Classical.choose_spec (hlin_I I hI)).1)
      (fun I₁ hI₁ I₂ hI₂ heq ↦ by
        simp only [Finset.mem_coe] at hI₁ hI₂
        simp only [hI₁, hI₂, ↓reduceDIte] at heq
        have h1 := (Classical.choose_spec (hlin_I I₁ hI₁)).2
        have h2 := (Classical.choose_spec (hlin_I I₂ hI₂)).2
        rw [heq] at h1
        have hsub1 := Finset.mem_powerset.mp hI₁
        have hsub2 := Finset.mem_powerset.mp hI₂
        ext e
        constructor <;> intro he
        · have heS := hsub1 he
          have he1_ne : e.1 ≠ s := fun h ↦ by
            have := hF_adj_ge1 e (hS_sub heS); rw [h, orderRank_self] at this; omega
          have he2_ne : e.2 ≠ s := fun h ↦ by
            have := (Finset.mem_filter.mp (hS_sub heS)).2.2; rw [h, orderRank_self] at this; omega
          have hstep := (Finset.mem_filter.mp (hS_sub heS)).2.2
          have hsw1 : swapRank I₁ e.2 < swapRank I₁ e.1 := by
            have ha : swapRank I₁ e.1 = orderRank L e.1 + 1 := by
              simp only [swapRank, show ∃ e' ∈ I₁, e'.1 = e.1 from ⟨e, he, rfl⟩, ↓reduceIte]
            have hb_not1 : ¬ ∃ e' ∈ I₁, e'.1 = e.2 := by
              rintro ⟨e', he', h'⟩; exact hS_disj_ends e' (hsub1 he') e heS h'
            have hb : swapRank I₁ e.2 = orderRank L e.2 - 1 := by
              simp only [swapRank, hb_not1, show ∃ e' ∈ I₁, e'.2 = e.2 from ⟨e, he, rfl⟩,
                ↓reduceIte]
            omega
          have hsw2 : swapRank I₂ e.2 < swapRank I₂ e.1 :=
            (h2 ⟨e.2, he2_ne⟩ ⟨e.1, he1_ne⟩).mp ((h1 ⟨e.2, he2_ne⟩ ⟨e.1, he1_ne⟩).mpr hsw1)
          by_contra hnot
          have ha_not1 : ¬ ∃ e' ∈ I₂, e'.1 = e.1 := by
            rintro ⟨e', he', h'⟩
            have hstep' := (Finset.mem_filter.mp (hS_sub (hsub2 he'))).2.2
            have h2' : e'.2 = e.2 := orderRank_injective L (by rw [hstep', h', ← hstep])
            exact hnot (Prod.ext h' h2' ▸ he')
          have ha_not2 : ¬ ∃ e' ∈ I₂, e'.2 = e.1 := by
            rintro ⟨e', he', h'⟩; exact hS_disj_ends e heS e' (hsub2 he') h'.symm
          have hb_not2 : ¬ ∃ e' ∈ I₂, e'.2 = e.2 := by
            rintro ⟨e', he', h'⟩
            have hstep' := (Finset.mem_filter.mp (hS_sub (hsub2 he'))).2.2
            have h1' : e'.1 = e.1 := orderRank_injective L (by rw [h'] at hstep'; omega)
            exact hnot (Prod.ext h1' h' ▸ he')
          have ha2 : swapRank I₂ e.1 = orderRank L e.1 := by
            simp only [swapRank, ha_not1, ha_not2, ↓reduceIte]
          have hb2 : orderRank L e.2 ≤ swapRank I₂ e.2 := by
            by_cases h1' : ∃ e' ∈ I₂, e'.1 = e.2
            · simp only [swapRank, h1', ↓reduceIte]; omega
            · simp only [swapRank, h1', hb_not2, ↓reduceIte]; exact le_rfl
          omega
        · have heS := hsub2 he
          have he1_ne : e.1 ≠ s := fun h ↦ by
            have := hF_adj_ge1 e (hS_sub heS); rw [h, orderRank_self] at this; omega
          have he2_ne : e.2 ≠ s := fun h ↦ by
            have := (Finset.mem_filter.mp (hS_sub heS)).2.2; rw [h, orderRank_self] at this; omega
          have hstep := (Finset.mem_filter.mp (hS_sub heS)).2.2
          have hsw2 : swapRank I₂ e.2 < swapRank I₂ e.1 := by
            have ha : swapRank I₂ e.1 = orderRank L e.1 + 1 := by
              simp only [swapRank, show ∃ e' ∈ I₂, e'.1 = e.1 from ⟨e, he, rfl⟩, ↓reduceIte]
            have hb_not1 : ¬ ∃ e' ∈ I₂, e'.1 = e.2 := by
              rintro ⟨e', he', h'⟩; exact hS_disj_ends e' (hsub2 he') e heS h'
            have hb : swapRank I₂ e.2 = orderRank L e.2 - 1 := by
              simp only [swapRank, hb_not1, show ∃ e' ∈ I₂, e'.2 = e.2 from ⟨e, he, rfl⟩,
                ↓reduceIte]
            omega
          have hsw1 : swapRank I₁ e.2 < swapRank I₁ e.1 :=
            (h1 ⟨e.2, he2_ne⟩ ⟨e.1, he1_ne⟩).mp ((h2 ⟨e.2, he2_ne⟩ ⟨e.1, he1_ne⟩).mpr hsw2)
          by_contra hnot
          have ha_not1 : ¬ ∃ e' ∈ I₁, e'.1 = e.1 := by
            rintro ⟨e', he', h'⟩
            have hstep' := (Finset.mem_filter.mp (hS_sub (hsub1 he'))).2.2
            have h2' : e'.2 = e.2 := orderRank_injective L (by rw [hstep', h', ← hstep])
            exact hnot (Prod.ext h' h2' ▸ he')
          have ha_not2 : ¬ ∃ e' ∈ I₁, e'.2 = e.1 := by
            rintro ⟨e', he', h'⟩; exact hS_disj_ends e heS e' (hsub1 he') h'.symm
          have hb_not2 : ¬ ∃ e' ∈ I₁, e'.2 = e.2 := by
            rintro ⟨e', he', h'⟩
            have hstep' := (Finset.mem_filter.mp (hS_sub (hsub1 he'))).2.2
            have h1' : e'.1 = e.1 := orderRank_injective L (by rw [h'] at hstep'; omega)
            exact hnot (Prod.ext h1' h' ▸ he')
          have ha1 : swapRank I₁ e.1 = orderRank L e.1 := by
            simp only [swapRank, ha_not1, ha_not2, ↓reduceIte]
          have hb1 : orderRank L e.2 ≤ swapRank I₁ e.2 := by
            by_cases h1' : ∃ e' ∈ I₁, e'.1 = e.2
            · simp only [swapRank, h1', ↓reduceIte]; omega
            · simp only [swapRank, h1', hb_not2, ↓reduceIte]; exact le_rfl
          omega)
  rw [Finset.card_powerset] at hpow_le
  exact (Nat.pow_le_pow_right (by omega) hS_card).trans hpow_le

/-- **Half-integer shortcut weight construction** for a non-adjacent forward edge `e* = (u*, v*)`
(`rank v* ≥ rank u* + 2`):
Assigns `rank y - rank x` to every exploration-tree edge `(x, y)`, `1/2` to `e*`, and arbitrary
weights `≥ |V| + 1` to every other edge. Then:
1. `IsPosWeight G w*` and `HasDistinctDists G w* s` (non-descendants of `v*` have integer
   distances; `T_exp`-descendants of `v*` have half-integer distances!).
2. For every `z` with `rank z ≤ rank u*`, `spDist G w* s z = rank z`.
3. `spDist G w* s v* = rank u* + 1/2`.
4. For every `z ≠ v*` with `rank z > rank u*`, `rank u* + 1 ≤ spDist G w* s z`.
Hence `e* = (u*, v*)` is uniquely determined by `distOrder G hw*_dist`! -/
theorem shortcut_weight_spec {G : Digraph V} {w : V → V → ℝ}
    (hw : IsPosWeight G w) {s : V} (hreach : AllReachable G s) (hdist : HasDistinctDists G w s)
    {eStar : V × V} (he_fwd : IsForwardEdge G w s eStar.1 eStar.2)
    (he_gap : orderRank (distOrder G hdist) eStar.1 + 2 ≤ orderRank (distOrder G hdist) eStar.2)
    (wStar : V → V → ℝ)
    (hTree : ∀ x y, (dijkstraRun G w s).parent y = some x →
      wStar x y = ((orderRank (distOrder G hdist) y - orderRank (distOrder G hdist) x : ℕ) : ℝ))
    (hStar : wStar eStar.1 eStar.2 = (1 : ℝ) / 2)
    (hOther : ∀ x y, G.Adj x y → (dijkstraRun G w s).parent y ≠ some x → (x, y) ≠ eStar →
      ((Fintype.card V : ℝ) + 1) ≤ wStar x y) :
    IsPosWeight G wStar ∧ HasDistinctDists G wStar s ∧
    (∀ z, orderRank (distOrder G hdist) z ≤ orderRank (distOrder G hdist) eStar.1 →
      spDist G wStar s z = (orderRank (distOrder G hdist) z : ℝ)) ∧
    spDist G wStar s eStar.2 = (orderRank (distOrder G hdist) eStar.1 : ℝ) + 1 / 2 ∧
    (∀ z, z ≠ eStar.2 → orderRank (distOrder G hdist) eStar.1 < orderRank (distOrder G hdist) z →
      (orderRank (distOrder G hdist) eStar.1 : ℝ) + 1 ≤ spDist G wStar s z) := by
  classical
  let L := distOrder G hdist
  have hL : IsDistOrder G w s L := distOrder_spec G hdist
  set rk := orderRank L
  obtain ⟨_, _, _, _, _, _, _, hspar, hts, _, hpar_all⟩ := dijkstraRun_correct G hw hreach
  let treeEdge : V → V → Prop := fun x y ↦ (dijkstraRun G w s).parent y = some x
  have htree_adj : ∀ {x y}, treeEdge x y → G.Adj x y := fun {x y} hxy ↦ by
    dsimp only [treeEdge] at hxy
    have hys : y ≠ s := fun h ↦ by rw [h, hspar] at hxy; cases hxy
    obtain ⟨u, hu_par, hu_adj, _, _⟩ := hpar_all y hys
    rw [hxy] at hu_par; injection hu_par with hux; exact hux ▸ hu_adj
  have htree_lt : ∀ {x y}, treeEdge x y → rk x < rk y := fun {x y} hxy ↦ by
    dsimp only [treeEdge] at hxy
    have hys : y ≠ s := fun h ↦ by rw [h, hspar] at hxy; cases hxy
    obtain ⟨u, hu_par, _, hsp_le, hts_le⟩ := hpar_all y hys
    rw [hxy] at hu_par; injection hu_par with hux; subst u
    obtain ⟨a_y, b_y, hap_y, hbp_y, _, hab_y, _⟩ := hts y hys
    have hne : x ≠ y := fun h ↦ by
      rw [h, DijkstraState.popTimeVal_eq, DijkstraState.pushTimeVal_eq, hbp_y, hap_y] at hts_le
      simp only [Option.getD_some] at hts_le; omega
    have hsp_lt := lt_of_le_of_ne hsp_le fun heq ↦ hne (HasDistinctDists.injective G hdist heq)
    exact (orderRank_lt_iff hw hreach hL).mpr hsp_lt
  have hwStar_pos : IsPosWeight G wStar := IsPosWeight.mk G fun x y hxy ↦ by
    by_cases ht : treeEdge x y
    · rw [hTree x y ht]
      have := htree_lt ht; exact Nat.cast_pos.mpr (by omega)
    · by_cases hs : (x, y) = eStar
      · rw [show x = eStar.1 from congrArg Prod.fst hs, show y = eStar.2 from congrArg Prod.snd hs,
          hStar]; norm_num
      · have h1 := hOther x y hxy ht hs
        have h2 : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
        linarith
  -- Define `isDesc a b := Relation.ReflTransGen treeEdge a b`.
  let isDesc : V → V → Prop := Relation.ReflTransGen treeEdge
  have hisDesc_rk_le : ∀ {a b}, isDesc a b → rk a ≤ rk b := fun hab ↦ by
    induction hab with
    | refl => exact le_rfl
    | tail _ hstep ih => exact ih.trans (htree_lt hstep).le
  have hisDesc_walk : ∀ {a b}, isDesc a b →
      ∃ p : DirWalk G a b, p.weight wStar = (rk b : ℝ) - (rk a : ℝ) := fun hab ↦ by
    induction hab with
    | refl => exact ⟨.nil, by simp⟩
    | tail h1 hstep ih =>
      rename_i b c
      obtain ⟨p, hp⟩ := ih
      refine ⟨p.snoc (htree_adj hstep), ?_⟩
      rw [DirWalk.weight_snoc, hp, hTree b c hstep]
      have hle : rk b ≤ rk c := (htree_lt hstep).le
      rw [Nat.cast_sub hle]; ring
  have hisDesc_from_s : ∀ z : V, isDesc s z := by
    suffices ∀ k : ℕ, ∀ z : V, rk z ≤ k → isDesc s z from fun z ↦ this (rk z) z le_rfl
    intro k
    induction k with
    | zero =>
      intro z hz
      have hzs : z = s :=
        orderRank_injective L (by dsimp only [rk] at hz; rw [orderRank_self]; omega)
      exact hzs ▸ Relation.ReflTransGen.refl
    | succ k ih =>
      intro z hz
      by_cases hzs : z = s
      · exact hzs ▸ Relation.ReflTransGen.refl
      · obtain ⟨u, hu_par, _, _, _⟩ := hpar_all z hzs
        have hlt := htree_lt hu_par
        exact Relation.ReflTransGen.tail (ih u (by omega)) hu_par
  -- Upper bound on `spDist G wStar s z`:
  have hsp_le_rk : ∀ z : V, spDist G wStar s z ≤ (rk z : ℝ) := fun z ↦ by
    obtain ⟨p, hp⟩ := hisDesc_walk (hisDesc_from_s z)
    have h := spDist_le_weight G hwStar_pos p
    rw [hp, show rk s = 0 from orderRank_self L] at h; simpa using h
  let Δ : ℕ := rk eStar.2 - rk eStar.1
  have hΔ_ge2 : 2 ≤ Δ := by omega
  have hsp_le_desc : ∀ z : V, isDesc eStar.2 z →
      spDist G wStar s z ≤ ((rk z - Δ : ℕ) : ℝ) + 1 / 2 := fun z hz ↦ by
    obtain ⟨p₁, hp₁⟩ := hisDesc_walk (hisDesc_from_s eStar.1)
    obtain ⟨p₂, hp₂⟩ := hisDesc_walk hz
    have h := spDist_le_weight G hwStar_pos
      ((p₁.snoc ((isForwardEdge_iff G w s eStar.1 eStar.2).mp he_fwd).1).append p₂)
    rw [DirWalk.weight_append, DirWalk.weight_snoc, hp₁, hp₂, hStar,
      show rk s = 0 from orderRank_self L] at h
    have hle1 : rk eStar.2 ≤ rk z := hisDesc_rk_le hz
    have hle2 : Δ ≤ rk z := by omega
    have hcast : ((rk z - Δ : ℕ) : ℝ) = (rk z : ℝ) - (rk eStar.2 : ℝ) + (rk eStar.1 : ℝ) := by
      rw [Nat.cast_sub hle2, show (Δ : ℝ) = (rk eStar.2 : ℝ) - (rk eStar.1 : ℝ) from
        Nat.cast_sub (by omega)]
      ring
    linarith
  -- Classify EVERY walk `p : DirWalk G a b` using ONLY `treeEdge ∪ {eStar}`:
  have hwalk_dag : ∀ {a b : V} (p : DirWalk G a b),
      ((∀ {x y}, treeEdge x y → True) → True) →
      (p.weight wStar ≥ (Fintype.card V : ℝ) + 1) ∨
      (isDesc a b ∧ p.weight wStar = (rk b : ℝ) - (rk a : ℝ)) ∨
      (isDesc a eStar.1 ∧ isDesc eStar.2 b ∧
        p.weight wStar =
          (rk eStar.1 : ℝ) - (rk a : ℝ) + 1 / 2 + ((rk b : ℝ) - (rk eStar.2 : ℝ))) := by
    intro a b p _
    induction p with
    | nil => exact Or.inr (Or.inl ⟨Relation.ReflTransGen.refl, by simp⟩)
    | cons huv rest ih =>
      rename_i x y z
      have hrest_nn : 0 ≤ rest.weight wStar :=
        DirWalk.weight_nonneg (fun a b hab ↦ (IsPosWeight.pos G hwStar_pos hab).le) rest
      have huv_pos : 0 < wStar x y := IsPosWeight.pos G hwStar_pos huv
      by_cases ht : treeEdge x y
      · have hw_xy : wStar x y = (rk y : ℝ) - (rk x : ℝ) := by
          rw [hTree x y ht, Nat.cast_sub (htree_lt ht).le]
        rcases ih with hbig | ⟨hd, hw_r⟩ | ⟨hd1, hd2, hw_r⟩
        · left; rw [DirWalk.weight_cons]; linarith
        · right; left
          refine ⟨Relation.ReflTransGen.head ht hd, ?_⟩
          rw [DirWalk.weight_cons, hw_xy, hw_r]; ring
        · right; right
          refine ⟨Relation.ReflTransGen.head ht hd1, hd2, ?_⟩
          rw [DirWalk.weight_cons, hw_xy, hw_r]; ring
      · by_cases hs : (x, y) = eStar
        · have hx_eq : x = eStar.1 := congrArg Prod.fst hs
          have hy_eq : y = eStar.2 := congrArg Prod.snd hs
          subst hx_eq; subst hy_eq
          rcases ih with hbig | ⟨hd, hw_r⟩ | ⟨hd1, _, _⟩
          · left; rw [DirWalk.weight_cons]; linarith
          · right; right
            refine ⟨Relation.ReflTransGen.refl, hd, ?_⟩
            rw [DirWalk.weight_cons, hStar, hw_r]; ring
          · exfalso
            have := hisDesc_rk_le hd1; omega
        · left
          have hbig := hOther x y huv ht hs
          rw [DirWalk.weight_cons]; linarith
  -- Exact closed-form formula for `spDist G wStar s z`!
  have hsp_exact : ∀ z : V,
      spDist G wStar s z =
        if isDesc eStar.2 z then ((rk z - Δ : ℕ) : ℝ) + 1 / 2 else (rk z : ℝ) := by
    intro z
    obtain ⟨p, _, hp⟩ := exists_shortest_walk G hwStar_pos (AllReachable.to_reachable G hreach z)
    have hlt_card : (rk z : ℝ) < (Fintype.card V : ℝ) + 1 := by
      have : rk z < Fintype.card V := orderRank_lt_card L z
      have hR : (rk z : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast this
      linarith
    rcases hwalk_dag p (fun _ ↦ trivial) with hbig | ⟨_, hw_p⟩ | ⟨_, hd2, hw_p⟩
    · exfalso; linarith [hsp_le_rk z]
    · by_cases hd : isDesc eStar.2 z
      · exfalso
        have h1 := hsp_le_desc z hd
        have hle1 : rk eStar.2 ≤ rk z := hisDesc_rk_le hd
        have hcast : ((rk z - Δ : ℕ) : ℝ) = (rk z : ℝ) - (Δ : ℝ) :=
          Nat.cast_sub (by omega)
        have hΔR : (2 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ_ge2
        rw [show rk s = 0 from orderRank_self L] at hw_p
        simp only [Nat.cast_zero, sub_zero] at hw_p
        linarith
      · simp only [hd, ↓reduceIte]
        rw [show rk s = 0 from orderRank_self L] at hw_p
        simp only [Nat.cast_zero, sub_zero] at hw_p
        linarith
    · simp only [hd2, ↓reduceIte]
      have hle1 : rk eStar.2 ≤ rk z := hisDesc_rk_le hd2
      have hcast : ((rk z - Δ : ℕ) : ℝ) = (rk z : ℝ) - (rk eStar.2 : ℝ) + (rk eStar.1 : ℝ) := by
        rw [Nat.cast_sub (by omega), show (Δ : ℝ) = (rk eStar.2 : ℝ) - (rk eStar.1 : ℝ) from
          Nat.cast_sub (by omega)]
        ring
      rw [show rk s = 0 from orderRank_self L] at hw_p
      simp only [Nat.cast_zero, sub_zero] at hw_p
      linarith
  -- Deduce `HasDistinctDists G wStar s` (integers ≠ half-integers!) and all 3 rank properties!
  have hdistStar : HasDistinctDists G wStar s := HasDistinctDists.mk G fun a b hab ↦ by
    dsimp only at hab
    rw [hsp_exact a, hsp_exact b] at hab
    split_ifs at hab with ha hb hb
    · have hle_a := hisDesc_rk_le ha
      have hle_b := hisDesc_rk_le hb
      have hsub_eq : ((rk a - Δ : ℕ) : ℝ) = ((rk b - Δ : ℕ) : ℝ) := by linarith
      have hnat : rk a - Δ = rk b - Δ := by exact_mod_cast hsub_eq
      exact orderRank_injective L (show rk a = rk b by omega)
    · exfalso
      -- `((rk a - Δ : ℕ) : ℝ) + 1/2 = (rk b : ℝ)` -> `2 * (rk a - Δ) + 1 = 2 * rk b`!
      have h2 : (2 * (rk a - Δ) + 1 : ℕ) = (2 * rk b : ℕ) := by
        have hR : ((2 * (rk a - Δ) + 1 : ℕ) : ℝ) = ((2 * rk b : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast hR
      omega
    · exfalso
      have h2 : (2 * (rk b - Δ) + 1 : ℕ) = (2 * rk a : ℕ) := by
        have hR : ((2 * (rk b - Δ) + 1 : ℕ) : ℝ) = ((2 * rk a : ℕ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast hR
      omega
    · have hnat : rk a = rk b := by exact_mod_cast hab
      exact orderRank_injective L hnat
  refine ⟨hwStar_pos, hdistStar, ?_, ?_, ?_⟩
  · intro z hz
    rw [hsp_exact z]
    have hnot : ¬ isDesc eStar.2 z := fun hd ↦ by have := hisDesc_rk_le hd; omega
    simp [hnot]
  · rw [hsp_exact eStar.2]
    have hd : isDesc eStar.2 eStar.2 := Relation.ReflTransGen.refl
    simp only [hd, ↓reduceIte, show rk eStar.2 - Δ = rk eStar.1 from by omega]
  · intro z hzne hzgt
    rw [hsp_exact z]
    split_ifs with hd
    · have hle := hisDesc_rk_le hd
      have hne_rk : rk z ≠ rk eStar.2 := fun h ↦ hzne (orderRank_injective L h)
      have hge : rk eStar.1 + 1 ≤ rk z - Δ := by omega
      have hgeR : (rk eStar.1 : ℝ) + 1 ≤ ((rk z - Δ : ℕ) : ℝ) := by exact_mod_cast hge
      linarith
    · have hge : rk eStar.1 + 1 ≤ rk z := by omega
      exact_mod_cast hge

/-- Two distinct non-adjacent forward edges `e₁ ≠ e₂` produce DIFFERENT distance orderings under
their respective half-integer shortcut weightings `w₁, w₂`. -/
theorem shortcut_distOrder_ne {G : Digraph V} {w : V → V → ℝ}
    {s : V} (hdist : HasDistinctDists G w s)
    {e₁ e₂ : V × V}
    (he₁_gap : orderRank (distOrder G hdist) e₁.1 + 2 ≤ orderRank (distOrder G hdist) e₁.2)
    (he₂_gap : orderRank (distOrder G hdist) e₂.1 + 2 ≤ orderRank (distOrder G hdist) e₂.2)
    (hne : e₁ ≠ e₂)
    {w₁ w₂ : V → V → ℝ}
    (h1_le : ∀ z, orderRank (distOrder G hdist) z ≤ orderRank (distOrder G hdist) e₁.1 →
      spDist G w₁ s z = (orderRank (distOrder G hdist) z : ℝ))
    (h1_e : spDist G w₁ s e₁.2 = (orderRank (distOrder G hdist) e₁.1 : ℝ) + 1 / 2)
    (h1_gt : ∀ z, z ≠ e₁.2 → orderRank (distOrder G hdist) e₁.1 < orderRank (distOrder G hdist) z →
      (orderRank (distOrder G hdist) e₁.1 : ℝ) + 1 ≤ spDist G w₁ s z)
    (h2_le : ∀ z, orderRank (distOrder G hdist) z ≤ orderRank (distOrder G hdist) e₂.1 →
      spDist G w₂ s z = (orderRank (distOrder G hdist) z : ℝ))
    (h2_e : spDist G w₂ s e₂.2 = (orderRank (distOrder G hdist) e₂.1 : ℝ) + 1 / 2)
    (h2_gt : ∀ z, z ≠ e₂.2 → orderRank (distOrder G hdist) e₂.1 < orderRank (distOrder G hdist) z →
      (orderRank (distOrder G hdist) e₂.1 : ℝ) + 1 ≤ spDist G w₂ s z)
    {L' : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s}}
    (hL₁ : IsDistOrder G w₁ s L') (hL₂ : IsDistOrder G w₂ s L') : False := by
  let L := distOrder G hdist
  set rk := orderRank L
  have hv₁_ne_s : e₁.2 ≠ s := fun h ↦ by
    have : rk e₁.2 = 0 := by rw [h]; exact orderRank_self L
    omega
  have hv₂_ne_s : e₂.2 ≠ s := fun h ↦ by
    have : rk e₂.2 = 0 := by rw [h]; exact orderRank_self L
    omega
  have hord : ∀ {w' : V → V → ℝ} {a b : {v : V // v ≠ s}},
      IsDistOrder G w' s L' → (spDist G w' s a.1 < spDist G w' s b.1 ↔ L'.symm a < L'.symm b) :=
    fun {w' a b} hLw ↦ ⟨fun hlt ↦ by
      by_contra hge; push Not at hge
      rcases eq_or_lt_of_le hge with heq | hgt
      · have hab := L'.symm.injective heq; rw [hab] at hlt; linarith
      · have := IsDistOrder.strictMono G hLw hgt
        simp only [Equiv.apply_symm_apply] at this; linarith,
      fun hlt ↦ by have := IsDistOrder.strictMono G hLw hlt; simpa using this⟩
  -- For any `x ≠ s`, `L'.symm x` under `w₁` counts `{y ≠ s | spDist w₁ y < spDist w₁ x}`:
  -- Specifically, `L'.symm ⟨e₁.2, hv₁_ne_s⟩ = ⟨rk e₁.1, ...⟩`!
  have hpos_v : ∀ {e : V × V} (he_gap : rk e.1 + 2 ≤ rk e.2) (hv_ne : e.2 ≠ s) {w' : V → V → ℝ},
      (∀ z, rk z ≤ rk e.1 → spDist G w' s z = (rk z : ℝ)) →
      spDist G w' s e.2 = (rk e.1 : ℝ) + 1 / 2 →
      (∀ z, z ≠ e.2 → rk e.1 < rk z → (rk e.1 : ℝ) + 1 ≤ spDist G w' s z) →
      IsDistOrder G w' s L' → (L'.symm ⟨e.2, hv_ne⟩).1 = rk e.1 := by
    intro e he_gap hv_ne w' hle he hgt hLw
    have hcard_lt : (Finset.univ.filter fun x : {v : V // v ≠ s} ↦
        L'.symm x < L'.symm ⟨e.2, hv_ne⟩).card = (L'.symm ⟨e.2, hv_ne⟩).1 := by
      have hbij : (Finset.univ.filter fun x : {v : V // v ≠ s} ↦
            L'.symm x < L'.symm ⟨e.2, hv_ne⟩).card =
          (Finset.univ.filter fun i : Fin (Fintype.card {v : V // v ≠ s}) ↦
            i < L'.symm ⟨e.2, hv_ne⟩).card :=
        Finset.card_bij (fun x _ ↦ L'.symm x)
          (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ _ _ h ↦ L'.symm.injective h)
          (fun i hi ↦ ⟨L' i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa using (Finset.mem_filter.mp hi).2⟩, Equiv.symm_apply_apply L' i⟩)
      rw [hbij]
      have hset : (Finset.univ.filter fun i : Fin (Fintype.card {v : V // v ≠ s}) ↦
            i < L'.symm ⟨e.2, hv_ne⟩).card = (Finset.range (L'.symm ⟨e.2, hv_ne⟩).1).card :=
        Finset.card_bij (fun i _ ↦ i.1)
          (fun i hi ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
          (fun _ _ _ _ h ↦ Fin.ext h)
          (fun k hk ↦ ⟨⟨k, lt_trans (Finset.mem_range.mp hk) (L'.symm ⟨e.2, hv_ne⟩).2⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
      rw [hset, Finset.card_range]
    have hfilt_eq : (Finset.univ.filter fun x : {v : V // v ≠ s} ↦
          L'.symm x < L'.symm ⟨e.2, hv_ne⟩) =
        (Finset.univ.filter fun x : {v : V // v ≠ s} ↦ rk x.1 ≤ rk e.1) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hord hLw]
      constructor
      · intro hlt
        by_contra hnot
        have hgt_rk : rk e.1 < rk x.1 := by omega
        by_cases hxe : x.1 = e.2
        · rw [hxe] at hlt; linarith
        · linarith [hgt x.1 hxe hgt_rk]
      · intro hle_rk
        rw [hle x.1 hle_rk, he]
        have : (rk x.1 : ℝ) ≤ (rk e.1 : ℝ) := by exact_mod_cast hle_rk
        linarith
    have hcard_rk : (Finset.univ.filter fun x : {v : V // v ≠ s} ↦ rk x.1 ≤ rk e.1).card =
        rk e.1 := by
      have hcard_range : (Finset.univ.filter fun x : {v : V // v ≠ s} ↦ rk x.1 ≤ rk e.1).card =
          (Finset.range (rk e.1)).card :=
        Finset.card_bij (fun x _ ↦ (L.symm x).1)
          (fun x hx ↦ by
            have h := (Finset.mem_filter.mp hx).2
            have hrx : rk x.1 = (L.symm x).1 + 1 := by
              change (if hv : x.1 = s then 0 else (L.symm ⟨x.1, hv⟩).1 + 1) = (L.symm x).1 + 1
              simp only [x.2, ↓reduceDIte, Subtype.coe_eta]
            exact Finset.mem_range.mpr (by omega))
          (fun _ _ _ _ h ↦ L.symm.injective (Fin.ext h))
          (fun k hk ↦ by
            have hkle : k < rk e.1 := Finset.mem_range.mp hk
            have hk_lt_card : k < Fintype.card {v : V // v ≠ s} := by
              have hlt_e2 : rk e.2 < Fintype.card V := orderRank_lt_card L e.2
              have hcard : Fintype.card {v : V // v ≠ s} + 1 = Fintype.card V := by
                rw [Fintype.card_subtype,
                  show Finset.univ.filter (fun x : V ↦ x ≠ s) = Finset.univ.erase s from by
                    ext x; simp,
                  Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]
                have := Fintype.card_pos_iff.mpr ⟨s⟩; omega
              omega
            refine ⟨L ⟨k, hk_lt_card⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by simp⟩
            have hrlk : rk (L ⟨k, hk_lt_card⟩).1 = k + 1 := by
              change (if hv : (L ⟨k, hk_lt_card⟩).1 = s then 0
                else (L.symm ⟨(L ⟨k, hk_lt_card⟩).1, hv⟩).1 + 1) = k + 1
              simp only [(L ⟨k, hk_lt_card⟩).2, ↓reduceDIte, Subtype.coe_eta,
                Equiv.symm_apply_apply]
            omega)
      rw [hcard_range, Finset.card_range]
    rw [← hcard_lt, hfilt_eq, hcard_rk]
  have hp1 := hpos_v he₁_gap hv₁_ne_s h1_le h1_e h1_gt hL₁
  have hp2 := hpos_v he₂_gap hv₂_ne_s h2_le h2_e h2_gt hL₂
  by_cases hrk_eq : rk e₁.1 = rk e₂.1
  · have hu_eq : e₁.1 = e₂.1 := orderRank_injective L hrk_eq
    have hsym_eq : L'.symm ⟨e₁.2, hv₁_ne_s⟩ = L'.symm ⟨e₂.2, hv₂_ne_s⟩ := Fin.ext (by omega)
    have hv_eq : e₁.2 = e₂.2 := congrArg Subtype.val (L'.symm.injective hsym_eq)
    exact hne (Prod.ext hu_eq hv_eq)
  · -- WLOG `rk e₁.1 < rk e₂.1`: compare `x = L ⟨rk e₁.1, _⟩` against `e₁.2` under `w₁` vs `w₂`.
    have hcontra : ∀ {ea eb : V × V} (hga : rk ea.1 + 2 ≤ rk ea.2)
        (hva : ea.2 ≠ s) (hrlt : rk ea.1 < rk eb.1) {wa wb : V → V → ℝ},
        (∀ z, rk z ≤ rk ea.1 → spDist G wa s z = (rk z : ℝ)) →
        spDist G wa s ea.2 = (rk ea.1 : ℝ) + 1 / 2 →
        (∀ z, z ≠ ea.2 → rk ea.1 < rk z → (rk ea.1 : ℝ) + 1 ≤ spDist G wa s z) →
        (∀ z, rk z ≤ rk eb.1 → spDist G wb s z = (rk z : ℝ)) →
        spDist G wb s eb.2 = (rk eb.1 : ℝ) + 1 / 2 →
        (∀ z, z ≠ eb.2 → rk eb.1 < rk z → (rk eb.1 : ℝ) + 1 ≤ spDist G wb s z) →
        IsDistOrder G wa s L' → IsDistOrder G wb s L' → False := by
      intro ea eb hga hva hrlt wa wb ha_le ha_e ha_gt hb_le hb_e hb_gt hLa hLb
      have hk_lt : rk ea.1 < Fintype.card {v : V // v ≠ s} := by
        have hlt_ea2 : rk ea.2 < Fintype.card V := orderRank_lt_card L ea.2
        have hcard : Fintype.card {v : V // v ≠ s} + 1 = Fintype.card V := by
          rw [Fintype.card_subtype,
            show Finset.univ.filter (fun x : V ↦ x ≠ s) = Finset.univ.erase s from by ext x; simp,
            Finset.card_erase_of_mem (Finset.mem_univ s), Finset.card_univ]
          have := Fintype.card_pos_iff.mpr ⟨s⟩; omega
        omega
      let x : {v : V // v ≠ s} := L ⟨rk ea.1, hk_lt⟩
      have hrx : rk x.1 = rk ea.1 + 1 := by
        change (if hv : x.1 = s then 0 else (L.symm ⟨x.1, hv⟩).1 + 1) = rk ea.1 + 1
        simp only [x.2, ↓reduceDIte, Subtype.coe_eta, x, Equiv.symm_apply_apply]
      have hxe : x.1 ≠ ea.2 := fun h ↦ by rw [h] at hrx; omega
      -- Under `wa`, `spDist wa ea.2 = rk ea.1 + 1/2 < rk ea.1 + 1 ≤ spDist wa x.1`:
      have hlt_a : spDist G wa s ea.2 < spDist G wa s x.1 := by
        have h1 := ha_gt x.1 hxe (by omega)
        linarith
      -- Under `wb`, `rk x.1 = rk ea.1 + 1 ≤ rk eb.1`, so `spDist wb x.1 = rk ea.1 + 1`:
      have hwx_b : spDist G wb s x.1 = (rk ea.1 : ℝ) + 1 := by
        rw [hb_le x.1 (by omega), hrx]; push_cast; ring
      -- Meanwhile `ea.2` has `rk ea.2 ≥ rk ea.1 + 2`:
      have hlt_b : spDist G wb s x.1 < spDist G wb s ea.2 := by
        by_cases hle_eb : rk ea.2 ≤ rk eb.1
        · rw [hb_le ea.2 hle_eb, hwx_b]
          have : (rk ea.1 : ℝ) + 2 ≤ (rk ea.2 : ℝ) := by exact_mod_cast hga
          linarith
        · by_cases heq_eb : ea.2 = eb.2
          · rw [heq_eb, hb_e, hwx_b]
            have : (rk ea.1 : ℝ) + 1 ≤ (rk eb.1 : ℝ) := by exact_mod_cast hrlt
            linarith
          · have h2 := hb_gt ea.2 heq_eb (by omega)
            have : (rk ea.1 : ℝ) + 1 ≤ (rk eb.1 : ℝ) := by exact_mod_cast hrlt
            linarith
      have h1 := (hord (a := ⟨ea.2, hva⟩) (b := x) hLa).mp hlt_a
      have h2 := (hord (a := x) (b := ⟨ea.2, hva⟩) hLb).mp hlt_b
      exact lt_asymm h1 h2
    rcases lt_or_gt_of_ne hrk_eq with hlt | hgt
    · exact hcontra he₁_gap hv₁_ne_s hlt h1_le h1_e h1_gt h2_le h2_e h2_gt hL₁ hL₂
    · exact hcontra he₂_gap hv₂_ne_s hgt h2_le h2_e h2_gt h1_le h1_e h1_gt hL₂ hL₁


theorem orderRank_ne {s : V}
    (L : Fin (Fintype.card {v : V // v ≠ s}) ≃ {v : V // v ≠ s})
    {v : V} (hv : v ≠ s) :
    orderRank L v = (L.symm ⟨v, hv⟩).1 + 1 := by
  simp [orderRank, hv]

end ForwardEdgeLowerBound

end Papers.arxiv_2504_17327
