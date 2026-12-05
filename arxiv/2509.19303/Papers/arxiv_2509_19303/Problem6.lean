module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Béla Bajnok, "Report on the 63rd Annual
   International Mathematical Olympiad", arXiv:2509.19303 (v1),
   https://arxiv.org/abs/2509.19303v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Bounds.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Chain
import Mathlib.Data.List.Pairwise
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# IMO 2022 Problem 6

Formalization under standard Lean axioms of Problem 6 (proposed by Serbia) and its tree-marking
lemma from Béla Bajnok, *Report on the 63rd Annual International Mathematical Olympiad*
(`arXiv:2509.19303v1`, `IMO2022toMathMag.tex`, lines 186–274).

## Problem Statement

Let `n` be a positive integer. A *Nordic square* is an `n × n` board containing all integers from
`1` to `n ^ 2` so that each cell contains exactly one number. Two distinct cells are adjacent if
they share an edge. A cell adjacent only to cells containing larger numbers is a *valley*. An
*uphill path* is a nonempty sequence of cells starting at a valley such that each subsequent cell
is adjacent to the previous cell and contains a strictly larger number. The smallest possible total
number of uphill paths in an `n × n` Nordic square is `2 * n ^ 2 - 2 * n + 1`.

## Main Declarations

- `Papers.arxiv_2509_19303.GridAdj`: Grid adjacency on `Fin m × Fin n`.
- `Papers.arxiv_2509_19303.gridGraph`: Simple graph of orthogonal grid adjacency on
  `Fin m × Fin n`.
- `Papers.arxiv_2509_19303.IsNordicSquare`: Predicate for an `n × n` board containing
  `1, ..., n ^ 2`.
- `Papers.arxiv_2509_19303.IsValley`: Predicate for a local minimum cell on a board.
- `Papers.arxiv_2509_19303.IsUphillPath`: Predicate for an uphill path starting at a valley.
- `Papers.arxiv_2509_19303.uphillPathCount`: Total number of uphill paths on a board.
- `Papers.arxiv_2509_19303.imo2022_p6_lemma`: Every `m × n` grid (`0 < m, 0 < n`) admits a
  non-adjacent marking whose unmarked complement induces a tree.
- `Papers.arxiv_2509_19303.imo2022_p6_lower_bound`: Every `n × n` Nordic square has at least
  `2 * n ^ 2 - 2 * n + 1` uphill paths.
- `Papers.arxiv_2509_19303.imo2022_p6_exists_eq`: Construction of an `n × n` Nordic square
  achieving `2 * n ^ 2 - 2 * n + 1` uphill paths.
- `Papers.arxiv_2509_19303.imo2022_p6`: Characterization of `2 * n ^ 2 - 2 * n + 1` as the
  minimum number of uphill paths in an `n × n` Nordic square.

## Source Correspondence

- `IMO2022toMathMag.tex` (lines 186–192): Problem 6 definitions (`GridAdj`, `IsNordicSquare`,
  `IsValley`, `IsUphillPath`, `uphillPathCount`).
- `IMO2022toMathMag.tex` (lines 198): Lower bound `2 * n ^ 2 - 2 * n + 1` via valleys and
  downhill extension from adjacent pairs (`imo2022_p6_lower_bound`).
- `IMO2022toMathMag.tex` (lines 202–269, Figure 2): Tree-complement independent marking of an
  `m × n` board (`imo2022_p6_lemma`).
- `IMO2022toMathMag.tex` (lines 271–273): Construction of an extremal Nordic square from a tree
  marking (`imo2022_p6_exists_eq`, `imo2022_p6`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2509_19303

/-! ### Grid Adjacency and Grid Graph -/

/-- Two cells `p` and `q` on an `m × n` grid are adjacent if they share an edge, i.e., their
Manhattan distance equals `1`. -/
@[expose] def GridAdj {m n : ℕ} (p q : Fin m × Fin n) : Prop :=
  Int.natAbs ((p.1 : ℤ) - q.1) + Int.natAbs ((p.2 : ℤ) - q.2) = 1

/-- Unfolding lemma for `GridAdj`. -/
theorem gridAdj_def {m n : ℕ} (p q : Fin m × Fin n) :
    GridAdj p q ↔ Int.natAbs ((p.1 : ℤ) - q.1) + Int.natAbs ((p.2 : ℤ) - q.2) = 1 :=
  Iff.rfl

/-- `GridAdj` is symmetric. -/
theorem gridAdj_symm {m n : ℕ} {p q : Fin m × Fin n} (h : GridAdj p q) : GridAdj q p := by
  simp only [GridAdj] at h ⊢
  omega

/-- `GridAdj` is irreflexive. -/
theorem gridAdj_irrefl {m n : ℕ} (p : Fin m × Fin n) : ¬ GridAdj p p := by
  simp [GridAdj]

/-- Adjacent grid cells are distinct. -/
theorem gridAdj_ne {m n : ℕ} {p q : Fin m × Fin n} (h : GridAdj p q) : p ≠ q := by
  rintro rfl
  exact gridAdj_irrefl p h

/-- Decidability of `GridAdj`. -/
instance instDecidableRelGridAdj (m n : ℕ) :
    DecidableRel (@GridAdj m n) := fun p q ↦
  inferInstanceAs (Decidable (Int.natAbs ((p.1 : ℤ) - q.1) + Int.natAbs ((p.2 : ℤ) - q.2) = 1))

private lemma gridAdj_iff_cases {m n : ℕ} (p q : Fin m × Fin n) :
    GridAdj p q ↔
      (p.1 = q.1 ∧ (p.2.1 + 1 = q.2.1 ∨ q.2.1 + 1 = p.2.1)) ∨
      (p.2 = q.2 ∧ (p.1.1 + 1 = q.1.1 ∨ q.1.1 + 1 = p.1.1)) := by
  simp only [GridAdj, Fin.ext_iff]
  omega

/-- The orthogonal grid graph on `Fin m × Fin n`. -/
@[expose] def gridGraph (m n : ℕ) : SimpleGraph (Fin m × Fin n) where
  Adj := GridAdj
  symm := ⟨fun _ _ h ↦ gridAdj_symm h⟩
  loopless := ⟨fun p h ↦ gridAdj_irrefl p h⟩

/-- Adjacency in `gridGraph m n` coincides with `GridAdj`. -/
@[simp, grind =]
theorem gridGraph_adj {m n : ℕ} (p q : Fin m × Fin n) :
    (gridGraph m n).Adj p q ↔ GridAdj p q :=
  Iff.rfl

/-! ### Parent-Pointer Tree Criterion -/

private theorem isTree_of_parent {V : Type*} [Finite V] (G : SimpleGraph V)
    (root : V) (parent : V → V) (depth : V → ℕ)
    (hroot : parent root = root)
    (hpar : ∀ v ≠ root, G.Adj v (parent v) ∧ depth (parent v) < depth v)
    (hadj : ∀ u v, G.Adj u v → v = parent u ∨ u = parent v) :
    G.IsTree := by
  have hreach : ∀ v : V, G.Reachable v root := by
    intro v
    induction h : depth v using Nat.strong_induction_on generalizing v with
    | ind d ih =>
      by_cases hv : v = root
      · subst hv
        exact SimpleGraph.Reachable.refl _
      · obtain ⟨hadj_v, hlt⟩ := hpar v hv
        exact hadj_v.reachable.trans (ih (depth (parent v)) (h ▸ hlt) (parent v) rfl)
  have hneV : Nonempty V := ⟨root⟩
  have hconn : G.Connected :=
    SimpleGraph.Connected.mk (fun u v ↦ (hreach u).trans (hreach v).symm)
  let f : {v : V // v ≠ root} → G.edgeSet := fun v ↦
    ⟨s(v.1, parent v.1), G.mem_edgeSet.mpr (hpar v.1 v.2).1⟩
  have hf : Function.Surjective f := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h u v =>
      rw [G.mem_edgeSet] at he
      rcases hadj u v he with rfl | rfl
      · have hu : u ≠ root := by
          rintro rfl
          rw [hroot] at he
          exact G.ne_of_adj he rfl
        exact ⟨⟨u, hu⟩, rfl⟩
      · have hv : v ≠ root := by
          rintro rfl
          rw [hroot] at he
          exact G.ne_of_adj he rfl
        exact ⟨⟨v, hv⟩, Subtype.ext Sym2.eq_swap⟩
  have hle : Nat.card G.edgeSet ≤ Nat.card {v : V // v ≠ root} :=
    Nat.card_le_card_of_surjective f hf
  classical
  let eOpt : Option {v : V // v ≠ root} ≃ V :=
    { toFun := fun o ↦ match o with | none => root | some v => v.1
      invFun := fun v ↦ if hv : v = root then none else some ⟨v, hv⟩
      left_inv := fun o ↦ by
        cases o with
        | none => simp
        | some v => simp [v.2]
      right_inv := fun v ↦ by
        by_cases hv : v = root <;> simp [hv] }
  have hcard_opt : Nat.card {v : V // v ≠ root} + 1 = Nat.card V := by
    rw [← Finite.card_option, Nat.card_congr eOpt]
  have hcard_ge : Nat.card V ≤ Nat.card G.edgeSet + 1 :=
    hconn.card_vert_le_card_edgeSet_add_one
  have hcard : Nat.card G.edgeSet + 1 = Nat.card V := by omega
  exact SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, hcard⟩

/-! ### Tree-Complement Marking of an `m × n` Grid -/

private def stripMarked (R c : ℕ) : Bool :=
  match R % 6 with
  | 0 | 2 => decide (c % 2 = 1)
  | 1 => false
  | 3 | 5 => decide (c % 2 = 0 ∧ 0 < c)
  | 4 => decide (c = 0)
  | _ => false

private lemma stripMarked_not_adj_horiz (R c : ℕ) :
    ¬ (stripMarked R c = true ∧ stripMarked R (c + 1) = true) := by
  have hR : R % 6 < 6 := Nat.mod_lt R (by omega)
  interval_cases h : R % 6 <;> simp [stripMarked, h] <;> omega

private lemma stripMarked_not_adj_vert (R c : ℕ) :
    ¬ (stripMarked R c = true ∧ stripMarked (R + 1) c = true) := by
  have hR : R % 6 < 6 := Nat.mod_lt R (by omega)
  interval_cases h : R % 6 <;> simp [stripMarked, Nat.add_mod, h] <;> omega

private lemma stripMarked_not_adj {R₁ c₁ R₂ c₂ : ℕ}
    (h : Int.natAbs ((R₁ : ℤ) - R₂) + Int.natAbs ((c₁ : ℤ) - c₂) = 1) :
    ¬ (stripMarked R₁ c₁ = true ∧ stripMarked R₂ c₂ = true) := by
  have hcases :
      (R₁ = R₂ ∧ (c₂ = c₁ + 1 ∨ c₁ = c₂ + 1)) ∨
      (c₁ = c₂ ∧ (R₂ = R₁ + 1 ∨ R₁ = R₂ + 1)) := by omega
  rcases hcases with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact stripMarked_not_adj_horiz R₁ c₁
  · exact fun ⟨h1, h2⟩ ↦ stripMarked_not_adj_horiz R₁ c₂ ⟨h2, h1⟩
  · exact stripMarked_not_adj_vert R₁ c₁
  · exact fun ⟨h1, h2⟩ ↦ stripMarked_not_adj_vert R₂ c₁ ⟨h2, h1⟩

private def rStart (m : ℕ) : ℕ :=
  let r := 6 * ((m + 5) / 6) - m
  if r = 2 ∨ r = 5 then r - 1 else r

private lemma rStart_props (m : ℕ) (hm : 1 ≤ m) :
    (rStart m % 6 = 0 ∨ rStart m % 6 = 1 ∨ rStart m % 6 = 3 ∨ rStart m % 6 = 4) ∧
    ((rStart m + m) % 6 = 0 ∨ (rStart m + m) % 6 = 5) := by
  have hr_lt : 6 * ((m + 5) / 6) - m < 6 := by omega
  have hm_le : m ≤ 6 * ((m + 5) / 6) := by omega
  have hq_pos : 1 ≤ (m + 5) / 6 := by omega
  dsimp only [rStart]
  set r := 6 * ((m + 5) / 6) - m
  interval_cases hr : r
  · refine ⟨Or.inl rfl, Or.inl ?_⟩
    have hEq : m = 6 * ((m + 5) / 6) := by omega
    simp only [Nat.reduceEqDiff, or_self, ↓reduceIte, zero_add]
    rw [hEq, Nat.mul_mod_right]
  · refine ⟨Or.inr (Or.inl rfl), Or.inl ?_⟩
    have hEq : 1 + m = 6 * ((m + 5) / 6) := by omega
    simp only [Nat.reduceEqDiff, or_self, ↓reduceIte]
    rw [hEq, Nat.mul_mod_right]
  · refine ⟨Or.inr (Or.inl rfl), Or.inr ?_⟩
    have hEq : 1 + m = 6 * ((m + 5) / 6 - 1) + 5 := by omega
    simp only [true_or, ↓reduceIte]
    rw [hEq, Nat.mul_add_mod]
  · refine ⟨Or.inr (Or.inr (Or.inl rfl)), Or.inl ?_⟩
    have hEq : 3 + m = 6 * ((m + 5) / 6) := by omega
    simp only [Nat.reduceEqDiff, or_self, ↓reduceIte]
    rw [hEq, Nat.mul_mod_right]
  · refine ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inl ?_⟩
    have hEq : 4 + m = 6 * ((m + 5) / 6) := by omega
    simp only [Nat.reduceEqDiff, or_self, ↓reduceIte]
    rw [hEq, Nat.mul_mod_right]
  · refine ⟨Or.inr (Or.inr (Or.inr rfl)), Or.inr ?_⟩
    have hEq : 4 + m = 6 * ((m + 5) / 6 - 1) + 5 := by omega
    simp only [or_true, ↓reduceIte]
    rw [hEq, Nat.mul_add_mod]

private def stripRoot (r0 : ℕ) : ℕ × ℕ :=
  if r0 % 6 = 4 then (r0, 1) else (r0, 0)

private def stripParent (r0 : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  if p = stripRoot r0 then p
  else
    let R := p.1
    let c := p.2
    match R % 6 with
    | 0 => if c = 0 then (R - 1, 0) else (R + 1, c)
    | 1 => if c = 0 then (R - 1, 0) else (R, c - 1)
    | 2 => (R - 1, c)
    | 3 => if c = 0 then (R - 1, 0) else if c = 1 then (R, 0) else (R + 1, c)
    | 4 => if c ≤ 1 then (R - 1, 1) else (R, c - 1)
    | 5 => if c = 0 then (R, 1) else (R - 1, c)
    | _ => p

private def stripDepth (p : ℕ × ℕ) : ℕ :=
  let R := p.1
  let c := p.2
  let q := R / 6
  match R % 6 with
  | 0 => if c = 0 then 8 * q else 8 * q + c + 2
  | 1 => 8 * q + c + 1
  | 2 => if c = 0 then 8 * q + 2 else 8 * q + c + 2
  | 3 => if c = 0 then 8 * q + 3 else if c = 1 then 8 * q + 4 else 8 * q + c + 5
  | 4 => 8 * q + c + 4
  | 5 => if c = 0 then 8 * q + 7 else if c = 1 then 8 * q + 6 else 8 * q + c + 5
  | _ => 0

private def InStrip (r0 m n : ℕ) (p : ℕ × ℕ) : Prop :=
  r0 ≤ p.1 ∧ p.1 < r0 + m ∧ p.2 < n ∧ stripMarked p.1 p.2 = false

private lemma div_sub_one_of_mod_eq_zero {R : ℕ} (hR : 0 < R) (hm : R % 6 = 0) :
    (R - 1) / 6 = R / 6 - 1 ∧ (R - 1) % 6 = 5 := by
  omega

private lemma div_sub_one_of_mod_pos {R : ℕ} (hm : 0 < R % 6) :
    (R - 1) / 6 = R / 6 ∧ (R - 1) % 6 = R % 6 - 1 := by
  omega

private lemma div_add_one_of_mod_lt {R : ℕ} (hm : R % 6 < 5) :
    (R + 1) / 6 = R / 6 ∧ (R + 1) % 6 = R % 6 + 1 := by
  omega

private lemma div_add_one_of_mod_eq_five {R : ℕ} (hm : R % 6 = 5) :
    (R + 1) / 6 = R / 6 + 1 ∧ (R + 1) % 6 = 0 := by
  omega

private lemma stripRoot_inStrip (r0 m n : ℕ) (hm : 1 ≤ m) (hn : 2 ≤ n)
    (hr0 : r0 % 6 = 0 ∨ r0 % 6 = 1 ∨ r0 % 6 = 3 ∨ r0 % 6 = 4) :
    InStrip r0 m n (stripRoot r0) := by
  rcases hr0 with h | h | h | h <;>
    simp [InStrip, stripRoot, stripMarked, h] <;> omega

private lemma stripParent_inStrip (r0 m n : ℕ) (hn : 2 ≤ n)
    (hr0 : r0 % 6 = 0 ∨ r0 % 6 = 1 ∨ r0 % 6 = 3 ∨ r0 % 6 = 4)
    (hrm : (r0 + m) % 6 = 0 ∨ (r0 + m) % 6 = 5)
    (p : ℕ × ℕ) (hp : InStrip r0 m n p) (hne : p ≠ stripRoot r0) :
    InStrip r0 m n (stripParent r0 p) := by
  rcases hp with ⟨h1, h2, h3, h4⟩
  rcases p with ⟨R, c⟩
  simp only at h1 h2 h3 h4
  have hmod : R % 6 < 6 := Nat.mod_lt R (by omega)
  interval_cases hm6 : R % 6
  · simp only [stripMarked, hm6, decide_eq_false_iff_not] at h4
    by_cases hc : c = 0
    · subst hc
      have hRr : r0 < R := by
        by_contra! hle
        have hEq : R = r0 := by omega
        subst hEq
        exact hne (by simp [stripRoot, hm6])
      obtain ⟨_, hm5⟩ := div_sub_one_of_mod_eq_zero (by omega) hm6
      simp [InStrip, stripParent, hne, hm6, stripMarked, hm5]
      omega
    · have hR1 : R + 1 < r0 + m := by
        by_contra! hge
        have hEq : R + 1 = r0 + m := by omega
        rw [← hEq] at hrm
        omega
      obtain ⟨_, hm1⟩ := div_add_one_of_mod_lt (by omega : R % 6 < 5)
      simp [InStrip, stripParent, hne, hm6, hc, stripMarked, hm1]
      omega
  · by_cases hc : c = 0
    · subst hc
      have hRr : r0 < R := by
        by_contra! hle
        have hEq : R = r0 := by omega
        subst hEq
        exact hne (by simp [stripRoot, hm6])
      obtain ⟨_, hm0⟩ := div_sub_one_of_mod_pos (by omega : 0 < R % 6)
      simp [InStrip, stripParent, hne, hm6, stripMarked, hm0]
      omega
    · simp [InStrip, stripParent, hne, hm6, hc, stripMarked]
      omega
  · have hRr : r0 < R := by
      by_contra! hle
      have hEq : R = r0 := by omega
      subst hEq
      omega
    obtain ⟨_, hm1⟩ := div_sub_one_of_mod_pos (by omega : 0 < R % 6)
    simp [InStrip, stripParent, hne, hm6, stripMarked, hm1]
    omega
  · simp only [stripMarked, hm6, decide_eq_false_iff_not] at h4
    by_cases hc0 : c = 0
    · subst hc0
      have hRr : r0 < R := by
        by_contra! hle
        have hEq : R = r0 := by omega
        subst hEq
        exact hne (by simp [stripRoot, hm6])
      obtain ⟨_, hm2⟩ := div_sub_one_of_mod_pos (by omega : 0 < R % 6)
      simp [InStrip, stripParent, hne, hm6, stripMarked, hm2]
      omega
    · by_cases hc1 : c = 1
      · subst hc1
        simp [InStrip, stripParent, hne, hm6, stripMarked]
        omega
      · have hR1 : R + 1 < r0 + m := by
          by_contra! hge
          have hEq : R + 1 = r0 + m := by omega
          rw [← hEq] at hrm
          omega
        obtain ⟨_, hm4⟩ := div_add_one_of_mod_lt (by omega : R % 6 < 5)
        simp [InStrip, stripParent, hne, hm6, hc0, hc1, stripMarked, hm4]
        omega
  · simp only [stripMarked, hm6, decide_eq_false_iff_not] at h4
    by_cases hc1 : c ≤ 1
    · have hcEq : c = 1 := by omega
      subst hcEq
      have hRr : r0 < R := by
        by_contra! hle
        have hEq : R = r0 := by omega
        subst hEq
        exact hne (by simp [stripRoot, hm6])
      obtain ⟨_, hm3⟩ := div_sub_one_of_mod_pos (by omega : 0 < R % 6)
      simp [InStrip, stripParent, hne, hm6, stripMarked, hm3]
      omega
    · simp [InStrip, stripParent, hne, hm6, hc1, stripMarked]
      omega
  · simp only [stripMarked, hm6, decide_eq_false_iff_not, not_and] at h4
    by_cases hc0 : c = 0
    · subst hc0
      simp [InStrip, stripParent, hne, hm6, stripMarked]
      omega
    · have hRr : r0 < R := by
        by_contra! hle
        have hEq : R = r0 := by omega
        subst hEq
        omega
      obtain ⟨_, hm4⟩ := div_sub_one_of_mod_pos (by omega : 0 < R % 6)
      simp [InStrip, stripParent, hne, hm6, hc0, stripMarked, hm4]
      omega

private lemma stripParent_adj_and_depth (r0 : ℕ)
    (hr0 : r0 % 6 = 0 ∨ r0 % 6 = 1 ∨ r0 % 6 = 3 ∨ r0 % 6 = 4)
    (p : ℕ × ℕ) (h1 : r0 ≤ p.1) (h4 : stripMarked p.1 p.2 = false) (hne : p ≠ stripRoot r0) :
    Int.natAbs ((p.1 : ℤ) - (stripParent r0 p).1) +
      Int.natAbs ((p.2 : ℤ) - (stripParent r0 p).2) = 1 ∧
    stripDepth (stripParent r0 p) < stripDepth p := by
  rcases p with ⟨R, c⟩
  simp only at h1 h4
  have hmod : R % 6 < 6 := Nat.mod_lt R (by omega)
  interval_cases hm6 : R % 6
  · simp only [stripMarked, hm6, decide_eq_false_iff_not] at h4
    by_cases hc : c = 0
    · subst hc
      have hRr : r0 < R := by
        by_contra! hle
        have hEq : R = r0 := by omega
        subst hEq
        exact hne (by simp [stripRoot, hm6])
      obtain ⟨hd, hm5⟩ := div_sub_one_of_mod_eq_zero (by omega) hm6
      have hq : 1 ≤ R / 6 := by omega
      simp [stripParent, stripDepth, hne, hm6, hd, hm5]
      omega
    · obtain ⟨hd, hm1⟩ := div_add_one_of_mod_lt (by omega : R % 6 < 5)
      simp [stripParent, stripDepth, hne, hm6, hc, hd, hm1]
  · by_cases hc : c = 0
    · subst hc
      have hRr : r0 < R := by
        by_contra! hle
        have hEq : R = r0 := by omega
        subst hEq
        exact hne (by simp [stripRoot, hm6])
      obtain ⟨hd, hm0⟩ := div_sub_one_of_mod_pos (by omega : 0 < R % 6)
      simp [stripParent, stripDepth, hne, hm6, hd, hm0]
      omega
    · simp [stripParent, stripDepth, hne, hm6, hc]
      omega
  · have hRr : r0 < R := by
      by_contra! hle
      have hEq : R = r0 := by omega
      subst hEq
      omega
    obtain ⟨hd, hm1⟩ := div_sub_one_of_mod_pos (by omega : 0 < R % 6)
    by_cases hc : c = 0
    · subst hc
      simp [stripParent, stripDepth, hne, hm6, hd, hm1]
      omega
    · simp [stripParent, stripDepth, hne, hm6, hc, hd, hm1]
      omega
  · simp only [stripMarked, hm6, decide_eq_false_iff_not] at h4
    by_cases hc0 : c = 0
    · subst hc0
      have hRr : r0 < R := by
        by_contra! hle
        have hEq : R = r0 := by omega
        subst hEq
        exact hne (by simp [stripRoot, hm6])
      obtain ⟨hd, hm2⟩ := div_sub_one_of_mod_pos (by omega : 0 < R % 6)
      simp [stripParent, stripDepth, hne, hm6, hd, hm2]
      omega
    · by_cases hc1 : c = 1
      · subst hc1
        simp [stripParent, stripDepth, hne, hm6]
      · obtain ⟨hd, hm4⟩ := div_add_one_of_mod_lt (by omega : R % 6 < 5)
        simp [stripParent, stripDepth, hne, hm6, hc0, hc1, hd, hm4]
  · simp only [stripMarked, hm6, decide_eq_false_iff_not] at h4
    by_cases hc1 : c ≤ 1
    · have hcEq : c = 1 := by omega
      subst hcEq
      have hRr : r0 < R := by
        by_contra! hle
        have hEq : R = r0 := by omega
        subst hEq
        exact hne (by simp [stripRoot, hm6])
      obtain ⟨hd, hm3⟩ := div_sub_one_of_mod_pos (by omega : 0 < R % 6)
      simp [stripParent, stripDepth, hne, hm6, hd, hm3]
      omega
    · simp [stripParent, stripDepth, hne, hm6, hc1]
      omega
  · simp only [stripMarked, hm6, decide_eq_false_iff_not] at h4
    by_cases hc0 : c = 0
    · subst hc0
      simp [stripParent, stripDepth, hne, hm6]
    · have hRr : r0 < R := by
        by_contra! hle
        have hEq : R = r0 := by omega
        subst hEq
        omega
      obtain ⟨hd, hm4⟩ := div_sub_one_of_mod_pos (by omega : 0 < R % 6)
      by_cases hc1 : c = 1
      · subst hc1
        simp [stripParent, stripDepth, hne, hm6, hd, hm4]
        omega
      · simp [stripParent, stripDepth, hne, hm6, hc0, hc1, hd, hm4]
        omega

private lemma ne_stripRoot_of {r0 R c : ℕ}
    (h1 : r0 % 6 = 4 → R ≠ r0 ∨ c ≠ 1)
    (h2 : r0 % 6 ≠ 4 → R ≠ r0 ∨ c ≠ 0) :
    (R, c) ≠ stripRoot r0 := by
  intro hEq
  rcases Prod.ext_iff.mp hEq with ⟨hR, hc⟩
  dsimp only [stripRoot] at hR hc
  split_ifs at hR hc with h4
  · exact (h1 h4).elim (fun a ↦ a hR) (fun b ↦ b hc)
  · exact (h2 h4).elim (fun a ↦ a hR) (fun b ↦ b hc)

private lemma stripAdj_parent_or_horiz (r0 R c : ℕ)
    (hr0 : r0 % 6 = 0 ∨ r0 % 6 = 1 ∨ r0 % 6 = 3 ∨ r0 % 6 = 4)
    (hp : stripMarked R c = false) (hq : stripMarked R (c + 1) = false) :
    (R, c + 1) = stripParent r0 (R, c) ∨ (R, c) = stripParent r0 (R, c + 1) := by
  have hmod : R % 6 < 6 := Nat.mod_lt R (by omega)
  interval_cases hm6 : R % 6
  · simp [stripMarked, hm6] at hp hq
    omega
  · right
    have hne : (R, c + 1) ≠ stripRoot r0 :=
      ne_stripRoot_of (fun _ ↦ Or.inl (by omega)) (fun _ ↦ Or.inr (by omega))
    simp [stripParent, hne, hm6]
  · simp [stripMarked, hm6] at hp hq
    omega
  · simp [stripMarked, hm6] at hp hq
    have hc : c = 0 := by omega
    subst hc
    right
    have hne : (R, 1) ≠ stripRoot r0 :=
      ne_stripRoot_of (fun _ ↦ Or.inl (by omega)) (fun _ ↦ Or.inr (by omega))
    simp [stripParent, hne, hm6]
  · simp [stripMarked, hm6] at hp hq
    have hc : 1 ≤ c := by omega
    right
    have hne : (R, c + 1) ≠ stripRoot r0 :=
      ne_stripRoot_of (fun _ ↦ Or.inr (by omega)) (fun _ ↦ Or.inr (by omega))
    have hnotle : ¬ (c + 1 ≤ 1) := by omega
    simp [stripParent, hne, hm6, hnotle]
  · simp [stripMarked, hm6] at hp hq
    have hc : c = 0 := by omega
    subst hc
    left
    have hne : (R, 0) ≠ stripRoot r0 :=
      ne_stripRoot_of (fun _ ↦ Or.inl (by omega)) (fun _ ↦ Or.inl (by omega))
    simp [stripParent, hne, hm6]

private lemma stripAdj_parent_or_vert (r0 R c : ℕ) (h1 : r0 ≤ R)
    (hp : stripMarked R c = false) (hq : stripMarked (R + 1) c = false) :
    (R + 1, c) = stripParent r0 (R, c) ∨ (R, c) = stripParent r0 (R + 1, c) := by
  have hmod : R % 6 < 6 := Nat.mod_lt R (by omega)
  interval_cases hm6 : R % 6
  · obtain ⟨_, hm1⟩ := div_add_one_of_mod_lt (by omega : R % 6 < 5)
    rw [hm6] at hm1
    have hp' : c % 2 ≠ 1 := by simpa [stripMarked, hm6] using hp
    by_cases hc : c = 0
    · subst hc
      right
      have hne : (R + 1, 0) ≠ stripRoot r0 :=
        ne_stripRoot_of (fun _ ↦ Or.inl (by omega)) (fun _ ↦ Or.inl (by omega))
      simp [stripParent, hne, hm1]
    · left
      have hne : (R, c) ≠ stripRoot r0 :=
        ne_stripRoot_of (fun _ ↦ Or.inl (by omega)) (fun _ ↦ Or.inr hc)
      simp [stripParent, hne, hm6, hc]
  · obtain ⟨_, hm2⟩ := div_add_one_of_mod_lt (by omega : R % 6 < 5)
    rw [hm6] at hm2
    right
    have hne : (R + 1, c) ≠ stripRoot r0 :=
      ne_stripRoot_of (fun _ ↦ Or.inl (by omega)) (fun _ ↦ Or.inl (by omega))
    simp [stripParent, hne, hm2]
  · obtain ⟨_, hm3⟩ := div_add_one_of_mod_lt (by omega : R % 6 < 5)
    rw [hm6] at hm3
    have hp' : c % 2 ≠ 1 := by simpa [stripMarked, hm6] using hp
    have hq' : ¬ (c % 2 = 0 ∧ 0 < c) := by simpa [stripMarked, hm3] using hq
    have hc : c = 0 := by omega
    subst hc
    right
    have hne : (R + 1, 0) ≠ stripRoot r0 :=
      ne_stripRoot_of (fun _ ↦ Or.inl (by omega)) (fun _ ↦ Or.inl (by omega))
    simp [stripParent, hne, hm3]
  · obtain ⟨_, hm4⟩ := div_add_one_of_mod_lt (by omega : R % 6 < 5)
    rw [hm6] at hm4
    have hp' : ¬ (c % 2 = 0 ∧ 0 < c) := by simpa [stripMarked, hm6] using hp
    have hq' : c ≠ 0 := by simpa [stripMarked, hm4] using hq
    by_cases hc1 : c = 1
    · subst hc1
      right
      have hne : (R + 1, 1) ≠ stripRoot r0 :=
        ne_stripRoot_of (fun _ ↦ Or.inl (by omega)) (fun _ ↦ Or.inl (by omega))
      simp [stripParent, hne, hm4]
    · left
      have hne : (R, c) ≠ stripRoot r0 :=
        ne_stripRoot_of (fun _ ↦ Or.inr hc1) (fun _ ↦ Or.inr hq')
      simp [stripParent, hne, hm6, hq', hc1]
  · obtain ⟨_, hm5⟩ := div_add_one_of_mod_lt (by omega : R % 6 < 5)
    rw [hm6] at hm5
    have hc : c ≠ 0 := by simpa [stripMarked, hm6] using hp
    right
    have hne : (R + 1, c) ≠ stripRoot r0 :=
      ne_stripRoot_of (fun _ ↦ Or.inl (by omega)) (fun _ ↦ Or.inl (by omega))
    simp [stripParent, hne, hm5, hc]
  · obtain ⟨_, hm0⟩ := div_add_one_of_mod_eq_five hm6
    have hp' : ¬ (c % 2 = 0 ∧ 0 < c) := by simpa [stripMarked, hm6] using hp
    have hq' : c % 2 ≠ 1 := by simpa [stripMarked, hm0] using hq
    have hc : c = 0 := by omega
    subst hc
    right
    have hne : (R + 1, 0) ≠ stripRoot r0 :=
      ne_stripRoot_of (fun _ ↦ Or.inl (by omega)) (fun _ ↦ Or.inl (by omega))
    simp [stripParent, hne, hm0]

private lemma stripAdj_parent_or (r0 : ℕ)
    (hr0 : r0 % 6 = 0 ∨ r0 % 6 = 1 ∨ r0 % 6 = 3 ∨ r0 % 6 = 4) (p q : ℕ × ℕ)
    (hp1 : r0 ≤ p.1) (hq1 : r0 ≤ q.1)
    (hp : stripMarked p.1 p.2 = false) (hq : stripMarked q.1 q.2 = false)
    (hadj : Int.natAbs ((p.1 : ℤ) - q.1) + Int.natAbs ((p.2 : ℤ) - q.2) = 1) :
    q = stripParent r0 p ∨ p = stripParent r0 q := by
  rcases p with ⟨R₁, c₁⟩
  rcases q with ⟨R₂, c₂⟩
  simp only at hp1 hq1 hp hq hadj
  have hcases :
      (R₁ = R₂ ∧ (c₂ = c₁ + 1 ∨ c₁ = c₂ + 1)) ∨
      (c₁ = c₂ ∧ (R₂ = R₁ + 1 ∨ R₁ = R₂ + 1)) := by omega
  rcases hcases with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · exact stripAdj_parent_or_horiz r0 R₁ c₁ hr0 hp hq
  · exact (stripAdj_parent_or_horiz r0 R₁ c₂ hr0 hq hp).symm
  · exact stripAdj_parent_or_vert r0 R₁ c₁ hp1 hp hq
  · exact (stripAdj_parent_or_vert r0 R₂ c₁ hq1 hq hp).symm

private lemma lemma_n_eq_one (m : ℕ) (hm : 0 < m) :
    ∃ marked : Finset (Fin m × Fin 1),
      (∀ p ∈ marked, ∀ q ∈ marked, ¬ GridAdj p q) ∧
      ((gridGraph m 1).induce { p : Fin m × Fin 1 | p ∉ marked }).IsTree := by
  refine ⟨∅, by simp, ?_⟩
  let V1 := { p : Fin m × Fin 1 | p ∉ (∅ : Finset (Fin m × Fin 1)) }
  let G1 := (gridGraph m 1).induce V1
  let root : V1 := ⟨(⟨0, hm⟩, ⟨0, Nat.zero_lt_one⟩), by simp [V1]⟩
  let parent : V1 → V1 := fun v ↦
    if h : v.1.1.1 = 0 then root
    else ⟨(⟨v.1.1.1 - 1, by omega⟩, v.1.2), by simp [V1]⟩
  let depth : V1 → ℕ := fun v ↦ v.1.1.1
  refine isTree_of_parent G1 root parent depth (dite_eq_left rfl) ?_ ?_
  · intro v hv
    have hv0 : v.1.1.1 ≠ 0 := by
      intro h0
      apply hv
      exact Subtype.ext (Prod.ext (Fin.ext h0) (Subsingleton.elim _ _))
    simp only [parent, dite_eq_right hv0, G1, SimpleGraph.induce_adj, gridGraph_adj, GridAdj,
      depth]
    refine ⟨?_, by omega⟩
    have h2 : (v.1.2 : ℤ) = 0 := by omega
    rw [h2]
    simp only [sub_self, Int.natAbs_zero, add_zero]
    omega
  · intro u v huv
    simp only [G1, SimpleGraph.induce_adj, gridGraph_adj, gridAdj_iff_cases] at huv
    rcases huv with ⟨_, h | h⟩ | ⟨_, h | h⟩
    · omega
    · omega
    · right
      have hv0 : v.1.1.1 ≠ 0 := by omega
      have hsub : u.1.1.1 = v.1.1.1 - 1 := by omega
      exact Subtype.ext (Prod.ext (Fin.ext (by simp [parent, hv0, hsub])) (Subsingleton.elim _ _))
    · left
      have hu0 : u.1.1.1 ≠ 0 := by omega
      have hsub : v.1.1.1 = u.1.1.1 - 1 := by omega
      exact Subtype.ext (Prod.ext (Fin.ext (by simp [parent, hu0, hsub])) (Subsingleton.elim _ _))

private lemma lemma_n_ge_two_aux (r0 m n : ℕ) (hm : 0 < m) (hn : 2 ≤ n)
    (hr0 : r0 % 6 = 0 ∨ r0 % 6 = 1 ∨ r0 % 6 = 3 ∨ r0 % 6 = 4)
    (hrm : (r0 + m) % 6 = 0 ∨ (r0 + m) % 6 = 5) :
    ∃ marked : Finset (Fin m × Fin n),
      (∀ p ∈ marked, ∀ q ∈ marked, ¬ GridAdj p q) ∧
      ((gridGraph m n).induce { p : Fin m × Fin n | p ∉ marked }).IsTree := by
  let marked : Finset (Fin m × Fin n) :=
    Finset.univ.filter (fun p ↦ stripMarked (r0 + p.1.1) p.2.1 = true)
  refine ⟨marked, ?_, ?_⟩
  · intro p hp q hq hadj
    simp only [marked, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    rw [gridAdj_def] at hadj
    have hadj' : Int.natAbs (((r0 + p.1.1 : ℕ) : ℤ) - (r0 + q.1.1 : ℕ)) +
        Int.natAbs ((p.2.1 : ℤ) - q.2.1) = 1 := by omega
    exact stripMarked_not_adj hadj' ⟨hp, hq⟩
  · let V := { p : Fin m × Fin n | p ∉ marked }
    let G := (gridGraph m n).induce V
    let toS : V → ℕ × ℕ := fun v ↦ (r0 + v.1.1.1, v.1.2.1)
    have hIn : ∀ v : V, InStrip r0 m n (toS v) := by
      intro v
      have hv := v.2
      simp only [V, Set.mem_ofPred_eq, marked, Finset.mem_filter, Finset.mem_univ,
        true_and, Bool.not_eq_true] at hv
      exact ⟨Nat.le_add_right r0 _, Nat.add_lt_add_left v.1.1.2 r0, v.1.2.2, hv⟩
    have htoS_inj : Function.Injective toS := by
      intro u v h
      rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
      dsimp only [toS] at h1 h2
      exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext h2))
    have hrootIn : InStrip r0 m n (stripRoot r0) := stripRoot_inStrip r0 m n hm hn hr0
    let ofS : ∀ s : ℕ × ℕ, InStrip r0 m n s → V := fun s hs ↦
      ⟨(⟨s.1 - r0, Nat.sub_lt_left_of_lt_add hs.1 hs.2.1⟩, ⟨s.2, hs.2.2.1⟩), by
        simp only [V, Set.mem_ofPred_eq, marked, Finset.mem_filter, Finset.mem_univ,
          true_and, Bool.not_eq_true]
        rw [Nat.add_sub_cancel' hs.1]
        exact hs.2.2.2⟩
    have htoS_ofS : ∀ (s : ℕ × ℕ) (hs : InStrip r0 m n s), toS (ofS s hs) = s := by
      intro s hs
      ext <;> simp [toS, ofS, Nat.add_sub_cancel' hs.1]
    let root : V := ofS (stripRoot r0) hrootIn
    let parent : V → V := fun v ↦
      if hv : v = root then root
      else
        have hneS : toS v ≠ stripRoot r0 := by
          intro hEq
          apply hv
          apply htoS_inj
          rw [hEq, htoS_ofS (stripRoot r0) hrootIn]
        ofS (stripParent r0 (toS v)) (stripParent_inStrip r0 m n hn hr0 hrm (toS v) (hIn v) hneS)
    let depth : V → ℕ := fun v ↦ stripDepth (toS v)
    refine isTree_of_parent G root parent depth (dite_eq_left rfl) ?_ ?_
    · intro v hv
      have hneS : toS v ≠ stripRoot r0 := by
        intro hEq
        apply hv
        apply htoS_inj
        rw [hEq, htoS_ofS (stripRoot r0) hrootIn]
      have hpar_eq : toS (parent v) = stripParent r0 (toS v) := by
        simp only [parent, dite_eq_right hv, htoS_ofS]
      have hpar1 : r0 + (parent v).1.1.1 = (stripParent r0 (toS v)).1 := congrArg Prod.fst hpar_eq
      have hpar2 : (parent v).1.2.1 = (stripParent r0 (toS v)).2 := congrArg Prod.snd hpar_eq
      obtain ⟨hadjS, hltS⟩ :=
        stripParent_adj_and_depth r0 hr0 (toS v) (hIn v).1 (hIn v).2.2.2 hneS
      refine ⟨?_, ?_⟩
      · simp only [G, SimpleGraph.induce_adj, gridGraph_adj, gridAdj_def]
        dsimp only [toS] at hadjS
        rw [← hpar1, ← hpar2] at hadjS
        omega
      · simp only [depth, hpar_eq]
        exact hltS
    · intro u v huv
      simp only [G, SimpleGraph.induce_adj, gridGraph_adj, gridAdj_def] at huv
      have hadjS : Int.natAbs (((toS u).1 : ℤ) - (toS v).1) +
          Int.natAbs (((toS u).2 : ℤ) - (toS v).2) = 1 := by
        simp only [toS]
        omega
      rcases stripAdj_parent_or r0 hr0 (toS u) (toS v)
          (hIn u).1 (hIn v).1 (hIn u).2.2.2 (hIn v).2.2.2 hadjS with h | h
      · left
        have hu : u ≠ root := by
          rintro rfl
          rw [htoS_ofS (stripRoot r0) hrootIn] at h
          simp only [stripParent, ↓reduceIte] at h
          rw [htoS_ofS (stripRoot r0) hrootIn, ← h] at hadjS
          simp at hadjS
        apply htoS_inj
        simp only [parent, dite_eq_right hu, htoS_ofS, h]
      · right
        have hv : v ≠ root := by
          rintro rfl
          rw [htoS_ofS (stripRoot r0) hrootIn] at h
          simp only [stripParent, ↓reduceIte] at h
          rw [htoS_ofS (stripRoot r0) hrootIn, ← h] at hadjS
          simp at hadjS
        apply htoS_inj
        simp only [parent, dite_eq_right hv, htoS_ofS, h]

/-- For any positive integers `m` and `n`, there exists a subset `marked` of cells on an `m × n`
grid such that no two marked cells are adjacent and the induced graph on the unmarked cells is a
tree. -/
theorem imo2022_p6_lemma (m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    ∃ marked : Finset (Fin m × Fin n),
      (∀ p ∈ marked, ∀ q ∈ marked, ¬ GridAdj p q) ∧
      ((gridGraph m n).induce { p : Fin m × Fin n | p ∉ marked }).IsTree := by
  by_cases hn1 : n = 1
  · subst hn1
    exact lemma_n_eq_one m hm
  · obtain ⟨hr0, hrm⟩ := rStart_props m hm
    exact lemma_n_ge_two_aux (rStart m) m n hm (by omega) hr0 hrm

/-! ### Nordic Squares, Valleys, and Uphill Paths -/

/-- A board `board : Fin n × Fin n → ℕ` is a Nordic square if its values biject onto
`{1, 2, ..., n ^ 2}`. -/
@[expose] def IsNordicSquare (n : ℕ) (board : Fin n × Fin n → ℕ) : Prop :=
  Finset.image board Finset.univ = Finset.Icc 1 (n ^ 2)

/-- Unfolding lemma for `IsNordicSquare`. -/
theorem isNordicSquare_def (n : ℕ) (board : Fin n × Fin n → ℕ) :
    IsNordicSquare n board ↔ Finset.image board Finset.univ = Finset.Icc 1 (n ^ 2) :=
  Iff.rfl

/-- A cell `p` is a valley on `board` if every adjacent cell has a strictly larger value. -/
@[expose] def IsValley {n : ℕ} (board : Fin n × Fin n → ℕ) (p : Fin n × Fin n) : Prop :=
  ∀ q, GridAdj p q → board p < board q

/-- Unfolding lemma for `IsValley`. -/
theorem isValley_def {n : ℕ} (board : Fin n × Fin n → ℕ) (p : Fin n × Fin n) :
    IsValley board p ↔ ∀ q, GridAdj p q → board p < board q :=
  Iff.rfl

/-- A list of cells `l` is an uphill path on `board` if it is nonempty, begins at a valley,
and steps along adjacent cells with strictly increasing board values. -/
@[expose] def IsUphillPath {n : ℕ} (board : Fin n × Fin n → ℕ)
    (l : List (Fin n × Fin n)) : Prop :=
  ∃ h : l ≠ [], IsValley board (l.head h) ∧ l.IsChain GridAdj ∧
    l.IsChain (fun p q ↦ board p < board q)

/-- Unfolding lemma for `IsUphillPath`. -/
theorem isUphillPath_def {n : ℕ} (board : Fin n × Fin n → ℕ) (l : List (Fin n × Fin n)) :
    IsUphillPath board l ↔
      ∃ h : l ≠ [], IsValley board (l.head h) ∧ l.IsChain GridAdj ∧
        l.IsChain (fun p q ↦ board p < board q) :=
  Iff.rfl

/-- The total number of uphill paths on `board`. -/
@[expose] noncomputable def uphillPathCount (n : ℕ) (board : Fin n × Fin n → ℕ) : ℕ :=
  Nat.card { l : List (Fin n × Fin n) // IsUphillPath board l }

/-- Unfolding lemma for `uphillPathCount`. -/
theorem uphillPathCount_def (n : ℕ) (board : Fin n × Fin n → ℕ) :
    uphillPathCount n board = Nat.card { l : List (Fin n × Fin n) // IsUphillPath board l } :=
  rfl

private lemma nordic_mem_Icc {n : ℕ} {board : Fin n × Fin n → ℕ}
    (hb : IsNordicSquare n board) (p : Fin n × Fin n) :
    board p ∈ Finset.Icc 1 (n ^ 2) := by
  rw [← hb]
  exact Finset.mem_image_of_mem board (Finset.mem_univ p)

private lemma nordic_pos {n : ℕ} {board : Fin n × Fin n → ℕ}
    (hb : IsNordicSquare n board) (p : Fin n × Fin n) : 1 ≤ board p :=
  (Finset.mem_Icc.mp (nordic_mem_Icc hb p)).1

private lemma nordic_injective {n : ℕ} {board : Fin n × Fin n → ℕ}
    (hb : IsNordicSquare n board) : Function.Injective board := by
  have hcard :
      (Finset.image board Finset.univ).card = (Finset.univ : Finset (Fin n × Fin n)).card := by
    rw [hb, Nat.card_Icc, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
    simp [sq]
  have hinj := Finset.injOn_of_card_image_eq hcard
  exact fun p q h ↦ hinj (Finset.mem_univ p) (Finset.mem_univ q) h

private lemma nordic_exists_eq_one {n : ℕ} (hn : 0 < n) {board : Fin n × Fin n → ℕ}
    (hb : IsNordicSquare n board) : ∃ p₀ : Fin n × Fin n, board p₀ = 1 := by
  have h1 : 1 ∈ Finset.Icc 1 (n ^ 2) := Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_pow 2 n hn⟩
  rw [← hb, Finset.mem_image] at h1
  obtain ⟨p₀, _, hp₀⟩ := h1
  exact ⟨p₀, hp₀⟩

private lemma isValley_of_eq_one {n : ℕ} {board : Fin n × Fin n → ℕ}
    (hb : IsNordicSquare n board) {p₀ : Fin n × Fin n} (hp₀ : board p₀ = 1) :
    IsValley board p₀ := by
  intro q hadj
  have hne : board q ≠ board p₀ := (nordic_injective hb).ne (gridAdj_ne hadj).symm
  have hge : 1 ≤ board q := nordic_pos hb q
  omega

private lemma isUphillPath_nodup {n : ℕ} {board : Fin n × Fin n → ℕ}
    {l : List (Fin n × Fin n)} (hl : IsUphillPath board l) : l.Nodup := by
  obtain ⟨_, _, _, hlt⟩ := hl
  have htrans : IsTrans (Fin n × Fin n) (fun p q ↦ board p < board q) :=
    ⟨fun _ _ _ h1 h2 ↦ Nat.lt_trans h1 h2⟩
  have hpair : l.Pairwise (fun p q ↦ board p < board q) :=
    List.isChain_iff_pairwise.mp hlt
  exact hpair.imp (fun {a b} h hab ↦ by subst hab; exact Nat.lt_irrefl _ h)

private lemma finite_uphillPath (n : ℕ) (board : Fin n × Fin n → ℕ) :
    Finite { l : List (Fin n × Fin n) // IsUphillPath board l } := by
  let enc : { l : List (Fin n × Fin n) // IsUphillPath board l } →
      { k : ℕ // k ≤ n ^ 2 } × (Fin (n ^ 2) → Option (Fin n × Fin n)) :=
    fun ⟨l, hl⟩ ↦
      have hlen : l.length ≤ n ^ 2 := by
        simpa [Fintype.card_prod, Fintype.card_fin, sq] using
          (isUphillPath_nodup hl).length_le_card
      (⟨l.length, hlen⟩, fun i ↦ l[i.1]?)
  refine Finite.of_injective enc ?_
  rintro ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ hEq
  have hlen : l₁.length = l₂.length := congrArg (fun x ↦ x.1.1) hEq
  have hget : ∀ i : Fin (n ^ 2), l₁[i.1]? = l₂[i.1]? :=
    fun i ↦ congrArg (fun x ↦ x.2 i) hEq
  ext1
  refine List.ext_getElem? fun i ↦ ?_
  by_cases hi : i < l₁.length
  · have hlen1 : l₁.length ≤ n ^ 2 := by
      simpa [Fintype.card_prod, Fintype.card_fin, sq] using
        (isUphillPath_nodup hl₁).length_le_card
    exact hget ⟨i, hi.trans_le hlen1⟩
  · have hi1 : l₁.length ≤ i := Nat.le_of_not_lt hi
    have hi2 : l₂.length ≤ i := hlen ▸ hi1
    rw [List.getElem?_eq_none hi1, List.getElem?_eq_none hi2]

private lemma isUphillPath_append_singleton {n : ℕ} {board : Fin n × Fin n → ℕ}
    {l : List (Fin n × Fin n)} (hl : l ≠ []) (hup : IsUphillPath board l)
    {v : Fin n × Fin n} (hadj : GridAdj (l.getLast hl) v)
    (hlt : board (l.getLast hl) < board v) :
    IsUphillPath board (l ++ [v]) := by
  obtain ⟨hl', hval, hcadj, hclt⟩ := hup
  refine ⟨by simp, ?_, ?_, ?_⟩
  · rw [List.head_append_of_ne_nil hl']
    exact hval
  · refine hcadj.append (List.IsChain.singleton v) fun x hx y hy ↦ ?_
    rw [List.getLast?_eq_some_getLast hl', Option.mem_some_iff] at hx
    rw [List.head?_cons, Option.mem_some_iff] at hy
    subst hx hy
    exact hadj
  · refine hclt.append (List.IsChain.singleton v) fun x hx y hy ↦ ?_
    rw [List.getLast?_eq_some_getLast hl', Option.mem_some_iff] at hx
    rw [List.head?_cons, Option.mem_some_iff] at hy
    subst hx hy
    exact hlt

private lemma exists_uphillPath_getLast {n : ℕ} {board : Fin n × Fin n → ℕ}
    (hb : IsNordicSquare n board) (u : Fin n × Fin n) :
    ∃ (l : List (Fin n × Fin n)) (hl : l ≠ []),
      IsUphillPath board l ∧ l.getLast hl = u := by
  induction hk : board u using Nat.strong_induction_on generalizing u with
  | ind k ih =>
    by_cases hv : IsValley board u
    · exact ⟨[u], by simp, ⟨by simp, hv, List.IsChain.singleton u, List.IsChain.singleton u⟩, rfl⟩
    · simp only [IsValley, not_forall, not_lt] at hv
      obtain ⟨w, hadj, hle⟩ := hv
      have hne : board w ≠ board u := (nordic_injective hb).ne (gridAdj_ne hadj).symm
      have hlt : board w < board u := lt_of_le_of_ne hle hne
      obtain ⟨l', hl', hup', hlast'⟩ := ih (board w) (hk ▸ hlt) w rfl
      refine ⟨l' ++ [u], by simp, ?_, by simp⟩
      exact isUphillPath_append_singleton hl' hup'
        (hlast' ▸ gridAdj_symm hadj) (hlast' ▸ hlt)

/-! ### Counting Grid Edges and Lower Bound -/

private lemma card_edgeSet_gridGraph (n : ℕ) (hn : 0 < n) :
    Nat.card (gridGraph n n).edgeSet = 2 * n * (n - 1) := by
  let f : (Fin n × Fin (n - 1)) ⊕ (Fin (n - 1) × Fin n) → (gridGraph n n).edgeSet :=
    fun x ↦ match x with
    | Sum.inl (i, j) =>
      ⟨s((i, ⟨j.1, by omega⟩), (i, ⟨j.1 + 1, by omega⟩)), by
        rw [SimpleGraph.mem_edgeSet, gridGraph_adj, GridAdj]
        dsimp only
        omega⟩
    | Sum.inr (i, j) =>
      ⟨s((⟨i.1, by omega⟩, j), (⟨i.1 + 1, by omega⟩, j)), by
        rw [SimpleGraph.mem_edgeSet, gridGraph_adj, GridAdj]
        dsimp only
        omega⟩
  have hinj : Function.Injective f := by
    rintro (⟨i₁, j₁⟩ | ⟨i₁, j₁⟩) (⟨i₂, j₂⟩ | ⟨i₂, j₂⟩) h
    · have h1 := congrArg Subtype.val h
      simp only [f, Sym2.eq_iff, Prod.mk.injEq, Fin.ext_iff] at h1
      rcases h1 with ⟨⟨hi, hj⟩, _⟩ | ⟨⟨_, hj1⟩, ⟨_, hj2⟩⟩
      · exact congrArg Sum.inl (Prod.ext (Fin.ext hi) (Fin.ext hj))
      · omega
    · have h1 := congrArg Subtype.val h
      simp only [f, Sym2.eq_iff, Prod.mk.injEq, Fin.ext_iff] at h1
      rcases h1 with ⟨⟨hi1, _⟩, ⟨hi2, _⟩⟩ | ⟨⟨hi1, _⟩, ⟨hi2, _⟩⟩ <;> omega
    · have h1 := congrArg Subtype.val h
      simp only [f, Sym2.eq_iff, Prod.mk.injEq, Fin.ext_iff] at h1
      rcases h1 with ⟨⟨hi1, _⟩, ⟨hi2, _⟩⟩ | ⟨⟨hi1, _⟩, ⟨hi2, _⟩⟩ <;> omega
    · have h1 := congrArg Subtype.val h
      simp only [f, Sym2.eq_iff, Prod.mk.injEq, Fin.ext_iff] at h1
      rcases h1 with ⟨⟨hi, hj⟩, _⟩ | ⟨⟨hi1, _⟩, ⟨hi2, _⟩⟩
      · exact congrArg Sum.inr (Prod.ext (Fin.ext hi) (Fin.ext hj))
      · omega
  have hsurj : Function.Surjective f := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h p q =>
      rw [SimpleGraph.mem_edgeSet, gridGraph_adj, gridAdj_iff_cases] at he
      rcases he with ⟨hi, hj | hj⟩ | ⟨hj, hi | hi⟩
      · refine ⟨Sum.inl (p.1, ⟨p.2.1, by omega⟩), Subtype.ext ?_⟩
        simp only [f]
        have hp1 : (p.1, (⟨p.2.1, by omega⟩ : Fin n)) = p := Prod.ext rfl (Fin.ext rfl)
        have hq1 : (p.1, (⟨p.2.1 + 1, by omega⟩ : Fin n)) = q := Prod.ext hi (Fin.ext hj)
        rw [hp1, hq1]
      · refine ⟨Sum.inl (q.1, ⟨q.2.1, by omega⟩), Subtype.ext ?_⟩
        simp only [f]
        have hq1 : (q.1, (⟨q.2.1, by omega⟩ : Fin n)) = q := Prod.ext rfl (Fin.ext rfl)
        have hp1 : (q.1, (⟨q.2.1 + 1, by omega⟩ : Fin n)) = p := Prod.ext hi.symm (Fin.ext hj)
        rw [hq1, hp1, Sym2.eq_swap]
      · refine ⟨Sum.inr (⟨p.1.1, by omega⟩, p.2), Subtype.ext ?_⟩
        simp only [f]
        have hp1 : ((⟨p.1.1, by omega⟩ : Fin n), p.2) = p := Prod.ext (Fin.ext rfl) rfl
        have hq1 : ((⟨p.1.1 + 1, by omega⟩ : Fin n), p.2) = q := Prod.ext (Fin.ext hi) hj
        rw [hp1, hq1]
      · refine ⟨Sum.inr (⟨q.1.1, by omega⟩, q.2), Subtype.ext ?_⟩
        simp only [f]
        have hq1 : ((⟨q.1.1, by omega⟩ : Fin n), q.2) = q := Prod.ext (Fin.ext rfl) rfl
        have hp1 : ((⟨q.1.1 + 1, by omega⟩ : Fin n), q.2) = p := Prod.ext (Fin.ext hi) hj.symm
        rw [hq1, hp1, Sym2.eq_swap]
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩), Nat.card_sum, Nat.card_prod,
    Nat.card_prod, Nat.card_fin, Nat.card_fin]
  ring

private lemma exists_oriented_of_edge {n : ℕ} (board : Fin n × Fin n → ℕ)
    (hb : IsNordicSquare n board) (e : (gridGraph n n).edgeSet) :
    ∃ uv : (Fin n × Fin n) × (Fin n × Fin n),
      s(uv.1, uv.2) = e.1 ∧ GridAdj uv.1 uv.2 ∧ board uv.1 < board uv.2 := by
  rcases e with ⟨e, he⟩
  induction e using Sym2.ind with
  | h p q =>
    rw [SimpleGraph.mem_edgeSet, gridGraph_adj] at he
    have hne : board p ≠ board q := (nordic_injective hb).ne (gridAdj_ne he)
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨(p, q), rfl, he, h⟩
    · exact ⟨(q, p), Sym2.eq_swap, gridAdj_symm he, h⟩

private lemma oriented_unique_of_sym2 {n : ℕ} {board : Fin n × Fin n → ℕ}
    {u₁ v₁ u₂ v₂ : Fin n × Fin n} (hs : s(u₁, v₁) = s(u₂, v₂))
    (h₁ : board u₁ < board v₁) (h₂ : board u₂ < board v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  rw [Sym2.eq_iff] at hs
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩
  · omega

private noncomputable def orientEdge {n : ℕ} (board : Fin n × Fin n → ℕ)
    (hb : IsNordicSquare n board) (e : (gridGraph n n).edgeSet) :
    (Fin n × Fin n) × (Fin n × Fin n) :=
  Classical.choose (exists_oriented_of_edge board hb e)

private lemma orientEdge_spec {n : ℕ} (board : Fin n × Fin n → ℕ)
    (hb : IsNordicSquare n board) (e : (gridGraph n n).edgeSet) :
    s((orientEdge board hb e).1, (orientEdge board hb e).2) = e.1 ∧
      GridAdj (orientEdge board hb e).1 (orientEdge board hb e).2 ∧
      board (orientEdge board hb e).1 < board (orientEdge board hb e).2 :=
  Classical.choose_spec (exists_oriented_of_edge board hb e)

private noncomputable def uphillPathMap {n : ℕ} (board : Fin n × Fin n → ℕ)
    (hb : IsNordicSquare n board) (p₀ : Fin n × Fin n) (hp₀ : board p₀ = 1) :
    Option (gridGraph n n).edgeSet → { l : List (Fin n × Fin n) // IsUphillPath board l }
  | none => ⟨[p₀], ⟨by simp, isValley_of_eq_one hb hp₀,
      List.IsChain.singleton p₀, List.IsChain.singleton p₀⟩⟩
  | some e =>
    let hspec := orientEdge_spec board hb e
    let hex := exists_uphillPath_getLast hb (orientEdge board hb e).1
    let l' := Classical.choose hex
    let hl' := Classical.choose (Classical.choose_spec hex)
    let hup' := (Classical.choose_spec (Classical.choose_spec hex)).1
    let hlast' := (Classical.choose_spec (Classical.choose_spec hex)).2
    ⟨l' ++ [(orientEdge board hb e).2], isUphillPath_append_singleton hl' hup'
      (by rw [hlast']; exact hspec.2.1) (by rw [hlast']; exact hspec.2.2)⟩

private lemma uphillPathMap_injective {n : ℕ} (board : Fin n × Fin n → ℕ)
    (hb : IsNordicSquare n board) (p₀ : Fin n × Fin n) (hp₀ : board p₀ = 1) :
    Function.Injective (uphillPathMap board hb p₀ hp₀) := by
  rintro (e₁ | e₁) (e₂ | e₂) h
  · rfl
  · exfalso
    have hlen := congrArg (fun x ↦ x.1.length) h
    have hl' : Classical.choose (exists_uphillPath_getLast hb (orientEdge board hb e₂).1) ≠ [] :=
      Classical.choose (Classical.choose_spec
        (exists_uphillPath_getLast hb (orientEdge board hb e₂).1))
    exact hl' (by simpa [uphillPathMap] using hlen.symm)
  · exfalso
    have hlen := congrArg (fun x ↦ x.1.length) h
    have hl' : Classical.choose (exists_uphillPath_getLast hb (orientEdge board hb e₁).1) ≠ [] :=
      Classical.choose (Classical.choose_spec
        (exists_uphillPath_getLast hb (orientEdge board hb e₁).1))
    exact hl' (by simpa [uphillPathMap] using hlen)
  · have hlist := congrArg Subtype.val h
    simp only [uphillPathMap] at hlist
    have hv : (orientEdge board hb e₁).2 = (orientEdge board hb e₂).2 :=
      List.singleton_inj.mp (List.append_inj_right' hlist (by simp))
    have hl' : Classical.choose (exists_uphillPath_getLast hb (orientEdge board hb e₁).1) =
        Classical.choose (exists_uphillPath_getLast hb (orientEdge board hb e₂).1) :=
      List.append_inj_left' hlist (by simp)
    have hu : (orientEdge board hb e₁).1 = (orientEdge board hb e₂).1 := by
      have h1 := (Classical.choose_spec (Classical.choose_spec
        (exists_uphillPath_getLast hb (orientEdge board hb e₁).1))).2
      have h2 := (Classical.choose_spec (Classical.choose_spec
        (exists_uphillPath_getLast hb (orientEdge board hb e₂).1))).2
      rw [← h1, ← h2]
      congr 1
    congr 1
    ext1
    rw [← (orientEdge_spec board hb e₁).1, ← (orientEdge_spec board hb e₂).1, hu, hv]

/-- Lower bound for IMO 2022 Problem 6: every `n × n` Nordic square (`0 < n`) contains at least
`2 * n ^ 2 - 2 * n + 1` uphill paths. -/
theorem imo2022_p6_lower_bound (n : ℕ) (hn : 0 < n) (board : Fin n × Fin n → ℕ)
    (hb : IsNordicSquare n board) :
    2 * n ^ 2 - 2 * n + 1 ≤ uphillPathCount n board := by
  obtain ⟨p₀, hp₀⟩ := nordic_exists_eq_one hn hb
  have hfin : Finite { l : List (Fin n × Fin n) // IsUphillPath board l } :=
    finite_uphillPath n board
  have hle : Nat.card (Option (gridGraph n n).edgeSet) ≤ uphillPathCount n board :=
    Nat.card_le_card_of_injective _ (uphillPathMap_injective board hb p₀ hp₀)
  rw [Finite.card_option, card_edgeSet_gridGraph n hn] at hle
  have hle2 : 2 * n ≤ 2 * n ^ 2 := by nlinarith
  have harith : 2 * n ^ 2 - 2 * n + 1 = 2 * n * (n - 1) + 1 := by
    zify [hn, hle2]
    ring
  omega

/-! ### Extremal Construction and Main Theorem -/

private lemma rank_lt_card_and_mono {α : Type*} [Fintype α] (f : α → ℕ) :
    (∀ a : α, (Finset.univ.filter (fun b ↦ f b < f a)).card < Fintype.card α) ∧
    (∀ a b : α, f a < f b →
      (Finset.univ.filter (fun x ↦ f x < f a)).card <
      (Finset.univ.filter (fun x ↦ f x < f b)).card) := by
  classical
  refine ⟨fun a ↦ ?_, fun a b hlt ↦ ?_⟩
  · refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
    have ha : a ∈ Finset.univ.filter (fun b ↦ f b < f a) := hsub (Finset.mem_univ a)
    simp at ha
  · refine Finset.card_lt_card ⟨fun x hx ↦ ?_, fun hsub ↦ ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.trans hlt
    · have ha : a ∈ Finset.univ.filter (fun x ↦ f x < f a) := by
        simpa [hlt] using hsub (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hlt⟩)
      simp at ha

private lemma list_dropLast_unmarked {n : ℕ} {marked : Finset (Fin n × Fin n)}
    (hindep : ∀ p ∈ marked, ∀ q ∈ marked, ¬ GridAdj p q)
    {board : Fin n × Fin n → ℕ}
    (hmark_gt : ∀ u ∉ marked, ∀ m ∈ marked, board u < board m) :
    ∀ l : List (Fin n × Fin n),
      l.IsChain GridAdj → l.IsChain (fun p q ↦ board p < board q) →
      ∀ x ∈ l.dropLast, x ∉ marked
  | [], _, _, x, hx => by simp at hx
  | [_], _, _, x, hx => by simp at hx
  | a :: b :: t, hadj, hlt, x, hx => by
    rw [List.isChain_cons_cons] at hadj hlt
    simp only [List.dropLast_cons_of_ne_nil (List.cons_ne_nil b t), List.mem_cons] at hx
    rcases hx with rfl | hx
    · intro ha
      have hb : b ∉ marked := fun hb ↦ hindep x ha b hb hadj.1
      have hba : board b < board x := hmark_gt b hb x ha
      omega
    · exact list_dropLast_unmarked hindep hmark_gt (b :: t) hadj.2 hlt.2 x hx

private lemma walkOfList_exists {V : Type*} {G : SimpleGraph V} :
    ∀ (l : List V) (hl : l ≠ []), l.IsChain G.Adj →
      ∃ w : G.Walk (l.head hl) (l.getLast hl), w.support = l
  | [], hl, _ => absurd rfl hl
  | [u], _, _ => ⟨SimpleGraph.Walk.nil, rfl⟩
  | u :: v :: t, _, hc => by
    rw [List.isChain_cons_cons] at hc
    obtain ⟨w, hw⟩ := walkOfList_exists (v :: t) (List.cons_ne_nil v t) hc.2
    refine ⟨SimpleGraph.Walk.cons hc.1 w, ?_⟩
    change u :: w.support = u :: v :: t
    rw [hw]

private lemma map_pmap_subtype {α : Type*} {p : α → Prop} :
    ∀ (l : List α) (hl : ∀ x ∈ l, p x),
      (l.pmap Subtype.mk hl).map Subtype.val = l
  | [], _ => rfl
  | a :: t, h => congrArg (a :: ·) (map_pmap_subtype t (fun x hx ↦ h x (List.mem_cons_of_mem a hx)))

/-- Construction of an `n × n` Nordic square (`0 < n`) with exactly `2 * n ^ 2 - 2 * n + 1`
uphill paths. -/
theorem imo2022_p6_exists_eq (n : ℕ) (hn : 0 < n) :
    ∃ board : Fin n × Fin n → ℕ,
      IsNordicSquare n board ∧ uphillPathCount n board = 2 * n ^ 2 - 2 * n + 1 := by
  classical
  obtain ⟨marked, hindep, htree⟩ := imo2022_p6_lemma n n hn hn
  let U := { p : Fin n × Fin n // p ∉ marked }
  let T := (gridGraph n n).induce { p : Fin n × Fin n | p ∉ marked }
  have htreeT : T.IsTree := htree
  let root : U := htreeT.connected.nonempty.some
  let rankKey : U → ℕ := fun u ↦ T.dist root u * (n * n) + (u.1.1.1 * n + u.1.2.1)
  have hkey_inj : Function.Injective rankKey := by
    intro u₁ u₂ h
    dsimp only [rankKey] at h
    have hc1 : u₁.1.1.1 * n + u₁.1.2.1 < n * n := by
      have h1 : u₁.1.1.1 + 1 ≤ n := u₁.1.1.2
      have h2 : u₁.1.2.1 < n := u₁.1.2.2
      nlinarith
    have hc2 : u₂.1.1.1 * n + u₂.1.2.1 < n * n := by
      have h1 : u₂.1.1.1 + 1 ≤ n := u₂.1.1.2
      have h2 : u₂.1.2.1 < n := u₂.1.2.2
      nlinarith
    have hd : T.dist root u₁ = T.dist root u₂ := by
      by_contra! hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : T.dist root u₁ + 1 ≤ T.dist root u₂ := hlt
        nlinarith
      · have : T.dist root u₂ + 1 ≤ T.dist root u₁ := hlt
        nlinarith
    have hc : u₁.1.1.1 * n + u₁.1.2.1 = u₂.1.1.1 * n + u₂.1.2.1 := by
      rw [hd] at h
      omega
    have hr : u₁.1.1.1 = u₂.1.1.1 := by
      by_contra! hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : u₁.1.1.1 + 1 ≤ u₂.1.1.1 := hlt
        have : u₁.1.2.1 < n := u₁.1.2.2
        nlinarith
      · have : u₂.1.1.1 + 1 ≤ u₁.1.1.1 := hlt
        have : u₂.1.2.1 < n := u₂.1.2.2
        nlinarith
    have hcol : u₁.1.2.1 = u₂.1.2.1 := by
      rw [hr] at hc
      omega
    exact Subtype.ext (Prod.ext (Fin.ext hr) (Fin.ext hcol))
  obtain ⟨hu_lt, hu_mono⟩ := rank_lt_card_and_mono rankKey
  let uRank : U → ℕ := fun u ↦ (Finset.univ.filter (fun w : U ↦ rankKey w < rankKey u)).card
  let M := { p : Fin n × Fin n // p ∈ marked }
  let mKey : M → ℕ := fun m ↦ m.1.1.1 * n + m.1.2.1
  have hmkey_inj : Function.Injective mKey := by
    intro m₁ m₂ h
    dsimp only [mKey] at h
    have hr : m₁.1.1.1 = m₂.1.1.1 := by
      by_contra! hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have : m₁.1.1.1 + 1 ≤ m₂.1.1.1 := hlt
        have : m₁.1.2.1 < n := m₁.1.2.2
        nlinarith
      · have : m₂.1.1.1 + 1 ≤ m₁.1.1.1 := hlt
        have : m₂.1.2.1 < n := m₂.1.2.2
        nlinarith
    have hc : m₁.1.2.1 = m₂.1.2.1 := by
      rw [hr] at h
      omega
    exact Subtype.ext (Prod.ext (Fin.ext hr) (Fin.ext hc))
  obtain ⟨hm_lt, hm_mono⟩ := rank_lt_card_and_mono mKey
  let mRank : M → ℕ := fun m ↦ (Finset.univ.filter (fun w : M ↦ mKey w < mKey m)).card
  let K := Fintype.card U
  let board : Fin n × Fin n → ℕ := fun p ↦
    if hp : p ∈ marked then 1 + K + mRank ⟨p, hp⟩ else 1 + uRank ⟨p, hp⟩
  have hboard_unmarked : ∀ u : U, board u.1 = 1 + uRank u := by
    intro u
    simp [board, u.2]
  have hboard_marked : ∀ m : M, board m.1 = 1 + K + mRank m := by
    intro m
    simp [board, m.2]
  have hmark_gt : ∀ u ∉ marked, ∀ m ∈ marked, board u < board m := by
    intro u hu m hm
    rw [hboard_unmarked ⟨u, hu⟩, hboard_marked ⟨m, hm⟩]
    have h1 : uRank ⟨u, hu⟩ < K := hu_lt ⟨u, hu⟩
    omega
  have hcard_sum : K + Fintype.card M = n ^ 2 := by
    have h1 := Fintype.card_subtype_compl (fun p : Fin n × Fin n ↦ p ∈ marked)
    have hleM : Fintype.card M ≤ Fintype.card (Fin n × Fin n) :=
      Fintype.card_subtype_le (fun p : Fin n × Fin n ↦ p ∈ marked)
    rw [Fintype.card_prod, Fintype.card_fin, ← sq] at h1 hleM
    change K = n ^ 2 - Fintype.card M at h1
    omega
  have huRank_inj : Function.Injective uRank := by
    intro u₁ u₂ h
    by_contra hne
    rcases lt_or_gt_of_ne (fun hEq ↦ hne (hkey_inj hEq)) with hlt | hlt
    · exact (hu_mono u₁ u₂ hlt).ne h
    · exact (hu_mono u₂ u₁ hlt).ne h.symm
  have hmRank_inj : Function.Injective mRank := by
    intro m₁ m₂ h
    by_contra hne
    rcases lt_or_gt_of_ne (fun hEq ↦ hne (hmkey_inj hEq)) with hlt | hlt
    · exact (hm_mono m₁ m₂ hlt).ne h
    · exact (hm_mono m₂ m₁ hlt).ne h.symm
  have hb : IsNordicSquare n board := by
    have hinj : Function.Injective board := by
      intro p q h
      by_cases hp : p ∈ marked <;> by_cases hq : q ∈ marked
      · rw [hboard_marked ⟨p, hp⟩, hboard_marked ⟨q, hq⟩] at h
        have hEq : mRank ⟨p, hp⟩ = mRank ⟨q, hq⟩ := by omega
        exact congrArg Subtype.val (hmRank_inj hEq)
      · have hlt := hmark_gt q hq p hp
        omega
      · have hlt := hmark_gt p hp q hq
        omega
      · rw [hboard_unmarked ⟨p, hp⟩, hboard_unmarked ⟨q, hq⟩] at h
        have hEq : uRank ⟨p, hp⟩ = uRank ⟨q, hq⟩ := by omega
        exact congrArg Subtype.val (huRank_inj hEq)
    have hsub : Finset.image board Finset.univ ⊆ Finset.Icc 1 (n ^ 2) := by
      intro y hy
      rw [Finset.mem_image] at hy
      obtain ⟨p, _, rfl⟩ := hy
      rw [Finset.mem_Icc]
      by_cases hp : p ∈ marked
      · rw [hboard_marked ⟨p, hp⟩]
        have h1 : mRank ⟨p, hp⟩ < Fintype.card M := hm_lt ⟨p, hp⟩
        omega
      · rw [hboard_unmarked ⟨p, hp⟩]
        have h1 : uRank ⟨p, hp⟩ < K := hu_lt ⟨p, hp⟩
        omega
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_image_of_injective Finset.univ hinj, Finset.card_univ,
      Fintype.card_prod, Fintype.card_fin, Nat.card_Icc]
    simp [sq]
  refine ⟨board, hb, ?_⟩
  have hdist_lt : ∀ u v : U, T.dist root u < T.dist root v → board u.1 < board v.1 := by
    intro u v hlt
    rw [hboard_unmarked u, hboard_unmarked v]
    have hkey : rankKey u < rankKey v := by
      have h1 : T.dist root u + 1 ≤ T.dist root v := hlt
      have h2 : u.1.1.1 * n + u.1.2.1 < n * n := by
        have ha : u.1.1.1 + 1 ≤ n := u.1.1.2
        have hb' : u.1.2.1 < n := u.1.2.2
        nlinarith
      dsimp [rankKey]
      nlinarith
    have hr := hu_mono u v hkey
    dsimp only [uRank]
    omega
  have hroot_val : board root.1 = 1 := by
    rw [hboard_unmarked root]
    have h0 : uRank root = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro w _
      by_cases hw : w = root
      · subst hw
        exact Nat.lt_irrefl _
      · have hpos : 0 < T.dist root w := htreeT.connected.pos_dist_of_ne (Ne.symm hw)
        have hlt := hdist_lt root w (by simpa using hpos)
        rw [hboard_unmarked root, hboard_unmarked w] at hlt
        by_contra hlt_key
        have hr := hu_mono w root hlt_key
        dsimp only [uRank] at hlt
        omega
    omega
  have hval_iff : ∀ p : Fin n × Fin n, IsValley board p ↔ p = root.1 := by
    intro p
    refine ⟨fun hv ↦ ?_, ?_⟩
    · by_cases hp : p ∈ marked
      · exfalso
        by_cases hn1 : n = 1
        · subst hn1
          have hsub : p = root.1 := by
            ext <;> omega
          exact root.2 (hsub ▸ hp)
        · have hn2 : 2 ≤ n := by omega
          obtain ⟨q, hadj⟩ : ∃ q : Fin n × Fin n, GridAdj p q := by
            by_cases hp0 : p.1.1 = 0
            · exact ⟨(⟨1, hn2⟩, p.2), by simp [GridAdj, hp0]⟩
            · exact ⟨(⟨p.1.1 - 1, by omega⟩, p.2), by simp [GridAdj]; omega⟩
          have hq : q ∉ marked := fun hqm ↦ hindep p hp q hqm hadj
          have h1 := hv q hadj
          have h2 := hmark_gt q hq p hp
          omega
      · let u : U := ⟨p, hp⟩
        by_contra hne
        have hneU : u ≠ root := fun h ↦ hne (congrArg Subtype.val h)
        have hpos : 0 < T.dist root u := htreeT.connected.pos_dist_of_ne hneU.symm
        obtain ⟨w, hw⟩ := htreeT.connected.exists_walk_length_eq_dist root u
        have hne_w : ¬ w.Nil := SimpleGraph.Walk.not_nil_of_ne hneU.symm
        let v := w.penultimate
        have hadj : T.Adj v u := w.adj_penultimate hne_w
        have hdist_le : T.dist root v ≤ w.dropLast.length := T.dist_le w.dropLast
        have hdrop_len : w.dropLast.length = T.dist root u - 1 := by simp [hw]
        have hdist_cases := htreeT.dist_eq_dist_add_one_of_adj root hadj.symm
        have hdist_v : T.dist root v < T.dist root u := by omega
        have hbv : board v.1 < board u.1 := hdist_lt v u hdist_v
        have hbu : board u.1 < board v.1 := hv v.1 hadj.symm
        omega
    · rintro rfl q hadj
      have hne : board q ≠ board root.1 := (nordic_injective hb).ne (gridAdj_ne hadj).symm
      have hge : 1 ≤ board q := nordic_pos hb q
      omega
  have huniq : ∀ (u : U) (l₁ l₂ : List (Fin n × Fin n))
      (hl₁ : l₁ ≠ []) (hl₂ : l₂ ≠ []),
      IsUphillPath board l₁ → IsUphillPath board l₂ →
      l₁.getLast hl₁ = u.1 → l₂.getLast hl₂ = u.1 → l₁ = l₂ := by
    intro u l₁ l₂ hl₁ hl₂ hup₁ hup₂ hlast₁ hlast₂
    have hunm : ∀ (l : List (Fin n × Fin n)) (hl : l ≠ []),
        IsUphillPath board l → l.getLast hl = u.1 → ∀ x ∈ l, x ∉ marked := by
      intro l hl hup hlast x hx
      rw [← List.dropLast_concat_getLast hl, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · exact list_dropLast_unmarked hindep hmark_gt l hup.2.2.1 hup.2.2.2 x hx
      · rw [hlast]
        exact u.2
    have hlift : ∀ (l : List (Fin n × Fin n)) (hl : l ≠ []),
        IsUphillPath board l → l.getLast hl = u.1 →
        ∃ p : T.Path root u, p.1.support.map Subtype.val = l := by
      intro l hl hup hlast
      have hxU := hunm l hl hup hlast
      let lu : List U := l.pmap Subtype.mk hxU
      have hlu_ne : lu ≠ [] := by
        simpa [lu] using hl
      have hlu_head : lu.head hlu_ne = root := by
        ext1
        rw [List.head_pmap]
        exact (hval_iff (l.head hl)).mp hup.2.1
      have hlu_last : lu.getLast hlu_ne = u := by
        ext1
        rw [List.getLast_pmap]
        exact hlast
      have hlu_map : lu.map Subtype.val = l := map_pmap_subtype l hxU
      have hlu_chain : lu.IsChain T.Adj := by
        have h1 : (lu.map Subtype.val).IsChain GridAdj := hlu_map ▸ hup.2.2.1
        exact (List.isChain_map Subtype.val).mp h1
      obtain ⟨w, hw⟩ := walkOfList_exists lu hlu_ne hlu_chain
      have hw_nodup : w.support.Nodup := by
        rw [hw]
        refine List.Nodup.of_map Subtype.val ?_
        rw [hlu_map]
        exact isUphillPath_nodup hup
      have hw_path : w.IsPath := (SimpleGraph.Walk.isPath_def w).mpr hw_nodup
      let w' : T.Walk root u := w.copy hlu_head hlu_last
      have hw'_path : w'.IsPath := (SimpleGraph.Walk.isPath_copy w hlu_head hlu_last).mpr hw_path
      refine ⟨⟨w', hw'_path⟩, ?_⟩
      simp [w', hw, hlu_map]
    obtain ⟨p₁, hp₁⟩ := hlift l₁ hl₁ hup₁ hlast₁
    obtain ⟨p₂, hp₂⟩ := hlift l₂ hl₂ hup₂ hlast₂
    have hpEq : p₁ = p₂ :=
      Subtype.ext ((htreeT.existsUnique_path root u).unique p₁.2 p₂.2)
    rw [← hp₁, ← hp₂, hpEq]
  let φ := uphillPathMap board hb root.1 hroot_val
  have hsurj : Function.Surjective φ := by
    rintro ⟨l, hup⟩
    obtain ⟨hne, hval, hadj, hlt⟩ := hup
    cases l with
    | nil => exact absurd rfl hne
    | cons a t =>
      cases t with
      | nil =>
        have ha : a = root.1 := (hval_iff a).mp hval
        subst ha
        exact ⟨none, rfl⟩
      | cons b t' =>
        let l0 := a :: b :: t'
        have hl0 : l0 ≠ [] := List.cons_ne_nil a (b :: t')
        let l' := l0.dropLast
        have hl' : l' ≠ [] := by simp [l', l0]
        let v := l0.getLast hl0
        let u := l'.getLast hl'
        have hl0_eq : l0 = l' ++ [v] := (List.dropLast_concat_getLast hl0).symm
        have hadj_app : (l' ++ [v]).IsChain GridAdj := hl0_eq ▸ hadj
        have hlt_app : (l' ++ [v]).IsChain (fun p q ↦ board p < board q) := hl0_eq ▸ hlt
        have huv_adj : GridAdj u v :=
          hadj_app.rel_getLast_head_of_append hl' (List.cons_ne_nil v [])
        have huv_lt : board u < board v :=
          hlt_app.rel_getLast_head_of_append hl' (List.cons_ne_nil v [])
        let e : (gridGraph n n).edgeSet := ⟨s(u, v), huv_adj⟩
        refine ⟨some e, Subtype.ext ?_⟩
        simp only [φ, uphillPathMap]
        have hor : orientEdge board hb e = (u, v) := by
          have hspec := orientEdge_spec board hb e
          obtain ⟨h1, h2⟩ := oriented_unique_of_sym2 hspec.1 hspec.2.2 huv_lt
          exact Prod.ext h1 h2
        have hl'_up : IsUphillPath board l' := by
          refine ⟨hl', ?_, hadj.dropLast, hlt.dropLast⟩
          have hhead : l'.head hl' = l0.head hl0 := by
            simp [l', l0]
          rw [hhead]
          exact hval
        have hu_unm : u ∉ marked := by
          have hu_mem : u ∈ l0.dropLast := List.getLast_mem hl'
          exact list_dropLast_unmarked hindep hmark_gt l0 hadj hlt u hu_mem
        let hex := exists_uphillPath_getLast hb (orientEdge board hb e).1
        let lu := Classical.choose hex
        have hlu_ne : lu ≠ [] := Classical.choose (Classical.choose_spec hex)
        have hlu_up : IsUphillPath board lu :=
          (Classical.choose_spec (Classical.choose_spec hex)).1
        have hlu_last : lu.getLast hlu_ne = u := by
          dsimp only [lu]
          rw [(Classical.choose_spec (Classical.choose_spec hex)).2, hor]
        have hEq_l' : lu = l' := huniq ⟨u, hu_unm⟩ lu l' hlu_ne hl' hlu_up hl'_up hlu_last rfl
        have hv_eq : (orientEdge board hb e).2 = v := congrArg Prod.snd hor
        change lu ++ [(orientEdge board hb e).2] = l0
        rw [hEq_l', hv_eq, ← hl0_eq]
  have hfin : Finite { l : List (Fin n × Fin n) // IsUphillPath board l } :=
    finite_uphillPath n board
  have hcard : Nat.card (Option (gridGraph n n).edgeSet) = uphillPathCount n board :=
    Nat.card_congr (Equiv.ofBijective φ ⟨uphillPathMap_injective board hb root.1 hroot_val, hsurj⟩)
  rw [Finite.card_option, card_edgeSet_gridGraph n hn] at hcard
  have hle2 : 2 * n ≤ 2 * n ^ 2 := by nlinarith
  have harith : 2 * n ^ 2 - 2 * n + 1 = 2 * n * (n - 1) + 1 := by
    zify [hn, hle2]
    ring
  omega

/-- IMO 2022 Problem 6: for every positive integer `n`, the smallest possible total number of uphill
paths in an `n × n` Nordic square is `2 * n ^ 2 - 2 * n + 1`. -/
theorem imo2022_p6 (n : ℕ) (hn : 0 < n) :
    IsLeast
      { c : ℕ | ∃ board : Fin n × Fin n → ℕ,
        IsNordicSquare n board ∧ uphillPathCount n board = c }
      (2 * n ^ 2 - 2 * n + 1) :=
  ⟨imo2022_p6_exists_eq n hn, fun _ ⟨board, hb, hc⟩ ↦ hc ▸ imo2022_p6_lower_bound n hn board hb⟩

end Papers.arxiv_2509_19303
