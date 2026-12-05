module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilijas Farah, "Games in the matrix:
   Director's cut", arXiv:2511.07456 (v1), https://arxiv.org/abs/2511.07456v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2511_07456.Games

import Mathlib.Algebra.Ring.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cycle Ehrenfeucht–Fraïssé Games and Subsequence Convergence

This module formalizes the cycle-graph Ehrenfeucht–Fraïssé game theorem and the diagonal
subsequence convergence theorem from Section 1 of Ilijas Farah,
*Games in the matrix: Director's cut* (`arXiv:2511.07456v1`).

## Main declarations

- `Papers.arxiv_2511_07456.IsJFar`, `Papers.arxiv_2511_07456.IsJLong`,
  `Papers.arxiv_2511_07456.not_isJFar_zero_iff_eq_or_adj`: `j`-far vertex pairs
  (`2 ^ j < G.dist x y`, with `0`-near coinciding with adjacency on distinct vertices) and
  `j`-long walks (`2 ^ j < p.length`).
- `Papers.arxiv_2511_07456.cycleGraph_dist_eq`: exact shortest-path distance formula
  `min (y - x).val (x - y).val` on `SimpleGraph.cycleGraph m` for `3 ≤ m`.
- `Papers.arxiv_2511_07456.CycleGameInvariant`,
  `Papers.arxiv_2511_07456.duplicatorWins_cycleGraph`: Theorem 1.1,
  showing that `2 ^ (n + 1) < min m k` (with `3 ≤ m` and `3 ≤ k`) implies
  `DuplicatorWins (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph k) n` via the inductive
  invariant `(IH_r)` on `r`-tuples on the cycles.
- `exists_subseq_duplicatorWins`: Theorem 1.2, constructing by countable enumeration of graph
  sentences and
  diagonal extraction a strictly increasing subsequence `(G (m i))` along which Duplicator wins
  `n`-round games for all sufficiently large indices.

## Source correspondence

- Source: `games-in-the-matrix.tex` (`arXiv:2511.07456v1`),
  Section 1 (`\section{Games}`):
  - lines 112–135: `SimpleGraph.cycleGraph m` (`m ≥ 3`), `SimpleGraph.dist`, `IsJFar`, `IsJLong`,
    inductive invariant `(IH_r)`, and Theorem 1.1 (`\label{T.EF-graph}`,
    `duplicatorWins_cycleGraph`).
  - lines 168–174: Theorem 1.2 (`\label{T.graphs-convergence}`, `exists_subseq_duplicatorWins`).
-/

public section

namespace Papers.arxiv_2511_07456

open FirstOrder FirstOrder.Language SimpleGraph

/-! ### 1. Graph Distance, `j`-Far Pairs, and `j`-Long Walks -/

section DistanceAndCycles

/-- Two vertices `x` and `y` in a simple graph `G` are `j`-far if `2 ^ j < G.dist x y`. -/
def IsJFar {V : Type*} (G : SimpleGraph V) (j : ℕ) (x y : V) : Prop :=
  2 ^ j < G.dist x y

/-- Definitional unfolding of `IsJFar`. -/
theorem isJFar_def {V : Type*} (G : SimpleGraph V) (j : ℕ) (x y : V) :
    IsJFar G j x y = (2 ^ j < G.dist x y) := by rfl

/-- Logical characterization of `IsJFar`. -/
@[simp] theorem isJFar_iff {V : Type*} (G : SimpleGraph V) (j : ℕ) (x y : V) :
    IsJFar G j x y ↔ 2 ^ j < G.dist x y := Iff.rfl

/-- Symmetry of `IsJFar`. -/
theorem IsJFar.symm {V : Type*} {G : SimpleGraph V} {j : ℕ} {x y : V}
    (h : IsJFar G j x y) : IsJFar G j y x := by
  simpa only [isJFar_iff, G.dist_comm] using h

/-- Monotonicity of `IsJFar` in the scale parameter `j`. -/
theorem IsJFar.anti {V : Type*} {G : SimpleGraph V} {j₁ j₂ : ℕ} {x y : V}
    (hj : j₁ ≤ j₂) (h : IsJFar G j₂ x y) : IsJFar G j₁ x y :=
  lt_of_le_of_lt (Nat.pow_le_pow_right (by omega) hj) h

/-- In a connected graph, two vertices fail to be `0`-far (`0`-near) iff they are equal or
adjacent. -/
theorem not_isJFar_zero_iff_eq_or_adj {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    (x y : V) : ¬ IsJFar G 0 x y ↔ x = y ∨ G.Adj x y := by
  simp only [isJFar_iff, pow_zero, not_lt]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases Nat.eq_zero_or_pos (G.dist x y) with h0 | hpos
    · exact Or.inl ((hconn.dist_eq_zero_iff).mp h0)
    · exact Or.inr (G.dist_eq_one_iff_adj.mp (by omega))
  · rcases h with rfl | hadj
    · simp
    · simp [G.dist_eq_one_iff_adj.mpr hadj]

/-- A walk `p` in a simple graph `G` is `j`-long if `2 ^ j < p.length`. -/
def IsJLong {V : Type*} {G : SimpleGraph V} {u v : V} (j : ℕ) (p : G.Walk u v) : Prop :=
  2 ^ j < p.length

/-- Definitional unfolding of `IsJLong`. -/
theorem isJLong_def {V : Type*} {G : SimpleGraph V} {u v : V} (j : ℕ) (p : G.Walk u v) :
    IsJLong j p = (2 ^ j < p.length) := by rfl

/-- Logical characterization of `IsJLong`. -/
@[simp] theorem isJLong_iff {V : Type*} {G : SimpleGraph V} {u v : V} (j : ℕ) (p : G.Walk u v) :
    IsJLong j p ↔ 2 ^ j < p.length := Iff.rfl

/-- Every walk between `j`-far vertices is `j`-long. -/
theorem IsJFar.isJLong_of_walk {V : Type*} {G : SimpleGraph V} {j : ℕ} {x y : V}
    (h : IsJFar G j x y) (p : G.Walk x y) : IsJLong j p :=
  lt_of_lt_of_le h (G.dist_le p)

private lemma fin_sub_val_eq_ite {m : ℕ} (a b : Fin m) :
    (a - b).val = if b.val ≤ a.val then a.val - b.val else m + a.val - b.val := by
  have ha : a.val < m := a.isLt
  have hb : b.val < m := b.isLt
  rw [Fin.val_sub]
  split_ifs with h
  · have hlt : m - b.val + a.val - m < m := by omega
    rw [show m - b.val + a.val = (m - b.val + a.val - m) + m by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
    omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

private def cycleStep {m : ℕ} (hm : 3 ≤ m) (d : ℕ) : Fin m :=
  ⟨d % m, Nat.mod_lt d (by omega)⟩

private lemma cycleStep_val_of_lt {m : ℕ} (hm : 3 ≤ m) {d : ℕ} (hd : d < m) :
    (cycleStep hm d).val = d :=
  Nat.mod_eq_of_lt hd

private lemma cycleStep_add {m : ℕ} (hm : 3 ≤ m) (a b : ℕ) :
    cycleStep hm (a + b) = cycleStep hm a + cycleStep hm b := by
  have : NeZero m := ⟨by omega⟩
  ext
  exact Nat.add_mod a b m

private lemma cycleStep_sub_val {m : ℕ} (hm : 3 ≤ m) (x y : Fin m) :
    cycleStep hm (y - x).val = y - x := by
  ext
  exact Nat.mod_eq_of_lt (y - x).isLt

private lemma cycleGraph_adj_add_one {m : ℕ} (hm : 3 ≤ m) (x : Fin m) :
    (cycleGraph m).Adj x (x + cycleStep hm 1) := by
  have : NeZero m := ⟨by omega⟩
  rw [cycleGraph_adj']
  right
  rw [add_sub_cancel_left]
  exact cycleStep_val_of_lt hm (by omega)

private lemma cycleGraph_dist_add_step_le {m : ℕ} (hm : 3 ≤ m) (x : Fin m) (d : ℕ) :
    (cycleGraph m).dist x (x + cycleStep hm d) ≤ d := by
  have : NeZero m := ⟨by omega⟩
  have hconn : (cycleGraph m).Connected := ⟨preconnected_cycleGraph⟩
  induction d with
  | zero =>
    have h0 : cycleStep hm 0 = 0 := Fin.ext (Nat.zero_mod m)
    simp [h0]
  | succ d ih =>
    have hstep : (cycleGraph m).dist (x + cycleStep hm d) (x + cycleStep hm (d + 1)) = 1 := by
      rw [cycleStep_add hm d 1, ← add_assoc]
      exact dist_eq_one_iff_adj.mpr (cycleGraph_adj_add_one hm _)
    calc (cycleGraph m).dist x (x + cycleStep hm (d + 1))
        ≤ (cycleGraph m).dist x (x + cycleStep hm d) +
            (cycleGraph m).dist (x + cycleStep hm d) (x + cycleStep hm (d + 1)) :=
          hconn.dist_triangle
      _ ≤ d + 1 := by omega

private lemma cycleGraph_dist_le_min_sub_val {m : ℕ} (hm : 3 ≤ m) (x y : Fin m) :
    (cycleGraph m).dist x y ≤ min (y - x).val (x - y).val := by
  have : NeZero m := ⟨by omega⟩
  refine le_min ?_ ?_
  · have h := cycleGraph_dist_add_step_le hm x (y - x).val
    simpa only [cycleStep_sub_val, add_sub_cancel] using h
  · rw [SimpleGraph.dist_comm]
    have h := cycleGraph_dist_add_step_le hm y (x - y).val
    simpa only [cycleStep_sub_val, add_sub_cancel] using h

private lemma min_sub_val_step_of_adj {m : ℕ} (hm : 3 ≤ m) {u v : Fin m}
    (hadj : (cycleGraph m).Adj u v) (y : Fin m) :
    min (y - u).val (u - y).val ≤ min (y - v).val (v - y).val + 1 := by
  have hu : u.val < m := u.isLt
  have hv : v.val < m := v.isLt
  have hy : y.val < m := y.isLt
  have hvu_or : (v - u).val = 1 ∨ (u - v).val = 1 := (cycleGraph_adj'.mp hadj).symm
  rw [fin_sub_val_eq_ite y u, fin_sub_val_eq_ite u y,
    fin_sub_val_eq_ite y v, fin_sub_val_eq_ite v y]
  rw [fin_sub_val_eq_ite v u, fin_sub_val_eq_ite u v] at hvu_or
  split_ifs at hvu_or ⊢ <;> omega

private lemma min_sub_val_le_walk_length {m : ℕ} (hm : 3 ≤ m) {x y : Fin m}
    (p : (cycleGraph m).Walk x y) :
    min (y - x).val (x - y).val ≤ p.length := by
  induction p with
  | nil =>
    have : NeZero m := ⟨by omega⟩
    simp
  | @cons u v w hadj q ih =>
    calc min (w - u).val (u - w).val
        ≤ min (w - v).val (v - w).val + 1 := min_sub_val_step_of_adj hm hadj w
      _ ≤ q.length + 1 := Nat.add_le_add_right ih 1

/-- Exact distance formula on the cycle graph `C_m` (`3 ≤ m`). -/
theorem cycleGraph_dist_eq {m : ℕ} (hm : 3 ≤ m) (x y : Fin m) :
    (cycleGraph m).dist x y = min (y - x).val (x - y).val := by
  apply le_antisymm (cycleGraph_dist_le_min_sub_val hm x y)
  obtain ⟨p, hp⟩ := (preconnected_cycleGraph (n := m) x y).exists_walk_length_eq_dist
  exact hp ▸ min_sub_val_le_walk_length hm p

private lemma cycleGraph_dist_add_step {m : ℕ} (hm : 3 ≤ m) (x : Fin m) {d : ℕ}
    (hd : 2 * d ≤ m) : (cycleGraph m).dist x (x + cycleStep hm d) = d := by
  have : NeZero m := ⟨by omega⟩
  rw [cycleGraph_dist_eq hm]
  have h1 : (x + cycleStep hm d - x).val = d := by
    rw [add_sub_cancel_left]
    exact cycleStep_val_of_lt hm (by omega)
  have h2 : (x - (x + cycleStep hm d)).val = (0 - cycleStep hm d).val := by
    rw [sub_add_cancel_left, zero_sub]
  have h3 : (0 - cycleStep hm d).val = if d = 0 then 0 else m - d := by
    have hstep : (cycleStep hm d).val = d := cycleStep_val_of_lt hm (by omega)
    rw [fin_sub_val_eq_ite 0 (cycleStep hm d)]
    simp only [hstep, Fin.val_zero]
    split_ifs <;> omega
  rw [h1, h2, h3]
  split_ifs <;> omega

private lemma cycleGraph_dist_sub_step {m : ℕ} (hm : 3 ≤ m) (x : Fin m) {d : ℕ}
    (hd : 2 * d ≤ m) : (cycleGraph m).dist x (x - cycleStep hm d) = d := by
  have : NeZero m := ⟨by omega⟩
  rw [SimpleGraph.dist_comm]
  simpa only [sub_add_cancel] using cycleGraph_dist_add_step hm (x - cycleStep hm d) hd

private lemma cycleGraph_eq_add_or_sub_of_dist {m : ℕ} (hm : 3 ≤ m) {x y : Fin m} {d : ℕ}
    (hd : (cycleGraph m).dist x y = d) :
    y = x + cycleStep hm d ∨ y = x - cycleStep hm d := by
  have : NeZero m := ⟨by omega⟩
  rw [cycleGraph_dist_eq hm] at hd
  rcases min_cases (y - x).val (x - y).val with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · left
    rw [← hd, hmin, cycleStep_sub_val, add_sub_cancel]
  · right
    rw [← hd, hmin, cycleStep_sub_val, sub_sub_self]

private lemma cycleGraph_offset_dist_same_sign {m : ℕ} (hm : 3 ≤ m) (u : Fin m) {D d : ℕ}
    (hDd : 2 * (D + d) < m) :
    (cycleGraph m).dist (u + cycleStep hm d) (u + cycleStep hm D) = max D d - min D d ∧
    (cycleGraph m).dist (u - cycleStep hm d) (u - cycleStep hm D) = max D d - min D d := by
  have : NeZero m := ⟨by omega⟩
  refine ⟨?_, ?_⟩
  · rcases le_total d D with hle | hle
    · have heq : u + cycleStep hm D = (u + cycleStep hm d) + cycleStep hm (D - d) := by
        rw [add_assoc, ← cycleStep_add hm d (D - d), Nat.add_sub_cancel' hle]
      rw [heq, cycleGraph_dist_add_step hm _ (by omega)]
      omega
    · have heq : u + cycleStep hm d = (u + cycleStep hm D) + cycleStep hm (d - D) := by
        rw [add_assoc, ← cycleStep_add hm D (d - D), Nat.add_sub_cancel' hle]
      rw [SimpleGraph.dist_comm, heq, cycleGraph_dist_add_step hm _ (by omega)]
      omega
  · rcases le_total d D with hle | hle
    · have heq : u - cycleStep hm D = (u - cycleStep hm d) - cycleStep hm (D - d) := by
        rw [sub_sub, ← cycleStep_add hm d (D - d), Nat.add_sub_cancel' hle]
      rw [heq, cycleGraph_dist_sub_step hm _ (by omega)]
      omega
    · have heq : u - cycleStep hm d = (u - cycleStep hm D) - cycleStep hm (d - D) := by
        rw [sub_sub, ← cycleStep_add hm D (d - D), Nat.add_sub_cancel' hle]
      rw [SimpleGraph.dist_comm, heq, cycleGraph_dist_sub_step hm _ (by omega)]
      omega

private lemma cycleGraph_offset_dist_opp_sign {m : ℕ} (hm : 3 ≤ m) (u : Fin m) {D d : ℕ}
    (hDd : 2 * (D + d) < m) :
    (cycleGraph m).dist (u + cycleStep hm d) (u - cycleStep hm D) = D + d ∧
    (cycleGraph m).dist (u - cycleStep hm d) (u + cycleStep hm D) = D + d := by
  have : NeZero m := ⟨by omega⟩
  refine ⟨?_, ?_⟩
  · have heq : u - cycleStep hm D = (u + cycleStep hm d) - cycleStep hm (D + d) := by
      rw [cycleStep_add hm D d, add_comm (cycleStep hm D), sub_add_eq_sub_sub, add_sub_cancel_right]
    rw [heq, cycleGraph_dist_sub_step hm _ (by omega)]
  · have heq : u + cycleStep hm D = (u - cycleStep hm d) + cycleStep hm (D + d) := by
      rw [cycleStep_add hm D d, add_comm (cycleStep hm D), ← add_assoc, sub_add_cancel]
    rw [heq, cycleGraph_dist_add_step hm _ (by omega)]

private lemma cycleStep_two_mul_ne_zero {m : ℕ} (hm : 3 ≤ m) {D : ℕ}
    (hDpos : 0 < D) (h2D : 2 * D < m) :
    ∀ u : Fin m, u - cycleStep hm D ≠ u + cycleStep hm D := by
  have : NeZero m := ⟨by omega⟩
  intro u hsub
  have h0 : cycleStep hm (2 * D) = 0 := by
    have h2 : (u + cycleStep hm D) - (u - cycleStep hm D) = 0 := sub_eq_zero.mpr hsub.symm
    have hadd : cycleStep hm (2 * D) = cycleStep hm D + cycleStep hm D := by
      rw [show 2 * D = D + D by omega, cycleStep_add hm D D]
    rw [hadd]
    calc cycleStep hm D + cycleStep hm D
        = (u + cycleStep hm D) - (u - cycleStep hm D) := by abel
      _ = 0 := h2
  have hval := congrArg Fin.val h0
  rw [cycleStep_val_of_lt hm h2D, Fin.val_zero] at hval
  omega

private lemma cycleGraph_closedBall_card_le {m : ℕ} (hm : 3 ≤ m) (z : Fin m) (R : ℕ) :
    (Finset.univ.filter fun y : Fin m ↦ (cycleGraph m).dist y z ≤ R).card ≤ 2 * R + 1 := by
  have : NeZero m := ⟨by omega⟩
  let S : Finset (Fin m) :=
    insert z ((Finset.Icc 1 R).image (fun d : ℕ ↦ z + cycleStep hm d) ∪
      (Finset.Icc 1 R).image (fun d : ℕ ↦ z - cycleStep hm d))
  have hsub : (Finset.univ.filter fun y : Fin m ↦ (cycleGraph m).dist y z ≤ R) ⊆ S := by
    intro y hy
    have hd : (cycleGraph m).dist z y ≤ R := by
      rw [SimpleGraph.dist_comm]; exact (Finset.mem_filter.mp hy).2
    rcases Nat.eq_zero_or_pos ((cycleGraph m).dist z y) with h0 | hpos
    · have hzy : z = y := ((preconnected_cycleGraph (n := m) z y).dist_eq_zero_iff).mp h0
      exact Finset.mem_insert.mpr (Or.inl hzy.symm)
    · have hmemIcc : (cycleGraph m).dist z y ∈ Finset.Icc 1 R :=
        Finset.mem_Icc.mpr ⟨hpos, hd⟩
      rcases cycleGraph_eq_add_or_sub_of_dist hm
        (rfl : (cycleGraph m).dist z y = (cycleGraph m).dist z y) with heq | heq
      · rw [heq]
        exact Finset.mem_insert_of_mem
          (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hmemIcc))
      · rw [heq]
        exact Finset.mem_insert_of_mem
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hmemIcc))
  have hIcc_card : (Finset.Icc 1 R).card = R := by simp
  calc (Finset.univ.filter fun y : Fin m ↦ (cycleGraph m).dist y z ≤ R).card
      ≤ S.card := Finset.card_le_card hsub
    _ ≤ ((Finset.Icc 1 R).image (fun d : ℕ ↦ z + cycleStep hm d) ∪
          (Finset.Icc 1 R).image (fun d : ℕ ↦ z - cycleStep hm d)).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ ((Finset.Icc 1 R).image (fun d : ℕ ↦ z + cycleStep hm d)).card +
          ((Finset.Icc 1 R).image (fun d : ℕ ↦ z - cycleStep hm d)).card + 1 :=
        Nat.add_le_add_right (Finset.card_union_le _ _) 1
    _ ≤ R + R + 1 := by
        gcongr
        · exact Finset.card_image_le.trans_eq hIcc_card
        · exact Finset.card_image_le.trans_eq hIcc_card
    _ = 2 * R + 1 := by omega

end DistanceAndCycles

/-! ### 2. Theorem 1.1: Duplicator Wins on Large Cycle Graphs -/

section CycleEFGame

/-- Inductive hypothesis `(IH_r)` after `r` innings in `Γ(C_m, C_k, n)`: for all played indices
`i, j : Fin r`, either `(cycleGraph m).dist (a i) (a j) = (cycleGraph k).dist (b i) (b j)` or
both pairs are `(n + 1 - r)`-far. -/
def CycleGameInvariant (m k n r : ℕ) (a : Fin r → Fin m) (b : Fin r → Fin k) : Prop :=
  ∀ i j : Fin r,
    (cycleGraph m).dist (a i) (a j) = (cycleGraph k).dist (b i) (b j) ∨
      (IsJFar (cycleGraph m) (n + 1 - r) (a i) (a j) ∧
        IsJFar (cycleGraph k) (n + 1 - r) (b i) (b j))

private lemma cycleGameInvariant_symm {m k n r : ℕ} {a : Fin r → Fin m} {b : Fin r → Fin k}
    (h : CycleGameInvariant m k n r a b) : CycleGameInvariant k m n r b a := fun i j ↦
  (h i j).imp Eq.symm And.symm

private lemma sameAtomicType_of_cycleGameInvariant {m k n : ℕ} (hm3 : 3 ≤ m) (hk3 : 3 ≤ k)
    {a : Fin n → Fin m} {b : Fin n → Fin k} (h : CycleGameInvariant m k n n a b) :
    @TauCeti.SameAtomicType Language.graph n (Fin m) (Fin k)
      (cycleGraph m).structure (cycleGraph k).structure _ a b := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero k := ⟨by omega⟩
  let := (cycleGraph m).structure; let := (cycleGraph k).structure
  have hconn_m : (cycleGraph m).Connected := ⟨preconnected_cycleGraph⟩
  have hconn_k : (cycleGraph k).Connected := ⟨preconnected_cycleGraph⟩
  have hpow2 : 2 ^ (n + 1 - n) = 2 := by rw [Nat.add_sub_cancel_left, pow_one]
  rw [SimpleGraph.sameAtomicType_iff]
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · rcases h i j with heq | ⟨hfar_m, hfar_k⟩
    · rw [← hconn_m.dist_eq_zero_iff, ← hconn_k.dist_eq_zero_iff, heq]
    · rw [isJFar_iff, hpow2] at hfar_m hfar_k
      exact iff_of_false
        (fun hij ↦ by rw [hij, SimpleGraph.dist_self] at hfar_m; omega)
        (fun hij ↦ by rw [hij, SimpleGraph.dist_self] at hfar_k; omega)
  · rcases h i j with heq | ⟨hfar_m, hfar_k⟩
    · rw [← (cycleGraph m).dist_eq_one_iff_adj, ← (cycleGraph k).dist_eq_one_iff_adj, heq]
    · rw [isJFar_iff, hpow2] at hfar_m hfar_k
      exact iff_of_false
        (fun hadj ↦ by rw [(cycleGraph m).dist_eq_one_iff_adj.mpr hadj] at hfar_m; omega)
        (fun hadj ↦ by rw [(cycleGraph k).dist_eq_one_iff_adj.mpr hadj] at hfar_k; omega)

private lemma nat_le_two_pow_pred {r : ℕ} (hr : 1 ≤ r) : r ≤ 2 ^ (r - 1) := by
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le hr
  simp only [Nat.add_sub_cancel_left]
  induction r' with
  | zero => norm_num
  | succ r' ih =>
    have hpow : 1 ≤ 2 ^ r' := Nat.one_le_two_pow
    rw [pow_succ']
    omega

private lemma fin_add_neg_eq_sub {m : ℕ} (hm : 3 ≤ m) (u v : Fin m) : u + -v = u - v := by
  have : NeZero m := ⟨by omega⟩
  exact (sub_eq_add_neg u v).symm

private def cycleSignedStep {m : ℕ} (hm : 3 ≤ m) (s : Bool) (d : ℕ) : Fin m :=
  if s then cycleStep hm d else -cycleStep hm d

private lemma cycleGraph_dist_add_signedStep {m : ℕ} (hm : 3 ≤ m) (u : Fin m) (s : Bool) {d : ℕ}
    (hd : 2 * d ≤ m) : (cycleGraph m).dist u (u + cycleSignedStep hm s d) = d := by
  cases s
  · simp only [cycleSignedStep, Bool.false_eq_true, ↓reduceIte]
    rw [fin_add_neg_eq_sub hm]
    exact cycleGraph_dist_sub_step hm u hd
  · simp only [cycleSignedStep, ↓reduceIte]
    exact cycleGraph_dist_add_step hm u hd

private lemma cycleGraph_eq_add_signedStep_of_dist {m : ℕ} (hm : 3 ≤ m) {u x : Fin m} {d : ℕ}
    (hd : (cycleGraph m).dist u x = d) : ∃ s : Bool, x = u + cycleSignedStep hm s d := by
  rcases cycleGraph_eq_add_or_sub_of_dist hm hd with hadd | hsub
  · exact ⟨true, by simp only [cycleSignedStep, ↓reduceIte]; exact hadd⟩
  · exact ⟨false, by
      simp only [cycleSignedStep, Bool.false_eq_true, ↓reduceIte]
      rw [fin_add_neg_eq_sub hm]
      exact hsub⟩

private lemma cycleGraph_signedStep_unique {m : ℕ} (hm : 3 ≤ m) {u : Fin m} {s₁ s₂ : Bool} {d : ℕ}
    (hd0 : 0 < d) (h2d : 2 * d < m)
    (heq : u + cycleSignedStep hm s₁ d = u + cycleSignedStep hm s₂ d) : s₁ = s₂ := by
  have hne := cycleStep_two_mul_ne_zero hm hd0 h2d u
  cases s₁ <;> cases s₂ <;>
    simp only [cycleSignedStep, Bool.false_eq_true, ↓reduceIte] at heq
  · rfl
  · rw [fin_add_neg_eq_sub hm] at heq
    exact absurd heq hne
  · rw [fin_add_neg_eq_sub hm] at heq
    exact absurd heq.symm hne
  · rfl

private lemma cycleGraph_dist_signedStep_pair {m : ℕ} (hm : 3 ≤ m) (u : Fin m) (s₁ s₂ : Bool)
    {D d : ℕ} (hDd : 2 * (D + d) < m) :
    (cycleGraph m).dist (u + cycleSignedStep hm s₁ d) (u + cycleSignedStep hm s₂ D) =
      if s₁ == s₂ then max D d - min D d else D + d := by
  cases s₁ <;> cases s₂ <;>
    simp only [cycleSignedStep, Bool.false_eq_true, ↓reduceIte,
      beq_self_eq_true, Bool.false_eq_true, beq_iff_eq]
  · rw [fin_add_neg_eq_sub hm, fin_add_neg_eq_sub hm]
    exact (cycleGraph_offset_dist_same_sign hm u hDd).2
  · rw [fin_add_neg_eq_sub hm]
    exact (cycleGraph_offset_dist_opp_sign hm u hDd).2
  · rw [fin_add_neg_eq_sub hm]
    exact (cycleGraph_offset_dist_opp_sign hm u hDd).1
  · exact (cycleGraph_offset_dist_same_sign hm u hDd).1

private lemma bool_beq_comm (a b : Bool) : (a == b) = (b == a) := by
  cases a <;> cases b <;> rfl

private lemma bool_beq_flip_iff (sa₀ sb₀ sa sb sx : Bool) (h : (sa₀ == sa) = (sb₀ == sb)) :
    (sx == sa) = ((sx != (sa₀ != sb₀)) == sb) := by
  cases sa₀ <;> cases sb₀ <;> cases sa <;> cases sb <;> cases sx <;> simp_all

private lemma bool_beq_ne_cases (a b c d : Bool) (h : (a == b) ≠ (c == d)) :
    ((a == b) = true ∧ (c == d) = false) ∨ ((a == b) = false ∧ (c == d) = true) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all

private lemma cycleGameInvariant_extend_two_le {m k n r : ℕ}
    (hm3 : 3 ≤ m) (hk3 : 3 ≤ k)
    (hmk : 2 ^ (n + 1) < min m k) (hr2 : 2 ≤ r) (hrn : r < n)
    {a : Fin r → Fin m} {b : Fin r → Fin k}
    (inv : CycleGameInvariant m k n r a b) (x : Fin m) :
    ∃ y : Fin k, CycleGameInvariant m k n (r + 1) (Fin.snoc a x) (Fin.snoc b y) := by
  classical
  have : NeZero m := ⟨by omega⟩
  have : NeZero k := ⟨by omega⟩
  have hm_gt : 2 ^ (n + 1) < m := lt_of_lt_of_le hmk (min_le_left _ _)
  have hk_gt : 2 ^ (n + 1) < k := lt_of_lt_of_le hmk (min_le_right _ _)
  have hconn_m : (cycleGraph m).Connected := ⟨preconnected_cycleGraph⟩
  have hconn_k : (cycleGraph k).Connected := ⟨preconnected_cycleGraph⟩
  let T : ℕ := n + 1 - r
  let T' : ℕ := n - r
  have hT_eq : T = T' + 1 := by omega
  have hT_le : T ≤ n - 1 := by omega
  have hpow_T : 2 ^ T ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) hT_le
  have hpow_T' : 2 ^ T' ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow_n1 : 2 ^ (n - 1) + 2 ^ (n - 1) = 2 ^ n := by
    rw [← two_mul, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hpow_n2 : 2 ^ n + 2 ^ n = 2 ^ (n + 1) := by rw [← two_mul, ← pow_succ']
  have hmain : ∃ y : Fin k, ∀ j : Fin r,
      (cycleGraph m).dist x (a j) = (cycleGraph k).dist y (b j) ∨
        (2 ^ T' < (cycleGraph m).dist x (a j) ∧ 2 ^ T' < (cycleGraph k).dist y (b j)) := by
    by_cases hnear : ∃ i₀ : Fin r, (cycleGraph m).dist x (a i₀) ≤ 2 ^ T'
    · obtain ⟨i₀, hi₀⟩ := hnear
      let d₀ := (cycleGraph m).dist x (a i₀)
      have hd₀_le : d₀ ≤ 2 ^ T' := hi₀
      have h2d₀_m : 2 * d₀ < m := by omega
      have h2d₀_k : 2 * d₀ < k := by omega
      have hx_dist : (cycleGraph m).dist (a i₀) x = d₀ := by rw [(cycleGraph m).dist_comm]
      obtain ⟨sx, hsx⟩ := cycleGraph_eq_add_signedStep_of_dist hm3 hx_dist
      let P_near : Prop := ∃ j₀ : Fin r,
        0 < (cycleGraph m).dist (a i₀) (a j₀) ∧ (cycleGraph m).dist (a i₀) (a j₀) ≤ 2 ^ T
      let flip : Bool :=
        if h : P_near then
          let j₀ := Classical.choose h
          let D₀ := (cycleGraph m).dist (a i₀) (a j₀)
          have hD₀_eq : D₀ = (cycleGraph k).dist (b i₀) (b j₀) := by
            rcases inv i₀ j₀ with heq | ⟨hfar, _⟩
            · exact heq
            · exact absurd hfar (not_lt_of_ge (Classical.choose_spec h).2)
          let sa₀ := Classical.choose (cycleGraph_eq_add_signedStep_of_dist hm3
            (rfl : (cycleGraph m).dist (a i₀) (a j₀) = D₀))
          let sb₀ := Classical.choose (cycleGraph_eq_add_signedStep_of_dist hk3 hD₀_eq.symm)
          sa₀ != sb₀
        else false
      let sy : Bool := sx != flip
      let y : Fin k := b i₀ + cycleSignedStep hk3 sy d₀
      refine ⟨y, fun j ↦ ?_⟩
      by_cases hjT : (cycleGraph m).dist (a i₀) (a j) ≤ 2 ^ T
      · left
        have hD_eq : (cycleGraph m).dist (a i₀) (a j) = (cycleGraph k).dist (b i₀) (b j) := by
          rcases inv i₀ j with heq | ⟨hfar, _⟩
          · exact heq
          · exact absurd hfar (not_lt_of_ge hjT)
        let D := (cycleGraph m).dist (a i₀) (a j)
        have hD_le : D ≤ 2 ^ T := hjT
        rcases Nat.eq_zero_or_pos D with hD0 | hDpos
        · have haj : a j = a i₀ := ((hconn_m.dist_eq_zero_iff).mp hD0).symm
          have hbj : b j = b i₀ := ((hconn_k.dist_eq_zero_iff).mp (hD_eq.symm.trans hD0)).symm
          rw [haj, hbj, (cycleGraph k).dist_comm]
          exact (cycleGraph_dist_add_signedStep hk3 (b i₀) sy (by omega)).symm
        · have hex : P_near := ⟨j, hDpos, hD_le⟩
          let j₀ := Classical.choose hex
          have hj₀_spec := Classical.choose_spec hex
          let D₀ := (cycleGraph m).dist (a i₀) (a j₀)
          have hD₀_pos : 0 < D₀ := hj₀_spec.1
          have hD₀_le : D₀ ≤ 2 ^ T := hj₀_spec.2
          have hD₀_eq : D₀ = (cycleGraph k).dist (b i₀) (b j₀) := by
            rcases inv i₀ j₀ with heq | ⟨hfar, _⟩
            · exact heq
            · exact absurd hfar (not_lt_of_ge hD₀_le)
          let sa₀ := Classical.choose (cycleGraph_eq_add_signedStep_of_dist hm3
            (rfl : (cycleGraph m).dist (a i₀) (a j₀) = D₀))
          let sb₀ := Classical.choose (cycleGraph_eq_add_signedStep_of_dist hk3 hD₀_eq.symm)
          have hsa₀ : a j₀ = a i₀ + cycleSignedStep hm3 sa₀ D₀ :=
            Classical.choose_spec (cycleGraph_eq_add_signedStep_of_dist hm3
              (rfl : (cycleGraph m).dist (a i₀) (a j₀) = D₀))
          have hsb₀ : b j₀ = b i₀ + cycleSignedStep hk3 sb₀ D₀ :=
            Classical.choose_spec (cycleGraph_eq_add_signedStep_of_dist hk3 hD₀_eq.symm)
          have hflip_eq : flip = (sa₀ != sb₀) := dite_eq_left hex
          obtain ⟨sa, hsa⟩ := cycleGraph_eq_add_signedStep_of_dist hm3
            (rfl : (cycleGraph m).dist (a i₀) (a j) = D)
          obtain ⟨sb, hsb⟩ := cycleGraph_eq_add_signedStep_of_dist hk3 hD_eq.symm
          have h2D₀D_m : 2 * (D₀ + D) < m := by omega
          have h2D₀D_k : 2 * (D₀ + D) < k := by omega
          have horient : (sa₀ == sa) = (sb₀ == sb) := by
            by_contra hne
            have hdist_m : (cycleGraph m).dist (a j₀) (a j) =
                if sa₀ == sa then max D₀ D - min D₀ D else D₀ + D := by
              rw [hsa₀, hsa, (cycleGraph m).dist_comm, bool_beq_comm]
              exact cycleGraph_dist_signedStep_pair hm3 (a i₀) sa sa₀ (by omega)
            have hdist_k : (cycleGraph k).dist (b j₀) (b j) =
                if sb₀ == sb then max D₀ D - min D₀ D else D₀ + D := by
              rw [hsb₀, hsb, (cycleGraph k).dist_comm, bool_beq_comm]
              exact cycleGraph_dist_signedStep_pair hk3 (b i₀) sb sb₀ (by omega)
            have hmax_ne : max D₀ D - min D₀ D ≠ D₀ + D := by dsimp only [D₀, D]; omega
            have hmax_le : max D₀ D - min D₀ D ≤ 2 ^ (n + 1 - r) := by
              change max D₀ D - min D₀ D ≤ 2 ^ T
              dsimp only [D₀, D]; omega
            rcases bool_beq_ne_cases sa₀ sa sb₀ sb hne with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · simp only [h1, ↓reduceIte] at hdist_m
              simp only [h2, Bool.false_eq_true, ↓reduceIte] at hdist_k
              rcases inv j₀ j with heq_jj | ⟨hfar_m, _⟩
              · exact hmax_ne (hdist_m.symm.trans (heq_jj.trans hdist_k))
              · rw [isJFar_iff, hdist_m] at hfar_m; omega
            · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hdist_m
              simp only [h2, ↓reduceIte] at hdist_k
              rcases inv j₀ j with heq_jj | ⟨_, hfar_k⟩
              · exact hmax_ne (hdist_k.symm.trans (heq_jj.symm.trans hdist_m))
              · rw [isJFar_iff, hdist_k] at hfar_k; omega
          have hsame_sign : (sx == sa) = (sy == sb) := by
            dsimp only [sy]
            rw [hflip_eq]
            exact bool_beq_flip_iff sa₀ sb₀ sa sb sx horient
          have h2Dd_m : 2 * (D + d₀) < m := by omega
          have h2Dd_k : 2 * (D + d₀) < k := by omega
          rw [hsx, hsa, hsb]
          dsimp only [y]
          rw [cycleGraph_dist_signedStep_pair hm3 (a i₀) sx sa h2Dd_m,
            cycleGraph_dist_signedStep_pair hk3 (b i₀) sy sb h2Dd_k, hsame_sign]
      · right
        push Not at hjT
        have hjT_k : 2 ^ T < (cycleGraph k).dist (b i₀) (b j) := by
          rcases inv i₀ j with heq | ⟨_, hfar⟩
          · exact heq ▸ hjT
          · exact hfar
        have hy_dist : (cycleGraph k).dist (b i₀) y = d₀ :=
          cycleGraph_dist_add_signedStep hk3 (b i₀) sy (by omega)
        have htri_m : (cycleGraph m).dist (a i₀) (a j) ≤
            (cycleGraph m).dist (a i₀) x + (cycleGraph m).dist x (a j) :=
          hconn_m.dist_triangle
        have htri_k : (cycleGraph k).dist (b i₀) (b j) ≤
            (cycleGraph k).dist (b i₀) y + (cycleGraph k).dist y (b j) :=
          hconn_k.dist_triangle
        have h2pow : 2 ^ T = 2 ^ T' + 2 ^ T' := by rw [hT_eq, pow_succ', two_mul]
        omega
    · push Not at hnear
      let bad : Finset (Fin k) :=
        Finset.univ.biUnion fun i : Fin r ↦
          Finset.univ.filter fun y : Fin k ↦ (cycleGraph k).dist y (b i) ≤ 2 ^ T'
      have hbad_lt : bad.card < (Finset.univ : Finset (Fin k)).card := by
        have hr_pow : r ≤ 2 ^ (r - 1) := nat_le_two_pow_pred (by omega)
        have h1_pow : 1 ≤ 2 ^ T' := Nat.one_le_two_pow
        have hmul : r * (2 * 2 ^ T' + 1) ≤ 3 * 2 ^ (n - 1) := by
          calc r * (2 * 2 ^ T' + 1)
              ≤ 2 ^ (r - 1) * (3 * 2 ^ T') := Nat.mul_le_mul hr_pow (by omega)
            _ = 3 * (2 ^ (r - 1) * 2 ^ T') := by ring
            _ = 3 * 2 ^ (r - 1 + T') := by rw [← pow_add]
            _ = 3 * 2 ^ (n - 1) := by congr 2; omega
        have h3_lt : 3 * 2 ^ (n - 1) < 2 ^ (n + 1) := by
          have : 2 ^ (n + 1) = 4 * 2 ^ (n - 1) := by
            rw [show n + 1 = 2 + (n - 1) by omega, pow_add]; norm_num
          have : 1 ≤ 2 ^ (n - 1) := Nat.one_le_two_pow
          omega
        calc bad.card
            ≤ ∑ i : Fin r, (Finset.univ.filter fun y : Fin k ↦
                (cycleGraph k).dist y (b i) ≤ 2 ^ T').card := Finset.card_biUnion_le
          _ ≤ ∑ _ : Fin r, (2 * 2 ^ T' + 1) :=
              Finset.sum_le_sum fun i _ ↦ cycleGraph_closedBall_card_le hk3 (b i) (2 ^ T')
          _ = r * (2 * 2 ^ T' + 1) := by simp
          _ < (Finset.univ : Finset (Fin k)).card := by
              rw [Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨y, hy_notMem⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
      refine ⟨y, fun j ↦ Or.inr ⟨hnear j, ?_⟩⟩
      by_contra hle
      push Not at hle
      exact hy_notMem.2 (Finset.mem_biUnion.mpr
        ⟨j, Finset.mem_univ j, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hle⟩⟩)
  obtain ⟨y, hy⟩ := hmain
  refine ⟨y, fun i j ↦ ?_⟩
  have hT'_eq : n + 1 - (r + 1) = T' := by omega
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · left; simp
  · rename_i j
    simpa only [Fin.snoc_last, Fin.snoc_castSucc, isJFar_iff, hT'_eq] using hy j
  · rename_i i
    simpa only [Fin.snoc_castSucc, Fin.snoc_last, SimpleGraph.dist_comm, isJFar_iff, hT'_eq]
      using hy i
  · rename_i i j
    simp only [Fin.snoc_castSucc]
    rcases inv i j with heq | ⟨hfar_m, hfar_k⟩
    · exact Or.inl heq
    · exact Or.inr ⟨hfar_m.anti (by omega), hfar_k.anti (by omega)⟩

private lemma cycleGameInvariant_extend {m k n r : ℕ}
    (hm3 : 3 ≤ m) (hk3 : 3 ≤ k)
    (hmk : 2 ^ (n + 1) < min m k) (hrn : r < n)
    {a : Fin r → Fin m} {b : Fin r → Fin k}
    (inv : CycleGameInvariant m k n r a b) (x : Fin m) :
    ∃ y : Fin k, CycleGameInvariant m k n (r + 1) (Fin.snoc a x) (Fin.snoc b y) := by
  have : NeZero m := ⟨by omega⟩
  have : NeZero k := ⟨by omega⟩
  have hk_gt : 2 ^ (n + 1) < k := lt_of_lt_of_le hmk (min_le_right _ _)
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · refine ⟨0, fun i j ↦ ?_⟩
    rw [Fin.eq_zero i, Fin.eq_zero j]
    left; simp
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr1) with rfl | hr2
    · by_cases hd : (cycleGraph m).dist x (a 0) ≤ 2 ^ (n - 1)
      · let d := (cycleGraph m).dist x (a 0)
        have h2d_k : 2 * d ≤ k := by
          have : 2 * 2 ^ (n - 1) ≤ 2 ^ (n + 1) := by
            rw [← pow_succ']
            exact Nat.pow_le_pow_right (by omega) (by omega)
          omega
        have hx_dist : (cycleGraph m).dist (a 0) x = d := by rw [(cycleGraph m).dist_comm]
        rcases cycleGraph_eq_add_or_sub_of_dist hm3 hx_dist with hadd | hsub
        · refine ⟨b 0 + cycleStep hk3 d, fun i j ↦ ?_⟩
          induction i using Fin.lastCases <;> induction j using Fin.lastCases
          · left; simp
          · rename_i j; rw [Fin.eq_zero j]
            left
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            rw [(cycleGraph k).dist_comm]
            exact (cycleGraph_dist_add_step hk3 (b 0) h2d_k).symm
          · rename_i i; rw [Fin.eq_zero i]
            left
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            rw [(cycleGraph m).dist_comm]
            exact (cycleGraph_dist_add_step hk3 (b 0) h2d_k).symm
          · rename_i i j; rw [Fin.eq_zero i, Fin.eq_zero j]
            left; simp
        · refine ⟨b 0 - cycleStep hk3 d, fun i j ↦ ?_⟩
          induction i using Fin.lastCases <;> induction j using Fin.lastCases
          · left; simp
          · rename_i j; rw [Fin.eq_zero j]
            left
            simp only [Fin.snoc_last, Fin.snoc_castSucc]
            rw [(cycleGraph k).dist_comm]
            exact (cycleGraph_dist_sub_step hk3 (b 0) h2d_k).symm
          · rename_i i; rw [Fin.eq_zero i]
            left
            simp only [Fin.snoc_castSucc, Fin.snoc_last]
            rw [(cycleGraph m).dist_comm]
            exact (cycleGraph_dist_sub_step hk3 (b 0) h2d_k).symm
          · rename_i i j; rw [Fin.eq_zero i, Fin.eq_zero j]
            left; simp
      · push Not at hd
        let y : Fin k := b 0 + cycleStep hk3 (2 ^ n)
        have hy_dist : (cycleGraph k).dist y (b 0) = 2 ^ n := by
          rw [SimpleGraph.dist_comm]
          exact cycleGraph_dist_add_step hk3 (b 0) (by rw [← pow_succ']; omega)
        have hpow_lt : 2 ^ (n - 1) < 2 ^ n :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        have hsub_n : n + 1 - (1 + 1) = n - 1 := by omega
        refine ⟨y, fun i j ↦ ?_⟩
        induction i using Fin.lastCases <;> induction j using Fin.lastCases
        · left; simp
        · rename_i j; rw [Fin.eq_zero j]
          right
          simp only [Fin.snoc_last, Fin.snoc_castSucc, isJFar_iff, hsub_n]
          exact ⟨hd, hy_dist ▸ hpow_lt⟩
        · rename_i i; rw [Fin.eq_zero i]
          right
          simp only [Fin.snoc_castSucc, Fin.snoc_last, isJFar_iff, hsub_n]
          rw [(cycleGraph m).dist_comm, (cycleGraph k).dist_comm]
          exact ⟨hd, hy_dist ▸ hpow_lt⟩
        · rename_i i j; rw [Fin.eq_zero i, Fin.eq_zero j]
          left; simp
    · exact cycleGameInvariant_extend_two_le hm3 hk3 hmk hr2 hrn inv x

private noncomputable def cycleEFStrategy {m k n : ℕ}
    (hm3 : 3 ≤ m) (hk3 : 3 ≤ k)
    (hmk : 2 ^ (n + 1) < min m k) :
    ∀ {rem r : ℕ}, r + rem = n → ∀ (a : Fin r → Fin m) (b : Fin r → Fin k),
      CycleGameInvariant m k n r a b →
      @TauCeti.EFStrategy Language.graph _ (Fin m) (Fin k)
        (cycleGraph m).structure (cycleGraph k).structure rem r a b
  | 0, r, hsum, a, b, inv => by
    subst hsum
    let := (cycleGraph m).structure; let := (cycleGraph k).structure
    exact .zero (sameAtomicType_of_cycleGameInvariant hm3 hk3 inv)
  | rem + 1, r, hsum, a, b, inv =>
    let := (cycleGraph m).structure; let := (cycleGraph k).structure
    have hrn : r < n := by omega
    have hsum' : (r + 1) + rem = n := by omega
    have hkm : 2 ^ (n + 1) < min k m := min_comm m k ▸ hmk
    have hforth := fun x ↦ Classical.choose_spec
      (cycleGameInvariant_extend hm3 hk3 hmk hrn inv x)
    have hback := fun y ↦ Classical.choose_spec
      (cycleGameInvariant_extend hk3 hm3 hkm hrn (cycleGameInvariant_symm inv) y)
    .succ (sameAtomicType_of_cycleGameInvariant hm3 hk3 (by
        have hle : r ≤ n := by omega
        intro i j
        rcases inv i j with heq | ⟨hm_far, hk_far⟩
        · exact Or.inl heq
        · exact Or.inr ⟨hm_far.anti (by omega), hk_far.anti (by omega)⟩))
      (fun x ↦ Classical.choose (cycleGameInvariant_extend hm3 hk3 hmk hrn inv x))
      (fun y ↦ Classical.choose
        (cycleGameInvariant_extend hk3 hm3 hkm hrn (cycleGameInvariant_symm inv) y))
      (fun x ↦ cycleEFStrategy hm3 hk3 hmk hsum' _ _ (hforth x))
      (fun y ↦ cycleEFStrategy hm3 hk3 hmk hsum' _ _ (cycleGameInvariant_symm (hback y)))

/-- **Theorem 1.1**: If `3 ≤ m`, `3 ≤ k`, and `2 ^ (n + 1) < min m k`, then
Duplicator has a winning strategy in the `n`-round Ehrenfeucht–Fraïssé game `Γ(C_m, C_k, n)`. -/
theorem duplicatorWins_cycleGraph {m k n : ℕ} (hm3 : 3 ≤ m) (hk3 : 3 ≤ k)
    (hmk : 2 ^ (n + 1) < min m k) :
    DuplicatorWins (SimpleGraph.cycleGraph m) (SimpleGraph.cycleGraph k) n :=
  ⟨cycleEFStrategy hm3 hk3 hmk (Nat.zero_add n) ![] ![] fun i ↦ i.elim0⟩

end CycleEFGame

/-! ### 3. Theorem 1.2: Subsequence Convergence via Diagonalization -/

section SubsequenceConvergence

private def graphTermToNat {β : Type*} (e : β → ℕ) : Language.graph.Term β → ℕ
  | .var x => e x
  | .func f _ => isEmptyElim f

private lemma graphTermToNat_injective {β : Type*} {e : β → ℕ} (he : Function.Injective e) :
    Function.Injective (graphTermToNat e)
  | .var _, .var _, h => congrArg Term.var (he h)
  | .func f _, _, _ => isEmptyElim f
  | _, .func f _, _ => isEmptyElim f

private def emptySumFinToNat (n : ℕ) : Empty ⊕ Fin n → ℕ
  | .inl x => x.elim
  | .inr i => i.val

private lemma emptySumFinToNat_injective (n : ℕ) : Function.Injective (emptySumFinToNat n)
  | .inl x, _, _ => x.elim
  | _, .inl x, _ => x.elim
  | .inr _i, .inr _j, h => congrArg Sum.inr (Fin.ext h)

private def graphFormulaToNat : ∀ {n : ℕ}, Language.graph.BoundedFormula Empty n → ℕ
  | _, .falsum => 0
  | n, .equal t₁ t₂ =>
    Nat.pair 1 (Nat.pair (graphTermToNat (emptySumFinToNat n) t₁)
      (graphTermToNat (emptySumFinToNat n) t₂)) + 1
  | n, .rel (l := 2) .adj ts =>
    Nat.pair 2 (Nat.pair (graphTermToNat (emptySumFinToNat n) (ts 0))
      (graphTermToNat (emptySumFinToNat n) (ts 1))) + 1
  | _, .rel (l := 0) r _ => by cases r
  | _, .rel (l := 1) r _ => by cases r
  | _, .rel (l := _ + 3) r _ => by cases r
  | _, .imp φ ψ => Nat.pair 3 (Nat.pair (graphFormulaToNat φ) (graphFormulaToNat ψ)) + 1
  | _, .all φ => Nat.pair 4 (graphFormulaToNat φ) + 1

private lemma graphFormulaToNat_injective :
    ∀ {n : ℕ}, Function.Injective (@graphFormulaToNat n)
  | _, .falsum, .falsum, _ => rfl
  | n, .equal _ _, .equal _ _, h => by
    simp only [graphFormulaToNat, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
    have ht := graphTermToNat_injective (emptySumFinToNat_injective n)
    rw [ht h.2.1, ht h.2.2]
  | n, .rel (l := 2) .adj ts₁, .rel (l := 2) .adj ts₂, h => by
    simp only [graphFormulaToNat, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
    have ht := graphTermToNat_injective (emptySumFinToNat_injective n)
    congr 1
    funext i
    fin_cases i
    · exact ht h.2.1
    · exact ht h.2.2
  | _, .rel (l := 0) r _, _, _ => by cases r
  | _, .rel (l := 1) r _, _, _ => by cases r
  | _, .rel (l := _ + 3) r _, _, _ => by cases r
  | _, _, .rel (l := 0) r _, _ => by cases r
  | _, _, .rel (l := 1) r _, _ => by cases r
  | _, _, .rel (l := _ + 3) r _, _ => by cases r
  | _, .imp _ _, .imp _ _, h => by
    simp only [graphFormulaToNat, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
    rw [graphFormulaToNat_injective h.2.1, graphFormulaToNat_injective h.2.2]
  | _, .all _, .all _, h => by
    simp only [graphFormulaToNat, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
    rw [graphFormulaToNat_injective h.2]
  | _, .falsum, .equal _ _, h | _, .falsum, .rel (l := 2) .adj _, h
  | _, .falsum, .imp _ _, h | _, .falsum, .all _, h
  | _, .equal _ _, .falsum, h | _, .rel (l := 2) .adj _, .falsum, h
  | _, .imp _ _, .falsum, h | _, .all _, .falsum, h => by
    simp [graphFormulaToNat] at h
  | _, .equal _ _, .rel (l := 2) .adj _, h | _, .equal _ _, .imp _ _, h
  | _, .equal _ _, .all _, h | _, .rel (l := 2) .adj _, .equal _ _, h
  | _, .rel (l := 2) .adj _, .imp _ _, h | _, .rel (l := 2) .adj _, .all _, h
  | _, .imp _ _, .equal _ _, h | _, .imp _ _, .rel (l := 2) .adj _, h
  | _, .imp _ _, .all _, h | _, .all _, .equal _ _, h
  | _, .all _, .rel (l := 2) .adj _, h | _, .all _, .imp _ _, h => by
    simp only [graphFormulaToNat, Nat.add_right_cancel_iff, Nat.pair_eq_pair] at h
    omega

private lemma exists_surjective_graph_sentence :
    ∃ φ : ℕ → Language.graph.Sentence, Function.Surjective φ := by
  have : Countable Language.graph.Sentence :=
    Function.Injective.countable (graphFormulaToNat_injective (n := 0))
  have : Nonempty Language.graph.Sentence := ⟨⊥⟩
  exact exists_surjective_nat Language.graph.Sentence

private noncomputable def nthPred (P : ℕ → Prop) (hinf : Set.Infinite {n : ℕ | P n}) : ℕ → ℕ
  | 0 => Classical.choose hinf.nonempty
  | i + 1 => Classical.choose (hinf.exists_gt (nthPred P hinf i))

private lemma nthPred_strictMono (P : ℕ → Prop) (hinf : Set.Infinite {n : ℕ | P n}) :
    StrictMono (nthPred P hinf) :=
  strictMono_nat_of_lt_succ fun i ↦
    (Classical.choose_spec (hinf.exists_gt (nthPred P hinf i))).2

private lemma nthPred_mem (P : ℕ → Prop) (hinf : Set.Infinite {n : ℕ | P n}) :
    ∀ i : ℕ, P (nthPred P hinf i)
  | 0 => Classical.choose_spec hinf.nonempty
  | i + 1 => (Classical.choose_spec (hinf.exists_gt (nthPred P hinf i))).1

private lemma exists_subseq_prop_const (P : ℕ → Prop) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ i j : ℕ, (P (g i) ↔ P (g j)) := by
  by_cases hinf : Set.Infinite {n : ℕ | P n}
  · exact ⟨nthPred P hinf, nthPred_strictMono P hinf,
      fun i j ↦ iff_of_true (nthPred_mem P hinf i) (nthPred_mem P hinf j)⟩
  · rw [Set.not_infinite] at hinf
    obtain ⟨N, hN⟩ := hinf.bddAbove
    refine ⟨fun i ↦ N + 1 + i, fun i j hij ↦ by dsimp only; omega, fun i j ↦ ?_⟩
    have hni : ¬ P (N + 1 + i) := fun hp ↦ by have := hN hp; omega
    have hnj : ¬ P (N + 1 + j) := fun hp ↦ by have := hN hp; omega
    exact iff_of_false hni hnj

private noncomputable def diagSubseqChain (P : ℕ → ℕ → Prop) : ℕ → (ℕ → ℕ)
  | 0 => id
  | k + 1 =>
    let prev := diagSubseqChain P k
    prev ∘ Classical.choose (exists_subseq_prop_const fun i ↦ P k (prev i))

private lemma diagSubseqChain_strictMono (P : ℕ → ℕ → Prop) :
    ∀ k : ℕ, StrictMono (diagSubseqChain P k)
  | 0 => strictMono_id
  | k + 1 =>
    (diagSubseqChain_strictMono P k).comp
      (Classical.choose_spec (exists_subseq_prop_const fun i ↦ P k (diagSubseqChain P k i))).1

private lemma diagSubseqChain_le_succ (P : ℕ → ℕ → Prop) (k i : ℕ) :
    diagSubseqChain P k i ≤ diagSubseqChain P (k + 1) i :=
  (diagSubseqChain_strictMono P k).monotone
    ((Classical.choose_spec
      (exists_subseq_prop_const fun r ↦ P k (diagSubseqChain P k r))).1.id_le i)

private lemma diagSubseqChain_mono_level (P : ℕ → ℕ → Prop) {k l : ℕ} (hkl : k ≤ l) (i : ℕ) :
    diagSubseqChain P k i ≤ diagSubseqChain P l i := by
  induction l with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact le_rfl
  | succ l ih =>
    rcases eq_or_lt_of_le hkl with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.le_of_lt_succ hlt)).trans (diagSubseqChain_le_succ P l i)

private lemma diagSubseqChain_le_mem_range (P : ℕ → ℕ → Prop) {k l : ℕ} (hkl : k ≤ l) (i : ℕ) :
    ∃ j : ℕ, diagSubseqChain P l i = diagSubseqChain P k j := by
  induction l generalizing i with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact ⟨i, rfl⟩
  | succ l ih =>
    rcases eq_or_lt_of_le hkl with rfl | hlt
    · exact ⟨i, rfl⟩
    · exact ih (Nat.le_of_lt_succ hlt) _

private lemma diagSubseqChain_const (P : ℕ → ℕ → Prop) (k i j : ℕ) :
    P k (diagSubseqChain P (k + 1) i) ↔ P k (diagSubseqChain P (k + 1) j) :=
  (Classical.choose_spec (exists_subseq_prop_const fun r ↦ P k (diagSubseqChain P k r))).2 i j

/-- **Theorem 1.2**: Every sequence of graphs `(G m)` admits a
strictly increasing subsequence `(G (m i))` such that for every `n`, Duplicator wins
`Γ(G (m i), G (m j), n)` whenever `min (m i) (m j)` is sufficiently large. -/
theorem exists_subseq_duplicatorWins {V : ℕ → Type*} (G : ∀ m : ℕ, SimpleGraph (V m)) :
    ∃ m : ℕ → ℕ, StrictMono m ∧
      ∀ n : ℕ, ∃ K : ℕ, ∀ i j : ℕ, K < min (m i) (m j) →
        DuplicatorWins (G (m i)) (G (m j)) n := by
  classical
  obtain ⟨φ, hφ_surj⟩ := exists_surjective_graph_sentence
  let P : ℕ → ℕ → Prop := fun k r ↦
    @Sentence.Realize Language.graph (V r) (G r).structure (φ k)
  let m : ℕ → ℕ := fun i ↦ diagSubseqChain P i i
  have hm_mono : StrictMono m := by
    intro i j hij
    obtain ⟨j', hj'⟩ := diagSubseqChain_le_mem_range P hij.le j
    have hjj' : j ≤ j' := (diagSubseqChain_strictMono P i).le_iff_le.mp
      (hj' ▸ diagSubseqChain_mono_level P hij.le j)
    dsimp only [m]
    rw [hj']
    exact diagSubseqChain_strictMono P i (lt_of_lt_of_le hij hjj')
  have hstab : ∀ ψ : Language.graph.Sentence, ∃ N : ℕ, ∀ i j : ℕ, N ≤ i → N ≤ j →
      (@Sentence.Realize Language.graph (V (m i)) (G (m i)).structure ψ ↔
        @Sentence.Realize Language.graph (V (m j)) (G (m j)).structure ψ) := by
    intro ψ
    obtain ⟨k, rfl⟩ := hφ_surj ψ
    refine ⟨k + 1, fun i j hi hj ↦ ?_⟩
    obtain ⟨i', hi'⟩ := diagSubseqChain_le_mem_range P hi i
    obtain ⟨j', hj'⟩ := diagSubseqChain_le_mem_range P hj j
    change P k (diagSubseqChain P i i) ↔ P k (diagSubseqChain P j j)
    rw [hi', hj']
    exact diagSubseqChain_const P k i' j'
  refine ⟨m, hm_mono, fun n ↦ ?_⟩
  have : Finite (Σ l, Language.graph.Relations l) :=
    Finite.of_injective (fun _ : Σ l, Language.graph.Relations l ↦ ())
      (by rintro ⟨_, ⟨⟩⟩ ⟨_, ⟨⟩⟩ _; rfl)
  let : Fintype (Language.graph.HintikkaCode n 0) := Fintype.ofFinite _
  let F : Finset Language.graph.Sentence :=
    Finset.univ.image fun c : Language.graph.HintikkaCode n 0 ↦
      (c.toFormula : Language.graph.Sentence)
  let N : ℕ := F.sup fun ψ ↦ Classical.choose (hstab ψ)
  refine ⟨m N, fun i j hij ↦ ?_⟩
  have hi_gt : N < i := hm_mono.lt_iff_lt.mp (lt_of_lt_of_le hij (min_le_left _ _))
  have hj_gt : N < j := hm_mono.lt_iff_lt.mp (lt_of_lt_of_le hij (min_le_right _ _))
  let c : Language.graph.HintikkaCode n 0 :=
    @Language.hintikkaCode Language.graph _ (V (m i)) (G (m i)).structure n 0 Fin.elim0
  have hc_mem : (c.toFormula : Language.graph.Sentence) ∈ F :=
    Finset.mem_image_of_mem _ (Finset.mem_univ c)
  have hN_le : Classical.choose (hstab c.toFormula) ≤ N :=
    Finset.le_sup (f := fun ψ ↦ Classical.choose (hstab ψ)) hc_mem
  have hagree := (Classical.choose_spec (hstab c.toFormula)) i j (le_trans hN_le hi_gt.le)
    (le_trans hN_le hj_gt.le)
  have hreal_i : @Sentence.Realize Language.graph (V (m i)) (G (m i)).structure c.toFormula := by
    let := (G (m i)).structure
    dsimp only [Sentence.Realize, Formula.Realize]
    convert (Language.HintikkaCode.realize_toFormula_iff_hintikkaCode_eq c Fin.elim0).mpr rfl
  have hreal_j : @Sentence.Realize Language.graph (V (m j)) (G (m j)).structure c.toFormula :=
    hagree.mp hreal_i
  have hcode_j :
      @Language.hintikkaCode Language.graph _ (V (m j)) (G (m j)).structure n 0 Fin.elim0 = c := by
    let := (G (m j)).structure
    refine (Language.HintikkaCode.realize_toFormula_iff_hintikkaCode_eq c Fin.elim0).mp ?_
    dsimp only [Sentence.Realize, Formula.Realize] at hreal_j
    convert hreal_j
  have hbf : @TauCeti.BFEquiv Language.graph _ (V (m i)) (V (m j))
      (G (m i)).structure (G (m j)).structure (n : Ordinal.{0}) 0 Fin.elim0 Fin.elim0 :=
    (@Language.hintikkaCode_eq_iff_bfEquiv Language.graph _ (V (m i)) (V (m j))
      (G (m i)).structure (G (m j)).structure n 0 Fin.elim0 Fin.elim0).mp hcode_j.symm
  refine (duplicatorWins_iff_forall_sentence (G (m i)) (G (m j)) n).mpr fun ψ hψ ↦ ?_
  dsimp only [Sentence.Realize, Formula.Realize]
  convert (TauCeti.BFEquiv.boundedRankEquiv hbf) ψ hψ

end SubsequenceConvergence

end Papers.arxiv_2511_07456
