module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Shafi Alshammari, Sergey Kitaev,
   Artem Pyatkin, "On the representation number of grid graphs and cylindric grid graphs",
   arXiv:2507.16469 (arXiv:2507.16469v1), https://arxiv.org/abs/2507.16469v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2507_16469.Defs

import Papers.arxiv_2507_16469.LowerBounds
import Papers.arxiv_2507_16469.GridUpper
import Papers.arxiv_2507_16469.CylindricThree
import Papers.arxiv_2507_16469.CylindricGeneral

/-!
# Exact Representation Numbers of Grid, Cylindric, Ladder, Prism, and Toroidal Graphs

This module combines the lower bounds (`LowerBounds`) and explicit 3-uniform constructions
(`GridUpper`, `CylindricThree`, `CylindricGeneral`) to determine exact word-representation numbers
for *On the representation number of grid graphs and cylindric grid graphs* (`arXiv:2507.16469v1`)
by Nawaf Shafi Alshammari, Sergey Kitaev, and Artem Pyatkin:

- Exact representation number $\mathcal{R}(\mathrm{Gr}_{m,n}) = 3$ for all $m, n \ge 3$ (and for
  `Combinatorics.Grid.rectGridGraph m n`).
- Unified 3-representability of $\mathrm{CGr}_{m,n}$ for all $m \ge 0, n \ge 3$, exact
  representation numbers $\mathcal{R}(\mathrm{Pr}_n) = 3$ for $n \ge 3$ and
  $\mathcal{R}(\mathrm{CGr}_{m,n}) = 3$ for $m \ge 2, n \ge 3$.
- Small-case benchmarks $\mathcal{R}(P_n) = \mathcal{R}(\mathrm{Gr}_{1,n}) = 2$ ($n \ge 3$),
  $\mathcal{R}(C_3) = \mathcal{R}(\mathrm{CGr}_{1,3}) = 1$,
  $\mathcal{R}(C_n) = \mathcal{R}(\mathrm{CGr}_{1,n}) = 2$ ($n \ge 4$), and
  $\mathcal{R}(\mathrm{Gr}_{2,n}) = 2$ ($n \ge 2$), together with the exact toroidal values
  $\mathcal{R}(\mathrm{TGr}_{3,3}) = \mathcal{R}(\mathrm{TGr}_{3,4}) = 3$ and concrete
  non-vacuity benchmarks.

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

namespace Papers.arxiv_2507_16469

open SimpleGraph

/-! ### Main Theorems for Grid and Cylindric Grid Graphs -/

/-- For all $m, n \ge 3$, the $m \times n$ grid graph $\mathrm{Gr}_{m,n}$ has representation
number `3`. -/
theorem repNumber_gridGraph {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (gridGraph m n).repNumber = 3 :=
  repNumber_eq_of_isKRepresentable (isKRepresentable_gridGraph_three hn)
    (three_le_repNumber_gridGraph hm hn)

/-- For all $m, n \ge 3$, `Combinatorics.Grid.rectGridGraph m n` has representation
number `3`. -/
theorem repNumber_rectGridGraph {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (Combinatorics.Grid.rectGridGraph m n).repNumber = 3 := by
  rw [← gridGraph_eq_rectGridGraph]
  exact repNumber_gridGraph hm hn

/-- Every $m \times n$ cylindric grid graph $\mathrm{CGr}_{m,n}$ with $n \ge 3$ is
$3$-word-representable. -/
theorem isKRepresentable_cylindricGridGraph_of_three_le {m n : ℕ} (hn : 3 ≤ n) :
    (cylindricGridGraph m n).IsKRepresentable 3 := by
  cases m with
  | zero =>
    rw [isKRepresentable_iff_count]
    refine ⟨by omega, [], fun v ↦ Fin.elim0 v.1, ?_⟩
    rw [represents_def]
    exact ⟨fun v ↦ Fin.elim0 v.1, fun {x} _ ↦ Fin.elim0 x.1⟩
  | succ m =>
    rcases eq_or_lt_of_le hn with rfl | hn4
    · exact isKRepresentable_cylindricGridGraph_three_col (by omega)
    · exact isKRepresentable_cylindricGridGraph_three (by omega) hn4

/-- For every $n \ge 3$, the prism graph $\mathrm{Pr}_n$ has representation number `3`. -/
theorem repNumber_prismGraph {n : ℕ} (hn : 3 ≤ n) : (prismGraph n).repNumber = 3 :=
  repNumber_eq_of_isKRepresentable (isKRepresentable_cylindricGridGraph_of_three_le hn)
    (three_le_repNumber_prismGraph hn)

/-- For all $m \ge 2$ and $n \ge 3$, the $m \times n$ cylindric grid graph $\mathrm{CGr}_{m,n}$
has representation number `3`. -/
theorem repNumber_cylindricGridGraph_of_two_le {m n : ℕ} (hm : 2 ≤ m) (hn : 3 ≤ n) :
    (cylindricGridGraph m n).repNumber = 3 :=
  repNumber_eq_of_isKRepresentable (isKRepresentable_cylindricGridGraph_of_three_le hn)
    (three_le_repNumber_cylindricGridGraph hm hn)

/-- For all $m, n \ge 3$, the $m \times n$ cylindric grid graph $\mathrm{CGr}_{m,n}$ has
representation number `3`. -/
theorem repNumber_cylindricGridGraph {m n : ℕ} (hm : 3 ≤ m) (hn : 3 ≤ n) :
    (cylindricGridGraph m n).repNumber = 3 :=
  repNumber_cylindricGridGraph_of_two_le (by omega) hn

/-! ### Lower-Bound Helper for Non-Complete Graphs -/

private lemma two_le_repNumber_of_non_adj {V : Type*} {G : SimpleGraph V}
    {x y : V} (hne : x ≠ y) (hnadj : ¬ G.Adj x y) : 2 ≤ G.repNumber := by
  rw [le_repNumber_iff]
  intro k hk
  have hkpos : 0 < k := hk.pos
  have hne1 : k ≠ 1 := by
    rintro rfl
    have htop : G = ⊤ := hk.eq_top_of_one
    exact hnadj (by rw [htop]; exact hne)
  exact_mod_cast (by omega : 2 ≤ k)

/-! ### Path Graph Benchmark ($n \ge 3$) -/

private def pathTwoMid (n : ℕ) (hn : 3 ≤ n) : ℕ → List (Fin n)
  | 0 => [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩]
  | m + 1 =>
    pathTwoMid n hn m ++
      if hm : m + 2 < n then [⟨m + 2, hm⟩, ⟨m + 1, by omega⟩] else []

private lemma pathTwoMid_zero {n : ℕ} (hn : 3 ≤ n) :
    pathTwoMid n hn 0 = [⟨0, by omega⟩, ⟨1, by omega⟩, ⟨0, by omega⟩] :=
  rfl

private lemma pathTwoMid_succ {n : ℕ} (hn : 3 ≤ n) {m : ℕ} (hm : m + 1 ≤ n - 2) :
    pathTwoMid n hn (m + 1) =
      pathTwoMid n hn m ++ [⟨m + 2, by omega⟩, ⟨m + 1, by omega⟩] := by
  simp [pathTwoMid, show m + 2 < n by omega]

private lemma length_pathTwoMid {n : ℕ} (hn : 3 ≤ n) :
    ∀ {m : ℕ}, m ≤ n - 2 → (pathTwoMid n hn m).length = 2 * m + 3
  | 0, _ => rfl
  | m + 1, hm => by
    rw [pathTwoMid_succ hn hm, List.length_append, length_pathTwoMid hn (by omega)]
    simp
    omega

private lemma count_pathTwoMid {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    ∀ {m : ℕ}, m ≤ n - 2 →
      (pathTwoMid n hn m).count v =
        if v.val ≤ m then 2 else if v.val = m + 1 then 1 else 0
  | 0, _ => by
    rw [pathTwoMid_zero]
    simp only [List.count_cons, List.count_nil, Fin.ext_iff, beq_iff_eq]
    split_ifs <;> omega
  | m + 1, hm => by
    rw [pathTwoMid_succ hn hm, List.count_append, count_pathTwoMid hn v (by omega)]
    simp only [List.count_cons, List.count_nil, Fin.ext_iff, beq_iff_eq]
    split_ifs <;> omega

private lemma occPos_pathTwoMid_zero {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    ∀ {m : ℕ}, m ≤ n - 2 → v.val ≤ m + 1 →
      occPos (pathTwoMid n hn m) v 0 = if v.val = 0 then 0 else 2 * v.val - 1
  | 0, _, hv => by
    rw [pathTwoMid_zero]
    rcases (by omega : v.val = 0 ∨ v.val = 1) with hv0 | hv1
    · have hv' : v = ⟨0, by omega⟩ := Fin.ext hv0
      rw [hv']
      simp [occPos_cons_zero]
    · have hv' : v = ⟨1, by omega⟩ := Fin.ext hv1
      have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
      rw [hv']
      simp [occPos_cons_ne hne, occPos_cons_zero]
  | m + 1, hm, hv => by
    rw [pathTwoMid_succ hn hm]
    rcases (by omega : v.val ≤ m + 1 ∨ v.val = m + 2) with hle | heq
    · have hcnt : 0 < (pathTwoMid n hn m).count v := by
        rw [count_pathTwoMid hn v (by omega)]
        split_ifs <;> omega
      rw [occPos_append_left hcnt]
      exact occPos_pathTwoMid_zero hn v (by omega) hle
    · have hcnt : (pathTwoMid n hn m).count v = 0 := by
        rw [count_pathTwoMid hn v (by omega)]
        split_ifs <;> omega
      have hv' : v = ⟨m + 2, by omega⟩ := Fin.ext heq
      rw [occPos_append_right (by omega), length_pathTwoMid hn (by omega), hcnt,
        Nat.sub_zero]
      simp only [heq]
      rw [hv', occPos_cons_zero]
      split_ifs <;> omega

private lemma occPos_pathTwoMid_one {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    ∀ {m : ℕ}, m ≤ n - 2 → v.val ≤ m →
      occPos (pathTwoMid n hn m) v 1 = if v.val = 0 then 2 else 2 * v.val + 2
  | 0, _, hv => by
    rw [pathTwoMid_zero]
    have hv0 : v.val = 0 := by omega
    have hv' : v = ⟨0, by omega⟩ := Fin.ext hv0
    have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
    rw [hv']
    simp [occPos_cons_succ, occPos_cons_ne hne, occPos_cons_zero]
  | m + 1, hm, hv => by
    rw [pathTwoMid_succ hn hm]
    rcases (by omega : v.val ≤ m ∨ v.val = m + 1) with hle | heq
    · have hcnt : 1 < (pathTwoMid n hn m).count v := by
        rw [count_pathTwoMid hn v (by omega)]
        split_ifs; omega
      rw [occPos_append_left hcnt]
      exact occPos_pathTwoMid_one hn v (by omega) hle
    · have hcnt : (pathTwoMid n hn m).count v = 1 := by
        rw [count_pathTwoMid hn v (by omega)]
        split_ifs <;> omega
      have hne : (⟨m + 2, by omega⟩ : Fin n) ≠ v := by simp [Fin.ext_iff]; omega
      have heqv : (⟨m + 1, by omega⟩ : Fin n) = v := Fin.ext heq.symm
      rw [occPos_append_right (by omega), length_pathTwoMid hn (by omega), hcnt,
        Nat.sub_self, occPos_cons_ne hne, heqv, occPos_cons_zero]
      split_ifs <;> omega

private def pathTwoWord (n : ℕ) (hn : 3 ≤ n) : List (Fin n) :=
  pathTwoMid n hn (n - 2) ++ [⟨n - 1, by omega⟩]

private lemma count_pathTwoWord {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    (pathTwoWord n hn).count v = 2 := by
  rw [pathTwoWord, List.count_append, count_pathTwoMid hn v le_rfl]
  simp only [List.count_cons, List.count_nil, Fin.ext_iff, beq_iff_eq]
  split_ifs <;> omega

private lemma occPos_pathTwoWord_zero {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    occPos (pathTwoWord n hn) v 0 = if v.val = 0 then 0 else 2 * v.val - 1 := by
  rw [pathTwoWord]
  have hcnt : 0 < (pathTwoMid n hn (n - 2)).count v := by
    rw [count_pathTwoMid hn v le_rfl]
    split_ifs <;> omega
  rw [occPos_append_left hcnt]
  exact occPos_pathTwoMid_zero hn v le_rfl (by omega)

private lemma occPos_pathTwoWord_one {n : ℕ} (hn : 3 ≤ n) (v : Fin n) :
    occPos (pathTwoWord n hn) v 1 =
      if v.val = 0 then 2 else if v.val ≤ n - 2 then 2 * v.val + 2 else 2 * n - 1 := by
  rw [pathTwoWord]
  rcases (by omega : v.val ≤ n - 2 ∨ v.val = n - 1) with hle | heq
  · have hcnt : 1 < (pathTwoMid n hn (n - 2)).count v := by
      rw [count_pathTwoMid hn v le_rfl]
      split_ifs; omega
    rw [occPos_append_left hcnt, occPos_pathTwoMid_one hn v le_rfl hle]
    split_ifs <;> omega
  · have hcnt : (pathTwoMid n hn (n - 2)).count v = 1 := by
      rw [count_pathTwoMid hn v le_rfl]
      split_ifs <;> omega
    have hv' : v = ⟨n - 1, by omega⟩ := Fin.ext heq
    rw [occPos_append_right (by omega), length_pathTwoMid hn le_rfl, hcnt,
      Nat.sub_self, hv', occPos_cons_zero]
    dsimp only
    split_ifs <;> omega

private lemma represents_pathTwoWord {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.pathGraph n).Represents (pathTwoWord n hn) := by
  rw [represents_def]
  refine ⟨fun v ↦ List.count_pos_iff.mp (by rw [count_pathTwoWord hn]; omega), fun {x y} hxy ↦ ?_⟩
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hlt' : x.val < y.val := hlt
    rw [alternatesIn_iff_occPos_two (count_pathTwoWord hn x) (count_pathTwoWord hn y),
      pathGraph_adj, occPos_pathTwoWord_zero hn x, occPos_pathTwoWord_zero hn y,
      occPos_pathTwoWord_one hn x, occPos_pathTwoWord_one hn y]
    split_ifs <;> omega
  · exact absurd rfl hxy
  · have hgt' : y.val < x.val := hgt
    rw [alternatesIn_comm,
      alternatesIn_iff_occPos_two (count_pathTwoWord hn y) (count_pathTwoWord hn x),
      pathGraph_adj, occPos_pathTwoWord_zero hn y, occPos_pathTwoWord_zero hn x,
      occPos_pathTwoWord_one hn y, occPos_pathTwoWord_one hn x]
    split_ifs <;> omega

/-- For every $n \ge 3$, the path graph $P_n$ has representation number `2`. -/
theorem repNumber_pathGraph {n : ℕ} (hn : 3 ≤ n) :
    (SimpleGraph.pathGraph n).repNumber = 2 := by
  refine repNumber_eq_of_isKRepresentable (k := 2) ?_ ?_
  · rw [isKRepresentable_iff_count]
    exact ⟨by omega, pathTwoWord n hn, count_pathTwoWord hn, represents_pathTwoWord hn⟩
  · refine two_le_repNumber_of_non_adj
      (x := ⟨0, by omega⟩) (y := ⟨2, by omega⟩) (by simp [Fin.ext_iff]) ?_
    rw [pathGraph_adj]
    dsimp only
    omega

/-- For every $n \ge 3$, the $1 \times n$ grid graph $\mathrm{Gr}_{1,n}$ has representation
number `2`. -/
theorem repNumber_gridGraph_one {n : ℕ} (hn : 3 ≤ n) :
    (gridGraph 1 n).repNumber = 2 := by
  rw [repNumber_congr (gridGraphOneIso n)]
  exact repNumber_pathGraph hn

/-! ### Cycle Graph Benchmarks ($n = 3$ and $n \ge 4$) -/

private lemma cycleGraph_adj_lt_iff {n : ℕ} (hn : 3 ≤ n) {a b : Fin n} (hab : a < b) :
    (SimpleGraph.cycleGraph n).Adj a b ↔
      a.val + 1 = b.val ∨ (a.val = 0 ∧ b.val = n - 1) := by
  have hab' : a.val < b.val := hab
  have h1 : (b - a).val = b.val - a.val := Fin.sub_val_of_le hab.le
  have h2 : (a - b).val = n - b.val + a.val := by
    rw [Fin.coe_sub_iff_lt.mpr hab]
    omega
  rw [cycleGraph_adj', h1, h2]
  omega

private def cycleTwoMid (n : ℕ) (hn : 4 ≤ n) : ℕ → List (Fin n)
  | 0 => [⟨1, by omega⟩, ⟨0, by omega⟩]
  | m + 1 =>
    cycleTwoMid n hn m ++
      if hm : m + 2 < n then [⟨m + 2, hm⟩, ⟨m + 1, by omega⟩] else []

private lemma cycleTwoMid_zero {n : ℕ} (hn : 4 ≤ n) :
    cycleTwoMid n hn 0 = [⟨1, by omega⟩, ⟨0, by omega⟩] :=
  rfl

private lemma cycleTwoMid_succ {n : ℕ} (hn : 4 ≤ n) {m : ℕ} (hm : m + 1 ≤ n - 2) :
    cycleTwoMid n hn (m + 1) =
      cycleTwoMid n hn m ++ [⟨m + 2, by omega⟩, ⟨m + 1, by omega⟩] := by
  simp [cycleTwoMid, show m + 2 < n by omega]

private lemma length_cycleTwoMid {n : ℕ} (hn : 4 ≤ n) :
    ∀ {m : ℕ}, m ≤ n - 2 → (cycleTwoMid n hn m).length = 2 * m + 2
  | 0, _ => rfl
  | m + 1, hm => by
    rw [cycleTwoMid_succ hn hm, List.length_append, length_cycleTwoMid hn (by omega)]
    simp
    omega

private lemma count_cycleTwoMid {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    ∀ {m : ℕ}, m ≤ n - 2 →
      (cycleTwoMid n hn m).count v =
        if v.val = 0 then 1
        else if v.val ≤ m then 2
        else if v.val = m + 1 then 1
        else 0
  | 0, _ => by
    rw [cycleTwoMid_zero]
    simp only [List.count_cons, List.count_nil, Fin.ext_iff, beq_iff_eq]
    split_ifs <;> omega
  | m + 1, hm => by
    rw [cycleTwoMid_succ hn hm, List.count_append, count_cycleTwoMid hn v (by omega)]
    simp only [List.count_cons, List.count_nil, Fin.ext_iff, beq_iff_eq]
    split_ifs <;> omega

private lemma occPos_cycleTwoMid_zero {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    ∀ {m : ℕ}, m ≤ n - 2 → v.val ≤ m + 1 →
      occPos (cycleTwoMid n hn m) v 0 = if v.val = 0 then 1 else 2 * v.val - 2
  | 0, _, hv => by
    rw [cycleTwoMid_zero]
    rcases (by omega : v.val = 0 ∨ v.val = 1) with hv0 | hv1
    · have hv' : v = ⟨0, by omega⟩ := Fin.ext hv0
      have hne : (⟨1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
      rw [hv']
      simp [occPos_cons_ne hne, occPos_cons_zero]
    · have hv' : v = ⟨1, by omega⟩ := Fin.ext hv1
      rw [hv']
      simp [occPos_cons_zero]
  | m + 1, hm, hv => by
    rw [cycleTwoMid_succ hn hm]
    rcases (by omega : v.val ≤ m + 1 ∨ v.val = m + 2) with hle | heq
    · have hcnt : 0 < (cycleTwoMid n hn m).count v := by
        rw [count_cycleTwoMid hn v (by omega)]
        split_ifs <;> omega
      rw [occPos_append_left hcnt]
      exact occPos_cycleTwoMid_zero hn v (by omega) hle
    · have hcnt : (cycleTwoMid n hn m).count v = 0 := by
        rw [count_cycleTwoMid hn v (by omega)]
        split_ifs <;> omega
      have hv' : v = ⟨m + 2, by omega⟩ := Fin.ext heq
      rw [occPos_append_right (by omega), length_cycleTwoMid hn (by omega), hcnt,
        Nat.sub_zero]
      simp only [heq]
      rw [hv', occPos_cons_zero]
      clear hv'
      rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
      omega

private lemma occPos_cycleTwoMid_one {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    ∀ {m : ℕ}, m ≤ n - 2 → 1 ≤ v.val → v.val ≤ m →
      occPos (cycleTwoMid n hn m) v 1 = 2 * v.val + 1
  | 0, _, hv1, hv0 => by omega
  | m + 1, hm, hv1, hv => by
    rw [cycleTwoMid_succ hn hm]
    rcases (by omega : v.val ≤ m ∨ v.val = m + 1) with hle | heq
    · have hcnt : 1 < (cycleTwoMid n hn m).count v := by
        rw [count_cycleTwoMid hn v (by omega)]
        split_ifs <;> omega
      rw [occPos_append_left hcnt]
      exact occPos_cycleTwoMid_one hn v (by omega) hv1 hle
    · have hcnt : (cycleTwoMid n hn m).count v = 1 := by
        rw [count_cycleTwoMid hn v (by omega)]
        split_ifs <;> omega
      have hne : (⟨m + 2, by omega⟩ : Fin n) ≠ v := by simp [Fin.ext_iff]; omega
      have heqv : (⟨m + 1, by omega⟩ : Fin n) = v := Fin.ext heq.symm
      rw [occPos_append_right (by omega), length_cycleTwoMid hn (by omega), hcnt,
        Nat.sub_self, occPos_cons_ne hne, heqv, occPos_cons_zero]
      omega

private def cycleTwoWord (n : ℕ) (hn : 4 ≤ n) : List (Fin n) :=
  cycleTwoMid n hn (n - 2) ++ [⟨0, by omega⟩, ⟨n - 1, by omega⟩]

private lemma count_cycleTwoWord {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    (cycleTwoWord n hn).count v = 2 := by
  rw [cycleTwoWord, List.count_append, count_cycleTwoMid hn v le_rfl]
  simp only [List.count_cons, List.count_nil, Fin.ext_iff, beq_iff_eq]
  split_ifs <;> omega

private lemma occPos_cycleTwoWord_zero {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    occPos (cycleTwoWord n hn) v 0 = if v.val = 0 then 1 else 2 * v.val - 2 := by
  rw [cycleTwoWord]
  have hcnt : 0 < (cycleTwoMid n hn (n - 2)).count v := by
    rw [count_cycleTwoMid hn v le_rfl]
    split_ifs <;> omega
  rw [occPos_append_left hcnt]
  exact occPos_cycleTwoMid_zero hn v le_rfl (by omega)

private lemma occPos_cycleTwoWord_one {n : ℕ} (hn : 4 ≤ n) (v : Fin n) :
    occPos (cycleTwoWord n hn) v 1 = if v.val = 0 then 2 * n - 2 else 2 * v.val + 1 := by
  rw [cycleTwoWord]
  rcases (by omega : v.val = 0 ∨ (1 ≤ v.val ∧ v.val ≤ n - 2) ∨ v.val = n - 1) with
    hv0 | ⟨hv1, hvle⟩ | hvn
  · have hcnt : (cycleTwoMid n hn (n - 2)).count v = 1 := by
      rw [count_cycleTwoMid hn v le_rfl]
      split_ifs; omega
    have hv' : v = ⟨0, by omega⟩ := Fin.ext hv0
    rw [occPos_append_right (by omega), length_cycleTwoMid hn le_rfl, hcnt,
      Nat.sub_self, hv', occPos_cons_zero]
    dsimp only
    split_ifs <;> omega
  · have hcnt : 1 < (cycleTwoMid n hn (n - 2)).count v := by
      rw [count_cycleTwoMid hn v le_rfl]
      split_ifs <;> omega
    rw [occPos_append_left hcnt, occPos_cycleTwoMid_one hn v le_rfl hv1 hvle]
    split_ifs <;> omega
  · have hcnt : (cycleTwoMid n hn (n - 2)).count v = 1 := by
      rw [count_cycleTwoMid hn v le_rfl]
      split_ifs <;> omega
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
      simp [Fin.ext_iff]
      omega
    have hv' : v = ⟨n - 1, by omega⟩ := Fin.ext hvn
    rw [occPos_append_right (by omega), length_cycleTwoMid hn le_rfl, hcnt,
      Nat.sub_self, hv', occPos_cons_ne hne, occPos_cons_zero]
    dsimp only
    split_ifs <;> omega

private lemma represents_cycleTwoWord {n : ℕ} (hn : 4 ≤ n) :
    (SimpleGraph.cycleGraph n).Represents (cycleTwoWord n hn) := by
  rw [represents_def]
  refine ⟨fun v ↦ List.count_pos_iff.mp (by rw [count_cycleTwoWord hn]; omega),
    fun {x y} hxy ↦ ?_⟩
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · have hlt' : x.val < y.val := hlt
    rw [alternatesIn_iff_occPos_two (count_cycleTwoWord hn x) (count_cycleTwoWord hn y),
      cycleGraph_adj_lt_iff (by omega) hlt, occPos_cycleTwoWord_zero hn x,
      occPos_cycleTwoWord_zero hn y, occPos_cycleTwoWord_one hn x, occPos_cycleTwoWord_one hn y]
    split_ifs <;> omega
  · exact absurd rfl hxy
  · have hgt' : y.val < x.val := hgt
    rw [alternatesIn_comm, adj_comm,
      alternatesIn_iff_occPos_two (count_cycleTwoWord hn y) (count_cycleTwoWord hn x),
      cycleGraph_adj_lt_iff (by omega) hgt, occPos_cycleTwoWord_zero hn y,
      occPos_cycleTwoWord_zero hn x, occPos_cycleTwoWord_one hn y, occPos_cycleTwoWord_one hn x]
    split_ifs <;> omega

/-- The $3$-cycle graph $C_3 \cong K_3$ has representation number `1`. -/
theorem repNumber_cycleGraph_three : (SimpleGraph.cycleGraph 3).repNumber = 1 := by
  rw [SimpleGraph.cycleGraph_three_eq_top]
  exact SimpleGraph.repNumber_top (Fin 3)

/-- For every $n \ge 4$, the cycle graph $C_n$ has representation number `2`. -/
theorem repNumber_cycleGraph {n : ℕ} (hn : 4 ≤ n) :
    (SimpleGraph.cycleGraph n).repNumber = 2 := by
  refine repNumber_eq_of_isKRepresentable (k := 2) ?_ ?_
  · rw [isKRepresentable_iff_count]
    exact ⟨by omega, cycleTwoWord n hn, count_cycleTwoWord hn, represents_cycleTwoWord hn⟩
  · refine two_le_repNumber_of_non_adj
      (x := ⟨0, by omega⟩) (y := ⟨2, by omega⟩) (by simp [Fin.ext_iff]) ?_
    rw [cycleGraph_adj_lt_iff (by omega) (by simp [Fin.lt_def])]
    dsimp only
    omega

/-- For every $n \ge 4$, the $1 \times n$ cylindric grid graph $\mathrm{CGr}_{1,n}$ has
representation number `2`. -/
theorem repNumber_cylindricGridGraph_one {n : ℕ} (hn : 4 ≤ n) :
    (cylindricGridGraph 1 n).repNumber = 2 := by
  rw [repNumber_congr (cylindricGridGraphOneIso n)]
  exact repNumber_cycleGraph hn

/-- The $1 \times 3$ cylindric grid graph $\mathrm{CGr}_{1,3} \cong C_3$ has representation
number `1`. -/
theorem repNumber_cylindricGridGraph_one_three : (cylindricGridGraph 1 3).repNumber = 1 := by
  rw [repNumber_congr (cylindricGridGraphOneIso 3)]
  exact repNumber_cycleGraph_three

/-! ### Ladder Graph Benchmark ($n \ge 2$) -/

private def ladderFront (n : ℕ) (hn : 2 ≤ n) : ℕ → List (Fin 2 × Fin n)
  | 0 => [(0, ⟨0, by omega⟩), (1, ⟨0, by omega⟩)]
  | m + 1 =>
    ladderFront n hn m ++
      if hm : m + 1 < n then
        [(⟨m % 2, Nat.mod_lt _ (by omega)⟩, ⟨m + 1, hm⟩),
         (⟨m % 2, Nat.mod_lt _ (by omega)⟩, ⟨m, by omega⟩)]
      else []

private lemma ladderFront_zero {n : ℕ} (hn : 2 ≤ n) :
    ladderFront n hn 0 = [(0, ⟨0, by omega⟩), (1, ⟨0, by omega⟩)] :=
  rfl

private lemma ladderFront_succ {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : m + 1 ≤ n - 1) :
    ladderFront n hn (m + 1) =
      ladderFront n hn m ++
        [(⟨m % 2, Nat.mod_lt _ (by omega)⟩, ⟨m + 1, by omega⟩),
         (⟨m % 2, Nat.mod_lt _ (by omega)⟩, ⟨m, by omega⟩)] := by
  simp [ladderFront, show m + 1 < n by omega]

private lemma length_ladderFront {n : ℕ} (hn : 2 ≤ n) :
    ∀ {m : ℕ}, m ≤ n - 1 → (ladderFront n hn m).length = 2 * m + 2
  | 0, _ => rfl
  | m + 1, hm => by
    rw [ladderFront_succ hn hm, List.length_append, length_ladderFront hn (by omega)]
    simp
    omega

private lemma count_ladderFront {n : ℕ} (hn : 2 ≤ n) (u : Fin 2 × Fin n) :
    ∀ {m : ℕ}, m ≤ n - 1 →
      (ladderFront n hn m).count u =
        if u.2.val < m then
          if u.2.val = 0 ∧ u.1.val = 0 then 2 else 1
        else if u.2.val = m then
          if m = 0 then 1 else if u.1.val = m % 2 then 0 else 1
        else 0
  | 0, _ => by
    rw [ladderFront_zero]
    simp only [List.count_cons, List.count_nil, Prod.ext_iff, Fin.ext_iff, beq_iff_eq,
      Fin.val_zero, Fin.val_one]
    rcases Fin.isLt u.1 with _
    split_ifs <;> omega
  | m + 1, hm => by
    rw [ladderFront_succ hn hm, List.count_append, count_ladderFront hn u (by omega)]
    simp only [List.count_cons, List.count_nil, Prod.ext_iff, Fin.ext_iff, beq_iff_eq]
    have hmod : (m + 1) % 2 = 1 - m % 2 := by omega
    rw [hmod]
    rcases Fin.isLt u.1 with _
    rcases (by omega :
        u.2.val < m ∨ u.2.val = m ∨ u.2.val = m + 1 ∨ m + 1 < u.2.val) with
      h1 | h2 | h3 | h4
    · simp only [h1, show u.2.val < m + 1 by omega, show ¬ (m + 1 = u.2.val) by omega,
        show ¬ (m = u.2.val) by omega, ↓reduceIte, and_false, add_zero]
    · rcases (by omega : m = 0 ∨ 1 ≤ m) with rfl | hm1
      · rcases (by omega : u.1.val = 0 ∨ u.1.val = 1) with hu1 | hu1 <;>
          simp [h2, hu1]
      · rcases (by omega : u.1.val = m % 2 ∨ u.1.val ≠ m % 2) with hu1 | hu1
        · simp [h2, hu1, show m ≠ 0 by omega]
        · simp [h2, hu1, hu1.symm, show m ≠ 0 by omega]
    · rcases (by omega : u.1.val = m % 2 ∨ u.1.val = 1 - m % 2) with hu1 | hu1
      · have hne : m % 2 ≠ 1 - m % 2 := by omega
        simp [h3, hu1, hne, show ¬ (m + 1 < m) by omega]
      · have hne : m % 2 ≠ 1 - m % 2 := by omega
        simp [h3, hu1, hne, show ¬ (m + 1 < m) by omega]
    · simp [show ¬ (u.2.val < m) by omega, show u.2.val ≠ m by omega,
        show ¬ (u.2.val < m + 1) by omega, show u.2.val ≠ m + 1 by omega,
        show ¬ (m + 1 = u.2.val) by omega, show ¬ (m = u.2.val) by omega]

private lemma occPos_ladderFront_zero {n : ℕ} (hn : 2 ≤ n) (u : Fin 2 × Fin n) :
    ∀ {m : ℕ}, m ≤ n - 1 → 0 < (ladderFront n hn m).count u →
      occPos (ladderFront n hn m) u 0 =
        if u.2.val = 0 then u.1.val
        else if u.1.val = u.2.val % 2 then 2 * u.2.val + 3
        else 2 * u.2.val
  | 0, _, hcnt => by
    rw [count_ladderFront hn u (Nat.zero_le _)] at hcnt
    have hu2 : u.2.val = 0 := by split_ifs at hcnt <;> omega
    rw [ladderFront_zero]
    rcases (by omega : u.1.val = 0 ∨ u.1.val = 1) with hu1 | hu1
    · have hu : u = (0, ⟨0, by omega⟩) := Prod.ext (Fin.ext hu1) (Fin.ext hu2)
      rw [hu, occPos_cons_zero]
      simp
    · have hu : u = (1, ⟨0, by omega⟩) := Prod.ext (Fin.ext hu1) (Fin.ext hu2)
      have hne : ((0, ⟨0, by omega⟩) : Fin 2 × Fin n) ≠ (1, ⟨0, by omega⟩) := by
        simp [Prod.ext_iff]
      rw [hu, occPos_cons_ne hne, occPos_cons_zero]
      simp
  | m + 1, hm, hcnt => by
    rw [ladderFront_succ hn hm]
    by_cases hprev : 0 < (ladderFront n hn m).count u
    · rw [occPos_append_left hprev]
      exact occPos_ladderFront_zero hn u (by omega) hprev
    · have hcnt0 : (ladderFront n hn m).count u = 0 := by omega
      have hcnt0' := hcnt0
      rw [count_ladderFront hn u hm] at hcnt
      rw [count_ladderFront hn u (by omega)] at hcnt0
      have hmod : (m + 1) % 2 = 1 - m % 2 := by omega
      rw [hmod] at hcnt
      rcases lt_trichotomy u.2.val m with hlt | heq | hgt
      · exfalso
        split_ifs at hcnt0
      · have hm1 : 1 ≤ m := by split_ifs at hcnt0; omega
        have hu1 : u.1.val = m % 2 := by
          rcases Fin.isLt u.1 with _
          split_ifs at hcnt0; omega
        have hne :
            (⟨m % 2, Nat.mod_lt _ (by omega)⟩, (⟨m + 1, by omega⟩ : Fin n)) ≠ u := by
          intro h
          have h2 := congrArg (fun p ↦ p.2.val) h
          dsimp at h2
          omega
        have hu : u = (⟨m % 2, Nat.mod_lt _ (by omega)⟩, ⟨m, by omega⟩) :=
          Prod.ext (Fin.ext hu1) (Fin.ext heq)
        rw [occPos_append_right (by omega), length_ladderFront hn (by omega), hcnt0',
          Nat.sub_zero, occPos_cons_ne hne]
        simp only [heq, hu1]
        rw [hu, occPos_cons_zero]
        clear hu
        split_ifs <;> omega
      · have hu2 : u.2.val = m + 1 := by split_ifs at hcnt <;> omega
        have hu1 : u.1.val = m % 2 := by
          rcases Fin.isLt u.1 with _
          by_contra hne1
          have h1 : u.1.val = 1 - m % 2 := by omega
          simp [hu2, h1] at hcnt
        have hu : u = (⟨m % 2, Nat.mod_lt _ (by omega)⟩, ⟨m + 1, by omega⟩) :=
          Prod.ext (Fin.ext hu1) (Fin.ext hu2)
        rw [occPos_append_right (by omega), length_ladderFront hn (by omega), hcnt0',
          Nat.sub_zero]
        simp only [hu2, hu1]
        rw [hu, occPos_cons_zero]
        clear hu
        have hmod2 : m % 2 ≠ (m + 1) % 2 := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ by omega),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hmod2)]
        omega

private lemma occPos_ladderFront_one_zero {n : ℕ} (hn : 2 ≤ n) :
    ∀ {m : ℕ}, 1 ≤ m → m ≤ n - 1 →
      occPos (ladderFront n hn m) (0, ⟨0, by omega⟩) 1 = 3
  | 1, _, hm => by
    rw [ladderFront_succ hn hm, ladderFront_zero]
    have hcnt : ([(0, ⟨0, by omega⟩), (1, ⟨0, by omega⟩)] :
        List (Fin 2 × Fin n)).count (0, ⟨0, by omega⟩) = 1 := by
      simp [Prod.ext_iff]
    have hne : ((⟨0 % 2, Nat.mod_lt _ (by omega)⟩, ⟨1, by omega⟩) : Fin 2 × Fin n) ≠
        (0, ⟨0, by omega⟩) := by
      simp [Prod.ext_iff, Fin.ext_iff]
    rw [occPos_append_right (by omega), hcnt, Nat.sub_self]
    have heq : ((⟨0 % 2, Nat.mod_lt _ (by omega)⟩ : Fin 2), (⟨0, by omega⟩ : Fin n)) =
        (0, ⟨0, by omega⟩) := by
      simp
    rw [occPos_cons_ne hne, heq, occPos_cons_zero]
    rfl
  | m + 2, _, hm => by
    rw [ladderFront_succ hn hm]
    have hcnt : 1 < (ladderFront n hn (m + 1)).count (0, ⟨0, by omega⟩) := by
      rw [count_ladderFront hn _ (by omega)]
      simp
    rw [occPos_append_left hcnt]
    exact occPos_ladderFront_one_zero hn (by omega) (by omega)

private def ladderMid (n : ℕ) (hn : 2 ≤ n) : List (Fin 2 × Fin n) :=
  ladderFront n hn (n - 1) ++
    [(⟨(n - 1) % 2, Nat.mod_lt _ (by omega)⟩, ⟨n - 1, by omega⟩),
     (⟨1 - (n - 1) % 2, by omega⟩, ⟨n - 1, by omega⟩)]

private lemma length_ladderMid {n : ℕ} (hn : 2 ≤ n) :
    (ladderMid n hn).length = 2 * n + 2 := by
  rw [ladderMid, List.length_append, length_ladderFront hn le_rfl]
  simp
  omega

private lemma count_ladderMid {n : ℕ} (hn : 2 ≤ n) (u : Fin 2 × Fin n) :
    (ladderMid n hn).count u =
      if (u.2.val = 0 ∧ u.1.val = 0) ∨ (u.2.val = n - 1 ∧ u.1.val ≠ (n - 1) % 2) then 2
      else 1 := by
  rw [ladderMid, List.count_append, count_ladderFront hn u le_rfl]
  simp only [List.count_cons, List.count_nil, Prod.ext_iff, Fin.ext_iff, beq_iff_eq]
  rcases Fin.isLt u.1 with _
  rcases Fin.isLt u.2 with _
  split_ifs <;> omega

private lemma occPos_ladderMid_zero {n : ℕ} (hn : 2 ≤ n) (u : Fin 2 × Fin n) :
    occPos (ladderMid n hn) u 0 =
      if u.2.val = 0 then u.1.val
      else if u.1.val = u.2.val % 2 then
        if u.2.val = n - 1 then 2 * n else 2 * u.2.val + 3
      else 2 * u.2.val := by
  rw [ladderMid]
  by_cases hprev : 0 < (ladderFront n hn (n - 1)).count u
  · rw [occPos_append_left hprev, occPos_ladderFront_zero hn u le_rfl hprev]
    rw [count_ladderFront hn u le_rfl] at hprev
    rcases Fin.isLt u.2 with _
    split_ifs at hprev ⊢ <;> omega
  · have hcnt0 : (ladderFront n hn (n - 1)).count u = 0 := by omega
    have hcnt := hcnt0
    rw [count_ladderFront hn u le_rfl] at hcnt0
    have hu1 : u.1.val = (n - 1) % 2 := by
      rcases Fin.isLt u.1 with _
      rcases Fin.isLt u.2 with _
      split_ifs at hcnt0 <;> omega
    have hu2 : u.2.val = n - 1 := by
      rcases Fin.isLt u.2 with _
      split_ifs at hcnt0 <;> omega
    have hu : u = (⟨(n - 1) % 2, Nat.mod_lt _ (by omega)⟩, ⟨n - 1, by omega⟩) :=
      Prod.ext (Fin.ext hu1) (Fin.ext hu2)
    rw [occPos_append_right (by omega), length_ladderFront hn le_rfl, hcnt, Nat.sub_zero]
    simp only [hu1, hu2]
    rw [hu, occPos_cons_zero]
    split_ifs <;> omega

private lemma occPos_ladderMid_one_zero {n : ℕ} (hn : 2 ≤ n) :
    occPos (ladderMid n hn) (0, ⟨0, by omega⟩) 1 = 3 := by
  rw [ladderMid]
  have hcnt : 1 < (ladderFront n hn (n - 1)).count (0, ⟨0, by omega⟩) := by
    rw [count_ladderFront hn _ le_rfl]
    dsimp only
    split_ifs <;> omega
  rw [occPos_append_left hcnt]
  exact occPos_ladderFront_one_zero hn (by omega) le_rfl

private lemma occPos_ladderMid_one_last {n : ℕ} (hn : 2 ≤ n) (u : Fin 2 × Fin n)
    (hu2 : u.2.val = n - 1) (hu1 : u.1.val ≠ (n - 1) % 2) :
    occPos (ladderMid n hn) u 1 = 2 * n + 1 := by
  rw [ladderMid]
  have hcnt : (ladderFront n hn (n - 1)).count u = 1 := by
    rw [count_ladderFront hn u le_rfl]
    split_ifs <;> omega
  have hu1' : u.1.val = 1 - (n - 1) % 2 := by
    rcases Fin.isLt u.1 with _
    omega
  have hne :
      (⟨(n - 1) % 2, Nat.mod_lt _ (by omega)⟩, (⟨n - 1, by omega⟩ : Fin n)) ≠ u := by
    intro h
    have := congrArg (fun p ↦ p.1.val) h
    dsimp at this
    exact hu1 this.symm
  have hu : u = (⟨1 - (n - 1) % 2, by omega⟩, ⟨n - 1, by omega⟩) :=
    Prod.ext (Fin.ext hu1') (Fin.ext hu2)
  rw [occPos_append_right (by omega), length_ladderFront hn le_rfl, hcnt,
    Nat.sub_self, occPos_cons_ne hne, hu, occPos_cons_zero]
  omega

private def ladderBack (n : ℕ) (hn : 2 ≤ n) : ℕ → List (Fin 2 × Fin n)
  | 0 => []
  | m + 1 =>
    (if hm : m + 1 < n then
      [(⟨1 - m % 2, by omega⟩, ⟨m, by omega⟩),
       (⟨1 - m % 2, by omega⟩, ⟨m + 1, hm⟩)]
    else []) ++ ladderBack n hn m

private lemma ladderBack_zero {n : ℕ} (hn : 2 ≤ n) : ladderBack n hn 0 = [] := rfl

private lemma ladderBack_succ {n : ℕ} (hn : 2 ≤ n) {m : ℕ} (hm : m + 1 ≤ n - 1) :
    ladderBack n hn (m + 1) =
      [(⟨1 - m % 2, by omega⟩, ⟨m, by omega⟩),
       (⟨1 - m % 2, by omega⟩, ⟨m + 1, by omega⟩)] ++ ladderBack n hn m := by
  simp [ladderBack, show m + 1 < n by omega]

private lemma count_ladderBack {n : ℕ} (hn : 2 ≤ n) (u : Fin 2 × Fin n) :
    ∀ {m : ℕ}, m ≤ n - 1 →
      (ladderBack n hn m).count u =
        if u.2.val < m then
          if u.2.val = 0 ∧ u.1.val = 0 then 0 else 1
        else if u.2.val = m then
          if m = 0 then 0 else if u.1.val = m % 2 then 1 else 0
        else 0
  | 0, _ => by
    rw [ladderBack_zero, List.count_nil]
    split_ifs <;> omega
  | m + 1, hm => by
    rw [ladderBack_succ hn hm, List.count_append, count_ladderBack hn u (by omega)]
    simp only [List.count_cons, List.count_nil, Prod.ext_iff, Fin.ext_iff, beq_iff_eq]
    rcases Fin.isLt u.1 with _
    split_ifs <;> omega

private lemma occPos_ladderBack_zero {n : ℕ} (hn : 2 ≤ n) (u : Fin 2 × Fin n) :
    ∀ {m : ℕ}, m ≤ n - 1 → (ladderBack n hn m).count u = 1 →
      occPos (ladderBack n hn m) u 0 =
        if u.1.val = u.2.val % 2 then 2 * (m - u.2.val) + 1
        else 2 * (m - 1 - u.2.val)
  | 0, _, hcnt => by
    rw [ladderBack_zero, List.count_nil] at hcnt
    omega
  | m + 1, hm, hcnt => by
    rw [ladderBack_succ hn hm]
    have hcnt' : (ladderBack n hn (m + 1)).count u = 1 := hcnt
    rw [count_ladderBack hn u hm] at hcnt'
    by_cases ha : (⟨1 - m % 2, by omega⟩, (⟨m, by omega⟩ : Fin n)) = u
    · rw [← ha, List.cons_append, occPos_cons_zero]
      have h1 : 1 - m % 2 ≠ m % 2 := by omega
      simp [h1]
    · rw [List.cons_append, occPos_cons_ne ha]
      by_cases hb : (⟨1 - m % 2, by omega⟩, (⟨m + 1, by omega⟩ : Fin n)) = u
      · rw [← hb, List.cons_append, occPos_cons_zero]
        have h1 : 1 - m % 2 = (m + 1) % 2 := by omega
        simp [h1]
      · rw [List.cons_append, occPos_cons_ne hb, List.nil_append]
        have hsub : (ladderBack n hn m).count u = 1 := by
          rw [count_ladderBack hn u (by omega)]
          have ha' : ¬ (u.1.val = 1 - m % 2 ∧ u.2.val = m) := fun h ↦
            ha (Prod.ext (Fin.ext h.1.symm) (Fin.ext h.2.symm))
          have hb' : ¬ (u.1.val = 1 - m % 2 ∧ u.2.val = m + 1) := fun h ↦
            hb (Prod.ext (Fin.ext h.1.symm) (Fin.ext h.2.symm))
          rcases Fin.isLt u.1 with _
          split_ifs at hcnt' ⊢ <;> omega
        rw [occPos_ladderBack_zero hn u (by omega) hsub]
        have hsub' := hsub
        rw [count_ladderBack hn u (by omega)] at hsub'
        have hle : u.2.val ≤ m := by split_ifs at hsub' <;> omega
        have hlt : u.1.val ≠ u.2.val % 2 → u.2.val < m := by
          intro hne
          rcases eq_or_lt_of_le hle with heq | hlt
          · exfalso
            rw [heq] at hne
            split_ifs at hsub'; omega
          · exact hlt
        split_ifs with heq
        · omega
        · have := hlt heq
          omega

private def ladderTwoWord (n : ℕ) (hn : 2 ≤ n) : List (Fin 2 × Fin n) :=
  ladderMid n hn ++ ladderBack n hn (n - 1)

private lemma count_ladderTwoWord {n : ℕ} (hn : 2 ≤ n) (u : Fin 2 × Fin n) :
    (ladderTwoWord n hn).count u = 2 := by
  rw [ladderTwoWord, List.count_append, count_ladderMid hn u, count_ladderBack hn u le_rfl]
  rcases Fin.isLt u.1 with _
  rcases Fin.isLt u.2 with _
  split_ifs <;> omega

private lemma occPos_ladderTwoWord_zero {n : ℕ} (hn : 2 ≤ n) (u : Fin 2 × Fin n) :
    occPos (ladderTwoWord n hn) u 0 =
      if u.2.val = 0 then u.1.val
      else if u.1.val = u.2.val % 2 then
        if u.2.val = n - 1 then 2 * n else 2 * u.2.val + 3
      else 2 * u.2.val := by
  rw [ladderTwoWord]
  have hcnt : 0 < (ladderMid n hn).count u := by
    rw [count_ladderMid hn u]
    split_ifs <;> omega
  rw [occPos_append_left hcnt, occPos_ladderMid_zero hn u]

private lemma occPos_ladderTwoWord_one {n : ℕ} (hn : 2 ≤ n) (u : Fin 2 × Fin n) :
    occPos (ladderTwoWord n hn) u 1 =
      if u.1.val = u.2.val % 2 then
        if u.2.val = 0 then 3 else 4 * n + 1 - 2 * u.2.val
      else
        if u.2.val = n - 1 then 2 * n + 1 else 4 * n - 2 - 2 * u.2.val := by
  rw [ladderTwoWord]
  by_cases h00 : u.2.val = 0 ∧ u.1.val = 0
  · have hu : u = (0, ⟨0, by omega⟩) := Prod.ext (Fin.ext h00.2) (Fin.ext h00.1)
    have hcnt : 1 < (ladderMid n hn).count u := by
      rw [count_ladderMid hn u]
      simp [h00]
    rw [occPos_append_left hcnt, hu, occPos_ladderMid_one_zero hn]
    simp
  · by_cases hlast : u.2.val = n - 1 ∧ u.1.val ≠ (n - 1) % 2
    · have hcnt : 1 < (ladderMid n hn).count u := by
        rw [count_ladderMid hn u]
        simp [hlast]
      rw [occPos_append_left hcnt, occPos_ladderMid_one_last hn u hlast.1 hlast.2]
      simp only [hlast.1, hlast.2, ↓reduceIte]
    · have hcnt_mid : (ladderMid n hn).count u = 1 := by
        rw [count_ladderMid hn u,
          ite_eq_right_iff.mpr (fun h ↦ absurd h (not_or.mpr ⟨h00, hlast⟩))]
      have hcnt_back : (ladderBack n hn (n - 1)).count u = 1 := by
        rw [count_ladderBack hn u le_rfl]
        rcases Fin.isLt u.1 with _
        rcases Fin.isLt u.2 with _
        split_ifs <;> omega
      rw [occPos_append_right (by omega), length_ladderMid hn, hcnt_mid, Nat.sub_self,
        occPos_ladderBack_zero hn u le_rfl hcnt_back]
      rcases Fin.isLt u.2 with _
      split_ifs <;> omega

private lemma occPos_ladderTwoWord_far {n : ℕ} (hn : 2 ≤ n) {u v : Fin 2 × Fin n}
    (hfar : u.2.val + 2 ≤ v.2.val) :
    occPos (ladderTwoWord n hn) u 0 < occPos (ladderTwoWord n hn) v 0 ∧
      ((u.2.val = 0 ∧ u.1.val = 0 →
          occPos (ladderTwoWord n hn) u 1 < occPos (ladderTwoWord n hn) v 0) ∧
       (¬ (u.2.val = 0 ∧ u.1.val = 0) →
          occPos (ladderTwoWord n hn) v 1 < occPos (ladderTwoWord n hn) u 1)) := by
  rw [occPos_ladderTwoWord_zero hn u, occPos_ladderTwoWord_zero hn v,
    occPos_ladderTwoWord_one hn u, occPos_ladderTwoWord_one hn v]
  rcases Fin.isLt u.1 with _
  rcases Fin.isLt v.1 with _
  rcases Fin.isLt u.2 with _
  rcases Fin.isLt v.2 with _
  refine ⟨?_, ?_, ?_⟩
  · split_ifs <;> omega
  · intro h00
    split_ifs <;> omega
  · intro hnot00
    split_ifs <;> omega

private lemma alternatesIn_ladderTwoWord_of_le {n : ℕ} (hn : 2 ≤ n) {u v : Fin 2 × Fin n}
    (huv : u ≠ v) (hle : u.2.val ≤ v.2.val) :
    AlternatesIn (ladderTwoWord n hn) u v ↔ (ladderGraph n).Adj u v := by
  rw [alternatesIn_iff_occPos_two (count_ladderTwoWord hn u) (count_ladderTwoWord hn v),
    gridGraph_adj_iff]
  simp only [huv, ne_eq, not_false_eq_true, true_and, Fin.ext_iff]
  rcases (by omega : u.2.val = v.2.val ∨ u.2.val + 1 = v.2.val ∨ u.2.val + 2 ≤ v.2.val) with
    hsame | hadj | hfar
  · have hrow : u.1.val ≠ v.1.val := fun h ↦ huv (Prod.ext (Fin.ext h) (Fin.ext hsame))
    rw [occPos_ladderTwoWord_zero hn u, occPos_ladderTwoWord_zero hn v,
      occPos_ladderTwoWord_one hn u, occPos_ladderTwoWord_one hn v, hsame]
    rcases Fin.isLt u.1 with _
    rcases Fin.isLt v.1 with _
    rcases Fin.isLt v.2 with _
    split_ifs <;> omega
  · rw [occPos_ladderTwoWord_zero hn u, occPos_ladderTwoWord_zero hn v,
      occPos_ladderTwoWord_one hn u, occPos_ladderTwoWord_one hn v]
    rcases Fin.isLt u.1 with _
    rcases Fin.isLt v.1 with _
    rcases Fin.isLt u.2 with _
    rcases Fin.isLt v.2 with _
    split_ifs <;> omega
  · obtain ⟨h00, hdisj, hnest⟩ := occPos_ladderTwoWord_far hn hfar
    have hnotadj :
        ¬ (((u.1.val + 1 = v.1.val ∨ v.1.val + 1 = u.1.val) ∧ u.2.val = v.2.val) ∨
          ((u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val) ∧ u.1.val = v.1.val)) := by
      omega
    rw [iff_false_intro hnotadj, iff_false]
    intro hord
    by_cases hzero : u.2.val = 0 ∧ u.1.val = 0
    · have h1 := hdisj hzero
      rcases hord with ⟨_, hlt, _⟩ | ⟨hlt, _⟩ <;> omega
    · have h1 := hnest hzero
      rcases hord with ⟨_, _, hlt⟩ | ⟨hlt, _⟩ <;> omega

private lemma represents_ladderTwoWord {n : ℕ} (hn : 2 ≤ n) :
    (ladderGraph n).Represents (ladderTwoWord n hn) := by
  rw [represents_def]
  refine ⟨fun v ↦ List.count_pos_iff.mp (by rw [count_ladderTwoWord hn]; omega),
    fun {u v} huv ↦ ?_⟩
  rcases le_total u.2.val v.2.val with hle | hge
  · exact alternatesIn_ladderTwoWord_of_le hn huv hle
  · rw [alternatesIn_comm, adj_comm]
    exact alternatesIn_ladderTwoWord_of_le hn huv.symm hge

/-- For every $n \ge 2$, the ladder graph $\mathrm{Gr}_{2,n}$ has representation number `2`. -/
theorem repNumber_ladderGraph {n : ℕ} (hn : 2 ≤ n) : (ladderGraph n).repNumber = 2 := by
  refine repNumber_eq_of_isKRepresentable (k := 2) ?_ ?_
  · rw [isKRepresentable_iff_count]
    exact ⟨by omega, ladderTwoWord n hn, count_ladderTwoWord hn, represents_ladderTwoWord hn⟩
  · refine two_le_repNumber_of_non_adj
      (x := ((0 : Fin 2), ⟨0, by omega⟩)) (y := ((1 : Fin 2), ⟨1, by omega⟩))
      (by simp [Prod.ext_iff, Fin.ext_iff]) ?_
    rw [gridGraph_adj_iff]
    simp [Fin.ext_iff]

/-! ### Exact Toroidal Grid Graphs and Concrete Non-Vacuity Benchmarks -/

/-- The $3 \times 3$ toroidal grid graph $\mathrm{TGr}_{3,3}$ has representation number `3`. -/
theorem repNumber_toroidalGridGraph_three_three :
    (toroidalGridGraph 3 3).repNumber = 3 := by
  refine repNumber_eq_of_isKRepresentable isKRepresentable_toroidalGridGraph_three_three ?_
  exact (three_le_repNumber_prismGraph (by omega : 3 ≤ 3)).trans
    (repNumber_le_of_embedding (cylindricEmbedToroidal (n := 3) (by omega : 2 < 3)))

/-- The $3 \times 4$ toroidal grid graph $\mathrm{TGr}_{3,4}$ has representation number `3`. -/
theorem repNumber_toroidalGridGraph_three_four :
    (toroidalGridGraph 3 4).repNumber = 3 := by
  refine repNumber_eq_of_isKRepresentable isKRepresentable_toroidalGridGraph_three_four ?_
  exact (three_le_repNumber_prismGraph (by omega : 3 ≤ 4)).trans
    (repNumber_le_of_embedding (cylindricEmbedToroidal (n := 4) (by omega : 2 < 3)))

/-- Concrete non-vacuity verification on the example graphs $\mathrm{Gr}_{3,5}$,
$\mathrm{CGr}_{3,5}$, $\mathrm{TGr}_{3,3}$, and $\mathrm{TGr}_{3,4}$. -/
theorem figure_examples_repNumber :
    (gridGraph 3 5).repNumber = 3 ∧
      (cylindricGridGraph 3 5).repNumber = 3 ∧
      (toroidalGridGraph 3 3).repNumber = 3 ∧
      (toroidalGridGraph 3 4).repNumber = 3 :=
  ⟨repNumber_gridGraph (by omega) (by omega),
    repNumber_cylindricGridGraph (by omega) (by omega),
    repNumber_toroidalGridGraph_three_three,
    repNumber_toroidalGridGraph_three_four⟩

end Papers.arxiv_2507_16469
