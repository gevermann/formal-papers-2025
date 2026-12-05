module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa Ennaceur, Amel Jadlaoui, "Hodge
   Laplacians on Weighted Simplicial Complexes: Forms, Closures, and Bounded Realizations",
   arXiv:2510.15546, https://arxiv.org/abs/2510.15546. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Marwa Ennaceur and Amel Jadlaoui, "Hodge Laplacians on Weighted Simplicial Complexes: Forms,
Closures, and Bounded Realizations", arXiv:2510.15546, https://arxiv.org/abs/2510.15546.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See Papers/arxiv_2510_15546/README.md.
-/

public import Papers.arxiv_2510_15546.PeriodicLattices

/-!
# Non-Bipartite Rewired Square Lattice Witness

Formalizes the `4`-regular non-bipartite rewired `ℤ²` graph `rewiredSquareLatticeGraph` from
Section 7 (`0712_v26.tex`, lines 1503–1506) of Ennaceur and Jadlaoui (`arXiv:2510.15546`),
showing that non-bipartiteness alone does not prevent `inf spec(Q_G) = 0`.

## Main declarations

All declarations live in `namespace Papers.arxiv_2510_15546`:

* `rewiredDeletedEdges`, `rewiredInsertedEdges`, `rewiredSquareLatticeGraph`.
* `isRegularOfDeg_rewiredSquareLatticeGraph`: `rewiredSquareLatticeGraph` is `4`-regular.
* `not_bipartite_rewiredSquareLatticeGraph`: odd-cycle witness of non-bipartiteness (`11`-cycle).
* `rewiredSquareLatticeGraph_signless_inf_zero`: Følner Weyl sequence supported away from the
  rewired edges giving arbitrarily small Rayleigh quotient for `graphSignlessEnergy`.

## Source correspondence

* Section `sharp`, non-bipartite rewired `ℤ²` witness (`0712_v26.tex`, lines 1503–1506):
  `rewiredSquareLatticeGraph`, `isRegularOfDeg_rewiredSquareLatticeGraph`,
  `not_bipartite_rewiredSquareLatticeGraph`, `rewiredSquareLatticeGraph_signless_inf_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_15546

open Finset
open scoped ENNReal Sym2

private lemma lp_two_norm_sq_eq_tsum {V : Type*} (u : lp (fun _ : V ↦ ℂ) 2) :
    ‖u‖ ^ 2 = ∑' x : V, ‖u x‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (p := (2 : ℝ≥0∞)) (by norm_num) u

private lemma complex_norm_sub_sq_le (z w : ℂ) :
    ‖z - w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  linarith [sq_nonneg (z.re + w.re), sq_nonneg (z.im + w.im)]

/-! ### 5. Non-bipartite `4`-regular rewired `ℤ²` witness with vanishing signless infimum -/

/-- The two edges `{(0,0),(1,0)}` and `{(5,5),(6,5)}` deleted from `ℤ²` in
`rewiredSquareLatticeGraph`. -/
def rewiredDeletedEdges : Set (Sym2 (Fin 2 → ℤ)) :=
  {s(![0, 0], ![1, 0]), s(![5, 5], ![6, 5])}

/-- The two edges `{(0,0),(5,5)}` and `{(1,0),(6,5)}` inserted into `ℤ²` in
`rewiredSquareLatticeGraph`. -/
def rewiredInsertedEdges : Set (Sym2 (Fin 2 → ℤ)) :=
  {s(![0, 0], ![5, 5]), s(![1, 0], ![6, 5])}

/-- The `4`-regular non-bipartite graph obtained from `squareLatticeGraph` (`ℤ²`) by deleting
`{(0,0),(1,0)}` and `{(5,5),(6,5)}` and inserting `{(0,0),(5,5)}` and `{(1,0),(6,5)}`. -/
def rewiredSquareLatticeGraph : SimpleGraph (Fin 2 → ℤ) where
  Adj x y :=
    (squareLatticeGraph.Adj x y ∧ s(x, y) ∉ rewiredDeletedEdges) ∨
      s(x, y) ∈ rewiredInsertedEdges
  symm := ⟨fun x y h ↦ by
    rw [Sym2.eq_swap]
    exact h.imp (fun ⟨ha, hd⟩ ↦ ⟨ha.symm, hd⟩) id⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨ha, _⟩ | hi
    · exact squareLatticeGraph.loopless.irrefl x ha
    · simp only [rewiredInsertedEdges, Set.mem_insert_iff, Set.mem_singleton_iff,
        Sym2.eq_iff] at hi
      rcases hi with (⟨h1, h2⟩ | ⟨h1, h2⟩) | (⟨h1, h2⟩ | ⟨h1, h2⟩) <;>
        (have ha := congrFun h1 0; have hb := congrFun h2 0; simp at ha hb; omega)⟩

@[simp]
lemma rewiredSquareLatticeGraph_adj (x y : Fin 2 → ℤ) :
    rewiredSquareLatticeGraph.Adj x y ↔
      (squareLatticeGraph.Adj x y ∧ s(x, y) ∉ rewiredDeletedEdges) ∨
        s(x, y) ∈ rewiredInsertedEdges := Iff.rfl

private lemma vec2_eq_iff (u v : Fin 2 → ℤ) : u = v ↔ u 0 = v 0 ∧ u 1 = v 1 :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1⟩, fun ⟨h0, h1⟩ ↦ funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)⟩

private def squareNeighbors (x : Fin 2 → ℤ) : Finset (Fin 2 → ℤ) :=
  {x + ![1, 0], x + ![-1, 0], x + ![0, 1], x + ![0, -1]}

private lemma int_abs_add_abs_eq_one_iff (a b : ℤ) :
    |a| + |b| = 1 ↔ (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = -1) := by
  constructor
  · intro h
    have ha := abs_nonneg a
    have hb := abs_nonneg b
    by_cases ha0 : a = 0
    · rw [ha0, abs_zero, zero_add] at h
      rcases eq_or_eq_neg_of_abs_eq h with hb1 | hb1 <;> omega
    · have ha_ge : 1 ≤ |a| := by have := abs_ne_zero.mpr ha0; omega
      have ha1 : |a| = 1 := by omega
      have hb0 : b = 0 := abs_eq_zero.mp (by omega)
      rcases eq_or_eq_neg_of_abs_eq ha1 with h1 | h1 <;> omega
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

private lemma mem_squareNeighbors (x y : Fin 2 → ℤ) :
    y ∈ squareNeighbors x ↔ squareLatticeGraph.Adj x y := by
  rw [squareNeighbors, squareLatticeGraph_adj, Fin.sum_univ_two, int_abs_add_abs_eq_one_iff]
  simp only [mem_insert, mem_singleton, vec2_eq_iff, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  omega

private lemma card_squareNeighbors (x : Fin 2 → ℤ) : (squareNeighbors x).card = 4 := by
  dsimp [squareNeighbors]
  have h1 : x + ![1, 0] ∉ ({x + ![-1, 0], x + ![0, 1], x + ![0, -1]} : Finset (Fin 2 → ℤ)) := by
    simp only [mem_insert, mem_singleton, vec2_eq_iff, Pi.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; omega
  have h2 : x + ![-1, 0] ∉ ({x + ![0, 1], x + ![0, -1]} : Finset (Fin 2 → ℤ)) := by
    simp only [mem_insert, mem_singleton, vec2_eq_iff, Pi.add_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]; omega
  have h3 : x + ![0, 1] ≠ x + ![0, -1] := by
    simp only [ne_eq, vec2_eq_iff, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; omega
  rw [card_insert_of_notMem h1, card_insert_of_notMem h2, card_pair h3]

private def rewiredSquareNeighbors (x : Fin 2 → ℤ) : Finset (Fin 2 → ℤ) :=
  if x = ![0, 0] then insert (![5, 5]) ((squareNeighbors x).erase (![1, 0]))
  else if x = ![1, 0] then insert (![6, 5]) ((squareNeighbors x).erase (![0, 0]))
  else if x = ![5, 5] then insert (![0, 0]) ((squareNeighbors x).erase (![6, 5]))
  else if x = ![6, 5] then insert (![1, 0]) ((squareNeighbors x).erase (![5, 5]))
  else squareNeighbors x

private lemma sym2_mem_rewiredDeleted (x y : Fin 2 → ℤ) :
    s(x, y) ∈ rewiredDeletedEdges ↔
      ((x = ![0, 0] ∧ y = ![1, 0]) ∨ (x = ![1, 0] ∧ y = ![0, 0])) ∨
      ((x = ![5, 5] ∧ y = ![6, 5]) ∨ (x = ![6, 5] ∧ y = ![5, 5])) := by
  simp only [rewiredDeletedEdges, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]

private lemma sym2_mem_rewiredInserted (x y : Fin 2 → ℤ) :
    s(x, y) ∈ rewiredInsertedEdges ↔
      ((x = ![0, 0] ∧ y = ![5, 5]) ∨ (x = ![5, 5] ∧ y = ![0, 0])) ∨
      ((x = ![1, 0] ∧ y = ![6, 5]) ∨ (x = ![6, 5] ∧ y = ![1, 0])) := by
  simp only [rewiredInsertedEdges, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]

private lemma mem_rewiredSquareNeighbors (x y : Fin 2 → ℤ) :
    y ∈ rewiredSquareNeighbors x ↔ rewiredSquareLatticeGraph.Adj x y := by
  rw [rewiredSquareLatticeGraph_adj, sym2_mem_rewiredDeleted, sym2_mem_rewiredInserted]
  dsimp [rewiredSquareNeighbors]
  split_ifs with h00 h10 h55 h65
  · subst h00
    simp only [mem_insert, mem_erase, mem_squareNeighbors, squareLatticeGraph_adj,
      Fin.sum_univ_two, int_abs_add_abs_eq_one_iff, ne_eq, vec2_eq_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro (hy | ⟨hne, hsq⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨trivial, hy⟩))
      · refine Or.inl ⟨?_, ?_⟩
        · rcases hsq with h | h | h | h <;> simp only [h] <;> norm_num
        · rintro ((⟨_, h⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)) <;> omega
    · rintro (⟨hsq, hndel⟩ | ((⟨_, hy⟩ | ⟨hx, _⟩) | (⟨hx, _⟩ | ⟨hx, _⟩)))
      · refine Or.inr ⟨fun hy10 ↦ hndel (Or.inl (Or.inl ⟨trivial, hy10⟩)), ?_⟩
        rcases hsq with h | h | h | h
        · left; omega
        · right; left; omega
        · right; right; left; omega
        · right; right; right; omega
      · exact Or.inl hy
      · omega
      · omega
      · omega
  · subst h10
    simp only [mem_insert, mem_erase, mem_squareNeighbors, squareLatticeGraph_adj,
      Fin.sum_univ_two, int_abs_add_abs_eq_one_iff, ne_eq, vec2_eq_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro (hy | ⟨hne, hsq⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨trivial, hy⟩))
      · refine Or.inl ⟨?_, ?_⟩
        · rcases hsq with h | h | h | h <;> simp only [h] <;> norm_num
        · rintro ((⟨h, _⟩ | ⟨_, h⟩) | (⟨h, _⟩ | ⟨h, _⟩)) <;> omega
    · rintro (⟨hsq, hndel⟩ | ((⟨hx, _⟩ | ⟨hx, _⟩) | (⟨_, hy⟩ | ⟨hx, _⟩)))
      · refine Or.inr ⟨fun hy00 ↦ hndel (Or.inl (Or.inr ⟨trivial, hy00⟩)), ?_⟩
        rcases hsq with h | h | h | h <;> omega
      · omega
      · omega
      · exact Or.inl hy
      · omega
  · subst h55
    simp only [mem_insert, mem_erase, mem_squareNeighbors, squareLatticeGraph_adj,
      Fin.sum_univ_two, int_abs_add_abs_eq_one_iff, ne_eq, vec2_eq_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro (hy | ⟨hne, hsq⟩)
      · exact Or.inr (Or.inl (Or.inr ⟨trivial, hy⟩))
      · refine Or.inl ⟨?_, ?_⟩
        · rcases hsq with h | h | h | h <;> simp only [h] <;> norm_num
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨_, h⟩ | ⟨h, _⟩)) <;> omega
    · rintro (⟨hsq, hndel⟩ | ((⟨hx, _⟩ | ⟨_, hy⟩) | (⟨hx, _⟩ | ⟨hx, _⟩)))
      · refine Or.inr ⟨fun hy65 ↦ hndel (Or.inr (Or.inl ⟨trivial, hy65⟩)), ?_⟩
        rcases hsq with h | h | h | h <;> omega
      · omega
      · exact Or.inl hy
      · omega
      · omega
  · subst h65
    simp only [mem_insert, mem_erase, mem_squareNeighbors, squareLatticeGraph_adj,
      Fin.sum_univ_two, int_abs_add_abs_eq_one_iff, ne_eq, vec2_eq_iff,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · rintro (hy | ⟨hne, hsq⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨trivial, hy⟩))
      · refine Or.inl ⟨?_, ?_⟩
        · rcases hsq with h | h | h | h <;> simp only [h] <;> norm_num
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨_, h⟩)) <;> omega
    · rintro (⟨hsq, hndel⟩ | ((⟨hx, _⟩ | ⟨hx, _⟩) | (⟨hx, _⟩ | ⟨_, hy⟩)))
      · refine Or.inr ⟨fun hy55 ↦ hndel (Or.inr (Or.inr ⟨trivial, hy55⟩)), ?_⟩
        rcases hsq with h | h | h | h <;> omega
      · omega
      · omega
      · omega
      · exact Or.inl hy
  · rw [mem_squareNeighbors]
    simp only [vec2_eq_iff, Matrix.cons_val_zero, Matrix.cons_val_one] at h00 h10 h55 h65 ⊢
    exact ⟨fun hadj ↦ Or.inl ⟨hadj, by tauto⟩, fun h ↦ h.elim And.left fun hi ↦ by tauto⟩

/-- `rewiredSquareLatticeGraph` is `4`-regular. -/
theorem isRegularOfDeg_rewiredSquareLatticeGraph :
    IsRegularOfDeg rewiredSquareLatticeGraph 4 := by
  intro x
  refine ⟨rewiredSquareNeighbors x, mem_rewiredSquareNeighbors x, ?_⟩
  dsimp [rewiredSquareNeighbors]
  split_ifs with h00 h10 h55 h65
  · subst h00
    have hm : (![1, 0] : Fin 2 → ℤ) ∈ squareNeighbors ![0, 0] := by
      rw [mem_squareNeighbors, squareLatticeGraph_adj, Fin.sum_univ_two]; simp
    have hn : (![5, 5] : Fin 2 → ℤ) ∉ (squareNeighbors ![0, 0]).erase (![1, 0]) := by
      rw [mem_erase, mem_squareNeighbors, squareLatticeGraph_adj, Fin.sum_univ_two]; simp
    rw [card_insert_of_notMem hn, card_erase_of_mem hm, card_squareNeighbors]
  · subst h10
    have hm : (![0, 0] : Fin 2 → ℤ) ∈ squareNeighbors ![1, 0] := by
      rw [mem_squareNeighbors, squareLatticeGraph_adj, Fin.sum_univ_two]; simp
    have hn : (![6, 5] : Fin 2 → ℤ) ∉ (squareNeighbors ![1, 0]).erase (![0, 0]) := by
      rw [mem_erase, mem_squareNeighbors, squareLatticeGraph_adj, Fin.sum_univ_two]; simp
    rw [card_insert_of_notMem hn, card_erase_of_mem hm, card_squareNeighbors]
  · subst h55
    have hm : (![6, 5] : Fin 2 → ℤ) ∈ squareNeighbors ![5, 5] := by
      rw [mem_squareNeighbors, squareLatticeGraph_adj, Fin.sum_univ_two]; simp
    have hn : (![0, 0] : Fin 2 → ℤ) ∉ (squareNeighbors ![5, 5]).erase (![6, 5]) := by
      rw [mem_erase, mem_squareNeighbors, squareLatticeGraph_adj, Fin.sum_univ_two]; simp
    rw [card_insert_of_notMem hn, card_erase_of_mem hm, card_squareNeighbors]
  · subst h65
    have hm : (![5, 5] : Fin 2 → ℤ) ∈ squareNeighbors ![6, 5] := by
      rw [mem_squareNeighbors, squareLatticeGraph_adj, Fin.sum_univ_two]; simp
    have hn : (![1, 0] : Fin 2 → ℤ) ∉ (squareNeighbors ![6, 5]).erase (![5, 5]) := by
      rw [mem_erase, mem_squareNeighbors, squareLatticeGraph_adj, Fin.sum_univ_two]; simp
    rw [card_insert_of_notMem hn, card_erase_of_mem hm, card_squareNeighbors]
  · exact card_squareNeighbors x

/-- `rewiredSquareLatticeGraph` is non-bipartite, witnessed by the `11`-cycle formed by the
inserted edge `(0,0) - (5,5)` and the length-`10` path
`(0,0) - (0,1) - ⋯ - (0,5) - (1,5) - ⋯ - (5,5)`. -/
theorem not_bipartite_rewiredSquareLatticeGraph : ¬ rewiredSquareLatticeGraph.IsBipartite := by
  rintro ⟨C⟩
  have hadj : ∀ x y : Fin 2 → ℤ,
      (|y 0 - x 0| + |y 1 - x 1| = 1 ∧ (x 1 ≠ 0 ∨ y 1 ≠ 0) ∧ x 0 ≤ 5 ∧ y 0 ≤ 5) →
      (C x).val ≠ (C y).val := by
    intro x y ⟨hstep, hy0, hx5, hy5⟩
    refine Fin.val_ne_of_ne (C.valid ?_)
    rw [rewiredSquareLatticeGraph_adj, sym2_mem_rewiredDeleted]
    refine Or.inl ⟨?_, ?_⟩
    · rw [squareLatticeGraph_adj, Fin.sum_univ_two]; exact hstep
    · simp only [vec2_eq_iff, Matrix.cons_val_zero, Matrix.cons_val_one]
      omega
  have he_ins : (C (![0, 0])).val ≠ (C (![5, 5])).val := by
    refine Fin.val_ne_of_ne (C.valid ?_)
    rw [rewiredSquareLatticeGraph_adj]
    exact Or.inr (by simp [rewiredInsertedEdges])
  have h0 := hadj ![0, 0] ![0, 1] (by simp)
  have h1 := hadj ![0, 1] ![0, 2] (by simp)
  have h2 := hadj ![0, 2] ![0, 3] (by simp)
  have h3 := hadj ![0, 3] ![0, 4] (by simp)
  have h4 := hadj ![0, 4] ![0, 5] (by simp)
  have h5 := hadj ![0, 5] ![1, 5] (by simp)
  have h6 := hadj ![1, 5] ![2, 5] (by simp)
  have h7 := hadj ![2, 5] ![3, 5] (by simp)
  have h8 := hadj ![3, 5] ![4, 5] (by simp)
  have h9 := hadj ![4, 5] ![5, 5] (by simp)
  have hb0 := (C (![0, 0])).isLt
  have hb1 := (C (![0, 1])).isLt
  have hb2 := (C (![0, 2])).isLt
  have hb3 := (C (![0, 3])).isLt
  have hb4 := (C (![0, 4])).isLt
  have hb5 := (C (![0, 5])).isLt
  have hb6 := (C (![1, 5])).isLt
  have hb7 := (C (![2, 5])).isLt
  have hb8 := (C (![3, 5])).isLt
  have hb9 := (C (![4, 5])).isLt
  have hb10 := (C (![5, 5])).isLt
  omega
/-- Despite non-bipartiteness, the signless Laplacian quadratic form on `rewiredSquareLatticeGraph`
has spectral infimum `0`: for every `ε > 0`, there is a nonzero finitely supported `u ∈ ℓ²(ℤ², ℂ)`
supported away from the rewired edges with
`graphSignlessEnergy rewiredSquareLatticeGraph u < ε * ‖u‖²`. -/
theorem rewiredSquareLatticeGraph_signless_inf_zero {ε : ℝ} (hε : 0 < ε) :
    ∃ u : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2, u ≠ 0 ∧ (Function.support ⇑u).Finite ∧
      graphSignlessEnergy rewiredSquareLatticeGraph u < ε * ‖u‖ ^ 2 := by
  obtain ⟨R, hR_gt⟩ := exists_nat_gt (64 / ε)
  let N : ℕ := R + 1
  let Ω : Finset (Fin 2 → ℤ) :=
    Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (10 : ℤ) (10 + (N : ℤ))
  let B : Finset (Fin 2 → ℤ) :=
    Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (9 : ℤ) (11 + (N : ℤ))
  let I : Finset (Fin 2 → ℤ) :=
    Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (11 : ℤ) (9 + (N : ℤ))
  have hΩ_sub_B : Ω ⊆ B := by
    intro x hx; simp only [Ω, B, Fintype.mem_piFinset, mem_Icc] at hx ⊢
    exact fun i ↦ ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  have hI_sub_B : I ⊆ B := by
    intro x hx; simp only [I, B, Fintype.mem_piFinset, mem_Icc] at hx ⊢
    exact fun i ↦ ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
  have hcard_Ω : Ω.card = (N + 1) ^ 2 := by
    have hc : (10 + (N : ℤ) + 1 - 10).toNat = N + 1 := by omega
    simp [Ω, hc, sq]
  have hcard_B : B.card = (N + 3) ^ 2 := by
    have hc : (11 + (N : ℤ) + 1 - 9).toNat = N + 3 := by omega
    simp [B, hc, sq]
  have hcard_I : I.card = (N - 1) ^ 2 := by
    have hc : (9 + (N : ℤ) + 1 - 11).toNat = N - 1 := by omega
    simp [I, hc, sq]
  let alt : (Fin 2 → ℤ) → ℂ := fun x ↦ if (x 0 + x 1) % 2 = 0 then 1 else -1
  let u₀ : (Fin 2 → ℤ) → ℂ := fun x ↦ if x ∈ Ω then alt x else 0
  have hu₀_supp : (Function.support u₀).Finite :=
    Ω.finite_toSet.subset fun x hx ↦ by
      by_contra hxΩ
      exact hx (ite_eq_right_iff.mpr fun h ↦ (hxΩ h).elim)
  let u : lp (fun _ : Fin 2 → ℤ ↦ ℂ) 2 :=
    ⟨u₀, (memℓp_zero hu₀_supp).of_exponent_ge zero_le_two⟩
  have hu_ne : u ≠ 0 := by
    intro h0
    have hx : u ![10, 10] = 0 := by rw [h0]; rfl
    have hm : (![10, 10] : Fin 2 → ℤ) ∈ Ω := by
      simp only [Ω, Fintype.mem_piFinset, mem_Icc, Fin.forall_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one]; omega
    change u₀ ![10, 10] = 0 at hx
    simp [u₀, hm, alt] at hx
  have hu_norm : ‖u‖ ^ 2 = ((N + 1 : ℝ) ^ 2) := by
    rw [lp_two_norm_sq_eq_tsum, tsum_eq_sum (s := Ω)]
    · have h1 : ∀ x ∈ Ω, ‖u x‖ ^ 2 = (1 : ℝ) := fun x hx ↦ by
        change ‖u₀ x‖ ^ 2 = 1; dsimp [u₀, alt]; rw [ite_eq_left_iff.mpr fun h ↦ (h hx).elim]
        split_ifs <;> simp
      rw [sum_congr rfl h1, sum_const, hcard_Ω, nsmul_eq_mul, mul_one]; push_cast; rfl
    · intro x hx
      change ‖u₀ x‖ ^ 2 = 0; simp [u₀, hx]
  have hloc_out : ∀ x ∉ B,
      (∑' y : rewiredSquareLatticeGraph.neighborSet x, ‖u x + u y‖ ^ 2) / 2 = 0 := by
    intro x hxB
    have hxΩ : x ∉ Ω := fun hx ↦ hxB (hΩ_sub_B hx)
    have hyΩ : ∀ y : rewiredSquareLatticeGraph.neighborSet x, (y : Fin 2 → ℤ) ∉ Ω := by
      rintro ⟨y, hxy⟩ hy
      apply hxB
      have hyx : rewiredSquareLatticeGraph.Adj y x := hxy.symm
      rw [rewiredSquareLatticeGraph_adj] at hyx
      simp only [Ω, B, Fintype.mem_piFinset, mem_Icc, Fin.forall_fin_two] at hy ⊢
      rcases hyx with ⟨hsq, _⟩ | hins
      · rw [squareLatticeGraph_adj, Fin.sum_univ_two] at hsq
        have hstep0 : |x 0 - y 0| ≤ 1 := by linarith [abs_nonneg (x 1 - y 1)]
        have hstep1 : |x 1 - y 1| ≤ 1 := by linarith [abs_nonneg (x 0 - y 0)]
        have hb0 := abs_le.mp hstep0
        have hb1 := abs_le.mp hstep1
        omega
      · simp only [rewiredInsertedEdges, Set.mem_insert_iff, Set.mem_singleton_iff,
          Sym2.eq_iff, vec2_eq_iff, Matrix.cons_val_zero, Matrix.cons_val_one] at hins
        omega
    have hz : ∀ y : rewiredSquareLatticeGraph.neighborSet x, ‖u x + u y‖ ^ 2 = 0 := fun y ↦ by
      change ‖u₀ x + u₀ y‖ ^ 2 = 0; simp [u₀, hxΩ, hyΩ y]
    simp [hz]
  have hloc_in : ∀ x ∈ I,
      (∑' y : rewiredSquareLatticeGraph.neighborSet x, ‖u x + u y‖ ^ 2) / 2 = 0 := by
    intro x hxI
    have hxΩ : x ∈ Ω := by
      simp only [I, Ω, Fintype.mem_piFinset, mem_Icc] at hxI ⊢
      exact fun i ↦ ⟨by linarith [(hxI i).1], by linarith [(hxI i).2]⟩
    have hz : ∀ y : rewiredSquareLatticeGraph.neighborSet x, ‖u x + u y‖ ^ 2 = 0 := by
      rintro ⟨y, hxy⟩
      have hadj_xy : rewiredSquareLatticeGraph.Adj x y := hxy
      have hsq : squareLatticeGraph.Adj x y := by
        rw [rewiredSquareLatticeGraph_adj] at hadj_xy
        rcases hadj_xy with ⟨hsq, _⟩ | hins
        · exact hsq
        · exfalso
          simp only [I, Fintype.mem_piFinset, mem_Icc, Fin.forall_fin_two] at hxI
          simp only [rewiredInsertedEdges, Set.mem_insert_iff, Set.mem_singleton_iff,
            Sym2.eq_iff, vec2_eq_iff, Matrix.cons_val_zero, Matrix.cons_val_one] at hins
          omega
      have hpar_ne : hypercubicParityColor x ≠ hypercubicParityColor y :=
        hypercubicParityColor_ne_of_sum_abs_eq_one hsq
      rw [squareLatticeGraph_adj, Fin.sum_univ_two] at hsq
      have hstep0 : |y 0 - x 0| ≤ 1 := by linarith [abs_nonneg (y 1 - x 1)]
      have hstep1 : |y 1 - x 1| ≤ 1 := by linarith [abs_nonneg (y 0 - x 0)]
      have hyΩ : y ∈ Ω := by
        have hb0 := abs_le.mp hstep0
        have hb1 := abs_le.mp hstep1
        simp only [I, Ω, Fintype.mem_piFinset, mem_Icc, Fin.forall_fin_two] at hxI ⊢
        omega
      have hpar : (x 0 + x 1) % 2 = 0 ↔ (y 0 + y 1) % 2 ≠ 0 := by
        have hne : ((x 0 + x 1) % 2).toNat ≠ ((y 0 + y 1) % 2).toNat := by
          intro heq
          apply hpar_ne
          apply Fin.ext
          rw [hypercubicParityColor_val, hypercubicParityColor_val,
            Fin.sum_univ_two, Fin.sum_univ_two]
          exact heq
        have hx0 : 0 ≤ (x 0 + x 1) % 2 := Int.emod_nonneg _ (by omega)
        have hx2 : (x 0 + x 1) % 2 < 2 := Int.emod_lt_of_pos _ (by omega)
        have hy0 : 0 ≤ (y 0 + y 1) % 2 := Int.emod_nonneg _ (by omega)
        have hy2 : (y 0 + y 1) % 2 < 2 := Int.emod_lt_of_pos _ (by omega)
        omega
      change ‖u₀ x + u₀ y‖ ^ 2 = 0
      dsimp [u₀, alt]
      rw [ite_eq_left_iff.mpr fun h ↦ (h hxΩ).elim, ite_eq_left_iff.mpr fun h ↦ (h hyΩ).elim]
      by_cases hp : (x 0 + x 1) % 2 = 0
      · simp [hp, hpar.mp hp]
      · have hq : (y 0 + y 1) % 2 = 0 := by
          by_contra hq; exact hp (hpar.mpr hq)
        simp [hp, hq]
    simp [hz]
  have hloc_le : ∀ x : Fin 2 → ℤ,
      (∑' y : rewiredSquareLatticeGraph.neighborSet x, ‖u x + u y‖ ^ 2) / 2 ≤ 8 := by
    intro x
    rcases isRegularOfDeg_rewiredSquareLatticeGraph x with ⟨s, hs, hcard⟩
    have htsum := tsum_neighborSet_eq_sum hs fun y ↦ ‖u x + u y‖ ^ 2
    rw [htsum]
    have hnorm_le : ∀ z : Fin 2 → ℤ, ‖u z‖ ^ 2 ≤ 1 := fun z ↦ by
      change ‖u₀ z‖ ^ 2 ≤ 1; dsimp [u₀, alt]; split_ifs <;> simp
    have hterm : ∀ y ∈ s, ‖u x + u y‖ ^ 2 ≤ 4 := fun y _ ↦ by
      have h := complex_norm_sub_sq_le (u x) (-u y)
      rw [sub_neg_eq_add, norm_neg] at h
      linarith [hnorm_le x, hnorm_le y]
    have hsum_le : ∑ y ∈ s, ‖u x + u y‖ ^ 2 ≤ 16 := by
      calc
        ∑ y ∈ s, ‖u x + u y‖ ^ 2 ≤ ∑ _y ∈ s, (4 : ℝ) := sum_le_sum hterm
        _ = 16 := by rw [sum_const, hcard]; norm_num
    linarith
  have henergy_le : graphSignlessEnergy rewiredSquareLatticeGraph u ≤ 64 * (N : ℝ) + 64 := by
    rw [graphSignlessEnergy_def, tsum_eq_sum hloc_out, ← sum_sdiff hI_sub_B,
      sum_eq_zero hloc_in, add_zero]
    calc
      ∑ x ∈ B \ I, (∑' y : rewiredSquareLatticeGraph.neighborSet x, ‖u x + u y‖ ^ 2) / 2
          ≤ ∑ _x ∈ B \ I, (8 : ℝ) := sum_le_sum fun x _ ↦ hloc_le x
      _ = 8 * (((B \ I).card : ℕ) : ℝ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ = 64 * (N : ℝ) + 64 := by
            rw [card_sdiff_of_subset hI_sub_B, hcard_B, hcard_I]
            have hle : (N - 1) ^ 2 ≤ (N + 3) ^ 2 := Nat.pow_le_pow_left (by omega) 2
            have hsub : (N + 3) ^ 2 - (N - 1) ^ 2 = 8 * N + 8 := by
              have hN1 : 1 ≤ N := by omega
              zify [hle, hN1]; ring
            rw [hsub]; push_cast; ring
  refine ⟨u, hu_ne, hu₀_supp, ?_⟩
  rw [hu_norm]
  have h64_lt : (64 : ℝ) < ε * (N : ℝ) := by
    have hmul : 64 < (R : ℝ) * ε := (div_lt_iff₀ hε).mp hR_gt
    have hN : (N : ℝ) = (R : ℝ) + 1 := by simp [N]
    nlinarith
  have hquad : 64 * (N : ℝ) + 64 < ε * (N + 1 : ℝ) ^ 2 := by
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hstep : 64 * ((N : ℝ) + 1) < (ε * (N : ℝ)) * ((N : ℝ) + 1) :=
      mul_lt_mul_of_pos_right h64_lt hpos
    nlinarith
  linarith

end Papers.arxiv_2510_15546
