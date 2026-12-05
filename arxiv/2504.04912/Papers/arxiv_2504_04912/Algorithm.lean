module

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yair Censor and Alexander J. Zaslavski, "An iterative process for the feasibility-seeking problem
with sets that are unions of convex sets", arXiv:2504.04912 (v1),
https://arxiv.org/abs/2504.04912v1.
Original paper copyright (c) 2025 Yair Censor and Alexander J. Zaslavski (and supplied notice
"(c) 2022 Communications in Optimization Theory"), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5,
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors or copyright
holders is implied. See Papers/arxiv_2504_04912/README.md.
-/

public import Papers.arxiv_2504_04912.Defs

/-!
# The Feasibility-Seeking Problem and PUCS Iterative Algorithm for Unions of Convex Sets

This module formalizes under standard Lean axioms the union-of-convex-sets (UCS) feasibility
problem, the cyclic control sequence and appended wraparound family, the uniform piece-selectivity
condition, and the Projections onto Unions of Convex Sets (PUCS) iterative algorithm from
Yair Censor and Alexander J. Zaslavski, *An iterative process for the feasibility-seeking problem
with sets that are unions of convex sets*, `arXiv:2504.04912v1`.

Working over general normed, real inner product, and complete real Hilbert spaces `H` (without
finite-dimensionality assumptions except for a concrete planar counterexample on
`EuclideanSpace ℝ (Fin 2)`), we establish:

1. **UCS families and intersection targets**: indexed families `C i j` of UCS decompositions,
   their union sets `ucsLargeSet C i = ⋃ j, C i j` with unique piece membership, and the target
   feasible intersection `ucsIntersection C = ⋂ i, ucsLargeSet C i`.
2. **Wraparound indexing and cyclic control**: the cyclic successor `cyclicSucc` on `Fin m`, the
   appended `(m + 1)`-set family duplicating the first UCS set at `Fin.last m` without altering
   `ucsIntersection`, and the recursive `0`-indexed control sequence `cyclicControl` together with
   its `1`-indexed modular bridge.
3. **Uniform piece selectivity**: `IsPieceSelective`, the induced transition map `pieceTransition`,
   the equivalence with strict infimum-distance dominance in complete Hilbert spaces, the convex
   piece-selection sufficient condition when metric projections onto every cyclic successor union
   are singletons, and a planar counterexample demonstrating that omitting the wraparound index
   `i = m` allows `IsPieceSelective` to fail even when the intersection is nonempty.
4. **The PUCS algorithm and first-sweep pruning**: the piece-index trajectory `pucsPieceIndex`,
   explicit Hilbert-space iterate sequence `pucsIter`, relational projection-orbit predicate
   `IsPUCSOrbit` and their equivalence, the first-sweep discarded index set `pucsDiscardedSet` and
   retained index set `pucsRetainedSet`, post-sweep shift invariance of retained orbits, non-full
   discarding whenever `ucsIntersection C` is nonempty, and the representation of each feasible
   branch `ucsIntersection C ∩ C ⟨0, hC.pos⟩ r` as a closed convex intersection of cycle pieces.

## Main declarations

* `ucsLargeSet`, `ucsIntersection`, `IsUCSFamily`,
  `existsUnique_piece_mem_of_mem_ucsLargeSet`: UCS families, large union sets, unique
  piece membership, and feasible intersections.
* `cyclicSucc`, `finAppendedIndex`, `appendedNumPieces`,
  `appendedUCSFamily`, `ucsIntersection_appendedUCSFamily`,
  `cyclicControl`, `val_cyclicControl_sub_one_add_one`: cyclic successor,
  appended `(m + 1)`-set family, and cyclic control sequence.
* `IsPieceSelective`, `isPieceSelective_iff_appended`,
  `pieceTransition`, `metricProjSet_eq_singleton_ucsPieceProj_of_mem`,
  `Papers.arxiv_2504_04912.isPieceSelective_iff_forall_infDist_lt`,
  `Papers.arxiv_2504_04912.isPieceSelective_of_forall_singleton`,
  `Papers.arxiv_2504_04912.exists_isUCSFamily_singleton_lt_pred_not_isPieceSelective`: uniform piece
  selectivity, piece transitions, singleton-projection sufficiency, and wraparound counterexample.
* `pucsPieceIndex`, `pucsIter`, `IsPUCSOrbit`,
  `isPUCSOrbit_pucsIter`, `eq_pucsIter_of_isPUCSOrbit`,
  `Papers.arxiv_2504_04912.pucsFirstSweepEndPiece`, `Papers.arxiv_2504_04912.pucsDiscardedSet`,
  `pucsRetainedSet`, `IsPUCSOrbit.shift_of_mem_pucsRetainedSet`,
  `Papers.arxiv_2504_04912.mem_piece_pucsPieceIndex_of_mem_ucsIntersection_inter`,
  `Papers.arxiv_2504_04912.mem_pucsRetainedSet_of_inter_nonempty`,
  `pucsDiscardedSet_ne_univ`, `pucsRetainedSet_nonempty`,
  `pucsCyclePiece`, `ucsIntersection_inter_piece_eq_iInter`,
  `Papers.arxiv_2504_04912.convex_ucsIntersection_inter_piece`,
  `IsPUCSOrbit.mem_pucsCyclePiece_of_mem_pucsRetainedSet`: PUCS piece indices,
  iterates, projection orbits, first-sweep pruning, periodicity, and convex branch decomposition.

## Source correspondence

* Section 3, Problem 3.4 (`\label{prob:problem}`, `\eqref{eq:USC-set copy(2)}`, `\eqref{eq: (8)}`,
  lines 218–236): `Papers.arxiv_2504_04912.IsUCSFamily`, `Papers.arxiv_2504_04912.ucsLargeSet`,
  `existsUnique_piece_mem_of_mem_ucsLargeSet`, `ucsIntersection`.
* Section 4, appended `(m + 1)`-st UCS set (`\eqref{eq:additional-set}`, lines 248–252):
  `cyclicSucc`, `finAppendedIndex`, `appendedNumPieces`,
  `Papers.arxiv_2504_04912.appendedUCSFamily`, `Papers.arxiv_2504_04912.appendedNumPieces_last`,
  `appendedUCSFamily_last`, `ucsLargeSet_appendedUCSFamily_last`,
  `IsUCSFamily.appended`, `ucsIntersection_appendedUCSFamily`.
* Section 4, Condition 4.1 (`\label{cond:condition}`, `\eqref{eq:3.4}`, `\eqref{eq:3.5}`,
  lines 255–271): `IsPieceSelective`, `isPieceSelective_iff_appended`,
  `pieceTransition`, `metricProjSet_eq_of_mem_pieceTransition`,
  `Papers.arxiv_2504_04912.infDist_pieceTransition_lt`,
  `Papers.arxiv_2504_04912.metricProjSet_eq_singleton_ucsPieceProj_of_mem`,
  `Papers.arxiv_2504_04912.isPieceSelective_iff_forall_infDist_lt`.
* Section 4, Proposition 4.3 application remark (lines 278–280):
  `Papers.arxiv_2504_04912.isPieceSelective_of_forall_singleton`,
  `Papers.arxiv_2504_04912.exists_isUCSFamily_singleton_lt_pred_not_isPieceSelective`.
* Section 4, cyclic control sequence (lines 282–288): `Papers.arxiv_2504_04912.cyclicControl`,
  `val_cyclicControl`, `val_cyclicControl_sub_one_add_one`.
* Section 4, Algorithm 1 (`\eqref{algeq:init}`, `\eqref{algeq:parameter}`, `\eqref{eq:the-set-R}`,
  lines 294–401): `Papers.arxiv_2504_04912.pucsPieceIndex`, `Papers.arxiv_2504_04912.pucsIter`,
  `Papers.arxiv_2504_04912.IsPUCSOrbit`, `Papers.arxiv_2504_04912.isPUCSOrbit_pucsIter`,
  `eq_pucsIter_of_isPUCSOrbit`, `pucsFirstSweepEndPiece`,
  `Papers.arxiv_2504_04912.pucsDiscardedSet`, `Papers.arxiv_2504_04912.pucsRetainedSet`,
  `Papers.arxiv_2504_04912.IsPUCSOrbit.mem_first_piece_of_mem_pucsRetainedSet`,
  `Papers.arxiv_2504_04912.IsPUCSOrbit.shift_of_mem_pucsRetainedSet`,
  `Papers.arxiv_2504_04912.mem_piece_pucsPieceIndex_of_mem_ucsIntersection_inter`,
  `Papers.arxiv_2504_04912.mem_pucsRetainedSet_of_inter_nonempty`,
  `Papers.arxiv_2504_04912.notMem_pucsDiscardedSet_of_inter_nonempty`,
  `pucsDiscardedSet_ne_univ`, `pucsRetainedSet_nonempty`,
  `pucsCyclePiece`, `ucsIntersection_inter_piece_eq_iInter`,
  `Papers.arxiv_2504_04912.isClosed_ucsIntersection_inter_piece`,
  `Papers.arxiv_2504_04912.convex_ucsIntersection_inter_piece`,
  `Papers.arxiv_2504_04912.IsPUCSOrbit.mem_pucsCyclePiece_of_mem_pucsRetainedSet`.
-/

@[expose] public section

open Metric Set

namespace Papers.arxiv_2504_04912

/-! ### Cyclic successor, appended index map, and cyclic control sequence -/

/-- Cyclic successor on `Fin m`, mapping `i` to `(i.val + 1) % m`. -/
def cyclicSucc {m : ℕ} (i : Fin m) : Fin m :=
  ⟨(i.val + 1) % m, Nat.mod_lt _ i.pos⟩

/-- Defining formula for `Papers.arxiv_2504_04912.cyclicSucc`. -/
theorem cyclicSucc_def {m : ℕ} (i : Fin m) :
    cyclicSucc i = ⟨(i.val + 1) % m, Nat.mod_lt _ i.pos⟩ := rfl

@[simp, grind =]
theorem val_cyclicSucc {m : ℕ} (i : Fin m) :
    (cyclicSucc i).val = (i.val + 1) % m := rfl

/-- Index map from the appended `(m + 1)`-element index type `Fin (m + 1)` onto `Fin m`, sending
`0, ..., m - 1` to themselves and the wraparound index `m` (`Fin.last m`) back to `0`. -/
def finAppendedIndex {m : ℕ} (hm : 0 < m) (i : Fin (m + 1)) : Fin m :=
  ⟨i.val % m, Nat.mod_lt _ hm⟩

/-- Defining formula for `Papers.arxiv_2504_04912.finAppendedIndex`. -/
theorem finAppendedIndex_def {m : ℕ} (hm : 0 < m) (i : Fin (m + 1)) :
    finAppendedIndex hm i = ⟨i.val % m, Nat.mod_lt _ hm⟩ := rfl

@[simp, grind =]
theorem val_finAppendedIndex {m : ℕ} (hm : 0 < m) (i : Fin (m + 1)) :
    (finAppendedIndex hm i).val = i.val % m := rfl

@[simp]
theorem finAppendedIndex_castSucc {m : ℕ} (hm : 0 < m) (i : Fin m) :
    finAppendedIndex hm i.castSucc = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

@[simp]
theorem finAppendedIndex_last {m : ℕ} (hm : 0 < m) :
    finAppendedIndex hm (Fin.last m) = ⟨0, hm⟩ :=
  Fin.ext (Nat.mod_self m)

@[simp]
theorem finAppendedIndex_succ {m : ℕ} (hm : 0 < m) (i : Fin m) :
    finAppendedIndex hm i.succ = cyclicSucc i := rfl

/-- Piece-count function for the appended `(m + 1)`-set family, duplicating `numPieces ⟨0, hm⟩` at
`Fin.last m`. -/
def appendedNumPieces {m : ℕ} (hm : 0 < m) (numPieces : Fin m → ℕ) (i : Fin (m + 1)) : ℕ :=
  numPieces (finAppendedIndex hm i)

/-- Defining formula for `Papers.arxiv_2504_04912.appendedNumPieces`. -/
theorem appendedNumPieces_def {m : ℕ} (hm : 0 < m) (numPieces : Fin m → ℕ) (i : Fin (m + 1)) :
    appendedNumPieces hm numPieces i = numPieces (finAppendedIndex hm i) := rfl

@[simp]
theorem appendedNumPieces_castSucc {m : ℕ} (hm : 0 < m) (numPieces : Fin m → ℕ) (i : Fin m) :
    appendedNumPieces hm numPieces i.castSucc = numPieces i :=
  congrArg numPieces (finAppendedIndex_castSucc hm i)

/-- At the appended `(m + 1)`-st slot `Fin.last m`, the number of pieces equals the piece count
`numPieces ⟨0, hm⟩` of the first UCS set. -/
@[simp]
theorem appendedNumPieces_last {m : ℕ} (hm : 0 < m) (numPieces : Fin m → ℕ) :
    appendedNumPieces hm numPieces (Fin.last m) = numPieces ⟨0, hm⟩ :=
  congrArg numPieces (finAppendedIndex_last hm)

@[simp]
theorem appendedNumPieces_succ {m : ℕ} (hm : 0 < m) (numPieces : Fin m → ℕ) (i : Fin m) :
    appendedNumPieces hm numPieces i.succ = numPieces (cyclicSucc i) := rfl

/-- Recursive `0`-indexed cyclic control sequence in `Fin m`, starting at `⟨0, hm⟩` and advancing
at each step via `cyclicSucc`. -/
def cyclicControl {m : ℕ} (hm : 0 < m) : ℕ → Fin m
  | 0 => ⟨0, hm⟩
  | k + 1 => cyclicSucc (cyclicControl hm k)

@[simp]
theorem cyclicControl_zero {m : ℕ} (hm : 0 < m) :
    cyclicControl hm 0 = ⟨0, hm⟩ := rfl

@[simp]
theorem cyclicControl_succ {m : ℕ} (hm : 0 < m) (k : ℕ) :
    cyclicControl hm (k + 1) = cyclicSucc (cyclicControl hm k) := rfl

/-- The numerical value of `cyclicControl hm k` is `k % m`. -/
@[simp, grind =]
theorem val_cyclicControl {m : ℕ} (hm : 0 < m) (k : ℕ) :
    (cyclicControl hm k).val = k % m := by
  induction k with
  | zero => exact (Nat.zero_mod m).symm
  | succ k ih =>
    rw [cyclicControl_succ, val_cyclicSucc, ih, Nat.mod_add_mod]

/-- Closed-form modular expression for `Papers.arxiv_2504_04912.cyclicControl`. -/
theorem cyclicControl_eq_mod {m : ℕ} (hm : 0 < m) (k : ℕ) :
    cyclicControl hm k = ⟨k % m, Nat.mod_lt k hm⟩ :=
  Fin.ext (val_cyclicControl hm k)

/-- On indices `i < m` within the first sweep, `cyclicControl hm i` equals `⟨i, hi⟩`. -/
theorem cyclicControl_of_lt {m : ℕ} (hm : 0 < m) {i : ℕ} (hi : i < m) :
    cyclicControl hm i = ⟨i, hi⟩ :=
  Fin.ext ((val_cyclicControl hm i).trans (Nat.mod_eq_of_lt hi))

/-- Evaluating `cyclicControl hm` at `i.val` for `i : Fin m` recovers `i`. -/
theorem cyclicControl_coe {m : ℕ} (hm : 0 < m) (i : Fin m) :
    cyclicControl hm i.val = i :=
  cyclicControl_of_lt hm i.isLt

/-- After one full sweep of `m` steps, `cyclicControl hm m` returns to `⟨0, hm⟩`. -/
theorem cyclicControl_self {m : ℕ} (hm : 0 < m) :
    cyclicControl hm m = ⟨0, hm⟩ :=
  Fin.ext ((val_cyclicControl hm m).trans (Nat.mod_self m))

/-- Periodicity of `cyclicControl` under adding any multiple `q * m` on the right. -/
theorem cyclicControl_add_mul_right {m : ℕ} (hm : 0 < m) (k q : ℕ) :
    cyclicControl hm (k + q * m) = cyclicControl hm k :=
  Fin.ext (by rw [val_cyclicControl, val_cyclicControl, Nat.add_mul_mod_self_right])

/-- At every exact multiple `q * m`, `cyclicControl hm (q * m)` equals `⟨0, hm⟩`. -/
theorem cyclicControl_mul_right {m : ℕ} (hm : 0 < m) (q : ℕ) :
    cyclicControl hm (q * m) = ⟨0, hm⟩ := by
  simpa only [Nat.zero_add, cyclicControl_zero] using cyclicControl_add_mul_right hm 0 q

/-- Periodicity of `cyclicControl` under adding `q * m` on the left. -/
theorem cyclicControl_mul_add {m : ℕ} (hm : 0 < m) (q k : ℕ) :
    cyclicControl hm (q * m + k) = cyclicControl hm k := by
  rw [Nat.add_comm, cyclicControl_add_mul_right]

/-- For every positive step index `1 ≤ k`, `cyclicControl hm k` is the cyclic successor of
`cyclicControl hm (k - 1)`. -/
theorem cyclicControl_eq_cyclicSucc_sub_one {m : ℕ} (hm : 0 < m) {k : ℕ} (hk : 1 ≤ k) :
    cyclicControl hm k = cyclicSucc (cyclicControl hm (k - 1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 1 n]
  rfl

/-- Bridge to the `1`-indexed cyclic control sequence `i(k) = (k - 1) mod m + 1` for `1 ≤ k`. -/
theorem val_cyclicControl_sub_one_add_one {m : ℕ} (hm : 0 < m) {k : ℕ} (hk : 1 ≤ k) :
    (cyclicControl hm (k - 1)).val + 1 = (k - 1) % m + 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [Nat.add_sub_cancel_left, val_cyclicControl]

/-! ### Large union sets, target intersection, and appended set families -/

section SetFamily

variable {H : Type*}

private lemma family_apply_cast {m : ℕ} {numPieces : Fin m → ℕ}
    (C : ∀ i : Fin m, Fin (numPieces i) → Set H) {a b : Fin m} (h : a = b)
    (j : Fin (numPieces a)) :
    C b (Fin.cast (congrArg numPieces h) j) = C a j := by
  cases h
  rfl

private lemma family_apply_cast_symm {m : ℕ} {numPieces : Fin m → ℕ}
    (C : ∀ i : Fin m, Fin (numPieces i) → Set H) {a b : Fin m} (h : a = b)
    (j : Fin (numPieces b)) :
    C a (Fin.cast (congrArg numPieces h).symm j) = C b j := by
  cases h
  rfl

/-- The `i`-th large set `⋃ j, C i j` of an indexed piece family `C`. -/
def ucsLargeSet {m : ℕ} {numPieces : Fin m → ℕ}
    (C : ∀ i : Fin m, Fin (numPieces i) → Set H) (i : Fin m) : Set H :=
  ⋃ j : Fin (numPieces i), C i j

/-- Defining formula for `Papers.arxiv_2504_04912.ucsLargeSet`. -/
theorem ucsLargeSet_def {m : ℕ} {numPieces : Fin m → ℕ}
    (C : ∀ i : Fin m, Fin (numPieces i) → Set H) (i : Fin m) :
    ucsLargeSet C i = ⋃ j : Fin (numPieces i), C i j := rfl

@[simp, grind =]
theorem mem_ucsLargeSet_iff {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} {i : Fin m} {x : H} :
    x ∈ ucsLargeSet C i ↔ ∃ j : Fin (numPieces i), x ∈ C i j :=
  Set.mem_iUnion

/-- The feasible target intersection `⋂ i, ucsLargeSet C i` of all `m` large sets. -/
def ucsIntersection {m : ℕ} {numPieces : Fin m → ℕ}
    (C : ∀ i : Fin m, Fin (numPieces i) → Set H) : Set H :=
  ⋂ i : Fin m, ucsLargeSet C i

/-- Defining formula for `Papers.arxiv_2504_04912.ucsIntersection`. -/
theorem ucsIntersection_def {m : ℕ} {numPieces : Fin m → ℕ}
    (C : ∀ i : Fin m, Fin (numPieces i) → Set H) :
    ucsIntersection C = ⋂ i : Fin m, ucsLargeSet C i := rfl

@[simp, grind =]
theorem mem_ucsIntersection_iff {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} {x : H} :
    x ∈ ucsIntersection C ↔ ∀ i : Fin m, x ∈ ucsLargeSet C i :=
  Set.mem_iInter

/-- Appended `(m + 1)`-set family duplicating `C ⟨0, hm⟩` at `Fin.last m`. -/
def appendedUCSFamily {m : ℕ} {numPieces : Fin m → ℕ} (hm : 0 < m)
    (C : ∀ i : Fin m, Fin (numPieces i) → Set H) (i : Fin (m + 1)) :
    Fin (appendedNumPieces hm numPieces i) → Set H :=
  C (finAppendedIndex hm i)

/-- Defining formula for `Papers.arxiv_2504_04912.appendedUCSFamily`. -/
theorem appendedUCSFamily_def {m : ℕ} {numPieces : Fin m → ℕ} (hm : 0 < m)
    (C : ∀ i : Fin m, Fin (numPieces i) → Set H) (i : Fin (m + 1)) :
    appendedUCSFamily hm C i = C (finAppendedIndex hm i) := rfl

/-- On each original index `i.castSucc`, `appendedUCSFamily hm C` agrees piece-by-piece with
`C i`. -/
theorem appendedUCSFamily_castSucc {m : ℕ} {numPieces : Fin m → ℕ} (hm : 0 < m)
    (C : ∀ i : Fin m, Fin (numPieces i) → Set H) (i : Fin m) (j : Fin (numPieces i)) :
    appendedUCSFamily hm C i.castSucc
        (Fin.cast (appendedNumPieces_castSucc hm numPieces i).symm j) =
      C i j :=
  family_apply_cast_symm C (finAppendedIndex_castSucc hm i) j

/-- At `Fin.last m`, the appended family duplicates every inner piece `C ⟨0, hm⟩ j` of the first
UCS set. -/
theorem appendedUCSFamily_last {m : ℕ} {numPieces : Fin m → ℕ} (hm : 0 < m)
    (C : ∀ i : Fin m, Fin (numPieces i) → Set H) (j : Fin (numPieces ⟨0, hm⟩)) :
    appendedUCSFamily hm C (Fin.last m)
        (Fin.cast (appendedNumPieces_last hm numPieces).symm j) =
      C ⟨0, hm⟩ j :=
  family_apply_cast_symm C (finAppendedIndex_last hm) j

@[simp]
theorem appendedUCSFamily_succ {m : ℕ} {numPieces : Fin m → ℕ} (hm : 0 < m)
    (C : ∀ i : Fin m, Fin (numPieces i) → Set H) (i : Fin m) :
    appendedUCSFamily hm C i.succ = C (cyclicSucc i) := rfl

/-- Every large union set of `appendedUCSFamily hm C` at `i` equals the large union set of `C` at
`finAppendedIndex hm i`. -/
theorem ucsLargeSet_appendedUCSFamily {m : ℕ} {numPieces : Fin m → ℕ} (hm : 0 < m)
    (C : ∀ i : Fin m, Fin (numPieces i) → Set H) (i : Fin (m + 1)) :
    ucsLargeSet (appendedUCSFamily hm C) i = ucsLargeSet C (finAppendedIndex hm i) := rfl

@[simp]
theorem ucsLargeSet_appendedUCSFamily_castSucc {m : ℕ} {numPieces : Fin m → ℕ} (hm : 0 < m)
    (C : ∀ i : Fin m, Fin (numPieces i) → Set H) (i : Fin m) :
    ucsLargeSet (appendedUCSFamily hm C) i.castSucc = ucsLargeSet C i :=
  congrArg (ucsLargeSet C) (finAppendedIndex_castSucc hm i)

/-- At `Fin.last m`, the appended large set equals the first large set `ucsLargeSet C ⟨0, hm⟩`. -/
@[simp]
theorem ucsLargeSet_appendedUCSFamily_last {m : ℕ} {numPieces : Fin m → ℕ} (hm : 0 < m)
    (C : ∀ i : Fin m, Fin (numPieces i) → Set H) :
    ucsLargeSet (appendedUCSFamily hm C) (Fin.last m) = ucsLargeSet C ⟨0, hm⟩ :=
  congrArg (ucsLargeSet C) (finAppendedIndex_last hm)

@[simp]
theorem ucsLargeSet_appendedUCSFamily_succ {m : ℕ} {numPieces : Fin m → ℕ} (hm : 0 < m)
    (C : ∀ i : Fin m, Fin (numPieces i) → Set H) (i : Fin m) :
    ucsLargeSet (appendedUCSFamily hm C) i.succ = ucsLargeSet C (cyclicSucc i) := rfl

/-- Appending a duplicate copy of the first UCS set leaves `ucsIntersection` unchanged. -/
theorem ucsIntersection_appendedUCSFamily {m : ℕ} {numPieces : Fin m → ℕ} (hm : 0 < m)
    (C : ∀ i : Fin m, Fin (numPieces i) → Set H) :
    ucsIntersection (appendedUCSFamily hm C) = ucsIntersection C := by
  ext x
  simp only [mem_ucsIntersection_iff, ucsLargeSet_appendedUCSFamily]
  refine ⟨fun h i ↦ ?_, fun h i ↦ h (finAppendedIndex hm i)⟩
  simpa only [finAppendedIndex_castSucc] using h i.castSucc

end SetFamily

/-! ### Metric piece selectivity and relational PUCS projection orbits -/

section NormedAddCommGroup

variable {H : Type*} [NormedAddCommGroup H]

/-- Uniform piece-selectivity condition for an indexed family `C`: for each set index `i` and piece
index `j`, there exists a unique piece index `θ` in `cyclicSucc i` such that for every `x ∈ C i j`,
the metric projection onto `ucsLargeSet C (cyclicSucc i)` coincides with the metric projection onto
`C (cyclicSucc i) θ` and `C (cyclicSucc i) θ` is strictly closer to `x` than every other piece of
`cyclicSucc i`. -/
def IsPieceSelective {m : ℕ} {numPieces : Fin m → ℕ}
    (C : ∀ i : Fin m, Fin (numPieces i) → Set H) : Prop :=
  ∀ (i : Fin m) (j : Fin (numPieces i)),
    ∃! θ : Fin (numPieces (cyclicSucc i)),
      ∀ x ∈ C i j,
        NormedSpace.metricProjSet (ucsLargeSet C (cyclicSucc i)) x =
          NormedSpace.metricProjSet (C (cyclicSucc i) θ) x ∧
        ∀ ℓ : Fin (numPieces (cyclicSucc i)), ℓ ≠ θ →
          Metric.infDist x (C (cyclicSucc i) θ) < Metric.infDist x (C (cyclicSucc i) ℓ)

/-- Defining formula for `Papers.arxiv_2504_04912.IsPieceSelective`. -/
theorem isPieceSelective_def {m : ℕ} {numPieces : Fin m → ℕ}
    (C : ∀ i : Fin m, Fin (numPieces i) → Set H) :
    IsPieceSelective C =
      (∀ (i : Fin m) (j : Fin (numPieces i)),
        ∃! θ : Fin (numPieces (cyclicSucc i)),
          ∀ x ∈ C i j,
            NormedSpace.metricProjSet (ucsLargeSet C (cyclicSucc i)) x =
              NormedSpace.metricProjSet (C (cyclicSucc i) θ) x ∧
            ∀ ℓ : Fin (numPieces (cyclicSucc i)), ℓ ≠ θ →
              Metric.infDist x (C (cyclicSucc i) θ) < Metric.infDist x (C (cyclicSucc i) ℓ)) := rfl

@[simp, grind =]
theorem isPieceSelective_iff {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} :
    IsPieceSelective C ↔
      ∀ (i : Fin m) (j : Fin (numPieces i)),
        ∃! θ : Fin (numPieces (cyclicSucc i)),
          ∀ x ∈ C i j,
            NormedSpace.metricProjSet (ucsLargeSet C (cyclicSucc i)) x =
              NormedSpace.metricProjSet (C (cyclicSucc i) θ) x ∧
            ∀ ℓ : Fin (numPieces (cyclicSucc i)), ℓ ≠ θ →
              Metric.infDist x (C (cyclicSucc i) θ) < Metric.infDist x (C (cyclicSucc i) ℓ) :=
  Iff.rfl

/-- Equivalence between `IsPieceSelective C` (formulated via `cyclicSucc`) and the literal
`i.castSucc`-to-`i.succ` formulation on `appendedUCSFamily hm C`. -/
theorem isPieceSelective_iff_appended {m : ℕ} {numPieces : Fin m → ℕ} (hm : 0 < m)
    (C : ∀ i : Fin m, Fin (numPieces i) → Set H) :
    IsPieceSelective C ↔
      ∀ (i : Fin m) (j : Fin (appendedNumPieces hm numPieces i.castSucc)),
        ∃! θ : Fin (appendedNumPieces hm numPieces i.succ),
          ∀ x ∈ appendedUCSFamily hm C i.castSucc j,
            NormedSpace.metricProjSet (ucsLargeSet (appendedUCSFamily hm C) i.succ) x =
              NormedSpace.metricProjSet (appendedUCSFamily hm C i.succ θ) x ∧
            ∀ ℓ : Fin (appendedNumPieces hm numPieces i.succ), ℓ ≠ θ →
              Metric.infDist x (appendedUCSFamily hm C i.succ θ) <
                Metric.infDist x (appendedUCSFamily hm C i.succ ℓ) := by
  rw [isPieceSelective_iff]
  refine forall_congr' fun i ↦ ?_
  dsimp only [appendedNumPieces, appendedUCSFamily, ucsLargeSet_appendedUCSFamily_succ]
  rw [finAppendedIndex_castSucc hm i, finAppendedIndex_succ]

/-- The unique target piece index `θ(i, j)` in `cyclicSucc i` selected by `IsPieceSelective C` for
points in `C i j`. -/
noncomputable def pieceTransition {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hcond : IsPieceSelective C)
    (i : Fin m) (j : Fin (numPieces i)) : Fin (numPieces (cyclicSucc i)) :=
  (hcond i j).choose

/-- Defining formula for `Papers.arxiv_2504_04912.pieceTransition`. -/
theorem pieceTransition_def {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hcond : IsPieceSelective C)
    (i : Fin m) (j : Fin (numPieces i)) :
    pieceTransition hcond i j = (hcond i j).choose := rfl

/-- For every `x ∈ C i j`, the metric projection onto `ucsLargeSet C (cyclicSucc i)` coincides with
the metric projection onto `C (cyclicSucc i) (pieceTransition hcond i j)`. -/
theorem metricProjSet_eq_of_mem_pieceTransition {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hcond : IsPieceSelective C)
    {i : Fin m} {j : Fin (numPieces i)} {x : H} (hx : x ∈ C i j) :
    NormedSpace.metricProjSet (ucsLargeSet C (cyclicSucc i)) x =
      NormedSpace.metricProjSet (C (cyclicSucc i) (pieceTransition hcond i j)) x :=
  ((hcond i j).choose_spec.1 x hx).1

/-- For every `x ∈ C i j`, `C (cyclicSucc i) (pieceTransition hcond i j)` is strictly closer to `x`
than every other piece `C (cyclicSucc i) ℓ` (`ℓ ≠ pieceTransition hcond i j`). -/
theorem infDist_pieceTransition_lt {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hcond : IsPieceSelective C)
    {i : Fin m} {j : Fin (numPieces i)} {x : H} (hx : x ∈ C i j)
    {ℓ : Fin (numPieces (cyclicSucc i))} (hℓ : ℓ ≠ pieceTransition hcond i j) :
    Metric.infDist x (C (cyclicSucc i) (pieceTransition hcond i j)) <
      Metric.infDist x (C (cyclicSucc i) ℓ) :=
  ((hcond i j).choose_spec.1 x hx).2 ℓ hℓ

/-- Uniqueness characterization of `pieceTransition hcond i j`. -/
theorem eq_pieceTransition_iff {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hcond : IsPieceSelective C)
    {i : Fin m} {j : Fin (numPieces i)} {θ : Fin (numPieces (cyclicSucc i))} :
    θ = pieceTransition hcond i j ↔
      ∀ x ∈ C i j,
        NormedSpace.metricProjSet (ucsLargeSet C (cyclicSucc i)) x =
          NormedSpace.metricProjSet (C (cyclicSucc i) θ) x ∧
        ∀ ℓ : Fin (numPieces (cyclicSucc i)), ℓ ≠ θ →
          Metric.infDist x (C (cyclicSucc i) θ) < Metric.infDist x (C (cyclicSucc i) ℓ) :=
  ⟨fun h ↦ h ▸ (hcond i j).choose_spec.1, (hcond i j).choose_spec.2 θ⟩

/-- Pointwise identification of `pieceTransition hcond i j`: if even a single point `x ∈ C i j` is
strictly closer to `C (cyclicSucc i) θ` than to every other piece of `cyclicSucc i`, then
`pieceTransition hcond i j = θ`. -/
theorem pieceTransition_eq_of_infDist_lt {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hcond : IsPieceSelective C)
    {i : Fin m} {j : Fin (numPieces i)} {θ : Fin (numPieces (cyclicSucc i))}
    {x : H} (hx : x ∈ C i j)
    (hθ : ∀ ℓ : Fin (numPieces (cyclicSucc i)), ℓ ≠ θ →
      Metric.infDist x (C (cyclicSucc i) θ) < Metric.infDist x (C (cyclicSucc i) ℓ)) :
    pieceTransition hcond i j = θ := by
  by_contra hne
  exact lt_asymm (infDist_pieceTransition_lt hcond hx (Ne.symm hne))
    (hθ (pieceTransition hcond i j) hne)

/-- Relational predicate for a PUCS trajectory initialized in `C ⟨0, hm⟩ r` and advancing at each
step by metric projection onto `ucsLargeSet C (cyclicControl hm (k + 1))`. -/
def IsPUCSOrbit {m : ℕ} {numPieces : Fin m → ℕ} (hm : 0 < m)
    (C : ∀ i : Fin m, Fin (numPieces i) → Set H) (r : Fin (numPieces ⟨0, hm⟩))
    (y : ℕ → H) : Prop :=
  y 0 ∈ C ⟨0, hm⟩ r ∧
    ∀ k : ℕ, y (k + 1) ∈ NormedSpace.metricProjSet (ucsLargeSet C (cyclicControl hm (k + 1))) (y k)

/-- Defining formula for `Papers.arxiv_2504_04912.IsPUCSOrbit`. -/
theorem isPUCSOrbit_def {m : ℕ} {numPieces : Fin m → ℕ} (hm : 0 < m)
    (C : ∀ i : Fin m, Fin (numPieces i) → Set H) (r : Fin (numPieces ⟨0, hm⟩))
    (y : ℕ → H) :
    IsPUCSOrbit hm C r y =
      (y 0 ∈ C ⟨0, hm⟩ r ∧
        ∀ k : ℕ,
          y (k + 1) ∈
            NormedSpace.metricProjSet (ucsLargeSet C (cyclicControl hm (k + 1))) (y k)) := rfl

@[simp, grind =]
theorem isPUCSOrbit_iff {m : ℕ} {numPieces : Fin m → ℕ} {hm : 0 < m}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} {r : Fin (numPieces ⟨0, hm⟩)}
    {y : ℕ → H} :
    IsPUCSOrbit hm C r y ↔
      y 0 ∈ C ⟨0, hm⟩ r ∧
        ∀ k : ℕ,
          y (k + 1) ∈
            NormedSpace.metricProjSet (ucsLargeSet C (cyclicControl hm (k + 1))) (y k) :=
  Iff.rfl

/-- Every iterate `y k` of a PUCS orbit belongs to `ucsLargeSet C (cyclicControl hm k)`. -/
theorem IsPUCSOrbit.mem_ucsLargeSet {m : ℕ} {numPieces : Fin m → ℕ} {hm : 0 < m}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} {r : Fin (numPieces ⟨0, hm⟩)} {y : ℕ → H}
    (hy : IsPUCSOrbit hm C r y) (k : ℕ) :
    y k ∈ ucsLargeSet C (cyclicControl hm k) := by
  cases k with
  | zero => exact mem_ucsLargeSet_iff.mpr ⟨r, hy.1⟩
  | succ k => exact (hy.2 k).1

end NormedAddCommGroup

/-! ### UCS families, PUCS piece-index dynamics, and first-sweep pruning in inner product spaces -/

section InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- An indexed family `C : ∀ i : Fin m, Fin (numPieces i) → Set H` is a **UCS family** if `0 < m`
and each `C i` is a UCS decomposition into nonempty closed convex pairwise-disjoint pieces. -/
def IsUCSFamily {m : ℕ} {numPieces : Fin m → ℕ}
    (C : ∀ i : Fin m, Fin (numPieces i) → Set H) : Prop :=
  0 < m ∧ ∀ i : Fin m, IsUCSDecomposition (C i)

/-- Defining formula for `Papers.arxiv_2504_04912.IsUCSFamily`. -/
theorem isUCSFamily_def {m : ℕ} {numPieces : Fin m → ℕ}
    (C : ∀ i : Fin m, Fin (numPieces i) → Set H) :
    IsUCSFamily C = (0 < m ∧ ∀ i : Fin m, IsUCSDecomposition (C i)) := rfl

@[simp, grind =]
theorem isUCSFamily_iff {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} :
    IsUCSFamily C ↔ 0 < m ∧ ∀ i : Fin m, IsUCSDecomposition (C i) := Iff.rfl

namespace IsUCSFamily

/-- Every UCS family has a positive number of sets `0 < m`. -/
theorem pos {m : ℕ} {numPieces : Fin m → ℕ} {C : ∀ i : Fin m, Fin (numPieces i) → Set H}
    (hC : IsUCSFamily C) : 0 < m := hC.1

/-- Each `C i` in a UCS family is a UCS decomposition. -/
theorem decomp {m : ℕ} {numPieces : Fin m → ℕ} {C : ∀ i : Fin m, Fin (numPieces i) → Set H}
    (hC : IsUCSFamily C) (i : Fin m) : IsUCSDecomposition (C i) := hC.2 i

/-- Each large union `ucsLargeSet C i` of a UCS family is a UCS set. -/
theorem isUCSSet_ucsLargeSet {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C) (i : Fin m) :
    IsUCSSet (ucsLargeSet C i) :=
  (hC.decomp i).isUCSSet_iUnion

/-- Each large union `ucsLargeSet C i` of a UCS family is nonempty. -/
theorem nonempty_ucsLargeSet {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C) (i : Fin m) :
    (ucsLargeSet C i).Nonempty :=
  (hC.decomp i).nonempty_iUnion

/-- Each large union `ucsLargeSet C i` of a UCS family is closed in `H`. -/
theorem isClosed_ucsLargeSet {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C) (i : Fin m) :
    IsClosed (ucsLargeSet C i) :=
  (hC.decomp i).isClosed_iUnion

/-- The feasible intersection `ucsIntersection C` of a UCS family is closed in `H`. -/
theorem isClosed_ucsIntersection {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C) :
    IsClosed (ucsIntersection C) :=
  isClosed_iInter hC.isClosed_ucsLargeSet

/-- Appending a copy of the first UCS set preserves `IsUCSFamily`. -/
theorem appended {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C) :
    IsUCSFamily (appendedUCSFamily hC.pos C) :=
  ⟨Nat.succ_pos m, fun i ↦ hC.decomp (finAppendedIndex hC.pos i)⟩

end IsUCSFamily

/-- Because the pieces of each `C i` are pairwise disjoint, every `x ∈ ucsLargeSet C i` belongs to
a unique piece `C i j`. -/
theorem existsUnique_piece_mem_of_mem_ucsLargeSet {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C) {i : Fin m} {x : H}
    (hx : x ∈ ucsLargeSet C i) :
    ∃! j : Fin (numPieces i), x ∈ C i j := by
  obtain ⟨j, hxj⟩ := mem_ucsLargeSet_iff.mp hx
  refine ⟨j, hxj, fun k hxk ↦ ?_⟩
  by_contra hne
  exact Set.disjoint_left.mp ((hC.decomp i).disjoint hne) hxk hxj

/-- Sequence of active inner-piece indices `τ(r, k)` traced by the PUCS algorithm starting from
piece `r` of the first UCS set `C ⟨0, hC.pos⟩`. -/
noncomputable def pucsPieceIndex {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) (r : Fin (numPieces ⟨0, hC.pos⟩)) :
    ∀ k : ℕ, Fin (numPieces (cyclicControl hC.pos k))
  | 0 => r
  | k + 1 => pieceTransition hcond (cyclicControl hC.pos k) (pucsPieceIndex hC hcond r k)

@[simp]
theorem pucsPieceIndex_zero {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) (r : Fin (numPieces ⟨0, hC.pos⟩)) :
    pucsPieceIndex hC hcond r 0 = r := rfl

@[simp]
theorem pucsPieceIndex_succ {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) (r : Fin (numPieces ⟨0, hC.pos⟩)) (k : ℕ) :
    pucsPieceIndex hC hcond r (k + 1) =
      pieceTransition hcond (cyclicControl hC.pos k) (pucsPieceIndex hC hcond r k) := rfl

/-- Under `IsPieceSelective C`, every iterate `y k` of a PUCS orbit starting in `C ⟨0, hC.pos⟩ r`
lies in the deterministic inner piece `C (cyclicControl hC.pos k) (pucsPieceIndex hC hcond r k)`. -/
theorem IsPUCSOrbit.mem_piece {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) {r : Fin (numPieces ⟨0, hC.pos⟩)} {y : ℕ → H}
    (hy : IsPUCSOrbit hC.pos C r y) (k : ℕ) :
    y k ∈ C (cyclicControl hC.pos k) (pucsPieceIndex hC hcond r k) := by
  induction k with
  | zero => exact hy.1
  | succ k ih =>
    have hproj := hy.2 k
    rw [cyclicControl_succ, metricProjSet_eq_of_mem_pieceTransition hcond ih] at hproj
    exact hproj.1

/-- Piece index in `C ⟨0, hC.pos⟩` reached at the end of the first sweep (`k = m`) from initial
piece `r`. -/
noncomputable def pucsFirstSweepEndPiece {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) (r : Fin (numPieces ⟨0, hC.pos⟩)) :
    Fin (numPieces ⟨0, hC.pos⟩) :=
  Fin.cast (congrArg numPieces (cyclicControl_self hC.pos)) (pucsPieceIndex hC hcond r m)

/-- Defining formula for `Papers.arxiv_2504_04912.pucsFirstSweepEndPiece`. -/
theorem pucsFirstSweepEndPiece_def {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) (r : Fin (numPieces ⟨0, hC.pos⟩)) :
    pucsFirstSweepEndPiece hC hcond r =
      Fin.cast (congrArg numPieces (cyclicControl_self hC.pos)) (pucsPieceIndex hC hcond r m) :=
  rfl

/-- Set `R` of initial piece indices in `C ⟨0, hC.pos⟩` discarded after the first sweep because
their trajectory fails to return to piece `r` at step `m`. -/
def pucsDiscardedSet {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) : Set (Fin (numPieces ⟨0, hC.pos⟩)) :=
  {r | pucsFirstSweepEndPiece hC hcond r ≠ r}

/-- Defining formula for `Papers.arxiv_2504_04912.pucsDiscardedSet`. -/
theorem pucsDiscardedSet_def {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) :
    pucsDiscardedSet hC hcond = {r | pucsFirstSweepEndPiece hC hcond r ≠ r} := rfl

@[simp, grind =]
theorem mem_pucsDiscardedSet_iff {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} {hC : IsUCSFamily C}
    {hcond : IsPieceSelective C} {r : Fin (numPieces ⟨0, hC.pos⟩)} :
    r ∈ pucsDiscardedSet hC hcond ↔ pucsFirstSweepEndPiece hC hcond r ≠ r := Iff.rfl

/-- Complement `Set.univ \ pucsDiscardedSet hC hcond` of initial piece indices retained after the
first sweep for subsequent cyclic iterations. -/
def pucsRetainedSet {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) : Set (Fin (numPieces ⟨0, hC.pos⟩)) :=
  Set.univ \ pucsDiscardedSet hC hcond

/-- Defining formula for `Papers.arxiv_2504_04912.pucsRetainedSet`. -/
theorem pucsRetainedSet_def {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) :
    pucsRetainedSet hC hcond = Set.univ \ pucsDiscardedSet hC hcond := rfl

@[simp, grind =]
theorem mem_pucsRetainedSet_iff {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} {hC : IsUCSFamily C}
    {hcond : IsPieceSelective C} {r : Fin (numPieces ⟨0, hC.pos⟩)} :
    r ∈ pucsRetainedSet hC hcond ↔ pucsFirstSweepEndPiece hC hcond r = r := by
  simp [pucsRetainedSet]

/-- For a retained initial piece index `r ∈ pucsRetainedSet hC hcond`, any PUCS orbit returns at
step `m` to the initial piece `C ⟨0, hC.pos⟩ r`. -/
theorem IsPUCSOrbit.mem_first_piece_of_mem_pucsRetainedSet {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} {hC : IsUCSFamily C}
    {hcond : IsPieceSelective C} {r : Fin (numPieces ⟨0, hC.pos⟩)}
    (hr_ret : r ∈ pucsRetainedSet hC hcond) {y : ℕ → H} (hy : IsPUCSOrbit hC.pos C r y) :
    y m ∈ C ⟨0, hC.pos⟩ r := by
  have hm_mem : y m ∈ C ⟨0, hC.pos⟩ (pucsFirstSweepEndPiece hC hcond r) := by
    rw [pucsFirstSweepEndPiece_def, family_apply_cast C (cyclicControl_self hC.pos)]
    exact hy.mem_piece hC hcond m
  rwa [mem_pucsRetainedSet_iff.mp hr_ret] at hm_mem

/-- Post-sweep reset invariance: for `r ∈ pucsRetainedSet hC hcond`, shifting any PUCS orbit `y` by
one full sweep `m` yields another PUCS orbit initialized in `C ⟨0, hC.pos⟩ r`. -/
theorem IsPUCSOrbit.shift_of_mem_pucsRetainedSet {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} {hC : IsUCSFamily C}
    {hcond : IsPieceSelective C} {r : Fin (numPieces ⟨0, hC.pos⟩)}
    (hr_ret : r ∈ pucsRetainedSet hC hcond) {y : ℕ → H} (hy : IsPUCSOrbit hC.pos C r y) :
    IsPUCSOrbit hC.pos C r (fun k ↦ y (k + m)) := by
  refine ⟨by simpa only [Nat.zero_add] using hy.mem_first_piece_of_mem_pucsRetainedSet hr_ret,
    fun k ↦ ?_⟩
  have hstep := hy.2 (k + m)
  have hctrl : cyclicControl hC.pos (k + m + 1) = cyclicControl hC.pos (k + 1) := by
    have hidx : k + m + 1 = (k + 1) + 1 * m := by omega
    rw [hidx, cyclicControl_add_mul_right]
  rw [hctrl] at hstep
  simpa only [Nat.add_right_comm k 1 m] using hstep

/-- Multi-sweep periodicity: for `r ∈ pucsRetainedSet hC hcond` and every `q : ℕ`, shifting a PUCS
orbit `y` by `q * m` steps yields a PUCS orbit initialized in `C ⟨0, hC.pos⟩ r`. -/
theorem IsPUCSOrbit.shift_mul_of_mem_pucsRetainedSet {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} {hC : IsUCSFamily C}
    {hcond : IsPieceSelective C} {r : Fin (numPieces ⟨0, hC.pos⟩)}
    (hr_ret : r ∈ pucsRetainedSet hC hcond) {y : ℕ → H} (hy : IsPUCSOrbit hC.pos C r y)
    (q : ℕ) :
    IsPUCSOrbit hC.pos C r (fun k ↦ y (q * m + k)) := by
  induction q with
  | zero => simpa only [Nat.zero_mul, Nat.zero_add] using hy
  | succ q ih =>
    have hshift := ih.shift_of_mem_pucsRetainedSet hr_ret
    have hfun : (fun k ↦ y (q * m + (k + m))) = fun k ↦ y ((q + 1) * m + k) := by
      funext k
      exact congrArg y (by ring)
    rwa [hfun] at hshift

/-- Every feasible point `z ∈ ucsIntersection C ∩ C ⟨0, hC.pos⟩ r` belongs to the active inner
piece `C (cyclicControl hC.pos k) (pucsPieceIndex hC hcond r k)` at every iteration `k : ℕ`. -/
theorem mem_piece_pucsPieceIndex_of_mem_ucsIntersection_inter {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) {r : Fin (numPieces ⟨0, hC.pos⟩)} {z : H}
    (hz : z ∈ ucsIntersection C ∩ C ⟨0, hC.pos⟩ r) (k : ℕ) :
    z ∈ C (cyclicControl hC.pos k) (pucsPieceIndex hC hcond r k) := by
  induction k with
  | zero => exact hz.2
  | succ k ih =>
    obtain ⟨θ, hzθ⟩ := mem_ucsLargeSet_iff.mp
      (mem_ucsIntersection_iff.mp hz.1 (cyclicControl hC.pos (k + 1)))
    have hθ : θ = pucsPieceIndex hC hcond r (k + 1) := by
      by_contra hne
      have hlt := infDist_pieceTransition_lt hcond ih hne
      have hzero : Metric.infDist z (C (cyclicSucc (cyclicControl hC.pos k)) θ) = 0 :=
        Metric.infDist_zero_of_mem hzθ
      rw [hzero] at hlt
      exact not_lt_of_ge Metric.infDist_nonneg hlt
    rwa [← hθ]

/-- Any initial piece `r` intersecting `ucsIntersection C` nontrivially is retained after the first
sweep. -/
theorem mem_pucsRetainedSet_of_inter_nonempty {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) {r : Fin (numPieces ⟨0, hC.pos⟩)}
    (hr : (ucsIntersection C ∩ C ⟨0, hC.pos⟩ r).Nonempty) :
    r ∈ pucsRetainedSet hC hcond := by
  obtain ⟨z, hz⟩ := hr
  rw [mem_pucsRetainedSet_iff]
  have hz_end : z ∈ C ⟨0, hC.pos⟩ (pucsFirstSweepEndPiece hC hcond r) := by
    rw [pucsFirstSweepEndPiece_def, family_apply_cast C (cyclicControl_self hC.pos)]
    exact mem_piece_pucsPieceIndex_of_mem_ucsIntersection_inter hC hcond hz m
  by_contra hne
  exact Set.disjoint_left.mp ((hC.decomp ⟨0, hC.pos⟩).disjoint hne) hz_end hz.2

/-- Any initial piece `r` intersecting `ucsIntersection C` nontrivially is not discarded after the
first sweep. -/
theorem notMem_pucsDiscardedSet_of_inter_nonempty {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) {r : Fin (numPieces ⟨0, hC.pos⟩)}
    (hr : (ucsIntersection C ∩ C ⟨0, hC.pos⟩ r).Nonempty) :
    r ∉ pucsDiscardedSet hC hcond := by
  have hret := mem_pucsRetainedSet_of_inter_nonempty hC hcond hr
  rw [mem_pucsRetainedSet_iff] at hret
  rw [mem_pucsDiscardedSet_iff, not_not]
  exact hret

/-- When `ucsIntersection C` is nonempty and `IsPieceSelective C` holds, the discarded index set
`pucsDiscardedSet hC hcond` is strictly smaller than `Set.univ`. -/
theorem pucsDiscardedSet_ne_univ {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) (hfeas : (ucsIntersection C).Nonempty) :
    pucsDiscardedSet hC hcond ≠ Set.univ := by
  obtain ⟨z, hz⟩ := hfeas
  obtain ⟨r, hzr⟩ := mem_ucsLargeSet_iff.mp (mem_ucsIntersection_iff.mp hz ⟨0, hC.pos⟩)
  intro huniv
  exact notMem_pucsDiscardedSet_of_inter_nonempty hC hcond ⟨z, hz, hzr⟩
    (huniv ▸ Set.mem_univ r)

/-- When `ucsIntersection C` is nonempty and `IsPieceSelective C` holds, at least one initial piece
index survives in `pucsRetainedSet hC hcond`. -/
theorem pucsRetainedSet_nonempty {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) (hfeas : (ucsIntersection C).Nonempty) :
    (pucsRetainedSet hC hcond).Nonempty := by
  obtain ⟨z, hz⟩ := hfeas
  obtain ⟨r, hzr⟩ := mem_ucsLargeSet_iff.mp (mem_ucsIntersection_iff.mp hz ⟨0, hC.pos⟩)
  exact ⟨r, mem_pucsRetainedSet_of_inter_nonempty hC hcond ⟨z, hz, hzr⟩⟩

/-- Inner piece index in `C i` visited at offset `i : Fin m` within the first sweep starting from
piece `r` of `C ⟨0, hC.pos⟩`. -/
noncomputable def pucsCyclePiece {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) (r : Fin (numPieces ⟨0, hC.pos⟩)) (i : Fin m) :
    Fin (numPieces i) :=
  Fin.cast (congrArg numPieces (cyclicControl_coe hC.pos i)) (pucsPieceIndex hC hcond r i.val)

/-- Defining formula for `Papers.arxiv_2504_04912.pucsCyclePiece`. -/
theorem pucsCyclePiece_def {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) (r : Fin (numPieces ⟨0, hC.pos⟩)) (i : Fin m) :
    pucsCyclePiece hC hcond r i =
      Fin.cast (congrArg numPieces (cyclicControl_coe hC.pos i))
        (pucsPieceIndex hC hcond r i.val) := rfl

@[simp]
theorem pucsCyclePiece_zero {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) (r : Fin (numPieces ⟨0, hC.pos⟩)) :
    pucsCyclePiece hC hcond r ⟨0, hC.pos⟩ = r := rfl

/-- Under `IsPieceSelective C`, the branch `ucsIntersection C ∩ C ⟨0, hC.pos⟩ r` of the feasible
set equals the intersection `⋂ i, C i (pucsCyclePiece hC hcond r i)` of a single convex piece from
each UCS set. -/
theorem ucsIntersection_inter_piece_eq_iInter {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) (r : Fin (numPieces ⟨0, hC.pos⟩)) :
    ucsIntersection C ∩ C ⟨0, hC.pos⟩ r =
      ⋂ i : Fin m, C i (pucsCyclePiece hC hcond r i) := by
  ext z
  simp only [Set.mem_inter_iff, Set.mem_iInter]
  refine ⟨fun hz i ↦ ?_, fun hz ↦ ⟨mem_ucsIntersection_iff.mpr fun i ↦ ?_, ?_⟩⟩
  · rw [pucsCyclePiece_def, family_apply_cast C (cyclicControl_coe hC.pos i)]
    exact mem_piece_pucsPieceIndex_of_mem_ucsIntersection_inter hC hcond hz i.val
  · exact mem_ucsLargeSet_iff.mpr ⟨pucsCyclePiece hC hcond r i, hz i⟩
  · simpa only [pucsCyclePiece_zero] using hz ⟨0, hC.pos⟩

/-- When `ucsIntersection C ∩ C ⟨0, hC.pos⟩ r` is nonempty, the corresponding cycle-piece
intersection `⋂ i, C i (pucsCyclePiece hC hcond r i)` is nonempty. -/
theorem nonempty_iInter_pucsCyclePiece_of_inter_nonempty {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) {r : Fin (numPieces ⟨0, hC.pos⟩)}
    (hr : (ucsIntersection C ∩ C ⟨0, hC.pos⟩ r).Nonempty) :
    (⋂ i : Fin m, C i (pucsCyclePiece hC hcond r i)).Nonempty := by
  rwa [← ucsIntersection_inter_piece_eq_iInter hC hcond r]

/-- Every branch `ucsIntersection C ∩ C ⟨0, hC.pos⟩ r` of the feasible set is closed in `H`. -/
theorem isClosed_ucsIntersection_inter_piece {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (r : Fin (numPieces ⟨0, hC.pos⟩)) :
    IsClosed (ucsIntersection C ∩ C ⟨0, hC.pos⟩ r) :=
  hC.isClosed_ucsIntersection.inter ((hC.decomp ⟨0, hC.pos⟩).isClosed r)

/-- Under `IsPieceSelective C`, every branch `ucsIntersection C ∩ C ⟨0, hC.pos⟩ r` of the feasible
set is convex over `ℝ` because it equals an intersection of convex pieces. -/
theorem convex_ucsIntersection_inter_piece {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) (r : Fin (numPieces ⟨0, hC.pos⟩)) :
    Convex ℝ (ucsIntersection C ∩ C ⟨0, hC.pos⟩ r) := by
  rw [ucsIntersection_inter_piece_eq_iInter hC hcond r]
  exact convex_iInter fun i ↦ (hC.decomp i).convex (pucsCyclePiece hC hcond r i)

/-- For a retained initial piece `r ∈ pucsRetainedSet hC hcond`, every sweep `q : ℕ` and offset
`i : Fin m` of a PUCS orbit satisfies `y (q * m + i.val) ∈ C i (pucsCyclePiece hC hcond r i)`. -/
theorem IsPUCSOrbit.mem_pucsCyclePiece_of_mem_pucsRetainedSet {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} {hC : IsUCSFamily C}
    {hcond : IsPieceSelective C} {r : Fin (numPieces ⟨0, hC.pos⟩)}
    (hr_ret : r ∈ pucsRetainedSet hC hcond) {y : ℕ → H} (hy : IsPUCSOrbit hC.pos C r y)
    (q : ℕ) (i : Fin m) :
    y (q * m + i.val) ∈ C i (pucsCyclePiece hC hcond r i) := by
  rw [pucsCyclePiece_def, family_apply_cast C (cyclicControl_coe hC.pos i)]
  exact (hy.shift_mul_of_mem_pucsRetainedSet hr_ret q).mem_piece hC hcond i.val

/-- When `ucsIntersection C ∩ C ⟨0, hC.pos⟩ r` is nonempty, every sweep `q : ℕ` and offset
`i : Fin m` of a PUCS orbit satisfies `y (q * m + i.val) ∈ C i (pucsCyclePiece hC hcond r i)`. -/
theorem IsPUCSOrbit.mem_pucsCyclePiece_of_inter_nonempty {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} {hC : IsUCSFamily C}
    {hcond : IsPieceSelective C} {r : Fin (numPieces ⟨0, hC.pos⟩)}
    (hr : (ucsIntersection C ∩ C ⟨0, hC.pos⟩ r).Nonempty) {y : ℕ → H}
    (hy : IsPUCSOrbit hC.pos C r y) (q : ℕ) (i : Fin m) :
    y (q * m + i.val) ∈ C i (pucsCyclePiece hC hcond r i) :=
  hy.mem_pucsCyclePiece_of_mem_pucsRetainedSet
    (mem_pucsRetainedSet_of_inter_nonempty hC hcond hr) q i

end InnerProductSpace

/-! ### Complete Hilbert space PUCS iterates and piece-selectivity characterizations -/

section CompleteSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- In a complete real Hilbert space, for every `x ∈ C i j`, the metric projection onto
`ucsLargeSet C (cyclicSucc i)` is the singleton orthogonal projection onto
`C (cyclicSucc i) (pieceTransition hcond i j)`. -/
theorem metricProjSet_eq_singleton_ucsPieceProj_of_mem {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) {i : Fin m} {j : Fin (numPieces i)} {x : H} (hx : x ∈ C i j) :
    NormedSpace.metricProjSet (ucsLargeSet C (cyclicSucc i)) x =
      {ucsPieceProj (hC.decomp (cyclicSucc i)) (pieceTransition hcond i j) x} := by
  rw [metricProjSet_eq_of_mem_pieceTransition hcond hx,
    metricProjSet_piece_eq_singleton (hC.decomp (cyclicSucc i)) (pieceTransition hcond i j) x]

/-- In a complete real Hilbert space, `IsPieceSelective C` for a UCS family `C` is equivalent to
strict infimum-distance dominance of a uniform piece `θ` over `C i j` for all `i` and `j`. -/
theorem isPieceSelective_iff_forall_infDist_lt {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C) :
    IsPieceSelective C ↔
      ∀ (i : Fin m) (j : Fin (numPieces i)),
        ∃ θ : Fin (numPieces (cyclicSucc i)),
          ∀ x ∈ C i j, ∀ ℓ : Fin (numPieces (cyclicSucc i)), ℓ ≠ θ →
            Metric.infDist x (C (cyclicSucc i) θ) < Metric.infDist x (C (cyclicSucc i) ℓ) := by
  refine ⟨fun hcond i j ↦ ⟨pieceTransition hcond i j,
    fun x hx ℓ hℓ ↦ infDist_pieceTransition_lt hcond hx hℓ⟩, fun h i j ↦ ?_⟩
  obtain ⟨θ, hθ⟩ := h i j
  refine ⟨θ, fun x hx ↦ ⟨metricProjSet_iUnion_eq_of_forall_infDist_lt
    (hC.decomp (cyclicSucc i)) (hθ x hx), hθ x hx⟩, fun θ' hθ' ↦ ?_⟩
  obtain ⟨x₀, hx₀⟩ := (hC.decomp i).nonempty j
  by_contra hne
  exact lt_asymm (hθ x₀ hx₀ θ' hne) ((hθ' x₀ hx₀).2 θ (Ne.symm hne))

/-- Sufficient condition for `IsPieceSelective C` in a complete real Hilbert space: if `C` is a UCS
family and `NormedSpace.metricProjSet (ucsLargeSet C (cyclicSucc i)) x` is a singleton for every
`i : Fin m` (including the wraparound index `m - 1`) and every `x ∈ ucsLargeSet C i`, then
`IsPieceSelective C` holds. -/
theorem isPieceSelective_of_forall_singleton {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hsing : ∀ i : Fin m, ∀ x ∈ ucsLargeSet C i,
      ∃ y : H, NormedSpace.metricProjSet (ucsLargeSet C (cyclicSucc i)) x = {y}) :
    IsPieceSelective C := fun i j ↦
  existsUnique_piece_metricProjSet_eq_and_infDist_lt_of_convex
    (hC.decomp (cyclicSucc i)) ((hC.decomp i).nonempty j) ((hC.decomp i).convex j)
    fun x hx ↦ hsing i x (mem_ucsLargeSet_iff.mpr ⟨j, hx⟩)

/-- Explicit PUCS iterate sequence in a complete real Hilbert space starting from `y₀` along the
piece-index trajectory `pucsPieceIndex hC hcond r`. -/
noncomputable def pucsIter {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) (r : Fin (numPieces ⟨0, hC.pos⟩)) (y₀ : H) : ℕ → H
  | 0 => y₀
  | k + 1 =>
      ucsPieceProj (hC.decomp (cyclicControl hC.pos (k + 1)))
        (pucsPieceIndex hC hcond r (k + 1)) (pucsIter hC hcond r y₀ k)

@[simp]
theorem pucsIter_zero {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) (r : Fin (numPieces ⟨0, hC.pos⟩)) (y₀ : H) :
    pucsIter hC hcond r y₀ 0 = y₀ := rfl

@[simp]
theorem pucsIter_succ {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) (r : Fin (numPieces ⟨0, hC.pos⟩)) (y₀ : H) (k : ℕ) :
    pucsIter hC hcond r y₀ (k + 1) =
      ucsPieceProj (hC.decomp (cyclicControl hC.pos (k + 1)))
        (pucsPieceIndex hC hcond r (k + 1)) (pucsIter hC hcond r y₀ k) := rfl

/-- When initialized at `y₀ ∈ C ⟨0, hC.pos⟩ r`, every iterate `pucsIter hC hcond r y₀ k` belongs to
`C (cyclicControl hC.pos k) (pucsPieceIndex hC hcond r k)`. -/
theorem pucsIter_mem_piece {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) {r : Fin (numPieces ⟨0, hC.pos⟩)} {y₀ : H}
    (hy₀ : y₀ ∈ C ⟨0, hC.pos⟩ r) (k : ℕ) :
    pucsIter hC hcond r y₀ k ∈ C (cyclicControl hC.pos k) (pucsPieceIndex hC hcond r k) := by
  cases k with
  | zero => exact hy₀
  | succ k =>
    exact ucsPieceProj_mem (hC.decomp (cyclicControl hC.pos (k + 1)))
      (pucsPieceIndex hC hcond r (k + 1)) (pucsIter hC hcond r y₀ k)

/-- For every `y₀ ∈ C ⟨0, hC.pos⟩ r`, the explicit iterate sequence `pucsIter hC hcond r y₀`
satisfies `IsPUCSOrbit`. -/
theorem isPUCSOrbit_pucsIter {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) {r : Fin (numPieces ⟨0, hC.pos⟩)} {y₀ : H}
    (hy₀ : y₀ ∈ C ⟨0, hC.pos⟩ r) :
    IsPUCSOrbit hC.pos C r (pucsIter hC hcond r y₀) := by
  refine ⟨hy₀, fun k ↦ ?_⟩
  have hmem := pucsIter_mem_piece hC hcond hy₀ k
  rw [cyclicControl_succ, metricProjSet_eq_singleton_ucsPieceProj_of_mem hC hcond hmem]
  exact Set.mem_singleton _

/-- Under `IsPieceSelective C` in a complete real Hilbert space, each step `y (k + 1)` of any PUCS
orbit `y` equals `ucsPieceProj` onto the active piece `pucsPieceIndex hC hcond r (k + 1)`. -/
theorem IsPUCSOrbit.succ_eq_ucsPieceProj {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) {r : Fin (numPieces ⟨0, hC.pos⟩)} {y : ℕ → H}
    (hy : IsPUCSOrbit hC.pos C r y) (k : ℕ) :
    y (k + 1) =
      ucsPieceProj (hC.decomp (cyclicControl hC.pos (k + 1)))
        (pucsPieceIndex hC hcond r (k + 1)) (y k) := by
  have hstep := hy.2 k
  rw [cyclicControl_succ,
    metricProjSet_eq_singleton_ucsPieceProj_of_mem hC hcond (hy.mem_piece hC hcond k),
    Set.mem_singleton_iff] at hstep
  exact hstep

/-- Uniqueness of PUCS orbits: any sequence `y` satisfying `IsPUCSOrbit hC.pos C r y` equals
`pucsIter hC hcond r (y 0)`. -/
theorem eq_pucsIter_of_isPUCSOrbit {m : ℕ} {numPieces : Fin m → ℕ}
    {C : ∀ i : Fin m, Fin (numPieces i) → Set H} (hC : IsUCSFamily C)
    (hcond : IsPieceSelective C) {r : Fin (numPieces ⟨0, hC.pos⟩)} {y : ℕ → H}
    (hy : IsPUCSOrbit hC.pos C r y) :
    y = pucsIter hC hcond r (y 0) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => rw [hy.succ_eq_ucsPieceProj hC hcond k, pucsIter_succ, ← ih]

end CompleteSpace

/-! ### Counterexample to omitting the wraparound index in singleton-projection sufficiency -/

/-- In `EuclideanSpace ℝ (Fin 2)`, there exists a two-set UCS family `C` with nonempty intersection
`(ucsIntersection C).Nonempty` such that for every non-final index `i` (`i.val + 1 < 2`) and every
`x ∈ ucsLargeSet C i`, the metric projection onto `ucsLargeSet C (cyclicSucc i)` is a singleton,
yet `¬ IsPieceSelective C` because a point of the final UCS set `C 1` is equidistant from the two
pieces of `C 0`. -/
theorem exists_isUCSFamily_singleton_lt_pred_not_isPieceSelective :
    ∃ C : ∀ _ : Fin 2, Fin 2 → Set (EuclideanSpace ℝ (Fin 2)),
      IsUCSFamily C ∧
        (ucsIntersection C).Nonempty ∧
        (∀ i : Fin 2, i.val + 1 < 2 → ∀ x ∈ ucsLargeSet C i,
          ∃ y : EuclideanSpace ℝ (Fin 2),
            NormedSpace.metricProjSet (ucsLargeSet C (cyclicSucc i)) x = {y}) ∧
        ¬ IsPieceSelective C := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_ne : e₀ ≠ 0 := fun h ↦ by simp [h] at he₀_norm
  have h2e₀_ne : (2 : ℝ) • e₀ ≠ 0 := smul_ne_zero (by norm_num) he₀_ne
  let C : ∀ _ : Fin 2, Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := fun i j ↦
    if i = 0 then
      if j = 0 then {0} else {(2 : ℝ) • e₀}
    else
      if j = 0 then {0} else {e₀}
  have hC : IsUCSFamily C := by
    refine ⟨by positivity, fun i ↦ ⟨by positivity, fun j ↦ ?_, fun j k hjk ↦ ?_⟩⟩
    · dsimp only [C]
      split_ifs <;> exact ⟨Set.singleton_nonempty _, isClosed_singleton, convex_singleton _⟩
    · dsimp only [C]
      fin_cases i <;> fin_cases j <;> fin_cases k
      · exact (hjk rfl).elim
      · exact Set.disjoint_singleton.mpr h2e₀_ne.symm
      · exact Set.disjoint_singleton.mpr h2e₀_ne
      · exact (hjk rfl).elim
      · exact (hjk rfl).elim
      · exact Set.disjoint_singleton.mpr he₀_ne.symm
      · exact Set.disjoint_singleton.mpr he₀_ne
      · exact (hjk rfl).elim
  have hfeas : (ucsIntersection C).Nonempty := by
    refine ⟨0, mem_ucsIntersection_iff.mpr fun i ↦ mem_ucsLargeSet_iff.mpr ⟨0, ?_⟩⟩
    fin_cases i <;> simp [C]
  have hsing : ∀ i : Fin 2, i.val + 1 < 2 → ∀ x ∈ ucsLargeSet C i,
      ∃ y : EuclideanSpace ℝ (Fin 2),
        NormedSpace.metricProjSet (ucsLargeSet C (cyclicSucc i)) x = {y} := by
    intro i hi x hx
    have hi0 : i = 0 := by omega
    subst hi0
    have hsucc0 : cyclicSucc (0 : Fin 2) = 1 := rfl
    rw [hsucc0]
    obtain ⟨j, hxj⟩ := mem_ucsLargeSet_iff.mp hx
    fin_cases j
    · have hx0 : x = 0 := by simpa [C] using hxj
      subst hx0
      refine ⟨ucsPieceProj (hC.decomp 1) 0 0, ?_⟩
      rw [ucsLargeSet_def, metricProjSet_iUnion_eq_of_forall_infDist_lt (hC.decomp 1) (t := 0),
        metricProjSet_piece_eq_singleton (hC.decomp 1) 0 0]
      intro s hs
      fin_cases s
      · exact (hs rfl).elim
      · simp [C, Metric.infDist_singleton, he₀_norm]
    · have hx2 : x = (2 : ℝ) • e₀ := by simpa [C] using hxj
      subst hx2
      have hsub : (2 : ℝ) • e₀ - e₀ = e₀ := by
        calc (2 : ℝ) • e₀ - e₀ = (2 - 1 : ℝ) • e₀ := by rw [sub_smul, one_smul]
          _ = e₀ := by norm_num
      refine ⟨ucsPieceProj (hC.decomp 1) 1 ((2 : ℝ) • e₀), ?_⟩
      rw [ucsLargeSet_def, metricProjSet_iUnion_eq_of_forall_infDist_lt (hC.decomp 1) (t := 1),
        metricProjSet_piece_eq_singleton (hC.decomp 1) 1 ((2 : ℝ) • e₀)]
      intro s hs
      fin_cases s
      · simp [C, Metric.infDist_singleton, dist_eq_norm, hsub, norm_smul, he₀_norm]
      · exact (hs rfl).elim
  have hnot : ¬ IsPieceSelective C := by
    intro hcond
    have he₀_mem : e₀ ∈ C 1 1 := by simp [C]
    have hsucc1 : cyclicSucc (1 : Fin 2) = 0 := rfl
    have hsub : e₀ - (2 : ℝ) • e₀ = -e₀ := by
      calc e₀ - (2 : ℝ) • e₀ = (1 - 2 : ℝ) • e₀ := by rw [sub_smul, one_smul]
        _ = -e₀ := by norm_num
    rcases eq_or_ne (pieceTransition hcond 1 1) 0 with hθ | hθ
    · have hne1 : (1 : Fin 2) ≠ pieceTransition hcond 1 1 := by rw [hθ]; decide
      have hlt := infDist_pieceTransition_lt hcond he₀_mem hne1
      rw [hθ, hsucc1] at hlt
      simp [C, Metric.infDist_singleton, dist_eq_norm, hsub, he₀_norm] at hlt
    · have hθ1 : pieceTransition hcond 1 1 = 1 := by omega
      have hlt := infDist_pieceTransition_lt hcond he₀_mem (Ne.symm hθ)
      rw [hθ1, hsucc1] at hlt
      simp [C, Metric.infDist_singleton, dist_eq_norm, hsub, he₀_norm] at hlt
  exact ⟨C, hC, hfeas, hsing, hnot⟩

end Papers.arxiv_2504_04912
