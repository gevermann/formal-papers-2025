module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johan Nilsson, "The Pattern Complexity of
   the Sierpiński Triangle", arXiv:2510.06493, https://arxiv.org/abs/2510.06493. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_06493.Defs

import Papers.arxiv_2510_06493.IntersectionsDown
import Papers.arxiv_2510_06493.IntersectionsUp

/-!
# Additivity, Generalized Corner-Cut Shapes, and Pattern Complexity Recursions

This module combines the upward and downward phase intersection results to establish the unified
additivity theorem, introduces generalized corner-cut upward pattern shapes together with their
$D_3$ dihedral symmetries (reflection and $120^\circ$ rotation), constructs all 40 super-tile
phase bijections (32 upward and 8 downward), and derives all ten exact recursions for
$A_n, B_n, C_n, D_n, A'_n$.

## Main declarations

* `additivity_patternCount`, `additivity_patternCount_int`: unified additivity theorem.
* `cutInShape`, `TriPatternCut`, `patternSetCut`, `patternCountCut`: generalized corner-cut
  upward patterns and their counts.
* `reflectPatternCut`, `rotPatternCut`, `patternCountCut_reflect`, `patternCountCut_rot120`:
  dihedral $D_3$ invariance of corner-cut pattern counts.
* `coarseToFineUp`, `fineToCoarseUp`, `coarseToFineDown`, `fineToCoarseDown`: unified upward and
  downward coarse-to-fine phase bijections.
* `rec_A_even`, `rec_A_odd`, `rec_B_even`, `rec_B_odd`, `rec_C_even`, `rec_C_odd`, `rec_D_even`,
  `rec_D_odd`, `rec_A'_even`, `rec_A'_odd` (and `_int` variants): all ten complexity recursions.

## Source correspondence

* Theorem `tmm:additivity` (`eq:additivity`, `SierpinskiComplexity.tex`, lines 495–502).
* Section 4 (`eq:recAeven`–`eq:recAprimOdd`, `SierpinskiComplexity.tex`, lines 968–1458).
-/

public section

namespace Papers.arxiv_2510_06493

/-! ## Unified Additivity Theorem -/

/-- Unified additivity theorem: `|P(α, T, n)| + 6 = ∑_{(r, c) ∈ I} |P_{r,c}(α, T, n)|` for all
`n ≥ 3`, and also `n = 2` when `α` is `upFull` or `upTop`. -/
theorem additivity_patternCount {α : PatternShape} {n : ℕ}
    (hn : 3 ≤ n ∨ (n = 2 ∧ (α = .upFull ∨ α = .upTop))) :
    patternCount α n + 6 = ∑ p ∈ phaseIndices, (phasePatternSet p.1 p.2 α n).ncard := by
  rw [patternCount_def]
  cases hup : α.isUpward
  · have hd : α = .downFull := by cases α <;> simp_all
    subst hd; rcases hn with h | ⟨_, h | h⟩ <;> [exact additivity_downFull h; cases h; cases h]
  · exact additivity_upward hup hn

/-- Integer form of the unified additivity theorem. -/
theorem additivity_patternCount_int {α : PatternShape} {n : ℕ}
    (hn : 3 ≤ n ∨ (n = 2 ∧ (α = .upFull ∨ α = .upTop))) :
    (patternCount α n : ℤ) =
      -6 + ∑ p ∈ phaseIndices, ((phasePatternSet p.1 p.2 α n).ncard : ℤ) := by
  rw [patternCount_def]
  cases hup : α.isUpward
  · have hd : α = .downFull := by cases α <;> simp_all
    subst hd
    rcases hn with h | ⟨_, h | h⟩ <;> [exact additivity_downFull_int h; cases h; cases h]
  · exact additivity_upward_int hup hn

/-! ## Generalized Corner-Cut Upward Shapes and $D_3$ Symmetry -/

/-- Membership of coordinates `(i, j)` in an upward triangular shape of size `n` with optional
top (`top`), bottom-left (`bl`), and bottom-right (`br`) corner cuts. -/
def cutInShape (top bl br : Bool) (n i j : ℕ) : Prop :=
  i < n ∧ j ≤ 2 * i ∧ (top = true → ¬ (i = 0 ∧ j = 0)) ∧
    (bl = true → ¬ (i = n - 1 ∧ j = 0)) ∧
    (br = true → ¬ (i = n - 1 ∧ j = 2 * (n - 1)))

lemma cutInShape_def (top bl br : Bool) (n i j : ℕ) : cutInShape top bl br n i j =
    (i < n ∧ j ≤ 2 * i ∧ (top = true → ¬ (i = 0 ∧ j = 0)) ∧
      (bl = true → ¬ (i = n - 1 ∧ j = 0)) ∧
      (br = true → ¬ (i = n - 1 ∧ j = 2 * (n - 1)))) := by rfl

@[simp] lemma cutInShape_iff (top bl br : Bool) (n i j : ℕ) : cutInShape top bl br n i j ↔
    i < n ∧ j ≤ 2 * i ∧ (top = true → ¬ (i = 0 ∧ j = 0)) ∧
      (bl = true → ¬ (i = n - 1 ∧ j = 0)) ∧
      (br = true → ¬ (i = n - 1 ∧ j = 2 * (n - 1))) := by rw [cutInShape_def]

instance instDecidableCutInShape (top bl br : Bool) (n i j : ℕ) :
    Decidable (cutInShape top bl br n i j) := decidable_of_iff' _ (cutInShape_iff ..)

private lemma cutInShape_lt_height {top bl br : Bool} {n i j : ℕ}
    (h : cutInShape top bl br n i j) : i < n := by rw [cutInShape_iff] at h; exact h.1

private lemma cutInShape_le_width {top bl br : Bool} {n i j : ℕ}
    (h : cutInShape top bl br n i j) : j ≤ 2 * n := by rw [cutInShape_iff] at h; omega

/-- A finite upward triangular pattern of size `n` with corner-cut flags `(top, bl, br)`,
normalizing out-of-shape cells to `false`. -/
@[ext]
structure TriPatternCut (top bl br : Bool) (n : ℕ) : Type where
  /-- Fill state at grid position `(i, j)`. -/
  cell : ℕ → ℕ → Bool
  /-- Positions outside `cutInShape top bl br n` are normalized to `false`. -/
  cell_eq_false_of_not_mem : ∀ i j, ¬ cutInShape top bl br n i j → cell i j = false

/-- Construct a `TriPatternCut` from any cell predicate, masking outside `cutInShape`. -/
def TriPatternCut.mkOf (top bl br : Bool) (n : ℕ) (f : ℕ → ℕ → Bool) :
    TriPatternCut top bl br n where
  cell i j := if cutInShape top bl br n i j then f i j else false
  cell_eq_false_of_not_mem _ _ h := ite_eq_right h

lemma TriPatternCut.mkOf_cell_eq_ite (top bl br : Bool) (n : ℕ) (f : ℕ → ℕ → Bool) (i j : ℕ) :
    (TriPatternCut.mkOf top bl br n f).cell i j =
      if cutInShape top bl br n i j then f i j else false := by rfl

lemma TriPatternCut.mkOf_cell_of_mem {top bl br : Bool} {n : ℕ} {f : ℕ → ℕ → Bool}
    {i j : ℕ} (h : cutInShape top bl br n i j) :
    (TriPatternCut.mkOf top bl br n f).cell i j = f i j := by
  rw [TriPatternCut.mkOf_cell_eq_ite, ite_eq_left h]

lemma TriPatternCut.mkOf_cell_of_not_mem {top bl br : Bool} {n : ℕ} {f : ℕ → ℕ → Bool}
    {i j : ℕ} (h : ¬ cutInShape top bl br n i j) :
    (TriPatternCut.mkOf top bl br n f).cell i j = false := by
  rw [TriPatternCut.mkOf_cell_eq_ite, ite_eq_right h]

instance instFiniteTriPatternCut (top bl br : Bool) (n : ℕ) :
    Finite (TriPatternCut top bl br n) :=
  Finite.of_injective (fun p (i : Fin n) (j : Fin (2 * n + 1)) ↦ p.cell i.1 j.1) fun p q h ↦ by
    ext i j; by_cases hij : cutInShape top bl br n i j
    · exact congrFun (congrFun h ⟨i, cutInShape_lt_height hij⟩)
        ⟨j, Nat.lt_succ_of_le (cutInShape_le_width hij)⟩
    · rw [p.cell_eq_false_of_not_mem i j hij, q.cell_eq_false_of_not_mem i j hij]

/-- Extract a generalized corner-cut subpattern of size `n` at `(R, C)` from a grid `g`. -/
def extractPatternCut (g : ℕ → ℕ → Bool) (top bl br : Bool) (R C n : ℕ) :
    TriPatternCut top bl br n :=
  TriPatternCut.mkOf top bl br n fun i j ↦ g (R + i) (C + j)

lemma extractPatternCut_cell (g : ℕ → ℕ → Bool) (top bl br : Bool) (R C n i j : ℕ) :
    (extractPatternCut g top bl br R C n).cell i j =
      if cutInShape top bl br n i j then g (R + i) (C + j) else false := by rfl

lemma extractPatternCut_cell_of_mem {g : ℕ → ℕ → Bool} {top bl br : Bool}
    {R C n i j : ℕ} (hij : cutInShape top bl br n i j) :
    (extractPatternCut g top bl br R C n).cell i j = g (R + i) (C + j) := by
  rw [extractPatternCut_cell, ite_eq_left hij]

lemma extractPatternCut_cell_of_not_mem {g : ℕ → ℕ → Bool} {top bl br : Bool}
    {R C n i j : ℕ} (hij : ¬ cutInShape top bl br n i j) :
    (extractPatternCut g top bl br R C n).cell i j = false := by
  rw [extractPatternCut_cell, ite_eq_right hij]

/-- The set of generalized corner-cut subpatterns of size `n` occurring in
`sierpinskiTriangle`. -/
def patternSetCut (top bl br : Bool) (n : ℕ) : Set (TriPatternCut top bl br n) :=
  { u | ∃ R C, IsValidGridPos .upFull R C n ∧
      u = extractPatternCut sierpinskiTriangle top bl br R C n }

lemma mem_patternSetCut {top bl br : Bool} {n : ℕ} {u : TriPatternCut top bl br n} :
    u ∈ patternSetCut top bl br n ↔
      ∃ R C, IsValidGridPos .upFull R C n ∧
        u = extractPatternCut sierpinskiTriangle top bl br R C n := by rfl

/-- Number of distinct generalized corner-cut patterns of size `n` in `sierpinskiTriangle`. -/
noncomputable def patternCountCut (top bl br : Bool) (n : ℕ) : ℕ :=
  (patternSetCut top bl br n).ncard

lemma patternCountCut_def (top bl br : Bool) (n : ℕ) :
    patternCountCut top bl br n = (patternSetCut top bl br n).ncard := by rfl

private lemma patternCountCut_eq_patternCount {α : PatternShape} (hup : α.isUpward = true)
    {top bl br : Bool} {n : ℕ} (hshape : ∀ i j, cutInShape top bl br n i j ↔ inShape α n i j) :
    patternCountCut top bl br n = patternCount α n := by
  rw [patternCountCut_def, patternCount_def]
  refine Set.ncard_congr (fun u _ ↦ TriPattern.mkOf α n u.cell) ?_ ?_ ?_
  · rintro u hu; rw [mem_patternSetCut] at hu; rcases hu with ⟨R, C, hpos, rfl⟩
    rw [isValidGridPos_of_isUpward PatternShape.isUpward_upFull] at hpos
    refine mem_patternSet.mpr ⟨R, C, (isValidGridPos_of_isUpward hup R C n).mpr hpos, ?_⟩
    ext i j; by_cases hij : inShape α n i j
    · rw [TriPattern.mkOf_cell_of_mem hij, extractPattern_cell_of_upward hup hij,
        extractPatternCut_cell_of_mem ((hshape i j).mpr hij)]
    · rw [TriPattern.mkOf_cell_of_not_mem hij, extractPattern_cell_of_not_mem hij]
  · intro u v _ _ huv; ext i j
    by_cases hij : cutInShape top bl br n i j
    · simpa [(hshape i j).mp hij] using congrArg (·.cell i j) huv
    · rw [u.cell_eq_false_of_not_mem i j hij, v.cell_eq_false_of_not_mem i j hij]
  · rintro v hv; rw [mem_patternSet] at hv; rcases hv with ⟨R, C, hpos, rfl⟩
    rw [isValidGridPos_of_isUpward hup] at hpos
    refine ⟨extractPatternCut sierpinskiTriangle top bl br R C n, mem_patternSetCut.mpr ⟨R, C,
      (isValidGridPos_of_isUpward PatternShape.isUpward_upFull _ _ _).mpr hpos, rfl⟩, ?_⟩
    ext i j; by_cases hij : inShape α n i j
    · rw [TriPattern.mkOf_cell_of_mem hij, extractPatternCut_cell_of_mem ((hshape i j).mpr hij),
        extractPattern_cell_of_upward hup hij]
    · rw [TriPattern.mkOf_cell_of_not_mem hij, extractPattern_cell_of_not_mem hij]

@[simp] lemma patternCountCut_false_false_false (n : ℕ) :
    patternCountCut false false false n = countA n := by
  rw [countA_eq]; exact patternCountCut_eq_patternCount PatternShape.isUpward_upFull fun i j ↦ by
    rw [cutInShape_iff, inShape_upFull]; simp

@[simp] lemma patternCountCut_true_false_false (n : ℕ) :
    patternCountCut true false false n = countB n := by
  rw [countB_eq]; exact patternCountCut_eq_patternCount PatternShape.isUpward_upTop fun i j ↦ by
    rw [cutInShape_iff, inShape_upTop]; simp

@[simp] lemma patternCountCut_false_true_true (n : ℕ) :
    patternCountCut false true true n = countC n := by
  rw [countC_eq]; exact patternCountCut_eq_patternCount PatternShape.isUpward_upLower fun i j ↦ by
    rw [cutInShape_iff, inShape_upLower]; simp; tauto

@[simp] lemma patternCountCut_true_true_true (n : ℕ) :
    patternCountCut true true true n = countD n := by
  rw [countD_eq]; exact patternCountCut_eq_patternCount PatternShape.isUpward_upAll fun i j ↦ by
    rw [cutInShape_iff, inShape_upAll]; simp; tauto

/-- Horizontal reflection `(i, j) ↦ (i, 2 * i - j)` on generalized corner-cut patterns. -/
def reflectPatternCut {top bl br : Bool} {n : ℕ} (u : TriPatternCut top bl br n) :
    TriPatternCut top br bl n :=
  TriPatternCut.mkOf top br bl n fun i j ↦ u.cell i (2 * i - j)

lemma reflectPatternCut_cell {top bl br : Bool} {n : ℕ} (u : TriPatternCut top bl br n)
    {i j : ℕ} (hij : cutInShape top br bl n i j) :
    (reflectPatternCut u).cell i j = u.cell i (2 * i - j) := by
  rw [reflectPatternCut, TriPatternCut.mkOf_cell_of_mem hij]

private lemma cutInShape_reflect {top bl br : Bool} {n i j : ℕ}
    (hij : cutInShape top br bl n i j) : cutInShape top bl br n i (2 * i - j) := by
  rw [cutInShape_iff] at hij ⊢
  refine ⟨hij.1, by omega, fun h ⟨hi0, _⟩ ↦ hij.2.2.1 h ⟨hi0, by omega⟩,
    fun hbl ⟨hin, _⟩ ↦ hij.2.2.2.2 hbl ⟨hin, by omega⟩,
    fun hbr ⟨hin, _⟩ ↦ hij.2.2.2.1 hbr ⟨hin, by omega⟩⟩

private lemma reflectPatternCut_involutive {top bl br : Bool} {n : ℕ}
    (u : TriPatternCut top bl br n) : reflectPatternCut (reflectPatternCut u) = u := by
  ext i j; by_cases hij : cutInShape top bl br n i j
  · have hij' := cutInShape_reflect hij
    have hj : j ≤ 2 * i := by rw [cutInShape_iff] at hij; exact hij.2.1
    rw [reflectPatternCut_cell _ hij, reflectPatternCut_cell _ hij',
      show 2 * i - (2 * i - j) = j by omega]
  · rw [(reflectPatternCut (reflectPatternCut u)).cell_eq_false_of_not_mem i j hij,
      u.cell_eq_false_of_not_mem i j hij]

private lemma reflectPatternCut_mapsTo {top bl br : Bool} {n : ℕ} :
    Set.MapsTo (reflectPatternCut (top := top) (bl := bl) (br := br) (n := n))
      (patternSetCut top bl br n) (patternSetCut top br bl n) := by
  rintro u hu; rw [mem_patternSetCut] at hu; rcases hu with ⟨R, C, hpos, rfl⟩
  rw [isValidGridPos_of_isUpward PatternShape.isUpward_upFull] at hpos
  refine mem_patternSetCut.mpr ⟨R, 2 * R - C,
    (isValidGridPos_of_isUpward PatternShape.isUpward_upFull _ _ _).mpr ⟨by omega, by omega⟩, ?_⟩
  ext i j; by_cases hij : cutInShape top br bl n i j
  · have hij' := cutInShape_reflect hij; have hi := cutInShape_lt_height hij
    have hj : j ≤ 2 * i := by rw [cutInShape_iff] at hij; exact hij.2.1
    have hRi : R + i < 2 ^ (R + n + 1) := by
      have := Nat.lt_pow_self (by decide : 1 < 2) (n := R + n + 1); omega
    rw [reflectPatternCut_cell _ hij, extractPatternCut_cell_of_mem hij',
      extractPatternCut_cell_of_mem hij,
      sierpinskiTriangle_eq_superTile (R + n + 1) (R + i) _ hRi,
      sierpinskiTriangle_eq_superTile (R + n + 1) (R + i) _ hRi,
      show 2 * R - C + j = 2 * (R + i) - (C + (2 * i - j)) by omega]
    exact (sierpinskiSuperTile_reflect (R + n + 1) (R + i) _ hRi (by omega)).symm
  · rw [(reflectPatternCut _).cell_eq_false_of_not_mem i j hij,
      (extractPatternCut _ _ _ _ _ _ _).cell_eq_false_of_not_mem i j hij]

/-- Reflection invariance of generalized corner-cut pattern counts. -/
theorem patternCountCut_reflect (top bl br : Bool) (n : ℕ) :
    patternCountCut top bl br n = patternCountCut top br bl n := by
  rw [patternCountCut_def, patternCountCut_def]
  refine Set.ncard_congr (fun u _ ↦ reflectPatternCut u) (fun _ hu ↦ reflectPatternCut_mapsTo hu)
    (fun _ _ _ _ huv ↦ by
      simpa [reflectPatternCut_involutive] using congrArg reflectPatternCut huv)
    fun v hv ↦ ⟨reflectPatternCut v, reflectPatternCut_mapsTo hv, reflectPatternCut_involutive v⟩

/-- $120^\circ$ clockwise barycentric rotation on generalized corner-cut patterns. -/
def rotPatternCut {top bl br : Bool} {M : ℕ} (u : TriPatternCut top bl br M) :
    TriPatternCut br top bl M :=
  TriPatternCut.mkOf br top bl M fun i' j' ↦
    if j' % 2 = 0 then u.cell (M - 1 - i' + j' / 2) (2 * (M - 1 - i')) else false

lemma rotPatternCut_cell {top bl br : Bool} {M : ℕ} (u : TriPatternCut top bl br M)
    {i' j' : ℕ} (hij : cutInShape br top bl M i' j') :
    (rotPatternCut u).cell i' j' =
      if j' % 2 = 0 then u.cell (M - 1 - i' + j' / 2) (2 * (M - 1 - i')) else false := by
  rw [rotPatternCut, TriPatternCut.mkOf_cell_of_mem hij]

private lemma cutInShape_rot120 {top bl br : Bool} {M i' j' : ℕ} (hM : 1 ≤ M)
    (hij : cutInShape br top bl M i' j') (hj : j' % 2 = 0) :
    cutInShape top bl br M (M - 1 - i' + j' / 2) (2 * (M - 1 - i')) := by
  rw [cutInShape_iff] at hij ⊢
  exact ⟨by omega, by omega, fun h ⟨_, _⟩ ↦ hij.2.2.2.1 h ⟨by omega, by omega⟩,
    fun h ⟨_, _⟩ ↦ hij.2.2.2.2 h ⟨by omega, by omega⟩,
    fun h ⟨_, _⟩ ↦ hij.2.2.1 h ⟨by omega, by omega⟩⟩

private lemma rotPatternCut_cubed {top bl br : Bool} {M : ℕ} (hM : 1 ≤ M)
    {u : TriPatternCut top bl br M} (hodd : ∀ i j, j % 2 = 1 → u.cell i j = false) :
    rotPatternCut (rotPatternCut (rotPatternCut u)) = u := by
  ext i j; by_cases hij : cutInShape top bl br M i j
  · have hi := cutInShape_lt_height hij
    have hjle : j ≤ 2 * i := by rw [cutInShape_iff] at hij; exact hij.2.1
    rw [rotPatternCut_cell _ hij]
    by_cases hj : j % 2 = 0
    · have h1 := cutInShape_rot120 hM hij hj; have h2 := cutInShape_rot120 hM h1 (by omega)
      rw [ite_eq_left hj, rotPatternCut_cell _ h1, ite_eq_left (by omega),
        rotPatternCut_cell _ h2, ite_eq_left (by omega)]
      congr 1 <;> omega
    · rw [ite_eq_right hj, hodd i j (by omega)]
  · rw [(rotPatternCut (rotPatternCut (rotPatternCut u))).cell_eq_false_of_not_mem i j hij,
      u.cell_eq_false_of_not_mem i j hij]

private lemma patternSetCut_odd_col_false {top bl br : Bool} {M : ℕ}
    {u : TriPatternCut top bl br M} (hu : u ∈ patternSetCut top bl br M)
    {i j : ℕ} (hj : j % 2 = 1) : u.cell i j = false := by
  by_cases hij : cutInShape top bl br M i j
  · rw [mem_patternSetCut] at hu; rcases hu with ⟨R, C, hpos, rfl⟩
    rw [isValidGridPos_of_isUpward PatternShape.isUpward_upFull] at hpos
    rw [extractPatternCut_cell_of_mem hij]
    exact sierpinskiTriangle_odd_col (R + i) (C + j) (by omega)
  · exact u.cell_eq_false_of_not_mem i j hij

private lemma rotPatternCut_mapsTo {top bl br : Bool} {M : ℕ} (hM : 1 ≤ M) :
    Set.MapsTo (rotPatternCut (top := top) (bl := bl) (br := br) (M := M))
      (patternSetCut top bl br M) (patternSetCut br top bl M) := by
  rintro u hu; rw [mem_patternSetCut] at hu; rcases hu with ⟨R, C, hpos, rfl⟩
  rw [isValidGridPos_of_isUpward PatternShape.isUpward_upFull] at hpos
  let k := R + M + 1; let R' := 2 ^ k - C / 2 - M; let C' := 2 * (R - C / 2)
  have hpow : R + M < 2 ^ k := by have := Nat.lt_pow_self (by decide : 1 < 2) (n := k); omega
  refine mem_patternSetCut.mpr ⟨R', C', (isValidGridPos_of_isUpward
    PatternShape.isUpward_upFull _ _ _).mpr ⟨by omega, by dsimp [R', C']; omega⟩, ?_⟩
  ext i' j'; by_cases hij : cutInShape br top bl M i' j'
  · have hi' := cutInShape_lt_height hij
    have hjle : j' ≤ 2 * i' := by rw [cutInShape_iff] at hij; exact hij.2.1
    rw [rotPatternCut_cell _ hij, extractPatternCut_cell_of_mem hij]
    by_cases hj' : j' % 2 = 0
    · rw [ite_eq_left hj', extractPatternCut_cell_of_mem (cutInShape_rot120 hM hij hj')]
      let r := R + (M - 1 - i' + j' / 2); let c := C + 2 * (M - 1 - i')
      have hr : r < 2 ^ k := by dsimp [r]; omega
      have hR'i : R' + i' < 2 ^ k := by dsimp [R']; omega
      rw [sierpinskiTriangle_eq_superTile k r c hr,
        sierpinskiTriangle_eq_superTile k (R' + i') (C' + j') hR'i]
      have hrot := sierpinskiSuperTile_rot120 k r c hr (by dsimp [r, c]; omega)
        (by dsimp [c]; omega)
      rw [show 2 ^ k - 1 - c / 2 = R' + i' by dsimp [c, R']; omega,
        show 2 * (r - c / 2) = C' + j' by dsimp [r, c, C']; omega] at hrot
      exact hrot.symm
    · rw [ite_eq_right hj']
      exact (sierpinskiTriangle_odd_col (R' + i') (C' + j') (by dsimp [C']; omega)).symm
  · rw [(rotPatternCut _).cell_eq_false_of_not_mem i' j' hij,
      (extractPatternCut _ _ _ _ _ _ _).cell_eq_false_of_not_mem i' j' hij]

private lemma rotPatternCut_injOn {top bl br : Bool} {M : ℕ} (hM : 1 ≤ M) :
    Set.InjOn (rotPatternCut (top := top) (bl := bl) (br := br) (M := M))
      (patternSetCut top bl br M) := by
  intro u hu v hv huv
  have h1 := congrArg (fun w ↦ rotPatternCut (rotPatternCut w)) huv
  rwa [rotPatternCut_cubed hM (fun i j hj ↦ patternSetCut_odd_col_false hu hj),
    rotPatternCut_cubed hM (fun i j hj ↦ patternSetCut_odd_col_false hv hj)] at h1

/-- $120^\circ$ rotational invariance of generalized corner-cut pattern counts. -/
theorem patternCountCut_rot120 (top bl br : Bool) (M : ℕ) :
    patternCountCut top bl br M = patternCountCut br top bl M := by
  rw [patternCountCut_def, patternCountCut_def]
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · refine Set.ncard_congr (fun _ _ ↦ extractPatternCut sierpinskiTriangle br top bl 0 0 0)
      (fun _ _ ↦ mem_patternSetCut.mpr ⟨0, 0,
        (isValidGridPos_of_isUpward PatternShape.isUpward_upFull _ _ _).mpr ⟨rfl, le_rfl⟩, rfl⟩)
      (fun x y _ _ _ ↦ by
        ext i j; have hnot : ¬ cutInShape top bl br 0 i j := by rw [cutInShape_iff]; omega
        rw [x.cell_eq_false_of_not_mem i j hnot, y.cell_eq_false_of_not_mem i j hnot])
      fun y _ ↦ ⟨extractPatternCut sierpinskiTriangle top bl br 0 0 0,
        mem_patternSetCut.mpr ⟨0, 0,
          (isValidGridPos_of_isUpward PatternShape.isUpward_upFull _ _ _).mpr ⟨rfl, le_rfl⟩, rfl⟩,
        by ext i j; have hnot : ¬ cutInShape br top bl 0 i j := by rw [cutInShape_iff]; omega
           rw [y.cell_eq_false_of_not_mem i j hnot,
             (extractPatternCut _ _ _ _ _ _ _).cell_eq_false_of_not_mem i j hnot]⟩
  · have h12 := Set.ncard_le_ncard_of_injOn rotPatternCut (rotPatternCut_mapsTo hM)
      (rotPatternCut_injOn hM) (Set.toFinite (patternSetCut br top bl M))
    have h23 := Set.ncard_le_ncard_of_injOn rotPatternCut (rotPatternCut_mapsTo hM)
      (rotPatternCut_injOn hM) (Set.toFinite (patternSetCut bl br top M))
    have h31 := Set.ncard_le_ncard_of_injOn rotPatternCut (rotPatternCut_mapsTo hM)
      (rotPatternCut_injOn hM) (Set.toFinite (patternSetCut top bl br M))
    omega

@[simp] lemma patternCountCut_false_true_false (n : ℕ) :
    patternCountCut false true false n = countB n := by
  rw [patternCountCut_rot120, patternCountCut_rot120, patternCountCut_true_false_false]

@[simp] lemma patternCountCut_false_false_true (n : ℕ) :
    patternCountCut false false true n = countB n := by
  rw [patternCountCut_rot120, patternCountCut_true_false_false]

@[simp] lemma patternCountCut_true_true_false (n : ℕ) :
    patternCountCut true true false n = countC n := by
  rw [patternCountCut_rot120, patternCountCut_false_true_true]

@[simp] lemma patternCountCut_true_false_true (n : ℕ) :
    patternCountCut true false true n = countC n := by
  rw [patternCountCut_reflect, patternCountCut_true_true_false]

/-! ## Unified Upward Phase Bijections -/

/-- Coarse-to-fine map sending a generalized corner-cut upward pattern of size `M` to an
upward pattern of shape `α` and size `m` in super-tile phase `(r₀, c₀)`. -/
def coarseToFineUp (α : PatternShape) (m r₀ c₀ : ℕ) {top bl br : Bool} {M : ℕ}
    (v : TriPatternCut top bl br M) : TriPattern α m :=
  TriPattern.mkOf α m fun i j ↦ substUpGrid v.cell (r₀ + i) (c₀ + j)

lemma coarseToFineUp_cell (α : PatternShape) (m r₀ c₀ : ℕ) {top bl br : Bool} {M : ℕ}
    (v : TriPatternCut top bl br M) (i j : ℕ) : (coarseToFineUp α m r₀ c₀ v).cell i j =
      if inShape α m i j then substUpGrid v.cell (r₀ + i) (c₀ + j) else false := by
  rw [coarseToFineUp, TriPattern.mkOf_cell_eq_ite]

@[simp] lemma coarseToFineUp_cell_of_mem {α : PatternShape} {m r₀ c₀ : ℕ} {top bl br : Bool}
    {M : ℕ} (v : TriPatternCut top bl br M) {i j : ℕ} (hij : inShape α m i j) :
    (coarseToFineUp α m r₀ c₀ v).cell i j = substUpGrid v.cell (r₀ + i) (c₀ + j) := by
  rw [coarseToFineUp_cell, ite_eq_left hij]

/-- Fine-to-coarse inverse map recovering a generalized corner-cut upward pattern of size `M`
from an upward pattern of shape `α` and size `m` in super-tile phase `(r₀, c₀)`. -/
def fineToCoarseUp (α : PatternShape) (m r₀ c₀ : ℕ) (top bl br : Bool) (M : ℕ)
    (u : TriPattern α m) : TriPatternCut top bl br M :=
  TriPatternCut.mkOf top bl br M fun a b ↦
    if b % 2 = 1 then false
    else if r₀ ≤ 2 * a ∧ c₀ ≤ 2 * b ∧ inShape α m (2 * a - r₀) (2 * b - c₀) then
      u.cell (2 * a - r₀) (2 * b - c₀)
    else if r₀ ≤ 2 * a + 1 ∧ c₀ ≤ 2 * b ∧ inShape α m (2 * a + 1 - r₀) (2 * b - c₀) then
      u.cell (2 * a + 1 - r₀) (2 * b - c₀)
    else if r₀ ≤ 2 * a + 1 ∧ c₀ ≤ 2 * b + 2 ∧ inShape α m (2 * a + 1 - r₀) (2 * b + 2 - c₀)
    then u.cell (2 * a + 1 - r₀) (2 * b + 2 - c₀) else false

lemma fineToCoarseUp_cell_of_mem {α : PatternShape} {m r₀ c₀ : ℕ} {top bl br : Bool} {M : ℕ}
    (u : TriPattern α m) {a b : ℕ} (hab : cutInShape top bl br M a b) :
    (fineToCoarseUp α m r₀ c₀ top bl br M u).cell a b = if b % 2 = 1 then false
      else if r₀ ≤ 2 * a ∧ c₀ ≤ 2 * b ∧ inShape α m (2 * a - r₀) (2 * b - c₀) then
        u.cell (2 * a - r₀) (2 * b - c₀)
      else if r₀ ≤ 2 * a + 1 ∧ c₀ ≤ 2 * b ∧ inShape α m (2 * a + 1 - r₀) (2 * b - c₀) then
        u.cell (2 * a + 1 - r₀) (2 * b - c₀)
      else if r₀ ≤ 2 * a + 1 ∧ c₀ ≤ 2 * b + 2 ∧ inShape α m (2 * a + 1 - r₀) (2 * b + 2 - c₀)
      then u.cell (2 * a + 1 - r₀) (2 * b + 2 - c₀) else false := by
  rw [fineToCoarseUp, TriPatternCut.mkOf_cell_of_mem hab]

/-- Equivalence between fine upward extraction at `(2 * R' + r₀, 2 * C' + c₀)` and
`coarseToFineUp` applied to coarse extraction at `(R', C')`. -/
theorem extractPattern_eq_coarseToFineUp {α : PatternShape} (hup : α.isUpward = true)
    {m r₀ c₀ : ℕ} {top bl br : Bool} {M R' C' : ℕ} (hc₀ : c₀ % 2 = 0)
    (hpos : IsValidGridPos .upFull R' C' M)
    (hfwd : ∀ i j, inShape α m i j → j % 2 = 0 →
      ¬ ((r₀ + i) % 2 = 0 ∧ ((c₀ + j) / 2) % 2 = 1) →
      cutInShape top bl br M ((r₀ + i) / 2) (2 * ((c₀ + j) / 4))) :
    extractPattern sierpinskiTriangle α (2 * R' + r₀) (2 * C' + c₀) m =
      coarseToFineUp α m r₀ c₀ (extractPatternCut sierpinskiTriangle top bl br R' C' M) := by
  rw [isValidGridPos_of_isUpward PatternShape.isUpward_upFull] at hpos
  ext i j; by_cases hij : inShape α m i j
  · rw [extractPattern_cell_of_upward hup hij, coarseToFineUp_cell_of_mem _ hij,
      ← substUpGrid_sierpinskiTriangle (2 * R' + r₀ + i) (2 * C' + c₀ + j),
      substUpGrid_def, substUpGrid_def]
    by_cases hj : j % 2 = 1
    · rw [ite_eq_left (by omega : (2 * C' + c₀ + j) % 2 = 1),
        ite_eq_left (by omega : (c₀ + j) % 2 = 1)]
    · rw [ite_eq_right (by omega : ¬ (2 * C' + c₀ + j) % 2 = 1),
        ite_eq_right (by omega : ¬ (c₀ + j) % 2 = 1)]
      by_cases hkill : (r₀ + i) % 2 = 0 ∧ ((c₀ + j) / 2) % 2 = 1
      · rw [ite_eq_left (by omega : (2 * R' + r₀ + i) % 2 = 0 ∧
            ((2 * C' + c₀ + j) / 2) % 2 = 1), ite_eq_left hkill]
      · rw [ite_eq_right (by omega : ¬ ((2 * R' + r₀ + i) % 2 = 0 ∧
            ((2 * C' + c₀ + j) / 2) % 2 = 1)), ite_eq_right hkill,
          show (c₀ + j) / 2 / 2 = (c₀ + j) / 4 by omega,
          extractPatternCut_cell_of_mem (hfwd i j hij (by omega) hkill)]
        congr 1 <;> omega
  · rw [extractPattern_cell_of_not_mem hij,
      (coarseToFineUp _ _ _ _ _).cell_eq_false_of_not_mem i j hij]

/-- Left-inverse property of `fineToCoarseUp` on coarse corner-cut patterns with zero odd-column
cells. -/
theorem fineToCoarseUp_coarseToFineUp {α : PatternShape} {m r₀ c₀ : ℕ} {top bl br : Bool}
    {M : ℕ} {v : TriPatternCut top bl br M} (hodd : ∀ a b, b % 2 = 1 → v.cell a b = false)
    (hbwd : ∀ a b, cutInShape top bl br M a b → b % 2 = 0 →
      (r₀ ≤ 2 * a ∧ c₀ ≤ 2 * b ∧ inShape α m (2 * a - r₀) (2 * b - c₀)) ∨
      (r₀ ≤ 2 * a + 1 ∧ c₀ ≤ 2 * b ∧ inShape α m (2 * a + 1 - r₀) (2 * b - c₀)) ∨
      (r₀ ≤ 2 * a + 1 ∧ c₀ ≤ 2 * b + 2 ∧ inShape α m (2 * a + 1 - r₀) (2 * b + 2 - c₀))) :
    fineToCoarseUp α m r₀ c₀ top bl br M (coarseToFineUp α m r₀ c₀ v) = v := by
  ext a b; by_cases hab : cutInShape top bl br M a b
  · rw [fineToCoarseUp_cell_of_mem _ hab]
    by_cases hb : b % 2 = 1
    · rw [ite_eq_left hb, hodd a b hb]
    · have hb0 : b % 2 = 0 := by omega
      rw [ite_eq_right hb]
      by_cases h1 : r₀ ≤ 2 * a ∧ c₀ ≤ 2 * b ∧ inShape α m (2 * a - r₀) (2 * b - c₀)
      · rw [ite_eq_left h1, coarseToFineUp_cell_of_mem _ h1.2.2,
          show r₀ + (2 * a - r₀) = 2 * a by omega, show c₀ + (2 * b - c₀) = 4 * (b / 2) by omega,
          substUpGrid_even_four_mul, show 2 * (b / 2) = b by omega]
      · rw [ite_eq_right h1]
        by_cases h2 : r₀ ≤ 2 * a + 1 ∧ c₀ ≤ 2 * b ∧ inShape α m (2 * a + 1 - r₀) (2 * b - c₀)
        · rw [ite_eq_left h2, coarseToFineUp_cell_of_mem _ h2.2.2,
            show r₀ + (2 * a + 1 - r₀) = 2 * a + 1 by omega,
            show c₀ + (2 * b - c₀) = 4 * (b / 2) by omega,
            substUpGrid_odd_four_mul, show 2 * (b / 2) = b by omega]
        · have h3 := ((hbwd a b hab hb0).resolve_left h1).resolve_left h2
          rw [ite_eq_right h2, ite_eq_left h3, coarseToFineUp_cell_of_mem _ h3.2.2,
            show r₀ + (2 * a + 1 - r₀) = 2 * a + 1 by omega,
            show c₀ + (2 * b + 2 - c₀) = 4 * (b / 2) + 2 by omega,
            substUpGrid_odd_four_mul_add_two, show 2 * (b / 2) = b by omega]
  · rw [TriPatternCut.cell_eq_false_of_not_mem _ a b hab, v.cell_eq_false_of_not_mem a b hab]

/-- Unified bijection theorem `coarseToFineUp : patternSetCut top bl br M ↔ phasePatternSet`. -/
theorem coarseToFineUp_bijOn {α : PatternShape} (hup : α.isUpward = true)
    {m r₀ c₀ : ℕ} (hr₀c₀ : (r₀, c₀) ∈ phaseIndices) {top bl br : Bool} {M : ℕ}
    (hfwd : ∀ i j, inShape α m i j → j % 2 = 0 →
      ¬ ((r₀ + i) % 2 = 0 ∧ ((c₀ + j) / 2) % 2 = 1) →
      cutInShape top bl br M ((r₀ + i) / 2) (2 * ((c₀ + j) / 4)))
    (hbwd : ∀ a b, cutInShape top bl br M a b → b % 2 = 0 →
      (r₀ ≤ 2 * a ∧ c₀ ≤ 2 * b ∧ inShape α m (2 * a - r₀) (2 * b - c₀)) ∨
      (r₀ ≤ 2 * a + 1 ∧ c₀ ≤ 2 * b ∧ inShape α m (2 * a + 1 - r₀) (2 * b - c₀)) ∨
      (r₀ ≤ 2 * a + 1 ∧ c₀ ≤ 2 * b + 2 ∧ inShape α m (2 * a + 1 - r₀) (2 * b + 2 - c₀))) :
    Set.BijOn (coarseToFineUp α m r₀ c₀ (top := top) (bl := bl) (br := br) (M := M))
      (patternSetCut top bl br M) (phasePatternSet r₀ c₀ α m) := by
  have hrc_vals : (r₀ = 0 ∧ c₀ = 0) ∨ (r₀ = 1 ∧ c₀ = 0) ∨
      (r₀ = 1 ∧ c₀ = 2) ∨ (r₀ = 2 ∧ c₀ = 2) := by
    rw [mem_phaseIndices] at hr₀c₀; rcases hr₀c₀ with h | h | h | h <;> cases h <;> simp
  have hc₀ : c₀ % 2 = 0 := by
    rcases hrc_vals with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  refine ⟨?_, ?_, ?_⟩
  · intro v hv; rw [mem_patternSetCut] at hv; rcases hv with ⟨R', C', hpos', rfl⟩
    rw [← extractPattern_eq_coarseToFineUp hup hc₀ hpos' hfwd, mem_phasePatternSet_upward hup]
    rw [isValidGridPos_of_isUpward PatternShape.isUpward_upFull] at hpos'
    refine ⟨2 * R' + r₀, 2 * C' + c₀,
      (isValidGridPos_of_isUpward hup _ _ _).mpr ⟨by omega, ?_⟩, ?_, ?_, rfl⟩ <;>
      rcases hrc_vals with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  · intro v₁ hv₁ v₂ hv₂ huv
    have h := congrArg (fineToCoarseUp α m r₀ c₀ top bl br M) huv
    rwa [fineToCoarseUp_coarseToFineUp (fun a b hb ↦ patternSetCut_odd_col_false hv₁ hb) hbwd,
      fineToCoarseUp_coarseToFineUp (fun a b hb ↦ patternSetCut_odd_col_false hv₂ hb) hbwd] at h
  · intro u hu; rw [mem_phasePatternSet_upward hup] at hu
    rcases hu with ⟨R, C, hpos, hR, hC, rfl⟩
    rw [isValidGridPos_of_isUpward hup] at hpos; rcases hpos with ⟨hC_even, hC_le⟩
    have ⟨R', C', hR', hC', hpos'⟩ :
        ∃ R' C', 2 * R' + r₀ = R ∧ 2 * C' + c₀ = C ∧ IsValidGridPos .upFull R' C' M := by
      simp only [isValidGridPos_of_isUpward PatternShape.isUpward_upFull]
      rcases hrc_vals with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [Nat.zero_mod, Nat.one_mod, Nat.mod_self,
          show (2 : ℕ) % 4 = 2 by decide] at hR hC
      · exact ⟨R / 2, C / 2, by omega, by omega, by omega, by omega⟩
      · exact ⟨R / 2, C / 2, by omega, by omega, by omega, by omega⟩
      · exact ⟨R / 2, 2 * (C / 4), by omega, by omega, by omega, by omega⟩
      · exact ⟨(R - 2) / 2, 2 * (C / 4), by omega, by omega, by omega, by omega⟩
    exact ⟨_, mem_patternSetCut.mpr ⟨R', C', hpos', rfl⟩,
      by rw [← extractPattern_eq_coarseToFineUp hup hc₀ hpos' hfwd, hR', hC']⟩

private lemma phasePatternSet_ncard_upward_eq_cut {α : PatternShape} (hup : α.isUpward = true)
    {m r₀ c₀ : ℕ} (hr₀c₀ : (r₀, c₀) ∈ phaseIndices) {top bl br : Bool} {M : ℕ}
    (hfwd : ∀ i j, inShape α m i j → j % 2 = 0 →
      ¬ ((r₀ + i) % 2 = 0 ∧ ((c₀ + j) / 2) % 2 = 1) →
      cutInShape top bl br M ((r₀ + i) / 2) (2 * ((c₀ + j) / 4)))
    (hbwd : ∀ a b, cutInShape top bl br M a b → b % 2 = 0 →
      (r₀ ≤ 2 * a ∧ c₀ ≤ 2 * b ∧ inShape α m (2 * a - r₀) (2 * b - c₀)) ∨
      (r₀ ≤ 2 * a + 1 ∧ c₀ ≤ 2 * b ∧ inShape α m (2 * a + 1 - r₀) (2 * b - c₀)) ∨
      (r₀ ≤ 2 * a + 1 ∧ c₀ ≤ 2 * b + 2 ∧ inShape α m (2 * a + 1 - r₀) (2 * b + 2 - c₀))) :
    (phasePatternSet r₀ c₀ α m).ncard = patternCountCut top bl br M := by
  have hbij := coarseToFineUp_bijOn hup hr₀c₀ hfwd hbwd; rw [patternCountCut_def]
  exact (Set.ncard_congr (fun v _ ↦ coarseToFineUp α m r₀ c₀ v) hbij.mapsTo
    (fun _ _ hv₁ hv₂ huv ↦ hbij.injOn hv₁ hv₂ huv)
    fun u hu ↦ by rcases hbij.surjOn hu with ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩).symm

private def shapeHasTopCut : PatternShape → Bool | .upTop | .upAll => true | _ => false
private def shapeHasBotCut : PatternShape → Bool | .upLower | .upAll => true | _ => false

private lemma inShape_iff_cutInShape {α : PatternShape} (hup : α.isUpward = true) (m i j : ℕ) :
    inShape α m i j ↔
      cutInShape (shapeHasTopCut α) (shapeHasBotCut α) (shapeHasBotCut α) m i j := by
  cases α <;> simp [shapeHasTopCut, shapeHasBotCut] at hup ⊢ <;> tauto

private lemma cutInShape_up {top bl br : Bool} {m x y : ℕ} (hx : x < m := by omega)
    (hy : y ≤ 2 * x := by omega) (ht : top = true → ¬ (x = 0 ∧ y = 0) := by
      intro h ⟨_, _⟩; first | exact absurd h (by decide) | omega)
    (hl : bl = true → ¬ (x = m - 1 ∧ y = 0) := by
      intro h ⟨_, _⟩; first | exact absurd h (by decide) | omega)
    (hr : br = true → ¬ (x = m - 1 ∧ y = 2 * (m - 1)) := by
      intro h ⟨_, _⟩; first | exact absurd h (by decide) | omega) :
    cutInShape top bl br m x y := (cutInShape_iff top bl br m x y).mpr ⟨hx, hy, ht, hl, hr⟩

private lemma cutInShape_of_inShape {α : PatternShape} (hup : α.isUpward = true) {m i j : ℕ}
    (h : inShape α m i j) :
    i < m ∧ j ≤ 2 * i ∧ (shapeHasTopCut α = true → ¬ (i = 0 ∧ j = 0)) ∧
      (shapeHasBotCut α = true → ¬ (i = m - 1 ∧ j = 0)) ∧
      (shapeHasBotCut α = true → ¬ (i = m - 1 ∧ j = 2 * (m - 1))) := by
  rwa [inShape_iff_cutInShape hup, cutInShape_iff] at h

private lemma phase_ncard_upward_even {α : PatternShape} (hup : α.isUpward = true) {n : ℕ}
    (hn : 2 ≤ n) :
    (phasePatternSet 0 0 α (2 * n)).ncard = countA n ∧
      (phasePatternSet 1 0 α (2 * n)).ncard =
        patternCountCut (shapeHasTopCut α) (shapeHasBotCut α) true (n + 1) ∧
      (phasePatternSet 1 2 α (2 * n)).ncard =
        patternCountCut (shapeHasTopCut α) true (shapeHasBotCut α) (n + 1) ∧
      (phasePatternSet 2 2 α (2 * n)).ncard =
        patternCountCut true (shapeHasBotCut α) (shapeHasBotCut α) (n + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← patternCountCut_false_false_false]
    refine phasePatternSet_ncard_upward_eq_cut hup (by simp) (fun i j hij _ _ ↦ by
      have := cutInShape_of_inShape hup hij; exact cutInShape_up) fun a b hab _ ↦ by
      rw [cutInShape_iff] at hab; simp only [inShape_iff_cutInShape hup]
      by_cases h0 : a = 0 ∧ b = 0
      · obtain ⟨rfl, rfl⟩ := h0; exact Or.inr (Or.inl ⟨by omega, by omega, cutInShape_up⟩)
      · exact Or.inl ⟨by omega, by omega, cutInShape_up⟩
  · refine phasePatternSet_ncard_upward_eq_cut hup (by simp) (fun i j hij _ _ ↦ by
      have h := cutInShape_of_inShape hup hij
      exact cutInShape_up (ht := fun ht ⟨_, _⟩ ↦ h.2.2.1 ht ⟨by omega, by omega⟩)
        (hl := fun hb ⟨_, _⟩ ↦ h.2.2.2.1 hb ⟨by omega, by omega⟩)) fun a b hab _ ↦ by
      rw [cutInShape_iff] at hab; simp only [inShape_iff_cutInShape hup]
      by_cases hb2a : b = 2 * a
      · have han : a < n := by by_contra hge; exact hab.2.2.2.2 rfl ⟨by omega, by omega⟩
        exact Or.inr (Or.inl ⟨by omega, by omega,
          cutInShape_up (ht := fun ht ⟨_, _⟩ ↦ hab.2.2.1 ht ⟨by omega, by omega⟩)⟩)
      · exact Or.inl ⟨by omega, by omega,
          cutInShape_up (hl := fun hb ⟨_, _⟩ ↦ hab.2.2.2.1 hb ⟨by omega, by omega⟩)⟩
  · refine phasePatternSet_ncard_upward_eq_cut hup (by simp) (fun i j hij _ _ ↦ by
      have h := cutInShape_of_inShape hup hij
      exact cutInShape_up (ht := fun ht ⟨_, _⟩ ↦ h.2.2.1 ht ⟨by omega, by omega⟩)
        (hr := fun hb ⟨_, _⟩ ↦ h.2.2.2.2 hb ⟨by omega, by omega⟩)) fun a b hab _ ↦ by
      rw [cutInShape_iff] at hab; simp only [inShape_iff_cutInShape hup]
      by_cases hb0 : b = 0
      · have han : a < n := by by_contra hge; exact hab.2.2.2.1 rfl ⟨by omega, hb0⟩
        exact Or.inr (Or.inr ⟨by omega, by omega,
          cutInShape_up (ht := fun ht ⟨_, _⟩ ↦ hab.2.2.1 ht ⟨by omega, by omega⟩)⟩)
      · exact Or.inl ⟨by omega, by omega,
          cutInShape_up (hr := fun hb ⟨_, _⟩ ↦ hab.2.2.2.2 hb ⟨by omega, by omega⟩)⟩
  · refine phasePatternSet_ncard_upward_eq_cut hup (by simp) (fun i j hij _ _ ↦ by
      have h := cutInShape_of_inShape hup hij
      exact cutInShape_up (hl := fun hb ⟨_, _⟩ ↦ h.2.2.2.1 hb ⟨by omega, by omega⟩)
        (hr := fun hb ⟨_, _⟩ ↦ h.2.2.2.2 hb ⟨by omega, by omega⟩)) fun a b hab _ ↦ by
      rw [cutInShape_iff] at hab; simp only [inShape_iff_cutInShape hup]
      have ha : 1 ≤ a := by by_contra ha0; exact hab.2.2.1 rfl ⟨by omega, by omega⟩
      by_cases hb0 : b = 0
      · exact Or.inr (Or.inr ⟨by omega, by omega,
          cutInShape_up (hl := fun hb ⟨_, _⟩ ↦ hab.2.2.2.1 hb ⟨by omega, hb0⟩)⟩)
      · by_cases hb2a : b = 2 * a
        · exact Or.inr (Or.inl ⟨by omega, by omega,
            cutInShape_up (hr := fun hb ⟨_, _⟩ ↦ hab.2.2.2.2 hb ⟨by omega, by omega⟩)⟩)
        · exact Or.inl ⟨by omega, by omega, cutInShape_up⟩

private lemma phase_ncard_upward_odd {α : PatternShape} (hup : α.isUpward = true) {n : ℕ}
    (hn : 1 ≤ n) :
    (phasePatternSet 0 0 α (2 * n + 1)).ncard =
        patternCountCut false (shapeHasBotCut α) (shapeHasBotCut α) (n + 1) ∧
      (phasePatternSet 1 0 α (2 * n + 1)).ncard =
        patternCountCut (shapeHasTopCut α) false (shapeHasBotCut α) (n + 1) ∧
      (phasePatternSet 1 2 α (2 * n + 1)).ncard =
        patternCountCut (shapeHasTopCut α) (shapeHasBotCut α) false (n + 1) ∧
      (phasePatternSet 2 2 α (2 * n + 1)).ncard = countD (n + 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine phasePatternSet_ncard_upward_eq_cut hup (by simp) (fun i j hij _ _ ↦ by
      have h := cutInShape_of_inShape hup hij
      exact cutInShape_up (hl := fun hb ⟨_, _⟩ ↦ h.2.2.2.1 hb ⟨by omega, by omega⟩)
        (hr := fun hb ⟨_, _⟩ ↦ h.2.2.2.2 hb ⟨by omega, by omega⟩)) fun a b hab _ ↦ by
      rw [cutInShape_iff] at hab; simp only [inShape_iff_cutInShape hup]
      by_cases h0 : a = 0 ∧ b = 0
      · obtain ⟨rfl, rfl⟩ := h0; exact Or.inr (Or.inl ⟨by omega, by omega, cutInShape_up⟩)
      · exact Or.inl ⟨by omega, by omega,
          cutInShape_up (hl := fun hb ⟨_, _⟩ ↦ hab.2.2.2.1 hb ⟨by omega, by omega⟩)
            (hr := fun hb ⟨_, _⟩ ↦ hab.2.2.2.2 hb ⟨by omega, by omega⟩)⟩
  · refine phasePatternSet_ncard_upward_eq_cut hup (by simp) (fun i j hij _ _ ↦ by
      have h := cutInShape_of_inShape hup hij
      exact cutInShape_up (ht := fun ht ⟨_, _⟩ ↦ h.2.2.1 ht ⟨by omega, by omega⟩)
        (hr := fun hb ⟨_, _⟩ ↦ h.2.2.2.2 hb ⟨by omega, by omega⟩)) fun a b hab _ ↦ by
      rw [cutInShape_iff] at hab; simp only [inShape_iff_cutInShape hup]
      by_cases hb2a : b = 2 * a
      · exact Or.inr (Or.inl ⟨by omega, by omega,
          cutInShape_up (ht := fun ht ⟨_, _⟩ ↦ hab.2.2.1 ht ⟨by omega, by omega⟩)
            (hr := fun hb ⟨_, _⟩ ↦ hab.2.2.2.2 hb ⟨by omega, by omega⟩)⟩)
      · exact Or.inl ⟨by omega, by omega, cutInShape_up⟩
  · refine phasePatternSet_ncard_upward_eq_cut hup (by simp) (fun i j hij _ _ ↦ by
      have h := cutInShape_of_inShape hup hij
      exact cutInShape_up (ht := fun ht ⟨_, _⟩ ↦ h.2.2.1 ht ⟨by omega, by omega⟩)
        (hl := fun hb ⟨_, _⟩ ↦ h.2.2.2.1 hb ⟨by omega, by omega⟩)) fun a b hab _ ↦ by
      rw [cutInShape_iff] at hab; simp only [inShape_iff_cutInShape hup]
      by_cases hb0 : b = 0
      · exact Or.inr (Or.inr ⟨by omega, by omega,
          cutInShape_up (ht := fun ht ⟨_, _⟩ ↦ hab.2.2.1 ht ⟨by omega, by omega⟩)
            (hl := fun hb ⟨_, _⟩ ↦ hab.2.2.2.1 hb ⟨by omega, hb0⟩)⟩)
      · exact Or.inl ⟨by omega, by omega, cutInShape_up⟩
  · rw [← patternCountCut_true_true_true]
    refine phasePatternSet_ncard_upward_eq_cut hup (by simp) (fun i j hij _ _ ↦ by
      have := cutInShape_of_inShape hup hij; exact cutInShape_up) fun a b hab _ ↦ by
      rw [cutInShape_iff] at hab; simp only [inShape_iff_cutInShape hup]
      have ha : 1 ≤ a := by by_contra ha0; exact hab.2.2.1 rfl ⟨by omega, by omega⟩
      by_cases hb0 : b = 0
      · have han : a < n + 1 := by by_contra hge; exact hab.2.2.2.1 rfl ⟨by omega, hb0⟩
        exact Or.inr (Or.inr ⟨by omega, by omega, cutInShape_up⟩)
      · by_cases hb2a : b = 2 * a
        · have han : a < n + 1 := by by_contra hge; exact hab.2.2.2.2 rfl ⟨by omega, by omega⟩
          exact Or.inr (Or.inl ⟨by omega, by omega, cutInShape_up⟩)
        · exact Or.inl ⟨by omega, by omega, cutInShape_up⟩

/-! ## Unified Downward Phase Bijections -/

private lemma testBit_mul_two_pow_add_lt {k q r : ℕ} (hr : r < 2 ^ k) :
    (q * 2 ^ k + r).testBit k = decide (q % 2 = 1) := by
  induction k generalizing q r with
  | zero => cases r with | zero => simp | succ => omega
  | succ k ih =>
    rw [Nat.pow_succ'] at hr ⊢
    rw [Nat.testBit_succ, show (q * (2 * 2 ^ k) + r) / 2 = q * 2 ^ k + r / 2 by
      rw [Nat.mul_left_comm q 2]; omega]
    exact ih (by omega)

private lemma testBit_eq_false_of_lt {x k : ℕ} (hx : x < 2 ^ k) : x.testBit k = false := by
  induction k generalizing x with
  | zero => cases x with | zero => rfl | succ => omega
  | succ k ih => rw [Nat.testBit_succ]; apply ih; rw [Nat.pow_succ'] at hx; omega

private lemma testBit_mul_two_pow_add_of_lt {k q r i : ℕ} (hi : i < k) :
    (q * 2 ^ k + r).testBit i = r.testBit i := by
  induction k generalizing q r i with
  | zero => omega
  | succ k ih =>
    cases i with
    | zero =>
      simp only [Nat.testBit_zero, Nat.pow_succ']
      rw [show (q * (2 * 2 ^ k) + r) % 2 = r % 2 by rw [Nat.mul_left_comm q 2]; omega]
    | succ i =>
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.pow_succ',
        show (q * (2 * 2 ^ k) + r) / 2 = q * 2 ^ k + r / 2 by rw [Nat.mul_left_comm q 2]; omega]
      exact ih (by omega)

private lemma sierpinskiTriangle_shift_3K_2K {k x y : ℕ} (hx : x < 2 ^ k)
    (hy : y < 2 ^ (k + 1)) :
    sierpinskiTriangle (3 * 2 ^ k + x) (2 * 2 ^ k + y) = sierpinskiTriangle x y := by
  rw [sierpinskiTriangle_eq_bitwise, sierpinskiTriangle_eq_bitwise, decide_eq_decide]
  rw [Nat.pow_succ'] at hy
  by_cases hy2 : y % 2 = 0
  · have hand : ((3 * 2 ^ k + x) &&& (2 ^ k + y / 2) = 2 ^ k + y / 2) ↔
        (x &&& (y / 2) = y / 2) := by
      constructor <;> intro h <;> apply Nat.eq_of_testBit_eq <;> intro t
      · have ht := congrArg (·.testBit t) h; rw [Nat.testBit_and] at ht ⊢
        by_cases htk : t < k
        · have h1 := testBit_mul_two_pow_add_of_lt (q := 3) (r := x) htk
          have h2 := testBit_mul_two_pow_add_of_lt (q := 1) (r := y / 2) htk
          rw [one_mul] at h2; rwa [h1, h2] at ht
        · have hpow : 2 ^ k ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
          simp [testBit_eq_false_of_lt (lt_of_lt_of_le hx hpow),
            testBit_eq_false_of_lt (lt_of_lt_of_le (by omega : y / 2 < 2 ^ k) hpow)]
      · rw [Nat.testBit_and]
        rcases lt_trichotomy t k with htk | rfl | htk
        · have h1 := testBit_mul_two_pow_add_of_lt (q := 3) (r := x) htk
          have h2 := testBit_mul_two_pow_add_of_lt (q := 1) (r := y / 2) htk
          rw [one_mul] at h2; rw [h1, h2, ← Nat.testBit_and, h]
        · simp [testBit_mul_two_pow_add_lt (q := 3) hx]
        · have hk1 : 2 ^ (k + 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) htk
          rw [Nat.pow_succ'] at hk1
          simp [testBit_eq_false_of_lt (by omega : 2 ^ k + y / 2 < 2 ^ t)]
    have hd1 : (2 * 2 ^ k + y) / 2 = 2 ^ k + y / 2 := by omega
    constructor
    · rintro ⟨_, _, hland⟩; rw [hd1, hand] at hland
      have hle_and : y / 2 ≤ x := by rw [← hland]; exact Nat.and_le_left
      exact ⟨by omega, hy2, hland⟩
    · rintro ⟨_, _, hland⟩; exact ⟨by omega, by omega, by rw [hd1, hand]; exact hland⟩
  · simp [hy2]

/-- Coarse-to-fine map sending a downward pattern of size `M` to a downward pattern of size `m`
with local substitution offset `(r_off, c_off)`. -/
def coarseToFineDown (m r_off c_off : ℕ) {M : ℕ} (v : TriPattern .downFull M) :
    TriPattern .downFull m :=
  TriPattern.mkOf .downFull m fun i j ↦ substDownGrid v.cell (r_off + i) (c_off + j)

lemma coarseToFineDown_cell (m r_off c_off : ℕ) {M : ℕ} (v : TriPattern .downFull M) (i j : ℕ) :
    (coarseToFineDown m r_off c_off v).cell i j =
      if inShape .downFull m i j then substDownGrid v.cell (r_off + i) (c_off + j)
      else false := by rw [coarseToFineDown, TriPattern.mkOf_cell_eq_ite]

@[simp] lemma coarseToFineDown_cell_of_mem {m r_off c_off M : ℕ} (v : TriPattern .downFull M)
    {i j : ℕ} (hij : inShape .downFull m i j) :
    (coarseToFineDown m r_off c_off v).cell i j =
      substDownGrid v.cell (r_off + i) (c_off + j) := by
  rw [coarseToFineDown_cell, ite_eq_left hij]

/-- Fine-to-coarse inverse map recovering a downward pattern of size `M` from a downward pattern
of size `m` with local substitution offset `(r_off, c_off)`. -/
def fineToCoarseDown (m r_off c_off M : ℕ) (u : TriPattern .downFull m) :
    TriPattern .downFull M :=
  TriPattern.mkOf .downFull M fun a b ↦
    if b % 2 = 0 then false
    else let k := b / 2
      if r_off ≤ 2 * a ∧ c_off ≤ 4 * k + 3 ∧
          inShape .downFull m (2 * a - r_off) (4 * k + 3 - c_off) then
        u.cell (2 * a - r_off) (4 * k + 3 - c_off)
      else if r_off ≤ 2 * a + 1 ∧ c_off ≤ 4 * k + 1 ∧
          inShape .downFull m (2 * a + 1 - r_off) (4 * k + 1 - c_off) then
        u.cell (2 * a + 1 - r_off) (4 * k + 1 - c_off)
      else if r_off ≤ 2 * a + 1 ∧ c_off ≤ 4 * k + 3 ∧
          inShape .downFull m (2 * a + 1 - r_off) (4 * k + 3 - c_off) then
        u.cell (2 * a + 1 - r_off) (4 * k + 3 - c_off)
      else false

lemma fineToCoarseDown_cell_of_mem {m r_off c_off M : ℕ} (u : TriPattern .downFull m) {a b : ℕ}
    (hab : inShape .downFull M a b) :
    (fineToCoarseDown m r_off c_off M u).cell a b =
      if b % 2 = 0 then false
      else let k := b / 2
        if r_off ≤ 2 * a ∧ c_off ≤ 4 * k + 3 ∧
            inShape .downFull m (2 * a - r_off) (4 * k + 3 - c_off) then
          u.cell (2 * a - r_off) (4 * k + 3 - c_off)
        else if r_off ≤ 2 * a + 1 ∧ c_off ≤ 4 * k + 1 ∧
            inShape .downFull m (2 * a + 1 - r_off) (4 * k + 1 - c_off) then
          u.cell (2 * a + 1 - r_off) (4 * k + 1 - c_off)
        else if r_off ≤ 2 * a + 1 ∧ c_off ≤ 4 * k + 3 ∧
            inShape .downFull m (2 * a + 1 - r_off) (4 * k + 3 - c_off) then
          u.cell (2 * a + 1 - r_off) (4 * k + 3 - c_off)
        else false := by rw [fineToCoarseDown, TriPattern.mkOf_cell_of_mem hab]

private lemma sierpinskiTriangle_down_phase_cell {r c R C i j : ℕ}
    (hrc : (r, c) ∈ phaseIndices) (hR : R % 2 = r % 2)
    (hC : C % 4 = (1 + 2 * r + c) % 4) :
    sierpinskiTriangle (R + i) (C + 2 * i + j) =
      if (c % 4 + j) % 2 = 0 then false
      else if (r % 2 + i) % 2 = 0 ∧ ((c % 4 + j) / 2) % 2 = 0 then false
      else sierpinskiTriangle ((R + i) / 2) (2 * ((C + 2 * i + j) / 4)) := by
  rw [← substUpGrid_sierpinskiTriangle (R + i) (C + 2 * i + j), substUpGrid_def]
  have hrc' : (r = 0 ∧ c = 0) ∨ (r = 1 ∧ c = 0) ∨ (r = 1 ∧ c = 2) ∨ (r = 2 ∧ c = 2) := by
    rw [mem_phaseIndices] at hrc; rcases hrc with h | h | h | h <;> cases h <;> simp
  by_cases hj : j % 2 = 0
  · have hl : (C + 2 * i + j) % 2 = 1 := by
      rcases hrc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hr : (c % 4 + j) % 2 = 0 := by
      rcases hrc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    rw [ite_eq_left hl, ite_eq_left hr]
  · have hl : ¬ ((C + 2 * i + j) % 2 = 1) := by
      rcases hrc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    have hr : ¬ ((c % 4 + j) % 2 = 0) := by
      rcases hrc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    rw [ite_eq_right hl, ite_eq_right hr]
    by_cases hkill : (r % 2 + i) % 2 = 0 ∧ ((c % 4 + j) / 2) % 2 = 0
    · have hk : (R + i) % 2 = 0 ∧ ((C + 2 * i + j) / 2) % 2 = 1 := by
        rcases hrc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      rw [ite_eq_left hk, ite_eq_left hkill]
    · have hk : ¬ ((R + i) % 2 = 0 ∧ ((C + 2 * i + j) / 2) % 2 = 1) := by
        rcases hrc' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      rw [ite_eq_right hk, ite_eq_right hkill,
        show (C + 2 * i + j) / 2 / 2 = (C + 2 * i + j) / 4 by omega]

private lemma two_mul_add_four_le_two_pow_add_four (x : ℕ) : 4 * x + 16 ≤ 2 ^ (x + 4) := by
  induction x with
  | zero => decide
  | succ x ih => rw [show x + 1 + 4 = (x + 4) + 1 by omega, Nat.pow_succ']; omega

private lemma extractPattern_down_eq_coarseToFineDown_of_cell {r c m M R C R' C' : ℕ}
    (hrc : (r, c) ∈ phaseIndices) (hR : R % 2 = r % 2) (hC : C % 4 = (1 + 2 * r + c) % 4)
    (hfwd : ∀ i j, inShape .downFull m i j → j % 2 = 1 →
      ¬ ((r % 2 + i) % 2 = 0 ∧ ((c % 4 + j) / 2) % 2 = 0) →
      inShape .downFull M ((r % 2 + i) / 2) (2 * ((c % 4 + j) / 4) + 1))
    (hcell : ∀ i j, inShape .downFull m i j → j % 2 = 1 →
      ¬ ((r % 2 + i) % 2 = 0 ∧ ((c % 4 + j) / 2) % 2 = 0) →
      sierpinskiTriangle ((R + i) / 2) (2 * ((C + 2 * i + j) / 4)) =
        sierpinskiTriangle (R' + (r % 2 + i) / 2)
          (C' + 2 * ((r % 2 + i) / 2) + (2 * ((c % 4 + j) / 4) + 1))) :
    extractPattern sierpinskiTriangle .downFull R C m =
      coarseToFineDown m (r % 2) (c % 4)
        (extractPattern sierpinskiTriangle .downFull R' C' M) := by
  have hrc_vals : (r = 0 ∧ c = 0) ∨ (r = 1 ∧ c = 0) ∨ (r = 1 ∧ c = 2) ∨ (r = 2 ∧ c = 2) := by
    rw [mem_phaseIndices] at hrc; rcases hrc with h | h | h | h <;> cases h <;> simp
  ext i j; by_cases hij : inShape .downFull m i j
  · rw [extractPattern_cell_downFull hij, coarseToFineDown_cell_of_mem _ hij,
      sierpinskiTriangle_down_phase_cell hrc hR hC, substDownGrid_def]
    by_cases hj : (c % 4 + j) % 2 = 0
    · rw [ite_eq_left hj, ite_eq_left hj]
    · have hj1 : j % 2 = 1 := by
        rcases hrc_vals with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
      rw [ite_eq_right hj, ite_eq_right hj]
      by_cases hkill : (r % 2 + i) % 2 = 0 ∧ ((c % 4 + j) / 2) % 2 = 0
      · rw [ite_eq_left hkill, ite_eq_left hkill]
      · rw [ite_eq_right hkill, ite_eq_right hkill,
          show ((c % 4 + j) / 2) / 2 = (c % 4 + j) / 4 by omega,
          extractPattern_cell_downFull (hfwd i j hij hj1 hkill)]
        exact hcell i j hij hj1 hkill
  · rw [extractPattern_cell_of_not_mem hij,
      (coarseToFineDown _ _ _ _).cell_eq_false_of_not_mem i j hij]

private lemma down_div4_eq {r c C i j : ℕ}
    (hrc : (r = 0 ∧ c = 0) ∨ (r = 1 ∧ c = 0) ∨ (r = 1 ∧ c = 2) ∨ (r = 2 ∧ c = 2))
    (hC : C % 4 = (1 + 2 * r + c) % 4) (hj : j % 2 = 1)
    (hkill : ¬ ((r % 2 + i) % 2 = 0 ∧ ((c % 4 + j) / 2) % 2 = 0)) :
    2 * (C / 4) + (if r % 2 = 1 ∧ c % 4 = 2 then 0 else 2) +
        2 * ((r % 2 + i) / 2) + 2 * ((c % 4 + j) / 4) =
      2 * ((C + 2 * i + j) / 4) := by
  have hdiv : ∀ x : ℕ, ((x / 2) % 2 = 0 ↔ x % 4 < 2) := fun x ↦ by omega
  rw [hdiv] at hkill
  rcases hrc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · simp only [Nat.zero_mod, Nat.one_mod, Nat.mod_self, Nat.zero_add,
        show (2 : ℕ) % 4 = 2 by decide] at hC hkill ⊢
      try rw [ite_eq_left (by decide)]
      try rw [ite_eq_right (by decide)]
      rw [not_and_or] at hkill; rcases hkill with hkill | hkill <;> omega

private lemma down_bij_div4_eq {r c K' C' i j : ℕ}
    (hrc : (r = 0 ∧ c = 0) ∨ (r = 1 ∧ c = 0) ∨ (r = 1 ∧ c = 2) ∨ (r = 2 ∧ c = 2))
    (hC' : C' % 2 = 1) (hj : j % 2 = 1)
    (hkill : ¬ ((r % 2 + i) % 2 = 0 ∧ ((c % 4 + j) / 2) % 2 = 0)) :
    let C := if r % 2 = 1 ∧ c % 4 = 2 then 4 * K' + 2 * C' + 3
      else if r % 2 = 0 ∧ c % 4 = 0 then 4 * K' + 2 * C' - 1 else 4 * K' + 2 * C' + 1
    2 * ((C + 2 * i + j) / 4) =
      2 * K' + (C' + 2 * ((r % 2 + i) / 2) + (2 * ((c % 4 + j) / 4) + 1)) := by
  intro C; have hdiv : ∀ x : ℕ, ((x / 2) % 2 = 0 ↔ x % 4 < 2) := fun x ↦ by omega
  rw [hdiv] at hkill
  rcases hrc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    · dsimp only [C]; simp only [Nat.zero_mod, Nat.one_mod, Nat.mod_self, Nat.zero_add,
        show (2 : ℕ) % 4 = 2 by decide] at hkill ⊢
      repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
      rw [not_and_or] at hkill; rcases hkill with hkill | hkill <;> omega

/-- Equivalence between fine downward extraction at `(R, C)` and `coarseToFineDown` applied to
the `(3 * K, 2 * K)`-shifted coarse extraction at `(R'', C'')` (`K = 2 ^ (R + m + 4)`). -/
theorem extractPattern_eq_coarseToFineDown {r c m M R C : ℕ} (hrc : (r, c) ∈ phaseIndices)
    (hpos : IsValidGridPos .downFull R C m) (hR : R % 2 = r % 2)
    (hC : C % 4 = (1 + 2 * r + c) % 4) (hM : M ≤ m + 1)
    (hfwd : ∀ i j, inShape .downFull m i j → j % 2 = 1 →
      ¬ ((r % 2 + i) % 2 = 0 ∧ ((c % 4 + j) / 2) % 2 = 0) →
      inShape .downFull M ((r % 2 + i) / 2) (2 * ((c % 4 + j) / 4) + 1)) :
    let K := 2 ^ (R + m + 4)
    let R'' := R / 2 + 3 * K
    let C'' := if r % 2 = 1 ∧ c % 4 = 2 then 2 * K + 2 * (C / 4) - 1
      else 2 * K + 2 * (C / 4) + 1
    IsValidGridPos .downFull R'' C'' M ∧
      extractPattern sierpinskiTriangle .downFull R C m =
        coarseToFineDown m (r % 2) (c % 4)
          (extractPattern sierpinskiTriangle .downFull R'' C'' M) := by
  intro K R'' C''
  rw [isValidGridPos_downFull] at hpos; rcases hpos with ⟨hC_odd, hC_le⟩
  have hpow : 4 * (R + m) + 16 ≤ K := two_mul_add_four_le_two_pow_add_four (R + m)
  have hrc_vals : (r = 0 ∧ c = 0) ∨ (r = 1 ∧ c = 0) ∨ (r = 1 ∧ c = 2) ∨ (r = 2 ∧ c = 2) := by
    rw [mem_phaseIndices] at hrc; rcases hrc with h | h | h | h <;> cases h <;> simp
  refine ⟨(isValidGridPos_downFull R'' C'' M).mpr
    ⟨by dsimp [C'']; split_ifs <;> omega, by dsimp [R'', C'']; split_ifs <;> omega⟩,
    extractPattern_down_eq_coarseToFineDown_of_cell hrc hR hC hfwd fun i j hij hj1 hkill ↦ ?_⟩
  rcases (inShape_downFull m i j).mp hij with ⟨hi_m, hj_le⟩
  have hltR : (R + i) / 2 < 2 ^ (R + m + 4) := by change _ < K; omega
  have hltC : 2 * ((C + 2 * i + j) / 4) < 2 ^ (R + m + 4 + 1) := by
    rw [Nat.pow_succ']; change _ < 2 * K; omega
  have ha_eq : R'' + (r % 2 + i) / 2 = 3 * 2 ^ (R + m + 4) + (R + i) / 2 := by
    dsimp [R'', K]
    rcases hrc_vals with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
  have hb_eq : C'' + 2 * ((r % 2 + i) / 2) + (2 * ((c % 4 + j) / 4) + 1) =
      2 * 2 ^ (R + m + 4) + 2 * ((C + 2 * i + j) / 4) := by
    have hd4 := down_div4_eq hrc_vals hC hj1 hkill; dsimp [C'', K]; split_ifs <;> omega
  rw [ha_eq, hb_eq, sierpinskiTriangle_shift_3K_2K hltR hltC]

/-- Left-inverse property of `fineToCoarseDown` on coarse downward patterns with zero even-column
cells. -/
theorem fineToCoarseDown_coarseToFineDown {m r_off c_off M : ℕ} {v : TriPattern .downFull M}
    (heven : ∀ a b, b % 2 = 0 → v.cell a b = false)
    (hbwd : ∀ a k, inShape .downFull M a (2 * k + 1) →
      (r_off ≤ 2 * a ∧ c_off ≤ 4 * k + 3 ∧
        inShape .downFull m (2 * a - r_off) (4 * k + 3 - c_off)) ∨
      (r_off ≤ 2 * a + 1 ∧ c_off ≤ 4 * k + 1 ∧
        inShape .downFull m (2 * a + 1 - r_off) (4 * k + 1 - c_off)) ∨
      (r_off ≤ 2 * a + 1 ∧ c_off ≤ 4 * k + 3 ∧
        inShape .downFull m (2 * a + 1 - r_off) (4 * k + 3 - c_off))) :
    fineToCoarseDown m r_off c_off M (coarseToFineDown m r_off c_off v) = v := by
  ext a b; by_cases hab : inShape .downFull M a b
  · rw [fineToCoarseDown_cell_of_mem _ hab]
    by_cases hb : b % 2 = 0
    · rw [ite_eq_left hb, heven a b hb]
    · have hb1 : b = 2 * (b / 2) + 1 := by omega
      rw [ite_eq_right hb]; dsimp only
      by_cases h1 : r_off ≤ 2 * a ∧ c_off ≤ 4 * (b / 2) + 3 ∧
          inShape .downFull m (2 * a - r_off) (4 * (b / 2) + 3 - c_off)
      · rw [ite_eq_left h1, coarseToFineDown_cell_of_mem _ h1.2.2,
          show r_off + (2 * a - r_off) = 2 * a by omega,
          show c_off + (4 * (b / 2) + 3 - c_off) = 4 * (b / 2) + 3 by omega,
          substDownGrid_even_three_mod_four, ← hb1]
      · rw [ite_eq_right h1]
        by_cases h2 : r_off ≤ 2 * a + 1 ∧ c_off ≤ 4 * (b / 2) + 1 ∧
            inShape .downFull m (2 * a + 1 - r_off) (4 * (b / 2) + 1 - c_off)
        · rw [ite_eq_left h2, coarseToFineDown_cell_of_mem _ h2.2.2,
            show r_off + (2 * a + 1 - r_off) = 2 * a + 1 by omega,
            show c_off + (4 * (b / 2) + 1 - c_off) = 4 * (b / 2) + 1 by omega,
            substDownGrid_odd_one_mod_four, ← hb1]
        · have h3 := ((hbwd a (b / 2) (hb1 ▸ hab)).resolve_left h1).resolve_left h2
          rw [ite_eq_right h2, ite_eq_left h3, coarseToFineDown_cell_of_mem _ h3.2.2,
            show r_off + (2 * a + 1 - r_off) = 2 * a + 1 by omega,
            show c_off + (4 * (b / 2) + 3 - c_off) = 4 * (b / 2) + 3 by omega,
            substDownGrid_odd_three_mod_four, ← hb1]
  · rw [TriPattern.cell_eq_false_of_not_mem _ a b hab, v.cell_eq_false_of_not_mem a b hab]

private lemma patternSet_downFull_even_col_false {M : ℕ} {v : TriPattern .downFull M}
    (hv : v ∈ patternSet .downFull M) {a b : ℕ} (hb : b % 2 = 0) : v.cell a b = false := by
  by_cases hab : inShape .downFull M a b
  · rw [mem_patternSet] at hv; rcases hv with ⟨R, C, hpos, rfl⟩
    rw [isValidGridPos_downFull] at hpos; rw [extractPattern_cell_downFull hab]
    exact sierpinskiTriangle_odd_col (R + a) (C + 2 * a + b) (by omega)
  · exact v.cell_eq_false_of_not_mem a b hab

/-- Unified bijection theorem `coarseToFineDown : patternSet .downFull M ↔ phasePatternSet`. -/
theorem coarseToFineDown_bijOn {r c m M : ℕ} (hrc : (r, c) ∈ phaseIndices) (hM : M ≤ m + 1)
    (hfwd : ∀ i j, inShape .downFull m i j → j % 2 = 1 →
      ¬ ((r % 2 + i) % 2 = 0 ∧ ((c % 4 + j) / 2) % 2 = 0) →
      inShape .downFull M ((r % 2 + i) / 2) (2 * ((c % 4 + j) / 4) + 1))
    (hbwd : ∀ a k, inShape .downFull M a (2 * k + 1) →
      (r % 2 ≤ 2 * a ∧ c % 4 ≤ 4 * k + 3 ∧
        inShape .downFull m (2 * a - r % 2) (4 * k + 3 - c % 4)) ∨
      (r % 2 ≤ 2 * a + 1 ∧ c % 4 ≤ 4 * k + 1 ∧
        inShape .downFull m (2 * a + 1 - r % 2) (4 * k + 1 - c % 4)) ∨
      (r % 2 ≤ 2 * a + 1 ∧ c % 4 ≤ 4 * k + 3 ∧
        inShape .downFull m (2 * a + 1 - r % 2) (4 * k + 3 - c % 4))) :
    Set.BijOn (coarseToFineDown m (r % 2) (c % 4) (M := M))
      (patternSet .downFull M) (phasePatternSet r c .downFull m) := by
  have hrc_vals : (r = 0 ∧ c = 0) ∨ (r = 1 ∧ c = 0) ∨ (r = 1 ∧ c = 2) ∨ (r = 2 ∧ c = 2) := by
    rw [mem_phaseIndices] at hrc; rcases hrc with h | h | h | h <;> cases h <;> simp
  refine ⟨?_, ?_, ?_⟩
  · intro v hv; rw [mem_patternSet] at hv; rcases hv with ⟨R', C', hpos', rfl⟩
    rw [isValidGridPos_downFull] at hpos'; rcases hpos' with ⟨hC'_odd, hC'_le⟩
    let k := R' + M + m + 4; let K' := 2 ^ k
    have hpow : 4 * (R' + M + m) + 16 ≤ K' := two_mul_add_four_le_two_pow_add_four (R' + M + m)
    let R := 2 * (3 * K' + R') + r % 2
    let C := if r % 2 = 1 ∧ c % 4 = 2 then 4 * K' + 2 * C' + 3
      else if r % 2 = 0 ∧ c % 4 = 0 then 4 * K' + 2 * C' - 1 else 4 * K' + 2 * C' + 1
    have hpos : IsValidGridPos .downFull R C m := by
      rw [isValidGridPos_downFull]; refine ⟨?_, ?_⟩ <;> dsimp [R, C] <;> split_ifs <;> omega
    have hR : R % 2 = r % 2 := by dsimp [R]; omega
    have hC : C % 4 = (1 + 2 * r + c) % 4 := by
      dsimp [C]; rcases hrc_vals with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        · repeat (first | rw [ite_eq_left (by decide)] | rw [ite_eq_right (by decide)])
          omega
    rw [mem_phasePatternSet_downFull]
    refine ⟨R, C, hpos, hR, hC,
      (extractPattern_down_eq_coarseToFineDown_of_cell hrc hR hC hfwd fun i j hij hj1 hkill ↦ ?_)
      |>.symm⟩
    rcases (inShape_downFull m i j).mp hij with ⟨hi_m, hj_le⟩
    rcases (inShape_downFull M _ _).mp (hfwd i j hij hj1 hkill) with ⟨ha_M, hb_le⟩
    have hltR : R' + (r % 2 + i) / 2 < 2 ^ k := by change _ < K'; omega
    have hltC : C' + 2 * ((r % 2 + i) / 2) + (2 * ((c % 4 + j) / 4) + 1) < 2 ^ (k + 1) := by
      rw [Nat.pow_succ']; change _ < 2 * K'; omega
    have ha_eq : (R + i) / 2 = 3 * 2 ^ k + (R' + (r % 2 + i) / 2) := by
      dsimp [R, K']
      rcases hrc_vals with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> omega
    rw [ha_eq, down_bij_div4_eq hrc_vals hC'_odd hj1 hkill,
      sierpinskiTriangle_shift_3K_2K hltR hltC]
  · intro v₁ hv₁ v₂ hv₂ huv
    have h := congrArg (fineToCoarseDown m (r % 2) (c % 4) M) huv
    rwa [fineToCoarseDown_coarseToFineDown
        (fun a b hb ↦ patternSet_downFull_even_col_false hv₁ hb) hbwd,
      fineToCoarseDown_coarseToFineDown
        (fun a b hb ↦ patternSet_downFull_even_col_false hv₂ hb) hbwd] at h
  · intro u hu; rw [mem_phasePatternSet_downFull] at hu
    rcases hu with ⟨R, C, hpos, hR, hC, rfl⟩
    obtain ⟨hpos'', heq⟩ := extractPattern_eq_coarseToFineDown hrc hpos hR hC hM hfwd
    exact ⟨_, mem_patternSet.mpr ⟨_, _, hpos'', rfl⟩, heq.symm⟩

private lemma phasePatternSet_ncard_downFull_eq {r c m M : ℕ} (hrc : (r, c) ∈ phaseIndices)
    (hM : M ≤ m + 1)
    (hfwd : ∀ i j, inShape .downFull m i j → j % 2 = 1 →
      ¬ ((r % 2 + i) % 2 = 0 ∧ ((c % 4 + j) / 2) % 2 = 0) →
      inShape .downFull M ((r % 2 + i) / 2) (2 * ((c % 4 + j) / 4) + 1))
    (hbwd : ∀ a k, inShape .downFull M a (2 * k + 1) →
      (r % 2 ≤ 2 * a ∧ c % 4 ≤ 4 * k + 3 ∧
        inShape .downFull m (2 * a - r % 2) (4 * k + 3 - c % 4)) ∨
      (r % 2 ≤ 2 * a + 1 ∧ c % 4 ≤ 4 * k + 1 ∧
        inShape .downFull m (2 * a + 1 - r % 2) (4 * k + 1 - c % 4)) ∨
      (r % 2 ≤ 2 * a + 1 ∧ c % 4 ≤ 4 * k + 3 ∧
        inShape .downFull m (2 * a + 1 - r % 2) (4 * k + 3 - c % 4))) :
    (phasePatternSet r c .downFull m).ncard = countA' M := by
  have hbij := coarseToFineDown_bijOn hrc hM hfwd hbwd; rw [countA'_eq, patternCount_def]
  exact (Set.ncard_congr (fun v _ ↦ coarseToFineDown m (r % 2) (c % 4) v) hbij.mapsTo
    (fun _ _ hv₁ hv₂ huv ↦ hbij.injOn hv₁ hv₂ huv)
    fun u hu ↦ by rcases hbij.surjOn hu with ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩).symm

private lemma down_hbwd_inl {r m M a k : ℕ} (hM : 2 * M ≤ m + 1)
    (hak : inShape .downFull M a (2 * k + 1)) :
    (r % 2 ≤ 2 * a ∧ 0 % 4 ≤ 4 * k + 3 ∧
      inShape .downFull m (2 * a - r % 2) (4 * k + 3 - 0 % 4)) ∨
    (r % 2 ≤ 2 * a + 1 ∧ 0 % 4 ≤ 4 * k + 1 ∧
      inShape .downFull m (2 * a + 1 - r % 2) (4 * k + 1 - 0 % 4)) ∨
    (r % 2 ≤ 2 * a + 1 ∧ 0 % 4 ≤ 4 * k + 3 ∧
      inShape .downFull m (2 * a + 1 - r % 2) (4 * k + 3 - 0 % 4)) := by
  rw [inShape_downFull] at hak
  exact Or.inr (Or.inl ⟨by omega, by omega, (inShape_downFull _ _ _).mpr ⟨by omega, by omega⟩⟩)

private lemma down_hbwd_12 {m M a k : ℕ} (hm : 2 ≤ m) (hM : 2 * M ≤ m + 3)
    (hak : inShape .downFull M a (2 * k + 1)) :
    (1 ≤ 2 * a ∧ 2 ≤ 4 * k + 3 ∧ inShape .downFull m (2 * a - 1) (4 * k + 1)) ∨
    (1 ≤ 2 * a + 1 ∧ 2 ≤ 4 * k + 1 ∧ inShape .downFull m (2 * a) (4 * k - 1)) ∨
    (1 ≤ 2 * a + 1 ∧ 2 ≤ 4 * k + 3 ∧ inShape .downFull m (2 * a) (4 * k + 1)) := by
  rw [inShape_downFull] at hak
  by_cases hk : k = 0
  · by_cases ha : a = 0
    · exact Or.inr (Or.inr
        ⟨by omega, by omega, (inShape_downFull _ _ _).mpr ⟨by omega, by omega⟩⟩)
    · exact Or.inl ⟨by omega, by omega, (inShape_downFull _ _ _).mpr ⟨by omega, by omega⟩⟩
  · exact Or.inr (Or.inl ⟨by omega, by omega, (inShape_downFull _ _ _).mpr ⟨by omega, by omega⟩⟩)

private lemma down_hbwd_22 {m M a k : ℕ} (hM : 2 * M ≤ m + 2)
    (hak : inShape .downFull M a (2 * k + 1)) :
    (0 ≤ 2 * a ∧ 2 ≤ 4 * k + 3 ∧ inShape .downFull m (2 * a) (4 * k + 1)) ∨
    (0 ≤ 2 * a + 1 ∧ 2 ≤ 4 * k + 1 ∧ inShape .downFull m (2 * a + 1) (4 * k - 1)) ∨
    (0 ≤ 2 * a + 1 ∧ 2 ≤ 4 * k + 3 ∧ inShape .downFull m (2 * a + 1) (4 * k + 1)) := by
  rw [inShape_downFull] at hak
  exact Or.inl ⟨by omega, by omega, (inShape_downFull _ _ _).mpr ⟨by omega, by omega⟩⟩

private lemma phase_ncard_downFull_even {n : ℕ} (hn : 2 ≤ n) :
    (phasePatternSet 0 0 .downFull (2 * n)).ncard = countA' n ∧
      (phasePatternSet 1 0 .downFull (2 * n)).ncard = countA' (n + 1) ∧
      (phasePatternSet 1 2 .downFull (2 * n)).ncard = countA' (n + 1) ∧
      (phasePatternSet 2 2 .downFull (2 * n)).ncard = countA' (n + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact phasePatternSet_ncard_downFull_eq (by simp) (by omega)
      (fun i j hij _ _ ↦ by rw [inShape_downFull] at hij ⊢; omega)
      fun a k hak ↦ down_hbwd_inl (by omega) hak
  · exact phasePatternSet_ncard_downFull_eq (by simp) (by omega)
      (fun i j hij _ _ ↦ by rw [inShape_downFull] at hij ⊢; omega) fun a k hak ↦ by
      rw [inShape_downFull] at hak; by_cases ha : a = 0
      · exact Or.inr (Or.inl
          ⟨by omega, by omega, (inShape_downFull _ _ _).mpr ⟨by omega, by omega⟩⟩)
      · exact Or.inl ⟨by omega, by omega, (inShape_downFull _ _ _).mpr ⟨by omega, by omega⟩⟩
  · exact phasePatternSet_ncard_downFull_eq (by simp) (by omega)
      (fun i j hij _ _ ↦ by rw [inShape_downFull] at hij ⊢; omega)
      fun a k hak ↦ down_hbwd_12 (by omega) (by omega) hak
  · exact phasePatternSet_ncard_downFull_eq (by simp) (by omega)
      (fun i j hij _ _ ↦ by rw [inShape_downFull] at hij ⊢; omega)
      fun a k hak ↦ down_hbwd_22 (by omega) hak

private lemma phase_ncard_downFull_odd {n : ℕ} (hn : 1 ≤ n) :
    (phasePatternSet 0 0 .downFull (2 * n + 1)).ncard = countA' (n + 1) ∧
      (phasePatternSet 1 0 .downFull (2 * n + 1)).ncard = countA' (n + 1) ∧
      (phasePatternSet 1 2 .downFull (2 * n + 1)).ncard = countA' (n + 2) ∧
      (phasePatternSet 2 2 .downFull (2 * n + 1)).ncard = countA' (n + 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact phasePatternSet_ncard_downFull_eq (by simp) (by omega)
      (fun i j hij _ _ ↦ by rw [inShape_downFull] at hij ⊢; omega)
      fun a k hak ↦ down_hbwd_inl (by omega) hak
  · exact phasePatternSet_ncard_downFull_eq (by simp) (by omega)
      (fun i j hij _ _ ↦ by rw [inShape_downFull] at hij ⊢; omega)
      fun a k hak ↦ down_hbwd_inl (by omega) hak
  · exact phasePatternSet_ncard_downFull_eq (by simp) (by omega)
      (fun i j hij _ _ ↦ by rw [inShape_downFull] at hij ⊢; omega)
      fun a k hak ↦ down_hbwd_12 (by omega) (by omega) hak
  · exact phasePatternSet_ncard_downFull_eq (by simp) (by omega)
      (fun i j hij _ _ ↦ by rw [inShape_downFull] at hij ⊢; omega)
      fun a k hak ↦ down_hbwd_22 (by omega) hak

/-! ## All Ten Pattern Complexity Recursions -/

private lemma sum_phaseIndices_ncard (α : PatternShape) (m : ℕ) :
    (∑ p ∈ phaseIndices, (phasePatternSet p.1 p.2 α m).ncard) =
      (phasePatternSet 0 0 α m).ncard + (phasePatternSet 1 0 α m).ncard +
        (phasePatternSet 1 2 α m).ncard + (phasePatternSet 2 2 α m).ncard := by
  rw [phaseIndices_def, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton]; dsimp only; omega

private lemma rec_phase_aux {α : PatternShape} {m a b c d : ℕ} (hm : 3 ≤ m)
    (h00 : (phasePatternSet 0 0 α m).ncard = a) (h10 : (phasePatternSet 1 0 α m).ncard = b)
    (h12 : (phasePatternSet 1 2 α m).ncard = c) (h22 : (phasePatternSet 2 2 α m).ncard = d) :
    patternCount α m + 6 = a + b + c + d := by
  rw [additivity_patternCount (Or.inl hm), sum_phaseIndices_ncard, h00, h10, h12, h22]

private lemma rec_upward_even_aux {α : PatternShape} (hup : α.isUpward = true) {n : ℕ}
    (hn : 2 ≤ n) : patternCount α (2 * n) + 6 = countA n +
      patternCountCut (shapeHasTopCut α) (shapeHasBotCut α) true (n + 1) +
      patternCountCut (shapeHasTopCut α) true (shapeHasBotCut α) (n + 1) +
      patternCountCut true (shapeHasBotCut α) (shapeHasBotCut α) (n + 1) := by
  obtain ⟨h00, h10, h12, h22⟩ := phase_ncard_upward_even hup hn
  exact rec_phase_aux (by omega) h00 h10 h12 h22

private lemma rec_upward_odd_aux {α : PatternShape} (hup : α.isUpward = true) {n : ℕ}
    (hn : 1 ≤ n) : patternCount α (2 * n + 1) + 6 =
      patternCountCut false (shapeHasBotCut α) (shapeHasBotCut α) (n + 1) +
      patternCountCut (shapeHasTopCut α) false (shapeHasBotCut α) (n + 1) +
      patternCountCut (shapeHasTopCut α) (shapeHasBotCut α) false (n + 1) +
      countD (n + 2) := by
  obtain ⟨h00, h10, h12, h22⟩ := phase_ncard_upward_odd hup hn
  exact rec_phase_aux (by omega) h00 h10 h12 h22

private lemma nat_add_six_to_int {a b c d e : ℕ} (h : a + 6 = b + c + d + e) :
    (a : ℤ) = -6 + (b : ℤ) + (c : ℤ) + (d : ℤ) + (e : ℤ) := by
  have hz := congrArg (Nat.cast (R := ℤ)) h; simp only [Nat.cast_add] at hz; omega

/-- Even recursion for uncut upward pattern complexity (`2 ≤ n`). -/
theorem rec_A_even {n : ℕ} (hn : 2 ≤ n) :
    countA (2 * n) + 6 = countA n + countB (n + 1) + countB (n + 1) + countB (n + 1) := by
  rw [countA_eq]; simpa [shapeHasTopCut, shapeHasBotCut] using
    rec_upward_even_aux PatternShape.isUpward_upFull hn

/-- Integer form of the even recursion for uncut upward pattern complexity (`2 ≤ n`). -/
theorem rec_A_even_int {n : ℕ} (hn : 2 ≤ n) :
    (countA (2 * n) : ℤ) = -6 + (countA n : ℤ) + (countB (n + 1) : ℤ) +
      (countB (n + 1) : ℤ) + (countB (n + 1) : ℤ) := nat_add_six_to_int (rec_A_even hn)

/-- Odd recursion for uncut upward pattern complexity (`1 ≤ n`). -/
theorem rec_A_odd {n : ℕ} (hn : 1 ≤ n) :
    countA (2 * n + 1) + 6 =
      countA (n + 1) + countA (n + 1) + countA (n + 1) + countD (n + 2) := by
  rw [countA_eq]; simpa [shapeHasTopCut, shapeHasBotCut] using
    rec_upward_odd_aux PatternShape.isUpward_upFull hn

/-- Integer form of the odd recursion for uncut upward pattern complexity (`1 ≤ n`). -/
theorem rec_A_odd_int {n : ℕ} (hn : 1 ≤ n) :
    (countA (2 * n + 1) : ℤ) = -6 + (countA (n + 1) : ℤ) + (countA (n + 1) : ℤ) +
      (countA (n + 1) : ℤ) + (countD (n + 2) : ℤ) := nat_add_six_to_int (rec_A_odd hn)

/-- Even recursion for top-cut upward pattern complexity (`2 ≤ n`). -/
theorem rec_B_even {n : ℕ} (hn : 2 ≤ n) :
    countB (2 * n) + 6 = countA n + countC (n + 1) + countC (n + 1) + countB (n + 1) := by
  rw [countB_eq]; simpa [shapeHasTopCut, shapeHasBotCut] using
    rec_upward_even_aux PatternShape.isUpward_upTop hn

/-- Integer form of the even recursion for top-cut upward pattern complexity (`2 ≤ n`). -/
theorem rec_B_even_int {n : ℕ} (hn : 2 ≤ n) :
    (countB (2 * n) : ℤ) = -6 + (countA n : ℤ) + (countC (n + 1) : ℤ) +
      (countC (n + 1) : ℤ) + (countB (n + 1) : ℤ) := nat_add_six_to_int (rec_B_even hn)

/-- Odd recursion for top-cut upward pattern complexity (`1 ≤ n`). -/
theorem rec_B_odd {n : ℕ} (hn : 1 ≤ n) :
    countB (2 * n + 1) + 6 =
      countA (n + 1) + countB (n + 1) + countB (n + 1) + countD (n + 2) := by
  rw [countB_eq]; simpa [shapeHasTopCut, shapeHasBotCut] using
    rec_upward_odd_aux PatternShape.isUpward_upTop hn

/-- Integer form of the odd recursion for top-cut upward pattern complexity (`1 ≤ n`). -/
theorem rec_B_odd_int {n : ℕ} (hn : 1 ≤ n) :
    (countB (2 * n + 1) : ℤ) = -6 + (countA (n + 1) : ℤ) + (countB (n + 1) : ℤ) +
      (countB (n + 1) : ℤ) + (countD (n + 2) : ℤ) := nat_add_six_to_int (rec_B_odd hn)

/-- Even recursion for lower-cut upward pattern complexity (`2 ≤ n`). -/
theorem rec_C_even {n : ℕ} (hn : 2 ≤ n) :
    countC (2 * n) + 6 = countA n + countC (n + 1) + countC (n + 1) + countD (n + 1) := by
  rw [countC_eq]; simpa [shapeHasTopCut, shapeHasBotCut] using
    rec_upward_even_aux PatternShape.isUpward_upLower hn

/-- Integer form of the even recursion for lower-cut upward pattern complexity (`2 ≤ n`). -/
theorem rec_C_even_int {n : ℕ} (hn : 2 ≤ n) :
    (countC (2 * n) : ℤ) = -6 + (countA n : ℤ) + (countC (n + 1) : ℤ) +
      (countC (n + 1) : ℤ) + (countD (n + 1) : ℤ) := nat_add_six_to_int (rec_C_even hn)

/-- Odd recursion for lower-cut upward pattern complexity (`1 ≤ n`). -/
theorem rec_C_odd {n : ℕ} (hn : 1 ≤ n) :
    countC (2 * n + 1) + 6 =
      countC (n + 1) + countB (n + 1) + countB (n + 1) + countD (n + 2) := by
  rw [countC_eq]; simpa [shapeHasTopCut, shapeHasBotCut] using
    rec_upward_odd_aux PatternShape.isUpward_upLower hn

/-- Integer form of the odd recursion for lower-cut upward pattern complexity (`1 ≤ n`). -/
theorem rec_C_odd_int {n : ℕ} (hn : 1 ≤ n) :
    (countC (2 * n + 1) : ℤ) = -6 + (countC (n + 1) : ℤ) + (countB (n + 1) : ℤ) +
      (countB (n + 1) : ℤ) + (countD (n + 2) : ℤ) := nat_add_six_to_int (rec_C_odd hn)

/-- Even recursion for all-corner-cut upward pattern complexity (`2 ≤ n`). -/
theorem rec_D_even {n : ℕ} (hn : 2 ≤ n) :
    countD (2 * n) + 6 = countA n + countD (n + 1) + countD (n + 1) + countD (n + 1) := by
  rw [countD_eq]; simpa [shapeHasTopCut, shapeHasBotCut] using
    rec_upward_even_aux PatternShape.isUpward_upAll hn

/-- Integer form of the even recursion for all-corner-cut upward pattern complexity (`2 ≤ n`). -/
theorem rec_D_even_int {n : ℕ} (hn : 2 ≤ n) :
    (countD (2 * n) : ℤ) = -6 + (countA n : ℤ) + (countD (n + 1) : ℤ) +
      (countD (n + 1) : ℤ) + (countD (n + 1) : ℤ) := nat_add_six_to_int (rec_D_even hn)

/-- Odd recursion for all-corner-cut upward pattern complexity (`1 ≤ n`). -/
theorem rec_D_odd {n : ℕ} (hn : 1 ≤ n) :
    countD (2 * n + 1) + 6 =
      countC (n + 1) + countC (n + 1) + countC (n + 1) + countD (n + 2) := by
  rw [countD_eq]; simpa [shapeHasTopCut, shapeHasBotCut] using
    rec_upward_odd_aux PatternShape.isUpward_upAll hn

/-- Integer form of the odd recursion for all-corner-cut upward pattern complexity (`1 ≤ n`). -/
theorem rec_D_odd_int {n : ℕ} (hn : 1 ≤ n) :
    (countD (2 * n + 1) : ℤ) = -6 + (countC (n + 1) : ℤ) + (countC (n + 1) : ℤ) +
      (countC (n + 1) : ℤ) + (countD (n + 2) : ℤ) := nat_add_six_to_int (rec_D_odd hn)

/-- Even recursion for uncut downward pattern complexity (`2 ≤ n`). -/
theorem rec_A'_even {n : ℕ} (hn : 2 ≤ n) :
    countA' (2 * n) + 6 = countA' n + countA' (n + 1) + countA' (n + 1) + countA' (n + 1) := by
  obtain ⟨h00, h10, h12, h22⟩ := phase_ncard_downFull_even hn
  rw [countA'_eq]; exact rec_phase_aux (by omega) h00 h10 h12 h22

/-- Integer form of the even recursion for uncut downward pattern complexity (`2 ≤ n`). -/
theorem rec_A'_even_int {n : ℕ} (hn : 2 ≤ n) :
    (countA' (2 * n) : ℤ) = -6 + (countA' n : ℤ) + (countA' (n + 1) : ℤ) +
      (countA' (n + 1) : ℤ) + (countA' (n + 1) : ℤ) := nat_add_six_to_int (rec_A'_even hn)

/-- Odd recursion for uncut downward pattern complexity (`1 ≤ n`). -/
theorem rec_A'_odd {n : ℕ} (hn : 1 ≤ n) :
    countA' (2 * n + 1) + 6 =
      countA' (n + 1) + countA' (n + 1) + countA' (n + 2) + countA' (n + 1) := by
  obtain ⟨h00, h10, h12, h22⟩ := phase_ncard_downFull_odd hn
  rw [countA'_eq]; exact rec_phase_aux (by omega) h00 h10 h12 h22

/-- Integer form of the odd recursion for uncut downward pattern complexity (`1 ≤ n`). -/
theorem rec_A'_odd_int {n : ℕ} (hn : 1 ≤ n) :
    (countA' (2 * n + 1) : ℤ) = -6 + (countA' (n + 1) : ℤ) + (countA' (n + 1) : ℤ) +
      (countA' (n + 2) : ℤ) + (countA' (n + 1) : ℤ) := nat_add_six_to_int (rec_A'_odd hn)

end Papers.arxiv_2510_06493

end

