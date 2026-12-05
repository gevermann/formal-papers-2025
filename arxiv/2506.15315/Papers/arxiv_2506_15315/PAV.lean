module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anne Gagneux, Mathurin Massias, and Emmanuel
   Soubies, "Proximal Operators of Sorted Nonconvex Penalties", arXiv:2506.15315 (v1),
   https://arxiv.org/abs/2506.15315v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Fin

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Pool Adjacent Violators (PAV) Algorithm and Block-Splitting Invariants

This file formalizes contiguous index blocks on `Fin p`, maximal constant blocks of real vectors,
abstract block-pooling axioms, the Pool Adjacent Violators (PAV) algorithm for antitone
nonnegative problems, the split-monotonicity invariant on every maximal block of the PAV output,
and block-average / block-partition summation utilities.

## Main declarations

- `Papers.arxiv_2506_15315.Block`: contiguous index block `[lo, hi]` in `Fin p`, with
  `Block.mem`, `Block.finset`, `Block.singleton`, `Block.merge`, `Block.leftSplit`, and
  `Block.rightSplit`.
- `Papers.arxiv_2506_15315.IsMaximalBlock` and `Papers.arxiv_2506_15315.maximalBlockOf`:
  maximal constant blocks of a vector `u : Fin p → ℝ`, existence and uniqueness for every index,
  and strict boundary inequalities for antitone vectors.
- `Papers.arxiv_2506_15315.HasPAVSplitInv` and
  `Papers.arxiv_2506_15315.IsPoolBracketRule`: the split-monotonicity invariant and abstract
  pooling axioms, together with `hasPAVSplitInv_merge`.
- `Papers.arxiv_2506_15315.pavInsert`, `Papers.arxiv_2506_15315.pavStackAux`,
  `Papers.arxiv_2506_15315.pavBlocks`, and `Papers.arxiv_2506_15315.pavAlgo`:
  stack-based implementation of the PAV algorithm with nonnegative projection.
- `Papers.arxiv_2506_15315.pavBlocks_cover`,
  `Papers.arxiv_2506_15315.pavBlocks_strictAnti`,
  `Papers.arxiv_2506_15315.pavBlocks_hasPAVSplitInv`,
  `Papers.arxiv_2506_15315.pavAlgo_antitone`,
  `Papers.arxiv_2506_15315.pavAlgo_nonneg`,
  `Papers.arxiv_2506_15315.pavAlgo_eq_chi_of_nonneg`,
  `Papers.arxiv_2506_15315.pavBlocks_eq_maximalBlocks`,
  `Papers.arxiv_2506_15315.pavAlgo_maximal_block_split_bounds`,
  `Papers.arxiv_2506_15315.pavAlgo_last_block_mem`, and
  `Papers.arxiv_2506_15315.pavAlgo_eq_chi_on_last_block`.
- `Papers.arxiv_2506_15315.blockAvg`, `Papers.arxiv_2506_15315.pavBlocks_sum_eq`, and
  `Papers.arxiv_2506_15315.maximalBlocks_sum_eq`.

## Source correspondence

- `algo:pava_weak_nonneg` (`TSP_clean.tex`, Appendix):
  formalized by `pavInsert`, `pavStackAux`, `pavBlocks`, and `pavAlgo`.
- `lemma:pav_blocks` (`TSP_clean.tex`, Appendix):
  formalized abstractly by `hasPAVSplitInv_merge`, `pavBlocks_hasPAVSplitInv`, and
  `pavAlgo_maximal_block_split_bounds`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2506_15315

/-! ### Contiguous Index Blocks on `Fin p` -/

/-- A nonempty contiguous block of indices `[lo, hi]` inside `Fin p`. -/
@[ext]
structure Block (p : ℕ) where
  /-- Lower endpoint of the block (inclusive). -/
  lo : ℕ
  /-- Upper endpoint of the block (inclusive). -/
  hi : ℕ
  /-- The lower endpoint does not exceed the upper endpoint. -/
  lo_le_hi : lo ≤ hi
  /-- The upper endpoint lies strictly below `p`. -/
  hi_lt : hi < p
  deriving DecidableEq

namespace Block

variable {p : ℕ}

/-- Membership of an index `i : Fin p` in a contiguous block `B`. -/
def mem (B : Block p) (i : Fin p) : Prop :=
  B.lo ≤ i.val ∧ i.val ≤ B.hi

/-- Membership instance for `Fin p` in `Block p`. -/
instance : Membership (Fin p) (Block p) :=
  ⟨fun B i ↦ B.mem i⟩

@[simp] lemma mem_def (B : Block p) (i : Fin p) : i ∈ B ↔ B.lo ≤ i.val ∧ i.val ≤ B.hi := Iff.rfl

/-- The lower endpoint of a block as an element of `Fin p`. -/
def loFin (B : Block p) : Fin p := ⟨B.lo, lt_of_le_of_lt B.lo_le_hi B.hi_lt⟩

/-- The upper endpoint of a block as an element of `Fin p`. -/
def hiFin (B : Block p) : Fin p := ⟨B.hi, B.hi_lt⟩

@[simp] lemma loFin_val (B : Block p) : B.loFin.val = B.lo := rfl
@[simp] lemma hiFin_val (B : Block p) : B.hiFin.val = B.hi := rfl

/-- The `Finset (Fin p)` of all indices belonging to the block `B`. -/
def finset (B : Block p) : Finset (Fin p) :=
  Finset.univ.filter fun i ↦ B.lo ≤ i.val ∧ i.val ≤ B.hi

@[simp]
lemma mem_finset_iff (B : Block p) (i : Fin p) :
    i ∈ B.finset ↔ B.lo ≤ i.val ∧ i.val ≤ B.hi := by
  simp [finset]

/-- Membership in a block's `Finset` coincides with block membership. -/
lemma mem_finset_iff_mem (B : Block p) (i : Fin p) : i ∈ B.finset ↔ i ∈ B :=
  B.mem_finset_iff i

/-- The lower endpoint of a block lies in its `Finset`. -/
lemma loFin_mem_finset (B : Block p) : B.loFin ∈ B.finset := by simp [loFin, B.lo_le_hi]

/-- The upper endpoint of a block lies in its `Finset`. -/
lemma hiFin_mem_finset (B : Block p) : B.hiFin ∈ B.finset := by simp [hiFin, B.lo_le_hi]

/-- Every block contains at least its lower endpoint, so its `Finset` is nonempty. -/
lemma finset_nonempty (B : Block p) : B.finset.Nonempty := ⟨B.loFin, B.loFin_mem_finset⟩

/-- The cardinality of a block `[lo, hi]` equals `hi - lo + 1`. -/
lemma card_finset (B : Block p) : B.finset.card = B.hi - B.lo + 1 := by
  have hbij : B.finset.card = (Finset.range (B.hi - B.lo + 1)).card := by
    refine Finset.card_bij (fun i _ ↦ i.val - B.lo) ?_ ?_ ?_
    · intro i hi; simp only [mem_finset_iff] at hi; rw [Finset.mem_range]; omega
    · intro i₁ hi₁ i₂ hi₂ h; simp only [mem_finset_iff] at hi₁ hi₂; exact Fin.ext (by omega)
    · intro k hk
      rw [Finset.mem_range] at hk
      have hlt : B.lo + k < p := by have := B.lo_le_hi; have := B.hi_lt; omega
      refine ⟨⟨B.lo + k, hlt⟩, ?_, by dsimp; omega⟩
      rw [mem_finset_iff]; dsimp; have := B.lo_le_hi; omega
  rw [hbij, Finset.card_range]

/-- Every block has positive cardinality. -/
lemma card_pos (B : Block p) : 0 < B.finset.card := by rw [B.card_finset]; omega

/-- The singleton block `{i}` for `i : Fin p`. -/
def singleton (i : Fin p) : Block p := ⟨i.val, i.val, le_rfl, i.isLt⟩

@[simp] lemma singleton_lo (i : Fin p) : (singleton i).lo = i.val := rfl
@[simp] lemma singleton_hi (i : Fin p) : (singleton i).hi = i.val := rfl

@[simp]
lemma finset_singleton (i : Fin p) : (singleton i).finset = {i} := by
  ext j
  simp only [mem_finset_iff, singleton_lo, singleton_hi, Finset.mem_singleton]
  exact ⟨fun ⟨h1, h2⟩ ↦ Fin.ext (le_antisymm h2 h1), by rintro rfl; exact ⟨le_rfl, le_rfl⟩⟩

/-- Merge two adjacent blocks `B₁` and `B₂` satisfying `B₁.hi + 1 = B₂.lo`. -/
def merge (B₁ B₂ : Block p) (h : B₁.hi + 1 = B₂.lo) : Block p :=
  ⟨B₁.lo, B₂.hi, by have := B₁.lo_le_hi; have := B₂.lo_le_hi; omega, B₂.hi_lt⟩

@[simp] lemma merge_lo (B₁ B₂ : Block p) (h : B₁.hi + 1 = B₂.lo) : (B₁.merge B₂ h).lo = B₁.lo := rfl
@[simp] lemma merge_hi (B₁ B₂ : Block p) (h : B₁.hi + 1 = B₂.lo) : (B₁.merge B₂ h).hi = B₂.hi := rfl

/-- The `Finset` of a merged block is the union of the constituent `Finset`s. -/
lemma finset_merge (B₁ B₂ : Block p) (h : B₁.hi + 1 = B₂.lo) :
    (B₁.merge B₂ h).finset = B₁.finset ∪ B₂.finset := by
  ext i; simp only [mem_finset_iff, merge_lo, merge_hi, Finset.mem_union]
  have := B₁.lo_le_hi; have := B₂.lo_le_hi; omega

/-- Two adjacent blocks have disjoint index sets. -/
lemma disjoint_finset_of_adj (B₁ B₂ : Block p) (h : B₁.hi + 1 = B₂.lo) :
    Disjoint B₁.finset B₂.finset := by
  rw [Finset.disjoint_left]; intro i hi₁ hi₂; simp only [mem_finset_iff] at hi₁ hi₂; omega

/-- The cardinality of a merged block is the sum of the cardinalities of its parts. -/
lemma card_merge (B₁ B₂ : Block p) (h : B₁.hi + 1 = B₂.lo) :
    (B₁.merge B₂ h).finset.card = B₁.finset.card + B₂.finset.card := by
  rw [finset_merge, Finset.card_union_of_disjoint (disjoint_finset_of_adj B₁ B₂ h)]

/-- Left sub-block `[B.lo, j]` obtained by splitting `B` at `j` with `B.lo ≤ j < B.hi`. -/
def leftSplit (B : Block p) (j : ℕ) (hq : B.lo ≤ j) (hj : j < B.hi) : Block p :=
  ⟨B.lo, j, hq, lt_trans hj B.hi_lt⟩

/-- Right sub-block `[j + 1, B.hi]` obtained by splitting `B` at `j` with `B.lo ≤ j < B.hi`. -/
def rightSplit (B : Block p) (j : ℕ) (_hq : B.lo ≤ j) (hj : j < B.hi) : Block p :=
  ⟨j + 1, B.hi, hj, B.hi_lt⟩

@[simp] lemma leftSplit_lo (B : Block p) (j : ℕ) (hq : B.lo ≤ j) (hj : j < B.hi) :
    (B.leftSplit j hq hj).lo = B.lo := rfl

@[simp] lemma leftSplit_hi (B : Block p) (j : ℕ) (hq : B.lo ≤ j) (hj : j < B.hi) :
    (B.leftSplit j hq hj).hi = j := rfl

@[simp] lemma rightSplit_lo (B : Block p) (j : ℕ) (hq : B.lo ≤ j) (hj : j < B.hi) :
    (B.rightSplit j hq hj).lo = j + 1 := rfl

@[simp] lemma rightSplit_hi (B : Block p) (j : ℕ) (hq : B.lo ≤ j) (hj : j < B.hi) :
    (B.rightSplit j hq hj).hi = B.hi := rfl

/-- Merging the left and right splits of `B` recovers `B`. -/
@[simp]
lemma merge_leftSplit_rightSplit (B : Block p) (j : ℕ) (hq : B.lo ≤ j) (hj : j < B.hi) :
    (B.leftSplit j hq hj).merge (B.rightSplit j hq hj) rfl = B := by
  ext <;> rfl

end Block

/-! ### Maximal Constant Blocks of a Vector -/

/-- A contiguous block `B` is a maximal constant block of `u : Fin p → ℝ` if `u` is constant
on `B` and takes different values at the immediately preceding and succeeding indices (whenever
they lie inside `Fin p`). -/
def IsMaximalBlock {p : ℕ} (u : Fin p → ℝ) (B : Block p) : Prop :=
  (∀ i : Fin p, i ∈ B.finset → u i = u ⟨B.lo, lt_of_le_of_lt B.lo_le_hi B.hi_lt⟩) ∧
  (∀ _h : 0 < B.lo,
    u ⟨B.lo - 1, lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt B.lo_le_hi B.hi_lt)⟩ ≠
      u ⟨B.lo, lt_of_le_of_lt B.lo_le_hi B.hi_lt⟩) ∧
  (∀ h : B.hi + 1 < p, u ⟨B.hi + 1, h⟩ ≠ u ⟨B.lo, lt_of_le_of_lt B.lo_le_hi B.hi_lt⟩)

section MaximalBlocks

variable {p : ℕ}

/-- Every index `i : Fin p` belongs to some maximal constant block of `u`. -/
theorem exists_isMaximalBlock (u : Fin p → ℝ) (i : Fin p) :
    ∃ B : Block p, IsMaximalBlock u B ∧ i ∈ B.finset := by
  classical
  let S_lo : Finset (Fin p) := Finset.univ.filter fun k : Fin p ↦
    k.val ≤ i.val ∧ ∀ j : Fin p, k.val ≤ j.val → j.val ≤ i.val → u j = u i
  have hS_lo : S_lo.Nonempty := ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, le_rfl, fun j h1 h2 ↦ congrArg u (Fin.ext (le_antisymm h2 h1))⟩⟩
  let m_lo : Fin p := S_lo.min' hS_lo
  have hm_lo : m_lo ∈ S_lo := Finset.min'_mem S_lo hS_lo
  simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and] at hm_lo
  let S_hi : Finset (Fin p) := Finset.univ.filter fun k : Fin p ↦
    i.val ≤ k.val ∧ ∀ j : Fin p, i.val ≤ j.val → j.val ≤ k.val → u j = u i
  have hS_hi : S_hi.Nonempty := ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, le_rfl, fun j h1 h2 ↦ congrArg u (Fin.ext (le_antisymm h2 h1))⟩⟩
  let m_hi : Fin p := S_hi.max' hS_hi
  have hm_hi : m_hi ∈ S_hi := Finset.max'_mem S_hi hS_hi
  simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and] at hm_hi
  let B : Block p := ⟨m_lo.val, m_hi.val, le_trans hm_lo.1 hm_hi.1, m_hi.isLt⟩
  have hu_lo : u ⟨B.lo, lt_of_le_of_lt B.lo_le_hi B.hi_lt⟩ = u i := hm_lo.2 _ le_rfl hm_lo.1
  refine ⟨B, ⟨?_, ?_, ?_⟩, (Block.mem_finset_iff B i).mpr ⟨hm_lo.1, hm_hi.1⟩⟩
  · intro j hj
    rw [Block.mem_finset_iff] at hj; rw [hu_lo]
    by_cases hji : j.val ≤ i.val
    · exact hm_lo.2 j hj.1 hji
    · exact hm_hi.2 j (by omega) hj.2
  · intro hpos heq
    rw [hu_lo] at heq
    have hm_lo_pos : 0 < m_lo.val := hpos
    let m' : Fin p := ⟨m_lo.val - 1, by omega⟩
    have hm'_mem : m' ∈ S_lo := by
      simp only [S_lo, Finset.mem_filter, Finset.mem_univ, true_and, m']
      refine ⟨by omega, fun j hj1 hj2 ↦ ?_⟩
      by_cases hjm : j.val = m_lo.val - 1
      · rw [show j = ⟨B.lo - 1, lt_of_le_of_lt (Nat.sub_le _ _)
            (lt_of_le_of_lt B.lo_le_hi B.hi_lt)⟩ from Fin.ext hjm]; exact heq
      · exact hm_lo.2 j (by omega) hj2
    have hle : m_lo.val ≤ m'.val := Finset.min'_le S_lo m' hm'_mem
    dsimp [m'] at hle; omega
  · intro hlt heq
    rw [hu_lo] at heq
    let m' : Fin p := ⟨m_hi.val + 1, hlt⟩
    have hm'_mem : m' ∈ S_hi := by
      simp only [S_hi, Finset.mem_filter, Finset.mem_univ, true_and, m']
      refine ⟨by omega, fun j hj1 hj2 ↦ ?_⟩
      by_cases hjm : j.val = m_hi.val + 1
      · rw [show j = ⟨B.hi + 1, hlt⟩ from Fin.ext hjm]; exact heq
      · exact hm_hi.2 j hj1 (by omega)
    have hle : m'.val ≤ m_hi.val := Finset.le_max' S_hi m' hm'_mem
    dsimp [m'] at hle; omega

/-- The unique maximal constant block of `u : Fin p → ℝ` containing index `i`. -/
noncomputable def maximalBlockOf (u : Fin p → ℝ) (i : Fin p) : Block p :=
  (exists_isMaximalBlock u i).choose

/-- `maximalBlockOf u i` is a maximal constant block of `u`. -/
lemma isMaximalBlock_maximalBlockOf (u : Fin p → ℝ) (i : Fin p) :
    IsMaximalBlock u (maximalBlockOf u i) :=
  (exists_isMaximalBlock u i).choose_spec.1

/-- Index `i` belongs to `maximalBlockOf u i`. -/
lemma mem_maximalBlockOf (u : Fin p → ℝ) (i : Fin p) : i ∈ (maximalBlockOf u i).finset :=
  (exists_isMaximalBlock u i).choose_spec.2

/-- Two maximal constant blocks of `u` that share an index must be equal. -/
lemma isMaximalBlock_unique {u : Fin p → ℝ} {B₁ B₂ : Block p} {i : Fin p}
    (hB₁ : IsMaximalBlock u B₁) (hB₂ : IsMaximalBlock u B₂)
    (hi₁ : i ∈ B₁.finset) (hi₂ : i ∈ B₂.finset) : B₁ = B₂ := by
  have hval : u ⟨B₁.lo, lt_of_le_of_lt B₁.lo_le_hi B₁.hi_lt⟩ =
      u ⟨B₂.lo, lt_of_le_of_lt B₂.lo_le_hi B₂.hi_lt⟩ := by
    rw [← hB₁.1 i hi₁, hB₂.1 i hi₂]
  rw [Block.mem_finset_iff] at hi₁ hi₂
  ext
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmem : (⟨B₂.lo - 1, by omega⟩ : Fin p) ∈ B₁.finset := by
        rw [Block.mem_finset_iff]; dsimp; omega
      exact hB₂.2.1 (by omega) (hval ▸ hB₁.1 _ hmem)
    · have hmem : (⟨B₁.lo - 1, by omega⟩ : Fin p) ∈ B₂.finset := by
        rw [Block.mem_finset_iff]; dsimp; omega
      exact hB₁.2.1 (by omega) (hval.symm ▸ hB₂.1 _ hmem)
  · by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hbd : B₁.hi + 1 < p := lt_of_le_of_lt hlt B₂.hi_lt
      have hmem : (⟨B₁.hi + 1, hbd⟩ : Fin p) ∈ B₂.finset := by
        rw [Block.mem_finset_iff]; dsimp; omega
      exact hB₁.2.2 hbd (hval.symm ▸ hB₂.1 _ hmem)
    · have hbd : B₂.hi + 1 < p := lt_of_le_of_lt hgt B₁.hi_lt
      have hmem : (⟨B₂.hi + 1, hbd⟩ : Fin p) ∈ B₁.finset := by
        rw [Block.mem_finset_iff]; dsimp; omega
      exact hB₂.2.2 hbd (hval ▸ hB₁.1 _ hmem)

/-- Every index `i : Fin p` belongs to a unique maximal constant block of `u`. -/
theorem existsUnique_isMaximalBlock (u : Fin p → ℝ) (i : Fin p) :
    ∃! B : Block p, IsMaximalBlock u B ∧ i ∈ B.finset :=
  ⟨maximalBlockOf u i, ⟨isMaximalBlock_maximalBlockOf u i, mem_maximalBlockOf u i⟩,
    fun _ ⟨hB, hi⟩ ↦ isMaximalBlock_unique hB (isMaximalBlock_maximalBlockOf u i) hi
      (mem_maximalBlockOf u i)⟩

/-- If `u` is antitone and `B` is a maximal constant block of `u`, then the entry immediately
before `B` is strictly larger than the block value. -/
theorem isMaximalBlock_antitone_prev_gt {u : Fin p → ℝ} (hu : Antitone u) {B : Block p}
    (hB : IsMaximalBlock u B) (h : 0 < B.lo) :
    u ⟨B.lo, lt_of_le_of_lt B.lo_le_hi B.hi_lt⟩ <
      u ⟨B.lo - 1, lt_of_le_of_lt (Nat.sub_le _ _) (lt_of_le_of_lt B.lo_le_hi B.hi_lt)⟩ :=
  lt_of_le_of_ne (hu (by change B.lo - 1 ≤ B.lo; omega)) (Ne.symm (hB.2.1 h))

/-- If `u` is antitone and `B` is a maximal constant block of `u`, then the entry immediately
after `B` is strictly smaller than the block value. -/
theorem isMaximalBlock_antitone_next_lt {u : Fin p → ℝ} (hu : Antitone u) {B : Block p}
    (hB : IsMaximalBlock u B) (h : B.hi + 1 < p) :
    u ⟨B.hi + 1, h⟩ < u ⟨B.lo, lt_of_le_of_lt B.lo_le_hi B.hi_lt⟩ :=
  lt_of_le_of_ne (hu (by change B.lo ≤ B.hi + 1; have := B.lo_le_hi; omega)) (hB.2.2 h)

end MaximalBlocks

/-! ### Abstract Block-Pooling Axioms and Split-Invariance -/

/-- The PAV split-monotonicity invariant on a block `B`: for every split of `B` into a left
sub-block `[B.lo, j]` and right sub-block `[j + 1, B.hi]`, the pooled value on `B` is bracketed
between the left and right sub-block pooled values. -/
def HasPAVSplitInv {p : ℕ} (χ : Block p → ℝ) (B : Block p) : Prop :=
  ∀ j (hq : B.lo ≤ j) (hj : j < B.hi),
    χ (B.leftSplit j hq hj) ≤ χ B ∧ χ B ≤ χ (B.rightSplit j hq hj)

/-- Abstract pooling-rule properties satisfied by block minimizers of separable objectives. -/
structure IsPoolBracketRule {p : ℕ} (χ : Block p → ℝ) : Prop where
  /-- Merging two adjacent blocks in nondecreasing order brackets the merged value. -/
  merge_bracket : ∀ B₁ B₂ (h : B₁.hi + 1 = B₂.lo),
    χ B₁ ≤ χ B₂ → χ B₁ ≤ χ (B₁.merge B₂ h) ∧ χ (B₁.merge B₂ h) ≤ χ B₂
  /-- The pooled value of a merged block never exceeds the maximum of its two parts. -/
  merge_le_max : ∀ B₁ B₂ (h : B₁.hi + 1 = B₂.lo),
    χ (B₁.merge B₂ h) ≤ max (χ B₁) (χ B₂)
  /-- If the merged value equals the left part's value, it does not exceed the right part's
  value. -/
  merge_le_right_of_eq_left : ∀ B₁ B₂ (h : B₁.hi + 1 = B₂.lo),
    χ B₁ = χ (B₁.merge B₂ h) → χ (B₁.merge B₂ h) ≤ χ B₂

section SplitInv

variable {p : ℕ}

/-- Every singleton block vacuously satisfies `HasPAVSplitInv`. -/
lemma hasPAVSplitInv_singleton (χ : Block p → ℝ) (i : Fin p) :
    HasPAVSplitInv χ (Block.singleton i) := by
  intro j hq hj; simp only [Block.singleton_lo, Block.singleton_hi] at hq hj; omega

/-- Key invariance lemma: merging two adjacent blocks that satisfy `HasPAVSplitInv` and are in
violated order `χ B₁ ≤ χ B₂` preserves `HasPAVSplitInv` under `IsPoolBracketRule χ`. -/
theorem hasPAVSplitInv_merge {χ : Block p → ℝ} (hχ : IsPoolBracketRule χ)
    {B₁ B₂ : Block p} (h₁ : HasPAVSplitInv χ B₁) (h₂ : HasPAVSplitInv χ B₂)
    (hadj : B₁.hi + 1 = B₂.lo) (hle : χ B₁ ≤ χ B₂) :
    HasPAVSplitInv χ (B₁.merge B₂ hadj) := by
  have hbr := hχ.merge_bracket B₁ B₂ hadj hle
  set M := B₁.merge B₂ hadj
  intro j hq hj
  rcases lt_trichotomy j B₁.hi with hlt | heq | hgt
  · have h₁j := h₁ j hq hlt
    have hleft_eq : M.leftSplit j hq hj = B₁.leftSplit j hq hlt := by ext <;> rfl
    constructor
    · rw [hleft_eq]; exact le_trans h₁j.1 hbr.1
    · have hmerge_eq : (B₁.leftSplit j hq hlt).merge (M.rightSplit j hq hj) rfl = M := by
        ext <;> rfl
      have hmax := hχ.merge_le_max (B₁.leftSplit j hq hlt) (M.rightSplit j hq hj) rfl
      rw [hmerge_eq] at hmax
      rcases lt_or_eq_of_le (le_trans h₁j.1 hbr.1) with hlt_l | heq_l
      · rcases le_total (χ (B₁.leftSplit j hq hlt)) (χ (M.rightSplit j hq hj)) with h | h
        · rwa [max_eq_right h] at hmax
        · rw [max_eq_left h] at hmax; linarith
      · have hle_r := hχ.merge_le_right_of_eq_left
          (B₁.leftSplit j hq hlt) (M.rightSplit j hq hj) rfl
        rw [hmerge_eq] at hle_r; exact hle_r heq_l
  · have hleft_eq : M.leftSplit j hq hj = B₁ := Block.ext rfl heq
    have hright_eq : M.rightSplit j hq hj = B₂ := Block.ext (by change j + 1 = B₂.lo; omega) rfl
    rw [hleft_eq, hright_eq]; exact hbr
  · have hq₂ : B₂.lo ≤ j := by omega
    have h₂j := h₂ j hq₂ hj
    have hleft_eq : M.leftSplit j hq hj = B₁.merge (B₂.leftSplit j hq₂ hj) hadj := by ext <;> rfl
    have hright_eq : M.rightSplit j hq hj = B₂.rightSplit j hq₂ hj := by ext <;> rfl
    have hleft_le_right : χ (M.leftSplit j hq hj) ≤ χ (M.rightSplit j hq hj) := by
      rw [hleft_eq, hright_eq]
      have hmax := hχ.merge_le_max B₁ (B₂.leftSplit j hq₂ hj) hadj
      exact le_trans (le_trans hmax (max_le hle h₂j.1)) h₂j.2
    have hbr_split := hχ.merge_bracket (M.leftSplit j hq hj) (M.rightSplit j hq hj) rfl
      hleft_le_right
    rwa [M.merge_leftSplit_rightSplit j hq hj] at hbr_split

end SplitInv

/-! ### Stack-Based Pool Adjacent Violators (PAV) Algorithm -/

section PAVAlgorithm

variable {p : ℕ}

/-- Insert block `B` onto the PAV stack `stk` (head = rightmost block), repeatedly merging with
the top block `B_prev` whenever `B_prev.hi + 1 = B.lo` and `χ B_prev ≤ χ B`. -/
noncomputable def pavInsert (χ : Block p → ℝ) :
    Block p → List (Block p) → List (Block p)
  | B, [] => [B]
  | B, B_prev :: rest =>
    if h : B_prev.hi + 1 = B.lo then
      @ite _ (χ B_prev ≤ χ B) (Classical.propDecidable _)
        (pavInsert χ (B_prev.merge B h) rest)
        (B :: B_prev :: rest)
    else
      B :: B_prev :: rest

/-- Build the PAV stack (right-to-left) for the prefix `0, ..., m - 1` of `Fin p`. -/
noncomputable def pavStackAux (χ : Block p → ℝ) : (m : ℕ) → m ≤ p → List (Block p)
  | 0, _ => []
  | m + 1, hm =>
    pavInsert χ (Block.singleton ⟨m, hm⟩) (pavStackAux χ m (Nat.le_of_succ_le hm))

/-- The left-to-right list of contiguous blocks produced by the PAV algorithm on `Fin p`. -/
noncomputable def pavBlocks (χ : Block p → ℝ) : List (Block p) :=
  (pavStackAux χ p le_rfl).reverse

/-- Output vector of the PAV algorithm with final nonnegative projection: each index `i` receives
`max (χ B) 0` for the unique block `B ∈ pavBlocks χ` containing `i` (or `0` if none). -/
noncomputable def pavAlgo (χ : Block p → ℝ) (i : Fin p) : ℝ :=
  match (pavBlocks χ).find? (fun B ↦ decide (B.lo ≤ i.val ∧ i.val ≤ B.hi)) with
  | some B => max (χ B) 0
  | none => 0

/-! #### Stack Partition, Ordering, and Split-Invariance Helpers -/

private lemma pairwise_rel_or_rel {α : Type*} {R : α → α → Prop} {l : List α}
    (hp : List.Pairwise R l) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) :
    R a b ∨ R b a := by
  induction hp with
  | nil => cases ha
  | cons hhead _ ih =>
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · exact Or.inl (hhead _ hb')
    · exact Or.inr (hhead _ ha')
    · exact ih ha' hb'

private def IsStackPartition : ℕ → List (Block p) → Prop
  | m, [] => m = 0
  | m, B :: rest => B.hi + 1 = m ∧ IsStackPartition B.lo rest

private lemma isStackPartition_mem_lt {m : ℕ} {stk : List (Block p)}
    (h : IsStackPartition m stk) : ∀ B ∈ stk, B.hi < m := by
  induction stk generalizing m with
  | nil => intro B hB; cases hB
  | cons B₀ rest ih =>
    rcases h with ⟨hhi, hrest⟩
    intro B hB
    rcases List.mem_cons.mp hB with rfl | hmem
    · omega
    · have := ih hrest B hmem; have := B₀.lo_le_hi; omega

private lemma isStackPartition_pairwise_gt {m : ℕ} {stk : List (Block p)}
    (h : IsStackPartition m stk) :
    List.Pairwise (fun B₁ B₂ ↦ B₂.hi < B₁.lo) stk := by
  induction stk generalizing m with
  | nil => exact List.Pairwise.nil
  | cons B₀ rest ih =>
    rcases h with ⟨_, hrest⟩
    exact List.pairwise_cons.mpr ⟨fun B hB ↦ isStackPartition_mem_lt hrest B hB, ih hrest⟩

private lemma isStackPartition_exists_mem {m : ℕ} {stk : List (Block p)}
    (h : IsStackPartition m stk) (k : ℕ) (hk : k < m) :
    ∃ B ∈ stk, B.lo ≤ k ∧ k ≤ B.hi := by
  induction stk generalizing m with
  | nil => simp only [IsStackPartition] at h; omega
  | cons B₀ rest ih =>
    rcases h with ⟨hhi, hrest⟩
    by_cases hlo : B₀.lo ≤ k
    · exact ⟨B₀, List.mem_cons_self, hlo, by omega⟩
    · obtain ⟨B, hB, h1, h2⟩ := ih hrest (by omega)
      exact ⟨B, List.mem_cons_of_mem _ hB, h1, h2⟩

private lemma isStackPartition_unique {m : ℕ} {stk : List (Block p)}
    (h : IsStackPartition m stk) {B₁ B₂ : Block p}
    (h₁ : B₁ ∈ stk) (h₂ : B₂ ∈ stk) {k : ℕ}
    (hk₁ : B₁.lo ≤ k ∧ k ≤ B₁.hi) (hk₂ : B₂.lo ≤ k ∧ k ≤ B₂.hi) : B₁ = B₂ := by
  induction stk generalizing m with
  | nil => cases h₁
  | cons B₀ rest ih =>
    rcases h with ⟨_, hrest⟩
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · have := isStackPartition_mem_lt hrest B₂ h₂'; omega
    · have := isStackPartition_mem_lt hrest B₁ h₁'; omega
    · exact ih hrest h₁' h₂'

private lemma pavInsert_isStackPartition (χ : Block p → ℝ) {B : Block p} {stk : List (Block p)}
    (h : IsStackPartition B.lo stk) :
    IsStackPartition (B.hi + 1) (pavInsert χ B stk) := by
  induction stk generalizing B with
  | nil => exact ⟨rfl, h⟩
  | cons B_prev rest ih =>
    rcases h with ⟨hadj, hrest⟩
    simp only [pavInsert, hadj, ↓reduceDIte]
    split_ifs
    · exact ih (B := B_prev.merge B hadj) hrest
    · exact ⟨rfl, hadj, hrest⟩

private lemma pavInsert_pairwise_lt (χ : Block p → ℝ) {B : Block p} {stk : List (Block p)}
    (hpart : IsStackPartition B.lo stk)
    (hpair : List.Pairwise (fun A C ↦ χ A < χ C) stk) :
    List.Pairwise (fun A C ↦ χ A < χ C) (pavInsert χ B stk) := by
  induction stk generalizing B with
  | nil => exact List.pairwise_singleton _ _
  | cons B_prev rest ih =>
    rcases hpart with ⟨hadj, hrest⟩
    rcases List.pairwise_cons.mp hpair with ⟨hhead, htail⟩
    simp only [pavInsert, hadj, ↓reduceDIte]
    split_ifs with hle
    · exact ih (B := B_prev.merge B hadj) hrest htail
    · have hlt : χ B < χ B_prev := lt_of_not_ge hle
      refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨hhead, htail⟩⟩
      intro C hC
      rcases List.mem_cons.mp hC with rfl | hC'
      · exact hlt
      · exact lt_trans hlt (hhead C hC')

private lemma pavInsert_hasPAVSplitInv {χ : Block p → ℝ} (hχ : IsPoolBracketRule χ)
    {B : Block p} {stk : List (Block p)}
    (hpart : IsStackPartition B.lo stk)
    (hB : HasPAVSplitInv χ B) (hstk : ∀ C ∈ stk, HasPAVSplitInv χ C) :
    ∀ C ∈ pavInsert χ B stk, HasPAVSplitInv χ C := by
  induction stk generalizing B with
  | nil => intro C hC; simp only [pavInsert, List.mem_singleton] at hC; rwa [hC]
  | cons B_prev rest ih =>
    rcases hpart with ⟨hadj, hrest⟩
    have hprev : HasPAVSplitInv χ B_prev := hstk B_prev List.mem_cons_self
    have hrest_inv : ∀ C ∈ rest, HasPAVSplitInv χ C := fun C hC ↦ hstk C (List.mem_cons_of_mem _ hC)
    simp only [pavInsert, hadj, ↓reduceDIte]
    split_ifs with hle
    · exact ih (B := B_prev.merge B hadj) hrest
        (hasPAVSplitInv_merge hχ hprev hB hadj hle) hrest_inv
    · intro C hC
      rcases List.mem_cons.mp hC with rfl | hC'
      · exact hB
      · exact hstk C hC'

private lemma pavStackAux_isStackPartition (χ : Block p → ℝ) (m : ℕ) (hm : m ≤ p) :
    IsStackPartition m (pavStackAux χ m hm) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact pavInsert_isStackPartition χ (B := Block.singleton ⟨m, hm⟩) (ih (Nat.le_of_succ_le hm))

private lemma pavStackAux_pairwise_lt (χ : Block p → ℝ) (m : ℕ) (hm : m ≤ p) :
    List.Pairwise (fun A C ↦ χ A < χ C) (pavStackAux χ m hm) := by
  induction m with
  | zero => exact List.Pairwise.nil
  | succ m ih =>
    exact pavInsert_pairwise_lt χ (B := Block.singleton ⟨m, hm⟩)
      (pavStackAux_isStackPartition χ m (Nat.le_of_succ_le hm))
      (ih (Nat.le_of_succ_le hm))

private lemma pavStackAux_hasPAVSplitInv {χ : Block p → ℝ} (hχ : IsPoolBracketRule χ)
    (m : ℕ) (hm : m ≤ p) : ∀ C ∈ pavStackAux χ m hm, HasPAVSplitInv χ C := by
  induction m with
  | zero => intro C hC; cases hC
  | succ m ih =>
    exact pavInsert_hasPAVSplitInv hχ (B := Block.singleton ⟨m, hm⟩)
      (pavStackAux_isStackPartition χ m (Nat.le_of_succ_le hm))
      (hasPAVSplitInv_singleton χ ⟨m, hm⟩) (ih (Nat.le_of_succ_le hm))

/-! #### Main Invariants of `pavBlocks` and `pavAlgo` -/

/-- The blocks in `pavBlocks χ` partition `Fin p` contiguously: every index `i : Fin p` lies
in a unique block `B ∈ pavBlocks χ`. -/
theorem pavBlocks_cover (χ : Block p → ℝ) (i : Fin p) :
    ∃! B : Block p, B ∈ pavBlocks χ ∧ i ∈ B.finset := by
  have hpart := pavStackAux_isStackPartition χ p le_rfl
  obtain ⟨B, hB, hlo, hhi⟩ := isStackPartition_exists_mem hpart i.val i.isLt
  refine ⟨B, ⟨List.mem_reverse.mpr hB, (B.mem_finset_iff i).mpr ⟨hlo, hhi⟩⟩, ?_⟩
  intro B' ⟨hB', hi'⟩
  rw [Block.mem_finset_iff] at hi'
  exact isStackPartition_unique hpart (List.mem_reverse.mp hB') hB hi' ⟨hlo, hhi⟩

/-- The blocks in `pavBlocks χ` are strictly ordered from left to right. -/
theorem pavBlocks_pairwise_lt (χ : Block p → ℝ) :
    List.Pairwise (fun B₁ B₂ ↦ B₁.hi < B₂.lo) (pavBlocks χ) := by
  rw [pavBlocks, List.pairwise_reverse]
  exact isStackPartition_pairwise_gt (pavStackAux_isStackPartition χ p le_rfl)

/-- The pooled values `χ B` along `pavBlocks χ` are strictly decreasing. -/
theorem pavBlocks_strictAnti (χ : Block p → ℝ) :
    List.Pairwise (fun B₁ B₂ ↦ χ B₂ < χ B₁) (pavBlocks χ) := by
  rw [pavBlocks, List.pairwise_reverse]
  exact pavStackAux_pairwise_lt χ p le_rfl

/-- If `B₁` precedes `B₂` in `pavBlocks χ` (i.e., `B₁.hi < B₂.lo`), then `χ B₂ < χ B₁`. -/
theorem pavBlocks_chi_lt_of_hi_lt_lo (χ : Block p → ℝ) {B₁ B₂ : Block p}
    (h₁ : B₁ ∈ pavBlocks χ) (h₂ : B₂ ∈ pavBlocks χ) (hlt : B₁.hi < B₂.lo) :
    χ B₂ < χ B₁ := by
  have hcomb : List.Pairwise (fun A C ↦ A.hi < C.lo ∧ χ C < χ A) (pavBlocks χ) :=
    (pavBlocks_pairwise_lt χ).and (pavBlocks_strictAnti χ)
  have hne : B₁ ≠ B₂ := fun heq ↦ by subst heq; have := B₁.lo_le_hi; omega
  rcases pairwise_rel_or_rel hcomb h₁ h₂ hne with ⟨_, hχ⟩ | ⟨hgt, _⟩
  · exact hχ
  · have := B₁.lo_le_hi; have := B₂.lo_le_hi; omega

/-- Every block in `pavBlocks χ` satisfies `HasPAVSplitInv χ` under `IsPoolBracketRule χ`. -/
theorem pavBlocks_hasPAVSplitInv {χ : Block p → ℝ} (hχ : IsPoolBracketRule χ) :
    ∀ B ∈ pavBlocks χ, HasPAVSplitInv χ B := fun B hB ↦
  pavStackAux_hasPAVSplitInv hχ p le_rfl B (List.mem_reverse.mp hB)

/-- For every block `B ∈ pavBlocks χ` and every index `i ∈ B.finset`, `pavAlgo χ i` equals
`max (χ B) 0`. -/
theorem pavAlgo_eq_max_chi (χ : Block p → ℝ) {B : Block p} (hB : B ∈ pavBlocks χ)
    {i : Fin p} (hi : i ∈ B.finset) : pavAlgo χ i = max (χ B) 0 := by
  simp only [pavAlgo]
  cases hfind : (pavBlocks χ).find? (fun C ↦ decide (C.lo ≤ i.val ∧ i.val ≤ C.hi)) with
  | none =>
    have hfalse := List.find?_eq_none.mp hfind B hB
    rw [Block.mem_finset_iff] at hi; simp [hi] at hfalse
  | some B' =>
    have hmem' : B' ∈ pavBlocks χ := List.mem_of_find?_eq_some hfind
    have hpred' : decide (B'.lo ≤ i.val ∧ i.val ≤ B'.hi) = true :=
      List.find?_some (p := fun C : Block p ↦ decide (C.lo ≤ i.val ∧ i.val ≤ C.hi)) hfind
    have hi' : i ∈ B'.finset := (Block.mem_finset_iff B' i).mpr (of_decide_eq_true hpred')
    rw [(pavBlocks_cover χ i).unique ⟨hmem', hi'⟩ ⟨hB, hi⟩]

/-- The PAV output vector is componentwise nonnegative. -/
theorem pavAlgo_nonneg (χ : Block p → ℝ) (i : Fin p) : 0 ≤ pavAlgo χ i := by
  obtain ⟨B, ⟨hB, hi⟩, _⟩ := pavBlocks_cover χ i
  rw [pavAlgo_eq_max_chi χ hB hi]; exact le_max_right _ _

/-- The PAV output vector is antitone (nonincreasing). -/
theorem pavAlgo_antitone (χ : Block p → ℝ) : Antitone (pavAlgo χ) := by
  intro i j hij
  obtain ⟨B₁, ⟨hB₁, hi⟩, _⟩ := pavBlocks_cover χ i
  obtain ⟨B₂, ⟨hB₂, hj⟩, _⟩ := pavBlocks_cover χ j
  rw [pavAlgo_eq_max_chi χ hB₁ hi, pavAlgo_eq_max_chi χ hB₂ hj]
  by_cases heq : B₁ = B₂
  · rw [heq]
  · rw [Block.mem_finset_iff] at hi hj
    rcases pairwise_rel_or_rel (pavBlocks_pairwise_lt χ) hB₁ hB₂ heq with hlt | hgt
    · exact max_le_max_right 0 (le_of_lt (pavBlocks_chi_lt_of_hi_lt_lo χ hB₁ hB₂ hlt))
    · have : i.val ≤ j.val := hij; omega

/-- When `χ` is nonnegative on every block, `pavAlgo χ` equals `χ B` on each `B ∈ pavBlocks χ`. -/
theorem pavAlgo_eq_chi_of_nonneg (χ : Block p → ℝ) (hnn : ∀ B : Block p, 0 ≤ χ B)
    {B : Block p} (hB : B ∈ pavBlocks χ) {i : Fin p} (hi : i ∈ B.finset) :
    pavAlgo χ i = χ B := by
  rw [pavAlgo_eq_max_chi χ hB hi, max_eq_left (hnn B)]

/-- When `χ` is nonnegative on every block, the PAV blocks coincide precisely with the maximal
constant blocks of `pavAlgo χ`. -/
theorem pavBlocks_eq_maximalBlocks (χ : Block p → ℝ) (hnn : ∀ B : Block p, 0 ≤ χ B)
    (B : Block p) : B ∈ pavBlocks χ ↔ IsMaximalBlock (pavAlgo χ) B := by
  have hfwd : ∀ C ∈ pavBlocks χ, IsMaximalBlock (pavAlgo χ) C := by
    intro C hC
    have hC_lo : pavAlgo χ ⟨C.lo, lt_of_le_of_lt C.lo_le_hi C.hi_lt⟩ = χ C :=
      pavAlgo_eq_chi_of_nonneg χ hnn hC C.loFin_mem_finset
    refine ⟨fun i hi ↦ by rw [pavAlgo_eq_chi_of_nonneg χ hnn hC hi, hC_lo], ?_, ?_⟩
    · intro hpos
      rw [hC_lo]
      let ip : Fin p := ⟨C.lo - 1, lt_of_le_of_lt (Nat.sub_le _ _)
        (lt_of_le_of_lt C.lo_le_hi C.hi_lt)⟩
      obtain ⟨C_prev, ⟨hC_prev, hip⟩, _⟩ := pavBlocks_cover χ ip
      rw [pavAlgo_eq_chi_of_nonneg χ hnn hC_prev hip]
      rw [Block.mem_finset_iff] at hip; dsimp [ip] at hip
      have hne : C_prev ≠ C := fun heq ↦ by subst heq; omega
      rcases pairwise_rel_or_rel (pavBlocks_pairwise_lt χ) hC_prev hC hne with hlt | hgt
      · exact ne_of_gt (pavBlocks_chi_lt_of_hi_lt_lo χ hC_prev hC hlt)
      · have := C.lo_le_hi; omega
    · intro hlt_p
      rw [hC_lo]
      let inext : Fin p := ⟨C.hi + 1, hlt_p⟩
      obtain ⟨C_next, ⟨hC_next, hinext⟩, _⟩ := pavBlocks_cover χ inext
      rw [pavAlgo_eq_chi_of_nonneg χ hnn hC_next hinext]
      rw [Block.mem_finset_iff] at hinext; dsimp [inext] at hinext
      have hne : C ≠ C_next := fun heq ↦ by subst heq; omega
      rcases pairwise_rel_or_rel (pavBlocks_pairwise_lt χ) hC hC_next hne with hlt | hgt
      · exact ne_of_lt (pavBlocks_chi_lt_of_hi_lt_lo χ hC hC_next hlt)
      · have := C.lo_le_hi; omega
  refine ⟨hfwd B, fun hmax ↦ ?_⟩
  obtain ⟨B', ⟨hB', hlo'⟩, _⟩ := pavBlocks_cover χ B.loFin
  rwa [isMaximalBlock_unique hmax (hfwd B' hB') B.loFin_mem_finset hlo']

/-- Abstract block-splitting theorem for the PAV algorithm: under `IsPoolBracketRule χ` and
nonnegativity of `χ`, every maximal constant block `B` of `pavAlgo χ` satisfies
`HasPAVSplitInv χ B` and has constant value `χ B`. -/
theorem pavAlgo_maximal_block_split_bounds {χ : Block p → ℝ} (hχ : IsPoolBracketRule χ)
    (hnn : ∀ B : Block p, 0 ≤ χ B) {B : Block p} (hB : IsMaximalBlock (pavAlgo χ) B) :
    HasPAVSplitInv χ B ∧ ∀ i ∈ B.finset, pavAlgo χ i = χ B := by
  have hmem : B ∈ pavBlocks χ := (pavBlocks_eq_maximalBlocks χ hnn B).mpr hB
  exact ⟨pavBlocks_hasPAVSplitInv hχ B hmem, fun _ hi ↦ pavAlgo_eq_chi_of_nonneg χ hnn hmem hi⟩

/-- For `0 < p`, the list `pavBlocks χ` is nonempty. -/
theorem pavBlocks_ne_nil (χ : Block p → ℝ) (hp : 0 < p) : pavBlocks χ ≠ [] := by
  intro hnil
  obtain ⟨B, ⟨hB, _⟩, _⟩ := pavBlocks_cover χ ⟨0, hp⟩
  rw [hnil] at hB; cases hB

/-- For `0 < p`, the last block of `pavBlocks χ` has upper endpoint `p - 1`. -/
theorem pavBlocks_getLast_hi (χ : Block p → ℝ) (hp : 0 < p) :
    ((pavBlocks χ).getLast (pavBlocks_ne_nil χ hp)).hi = p - 1 := by
  have hpart := pavStackAux_isStackPartition χ p le_rfl
  cases hstk : pavStackAux χ p le_rfl with
  | nil => rw [hstk] at hpart; simp only [IsStackPartition] at hpart; omega
  | cons B₀ rest =>
    rw [hstk] at hpart
    rcases hpart with ⟨hhi, _⟩
    have hlast : (pavBlocks χ).getLast (pavBlocks_ne_nil χ hp) = B₀ := by simp [pavBlocks, hstk]
    rw [hlast]; omega

/-- For `0 < p`, the lower endpoint of the last block of `pavBlocks χ` is at most `p - 1`. -/
theorem pavBlocks_getLast_lo_le (χ : Block p → ℝ) (hp : 0 < p) :
    ((pavBlocks χ).getLast (pavBlocks_ne_nil χ hp)).lo ≤ p - 1 := by
  rw [← pavBlocks_getLast_hi χ hp]
  exact ((pavBlocks χ).getLast (pavBlocks_ne_nil χ hp)).lo_le_hi

/-- For `0 < p`, under `IsPoolBracketRule χ` and nonnegativity of `χ`, the last block `B` of
`pavBlocks χ` satisfies `B.hi = p - 1`, `IsMaximalBlock (pavAlgo χ) B`, and
`HasPAVSplitInv χ B`. -/
theorem pavAlgo_last_block_mem {χ : Block p → ℝ} (hχ : IsPoolBracketRule χ)
    (hnn : ∀ B : Block p, 0 ≤ χ B) (hp : 0 < p) :
    ∃ B ∈ pavBlocks χ, B.hi = p - 1 ∧ IsMaximalBlock (pavAlgo χ) B ∧ HasPAVSplitInv χ B := by
  let B := (pavBlocks χ).getLast (pavBlocks_ne_nil χ hp)
  have hmem : B ∈ pavBlocks χ := List.getLast_mem (pavBlocks_ne_nil χ hp)
  exact ⟨B, hmem, pavBlocks_getLast_hi χ hp,
    (pavBlocks_eq_maximalBlocks χ hnn B).mp hmem,
    pavBlocks_hasPAVSplitInv hχ B hmem⟩

/-- For `0 < p`, under `IsPoolBracketRule χ` and nonnegativity of `χ`, the last block `B` of
`pavBlocks χ` satisfies `B.hi = p - 1`, `IsMaximalBlock (pavAlgo χ) B`, `HasPAVSplitInv χ B`,
and `pavAlgo χ i = χ B` for all `i ∈ B.finset`. -/
theorem pavAlgo_eq_chi_on_last_block {χ : Block p → ℝ} (hχ : IsPoolBracketRule χ)
    (hnn : ∀ B : Block p, 0 ≤ χ B) (hp : 0 < p) :
    ∃ B ∈ pavBlocks χ, B.hi = p - 1 ∧ IsMaximalBlock (pavAlgo χ) B ∧ HasPAVSplitInv χ B ∧
      ∀ i ∈ B.finset, pavAlgo χ i = χ B := by
  obtain ⟨B, hmem, hhi, hmax, hinv⟩ := pavAlgo_last_block_mem hχ hnn hp
  exact ⟨B, hmem, hhi, hmax, hinv, fun _ hi ↦ pavAlgo_eq_chi_of_nonneg χ hnn hmem hi⟩

end PAVAlgorithm

/-! ### Block Averages and Block-Partition Summation -/

section BlockAvgAndSums

variable {p : ℕ}

/-- Block average `(∑ i ∈ B.finset, v i) / |B|` of a vector `v : Fin p → ℝ` over block `B`. -/
noncomputable def blockAvg (v : Fin p → ℝ) (B : Block p) : ℝ :=
  (∑ i ∈ B.finset, v i) / (B.finset.card : ℝ)

theorem blockAvg_def (v : Fin p → ℝ) (B : Block p) :
    blockAvg v B = (∑ i ∈ B.finset, v i) / (B.finset.card : ℝ) := rfl

@[simp]
theorem blockAvg_singleton (v : Fin p → ℝ) (i : Fin p) :
    blockAvg v (Block.singleton i) = v i := by
  simp [blockAvg_def]

@[simp]
theorem blockAvg_const (c : ℝ) (B : Block p) :
    blockAvg (fun _ ↦ c) B = c := by
  have hpos : (B.finset.card : ℝ) ≠ 0 := by exact_mod_cast B.card_pos.ne'
  rw [blockAvg_def, Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hpos]

/-- The sum of `v` over `B.finset` equals `|B| * blockAvg v B`. -/
theorem sum_eq_card_mul_blockAvg (v : Fin p → ℝ) (B : Block p) :
    ∑ i ∈ B.finset, v i = (B.finset.card : ℝ) * blockAvg v B := by
  have hpos : (B.finset.card : ℝ) ≠ 0 := by exact_mod_cast B.card_pos.ne'
  rw [blockAvg_def, mul_div_cancel₀ _ hpos]

/-- Nonnegativity of `v` on `B` implies `0 ≤ blockAvg v B`. -/
theorem blockAvg_nonneg {v : Fin p → ℝ} (B : Block p) (hv : ∀ i ∈ B.finset, 0 ≤ v i) :
    0 ≤ blockAvg v B :=
  div_nonneg (Finset.sum_nonneg fun i hi ↦ hv i hi) (Nat.cast_nonneg _)

/-- Strict positivity of `v` on `B` implies `0 < blockAvg v B`. -/
theorem blockAvg_pos {v : Fin p → ℝ} (B : Block p) (hv : ∀ i ∈ B.finset, 0 < v i) :
    0 < blockAvg v B :=
  div_pos (Finset.sum_pos (fun i hi ↦ hv i hi) B.finset_nonempty)
    (by exact_mod_cast B.card_pos)

/-- For `v` nonnegative on `B`, `blockAvg v B = 0` iff `v` vanishes at every index of `B`. -/
theorem blockAvg_eq_zero_iff_of_nonneg {v : Fin p → ℝ} (B : Block p)
    (hv : ∀ i ∈ B.finset, 0 ≤ v i) :
    blockAvg v B = 0 ↔ ∀ i ∈ B.finset, v i = 0 := by
  have hpos : (0 : ℝ) < B.finset.card := by exact_mod_cast B.card_pos
  rw [blockAvg_def, div_eq_zero_iff, or_iff_left hpos.ne',
    Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ hv i hi]

/-- For an antitone vector `v`, any left block `B₁` preceding `B₂` (`B₁.hi < B₂.lo`) has block
average at least `blockAvg v B₂`. -/
theorem blockAvg_antitone_le {v : Fin p → ℝ} (hv : Antitone v) {B₁ B₂ : Block p}
    (hlt : B₁.hi < B₂.lo) : blockAvg v B₂ ≤ blockAvg v B₁ := by
  have h₁ : blockAvg v B₂ ≤ v B₁.hiFin := by
    have hpos : (0 : ℝ) < B₂.finset.card := by exact_mod_cast B₂.card_pos
    rw [blockAvg_def, div_le_iff₀ hpos]
    calc ∑ i ∈ B₂.finset, v i ≤ ∑ _i ∈ B₂.finset, v B₁.hiFin :=
          Finset.sum_le_sum fun i hi ↦ hv (Fin.le_def.mpr
            (by rw [Block.mem_finset_iff] at hi; simp [Block.hiFin]; omega))
      _ = v B₁.hiFin * B₂.finset.card := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have h₂ : v B₁.hiFin ≤ blockAvg v B₁ := by
    have hpos : (0 : ℝ) < B₁.finset.card := by exact_mod_cast B₁.card_pos
    rw [blockAvg_def, le_div_iff₀ hpos]
    calc v B₁.hiFin * B₁.finset.card = ∑ _i ∈ B₁.finset, v B₁.hiFin := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ i ∈ B₁.finset, v i :=
          Finset.sum_le_sum fun i hi ↦ hv (Fin.le_def.mpr
            (by rw [Block.mem_finset_iff] at hi; simp [Block.hiFin]; omega))
  exact h₁.trans h₂

/-- Weighted average identity for merging two adjacent blocks `B₁` and `B₂`. -/
theorem card_mul_blockAvg_merge (v : Fin p → ℝ) (B₁ B₂ : Block p) (h : B₁.hi + 1 = B₂.lo) :
    ((B₁.merge B₂ h).finset.card : ℝ) * blockAvg v (B₁.merge B₂ h) =
      (B₁.finset.card : ℝ) * blockAvg v B₁ + (B₂.finset.card : ℝ) * blockAvg v B₂ := by
  rw [← sum_eq_card_mul_blockAvg, ← sum_eq_card_mul_blockAvg, ← sum_eq_card_mul_blockAvg,
    B₁.finset_merge B₂ h, Finset.sum_union (B₁.disjoint_finset_of_adj B₂ h)]

/-- For an antitone vector `v`, the block average of `B₁.merge B₂ h` lies between `blockAvg v B₂`
and `blockAvg v B₁`. -/
theorem blockAvg_merge_bounds {v : Fin p → ℝ} (hv : Antitone v) (B₁ B₂ : Block p)
    (h : B₁.hi + 1 = B₂.lo) :
    blockAvg v B₂ ≤ blockAvg v (B₁.merge B₂ h) ∧
      blockAvg v (B₁.merge B₂ h) ≤ blockAvg v B₁ := by
  have hle : blockAvg v B₂ ≤ blockAvg v B₁ := blockAvg_antitone_le hv (by omega)
  have hc₁ : (0 : ℝ) < B₁.finset.card := by exact_mod_cast B₁.card_pos
  have hc₂ : (0 : ℝ) < B₂.finset.card := by exact_mod_cast B₂.card_pos
  have hcM : ((B₁.merge B₂ h).finset.card : ℝ) = B₁.finset.card + B₂.finset.card := by
    exact_mod_cast B₁.card_merge B₂ h
  have hcM_pos : (0 : ℝ) < (B₁.merge B₂ h).finset.card := by linarith
  have hw := card_mul_blockAvg_merge v B₁ B₂ h
  constructor
  · rw [← mul_le_mul_iff_right₀ hcM_pos, hw, hcM]
    nlinarith
  · rw [← mul_le_mul_iff_right₀ hcM_pos, hw, hcM]
    nlinarith

/-- Partitioning a sum over `Fin p` across the blocks in `pavBlocks χ`. -/
theorem pavBlocks_sum_eq (χ : Block p → ℝ) (f : Fin p → ℝ) :
    ∑ i : Fin p, f i = ∑ B ∈ (pavBlocks χ).toFinset, ∑ i ∈ B.finset, f i := by
  have hcover : (Finset.univ : Finset (Fin p)) =
      (pavBlocks χ).toFinset.biUnion Block.finset := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_biUnion, List.mem_toFinset, true_iff]
    obtain ⟨B, ⟨hB, hi⟩, _⟩ := pavBlocks_cover χ i
    exact ⟨B, hB, hi⟩
  have hdisj :
      Set.PairwiseDisjoint {B : Block p | B ∈ (pavBlocks χ).toFinset} Block.finset := by
    intro B₁ h₁ B₂ h₂ hne
    rw [Set.mem_ofPred_eq, List.mem_toFinset] at h₁ h₂
    rw [Function.onFun, Finset.disjoint_left]
    intro i hi₁ hi₂
    obtain ⟨_, _, huniq⟩ := pavBlocks_cover χ i
    exact hne ((huniq B₁ ⟨h₁, hi₁⟩).trans (huniq B₂ ⟨h₂, hi₂⟩).symm)
  conv_lhs => rw [hcover]
  exact Finset.sum_biUnion hdisj

/-- Partitioning a sum over `Fin p` across the maximal constant blocks of `u : Fin p → ℝ`. -/
theorem maximalBlocks_sum_eq (u : Fin p → ℝ) (f : Fin p → ℝ) :
    ∑ i : Fin p, f i = ∑ B ∈ Finset.univ.image (maximalBlockOf u), ∑ i ∈ B.finset, f i := by
  have hcover : (Finset.univ : Finset (Fin p)) =
      (Finset.univ.image (maximalBlockOf u)).biUnion Block.finset := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_image, true_and, true_iff]
    exact ⟨maximalBlockOf u i, ⟨i, rfl⟩, mem_maximalBlockOf u i⟩
  have hdisj : Set.PairwiseDisjoint
      {B : Block p | B ∈ Finset.univ.image (maximalBlockOf u)} Block.finset := by
    intro B₁ h₁ B₂ h₂ hne
    rw [Set.mem_ofPred_eq, Finset.mem_image] at h₁ h₂
    rcases h₁ with ⟨i₁, _, rfl⟩
    rcases h₂ with ⟨i₂, _, rfl⟩
    rw [Function.onFun, Finset.disjoint_left]
    intro j hj₁ hj₂
    exact hne (isMaximalBlock_unique (isMaximalBlock_maximalBlockOf u i₁)
      (isMaximalBlock_maximalBlockOf u i₂) hj₁ hj₂)
  conv_lhs => rw [hcover]
  exact Finset.sum_biUnion hdisj

end BlockAvgAndSums

end Papers.arxiv_2506_15315
