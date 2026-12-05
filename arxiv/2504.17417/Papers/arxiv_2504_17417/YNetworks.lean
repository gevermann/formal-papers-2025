module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Peruzzo, Giacomo Baggio, Francesco
   Ticozzi, "Obtaining Structural Network Controllability with Higher-Order Local Dynamics",
   arXiv:2504.17417 (v1), https://arxiv.org/abs/2504.17417. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_17417.Defs
public import Papers.arxiv_2504_17417.Accessibility
public import Papers.arxiv_2504_17417.YNetworkBounds
public import Papers.arxiv_2504_17417.BinaryTree
public import Papers.arxiv_2504_17417.SingleBifurcation
public import Mathlib.LinearAlgebra.Matrix.Block

import Mathlib.Data.Finset.Sort
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Case Studies I and II: Advantage Index and Single-Bifurcation PBH Analysis

This module completes Section IV.C (Case Studies I and II) of Marco Peruzzo, Giacomo Baggio, and
Francesco Ticozzi, *"Obtaining Structural Network Controllability with Higher-Order Local
Dynamics"* (`arXiv:2504.17417`):

1. **Case study I (Binary tree Y-network, `paper.tex:454–496`)**:
   evaluating the exact minimum first-order heterogeneous subsystem count
   `binaryTreeNetwork_minFirstOrderHeteroCount` (`S = 2 ^ (h + 1) - (h + 2)`), the exact
   advantage index `binaryTree_advantageDelta` (`Δ = 2 ^ h - (h + 1)`), and strict positivity
   `binaryTree_advantageDelta_pos` for `2 ≤ h`.
2. **Case study II (Single bifurcation Y-network, `paper.tex:533–561`)**:
   evaluating `singleBifurcationNetwork_minFirstOrderHeteroCount` (`S = 2 * k`),
   `singleBifurcation_advantageDelta` (`Δ = k`), positivity `singleBifurcation_advantageDelta_pos`
   for `1 ≤ k`, and the footnote sharpness equality `singleBifurcationExtension_sharp_lower_bound`
   showing that `(n - |Z|) / n̂_M = Ŝ` equals the lower bound of Theorem 3.
3. **Proposition 4 PBH matrix, `paper.tex:586` erratum witness, and sharp repair**:
   constructing the explicit block realization `(bifBarA k, bifBarB k, bifBarC k)` on
   `Fin (5 * k + 1)` matching `paper.tex:537–574`, verifying `bifBar_isRealization` via the
   canonical block-ordered equivalence `bifStateEquiv k`, forming `bifPBHMatrix k` representing
   `C̄ [B̄ Ā]` on `Fin (4 * k + 1) × Fin (5 * k + 2)`, disproving the column-deletion claim of
   `paper.tex:586` (`bifDeletedCols_paper_card`, `bifPBHMatrix_lastCol_not_deleted`,
   `bifPBHMatrix_lastCol_zero`, and the concrete `k = 1` witness), and proving the sharp repair
   via `bifRepairedDeletedCols k` (`k + 1` deleted columns, leaving a `(4 * k + 1) × (4 * k + 1)`
   lower-triangular invertible submatrix `bifRepairedSubmatrix k` and `(bifPBHMatrix k).rank =
   4 * k + 1`).

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2504_17417.binaryTreeNetwork_minFirstOrderHeteroCount`,
  `Papers.arxiv_2504_17417.binaryTree_advantageDelta`,
  `Papers.arxiv_2504_17417.binaryTree_advantageDelta_pos`.
- `Papers.arxiv_2504_17417.singleBifurcationNetwork_minFirstOrderHeteroCount`,
  `Papers.arxiv_2504_17417.singleBifurcation_advantageDelta`,
  `Papers.arxiv_2504_17417.singleBifurcation_advantageDelta_pos`,
  `Papers.arxiv_2504_17417.singleBifurcationExtension_higherOrderHeteroCount`,
  `Papers.arxiv_2504_17417.singleBifurcationExtension_sharp_lower_bound`.
- `Papers.arxiv_2504_17417.bifStateEquiv`, `Papers.arxiv_2504_17417.bifBarA`,
  `Papers.arxiv_2504_17417.bifBarB`, `Papers.arxiv_2504_17417.bifBarC`,
  `Papers.arxiv_2504_17417.bifBar_isRealization`, `Papers.arxiv_2504_17417.bifPBHMatrix`.
- `Papers.arxiv_2504_17417.bifPaperDeletedCols`,
  `Papers.arxiv_2504_17417.bifDeletedCols_paper_card`,
  `Papers.arxiv_2504_17417.bifDeletedCols_paper_ne`,
  `Papers.arxiv_2504_17417.bifPBHMatrix_lastCol_not_deleted`,
  `Papers.arxiv_2504_17417.bifPBHMatrix_lastCol_zero`.
- `Papers.arxiv_2504_17417.bifRepairedDeletedCols`,
  `Papers.arxiv_2504_17417.bifRepairedKeptCols_card`,
  `Papers.arxiv_2504_17417.bifRepairedKeptCol`,
  `Papers.arxiv_2504_17417.bifRepairedSubmatrix`,
  `Papers.arxiv_2504_17417.bifRepairedSubmatrix_isLowerTriangular`,
  `Papers.arxiv_2504_17417.bifRepairedSubmatrix_diag_ne_zero`,
  `Papers.arxiv_2504_17417.bifPBHMatrix_rank`.

## Source correspondence

- Section IV.C.1 (`paper.tex:454–496`): `binaryTreeNetwork_minFirstOrderHeteroCount`,
  `binaryTree_advantageDelta`, `binaryTree_advantageDelta_pos`.
- Section IV.C.2 (`paper.tex:533–561`, including Footnote 5 at line 561):
  `singleBifurcationNetwork_minFirstOrderHeteroCount`, `singleBifurcation_advantageDelta`,
  `singleBifurcation_advantageDelta_pos`, `singleBifurcationExtension_higherOrderHeteroCount`,
  `singleBifurcationExtension_sharp_lower_bound`.
- Section IV.C.2, Proposition 4 (`paper.tex:537–589`): `bifStateEquiv`, `bifBarA`, `bifBarB`,
  `bifBarC`, `bifBar_isRealization`, `bifPBHMatrix`, and the repaired rank verification
  `bifRepairedSubmatrix_isLowerTriangular`, `bifRepairedSubmatrix_diag_ne_zero`,
  `bifPBHMatrix_rank`.

## Formalization Notes

- **Section IV.C.2, Proposition 4 proof (`paper.tex:586` of `arXiv:2504.17417`)**: For even
  height `h = 2 * k`, the extended single bifurcation network has `n̂ = 5 * k + 1` state variables,
  so `C̄ [B̄ Ā]` has dimensions `(2 * h + 1) × (5 * k + 2) = (4 * k + 1) × (5 * k + 2)`.
  Deleting the `k = h / 2` columns at 1-based positions `h + 2 + 3 * m` for
  `m ∈ {0, 1, …, h / 2 - 1}` (0-based `2 * k + 1 + 3 * m` for `m < k`) leaves
  `4 * k + 2 = 2 * h + 2` columns rather than a square `(2 * h + 1) × (2 * h + 1)` matrix
  (`bifDeletedCols_paper_card`, `bifDeletedCols_paper_ne`), and for `1 ≤ k` leaves the terminal
  column `5 * k + 1` (1-based `5 * k + 2 = h + 2 + 3 * (h / 2)`) undeleted and identically zero
  (`bifPBHMatrix_lastCol_not_deleted`, `bifPBHMatrix_lastCol_zero`; concrete `k = 1` witness
  in `bifPBHMatrix_one_paper_card`, `bifPBHMatrix_one_lastCol_zero`).
- **Sharp repair**: Extending the index set to `m ∈ {0, 1, …, h / 2}` (`m ≤ k`, i.e., `k + 1`
  deleted columns `bifRepairedDeletedCols k`) removes the zero terminal column as well and yields
  the `(4 * k + 1) × (4 * k + 1)` lower-triangular invertible submatrix `bifRepairedSubmatrix k`
  with all diagonal entries nonzero (`1` or `m + 1`), establishing
  `(bifPBHMatrix k).rank = 4 * k + 1` (`bifPBHMatrix_rank`).
-/

public section

namespace Papers.arxiv_2504_17417

open scoped Matrix

/-! ### 1. Case Study I Advantage Index (Binary Tree Network) -/

section CaseStudyI

private lemma le_two_pow_succ (h : ℕ) : h + 2 ≤ 2 ^ (h + 1) := by
  induction h with
  | zero => norm_num
  | succ n ih =>
    have hpow : 2 ^ (n + 2) = 2 * 2 ^ (n + 1) := by ring
    omega

private lemma lt_two_pow_of_two_le {h : ℕ} (hh : 2 ≤ h) : h + 1 < 2 ^ h := by
  induction h, hh using Nat.le_induction with
  | base => norm_num
  | succ n _ ih =>
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega

/-- In Case study I (`paper.tex:454`), the minimum number `S` of first-order heterogeneous
subsystems required for structural controllability of `binaryTreeNetwork h` is
`2 ^ (h + 1) - (h + 2)`. -/
theorem binaryTreeNetwork_minFirstOrderHeteroCount (h : ℕ) :
    (binaryTreeNetwork h).minFirstOrderHeteroCount = 2 ^ (h + 1) - (h + 2) := by
  rw [(binaryTreeNetwork h).minFirstOrderHeteroCount_eq (binaryTreeNetwork_isInputAccessible h),
    binaryTreeNetwork_maxDisjointCoverSize, Fintype.card_fin]
  omega

/-- In Case study I (`paper.tex:496`), the advantage index of `binaryTreeExtension h` over
`binaryTreeNetwork h` is `Δ = (2 ^ h : ℤ) - (h + 1 : ℤ)`. -/
theorem binaryTree_advantageDelta (h : ℕ) :
    advantageDelta (binaryTreeNetwork h) (binaryTreeExtension h) = (2 ^ h : ℤ) - (h + 1 : ℤ) := by
  rw [advantageDelta_eq_of_isInputAccessible (binaryTreeNetwork_isInputAccessible h),
    binaryTreeNetwork_maxDisjointCoverSize, binaryTreeExtension_higherOrderCount, Fintype.card_fin]
  have hsub : 2 ^ (h + 1) - 1 - (h + 1) = 2 ^ (h + 1) - (h + 2) := by omega
  have hle1 : h + 2 ≤ 2 ^ (h + 1) := le_two_pow_succ h
  have hle2 : 1 ≤ 2 ^ h := Nat.one_le_two_pow
  have hpow : 2 ^ (h + 1) = 2 * 2 ^ h := by ring
  rw [hsub]
  zify [hle1, hle2]
  linarith

/-- For every binary tree height `2 ≤ h`, `binaryTreeExtension h` achieves a strictly positive
advantage `Δ > 0`. -/
theorem binaryTree_advantageDelta_pos {h : ℕ} (hh : 2 ≤ h) :
    0 < advantageDelta (binaryTreeNetwork h) (binaryTreeExtension h) := by
  rw [binaryTree_advantageDelta]
  have hlt : ((h + 1 : ℕ) : ℤ) < ((2 ^ h : ℕ) : ℤ) :=
    Nat.cast_lt.mpr (lt_two_pow_of_two_le hh)
  push_cast at hlt
  linarith

end CaseStudyI

/-! ### 2. Case Study II Advantage Index (Single Bifurcation Network) -/

section CaseStudyII

/-- In Case study II (`paper.tex:533`), the minimum number `S` of first-order heterogeneous
subsystems required for structural controllability of `singleBifurcationNetwork k` is
`2 * k = h`. -/
theorem singleBifurcationNetwork_minFirstOrderHeteroCount (k : ℕ) :
    (singleBifurcationNetwork k).minFirstOrderHeteroCount = 2 * k := by
  rw [(singleBifurcationNetwork k).minFirstOrderHeteroCount_eq
      (singleBifurcationNetwork_isInputAccessible k),
    singleBifurcationNetwork_maxDisjointCoverSize, Fintype.card_fin]
  omega

/-- In Case study II (`paper.tex:561`), the advantage index of `singleBifurcationExtension k` over
`singleBifurcationNetwork k` is `Δ = (k : ℤ) = h / 2`. -/
theorem singleBifurcation_advantageDelta (k : ℕ) :
    advantageDelta (singleBifurcationNetwork k) (singleBifurcationExtension k) = (k : ℤ) := by
  rw [advantageDelta_eq_of_isInputAccessible (singleBifurcationNetwork_isInputAccessible k),
    singleBifurcationNetwork_maxDisjointCoverSize, singleBifurcationExtension_higherOrderCount,
    Fintype.card_fin]
  have hsub : 4 * k + 1 - (2 * k + 1) = 2 * k := by omega
  rw [hsub]
  push_cast
  ring

/-- For every `1 ≤ k`, `singleBifurcationExtension k` achieves a strictly positive advantage
`Δ > 0`. -/
theorem singleBifurcation_advantageDelta_pos {k : ℕ} (hk : 1 ≤ k) :
    0 < advantageDelta (singleBifurcationNetwork k) (singleBifurcationExtension k) := by
  rw [singleBifurcation_advantageDelta]
  exact Int.natCast_pos.mpr hk

private lemma bifExt_higherOrderHeteroCount_eq (k : ℕ) :
    (singleBifurcationExtension k).higherOrderHeteroCount =
      (Finset.univ.filter fun i : Fin (4 * k + 1) ↦
        0 < (singleBifurcationExtension k).subsysDim i ∧
          (singleBifurcationExtension k).isHetero i = true).card := rfl

private lemma bifExt_higherOrderCount_eq (k : ℕ) :
    (singleBifurcationExtension k).higherOrderCount =
      (Finset.univ.filter fun i : Fin (4 * k + 1) ↦
        0 < (singleBifurcationExtension k).subsysDim i).card := rfl

private lemma bifExt_subsysDim_eq (k : ℕ) (i : Fin (4 * k + 1)) :
    (singleBifurcationExtension k).subsysDim i =
      if 2 * k + 1 ≤ i.1 ∧ (i.1 - (2 * k + 1)) % 2 = 0 then 1 else 0 := rfl

private lemma bifExt_isHetero_eq (k : ℕ) (i : Fin (4 * k + 1)) :
    (singleBifurcationExtension k).isHetero i =
      decide (2 * k + 1 ≤ i.1 ∧ (i.1 - (2 * k + 1)) % 2 = 0) := rfl

/-- The number of higher-order heterogeneous subsystems in `singleBifurcationExtension k` is
`k`. -/
theorem singleBifurcationExtension_higherOrderHeteroCount (k : ℕ) :
    (singleBifurcationExtension k).higherOrderHeteroCount = k := by
  have h : (singleBifurcationExtension k).higherOrderHeteroCount =
      (singleBifurcationExtension k).higherOrderCount := by
    rw [bifExt_higherOrderHeteroCount_eq, bifExt_higherOrderCount_eq]
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · exact fun h ↦ h.1
    · intro hi
      refine ⟨hi, ?_⟩
      rw [bifExt_subsysDim_eq] at hi
      rw [bifExt_isHetero_eq]
      split_ifs at hi with hcond
      · exact decide_eq_true hcond
      · omega
  rw [h, singleBifurcationExtension_higherOrderCount]

/-- Sharpness of Theorem 3's lower bound (`paper.tex:561`, Footnote 5): for `1 ≤ k`,
`(|V| - max |Z|) / n̂_M = Ŝ` in `singleBifurcationExtension k`. -/
theorem singleBifurcationExtension_sharp_lower_bound {k : ℕ} (hk : 1 ≤ k) :
    ((Fintype.card (Fin (4 * k + 1)) -
        (singleBifurcationNetwork k).toStructuredSystem.maxDisjointCoverSize : ℕ) : ℝ) /
      ((singleBifurcationExtension k).maxOrder : ℝ) =
      ((singleBifurcationExtension k).higherOrderCount : ℝ) := by
  rw [Fintype.card_fin, singleBifurcationNetwork_maxDisjointCoverSize,
    singleBifurcationExtension_maxOrder hk, singleBifurcationExtension_higherOrderCount]
  have hsub : 4 * k + 1 - (2 * k + 1) = 2 * k := by omega
  rw [hsub]
  push_cast
  ring

end CaseStudyII

/-! ### 3. Block Realization `(Ā, B̄, C̄)` and PBH Matrix for Single Bifurcation -/

section BifurcationRealization

private lemma bifSubsysDim_eq_one_of {k : ℕ} {i : Fin (4 * k + 1)}
    (h1 : 2 * k + 1 ≤ i.1) (h2 : (i.1 - (2 * k + 1)) % 2 = 0) :
    (singleBifurcationExtension k).subsysDim i = 1 := by
  rw [bifExt_subsysDim_eq]
  exact ite_eq_left_iff.mpr fun hn ↦ (hn ⟨h1, h2⟩).elim

private lemma bifSubsysDim_eq_zero_of {k : ℕ} {i : Fin (4 * k + 1)}
    (h : ¬ (2 * k + 1 ≤ i.1 ∧ (i.1 - (2 * k + 1)) % 2 = 0)) :
    (singleBifurcationExtension k).subsysDim i = 0 := by
  rw [bifExt_subsysDim_eq]
  exact ite_eq_right_iff.mpr fun hy ↦ (h hy).elim

private lemma bifState_snd_eq_zero_of {k : ℕ}
    (p : ExtState (singleBifurcationExtension k).subsysDim)
    (h : ¬ (2 * k + 1 ≤ p.1.1 ∧ (p.1.1 - (2 * k + 1)) % 2 = 0)) : p.2.1 = 0 :=
  Nat.lt_one_iff.mp (Nat.lt_of_lt_of_eq p.2.isLt (congrArg (· + 1) (bifSubsysDim_eq_zero_of h)))

private lemma bifState_snd_lt_two_of {k : ℕ}
    (p : ExtState (singleBifurcationExtension k).subsysDim)
    (h1 : 2 * k + 1 ≤ p.1.1) (h2 : (p.1.1 - (2 * k + 1)) % 2 = 0) : p.2.1 < 2 :=
  Nat.lt_of_lt_of_eq p.2.isLt (congrArg (· + 1) (bifSubsysDim_eq_one_of h1 h2))

private lemma bifState_ext {k : ℕ} {p q : ExtState (singleBifurcationExtension k).subsysDim}
    (h1 : p.1.1 = q.1.1) (h2 : p.2.1 = q.2.1) : p = q := by
  rcases p with ⟨i, r⟩; rcases q with ⟨j, c⟩
  have hij : i = j := Fin.ext h1; subst hij; congr 1; exact Fin.ext h2

private def bifStateToFin (k : ℕ) (p : ExtState (singleBifurcationExtension k).subsysDim) :
    Fin (5 * k + 1) :=
  if _hi : p.1.1 ≤ 2 * k then
    ⟨p.1.1, by have hlt := p.1.isLt; omega⟩
  else if hev : (p.1.1 - (2 * k + 1)) % 2 = 0 then
    ⟨2 * k + 1 + 3 * ((p.1.1 - (2 * k + 1)) / 2) + p.2.1, by
      have hlt := p.1.isLt
      have hr : p.2.1 < 2 := bifState_snd_lt_two_of p (by omega) hev
      omega⟩
  else
    ⟨2 * k + 3 + 3 * ((p.1.1 - (2 * k + 1)) / 2), by
      have hlt := p.1.isLt; omega⟩

private lemma bifStateToFin_left {k : ℕ}
    {p : ExtState (singleBifurcationExtension k).subsysDim} (hi : p.1.1 ≤ 2 * k) :
    (bifStateToFin k p).1 = p.1.1 := by
  dsimp only [bifStateToFin]
  rw [dite_eq_left hi]

private lemma bifStateToFin_even {k : ℕ}
    {p : ExtState (singleBifurcationExtension k).subsysDim}
    (hi : ¬ p.1.1 ≤ 2 * k) (hev : (p.1.1 - (2 * k + 1)) % 2 = 0) :
    (bifStateToFin k p).1 = 2 * k + 1 + 3 * ((p.1.1 - (2 * k + 1)) / 2) + p.2.1 := by
  dsimp only [bifStateToFin]
  rw [dite_eq_right hi, dite_eq_left hev]

private lemma bifStateToFin_odd {k : ℕ}
    {p : ExtState (singleBifurcationExtension k).subsysDim}
    (hi : ¬ p.1.1 ≤ 2 * k) (hev : (p.1.1 - (2 * k + 1)) % 2 ≠ 0) :
    (bifStateToFin k p).1 = 2 * k + 3 + 3 * ((p.1.1 - (2 * k + 1)) / 2) := by
  dsimp only [bifStateToFin]
  rw [dite_eq_right hi, dite_eq_right hev]

private def bifStateOfFin (k : ℕ) (n : Fin (5 * k + 1)) :
    ExtState (singleBifurcationExtension k).subsysDim :=
  if _hn : n.1 ≤ 2 * k then
    ⟨⟨n.1, by have hlt := n.isLt; omega⟩, ⟨0, Nat.succ_pos _⟩⟩
  else if _hrem : (n.1 - (2 * k + 1)) % 3 = 2 then
    ⟨⟨2 * k + 2 + 2 * ((n.1 - (2 * k + 1)) / 3), by have hlt := n.isLt; omega⟩,
      ⟨0, Nat.succ_pos _⟩⟩
  else
    let i : Fin (4 * k + 1) :=
      ⟨2 * k + 1 + 2 * ((n.1 - (2 * k + 1)) / 3), by have hlt := n.isLt; omega⟩
    ⟨i, ⟨(n.1 - (2 * k + 1)) % 3, by
      have hdim : (singleBifurcationExtension k).subsysDim i = 1 :=
        bifSubsysDim_eq_one_of (by dsimp [i]; omega) (by dsimp [i]; omega)
      omega⟩⟩

private lemma bifStateOfFin_left {k : ℕ} {n : Fin (5 * k + 1)} (hn : n.1 ≤ 2 * k) :
    (bifStateOfFin k n).1.1 = n.1 ∧ (bifStateOfFin k n).2.1 = 0 := by
  have heq :
      bifStateOfFin k n = ⟨⟨n.1, by have hlt := n.isLt; omega⟩, ⟨0, Nat.succ_pos _⟩⟩ := by
    dsimp only [bifStateOfFin]; exact dite_eq_left hn
  rw [heq]; exact ⟨rfl, rfl⟩

private lemma bifStateOfFin_rem2 {k : ℕ} {n : Fin (5 * k + 1)}
    (hn : ¬ n.1 ≤ 2 * k) (hrem : (n.1 - (2 * k + 1)) % 3 = 2) :
    (bifStateOfFin k n).1.1 = 2 * k + 2 + 2 * ((n.1 - (2 * k + 1)) / 3) ∧
      (bifStateOfFin k n).2.1 = 0 := by
  have heq : bifStateOfFin k n =
      ⟨⟨2 * k + 2 + 2 * ((n.1 - (2 * k + 1)) / 3), by have hlt := n.isLt; omega⟩,
        ⟨0, Nat.succ_pos _⟩⟩ := by
    dsimp only [bifStateOfFin]; rw [dite_eq_right hn, dite_eq_left hrem]
  rw [heq]; exact ⟨rfl, rfl⟩

private lemma bifStateOfFin_rem_lt2 {k : ℕ} {n : Fin (5 * k + 1)}
    (hn : ¬ n.1 ≤ 2 * k) (hrem : (n.1 - (2 * k + 1)) % 3 ≠ 2) :
    (bifStateOfFin k n).1.1 = 2 * k + 1 + 2 * ((n.1 - (2 * k + 1)) / 3) ∧
      (bifStateOfFin k n).2.1 = (n.1 - (2 * k + 1)) % 3 := by
  let i : Fin (4 * k + 1) :=
    ⟨2 * k + 1 + 2 * ((n.1 - (2 * k + 1)) / 3), by have hlt := n.isLt; omega⟩
  have hdim : (singleBifurcationExtension k).subsysDim i = 1 :=
    bifSubsysDim_eq_one_of (by dsimp [i]; omega) (by dsimp [i]; omega)
  have heq : bifStateOfFin k n = ⟨i, ⟨(n.1 - (2 * k + 1)) % 3, by omega⟩⟩ := by
    dsimp only [bifStateOfFin]; rw [dite_eq_right hn, dite_eq_right hrem]
  rw [heq]; exact ⟨rfl, rfl⟩

/-- Canonical block-ordered equivalence identifying
`ExtState (singleBifurcationExtension k).subsysDim` with `Fin (5 * k + 1)`: left-branch states
`0 .. 2 * k` followed by the `k` right-branch `3`-state blocks `2 * k + 1 + 3 * m + t`
(`m < k`, `t ∈ {0, 1, 2}`). -/
def bifStateEquiv (k : ℕ) :
    ExtState (singleBifurcationExtension k).subsysDim ≃ Fin (5 * k + 1) where
  toFun := bifStateToFin k
  invFun := bifStateOfFin k
  left_inv p := by
    by_cases hi : p.1.1 ≤ 2 * k
    · have hp0 : p.2.1 = 0 := bifState_snd_eq_zero_of p (by omega)
      have hto := bifStateToFin_left hi
      obtain ⟨h1, h2⟩ := bifStateOfFin_left (n := bifStateToFin k p) (by omega)
      exact bifState_ext (by omega) (by omega)
    · by_cases hev : (p.1.1 - (2 * k + 1)) % 2 = 0
      · have hr : p.2.1 < 2 := bifState_snd_lt_two_of p (by omega) hev
        have hto := bifStateToFin_even hi hev
        obtain ⟨h1, h2⟩ := bifStateOfFin_rem_lt2 (n := bifStateToFin k p) (by omega) (by omega)
        exact bifState_ext (by omega) (by omega)
      · have hp0 : p.2.1 = 0 := bifState_snd_eq_zero_of p (by omega)
        have hto := bifStateToFin_odd hi hev
        obtain ⟨h1, h2⟩ := bifStateOfFin_rem2 (n := bifStateToFin k p) (by omega) (by omega)
        exact bifState_ext (by omega) (by omega)
  right_inv n := by
    apply Fin.ext
    by_cases hn : n.1 ≤ 2 * k
    · obtain ⟨h1, _⟩ := bifStateOfFin_left hn
      rw [bifStateToFin_left (by omega), h1]
    · by_cases hrem : (n.1 - (2 * k + 1)) % 3 = 2
      · obtain ⟨h1, _⟩ := bifStateOfFin_rem2 hn hrem
        rw [bifStateToFin_odd (by omega) (by omega), h1]
        omega
      · obtain ⟨h1, h2⟩ := bifStateOfFin_rem_lt2 hn hrem
        rw [bifStateToFin_even (by omega) (by omega), h1, h2]
        omega

@[simp]
theorem bifStateEquiv_apply (k : ℕ)
    (p : ExtState (singleBifurcationExtension k).subsysDim) :
    (bifStateEquiv k p).1 =
      if p.1.1 ≤ 2 * k then p.1.1
      else if (p.1.1 - (2 * k + 1)) % 2 = 0 then
        2 * k + 1 + 3 * ((p.1.1 - (2 * k + 1)) / 2) + p.2.1
      else 2 * k + 3 + 3 * ((p.1.1 - (2 * k + 1)) / 2) := by
  dsimp only [bifStateEquiv]
  change (bifStateToFin k p).1 = _
  by_cases hi : p.1.1 ≤ 2 * k
  · rw [bifStateToFin_left hi, ite_eq_left hi]
  · by_cases hev : (p.1.1 - (2 * k + 1)) % 2 = 0
    · rw [bifStateToFin_even hi hev, ite_eq_right hi, ite_eq_left hev]
    · rw [bifStateToFin_odd hi hev, ite_eq_right hi, ite_eq_right hev]

theorem bifStateEquiv_left (k : ℕ) {i : Fin (4 * k + 1)} (hi : i.1 ≤ 2 * k)
    (r : Fin ((singleBifurcationExtension k).subsysDim i + 1)) :
    (bifStateEquiv k ⟨i, r⟩).1 = i.1 := by
  rw [bifStateEquiv_apply, ite_eq_left hi]

theorem bifStateEquiv_even0 (k m : ℕ) (hm : m < k) :
    (bifStateEquiv k ⟨⟨2 * k + 1 + 2 * m, by omega⟩, ⟨0, Nat.succ_pos _⟩⟩).1 =
      2 * k + 1 + 3 * m := by
  rw [bifStateEquiv_apply]
  rw [ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; omega)]
  dsimp; omega

theorem bifStateEquiv_even1 (k m : ℕ) (hm : m < k)
    (hr : 1 < (singleBifurcationExtension k).subsysDim ⟨2 * k + 1 + 2 * m, by omega⟩ + 1) :
    (bifStateEquiv k ⟨⟨2 * k + 1 + 2 * m, by omega⟩, ⟨1, hr⟩⟩).1 = 2 * k + 2 + 3 * m := by
  rw [bifStateEquiv_apply]
  rw [ite_eq_right (by dsimp; omega), ite_eq_left (by dsimp; omega)]
  dsimp; omega

theorem bifStateEquiv_odd0 (k m : ℕ) (hm : m < k) :
    (bifStateEquiv k ⟨⟨2 * k + 2 + 2 * m, by omega⟩, ⟨0, Nat.succ_pos _⟩⟩).1 =
      2 * k + 3 + 3 * m := by
  rw [bifStateEquiv_apply]
  rw [ite_eq_right (by dsimp; omega), ite_eq_right (by dsimp; omega)]
  dsimp; omega

private lemma bifStateEquiv_symm_left {k : ℕ} {x : Fin (5 * k + 1)} (hx : x.1 ≤ 2 * k) :
    ((bifStateEquiv k).symm x).1.1 = x.1 ∧ ((bifStateEquiv k).symm x).2.1 = 0 := by
  have hx_lt : x.1 < 4 * k + 1 := by have := x.isLt; omega
  have heq : (bifStateEquiv k).symm x = ⟨⟨x.1, hx_lt⟩, ⟨0, Nat.succ_pos _⟩⟩ :=
    (bifStateEquiv k).symm_apply_eq.mpr
      (Fin.ext (bifStateEquiv_left k (i := ⟨x.1, hx_lt⟩) hx ⟨0, Nat.succ_pos _⟩).symm)
  rw [heq]; exact ⟨rfl, rfl⟩

private lemma bifStateEquiv_symm_rem2 {k : ℕ} {x : Fin (5 * k + 1)}
    (hx : ¬ x.1 ≤ 2 * k) (hrem : (x.1 - (2 * k + 1)) % 3 = 2) :
    ((bifStateEquiv k).symm x).1.1 = 2 * k + 2 + 2 * ((x.1 - (2 * k + 1)) / 3) ∧
      ((bifStateEquiv k).symm x).2.1 = 0 := by
  have hlt := x.isLt
  have hm : (x.1 - (2 * k + 1)) / 3 < k := by omega
  have heq : (bifStateEquiv k).symm x =
      ⟨⟨2 * k + 2 + 2 * ((x.1 - (2 * k + 1)) / 3), by omega⟩, ⟨0, Nat.succ_pos _⟩⟩ :=
    (bifStateEquiv k).symm_apply_eq.mpr
      (Fin.ext (by rw [bifStateEquiv_odd0 k _ hm]; omega))
  rw [heq]; exact ⟨rfl, rfl⟩

private lemma bifStateEquiv_symm_even {k : ℕ} {x : Fin (5 * k + 1)}
    (hx : ¬ x.1 ≤ 2 * k) (hrem : (x.1 - (2 * k + 1)) % 3 ≠ 2) :
    ((bifStateEquiv k).symm x).1.1 = 2 * k + 1 + 2 * ((x.1 - (2 * k + 1)) / 3) ∧
      ((bifStateEquiv k).symm x).2.1 = (x.1 - (2 * k + 1)) % 3 := by
  have hlt := x.isLt
  have hm : (x.1 - (2 * k + 1)) / 3 < k := by omega
  by_cases hr0 : (x.1 - (2 * k + 1)) % 3 = 0
  · have heq : (bifStateEquiv k).symm x =
        ⟨⟨2 * k + 1 + 2 * ((x.1 - (2 * k + 1)) / 3), by omega⟩, ⟨0, Nat.succ_pos _⟩⟩ :=
      (bifStateEquiv k).symm_apply_eq.mpr
        (Fin.ext (by rw [bifStateEquiv_even0 k _ hm]; omega))
    rw [heq]; exact ⟨rfl, hr0.symm⟩
  · have hr1 : (x.1 - (2 * k + 1)) % 3 = 1 := by omega
    have hdim : (singleBifurcationExtension k).subsysDim
        ⟨2 * k + 1 + 2 * ((x.1 - (2 * k + 1)) / 3), by omega⟩ = 1 :=
      bifSubsysDim_eq_one_of (by dsimp; omega) (by dsimp; omega)
    have heq : (bifStateEquiv k).symm x =
        ⟨⟨2 * k + 1 + 2 * ((x.1 - (2 * k + 1)) / 3), by omega⟩, ⟨1, by omega⟩⟩ :=
      (bifStateEquiv k).symm_apply_eq.mpr
        (Fin.ext (by rw [bifStateEquiv_even1 k _ hm]; omega))
    rw [heq]; exact ⟨rfl, hr1.symm⟩

/-- Explicit state matrix `Ā ∈ ℝ^{(5k+1) × (5k+1)}` matching the block partition of
`paper.tex:537–574`: left-branch nilpotent block `A^{(11)}`, coupling `A^{(21)}` at `(2k + 2, 0)`,
and right-branch `3 × 3` block-bidiagonal `A^{(22)}` with `m`-th diagonal block
`[[0, m + 1, 0], [m + 1, 0, 0], [0, 1, 0]]`. -/
noncomputable def bifBarA (k : ℕ) : Matrix (Fin (5 * k + 1)) (Fin (5 * k + 1)) ℝ :=
  Matrix.of fun p q ↦
    if _hp : p.1 ≤ 2 * k then
      if _hq : q.1 ≤ 2 * k then
        if p.1 = q.1 + 1 then 1 else 0
      else 0
    else if _hq : q.1 ≤ 2 * k then
      if p.1 = 2 * k + 2 ∧ q.1 = 0 then 1 else 0
    else
      let mp := (p.1 - (2 * k + 1)) / 3
      let tp := (p.1 - (2 * k + 1)) % 3
      let mq := (q.1 - (2 * k + 1)) / 3
      let tq := (q.1 - (2 * k + 1)) % 3
      if mp = mq then
        if (tp = 0 ∧ tq = 1) ∨ (tp = 1 ∧ tq = 0) then ((mp + 1 : ℕ) : ℝ)
        else if tp = 2 ∧ tq = 1 then 1
        else 0
      else if mp = mq + 1 ∧ tp = 1 ∧ tq = 2 then 1
      else 0

theorem bifBarA_def (k : ℕ) :
    bifBarA k = Matrix.of fun p q ↦
      if p.1 ≤ 2 * k then
        if q.1 ≤ 2 * k then if p.1 = q.1 + 1 then 1 else 0 else 0
      else if q.1 ≤ 2 * k then
        if p.1 = 2 * k + 2 ∧ q.1 = 0 then 1 else 0
      else
        let mp := (p.1 - (2 * k + 1)) / 3
        let tp := (p.1 - (2 * k + 1)) % 3
        let mq := (q.1 - (2 * k + 1)) / 3
        let tq := (q.1 - (2 * k + 1)) % 3
        if mp = mq then
          if (tp = 0 ∧ tq = 1) ∨ (tp = 1 ∧ tq = 0) then ((mp + 1 : ℕ) : ℝ)
          else if tp = 2 ∧ tq = 1 then 1 else 0
        else if mp = mq + 1 ∧ tp = 1 ∧ tq = 2 then 1 else 0 := by
  dsimp [bifBarA]

@[simp]
theorem bifBarA_apply (k : ℕ) (p q : Fin (5 * k + 1)) :
    bifBarA k p q =
      if p.1 ≤ 2 * k then
        if q.1 ≤ 2 * k then if p.1 = q.1 + 1 then 1 else 0 else 0
      else if q.1 ≤ 2 * k then
        if p.1 = 2 * k + 2 ∧ q.1 = 0 then 1 else 0
      else
        let mp := (p.1 - (2 * k + 1)) / 3
        let tp := (p.1 - (2 * k + 1)) % 3
        let mq := (q.1 - (2 * k + 1)) / 3
        let tq := (q.1 - (2 * k + 1)) % 3
        if mp = mq then
          if (tp = 0 ∧ tq = 1) ∨ (tp = 1 ∧ tq = 0) then ((mp + 1 : ℕ) : ℝ)
          else if tp = 2 ∧ tq = 1 then 1 else 0
        else if mp = mq + 1 ∧ tp = 1 ∧ tq = 2 then 1 else 0 := by
  dsimp [bifBarA]

/-- Explicit input matrix `B̄ ∈ ℝ^{(5k+1) × 1}` with a single `1` at root state `0`. -/
def bifBarB (k : ℕ) : Matrix (Fin (5 * k + 1)) (Fin 1) ℝ :=
  Matrix.of fun p _ ↦ if p.1 = 0 then 1 else 0

theorem bifBarB_def (k : ℕ) :
    bifBarB k = Matrix.of fun p _ ↦ if p.1 = 0 then 1 else 0 := by
  dsimp [bifBarB]

@[simp]
theorem bifBarB_apply (k : ℕ) (p : Fin (5 * k + 1)) (s : Fin 1) :
    bifBarB k p s = if p.1 = 0 then 1 else 0 := by
  dsimp [bifBarB]

/-- State coordinate selected by output row `i : Fin (4 * k + 1)` in `bifBarC k`. -/
def bifOutputCol (k : ℕ) (i : Fin (4 * k + 1)) : Fin (5 * k + 1) :=
  ⟨if i.1 ≤ 2 * k then i.1 else i.1 + (i.1 - (2 * k + 1)) / 2 + 1, by
    have hlt := i.isLt; split_ifs <;> omega⟩

@[simp]
theorem bifOutputCol_apply (k : ℕ) (i : Fin (4 * k + 1)) :
    (bifOutputCol k i).1 =
      if i.1 ≤ 2 * k then i.1 else i.1 + (i.1 - (2 * k + 1)) / 2 + 1 := by
  dsimp [bifOutputCol]

theorem bifOutputCol_le {k : ℕ} {i : Fin (4 * k + 1)} (hi : i.1 ≤ 2 * k) :
    (bifOutputCol k i).1 = i.1 := by
  rw [bifOutputCol_apply, ite_eq_left hi]

theorem bifOutputCol_gt {k : ℕ} {i : Fin (4 * k + 1)} (hi : 2 * k + 1 ≤ i.1) :
    (bifOutputCol k i).1 = i.1 + (i.1 - (2 * k + 1)) / 2 + 1 := by
  rw [bifOutputCol_apply, ite_eq_right (by omega)]

/-- Explicit output matrix `C̄ ∈ ℝ^{(4k+1) × (5k+1)}` picking `[1]` on first-order subsystems and
`[0, 1]` on the `k` second-order right-branch subsystems (`paper.tex:559, 573`). -/
def bifBarC (k : ℕ) : Matrix (Fin (4 * k + 1)) (Fin (5 * k + 1)) ℝ :=
  Matrix.of fun i q ↦ if q = bifOutputCol k i then 1 else 0

theorem bifBarC_def (k : ℕ) :
    bifBarC k = Matrix.of fun i q ↦ if q = bifOutputCol k i then 1 else 0 := by
  dsimp [bifBarC]

@[simp]
theorem bifBarC_apply (k : ℕ) (i : Fin (4 * k + 1)) (q : Fin (5 * k + 1)) :
    bifBarC k i q = if q = bifOutputCol k i then 1 else 0 := by
  dsimp [bifBarC]

private lemma bifExt_intraMask_eq (k : ℕ) (i : Fin (4 * k + 1))
    (r c : Fin ((singleBifurcationExtension k).subsysDim i + 1)) :
    (singleBifurcationExtension k).intraMask i r c =
      decide (2 * k + 1 ≤ i.1 ∧ (i.1 - (2 * k + 1)) % 2 = 0) := rfl

private lemma bifExt_interMask_eq (k : ℕ) (i j : Fin (4 * k + 1))
    (r : Fin ((singleBifurcationExtension k).subsysDim i + 1))
    (c : Fin ((singleBifurcationExtension k).subsysDim j + 1)) :
    (singleBifurcationExtension k).interMask i j r c =
      if j.1 < 2 * k ∧ i.1 = j.1 + 1 then true
      else if j.1 = 0 ∧ i.1 = 2 * k + 1 then decide (r.1 = 1 ∧ c.1 = 0)
      else if 2 * k + 1 ≤ j.1 ∧ (j.1 - (2 * k + 1)) % 2 = 0 ∧ i.1 = j.1 + 1 then
        decide (r.1 = 0 ∧ c.1 = 1)
      else if 2 * k + 1 ≤ j.1 ∧ (j.1 - (2 * k + 1)) % 2 = 1 ∧ i.1 = j.1 + 1 then
        decide (r.1 = 1 ∧ c.1 = 0)
      else false := rfl

private lemma bifExt_inMask_eq (k : ℕ) (i : Fin (4 * k + 1)) (s : Fin 1)
    (r : Fin ((singleBifurcationExtension k).subsysDim i + 1)) :
    (singleBifurcationExtension k).inMask i s r = decide (i.1 = 0) := rfl

private lemma bifExt_cSpec_eq (k : ℕ) (i : Fin (4 * k + 1)) :
    ((singleBifurcationExtension k).toStructuredSystem (singleBifurcationNetwork k)).cSpec i =
      if (singleBifurcationExtension k).subsysDim i = 0 then
        OutputRowSpec.fixed fun q ↦ if i = q.1 then 1 else 0
      else OutputRowSpec.structured fun q ↦ decide (i = q.1) := rfl

private lemma bifBarA_aMask_true {k : ℕ} {u v : Fin (5 * k + 1)} (hne : bifBarA k u v ≠ 0) :
    ((singleBifurcationExtension k).toStructuredSystem (singleBifurcationNetwork k)).aMask
      ((bifStateEquiv k).symm u) ((bifStateEquiv k).symm v) = true := by
  let p := (bifStateEquiv k).symm u
  let q := (bifStateEquiv k).symm v
  have hu_lt : u.1 < 5 * k + 1 := u.isLt
  have hv_lt : v.1 < 5 * k + 1 := v.isLt
  change (if h : p.1 = q.1 then
      (singleBifurcationExtension k).isHetero p.1 &&
        (singleBifurcationExtension k).intraMask p.1 p.2 (h ▸ q.2)
    else
      (singleBifurcationNetwork k).adj q.1 p.1 &&
        (singleBifurcationExtension k).interMask p.1 q.1 p.2 q.2) = true
  rw [bifBarA_apply] at hne
  by_cases hu : u.1 ≤ 2 * k
  · by_cases hv : v.1 ≤ 2 * k
    · rw [ite_eq_left hu, ite_eq_left hv] at hne
      have huv : u.1 = v.1 + 1 := by by_contra h; exact hne (ite_eq_right h)
      obtain ⟨hp1, _⟩ : p.1.1 = u.1 ∧ p.2.1 = 0 := bifStateEquiv_symm_left hu
      obtain ⟨hq1, _⟩ : q.1.1 = v.1 ∧ q.2.1 = 0 := bifStateEquiv_symm_left hv
      have hpq : p.1 ≠ q.1 := fun h ↦ by have := congrArg Fin.val h; omega
      rw [dite_eq_right hpq, Bool.and_eq_true]
      refine ⟨(singleBifurcationNetwork_adj_iff k q.1 p.1).mpr (Or.inl ⟨by omega, by omega⟩), ?_⟩
      rw [bifExt_interMask_eq]
      exact ite_eq_left ⟨by omega, by omega⟩
    · rw [ite_eq_left hu, ite_eq_right hv] at hne
      exact (hne rfl).elim
  · by_cases hv : v.1 ≤ 2 * k
    · rw [ite_eq_right hu, ite_eq_left hv] at hne
      have h21 : u.1 = 2 * k + 2 ∧ v.1 = 0 := by by_contra h; exact hne (ite_eq_right h)
      obtain ⟨hp1, hp2⟩ :
          p.1.1 = 2 * k + 1 + 2 * ((u.1 - (2 * k + 1)) / 3) ∧
            p.2.1 = (u.1 - (2 * k + 1)) % 3 := bifStateEquiv_symm_even hu (by omega)
      obtain ⟨hq1, hq2⟩ : q.1.1 = v.1 ∧ q.2.1 = 0 := bifStateEquiv_symm_left hv
      have hpq : p.1 ≠ q.1 := fun h ↦ by have := congrArg Fin.val h; omega
      rw [dite_eq_right hpq, Bool.and_eq_true]
      refine ⟨(singleBifurcationNetwork_adj_iff k q.1 p.1).mpr
        (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩)), ?_⟩
      rw [bifExt_interMask_eq]
      rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩, decide_eq_true_eq]
      exact ⟨by omega, hq2⟩
    · rw [ite_eq_right hu, ite_eq_right hv] at hne
      dsimp only at hne
      by_cases hmp : (u.1 - (2 * k + 1)) / 3 = (v.1 - (2 * k + 1)) / 3
      · rw [ite_eq_left hmp] at hne
        by_cases hpair : ((u.1 - (2 * k + 1)) % 3 = 0 ∧ (v.1 - (2 * k + 1)) % 3 = 1) ∨
            ((u.1 - (2 * k + 1)) % 3 = 1 ∧ (v.1 - (2 * k + 1)) % 3 = 0)
        · obtain ⟨hp1, _⟩ :
              p.1.1 = 2 * k + 1 + 2 * ((u.1 - (2 * k + 1)) / 3) ∧
                p.2.1 = (u.1 - (2 * k + 1)) % 3 := bifStateEquiv_symm_even hu (by omega)
          obtain ⟨hq1, _⟩ :
              q.1.1 = 2 * k + 1 + 2 * ((v.1 - (2 * k + 1)) / 3) ∧
                q.2.1 = (v.1 - (2 * k + 1)) % 3 := bifStateEquiv_symm_even hv (by omega)
          have hpq : p.1 = q.1 := Fin.ext (by omega)
          rw [dite_eq_left hpq, Bool.and_eq_true, bifExt_isHetero_eq, bifExt_intraMask_eq]
          exact ⟨decide_eq_true ⟨by omega, by omega⟩, decide_eq_true ⟨by omega, by omega⟩⟩
        · rw [ite_eq_right hpair] at hne
          have h21' : (u.1 - (2 * k + 1)) % 3 = 2 ∧ (v.1 - (2 * k + 1)) % 3 = 1 := by
            by_contra h; exact hne (ite_eq_right h)
          obtain ⟨hp1, hp2⟩ :
              p.1.1 = 2 * k + 2 + 2 * ((u.1 - (2 * k + 1)) / 3) ∧ p.2.1 = 0 :=
            bifStateEquiv_symm_rem2 hu h21'.1
          obtain ⟨hq1, hq2⟩ :
              q.1.1 = 2 * k + 1 + 2 * ((v.1 - (2 * k + 1)) / 3) ∧
                q.2.1 = (v.1 - (2 * k + 1)) % 3 := bifStateEquiv_symm_even hv (by omega)
          have hpq : p.1 ≠ q.1 := fun h ↦ by have := congrArg Fin.val h; omega
          rw [dite_eq_right hpq, Bool.and_eq_true]
          refine ⟨(singleBifurcationNetwork_adj_iff k q.1 p.1).mpr
            (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)), ?_⟩
          rw [bifExt_interMask_eq]
          rw [ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left ⟨by omega, by omega, by omega⟩, decide_eq_true_eq]
          exact ⟨hp2, by omega⟩
      · rw [ite_eq_right hmp] at hne
        have hsub : (u.1 - (2 * k + 1)) / 3 = (v.1 - (2 * k + 1)) / 3 + 1 ∧
            (u.1 - (2 * k + 1)) % 3 = 1 ∧ (v.1 - (2 * k + 1)) % 3 = 2 := by
          by_contra h; exact hne (ite_eq_right h)
        obtain ⟨hp1, hp2⟩ :
            p.1.1 = 2 * k + 1 + 2 * ((u.1 - (2 * k + 1)) / 3) ∧
              p.2.1 = (u.1 - (2 * k + 1)) % 3 := bifStateEquiv_symm_even hu (by omega)
        obtain ⟨hq1, hq2⟩ :
            q.1.1 = 2 * k + 2 + 2 * ((v.1 - (2 * k + 1)) / 3) ∧ q.2.1 = 0 :=
          bifStateEquiv_symm_rem2 hv hsub.2.2
        have hpq : p.1 ≠ q.1 := fun h ↦ by have := congrArg Fin.val h; omega
        rw [dite_eq_right hpq, Bool.and_eq_true]
        refine ⟨(singleBifurcationNetwork_adj_iff k q.1 p.1).mpr
          (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)), ?_⟩
        rw [bifExt_interMask_eq]
        rw [ite_eq_right (by omega), ite_eq_right (by omega),
          ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega, by omega⟩,
          decide_eq_true_eq]
        exact ⟨by omega, hq2⟩

private lemma bifStateEquiv_bifOutputCol {k : ℕ} (i : Fin (4 * k + 1)) :
    bifStateEquiv k ⟨i, ⟨(singleBifurcationExtension k).subsysDim i, Nat.lt_succ_self _⟩⟩ =
      bifOutputCol k i := by
  have hi_lt : i.1 < 4 * k + 1 := i.isLt
  apply Fin.ext
  by_cases hi : i.1 ≤ 2 * k
  · rw [bifStateEquiv_left k hi, bifOutputCol_le hi]
  · rw [bifOutputCol_gt (by omega)]
    have hm_lt : (i.1 - (2 * k + 1)) / 2 < k := by omega
    by_cases hev : (i.1 - (2 * k + 1)) % 2 = 0
    · have hi_val : i.1 = 2 * k + 1 + 2 * ((i.1 - (2 * k + 1)) / 2) := by omega
      have hdim : (singleBifurcationExtension k).subsysDim i = 1 :=
        bifSubsysDim_eq_one_of (by omega) hev
      have hdim' : (singleBifurcationExtension k).subsysDim
          ⟨2 * k + 1 + 2 * ((i.1 - (2 * k + 1)) / 2), by omega⟩ = 1 :=
        bifSubsysDim_eq_one_of (by dsimp; omega) (by dsimp; omega)
      have heq : (⟨i, ⟨(singleBifurcationExtension k).subsysDim i, Nat.lt_succ_self _⟩⟩ :
          ExtState (singleBifurcationExtension k).subsysDim) =
          ⟨⟨2 * k + 1 + 2 * ((i.1 - (2 * k + 1)) / 2), by omega⟩, ⟨1, by omega⟩⟩ :=
        bifState_ext hi_val hdim
      rw [heq, bifStateEquiv_even1 k ((i.1 - (2 * k + 1)) / 2) hm_lt]
      omega
    · have hi_val : i.1 = 2 * k + 2 + 2 * ((i.1 - (2 * k + 1)) / 2) := by omega
      have hdim : (singleBifurcationExtension k).subsysDim i = 0 :=
        bifSubsysDim_eq_zero_of (by omega)
      have heq : (⟨i, ⟨(singleBifurcationExtension k).subsysDim i, Nat.lt_succ_self _⟩⟩ :
          ExtState (singleBifurcationExtension k).subsysDim) =
          ⟨⟨2 * k + 2 + 2 * ((i.1 - (2 * k + 1)) / 2), by omega⟩, ⟨0, Nat.succ_pos _⟩⟩ :=
        bifState_ext hi_val hdim
      rw [heq, bifStateEquiv_odd0 k ((i.1 - (2 * k + 1)) / 2) hm_lt]
      omega

/-- Reindexing `(bifBarA k, bifBarB k, bifBarC k)` by `(bifStateEquiv k).symm` produces an
admissible full realization of `(singleBifurcationExtension k).toStructuredSystem
(singleBifurcationNetwork k)`. -/
theorem bifBar_isRealization (k : ℕ) :
    ((singleBifurcationExtension k).toStructuredSystem
      (singleBifurcationNetwork k)).IsFullRealization
        (Matrix.reindex (bifStateEquiv k).symm (bifStateEquiv k).symm (bifBarA k))
        (Matrix.reindex (bifStateEquiv k).symm (Equiv.refl _) (bifBarB k))
        (Matrix.reindex (Equiv.refl _) (bifStateEquiv k).symm (bifBarC k)) := by
  let sys := (singleBifurcationExtension k).toStructuredSystem (singleBifurcationNetwork k)
  let e := bifStateEquiv k
  refine ⟨⟨fun p q hmask ↦ ?_, fun p s hmask ↦ ?_⟩, fun i ↦ ?_⟩
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm]
    by_contra hne
    have htrue := bifBarA_aMask_true hne
    rw [e.symm_apply_apply, e.symm_apply_apply] at htrue
    exact Bool.false_ne_true (hmask.symm.trans htrue)
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
      Equiv.symm_symm, bifBarB_apply]
    by_cases hp0 : (e p).1 = 0
    · exfalso
      have hp_eq : p = ⟨⟨0, by omega⟩, ⟨0, Nat.succ_pos _⟩⟩ :=
        e.injective (Fin.ext (by rw [hp0, bifStateEquiv_left k (Nat.zero_le _)]))
      have hb : sys.bMask p s = true := by
        change (singleBifurcationNetwork k).inputAdj s p.1 &&
          (singleBifurcationExtension k).inMask p.1 s p.2 = true
        rw [singleBifurcationNetwork_inputAdj, bifExt_inMask_eq, hp_eq]
        rfl
      exact Bool.false_ne_true (hmask.symm.trans hb)
    · exact ite_eq_right hp0
  · simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.refl_symm,
      Equiv.refl_apply, Equiv.symm_symm]
    rw [bifExt_cSpec_eq]
    split_ifs with hdim <;> dsimp only
    · intro q
      simp only [bifBarC_apply, ← bifStateEquiv_bifOutputCol i,
        (bifStateEquiv k).apply_eq_iff_eq]
      by_cases hiq : i = q.1
      · have hdimq : (singleBifurcationExtension k).subsysDim q.1 = 0 := hiq ▸ hdim
        have hq0 : q.2.1 = (singleBifurcationExtension k).subsysDim i := by
          have hlt := q.2.isLt
          omega
        have hqeq :
            q = ⟨i, ⟨(singleBifurcationExtension k).subsysDim i, Nat.lt_succ_self _⟩⟩ :=
          bifState_ext (congrArg Fin.val hiq.symm) hq0
        rw [hqeq]
        simp
      · have hqne :
            q ≠ ⟨i, ⟨(singleBifurcationExtension k).subsysDim i, Nat.lt_succ_self _⟩⟩ :=
          fun h ↦ hiq (congrArg (·.1) h).symm
        simp [hqne, hiq]
    · intro q hmq
      have hiq : i ≠ q.1 := by simpa using hmq
      simp only [bifBarC_apply, ← bifStateEquiv_bifOutputCol i,
        (bifStateEquiv k).apply_eq_iff_eq]
      have hqne :
          q ≠ ⟨i, ⟨(singleBifurcationExtension k).subsysDim i, Nat.lt_succ_self _⟩⟩ :=
        fun h ↦ hiq (congrArg (·.1) h).symm
      simp [hqne]

/-- Equivalence `Fin 1 ⊕ Fin (5 * k + 1) ≃ Fin (5 * k + 2)` mapping `Sum.inl 0` to `0` and
`Sum.inr j` to `j + 1`. -/
def bifColEquiv (k : ℕ) : Fin 1 ⊕ Fin (5 * k + 1) ≃ Fin (5 * k + 2) where
  toFun
    | .inl _ => 0
    | .inr j => ⟨j.1 + 1, by have := j.isLt; omega⟩
  invFun c := if _hc : c.1 = 0 then .inl 0 else .inr ⟨c.1 - 1, by have := c.isLt; omega⟩
  left_inv x := by
    rcases x with i | j
    · simp [Subsingleton.elim i 0]
    · simp
  right_inv c := by
    dsimp only
    by_cases hc : c.1 = 0
    · rw [dite_eq_left hc]; exact Fin.ext hc.symm
    · rw [dite_eq_right hc]; exact Fin.ext (by dsimp; omega)

@[simp]
theorem bifColEquiv_inl (k : ℕ) (s : Fin 1) : bifColEquiv k (.inl s) = 0 := by
  dsimp [bifColEquiv]

@[simp]
theorem bifColEquiv_inr (k : ℕ) (j : Fin (5 * k + 1)) :
    (bifColEquiv k (.inr j)).1 = j.1 + 1 := by
  dsimp [bifColEquiv]

/-- Flattened PBH test matrix `C̄ [B̄  Ā] ∈ ℝ^{(4k+1) × (5k+2)}`, with column `0` given by `C̄ B̄`
and columns `1 .. 5 * k + 1` given by `C̄ Ā`. -/
noncomputable def bifPBHMatrix (k : ℕ) : Matrix (Fin (4 * k + 1)) (Fin (5 * k + 2)) ℝ :=
  Matrix.reindex (Equiv.refl _) (bifColEquiv k)
    (bifBarC k * Matrix.fromCols (bifBarB k) (bifBarA k))

theorem bifPBHMatrix_def (k : ℕ) :
    bifPBHMatrix k =
      Matrix.reindex (Equiv.refl _) (bifColEquiv k)
        (bifBarC k * Matrix.fromCols (bifBarB k) (bifBarA k)) := by
  dsimp [bifPBHMatrix]

private lemma bifBarC_mul_apply {α : Type*} (k : ℕ) (M : Matrix (Fin (5 * k + 1)) α ℝ)
    (r : Fin (4 * k + 1)) (c : α) :
    (bifBarC k * M) r c = M (bifOutputCol k r) c := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (bifOutputCol k r)]
  · simp
  · intro q _ hq
    simp [hq]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

theorem bifPBHMatrix_col_zero (k : ℕ) (r : Fin (4 * k + 1)) :
    bifPBHMatrix k r 0 = if r.1 = 0 then 1 else 0 := by
  rw [bifPBHMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hsymm : (bifColEquiv k).symm 0 = .inl 0 :=
    (bifColEquiv k).symm_apply_eq.mpr (bifColEquiv_inl k 0).symm
  rw [Equiv.refl_symm, Equiv.coe_refl, id_eq, hsymm, bifBarC_mul_apply,
    Matrix.fromCols_apply_inl, bifBarB_apply]
  by_cases hr0 : r.1 = 0
  · rw [ite_eq_left hr0, ite_eq_left (by rw [bifOutputCol_le (by omega), hr0])]
  · rw [ite_eq_right hr0, ite_eq_right]
    by_cases hle : r.1 ≤ 2 * k
    · rw [bifOutputCol_le hle]; exact hr0
    · rw [bifOutputCol_gt (by omega)]; omega

theorem bifPBHMatrix_col_succ (k : ℕ) (r : Fin (4 * k + 1)) (j : Fin (5 * k + 1)) :
    bifPBHMatrix k r ⟨j.1 + 1, by omega⟩ = bifBarA k (bifOutputCol k r) j := by
  rw [bifPBHMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply]
  have hsymm : (bifColEquiv k).symm ⟨j.1 + 1, by omega⟩ = .inr j :=
    (bifColEquiv k).symm_apply_eq.mpr (Fin.ext (bifColEquiv_inr k j).symm)
  rw [Equiv.refl_symm, Equiv.coe_refl, id_eq, hsymm, bifBarC_mul_apply,
    Matrix.fromCols_apply_inr]

private lemma bifPBHMatrix_col_of_pos {k : ℕ} (r : Fin (4 * k + 1)) {c : Fin (5 * k + 2)}
    (hc : 1 ≤ c.1) :
    bifPBHMatrix k r c = bifBarA k (bifOutputCol k r) ⟨c.1 - 1, by have := c.isLt; omega⟩ := by
  have hlt : c.1 < 5 * k + 2 := c.isLt
  have hc_eq : c = ⟨(⟨c.1 - 1, by omega⟩ : Fin (5 * k + 1)).1 + 1, by omega⟩ :=
    Fin.ext (by dsimp; omega)
  calc bifPBHMatrix k r c
      = bifPBHMatrix k r ⟨(⟨c.1 - 1, by omega⟩ : Fin (5 * k + 1)).1 + 1, by omega⟩ :=
          congrArg (bifPBHMatrix k r) hc_eq
    _ = bifBarA k (bifOutputCol k r) ⟨c.1 - 1, by omega⟩ := bifPBHMatrix_col_succ k r _

end BifurcationRealization

/-! ### 4. Proposition 4 (`paper.tex:586`) Erratum Witness and Sharp Repair -/

section Prop4ErratumAndRepair

/-- Columns deleted in the proof of Proposition 4 (`paper.tex:586`): 1-based positions
`h + 2 + 3 * m` for `m ∈ {0, …, h / 2 - 1}`, i.e., 0-based `2 * k + 1 + 3 * m` for `m < k`. -/
def bifPaperDeletedCols (k : ℕ) : Finset (Fin (5 * k + 2)) :=
  Finset.univ.image fun m : Fin k ↦ ⟨2 * k + 1 + 3 * m.1, by have := m.isLt; omega⟩

theorem bifPaperDeletedCols_def (k : ℕ) :
    bifPaperDeletedCols k =
      Finset.univ.image fun m : Fin k ↦ ⟨2 * k + 1 + 3 * m.1, by omega⟩ := by
  dsimp [bifPaperDeletedCols]

theorem bifPaperDeletedCols_card (k : ℕ) : (bifPaperDeletedCols k).card = k := by
  rw [bifPaperDeletedCols_def, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Fin.ext (by have := Fin.mk.inj hab; omega)

/-- Erratum witness (`paper.tex:586`): deleting `bifPaperDeletedCols k` from `Fin (5 * k + 2)`
leaves `4 * k + 2` columns rather than `2 * h + 1 = 4 * k + 1`. -/
theorem bifDeletedCols_paper_card (k : ℕ) :
    (Finset.univ \ bifPaperDeletedCols k).card = 4 * k + 2 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    bifPaperDeletedCols_card]
  omega

/-- The column count remaining after deleting `bifPaperDeletedCols k` is strictly distinct from
`4 * k + 1` (`2 * h + 1`), so the resulting submatrix is not square. -/
theorem bifDeletedCols_paper_ne (k : ℕ) :
    (Finset.univ \ bifPaperDeletedCols k).card ≠ 4 * k + 1 := by
  rw [bifDeletedCols_paper_card]; omega

/-- For `1 ≤ k`, the terminal column `5 * k + 1` (1-based `5 * k + 2 = h + 2 + 3 * (h / 2)`)
is not deleted by `bifPaperDeletedCols k`. -/
theorem bifPBHMatrix_lastCol_not_deleted (k : ℕ) (_hk : 1 ≤ k) :
    (⟨5 * k + 1, by omega⟩ : Fin (5 * k + 2)) ∈ Finset.univ \ bifPaperDeletedCols k := by
  simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, bifPaperDeletedCols_def,
    Finset.mem_image]
  rintro ⟨m, hm⟩
  have hm_lt := m.isLt
  have hval := congrArg Fin.val hm
  dsimp at hval
  omega

/-- For `1 ≤ k`, every entry in the undeleted terminal column `5 * k + 1` of `bifPBHMatrix k`
is `0`. -/
theorem bifPBHMatrix_lastCol_zero (k : ℕ) (hk : 1 ≤ k) :
    ∀ r : Fin (4 * k + 1), bifPBHMatrix k r ⟨5 * k + 1, by omega⟩ = 0 := by
  intro r
  rw [bifPBHMatrix_col_of_pos r (by dsimp; omega), bifBarA_apply]
  have hp_lt := (bifOutputCol k r).isLt
  have hnq : ¬ (⟨(5 * k + 1) - 1, by omega⟩ : Fin (5 * k + 1)).1 ≤ 2 * k := by dsimp; omega
  by_cases hp : (bifOutputCol k r).1 ≤ 2 * k
  · rw [ite_eq_left hp, ite_eq_right hnq]
  · rw [ite_eq_right hp, ite_eq_right hnq]
    dsimp only
    have hmp_lt : ((bifOutputCol k r).1 - (2 * k + 1)) / 3 < k := by omega
    have hmq_eq : (5 * k + 1 - 1 - (2 * k + 1)) / 3 = k - 1 := by omega
    have htq_eq : (5 * k + 1 - 1 - (2 * k + 1)) % 3 = 2 := by omega
    split_ifs <;> first | rfl | omega

/-- Concrete `k = 1` (`h = 2`) erratum witness: deleting 1-based column `4` (0-based `3`) from the
`5 × 7` PBH matrix leaves `6 ≠ 5` columns. -/
theorem bifPBHMatrix_one_paper_card :
    (Finset.univ \ bifPaperDeletedCols 1).card = 6 ∧
      (Finset.univ \ bifPaperDeletedCols 1).card ≠ 5 :=
  ⟨bifDeletedCols_paper_card 1, bifDeletedCols_paper_ne 1⟩

/-- Concrete `k = 1` (`h = 2`) erratum witness: column `6` (1-based `7`) is undeleted and
identically zero in `bifPBHMatrix 1`. -/
theorem bifPBHMatrix_one_lastCol_zero :
    (6 : Fin 7) ∈ Finset.univ \ bifPaperDeletedCols 1 ∧
      ∀ r : Fin 5, bifPBHMatrix 1 r 6 = 0 :=
  ⟨bifPBHMatrix_lastCol_not_deleted 1 le_rfl, bifPBHMatrix_lastCol_zero 1 le_rfl⟩

/-- Sharp repair: deleted column set `m ≤ k` (`k + 1` columns at 1-based positions `h + 2 + 3 * m`,
0-based `2 * k + 1 + 3 * m` for `m ∈ Fin (k + 1)`). -/
def bifRepairedDeletedCols (k : ℕ) : Finset (Fin (5 * k + 2)) :=
  Finset.univ.image fun m : Fin (k + 1) ↦ ⟨2 * k + 1 + 3 * m.1, by have := m.isLt; omega⟩

theorem bifRepairedDeletedCols_def (k : ℕ) :
    bifRepairedDeletedCols k =
      Finset.univ.image fun m : Fin (k + 1) ↦ ⟨2 * k + 1 + 3 * m.1, by omega⟩ := by
  dsimp [bifRepairedDeletedCols]

theorem bifRepairedDeletedCols_card (k : ℕ) : (bifRepairedDeletedCols k).card = k + 1 := by
  rw [bifRepairedDeletedCols_def, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Fin.ext (by have := Fin.mk.inj hab; omega)

/-- Deleting the `k + 1` columns `bifRepairedDeletedCols k` leaves exactly `4 * k + 1 = 2 * h + 1`
columns. -/
theorem bifRepairedKeptCols_card (k : ℕ) :
    (Finset.univ \ bifRepairedDeletedCols k).card = 4 * k + 1 := by
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    bifRepairedDeletedCols_card]
  omega

/-- Canonical order-preserving embedding selecting the `4 * k + 1` remaining columns after
deleting `bifRepairedDeletedCols k`. -/
def bifRepairedKeptCol (k : ℕ) : Fin (4 * k + 1) ↪o Fin (5 * k + 2) :=
  (Finset.univ \ bifRepairedDeletedCols k).orderEmbOfFin (bifRepairedKeptCols_card k)

theorem bifRepairedKeptCol_mem (k : ℕ) (j : Fin (4 * k + 1)) :
    bifRepairedKeptCol k j ∈ Finset.univ \ bifRepairedDeletedCols k :=
  Finset.orderEmbOfFin_mem _ (bifRepairedKeptCols_card k) j

theorem bifRepairedKeptCol_val (k : ℕ) (j : Fin (4 * k + 1)) :
    (bifRepairedKeptCol k j).1 =
      if j.1 ≤ 2 * k then j.1 else j.1 + (j.1 - (2 * k + 1)) / 2 + 1 := by
  let f : Fin (4 * k + 1) → Fin (5 * k + 2) := fun x ↦
    ⟨if x.1 ≤ 2 * k then x.1 else x.1 + (x.1 - (2 * k + 1)) / 2 + 1,
      by have hx_lt := x.isLt; split_ifs <;> omega⟩
  have hmem : ∀ x, f x ∈ Finset.univ \ bifRepairedDeletedCols k := by
    intro x
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, bifRepairedDeletedCols_def,
      Finset.mem_image]
    rintro ⟨m, hm⟩
    have hm_lt := m.isLt
    have hval := congrArg Fin.val hm
    dsimp only [f] at hval
    by_cases hx : x.1 ≤ 2 * k
    · rw [ite_eq_left hx] at hval; omega
    · rw [ite_eq_right hx] at hval; omega
  have hmono : StrictMono f := by
    intro a b hab
    have hab' : a.1 < b.1 := hab
    change (f a).1 < (f b).1
    dsimp only [f]
    split_ifs <;> omega
  have huniq : f = bifRepairedKeptCol k :=
    Finset.orderEmbOfFin_unique (bifRepairedKeptCols_card k) hmem hmono
  exact congrArg Fin.val (congrFun huniq.symm j)

/-- Repaired square `(4 * k + 1) × (4 * k + 1)` submatrix `T` obtained by deleting
`bifRepairedDeletedCols k` from `bifPBHMatrix k`. -/
noncomputable def bifRepairedSubmatrix (k : ℕ) :
    Matrix (Fin (4 * k + 1)) (Fin (4 * k + 1)) ℝ :=
  (bifPBHMatrix k).submatrix id (bifRepairedKeptCol k)

theorem bifRepairedSubmatrix_def (k : ℕ) :
    bifRepairedSubmatrix k = (bifPBHMatrix k).submatrix id (bifRepairedKeptCol k) := by
  dsimp [bifRepairedSubmatrix]

@[simp]
theorem bifRepairedSubmatrix_apply (k : ℕ) (r c : Fin (4 * k + 1)) :
    bifRepairedSubmatrix k r c = bifPBHMatrix k r (bifRepairedKeptCol k c) := by
  dsimp [bifRepairedSubmatrix]

private lemma bifRepairedSubmatrix_entry_of_pos {k : ℕ} (r c : Fin (4 * k + 1))
    (hc : 1 ≤ c.1) :
    bifRepairedSubmatrix k r c =
      bifBarA k (bifOutputCol k r)
        ⟨(bifRepairedKeptCol k c).1 - 1, by
          have hlt := (bifRepairedKeptCol k c).isLt; omega⟩ := by
  have hkept := bifRepairedKeptCol_val k c
  have hpos : 1 ≤ (bifRepairedKeptCol k c).1 := by split_ifs at hkept <;> omega
  rw [bifRepairedSubmatrix_apply, bifPBHMatrix_col_of_pos r hpos]

/-- The repaired square submatrix `bifRepairedSubmatrix k` is lower triangular. -/
theorem bifRepairedSubmatrix_isLowerTriangular (k : ℕ) :
    (bifRepairedSubmatrix k).IsLowerTriangular := by
  intro r c hrc
  have hr_lt : r.1 < 4 * k + 1 := r.isLt
  have hc_lt : c.1 < 4 * k + 1 := c.isLt
  have hlt : r.1 < c.1 := hrc
  have hc0 : 1 ≤ c.1 := by omega
  rw [bifRepairedSubmatrix_entry_of_pos r c hc0, bifBarA_apply]
  have hkept := bifRepairedKeptCol_val k c
  by_cases hcL : c.1 ≤ 2 * k
  · have hcol : (bifRepairedKeptCol k c).1 - 1 = c.1 - 1 := by rw [hkept, ite_eq_left hcL]
    have hrow : (bifOutputCol k r).1 = r.1 := bifOutputCol_le (by omega)
    have hp : (bifOutputCol k r).1 ≤ 2 * k := by omega
    have hq : (⟨(bifRepairedKeptCol k c).1 - 1, by
        have := (bifRepairedKeptCol k c).isLt; omega⟩ : Fin (5 * k + 1)).1 ≤ 2 * k := by
      dsimp; omega
    have hne : (bifOutputCol k r).1 ≠ (⟨(bifRepairedKeptCol k c).1 - 1, by
        have := (bifRepairedKeptCol k c).isLt; omega⟩ : Fin (5 * k + 1)).1 + 1 := by
      dsimp; omega
    rw [ite_eq_left hp, ite_eq_left hq, ite_eq_right hne]
  · have hcol : (bifRepairedKeptCol k c).1 - 1 = c.1 + (c.1 - (2 * k + 1)) / 2 := by
      rw [hkept, ite_eq_right hcL]; omega
    have hnq : ¬ (⟨(bifRepairedKeptCol k c).1 - 1, by
        have := (bifRepairedKeptCol k c).isLt; omega⟩ : Fin (5 * k + 1)).1 ≤ 2 * k := by
      dsimp; omega
    by_cases hrL : r.1 ≤ 2 * k
    · have hrow : (bifOutputCol k r).1 = r.1 := bifOutputCol_le hrL
      rw [ite_eq_left (by omega), ite_eq_right hnq]
    · have hrow : (bifOutputCol k r).1 = r.1 + (r.1 - (2 * k + 1)) / 2 + 1 :=
        bifOutputCol_gt (by omega)
      have hnp : ¬ (bifOutputCol k r).1 ≤ 2 * k := by omega
      rw [ite_eq_right hnp, ite_eq_right hnq]
      dsimp only
      have hmp : ((bifOutputCol k r).1 - (2 * k + 1)) / 3 = (r.1 - (2 * k + 1)) / 2 := by omega
      have htp : ((bifOutputCol k r).1 - (2 * k + 1)) % 3 = (r.1 - (2 * k + 1)) % 2 + 1 := by
        omega
      have hmq : ((bifRepairedKeptCol k c).1 - 1 - (2 * k + 1)) / 3 =
          (c.1 - (2 * k + 1)) / 2 := by omega
      have htq : ((bifRepairedKeptCol k c).1 - 1 - (2 * k + 1)) % 3 =
          (c.1 - (2 * k + 1)) % 2 := by omega
      split_ifs <;> first | rfl | omega

/-- Every diagonal entry of `bifRepairedSubmatrix k` is nonzero (`1` or `m + 1`). -/
theorem bifRepairedSubmatrix_diag_ne_zero (k : ℕ) (i : Fin (4 * k + 1)) :
    (bifRepairedSubmatrix k).diag i ≠ 0 := by
  rw [Matrix.diag_apply]
  by_cases hi0 : i.1 = 0
  · have hi_eq : i = 0 := Fin.ext hi0
    have hkept0 : bifRepairedKeptCol k 0 = 0 := Fin.ext (by rw [bifRepairedKeptCol_val]; simp)
    rw [hi_eq, bifRepairedSubmatrix_apply, hkept0, bifPBHMatrix_col_zero]
    simp
  · have hi_lt : i.1 < 4 * k + 1 := i.isLt
    rw [bifRepairedSubmatrix_entry_of_pos i i (Nat.pos_of_ne_zero hi0), bifBarA_apply]
    have hkept := bifRepairedKeptCol_val k i
    by_cases hiL : i.1 ≤ 2 * k
    · have hrow : (bifOutputCol k i).1 = i.1 := bifOutputCol_le hiL
      have hcol : (bifRepairedKeptCol k i).1 - 1 = i.1 - 1 := by rw [hkept, ite_eq_left hiL]
      have hp : (bifOutputCol k i).1 ≤ 2 * k := by omega
      have hq : (⟨(bifRepairedKeptCol k i).1 - 1, by
          have := (bifRepairedKeptCol k i).isLt; omega⟩ : Fin (5 * k + 1)).1 ≤ 2 * k := by
        dsimp; omega
      have heq : (bifOutputCol k i).1 = (⟨(bifRepairedKeptCol k i).1 - 1, by
          have := (bifRepairedKeptCol k i).isLt; omega⟩ : Fin (5 * k + 1)).1 + 1 := by
        dsimp; omega
      rw [ite_eq_left hp, ite_eq_left hq, ite_eq_left heq]
      exact one_ne_zero
    · have hrow : (bifOutputCol k i).1 = i.1 + (i.1 - (2 * k + 1)) / 2 + 1 :=
        bifOutputCol_gt (by omega)
      have hcol : (bifRepairedKeptCol k i).1 - 1 = i.1 + (i.1 - (2 * k + 1)) / 2 := by
        rw [hkept, ite_eq_right hiL]; omega
      have hnp : ¬ (bifOutputCol k i).1 ≤ 2 * k := by omega
      have hnq : ¬ (⟨(bifRepairedKeptCol k i).1 - 1, by
          have := (bifRepairedKeptCol k i).isLt; omega⟩ : Fin (5 * k + 1)).1 ≤ 2 * k := by
        dsimp; omega
      rw [ite_eq_right hnp, ite_eq_right hnq]
      dsimp only
      have hmp : ((bifOutputCol k i).1 - (2 * k + 1)) / 3 =
          ((bifRepairedKeptCol k i).1 - 1 - (2 * k + 1)) / 3 := by omega
      have htp : ((bifOutputCol k i).1 - (2 * k + 1)) % 3 = (i.1 - (2 * k + 1)) % 2 + 1 := by
        omega
      have htq : ((bifRepairedKeptCol k i).1 - 1 - (2 * k + 1)) % 3 =
          (i.1 - (2 * k + 1)) % 2 := by omega
      rw [ite_eq_left hmp]
      by_cases hev : (i.1 - (2 * k + 1)) % 2 = 0
      · rw [ite_eq_left (Or.inr ⟨by omega, by omega⟩)]
        exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      · rw [ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩]
        exact one_ne_zero

/-- The repaired `(4 * k + 1) × (4 * k + 1)` submatrix `bifRepairedSubmatrix k` is invertible. -/
theorem bifRepairedSubmatrix_det_ne_zero (k : ℕ) : (bifRepairedSubmatrix k).det ≠ 0 :=
  (bifRepairedSubmatrix_isLowerTriangular k).det_ne_zero_iff.mpr
    (bifRepairedSubmatrix_diag_ne_zero k)

/-- Exact rank repair for Proposition 4 (`paper.tex:586`): `C̄ [B̄  Ā]` has full row rank
`4 * k + 1 = 2 * h + 1`. -/
theorem bifPBHMatrix_rank (k : ℕ) : (bifPBHMatrix k).rank = 4 * k + 1 := by
  refine le_antisymm (by simpa using (bifPBHMatrix k).rank_le_card_height) ?_
  exact Matrix.le_rank_iff_exists_det_submatrix_ne_zero.mpr
    ⟨Function.Embedding.refl _, (bifRepairedKeptCol k).toEmbedding,
      bifRepairedSubmatrix_det_ne_zero k⟩

end Prop4ErratumAndRepair

end Papers.arxiv_2504_17417
