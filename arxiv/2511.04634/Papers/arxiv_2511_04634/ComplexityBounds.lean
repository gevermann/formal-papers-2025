module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koki Okada, Kenta Kasai, "Random
   Construction of Quantum LDPC Codes", arXiv:2511.04634 (v2), https://arxiv.org/abs/2511.04634.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_04634.CrossSwap
public import Papers.arxiv_2511_04634.Localization

import Mathlib.Tactic.Ring

/-!
# Size-Independent Computational Complexity Bounds for Local Repair

Formalizes Section III ("Computational Complexity Evaluation") of Okada and Kasai,
*Random Construction of Quantum LDPC Codes* (`arXiv:2511.04634v2`).

## Main declarations

* `Papers.arxiv_2511_04634.violatedRows_crossSwap_subset_tannerNeighbors`,
  `Papers.arxiv_2511_04634.violatedRows_crossSwap_subset_union`: localization of violated
  `HZ` rows after a `2 × 2` cross swap on `HX` to the neighbors of columns `j₁, j₂`.
* `Papers.arxiv_2511_04634.card_violatedRows_crossSwap_le`,
  `Papers.arxiv_2511_04634.card_affectedCols_le`,
  `Papers.arxiv_2511_04634.card_affectedCols_crossSwap_le`,
  `Papers.arxiv_2511_04634.card_ilpVars_crossSwap_le`,
  `Papers.arxiv_2511_04634.card_affectedChecks_le`,
  `Papers.arxiv_2511_04634.card_affectedChecks_crossSwap_le`,
  `Papers.arxiv_2511_04634.card_ilpParityConstraints_crossSwap_le`,
  `Papers.arxiv_2511_04634.card_balanceConstraints_crossSwap_le`,
  `Papers.arxiv_2511_04634.ilpTotalSize_crossSwap_le`: size-independent upper bounds on
  `|I|`, `|J|`, `v = |I||J|`, `|K|`, `m = |K||I|`, signed-balance count `|I| + |J|`, and total
  ILP size `v + m` in terms of degree bounds `dc` and `dr`.
* `Papers.arxiv_2511_04634.localRepair_complexity_bounds`,
  `Papers.arxiv_2511_04634.localRepair_complexity_bounds_of_isBiregular`,
  `Papers.arxiv_2511_04634.localRepair_complexity_bounds_three_eight`: packaged complexity
  bounds for general degree-bounded matrices, `(dc, dr)`-biregular matrices, and the
  `(dc, dr) = (3, 8)` parameter regime (`v ≤ 288`, `m ≤ 864 < 1000`).
* `Papers.arxiv_2511_04634.tiledIdentityMatrix_three_eight_complexity_bounds`: joint
  satisfiability and block-size independence on `(3, 8)` tiled identity CSS pairs for every
  lifting size `P ≥ 2`.

## Source correspondence

* `main.tex` (`arXiv:2511.04634v2`), Section III
  ("Computational Complexity Evaluation"): `violatedRows_crossSwap_subset_tannerNeighbors`,
  `violatedRows_crossSwap_subset_union`, `card_violatedRows_crossSwap_le`,
  `card_affectedCols_le`, `card_affectedCols_crossSwap_le`, `card_ilpVars_crossSwap_le`,
  `card_affectedChecks_le`, `card_affectedChecks_crossSwap_le`,
  `card_ilpParityConstraints_crossSwap_le`, `card_balanceConstraints_crossSwap_le`,
  `ilpTotalSize_crossSwap_le`, `localRepair_complexity_bounds`,
  `localRepair_complexity_bounds_of_isBiregular`, `localRepair_complexity_bounds_three_eight`.
-/

public section

namespace Papers.arxiv_2511_04634

open Finset Matrix PaperLib TauCeti

/-! ### 1. Cross-Swap Localization Subsets -/

section LocalizationSubsets

variable {rX rZ ι : Type*}

/-- After a `2 × 2` cross swap on columns `j₁, j₂` of a CSS pair `(HX, HZ)`, every violated row
of `HZ` lies in the Tanner neighborhood of `{j₁, j₂}` in `HZ`. -/
theorem violatedRows_crossSwap_subset_tannerNeighbors
    [Fintype rX] [Fintype ι] [Fintype rZ] [DecidableEq rX] [DecidableEq ι]
    (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (i₁ i₂ : rX) (j₁ j₂ : ι) (hcss : IsCSSPair HX HZ) :
    violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ ⊆ Matrix.tannerNeighbors HZ {j₁, j₂} := by
  intro i hi
  rcases mem_violatedRows.mp hi with ⟨k, hne⟩
  have hmul : crossSwap HX i₁ i₂ j₁ j₂ * HZᵀ = crossSwapMask i₁ i₂ j₁ j₂ * HZᵀ := by
    rw [crossSwap_def, Matrix.add_mul, (isCSSPair_def HX HZ).mp hcss, zero_add]
  rw [hmul, Matrix.mul_apply] at hne
  rcases Finset.exists_ne_zero_of_sum_ne_zero hne with ⟨j, _, hjne⟩
  have hmask : crossSwapMask i₁ i₂ j₁ j₂ k j ≠ 0 := left_ne_zero_of_mul hjne
  have hZT : HZᵀ j i ≠ 0 := right_ne_zero_of_mul hjne
  have hjmem : j ∈ ({j₁, j₂} : Finset ι) := by
    by_contra hnot
    have hj₁ : j ≠ j₁ := fun h ↦ hnot (by simp [h])
    have hj₂ : j ≠ j₂ := fun h ↦ hnot (by simp [h])
    exact hmask (crossSwapMask_apply_eq_zero_of_not_col i₁ i₂ hj₁ hj₂ k)
  exact Matrix.mem_tannerNeighbors.mpr ⟨j, hjmem, by simpa [Matrix.transpose_apply] using hZT⟩

/-- Union form of the cross-swap violation localization: violated rows of `HZ` lie in the union
of the variable neighborhoods of columns `j₁` and `j₂`. -/
theorem violatedRows_crossSwap_subset_union
    [Fintype rX] [Fintype ι] [Fintype rZ] [DecidableEq rX] [DecidableEq ι] [DecidableEq rZ]
    (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (i₁ i₂ : rX) (j₁ j₂ : ι) (hcss : IsCSSPair HX HZ) :
    violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ ⊆
      Matrix.varNeighbors HZ j₁ ∪ Matrix.varNeighbors HZ j₂ := by
  have hsub := violatedRows_crossSwap_subset_tannerNeighbors HX HZ i₁ i₂ j₁ j₂ hcss
  have hpair : ({j₁, j₂} : Finset ι) = ({j₁} : Finset ι) ∪ {j₂} := by
    ext j
    simp
  rwa [hpair, Matrix.tannerNeighbors_union, Matrix.tannerNeighbors_singleton,
    Matrix.tannerNeighbors_singleton] at hsub

/-- Column-weight sum bound on violated rows after a `2 × 2` cross swap on columns `j₁, j₂`. -/
theorem card_violatedRows_crossSwap_le_sum
    [Fintype rX] [Fintype ι] [Fintype rZ] [DecidableEq rX] [DecidableEq ι]
    (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (i₁ i₂ : rX) (j₁ j₂ : ι) (hcss : IsCSSPair HX HZ) :
    (violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ).card ≤
      hammingNorm (HZ.col j₁) + hammingNorm (HZ.col j₂) := by
  classical
  calc (violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ).card
      ≤ (Matrix.varNeighbors HZ j₁ ∪ Matrix.varNeighbors HZ j₂).card :=
        Finset.card_le_card (violatedRows_crossSwap_subset_union HX HZ i₁ i₂ j₁ j₂ hcss)
    _ ≤ (Matrix.varNeighbors HZ j₁).card + (Matrix.varNeighbors HZ j₂).card :=
        Finset.card_union_le _ _
    _ = hammingNorm (HZ.col j₁) + hammingNorm (HZ.col j₂) := by
        rw [hammingNorm_col_eq_card_varNeighbors, hammingNorm_col_eq_card_varNeighbors]

end LocalizationSubsets

/-! ### 2. Size-Independent Degree-Bounded Complexity Estimates -/

section DegreeBounds

variable {rX rZ ι : Type*}

/-- Bound `|I| ≤ 2 * dc` on the number of violated `HZ` rows after a `2 × 2` cross swap on
`HX`, independent of matrix dimensions. -/
theorem card_violatedRows_crossSwap_le
    [Fintype rX] [Fintype ι] [Fintype rZ] [DecidableEq rX] [DecidableEq ι]
    (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (i₁ i₂ : rX) (j₁ j₂ : ι) {dc : ℕ}
    (hcss : IsCSSPair HX HZ) (hZcol : ∀ j : ι, hammingNorm (HZ.col j) ≤ dc) :
    (violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ).card ≤ 2 * dc := by
  calc (violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ).card
      ≤ hammingNorm (HZ.col j₁) + hammingNorm (HZ.col j₂) :=
        card_violatedRows_crossSwap_le_sum HX HZ i₁ i₂ j₁ j₂ hcss
    _ ≤ dc + dc := Nat.add_le_add (hZcol j₁) (hZcol j₂)
    _ = 2 * dc := by ring

/-- Bound `|J| ≤ dr * |I|` on affected columns when every row of `HZ` has weight at most `dr`. -/
theorem card_affectedCols_le
    [Fintype rX] [Fintype ι] [Fintype rZ]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) {dr : ℕ}
    (hZrow : ∀ i : rZ, hammingNorm (HZ.row i) ≤ dr) :
    (affectedCols HX' HZ).card ≤ dr * (violatedRows HX' HZ).card := by
  rw [affectedCols_def]
  refine Matrix.card_checkSetNeighbors_le_mul HZ (violatedRows HX' HZ) fun i _ ↦ ?_
  rw [← hammingNorm_row_eq_card_checkNeighbors]
  exact hZrow i

/-- Bound `|J| ≤ 2 * dc * dr` on affected columns after a `2 × 2` cross swap on `HX`. -/
theorem card_affectedCols_crossSwap_le
    [Fintype rX] [Fintype ι] [Fintype rZ] [DecidableEq rX] [DecidableEq ι]
    (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (i₁ i₂ : rX) (j₁ j₂ : ι) {dc dr : ℕ}
    (hcss : IsCSSPair HX HZ)
    (hZcol : ∀ j : ι, hammingNorm (HZ.col j) ≤ dc)
    (hZrow : ∀ i : rZ, hammingNorm (HZ.row i) ≤ dr) :
    (affectedCols (crossSwap HX i₁ i₂ j₁ j₂) HZ).card ≤ 2 * dc * dr := by
  calc (affectedCols (crossSwap HX i₁ i₂ j₁ j₂) HZ).card
      ≤ dr * (violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ).card :=
        card_affectedCols_le _ HZ hZrow
    _ ≤ dr * (2 * dc) :=
        Nat.mul_le_mul_left dr (card_violatedRows_crossSwap_le HX HZ i₁ i₂ j₁ j₂ hcss hZcol)
    _ = 2 * dc * dr := by ring

/-- Exact cardinality of the ILP decision variable index set `I × J`: `v = |I| * |J|`. -/
theorem card_ilpVars_eq
    [Fintype rX] [Fintype ι] [Fintype rZ]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) :
    Fintype.card (violatedRows HX' HZ × affectedCols HX' HZ) =
      (violatedRows HX' HZ).card * (affectedCols HX' HZ).card := by
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]

/-- Bound `v = |I| * |J| ≤ 4 * dc ^ 2 * dr` on the number of binary ILP decision variables. -/
theorem card_ilpVars_crossSwap_le
    [Fintype rX] [Fintype ι] [Fintype rZ] [DecidableEq rX] [DecidableEq ι]
    (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (i₁ i₂ : rX) (j₁ j₂ : ι) {dc dr : ℕ}
    (hcss : IsCSSPair HX HZ)
    (hZcol : ∀ j : ι, hammingNorm (HZ.col j) ≤ dc)
    (hZrow : ∀ i : rZ, hammingNorm (HZ.row i) ≤ dr) :
    Fintype.card (violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ ×
      affectedCols (crossSwap HX i₁ i₂ j₁ j₂) HZ) ≤ 4 * dc ^ 2 * dr := by
  rw [card_ilpVars_eq]
  calc (violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ).card *
        (affectedCols (crossSwap HX i₁ i₂ j₁ j₂) HZ).card
      ≤ (2 * dc) * (2 * dc * dr) :=
        Nat.mul_le_mul (card_violatedRows_crossSwap_le HX HZ i₁ i₂ j₁ j₂ hcss hZcol)
          (card_affectedCols_crossSwap_le HX HZ i₁ i₂ j₁ j₂ hcss hZcol hZrow)
    _ = 4 * dc ^ 2 * dr := by ring

/-- Bound `|K| ≤ dc * |J|` on affected `HX'` rows when every column of `HX'` has weight at most
`dc`. -/
theorem card_affectedChecks_le
    [Fintype rX] [Fintype ι] [Fintype rZ]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) {dc : ℕ}
    (hX'col : ∀ j : ι, hammingNorm (HX'.col j) ≤ dc) :
    (affectedChecks HX' HZ).card ≤ dc * (affectedCols HX' HZ).card := by
  rw [affectedChecks_def]
  refine Matrix.card_tannerNeighbors_le_mul HX' (affectedCols HX' HZ) fun j _ ↦ ?_
  rw [← hammingNorm_col_eq_card_varNeighbors]
  exact hX'col j

/-- Bound `|K| ≤ 2 * dc ^ 2 * dr` on affected checks after a valid `2 × 2` cross swap on `HX`. -/
theorem card_affectedChecks_crossSwap_le
    [Fintype rX] [Fintype ι] [Fintype rZ] [DecidableEq rX] [DecidableEq ι]
    (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (i₁ i₂ : rX) (j₁ j₂ : ι) {dc dr : ℕ}
    (hcss : IsCSSPair HX HZ) (hsite : IsCrossSwapSite HX i₁ i₂ j₁ j₂)
    (hXcol : ∀ j : ι, hammingNorm (HX.col j) ≤ dc)
    (hZcol : ∀ j : ι, hammingNorm (HZ.col j) ≤ dc)
    (hZrow : ∀ i : rZ, hammingNorm (HZ.row i) ≤ dr) :
    (affectedChecks (crossSwap HX i₁ i₂ j₁ j₂) HZ).card ≤ 2 * dc ^ 2 * dr := by
  have hX'col : ∀ j : ι, hammingNorm ((crossSwap HX i₁ i₂ j₁ j₂).col j) ≤ dc := fun j ↦ by
    rw [hammingNorm_col_crossSwap hsite j]
    exact hXcol j
  calc (affectedChecks (crossSwap HX i₁ i₂ j₁ j₂) HZ).card
      ≤ dc * (affectedCols (crossSwap HX i₁ i₂ j₁ j₂) HZ).card :=
        card_affectedChecks_le _ HZ hX'col
    _ ≤ dc * (2 * dc * dr) :=
        Nat.mul_le_mul_left dc
          (card_affectedCols_crossSwap_le HX HZ i₁ i₂ j₁ j₂ hcss hZcol hZrow)
    _ = 2 * dc ^ 2 * dr := by ring

/-- Exact cardinality of the ILP parity-constraint index set `K × I`: `m = |K| * |I|`. -/
theorem card_ilpParityConstraints_eq
    [Fintype rX] [Fintype ι] [Fintype rZ]
    (HX' : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2)) :
    Fintype.card (affectedChecks HX' HZ × violatedRows HX' HZ) =
      (affectedChecks HX' HZ).card * (violatedRows HX' HZ).card := by
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe]

/-- Bound `m = |K| * |I| ≤ 4 * dc ^ 3 * dr` on the number of ILP orthogonality parity
constraints. -/
theorem card_ilpParityConstraints_crossSwap_le
    [Fintype rX] [Fintype ι] [Fintype rZ] [DecidableEq rX] [DecidableEq ι]
    (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (i₁ i₂ : rX) (j₁ j₂ : ι) {dc dr : ℕ}
    (hcss : IsCSSPair HX HZ) (hsite : IsCrossSwapSite HX i₁ i₂ j₁ j₂)
    (hXcol : ∀ j : ι, hammingNorm (HX.col j) ≤ dc)
    (hZcol : ∀ j : ι, hammingNorm (HZ.col j) ≤ dc)
    (hZrow : ∀ i : rZ, hammingNorm (HZ.row i) ≤ dr) :
    Fintype.card (affectedChecks (crossSwap HX i₁ i₂ j₁ j₂) HZ ×
      violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ) ≤ 4 * dc ^ 3 * dr := by
  rw [card_ilpParityConstraints_eq]
  calc (affectedChecks (crossSwap HX i₁ i₂ j₁ j₂) HZ).card *
        (violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ).card
      ≤ (2 * dc ^ 2 * dr) * (2 * dc) :=
        Nat.mul_le_mul
          (card_affectedChecks_crossSwap_le HX HZ i₁ i₂ j₁ j₂ hcss hsite hXcol hZcol hZrow)
          (card_violatedRows_crossSwap_le HX HZ i₁ i₂ j₁ j₂ hcss hZcol)
    _ = 4 * dc ^ 3 * dr := by ring

/-- Bound `|I| + |J| ≤ 2 * dc * (1 + dr)` on the number of signed-balance weight-preservation
constraints. -/
theorem card_balanceConstraints_crossSwap_le
    [Fintype rX] [Fintype ι] [Fintype rZ] [DecidableEq rX] [DecidableEq ι]
    (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (i₁ i₂ : rX) (j₁ j₂ : ι) {dc dr : ℕ}
    (hcss : IsCSSPair HX HZ)
    (hZcol : ∀ j : ι, hammingNorm (HZ.col j) ≤ dc)
    (hZrow : ∀ i : rZ, hammingNorm (HZ.row i) ≤ dr) :
    (violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ).card +
      (affectedCols (crossSwap HX i₁ i₂ j₁ j₂) HZ).card ≤ 2 * dc * (1 + dr) := by
  calc (violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ).card +
        (affectedCols (crossSwap HX i₁ i₂ j₁ j₂) HZ).card
      ≤ 2 * dc + 2 * dc * dr :=
        Nat.add_le_add (card_violatedRows_crossSwap_le HX HZ i₁ i₂ j₁ j₂ hcss hZcol)
          (card_affectedCols_crossSwap_le HX HZ i₁ i₂ j₁ j₂ hcss hZcol hZrow)
    _ = 2 * dc * (1 + dr) := by ring

/-- Bound `v + m ≤ 4 * dc ^ 2 * dr * (1 + dc)` on the combined variable and parity-constraint
size of the local repair ILP instance. -/
theorem ilpTotalSize_crossSwap_le
    [Fintype rX] [Fintype ι] [Fintype rZ] [DecidableEq rX] [DecidableEq ι]
    (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (i₁ i₂ : rX) (j₁ j₂ : ι) {dc dr : ℕ}
    (hcss : IsCSSPair HX HZ) (hsite : IsCrossSwapSite HX i₁ i₂ j₁ j₂)
    (hXcol : ∀ j : ι, hammingNorm (HX.col j) ≤ dc)
    (hZcol : ∀ j : ι, hammingNorm (HZ.col j) ≤ dc)
    (hZrow : ∀ i : rZ, hammingNorm (HZ.row i) ≤ dr) :
    Fintype.card (violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ ×
        affectedCols (crossSwap HX i₁ i₂ j₁ j₂) HZ) +
      Fintype.card (affectedChecks (crossSwap HX i₁ i₂ j₁ j₂) HZ ×
        violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ) ≤ 4 * dc ^ 2 * dr * (1 + dc) := by
  calc Fintype.card (violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ ×
          affectedCols (crossSwap HX i₁ i₂ j₁ j₂) HZ) +
        Fintype.card (affectedChecks (crossSwap HX i₁ i₂ j₁ j₂) HZ ×
          violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ)
      ≤ 4 * dc ^ 2 * dr + 4 * dc ^ 3 * dr :=
        Nat.add_le_add
          (card_ilpVars_crossSwap_le HX HZ i₁ i₂ j₁ j₂ hcss hZcol hZrow)
          (card_ilpParityConstraints_crossSwap_le HX HZ i₁ i₂ j₁ j₂ hcss hsite
            hXcol hZcol hZrow)
    _ = 4 * dc ^ 2 * dr * (1 + dc) := by ring

/-- Cubic asymptotic bound `v + m ≤ 8 * dc ^ 3 * dr` for all `dc, dr : ℕ`. -/
theorem ilpTotalSize_crossSwap_le_cubic
    [Fintype rX] [Fintype ι] [Fintype rZ] [DecidableEq rX] [DecidableEq ι]
    (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (i₁ i₂ : rX) (j₁ j₂ : ι) {dc dr : ℕ}
    (hcss : IsCSSPair HX HZ) (hsite : IsCrossSwapSite HX i₁ i₂ j₁ j₂)
    (hXcol : ∀ j : ι, hammingNorm (HX.col j) ≤ dc)
    (hZcol : ∀ j : ι, hammingNorm (HZ.col j) ≤ dc)
    (hZrow : ∀ i : rZ, hammingNorm (HZ.row i) ≤ dr) :
    Fintype.card (violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ ×
        affectedCols (crossSwap HX i₁ i₂ j₁ j₂) HZ) +
      Fintype.card (affectedChecks (crossSwap HX i₁ i₂ j₁ j₂) HZ ×
        violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ) ≤ 8 * dc ^ 3 * dr := by
  by_cases hdc : dc = 0
  · subst hdc
    have hle := ilpTotalSize_crossSwap_le HX HZ i₁ i₂ j₁ j₂ hcss hsite hXcol hZcol hZrow
    simpa using hle
  · have hdc1 : 1 ≤ dc := Nat.pos_of_ne_zero hdc
    calc Fintype.card (violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ ×
            affectedCols (crossSwap HX i₁ i₂ j₁ j₂) HZ) +
          Fintype.card (affectedChecks (crossSwap HX i₁ i₂ j₁ j₂) HZ ×
            violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ)
        ≤ 4 * dc ^ 2 * dr * (1 + dc) :=
          ilpTotalSize_crossSwap_le HX HZ i₁ i₂ j₁ j₂ hcss hsite hXcol hZcol hZrow
      _ ≤ 4 * dc ^ 2 * dr * (dc + dc) :=
          Nat.mul_le_mul_left _ (Nat.add_le_add_right hdc1 dc)
      _ = 8 * dc ^ 3 * dr := by ring

end DegreeBounds

/-! ### 3. Packaged Complexity Theorems and `(3, 8)` Specialization -/

section PackagedBounds

variable {rX rZ ι : Type*}

/-- **Local Repair Complexity Bounds (Section III)**: Given CSS pair `(HX, HZ)` with column
weights at most `dc` and `HZ` row weights at most `dr`, a single valid `2 × 2` cross swap on
`HX` produces an ILP instance whose index sets, variable count, parity-constraint count,
signed-balance count, and total size are bounded solely in terms of `(dc, dr)`. -/
theorem localRepair_complexity_bounds
    [Fintype rX] [Fintype ι] [Fintype rZ] [DecidableEq rX] [DecidableEq ι]
    (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (i₁ i₂ : rX) (j₁ j₂ : ι) (dc dr : ℕ)
    (hcss : IsCSSPair HX HZ) (hsite : IsCrossSwapSite HX i₁ i₂ j₁ j₂)
    (hXcol : ∀ j : ι, hammingNorm (HX.col j) ≤ dc)
    (hZcol : ∀ j : ι, hammingNorm (HZ.col j) ≤ dc)
    (hZrow : ∀ i : rZ, hammingNorm (HZ.row i) ≤ dr) :
    (violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ).card ≤ 2 * dc ∧
      (affectedCols (crossSwap HX i₁ i₂ j₁ j₂) HZ).card ≤ 2 * dc * dr ∧
      Fintype.card (violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ ×
        affectedCols (crossSwap HX i₁ i₂ j₁ j₂) HZ) ≤ 4 * dc ^ 2 * dr ∧
      (affectedChecks (crossSwap HX i₁ i₂ j₁ j₂) HZ).card ≤ 2 * dc ^ 2 * dr ∧
      Fintype.card (affectedChecks (crossSwap HX i₁ i₂ j₁ j₂) HZ ×
        violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ) ≤ 4 * dc ^ 3 * dr ∧
      (violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ).card +
        (affectedCols (crossSwap HX i₁ i₂ j₁ j₂) HZ).card ≤ 2 * dc * (1 + dr) ∧
      Fintype.card (violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ ×
          affectedCols (crossSwap HX i₁ i₂ j₁ j₂) HZ) +
        Fintype.card (affectedChecks (crossSwap HX i₁ i₂ j₁ j₂) HZ ×
          violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ) ≤ 4 * dc ^ 2 * dr * (1 + dc) :=
  ⟨card_violatedRows_crossSwap_le HX HZ i₁ i₂ j₁ j₂ hcss hZcol,
    card_affectedCols_crossSwap_le HX HZ i₁ i₂ j₁ j₂ hcss hZcol hZrow,
    card_ilpVars_crossSwap_le HX HZ i₁ i₂ j₁ j₂ hcss hZcol hZrow,
    card_affectedChecks_crossSwap_le HX HZ i₁ i₂ j₁ j₂ hcss hsite hXcol hZcol hZrow,
    card_ilpParityConstraints_crossSwap_le HX HZ i₁ i₂ j₁ j₂ hcss hsite hXcol hZcol hZrow,
    card_balanceConstraints_crossSwap_le HX HZ i₁ i₂ j₁ j₂ hcss hZcol hZrow,
    ilpTotalSize_crossSwap_le HX HZ i₁ i₂ j₁ j₂ hcss hsite hXcol hZcol hZrow⟩

/-- Packaged local-repair complexity bounds specialized to `(dc, dr)`-biregular CSS pairs
`(HX, HZ)`. -/
theorem localRepair_complexity_bounds_of_isBiregular
    [Fintype rX] [Fintype ι] [Fintype rZ] [DecidableEq rX] [DecidableEq ι]
    (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (i₁ i₂ : rX) (j₁ j₂ : ι) (dc dr : ℕ)
    (hcss : IsCSSPair HX HZ) (hsite : IsCrossSwapSite HX i₁ i₂ j₁ j₂)
    (hXreg : Matrix.IsBiregular HX dc dr) (hZreg : Matrix.IsBiregular HZ dc dr) :
    (violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ).card ≤ 2 * dc ∧
      (affectedCols (crossSwap HX i₁ i₂ j₁ j₂) HZ).card ≤ 2 * dc * dr ∧
      Fintype.card (violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ ×
        affectedCols (crossSwap HX i₁ i₂ j₁ j₂) HZ) ≤ 4 * dc ^ 2 * dr ∧
      (affectedChecks (crossSwap HX i₁ i₂ j₁ j₂) HZ).card ≤ 2 * dc ^ 2 * dr ∧
      Fintype.card (affectedChecks (crossSwap HX i₁ i₂ j₁ j₂) HZ ×
        violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ) ≤ 4 * dc ^ 3 * dr ∧
      (violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ).card +
        (affectedCols (crossSwap HX i₁ i₂ j₁ j₂) HZ).card ≤ 2 * dc * (1 + dr) ∧
      Fintype.card (violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ ×
          affectedCols (crossSwap HX i₁ i₂ j₁ j₂) HZ) +
        Fintype.card (affectedChecks (crossSwap HX i₁ i₂ j₁ j₂) HZ ×
          violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ) ≤ 4 * dc ^ 2 * dr * (1 + dc) := by
  have hXcol : ∀ j : ι, hammingNorm (HX.col j) ≤ dc := fun j ↦ by
    rw [hammingNorm_col_eq_card_varNeighbors, hXreg.card_varNeighbors j]
  have hZcol : ∀ j : ι, hammingNorm (HZ.col j) ≤ dc := fun j ↦ by
    rw [hammingNorm_col_eq_card_varNeighbors, hZreg.card_varNeighbors j]
  have hZrow : ∀ i : rZ, hammingNorm (HZ.row i) ≤ dr := fun i ↦ by
    rw [hammingNorm_row_eq_card_checkNeighbors, hZreg.card_checkNeighbors i]
  exact localRepair_complexity_bounds HX HZ i₁ i₂ j₁ j₂ dc dr hcss hsite hXcol hZcol hZrow

/-- Specialization of the local-repair complexity bounds to `(dc, dr) = (3, 8)`:
`|I| ≤ 6`, `|J| ≤ 48`, `v ≤ 288`, `|K| ≤ 144`, `m ≤ 864 < 1000`, and `|I| + |J| ≤ 54`. -/
theorem localRepair_complexity_bounds_three_eight
    [Fintype rX] [Fintype ι] [Fintype rZ] [DecidableEq rX] [DecidableEq ι]
    (HX : Matrix rX ι (ZMod 2)) (HZ : Matrix rZ ι (ZMod 2))
    (i₁ i₂ : rX) (j₁ j₂ : ι)
    (hcss : IsCSSPair HX HZ) (hsite : IsCrossSwapSite HX i₁ i₂ j₁ j₂)
    (hXcol : ∀ j : ι, hammingNorm (HX.col j) ≤ 3)
    (hZcol : ∀ j : ι, hammingNorm (HZ.col j) ≤ 3)
    (hZrow : ∀ i : rZ, hammingNorm (HZ.row i) ≤ 8) :
    (violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ).card ≤ 6 ∧
      (affectedCols (crossSwap HX i₁ i₂ j₁ j₂) HZ).card ≤ 48 ∧
      Fintype.card (violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ ×
        affectedCols (crossSwap HX i₁ i₂ j₁ j₂) HZ) ≤ 288 ∧
      (affectedChecks (crossSwap HX i₁ i₂ j₁ j₂) HZ).card ≤ 144 ∧
      Fintype.card (affectedChecks (crossSwap HX i₁ i₂ j₁ j₂) HZ ×
        violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ) ≤ 864 ∧
      Fintype.card (affectedChecks (crossSwap HX i₁ i₂ j₁ j₂) HZ ×
        violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ) < 1000 ∧
      (violatedRows (crossSwap HX i₁ i₂ j₁ j₂) HZ).card +
        (affectedCols (crossSwap HX i₁ i₂ j₁ j₂) HZ).card ≤ 54 := by
  have hb := localRepair_complexity_bounds HX HZ i₁ i₂ j₁ j₂ 3 8 hcss hsite hXcol hZcol hZrow
  rcases hb with ⟨hI, hJ, hv, hK, hm, hbal, _⟩
  exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

/-- Non-vacuity and lifting-size independence witness on the `(3, 8)` tiled identity CSS pair:
for every block size `P ≥ 2`, there exists a valid `2 × 2` cross-swap site satisfying all `(3, 8)`
local-repair bounds simultaneously. -/
theorem tiledIdentityMatrix_three_eight_complexity_bounds (P : ℕ) (hP : 2 ≤ P) :
    IsCSSPair (tiledIdentityMatrix P 3 8) (tiledIdentityMatrix P 3 8) ∧
      Matrix.IsBiregular (tiledIdentityMatrix P 3 8) 3 8 ∧
      ∃ (i₁ i₂ : Fin 3 × Fin P) (j₁ j₂ : Fin 8 × Fin P),
        IsCrossSwapSite (tiledIdentityMatrix P 3 8) i₁ i₂ j₁ j₂ ∧
        (violatedRows (crossSwap (tiledIdentityMatrix P 3 8) i₁ i₂ j₁ j₂)
          (tiledIdentityMatrix P 3 8)).card ≤ 6 ∧
        (affectedCols (crossSwap (tiledIdentityMatrix P 3 8) i₁ i₂ j₁ j₂)
          (tiledIdentityMatrix P 3 8)).card ≤ 48 ∧
        Fintype.card (violatedRows (crossSwap (tiledIdentityMatrix P 3 8) i₁ i₂ j₁ j₂)
            (tiledIdentityMatrix P 3 8) ×
          affectedCols (crossSwap (tiledIdentityMatrix P 3 8) i₁ i₂ j₁ j₂)
            (tiledIdentityMatrix P 3 8)) ≤ 288 ∧
        (affectedChecks (crossSwap (tiledIdentityMatrix P 3 8) i₁ i₂ j₁ j₂)
          (tiledIdentityMatrix P 3 8)).card ≤ 144 ∧
        Fintype.card (affectedChecks (crossSwap (tiledIdentityMatrix P 3 8) i₁ i₂ j₁ j₂)
            (tiledIdentityMatrix P 3 8) ×
          violatedRows (crossSwap (tiledIdentityMatrix P 3 8) i₁ i₂ j₁ j₂)
            (tiledIdentityMatrix P 3 8)) ≤ 864 ∧
        Fintype.card (affectedChecks (crossSwap (tiledIdentityMatrix P 3 8) i₁ i₂ j₁ j₂)
            (tiledIdentityMatrix P 3 8) ×
          violatedRows (crossSwap (tiledIdentityMatrix P 3 8) i₁ i₂ j₁ j₂)
            (tiledIdentityMatrix P 3 8)) < 1000 ∧
        (violatedRows (crossSwap (tiledIdentityMatrix P 3 8) i₁ i₂ j₁ j₂)
            (tiledIdentityMatrix P 3 8)).card +
          (affectedCols (crossSwap (tiledIdentityMatrix P 3 8) i₁ i₂ j₁ j₂)
            (tiledIdentityMatrix P 3 8)).card ≤ 54 := by
  have : NeZero P := ⟨by omega⟩
  let H := tiledIdentityMatrix P 3 8
  let i₁ : Fin 3 × Fin P := (0, ⟨0, by omega⟩)
  let i₂ : Fin 3 × Fin P := (0, ⟨1, by omega⟩)
  let j₁ : Fin 8 × Fin P := (0, ⟨0, by omega⟩)
  let j₂ : Fin 8 × Fin P := (0, ⟨1, by omega⟩)
  have hcss : IsCSSPair H H := isCSSPair_tiledIdentityMatrix_of_even P 3 8 (by decide)
  have hreg : Matrix.IsBiregular H 3 8 := isBiregular_tiledIdentityMatrix P 3 8
  have hsite : IsCrossSwapSite H i₁ i₂ j₁ j₂ := by
    rw [isCrossSwapSite_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp only [H, i₁, i₂, j₁, j₂, tiledIdentityMatrix_apply_nezero, Fin.ext_iff] <;>
      decide
  have hXcol : ∀ j : Fin 8 × Fin P, hammingNorm (H.col j) ≤ 3 := fun j ↦ by
    rw [hammingNorm_col_eq_card_varNeighbors, hreg.card_varNeighbors j]
  have hZrow : ∀ i : Fin 3 × Fin P, hammingNorm (H.row i) ≤ 8 := fun i ↦ by
    rw [hammingNorm_row_eq_card_checkNeighbors, hreg.card_checkNeighbors i]
  exact ⟨hcss, hreg, i₁, i₂, j₁, j₂, hsite,
    localRepair_complexity_bounds_three_eight H H i₁ i₂ j₁ j₂ hcss hsite hXcol hXcol hZrow⟩

end PackagedBounds

end Papers.arxiv_2511_04634
