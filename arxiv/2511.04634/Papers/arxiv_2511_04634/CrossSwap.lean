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

public import PaperLib.InformationTheory.Coding.ExpanderCode.TannerGraph
public import PaperLib.InformationTheory.QuantumCode.CSS
public import PaperLib.InformationTheory.Coding.QuasiCyclicLDPC
public import Mathlib.InformationTheory.Hamming

import Mathlib.Tactic.FinCases

/-!
# Tiled Initial CSS Pairs and the 2 × 2 Cross Swap

Formalizes Section II-A (initial orthogonal parity-check pairs and regular identity-block tilings)
and Section II-B (the $2 \times 2$ cross-swap perturbation preserving row and column weights) from
Okada and Kasai, *Random Construction of Quantum LDPC Codes* (`arXiv:2511.04634v2`).

## Main declarations

* `Papers.arxiv_2511_04634.tiledIdentityBaseMatrix`,
  `Papers.arxiv_2511_04634.tiledIdentityMatrix`: regular `(dc, dr)` binary matrix obtained by
  tiling `P × P` identity blocks.
* `Papers.arxiv_2511_04634.isBiregular_tiledIdentityMatrix`,
  `Papers.arxiv_2511_04634.isCSSPair_tiledIdentityMatrix_iff`,
  `Papers.arxiv_2511_04634.not_isCSSPair_tiledIdentityMatrix_two_two_three`: regularity and
  exact parity characterization (`Even dr`) for CSS orthogonality of the tiled construction.
* `Papers.arxiv_2511_04634.IsCrossSwapSite`, `Papers.arxiv_2511_04634.crossSwapMask`,
  `Papers.arxiv_2511_04634.crossSwap`: $2 \times 2$ cross-swap operation on binary matrices.
* `Papers.arxiv_2511_04634.hammingNorm_row_crossSwap`,
  `Papers.arxiv_2511_04634.hammingNorm_col_crossSwap`,
  `Papers.arxiv_2511_04634.isBiregular_crossSwap`: exact preservation of every row weight, every
  column weight, and biregularity under a cross swap.

## Source correspondence

* `main.tex` (`arXiv:2511.04634v2`), Section II-A
  ("Initial Structure and Orthogonality"): `tiledIdentityBaseMatrix`, `tiledIdentityMatrix`,
  `isBiregular_tiledIdentityMatrix`, `isCSSPair_tiledIdentityMatrix_of_even`,
  `isCSSPair_tiledIdentityMatrix_iff`, `not_isCSSPair_tiledIdentityMatrix_two_two_three`.
* `main.tex` (`arXiv:2511.04634v2`), Section II-B
  ("Cross Swap Operation"): `IsCrossSwapSite`, `crossSwapMask`, `crossSwap`,
  `crossSwap_involutive`, `hammingNorm_row_crossSwap`, `hammingNorm_col_crossSwap`,
  `isBiregular_crossSwap`.
-/

public section

namespace Papers.arxiv_2511_04634

open Finset Matrix PaperLib TauCeti InformationTheory

/-! ### 1. Bridges between Hamming weights and Tanner neighborhoods -/

section WeightBridges

variable {r ι : Type*}

/-- Row Hamming weight of a binary matrix equals the cardinality of its row support. -/
theorem hammingNorm_row_eq_card_checkNeighbors [Fintype ι]
    (H : Matrix r ι (ZMod 2)) (i : r) :
    hammingNorm (H.row i) = (Matrix.checkNeighbors H i).card := by
  simp only [hammingNorm, Matrix.checkNeighbors_def, Matrix.row_apply]
  congr 1

/-- Column Hamming weight of a binary matrix equals the cardinality of its column support. -/
theorem hammingNorm_col_eq_card_varNeighbors [Fintype r]
    (H : Matrix r ι (ZMod 2)) (j : ι) :
    hammingNorm (H.col j) = (Matrix.varNeighbors H j).card := by
  simp only [hammingNorm, Matrix.varNeighbors_def, Matrix.col_apply]
  congr 1

/-- A binary matrix is `(dV, dC)`-biregular iff every column has Hamming weight `dV` and every
row has Hamming weight `dC`. -/
theorem isBiregular_iff_hammingNorm [Fintype r] [Fintype ι]
    (H : Matrix r ι (ZMod 2)) (dV dC : ℕ) :
    Matrix.IsBiregular H dV dC ↔
      (∀ j : ι, hammingNorm (H.col j) = dV) ∧ (∀ i : r, hammingNorm (H.row i) = dC) := by
  simp [Matrix.isBiregular_def, hammingNorm_col_eq_card_varNeighbors,
    hammingNorm_row_eq_card_checkNeighbors]

end WeightBridges

/-! ### 2. Tiled Identity Block Array (Section II-A) -/

section TiledIdentity

/-- All-zero `dc × dr` quasi-cyclic base matrix representing a `dc × dr` grid of identity
blocks. -/
def tiledIdentityBaseMatrix (dc dr : ℕ) : QCBaseMatrix dc dr where
  entry _ _ := 0
  valid _ _ := by norm_num

@[simp] theorem tiledIdentityBaseMatrix_entry (dc dr : ℕ) (i : Fin dc) (j : Fin dr) :
    (tiledIdentityBaseMatrix dc dr).entry i j = 0 := by rfl

/-- Regular `dc × dr` block array of `P × P` identity matrices over `ZMod 2`. -/
def tiledIdentityMatrix (P dc dr : ℕ) : Matrix (Fin dc × Fin P) (Fin dr × Fin P) (ZMod 2) :=
  (tiledIdentityBaseMatrix dc dr).liftedParityCheck P

theorem tiledIdentityMatrix_def (P dc dr : ℕ) :
    tiledIdentityMatrix P dc dr = (tiledIdentityBaseMatrix dc dr).liftedParityCheck P := by rfl

@[simp] theorem tiledIdentityMatrix_apply (P dc dr : ℕ)
    (ap : Fin dc × Fin P) (bq : Fin dr × Fin P) :
    tiledIdentityMatrix P dc dr ap bq =
      if (bq.2 : ZMod P) = (ap.2 : ZMod P) then 1 else 0 := by
  simp [tiledIdentityMatrix, QCBaseMatrix.liftedParityCheck_apply]

theorem tiledIdentityMatrix_apply_eq_one_iff {P : ℕ} (dc dr : ℕ)
    (ap : Fin dc × Fin P) (bq : Fin dr × Fin P) :
    tiledIdentityMatrix P dc dr ap bq = 1 ↔ ap.2 = bq.2 := by
  have hcast : ((bq.2 : ZMod P) = (ap.2 : ZMod P)) ↔ ap.2 = bq.2 := by
    constructor
    · intro h
      have hval := congrArg ZMod.val h
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt bq.2.isLt,
        Nat.mod_eq_of_lt ap.2.isLt] at hval
      exact Fin.ext hval.symm
    · intro h
      rw [h]
  simp only [tiledIdentityMatrix_apply]
  split_ifs with h
  · exact iff_of_true rfl (hcast.mp h)
  · exact iff_of_false (by decide) fun heq ↦ h (hcast.mpr heq)

theorem tiledIdentityMatrix_apply_nezero {P : ℕ} (dc dr : ℕ)
    (ap : Fin dc × Fin P) (bq : Fin dr × Fin P) :
    tiledIdentityMatrix P dc dr ap bq = if ap.2 = bq.2 then 1 else 0 := by
  by_cases h : ap.2 = bq.2
  · rw [ite_eq_left_iff.mpr fun hne ↦ absurd h hne]
    exact (tiledIdentityMatrix_apply_eq_one_iff dc dr ap bq).mpr h
  · rw [ite_eq_right_iff.mpr fun heq ↦ absurd heq h]
    have hcast : (bq.2 : ZMod P) ≠ (ap.2 : ZMod P) := by
      intro heq
      have hval := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt bq.2.isLt,
        Nat.mod_eq_of_lt ap.2.isLt] at hval
      exact h (Fin.ext hval.symm)
    simp [tiledIdentityMatrix_apply, hcast]

private theorem cnDeg_tiledIdentityBaseMatrix (dc dr : ℕ) (i : Fin dc) :
    (tiledIdentityBaseMatrix dc dr).cnDeg i = dr := by
  simp [QCBaseMatrix.cnDeg_eq_card_filter]

private theorem vnDeg_tiledIdentityBaseMatrix (dc dr : ℕ) (j : Fin dr) :
    (tiledIdentityBaseMatrix dc dr).vnDeg j = dc := by
  simp [QCBaseMatrix.vnDeg_eq_card_filter]

/-- For `P ≠ 0`, `tiledIdentityMatrix P dc dr` is `(dc, dr)`-biregular: every column has weight
`dc` and every row has weight `dr`. -/
theorem isBiregular_tiledIdentityMatrix (P dc dr : ℕ) [NeZero P] :
    Matrix.IsBiregular (tiledIdentityMatrix P dc dr) dc dr := by
  rw [isBiregular_iff_hammingNorm]
  refine ⟨fun jc ↦ ?_, fun ir ↦ ?_⟩
  · rw [tiledIdentityMatrix_def, QCBaseMatrix.hammingNorm_col_liftedParityCheck,
      vnDeg_tiledIdentityBaseMatrix]
  · rw [tiledIdentityMatrix_def, QCBaseMatrix.hammingNorm_row_liftedParityCheck,
      cnDeg_tiledIdentityBaseMatrix]

/-- Entry `(ap, ap')` of `H * Hᵀ` for `H = tiledIdentityMatrix P dc dr` equals `(dr : ZMod 2)`
on matching block-internal coordinates and `0` otherwise. -/
theorem tiledIdentityMatrix_mul_transpose_apply {P : ℕ} (dc dr : ℕ)
    (ap ap' : Fin dc × Fin P) :
    (tiledIdentityMatrix P dc dr * (tiledIdentityMatrix P dc dr)ᵀ) ap ap' =
      if ap.2 = ap'.2 then (dr : ZMod 2) else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.transpose_apply, tiledIdentityMatrix_apply_nezero]
  have hsum : ∀ _b : Fin dr,
      (∑ q : Fin P, (if ap.2 = q then (1 : ZMod 2) else 0) *
        (if ap'.2 = q then 1 else 0)) = if ap.2 = ap'.2 then 1 else 0 := by
    intro _b
    rw [Finset.sum_eq_single ap.2]
    · by_cases h : ap.2 = ap'.2 <;> simp [h, eq_comm]
    · intro q _ hq
      simp [Ne.symm hq]
    · intro hmem
      exact absurd (Finset.mem_univ ap.2) hmem
  rw [Finset.sum_congr rfl fun b _ ↦ hsum b, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  split_ifs <;> simp only [mul_one, mul_zero]

/-- When `dr` is even, the self-pair `(H, H)` for `H = tiledIdentityMatrix P dc dr` satisfies the
CSS orthogonality condition `H * Hᵀ = 0`. -/
theorem isCSSPair_tiledIdentityMatrix_of_even (P dc dr : ℕ) (hdr : Even dr) :
    IsCSSPair (tiledIdentityMatrix P dc dr) (tiledIdentityMatrix P dc dr) := by
  rw [isCSSPair_def]
  ext ap ap'
  rw [tiledIdentityMatrix_mul_transpose_apply, Matrix.zero_apply]
  have hzero : (dr : ZMod 2) = 0 := by
    rcases even_iff_two_dvd.mp hdr with ⟨k, rfl⟩
    rw [Nat.cast_mul]
    exact mul_eq_zero_of_left (by decide) _
  split_ifs <;> simp only [hzero]

/-- For positive `P` and `dc`, `(tiledIdentityMatrix P dc dr, tiledIdentityMatrix P dc dr)` is a
CSS pair if and only if `dr` is even. -/
theorem isCSSPair_tiledIdentityMatrix_iff (P dc dr : ℕ) [NeZero P] [NeZero dc] :
    IsCSSPair (tiledIdentityMatrix P dc dr) (tiledIdentityMatrix P dc dr) ↔ Even dr := by
  constructor
  · intro hcss
    rw [isCSSPair_def] at hcss
    let a0 : Fin dc := ⟨0, NeZero.pos dc⟩
    let p0 : Fin P := ⟨0, NeZero.pos P⟩
    have h0 := congrArg (fun M ↦ M (a0, p0) (a0, p0)) hcss
    rw [tiledIdentityMatrix_mul_transpose_apply, ite_eq_left_iff.mpr fun hne ↦ absurd rfl hne,
      Matrix.zero_apply] at h0
    have hval := congrArg ZMod.val h0
    rw [ZMod.val_natCast, ZMod.val_zero] at hval
    exact even_iff_two_dvd.mpr (Nat.dvd_of_mod_eq_zero hval)
  · exact isCSSPair_tiledIdentityMatrix_of_even P dc dr

/-- Counterexample for odd `dr`: `tiledIdentityMatrix 2 2 3` is `(2, 3)`-biregular yet fails
the CSS orthogonality condition `H * Hᵀ = 0`. -/
theorem not_isCSSPair_tiledIdentityMatrix_two_two_three :
    Matrix.IsBiregular (tiledIdentityMatrix 2 2 3) 2 3 ∧
      ¬ IsCSSPair (tiledIdentityMatrix 2 2 3) (tiledIdentityMatrix 2 2 3) := by
  refine ⟨isBiregular_tiledIdentityMatrix 2 2 3, ?_⟩
  rw [isCSSPair_tiledIdentityMatrix_iff]
  decide

end TiledIdentity

/-! ### 3. The 2 × 2 Cross Swap Operation (Section II-B) -/

section CrossSwap

variable {r ι : Type*}

/-- Predicate asserting that `(i₁, i₂)` and `(j₁, j₂)` form a `[[1, 0], [0, 1]]` submatrix of `H`
eligible for a `2 × 2` cross swap. -/
def IsCrossSwapSite (H : Matrix r ι (ZMod 2)) (i₁ i₂ : r) (j₁ j₂ : ι) : Prop :=
  H i₁ j₁ = 1 ∧ H i₂ j₂ = 1 ∧ H i₁ j₂ = 0 ∧ H i₂ j₁ = 0

theorem isCrossSwapSite_def (H : Matrix r ι (ZMod 2)) (i₁ i₂ : r) (j₁ j₂ : ι) :
    IsCrossSwapSite H i₁ i₂ j₁ j₂ =
      (H i₁ j₁ = 1 ∧ H i₂ j₂ = 1 ∧ H i₁ j₂ = 0 ∧ H i₂ j₁ = 0) := by
  rfl

@[simp, grind =]
theorem isCrossSwapSite_iff {H : Matrix r ι (ZMod 2)} {i₁ i₂ : r} {j₁ j₂ : ι} :
    IsCrossSwapSite H i₁ i₂ j₁ j₂ ↔
      H i₁ j₁ = 1 ∧ H i₂ j₂ = 1 ∧ H i₁ j₂ = 0 ∧ H i₂ j₁ = 0 := by
  rfl

/-- A cross-swap site automatically has distinct rows `i₁ ≠ i₂`. -/
theorem IsCrossSwapSite.row_ne {H : Matrix r ι (ZMod 2)} {i₁ i₂ : r} {j₁ j₂ : ι}
    (h : IsCrossSwapSite H i₁ i₂ j₁ j₂) : i₁ ≠ i₂ := by
  intro heq
  rw [heq] at h
  have : (1 : ZMod 2) = 0 := h.1.symm.trans h.2.2.2
  exact one_ne_zero this

/-- A cross-swap site automatically has distinct columns `j₁ ≠ j₂`. -/
theorem IsCrossSwapSite.col_ne {H : Matrix r ι (ZMod 2)} {i₁ i₂ : r} {j₁ j₂ : ι}
    (h : IsCrossSwapSite H i₁ i₂ j₁ j₂) : j₁ ≠ j₂ := by
  intro heq
  rw [heq] at h
  have : (1 : ZMod 2) = 0 := h.1.symm.trans h.2.2.1
  exact one_ne_zero this

/-- Binary mask matrix supported on `{i₁, i₂} × {j₁, j₂}`. -/
def crossSwapMask [DecidableEq r] [DecidableEq ι] (i₁ i₂ : r) (j₁ j₂ : ι) :
    Matrix r ι (ZMod 2) :=
  Matrix.of fun i j ↦ if (i = i₁ ∨ i = i₂) ∧ (j = j₁ ∨ j = j₂) then 1 else 0

theorem crossSwapMask_def [DecidableEq r] [DecidableEq ι] (i₁ i₂ : r) (j₁ j₂ : ι) :
    crossSwapMask i₁ i₂ j₁ j₂ =
      Matrix.of fun i j ↦ if (i = i₁ ∨ i = i₂) ∧ (j = j₁ ∨ j = j₂) then 1 else 0 := by
  rfl

@[simp, grind =]
theorem crossSwapMask_apply [DecidableEq r] [DecidableEq ι]
    (i₁ i₂ : r) (j₁ j₂ : ι) (i : r) (j : ι) :
    crossSwapMask i₁ i₂ j₁ j₂ i j =
      if (i = i₁ ∨ i = i₂) ∧ (j = j₁ ∨ j = j₂) then 1 else 0 := by
  rfl

theorem crossSwapMask_apply_eq_zero_of_not_row [DecidableEq r] [DecidableEq ι]
    {i₁ i₂ : r} (j₁ j₂ : ι) {i : r} (hi₁ : i ≠ i₁) (hi₂ : i ≠ i₂) (j : ι) :
    crossSwapMask i₁ i₂ j₁ j₂ i j = 0 := by
  simp [hi₁, hi₂]

theorem crossSwapMask_apply_eq_zero_of_not_col [DecidableEq r] [DecidableEq ι]
    (i₁ i₂ : r) {j₁ j₂ : ι} {j : ι} (hj₁ : j ≠ j₁) (hj₂ : j ≠ j₂) (i : r) :
    crossSwapMask i₁ i₂ j₁ j₂ i j = 0 := by
  simp [hj₁, hj₂]

/-- The `2 × 2` cross swap (switch) on `H` at rows `(i₁, i₂)` and columns `(j₁, j₂)`, obtained
by toggling all four entries of `{i₁, i₂} × {j₁, j₂}` modulo `2`. -/
def crossSwap [DecidableEq r] [DecidableEq ι]
    (H : Matrix r ι (ZMod 2)) (i₁ i₂ : r) (j₁ j₂ : ι) : Matrix r ι (ZMod 2) :=
  H + crossSwapMask i₁ i₂ j₁ j₂

theorem crossSwap_def [DecidableEq r] [DecidableEq ι]
    (H : Matrix r ι (ZMod 2)) (i₁ i₂ : r) (j₁ j₂ : ι) :
    crossSwap H i₁ i₂ j₁ j₂ = H + crossSwapMask i₁ i₂ j₁ j₂ := by
  rfl

@[simp, grind =]
theorem crossSwap_apply [DecidableEq r] [DecidableEq ι]
    (H : Matrix r ι (ZMod 2)) (i₁ i₂ : r) (j₁ j₂ : ι) (i : r) (j : ι) :
    crossSwap H i₁ i₂ j₁ j₂ i j =
      H i j + if (i = i₁ ∨ i = i₂) ∧ (j = j₁ ∨ j = j₂) then 1 else 0 := by
  rfl

theorem crossSwap_apply_i₁_j₁ [DecidableEq r] [DecidableEq ι]
    {H : Matrix r ι (ZMod 2)} {i₁ i₂ : r} {j₁ j₂ : ι}
    (h : IsCrossSwapSite H i₁ i₂ j₁ j₂) :
    crossSwap H i₁ i₂ j₁ j₂ i₁ j₁ = 0 := by
  rw [crossSwap_apply, ite_eq_left_iff.mpr (by simp), h.1]
  decide

theorem crossSwap_apply_i₂_j₂ [DecidableEq r] [DecidableEq ι]
    {H : Matrix r ι (ZMod 2)} {i₁ i₂ : r} {j₁ j₂ : ι}
    (h : IsCrossSwapSite H i₁ i₂ j₁ j₂) :
    crossSwap H i₁ i₂ j₁ j₂ i₂ j₂ = 0 := by
  rw [crossSwap_apply, ite_eq_left_iff.mpr (by simp), h.2.1]
  decide

theorem crossSwap_apply_i₁_j₂ [DecidableEq r] [DecidableEq ι]
    {H : Matrix r ι (ZMod 2)} {i₁ i₂ : r} {j₁ j₂ : ι}
    (h : IsCrossSwapSite H i₁ i₂ j₁ j₂) :
    crossSwap H i₁ i₂ j₁ j₂ i₁ j₂ = 1 := by
  simp [h.2.2.1]

theorem crossSwap_apply_i₂_j₁ [DecidableEq r] [DecidableEq ι]
    {H : Matrix r ι (ZMod 2)} {i₁ i₂ : r} {j₁ j₂ : ι}
    (h : IsCrossSwapSite H i₁ i₂ j₁ j₂) :
    crossSwap H i₁ i₂ j₁ j₂ i₂ j₁ = 1 := by
  simp [h.2.2.2]

theorem crossSwap_apply_of_not_row [DecidableEq r] [DecidableEq ι]
    (H : Matrix r ι (ZMod 2)) {i₁ i₂ : r} (j₁ j₂ : ι)
    {i : r} (hi₁ : i ≠ i₁) (hi₂ : i ≠ i₂) (j : ι) :
    crossSwap H i₁ i₂ j₁ j₂ i j = H i j := by
  simp [hi₁, hi₂]

theorem crossSwap_apply_of_not_col [DecidableEq r] [DecidableEq ι]
    (H : Matrix r ι (ZMod 2)) (i₁ i₂ : r) {j₁ j₂ : ι}
    {j : ι} (hj₁ : j ≠ j₁) (hj₂ : j ≠ j₂) (i : r) :
    crossSwap H i₁ i₂ j₁ j₂ i j = H i j := by
  simp [hj₁, hj₂]

/-- Swapping `(i₁, i₂, j₁, j₂)` makes `(i₁, i₂, j₂, j₁)` a valid cross-swap site on the
resulting matrix. -/
theorem isCrossSwapSite_crossSwap [DecidableEq r] [DecidableEq ι]
    {H : Matrix r ι (ZMod 2)} {i₁ i₂ : r} {j₁ j₂ : ι}
    (h : IsCrossSwapSite H i₁ i₂ j₁ j₂) :
    IsCrossSwapSite (crossSwap H i₁ i₂ j₁ j₂) i₁ i₂ j₂ j₁ :=
  ⟨crossSwap_apply_i₁_j₂ h, crossSwap_apply_i₂_j₁ h,
    crossSwap_apply_i₁_j₁ h, crossSwap_apply_i₂_j₂ h⟩

/-- Applying a cross swap twice with swapped column arguments restores the original matrix. -/
theorem crossSwap_involutive [DecidableEq r] [DecidableEq ι]
    (H : Matrix r ι (ZMod 2)) (i₁ i₂ : r) (j₁ j₂ : ι) :
    crossSwap (crossSwap H i₁ i₂ j₁ j₂) i₁ i₂ j₂ j₁ = H := by
  ext i j
  simp only [crossSwap_apply]
  have hmask : (if (i = i₁ ∨ i = i₂) ∧ (j = j₂ ∨ j = j₁) then (1 : ZMod 2) else 0) =
      if (i = i₁ ∨ i = i₂) ∧ (j = j₁ ∨ j = j₂) then 1 else 0 := by
    simp only [or_comm]
  rw [hmask, add_assoc]
  split_ifs <;> simp [CharTwo.add_self_eq_zero]

private theorem card_filter_swap_two_entries {α : Type*} [Fintype α]
    {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (a b : α) (hpa : p a) (hpb : ¬ p b) (hqa : ¬ q a) (hqb : q b)
    (hother : ∀ x, x ≠ a → x ≠ b → (p x ↔ q x)) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
  classical
  let S := Finset.univ.filter p
  let T := Finset.univ.filter q
  have hS : S = insert a (S.erase a) := (Finset.insert_erase (by simp [S, hpa])).symm
  have hT : T = insert b (T.erase b) := (Finset.insert_erase (by simp [T, hqb])).symm
  have hEq : S.erase a = T.erase b := by
    ext x
    simp only [S, T, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hxa, hpx⟩
      have hxb : x ≠ b := fun h ↦ hpb (h ▸ hpx)
      exact ⟨hxb, (hother x hxa hxb).mp hpx⟩
    · rintro ⟨hxb, hqx⟩
      have hxa : x ≠ a := fun h ↦ hqa (h ▸ hqx)
      exact ⟨hxa, (hother x hxa hxb).mpr hqx⟩
  change S.card = T.card
  rw [hS, hT, Finset.card_insert_of_notMem (Finset.notMem_erase _ _),
    Finset.card_insert_of_notMem (Finset.notMem_erase _ _), hEq]

/-- A `2 × 2` cross swap preserves every row's Hamming weight. -/
theorem hammingNorm_row_crossSwap [Fintype ι] [DecidableEq r] [DecidableEq ι]
    {H : Matrix r ι (ZMod 2)} {i₁ i₂ : r} {j₁ j₂ : ι}
    (h : IsCrossSwapSite H i₁ i₂ j₁ j₂) (i : r) :
    hammingNorm ((crossSwap H i₁ i₂ j₁ j₂).row i) = hammingNorm (H.row i) := by
  by_cases hi₁ : i = i₁
  · subst hi₁
    simp only [hammingNorm, Matrix.row_apply]
    symm
    exact card_filter_swap_two_entries j₁ j₂
      (by simp [h.1]) (by simp [h.2.2.1])
      (by rw [crossSwap_apply_i₁_j₁ h]; simp)
      (by rw [crossSwap_apply_i₁_j₂ h]; simp)
      fun j hj₁ hj₂ ↦ by rw [crossSwap_apply_of_not_col H i i₂ hj₁ hj₂]
  · by_cases hi₂ : i = i₂
    · subst hi₂
      simp only [hammingNorm, Matrix.row_apply]
      symm
      exact card_filter_swap_two_entries j₂ j₁
        (by simp [h.2.1]) (by simp [h.2.2.2])
        (by rw [crossSwap_apply_i₂_j₂ h]; simp)
        (by rw [crossSwap_apply_i₂_j₁ h]; simp)
        fun j hj₂ hj₁ ↦ by rw [crossSwap_apply_of_not_col H i₁ i hj₁ hj₂]
    · have hrow : (crossSwap H i₁ i₂ j₁ j₂).row i = H.row i :=
        funext fun j ↦ crossSwap_apply_of_not_row H j₁ j₂ hi₁ hi₂ j
      rw [hrow]

/-- A `2 × 2` cross swap preserves every column's Hamming weight. -/
theorem hammingNorm_col_crossSwap [Fintype r] [DecidableEq r] [DecidableEq ι]
    {H : Matrix r ι (ZMod 2)} {i₁ i₂ : r} {j₁ j₂ : ι}
    (h : IsCrossSwapSite H i₁ i₂ j₁ j₂) (j : ι) :
    hammingNorm ((crossSwap H i₁ i₂ j₁ j₂).col j) = hammingNorm (H.col j) := by
  by_cases hj₁ : j = j₁
  · subst hj₁
    simp only [hammingNorm, Matrix.col_apply]
    symm
    exact card_filter_swap_two_entries i₁ i₂
      (by simp [h.1]) (by simp [h.2.2.2])
      (by rw [crossSwap_apply_i₁_j₁ h]; simp)
      (by rw [crossSwap_apply_i₂_j₁ h]; simp)
      fun i hi₁ hi₂ ↦ by rw [crossSwap_apply_of_not_row H j j₂ hi₁ hi₂]
  · by_cases hj₂ : j = j₂
    · subst hj₂
      simp only [hammingNorm, Matrix.col_apply]
      symm
      exact card_filter_swap_two_entries i₂ i₁
        (by simp [h.2.1]) (by simp [h.2.2.1])
        (by rw [crossSwap_apply_i₂_j₂ h]; simp)
        (by rw [crossSwap_apply_i₁_j₂ h]; simp)
        fun i hi₂ hi₁ ↦ by rw [crossSwap_apply_of_not_row H j₁ j hi₁ hi₂]
    · have hcol : (crossSwap H i₁ i₂ j₁ j₂).col j = H.col j :=
        funext fun i ↦ crossSwap_apply_of_not_col H i₁ i₂ hj₁ hj₂ i
      rw [hcol]

/-- A `2 × 2` cross swap preserves `(dV, dC)`-biregularity. -/
theorem isBiregular_crossSwap [Fintype r] [Fintype ι] [DecidableEq r] [DecidableEq ι]
    {H : Matrix r ι (ZMod 2)} {i₁ i₂ : r} {j₁ j₂ : ι}
    (h : IsCrossSwapSite H i₁ i₂ j₁ j₂) {dV dC : ℕ} (hb : Matrix.IsBiregular H dV dC) :
    Matrix.IsBiregular (crossSwap H i₁ i₂ j₁ j₂) dV dC := by
  rw [isBiregular_iff_hammingNorm] at hb ⊢
  exact ⟨fun j ↦ (hammingNorm_col_crossSwap h j).trans (hb.1 j),
    fun i ↦ (hammingNorm_row_crossSwap h i).trans (hb.2 i)⟩

/-- A `2 × 2` cross swap preserves the row-weight distribution (number of rows of each Hamming
weight `w`). -/
theorem card_filter_hammingNorm_row_crossSwap [Fintype r] [Fintype ι]
    [DecidableEq r] [DecidableEq ι]
    {H : Matrix r ι (ZMod 2)} {i₁ i₂ : r} {j₁ j₂ : ι}
    (h : IsCrossSwapSite H i₁ i₂ j₁ j₂) (w : ℕ) :
    (Finset.univ.filter fun i : r ↦ hammingNorm ((crossSwap H i₁ i₂ j₁ j₂).row i) = w).card =
      (Finset.univ.filter fun i : r ↦ hammingNorm (H.row i) = w).card := by
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hammingNorm_row_crossSwap h i]

/-- A `2 × 2` cross swap preserves the column-weight distribution (number of columns of each
Hamming weight `w`). -/
theorem card_filter_hammingNorm_col_crossSwap [Fintype r] [Fintype ι]
    [DecidableEq r] [DecidableEq ι]
    {H : Matrix r ι (ZMod 2)} {i₁ i₂ : r} {j₁ j₂ : ι}
    (h : IsCrossSwapSite H i₁ i₂ j₁ j₂) (w : ℕ) :
    (Finset.univ.filter fun j : ι ↦ hammingNorm ((crossSwap H i₁ i₂ j₁ j₂).col j) = w).card =
      (Finset.univ.filter fun j : ι ↦ hammingNorm (H.col j) = w).card := by
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hammingNorm_col_crossSwap h j]

end CrossSwap

end Papers.arxiv_2511_04634
