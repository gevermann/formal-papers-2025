module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Viet Hai Le, Thanh Phong Pham, Tuan Thanh
   Nguyen, Kui Cai, Kees A. Schouhamer Immink, "From One-Dimensional Codes to Two-Dimensional
   Codes: A Universal Framework for the Bounded-Weight Constraint", arXiv:2509.01240 (v1),
   https://arxiv.org/abs/2509.01240. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_01240.SwapLemmas
import TauCeti.InformationTheory.Hamming

/-!
# Divide-and-Conquer Matrix Balancing Procedure

This module formalizes the divide-and-conquer balancing procedure (Sections 3.1 and 3.2) and the
worked example in Figure 2 (`\label{example}`) from Viet Hai Le, Thanh Phong Pham, Tuan Thanh
Nguyen, Kui Cai, and Kees A. Schouhamer Immink, "From One-Dimensional Codes to Two-Dimensional
Codes: A Universal Framework for the Bounded-Weight Constraint" (`arXiv:2509.01240v1`).

## Main declarations

* `insertCol`, `removeCol`: inserting and removing a single column at index $\Gamma \in [0, N]$
  in a matrix of width $N + 1$, preserving array weight and row weights cleanly.
* `leftCols`, `rightCols`, `joinCols`: splitting an $m \times (N_1 + N_2)$ matrix horizontally
  into left and right blocks and inverse concatenation, with exact row-weight and total-weight
  additivity.
* `DCHistory`, `dcRedundancyBits`, `dcUnbalance`, `exists_dcBalance`: recursive divide-and-conquer
  balancing and deterministic unbalancing procedures on $m \times n$ binary matrices of total
  weight $\le \lfloor n \alpha \rfloor$, guaranteeing column weights $\le \lfloor \alpha \rfloor$,
  non-increasing row weights, lossless invertibility, and bit length bounded by the Section 3.3
  recurrence `dcRedundancyBits`.
* `figure2Array`, `figure2Balanced`, `figure2History`, `figure2_worked_example`: concrete
  verification of Figure 2 (`\label{example}`) with $S_1 \in \{0,1\}^{3 \times 5}$, $\alpha = 1.5$,
  indices $(\Gamma_1 = 2, t_1 = 5, \tau_1 = 2)$, $(\Gamma_2 = 0, t_2 = 0, \tau_2 = 0)$,
  $(t_3 = 2, \tau_3 = 2)$, $(t_4 = 0, \tau_4 = 0)$, producing columns of weight $\le 1$ and
  recovering $S_1$ losslessly.

## Source correspondence

* `3.tex` (`\label{mainresult}`):
  * Section 3.1 (`\label{main_section}`, lines 91–108): `DCHistory`, `dcRedundancyBits`.
  * Section 3.2 Case 1 (lines 127–142): `exists_balanceEqualSubarrays` (imported).
  * Section 3.2 Case 2a & Case 2b (lines 145–169): `removeCol`, `insertCol`,
    `exists_balanceOddSubarrays`, `dcUnbalance`, `exists_dcBalance`.
  * Figure 2 (`\label{example}`, lines 231–235, `ISTA_ex_2_ver_1_final.png`): `figure2Array`,
    `figure2_worked_example`.
-/

public section

namespace Papers.arxiv_2509_01240

section ColumnSplitAndExclude

/-- Remove column `k` from an $m \times (N + 1)$ matrix, yielding an $m \times N$ matrix. -/
def removeCol {α : Type*} {m N : ℕ} (M : Matrix (Fin m) (Fin (N + 1)) α)
    (k : Fin (N + 1)) : Matrix (Fin m) (Fin N) α :=
  fun i j ↦ M i (k.succAbove j)

/-- Extract column `k` of an $m \times N$ matrix as a vector of length $m$. -/
def getCol {α : Type*} {m N : ℕ} (M : Matrix (Fin m) (Fin N) α) (k : Fin N) :
    Fin m → α :=
  fun i ↦ M i k

/-- Insert column `col` at position `k` into an $m \times N$ matrix, producing an
$m \times (N + 1)$ matrix. -/
def insertCol {α : Type*} {m N : ℕ} (M : Matrix (Fin m) (Fin N) α)
    (k : Fin (N + 1)) (col : Fin m → α) : Matrix (Fin m) (Fin (N + 1)) α :=
  fun i ↦ Fin.insertNth k (col i) (M i)

/-- Entrywise evaluation of `removeCol`. -/
@[simp]
theorem removeCol_apply {α : Type*} {m N : ℕ} (M : Matrix (Fin m) (Fin (N + 1)) α)
    (k : Fin (N + 1)) (i : Fin m) (j : Fin N) :
    removeCol M k i j = M i (k.succAbove j) := by
  unfold removeCol
  rfl

/-- Entrywise evaluation of `getCol`. -/
@[simp]
theorem getCol_apply {α : Type*} {m N : ℕ} (M : Matrix (Fin m) (Fin N) α)
    (k : Fin N) (i : Fin m) :
    getCol M k i = M i k := by
  unfold getCol
  rfl

/-- Entrywise evaluation of `insertCol`. -/
@[simp]
theorem insertCol_apply {α : Type*} {m N : ℕ} (M : Matrix (Fin m) (Fin N) α)
    (k : Fin (N + 1)) (col : Fin m → α) (i : Fin m) (j : Fin (N + 1)) :
    insertCol M k col i j = Fin.insertNth (α := fun _ ↦ α) k (col i) (M i) j := by
  unfold insertCol
  rfl

/-- Removing the inserted column `k` returns the original matrix `M`. -/
@[simp]
theorem removeCol_insertCol {α : Type*} {m N : ℕ} (M : Matrix (Fin m) (Fin N) α)
    (k : Fin (N + 1)) (col : Fin m → α) :
    removeCol (insertCol M k col) k = M := by
  ext i j
  simp [removeCol, insertCol]

/-- Reading the inserted column `k` returns `col`. -/
@[simp]
theorem getCol_insertCol {α : Type*} {m N : ℕ} (M : Matrix (Fin m) (Fin N) α)
    (k : Fin (N + 1)) (col : Fin m → α) :
    getCol (insertCol M k col) k = col := by
  ext i
  simp [getCol, insertCol]

/-- Inserting the removed column back at `k` reconstructs the original matrix `M`. -/
@[simp]
theorem insertCol_removeCol {α : Type*} {m N : ℕ} (M : Matrix (Fin m) (Fin (N + 1)) α)
    (k : Fin (N + 1)) :
    insertCol (removeCol M k) k (getCol M k) = M := by
  ext i j
  by_cases hjk : j = k
  · subst hjk
    simp [insertCol, getCol]
  · obtain ⟨j', rfl⟩ := Fin.exists_succAbove_eq hjk
    simp [insertCol, removeCol]

/-- Removing column `k` decomposes the row weight as the remaining row weight plus the entry at
column `k`. -/
theorem hammingNorm_row_removeCol_add {m N : ℕ} (M : Matrix (Fin m) (Fin (N + 1)) (ZMod 2))
    (k : Fin (N + 1)) (i : Fin m) :
    hammingNorm (removeCol M k i) + (if M i k = 0 then 0 else 1) = hammingNorm (M i) := by
  classical
  have h1 : hammingNorm (M i) = ∑ j : Fin (N + 1), if M i j ≠ 0 then 1 else 0 := by
    rw [hammingNorm, Finset.card_filter]
  have h2 : hammingNorm (removeCol M k i) =
      ∑ j : Fin N, if M i (k.succAbove j) ≠ 0 then 1 else 0 := by
    rw [hammingNorm, Finset.card_filter]
    rfl
  have hsum : ∑ j : Fin (N + 1), (if M i j ≠ 0 then 1 else 0) =
      (if M i k ≠ 0 then 1 else 0) +
        ∑ j : Fin N, (if M i (k.succAbove j) ≠ 0 then 1 else 0) :=
    Fin.sum_univ_succAbove (fun j ↦ if M i j ≠ 0 then 1 else 0) k
  rw [h1, h2, hsum]
  by_cases h0 : M i k = 0 <;> simp [h0, Nat.add_comm]

/-- Inserting a column increases each row weight by at most the weight of that column entry. -/
theorem hammingNorm_row_insertCol {m N : ℕ} (M : Matrix (Fin m) (Fin N) (ZMod 2))
    (k : Fin (N + 1)) (col : Fin m → ZMod 2) (i : Fin m) :
    hammingNorm (insertCol M k col i) =
      hammingNorm (M i) + (if col i = 0 then 0 else 1) := by
  have h := hammingNorm_row_removeCol_add (insertCol M k col) k i
  have hcol : insertCol M k col i k = col i := by simp [insertCol]
  rw [removeCol_insertCol, hcol] at h
  exact h.symm

/-- Total array weight decomposes under `removeCol` as `wt(M \ k) + wt(col_k) = wt(M)`. -/
theorem arrayWeight_removeCol_add {m N : ℕ} (M : Matrix (Fin m) (Fin (N + 1)) (ZMod 2))
    (k : Fin (N + 1)) :
    arrayWeight (removeCol M k) + hammingNorm (getCol M k) = arrayWeight M := by
  classical
  rw [arrayWeight_eq_sum_rows, arrayWeight_eq_sum_rows]
  have hcol : hammingNorm (getCol M k) = ∑ i : Fin m, (if M i k = 0 then 0 else 1) := by
    have hnorm : hammingNorm (getCol M k) = ∑ i : Fin m, if M i k ≠ 0 then 1 else 0 := by
      rw [hammingNorm, Finset.card_filter]
      rfl
    rw [hnorm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases h0 : M i k = 0 <;> simp [h0]
  rw [hcol, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ hammingNorm_row_removeCol_add M k i

/-- Total array weight of `insertCol M k col` equals `wt(M) + wt(col)`. -/
theorem arrayWeight_insertCol {m N : ℕ} (M : Matrix (Fin m) (Fin N) (ZMod 2))
    (k : Fin (N + 1)) (col : Fin m → ZMod 2) :
    arrayWeight (insertCol M k col) = arrayWeight M + hammingNorm col := by
  have h := arrayWeight_removeCol_add (insertCol M k col) k
  rw [removeCol_insertCol, getCol_insertCol] at h
  exact h.symm

/-- Every $m \times (N + 1)$ matrix has a column of minimum weight whose weight is at most
$\mathrm{wt}(M) / (N + 1)$, so removing it leaves total weight strictly above $N \alpha$ whenever
$\mathrm{wt}(M) > (N + 1)\alpha$ and $N > 0$. -/
theorem exists_minWeight_removeCol {m N : ℕ} (hN : 0 < N) {α : ℝ}
    (M : Matrix (Fin m) (Fin (N + 1)) (ZMod 2))
    (hgt : ((N + 1 : ℕ) : ℝ) * α < (arrayWeight M : ℝ)) :
    ∃ k : Fin (N + 1), (N : ℝ) * α < (arrayWeight (removeCol M k) : ℝ) := by
  classical
  let w : Fin (N + 1) → ℕ := fun k ↦ hammingNorm (getCol M k)
  have hsum : ∑ k : Fin (N + 1), w k = arrayWeight M := by
    rw [arrayWeight_eq_sum_cols]
    rfl
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (N + 1))) w
    ⟨0, Finset.mem_univ _⟩
  have hk_bound : (N + 1) * w k₀ ≤ arrayWeight M := by
    have hle : ∑ k : Fin (N + 1), w k₀ ≤ ∑ k : Fin (N + 1), w k :=
      Finset.sum_le_sum fun k _ ↦ hk₀ k (Finset.mem_univ k)
    simpa [Finset.sum_const, smul_eq_mul, hsum] using hle
  have hrem : arrayWeight (removeCol M k₀) + w k₀ = arrayWeight M :=
    arrayWeight_removeCol_add M k₀
  have hN_mul : N * arrayWeight M ≤ (N + 1) * arrayWeight (removeCol M k₀) := by
    have h1 : (N + 1) * w k₀ ≤ arrayWeight M := hk_bound
    have h2 : arrayWeight (removeCol M k₀) = arrayWeight M - w k₀ := by omega
    nlinarith
  refine ⟨k₀, ?_⟩
  have hcast : (N : ℝ) * (arrayWeight M : ℝ) ≤
      ((N + 1 : ℕ) : ℝ) * (arrayWeight (removeCol M k₀) : ℝ) := by
    exact_mod_cast hN_mul
  have hlt1 : ((N + 1 : ℕ) : ℝ) * ((N : ℝ) * α) < (N : ℝ) * (arrayWeight M : ℝ) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hmul := mul_lt_mul_of_pos_left hgt hNpos
    linarith
  have hlt2 : ((N + 1 : ℕ) : ℝ) * ((N : ℝ) * α) <
      ((N + 1 : ℕ) : ℝ) * (arrayWeight (removeCol M k₀) : ℝ) := lt_of_lt_of_le hlt1 hcast
  exact lt_of_mul_lt_mul_left hlt2 (by positivity)

/-- Every $m \times (N + 1)$ matrix has a column of maximum weight whose weight is at least
$\mathrm{wt}(M) / (N + 1)$, so removing it leaves total weight strictly below $N \alpha$ whenever
$\mathrm{wt}(M) < (N + 1)\alpha$ and $N > 0$. -/
theorem exists_maxWeight_removeCol {m N : ℕ} (hN : 0 < N) {α : ℝ}
    (M : Matrix (Fin m) (Fin (N + 1)) (ZMod 2))
    (hlt : (arrayWeight M : ℝ) < ((N + 1 : ℕ) : ℝ) * α) :
    ∃ k : Fin (N + 1), (arrayWeight (removeCol M k) : ℝ) < (N : ℝ) * α := by
  classical
  let w : Fin (N + 1) → ℕ := fun k ↦ hammingNorm (getCol M k)
  have hsum : ∑ k : Fin (N + 1), w k = arrayWeight M := by
    rw [arrayWeight_eq_sum_cols]
    rfl
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (N + 1))) w
    ⟨0, Finset.mem_univ _⟩
  have hk_bound : arrayWeight M ≤ (N + 1) * w k₀ := by
    have hle : ∑ k : Fin (N + 1), w k ≤ ∑ k : Fin (N + 1), w k₀ :=
      Finset.sum_le_sum fun k _ ↦ hk₀ k (Finset.mem_univ k)
    simpa [Finset.sum_const, smul_eq_mul, hsum] using hle
  have hrem : arrayWeight (removeCol M k₀) + w k₀ = arrayWeight M :=
    arrayWeight_removeCol_add M k₀
  have hN_mul : (N + 1) * arrayWeight (removeCol M k₀) ≤ N * arrayWeight M := by
    have h1 : arrayWeight M ≤ (N + 1) * w k₀ := hk_bound
    have h2 : arrayWeight (removeCol M k₀) + w k₀ = arrayWeight M := hrem
    nlinarith
  refine ⟨k₀, ?_⟩
  have hcast : ((N + 1 : ℕ) : ℝ) * (arrayWeight (removeCol M k₀) : ℝ) ≤
      (N : ℝ) * (arrayWeight M : ℝ) := by
    exact_mod_cast hN_mul
  have hNposR : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmul := mul_lt_mul_of_pos_left hlt hNposR
  have hlt2 : (N : ℝ) * (arrayWeight M : ℝ) < ((N + 1 : ℕ) : ℝ) * ((N : ℝ) * α) := by
    linarith
  have hlt3 : ((N + 1 : ℕ) : ℝ) * (arrayWeight (removeCol M k₀) : ℝ) <
      ((N + 1 : ℕ) : ℝ) * ((N : ℝ) * α) := lt_of_le_of_lt hcast hlt2
  exact lt_of_mul_lt_mul_left hlt3 (by positivity)

/-- Left $m \times N_1$ block of an $m \times (N_1 + N_2)$ matrix. -/
def leftCols {α : Type*} {m N₁ N₂ : ℕ} (M : Matrix (Fin m) (Fin (N₁ + N₂)) α) :
    Matrix (Fin m) (Fin N₁) α :=
  fun i j ↦ M i (Fin.castAdd N₂ j)

/-- Right $m \times N_2$ block of an $m \times (N_1 + N_2)$ matrix. -/
def rightCols {α : Type*} {m N₁ N₂ : ℕ} (M : Matrix (Fin m) (Fin (N₁ + N₂)) α) :
    Matrix (Fin m) (Fin N₂) α :=
  fun i j ↦ M i (Fin.natAdd N₁ j)

/-- Horizontal concatenation of an $m \times N_1$ matrix and an $m \times N_2$ matrix. -/
def joinCols {α : Type*} {m N₁ N₂ : ℕ} (L : Matrix (Fin m) (Fin N₁) α)
    (R : Matrix (Fin m) (Fin N₂) α) : Matrix (Fin m) (Fin (N₁ + N₂)) α :=
  fun i ↦ seqConcat (L i) (R i)

/-- Entrywise evaluation of `leftCols`. -/
@[simp]
theorem leftCols_apply {α : Type*} {m N₁ N₂ : ℕ} (M : Matrix (Fin m) (Fin (N₁ + N₂)) α)
    (i : Fin m) (j : Fin N₁) :
    leftCols M i j = M i (Fin.castAdd N₂ j) := by
  unfold leftCols
  rfl

/-- Entrywise evaluation of `rightCols`. -/
@[simp]
theorem rightCols_apply {α : Type*} {m N₁ N₂ : ℕ} (M : Matrix (Fin m) (Fin (N₁ + N₂)) α)
    (i : Fin m) (j : Fin N₂) :
    rightCols M i j = M i (Fin.natAdd N₁ j) := by
  unfold rightCols
  rfl

/-- Entrywise evaluation of `joinCols`. -/
@[simp]
theorem joinCols_apply {α : Type*} {m N₁ N₂ : ℕ} (L : Matrix (Fin m) (Fin N₁) α)
    (R : Matrix (Fin m) (Fin N₂) α) (i : Fin m) (j : Fin (N₁ + N₂)) :
    joinCols L R i j = seqConcat (L i) (R i) j := by
  unfold joinCols
  rfl

@[simp]
theorem leftCols_joinCols {α : Type*} {m N₁ N₂ : ℕ} (L : Matrix (Fin m) (Fin N₁) α)
    (R : Matrix (Fin m) (Fin N₂) α) :
    leftCols (joinCols L R) = L := by
  ext i j
  simp [leftCols, joinCols]

@[simp]
theorem rightCols_joinCols {α : Type*} {m N₁ N₂ : ℕ} (L : Matrix (Fin m) (Fin N₁) α)
    (R : Matrix (Fin m) (Fin N₂) α) :
    rightCols (joinCols L R) = R := by
  ext i j
  simp [rightCols, joinCols]

@[simp]
theorem joinCols_leftCols_rightCols {α : Type*} {m N₁ N₂ : ℕ}
    (M : Matrix (Fin m) (Fin (N₁ + N₂)) α) :
    joinCols (leftCols M) (rightCols M) = M := by
  ext i j
  refine Fin.addCases (fun j₁ ↦ by simp [joinCols, leftCols])
    (fun j₂ ↦ by simp [joinCols, rightCols]) j

@[simp]
theorem hammingNorm_row_joinCols {m N₁ N₂ : ℕ} (L : Matrix (Fin m) (Fin N₁) (ZMod 2))
    (R : Matrix (Fin m) (Fin N₂) (ZMod 2)) (i : Fin m) :
    hammingNorm (joinCols L R i) = hammingNorm (L i) + hammingNorm (R i) := by
  simp [joinCols]

@[simp]
theorem arrayWeight_joinCols {m N₁ N₂ : ℕ} (L : Matrix (Fin m) (Fin N₁) (ZMod 2))
    (R : Matrix (Fin m) (Fin N₂) (ZMod 2)) :
    arrayWeight (joinCols L R) = arrayWeight L + arrayWeight R := by
  simp [arrayWeight_eq_sum_rows, Finset.sum_add_distrib]

theorem arrayWeight_leftCols_add_rightCols {m N₁ N₂ : ℕ}
    (M : Matrix (Fin m) (Fin (N₁ + N₂)) (ZMod 2)) :
    arrayWeight (leftCols M) + arrayWeight (rightCols M) = arrayWeight M := by
  conv_rhs => rw [← joinCols_leftCols_rightCols M, arrayWeight_joinCols]

end ColumnSplitAndExclude

section OddBalancingAndRecursion

/-- Recovery operation for two subarrays $L' \in \{0,1\}^{m \times (N + 1)}$ and
$R' \in \{0,1\}^{m \times N}$ (Section 3.2, Case 2).
Uses $1$-based excluding index $\Gamma \in \{0, 1, \dots, N + 1\}$ ($\Gamma = 0$ means no
column excluded / no swap), swapping index $t$, and flipping index $\tau \in \{0, 1, 2\}$. -/
def unbalanceOddSubarrays {m N : ℕ} (hm : 0 < m) (γ t : ℕ) (τ : Fin 3)
    (L' : Matrix (Fin m) (Fin (N + 1)) (ZMod 2)) (R' : Matrix (Fin m) (Fin N) (ZMod 2)) :
    Matrix (Fin m) (Fin (N + 1)) (ZMod 2) × Matrix (Fin m) (Fin N) (ZMod 2) :=
  if _hγ : 1 ≤ γ ∧ γ ≤ N + 1 then
    let k : Fin (N + 1) := ⟨γ - 1, by omega⟩
    let Lrem' := removeCol L' k
    let colk := getCol L' k
    let recPair := unbalanceEqualSubarrays hm t τ Lrem' R'
    (insertCol recPair.1 k colk, recPair.2)
  else
    (L', R')

@[simp]
theorem unbalanceOddSubarrays_zero {m N : ℕ} (hm : 0 < m)
    (L' : Matrix (Fin m) (Fin (N + 1)) (ZMod 2)) (R' : Matrix (Fin m) (Fin N) (ZMod 2)) :
    unbalanceOddSubarrays hm 0 0 0 L' R' = (L', R') := by
  simp [unbalanceOddSubarrays]

/-- Helper bound `⌊(2 * N + 1) * x⌋.toNat ≤ ⌊(N + 1) * x⌋.toNat + ⌊N * x⌋.toNat + 1`
for `x ≥ 0`. -/
private theorem floor_odd_mul_toNat_le {N : ℕ} {x : ℝ} (hx : 0 ≤ x) :
    Int.toNat (Int.floor (((2 * N + 1 : ℕ) : ℝ) * x)) ≤
      Int.toNat (Int.floor (((N + 1 : ℕ) : ℝ) * x)) +
        Int.toNat (Int.floor ((N : ℝ) * x)) + 1 := by
  have h2 : ((N + 1 : ℕ) : ℝ) * x <
      ((Int.floor (((N + 1 : ℕ) : ℝ) * x) : ℤ) : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have h3 : (N : ℝ) * x < ((Int.floor ((N : ℝ) * x) : ℤ) : ℝ) + 1 :=
    Int.lt_floor_add_one _
  have hnat : ((2 * N + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) + (N : ℝ) := by push_cast; ring
  have hsum_lt : ((2 * N + 1 : ℕ) : ℝ) * x <
      ((Int.floor (((N + 1 : ℕ) : ℝ) * x) + Int.floor ((N : ℝ) * x) + 2 : ℤ) : ℝ) := by
    rw [hnat, add_mul]
    have h4 : ((N + 1 : ℕ) : ℝ) * x + (N : ℝ) * x <
        ((Int.floor (((N + 1 : ℕ) : ℝ) * x) : ℤ) : ℝ) +
          ((Int.floor ((N : ℝ) * x) : ℤ) : ℝ) + 2 := by
      linarith
    have hcast :
        (((Int.floor (((N + 1 : ℕ) : ℝ) * x) + Int.floor ((N : ℝ) * x) + 2 : ℤ) : ℝ)) =
        ((Int.floor (((N + 1 : ℕ) : ℝ) * x) : ℤ) : ℝ) +
          ((Int.floor ((N : ℝ) * x) : ℤ) : ℝ) + 2 := by
      push_cast; ring
    linarith
  have hfl_lt : ((Int.floor (((2 * N + 1 : ℕ) : ℝ) * x) : ℤ) : ℝ) <
      ((Int.floor (((N + 1 : ℕ) : ℝ) * x) + Int.floor ((N : ℝ) * x) + 2 : ℤ) : ℝ) :=
    lt_of_le_of_lt (Int.floor_le _) hsum_lt
  have hfl_int : Int.floor (((2 * N + 1 : ℕ) : ℝ) * x) <
      Int.floor (((N + 1 : ℕ) : ℝ) * x) + Int.floor ((N : ℝ) * x) + 2 :=
    Int.cast_lt.mp hfl_lt
  have hnn1 : 0 ≤ Int.floor (((N + 1 : ℕ) : ℝ) * x) := Int.floor_nonneg.mpr (by positivity)
  have hnn2 : 0 ≤ Int.floor ((N : ℝ) * x) := Int.floor_nonneg.mpr (by positivity)
  omega

/-- Balancing an odd-width split `(L, R)` where `L` has `N + 1` columns and `R` has `N` columns
(`N ≥ 1`), with `wt(L) + wt(R) ≤ ⌊(2N + 1)α⌋`, `α > 0` (Case 2a and Case 2b of Section 3.2). -/
theorem exists_balanceOddSubarrays {m N : ℕ} {α : ℝ} (hm : 0 < m) (hN : 0 < N)
    (hα : 0 < α) (L : Matrix (Fin m) (Fin (N + 1)) (ZMod 2))
    (R : Matrix (Fin m) (Fin N) (ZMod 2))
    (htot : arrayWeight L + arrayWeight R ≤
      Int.toNat (Int.floor (((2 * N + 1 : ℕ) : ℝ) * α))) :
    ∃ (γ t : ℕ) (τ : Fin 3)
      (L' : Matrix (Fin m) (Fin (N + 1)) (ZMod 2)) (R' : Matrix (Fin m) (Fin N) (ZMod 2)),
      γ ≤ N + 1 ∧ t ≤ m * N ∧
      arrayWeight L' ≤ Int.toNat (Int.floor (((N + 1 : ℕ) : ℝ) * α)) ∧
      arrayWeight R' ≤ Int.toNat (Int.floor ((N : ℝ) * α)) ∧
      (∀ i : Fin m, hammingNorm (L' i) + hammingNorm (R' i) ≤
        hammingNorm (L i) + hammingNorm (R i)) ∧
      unbalanceOddSubarrays hm γ t τ L' R' = (L, R) := by
  let thrL := Int.toNat (Int.floor (((N + 1 : ℕ) : ℝ) * α))
  let thrR := Int.toNat (Int.floor ((N : ℝ) * α))
  have hNa_pos : 0 < (N : ℝ) * α := mul_pos (Nat.cast_pos.mpr hN) hα
  have hN1a_pos : 0 < ((N + 1 : ℕ) : ℝ) * α := mul_pos (by positivity) hα
  have hthr_sum := floor_odd_mul_toNat_le (N := N) (le_of_lt hα)
  by_cases hboth : arrayWeight L ≤ thrL ∧ arrayWeight R ≤ thrR
  · refine ⟨0, 0, 0, L, R, Nat.zero_le _, Nat.zero_le _, hboth.1, hboth.2, fun _ ↦ le_rfl, ?_⟩
    exact unbalanceOddSubarrays_zero hm L R
  · have hmn_pos : 0 < m * N := Nat.mul_pos hm hN
    have hsum_le : arrayWeight L + arrayWeight R ≤ thrL + thrR + 1 :=
      le_trans htot hthr_sum
    by_cases hL_gt_thr : thrL < arrayWeight L
    · -- Case 2a: wt(L) > thrL, hence wt(L) > (N+1)α and wt(R) < Nα
      have hL_gt : ((N + 1 : ℕ) : ℝ) * α < (arrayWeight L : ℝ) := by
        have hnnL : 0 ≤ Int.floor (((N + 1 : ℕ) : ℝ) * α) :=
          Int.floor_nonneg.mpr (le_of_lt hN1a_pos)
        have h1 : Int.floor (((N + 1 : ℕ) : ℝ) * α) + 1 ≤ (arrayWeight L : ℤ) := by omega
        have h2 : ((Int.floor (((N + 1 : ℕ) : ℝ) * α) + 1 : ℤ) : ℝ) ≤ (arrayWeight L : ℝ) := by
          simpa using (Int.cast_le (R := ℝ)).mpr h1
        have h3 : ((N + 1 : ℕ) : ℝ) * α <
            ((Int.floor (((N + 1 : ℕ) : ℝ) * α) + 1 : ℤ) : ℝ) := by
          push_cast; exact Int.lt_floor_add_one _
        linarith
      have hR_le : arrayWeight R ≤ thrR := by omega
      have hR_lt : (arrayWeight R : ℝ) < (N : ℝ) * α := by
        have hnnL : 0 ≤ Int.floor (((N + 1 : ℕ) : ℝ) * α) :=
          Int.floor_nonneg.mpr (le_of_lt hN1a_pos)
        have hnnR : 0 ≤ Int.floor ((N : ℝ) * α) := Int.floor_nonneg.mpr (le_of_lt hNa_pos)
        by_cases hReq : arrayWeight R = thrR
        · have hLeq : arrayWeight L = thrL + 1 := by omega
          have hfl_eq : Int.toNat (Int.floor (((2 * N + 1 : ℕ) : ℝ) * α)) = thrL + thrR + 1 := by
            omega
          have h2nn : 0 ≤ Int.floor (((2 * N + 1 : ℕ) : ℝ) * α) :=
            Int.floor_nonneg.mpr (by positivity)
          have hfl1 : ((Int.floor (((2 * N + 1 : ℕ) : ℝ) * α) : ℤ) : ℝ) ≤
              ((2 * N + 1 : ℕ) : ℝ) * α := Int.floor_le _
          have hfl2 : (Int.floor (((2 * N + 1 : ℕ) : ℝ) * α) : ℤ) =
              ((thrL : ℤ) + (thrR : ℤ) + 1) := by omega
          rw [hfl2] at hfl1
          have hflL : ((N + 1 : ℕ) : ℝ) * α < ((thrL : ℕ) : ℝ) + 1 := by
            have hlt1 := Int.lt_floor_add_one (((N + 1 : ℕ) : ℝ) * α)
            have hteq : (thrL : ℤ) = Int.floor (((N + 1 : ℕ) : ℝ) * α) := by omega
            have hteqR : ((thrL : ℕ) : ℝ) = ((Int.floor (((N + 1 : ℕ) : ℝ) * α) : ℤ) : ℝ) := by
              exact_mod_cast hteq
            linarith
          have hnat : ((2 * N + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) + (N : ℝ) := by push_cast; ring
          rw [hnat, add_mul] at hfl1
          have hcast_sum : (((thrL : ℤ) + (thrR : ℤ) + 1 : ℤ) : ℝ) =
              ((thrL : ℕ) : ℝ) + ((thrR : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hcast_sum] at hfl1
          have hR_eqR : (arrayWeight R : ℝ) = ((thrR : ℕ) : ℝ) := by exact_mod_cast hReq
          linarith
        · have hR_lt_thr : arrayWeight R < thrR := by omega
          have h1 : (arrayWeight R : ℝ) < (thrR : ℝ) := Nat.cast_lt.mpr hR_lt_thr
          have h2 : (thrR : ℝ) ≤ (N : ℝ) * α := by
            have hfl := Int.floor_le ((N : ℝ) * α)
            have hteq : (thrR : ℤ) = Int.floor ((N : ℝ) * α) := by omega
            have hteqR : ((thrR : ℕ) : ℝ) = ((Int.floor ((N : ℝ) * α) : ℤ) : ℝ) := by
              exact_mod_cast hteq
            linarith
          linarith
      obtain ⟨k, hk_gt⟩ := exists_minWeight_removeCol hN L hL_gt
      let Lrem := removeCol L k
      let colk := getCol L k
      have hLrem_gt : (N : ℝ) * α < (arrayWeight Lrem : ℝ) := hk_gt
      rw [arrayWeight_eq_hammingNorm_colMajor Lrem] at hLrem_gt
      rw [arrayWeight_eq_hammingNorm_colMajor R] at hR_lt
      rcases exists_minimal_swapPrefix_ceil hmn_pos
        (colMajorFlattenEquiv m N Lrem) (colMajorFlattenEquiv m N R) hLrem_gt hR_lt with
        ⟨t, ht1, htn, hwt_R', _, ht_sub, hbit⟩
      let i₀ := colMajorRow hm t ht1 htn
      let j₀ := colMajorCol hm t ht1 htn
      let SL := swapMatrixCols t Lrem R
      let SR := swapMatrixCols t R Lrem
      have hbit_SR : SR i₀ j₀ = 1 := by
        have hlin : j₀.val * m + i₀.val = t - 1 := colMajorCol_mul_add_colMajorRow hm t ht1 htn
        have hval_cast : (Fin.cast (Nat.mul_comm N m) (finProdFinEquiv (j₀, i₀))).val = t - 1 := by
          simpa [finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using hlin
        have hidx : Fin.cast (Nat.mul_comm N m) (finProdFinEquiv (j₀, i₀)) = ⟨t - 1, ht_sub⟩ :=
          Fin.ext hval_cast
        have hSR_def : SR i₀ j₀ =
            swapPrefix t (colMajorFlattenEquiv m N R) (colMajorFlattenEquiv m N Lrem)
              ⟨t - 1, ht_sub⟩ := by
          simp only [SR, swapMatrixCols_def, colMajorFlattenEquiv_symm_apply]
          rw [hidx]
        rw [hSR_def, hbit]
      let R' := flipBitAt SR i₀ j₀
      have hwt_SR : arrayWeight SR = thrR + 1 := by
        simpa [SR, arrayWeight_swapMatrixCols, thrR] using hwt_R'
      have hwt_R'_flip : arrayWeight R' ≤ thrR := by
        have hflip : arrayWeight R' + 1 = arrayWeight SR :=
          arrayWeight_flipBitAt_eq_sub_one hbit_SR
        omega
      let L' := insertCol SL k colk
      have hwt_L' : arrayWeight L' ≤ thrL := by
        have hcons_swap : arrayWeight SL + arrayWeight SR = arrayWeight Lrem + arrayWeight R := by
          rw [arrayWeight_swapMatrixCols, arrayWeight_swapMatrixCols,
            arrayWeight_eq_hammingNorm_colMajor Lrem, arrayWeight_eq_hammingNorm_colMajor R]
          exact hammingNorm_swapPrefix_add_symm t _ _
        have hcol_add : arrayWeight Lrem + hammingNorm colk = arrayWeight L :=
          arrayWeight_removeCol_add L k
        have hins : arrayWeight L' = arrayWeight SL + hammingNorm colk :=
          arrayWeight_insertCol SL k colk
        omega
      have hrows : ∀ i : Fin m, hammingNorm (L' i) + hammingNorm (R' i) ≤
          hammingNorm (L i) + hammingNorm (R i) := by
        intro i
        have h1 : hammingNorm (L' i) = hammingNorm (SL i) + (if colk i = 0 then 0 else 1) :=
          hammingNorm_row_insertCol SL k colk i
        have h2 : hammingNorm (R' i) ≤ hammingNorm (SR i) :=
          hammingNorm_row_flipBitAt_le SR i₀ j₀ i
        have h3 : hammingNorm (SL i) + hammingNorm (SR i) =
            hammingNorm (Lrem i) + hammingNorm (R i) :=
          hammingNorm_row_swapMatrixCols_add t Lrem R i
        have h4 : hammingNorm (Lrem i) + (if L i k = 0 then 0 else 1) = hammingNorm (L i) :=
          hammingNorm_row_removeCol_add L k i
        have hcol_eq : (if colk i = 0 then 0 else 1) = (if L i k = 0 then 0 else 1) := rfl
        omega
      have hrec : unbalanceOddSubarrays hm (k.val + 1) t 2 L' R' = (L, R) := by
        have hk1 : 1 ≤ k.val + 1 ∧ k.val + 1 ≤ N + 1 := ⟨by omega, k.isLt⟩
        have hk_fin : (⟨(k.val + 1) - 1, by omega⟩ : Fin (N + 1)) = k := Fin.ext (by simp)
        have hsub : unbalanceEqualSubarrays hm t 2 (removeCol L' k) R' = (Lrem, R) := by
          rw [show removeCol L' k = SL from removeCol_insertCol SL k colk]
          exact unbalanceEqualSubarrays_correct hm t 2 Lrem R SL R'
            (Or.inr ⟨ht1, htn, Or.inr ⟨rfl, hbit_SR, rfl, rfl⟩⟩)
        rw [unbalanceOddSubarrays]
        split_ifs
        · dsimp only
          rw [hk_fin, show getCol L' k = colk from getCol_insertCol SL k colk, hsub]
          exact Prod.ext (insertCol_removeCol L k) rfl
      exact ⟨k.val + 1, t, 2, L', R', k.isLt, htn, hwt_L', hwt_R'_flip, hrows, hrec⟩
    · -- Case 2b: wt(L) ≤ thrL, hence wt(R) > thrR, so wt(L) < (N+1)α and wt(R) > Nα
      have hL_le : arrayWeight L ≤ thrL := Nat.le_of_not_lt hL_gt_thr
      have hR_gt_thr : thrR < arrayWeight R := by
        by_contra hcon
        exact hboth ⟨hL_le, Nat.le_of_not_lt hcon⟩
      have hR_gt : (N : ℝ) * α < (arrayWeight R : ℝ) := by
        have hnnR : 0 ≤ Int.floor ((N : ℝ) * α) := Int.floor_nonneg.mpr (le_of_lt hNa_pos)
        have h1 : Int.floor ((N : ℝ) * α) + 1 ≤ (arrayWeight R : ℤ) := by omega
        have h2 : ((Int.floor ((N : ℝ) * α) + 1 : ℤ) : ℝ) ≤ (arrayWeight R : ℝ) := by
          simpa using (Int.cast_le (R := ℝ)).mpr h1
        have h3 : (N : ℝ) * α < ((Int.floor ((N : ℝ) * α) + 1 : ℤ) : ℝ) := by
          push_cast; exact Int.lt_floor_add_one _
        linarith
      have hL_lt : (arrayWeight L : ℝ) < ((N + 1 : ℕ) : ℝ) * α := by
        have hnnL : 0 ≤ Int.floor (((N + 1 : ℕ) : ℝ) * α) :=
          Int.floor_nonneg.mpr (le_of_lt hN1a_pos)
        have hnnR : 0 ≤ Int.floor ((N : ℝ) * α) := Int.floor_nonneg.mpr (le_of_lt hNa_pos)
        by_cases hLeq : arrayWeight L = thrL
        · have hReq : arrayWeight R = thrR + 1 := by omega
          have hfl_eq : Int.toNat (Int.floor (((2 * N + 1 : ℕ) : ℝ) * α)) = thrL + thrR + 1 := by
            omega
          have h2nn : 0 ≤ Int.floor (((2 * N + 1 : ℕ) : ℝ) * α) :=
            Int.floor_nonneg.mpr (by positivity)
          have hfl1 : ((Int.floor (((2 * N + 1 : ℕ) : ℝ) * α) : ℤ) : ℝ) ≤
              ((2 * N + 1 : ℕ) : ℝ) * α := Int.floor_le _
          have hfl2 : (Int.floor (((2 * N + 1 : ℕ) : ℝ) * α) : ℤ) =
              ((thrL : ℤ) + (thrR : ℤ) + 1) := by omega
          rw [hfl2] at hfl1
          have hflR : (N : ℝ) * α < ((thrR : ℕ) : ℝ) + 1 := by
            have hlt1 := Int.lt_floor_add_one ((N : ℝ) * α)
            have hteq : (thrR : ℤ) = Int.floor ((N : ℝ) * α) := by omega
            have hteqR : ((thrR : ℕ) : ℝ) = ((Int.floor ((N : ℝ) * α) : ℤ) : ℝ) := by
              exact_mod_cast hteq
            linarith
          have hnat : ((2 * N + 1 : ℕ) : ℝ) = ((N + 1 : ℕ) : ℝ) + (N : ℝ) := by push_cast; ring
          rw [hnat, add_mul] at hfl1
          have hcast_sum : (((thrL : ℤ) + (thrR : ℤ) + 1 : ℤ) : ℝ) =
              ((thrL : ℕ) : ℝ) + ((thrR : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hcast_sum] at hfl1
          have hL_eqR : (arrayWeight L : ℝ) = ((thrL : ℕ) : ℝ) := by exact_mod_cast hLeq
          linarith
        · have hL_lt_thr : arrayWeight L < thrL := by omega
          have h1 : (arrayWeight L : ℝ) < (thrL : ℝ) := Nat.cast_lt.mpr hL_lt_thr
          have h2 : (thrL : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * α := by
            have hfl := Int.floor_le (((N + 1 : ℕ) : ℝ) * α)
            have hteq : (thrL : ℤ) = Int.floor (((N + 1 : ℕ) : ℝ) * α) := by omega
            have hteqR : ((thrL : ℕ) : ℝ) = ((Int.floor (((N + 1 : ℕ) : ℝ) * α) : ℤ) : ℝ) := by
              exact_mod_cast hteq
            linarith
          linarith
      obtain ⟨k, hk_lt⟩ := exists_maxWeight_removeCol hN L hL_lt
      let Lrem := removeCol L k
      let colk := getCol L k
      have hLrem_lt : (arrayWeight Lrem : ℝ) < (N : ℝ) * α := hk_lt
      rw [arrayWeight_eq_hammingNorm_colMajor R] at hR_gt
      rw [arrayWeight_eq_hammingNorm_colMajor Lrem] at hLrem_lt
      rcases exists_minimal_swapPrefix_floor hmn_pos
        (colMajorFlattenEquiv m N R) (colMajorFlattenEquiv m N Lrem) hR_gt hLrem_lt with
        ⟨t, ht1, htn, hwt_R', _, ht_sub, hbit⟩
      let i₀ := colMajorRow hm t ht1 htn
      let j₀ := colMajorCol hm t ht1 htn
      let SL := swapMatrixCols t Lrem R
      let SR := swapMatrixCols t R Lrem
      have hbit_SL : SL i₀ j₀ = 1 := by
        have hlin : j₀.val * m + i₀.val = t - 1 := colMajorCol_mul_add_colMajorRow hm t ht1 htn
        have hval_cast : (Fin.cast (Nat.mul_comm N m) (finProdFinEquiv (j₀, i₀))).val = t - 1 := by
          simpa [finProdFinEquiv, Nat.mul_comm, Nat.add_comm] using hlin
        have hidx : Fin.cast (Nat.mul_comm N m) (finProdFinEquiv (j₀, i₀)) = ⟨t - 1, ht_sub⟩ :=
          Fin.ext hval_cast
        have hSL_def : SL i₀ j₀ =
            swapPrefix t (colMajorFlattenEquiv m N Lrem) (colMajorFlattenEquiv m N R)
              ⟨t - 1, ht_sub⟩ := by
          simp only [SL, swapMatrixCols_def, colMajorFlattenEquiv_symm_apply]
          rw [hidx]
        rw [hSL_def, hbit]
      have hwt_SR : arrayWeight SR = thrR := by
        simpa [SR, arrayWeight_swapMatrixCols, thrR] using hwt_R'
      have hwt_SR_le : arrayWeight SR ≤ thrR := le_of_eq hwt_SR
      have hcons_swap : arrayWeight SL + arrayWeight SR = arrayWeight Lrem + arrayWeight R := by
        rw [arrayWeight_swapMatrixCols, arrayWeight_swapMatrixCols,
          arrayWeight_eq_hammingNorm_colMajor Lrem, arrayWeight_eq_hammingNorm_colMajor R]
        exact hammingNorm_swapPrefix_add_symm t _ _
      have hcol_add : arrayWeight Lrem + hammingNorm colk = arrayWeight L :=
        arrayWeight_removeCol_add L k
      by_cases hSL_ok : arrayWeight SL + hammingNorm colk ≤ thrL
      · -- Subcase 2b-i: no bit flip needed (`τ = 0`, `t ≥ 1`)
        let L' := insertCol SL k colk
        have hwt_L' : arrayWeight L' ≤ thrL := by
          rw [arrayWeight_insertCol SL k colk]
          exact hSL_ok
        have hrows : ∀ i : Fin m, hammingNorm (L' i) + hammingNorm (SR i) ≤
            hammingNorm (L i) + hammingNorm (R i) := by
          intro i
          have h1 : hammingNorm (L' i) = hammingNorm (SL i) + (if colk i = 0 then 0 else 1) :=
            hammingNorm_row_insertCol SL k colk i
          have h2 : hammingNorm (SL i) + hammingNorm (SR i) =
              hammingNorm (Lrem i) + hammingNorm (R i) :=
            hammingNorm_row_swapMatrixCols_add t Lrem R i
          have h3 : hammingNorm (Lrem i) + (if L i k = 0 then 0 else 1) = hammingNorm (L i) :=
            hammingNorm_row_removeCol_add L k i
          have hcol_eq : (if colk i = 0 then 0 else 1) = (if L i k = 0 then 0 else 1) := rfl
          omega
        have hrec : unbalanceOddSubarrays hm (k.val + 1) t 0 L' SR = (L, R) := by
          have hk1 : 1 ≤ k.val + 1 ∧ k.val + 1 ≤ N + 1 := ⟨by omega, k.isLt⟩
          have hk_fin : (⟨(k.val + 1) - 1, by omega⟩ : Fin (N + 1)) = k := Fin.ext (by simp)
          have hsub : unbalanceEqualSubarrays hm t 0 (removeCol L' k) SR = (Lrem, R) := by
            rw [show removeCol L' k = SL from removeCol_insertCol SL k colk,
              unbalanceEqualSubarrays_tau_zero hm t htn]
            exact Prod.ext (by dsimp only [SL, SR]; exact swapMatrixCols_swapMatrixCols t Lrem R)
              (by dsimp only [SL, SR]; exact swapMatrixCols_swapMatrixCols t R Lrem)
          rw [unbalanceOddSubarrays]
          split_ifs
          · dsimp only
            rw [hk_fin, show getCol L' k = colk from getCol_insertCol SL k colk, hsub]
            exact Prod.ext (insertCol_removeCol L k) rfl
        exact ⟨k.val + 1, t, 0, L', SR, k.isLt, htn, hwt_L', hwt_SR_le, hrows, hrec⟩
      · -- Subcase 2b-ii: `wt(SL) + wt(colk) = thrL + 1`; flip the `t`-th bit of `SL` (`τ = 1`)
        let SL' := flipBitAt SL i₀ j₀
        let L' := insertCol SL' k colk
        have hflip : arrayWeight SL' + 1 = arrayWeight SL :=
          arrayWeight_flipBitAt_eq_sub_one hbit_SL
        have hwt_L' : arrayWeight L' ≤ thrL := by
          rw [arrayWeight_insertCol SL' k colk]
          omega
        have hrows : ∀ i : Fin m, hammingNorm (L' i) + hammingNorm (SR i) ≤
            hammingNorm (L i) + hammingNorm (R i) := by
          intro i
          have h1 : hammingNorm (L' i) = hammingNorm (SL' i) + (if colk i = 0 then 0 else 1) :=
            hammingNorm_row_insertCol SL' k colk i
          have h1' : hammingNorm (SL' i) ≤ hammingNorm (SL i) :=
            hammingNorm_row_flipBitAt_le SL i₀ j₀ i
          have h2 : hammingNorm (SL i) + hammingNorm (SR i) =
              hammingNorm (Lrem i) + hammingNorm (R i) :=
            hammingNorm_row_swapMatrixCols_add t Lrem R i
          have h3 : hammingNorm (Lrem i) + (if L i k = 0 then 0 else 1) = hammingNorm (L i) :=
            hammingNorm_row_removeCol_add L k i
          have hcol_eq : (if colk i = 0 then 0 else 1) = (if L i k = 0 then 0 else 1) := rfl
          omega
        have hrec : unbalanceOddSubarrays hm (k.val + 1) t 1 L' SR = (L, R) := by
          have hk1 : 1 ≤ k.val + 1 ∧ k.val + 1 ≤ N + 1 := ⟨by omega, k.isLt⟩
          have hk_fin : (⟨(k.val + 1) - 1, by omega⟩ : Fin (N + 1)) = k := Fin.ext (by simp)
          have hsub : unbalanceEqualSubarrays hm t 1 (removeCol L' k) SR = (Lrem, R) := by
            rw [show removeCol L' k = SL' from removeCol_insertCol SL' k colk]
            exact unbalanceEqualSubarrays_correct hm t 1 Lrem R SL' SR
              (Or.inr ⟨ht1, htn, Or.inl ⟨rfl, hbit_SL, rfl, rfl⟩⟩)
          rw [unbalanceOddSubarrays]
          split_ifs
          · dsimp only
            rw [hk_fin, show getCol L' k = colk from getCol_insertCol SL' k colk, hsub]
            exact Prod.ext (insertCol_removeCol L k) rfl
        exact ⟨k.val + 1, t, 1, L', SR, k.isLt, htn, hwt_L', hwt_SR_le, hrows, hrec⟩

/-- Bit-length helper `bitWidth k = ⌈log₂ k⌉` for recording an integer in `{0, …, k - 1}`
or `{1, …, k}`, given by `Nat.clog 2 k`. -/
def bitWidth (k : ℕ) : ℕ :=
  Nat.clog 2 k

/-- Unfolding lemma for `bitWidth`. -/
theorem bitWidth_def (k : ℕ) : bitWidth k = Nat.clog 2 k := by
  unfold bitWidth
  rfl

/-- Number of bits sufficient to encode a value in `Fin 1` is `0`. -/
@[simp]
theorem bitWidth_one : bitWidth 1 = 0 := by
  simp [bitWidth_def]

/-- Total bit length of the redundancy sequence $\mathrm{Re}(n)$ bounded by the recurrence of
Section 3.3 for an $m \times n$ array:
* $|{\rm Re}(1)| = 0$,
* $|{\rm Re}(2N)| \le 2 |{\rm Re}(N)| + \lceil \log_2(m N + 1) \rceil + 2$,
* $|{\rm Re}(2N + 1)| \le |{\rm Re}(N + 1)| + |{\rm Re}(N)| +
  \lceil \log_2(m N + 1) \rceil + \lceil \log_2(N + 2) \rceil + 2$.
(Adding $+1$ inside the logarithms accounts uniformly for the $0$ sentinel value $t_i = 0$ and
$\Gamma_i = 0$ when no swap/exclusion occurs; for $m, N \ge 1$ the bound
$|{\rm Re}(n)| \le n(6 + \log_2 m)$ still holds rigorously.) -/
def dcRedundancyBits (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n + 2 =>
    let k := n + 2
    let half := k / 2
    if k % 2 = 0 then
      2 * dcRedundancyBits m half + bitWidth (m * half + 1) + 2
    else
      dcRedundancyBits m (half + 1) + dcRedundancyBits m half +
        bitWidth (m * half + 1) + bitWidth (half + 2) + 2
termination_by n => n

@[simp]
theorem dcRedundancyBits_zero (m : ℕ) : dcRedundancyBits m 0 = 0 := by
  rw [dcRedundancyBits]

@[simp]
theorem dcRedundancyBits_one (m : ℕ) : dcRedundancyBits m 1 = 0 := by
  rw [dcRedundancyBits]

/-- Helper recurrence identity for `dcRedundancyBits` at even indices `2 * (k + 1)`. -/
theorem dcRedundancyBits_even (m k : ℕ) :
    dcRedundancyBits m (2 * (k + 1)) =
      2 * dcRedundancyBits m (k + 1) + bitWidth (m * (k + 1) + 1) + 2 := by
  have hrew : 2 * (k + 1) = 2 * k + 2 := by omega
  rw [hrew, dcRedundancyBits]
  have hmod : (2 * k + 2) % 2 = 0 := by omega
  have hdiv : (2 * k + 2) / 2 = k + 1 := by omega
  simp [hmod, hdiv]

/-- Helper recurrence identity for `dcRedundancyBits` at odd indices `2 * (k + 1) + 1`. -/
theorem dcRedundancyBits_odd (m k : ℕ) :
    dcRedundancyBits m (2 * (k + 1) + 1) =
      dcRedundancyBits m (k + 2) + dcRedundancyBits m (k + 1) +
        bitWidth (m * (k + 1) + 1) + bitWidth (k + 3) + 2 := by
  have hrew : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
  rw [hrew, dcRedundancyBits]
  have hdiv : (2 * k + 1 + 2) / 2 = k + 1 := by omega
  have hmod : (2 * k + 1 + 2) % 2 = 1 := by omega
  simp [hdiv]

/-- Tree-structured record of indices $(\Gamma_i, t_i, \tau_i)$ produced by the recursive
divide-and-conquer procedure on an $m \times n$ matrix, matching Section 3.1–3.3. -/
inductive DCHistory : ℕ → Type
  | leaf : DCHistory 1
  | nodeEven {N : ℕ} (hN : 0 < N) (t : ℕ) (τ : Fin 3) (left right : DCHistory N) :
      DCHistory (2 * N)
  | nodeOdd {N : ℕ} (hN : 0 < N) (γ t : ℕ) (τ : Fin 3)
      (left : DCHistory (N + 1)) (right : DCHistory N) :
      DCHistory (2 * N + 1)

/-- Bit length of a `DCHistory n` tree when each node's indices are encoded in fixed-width
binary fields of widths `bitWidth (m * half + 1)`, `2` (for `τ ∈ Fin 3`), and
`bitWidth (half + 2)` (for `Γ ∈ {0, …, half + 1}` in the odd case). -/
def DCHistory.bitLength (m : ℕ) : {n : ℕ} → DCHistory n → ℕ
  | _, .leaf => 0
  | _, .nodeEven (N := N) _ _ _ left right =>
      left.bitLength m + right.bitLength m + bitWidth (m * N + 1) + 2
  | _, .nodeOdd (N := N) _ _ _ _ left right =>
      left.bitLength m + right.bitLength m + bitWidth (m * N + 1) + bitWidth (N + 2) + 2

/-- Validity invariant for a `DCHistory` tree stating every node's recorded indices lie within
the valid encoding ranges: $t \le m N$ and $\Gamma \le N + 1$. -/
def DCHistory.Valid (m : ℕ) : {n : ℕ} → DCHistory n → Prop
  | _, .leaf => True
  | _, .nodeEven (N := N) _ t _ left right => t ≤ m * N ∧ left.Valid m ∧ right.Valid m
  | _, .nodeOdd (N := N) _ γ t _ left right =>
      γ ≤ N + 1 ∧ t ≤ m * N ∧ left.Valid m ∧ right.Valid m

@[simp]
theorem DCHistory.valid_nodeEven_iff (m N : ℕ) (hN : 0 < N) (t : ℕ) (τ : Fin 3)
    (left right : DCHistory N) :
    DCHistory.Valid m (.nodeEven hN t τ left right) ↔
      t ≤ m * N ∧ left.Valid m ∧ right.Valid m := by
  rfl

@[simp]
theorem DCHistory.valid_nodeOdd_iff (m N : ℕ) (hN : 0 < N) (γ t : ℕ) (τ : Fin 3)
    (left : DCHistory (N + 1)) (right : DCHistory N) :
    DCHistory.Valid m (.nodeOdd hN γ t τ left right) ↔
      γ ≤ N + 1 ∧ t ≤ m * N ∧ left.Valid m ∧ right.Valid m := by
  rfl

/-- Every `DCHistory` has `bitLength ≤ dcRedundancyBits m n`. -/
theorem DCHistory.bitLength_le_dcRedundancyBits (m : ℕ) :
    {n : ℕ} → (h : DCHistory n) → h.bitLength m ≤ dcRedundancyBits m n
  | _, .leaf => by simp [DCHistory.bitLength]
  | _, .nodeEven (N := N) hN _ _ left right => by
      have ihL := left.bitLength_le_dcRedundancyBits m
      have ihR := right.bitLength_le_dcRedundancyBits m
      have heq := dcRedundancyBits_even m (N - 1)
      have hN1 : N - 1 + 1 = N := by omega
      simp only [hN1] at heq
      simp only [DCHistory.bitLength]
      rw [heq]
      omega
  | _, .nodeOdd (N := N) hN _ _ _ left right => by
      have ihL := left.bitLength_le_dcRedundancyBits m
      have ihR := right.bitLength_le_dcRedundancyBits m
      have heq := dcRedundancyBits_odd m (N - 1)
      have hN1 : N - 1 + 1 = N := by omega
      have hN2 : N - 1 + 2 = N + 1 := by omega
      have hN3 : N - 1 + 3 = N + 2 := by omega
      simp only [hN1, hN2, hN3] at heq
      simp only [DCHistory.bitLength]
      rw [heq]
      omega

/-- Recursive decoding procedure (`dcUnbalance`) that reconstructs the original $m \times n$
matrix from the balanced $m \times n$ matrix $B$ and its `DCHistory n` index tree. -/
noncomputable def dcUnbalance {m : ℕ} (hm : 0 < m) {n : ℕ} (B : Matrix (Fin m) (Fin n) (ZMod 2))
    (h : DCHistory n) : Matrix (Fin m) (Fin n) (ZMod 2) :=
  @DCHistory.rec
    (fun k _ ↦ Matrix (Fin m) (Fin k) (ZMod 2) → Matrix (Fin m) (Fin k) (ZMod 2))
    (fun M ↦ M)
    (fun {N} _ t τ _ _ ihL ihR M ↦
      let M' : Matrix (Fin m) (Fin (N + N)) (ZMod 2) :=
        fun i j ↦ M i (Fin.cast (Nat.two_mul N).symm j)
      let B_L := ihL (leftCols M')
      let B_R := ihR (rightCols M')
      let orig := unbalanceEqualSubarrays hm t τ B_L B_R
      let J := joinCols orig.1 orig.2
      fun i j ↦ J i (Fin.cast (Nat.two_mul N) j))
    (fun {N} _ γ t τ _ _ ihL ihR M ↦
      let M' : Matrix (Fin m) (Fin ((N + 1) + N)) (ZMod 2) :=
        fun i j ↦ M i (Fin.cast (by omega) j)
      let B_L := ihL (leftCols M')
      let B_R := ihR (rightCols M')
      let orig := unbalanceOddSubarrays hm γ t τ B_L B_R
      let J := joinCols orig.1 orig.2
      fun i j ↦ J i (Fin.cast (by omega) j))
    n h B

/-- Unfolding equations for `dcUnbalance`. -/
@[simp]
theorem dcUnbalance_leaf {m : ℕ} (hm : 0 < m) (B : Matrix (Fin m) (Fin 1) (ZMod 2)) :
    dcUnbalance hm B .leaf = B := by
  unfold dcUnbalance
  rfl

theorem dcUnbalance_nodeEven {m N : ℕ} (hm : 0 < m) (hN : 0 < N) (t : ℕ) (τ : Fin 3)
    (left right : DCHistory N) (B : Matrix (Fin m) (Fin (2 * N)) (ZMod 2)) :
    dcUnbalance hm B (.nodeEven hN t τ left right) =
      let B' : Matrix (Fin m) (Fin (N + N)) (ZMod 2) :=
        fun i j ↦ B i (Fin.cast (Nat.two_mul N).symm j)
      let B_L := dcUnbalance hm (leftCols B') left
      let B_R := dcUnbalance hm (rightCols B') right
      let orig := unbalanceEqualSubarrays hm t τ B_L B_R
      let J := joinCols orig.1 orig.2
      fun i j ↦ J i (Fin.cast (Nat.two_mul N) j) := by
  unfold dcUnbalance
  rfl

theorem dcUnbalance_nodeOdd {m N : ℕ} (hm : 0 < m) (hN : 0 < N) (γ t : ℕ) (τ : Fin 3)
    (left : DCHistory (N + 1)) (right : DCHistory N)
    (B : Matrix (Fin m) (Fin (2 * N + 1)) (ZMod 2)) :
    dcUnbalance hm B (.nodeOdd hN γ t τ left right) =
      let B' : Matrix (Fin m) (Fin ((N + 1) + N)) (ZMod 2) :=
        fun i j ↦ B i (Fin.cast (by omega) j)
      let B_L := dcUnbalance hm (leftCols B') left
      let B_R := dcUnbalance hm (rightCols B') right
      let orig := unbalanceOddSubarrays hm γ t τ B_L B_R
      let J := joinCols orig.1 orig.2
      fun i j ↦ J i (Fin.cast (by omega) j) := by
  unfold dcUnbalance
  rfl

/-- Full divide-and-conquer balancing theorem (Sections 3.1–3.2):
for every $m > 0$, $n \ge 1$, $\alpha > 0$, and $m \times n$ binary matrix $A$ satisfying
$\mathrm{wt}(A) \le \lfloor n \alpha \rfloor$, there exist a balanced $m \times n$ binary
matrix $B$ and a valid `DCHistory n` record $h$ such that:
1. every column $j$ of $B$ has Hamming weight at most $\lfloor \alpha \rfloor$;
2. every row $i$ of $B$ has Hamming weight at most that of row $i$ of $A$;
3. `dcUnbalance hm B h = A` (lossless invertibility). -/
theorem exists_dcBalance {m n : ℕ} {α : ℝ} (hm : 0 < m) (hn : 1 ≤ n) (hα : 0 < α)
    (A : Matrix (Fin m) (Fin n) (ZMod 2))
    (hwt : arrayWeight A ≤ Int.toNat (Int.floor ((n : ℝ) * α))) :
    ∃ (B : Matrix (Fin m) (Fin n) (ZMod 2)) (h : DCHistory n),
      h.Valid m ∧
      (∀ j : Fin n, hammingNorm (fun i ↦ B i j) ≤ Int.toNat (Int.floor α)) ∧
      (∀ i : Fin m, hammingNorm (B i) ≤ hammingNorm (A i)) ∧
      dcUnbalance hm B h = A := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_or_lt_of_le hn with rfl | hn_gt
    · refine ⟨A, .leaf, trivial, fun j ↦ ?_, fun _ ↦ le_rfl, dcUnbalance_leaf hm A⟩
      have hj0 : j = 0 := Fin.ext (by omega)
      subst hj0
      have hcol : arrayWeight A = hammingNorm (fun i ↦ A i 0) := by
        rw [arrayWeight_eq_sum_cols]
        simp
      have h1α : (1 : ℝ) * α = α := one_mul α
      simpa [hcol, h1α] using hwt
    · by_cases heven : n % 2 = 0
      · obtain ⟨N, rfl⟩ : ∃ N, n = 2 * N := ⟨n / 2, by omega⟩
        have hN : 0 < N := by omega
        have hN_lt : N < 2 * N := by omega
        let A' : Matrix (Fin m) (Fin (N + N)) (ZMod 2) :=
          fun i j ↦ A i (Fin.cast (Nat.two_mul N).symm j)
        let L := leftCols A'
        let R := rightCols A'
        have hwtA' : arrayWeight A' = arrayWeight A := by
          rw [arrayWeight_eq_sum_rows, arrayWeight_eq_sum_rows]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact Equiv.hammingNorm_comp (finCongr (Nat.two_mul N).symm) (A i)
        have htot : arrayWeight L + arrayWeight R ≤
            Int.toNat (Int.floor (2 * (N : ℝ) * α)) := by
          have hadd := arrayWeight_leftCols_add_rightCols A'
          have hcast : ((2 * N : ℕ) : ℝ) * α = 2 * (N : ℝ) * α := by push_cast; ring
          simpa [L, R, hadd, hwtA', hcast] using hwt
        obtain ⟨t, τ, L', R', htn, hwtL', hwtR', hrows, hrec⟩ :=
          exists_balanceEqualSubarrays hm hN hα L R htot
        obtain ⟨BL, hL, hL_val, hL_col, hL_row, hL_dec⟩ :=
          ih N hN_lt hN L' hwtL'
        obtain ⟨BR, hR, hR_val, hR_col, hR_row, hR_dec⟩ :=
          ih N hN_lt hN R' hwtR'
        let J := joinCols BL BR
        let B : Matrix (Fin m) (Fin (2 * N)) (ZMod 2) :=
          fun i j ↦ J i (Fin.cast (Nat.two_mul N) j)
        let h : DCHistory (2 * N) := .nodeEven hN t τ hL hR
        refine ⟨B, h, ⟨htn, hL_val, hR_val⟩, ?_, ?_, ?_⟩
        · intro j
          have hj : ∃ j' : Fin (N + N), j = Fin.cast (Nat.two_mul N).symm j' :=
            ⟨Fin.cast (Nat.two_mul N) j, by simp⟩
          rcases hj with ⟨j', rfl⟩
          refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j'
          · have hcol : (fun i ↦ B i (Fin.cast (Nat.two_mul N).symm (Fin.castAdd N j₁))) =
                fun i ↦ BL i j₁ := by
              ext i
              change joinCols BL BR i (Fin.cast (Nat.two_mul N)
                (Fin.cast (Nat.two_mul N).symm (Fin.castAdd N j₁))) = BL i j₁
              rw [Fin.cast_cast, Fin.cast_eq_self]
              exact seqConcat_castAdd (BL i) (BR i) j₁
            rw [hcol]
            exact hL_col j₁
          · have hcol : (fun i ↦ B i (Fin.cast (Nat.two_mul N).symm (Fin.natAdd N j₂))) =
                fun i ↦ BR i j₂ := by
              ext i
              change joinCols BL BR i (Fin.cast (Nat.two_mul N)
                (Fin.cast (Nat.two_mul N).symm (Fin.natAdd N j₂))) = BR i j₂
              rw [Fin.cast_cast, Fin.cast_eq_self]
              exact seqConcat_natAdd (BL i) (BR i) j₂
            rw [hcol]
            exact hR_col j₂
        · intro i
          have hBi : hammingNorm (B i) = hammingNorm (J i) :=
            Equiv.hammingNorm_comp (finCongr (Nat.two_mul N)) (J i)
          have hAi : hammingNorm (A' i) = hammingNorm (A i) :=
            Equiv.hammingNorm_comp (finCongr (Nat.two_mul N).symm) (A i)
          calc
            hammingNorm (B i)
                = hammingNorm (J i) := hBi
            _ = hammingNorm (BL i) + hammingNorm (BR i) := hammingNorm_row_joinCols BL BR i
            _ ≤ hammingNorm (L' i) + hammingNorm (R' i) := Nat.add_le_add (hL_row i) (hR_row i)
            _ ≤ hammingNorm (L i) + hammingNorm (R i) := hrows i
            _ = hammingNorm (A' i) := by
                  have := hammingNorm_row_joinCols L R i
                  simpa [L, R] using this.symm
            _ = hammingNorm (A i) := hAi
        · have hB' : (fun i j ↦ B i (Fin.cast (Nat.two_mul N).symm j)) = J := by
            ext i j; simp [B]
          rw [dcUnbalance_nodeEven]
          dsimp only
          rw [hB']
          simp only [J, leftCols_joinCols, rightCols_joinCols, hL_dec, hR_dec, hrec, L, R,
            joinCols_leftCols_rightCols]
          ext i j
          simp [A']
      · obtain ⟨N, rfl⟩ : ∃ N, n = 2 * N + 1 := ⟨n / 2, by omega⟩
        have hN : 0 < N := by omega
        have hN1_lt : N + 1 < 2 * N + 1 := by omega
        have hN_lt : N < 2 * N + 1 := by omega
        let A' : Matrix (Fin m) (Fin ((N + 1) + N)) (ZMod 2) :=
          fun i j ↦ A i (Fin.cast (by omega) j)
        let L := leftCols A'
        let R := rightCols A'
        have hwtA' : arrayWeight A' = arrayWeight A := by
          rw [arrayWeight_eq_sum_rows, arrayWeight_eq_sum_rows]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact Equiv.hammingNorm_comp (finCongr (by omega)) (A i)
        have htot : arrayWeight L + arrayWeight R ≤
            Int.toNat (Int.floor (((2 * N + 1 : ℕ) : ℝ) * α)) := by
          have hadd := arrayWeight_leftCols_add_rightCols A'
          simpa [L, R, hadd, hwtA'] using hwt
        obtain ⟨γ, t, τ, L', R', hγN, htn, hwtL', hwtR', hrows, hrec⟩ :=
          exists_balanceOddSubarrays hm hN hα L R htot
        obtain ⟨BL, hL, hL_val, hL_col, hL_row, hL_dec⟩ :=
          ih (N + 1) hN1_lt (by omega) L' hwtL'
        obtain ⟨BR, hR, hR_val, hR_col, hR_row, hR_dec⟩ :=
          ih N hN_lt hN R' hwtR'
        let J := joinCols BL BR
        let B : Matrix (Fin m) (Fin (2 * N + 1)) (ZMod 2) :=
          fun i j ↦ J i (Fin.cast (by omega) j)
        let h : DCHistory (2 * N + 1) := .nodeOdd hN γ t τ hL hR
        refine ⟨B, h, ⟨hγN, htn, hL_val, hR_val⟩, ?_, ?_, ?_⟩
        · intro j
          have hj : ∃ j' : Fin ((N + 1) + N), j = Fin.cast (by omega) j' :=
            ⟨Fin.cast (by omega) j, by simp⟩
          rcases hj with ⟨j', rfl⟩
          refine Fin.addCases (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j'
          · have hcol : (fun i ↦ B i (Fin.cast (by omega) (Fin.castAdd N j₁))) =
                fun i ↦ BL i j₁ := by
              ext i
              change joinCols BL BR i (Fin.cast (by omega)
                (Fin.cast (by omega) (Fin.castAdd N j₁))) = BL i j₁
              rw [Fin.cast_cast, Fin.cast_eq_self]
              exact seqConcat_castAdd (BL i) (BR i) j₁
            rw [hcol]
            exact hL_col j₁
          · have hcol : (fun i ↦ B i (Fin.cast (by omega) (Fin.natAdd (N + 1) j₂))) =
                fun i ↦ BR i j₂ := by
              ext i
              change joinCols BL BR i (Fin.cast (by omega)
                (Fin.cast (by omega) (Fin.natAdd (N + 1) j₂))) = BR i j₂
              rw [Fin.cast_cast, Fin.cast_eq_self]
              exact seqConcat_natAdd (BL i) (BR i) j₂
            rw [hcol]
            exact hR_col j₂
        · intro i
          have hBi : hammingNorm (B i) = hammingNorm (J i) :=
            Equiv.hammingNorm_comp (finCongr (by omega)) (J i)
          have hAi : hammingNorm (A' i) = hammingNorm (A i) :=
            Equiv.hammingNorm_comp (finCongr (by omega)) (A i)
          calc
            hammingNorm (B i)
                = hammingNorm (J i) := hBi
            _ = hammingNorm (BL i) + hammingNorm (BR i) := hammingNorm_row_joinCols BL BR i
            _ ≤ hammingNorm (L' i) + hammingNorm (R' i) := Nat.add_le_add (hL_row i) (hR_row i)
            _ ≤ hammingNorm (L i) + hammingNorm (R i) := hrows i
            _ = hammingNorm (A' i) := by
                  have := hammingNorm_row_joinCols L R i
                  simpa [L, R] using this.symm
            _ = hammingNorm (A i) := hAi
        · have hB' : (fun i j ↦ B i (Fin.cast (by omega) j)) = J := by
            ext i j; simp [B]
          rw [dcUnbalance_nodeOdd]
          dsimp only
          rw [hB']
          simp only [J, leftCols_joinCols, rightCols_joinCols, hL_dec, hR_dec, hrec, L, R,
            joinCols_leftCols_rightCols]
          ext i j
          simp [A']

end OddBalancingAndRecursion

section Figure2Example

/-- The $3 \times 5$ binary array $S_1$ from Figure 2 (`\label{example}`,
`ISTA_ex_2_ver_1_final.png`). -/
def figure2Array : Matrix (Fin 3) (Fin 5) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 1 | 0, 3 => 0 | 0, 4 => 0
    | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 1 | 1, 3 => 0 | 1, 4 => 0
    | 2, 0 => 0 | 2, 1 => 1 | 2, 2 => 1 | 2, 3 => 1 | 2, 4 => 0
    | _, _ => 0

/-- The balanced $3 \times 5$ output array from Figure 2 (`\label{example}`), with columns
`[0,0,1]`, `[0,0,1]`, `[0,0,1]`, `[1,0,0]`, `[1,0,0]`. -/
def figure2Balanced : Matrix (Fin 3) (Fin 5) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 0 | 0, 3 => 1 | 0, 4 => 1
    | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 0 | 1, 3 => 0 | 1, 4 => 0
    | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 1 | 2, 3 => 0 | 2, 4 => 0
    | _, _ => 0

/-- The exact `DCHistory 5` tree recorded in Figure 2 (`\label{example}`):
$(\Gamma_1 = 2, t_1 = 5, \tau_1 = 2)$, $(\Gamma_2 = 0, t_2 = 0, \tau_2 = 0)$,
$(t_3 = 2, \tau_3 = 2)$, $(t_4 = 0, \tau_4 = 0)$. -/
def figure2History : DCHistory 5 :=
  .nodeOdd (N := 2) (by decide) 2 5 2
    (.nodeOdd (N := 1) (by decide) 0 0 0 (.nodeEven (N := 1) (by decide) 0 0 .leaf .leaf) .leaf)
    (.nodeEven (N := 1) (by decide) 2 2 .leaf .leaf)

/-- Intermediate subarray $S_2 \in \{0,1\}^{3 \times 3}$ in Figure 2 (`\label{example}`). -/
private def figure2S2 : Matrix (Fin 3) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 0 | 0, 1 => 0 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 0 | 1, 2 => 0
    | 2, 0 => 1 | 2, 1 => 1 | 2, 2 => 1
    | _, _ => 0

/-- Intermediate subarray $S_3 \in \{0,1\}^{3 \times 2}$ in Figure 2 (`\label{example}`). -/
private def figure2S3 : Matrix (Fin 3) (Fin 2) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.val, j.val with
    | 0, 0 => 1 | 0, 1 => 1
    | 1, 0 => 1 | 1, 1 => 0
    | 2, 0 => 0 | 2, 1 => 0
    | _, _ => 0

private theorem hammingNorm_fin_three (v : Fin 3 → ZMod 2) :
    hammingNorm v = (if v 0 ≠ 0 then 1 else 0) + (if v 1 ≠ 0 then 1 else 0) +
      (if v 2 ≠ 0 then 1 else 0) := by
  classical
  simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_three]

private theorem hammingNorm_fin_five (v : Fin 5 → ZMod 2) :
    hammingNorm v = (if v 0 ≠ 0 then 1 else 0) + (if v 1 ≠ 0 then 1 else 0) +
      (if v 2 ≠ 0 then 1 else 0) + (if v 3 ≠ 0 then 1 else 0) +
      (if v 4 ≠ 0 then 1 else 0) := by
  classical
  simp only [hammingNorm, Finset.card_filter, Fin.sum_univ_five]

private theorem unbalanceOddSubarrays_eq_zero {m N : ℕ} (hm : 0 < m)
    (t : ℕ) (τ : Fin 3) (L' : Matrix (Fin m) (Fin (N + 1)) (ZMod 2))
    (R' : Matrix (Fin m) (Fin N) (ZMod 2)) :
    unbalanceOddSubarrays hm 0 t τ L' R' = (L', R') := by
  unfold unbalanceOddSubarrays
  rw [dite_eq_right_iff]
  intro h
  omega

private theorem unbalanceOddSubarrays_eq_pos {m N : ℕ} (hm : 0 < m) {γ : ℕ}
    (hγ1 : 1 ≤ γ) (hγN : γ ≤ N + 1) (t : ℕ) (τ : Fin 3)
    (L' : Matrix (Fin m) (Fin (N + 1)) (ZMod 2)) (R' : Matrix (Fin m) (Fin N) (ZMod 2)) :
    unbalanceOddSubarrays hm γ t τ L' R' =
      let k : Fin (N + 1) := ⟨γ - 1, by omega⟩
      let recPair := unbalanceEqualSubarrays hm t τ (removeCol L' k) R'
      (insertCol recPair.1 k (getCol L' k), recPair.2) := by
  unfold unbalanceOddSubarrays
  exact dite_eq_left_of_eq_true (eq_true (⟨hγ1, hγN⟩ : 1 ≤ γ ∧ γ ≤ N + 1))

/-- Verification of Figure 2 (`\label{example}`): `figure2Array` has total weight
$7 \le \lfloor 5 \times 1.5 \rfloor = 7$, `figure2Balanced` has every column weight at most
$\lfloor 1.5 \rfloor = 1$ and every row weight at most the original row weight, and
`dcUnbalance (by decide) figure2Balanced figure2History = figure2Array`. -/
theorem figure2_worked_example :
    arrayWeight figure2Array = 7 ∧
    (∀ j : Fin 5, hammingNorm (fun i ↦ figure2Balanced i j) ≤ 1) ∧
    (∀ i : Fin 3, hammingNorm (figure2Balanced i) ≤ hammingNorm (figure2Array i)) ∧
    dcUnbalance (by decide : 0 < 3) figure2Balanced figure2History = figure2Array := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [arrayWeight_eq_sum_rows, Fin.sum_univ_three]
    simp only [hammingNorm_fin_five, figure2Array, Matrix.of_apply]
    decide
  · intro j
    rw [hammingNorm_fin_three]
    fin_cases j <;> simp only [figure2Balanced, Matrix.of_apply] <;> decide
  · intro i
    rw [hammingNorm_fin_five, hammingNorm_fin_five]
    fin_cases i <;> simp only [figure2Balanced, figure2Array, Matrix.of_apply] <;> decide
  · have hm3 : 0 < 3 := by decide
    have hL_step :
        dcUnbalance hm3
          (leftCols (N₁ := 3) (N₂ := 2) (fun i j ↦ figure2Balanced i (Fin.cast (by decide) j)))
          (.nodeOdd (N := 1) (by decide) 0 0 0
            (.nodeEven (N := 1) (by decide) 0 0 .leaf .leaf) .leaf) = figure2S2 := by
      rw [dcUnbalance_nodeOdd hm3 (by decide : 0 < 1) 0 0 0 _ .leaf _]
      dsimp only
      let S2' : Matrix (Fin 3) (Fin (2 + 1)) (ZMod 2) :=
        fun i j ↦ figure2S2 i (Fin.cast (by decide) j)
      have hLL :
          dcUnbalance hm3
            (leftCols (N₁ := 2) (N₂ := 1)
              (fun i j ↦
                leftCols (N₁ := 3) (N₂ := 2) (fun i j ↦ figure2Balanced i (Fin.cast (by decide) j))
                  i (Fin.cast (by decide) j)))
            (.nodeEven (N := 1) (by decide) 0 0 .leaf .leaf) = leftCols S2' := by
        rw [dcUnbalance_nodeEven hm3 (by decide : 0 < 1) 0 0 .leaf .leaf _]
        dsimp only
        rw [dcUnbalance_leaf, dcUnbalance_leaf, unbalanceEqualSubarrays_zero]
        ext i j
        simp only [joinCols_apply, seqConcat_def, Fin.append, Fin.addCases, S2', figure2Balanced,
          figure2S2, Matrix.of_apply]
        fin_cases i <;> fin_cases j <;> decide
      have hLR :
          dcUnbalance hm3
            (rightCols (N₁ := 2) (N₂ := 1)
              (fun i j ↦
                leftCols (N₁ := 3) (N₂ := 2) (fun i j ↦ figure2Balanced i (Fin.cast (by decide) j))
                  i (Fin.cast (by decide) j)))
            .leaf = rightCols S2' := by
        rw [dcUnbalance_leaf]
        ext i j
        simp only [S2', figure2Balanced, figure2S2, Matrix.of_apply]
        fin_cases i <;> fin_cases j <;> decide
      rw [hLL, hLR, unbalanceOddSubarrays_eq_zero]
      ext i j
      simp only [joinCols_apply, seqConcat_def, Fin.append, Fin.addCases, S2', figure2S2,
        Matrix.of_apply]
      fin_cases i <;> fin_cases j <;> decide
    have hR_step :
        dcUnbalance hm3
          (rightCols (N₁ := 3) (N₂ := 2) (fun i j ↦ figure2Balanced i (Fin.cast (by decide) j)))
          (.nodeEven (N := 1) (by decide) 2 2 .leaf .leaf) = figure2S3 := by
      rw [dcUnbalance_nodeEven hm3 (by decide : 0 < 1) 2 2 .leaf .leaf _]
      dsimp only
      rw [dcUnbalance_leaf, dcUnbalance_leaf,
        unbalanceEqualSubarrays_tau_two hm3 2 (by decide) (by decide)]
      have hi0 : colMajorRow (m := 3) (N := 1) hm3 2 (by decide) (by decide) = 1 :=
        Fin.ext (by simp)
      have hj0 : colMajorCol (m := 3) (N := 1) hm3 2 (by decide) (by decide) = 0 :=
        Fin.ext (by simp)
      dsimp only
      rw [hi0, hj0]
      ext i j
      simp only [joinCols_apply, swapMatrixCols_apply, restoreBitOneAt_apply, seqConcat_def,
        Fin.append, Fin.addCases, figure2Balanced, figure2S3, Matrix.of_apply]
      fin_cases i <;> fin_cases j <;> decide
    rw [figure2History, dcUnbalance_nodeOdd hm3 (by decide : 0 < 2) 2 5 2 _ _ figure2Balanced]
    dsimp only
    rw [hL_step, hR_step, unbalanceOddSubarrays_eq_pos hm3 (by decide) (by decide)]
    dsimp only
    rw [unbalanceEqualSubarrays_tau_two hm3 5 (by decide) (by decide)]
    have hi1 : colMajorRow (m := 3) (N := 2) hm3 5 (by decide) (by decide) = 1 :=
      Fin.ext (by simp)
    have hj1 : colMajorCol (m := 3) (N := 2) hm3 5 (by decide) (by decide) = 1 :=
      Fin.ext (by simp)
    dsimp only
    rw [hi1, hj1]
    ext i j
    simp only [joinCols_apply, insertCol_apply, getCol_apply, swapMatrixCols_apply,
      restoreBitOneAt_apply, removeCol_apply, seqConcat_def, Fin.append, Fin.addCases,
      figure2S2, figure2S3, figure2Array, Matrix.of_apply, Fin.insertNth, Fin.succAboveCases,
      Fin.succAbove]
    fin_cases i <;> fin_cases j <;> decide

end Figure2Example

end Papers.arxiv_2509_01240
