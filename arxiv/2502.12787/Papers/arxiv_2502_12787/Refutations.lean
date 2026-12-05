module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tingzeng Wu, Xiangshuai Dong, Huazhong Lü,
   "Brualdi-Goldwasser-Michael problem for maximum permanents of {\rm(0,1)}-matrices",
   arXiv:2502.12787, https://arxiv.org/abs/2502.12787. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12787.Defs
public import Papers.arxiv_2502_12787.UpperBound8x8

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Refutations of False Claims in Theorem 1.9, Table 1, and Claim 1

This module establishes zero-`sorry` disproofs, under standard Lean axioms, of the irreparably
false compiled claims in `main.tex`:

- **Theorem 1.9 opening formula (`\label{the2}`, `main.tex:172-173`) and Case `(III)(i)`
  (`main.tex:250-256`)**: at `(n, τ, σ) = (8, 40, 24)`, `J_4 ⊕ J_2 ⊕ J_2 ∈ classU 8 40` has
  permanent `96`, while `maxPerm_8_40_le` proves `maxPerm 8 40 ≤ 106`. Thus
  `96 ≤ maxPerm 8 40 ≤ 106`, refuting both `maxPerm 8 40 = 108` (Case `(III)(i)` and Table 1
  row `σ = 24`) and `maxPerm n τ = k · 6 ^ ⌊(σ - 2n) / 3⌋ · 2 ^ ⌊(3n - σ) / 2⌋` for any
  `k ∈ {1, 3 / 2, 2, 3, 4}` (which produces `{36, 54, 72, 108, 144}`).
- **Table 1 row `σ = 18` (`main.tex:394`)**: `J_3 ⊕ I_1 ⊕ J_2 ⊕ J_2 ∈ classU 8 46` has permanent
  `24`, refuting `maxPerm 8 46 = 18`.
- **Theorem 1.9 Case `(I)(ii)` extremal classification (`main.tex:182-218`)**: at
  `(n, τ, σ) = (9, 57, 24)`, `(J_4 - I_4) ⊕ (J_3 - E_{11}) ⊕ J_2 ∈ classU 9 57` has permanent
  `72 = 6 ^ 2 · 2 ^ 1` and contains no `3 × 3` all-ones submatrix, whereas every member of
  `classU 9 57` among the six candidate forms `U, V, W, X, Y, F*` contains a `3 × 3` all-ones
  submatrix.
- **Claim 1 (`\label{cla2}`, `main.tex:599-611`)**: all five parts `(i)–(v)` fail even under all
  standing induction hypotheses, as incrementing `s` to `s + 1` can double the claimed expression.

Non-vacuity theorems witnessing that all standing hypotheses are jointly inhabited on genuine
`(0, 1)`-matrices with positive permanent are included alongside the refutations. All results are
proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2502_12787

open Equiv Finset Matrix

/-! ### Part 1: Lower bound `96 ≤ μ(8, 40)` and refutation of Theorem 1.9 and Table 1 -/

/-- The `8 × 8` block-diagonal `(0, 1)`-matrix `J_4 ⊕ J_2 ⊕ J_2` in `U(8, 40)` with permanent
`4! · 2! · 2! = 96`. -/
def matrixCounterex8x8 : Matrix (Fin 8) (Fin 8) ℕ :=
  blockDiagSum (allOnesMatrix 4) (blockDiagSum (allOnesMatrix 2) (allOnesMatrix 2))

theorem matrixCounterex8x8_def :
    matrixCounterex8x8 =
      blockDiagSum (allOnesMatrix 4) (blockDiagSum (allOnesMatrix 2) (allOnesMatrix 2)) := by
  rfl

theorem isZeroOneMatrix_matrixCounterex8x8 : IsZeroOneMatrix matrixCounterex8x8 := by
  rw [matrixCounterex8x8_def]
  exact isZeroOneMatrix_blockDiagSum (isZeroOneMatrix_allOnesMatrix 4)
    (isZeroOneMatrix_blockDiagSum (isZeroOneMatrix_allOnesMatrix 2)
      (isZeroOneMatrix_allOnesMatrix 2))

theorem oneCount_matrixCounterex8x8 : oneCount matrixCounterex8x8 = 24 := by
  simp only [matrixCounterex8x8_def, oneCount_blockDiagSum, oneCount_allOnesMatrix]
  decide

theorem matrixCounterex8x8_mem_classU : matrixCounterex8x8 ∈ classU 8 40 := by
  rw [mem_classU_iff]
  refine ⟨isZeroOneMatrix_matrixCounterex8x8, ?_⟩
  have htot := zeroCount_add_oneCount_eq isZeroOneMatrix_matrixCounterex8x8
  have hone := oneCount_matrixCounterex8x8
  omega

theorem permanent_matrixCounterex8x8 : matrixCounterex8x8.permanent = 96 := by
  rw [matrixCounterex8x8_def, permanent_blockDiagSum, permanent_blockDiagSum]
  simp only [permanent_allOnesMatrix]
  decide

/-- `μ(8, 40) ≥ 96`, witnessed by `J_4 ⊕ J_2 ⊕ J_2 ∈ U(8, 40)`. -/
theorem maxPerm_8_40_ge : 96 ≤ maxPerm 8 40 := by
  rw [← permanent_matrixCounterex8x8]
  exact permanent_le_maxPerm matrixCounterex8x8_mem_classU

/-- Combined sharp enclosure `96 ≤ μ(8, 40) ≤ 106`. -/
theorem maxPerm_8_40_bounds : 96 ≤ maxPerm 8 40 ∧ maxPerm 8 40 ≤ 106 :=
  ⟨maxPerm_8_40_ge, maxPerm_8_40_le⟩

/-- Non-vacuity of the standing hypotheses of Theorem 1.9: they are jointly
inhabited at `(n, τ, σ) = (8, 40, 24)` (Case `(III)(i)`) with `J_4 ⊕ J_2 ⊕ J_2 ∈ U(8, 40)` of
positive permanent `96`. -/
theorem theorem1_9_standing_nonvacuity :
    ∃ (n τ σ : ℕ) (A : Matrix (Fin n) (Fin n) ℕ),
      8 ≤ n ∧ n ^ 2 - 3 * n ≤ τ ∧ τ ≤ n ^ 2 - 2 * n - 1 ∧
        τ + σ = n ^ 2 ∧ 2 * n + 1 ≤ σ ∧ σ ≤ 3 * n ∧
        (σ - 2 * n) % 3 = 2 ∧ Even (3 * n - σ) ∧
        A ∈ classU n τ ∧ 0 < A.permanent :=
  ⟨8, 40, 24, matrixCounterex8x8, by omega, by omega, by omega, by omega, by omega, by omega,
    by omega, ⟨0, rfl⟩, matrixCounterex8x8_mem_classU,
    by rw [permanent_matrixCounterex8x8]; omega⟩

/-- Refutation of the opening formula of Theorem 1.9 (`\label{the2}`, `main.tex:172-173`): under
all standing hypotheses, `μ(n, τ)` does not always equal
`k · 6 ^ ⌊(σ - 2n) / 3⌋ · 2 ^ ⌊(3n - σ) / 2⌋` for some `k ∈ {1, 3 / 2, 2, 3, 4}`. -/
theorem refute_theorem1_9_formula :
    ¬ ∀ n τ σ : ℕ, 8 ≤ n → n ^ 2 - 3 * n ≤ τ → τ ≤ n ^ 2 - 2 * n - 1 →
      τ + σ = n ^ 2 → 2 * n + 1 ≤ σ → σ ≤ 3 * n →
      ∃ k : ℝ, k ∈ ({1, 3 / 2, 2, 3, 4} : Set ℝ) ∧
        (maxPerm n τ : ℝ) =
          k * (6 : ℝ) ^ ((σ - 2 * n) / 3) * (2 : ℝ) ^ ((3 * n - σ) / 2) := by
  intro h
  obtain ⟨k, hk, heq⟩ := h 8 40 24 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hlo : (96 : ℝ) ≤ (maxPerm 8 40 : ℝ) := by exact_mod_cast maxPerm_8_40_ge
  have hhi : (maxPerm 8 40 : ℝ) ≤ (106 : ℝ) := by exact_mod_cast maxPerm_8_40_le
  have hval : (maxPerm 8 40 : ℝ) = k * 36 := by
    simpa only [show (24 - 2 * 8) / 3 = 2 by decide, show (3 * 8 - 24) / 2 = 0 by decide,
      pow_zero, mul_one, show (6 : ℝ) ^ 2 = 36 by norm_num] using heq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> linarith

/-- Refutation of Theorem 1.9 Case `(III)(i)` (`\label{the2}`, `main.tex:250-256`): at
`(n, τ, σ) = (8, 40, 24)`, the claimed value is `3 · 6 ^ 2 · 2 ^ 0 = 108`, contradicting
`maxPerm 8 40 ≤ 106`. -/
theorem refute_theorem1_9_III_i :
    ¬ ∀ n τ σ : ℕ, 8 ≤ n → n ^ 2 - 3 * n ≤ τ → τ ≤ n ^ 2 - 2 * n - 1 →
      τ + σ = n ^ 2 → 2 * n + 1 ≤ σ → σ ≤ 3 * n →
      (σ - 2 * n) % 3 = 2 → Even (3 * n - σ) →
      maxPerm n τ = 3 * 6 ^ ((σ - 2 * n) / 3) * 2 ^ ((3 * n - σ) / 2) := by
  intro h
  have h108 := h 8 40 24 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) ⟨0, rfl⟩
  have hle := maxPerm_8_40_le
  omega

/-- No matrix of the Case `(III)(i)` form `M_{n, σ} = (J_3 ⊕ I_1) ⊕ J_3^{⊕ a} ⊕ J_2^{⊕ b}` of
order `n` lies in `U(n, n ^ 2 - 3 * n)` (which requires `3n` ones); in particular, no such matrix
belongs to `U(8, 40)`. -/
theorem matrixM_not_mem_classU_three_mul {n a b : ℕ}
    (hsum : 4 + (a * 3 + b * 2) = n) :
    (blockDiagSum (blockDiagSum (allOnesMatrix 3) (allOnesMatrix 1))
      (blockDiagAllOnes a b 2)).submatrix (finCongr hsum.symm) (finCongr hsum.symm) ∉
      classU n (n ^ 2 - 3 * n) := by
  intro hmem
  have h01 := (mem_classU_iff.mp hmem).1
  have hτ := (mem_classU_iff.mp hmem).2
  have htot := zeroCount_add_oneCount_eq h01
  have hone : oneCount
      ((blockDiagSum (blockDiagSum (allOnesMatrix 3) (allOnesMatrix 1))
        (blockDiagAllOnes a b 2)).submatrix (finCongr hsum.symm) (finCongr hsum.symm)) =
      10 + (a * 9 + b * 4) := by
    rw [oneCount_submatrix_equiv, oneCount_blockDiagSum, oneCount_blockDiagSum,
      oneCount_allOnesMatrix, oneCount_allOnesMatrix, oneCount_blockDiagAllOnes]
    ring
  have h3n : 3 * n ≤ n ^ 2 := by nlinarith
  omega

/-- Refutation of Table 1 row `σ = 24, τ = 40` (`main.tex:400`), which claims `μ(8, 40) = 108`. -/
theorem refute_table1_row_24 : maxPerm 8 40 ≠ 108 := by
  have hle := maxPerm_8_40_le
  omega

/-- The `8 × 8` matrix `(J_3 ⊕ I_1) ⊕ (J_2 ⊕ J_2)` in `U(8, 46)` with permanent `24`. -/
def matrixWitness8x8Sigma18 : Matrix (Fin 8) (Fin 8) ℕ :=
  blockDiagSum (blockDiagSum (allOnesMatrix 3) (allOnesMatrix 1))
    (blockDiagSum (allOnesMatrix 2) (allOnesMatrix 2))

theorem matrixWitness8x8Sigma18_def :
    matrixWitness8x8Sigma18 =
      blockDiagSum (blockDiagSum (allOnesMatrix 3) (allOnesMatrix 1))
        (blockDiagSum (allOnesMatrix 2) (allOnesMatrix 2)) := by
  rfl

theorem matrixWitness8x8Sigma18_mem_classU : matrixWitness8x8Sigma18 ∈ classU 8 46 := by
  rw [mem_classU_iff]
  have h01 : IsZeroOneMatrix matrixWitness8x8Sigma18 := by
    rw [matrixWitness8x8Sigma18_def]
    exact isZeroOneMatrix_blockDiagSum
      (isZeroOneMatrix_blockDiagSum (isZeroOneMatrix_allOnesMatrix 3)
        (isZeroOneMatrix_allOnesMatrix 1))
      (isZeroOneMatrix_blockDiagSum (isZeroOneMatrix_allOnesMatrix 2)
        (isZeroOneMatrix_allOnesMatrix 2))
  refine ⟨h01, ?_⟩
  have htot := zeroCount_add_oneCount_eq h01
  have hone : oneCount matrixWitness8x8Sigma18 = 18 := by
    simp only [matrixWitness8x8Sigma18_def, oneCount_blockDiagSum, oneCount_allOnesMatrix]
    decide
  omega

theorem permanent_matrixWitness8x8Sigma18 : matrixWitness8x8Sigma18.permanent = 24 := by
  rw [matrixWitness8x8Sigma18_def, permanent_blockDiagSum, permanent_blockDiagSum,
    permanent_blockDiagSum]
  simp only [permanent_allOnesMatrix]
  decide

/-- `μ(8, 46) ≥ 24`, witnessed by `J_3 ⊕ I_1 ⊕ J_2 ⊕ J_2 ∈ U(8, 46)`. -/
theorem maxPerm_8_46_ge_24 : 24 ≤ maxPerm 8 46 := by
  rw [← permanent_matrixWitness8x8Sigma18]
  exact permanent_le_maxPerm matrixWitness8x8Sigma18_mem_classU

/-- Refutation of Table 1 row `σ = 18, τ = 46` (`main.tex:394`), which claims `μ(8, 46) = 18`. -/
theorem refute_table1_row_18 : maxPerm 8 46 ≠ 18 := by
  have hge := maxPerm_8_46_ge_24
  omega

/-! ### Part 2: Refutation of Theorem 1.9 Case `(I)(ii)` extremal classification -/

/-- A square matrix over `ℕ` contains a `3 × 3` all-ones submatrix. -/
def HasAllOnes3x3 {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  ∃ (r c : Fin 3 ↪ Fin n), ∀ i j : Fin 3, A (r i) (c j) = 1

theorem hasAllOnes3x3_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    HasAllOnes3x3 A = ∃ (r c : Fin 3 ↪ Fin n), ∀ i j : Fin 3, A (r i) (c j) = 1 := by
  rfl

/-- Containment of a `3 × 3` all-ones submatrix is invariant under combinatorial equivalence. -/
theorem CombEquiv.hasAllOnes3x3_iff {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℕ}
    (h : CombEquiv A B) : HasAllOnes3x3 A ↔ HasAllOnes3x3 B := by
  obtain ⟨e₁, e₂, rfl⟩ := (combEquiv_def A B).mp h
  constructor
  · rintro ⟨r, c, hrc⟩
    exact ⟨r.trans e₁.symm.toEmbedding, c.trans e₂.symm.toEmbedding, fun i j ↦ by
      simpa using hrc i j⟩
  · rintro ⟨r, c, hrc⟩
    exact ⟨r.trans e₁.toEmbedding, c.trans e₂.toEmbedding, fun i j ↦ hrc i j⟩

private theorem hasAllOnes3x3_submatrix_equiv {m n : ℕ} {A : Matrix (Fin m) (Fin m) ℕ}
    (e₁ e₂ : Fin n ≃ Fin m) (h : HasAllOnes3x3 A) : HasAllOnes3x3 (A.submatrix e₁ e₂) := by
  obtain ⟨r, c, hrc⟩ := h
  exact ⟨r.trans e₁.symm.toEmbedding, c.trans e₂.symm.toEmbedding, fun i j ↦ by
    simpa using hrc i j⟩

private theorem hasAllOnes3x3_blockDiagSum_left {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℕ} {B : Matrix (Fin n) (Fin n) ℕ} (h : HasAllOnes3x3 A) :
    HasAllOnes3x3 (blockDiagSum A B) := by
  obtain ⟨r, c, hrc⟩ := h
  refine ⟨⟨fun i ↦ Fin.castAdd n (r i), fun _ _ h' ↦ r.injective (Fin.castAdd_injective m n h')⟩,
    ⟨fun j ↦ Fin.castAdd n (c j), fun _ _ h' ↦ c.injective (Fin.castAdd_injective m n h')⟩,
    fun i j ↦ (blockDiagSum_apply_castAdd_castAdd A B (r i) (c j)).trans (hrc i j)⟩

private theorem hasAllOnes3x3_blockDiagSum_right {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℕ} {B : Matrix (Fin n) (Fin n) ℕ} (h : HasAllOnes3x3 B) :
    HasAllOnes3x3 (blockDiagSum A B) := by
  obtain ⟨r, c, hrc⟩ := h
  refine ⟨⟨fun i ↦ Fin.natAdd m (r i), fun _ _ h' ↦ r.injective (Fin.natAdd_injective n m h')⟩,
    ⟨fun j ↦ Fin.natAdd m (c j), fun _ _ h' ↦ c.injective (Fin.natAdd_injective n m h')⟩,
    fun i j ↦ (blockDiagSum_apply_natAdd_natAdd A B (r i) (c j)).trans (hrc i j)⟩

private theorem hasAllOnes3x3_repeatAllOnes_3 {a : ℕ} (ha : 1 ≤ a) :
    HasAllOnes3x3 (repeatAllOnes a 3) := by
  have h3le : 3 ≤ a * 3 := Nat.le_mul_of_pos_left 3 ha
  refine ⟨Fin.castLEEmb h3le, Fin.castLEEmb h3le, fun i j ↦ ?_⟩
  rw [repeatAllOnes_apply]
  have hi : i.1 / 3 = 0 := Nat.div_eq_of_lt i.2
  have hj : j.1 / 3 = 0 := Nat.div_eq_of_lt j.2
  simp [hi, hj]

private theorem hasAllOnes3x3_of_le_entries {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℕ}
    (hAB : ∀ i j, A i j = 1 → B i j = 1) (hA : HasAllOnes3x3 A) : HasAllOnes3x3 B := by
  obtain ⟨r, c, hrc⟩ := hA
  exact ⟨r, c, fun i j ↦ hAB (r i) (c j) (hrc i j)⟩

/-- Leading `3 × 3` block `J_3 - I_3` of `U_{n, σ}` (`main.tex:185`). -/
def blockU3 : Matrix (Fin 3) (Fin 3) ℕ :=
  !![0, 1, 1; 1, 0, 1; 1, 1, 0]

/-- Leading `3 × 3` block `J_3 - E_{11}` appearing in `V_{n, σ}`, `T_{n, σ}`, and `N_{n, σ}`. -/
def blockJ3MinusE11 : Matrix (Fin 3) (Fin 3) ℕ :=
  !![0, 1, 1; 1, 1, 1; 1, 1, 1]

/-- Leading `5 × 5` block `(J_3 - E_{11}) ⊕ I_2` of `V_{n, σ}` (`main.tex:186-192`). -/
def blockV5 : Matrix (Fin 5) (Fin 5) ℕ :=
  blockDiagSum blockJ3MinusE11 (blockDiagSum (allOnesMatrix 1) (allOnesMatrix 1))

/-- Leading `4 × 4` block of `W_{n, σ}` (`main.tex:193-200`). -/
def blockW4 : Matrix (Fin 4) (Fin 4) ℕ :=
  !![0, 0, 1, 1; 1, 1, 0, 1; 1, 1, 1, 0; 1, 1, 0, 1]

/-- Leading `4 × 4` block of `X_{n, σ}` (`main.tex:201-208`). -/
def blockX4 : Matrix (Fin 4) (Fin 4) ℕ :=
  !![0, 0, 1, 1; 1, 0, 1, 1; 1, 1, 0, 1; 1, 1, 1, 0]

/-- Leading `4 × 4` block of `Y_{n, σ}` (`main.tex:209-216`). -/
def blockY4 : Matrix (Fin 4) (Fin 4) ℕ :=
  !![0, 0, 1, 1; 1, 0, 1, 1; 1, 1, 0, 0; 1, 1, 1, 1]

/-- Leading `4 × 4` block `J_4 - I_4` (derangement matrix of order 4, permanent `9`). -/
def blockJ4MinusI4 : Matrix (Fin 4) (Fin 4) ℕ :=
  !![0, 1, 1, 1; 1, 0, 1, 1; 1, 1, 0, 1; 1, 1, 1, 0]

/-- Generic form `B ⊕ J_3^{⊕ a} ⊕ J_2^{⊕ b}` reindexed to `Fin n`. -/
def prependBlock32 {d n : ℕ} (B : Matrix (Fin d) (Fin d) ℕ) {a b : ℕ}
    (hsum : d + (a * 3 + b * 2) = n) : Matrix (Fin n) (Fin n) ℕ :=
  (blockDiagSum B (blockDiagAllOnes a b 2)).submatrix
    (finCongr hsum.symm) (finCongr hsum.symm)

theorem prependBlock32_def {d n : ℕ} (B : Matrix (Fin d) (Fin d) ℕ) {a b : ℕ}
    (hsum : d + (a * 3 + b * 2) = n) :
    prependBlock32 B hsum =
      (blockDiagSum B (blockDiagAllOnes a b 2)).submatrix
        (finCongr hsum.symm) (finCongr hsum.symm) := by
  rfl

/-- Matrix obtained from `J_3^{⊕ a} ⊕ J_2^{⊕ b} ⊕ I_1` by flipping a single entry `(p, q)` from
`0` to `1` (`F*_{n, σ}`, `main.tex:218`). -/
def matrixFStar {n a b : ℕ} (hsum : (a * 3 + b * 2) + 1 = n) (p q : Fin n) :
    Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j ↦
    if i = p ∧ j = q then 1
    else (blockDiagSum (blockDiagAllOnes a b 2) (allOnesMatrix 1)).submatrix
      (finCongr hsum.symm) (finCongr hsum.symm) i j

@[simp]
theorem matrixFStar_apply {n a b : ℕ} (hsum : (a * 3 + b * 2) + 1 = n) (p q i j : Fin n) :
    matrixFStar hsum p q i j =
      if i = p ∧ j = q then 1
      else (blockDiagSum (blockDiagAllOnes a b 2) (allOnesMatrix 1)).submatrix
        (finCongr hsum.symm) (finCongr hsum.symm) i j := by
  rfl

/-- Predicate expressing that `A ∈ U(n, τ)` is combinatorially equivalent to one of the six
claimed Case `(I)(ii)` extremal matrix families `U, V, W, X, Y, F*` (`main.tex:184-218`) for some
valid block counts `a, b` matching order `n` and zero count `τ`. -/
def IsTheorem19CaseIiiForm {n τ : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  (∃ (a b : ℕ) (hsum : 3 + (a * 3 + b * 2) = n),
      prependBlock32 blockU3 hsum ∈ classU n τ ∧ CombEquiv A (prependBlock32 blockU3 hsum)) ∨
  (∃ (a b : ℕ) (hsum : 5 + (a * 3 + b * 2) = n),
      prependBlock32 blockV5 hsum ∈ classU n τ ∧ CombEquiv A (prependBlock32 blockV5 hsum)) ∨
  (∃ (a b : ℕ) (hsum : 4 + (a * 3 + b * 2) = n),
      prependBlock32 blockW4 hsum ∈ classU n τ ∧ CombEquiv A (prependBlock32 blockW4 hsum)) ∨
  (∃ (a b : ℕ) (hsum : 4 + (a * 3 + b * 2) = n),
      prependBlock32 blockX4 hsum ∈ classU n τ ∧ CombEquiv A (prependBlock32 blockX4 hsum)) ∨
  (∃ (a b : ℕ) (hsum : 4 + (a * 3 + b * 2) = n),
      prependBlock32 blockY4 hsum ∈ classU n τ ∧ CombEquiv A (prependBlock32 blockY4 hsum)) ∨
  (∃ (a b : ℕ) (hsum : (a * 3 + b * 2) + 1 = n) (p q : Fin n),
      (blockDiagSum (blockDiagAllOnes a b 2) (allOnesMatrix 1)).submatrix
        (finCongr hsum.symm) (finCongr hsum.symm) p q = 0 ∧
      matrixFStar hsum p q ∈ classU n τ ∧ CombEquiv A (matrixFStar hsum p q))

theorem isTheorem19CaseIiiForm_def {n τ : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    IsTheorem19CaseIiiForm (τ := τ) A = (
      (∃ (a b : ℕ) (hsum : 3 + (a * 3 + b * 2) = n),
        prependBlock32 blockU3 hsum ∈ classU n τ ∧ CombEquiv A (prependBlock32 blockU3 hsum)) ∨
      (∃ (a b : ℕ) (hsum : 5 + (a * 3 + b * 2) = n),
        prependBlock32 blockV5 hsum ∈ classU n τ ∧ CombEquiv A (prependBlock32 blockV5 hsum)) ∨
      (∃ (a b : ℕ) (hsum : 4 + (a * 3 + b * 2) = n),
        prependBlock32 blockW4 hsum ∈ classU n τ ∧ CombEquiv A (prependBlock32 blockW4 hsum)) ∨
      (∃ (a b : ℕ) (hsum : 4 + (a * 3 + b * 2) = n),
        prependBlock32 blockX4 hsum ∈ classU n τ ∧ CombEquiv A (prependBlock32 blockX4 hsum)) ∨
      (∃ (a b : ℕ) (hsum : 4 + (a * 3 + b * 2) = n),
        prependBlock32 blockY4 hsum ∈ classU n τ ∧ CombEquiv A (prependBlock32 blockY4 hsum)) ∨
      (∃ (a b : ℕ) (hsum : (a * 3 + b * 2) + 1 = n) (p q : Fin n),
        (blockDiagSum (blockDiagAllOnes a b 2) (allOnesMatrix 1)).submatrix
          (finCongr hsum.symm) (finCongr hsum.symm) p q = 0 ∧
        matrixFStar hsum p q ∈ classU n τ ∧ CombEquiv A (matrixFStar hsum p q))) := by
  rfl

private theorem oneCount_blockU3 : oneCount blockU3 = 6 := by
  rw [oneCount_def]; decide

private theorem oneCount_blockJ3MinusE11 : oneCount blockJ3MinusE11 = 8 := by
  rw [oneCount_def]; decide

private theorem oneCount_blockV5 : oneCount blockV5 = 10 := by
  simp only [blockV5, oneCount_blockDiagSum, oneCount_blockJ3MinusE11, oneCount_allOnesMatrix]
  decide

private theorem oneCount_blockW4 : oneCount blockW4 = 11 := by
  rw [oneCount_def]; decide

private theorem oneCount_blockX4 : oneCount blockX4 = 11 := by
  rw [oneCount_def]; decide

private theorem oneCount_blockY4 : oneCount blockY4 = 11 := by
  rw [oneCount_def]; decide

private theorem oneCount_blockJ4MinusI4 : oneCount blockJ4MinusI4 = 12 := by
  rw [oneCount_def]; decide

private theorem isZeroOneMatrix_blockJ4MinusI4 : IsZeroOneMatrix blockJ4MinusI4 := by
  rw [isZeroOneMatrix_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [blockJ4MinusI4]

private theorem isZeroOneMatrix_blockJ3MinusE11 : IsZeroOneMatrix blockJ3MinusE11 := by
  rw [isZeroOneMatrix_iff]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [blockJ3MinusE11]

private theorem permanent_blockJ4MinusI4 : blockJ4MinusI4.permanent = 9 := by
  decide

private theorem permanent_blockJ3MinusE11 : blockJ3MinusE11.permanent = 4 := by
  decide

private theorem oneCount_prependBlock32 {d n a b : ℕ} (B : Matrix (Fin d) (Fin d) ℕ)
    (hsum : d + (a * 3 + b * 2) = n) :
    oneCount (prependBlock32 B hsum) = oneCount B + (a * 9 + b * 4) := by
  rw [prependBlock32_def, oneCount_submatrix_equiv, oneCount_blockDiagSum,
    oneCount_blockDiagAllOnes]
  ring

private theorem hasAllOnes3x3_prependBlock32 {d n a b : ℕ} (B : Matrix (Fin d) (Fin d) ℕ)
    (hsum : d + (a * 3 + b * 2) = n) (ha : 1 ≤ a) :
    HasAllOnes3x3 (prependBlock32 B hsum) := by
  rw [prependBlock32_def]
  refine hasAllOnes3x3_submatrix_equiv _ _ (hasAllOnes3x3_blockDiagSum_right ?_)
  rw [blockDiagAllOnes_def]
  exact hasAllOnes3x3_blockDiagSum_left (hasAllOnes3x3_repeatAllOnes_3 ha)

private theorem oneCount_matrixFStar_le {n a b : ℕ} (hsum : (a * 3 + b * 2) + 1 = n)
    (p q : Fin n) :
    oneCount (matrixFStar hsum p q) ≤ a * 9 + b * 4 + 2 := by
  set base := (blockDiagSum (blockDiagAllOnes a b 2) (allOnesMatrix 1)).submatrix
    (finCongr hsum.symm) (finCongr hsum.symm)
  have hbase_one : oneCount base = a * 9 + b * 4 + 1 := by
    dsimp only [base]
    rw [oneCount_submatrix_equiv, oneCount_blockDiagSum, oneCount_blockDiagAllOnes,
      oneCount_allOnesMatrix]
    ring
  rw [oneCount_def]
  have hsub :
      (Finset.univ.filter fun x : Fin n × Fin n ↦ matrixFStar hsum p q x.1 x.2 = 1) ⊆
      insert (p, q) (Finset.univ.filter fun x : Fin n × Fin n ↦ base x.1 x.2 = 1) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      matrixFStar_apply] at hx ⊢
    by_cases hpq : x.1 = p ∧ x.2 = q
    · exact Or.inl (Prod.ext hpq.1 hpq.2)
    · simp only [hpq, ↓reduceIte] at hx
      exact Or.inr hx
  calc (Finset.univ.filter fun x : Fin n × Fin n ↦ matrixFStar hsum p q x.1 x.2 = 1).card
      ≤ (insert (p, q) (Finset.univ.filter fun x : Fin n × Fin n ↦ base x.1 x.2 = 1)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter fun x : Fin n × Fin n ↦ base x.1 x.2 = 1).card + 1 :=
        Finset.card_insert_le _ _
    _ = oneCount base + 1 := by rw [oneCount_def]
    _ = a * 9 + b * 4 + 2 := by omega

private theorem hasAllOnes3x3_matrixFStar {n a b : ℕ} (hsum : (a * 3 + b * 2) + 1 = n)
    (p q : Fin n) (ha : 1 ≤ a) :
    HasAllOnes3x3 (matrixFStar hsum p q) := by
  set base := (blockDiagSum (blockDiagAllOnes a b 2) (allOnesMatrix 1)).submatrix
    (finCongr hsum.symm) (finCongr hsum.symm)
  have hbase3 : HasAllOnes3x3 base := by
    dsimp only [base]
    refine hasAllOnes3x3_submatrix_equiv _ _ (hasAllOnes3x3_blockDiagSum_left ?_)
    rw [blockDiagAllOnes_def]
    exact hasAllOnes3x3_blockDiagSum_left (hasAllOnes3x3_repeatAllOnes_3 ha)
  refine hasAllOnes3x3_of_le_entries (fun i j hij ↦ ?_) hbase3
  rw [matrixFStar_apply]
  split_ifs with hpq
  · rfl
  · exact hij

/-- Every matrix in `U(9, 57)` of any of the six claimed Case `(I)(ii)` extremal forms contains
a `3 × 3` all-ones submatrix. -/
theorem hasAllOnes3x3_of_isTheorem19CaseIiiForm_9_57 {A : Matrix (Fin 9) (Fin 9) ℕ}
    (h : IsTheorem19CaseIiiForm (τ := 57) A) : HasAllOnes3x3 A := by
  rw [isTheorem19CaseIiiForm_def] at h
  rcases h with
    ⟨a, b, hsum, hmem, heq⟩ | ⟨a, b, hsum, hmem, heq⟩ | ⟨a, b, hsum, hmem, heq⟩ |
    ⟨a, b, hsum, hmem, heq⟩ | ⟨a, b, hsum, hmem, heq⟩ | ⟨a, b, hsum, p, q, _, hmem, heq⟩
  · have htot := zeroCount_add_oneCount_eq (mem_classU_iff.mp hmem).1
    have hτ := (mem_classU_iff.mp hmem).2
    have hone := oneCount_prependBlock32 blockU3 hsum
    rw [oneCount_blockU3] at hone
    exact heq.hasAllOnes3x3_iff.mpr (hasAllOnes3x3_prependBlock32 blockU3 hsum (by omega))
  · have htot := zeroCount_add_oneCount_eq (mem_classU_iff.mp hmem).1
    have hτ := (mem_classU_iff.mp hmem).2
    have hone := oneCount_prependBlock32 blockV5 hsum
    rw [oneCount_blockV5] at hone
    omega
  · have htot := zeroCount_add_oneCount_eq (mem_classU_iff.mp hmem).1
    have hτ := (mem_classU_iff.mp hmem).2
    have hone := oneCount_prependBlock32 blockW4 hsum
    rw [oneCount_blockW4] at hone
    exact heq.hasAllOnes3x3_iff.mpr (hasAllOnes3x3_prependBlock32 blockW4 hsum (by omega))
  · have htot := zeroCount_add_oneCount_eq (mem_classU_iff.mp hmem).1
    have hτ := (mem_classU_iff.mp hmem).2
    have hone := oneCount_prependBlock32 blockX4 hsum
    rw [oneCount_blockX4] at hone
    exact heq.hasAllOnes3x3_iff.mpr (hasAllOnes3x3_prependBlock32 blockX4 hsum (by omega))
  · have htot := zeroCount_add_oneCount_eq (mem_classU_iff.mp hmem).1
    have hτ := (mem_classU_iff.mp hmem).2
    have hone := oneCount_prependBlock32 blockY4 hsum
    rw [oneCount_blockY4] at hone
    exact heq.hasAllOnes3x3_iff.mpr (hasAllOnes3x3_prependBlock32 blockY4 hsum (by omega))
  · have htot := zeroCount_add_oneCount_eq (mem_classU_iff.mp hmem).1
    have hτ := (mem_classU_iff.mp hmem).2
    have hone := oneCount_matrixFStar_le hsum p q
    exact heq.hasAllOnes3x3_iff.mpr (hasAllOnes3x3_matrixFStar hsum p q (by omega))

/-- The `9 × 9` counterexample matrix `(J_4 - I_4) ⊕ (J_3 - E_{11}) ⊕ J_2` in `U(9, 57)` with
permanent `9 · 4 · 2 = 72`. -/
def counterexCaseIii9x9 : Matrix (Fin 9) (Fin 9) ℕ :=
  blockDiagSum blockJ4MinusI4 (blockDiagSum blockJ3MinusE11 (allOnesMatrix 2))

theorem counterexCaseIii9x9_def :
    counterexCaseIii9x9 =
      blockDiagSum blockJ4MinusI4 (blockDiagSum blockJ3MinusE11 (allOnesMatrix 2)) := by
  rfl

theorem counterexCaseIii9x9_mem_classU : counterexCaseIii9x9 ∈ classU 9 57 := by
  rw [mem_classU_iff]
  have h01 : IsZeroOneMatrix counterexCaseIii9x9 := by
    rw [counterexCaseIii9x9_def]
    exact isZeroOneMatrix_blockDiagSum isZeroOneMatrix_blockJ4MinusI4
      (isZeroOneMatrix_blockDiagSum isZeroOneMatrix_blockJ3MinusE11
        (isZeroOneMatrix_allOnesMatrix 2))
  refine ⟨h01, ?_⟩
  have htot := zeroCount_add_oneCount_eq h01
  have hone : oneCount counterexCaseIii9x9 = 24 := by
    simp only [counterexCaseIii9x9_def, oneCount_blockDiagSum, oneCount_blockJ4MinusI4,
      oneCount_blockJ3MinusE11, oneCount_allOnesMatrix]
    decide
  omega

theorem permanent_counterexCaseIii9x9 : counterexCaseIii9x9.permanent = 72 := by
  rw [counterexCaseIii9x9_def, permanent_blockDiagSum, permanent_blockDiagSum,
    permanent_blockJ4MinusI4, permanent_blockJ3MinusE11, permanent_allOnesMatrix]
  decide

private theorem blockJ4MinusI4_ne_of_eq_one {i j : Fin 4} (h : blockJ4MinusI4 i j = 1) :
    i.1 ≠ j.1 := by
  fin_cases i <;> fin_cases j <;> simp [blockJ4MinusI4] at h ⊢

private theorem blockJ3MinusE11_not_zero_zero_of_eq_one {i j : Fin 3}
    (h : blockJ3MinusE11 i j = 1) : ¬(i.1 = 0 ∧ j.1 = 0) := by
  fin_cases i <;> fin_cases j <;> simp [blockJ3MinusE11] at h ⊢

private theorem counterexCaseIii9x9_eq_one_imp {i j : Fin 9}
    (h : counterexCaseIii9x9 i j = 1) :
    (i.1 < 4 ∧ j.1 < 4 ∧ i.1 ≠ j.1) ∨
      (4 ≤ i.1 ∧ i.1 < 7 ∧ 4 ≤ j.1 ∧ j.1 < 7 ∧ ¬(i.1 = 4 ∧ j.1 = 4)) ∨
      (7 ≤ i.1 ∧ 7 ≤ j.1) := by
  rw [counterexCaseIii9x9_def] at h
  refine Fin.addCases (m := 4) (n := 5) (fun i₁ ↦ ?_) (fun i₂ ↦ ?_) i h
  · refine Fin.addCases (m := 4) (n := 5) (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · intro h1
      rw [blockDiagSum_apply_castAdd_castAdd] at h1
      exact Or.inl ⟨i₁.2, j₁.2, blockJ4MinusI4_ne_of_eq_one h1⟩
    · intro h1
      rw [blockDiagSum_apply_castAdd_natAdd] at h1
      omega
  · refine Fin.addCases (m := 4) (n := 5) (fun j₁ ↦ ?_) (fun j₂ ↦ ?_) j
    · intro h1
      rw [blockDiagSum_apply_natAdd_castAdd] at h1
      omega
    · intro h1
      rw [blockDiagSum_apply_natAdd_natAdd] at h1
      revert h1
      refine Fin.addCases (m := 3) (n := 2) (fun i₃ ↦ ?_) (fun i₄ ↦ ?_) i₂
      · refine Fin.addCases (m := 3) (n := 2) (fun j₃ ↦ ?_) (fun j₄ ↦ ?_) j₂
        · intro h2
          rw [blockDiagSum_apply_castAdd_castAdd] at h2
          have hne := blockJ3MinusE11_not_zero_zero_of_eq_one h2
          right; left
          refine ⟨by simp, by simp; omega, by simp, by simp; omega, ?_⟩
          simp only [Fin.val_natAdd, Fin.val_castAdd]
          omega
        · intro h2
          rw [blockDiagSum_apply_castAdd_natAdd] at h2
          omega
      · refine Fin.addCases (m := 3) (n := 2) (fun j₃ ↦ ?_) (fun j₄ ↦ ?_) j₂
        · intro h2
          rw [blockDiagSum_apply_natAdd_castAdd] at h2
          omega
        · intro _
          right; right
          simp only [Fin.val_natAdd]
          omega

/-- The matrix `(J_4 - I_4) ⊕ (J_3 - E_{11}) ⊕ J_2` contains no `3 × 3` all-ones submatrix. -/
theorem not_hasAllOnes3x3_counterexCaseIii9x9 : ¬ HasAllOnes3x3 counterexCaseIii9x9 := by
  rintro ⟨r, c, hrc⟩
  have hr_inj : Function.Injective (fun i : Fin 3 ↦ (r i).1) :=
    fun _ _ h ↦ r.injective (Fin.ext h)
  have hc_inj : Function.Injective (fun j : Fin 3 ↦ (c j).1) :=
    fun _ _ h ↦ c.injective (Fin.ext h)
  have h00 := counterexCaseIii9x9_eq_one_imp (hrc 0 0)
  rcases h00 with ⟨hr0, _, _⟩ | ⟨hr0lo, hr0hi, _, _, _⟩ | ⟨hr0, _⟩
  · have hc_lt4 : ∀ j : Fin 3, (c j).1 < 4 := fun j ↦ by
      rcases counterexCaseIii9x9_eq_one_imp (hrc 0 j) with ⟨_, hj, _⟩ | ⟨hlo, _, _, _, _⟩ | ⟨hlo, _⟩
      · exact hj
      · omega
      · omega
    have hr_lt4 : ∀ i : Fin 3, (r i).1 < 4 := fun i ↦ by
      have hc0 := hc_lt4 0
      rcases counterexCaseIii9x9_eq_one_imp (hrc i 0) with
        ⟨hi, _, _⟩ | ⟨_, _, hlo, _, _⟩ | ⟨_, hlo⟩
      · exact hi
      · omega
      · omega
    have hdisj : Disjoint (Finset.univ.image fun i : Fin 3 ↦ (r i).1)
        (Finset.univ.image fun j : Fin 3 ↦ (c j).1) := by
      rw [Finset.disjoint_left]
      intro x hxr hxc
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxr
      obtain ⟨j, _, hjx⟩ := Finset.mem_image.mp hxc
      rcases counterexCaseIii9x9_eq_one_imp (hrc i j) with
        ⟨_, _, hne⟩ | ⟨hlo, _, _, _, _⟩ | ⟨hlo, _⟩
      · exact hne hjx.symm
      · have := hr_lt4 i; omega
      · have := hr_lt4 i; omega
    have hsub : (Finset.univ.image fun i : Fin 3 ↦ (r i).1) ∪
        (Finset.univ.image fun j : Fin 3 ↦ (c j).1) ⊆ Finset.range 4 := by
      intro x hx
      rw [Finset.mem_range]
      rcases Finset.mem_union.mp hx with hxr | hxc
      · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hxr; exact hr_lt4 i
      · obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hxc; exact hc_lt4 j
    have hcard_r : (Finset.univ.image fun i : Fin 3 ↦ (r i).1).card = 3 := by
      rw [Finset.card_image_of_injective _ hr_inj]; simp
    have hcard_c : (Finset.univ.image fun j : Fin 3 ↦ (c j).1).card = 3 := by
      rw [Finset.card_image_of_injective _ hc_inj]; simp
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, hcard_r, hcard_c, Finset.card_range] at hcard_le
    omega
  · have hc_mid : ∀ j : Fin 3, 4 ≤ (c j).1 ∧ (c j).1 < 7 := fun j ↦ by
      rcases counterexCaseIii9x9_eq_one_imp (hrc 0 j) with ⟨hi, _, _⟩ | ⟨_, _, h1, h2, _⟩ | ⟨hi, _⟩
      · omega
      · exact ⟨h1, h2⟩
      · omega
    have hr_mid : ∀ i : Fin 3, 4 ≤ (r i).1 ∧ (r i).1 < 7 := fun i ↦ by
      have hc0 := hc_mid 0
      rcases counterexCaseIii9x9_eq_one_imp (hrc i 0) with ⟨_, hj, _⟩ | ⟨h1, h2, _, _, _⟩ | ⟨_, hj⟩
      · omega
      · exact ⟨h1, h2⟩
      · omega
    have h4r : 4 ∈ Finset.univ.image (fun i : Fin 3 ↦ (r i).1) := by
      have hsub : Finset.univ.image (fun i : Fin 3 ↦ (r i).1) ⊆ Finset.Ico 4 7 := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_Ico.mpr (hr_mid i)
      have hcard : (Finset.univ.image fun i : Fin 3 ↦ (r i).1).card = (Finset.Ico 4 7).card := by
        rw [Finset.card_image_of_injective _ hr_inj]; decide
      rw [Finset.eq_of_subset_of_card_le hsub hcard.ge]; decide
    have h4c : 4 ∈ Finset.univ.image (fun j : Fin 3 ↦ (c j).1) := by
      have hsub : Finset.univ.image (fun j : Fin 3 ↦ (c j).1) ⊆ Finset.Ico 4 7 := by
        intro x hx
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_Ico.mpr (hc_mid j)
      have hcard : (Finset.univ.image fun j : Fin 3 ↦ (c j).1).card = (Finset.Ico 4 7).card := by
        rw [Finset.card_image_of_injective _ hc_inj]; decide
      rw [Finset.eq_of_subset_of_card_le hsub hcard.ge]; decide
    obtain ⟨i, _, hi4⟩ := Finset.mem_image.mp h4r
    obtain ⟨j, _, hj4⟩ := Finset.mem_image.mp h4c
    rcases counterexCaseIii9x9_eq_one_imp (hrc i j) with ⟨h1, _, _⟩ | ⟨_, _, _, _, hne⟩ | ⟨h1, _⟩
    · omega
    · exact hne ⟨hi4, hj4⟩
    · omega
  · have hc_ge7 : ∀ j : Fin 3, 7 ≤ (c j).1 := fun j ↦ by
      rcases counterexCaseIii9x9_eq_one_imp (hrc 0 j) with ⟨hi, _, _⟩ | ⟨_, hi, _, _, _⟩ | ⟨_, hj⟩
      · omega
      · omega
      · exact hj
    have hsub : Finset.univ.image (fun j : Fin 3 ↦ (c j).1) ⊆ Finset.Ico 7 9 := by
      intro x hx
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_Ico.mpr ⟨hc_ge7 j, (c j).2⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hc_inj] at hcard
    simp only [Finset.card_univ, Fintype.card_fin, Nat.card_Ico] at hcard
    omega

/-- Non-vacuity of the Case `(I)(ii)` standing hypotheses at `(n, τ, σ) = (9, 57, 24)`. -/
theorem theorem1_9_I_ii_nonvacuity :
    ∃ (n τ σ : ℕ) (A : Matrix (Fin n) (Fin n) ℕ),
      8 ≤ n ∧ n ^ 2 - 3 * n ≤ τ ∧ τ ≤ n ^ 2 - 2 * n - 1 ∧
        τ + σ = n ^ 2 ∧ 2 * n + 1 ≤ σ ∧ σ ≤ 3 * n ∧
        3 ∣ (σ - 2 * n) ∧ Odd (3 * n - σ) ∧
        A ∈ classU n τ ∧ A.permanent = 6 ^ ((σ - 2 * n) / 3) * 2 ^ ((3 * n - σ) / 2) :=
  ⟨9, 57, 24, counterexCaseIii9x9, by omega, by omega, by omega, by omega, by omega, by omega,
    ⟨2, by omega⟩, ⟨1, by omega⟩, counterexCaseIii9x9_mem_classU,
    by rw [permanent_counterexCaseIii9x9]; decide⟩

/-- Refutation of Theorem 1.9 Case `(I)(ii)` (`\label{the2}`, `main.tex:182-218`): at
`(n, τ, σ) = (9, 57, 24)`, `(J_4 - I_4) ⊕ (J_3 - E_{11}) ⊕ J_2 ∈ U(9, 57)` achieves permanent
`72 = 6 ^ 2 · 2 ^ 1` yet is not combinatorially equivalent to any of the six claimed extremal
matrices `U, V, W, X, Y, F*`. -/
theorem refute_theorem1_9_I_ii :
    ¬ ∀ n τ σ : ℕ, 8 ≤ n → n ^ 2 - 3 * n ≤ τ → τ ≤ n ^ 2 - 2 * n - 1 →
      τ + σ = n ^ 2 → 2 * n + 1 ≤ σ → σ ≤ 3 * n →
      3 ∣ (σ - 2 * n) → Odd (3 * n - σ) →
      maxPerm n τ = 6 ^ ((σ - 2 * n) / 3) * 2 ^ ((3 * n - σ) / 2) ∧
        ∀ A ∈ classU n τ, A.permanent = maxPerm n τ →
          IsTheorem19CaseIiiForm (τ := τ) A := by
  intro h
  obtain ⟨hval, hcls⟩ := h 9 57 24 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ⟨2, by omega⟩ ⟨1, by omega⟩
  have hmax72 : maxPerm 9 57 = 72 := by simpa using hval
  have hform : IsTheorem19CaseIiiForm (τ := 57) counterexCaseIii9x9 :=
    hcls counterexCaseIii9x9 counterexCaseIii9x9_mem_classU
      (by rw [permanent_counterexCaseIii9x9, hmax72])
  exact not_hasAllOnes3x3_counterexCaseIii9x9 (hasAllOnes3x3_of_isTheorem19CaseIiiForm_9_57 hform)

/-! ### Part 3: Refutation of Claim 1 (`\label{cla2}`, `main.tex:599-611`) -/

/-- The expression
`k₂ · 6 ^ ⌊(σ - 2(m + 1) - s) / 3⌋ · 2 ^ ⌊(3(m + 1) - σ + s - 1) / 2⌋`
in Claim 1 (`\label{cla2}`, `main.tex:599-611`). -/
noncomputable def claim1Expr (k₂ : ℝ) (m σ s : ℤ) : ℝ :=
  k₂ * (6 : ℝ) ^ ⌊(((σ - 2 * (m + 1) - s : ℤ) : ℝ) / 3)⌋ *
    (2 : ℝ) ^ ⌊(((3 * (m + 1) - σ + s - 1 : ℤ) : ℝ) / 2)⌋

theorem claim1Expr_def (k₂ : ℝ) (m σ s : ℤ) :
    claim1Expr k₂ m σ s =
      k₂ * (6 : ℝ) ^ ⌊(((σ - 2 * (m + 1) - s : ℤ) : ℝ) / 3)⌋ *
        (2 : ℝ) ^ ⌊(((3 * (m + 1) - σ + s - 1 : ℤ) : ℝ) / 2)⌋ := by
  rfl

/-- Standing hypotheses of Claim 1 (`main.tex:405-625`) for a pair `1 ≤ s < s' ≤ m`:
`m > 8`, `2(m + 1) + 1 ≤ σ < 3m + 2` (Case 1), `k₂ ∈ {1, 3 / 2, 2, 3, 4}`, and both reduced
counts `σ - s - 2` and `σ - s' - 2` lie in the inductive range `[2m + 1, 3m]`. -/
def Claim1Standing (k₂ : ℝ) (m σ s s' : ℤ) : Prop :=
  8 < m ∧ 2 * (m + 1) + 1 ≤ σ ∧ σ < 3 * m + 2 ∧
    k₂ ∈ ({1, 3 / 2, 2, 3, 4} : Set ℝ) ∧
    1 ≤ s ∧ s < s' ∧ s' ≤ m ∧
    2 * m + 1 ≤ σ - s' - 2 ∧ σ - s - 2 ≤ 3 * m

theorem claim1Standing_def (k₂ : ℝ) (m σ s s' : ℤ) :
    Claim1Standing k₂ m σ s s' =
      (8 < m ∧ 2 * (m + 1) + 1 ≤ σ ∧ σ < 3 * m + 2 ∧
        k₂ ∈ ({1, 3 / 2, 2, 3, 4} : Set ℝ) ∧
        1 ≤ s ∧ s < s' ∧ s' ≤ m ∧
        2 * m + 1 ≤ σ - s' - 2 ∧ σ - s - 2 ≤ 3 * m) := by
  rfl

private theorem claim1_k2_pos {k₂ : ℝ} (hk : k₂ ∈ ({1, 3 / 2, 2, 3, 4} : Set ℝ)) :
    0 < k₂ := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl <;> norm_num

/-- Non-vacuity of `Claim1Standing` across all five residue/parity regimes `(i)–(v)`. -/
theorem claim1_standing_nonvacuity :
    (∃ k₂ m σ s s', Claim1Standing k₂ m σ s s' ∧
      (σ - 2 * (m + 1)) % 3 = 2 ∧ Odd (3 * (m + 1) - σ)) ∧
    (∃ k₂ m σ s s', Claim1Standing k₂ m σ s s' ∧
      (σ - 2 * (m + 1)) % 3 = 2 ∧ Even (3 * (m + 1) - σ)) ∧
    (∃ k₂ m σ s s', Claim1Standing k₂ m σ s s' ∧
      (σ - 2 * (m + 1)) % 3 = 1 ∧ Odd (3 * (m + 1) - σ)) ∧
    (∃ k₂ m σ s s', Claim1Standing k₂ m σ s s' ∧
      (σ - 2 * (m + 1)) % 3 = 1 ∧ Even (3 * (m + 1) - σ)) ∧
    (∃ k₂ m σ s s', Claim1Standing k₂ m σ s s' ∧
      (σ - 2 * (m + 1)) % 3 = 0) := by
  refine ⟨⟨1, 10, 30, 1, 2, ?_, by omega, ⟨1, by omega⟩⟩,
    ⟨1, 11, 32, 4, 5, ?_, by omega, ⟨2, by omega⟩⟩,
    ⟨1, 11, 31, 3, 4, ?_, by omega, ⟨2, by omega⟩⟩,
    ⟨1, 10, 29, 2, 3, ?_, by omega, ⟨2, by omega⟩⟩,
    ⟨1, 10, 28, 1, 2, ?_, by omega⟩⟩ <;>
  · rw [claim1Standing_def]
    refine ⟨by omega, by omega, by omega, by simp, by omega, by omega, by omega, by omega, by omega⟩

/-- Refutation of Claim 1(i) (`\label{cla2}`, `main.tex:600`): for `m = 10, σ = 30`, incrementing
`s = 1` to `s' = 2` doubles `claim1Expr k₂ m σ s` from `72 k₂` to `144 k₂`. -/
theorem refute_claim1_i :
    ¬ ∀ k₂ m σ s s', Claim1Standing k₂ m σ s s' →
      (σ - 2 * (m + 1)) % 3 = 2 → Odd (3 * (m + 1) - σ) →
      claim1Expr k₂ m σ s' ≤ claim1Expr k₂ m σ s := by
  intro h
  have hst : Claim1Standing 1 10 30 1 2 := by
    rw [claim1Standing_def]
    exact ⟨by omega, by omega, by omega, by simp, by omega, by omega, by omega, by omega, by omega⟩
  have hle := h 1 10 30 1 2 hst (by omega) ⟨1, by omega⟩
  rw [claim1Expr_def, claim1Expr_def] at hle
  norm_num at hle

/-- Refutation of Claim 1(ii) (`\label{cla2}`, `main.tex:602`): for `m = 11, σ = 32`, incrementing
`s = 4` to `s' = 5` doubles `claim1Expr k₂ m σ s` from `48 k₂` to `96 k₂`. -/
theorem refute_claim1_ii :
    ¬ ∀ k₂ m σ s s', Claim1Standing k₂ m σ s s' →
      (σ - 2 * (m + 1)) % 3 = 2 → Even (3 * (m + 1) - σ) →
      claim1Expr k₂ m σ s' ≤ claim1Expr k₂ m σ s := by
  intro h
  have hst : Claim1Standing 1 11 32 4 5 := by
    rw [claim1Standing_def]
    exact ⟨by omega, by omega, by omega, by simp, by omega, by omega, by omega, by omega, by omega⟩
  have hle := h 1 11 32 4 5 hst (by omega) ⟨2, by omega⟩
  rw [claim1Expr_def, claim1Expr_def] at hle
  norm_num at hle

/-- Refutation of Claim 1(iii) (`\label{cla2}`, `main.tex:604`): for `m = 11, σ = 31`, incrementing
`s = 3` to `s' = 4` doubles `claim1Expr k₂ m σ s` from `48 k₂` to `96 k₂`. -/
theorem refute_claim1_iii :
    ¬ ∀ k₂ m σ s s', Claim1Standing k₂ m σ s s' →
      (σ - 2 * (m + 1)) % 3 = 1 → Odd (3 * (m + 1) - σ) →
      claim1Expr k₂ m σ s' ≤ claim1Expr k₂ m σ s := by
  intro h
  have hst : Claim1Standing 1 11 31 3 4 := by
    rw [claim1Standing_def]
    exact ⟨by omega, by omega, by omega, by simp, by omega, by omega, by omega, by omega, by omega⟩
  have hle := h 1 11 31 3 4 hst (by omega) ⟨2, by omega⟩
  rw [claim1Expr_def, claim1Expr_def] at hle
  norm_num at hle

/-- Refutation of Claim 1(iv) (`\label{cla2}`, `main.tex:607`): for `m = 10, σ = 29`, incrementing
`s = 2` to `s' = 3` doubles `claim1Expr k₂ m σ s` from `24 k₂` to `48 k₂`. -/
theorem refute_claim1_iv :
    ¬ ∀ k₂ m σ s s', Claim1Standing k₂ m σ s s' →
      (σ - 2 * (m + 1)) % 3 = 1 → Even (3 * (m + 1) - σ) →
      claim1Expr k₂ m σ s' ≤ claim1Expr k₂ m σ s := by
  intro h
  have hst : Claim1Standing 1 10 29 2 3 := by
    rw [claim1Standing_def]
    exact ⟨by omega, by omega, by omega, by simp, by omega, by omega, by omega, by omega, by omega⟩
  have hle := h 1 10 29 2 3 hst (by omega) ⟨2, by omega⟩
  rw [claim1Expr_def, claim1Expr_def] at hle
  norm_num at hle

/-- Refutation of Claim 1(v) (`\label{cla2}`, `main.tex:610`): for `m = 10, σ = 28`, incrementing
`s = 1` to `s' = 2` doubles `claim1Expr k₂ m σ s` from `24 k₂` to `48 k₂`. -/
theorem refute_claim1_v :
    ¬ ∀ k₂ m σ s s', Claim1Standing k₂ m σ s s' →
      (σ - 2 * (m + 1)) % 3 = 0 →
      claim1Expr k₂ m σ s' ≤ claim1Expr k₂ m σ s := by
  intro h
  have hst : Claim1Standing 1 10 28 1 2 := by
    rw [claim1Standing_def]
    exact ⟨by omega, by omega, by omega, by simp, by omega, by omega, by omega, by omega, by omega⟩
  have hle := h 1 10 28 1 2 hst (by omega)
  rw [claim1Expr_def, claim1Expr_def] at hle
  norm_num at hle

/-- Refutation of all five parts `(i)–(v)` of Claim 1 for every valid
`k₂ ∈ {1, 3 / 2, 2, 3, 4}`: in each regime there exists a valid instance where incrementing `s` to
`s + 1` strictly doubles `claim1Expr k₂ m σ s`. -/
theorem refute_claim1_all_k2 {k₂ : ℝ} (hk : k₂ ∈ ({1, 3 / 2, 2, 3, 4} : Set ℝ)) :
    (Claim1Standing k₂ 10 30 1 2 ∧ (30 - 2 * (10 + 1) : ℤ) % 3 = 2 ∧
      Odd (3 * (10 + 1) - 30 : ℤ) ∧ claim1Expr k₂ 10 30 1 < claim1Expr k₂ 10 30 2) ∧
    (Claim1Standing k₂ 11 32 4 5 ∧ (32 - 2 * (11 + 1) : ℤ) % 3 = 2 ∧
      Even (3 * (11 + 1) - 32 : ℤ) ∧ claim1Expr k₂ 11 32 4 < claim1Expr k₂ 11 32 5) ∧
    (Claim1Standing k₂ 11 31 3 4 ∧ (31 - 2 * (11 + 1) : ℤ) % 3 = 1 ∧
      Odd (3 * (11 + 1) - 31 : ℤ) ∧ claim1Expr k₂ 11 31 3 < claim1Expr k₂ 11 31 4) ∧
    (Claim1Standing k₂ 10 29 2 3 ∧ (29 - 2 * (10 + 1) : ℤ) % 3 = 1 ∧
      Even (3 * (10 + 1) - 29 : ℤ) ∧ claim1Expr k₂ 10 29 2 < claim1Expr k₂ 10 29 3) ∧
    (Claim1Standing k₂ 10 28 1 2 ∧ (28 - 2 * (10 + 1) : ℤ) % 3 = 0 ∧
      claim1Expr k₂ 10 28 1 < claim1Expr k₂ 10 28 2) := by
  have hkpos := claim1_k2_pos hk
  refine ⟨⟨?_, by omega, ⟨1, by omega⟩, ?_⟩, ⟨?_, by omega, ⟨2, by omega⟩, ?_⟩,
    ⟨?_, by omega, ⟨2, by omega⟩, ?_⟩, ⟨?_, by omega, ⟨2, by omega⟩, ?_⟩,
    ⟨?_, by omega, ?_⟩⟩
  · rw [claim1Standing_def]
    exact ⟨by omega, by omega, by omega, hk, by omega, by omega, by omega, by omega, by omega⟩
  · rw [claim1Expr_def, claim1Expr_def]
    have h1 : ⌊(((30 - 2 * (10 + 1) - 1 : ℤ) : ℝ) / 3)⌋ = 2 := by norm_num
    have h2 : ⌊(((3 * (10 + 1) - 30 + 1 - 1 : ℤ) : ℝ) / 2)⌋ = 1 := by norm_num
    have h3 : ⌊(((30 - 2 * (10 + 1) - 2 : ℤ) : ℝ) / 3)⌋ = 2 := by norm_num
    have h4 : ⌊(((3 * (10 + 1) - 30 + 2 - 1 : ℤ) : ℝ) / 2)⌋ = 2 := by norm_num
    rw [h1, h2, h3, h4]; norm_num; linarith
  · rw [claim1Standing_def]
    exact ⟨by omega, by omega, by omega, hk, by omega, by omega, by omega, by omega, by omega⟩
  · rw [claim1Expr_def, claim1Expr_def]
    have h1 : ⌊(((32 - 2 * (11 + 1) - 4 : ℤ) : ℝ) / 3)⌋ = 1 := by norm_num
    have h2 : ⌊(((3 * (11 + 1) - 32 + 4 - 1 : ℤ) : ℝ) / 2)⌋ = 3 := by norm_num
    have h3 : ⌊(((32 - 2 * (11 + 1) - 5 : ℤ) : ℝ) / 3)⌋ = 1 := by norm_num
    have h4 : ⌊(((3 * (11 + 1) - 32 + 5 - 1 : ℤ) : ℝ) / 2)⌋ = 4 := by norm_num
    rw [h1, h2, h3, h4]; norm_num; linarith
  · rw [claim1Standing_def]
    exact ⟨by omega, by omega, by omega, hk, by omega, by omega, by omega, by omega, by omega⟩
  · rw [claim1Expr_def, claim1Expr_def]
    have h1 : ⌊(((31 - 2 * (11 + 1) - 3 : ℤ) : ℝ) / 3)⌋ = 1 := by norm_num
    have h2 : ⌊(((3 * (11 + 1) - 31 + 3 - 1 : ℤ) : ℝ) / 2)⌋ = 3 := by norm_num
    have h3 : ⌊(((31 - 2 * (11 + 1) - 4 : ℤ) : ℝ) / 3)⌋ = 1 := by norm_num
    have h4 : ⌊(((3 * (11 + 1) - 31 + 4 - 1 : ℤ) : ℝ) / 2)⌋ = 4 := by norm_num
    rw [h1, h2, h3, h4]; norm_num; linarith
  · rw [claim1Standing_def]
    exact ⟨by omega, by omega, by omega, hk, by omega, by omega, by omega, by omega, by omega⟩
  · rw [claim1Expr_def, claim1Expr_def]
    have h1 : ⌊(((29 - 2 * (10 + 1) - 2 : ℤ) : ℝ) / 3)⌋ = 1 := by norm_num
    have h2 : ⌊(((3 * (10 + 1) - 29 + 2 - 1 : ℤ) : ℝ) / 2)⌋ = 2 := by norm_num
    have h3 : ⌊(((29 - 2 * (10 + 1) - 3 : ℤ) : ℝ) / 3)⌋ = 1 := by norm_num
    have h4 : ⌊(((3 * (10 + 1) - 29 + 3 - 1 : ℤ) : ℝ) / 2)⌋ = 3 := by norm_num
    rw [h1, h2, h3, h4]; norm_num; linarith
  · rw [claim1Standing_def]
    exact ⟨by omega, by omega, by omega, hk, by omega, by omega, by omega, by omega, by omega⟩
  · rw [claim1Expr_def, claim1Expr_def]
    have h1 : ⌊(((28 - 2 * (10 + 1) - 1 : ℤ) : ℝ) / 3)⌋ = 1 := by norm_num
    have h2 : ⌊(((3 * (10 + 1) - 28 + 1 - 1 : ℤ) : ℝ) / 2)⌋ = 2 := by norm_num
    have h3 : ⌊(((28 - 2 * (10 + 1) - 2 : ℤ) : ℝ) / 3)⌋ = 1 := by norm_num
    have h4 : ⌊(((3 * (10 + 1) - 28 + 2 - 1 : ℤ) : ℝ) / 2)⌋ = 3 := by norm_num
    rw [h1, h2, h3, h4]; norm_num; linarith

end Papers.arxiv_2502_12787
