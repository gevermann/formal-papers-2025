module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadej Starčić, "Isotropy groups of the
   action of orthogonal similarity on skew-symmetric and on complex orthogonal matrices",
   arXiv:2512.14871 (v1, 2025-12-16), https://arxiv.org/abs/2512.14871. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Papers.arxiv_2512_14871.BlockEquationAlg

/-!
# Alternating-Form Recursive Solver, Solution Bijection, Dimension, and Worked Example

Recursive construction and bijection for block upper-triangular Toeplitz solutions `𝒳 ∈ 𝕋^{α,μ}`
to `𝒞 = ℱ 𝒳ᵀ ℱ ℬ 𝒳` (Lemma 3.1 `\label{EqT}`, Conditions (I)–(III) `\label{stabs0,stabs4,stabs2}`),
complex tangent dimension `(3.3) \label{cdim}`, and worked `N = 2, α = (3, 2)` example
(Example 3.2) from Section 3 of `arXiv:2512.14871v1`, formalized under standard Lean axioms.

## Source notes
- Lemma 3.1 / Condition (II): `(Z_j^r)ᵀ = (-1)^{\alpha_r + j} Z_j^r` (`1 ≤ j < α_r`), diagonal
  update `Z_j^r + \frac{1}{2}(C_j^r - D_j^{rr})`, off-diagonal factor `-A_0^{rr}(C_0^r)^{-1}`.
- Equation `(3.3)`: for `s < r`, `b_{rs} = \min(\alpha_r, \alpha_s) = \alpha_r` (not `\alpha_s`).
- Example 3.2: `M = -A_1 J^{-1} Pᵀ A_2`, `B_1 = -\frac{1}{2} A_1 J^{-1} Pᵀ P + A_1 J^{-1} Z_1`,
  `B_2 = \frac{1}{2} A_2 Mᵀ J M + A_2 Z_2`, `N = A_1 J^{-1}(B_1ᵀ J M - Pᵀ B_2 + Qᵀ A_2)`.
-/

public section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2512_14871

open Matrix

variable {N : ℕ} {α μ : Fin N → ℕ}

/-! ### 1. Recursive solver, complete solution bijection, and Conditions (I)–(III) -/

private noncomputable def solveAltFormStep (α : Fin N → ℕ) (B C : AltFormFamily α μ)
    (A₀ : DiagBlockFamily μ) (Alow : LowerBlockFamily α μ) (Z : AltFormFamily α μ)
    (prev : BlockSeqFamily μ) (r s : Fin N) (j : ℕ) : Matrix (Fin (μ r)) (Fin (μ s)) ℂ :=
  if hsr : s < r then if hj : j < α r then Alow r s hsr ⟨j, hj⟩ else 0
  else if hrs : r = s then
    (if hj : j < α r then if j = 0 then A₀ r else A₀ r * (C r ⟨0, by omega⟩)⁻¹ *
      (Z r ⟨j, hj⟩ + (1 / 2 : ℂ) • (C r ⟨j, hj⟩ - altEqD α B prev r r j))
    else 0).submatrix id (finCongr (congrArg μ hrs.symm))
  else if hj : j < α s then
    if h0 : 0 < α r then -(A₀ r * (C r ⟨0, h0⟩)⁻¹ * altEqD α B prev r s j) else 0 else 0

/-- Recursive coefficient solver constructing all Toeplitz blocks `A r s j` from `(A₀, Alow, Z)`. -/
noncomputable def solveAltFormBlocks (α : Fin N → ℕ) (B C : AltFormFamily α μ)
    (A₀ : DiagBlockFamily μ) (Alow : LowerBlockFamily α μ) (Z : AltFormFamily α μ) :
    BlockSeqFamily μ := (solveAltFormStep α B C A₀ Alow Z)^[(∑ r : Fin N, α r) * (N + 1) + 1] 0

/-- Block upper-triangular Toeplitz matrix `𝒳` assembled from `solveAltFormBlocks`. -/
noncomputable def solveAltFormMatrix (α : Fin N → ℕ) (B C : AltFormFamily α μ)
    (A₀ : DiagBlockFamily μ) (Alow : LowerBlockFamily α μ) (Z : AltFormFamily α μ) :
    Matrix (Fin (sumDims fun r ↦ α r * μ r)) (Fin (sumDims fun r ↦ α r * μ r)) ℂ :=
  blockToeplitzSeq α μ (solveAltFormBlocks α B C A₀ Alow Z)

/-- Unfolding of `solveAltFormMatrix` as `blockToeplitzSeq` of `solveAltFormBlocks`. -/
theorem solveAltFormMatrix_def (α : Fin N → ℕ) (B C : AltFormFamily α μ)
    (A₀ : DiagBlockFamily μ) (Alow : LowerBlockFamily α μ) (Z : AltFormFamily α μ) :
    solveAltFormMatrix α B C A₀ Alow Z =
      blockToeplitzSeq α μ (solveAltFormBlocks α B C A₀ Alow Z) := by rfl

private def cellStage (α : Fin N → ℕ) (r s : Fin N) (j : ℕ) : ℕ :=
  if s < r ∨ (r = s ∧ j = 0) ∨ min (α r) (α s) ≤ j then 0
  else j * (N + 1) + ((s : ℕ) - (r : ℕ)) + 1

private lemma cellStage_le_bound (α : Fin N → ℕ) (r s : Fin N) (j : ℕ) :
    cellStage α r s j ≤ (∑ u : Fin N, α u) * (N + 1) := by
  dsimp only [cellStage]; split_ifs with h
  · exact Nat.zero_le _
  · push Not at h; have hj_lt : j < α s := lt_of_lt_of_le h.2.2 (min_le_right _ _)
    have hαs : α s ≤ ∑ u : Fin N, α u :=
      Finset.single_le_sum (fun u _ ↦ Nat.zero_le (α u)) (Finset.mem_univ s)
    have hdiff : (s : ℕ) - (r : ℕ) < N := lt_of_le_of_lt (Nat.sub_le _ _) s.2
    exact le_trans (show j * (N + 1) + ((s : ℕ) - (r : ℕ)) + 1 ≤ (j + 1) * (N + 1) by nlinarith)
      (Nat.mul_le_mul_right (N + 1) (by omega))

private lemma cellStage_lt_of_idx_lt (α : Fin N → ℕ) (u v r s : Fin N) {idx j : ℕ}
    (hidx : idx < j) (hrs_pos : 0 < cellStage α r s j) :
    cellStage α u v idx < cellStage α r s j := by
  dsimp only [cellStage] at hrs_pos ⊢; split_ifs at hrs_pos with hrs
  · omega
  · split_ifs with huv <;> [exact hrs_pos;
      (have := lt_of_le_of_lt (Nat.sub_le (v : ℕ) (u : ℕ)) v.2; nlinarith)]

private lemma altEqD_congr_stage (hα : StrictAnti α) (B : AltFormFamily α μ)
    {A₁ A₂ : BlockSeqFamily μ} {r s : Fin N} {j : ℕ} (hrs : r ≤ s) (hj : j < α s)
    (hne : ¬ (r = s ∧ j = 0))
    (hag : ∀ u v idx, cellStage α u v idx < cellStage α r s j → A₁ u v idx = A₂ u v idx) :
    altEqD α B A₁ r s j = altEqD α B A₂ r s j := by
  have hj_min : j < min (α r) (α s) := lt_min (lt_of_lt_of_le hj (hα.antitone hrs)) hj
  have hst_eq : cellStage α r s j = j * (N + 1) + ((s : ℕ) - (r : ℕ)) + 1 := by
    rw [cellStage, ite_eq_right_iff.mpr]; rintro (h1 | h1 | h1) <;> omega
  have hst_pos : 0 < cellStage α r s j := by omega
  refine altEqD_congr_pred hα B hrs fun u v idx hc ↦ hag u v idx ?_
  rcases hc with hvu | ⟨_, _, hidx | ⟨rfl, hdiff⟩⟩
  · rw [cellStage, ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl hvu) h]; exact hst_pos
  · exact cellStage_lt_of_idx_lt α u v r s hidx hst_pos
  · rw [hst_eq]; dsimp only [cellStage]; split_ifs <;> omega

private lemma solveAltFormStep_fixed_and_unique (hα : StrictAnti α) (B C : AltFormFamily α μ)
    (A₀ : DiagBlockFamily μ) (Alow : LowerBlockFamily α μ) (Z : AltFormFamily α μ) :
    solveAltFormStep α B C A₀ Alow Z (solveAltFormBlocks α B C A₀ Alow Z) =
      solveAltFormBlocks α B C A₀ Alow Z ∧
    ∀ A', solveAltFormStep α B C A₀ Alow Z A' = A' → A' = solveAltFormBlocks α B C A₀ Alow Z := by
  refine stage_fixedPt_unique (solveAltFormStep α B C A₀ Alow Z) (cellStage α) _
    (cellStage_le_bound α) (fun r s j x y hag ↦ ?_) 0
  dsimp only [solveAltFormStep]; by_cases hsr : s < r
  · simp [hsr]
  · simp only [hsr, ↓reduceDIte]; by_cases hrs : r = s
    · subst hrs; simp only [↓reduceDIte]; split_ifs with hj hjz <;>
        [rfl; rw [altEqD_congr_stage hα B le_rfl hj (fun h ↦ hjz h.2) hag]; rfl]
    · simp only [hrs, ↓reduceDIte]; split_ifs with hj h0 <;>
        [rw [altEqD_congr_stage hα B (le_of_not_gt hsr) hj (fun h ↦ hrs h.1) hag]; rfl; rfl]

/-- Below the main block-diagonal (`s < r`), `solveAltFormBlocks` equals `Alow`. -/
theorem solveAltFormBlocks_low (hα : StrictAnti α) (B C : AltFormFamily α μ)
    (A₀ : DiagBlockFamily μ) (Alow : LowerBlockFamily α μ) (Z : AltFormFamily α μ)
    {r s : Fin N} (hsr : s < r) {j : ℕ} (hj : j < α r) :
    solveAltFormBlocks α B C A₀ Alow Z r s j = Alow r s hsr ⟨j, hj⟩ := by
  conv_lhs => rw [← (solveAltFormStep_fixed_and_unique hα B C A₀ Alow Z).1]
  simp [solveAltFormStep, hsr, hj]

/-- At index `0` on the main block-diagonal (`0 < α_r`), `solveAltFormBlocks` equals `A₀`. -/
@[simp] theorem solveAltFormBlocks_diag_zero (hα : StrictAnti α) (B C : AltFormFamily α μ)
    (A₀ : DiagBlockFamily μ) (Alow : LowerBlockFamily α μ) (Z : AltFormFamily α μ)
    (r : Fin N) (h0 : 0 < α r) : solveAltFormBlocks α B C A₀ Alow Z r r 0 = A₀ r := by
  conv_lhs => rw [← (solveAltFormStep_fixed_and_unique hα B C A₀ Alow Z).1]
  simp [solveAltFormStep, h0]

/-- Diagonal recursion of `solveAltFormBlocks` for `1 ≤ j < α_r` via `Z` and `C - altEqD`. -/
theorem solveAltFormBlocks_diag_pos (hα : StrictAnti α) (B C : AltFormFamily α μ)
    (A₀ : DiagBlockFamily μ) (Alow : LowerBlockFamily α μ) (Z : AltFormFamily α μ)
    (r : Fin N) {j : ℕ} (hj1 : 1 ≤ j) (hj : j < α r) :
    solveAltFormBlocks α B C A₀ Alow Z r r j = A₀ r * (C r ⟨0, by omega⟩)⁻¹ * (Z r ⟨j, hj⟩ +
      (1 / 2 : ℂ) • (C r ⟨j, hj⟩ - altEqD α B (solveAltFormBlocks α B C A₀ Alow Z) r r j)) := by
  conv_lhs => rw [← (solveAltFormStep_fixed_and_unique hα B C A₀ Alow Z).1]
  simp [solveAltFormStep, show j ≠ 0 by omega, hj]

/-- Off-diagonal recursion of `solveAltFormBlocks` for `r < s` and `j < α_s`. -/
theorem solveAltFormBlocks_upper (hα : StrictAnti α) (B C : AltFormFamily α μ)
    (A₀ : DiagBlockFamily μ) (Alow : LowerBlockFamily α μ) (Z : AltFormFamily α μ)
    {r s : Fin N} (hrs : r < s) {j : ℕ} (hj : j < α s) :
    solveAltFormBlocks α B C A₀ Alow Z r s j =
      -(A₀ r * (C r ⟨0, lt_of_le_of_lt (Nat.zero_le j)
          (lt_of_lt_of_le hj (hα.antitone hrs.le))⟩)⁻¹ *
        altEqD α B (solveAltFormBlocks α B C A₀ Alow Z) r s j) := by
  conv_lhs => rw [← (solveAltFormStep_fixed_and_unique hα B C A₀ Alow Z).1]
  have h0 : 0 < α r := lt_of_le_of_lt (Nat.zero_le j) (lt_of_lt_of_le hj (hα.antitone hrs.le))
  simp [solveAltFormStep, not_lt_of_ge hrs.le, ne_of_lt hrs, hj, h0]

/-- Outside `0 ≤ j < min(α_r, α_s)`, `solveAltFormBlocks` vanishes. -/
theorem solveAltFormBlocks_of_ge (hα : StrictAnti α) (B C : AltFormFamily α μ)
    (A₀ : DiagBlockFamily μ) (Alow : LowerBlockFamily α μ) (Z : AltFormFamily α μ)
    (r s : Fin N) {j : ℕ} (hj : min (α r) (α s) ≤ j) :
    solveAltFormBlocks α B C A₀ Alow Z r s j = 0 := by
  conv_lhs => rw [← (solveAltFormStep_fixed_and_unique hα B C A₀ Alow Z).1]
  dsimp only [solveAltFormStep]; by_cases hsr : s < r
  · have := hα hsr; simp [hsr, show ¬ j < α r by omega]
  · simp only [hsr, ↓reduceDIte]; by_cases hrs : r = s
    · subst hrs; simp [show ¬ j < α r by simp at hj; omega]
    · have := hα (lt_of_le_of_ne (le_of_not_gt hsr) hrs); simp [hrs, show ¬ j < α s by omega]

/-- Valid parameters `(A₀, Alow, Z)` produce a solution `𝒳 ∈ 𝕋^{α,μ}` of `ℱ 𝒳ᵀ ℱ ℬ 𝒳 = 𝒞`. -/
theorem solveAltFormMatrix_solves (hα : StrictAnti α) {B C : AltFormFamily α μ}
    (hB : AltFormCoeffs α μ B) (hC : AltFormCoeffs α μ C) (A₀ : DiagBlockFamily μ)
    (Alow : LowerBlockFamily α μ) (Z : AltFormFamily α μ)
    (hA₀ : ∀ r, (A₀ r)ᵀ * B r ⟨0, ((altFormCoeffs_def α μ B).mp hB).1 r⟩ * A₀ r =
      C r ⟨0, ((altFormCoeffs_def α μ C).mp hC).1 r⟩)
    (hZ : ∀ r (j : Fin (α r)), 1 ≤ (j : ℕ) → (Z r j)ᵀ = ((-1 : ℂ) ^ (α r + (j : ℕ))) • Z r j) :
    IsBlockUpperToeplitz α μ (solveAltFormMatrix α B C A₀ Alow Z) ∧
      altFlipMatrix α μ * (solveAltFormMatrix α B C A₀ Alow Z)ᵀ * altFlipMatrix α μ *
        altFormMatrix B * solveAltFormMatrix α B C A₀ Alow Z = altFormMatrix C := by
  set A := solveAltFormBlocks α B C A₀ Alow Z; set h0 := ((altFormCoeffs_def α μ B).mp hB).1
  have hdetC := ((altFormCoeffs_def α μ C).mp hC).2.1
  have hA0 (r : Fin N) : A r r 0 = A₀ r := solveAltFormBlocks_diag_zero hα B C A₀ Alow Z r (h0 r)
  refine ⟨(isBlockUpperToeplitz_def α μ _).mpr ⟨fun r s i ↦ A r s i,
    by rw [solveAltFormMatrix_def, blockToeplitzSeq_def]⟩, ?_⟩
  rw [solveAltFormMatrix_def, altFormEq_iff_blockRowEqs hα hB hC A]
  refine ⟨fun r ↦ by rw [hA0 r]; exact hA₀ r, fun r j hj hj1 ↦ ?_, fun r s hrs j hj ↦ ?_⟩
  · have h0r := h0 r; have hinv := (pseudoOrth_det_and_inv (hdetC r h0r) (hA₀ r)).2.1
    have hB0T : (B r ⟨0, h0r⟩)ᵀ = ((-1 : ℂ) ^ (α r - 1)) • B r ⟨0, h0r⟩ := by
      simpa using ((altFormCoeffs_def α μ B).mp hB).2.2 r ⟨0, h0r⟩
    set R := C r ⟨j, hj⟩ - altEqD α B A r r j; set ε := (-1 : ℂ) ^ (α r + j)
    have hU : (A₀ r)ᵀ * B r ⟨0, h0r⟩ * A r r j = (1 / 2 : ℂ) • R + Z r ⟨j, hj⟩ := by
      rw [show A r r j = _ from solveAltFormBlocks_diag_pos hα B C A₀ Alow Z r hj1 hj,
        ← Matrix.mul_assoc ((A₀ r)ᵀ * B r ⟨0, h0r⟩), hinv, Matrix.one_mul, add_comm]
    have hRT : Rᵀ = (-ε) • R := by
      dsimp only [R]; rw [Matrix.transpose_sub, ((altFormCoeffs_def α μ C).mp hC).2.2 r ⟨j, hj⟩,
        neg_one_pow_eq_of_mod_eq (a := α r - 1 - j) (b := α r + j + 1) (by omega),
        altEqD_diag_transpose hB A r hj1, ← smul_sub, pow_succ]; simp [ε, neg_smul]
    rw [hA0 r, diag_conj_term hB0T h0r, ← sub_eq_add_neg]
    exact ((skew_symm_decomp_iff (ε := ε)
      (by dsimp [ε]; rw [← pow_add, ← two_mul, pow_mul]; norm_num) hRT).mpr
        ⟨hZ r ⟨j, hj⟩ hj1, hU⟩).1
  · have h0r := h0 r; have hinv := (pseudoOrth_det_and_inv (hdetC r h0r) (hA₀ r)).2.1
    rw [hA0 r, show A r s j = _ from solveAltFormBlocks_upper hα B C A₀ Alow Z hrs hj,
      Matrix.mul_neg, ← Matrix.mul_assoc ((A₀ r)ᵀ * B r ⟨0, h0r⟩), hinv, Matrix.one_mul]

/-- Canonical diagonal parameter `Z_j^r` extracted from `A`, vanishing at `j = 0`. -/
noncomputable def extractAltFormZ (B : AltFormFamily α μ) (A : BlockSeqFamily μ)
    (r : Fin N) (j : Fin (α r)) : Matrix (Fin (μ r)) (Fin (μ r)) ℂ :=
  if (j : ℕ) = 0 then 0 else (1 / 2 : ℂ) • ((A r r 0)ᵀ * altCoeffAt (B r) 0 * A r r (j : ℕ) -
    ((-1 : ℂ) ^ (j : ℕ)) • ((A r r (j : ℕ))ᵀ * altCoeffAt (B r) 0 * A r r 0))

private lemma extractAltFormZ_transpose {B : AltFormFamily α μ} (hB : AltFormCoeffs α μ B)
    (A : BlockSeqFamily μ) (r : Fin N) (j : Fin (α r)) (hj1 : 1 ≤ (j : ℕ)) :
    (extractAltFormZ B A r j)ᵀ = ((-1 : ℂ) ^ (α r + (j : ℕ))) • extractAltFormZ B A r j := by
  have h0r := ((altFormCoeffs_def α μ B).mp hB).1 r
  have hB0T : (B r ⟨0, h0r⟩)ᵀ = ((-1 : ℂ) ^ (α r - 1)) • B r ⟨0, h0r⟩ := by
    simpa using ((altFormCoeffs_def α μ B).mp hB).2.2 r ⟨0, h0r⟩
  have hp : (-1 : ℂ) ^ (α r + (j : ℕ)) * (-1 : ℂ) ^ (α r + (j : ℕ)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  simp only [extractAltFormZ, show (j : ℕ) ≠ 0 by omega, ↓reduceIte, altCoeffAt_of_lt _ h0r,
    diag_conj_term hB0T h0r, sub_neg_eq_add]
  set U := (A r r 0)ᵀ * B r ⟨0, h0r⟩ * A r r (j : ℕ)
  ext x y; simp only [Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  linear_combination -(1 / 2 * U y x) * hp

private lemma eq_solveAltFormBlocks_of_sol (hα : StrictAnti α) {B C : AltFormFamily α μ}
    (hB : AltFormCoeffs α μ B) (hC : AltFormCoeffs α μ C) {A : BlockSeqFamily μ}
    (hzero : ∀ r s j, min (α r) (α s) ≤ j → A r s j = 0)
    (hsol : altFlipMatrix α μ * (blockToeplitzSeq α μ A)ᵀ * altFlipMatrix α μ *
      altFormMatrix B * blockToeplitzSeq α μ A = altFormMatrix C) :
    A = solveAltFormBlocks α B C (fun r ↦ A r r 0) (fun r s _ j ↦ A r s (j : ℕ))
      (extractAltFormZ B A) := by
  set h0 := ((altFormCoeffs_def α μ B).mp hB).1; have hdetC := ((altFormCoeffs_def α μ C).mp hC).2.1
  obtain ⟨ha, hb1, hb2⟩ := (altFormEq_iff_blockRowEqs hα hB hC A).mp hsol
  refine (solveAltFormStep_fixed_and_unique hα B C _ _ _).2 A ?_
  ext r s j x y; dsimp only [solveAltFormStep]; by_cases hsr : s < r
  · simp only [hsr, ↓reduceDIte]; by_cases hj : j < α r
    · simp [hj]
    · have := hα hsr; simp [hj, hzero r s j (by omega)]
  · simp only [hsr, ↓reduceDIte]; by_cases hrs : r = s
    · subst hrs; simp only [↓reduceDIte, finCongr_refl, Matrix.submatrix_apply, Equiv.refl_apply,
        id_eq]; by_cases hj : j < α r
      · simp only [hj, ↓reduceDIte]; by_cases hjz : j = 0
        · subst hjz; simp
        · simp only [hjz, ↓reduceIte]; have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hjz
          have hinv := (pseudoOrth_det_and_inv (hdetC r (h0 r)) (ha r)).2.2
          have hW : extractAltFormZ B A r ⟨j, hj⟩ +
              (1 / 2 : ℂ) • (C r ⟨j, hj⟩ - altEqD α B A r r j) =
              (A r r 0)ᵀ * B r ⟨0, h0 r⟩ * A r r j := by
            simp only [extractAltFormZ, hjz, ↓reduceIte, altCoeffAt_of_lt _ (h0 r),
              ← hb1 r j hj hj1]; ext a b; simp; ring
          rw [hW, ← Matrix.mul_assoc (A r r 0 * _) ((A r r 0)ᵀ * _), hinv, Matrix.one_mul]
      · simp [hj, hzero r r j (by simp; omega)]
    · simp only [hrs, ↓reduceDIte]; have hrs_lt : r < s := lt_of_le_of_ne (le_of_not_gt hsr) hrs
      by_cases hj : j < α s
      · have h0r := h0 r; have hinv := (pseudoOrth_det_and_inv (hdetC r h0r) (ha r)).2.2
        simp only [hj, h0r, ↓reduceDIte]
        rw [show -(A r r 0 * (C r ⟨0, h0r⟩)⁻¹ * altEqD α B A r s j) = A r s j by
          rw [← Matrix.mul_neg, ← hb2 r s hrs_lt j hj,
            ← Matrix.mul_assoc (A r r 0 * _) ((A r r 0)ᵀ * _), hinv, Matrix.one_mul]]
      · have := hα hrs_lt; simp [hj, hzero r s j (by omega)]

/-- Complete characterization of `𝒳 ∈ 𝕋^{α,μ}` solving `ℱ 𝒳ᵀ ℱ ℬ 𝒳 = 𝒞` via `(A₀, Alow, Z)`. -/
theorem lemma_eqT_iff (hα : StrictAnti α) {B C : AltFormFamily α μ}
    (hB : AltFormCoeffs α μ B) (hC : AltFormCoeffs α μ C)
    (X : Matrix (Fin (sumDims fun r ↦ α r * μ r)) (Fin (sumDims fun r ↦ α r * μ r)) ℂ) :
    (IsBlockUpperToeplitz α μ X ∧
        altFlipMatrix α μ * Xᵀ * altFlipMatrix α μ * altFormMatrix B * X = altFormMatrix C) ↔
      ∃ (A₀ : DiagBlockFamily μ) (Alow : LowerBlockFamily α μ) (Z : AltFormFamily α μ),
        (∀ r, (A₀ r)ᵀ * B r ⟨0, ((altFormCoeffs_def α μ B).mp hB).1 r⟩ * A₀ r =
          C r ⟨0, ((altFormCoeffs_def α μ C).mp hC).1 r⟩) ∧
        (∀ r, Z r ⟨0, ((altFormCoeffs_def α μ B).mp hB).1 r⟩ = 0) ∧
        (∀ r (j : Fin (α r)), 1 ≤ (j : ℕ) → (Z r j)ᵀ = ((-1 : ℂ) ^ (α r + (j : ℕ))) • Z r j) ∧
        X = solveAltFormMatrix α B C A₀ Alow Z := by
  constructor
  · rintro ⟨hT, hsol⟩; obtain ⟨Afin, rfl⟩ := (isBlockUpperToeplitz_def α μ X).mp hT
    set A : BlockSeqFamily μ := fun r s j ↦
      if hj : j < min (α r) (α s) then Afin r s ⟨j, hj⟩ else 0
    have hX_eq : (blockMatrixFin fun r s ↦ rectUpperToeplitz (α r) (α s) (μ r) (μ s) (Afin r s)) =
        blockToeplitzSeq α μ A := by
      rw [blockToeplitzSeq_def]; congr 1; ext r s : 2; congr 1; funext ⟨j, hj⟩
      simp only [A, hj, ↓reduceDIte]
    rw [hX_eq] at hsol ⊢
    have hzero (r s : Fin N) (j : ℕ) (hj : min (α r) (α s) ≤ j) : A r s j = 0 := by
      simp only [A, not_lt_of_ge hj, ↓reduceDIte]
    obtain ⟨ha, _, _⟩ := (altFormEq_iff_blockRowEqs hα hB hC A).mp hsol
    refine ⟨fun r ↦ A r r 0, fun r s _ j ↦ A r s (j : ℕ), extractAltFormZ B A, ha,
      fun r ↦ by simp [extractAltFormZ], extractAltFormZ_transpose hB A, ?_⟩
    rw [solveAltFormMatrix_def, ← eq_solveAltFormBlocks_of_sol hα hB hC hzero hsol]
  · rintro ⟨A₀, Alow, Z, hA₀, _, hZ, rfl⟩; exact solveAltFormMatrix_solves hα hB hC A₀ Alow Z hA₀ hZ

/-- Injectivity of `solveAltFormMatrix` on normalized parameters `(A₀, Alow, Z)` (`Z r 0 = 0`). -/
theorem solveAltFormMatrix_inj (hα : StrictAnti α) {B C : AltFormFamily α μ}
    (hB : AltFormCoeffs α μ B) (hC : AltFormCoeffs α μ C)
    {A₀ A₀' : DiagBlockFamily μ} {Alow Alow' : LowerBlockFamily α μ} {Z Z' : AltFormFamily α μ}
    (hA₀ : ∀ r, (A₀ r)ᵀ * B r ⟨0, ((altFormCoeffs_def α μ B).mp hB).1 r⟩ * A₀ r =
      C r ⟨0, ((altFormCoeffs_def α μ C).mp hC).1 r⟩)
    (hZ0 : ∀ r, Z r ⟨0, ((altFormCoeffs_def α μ B).mp hB).1 r⟩ = 0)
    (hZ0' : ∀ r, Z' r ⟨0, ((altFormCoeffs_def α μ B).mp hB).1 r⟩ = 0)
    (heq : solveAltFormMatrix α B C A₀ Alow Z = solveAltFormMatrix α B C A₀' Alow' Z') :
    A₀ = A₀' ∧ Alow = Alow' ∧ Z = Z' := by
  set h0 := ((altFormCoeffs_def α μ B).mp hB).1; have hdetC := ((altFormCoeffs_def α μ C).mp hC).2.1
  rw [solveAltFormMatrix_def, solveAltFormMatrix_def, blockToeplitzSeq_def,
    blockToeplitzSeq_def] at heq
  have hblk_eq : solveAltFormBlocks α B C A₀ Alow Z = solveAltFormBlocks α B C A₀' Alow' Z' := by
    ext r s j x y; by_cases hj : j < min (α r) (α s)
    · exact congr_fun (congr_fun (congr_fun
        (rectUpperToeplitz_injective (blockMatrixFin_ext heq r s)) ⟨j, hj⟩) x) y
    · rw [solveAltFormBlocks_of_ge hα _ _ _ _ _ r s (le_of_not_gt hj),
        solveAltFormBlocks_of_ge hα _ _ _ _ _ r s (le_of_not_gt hj)]
  have hA₀_eq : A₀ = A₀' := funext fun r ↦ by
    rw [← solveAltFormBlocks_diag_zero hα B C A₀ Alow Z r (h0 r), hblk_eq,
      solveAltFormBlocks_diag_zero hα B C A₀' Alow' Z' r (h0 r)]
  have hAlow_eq : Alow = Alow' := by
    ext r s hsr ⟨j, hj⟩ x y; have h := congr_fun (congr_fun (congr_fun hblk_eq r) s) j
    rw [solveAltFormBlocks_low hα B C A₀ Alow Z hsr hj,
      solveAltFormBlocks_low hα B C A₀' Alow' Z' hsr hj] at h; exact congr_fun (congr_fun h x) y
  refine ⟨hA₀_eq, hAlow_eq, ?_⟩; subst hA₀_eq; subst hAlow_eq
  ext r ⟨j, hj⟩ x y; by_cases hjz : j = 0
  · subst hjz; rw [hZ0 r, hZ0' r]
  · have hj1 : 1 ≤ j := Nat.one_le_iff_ne_zero.mpr hjz
    have h1 := congrArg (((A₀ r)ᵀ * B r ⟨0, h0 r⟩) * ·)
      ((solveAltFormBlocks_diag_pos hα B C A₀ Alow Z r hj1 hj).symm.trans
        (hblk_eq ▸ solveAltFormBlocks_diag_pos hα B C A₀ Alow Z' r hj1 hj))
    have hL (M : Matrix (Fin (μ r)) (Fin (μ r)) ℂ) :
        ((A₀ r)ᵀ * B r ⟨0, h0 r⟩) * (A₀ r * (C r ⟨0, h0 r⟩)⁻¹ * M) = M := by
      rw [← Matrix.mul_assoc ((A₀ r)ᵀ * B r ⟨0, h0 r⟩) (A₀ r * _) M,
        (pseudoOrth_det_and_inv (hdetC r (h0 r)) (hA₀ r)).2.1, Matrix.one_mul]
    rw [hL, hL] at h1; have hxy := congr_fun (congr_fun h1 x) y
    simp only [Matrix.add_apply] at hxy; exact add_right_cancel hxy

/-- Nonsingularity and pseudo-orthogonality of `A_0^{rr}` and solvability for valid `(A₀, Alow)`. -/
theorem condition_I_diagZero (hα : StrictAnti α) {B C : AltFormFamily α μ}
    (hB : AltFormCoeffs α μ B) (hC : AltFormCoeffs α μ C) :
    (∀ A : BlockSeqFamily μ,
      altFlipMatrix α μ * (blockToeplitzSeq α μ A)ᵀ * altFlipMatrix α μ *
          altFormMatrix B * blockToeplitzSeq α μ A = altFormMatrix C →
        ∀ r, IsUnit (A r r 0).det ∧
          (A r r 0)ᵀ * B r ⟨0, ((altFormCoeffs_def α μ B).mp hB).1 r⟩ * A r r 0 =
            C r ⟨0, ((altFormCoeffs_def α μ C).mp hC).1 r⟩) ∧
    (∀ (A₀ : DiagBlockFamily μ) (Alow : LowerBlockFamily α μ),
      (∀ r, (A₀ r)ᵀ * B r ⟨0, ((altFormCoeffs_def α μ B).mp hB).1 r⟩ * A₀ r =
        C r ⟨0, ((altFormCoeffs_def α μ C).mp hC).1 r⟩) →
        altFlipMatrix α μ * (solveAltFormMatrix α B C A₀ Alow 0)ᵀ * altFlipMatrix α μ *
          altFormMatrix B * solveAltFormMatrix α B C A₀ Alow 0 = altFormMatrix C) :=
  ⟨fun A hsol r ↦ by
    obtain ⟨ha, _, _⟩ := (altFormEq_iff_blockRowEqs hα hB hC A).mp hsol
    exact ⟨(pseudoOrth_det_and_inv (((altFormCoeffs_def α μ C).mp hC).2.1 r _) (ha r)).1, ha r⟩,
   fun A₀ Alow hA₀ ↦ (solveAltFormMatrix_solves hα hB hC A₀ Alow 0 hA₀ fun _ _ _ ↦ by simp).2⟩

/-- `altEqD α B A r r j` depends only on lower blocks and diagonal blocks `r' ≤ r, j' < j`. -/
theorem condition_II_diagRemainder_congr (hα : StrictAnti α) {B C : AltFormFamily α μ}
    (hB : AltFormCoeffs α μ B) (hC : AltFormCoeffs α μ C) {A₁ A₂ : BlockSeqFamily μ}
    (hz₁ : ∀ u v idx, min (α u) (α v) ≤ idx → A₁ u v idx = 0)
    (hz₂ : ∀ u v idx, min (α u) (α v) ≤ idx → A₂ u v idx = 0)
    (hsol₁ : altFlipMatrix α μ * (blockToeplitzSeq α μ A₁)ᵀ * altFlipMatrix α μ *
      altFormMatrix B * blockToeplitzSeq α μ A₁ = altFormMatrix C)
    (hsol₂ : altFlipMatrix α μ * (blockToeplitzSeq α μ A₂)ᵀ * altFlipMatrix α μ *
      altFormMatrix B * blockToeplitzSeq α μ A₂ = altFormMatrix C)
    (r : Fin N) (j : ℕ) (hlow : ∀ u v idx, v < u → A₁ u v idx = A₂ u v idx)
    (hdiag : ∀ r' j', r' ≤ r → j' < j → A₁ r' r' j' = A₂ r' r' j') :
    altEqD α B A₁ r r j = altEqD α B A₂ r r j := by
  set h0 := ((altFormCoeffs_def α μ B).mp hB).1; have hdetC := ((altFormCoeffs_def α μ C).mp hC).2.1
  have hoff {A : BlockSeqFamily μ}
      (hsol : altFlipMatrix α μ * (blockToeplitzSeq α μ A)ᵀ * altFlipMatrix α μ *
        altFormMatrix B * blockToeplitzSeq α μ A = altFormMatrix C)
      {u v : Fin N} (hlt : u < v) {idx : ℕ} (hidx : idx < α v) :
      A u v idx = -(A u u 0 * (C u ⟨0, h0 u⟩)⁻¹ * altEqD α B A u v idx) := by
    obtain ⟨ha, _, hb2⟩ := (altFormEq_iff_blockRowEqs hα hB hC A).mp hsol
    rw [← Matrix.mul_neg, ← hb2 u v hlt idx hidx, ← Matrix.mul_assoc (A u u 0 * _) ((A u u 0)ᵀ * _),
      (pseudoOrth_det_and_inv (hdetC u (h0 u)) (ha u)).2.2, Matrix.one_mul]
  have hsub : ∀ st u v idx, cellStage α u v idx = st →
      (v < u ∨ (u ≤ v ∧ v ≤ r ∧ idx < j)) → A₁ u v idx = A₂ u v idx := by
    intro st; induction st using Nat.strong_induction_on with
    | ind st ih =>
      intro u v idx hst hcond; rcases hcond with hvu | ⟨huv, hvr, hidx⟩
      · exact hlow u v idx hvu
      · rcases eq_or_lt_of_le huv with rfl | hlt
        · exact hdiag u idx hvr hidx
        · by_cases hge : α v ≤ idx
          · have := hα hlt; rw [hz₁ u v idx (by omega), hz₂ u v idx (by omega)]
          · have hidx_v : idx < α v := lt_of_not_ge hge
            have hst_eq : cellStage α u v idx = idx * (N + 1) + ((v : ℕ) - (u : ℕ)) + 1 := by
              rw [cellStage, ite_eq_right_iff.mpr]; have := hα hlt; rintro (h1 | ⟨h1, _⟩ | h1) <;>
                omega
            have hst_pos : 0 < cellStage α u v idx := by omega
            rw [hoff hsol₁ hlt hidx_v, hoff hsol₂ hlt hidx_v,
              hdiag u 0 (hlt.le.trans hvr) (by omega)]
            congr 2; refine altEqD_congr_pred hα B hlt.le fun u' v' idx' hc ↦ ?_
            rcases hc with hvu' | ⟨huv', hvs', hidx' | ⟨rfl, hdiff⟩⟩
            · exact hlow u' v' idx' hvu'
            · exact ih _ (hst ▸ cellStage_lt_of_idx_lt α u' v' u v hidx' hst_pos)
                u' v' idx' rfl (Or.inr ⟨huv', hvs'.trans hvr, lt_trans hidx' hidx⟩)
            · refine ih _ ?_ u' v' idx' rfl (Or.inr ⟨huv', hvs'.trans hvr, hidx⟩)
              rw [← hst, hst_eq]; dsimp only [cellStage]; split_ifs <;> omega
  refine altEqD_congr_pred hα B le_rfl fun u v idx hc ↦ hsub _ u v idx rfl ?_
  rcases hc with hvu | ⟨huv, hvr, hidx | ⟨_, hdiff⟩⟩ <;>
    [exact Or.inl hvu; exact Or.inr ⟨huv, hvr, hidx⟩; omega]

/-- Upper blocks (`r < s`) of solutions in `𝕋^{α,μ}` are determined by blocks `s ≤ r`. -/
theorem condition_III_upperBlocks_unique (hα : StrictAnti α) {B C : AltFormFamily α μ}
    (hB : AltFormCoeffs α μ B) (hC : AltFormCoeffs α μ C) {A₁ A₂ : BlockSeqFamily μ}
    (hz₁ : ∀ u v idx, min (α u) (α v) ≤ idx → A₁ u v idx = 0)
    (hz₂ : ∀ u v idx, min (α u) (α v) ≤ idx → A₂ u v idx = 0)
    (hsol₁ : altFlipMatrix α μ * (blockToeplitzSeq α μ A₁)ᵀ * altFlipMatrix α μ *
      altFormMatrix B * blockToeplitzSeq α μ A₁ = altFormMatrix C)
    (hsol₂ : altFlipMatrix α μ * (blockToeplitzSeq α μ A₂)ᵀ * altFlipMatrix α μ *
      altFormMatrix B * blockToeplitzSeq α μ A₂ = altFormMatrix C)
    (hle : ∀ r s idx, s ≤ r → A₁ r s idx = A₂ r s idx) : A₁ = A₂ := by
  rw [eq_solveAltFormBlocks_of_sol hα hB hC hz₁ hsol₁,
    eq_solveAltFormBlocks_of_sol hα hB hC hz₂ hsol₂]
  have h0 : (fun r ↦ A₁ r r 0) = fun r ↦ A₂ r r 0 := funext fun r ↦ hle r r 0 le_rfl
  have hlow : (fun r s (_ : s < r) (j : Fin (α r)) ↦ A₁ r s (j : ℕ)) =
      fun r s (_ : s < r) (j : Fin (α r)) ↦ A₂ r s (j : ℕ) := by
    ext r s hsr j x y; rw [hle r s (j : ℕ) hsr.le]
  have hZ : extractAltFormZ B A₁ = extractAltFormZ B A₂ := by
    ext r j x y; simp only [extractAltFormZ, hle r r 0 le_rfl, hle r r (j : ℕ) le_rfl]
  rw [h0, hlow, hZ]

/-! ### 2. Infinitesimal tangent submodule and complex dimension formula -/

private abbrev ParityIdx (q m : ℕ) : Type :=
  { p : Fin m × Fin m // p.1 < p.2 } ⊕ { _i : Fin m // Even q }

private lemma card_parityIdx_rat (q m : ℕ) :
    (Fintype.card (ParityIdx q m) : ℚ) = (1 / 2 : ℚ) * (m : ℚ) ^ 2 +
      (if Even q then (1 / 2 : ℚ) * (m : ℚ) else -(1 / 2 : ℚ) * (m : ℚ)) := by
  let e : ({ p : Fin m × Fin m // p.1 < p.2 } ⊕ { p : Fin m × Fin m // p.1 < p.2 }) ⊕ Fin m ≃
      Fin m × Fin m :=
    { toFun := fun | Sum.inl (Sum.inl p) => p.1 | Sum.inl (Sum.inr p) => (p.1.2, p.1.1)
                   | Sum.inr i => (i, i)
      invFun := fun q ↦ if h1 : q.1 < q.2 then Sum.inl (Sum.inl ⟨q, h1⟩)
        else if h2 : q.2 < q.1 then Sum.inl (Sum.inr ⟨(q.2, q.1), h2⟩) else Sum.inr q.1
      left_inv := by rintro ((⟨⟨i, j⟩, h⟩ | ⟨⟨i, j⟩, h⟩) | i) <;>
        [simp [h]; simp [not_lt_of_gt h, h]; simp]
      right_inv := by rintro ⟨i, j⟩; dsimp only; split_ifs with h1 h2 <;>
        [rfl; rfl; (ext <;> [rfl; exact le_antisymm (le_of_not_gt h2) (le_of_not_gt h1)])] }
  have hc := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hc
  have hstrict : (2 : ℚ) * (Fintype.card { p : Fin m × Fin m // p.1 < p.2 } : ℚ) + (m : ℚ) =
      (m : ℚ) * (m : ℚ) := by exact_mod_cast (by linarith : 2 * Fintype.card _ + m = m * m)
  rw [Fintype.card_sum, Nat.cast_add]; by_cases hq : Even q
  · rw [Fintype.card_congr (Equiv.subtypeUnivEquiv fun _ : Fin m ↦ hq), Fintype.card_fin]
    simp only [hq, ↓reduceIte]; linarith
  · rw [@Fintype.card_eq_zero { _i : Fin m // Even q } _ ⟨fun x ↦ hq x.2⟩]
    simp only [Nat.cast_zero, add_zero, hq, ↓reduceIte]; linarith

private def parityMatrixOf (q m : ℕ) (f : ParityIdx q m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun x y ↦ if h1 : x < y then f (Sum.inl ⟨(x, y), h1⟩)
    else if h2 : y < x then ((-1 : ℂ) ^ q) * f (Sum.inl ⟨(y, x), h2⟩)
    else if hq : Even q then f (Sum.inr ⟨x, hq⟩) else 0

private lemma parityMatrixOf_transpose (q m : ℕ) (f : ParityIdx q m → ℂ) :
    (parityMatrixOf q m f)ᵀ = ((-1 : ℂ) ^ q) • parityMatrixOf q m f := by
  ext x y; simp only [Matrix.transpose_apply, parityMatrixOf, Matrix.of_apply, Matrix.smul_apply,
    smul_eq_mul]; by_cases h1 : y < x
  · simp only [h1, not_lt_of_gt h1, ↓reduceDIte, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  · by_cases h2 : x < y
    · simp only [h1, h2, ↓reduceDIte]
    · have hxy : x = y := le_antisymm (le_of_not_gt h1) (le_of_not_gt h2); subst hxy
      simp only [lt_irrefl, ↓reduceDIte]; split_ifs with hq
      · have hp : (-1 : ℂ) ^ q = 1 := by obtain ⟨k, rfl⟩ := hq; rw [← two_mul, pow_mul]; norm_num
        rw [hp, one_mul]
      · simp

private lemma eq_parityMatrixOf {q m : ℕ} {W : Matrix (Fin m) (Fin m) ℂ} {f : ParityIdx q m → ℂ}
    (hWT : Wᵀ = ((-1 : ℂ) ^ q) • W) (hlt : ∀ x y (h : x < y), W x y = f (Sum.inl ⟨(x, y), h⟩))
    (hdiag : ∀ x (hq : Even q), W x x = f (Sum.inr ⟨x, hq⟩)) : W = parityMatrixOf q m f := by
  ext x y; simp only [parityMatrixOf, Matrix.of_apply]; by_cases h1 : x < y
  · simp only [h1, ↓reduceDIte]; exact hlt x y h1
  · by_cases h2 : y < x
    · simp only [h1, h2, ↓reduceDIte]; have hT := congr_fun (congr_fun hWT y) x
      simpa only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, hlt y x h2] using hT
    · have hxy : x = y := le_antisymm (le_of_not_gt h2) (le_of_not_gt h1); subst hxy
      simp only [lt_irrefl, ↓reduceDIte]; split_ifs with hq
      · exact hdiag x hq
      · obtain ⟨k, hk⟩ := Nat.not_even_iff_odd.mp hq; have hT := congr_fun (congr_fun hWT x) x
        simp only [Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul, hk, pow_add,
          pow_mul] at hT; norm_num at hT; linear_combination (1 / 2 : ℂ) * hT

private abbrev TangentIdx (α μ : Fin N → ℕ) : Type :=
  (Σ r : Fin N, Σ j : Fin (α r), ParityIdx (α r + (j : ℕ)) (μ r)) ⊕
    (Σ r : Fin N, Σ s : { s : Fin N // s < r }, Fin (α r) × Fin (μ r) × Fin (μ s.1))

private noncomputable def coeffToTangentIdx (B : AltFormFamily α μ) :
    ToeplitzCoeffSpace α μ →ₗ[ℂ] (TangentIdx α μ → ℂ) where
  toFun A
    | Sum.inl ⟨r, j, p⟩ =>
      let U := B r ⟨0, Nat.zero_lt_of_lt j.2⟩ * A r r ⟨(j : ℕ), by simp⟩
      let W := (1 / 2 : ℂ) • (U + ((-1 : ℂ) ^ (α r + (j : ℕ))) • Uᵀ)
      match p with | Sum.inl ⟨(x, y), _⟩ => W x y | Sum.inr ⟨x, _⟩ => W x x
    | Sum.inr ⟨r, ⟨s, _⟩, (j, x, y)⟩ =>
      if h : (j : ℕ) < min (α r) (α s) then A r s ⟨(j : ℕ), h⟩ x y else 0
  map_add' A₁ A₂ := by
    ext (⟨r, j, ⟨⟨x, y⟩, _⟩ | ⟨x, _⟩⟩ | ⟨r, ⟨s, _⟩, ⟨j, x, y⟩⟩) <;>
      simp only [Pi.add_apply, Matrix.mul_add, Matrix.transpose_add, smul_add, Matrix.add_apply] <;>
      [ring; ring; (split_ifs <;> simp)]
  map_smul' c A := by
    ext (⟨r, j, ⟨⟨x, y⟩, _⟩ | ⟨x, _⟩⟩ | ⟨r, ⟨s, _⟩, ⟨j, x, y⟩⟩) <;>
      simp only [Pi.smul_apply, RingHom.id_apply, Matrix.mul_smul, Matrix.transpose_smul,
        Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] <;> [ring; ring; (split_ifs <;> simp)]

private noncomputable def tangentStep (B : AltFormFamily α μ) (g : TangentIdx α μ → ℂ)
    (prev : ToeplitzCoeffSpace α μ) : ToeplitzCoeffSpace α μ := fun r s ⟨j, hj⟩ ↦
  if hsr : s < r then Matrix.of fun x y ↦
    g (Sum.inr ⟨r, ⟨s, hsr⟩, (⟨j, lt_of_lt_of_le hj (min_le_left _ _)⟩, x, y)⟩)
  else if hrs : r = s then
    have hjr : j < α r := lt_of_lt_of_le hj (min_le_left _ _)
    ((B r ⟨0, by omega⟩)⁻¹ * (parityMatrixOf (α r + j) (μ r)
        (fun p ↦ g (Sum.inl ⟨r, ⟨j, hjr⟩, p⟩)) -
      (1 / 2 : ℂ) • ((∑ l ∈ Finset.range j,
          ((-1 : ℂ) ^ l) • ((altCoeffAt (prev r r) l)ᵀ * altCoeffAt (B r) (j - l))) +
        (∑ i ∈ Finset.range j, altCoeffAt (B r) (j - i) * altCoeffAt (prev r r) i)))).submatrix id
      (finCongr (congrArg μ hrs.symm))
  else -(B r ⟨0, lt_of_le_of_lt (Nat.zero_le j) (lt_of_lt_of_le hj (min_le_left _ _))⟩)⁻¹ *
    ((∑ l ∈ Finset.range (j + 1),
        ((-1 : ℂ) ^ l) • ((altCoeffAt (prev s r) l)ᵀ * altCoeffAt (B s) (j - l))) +
      (∑ i ∈ Finset.range j, altCoeffAt (B r) (j - i) * altCoeffAt (prev r s) i))

private lemma tangent_diag_cell_iff {B : AltFormFamily α μ} (hB : AltFormCoeffs α μ B)
    (A : ToeplitzCoeffSpace α μ) (r : Fin N) {j : ℕ} (hj : j < α r)
    (f : ParityIdx (α r + j) (μ r) → ℂ) :
    (((∑ l ∈ Finset.range (j + 1),
           ((-1 : ℂ) ^ l) • ((altCoeffAt (A r r) l)ᵀ * altCoeffAt (B r) (j - l))) +
         (∑ i ∈ Finset.range (j + 1), altCoeffAt (B r) (j - i) * altCoeffAt (A r r) i) = 0) ∧
       ∀ p, coeffToTangentIdx B A (Sum.inl ⟨r, ⟨j, hj⟩, p⟩) = f p) ↔
    A r r ⟨j, lt_min hj hj⟩ = (B r ⟨0, Nat.zero_lt_of_lt hj⟩)⁻¹ *
      (parityMatrixOf (α r + j) (μ r) f -
        (1 / 2 : ℂ) • ((∑ l ∈ Finset.range j,
            ((-1 : ℂ) ^ l) • ((altCoeffAt (A r r) l)ᵀ * altCoeffAt (B r) (j - l))) +
          (∑ i ∈ Finset.range j, altCoeffAt (B r) (j - i) * altCoeffAt (A r r) i))) := by
  have h0r : 0 < α r := Nat.zero_lt_of_lt hj; have hj_min : j < min (α r) (α r) := lt_min hj hj
  have hdet := ((altFormCoeffs_def α μ B).mp hB).2.1 r h0r
  have hB0T : (B r ⟨0, h0r⟩)ᵀ = ((-1 : ℂ) ^ (α r - 1)) • B r ⟨0, h0r⟩ := by
    simpa using ((altFormCoeffs_def α μ B).mp hB).2.2 r ⟨0, h0r⟩
  set U := B r ⟨0, h0r⟩ * A r r ⟨j, hj_min⟩; set ε := (-1 : ℂ) ^ (α r + j)
  set L := (∑ l ∈ Finset.range j, ((-1 : ℂ) ^ l) •
      ((altCoeffAt (A r r) l)ᵀ * altCoeffAt (B r) (j - l))) +
    (∑ i ∈ Finset.range j, altCoeffAt (B r) (j - i) * altCoeffAt (A r r) i)
  have hε : ε * ε = 1 := by dsimp only [ε]; rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hRT : (-L)ᵀ = (-ε) • (-L) := by
    rw [Matrix.transpose_neg, diagLowerSum_transpose hB r _ hj, smul_neg, neg_smul, neg_neg,
      pow_succ]; simp only [ε, neg_smul, mul_neg, mul_one, neg_neg]; rfl
  have hUT : ((-1 : ℂ) ^ j) • ((A r r ⟨j, hj_min⟩)ᵀ * B r ⟨0, h0r⟩) = -(ε • Uᵀ) := by
    simpa [U, ε] using diag_conj_term (A₀ := 1) hB0T h0r
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.sub_self, altCoeffAt_of_lt _ hj_min,
    altCoeffAt_of_lt _ h0r, hUT, show (∑ l ∈ Finset.range j, _) + -(ε • Uᵀ) +
      ((∑ i ∈ Finset.range j, _) + U) = (U - ε • Uᵀ) + L by dsimp only [L]; abel,
    add_eq_zero_iff_eq_neg]
  constructor
  · rintro ⟨hUL, hp⟩; obtain ⟨hWT, hU_eq⟩ := (skew_symm_decomp_iff hε hRT).mp ⟨hUL, rfl⟩
    rw [eq_parityMatrixOf hWT (fun x y h ↦ hp (Sum.inl ⟨(x, y), h⟩))
      (fun x hq ↦ hp (Sum.inr ⟨x, hq⟩)), smul_neg, neg_add_eq_sub] at hU_eq
    rw [← hU_eq]; dsimp only [U]; rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet,
      Matrix.one_mul]
  · intro hA; have hU_eq : U = (1 / 2 : ℂ) • (-L) + parityMatrixOf (α r + j) (μ r) f := by
      dsimp only [U]; rw [hA, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul,
        smul_neg, sub_eq_neg_add]
    obtain ⟨hUL, hW_eq⟩ := (skew_symm_decomp_iff hε hRT).mpr ⟨parityMatrixOf_transpose _ _ f, hU_eq⟩
    refine ⟨hUL, fun p ↦ ?_⟩
    dsimp only [coeffToTangentIdx, LinearMap.coe_mk, AddHom.coe_mk, U, ε] at hW_eq ⊢
    rw [← hW_eq]; rcases p with ⟨⟨x, y⟩, h⟩ | ⟨x, hq⟩ <;> simp [parityMatrixOf, *]

private noncomputable def tangentSubmoduleEquiv (hα : StrictAnti α) {B : AltFormFamily α μ}
    (hB : AltFormCoeffs α μ B) : altFormTangentSubmodule α μ B ≃ₗ[ℂ] (TangentIdx α μ → ℂ) := by
  set S : Submodule ℂ (ToeplitzCoeffSpace α μ) :=
    (altFormTangentSubmodule α μ B).comap (toeplitzLinearMap α μ)
  have heRange : S ≃ₗ[ℂ] altFormTangentSubmodule α μ B :=
    LinearEquiv.ofBijective ((toeplitzLinearMap α μ).restrict fun A (hA : A ∈ S) ↦ hA)
      ⟨fun ⟨A₁, _⟩ ⟨A₂, _⟩ h ↦ Subtype.ext <| by
          have hv := congrArg Subtype.val h
          simp only [LinearMap.restrict_apply, toeplitzLinearMap_apply] at hv; ext r s j x y
          exact congr_fun (congr_fun (congr_fun
            (rectUpperToeplitz_injective (blockMatrixFin_ext hv r s)) j) x) y,
        fun ⟨Y, hY⟩ ↦ by
          obtain ⟨A, hYA⟩ := (isBlockUpperToeplitz_def α μ Y).mp
            ((mem_altFormTangentSubmodule_iff α μ B Y).mp hY).1
          rw [← toeplitzLinearMap_apply] at hYA; subst hYA; exact ⟨⟨A, hY⟩, rfl⟩⟩
  obtain ⟨h0, hdetB, _⟩ := (altFormCoeffs_def α μ B).mp hB
  have hiff (A : ToeplitzCoeffSpace α μ) (g : TangentIdx α μ → ℂ) :
      (A ∈ S ∧ coeffToTangentIdx B A = g) ↔ tangentStep B g A = A := by
    rw [Submodule.mem_comap, tangentCoeff_iff_blockEqs hα hB A]; constructor
    · rintro ⟨heqs, rfl⟩; ext r s ⟨j, hj⟩ x y; dsimp only [tangentStep]; by_cases hsr : s < r
      · simp [coeffToTangentIdx, hsr, lt_of_lt_of_le hj (min_le_right _ _)]
      · simp only [hsr, ↓reduceDIte]; by_cases hrs : r = s
        · subst hrs; simp only [↓reduceDIte, finCongr_refl, Matrix.submatrix_apply, id_eq,
            Equiv.refl_apply]; have hjr : j < α r := by simpa using hj
          exact congr_fun (congr_fun
            ((tangent_diag_cell_iff hB A r hjr _).mp ⟨heqs r r le_rfl j hjr, fun _ ↦ rfl⟩).symm x) y
        · simp only [hrs, ↓reduceDIte]
          have hrs_lt : r < s := lt_of_le_of_ne (le_of_not_gt hsr) hrs
          have h0r := h0 r; have heq := heqs r s hrs_lt.le j (lt_of_lt_of_le hj (min_le_right _ _))
          rw [Finset.sum_range_succ (f := fun i ↦ altCoeffAt (B r) _ * _), Nat.sub_self,
            altCoeffAt_of_lt _ h0r, altCoeffAt_of_lt _ hj, ← add_assoc] at heq
          have hfin := congrArg ((B r ⟨0, h0r⟩)⁻¹ * ·) (eq_neg_of_add_eq_zero_right heq)
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (hdetB r h0r), Matrix.one_mul,
            Matrix.mul_neg, ← Matrix.neg_mul] at hfin; exact congr_fun (congr_fun hfin.symm x) y
    · intro hfix; refine ⟨fun r s hrs j hj ↦ ?_, ?_⟩
      · have h0r := h0 r
        have hj_min : j < min (α r) (α s) := lt_min (lt_of_lt_of_le hj (hα.antitone hrs)) hj
        have hcell := (congr_fun (congr_fun (congr_fun hfix r) s) ⟨j, hj_min⟩).symm
        dsimp only [tangentStep] at hcell; simp only [not_lt_of_ge hrs, ↓reduceDIte] at hcell
        rcases eq_or_lt_of_le hrs with rfl | hlt
        · simp only [↓reduceDIte, finCongr_refl] at hcell
          exact ((tangent_diag_cell_iff hB A r hj _).mpr hcell).1
        · simp only [ne_of_lt hlt, ↓reduceDIte] at hcell
          rw [Finset.sum_range_succ (f := fun i ↦ altCoeffAt (B r) _ * _), Nat.sub_self,
            altCoeffAt_of_lt _ h0r, altCoeffAt_of_lt _ hj_min, hcell, Matrix.neg_mul,
            Matrix.mul_neg, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (hdetB r h0r),
            Matrix.one_mul]; abel
      · ext (⟨r, ⟨j, hj⟩, p⟩ | ⟨r, ⟨s, hsr⟩, ⟨⟨j, hj⟩, x, y⟩⟩)
        · have hcell := (congr_fun (congr_fun (congr_fun hfix r) r) ⟨j, lt_min hj hj⟩).symm
          dsimp only [tangentStep] at hcell
          simp only [lt_irrefl r, ↓reduceDIte, finCongr_refl] at hcell
          exact ((tangent_diag_cell_iff hB A r hj _).mpr hcell).2 p
        · have hj_min : j < min (α r) (α s) := lt_min hj (lt_trans hj (hα hsr))
          have hcell := congr_fun (congr_fun (congr_fun (congr_fun (congr_fun hfix r) s)
            ⟨j, hj_min⟩) x) y
          dsimp only [tangentStep] at hcell; simp only [hsr, ↓reduceDIte, Matrix.of_apply] at hcell
          simp [coeffToTangentIdx, lt_trans hj (hα hsr), ← hcell]
  set Bnd := ∑ u : Fin N, α u
  have hfix_pt (g : TangentIdx α μ → ℂ) :
      tangentStep B g ((tangentStep B g)^[Bnd + 1] 0) = (tangentStep B g)^[Bnd + 1] 0 ∧
      ∀ A, tangentStep B g A = A → A = (tangentStep B g)^[Bnd + 1] 0 := by
    refine stage_fixedPt_unique (tangentStep B g)
      (fun r s j ↦ if s < r then 0 else (j : ℕ) + 1) Bnd (fun r s ⟨j, hj⟩ ↦ by
        have := lt_of_lt_of_le hj (min_le_left _ _)
        have := Finset.single_le_sum (fun u _ ↦ Nat.zero_le (α u)) (Finset.mem_univ r)
        split_ifs <;> omega) (fun r s ⟨j, hj⟩ x y hag ↦ ?_) 0
    have hag_idx (u v : Fin N) (idx : ℕ) (hc : v < u ∨ idx < j) (hnsr : ¬ s < r) :
        altCoeffAt (x u v) idx = altCoeffAt (y u v) idx := by
      by_cases hlt : idx < min (α u) (α v)
      · rw [altCoeffAt_of_lt _ hlt, altCoeffAt_of_lt _ hlt]
        exact hag u v ⟨idx, hlt⟩
          (by dsimp only; rcases hc with h | h <;> [simp [h, hnsr]; split_ifs <;> omega])
      · rw [altCoeffAt_of_ge _ (le_of_not_gt hlt), altCoeffAt_of_ge _ (le_of_not_gt hlt)]
    dsimp only [tangentStep]; by_cases hsr : s < r
    · simp [hsr]
    · simp only [hsr, ↓reduceDIte]; by_cases hrs : r = s
      · subst hrs; simp only [↓reduceDIte]; congr 4
        exact congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun l hl ↦ by
            rw [hag_idx r r l (Or.inr (Finset.mem_range.mp hl)) hsr])
          (Finset.sum_congr rfl fun i hi ↦ by
            rw [hag_idx r r i (Or.inr (Finset.mem_range.mp hi)) hsr])
      · simp only [hrs, ↓reduceDIte]; congr 1
        have hrs_lt : r < s := lt_of_le_of_ne (le_of_not_gt hsr) hrs
        exact congrArg₂ (· + ·)
          (Finset.sum_congr rfl fun l _ ↦ by rw [hag_idx s r l (Or.inl hrs_lt) hsr])
          (Finset.sum_congr rfl fun i hi ↦ by
            rw [hag_idx r s i (Or.inr (Finset.mem_range.mp hi)) hsr])
  refine heRange.symm.trans (LinearEquiv.ofBijective ((coeffToTangentIdx B).domRestrict S) ⟨?_, ?_⟩)
  · rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩ hg
    exact Subtype.ext (((hfix_pt _).2 A₁ ((hiff A₁ _).mp ⟨hA₁, rfl⟩)).trans
      ((hfix_pt _).2 A₂ ((hiff A₂ _).mp ⟨hA₂, hg.symm⟩)).symm)
  · intro g; obtain ⟨hS, hg⟩ := (hiff _ g).mpr (hfix_pt g).1; exact ⟨⟨_, hS⟩, hg⟩

private lemma sum_paritySign_range (a : ℕ) :
    ∀ n : ℕ, (∑ k ∈ Finset.range n, if Even (a + k) then (1 : ℚ) else -1) =
      if Odd n then (if Even a then 1 else -1) else 0
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, sum_paritySign_range a n]
    have hpar : Even (a + (n + 1)) ↔ ¬ Even (a + n) := by
      rw [show a + (n + 1) = (a + n) + 1 by omega, Nat.even_add_one]
    have hodd : Odd (n + 2) ↔ Odd n :=
      ⟨fun ⟨k, hk⟩ ↦ ⟨k - 1, by omega⟩, fun ⟨k, hk⟩ ↦ ⟨k + 1, by omega⟩⟩
    by_cases he : Even (a + n) <;> simp [hpar, he, hodd]

/-- Complex dimension formula for `altFormTangentSubmodule α μ B` (`StrictAnti α`). -/
theorem finrank_altFormTangentSubmodule (hα : StrictAnti α) {B : AltFormFamily α μ}
    (hB : AltFormCoeffs α μ B) :
    (Module.finrank ℂ (altFormTangentSubmodule α μ B) : ℚ) =
      (∑ r : Fin N, ((1 / 2 : ℚ) * (μ r : ℚ) ^ 2 * (α r : ℚ) +
        ∑ s ∈ Finset.univ.filter (· < r), (α r : ℚ) * (μ r : ℚ) * (μ s : ℚ))) -
      ∑ r ∈ Finset.univ.filter (fun r ↦ Odd (α r)), (1 / 2 : ℚ) * (μ r : ℚ) := by
  rw [(tangentSubmoduleEquiv hα hB).finrank_eq, Module.finrank_pi, Fintype.card_sum]
  simp only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_add, Nat.cast_sum, Nat.cast_mul]
  have hdiag (r : Fin N) :
      (∑ j : Fin (α r), (Fintype.card (ParityIdx (α r + (j : ℕ)) (μ r)) : ℚ)) =
        (1 / 2 : ℚ) * (μ r : ℚ) ^ 2 * (α r : ℚ) -
          if Odd (α r) then (1 / 2 : ℚ) * (μ r : ℚ) else 0 := by
    simp_rw [card_parityIdx_rat, Fin.sum_univ_eq_sum_range (fun k ↦
      (1 / 2 : ℚ) * (μ r : ℚ) ^ 2 + if Even (α r + k) then (1 / 2 : ℚ) * (μ r : ℚ)
        else -(1 / 2 : ℚ) * (μ r : ℚ)), Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul]
    rw [show (∑ k ∈ Finset.range (α r), if Even (α r + k) then (1 / 2 : ℚ) * (μ r : ℚ)
          else -(1 / 2 : ℚ) * (μ r : ℚ)) = ((1 / 2 : ℚ) * (μ r : ℚ)) *
          ∑ k ∈ Finset.range (α r), if Even (α r + k) then (1 : ℚ) else -1 by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ ?_; split_ifs <;> ring,
      sum_paritySign_range (α r) (α r)]
    by_cases ho : Odd (α r)
    · have hne : ¬ Even (α r) := Nat.not_even_iff_odd.mpr ho; simp [ho, hne]; ring
    · simp [ho]; ring
  have hlow (r : Fin N) : (∑ s : { s : Fin N // s < r }, (α r : ℚ) * ((μ r : ℚ) * (μ s.1 : ℚ))) =
      ∑ s ∈ Finset.univ.filter (· < r), (α r : ℚ) * (μ r : ℚ) * (μ s : ℚ) := by
    rw [← Finset.sum_subtype (Finset.univ.filter (· < r))
      (fun s ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ s)))
      (fun s ↦ (α r : ℚ) * ((μ r : ℚ) * (μ s : ℚ)))]
    exact Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  simp_rw [hdiag, hlow, Finset.sum_sub_distrib, ← Finset.sum_filter, Finset.sum_add_distrib]; ring

/-! ### 3. Worked example for `N = 2, α = (3, 2)` -/

/-- Form-coefficient family `ℬ = (J ⊕ -J ⊕ J) ⊕ (I ⊕ -I)` on `α = (3, 2), μ = (m₁, m₂)`. -/
def example32FormCoeffs (m₁ m₂ : ℕ) (J : Matrix (Fin m₁) (Fin m₁) ℂ) :
    AltFormFamily ![3, 2] ![m₁, m₂]
  | ⟨0, _⟩ => ![J, 0, 0] | ⟨1, _⟩ => ![1, 0] | ⟨_ + 2, h⟩ => absurd h (by omega)

private def example32Seq {m₁ m₂ : ℕ}
    (A₁ B₁ C₁ : Matrix (Fin m₁) (Fin m₁) ℂ) (M N_blk : Matrix (Fin m₁) (Fin m₂) ℂ)
    (P Q : Matrix (Fin m₂) (Fin m₁) ℂ) (A₂ B₂ : Matrix (Fin m₂) (Fin m₂) ℂ) :
    BlockSeqFamily ![m₁, m₂]
  | ⟨0, _⟩, ⟨0, _⟩, 0 => A₁ | ⟨0, _⟩, ⟨0, _⟩, 1 => B₁ | ⟨0, _⟩, ⟨0, _⟩, 2 => C₁
  | ⟨0, _⟩, ⟨1, _⟩, 0 => M  | ⟨0, _⟩, ⟨1, _⟩, 1 => N_blk
  | ⟨1, _⟩, ⟨0, _⟩, 0 => P  | ⟨1, _⟩, ⟨0, _⟩, 1 => Q
  | ⟨1, _⟩, ⟨1, _⟩, 0 => A₂ | ⟨1, _⟩, ⟨1, _⟩, 1 => B₂ | _, _, _ => 0

/-- Conformally partitioned `5 × 5`-block Toeplitz matrix `𝒳` on `α = (3, 2), μ = (m₁, m₂)`. -/
def example32Matrix {m₁ m₂ : ℕ}
    (A₁ B₁ C₁ : Matrix (Fin m₁) (Fin m₁) ℂ) (M N_blk : Matrix (Fin m₁) (Fin m₂) ℂ)
    (P Q : Matrix (Fin m₂) (Fin m₁) ℂ) (A₂ B₂ : Matrix (Fin m₂) (Fin m₂) ℂ) :
    Matrix (Fin (sumDims fun r ↦ (![3, 2] r) * (![m₁, m₂] r)))
      (Fin (sumDims fun r ↦ (![3, 2] r) * (![m₁, m₂] r))) ℂ :=
  blockToeplitzSeq ![3, 2] ![m₁, m₂] (example32Seq A₁ B₁ C₁ M N_blk P Q A₂ B₂)

private lemma altUpperToeplitz_neg {α m : ℕ} (A : Fin α → Matrix (Fin m) (Fin m) ℂ) :
    altUpperToeplitz (-A) = -altUpperToeplitz A := by
  ext u v; obtain ⟨⟨j, x⟩, rfl⟩ := (mulFinEquiv α m).surjective u
  obtain ⟨⟨k, y⟩, rfl⟩ := (mulFinEquiv α m).surjective v
  simp only [Matrix.neg_apply, altUpperToeplitz_block_apply, Pi.neg_apply]; split_ifs <;> simp

private lemma example32_altFormMatrix_transpose {m₁ m₂ : ℕ} {J : Matrix (Fin m₁) (Fin m₁) ℂ}
    (hJ : Jᵀ = -J) : (altFormMatrix (example32FormCoeffs m₁ m₂ J))ᵀ =
      -(altFlipMatrix ![3, 2] ![m₁, m₂] * altFormMatrix (example32FormCoeffs m₁ m₂ J) *
        altFlipMatrix ![3, 2] ![m₁, m₂]) := by
  have hflip : altFlipMatrix ![3, 2] ![m₁, m₂] *
      (altFormMatrix (example32FormCoeffs m₁ m₂ J))ᵀ * altFlipMatrix ![3, 2] ![m₁, m₂] =
      -altFormMatrix (example32FormCoeffs m₁ m₂ J) := by
    rw [altFlipMatrix_def, altFormMatrix_def, blockDiagFin_transpose, blockDiagFin_mul,
      blockDiagFin_mul, show (fun r : Fin 2 ↦ blockAntiDiagId (![3, 2] r) (![m₁, m₂] r) *
        (altUpperToeplitz (example32FormCoeffs m₁ m₂ J r))ᵀ *
        blockAntiDiagId (![3, 2] r) (![m₁, m₂] r)) =
        fun r ↦ -altUpperToeplitz (example32FormCoeffs m₁ m₂ J r) from funext fun r ↦ by
      rw [blockAntiDiagId_mul_altUpperToeplitz_transpose_mul, ← altUpperToeplitz_neg]
      congr 1; funext j; rw [Pi.neg_apply]; fin_cases r <;> fin_cases j
      · change ((-1 : ℂ) ^ 2) • Jᵀ = -J; simp [hJ]
      · change ((-1 : ℂ) ^ 1) • (0 : Matrix (Fin m₁) (Fin m₁) ℂ)ᵀ = -0; simp
      · change ((-1 : ℂ) ^ 0) • (0 : Matrix (Fin m₁) (Fin m₁) ℂ)ᵀ = -0; simp
      · change ((-1 : ℂ) ^ 1) • (1 : Matrix (Fin m₂) (Fin m₂) ℂ)ᵀ = -1; simp
      · change ((-1 : ℂ) ^ 0) • (0 : Matrix (Fin m₂) (Fin m₂) ℂ)ᵀ = -0; simp]
    ext i j; obtain ⟨⟨r, a⟩, rfl⟩ := (blockFinEquiv _).surjective i
    obtain ⟨⟨s, b⟩, rfl⟩ := (blockFinEquiv _).surjective j
    simp only [Matrix.neg_apply, blockDiagFin_apply]; split_ifs <;> simp
  nth_rw 2 [← neg_eq_iff_eq_neg.mpr hflip]
  rw [Matrix.mul_neg, Matrix.neg_mul, neg_neg, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    altFlipMatrix_mul_self, Matrix.one_mul, Matrix.mul_assoc, altFlipMatrix_mul_self,
    Matrix.mul_one]

/-- Complete parameterization of `example32Matrix` solving `ℱ 𝒳ᵀ ℱ ℬ 𝒳 = ℬ` (`Jᵀ = -J`). -/
theorem example_3_2_iff {m₁ m₂ : ℕ} {J : Matrix (Fin m₁) (Fin m₁) ℂ}
    (hJ : Jᵀ = -J) (hdetJ : IsUnit J.det)
    (A₁ B₁ C₁ : Matrix (Fin m₁) (Fin m₁) ℂ) (M N_blk : Matrix (Fin m₁) (Fin m₂) ℂ)
    (P Q : Matrix (Fin m₂) (Fin m₁) ℂ) (A₂ B₂ : Matrix (Fin m₂) (Fin m₂) ℂ) :
    altFlipMatrix ![3, 2] ![m₁, m₂] * (example32Matrix A₁ B₁ C₁ M N_blk P Q A₂ B₂)ᵀ *
        altFlipMatrix ![3, 2] ![m₁, m₂] * altFormMatrix (example32FormCoeffs m₁ m₂ J) *
        example32Matrix A₁ B₁ C₁ M N_blk P Q A₂ B₂ =
      altFormMatrix (example32FormCoeffs m₁ m₂ J) ↔
      A₁ᵀ * J * A₁ = J ∧ A₂ᵀ * A₂ = 1 ∧ M = -(A₁ * J⁻¹ * Pᵀ * A₂) ∧
      (∃ Z₁ : Matrix (Fin m₁) (Fin m₁) ℂ,
        Z₁ᵀ = -Z₁ ∧ B₁ = -(1 / 2 : ℂ) • (A₁ * J⁻¹ * Pᵀ * P) + A₁ * J⁻¹ * Z₁) ∧
      (∃ Z₂ : Matrix (Fin m₂) (Fin m₂) ℂ,
        Z₂ᵀ = Z₂ ∧ B₂ = (1 / 2 : ℂ) • (A₂ * Mᵀ * J * M) + A₂ * Z₂) ∧
      N_blk = A₁ * J⁻¹ * (B₁ᵀ * J * M - Pᵀ * B₂ + Qᵀ * A₂) ∧
      (∃ Z₃ : Matrix (Fin m₁) (Fin m₁) ℂ, Z₃ᵀ = Z₃ ∧
        C₁ = (1 / 2 : ℂ) • (A₁ * J⁻¹ * (B₁ᵀ * J * B₁ - Pᵀ * Q + Qᵀ * P)) + A₁ * J⁻¹ * Z₃) := by
  have hα : StrictAnti (![3, 2] : Fin 2 → ℕ) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  set B := example32FormCoeffs m₁ m₂ J; set A := example32Seq A₁ B₁ C₁ M N_blk P Q A₂ B₂
  set X := example32Matrix A₁ B₁ C₁ M N_blk P Q A₂ B₂
  obtain ⟨Qblk, hQ_eq, hQ_upper⟩ := quadForm_upperBlock_eq hα B A
  change altFlipMatrix ![3, 2] ![m₁, m₂] * Xᵀ * altFlipMatrix ![3, 2] ![m₁, m₂] *
    altFormMatrix B * X = blockMatrixFin Qblk at hQ_eq
  set Bblk : ∀ r s : Fin 2, Matrix (Fin ((![3, 2] r) * (![m₁, m₂] r)))
      (Fin ((![3, 2] s) * (![m₁, m₂] s))) ℂ := fun r s ↦
    if hrs : r = s then (altUpperToeplitz (B r)).submatrix id
      (finCongr (congrArg (fun u ↦ (![3, 2] u) * (![m₁, m₂] u)) hrs.symm)) else 0
  have hdiff : altFlipMatrix ![3, 2] ![m₁, m₂] * Xᵀ * altFlipMatrix ![3, 2] ![m₁, m₂] *
      altFormMatrix B * X - altFormMatrix B = blockMatrixFin fun r s ↦ Qblk r s - Bblk r s := by
    rw [hQ_eq, altFormMatrix_eq_blockMatrixFin B]; ext i j
    obtain ⟨⟨r, a⟩, rfl⟩ := (blockFinEquiv _).surjective i
    obtain ⟨⟨s, b⟩, rfl⟩ := (blockFinEquiv _).surjective j; simp [Bblk]
  have hskew : (blockMatrixFin fun r s ↦ Qblk r s - Bblk r s)ᵀ = (-1 : ℂ) •
      (altFlipMatrix ![3, 2] ![m₁, m₂] *
        (blockMatrixFin fun r s ↦ Qblk r s - Bblk r s) * altFlipMatrix ![3, 2] ![m₁, m₂]) := by
    have hF (M : Matrix (Fin (sumDims fun r ↦ (![3, 2] r) * (![m₁, m₂] r)))
        (Fin (sumDims fun r ↦ (![3, 2] r) * (![m₁, m₂] r))) ℂ) :
        altFlipMatrix ![3, 2] ![m₁, m₂] * (altFlipMatrix ![3, 2] ![m₁, m₂] * M) = M := by
      rw [← Matrix.mul_assoc, altFlipMatrix_mul_self, Matrix.one_mul]
    have hBT' : (altFormMatrix B)ᵀ =
        -(altFlipMatrix ![3, 2] ![m₁, m₂] * altFormMatrix B * altFlipMatrix ![3, 2] ![m₁, m₂]) :=
      example32_altFormMatrix_transpose hJ
    rw [neg_smul, one_smul, ← hdiff, Matrix.transpose_sub, Matrix.mul_sub, Matrix.sub_mul, neg_sub]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, altFlipMatrix_transpose, hBT',
      Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc, hF]; abel
  have hrow_iff : (∀ r s : Fin 2, r ≤ s → Qblk r s = Bblk r s) ↔
      altEqRowSum ![3, 2] B A 0 0 0 = J ∧ altEqRowSum ![3, 2] B A 0 0 1 = 0 ∧
      altEqRowSum ![3, 2] B A 0 0 2 = 0 ∧ altEqRowSum ![3, 2] B A 0 1 0 = 0 ∧
      altEqRowSum ![3, 2] B A 0 1 1 = 0 ∧
      (altEqRowSum ![3, 2] B A 1 1 0 : Matrix (Fin m₂) (Fin m₂) ℂ) = 1 ∧
      (altEqRowSum ![3, 2] B A 1 1 1 : Matrix (Fin m₂) (Fin m₂) ℂ) = 0 := by
    have hB00 : Bblk 0 0 = altRectUpperToeplitz 3 3 m₁ m₁ ![J, 0, 0] :=
      (altRectUpperToeplitz_self (B 0)).symm
    have hB01 : Bblk 0 1 = altRectUpperToeplitz 3 2 m₁ m₂ 0 :=
      (altRectUpperToeplitz_zero 3 2 m₁ m₂).symm
    have hB11 : Bblk 1 1 = altRectUpperToeplitz 2 2 m₂ m₂ ![1, 0] :=
      (altRectUpperToeplitz_self (B 1)).symm
    refine ⟨fun h ↦ ?_, fun ⟨r000, r001, r002, r010, r011, r110, r111⟩ r s hrs ↦ ?_⟩
    · have e00 : (fun j : Fin 3 ↦ altEqRowSum ![3, 2] B A 0 0 j) = ![J, 0, 0] :=
        altRectUpperToeplitz_injective
          ((hQ_upper 0 0 le_rfl).symm.trans ((h 0 0 le_rfl).trans hB00))
      have e01 : (fun j : Fin 2 ↦ altEqRowSum ![3, 2] B A 0 1 j) = 0 :=
        altRectUpperToeplitz_injective
          ((hQ_upper 0 1 (by decide)).symm.trans ((h 0 1 (by decide)).trans hB01))
      have e11 : (fun j : Fin 2 ↦ (altEqRowSum ![3, 2] B A 1 1 j : Matrix (Fin m₂) (Fin m₂) ℂ)) =
          ![1, 0] := altRectUpperToeplitz_injective
        ((hQ_upper 1 1 le_rfl).symm.trans ((h 1 1 le_rfl).trans hB11))
      exact ⟨congr_fun e00 0, congr_fun e00 1, congr_fun e00 2,
        congr_fun e01 0, congr_fun e01 1, congr_fun e11 0, congr_fun e11 1⟩
    · rw [hQ_upper r s hrs]; fin_cases r <;> fin_cases s <;>
        dsimp only [Fin.zero_eta, Fin.mk_one] at hrs ⊢
      · rw [hB00]; congr 1; funext j; fin_cases j <;> assumption
      · rw [hB01]; congr 1; funext j; fin_cases j <;> assumption
      · exact absurd hrs (by decide)
      · rw [hB11]; congr 1; funext j; fin_cases j <;> assumption
  rw [← sub_eq_zero (b := altFormMatrix B), hdiff,
    eq_zero_iff_upperBlocks_of_altFlip_transpose_smul _ hskew]
  simp only [sub_eq_zero (b := Bblk _ _)]; rw [hrow_iff]
  have p0 (k r s : Fin 2) : altEqPsi B A k r s ((0 : ℕ) : ℤ) =
      (A k r 0)ᵀ * altCoeffAt (B k) 0 * A k s 0 := by rw [altEqPsi_natCast]; simp
  have p1 (k r s : Fin 2) : altEqPsi B A k r s ((1 : ℕ) : ℤ) =
      (A k r 0)ᵀ * altCoeffAt (B k) 1 * A k s 0 + (A k r 0)ᵀ * altCoeffAt (B k) 0 * A k s 1 -
        (A k r 1)ᵀ * altCoeffAt (B k) 0 * A k s 0 := by
    rw [altEqPsi_natCast, Finset.sum_range_succ, Finset.sum_range_one]
    simp [Finset.sum_range_succ, sub_eq_add_neg]
  have p2 (k r s : Fin 2) : altEqPsi B A k r s ((2 : ℕ) : ℤ) =
      (A k r 0)ᵀ * altCoeffAt (B k) 2 * A k s 0 + (A k r 0)ᵀ * altCoeffAt (B k) 1 * A k s 1 +
        (A k r 0)ᵀ * altCoeffAt (B k) 0 * A k s 2 -
        ((A k r 1)ᵀ * altCoeffAt (B k) 1 * A k s 0 + (A k r 1)ᵀ * altCoeffAt (B k) 0 * A k s 1) +
        (A k r 2)ᵀ * altCoeffAt (B k) 0 * A k s 0 := by
    rw [altEqPsi_natCast, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp [Finset.sum_range_succ, sub_eq_add_neg]
  simp only [altEqRowSum_def, Finset.sum_filter, Fin.sum_univ_two, Fin.isValue,
    show (![3, 2] : Fin 2 → ℕ) 0 = 3 from rfl, show (![3, 2] : Fin 2 → ℕ) 1 = 2 from rfl,
    lt_self_iff_false, le_refl, Fin.zero_lt_one, not_lt_of_gt Fin.zero_lt_one,
    show ¬ ((1 : Fin 2) ≤ 0) by decide, and_self, and_false, false_and, ↓reduceIte,
    show ((0 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) + ((2 : ℕ) : ℤ) = -1 by decide,
    show ((1 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) + ((2 : ℕ) : ℤ) = ((0 : ℕ) : ℤ) by decide,
    show ((2 : ℕ) : ℤ) - ((3 : ℕ) : ℤ) + ((2 : ℕ) : ℤ) = ((1 : ℕ) : ℤ) by decide,
    show (-1 : ℤ) < 0 by decide, altEqPsi_of_neg, p0, p1, p2]
  rw [altCoeffAt_of_lt (B 0) (by decide : 0 < 3),
    (show altCoeffAt (B 0) 1 = 0 from (altCoeffAt_of_lt (B 0) (by decide)).trans rfl),
    (show altCoeffAt (B 0) 2 = 0 from (altCoeffAt_of_lt (B 0) (by decide)).trans rfl),
    (show altCoeffAt (B 1) 0 = 1 from (altCoeffAt_of_lt (B 1) (by decide)).trans rfl),
    (show altCoeffAt (B 1) 1 = 0 from (altCoeffAt_of_lt (B 1) (by decide)).trans rfl)]
  simp only [show 3 - 2 = 1 from rfl, pow_one, neg_smul, one_smul, smul_zero,
    Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add]
  change (A₁ᵀ * J * A₁ = J ∧ A₁ᵀ * J * B₁ - B₁ᵀ * J * A₁ + Pᵀ * P = 0 ∧
    (A₁ᵀ * J * C₁ - B₁ᵀ * J * B₁ + C₁ᵀ * J * A₁) + (Pᵀ * Q - Qᵀ * P) = 0 ∧
    A₁ᵀ * J * M + Pᵀ * A₂ = 0 ∧ (A₁ᵀ * J * N_blk - B₁ᵀ * J * M) + (Pᵀ * B₂ - Qᵀ * A₂) = 0 ∧
    A₂ᵀ * A₂ = 1 ∧ (A₂ᵀ * B₂ - B₂ᵀ * A₂) + -(Mᵀ * J * M) = 0) ↔ _
  simp only [← add_sub_assoc, ← sub_eq_add_neg]
  have hmul_cancel {n k : ℕ} {L R_inv : Matrix (Fin n) (Fin n) ℂ} (hLR : L * R_inv = 1)
      (hRL : R_inv * L = 1) (Y₁ Y₂ : Matrix (Fin n) (Fin k) ℂ) : L * Y₁ = Y₂ ↔ Y₁ = R_inv * Y₂ :=
    ⟨fun h ↦ by rw [← h, ← Matrix.mul_assoc, hRL, Matrix.one_mul],
     fun h ↦ by rw [h, ← Matrix.mul_assoc, hLR, Matrix.one_mul]⟩
  have hskew_T (Y : Matrix (Fin m₁) (Fin m₁) ℂ) : (A₁ᵀ * J * Y)ᵀ = -(Yᵀ * J * A₁) := by
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hJ, Matrix.transpose_transpose,
      Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc]
  have hstep (hA1 : A₁ᵀ * J * A₁ = J) (hA2 : A₂ᵀ * A₂ = 1) :
      (A₁ᵀ * J * M + Pᵀ * A₂ = 0 ↔ M = -(A₁ * J⁻¹ * Pᵀ * A₂)) ∧
      (A₁ᵀ * J * B₁ - B₁ᵀ * J * A₁ + Pᵀ * P = 0 ↔ ∃ Z₁ : Matrix (Fin m₁) (Fin m₁) ℂ,
        Z₁ᵀ = -Z₁ ∧ B₁ = -((1 / 2 : ℂ) • (A₁ * J⁻¹ * Pᵀ * P)) + A₁ * J⁻¹ * Z₁) ∧
      (A₂ᵀ * B₂ - B₂ᵀ * A₂ - Mᵀ * J * M = 0 ↔ ∃ Z₂ : Matrix (Fin m₂) (Fin m₂) ℂ,
        Z₂ᵀ = Z₂ ∧ B₂ = (1 / 2 : ℂ) • (A₂ * Mᵀ * J * M) + A₂ * Z₂) ∧
      (A₁ᵀ * J * N_blk - B₁ᵀ * J * M + Pᵀ * B₂ - Qᵀ * A₂ = 0 ↔
        N_blk = A₁ * J⁻¹ * (B₁ᵀ * J * M - Pᵀ * B₂ + Qᵀ * A₂)) ∧
      (A₁ᵀ * J * C₁ - B₁ᵀ * J * B₁ + C₁ᵀ * J * A₁ + Pᵀ * Q - Qᵀ * P = 0 ↔
        ∃ Z₃ : Matrix (Fin m₁) (Fin m₁) ℂ, Z₃ᵀ = Z₃ ∧
          C₁ = (1 / 2 : ℂ) • (A₁ * J⁻¹ * (B₁ᵀ * J * B₁ - Pᵀ * Q + Qᵀ * P)) + A₁ * J⁻¹ * Z₃) := by
    obtain ⟨_, h1L, h1R⟩ := pseudoOrth_det_and_inv hdetJ hA1
    obtain ⟨_, h2L, h2R⟩ := pseudoOrth_det_and_inv
      (by simp : IsUnit (1 : Matrix (Fin m₂) (Fin m₂) ℂ).det)
      (by simpa using hA2 : A₂ᵀ * 1 * A₂ = 1)
    simp only [inv_one, Matrix.mul_one] at h2L h2R; refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [add_eq_zero_iff_eq_neg, hmul_cancel h1L h1R, Matrix.mul_neg]; simp only [Matrix.mul_assoc]
    · rw [show A₁ᵀ * J * B₁ - B₁ᵀ * J * A₁ + Pᵀ * P =
          (A₁ᵀ * J * B₁ - (-1 : ℂ) • (A₁ᵀ * J * B₁)ᵀ) - -(Pᵀ * P) by
            rw [hskew_T B₁, neg_smul, one_smul]; abel, sub_eq_zero,
          skew_symm_param_iff (by norm_num) (by simp [Matrix.transpose_mul])]
      refine exists_congr fun Z₁ ↦ and_congr (by simp) ?_
      rw [hmul_cancel h1L h1R, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_neg, smul_neg]
      simp only [Matrix.mul_assoc]
    · rw [show A₂ᵀ * B₂ - B₂ᵀ * A₂ - Mᵀ * J * M =
          (A₂ᵀ * B₂ - (1 : ℂ) • (A₂ᵀ * B₂)ᵀ) - Mᵀ * J * M by
            simp only [one_smul, Matrix.transpose_mul, Matrix.transpose_transpose],
          sub_eq_zero, skew_symm_param_iff (by norm_num)
            (by simp [Matrix.transpose_mul, hJ, Matrix.mul_assoc])]
      refine exists_congr fun Z₂ ↦ and_congr (by simp) ?_
      rw [hmul_cancel h2L h2R, Matrix.mul_add, Matrix.mul_smul]; simp only [Matrix.mul_assoc]
    · rw [show A₁ᵀ * J * N_blk - B₁ᵀ * J * M + Pᵀ * B₂ - Qᵀ * A₂ =
          A₁ᵀ * J * N_blk - (B₁ᵀ * J * M - Pᵀ * B₂ + Qᵀ * A₂) by abel, sub_eq_zero,
          hmul_cancel h1L h1R]
    · rw [show A₁ᵀ * J * C₁ - B₁ᵀ * J * B₁ + C₁ᵀ * J * A₁ + Pᵀ * Q - Qᵀ * P =
          (A₁ᵀ * J * C₁ - (1 : ℂ) • (A₁ᵀ * J * C₁)ᵀ) - (B₁ᵀ * J * B₁ - Pᵀ * Q + Qᵀ * P) by
            rw [hskew_T C₁, one_smul]; abel, sub_eq_zero,
          skew_symm_param_iff (by norm_num)
            (by simp [Matrix.transpose_mul, hJ, Matrix.mul_assoc]; abel)]
      refine exists_congr fun Z₃ ↦ and_congr (by simp) ?_
      rw [hmul_cancel h1L h1R, Matrix.mul_add, Matrix.mul_smul]
  exact ⟨fun ⟨hA1, eB1, eC1, eM, eN, hA2, eB2⟩ ↦
      let ⟨iM, iB1, iB2, iN, iC1⟩ := hstep hA1 hA2
      ⟨hA1, hA2, iM.mp eM, iB1.mp eB1, iB2.mp eB2, iN.mp eN, iC1.mp eC1⟩,
    fun ⟨hA1, hA2, eM, eB1, eB2, eN, eC1⟩ ↦
      let ⟨iM, iB1, iB2, iN, iC1⟩ := hstep hA1 hA2
      ⟨hA1, iB1.mpr eB1, iC1.mpr eC1, iM.mpr eM, iN.mpr eN, hA2, iB2.mpr eB2⟩⟩

end Papers.arxiv_2512_14871
