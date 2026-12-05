/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiawang Nie, Xindong Tang, Jinling Zhou,
   "Robust Completion for Rank-1 Tensors with Noises", arXiv:2504.00398,
   https://arxiv.org/abs/2504.00398, DOI: https://doi.org/10.1007/s10915-026-03306-8. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_00398.Retrieval
public import PaperLib.Optimization.Conic.SeparableExtraction

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Biquadratic Moment–SOS Relaxation, Separable Exactness, and Algorithm 4.3

Formalizes Section 4 of Nie–Tang–Zhou, *Robust Completion for Rank-1 Tensors with Noises*
(`arXiv:2504.00398`):
1. Coefficient representation `biquadObjCoeff` and `EReal` primal infimum identity.
2. Proposition 2.1, constructive pivot extraction (`\eqref{eq:astarbstar}`),
   and the counterexample showing that the literal first-block-column formula fails when
   `B_{1 1} = 0`.
3. Proposition 4.1: strong conic duality and lower bound `d* = p* ≤ f*`.
4. Theorem 4.2: exact extraction of unit-sphere global minimizers
   when `G[y*]` is separable or rank-1.
5. Non-separable spectral candidate extraction (`\eqref{eq:eig_decomp}`), best least-squares
   completion selection, and Algorithm 4.3 with exactness in Steps 2–3.

## Main declarations

- `biquadPolyEval_biquadObjCoeff_biquadMomentVec`, `biquadOptVal_cast_eq_sInf`.
- `exists_unit_factors_of_biquadGram_rank_eq_one`, `extractRankOnePivot`,
  `extractRankOnePivot_spec`, `counterexample_first_block_column_extraction_fails`.
- `biquadMomentOptVal_le_biquadOptVal`, `biquad_relaxation_duality_and_bound`,
  `isBiquadMinimizer_of_biquadFormEval_le_biquadMomentOptVal`.
- `forall_isBiquadMinimizer_of_isBiquadSeparable_decomp`,
  `forall_isBiquadMinimizer_of_isBiquadSeparable`,
  `extractRankOnePivot_isBiquadMinimizer_of_rank_eq_one`.
- `spectralSliceLeft`, `spectralSliceRight`, `spectralCandidatePair`,
  `spectralCandidatePair_mem_unitSphereProd`, `retrieveCandidateTriple`,
  `selectBestCompletion`, `selectBestCompletion_le`, `algMoment`,
  `algMoment_exact_of_rank_one_or_separable`, `algMomentSolve`,
  `algMomentSolve_exact_of_rank_one_or_separable`.

## Source correspondence

Anchored to `main.tex`.

## Formalization Notes

**Erratum (`\eqref{eq:astarbstar}`, line 1508)**: `main.tex` defines
`\tilde{a} = ((B_{11})_{j^* j^*}, \ldots, (B_{n_1 1})_{j^* j^*})` using block column `1`
(0-indexed column `0`) rather than block column `i*`. Whenever `B_{11} = 0` (`i* > 1`), block
column `1` vanishes identically (`counterexample_first_block_column_extraction_fails`);
`extractRankOnePivot` uses block column `i*` via `Matrix.extractRankOneLeft`.
-/

public section

open scoped InnerProductSpace Matrix Kronecker

namespace Papers.arxiv_2504_00398

/-! ### 1. Biquadratic Objective Coefficient Representation -/

section BiquadCoeffInf
variable {n₁ n₂ n₃ : ℕ}

/-- Pairing `biquadObjCoeff Ω 𝒜` against a rank-1 moment vector `biquadMomentVec a b` equals
`biquadObj Ω 𝒜 a b` (`main.tex` line 1392). -/
theorem biquadPolyEval_biquadObjCoeff_biquadMomentVec
    (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) (𝒜 : CubicTensor n₁ n₂ n₃)
    (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂)) :
    Matrix.biquadPolyEval (biquadObjCoeff Ω 𝒜) (Matrix.biquadMomentVec a b) =
      biquadObj Ω 𝒜 a b :=
  biquadFormEval_biquadObjCoeff Ω 𝒜 a b

/-- `Matrix.biquadFormEval (biquadObjCoeff Ω 𝒜) a b` is always nonnegative. -/
theorem biquadFormEval_biquadObjCoeff_nonneg
    (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) (𝒜 : CubicTensor n₁ n₂ n₃)
    (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂)) :
    0 ≤ Matrix.biquadFormEval (biquadObjCoeff Ω 𝒜) a b := by
  rw [biquadFormEval_biquadObjCoeff]
  exact biquadObj_nonneg Ω 𝒜 a b

/-- `EReal` infimum identity equating `(biquadOptVal Ω 𝒜 : EReal)` with the infimum of
`Matrix.biquadFormEval (biquadObjCoeff Ω 𝒜)` over `unitSphereProd n₁ n₂`. -/
theorem biquadOptVal_cast_eq_sInf
    (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) (𝒜 : CubicTensor n₁ n₂ n₃)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    (biquadOptVal Ω 𝒜 : EReal) =
      sInf ((fun x : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ↦
        (Matrix.biquadFormEval (biquadObjCoeff Ω 𝒜) x.1 x.2 : EReal)) ''
          unitSphereProd n₁ n₂) := by
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨x, hx, rfl⟩
    dsimp only
    rw [biquadFormEval_biquadObjCoeff]
    exact EReal.coe_le_coe_iff.mpr (biquadOptVal_le hx)
  · obtain ⟨aStar, bStar, hmin⟩ := exists_isBiquadMinimizer Ω 𝒜 hn₁ hn₂
    obtain ⟨hmem, hval⟩ := isBiquadMinimizer_iff_biquadOptVal_eq.mp hmin
    rw [← hval, ← biquadFormEval_biquadObjCoeff Ω 𝒜 aStar bStar]
    exact sInf_le ⟨(aStar, bStar), hmem, rfl⟩

end BiquadCoeffInf

/-! ### 2. Proposition 2.1, Constructive Pivot Extraction, and Erratum 2 -/

section RankOneExtraction

/-- **Proposition 2.1 (`\label{prop:rank1}`, `main.tex` lines 581–588)**: If
`y : BiquadTriIdx n₁ n₂ → ℝ` satisfies `G[y] ⪰ 0`, `rank G[y] = 1`, and `trace G[y] = 1`, then
there exist unit vectors `a ∈ ℝ^{n₁}` and `b ∈ ℝ^{n₂}` with `G[y] = (a aᵀ) ⊗ (b bᵀ)`. -/
theorem exists_unit_factors_of_biquadGram_rank_eq_one {n₁ n₂ : ℕ}
    {y : Matrix.BiquadTriIdx n₁ n₂ → ℝ}
    (hpsd : (Matrix.biquadGramLM n₁ n₂ y).toMatrix.PosSemidef)
    (hrank : (Matrix.biquadGramLM n₁ n₂ y).toMatrix.rank = 1)
    (htr : (Matrix.biquadGramLM n₁ n₂ y).toMatrix.trace = 1) :
    ∃ (a : EuclideanSpace ℝ (Fin n₁)) (b : EuclideanSpace ℝ (Fin n₂)),
      ‖a‖ = 1 ∧ ‖b‖ = 1 ∧
      Matrix.biquadGramLM n₁ n₂ y =
        Matrix.SymmFrobenius.outerSelf (Matrix.kronOuterVec a b) ∧
      (Matrix.biquadGramLM n₁ n₂ y).toMatrix =
        (Matrix.SymmFrobenius.outerSelf a).toMatrix ⊗ₖ
          (Matrix.SymmFrobenius.outerSelf b).toMatrix :=
  Matrix.exists_unit_kronOuterVec_of_biquadGramLM_rank_eq_one hpsd hrank htr

/-- Constructive rank-1 factor extraction `(a*, b*)` from a nonzero diagonal pivot `(i*, j*)`
of `G[y]` (corrected `\eqref{eq:astarbstar}` using block column `i*`). Returns `(0, 0)` when
`trace G[y] ≠ 1`. -/
@[expose] noncomputable def extractRankOnePivot {n₁ n₂ : ℕ}
    (y : Matrix.BiquadTriIdx n₁ n₂ → ℝ) :
    EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) := by
  classical
  exact if htr : (Matrix.biquadGramLM n₁ n₂ y).toMatrix.trace = 1 then
    let h := Matrix.exists_nonzero_diag_block_of_biquadGramLM_trace_eq_one htr
    let iStar := Classical.choose h
    let jStar := Classical.choose (Classical.choose_spec h)
    (Matrix.extractRankOneLeft (Matrix.biquadGramLM n₁ n₂ y) iStar jStar,
     Matrix.extractRankOneRight (Matrix.biquadGramLM n₁ n₂ y) iStar jStar)
  else (0, 0)

/-- Definitional formula for `extractRankOnePivot` when `trace G[y] = 1`. -/
theorem extractRankOnePivot_eq_of_trace_eq_one {n₁ n₂ : ℕ}
    {y : Matrix.BiquadTriIdx n₁ n₂ → ℝ}
    (htr : (Matrix.biquadGramLM n₁ n₂ y).toMatrix.trace = 1) :
    let h := Matrix.exists_nonzero_diag_block_of_biquadGramLM_trace_eq_one htr
    let iStar := Classical.choose h
    let jStar := Classical.choose (Classical.choose_spec h)
    extractRankOnePivot y =
      (Matrix.extractRankOneLeft (Matrix.biquadGramLM n₁ n₂ y) iStar jStar,
       Matrix.extractRankOneRight (Matrix.biquadGramLM n₁ n₂ y) iStar jStar) := by
  classical
  simp [extractRankOnePivot, htr]

/-- Correctness of `extractRankOnePivot`: whenever `G[y] ⪰ 0`, `rank G[y] = 1`, and
`trace G[y] = 1`, `extractRankOnePivot y` produces unit vectors `(a*, b*)` satisfying
`G[y] = (a* a*ᵀ) ⊗ (b* b*ᵀ)`. -/
theorem extractRankOnePivot_spec {n₁ n₂ : ℕ}
    {y : Matrix.BiquadTriIdx n₁ n₂ → ℝ}
    (hpsd : (Matrix.biquadGramLM n₁ n₂ y).toMatrix.PosSemidef)
    (hrank : (Matrix.biquadGramLM n₁ n₂ y).toMatrix.rank = 1)
    (htr : (Matrix.biquadGramLM n₁ n₂ y).toMatrix.trace = 1) :
    let aStar := (extractRankOnePivot y).1
    let bStar := (extractRankOnePivot y).2
    ‖aStar‖ = 1 ∧ ‖bStar‖ = 1 ∧
      Matrix.biquadGramLM n₁ n₂ y =
        Matrix.SymmFrobenius.outerSelf (Matrix.kronOuterVec aStar bStar) ∧
      (Matrix.biquadGramLM n₁ n₂ y).toMatrix =
        (Matrix.SymmFrobenius.outerSelf aStar).toMatrix ⊗ₖ
          (Matrix.SymmFrobenius.outerSelf bStar).toMatrix := by
  let h := Matrix.exists_nonzero_diag_block_of_biquadGramLM_trace_eq_one htr
  let iStar := Classical.choose h
  let jStar := Classical.choose (Classical.choose_spec h)
  have hpivot :
      (Matrix.biquadGramLM n₁ n₂ y).toMatrix (iStar, jStar) (iStar, jStar) ≠ 0 :=
    Classical.choose_spec (Classical.choose_spec h)
  have heq := extractRankOnePivot_eq_of_trace_eq_one htr
  dsimp only at heq ⊢
  rw [heq]
  exact Matrix.extractRankOne_spec hpsd hrank htr hpivot

private lemma rank_outerSelf_eq_one {ι : Type*} [Fintype ι] {v : EuclideanSpace ℝ ι}
    (hv : v ≠ 0) : (Matrix.SymmFrobenius.outerSelf v).toMatrix.rank = 1 := by
  classical
  let M : Matrix ι ι ℝ := (Matrix.SymmFrobenius.outerSelf v).toMatrix
  have hmul : M =
      Matrix.of (fun r (_ : Fin 1) ↦ v.ofLp r) *
        Matrix.of (fun (_ : Fin 1) c ↦ v.ofLp c) := by
    ext p q
    simp [M, Matrix.mul_apply]
  have hle : M.rank ≤ 1 := by
    rw [hmul]
    exact (Matrix.rank_mul_le_left _ _).trans
      ((Matrix.rank_le_card_width _).trans_eq (Fintype.card_fin 1))
  have hne : M ≠ 0 := by
    intro h0
    apply hv
    rw [Matrix.SymmFrobenius.toMatrix_eq_zero_iff,
      Matrix.SymmFrobenius.outerSelf_eq_zero_iff] at h0
    exact h0
  have hpos : 0 < M.rank := by
    refine Nat.pos_of_ne_zero fun h0 ↦ hne ?_
    obtain ⟨L, R, hLR⟩ := Matrix.exists_eq_mul_fin_rank M
    ext r c
    rw [hLR, Matrix.mul_apply]
    exact Finset.sum_eq_zero fun k _ ↦
      absurd (Nat.lt_of_lt_of_eq k.isLt h0) (Nat.not_lt_zero _)
  change M.rank = 1
  omega

/-- **Erratum counterexample (`main.tex` line 1508, `\eqref{eq:astarbstar}`)**:
For `n₁ = n₂ = 2`, `a₀ = (0, 1)`, `b₀ = (1, 0)`, and `y = Matrix.biquadMomentVec a₀ b₀`,
`G[y]` satisfies `G[y] ⪰ 0`, `rank G[y] = 1`, `trace G[y] = 1`, and `(B_{1 1})_{0 0} = 1 ≠ 0`
(0-indexed pivot `(i* = 1, j* = 0)`), whereas block `B_{0 0} = 0` and block column `0`
`((B_{0 0})_{0 0}, (B_{1 0})_{0 0})` is identically `(0, 0)`, so normalizing `\tilde{a}` from
`main.tex` line 1508 produces `0` instead of a unit vector reconstructing `G[y]`. By contrast,
`Matrix.extractRankOneLeft` and `Matrix.extractRankOneRight` at `(i* = 1, j* = 0)` recover
`(a₀, b₀)`. -/
theorem counterexample_first_block_column_extraction_fails :
    let a₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
    let b₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
    let y : Matrix.BiquadTriIdx 2 2 → ℝ := Matrix.biquadMomentVec a₀ b₀
    let aTildePaper : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun i ↦ (Matrix.biquadGramLM 2 2 y).toMatrix (i, 0) (0, 0)
    let aStarPaper : EuclideanSpace ℝ (Fin 2) := ‖aTildePaper‖⁻¹ • aTildePaper
    let bStarPaper : EuclideanSpace ℝ (Fin 2) :=
      Matrix.extractRankOneRight (Matrix.biquadGramLM 2 2 y) 1 0
    (Matrix.biquadGramLM 2 2 y).toMatrix.PosSemidef ∧
      (Matrix.biquadGramLM 2 2 y).toMatrix.rank = 1 ∧
      (Matrix.biquadGramLM 2 2 y).toMatrix.trace = 1 ∧
      (Matrix.biquadGramLM 2 2 y).toMatrix (0, 0) (0, 0) = 0 ∧
      (Matrix.biquadGramLM 2 2 y).toMatrix (1, 0) (1, 0) ≠ 0 ∧
      aStarPaper = 0 ∧
      ‖aStarPaper‖ ≠ 1 ∧
      Matrix.SymmFrobenius.outerSelf (Matrix.kronOuterVec aStarPaper bStarPaper) ≠
        Matrix.biquadGramLM 2 2 y ∧
      Matrix.extractRankOneLeft (Matrix.biquadGramLM 2 2 y) 1 0 = a₀ ∧
      Matrix.extractRankOneRight (Matrix.biquadGramLM 2 2 y) 1 0 = b₀ := by
  intro a₀ b₀ y aTildePaper aStarPaper bStarPaper
  have ha₀ : ‖a₀‖ = 1 := by simp [a₀]
  have hb₀ : ‖b₀‖ = 1 := by simp [b₀]
  have hG : Matrix.biquadGramLM 2 2 y =
      Matrix.SymmFrobenius.outerSelf (Matrix.kronOuterVec a₀ b₀) :=
    Matrix.biquadGramLM_biquadMomentVec a₀ b₀
  have hpsd : (Matrix.biquadGramLM 2 2 y).toMatrix.PosSemidef := by
    rw [hG]; exact Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf _
  have htr : (Matrix.biquadGramLM 2 2 y).toMatrix.trace = 1 := by
    rw [hG, Matrix.SymmFrobenius.trace_toMatrix_outerSelf, Matrix.norm_kronOuterVec,
      ha₀, hb₀, one_mul, one_pow]
  have hv0 : Matrix.kronOuterVec a₀ b₀ ≠ 0 := fun h ↦ by
    have hnorm : ‖Matrix.kronOuterVec a₀ b₀‖ = 1 := by
      rw [Matrix.norm_kronOuterVec, ha₀, hb₀, mul_one]
    rw [h, norm_zero] at hnorm
    exact zero_ne_one hnorm
  have hrank : (Matrix.biquadGramLM 2 2 y).toMatrix.rank = 1 := by
    rw [hG]; exact rank_outerSelf_eq_one hv0
  have h00 : (Matrix.biquadGramLM 2 2 y).toMatrix (0, 0) (0, 0) = 0 := by
    rw [hG, Matrix.SymmFrobenius.toMatrix_outerSelf_apply, Matrix.kronOuterVec_apply]
    simp [a₀, b₀]
  have h10 : (Matrix.biquadGramLM 2 2 y).toMatrix (1, 0) (1, 0) = 1 := by
    rw [hG, Matrix.SymmFrobenius.toMatrix_outerSelf_apply, Matrix.kronOuterVec_apply]
    simp [a₀, b₀]
  have haTilde0 : aTildePaper = 0 := by
    ext i
    dsimp [aTildePaper]
    rw [hG, Matrix.SymmFrobenius.toMatrix_outerSelf_apply, Matrix.kronOuterVec_apply,
      Matrix.kronOuterVec_apply]
    fin_cases i <;> simp [a₀, b₀]
  have haStar0 : aStarPaper = 0 := by
    dsimp [aStarPaper]
    rw [haTilde0, norm_zero, inv_zero, zero_smul]
  have hneqG : Matrix.SymmFrobenius.outerSelf (Matrix.kronOuterVec aStarPaper bStarPaper) ≠
      Matrix.biquadGramLM 2 2 y := by
    intro heq
    have htr0 : (Matrix.biquadGramLM 2 2 y).toMatrix.trace = 0 := by
      rw [← heq, haStar0, Matrix.kronOuterVec_zero_left,
        Matrix.SymmFrobenius.trace_toMatrix_outerSelf, norm_zero, zero_pow two_ne_zero]
    exact zero_ne_one (htr0.symm.trans htr)
  have hleft : Matrix.extractRankOneLeft (Matrix.biquadGramLM 2 2 y) 1 0 = a₀ := by
    rw [Matrix.extractRankOneLeft_def]
    let aTilde : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun i ↦ (Matrix.biquadGramLM 2 2 y).toMatrix (i, 0) (1, 0)
    have haTilde : aTilde = a₀ := by
      ext i
      dsimp [aTilde]
      rw [hG, Matrix.SymmFrobenius.toMatrix_outerSelf_apply, Matrix.kronOuterVec_apply,
        Matrix.kronOuterVec_apply]
      fin_cases i <;> simp [a₀, b₀]
    change ‖aTilde‖⁻¹ • aTilde = a₀
    rw [haTilde, ha₀, inv_one, one_smul]
  have hright : Matrix.extractRankOneRight (Matrix.biquadGramLM 2 2 y) 1 0 = b₀ := by
    rw [Matrix.extractRankOneRight_def]
    let bTilde : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 fun k ↦ (Matrix.biquadGramLM 2 2 y).toMatrix (1, k) (1, 0)
    have hbTilde : bTilde = b₀ := by
      ext k
      dsimp [bTilde]
      rw [hG, Matrix.SymmFrobenius.toMatrix_outerSelf_apply, Matrix.kronOuterVec_apply,
        Matrix.kronOuterVec_apply]
      fin_cases k <;> simp [a₀, b₀]
    change ‖bTilde‖⁻¹ • bTilde = b₀
    rw [hbTilde, hb₀, inv_one, one_smul]
  refine ⟨hpsd, hrank, htr, h00, ?_, haStar0, ?_, hneqG, hleft, hright⟩
  · rw [h10]; exact one_ne_zero
  · rw [haStar0, norm_zero]; exact zero_ne_one

end RankOneExtraction

/-! ### 3. Proposition 4.1: Strong Conic Duality and Lower Bound `d* = p* ≤ f*` -/

section RelaxationDuality
variable {n₁ n₂ n₃ : ℕ}

/-- Lower bound `p* ≤ f*` of the biquadratic moment relaxation `\eqref{moment-for-ab}` relative
to the unit-sphere optimal value `f*` of `\eqref{pri-find-ab}`. -/
theorem biquadMomentOptVal_le_biquadOptVal
    (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) (𝒜 : CubicTensor n₁ n₂ n₃)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    Matrix.biquadMomentOptVal (biquadObjCoeff Ω 𝒜) ≤ (biquadOptVal Ω 𝒜 : EReal) := by
  obtain ⟨aStar, bStar, hmin⟩ := exists_isBiquadMinimizer Ω 𝒜 hn₁ hn₂
  obtain ⟨hmem, hval⟩ := isBiquadMinimizer_iff_biquadOptVal_eq.mp hmin
  obtain ⟨ha, hb⟩ := mem_unitSphereProd_iff.mp hmem
  calc Matrix.biquadMomentOptVal (biquadObjCoeff Ω 𝒜)
    _ ≤ (Matrix.biquadFormEval (biquadObjCoeff Ω 𝒜) aStar bStar : EReal) :=
          Matrix.biquadMomentOptVal_le_biquadFormEval ha hb
    _ = (biquadObj Ω 𝒜 aStar bStar : EReal) := by rw [biquadFormEval_biquadObjCoeff]
    _ = (biquadOptVal Ω 𝒜 : EReal) := by rw [hval]

/-- **Proposition 4.1 (`\label{prop:relx}`, `main.tex` lines 1437–1484)**: For positive dimensions
`0 < n₁` and `0 < n₂`, both the primal moment SDP `\eqref{moment-for-ab}` and dual SOS SDP
`\eqref{sos-for-ab}` attain their optimal values, there is zero duality gap `d* = p*`, and
`d* = p* ≤ f*`. -/
theorem biquad_relaxation_duality_and_bound
    (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) (𝒜 : CubicTensor n₁ n₂ n₃)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    let f := biquadObjCoeff Ω 𝒜
    ∃ (yStar : Matrix.BiquadTriIdx n₁ n₂ → ℝ) (γStar : ℝ),
      Matrix.IsBiquadMomentOptimal f yStar ∧
      Matrix.IsBiquadSosOptimal f γStar ∧
      Matrix.biquadSosOptVal f = (γStar : EReal) ∧
      Matrix.biquadMomentOptVal f = (Matrix.biquadPolyEval f yStar : EReal) ∧
      Matrix.biquadSosOptVal f = Matrix.biquadMomentOptVal f ∧
      Matrix.biquadMomentOptVal f ≤ (biquadOptVal Ω 𝒜 : EReal) := by
  intro f
  obtain ⟨yStar, γStar, hyOpt, hγOpt, hvalEq, hgap, hmomEq⟩ :=
    Matrix.exists_isBiquadMomentOptimal_and_isBiquadSosOptimal hn₁ hn₂ f
  refine ⟨yStar, γStar, hyOpt, hγOpt, ?_, hmomEq, hgap,
    biquadMomentOptVal_le_biquadOptVal Ω 𝒜 hn₁ hn₂⟩
  rw [hgap, hmomEq, hvalEq]

/-- Certificate of global optimality: any unit pair `(a, b)` achieving objective value at most
`p*` is a global minimizer of `\eqref{pri-find-ab}` and certifies tightness `p* = f*`. -/
theorem isBiquadMinimizer_of_biquadFormEval_le_biquadMomentOptVal
    {Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)} {𝒜 : CubicTensor n₁ n₂ n₃}
    {a : EuclideanSpace ℝ (Fin n₁)} {b : EuclideanSpace ℝ (Fin n₂)}
    (ha : ‖a‖ = 1) (hb : ‖b‖ = 1)
    (hle : (Matrix.biquadFormEval (biquadObjCoeff Ω 𝒜) a b : EReal) ≤
      Matrix.biquadMomentOptVal (biquadObjCoeff Ω 𝒜)) :
    IsBiquadMinimizer Ω 𝒜 a b ∧
      Matrix.biquadMomentOptVal (biquadObjCoeff Ω 𝒜) = (biquadOptVal Ω 𝒜 : EReal) := by
  have heqE : (Matrix.biquadFormEval (biquadObjCoeff Ω 𝒜) a b : EReal) =
      Matrix.biquadMomentOptVal (biquadObjCoeff Ω 𝒜) :=
    le_antisymm hle (Matrix.biquadMomentOptVal_le_biquadFormEval ha hb)
  have hmin : IsBiquadMinimizer Ω 𝒜 a b := by
    rw [isBiquadMinimizer_iff]
    refine ⟨mem_unitSphereProd_iff.mpr ⟨ha, hb⟩, fun a' b' hab' ↦ ?_⟩
    obtain ⟨ha', hb'⟩ := mem_unitSphereProd_iff.mp hab'
    have hle' : (Matrix.biquadFormEval (biquadObjCoeff Ω 𝒜) a b : EReal) ≤
        (Matrix.biquadFormEval (biquadObjCoeff Ω 𝒜) a' b' : EReal) :=
      heqE.trans_le (Matrix.biquadMomentOptVal_le_biquadFormEval ha' hb')
    rw [← biquadFormEval_biquadObjCoeff Ω 𝒜 a b, ← biquadFormEval_biquadObjCoeff Ω 𝒜 a' b']
    exact EReal.coe_le_coe_iff.mp hle'
  have hopt : biquadObj Ω 𝒜 a b = biquadOptVal Ω 𝒜 :=
    (isBiquadMinimizer_iff_biquadOptVal_eq.mp hmin).2
  refine ⟨hmin, ?_⟩
  rw [← heqE, biquadFormEval_biquadObjCoeff, hopt]

end RelaxationDuality

/-! ### 4. Theorem 4.2: Exactness for Separable and Rank-1 Moment Matrices -/

section SeparableExactness
variable {n₁ n₂ n₃ : ℕ}

/-- **Theorem 4.2 (`\label{th:exact:minimizer}`, `main.tex` lines 1547–1591)** with an explicit
separable decomposition `\eqref{eq:sep_decomp}`: if `y*` is optimal for `\eqref{moment-for-ab}`
and `G[y*] = ∑ s, λ_s (a^(s) (a^(s))ᵀ) ⊗ (b^(s) (b^(s))ᵀ)` with `λ_s > 0` and
`‖a^(s)‖ = ‖b^(s)‖ = 1`, then `∑ s, λ_s = 1`, `p* = f*`, and every `(a^(s), b^(s))` is a global
minimizer of `\eqref{pri-find-ab}`. -/
theorem forall_isBiquadMinimizer_of_isBiquadSeparable_decomp
    {Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)} {𝒜 : CubicTensor n₁ n₂ n₃}
    {yStar : Matrix.BiquadTriIdx n₁ n₂ → ℝ}
    (hyStar : Matrix.IsBiquadMomentOptimal (biquadObjCoeff Ω 𝒜) yStar)
    {r : ℕ} {lam : Fin r → ℝ}
    {a : Fin r → EuclideanSpace ℝ (Fin n₁)} {b : Fin r → EuclideanSpace ℝ (Fin n₂)}
    (hlam : ∀ s, 0 < lam s) (ha : ∀ s, ‖a s‖ = 1) (hb : ∀ s, ‖b s‖ = 1)
    (hsep : Matrix.biquadGramLM n₁ n₂ yStar =
      ∑ s : Fin r, lam s • Matrix.SymmFrobenius.outerSelf (Matrix.kronOuterVec (a s) (b s))) :
    ∑ s : Fin r, lam s = 1 ∧
      Matrix.biquadMomentOptVal (biquadObjCoeff Ω 𝒜) = (biquadOptVal Ω 𝒜 : EReal) ∧
      ∀ s : Fin r, IsBiquadMinimizer Ω 𝒜 (a s) (b s) := by
  obtain ⟨hsum, hminAll⟩ :=
    Matrix.forall_isMin_of_isBiquadSeparable hyStar hlam ha hb hsep
  have hminimizer (s : Fin r) : IsBiquadMinimizer Ω 𝒜 (a s) (b s) := by
    rw [isBiquadMinimizer_iff]
    refine ⟨mem_unitSphereProd_iff.mpr ⟨ha s, hb s⟩, fun a' b' hab' ↦ ?_⟩
    obtain ⟨ha', hb'⟩ := mem_unitSphereProd_iff.mp hab'
    rw [← biquadFormEval_biquadObjCoeff Ω 𝒜 (a s) (b s),
      ← biquadFormEval_biquadObjCoeff Ω 𝒜 a' b']
    exact (hminAll s).2.2 a' b' ha' hb'
  have hrpos : 0 < r := by
    by_contra hr0
    have hr_eq : r = 0 := Nat.eq_zero_of_not_pos hr0
    subst hr_eq
    simp at hsum
  let s₀ : Fin r := ⟨0, hrpos⟩
  have htight : Matrix.biquadMomentOptVal (biquadObjCoeff Ω 𝒜) = (biquadOptVal Ω 𝒜 : EReal) := by
    have hopt := (isBiquadMinimizer_iff_biquadOptVal_eq.mp (hminimizer s₀)).2
    rw [← (hminAll s₀).2.1, biquadFormEval_biquadObjCoeff, hopt]
  exact ⟨hsum, htight, hminimizer⟩

/-- **Theorem 4.2** stated directly from `Matrix.IsBiquadSeparable`:
when an optimal moment matrix `G[y*]` is separable, `p* = f*` and every component pair in a
separable decomposition of `G[y*]` is a global minimizer of `\eqref{pri-find-ab}`. -/
theorem forall_isBiquadMinimizer_of_isBiquadSeparable
    {Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)} {𝒜 : CubicTensor n₁ n₂ n₃}
    {yStar : Matrix.BiquadTriIdx n₁ n₂ → ℝ}
    (hyStar : Matrix.IsBiquadMomentOptimal (biquadObjCoeff Ω 𝒜) yStar)
    (hsep : Matrix.IsBiquadSeparable (Matrix.biquadGramLM n₁ n₂ yStar)) :
    Matrix.biquadMomentOptVal (biquadObjCoeff Ω 𝒜) = (biquadOptVal Ω 𝒜 : EReal) ∧
      ∃ (r : ℕ) (lam : Fin r → ℝ)
        (a : Fin r → EuclideanSpace ℝ (Fin n₁)) (b : Fin r → EuclideanSpace ℝ (Fin n₂)),
        (∀ s, 0 < lam s) ∧ ∑ s : Fin r, lam s = 1 ∧
          Matrix.biquadGramLM n₁ n₂ yStar =
            ∑ s : Fin r,
              lam s • Matrix.SymmFrobenius.outerSelf (Matrix.kronOuterVec (a s) (b s)) ∧
          ∀ s : Fin r, IsBiquadMinimizer Ω 𝒜 (a s) (b s) := by
  obtain ⟨r, lam, a, b, hlam, ha, hb, hdecomp⟩ := hsep
  obtain ⟨hsum, htight, hmin⟩ :=
    forall_isBiquadMinimizer_of_isBiquadSeparable_decomp hyStar hlam ha hb hdecomp
  exact ⟨htight, r, lam, a, b, hlam, hsum, hdecomp, hmin⟩

/-- Rank-1 tightness corollary (`main.tex` lines 1497–1499): if `y*` is optimal for
`\eqref{moment-for-ab}` and `rank G[y*] = 1`, then `extractRankOnePivot y*` is a global minimizer
of `\eqref{pri-find-ab}` and `p* = f*`. -/
theorem extractRankOnePivot_isBiquadMinimizer_of_rank_eq_one
    {Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)} {𝒜 : CubicTensor n₁ n₂ n₃}
    {yStar : Matrix.BiquadTriIdx n₁ n₂ → ℝ}
    (hyStar : Matrix.IsBiquadMomentOptimal (biquadObjCoeff Ω 𝒜) yStar)
    (hrank : (Matrix.biquadGramLM n₁ n₂ yStar).toMatrix.rank = 1) :
    IsBiquadMinimizer Ω 𝒜 (extractRankOnePivot yStar).1 (extractRankOnePivot yStar).2 ∧
      Matrix.biquadMomentOptVal (biquadObjCoeff Ω 𝒜) = (biquadOptVal Ω 𝒜 : EReal) := by
  obtain ⟨ha, hb, hG, _⟩ := extractRankOnePivot_spec hyStar.1.2 hrank hyStar.1.1
  have hsep : Matrix.biquadGramLM n₁ n₂ yStar =
      ∑ _s : Fin 1, (1 : ℝ) • Matrix.SymmFrobenius.outerSelf
        (Matrix.kronOuterVec (extractRankOnePivot yStar).1 (extractRankOnePivot yStar).2) := by
    simpa using hG
  obtain ⟨_, htight, hmin⟩ := forall_isBiquadMinimizer_of_isBiquadSeparable_decomp hyStar
    (fun _ : Fin 1 ↦ zero_lt_one) (fun _ : Fin 1 ↦ ha) (fun _ : Fin 1 ↦ hb) hsep
  exact ⟨hmin 0, htight⟩

end SeparableExactness

/-! ### 5. Non-Separable Spectral Extraction and Algorithm 4.3 -/

section SpectralAndAlgorithm
variable {n₁ n₂ n₃ : ℕ}

/-- Unnormalized left factor `\tilde{a}^{(i)} = [p^{(i)}_1, p^{(i)}_{1+n_2}, \ldots]^T`
extracted from the first column of eigenvector `p` (`\eqref{eq:eig_decomp}`, line 1631). -/
@[expose] noncomputable def spectralSliceLeft (hn₂ : 0 < n₂)
    (p : EuclideanSpace ℝ (Fin n₁ × Fin n₂)) : EuclideanSpace ℝ (Fin n₁) :=
  WithLp.toLp 2 fun i ↦ p.ofLp (i, ⟨0, hn₂⟩)

theorem spectralSliceLeft_def (hn₂ : 0 < n₂)
    (p : EuclideanSpace ℝ (Fin n₁ × Fin n₂)) :
    spectralSliceLeft hn₂ p = WithLp.toLp 2 fun i ↦ p.ofLp (i, ⟨0, hn₂⟩) := rfl

@[simp, grind =] theorem spectralSliceLeft_apply (hn₂ : 0 < n₂)
    (p : EuclideanSpace ℝ (Fin n₁ × Fin n₂)) (i : Fin n₁) :
    (spectralSliceLeft hn₂ p).ofLp i = p.ofLp (i, ⟨0, hn₂⟩) := rfl

/-- Unnormalized right factor `\tilde{b}^{(i)} = [p^{(i)}_1, p^{(i)}_2, \ldots, p^{(i)}_{n_2}]^T`
extracted from the first row of eigenvector `p` (`\eqref{eq:eig_decomp}`, line 1632). -/
@[expose] noncomputable def spectralSliceRight (hn₁ : 0 < n₁)
    (p : EuclideanSpace ℝ (Fin n₁ × Fin n₂)) : EuclideanSpace ℝ (Fin n₂) :=
  WithLp.toLp 2 fun j ↦ p.ofLp (⟨0, hn₁⟩, j)

theorem spectralSliceRight_def (hn₁ : 0 < n₁)
    (p : EuclideanSpace ℝ (Fin n₁ × Fin n₂)) :
    spectralSliceRight hn₁ p = WithLp.toLp 2 fun j ↦ p.ofLp (⟨0, hn₁⟩, j) := rfl

@[simp, grind =] theorem spectralSliceRight_apply (hn₁ : 0 < n₁)
    (p : EuclideanSpace ℝ (Fin n₁ × Fin n₂)) (j : Fin n₂) :
    (spectralSliceRight hn₁ p).ofLp j = p.ofLp (⟨0, hn₁⟩, j) := rfl

/-- Normalized candidate pair `(a^{(i)}, b^{(i)})` from eigenvector `p` (`\eqref{eq:eig_decomp}`,
lines 1633–1634). -/
@[expose] noncomputable def spectralCandidatePair (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (p : EuclideanSpace ℝ (Fin n₁ × Fin n₂)) :
    EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) :=
  let aTilde := spectralSliceLeft hn₂ p
  let bTilde := spectralSliceRight hn₁ p
  (‖aTilde‖⁻¹ • aTilde, ‖bTilde‖⁻¹ • bTilde)

theorem spectralCandidatePair_def (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (p : EuclideanSpace ℝ (Fin n₁ × Fin n₂)) :
    spectralCandidatePair hn₁ hn₂ p =
      (‖spectralSliceLeft hn₂ p‖⁻¹ • spectralSliceLeft hn₂ p,
       ‖spectralSliceRight hn₁ p‖⁻¹ • spectralSliceRight hn₁ p) := rfl

/-- Whenever both slices of `p` are nonzero, `spectralCandidatePair hn₁ hn₂ p` lies on
`unitSphereProd n₁ n₂` (`main.tex` line 1637). -/
theorem spectralCandidatePair_mem_unitSphereProd (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {p : EuclideanSpace ℝ (Fin n₁ × Fin n₂)}
    (ha : spectralSliceLeft hn₂ p ≠ 0) (hb : spectralSliceRight hn₁ p ≠ 0) :
    spectralCandidatePair hn₁ hn₂ p ∈ unitSphereProd n₁ n₂ := by
  rw [spectralCandidatePair_def, mem_unitSphereProd_iff]
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr ha)]
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hb)]

/-- Retrieves `(a, b, c)` for a candidate pair `(a, b)` via `leastSquaresC Ω 𝒜 a b` when
nonsingular and `0` otherwise (`main.tex` lines 1638–1640). -/
@[expose] noncomputable def retrieveCandidateTriple
    (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) (𝒜 : CubicTensor n₁ n₂ n₃)
    (ab : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) :
    EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₃) := by
  classical
  exact (ab.1, ab.2, if IsNonsingularPair Ω ab.1 ab.2 then leastSquaresC Ω 𝒜 ab.1 ab.2 else 0)

theorem retrieveCandidateTriple_eq_of_isNonsingularPair
    {Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)} {𝒜 : CubicTensor n₁ n₂ n₃}
    {ab : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)}
    (hns : IsNonsingularPair Ω ab.1 ab.2) :
    retrieveCandidateTriple Ω 𝒜 ab = (ab.1, ab.2, leastSquaresC Ω 𝒜 ab.1 ab.2) := by
  classical
  simp [retrieveCandidateTriple, hns]

theorem retrieveCandidateTriple_eq_of_not_isNonsingularPair
    {Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)} {𝒜 : CubicTensor n₁ n₂ n₃}
    {ab : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)}
    (hns : ¬ IsNonsingularPair Ω ab.1 ab.2) :
    retrieveCandidateTriple Ω 𝒜 ab = (ab.1, ab.2, 0) := by
  classical
  simp [retrieveCandidateTriple, hns]

/-- Selects the candidate completion triple `(a*, b*, c*)` minimizing
`tensorNormOn Ω (𝒜 - rankOneTensor a b c)` across `candidates` (`main.tex` lines 1641–1645). -/
@[expose] noncomputable def selectBestCompletion
    (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) (𝒜 : CubicTensor n₁ n₂ n₃)
    (candidates : List (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) :
    EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₃) :=
  match candidates with
  | [] => (0, 0, 0)
  | head :: tail =>
    tail.foldl (fun best ab ↦
      let cand := retrieveCandidateTriple Ω 𝒜 ab
      if tensorNormOn Ω (𝒜 - rankOneTensor cand.1 cand.2.1 cand.2.2) <
          tensorNormOn Ω (𝒜 - rankOneTensor best.1 best.2.1 best.2.2) then
        cand
      else best) (retrieveCandidateTriple Ω 𝒜 head)

@[simp] theorem selectBestCompletion_nil
    (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) (𝒜 : CubicTensor n₁ n₂ n₃) :
    selectBestCompletion Ω 𝒜 [] = (0, 0, 0) := rfl

private noncomputable def foldBestTriple
    (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) (𝒜 : CubicTensor n₁ n₂ n₃)
    (init : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ×
      EuclideanSpace ℝ (Fin n₃))
    (tail : List (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) :
    EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) × EuclideanSpace ℝ (Fin n₃) :=
  tail.foldl (fun best ab ↦
    let cand := retrieveCandidateTriple Ω 𝒜 ab
    if tensorNormOn Ω (𝒜 - rankOneTensor cand.1 cand.2.1 cand.2.2) <
        tensorNormOn Ω (𝒜 - rankOneTensor best.1 best.2.1 best.2.2) then
      cand
    else best) init

private theorem foldBestTriple_le
    (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) (𝒜 : CubicTensor n₁ n₂ n₃)
    (init : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂) ×
      EuclideanSpace ℝ (Fin n₃))
    (tail : List (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂))) :
    let res := foldBestTriple Ω 𝒜 init tail
    tensorNormOn Ω (𝒜 - rankOneTensor res.1 res.2.1 res.2.2) ≤
        tensorNormOn Ω (𝒜 - rankOneTensor init.1 init.2.1 init.2.2) ∧
      ∀ ab ∈ tail,
        let cand := retrieveCandidateTriple Ω 𝒜 ab
        tensorNormOn Ω (𝒜 - rankOneTensor res.1 res.2.1 res.2.2) ≤
          tensorNormOn Ω (𝒜 - rankOneTensor cand.1 cand.2.1 cand.2.2) := by
  induction tail generalizing init with
  | nil =>
    exact ⟨le_rfl, fun _ h ↦ nomatch h⟩
  | cons hd tl ih =>
    let candHd := retrieveCandidateTriple Ω 𝒜 hd
    let next :=
      if tensorNormOn Ω (𝒜 - rankOneTensor candHd.1 candHd.2.1 candHd.2.2) <
          tensorNormOn Ω (𝒜 - rankOneTensor init.1 init.2.1 init.2.2) then
        candHd
      else init
    have hstep_init :
        tensorNormOn Ω (𝒜 - rankOneTensor next.1 next.2.1 next.2.2) ≤
          tensorNormOn Ω (𝒜 - rankOneTensor init.1 init.2.1 init.2.2) := by
      dsimp [next]
      split_ifs with hlt
      · exact hlt.le
      · exact le_rfl
    have hstep_hd :
        tensorNormOn Ω (𝒜 - rankOneTensor next.1 next.2.1 next.2.2) ≤
          tensorNormOn Ω (𝒜 - rankOneTensor candHd.1 candHd.2.1 candHd.2.2) := by
      dsimp [next]
      split_ifs with hlt
      · exact le_rfl
      · exact le_of_not_gt hlt
    obtain ⟨hih_init, hih_tl⟩ := ih next
    refine ⟨hih_init.trans hstep_init, fun ab hab ↦ ?_⟩
    rcases List.mem_cons.mp hab with rfl | hmem
    · exact hih_init.trans hstep_hd
    · exact hih_tl ab hmem

/-- `selectBestCompletion Ω 𝒜 candidates` achieves subtensor residual norm at most that of
every candidate in `candidates`. -/
theorem selectBestCompletion_le
    (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) (𝒜 : CubicTensor n₁ n₂ n₃)
    (candidates : List (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    {ab : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)} (hab : ab ∈ candidates) :
    let best := selectBestCompletion Ω 𝒜 candidates
    let cand := retrieveCandidateTriple Ω 𝒜 ab
    tensorNormOn Ω (𝒜 - rankOneTensor best.1 best.2.1 best.2.2) ≤
      tensorNormOn Ω (𝒜 - rankOneTensor cand.1 cand.2.1 cand.2.2) := by
  cases candidates with
  | nil => cases hab
  | cons hd tl =>
    obtain ⟨h_hd, h_tl⟩ := foldBestTriple_le Ω 𝒜 (retrieveCandidateTriple Ω 𝒜 hd) tl
    rcases List.mem_cons.mp hab with rfl | hmem
    · exact h_hd
    · exact h_tl ab hmem

/-- For every nonsingular candidate `(a, b) ∈ candidates`, `selectBestCompletion Ω 𝒜 candidates`
achieves residual norm at most `tensorNormOn Ω (𝒜 - rankOneTensor a b c)` for all `c`. -/
theorem selectBestCompletion_le_of_isNonsingularPair
    (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) (𝒜 : CubicTensor n₁ n₂ n₃)
    (candidates : List (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)))
    {ab : EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)} (hab : ab ∈ candidates)
    (hns : IsNonsingularPair Ω ab.1 ab.2) (c : EuclideanSpace ℝ (Fin n₃)) :
    let best := selectBestCompletion Ω 𝒜 candidates
    tensorNormOn Ω (𝒜 - rankOneTensor best.1 best.2.1 best.2.2) ≤
      tensorNormOn Ω (𝒜 - rankOneTensor ab.1 ab.2 c) := by
  have hle := selectBestCompletion_le Ω 𝒜 candidates hab
  have hcand := retrieveCandidateTriple_eq_of_isNonsingularPair (𝒜 := 𝒜) hns
  dsimp only at hle
  rw [hcand] at hle
  refine hle.trans ?_
  rw [← sq_le_sq₀ (tensorNormOn_nonneg Ω _) (tensorNormOn_nonneg Ω _),
    ← lsObjective_eq_tensorNormOn_sq, ← lsObjective_eq_tensorNormOn_sq]
  exact (leastSquaresC_isUniqueMinimizer_of_isNonsingularPair 𝒜 hns).1 c

/-- **Algorithm 4.3 (`\label{alg:moment}`, `main.tex` lines 1652–1674)** extraction stage given a
moment relaxation optimizer `y*`:
- Step 2 (`rank G[y*] = 1`): outputs `[extractRankOnePivot y*]` (`\eqref{eq:astarbstar}`).
- Step 3 (`rank G[y*] ≠ 1` and `G[y*]` separable): outputs the component pairs
  `[(a^(s), b^(s))]` of a separable decomposition `\eqref{eq:sep_decomp}`.
- Step 4 (`G[y*]` not separable): computes the spectral decomposition `\eqref{eq:spectral}` of
  `G[y*]` and outputs the normalized eigenvector slice pairs `\eqref{eq:eig_decomp}` for
  positive eigenvalues. -/
@[expose] noncomputable def algMoment (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (yStar : Matrix.BiquadTriIdx n₁ n₂ → ℝ) :
    List (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) := by
  classical
  let G := Matrix.biquadGramLM n₁ n₂ yStar
  if hrank : G.toMatrix.rank = 1 then
    exact [extractRankOnePivot yStar]
  else if hsep : Matrix.IsBiquadSeparable G then
    let r := Classical.choose hsep
    let lam := Classical.choose (Classical.choose_spec hsep)
    let a := Classical.choose (Classical.choose_spec (Classical.choose_spec hsep))
    let b := Classical.choose
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hsep)))
    exact List.ofFn fun s : Fin r ↦ (a s, b s)
  else
    have hHerm : G.toMatrix.IsHermitian := by
      ext r c
      simp [Matrix.conjTranspose_apply, Matrix.SymmFrobenius.toMatrix_apply_comm]
    let ev := hHerm.eigenvalues
    let basis := hHerm.eigenvectorBasis
    exact (Finset.univ.filter fun idx : Fin n₁ × Fin n₂ ↦ 0 < ev idx).toList.map
      fun idx ↦ spectralCandidatePair hn₁ hn₂ (basis idx)

/-- Step 2 equation for `algMoment`: when `rank G[y*] = 1`, `algMoment` outputs
`[extractRankOnePivot y*]`. -/
theorem algMoment_eq_of_rank_eq_one (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    {yStar : Matrix.BiquadTriIdx n₁ n₂ → ℝ}
    (hrank : (Matrix.biquadGramLM n₁ n₂ yStar).toMatrix.rank = 1) :
    algMoment hn₁ hn₂ yStar = [extractRankOnePivot yStar] := by
  classical
  dsimp only [algMoment]
  exact dite_eq_left hrank

/-- Whenever `y*` is optimal for `\eqref{moment-for-ab}` and either `rank G[y*] = 1` or `G[y*]` is
separable, `algMoment` outputs a nonempty list of candidate pairs. -/
theorem algMoment_nonempty_of_rank_one_or_separable
    {Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)} {𝒜 : CubicTensor n₁ n₂ n₃}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {yStar : Matrix.BiquadTriIdx n₁ n₂ → ℝ}
    (hyStar : Matrix.IsBiquadMomentOptimal (biquadObjCoeff Ω 𝒜) yStar)
    (hcond : (Matrix.biquadGramLM n₁ n₂ yStar).toMatrix.rank = 1 ∨
      Matrix.IsBiquadSeparable (Matrix.biquadGramLM n₁ n₂ yStar)) :
    algMoment hn₁ hn₂ yStar ≠ [] := by
  classical
  by_cases hrank : (Matrix.biquadGramLM n₁ n₂ yStar).toMatrix.rank = 1
  · simp [algMoment_eq_of_rank_eq_one hn₁ hn₂ hrank]
  · have hsep : Matrix.IsBiquadSeparable (Matrix.biquadGramLM n₁ n₂ yStar) :=
      hcond.resolve_left hrank
    have hstep3 : algMoment hn₁ hn₂ yStar =
        List.ofFn fun s : Fin (Classical.choose hsep) ↦
          (Classical.choose (Classical.choose_spec (Classical.choose_spec hsep)) s,
           Classical.choose
             (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hsep))) s) := by
      dsimp only [algMoment]
      rw [dite_eq_right hrank, dite_eq_left hsep]
    have hspec := Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hsep)))
    obtain ⟨hsum, _, _⟩ :=
      forall_isBiquadMinimizer_of_isBiquadSeparable_decomp hyStar hspec.1 hspec.2.1 hspec.2.2.1
        hspec.2.2.2
    have hrne : Classical.choose hsep ≠ 0 := fun h0 ↦
      one_ne_zero (hsum.symm.trans (Finset.sum_eq_zero fun s _ ↦ Fin.elim0 (h0 ▸ s)))
    rw [hstep3]
    intro hemp
    have hlen := congrArg List.length hemp
    simp only [List.length_ofFn, List.length_nil] at hlen
    exact hrne hlen

/-- **Exactness of Algorithm 4.3 in Steps 2 and 3 (`main.tex` lines 1676–1677)**: if `y*` is a
minimizer of `\eqref{moment-for-ab}` and either `rank G[y*] = 1` (Step 2) or `G[y*]` is
separable (Step 3), then every pair `(a, b)` in the output list `U = algMoment hn₁ hn₂ y*` is a
global minimizer of `\eqref{pri-find-ab}`. -/
theorem algMoment_exact_of_rank_one_or_separable
    {Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)} {𝒜 : CubicTensor n₁ n₂ n₃}
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) {yStar : Matrix.BiquadTriIdx n₁ n₂ → ℝ}
    (hyStar : Matrix.IsBiquadMomentOptimal (biquadObjCoeff Ω 𝒜) yStar)
    (hcond : (Matrix.biquadGramLM n₁ n₂ yStar).toMatrix.rank = 1 ∨
      Matrix.IsBiquadSeparable (Matrix.biquadGramLM n₁ n₂ yStar)) :
    ∀ p ∈ algMoment hn₁ hn₂ yStar, IsBiquadMinimizer Ω 𝒜 p.1 p.2 := by
  classical
  by_cases hrank : (Matrix.biquadGramLM n₁ n₂ yStar).toMatrix.rank = 1
  · rw [algMoment_eq_of_rank_eq_one hn₁ hn₂ hrank]
    intro p hp
    rw [List.mem_singleton.mp hp]
    exact (extractRankOnePivot_isBiquadMinimizer_of_rank_eq_one hyStar hrank).1
  · have hsep : Matrix.IsBiquadSeparable (Matrix.biquadGramLM n₁ n₂ yStar) :=
      hcond.resolve_left hrank
    have hstep3 : algMoment hn₁ hn₂ yStar =
        List.ofFn fun s : Fin (Classical.choose hsep) ↦
          (Classical.choose (Classical.choose_spec (Classical.choose_spec hsep)) s,
           Classical.choose
             (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hsep))) s) := by
      dsimp only [algMoment]
      rw [dite_eq_right hrank, dite_eq_left hsep]
    have hspec := Classical.choose_spec
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hsep)))
    obtain ⟨_, _, hmin⟩ :=
      forall_isBiquadMinimizer_of_isBiquadSeparable_decomp hyStar hspec.1 hspec.2.1 hspec.2.2.1
        hspec.2.2.2
    rw [hstep3]
    intro p hp
    obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hp
    exact hmin s

/-- End-to-end Algorithm 4.3 (`\label{alg:moment}`, Steps 1–4): selects an optimal moment
vector `y*` of `\eqref{moment-for-ab}` via Proposition 4.1 (`biquad_relaxation_duality_and_bound`)
and applies `algMoment`. -/
@[expose] noncomputable def algMomentSolve
    (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) (𝒜 : CubicTensor n₁ n₂ n₃)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    List (EuclideanSpace ℝ (Fin n₁) × EuclideanSpace ℝ (Fin n₂)) :=
  let yStar := Classical.choose (biquad_relaxation_duality_and_bound Ω 𝒜 hn₁ hn₂)
  algMoment hn₁ hn₂ yStar

/-- Exactness of `algMomentSolve`: whenever the chosen moment optimizer `y*` satisfies
`rank G[y*] = 1` or `IsBiquadSeparable G[y*]`, every output pair is a global minimizer of
`\eqref{pri-find-ab}`. -/
theorem algMomentSolve_exact_of_rank_one_or_separable
    (Ω : Finset (Fin n₁ × Fin n₂ × Fin n₃)) (𝒜 : CubicTensor n₁ n₂ n₃)
    (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (hcond :
      let yStar := Classical.choose (biquad_relaxation_duality_and_bound Ω 𝒜 hn₁ hn₂)
      (Matrix.biquadGramLM n₁ n₂ yStar).toMatrix.rank = 1 ∨
        Matrix.IsBiquadSeparable (Matrix.biquadGramLM n₁ n₂ yStar)) :
    ∀ p ∈ algMomentSolve Ω 𝒜 hn₁ hn₂, IsBiquadMinimizer Ω 𝒜 p.1 p.2 := by
  let h := biquad_relaxation_duality_and_bound Ω 𝒜 hn₁ hn₂
  have hyStar : Matrix.IsBiquadMomentOptimal (biquadObjCoeff Ω 𝒜) (Classical.choose h) :=
    (Classical.choose_spec h).choose_spec.1
  exact algMoment_exact_of_rank_one_or_separable hn₁ hn₂ hyStar hcond

end SpectralAndAlgorithm

end Papers.arxiv_2504_00398
