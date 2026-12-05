module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Isaac Meza, Rahul Singh, "Canonical
   correlation regression with noisy data", arXiv:2512.22697 (v1),
   https://arxiv.org/abs/2512.22697v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22697.Defs

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Remaining Mean Square Error Bound and Practical Estimator Comparisons

This module formalizes Theorem 2 (upper bound on the remaining null-space and orthogonal-rejection
mean square error), Corollaries A.1 and A.2 (dominance of the projected bound over the remaining
bound and of weighting bias over conditioning bias), Corollary 1 and Figure 1 (bias-versus-variance
phase diagram), and Corollary 2 and Figures 2 and 3 (estimator comparison across PCA-2SLS,
Whiten-2SLS, and CCA-2SLS) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_22697.weightingBiasMismatchTerm`,
  `Papers.arxiv_2512_22697.weightingBiasNoiseTerm`, `Papers.arxiv_2512_22697.weightingBiasTerm`,
  `Papers.arxiv_2512_22697.conditioningBiasTerm`, `Papers.arxiv_2512_22697.varianceBoundTerm`,
  `Papers.arxiv_2512_22697.remainingNoiseTerm`, `Papers.arxiv_2512_22697.remainingMismatchTerm`.
* `Papers.arxiv_2512_22697.rowProj_mul_left_of_isUnit`,
  `Papers.arxiv_2512_22697.appendix_remaining_perturbation_identities`,
  `Papers.arxiv_2512_22697.remaining_mse_upper_bound`: Theorem 2 and §A.5 identities.
* `Papers.arxiv_2512_22697.projected_dominates_remaining`,
  `Papers.arxiv_2512_22697.conditioningBias_div_weightingBiasNoise_eq`,
  `Papers.arxiv_2512_22697.comparing_bias_terms`: Corollaries A.1 and A.2.
* `Papers.arxiv_2512_22697.bias_vs_variance_general`,
  `Papers.arxiv_2512_22697.bias_vs_variance_cca_scale`,
  `Papers.arxiv_2512_22697.bias_vs_variance_exact_cca`: Corollary 1 and Figure 1.
* `Papers.arxiv_2512_22697.pcaVarScale`, `Papers.arxiv_2512_22697.whitenVarScale`,
  `Papers.arxiv_2512_22697.ccaVarScale`, `Papers.arxiv_2512_22697.pcaBiasScale`,
  `Papers.arxiv_2512_22697.whitenBiasScale`, `Papers.arxiv_2512_22697.ccaBiasScale`,
  `Papers.arxiv_2512_22697.estimator_variance_scale_identities`,
  `Papers.arxiv_2512_22697.estimator_bias_scale_identities`,
  `Papers.arxiv_2512_22697.estimator_variance_dominance_regions`,
  `Papers.arxiv_2512_22697.estimator_bias_dominance_regions`: Corollary 2 and Figures 2 and 3.

## Source correspondence

Corresponds to `arXiv:2512.22697v1`, `4_upper.tex` §4.3–§4.4 and `A_proofs.tex` §A.5–§A.6:
Theorem `\label{thm:2s-ub}`, Corollaries `\label{cor:projected-dominated}`, and Figures
`\label{fig:dominates}`, `\label{fig:var}`.
-/

public section

namespace Papers.arxiv_2512_22697

open scoped InnerProductSpace Matrix

/-! ### 1. Named Upper-Bound Components of Theorems 1 and 2 -/

/-- Weighting-mismatch component of the projected weighting bias in Theorem 1
(`A_proofs.tex:345, 402`). -/
noncomputable def weightingBiasMismatchTerm {n p k ℓ : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (DX : Matrix.CompactSVD n p k) (U_W : Matrix (Fin n) (Fin ℓ) ℝ)
    (U_X : Matrix (Fin n) (Fin k) ℝ) (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (A_R : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) : ℝ :=
  (Matrix.spectralNorm (1 - A_L) ^ 2 * X.singularValue 0 ^ 2 +
    Matrix.spectralNorm A_L ^ 2 * Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) ^ 2) /
  (c ^ 2 * (U_Wᵀ * U_X).singularValue (k - 1) ^ 2 *
    A_L.singularValue (ℓ - 1) ^ 2 * A_R.singularValue (k - 1) ^ 2)

theorem weightingBiasMismatchTerm_def {n p k ℓ : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (DX : Matrix.CompactSVD n p k) (U_W : Matrix (Fin n) (Fin ℓ) ℝ)
    (U_X : Matrix (Fin n) (Fin k) ℝ) (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (A_R : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) :
    weightingBiasMismatchTerm X DX U_W U_X A_L A_R c =
      (Matrix.spectralNorm (1 - A_L) ^ 2 * X.singularValue 0 ^ 2 +
        Matrix.spectralNorm A_L ^ 2 * Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) ^ 2) /
      (c ^ 2 * (U_Wᵀ * U_X).singularValue (k - 1) ^ 2 *
        A_L.singularValue (ℓ - 1) ^ 2 * A_R.singularValue (k - 1) ^ 2) := by rfl

/-- Noise-driven component $(A_{\mathrm{noise}})$ of the projected weighting bias in Theorem 1
(`A_proofs.tex:380`). -/
noncomputable def weightingBiasNoiseTerm {n p q k ℓ : ℕ} (X H_X : Matrix (Fin n) (Fin p) ℝ)
    (W H_W : Matrix (Fin n) (Fin q) ℝ) (U_W : Matrix (Fin n) (Fin ℓ) ℝ)
    (U_X : Matrix (Fin n) (Fin k) ℝ) (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (A_R : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) : ℝ :=
  (Matrix.spectralNorm A_L ^ 2 * (nsr X H_X k + nsr W H_W ℓ) * X.singularValue 0 ^ 2) /
  (c ^ 2 * (U_Wᵀ * U_X).singularValue (k - 1) ^ 2 *
    A_L.singularValue (ℓ - 1) ^ 2 * A_R.singularValue (k - 1) ^ 2)

theorem weightingBiasNoiseTerm_def {n p q k ℓ : ℕ} (X H_X : Matrix (Fin n) (Fin p) ℝ)
    (W H_W : Matrix (Fin n) (Fin q) ℝ) (U_W : Matrix (Fin n) (Fin ℓ) ℝ)
    (U_X : Matrix (Fin n) (Fin k) ℝ) (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (A_R : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) :
    weightingBiasNoiseTerm X H_X W H_W U_W U_X A_L A_R c =
      (Matrix.spectralNorm A_L ^ 2 * (nsr X H_X k + nsr W H_W ℓ) * X.singularValue 0 ^ 2) /
      (c ^ 2 * (U_Wᵀ * U_X).singularValue (k - 1) ^ 2 *
        A_L.singularValue (ℓ - 1) ^ 2 * A_R.singularValue (k - 1) ^ 2) := by rfl

/-- Total weighting-bias factor $(A)$ of Theorem 1 (`4_upper.tex:67`, `A_proofs.tex:402`). -/
noncomputable def weightingBiasTerm {n p q k ℓ : ℕ} (X H_X : Matrix (Fin n) (Fin p) ℝ)
    (W H_W : Matrix (Fin n) (Fin q) ℝ) (DX : Matrix.CompactSVD n p k)
    (U_W : Matrix (Fin n) (Fin ℓ) ℝ) (U_X : Matrix (Fin n) (Fin k) ℝ)
    (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ) (A_R : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) : ℝ :=
  weightingBiasMismatchTerm X DX U_W U_X A_L A_R c +
    weightingBiasNoiseTerm X H_X W H_W U_W U_X A_L A_R c

theorem weightingBiasTerm_def {n p q k ℓ : ℕ} (X H_X : Matrix (Fin n) (Fin p) ℝ)
    (W H_W : Matrix (Fin n) (Fin q) ℝ) (DX : Matrix.CompactSVD n p k)
    (U_W : Matrix (Fin n) (Fin ℓ) ℝ) (U_X : Matrix (Fin n) (Fin k) ℝ)
    (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ) (A_R : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) :
    weightingBiasTerm X H_X W H_W DX U_W U_X A_L A_R c =
      weightingBiasMismatchTerm X DX U_W U_X A_L A_R c +
        weightingBiasNoiseTerm X H_X W H_W U_W U_X A_L A_R c := by rfl

theorem weightingBiasTerm_eq_div {n p q k ℓ : ℕ} (X H_X : Matrix (Fin n) (Fin p) ℝ)
    (W H_W : Matrix (Fin n) (Fin q) ℝ) (DX : Matrix.CompactSVD n p k)
    (U_W : Matrix (Fin n) (Fin ℓ) ℝ) (U_X : Matrix (Fin n) (Fin k) ℝ)
    (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ) (A_R : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) :
    weightingBiasTerm X H_X W H_W DX U_W U_X A_L A_R c =
      (Matrix.spectralNorm (1 - A_L) ^ 2 * X.singularValue 0 ^ 2 +
        Matrix.spectralNorm A_L ^ 2 * (nsr X H_X k + nsr W H_W ℓ) * X.singularValue 0 ^ 2 +
        Matrix.spectralNorm A_L ^ 2 * Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) ^ 2) /
      (c ^ 2 * (U_Wᵀ * U_X).singularValue (k - 1) ^ 2 *
        A_L.singularValue (ℓ - 1) ^ 2 * A_R.singularValue (k - 1) ^ 2) := by
  rw [weightingBiasTerm_def, weightingBiasMismatchTerm_def, weightingBiasNoiseTerm_def, ← add_div]
  ring_nf

/-- Conditioning-bias factor $(B)$ of Theorem 1 (`4_upper.tex:68`, `A_proofs.tex:384`). -/
noncomputable def conditioningBiasTerm {n p k ℓ : ℕ} (X H_X : Matrix (Fin n) (Fin p) ℝ)
    (U_W : Matrix (Fin n) (Fin ℓ) ℝ) (U_X : Matrix (Fin n) (Fin k) ℝ)
    (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ) (A_R : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) : ℝ :=
  nsr X H_X k * (condNum (U_Wᵀ * U_X) k ^ 2 * condNum A_L ℓ ^ 2 * condNum A_R k ^ 2 / c ^ 2)

theorem conditioningBiasTerm_def {n p k ℓ : ℕ} (X H_X : Matrix (Fin n) (Fin p) ℝ)
    (U_W : Matrix (Fin n) (Fin ℓ) ℝ) (U_X : Matrix (Fin n) (Fin k) ℝ)
    (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ) (A_R : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) :
    conditioningBiasTerm X H_X U_W U_X A_L A_R c =
      nsr X H_X k *
        (condNum (U_Wᵀ * U_X) k ^ 2 * condNum A_L ℓ ^ 2 * condNum A_R k ^ 2 / c ^ 2) := by rfl

/-- Variance bound term $(C)$ of Theorem 1 (`4_upper.tex:69`, `A_proofs.tex:403`). -/
noncomputable def varianceBoundTerm {n ℓ k : ℕ} (U_W : Matrix (Fin n) (Fin ℓ) ℝ)
    (U_X : Matrix (Fin n) (Fin k) ℝ) (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (A_R : Matrix (Fin k) (Fin k) ℝ) (σBar : ℝ) (r : ℕ) (c : ℝ) : ℝ :=
  (σBar ^ 2 * (r : ℝ)) / (c ^ 2 * (U_Wᵀ * U_X).singularValue (k - 1) ^ 2 *
    A_L.singularValue (ℓ - 1) ^ 2 * A_R.singularValue (k - 1) ^ 2)

theorem varianceBoundTerm_def {n ℓ k : ℕ} (U_W : Matrix (Fin n) (Fin ℓ) ℝ)
    (U_X : Matrix (Fin n) (Fin k) ℝ) (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (A_R : Matrix (Fin k) (Fin k) ℝ) (σBar : ℝ) (r : ℕ) (c : ℝ) :
    varianceBoundTerm U_W U_X A_L A_R σBar r c =
      (σBar ^ 2 * (r : ℝ)) / (c ^ 2 * (U_Wᵀ * U_X).singularValue (k - 1) ^ 2 *
        A_L.singularValue (ℓ - 1) ^ 2 * A_R.singularValue (k - 1) ^ 2) := by rfl

/-- Noise perturbation term of the remaining MSE bound in Theorem 2 (`4_upper.tex:88`). -/
noncomputable def remainingNoiseTerm {n p q k ℓ : ℕ} (X H_X : Matrix (Fin n) (Fin p) ℝ)
    (W H_W : Matrix (Fin n) (Fin q) ℝ) (DX : Matrix.CompactSVD n p k)
    (DW : Matrix.CompactSVD n q ℓ) : ℝ :=
  (condNum W ℓ * condNum X k / (DW.Uᵀ * DX.U).singularValue (k - 1)) ^ 2 *
    (nsr W H_W ℓ + nsr X H_X k)

theorem remainingNoiseTerm_def {n p q k ℓ : ℕ} (X H_X : Matrix (Fin n) (Fin p) ℝ)
    (W H_W : Matrix (Fin n) (Fin q) ℝ) (DX : Matrix.CompactSVD n p k)
    (DW : Matrix.CompactSVD n q ℓ) :
    remainingNoiseTerm X H_X W H_W DX DW =
      (condNum W ℓ * condNum X k / (DW.Uᵀ * DX.U).singularValue (k - 1)) ^ 2 *
        (nsr W H_W ℓ + nsr X H_X k) := by rfl

/-- Weighting-mismatch term of the remaining MSE bound in Theorem 2 (`4_upper.tex:88`). -/
noncomputable def remainingMismatchTerm {n p q k ℓ : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin q) ℝ) (DX : Matrix.CompactSVD n p k)
    (DW : Matrix.CompactSVD n q ℓ) (A_R : Matrix (Fin k) (Fin k) ℝ) : ℝ :=
  (genCondNum W X k ^ 2 * Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) ^ 2) /
    (W.singularValue (ℓ - 1) ^ 2 * (DW.Uᵀ * DX.U).singularValue (k - 1) ^ 2)

theorem remainingMismatchTerm_def {n p q k ℓ : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin q) ℝ) (DX : Matrix.CompactSVD n p k)
    (DW : Matrix.CompactSVD n q ℓ) (A_R : Matrix (Fin k) (Fin k) ℝ) :
    remainingMismatchTerm X W DX DW A_R =
      (genCondNum W X k ^ 2 * Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) ^ 2) /
        (W.singularValue (ℓ - 1) ^ 2 * (DW.Uᵀ * DX.U).singularValue (k - 1) ^ 2) := by rfl

theorem weightingBiasMismatchTerm_nonneg {n p k ℓ : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (DX : Matrix.CompactSVD n p k) (U_W : Matrix (Fin n) (Fin ℓ) ℝ)
    (U_X : Matrix (Fin n) (Fin k) ℝ) (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (A_R : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) :
    0 ≤ weightingBiasMismatchTerm X DX U_W U_X A_L A_R c := by
  rw [weightingBiasMismatchTerm_def]; positivity

theorem weightingBiasNoiseTerm_nonneg {n p q k ℓ : ℕ} (X H_X : Matrix (Fin n) (Fin p) ℝ)
    (W H_W : Matrix (Fin n) (Fin q) ℝ) (U_W : Matrix (Fin n) (Fin ℓ) ℝ)
    (U_X : Matrix (Fin n) (Fin k) ℝ) (A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ)
    (A_R : Matrix (Fin k) (Fin k) ℝ) (c : ℝ) :
    0 ≤ weightingBiasNoiseTerm X H_X W H_W U_W U_X A_L A_R c := by
  rw [weightingBiasNoiseTerm_def]
  have h1 := nsr_nonneg X H_X k; have h2 := nsr_nonneg W H_W ℓ; positivity

theorem remainingMismatchTerm_nonneg {n p q k ℓ : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (W : Matrix (Fin n) (Fin q) ℝ) (DX : Matrix.CompactSVD n p k)
    (DW : Matrix.CompactSVD n q ℓ) (A_R : Matrix (Fin k) (Fin k) ℝ) :
    0 ≤ remainingMismatchTerm X W DX DW A_R := by
  rw [remainingMismatchTerm_def]; positivity

/-! ### 2. Diagonal Singular Values, Row-Space Invariance, and Theorem 2 -/

/-- Singular values of a nonnegative antitone diagonal matrix coincide with its diagonal entries. -/
theorem singularValue_diagonal_of_antitone {r : ℕ} {d : Fin r → ℝ}
    (hnn : ∀ i, 0 ≤ d i) (hant : Antitone d) (i : Fin r) :
    (Matrix.diagonal d).singularValue i.1 = d i := by
  let D₀ : Matrix.CompactSVD r r r := ⟨1, d, 1⟩
  have hD₀ : D₀.IsCompactSVD (Matrix.diagonal d) := by
    rw [Matrix.CompactSVD.isCompactSVD_iff]; simp [D₀, Matrix.CompactSVD.eval_def, hnn]
  have hord : (D₀.castRank (Nat.min_self r).symm).IsOrderedThinSVD (Matrix.diagonal d) := by
    rw [Matrix.CompactSVD.isOrderedThinSVD_iff]
    exact ⟨hD₀.castRank _, fun a b hab ↦ by rw [Matrix.CompactSVD.castRank_s]; exact hant hab⟩
  have heq := hord.singularValues_eq ⟨i.1, by simp [i.2]⟩
  rw [Matrix.CompactSVD.castRank_s] at heq
  rw [Matrix.singularValue_def]; simpa [D₀] using heq.symm

/-- Singular values of a nonnegative monotone diagonal matrix equal its reversed diagonal
entries. -/
theorem singularValue_diagonal_of_monotone {r : ℕ} {d : Fin r → ℝ}
    (hnn : ∀ i, 0 ≤ d i) (hmono : Monotone d) (i : Fin r) :
    (Matrix.diagonal d).singularValue i.1 = d i.rev := by
  let P : Matrix (Fin r) (Fin r) ℝ := (1 : Matrix (Fin r) (Fin r) ℝ).submatrix id Fin.rev
  have hP_ortho : P.IsOrthonormalCols := by
    rw [Matrix.isOrthonormalCols_iff]; ext a b
    simp [P, Matrix.mul_apply, Matrix.one_apply, Fin.rev_inj]
  have hconj : P * Matrix.diagonal (fun j : Fin r ↦ d j.rev) * Pᵀ = Matrix.diagonal d := by
    ext a b
    simp only [P, Matrix.mul_apply, Matrix.submatrix_apply, id_eq, Matrix.transpose_apply,
      Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hab : a = b
    · subst hab; rw [Finset.sum_eq_single a.rev]
      · simp
      · intro j _ hj; simp [show a ≠ j.rev from fun h ↦ hj (by simpa using congrArg Fin.rev h.symm)]
      · simp
    · simp only [hab, ↓reduceIte]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases haj : a = j.rev
      · subst haj; simp [show b ≠ j.rev from hab ∘ Eq.symm]
      · simp [haj]
  have hant : Antitone (fun j : Fin r ↦ d j.rev) := fun a b hab ↦ hmono (Fin.rev_le_rev.mpr hab)
  rw [← hconj, hP_ortho.singularValue_mul_transpose_right, hP_ortho.singularValue_mul_left,
    singularValue_diagonal_of_antitone (fun j ↦ hnn j.rev) hant i]

private theorem isUnit_det_of_pos_diag {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (h : ∃ d : Fin r → ℝ, (∀ i, 0 < d i) ∧ A = Matrix.diagonal d) : IsUnit A.det := by
  rcases h with ⟨d, hd, rfl⟩
  rw [Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hd i).ne'

private theorem rank_pos_diag {r : ℕ} {A : Matrix (Fin r) (Fin r) ℝ}
    (h : ∃ d : Fin r → ℝ, (∀ i, 0 < d i) ∧ A = Matrix.diagonal d) : A.rank = r := by
  have hdet := isUnit_det_of_pos_diag h
  have hinj : Function.Injective A.mulVec := fun x y hxy ↦ by
    simpa [Matrix.mulVec_mulVec, A.nonsing_inv_mul hdet] using congrArg (A⁻¹.mulVec) hxy
  simpa using A.rank_eq_card_iff_mulVec_injective.mpr hinj

private theorem posDiagWeights_singularValues_pos {ℓ k : ℕ}
    {A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ} {A_R : Matrix (Fin k) (Fin k) ℝ}
    (hk : 1 ≤ k) (hkℓ : k ≤ ℓ) (hweights : IsPosDiagWeights A_L A_R) :
    0 < A_L.singularValue (ℓ - 1) ∧ 0 < A_R.singularValue (k - 1) ∧
    0 < A_L.singularValue 0 ∧ 0 < Matrix.spectralNorm A_L := by
  rcases isPosDiagWeights_iff.mp hweights with ⟨hL, hR⟩
  have hℓ : 1 ≤ ℓ := hk.trans hkℓ
  have hAL_rank : A_L.rank = ℓ := rank_pos_diag hL
  have hAR_rank : A_R.rank = k := rank_pos_diag hR
  have hAL_min : 0 < A_L.singularValue (ℓ - 1) := Matrix.singularValue_pos_of_lt_rank (by omega)
  have hAR_min : 0 < A_R.singularValue (k - 1) := Matrix.singularValue_pos_of_lt_rank (by omega)
  have hAL_max : 0 < A_L.singularValue 0 :=
    lt_of_lt_of_le hAL_min (A_L.singularValue_antitone (Nat.zero_le _))
  exact ⟨hAL_min, hAR_min, hAL_max, Matrix.singularValue_zero_eq_spectralNorm A_L ▸ hAL_max⟩

private theorem rankCompactSVD_diag_spectra {n p q k ℓ : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} {W : Matrix (Fin n) (Fin q) ℝ}
    {DX : Matrix.CompactSVD n p k} {DW : Matrix.CompactSVD n q ℓ}
    (hk : 1 ≤ k) (hkℓ : k ≤ ℓ) (hDX : IsRankCompactSVD DX X) (hDW : IsRankCompactSVD DW W) :
    Matrix.spectralNorm (Matrix.diagonal DX.s) = X.singularValue 0 ∧
    (Matrix.diagonal DX.s).singularValue (k - 1) = X.singularValue (k - 1) ∧
    Matrix.spectralNorm (Matrix.diagonal (fun i ↦ (DW.s i)⁻¹)) = (W.singularValue (ℓ - 1))⁻¹ ∧
    (Matrix.diagonal (fun i ↦ (DW.s i)⁻¹)).singularValue (ℓ - 1) = (W.singularValue 0)⁻¹ ∧
    0 < W.singularValue (ℓ - 1) ∧ 0 < W.singularValue 0 := by
  have hℓ : 1 ≤ ℓ := hk.trans hkℓ
  have hmono : Monotone (fun i ↦ (DW.s i)⁻¹) := fun a b hab ↦
    inv_anti₀ (hDW.s_pos b) (hDW.antitone_s hab)
  have hW_min : 0 < W.singularValue (ℓ - 1) := by
    have h := hDW.s_pos ⟨ℓ - 1, by omega⟩; rwa [hDW.s_eq_singularValue ⟨ℓ - 1, by omega⟩] at h
  have hW0 : 0 < W.singularValue 0 := by
    have h := hDW.s_pos ⟨0, hℓ⟩; rwa [hDW.s_eq_singularValue ⟨0, hℓ⟩] at h
  refine ⟨?_, ?_, ?_, ?_, hW_min, hW0⟩
  · rw [← Matrix.singularValue_zero_eq_spectralNorm,
      singularValue_diagonal_of_antitone (fun i ↦ (hDX.s_pos i).le) hDX.antitone_s ⟨0, hk⟩,
      hDX.s_eq_singularValue ⟨0, hk⟩]
  · rw [← hDX.s_eq_singularValue ⟨k - 1, by omega⟩]
    exact singularValue_diagonal_of_antitone (fun i ↦ (hDX.s_pos i).le) hDX.antitone_s
      ⟨k - 1, by omega⟩
  · rw [← Matrix.singularValue_zero_eq_spectralNorm,
      singularValue_diagonal_of_monotone (fun i ↦ inv_nonneg.mpr (hDW.s_pos i).le) hmono ⟨0, hℓ⟩,
      show (⟨0, hℓ⟩ : Fin ℓ).rev = ⟨ℓ - 1, by omega⟩ by ext; simp [Fin.rev],
      hDW.s_eq_singularValue ⟨ℓ - 1, by omega⟩]
  · have h := singularValue_diagonal_of_monotone (fun i ↦ inv_nonneg.mpr (hDW.s_pos i).le) hmono
      ⟨ℓ - 1, by omega⟩
    rwa [show (⟨ℓ - 1, by omega⟩ : Fin ℓ).rev = ⟨0, hℓ⟩ by ext; simp [Fin.rev]; omega,
      hDW.s_eq_singularValue ⟨0, hℓ⟩] at h

/-- Left-multiplying a matrix $M \in \mathbb{R}^{\ell \times k}$ by an invertible matrix
$G \in \mathbb{R}^{\ell \times \ell}$ preserves its row-space orthogonal projector
(`A_proofs.tex:322-323`). -/
theorem rowProj_mul_left_of_isUnit {ℓ k : ℕ} {G : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    (hG : IsUnit G.det) (M : Matrix (Fin ℓ) (Fin k) ℝ) : rowProj (G * M) = rowProj M := by
  have hMP₁ : M * rowProj (G * M) = M := by
    calc M * rowProj (G * M) = (G⁻¹ * G) * M * rowProj (G * M) := by
          rw [G.nonsing_inv_mul hG, Matrix.one_mul]
      _ = G⁻¹ * ((G * M) * rowProj (G * M)) := by simp only [Matrix.mul_assoc]
      _ = (G⁻¹ * G) * M := by rw [self_mul_rowProj, Matrix.mul_assoc]
      _ = M := by rw [G.nonsing_inv_mul hG, Matrix.one_mul]
  have hP₂P₁ : rowProj M * rowProj (G * M) = rowProj M := by
    rw [rowProj_def M, Matrix.mul_assoc, hMP₁]
  have hP₁P₂ : rowProj (G * M) * rowProj M = rowProj (G * M) := by
    rw [rowProj_def (G * M), Matrix.mul_assoc, Matrix.mul_assoc, self_mul_rowProj]
  calc rowProj (G * M) = rowProj (G * M) * rowProj M := hP₁P₂.symm
    _ = (rowProj M * rowProj (G * M))ᵀ := by
        rw [Matrix.transpose_mul, rowProj_transpose, rowProj_transpose]
    _ = rowProj M := by rw [hP₂P₁, rowProj_transpose]

/-- Under positive definite diagonal weights $(A_L, A_R)$, $\Delta(A_L, A_R)$ has the same rank as
the subspace overlap $\widetilde{U}_\ell^\top U_k$. -/
theorem weightedCorr_rank_eq_subspaceOverlap_rank {n ℓ k : ℕ}
    (U_W : Matrix (Fin n) (Fin ℓ) ℝ) (U_X : Matrix (Fin n) (Fin k) ℝ)
    {A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ} {A_R : Matrix (Fin k) (Fin k) ℝ}
    (hweights : IsPosDiagWeights A_L A_R) :
    (weightedCorr U_W U_X A_L A_R).rank = (U_Wᵀ * U_X).rank := by
  rcases isPosDiagWeights_iff.mp hweights with ⟨hL, hR⟩
  have hdetL := isUnit_det_of_pos_diag hL; have hdetR := isUnit_det_of_pos_diag hR
  rw [weightedCorr_def]
  have h1 := (Matrix.rank_mul_le_left (A_L * (U_Wᵀ * U_X)) A_R).trans
    (Matrix.rank_mul_le_right A_L (U_Wᵀ * U_X))
  have heq : A_L⁻¹ * (A_L * (U_Wᵀ * U_X) * A_R) * A_R⁻¹ = U_Wᵀ * U_X := by
    calc A_L⁻¹ * (A_L * (U_Wᵀ * U_X) * A_R) * A_R⁻¹
        = (A_L⁻¹ * A_L) * (U_Wᵀ * U_X) * (A_R * A_R⁻¹) := by simp only [Matrix.mul_assoc]
      _ = U_Wᵀ * U_X := by
          rw [A_L.nonsing_inv_mul hdetL, A_R.mul_nonsing_inv hdetR, Matrix.one_mul, Matrix.mul_one]
  have h2 : (U_Wᵀ * U_X).rank ≤ (A_L * (U_Wᵀ * U_X) * A_R).rank := by
    nth_rw 1 [← heq]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  omega

/-- When $\widetilde{U}_\ell^\top U_k$ has full column rank $k$ and $(A_L, A_R)$ are positive
definite diagonal weights, $\Pi_{\mathrm{null}} = 0$. -/
theorem piNull_weightedCorr_eq_zero_of_rank_eq {n p ℓ k : ℕ}
    (U_W : Matrix (Fin n) (Fin ℓ) ℝ) (U_X : Matrix (Fin n) (Fin k) ℝ)
    (V_X : Matrix (Fin p) (Fin k) ℝ) {A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    {A_R : Matrix (Fin k) (Fin k) ℝ} (hweights : IsPosDiagWeights A_L A_R)
    (hrank : (U_Wᵀ * U_X).rank = k) : piNull V_X (weightedCorr U_W U_X A_L A_R) = 0 := by
  have hΔ : (weightedCorr U_W U_X A_L A_R).rank = k := by
    rw [weightedCorr_rank_eq_subspaceOverlap_rank U_W U_X hweights, hrank]
  rw [piNull_def, rowProj_eq_one_of_rank_eq hΔ, sub_self, Matrix.mul_zero, Matrix.zero_mul]

/-- Every singular value (canonical correlation) of $\widetilde{U}^\top U$ for orthonormal-column
matrices $\widetilde{U}, U$ lies in $[0, 1]$. -/
theorem singularValue_subspaceOverlap_le_one {n ℓ k : ℕ}
    {U_W : Matrix (Fin n) (Fin ℓ) ℝ} {U_X : Matrix (Fin n) (Fin k) ℝ}
    (hUW : U_W.IsOrthonormalCols) (hUX : U_X.IsOrthonormalCols) (i : ℕ) :
    (U_Wᵀ * U_X).singularValue i ≤ 1 := by
  calc (U_Wᵀ * U_X).singularValue i
      ≤ (U_Wᵀ * U_X).singularValue 0 := (U_Wᵀ * U_X).singularValue_antitone (Nat.zero_le i)
    _ ≤ Matrix.spectralNorm U_Wᵀ * Matrix.spectralNorm U_X := by
        rw [Matrix.singularValue_zero_eq_spectralNorm]; exact Matrix.spectralNorm_mul_le _ _
    _ ≤ 1 * 1 := by
        rw [Matrix.spectralNorm_transpose]
        exact mul_le_mul hUW.spectralNorm_le_one hUX.spectralNorm_le_one
          (Matrix.spectralNorm_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- Gauge-invariant Weyl perturbation bound for canonical correlations: the $i$-th singular value
of $\widetilde{U}^\top U$ changes by at most the sum of the column-space projector gaps. -/
theorem abs_singularValue_subspaceOverlap_sub_le {n ℓ k : ℕ}
    {U_W U_What : Matrix (Fin n) (Fin ℓ) ℝ} {U_X U_Xhat : Matrix (Fin n) (Fin k) ℝ}
    (hUW : U_W.IsOrthonormalCols) (hUWhat : U_What.IsOrthonormalCols)
    (hUX : U_X.IsOrthonormalCols) (hUXhat : U_Xhat.IsOrthonormalCols) (i : ℕ) :
    |(U_Wᵀ * U_X).singularValue i - (U_Whatᵀ * U_Xhat).singularValue i| ≤
      Matrix.spectralNorm (U_W * U_Wᵀ - U_What * U_Whatᵀ) +
        Matrix.spectralNorm (U_X * U_Xᵀ - U_Xhat * U_Xhatᵀ) := by
  have hs₁ : (U_Wᵀ * U_X).singularValue i = ((U_W * U_Wᵀ) * (U_X * U_Xᵀ)).singularValue i := by
    rw [show (U_W * U_Wᵀ) * (U_X * U_Xᵀ) = U_W * (U_Wᵀ * U_X) * U_Xᵀ by simp [Matrix.mul_assoc],
      hUX.singularValue_mul_transpose_right, hUW.singularValue_mul_left]
  have hs₂ : (U_Whatᵀ * U_Xhat).singularValue i =
      ((U_What * U_Whatᵀ) * (U_Xhat * U_Xhatᵀ)).singularValue i := by
    rw [show (U_What * U_Whatᵀ) * (U_Xhat * U_Xhatᵀ) = U_What * (U_Whatᵀ * U_Xhat) * U_Xhatᵀ by
        simp [Matrix.mul_assoc],
      hUXhat.singularValue_mul_transpose_right, hUWhat.singularValue_mul_left]
  rw [hs₁, hs₂]
  have hsplit : (U_W * U_Wᵀ) * (U_X * U_Xᵀ) - (U_What * U_Whatᵀ) * (U_Xhat * U_Xhatᵀ) =
      (U_W * U_Wᵀ - U_What * U_Whatᵀ) * (U_X * U_Xᵀ) +
        (U_What * U_Whatᵀ) * (U_X * U_Xᵀ - U_Xhat * U_Xhatᵀ) := by
    simp only [Matrix.sub_mul, Matrix.mul_sub]; abel
  refine (Matrix.abs_singularValue_sub_le _ _ i).trans ?_
  rw [hsplit]
  refine (Matrix.spectralNorm_add_le _ _).trans
    ((add_le_add (Matrix.spectralNorm_mul_le _ _) (Matrix.spectralNorm_mul_le _ _)).trans ?_)
  linarith [mul_le_mul_of_nonneg_left hUX.spectralNorm_mul_transpose_self_le_one
    (Matrix.spectralNorm_nonneg (U_W * U_Wᵀ - U_What * U_Whatᵀ)),
    mul_le_mul_of_nonneg_right hUWhat.spectralNorm_mul_transpose_self_le_one
    (Matrix.spectralNorm_nonneg (U_X * U_Xᵀ - U_Xhat * U_Xhatᵀ))]

private theorem overlap_singularValue_pert_le {n p q k ℓ : ℕ}
    {X H_X : Matrix (Fin n) (Fin p) ℝ} {W H_W : Matrix (Fin n) (Fin q) ℝ}
    {DX DXhat : Matrix.CompactSVD n p k} {DW DWhat : Matrix.CompactSVD n q ℓ}
    (hlr : IsLowRankIVPair X W k ℓ) (hDX : IsRankCompactSVD DX X)
    (hDW : IsRankCompactSVD DW W) (hZX : IsTruncatedCompactSVD DXhat (X + H_X))
    (hZW : IsTruncatedCompactSVD DWhat (W + H_W)) (i : ℕ) :
    |(DW.Uᵀ * DX.U).singularValue i - (DWhat.Uᵀ * DXhat.U).singularValue i| ≤
      2 * (Matrix.spectralNorm H_W / W.singularValue (ℓ - 1) +
        Matrix.spectralNorm H_X / X.singularValue (k - 1)) := by
  rcases isLowRankIVPair_iff.mp hlr with ⟨hk, hkℓ, _, _, hXrank, hWrank⟩
  have hUW : Matrix.spectralNorm (DW.U * DW.Uᵀ - DWhat.U * DWhat.Uᵀ) ≤
      2 * (Matrix.spectralNorm H_W / W.singularValue (ℓ - 1)) := by
    simpa [add_sub_cancel_left, mul_div_assoc] using
      Matrix.spectralNorm_proj_sub_le_two_mul_div (hk.trans hkℓ) hWrank
        hDW.isTopLeftSingularBasis_U hZW.isTopLeftSingularBasis_U
  have hUX : Matrix.spectralNorm (DX.U * DX.Uᵀ - DXhat.U * DXhat.Uᵀ) ≤
      2 * (Matrix.spectralNorm H_X / X.singularValue (k - 1)) := by
    simpa [add_sub_cancel_left, mul_div_assoc] using
      Matrix.spectralNorm_proj_sub_le_two_mul_div hk hXrank
        hDX.isTopLeftSingularBasis_U hZX.isTopLeftSingularBasis_U
  have hweyl := abs_singularValue_subspaceOverlap_sub_le
    hDW.isOrthonormalCols_U hZW.isOrthonormalCols_U
    hDX.isOrthonormalCols_U hZX.isOrthonormalCols_U i
  linarith

/-- Exact condition-number rewriting identities from the proof of Theorem 2
(`A_proofs.tex:333-335`). -/
theorem appendix_remaining_perturbation_identities {n p q k ℓ : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} (H_X : Matrix (Fin n) (Fin p) ℝ)
    {W : Matrix (Fin n) (Fin q) ℝ} (H_W : Matrix (Fin n) (Fin q) ℝ)
    {DX : Matrix.CompactSVD n p k} {DW : Matrix.CompactSVD n q ℓ}
    (A_R : Matrix (Fin k) (Fin k) ℝ) (hlr : IsLowRankIVPair X W k ℓ)
    (hDX : IsRankCompactSVD DX X) (hDW : IsRankCompactSVD DW W)
    (hover : HasFullSubspaceOverlap DW.U DX.U) :
    (Matrix.spectralNorm (Matrix.diagonal (fun i ↦ (DW.s i)⁻¹)) *
        Matrix.spectralNorm (Matrix.diagonal DX.s) *
        (Matrix.spectralNorm H_W / W.singularValue (ℓ - 1))) /
      ((genCondNum W X k)⁻¹ * (DW.Uᵀ * DX.U).singularValue (k - 1)) =
      condNum W ℓ * condNum X k * Matrix.spectralNorm H_W /
        ((DW.Uᵀ * DX.U).singularValue (k - 1) * W.singularValue (ℓ - 1)) ∧
    (Matrix.spectralNorm (Matrix.diagonal (fun i ↦ (DW.s i)⁻¹)) *
        Matrix.spectralNorm (Matrix.diagonal DX.s) *
        (Matrix.spectralNorm H_X / X.singularValue (k - 1))) /
      ((genCondNum W X k)⁻¹ * (DW.Uᵀ * DX.U).singularValue (k - 1)) =
      condNum W ℓ * condNum X k * Matrix.spectralNorm H_X /
        ((DW.Uᵀ * DX.U).singularValue (k - 1) * X.singularValue (k - 1)) ∧
    (Matrix.spectralNorm (Matrix.diagonal (fun i ↦ (DW.s i)⁻¹)) *
        Matrix.spectralNorm (Matrix.diagonal DX.s - A_R)) /
      ((genCondNum W X k)⁻¹ * (DW.Uᵀ * DX.U).singularValue (k - 1)) =
      genCondNum W X k * Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) /
        (W.singularValue (ℓ - 1) * (DW.Uᵀ * DX.U).singularValue (k - 1)) := by
  rcases isLowRankIVPair_iff.mp hlr with ⟨hk, hkℓ, _, _, hXrank, _⟩
  obtain ⟨hDX_norm, _, hDW_inv_norm, _, hW_min_pos, hW_max_pos⟩ :=
    rankCompactSVD_diag_spectra hk hkℓ hDX hDW
  have hX_min_pos : 0 < X.singularValue (k - 1) := Matrix.singularValue_pos_of_lt_rank (by omega)
  have hS_pos : 0 < (DW.Uᵀ * DX.U).singularValue (k - 1) :=
    (hasFullSubspaceOverlap_iff_singularValue_pos hk).mp hover
  rw [hDW_inv_norm, hDX_norm, genCondNum_def, condNum_def, condNum_def]
  refine ⟨?_, ?_, ?_⟩ <;> field_simp [hW_min_pos.ne', hW_max_pos.ne', hX_min_pos.ne', hS_pos.ne']

private theorem spectralNorm_piNull_le_one {p ℓ k : ℕ} {V_k : Matrix (Fin p) (Fin k) ℝ}
    (hVk : V_k.IsOrthonormalCols) (Δ : Matrix (Fin ℓ) (Fin k) ℝ) :
    Matrix.spectralNorm (piNull V_k Δ) ≤ 1 := by
  have hVtV : V_kᵀ * V_k = 1 := Matrix.isOrthonormalCols_iff.mp hVk
  refine spectralNorm_le_one_of_symm_idempotent
    (by rw [piNull_def]; simp [Matrix.transpose_mul, rowProj_transpose, Matrix.mul_assoc]) ?_
  rw [piNull_def]
  have hc : (1 - rowProj Δ) * (1 - rowProj Δ) = 1 - rowProj Δ := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, rowProj_mul_rowProj]; abel
  calc (V_k * (1 - rowProj Δ) * V_kᵀ) * (V_k * (1 - rowProj Δ) * V_kᵀ)
      = V_k * ((1 - rowProj Δ) * (V_kᵀ * V_k) * (1 - rowProj Δ)) * V_kᵀ := by
        simp only [Matrix.mul_assoc]
    _ = V_k * (1 - rowProj Δ) * V_kᵀ := by rw [hVtV, Matrix.mul_one, hc]

/-- In the small-perturbation regime where the subspace projector perturbations are smaller than
the $k$-th canonical correlation of $(W, X)$, $\Pi_{\mathrm{null}}$ vanishes identically. -/
theorem piNull_eq_zero_of_subspace_gap {n p q k ℓ : ℕ}
    {X H_X : Matrix (Fin n) (Fin p) ℝ} {W H_W : Matrix (Fin n) (Fin q) ℝ}
    {DX DXhat : Matrix.CompactSVD n p k} {DW DWhat : Matrix.CompactSVD n q ℓ}
    {A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ} {A_R : Matrix (Fin k) (Fin k) ℝ}
    (hlr : IsLowRankIVPair X W k ℓ) (hDX : IsRankCompactSVD DX X)
    (hDW : IsRankCompactSVD DW W) (hZX : IsTruncatedCompactSVD DXhat (X + H_X))
    (hZW : IsTruncatedCompactSVD DWhat (W + H_W)) (hweights : IsPosDiagWeights A_L A_R)
    (hgap : 2 * (Matrix.spectralNorm H_W / W.singularValue (ℓ - 1) +
        Matrix.spectralNorm H_X / X.singularValue (k - 1)) <
      (DW.Uᵀ * DX.U).singularValue (k - 1)) :
    piNull DXhat.V (weightedCorr DWhat.U DXhat.U A_L A_R) = 0 := by
  have hk := (isLowRankIVPair_iff.mp hlr).1
  have hpert := overlap_singularValue_pert_le hlr hDX hDW hZX hZW (k - 1)
  have hpos : 0 < (DWhat.Uᵀ * DXhat.U).singularValue (k - 1) := by
    linarith [le_abs_self ((DW.Uᵀ * DX.U).singularValue (k - 1) -
      (DWhat.Uᵀ * DXhat.U).singularValue (k - 1))]
  exact piNull_weightedCorr_eq_zero_of_rank_eq DWhat.U DXhat.U DXhat.V hweights
    (hasFullSubspaceOverlap_iff.mp ((hasFullSubspaceOverlap_iff_singularValue_pos hk).mpr hpos))

/-- **Theorem 2** (`\label{thm:2s-ub}`, `4_upper.tex:84-90`, `A_proofs.tex:299-338`):
Nonasymptotic upper bound on the remaining (null-space and orthogonal-rejection) components of the
mean square error for any positive-diagonal left weight $A_L$ and **arbitrary** right weight matrix
$A_R \in \mathbb{R}^{k \times k}$, proved unconditionally via Wedin's subspace perturbation bound on
$\Pi_\perp - \Pi^*_\perp$, the rank dichotomy on $\widetilde{U}_\ell^\top U_k$ and $A_R$, and
Weyl's singular-value inequality on $\Sigma_* - A_R$. -/
theorem remaining_mse_upper_bound {n p q k ℓ : ℕ}
    {X H_X : Matrix (Fin n) (Fin p) ℝ} {W H_W : Matrix (Fin n) (Fin q) ℝ}
    {DX DXhat : Matrix.CompactSVD n p k} {DW DWhat : Matrix.CompactSVD n q ℓ}
    {A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ} (A_R : Matrix (Fin k) (Fin k) ℝ)
    {β₀ βStar : EuclideanSpace ℝ (Fin p)} {B : ℝ}
    (hlr : IsLowRankIVPair X W k ℓ) (hDX : IsRankCompactSVD DX X)
    (hDW : IsRankCompactSVD DW W) (hZX : IsTruncatedCompactSVD DXhat (X + H_X))
    (hZW : IsTruncatedCompactSVD DWhat (W + H_W)) (hover : HasFullSubspaceOverlap DW.U DX.U)
    (hAL : ∃ d : Fin ℓ → ℝ, (∀ i, 0 < d i) ∧ A_L = Matrix.diagonal d)
    (hβ : IsBoundedMinNormTarget X β₀ βStar B) :
    ‖(piNullOracle DX DW -
        piNull DXhat.V (weightedCorr DWhat.U DXhat.U A_L A_R)).toEuclideanLin βStar‖ ^ 2 +
      ‖(piPerpOracle DX - piPerp DXhat.V).toEuclideanLin βStar‖ ^ 2 ≤
      36 * B ^ 2 *
        (((condNum W ℓ * condNum X k / (DW.Uᵀ * DX.U).singularValue (k - 1)) ^ 2) *
            (nsr W H_W ℓ + nsr X H_X k) +
          (genCondNum W X k ^ 2 * Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) ^ 2) /
            (W.singularValue (ℓ - 1) ^ 2 * (DW.Uᵀ * DX.U).singularValue (k - 1) ^ 2)) := by
  rcases isLowRankIVPair_iff.mp hlr with ⟨hk, hkℓ, _, _, hXrank, hWrank⟩
  rcases isBoundedMinNormTarget_iff.mp hβ with ⟨_, _, _, hβnorm⟩
  have hℓ : 1 ≤ ℓ := hk.trans hkℓ
  obtain ⟨_, hDX_min, _, _, hW_min_pos, _⟩ := rankCompactSVD_diag_spectra hk hkℓ hDX hDW
  have hX_min_pos : 0 < X.singularValue (k - 1) := Matrix.singularValue_pos_of_lt_rank (by omega)
  have hS_pos : 0 < (DW.Uᵀ * DX.U).singularValue (k - 1) :=
    (hasFullSubspaceOverlap_iff_singularValue_pos hk).mp hover
  have hS_le1 : (DW.Uᵀ * DX.U).singularValue (k - 1) ≤ 1 :=
    singularValue_subspaceOverlap_le_one hDW.isOrthonormalCols_U hDX.isOrthonormalCols_U (k - 1)
  set κratio := (condNum W ℓ * condNum X k / (DW.Uᵀ * DX.U).singularValue (k - 1)) ^ 2
  have hnsrW := nsr_nonneg W H_W ℓ
  have hnsrX := nsr_nonneg X H_X k
  have hmismatch_nn := remainingMismatchTerm_nonneg X W DX DW A_R
  rw [remainingMismatchTerm_def] at hmismatch_nn
  have hW_cond_ge1 : 1 ≤ condNum W ℓ := by
    rw [condNum_def, one_le_div hW_min_pos]
    exact W.singularValue_antitone (Nat.zero_le _)
  have hX_cond_ge1 : 1 ≤ condNum X k := by
    rw [condNum_def, one_le_div hX_min_pos]
    exact X.singularValue_antitone (Nat.zero_le _)
  have hκratio_ge1 : 1 ≤ κratio := by
    have h1 : 1 ≤ condNum W ℓ * condNum X k / (DW.Uᵀ * DX.U).singularValue (k - 1) := by
      rw [one_le_div hS_pos]
      exact hS_le1.trans (one_le_mul_of_one_le_of_one_le hW_cond_ge1 hX_cond_ge1)
    dsimp [κratio]; exact one_le_pow₀ h1
  have hXt_rank : Xᵀ.rank = k := by rw [Matrix.rank_transpose, hXrank]
  have hV_pert : Matrix.spectralNorm (DX.V * DX.Vᵀ - DXhat.V * DXhat.Vᵀ) ≤
      2 * (Matrix.spectralNorm H_X / X.singularValue (k - 1)) := by
    have h := Matrix.spectralNorm_proj_sub_le_two_mul_div hk hXt_rank
      hDX.isTopLeftSingularBasis_V hZX.isTopLeftSingularBasis_V
    have hsub : (X + H_X)ᵀ - Xᵀ = H_Xᵀ := by rw [Matrix.transpose_add, add_sub_cancel_left]
    rwa [hsub, Matrix.spectralNorm_transpose, Matrix.singularValue_transpose, mul_div_assoc] at h
  have hperp : ‖(piPerpOracle DX - piPerp DXhat.V).toEuclideanLin βStar‖ ^ 2 ≤
      4 * B ^ 2 * κratio * (nsr W H_W ℓ + nsr X H_X k) := by
    have hdiff : piPerpOracle DX - piPerp DXhat.V = -(DX.V * DX.Vᵀ - DXhat.V * DXhat.Vᵀ) := by
      rw [piPerpOracle_def, piPerp_def]; abel
    have hnorm : ‖(piPerpOracle DX - piPerp DXhat.V).toEuclideanLin βStar‖ ≤
        2 * (Matrix.spectralNorm H_X / X.singularValue (k - 1)) * B := by
      refine (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans ?_
      rw [hdiff, Matrix.spectralNorm_neg]
      exact mul_le_mul hV_pert hβnorm (norm_nonneg _)
        (mul_nonneg zero_le_two (div_nonneg (Matrix.spectralNorm_nonneg _) hX_min_pos.le))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hperp0 : ‖(piPerpOracle DX - piPerp DXhat.V).toEuclideanLin βStar‖ ^ 2 ≤
        4 * B ^ 2 * nsr X H_X k := by
      rw [nsr_def]
      linarith [show (2 * (Matrix.spectralNorm H_X / X.singularValue (k - 1)) * B) ^ 2 =
        4 * B ^ 2 * (Matrix.spectralNorm H_X / X.singularValue (k - 1)) ^ 2 by ring]
    have hnsr_le : nsr X H_X k ≤ κratio * (nsr W H_W ℓ + nsr X H_X k) :=
      (le_add_of_nonneg_left hnsrW).trans
        (le_mul_of_one_le_left (add_nonneg hnsrW hnsrX) hκratio_ge1)
    exact (hperp0.trans (mul_le_mul_of_nonneg_left hnsr_le
      (by positivity : 0 ≤ 4 * B ^ 2))).trans_eq (by ring)
  set Δ := weightedCorr DWhat.U DXhat.U A_L A_R
  have hnull_le_B2 :
      ‖(piNullOracle DX DW - piNull DXhat.V Δ).toEuclideanLin βStar‖ ^ 2 ≤ B ^ 2 := by
    rw [piNullOracle_eq_zero DW hDX hover, zero_sub, map_neg, LinearMap.neg_apply, norm_neg]
    have hnorm : ‖(piNull DXhat.V Δ).toEuclideanLin βStar‖ ≤ B := by
      refine (Matrix.norm_toEuclideanLin_le_spectralNorm _ _).trans ?_
      exact (mul_le_mul (spectralNorm_piNull_le_one hZX.isOrthonormalCols_V Δ) hβnorm
        (norm_nonneg _) zero_le_one).trans_eq (one_mul B)
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  by_cases hM_rank : (DWhat.Uᵀ * DXhat.U).rank = k
  · by_cases hR_rank : A_R.rank = k
    · have hΔ_rank : Δ.rank = k := by
        have hdetL := isUnit_det_of_pos_diag hAL
        have hinjL : Function.Injective A_L.mulVec := fun x y hxy ↦ by
          simpa [Matrix.mulVec_mulVec, A_L.nonsing_inv_mul hdetL] using
            congrArg A_L⁻¹.mulVec hxy
        have hinjM : Function.Injective (DWhat.Uᵀ * DXhat.U).mulVec :=
          (DWhat.Uᵀ * DXhat.U).rank_eq_card_iff_mulVec_injective.mp (by simpa using hM_rank)
        have hinjR : Function.Injective A_R.mulVec :=
          A_R.rank_eq_card_iff_mulVec_injective.mp (by simpa using hR_rank)
        have hinjΔ : Function.Injective Δ.mulVec := by
          have heq : Δ.mulVec =
              fun x ↦ A_L.mulVec ((DWhat.Uᵀ * DXhat.U).mulVec (A_R.mulVec x)) := by
            funext x; dsimp [Δ]
            rw [weightedCorr_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
          rw [heq]; exact hinjL.comp (hinjM.comp hinjR)
        simpa using Δ.rank_eq_card_iff_mulVec_injective.mpr hinjΔ
      have hnull0 : piNull DXhat.V Δ = 0 := by
        rw [piNull_def, rowProj_eq_one_of_rank_eq hΔ_rank, sub_self, Matrix.mul_zero,
          Matrix.zero_mul]
      rw [piNullOracle_eq_zero DW hDX hover, hnull0, sub_self, map_zero, LinearMap.zero_apply,
        norm_zero, zero_pow two_ne_zero, zero_add]
      have hrhs_nn : 0 ≤ B ^ 2 * κratio * (nsr W H_W ℓ + nsr X H_X k) := by positivity
      linarith [mul_nonneg (by positivity : 0 ≤ 36 * B ^ 2) hmismatch_nn]
    · have hR_lt : A_R.rank < k := lt_of_le_of_ne (by simpa using A_R.rank_le_width) hR_rank
      have hR_sv : A_R.singularValue (k - 1) = 0 :=
        Matrix.singularValue_eq_zero_of_rank_le (by omega)
      have hweyl := Matrix.abs_singularValue_sub_le (Matrix.diagonal DX.s) A_R (k - 1)
      rw [hDX_min, hR_sv, sub_zero, abs_of_pos hX_min_pos] at hweyl
      have hmis_ge1 : 1 ≤
          (genCondNum W X k ^ 2 * Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) ^ 2) /
            (W.singularValue (ℓ - 1) ^ 2 * (DW.Uᵀ * DX.U).singularValue (k - 1) ^ 2) := by
        rw [genCondNum_def,
          one_le_div (mul_pos (sq_pos_of_pos hW_min_pos) (sq_pos_of_pos hS_pos)),
          div_pow, div_mul_eq_mul_div, le_div_iff₀ (sq_pos_of_pos hX_min_pos)]
        have hW_le : W.singularValue (ℓ - 1) ≤ W.singularValue 0 :=
          W.singularValue_antitone (Nat.zero_le _)
        have hWS_sq : W.singularValue (ℓ - 1) ^ 2 * (DW.Uᵀ * DX.U).singularValue (k - 1) ^ 2 ≤
            W.singularValue 0 ^ 2 * 1 :=
          mul_le_mul (pow_le_pow_left₀ hW_min_pos.le hW_le 2)
            ((pow_le_pow_left₀ hS_pos.le hS_le1 2).trans_eq (one_pow 2))
            (sq_nonneg _) (sq_nonneg _)
        have hX_sq : X.singularValue (k - 1) ^ 2 ≤
            Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) ^ 2 :=
          pow_le_pow_left₀ hX_min_pos.le hweyl 2
        exact (mul_le_mul hWS_sq hX_sq (sq_nonneg _) (by positivity)).trans_eq (by ring)
      have hnull_le : ‖(piNullOracle DX DW - piNull DXhat.V Δ).toEuclideanLin βStar‖ ^ 2 ≤
          B ^ 2 *
            ((genCondNum W X k ^ 2 * Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) ^ 2) /
              (W.singularValue (ℓ - 1) ^ 2 * (DW.Uᵀ * DX.U).singularValue (k - 1) ^ 2)) :=
        hnull_le_B2.trans (le_mul_of_one_le_right (sq_nonneg B) hmis_ge1)
      have hrhs_nn1 : 0 ≤ B ^ 2 * κratio * (nsr W H_W ℓ + nsr X H_X k) := by positivity
      have hrhs_nn2 : 0 ≤ B ^ 2 *
          ((genCondNum W X k ^ 2 * Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) ^ 2) /
            (W.singularValue (ℓ - 1) ^ 2 * (DW.Uᵀ * DX.U).singularValue (k - 1) ^ 2)) := by
        positivity
      linarith
  · have hM_lt : (DWhat.Uᵀ * DXhat.U).rank < k :=
      lt_of_le_of_ne (by simpa using (DWhat.Uᵀ * DXhat.U).rank_le_width) hM_rank
    have hM_sv : (DWhat.Uᵀ * DXhat.U).singularValue (k - 1) = 0 :=
      Matrix.singularValue_eq_zero_of_rank_le (by omega)
    have hpert := overlap_singularValue_pert_le hlr hDX hDW hZX hZW (k - 1)
    rw [hM_sv, sub_zero, abs_of_pos hS_pos] at hpert
    set tW := Matrix.spectralNorm H_W / W.singularValue (ℓ - 1)
    set tX := Matrix.spectralNorm H_X / X.singularValue (k - 1)
    have hS_sq :
        (DW.Uᵀ * DX.U).singularValue (k - 1) ^ 2 ≤ 8 * (nsr W H_W ℓ + nsr X H_X k) := by
      have hsq := pow_le_pow_left₀ hS_pos.le hpert 2
      have h8 : (2 * (tW + tX)) ^ 2 ≤ 8 * (tW ^ 2 + tX ^ 2) := by nlinarith [sq_nonneg (tW - tX)]
      simpa [nsr_def] using hsq.trans h8
    have hone_le_8 : 1 ≤ 8 * κratio * (nsr W H_W ℓ + nsr X H_X k) := by
      have hcond_sq : 1 ≤ (condNum W ℓ * condNum X k) ^ 2 :=
        one_le_pow₀ (one_le_mul_of_one_le_of_one_le hW_cond_ge1 hX_cond_ge1)
      have hm := mul_le_mul hcond_sq hS_sq (sq_nonneg _) (by positivity)
      rw [one_mul] at hm
      dsimp [κratio]
      rw [div_pow, show 8 * ((condNum W ℓ * condNum X k) ^ 2 /
          (DW.Uᵀ * DX.U).singularValue (k - 1) ^ 2) * (nsr W H_W ℓ + nsr X H_X k) =
        ((condNum W ℓ * condNum X k) ^ 2 * (8 * (nsr W H_W ℓ + nsr X H_X k))) /
          (DW.Uᵀ * DX.U).singularValue (k - 1) ^ 2 by ring,
        one_le_div (sq_pos_of_pos hS_pos)]
      exact hm
    have hnull_le : ‖(piNullOracle DX DW - piNull DXhat.V Δ).toEuclideanLin βStar‖ ^ 2 ≤
        8 * B ^ 2 * κratio * (nsr W H_W ℓ + nsr X H_X k) :=
      hnull_le_B2.trans ((le_mul_of_one_le_right (sq_nonneg B) hone_le_8).trans_eq (by ring))
    have hrhs_nn1 : 0 ≤ B ^ 2 * κratio * (nsr W H_W ℓ + nsr X H_X k) := by positivity
    linarith [mul_nonneg (by positivity : 0 ≤ 36 * B ^ 2) hmismatch_nn]

/-! ### 3. Corollary A.1: Projected Error Bound Dominates Remaining Error Bound -/

/-- **Corollary A.1 (Overlap-Ratio Form)** (`\label{cor:projected-dominated}`,
`A_proofs.tex:342-368`): Under `HasDominantWeightConditioning` and positive empirical overlap
$\sigma_k(\widetilde{U}_\ell^\top U_k) > 0$, the projected weighting-bias mismatch and noise terms
of Theorem 1 dominate the corresponding remaining-error terms of Theorem 2 with explicit factor
$\bigl(C_6 \, \sigma_k(\widetilde{U}_\ell^\top U_k) / \sigma_k(\widetilde{U}_*^\top U_*)\bigr)^2$.
-/
theorem projected_dominates_remaining {n p q k ℓ : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} (H_X : Matrix (Fin n) (Fin p) ℝ)
    {W : Matrix (Fin n) (Fin q) ℝ} (H_W : Matrix (Fin n) (Fin q) ℝ)
    {DX DXhat : Matrix.CompactSVD n p k} {DW DWhat : Matrix.CompactSVD n q ℓ}
    {A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ} {A_R : Matrix (Fin k) (Fin k) ℝ} {c C₆ : ℝ}
    (hlr : IsLowRankIVPair X W k ℓ) (hweights : IsPosDiagWeights A_L A_R)
    (hdom : HasDominantWeightConditioning X W A_L A_R c C₆)
    (hover : HasFullSubspaceOverlap DW.U DX.U)
    (hShat_pos : 0 < (DWhat.Uᵀ * DXhat.U).singularValue (k - 1)) :
    let ratio := C₆ * ((DWhat.Uᵀ * DXhat.U).singularValue (k - 1) /
      (DW.Uᵀ * DX.U).singularValue (k - 1))
    remainingMismatchTerm X W DX DW A_R ≤
      ratio ^ 2 * weightingBiasMismatchTerm X DX DWhat.U DXhat.U A_L A_R c ∧
    remainingNoiseTerm X H_X W H_W DX DW ≤
      ratio ^ 2 * weightingBiasNoiseTerm X H_X W H_W DWhat.U DXhat.U A_L A_R c ∧
    remainingNoiseTerm X H_X W H_W DX DW + remainingMismatchTerm X W DX DW A_R ≤
      ratio ^ 2 * weightingBiasTerm X H_X W H_W DX DWhat.U DXhat.U A_L A_R c := by
  intro ratio
  rcases isLowRankIVPair_iff.mp hlr with ⟨hk, hkℓ, _, _, hXrank, hWrank⟩
  obtain ⟨hAL_min, hAR_min, _, hAL_pos⟩ := posDiagWeights_singularValues_pos hk hkℓ hweights
  rcases hasDominantWeightConditioning_iff.mp hdom with ⟨hc_pos, hC₆_pos, hcond_le⟩
  have hℓ : 1 ≤ ℓ := hk.trans hkℓ
  have hW_min_pos : 0 < W.singularValue (ℓ - 1) := Matrix.singularValue_pos_of_lt_rank (by omega)
  have hX_min_pos : 0 < X.singularValue (k - 1) := Matrix.singularValue_pos_of_lt_rank (by omega)
  have hS_pos : 0 < (DW.Uᵀ * DX.U).singularValue (k - 1) :=
    (hasFullSubspaceOverlap_iff_singularValue_pos hk).mp hover
  have hinv_S : ((DW.Uᵀ * DX.U).singularValue (k - 1))⁻¹ =
      ((DWhat.Uᵀ * DXhat.U).singularValue (k - 1) / (DW.Uᵀ * DX.U).singularValue (k - 1)) /
        (DWhat.Uᵀ * DXhat.U).singularValue (k - 1) := by
    field_simp [hS_pos.ne', hShat_pos.ne']
  rw [condNum_def A_L ℓ, Matrix.singularValue_zero_eq_spectralNorm, div_div] at hcond_le
  set d_sqrt := c * (DWhat.Uᵀ * DXhat.U).singularValue (k - 1) *
    A_L.singularValue (ℓ - 1) * A_R.singularValue (k - 1)
  have hW_cond_nn : 0 ≤ condNum W ℓ := by
    rw [condNum_def]; exact div_nonneg (W.singularValue_nonneg 0) hW_min_pos.le
  have hcore_nn : 0 ≤ (condNum W ℓ / X.singularValue (k - 1)) /
      (DW.Uᵀ * DX.U).singularValue (k - 1) :=
    div_nonneg (div_nonneg hW_cond_nn hX_min_pos.le) hS_pos.le
  have hcore : (condNum W ℓ / X.singularValue (k - 1)) / (DW.Uᵀ * DX.U).singularValue (k - 1) ≤
      ratio * (Matrix.spectralNorm A_L / d_sqrt) := by
    rw [div_eq_mul_inv, hinv_S]
    exact (mul_le_mul_of_nonneg_right hcond_le (by positivity)).trans_eq
      (by dsimp [ratio, d_sqrt]; ring)
  have hcore_sq :
      ((condNum W ℓ / X.singularValue (k - 1)) / (DW.Uᵀ * DX.U).singularValue (k - 1)) ^ 2 ≤
        ratio ^ 2 * (Matrix.spectralNorm A_L ^ 2 / d_sqrt ^ 2) := by
    convert pow_le_pow_left₀ hcore_nn hcore 2 using 1; ring
  have hd_sq : d_sqrt ^ 2 = c ^ 2 * (DWhat.Uᵀ * DXhat.U).singularValue (k - 1) ^ 2 *
      A_L.singularValue (ℓ - 1) ^ 2 * A_R.singularValue (k - 1) ^ 2 := by dsimp [d_sqrt]; ring
  have h1 : remainingMismatchTerm X W DX DW A_R ≤
      ratio ^ 2 * weightingBiasMismatchTerm X DX DWhat.U DXhat.U A_L A_R c := by
    rw [remainingMismatchTerm_def, weightingBiasMismatchTerm_def, ← hd_sq, add_div, mul_add]
    have hgen : genCondNum W X k ^ 2 /
        (W.singularValue (ℓ - 1) ^ 2 * (DW.Uᵀ * DX.U).singularValue (k - 1) ^ 2) =
        ((condNum W ℓ / X.singularValue (k - 1)) / (DW.Uᵀ * DX.U).singularValue (k - 1)) ^ 2 := by
      rw [genCondNum_def, condNum_def]; field_simp [hW_min_pos.ne', hX_min_pos.ne', hS_pos.ne']
    have hstep := mul_le_mul_of_nonneg_right hcore_sq
      (sq_nonneg (Matrix.spectralNorm (Matrix.diagonal DX.s - A_R)))
    have hextra : 0 ≤ ratio ^ 2 *
        ((Matrix.spectralNorm (1 - A_L) ^ 2 * X.singularValue 0 ^ 2) / d_sqrt ^ 2) := by positivity
    linarith [show (genCondNum W X k ^ 2 * Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) ^ 2) /
          (W.singularValue (ℓ - 1) ^ 2 * (DW.Uᵀ * DX.U).singularValue (k - 1) ^ 2) =
        ((condNum W ℓ / X.singularValue (k - 1)) / (DW.Uᵀ * DX.U).singularValue (k - 1)) ^ 2 *
          Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) ^ 2 by rw [← hgen]; ring,
      show ratio ^ 2 * (Matrix.spectralNorm A_L ^ 2 / d_sqrt ^ 2) *
          Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) ^ 2 =
        ratio ^ 2 * ((Matrix.spectralNorm A_L ^ 2 *
          Matrix.spectralNorm (Matrix.diagonal DX.s - A_R) ^ 2) / d_sqrt ^ 2) by ring]
  have h2 : remainingNoiseTerm X H_X W H_W DX DW ≤
      ratio ^ 2 * weightingBiasNoiseTerm X H_X W H_W DWhat.U DXhat.U A_L A_R c := by
    rw [remainingNoiseTerm_def, weightingBiasNoiseTerm_def, ← hd_sq]
    have hprod : (condNum W ℓ * condNum X k / (DW.Uᵀ * DX.U).singularValue (k - 1)) ^ 2 =
        ((condNum W ℓ / X.singularValue (k - 1)) / (DW.Uᵀ * DX.U).singularValue (k - 1)) ^ 2 *
          X.singularValue 0 ^ 2 := by
      rw [condNum_def X k]; field_simp [hX_min_pos.ne', hS_pos.ne']
    have hstep := mul_le_mul_of_nonneg_right hcore_sq
      (mul_nonneg (add_nonneg (nsr_nonneg W H_W ℓ) (nsr_nonneg X H_X k))
        (sq_nonneg (X.singularValue 0)))
    linarith [show (condNum W ℓ * condNum X k / (DW.Uᵀ * DX.U).singularValue (k - 1)) ^ 2 *
          (nsr W H_W ℓ + nsr X H_X k) =
        ((condNum W ℓ / X.singularValue (k - 1)) / (DW.Uᵀ * DX.U).singularValue (k - 1)) ^ 2 *
          ((nsr W H_W ℓ + nsr X H_X k) * X.singularValue 0 ^ 2) by rw [hprod]; ring,
      show ratio ^ 2 * (Matrix.spectralNorm A_L ^ 2 / d_sqrt ^ 2) *
          ((nsr W H_W ℓ + nsr X H_X k) * X.singularValue 0 ^ 2) =
        ratio ^ 2 * ((Matrix.spectralNorm A_L ^ 2 * (nsr X H_X k + nsr W H_W ℓ) *
          X.singularValue 0 ^ 2) / d_sqrt ^ 2) by ring]
  exact ⟨h1, h2, by rw [weightingBiasTerm_def]; linarith⟩

/-- **Corollary A.1 (Subspace-Gap Perturbation Form)**:
when the Weyl subspace perturbation is at most half the population canonical correlation
$\sigma_k(\widetilde{U}_*^\top U_*)$, both `0 < σ_k(\widetilde{U}_\ell^\top U_k)` and the
constant-$(2 C_6)^2$ dominance over Theorem 2 follow automatically from `hlr` and `hdom`. -/
theorem projected_dominates_remaining_of_subspace_gap {n p q k ℓ : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} (H_X : Matrix (Fin n) (Fin p) ℝ)
    {W : Matrix (Fin n) (Fin q) ℝ} (H_W : Matrix (Fin n) (Fin q) ℝ)
    {DX DXhat : Matrix.CompactSVD n p k} {DW DWhat : Matrix.CompactSVD n q ℓ}
    {A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ} {A_R : Matrix (Fin k) (Fin k) ℝ} {c C₆ : ℝ}
    (hlr : IsLowRankIVPair X W k ℓ) (hDX : IsRankCompactSVD DX X)
    (hDW : IsRankCompactSVD DW W) (hZX : IsTruncatedCompactSVD DXhat (X + H_X))
    (hZW : IsTruncatedCompactSVD DWhat (W + H_W)) (hweights : IsPosDiagWeights A_L A_R)
    (hdom : HasDominantWeightConditioning X W A_L A_R c C₆)
    (hover : HasFullSubspaceOverlap DW.U DX.U)
    (hgap : 2 * (Matrix.spectralNorm H_W / W.singularValue (ℓ - 1) +
        Matrix.spectralNorm H_X / X.singularValue (k - 1)) ≤
      (1 / 2 : ℝ) * (DW.Uᵀ * DX.U).singularValue (k - 1)) :
    0 < (DWhat.Uᵀ * DXhat.U).singularValue (k - 1) ∧
    remainingMismatchTerm X W DX DW A_R ≤
      (2 * C₆) ^ 2 * weightingBiasMismatchTerm X DX DWhat.U DXhat.U A_L A_R c ∧
    remainingNoiseTerm X H_X W H_W DX DW ≤
      (2 * C₆) ^ 2 * weightingBiasNoiseTerm X H_X W H_W DWhat.U DXhat.U A_L A_R c ∧
    remainingNoiseTerm X H_X W H_W DX DW + remainingMismatchTerm X W DX DW A_R ≤
      (2 * C₆) ^ 2 * weightingBiasTerm X H_X W H_W DX DWhat.U DXhat.U A_L A_R c := by
  have hk := (isLowRankIVPair_iff.mp hlr).1
  have hC₆_nn : 0 ≤ C₆ := (hasDominantWeightConditioning_iff.mp hdom).2.1.le
  have hS_pos : 0 < (DW.Uᵀ * DX.U).singularValue (k - 1) :=
    (hasFullSubspaceOverlap_iff_singularValue_pos hk).mp hover
  have hpert := overlap_singularValue_pert_le hlr hDX hDW hZX hZW (k - 1)
  have hShat_pos : 0 < (DWhat.Uᵀ * DXhat.U).singularValue (k - 1) := by
    linarith [le_abs_self ((DW.Uᵀ * DX.U).singularValue (k - 1) -
      (DWhat.Uᵀ * DXhat.U).singularValue (k - 1))]
  have hShat_le : (DWhat.Uᵀ * DXhat.U).singularValue (k - 1) ≤
      2 * (DW.Uᵀ * DX.U).singularValue (k - 1) := by
    linarith [neg_le_abs ((DW.Uᵀ * DX.U).singularValue (k - 1) -
      (DWhat.Uᵀ * DXhat.U).singularValue (k - 1))]
  have hratio_le : C₆ * ((DWhat.Uᵀ * DXhat.U).singularValue (k - 1) /
      (DW.Uᵀ * DX.U).singularValue (k - 1)) ≤ 2 * C₆ := by
    have hdiv : (DWhat.Uᵀ * DXhat.U).singularValue (k - 1) /
        (DW.Uᵀ * DX.U).singularValue (k - 1) ≤ 2 := (div_le_iff₀ hS_pos).mpr hShat_le
    nlinarith [mul_le_mul_of_nonneg_left hdiv hC₆_nn]
  have hratio_nn : 0 ≤ C₆ * ((DWhat.Uᵀ * DXhat.U).singularValue (k - 1) /
      (DW.Uᵀ * DX.U).singularValue (k - 1)) := by positivity
  have hsq_le : (C₆ * ((DWhat.Uᵀ * DXhat.U).singularValue (k - 1) /
      (DW.Uᵀ * DX.U).singularValue (k - 1))) ^ 2 ≤ (2 * C₆) ^ 2 :=
    pow_le_pow_left₀ hratio_nn hratio_le 2
  obtain ⟨h1, h2, h3⟩ := projected_dominates_remaining H_X H_W hlr hweights hdom hover hShat_pos
  exact ⟨hShat_pos,
    h1.trans (mul_le_mul_of_nonneg_right hsq_le (weightingBiasMismatchTerm_nonneg _ _ _ _ _ _ _)),
    h2.trans (mul_le_mul_of_nonneg_right hsq_le (weightingBiasNoiseTerm_nonneg _ _ _ _ _ _ _ _ _)),
    h3.trans (mul_le_mul_of_nonneg_right hsq_le (by
      rw [weightingBiasTerm_def]
      exact add_nonneg (weightingBiasMismatchTerm_nonneg _ _ _ _ _ _ _)
        (weightingBiasNoiseTerm_nonneg _ _ _ _ _ _ _ _ _)))⟩

/-! ### 4. Corollary A.2: Weighting Bias Dominates Conditioning Bias -/

/-- Exact ratio identity between the conditioning bias $(B)$ and the noise-driven weighting bias
$(A_{\mathrm{noise}})$ of Theorem 1 (`A_proofs.tex:390-392`). -/
theorem conditioningBias_div_weightingBiasNoise_eq {n p q k ℓ : ℕ}
    {X H_X : Matrix (Fin n) (Fin p) ℝ} {W H_W : Matrix (Fin n) (Fin q) ℝ}
    (U_W : Matrix (Fin n) (Fin ℓ) ℝ) (U_X : Matrix (Fin n) (Fin k) ℝ)
    {A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ} {A_R : Matrix (Fin k) (Fin k) ℝ} {c : ℝ}
    (hk : 1 ≤ k) (hkℓ : k ≤ ℓ) (hX0 : 0 < X.singularValue 0)
    (hweights : IsPosDiagWeights A_L A_R) (hc : 0 < c)
    (hS : 0 < (U_Wᵀ * U_X).singularValue (k - 1)) (hnsr : 0 < nsr X H_X k + nsr W H_W ℓ) :
    conditioningBiasTerm X H_X U_W U_X A_L A_R c /
      weightingBiasNoiseTerm X H_X W H_W U_W U_X A_L A_R c =
    (nsr X H_X k / (nsr X H_X k + nsr W H_W ℓ)) *
      ((U_Wᵀ * U_X).singularValue 0 ^ 2 * A_R.singularValue 0 ^ 2 / X.singularValue 0 ^ 2) := by
  obtain ⟨hAL_min, hAR_min, hAL_max, _⟩ := posDiagWeights_singularValues_pos hk hkℓ hweights
  rw [conditioningBiasTerm_def, weightingBiasNoiseTerm_def, condNum_def, condNum_def, condNum_def,
    ← Matrix.singularValue_zero_eq_spectralNorm A_L]
  field_simp [hc.ne', hS.ne', hAL_min.ne', hAR_min.ne', hAL_max.ne', hX0.ne', hnsr.ne']

/-- **Corollary A.2** (`\label{cor:bias-AB-dominance}`, `A_proofs.tex:372-397`):
Under `HasLowCovariateNoiseRatio`, the noise-driven weighting
bias (and hence the full weighting bias) dominates the conditioning bias in Theorem 1. -/
theorem comparing_bias_terms {n p q k ℓ : ℕ}
    {X H_X : Matrix (Fin n) (Fin p) ℝ} {W H_W : Matrix (Fin n) (Fin q) ℝ}
    (DX : Matrix.CompactSVD n p k) {U_W : Matrix (Fin n) (Fin ℓ) ℝ}
    {U_X : Matrix (Fin n) (Fin k) ℝ} {A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    {A_R : Matrix (Fin k) (Fin k) ℝ} {c C₇ : ℝ}
    (hlr : IsLowRankIVPair X W k ℓ) (hUW : U_W.IsOrthonormalCols) (hUX : U_X.IsOrthonormalCols)
    (hweights : IsPosDiagWeights A_L A_R) (hc : 0 < c)
    (hS : 0 < (U_Wᵀ * U_X).singularValue (k - 1))
    (hlow : HasLowCovariateNoiseRatio X H_X W H_W A_R ℓ C₇) :
    conditioningBiasTerm X H_X U_W U_X A_L A_R c ≤
      C₇ ^ 2 * weightingBiasNoiseTerm X H_X W H_W U_W U_X A_L A_R c ∧
    C₇ ^ 2 * weightingBiasNoiseTerm X H_X W H_W U_W U_X A_L A_R c ≤
      C₇ ^ 2 * weightingBiasTerm X H_X W H_W DX U_W U_X A_L A_R c := by
  rcases isLowRankIVPair_iff.mp hlr with ⟨hk, hkℓ, _, _, hXrank, _⟩
  rcases hasLowCovariateNoiseRatio_iff.mp hlow with ⟨hC₇_pos, hnsrX_pos, hratio_le⟩
  obtain ⟨hAL_min, hAR_min, _, hAL_max⟩ := posDiagWeights_singularValues_pos hk hkℓ hweights
  have hX0_pos : 0 < X.singularValue 0 := Matrix.singularValue_pos_of_lt_rank (by omega)
  have hnsrW_nn : 0 ≤ nsr W H_W ℓ := nsr_nonneg W H_W ℓ
  have hsum_pos : 0 < nsr X H_X k + nsr W H_W ℓ := by linarith
  have hAnoise_pos : 0 < weightingBiasNoiseTerm X H_X W H_W U_W U_X A_L A_R c := by
    rw [weightingBiasNoiseTerm_def]; positivity
  have hS0_sq : (U_Wᵀ * U_X).singularValue 0 ^ 2 ≤ 1 := by
    nlinarith [singularValue_subspaceOverlap_le_one hUW hUX 0, (U_Wᵀ * U_X).singularValue_nonneg 0]
  have hAR_sq : A_R.singularValue 0 ^ 2 / X.singularValue 0 ^ 2 ≤
      C₇ ^ 2 * ((nsr X H_X k + nsr W H_W ℓ) / nsr X H_X k) := by
    have hsq := pow_le_pow_left₀ (div_nonneg (A_R.singularValue_nonneg 0) hX0_pos.le) hratio_le 2
    rw [div_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq
    exact hsq.trans_eq (by field_simp [hnsrX_pos.ne'])
  have hquot_le : conditioningBiasTerm X H_X U_W U_X A_L A_R c /
      weightingBiasNoiseTerm X H_X W H_W U_W U_X A_L A_R c ≤ C₇ ^ 2 := by
    rw [conditioningBias_div_weightingBiasNoise_eq U_W U_X hk hkℓ hX0_pos hweights hc hS hsum_pos]
    have h1 : (U_Wᵀ * U_X).singularValue 0 ^ 2 * A_R.singularValue 0 ^ 2 / X.singularValue 0 ^ 2 ≤
        A_R.singularValue 0 ^ 2 / X.singularValue 0 ^ 2 := by
      rw [mul_div_assoc]; exact mul_le_of_le_one_left (by positivity) hS0_sq
    refine (mul_le_mul_of_nonneg_left (h1.trans hAR_sq) (by positivity)).trans_eq ?_
    field_simp [hnsrX_pos.ne', hsum_pos.ne']
  refine ⟨(div_le_iff₀ hAnoise_pos).mp hquot_le, ?_⟩
  rw [weightingBiasTerm_def]; nlinarith [weightingBiasMismatchTerm_nonneg X DX U_W U_X A_L A_R c]

/-! ### 5. Corollary 1: Bias-versus-Variance Phase Diagram (Figure 1) -/

/-- **Corollary 1 (General Weight Scale)** (`\label{cor:bias-var-dominated}`,
`A_proofs.tex:399-415`): Exact characterization of bias-dominated versus variance-dominated regimes
for arbitrary positive definite diagonal weights $(A_L, A_R)$ under `HasLimitedWeightingBias`. -/
theorem bias_vs_variance_general {n p q k ℓ : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} (H_X : Matrix (Fin n) (Fin p) ℝ)
    (W H_W : Matrix (Fin n) (Fin q) ℝ) {DX : Matrix.CompactSVD n p k}
    (U_W : Matrix (Fin n) (Fin ℓ) ℝ) (U_X : Matrix (Fin n) (Fin k) ℝ)
    {A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ} {A_R : Matrix (Fin k) (Fin k) ℝ}
    (σBar : ℝ) {c C₈ : ℝ} (r : ℕ)
    (hk : 1 ≤ k) (hkℓ : k ≤ ℓ) (hX0 : 0 < X.singularValue 0)
    (hweights : IsPosDiagWeights A_L A_R) (hc : 0 < c)
    (hS : 0 < (U_Wᵀ * U_X).singularValue (k - 1))
    (hlim : HasLimitedWeightingBias X DX A_L A_R C₈) :
    ((varianceBoundTerm U_W U_X A_L A_R σBar r c ≤
        weightingBiasNoiseTerm X H_X W H_W U_W U_X A_L A_R c ↔
      (σBar ^ 2 * (r : ℝ)) / (Matrix.spectralNorm A_L ^ 2 * X.singularValue 0 ^ 2) ≤
        nsr X H_X k + nsr W H_W ℓ) ∧
    ((σBar ^ 2 * (r : ℝ)) / (Matrix.spectralNorm A_L ^ 2 * X.singularValue 0 ^ 2) ≤
        nsr X H_X k + nsr W H_W ℓ →
      varianceBoundTerm U_W U_X A_L A_R σBar r c ≤
        weightingBiasTerm X H_X W H_W DX U_W U_X A_L A_R c) ∧
    (nsr X H_X k + nsr W H_W ℓ ≤
        (σBar ^ 2 * (r : ℝ) - C₈) / (Matrix.spectralNorm A_L ^ 2 * X.singularValue 0 ^ 2) →
      weightingBiasTerm X H_X W H_W DX U_W U_X A_L A_R c ≤
        varianceBoundTerm U_W U_X A_L A_R σBar r c)) := by
  obtain ⟨hAL_min, hAR_min, _, hAL_max⟩ := posDiagWeights_singularValues_pos hk hkℓ hweights
  rcases hasLimitedWeightingBias_iff.mp hlim with ⟨_, hC₈_le⟩
  have hdenom : 0 < c ^ 2 * (U_Wᵀ * U_X).singularValue (k - 1) ^ 2 *
      A_L.singularValue (ℓ - 1) ^ 2 * A_R.singularValue (k - 1) ^ 2 := by positivity
  have hscale : 0 < Matrix.spectralNorm A_L ^ 2 * X.singularValue 0 ^ 2 := by positivity
  have hiff : varianceBoundTerm U_W U_X A_L A_R σBar r c ≤
        weightingBiasNoiseTerm X H_X W H_W U_W U_X A_L A_R c ↔
      (σBar ^ 2 * (r : ℝ)) / (Matrix.spectralNorm A_L ^ 2 * X.singularValue 0 ^ 2) ≤
        nsr X H_X k + nsr W H_W ℓ := by
    rw [varianceBoundTerm_def, weightingBiasNoiseTerm_def, div_le_div_iff_of_pos_right hdenom,
      div_le_iff₀ hscale]
    constructor <;> intro h <;> linarith
  refine ⟨hiff, fun hge ↦ ?_, fun hle ↦ ?_⟩
  · rw [weightingBiasTerm_def]
    linarith [hiff.mpr hge, weightingBiasMismatchTerm_nonneg X DX U_W U_X A_L A_R c]
  · rw [weightingBiasTerm_eq_div, varianceBoundTerm_def, div_le_div_iff_of_pos_right hdenom]
    linarith [(le_div_iff₀ hscale).mp hle]

/-- **Corollary 1 (CCA-Scale Phase Diagram, Figure 1)** (`\label{cor:bias-var-dominated}`,
`4_upper.tex:127-169`, `A_proofs.tex:408-414`):
When $c_1 \sigma_\ell(W)^{-1} \le \|A_L\|_2 \le c_2 \sigma_\ell(W)^{-1}$, the bias-variance
boundary is governed by $\kappa(X, W)^2 = \sigma_1(X)^2 / \sigma_\ell(W)^2$. -/
theorem bias_vs_variance_cca_scale {n p q k ℓ : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} (H_X : Matrix (Fin n) (Fin p) ℝ)
    {W : Matrix (Fin n) (Fin q) ℝ} (H_W : Matrix (Fin n) (Fin q) ℝ)
    {DX : Matrix.CompactSVD n p k} (U_W : Matrix (Fin n) (Fin ℓ) ℝ)
    (U_X : Matrix (Fin n) (Fin k) ℝ) {A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    {A_R : Matrix (Fin k) (Fin k) ℝ} (σBar : ℝ) {c C₈ c₁ c₂ : ℝ} (r : ℕ)
    (hlr : IsLowRankIVPair X W k ℓ) (hweights : IsPosDiagWeights A_L A_R) (hc : 0 < c)
    (hS : 0 < (U_Wᵀ * U_X).singularValue (k - 1))
    (hlim : HasLimitedWeightingBias X DX A_L A_R C₈) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hAL_lo : c₁ * (W.singularValue (ℓ - 1))⁻¹ ≤ Matrix.spectralNorm A_L)
    (hAL_hi : Matrix.spectralNorm A_L ≤ c₂ * (W.singularValue (ℓ - 1))⁻¹) :
    (((σBar ^ 2 * (r : ℝ)) / (c₁ ^ 2 * genCondNum X W ℓ ^ 2) ≤
        nsr X H_X k + nsr W H_W ℓ →
      varianceBoundTerm U_W U_X A_L A_R σBar r c ≤
        weightingBiasNoiseTerm X H_X W H_W U_W U_X A_L A_R c ∧
      varianceBoundTerm U_W U_X A_L A_R σBar r c ≤
        weightingBiasTerm X H_X W H_W DX U_W U_X A_L A_R c) ∧
    (nsr X H_X k + nsr W H_W ℓ ≤
        (σBar ^ 2 * (r : ℝ) - C₈) / (c₂ ^ 2 * genCondNum X W ℓ ^ 2) →
      weightingBiasTerm X H_X W H_W DX U_W U_X A_L A_R c ≤
        varianceBoundTerm U_W U_X A_L A_R σBar r c)) := by
  rcases isLowRankIVPair_iff.mp hlr with ⟨hk, hkℓ, _, _, hXrank, hWrank⟩
  have hX0 : 0 < X.singularValue 0 := Matrix.singularValue_pos_of_lt_rank (by omega)
  have hW_min : 0 < W.singularValue (ℓ - 1) := Matrix.singularValue_pos_of_lt_rank (by omega)
  have hgen := bias_vs_variance_general H_X W H_W U_W U_X σBar r hk hkℓ hX0 hweights hc hS hlim
  have hlo : c₁ ^ 2 * genCondNum X W ℓ ^ 2 ≤
      Matrix.spectralNorm A_L ^ 2 * X.singularValue 0 ^ 2 := by
    have heq : (c₁ * (W.singularValue (ℓ - 1))⁻¹) ^ 2 * X.singularValue 0 ^ 2 =
        c₁ ^ 2 * genCondNum X W ℓ ^ 2 := by rw [genCondNum_def]; field_simp [hW_min.ne']
    rw [← heq]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hAL_lo 2) (sq_nonneg _)
  have hhi : Matrix.spectralNorm A_L ^ 2 * X.singularValue 0 ^ 2 ≤
      c₂ ^ 2 * genCondNum X W ℓ ^ 2 := by
    have heq : (c₂ * (W.singularValue (ℓ - 1))⁻¹) ^ 2 * X.singularValue 0 ^ 2 =
        c₂ ^ 2 * genCondNum X W ℓ ^ 2 := by rw [genCondNum_def]; field_simp [hW_min.ne']
    rw [← heq]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (Matrix.spectralNorm_nonneg A_L) hAL_hi 2) (sq_nonneg _)
  have hgen_pos : 0 < genCondNum X W ℓ := by rw [genCondNum_def]; positivity
  refine ⟨fun hge ↦ ?_, fun hle ↦ hgen.2.2 ?_⟩
  · have hge' : (σBar ^ 2 * (r : ℝ)) / (Matrix.spectralNorm A_L ^ 2 * X.singularValue 0 ^ 2) ≤
        nsr X H_X k + nsr W H_W ℓ :=
      (div_le_div_of_nonneg_left (by positivity) (by positivity) hlo).trans hge
    exact ⟨hgen.1.mpr hge', hgen.2.1 hge'⟩
  · rw [le_div_iff₀ (lt_of_lt_of_le (by positivity) hlo)]
    exact (mul_le_mul_of_nonneg_left hhi
      (add_nonneg (nsr_nonneg X H_X k) (nsr_nonneg W H_W ℓ))).trans
      ((le_div_iff₀ (show 0 < c₂ ^ 2 * genCondNum X W ℓ ^ 2 by positivity)).mp hle)

/-- Exact Figure 1 specialization when $\|A_L\|_2 = \sigma_\ell(W)^{-1}$:
the curves $\frac{\bar\sigma^2 r}{\kappa(X, W)^2}$ and $\frac{\bar\sigma^2 r - C_8}{\kappa(X, W)^2}$
separate the bias-dominated and variance-dominated regions. -/
theorem bias_vs_variance_exact_cca {n p q k ℓ : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} (H_X : Matrix (Fin n) (Fin p) ℝ)
    {W : Matrix (Fin n) (Fin q) ℝ} (H_W : Matrix (Fin n) (Fin q) ℝ)
    {DX : Matrix.CompactSVD n p k} (U_W : Matrix (Fin n) (Fin ℓ) ℝ)
    (U_X : Matrix (Fin n) (Fin k) ℝ) {A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ}
    {A_R : Matrix (Fin k) (Fin k) ℝ} (σBar : ℝ) {c C₈ : ℝ} (r : ℕ)
    (hlr : IsLowRankIVPair X W k ℓ) (hweights : IsPosDiagWeights A_L A_R) (hc : 0 < c)
    (hS : 0 < (U_Wᵀ * U_X).singularValue (k - 1))
    (hlim : HasLimitedWeightingBias X DX A_L A_R C₈)
    (hAL : Matrix.spectralNorm A_L = (W.singularValue (ℓ - 1))⁻¹) :
    (((σBar ^ 2 * (r : ℝ)) / genCondNum X W ℓ ^ 2 ≤ nsr X H_X k + nsr W H_W ℓ →
      varianceBoundTerm U_W U_X A_L A_R σBar r c ≤
        weightingBiasNoiseTerm X H_X W H_W U_W U_X A_L A_R c ∧
      varianceBoundTerm U_W U_X A_L A_R σBar r c ≤
        weightingBiasTerm X H_X W H_W DX U_W U_X A_L A_R c) ∧
    (nsr X H_X k + nsr W H_W ℓ ≤ (σBar ^ 2 * (r : ℝ) - C₈) / genCondNum X W ℓ ^ 2 →
      weightingBiasTerm X H_X W H_W DX U_W U_X A_L A_R c ≤
        varianceBoundTerm U_W U_X A_L A_R σBar r c)) := by
  simpa using bias_vs_variance_cca_scale (c₁ := 1) (c₂ := 1) H_X H_W U_W U_X σBar r hlr hweights
    hc hS hlim zero_lt_one zero_lt_one (by simp [hAL]) (by simp [hAL])

/-! ### 6. Corollary 2: Estimator Comparison Phase Diagrams (Figures 2 and 3) -/

/-- Square-root variance scale factor $\sigma_k(X)^{-1}$ of PCA-2SLS (`A_proofs.tex:420-422`). -/
noncomputable def pcaVarScale {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) : ℝ :=
  (X.singularValue (k - 1))⁻¹

theorem pcaVarScale_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) :
    pcaVarScale X k = (X.singularValue (k - 1))⁻¹ := by rfl

/-- Square-root variance scale factor $1$ of Whiten-2SLS (`A_proofs.tex:420-422`). -/
def whitenVarScale : ℝ := 1

theorem whitenVarScale_def : whitenVarScale = 1 := by rfl

/-- Square-root variance scale factor $\sigma_1(W)$ of CCA-2SLS (`A_proofs.tex:420-422`). -/
noncomputable def ccaVarScale {n q : ℕ} (W : Matrix (Fin n) (Fin q) ℝ) : ℝ := W.singularValue 0

theorem ccaVarScale_def {n q : ℕ} (W : Matrix (Fin n) (Fin q) ℝ) :
    ccaVarScale W = W.singularValue 0 := by rfl

/-- Square-root noise-bias scale factor $\sigma_k(X)^{-1}$ of PCA-2SLS (`A_proofs.tex:433-435`). -/
noncomputable def pcaBiasScale {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) : ℝ :=
  (X.singularValue (k - 1))⁻¹

theorem pcaBiasScale_def {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (k : ℕ) :
    pcaBiasScale X k = (X.singularValue (k - 1))⁻¹ := by rfl

/-- Square-root noise-bias scale factor $1$ of Whiten-2SLS (`A_proofs.tex:433-435`). -/
def whitenBiasScale : ℝ := 1

theorem whitenBiasScale_def : whitenBiasScale = 1 := by rfl

/-- Square-root noise-bias scale factor $\kappa(W)$ of CCA-2SLS (`A_proofs.tex:433-435`). -/
noncomputable def ccaBiasScale {n q : ℕ} (W : Matrix (Fin n) (Fin q) ℝ) (ℓ : ℕ) : ℝ := condNum W ℓ

theorem ccaBiasScale_def {n q : ℕ} (W : Matrix (Fin n) (Fin q) ℝ) (ℓ : ℕ) :
    ccaBiasScale W ℓ = condNum W ℓ := by rfl

private theorem singularValue_one_matrix {r : ℕ} (hr : 1 ≤ r) :
    (1 : Matrix (Fin r) (Fin r) ℝ).singularValue (r - 1) = 1 := by
  rw [Matrix.diagonal_one.symm]
  exact singularValue_diagonal_of_antitone (fun _ ↦ zero_le_one) (fun _ _ _ ↦ le_rfl)
    ⟨r - 1, by omega⟩

private theorem spectralNorm_one_matrix {r : ℕ} (hr : 1 ≤ r) :
    Matrix.spectralNorm (1 : Matrix (Fin r) (Fin r) ℝ) = 1 := by
  rw [← Matrix.singularValue_zero_eq_spectralNorm, Matrix.diagonal_one.symm]
  exact singularValue_diagonal_of_antitone (fun _ ↦ zero_le_one) (fun _ _ _ ↦ le_rfl) ⟨0, hr⟩

/-- Evaluated at the population singular values $(\Sigma_*, \widetilde{\Sigma}_*)$, the variance
bound terms of PCA-2SLS, Whiten-2SLS, and CCA-2SLS factor into a common estimator-independent
prefactor times the squares of `pcaVarScale`, `whitenVarScale`, and `ccaVarScale`. -/
theorem estimator_variance_scale_identities {n p q k ℓ : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} {W : Matrix (Fin n) (Fin q) ℝ}
    {DX : Matrix.CompactSVD n p k} {DW : Matrix.CompactSVD n q ℓ}
    (U_W : Matrix (Fin n) (Fin ℓ) ℝ) (U_X : Matrix (Fin n) (Fin k) ℝ)
    (σBar : ℝ) (r : ℕ) (c : ℝ) (hlr : IsLowRankIVPair X W k ℓ)
    (hDX : IsRankCompactSVD DX X) (hDW : IsRankCompactSVD DW W) :
    let prefactor := (σBar ^ 2 * (r : ℝ)) / (c ^ 2 * (U_Wᵀ * U_X).singularValue (k - 1) ^ 2)
    varianceBoundTerm U_W U_X 1 (Matrix.diagonal DX.s) σBar r c =
      prefactor * pcaVarScale X k ^ 2 ∧
    varianceBoundTerm U_W U_X 1 1 σBar r c = prefactor * whitenVarScale ^ 2 ∧
    varianceBoundTerm U_W U_X (Matrix.diagonal (fun i ↦ (DW.s i)⁻¹)) 1 σBar r c =
      prefactor * ccaVarScale W ^ 2 := by
  rcases isLowRankIVPair_iff.mp hlr with ⟨hk, hkℓ, _, _, _, _⟩
  obtain ⟨_, hDX_min, _, hDW_inv_min, _, hW0_pos⟩ := rankCompactSVD_diag_spectra hk hkℓ hDX hDW
  have h1L := singularValue_one_matrix (hk.trans hkℓ); have h1R := singularValue_one_matrix hk
  dsimp only
  refine ⟨by rw [varianceBoundTerm_def, pcaVarScale_def, h1L, hDX_min]; ring,
    by rw [varianceBoundTerm_def, whitenVarScale_def, h1L, h1R]; ring, ?_⟩
  rw [varianceBoundTerm_def, ccaVarScale_def, hDW_inv_min, h1R]; field_simp [hW0_pos.ne']

/-- Evaluated at the population singular values $(\Sigma_*, \widetilde{\Sigma}_*)$, the noise-bias
terms of PCA-2SLS, Whiten-2SLS, and CCA-2SLS factor into a common estimator-independent prefactor
times the squares of `pcaBiasScale`, `whitenBiasScale`, and `ccaBiasScale` (with zero weighting
mismatch for PCA-2SLS). -/
theorem estimator_bias_scale_identities {n p q k ℓ : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} (H_X : Matrix (Fin n) (Fin p) ℝ)
    {W : Matrix (Fin n) (Fin q) ℝ} (H_W : Matrix (Fin n) (Fin q) ℝ)
    {DX : Matrix.CompactSVD n p k} {DW : Matrix.CompactSVD n q ℓ}
    (U_W : Matrix (Fin n) (Fin ℓ) ℝ) (U_X : Matrix (Fin n) (Fin k) ℝ) (c : ℝ)
    (hlr : IsLowRankIVPair X W k ℓ) (hDX : IsRankCompactSVD DX X)
    (hDW : IsRankCompactSVD DW W) :
    let prefactor := ((nsr X H_X k + nsr W H_W ℓ) * X.singularValue 0 ^ 2) /
      (c ^ 2 * (U_Wᵀ * U_X).singularValue (k - 1) ^ 2)
    weightingBiasMismatchTerm X DX U_W U_X 1 (Matrix.diagonal DX.s) c = 0 ∧
    weightingBiasNoiseTerm X H_X W H_W U_W U_X 1 (Matrix.diagonal DX.s) c =
      prefactor * pcaBiasScale X k ^ 2 ∧
    weightingBiasNoiseTerm X H_X W H_W U_W U_X 1 1 c = prefactor * whitenBiasScale ^ 2 ∧
    weightingBiasNoiseTerm X H_X W H_W U_W U_X (Matrix.diagonal (fun i ↦ (DW.s i)⁻¹)) 1 c =
      prefactor * ccaBiasScale W ℓ ^ 2 := by
  rcases isLowRankIVPair_iff.mp hlr with ⟨hk, hkℓ, _, _, _, _⟩
  obtain ⟨_, hDX_min, hDW_inv_max, hDW_inv_min, hW_min_pos, hW0_pos⟩ :=
    rankCompactSVD_diag_spectra hk hkℓ hDX hDW
  have h1L := singularValue_one_matrix (hk.trans hkℓ)
  have h1L_norm := spectralNorm_one_matrix (hk.trans hkℓ)
  have h1R := singularValue_one_matrix hk
  dsimp only; refine ⟨?_, ?_, ?_, ?_⟩
  · rw [weightingBiasMismatchTerm_def, sub_self, sub_self, Matrix.spectralNorm_zero,
      Matrix.spectralNorm_zero]; ring
  · rw [weightingBiasNoiseTerm_def, pcaBiasScale_def, h1L_norm, h1L, hDX_min]; ring
  · rw [weightingBiasNoiseTerm_def, whitenBiasScale_def, h1L_norm, h1L, h1R]; ring
  · rw [weightingBiasNoiseTerm_def, ccaBiasScale_def, condNum_def, hDW_inv_max, hDW_inv_min, h1R]
    field_simp [hW_min_pos.ne', hW0_pos.ne']

/-- **Corollary 2 (Variance-Dominated Phase Diagram, Figure 3)**
(`\label{cor:estimator-dominance-region}`, `4_upper.tex:256-293`,
`A_proofs.tex:418-430`):
Pairwise scale ratios and exact optimality regions in the $(\sigma_k(X), \sigma_1(W))$-plane for
CCA-2SLS, PCA-2SLS, and Whiten-2SLS when variance dominates. -/
theorem estimator_variance_dominance_regions {n p q : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (W : Matrix (Fin n) (Fin q) ℝ) (k : ℕ)
    (hXk : 0 < X.singularValue (k - 1)) :
    (ccaVarScale W / whitenVarScale = W.singularValue 0 ∧
     ccaVarScale W / pcaVarScale X k = W.singularValue 0 * X.singularValue (k - 1) ∧
     whitenVarScale / pcaVarScale X k = X.singularValue (k - 1)) ∧
    (ccaVarScale W ≤ min whitenVarScale (pcaVarScale X k) ↔
      W.singularValue 0 ≤ 1 ∧ W.singularValue 0 * X.singularValue (k - 1) ≤ 1) ∧
    (pcaVarScale X k ≤ min (ccaVarScale W) whitenVarScale ↔
      1 ≤ W.singularValue 0 * X.singularValue (k - 1) ∧ 1 ≤ X.singularValue (k - 1)) ∧
    (whitenVarScale ≤ min (ccaVarScale W) (pcaVarScale X k) ↔
      1 ≤ W.singularValue 0 ∧ X.singularValue (k - 1) ≤ 1) := by
  rw [ccaVarScale_def, whitenVarScale_def, pcaVarScale_def]
  refine ⟨⟨div_one _, div_inv_eq_mul _ _, by rw [div_inv_eq_mul, one_mul]⟩, ?_, ?_, ?_⟩
  · rw [le_min_iff, inv_eq_one_div, le_div_iff₀ hXk]
  · rw [le_min_iff, inv_eq_one_div, div_le_iff₀ hXk, div_le_iff₀ hXk, one_mul]
  · rw [le_min_iff, inv_eq_one_div, le_div_iff₀ hXk, one_mul]

/-- **Corollary 2 (Bias-Dominated Phase Diagram, Figure 2)**
(`\label{cor:estimator-dominance-region}`, `4_upper.tex:185-249`,
`A_proofs.tex:431-438`):
Pairwise scale ratios and exact optimality regions in the $(\sigma_k(X), \kappa(W))$-plane for the
noise-bias scales of CCA-2SLS, PCA-2SLS, and Whiten-2SLS. -/
theorem estimator_bias_dominance_regions {n p q : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (W : Matrix (Fin n) (Fin q) ℝ) (k ℓ : ℕ)
    (hXk : 0 < X.singularValue (k - 1)) :
    (ccaBiasScale W ℓ / whitenBiasScale = condNum W ℓ ∧
     ccaBiasScale W ℓ / pcaBiasScale X k = condNum W ℓ * X.singularValue (k - 1) ∧
     whitenBiasScale / pcaBiasScale X k = X.singularValue (k - 1)) ∧
    (ccaBiasScale W ℓ ≤ min whitenBiasScale (pcaBiasScale X k) ↔
      condNum W ℓ ≤ 1 ∧ condNum W ℓ * X.singularValue (k - 1) ≤ 1) ∧
    (pcaBiasScale X k ≤ min (ccaBiasScale W ℓ) whitenBiasScale ↔
      1 ≤ condNum W ℓ * X.singularValue (k - 1) ∧ 1 ≤ X.singularValue (k - 1)) ∧
    (whitenBiasScale ≤ min (ccaBiasScale W ℓ) (pcaBiasScale X k) ↔
      1 ≤ condNum W ℓ ∧ X.singularValue (k - 1) ≤ 1) := by
  rw [ccaBiasScale_def, whitenBiasScale_def, pcaBiasScale_def]
  refine ⟨⟨div_one _, div_inv_eq_mul _ _, by rw [div_inv_eq_mul, one_mul]⟩, ?_, ?_, ?_⟩
  · rw [le_min_iff, inv_eq_one_div, le_div_iff₀ hXk]
  · rw [le_min_iff, inv_eq_one_div, div_le_iff₀ hXk, div_le_iff₀ hXk, one_mul]
  · rw [le_min_iff, inv_eq_one_div, le_div_iff₀ hXk, one_mul]

/-- Weighting-mismatch offset bound explaining the gray transition band in Figure 2
(`\label{fig:bias}`, `A_proofs.tex:439`). -/
theorem weightingBiasTerm_sub_noise_le_of_limited {n p q k ℓ : ℕ}
    {X : Matrix (Fin n) (Fin p) ℝ} (H_X : Matrix (Fin n) (Fin p) ℝ)
    (W H_W : Matrix (Fin n) (Fin q) ℝ) {DX : Matrix.CompactSVD n p k}
    (U_W : Matrix (Fin n) (Fin ℓ) ℝ) (U_X : Matrix (Fin n) (Fin k) ℝ)
    {A_L : Matrix (Fin ℓ) (Fin ℓ) ℝ} {A_R : Matrix (Fin k) (Fin k) ℝ}
    (c : ℝ) {C₈ : ℝ} (hlim : HasLimitedWeightingBias X DX A_L A_R C₈) :
    weightingBiasTerm X H_X W H_W DX U_W U_X A_L A_R c -
      weightingBiasNoiseTerm X H_X W H_W U_W U_X A_L A_R c ≤
    C₈ / (c ^ 2 * (U_Wᵀ * U_X).singularValue (k - 1) ^ 2 *
      A_L.singularValue (ℓ - 1) ^ 2 * A_R.singularValue (k - 1) ^ 2) := by
  rcases hasLimitedWeightingBias_iff.mp hlim with ⟨_, hC₈⟩
  rw [weightingBiasTerm_def, add_sub_cancel_right, weightingBiasMismatchTerm_def]
  exact div_le_div_of_nonneg_right hC₈ (by positivity)

end Papers.arxiv_2512_22697
