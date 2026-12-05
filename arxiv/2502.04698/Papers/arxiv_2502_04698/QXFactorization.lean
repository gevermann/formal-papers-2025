module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Aamir Farooq, Rewayat Khan, Uzma Rani, M. Tariq Rahim, "Rigorous Perturbation Bounds for the QX
Decomposition for Centrosymmetric Matrices", arXiv:2502.04698 (v1),
https://arxiv.org/abs/2502.04698 (DOI: 10.1080/03081087.2025.2464652). Original paper copyright
(c) 2025 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Papers.arxiv_2502_04698.WeaverBlocks

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Existence, Uniqueness, and Perturbation Stability of Thin and Full QX Decompositions

This module proves universal existence of full and weak thin `QX` decompositions and existence
and uniqueness of strict thin `QX` decompositions at full column rank, derives the
Moore–Penrose pseudoinverse and condition-number identities of a `QX` factorization, and proves
full-rank perturbation stability together with double-cone Cholesky and orthogonal perturbation
bounds.

## Main declarations

- `exists_isFullQXFactorization`, `exists_isWeakQXFactorization`,
  `isQXFactorization_unique`, `exists_isQXFactorization_of_rank_eq`,
  `existsUnique_isQXFactorization_of_rank_eq`, `qxFactorQ`, `qxFactorX`.
- `IsQXFactorization.pinv_eq`, `IsQXFactorization.kappa2_eq`,
  `rank_add_eq_of_spectralNorm_mul_pinv_lt_one`,
  `existsUnique_perturbation_isQXFactorization`.
- `existsUnique_isXMatrix_hasPosConeDiag_transpose_mul_self_eq_one_add` and associated
  weighted Frobenius and orthogonal-factor perturbation bounds.

## Source correspondence

- `arXiv:2502.04698v1`, Section 1 (Equations `(1.1)`–`(1.2)`):
  `exists_isFullQXFactorization`, `exists_isWeakQXFactorization`,
  `isQXFactorization_unique`, `exists_isQXFactorization_of_rank_eq`,
  `existsUnique_isQXFactorization_of_rank_eq`, `qxFactorQ`, `qxFactorX`.
- `arXiv:2502.04698v1`, Section 2.1 (perturbed `QX` existence/uniqueness in Equation `(2.1)`
  under `‖ΔA A†‖_2 < 1` and rectangular `QX` reduction lemmas):
  `IsQXFactorization.pinv_eq`, `IsQXFactorization.kappa2_eq`,
  `rank_add_eq_of_spectralNorm_mul_pinv_lt_one`,
  `existsUnique_perturbation_isQXFactorization`,
  `existsUnique_isXMatrix_hasPosConeDiag_transpose_mul_self_eq_one_add`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_04698

open Matrix

/-! ### 3. Existence and uniqueness of full and thin `QX` factorizations -/

section QXExistenceAndUniqueness

/-- **Universal existence of the full `QX` factorization**: every centrosymmetric matrix
`A : Matrix (Fin m) (Fin n) ℝ` factors as `A = Q₀ * X₀` with square perplectic orthogonal `Q₀` and
rectangular centrosymmetric double-cone `X₀`. -/
theorem exists_isFullQXFactorization {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsCentrosymmetric A) :
    ∃ (Q₀ : Matrix (Fin m) (Fin m) ℝ) (X₀ : Matrix (Fin m) (Fin n) ℝ),
      (IsFullQXFactorization A) Q₀ X₀ := by
  obtain ⟨U₁, hU₁, R₁, hR₁_trap, -, hB₁⟩ := exists_qr_factorization (weaverBlock1 A)
  obtain ⟨U₂, hU₂, R₂, hR₂_trap, -, hB₂⟩ := exists_qr_factorization (weaverBlock2 A)
  let Q₀ : Matrix (Fin m) (Fin m) ℝ := fromWeaverBlocks U₁ U₂
  let X₀ : Matrix (Fin m) (Fin n) ℝ := fromWeaverBlocks R₁ R₂
  have hQ₀ : IsPerplecticCols Q₀ := by
    rw [isPerplecticCols_iff_weaverBlocks]
    simp only [Q₀, isCentrosymmetric_fromWeaverBlocks, weaverBlock1_fromWeaverBlocks,
      weaverBlock2_fromWeaverBlocks, true_and]
    exact ⟨IsUnitaryCols.of_mem_unitaryGroup hU₁, IsUnitaryCols.of_mem_unitaryGroup hU₂⟩
  refine ⟨Q₀, X₀, (isFullQXFactorization_def A Q₀ X₀).mpr
    ⟨hQ₀, isCentrosymmetric_fromWeaverBlocks R₁ R₂,
      fun _ _ hij ↦ fromWeaverBlocks_apply_eq_zero_of_coneDepth_lt hR₁_trap hR₂_trap hij, ?_⟩⟩
  calc A = fromWeaverBlocks (weaverBlock1 A) (weaverBlock2 A) := hA.eq_fromWeaverBlocks
    _ = fromWeaverBlocks (U₁ * R₁) (U₂ * R₂) := by rw [hB₁, hB₂]
    _ = Q₀ * X₀ := (fromWeaverBlocks_mul U₁ U₂ R₁ R₂).symm

/-- **Existence of weak thin `QX` factorizations**: when `n ≤ m`, every centrosymmetric matrix
`A : Matrix (Fin m) (Fin n) ℝ` admits a weak thin `QX` factorization `A = Q * X`. -/
theorem exists_isWeakQXFactorization {m n : ℕ} (hmn : n ≤ m) {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsCentrosymmetric A) :
    ∃ (Q : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ),
      (IsWeakQXFactorization A) Q X := by
  obtain ⟨Q₁, R₁, hQ₁, hR₁_tri, hR₁_nn, hB₁, -⟩ :=
    exists_thin_qr_factorization (halfUp_mono hmn) (weaverBlock1 A)
  obtain ⟨Q₂, R₂, hQ₂, hR₂_tri, hR₂_nn, hB₂, -⟩ :=
    exists_thin_qr_factorization (halfDown_mono hmn) (weaverBlock2 A)
  let Q : Matrix (Fin m) (Fin n) ℝ := fromWeaverBlocks Q₁ Q₂
  let X : Matrix (Fin n) (Fin n) ℝ := fromWeaverBlocks R₁ R₂
  have hQC : IsCentrosymmetric Q := isCentrosymmetric_fromWeaverBlocks Q₁ Q₂
  have hXC : IsCentrosymmetric X := isCentrosymmetric_fromWeaverBlocks R₁ R₂
  refine ⟨Q, X, (isWeakQXFactorization_def A Q X).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · simpa only [isPerplecticCols_iff_weaverBlocks, Q, weaverBlock1_fromWeaverBlocks,
      weaverBlock2_fromWeaverBlocks] using ⟨hQC, hQ₁, hQ₂⟩
  · simpa only [isXMatrix_iff_weaverBlocks, X, weaverBlock1_fromWeaverBlocks,
      weaverBlock2_fromWeaverBlocks] using ⟨hXC, hR₁_tri, hR₂_tri⟩
  · simpa only [hXC.hasNonnegConeDiag_iff_weaverBlocks, X, weaverBlock1_fromWeaverBlocks,
      weaverBlock2_fromWeaverBlocks] using ⟨hR₁_nn, hR₂_nn⟩
  · rw [hA.eq_fromWeaverBlocks, hB₁, hB₂, ← fromWeaverBlocks_mul]
/-- **Uniqueness of strict thin `QX` factorizations**: any two strict `QX` factorizations of the
same matrix `A` have identical factors `Q₁ = Q₂` and `X₁ = X₂`. -/
theorem isQXFactorization_unique {m n : ℕ} {A Q₁ Q₂ : Matrix (Fin m) (Fin n) ℝ}
    {X₁ X₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : (IsQXFactorization A) Q₁ X₁) (h₂ : (IsQXFactorization A) Q₂ X₂) :
    Q₁ = Q₂ ∧ X₁ = X₂ := by
  obtain ⟨hQP₁, hXX₁, hXpos₁, hAX₁⟩ := (isQXFactorization_def A Q₁ X₁).mp h₁
  obtain ⟨hQP₂, hXX₂, hXpos₂, hAX₂⟩ := (isQXFactorization_def A Q₂ X₂).mp h₂
  obtain ⟨hQ₁C, hQ₁_b1, hQ₁_b2⟩ := isPerplecticCols_iff_weaverBlocks.mp hQP₁
  obtain ⟨hQ₂C, hQ₂_b1, hQ₂_b2⟩ := isPerplecticCols_iff_weaverBlocks.mp hQP₂
  obtain ⟨hX₁C, hX₁_b1, hX₁_b2⟩ := isXMatrix_iff_weaverBlocks.mp hXX₁
  obtain ⟨hX₂C, hX₂_b1, hX₂_b2⟩ := isXMatrix_iff_weaverBlocks.mp hXX₂
  obtain ⟨hpos₁_b1, hpos₁_b2⟩ := (hX₁C.hasPosConeDiag_iff_weaverBlocks).mp hXpos₁
  obtain ⟨hpos₂_b1, hpos₂_b2⟩ := (hX₂C.hasPosConeDiag_iff_weaverBlocks).mp hXpos₂
  obtain ⟨hq1, hx1⟩ := thin_qr_unique (A := weaverBlock1 A) hQ₁_b1 hX₁_b1 hpos₁_b1
    (by rw [hAX₁, hQ₁C.weaverBlock1_mul hX₁C]) hQ₂_b1 hX₂_b1 hpos₂_b1
    (by rw [hAX₂, hQ₂C.weaverBlock1_mul hX₂C])
  obtain ⟨hq2, hx2⟩ := thin_qr_unique (A := weaverBlock2 A) hQ₁_b2 hX₁_b2 hpos₁_b2
    (by rw [hAX₁, hQ₁C.weaverBlock2_mul hX₁C]) hQ₂_b2 hX₂_b2 hpos₂_b2
    (by rw [hAX₂, hQ₂C.weaverBlock2_mul hX₂C])
  exact ⟨by rw [hQ₁C.eq_fromWeaverBlocks, hQ₂C.eq_fromWeaverBlocks, hq1, hq2],
    by rw [hX₁C.eq_fromWeaverBlocks, hX₂C.eq_fromWeaverBlocks, hx1, hx2]⟩
/-- Every matrix admitting a strict `QX` factorization satisfies `n ≤ m`. -/
theorem IsQXFactorization.card_le {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (h : (IsQXFactorization A) Q X) : n ≤ m :=
  ((isQXFactorization_def A Q X).mp h).1.card_le
/-- Every matrix admitting a strict `QX` factorization has full column rank `A.rank = n`. -/
theorem IsQXFactorization.rank_eq {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (h : (IsQXFactorization A) Q X) : A.rank = n := by
  obtain ⟨hQP, -, -, hAX⟩ := (isQXFactorization_def A Q X).mp h
  have hQ : Q.IsUnitaryCols := by
    rw [isUnitaryCols_iff, conjTranspose_eq_transpose_of_trivial]; exact hQP.transpose_mul_self
  have hinj : Function.Injective A.mulVecLin := fun u v huv ↦
    (mulVec_injective_iff_isUnit.mpr h.isUnit_right) <| hQ.mulVec_injective <| by
      simpa only [mulVecLin_apply, hAX, mulVec_mulVec] using huv
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
/-- **Existence of strict thin `QX` factorizations at full column rank**: every centrosymmetric
matrix `A : Matrix (Fin m) (Fin n) ℝ` of full column rank `A.rank = n` admits a strict thin `QX`
factorization. -/
theorem exists_isQXFactorization_of_rank_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsCentrosymmetric A) (hrank : A.rank = n) :
    ∃ (Q : Matrix (Fin m) (Fin n) ℝ) (X : Matrix (Fin n) (Fin n) ℝ),
      (IsQXFactorization A) Q X := by
  have hmn : n ≤ m := by
    have := A.rank_le_card_height; rw [hrank, Fintype.card_fin] at this; exact this
  obtain ⟨Q, X, hWeak⟩ := exists_isWeakQXFactorization hmn hA
  obtain ⟨hQP, hXX, hXnn, hAX⟩ := (isWeakQXFactorization_def A Q X).mp hWeak
  have hX_rank : X.rank = Fintype.card (Fin n) := by
    have hle1 : n ≤ X.rank := by
      calc n = A.rank := hrank.symm
        _ = (Q * X).rank := by rw [hAX]
        _ ≤ X.rank := rank_mul_le_right Q X
    have hle2 : X.rank ≤ n := by simpa using X.rank_le_card_width
    rw [Fintype.card_fin]; omega
  have hXU : IsUnit X :=
    mulVec_surjective_iff_isUnit.mp (mulVec_surjective_iff_rank_eq_card.mpr hX_rank)
  obtain ⟨hXC, hR₁_tri, hR₂_tri⟩ := isXMatrix_iff_weaverBlocks.mp hXX
  obtain ⟨hR₁_nn, hR₂_nn⟩ := (hXC.hasNonnegConeDiag_iff_weaverBlocks).mp hXnn
  obtain ⟨hU₁, hU₂⟩ := isUnit_fromWeaverBlocks_iff.mp (hXC.eq_fromWeaverBlocks ▸ hXU)
  have hpos1 : ∀ i : Fin (halfUp n), 0 < weaverBlock1 X i i := fun i ↦ by
    have hdet := ((weaverBlock1 X).isUnit_iff_isUnit_det.mp hU₁).ne_zero
    rw [det_of_isUpperTriangular hR₁_tri] at hdet
    exact lt_of_le_of_ne (hR₁_nn i) ((Finset.prod_ne_zero_iff.mp hdet) i (Finset.mem_univ i)).symm
  have hpos2 : ∀ i : Fin (halfDown n), 0 < weaverBlock2 X i i := fun i ↦ by
    have hdet := ((weaverBlock2 X).isUnit_iff_isUnit_det.mp hU₂).ne_zero
    rw [det_of_isUpperTriangular hR₂_tri] at hdet
    exact lt_of_le_of_ne (hR₂_nn i) ((Finset.prod_ne_zero_iff.mp hdet) i (Finset.mem_univ i)).symm
  exact ⟨Q, X, (isQXFactorization_def A Q X).mpr
    ⟨hQP, hXX, (hXC.hasPosConeDiag_iff_weaverBlocks).mpr ⟨hpos1, hpos2⟩, hAX⟩⟩

/-- **Existence and uniqueness of strict thin `QX` factorizations at full column rank**. -/
theorem existsUnique_isQXFactorization_of_rank_eq {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsCentrosymmetric A) (hrank : A.rank = n) :
    ∃! QX : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
      (IsQXFactorization A) QX.1 QX.2 := by
  obtain ⟨Q, X, hQX⟩ := exists_isQXFactorization_of_rank_eq hA hrank
  refine ⟨(Q, X), hQX, fun ⟨Q', X'⟩ hQX' ↦ ?_⟩
  obtain ⟨rfl, rfl⟩ := isQXFactorization_unique hQX' hQX; rfl

/-- Canonical perplectic factor `Q` of a full-column-rank centrosymmetric matrix `A` (`0` outside
that domain). -/
noncomputable def qxFactorQ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  by classical exact if h : IsCentrosymmetric A ∧ A.rank = n then
    (exists_isQXFactorization_of_rank_eq h.1 h.2).choose else 0
/-- Canonical `X`-type factor `X` of a full-column-rank centrosymmetric matrix `A` (`0` outside
that domain). -/
noncomputable def qxFactorX {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  by classical exact if h : IsCentrosymmetric A ∧ A.rank = n then
    (exists_isQXFactorization_of_rank_eq h.1 h.2).choose_spec.choose else 0
theorem qxFactorQ_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    qxFactorQ A = by classical exact if h : IsCentrosymmetric A ∧ A.rank = n then
      (exists_isQXFactorization_of_rank_eq h.1 h.2).choose else 0 := by rfl
theorem qxFactorX_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    qxFactorX A = by classical exact if h : IsCentrosymmetric A ∧ A.rank = n then
      (exists_isQXFactorization_of_rank_eq h.1 h.2).choose_spec.choose else 0 := by rfl
/-- Specification of `(qxFactorQ A, qxFactorX A)` on any full-column-rank centrosymmetric matrix. -/
theorem isQXFactorization_qxFactor {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsCentrosymmetric A) (hrank : A.rank = n) :
    (IsQXFactorization A) (qxFactorQ A) (qxFactorX A) := by
  classical have h : IsCentrosymmetric A ∧ A.rank = n := ⟨hA, hrank⟩
  simp only [qxFactorQ_def, qxFactorX_def, h]
  exact (exists_isQXFactorization_of_rank_eq h.1 h.2).choose_spec.choose_spec
/-- Any strict `QX` factorization of `A` equals `(qxFactorQ A, qxFactorX A)`. -/
theorem eq_qxFactor_of_isQXFactorization {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (h : (IsQXFactorization A) Q X) :
    Q = qxFactorQ A ∧ X = qxFactorX A :=
  isQXFactorization_unique h (isQXFactorization_qxFactor h.isCentrosymmetric h.rank_eq)

end QXExistenceAndUniqueness

/-! ### 4. Pseudoinverse, full-rank perturbation stability, and double-cone Cholesky bounds -/

section PinvAndPerturbationStability

/-- Closed-form Moore–Penrose pseudoinverse `A.pinv = X⁻¹ * Qᵀ` for any strict `QX` factorization
`A = Q * X`. -/
theorem IsQXFactorization.pinv_eq {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : (IsQXFactorization A) Q X) : A.pinv = X⁻¹ * Qᵀ := by
  obtain ⟨hQP, -, -, hAX⟩ := (isQXFactorization_def A Q X).mp hQX
  have hdet : IsUnit X.det := X.isUnit_iff_isUnit_det.mp hQX.isUnit_right
  have hAG : A * (X⁻¹ * Qᵀ) = Q * Qᵀ := by
    rw [hAX]
    calc (Q * X) * (X⁻¹ * Qᵀ) = Q * (X * X⁻¹) * Qᵀ := by simp only [Matrix.mul_assoc]
      _ = Q * Qᵀ := by rw [X.mul_nonsing_inv hdet, Matrix.mul_one]
  have hGA : (X⁻¹ * Qᵀ) * A = 1 := by
    rw [hAX]
    calc (X⁻¹ * Qᵀ) * (Q * X) = X⁻¹ * (Qᵀ * Q) * X := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQP.transpose_mul_self, Matrix.mul_one, X.nonsing_inv_mul hdet]
  refine pinv_eq_iff_isMoorePenroseInverse.mpr (isMoorePenroseInverse_iff.mpr ⟨?_, ?_, ?_, ?_⟩)
  · rw [hAG, hAX]
    calc (Q * Qᵀ) * (Q * X) = Q * (Qᵀ * Q) * X := by simp only [Matrix.mul_assoc]
      _ = Q * X := by rw [hQP.transpose_mul_self, Matrix.mul_one]
  · rw [hGA, Matrix.one_mul]
  · rw [IsHermitian, hAG, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]
  · rw [hGA]; exact isHermitian_one
/-- Left inverse identity `A.pinv * A = 1` for a strict `QX` factorization. -/
theorem IsQXFactorization.pinv_mul_self {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : (IsQXFactorization A) Q X) : A.pinv * A = 1 := by
  obtain ⟨hQP, -, -, hAX⟩ := (isQXFactorization_def A Q X).mp hQX
  rw [hQX.pinv_eq, hAX]
  calc (X⁻¹ * Qᵀ) * (Q * X) = X⁻¹ * (Qᵀ * Q) * X := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hQP.transpose_mul_self, Matrix.mul_one,
        X.nonsing_inv_mul (X.isUnit_iff_isUnit_det.mp hQX.isUnit_right)]
/-- Range-projector identity `A * A.pinv = Q * Qᵀ` for a strict `QX` factorization. -/
theorem IsQXFactorization.mul_pinv {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : (IsQXFactorization A) Q X) : A * A.pinv = Q * Qᵀ := by
  obtain ⟨-, -, -, hAX⟩ := (isQXFactorization_def A Q X).mp hQX
  rw [hQX.pinv_eq, hAX]
  calc (Q * X) * (X⁻¹ * Qᵀ) = Q * (X * X⁻¹) * Qᵀ := by simp only [Matrix.mul_assoc]
    _ = Q * Qᵀ := by rw [X.mul_nonsing_inv (X.isUnit_iff_isUnit_det.mp hQX.isUnit_right),
        Matrix.mul_one]
/-- Spectral-norm preservation `spectralNorm A = spectralNorm X` in a `QX` factorization. -/
theorem IsQXFactorization.spectralNorm_eq {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : (IsQXFactorization A) Q X) :
    spectralNorm A = spectralNorm X := by
  obtain ⟨hQP, -, -, hAX⟩ := (isQXFactorization_def A Q X).mp hQX
  rw [hAX, spectralNorm_mul_of_transpose_mul_self hQP.transpose_mul_self]
/-- Frobenius-norm preservation `frobNorm A = frobNorm X` in a `QX` factorization. -/
theorem IsQXFactorization.frobNorm_eq {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : (IsQXFactorization A) Q X) :
    frobNorm A = frobNorm X := by
  obtain ⟨hQP, -, -, hAX⟩ := (isQXFactorization_def A Q X).mp hQX
  rw [hAX, frobNorm_mul_of_transpose_mul_self hQP.transpose_mul_self]
/-- Pseudoinverse spectral-norm identity `spectralNorm A.pinv = X⁻¹.spectralNorm`. -/
theorem IsQXFactorization.spectralNorm_pinv_eq {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : (IsQXFactorization A) Q X) :
    spectralNorm A.pinv = spectralNorm X⁻¹ := by
  obtain ⟨hQP, -, -, -⟩ := (isQXFactorization_def A Q X).mp hQX
  rw [hQX.pinv_eq, spectralNorm_mul_transpose_of_transpose_mul_self hQP.transpose_mul_self]
/-- Condition-number identity `kappa2 A = X.l2CondNumber` for a strict `QX` factorization. -/
theorem IsQXFactorization.kappa2_eq {m n : ℕ} {A Q : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : (IsQXFactorization A) Q X) :
    kappa2 A = X.l2CondNumber := by
  open scoped Matrix.Norms.L2Operator in
  rw [kappa2_def, hQX.spectralNorm_eq, hQX.spectralNorm_pinv_eq, l2CondNumber_def,
    spectralNorm_eq_l2_opNorm, spectralNorm_eq_l2_opNorm]
/-- Right-pseudoinverse spectral-norm identity `spectralNorm (B * A.pinv) = spectralNorm (B * X⁻¹)`.
-/
theorem IsQXFactorization.spectralNorm_mul_pinv_eq {m n p : ℕ}
    {A Q : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hQX : (IsQXFactorization A) Q X) (B : Matrix (Fin p) (Fin n) ℝ) :
    spectralNorm (B * A.pinv) = spectralNorm (B * X⁻¹) := by
  obtain ⟨hQP, -, -, -⟩ := (isQXFactorization_def A Q X).mp hQX
  rw [hQX.pinv_eq, ← Matrix.mul_assoc,
    spectralNorm_mul_transpose_of_transpose_mul_self hQP.transpose_mul_self]
/-- Right-pseudoinverse Frobenius-norm identity `frobNorm (B * A.pinv) = frobNorm (B * X⁻¹)`. -/
theorem IsQXFactorization.frobNorm_mul_pinv_eq {m n p : ℕ}
    {A Q : Matrix (Fin m) (Fin n) ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hQX : (IsQXFactorization A) Q X) (B : Matrix (Fin p) (Fin n) ℝ) :
    frobNorm (B * A.pinv) = frobNorm (B * X⁻¹) := by
  obtain ⟨hQP, -, -, -⟩ := (isQXFactorization_def A Q X).mp hQX
  rw [hQX.pinv_eq, ← Matrix.mul_assoc,
    frobNorm_mul_transpose_of_transpose_mul_self hQP.transpose_mul_self]

/-- **Full-column-rank perturbation stability**: if `A` admits a strict `QX` factorization and
`spectralNorm (ΔA * A.pinv) < 1`, then `(A + ΔA).rank = n`. -/
theorem rank_add_eq_of_spectralNorm_mul_pinv_lt_one {m n : ℕ} {A Q ΔA : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : (IsQXFactorization A) Q X)
    (hpert : spectralNorm (ΔA * A.pinv) < 1) : (A + ΔA).rank = n := by
  have hfac : A + ΔA = (1 + ΔA * A.pinv) * A := by
    calc A + ΔA = (1 : Matrix (Fin m) (Fin m) ℝ) * A + ΔA * (A.pinv * A) := by
          rw [Matrix.one_mul, hQX.pinv_mul_self, Matrix.mul_one]
      _ = (1 + ΔA * A.pinv) * A := by rw [Matrix.add_mul, Matrix.mul_assoc]
  have hunit : IsUnit (1 + ΔA * A.pinv) := by
    open scoped Matrix.Norms.L2Operator in refine isUnit_of_l2_opNorm_sub_one_lt_one ?_
    rwa [add_sub_cancel_left, ← spectralNorm_eq_l2_opNorm]
  have hinjA : Function.Injective A.mulVec := fun u v huv ↦ by
    simpa only [mulVec_mulVec, hQX.pinv_mul_self, one_mulVec] using congrArg (A.pinv *ᵥ ·) huv
  have hinj : Function.Injective (A + ΔA).mulVecLin := fun u v huv ↦ hinjA <|
    (mulVec_injective_iff_isUnit.mpr hunit) (by simpa only [mulVecLin_apply, hfac, mulVec_mulVec]
      using huv)
  rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
/-- **Existence and uniqueness of perturbed `QX` factorizations**: under
`(IsQXFactorization A) Q X`, `IsCentrosymmetric ΔA`, and `spectralNorm (ΔA * A.pinv) < 1`, there
exist unique perturbations `(ΔQ, ΔX)` such that `IsQXFactorization (A + ΔA) (Q + ΔQ) (X + ΔX)`. -/
theorem existsUnique_perturbation_isQXFactorization {m n : ℕ} {A Q ΔA : Matrix (Fin m) (Fin n) ℝ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hQX : (IsQXFactorization A) Q X)
    (hΔA : IsCentrosymmetric ΔA) (hpert : spectralNorm (ΔA * A.pinv) < 1) :
    ∃! dQX : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ,
      IsQXFactorization (A + ΔA) (Q + dQX.1) (X + dQX.2) := by
  obtain ⟨⟨Q', X'⟩, hQX', huniq⟩ := existsUnique_isQXFactorization_of_rank_eq
    (hQX.isCentrosymmetric.add hΔA) (rank_add_eq_of_spectralNorm_mul_pinv_lt_one hQX hpert)
  refine ⟨(Q' - Q, X' - X), by simpa only [add_sub_cancel] using hQX', fun ⟨dQ, dX⟩ hd ↦ ?_⟩
  have heq := Prod.mk.inj (huniq (Q + dQ, X + dX) hd)
  exact Prod.ext (eq_sub_of_add_eq' heq.1) (eq_sub_of_add_eq' heq.2)
private lemma norm_sq_toLp_mulVec_eq_dotProduct_transpose_mul {p n : ℕ}
    (M : Matrix (Fin p) (Fin n) ℝ) (y : Fin n → ℝ) :
    ‖WithLp.toLp 2 (M *ᵥ y)‖ ^ 2 = y ⬝ᵥ ((Mᵀ * M) *ᵥ y) := by
  have h1 : ‖WithLp.toLp 2 (M *ᵥ y)‖ ^ 2 = (M *ᵥ y) ⬝ᵥ (M *ᵥ y) := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]
  rw [h1, dotProduct_mulVec (M *ᵥ y) M y, dotProduct_comm, ← mulVec_transpose, mulVec_mulVec]
/-- Inverse spectral-norm bound `U⁻¹.spectralNorm ≤ 1` whenever `IsUnit U` and
`Uᵀ * U = 1 + Fᵀ * F`. -/
theorem spectralNorm_inv_le_one_of_transpose_mul_self_eq_one_add {p n : ℕ}
    {F : Matrix (Fin p) (Fin n) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hU : IsUnit U) (hgram : Uᵀ * U = 1 + Fᵀ * F) : spectralNorm U⁻¹ ≤ 1 := by
  have hdet : IsUnit U.det := U.isUnit_iff_isUnit_det.mp hU
  rw [spectralNorm_le_iff zero_le_one]; intro x
  let y : Fin n → ℝ := U⁻¹ *ᵥ x
  have hUy : U *ᵥ y = x := by dsimp [y]; rw [mulVec_mulVec, U.mul_nonsing_inv hdet, one_mulVec]
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg zero_le_one (norm_nonneg _))).mp ?_
  change ‖WithLp.toLp 2 y‖ ^ 2 ≤ (1 * ‖WithLp.toLp 2 x‖) ^ 2
  rw [one_mul, ← hUy, norm_sq_toLp_mulVec_eq_dotProduct_transpose_mul U y, hgram,
    add_mulVec, one_mulVec, dotProduct_add, ← norm_sq_toLp_mulVec_eq_dotProduct_transpose_mul F y]
  have hy_dot : ‖WithLp.toLp 2 y‖ ^ 2 = y ⬝ᵥ y := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]
  linarith [sq_nonneg ‖WithLp.toLp 2 (F *ᵥ y)‖]
/-- Spectral-norm upper bound `spectralNorm U ≤ √(1 + spectralNorm F ^ 2)` when
`Uᵀ * U = 1 + Fᵀ * F`. -/
theorem spectralNorm_le_sqrt_one_add_of_transpose_mul_self_eq_one_add {p n : ℕ}
    {F : Matrix (Fin p) (Fin n) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hgram : Uᵀ * U = 1 + Fᵀ * F) : spectralNorm U ≤ Real.sqrt (1 + spectralNorm F ^ 2) := by
  refine (sq_le_sq₀ (spectralNorm_nonneg U) (Real.sqrt_nonneg _)).mp ?_
  rw [Real.sq_sqrt (by positivity), sq, ← spectralNorm_transpose_mul_self U, hgram]
  calc (spectralNorm (1 + Fᵀ * F))
      ≤ spectralNorm (1 : Matrix (Fin n) (Fin n) ℝ) + spectralNorm (Fᵀ * F) :=
        spectralNorm_add_le _ _
    _ ≤ 1 + spectralNorm F ^ 2 := by
        rw [spectralNorm_transpose_mul_self, ← sq]; linarith [spectralNorm_one_le (I := Fin n)]

/-- Exact spectral norm `spectralNorm U = √(1 + spectralNorm F ^ 2)` when `0 < n` and
`Uᵀ * U = 1 + Fᵀ * F`. -/
theorem spectralNorm_eq_sqrt_one_add_of_transpose_mul_self_eq_one_add {p n : ℕ} (hn : 0 < n)
    {F : Matrix (Fin p) (Fin n) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hgram : Uᵀ * U = 1 + Fᵀ * F) :
    spectralNorm U = Real.sqrt (1 + spectralNorm F ^ 2) := by
  refine le_antisymm (spectralNorm_le_sqrt_one_add_of_transpose_mul_self_eq_one_add hgram) ?_
  refine (sq_le_sq₀ (Real.sqrt_nonneg _) (spectralNorm_nonneg U)).mp ?_
  rw [Real.sq_sqrt (by positivity), sq (spectralNorm U), ← spectralNorm_transpose_mul_self U]
  by_cases hF0 : spectralNorm F = 0
  · have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    rw [hgram, spectralNorm_eq_zero_iff.mp hF0, Matrix.mul_zero, add_zero, spectralNorm_one,
      spectralNorm_zero]; norm_num
  · have hF_pos : 0 < spectralNorm F := lt_of_le_of_ne (spectralNorm_nonneg F) (Ne.symm hF0)
    have hle_F : spectralNorm F ≤ Real.sqrt (max 0 (spectralNorm (Uᵀ * U) - 1)) := by
      rw [spectralNorm_le_iff (Real.sqrt_nonneg _)]; intro y
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
      rw [mul_pow, Real.sq_sqrt (le_max_left _ _)]
      have hy_dot : ‖WithLp.toLp 2 y‖ ^ 2 = y ⬝ᵥ y := by
        rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, sq]
      have hexpand : ‖WithLp.toLp 2 y‖ ^ 2 + ‖WithLp.toLp 2 (F *ᵥ y)‖ ^ 2 =
          y ⬝ᵥ ((Uᵀ * U) *ᵥ y) := by
        rw [hy_dot, norm_sq_toLp_mulVec_eq_dotProduct_transpose_mul F y, hgram,
          add_mulVec, one_mulVec, dotProduct_add]
      have hcs : y ⬝ᵥ ((Uᵀ * U) *ᵥ y) ≤ spectralNorm (Uᵀ * U) * ‖WithLp.toLp 2 y‖ ^ 2 := by
        have hinner : y ⬝ᵥ ((Uᵀ * U) *ᵥ y) = @inner ℝ (EuclideanSpace ℝ (Fin n)) _
            (WithLp.toLp 2 y) (WithLp.toLp 2 ((Uᵀ * U) *ᵥ y)) := by
          rw [PiLp.inner_apply]; simp [dotProduct, mul_comm]
        rw [hinner]
        exact (real_inner_le_norm _ _).trans <|
          (mul_le_mul_of_nonneg_left (spectralNorm_mulVec_le (Uᵀ * U) y) (norm_nonneg _)).trans_eq
            (by ring)
      nlinarith [mul_le_mul_of_nonneg_right (le_max_right 0 (spectralNorm (Uᵀ * U) - 1))
        (sq_nonneg ‖WithLp.toLp 2 y‖)]
    have hsq := pow_le_pow_left₀ (spectralNorm_nonneg F) hle_F 2
    rw [Real.sq_sqrt (le_max_left _ _)] at hsq
    have hpos_max : 0 < max 0 (spectralNorm (Uᵀ * U) - 1) :=
      lt_of_lt_of_le (sq_pos_of_pos hF_pos) hsq
    rw [max_eq_right (le_of_not_gt fun hlt ↦ (max_eq_left hlt.le ▸ hpos_max).false)] at hsq
    linarith

private lemma existsUnique_upperTriangular_cholesky_one_add {q k : ℕ}
    (G : Matrix (Fin q) (Fin k) ℝ) :
    ∃! R : Matrix (Fin k) (Fin k) ℝ,
      R.IsUpperTriangular ∧ (∀ i : Fin k, 0 < R i i) ∧ Rᵀ * R = 1 + Gᵀ * G := by
  let M : Matrix (Fin (k + q)) (Fin k) ℝ := Matrix.of fun (i : Fin (k + q)) (j : Fin k) ↦
    if hi : (i : ℕ) < k then (1 : Matrix (Fin k) (Fin k) ℝ) ⟨(i : ℕ), hi⟩ j
    else G ⟨(i : ℕ) - k, by have := i.isLt; omega⟩ j
  have hM_gram : Mᵀ * M = 1 + Gᵀ * G := by
    ext i j; rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply,
      ← finSumFinEquiv.sum_comp, Fintype.sum_sum_type]
    congr 1
    · rw [Finset.sum_eq_single i]
      · by_cases hij : i = j <;> simp [M, Matrix.one_apply, hij]
      · intro r _ hri; simp [M, Matrix.one_apply, hri]
      · exact fun h ↦ absurd (Finset.mem_univ i) h
    · exact Finset.sum_congr rfl fun r _ ↦ by simp [M]
  have hM_rank : M.rank = k := by
    have hinj : Function.Injective M.mulVecLin := fun u v huv ↦ funext fun j ↦ by
      simpa [M, mulVec, dotProduct, Matrix.one_apply] using congrFun huv (Fin.castAdd q j)
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  obtain ⟨W, R, hW, hR_tri, -, hMR, hR_pos_imp⟩ :=
    exists_thin_qr_factorization (Nat.le_add_right k q) M
  have hR_pos : ∀ j : Fin k, 0 < R j j := hR_pos_imp hM_rank
  have hR_gram : Rᵀ * R = 1 + Gᵀ * G := by
    have hWR := hW.conjTranspose_mul_self_mul R
    rw [← hMR, conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial] at hWR
    exact hWR.symm.trans hM_gram
  refine ⟨R, ⟨hR_tri, hR_pos, hR_gram⟩, fun R' ⟨hR'_tri, hR'_pos, hR'_gram⟩ ↦ ?_⟩
  have hL : R'ᵀ = Rᵀ := IsLowerTriangular.eq_of_mul_transpose_self_eq
    hR'_tri.transpose hR_tri.transpose hR'_pos hR_pos
    (by simpa only [transpose_transpose] using hR'_gram.trans hR_gram.symm)
  simpa only [transpose_transpose] using congrArg Matrix.transpose hL

private lemma upperTriangular_cholesky_bounds {q k : ℕ}
    {G : Matrix (Fin q) (Fin k) ℝ} {R : Matrix (Fin k) (Fin k) ℝ}
    (hR_tri : R.IsUpperTriangular) (hR_pos : ∀ i : Fin k, 0 < R i i)
    (hgram : Rᵀ * R = 1 + Gᵀ * G) :
    (∀ i : Fin k, 1 ≤ R i i) ∧
      (∀ w : Fin k → ℝ, frobNorm ((R - 1) * diagonal w) ^ 2 ≤ frobNorm (G * diagonal w) ^ 2) ∧
      2 * (1 - R⁻¹).trace ≤ frobNorm G ^ 2 := by
  have hdet : IsUnit R.det := by
    rw [det_of_isUpperTriangular hR_tri, isUnit_iff_ne_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ (hR_pos i).ne'
  let _ : Invertible R := invertibleOfIsUnitDet R hdet
  have hinv_norm : spectralNorm R⁻¹ ≤ 1 := spectralNorm_inv_le_one_of_transpose_mul_self_eq_one_add
    (R.isUnit_iff_isUnit_det.mpr hdet) hgram
  have hinv_diag : ∀ i : Fin k, R⁻¹ i i = (R i i)⁻¹ := fun i ↦
    eq_inv_of_mul_eq_one_left (inv_apply_diag_mul_of_isUpperTriangular hR_tri i)
  have hge1 : ∀ i : Fin k, 1 ≤ R i i := fun i ↦ (inv_le_one₀ (hR_pos i)).mp <| by
    have habs := (abs_apply_le_spectralNorm R⁻¹ i i).trans hinv_norm
    rwa [hinv_diag i, abs_of_pos (inv_pos.mpr (hR_pos i))] at habs
  have hcol_eq : ∀ j : Fin k, ∑ i : Fin k, R i j ^ 2 = 1 + ∑ r : Fin q, G r j ^ 2 := fun j ↦ by
    simpa only [Matrix.mul_apply, transpose_apply, Matrix.add_apply, Matrix.one_apply_eq, sq]
      using congrFun (congrFun hgram j) j
  have hcol_sub : ∀ j : Fin k, ∑ i : Fin k, (R - 1) i j ^ 2 ≤ ∑ r : Fin q, G r j ^ 2 := fun j ↦ by
    have hterm : ∀ i : Fin k, (R - 1) i j ^ 2 =
        R i j ^ 2 - (if i = j then 2 * R j j - 1 else 0) := fun i ↦ by
      by_cases hij : i = j
      · subst hij; simp only [Matrix.sub_apply, Matrix.one_apply_eq, ↓reduceIte]; ring
      · simp only [Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero, hij, ↓reduceIte]
    have hexp : ∑ i : Fin k, (R - 1) i j ^ 2 = (∑ i : Fin k, R i j ^ 2) - (2 * R j j - 1) := by
      calc ∑ i : Fin k, (R - 1) i j ^ 2
          = ∑ i : Fin k, (R i j ^ 2 - (if i = j then 2 * R j j - 1 else 0)) :=
            Finset.sum_congr rfl fun i _ ↦ hterm i
        _ = (∑ i : Fin k, R i j ^ 2) - ∑ i : Fin k, (if i = j then 2 * R j j - 1 else 0) :=
            Finset.sum_sub_distrib _ _
        _ = (∑ i : Fin k, R i j ^ 2) - (2 * R j j - 1) := by simp
    linarith [hcol_eq j, hge1 j]
  refine ⟨hge1, fun w ↦ ?_, ?_⟩
  · rw [frobNorm_sq_eq_sum, frobNorm_sq_eq_sum]
    calc ∑ i : Fin k, ∑ j : Fin k, ((R - 1) * diagonal w) i j ^ 2
        = ∑ j : Fin k, ∑ i : Fin k, ((R - 1) i j * w j) ^ 2 := by
          rw [Finset.sum_comm]; simp only [mul_diagonal]
      _ ≤ ∑ j : Fin k, ∑ r : Fin q, (G r j * w j) ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          have h1 : ∑ i : Fin k, ((R - 1) i j * w j) ^ 2 =
              w j ^ 2 * ∑ i : Fin k, (R - 1) i j ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          have h2 : ∑ r : Fin q, (G r j * w j) ^ 2 = w j ^ 2 * ∑ r : Fin q, G r j ^ 2 := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
          rw [h1, h2]; exact mul_le_mul_of_nonneg_left (hcol_sub j) (sq_nonneg (w j))
      _ = ∑ r : Fin q, ∑ j : Fin k, (G * diagonal w) r j ^ 2 := by
          rw [Finset.sum_comm]; simp only [mul_diagonal]
  · rw [trace, frobNorm_sq_eq_sum, Finset.mul_sum]
    calc ∑ j : Fin k, 2 * (1 - R⁻¹).diag j
        ≤ ∑ j : Fin k, ∑ r : Fin q, G r j ^ 2 := Finset.sum_le_sum fun j _ ↦ by
          simp only [diag_apply, Matrix.sub_apply, Matrix.one_apply_eq, hinv_diag j]
          have ht : 1 ≤ R j j := hge1 j
          have ht_pos : 0 < R j j := hR_pos j
          have hmul : 0 ≤ R j j * (R j j ^ 2 - 1 - 2 * (1 - (R j j)⁻¹)) := by
            have hid : R j j * (R j j ^ 2 - 1 - 2 * (1 - (R j j)⁻¹)) =
                (R j j - 1) ^ 2 * (R j j + 2) := by
              have hne : R j j ≠ 0 := ht_pos.ne'; field_simp; ring
            rw [hid]; positivity
          have hscalar : 2 * (1 - (R j j)⁻¹) ≤ R j j ^ 2 - 1 := by
            linarith [nonneg_of_mul_nonneg_right hmul ht_pos]
          have hdiag_le : R j j ^ 2 ≤ ∑ i : Fin k, R i j ^ 2 :=
            Finset.single_le_sum (fun i _ ↦ sq_nonneg (R i j)) (Finset.mem_univ j)
          linarith [hcol_eq j]
      _ = ∑ r : Fin q, ∑ j : Fin k, G r j ^ 2 := Finset.sum_comm

private lemma weaverBlocks_gram_one_add {p n : ℕ}
    {F : Matrix (Fin p) (Fin n) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hF : IsCentrosymmetric F) (hUC : IsCentrosymmetric U) (hgram : Uᵀ * U = 1 + Fᵀ * F) :
    ((weaverBlock1 U)ᵀ * weaverBlock1 U = 1 + (weaverBlock1 F)ᵀ * weaverBlock1 F) ∧
      ((weaverBlock2 U)ᵀ * weaverBlock2 U = 1 + (weaverBlock2 F)ᵀ * weaverBlock2 F) :=
  ⟨by rw [← weaverBlock1_transpose, ← hUC.transpose.weaverBlock1_mul hUC, hgram, weaverBlock1_add,
      weaverBlock1_one, hF.transpose.weaverBlock1_mul hF, weaverBlock1_transpose],
    by rw [← weaverBlock2_transpose, ← hUC.transpose.weaverBlock2_mul hUC, hgram, weaverBlock2_add,
      weaverBlock2_one, hF.transpose.weaverBlock2_mul hF, weaverBlock2_transpose]⟩

/-- **Existence and uniqueness of the double-cone Cholesky factor**: for every centrosymmetric
`F : Matrix (Fin p) (Fin n) ℝ`, there exists a unique `X`-type matrix `U` satisfying
`HasPosConeDiag U` and `Uᵀ * U = 1 + Fᵀ * F`. -/
theorem existsUnique_isXMatrix_hasPosConeDiag_transpose_mul_self_eq_one_add {p n : ℕ}
    {F : Matrix (Fin p) (Fin n) ℝ} (hF : IsCentrosymmetric F) :
    ∃! U : Matrix (Fin n) (Fin n) ℝ,
      IsXMatrix U ∧ HasPosConeDiag U ∧ Uᵀ * U = 1 + Fᵀ * F := by
  obtain ⟨R₁, ⟨hR₁_tri, hR₁_pos, hR₁_gram⟩, hR₁_uniq⟩ :=
    existsUnique_upperTriangular_cholesky_one_add (weaverBlock1 F)
  obtain ⟨R₂, ⟨hR₂_tri, hR₂_pos, hR₂_gram⟩, hR₂_uniq⟩ :=
    existsUnique_upperTriangular_cholesky_one_add (weaverBlock2 F)
  let U : Matrix (Fin n) (Fin n) ℝ := fromWeaverBlocks R₁ R₂
  have hUC : IsCentrosymmetric U := isCentrosymmetric_fromWeaverBlocks R₁ R₂
  have hUX : IsXMatrix U := by
    rw [isXMatrix_iff_weaverBlocks]
    simpa only [U, weaverBlock1_fromWeaverBlocks, weaverBlock2_fromWeaverBlocks]
      using ⟨hUC, hR₁_tri, hR₂_tri⟩
  have hUpos : HasPosConeDiag U := by
    rw [hUC.hasPosConeDiag_iff_weaverBlocks]
    simpa only [U, weaverBlock1_fromWeaverBlocks, weaverBlock2_fromWeaverBlocks]
      using ⟨hR₁_pos, hR₂_pos⟩
  have hUgram : Uᵀ * U = 1 + Fᵀ * F := by
    calc Uᵀ * U = fromWeaverBlocks (R₁ᵀ * R₁) (R₂ᵀ * R₂) := by
          dsimp [U]; rw [fromWeaverBlocks_transpose, fromWeaverBlocks_mul]
      _ = 1 + Fᵀ * F := by
          rw [hR₁_gram, hR₂_gram, fromWeaverBlocks_add, fromWeaverBlocks_one,
            ← fromWeaverBlocks_mul, ← weaverBlock1_transpose, ← weaverBlock2_transpose,
            ← hF.transpose.eq_fromWeaverBlocks, ← hF.eq_fromWeaverBlocks]
  refine ⟨U, ⟨hUX, hUpos, hUgram⟩, fun U' ⟨hU'X, hU'pos, hU'gram⟩ ↦ ?_⟩
  obtain ⟨hU'C, hU'₁_tri, hU'₂_tri⟩ := isXMatrix_iff_weaverBlocks.mp hU'X
  obtain ⟨hU'₁_pos, hU'₂_pos⟩ := (hU'C.hasPosConeDiag_iff_weaverBlocks).mp hU'pos
  obtain ⟨hU'₁_gram, hU'₂_gram⟩ := weaverBlocks_gram_one_add hF hU'C hU'gram
  rw [hU'C.eq_fromWeaverBlocks, hR₁_uniq (weaverBlock1 U') ⟨hU'₁_tri, hU'₁_pos, hU'₁_gram⟩,
    hR₂_uniq (weaverBlock2 U') ⟨hU'₂_tri, hU'₂_pos, hU'₂_gram⟩]

/-- **Weighted columnwise Frobenius bound** for the double-cone Cholesky factor `U` of
`1 + Fᵀ * F`: for any centrosymmetric `d : Fin n → ℝ` (`∀ i, d i.rev = d i`),
`frobNorm ((U - 1) * diagonal d) ≤ frobNorm (F * diagonal d)`. -/
theorem frobNorm_sub_one_mul_diagonal_le_of_transpose_mul_self_eq_one_add {p n : ℕ}
    {F : Matrix (Fin p) (Fin n) ℝ} {U : Matrix (Fin n) (Fin n) ℝ} {d : Fin n → ℝ}
    (hF : IsCentrosymmetric F) (hU : IsXMatrix U) (hpos : HasPosConeDiag U)
    (hgram : Uᵀ * U = 1 + Fᵀ * F) (hd : ∀ i : Fin n, d i.rev = d i) :
    frobNorm ((U - 1) * diagonal d) ≤ frobNorm (F * diagonal d) := by
  obtain ⟨hUC, hR₁_tri, hR₂_tri⟩ := isXMatrix_iff_weaverBlocks.mp hU
  obtain ⟨hR₁_pos, hR₂_pos⟩ := (hUC.hasPosConeDiag_iff_weaverBlocks).mp hpos
  have hDC : IsCentrosymmetric (diagonal d) := isCentrosymmetric_diagonal_iff.mpr hd
  obtain ⟨hd1, hd2⟩ := weaverBlocks_diagonal hd
  obtain ⟨h₁_gram, h₂_gram⟩ := weaverBlocks_gram_one_add hF hUC hgram
  have hb1 := (upperTriangular_cholesky_bounds hR₁_tri hR₁_pos h₁_gram).2.1
    (fun q ↦ d ⟨(q : ℕ), lt_of_lt_of_le q.isLt (halfUp_le_self n)⟩)
  have hb2 := (upperTriangular_cholesky_bounds hR₂_tri hR₂_pos h₂_gram).2.1
    (fun q ↦ d ⟨(q : ℕ), lt_of_lt_of_le q.isLt (halfDown_le_self n)⟩)
  refine (sq_le_sq₀ (frobNorm_nonneg ((U - 1) * diagonal d))
    (frobNorm_nonneg (F * diagonal d))).mp ?_
  rw [((hUC.sub isCentrosymmetric_one).mul hDC).frobNorm_sq_eq_weaverBlocks,
    (hF.mul hDC).frobNorm_sq_eq_weaverBlocks,
    (hUC.sub isCentrosymmetric_one).weaverBlock1_mul hDC,
    (hUC.sub isCentrosymmetric_one).weaverBlock2_mul hDC,
    hF.weaverBlock1_mul hDC, hF.weaverBlock2_mul hDC,
    weaverBlock1_sub, weaverBlock1_one, weaverBlock2_sub, weaverBlock2_one, hd1, hd2]
  exact add_le_add hb1 hb2

/-- Unweighted Frobenius bound `(frobNorm (U - 1)) ≤ frobNorm F` for the double-cone Cholesky factor
`U` of `1 + Fᵀ * F`. -/
theorem frobNorm_sub_one_le_of_transpose_mul_self_eq_one_add {p n : ℕ}
    {F : Matrix (Fin p) (Fin n) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hF : IsCentrosymmetric F) (hU : IsXMatrix U) (hpos : HasPosConeDiag U)
    (hgram : Uᵀ * U = 1 + Fᵀ * F) : frobNorm (U - 1) ≤ frobNorm F := by
  simpa only [diagonal_one, Matrix.mul_one] using
    frobNorm_sub_one_mul_diagonal_le_of_transpose_mul_self_eq_one_add
      (d := fun _ ↦ 1) hF hU hpos hgram (fun _ ↦ rfl)

/-- **Orthogonal factor `QX` factorization and Frobenius trace bound**: if `Q₁` has perplectic
orthogonal columns, `F` is centrosymmetric with `Q₁ᵀ * F = 0`, and `U` is the positive-cone-diagonal
`X`-type Cholesky factor of `1 + Fᵀ * F`, then `Q₂ := (Q₁ + F) * U⁻¹` yields the strict `QX`
factorization `IsQXFactorization (Q₁ + F) Q₂ U` and satisfies `frobNorm (Q₂ - Q₁) ≤ frobNorm F`. -/
theorem isQXFactorization_and_frobNorm_sub_le_of_transpose_mul_eq_zero {m n : ℕ}
    {Q₁ F : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hQ₁ : IsPerplecticCols Q₁) (hF : IsCentrosymmetric F) (horth : Q₁ᵀ * F = 0)
    (hU : IsXMatrix U) (hpos : HasPosConeDiag U) (hgram : Uᵀ * U = 1 + Fᵀ * F) :
    let Q₂ : Matrix (Fin m) (Fin n) ℝ := (Q₁ + F) * U⁻¹
    IsQXFactorization (Q₁ + F) Q₂ U ∧ frobNorm (Q₂ - Q₁) ≤ frobNorm F := by
  intro Q₂
  have hU_unit : IsUnit U := hU.isUnit_of_hasPosConeDiag hpos
  have hdet : IsUnit U.det := U.isUnit_iff_isUnit_det.mp hU_unit
  have hFtQ₁ : Fᵀ * Q₁ = 0 := by
    simpa only [transpose_mul, transpose_transpose, transpose_zero] using
      congrArg Matrix.transpose horth
  have hQ₁F_gram : (Q₁ + F)ᵀ * (Q₁ + F) = Uᵀ * U := by
    rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, hQ₁.transpose_mul_self,
      horth, hFtQ₁, add_zero, zero_add, hgram]
  have hQ₂_orth : Q₂ᵀ * Q₂ = 1 := by
    dsimp [Q₂]
    calc ((Q₁ + F) * U⁻¹)ᵀ * ((Q₁ + F) * U⁻¹)
        = (U⁻¹)ᵀ * (Uᵀ * U) * U⁻¹ := by
          rw [← hQ₁F_gram]; simp only [transpose_mul, Matrix.mul_assoc]
      _ = (U * U⁻¹)ᵀ * (U * U⁻¹) := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [U.mul_nonsing_inv hdet, transpose_one, Matrix.one_mul]
  have hQ₂P : IsPerplecticCols Q₂ := isPerplecticCols_iff_centrosymmetric_and_orthogonalCols.mpr
    ⟨(hQ₁.isCentrosymmetric.add hF).mul hU.isCentrosymmetric.inv, hQ₂_orth⟩
  have hfac : Q₁ + F = Q₂ * U := by
    dsimp [Q₂]; rw [Matrix.mul_assoc, U.nonsing_inv_mul hdet, Matrix.mul_one]
  refine ⟨(isQXFactorization_def (Q₁ + F) Q₂ U).mpr ⟨hQ₂P, hU, hpos, hfac⟩,
    (sq_le_sq₀ (frobNorm_nonneg (Q₂ - Q₁)) (frobNorm_nonneg F)).mp ?_⟩
  have hQ₁Q₂ : Q₁ᵀ * Q₂ = U⁻¹ := by
    dsimp [Q₂]; rw [← Matrix.mul_assoc, Matrix.mul_add, hQ₁.transpose_mul_self, horth,
      add_zero, Matrix.one_mul]
  have htrace_diff : frobNorm (Q₂ - Q₁) ^ 2 = 2 * (1 - U⁻¹).trace := by
    rw [frobNorm_sq_eq_trace_transpose_mul, transpose_sub, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, hQ₂_orth, hQ₁.transpose_mul_self, hQ₁Q₂]
    have hQ₂Q₁ : Q₂ᵀ * Q₁ = (U⁻¹)ᵀ := by
      simpa only [transpose_mul, transpose_transpose] using congrArg Matrix.transpose hQ₁Q₂
    rw [hQ₂Q₁, trace_sub, trace_sub, trace_sub, trace_transpose, trace_sub]; ring
  obtain ⟨hUC, hR₁_tri, hR₂_tri⟩ := isXMatrix_iff_weaverBlocks.mp hU
  obtain ⟨hR₁_pos, hR₂_pos⟩ := (hUC.hasPosConeDiag_iff_weaverBlocks).mp hpos
  obtain ⟨hinv1, hinv2⟩ := hUC.weaverBlocks_inv hU_unit
  obtain ⟨h₁_gram, h₂_gram⟩ := weaverBlocks_gram_one_add hF hUC hgram
  have ht1 := (upperTriangular_cholesky_bounds hR₁_tri hR₁_pos h₁_gram).2.2
  have ht2 := (upperTriangular_cholesky_bounds hR₂_tri hR₂_pos h₂_gram).2.2
  have htr_split : (1 - U⁻¹).trace =
      (1 - (weaverBlock1 U)⁻¹).trace + (1 - (weaverBlock2 U)⁻¹).trace := by
    conv_lhs =>
      rw [(isCentrosymmetric_one.sub hUC.inv).eq_fromWeaverBlocks, weaverBlock1_sub,
        weaverBlock1_one, hinv1, weaverBlock2_sub, weaverBlock2_one, hinv2, trace_fromWeaverBlocks]
  rw [htrace_diff, htr_split, hF.frobNorm_sq_eq_weaverBlocks]
  linarith

end PinvAndPerturbationStability

end Papers.arxiv_2502_04698
