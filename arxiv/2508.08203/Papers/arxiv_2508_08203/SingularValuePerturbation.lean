module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chi-Kwong Li, Ren-Cang Li, "A Note on
   Eigenvalues of Perturbed Hermitian Matrices", arXiv:2508.08203,
   https://arxiv.org/abs/2508.08203, DOI: https://doi.org/10.1016/j.laa.2004.08.026. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2508_08203.SingularValueGaps

import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Block Perturbation Bounds for Matrix Singular Values (`arXiv:2508.08203v1`)

Formalization of Section 3 ("Application to Singular Value Problem", lines 491–624) of
Chi-Kwong Li and Ren-Cang Li, *A Note on Eigenvalues of Perturbed Hermitian Matrices*
(`lili4arXiv.tex`, `arXiv:2508.08203v1`), building on
`Papers.arxiv_2508_08203.SingularValueGaps`.

For $B = \begin{pmatrix} G_1 & E_1 \\ E_2 & G_2 \end{pmatrix}$ and
$\widetilde{B} = \begin{pmatrix} G_1 & 0 \\ 0 & G_2 \end{pmatrix}$ over `RCLike` scalars (`ℝ` or
`ℂ`), applying the Hermitian block bound to `Matrix.blockDilation` yields the individual-gap
bound `(3.4)`, global-gap bound `(3.5)`, tail-vanishing identity, and all four degenerate
zero-parameter
column- and row-appended bounds ($(G \;\; E)$, $(E \;\; G)$, $\binom{G}{E}$, and $\binom{E}{G}$).

## Main declarations

* `jordanWielandt_fromBlocks_submatrix`, `jordanWielandt_fromBlocks_eigenvalues₀_eq`,
  `jordanWielandt_fromBlocks_zero_eigenvalues₀_eq`, `blockEigenGap_jordanWielandt_eq_svdBlockGap`,
  `map_eigenvalues_jordanWielandt_blockDiag`, `svdBlockDiag_singularValues_mem_union`,
  `pos_mem_svdBlockDiag_of_mem_svdSpectrum`, `count_zero_jordanWielandt_ge_diff`,
  `count_zero_jordanWielandt_ge_two_of_card_eq`,
  `count_zero_jordanWielandt_eq_diff_of_forall_pos`: permutation reduction, per-index gap
  `(3.2)`, and zero multiplicity.
* `svdBlock_abs_singularValues_sub_le_svdBlockGap`,
  `svdBlock_abs_singularValues_sub_le_half_sqrt_sub`,
  `svdSpectralMinGap_le_svdBlockGap`, `svdSpectralMinGap_le_svdMinEigenGap`,
  `svdBlock_abs_singularValues_sub_le_svdMinEigenGap`,
  `svdBlock_abs_singularValues_sub_le_svdSpectralMinGap`,
  `svdBlock_singularValues_eq_zero_of_min_le`:
  Theorem 3 singular value bounds: individual-gap bound `(3.4)`, global-gap bounds `(3.5)` with
  gaps `(3.2)` and `(3.3)`, and tail vanishing.
* `fromCols_zero_singularValues`, `singularValues_le_fromCols`,
  `svdFromCols_abs_singularValues_sub_le_sqrt_sub`, `svdFromCols_abs_singularValues_sub_le_sharp`,
  `svdFromCols_abs_singularValues_sub_le`, `fromCols_zero_left_singularValues`,
  `svdFromCols_left_abs_singularValues_sub_le`,
  `fromRows_zero_singularValues`, `singularValues_le_fromRows`,
  `svdFromRows_abs_singularValues_sub_le_sqrt_sub`, `svdFromRows_abs_singularValues_sub_le`,
  `fromRows_zero_top_singularValues`, `svdFromRows_top_abs_singularValues_sub_le`:
  degenerate column-appended and row-appended bounds (Theorem 4 and `lili4arXiv.tex` lines
  605–623).

## Notes on global spectral gaps

See `SingularValueGapEquality.lean` for the exact dimension condition under which the two
global-gap expressions in `(3.3)` coincide and the explicit rectangular
counterexample when both blocks are strictly tall. Here `svdSpectralMinGap_le_svdMinEigenGap`
proves `svdSpectralMinGap ≤ svdMinEigenGap`, and both global gaps yield valid upper bounds in
`(3.5)`.
-/

public section

namespace Papers.arxiv_2508_08203

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Jordan–Wielandt Permutation Reduction and Main SVD Perturbation Bounds -/

section MainSvdBounds

variable {𝕜 ι₁ ι₂ κ₁ κ₂ : Type*} [RCLike 𝕜]

/-- Reindexing `Matrix.blockDilation (fromBlocks G₁ E₁ E₂ G₂)` along
`Equiv.sumSumSumComm ι₁ κ₁ ι₂ κ₂` yields the block Hermitian matrix
`fromBlocks (Matrix.blockDilation G₁) (fromBlocks 0 E₂ E₁ᴴ 0)ᴴ (fromBlocks 0 E₂ E₁ᴴ 0)
  (Matrix.blockDilation G₂)`. -/
theorem jordanWielandt_fromBlocks_submatrix
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜)
    (E₁ : Matrix ι₁ κ₂ 𝕜) (E₂ : Matrix ι₂ κ₁ 𝕜) :
    let B : Matrix (ι₁ ⊕ ι₂) (κ₁ ⊕ κ₂) 𝕜 := fromBlocks G₁ E₁ E₂ G₂
    let E : Matrix (ι₂ ⊕ κ₂) (ι₁ ⊕ κ₁) 𝕜 := fromBlocks 0 E₂ E₁ᴴ 0
    (Matrix.blockDilation B).submatrix
      (Equiv.sumSumSumComm ι₁ κ₁ ι₂ κ₂) (Equiv.sumSumSumComm ι₁ κ₁ ι₂ κ₂) =
      fromBlocks (Matrix.blockDilation G₁) Eᴴ E (Matrix.blockDilation G₂) := by
  intro B E; simp only [Matrix.blockDilation_def]; ext p q
  rcases p with (a₁ | k₁) | (a₂ | k₂) <;> rcases q with (b₁ | l₁) | (b₂ | l₂) <;>
    simp [B, E]

section MainSvdDecidable

variable [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]

/-- The `i`-th decreasing eigenvalue of the permuted Jordan–Wielandt block matrix equals the
`i`-th singular value of `fromBlocks G₁ E₁ E₂ G₂` for `i < min (card (ι₁ ⊕ ι₂))
  (card (κ₁ ⊕ κ₂))`. -/
theorem jordanWielandt_fromBlocks_eigenvalues₀_eq
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜)
    (E₁ : Matrix ι₁ κ₂ 𝕜) (E₂ : Matrix ι₂ κ₁ 𝕜) {i : ℕ}
    (hi : i < min (Fintype.card (ι₁ ⊕ ι₂)) (Fintype.card (κ₁ ⊕ κ₂))) :
    ((Matrix.isHermitian_blockDilation G₁).fromBlocks_conjTranspose
        (Matrix.isHermitian_blockDilation G₂) (fromBlocks 0 E₂ E₁ᴴ 0)).eigenvalues₀
      ⟨i, by simp only [Fintype.card_sum] at *; omega⟩ =
      (fromBlocks G₁ E₁ E₂ G₂).toEuclideanLin.singularValues i := by
  let B := fromBlocks G₁ E₁ E₂ G₂
  let hJB := Matrix.isHermitian_blockDilation B
  let e := Equiv.sumSumSumComm ι₁ κ₁ ι₂ κ₂
  let k : Fin (Fintype.card ((ι₁ ⊕ κ₁) ⊕ (ι₂ ⊕ κ₂))) :=
    ⟨i, by simp only [Fintype.card_sum] at *; omega⟩
  have h1 := congrFun (Matrix.IsHermitian.eigenvalues₀_congr
    (jordanWielandt_fromBlocks_submatrix G₁ G₂ E₁ E₂).symm
    ((Matrix.isHermitian_blockDilation G₁).fromBlocks_conjTranspose
      (Matrix.isHermitian_blockDilation G₂) (fromBlocks 0 E₂ E₁ᴴ 0))
    (hJB.submatrix e)) k
  have h2 := eigenvalues₀_submatrix_equiv hJB e k
  have h3 := jordanWielandt_eigenvalues₀_of_lt_min B
    (k := Fin.cast (Fintype.card_congr e) k) (by simpa only [Fin.val_cast] using hi)
  exact h1.trans (h2.trans h3)

/-- The `i`-th decreasing eigenvalue of the block-diagonal Jordan–Wielandt matrix
`fromBlocks (J G₁) 0 0 (J G₂)` equals the `i`-th singular value of
`fromBlocks G₁ 0 0 G₂` for `i < min (card (ι₁ ⊕ ι₂)) (card (κ₁ ⊕ κ₂))`. -/
theorem jordanWielandt_fromBlocks_zero_eigenvalues₀_eq
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜) {i : ℕ}
    (hi : i < min (Fintype.card (ι₁ ⊕ ι₂)) (Fintype.card (κ₁ ⊕ κ₂))) :
    ((Matrix.isHermitian_blockDilation G₁).fromBlocks_zero
        (Matrix.isHermitian_blockDilation G₂)).eigenvalues₀
      ⟨i, by simp only [Fintype.card_sum] at *; omega⟩ =
      (toEuclideanLin
        (fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜) (0 : Matrix ι₂ κ₁ 𝕜) G₂)).singularValues i := by
  have h0 : (fromBlocks (0 : Matrix ι₂ ι₁ 𝕜) (0 : Matrix ι₂ κ₁ 𝕜)
      (0 : Matrix ι₁ κ₂ 𝕜)ᴴ (0 : Matrix κ₂ κ₁ 𝕜)) = 0 := by ext (a | b) (c | d) <;> simp
  have hmat :
      fromBlocks (Matrix.blockDilation G₁) 0 0 (Matrix.blockDilation G₂) =
      fromBlocks (Matrix.blockDilation G₁)
        (fromBlocks (0 : Matrix ι₂ ι₁ 𝕜) 0 (0 : Matrix ι₁ κ₂ 𝕜)ᴴ 0)ᴴ
        (fromBlocks (0 : Matrix ι₂ ι₁ 𝕜) 0 (0 : Matrix ι₁ κ₂ 𝕜)ᴴ 0)
        (Matrix.blockDilation G₂) := by rw [h0, conjTranspose_zero]
  exact (congrFun (Matrix.IsHermitian.eigenvalues₀_congr hmat
    ((Matrix.isHermitian_blockDilation G₁).fromBlocks_zero
      (Matrix.isHermitian_blockDilation G₂)) _)
    ⟨i, by simp only [Fintype.card_sum] at *; omega⟩).trans
    (jordanWielandt_fromBlocks_eigenvalues₀_eq G₁ G₂ 0 0 hi)

/-- For $k < \min(m+n, k+\ell)$, the Hermitian `blockEigenGap` of the Jordan–Wielandt blocks
`J(G₁)` and `J(G₂)` at index $k$ equals `svdBlockGap G₁ G₂ k` ($\eta_k$ in `(3.2)`). -/
theorem blockEigenGap_jordanWielandt_eq_svdBlockGap
    [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜)
    {k : Fin (Fintype.card ((ι₁ ⊕ κ₁) ⊕ (ι₂ ⊕ κ₂)))}
    (hk : (k : ℕ) < min (Fintype.card (ι₁ ⊕ ι₂)) (Fintype.card (κ₁ ⊕ κ₂))) :
    (Matrix.isHermitian_blockDilation G₁).blockEigenGap
        (Matrix.isHermitian_blockDilation G₂) k =
      svdBlockGap G₁ G₂ k := by
  let hH₁ := Matrix.isHermitian_blockDilation G₁
  let hH₂ := Matrix.isHermitian_blockDilation G₂
  have hk_eq : (⟨(k : ℕ), by simp only [Fintype.card_sum] at *; omega⟩ :
      Fin (Fintype.card ((ι₁ ⊕ κ₁) ⊕ (ι₂ ⊕ κ₂)))) = k := Fin.ext rfl
  have heig : (hH₁.fromBlocks_zero hH₂).eigenvalues₀ k =
      (toEuclideanLin
        (fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜) (0 : Matrix ι₂ κ₁ 𝕜) G₂)).singularValues k := by
    rw [← hk_eq]; exact jordanWielandt_fromBlocks_zero_eigenvalues₀_eq G₁ G₂ hk
  have hnn : 0 ≤ (toEuclideanLin
      (fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜) (0 : Matrix ι₂ κ₁ 𝕜) G₂)).singularValues k :=
    LinearMap.singularValues_nonneg _ k
  rcases blockEigenvalues_mem_union hH₁ hH₂ k with h1 | h2
  · have hmem₁ : (toEuclideanLin
        (fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜) (0 : Matrix ι₂ κ₁ 𝕜) G₂)).singularValues k ∈
          svdSpectrum G₁ :=
      (mem_range_eigenvalues_jordanWielandt_iff_mem_svdSpectrum G₁ hnn).mp (heig ▸ h1)
    rw [blockEigenGap_eq_ite_spectralDist, ite_eq_left_iff.mpr fun h ↦ absurd h1 h,
      svdBlockGap_eq_of_mem_left G₁ G₂ hmem₁, heig, spectralDist_jordanWielandt_eq_svdDist G₂ hnn]
  · have hmem₂ : (toEuclideanLin
        (fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜) (0 : Matrix ι₂ κ₁ 𝕜) G₂)).singularValues k ∈
          svdSpectrum G₂ :=
      (mem_range_eigenvalues_jordanWielandt_iff_mem_svdSpectrum G₂ hnn).mp (heig ▸ h2)
    rw [blockEigenGap_eq_ite_spectralDist, svdBlockGap_eq_of_mem_right G₁ G₂ hmem₂]
    split_ifs with h1
    · rw [(spectralDist_eq_zero_iff _ hH₂).mpr h2, (svdDist_eq_zero_iff _ G₁).mpr
        ((mem_range_eigenvalues_jordanWielandt_iff_mem_svdSpectrum G₁ hnn).mp (heig ▸ h1))]
    · rw [heig]; exact spectralDist_jordanWielandt_eq_svdDist G₁ hnn

/-- The multiset of decreasing eigenvalues of `Matrix.blockDilation (fromBlocks G₁ 0 0 G₂)` splits
as the sum of the eigenvalue multisets of `Matrix.blockDilation G₁` and
`Matrix.blockDilation G₂`. -/
theorem map_eigenvalues_jordanWielandt_blockDiag
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜) :
    Finset.univ.val.map
        (Matrix.isHermitian_blockDilation
          (fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜) (0 : Matrix ι₂ κ₁ 𝕜) G₂)).eigenvalues₀ =
      Finset.univ.val.map (Matrix.isHermitian_blockDilation G₁).eigenvalues₀ +
        Finset.univ.val.map (Matrix.isHermitian_blockDilation G₂).eigenvalues₀ := by
  let hH₁ := Matrix.isHermitian_blockDilation G₁
  let hH₂ := Matrix.isHermitian_blockDilation G₂
  let Btil := fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜) (0 : Matrix ι₂ κ₁ 𝕜) G₂
  let hJB := Matrix.isHermitian_blockDilation Btil
  let e := Equiv.sumSumSumComm ι₁ κ₁ ι₂ κ₂
  have h0 : (fromBlocks (0 : Matrix ι₂ ι₁ 𝕜) (0 : Matrix ι₂ κ₁ 𝕜)
      (0 : Matrix ι₁ κ₂ 𝕜)ᴴ (0 : Matrix κ₂ κ₁ 𝕜)) = 0 := by ext (a | b) (c | d) <;> simp
  have hsub : (Matrix.blockDilation Btil).submatrix e e =
      fromBlocks (Matrix.blockDilation G₁) 0 0 (Matrix.blockDilation G₂) := by
    simpa [Btil, h0] using jordanWielandt_fromBlocks_submatrix G₁ G₂ 0 0
  have hcp : (Matrix.blockDilation Btil).charpoly =
      (fromBlocks (Matrix.blockDilation G₁) 0 0 (Matrix.blockDilation G₂)).charpoly := by
    rw [← hsub]
    simpa only [reindex_apply, Equiv.symm_symm] using
      (charpoly_reindex e.symm (Matrix.blockDilation Btil)).symm
  rw [← map_eigenvalues₀_fromBlocks_zero hH₁ hH₂]
  apply Multiset.map_injective (RCLike.ofReal_injective (K := 𝕜))
  rw [Multiset.map_map, Multiset.map_map,
    ← hJB.roots_charpoly_eq_eigenvalues₀,
    ← (hH₁.fromBlocks_zero hH₂).roots_charpoly_eq_eigenvalues₀, hcp]

end MainSvdDecidable

section MainSvdFintype

variable [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]

/-- Every singular value $\widetilde{\sigma}_i$ ($i < \min(m+n, k+\ell)$) of
$\mathrm{fromBlocks}\,G_1\,0\,0\,G_2$ belongs to $\sigma(G_1) \cup \sigma(G_2)$. -/
theorem svdBlockDiag_singularValues_mem_union
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜) {i : ℕ}
    (hi : i < min (Fintype.card (ι₁ ⊕ ι₂)) (Fintype.card (κ₁ ⊕ κ₂))) :
    (toEuclideanLin
      (fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜) (0 : Matrix ι₂ κ₁ 𝕜) G₂)).singularValues i ∈
        svdSpectrum G₁ ∪ svdSpectrum G₂ := by
  classical
  let hH₁ := Matrix.isHermitian_blockDilation G₁
  let hH₂ := Matrix.isHermitian_blockDilation G₂
  have heig := jordanWielandt_fromBlocks_zero_eigenvalues₀_eq G₁ G₂ hi
  have hnn : 0 ≤ (toEuclideanLin
      (fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜) (0 : Matrix ι₂ κ₁ 𝕜) G₂)).singularValues i :=
    LinearMap.singularValues_nonneg _ i
  have hc₁ : Fintype.card (ι₁ ⊕ ι₂) = Fintype.card ι₁ + Fintype.card ι₂ := Fintype.card_sum
  rcases blockEigenvalues_mem_union hH₁ hH₂
      ⟨i, by simp only [Fintype.card_sum]; omega⟩ with h1 | h2
  · exact Or.inl ((mem_range_eigenvalues_jordanWielandt_iff_mem_svdSpectrum G₁ hnn).mp (heig ▸ h1))
  · exact Or.inr ((mem_range_eigenvalues_jordanWielandt_iff_mem_svdSpectrum G₂ hnn).mp (heig ▸ h2))

/-- **Theorem 3 individual-gap singular value block-perturbation bound `(3.4)`**: for
non-trivial blocks $G_1, G_2$,
per-index gap $\eta_i$ from `(3.2)`, and $i < \min(m+n, k+\ell)$,
$$|\sigma_i - \widetilde{\sigma}_i|
  \le \frac{2\epsilon^2}{\eta_i + \sqrt{\eta_i^2 + 4\epsilon^2}},
  \qquad \epsilon = \max\{\|E_1\|, \|E_2\|\}.$$ -/
theorem svdBlock_abs_singularValues_sub_le_svdBlockGap
    [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜)
    (E₁ : Matrix ι₁ κ₂ 𝕜) (E₂ : Matrix ι₂ κ₁ 𝕜) {i : ℕ}
    (hi : i < min (Fintype.card (ι₁ ⊕ ι₂)) (Fintype.card (κ₁ ⊕ κ₂))) :
    |(fromBlocks G₁ E₁ E₂ G₂).toEuclideanLin.singularValues i -
        (toEuclideanLin
          (fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜) (0 : Matrix ι₂ κ₁ 𝕜) G₂)).singularValues i| ≤
      Matrix.liLiBound (svdBlockGap G₁ G₂ i) (max ‖E₁‖ ‖E₂‖) := by
  classical
  let hH₁ := Matrix.isHermitian_blockDilation G₁
  let hH₂ := Matrix.isHermitian_blockDilation G₂
  let E : Matrix (ι₂ ⊕ κ₂) (ι₁ ⊕ κ₁) 𝕜 := fromBlocks 0 E₂ E₁ᴴ 0
  let k : Fin (Fintype.card ((ι₁ ⊕ κ₁) ⊕ (ι₂ ⊕ κ₂))) :=
    ⟨i, by simp only [Fintype.card_sum] at *; omega⟩
  have hmain := hermitianBlock_abs_eigenvalues₀_sub_le_blockEigenGap E hH₁ hH₂ k
  rwa [jordanWielandt_fromBlocks_eigenvalues₀_eq G₁ G₂ E₁ E₂ hi,
    jordanWielandt_fromBlocks_zero_eigenvalues₀_eq G₁ G₂ hi,
    blockEigenGap_jordanWielandt_eq_svdBlockGap G₁ G₂ hi,
    l2_opNorm_fromBlocks_antiDiag E₁ E₂] at hmain

/-- Division-free square-root form of `(3.4)`:
$|\sigma_i - \widetilde{\sigma}_i| \le (\sqrt{\eta_i^2 + 4\epsilon^2} - \eta_i) / 2$. -/
theorem svdBlock_abs_singularValues_sub_le_half_sqrt_sub
    [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜)
    (E₁ : Matrix ι₁ κ₂ 𝕜) (E₂ : Matrix ι₂ κ₁ 𝕜) {i : ℕ}
    (hi : i < min (Fintype.card (ι₁ ⊕ ι₂)) (Fintype.card (κ₁ ⊕ κ₂))) :
    |(fromBlocks G₁ E₁ E₂ G₂).toEuclideanLin.singularValues i -
        (toEuclideanLin
          (fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜) (0 : Matrix ι₂ κ₁ 𝕜) G₂)).singularValues i| ≤
      (√(svdBlockGap G₁ G₂ i ^ 2 + 4 * max ‖E₁‖ ‖E₂‖ ^ 2) - svdBlockGap G₁ G₂ i) / 2 := by
  rw [← Matrix.liLiBound_eq_sqrt_sub_div (svdBlockGap_nonneg G₁ G₂ i) (max ‖E₁‖ ‖E₂‖)]
  exact svdBlock_abs_singularValues_sub_le_svdBlockGap G₁ G₂ E₁ E₂ hi

/-- **Theorem 3 index-minimum global-gap bound `(3.5)`**, using the left-hand expression in `(3.3)`:
$$|\sigma_i - \widetilde{\sigma}_i|
  \le \frac{2\epsilon^2}{\eta_{\mathrm{idx}} + \sqrt{\eta_{\mathrm{idx}}^2 + 4\epsilon^2}},
  \qquad \eta_{\mathrm{idx}} = \min_{0 \le j < \min(m+n, k+\ell)} \eta_j.$$ -/
theorem svdBlock_abs_singularValues_sub_le_svdMinEigenGap
    [Nonempty (ι₁ ⊕ ι₂)] [Nonempty (κ₁ ⊕ κ₂)] [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜)
    (E₁ : Matrix ι₁ κ₂ 𝕜) (E₂ : Matrix ι₂ κ₁ 𝕜) {i : ℕ}
    (hi : i < min (Fintype.card (ι₁ ⊕ ι₂)) (Fintype.card (κ₁ ⊕ κ₂))) :
    |(fromBlocks G₁ E₁ E₂ G₂).toEuclideanLin.singularValues i -
        (toEuclideanLin
          (fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜) (0 : Matrix ι₂ κ₁ 𝕜) G₂)).singularValues i| ≤
      Matrix.liLiBound (svdMinEigenGap G₁ G₂) (max ‖E₁‖ ‖E₂‖) :=
  (svdBlock_abs_singularValues_sub_le_svdBlockGap G₁ G₂ E₁ E₂ hi).trans
    (Matrix.liLiBound_antitone_left (svdMinEigenGap_nonneg G₁ G₂)
      (svdMinEigenGap_le_svdBlockGap G₁ G₂ hi) _)

/-- `svdSpectralMinGap G₁ G₂` (`(3.3)`) is at most every individual
singular value gap `svdBlockGap G₁ G₂ i` (`(3.2)`) for
$i < \min(m+n, k+\ell)$. -/
theorem svdSpectralMinGap_le_svdBlockGap
    [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜) {i : ℕ}
    (hi : i < min (Fintype.card (ι₁ ⊕ ι₂)) (Fintype.card (κ₁ ⊕ κ₂))) :
    svdSpectralMinGap G₁ G₂ ≤ svdBlockGap G₁ G₂ i := by
  classical
  let hH₁ := Matrix.isHermitian_blockDilation G₁
  let hH₂ := Matrix.isHermitian_blockDilation G₂
  let k : Fin (Fintype.card ((ι₁ ⊕ κ₁) ⊕ (ι₂ ⊕ κ₂))) :=
    ⟨i, by simp only [Fintype.card_sum] at *; omega⟩
  rw [← spectralMinGap_jordanWielandt_eq G₁ G₂,
    ← blockEigenGap_jordanWielandt_eq_svdBlockGap G₁ G₂ (k := k) hi]
  exact spectralMinGap_le_blockEigenGap hH₁ hH₂ k

/-- `svdSpectralMinGap G₁ G₂ ≤ svdMinEigenGap G₁ G₂` holds unconditionally for the two gap
expressions in `(3.3)` for all non-trivial blocks $G_1$ and $G_2$. -/
theorem svdSpectralMinGap_le_svdMinEigenGap
    [Nonempty (ι₁ ⊕ ι₂)] [Nonempty (κ₁ ⊕ κ₂)] [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜) :
    svdSpectralMinGap G₁ G₂ ≤ svdMinEigenGap G₁ G₂ := by
  refine Finset.le_min' _ _ _ fun y hy ↦ ?_
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy; exact svdSpectralMinGap_le_svdBlockGap G₁ G₂ i.isLt

/-- **Theorem 3 pairwise spectral-gap bound `(3.5)`**, using the right-hand expression in `(3.3)`:
$$|\sigma_i - \widetilde{\sigma}_i|
  \le \frac{2\epsilon^2}{\eta_{\mathrm{spec}} + \sqrt{\eta_{\mathrm{spec}}^2 + 4\epsilon^2}},
  \qquad \eta_{\mathrm{spec}} = \min_{\mu_1 \in \sigma(G_1), \, \mu_2 \in \sigma(G_2)}
    |\mu_1 - \mu_2|.$$ -/
theorem svdBlock_abs_singularValues_sub_le_svdSpectralMinGap
    [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜)
    (E₁ : Matrix ι₁ κ₂ 𝕜) (E₂ : Matrix ι₂ κ₁ 𝕜) {i : ℕ}
    (hi : i < min (Fintype.card (ι₁ ⊕ ι₂)) (Fintype.card (κ₁ ⊕ κ₂))) :
    |(fromBlocks G₁ E₁ E₂ G₂).toEuclideanLin.singularValues i -
        (toEuclideanLin
          (fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜) (0 : Matrix ι₂ κ₁ 𝕜) G₂)).singularValues i| ≤
      Matrix.liLiBound (svdSpectralMinGap G₁ G₂) (max ‖E₁‖ ‖E₂‖) :=
  (svdBlock_abs_singularValues_sub_le_svdBlockGap G₁ G₂ E₁ E₂ hi).trans
    (Matrix.liLiBound_antitone_left (svdSpectralMinGap_nonneg G₁ G₂)
      (svdSpectralMinGap_le_svdBlockGap G₁ G₂ hi) _)

/-- Tail vanishing of singular values in Theorem 3: for
$i \ge \min(m+n, k+\ell)$, both $\sigma_i(B) = 0$ and $\sigma_i(\widetilde{B}) = 0$. -/
theorem svdBlock_singularValues_eq_zero_of_min_le
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜)
    (E₁ : Matrix ι₁ κ₂ 𝕜) (E₂ : Matrix ι₂ κ₁ 𝕜) {i : ℕ}
    (hi : min (Fintype.card (ι₁ ⊕ ι₂)) (Fintype.card (κ₁ ⊕ κ₂)) ≤ i) :
    (fromBlocks G₁ E₁ E₂ G₂).toEuclideanLin.singularValues i = 0 ∧
      (toEuclideanLin
        (fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜) (0 : Matrix ι₂ κ₁ 𝕜) G₂)).singularValues i = 0 :=
  ⟨matrix_singularValues_of_min_le _ hi, matrix_singularValues_of_min_le _ hi⟩

/-- Every strictly positive element of `svdSpectrum G₁ ∪ svdSpectrum G₂` appears among the first
`min (card (ι₁ ⊕ ι₂)) (card (κ₁ ⊕ κ₂))` singular values of `fromBlocks G₁ 0 0 G₂`. -/
theorem pos_mem_svdBlockDiag_of_mem_svdSpectrum
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜) {μ : ℝ} (hpos : 0 < μ)
    (hmem : μ ∈ svdSpectrum G₁ ∪ svdSpectrum G₂) :
    ∃ i : Fin (min (Fintype.card (ι₁ ⊕ ι₂)) (Fintype.card (κ₁ ⊕ κ₂))),
      (toEuclideanLin
        (fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜) (0 : Matrix ι₂ κ₁ 𝕜) G₂)).singularValues i = μ := by
  classical
  let hH₁ := Matrix.isHermitian_blockDilation G₁
  let hH₂ := Matrix.isHermitian_blockDilation G₂
  let Btil := fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜) (0 : Matrix ι₂ κ₁ 𝕜) G₂
  let hJB := Matrix.isHermitian_blockDilation Btil
  have hmem_union : μ ∈ Finset.univ.val.map hJB.eigenvalues₀ := by
    rw [map_eigenvalues_jordanWielandt_blockDiag G₁ G₂, Multiset.mem_add]
    rcases hmem with h1 | h2
    · obtain ⟨a, ha⟩ := (mem_range_eigenvalues_jordanWielandt_iff_mem_svdSpectrum G₁ hpos.le).mpr h1
      rw [map_eigenvalues₀_eq_map_eigenvalues hH₁]
      exact Or.inl (ha ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ a))
    · obtain ⟨b, hb⟩ := (mem_range_eigenvalues_jordanWielandt_iff_mem_svdSpectrum G₂ hpos.le).mpr h2
      rw [map_eigenvalues₀_eq_map_eigenvalues hH₂]
      exact Or.inr (hb ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ b))
  obtain ⟨k, -, hk⟩ := Multiset.mem_map.mp hmem_union
  have hk_lt : (k : ℕ) < min (Fintype.card (ι₁ ⊕ ι₂)) (Fintype.card (κ₁ ⊕ κ₂)) := by
    by_contra hge
    have hk_le : hJB.eigenvalues₀ k ≤ 0 := by
      rw [jordanWielandt_eigenvalues₀]
      split_ifs with h1 h2
      · exact absurd h1 hge
      · exact le_rfl
      · exact neg_nonpos.mpr (LinearMap.singularValues_nonneg _ _)
    linarith [hk]
  exact ⟨⟨k, hk_lt⟩, by rwa [← jordanWielandt_eigenvalues₀_of_lt_min Btil hk_lt]⟩

end MainSvdFintype

section ZeroMultiplicity

private lemma card_filter_min_lt_max {N p q : ℕ} (hN : N = p + q) :
    (Finset.univ.filter fun k : Fin N ↦ min p q ≤ (k : ℕ) ∧ (k : ℕ) < max p q).card =
      max p q - min p q := by
  have hbound : ∀ t : Fin (max p q - min p q), min p q + t.val < N :=
    fun t ↦ by have := t.isLt; omega
  let e : Fin (max p q - min p q) ↪ Fin N :=
    ⟨fun t ↦ ⟨min p q + t.val, hbound t⟩,
     fun a b h ↦ Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  have himg : Finset.univ.map e =
      Finset.univ.filter fun k : Fin N ↦ min p q ≤ (k : ℕ) ∧ (k : ℕ) < max p q := by
    ext k
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨Nat.le_add_right _ _, by have := t.isLt; change min p q + t.val < max p q; omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨k.val - min p q, by omega⟩,
        Fin.ext (by change min p q + (k.val - min p q) = k.val; omega)⟩
  rw [← himg, Finset.card_map, Finset.card_fin]

/-- The zero eigenvalue multiplicity of `Matrix.blockDilation X` is at least
`max (card ι) (card κ) - min (card ι) (card κ)`. -/
theorem count_zero_jordanWielandt_ge_diff {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (X : Matrix ι κ 𝕜) :
    max (Fintype.card ι) (Fintype.card κ) - min (Fintype.card ι) (Fintype.card κ) ≤
      Multiset.count 0 (Finset.univ.val.map (Matrix.isHermitian_blockDilation X).eigenvalues₀) := by
  let hJX := Matrix.isHermitian_blockDilation X
  let S : Finset (Fin (Fintype.card (ι ⊕ κ))) :=
    Finset.univ.filter fun k ↦
      min (Fintype.card ι) (Fintype.card κ) ≤ (k : ℕ) ∧
        (k : ℕ) < max (Fintype.card ι) (Fintype.card κ)
  have hS_zero : ∀ k ∈ S, hJX.eigenvalues₀ k = 0 := fun k hk ↦ by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact jordanWielandt_eigenvalues₀_of_min_le_lt_max X hk.1 hk.2
  have hle_cnt : S.card ≤ Multiset.count 0 (Finset.univ.val.map hJX.eigenvalues₀) := by
    have hsub : S.val.map hJX.eigenvalues₀ ≤ Finset.univ.val.map hJX.eigenvalues₀ :=
      Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ S))
    have hcntS : Multiset.count 0 (S.val.map hJX.eigenvalues₀) = S.card := by
      rw [Multiset.count_map, Finset.card_def]
      exact congrArg Multiset.card (Multiset.filter_eq_self.mpr fun k hk ↦ (hS_zero k hk).symm)
    exact hcntS ▸ Multiset.count_le_of_le 0 hsub
  exact (card_filter_min_lt_max (Fintype.card_sum (α := ι) (β := κ))) ▸ hle_cnt

/-- For a square matrix `X` (`card ι = card κ`) having `0 ∈ svdSpectrum X`, the zero eigenvalue
multiplicity of `Matrix.blockDilation X` is at least `2`. -/
theorem count_zero_jordanWielandt_ge_two_of_card_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (X : Matrix ι κ 𝕜)
    (heq : Fintype.card ι = Fintype.card κ) (hmem0 : (0 : ℝ) ∈ svdSpectrum X) :
    2 ≤ Multiset.count 0
      (Finset.univ.val.map (Matrix.isHermitian_blockDilation X).eigenvalues₀) := by
  obtain ⟨j, hj⟩ := hmem0
  dsimp only at hj
  let hJX := Matrix.isHermitian_blockDilation X
  have hj_lt : (j : ℕ) < min (Fintype.card ι) (Fintype.card κ) := by have := j.isLt; omega
  have hsum : Fintype.card (ι ⊕ κ) = Fintype.card ι + Fintype.card κ := Fintype.card_sum
  let k₁ : Fin (Fintype.card (ι ⊕ κ)) := ⟨j, by omega⟩
  let k₂ : Fin (Fintype.card (ι ⊕ κ)) := ⟨Fintype.card (ι ⊕ κ) - 1 - j, by omega⟩
  have hk_ne : k₁ ≠ k₂ := Fin.ne_of_val_ne (by dsimp [k₁, k₂]; omega)
  have hk₁_0 : hJX.eigenvalues₀ k₁ = 0 :=
    (jordanWielandt_eigenvalues₀_of_lt_min X (k := k₁) hj_lt).trans hj
  have hk₂_0 : hJX.eigenvalues₀ k₂ = 0 := by
    have hk₂_ge : max (Fintype.card ι) (Fintype.card κ) ≤ (k₂ : ℕ) := by dsimp [k₂]; omega
    rw [jordanWielandt_eigenvalues₀_of_max_le X hk₂_ge]
    have hidx : Fintype.card (ι ⊕ κ) - 1 - (k₂ : ℕ) = (j : ℕ) := by dsimp [k₂]; omega
    rw [hidx, hj, neg_zero]
  have hpair : ({k₁, k₂} : Finset (Fin (Fintype.card (ι ⊕ κ)))).val = k₁ ::ₘ {k₂} := by
    rw [Finset.insert_val_of_notMem (by simpa using hk_ne), Finset.singleton_val]
  have hle := Multiset.count_le_of_le 0 (Multiset.map_le_map (f := hJX.eigenvalues₀)
    (Finset.val_le_iff.mpr (Finset.subset_univ {k₁, k₂})))
  rwa [hpair, Multiset.map_cons, Multiset.map_singleton, hk₁_0, hk₂_0,
    Multiset.count_cons_self, Multiset.count_singleton_self] at hle

/-- When all first `min (card ι) (card κ)` singular values of `X` are strictly positive, the zero
eigenvalue multiplicity of `Matrix.blockDilation X` equals
`max (card ι) (card κ) - min (card ι) (card κ)`. -/
theorem count_zero_jordanWielandt_eq_diff_of_forall_pos {ι κ : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (X : Matrix ι κ 𝕜)
    (hpos : ∀ i : Fin (min (Fintype.card ι) (Fintype.card κ)),
      0 < X.toEuclideanLin.singularValues i) :
    Multiset.count 0
      (Finset.univ.val.map (Matrix.isHermitian_blockDilation X).eigenvalues₀) =
      max (Fintype.card ι) (Fintype.card κ) - min (Fintype.card ι) (Fintype.card κ) := by
  let hJX := Matrix.isHermitian_blockDilation X
  have hsum : Fintype.card (ι ⊕ κ) = Fintype.card ι + Fintype.card κ := Fintype.card_sum
  let S : Finset (Fin (Fintype.card (ι ⊕ κ))) :=
    Finset.univ.filter fun k ↦
      min (Fintype.card ι) (Fintype.card κ) ≤ (k : ℕ) ∧
        (k : ℕ) < max (Fintype.card ι) (Fintype.card κ)
  have hiff : ∀ k : Fin (Fintype.card (ι ⊕ κ)), hJX.eigenvalues₀ k = 0 ↔ k ∈ S := by
    intro k
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : (k : ℕ) < min (Fintype.card ι) (Fintype.card κ)
    · rw [jordanWielandt_eigenvalues₀_of_lt_min X h1]
      exact ⟨fun h0 ↦ absurd h0 (hpos ⟨k, h1⟩).ne', fun ⟨hge, _⟩ ↦ absurd h1 hge.not_gt⟩
    · by_cases h2 : (k : ℕ) < max (Fintype.card ι) (Fintype.card κ)
      · rw [jordanWielandt_eigenvalues₀_of_min_le_lt_max X (not_lt.mp h1) h2]
        exact ⟨fun _ ↦ ⟨not_lt.mp h1, h2⟩, fun _ ↦ rfl⟩
      · rw [jordanWielandt_eigenvalues₀_of_max_le X (not_lt.mp h2), neg_eq_zero]
        have hk_lt := k.isLt
        have hidx : Fintype.card (ι ⊕ κ) - 1 - (k : ℕ) <
            min (Fintype.card ι) (Fintype.card κ) := by omega
        have hne : X.toEuclideanLin.singularValues (Fintype.card (ι ⊕ κ) - 1 - k) ≠ 0 :=
          (hpos ⟨Fintype.card (ι ⊕ κ) - 1 - k, hidx⟩).ne'
        exact ⟨fun h0 ↦ absurd h0 hne, fun ⟨_, hlt⟩ ↦ absurd hlt h2⟩
  rw [Multiset.count_map, ← Finset.filter_val, ← Finset.card_def]
  have hfilt : (Finset.univ.filter fun k ↦ (0 : ℝ) = hJX.eigenvalues₀ k) = S := by
    ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact eq_comm.trans (hiff k)
  exact hfilt ▸ card_filter_min_lt_max hsum

end ZeroMultiplicity

end MainSvdBounds

/-! ### 2. Degenerate Column-Appended and Row-Appended Singular Value Bounds -/

private lemma sqrt_sq_add_sq_sub_eq_div {s e : ℝ} (hs : 0 ≤ s) :
    √(s ^ 2 + e ^ 2) - s = e ^ 2 / (s + √(s ^ 2 + e ^ 2)) := by
  rcases eq_or_ne e 0 with rfl | he_ne
  · simp [Real.sqrt_sq hs]
  · have he_pos : 0 < e ^ 2 := sq_pos_of_ne_zero he_ne
    have hsqrt_pos : 0 < √(s ^ 2 + e ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hsq : √(s ^ 2 + e ^ 2) ^ 2 = s ^ 2 + e ^ 2 := Real.sq_sqrt (by positivity)
    rw [eq_div_iff (by linarith)]
    nlinarith

private lemma div_sqrt_sq_add_sq_le_two {s e : ℝ} (hs : 0 ≤ s) :
    e ^ 2 / (s + √(s ^ 2 + e ^ 2)) ≤ 2 * e ^ 2 / (2 * s + √(s ^ 2 + 4 * e ^ 2)) := by
  rcases eq_or_ne e 0 with rfl | he_ne
  · simp
  · have he_pos : 0 < e ^ 2 := sq_pos_of_ne_zero he_ne
    have hden2 : 0 < 2 * s + √(s ^ 2 + 4 * e ^ 2) := by
      have : 0 < √(s ^ 2 + 4 * e ^ 2) := Real.sqrt_pos.mpr (by positivity)
      linarith
    have hsqrt_le : √(s ^ 2 + 4 * e ^ 2) ≤ 2 * √(s ^ 2 + e ^ 2) := by
      rw [show (2 : ℝ) * √(s ^ 2 + e ^ 2) = √(4 * (s ^ 2 + e ^ 2)) by
        rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg s])
    have hsqrt_pos : 0 < √(s ^ 2 + e ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hden1 : s + √(s ^ 2 + e ^ 2) ≠ 0 := by linarith
    have hden1' : 2 * s + 2 * √(s ^ 2 + e ^ 2) ≠ 0 := by linarith
    rw [show e ^ 2 / (s + √(s ^ 2 + e ^ 2)) =
        2 * e ^ 2 / (2 * s + 2 * √(s ^ 2 + e ^ 2)) by
      rw [div_eq_div_iff hden1 hden1']; ring]
    exact div_le_div_of_nonneg_left (by positivity) hden2 (by linarith)

section FromColsPerturbation

variable {𝕜 ι κ₁ κ₂ : Type*} [RCLike 𝕜]
  [Fintype ι] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]

/-- Appending a zero column block does not change the singular value sequence:
`σ(fromCols G 0) = σ(G)` (`lili4arXiv.tex`, lines 605–623). -/
theorem fromCols_zero_singularValues (G : Matrix ι κ₁ 𝕜) :
    (fromCols G (0 : Matrix ι κ₂ 𝕜)).toEuclideanLin.singularValues =
      G.toEuclideanLin.singularValues := by
  classical
  ext i
  by_cases hi : i < Fintype.card ι
  · rw [matrix_singularValues_eq_sqrt_eigenvalues₀_mul_conjTranspose_self _ hi,
      matrix_singularValues_eq_sqrt_eigenvalues₀_mul_conjTranspose_self G hi]
    have hgram :
        fromCols G (0 : Matrix ι κ₂ 𝕜) * (fromCols G (0 : Matrix ι κ₂ 𝕜))ᴴ = G * Gᴴ := by
      rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_zero,
        fromCols_mul_fromRows, Matrix.mul_zero, add_zero]
    exact congrArg Real.sqrt (congrFun (Matrix.IsHermitian.eigenvalues₀_congr hgram _ _) ⟨i, hi⟩)
  · exact (matrix_singularValues_of_min_le _ ((min_le_left _ _).trans (not_lt.mp hi))).trans
      (matrix_singularValues_of_min_le G ((min_le_left _ _).trans (not_lt.mp hi))).symm

/-- Appending columns can only increase singular values: `σ_i(G) ≤ σ_i(fromCols G E)`. -/
theorem singularValues_le_fromCols (G : Matrix ι κ₁ 𝕜) (E : Matrix ι κ₂ 𝕜) (i : ℕ) :
    G.toEuclideanLin.singularValues i ≤ (fromCols G E).toEuclideanLin.singularValues i := by
  by_cases hi : i < Fintype.card κ₁
  · have hi_sum : i < Fintype.card (κ₁ ⊕ κ₂) :=
      lt_of_lt_of_le hi (by simp [Fintype.card_sum])
    have hsub : ((fromCols G E)ᴴ * fromCols G E).submatrix
        Function.Embedding.inl Function.Embedding.inl = Gᴴ * G := by
      rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromRows_mul_fromCols]
      ext a b; rfl
    have hle_sq : G.toEuclideanLin.singularValues i ^ 2 ≤
        (fromCols G E).toEuclideanLin.singularValues i ^ 2 := by
      rw [matrix_sq_singularValues_eq_eigenvalues₀_conjTranspose_mul_self G hi,
        matrix_sq_singularValues_eq_eigenvalues₀_conjTranspose_mul_self (fromCols G E) hi_sum]
      have hcon := congrFun (Matrix.IsHermitian.eigenvalues₀_congr hsub.symm
        (isHermitian_conjTranspose_mul_self G)
        ((isHermitian_conjTranspose_mul_self (fromCols G E)).submatrix Function.Embedding.inl))
        ⟨i, hi⟩
      exact hcon.trans_le (hermitian_eigenvalues₀_submatrix_le
        (isHermitian_conjTranspose_mul_self (fromCols G E))
        Function.Embedding.inl ⟨i, hi⟩ ⟨i, hi_sum⟩ rfl)
    rw [← Real.sqrt_sq (G.toEuclideanLin.singularValues_nonneg i),
      ← Real.sqrt_sq ((fromCols G E).toEuclideanLin.singularValues_nonneg i)]
    exact Real.sqrt_le_sqrt hle_sq
  · rw [matrix_singularValues_of_min_le G ((min_le_right _ _).trans (not_lt.mp hi))]
    exact (fromCols G E).toEuclideanLin.singularValues_nonneg i

/-- Division-free radical bound for column-appended matrices:
`0 ≤ σ_i(fromCols G E) - σ_i(fromCols G 0) ≤ √(σ̃_i² + ‖E‖²) - σ̃_i`. -/
theorem svdFromCols_abs_singularValues_sub_le_sqrt_sub
    (G : Matrix ι κ₁ 𝕜) (E : Matrix ι κ₂ 𝕜) {i : ℕ}
    (hi : i < min (Fintype.card ι) (Fintype.card (κ₁ ⊕ κ₂))) :
    let sig := (fromCols G E).toEuclideanLin.singularValues i
    let sigTil := (fromCols G (0 : Matrix ι κ₂ 𝕜)).toEuclideanLin.singularValues i
    0 ≤ sig - sigTil ∧ |sig - sigTil| ≤ √(sigTil ^ 2 + ‖E‖ ^ 2) - sigTil := by
  classical
  intro sig sigTil
  have hi_row : i < Fintype.card ι := lt_of_lt_of_le hi (min_le_left _ _)
  have hge : sigTil ≤ sig := by
    dsimp only [sig, sigTil]
    rw [fromCols_zero_singularValues]
    exact singularValues_le_fromCols G E i
  have hnn : 0 ≤ sig - sigTil := sub_nonneg.mpr hge
  refine ⟨hnn, ?_⟩
  rw [abs_of_nonneg hnn]
  have hgram_B : fromCols G E * (fromCols G E)ᴴ = G * Gᴴ + E * Eᴴ := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]
  have hgram_Btil :
      fromCols G (0 : Matrix ι κ₂ 𝕜) * (fromCols G (0 : Matrix ι κ₂ 𝕜))ᴴ = G * Gᴴ := by
    rw [conjTranspose_fromCols_eq_fromRows_conjTranspose, conjTranspose_zero,
      fromCols_mul_fromRows, Matrix.mul_zero, add_zero]
  have hdiff_norm :
      ‖fromCols G E * (fromCols G E)ᴴ -
        fromCols G (0 : Matrix ι κ₂ 𝕜) * (fromCols G (0 : Matrix ι κ₂ 𝕜))ᴴ‖ = ‖E‖ ^ 2 := by
    rw [hgram_B, hgram_Btil, add_sub_cancel_left]
    have hEE : E * Eᴴ = (Eᴴ)ᴴ * Eᴴ := by rw [conjTranspose_conjTranspose]
    rw [hEE, l2_opNorm_conjTranspose_mul_self, l2_opNorm_conjTranspose, sq]
  have hsq_le : sig ^ 2 ≤ sigTil ^ 2 + ‖E‖ ^ 2 := by
    have hB_sq : sig ^ 2 =
        (isHermitian_mul_conjTranspose_self (fromCols G E)).eigenvalues₀ ⟨i, hi_row⟩ :=
      matrix_sq_singularValues_eq_eigenvalues₀_mul_conjTranspose_self (fromCols G E) hi_row
    have hBt_sq : sigTil ^ 2 =
        (isHermitian_mul_conjTranspose_self (fromCols G (0 : Matrix ι κ₂ 𝕜))).eigenvalues₀
          ⟨i, hi_row⟩ :=
      matrix_sq_singularValues_eq_eigenvalues₀_mul_conjTranspose_self _ hi_row
    have hweyl := (isHermitian_mul_conjTranspose_self (fromCols G E)).abs_eigenvalues₀_sub_le_norm
      (isHermitian_mul_conjTranspose_self (fromCols G (0 : Matrix ι κ₂ 𝕜))) ⟨i, hi_row⟩
    rw [← hB_sq, ← hBt_sq, hdiff_norm] at hweyl
    linarith [(abs_le.mp hweyl).2]
  have hsig_nn : 0 ≤ sig := (fromCols G E).toEuclideanLin.singularValues_nonneg i
  have hsig_le : sig ≤ √(sigTil ^ 2 + ‖E‖ ^ 2) := by
    rw [← Real.sqrt_sq hsig_nn]; exact Real.sqrt_le_sqrt hsq_le
  linarith

/-- **Sharp singular value perturbation bound for $B = (G \;\; E)$ vs.
$\widetilde{B} = (G \;\; O)$**: for $0 \le i < \min\{p, q\}$,
$$|\sigma_i - \widetilde{\sigma}_i|
  \le \frac{\|E\|^2}{\widetilde{\sigma}_i + \sqrt{\widetilde{\sigma}_i^2 + \|E\|^2}},$$
refining Theorem 4 (`lili4arXiv.tex`, lines 611–623). -/
theorem svdFromCols_abs_singularValues_sub_le_sharp
    (G : Matrix ι κ₁ 𝕜) (E : Matrix ι κ₂ 𝕜) {i : ℕ}
    (hi : i < min (Fintype.card ι) (Fintype.card (κ₁ ⊕ κ₂))) :
    let sig := (fromCols G E).toEuclideanLin.singularValues i
    let sigTil := (fromCols G (0 : Matrix ι κ₂ 𝕜)).toEuclideanLin.singularValues i
    |sig - sigTil| ≤ ‖E‖ ^ 2 / (sigTil + √(sigTil ^ 2 + ‖E‖ ^ 2)) := by
  intro sig sigTil
  obtain ⟨_, hrad⟩ := svdFromCols_abs_singularValues_sub_le_sqrt_sub G E hi
  have hs : 0 ≤ sigTil := LinearMap.singularValues_nonneg _ i
  rwa [sqrt_sq_add_sq_sub_eq_div hs] at hrad

/-- **Theorem 4 singular value perturbation bound for $B = (G \;\; E)$ vs.
$\widetilde{B} = (G \;\; O)$** (`lili4arXiv.tex`, lines 611–623, degenerate $n = 0$ case):
for $0 \le i < \min\{p, q\}$,
$$|\sigma_i - \widetilde{\sigma}_i|
  \le \frac{2\|E\|^2}{2\widetilde{\sigma}_i + \sqrt{\widetilde{\sigma}_i^2 + 4\|E\|^2}}.$$ -/
theorem svdFromCols_abs_singularValues_sub_le
    (G : Matrix ι κ₁ 𝕜) (E : Matrix ι κ₂ 𝕜) {i : ℕ}
    (hi : i < min (Fintype.card ι) (Fintype.card (κ₁ ⊕ κ₂))) :
    let sig := (fromCols G E).toEuclideanLin.singularValues i
    let sigTil := (fromCols G (0 : Matrix ι κ₂ 𝕜)).toEuclideanLin.singularValues i
    |sig - sigTil| ≤ 2 * ‖E‖ ^ 2 / (2 * sigTil + √(sigTil ^ 2 + 4 * ‖E‖ ^ 2)) := by
  intro sig sigTil
  exact (svdFromCols_abs_singularValues_sub_le_sharp G E hi).trans
    (div_sqrt_sq_add_sq_le_two (LinearMap.singularValues_nonneg _ i))

/-- Prepending a zero column block does not change the singular value sequence:
`σ(fromCols 0 G) = σ(G)` (`lili4arXiv.tex`, lines 605–609). -/
theorem fromCols_zero_left_singularValues (G : Matrix ι κ₂ 𝕜) :
    (fromCols (0 : Matrix ι κ₁ 𝕜) G).toEuclideanLin.singularValues =
      G.toEuclideanLin.singularValues := by
  have hsub :
      (fromCols G (0 : Matrix ι κ₁ 𝕜)).submatrix (Equiv.refl ι) (Equiv.sumComm κ₁ κ₂) =
        fromCols (0 : Matrix ι κ₁ 𝕜) G := by
    ext a (b | b) <;> rfl
  rw [← hsub, Matrix.singularValues_toEuclideanLin_submatrix_equiv, fromCols_zero_singularValues]

/-- **Singular value perturbation bound for $B = (E \;\; G)$ vs. $\widetilde{B} = (O \;\; G)$**
(`lili4arXiv.tex`, lines 605–609, degenerate $m = 0$ case): for $0 \le i < \min\{p, q\}$,
$$|\sigma_i - \widetilde{\sigma}_i|
  \le \frac{2\|E\|^2}{2\widetilde{\sigma}_i + \sqrt{\widetilde{\sigma}_i^2 + 4\|E\|^2}}.$$ -/
theorem svdFromCols_left_abs_singularValues_sub_le
    (E : Matrix ι κ₁ 𝕜) (G : Matrix ι κ₂ 𝕜) {i : ℕ}
    (hi : i < min (Fintype.card ι) (Fintype.card (κ₁ ⊕ κ₂))) :
    let sig := (fromCols E G).toEuclideanLin.singularValues i
    let sigTil := (fromCols (0 : Matrix ι κ₁ 𝕜) G).toEuclideanLin.singularValues i
    |sig - sigTil| ≤ 2 * ‖E‖ ^ 2 / (2 * sigTil + √(sigTil ^ 2 + 4 * ‖E‖ ^ 2)) := by
  intro sig sigTil
  have hsub₁ :
      (fromCols G E).submatrix (Equiv.refl ι) (Equiv.sumComm κ₁ κ₂) = fromCols E G := by
    ext a (b | b) <;> rfl
  have hsub₂ :
      (fromCols G (0 : Matrix ι κ₁ 𝕜)).submatrix (Equiv.refl ι) (Equiv.sumComm κ₁ κ₂) =
        fromCols (0 : Matrix ι κ₁ 𝕜) G := by
    ext a (b | b) <;> rfl
  have hsig : sig = (fromCols G E).toEuclideanLin.singularValues i := by
    dsimp only [sig]
    rw [← hsub₁, Matrix.singularValues_toEuclideanLin_submatrix_equiv]
  have hsigTil : sigTil = (fromCols G (0 : Matrix ι κ₁ 𝕜)).toEuclideanLin.singularValues i := by
    dsimp only [sigTil]
    rw [← hsub₂, Matrix.singularValues_toEuclideanLin_submatrix_equiv]
  have hi' : i < min (Fintype.card ι) (Fintype.card (κ₂ ⊕ κ₁)) := by
    simpa only [Fintype.card_sum, add_comm] using hi
  have h := svdFromCols_abs_singularValues_sub_le G E hi'
  dsimp only at h
  rwa [← hsig, ← hsigTil] at h

end FromColsPerturbation

section FromRowsPerturbation

variable {𝕜 ι₁ ι₂ κ : Type*} [RCLike 𝕜]
  [Fintype ι₁] [Fintype ι₂] [Fintype κ] [DecidableEq κ]

/-- Appending a zero row block does not change the singular value sequence:
`σ(fromRows G 0) = σ(G)` (`lili4arXiv.tex`, lines 605–609). -/
theorem fromRows_zero_singularValues (G : Matrix ι₁ κ 𝕜) :
    (fromRows G (0 : Matrix ι₂ κ 𝕜)).toEuclideanLin.singularValues =
      G.toEuclideanLin.singularValues := by
  classical
  rw [← matrix_singularValues_conjTranspose (fromRows G (0 : Matrix ι₂ κ 𝕜)),
    conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_zero,
    fromCols_zero_singularValues, matrix_singularValues_conjTranspose]

/-- Appending rows can only increase singular values: `σ_i(G) ≤ σ_i(fromRows G E)`. -/
theorem singularValues_le_fromRows (G : Matrix ι₁ κ 𝕜) (E : Matrix ι₂ κ 𝕜) (i : ℕ) :
    G.toEuclideanLin.singularValues i ≤ (fromRows G E).toEuclideanLin.singularValues i := by
  classical
  rw [← matrix_singularValues_conjTranspose G,
    ← matrix_singularValues_conjTranspose (fromRows G E),
    conjTranspose_fromRows_eq_fromCols_conjTranspose]
  exact singularValues_le_fromCols Gᴴ Eᴴ i

/-- Division-free radical bound for row-appended matrices:
`0 ≤ σ_i(fromRows G E) - σ_i(fromRows G 0) ≤ √(σ̃_i² + ‖E‖²) - σ̃_i`. -/
theorem svdFromRows_abs_singularValues_sub_le_sqrt_sub
    (G : Matrix ι₁ κ 𝕜) (E : Matrix ι₂ κ 𝕜) {i : ℕ}
    (hi : i < min (Fintype.card (ι₁ ⊕ ι₂)) (Fintype.card κ)) :
    let sig := (fromRows G E).toEuclideanLin.singularValues i
    let sigTil := (fromRows G (0 : Matrix ι₂ κ 𝕜)).toEuclideanLin.singularValues i
    0 ≤ sig - sigTil ∧ |sig - sigTil| ≤ √(sigTil ^ 2 + ‖E‖ ^ 2) - sigTil := by
  classical
  intro sig sigTil
  have hi' : i < min (Fintype.card κ) (Fintype.card (ι₁ ⊕ ι₂)) := by rwa [min_comm]
  have hsig : sig = (fromCols Gᴴ Eᴴ).toEuclideanLin.singularValues i := by
    dsimp only [sig]; rw [← matrix_singularValues_conjTranspose (fromRows G E),
      conjTranspose_fromRows_eq_fromCols_conjTranspose]
  have hsigTil : sigTil = (fromCols Gᴴ (0 : Matrix κ ι₂ 𝕜)).toEuclideanLin.singularValues i := by
    dsimp only [sigTil]; rw [← matrix_singularValues_conjTranspose (fromRows G (0 : Matrix ι₂ κ 𝕜)),
      conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_zero]
  have h := svdFromCols_abs_singularValues_sub_le_sqrt_sub Gᴴ Eᴴ hi'
  dsimp only at h
  rwa [← hsig, ← hsigTil, l2_opNorm_conjTranspose] at h

/-- **Singular value perturbation bound for $B = \binom{G}{E}$ vs. $\widetilde{B} = \binom{G}{O}$**
(`lili4arXiv.tex`, lines 605–609, degenerate $\ell = 0$ case): for $0 \le i < \min\{p, q\}$,
$$|\sigma_i - \widetilde{\sigma}_i|
  \le \frac{2\|E\|^2}{2\widetilde{\sigma}_i + \sqrt{\widetilde{\sigma}_i^2 + 4\|E\|^2}}.$$ -/
theorem svdFromRows_abs_singularValues_sub_le
    (G : Matrix ι₁ κ 𝕜) (E : Matrix ι₂ κ 𝕜) {i : ℕ}
    (hi : i < min (Fintype.card (ι₁ ⊕ ι₂)) (Fintype.card κ)) :
    let sig := (fromRows G E).toEuclideanLin.singularValues i
    let sigTil := (fromRows G (0 : Matrix ι₂ κ 𝕜)).toEuclideanLin.singularValues i
    |sig - sigTil| ≤ 2 * ‖E‖ ^ 2 / (2 * sigTil + √(sigTil ^ 2 + 4 * ‖E‖ ^ 2)) := by
  classical
  intro sig sigTil
  have hi' : i < min (Fintype.card κ) (Fintype.card (ι₁ ⊕ ι₂)) := by rwa [min_comm]
  have hsig : sig = (fromCols Gᴴ Eᴴ).toEuclideanLin.singularValues i := by
    dsimp only [sig]; rw [← matrix_singularValues_conjTranspose (fromRows G E),
      conjTranspose_fromRows_eq_fromCols_conjTranspose]
  have hsigTil : sigTil = (fromCols Gᴴ (0 : Matrix κ ι₂ 𝕜)).toEuclideanLin.singularValues i := by
    dsimp only [sigTil]; rw [← matrix_singularValues_conjTranspose (fromRows G (0 : Matrix ι₂ κ 𝕜)),
      conjTranspose_fromRows_eq_fromCols_conjTranspose, conjTranspose_zero]
  have h := svdFromCols_abs_singularValues_sub_le Gᴴ Eᴴ hi'
  dsimp only at h
  rwa [← hsig, ← hsigTil, l2_opNorm_conjTranspose] at h

/-- Prepending a zero row block does not change the singular value sequence:
`σ(fromRows 0 G) = σ(G)` (`lili4arXiv.tex`, lines 605–609). -/
theorem fromRows_zero_top_singularValues (G : Matrix ι₂ κ 𝕜) :
    (fromRows (0 : Matrix ι₁ κ 𝕜) G).toEuclideanLin.singularValues =
      G.toEuclideanLin.singularValues := by
  have hsub :
      (fromRows G (0 : Matrix ι₁ κ 𝕜)).submatrix (Equiv.sumComm ι₁ ι₂) (Equiv.refl κ) =
        fromRows (0 : Matrix ι₁ κ 𝕜) G := by
    ext (a | a) b <;> rfl
  rw [← hsub, Matrix.singularValues_toEuclideanLin_submatrix_equiv, fromRows_zero_singularValues]

/-- **Singular value perturbation bound for $B = \binom{E}{G}$ vs. $\widetilde{B} = \binom{O}{G}$**
(`lili4arXiv.tex`, lines 605–609, degenerate $k = 0$ case): for $0 \le i < \min\{p, q\}$,
$$|\sigma_i - \widetilde{\sigma}_i|
  \le \frac{2\|E\|^2}{2\widetilde{\sigma}_i + \sqrt{\widetilde{\sigma}_i^2 + 4\|E\|^2}}.$$ -/
theorem svdFromRows_top_abs_singularValues_sub_le
    (E : Matrix ι₁ κ 𝕜) (G : Matrix ι₂ κ 𝕜) {i : ℕ}
    (hi : i < min (Fintype.card (ι₁ ⊕ ι₂)) (Fintype.card κ)) :
    let sig := (fromRows E G).toEuclideanLin.singularValues i
    let sigTil := (fromRows (0 : Matrix ι₁ κ 𝕜) G).toEuclideanLin.singularValues i
    |sig - sigTil| ≤ 2 * ‖E‖ ^ 2 / (2 * sigTil + √(sigTil ^ 2 + 4 * ‖E‖ ^ 2)) := by
  intro sig sigTil
  have hsub₁ :
      (fromRows G E).submatrix (Equiv.sumComm ι₁ ι₂) (Equiv.refl κ) = fromRows E G := by
    ext (a | a) b <;> rfl
  have hsub₂ :
      (fromRows G (0 : Matrix ι₁ κ 𝕜)).submatrix (Equiv.sumComm ι₁ ι₂) (Equiv.refl κ) =
        fromRows (0 : Matrix ι₁ κ 𝕜) G := by
    ext (a | a) b <;> rfl
  have hsig : sig = (fromRows G E).toEuclideanLin.singularValues i := by
    dsimp only [sig]
    rw [← hsub₁, Matrix.singularValues_toEuclideanLin_submatrix_equiv]
  have hsigTil : sigTil = (fromRows G (0 : Matrix ι₁ κ 𝕜)).toEuclideanLin.singularValues i := by
    dsimp only [sigTil]
    rw [← hsub₂, Matrix.singularValues_toEuclideanLin_submatrix_equiv]
  have hi' : i < min (Fintype.card (ι₂ ⊕ ι₁)) (Fintype.card κ) := by
    simpa only [Fintype.card_sum, add_comm] using hi
  have h := svdFromRows_abs_singularValues_sub_le G E hi'
  dsimp only at h
  rwa [← hsig, ← hsigTil] at h

end FromRowsPerturbation

end Papers.arxiv_2508_08203
