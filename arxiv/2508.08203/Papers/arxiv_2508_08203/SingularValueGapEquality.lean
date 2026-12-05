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

public import Papers.arxiv_2508_08203.SingularValuePerturbation

import Papers.arxiv_2508_08203.HermitianBlockGaps
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Rectangular Global-Gap Equality Characterization for Singular Values (`arXiv:2508.08203v1`)

Formalization of the rectangular global-gap equality characterization for equation `(3.3)` in
Section 3 ("Application to Singular Value Problem", lines 546–548) of
Chi-Kwong Li and Ren-Cang Li, *A Note on Eigenvalues of Perturbed Hermitian Matrices*
(`lili4arXiv.tex`, `arXiv:2508.08203v1`).

With $\sigma(X)$ defined to have length $\max\{p, q\}$ for $X \in \mathbb{C}^{p \times q}$ (padded
by zeros beyond $\min\{p, q\}$), equation `(3.3)` asserts
$$\eta := \min_{1 \le i \le \min\{m+n, k+\ell\}} \eta_i
  = \min_{\mu_1 \in \sigma(G_1),\, \mu_2 \in \sigma(G_2)} |\mu_1 - \mu_2|.$$
When both $G_1 \in \mathbb{C}^{m \times k}$ and $G_2 \in \mathbb{C}^{n \times \ell}$ are strictly
tall ($m > k$ and $n > \ell$) or both are strictly wide ($m < k$ and $n < \ell$), structural zero
padding enters both $\sigma(G_1)$ and $\sigma(G_2)$ simultaneously, so the pairwise spectral gap
`svdSpectralMinGap` can vanish while the index-minimum gap `svdMinEigenGap` remains strictly
positive. Conversely, whenever $G_1$ and $G_2$ are not both strictly tall and not both strictly
wide — that is, $(m \le k \lor n \le \ell) \land (k \le m \lor \ell \le n)$, equivalently
$(m \le k \land \ell \le n) \lor (k \le m \land n \le \ell)$, and in particular whenever either
block $G_1$ or $G_2$ is square — exact equality holds.

## Main declarations

* `svdDist_conjTranspose`, `svdSpectralMinGap_conjTranspose`, `svdBlockGap_conjTranspose`,
  `svdMinEigenGap_conjTranspose`: conjugate-transpose invariance of singular value distances and
  gaps.
* `svdMinEigenGap_eq_svdSpectralMinGap`, `svdMinEigenGap_eq_svdSpectralMinGap_of_dims`,
  `svdMinEigenGap_eq_svdSpectralMinGap_of_square_left`,
  `svdMinEigenGap_eq_svdSpectralMinGap_of_square_right`: complete sharp dimension characterization
  of equality in `\label{eq:mineta-i-sv}` when `G₁` and `G₂` are not both strictly tall and not
  both strictly wide (and in particular when either block is square).
* `svd_mineta_rect_mismatch_counterexample`, `svd_mineta_wide_mismatch_counterexample`: explicit
  `2 × 1` strictly-tall and `1 × 2` strictly-wide counterexamples where `svdMinEigenGap G₁ G₂ = 2`
  while `svdSpectralMinGap G₁ G₂ = 0`.
* `svdBlock_complex_witness`: non-square complex block matrix witness over `ℂ` demonstrating
  non-vacuity of `svdMinEigenGap_eq_svdSpectralMinGap_of_dims`,
  `svdBlock_abs_singularValues_sub_le_svdBlockGap`, `svdFromCols_abs_singularValues_sub_le`, and
  `svdFromRows_abs_singularValues_sub_le`.
* `svdBlock_strict_pos_gap_complex_witness`: complex block perturbation witness over `ℂ` with
  strictly positive equal global gaps `svdMinEigenGap G₁ G₂ = svdSpectralMinGap G₁ G₂ = 2`,
  `max ‖E₁‖ ‖E₂‖ = 1`, exact leading singular value perturbation `√11 - 3 > 0`, and strict
  inequality `√11 - 3 < Matrix.liLiBound (svdBlockGap G₁ G₂ 0) (max ‖E₁‖ ‖E₂‖) < 1`.
-/

public section

namespace Papers.arxiv_2508_08203

open Matrix
open scoped ComplexOrder InnerProductSpace Matrix.Norms.L2Operator

/-! ### 1. Conjugate-Transpose Invariance of Singular Value Gaps -/

section ConjTransposeGaps

variable {𝕜 ι κ ι₁ ι₂ κ₁ κ₂ : Type*} [RCLike 𝕜]

/-- Taking the conjugate transpose preserves `svdDist x X`. -/
theorem svdDist_conjTranspose [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Nonempty (ι ⊕ κ)] [Nonempty (κ ⊕ ι)] (x : ℝ) (X : Matrix ι κ 𝕜) :
    svdDist x Xᴴ = svdDist x X := by
  refine le_antisymm ?_ ?_
  · refine le_svdDist X fun j ↦ ?_
    let j' : Fin (max (Fintype.card κ) (Fintype.card ι)) :=
      Fin.cast (Nat.max_comm _ _) j
    have hsv : X.toEuclideanLin.singularValues j = Xᴴ.toEuclideanLin.singularValues j' := by
      rw [matrix_singularValues_conjTranspose]
      rfl
    rw [hsv]
    exact svdDist_le x Xᴴ j'
  · refine le_svdDist Xᴴ fun j ↦ ?_
    let j' : Fin (max (Fintype.card ι) (Fintype.card κ)) :=
      Fin.cast (Nat.max_comm _ _) j
    have hsv : Xᴴ.toEuclideanLin.singularValues j = X.toEuclideanLin.singularValues j' := by
      rw [matrix_singularValues_conjTranspose]
      rfl
    rw [hsv]
    exact svdDist_le x X j'

/-- Taking conjugate transposes of both diagonal blocks preserves `svdSpectralMinGap`. -/
theorem svdSpectralMinGap_conjTranspose
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)] [Nonempty (κ₁ ⊕ ι₁)] [Nonempty (κ₂ ⊕ ι₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜) :
    svdSpectralMinGap G₁ᴴ G₂ᴴ = svdSpectralMinGap G₁ G₂ := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
    obtain ⟨⟨j₁, j₂⟩, -, rfl⟩ := Finset.mem_image.mp hy
    let j₁' : Fin (max (Fintype.card κ₁) (Fintype.card ι₁)) := Fin.cast (Nat.max_comm _ _) j₁
    let j₂' : Fin (max (Fintype.card κ₂) (Fintype.card ι₂)) := Fin.cast (Nat.max_comm _ _) j₂
    have h1 : G₁.toEuclideanLin.singularValues j₁ = G₁ᴴ.toEuclideanLin.singularValues j₁' := by
      rw [matrix_singularValues_conjTranspose G₁]
      rfl
    have h2 : G₂.toEuclideanLin.singularValues j₂ = G₂ᴴ.toEuclideanLin.singularValues j₂' := by
      rw [matrix_singularValues_conjTranspose G₂]
      rfl
    rw [h1, h2]
    exact svdSpectralMinGap_le G₁ᴴ G₂ᴴ j₁' j₂'
  · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
    obtain ⟨⟨j₁, j₂⟩, -, rfl⟩ := Finset.mem_image.mp hy
    let j₁' : Fin (max (Fintype.card ι₁) (Fintype.card κ₁)) := Fin.cast (Nat.max_comm _ _) j₁
    let j₂' : Fin (max (Fintype.card ι₂) (Fintype.card κ₂)) := Fin.cast (Nat.max_comm _ _) j₂
    have h1 : G₁ᴴ.toEuclideanLin.singularValues j₁ = G₁.toEuclideanLin.singularValues j₁' := by
      rw [matrix_singularValues_conjTranspose G₁]
      rfl
    have h2 : G₂ᴴ.toEuclideanLin.singularValues j₂ = G₂.toEuclideanLin.singularValues j₂' := by
      rw [matrix_singularValues_conjTranspose G₂]
      rfl
    rw [h1, h2]
    exact svdSpectralMinGap_le G₁ G₂ j₁' j₂'

/-- Taking conjugate transposes of both diagonal blocks preserves the individual gap
`svdBlockGap G₁ G₂ i`. -/
theorem svdBlockGap_conjTranspose
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)] [Nonempty (κ₁ ⊕ ι₁)] [Nonempty (κ₂ ⊕ ι₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜) (i : ℕ) :
    svdBlockGap G₁ᴴ G₂ᴴ i = svdBlockGap G₁ G₂ i := by
  have hdiag :
      fromBlocks G₁ᴴ (0 : Matrix κ₁ ι₂ 𝕜) (0 : Matrix κ₂ ι₁ 𝕜) G₂ᴴ =
        (fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜) (0 : Matrix ι₂ κ₁ 𝕜) G₂)ᴴ := by
    rw [fromBlocks_conjTranspose, conjTranspose_zero, conjTranspose_zero]
  have hsig :
      (fromBlocks G₁ᴴ (0 : Matrix κ₁ ι₂ 𝕜)
        (0 : Matrix κ₂ ι₁ 𝕜) G₂ᴴ).toEuclideanLin.singularValues i =
        (fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜)
          (0 : Matrix ι₂ κ₁ 𝕜) G₂).toEuclideanLin.singularValues i := by
    rw [hdiag, matrix_singularValues_conjTranspose]
  rw [svdBlockGap_def, svdBlockGap_def]
  dsimp only
  rw [hsig, svdDist_conjTranspose, svdDist_conjTranspose]
  have hiff :
      (∃ j : Fin (max (Fintype.card κ₁) (Fintype.card ι₁)),
        G₁ᴴ.toEuclideanLin.singularValues j =
          (fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜)
            (0 : Matrix ι₂ κ₁ 𝕜) G₂).toEuclideanLin.singularValues i) ↔
      (∃ j : Fin (max (Fintype.card ι₁) (Fintype.card κ₁)),
        G₁.toEuclideanLin.singularValues j =
          (fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜)
            (0 : Matrix ι₂ κ₁ 𝕜) G₂).toEuclideanLin.singularValues i) := by
    constructor
    · rintro ⟨j, hj⟩
      refine ⟨Fin.cast (Nat.max_comm _ _) j, ?_⟩
      rw [← matrix_singularValues_conjTranspose G₁]
      exact hj
    · rintro ⟨j, hj⟩
      refine ⟨Fin.cast (Nat.max_comm _ _) j, ?_⟩
      rw [matrix_singularValues_conjTranspose G₁]
      exact hj
  by_cases h :
      ∃ j : Fin (max (Fintype.card ι₁) (Fintype.card κ₁)),
        G₁.toEuclideanLin.singularValues j =
          (fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜)
            (0 : Matrix ι₂ κ₁ 𝕜) G₂).toEuclideanLin.singularValues i
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (hiff.mpr h)),
      ite_eq_left_of_eq_true _ _ (eq_true h)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (mt hiff.mp h)),
      ite_eq_right_of_eq_false _ _ (eq_false h)]

/-- Taking conjugate transposes of both diagonal blocks preserves `svdMinEigenGap`. -/
theorem svdMinEigenGap_conjTranspose
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    [Nonempty (ι₁ ⊕ ι₂)] [Nonempty (κ₁ ⊕ κ₂)]
    [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)] [Nonempty (κ₁ ⊕ ι₁)] [Nonempty (κ₂ ⊕ ι₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜) :
    svdMinEigenGap G₁ᴴ G₂ᴴ = svdMinEigenGap G₁ G₂ := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    rw [← svdBlockGap_conjTranspose G₁ G₂ i]
    exact svdMinEigenGap_le_svdBlockGap G₁ᴴ G₂ᴴ (by simpa only [Nat.min_comm] using i.isLt)
  · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
    rw [svdBlockGap_conjTranspose G₁ G₂ i]
    exact svdMinEigenGap_le_svdBlockGap G₁ G₂ (by simpa only [Nat.min_comm] using i.isLt)

end ConjTransposeGaps

/-! ### 2. Rectangular Global-Gap Equality Characterization -/

section GlobalGapEquality

variable {𝕜 ι₁ ι₂ κ₁ κ₂ : Type*} [RCLike 𝕜]
  [Fintype ι₁] [Fintype ι₂] [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]

private lemma exists_svdBlockDiag_eq_zero_of_dims
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜)
    (hm : Fintype.card ι₁ ≤ Fintype.card κ₁) (hl : Fintype.card κ₂ ≤ Fintype.card ι₂)
    (h0₁ : (0 : ℝ) ∈ svdSpectrum G₁) (h0₂ : (0 : ℝ) ∈ svdSpectrum G₂) :
    ∃ i : Fin (min (Fintype.card (ι₁ ⊕ ι₂)) (Fintype.card (κ₁ ⊕ κ₂))),
      (toEuclideanLin
        (fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜) (0 : Matrix ι₂ κ₁ 𝕜) G₂)).singularValues i = 0 := by
  classical
  let Btil := fromBlocks G₁ (0 : Matrix ι₁ κ₂ 𝕜) (0 : Matrix ι₂ κ₁ 𝕜) G₂
  let hJB := Matrix.isHermitian_blockDilation Btil
  let hJ₁ := Matrix.isHermitian_blockDilation G₁
  let hJ₂ := Matrix.isHermitian_blockDilation G₂
  have hc₁ :
      max (Fintype.card ι₁) (Fintype.card κ₁) - min (Fintype.card ι₁) (Fintype.card κ₁) ≤
        Multiset.count 0 (Finset.univ.val.map hJ₁.eigenvalues₀) :=
    count_zero_jordanWielandt_ge_diff G₁
  have hc₂ :
      max (Fintype.card ι₂) (Fintype.card κ₂) - min (Fintype.card ι₂) (Fintype.card κ₂) ≤
        Multiset.count 0 (Finset.univ.val.map hJ₂.eigenvalues₀) :=
    count_zero_jordanWielandt_ge_diff G₂
  have hsq₁ : Fintype.card ι₁ = Fintype.card κ₁ →
      2 ≤ Multiset.count 0 (Finset.univ.val.map hJ₁.eigenvalues₀) :=
    fun heq ↦ count_zero_jordanWielandt_ge_two_of_card_eq G₁ heq h0₁
  have hsq₂ : Fintype.card ι₂ = Fintype.card κ₂ →
      2 ≤ Multiset.count 0 (Finset.univ.val.map hJ₂.eigenvalues₀) :=
    fun heq ↦ count_zero_jordanWielandt_ge_two_of_card_eq G₂ heq h0₂
  have hstrict :
      max (Fintype.card (ι₁ ⊕ ι₂)) (Fintype.card (κ₁ ⊕ κ₂)) -
          min (Fintype.card (ι₁ ⊕ ι₂)) (Fintype.card (κ₁ ⊕ κ₂)) <
        Multiset.count 0 (Finset.univ.val.map hJB.eigenvalues₀) := by
    rw [map_eigenvalues_jordanWielandt_blockDiag G₁ G₂, Multiset.count_add]
    simp only [Fintype.card_sum] at *
    by_cases h1 : Fintype.card ι₁ = Fintype.card κ₁ <;>
      by_cases h2 : Fintype.card ι₂ = Fintype.card κ₂
    · have := hsq₁ h1; have := hsq₂ h2; omega
    · have := hsq₁ h1; omega
    · have := hsq₂ h2; omega
    · omega
  by_contra hall
  push Not at hall
  have hpos : ∀ i : Fin (min (Fintype.card (ι₁ ⊕ ι₂)) (Fintype.card (κ₁ ⊕ κ₂))),
      0 < Btil.toEuclideanLin.singularValues i := by
    intro i
    exact lt_of_le_of_ne (Btil.toEuclideanLin.singularValues_nonneg i) (Ne.symm (hall i))
  have heq_cnt := count_zero_jordanWielandt_eq_diff_of_forall_pos Btil hpos
  omega

private lemma svdMinEigenGap_eq_svdSpectralMinGap_of_le_left_le_right
    [Nonempty (ι₁ ⊕ ι₂)] [Nonempty (κ₁ ⊕ κ₂)] [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜)
    (hm : Fintype.card ι₁ ≤ Fintype.card κ₁) (hl : Fintype.card κ₂ ≤ Fintype.card ι₂) :
    svdMinEigenGap G₁ G₂ = svdSpectralMinGap G₁ G₂ := by
  refine le_antisymm ?_ (svdSpectralMinGap_le_svdMinEigenGap G₁ G₂)
  let S := Finset.univ.image fun p :
      Fin (max (Fintype.card ι₁) (Fintype.card κ₁)) ×
        Fin (max (Fintype.card ι₂) (Fintype.card κ₂)) ↦
    |G₁.toEuclideanLin.singularValues p.1 - G₂.toEuclideanLin.singularValues p.2|
  have hS_ne : S.Nonempty :=
    Finset.image_nonempty.mpr
      (@Finset.univ_nonempty _ _
        ⟨(Classical.choice (svdIndex_nonempty ι₁ κ₁),
          Classical.choice (svdIndex_nonempty ι₂ κ₂))⟩)
  have hmin_mem : svdSpectralMinGap G₁ G₂ ∈ S := Finset.min'_mem S hS_ne
  obtain ⟨⟨j₁, j₂⟩, -, hpair⟩ := Finset.mem_image.mp hmin_mem
  set μ₁ := G₁.toEuclideanLin.singularValues j₁
  set μ₂ := G₂.toEuclideanLin.singularValues j₂
  have hμ₁_nn : 0 ≤ μ₁ := G₁.toEuclideanLin.singularValues_nonneg j₁
  have hμ₂_nn : 0 ≤ μ₂ := G₂.toEuclideanLin.singularValues_nonneg j₂
  rcases lt_or_eq_of_le hμ₁_nn with hμ₁_pos | hμ₁_zero
  · obtain ⟨i, hi⟩ := pos_mem_svdBlockDiag_of_mem_svdSpectrum G₁ G₂ hμ₁_pos (Or.inl ⟨j₁, rfl⟩)
    calc svdMinEigenGap G₁ G₂
        ≤ svdBlockGap G₁ G₂ i := svdMinEigenGap_le_svdBlockGap G₁ G₂ i.isLt
      _ = svdDist μ₁ G₂ := by
          rw [svdBlockGap_eq_of_mem_left G₁ G₂ (by rw [hi]; exact ⟨j₁, rfl⟩), hi]
      _ ≤ |μ₁ - μ₂| := svdDist_le μ₁ G₂ j₂
      _ = svdSpectralMinGap G₁ G₂ := hpair
  · rcases lt_or_eq_of_le hμ₂_nn with hμ₂_pos | hμ₂_zero
    · obtain ⟨i, hi⟩ := pos_mem_svdBlockDiag_of_mem_svdSpectrum G₁ G₂ hμ₂_pos (Or.inr ⟨j₂, rfl⟩)
      calc svdMinEigenGap G₁ G₂
          ≤ svdBlockGap G₁ G₂ i := svdMinEigenGap_le_svdBlockGap G₁ G₂ i.isLt
        _ = svdDist μ₂ G₁ := by
            rw [svdBlockGap_eq_of_mem_right G₁ G₂ (by rw [hi]; exact ⟨j₂, rfl⟩), hi]
        _ ≤ |μ₂ - μ₁| := svdDist_le μ₂ G₁ j₁
        _ = |μ₁ - μ₂| := abs_sub_comm μ₂ μ₁
        _ = svdSpectralMinGap G₁ G₂ := hpair
    · have h0₁ : (0 : ℝ) ∈ svdSpectrum G₁ := ⟨j₁, hμ₁_zero.symm⟩
      have h0₂ : (0 : ℝ) ∈ svdSpectrum G₂ := ⟨j₂, hμ₂_zero.symm⟩
      obtain ⟨i, hi⟩ := exists_svdBlockDiag_eq_zero_of_dims G₁ G₂ hm hl h0₁ h0₂
      calc svdMinEigenGap G₁ G₂
          ≤ svdBlockGap G₁ G₂ i := svdMinEigenGap_le_svdBlockGap G₁ G₂ i.isLt
        _ = svdDist 0 G₂ := by
            rw [svdBlockGap_eq_of_mem_left G₁ G₂ (by rw [hi]; exact h0₁), hi]
        _ ≤ |(0 : ℝ) - μ₂| := svdDist_le 0 G₂ j₂
        _ = |μ₁ - μ₂| := by rw [← hμ₁_zero]
        _ = svdSpectralMinGap G₁ G₂ := hpair

/-- Exact rectangular dimension characterization for equality in `\label{eq:mineta-i-sv}`:
when `(card ι₁ ≤ card κ₁ ∧ card κ₂ ≤ card ι₂) ∨ (card κ₁ ≤ card ι₁ ∧ card ι₂ ≤ card κ₂)`,
the index-minimum singular value gap `svdMinEigenGap G₁ G₂` equals the pairwise spectral gap
`svdSpectralMinGap G₁ G₂`. -/
theorem svdMinEigenGap_eq_svdSpectralMinGap_of_dims
    [Nonempty (ι₁ ⊕ ι₂)] [Nonempty (κ₁ ⊕ κ₂)] [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜)
    (hdims :
      (Fintype.card ι₁ ≤ Fintype.card κ₁ ∧ Fintype.card κ₂ ≤ Fintype.card ι₂) ∨
      (Fintype.card κ₁ ≤ Fintype.card ι₁ ∧ Fintype.card ι₂ ≤ Fintype.card κ₂)) :
    svdMinEigenGap G₁ G₂ = svdSpectralMinGap G₁ G₂ := by
  classical
  rcases hdims with ⟨hm, hl⟩ | ⟨hk, hn⟩
  · exact svdMinEigenGap_eq_svdSpectralMinGap_of_le_left_le_right G₁ G₂ hm hl
  · let _ : Nonempty (κ₁ ⊕ ι₁) := (inferInstance : Nonempty (ι₁ ⊕ κ₁)).elim fun z ↦ ⟨z.swap⟩
    let _ : Nonempty (κ₂ ⊕ ι₂) := (inferInstance : Nonempty (ι₂ ⊕ κ₂)).elim fun z ↦ ⟨z.swap⟩
    rw [← svdMinEigenGap_conjTranspose G₁ G₂, ← svdSpectralMinGap_conjTranspose G₁ G₂]
    exact svdMinEigenGap_eq_svdSpectralMinGap_of_le_left_le_right G₁ᴴ G₂ᴴ hk hn

/-- Complete sharp dimension characterization for equality in `\label{eq:mineta-i-sv}`:
whenever $G_1$ and $G_2$ are not both strictly tall and not both strictly wide — i.e.,
`(card ι₁ ≤ card κ₁ ∨ card ι₂ ≤ card κ₂) ∧ (card κ₁ ≤ card ι₁ ∨ card κ₂ ≤ card ι₂)` —
the index-minimum singular value gap `svdMinEigenGap G₁ G₂` equals the pairwise spectral gap
`svdSpectralMinGap G₁ G₂`. -/
theorem svdMinEigenGap_eq_svdSpectralMinGap
    [Nonempty (ι₁ ⊕ ι₂)] [Nonempty (κ₁ ⊕ κ₂)] [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜)
    (hdims :
      (Fintype.card ι₁ ≤ Fintype.card κ₁ ∨ Fintype.card ι₂ ≤ Fintype.card κ₂) ∧
      (Fintype.card κ₁ ≤ Fintype.card ι₁ ∨ Fintype.card κ₂ ≤ Fintype.card ι₂)) :
    svdMinEigenGap G₁ G₂ = svdSpectralMinGap G₁ G₂ :=
  svdMinEigenGap_eq_svdSpectralMinGap_of_dims G₁ G₂ (by omega)

/-- When the first diagonal block $G_1$ is square (`card ι₁ = card κ₁`), the two global singular
value gap expressions in `\label{eq:mineta-i-sv}` always coincide. -/
theorem svdMinEigenGap_eq_svdSpectralMinGap_of_square_left
    [Nonempty (ι₁ ⊕ ι₂)] [Nonempty (κ₁ ⊕ κ₂)] [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜)
    (hsq : Fintype.card ι₁ = Fintype.card κ₁) :
    svdMinEigenGap G₁ G₂ = svdSpectralMinGap G₁ G₂ := by
  rcases le_total (Fintype.card κ₂) (Fintype.card ι₂) with h | h
  · exact svdMinEigenGap_eq_svdSpectralMinGap_of_dims G₁ G₂ (Or.inl ⟨hsq.le, h⟩)
  · exact svdMinEigenGap_eq_svdSpectralMinGap_of_dims G₁ G₂ (Or.inr ⟨hsq.ge, h⟩)

/-- When the second diagonal block $G_2$ is square (`card ι₂ = card κ₂`), the two global singular
value gap expressions in `\label{eq:mineta-i-sv}` always coincide. -/
theorem svdMinEigenGap_eq_svdSpectralMinGap_of_square_right
    [Nonempty (ι₁ ⊕ ι₂)] [Nonempty (κ₁ ⊕ κ₂)] [Nonempty (ι₁ ⊕ κ₁)] [Nonempty (ι₂ ⊕ κ₂)]
    (G₁ : Matrix ι₁ κ₁ 𝕜) (G₂ : Matrix ι₂ κ₂ 𝕜)
    (hsq : Fintype.card ι₂ = Fintype.card κ₂) :
    svdMinEigenGap G₁ G₂ = svdSpectralMinGap G₁ G₂ := by
  rcases le_total (Fintype.card ι₁) (Fintype.card κ₁) with h | h
  · exact svdMinEigenGap_eq_svdSpectralMinGap_of_dims G₁ G₂ (Or.inl ⟨h, hsq.ge⟩)
  · exact svdMinEigenGap_eq_svdSpectralMinGap_of_dims G₁ G₂ (Or.inr ⟨h, hsq.le⟩)

end GlobalGapEquality

/-! ### 3. Rectangular Mismatch Counterexamples (`2 × 1` Tall and `1 × 2` Wide) -/

section Counterexamples

private noncomputable def colVec2 {𝕜 : Type*} [RCLike 𝕜] (a : ℝ) : Matrix (Fin 2) (Fin 1) 𝕜 :=
  Matrix.of fun i _ ↦ if i = 0 then (a : 𝕜) else 0

private lemma charpoly_fin_one_const {𝕜 : Type*} [RCLike 𝕜] (c : 𝕜) :
    (Matrix.of fun (_ _ : Fin 1) ↦ c).charpoly = Polynomial.X - Polynomial.C c := by
  rw [Matrix.charpoly, Matrix.det_fin_one, Matrix.charmatrix_apply_eq]
  rfl

private lemma colVec2_singularValues {𝕜 : Type*} [RCLike 𝕜] {a : ℝ} (ha : 0 ≤ a) :
    (colVec2 (𝕜 := 𝕜) a).toEuclideanLin.singularValues 0 = a ∧
      (colVec2 (𝕜 := 𝕜) a).toEuclideanLin.singularValues 1 = 0 := by
  let G : Matrix (Fin 2) (Fin 1) 𝕜 := colVec2 a
  have hgram : Gᴴ * G = Matrix.of fun _ _ ↦ ((a ^ 2 : ℝ) : 𝕜) := by
    ext i j
    fin_cases i; fin_cases j
    simp [G, colVec2, Matrix.mul_apply, sq, RCLike.ofReal_mul]
  have hcp : (Gᴴ * G).charpoly =
      (([a ^ 2] : List ℝ).map fun r : ℝ ↦ Polynomial.X - Polynomial.C (r : 𝕜)).prod := by
    rw [hgram, charpoly_fin_one_const]
    simp
  have hlist :
      List.ofFn (isHermitian_conjTranspose_mul_self G).eigenvalues₀ = [a ^ 2] :=
    list_ofFn_eigenvalues₀_eq (isHermitian_conjTranspose_mul_self G)
      (List.pairwise_singleton _ _) hcp
  have heig0 : (isHermitian_conjTranspose_mul_self G).eigenvalues₀ ⟨0, by decide⟩ = a ^ 2 :=
    eigenvalues₀_getElem_eq_of_list hlist ⟨0, by decide⟩ (a ^ 2) rfl
  refine ⟨?_, matrix_singularValues_of_min_le G (by decide)⟩
  rw [matrix_singularValues_eq_sqrt_eigenvalues₀_conjTranspose_mul_self G (i := 0) (by decide),
    heig0, Real.sqrt_sq ha]

private lemma fromBlocks_colVec2_singularValues {𝕜 : Type*} [RCLike 𝕜] :
    let G₁ : Matrix (Fin 2) (Fin 1) 𝕜 := colVec2 3
    let G₂ : Matrix (Fin 2) (Fin 1) 𝕜 := colVec2 5
    let Btil : Matrix (Fin 2 ⊕ Fin 2) (Fin 1 ⊕ Fin 1) 𝕜 := fromBlocks G₁ 0 0 G₂
    Btil.toEuclideanLin.singularValues 0 = 5 ∧ Btil.toEuclideanLin.singularValues 1 = 3 := by
  intro G₁ G₂ Btil
  have hgram : Btilᴴ * Btil =
      fromBlocks (Matrix.of fun _ _ ↦ ((9 : ℝ) : 𝕜)) 0 0
        (Matrix.of fun _ _ ↦ ((25 : ℝ) : 𝕜)) := by
    rw [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]
    congr 1
    · ext i j; fin_cases i; fin_cases j
      rw [show (9 : ℝ) = 3 * 3 by norm_num]
      simp [G₁, colVec2, Matrix.mul_apply, RCLike.ofReal_mul]
    · ext i j; fin_cases i; fin_cases j
      rw [show (25 : ℝ) = 5 * 5 by norm_num]
      simp [G₂, colVec2, Matrix.mul_apply, RCLike.ofReal_mul]
  have hcp : (Btilᴴ * Btil).charpoly =
      (([25, 9] : List ℝ).map fun r : ℝ ↦ Polynomial.X - Polynomial.C (r : 𝕜)).prod := by
    rw [hgram, Matrix.charpoly_fromBlocks_zero, charpoly_fin_one_const, charpoly_fin_one_const]
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    ring
  have hpw : ([25, 9] : List ℝ).Pairwise (· ≥ ·) := by simp; norm_num
  have hlist :
      List.ofFn (isHermitian_conjTranspose_mul_self Btil).eigenvalues₀ = [25, 9] :=
    list_ofFn_eigenvalues₀_eq (isHermitian_conjTranspose_mul_self Btil) hpw hcp
  have heig0 : (isHermitian_conjTranspose_mul_self Btil).eigenvalues₀ ⟨0, by decide⟩ = 25 :=
    eigenvalues₀_getElem_eq_of_list hlist ⟨0, by decide⟩ 25 rfl
  have heig1 : (isHermitian_conjTranspose_mul_self Btil).eigenvalues₀ ⟨1, by decide⟩ = 9 :=
    eigenvalues₀_getElem_eq_of_list hlist ⟨1, by decide⟩ 9 rfl
  refine ⟨?_, ?_⟩
  · rw [matrix_singularValues_eq_sqrt_eigenvalues₀_conjTranspose_mul_self Btil (i := 0) (by decide),
      heig0, show (25 : ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  · rw [matrix_singularValues_eq_sqrt_eigenvalues₀_conjTranspose_mul_self Btil (i := 1) (by decide),
      heig1, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Explicit strictly-tall `2 × 1` counterexample to the second equality in
`\label{eq:mineta-i-sv}`: for $G_1 = \binom{3}{0}$ and $G_2 = \binom{5}{0}$,
`svdMinEigenGap G₁ G₂ = 2` whereas `svdSpectralMinGap G₁ G₂ = 0`. -/
theorem svd_mineta_rect_mismatch_counterexample (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (G₁ : Matrix (Fin 2) (Fin 1) 𝕜) (G₂ : Matrix (Fin 2) (Fin 1) 𝕜),
      G₁ ≠ 0 ∧ G₂ ≠ 0 ∧
        svdMinEigenGap G₁ G₂ = 2 ∧
        svdSpectralMinGap G₁ G₂ = 0 ∧
        svdMinEigenGap G₁ G₂ ≠ svdSpectralMinGap G₁ G₂ := by
  let G₁ : Matrix (Fin 2) (Fin 1) 𝕜 := colVec2 3
  let G₂ : Matrix (Fin 2) (Fin 1) 𝕜 := colVec2 5
  obtain ⟨hG₁_0, hG₁_1⟩ := colVec2_singularValues (𝕜 := 𝕜) (a := 3) (by norm_num)
  obtain ⟨hG₂_0, hG₂_1⟩ := colVec2_singularValues (𝕜 := 𝕜) (a := 5) (by norm_num)
  obtain ⟨hB_0, hB_1⟩ := fromBlocks_colVec2_singularValues (𝕜 := 𝕜)
  have hG₁_ne : G₁ ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 0
    simp [G₁, colVec2] at this
  have hG₂_ne : G₂ ≠ 0 := fun h ↦ by
    have := congrFun (congrFun h 0) 0
    simp [G₂, colVec2] at this
  have hspec : svdSpectralMinGap G₁ G₂ = 0 := by
    refine le_antisymm ?_ (svdSpectralMinGap_nonneg G₁ G₂)
    have hle := svdSpectralMinGap_le G₁ G₂ ⟨1, by decide⟩ ⟨1, by decide⟩
    dsimp only at hle
    rw [hG₁_1, hG₂_1, sub_self, abs_zero] at hle
    exact hle
  have hdist_5_G₁ : svdDist 5 G₁ = 2 := by
    refine le_antisymm ?_ (le_svdDist G₁ fun j ↦ ?_)
    · have hle := svdDist_le 5 G₁ ⟨0, by decide⟩
      dsimp only at hle
      rw [hG₁_0] at hle
      norm_num at hle
      exact hle
    · fin_cases j
      · dsimp only; rw [hG₁_0]; norm_num
      · dsimp only; rw [hG₁_1]; norm_num
  have hdist_3_G₂ : svdDist 3 G₂ = 2 := by
    refine le_antisymm ?_ (le_svdDist G₂ fun j ↦ ?_)
    · have hle := svdDist_le 3 G₂ ⟨0, by decide⟩
      dsimp only at hle
      rw [hG₂_0] at hle
      norm_num at hle
      exact hle
    · fin_cases j
      · dsimp only; rw [hG₂_0]; norm_num
      · dsimp only; rw [hG₂_1]; norm_num
  have hgap0 : svdBlockGap G₁ G₂ 0 = 2 := by
    have hmem : (toEuclideanLin
        (fromBlocks G₁ (0 : Matrix (Fin 2) (Fin 1) 𝕜)
          (0 : Matrix (Fin 2) (Fin 1) 𝕜) G₂)).singularValues 0 ∈ svdSpectrum G₂ :=
      ⟨⟨0, by decide⟩, hG₂_0.trans hB_0.symm⟩
    rw [svdBlockGap_eq_of_mem_right G₁ G₂ hmem, hB_0, hdist_5_G₁]
  have hgap1 : svdBlockGap G₁ G₂ 1 = 2 := by
    have hmem : (toEuclideanLin
        (fromBlocks G₁ (0 : Matrix (Fin 2) (Fin 1) 𝕜)
          (0 : Matrix (Fin 2) (Fin 1) 𝕜) G₂)).singularValues 1 ∈ svdSpectrum G₁ :=
      ⟨⟨0, by decide⟩, hG₁_0.trans hB_1.symm⟩
    rw [svdBlockGap_eq_of_mem_left G₁ G₂ hmem, hB_1, hdist_3_G₂]
  have hmin : svdMinEigenGap G₁ G₂ = 2 := by
    refine le_antisymm ?_ ?_
    · exact (svdMinEigenGap_le_svdBlockGap G₁ G₂ (i := 0) (by decide)).trans (le_of_eq hgap0)
    · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hy
      fin_cases i
      · exact le_of_eq hgap0.symm
      · exact le_of_eq hgap1.symm
  exact ⟨G₁, G₂, hG₁_ne, hG₂_ne, hmin, hspec, by rw [hmin, hspec]; norm_num⟩

/-- Explicit strictly-wide `1 × 2` counterexample to the second equality in
`\label{eq:mineta-i-sv}`: for $G_1 = (3 \;\; 0)$ and $G_2 = (5 \;\; 0)$, `svdMinEigenGap G₁ G₂ = 2`
whereas `svdSpectralMinGap G₁ G₂ = 0`. -/
theorem svd_mineta_wide_mismatch_counterexample (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (G₁ : Matrix (Fin 1) (Fin 2) 𝕜) (G₂ : Matrix (Fin 1) (Fin 2) 𝕜),
      G₁ ≠ 0 ∧ G₂ ≠ 0 ∧
        svdMinEigenGap G₁ G₂ = 2 ∧
        svdSpectralMinGap G₁ G₂ = 0 ∧
        svdMinEigenGap G₁ G₂ ≠ svdSpectralMinGap G₁ G₂ := by
  obtain ⟨G₁, G₂, hG₁, hG₂, hmin, hspec, hne⟩ := svd_mineta_rect_mismatch_counterexample 𝕜
  refine ⟨G₁ᴴ, G₂ᴴ, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun h ↦ hG₁ (by rw [← conjTranspose_conjTranspose G₁, h, conjTranspose_zero])
  · exact fun h ↦ hG₂ (by rw [← conjTranspose_conjTranspose G₂, h, conjTranspose_zero])
  · rwa [svdMinEigenGap_conjTranspose G₁ G₂]
  · rwa [svdSpectralMinGap_conjTranspose G₁ G₂]
  · rwa [svdMinEigenGap_conjTranspose G₁ G₂, svdSpectralMinGap_conjTranspose G₁ G₂]

end Counterexamples

/-! ### 4. Non-Square Complex Block Perturbation Non-Vacuity Witness -/

section NonVacuity

/-- Concrete non-square complex block matrix witness over `ℂ` with `G₁ : Matrix (Fin 2) (Fin 1) ℂ`,
`G₂ : Matrix (Fin 1) (Fin 2) ℂ`, `E₁ : Matrix (Fin 2) (Fin 2) ℂ`, `E₂ : Matrix (Fin 1) (Fin 1) ℂ`,
verifying non-degeneracy, `E₁ 0 0 = Complex.I`, `svdMinEigenGap G₁ G₂ = svdSpectralMinGap G₁ G₂`,
and all three block, column-appended, and row-appended perturbation bounds. -/
theorem svdBlock_complex_witness :
    ∃ (G₁ : Matrix (Fin 2) (Fin 1) ℂ) (G₂ : Matrix (Fin 1) (Fin 2) ℂ)
      (E₁ : Matrix (Fin 2) (Fin 2) ℂ) (E₂ : Matrix (Fin 1) (Fin 1) ℂ),
      G₁ ≠ 0 ∧ G₂ ≠ 0 ∧ E₁ ≠ 0 ∧ E₂ ≠ 0 ∧
      E₁ 0 0 = Complex.I ∧
      svdMinEigenGap G₁ G₂ = svdSpectralMinGap G₁ G₂ ∧
      (∀ i < min (Fintype.card (Fin 2 ⊕ Fin 1)) (Fintype.card (Fin 1 ⊕ Fin 2)),
        |(fromBlocks G₁ E₁ E₂ G₂).toEuclideanLin.singularValues i -
            (toEuclideanLin
              (fromBlocks G₁ (0 : Matrix (Fin 2) (Fin 2) ℂ)
                (0 : Matrix (Fin 1) (Fin 1) ℂ) G₂)).singularValues i| ≤
          Matrix.liLiBound (svdBlockGap G₁ G₂ i) (max ‖E₁‖ ‖E₂‖)) ∧
      (∀ i < min (Fintype.card (Fin 2)) (Fintype.card (Fin 1 ⊕ Fin 2)),
        let sig := (fromCols G₁ E₁).toEuclideanLin.singularValues i
        let sigTil := (fromCols G₁ (0 : Matrix (Fin 2) (Fin 2) ℂ)).toEuclideanLin.singularValues i
        |sig - sigTil| ≤ 2 * ‖E₁‖ ^ 2 / (2 * sigTil + √(sigTil ^ 2 + 4 * ‖E₁‖ ^ 2))) ∧
      (∀ i < min (Fintype.card (Fin 2 ⊕ Fin 1)) (Fintype.card (Fin 1)),
        let sig := (fromRows G₁ E₂).toEuclideanLin.singularValues i
        let sigTil := (fromRows G₁ (0 : Matrix (Fin 1) (Fin 1) ℂ)).toEuclideanLin.singularValues i
        |sig - sigTil| ≤ 2 * ‖E₂‖ ^ 2 / (2 * sigTil + √(sigTil ^ 2 + 4 * ‖E₂‖ ^ 2))) := by
  let G₁ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then (3 : ℂ) else 0
  let G₂ : Matrix (Fin 1) (Fin 2) ℂ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℂ) else 0
  let E₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then Complex.I else 0
  let E₂ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (1 : ℂ)
  refine ⟨G₁, G₂, E₁, E₂, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_⟩
  · exact fun h ↦ by simpa [G₁] using congrFun (congrFun h 0) 0
  · exact fun h ↦ by simpa [G₂] using congrFun (congrFun h 0) 0
  · exact fun h ↦ by simpa [E₁] using congrFun (congrFun h 0) 0
  · exact fun h ↦ by simpa [E₂] using congrFun (congrFun h 0) 0
  · exact svdMinEigenGap_eq_svdSpectralMinGap_of_dims G₁ G₂ (Or.inr ⟨by decide, by decide⟩)
  · exact fun i hi ↦ svdBlock_abs_singularValues_sub_le_svdBlockGap G₁ G₂ E₁ E₂ hi
  · exact fun i hi ↦ svdFromCols_abs_singularValues_sub_le G₁ E₁ hi
  · exact fun i hi ↦ svdFromRows_abs_singularValues_sub_le G₁ E₂ hi

/-- Concrete complex block perturbation witness over `ℂ` with `G₁ : Matrix (Fin 1) (Fin 1) ℂ`,
`G₂ : Matrix (Fin 2) (Fin 1) ℂ`, `E₁ : Matrix (Fin 1) (Fin 1) ℂ`, `E₂ : Matrix (Fin 2) (Fin 1) ℂ`,
verifying non-degeneracy, `E₁ 0 0 = Complex.I`, strictly positive equal global gaps
`svdMinEigenGap G₁ G₂ = 2` and `svdSpectralMinGap G₁ G₂ = 2`, `max ‖E₁‖ ‖E₂‖ = 1`, exact
leading singular value perturbation `√11 - 3 > 0`, and strict improvement over the Li–Li bound
and Weyl bound. -/
theorem svdBlock_strict_pos_gap_complex_witness :
    ∃ (G₁ : Matrix (Fin 1) (Fin 1) ℂ) (G₂ : Matrix (Fin 2) (Fin 1) ℂ)
      (E₁ : Matrix (Fin 1) (Fin 1) ℂ) (E₂ : Matrix (Fin 2) (Fin 1) ℂ),
      G₁ ≠ 0 ∧ G₂ ≠ 0 ∧ E₁ ≠ 0 ∧ E₂ ≠ 0 ∧
      E₁ 0 0 = Complex.I ∧
      svdMinEigenGap G₁ G₂ = 2 ∧
      svdSpectralMinGap G₁ G₂ = 2 ∧
      max ‖E₁‖ ‖E₂‖ = 1 ∧
      |(fromBlocks G₁ E₁ E₂ G₂).toEuclideanLin.singularValues 0 -
          (toEuclideanLin
            (fromBlocks G₁ (0 : Matrix (Fin 1) (Fin 1) ℂ)
              (0 : Matrix (Fin 2) (Fin 1) ℂ) G₂)).singularValues 0| = √11 - 3 ∧
      0 < √11 - 3 ∧
      √11 - 3 < Matrix.liLiBound (svdBlockGap G₁ G₂ 0) (max ‖E₁‖ ‖E₂‖) ∧
      Matrix.liLiBound (svdBlockGap G₁ G₂ 0) (max ‖E₁‖ ‖E₂‖) < max ‖E₁‖ ‖E₂‖ := by
  let G₁ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (3 : ℂ)
  let G₂ : Matrix (Fin 2) (Fin 1) ℂ := colVec2 1
  let E₁ : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ ↦ Complex.I
  let E₂ : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 1 then (1 : ℂ) else 0
  have hG₁_0 : G₁.toEuclideanLin.singularValues 0 = 3 := by
    have hgram : G₁ᴴ * G₁ = Matrix.of fun _ _ ↦ ((9 : ℝ) : ℂ) := by
      ext i j; fin_cases i; fin_cases j
      simp [G₁, Matrix.mul_apply]; norm_num
    have hcp : (G₁ᴴ * G₁).charpoly =
        (([9] : List ℝ).map fun r : ℝ ↦ Polynomial.X - Polynomial.C (r : ℂ)).prod := by
      rw [hgram, charpoly_fin_one_const]; simp
    have hlist := list_ofFn_eigenvalues₀_eq (isHermitian_conjTranspose_mul_self G₁)
      (List.pairwise_singleton _ _) hcp
    have heig0 := eigenvalues₀_getElem_eq_of_list hlist ⟨0, by decide⟩ 9 rfl
    rw [matrix_singularValues_eq_sqrt_eigenvalues₀_conjTranspose_mul_self G₁ (i := 0) (by decide),
      heig0, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  obtain ⟨hG₂_0, hG₂_1⟩ := colVec2_singularValues (𝕜 := ℂ) (a := 1) (by norm_num)
  have hspec : svdSpectralMinGap G₁ G₂ = 2 := by
    refine le_antisymm ?_ ?_
    · have hle := svdSpectralMinGap_le G₁ G₂ ⟨0, by decide⟩ ⟨0, by decide⟩
      dsimp only at hle
      rw [hG₁_0, hG₂_0] at hle
      norm_num at hle
      exact hle
    · refine Finset.le_min' _ _ _ fun y hy ↦ ?_
      obtain ⟨⟨j₁, j₂⟩, -, rfl⟩ := Finset.mem_image.mp hy
      fin_cases j₁; fin_cases j₂
      · dsimp only; rw [hG₁_0, hG₂_0]; norm_num
      · dsimp only; rw [hG₁_0, hG₂_1]; norm_num
  have hmin : svdMinEigenGap G₁ G₂ = 2 := by
    rw [svdMinEigenGap_eq_svdSpectralMinGap_of_square_left G₁ G₂ rfl, hspec]
  have hnormE₁ : ‖E₁‖ = 1 := by
    rw [← matrix_singularValues_zero_eq_l2_opNorm]
    have hgram : E₁ᴴ * E₁ = Matrix.of fun _ _ ↦ ((1 : ℝ) : ℂ) := by
      ext i j; fin_cases i; fin_cases j
      simp [E₁, Matrix.mul_apply]
    have hcp : (E₁ᴴ * E₁).charpoly =
        (([1] : List ℝ).map fun r : ℝ ↦ Polynomial.X - Polynomial.C (r : ℂ)).prod := by
      rw [hgram, charpoly_fin_one_const]; simp
    have hlist := list_ofFn_eigenvalues₀_eq (isHermitian_conjTranspose_mul_self E₁)
      (List.pairwise_singleton _ _) hcp
    have heig0 := eigenvalues₀_getElem_eq_of_list hlist ⟨0, by decide⟩ 1 rfl
    rw [matrix_singularValues_eq_sqrt_eigenvalues₀_conjTranspose_mul_self E₁ (i := 0) (by decide),
      heig0, Real.sqrt_one]
  have hnormE₂ : ‖E₂‖ = 1 := by
    rw [← matrix_singularValues_zero_eq_l2_opNorm]
    have hgram : E₂ᴴ * E₂ = Matrix.of fun _ _ ↦ ((1 : ℝ) : ℂ) := by
      ext i j; fin_cases i; fin_cases j
      simp [E₂, Matrix.mul_apply]
    have hcp : (E₂ᴴ * E₂).charpoly =
        (([1] : List ℝ).map fun r : ℝ ↦ Polynomial.X - Polynomial.C (r : ℂ)).prod := by
      rw [hgram, charpoly_fin_one_const]; simp
    have hlist := list_ofFn_eigenvalues₀_eq (isHermitian_conjTranspose_mul_self E₂)
      (List.pairwise_singleton _ _) hcp
    have heig0 := eigenvalues₀_getElem_eq_of_list hlist ⟨0, by decide⟩ 1 rfl
    rw [matrix_singularValues_eq_sqrt_eigenvalues₀_conjTranspose_mul_self E₂ (i := 0) (by decide),
      heig0, Real.sqrt_one]
  have hmax : max ‖E₁‖ ‖E₂‖ = 1 := by rw [hnormE₁, hnormE₂, max_self]
  let Btil : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 1) ℂ := fromBlocks G₁ 0 0 G₂
  have hBtil_0 : Btil.toEuclideanLin.singularValues 0 = 3 := by
    have hgram : Btilᴴ * Btil =
        fromBlocks (Matrix.of fun _ _ ↦ ((9 : ℝ) : ℂ)) 0 0
          (Matrix.of fun _ _ ↦ ((1 : ℝ) : ℂ)) := by
      rw [fromBlocks_conjTranspose, conjTranspose_zero, fromBlocks_multiply]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j
      · simp [G₁, Matrix.mul_apply]; norm_num
      · simp
      · simp
      · simp [G₂, colVec2, Matrix.mul_apply]
    have hcp : (Btilᴴ * Btil).charpoly =
        (([9, 1] : List ℝ).map fun r : ℝ ↦ Polynomial.X - Polynomial.C (r : ℂ)).prod := by
      rw [hgram, Matrix.charpoly_fromBlocks_zero, charpoly_fin_one_const, charpoly_fin_one_const]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    have hpw : ([9, 1] : List ℝ).Pairwise (· ≥ ·) := by simp
    have hlist := list_ofFn_eigenvalues₀_eq (isHermitian_conjTranspose_mul_self Btil) hpw hcp
    have heig0 := eigenvalues₀_getElem_eq_of_list hlist ⟨0, by decide⟩ 9 rfl
    rw [matrix_singularValues_eq_sqrt_eigenvalues₀_conjTranspose_mul_self Btil (i := 0) (by decide),
      heig0, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  let B : Matrix (Fin 1 ⊕ Fin 2) (Fin 1 ⊕ Fin 1) ℂ := fromBlocks G₁ E₁ E₂ G₂
  have hB_0 : B.toEuclideanLin.singularValues 0 = √11 := by
    have hgram : Bᴴ * B =
        fromBlocks (Matrix.of fun _ _ ↦ (10 : ℂ)) (Matrix.of fun _ _ ↦ 3 * Complex.I)
          (Matrix.of fun _ _ ↦ -3 * Complex.I) (Matrix.of fun _ _ ↦ (2 : ℂ)) := by
      rw [fromBlocks_conjTranspose, fromBlocks_multiply]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j
      · simp [G₁, E₂, Matrix.mul_apply]; norm_num
      · simp [G₁, G₂, E₁, E₂, colVec2, Matrix.mul_apply]
      · simp [G₁, G₂, E₁, E₂, colVec2, Matrix.mul_apply]; ring
      · simp [E₁, G₂, colVec2, Matrix.mul_apply]; norm_num
    let e : Fin 1 ⊕ Fin 1 ≃ Fin 2 :=
      ⟨Sum.elim (fun _ ↦ 0) (fun _ ↦ 1), fun k ↦ if k = 0 then .inl 0 else .inr 0,
        fun | .inl 0 => rfl | .inr 0 => rfl, fun | 0 => rfl | 1 => rfl⟩
    let M : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => 10
      | 0, 1 => 3 * Complex.I
      | 1, 0 => -3 * Complex.I
      | 1, 1 => 2
    have hM_eq : (Bᴴ * B).reindex e e = M := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hgram, M, e]
    have hI2' : Polynomial.C Complex.I ^ 2 = -1 := by
      rw [sq, ← Polynomial.C_mul, Complex.I_mul_I, map_neg, map_one]
    have hcp : (Bᴴ * B).charpoly =
        (([11, 1] : List ℝ).map fun r : ℝ ↦ Polynomial.X - Polynomial.C (r : ℂ)).prod := by
      rw [← charpoly_reindex e (Bᴴ * B), hM_eq, charpoly, det_fin_two,
        charmatrix_apply_eq, charmatrix_apply_eq,
        charmatrix_apply_ne _ 0 1 (by decide), charmatrix_apply_ne _ 1 0 (by decide)]
      simp only [M, Matrix.of_apply, Fin.isValue, map_neg, map_mul, map_ofNat,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Complex.ofReal_ofNat, Complex.ofReal_one, Polynomial.C_1]
      linear_combination 9 * hI2'
    have hpw : ([11, 1] : List ℝ).Pairwise (· ≥ ·) := by simp
    have hlist := list_ofFn_eigenvalues₀_eq (isHermitian_conjTranspose_mul_self B) hpw hcp
    have heig0 := eigenvalues₀_getElem_eq_of_list hlist ⟨0, by decide⟩ 11 rfl
    rw [matrix_singularValues_eq_sqrt_eigenvalues₀_conjTranspose_mul_self B (i := 0) (by decide),
      heig0]
  have hgap0 : svdBlockGap G₁ G₂ 0 = 2 := by
    have hmem : Btil.toEuclideanLin.singularValues 0 ∈ svdSpectrum G₁ :=
      ⟨⟨0, by decide⟩, hG₁_0.trans hBtil_0.symm⟩
    rw [svdBlockGap_eq_of_mem_left G₁ G₂ hmem, hBtil_0]
    refine le_antisymm ?_ (le_svdDist G₂ fun j ↦ ?_)
    · have hle := svdDist_le 3 G₂ ⟨0, by decide⟩
      dsimp only at hle
      rw [hG₂_0] at hle
      norm_num at hle
      exact hle
    · fin_cases j
      · dsimp only; rw [hG₂_0]; norm_num
      · dsimp only; rw [hG₂_1]; norm_num
  have h3_11 : 3 < √11 := (Real.sqrt_sq (by norm_num)).symm.trans_lt
    (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))
  have hli : Matrix.liLiBound 2 1 = √2 - 1 := by
    rw [Matrix.liLiBound_eq_sqrt_sub_div (by norm_num) 1,
      show (2 : ℝ) ^ 2 + 4 * 1 ^ 2 = 2 ^ 2 * 2 by norm_num,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have h11_sub : √11 - 3 < √2 - 1 := by
    have h11_ub : √11 < 10 / 3 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    have h2_lb : 7 / 5 < √2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have h2_ub : √2 < 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  refine ⟨G₁, G₂, E₁, E₂, ?_, ?_, ?_, ?_, rfl, hmin, hspec, hmax, ?_, ?_, ?_, ?_⟩
  · exact fun h ↦ by simpa [G₁] using congrFun (congrFun h 0) 0
  · exact fun h ↦ by simpa [G₂, colVec2] using congrFun (congrFun h 0) 0
  · exact fun h ↦ by simpa [E₁] using congrFun (congrFun h 0) 0
  · exact fun h ↦ by simpa [E₂] using congrFun (congrFun h 1) 0
  · change |B.toEuclideanLin.singularValues 0 - Btil.toEuclideanLin.singularValues 0| = √11 - 3
    rw [hB_0, hBtil_0, abs_of_pos (sub_pos.mpr h3_11)]
  · exact sub_pos.mpr h3_11
  · rw [hgap0, hmax, hli]; exact h11_sub
  · rw [hgap0, hmax, hli]; linarith

end NonVacuity

end Papers.arxiv_2508_08203
