module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malihe Nobakht Kooshkghazi, Salman
   Ahmadi-Asl, Andre L. F. de Almeida, "Randomized block Krylov method for approximation of
   truncated tensor SVD", arXiv:2504.04989, https://arxiv.org/abs/2504.04989. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.TProduct.TSVD
public import Papers.arxiv_2504_04989.Norms

/-!
# Truncated T-SVD, Eckart–Young–Mirsky Optimality, and Fast Half-Spectrum T-QR

Refactors the truncated tensor SVD, Equation `(12)`, tensor Eckart–Young–Mirsky optimality
(Equation `(13)`), and fast half-spectrum thin and full T-QR bridges (Algorithm 2) of
`arXiv:2504.04989` onto the canonical `PaperLib.NumericalAnalysis.LinearAlgebra.TProduct`
carriers (`Matrix.IsFullTSVD`, `Matrix.IsOrderedFullTSVD`, `Matrix.tubalRank`,
`Matrix.tTruncateFDiag`, `Matrix.IsFUpperTrapezoidal`, `Matrix.IsTQR`, `Matrix.IsThinTQR`)
under standard Lean axioms.

## Main declarations

1. **Singular-tube spectral norm and truncated T-SVD factors**:
   `tSigmaMax`, `tSigmaMax_def`, `tSigmaMax_nonneg`, `tSpectralNorm_eq_tSigmaMax_of_isFullTSVD`,
   `truncTSVD`, `truncTSVD_def`, `truncTSVDCompl`, `truncTSVDCompl_def`,
   `truncTSVD_eq_tMul_tTruncateFDiag`, `truncTSVDCompl_eq_tMul_sub_tTruncateFDiag`.
2. **Equation `(12)` and Pythagorean splitting**:
   `eq_truncTSVD_add_truncTSVDCompl`, `sub_truncTSVD_eq_truncTSVDCompl`,
   `tTranspose_truncTSVD_tMul_truncTSVDCompl`, `truncTSVD_tMul_tTranspose_truncTSVDCompl`,
   `tFrobNormSq_eq_truncTSVD_add_truncTSVDCompl`, `tubalRank_truncTSVD_le`.
3. **Equation `(13)` / tensor Eckart–Young–Mirsky**:
   `tFrobNormSq_sub_truncTSVD_le`, `tFrobNormSq_sub_truncTSVD_eq`,
   `tFrobNormSq_truncTSVDCompl_eq`, `isLeast_tFrobNormSq_truncTSVD`,
   `exists_orderedFullTSVD_truncTSVD_isLeast`.
4. **Algorithm 2 and upstream QR bridges**:
   `fastThinTQR_eq_isThinTQR`, `fastTQR_eq_isTQR`, `exists_fastThinTQR`, `exists_fastTQR`.

## Source correspondence

- `elsarticle-template-num.tex`:
  - T-SVD and tubal rank (Section 2, lines 363--371): `tSigmaMax`,
    `tSpectralNorm_eq_tSigmaMax_of_isFullTSVD`, `Matrix.IsFullTSVD`, `Matrix.IsOrderedFullTSVD`,
    `Matrix.tubalRank`, `Matrix.exists_orderedFullTSVD`.
  - T-QR and Algorithm 2 (, lines 372--376 and 415--433):
    `fastThinTQR_eq_isThinTQR`, `fastTQR_eq_isTQR`, `exists_fastThinTQR`, `exists_fastTQR`.
  - Truncated T-SVD and Equation `(12)` (, lines 768--783):
    `truncTSVD`, `truncTSVDCompl`, `eq_truncTSVD_add_truncTSVDCompl`,
    `tTranspose_truncTSVD_tMul_truncTSVDCompl`, `tubalRank_truncTSVD_le`.
  - Equation `(13)` / Eckart–Young–Mirsky (, lines 785--795):
    `tFrobNormSq_sub_truncTSVD_le`, `tFrobNormSq_sub_truncTSVD_eq`,
    `isLeast_tFrobNormSq_truncTSVD`.
-/

public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2504_04989

/-! ### 1. Singular-tube spectral norm and truncated T-SVD slicing -/

/-- Maximum singular-tube spectral norm `σ_max(S) = ‖S‖₂` of a middle factor `S`. -/
noncomputable def tSigmaMax {n₁ n₂ n₃ : ℕ}
    (S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) : ℝ :=
  tSpectralNorm S

theorem tSigmaMax_def {n₁ n₂ n₃ : ℕ} (S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    tSigmaMax S = tSpectralNorm S := by rfl

theorem tSigmaMax_nonneg {n₁ n₂ n₃ : ℕ} (S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    0 ≤ tSigmaMax S :=
  tSpectralNorm_nonneg S

/-- For any full T-SVD `Matrix.IsFullTSVD X U S V`, `tSpectralNorm X = tSigmaMax S`. -/
theorem tSpectralNorm_eq_tSigmaMax_of_isFullTSVD {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (h : Matrix.IsFullTSVD X U S V) :
    tSpectralNorm X = tSigmaMax S := by
  obtain ⟨hU, _, hV, hX⟩ := Matrix.isFullTSVD_iff.mp h
  rw [hX, tSigmaMax_def]
  exact tSpectralNorm_tMul_isTOrthogonal hU S hV.tTranspose

/-- Rank-`R` truncated T-SVD `U(:, 1:R, :) * S(1:R, 1:R, :) * V(:, 1:R, :)ᵀ`
(Equation `(12)` ). -/
def truncTSVD {n₁ n₂ n₃ : ℕ}
    (U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ)
    (R : ℕ) (hR₁ : R ≤ n₁) (hR₂ : R ≤ n₂) :
    Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ :=
  Matrix.tMul
    (Matrix.tMul (takeLateral R hR₁ U)
      (fun k ↦ (S k).submatrix (Fin.castLE hR₁) (Fin.castLE hR₂)))
    (Matrix.tTranspose (takeLateral R hR₂ V))

theorem truncTSVD_def {n₁ n₂ n₃ : ℕ}
    (U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ)
    (R : ℕ) (hR₁ : R ≤ n₁) (hR₂ : R ≤ n₂) :
    truncTSVD U S V R hR₁ hR₂ =
      Matrix.tMul
        (Matrix.tMul (takeLateral R hR₁ U)
          (fun k ↦ (S k).submatrix (Fin.castLE hR₁) (Fin.castLE hR₂)))
        (Matrix.tTranspose (takeLateral R hR₂ V)) := by rfl

/-- Residual tail `U(:, R+1:n₁, :) * S(R+1:n₁, R+1:n₂, :) * V(:, R+1:n₂, :)ᵀ` of a rank-`R`
truncated T-SVD (Equation `(12)` ). -/
def truncTSVDCompl {n₁ n₂ n₃ : ℕ}
    (U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ)
    (R : ℕ) (hR₁ : R ≤ n₁) (hR₂ : R ≤ n₂) :
    Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ :=
  Matrix.tMul
    (Matrix.tMul (dropLateral R hR₁ U)
      (fun k ↦ (S k).submatrix
        (fun i : Fin (n₁ - R) ↦ ⟨R + i.1, by omega⟩)
        (fun j : Fin (n₂ - R) ↦ ⟨R + j.1, by omega⟩)))
    (Matrix.tTranspose (dropLateral R hR₂ V))

theorem truncTSVDCompl_def {n₁ n₂ n₃ : ℕ}
    (U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ)
    (R : ℕ) (hR₁ : R ≤ n₁) (hR₂ : R ≤ n₂) :
    truncTSVDCompl U S V R hR₁ hR₂ =
      Matrix.tMul
        (Matrix.tMul (dropLateral R hR₁ U)
          (fun k ↦ (S k).submatrix
            (fun i : Fin (n₁ - R) ↦ ⟨R + i.1, by omega⟩)
            (fun j : Fin (n₂ - R) ↦ ⟨R + j.1, by omega⟩)))
        (Matrix.tTranspose (dropLateral R hR₂ V)) := by rfl

private lemma tMul_submatrix_embed {n₁ n₂ r₁ r₂ n₃ : ℕ}
    (U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ)
    (S_full : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (e₁ : Fin r₁ ↪ Fin n₁) (e₂ : Fin r₂ ↪ Fin n₂)
    (hdiag : ∀ d i j, S_full d i j =
      if _h : (∃ a, e₁ a = i) ∧ (∃ b, e₂ b = j) then S d i j else 0) :
    Matrix.tMul
        (Matrix.tMul (fun k ↦ (U k).submatrix id e₁)
          (fun k ↦ (S k).submatrix e₁ e₂))
        (Matrix.tTranspose (fun k ↦ (V k).submatrix id e₂)) =
      Matrix.tMul (Matrix.tMul U S_full) (Matrix.tTranspose V) := by
  ext m i j
  simp only [Matrix.tMul_entry, Matrix.tTranspose_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply, id_eq]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hswap1 :
      (∑ b : Fin r₂, (∑ d₁ : Fin n₃, ∑ a : Fin r₁,
        U (m - d - d₁) i (e₁ a) * S d₁ (e₁ a) (e₂ b)) * V (-d) j (e₂ b)) =
      ∑ d₁ : Fin n₃, ∑ b : Fin r₂, ∑ a : Fin r₁,
        U (m - d - d₁) i (e₁ a) * S d₁ (e₁ a) (e₂ b) * V (-d) j (e₂ b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [Finset.sum_mul]
  have hswap2 :
      (∑ l : Fin n₂, (∑ d₁ : Fin n₃, ∑ l₁ : Fin n₁,
        U (m - d - d₁) i l₁ * S_full d₁ l₁ l) * V (-d) j l) =
      ∑ d₁ : Fin n₃, ∑ l : Fin n₂, ∑ l₁ : Fin n₁,
        U (m - d - d₁) i l₁ * S_full d₁ l₁ l * V (-d) j l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
    rw [Finset.sum_mul]
  rw [hswap1, hswap2]
  refine Finset.sum_congr rfl fun d₁ _ ↦ ?_
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e₂))]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e₁))]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [hdiag d₁ (e₁ a) (e₂ b), dite_eq_left ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩]
    · intro l₁ _ hl₁
      have hnot : ¬ ∃ a, e₁ a = l₁ := by
        rintro ⟨a, rfl⟩; exact hl₁ (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩)
      rw [hdiag d₁ l₁ (e₂ b), dite_eq_right (fun h ↦ hnot h.1), mul_zero, zero_mul]
  · intro l _ hl
    have hnot : ¬ ∃ b, e₂ b = l := by
      rintro ⟨b, rfl⟩; exact hl (Finset.mem_map.mpr ⟨b, Finset.mem_univ _, rfl⟩)
    refine Finset.sum_eq_zero fun l₁ _ ↦ ?_
    rw [hdiag d₁ l₁ l, dite_eq_right (fun h ↦ hnot h.2), mul_zero, zero_mul]

/-- For an f-diagonal tensor `S`, the lateral-slice truncation `truncTSVD U S V R hR₁ hR₂` equals
the full-size zero-padded factorization `U * tTruncateFDiag S R * Vᵀ`. -/
theorem truncTSVD_eq_tMul_tTruncateFDiag {n₁ n₂ n₃ : ℕ}
    {U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hS : Matrix.IsFDiagonal S) (R : ℕ) (hR₁ : R ≤ n₁) (hR₂ : R ≤ n₂) :
    truncTSVD U S V R hR₁ hR₂ =
      Matrix.tMul (Matrix.tMul U (Matrix.tTruncateFDiag S R)) (Matrix.tTranspose V) := by
  let e₁ : Fin R ↪ Fin n₁ := ⟨Fin.castLE hR₁, Fin.castLE_injective hR₁⟩
  let e₂ : Fin R ↪ Fin n₂ := ⟨Fin.castLE hR₂, Fin.castLE_injective hR₂⟩
  rw [truncTSVD_def, takeLateral_def, takeLateral_def]
  refine tMul_submatrix_embed U S V (Matrix.tTruncateFDiag S R) e₁ e₂ fun d i j ↦ ?_
  simp only [Matrix.tTruncateFDiag_apply, e₁, e₂, Function.Embedding.coeFn_mk]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · split_ifs with h1 h2 h2
    · rfl
    · exfalso
      exact h2 ⟨⟨⟨i, h1.2⟩, Fin.ext rfl⟩, ⟨⟨j, hij ▸ h1.2⟩, Fin.ext rfl⟩⟩
    · rcases h2 with ⟨⟨a, ha⟩, _⟩
      exact absurd ⟨hij, ha ▸ a.isLt⟩ h1
    · rfl
  · rw [Matrix.isFDiagonal_iff.mp hS d i j hij, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hij]
    split_ifs <;> rfl

/-- For an f-diagonal tensor `S`, the residual `truncTSVDCompl U S V R hR₁ hR₂` equals
`U * (S - tTruncateFDiag S R) * Vᵀ`. -/
theorem truncTSVDCompl_eq_tMul_sub_tTruncateFDiag {n₁ n₂ n₃ : ℕ}
    {U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hS : Matrix.IsFDiagonal S) (R : ℕ) (hR₁ : R ≤ n₁) (hR₂ : R ≤ n₂) :
    truncTSVDCompl U S V R hR₁ hR₂ =
      Matrix.tMul (Matrix.tMul U (S - Matrix.tTruncateFDiag S R)) (Matrix.tTranspose V) := by
  let e₁ : Fin (n₁ - R) ↪ Fin n₁ :=
    ⟨fun i ↦ ⟨R + i.1, by omega⟩, fun a b h ↦ by
      ext; have := congrArg Fin.val h; dsimp at this; omega⟩
  let e₂ : Fin (n₂ - R) ↪ Fin n₂ :=
    ⟨fun j ↦ ⟨R + j.1, by omega⟩, fun a b h ↦ by
      ext; have := congrArg Fin.val h; dsimp at this; omega⟩
  have he₁ : ∀ a, e₁ a = ⟨R + a.1, by omega⟩ := fun _ ↦ rfl
  have he₂ : ∀ b, e₂ b = ⟨R + b.1, by omega⟩ := fun _ ↦ rfl
  rw [truncTSVDCompl_def, dropLateral_def, dropLateral_def]
  refine tMul_submatrix_embed U S V (S - Matrix.tTruncateFDiag S R) e₁ e₂ fun d i j ↦ ?_
  simp only [Pi.sub_apply, Matrix.sub_apply, Matrix.tTruncateFDiag_apply, he₁, he₂]
  by_cases hij : (i : ℕ) = (j : ℕ)
  · split_ifs with h1 h2 h2
    · exfalso
      rcases h2 with ⟨⟨a, ha⟩, _⟩
      have hval : (i : ℕ) = R + a.1 := congrArg Fin.val ha.symm
      have hlt : (i : ℕ) < R := h1.2
      omega
    · rw [sub_self]
    · rw [sub_zero]
    · exfalso
      apply h2
      have hR_le : R ≤ (i : ℕ) := by
        by_contra hlt
        exact h1 ⟨hij, Nat.lt_of_not_le hlt⟩
      refine ⟨⟨⟨i.1 - R, by omega⟩, Fin.ext (by simp; omega)⟩,
        ⟨⟨j.1 - R, by omega⟩, Fin.ext (by simp; omega)⟩⟩
  · have hS0 : S d i j = 0 := Matrix.isFDiagonal_iff.mp hS d i j hij
    rw [hS0, ite_eq_right_iff.mpr fun h ↦ absurd h.1 hij, sub_zero]
    split_ifs <;> rfl

/-! ### 2. Equation `(12)` and Pythagorean splitting -/

/-- **Equation `(12)` (, additive decomposition)**: `X = X_R + X_{R,⊥}` for any
full T-SVD `Matrix.IsFullTSVD X U S V`. -/
theorem eq_truncTSVD_add_truncTSVDCompl {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hSVD : Matrix.IsFullTSVD X U S V) (R : ℕ) (hR₁ : R ≤ n₁) (hR₂ : R ≤ n₂) :
    X = truncTSVD U S V R hR₁ hR₂ + truncTSVDCompl U S V R hR₁ hR₂ := by
  obtain ⟨_, hS, _, hX⟩ := Matrix.isFullTSVD_iff.mp hSVD
  rw [truncTSVD_eq_tMul_tTruncateFDiag hS R hR₁ hR₂,
    truncTSVDCompl_eq_tMul_sub_tTruncateFDiag hS R hR₁ hR₂,
    ← Matrix.add_tMul, ← Matrix.tMul_add, add_sub_cancel, ← hX]

/-- Residual difference form `X - truncTSVD U S V R hR₁ hR₂ = truncTSVDCompl U S V R hR₁ hR₂`
of Equation `(12)`. -/
theorem sub_truncTSVD_eq_truncTSVDCompl {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hSVD : Matrix.IsFullTSVD X U S V) (R : ℕ) (hR₁ : R ≤ n₁) (hR₂ : R ≤ n₂) :
    X - truncTSVD U S V R hR₁ hR₂ = truncTSVDCompl U S V R hR₁ hR₂ :=
  sub_eq_of_eq_add ((eq_truncTSVD_add_truncTSVDCompl hSVD R hR₁ hR₂).trans (add_comm _ _))

/-- **Equation `(12)` (, left orthogonality)**: `X_Rᵀ * X_{R,⊥} = 0`. -/
theorem tTranspose_truncTSVD_tMul_truncTSVDCompl {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hSVD : Matrix.IsFullTSVD X U S V) (R : ℕ) (hR₁ : R ≤ n₁) (hR₂ : R ≤ n₂) :
    Matrix.tMul (Matrix.tTranspose (truncTSVD U S V R hR₁ hR₂))
      (truncTSVDCompl U S V R hR₁ hR₂) = 0 := by
  obtain ⟨hU, _, _, _⟩ := Matrix.isFullTSVD_iff.mp hSVD
  rw [truncTSVD_def, truncTSVDCompl_def, Matrix.tTranspose_tMul, Matrix.tTranspose_tMul,
    Matrix.tTranspose_tTranspose]
  calc
    Matrix.tMul
        (Matrix.tMul (takeLateral R hR₂ V)
          (Matrix.tMul
            (Matrix.tTranspose fun k ↦ (S k).submatrix (Fin.castLE hR₁) (Fin.castLE hR₂))
            (Matrix.tTranspose (takeLateral R hR₁ U))))
        (Matrix.tMul
          (Matrix.tMul (dropLateral R hR₁ U)
            (fun k ↦ (S k).submatrix
              (fun i : Fin (n₁ - R) ↦ ⟨R + i.1, by omega⟩)
              (fun j : Fin (n₂ - R) ↦ ⟨R + j.1, by omega⟩)))
          (Matrix.tTranspose (dropLateral R hR₂ V))) =
      Matrix.tMul (takeLateral R hR₂ V)
        (Matrix.tMul
          (Matrix.tTranspose fun k ↦ (S k).submatrix (Fin.castLE hR₁) (Fin.castLE hR₂))
          (Matrix.tMul
            (Matrix.tMul (Matrix.tTranspose (takeLateral R hR₁ U)) (dropLateral R hR₁ U))
            (Matrix.tMul
              (fun k ↦ (S k).submatrix
                (fun i : Fin (n₁ - R) ↦ ⟨R + i.1, by omega⟩)
                (fun j : Fin (n₂ - R) ↦ ⟨R + j.1, by omega⟩))
              (Matrix.tTranspose (dropLateral R hR₂ V))))) := by
      simp only [Matrix.tMul_assoc]
    _ = 0 := by
      rw [tTranspose_takeLateral_tMul_dropLateral hU.isTOrthonormalCols R hR₁,
        Matrix.zero_tMul, Matrix.tMul_zero, Matrix.tMul_zero]

/-- **Equation `(12)` (, right orthogonality)**: `X_R * X_{R,⊥}ᵀ = 0`. -/
theorem truncTSVD_tMul_tTranspose_truncTSVDCompl {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hSVD : Matrix.IsFullTSVD X U S V) (R : ℕ) (hR₁ : R ≤ n₁) (hR₂ : R ≤ n₂) :
    Matrix.tMul (truncTSVD U S V R hR₁ hR₂)
      (Matrix.tTranspose (truncTSVDCompl U S V R hR₁ hR₂)) = 0 := by
  obtain ⟨_, _, hV, _⟩ := Matrix.isFullTSVD_iff.mp hSVD
  rw [truncTSVD_def, truncTSVDCompl_def, Matrix.tTranspose_tMul, Matrix.tTranspose_tMul,
    Matrix.tTranspose_tTranspose]
  calc
    Matrix.tMul
        (Matrix.tMul
          (Matrix.tMul (takeLateral R hR₁ U)
            (fun k ↦ (S k).submatrix (Fin.castLE hR₁) (Fin.castLE hR₂)))
          (Matrix.tTranspose (takeLateral R hR₂ V)))
        (Matrix.tMul (dropLateral R hR₂ V)
          (Matrix.tMul
            (Matrix.tTranspose fun k ↦ (S k).submatrix
              (fun i : Fin (n₁ - R) ↦ ⟨R + i.1, by omega⟩)
              (fun j : Fin (n₂ - R) ↦ ⟨R + j.1, by omega⟩))
            (Matrix.tTranspose (dropLateral R hR₁ U)))) =
      Matrix.tMul (takeLateral R hR₁ U)
        (Matrix.tMul
          (fun k ↦ (S k).submatrix (Fin.castLE hR₁) (Fin.castLE hR₂))
          (Matrix.tMul
            (Matrix.tMul (Matrix.tTranspose (takeLateral R hR₂ V)) (dropLateral R hR₂ V))
            (Matrix.tMul
              (Matrix.tTranspose fun k ↦ (S k).submatrix
                (fun i : Fin (n₁ - R) ↦ ⟨R + i.1, by omega⟩)
                (fun j : Fin (n₂ - R) ↦ ⟨R + j.1, by omega⟩))
              (Matrix.tTranspose (dropLateral R hR₁ U))))) := by
      simp only [Matrix.tMul_assoc]
    _ = 0 := by
      rw [tTranspose_takeLateral_tMul_dropLateral hV.isTOrthonormalCols R hR₂,
        Matrix.zero_tMul, Matrix.tMul_zero, Matrix.tMul_zero]

/-- Pythagorean squared Frobenius norm decomposition `‖X‖_F^2 = ‖X_R‖_F^2 + ‖X_{R,⊥}‖_F^2`. -/
theorem tFrobNormSq_eq_truncTSVD_add_truncTSVDCompl {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hSVD : Matrix.IsFullTSVD X U S V) (R : ℕ) (hR₁ : R ≤ n₁) (hR₂ : R ≤ n₂) :
    Matrix.tFrobNormSq X =
      Matrix.tFrobNormSq (truncTSVD U S V R hR₁ hR₂) +
        Matrix.tFrobNormSq (truncTSVDCompl U S V R hR₁ hR₂) := by
  conv_lhs => rw [eq_truncTSVD_add_truncTSVDCompl hSVD R hR₁ hR₂]
  exact tFrobNormSq_add_of_tTranspose_tMul_eq_zero
    (tTranspose_truncTSVD_tMul_truncTSVDCompl hSVD R hR₁ hR₂)

/-- The truncated T-SVD `truncTSVD U S V R hR₁ hR₂` has tubal rank at most `R`. -/
theorem tubalRank_truncTSVD_le {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ)
    (S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ)
    (R : ℕ) (hR₁ : R ≤ n₁) (hR₂ : R ≤ n₂) :
    Matrix.tubalRank (truncTSVD U S V R hR₁ hR₂) ≤ R := by
  rw [truncTSVD_def]
  refine (Matrix.tubalRank_tMul_le _ _).trans ((min_le_left _ _).trans ?_)
  refine (Matrix.tubalRank_tMul_le _ _).trans ((min_le_left _ _).trans ?_)
  exact (Matrix.tubalRank_le_min _).trans (Nat.min_le_right _ _)

/-! ### 3. Equation `(13)` / tensor Eckart–Young–Mirsky theorem -/

/-- **Tensor Eckart–Young–Mirsky inequality (Equation `(13)`, )**: for any ordered
full T-SVD `Matrix.IsOrderedFullTSVD X U S V`, `truncTSVD U S V R hR₁ hR₂` achieves squared
Frobenius error at most `‖X - Y‖_F^2` for any tensor `Y` with `Matrix.tubalRank Y ≤ R`. -/
theorem tFrobNormSq_sub_truncTSVD_le {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hSVD : Matrix.IsOrderedFullTSVD X U S V)
    (R : ℕ) (hR₁ : R ≤ n₁) (hR₂ : R ≤ n₂)
    {Y : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ} (hY : Matrix.tubalRank Y ≤ R) :
    Matrix.tFrobNormSq (X - truncTSVD U S V R hR₁ hR₂) ≤ Matrix.tFrobNormSq (X - Y) := by
  rw [truncTSVD_eq_tMul_tTruncateFDiag hSVD.1.2.1 R hR₁ hR₂]
  exact Matrix.tEckartYoung_le hSVD R hY

/-- **Exact Frobenius tail error** of `truncTSVD U S V R hR₁ hR₂` in an ordered full T-SVD. -/
theorem tFrobNormSq_sub_truncTSVD_eq {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hSVD : Matrix.IsOrderedFullTSVD X U S V)
    (R : ℕ) (hR₁ : R ≤ n₁) (hR₂ : R ≤ n₂) :
    Matrix.tFrobNormSq (X - truncTSVD U S V R hR₁ hR₂) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min n₁ n₂) ↦ R ≤ (j : ℕ)),
        ∑ k : Fin n₃,
          (S k (Fin.castLE (Nat.min_le_left n₁ n₂) j)
            (Fin.castLE (Nat.min_le_right n₁ n₂) j)) ^ 2 := by
  rw [truncTSVD_eq_tMul_tTruncateFDiag hSVD.1.2.1 R hR₁ hR₂]
  exact Matrix.tEckartYoung_eq hSVD R

/-- Exact Frobenius tail formula for `truncTSVDCompl U S V R hR₁ hR₂`. -/
theorem tFrobNormSq_truncTSVDCompl_eq {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hSVD : Matrix.IsOrderedFullTSVD X U S V)
    (R : ℕ) (hR₁ : R ≤ n₁) (hR₂ : R ≤ n₂) :
    Matrix.tFrobNormSq (truncTSVDCompl U S V R hR₁ hR₂) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin (min n₁ n₂) ↦ R ≤ (j : ℕ)),
        ∑ k : Fin n₃,
          (S k (Fin.castLE (Nat.min_le_left n₁ n₂) j)
            (Fin.castLE (Nat.min_le_right n₁ n₂) j)) ^ 2 := by
  rw [← sub_truncTSVD_eq_truncTSVDCompl hSVD.1 R hR₁ hR₂]
  exact tFrobNormSq_sub_truncTSVD_eq hSVD R hR₁ hR₂

/-- **Variational `IsLeast` formulation of tensor Eckart–Young–Mirsky (Equation `(13)`,
)**: `‖X - truncTSVD U S V R hR₁ hR₂‖_F^2` is the attained global minimum of
`‖X - Y‖_F^2` over all tensors `Y` with `Matrix.tubalRank Y ≤ R`. -/
theorem isLeast_tFrobNormSq_truncTSVD {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    {X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ}
    {S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ}
    {V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ}
    (hSVD : Matrix.IsOrderedFullTSVD X U S V)
    (R : ℕ) (hR₁ : R ≤ n₁) (hR₂ : R ≤ n₂) :
    IsLeast
      ((fun Y : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ ↦ Matrix.tFrobNormSq (X - Y)) ''
        {Y | Matrix.tubalRank Y ≤ R})
      (Matrix.tFrobNormSq (X - truncTSVD U S V R hR₁ hR₂)) := by
  refine ⟨⟨truncTSVD U S V R hR₁ hR₂, ?_, rfl⟩, ?_⟩
  · rw [truncTSVD_eq_tMul_tTruncateFDiag hSVD.1.2.1 R hR₁ hR₂]
    exact Matrix.tubalRank_tMul_tTruncateFDiag_le U S V R
  · rintro _ ⟨Y, hY, rfl⟩
    exact tFrobNormSq_sub_truncTSVD_le hSVD R hR₁ hR₂ hY

/-- Existence of an ordered full T-SVD realizing the `tSigmaMax` spectral norm and `IsLeast`
rank-`R` truncated Frobenius optimum for any real tensor `X`. -/
theorem exists_orderedFullTSVD_truncTSVD_isLeast {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (R : ℕ) (hR₁ : R ≤ n₁) (hR₂ : R ≤ n₂) :
    ∃ (U : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℝ)
      (S : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
      (V : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℝ),
      Matrix.IsOrderedFullTSVD X U S V ∧
        tSpectralNorm X = tSigmaMax S ∧
        IsLeast
          ((fun Y : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ ↦ Matrix.tFrobNormSq (X - Y)) ''
            {Y | Matrix.tubalRank Y ≤ R})
          (Matrix.tFrobNormSq (X - truncTSVD U S V R hR₁ hR₂)) := by
  obtain ⟨U, S, V, hSVD⟩ := Matrix.exists_orderedFullTSVD X
  exact ⟨U, S, V, hSVD, tSpectralNorm_eq_tSigmaMax_of_isFullTSVD hSVD.1,
    isLeast_tFrobNormSq_truncTSVD hSVD R hR₁ hR₂⟩

/-! ### 4. Algorithm 2: Fast Half-Spectrum Thin & Full T-QR -/

private lemma two_mul_neg_val_le {p : ℕ} [NeZero p] {ξ : Fin p} (hξ : p < 2 * ξ.1) :
    2 * (-ξ).1 ≤ p := by
  have hne : ξ ≠ 0 := by
    intro h0; subst h0; simp at hξ
  have hval : (-ξ).1 = p - ξ.1 := by
    rw [Fin.val_neg]; simp [hne]
  omega

private lemma map_star_conjTranspose_matrix {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    (A.map star)ᴴ = Aᴴ.map star := by
  ext i j; simp

private lemma map_star_mul_matrix {m n q : ℕ} (A : Matrix (Fin m) (Fin n) ℂ)
    (B : Matrix (Fin n) (Fin q) ℂ) :
    (A * B).map star = A.map star * B.map star :=
  Matrix.map_mul (f := starRingEnd ℂ)

private lemma map_star_isUpperTrapezoidal {m n : ℕ} {R : Matrix (Fin m) (Fin n) ℂ}
    (hR : R.IsUpperTrapezoidal) : (R.map star).IsUpperTrapezoidal := by
  rw [Matrix.isUpperTrapezoidal_iff] at hR ⊢
  intro i j hij
  simp [hR i j hij]

private lemma map_star_mem_unitaryGroup {n : ℕ} {U : Matrix (Fin n) (Fin n) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    U.map star ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff'] at hU ⊢
  rw [Matrix.star_eq_conjTranspose, map_star_conjTranspose_matrix, ← map_star_mul_matrix,
    ← Matrix.star_eq_conjTranspose, hU]
  ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]

/-- **Algorithm 2 (, thin T-QR)**: lifting half-spectrum thin-QR factors
`Qξ, Rξ` (on `2 * ξ.1 ≤ n₃`, real on `-ξ = ξ`) via `Matrix.tIfftReal ∘ Matrix.tConjSymmLift`
produces `(Q, R)` satisfying `Matrix.IsThinTQR X Q R`. -/
theorem fastThinTQR_eq_isThinTQR {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (Qξ : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℂ)
    (Rξ : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℂ)
    (hQ_orth : ∀ ξ : Fin n₃, 2 * ξ.1 ≤ n₃ → (Qξ ξ)ᴴ * Qξ ξ = 1)
    (hR_tri : ∀ ξ : Fin n₃, 2 * ξ.1 ≤ n₃ → (Rξ ξ).IsUpperTrapezoidal)
    (hQR_eq : ∀ ξ : Fin n₃, 2 * ξ.1 ≤ n₃ → Qξ ξ * Rξ ξ = Matrix.tFftReal X ξ)
    (hQ_self : ∀ ξ : Fin n₃, -ξ = ξ → (Qξ ξ).map star = Qξ ξ)
    (hR_self : ∀ ξ : Fin n₃, -ξ = ξ → (Rξ ξ).map star = Rξ ξ) :
    Matrix.IsThinTQR X
      (Matrix.tIfftReal (Matrix.tConjSymmLift Qξ))
      (Matrix.tIfftReal (Matrix.tConjSymmLift Rξ)) := by
  set Q := Matrix.tIfftReal (Matrix.tConjSymmLift Qξ)
  set R := Matrix.tIfftReal (Matrix.tConjSymmLift Rξ)
  have hQ_fft : Matrix.tFftReal Q = Matrix.tConjSymmLift Qξ :=
    Matrix.tFftReal_tIfftReal_of_isConjSymmFreq (Matrix.isConjSymmFreq_tConjSymmLift hQ_self)
  have hR_fft : Matrix.tFftReal R = Matrix.tConjSymmLift Rξ :=
    Matrix.tFftReal_tIfftReal_of_isConjSymmFreq (Matrix.isConjSymmFreq_tConjSymmLift hR_self)
  refine (Matrix.isThinTQR_iff).mpr ⟨?_, ?_, ?_⟩
  · rw [Matrix.isTOrthonormalCols_iff_tFftReal, hQ_fft]
    intro ξ
    by_cases hξ : 2 * ξ.1 ≤ n₃
    · rw [Matrix.tConjSymmLift_apply_of_two_mul_le Qξ hξ]
      exact hQ_orth ξ hξ
    · have hgt : n₃ < 2 * ξ.1 := not_le.mp hξ
      have hneg_le : 2 * (-ξ).1 ≤ n₃ := two_mul_neg_val_le hgt
      rw [Matrix.tConjSymmLift_apply_of_lt_two_mul Qξ hgt, map_star_conjTranspose_matrix,
        ← map_star_mul_matrix, hQ_orth (-ξ) hneg_le]
      ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  · rw [Matrix.isFUpperTrapezoidal_iff_tFftReal, hR_fft]
    intro ξ
    by_cases hξ : 2 * ξ.1 ≤ n₃
    · rw [Matrix.tConjSymmLift_apply_of_two_mul_le Rξ hξ]
      exact hR_tri ξ hξ
    · have hgt : n₃ < 2 * ξ.1 := not_le.mp hξ
      rw [Matrix.tConjSymmLift_apply_of_lt_two_mul Rξ hgt]
      exact map_star_isUpperTrapezoidal (hR_tri (-ξ) (two_mul_neg_val_le hgt))
  · refine Matrix.tFftReal_injective (funext fun ξ ↦ ?_)
    rw [Matrix.tFftReal_tMul, hQ_fft, hR_fft]
    by_cases hξ : 2 * ξ.1 ≤ n₃
    · rw [Matrix.tConjSymmLift_apply_of_two_mul_le Qξ hξ,
        Matrix.tConjSymmLift_apply_of_two_mul_le Rξ hξ, hQR_eq ξ hξ]
    · have hgt : n₃ < 2 * ξ.1 := not_le.mp hξ
      have hneg_le : 2 * (-ξ).1 ≤ n₃ := two_mul_neg_val_le hgt
      rw [Matrix.tConjSymmLift_apply_of_lt_two_mul Qξ hgt,
        Matrix.tConjSymmLift_apply_of_lt_two_mul Rξ hgt,
        ← map_star_mul_matrix, hQR_eq (-ξ) hneg_le, Matrix.isConjSymmFreq_tFftReal X ξ]
      ext i j; simp

/-- **Algorithm 2 (, full T-QR)**: lifting half-spectrum unitary-QR factors
`Qξ, Rξ` via `Matrix.tIfftReal ∘ Matrix.tConjSymmLift` produces `(Q, R)` satisfying
`Matrix.IsTQR X Q R`. -/
theorem fastTQR_eq_isTQR {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ)
    (Qξ : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℂ)
    (Rξ : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℂ)
    (hQ_unit : ∀ ξ : Fin n₃, 2 * ξ.1 ≤ n₃ → Qξ ξ ∈ Matrix.unitaryGroup (Fin n₁) ℂ)
    (hR_tri : ∀ ξ : Fin n₃, 2 * ξ.1 ≤ n₃ → (Rξ ξ).IsUpperTrapezoidal)
    (hQR_eq : ∀ ξ : Fin n₃, 2 * ξ.1 ≤ n₃ → Qξ ξ * Rξ ξ = Matrix.tFftReal X ξ)
    (hQ_self : ∀ ξ : Fin n₃, -ξ = ξ → (Qξ ξ).map star = Qξ ξ)
    (hR_self : ∀ ξ : Fin n₃, -ξ = ξ → (Rξ ξ).map star = Rξ ξ) :
    Matrix.IsTQR X
      (Matrix.tIfftReal (Matrix.tConjSymmLift Qξ))
      (Matrix.tIfftReal (Matrix.tConjSymmLift Rξ)) := by
  set Q := Matrix.tIfftReal (Matrix.tConjSymmLift Qξ)
  set R := Matrix.tIfftReal (Matrix.tConjSymmLift Rξ)
  have hQ_fft : Matrix.tFftReal Q = Matrix.tConjSymmLift Qξ :=
    Matrix.tFftReal_tIfftReal_of_isConjSymmFreq (Matrix.isConjSymmFreq_tConjSymmLift hQ_self)
  have hR_fft : Matrix.tFftReal R = Matrix.tConjSymmLift Rξ :=
    Matrix.tFftReal_tIfftReal_of_isConjSymmFreq (Matrix.isConjSymmFreq_tConjSymmLift hR_self)
  refine (Matrix.isTQR_iff).mpr ⟨?_, ?_, ?_⟩
  · rw [Matrix.isTOrthogonal_iff_tFftReal_mem_unitaryGroup, hQ_fft]
    intro ξ
    by_cases hξ : 2 * ξ.1 ≤ n₃
    · rw [Matrix.tConjSymmLift_apply_of_two_mul_le Qξ hξ]
      exact hQ_unit ξ hξ
    · have hgt : n₃ < 2 * ξ.1 := not_le.mp hξ
      rw [Matrix.tConjSymmLift_apply_of_lt_two_mul Qξ hgt]
      exact map_star_mem_unitaryGroup (hQ_unit (-ξ) (two_mul_neg_val_le hgt))
  · rw [Matrix.isFUpperTrapezoidal_iff_tFftReal, hR_fft]
    intro ξ
    by_cases hξ : 2 * ξ.1 ≤ n₃
    · rw [Matrix.tConjSymmLift_apply_of_two_mul_le Rξ hξ]
      exact hR_tri ξ hξ
    · have hgt : n₃ < 2 * ξ.1 := not_le.mp hξ
      rw [Matrix.tConjSymmLift_apply_of_lt_two_mul Rξ hgt]
      exact map_star_isUpperTrapezoidal (hR_tri (-ξ) (two_mul_neg_val_le hgt))
  · refine Matrix.tFftReal_injective (funext fun ξ ↦ ?_)
    rw [Matrix.tFftReal_tMul, hQ_fft, hR_fft]
    by_cases hξ : 2 * ξ.1 ≤ n₃
    · rw [Matrix.tConjSymmLift_apply_of_two_mul_le Qξ hξ,
        Matrix.tConjSymmLift_apply_of_two_mul_le Rξ hξ, hQR_eq ξ hξ]
    · have hgt : n₃ < 2 * ξ.1 := not_le.mp hξ
      have hneg_le : 2 * (-ξ).1 ≤ n₃ := two_mul_neg_val_le hgt
      rw [Matrix.tConjSymmLift_apply_of_lt_two_mul Qξ hgt,
        Matrix.tConjSymmLift_apply_of_lt_two_mul Rξ hgt,
        ← map_star_mul_matrix, hQR_eq (-ξ) hneg_le, Matrix.isConjSymmFreq_tFftReal X ξ]
      ext i j; simp

/-- Bridge from `Matrix.exists_thinTQR` to Algorithm 2: whenever `n₂ ≤ n₁`,
there exist half-spectrum factors `(Qξ, Rξ)` satisfying the preconditions of
`fastThinTQR_eq_isThinTQR`, whose lift via `Matrix.tIfftReal ∘ Matrix.tConjSymmLift` yields a thin
T-QR decomposition of `X` with nonnegative (and at full column rank, positive) Fourier diagonals. -/
theorem exists_fastThinTQR {n₁ n₂ n₃ : ℕ} [NeZero n₃] (h : n₂ ≤ n₁)
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    ∃ (Qξ : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℂ)
      (Rξ : Fin n₃ → Matrix (Fin n₂) (Fin n₂) ℂ),
      (∀ ξ : Fin n₃, (Qξ ξ)ᴴ * Qξ ξ = 1) ∧
      (∀ ξ : Fin n₃, (Rξ ξ).IsUpperTrapezoidal) ∧
      (∀ ξ : Fin n₃, Qξ ξ * Rξ ξ = Matrix.tFftReal X ξ) ∧
      (∀ ξ : Fin n₃, -ξ = ξ → (Qξ ξ).map star = Qξ ξ ∧ (Rξ ξ).map star = Rξ ξ) ∧
      Matrix.IsThinTQR X
        (Matrix.tIfftReal (Matrix.tConjSymmLift Qξ))
        (Matrix.tIfftReal (Matrix.tConjSymmLift Rξ)) ∧
      (∀ (ξ : Fin n₃) (j : Fin n₂), 0 ≤ (Rξ ξ j j).re ∧ (Rξ ξ j j).im = 0) ∧
      ((∀ ξ : Fin n₃, (Matrix.tFftReal X ξ).rank = n₂) →
        ∀ (ξ : Fin n₃) (j : Fin n₂), 0 < (Rξ ξ j j).re) := by
  obtain ⟨Q₁, R₁, hThin, hnn, hpos⟩ := Matrix.exists_thinTQR h X
  have hQ_orth : ∀ ξ : Fin n₃, (Matrix.tFftReal Q₁ ξ)ᴴ * Matrix.tFftReal Q₁ ξ = 1 :=
    Matrix.isTOrthonormalCols_iff_tFftReal.mp hThin.1
  have hR_tri : ∀ ξ : Fin n₃, (Matrix.tFftReal R₁ ξ).IsUpperTrapezoidal :=
    Matrix.isFUpperTrapezoidal_iff_tFftReal.mp hThin.2.1
  have hQR_eq : ∀ ξ : Fin n₃, Matrix.tFftReal Q₁ ξ * Matrix.tFftReal R₁ ξ = Matrix.tFftReal X ξ :=
    fun ξ ↦ by rw [← Matrix.tFftReal_tMul, ← hThin.2.2]
  have hself : ∀ ξ : Fin n₃, -ξ = ξ →
      (Matrix.tFftReal Q₁ ξ).map star = Matrix.tFftReal Q₁ ξ ∧
        (Matrix.tFftReal R₁ ξ).map star = Matrix.tFftReal R₁ ξ := fun ξ hξ ↦
    ⟨(Matrix.isConjSymmFreq_tFftReal Q₁).map_star_of_neg_eq hξ,
      (Matrix.isConjSymmFreq_tFftReal R₁).map_star_of_neg_eq hξ⟩
  refine ⟨Matrix.tFftReal Q₁, Matrix.tFftReal R₁, hQ_orth, hR_tri, hQR_eq, hself, ?_, hnn, hpos⟩
  exact fastThinTQR_eq_isThinTQR X (Matrix.tFftReal Q₁) (Matrix.tFftReal R₁)
    (fun ξ _ ↦ hQ_orth ξ) (fun ξ _ ↦ hR_tri ξ) (fun ξ _ ↦ hQR_eq ξ)
    (fun ξ hξ ↦ (hself ξ hξ).1) (fun ξ hξ ↦ (hself ξ hξ).2)

/-- Bridge from `Matrix.exists_tQR` to Algorithm 2 (, full T-QR): every real
tensor `X` admits half-spectrum factors `(Qξ, Rξ)` whose lift via
`Matrix.tIfftReal ∘ Matrix.tConjSymmLift` satisfies `Matrix.IsTQR X`. -/
theorem exists_fastTQR {n₁ n₂ n₃ : ℕ} [NeZero n₃]
    (X : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℝ) :
    ∃ (Qξ : Fin n₃ → Matrix (Fin n₁) (Fin n₁) ℂ)
      (Rξ : Fin n₃ → Matrix (Fin n₁) (Fin n₂) ℂ),
      (∀ ξ : Fin n₃, Qξ ξ ∈ Matrix.unitaryGroup (Fin n₁) ℂ) ∧
      (∀ ξ : Fin n₃, (Rξ ξ).IsUpperTrapezoidal) ∧
      (∀ ξ : Fin n₃, Qξ ξ * Rξ ξ = Matrix.tFftReal X ξ) ∧
      (∀ ξ : Fin n₃, -ξ = ξ → (Qξ ξ).map star = Qξ ξ ∧ (Rξ ξ).map star = Rξ ξ) ∧
      Matrix.IsTQR X
        (Matrix.tIfftReal (Matrix.tConjSymmLift Qξ))
        (Matrix.tIfftReal (Matrix.tConjSymmLift Rξ)) := by
  obtain ⟨Q, R, hQR, _⟩ := Matrix.exists_tQR X
  have hQ_unit : ∀ ξ : Fin n₃, Matrix.tFftReal Q ξ ∈ Matrix.unitaryGroup (Fin n₁) ℂ :=
    Matrix.isTOrthogonal_iff_tFftReal_mem_unitaryGroup.mp hQR.1
  have hR_tri : ∀ ξ : Fin n₃, (Matrix.tFftReal R ξ).IsUpperTrapezoidal :=
    Matrix.isFUpperTrapezoidal_iff_tFftReal.mp hQR.2.1
  have hQR_eq : ∀ ξ : Fin n₃, Matrix.tFftReal Q ξ * Matrix.tFftReal R ξ = Matrix.tFftReal X ξ :=
    fun ξ ↦ by rw [← Matrix.tFftReal_tMul, ← hQR.2.2]
  have hself : ∀ ξ : Fin n₃, -ξ = ξ →
      (Matrix.tFftReal Q ξ).map star = Matrix.tFftReal Q ξ ∧
        (Matrix.tFftReal R ξ).map star = Matrix.tFftReal R ξ := fun ξ hξ ↦
    ⟨(Matrix.isConjSymmFreq_tFftReal Q).map_star_of_neg_eq hξ,
      (Matrix.isConjSymmFreq_tFftReal R).map_star_of_neg_eq hξ⟩
  refine ⟨Matrix.tFftReal Q, Matrix.tFftReal R, hQ_unit, hR_tri, hQR_eq, hself, ?_⟩
  exact fastTQR_eq_isTQR X (Matrix.tFftReal Q) (Matrix.tFftReal R)
    (fun ξ _ ↦ hQ_unit ξ) (fun ξ _ ↦ hR_tri ξ) (fun ξ _ ↦ hQR_eq ξ)
    (fun ξ hξ ↦ (hself ξ hξ).1) (fun ξ hξ ↦ (hself ξ hξ).2)

end Papers.arxiv_2504_04989
