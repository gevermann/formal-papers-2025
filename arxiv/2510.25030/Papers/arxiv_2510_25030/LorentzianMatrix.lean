module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daoji Huang, June Huh, Daniel Soskin,
   Botong Wang, "Bounded ratios for Lorentzian matrices", arXiv:2510.25030,
   https://arxiv.org/abs/2510.25030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25030.Defs
import Mathlib.Analysis.SpecificLimits.Basic
import TauCeti.LinearAlgebra.Matrix.Signature

/-! # Structural Properties of Lorentzian Matrices

This module develops the core spectral, algebraic, and topological properties of Lorentzian
matrices (`IsLorentzian` / `𝕃_n`) and positive Lorentzian matrices (`IsPosLorentzian` / `𝕃_n^+`)
used throughout *Bounded ratios for Lorentzian matrices* (`arXiv:2510.25030v3`,
`BoundedRatios_revision.tex`):

- **Hyperplane nonpositivity characterization** (`isLorentzian_iff_exists_linearMap_nonpos`): a
  symmetric entrywise-nonnegative matrix `M` is Lorentzian if and only if its quadratic form
  `x ↦ xᵀ M x` is nonpositive on the kernel of some linear functional `f : (Fin n → ℝ) →ₗ[ℝ] ℝ`;
- **Invariance operations**: preservation of `IsLorentzian` under matrix congruence
  (`IsLorentzian.congr`, `IsLorentzian.congr_of_isUnit`), positive diagonal scaling
  (`IsLorentzian.diagScaling`), addition of negative semidefinite symmetric matrices
  (`IsLorentzian.add_of_negSemidef`), decreasing or zeroing diagonal entries
  (`IsLorentzian.sub_diagonal_nonneg`, `IsLorentzian.zeroDiagOn`, `IsLorentzian.zeroDiag`), and
  principal submatrices (`IsLorentzian.submatrix`);
- **Low-dimensional criteria**: `2 × 2`, `3 × 3`, and `4 × 4` determinant bounds and exact
  algebraic characterizations (`isLorentzian_two_iff`, `isLorentzian_three_of_det_nonneg`,
  `normPosLorentzian_three_iff`, `IsLorentzian.four_by_four_det_nonpos`);
- **Density of positive Lorentzian matrices** (`IsLorentzian.exists_posLorentzian_tendsto`):
  every Lorentzian matrix is an entrywise limit of positive Lorentzian matrices via rank-1
  congruence perturbations `(1 + (k + 1)⁻¹ J) M (1 + (k + 1)⁻¹ J)`.

All results are proved under standard Lean axioms.

## Main declarations

- `isLorentzian_iff_exists_linearMap_nonpos`, `isLorentzian_iff_hasLorentzianSignature`
- `IsLorentzian.congr`, `IsLorentzian.congr_of_isUnit`, `IsLorentzian.diagScaling`,
  `IsLorentzian.add_of_negSemidef`, `IsLorentzian.sub_diagonal_nonneg`, `IsLorentzian.zeroDiagOn`,
  `IsLorentzian.zeroDiag`, `IsLorentzian.submatrix`, `IsPosLorentzian.submatrix`
- `isLorentzian_two_iff`, `IsLorentzian.principal_two_by_two_nonpos`,
  `isLorentzian_three_of_det_nonneg`, `isLorentzian_three_iff`, `normPosLorentzian_three_iff`,
  `IsLorentzian.four_by_four_det_nonpos`
- `IsLorentzian.exists_posLorentzian_tendsto`, `lorentzianSet_subset_closure_posLorentzianSet`

## Source correspondence

- Section 1 (`arXiv:2510.25030v3`, `BoundedRatios_revision.tex`): Signature and hyperplane
  nonpositivity characterization of `𝕃_n`, congruence and scaling invariance, principal
  submatrices, low-dimensional minor conditions, and density of `𝕃_n^+` in `𝕃_n`.
- Section 2 (`arXiv:2510.25030v3`, `BoundedRatios_revision.tex`): Zeroing diagonal entries,
  addition of negative semidefinite matrices, and `4 × 4` determinant nonpositivity.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_25030

open Matrix Finset Filter

/-! ### Spectral Expansion and Hyperplane Nonpositivity Characterization -/

lemma IsHermitian.dotProduct_eigenvectorBasis_self {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (i : Fin n) :
    dotProduct ⇑(hM.eigenvectorBasis i) ⇑(hM.eigenvectorBasis i) = 1 := by
  have h : inner ℝ (hM.eigenvectorBasis i) (hM.eigenvectorBasis i) = 1 := by
    rw [real_inner_self_eq_norm_sq, hM.eigenvectorBasis.orthonormal.1 i, one_pow]
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
  exact h

lemma IsHermitian.dotProduct_eigenvectorBasis_of_ne {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) {i j : Fin n} (hij : i ≠ j) :
    dotProduct ⇑(hM.eigenvectorBasis i) ⇑(hM.eigenvectorBasis j) = 0 := by
  have h := hM.eigenvectorBasis.orthonormal.2 hij
  dsimp only at h
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] at h
  exact h

/-- Spectral expansion of the quadratic form `x ↦ xᵀ M x` in the orthonormal eigenbasis of a
real symmetric matrix `M`. -/
lemma IsHermitian.dotProduct_mulVec_eq_sum_eigenvalues {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) (x : Fin n → ℝ) :
    dotProduct x (M *ᵥ x) =
      ∑ i : Fin n, hM.eigenvalues i * (dotProduct ⇑(hM.eigenvectorBasis i) x) ^ 2 := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hspec : M = U * diagonal hM.eigenvalues * Uᵀ := by
    have hs := hM.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    simp only [Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial,
      RCLike.ofReal_real_eq_id] at hs
    exact hs
  have hcoord : ∀ i : Fin n, (Uᵀ *ᵥ x) i = dotProduct ⇑(hM.eigenvectorBasis i) x := fun i ↦ by
    simp [U, mulVec, dotProduct]
  calc
    dotProduct x (M *ᵥ x)
      = dotProduct x ((U * diagonal hM.eigenvalues * Uᵀ) *ᵥ x) := by congr 2
    _ = dotProduct (Uᵀ *ᵥ x) (diagonal hM.eigenvalues *ᵥ (Uᵀ *ᵥ x)) := by
        rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
    _ = ∑ i : Fin n, hM.eigenvalues i * (dotProduct ⇑(hM.eigenvectorBasis i) x) ^ 2 := by
        simp only [dotProduct, mulVec_diagonal, hcoord]
        exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- A real symmetric entrywise-nonnegative matrix is Lorentzian if and only if its quadratic form
is nonpositive on the kernel of at least one linear functional `f : (Fin n → ℝ) →ₗ[ℝ] ℝ`. -/
theorem isLorentzian_iff_exists_linearMap_nonpos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hSymm : M.IsSymm) (hNonneg : ∀ i j, 0 ≤ M i j) :
    IsLorentzian M ↔
      ∃ f : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ x : Fin n → ℝ, f x = 0 → dotProduct x (M *ᵥ x) ≤ 0 := by
  have hM : M.IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
    exact hSymm
  constructor
  · intro hLor
    have hcard : (Finset.univ.filter fun i : Fin n ↦ 0 < hM.eigenvalues i).card ≤ 1 := by
      convert hLor.card_pos_eigenvalues_le_one
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · refine ⟨0, fun x _ ↦ ?_⟩
      rw [IsHermitian.dotProduct_mulVec_eq_sum_eigenvalues hM]
      refine Finset.sum_nonpos fun i _ ↦ ?_
      have hi : ¬ 0 < hM.eigenvalues i := fun hpos ↦ by
        have hmem : i ∈ Finset.univ.filter fun j : Fin n ↦ 0 < hM.eigenvalues j :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hpos⟩
        rw [Finset.card_eq_zero.mp h0] at hmem
        exact Finset.notMem_empty i hmem
      exact mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hi) (sq_nonneg _)
    · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1
      let v₀ : Fin n → ℝ := ⇑(hM.eigenvectorBasis i₀)
      let f : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
        { toFun := fun x ↦ dotProduct v₀ x
          map_add' := dotProduct_add v₀
          map_smul' := fun c x ↦ by simp [dotProduct_smul] }
      refine ⟨f, fun x hfx ↦ ?_⟩
      rw [IsHermitian.dotProduct_mulVec_eq_sum_eigenvalues hM]
      refine Finset.sum_nonpos fun i _ ↦ ?_
      by_cases hi : i = i₀
      · subst hi
        have hzero : dotProduct v₀ x = 0 := hfx
        simp [v₀, hzero]
      · have hle : hM.eigenvalues i ≤ 0 := by
          by_contra hgt
          push Not at hgt
          have hmem : i ∈ Finset.univ.filter fun j : Fin n ↦ 0 < hM.eigenvalues j :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgt⟩
          rw [hi₀, Finset.mem_singleton] at hmem
          exact hi hmem
        exact mul_nonpos_of_nonpos_of_nonneg hle (sq_nonneg _)
  · rintro ⟨f, hf⟩
    refine ⟨hM, hNonneg, ?_⟩
    by_contra hgt
    push Not at hgt
    obtain ⟨i₁, hi₁, i₂, hi₂, hne⟩ := Finset.one_lt_card.mp hgt
    have hlam₁ : 0 < hM.eigenvalues i₁ := (Finset.mem_filter.mp hi₁).2
    have hlam₂ : 0 < hM.eigenvalues i₂ := (Finset.mem_filter.mp hi₂).2
    let v₁ : Fin n → ℝ := ⇑(hM.eigenvectorBasis i₁)
    let v₂ : Fin n → ℝ := ⇑(hM.eigenvectorBasis i₂)
    have hv₁_quad : dotProduct v₁ (M *ᵥ v₁) = hM.eigenvalues i₁ := by
      simp [v₁, hM.mulVec_eigenvectorBasis, dotProduct_smul,
        IsHermitian.dotProduct_eigenvectorBasis_self hM]
    have hv₂_quad : dotProduct v₂ (M *ᵥ v₂) = hM.eigenvalues i₂ := by
      simp [v₂, hM.mulVec_eigenvectorBasis, dotProduct_smul,
        IsHermitian.dotProduct_eigenvectorBasis_self hM]
    have hv₁₂_quad : dotProduct v₁ (M *ᵥ v₂) = 0 := by
      simp [v₁, v₂, hM.mulVec_eigenvectorBasis, dotProduct_smul,
        IsHermitian.dotProduct_eigenvectorBasis_of_ne hM hne]
    have hv₂₁_quad : dotProduct v₂ (M *ᵥ v₁) = 0 := by
      simp [v₁, v₂, hM.mulVec_eigenvectorBasis, dotProduct_smul,
        IsHermitian.dotProduct_eigenvectorBasis_of_ne hM hne.symm]
    by_cases hfv₁ : f v₁ = 0
    · linarith [hf v₁ hfv₁]
    · let c₁ : ℝ := f v₂
      let c₂ : ℝ := -f v₁
      let x : Fin n → ℝ := c₁ • v₁ + c₂ • v₂
      have hfx : f x = 0 := by
        simp only [x, c₁, c₂, map_add, map_smul, smul_eq_mul]
        ring
      have hquad : dotProduct x (M *ᵥ x) =
          hM.eigenvalues i₁ * c₁ ^ 2 + hM.eigenvalues i₂ * c₂ ^ 2 := by
        have hmul : M *ᵥ x = c₁ • (M *ᵥ v₁) + c₂ • (M *ᵥ v₂) := by
          simp [x, mulVec_add, mulVec_smul]
        rw [hmul]
        simp only [x, add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, hv₁_quad, hv₂_quad, hv₁₂_quad, hv₂₁_quad]
        ring
      have hc₂_sq : 0 < c₂ ^ 2 := sq_pos_of_ne_zero (neg_ne_zero.mpr hfv₁)
      have hc₁_sq : 0 ≤ c₁ ^ 2 := sq_nonneg c₁
      have hpos : 0 < dotProduct x (M *ᵥ x) := by
        rw [hquad]
        nlinarith
      linarith [hf x hfx]

/-- Equivalence with `Matrix.HasLorentzianSignature` from `PaperLib`: a real matrix is
Lorentzian if and only if it is symmetric, entrywise nonnegative, and its quadratic form has
positive inertia at most `1`. -/
theorem isLorentzian_iff_hasLorentzianSignature {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} :
    IsLorentzian M ↔ M.IsSymm ∧ (∀ i j, 0 ≤ M i j) ∧ M.HasLorentzianSignature := by
  constructor
  · intro hM
    refine ⟨hM.isSymm, hM.nonneg, ?_⟩
    obtain ⟨f, hf⟩ := (isLorentzian_iff_exists_linearMap_nonpos hM.isSymm hM.nonneg).mp hM
    rw [Matrix.hasLorentzianSignature_iff, ← QuadraticForm.hasLorentzianBound_iff,
      QuadraticForm.hasLorentzianBound_iff_exists_ker]
    exact ⟨f, fun x hx ↦ by simpa [Matrix.toQuadraticForm'_apply] using hf x hx⟩
  · rintro ⟨hSymm, hNonneg, hSig⟩
    rw [Matrix.hasLorentzianSignature_iff, ← QuadraticForm.hasLorentzianBound_iff,
      QuadraticForm.hasLorentzianBound_iff_exists_ker] at hSig
    obtain ⟨f, hf⟩ := hSig
    exact (isLorentzian_iff_exists_linearMap_nonpos hSymm hNonneg).mpr
      ⟨f, fun x hx ↦ by simpa [Matrix.toQuadraticForm'_apply] using hf x hx⟩

/-- The zero matrix is Lorentzian. -/
lemma IsLorentzian.zero (n : ℕ) : IsLorentzian (0 : Matrix (Fin n) (Fin n) ℝ) := by
  rw [isLorentzian_iff_exists_linearMap_nonpos Matrix.isSymm_zero (fun _ _ ↦ le_rfl)]
  exact ⟨0, fun _ _ ↦ by simp⟩

/-- Nonnegative scalar multiples of Lorentzian matrices are Lorentzian. -/
lemma IsLorentzian.smul_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsLorentzian M) {c : ℝ} (hc : 0 ≤ c) :
    IsLorentzian (c • M) := by
  rw [isLorentzian_iff_exists_linearMap_nonpos (hM.isSymm.smul c)
    (fun i j ↦ mul_nonneg hc (hM.nonneg i j))]
  obtain ⟨f, hf⟩ := (isLorentzian_iff_exists_linearMap_nonpos hM.isSymm hM.nonneg).mp hM
  refine ⟨f, fun x hfx ↦ ?_⟩
  rw [smul_mulVec, dotProduct_smul, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos hc (hf x hfx)

/-- Positive scalar multiples of positive Lorentzian matrices are positive Lorentzian. -/
lemma IsPosLorentzian.smul_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosLorentzian M) {c : ℝ} (hc : 0 < c) :
    IsPosLorentzian (c • M) :=
  ⟨hM.1.smul_nonneg (le_of_lt hc), fun i j ↦ mul_pos hc (hM.2 i j)⟩

/-! ### Congruence, Diagonal Operations, and Principal Submatrices -/

private lemma isSymm_congr {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ} (hC : C.IsSymm)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    (B * C * Bᵀ).IsSymm := by
  rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
    hC.eq, Matrix.mul_assoc]

/-- Congruence `B * C * Bᵀ` preserves `IsLorentzian` whenever `B * C * Bᵀ` is entrywise
nonnegative. -/
theorem IsLorentzian.congr {n : ℕ} {C B : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsLorentzian C) (hNonneg : ∀ i j, 0 ≤ (B * C * Bᵀ) i j) :
    IsLorentzian (B * C * Bᵀ) := by
  rw [isLorentzian_iff_exists_linearMap_nonpos (isSymm_congr hC.isSymm B) hNonneg]
  obtain ⟨f, hf⟩ := (isLorentzian_iff_exists_linearMap_nonpos hC.isSymm hC.nonneg).mp hC
  refine ⟨f.comp Bᵀ.mulVecLin, fun x hfx ↦ ?_⟩
  have h1 : dotProduct x ((B * C * Bᵀ) *ᵥ x) = dotProduct (Bᵀ *ᵥ x) (C *ᵥ (Bᵀ *ᵥ x)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  rw [h1]
  exact hf (Bᵀ *ᵥ x) hfx

/-- Invertible congruence `B * C * Bᵀ` preserves `IsLorentzian` whenever `B * C * Bᵀ` has
nonnegative entries. -/
theorem IsLorentzian.congr_of_isUnit {n : ℕ} {C B : Matrix (Fin n) (Fin n) ℝ}
    (hC : IsLorentzian C) (hB : IsUnit B.det) (hNonneg : ∀ i j, 0 ≤ (B * C * Bᵀ) i j) :
    IsLorentzian (B * C * Bᵀ) := by
  rw [isLorentzian_iff_exists_linearMap_nonpos (isSymm_congr hC.isSymm B) hNonneg]
  obtain ⟨f, hf⟩ := (isLorentzian_iff_exists_linearMap_nonpos hC.isSymm hC.nonneg).mp hC
  let : Invertible Bᵀ := Matrix.invertibleOfIsUnitDet Bᵀ (by rwa [Matrix.det_transpose])
  let e : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun x ↦ Bᵀ *ᵥ x
      map_add' := mulVec_add Bᵀ
      map_smul' := fun c x ↦ by simp [mulVec_smul]
      invFun := fun x ↦ ⅟Bᵀ *ᵥ x
      left_inv := fun x ↦ by dsimp only; rw [mulVec_mulVec, invOf_mul_self, one_mulVec]
      right_inv := fun x ↦ by dsimp only; rw [mulVec_mulVec, mul_invOf_self, one_mulVec] }
  refine ⟨f.comp e.toLinearMap, fun x hfx ↦ ?_⟩
  have h1 : dotProduct x ((B * C * Bᵀ) *ᵥ x) = dotProduct (Bᵀ *ᵥ x) (C *ᵥ (Bᵀ *ᵥ x)) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]
  rw [h1]
  exact hf (Bᵀ *ᵥ x) hfx

/-- Positive diagonal congruence `(c_i c_j M_{ij})` preserves `IsLorentzian`. -/
lemma IsLorentzian.diagScaling {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsLorentzian M) {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) :
    IsLorentzian (Matrix.diagonal c * M * Matrix.diagonal c) := by
  have heq : Matrix.diagonal c * M * Matrix.diagonal c =
      Matrix.diagonal c * M * (Matrix.diagonal c)ᵀ := by
    rw [Matrix.diagonal_transpose]
  rw [heq]
  refine hM.congr fun i j ↦ ?_
  rw [Matrix.diagonal_transpose]
  simp only [diagonal_mul, mul_diagonal]
  exact mul_nonneg (mul_nonneg (hc i) (hM.nonneg i j)) (hc j)

/-- Strictly positive diagonal congruence `(c_i c_j M_{ij})` preserves `IsPosLorentzian`. -/
lemma IsPosLorentzian.diagScaling {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosLorentzian M) {c : Fin n → ℝ} (hc : ∀ i, 0 < c i) :
    IsPosLorentzian (Matrix.diagonal c * M * Matrix.diagonal c) := by
  refine ⟨hM.1.diagScaling fun i ↦ le_of_lt (hc i), fun i j ↦ ?_⟩
  simp only [diagonal_mul, mul_diagonal]
  exact mul_pos (mul_pos (hc i) (hM.2 i j)) (hc j)

/-- Every positive Lorentzian matrix can be normalized to diagonal `1` via positive diagonal
scaling. -/
lemma IsPosLorentzian.normalize_mem_normPosLorentzianSet {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosLorentzian M) :
    let c : Fin n → ℝ := fun i ↦ (M i i)⁻¹.sqrt
    Matrix.diagonal c * M * Matrix.diagonal c ∈ normPosLorentzianSet n := by
  intro c
  have hc : ∀ i, 0 < c i := fun i ↦ Real.sqrt_pos.mpr (inv_pos.mpr (hM.2 i i))
  refine ⟨hM.diagScaling hc, fun i ↦ ?_⟩
  simp only [diagonal_mul, mul_diagonal, c]
  rw [mul_right_comm, ← sq, Real.sq_sqrt (inv_nonneg.mpr (le_of_lt (hM.2 i i))),
    inv_mul_cancel₀ (ne_of_gt (hM.2 i i))]

/-- Adding a negative semidefinite symmetric matrix `M₂` preserves `IsLorentzian` as long as
`M₁ + M₂` remains entrywise nonnegative. -/
theorem IsLorentzian.add_of_negSemidef {n : ℕ} {M₁ M₂ : Matrix (Fin n) (Fin n) ℝ}
    (hM₁ : IsLorentzian M₁) (hSymm₂ : M₂.IsSymm)
    (hNeg : ∀ x : Fin n → ℝ, dotProduct x (M₂ *ᵥ x) ≤ 0)
    (hNonneg : ∀ i j, 0 ≤ (M₁ + M₂) i j) :
    IsLorentzian (M₁ + M₂) := by
  rw [isLorentzian_iff_exists_linearMap_nonpos (hM₁.isSymm.add hSymm₂) hNonneg]
  obtain ⟨f, hf⟩ := (isLorentzian_iff_exists_linearMap_nonpos hM₁.isSymm hM₁.nonneg).mp hM₁
  refine ⟨f, fun x hfx ↦ ?_⟩
  rw [add_mulVec, dotProduct_add]
  linarith [hf x hfx, hNeg x]

/-- Decreasing diagonal entries while keeping the diagonal nonnegative preserves `IsLorentzian`. -/
theorem IsLorentzian.sub_diagonal_nonneg {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsLorentzian M) (d : Fin n → ℝ) (hd : ∀ i, 0 ≤ d i)
    (hdiag : ∀ i, 0 ≤ (M - Matrix.diagonal d) i i) :
    IsLorentzian (M - Matrix.diagonal d) := by
  rw [sub_eq_add_neg]
  refine hM.add_of_negSemidef (Matrix.isSymm_diagonal d).neg (fun x ↦ ?_) (fun i j ↦ ?_)
  · rw [neg_mulVec, dotProduct_neg, neg_nonpos]
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_nonneg fun i _ ↦ ?_
    have : x i * (d i * x i) = d i * x i ^ 2 := by ring
    rw [this]
    exact mul_nonneg (hd i) (sq_nonneg (x i))
  · by_cases hij : i = j
    · subst hij
      simpa [sub_eq_add_neg] using hdiag i
    · simp [hij, hM.nonneg i j]

/-- Setting a subset `S` of diagonal entries to `0` preserves `IsLorentzian`. -/
theorem IsLorentzian.zeroDiagOn {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsLorentzian M) (S : Finset (Fin n)) :
    IsLorentzian (Matrix.of fun i j ↦ if i = j ∧ i ∈ S then 0 else M i j) := by
  classical
  let d : Fin n → ℝ := fun i ↦ if i ∈ S then M i i else 0
  have heq : (Matrix.of fun i j ↦ if i = j ∧ i ∈ S then 0 else M i j) =
      M - Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst hij
      by_cases hiS : i ∈ S <;> simp [d, hiS]
    · simp [d, hij]
  rw [heq]
  refine hM.sub_diagonal_nonneg d (fun i ↦ ?_) (fun i ↦ ?_)
  · by_cases hiS : i ∈ S <;> simp [d, hiS, hM.nonneg i i]
  · by_cases hiS : i ∈ S <;> simp [d, hiS, hM.nonneg i i]

/-- Setting all diagonal entries to `0` preserves `IsLorentzian`. -/
theorem IsLorentzian.zeroDiag {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsLorentzian M) :
    IsLorentzian (Matrix.of fun i j ↦ if i = j then 0 else M i j) := by
  simpa using hM.zeroDiagOn Finset.univ

/-- Any principal submatrix `M.submatrix e e` of a Lorentzian matrix is Lorentzian. -/
theorem IsLorentzian.submatrix {n m : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsLorentzian M) (e : Fin m → Fin n) :
    IsLorentzian (M.submatrix e e) := by
  classical
  have hSymm : (M.submatrix e e).IsSymm := hM.isSymm.submatrix e
  have hNonneg : ∀ i j, 0 ≤ (M.submatrix e e) i j := fun i j ↦ hM.nonneg (e i) (e j)
  rw [isLorentzian_iff_exists_linearMap_nonpos hSymm hNonneg]
  obtain ⟨f, hf⟩ := (isLorentzian_iff_exists_linearMap_nonpos hM.isSymm hM.nonneg).mp hM
  let extLin : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun y i ↦ ∑ j : Fin m, if e j = i then y j else 0
      map_add' := fun y₁ y₂ ↦ by
        ext i
        simp [Finset.sum_add_distrib, ite_add_zero]
      map_smul' := fun c y ↦ by
        ext i
        simp [Finset.mul_sum, mul_ite] }
  refine ⟨f.comp extLin, fun y hfy ↦ ?_⟩
  have hquad : dotProduct y ((M.submatrix e e) *ᵥ y) =
      dotProduct (extLin y) (M *ᵥ extLin y) := by
    simp only [dotProduct, mulVec, submatrix_apply, extLin, LinearMap.coe_mk, AddHom.coe_mk]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j₁ _
    have hinner : ∑ i : Fin n, (if e j₁ = i then y j₁ else 0) *
        ∑ k : Fin n, M i k * ∑ j₂ : Fin m, (if e j₂ = k then y j₂ else 0) =
        y j₁ * ∑ k : Fin n, M (e j₁) k * ∑ j₂ : Fin m, (if e j₂ = k then y j₂ else 0) := by
      rw [Finset.sum_eq_single (e j₁)]
      · simp
      · intro i _ hi
        simp [hi.symm]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    conv_rhs => tactic => simp_rw [← Finset.mul_sum]
    rw [hinner]
    conv_rhs => tactic => simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j₂ _
    have hinner₂ : (∑ k : Fin n, M (e j₁) k * (if e j₂ = k then y j₂ else 0)) =
        M (e j₁) (e j₂) * y j₂ := by
      rw [Finset.sum_eq_single (e j₂)]
      · simp
      · intro k _ hk
        simp [hk.symm]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    conv_rhs => rw [← Finset.mul_sum, hinner₂]
  rw [hquad]
  exact hf (extLin y) hfy

/-- Any principal submatrix of a positive Lorentzian matrix is positive Lorentzian. -/
theorem IsPosLorentzian.submatrix {n m : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsPosLorentzian M) (e : Fin m → Fin n) :
    IsPosLorentzian (M.submatrix e e) :=
  ⟨hM.1.submatrix e, fun i j ↦ hM.2 (e i) (e j)⟩

/-! ### Low-Dimensional Characterizations (`2 × 2`, `3 × 3`, and `4 × 4`) -/

private lemma IsLorentzian.exists_pos_eigenvalue_of_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsLorentzian M) (hzero : M ≠ 0) :
    ∃ i₁ : Fin n, 0 < hM.isHermitian.eigenvalues i₁ := by
  have hHerm := hM.isHermitian
  have hex : ∃ i j : Fin n, M i j ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hzero (Matrix.ext hall)
  obtain ⟨i₀, j₀, hij₀⟩ := hex
  have hpos_ij : 0 < M i₀ j₀ := lt_of_le_of_ne (hM.nonneg i₀ j₀) (Ne.symm hij₀)
  have hpos_sum : 0 < dotProduct (fun _ : Fin n ↦ (1 : ℝ)) (M *ᵥ fun _ : Fin n ↦ (1 : ℝ)) := by
    simp only [dotProduct, mulVec, one_mul, mul_one]
    have hle_row : M i₀ j₀ ≤ ∑ j : Fin n, M i₀ j :=
      Finset.single_le_sum (fun j _ ↦ hM.nonneg i₀ j) (Finset.mem_univ j₀)
    have hle_all : (∑ j : Fin n, M i₀ j) ≤ ∑ i : Fin n, ∑ j : Fin n, M i j :=
      Finset.single_le_sum (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hM.nonneg i j)
        (Finset.mem_univ i₀)
    linarith
  rw [IsHermitian.dotProduct_mulVec_eq_sum_eigenvalues hHerm] at hpos_sum
  by_contra hall
  push Not at hall
  have hle : ∑ i : Fin n, hHerm.eigenvalues i *
      (dotProduct ⇑(hHerm.eigenvectorBasis i) fun _ : Fin n ↦ (1 : ℝ)) ^ 2 ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonpos_of_nonneg (hall i) (sq_nonneg _)
  linarith

private lemma IsLorentzian.eigenvalues_nonpos_of_ne {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsLorentzian M) {i₁ : Fin n} (hi₁ : 0 < hM.isHermitian.eigenvalues i₁)
    {i : Fin n} (hne : i ≠ i₁) :
    hM.isHermitian.eigenvalues i ≤ 0 := by
  by_contra hgt
  push Not at hgt
  have hcard := hM.card_pos_eigenvalues_le_one
  have hsub : ({i, i₁} : Finset (Fin n)) ⊆
      Finset.univ.filter fun j : Fin n ↦ 0 < hM.isHermitian.eigenvalues j := by
    intro j hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> simp [hgt, hi₁]
  have h2 := Finset.card_le_card hsub
  rw [Finset.card_pair hne] at h2
  omega

private lemma IsLorentzian.det_factor_of_ne_zero {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsLorentzian M) (hzero : M ≠ 0) :
    ∃ (lam p : ℝ), 0 < lam ∧ 0 ≤ p ∧ M.det = lam * (-1 : ℝ) ^ (n - 1) * p := by
  obtain ⟨i₁, hi₁⟩ := hM.exists_pos_eigenvalue_of_ne_zero hzero
  have hHerm := hM.isHermitian
  let p : ℝ := ∏ i ∈ Finset.univ.erase i₁, -hHerm.eigenvalues i
  have hp : 0 ≤ p :=
    Finset.prod_nonneg fun i hi ↦
      neg_nonneg.mpr (hM.eigenvalues_nonpos_of_ne hi₁ (Finset.ne_of_mem_erase hi))
  refine ⟨hHerm.eigenvalues i₁, p, hi₁, hp, ?_⟩
  rw [hHerm.det_eq_prod_eigenvalues]
  simp only [RCLike.ofReal_real_eq_id, id_eq]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁)]
  have herase_card : (Finset.univ.erase i₁).card = n - 1 := by simp [Finset.card_erase_of_mem]
  have hprod_neg : p = (-1 : ℝ) ^ (n - 1) * ∏ i ∈ Finset.univ.erase i₁, hHerm.eigenvalues i := by
    simp only [p, Finset.prod_neg, herase_card]
  have hinv : (-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  calc
    hHerm.eigenvalues i₁ * ∏ i ∈ Finset.univ.erase i₁, hHerm.eigenvalues i
      = hHerm.eigenvalues i₁ * (((-1 : ℝ) ^ (n - 1) * (-1 : ℝ) ^ (n - 1)) *
          ∏ i ∈ Finset.univ.erase i₁, hHerm.eigenvalues i) := by rw [hinv, one_mul]
    _ = hHerm.eigenvalues i₁ * (-1 : ℝ) ^ (n - 1) * p := by
        rw [hprod_neg]
        ring

/-- A `2 × 2` Lorentzian matrix has nonpositive determinant (`M 0 0 * M 1 1 ≤ M 0 1 ^ 2`). -/
theorem IsLorentzian.two_by_two_det_nonpos {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hM : IsLorentzian M) :
    M 0 0 * M 1 1 ≤ M 0 1 ^ 2 := by
  have hdet : M.det = M 0 0 * M 1 1 - M 0 1 ^ 2 := by
    rw [Matrix.det_fin_two, hM.isSymm.apply 0 1, sq]
  suffices M.det ≤ 0 by linarith
  by_cases hzero : M = 0
  · simp [hzero]
  · obtain ⟨lam, p, hlam, hp, hfac⟩ := hM.det_factor_of_ne_zero hzero
    rw [hfac]
    norm_num
    nlinarith

/-- Characterization of `2 × 2` Lorentzian matrices by the nonpositivity of their determinant. -/
theorem isLorentzian_two_iff {M : Matrix (Fin 2) (Fin 2) ℝ}
    (hSymm : M.IsSymm) (hNonneg : ∀ i j, 0 ≤ M i j) :
    IsLorentzian M ↔ M 0 0 * M 1 1 ≤ M 0 1 ^ 2 := by
  refine ⟨fun hM ↦ hM.two_by_two_det_nonpos, fun hdet ↦ ?_⟩
  have h10 : M 1 0 = M 0 1 := hSymm.apply 0 1
  rw [isLorentzian_iff_exists_linearMap_nonpos hSymm hNonneg]
  have hquad : ∀ x : Fin 2 → ℝ,
      dotProduct x (M *ᵥ x) =
        M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2 := fun x ↦ by
    simp [dotProduct, mulVec, Fin.sum_univ_two, h10]
    ring
  by_cases h00 : 0 < M 0 0
  · refine ⟨{ toFun := fun x ↦ M 0 0 * x 0 + M 0 1 * x 1
              map_add' := fun x y ↦ by simp; ring
              map_smul' := fun c x ↦ by simp; ring }, fun x hfx ↦ ?_⟩
    have hlin : M 0 0 * x 0 + M 0 1 * x 1 = 0 := hfx
    rw [hquad]
    have hid : M 0 0 * (M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2) =
        (M 0 0 * x 0 + M 0 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * x 1 ^ 2 := by ring
    have hnonpos : M 0 0 * (M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2) ≤ 0 := by
      rw [hid, hlin]
      nlinarith [sq_nonneg (x 1)]
    nlinarith
  · push Not at h00
    have h00_eq : M 0 0 = 0 := le_antisymm h00 (hNonneg 0 0)
    by_cases h11 : 0 < M 1 1
    · refine ⟨{ toFun := fun x ↦ M 0 1 * x 0 + M 1 1 * x 1
                map_add' := fun x y ↦ by simp; ring
                map_smul' := fun c x ↦ by simp; ring }, fun x hfx ↦ ?_⟩
      have hlin : M 0 1 * x 0 + M 1 1 * x 1 = 0 := hfx
      rw [hquad]
      have hid : M 1 1 * (M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2) =
          (M 0 1 * x 0 + M 1 1 * x 1) ^ 2 + (M 0 0 * M 1 1 - M 0 1 ^ 2) * x 0 ^ 2 := by ring
      have hnonpos : M 1 1 * (M 0 0 * x 0 ^ 2 + 2 * M 0 1 * x 0 * x 1 + M 1 1 * x 1 ^ 2) ≤ 0 := by
        rw [hid, hlin]
        nlinarith [sq_nonneg (x 0)]
      nlinarith
    · push Not at h11
      have h11_eq : M 1 1 = 0 := le_antisymm h11 (hNonneg 1 1)
      refine ⟨{ toFun := fun x ↦ x 0
                map_add' := fun _ _ ↦ rfl
                map_smul' := fun _ _ ↦ rfl }, fun x hfx ↦ ?_⟩
      have hx0 : x 0 = 0 := hfx
      rw [hquad, h00_eq, h11_eq, hx0]
      simp

/-- The Alexandrov--Fenchel `2 × 2` principal minor inequality `M i i * M j j ≤ M i j ^ 2` holds
for all entries of any Lorentzian matrix. -/
theorem IsLorentzian.principal_two_by_two_nonpos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : IsLorentzian M) (i j : Fin n) :
    M i i * M j j ≤ M i j ^ 2 := by
  simpa using (hM.submatrix ![i, j]).two_by_two_det_nonpos

/-- Every `3 × 3` Lorentzian matrix has nonnegative determinant. -/
theorem IsLorentzian.three_by_three_det_nonneg {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hM : IsLorentzian M) :
    0 ≤ M.det := by
  by_cases hzero : M = 0
  · simp [hzero]
  · obtain ⟨lam, p, hlam, hp, hfac⟩ := hM.det_factor_of_ne_zero hzero
    rw [hfac]
    norm_num
    nlinarith

private lemma isLorentzian_three_of_diag_zero_pos {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hSymm : M.IsSymm) (hNonneg : ∀ i j, 0 ≤ M i j)
    (h00 : 0 < M 0 0)
    (h01 : M 0 0 * M 1 1 ≤ M 0 1 ^ 2)
    (h02 : M 0 0 * M 2 2 ≤ M 0 2 ^ 2)
    (hDet : 0 ≤ M.det) :
    IsLorentzian M := by
  have h10 : M 1 0 = M 0 1 := hSymm.apply 0 1
  have h20 : M 2 0 = M 0 2 := hSymm.apply 0 2
  have h21 : M 2 1 = M 1 2 := hSymm.apply 1 2
  have hdet_eq : M.det =
      M 0 0 * M 1 1 * M 2 2 + 2 * M 0 1 * M 0 2 * M 1 2 -
        M 0 0 * M 1 2 ^ 2 - M 1 1 * M 0 2 ^ 2 - M 2 2 * M 0 1 ^ 2 := by
    rw [Matrix.det_fin_three, h10, h20, h21]
    ring
  rw [isLorentzian_iff_exists_linearMap_nonpos hSymm hNonneg]
  refine ⟨{ toFun := fun x ↦ M 0 0 * x 0 + M 0 1 * x 1 + M 0 2 * x 2
            map_add' := fun x y ↦ by simp; ring
            map_smul' := fun c x ↦ by simp; ring }, fun x hfx ↦ ?_⟩
  have hlin : M 0 0 * x 0 + M 0 1 * x 1 + M 0 2 * x 2 = 0 := hfx
  set A := M 0 0 * M 1 1 - M 0 1 ^ 2
  set B := M 0 0 * M 1 2 - M 0 1 * M 0 2
  set C := M 0 0 * M 2 2 - M 0 2 ^ 2
  have hdisc : 0 ≤ A * C - B ^ 2 := by
    have : A * C - B ^ 2 = M 0 0 * M.det := by
      simp only [A, B, C, hdet_eq]
      ring
    rw [this]
    exact mul_nonneg (le_of_lt h00) hDet
  have hrem : A * x 1 ^ 2 + 2 * B * x 1 * x 2 + C * x 2 ^ 2 ≤ 0 := by
    by_cases hA0 : A = 0
    · have hB0 : B = 0 := by nlinarith [sq_nonneg B]
      rw [hA0, hB0]
      nlinarith [sq_nonneg (x 2)]
    · have hAlt : A < 0 := lt_of_le_of_ne (by simp only [A]; linarith) hA0
      have hid : A * (A * x 1 ^ 2 + 2 * B * x 1 * x 2 + C * x 2 ^ 2) =
          (A * x 1 + B * x 2) ^ 2 + (A * C - B ^ 2) * x 2 ^ 2 := by ring
      have hnonneg : 0 ≤ A * (A * x 1 ^ 2 + 2 * B * x 1 * x 2 + C * x 2 ^ 2) := by
        rw [hid]
        nlinarith [sq_nonneg (A * x 1 + B * x 2), sq_nonneg (x 2)]
      nlinarith
  have hid₀ : M 0 0 * dotProduct x (M *ᵥ x) =
      (M 0 0 * x 0 + M 0 1 * x 1 + M 0 2 * x 2) ^ 2 +
        (A * x 1 ^ 2 + 2 * B * x 1 * x 2 + C * x 2 ^ 2) := by
    simp only [A, B, C, dotProduct, mulVec, Fin.sum_univ_three, h10, h20, h21]
    ring
  have hprod_le : M 0 0 * dotProduct x (M *ᵥ x) ≤ 0 := by
    rw [hid₀, hlin]
    linarith
  nlinarith

/-- A `3 × 3` symmetric entrywise-nonnegative matrix whose `2 × 2` principal minors are
nonpositive and whose determinant is nonnegative (including `det = 0`) is Lorentzian. -/
theorem isLorentzian_three_of_det_nonneg {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hSymm : M.IsSymm) (hNonneg : ∀ i j, 0 ≤ M i j)
    (h01 : M 0 0 * M 1 1 ≤ M 0 1 ^ 2)
    (h02 : M 0 0 * M 2 2 ≤ M 0 2 ^ 2)
    (h12 : M 1 1 * M 2 2 ≤ M 1 2 ^ 2)
    (hDet : 0 ≤ M.det) :
    IsLorentzian M := by
  have h10 : M 1 0 = M 0 1 := hSymm.apply 0 1
  have h20 : M 2 0 = M 0 2 := hSymm.apply 0 2
  have h21 : M 2 1 = M 1 2 := hSymm.apply 1 2
  by_cases h00 : 0 < M 0 0
  · exact isLorentzian_three_of_diag_zero_pos hSymm hNonneg h00 h01 h02 hDet
  · push Not at h00
    have h00_eq : M 0 0 = 0 := le_antisymm h00 (hNonneg 0 0)
    by_cases h11 : 0 < M 1 1
    · let e : Fin 3 → Fin 3 := ![1, 0, 2]
      have hM' : IsLorentzian (M.submatrix e e) := by
        refine isLorentzian_three_of_diag_zero_pos (hSymm.submatrix e)
          (fun i j ↦ hNonneg (e i) (e j)) (by simpa [e] using h11)
          (by simpa [e, h10, mul_comm] using h01) (by simpa [e] using h12) ?_
        have hdet' : (M.submatrix e e).det = M.det := by
          rw [Matrix.det_fin_three, Matrix.det_fin_three]
          simp [e, h10, h20, h21]
          ring
        linarith
      have hback : (M.submatrix e e).submatrix e e = M := by
        ext i j
        fin_cases i <;> fin_cases j <;> rfl
      rw [← hback]
      exact hM'.submatrix e
    · push Not at h11
      have h11_eq : M 1 1 = 0 := le_antisymm h11 (hNonneg 1 1)
      by_cases h22 : 0 < M 2 2
      · let e : Fin 3 → Fin 3 := ![2, 1, 0]
        have hM' : IsLorentzian (M.submatrix e e) := by
          refine isLorentzian_three_of_diag_zero_pos (hSymm.submatrix e)
            (fun i j ↦ hNonneg (e i) (e j)) (by simpa [e] using h22)
            (by simpa [e, h21, mul_comm] using h12) (by simpa [e, h20, mul_comm] using h02) ?_
          have hdet' : (M.submatrix e e).det = M.det := by
            rw [Matrix.det_fin_three, Matrix.det_fin_three]
            simp [e, h10, h20, h21]
            ring
          linarith
        have hback : (M.submatrix e e).submatrix e e = M := by
          ext i j
          fin_cases i <;> fin_cases j <;> rfl
        rw [← hback]
        exact hM'.submatrix e
      · push Not at h22
        have h22_eq : M 2 2 = 0 := le_antisymm h22 (hNonneg 2 2)
        rw [isLorentzian_iff_exists_linearMap_nonpos hSymm hNonneg]
        have hquad : ∀ x : Fin 3 → ℝ,
            dotProduct x (M *ᵥ x) =
              2 * M 0 1 * x 0 * x 1 + 2 * M 0 2 * x 0 * x 2 + 2 * M 1 2 * x 1 * x 2 := fun x ↦ by
          simp [dotProduct, mulVec, Fin.sum_univ_three, h00_eq, h11_eq, h22_eq, h10, h20, h21]
          ring
        by_cases h01_pos : 0 < M 0 1
        · refine ⟨{ toFun := fun x ↦ M 0 1 * x 0 + M 1 2 * x 2
                    map_add' := fun x y ↦ by simp; ring
                    map_smul' := fun c x ↦ by simp; ring }, fun x hfx ↦ ?_⟩
          have hlin : M 0 1 * x 0 + M 1 2 * x 2 = 0 := hfx
          have hlin' : M 0 1 * x 0 = -M 1 2 * x 2 := by linarith
          have hnonneg_term : 0 ≤ 2 * M 0 2 * M 1 2 * x 2 ^ 2 := by
            have := hNonneg 0 2
            have := hNonneg 1 2
            positivity
          have hprod_le : M 0 1 * dotProduct x (M *ᵥ x) ≤ 0 := by
            rw [hquad]
            have hid : M 0 1 * (2 * M 0 1 * x 0 * x 1 + 2 * M 0 2 * x 0 * x 2 +
                2 * M 1 2 * x 1 * x 2) =
                2 * (M 0 1 * x 0) * (M 0 1 * x 1 + M 0 2 * x 2) +
                  2 * M 0 1 * M 1 2 * x 1 * x 2 := by ring
            rw [hid, hlin']
            have hsimp : 2 * (-M 1 2 * x 2) * (M 0 1 * x 1 + M 0 2 * x 2) +
                2 * M 0 1 * M 1 2 * x 1 * x 2 = -2 * M 0 2 * M 1 2 * x 2 ^ 2 := by ring
            rw [hsimp]
            linarith
          nlinarith
        · push Not at h01_pos
          have h01_eq : M 0 1 = 0 := le_antisymm h01_pos (hNonneg 0 1)
          refine ⟨{ toFun := fun x ↦ x 2
                    map_add' := fun _ _ ↦ rfl
                    map_smul' := fun _ _ ↦ rfl }, fun x hfx ↦ ?_⟩
          have hx2 : x 2 = 0 := hfx
          rw [hquad, h01_eq, hx2]
          simp

/-- Exact characterization of `3 × 3` Lorentzian matrices. -/
theorem isLorentzian_three_iff {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hSymm : M.IsSymm) (hNonneg : ∀ i j, 0 ≤ M i j) :
    IsLorentzian M ↔
      M 0 0 * M 1 1 ≤ M 0 1 ^ 2 ∧
      M 0 0 * M 2 2 ≤ M 0 2 ^ 2 ∧
      M 1 1 * M 2 2 ≤ M 1 2 ^ 2 ∧
      0 ≤ M.det := by
  refine ⟨fun hM ↦ ⟨hM.principal_two_by_two_nonpos 0 1, hM.principal_two_by_two_nonpos 0 2,
    hM.principal_two_by_two_nonpos 1 2, hM.three_by_three_det_nonneg⟩, ?_⟩
  rintro ⟨h01, h02, h12, hDet⟩
  exact isLorentzian_three_of_det_nonneg hSymm hNonneg h01 h02 h12 hDet

/-- Exact characterization of normalized `3 × 3` positive Lorentzian matrices: a symmetric
matrix with diagonal `1` and positive off-diagonal entries `p₁₂, p₁₃, p₂₃ > 0` lies in `𝕃_3^+`
if and only if `p₁₂, p₁₃, p₂₃ ≥ 1` and `1 + 2 p₁₂ p₁₃ p₂₃ - p₁₂² - p₁₃² - p₂₃² ≥ 0`. -/
theorem normPosLorentzian_three_iff {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hSymm : M.IsSymm) (hDiag : ∀ i, M i i = 1)
    (hOffPos : 0 < M 0 1 ∧ 0 < M 0 2 ∧ 0 < M 1 2) :
    IsPosLorentzian M ↔
      1 ≤ M 0 1 ∧ 1 ≤ M 0 2 ∧ 1 ≤ M 1 2 ∧
        0 ≤ 1 + 2 * M 0 1 * M 0 2 * M 1 2 - M 0 1 ^ 2 - M 0 2 ^ 2 - M 1 2 ^ 2 := by
  have h10 : M 1 0 = M 0 1 := hSymm.apply 0 1
  have h20 : M 2 0 = M 0 2 := hSymm.apply 0 2
  have h21 : M 2 1 = M 1 2 := hSymm.apply 1 2
  have hAllPos : ∀ i j, 0 < M i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;>
      simp [hDiag 0, hDiag 1, hDiag 2, h10, h20, h21, hOffPos.1, hOffPos.2.1, hOffPos.2.2]
  have hdet_eq : M.det =
      1 + 2 * M 0 1 * M 0 2 * M 1 2 - M 0 1 ^ 2 - M 0 2 ^ 2 - M 1 2 ^ 2 := by
    rw [Matrix.det_fin_three, hDiag 0, hDiag 1, hDiag 2, h10, h20, h21]
    ring
  rw [isPosLorentzian_iff, and_iff_left hAllPos,
    isLorentzian_three_iff hSymm fun i j ↦ le_of_lt (hAllPos i j),
    hDiag 0, hDiag 1, hDiag 2, hdet_eq]
  simp only [one_mul]
  constructor
  · rintro ⟨h01, h02, h12, hdet⟩
    refine ⟨?_, ?_, ?_, hdet⟩ <;> nlinarith [hOffPos.1, hOffPos.2.1, hOffPos.2.2]
  · rintro ⟨h01, h02, h12, hdet⟩
    exact ⟨by nlinarith, by nlinarith, by nlinarith, hdet⟩

/-- Every `4 × 4` Lorentzian matrix has nonpositive determinant (`M.det ≤ 0`). -/
theorem IsLorentzian.four_by_four_det_nonpos {M : Matrix (Fin 4) (Fin 4) ℝ}
    (hM : IsLorentzian M) :
    M.det ≤ 0 := by
  by_cases hzero : M = 0
  · simp [hzero]
  · obtain ⟨lam, p, hlam, hp, hfac⟩ := hM.det_factor_of_ne_zero hzero
    rw [hfac]
    norm_num
    nlinarith

/-! ### Density of Positive Lorentzian Matrices -/

private def allOnesMatrix (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun _ _ ↦ 1

private lemma allOnesMatrix_isSymm (n : ℕ) : (allOnesMatrix n).IsSymm := by
  ext i j
  simp [allOnesMatrix]

private lemma allOnesMatrix_mul_self (n : ℕ) :
    allOnesMatrix n * allOnesMatrix n = (n : ℝ) • allOnesMatrix n := by
  ext i j
  simp [allOnesMatrix, Matrix.mul_apply]

private lemma isLorentzian_allOnesMatrix (n : ℕ) : IsLorentzian (allOnesMatrix n) := by
  rw [isLorentzian_iff_exists_linearMap_nonpos (allOnesMatrix_isSymm n)
    (fun _ _ ↦ zero_le_one)]
  refine ⟨{ toFun := fun x ↦ ∑ i : Fin n, x i
            map_add' := fun _ _ ↦ Finset.sum_add_distrib
            map_smul' := fun c x ↦ by simp [Finset.mul_sum] }, fun x hfx ↦ ?_⟩
  have hquad : dotProduct x (allOnesMatrix n *ᵥ x) = (∑ i : Fin n, x i) ^ 2 := by
    simp only [dotProduct, mulVec, allOnesMatrix, Matrix.of_apply, one_mul, sq,
      Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  have hsum : ∑ i : Fin n, x i = 0 := hfx
  rw [hquad, hsum]
  simp

private lemma isUnit_det_one_add_smul_allOnesMatrix {n : ℕ} {c : ℝ} (hc : 0 < c) :
    IsUnit ((1 : Matrix (Fin n) (Fin n) ℝ) + c • allOnesMatrix n).det := by
  have hden : 1 + (n : ℝ) * c ≠ 0 := by positivity
  let B := (1 : Matrix (Fin n) (Fin n) ℝ) + c • allOnesMatrix n
  let Binv := (1 : Matrix (Fin n) (Fin n) ℝ) - (c / (1 + (n : ℝ) * c)) • allOnesMatrix n
  have hmul : B * Binv = 1 := by
    simp only [B, Binv, add_mul, mul_add, sub_eq_add_neg, smul_mul_assoc, one_mul, mul_one,
      Matrix.mul_neg, Matrix.mul_smul, allOnesMatrix_mul_self, smul_neg, smul_smul]
    simp only [← neg_smul, ← add_assoc, add_assoc (1 : Matrix (Fin n) (Fin n) ℝ), ← add_smul]
    have hcoeff : c + -(c / (1 + (n : ℝ) * c)) + -(c * (c / (1 + (n : ℝ) * c) * (n : ℝ))) = 0 := by
      field_simp [hden]
      ring
    rw [hcoeff, zero_smul, add_zero]
  have hdet : B.det * Binv.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨Binv.det, hdet⟩

/-- Every Lorentzian matrix `M ∈ 𝕃_n` is the entrywise limit of a sequence of positive
Lorentzian matrices `M_k ∈ 𝕃_n^+`. -/
theorem IsLorentzian.exists_posLorentzian_tendsto {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M ∈ lorentzianSet n) :
    ∃ seq : ℕ → Matrix (Fin n) (Fin n) ℝ,
      (∀ k, seq k ∈ posLorentzianSet n) ∧
        ∀ i j, Tendsto (fun k ↦ seq k i j) atTop (nhds (M i j)) := by
  let c : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have hc_pos : ∀ k, 0 < c k := fun k ↦ by positivity
  have hc_tendsto : Tendsto c atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  by_cases hzero : M = 0
  · refine ⟨fun k ↦ c k • allOnesMatrix n, fun k ↦ ?_, fun i j ↦ ?_⟩
    · refine ⟨(isLorentzian_allOnesMatrix n).smul_nonneg (le_of_lt (hc_pos k)), fun i j ↦ ?_⟩
      simpa [allOnesMatrix] using hc_pos k
    · simpa [hzero, allOnesMatrix] using hc_tendsto
  · have hex : ∃ i j : Fin n, M i j ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hzero (Matrix.ext hall)
    obtain ⟨i₀, j₀, hij₀⟩ := hex
    have hpos_ij : 0 < M i₀ j₀ := lt_of_le_of_ne (hM.nonneg i₀ j₀) (Ne.symm hij₀)
    let J := allOnesMatrix n
    let B : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ 1 + c k • J
    have hB_symm : ∀ k, (B k)ᵀ = B k := fun k ↦ by
      simp only [B, J, Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul]
      rw [allOnesMatrix_isSymm n]
    have hexpand : ∀ k, B k * M * (B k)ᵀ =
        M + c k • (J * M) + c k • (M * J) + (c k ^ 2) • (J * M * J) := fun k ↦ by
      rw [hB_symm]
      simp only [B, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc, Matrix.mul_smul,
        smul_smul, sq]
      abel
    refine ⟨fun k ↦ B k * M * (B k)ᵀ, fun k ↦ ?_, fun i j ↦ ?_⟩
    · have hpos_entry : ∀ i j, 0 < (B k * M * (B k)ᵀ) i j := fun i j ↦ by
        rw [hexpand k]
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
        have h1 : 0 ≤ M i j := hM.nonneg i j
        have h2 : 0 ≤ (J * M) i j := by
          simp only [J, allOnesMatrix, Matrix.mul_apply, Matrix.of_apply, one_mul]
          exact Finset.sum_nonneg fun l _ ↦ hM.nonneg l j
        have h3 : 0 ≤ (M * J) i j := by
          simp only [J, allOnesMatrix, Matrix.mul_apply, Matrix.of_apply, mul_one]
          exact Finset.sum_nonneg fun l _ ↦ hM.nonneg i l
        have h4 : 0 < (J * M * J) i j := by
          have hle_row : M i₀ j₀ ≤ ∑ l : Fin n, M i₀ l :=
            Finset.single_le_sum (fun l _ ↦ hM.nonneg i₀ l) (Finset.mem_univ j₀)
          have hle_all : (∑ l : Fin n, M i₀ l) ≤ ∑ m : Fin n, ∑ l : Fin n, M m l :=
            Finset.single_le_sum (fun m _ ↦ Finset.sum_nonneg fun l _ ↦ hM.nonneg m l)
              (Finset.mem_univ i₀)
          have hsum_pos : 0 < ∑ l : Fin n, ∑ m : Fin n, M m l := by
            rw [Finset.sum_comm]
            linarith
          simpa [J, allOnesMatrix, Matrix.mul_apply] using hsum_pos
        have hck := hc_pos k
        have hterm : 0 < c k ^ 2 * (J * M * J) i j := by positivity
        linarith [mul_nonneg (le_of_lt hck) h2, mul_nonneg (le_of_lt hck) h3]
      refine ⟨hM.congr_of_isUnit (isUnit_det_one_add_smul_allOnesMatrix (hc_pos k))
        (fun i j ↦ le_of_lt (hpos_entry i j)), hpos_entry⟩
    · have hexpand_ij : ∀ k, (B k * M * (B k)ᵀ) i j =
          M i j + c k * (J * M) i j + c k * (M * J) i j + c k ^ 2 * (J * M * J) i j := fun k ↦ by
        simp [hexpand k]
      simp_rw [hexpand_ij]
      have hlim1 : Tendsto (fun k ↦ c k * (J * M) i j) atTop (nhds 0) := by
        simpa using hc_tendsto.mul_const ((J * M) i j)
      have hlim2 : Tendsto (fun k ↦ c k * (M * J) i j) atTop (nhds 0) := by
        simpa using hc_tendsto.mul_const ((M * J) i j)
      have hlim3 : Tendsto (fun k ↦ c k ^ 2 * (J * M * J) i j) atTop (nhds 0) := by
        simpa using (hc_tendsto.pow 2).mul_const ((J * M * J) i j)
      simpa using ((tendsto_const_nhds (x := M i j)).add hlim1).add hlim2 |>.add hlim3

/-- The set of Lorentzian matrices `𝕃_n` is contained in the closure of `𝕃_n^+`. -/
theorem lorentzianSet_subset_closure_posLorentzianSet (n : ℕ) :
    lorentzianSet n ⊆ closure (posLorentzianSet n) := by
  intro M hM
  obtain ⟨seq, hseq_mem, hseq_tendsto⟩ := IsLorentzian.exists_posLorentzian_tendsto hM
  refine mem_closure_of_tendsto (tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦
    hseq_tendsto i j) ?_
  exact Eventually.of_forall hseq_mem

end Papers.arxiv_2510_25030
