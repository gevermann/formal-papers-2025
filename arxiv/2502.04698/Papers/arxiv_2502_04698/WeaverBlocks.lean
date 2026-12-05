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
public import Papers.arxiv_2502_04698.Basic

import PaperLib.Analysis.Matrix.OperatorNormFrobenius
import TauCeti.Analysis.Matrix.Triangular
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Weaver Block Diagonalization, QX Decomposition Theory, and Perturbation Stability

This module establishes the Weaver–Steele orthogonal block-diagonalization of centrosymmetric,
column-perplectic, and "`X`"-type matrices into independent upper-triangular / unitary-column
blocks, proves universal existence of full and weak thin `QX` decompositions and existence and
uniqueness of strict thin `QX` decompositions at full column rank, derives the Moore–Penrose
pseudoinverse and condition-number identities of a `QX` factorization, and proves full-rank
perturbation stability together with double-cone Cholesky and orthogonal perturbation bounds.

## Main declarations

- **Weaver–Steele orthogonal block-diagonalizer**:
  - `halfUp`, `halfDown`, `weaverSym`, `weaverSkew`,
    `weaverMatrix`: half-dimensions `⌈m / 2⌉` and `⌊m / 2⌋`, symmetric and
    skew-centrosymmetric half-basis matrices, and the orthogonal `m × m` Weaver matrix.
  - `weaverBlock1`, `weaverBlock2`, `fromWeaverBlocks`: functorial block
    decomposition of centrosymmetric matrices, characterizing `IsCentrosymmetric`,
    `IsPerplecticCols`, `IsXMatrix`, `HasNonnegConeDiag`, and
    `HasPosConeDiag`.
- **Existence and uniqueness of `QX` decompositions**:
  - `exists_isFullQXFactorization`, `exists_isWeakQXFactorization`,
    `isQXFactorization_unique`, `exists_isQXFactorization_of_rank_eq`,
    `existsUnique_isQXFactorization_of_rank_eq`, `qxFactorQ`, `qxFactorX`.
- **Pseudoinverse, full-rank perturbation stability, and double-cone Cholesky bounds**:
  - `IsQXFactorization.pinv_eq`, `IsQXFactorization.kappa2_eq`,
    `rank_add_eq_of_spectralNorm_mul_pinv_lt_one`,
    `existsUnique_perturbation_isQXFactorization`.
  - `existsUnique_isXMatrix_hasPosConeDiag_transpose_mul_self_eq_one_add` and associated
    weighted Frobenius and orthogonal-factor perturbation bounds.

## Source correspondence

- `arXiv:2502.04698v1`, Section 1 (Equations `(1.1)`–`(1.2)`):
  `weaverMatrix`, `weaverBlock1`, `weaverBlock2`, `fromWeaverBlocks`,
  `exists_isFullQXFactorization`, `exists_isWeakQXFactorization`,
  `isQXFactorization_unique`, `exists_isQXFactorization_of_rank_eq`,
  `existsUnique_isQXFactorization_of_rank_eq`, `qxFactorQ`, `qxFactorX`.
- `arXiv:2502.04698v1`, Section 2.1 (perturbed `QX` existence/uniqueness in Equation `(2.1)` under
  `‖ΔA A†‖_2 < 1` and rectangular `QX` reduction lemmas):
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

/-! ### 1. Half-dimensions and the Weaver–Steele orthogonal block-diagonalizer -/

section WeaverMatrix

/-- Ceiling half-dimension `⌈m / 2⌉ = m - m / 2` (`revIdent`-symmetric subspace dimension). -/
def halfUp (m : ℕ) : ℕ := m - m / 2
/-- Floor half-dimension `⌊m / 2⌋ = m / 2` (dimension of the `revIdent`-skew subspace). -/
def halfDown (m : ℕ) : ℕ := m / 2
theorem halfUp_def (m : ℕ) : halfUp m = m - m / 2 := by rfl
theorem halfDown_def (m : ℕ) : halfDown m = m / 2 := by rfl
@[simp, grind =] theorem halfUp_add_halfDown (m : ℕ) : halfUp m + halfDown m = m := by
  rw [halfUp_def, halfDown_def]; omega
theorem halfDown_le_halfUp (m : ℕ) : halfDown m ≤ halfUp m := by
  rw [halfUp_def, halfDown_def]; omega
theorem halfUp_mono {n m : ℕ} (h : n ≤ m) : halfUp n ≤ halfUp m := by
  rw [halfUp_def, halfUp_def]; omega
theorem halfDown_mono {n m : ℕ} (h : n ≤ m) : halfDown n ≤ halfDown m := Nat.div_le_div_right h
/-- Every index `i : Fin m` has `coneDepth i < halfUp m`. -/
theorem coneDepth_lt_halfUp {m : ℕ} (i : Fin m) : coneDepth i < halfUp m := by
  have hi : (i : ℕ) < m := i.isLt; rw [coneDepth_def, Fin.val_rev, halfUp_def]; omega
/-- For `i : Fin m`, `coneDepth i < halfDown m` holds if and only if `i ≠ i.rev`. -/
theorem coneDepth_lt_halfDown_iff {m : ℕ} (i : Fin m) :
    coneDepth i < halfDown m ↔ i ≠ i.rev := by
  have hi : (i : ℕ) < m := i.isLt
  rw [coneDepth_def, Fin.val_rev, halfDown_def, ne_eq, Fin.ext_iff, Fin.val_rev]; omega

/-- Orthonormal basis columns `S_m ∈ ℝ^{m × halfUp m}` for the `+1`-eigenspace of `revIdent m`,
ordered by increasing `coneDepth`. -/
noncomputable def weaverSym (m : ℕ) : Matrix (Fin m) (Fin (halfUp m)) ℝ :=
  Matrix.of fun (i : Fin m) (j : Fin (halfUp m)) ↦
    if coneDepth i = (j : ℕ) then if (j : ℕ) < halfDown m then (Real.sqrt 2)⁻¹ else 1 else 0
theorem weaverSym_def (m : ℕ) :
    weaverSym m = Matrix.of fun (i : Fin m) (j : Fin (halfUp m)) ↦
      if coneDepth i = (j : ℕ) then if (j : ℕ) < halfDown m then (Real.sqrt 2)⁻¹ else 1
      else 0 := by rfl
@[simp, grind =] theorem weaverSym_apply (m : ℕ) (i : Fin m) (j : Fin (halfUp m)) :
    weaverSym m i j =
      if coneDepth i = (j : ℕ) then if (j : ℕ) < halfDown m then (Real.sqrt 2)⁻¹ else 1
      else 0 := by rfl

/-- Orthonormal basis columns `K_m ∈ ℝ^{m × halfDown m}` for the `-1`-eigenspace of `revIdent m`,
ordered by increasing `coneDepth`. -/
noncomputable def weaverSkew (m : ℕ) : Matrix (Fin m) (Fin (halfDown m)) ℝ :=
  Matrix.of fun (i : Fin m) (j : Fin (halfDown m)) ↦
    if coneDepth i = (j : ℕ) then
      if (i : ℕ) = (j : ℕ) then (Real.sqrt 2)⁻¹ else -(Real.sqrt 2)⁻¹ else 0
theorem weaverSkew_def (m : ℕ) :
    weaverSkew m = Matrix.of fun (i : Fin m) (j : Fin (halfDown m)) ↦
      if coneDepth i = (j : ℕ) then
        if (i : ℕ) = (j : ℕ) then (Real.sqrt 2)⁻¹ else -(Real.sqrt 2)⁻¹ else 0 := by rfl
@[simp, grind =] theorem weaverSkew_apply (m : ℕ) (i : Fin m) (j : Fin (halfDown m)) :
    weaverSkew m i j =
      if coneDepth i = (j : ℕ) then
        if (i : ℕ) = (j : ℕ) then (Real.sqrt 2)⁻¹ else -(Real.sqrt 2)⁻¹ else 0 := by rfl

/-- The `m × m` orthogonal Weaver–Steele matrix `[weaverSym m, weaverSkew m]` block-diagonalizing
centrosymmetric and `X`-type matrices. -/
noncomputable def weaverMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun (i k : Fin m) ↦
    if hk : (k : ℕ) < halfUp m then weaverSym m i ⟨(k : ℕ), hk⟩
    else weaverSkew m i
      ⟨(k : ℕ) - halfUp m, by have := k.isLt; have := halfUp_add_halfDown m; omega⟩
theorem weaverMatrix_def (m : ℕ) :
    weaverMatrix m = Matrix.of fun (i k : Fin m) ↦
      if hk : (k : ℕ) < halfUp m then weaverSym m i ⟨(k : ℕ), hk⟩
      else weaverSkew m i
        ⟨(k : ℕ) - halfUp m, by have := k.isLt; have := halfUp_add_halfDown m; omega⟩ := by rfl
@[simp, grind =] theorem weaverMatrix_apply (m : ℕ) (i k : Fin m) :
    weaverMatrix m i k =
      if hk : (k : ℕ) < halfUp m then weaverSym m i ⟨(k : ℕ), hk⟩
      else weaverSkew m i
        ⟨(k : ℕ) - halfUp m, by have := k.isLt; have := halfUp_add_halfDown m; omega⟩ := by rfl

private lemma inv_sqrt_two_mul_self : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (1 / 2 : ℝ) := by
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num), one_div]
/-- `revIdent m` fixes every column of `weaverSym m`. -/
@[simp, grind =] theorem revIdent_mul_weaverSym (m : ℕ) :
    revIdent m * weaverSym m = weaverSym m := by
  ext i j; rw [revIdent_mul_apply, weaverSym_apply, weaverSym_apply, coneDepth_rev]

/-- `revIdent m` negates every column of `weaverSkew m`. -/
@[simp, grind =] theorem revIdent_mul_weaverSkew (m : ℕ) :
    revIdent m * weaverSkew m = -weaverSkew m := by
  ext i j
  rw [revIdent_mul_apply, Matrix.neg_apply, weaverSkew_apply, weaverSkew_apply, coneDepth_rev]
  by_cases hd : coneDepth i = (j : ℕ)
  · simp only [hd, ↓reduceIte]
    have hne : i ≠ i.rev := (coneDepth_lt_halfDown_iff i).mp (hd ▸ j.isLt)
    have hor : (i : ℕ) = (j : ℕ) ∨ (i.rev : ℕ) = (j : ℕ) := by
      rw [coneDepth_def] at hd; omega
    by_cases hi_eq : (i : ℕ) = (j : ℕ)
    · have hir_ne : (i.rev : ℕ) ≠ (j : ℕ) := fun hr ↦ hne (Fin.ext (hi_eq.trans hr.symm))
      simp only [hi_eq, hir_ne, ↓reduceIte]
    · have hir_eq : (i.rev : ℕ) = (j : ℕ) := hor.resolve_left hi_eq
      simp only [hi_eq, hir_eq, ↓reduceIte, neg_neg]
  · simp [hd]

/-- Orthogonal projector identity `S_m * S_mᵀ = (1 / 2) • (1 + R_m)` onto the symmetric subspace. -/
theorem weaverSym_mul_transpose_self (m : ℕ) :
    weaverSym m * (weaverSym m)ᵀ = (1 / 2 : ℝ) • (1 + revIdent m) := by
  ext i k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, revIdent_apply,
    smul_eq_mul]
  let j₀ : Fin (halfUp m) := ⟨coneDepth i, coneDepth_lt_halfUp i⟩
  rw [Finset.sum_eq_single j₀]
  · simp only [transpose_apply, weaverSym_apply, show (j₀ : ℕ) = coneDepth i from rfl, ↓reduceIte]
    by_cases hdk : coneDepth k = coneDepth i
    · simp only [hdk, ↓reduceIte]
      have hpair : i = k ∨ i.rev = k :=
        ((coneDepth_eq_iff i k).mp hdk.symm).imp id fun hr ↦ by rw [hr, Fin.rev_rev]
      by_cases hlt : coneDepth i < halfDown m
      · have hne : i ≠ i.rev := (coneDepth_lt_halfDown_iff i).mp hlt
        simp only [hlt, ↓reduceIte, inv_sqrt_two_mul_self]
        rcases hpair with rfl | hrev
        · simp [Ne.symm hne]
        · simp [show i ≠ k from fun h ↦ hne (h ▸ hrev.symm), hrev]
      · have hmid : i = i.rev := not_ne_iff.mp (mt (coneDepth_lt_halfDown_iff i).mpr hlt)
        rcases hpair.elim (Or.inl) (fun hr ↦ Or.inl (hmid.trans hr)) with rfl | h
        · simp [hlt, ← hmid]; norm_num
        · exact h
    · simp [hdk, show i ≠ k from fun h ↦ hdk (h ▸ rfl),
        show i.rev ≠ k from fun h ↦ hdk (by rw [← h, coneDepth_rev])]
  · intro j _ hj_ne
    simp [weaverSym_apply, show coneDepth i ≠ (j : ℕ) from fun h ↦ hj_ne (Fin.ext h.symm)]
  · exact fun h ↦ absurd (Finset.mem_univ j₀) h

/-- Orthogonal projector identity `K_m * K_mᵀ = (1 / 2) • (1 - R_m)` onto the skew subspace. -/
theorem weaverSkew_mul_transpose_self (m : ℕ) :
    weaverSkew m * (weaverSkew m)ᵀ = (1 / 2 : ℝ) • (1 - revIdent m) := by
  ext i k
  rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, revIdent_apply,
    smul_eq_mul]
  by_cases hlt : coneDepth i < halfDown m
  · have hne : i ≠ i.rev := (coneDepth_lt_halfDown_iff i).mp hlt
    let j₀ : Fin (halfDown m) := ⟨coneDepth i, hlt⟩
    rw [Finset.sum_eq_single j₀]
    · simp only [transpose_apply, weaverSkew_apply,
        show (j₀ : ℕ) = coneDepth i from rfl, ↓reduceIte]
      by_cases hdk : coneDepth k = coneDepth i
      · simp only [hdk, ↓reduceIte]
        have hpair : i = k ∨ i.rev = k :=
          ((coneDepth_eq_iff i k).mp hdk.symm).imp id fun hr ↦ by rw [hr, Fin.rev_rev]
        rcases hpair with rfl | hrev
        · by_cases hi_eq : (i : ℕ) = coneDepth i <;>
            simp [hi_eq, Ne.symm hne, inv_sqrt_two_mul_self]
        · have hik : i ≠ k := fun h ↦ hne (h ▸ hrev.symm)
          subst hrev
          have hor : (i : ℕ) = coneDepth i ∨ (i.rev : ℕ) = coneDepth i := by
            rw [coneDepth_def]; omega
          by_cases hi_eq : (i : ℕ) = coneDepth i
          · have hir_ne : (i.rev : ℕ) ≠ coneDepth i :=
              fun hr ↦ hne (Fin.ext (hi_eq.trans hr.symm))
            simp only [hi_eq, hir_ne, ↓reduceIte, hik, mul_neg, inv_sqrt_two_mul_self]; norm_num
          · simp only [hi_eq, hor.resolve_left hi_eq, ↓reduceIte, hik, neg_mul,
              inv_sqrt_two_mul_self]; norm_num
      · simp [hdk, show i ≠ k from fun h ↦ hdk (h ▸ rfl),
          show i.rev ≠ k from fun h ↦ hdk (by rw [← h, coneDepth_rev])]
    · intro j _ hj_ne
      simp [weaverSkew_apply, show coneDepth i ≠ (j : ℕ) from fun h ↦ hj_ne (Fin.ext h.symm)]
    · exact fun h ↦ absurd (Finset.mem_univ j₀) h
  · have hmid : i = i.rev := not_ne_iff.mp (mt (coneDepth_lt_halfDown_iff i).mpr hlt)
    have hsum0 : ∑ j : Fin (halfDown m), weaverSkew m i j * (weaverSkew m)ᵀ j k = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        simp [weaverSkew_apply, show coneDepth i ≠ (j : ℕ) from fun h ↦ hlt (h ▸ j.isLt)]
    rw [hsum0, ← hmid]; by_cases hik : i = k <;> simp [hik]

/-- Completeness relation `S_m * S_mᵀ + K_m * K_mᵀ = 1`. -/
@[simp, grind =] theorem weaverSym_mul_transpose_add_weaverSkew_mul_transpose (m : ℕ) :
    weaverSym m * (weaverSym m)ᵀ + weaverSkew m * (weaverSkew m)ᵀ = 1 := by
  rw [weaverSym_mul_transpose_self, weaverSkew_mul_transpose_self]; ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]; ring
/-- Spectral decomposition `S_m * S_mᵀ - K_m * K_mᵀ = revIdent m`. -/
theorem weaverSym_mul_transpose_sub_weaverSkew_mul_transpose (m : ℕ) :
    weaverSym m * (weaverSym m)ᵀ - weaverSkew m * (weaverSkew m)ᵀ = revIdent m := by
  rw [weaverSym_mul_transpose_self, weaverSkew_mul_transpose_self]; ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring

/-- Right orthogonality `weaverMatrix m * (weaverMatrix m)ᵀ = 1`. -/
@[simp, grind =] theorem weaverMatrix_mul_transpose_self (m : ℕ) :
    weaverMatrix m * (weaverMatrix m)ᵀ = 1 := by
  have hsplit : weaverMatrix m * (weaverMatrix m)ᵀ =
      weaverSym m * (weaverSym m)ᵀ + weaverSkew m * (weaverSkew m)ᵀ := by
    ext i l; rw [Matrix.mul_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply]
    let e : Fin (halfUp m) ⊕ Fin (halfDown m) ≃ Fin m :=
      finSumFinEquiv.trans (finCongr (halfUp_add_halfDown m))
    rw [← e.sum_comp, Fintype.sum_sum_type]
    congr 1 <;> exact Finset.sum_congr rfl fun j _ ↦ by simp [e]
  rw [hsplit, weaverSym_mul_transpose_add_weaverSkew_mul_transpose]
/-- Left orthogonality `(weaverMatrix m)ᵀ * weaverMatrix m = 1`. -/
@[simp, grind =] theorem weaverMatrix_transpose_mul_self (m : ℕ) :
    (weaverMatrix m)ᵀ * weaverMatrix m = 1 :=
  mul_eq_one_comm.mp (weaverMatrix_mul_transpose_self m)

/-- The columns of `weaverSym m` are orthonormal (`S_mᵀ * S_m = 1`). -/
@[simp, grind =] theorem weaverSym_transpose_mul_self (m : ℕ) :
    (weaverSym m)ᵀ * weaverSym m = 1 := by
  have hle : halfUp m ≤ m := by have := halfUp_add_halfDown m; omega
  have hsub : weaverSym m = (weaverMatrix m).submatrix id (Fin.castLE hle) := by
    ext i j; simp [weaverMatrix_apply, j.isLt]
  ext j₁ j₂
  simpa only [hsub, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply,
    Fin.castLE_inj] using congrFun (congrFun (weaverMatrix_transpose_mul_self m)
      (Fin.castLE hle j₁)) (Fin.castLE hle j₂)
/-- The columns of `weaverSkew m` are orthonormal (`K_mᵀ * K_m = 1`). -/
@[simp, grind =] theorem weaverSkew_transpose_mul_self (m : ℕ) :
    (weaverSkew m)ᵀ * weaverSkew m = 1 := by
  let emb : Fin (halfDown m) → Fin m := fun j ↦
    ⟨halfUp m + j, by have := j.isLt; have := halfUp_add_halfDown m; omega⟩
  have hemb_inj : Function.Injective emb := fun a b hab ↦
    Fin.ext (Nat.add_left_cancel (congrArg Fin.val hab))
  have hsub : weaverSkew m = (weaverMatrix m).submatrix id emb := by
    ext i j; simp [weaverMatrix_apply, show ¬ ((emb j : ℕ) < halfUp m) by simp [emb], emb]
  ext j₁ j₂
  simpa only [hsub, Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply,
    hemb_inj.eq_iff] using congrFun (congrFun (weaverMatrix_transpose_mul_self m) (emb j₁)) (emb j₂)
/-- `weaverSym m` and `weaverSkew m` are mutually orthogonal (`S_mᵀ * K_m = 0`). -/
@[simp, grind =] theorem weaverSym_transpose_mul_weaverSkew (m : ℕ) :
    (weaverSym m)ᵀ * weaverSkew m = 0 := by
  have h : (weaverSym m)ᵀ * weaverSkew m = -((weaverSym m)ᵀ * weaverSkew m) := by
    calc (weaverSym m)ᵀ * weaverSkew m
        = (revIdent m * weaverSym m)ᵀ * weaverSkew m := by rw [revIdent_mul_weaverSym]
      _ = (weaverSym m)ᵀ * (revIdent m * weaverSkew m) := by
          rw [transpose_mul, revIdent_transpose, Matrix.mul_assoc]
      _ = -((weaverSym m)ᵀ * weaverSkew m) := by rw [revIdent_mul_weaverSkew, Matrix.mul_neg]
  ext i j; have hij := congrFun (congrFun h i) j
  simp only [Matrix.neg_apply, Matrix.zero_apply] at hij ⊢; linarith
/-- `weaverSkew m` and `weaverSym m` are mutually orthogonal (`K_mᵀ * S_m = 0`). -/
@[simp, grind =] theorem weaverSkew_transpose_mul_weaverSym (m : ℕ) :
    (weaverSkew m)ᵀ * weaverSym m = 0 := by
  simpa only [transpose_mul, transpose_transpose, transpose_zero] using
    congrArg transpose (weaverSym_transpose_mul_weaverSkew m)
/-- `weaverMatrix m` belongs to the real orthogonal (`unitaryGroup`) group. -/
theorem weaverMatrix_mem_unitaryGroup (m : ℕ) :
    weaverMatrix m ∈ unitaryGroup (Fin m) ℝ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
  exact weaverMatrix_mul_transpose_self m

@[simp, grind =] theorem frobNorm_weaverMatrix_mul {m : ℕ} {J : Type*} [Fintype J]
    (A : Matrix (Fin m) J ℝ) : frobNorm (weaverMatrix m * A) = frobNorm A :=
  frobNorm_mul_of_transpose_mul_self (weaverMatrix_transpose_mul_self m) A
@[simp, grind =] theorem frobNorm_weaverMatrix_transpose_mul {m : ℕ} {J : Type*} [Fintype J]
    (A : Matrix (Fin m) J ℝ) : frobNorm ((weaverMatrix m)ᵀ * A) = frobNorm A :=
  frobNorm_mul_of_transpose_mul_self
    (by rw [transpose_transpose, weaverMatrix_mul_transpose_self]) A
@[simp, grind =] theorem frobNorm_mul_weaverMatrix {I : Type*} [Fintype I] {n : ℕ}
    (A : Matrix I (Fin n) ℝ) : frobNorm (A * weaverMatrix n) = frobNorm A := by
  simpa only [transpose_transpose] using
    frobNorm_mul_transpose_of_transpose_mul_self (Q := (weaverMatrix n)ᵀ)
      (by rw [transpose_transpose, weaverMatrix_mul_transpose_self]) A
@[simp, grind =] theorem frobNorm_mul_weaverMatrix_transpose {I : Type*} [Fintype I] {n : ℕ}
    (A : Matrix I (Fin n) ℝ) : frobNorm (A * (weaverMatrix n)ᵀ) = frobNorm A :=
  frobNorm_mul_transpose_of_transpose_mul_self (weaverMatrix_transpose_mul_self n) A
@[simp, grind =] theorem spectralNorm_weaverMatrix_mul {m : ℕ} {J : Type*} [Fintype J]
    (A : Matrix (Fin m) J ℝ) : spectralNorm (weaverMatrix m * A) = spectralNorm A :=
  spectralNorm_mul_of_transpose_mul_self (weaverMatrix_transpose_mul_self m) A
@[simp, grind =] theorem spectralNorm_weaverMatrix_transpose_mul {m : ℕ} {J : Type*} [Fintype J]
    (A : Matrix (Fin m) J ℝ) : spectralNorm ((weaverMatrix m)ᵀ * A) = spectralNorm A :=
  spectralNorm_mul_of_transpose_mul_self
    (by rw [transpose_transpose, weaverMatrix_mul_transpose_self]) A
@[simp, grind =] theorem spectralNorm_mul_weaverMatrix {I : Type*} [Fintype I] {n : ℕ}
    (A : Matrix I (Fin n) ℝ) : spectralNorm (A * weaverMatrix n) = spectralNorm A := by
  simpa only [transpose_transpose] using
    spectralNorm_mul_transpose_of_transpose_mul_self (Q := (weaverMatrix n)ᵀ)
      (by rw [transpose_transpose, weaverMatrix_mul_transpose_self]) A
@[simp, grind =] theorem spectralNorm_mul_weaverMatrix_transpose {I : Type*} [Fintype I] {n : ℕ}
    (A : Matrix I (Fin n) ℝ) : spectralNorm (A * (weaverMatrix n)ᵀ) = spectralNorm A :=
  spectralNorm_mul_transpose_of_transpose_mul_self (weaverMatrix_transpose_mul_self n) A

/-- Exact diagonalization of `revIdent m` by `weaverMatrix m` into `+1` on `Fin (halfUp m)` and
`-1` on `Fin (halfDown m)`. -/
theorem weaverMatrix_transpose_mul_revIdent_mul (m : ℕ) :
    (weaverMatrix m)ᵀ * revIdent m * weaverMatrix m =
      diagonal (fun j : Fin m ↦ if (j : ℕ) < halfUp m then 1 else -1) := by
  have hR : revIdent m * weaverMatrix m =
      weaverMatrix m * diagonal (fun j : Fin m ↦ if (j : ℕ) < halfUp m then 1 else -1) := by
    ext i k; rw [mul_diagonal]
    by_cases hk : (k : ℕ) < halfUp m
    · have hcol : (revIdent m * weaverMatrix m) i k = (revIdent m * weaverSym m) i ⟨k, hk⟩ := by
        simp [Matrix.mul_apply, hk]
      rw [hcol, revIdent_mul_weaverSym]; simp [hk]
    · let jk : Fin (halfDown m) :=
        ⟨(k : ℕ) - halfUp m, by have := k.isLt; have := halfUp_add_halfDown m; omega⟩
      have hcol : (revIdent m * weaverMatrix m) i k = (revIdent m * weaverSkew m) i jk := by
        simp [Matrix.mul_apply, hk, jk]
      rw [hcol, revIdent_mul_weaverSkew]; simp [hk, jk]
  rw [Matrix.mul_assoc, hR, ← Matrix.mul_assoc, weaverMatrix_transpose_mul_self, Matrix.one_mul]
end WeaverMatrix

/-! ### 2. Weaver block-diagonal correspondence -/
section WeaverBlockCorrespondence
/-- Symmetric (`+1`-eigenspace) Weaver block `S_mᵀ * A * S_n` of `A : Matrix (Fin m) (Fin n) ℝ`. -/
noncomputable def weaverBlock1 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin (halfUp m)) (Fin (halfUp n)) ℝ := (weaverSym m)ᵀ * A * weaverSym n
/-- Skew (`-1`-eigenspace) Weaver block `K_mᵀ * A * K_n` of `A : Matrix (Fin m) (Fin n) ℝ`. -/
noncomputable def weaverBlock2 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin (halfDown m)) (Fin (halfDown n)) ℝ := (weaverSkew m)ᵀ * A * weaverSkew n
/-- Reconstructs an `m × n` centrosymmetric matrix `S_m * B₁ * S_nᵀ + K_m * B₂ * K_nᵀ` from its
symmetric and skew Weaver blocks `B₁` and `B₂`. -/
noncomputable def fromWeaverBlocks {m n : ℕ}
    (B₁ : Matrix (Fin (halfUp m)) (Fin (halfUp n)) ℝ)
    (B₂ : Matrix (Fin (halfDown m)) (Fin (halfDown n)) ℝ) : Matrix (Fin m) (Fin n) ℝ :=
  weaverSym m * B₁ * (weaverSym n)ᵀ + weaverSkew m * B₂ * (weaverSkew n)ᵀ
theorem weaverBlock1_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    weaverBlock1 A = (weaverSym m)ᵀ * A * weaverSym n := by rfl
theorem weaverBlock2_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    weaverBlock2 A = (weaverSkew m)ᵀ * A * weaverSkew n := by rfl
theorem fromWeaverBlocks_def {m n : ℕ}
    (B₁ : Matrix (Fin (halfUp m)) (Fin (halfUp n)) ℝ)
    (B₂ : Matrix (Fin (halfDown m)) (Fin (halfDown n)) ℝ) :
    fromWeaverBlocks B₁ B₂ =
      weaverSym m * B₁ * (weaverSym n)ᵀ + weaverSkew m * B₂ * (weaverSkew n)ᵀ := by rfl
/-- Vanishing of the `(+1, -1)` cross Weaver block for centrosymmetric matrices. -/
theorem IsCentrosymmetric.weaverSym_transpose_mul_weaverSkew {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsCentrosymmetric A) :
    (weaverSym m)ᵀ * A * weaverSkew n = 0 := by
  have h : (weaverSym m)ᵀ * A * weaverSkew n = -((weaverSym m)ᵀ * A * weaverSkew n) := by
    calc (weaverSym m)ᵀ * A * weaverSkew n
        = (revIdent m * weaverSym m)ᵀ * A * weaverSkew n := by rw [revIdent_mul_weaverSym]
      _ = (weaverSym m)ᵀ * A * (revIdent n * weaverSkew n) := by
          rw [transpose_mul, revIdent_transpose, Matrix.mul_assoc (weaverSym m)ᵀ (revIdent m) A,
            hA.revIdent_mul]; simp only [Matrix.mul_assoc]
      _ = -((weaverSym m)ᵀ * A * weaverSkew n) := by rw [revIdent_mul_weaverSkew, Matrix.mul_neg]
  ext i j; have hij := congrFun (congrFun h i) j
  simp only [Matrix.neg_apply, Matrix.zero_apply] at hij ⊢; linarith
/-- Vanishing of the `(-1, +1)` cross Weaver block for centrosymmetric matrices. -/
theorem IsCentrosymmetric.weaverSkew_transpose_mul_weaverSym {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : IsCentrosymmetric A) :
    (weaverSkew m)ᵀ * A * weaverSym n = 0 := by
  simpa only [transpose_mul, transpose_transpose, transpose_zero, Matrix.mul_assoc] using
    congrArg Matrix.transpose hA.transpose.weaverSym_transpose_mul_weaverSkew

/-- Every matrix reconstructed via `fromWeaverBlocks` is centrosymmetric. -/
theorem isCentrosymmetric_fromWeaverBlocks {m n : ℕ}
    (B₁ : Matrix (Fin (halfUp m)) (Fin (halfUp n)) ℝ)
    (B₂ : Matrix (Fin (halfDown m)) (Fin (halfDown n)) ℝ) :
    IsCentrosymmetric (fromWeaverBlocks B₁ B₂) := by
  have hS : ∀ k, (weaverSym k)ᵀ * revIdent k = (weaverSym k)ᵀ := fun k ↦ by
    simpa only [transpose_mul, revIdent_transpose] using
      congrArg Matrix.transpose (revIdent_mul_weaverSym k)
  have hK : ∀ k, (weaverSkew k)ᵀ * revIdent k = -(weaverSkew k)ᵀ := fun k ↦ by
    simpa only [transpose_mul, revIdent_transpose, transpose_neg] using
      congrArg Matrix.transpose (revIdent_mul_weaverSkew k)
  rw [isCentrosymmetric_def, fromWeaverBlocks_def, Matrix.mul_add, Matrix.add_mul]; congr 1
  · calc revIdent m * (weaverSym m * B₁ * (weaverSym n)ᵀ) * revIdent n
        = (revIdent m * weaverSym m) * B₁ * ((weaverSym n)ᵀ * revIdent n) := by
          simp only [Matrix.mul_assoc]
      _ = weaverSym m * B₁ * (weaverSym n)ᵀ := by rw [revIdent_mul_weaverSym, hS]
  · calc revIdent m * (weaverSkew m * B₂ * (weaverSkew n)ᵀ) * revIdent n
        = (revIdent m * weaverSkew m) * B₂ * ((weaverSkew n)ᵀ * revIdent n) := by
          simp only [Matrix.mul_assoc]
      _ = weaverSkew m * B₂ * (weaverSkew n)ᵀ := by
          rw [revIdent_mul_weaverSkew, hK, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

@[simp, grind =] theorem weaverBlock1_fromWeaverBlocks {m n : ℕ}
    (B₁ : Matrix (Fin (halfUp m)) (Fin (halfUp n)) ℝ)
    (B₂ : Matrix (Fin (halfDown m)) (Fin (halfDown n)) ℝ) :
    weaverBlock1 (fromWeaverBlocks B₁ B₂) = B₁ := by
  rw [weaverBlock1_def, fromWeaverBlocks_def, Matrix.mul_add, Matrix.add_mul]
  have h1 : (weaverSym m)ᵀ * (weaverSym m * B₁ * (weaverSym n)ᵀ) * weaverSym n = B₁ := by
    calc (weaverSym m)ᵀ * (weaverSym m * B₁ * (weaverSym n)ᵀ) * weaverSym n
        = ((weaverSym m)ᵀ * weaverSym m) * B₁ * ((weaverSym n)ᵀ * weaverSym n) := by
          simp only [Matrix.mul_assoc]
      _ = B₁ := by rw [weaverSym_transpose_mul_self, weaverSym_transpose_mul_self,
          Matrix.one_mul, Matrix.mul_one]
  have h2 : (weaverSym m)ᵀ * (weaverSkew m * B₂ * (weaverSkew n)ᵀ) * weaverSym n = 0 := by
    calc (weaverSym m)ᵀ * (weaverSkew m * B₂ * (weaverSkew n)ᵀ) * weaverSym n
        = ((weaverSym m)ᵀ * weaverSkew m) * B₂ * ((weaverSkew n)ᵀ * weaverSym n) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [weaverSym_transpose_mul_weaverSkew, Matrix.zero_mul, Matrix.zero_mul]
  rw [h1, h2, add_zero]

@[simp, grind =] theorem weaverBlock2_fromWeaverBlocks {m n : ℕ}
    (B₁ : Matrix (Fin (halfUp m)) (Fin (halfUp n)) ℝ)
    (B₂ : Matrix (Fin (halfDown m)) (Fin (halfDown n)) ℝ) :
    weaverBlock2 (fromWeaverBlocks B₁ B₂) = B₂ := by
  rw [weaverBlock2_def, fromWeaverBlocks_def, Matrix.mul_add, Matrix.add_mul]
  have h1 : (weaverSkew m)ᵀ * (weaverSym m * B₁ * (weaverSym n)ᵀ) * weaverSkew n = 0 := by
    calc (weaverSkew m)ᵀ * (weaverSym m * B₁ * (weaverSym n)ᵀ) * weaverSkew n
        = ((weaverSkew m)ᵀ * weaverSym m) * B₁ * ((weaverSym n)ᵀ * weaverSkew n) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [weaverSkew_transpose_mul_weaverSym, Matrix.zero_mul, Matrix.zero_mul]
  have h2 : (weaverSkew m)ᵀ * (weaverSkew m * B₂ * (weaverSkew n)ᵀ) * weaverSkew n = B₂ := by
    calc (weaverSkew m)ᵀ * (weaverSkew m * B₂ * (weaverSkew n)ᵀ) * weaverSkew n
        = ((weaverSkew m)ᵀ * weaverSkew m) * B₂ * ((weaverSkew n)ᵀ * weaverSkew n) := by
          simp only [Matrix.mul_assoc]
      _ = B₂ := by rw [weaverSkew_transpose_mul_self, weaverSkew_transpose_mul_self,
          Matrix.one_mul, Matrix.mul_one]
  rw [h1, h2, zero_add]

/-- Every centrosymmetric matrix equals `fromWeaverBlocks (weaverBlock1 A) (weaverBlock2 A)`. -/
theorem IsCentrosymmetric.eq_fromWeaverBlocks {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsCentrosymmetric A) : A = fromWeaverBlocks (weaverBlock1 A) (weaverBlock2 A) := by
  have h1 : weaverSym m * weaverBlock1 A * (weaverSym n)ᵀ = weaverSym m * (weaverSym m)ᵀ * A := by
    calc weaverSym m * ((weaverSym m)ᵀ * A * weaverSym n) * (weaverSym n)ᵀ
        = weaverSym m * ((weaverSym m)ᵀ * A * weaverSym n) * (weaverSym n)ᵀ +
          weaverSym m * ((weaverSym m)ᵀ * A * weaverSkew n) * (weaverSkew n)ᵀ := by
          rw [hA.weaverSym_transpose_mul_weaverSkew, Matrix.mul_zero, Matrix.zero_mul, add_zero]
      _ = weaverSym m * (weaverSym m)ᵀ * A *
          (weaverSym n * (weaverSym n)ᵀ + weaverSkew n * (weaverSkew n)ᵀ) := by
          simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = weaverSym m * (weaverSym m)ᵀ * A := by
          rw [weaverSym_mul_transpose_add_weaverSkew_mul_transpose, Matrix.mul_one]
  have h2 : weaverSkew m * weaverBlock2 A * (weaverSkew n)ᵀ =
      weaverSkew m * (weaverSkew m)ᵀ * A := by
    calc weaverSkew m * ((weaverSkew m)ᵀ * A * weaverSkew n) * (weaverSkew n)ᵀ
        = weaverSkew m * ((weaverSkew m)ᵀ * A * weaverSym n) * (weaverSym n)ᵀ +
          weaverSkew m * ((weaverSkew m)ᵀ * A * weaverSkew n) * (weaverSkew n)ᵀ := by
          rw [hA.weaverSkew_transpose_mul_weaverSym, Matrix.mul_zero, Matrix.zero_mul, zero_add]
      _ = weaverSkew m * (weaverSkew m)ᵀ * A *
          (weaverSym n * (weaverSym n)ᵀ + weaverSkew n * (weaverSkew n)ᵀ) := by
          simp only [Matrix.mul_add, Matrix.mul_assoc]
      _ = weaverSkew m * (weaverSkew m)ᵀ * A := by
          rw [weaverSym_mul_transpose_add_weaverSkew_mul_transpose, Matrix.mul_one]
  rw [fromWeaverBlocks_def, h1, h2, ← Matrix.add_mul,
    weaverSym_mul_transpose_add_weaverSkew_mul_transpose, Matrix.one_mul]

/-- **Weaver block-diagonal characterization of centrosymmetric matrices**: `A` is centrosymmetric
if and only if `A = fromWeaverBlocks (weaverBlock1 A) (weaverBlock2 A)`. -/
theorem isCentrosymmetric_iff_eq_fromWeaverBlocks {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} :
    IsCentrosymmetric A ↔ A = fromWeaverBlocks (weaverBlock1 A) (weaverBlock2 A) :=
  ⟨IsCentrosymmetric.eq_fromWeaverBlocks, fun h ↦ h.symm ▸ isCentrosymmetric_fromWeaverBlocks _ _⟩

@[simp, grind =] theorem weaverBlock1_zero {m n : ℕ} :
    weaverBlock1 (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by simp [weaverBlock1_def]
@[simp, grind =] theorem weaverBlock2_zero {m n : ℕ} :
    weaverBlock2 (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by simp [weaverBlock2_def]
@[simp, grind =] theorem fromWeaverBlocks_zero {m n : ℕ} :
    fromWeaverBlocks (0 : Matrix (Fin (halfUp m)) (Fin (halfUp n)) ℝ)
      (0 : Matrix (Fin (halfDown m)) (Fin (halfDown n)) ℝ) = 0 := by simp [fromWeaverBlocks_def]
@[simp, grind =] theorem weaverBlock1_one {n : ℕ} :
    weaverBlock1 (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by simp [weaverBlock1_def]
@[simp, grind =] theorem weaverBlock2_one {n : ℕ} :
    weaverBlock2 (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by simp [weaverBlock2_def]
@[simp, grind =] theorem fromWeaverBlocks_one {n : ℕ} :
    fromWeaverBlocks (1 : Matrix (Fin (halfUp n)) (Fin (halfUp n)) ℝ)
      (1 : Matrix (Fin (halfDown n)) (Fin (halfDown n)) ℝ) = 1 := by simp [fromWeaverBlocks_def]
@[simp, grind =] theorem weaverBlock1_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    weaverBlock1 (A + B) = weaverBlock1 A + weaverBlock1 B := by
  simp [weaverBlock1_def, Matrix.mul_add, Matrix.add_mul]
@[simp, grind =] theorem weaverBlock2_add {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    weaverBlock2 (A + B) = weaverBlock2 A + weaverBlock2 B := by
  simp [weaverBlock2_def, Matrix.mul_add, Matrix.add_mul]
theorem fromWeaverBlocks_add {m n : ℕ}
    (A₁ B₁ : Matrix (Fin (halfUp m)) (Fin (halfUp n)) ℝ)
    (A₂ B₂ : Matrix (Fin (halfDown m)) (Fin (halfDown n)) ℝ) :
    fromWeaverBlocks (A₁ + B₁) (A₂ + B₂) = fromWeaverBlocks A₁ A₂ + fromWeaverBlocks B₁ B₂ := by
  simp only [fromWeaverBlocks_def, Matrix.mul_add, Matrix.add_mul]; abel
@[simp, grind =] theorem weaverBlock1_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    weaverBlock1 (-A) = -weaverBlock1 A := by simp [weaverBlock1_def]
@[simp, grind =] theorem weaverBlock2_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    weaverBlock2 (-A) = -weaverBlock2 A := by simp [weaverBlock2_def]
@[simp, grind =] theorem weaverBlock1_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    weaverBlock1 (A - B) = weaverBlock1 A - weaverBlock1 B := by
  simp [weaverBlock1_def, Matrix.mul_sub, Matrix.sub_mul]
@[simp, grind =] theorem weaverBlock2_sub {m n : ℕ} (A B : Matrix (Fin m) (Fin n) ℝ) :
    weaverBlock2 (A - B) = weaverBlock2 A - weaverBlock2 B := by
  simp [weaverBlock2_def, Matrix.mul_sub, Matrix.sub_mul]
theorem fromWeaverBlocks_sub {m n : ℕ}
    (A₁ B₁ : Matrix (Fin (halfUp m)) (Fin (halfUp n)) ℝ)
    (A₂ B₂ : Matrix (Fin (halfDown m)) (Fin (halfDown n)) ℝ) :
    fromWeaverBlocks (A₁ - B₁) (A₂ - B₂) = fromWeaverBlocks A₁ A₂ - fromWeaverBlocks B₁ B₂ := by
  simp only [fromWeaverBlocks_def, Matrix.mul_sub, Matrix.sub_mul]; abel
@[simp, grind =] theorem weaverBlock1_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    weaverBlock1 Aᵀ = (weaverBlock1 A)ᵀ := by
  simp [weaverBlock1_def, transpose_mul, Matrix.mul_assoc]
@[simp, grind =] theorem weaverBlock2_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    weaverBlock2 Aᵀ = (weaverBlock2 A)ᵀ := by
  simp [weaverBlock2_def, transpose_mul, Matrix.mul_assoc]
@[simp, grind =] theorem fromWeaverBlocks_transpose {m n : ℕ}
    (B₁ : Matrix (Fin (halfUp m)) (Fin (halfUp n)) ℝ)
    (B₂ : Matrix (Fin (halfDown m)) (Fin (halfDown n)) ℝ) :
    (fromWeaverBlocks B₁ B₂)ᵀ = fromWeaverBlocks B₁ᵀ B₂ᵀ := by
  simp [fromWeaverBlocks_def, transpose_add, transpose_mul, Matrix.mul_assoc]

/-- Blockwise multiplication law for `fromWeaverBlocks`. -/
theorem fromWeaverBlocks_mul {m n p : ℕ}
    (A₁ : Matrix (Fin (halfUp m)) (Fin (halfUp n)) ℝ)
    (A₂ : Matrix (Fin (halfDown m)) (Fin (halfDown n)) ℝ)
    (B₁ : Matrix (Fin (halfUp n)) (Fin (halfUp p)) ℝ)
    (B₂ : Matrix (Fin (halfDown n)) (Fin (halfDown p)) ℝ) :
    fromWeaverBlocks A₁ A₂ * fromWeaverBlocks B₁ B₂ = fromWeaverBlocks (A₁ * B₁) (A₂ * B₂) := by
  rw [fromWeaverBlocks_def, fromWeaverBlocks_def, fromWeaverBlocks_def,
    Matrix.add_mul, Matrix.mul_add, Matrix.mul_add]
  have h11 : (weaverSym m * A₁ * (weaverSym n)ᵀ) * (weaverSym n * B₁ * (weaverSym p)ᵀ) =
      weaverSym m * (A₁ * B₁) * (weaverSym p)ᵀ := by
    calc (weaverSym m * A₁ * (weaverSym n)ᵀ) * (weaverSym n * B₁ * (weaverSym p)ᵀ)
        = weaverSym m * A₁ * ((weaverSym n)ᵀ * weaverSym n) * B₁ * (weaverSym p)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = weaverSym m * (A₁ * B₁) * (weaverSym p)ᵀ := by
          rw [weaverSym_transpose_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  have h12 : (weaverSym m * A₁ * (weaverSym n)ᵀ) * (weaverSkew n * B₂ * (weaverSkew p)ᵀ) = 0 := by
    calc (weaverSym m * A₁ * (weaverSym n)ᵀ) * (weaverSkew n * B₂ * (weaverSkew p)ᵀ)
        = weaverSym m * A₁ * ((weaverSym n)ᵀ * weaverSkew n) * B₂ * (weaverSkew p)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [weaverSym_transpose_mul_weaverSkew, Matrix.mul_zero, Matrix.zero_mul,
          Matrix.zero_mul]
  have h21 : (weaverSkew m * A₂ * (weaverSkew n)ᵀ) * (weaverSym n * B₁ * (weaverSym p)ᵀ) = 0 := by
    calc (weaverSkew m * A₂ * (weaverSkew n)ᵀ) * (weaverSym n * B₁ * (weaverSym p)ᵀ)
        = weaverSkew m * A₂ * ((weaverSkew n)ᵀ * weaverSym n) * B₁ * (weaverSym p)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [weaverSkew_transpose_mul_weaverSym, Matrix.mul_zero, Matrix.zero_mul,
          Matrix.zero_mul]
  have h22 : (weaverSkew m * A₂ * (weaverSkew n)ᵀ) * (weaverSkew n * B₂ * (weaverSkew p)ᵀ) =
      weaverSkew m * (A₂ * B₂) * (weaverSkew p)ᵀ := by
    calc (weaverSkew m * A₂ * (weaverSkew n)ᵀ) * (weaverSkew n * B₂ * (weaverSkew p)ᵀ)
        = weaverSkew m * A₂ * ((weaverSkew n)ᵀ * weaverSkew n) * B₂ * (weaverSkew p)ᵀ := by
          simp only [Matrix.mul_assoc]
      _ = weaverSkew m * (A₂ * B₂) * (weaverSkew p)ᵀ := by
          rw [weaverSkew_transpose_mul_self, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [h11, h12, h21, h22, add_zero, zero_add]

/-- Functoriality of `weaverBlock1` on products of centrosymmetric matrices. -/
theorem IsCentrosymmetric.weaverBlock1_mul {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    (hA : IsCentrosymmetric A) (hB : IsCentrosymmetric B) :
    weaverBlock1 (A * B) = weaverBlock1 A * weaverBlock1 B := by
  conv_lhs => rw [hA.eq_fromWeaverBlocks, hB.eq_fromWeaverBlocks, fromWeaverBlocks_mul,
    weaverBlock1_fromWeaverBlocks]
/-- Functoriality of `weaverBlock2` on products of centrosymmetric matrices. -/
theorem IsCentrosymmetric.weaverBlock2_mul {m n p : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    (hA : IsCentrosymmetric A) (hB : IsCentrosymmetric B) :
    weaverBlock2 (A * B) = weaverBlock2 A * weaverBlock2 B := by
  conv_lhs => rw [hA.eq_fromWeaverBlocks, hB.eq_fromWeaverBlocks, fromWeaverBlocks_mul,
    weaverBlock2_fromWeaverBlocks]

/-- Nonsingularity characterization via Weaver blocks: `fromWeaverBlocks B₁ B₂` is a unit if and
only if both `B₁` and `B₂` are units. -/
theorem isUnit_fromWeaverBlocks_iff {n : ℕ}
    {B₁ : Matrix (Fin (halfUp n)) (Fin (halfUp n)) ℝ}
    {B₂ : Matrix (Fin (halfDown n)) (Fin (halfDown n)) ℝ} :
    IsUnit (fromWeaverBlocks B₁ B₂) ↔ IsUnit B₁ ∧ IsUnit B₂ := by
  refine ⟨fun hU ↦ ?_, fun ⟨h₁, h₂⟩ ↦ ?_⟩
  · let M := fromWeaverBlocks B₁ B₂
    have hMC : IsCentrosymmetric M := isCentrosymmetric_fromWeaverBlocks B₁ B₂
    have hmul : M * M⁻¹ = 1 := M.mul_nonsing_inv (M.isUnit_iff_isUnit_det.mp hU)
    have hb1 : B₁ * weaverBlock1 M⁻¹ = 1 := by
      simpa only [M, weaverBlock1_fromWeaverBlocks, weaverBlock1_one] using
        (hMC.weaverBlock1_mul hMC.inv).symm.trans (congrArg weaverBlock1 hmul)
    have hb2 : B₂ * weaverBlock2 M⁻¹ = 1 := by
      simpa only [M, weaverBlock2_fromWeaverBlocks, weaverBlock2_one] using
        (hMC.weaverBlock2_mul hMC.inv).symm.trans (congrArg weaverBlock2 hmul)
    exact ⟨isUnit_iff_exists_inv.mpr ⟨_, hb1⟩, isUnit_iff_exists_inv.mpr ⟨_, hb2⟩⟩
  · refine isUnit_iff_exists_inv.mpr ⟨fromWeaverBlocks B₁⁻¹ B₂⁻¹, ?_⟩
    rw [fromWeaverBlocks_mul, B₁.mul_nonsing_inv (B₁.isUnit_iff_isUnit_det.mp h₁),
      B₂.mul_nonsing_inv (B₂.isUnit_iff_isUnit_det.mp h₂), fromWeaverBlocks_one]
/-- Inverse law `(fromWeaverBlocks B₁ B₂)⁻¹ = fromWeaverBlocks B₁⁻¹ B₂⁻¹` when `IsUnit B₁` and
`IsUnit B₂`. -/
theorem fromWeaverBlocks_inv_of_isUnit {n : ℕ}
    {B₁ : Matrix (Fin (halfUp n)) (Fin (halfUp n)) ℝ}
    {B₂ : Matrix (Fin (halfDown n)) (Fin (halfDown n)) ℝ} (h₁ : IsUnit B₁) (h₂ : IsUnit B₂) :
    (fromWeaverBlocks B₁ B₂)⁻¹ = fromWeaverBlocks B₁⁻¹ B₂⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [fromWeaverBlocks_mul, B₁.mul_nonsing_inv (B₁.isUnit_iff_isUnit_det.mp h₁),
    B₂.mul_nonsing_inv (B₂.isUnit_iff_isUnit_det.mp h₂), fromWeaverBlocks_one]
/-- Functoriality of `weaverBlock1` and `weaverBlock2` under nonsingular matrix inversion. -/
theorem IsCentrosymmetric.weaverBlocks_inv {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsCentrosymmetric X) (hU : IsUnit X) :
    weaverBlock1 X⁻¹ = (weaverBlock1 X)⁻¹ ∧ weaverBlock2 X⁻¹ = (weaverBlock2 X)⁻¹ := by
  obtain ⟨h₁, h₂⟩ := isUnit_fromWeaverBlocks_iff.mp (hX.eq_fromWeaverBlocks ▸ hU)
  have hinv : X⁻¹ = fromWeaverBlocks (weaverBlock1 X)⁻¹ (weaverBlock2 X)⁻¹ := by
    conv_lhs => rw [hX.eq_fromWeaverBlocks, fromWeaverBlocks_inv_of_isUnit h₁ h₂]
  rw [hinv, weaverBlock1_fromWeaverBlocks, weaverBlock2_fromWeaverBlocks]; exact ⟨rfl, rfl⟩

/-! #### Weaver characterization of `IsPerplecticCols`, `IsXMatrix`, and cone-diagonal conditions -/

/-- **Weaver characterization of column-perplectic matrices**: `Q` has perplectic orthogonal
columns if and only if `Q` is centrosymmetric and both `weaverBlock1 Q` and `weaverBlock2 Q` have
orthonormal (`IsUnitaryCols`) columns. -/
theorem isPerplecticCols_iff_weaverBlocks {m n : ℕ} {Q : Matrix (Fin m) (Fin n) ℝ} :
    IsPerplecticCols Q ↔
      IsCentrosymmetric Q ∧ (weaverBlock1 Q).IsUnitaryCols ∧ (weaverBlock2 Q).IsUnitaryCols := by
  rw [isPerplecticCols_iff_centrosymmetric_and_orthogonalCols, isUnitaryCols_iff, isUnitaryCols_iff,
    conjTranspose_eq_transpose_of_trivial, conjTranspose_eq_transpose_of_trivial]
  refine ⟨fun ⟨hC, hO⟩ ↦ ⟨hC, ?_, ?_⟩, fun ⟨hC, h1, h2⟩ ↦ ⟨hC, ?_⟩⟩
  · rw [← weaverBlock1_transpose, ← hC.transpose.weaverBlock1_mul hC, hO, weaverBlock1_one]
  · rw [← weaverBlock2_transpose, ← hC.transpose.weaverBlock2_mul hC, hO, weaverBlock2_one]
  · calc Qᵀ * Q
        = (fromWeaverBlocks (weaverBlock1 Q) (weaverBlock2 Q))ᵀ *
            fromWeaverBlocks (weaverBlock1 Q) (weaverBlock2 Q) := by
          conv_lhs => rw [hC.eq_fromWeaverBlocks]
      _ = 1 := by
          rw [fromWeaverBlocks_transpose, fromWeaverBlocks_mul, h1, h2, fromWeaverBlocks_one]

lemma fromWeaverBlocks_apply_eq_zero_of_coneDepth_lt {m n : ℕ}
    {R₁ : Matrix (Fin (halfUp m)) (Fin (halfUp n)) ℝ}
    {R₂ : Matrix (Fin (halfDown m)) (Fin (halfDown n)) ℝ}
    (h₁ : R₁.IsUpperTrapezoidal) (h₂ : R₂.IsUpperTrapezoidal)
    {i : Fin m} {j : Fin n} (hij : coneDepth j < coneDepth i) :
    fromWeaverBlocks R₁ R₂ i j = 0 := by
  rw [fromWeaverBlocks_def, Matrix.add_apply]
  have hs1 : (weaverSym m * R₁ * (weaverSym n)ᵀ) i j = 0 := by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]; refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [transpose_apply, weaverSym_apply, weaverSym_apply]
    by_cases hip : coneDepth i = (p : ℕ)
    · by_cases hjq : coneDepth j = (q : ℕ)
      · rw [isUpperTrapezoidal_iff.mp h₁ p q (by rw [← hjq, ← hip]; exact hij), mul_zero, zero_mul]
      · simp [hjq]
    · simp [hip]
  have hs2 : (weaverSkew m * R₂ * (weaverSkew n)ᵀ) i j = 0 := by
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun q _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]; refine Finset.sum_eq_zero fun p _ ↦ ?_
    rw [transpose_apply, weaverSkew_apply, weaverSkew_apply]
    by_cases hip : coneDepth i = (p : ℕ)
    · by_cases hjq : coneDepth j = (q : ℕ)
      · rw [isUpperTrapezoidal_iff.mp h₂ p q (by rw [← hjq, ← hip]; exact hij), mul_zero, zero_mul]
      · simp [hjq]
    · simp [hip]
  rw [hs1, hs2, add_zero]

/-- **Weaver characterization of `X`-type matrices**: `X` is an `X`-type matrix if and only if `X`
is centrosymmetric and both `weaverBlock1 X` and `weaverBlock2 X` are upper triangular. -/
theorem isXMatrix_iff_weaverBlocks {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ} :
    IsXMatrix X ↔ IsCentrosymmetric X ∧
      (weaverBlock1 X).IsUpperTriangular ∧ (weaverBlock2 X).IsUpperTriangular := by
  rw [isXMatrix_def, isDoubleCone_def]
  refine ⟨fun ⟨hC, hD⟩ ↦ ⟨hC, ?_, ?_⟩, fun ⟨hC, h1, h2⟩ ↦ ⟨hC, fun i j hij ↦ ?_⟩⟩
  · intro p q hqp; rw [weaverBlock1_def, Matrix.mul_apply]; refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [transpose_apply, weaverSym_apply, weaverSym_apply]
    by_cases hip : coneDepth i = (p : ℕ) <;> [skip; simp [hip]]
    by_cases hrq : coneDepth r = (q : ℕ) <;>
      [rw [hD i r (by rw [hrq, hip]; exact hqp), mul_zero, zero_mul]; simp [hrq]]
  · intro p q hqp; rw [weaverBlock2_def, Matrix.mul_apply]; refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [Matrix.mul_apply, Finset.sum_mul]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [transpose_apply, weaverSkew_apply, weaverSkew_apply]
    by_cases hip : coneDepth i = (p : ℕ) <;> [skip; simp [hip]]
    by_cases hrq : coneDepth r = (q : ℕ) <;>
      [rw [hD i r (by rw [hrq, hip]; exact hqp), mul_zero, zero_mul]; simp [hrq]]
  · rw [hC.eq_fromWeaverBlocks]
    exact fromWeaverBlocks_apply_eq_zero_of_coneDepth_lt
      (isUpperTrapezoidal_iff_isUpperTriangular.mpr h1)
      (isUpperTrapezoidal_iff_isUpperTriangular.mpr h2) hij

private lemma quadForm_pair_support {n : ℕ} (X : Matrix (Fin n) (Fin n) ℝ) (w : Fin n → ℝ)
    {a : Fin n} (ha_ne : a ≠ a.rev)
    (hsup : ∀ r : Fin n, r ∉ ({a, a.rev} : Finset (Fin n)) → w r = 0) :
    (∑ r : Fin n, (∑ i : Fin n, w i * X i r) * w r) =
      (w a * X a a + w a.rev * X a.rev a) * w a +
        (w a * X a a.rev + w a.rev * X a.rev a.rev) * w a.rev := by
  rw [← Finset.sum_subset (Finset.subset_univ ({a, a.rev} : Finset (Fin n)))
      (fun r _ hr ↦ by rw [hsup r hr, mul_zero]), Finset.sum_pair ha_ne]
  rw [← Finset.sum_subset (Finset.subset_univ ({a, a.rev} : Finset (Fin n)))
      (fun i _ hi ↦ by rw [hsup i hi, zero_mul]),
    ← Finset.sum_subset (Finset.subset_univ ({a, a.rev} : Finset (Fin n)))
      (fun i _ hi ↦ by rw [hsup i hi, zero_mul]),
    Finset.sum_pair ha_ne, Finset.sum_pair ha_ne]

/-- Explicit diagonal entries of `weaverBlock1 X` for any centrosymmetric `X`. -/
theorem IsCentrosymmetric.weaverBlock1_diag {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsCentrosymmetric X) (p : Fin (halfUp n)) :
    weaverBlock1 X p p =
      let a : Fin n := ⟨(p : ℕ), lt_of_lt_of_le p.isLt (by rw [halfUp_def]; omega)⟩
      if (p : ℕ) < halfDown n then X a a + X a a.rev else X a a := by
  dsimp only; let a : Fin n := ⟨(p : ℕ), lt_of_lt_of_le p.isLt (by rw [halfUp_def]; omega)⟩
  have hC := isCentrosymmetric_iff_apply.mp hX
  have hp_lt_up : (p : ℕ) < n - n / 2 := p.isLt
  have ha_depth : coneDepth a = (p : ℕ) := by
    rw [coneDepth_def, Fin.val_rev]; change min (p : ℕ) (n - ((p : ℕ) + 1)) = (p : ℕ); omega
  by_cases hp_down : (p : ℕ) < halfDown n
  · simp only [hp_down, ↓reduceIte]
    have ha_ne : a ≠ a.rev := (coneDepth_lt_halfDown_iff a).mp (ha_depth.symm ▸ hp_down)
    have hsup : ∀ r : Fin n, r ∉ ({a, a.rev} : Finset (Fin n)) → weaverSym n r p = 0 := by
      intro r hr; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
      have hne_d : coneDepth r ≠ (p : ℕ) := fun hd ↦
        ((coneDepth_eq_iff r a).mp (hd.trans ha_depth.symm)).elim hr.1 hr.2
      simp [weaverSym_apply, hne_d]
    rw [weaverBlock1_def, Matrix.mul_apply]; simp only [Matrix.mul_apply, transpose_apply]
    rw [quadForm_pair_support X (fun r ↦ weaverSym n r p) ha_ne hsup]
    have har_depth : coneDepth a.rev = (p : ℕ) := (coneDepth_rev a).trans ha_depth
    have hXra : X a.rev a = X a a.rev := by simpa only [Fin.rev_rev] using hC a a.rev
    simp only [weaverSym_apply, ha_depth, har_depth, hp_down, ↓reduceIte, hC a a, hXra]
    linear_combination 2 * (X a a + X a a.rev) * inv_sqrt_two_mul_self
  · simp only [hp_down, ↓reduceIte]
    have ha_mid : a = a.rev :=
      not_ne_iff.mp (mt (coneDepth_lt_halfDown_iff a).mpr (ha_depth.symm ▸ hp_down))
    have hsup : ∀ r : Fin n, r ≠ a → weaverSym n r p = 0 := fun r hr ↦ by
      have hne_d : coneDepth r ≠ (p : ℕ) := fun hd ↦
        ((coneDepth_eq_iff r a).mp (hd.trans ha_depth.symm)).elim hr
          fun h ↦ hr (h.trans ha_mid.symm)
      simp [weaverSym_apply, hne_d]
    rw [weaverBlock1_def, Matrix.mul_apply, Finset.sum_eq_single a
      (fun r _ hr ↦ by rw [hsup r hr, mul_zero]) (fun h ↦ absurd (Finset.mem_univ a) h),
      Matrix.mul_apply, Finset.sum_eq_single a
      (fun i _ hi ↦ by rw [transpose_apply, hsup i hi, zero_mul])
      (fun h ↦ absurd (Finset.mem_univ a) h)]
    simp [weaverSym_apply, ha_depth, hp_down, a]

/-- Explicit diagonal entries of `weaverBlock2 X` for any centrosymmetric `X`. -/
theorem IsCentrosymmetric.weaverBlock2_diag {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsCentrosymmetric X) (p : Fin (halfDown n)) :
    weaverBlock2 X p p =
      let a : Fin n := ⟨(p : ℕ), lt_of_lt_of_le p.isLt (by rw [halfDown_def]; omega)⟩
      X a a - X a a.rev := by
  dsimp only; let a : Fin n := ⟨(p : ℕ), lt_of_lt_of_le p.isLt (by rw [halfDown_def]; omega)⟩
  have hC := isCentrosymmetric_iff_apply.mp hX
  have hp_down : (p : ℕ) < n / 2 := p.isLt
  have ha_depth : coneDepth a = (p : ℕ) := by
    rw [coneDepth_def, Fin.val_rev]; change min (p : ℕ) (n - ((p : ℕ) + 1)) = (p : ℕ); omega
  have ha_ne : a ≠ a.rev := (coneDepth_lt_halfDown_iff a).mp (ha_depth.symm ▸ hp_down)
  have hsup : ∀ r : Fin n, r ∉ ({a, a.rev} : Finset (Fin n)) → weaverSkew n r p = 0 := by
    intro r hr; rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
    have hne_d : coneDepth r ≠ (p : ℕ) := fun hd ↦
      ((coneDepth_eq_iff r a).mp (hd.trans ha_depth.symm)).elim hr.1 hr.2
    simp [weaverSkew_apply, hne_d]
  rw [weaverBlock2_def, Matrix.mul_apply]; simp only [Matrix.mul_apply, transpose_apply]
  rw [quadForm_pair_support X (fun r ↦ weaverSkew n r p) ha_ne hsup]
  have har_depth : coneDepth a.rev = (p : ℕ) := (coneDepth_rev a).trans ha_depth
  have har_ne : (a.rev : ℕ) ≠ (p : ℕ) := fun hr ↦ ha_ne (Fin.ext hr.symm)
  have hXra : X a.rev a = X a a.rev := by simpa only [Fin.rev_rev] using hC a a.rev
  simp only [weaverSkew_apply, ha_depth, har_depth, show (a : ℕ) = (p : ℕ) from rfl, har_ne,
    ↓reduceIte, hC a a, hXra]
  linear_combination 2 * (X a a - X a a.rev) * inv_sqrt_two_mul_self

private lemma hasConeDiag_iff_weaverBlocks_aux {n : ℕ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hX : IsCentrosymmetric X) (P : ℝ → Prop)
    (habs_iff : ∀ u v : ℝ, P (u - |v|) ↔ P (u + v) ∧ P (u - v)) :
    ((∀ i : Fin n, i < i.rev → P (X i i - |X i i.rev|)) ∧ (∀ i : Fin n, i = i.rev → P (X i i))) ↔
      (∀ i : Fin (halfUp n), P (weaverBlock1 X i i)) ∧
        (∀ i : Fin (halfDown n), P (weaverBlock2 X i i)) := by
  refine ⟨fun ⟨hpair, hmid⟩ ↦ ⟨fun p ↦ ?_, fun p ↦ ?_⟩,
    fun ⟨hb1, hb2⟩ ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩⟩
  · rw [hX.weaverBlock1_diag p]; dsimp only
    let a : Fin n := ⟨(p : ℕ), lt_of_lt_of_le p.isLt (by rw [halfUp_def]; omega)⟩
    by_cases hp : (p : ℕ) < halfDown n
    · simp only [hp, ↓reduceIte]
      have ha_lt : a < a.rev := by
        rw [Fin.lt_def, Fin.val_rev]; dsimp [a]; rw [halfDown_def] at hp; omega
      exact ((habs_iff _ _).mp (hpair a ha_lt)).1
    · simp only [hp, ↓reduceIte]
      have ha_eq : a = a.rev := by
        apply Fin.ext; rw [Fin.val_rev]
        have hp_up : (p : ℕ) < n - n / 2 := p.isLt
        have hp' : ¬ ((p : ℕ) < n / 2) := hp
        change (p : ℕ) = n - ((p : ℕ) + 1); omega
      exact hmid a ha_eq
  · rw [hX.weaverBlock2_diag p]; dsimp only
    let a : Fin n := ⟨(p : ℕ), lt_of_lt_of_le p.isLt (by rw [halfDown_def]; omega)⟩
    have ha_lt : a < a.rev := by
      have hp : (p : ℕ) < n / 2 := p.isLt
      rw [Fin.lt_def, Fin.val_rev]; change (p : ℕ) < n - ((p : ℕ) + 1); omega
    exact ((habs_iff _ _).mp (hpair a ha_lt)).2
  · have hi_down : (i : ℕ) < halfDown n := by
      have hi_lt := i.isLt; rw [Fin.lt_def, Fin.val_rev] at hi; rw [halfDown_def]; omega
    let p₁ : Fin (halfUp n) := ⟨(i : ℕ), lt_of_lt_of_le hi_down (halfDown_le_halfUp n)⟩
    let p₂ : Fin (halfDown n) := ⟨(i : ℕ), hi_down⟩
    have h1 := hb1 p₁; have h2 := hb2 p₂
    rw [hX.weaverBlock1_diag p₁] at h1; rw [hX.weaverBlock2_diag p₂] at h2
    simp only [p₁, p₂, hi_down, ↓reduceIte] at h1 h2
    exact (habs_iff _ _).mpr ⟨h1, h2⟩
  · have hv := congrArg Fin.val hi; rw [Fin.val_rev] at hv
    have hi_up : (i : ℕ) < halfUp n := by have := i.isLt; rw [halfUp_def]; omega
    have hi_not_down : ¬ ((i : ℕ) < halfDown n) := by rw [halfDown_def]; omega
    let p₁ : Fin (halfUp n) := ⟨(i : ℕ), hi_up⟩
    have h1 := hb1 p₁; rw [hX.weaverBlock1_diag p₁] at h1
    simpa only [p₁, hi_not_down, ↓reduceIte] using h1

/-- **Weaver characterization of `HasNonnegConeDiag`**: for a centrosymmetric matrix `X`,
`HasNonnegConeDiag X` holds if and only if all diagonal entries of `weaverBlock1 X` and
`weaverBlock2 X` are nonnegative. -/
theorem IsCentrosymmetric.hasNonnegConeDiag_iff_weaverBlocks {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsCentrosymmetric X) :
    HasNonnegConeDiag X ↔
      (∀ i : Fin (halfUp n), 0 ≤ weaverBlock1 X i i) ∧
        (∀ i : Fin (halfDown n), 0 ≤ weaverBlock2 X i i) := by
  rw [hasNonnegConeDiag_def, ← hasConeDiag_iff_weaverBlocks_aux hX (0 ≤ ·)]
  · simp only [sub_nonneg]
  · intro u v; rw [sub_nonneg, abs_le]; constructor <;> intro h <;> constructor <;> linarith

/-- **Weaver characterization of `HasPosConeDiag`**: for a centrosymmetric matrix `X`,
`HasPosConeDiag X` holds if and only if all diagonal entries of `weaverBlock1 X` and
`weaverBlock2 X` are strictly positive. -/
theorem IsCentrosymmetric.hasPosConeDiag_iff_weaverBlocks {n : ℕ}
    {X : Matrix (Fin n) (Fin n) ℝ} (hX : IsCentrosymmetric X) :
    HasPosConeDiag X ↔
      (∀ i : Fin (halfUp n), 0 < weaverBlock1 X i i) ∧
        (∀ i : Fin (halfDown n), 0 < weaverBlock2 X i i) := by
  rw [hasPosConeDiag_def, ← hasConeDiag_iff_weaverBlocks_aux hX (0 < ·)]
  · simp only [sub_pos]
  · intro u v; rw [sub_pos, abs_lt]; constructor <;> intro h <;> constructor <;> linarith

/-- Trace additivity across Weaver blocks (`(fromWeaverBlocks B₁ B₂).trace = B₁.trace + B₂.trace`).
-/
@[simp, grind =] theorem trace_fromWeaverBlocks {n : ℕ}
    (B₁ : Matrix (Fin (halfUp n)) (Fin (halfUp n)) ℝ)
    (B₂ : Matrix (Fin (halfDown n)) (Fin (halfDown n)) ℝ) :
    (fromWeaverBlocks B₁ B₂).trace = B₁.trace + B₂.trace := by
  rw [fromWeaverBlocks_def, trace_add, trace_mul_cycle (weaverSym n) B₁ (weaverSym n)ᵀ,
    trace_mul_cycle (weaverSkew n) B₂ (weaverSkew n)ᵀ, weaverSym_transpose_mul_self,
    weaverSkew_transpose_mul_self, Matrix.one_mul, Matrix.one_mul]

/-- Orthogonal Pythagoras law across Weaver blocks for centrosymmetric matrices:
`frobNorm A ^ 2 = frobNorm (weaverBlock1 A) ^ 2 + frobNorm (weaverBlock2 A) ^ 2`. -/
theorem IsCentrosymmetric.frobNorm_sq_eq_weaverBlocks {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : IsCentrosymmetric A) :
    frobNorm A ^ 2 = frobNorm (weaverBlock1 A) ^ 2 + frobNorm (weaverBlock2 A) ^ 2 := by
  rw [frobNorm_sq_eq_trace_transpose_mul, frobNorm_sq_eq_trace_transpose_mul,
    frobNorm_sq_eq_trace_transpose_mul]
  conv_lhs =>
    rw [(hA.transpose.mul hA).eq_fromWeaverBlocks, hA.transpose.weaverBlock1_mul hA,
      hA.transpose.weaverBlock2_mul hA, weaverBlock1_transpose, weaverBlock2_transpose,
      trace_fromWeaverBlocks]

theorem halfUp_le_self (n : ℕ) : halfUp n ≤ n := by rw [halfUp_def]; omega
theorem halfDown_le_self (n : ℕ) : halfDown n ≤ n := by rw [halfDown_def]; omega

/-- Weaver block decomposition of a centrosymmetric diagonal matrix `diagonal d`. -/
theorem weaverBlocks_diagonal {n : ℕ} {d : Fin n → ℝ} (hd : ∀ i : Fin n, d i.rev = d i) :
    weaverBlock1 (diagonal d) =
        diagonal (fun p : Fin (halfUp n) ↦ d ⟨(p : ℕ), lt_of_lt_of_le p.isLt (halfUp_le_self n)⟩) ∧
      weaverBlock2 (diagonal d) =
        diagonal (fun p : Fin (halfDown n) ↦
          d ⟨(p : ℕ), lt_of_lt_of_le p.isLt (halfDown_le_self n)⟩) := by
  have hd_eq : ∀ (i : Fin n) {k : ℕ} (hk : k < n - n / 2),
      coneDepth i = k → d i = d ⟨k, lt_of_lt_of_le hk (by omega)⟩ := fun i {k} hk hip ↦ by
    let a : Fin n := ⟨k, lt_of_lt_of_le hk (by omega)⟩
    have ha : coneDepth a = k := by
      rw [coneDepth_def, Fin.val_rev]; change min k (n - (k + 1)) = k; omega
    exact ((coneDepth_eq_iff i a).mp (hip.trans ha.symm)).elim (fun h ↦ h ▸ rfl) fun h ↦ h ▸ hd a
  have hS : diagonal d * weaverSym n = weaverSym n * diagonal
      (fun p : Fin (halfUp n) ↦ d ⟨(p : ℕ), lt_of_lt_of_le p.isLt (halfUp_le_self n)⟩) := by
    ext i p; rw [diagonal_mul, mul_diagonal, weaverSym_apply]
    by_cases hip : coneDepth i = (p : ℕ) <;> [skip; simp [hip]]
    rw [hd_eq i p.isLt hip]; simp only [hip, ↓reduceIte]; split_ifs <;> ring
  have hK : diagonal d * weaverSkew n = weaverSkew n * diagonal
      (fun p : Fin (halfDown n) ↦ d ⟨(p : ℕ), lt_of_lt_of_le p.isLt (halfDown_le_self n)⟩) := by
    ext i p; rw [diagonal_mul, mul_diagonal, weaverSkew_apply]
    by_cases hip : coneDepth i = (p : ℕ) <;> [skip; simp [hip]]
    have hp_up : (p : ℕ) < n - n / 2 := by have hp : (p : ℕ) < n / 2 := p.isLt; omega
    rw [hd_eq i hp_up hip]; simp only [hip, ↓reduceIte]; split_ifs <;> ring
  exact ⟨by rw [weaverBlock1_def, Matrix.mul_assoc, hS, ← Matrix.mul_assoc,
      weaverSym_transpose_mul_self, Matrix.one_mul],
    by rw [weaverBlock2_def, Matrix.mul_assoc, hK, ← Matrix.mul_assoc,
      weaverSkew_transpose_mul_self, Matrix.one_mul]⟩

end WeaverBlockCorrespondence

end Papers.arxiv_2502_04698
