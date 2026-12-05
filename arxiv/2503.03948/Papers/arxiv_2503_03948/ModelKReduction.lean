module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ki Young Lee, Stephan Wong, Sachin Vaidya,
   Terry A. Loring, Alexander Cerjan, "Classification of Fragile Topology Enabled by Matrix
   Homotopy", arXiv:2503.03948 (v1), https://arxiv.org/abs/2503.03948, DOI:
   https://doi.org/10.1103/5rqd-bp11. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_03948.DiagonalPfaffian
public import Papers.arxiv_2503_03948.ImagRealSpectral
import Papers.arxiv_2503_03948.AtomicHomotopy
import Papers.arxiv_2503_03948.PerturbationAndFlattening
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Special Orthogonal Conjugation and Block-Diagonal Reduction in $\mathcal{M}_0(\mathcal{K}, 2m)$

This module formalizes special orthogonal conjugation paths in $\mathcal{M}_0(\mathcal{K}, 2m)$,
block-diagonal quadratic localizer formulas, and the deformation retraction of $2 \times 2$
block-diagonal triples to diagonal sign triples `diagSignModelK` as the structural core of
Supplementary Section SI.D (Proposition SI.9) of Lee, Wong, Vaidya, Loring, and Cerjan,
*Classification of Fragile Topology Enabled by Matrix Homotopy* (`arXiv:2503.03948v1`).

## Source correspondence

* Section SI.D, Proposition SI.9: `soConjTriple`, `arePathConnectedInModelK_soConj`,
  `imagHermitianBlock2_mul_self`, `blockDiag2_mul`, `blockDiag2_imagHermitianBlock2_mul_self`,
  `blockTriple_spectralLocalizerOrigin_sq`, `isUnit_blockTriple_iff`, `diagSignModelK`,
  `blockTriple_to_diagSign`.
-/

namespace Papers.arxiv_2503_03948

open scoped Kronecker Matrix Matrix.Norms.L2Operator

public section

/-! ### $\mathrm{SO}(2m)$ conjugation paths in $\mathcal{M}_0(\mathcal{K}, 2m)$ -/

/-- Conjugation of a triple `T : ModelTripleK m 0` by a special orthogonal matrix
`U : SO(2m)`. -/
noncomputable def soConjTriple {m : ℕ}
    (U : Matrix.specialOrthogonalGroup (Fin (2 * m)) ℝ)
    (T : ModelTripleK m 0) : ModelTripleK m 0 :=
  let UR : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ := U.1
  let UC : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ := UR.map (algebraMap ℝ ℂ)
  have hU_mem := U.2
  have hUU' : URᵀ * UR = 1 :=
    (Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialOrthogonalGroup_iff.mp hU_mem).1)
  have hUCH : UCᴴ = URᵀ.map (algebraMap ℝ ℂ) := by
    ext i j; simp [UC]
  have hUCT : UCᵀ = UCᴴ := by
    ext i j; simp [UC]
  have hUC_mem : UC ∈ Matrix.unitaryGroup (Fin (2 * m)) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff']
    change UCᴴ * UC = 1
    rw [hUCH, ← Matrix.map_mul, hUU']
    ext i j; simp [Matrix.one_apply]; split_ifs <;> simp
  have hUC_mul' : UCᴴ * UC = 1 := Matrix.mem_unitaryGroup_iff'.mp hUC_mem
  have hconj_mul : ∀ A B : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ,
      (UC * A * UCᴴ) * (UC * B * UCᴴ) = UC * (A * B) * UCᴴ := by
    intro A B
    calc
      (UC * A * UCᴴ) * (UC * B * UCᴴ) = UC * A * (UCᴴ * UC) * B * UCᴴ := by
        simp [Matrix.mul_assoc]
      _ = UC * (A * B) * UCᴴ := by simp only [hUC_mul', Matrix.mul_one, Matrix.mul_assoc]
  have hcomm_conj : ∀ {A B}, Commute A B → Commute (UC * A * UCᴴ) (UC * B * UCᴴ) := by
    intro A B hAB
    dsimp [Commute, SemiconjBy]
    rw [hconj_mul, hconj_mul, hAB.eq]
  have hsymm : IsConjSymmetricTriple (UC * T.X * UCᴴ) (UC * T.Y * UCᴴ) (UC * T.H * UCᴴ) := by
    obtain ⟨hX, hY, hH, hXT, hYT, hHT⟩ := (isConjSymmetricTriple_iff _ _ _).mp T.symm
    rw [isConjSymmetricTriple_iff]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Matrix.mul_assoc] using Matrix.isHermitian_mul_mul_conjTranspose UC hX
    · simpa [Matrix.mul_assoc] using Matrix.isHermitian_mul_mul_conjTranspose UC hY
    · simpa [Matrix.mul_assoc] using Matrix.isHermitian_mul_mul_conjTranspose UC hH
    · rw [Matrix.transpose_mul, Matrix.transpose_mul, hUCT,
        show (UCᴴ)ᵀ = UC from by rw [← hUCT, Matrix.transpose_transpose],
        hXT, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    · rw [Matrix.transpose_mul, Matrix.transpose_mul, hUCT,
        show (UCᴴ)ᵀ = UC from by rw [← hUCT, Matrix.transpose_transpose],
        hYT, Matrix.neg_mul, Matrix.mul_neg, Matrix.mul_assoc]
    · rw [Matrix.transpose_mul, Matrix.transpose_mul, hUCT,
        show (UCᴴ)ᵀ = UC from by rw [← hUCT, Matrix.transpose_transpose],
        hHT, Matrix.mul_assoc]
  { X := UC * T.X * UCᴴ
    Y := UC * T.Y * UCᴴ
    H := UC * T.H * UCᴴ
    symm := hsymm
    comm_X_Y := hcomm_conj T.comm_X_Y
    comm_H_X := by
      have hHX0 : ‖T.H * T.X - T.X * T.H‖ = 0 :=
        le_antisymm T.comm_H_X (norm_nonneg _)
      have hHX : Commute T.H T.X := sub_eq_zero.mp (norm_eq_zero.mp hHX0)
      rw [sub_eq_zero.mpr (hcomm_conj hHX).eq, norm_zero]
    comm_H_Y := by
      have hHY0 : ‖T.H * T.Y - T.Y * T.H‖ = 0 :=
        le_antisymm T.comm_H_Y (norm_nonneg _)
      have hHY : Commute T.H T.Y := sub_eq_zero.mp (norm_eq_zero.mp hHY0)
      rw [sub_eq_zero.mpr (hcomm_conj hHY).eq, norm_zero]
    invertible :=
      (isUnit_spectralLocalizerOrigin_unitary_conj hUC_mem T.X T.Y T.H).mpr T.invertible }

@[simp]
theorem soConjTriple_X {m : ℕ} (U : Matrix.specialOrthogonalGroup (Fin (2 * m)) ℝ)
    (T : ModelTripleK m 0) :
    (soConjTriple U T).X =
      (U.1.map (algebraMap ℝ ℂ)) * T.X * (U.1.map (algebraMap ℝ ℂ))ᴴ := by
  unfold soConjTriple
  rfl

@[simp]
theorem soConjTriple_Y {m : ℕ} (U : Matrix.specialOrthogonalGroup (Fin (2 * m)) ℝ)
    (T : ModelTripleK m 0) :
    (soConjTriple U T).Y =
      (U.1.map (algebraMap ℝ ℂ)) * T.Y * (U.1.map (algebraMap ℝ ℂ))ᴴ := by
  unfold soConjTriple
  rfl

@[simp]
theorem soConjTriple_H {m : ℕ} (U : Matrix.specialOrthogonalGroup (Fin (2 * m)) ℝ)
    (T : ModelTripleK m 0) :
    (soConjTriple U T).H =
      (U.1.map (algebraMap ℝ ℂ)) * T.H * (U.1.map (algebraMap ℝ ℂ))ᴴ := by
  unfold soConjTriple
  rfl

/-- Every `soConjTriple U T` is path-connected in $\mathcal{M}_0(\mathcal{K}, 2m)$ to `T` via
the path-connectedness of $\mathrm{SO}(2m)$. -/
theorem arePathConnectedInModelK_soConj {m : ℕ}
    (U : Matrix.specialOrthogonalGroup (Fin (2 * m)) ℝ) (T : ModelTripleK m 0) :
    ArePathConnectedInModelK (soConjTriple U T) T := by
  rw [arePathConnectedInModelK_iff]
  have hjoined : Joined U 1 := (pathConnectedSpace_specialOrthogonalGroup (2 * m)).joined U 1
  obtain ⟨γ⟩ := hjoined
  let γC : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
    fun t ↦ (γ.extend t : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ).map (algebraMap ℝ ℂ)
  have hcont_γ : Continuous γ.extend := γ.continuous_extend
  have hcont_entry : ∀ (A : Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ),
      ∀ i j, Continuous fun t ↦ (γC t * A * (γC t)ᴴ) i j := by
    intro A i j
    have hγC_cont : ∀ a b, Continuous fun t ↦ γC t a b := by
      intro a b
      have hre : Continuous fun t ↦
          ((γ.extend t : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) a b) :=
        (continuous_apply b).comp ((continuous_apply a).comp hcont_γ.subtype_val)
      exact Complex.continuous_ofReal.comp hre
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
    fun_prop
  refine ⟨fun t ↦ γC t * T.X * (γC t)ᴴ, fun t ↦ γC t * T.Y * (γC t)ᴴ,
    fun t ↦ γC t * T.H * (γC t)ᴴ, hcont_entry T.X, hcont_entry T.Y, hcont_entry T.H,
    fun t _ ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · let Tt := soConjTriple (γ.extend t) T
    exact ⟨Tt.symm, Tt.comm_X_Y, Tt.comm_H_X, Tt.comm_H_Y, Tt.invertible⟩
  · simp [γC, γ.extend_zero]
  · simp [γC, γ.extend_zero]
  · simp [γC, γ.extend_zero]
  · simp [γC, γ.extend_one]
  · simp [γC, γ.extend_one]
  · simp [γC, γ.extend_one]

/-! ### Block-diagonal triples, invertibility characterization, and sign reduction -/

/-- Square of a $2 \times 2$ purely imaginary Hermitian block:
$\begin{bmatrix} 0 & -ib \\ ib & 0 \end{bmatrix}^2 = b^2 I_2$. -/
theorem imagHermitianBlock2_mul_self (b : ℝ) :
    imagHermitianBlock2 b * imagHermitianBlock2 b = ((b ^ 2 : ℝ) : ℂ) • 1 := by
  rw [imagHermitianBlock2_eq_smul_sigmaY, Matrix.smul_mul, Matrix.mul_smul, sigmaY_mul_self,
    smul_smul, ← sq]
  push_cast
  rfl

/-- Multiplication of $2 \times 2$ block-diagonal matrices distributes blockwise. -/
theorem blockDiag2_mul {R : Type*} [NonUnitalNonAssocSemiring R] {m : ℕ}
    (B C : Fin m → Matrix (Fin 2) (Fin 2) R) :
    blockDiag2 B * blockDiag2 C = blockDiag2 (fun p ↦ B p * C p) := by
  ext i j
  simp only [Matrix.mul_apply, blockDiag2_apply]
  by_cases hij : i.1 / 2 = j.1 / 2
  · simp only [eq_true hij, ↓reduceDIte]
    have hsplit : Finset.univ =
        ({⟨2 * (i.1 / 2), by omega⟩, ⟨2 * (i.1 / 2) + 1, by omega⟩} :
          Finset (Fin (2 * m))) ∪
          (Finset.univ.filter fun k : Fin (2 * m) ↦ k.1 / 2 ≠ i.1 / 2) := by
      ext k
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_filter,
        Finset.mem_univ, true_and, true_iff, Fin.ext_iff]
      omega
    have hdisj : Disjoint
        ({⟨2 * (i.1 / 2), by omega⟩, ⟨2 * (i.1 / 2) + 1, by omega⟩} : Finset (Fin (2 * m)))
        (Finset.univ.filter fun k : Fin (2 * m) ↦ k.1 / 2 ≠ i.1 / 2) := by
      rw [Finset.disjoint_left]
      intro k hk hfilt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hfilt
      rcases hk with rfl | rfl <;> (dsimp at hfilt; omega)
    rw [hsplit, Finset.sum_union hdisj]
    have hrest : ∑ k ∈ Finset.univ.filter (fun k : Fin (2 * m) ↦ k.1 / 2 ≠ i.1 / 2),
        (if _ : i.1 / 2 = k.1 / 2 then B ⟨i.1 / 2, by omega⟩ ⟨i.1 % 2, by omega⟩ ⟨k.1 % 2, by omega⟩
          else 0) *
        (if _ : k.1 / 2 = j.1 / 2 then C ⟨k.1 / 2, by omega⟩ ⟨k.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hne : i.1 / 2 ≠ k.1 / 2 := (Finset.mem_filter.mp hk).2.symm
      simp only [eq_false hne, ↓reduceDIte, zero_mul]
    rw [hrest, add_zero, Finset.sum_pair (by simp [Fin.ext_iff])]
    have hL0 : i.1 / 2 = (2 * (i.1 / 2)) / 2 := by omega
    have hR0 : (2 * (i.1 / 2)) / 2 = j.1 / 2 := by omega
    have hL1 : i.1 / 2 = (2 * (i.1 / 2) + 1) / 2 := by omega
    have hR1 : (2 * (i.1 / 2) + 1) / 2 = j.1 / 2 := by omega
    simp only [eq_true hL0, eq_true hR0, eq_true hL1, eq_true hR1, ↓reduceDIte, Fin.sum_univ_two]
    have hfin0 : (⟨(2 * (i.1 / 2)) / 2, by omega⟩ : Fin m) = ⟨i.1 / 2, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hfin1 : (⟨(2 * (i.1 / 2) + 1) / 2, by omega⟩ : Fin m) = ⟨i.1 / 2, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have h0_fin : (⟨(2 * (i.1 / 2)) % 2, by omega⟩ : Fin 2) = 0 := Fin.ext (by dsimp; omega)
    have h1_fin : (⟨(2 * (i.1 / 2) + 1) % 2, by omega⟩ : Fin 2) = 1 := Fin.ext (by dsimp; omega)
    rw [hfin0, hfin1, h0_fin, h1_fin]
  · simp only [eq_false hij, ↓reduceDIte]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hik : i.1 / 2 = k.1 / 2
    · have hkj : k.1 / 2 ≠ j.1 / 2 := fun h ↦ hij (hik.trans h)
      simp only [eq_true hik, eq_false hkj, ↓reduceDIte, mul_zero]
    · simp only [eq_false hik, ↓reduceDIte, zero_mul]

/-- Square of a block-diagonal imaginary Hermitian matrix
`blockDiag2 (fun p ↦ imagHermitianBlock2 (b p))`. -/
theorem blockDiag2_imagHermitianBlock2_mul_self {m : ℕ} (b : Fin m → ℝ) :
    blockDiag2 (fun p ↦ imagHermitianBlock2 (b p)) *
        blockDiag2 (fun p ↦ imagHermitianBlock2 (b p)) =
      Matrix.diagonal fun k : Fin (2 * m) ↦ ((b ⟨k.1 / 2, by omega⟩ ^ 2 : ℝ) : ℂ) := by
  rw [blockDiag2_mul]
  ext i j
  simp only [blockDiag2_apply, imagHermitianBlock2_mul_self, Matrix.smul_apply, Matrix.one_apply,
    Matrix.diagonal_apply, smul_eq_mul]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceDIte, ↓reduceIte, mul_one]
  · have hmod : ¬ (i.1 / 2 = j.1 / 2 ∧ i.1 % 2 = j.1 % 2) := by
      intro ⟨hd, hm⟩
      exact hij (Fin.ext (by omega))
    split_ifs with hd hm
    · exact absurd ⟨hd, Fin.mk.inj_iff.mp hm⟩ hmod
    · simp
    · rfl

/-- Exact diagonal form of `(spectralLocalizerOrigin X Y H) ^ 2` for a block-diagonal
$\mathcal{K}^{(-,-,+)}$-symmetric commuting triple. -/
theorem blockTriple_spectralLocalizerOrigin_sq {m : ℕ}
    (bX bY : Fin m → ℝ) (dH : Fin (2 * m) → ℝ)
    (hBlock : ∀ p : Fin m, (bX p = 0 ∧ bY p = 0) ∨
      dH ⟨2 * p.1, by omega⟩ = dH ⟨2 * p.1 + 1, by omega⟩) :
    let X := blockDiag2 (fun p ↦ imagHermitianBlock2 (bX p))
    let Y := blockDiag2 (fun p ↦ imagHermitianBlock2 (bY p))
    let H := Matrix.diagonal fun k : Fin (2 * m) ↦ (dH k : ℂ)
    (spectralLocalizerOrigin X Y H) ^ 2 =
      Matrix.diagonal fun p : Fin (2 * m) × Fin 2 ↦
        ((bX ⟨p.1.1 / 2, by omega⟩ ^ 2 + bY ⟨p.1.1 / 2, by omega⟩ ^ 2 + dH p.1 ^ 2 : ℝ) : ℂ) := by
  intro X Y H
  have hXY : Commute X Y := by
    dsimp [Commute, SemiconjBy, X, Y]
    rw [blockDiag2_mul, blockDiag2_mul]
    congr 1; ext p
    rw [imagHermitianBlock2_eq_smul_sigmaY, imagHermitianBlock2_eq_smul_sigmaY,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_comm]
  have hHX : Commute H X :=
    (blockDiag2_imagHermitianBlock2_commute_diagonal_iff bX dH).mpr fun p ↦
      (hBlock p).imp (fun h ↦ h.1) id
  have hHY : Commute H Y :=
    (blockDiag2_imagHermitianBlock2_commute_diagonal_iff bY dH).mpr fun p ↦
      (hBlock p).imp (fun h ↦ h.2) id
  rw [spectralLocalizerOrigin_sq_eq, sub_eq_zero.mpr hXY.eq,
    sub_eq_zero.mpr hHX.symm.eq, sub_eq_zero.mpr hHY.symm.eq]
  simp only [Matrix.zero_kronecker, add_zero, quadraticOperator_def]
  have hsq : X * X + Y * Y + H * H =
      Matrix.diagonal fun k : Fin (2 * m) ↦
        ((bX ⟨k.1 / 2, by omega⟩ ^ 2 + bY ⟨k.1 / 2, by omega⟩ ^ 2 + dH k ^ 2 : ℝ) : ℂ) := by
    dsimp [X, Y, H]
    rw [blockDiag2_imagHermitianBlock2_mul_self, blockDiag2_imagHermitianBlock2_mul_self,
      Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij; simp only [Matrix.add_apply, Matrix.diagonal_apply, ↓reduceIte]; push_cast; ring
    · simp [hij]
  rw [hsq]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  by_cases h : (i₁, i₂) = (j₁, j₂)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [Matrix.kroneckerMap_apply]
  · simp only [Matrix.kroneckerMap_apply, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases h1 : i₁ = j₁
    · subst h1
      have h2 : i₂ ≠ j₂ := fun h2 ↦ h (congrArg (i₁, ·) h2)
      simp [h2, h]
    · simp [h1, h]

/-- Invertibility criterion for the origin spectral localizer of a block-diagonal
$\mathcal{K}^{(-,-,+)}$-symmetric triple. -/
theorem isUnit_blockTriple_iff {m : ℕ}
    (bX bY : Fin m → ℝ) (dH : Fin (2 * m) → ℝ)
    (hBlock : ∀ p : Fin m, (bX p = 0 ∧ bY p = 0) ∨
      dH ⟨2 * p.1, by omega⟩ = dH ⟨2 * p.1 + 1, by omega⟩) :
    IsUnit (spectralLocalizerOrigin
      (blockDiag2 (fun p ↦ imagHermitianBlock2 (bX p)))
      (blockDiag2 (fun p ↦ imagHermitianBlock2 (bY p)))
      (Matrix.diagonal fun k : Fin (2 * m) ↦ (dH k : ℂ))) ↔
      ∀ k : Fin (2 * m),
        0 < bX ⟨k.1 / 2, by omega⟩ ^ 2 + bY ⟨k.1 / 2, by omega⟩ ^ 2 + dH k ^ 2 := by
  let L := spectralLocalizerOrigin
    (blockDiag2 (fun p ↦ imagHermitianBlock2 (bX p)))
    (blockDiag2 (fun p ↦ imagHermitianBlock2 (bY p)))
    (Matrix.diagonal fun k : Fin (2 * m) ↦ (dH k : ℂ))
  have hdet2 : L.det ^ 2 = (L ^ 2).det := by simp only [sq, Matrix.det_mul]
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, ← sq_eq_zero_iff.ne, hdet2,
    blockTriple_spectralLocalizerOrigin_sq bX bY dH hBlock, Matrix.det_diagonal,
    Finset.prod_ne_zero_iff]
  constructor
  · intro h k
    have hk := h (k, 0) (Finset.mem_univ _)
    have hne : bX ⟨k.1 / 2, by omega⟩ ^ 2 + bY ⟨k.1 / 2, by omega⟩ ^ 2 + dH k ^ 2 ≠ 0 :=
      Complex.ofReal_ne_zero.mp hk
    exact lt_of_le_of_ne (by positivity) hne.symm
  · intro h p _
    exact Complex.ofReal_ne_zero.mpr (ne_of_gt (h p.1))

/-- Diagonal sign triple `(0, 0, diag(s))` in $\mathcal{M}_0(\mathcal{K}, 2m)$ where
`s k ∈ {1, -1}` for all `k`. -/
noncomputable def diagSignModelK {m : ℕ} (s : Fin (2 * m) → ℝ)
    (hs : ∀ k, s k = 1 ∨ s k = -1) : ModelTripleK m 0 where
  X := 0
  Y := 0
  H := Matrix.diagonal fun k ↦ (s k : ℂ)
  symm := isConjSymmetricTriple_diagonal s
  comm_X_Y := Commute.zero_left 0
  comm_H_X := by simp
  comm_H_Y := by simp
  invertible := isUnit_spectralLocalizerOrigin_diagonal s fun k ↦ by
    rcases hs k with hk | hk <;> rw [hk] <;> norm_num

@[simp]
theorem diagSignModelK_X {m : ℕ} (s : Fin (2 * m) → ℝ)
    (hs : ∀ k, s k = 1 ∨ s k = -1) : (diagSignModelK s hs).X = 0 := by
  unfold diagSignModelK
  rfl

@[simp]
theorem diagSignModelK_Y {m : ℕ} (s : Fin (2 * m) → ℝ)
    (hs : ∀ k, s k = 1 ∨ s k = -1) : (diagSignModelK s hs).Y = 0 := by
  unfold diagSignModelK
  rfl

@[simp]
theorem diagSignModelK_H {m : ℕ} (s : Fin (2 * m) → ℝ)
    (hs : ∀ k, s k = 1 ∨ s k = -1) :
    (diagSignModelK s hs).H = Matrix.diagonal fun k ↦ (s k : ℂ) := by
  unfold diagSignModelK
  rfl

/-- Every block-diagonal triple `T_D` in $\mathcal{M}_0(\mathcal{K}, 2m)$ can be continuously
deformed to a diagonal sign triple `diagSignModelK s hs` along a straight-line homotopy inside
$\mathcal{M}_0(\mathcal{K}, 2m)$. -/
theorem blockTriple_to_diagSign {m : ℕ}
    (bX bY : Fin m → ℝ) (dH : Fin (2 * m) → ℝ)
    (hBlock : ∀ p : Fin m, (bX p = 0 ∧ bY p = 0) ∨
      dH ⟨2 * p.1, by omega⟩ = dH ⟨2 * p.1 + 1, by omega⟩)
    (T_D : ModelTripleK m 0)
    (hTX : T_D.X = blockDiag2 (fun p ↦ imagHermitianBlock2 (bX p)))
    (hTY : T_D.Y = blockDiag2 (fun p ↦ imagHermitianBlock2 (bY p)))
    (hTH : T_D.H = Matrix.diagonal fun k : Fin (2 * m) ↦ (dH k : ℂ)) :
    ∃ (s : Fin (2 * m) → ℝ) (hs : ∀ k, s k = 1 ∨ s k = -1),
      ArePathConnectedInModelK T_D (diagSignModelK s hs) := by
  classical
  have hpos := (isUnit_blockTriple_iff bX bY dH hBlock).mp (by
    rw [← hTX, ← hTY, ← hTH]; exact T_D.invertible)
  let s : Fin (2 * m) → ℝ := fun k ↦
    let p : Fin m := ⟨k.1 / 2, by omega⟩
    if bX p = 0 ∧ bY p = 0 then (if 0 < dH k then 1 else -1) else 1
  have hs : ∀ k, s k = 1 ∨ s k = -1 := by
    intro k
    dsimp [s]
    split_ifs <;> simp
  refine ⟨s, hs, ?_⟩
  rw [arePathConnectedInModelK_iff]
  let bX_t : ℝ → Fin m → ℝ := fun t p ↦ (1 - t) * bX p
  let bY_t : ℝ → Fin m → ℝ := fun t p ↦ (1 - t) * bY p
  let dH_t : ℝ → Fin (2 * m) → ℝ := fun t k ↦ (1 - t) * dH k + t * s k
  let X_t : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
    fun t ↦ blockDiag2 (fun p ↦ imagHermitianBlock2 (bX_t t p))
  let Y_t : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
    fun t ↦ blockDiag2 (fun p ↦ imagHermitianBlock2 (bY_t t p))
  let H_t : ℝ → Matrix (Fin (2 * m)) (Fin (2 * m)) ℂ :=
    fun t ↦ Matrix.diagonal fun k ↦ (dH_t t k : ℂ)
  have hcont_block : ∀ (b : ℝ → Fin m → ℝ) (hb : ∀ p, Continuous fun t ↦ b t p),
      ∀ i j, Continuous fun t ↦ blockDiag2 (fun p ↦ imagHermitianBlock2 (b t p)) i j := by
    intro b hb i j
    simp only [blockDiag2_apply]
    split_ifs
    · simp_rw [imagHermitianBlock2_eq_smul_sigmaY, Matrix.smul_apply, smul_eq_mul]
      have := hb ⟨i.1 / 2, by omega⟩
      fun_prop
    · exact continuous_const
  refine ⟨X_t, Y_t, H_t,
    hcont_block bX_t (fun p ↦ by change Continuous fun t ↦ (1 - t) * bX p; fun_prop),
    hcont_block bY_t (fun p ↦ by change Continuous fun t ↦ (1 - t) * bY p; fun_prop),
    fun i j ↦ ?_,
    fun t ht ↦ ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hij : i = j
    · subst hij
      have hdiag : (fun t ↦ H_t t i i) = fun t : ℝ ↦ (((1 - t) * dH i + t * s i : ℝ) : ℂ) := by
        ext t; simp [H_t, dH_t]
      rw [hdiag]; fun_prop
    · simp [H_t, hij, continuous_const]
  · have hBlock_t : ∀ p : Fin m, (bX_t t p = 0 ∧ bY_t t p = 0) ∨
        dH_t t ⟨2 * p.1, by omega⟩ = dH_t t ⟨2 * p.1 + 1, by omega⟩ := by
      intro p
      by_cases hp0 : bX p = 0 ∧ bY p = 0
      · left; simp [bX_t, bY_t, hp0.1, hp0.2]
      · right
        have hd_eq : dH ⟨2 * p.1, by omega⟩ = dH ⟨2 * p.1 + 1, by omega⟩ :=
          (hBlock p).resolve_left hp0
        have hs0 : s ⟨2 * p.1, by omega⟩ = 1 := by
          dsimp [s]
          have hp_eq : (⟨(2 * p.1) / 2, by omega⟩ : Fin m) = p := Fin.ext (by dsimp; omega)
          rw [hp_eq]
          simp [hp0]
        have hs1 : s ⟨2 * p.1 + 1, by omega⟩ = 1 := by
          dsimp [s]
          have hp_eq : (⟨(2 * p.1 + 1) / 2, by omega⟩ : Fin m) = p := Fin.ext (by dsimp; omega)
          rw [hp_eq]
          simp [hp0]
        simp [dH_t, hd_eq, hs0, hs1]
    have hsymm_t : IsConjSymmetricTriple (X_t t) (Y_t t) (H_t t) := by
      rw [isConjSymmetricTriple_iff_real_imag]
      refine ⟨blockDiag2_imagHermitianBlock2_isHermitian _,
        blockDiag2_imagHermitianBlock2_isHermitian _,
        by
          ext i j
          by_cases hij : i = j
          · subst hij; simp [H_t]
          · simp [H_t, hij, Ne.symm hij],
        fun i j ↦ blockDiag2_imagHermitianBlock2_re_eq_zero _ i j,
        fun i j ↦ blockDiag2_imagHermitianBlock2_re_eq_zero _ i j,
        fun i j ↦ by by_cases h : i = j <;> simp [H_t, h]⟩
    have hXY_t : Commute (X_t t) (Y_t t) := by
      dsimp [Commute, SemiconjBy, X_t, Y_t]
      rw [blockDiag2_mul, blockDiag2_mul]
      congr 1; ext p
      rw [imagHermitianBlock2_eq_smul_sigmaY, imagHermitianBlock2_eq_smul_sigmaY,
        Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_comm]
    have hHX_t : Commute (H_t t) (X_t t) :=
      (blockDiag2_imagHermitianBlock2_commute_diagonal_iff (bX_t t) (dH_t t)).mpr fun p ↦
        (hBlock_t p).imp (fun h ↦ h.1) id
    have hHY_t : Commute (H_t t) (Y_t t) :=
      (blockDiag2_imagHermitianBlock2_commute_diagonal_iff (bY_t t) (dH_t t)).mpr fun p ↦
        (hBlock_t p).imp (fun h ↦ h.2) id
    have hpos_t : ∀ k : Fin (2 * m),
        0 < bX_t t ⟨k.1 / 2, by omega⟩ ^ 2 + bY_t t ⟨k.1 / 2, by omega⟩ ^ 2 + dH_t t k ^ 2 := by
      intro k
      let p : Fin m := ⟨k.1 / 2, by omega⟩
      by_cases hp0 : bX p = 0 ∧ bY p = 0
      · have hk_ne : dH k ≠ 0 := by
          have hk0 := hpos k
          change 0 < bX p ^ 2 + bY p ^ 2 + dH k ^ 2 at hk0
          rw [hp0.1, hp0.2] at hk0
          exact sq_pos_iff.mp (by linarith)
        have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
        have h0t : 0 ≤ t := ht.1
        have hdH_ne : dH_t t k ≠ 0 := by
          rcases lt_or_gt_of_ne hk_ne with hk_neg | hk_pos
          · have hsk : s k = -1 := by dsimp [s]; simp [p, hp0, not_lt.mpr (le_of_lt hk_neg)]
            have hlt : dH_t t k < 0 := by
              dsimp [dH_t]; rw [hsk]
              by_cases ht1 : t = 1
              · subst ht1; norm_num
              · have h1t_pos : 0 < 1 - t := lt_of_le_of_ne h1t (fun h ↦ ht1 (by linarith))
                nlinarith
            exact ne_of_lt hlt
          · have hsk : s k = 1 := by dsimp [s]; simp [p, hp0, hk_pos]
            have hgt : 0 < dH_t t k := by
              dsimp [dH_t]; rw [hsk]
              by_cases ht1 : t = 1
              · subst ht1; norm_num
              · have h1t_pos : 0 < 1 - t := lt_of_le_of_ne h1t (fun h ↦ ht1 (by linarith))
                nlinarith
            exact ne_of_gt hgt
        positivity
      · by_cases ht1 : t = 1
        · subst ht1
          have hsk : s k = 1 := by dsimp [s]; simp [p, hp0]
          have hd1 : dH_t 1 k = 1 := by simp [dH_t, hsk]
          rw [hd1]; positivity
        · have h1t_pos : 0 < 1 - t :=
            lt_of_le_of_ne (sub_nonneg.mpr ht.2) (fun h ↦ ht1 (by linarith))
          have hb_pos : 0 < bX p ^ 2 + bY p ^ 2 := by
            rcases not_and_or.mp hp0 with hx | hy
            · positivity
            · positivity
          have hsum_pos : 0 < bX_t t p ^ 2 + bY_t t p ^ 2 := by
            dsimp [bX_t, bY_t]
            rw [mul_pow, mul_pow, ← mul_add]
            exact mul_pos (sq_pos_of_pos h1t_pos) hb_pos
          linarith [sq_nonneg (dH_t t k)]
    refine ⟨hsymm_t, hXY_t, ?_, ?_, (isUnit_blockTriple_iff _ _ _ hBlock_t).mpr hpos_t⟩
    · rw [sub_eq_zero.mpr hHX_t.eq, norm_zero]
    · rw [sub_eq_zero.mpr hHY_t.eq, norm_zero]
  · simp [X_t, bX_t, hTX]
  · simp [Y_t, bY_t, hTY]
  · simp [H_t, dH_t, hTH]
  · ext i j; simp [X_t, bX_t, blockDiag2_apply, imagHermitianBlock2_eq_smul_sigmaY]
  · ext i j; simp [Y_t, bY_t, blockDiag2_apply, imagHermitianBlock2_eq_smul_sigmaY]
  · ext i j; simp [H_t, dH_t]

end

end Papers.arxiv_2503_03948
