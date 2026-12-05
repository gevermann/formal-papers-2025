module

/- Source paper attribution (adapted work):
   Adapted from: Fenglong Song, Roland Schwan, Yuwen Chen, and Colin N. Jones,
   "Parallel KKT Solver in PIQP for Multistage Optimization", arXiv:2511.00946 (v1),
   https://arxiv.org/abs/2511.00946.
   Copyright (c) 2025 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint; no
   endorsement by the original authors or licensors is implied. See
   Papers/arxiv_2511_00946/README.md.
-/

public import Papers.arxiv_2511_00946.SegmentCholesky

/-!
# Parallel Cholesky Factorization: Sequential Tail and Global Assembly

Formalizes parts 3–4 of Section 3.1 (`\label{eq:region_syrk}`, lines 332–483) of
*Parallel KKT Solver in PIQP for Multistage Optimization* (`arXiv:2511.00946v1`):

1. **Schur complement $\tilde{\Omega}$ and sequential factor $\hat{\Omega}$**:
   proves that $\tilde{\Omega} = \Omega_0 - \sum_k \hat{\Pi}_k \hat{\Pi}_k^\top$ equals the
   Schur complement of the block-diagonal segment submatrix in $\hat{\Psi}$ (hence is SPD),
   verifies all block formulas for $\tilde{A}_k, \tilde{H}_k, \tilde{Q}_k, \tilde{R}_k, \tilde{R}$,
   constructs $\hat{\Omega} = \mathrm{chol}(\tilde{\Omega})$, proves block-bidiagonal sparsity
   of its separator part, and verifies the sequential phase of Algorithm 1.
2. **Full factor reconstruction and Algorithm 1 verification**: assembles $\hat{L}$ from
   $\hat{\Gamma}_k, \hat{\Pi}_k, \hat{\Omega}$, proves $\hat{L}$ is lower triangular with
   positive diagonal, $\hat{L}\hat{L}^\top = \hat{\Psi}$, and
   $\hat{L} = \mathrm{cholLower}(\hat{\Psi})$, and establishes end-to-end correctness of
   Algorithm 1 on both general SPD `BlockTridiagArrowKKT` and `coupledWitnessQP 3`.

## Main declarations

- `Papers.arxiv_2511_00946.omega0`, `Papers.arxiv_2511_00946.omegaTilde`,
  `Papers.arxiv_2511_00946.omegaTilde_posDef`, `Papers.arxiv_2511_00946.aTilde`,
  `Papers.arxiv_2511_00946.hTilde`, `Papers.arxiv_2511_00946.qTilde`,
  `Papers.arxiv_2511_00946.rTildeSeg`, `Papers.arxiv_2511_00946.rTilde`.
- `Papers.arxiv_2511_00946.omegaHat`, `Papers.arxiv_2511_00946.aHat`,
  `Papers.arxiv_2511_00946.hHat`, `Papers.arxiv_2511_00946.qHat`,
  `Papers.arxiv_2511_00946.rHat`, `Papers.arxiv_2511_00946.rHat_schur_posDef`,
  `Papers.arxiv_2511_00946.rHat_eq_cholLower`.
- `Papers.arxiv_2511_00946.lHat`, `Papers.arxiv_2511_00946.lHat_isLowerTriangular`,
  `Papers.arxiv_2511_00946.lHat_diag_pos`, `Papers.arxiv_2511_00946.lHat_mul_transpose`,
  `Papers.arxiv_2511_00946.lHat_eq_cholLower`,
  `Papers.arxiv_2511_00946.toMatrix_eq_perm_lHat`.
- `Papers.arxiv_2511_00946.alg1_parallel_and_sequential_correct`,
  `Papers.arxiv_2511_00946.witness3_parallel_cholesky_correct`.

## Source correspondence

- `ifacconf.tex` (`arXiv:2511.00946v1`):
  - Section 3.1, Eqs. `(6)`–`(7d)` (`\label{eq:region_syrk}`,
    lines 334–413): `omegaTilde`, `omegaTilde_posDef`, `aTilde`, `hTilde`, `qTilde`, `rTilde`.
  - Section 3.1, Eq. `(8)` (`\label{eq:region_last_chol}`, lines 387–403): `omegaHat`, `aHat`,
    `hHat`, `qHat`, `rHat`.
  - Algorithm 1 (`\label{alg:parallel_factor}`, lines 440–483):
    `alg1_parallel_and_sequential_correct`, `lHat_mul_transpose`, `lHat_eq_cholLower`,
    `toMatrix_eq_perm_lHat`.

## Formalization Notes

Minor notation notes in Algorithm 1 (`ifacconf.tex`, lines 440–483): line 454 writes
$\hat{E}_i^\top$ for $\hat{E}_{ik}^\top$, line 447 writes $\hat{B}_{1,k} \gets B_k$ for the
transposed initialization of line 456's $B_{i,k}^\top$, and line 471 omits the guard $k < p$
already present on lines 475–476 (since $\hat{H}_k$ only exists for $k < p$).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2511_00946

/-!
### 1. Schur Complement $\tilde{\Omega}$ and Sequential Factor $\hat{\Omega}$
-/

section SchurComplementAndSeq

/-- Bottom-right block $\Omega_0$ of $\hat{\Psi}$ before Schur complement updates. -/
def omega0 {part : BlockPartition} (K : BlockTridiagArrowKKT part) :
    Matrix (TailIdx part) (TailIdx part) ℝ :=
  K.permutedMatrix.submatrix (tailEmbed part) (tailEmbed part)

@[simp]
theorem omega0_apply {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (t₁ t₂ : TailIdx part) :
    omega0 K t₁ t₂ = K.permutedMatrix (tailEmbed part t₁) (tailEmbed part t₂) := rfl

/-- Intermediate Schur complement
$\tilde{\Omega} = \Omega_0 - \sum_{k=1}^p \hat{\Pi}_k \hat{\Pi}_k^\top$. -/
noncomputable def omegaTilde {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) : Matrix (TailIdx part) (TailIdx part) ℝ :=
  omega0 K - ∑ k : Fin part.threads, piHat K hPsi k * (piHat K hPsi k)ᵀ

theorem omegaTilde_def {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) :
    omegaTilde K hPsi = omega0 K - ∑ k : Fin part.threads, piHat K hPsi k * (piHat K hPsi k)ᵀ :=
  rfl

/-- Concatenated index type of all parallel segments: `(k : Fin p) × SegIdx part k`. -/
abbrev AllSegIdx (part : BlockPartition) : Type :=
  (k : Fin part.threads) × SegIdx part k

/-- Embedding of `AllSegIdx part` into `part.PermIdx`. -/
def allSegEmbed (part : BlockPartition) : AllSegIdx part → part.PermIdx
  | ⟨k, u⟩ => segEmbed part k u

@[simp]
theorem allSegEmbed_apply (part : BlockPartition) (k : Fin part.threads) (u : SegIdx part k) :
    allSegEmbed part ⟨k, u⟩ = segEmbed part k u := rfl

theorem allSegEmbed_injective (part : BlockPartition) :
    Function.Injective (allSegEmbed part) := by
  rintro ⟨k₁, i₁, a₁⟩ ⟨k₂, i₂, a₂⟩ h
  injection h with hb ha
  have hk : k₁ = k₂ := by injection hb
  subst hk
  have hi : i₁ = i₂ := by injection hb
  subst hi
  have ha' : a₁ = a₂ := eq_of_heq ha
  subst ha'
  rfl

/-- Combined index equivalence `AllSegIdx part ⊕ TailIdx part ≃ part.PermIdx`. -/
def permSplitEquiv (part : BlockPartition) : AllSegIdx part ⊕ TailIdx part ≃ part.PermIdx where
  toFun
    | Sum.inl u => allSegEmbed part u
    | Sum.inr t => tailEmbed part t
  invFun
    | ⟨.seg k i, a⟩ => Sum.inl ⟨k, ⟨i, a⟩⟩
    | ⟨.sep s, a⟩ => Sum.inr ⟨.sep s, a⟩
    | ⟨.glob, a⟩ => Sum.inr ⟨.glob, a⟩
  left_inv := by rintro (⟨k, i, a⟩ | ⟨⟨s | _⟩, a⟩) <;> rfl
  right_inv := by rintro ⟨(⟨k, i⟩ | s | _), a⟩ <;> rfl

@[simp]
theorem permSplitEquiv_inl (part : BlockPartition) (u : AllSegIdx part) :
    permSplitEquiv part (Sum.inl u) = allSegEmbed part u := rfl

@[simp]
theorem permSplitEquiv_inr (part : BlockPartition) (t : TailIdx part) :
    permSplitEquiv part (Sum.inr t) = tailEmbed part t := rfl

/-- Block-diagonal matrix $\Gamma = \mathrm{diag}(\Gamma_1, \dots, \Gamma_p)$ on `AllSegIdx`. -/
def allGammaMatrix {part : BlockPartition} (K : BlockTridiagArrowKKT part) :
    Matrix (AllSegIdx part) (AllSegIdx part) ℝ :=
  K.permutedMatrix.submatrix (allSegEmbed part) (allSegEmbed part)

@[simp]
theorem allGammaMatrix_apply {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (u v : AllSegIdx part) :
    allGammaMatrix K u v = K.permutedMatrix (allSegEmbed part u) (allSegEmbed part v) := rfl

/-- Off-diagonal coupling block $C = [C_1, \dots, C_p]$ between `TailIdx` and `AllSegIdx`. -/
def allCrossMatrix {part : BlockPartition} (K : BlockTridiagArrowKKT part) :
    Matrix (TailIdx part) (AllSegIdx part) ℝ :=
  K.permutedMatrix.submatrix (tailEmbed part) (allSegEmbed part)

@[simp]
theorem allCrossMatrix_apply {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (t : TailIdx part) (u : AllSegIdx part) :
    allCrossMatrix K t u = K.permutedMatrix (tailEmbed part t) (allSegEmbed part u) := rfl

/-- Block-diagonal Cholesky factor
$\hat{\Gamma} = \mathrm{diag}(\hat{\Gamma}_1, \dots, \hat{\Gamma}_p)$ on `AllSegIdx`. -/
noncomputable def allGammaHat {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) : Matrix (AllSegIdx part) (AllSegIdx part) ℝ :=
  Matrix.of fun ⟨k₁, u⟩ ⟨k₂, v⟩ ↦
    if hk : k₁ = k₂ then gammaHat K hPsi k₁ u (hk ▸ v) else 0

@[simp]
theorem allGammaHat_apply_same {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (u v : SegIdx part k) :
    allGammaHat K hPsi ⟨k, u⟩ ⟨k, v⟩ = gammaHat K hPsi k u v := by
  simp [allGammaHat]

@[simp]
theorem allGammaHat_apply_ne {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) {k₁ k₂ : Fin part.threads} (hk : k₁ ≠ k₂)
    (u : SegIdx part k₁) (v : SegIdx part k₂) :
    allGammaHat K hPsi ⟨k₁, u⟩ ⟨k₂, v⟩ = 0 := by
  simp [allGammaHat, hk]

/-- Block-diagonal inverse
$\hat{\Gamma}^{-1} = \mathrm{diag}(\hat{\Gamma}_1^{-1}, \dots, \hat{\Gamma}_p^{-1})$. -/
noncomputable def allGammaHatInv {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) : Matrix (AllSegIdx part) (AllSegIdx part) ℝ :=
  Matrix.of fun ⟨k₁, u⟩ ⟨k₂, v⟩ ↦
    if hk : k₁ = k₂ then (gammaHat K hPsi k₁)⁻¹ u (hk ▸ v) else 0

@[simp]
theorem allGammaHatInv_apply_same {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (u v : SegIdx part k) :
    allGammaHatInv K hPsi ⟨k, u⟩ ⟨k, v⟩ = (gammaHat K hPsi k)⁻¹ u v := by
  simp [allGammaHatInv]

@[simp]
theorem allGammaHatInv_apply_ne {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) {k₁ k₂ : Fin part.threads} (hk : k₁ ≠ k₂)
    (u : SegIdx part k₁) (v : SegIdx part k₂) :
    allGammaHatInv K hPsi ⟨k₁, u⟩ ⟨k₂, v⟩ = 0 := by
  simp [allGammaHatInv, hk]

theorem allGammaHat_mul_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) :
    allGammaHat K hPsi * (allGammaHat K hPsi)ᵀ = allGammaMatrix K := by
  ext ⟨k₁, u⟩ ⟨k₂, v⟩
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  by_cases hk : k₁ = k₂
  · subst hk
    rw [Finset.sum_eq_single k₁]
    · have hgram := congrFun (congrFun (gammaHat_mul_transpose K hPsi k₁) u) v
      rw [Matrix.mul_apply, gammaMatrix_apply] at hgram
      simpa [allGammaHat] using hgram
    · intro k _ hkk₁
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      simp [allGammaHat, Ne.symm hkk₁]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · have hzero : allGammaMatrix K ⟨k₁, u⟩ ⟨k₂, v⟩ = 0 := by
      rw [allGammaMatrix_apply, allSegEmbed_apply, allSegEmbed_apply,
        segEmbed_apply, segEmbed_apply]
      exact K.permutedMatrix_seg_seg_eq_zero_of_ne hk u.1 v.1 u.2 v.2
    rw [hzero]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases h1 : k₁ = k
    · subst h1
      rw [allGammaHat_apply_same, Matrix.transpose_apply,
        allGammaHat_apply_ne K hPsi (Ne.symm hk), mul_zero]
    · rw [allGammaHat_apply_ne K hPsi h1, zero_mul]

theorem allGammaHat_inv_mul {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) :
    allGammaHatInv K hPsi * allGammaHat K hPsi = 1 := by
  ext ⟨k₁, u⟩ ⟨k₂, v⟩
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  by_cases hk : k₁ = k₂
  · subst hk
    rw [Finset.sum_eq_single k₁]
    · have hinv := congrFun (congrFun (gammaHat_inv_mul K hPsi k₁) u) v
      simpa [allGammaHatInv, allGammaHat, Matrix.mul_apply, Matrix.one_apply] using hinv
    · intro k _ hkk₁
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      simp [allGammaHatInv, Ne.symm hkk₁]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · have hne : (⟨k₁, u⟩ : AllSegIdx part) ≠ ⟨k₂, v⟩ := fun h ↦ hk (congrArg Sigma.fst h)
    rw [Matrix.one_apply_ne hne]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases h1 : k₁ = k
    · subst h1; simp [allGammaHat, hk]
    · simp [allGammaHatInv, h1]

theorem allGammaHat_mul_inv {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) :
    allGammaHat K hPsi * allGammaHatInv K hPsi = 1 := by
  ext ⟨k₁, u⟩ ⟨k₂, v⟩
  rw [Matrix.mul_apply, Fintype.sum_sigma]
  by_cases hk : k₁ = k₂
  · subst hk
    rw [Finset.sum_eq_single k₁]
    · have hinv := congrFun (congrFun (gammaHat_mul_inv K hPsi k₁) u) v
      simpa [allGammaHatInv, allGammaHat, Matrix.mul_apply, Matrix.one_apply] using hinv
    · intro k _ hkk₁
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      simp [allGammaHat, Ne.symm hkk₁]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  · have hne : (⟨k₁, u⟩ : AllSegIdx part) ≠ ⟨k₂, v⟩ := fun h ↦ hk (congrArg Sigma.fst h)
    rw [Matrix.one_apply_ne hne]
    refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun w _ ↦ ?_
    by_cases h1 : k₁ = k
    · subst h1; simp [allGammaHatInv, hk]
    · simp [allGammaHat, h1]

/-- Exact inverse formula `allGammaMatrix⁻¹ = allGammaHatInvᵀ * allGammaHatInv`. -/
theorem allGammaMatrix_inv_eq {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) :
    (allGammaMatrix K)⁻¹ = (allGammaHatInv K hPsi)ᵀ * allGammaHatInv K hPsi := by
  have hG : (allGammaMatrix K).PosDef :=
    (K.permutedMatrix_posDef hPsi).submatrix (allSegEmbed_injective part)
  let _ : Invertible (allGammaMatrix K) := hG.isUnit.invertible
  refine Matrix.inv_eq_right_inv (A := allGammaMatrix K)
    (B := (allGammaHatInv K hPsi)ᵀ * allGammaHatInv K hPsi) ?_
  calc allGammaMatrix K * ((allGammaHatInv K hPsi)ᵀ * allGammaHatInv K hPsi)
      = (allGammaHat K hPsi * (allGammaHat K hPsi)ᵀ) *
          ((allGammaHatInv K hPsi)ᵀ * allGammaHatInv K hPsi) := by
        rw [allGammaHat_mul_transpose]
    _ = allGammaHat K hPsi *
          (((allGammaHat K hPsi)ᵀ * (allGammaHatInv K hPsi)ᵀ) * allGammaHatInv K hPsi) := by
        simp only [Matrix.mul_assoc]
    _ = allGammaHat K hPsi * ((1 : Matrix (AllSegIdx part) (AllSegIdx part) ℝ) *
          allGammaHatInv K hPsi) := by
        rw [← Matrix.transpose_mul, allGammaHat_inv_mul K hPsi, Matrix.transpose_one]
    _ = 1 := by rw [Matrix.one_mul, allGammaHat_mul_inv K hPsi]

/-- `omegaTilde K hPsi` equals the Schur complement `omega0 K - C * Γ⁻¹ * Cᵀ`. -/
theorem omegaTilde_eq_schurComplement {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) :
    omegaTilde K hPsi =
      omega0 K - allCrossMatrix K * (allGammaMatrix K)⁻¹ * (allCrossMatrix K)ᵀ := by
  rw [omegaTilde_def, allGammaMatrix_inv_eq K hPsi]
  congr 1
  ext t₁ t₂
  rw [Matrix.sum_apply, Matrix.mul_assoc]
  have hC : (allCrossMatrix K * (allGammaHatInv K hPsi)ᵀ) =
      Matrix.of fun t ⟨k, u⟩ ↦ piHat K hPsi k t u := by
    ext t ⟨k, u⟩
    rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single k]
    · simp only [Matrix.of_apply, piHat_def, Matrix.mul_apply, Matrix.transpose_apply,
        allCrossMatrix_apply, allSegEmbed_apply, crossBlock_apply, allGammaHatInv,
        ↓reduceDIte]
    · intro k' _ hk'
      refine Finset.sum_eq_zero fun w _ ↦ ?_
      simp [allGammaHatInv, Matrix.transpose_apply, hk'.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hCT : ((allGammaHatInv K hPsi) * (allCrossMatrix K)ᵀ) =
      (allCrossMatrix K * (allGammaHatInv K hPsi)ᵀ)ᵀ := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  have hprod : (allCrossMatrix K * ((allGammaHatInv K hPsi)ᵀ *
      (allGammaHatInv K hPsi * (allCrossMatrix K)ᵀ))) t₁ t₂ =
      ((allCrossMatrix K * (allGammaHatInv K hPsi)ᵀ) *
        (allCrossMatrix K * (allGammaHatInv K hPsi)ᵀ)ᵀ) t₁ t₂ := by
    rw [← hCT]
    simp only [Matrix.mul_assoc]
  have hrhs : ((allCrossMatrix K * (allGammaHatInv K hPsi)ᵀ) *
      (allCrossMatrix K * (allGammaHatInv K hPsi)ᵀ)ᵀ) t₁ t₂ =
      ∑ k : Fin part.threads, (piHat K hPsi k * (piHat K hPsi k)ᵀ) t₁ t₂ := by
    rw [hC, Matrix.mul_apply, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [Matrix.mul_apply, Matrix.transpose_apply]
  calc (∑ k : Fin part.threads, (piHat K hPsi k * (piHat K hPsi k)ᵀ) t₁ t₂)
      = ((allCrossMatrix K * (allGammaHatInv K hPsi)ᵀ) *
          (allCrossMatrix K * (allGammaHatInv K hPsi)ᵀ)ᵀ) t₁ t₂ := hrhs.symm
    _ = (allCrossMatrix K * ((allGammaHatInv K hPsi)ᵀ * allGammaHatInv K hPsi *
          (allCrossMatrix K)ᵀ)) t₁ t₂ := by
        rw [← hprod, Matrix.mul_assoc ((allGammaHatInv K hPsi)ᵀ)]

/-- Reindexing $\hat{\Psi}$ along `permSplitEquiv` yields the symmetric $2 \times 2$ block matrix
`fromBlocks allGammaMatrix allCrossMatrixᵀ allCrossMatrix omega0`. -/
theorem permutedMatrix_submatrix_permSplitEquiv {part : BlockPartition}
    (K : BlockTridiagArrowKKT part) :
    K.permutedMatrix.submatrix (permSplitEquiv part) (permSplitEquiv part) =
      Matrix.fromBlocks (allGammaMatrix K) (allCrossMatrix K)ᵀ (allCrossMatrix K) (omega0 K) := by
  ext (u | t) (v | s)
  · rfl
  · change K.permutedMatrix (allSegEmbed part u) (tailEmbed part s) =
      K.permutedMatrix (tailEmbed part s) (allSegEmbed part u)
    exact K.permutedMatrix_isSymm.apply _ _
  · rfl
  · rfl

/-- Positive definiteness of the intermediate Schur complement $\tilde{\Omega}$. -/
theorem omegaTilde_posDef {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) : (omegaTilde K hPsi).PosDef := by
  rw [omegaTilde_eq_schurComplement K hPsi]
  have hblk : (Matrix.fromBlocks (allGammaMatrix K) (allCrossMatrix K)ᵀ
      (allCrossMatrix K) (omega0 K)).PosDef := by
    rw [← permutedMatrix_submatrix_permSplitEquiv K]
    exact (K.permutedMatrix_posDef hPsi).submatrix (permSplitEquiv part).injective
  exact posDef_schurComplement_of_fromBlocks hblk

/-- Diagonal separator block $\tilde{A}_{s+2}$ in $\tilde{\Omega}$ (Eq. `(7a)`/`(7c)`). -/
noncomputable def aTilde {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1)) :
    Matrix (Fin (part.sepDim s)) (Fin (part.sepDim s)) ℝ :=
  K.A s -
    (∑ i : Fin (part.segLen ⟨s.val + 1, by omega⟩), bHatT K hPsi s i * (bHatT K hPsi s i)ᵀ) -
    fHat K hPsi s * (fHat K hPsi s)ᵀ

/-- Subdiagonal separator fill-in block $\tilde{H}_{s+2}$ in $\tilde{\Omega}$ (Eq. `(7b)`). -/
noncomputable def hTilde {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 2)) :
    Matrix (Fin (part.sepDim ⟨s.val + 1, by omega⟩)) (Fin (part.sepDim ⟨s.val, by omega⟩)) ℝ :=
  -(fHat K hPsi ⟨s.val + 1, by omega⟩ *
    (bHatT K hPsi ⟨s.val, by omega⟩
      ⟨part.segLen ⟨s.val + 1, by omega⟩ - 1, Nat.sub_lt (part.segLen_pos _) Nat.one_pos⟩)ᵀ)

/-- Global-to-separator block $\tilde{Q}_{s+2}$ in $\tilde{\Omega}$ (Eq. `(7a)`/`(7c)`). -/
noncomputable def qTilde {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1)) :
    Matrix (Fin part.globalDim) (Fin (part.sepDim s)) ℝ :=
  K.Q s -
    (∑ i : Fin (part.segLen ⟨s.val + 1, by omega⟩),
      gHat K hPsi ⟨s.val + 1, by omega⟩ i * (bHatT K hPsi s i)ᵀ) -
    gHat K hPsi ⟨s.val, by omega⟩
      ⟨part.segLen ⟨s.val, by omega⟩ - 1, Nat.sub_lt (part.segLen_pos _) Nat.one_pos⟩ *
      (fHat K hPsi s)ᵀ

/-- Per-segment global Schur update $\tilde{R}_k = -\sum_i \hat{G}_{ik} \hat{G}_{ik}^\top$
(Eq. `(7b)`). -/
noncomputable def rTildeSeg {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) :
    Matrix (Fin part.globalDim) (Fin part.globalDim) ℝ :=
  -(∑ i : Fin (part.segLen k), gHat K hPsi k i * (gHat K hPsi k i)ᵀ)

/-- Updated global block $\tilde{R} = R + \sum_{k=1}^p \tilde{R}_k$ (Eq. `(7d)`). -/
noncomputable def rTilde {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) :
    Matrix (Fin part.globalDim) (Fin part.globalDim) ℝ :=
  K.R + ∑ k : Fin part.threads, rTildeSeg K hPsi k

/-- Exact block verification of Eq. `(7a)`/`(7c)` for $\tilde{A}_{s+2}$ in $\tilde{\Omega}$. -/
theorem omegaTilde_sep_diag {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1)) (a b : Fin (part.sepDim s)) :
    omegaTilde K hPsi ⟨.sep s, a⟩ ⟨.sep s, b⟩ = aTilde K hPsi s a b := by
  let ks : Fin part.threads := ⟨s.val, by omega⟩
  let ksp1 : Fin part.threads := ⟨s.val + 1, by omega⟩
  let last : Fin (part.segLen ks) :=
    ⟨part.segLen ks - 1, Nat.sub_lt (part.segLen_pos ks) Nat.one_pos⟩
  have hne : ks ≠ ksp1 := fun h ↦ by have := congrArg Fin.val h; simp [ks, ksp1] at this
  have h0 : omega0 K ⟨.sep s, a⟩ ⟨.sep s, b⟩ = K.A s a b := by
    rw [omega0_apply, tailEmbed_sep]
    exact K.permutedMatrix_sep_sep_diag s a b
  rw [omegaTilde_def, Matrix.sub_apply, Matrix.sum_apply, h0]
  have hsum : (∑ k : Fin part.threads,
      (piHat K hPsi k * (piHat K hPsi k)ᵀ) ⟨.sep s, a⟩ ⟨.sep s, b⟩) =
      (∑ i : Fin (part.segLen ksp1), (bHatT K hPsi s i * (bHatT K hPsi s i)ᵀ) a b) +
        (fHat K hPsi s * (fHat K hPsi s)ᵀ) a b := by
    have hsplit : ∀ k : Fin part.threads,
        (piHat K hPsi k * (piHat K hPsi k)ᵀ) ⟨.sep s, a⟩ ⟨.sep s, b⟩ =
          if k = ksp1 then
            ∑ i : Fin (part.segLen ksp1), (bHatT K hPsi s i * (bHatT K hPsi s i)ᵀ) a b
          else if k = ks then (fHat K hPsi s * (fHat K hPsi s)ᵀ) a b
          else 0 := by
      intro k
      by_cases h1 : k = ksp1
      · subst h1
        simp only [↓reduceIte, Matrix.mul_apply, sum_segIdx, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [bHatT_apply, bHatT_apply]
      · by_cases h0' : k = ks
        · subst h0'
          simp only [hne, ↓reduceIte, Matrix.mul_apply, sum_segIdx, Matrix.transpose_apply]
          rw [Finset.sum_eq_single last]
          · refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [fHat_apply, fHat_apply]
          · intro i _ hil
            refine Finset.sum_eq_zero fun c _ ↦ ?_
            have hlt : i.val + 1 < part.segLen ks := by
              have := i.isLt
              have hneLast : i.val ≠ part.segLen ks - 1 :=
                fun hv ↦ hil (Fin.ext (by dsimp [last]; exact hv))
              omega
            rw [piHat_sep_left_lt_last_eq_zero K hPsi s i.val hlt a c, zero_mul]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        · simp only [h1, h0', ↓reduceIte]
          rw [Matrix.mul_apply, sum_segIdx]
          refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
          have hk0 : k.val ≠ s.val := fun hv ↦ h0' (Fin.ext hv)
          have hk1 : k.val ≠ s.val + 1 := fun hv ↦ h1 (Fin.ext hv)
          rw [piHat_sep_eq_zero_of_ne K hPsi s k hk0 hk1 i.val i.isLt a c, zero_mul]
    rw [Finset.sum_congr rfl fun k _ ↦ hsplit k]
    have hsplit2 : ∀ k : Fin part.threads,
        (if k = ksp1 then
          ∑ i : Fin (part.segLen ksp1), (bHatT K hPsi s i * (bHatT K hPsi s i)ᵀ) a b
        else if k = ks then (fHat K hPsi s * (fHat K hPsi s)ᵀ) a b
        else 0) =
          (if k = ksp1 then
            ∑ i : Fin (part.segLen ksp1), (bHatT K hPsi s i * (bHatT K hPsi s i)ᵀ) a b
          else 0) +
          (if k = ks then (fHat K hPsi s * (fHat K hPsi s)ᵀ) a b else 0) := by
      intro k
      by_cases h1 : k = ksp1
      · subst h1; simp [hne.symm]
      · by_cases h0' : k = ks
        · subst h0'; simp [hne]
        · simp [h1, h0']
    rw [Finset.sum_congr rfl fun k _ ↦ hsplit2 k, Finset.sum_add_distrib]
    simp
  rw [hsum, aTilde]
  simp only [Matrix.sub_apply, Matrix.sum_apply]
  ring

/-- Exact block verification of Eq. `(7b)` for $\tilde{H}_{s+2}$ in $\tilde{\Omega}$. -/
theorem omegaTilde_sep_subdiag {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 2))
    (a : Fin (part.sepDim ⟨s.val + 1, by omega⟩))
    (b : Fin (part.sepDim ⟨s.val, by omega⟩)) :
    omegaTilde K hPsi ⟨.sep ⟨s.val + 1, by omega⟩, a⟩ ⟨.sep ⟨s.val, by omega⟩, b⟩ =
      hTilde K hPsi s a b := by
  let s0 : Fin (part.threads - 1) := ⟨s.val, by omega⟩
  let s1 : Fin (part.threads - 1) := ⟨s.val + 1, by omega⟩
  let k1 : Fin part.threads := ⟨s.val + 1, by omega⟩
  let last : Fin (part.segLen k1) :=
    ⟨part.segLen k1 - 1, Nat.sub_lt (part.segLen_pos k1) Nat.one_pos⟩
  have h0 : omega0 K ⟨.sep s1, a⟩ ⟨.sep s0, b⟩ = 0 := by
    have hne : s1 ≠ s0 := fun h ↦ by have := congrArg Fin.val h; simp [s1, s0] at this
    rw [omega0_apply, tailEmbed_sep, tailEmbed_sep]
    exact K.permutedMatrix_sep_sep_eq_zero hne a b
  rw [omegaTilde_def, Matrix.sub_apply, Matrix.sum_apply, h0, zero_sub]
  rw [Finset.sum_eq_single k1]
  · rw [Matrix.mul_apply, sum_segIdx, Finset.sum_eq_single last]
    · simp only [hTilde, Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply]
      congr 1
    · intro i _ hil
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      have hlt : i.val + 1 < part.segLen k1 := by
        have := i.isLt
        have : i.val ≠ part.segLen k1 - 1 := fun hv ↦ hil (Fin.ext (by dsimp [last]; exact hv))
        omega
      rw [piHat_sep_left_lt_last_eq_zero K hPsi s1 i.val hlt a c, zero_mul]
    · intro hm; exact False.elim (hm (Finset.mem_univ _))
  · intro k _ hkk1
    rw [Matrix.mul_apply, sum_segIdx]
    refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hk0 : k.val = s0.val
    · have hk1ne : k.val ≠ s1.val := by simp [s0, s1] at hk0 ⊢; omega
      have hk1ne2 : k.val ≠ s1.val + 1 := by simp [s0, s1] at hk0 ⊢; omega
      rw [piHat_sep_eq_zero_of_ne K hPsi s1 k hk1ne hk1ne2 i.val i.isLt a c, zero_mul]
    · have hk0ne2 : k.val ≠ s0.val + 1 :=
        fun hv ↦ hkk1 (Fin.ext (by dsimp [s0, k1] at hv ⊢; exact hv))
      have hzs := piHat_sep_eq_zero_of_ne K hPsi s0 k hk0 hk0ne2 i.val i.isLt b c
      rw [Matrix.transpose_apply]
      change piHat K hPsi k ⟨.sep s1, a⟩ ⟨i, c⟩ * piHat K hPsi k ⟨.sep s0, b⟩ ⟨i, c⟩ = 0
      rw [hzs, mul_zero]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Block-tridiagonal sparsity of $\tilde{\Omega}$: for `s₁ + 1 < s₂`,
`omegaTilde K hPsi ⟨.sep s₂, a⟩ ⟨.sep s₁, b⟩ = 0`. -/
theorem omegaTilde_sep_eq_zero_of_subdiag_gt {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) {s₁ s₂ : Fin (part.threads - 1)} (hs : s₁.val + 1 < s₂.val)
    (a : Fin (part.sepDim s₂)) (b : Fin (part.sepDim s₁)) :
    omegaTilde K hPsi ⟨.sep s₂, a⟩ ⟨.sep s₁, b⟩ = 0 := by
  have h0 : omega0 K ⟨.sep s₂, a⟩ ⟨.sep s₁, b⟩ = 0 := by
    have hne : s₂ ≠ s₁ := fun h ↦ by have := congrArg Fin.val h; omega
    rw [omega0_apply, tailEmbed_sep, tailEmbed_sep]
    exact K.permutedMatrix_sep_sep_eq_zero hne a b
  rw [omegaTilde_def, Matrix.sub_apply, Matrix.sum_apply, h0, zero_sub, neg_eq_zero]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Matrix.mul_apply, sum_segIdx]
  refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases h1 : k.val = s₁.val ∨ k.val = s₁.val + 1
  · have h20 : k.val ≠ s₂.val := by omega
    have h21 : k.val ≠ s₂.val + 1 := by omega
    rw [piHat_sep_eq_zero_of_ne K hPsi s₂ k h20 h21 i.val i.isLt a c, zero_mul]
  · push Not at h1
    have hzs := piHat_sep_eq_zero_of_ne K hPsi s₁ k h1.1 h1.2 i.val i.isLt b c
    rw [Matrix.transpose_apply]
    change piHat K hPsi k ⟨.sep s₂, a⟩ ⟨i, c⟩ * piHat K hPsi k ⟨.sep s₁, b⟩ ⟨i, c⟩ = 0
    rw [hzs, mul_zero]

/-- Exact block verification of Eq. `(7a)`/`(7c)` for $\tilde{Q}_{s+2}$ in $\tilde{\Omega}$. -/
theorem omegaTilde_glob_sep {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1))
    (a : Fin part.globalDim) (b : Fin (part.sepDim s)) :
    omegaTilde K hPsi ⟨.glob, a⟩ ⟨.sep s, b⟩ = qTilde K hPsi s a b := by
  let ks : Fin part.threads := ⟨s.val, by omega⟩
  let ksp1 : Fin part.threads := ⟨s.val + 1, by omega⟩
  let last : Fin (part.segLen ks) :=
    ⟨part.segLen ks - 1, Nat.sub_lt (part.segLen_pos ks) Nat.one_pos⟩
  have hne : ks ≠ ksp1 := fun h ↦ by have := congrArg Fin.val h; simp [ks, ksp1] at this
  have h0 : omega0 K ⟨.glob, a⟩ ⟨.sep s, b⟩ = K.Q s a b := by
    rw [omega0_apply, tailEmbed_glob, tailEmbed_sep, K.permutedMatrix_glob_sep]
  rw [omegaTilde_def, Matrix.sub_apply, Matrix.sum_apply, h0]
  have hsum : (∑ k : Fin part.threads,
      (piHat K hPsi k * (piHat K hPsi k)ᵀ) ⟨.glob, a⟩ ⟨.sep s, b⟩) =
      (∑ i : Fin (part.segLen ksp1), (gHat K hPsi ksp1 i * (bHatT K hPsi s i)ᵀ) a b) +
        (gHat K hPsi ks last * (fHat K hPsi s)ᵀ) a b := by
    have hsplit : ∀ k : Fin part.threads,
        (piHat K hPsi k * (piHat K hPsi k)ᵀ) ⟨.glob, a⟩ ⟨.sep s, b⟩ =
          if k = ksp1 then
            ∑ i : Fin (part.segLen ksp1), (gHat K hPsi ksp1 i * (bHatT K hPsi s i)ᵀ) a b
          else if k = ks then (gHat K hPsi ks last * (fHat K hPsi s)ᵀ) a b
          else 0 := by
      intro k
      by_cases h1 : k = ksp1
      · subst h1
        simp only [↓reduceIte, Matrix.mul_apply, sum_segIdx, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [gHat_apply, bHatT_apply]
      · by_cases h0' : k = ks
        · subst h0'
          simp only [hne, ↓reduceIte, Matrix.mul_apply, sum_segIdx, Matrix.transpose_apply]
          rw [Finset.sum_eq_single last]
          · refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [gHat_apply, fHat_apply]
          · intro i _ hil
            refine Finset.sum_eq_zero fun c _ ↦ ?_
            have hlt : i.val + 1 < part.segLen ks := by
              have := i.isLt
              have hneLast : i.val ≠ part.segLen ks - 1 :=
                fun hv ↦ hil (Fin.ext (by dsimp [last]; exact hv))
              omega
            rw [piHat_sep_left_lt_last_eq_zero K hPsi s i.val hlt b c, mul_zero]
          · intro hm; exact False.elim (hm (Finset.mem_univ _))
        · simp only [h1, h0', ↓reduceIte]
          rw [Matrix.mul_apply, sum_segIdx]
          refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun c _ ↦ ?_
          have hk0 : k.val ≠ s.val := fun hv ↦ h0' (Fin.ext hv)
          have hk1 : k.val ≠ s.val + 1 := fun hv ↦ h1 (Fin.ext hv)
          have hzs := piHat_sep_eq_zero_of_ne K hPsi s k hk0 hk1 i.val i.isLt b c
          rw [Matrix.transpose_apply]
          change piHat K hPsi k ⟨.glob, a⟩ ⟨i, c⟩ * piHat K hPsi k ⟨.sep s, b⟩ ⟨i, c⟩ = 0
          rw [hzs, mul_zero]
    rw [Finset.sum_congr rfl fun k _ ↦ hsplit k]
    have hsplit2 : ∀ k : Fin part.threads,
        (if k = ksp1 then
          ∑ i : Fin (part.segLen ksp1), (gHat K hPsi ksp1 i * (bHatT K hPsi s i)ᵀ) a b
        else if k = ks then (gHat K hPsi ks last * (fHat K hPsi s)ᵀ) a b
        else 0) =
          (if k = ksp1 then
            ∑ i : Fin (part.segLen ksp1), (gHat K hPsi ksp1 i * (bHatT K hPsi s i)ᵀ) a b
          else 0) +
          (if k = ks then (gHat K hPsi ks last * (fHat K hPsi s)ᵀ) a b else 0) := by
      intro k
      by_cases h1 : k = ksp1
      · subst h1; simp [hne.symm]
      · by_cases h0' : k = ks
        · subst h0'; simp [hne]
        · simp [h1, h0']
    rw [Finset.sum_congr rfl fun k _ ↦ hsplit2 k, Finset.sum_add_distrib]
    simp
  rw [hsum, qTilde]
  simp only [Matrix.sub_apply, Matrix.sum_apply]
  ring

/-- Exact block verification of Eq. `(7b)`/`(7d)` for $\tilde{R}$ in $\tilde{\Omega}$. -/
theorem omegaTilde_glob_diag {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (a b : Fin part.globalDim) :
    omegaTilde K hPsi ⟨.glob, a⟩ ⟨.glob, b⟩ = rTilde K hPsi a b := by
  have h0 : omega0 K ⟨.glob, a⟩ ⟨.glob, b⟩ = K.R a b := by
    rw [omega0_apply, tailEmbed_glob]
    exact K.permutedMatrix_glob_glob a b
  rw [omegaTilde_def, Matrix.sub_apply, Matrix.sum_apply, h0, rTilde, Matrix.add_apply,
    Matrix.sum_apply, sub_eq_add_neg, ← Finset.sum_neg_distrib (G := ℝ)]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [rTildeSeg, Matrix.neg_apply, Matrix.sum_apply, Matrix.mul_apply, sum_segIdx]
  congr 1

/-- Sequential Cholesky factor $\hat{\Omega} = \mathrm{chol}(\tilde{\Omega})$. -/
noncomputable def omegaHat {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) : Matrix (TailIdx part) (TailIdx part) ℝ :=
  cholLower (omegaTilde_posDef K hPsi)

theorem omegaHat_def {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) :
    omegaHat K hPsi = cholLower (omegaTilde_posDef K hPsi) := rfl

theorem omegaHat_isLowerTriangular {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) : (omegaHat K hPsi).IsLowerTriangular :=
  cholLower_isLowerTriangular (omegaTilde_posDef K hPsi)

theorem omegaHat_diag_pos {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (t : TailIdx part) : 0 < omegaHat K hPsi t t :=
  cholLower_diag_pos (omegaTilde_posDef K hPsi) t

@[simp]
theorem omegaHat_mul_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) : omegaHat K hPsi * (omegaHat K hPsi)ᵀ = omegaTilde K hPsi :=
  cholLower_mul_transpose (omegaTilde_posDef K hPsi)

theorem omegaHat_det_pos {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) : 0 < (omegaHat K hPsi).det :=
  cholLower_det_pos (omegaTilde_posDef K hPsi)

theorem isUnit_omegaHat {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) : IsUnit (omegaHat K hPsi) :=
  isUnit_cholLower (omegaTilde_posDef K hPsi)

theorem isUnit_omegaHat_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) : IsUnit (omegaHat K hPsi)ᵀ :=
  isUnit_cholLower_transpose (omegaTilde_posDef K hPsi)

@[simp]
theorem omegaHat_inv_mul {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) : (omegaHat K hPsi)⁻¹ * omegaHat K hPsi = 1 :=
  cholLower_inv_mul (omegaTilde_posDef K hPsi)

@[simp]
theorem omegaHat_mul_inv {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) : omegaHat K hPsi * (omegaHat K hPsi)⁻¹ = 1 :=
  cholLower_mul_inv (omegaTilde_posDef K hPsi)

/-- Extracted sequential separator diagonal factors $\hat{A}_{s+2}$ from $\hat{\Omega}$. -/
noncomputable def aHat {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1)) :
    Matrix (Fin (part.sepDim s)) (Fin (part.sepDim s)) ℝ :=
  (omegaHat K hPsi).submatrix (fun a ↦ ⟨.sep s, a⟩) (fun b ↦ ⟨.sep s, b⟩)

theorem aHat_apply {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1))
    (a b : Fin (part.sepDim s)) :
    aHat K hPsi s a b = omegaHat K hPsi ⟨.sep s, a⟩ ⟨.sep s, b⟩ := rfl

/-- Extracted sequential subdiagonal fill-in factors $\hat{H}_{s+2}$ ($0 \le s < p - 2$) from
$\hat{\Omega}$. -/
noncomputable def hHat {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 2)) :
    Matrix (Fin (part.sepDim ⟨s.val + 1, by omega⟩)) (Fin (part.sepDim ⟨s.val, by omega⟩)) ℝ :=
  (omegaHat K hPsi).submatrix (fun a ↦ ⟨.sep ⟨s.val + 1, by omega⟩, a⟩)
    (fun b ↦ ⟨.sep ⟨s.val, by omega⟩, b⟩)

theorem hHat_apply {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 2))
    (a : Fin (part.sepDim ⟨s.val + 1, by omega⟩)) (b : Fin (part.sepDim ⟨s.val, by omega⟩)) :
    hHat K hPsi s a b =
      omegaHat K hPsi ⟨.sep ⟨s.val + 1, by omega⟩, a⟩ ⟨.sep ⟨s.val, by omega⟩, b⟩ := rfl

/-- Extracted sequential global separator factors $\hat{Q}_{s+2}$ from $\hat{\Omega}$. -/
noncomputable def qHat {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1)) :
    Matrix (Fin part.globalDim) (Fin (part.sepDim s)) ℝ :=
  (omegaHat K hPsi).submatrix (fun a ↦ ⟨.glob, a⟩) (fun b ↦ ⟨.sep s, b⟩)

theorem qHat_apply {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1))
    (a : Fin part.globalDim) (b : Fin (part.sepDim s)) :
    qHat K hPsi s a b = omegaHat K hPsi ⟨.glob, a⟩ ⟨.sep s, b⟩ := rfl

/-- Extracted sequential global Cholesky factor $\hat{R}$ from $\hat{\Omega}$. -/
noncomputable def rHat {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) : Matrix (Fin part.globalDim) (Fin part.globalDim) ℝ :=
  (omegaHat K hPsi).submatrix (fun a ↦ ⟨.glob, a⟩) (fun b ↦ ⟨.glob, b⟩)

theorem rHat_apply {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (a b : Fin part.globalDim) :
    rHat K hPsi a b = omegaHat K hPsi ⟨.glob, a⟩ ⟨.glob, b⟩ := rfl

theorem aHat_isLowerTriangular {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1)) :
    (aHat K hPsi s).IsLowerTriangular := by
  intro a b hab
  apply omegaHat_isLowerTriangular K hPsi
  exact tailIdx_lt_of_fst_eq (t₁ := ⟨.sep s, a⟩) (t₂ := ⟨.sep s, b⟩) rfl hab

theorem aHat_diag_pos {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1)) (a : Fin (part.sepDim s)) :
    0 < aHat K hPsi s a a :=
  omegaHat_diag_pos K hPsi ⟨.sep s, a⟩

theorem aHat_det_pos {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1)) :
    0 < (aHat K hPsi s).det := by
  rw [Matrix.det_of_isLowerTriangular _ (aHat_isLowerTriangular K hPsi s)]
  exact Finset.prod_pos fun a _ ↦ aHat_diag_pos K hPsi s a

theorem isUnit_aHat_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1)) :
    IsUnit (aHat K hPsi s)ᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  exact isUnit_iff_ne_zero.2 (aHat_det_pos K hPsi s).ne'

theorem rHat_isLowerTriangular {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) : (rHat K hPsi).IsLowerTriangular := by
  intro a b hab
  apply omegaHat_isLowerTriangular K hPsi
  exact tailIdx_lt_of_fst_eq (t₁ := ⟨.glob, a⟩) (t₂ := ⟨.glob, b⟩) rfl hab

theorem rHat_diag_pos {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (a : Fin part.globalDim) : 0 < rHat K hPsi a a :=
  omegaHat_diag_pos K hPsi ⟨.glob, a⟩

theorem rHat_det_pos {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) : 0 < (rHat K hPsi).det := by
  rw [Matrix.det_of_isLowerTriangular _ (rHat_isLowerTriangular K hPsi)]
  exact Finset.prod_pos fun a _ ↦ rHat_diag_pos K hPsi a

theorem isUnit_rHat_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) : IsUnit (rHat K hPsi)ᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  exact isUnit_iff_ne_zero.2 (rHat_det_pos K hPsi).ne'

/-- Block-bidiagonal sparsity of $\hat{\Omega}$: for `j.val + 1 < s.val`,
`omegaHat K hPsi ⟨.sep s, a⟩ ⟨.sep j, b⟩ = 0`. -/
theorem omegaHat_sep_eq_zero_of_subdiag_gt {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) :
    ∀ (j : ℕ) (hj : j < part.threads - 1) (s : Fin (part.threads - 1)) (_hsj : j + 1 < s.val)
      (a : Fin (part.sepDim s)) (b : Fin (part.sepDim ⟨j, hj⟩)),
      omegaHat K hPsi ⟨.sep s, a⟩ ⟨.sep ⟨j, hj⟩, b⟩ = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj s hsj a b
    let jFin : Fin (part.threads - 1) := ⟨j, hj⟩
    have hrow : ∀ c : Fin (part.sepDim jFin),
        (∑ d : Fin (part.sepDim jFin),
          omegaHat K hPsi ⟨.sep s, a⟩ ⟨.sep jFin, d⟩ * aHat K hPsi jFin c d) = 0 := by
      intro c
      have hgram : (omegaHat K hPsi * (omegaHat K hPsi)ᵀ) ⟨.sep s, a⟩ ⟨.sep jFin, c⟩ = 0 := by
        rw [omegaHat_mul_transpose]
        exact omegaTilde_sep_eq_zero_of_subdiag_gt K hPsi hsj a c
      rw [Matrix.mul_apply, sum_tailIdx] at hgram
      have hglob0 : (∑ d : Fin part.globalDim,
          omegaHat K hPsi ⟨.sep s, a⟩ ⟨.glob, d⟩ *
            (omegaHat K hPsi)ᵀ ⟨.glob, d⟩ ⟨.sep jFin, c⟩) = 0 := by
        refine Finset.sum_eq_zero fun d _ ↦ ?_
        have hlt : (⟨.sep s, a⟩ : TailIdx part) < ⟨.glob, d⟩ :=
          tailIdx_lt_of_fst_lt (TailBlock.lt_sep_glob s)
        rw [omegaHat_isLowerTriangular K hPsi hlt, zero_mul]
      rw [hglob0, add_zero] at hgram
      rw [← hgram, Finset.sum_eq_single jFin]
      · refine Finset.sum_congr rfl fun d _ ↦ ?_
        rw [aHat_apply, Matrix.transpose_apply]
      · intro l _ hlj
        rcases lt_or_gt_of_ne hlj with hlt | hgt
        · refine Finset.sum_eq_zero fun d _ ↦ ?_
          have hl1 : l.val + 1 < s.val := by
            have hlj' : l.val < j := hlt
            omega
          rw [ih l.val hlt l.isLt s hl1 a d, zero_mul]
        · refine Finset.sum_eq_zero fun d _ ↦ ?_
          have hlt : (⟨.sep jFin, c⟩ : TailIdx part) < ⟨.sep l, d⟩ :=
            tailIdx_lt_of_fst_lt ((TailBlock.lt_sep_sep_iff jFin l).mpr hgt)
          have hz : omegaHat K hPsi ⟨.sep jFin, c⟩ ⟨.sep l, d⟩ = 0 :=
            omegaHat_isLowerTriangular K hPsi hlt
          rw [Matrix.transpose_apply, hz, mul_zero]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    let rvec : Matrix Unit (Fin (part.sepDim jFin)) ℝ :=
      Matrix.of fun _ d ↦ omegaHat K hPsi ⟨.sep s, a⟩ ⟨.sep jFin, d⟩
    have hmul0 : rvec * (aHat K hPsi jFin)ᵀ = 0 := by
      ext _ c; simpa [rvec, Matrix.mul_apply, Matrix.transpose_apply] using hrow c
    have hdet : IsUnit (aHat K hPsi jFin)ᵀ.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_aHat_transpose K hPsi jFin)
    exact congrFun (congrFun (row_eq_zero_of_mul_transpose_eq_zero hdet rvec hmul0) ()) b

/-- Block entry characterization of $\hat{\Omega}$ in terms of `aHat`, `hHat`, `qHat`, `rHat`. -/
theorem omegaHat_apply_eq {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (t₁ t₂ : TailIdx part) :
    omegaHat K hPsi t₁ t₂ =
      match t₁, t₂ with
      | ⟨.sep s₁, a⟩, ⟨.sep s₂, b⟩ =>
        if h0 : s₁ = s₂ then
          aHat K hPsi s₁ a (b.cast (congrArg part.sepDim h0.symm))
        else if h1 : s₂.val + 1 = s₁.val then
          let hs : s₁ = ⟨s₂.val + 1, by omega⟩ := Fin.ext h1.symm
          hHat K hPsi ⟨s₂.val, by omega⟩ (a.cast (congrArg part.sepDim hs)) b
        else 0
      | ⟨.sep _, _⟩, ⟨.glob, _⟩ => 0
      | ⟨.glob, a⟩, ⟨.sep s, b⟩ => qHat K hPsi s a b
      | ⟨.glob, a⟩, ⟨.glob, b⟩ => rHat K hPsi a b := by
  rcases t₁ with ⟨tb₁, a⟩
  rcases t₂ with ⟨tb₂, b⟩
  cases tb₁ with
  | glob =>
    cases tb₂ with
    | sep s => rfl
    | glob => rfl
  | sep s₁ =>
    cases tb₂ with
    | glob =>
      have hlt : (⟨.sep s₁, a⟩ : TailIdx part) < ⟨.glob, b⟩ :=
        tailIdx_lt_of_fst_lt (TailBlock.lt_sep_glob s₁)
      exact omegaHat_isLowerTriangular K hPsi hlt
    | sep s₂ =>
      by_cases h0 : s₁ = s₂
      · subst h0
        simp only [↓reduceDIte, Fin.cast_refl]
        rfl
      · by_cases h1 : s₂.val + 1 = s₁.val
        · simp only [h0, h1, ↓reduceDIte]
          rcases s₁ with ⟨sv, slt⟩
          dsimp at h1
          subst h1
          rfl
        · simp only [h0, h1, ↓reduceDIte]
          rcases lt_trichotomy s₁.val s₂.val with hlt | heq | hgt
          · have hlt' : (⟨.sep s₁, a⟩ : TailIdx part) < ⟨.sep s₂, b⟩ :=
              tailIdx_lt_of_fst_lt ((TailBlock.lt_sep_sep_iff s₁ s₂).mpr hlt)
            exact omegaHat_isLowerTriangular K hPsi hlt'
          · exact False.elim (h0 (Fin.ext heq))
          · exact omegaHat_sep_eq_zero_of_subdiag_gt K hPsi s₂.val s₂.isLt s₁ (by omega) a b

/-- Sequential Algorithm 1 lines 469–470 (`s = 0`): `aHat 0 * (aHat 0)ᵀ = aTilde 0`. -/
theorem aHat_zero_mul_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (hp : 1 < part.threads) :
    aHat K hPsi ⟨0, by omega⟩ * (aHat K hPsi ⟨0, by omega⟩)ᵀ =
      aTilde K hPsi ⟨0, by omega⟩ := by
  let z : Fin (part.threads - 1) := ⟨0, by omega⟩
  ext a b
  have h := congrFun (congrFun (omegaHat_mul_transpose K hPsi) ⟨.sep z, a⟩) ⟨.sep z, b⟩
  rw [omegaTilde_sep_diag] at h
  rw [Matrix.mul_apply, ← h, Matrix.mul_apply, sum_tailIdx]
  have hglob0 : (∑ c : Fin part.globalDim,
      omegaHat K hPsi ⟨.sep z, a⟩ ⟨.glob, c⟩ *
        (omegaHat K hPsi)ᵀ ⟨.glob, c⟩ ⟨.sep z, b⟩) = 0 :=
    Finset.sum_eq_zero fun c _ ↦ by
      have hlt : (⟨.sep z, a⟩ : TailIdx part) < ⟨.glob, c⟩ :=
        tailIdx_lt_of_fst_lt (TailBlock.lt_sep_glob z)
      rw [omegaHat_isLowerTriangular K hPsi hlt, zero_mul]
  rw [hglob0, add_zero, Finset.sum_eq_single z]
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Matrix.transpose_apply, Matrix.transpose_apply]
    rfl
  · intro l _ hlz
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hl0 : 0 < l.val := Nat.pos_of_ne_zero fun h0 ↦ hlz (Fin.ext (by dsimp [z]; exact h0))
    have hlt : (⟨.sep z, a⟩ : TailIdx part) < ⟨.sep l, c⟩ :=
      tailIdx_lt_of_fst_lt ((TailBlock.lt_sep_sep_iff z l).mpr hl0)
    rw [omegaHat_isLowerTriangular K hPsi hlt, zero_mul]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Sequential Algorithm 1 line 471 (`trsm` with `s < p - 2`):
`hHat s * (aHat s)ᵀ = hTilde s`. -/
theorem hHat_mul_aHat_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 2)) :
    hHat K hPsi s * (aHat K hPsi ⟨s.val, by omega⟩)ᵀ = hTilde K hPsi s := by
  let s0 : Fin (part.threads - 1) := ⟨s.val, by omega⟩
  let s1 : Fin (part.threads - 1) := ⟨s.val + 1, by omega⟩
  ext a b
  have h := congrFun (congrFun (omegaHat_mul_transpose K hPsi) ⟨.sep s1, a⟩) ⟨.sep s0, b⟩
  rw [omegaTilde_sep_subdiag] at h
  rw [Matrix.mul_apply, ← h, Matrix.mul_apply, sum_tailIdx]
  have hglob0 : (∑ c : Fin part.globalDim,
      omegaHat K hPsi ⟨.sep s1, a⟩ ⟨.glob, c⟩ *
        (omegaHat K hPsi)ᵀ ⟨.glob, c⟩ ⟨.sep s0, b⟩) = 0 :=
    Finset.sum_eq_zero fun c _ ↦ by
      have hlt : (⟨.sep s1, a⟩ : TailIdx part) < ⟨.glob, c⟩ :=
        tailIdx_lt_of_fst_lt (TailBlock.lt_sep_glob s1)
      rw [omegaHat_isLowerTriangular K hPsi hlt, zero_mul]
  rw [hglob0, add_zero, Finset.sum_eq_single s0]
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Matrix.transpose_apply, Matrix.transpose_apply, hHat_apply, aHat_apply]
  · intro l _ hls0
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rcases lt_or_gt_of_ne hls0 with hlt | hgt
    · have hl : l.val + 1 < s1.val := by
        change l.val < s0.val at hlt
        dsimp [s0, s1] at hlt ⊢
        omega
      rw [omegaHat_sep_eq_zero_of_subdiag_gt K hPsi l.val l.isLt s1 hl a c, zero_mul]
    · have hlt' : (⟨.sep s0, b⟩ : TailIdx part) < ⟨.sep l, c⟩ :=
        tailIdx_lt_of_fst_lt ((TailBlock.lt_sep_sep_iff s0 l).mpr hgt)
      rw [Matrix.transpose_apply]
      change omegaHat K hPsi ⟨.sep s1, a⟩ ⟨.sep l, c⟩ *
        omegaHat K hPsi ⟨.sep s0, b⟩ ⟨.sep l, c⟩ = 0
      rw [omegaHat_isLowerTriangular K hPsi hlt', mul_zero]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

theorem hHat_eq_mul_inv_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 2)) :
    hHat K hPsi s = hTilde K hPsi s * (aHat K hPsi ⟨s.val, by omega⟩)⁻¹ᵀ := by
  have hdet : IsUnit (aHat K hPsi ⟨s.val, by omega⟩)ᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_aHat_transpose K hPsi _)
  rw [← hHat_mul_aHat_transpose K hPsi s, Matrix.mul_assoc, Matrix.transpose_nonsing_inv,
    Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- Sequential Algorithm 1 lines 470 & 475 (`s + 1`):
`aHat (s + 1) * (aHat (s + 1))ᵀ = aTilde (s + 1) - hHat s * (hHat s)ᵀ`. -/
theorem aHat_succ_mul_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 2)) :
    aHat K hPsi ⟨s.val + 1, by omega⟩ * (aHat K hPsi ⟨s.val + 1, by omega⟩)ᵀ =
      aTilde K hPsi ⟨s.val + 1, by omega⟩ - hHat K hPsi s * (hHat K hPsi s)ᵀ := by
  let s0 : Fin (part.threads - 1) := ⟨s.val, by omega⟩
  let s1 : Fin (part.threads - 1) := ⟨s.val + 1, by omega⟩
  ext a b
  have h := congrFun (congrFun (omegaHat_mul_transpose K hPsi) ⟨.sep s1, a⟩) ⟨.sep s1, b⟩
  rw [omegaTilde_sep_diag] at h
  rw [Matrix.mul_apply] at h
  rw [Matrix.sub_apply, ← h, sum_tailIdx]
  have hglob0 : (∑ c : Fin part.globalDim,
      omegaHat K hPsi ⟨.sep s1, a⟩ ⟨.glob, c⟩ *
        (omegaHat K hPsi)ᵀ ⟨.glob, c⟩ ⟨.sep s1, b⟩) = 0 :=
    Finset.sum_eq_zero fun c _ ↦ by
      have hlt : (⟨.sep s1, a⟩ : TailIdx part) < ⟨.glob, c⟩ :=
        tailIdx_lt_of_fst_lt (TailBlock.lt_sep_glob s1)
      rw [omegaHat_isLowerTriangular K hPsi hlt, zero_mul]
  rw [hglob0, add_zero]
  have hsplit : ∀ l : Fin (part.threads - 1),
      (∑ c : Fin (part.sepDim l),
        omegaHat K hPsi ⟨.sep s1, a⟩ ⟨.sep l, c⟩ *
          (omegaHat K hPsi)ᵀ ⟨.sep l, c⟩ ⟨.sep s1, b⟩) =
        if l = s0 then (hHat K hPsi s * (hHat K hPsi s)ᵀ) a b
        else if l = s1 then (aHat K hPsi s1 * (aHat K hPsi s1)ᵀ) a b
        else 0 := by
    intro l
    by_cases hl0 : l = s0
    · subst hl0
      simp only [↓reduceIte, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [hHat_apply, hHat_apply]
    · by_cases hl1 : l = s1
      · subst hl1
        simp only [hl0, ↓reduceIte, Matrix.mul_apply, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [aHat_apply, aHat_apply]
      · simp only [hl0, hl1, ↓reduceIte]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        rcases lt_or_gt_of_ne hl1 with hlt | hgt
        · have hl2 : l.val + 1 < s1.val := by
            have hne : l.val ≠ s0.val := fun hv ↦ hl0 (Fin.ext hv)
            have : l.val < s1.val := hlt
            simp [s0] at hne; simp [s1] at this ⊢; omega
          rw [omegaHat_sep_eq_zero_of_subdiag_gt K hPsi l.val l.isLt s1 hl2 a c, zero_mul]
        · have hlt' : (⟨.sep s1, b⟩ : TailIdx part) < ⟨.sep l, c⟩ :=
            tailIdx_lt_of_fst_lt ((TailBlock.lt_sep_sep_iff s1 l).mpr hgt)
          rw [Matrix.transpose_apply]
          change omegaHat K hPsi ⟨.sep s1, a⟩ ⟨.sep l, c⟩ *
            omegaHat K hPsi ⟨.sep s1, b⟩ ⟨.sep l, c⟩ = 0
          rw [omegaHat_isLowerTriangular K hPsi hlt', mul_zero]
  rw [Finset.sum_congr rfl fun l _ ↦ hsplit l]
  have hne : s0 ≠ s1 := fun h ↦ by have := congrArg Fin.val h; simp [s0, s1] at this
  have hsplit2 : ∀ l : Fin (part.threads - 1),
      (if l = s0 then (hHat K hPsi s * (hHat K hPsi s)ᵀ) a b
      else if l = s1 then (aHat K hPsi s1 * (aHat K hPsi s1)ᵀ) a b else 0) =
        (if l = s0 then (hHat K hPsi s * (hHat K hPsi s)ᵀ) a b else 0) +
        (if l = s1 then (aHat K hPsi s1 * (aHat K hPsi s1)ᵀ) a b else 0) := fun l ↦ by
    by_cases hl0 : l = s0
    · subst hl0; simp [hne]
    · by_cases hl1 : l = s1
      · subst hl1; simp [hne.symm]
      · simp [hl0, hl1]
  rw [Finset.sum_congr rfl fun l _ ↦ hsplit2 l, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change (aHat K hPsi s1 * (aHat K hPsi s1)ᵀ) a b =
    (hHat K hPsi s * (hHat K hPsi s)ᵀ) a b + (aHat K hPsi s1 * (aHat K hPsi s1)ᵀ) a b -
      (hHat K hPsi s * (hHat K hPsi s)ᵀ) a b
  ring

/-- Sequential Algorithm 1 line 473 (`s = 0`): `qHat 0 * (aHat 0)ᵀ = qTilde 0`. -/
theorem qHat_zero_mul_aHat_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (hp : 1 < part.threads) :
    qHat K hPsi ⟨0, by omega⟩ * (aHat K hPsi ⟨0, by omega⟩)ᵀ = qTilde K hPsi ⟨0, by omega⟩ := by
  let z : Fin (part.threads - 1) := ⟨0, by omega⟩
  ext a b
  have h := congrFun (congrFun (omegaHat_mul_transpose K hPsi) ⟨.glob, a⟩) ⟨.sep z, b⟩
  rw [omegaTilde_glob_sep] at h
  rw [Matrix.mul_apply, ← h, Matrix.mul_apply, sum_tailIdx]
  have hglob0 : (∑ c : Fin part.globalDim,
      omegaHat K hPsi ⟨.glob, a⟩ ⟨.glob, c⟩ * (omegaHat K hPsi)ᵀ ⟨.glob, c⟩ ⟨.sep z, b⟩) = 0 :=
    Finset.sum_eq_zero fun c _ ↦ by
      have hlt : (⟨.sep z, b⟩ : TailIdx part) < ⟨.glob, c⟩ :=
        tailIdx_lt_of_fst_lt (TailBlock.lt_sep_glob z)
      rw [Matrix.transpose_apply]
      change omegaHat K hPsi ⟨.glob, a⟩ ⟨.glob, c⟩ * omegaHat K hPsi ⟨.sep z, b⟩ ⟨.glob, c⟩ = 0
      rw [omegaHat_isLowerTriangular K hPsi hlt, mul_zero]
  rw [hglob0, add_zero, Finset.sum_eq_single z]
  · refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Matrix.transpose_apply, Matrix.transpose_apply, qHat_apply, aHat_apply]
  · intro l _ hlz
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hl0 : 0 < l.val := Nat.pos_of_ne_zero fun h0 ↦ hlz (Fin.ext (by dsimp [z]; exact h0))
    have hlt : (⟨.sep z, b⟩ : TailIdx part) < ⟨.sep l, c⟩ :=
      tailIdx_lt_of_fst_lt ((TailBlock.lt_sep_sep_iff z l).mpr hl0)
    rw [Matrix.transpose_apply]
    change omegaHat K hPsi ⟨.glob, a⟩ ⟨.sep l, c⟩ * omegaHat K hPsi ⟨.sep z, b⟩ ⟨.sep l, c⟩ = 0
    rw [omegaHat_isLowerTriangular K hPsi hlt, mul_zero]
  · intro hm; exact False.elim (hm (Finset.mem_univ _))

/-- Sequential Algorithm 1 lines 473 & 476 (`s + 1`):
`qHat (s + 1) * (aHat (s + 1))ᵀ = qTilde (s + 1) - qHat s * (hHat s)ᵀ`. -/
theorem qHat_succ_mul_aHat_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 2)) :
    qHat K hPsi ⟨s.val + 1, by omega⟩ * (aHat K hPsi ⟨s.val + 1, by omega⟩)ᵀ =
      qTilde K hPsi ⟨s.val + 1, by omega⟩ -
        qHat K hPsi ⟨s.val, by omega⟩ * (hHat K hPsi s)ᵀ := by
  let s0 : Fin (part.threads - 1) := ⟨s.val, by omega⟩
  let s1 : Fin (part.threads - 1) := ⟨s.val + 1, by omega⟩
  ext a b
  have h := congrFun (congrFun (omegaHat_mul_transpose K hPsi) ⟨.glob, a⟩) ⟨.sep s1, b⟩
  rw [omegaTilde_glob_sep] at h; rw [Matrix.mul_apply] at h; rw [Matrix.sub_apply, ← h, sum_tailIdx]
  have hglob0 : (∑ c : Fin part.globalDim,
      omegaHat K hPsi ⟨.glob, a⟩ ⟨.glob, c⟩ * (omegaHat K hPsi)ᵀ ⟨.glob, c⟩ ⟨.sep s1, b⟩) = 0 :=
    Finset.sum_eq_zero fun c _ ↦ by
      have hlt : (⟨.sep s1, b⟩ : TailIdx part) < ⟨.glob, c⟩ :=
        tailIdx_lt_of_fst_lt (TailBlock.lt_sep_glob s1)
      rw [Matrix.transpose_apply]
      change omegaHat K hPsi ⟨.glob, a⟩ ⟨.glob, c⟩ * omegaHat K hPsi ⟨.sep s1, b⟩ ⟨.glob, c⟩ = 0
      rw [omegaHat_isLowerTriangular K hPsi hlt, mul_zero]
  rw [hglob0, add_zero]
  have hsplit : ∀ l : Fin (part.threads - 1),
      (∑ c : Fin (part.sepDim l),
        omegaHat K hPsi ⟨.glob, a⟩ ⟨.sep l, c⟩ * (omegaHat K hPsi)ᵀ ⟨.sep l, c⟩ ⟨.sep s1, b⟩) =
        if l = s0 then (qHat K hPsi s0 * (hHat K hPsi s)ᵀ) a b
        else if l = s1 then (qHat K hPsi s1 * (aHat K hPsi s1)ᵀ) a b else 0 := fun l ↦ by
    by_cases hl0 : l = s0
    · subst hl0; simp only [↓reduceIte, Matrix.mul_apply, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [qHat_apply, hHat_apply]
    · by_cases hl1 : l = s1
      · subst hl1; simp only [hl0, ↓reduceIte, Matrix.mul_apply, Matrix.transpose_apply]
        refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [qHat_apply, aHat_apply]
      · simp only [hl0, hl1, ↓reduceIte]; refine Finset.sum_eq_zero fun c _ ↦ ?_
        rcases lt_or_gt_of_ne hl1 with hlt | hgt
        · have hl2 : l.val + 1 < s1.val := by
            have hne : l.val ≠ s0.val := fun hv ↦ hl0 (Fin.ext hv)
            have : l.val < s1.val := hlt; simp [s0] at hne; simp [s1] at this ⊢; omega
          rw [Matrix.transpose_apply,
            omegaHat_sep_eq_zero_of_subdiag_gt K hPsi l.val l.isLt s1 hl2 b c, mul_zero]
        · have hlt' : (⟨.sep s1, b⟩ : TailIdx part) < ⟨.sep l, c⟩ :=
            tailIdx_lt_of_fst_lt ((TailBlock.lt_sep_sep_iff s1 l).mpr hgt)
          rw [Matrix.transpose_apply]
          change omegaHat K hPsi ⟨.glob, a⟩ ⟨.sep l, c⟩ *
            omegaHat K hPsi ⟨.sep s1, b⟩ ⟨.sep l, c⟩ = 0
          rw [omegaHat_isLowerTriangular K hPsi hlt', mul_zero]
  rw [Finset.sum_congr rfl fun l _ ↦ hsplit l]
  have hne : s0 ≠ s1 := fun h ↦ by have := congrArg Fin.val h; simp [s0, s1] at this
  have hsplit2 : ∀ l : Fin (part.threads - 1),
      (if l = s0 then (qHat K hPsi s0 * (hHat K hPsi s)ᵀ) a b
      else if l = s1 then (qHat K hPsi s1 * (aHat K hPsi s1)ᵀ) a b else 0) =
        (if l = s0 then (qHat K hPsi s0 * (hHat K hPsi s)ᵀ) a b else 0) +
        (if l = s1 then (qHat K hPsi s1 * (aHat K hPsi s1)ᵀ) a b else 0) := fun l ↦ by
    by_cases hl0 : l = s0
    · subst hl0; simp [hne]
    · by_cases hl1 : l = s1
      · subst hl1; simp [hne.symm]
      · simp [hl0, hl1]
  rw [Finset.sum_congr rfl fun l _ ↦ hsplit2 l, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  change (qHat K hPsi s1 * (aHat K hPsi s1)ᵀ) a b =
    (qHat K hPsi s0 * (hHat K hPsi s)ᵀ) a b + (qHat K hPsi s1 * (aHat K hPsi s1)ᵀ) a b -
      (qHat K hPsi s0 * (hHat K hPsi s)ᵀ) a b
  ring

/-- Sequential Algorithm 1 lines 477–480:
`rHat * (rHat)ᵀ = rTilde - ∑ s, qHat s * (qHat s)ᵀ`. -/
theorem rHat_mul_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) :
    rHat K hPsi * (rHat K hPsi)ᵀ =
      rTilde K hPsi - ∑ s : Fin (part.threads - 1), qHat K hPsi s * (qHat K hPsi s)ᵀ := by
  ext a b
  have h := congrFun (congrFun (omegaHat_mul_transpose K hPsi) ⟨.glob, a⟩) ⟨.glob, b⟩
  rw [omegaTilde_glob_diag, Matrix.mul_apply] at h
  rw [Matrix.sub_apply, Matrix.sum_apply, ← h, sum_tailIdx]
  have h1 : (∑ s : Fin (part.threads - 1), ∑ c : Fin (part.sepDim s),
      omegaHat K hPsi ⟨.glob, a⟩ ⟨.sep s, c⟩ *
        (omegaHat K hPsi)ᵀ ⟨.sep s, c⟩ ⟨.glob, b⟩) =
      ∑ s : Fin (part.threads - 1), (qHat K hPsi s * (qHat K hPsi s)ᵀ) a b := by
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Matrix.transpose_apply, Matrix.transpose_apply, qHat_apply, qHat_apply]
  have h2 : (∑ c : Fin part.globalDim,
      omegaHat K hPsi ⟨.glob, a⟩ ⟨.glob, c⟩ *
        (omegaHat K hPsi)ᵀ ⟨.glob, c⟩ ⟨.glob, b⟩) =
      (rHat K hPsi * (rHat K hPsi)ᵀ) a b := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Matrix.transpose_apply, Matrix.transpose_apply, rHat_apply, rHat_apply]
  rw [h1, h2]
  ring

theorem rHat_schur_posDef {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) :
    (rTilde K hPsi - ∑ s : Fin (part.threads - 1), qHat K hPsi s * (qHat K hPsi s)ᵀ).PosDef := by
  have hdet : IsUnit (rHat K hPsi)ᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_rHat_transpose K hPsi)
  exact posDef_of_gram_isUnit_transpose (rHat_mul_transpose K hPsi) hdet

theorem rHat_eq_cholLower {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) :
    rHat K hPsi = cholLower (rHat_schur_posDef K hPsi) :=
  cholLower_eq_of_mul_transpose (rHat_schur_posDef K hPsi)
    (rHat_isLowerTriangular K hPsi) (rHat_diag_pos K hPsi)
    (rHat_mul_transpose K hPsi)

end SchurComplementAndSeq

/-! ### 4. Full Lower-Triangular Factor $\hat{L}$ and Algorithm 1 Equivalence -/

section FullFactorization

/-- Full permuted Cholesky factor $\hat{L}$ of $\hat{\Psi}$ assembled from $\hat{\Gamma}_k$,
$\hat{\Pi}_k$, and $\hat{\Omega}$ (block-arrow factor structure, Equations `(4)`–`(8)`). -/
noncomputable def lHat {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) : Matrix part.PermIdx part.PermIdx ℝ :=
  Matrix.of fun p₁ p₂ ↦
    match p₁, p₂ with
    | ⟨.seg k₁ i₁, a⟩, ⟨.seg k₂ i₂, b⟩ =>
      if hk : k₁ = k₂ then
        gammaHat K hPsi k₁ ⟨i₁, a⟩ (hk ▸ (⟨i₂, b⟩ : SegIdx part k₂))
      else 0
    | ⟨.seg _ _, _⟩, ⟨.sep _, _⟩ => 0
    | ⟨.seg _ _, _⟩, ⟨.glob, _⟩ => 0
    | ⟨.sep s, a⟩, ⟨.seg k i, b⟩ => piHat K hPsi k ⟨.sep s, a⟩ ⟨i, b⟩
    | ⟨.glob, a⟩, ⟨.seg k i, b⟩ => piHat K hPsi k ⟨.glob, a⟩ ⟨i, b⟩
    | ⟨.sep s₁, a⟩, ⟨.sep s₂, b⟩ => omegaHat K hPsi ⟨.sep s₁, a⟩ ⟨.sep s₂, b⟩
    | ⟨.sep s, a⟩, ⟨.glob, b⟩ => omegaHat K hPsi ⟨.sep s, a⟩ ⟨.glob, b⟩
    | ⟨.glob, a⟩, ⟨.sep s, b⟩ => omegaHat K hPsi ⟨.glob, a⟩ ⟨.sep s, b⟩
    | ⟨.glob, a⟩, ⟨.glob, b⟩ => omegaHat K hPsi ⟨.glob, a⟩ ⟨.glob, b⟩

/-- Definitional unfolding of `lHat`. -/
theorem lHat_def {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) :
    lHat K hPsi = Matrix.of fun p₁ p₂ ↦
      match p₁, p₂ with
      | ⟨.seg k₁ i₁, a⟩, ⟨.seg k₂ i₂, b⟩ =>
        if hk : k₁ = k₂ then
          gammaHat K hPsi k₁ ⟨i₁, a⟩ (hk ▸ (⟨i₂, b⟩ : SegIdx part k₂))
        else 0
      | ⟨.seg _ _, _⟩, ⟨.sep _, _⟩ => 0
      | ⟨.seg _ _, _⟩, ⟨.glob, _⟩ => 0
      | ⟨.sep s, a⟩, ⟨.seg k i, b⟩ => piHat K hPsi k ⟨.sep s, a⟩ ⟨i, b⟩
      | ⟨.glob, a⟩, ⟨.seg k i, b⟩ => piHat K hPsi k ⟨.glob, a⟩ ⟨i, b⟩
      | ⟨.sep s₁, a⟩, ⟨.sep s₂, b⟩ => omegaHat K hPsi ⟨.sep s₁, a⟩ ⟨.sep s₂, b⟩
      | ⟨.sep s, a⟩, ⟨.glob, b⟩ => omegaHat K hPsi ⟨.sep s, a⟩ ⟨.glob, b⟩
      | ⟨.glob, a⟩, ⟨.sep s, b⟩ => omegaHat K hPsi ⟨.glob, a⟩ ⟨.sep s, b⟩
      | ⟨.glob, a⟩, ⟨.glob, b⟩ => omegaHat K hPsi ⟨.glob, a⟩ ⟨.glob, b⟩ := rfl

@[simp]
theorem lHat_seg_seg_same {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (i₁ i₂ : Fin (part.segLen k))
    (a : Fin (part.segDim k i₁)) (b : Fin (part.segDim k i₂)) :
    lHat K hPsi ⟨.seg k i₁, a⟩ ⟨.seg k i₂, b⟩ = gammaHat K hPsi k ⟨i₁, a⟩ ⟨i₂, b⟩ := by simp [lHat]
@[simp]
theorem lHat_seg_seg_ne {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) {k₁ k₂ : Fin part.threads} (hk : k₁ ≠ k₂)
    (i₁ : Fin (part.segLen k₁)) (i₂ : Fin (part.segLen k₂))
    (a : Fin (part.segDim k₁ i₁)) (b : Fin (part.segDim k₂ i₂)) :
    lHat K hPsi ⟨.seg k₁ i₁, a⟩ ⟨.seg k₂ i₂, b⟩ = 0 := by simp [lHat, hk]
@[simp]
theorem lHat_seg_sep {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (i : Fin (part.segLen k))
    (s : Fin (part.threads - 1)) (a : Fin (part.segDim k i)) (b : Fin (part.sepDim s)) :
    lHat K hPsi ⟨.seg k i, a⟩ ⟨.sep s, b⟩ = 0 := rfl
@[simp]
theorem lHat_seg_glob {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (i : Fin (part.segLen k))
    (a : Fin (part.segDim k i)) (b : Fin part.globalDim) :
    lHat K hPsi ⟨.seg k i, a⟩ ⟨.glob, b⟩ = 0 := rfl
@[simp]
theorem lHat_sep_seg {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1)) (k : Fin part.threads)
    (i : Fin (part.segLen k)) (a : Fin (part.sepDim s)) (b : Fin (part.segDim k i)) :
    lHat K hPsi ⟨.sep s, a⟩ ⟨.seg k i, b⟩ = piHat K hPsi k ⟨.sep s, a⟩ ⟨i, b⟩ := rfl
@[simp]
theorem lHat_glob_seg {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (i : Fin (part.segLen k))
    (a : Fin part.globalDim) (b : Fin (part.segDim k i)) :
    lHat K hPsi ⟨.glob, a⟩ ⟨.seg k i, b⟩ = piHat K hPsi k ⟨.glob, a⟩ ⟨i, b⟩ := rfl
@[simp]
theorem lHat_sep_sep {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s₁ s₂ : Fin (part.threads - 1))
    (a : Fin (part.sepDim s₁)) (b : Fin (part.sepDim s₂)) :
    lHat K hPsi ⟨.sep s₁, a⟩ ⟨.sep s₂, b⟩ = omegaHat K hPsi ⟨.sep s₁, a⟩ ⟨.sep s₂, b⟩ := rfl
@[simp]
theorem lHat_sep_glob {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1))
    (a : Fin (part.sepDim s)) (b : Fin part.globalDim) :
    lHat K hPsi ⟨.sep s, a⟩ ⟨.glob, b⟩ = omegaHat K hPsi ⟨.sep s, a⟩ ⟨.glob, b⟩ := rfl
@[simp]
theorem lHat_glob_sep {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1))
    (a : Fin part.globalDim) (b : Fin (part.sepDim s)) :
    lHat K hPsi ⟨.glob, a⟩ ⟨.sep s, b⟩ = omegaHat K hPsi ⟨.glob, a⟩ ⟨.sep s, b⟩ := rfl
@[simp]
theorem lHat_glob_glob {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (a b : Fin part.globalDim) :
    lHat K hPsi ⟨.glob, a⟩ ⟨.glob, b⟩ = omegaHat K hPsi ⟨.glob, a⟩ ⟨.glob, b⟩ := rfl

/-- $\hat{L}$ is lower triangular with respect to `PermIdx`. -/
theorem lHat_isLowerTriangular {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) : (lHat K hPsi).IsLowerTriangular := by
  rintro ⟨b₁, a₁⟩ ⟨b₂, a₂⟩ hlt
  have hle : b₁ ≤ b₂ := part.permIdx_fst_le_of_lt hlt
  cases b₁ with
  | seg k₁ i₁ => cases b₂ with
    | seg k₂ i₂ =>
      by_cases hk : k₁ = k₂
      · subst hk; change lHat K hPsi ⟨.seg k₁ i₁, a₁⟩ ⟨.seg k₁ i₂, a₂⟩ = 0
        rw [lHat_seg_seg_same K hPsi k₁ i₁ i₂ a₁ a₂]; apply gammaHat_isLowerTriangular K hPsi k₁
        rcases lt_or_eq_of_le hle with hblt | hbeq
        · have hi : i₁.val < i₂.val := by
            rcases (PermBlock.lt_seg_seg_iff k₁ k₁ i₁ i₂).mp hblt with hkn | ⟨_, hilt⟩
            · exact absurd hkn (lt_irrefl _)
            · exact hilt
          exact segIdx_lt_of_fst_lt hi
        · have hsa := part.permIdx_snd_lt_of_lt_of_fst_eq hlt hbeq
          have hieq : i₁ = i₂ := by injection hbeq
          exact segIdx_lt_of_fst_eq hieq hsa
      · exact lHat_seg_seg_ne K hPsi hk i₁ i₂ a₁ a₂
    | sep s₂ => exact lHat_seg_sep K hPsi k₁ i₁ s₂ a₁ a₂
    | glob => exact lHat_seg_glob K hPsi k₁ i₁ a₁ a₂
  | sep s₁ => cases b₂ with
    | seg k₂ i₂ => exact absurd (PermBlock.lt_seg_sep k₂ i₂ s₁) (not_lt_of_ge hle)
    | sep s₂ =>
      change lHat K hPsi ⟨.sep s₁, a₁⟩ ⟨.sep s₂, a₂⟩ = 0
      rw [lHat_sep_sep K hPsi s₁ s₂ a₁ a₂]; apply omegaHat_isLowerTriangular K hPsi
      rcases lt_or_eq_of_le hle with hblt | hbeq
      · exact tailIdx_lt_of_fst_lt ((TailBlock.lt_sep_sep_iff s₁ s₂).mpr
          ((PermBlock.lt_sep_sep_iff s₁ s₂).mp hblt))
      · have hsa := part.permIdx_snd_lt_of_lt_of_fst_eq hlt hbeq
        have hseq : s₁ = s₂ := by injection hbeq
        subst hseq; exact tailIdx_lt_of_fst_eq (t₁ := ⟨.sep s₁, a₁⟩) (t₂ := ⟨.sep s₁, a₂⟩) rfl hsa
    | glob =>
      change lHat K hPsi ⟨.sep s₁, a₁⟩ ⟨.glob, a₂⟩ = 0
      rw [lHat_sep_glob K hPsi s₁ a₁ a₂]; exact omegaHat_isLowerTriangular K hPsi
        (tailIdx_lt_of_fst_lt (t₁ := ⟨.sep s₁, a₁⟩) (t₂ := ⟨.glob, a₂⟩) (TailBlock.lt_sep_glob s₁))
  | glob => cases b₂ with
    | seg k₂ i₂ => exact absurd (PermBlock.lt_seg_glob k₂ i₂) (not_lt_of_ge hle)
    | sep s₂ => exact absurd (PermBlock.lt_sep_glob s₂) (not_lt_of_ge hle)
    | glob =>
      change lHat K hPsi ⟨.glob, a₁⟩ ⟨.glob, a₂⟩ = 0; rw [lHat_glob_glob K hPsi a₁ a₂]
      exact omegaHat_isLowerTriangular K hPsi (tailIdx_lt_of_fst_eq (t₁ := ⟨.glob, a₁⟩)
        (t₂ := ⟨.glob, a₂⟩) rfl (part.permIdx_snd_lt_of_lt_of_fst_eq hlt rfl))

/-- Every diagonal entry of $\hat{L}$ is strictly positive. -/
theorem lHat_diag_pos {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (p : part.PermIdx) : 0 < lHat K hPsi p p := by
  rcases p with ⟨(⟨k, i⟩ | s | _), a⟩
  · rw [lHat_seg_seg_same K hPsi k i i a a]; exact gammaHat_diag_pos K hPsi k ⟨i, a⟩
  · rw [lHat_sep_sep K hPsi s s a a]; exact omegaHat_diag_pos K hPsi ⟨.sep s, a⟩
  · rw [lHat_glob_glob K hPsi a a]; exact omegaHat_diag_pos K hPsi ⟨.glob, a⟩

/-- Reindexing $\hat{L}$ along `permSplitEquiv` yields the block $2\times 2$ factor
`fromBlocks allGammaHat 0 allPiHat omegaHat`. -/
theorem lHat_submatrix_permSplitEquiv {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) :
    (lHat K hPsi).submatrix (permSplitEquiv part) (permSplitEquiv part) =
      Matrix.fromBlocks (allGammaHat K hPsi) 0
        (Matrix.of fun t ⟨k, u⟩ ↦ piHat K hPsi k t u) (omegaHat K hPsi) := by
  ext x₁ x₂
  rcases x₁ with ⟨k₁, i₁, a₁⟩ | ⟨tb₁, a₁⟩ <;> rcases x₂ with ⟨k₂, i₂, a₂⟩ | ⟨tb₂, a₂⟩
  · by_cases hk : k₁ = k₂
    · subst hk
      change lHat K hPsi ⟨.seg k₁ i₁, a₁⟩ ⟨.seg k₁ i₂, a₂⟩ =
        if hk : k₁ = k₁ then gammaHat K hPsi k₁ ⟨i₁, a₁⟩ (hk ▸ ⟨i₂, a₂⟩) else 0
      simp [lHat_seg_seg_same]
    · change lHat K hPsi ⟨.seg k₁ i₁, a₁⟩ ⟨.seg k₂ i₂, a₂⟩ =
        if hk' : k₁ = k₂ then gammaHat K hPsi k₁ ⟨i₁, a₁⟩ (hk' ▸ ⟨i₂, a₂⟩) else 0
      simp [hk]
  · cases tb₂ <;> rfl
  · cases tb₁ <;> rfl
  · cases tb₁ <;> cases tb₂ <;> rfl

/-- Main factorization correctness theorem: $\hat{L} \hat{L}^\top = \hat{\Psi}$
(`ifacconf.tex` lines 282, 437). -/
@[simp]
theorem lHat_mul_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) :
    lHat K hPsi * (lHat K hPsi)ᵀ = K.permutedMatrix := by
  let e := permSplitEquiv part
  have hsub : ((lHat K hPsi).submatrix e e) * ((lHat K hPsi).submatrix e e)ᵀ =
      K.permutedMatrix.submatrix e e := by
    rw [lHat_submatrix_permSplitEquiv, permutedMatrix_submatrix_permSplitEquiv,
      Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    let PiAll : Matrix (TailIdx part) (AllSegIdx part) ℝ :=
      Matrix.of fun t ⟨k, u⟩ ↦ piHat K hPsi k t u
    have h12 : allGammaHat K hPsi * PiAllᵀ = (allCrossMatrix K)ᵀ := by
      rw [← Matrix.transpose_transpose (allGammaHat K hPsi), ← Matrix.transpose_mul]
      congr 1
      ext t ⟨k, u⟩
      rw [Matrix.mul_apply, Fintype.sum_sigma, Finset.sum_eq_single k]
      · have hm := congrFun (congrFun (piHat_mul_gammaHat_transpose K hPsi k) t) u
        rw [Matrix.mul_apply, crossBlock_apply] at hm
        simpa [PiAll, allGammaHat, allCrossMatrix_apply, allSegEmbed_apply,
          Matrix.mul_apply, Matrix.transpose_apply] using hm
      · intro k' _ hk'
        refine Finset.sum_eq_zero fun w _ ↦ ?_
        simp [allGammaHat, Matrix.transpose_apply, hk'.symm]
      · intro hm; exact False.elim (hm (Finset.mem_univ _))
    have h21 : PiAll * (allGammaHat K hPsi)ᵀ = allCrossMatrix K := by
      calc PiAll * (allGammaHat K hPsi)ᵀ = (allGammaHat K hPsi * PiAllᵀ)ᵀ := by
            rw [Matrix.transpose_mul, Matrix.transpose_transpose]
        _ = allCrossMatrix K := by rw [h12, Matrix.transpose_transpose]
    have h22 : PiAll * PiAllᵀ + omegaHat K hPsi * (omegaHat K hPsi)ᵀ = omega0 K := by
      have hPi : PiAll * PiAllᵀ =
          ∑ k : Fin part.threads, piHat K hPsi k * (piHat K hPsi k)ᵀ := by
        ext t₁ t₂
        rw [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp [PiAll, Matrix.mul_apply, Matrix.transpose_apply]
      rw [hPi, omegaHat_mul_transpose, omegaTilde_def]
      abel
    simp only [Matrix.zero_mul, Matrix.transpose_zero, Matrix.mul_zero, add_zero]
    rw [allGammaHat_mul_transpose K hPsi, h12, h21, h22]
  ext p₁ p₂
  have h1 := congrFun (congrFun hsub (e.symm p₁)) (e.symm p₂)
  simp only [Matrix.submatrix_apply, Equiv.apply_symm_apply] at h1
  rw [← h1]
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply,
    Equiv.apply_symm_apply]
  exact (Equiv.sum_comp e fun q ↦ lHat K hPsi p₁ q * lHat K hPsi p₂ q).symm

/-- $\hat{L}$ coincides with the canonical positive-diagonal lower-triangular Cholesky factor
`cholLower (K.permutedMatrix_posDef hPsi)`. -/
theorem lHat_eq_cholLower {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) :
    lHat K hPsi = cholLower (K.permutedMatrix_posDef hPsi) :=
  cholLower_eq_of_mul_transpose (K.permutedMatrix_posDef hPsi)
    (lHat_isLowerTriangular K hPsi) (lHat_diag_pos K hPsi) (lHat_mul_transpose K hPsi)

theorem lHat_det_pos {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) : 0 < (lHat K hPsi).det := by
  rw [lHat_eq_cholLower K hPsi]
  exact cholLower_det_pos (K.permutedMatrix_posDef hPsi)

theorem isUnit_lHat {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) : IsUnit (lHat K hPsi) := by
  rw [lHat_eq_cholLower K hPsi]
  exact isUnit_cholLower (K.permutedMatrix_posDef hPsi)

theorem isUnit_lHat_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) : IsUnit (lHat K hPsi)ᵀ := by
  rw [lHat_eq_cholLower K hPsi]
  exact isUnit_cholLower_transpose (K.permutedMatrix_posDef hPsi)

@[simp]
theorem lHat_inv_mul {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) : (lHat K hPsi)⁻¹ * lHat K hPsi = 1 := by
  rw [lHat_eq_cholLower K hPsi]
  exact cholLower_inv_mul (K.permutedMatrix_posDef hPsi)

@[simp]
theorem lHat_mul_inv {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) : lHat K hPsi * (lHat K hPsi)⁻¹ = 1 := by
  rw [lHat_eq_cholLower K hPsi]
  exact cholLower_mul_inv (K.permutedMatrix_posDef hPsi)

/-- Factorization of the original KKT matrix via the permutation $P$:
$\Psi = P^\top \hat{L} \hat{L}^\top P$ (`ifacconf.tex` lines 292, 554). -/
theorem toMatrix_eq_perm_lHat {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) :
    K.toMatrix = part.permMatrixᵀ * (lHat K hPsi * (lHat K hPsi)ᵀ) * part.permMatrix := by
  rw [lHat_mul_transpose, K.toMatrix_eq_conj]

end FullFactorization

/-! ### 5. Algorithm 1 Loop Recurrence Verification and Non-Vacuous Concrete Check -/

section Alg1Verification

/-- Summary theorem matching Algorithm 1: every block generated by
the parallel phase (`lines 449–464`) and sequential phase (`lines 468–480`, with guard $k < p$
for $\hat{H}_k$) satisfies the exact BLAS Cholesky/`trsm`/`syrk`/`gemm` equations and assembles into
$\hat{L}$ with $\hat{L} \hat{L}^\top = \hat{\Psi}$. -/
theorem alg1_parallel_and_sequential_correct {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) :
    (∀ k : Fin part.threads,
      dHat K hPsi k ⟨0, part.segLen_pos k⟩ = cholLower (K.D_posDef hPsi k ⟨0, part.segLen_pos k⟩) ∧
      (∀ i : Fin (part.segLen k - 1),
        eHat K hPsi k i = K.E k i * (dHat K hPsi k ⟨i.val, by omega⟩)⁻¹ᵀ ∧
        dHat K hPsi k ⟨i.val + 1, by omega⟩ = cholLower (dHat_succ_schur_posDef K hPsi k i)) ∧
      gHat K hPsi k ⟨0, part.segLen_pos k⟩ = K.G k ⟨0, part.segLen_pos k⟩ *
        (dHat K hPsi k ⟨0, part.segLen_pos k⟩)⁻¹ᵀ ∧
      (∀ i : Fin (part.segLen k - 1),
        gHat K hPsi k ⟨i.val + 1, by omega⟩ =
          (K.G k ⟨i.val + 1, by omega⟩ - gHat K hPsi k ⟨i.val, by omega⟩ * (eHat K hPsi k i)ᵀ) *
          (dHat K hPsi k ⟨i.val + 1, by omega⟩)⁻¹ᵀ)) ∧
    (∀ s : Fin (part.threads - 1),
      bHatT K hPsi s ⟨0, part.segLen_pos _⟩ =
        K.B s * (dHat K hPsi ⟨s.val + 1, by omega⟩ ⟨0, part.segLen_pos _⟩)⁻¹ᵀ ∧
      (∀ i : Fin (part.segLen ⟨s.val + 1, by omega⟩ - 1),
        bHatT K hPsi s ⟨i.val + 1, by omega⟩ =
          (-(bHatT K hPsi s ⟨i.val, by omega⟩ * (eHat K hPsi ⟨s.val + 1, by omega⟩ i)ᵀ)) *
          (dHat K hPsi ⟨s.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩)⁻¹ᵀ) ∧
      fHat K hPsi s = K.F s *
        (dHat K hPsi ⟨s.val, by omega⟩
          ⟨part.segLen ⟨s.val, by omega⟩ - 1, Nat.sub_lt (part.segLen_pos _) Nat.one_pos⟩)⁻¹ᵀ) ∧
    (∀ s : Fin (part.threads - 2),
      hHat K hPsi s = hTilde K hPsi s * (aHat K hPsi ⟨s.val, by omega⟩)⁻¹ᵀ ∧
      aHat K hPsi ⟨s.val + 1, by omega⟩ * (aHat K hPsi ⟨s.val + 1, by omega⟩)ᵀ =
        aTilde K hPsi ⟨s.val + 1, by omega⟩ - hHat K hPsi s * (hHat K hPsi s)ᵀ ∧
      qHat K hPsi ⟨s.val + 1, by omega⟩ * (aHat K hPsi ⟨s.val + 1, by omega⟩)ᵀ =
        qTilde K hPsi ⟨s.val + 1, by omega⟩ -
          qHat K hPsi ⟨s.val, by omega⟩ * (hHat K hPsi s)ᵀ) ∧
    rHat K hPsi = cholLower (rHat_schur_posDef K hPsi) ∧
    lHat K hPsi * (lHat K hPsi)ᵀ = K.permutedMatrix :=
  ⟨fun k ↦ ⟨dHat_zero_eq_cholLower K hPsi k,
      fun i ↦ ⟨eHat_eq_mul_inv_transpose K hPsi k i, dHat_succ_eq_cholLower K hPsi k i⟩,
      gHat_zero_eq_mul_inv_transpose K hPsi k,
      fun i ↦ gHat_succ_eq_mul_inv_transpose K hPsi k i⟩,
   fun s ↦ ⟨bHatT_zero_eq_mul_inv_transpose K hPsi s,
      fun i ↦ bHatT_succ_eq_mul_inv_transpose K hPsi s i,
      fHat_eq_mul_inv_transpose K hPsi s⟩,
   fun s ↦ ⟨hHat_eq_mul_inv_transpose K hPsi s,
      aHat_succ_mul_transpose K hPsi s,
      qHat_succ_mul_aHat_transpose K hPsi s⟩,
   rHat_eq_cholLower K hPsi,
   lHat_mul_transpose K hPsi⟩

/-- Concrete non-vacuous verification on `coupledWitnessQP 3` with `witnessPartition3`
($p = 2$, $N_1 = 2$, $N_2 = 1$, $n_g = 1$): constructs $\hat{L}$, verifies
$\hat{L}\hat{L}^\top = \hat{\Psi}$, $\hat{L} = \mathrm{cholLower}(\hat{\Psi})$,
and strict positivity of diagonal entries. -/
theorem witness3_parallel_cholesky_correct :
    let K := piqpToBlockTridiagArrowKKT (coupledWitnessQP 3) 1 1 (fun _ ↦ (1 / 2 : ℝ))
      witness3_partEquivQP
    let hPsi := witness3_kkt_posDef_and_solve.2.1
    (lHat K hPsi).IsLowerTriangular ∧
      (∀ p : witnessPartition3.PermIdx, 0 < lHat K hPsi p p) ∧
      lHat K hPsi * (lHat K hPsi)ᵀ = K.permutedMatrix ∧
      lHat K hPsi = cholLower (K.permutedMatrix_posDef hPsi) := by
  let K := piqpToBlockTridiagArrowKKT (coupledWitnessQP 3) 1 1 (fun _ ↦ (1 / 2 : ℝ))
    witness3_partEquivQP
  let hPsi := witness3_kkt_posDef_and_solve.2.1
  exact ⟨lHat_isLowerTriangular K hPsi, lHat_diag_pos K hPsi,
    lHat_mul_transpose K hPsi, lHat_eq_cholLower K hPsi⟩
end Alg1Verification
end Papers.arxiv_2511_00946
