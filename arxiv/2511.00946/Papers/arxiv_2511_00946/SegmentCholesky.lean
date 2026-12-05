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

public import Papers.arxiv_2511_00946.StageFormulation

/-!
# Segment Cholesky Factors and Cross-Region Coupling $\hat{\Pi}_k$

Formalizes the parallel segment Cholesky phase and cross-region triangular solves of Section 3.1
(`\label{eq:region_chol}`, Algorithm 1 lines 446–464) of
*Parallel KKT Solver in PIQP for Multistage Optimization* (`arXiv:2511.00946v1`):

1. **Segment Cholesky factors $\hat{\Gamma}_k$**: defines the principal
   block-tridiagonal submatrix $\Gamma_k$ on each parallel segment $k \in \{1,\dots,p\}$, proves
   its positive definiteness, constructs $\hat{\Gamma}_k = \mathrm{chol}(\Gamma_k)$, proves
   exact block-bidiagonal sparsity ($\hat{\Gamma}_{k,ij} = 0$ outside $i = j$ and $i = j + 1$),
   and verifies Algorithm 1's inner loop recurrences for $\hat{D}_{ik}$ and $\hat{E}_{ik}$.
2. **Cross-segment / global factor $\hat{\Pi}_k$**: defines the tail
   index structure `TailBlock` / `TailIdx` (separators followed by global variables), constructs
   $\hat{\Pi}_k = C_k \hat{\Gamma}_k^{-\top}$, extracts fill-in blocks $\hat{B}_{ik}^\top$,
   boundary coupling $\hat{F}_k$, and global arrow blocks $\hat{G}_{ik}$, proves zero-preservation
   on non-adjacent separator rows and non-terminal left-boundary stages, and verifies Algorithm 1's
   `trsm`/`gemm` recurrences.

## Main declarations

- `Papers.arxiv_2511_00946.SegIdx`, `Papers.arxiv_2511_00946.gammaMatrix`,
  `Papers.arxiv_2511_00946.gammaMatrix_posDef`, `Papers.arxiv_2511_00946.gammaHat`,
  `Papers.arxiv_2511_00946.dHat`, `Papers.arxiv_2511_00946.eHat`.
- `Papers.arxiv_2511_00946.TailBlock`, `Papers.arxiv_2511_00946.TailIdx`,
  `Papers.arxiv_2511_00946.piHat`, `Papers.arxiv_2511_00946.bHatT`,
  `Papers.arxiv_2511_00946.fHat`, `Papers.arxiv_2511_00946.gHat`.

## Source correspondence

- `ifacconf.tex` (`arXiv:2511.00946v1`):
  - Section 3.1, Eq. `(4)` (`\label{eq:region_chol}`, lines 301–313): `gammaMatrix`, `gammaHat`,
    `dHat`, `eHat`.
  - Section 3.1, Eq. `(5)` (`\label{eq:region_trsm}`, lines 315–331): `piHat`, `bHatT`, `fHat`,
    `gHat`.
  - Algorithm 1 (`\label{alg:parallel_factor}`, lines 446–464): `dHat_zero_eq_cholLower`,
    `eHat_eq_mul_inv_transpose`, `dHat_succ_eq_cholLower`, `bHatT_zero_eq_mul_inv_transpose`,
    `bHatT_succ_eq_mul_inv_transpose`, `fHat_eq_mul_inv_transpose`,
    `gHat_zero_eq_mul_inv_transpose`, `gHat_succ_eq_mul_inv_transpose`.

## Formalization Notes

- None (`ifacconf.tex` line 447 writes $\hat{B}_{1,k} \gets B_k$ for $\hat{B}_{1,k}^\top$ and line
  454 writes $\hat{E}_i^\top$ for $\hat{E}_{ik}^\top$; the recurrences verified here match the
  exact block equations in `(4)`–`(5)`).
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2511_00946

/-! ### Shared Matrix Helpers -/

section Helpers

/-- If `rvec * Lᵀ = 0` and `IsUnit Lᵀ.det`, then `rvec = 0`. -/
lemma row_eq_zero_of_mul_transpose_eq_zero {α β : Type*} [Fintype β] [DecidableEq β]
    {L : Matrix β β ℝ} (hdet : IsUnit Lᵀ.det) (rvec : Matrix α β ℝ)
    (hmul : rvec * Lᵀ = 0) : rvec = 0 := by
  calc rvec = rvec * (Lᵀ * Lᵀ⁻¹) := by
        rw [Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = (rvec * Lᵀ) * Lᵀ⁻¹ := by rw [Matrix.mul_assoc]
    _ = 0 := by rw [hmul, Matrix.zero_mul]

/-- Any matrix `M` admitting a factorization `L * Lᵀ = M` with invertible `Lᵀ` is positive
definite. -/
lemma posDef_of_gram_isUnit_transpose {β : Type*} [Fintype β] [DecidableEq β]
    {M L : Matrix β β ℝ} (hgram : L * Lᵀ = M) (hdet : IsUnit Lᵀ.det) : M.PosDef := by
  have hsymm : M.IsSymm := by
    rw [← hgram, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (Matrix.isHermitian_iff_isSymm.mpr hsymm)
    fun x hx ↦ ?_
  have hy : Lᵀ *ᵥ x ≠ 0 := by
    intro h0
    apply hx
    have : (Lᵀ⁻¹ * Lᵀ) *ᵥ x = 0 := by rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]
    rwa [Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec] at this
  have hsq : dotProduct x (M *ᵥ x) = dotProduct (Lᵀ *ᵥ x) (Lᵀ *ᵥ x) := by
    rw [← hgram, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
  have hpos : 0 < dotProduct (Lᵀ *ᵥ x) (Lᵀ *ᵥ x) := by
    have hex : ∃ i, (Lᵀ *ᵥ x) i ≠ 0 := Function.ne_iff.mp hy
    rcases hex with ⟨i, hi⟩
    refine Finset.sum_pos' (fun j _ ↦ mul_self_nonneg _) ⟨i, Finset.mem_univ i, ?_⟩
    exact mul_self_pos.mpr hi
  simpa [← hsq] using hpos

end Helpers

/-! ### 1. Segment Block-Tridiagonal Cholesky Factor $\hat{\Gamma}_k$ -/

section SegmentCholesky

/-- Scalar index type inside segment `k` of a `BlockPartition`:
`(i : Fin (segLen k)) × Fin (segDim k i)`. -/
abbrev SegIdx (part : BlockPartition) (k : Fin part.threads) : Type :=
  (i : Fin (part.segLen k)) × Fin (part.segDim k i)

/-- Lexicographical key `(i.val, a.val)` for `SegIdx part k`. -/
def segIdxKey {part : BlockPartition} {k : Fin part.threads} (u : SegIdx part k) : ℕ ×ₗ ℕ :=
  toLex (u.1.val, u.2.val)

theorem segIdxKey_injective {part : BlockPartition} {k : Fin part.threads} :
    Function.Injective (segIdxKey (part := part) (k := k)) := by
  intro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ h
  simp only [segIdxKey, toLex_inj, Prod.mk.injEq] at h
  have hi : i₁ = i₂ := Fin.ext h.1
  subst hi
  exact congrArg (Sigma.mk i₁) (Fin.ext h.2)

instance instLinearOrderSegIdx {part : BlockPartition} {k : Fin part.threads} :
    LinearOrder (SegIdx part k) :=
  LinearOrder.lift' segIdxKey segIdxKey_injective

/-- Order-preserving embedding of `SegIdx part k` into `part.PermIdx`. -/
def segEmbed (part : BlockPartition) (k : Fin part.threads) : SegIdx part k → part.PermIdx
  | ⟨i, a⟩ => ⟨.seg k i, a⟩

@[simp]
theorem segEmbed_apply (part : BlockPartition) (k : Fin part.threads) (i : Fin (part.segLen k))
    (a : Fin (part.segDim k i)) :
    segEmbed part k ⟨i, a⟩ = ⟨.seg k i, a⟩ := rfl

theorem segEmbed_injective (part : BlockPartition) (k : Fin part.threads) :
    Function.Injective (segEmbed part k) := by
  rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ h
  injection h with hb ha
  have hi : i₁ = i₂ := by injection hb
  subst hi
  congr 1
  exact eq_of_heq ha

theorem segEmbed_strictMono (part : BlockPartition) (k : Fin part.threads) :
    StrictMono (segEmbed part k) := by
  rintro ⟨i₁, a₁⟩ ⟨i₂, a₂⟩ h
  change toLex (i₁.val, a₁.val) < toLex (i₂.val, a₂.val) at h
  rcases Prod.Lex.lt_iff.mp h with hi | ⟨hi, ha⟩
  · exact part.permIdx_lt_of_fst_lt ((PermBlock.lt_seg_seg_iff k k i₁ i₂).mpr (Or.inr ⟨rfl, hi⟩))
  · have hieq : i₁ = i₂ := Fin.ext hi
    subst hieq
    exact part.permIdx_lt_of_fst_eq rfl ha

@[simp]
theorem segIdx_lt_of_fst_lt {part : BlockPartition} {k : Fin part.threads}
    {u v : SegIdx part k} (h : u.1 < v.1) : u < v := by
  change toLex (u.1.val, u.2.val) < toLex (v.1.val, v.2.val)
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

/-- Block-lexicographic order on `SegIdx part k`: equal stages compare by intra-stage index. -/
theorem segIdx_lt_of_fst_eq {part : BlockPartition} {k : Fin part.threads}
    {u v : SegIdx part k} (h1 : u.1 = v.1) (h2 : u.2.val < v.2.val) : u < v := by
  change toLex (u.1.val, u.2.val) < toLex (v.1.val, v.2.val)
  rcases u with ⟨i₁, a₁⟩
  rcases v with ⟨i₂, a₂⟩
  dsimp at h1 h2
  subst h1
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, h2⟩)

/-- Monotonicity of projection from `SegIdx part k` to stage index. -/
theorem segIdx_fst_le_of_lt {part : BlockPartition} {k : Fin part.threads}
    {u v : SegIdx part k} (h : u < v) : u.1 ≤ v.1 := by
  change toLex (u.1.val, u.2.val) < toLex (v.1.val, v.2.val) at h
  change u.1.val ≤ v.1.val
  rcases Prod.Lex.lt_iff.mp h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- Intra-stage strict inequality from `SegIdx` inequality on equal stages. -/
theorem segIdx_snd_lt_of_lt_of_fst_eq {part : BlockPartition} {k : Fin part.threads}
    {u v : SegIdx part k} (h : u < v) (h1 : u.1 = v.1) : u.2.val < v.2.val := by
  change toLex (u.1.val, u.2.val) < toLex (v.1.val, v.2.val) at h
  rcases u with ⟨i₁, a₁⟩
  rcases v with ⟨i₂, a₂⟩
  dsimp at h1 ⊢
  subst h1
  rcases Prod.Lex.lt_iff.mp h with hlt | ⟨_, ha⟩
  · exact absurd hlt (lt_irrefl _)
  · exact ha

/-- Principal block-tridiagonal submatrix $\Gamma_k$ of $\hat{\Psi}$ on segment `k`. -/
def gammaMatrix {part : BlockPartition} (K : BlockTridiagArrowKKT part) (k : Fin part.threads) :
    Matrix (SegIdx part k) (SegIdx part k) ℝ :=
  K.permutedMatrix.submatrix (segEmbed part k) (segEmbed part k)

/-- Definitional unfolding of `gammaMatrix`. -/
theorem gammaMatrix_def {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (k : Fin part.threads) :
    gammaMatrix K k = K.permutedMatrix.submatrix (segEmbed part k) (segEmbed part k) := rfl

@[simp]
theorem gammaMatrix_apply {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (k : Fin part.threads) (u v : SegIdx part k) :
    gammaMatrix K k u v = K.permutedMatrix (segEmbed part k u) (segEmbed part k v) := rfl

/-- Each segment principal submatrix $\Gamma_k$ is positive definite when $\Psi$ is SPD. -/
theorem gammaMatrix_posDef {part : BlockPartition} {K : BlockTridiagArrowKKT part}
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) : (gammaMatrix K k).PosDef :=
  (K.permutedMatrix_posDef hPsi).submatrix (segEmbed_injective part k)

/-- Block sparsity of $\Gamma_k$: `(gammaMatrix K k) ⟨i, a⟩ ⟨j, b⟩ = 0` whenever `j + 1 < i`. -/
theorem gammaMatrix_eq_zero_of_subdiag_gt {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (k : Fin part.threads) {i j : Fin (part.segLen k)} (hij : j.val + 1 < i.val)
    (a : Fin (part.segDim k i)) (b : Fin (part.segDim k j)) :
    gammaMatrix K k ⟨i, a⟩ ⟨j, b⟩ = 0 :=
  K.permutedMatrix_seg_seg_eq_zero_of_dist k (by omega) (by omega) (by omega) a b

/-- Diagonal block of $\Gamma_k$ at stage `i` equals `K.D k i`. -/
theorem gammaMatrix_diag_block {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (k : Fin part.threads) (i : Fin (part.segLen k))
    (a b : Fin (part.segDim k i)) :
    gammaMatrix K k ⟨i, a⟩ ⟨i, b⟩ = K.D k i a b :=
  K.permutedMatrix_seg_seg_diag k i a b

/-- Subdiagonal block of $\Gamma_k$ at `(i + 1, i)` equals `K.E k i`. -/
theorem gammaMatrix_subdiag_block {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (k : Fin part.threads) (i : Fin (part.segLen k - 1))
    (a : Fin (part.segDim k ⟨i.val + 1, by omega⟩))
    (b : Fin (part.segDim k ⟨i.val, by omega⟩)) :
    gammaMatrix K k ⟨⟨i.val + 1, by omega⟩, a⟩ ⟨⟨i.val, by omega⟩, b⟩ = K.E k i a b :=
  K.permutedMatrix_seg_seg_subdiag k i a b

/-- Segment Cholesky factor $\hat{\Gamma}_k = \mathrm{chol}(\Gamma_k)$. -/
noncomputable def gammaHat {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) :
    Matrix (SegIdx part k) (SegIdx part k) ℝ :=
  cholLower (gammaMatrix_posDef hPsi k)

/-- Definitional unfolding of `gammaHat`. -/
theorem gammaHat_def {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) :
    gammaHat K hPsi k = cholLower (gammaMatrix_posDef hPsi k) := rfl

theorem gammaHat_isLowerTriangular {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) :
    (gammaHat K hPsi k).IsLowerTriangular :=
  cholLower_isLowerTriangular (gammaMatrix_posDef hPsi k)

theorem gammaHat_diag_pos {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (u : SegIdx part k) :
    0 < gammaHat K hPsi k u u :=
  cholLower_diag_pos (gammaMatrix_posDef hPsi k) u

@[simp]
theorem gammaHat_mul_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) :
    gammaHat K hPsi k * (gammaHat K hPsi k)ᵀ = gammaMatrix K k :=
  cholLower_mul_transpose (gammaMatrix_posDef hPsi k)

@[simp]
theorem gammaHat_inv_mul {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) :
    (gammaHat K hPsi k)⁻¹ * gammaHat K hPsi k = 1 :=
  cholLower_inv_mul (gammaMatrix_posDef hPsi k)

@[simp]
theorem gammaHat_mul_inv {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) :
    gammaHat K hPsi k * (gammaHat K hPsi k)⁻¹ = 1 :=
  cholLower_mul_inv (gammaMatrix_posDef hPsi k)

/-- Diagonal block $\hat{D}_{i,k}$ extracted from $\hat{\Gamma}_k$. -/
noncomputable def dHat {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (i : Fin (part.segLen k)) :
    Matrix (Fin (part.segDim k i)) (Fin (part.segDim k i)) ℝ :=
  (gammaHat K hPsi k).submatrix (fun a ↦ ⟨i, a⟩) (fun b ↦ ⟨i, b⟩)

theorem dHat_apply {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (i : Fin (part.segLen k))
    (a b : Fin (part.segDim k i)) :
    dHat K hPsi k i a b = gammaHat K hPsi k ⟨i, a⟩ ⟨i, b⟩ := rfl

/-- Subdiagonal block $\hat{E}_{i,k}$ extracted from $\hat{\Gamma}_k$ ($i + 1 < N_k$). -/
noncomputable def eHat {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (i : Fin (part.segLen k - 1)) :
    Matrix (Fin (part.segDim k ⟨i.val + 1, by omega⟩)) (Fin (part.segDim k ⟨i.val, by omega⟩)) ℝ :=
  (gammaHat K hPsi k).submatrix (fun a ↦ ⟨⟨i.val + 1, by omega⟩, a⟩)
    (fun b ↦ ⟨⟨i.val, by omega⟩, b⟩)

theorem eHat_apply {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (i : Fin (part.segLen k - 1))
    (a : Fin (part.segDim k ⟨i.val + 1, by omega⟩)) (b : Fin (part.segDim k ⟨i.val, by omega⟩)) :
    eHat K hPsi k i a b = gammaHat K hPsi k ⟨⟨i.val + 1, by omega⟩, a⟩
      ⟨⟨i.val, by omega⟩, b⟩ := rfl

/-- Each $\hat{D}_{i,k}$ is lower triangular. -/
theorem dHat_isLowerTriangular {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (i : Fin (part.segLen k)) :
    (dHat K hPsi k i).IsLowerTriangular := by
  intro a b hab
  apply gammaHat_isLowerTriangular K hPsi k
  change toLex (i.val, a.val) < toLex (i.val, b.val)
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, hab⟩)

/-- Each $\hat{D}_{i,k}$ has strictly positive diagonal. -/
theorem dHat_diag_pos {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (i : Fin (part.segLen k))
    (a : Fin (part.segDim k i)) : 0 < dHat K hPsi k i a a :=
  gammaHat_diag_pos K hPsi k ⟨i, a⟩

/-- Each $\hat{D}_{i,k}$ has strictly positive determinant and is invertible. -/
theorem dHat_det_pos {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (i : Fin (part.segLen k)) :
    0 < (dHat K hPsi k i).det := by
  rw [Matrix.det_of_isLowerTriangular _ (dHat_isLowerTriangular K hPsi k i)]
  exact Finset.prod_pos fun a _ ↦ dHat_diag_pos K hPsi k i a

theorem isUnit_dHat {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (i : Fin (part.segLen k)) :
    IsUnit (dHat K hPsi k i) :=
  (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 (dHat_det_pos K hPsi k i).ne')

theorem isUnit_dHat_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (i : Fin (part.segLen k)) :
    IsUnit (dHat K hPsi k i)ᵀ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  exact isUnit_iff_ne_zero.2 (dHat_det_pos K hPsi k i).ne'

/-- Helper: decomposing a `SegIdx part k` sum into stage sum followed by intra-stage sum. -/
lemma sum_segIdx {part : BlockPartition} {k : Fin part.threads} {M : Type*} [AddCommMonoid M]
    (f : SegIdx part k → M) :
    (∑ u : SegIdx part k, f u) =
      ∑ i : Fin (part.segLen k), ∑ a : Fin (part.segDim k i), f ⟨i, a⟩ := by
  rw [Fintype.sum_sigma]

/-- Block-bidiagonal sparsity of $\hat{\Gamma}_k$: for `j.val + 1 < i.val`,
`(gammaHat K hPsi k) ⟨i, a⟩ ⟨j, b⟩ = 0`. -/
theorem gammaHat_eq_zero_of_subdiag_gt {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) :
    ∀ (j : ℕ) (hj : j < part.segLen k) (i : Fin (part.segLen k)), j + 1 < i.val →
      ∀ (a : Fin (part.segDim k i)) (b : Fin (part.segDim k ⟨j, hj⟩)),
      gammaHat K hPsi k ⟨i, a⟩ ⟨⟨j, hj⟩, b⟩ = 0 := by
  intro j
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    intro hj i hij a b
    let jFin : Fin (part.segLen k) := ⟨j, hj⟩
    have hrow : ∀ c : Fin (part.segDim k jFin),
        (∑ d : Fin (part.segDim k jFin),
          gammaHat K hPsi k ⟨i, a⟩ ⟨jFin, d⟩ * dHat K hPsi k jFin c d) = 0 := by
      intro c
      have hgram : (gammaHat K hPsi k * (gammaHat K hPsi k)ᵀ) ⟨i, a⟩ ⟨jFin, c⟩ = 0 := by
        rw [gammaHat_mul_transpose]
        exact gammaMatrix_eq_zero_of_subdiag_gt K k hij a c
      rw [Matrix.mul_apply, sum_segIdx] at hgram
      rw [← hgram, Finset.sum_eq_single jFin]
      · simp [dHat]
      · intro l _ hlj
        rcases lt_or_gt_of_ne hlj with hlt | hgt
        · refine Finset.sum_eq_zero fun d _ ↦ ?_
          have hl_lt : l.val < j := hlt
          have ih0 := ih l.val hl_lt l.isLt i (by omega) a d
          change gammaHat K hPsi k ⟨i, a⟩ ⟨l, d⟩ * gammaHat K hPsi k ⟨jFin, c⟩ ⟨l, d⟩ = 0
          rw [ih0, zero_mul]
        · refine Finset.sum_eq_zero fun d _ ↦ ?_
          have hzero : gammaHat K hPsi k ⟨jFin, c⟩ ⟨l, d⟩ = 0 := by
            apply gammaHat_isLowerTriangular K hPsi k
            exact segIdx_lt_of_fst_lt hgt
          simp [Matrix.transpose_apply, hzero]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    let rvec : Matrix Unit (Fin (part.segDim k jFin)) ℝ :=
      Matrix.of fun _ d ↦ gammaHat K hPsi k ⟨i, a⟩ ⟨jFin, d⟩
    have hmul0 : rvec * (dHat K hPsi k jFin)ᵀ = 0 := by
      ext _ c
      simpa [rvec, Matrix.mul_apply, Matrix.transpose_apply] using hrow c
    have hdet : IsUnit (dHat K hPsi k jFin)ᵀ.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dHat_transpose K hPsi k jFin)
    exact congrFun (congrFun (row_eq_zero_of_mul_transpose_eq_zero hdet rvec hmul0) ()) b

/-- Block entry characterization of $\hat{\Gamma}_k$ in terms of `dHat` and `eHat`. -/
theorem gammaHat_apply_eq {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (u v : SegIdx part k) :
    gammaHat K hPsi k u v =
      if h0 : u.1 = v.1 then
        dHat K hPsi k u.1 u.2 (v.2.cast (congrArg (part.segDim k) h0.symm))
      else if h1 : v.1.val + 1 = u.1.val then
        let hv : u.1 = ⟨v.1.val + 1, by omega⟩ := Fin.ext h1.symm
        eHat K hPsi k ⟨v.1.val, by omega⟩ (u.2.cast (congrArg (part.segDim k) hv)) v.2
      else 0 := by
  rcases u with ⟨i, a⟩
  rcases v with ⟨j, b⟩
  by_cases h0 : i = j
  · subst h0
    simp [dHat]
  · by_cases h1 : j.val + 1 = i.val
    · simp only [h0, h1, ↓reduceDIte]
      rcases i with ⟨iv, ilt⟩
      dsimp at h1
      subst h1
      rfl
    · simp only [h0, h1, ↓reduceDIte]
      rcases lt_trichotomy i.val j.val with hlt | heq | hgt
      · exact gammaHat_isLowerTriangular K hPsi k (segIdx_lt_of_fst_lt hlt)
      · exact False.elim (h0 (Fin.ext heq))
      · exact gammaHat_eq_zero_of_subdiag_gt K hPsi k j.val j.isLt i (by omega) a b

/-- First stage Cholesky identity (`i = 0`):
`dHat K hPsi k ⟨0, _⟩ * (dHat K hPsi k ⟨0, _⟩)ᵀ = K.D k ⟨0, _⟩`. -/
theorem dHat_zero_mul_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) :
    dHat K hPsi k ⟨0, part.segLen_pos k⟩ * (dHat K hPsi k ⟨0, part.segLen_pos k⟩)ᵀ =
      K.D k ⟨0, part.segLen_pos k⟩ := by
  let z : Fin (part.segLen k) := ⟨0, part.segLen_pos k⟩
  ext a b
  have hgram := congrFun (congrFun (gammaHat_mul_transpose K hPsi k) ⟨z, a⟩) ⟨z, b⟩
  rw [gammaMatrix_diag_block, Matrix.mul_apply, sum_segIdx] at hgram
  rw [Matrix.mul_apply, ← hgram, Finset.sum_eq_single z]
  · rfl
  · intro l _ hlz
    have hlt : z < l := Nat.pos_of_ne_zero fun h0 ↦ hlz (Fin.ext (by dsimp [z]; omega))
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    have hz : gammaHat K hPsi k ⟨z, a⟩ ⟨l, c⟩ = 0 :=
      gammaHat_isLowerTriangular K hPsi k (segIdx_lt_of_fst_lt hlt)
    rw [hz, zero_mul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Algorithm 1 line 449 (`i = 0`): `dHat K hPsi k 0 = cholLower (K.D_posDef hPsi k 0)`. -/
theorem dHat_zero_eq_cholLower {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) :
    dHat K hPsi k ⟨0, part.segLen_pos k⟩ =
      cholLower (K.D_posDef hPsi k ⟨0, part.segLen_pos k⟩) :=
  cholLower_eq_of_mul_transpose (K.D_posDef hPsi k _)
    (dHat_isLowerTriangular K hPsi k _) (dHat_diag_pos K hPsi k _)
    (dHat_zero_mul_transpose K hPsi k)

/-- Algorithm 1 line 450 (`trsm`): `eHat K hPsi k i * (dHat K hPsi k i)ᵀ = K.E k i`. -/
theorem eHat_mul_dHat_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (i : Fin (part.segLen k - 1)) :
    eHat K hPsi k i * (dHat K hPsi k ⟨i.val, by omega⟩)ᵀ = K.E k i := by
  let i0 : Fin (part.segLen k) := ⟨i.val, by omega⟩
  let i1 : Fin (part.segLen k) := ⟨i.val + 1, by omega⟩
  ext a b
  have hgram := congrFun (congrFun (gammaHat_mul_transpose K hPsi k) ⟨i1, a⟩) ⟨i0, b⟩
  rw [gammaMatrix_subdiag_block, Matrix.mul_apply, sum_segIdx] at hgram
  rw [Matrix.mul_apply, ← hgram, Finset.sum_eq_single i0]
  · rfl
  · intro l _ hli
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    rcases lt_or_gt_of_ne hli with hlt | hgt
    · have hl : l.val + 1 < i1.val := by
        dsimp [i1]; change l.val < i0.val at hlt; dsimp [i0] at hlt; omega
      have hz := gammaHat_eq_zero_of_subdiag_gt K hPsi k l.val l.isLt i1 hl a c
      rw [hz, zero_mul]
    · have hz : gammaHat K hPsi k ⟨i0, b⟩ ⟨l, c⟩ = 0 :=
        gammaHat_isLowerTriangular K hPsi k (segIdx_lt_of_fst_lt hgt)
      simp [Matrix.transpose_apply, hz]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Algorithm 1 line 450 (`trsm` explicit formula):
`eHat K hPsi k i = K.E k i * (dHat K hPsi k i)⁻¹ᵀ`. -/
theorem eHat_eq_mul_inv_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (i : Fin (part.segLen k - 1)) :
    eHat K hPsi k i = K.E k i * (dHat K hPsi k ⟨i.val, by omega⟩)⁻¹ᵀ := by
  have hdet : IsUnit (dHat K hPsi k ⟨i.val, by omega⟩)ᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dHat_transpose K hPsi k _)
  rw [← eHat_mul_dHat_transpose K hPsi k i, Matrix.mul_assoc, Matrix.transpose_nonsing_inv,
    Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- Algorithm 1 line 453 (`syrk`):
`dHat K hPsi k (i + 1) * (dHat K hPsi k (i + 1))ᵀ =
  K.D k (i + 1) - eHat K hPsi k i * (eHat K hPsi k i)ᵀ`. -/
theorem dHat_succ_mul_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (i : Fin (part.segLen k - 1)) :
    dHat K hPsi k ⟨i.val + 1, by omega⟩ * (dHat K hPsi k ⟨i.val + 1, by omega⟩)ᵀ =
      K.D k ⟨i.val + 1, by omega⟩ - eHat K hPsi k i * (eHat K hPsi k i)ᵀ := by
  let i0 : Fin (part.segLen k) := ⟨i.val, by omega⟩
  let i1 : Fin (part.segLen k) := ⟨i.val + 1, by omega⟩
  ext a b
  have hgram := congrFun (congrFun (gammaHat_mul_transpose K hPsi k) ⟨i1, a⟩) ⟨i1, b⟩
  rw [gammaMatrix_diag_block, Matrix.mul_apply, sum_segIdx] at hgram
  rw [Matrix.sub_apply, ← hgram]
  have hsplit : ∀ l : Fin (part.segLen k),
      (∑ c : Fin (part.segDim k l),
        gammaHat K hPsi k ⟨i1, a⟩ ⟨l, c⟩ * (gammaHat K hPsi k)ᵀ ⟨l, c⟩ ⟨i1, b⟩) =
        if l = i0 then (eHat K hPsi k i * (eHat K hPsi k i)ᵀ) a b
        else if l = i1 then (dHat K hPsi k i1 * (dHat K hPsi k i1)ᵀ) a b
        else 0 := by
    intro l
    by_cases hl0 : l = i0
    · subst hl0; dsimp only [i0, i1]; simp [eHat, Matrix.mul_apply, Matrix.transpose_apply]
    · by_cases hl1 : l = i1
      · subst hl1; simp [dHat, hl0, Matrix.mul_apply, Matrix.transpose_apply]
      · simp only [hl0, hl1, ↓reduceIte]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        rcases lt_or_gt_of_ne hl1 with hlt | hgt
        · have hl2 : l.val + 1 < i1.val := by
            have hne : l.val ≠ i0.val := fun hv ↦ hl0 (Fin.ext hv)
            have : l.val < i1.val := hlt
            simp [i0] at hne
            simp [i1] at this ⊢
            omega
          rw [gammaHat_eq_zero_of_subdiag_gt K hPsi k l.val l.isLt i1 hl2 a c, zero_mul]
        · have hz : gammaHat K hPsi k ⟨i1, b⟩ ⟨l, c⟩ = 0 :=
            gammaHat_isLowerTriangular K hPsi k (segIdx_lt_of_fst_lt hgt)
          simp [Matrix.transpose_apply, hz]
  rw [Finset.sum_congr rfl fun l _ ↦ hsplit l]
  have hne : i0 ≠ i1 := fun h ↦ by have := congrArg Fin.val h; simp [i0, i1] at this
  have hsum : (∑ l : Fin (part.segLen k),
      if l = i0 then (eHat K hPsi k i * (eHat K hPsi k i)ᵀ) a b
      else if l = i1 then (dHat K hPsi k i1 * (dHat K hPsi k i1)ᵀ) a b
      else 0) =
      (eHat K hPsi k i * (eHat K hPsi k i)ᵀ) a b +
        (dHat K hPsi k i1 * (dHat K hPsi k i1)ᵀ) a b := by
    have hsplit2 : ∀ l : Fin (part.segLen k),
        (if l = i0 then (eHat K hPsi k i * (eHat K hPsi k i)ᵀ) a b
        else if l = i1 then (dHat K hPsi k i1 * (dHat K hPsi k i1)ᵀ) a b
        else 0) =
          (if l = i0 then (eHat K hPsi k i * (eHat K hPsi k i)ᵀ) a b else 0) +
          (if l = i1 then (dHat K hPsi k i1 * (dHat K hPsi k i1)ᵀ) a b else 0) := by
      intro l
      by_cases hl0 : l = i0
      · subst hl0; simp [hne]
      · by_cases hl1 : l = i1
        · subst hl1; simp [hne.symm]
        · simp [hl0, hl1]
    rw [Finset.sum_congr rfl fun l _ ↦ hsplit2 l, Finset.sum_add_distrib]
    simp
  rw [hsum]
  ring

/-- The updated diagonal block `K.D k (i + 1) - eHat * eHatᵀ` is SPD, and `dHat k (i + 1)` is its
Cholesky factor (`Algorithm 1` lines 449 & 453). -/
theorem dHat_succ_schur_posDef {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (i : Fin (part.segLen k - 1)) :
    (K.D k ⟨i.val + 1, by omega⟩ - eHat K hPsi k i * (eHat K hPsi k i)ᵀ).PosDef := by
  have hdet : IsUnit (dHat K hPsi k ⟨i.val + 1, by omega⟩)ᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dHat_transpose K hPsi k _)
  exact posDef_of_gram_isUnit_transpose (dHat_succ_mul_transpose K hPsi k i) hdet

theorem dHat_succ_eq_cholLower {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (i : Fin (part.segLen k - 1)) :
    dHat K hPsi k ⟨i.val + 1, by omega⟩ =
      cholLower (dHat_succ_schur_posDef K hPsi k i) :=
  cholLower_eq_of_mul_transpose (dHat_succ_schur_posDef K hPsi k i)
    (dHat_isLowerTriangular K hPsi k _) (dHat_diag_pos K hPsi k _)
    (dHat_succ_mul_transpose K hPsi k i)

end SegmentCholesky

/-! ### 2. Tail Indices and Cross-Region Factor $\hat{\Pi}_k$ -/

section CrossRegionPi

/-- Block index type for the bottom-right sequential region (separators `.sep s` followed by
`.glob`). -/
inductive TailBlock (p : ℕ) : Type
  | sep : Fin (p - 1) → TailBlock p
  | glob : TailBlock p
  deriving DecidableEq

/-- Lexicographical key for `TailBlock p`. -/
def TailBlock.toKey {p : ℕ} : TailBlock p → ℕ ×ₗ ℕ
  | .sep s => toLex (0, s.val)
  | .glob => toLex (1, 0)

theorem TailBlock.toKey_injective {p : ℕ} :
    Function.Injective (TailBlock.toKey (p := p)) := by
  intro a b h
  cases a <;> cases b <;> simp only [TailBlock.toKey, toLex_inj, Prod.mk.injEq] at h
  · exact congrArg TailBlock.sep (Fin.ext h.2)
  · omega
  · omega
  · rfl

instance instFintypeTailBlock (p : ℕ) : Fintype (TailBlock p) :=
  Fintype.ofEquiv (Fin (p - 1) ⊕ Unit)
    { toFun := fun | Sum.inl s => .sep s | Sum.inr () => .glob
      invFun := fun | .sep s => Sum.inl s | .glob => Sum.inr ()
      left_inv := by rintro (s | ⟨⟩) <;> rfl
      right_inv := by rintro (s | ⟨⟩) <;> rfl }

instance instLinearOrderTailBlock (p : ℕ) : LinearOrder (TailBlock p) :=
  LinearOrder.lift' TailBlock.toKey TailBlock.toKey_injective

@[simp]
theorem TailBlock.lt_sep_sep_iff {p : ℕ} (s₁ s₂ : Fin (p - 1)) :
    (TailBlock.sep s₁ : TailBlock p) < TailBlock.sep s₂ ↔ s₁ < s₂ := by
  change toLex (0, s₁.val) < toLex (0, s₂.val) ↔ _
  simp [Prod.Lex.lt_iff]

@[simp]
theorem TailBlock.lt_sep_glob {p : ℕ} (s : Fin (p - 1)) :
    (TailBlock.sep s : TailBlock p) < TailBlock.glob := by
  change toLex (0, s.val) < toLex (1, 0)
  simp [Prod.Lex.lt_iff]

/-- Dimension of each `TailBlock`. -/
def tailBlockDim (part : BlockPartition) : TailBlock part.threads → ℕ
  | .sep s => part.sepDim s
  | .glob => part.globalDim

/-- Scalar index type for the sequential bottom-right region $\tilde{\Omega}$ and $\hat{\Omega}$. -/
abbrev TailIdx (part : BlockPartition) : Type :=
  (tb : TailBlock part.threads) × Fin (tailBlockDim part tb)

/-- Lexicographical key for `TailIdx part`. -/
def tailIdxKey {part : BlockPartition} (t : TailIdx part) : (ℕ ×ₗ ℕ) ×ₗ ℕ :=
  toLex (TailBlock.toKey t.1, t.2.val)

theorem tailIdxKey_injective {part : BlockPartition} :
    Function.Injective (tailIdxKey (part := part)) := by
  intro ⟨b₁, a₁⟩ ⟨b₂, a₂⟩ h
  simp only [tailIdxKey, toLex_inj, Prod.mk.injEq] at h
  have hb : b₁ = b₂ := TailBlock.toKey_injective h.1
  subst hb
  exact congrArg (Sigma.mk b₁) (Fin.ext h.2)

instance instLinearOrderTailIdx {part : BlockPartition} : LinearOrder (TailIdx part) :=
  LinearOrder.lift' tailIdxKey tailIdxKey_injective

@[simp]
theorem tailIdx_lt_of_fst_lt {part : BlockPartition} {t₁ t₂ : TailIdx part}
    (h : t₁.1 < t₂.1) : t₁ < t₂ := by
  change toLex (TailBlock.toKey t₁.1, t₁.2.val) < toLex (TailBlock.toKey t₂.1, t₂.2.val)
  change TailBlock.toKey t₁.1 < TailBlock.toKey t₂.1 at h
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl h)

/-- Block-lexicographic order on `TailIdx part`: equal blocks compare by intra-block index. -/
theorem tailIdx_lt_of_fst_eq {part : BlockPartition} {t₁ t₂ : TailIdx part}
    (h1 : t₁.1 = t₂.1) (h2 : t₁.2.val < t₂.2.val) : t₁ < t₂ := by
  change toLex (TailBlock.toKey t₁.1, t₁.2.val) < toLex (TailBlock.toKey t₂.1, t₂.2.val)
  rcases t₁ with ⟨b₁, a₁⟩
  rcases t₂ with ⟨b₂, a₂⟩
  dsimp at h1 h2
  subst h1
  exact Prod.Lex.toLex_lt_toLex.mpr (Or.inr ⟨rfl, h2⟩)

/-- Monotonicity of projection from `TailIdx part` to `TailBlock`. -/
theorem tailIdx_fst_le_of_lt {part : BlockPartition} {t₁ t₂ : TailIdx part}
    (h : t₁ < t₂) : t₁.1 ≤ t₂.1 := by
  change toLex (TailBlock.toKey t₁.1, t₁.2.val) < toLex (TailBlock.toKey t₂.1, t₂.2.val) at h
  change TailBlock.toKey t₁.1 ≤ TailBlock.toKey t₂.1
  rcases Prod.Lex.lt_iff.mp h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq (congrArg TailBlock.toKey (TailBlock.toKey_injective heq))

/-- Intra-block strict inequality from `TailIdx part` inequality on equal blocks. -/
theorem tailIdx_snd_lt_of_lt_of_fst_eq {part : BlockPartition} {t₁ t₂ : TailIdx part}
    (h : t₁ < t₂) (h1 : t₁.1 = t₂.1) : t₁.2.val < t₂.2.val := by
  change toLex (TailBlock.toKey t₁.1, t₁.2.val) < toLex (TailBlock.toKey t₂.1, t₂.2.val) at h
  rcases t₁ with ⟨b₁, a₁⟩
  rcases t₂ with ⟨b₂, a₂⟩
  dsimp at h1 ⊢
  subst h1
  rcases Prod.Lex.lt_iff.mp h with hlt | ⟨_, ha⟩
  · exact absurd hlt (lt_irrefl _)
  · exact ha

/-- Helper: decomposing a `TailIdx part` sum into separator sum plus global sum. -/
lemma sum_tailIdx {part : BlockPartition} {M : Type*} [AddCommMonoid M] (f : TailIdx part → M) :
    (∑ t : TailIdx part, f t) =
      (∑ s : Fin (part.threads - 1), ∑ a : Fin (part.sepDim s), f ⟨.sep s, a⟩) +
        ∑ a : Fin part.globalDim, f ⟨.glob, a⟩ := by
  rw [Fintype.sum_sigma]
  let e : Fin (part.threads - 1) ⊕ Unit ≃ TailBlock part.threads :=
    { toFun := fun | Sum.inl s => .sep s | Sum.inr () => .glob
      invFun := fun | .sep s => Sum.inl s | .glob => Sum.inr ()
      left_inv := by rintro (s | ⟨⟩) <;> rfl
      right_inv := by rintro (s | ⟨⟩) <;> rfl }
  rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Finset.univ_unique (α := Unit),
    Finset.sum_singleton]
  rfl

/-- Embedding of `TailIdx part` into `part.PermIdx`. -/
def tailEmbed (part : BlockPartition) : TailIdx part → part.PermIdx
  | ⟨.sep s, a⟩ => ⟨.sep s, a⟩
  | ⟨.glob, a⟩ => ⟨.glob, a⟩

@[simp]
theorem tailEmbed_sep (part : BlockPartition) (s : Fin (part.threads - 1))
    (a : Fin (part.sepDim s)) :
    tailEmbed part ⟨.sep s, a⟩ = ⟨.sep s, a⟩ := rfl

@[simp]
theorem tailEmbed_glob (part : BlockPartition) (a : Fin part.globalDim) :
    tailEmbed part ⟨.glob, a⟩ = ⟨.glob, a⟩ := rfl

theorem tailEmbed_injective (part : BlockPartition) : Function.Injective (tailEmbed part) := by
  rintro ⟨b₁, a₁⟩ ⟨b₂, a₂⟩ h
  cases b₁ <;> cases b₂ <;> simp only [tailEmbed] at h
  · injection h with hb ha
    injection hb with hs
    subst hs
    congr 1
    exact eq_of_heq ha
  · injection h with hb
    cases hb
  · injection h with hb
    cases hb
  · injection h with _ ha
    exact congrArg (Sigma.mk TailBlock.glob) ha

/-- Cross-coupling block $C_k$ between `TailIdx part` and segment `k` (`SegIdx part k`)
in $\hat{\Psi}$. -/
def crossBlock {part : BlockPartition} (K : BlockTridiagArrowKKT part) (k : Fin part.threads) :
    Matrix (TailIdx part) (SegIdx part k) ℝ :=
  K.permutedMatrix.submatrix (tailEmbed part) (segEmbed part k)

theorem crossBlock_apply {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (k : Fin part.threads) (t : TailIdx part) (u : SegIdx part k) :
    crossBlock K k t u = K.permutedMatrix (tailEmbed part t) (segEmbed part k u) := rfl

/-- Cross-segment Cholesky factor $\hat{\Pi}_k = C_k \hat{\Gamma}_k^{-\top}$. -/
noncomputable def piHat {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) :
    Matrix (TailIdx part) (SegIdx part k) ℝ :=
  crossBlock K k * (gammaHat K hPsi k)⁻¹ᵀ

/-- Definitional unfolding of `piHat`. -/
theorem piHat_def {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) :
    piHat K hPsi k = crossBlock K k * (gammaHat K hPsi k)⁻¹ᵀ := rfl

/-- Defining triangular solve identity $\hat{\Pi}_k \hat{\Gamma}_k^\top = C_k$. -/
theorem piHat_mul_gammaHat_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) :
    piHat K hPsi k * (gammaHat K hPsi k)ᵀ = crossBlock K k := by
  rw [piHat_def]
  exact mul_cholLower_inv_transpose_mul_transpose (gammaMatrix_posDef hPsi k) (crossBlock K k)

/-- Extracted fill-in block $\hat{B}_{i,k}^\top \in \mathbb{R}^{d_{A_s} \times d_{i, s+1}}$
from row `.sep s`, segment `s + 1`, stage `i`. -/
noncomputable def bHatT {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1))
    (i : Fin (part.segLen ⟨s.val + 1, by omega⟩)) :
    Matrix (Fin (part.sepDim s)) (Fin (part.segDim ⟨s.val + 1, by omega⟩ i)) ℝ :=
  (piHat K hPsi ⟨s.val + 1, by omega⟩).submatrix
    (fun a ↦ ⟨.sep s, a⟩) (fun b ↦ ⟨i, b⟩)

theorem bHatT_apply {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1))
    (i : Fin (part.segLen ⟨s.val + 1, by omega⟩))
    (a : Fin (part.sepDim s)) (b : Fin (part.segDim ⟨s.val + 1, by omega⟩ i)) :
    bHatT K hPsi s i a b = piHat K hPsi ⟨s.val + 1, by omega⟩ ⟨.sep s, a⟩ ⟨i, b⟩ := rfl

/-- Extracted boundary block $\hat{F}_k \in \mathbb{R}^{d_{A_s} \times d_{N_s, s}}$
from row `.sep s`, segment `s`, last stage $N_s - 1$. -/
noncomputable def fHat {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1)) :
    Matrix (Fin (part.sepDim s))
      (Fin (part.segDim ⟨s.val, by omega⟩ ⟨part.segLen ⟨s.val, by omega⟩ - 1,
        Nat.sub_lt (part.segLen_pos _) Nat.one_pos⟩)) ℝ :=
  (piHat K hPsi ⟨s.val, by omega⟩).submatrix
    (fun a ↦ ⟨.sep s, a⟩)
    (fun b ↦ ⟨⟨part.segLen ⟨s.val, by omega⟩ - 1,
      Nat.sub_lt (part.segLen_pos _) Nat.one_pos⟩, b⟩)

theorem fHat_apply {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1))
    (a : Fin (part.sepDim s))
    (b : Fin (part.segDim ⟨s.val, by omega⟩ ⟨part.segLen ⟨s.val, by omega⟩ - 1,
      Nat.sub_lt (part.segLen_pos _) Nat.one_pos⟩)) :
    fHat K hPsi s a b = piHat K hPsi ⟨s.val, by omega⟩ ⟨.sep s, a⟩
      ⟨⟨part.segLen ⟨s.val, by omega⟩ - 1, Nat.sub_lt (part.segLen_pos _) Nat.one_pos⟩, b⟩ := rfl

/-- Extracted global coupling block $\hat{G}_{i,k} \in \mathbb{R}^{n_g \times d_{i,k}}$
from row `.glob`, segment `k`, stage `i`. -/
noncomputable def gHat {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (i : Fin (part.segLen k)) :
    Matrix (Fin part.globalDim) (Fin (part.segDim k i)) ℝ :=
  (piHat K hPsi k).submatrix (fun a ↦ ⟨.glob, a⟩) (fun b ↦ ⟨i, b⟩)

theorem gHat_apply {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (i : Fin (part.segLen k))
    (a : Fin part.globalDim) (b : Fin (part.segDim k i)) :
    gHat K hPsi k i a b = piHat K hPsi k ⟨.glob, a⟩ ⟨i, b⟩ := rfl

private lemma gammaHat_subdiag_eq_eHat {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) {i l : Fin (part.segLen k)}
    (hli1 : l.val + 1 = i.val) (b : Fin (part.segDim k i)) (c : Fin (part.segDim k l)) :
    gammaHat K hPsi k ⟨i, b⟩ ⟨l, c⟩ =
      let ip : Fin (part.segLen k - 1) := ⟨l.val, by omega⟩
      eHat K hPsi k ip
        (b.cast (congrArg (part.segDim k) (Fin.ext (by dsimp [ip]; exact hli1.symm)))) c := by
  rcases i with ⟨iv, ilt⟩
  rcases l with ⟨lv, llt⟩
  dsimp at hli1
  subst hli1
  rfl

/-- General row-wise inductive recovery of `piHat` from `piHat * (gammaHat)ᵀ = crossBlock`:
any row `t` of `piHat K hPsi k` satisfies
`row(i) * (dHat k i)ᵀ + (if i > 0 then row(i - 1) * (eHat k (i - 1))ᵀ else 0) = crossBlock(t, i)`.
-/
private lemma piHat_row_block_eq {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (t : TailIdx part)
    (i : Fin (part.segLen k)) (b : Fin (part.segDim k i)) :
    (∑ c : Fin (part.segDim k i),
        piHat K hPsi k t ⟨i, c⟩ * dHat K hPsi k i b c) +
      (if hi : 0 < i.val then
        let ip : Fin (part.segLen k - 1) := ⟨i.val - 1, by omega⟩
        let heq : i = ⟨ip.val + 1, by omega⟩ := Fin.ext (by dsimp [ip]; omega)
        ∑ c : Fin (part.segDim k ⟨ip.val, by omega⟩),
          piHat K hPsi k t ⟨⟨ip.val, by omega⟩, c⟩ *
            eHat K hPsi k ip (b.cast (congrArg (part.segDim k) heq)) c
      else 0) = crossBlock K k t ⟨i, b⟩ := by
  have hmul := congrFun (congrFun (piHat_mul_gammaHat_transpose K hPsi k) t) ⟨i, b⟩
  rw [Matrix.mul_apply, sum_segIdx] at hmul
  rw [← hmul]
  let subTerm : Fin (part.segLen k) → ℝ := fun _ ↦
    if hi : 0 < i.val then
      let ip : Fin (part.segLen k - 1) := ⟨i.val - 1, by omega⟩
      let heq : i = ⟨ip.val + 1, by omega⟩ := Fin.ext (by dsimp [ip]; omega)
      ∑ c : Fin (part.segDim k ⟨ip.val, by omega⟩),
        piHat K hPsi k t ⟨⟨ip.val, by omega⟩, c⟩ *
          eHat K hPsi k ip (b.cast (congrArg (part.segDim k) heq)) c
    else 0
  have hterm : ∀ l : Fin (part.segLen k),
      (∑ c : Fin (part.segDim k l),
        piHat K hPsi k t ⟨l, c⟩ * (gammaHat K hPsi k)ᵀ ⟨l, c⟩ ⟨i, b⟩) =
        if l = i then ∑ c, piHat K hPsi k t ⟨i, c⟩ * dHat K hPsi k i b c
        else if l.val + 1 = i.val then subTerm l
        else 0 := by
    intro l
    by_cases hli : l = i
    · subst hli; simp [dHat, Matrix.transpose_apply]
    · by_cases hli1 : l.val + 1 = i.val
      · have hi0 : 0 < i.val := by omega
        have hl_eq : l = ⟨i.val - 1, by omega⟩ := Fin.ext (by simp; omega)
        simp only [hli, hli1, ↓reduceIte, subTerm, hi0, ↓reduceDIte]
        have hsub : ∀ c : Fin (part.segDim k l),
            (gammaHat K hPsi k)ᵀ ⟨l, c⟩ ⟨i, b⟩ =
              eHat K hPsi k ⟨l.val, by omega⟩
                (b.cast (congrArg (part.segDim k) (Fin.ext (by exact hli1.symm)))) c :=
          fun c ↦ by rw [Matrix.transpose_apply, gammaHat_subdiag_eq_eHat K hPsi k hli1 b c]
        simp_rw [hsub]
        rcases l with ⟨lv, llt⟩
        dsimp at hli1
        have hlv : lv = i.val - 1 := by omega
        subst hlv
        rfl
      · simp only [hli, hli1, ↓reduceIte]
        refine Finset.sum_eq_zero fun c _ ↦ ?_
        have hzero : gammaHat K hPsi k ⟨i, b⟩ ⟨l, c⟩ = 0 := by
          rcases lt_or_gt_of_ne hli with hlt | hgt
          · exact gammaHat_eq_zero_of_subdiag_gt K hPsi k l.val l.isLt i (by omega) b c
          · exact gammaHat_isLowerTriangular K hPsi k (segIdx_lt_of_fst_lt hgt)
        simp [Matrix.transpose_apply, hzero]
  rw [Finset.sum_congr rfl fun l _ ↦ hterm l]
  by_cases hi : 0 < i.val
  · let iprev : Fin (part.segLen k) := ⟨i.val - 1, by omega⟩
    have hne : iprev ≠ i := fun h ↦ by have := congrArg Fin.val h; simp [iprev] at this; omega
    have hsplit : ∀ l : Fin (part.segLen k),
        (if l = i then ∑ c, piHat K hPsi k t ⟨i, c⟩ * dHat K hPsi k i b c
        else if l.val + 1 = i.val then subTerm l else 0) =
          (if l = i then ∑ c, piHat K hPsi k t ⟨i, c⟩ * dHat K hPsi k i b c else 0) +
          (if l = iprev then subTerm l else 0) := by
      intro l
      by_cases hl : l = i
      · subst hl; simp [hne.symm]
      · have heq : (l.val + 1 = i.val) ↔ (l = iprev) := by
          constructor
          · intro h; exact Fin.ext (by simp [iprev]; omega)
          · intro h; rw [h]; simp [iprev]; omega
        by_cases hlp : l = iprev
        · subst hlp
          have hlp1 : iprev.val + 1 = i.val := by dsimp [iprev]; omega
          simp [hl, hlp1]
        · have hnot : ¬ l.val + 1 = i.val := fun h ↦ hlp (heq.mp h)
          simp [hl, hlp, hnot]
    rw [Finset.sum_congr rfl fun l _ ↦ hsplit l, Finset.sum_add_distrib]
    simp [subTerm, hi]
  · simp only [hi, ↓reduceDIte, add_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro l _ hli
      have hnot : ¬ l.val + 1 = i.val := by omega
      simp [hli, hnot]
    · intro h; exact False.elim (h (Finset.mem_univ _))

/-- Non-adjacent separator rows of $\hat{\Pi}_k$ vanish identically: if `k.val ≠ s.val` and
`k.val ≠ s.val + 1`, then `piHat K hPsi k ⟨.sep s, a⟩ ⟨i, b⟩ = 0`. -/
theorem piHat_sep_eq_zero_of_ne {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1)) (k : Fin part.threads)
    (hk0 : k.val ≠ s.val) (hk1 : k.val ≠ s.val + 1) :
    ∀ (i : ℕ) (hi : i < part.segLen k)
      (a : Fin (part.sepDim s)) (b : Fin (part.segDim k ⟨i, hi⟩)),
      piHat K hPsi k ⟨.sep s, a⟩ ⟨⟨i, hi⟩, b⟩ = 0 := by
  intro i
  induction i with
  | zero =>
    intro hi a b
    have hrow : ∀ c : Fin (part.segDim k ⟨0, hi⟩),
        (∑ d, piHat K hPsi k ⟨.sep s, a⟩ ⟨⟨0, hi⟩, d⟩ * dHat K hPsi k ⟨0, hi⟩ c d) = 0 := by
      intro c
      have h := piHat_row_block_eq K hPsi k ⟨.sep s, a⟩ ⟨0, hi⟩ c
      have hcross : crossBlock K k ⟨.sep s, a⟩ ⟨⟨0, hi⟩, c⟩ = 0 :=
        K.permutedMatrix_sep_seg_eq_zero_of_ne s k hk0 hk1 ⟨0, hi⟩ a c
      simpa [hcross] using h
    let rvec : Matrix Unit (Fin (part.segDim k ⟨0, hi⟩)) ℝ :=
      Matrix.of fun _ d ↦ piHat K hPsi k ⟨.sep s, a⟩ ⟨⟨0, hi⟩, d⟩
    have hmul0 : rvec * (dHat K hPsi k ⟨0, hi⟩)ᵀ = 0 := by
      ext _ c; simpa [rvec, Matrix.mul_apply, Matrix.transpose_apply] using hrow c
    have hdet : IsUnit (dHat K hPsi k ⟨0, hi⟩)ᵀ.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dHat_transpose K hPsi k _)
    exact congrFun (congrFun (row_eq_zero_of_mul_transpose_eq_zero hdet rvec hmul0) ()) b
  | succ i ih =>
    intro hi a b
    have hprev : ∀ c : Fin (part.segDim k ⟨i, Nat.lt_of_succ_lt hi⟩),
        piHat K hPsi k ⟨.sep s, a⟩ ⟨⟨i, Nat.lt_of_succ_lt hi⟩, c⟩ = 0 :=
      fun c ↦ ih (Nat.lt_of_succ_lt hi) a c
    have hrow : ∀ c : Fin (part.segDim k ⟨i + 1, hi⟩),
        (∑ d, piHat K hPsi k ⟨.sep s, a⟩ ⟨⟨i + 1, hi⟩, d⟩ *
          dHat K hPsi k ⟨i + 1, hi⟩ c d) = 0 := by
      intro c
      have h := piHat_row_block_eq K hPsi k ⟨.sep s, a⟩ ⟨i + 1, hi⟩ c
      have hcross : crossBlock K k ⟨.sep s, a⟩ ⟨⟨i + 1, hi⟩, c⟩ = 0 :=
        K.permutedMatrix_sep_seg_eq_zero_of_ne s k hk0 hk1 ⟨i + 1, hi⟩ a c
      simpa [hcross, hprev] using h
    let rvec : Matrix Unit (Fin (part.segDim k ⟨i + 1, hi⟩)) ℝ :=
      Matrix.of fun _ d ↦ piHat K hPsi k ⟨.sep s, a⟩ ⟨⟨i + 1, hi⟩, d⟩
    have hmul0 : rvec * (dHat K hPsi k ⟨i + 1, hi⟩)ᵀ = 0 := by
      ext _ c; simpa [rvec, Matrix.mul_apply, Matrix.transpose_apply] using hrow c
    have hdet : IsUnit (dHat K hPsi k ⟨i + 1, hi⟩)ᵀ.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dHat_transpose K hPsi k _)
    exact congrFun (congrFun (row_eq_zero_of_mul_transpose_eq_zero hdet rvec hmul0) ()) b

/-- Zero fill-in before the last stage for $F_s$: in row `.sep s`, segment `s`, every stage
`i < segLen s - 1` of $\hat{\Pi}_s$ is zero. -/
theorem piHat_sep_left_lt_last_eq_zero {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1)) :
    ∀ (i : ℕ) (hi : i + 1 < part.segLen ⟨s.val, by omega⟩)
      (a : Fin (part.sepDim s)) (b : Fin (part.segDim ⟨s.val, by omega⟩ ⟨i, by omega⟩)),
      piHat K hPsi ⟨s.val, by omega⟩ ⟨.sep s, a⟩ ⟨⟨i, by omega⟩, b⟩ = 0 := by
  intro i
  induction i with
  | zero =>
    intro hi a b
    let k : Fin part.threads := ⟨s.val, by omega⟩
    have hk_len : part.segLen k = part.segLen ⟨s.val, by omega⟩ := rfl
    have h0 : 0 < part.segLen k := hk_len ▸ Nat.lt_of_succ_lt hi
    have hrow : ∀ c : Fin (part.segDim k ⟨0, h0⟩),
        (∑ d, piHat K hPsi k ⟨.sep s, a⟩ ⟨⟨0, h0⟩, d⟩ * dHat K hPsi k ⟨0, h0⟩ c d) = 0 := by
      intro c
      have h := piHat_row_block_eq K hPsi k ⟨.sep s, a⟩ ⟨0, h0⟩ c
      have hcross : crossBlock K k ⟨.sep s, a⟩ ⟨⟨0, h0⟩, c⟩ = 0 :=
        K.permutedMatrix_sep_seg_eq_zero_of_left_lt s k rfl
          (by change 0 + 1 ≠ part.segLen k; rw [hk_len]; omega) a c
      simpa [hcross] using h
    let rvec : Matrix Unit (Fin (part.segDim k ⟨0, h0⟩)) ℝ :=
      Matrix.of fun _ d ↦ piHat K hPsi k ⟨.sep s, a⟩ ⟨⟨0, h0⟩, d⟩
    have hmul0 : rvec * (dHat K hPsi k ⟨0, h0⟩)ᵀ = 0 := by
      ext _ c; simpa [rvec, Matrix.mul_apply, Matrix.transpose_apply] using hrow c
    have hdet : IsUnit (dHat K hPsi k ⟨0, h0⟩)ᵀ.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dHat_transpose K hPsi k _)
    exact congrFun (congrFun (row_eq_zero_of_mul_transpose_eq_zero hdet rvec hmul0) ()) b
  | succ i ih =>
    intro hi a b
    let k : Fin part.threads := ⟨s.val, by omega⟩
    have hk_len : part.segLen k = part.segLen ⟨s.val, by omega⟩ := rfl
    have hi1 : i + 1 < part.segLen k := hk_len ▸ Nat.lt_of_succ_lt hi
    have hprev : ∀ c : Fin (part.segDim k ⟨i, by omega⟩),
        piHat K hPsi k ⟨.sep s, a⟩ ⟨⟨i, by omega⟩, c⟩ = 0 :=
      fun c ↦ ih (by rw [← hk_len]; exact hi1) a c
    have hrow : ∀ c : Fin (part.segDim k ⟨i + 1, hi1⟩),
        (∑ d, piHat K hPsi k ⟨.sep s, a⟩ ⟨⟨i + 1, hi1⟩, d⟩ *
          dHat K hPsi k ⟨i + 1, hi1⟩ c d) = 0 := by
      intro c
      have h := piHat_row_block_eq K hPsi k ⟨.sep s, a⟩ ⟨i + 1, hi1⟩ c
      have hcross : crossBlock K k ⟨.sep s, a⟩ ⟨⟨i + 1, hi1⟩, c⟩ = 0 :=
        K.permutedMatrix_sep_seg_eq_zero_of_left_lt s k rfl
          (by change (i + 1) + 1 ≠ part.segLen k; rw [hk_len]; omega) a c
      simpa [hcross, hprev] using h
    let rvec : Matrix Unit (Fin (part.segDim k ⟨i + 1, hi1⟩)) ℝ :=
      Matrix.of fun _ d ↦ piHat K hPsi k ⟨.sep s, a⟩ ⟨⟨i + 1, hi1⟩, d⟩
    have hmul0 : rvec * (dHat K hPsi k ⟨i + 1, hi1⟩)ᵀ = 0 := by
      ext _ c; simpa [rvec, Matrix.mul_apply, Matrix.transpose_apply] using hrow c
    have hdet : IsUnit (dHat K hPsi k ⟨i + 1, hi1⟩)ᵀ.det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dHat_transpose K hPsi k _)
    exact congrFun (congrFun (row_eq_zero_of_mul_transpose_eq_zero hdet rvec hmul0) ()) b

/-- Algorithm 1 line 462 (`trsm`): `fHat K hPsi s * (dHat K hPsi s last)ᵀ = K.F s`. -/
theorem fHat_mul_dHat_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1)) :
    fHat K hPsi s *
      (dHat K hPsi ⟨s.val, by omega⟩
        ⟨part.segLen ⟨s.val, by omega⟩ - 1, Nat.sub_lt (part.segLen_pos _) Nat.one_pos⟩)ᵀ =
      K.F s := by
  let k : Fin part.threads := ⟨s.val, by omega⟩
  have hk_len : part.segLen k = part.segLen ⟨s.val, by omega⟩ := rfl
  let last : Fin (part.segLen k) :=
    ⟨part.segLen k - 1, Nat.sub_lt (part.segLen_pos k) Nat.one_pos⟩
  ext a b
  have h := piHat_row_block_eq K hPsi k ⟨.sep s, a⟩ last b
  have hcross : crossBlock K k ⟨.sep s, a⟩ ⟨last, b⟩ = K.F s a b :=
    K.permutedMatrix_sep_seg_left s a b
  by_cases hpos : 0 < last.val
  · have hprev : ∀ c : Fin (part.segDim k ⟨last.val - 1, by omega⟩),
        piHat K hPsi k ⟨.sep s, a⟩ ⟨⟨last.val - 1, by omega⟩, c⟩ = 0 :=
      fun c ↦ piHat_sep_left_lt_last_eq_zero K hPsi s (last.val - 1)
        (by change last.val - 1 + 1 < part.segLen k; dsimp [last]; have := part.segLen_pos k; omega)
        a c
    simpa [fHat, hpos, hprev, hcross, Matrix.mul_apply, Matrix.transpose_apply] using h
  · simpa [fHat, hpos, hcross, Matrix.mul_apply, Matrix.transpose_apply] using h

theorem fHat_eq_mul_inv_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1)) :
    fHat K hPsi s = K.F s *
      (dHat K hPsi ⟨s.val, by omega⟩
        ⟨part.segLen ⟨s.val, by omega⟩ - 1, Nat.sub_lt (part.segLen_pos _) Nat.one_pos⟩)⁻¹ᵀ := by
  have hdet : IsUnit (dHat K hPsi ⟨s.val, by omega⟩
      ⟨part.segLen ⟨s.val, by omega⟩ - 1, Nat.sub_lt (part.segLen_pos _) Nat.one_pos⟩)ᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dHat_transpose K hPsi _ _)
  rw [← fHat_mul_dHat_transpose K hPsi s, Matrix.mul_assoc, Matrix.transpose_nonsing_inv,
    Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- Algorithm 1 line 456 (`i = 0`, `trsm`): `bHatT K hPsi s 0 * (dHat K hPsi (s+1) 0)ᵀ = K.B s`. -/
theorem bHatT_zero_mul_dHat_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1)) :
    bHatT K hPsi s ⟨0, part.segLen_pos _⟩ *
      (dHat K hPsi ⟨s.val + 1, by omega⟩ ⟨0, part.segLen_pos _⟩)ᵀ = K.B s := by
  let k : Fin part.threads := ⟨s.val + 1, by omega⟩
  let z : Fin (part.segLen k) := ⟨0, part.segLen_pos k⟩
  ext a b
  have h := piHat_row_block_eq K hPsi k ⟨.sep s, a⟩ z b
  have hcross : crossBlock K k ⟨.sep s, a⟩ ⟨z, b⟩ = K.B s a b :=
    K.permutedMatrix_sep_seg_right s a b
  simpa [bHatT, z, hcross, Matrix.mul_apply, Matrix.transpose_apply] using h

theorem bHatT_zero_eq_mul_inv_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1)) :
    bHatT K hPsi s ⟨0, part.segLen_pos _⟩ = K.B s *
      (dHat K hPsi ⟨s.val + 1, by omega⟩ ⟨0, part.segLen_pos _⟩)⁻¹ᵀ := by
  have hdet : IsUnit (dHat K hPsi ⟨s.val + 1, by omega⟩ ⟨0, part.segLen_pos _⟩)ᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dHat_transpose K hPsi _ _)
  rw [← bHatT_zero_mul_dHat_transpose K hPsi s, Matrix.mul_assoc, Matrix.transpose_nonsing_inv,
    Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- Algorithm 1 lines 456 & 458 (`i + 1`, `gemm` + `trsm`):
`bHatT s (i+1) * (dHat (s+1) (i+1))ᵀ = -(bHatT s i * (eHat (s+1) i)ᵀ)`. -/
theorem bHatT_succ_mul_dHat_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1))
    (i : Fin (part.segLen ⟨s.val + 1, by omega⟩ - 1)) :
    bHatT K hPsi s ⟨i.val + 1, by omega⟩ *
        (dHat K hPsi ⟨s.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩)ᵀ =
      -(bHatT K hPsi s ⟨i.val, by omega⟩ *
        (eHat K hPsi ⟨s.val + 1, by omega⟩ i)ᵀ) := by
  let k : Fin part.threads := ⟨s.val + 1, by omega⟩
  let i1 : Fin (part.segLen k) :=
    ⟨i.val + 1, by change i.val + 1 < part.segLen ⟨s.val + 1, by omega⟩; omega⟩
  ext a b
  have h := piHat_row_block_eq K hPsi k ⟨.sep s, a⟩ i1 b
  have hcross : crossBlock K k ⟨.sep s, a⟩ ⟨i1, b⟩ = 0 :=
    K.permutedMatrix_sep_seg_eq_zero_of_right_pos s k rfl (Nat.succ_ne_zero i.val) a b
  have hi1 : 0 < i1.val := by simp [i1]
  simp only [hi1, ↓reduceDIte, hcross] at h
  have h1 : (bHatT K hPsi s i1 * (dHat K hPsi k i1)ᵀ) a b +
      (bHatT K hPsi s ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ * (eHat K hPsi k i)ᵀ) a b = 0 := by
    simpa [bHatT, i1, Matrix.mul_apply, Matrix.transpose_apply] using h
  rw [Matrix.neg_apply]
  linarith

theorem bHatT_succ_eq_mul_inv_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (s : Fin (part.threads - 1))
    (i : Fin (part.segLen ⟨s.val + 1, by omega⟩ - 1)) :
    bHatT K hPsi s ⟨i.val + 1, by omega⟩ =
      (-(bHatT K hPsi s ⟨i.val, by omega⟩ *
        (eHat K hPsi ⟨s.val + 1, by omega⟩ i)ᵀ)) *
        (dHat K hPsi ⟨s.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩)⁻¹ᵀ := by
  have hdet : IsUnit (dHat K hPsi ⟨s.val + 1, by omega⟩ ⟨i.val + 1, by omega⟩)ᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dHat_transpose K hPsi _ _)
  rw [← bHatT_succ_mul_dHat_transpose K hPsi s i, Matrix.mul_assoc, Matrix.transpose_nonsing_inv,
    Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- Algorithm 1 line 451 (`i = 0`, `trsm`): `gHat K hPsi k 0 * (dHat K hPsi k 0)ᵀ = K.G k 0`. -/
theorem gHat_zero_mul_dHat_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) :
    gHat K hPsi k ⟨0, part.segLen_pos k⟩ * (dHat K hPsi k ⟨0, part.segLen_pos k⟩)ᵀ =
      K.G k ⟨0, part.segLen_pos k⟩ := by
  let z : Fin (part.segLen k) := ⟨0, part.segLen_pos k⟩
  ext a b
  have h := piHat_row_block_eq K hPsi k ⟨.glob, a⟩ z b
  have hcross : crossBlock K k ⟨.glob, a⟩ ⟨z, b⟩ = K.G k z a b :=
    K.permutedMatrix_glob_seg k z a b
  simpa [gHat, z, hcross, Matrix.mul_apply, Matrix.transpose_apply] using h

theorem gHat_zero_eq_mul_inv_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) :
    gHat K hPsi k ⟨0, part.segLen_pos k⟩ =
      K.G k ⟨0, part.segLen_pos k⟩ * (dHat K hPsi k ⟨0, part.segLen_pos k⟩)⁻¹ᵀ := by
  have hdet : IsUnit (dHat K hPsi k ⟨0, part.segLen_pos k⟩)ᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dHat_transpose K hPsi _ _)
  rw [← gHat_zero_mul_dHat_transpose K hPsi k, Matrix.mul_assoc, Matrix.transpose_nonsing_inv,
    Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

/-- Algorithm 1 lines 451 & 454 (`i + 1`, `gemm` + `trsm`):
`gHat k (i+1) * (dHat k (i+1))ᵀ = K.G k (i+1) - gHat k i * (eHat k i)ᵀ`. -/
theorem gHat_succ_mul_dHat_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (i : Fin (part.segLen k - 1)) :
    gHat K hPsi k ⟨i.val + 1, by omega⟩ * (dHat K hPsi k ⟨i.val + 1, by omega⟩)ᵀ =
      K.G k ⟨i.val + 1, by omega⟩ - gHat K hPsi k ⟨i.val, by omega⟩ * (eHat K hPsi k i)ᵀ := by
  let i1 : Fin (part.segLen k) := ⟨i.val + 1, by omega⟩
  ext a b
  have h := piHat_row_block_eq K hPsi k ⟨.glob, a⟩ i1 b
  have hcross : crossBlock K k ⟨.glob, a⟩ ⟨i1, b⟩ = K.G k i1 a b :=
    K.permutedMatrix_glob_seg k i1 a b
  have hi1 : 0 < i1.val := by simp [i1]
  simp only [hi1, ↓reduceDIte, hcross] at h
  have h1 : (gHat K hPsi k i1 * (dHat K hPsi k i1)ᵀ) a b +
      (gHat K hPsi k ⟨i.val, Nat.lt_of_lt_pred i.isLt⟩ * (eHat K hPsi k i)ᵀ) a b =
        K.G k i1 a b := by
    simpa [gHat, i1, Matrix.mul_apply, Matrix.transpose_apply] using h
  rw [Matrix.sub_apply]
  linarith

theorem gHat_succ_eq_mul_inv_transpose {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (i : Fin (part.segLen k - 1)) :
    gHat K hPsi k ⟨i.val + 1, by omega⟩ =
      (K.G k ⟨i.val + 1, by omega⟩ - gHat K hPsi k ⟨i.val, by omega⟩ * (eHat K hPsi k i)ᵀ) *
        (dHat K hPsi k ⟨i.val + 1, by omega⟩)⁻¹ᵀ := by
  have hdet : IsUnit (dHat K hPsi k ⟨i.val + 1, by omega⟩)ᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_dHat_transpose K hPsi _ _)
  rw [← gHat_succ_mul_dHat_transpose K hPsi k i, Matrix.mul_assoc, Matrix.transpose_nonsing_inv,
    Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one]

lemma segDim_eq_of_eq {part : BlockPartition} {k₁ k₂ : Fin part.threads}
    (hk : k₁ = k₂) {i₁ : Fin (part.segLen k₁)} {i₂ : Fin (part.segLen k₂)}
    (hi : i₁.val = i₂.val) : part.segDim k₁ i₁ = part.segDim k₂ i₂ := by
  subst hk
  congr 1
  exact Fin.ext hi

/-- Complete entrywise characterization of $\hat{\Pi}_k$ via `bHatT`, `fHat`, `gHat`. -/
theorem piHat_apply_eq {part : BlockPartition} (K : BlockTridiagArrowKKT part)
    (hPsi : K.toMatrix.PosDef) (k : Fin part.threads) (t : TailIdx part) (u : SegIdx part k) :
    piHat K hPsi k t u =
      match t with
      | ⟨.sep s, a⟩ =>
        if hk1 : k.val = s.val + 1 then
          let heq : k = ⟨s.val + 1, by omega⟩ := Fin.ext hk1
          let i' : Fin (part.segLen ⟨s.val + 1, by omega⟩) :=
            ⟨u.1.val, by rw [← heq]; exact u.1.isLt⟩
          bHatT K hPsi s i' a (u.2.cast (segDim_eq_of_eq heq rfl))
        else if hk0 : k.val = s.val then
          if hlast : u.1.val + 1 = part.segLen k then
            fHat K hPsi s a (u.2.cast (segDim_eq_of_eq (Fin.ext hk0)
              (by dsimp; rw [show part.segLen ⟨s.val, by omega⟩ = part.segLen k by
                congr 1; exact Fin.ext hk0.symm]; omega)))
          else 0
        else 0
      | ⟨.glob, a⟩ => gHat K hPsi k u.1 a u.2 := by
  rcases t with ⟨tb, a⟩
  rcases u with ⟨i, b⟩
  cases tb with
  | glob => rfl
  | sep s =>
    dsimp only
    split_ifs with hk1 hk0 hlast
    · rcases k with ⟨kv, klt⟩
      dsimp at hk1
      subst hk1
      have hsub : ∀ (j : Fin (part.segLen ⟨s.val + 1, klt⟩)) (hj : j = i)
          (hdim : part.segDim ⟨s.val + 1, klt⟩ i = part.segDim ⟨s.val + 1, klt⟩ j),
          piHat K hPsi ⟨s.val + 1, klt⟩ ⟨.sep s, a⟩ ⟨i, b⟩ =
            bHatT K hPsi s j a (b.cast hdim) := by
        rintro j rfl hdim; rfl
      exact hsub _ (Fin.ext rfl) _
    · rcases k with ⟨kv, klt⟩
      dsimp at hk0 hlast
      subst hk0
      have hsub : ∀ (j : Fin (part.segLen ⟨s.val, klt⟩)) (hj : j = i)
          (hdim : part.segDim ⟨s.val, klt⟩ i = part.segDim ⟨s.val, klt⟩ j),
          piHat K hPsi ⟨s.val, klt⟩ ⟨.sep s, a⟩ ⟨i, b⟩ =
            piHat K hPsi ⟨s.val, klt⟩ ⟨.sep s, a⟩ ⟨j, b.cast hdim⟩ := by
        rintro j rfl hdim; rfl
      exact hsub _ (Fin.ext (by dsimp; have := part.segLen_pos ⟨s.val, klt⟩; omega)) _
    · rcases k with ⟨kv, klt⟩
      dsimp at hk0 hlast
      subst hk0
      exact piHat_sep_left_lt_last_eq_zero K hPsi s i.val
        (by have := i.isLt; omega) a b
    · exact piHat_sep_eq_zero_of_ne K hPsi s k hk0 hk1 i.val i.isLt a b

end CrossRegionPi

end Papers.arxiv_2511_00946
