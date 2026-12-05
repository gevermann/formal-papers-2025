module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jakub Kružík, David Horák, "Accelerating
   MPGP-type Methods Through Preconditioning", arXiv:2507.00617,
   https://arxiv.org/abs/2507.00617v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00617.BoxQP
public import PaperLib.Optimization.Conic.SymmetricKronecker
public import PaperLib.NumericalAnalysis.LinearAlgebra.SchurMultigrid
public import PaperLib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Preconditioning in Face and Approximate Preconditioning in Face

Formalization of preconditioning in face and approximate preconditioning in face
(`arXiv:2507.00617`, Sections 4 and 5):

1. **Free/active index partition and block decomposition** (Section 4):
   index subtypes `FreeIdx l u x` and `ActiveIdx l u x`, partition equivalence
   `freeActiveEquiv hx : FreeIdx l u x ⊕ ActiveIdx l u x ≃ ι` for `x ∈ boxSet l u`, principal and
   off-diagonal subblocks `freeFreeBlock`, `freeActiveBlock`, `activeFreeBlock`, and
   `activeActiveBlock`, block-partition identity `reorderedMatrix_eq_fromBlocks`, and positive
   definiteness of the principal blocks.
2. **Exact preconditioning in face and 3D cube contact counting** (Section 4, Eq. 3):
   block preconditioner `precondInFaceBlock M_FF = fromBlocks M_FF⁻¹ 0 0 0` satisfying
   `precondInFaceBlock M_FF *ᵥ Sum.elim gf_F 0 = Sum.elim (M_FF⁻¹ *ᵥ gf_F) 0`, original-coordinate
   operator `precondInFace l u x Mbar v`, and active/free index counts `n^3`, `n^2`, `(n - 1) * n^2`
   on the 3D cube contact model `CubeIdx n` / `cubeContactFace n`.
3. **Approximate preconditioning in face, Schur complements, and Woodbury formulas** (Section 5):
   `gradSplitFree`, `approxPrecondInFace`, primary and dual Schur complements
   `faceSchurComplement` and `dualFaceSchurComplement`, positive definiteness via
   `Matrix.PosDef.schurComplement₂₂_posDef`, Schur complement reduction
   `approxPrecondInFace_eq_schurComplement_inv`, Woodbury expansion identities
   `faceSchurComplement_inv_eq_add`, `faceSchurComplement_inv_eq_factor`, and
   `faceSchurComplement_inv_mul_eq`, free-index projection block matrix `freeProjBlock`, block
   preconditioner `approxPrecondBlockMat`, Theorem 5.1 Part 2 preconditioned operator identity
   `approxPrecondBlockMat_mul_fromBlocks` (`eq:precondop`), and original-coordinate operator
   `approxPrecondMatrix` with `approxPrecondMatrix_mul_eq_reindex` and
   `approxPrecondMatrix_mulVec_eq`.
4. **Descent positivity and exact face-step bridge properties** (Sections 4 and 5):
   gradient descent nonnegativity `dotProduct_precondInFace_nonneg` and
   `dotProduct_approxPrecondInFace_nonneg`, free-coordinate inverse action
   `mulVec_precondInFace_eq_freeGrad`, and exact Newton-step recovery on a shared active face
   `precondInFace_eq_sub_of_same_activeSet`.

## Main declarations

- `Papers.arxiv_2507_00617.FreeIdx`, `Papers.arxiv_2507_00617.ActiveIdx`,
  `Papers.arxiv_2507_00617.freeActiveEquiv`, `Papers.arxiv_2507_00617.freeFreeBlock`,
  `Papers.arxiv_2507_00617.freeActiveBlock`, `Papers.arxiv_2507_00617.activeFreeBlock`,
  `Papers.arxiv_2507_00617.activeActiveBlock`,
  `Papers.arxiv_2507_00617.reorderedMatrix_eq_fromBlocks`.
- `Papers.arxiv_2507_00617.precondInFaceBlock`,
  `Papers.arxiv_2507_00617.precondInFaceBlock_mulVec_elim`,
  `Papers.arxiv_2507_00617.precondInFace`,
  `Papers.arxiv_2507_00617.precondInFace_comp_freeActiveEquiv`.
- `Papers.arxiv_2507_00617.CubeIdx`, `Papers.arxiv_2507_00617.cubeContactFace`,
  `Papers.arxiv_2507_00617.card_cubeIdx`, `Papers.arxiv_2507_00617.card_cubeContactFace`,
  `Papers.arxiv_2507_00617.card_cubeInteriorCompl`.
- `Papers.arxiv_2507_00617.gradSplitFree`, `Papers.arxiv_2507_00617.approxPrecondInFace`,
  `Papers.arxiv_2507_00617.faceSchurComplement`,
  `Papers.arxiv_2507_00617.dualFaceSchurComplement`,
  `Papers.arxiv_2507_00617.posDef_faceSchurComplement`,
  `Papers.arxiv_2507_00617.posDef_dualFaceSchurComplement`.
- `Papers.arxiv_2507_00617.inv_fromBlocks_mulVec_elim_inl`,
  `Papers.arxiv_2507_00617.approxPrecondInFace_eq_schurComplement_inv`,
  `Papers.arxiv_2507_00617.faceSchurComplement_inv_eq_add`,
  `Papers.arxiv_2507_00617.faceSchurComplement_inv_eq_factor`,
  `Papers.arxiv_2507_00617.faceSchurComplement_inv_mul_eq`.
- `Papers.arxiv_2507_00617.dotProduct_precondInFace_nonneg`,
  `Papers.arxiv_2507_00617.dotProduct_approxPrecondInFace_nonneg`,
  `Papers.arxiv_2507_00617.mulVec_precondInFace_eq_freeGrad`,
  `Papers.arxiv_2507_00617.precondInFace_eq_sub_of_same_activeSet`.
- `Papers.arxiv_2507_00617.freeProjBlock`, `Papers.arxiv_2507_00617.freeProjBlock_mulVec`,
  `Papers.arxiv_2507_00617.freeProjBlock_mulVec_elim`,
  `Papers.arxiv_2507_00617.freeProjBlock_mul_fromBlocks_mul_freeProjBlock`,
  `Papers.arxiv_2507_00617.approxPrecondBlockMat`,
  `Papers.arxiv_2507_00617.approxPrecondBlockMat_mul_fromBlocks`,
  `Papers.arxiv_2507_00617.approxPrecondBlockMat_eq_proj_mul_inv_mul_proj`,
  `Papers.arxiv_2507_00617.approxPrecondBlockMat_toBlocks_mul`,
  `Papers.arxiv_2507_00617.approxPrecondBlockMat_toBlocks_eq_proj_mul_inv_mul_proj`,
  `Papers.arxiv_2507_00617.approxPrecondMatrix`,
  `Papers.arxiv_2507_00617.approxPrecondMatrix_eq_proj_mul_inv_mul_proj`,
  `Papers.arxiv_2507_00617.approxPrecondMatrix_mul_eq_reindex`,
  `Papers.arxiv_2507_00617.reindex_symm_approxPrecondMatrix_mul`,
  `Papers.arxiv_2507_00617.approxPrecondMatrix_mul_submatrix_freeActiveEquiv`,
  `Papers.arxiv_2507_00617.approxPrecondMatrix_mulVec_eq`,
  `Papers.arxiv_2507_00617.approxPrecondMatrix_mulVec_freeGrad_eq`.

## Source correspondence

- `main.tex` (`arXiv:2507.00617`, Sections 4 and 5):
  - Section 4 (, , 3D cube contact problem):
    `FreeIdx`, `ActiveIdx`, `freeActiveEquiv`, `freeFreeBlock`, `freeActiveBlock`,
    `activeFreeBlock`, `activeActiveBlock`, `reorderedMatrix_eq_fromBlocks`,
    `precondInFaceBlock`, `precondInFaceBlock_mulVec_elim`, `precondInFace`,
    `precondInFace_comp_freeActiveEquiv`, `CubeIdx`, `cubeContactFace`, `card_cubeIdx`,
    `card_cubeContactFace`, `card_cubeInteriorCompl`, `dotProduct_precondInFace_nonneg`,
    `mulVec_precondInFace_eq_freeGrad`, `precondInFace_eq_sub_of_same_activeSet`.
  - Section 5 (, $\text{gradientSplit}_{\text{Free}}$, Schur complement
    $\bm{S} = \MM_{\mathcal{F}\mathcal{F}} - \MM_{\mathcal{F}\mathcal{A}}
    \MM_{\mathcal{A}\mathcal{A}}^{-1} \MM_{\mathcal{A}\mathcal{F}}$, Woodbury expansions):
    `gradSplitFree`, `approxPrecondInFace`, `faceSchurComplement`, `dualFaceSchurComplement`,
    `posDef_faceSchurComplement`, `posDef_dualFaceSchurComplement`,
    `inv_fromBlocks_mulVec_elim_inl`, `approxPrecondInFace_eq_schurComplement_inv`,
    `faceSchurComplement_inv_eq_add`, `faceSchurComplement_inv_eq_factor`,
    `faceSchurComplement_inv_mul_eq`, `dotProduct_approxPrecondInFace_nonneg`.
  - Section 5, Theorem 5.1 Part 2 (, ,
    `main.tex:666-687`):
    `freeProjBlock`, `freeProjBlock_mulVec`, `freeProjBlock_mulVec_elim`,
    `freeProjBlock_mul_fromBlocks_mul_freeProjBlock`, `approxPrecondBlockMat`,
    `approxPrecondBlockMat_mul_fromBlocks`, `approxPrecondBlockMat_eq_proj_mul_inv_mul_proj`,
    `approxPrecondBlockMat_toBlocks_mul`,
    `approxPrecondBlockMat_toBlocks_eq_proj_mul_inv_mul_proj`, `approxPrecondMatrix`,
    `approxPrecondMatrix_eq_proj_mul_inv_mul_proj`, `approxPrecondMatrix_mul_eq_reindex`,
    `reindex_symm_approxPrecondMatrix_mul`,
    `approxPrecondMatrix_mul_submatrix_freeActiveEquiv`, `approxPrecondMatrix_mulVec_eq`,
    `approxPrecondMatrix_mulVec_freeGrad_eq`.
-/

@[expose] public section

namespace Papers.arxiv_2507_00617

open Matrix Set

/-- Subtype of free coordinates $\mathcal{F}(x) = \{i \mid l_i < x_i < u_i\}$. -/
abbrev FreeIdx {ι : Type*} (l u x : ι → ℝ) :=
  {i : ι // i ∈ freeSet l u x}

/-- Subtype of active coordinates $\mathcal{A}(x) = \{i \mid x_i = l_i \text{ or } x_i = u_i\}$. -/
abbrev ActiveIdx {ι : Type*} (l u x : ι → ℝ) :=
  {i : ι // i ∈ activeSet l u x}

/-- Local `Fintype` instance for the subtype of free coordinates `FreeIdx l u x`. -/
noncomputable local instance instFintypeFreeIdx {ι : Type*} [Fintype ι] (l u x : ι → ℝ) :
    Fintype (FreeIdx l u x) := by
  classical
  exact Subtype.fintype _

/-- Local `Fintype` instance for the subtype of active coordinates `ActiveIdx l u x`. -/
noncomputable local instance instFintypeActiveIdx {ι : Type*} [Fintype ι] (l u x : ι → ℝ) :
    Fintype (ActiveIdx l u x) := by
  classical
  exact Subtype.fintype _

/-- Local `Decidable` instance for membership in `freeSet l u x`. -/
noncomputable local instance instDecidableMemFreeSet {ι : Type*} (l u x : ι → ℝ) (i : ι) :
    Decidable (i ∈ freeSet l u x) :=
  Classical.propDecidable _

section FreeActivePartition

variable {ι : Type*}

/-- Equivalence `FreeIdx l u x ⊕ ActiveIdx l u x ≃ ι` splitting coordinates of a feasible point
`x ∈ boxSet l u` into free and active indices. -/
noncomputable def freeActiveEquiv {l u x : ι → ℝ} (hx : x ∈ boxSet l u) :
    FreeIdx l u x ⊕ ActiveIdx l u x ≃ ι where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun i := by
    classical
    exact if hi : i ∈ freeSet l u x then Sum.inl ⟨i, hi⟩
    else Sum.inr ⟨i, (activeSet_freeSet_compl (mem_boxSet_iff.mp hx)) ▸ hi⟩
  left_inv := by
    rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · simp [hi]
    · have hnot : i ∉ freeSet l u x :=
        Set.disjoint_left.mp (disjoint_activeSet_freeSet l u x) hi
      simp [hnot]
  right_inv i := by
    dsimp only
    split_ifs <;> rfl

@[simp, grind =]
theorem freeActiveEquiv_inl {l u x : ι → ℝ} (hx : x ∈ boxSet l u) (i : FreeIdx l u x) :
    freeActiveEquiv hx (Sum.inl i) = i.1 := rfl

@[simp, grind =]
theorem freeActiveEquiv_inr {l u x : ι → ℝ} (hx : x ∈ boxSet l u) (j : ActiveIdx l u x) :
    freeActiveEquiv hx (Sum.inr j) = j.1 := rfl

theorem freeActiveEquiv_symm_of_mem_freeSet {l u x : ι → ℝ} (hx : x ∈ boxSet l u) {i : ι}
    (hi : i ∈ freeSet l u x) :
    (freeActiveEquiv hx).symm i = Sum.inl ⟨i, hi⟩ :=
  (freeActiveEquiv hx).injective (by simp)

theorem freeActiveEquiv_symm_of_mem_activeSet {l u x : ι → ℝ} (hx : x ∈ boxSet l u) {i : ι}
    (hi : i ∈ activeSet l u x) :
    (freeActiveEquiv hx).symm i = Sum.inr ⟨i, hi⟩ :=
  (freeActiveEquiv hx).injective (by simp)

/-- Cardinality partition $|\mathcal{F}(x)| + |\mathcal{A}(x)| = |\iota|$ for finite index sets.
-/
theorem card_freeIdx_add_card_activeIdx [Fintype ι] {l u x : ι → ℝ} (hx : x ∈ boxSet l u) :
    Fintype.card (FreeIdx l u x) + Fintype.card (ActiveIdx l u x) = Fintype.card ι := by
  simpa only [Fintype.card_sum] using Fintype.card_congr (freeActiveEquiv hx)

/-- Free–free principal subblock $M_{\mathcal{F}\mathcal{F}}$. -/
def freeFreeBlock {R : Type*} (l u x : ι → ℝ) (M : Matrix ι ι R) :
    Matrix (FreeIdx l u x) (FreeIdx l u x) R :=
  M.submatrix Subtype.val Subtype.val

theorem freeFreeBlock_def {R : Type*} (l u x : ι → ℝ) (M : Matrix ι ι R) :
    freeFreeBlock l u x M = M.submatrix Subtype.val Subtype.val := rfl

@[simp, grind =]
theorem freeFreeBlock_apply {R : Type*} (l u x : ι → ℝ) (M : Matrix ι ι R)
    (i j : FreeIdx l u x) :
    freeFreeBlock l u x M i j = M i.1 j.1 := rfl

/-- Free–active off-diagonal subblock $M_{\mathcal{F}\mathcal{A}}$. -/
def freeActiveBlock {R : Type*} (l u x : ι → ℝ) (M : Matrix ι ι R) :
    Matrix (FreeIdx l u x) (ActiveIdx l u x) R :=
  M.submatrix Subtype.val Subtype.val

theorem freeActiveBlock_def {R : Type*} (l u x : ι → ℝ) (M : Matrix ι ι R) :
    freeActiveBlock l u x M = M.submatrix Subtype.val Subtype.val := rfl

@[simp, grind =]
theorem freeActiveBlock_apply {R : Type*} (l u x : ι → ℝ) (M : Matrix ι ι R)
    (i : FreeIdx l u x) (j : ActiveIdx l u x) :
    freeActiveBlock l u x M i j = M i.1 j.1 := rfl

/-- Active–free off-diagonal subblock $M_{\mathcal{A}\mathcal{F}}$. -/
def activeFreeBlock {R : Type*} (l u x : ι → ℝ) (M : Matrix ι ι R) :
    Matrix (ActiveIdx l u x) (FreeIdx l u x) R :=
  M.submatrix Subtype.val Subtype.val

theorem activeFreeBlock_def {R : Type*} (l u x : ι → ℝ) (M : Matrix ι ι R) :
    activeFreeBlock l u x M = M.submatrix Subtype.val Subtype.val := rfl

@[simp, grind =]
theorem activeFreeBlock_apply {R : Type*} (l u x : ι → ℝ) (M : Matrix ι ι R)
    (i : ActiveIdx l u x) (j : FreeIdx l u x) :
    activeFreeBlock l u x M i j = M i.1 j.1 := rfl

/-- Active–active principal subblock $M_{\mathcal{A}\mathcal{A}}$. -/
def activeActiveBlock {R : Type*} (l u x : ι → ℝ) (M : Matrix ι ι R) :
    Matrix (ActiveIdx l u x) (ActiveIdx l u x) R :=
  M.submatrix Subtype.val Subtype.val

theorem activeActiveBlock_def {R : Type*} (l u x : ι → ℝ) (M : Matrix ι ι R) :
    activeActiveBlock l u x M = M.submatrix Subtype.val Subtype.val := rfl

@[simp, grind =]
theorem activeActiveBlock_apply {R : Type*} (l u x : ι → ℝ) (M : Matrix ι ι R)
    (i j : ActiveIdx l u x) :
    activeActiveBlock l u x M i j = M i.1 j.1 := rfl

/-- Reordering `M` along `freeActiveEquiv hx` yields the `2 × 2` block partition
$\begin{pmatrix} M_{\mathcal{F}\mathcal{F}} & M_{\mathcal{F}\mathcal{A}} \\
M_{\mathcal{A}\mathcal{F}} & M_{\mathcal{A}\mathcal{A}} \end{pmatrix}$. -/
theorem reorderedMatrix_eq_fromBlocks {R : Type*} {l u x : ι → ℝ} (hx : x ∈ boxSet l u)
    (M : Matrix ι ι R) :
    M.submatrix (freeActiveEquiv hx) (freeActiveEquiv hx) =
      fromBlocks (freeFreeBlock l u x M) (freeActiveBlock l u x M)
        (activeFreeBlock l u x M) (activeActiveBlock l u x M) := by
  ext (i | i) (j | j) <;> rfl

/-- Inverse permutation identity recovering `M` from its `2 × 2` free/active block partition. -/
theorem fromBlocks_submatrix_freeActiveEquiv_symm {R : Type*} {l u x : ι → ℝ}
    (hx : x ∈ boxSet l u) (M : Matrix ι ι R) :
    (fromBlocks (freeFreeBlock l u x M) (freeActiveBlock l u x M)
      (activeFreeBlock l u x M) (activeActiveBlock l u x M)).submatrix
      (freeActiveEquiv hx).symm (freeActiveEquiv hx).symm = M := by
  rw [← reorderedMatrix_eq_fromBlocks hx M]
  ext i j
  simp

/-- The free–free principal subblock `freeFreeBlock l u x M` of a positive definite matrix is
positive definite. -/
theorem posDef_freeFreeBlock {l u x : ι → ℝ} {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (freeFreeBlock l u x M).PosDef :=
  hM.submatrix Subtype.val_injective

/-- The active–active principal subblock `activeActiveBlock l u x M` of a positive definite matrix
is positive definite. -/
theorem posDef_activeActiveBlock {l u x : ι → ℝ} {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (activeActiveBlock l u x M).PosDef :=
  hM.submatrix Subtype.val_injective

/-- The `2 × 2` free/active block partition of a positive definite matrix is positive definite. -/
theorem posDef_fromBlocks_freeActive {l u x : ι → ℝ} (hx : x ∈ boxSet l u)
    {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (fromBlocks (freeFreeBlock l u x M) (freeActiveBlock l u x M)
      (activeFreeBlock l u x M) (activeActiveBlock l u x M)).PosDef := by
  rw [← reorderedMatrix_eq_fromBlocks hx M]
  exact hM.submatrix (freeActiveEquiv hx).injective

end FreeActivePartition

section PreconditioningInFace

/-- Block preconditioner in face (`arXiv:2507.00617`, Section 4, Eq. 3):
$\begin{pmatrix} M_{\mathcal{F}\mathcal{F}}^{-1} & 0 \\ 0 & 0 \end{pmatrix}$. -/
noncomputable def precondInFaceBlock {F A : Type*} [Fintype F] [DecidableEq F]
    (M_FF : Matrix F F ℝ) : Matrix (F ⊕ A) (F ⊕ A) ℝ :=
  fromBlocks M_FF⁻¹ 0 0 0

theorem precondInFaceBlock_def {F A : Type*} [Fintype F] [DecidableEq F]
    (M_FF : Matrix F F ℝ) :
    precondInFaceBlock (A := A) M_FF = fromBlocks M_FF⁻¹ 0 0 0 := rfl

/-- Applying `precondInFaceBlock M_FF` to `(gf_F; 0)` yields `(M_FF⁻¹ *ᵥ gf_F; 0)`
(`arXiv:2507.00617`, Section 4, Eq. 3). -/
theorem precondInFaceBlock_mulVec_elim {F A : Type*} [Fintype F] [Fintype A] [DecidableEq F]
    (M_FF : Matrix F F ℝ) (gf_F : F → ℝ) :
    precondInFaceBlock M_FF *ᵥ Sum.elim gf_F (0 : A → ℝ) =
      Sum.elim (M_FF⁻¹ *ᵥ gf_F) (0 : A → ℝ) := by
  ext (i | j)
  · simp [precondInFaceBlock, mulVec, dotProduct, Fintype.sum_sum_type]
  · simp [precondInFaceBlock, mulVec, dotProduct, Fintype.sum_sum_type]

/-- Original-coordinate preconditioning-in-face operator (`arXiv:2507.00617`, Section 4, Eq. 3):
applies `(freeFreeBlock l u x Mbar)⁻¹` on the free coordinates and sets active coordinates to `0`.
-/
noncomputable def precondInFace {ι : Type*} [Fintype ι] [DecidableEq ι] (l u x : ι → ℝ)
    (Mbar : Matrix ι ι ℝ) (v : ι → ℝ) : ι → ℝ :=
  fun i ↦
    if hi : i ∈ freeSet l u x then
      ((freeFreeBlock l u x Mbar)⁻¹ *ᵥ (fun j : FreeIdx l u x ↦ v j.1)) ⟨i, hi⟩
    else 0

theorem precondInFace_apply_of_mem_freeSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {l u x : ι → ℝ} (Mbar : Matrix ι ι ℝ) (v : ι → ℝ) {i : ι} (hi : i ∈ freeSet l u x) :
    precondInFace l u x Mbar v i =
      ((freeFreeBlock l u x Mbar)⁻¹ *ᵥ (fun j : FreeIdx l u x ↦ v j.1)) ⟨i, hi⟩ := by
  simp only [precondInFace]
  split_ifs
  rfl

/-- `precondInFace` vanishes identically on `activeSet l u x`. -/
theorem precondInFace_eq_zero_of_mem_activeSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {l u x : ι → ℝ} (Mbar : Matrix ι ι ℝ) (v : ι → ℝ) {i : ι} (hi : i ∈ activeSet l u x) :
    precondInFace l u x Mbar v i = 0 := by
  have hnot : i ∉ freeSet l u x :=
    Set.disjoint_left.mp (disjoint_activeSet_freeSet l u x) hi
  simp [precondInFace, hnot]

/-- Applying `precondInFace` to `freeGrad l u x g` equals applying it directly to `g`. -/
theorem precondInFace_freeGrad {ι : Type*} [Fintype ι] [DecidableEq ι] (l u x : ι → ℝ)
    (Mbar : Matrix ι ι ℝ) (g : ι → ℝ) :
    precondInFace l u x Mbar (freeGrad l u x g) = precondInFace l u x Mbar g := by
  ext i
  by_cases hi : i ∈ freeSet l u x
  · rw [precondInFace_apply_of_mem_freeSet Mbar _ hi,
      precondInFace_apply_of_mem_freeSet Mbar _ hi]
    congr 1
    ext j
    simp [freeGrad_apply, j.2.1, j.2.2]
  · simp [precondInFace, hi]

/-- Under `freeActiveEquiv hx`, `precondInFace l u x Mbar v` agrees with `precondInFaceBlock`
applied to `Sum.elim (fun j : FreeIdx l u x ↦ v j.1) 0`. -/
theorem precondInFace_comp_freeActiveEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {l u x : ι → ℝ} (hx : x ∈ boxSet l u) (Mbar : Matrix ι ι ℝ) (v : ι → ℝ) :
    precondInFace l u x Mbar v ∘ freeActiveEquiv hx =
      precondInFaceBlock (freeFreeBlock l u x Mbar) *ᵥ
        Sum.elim (fun j : FreeIdx l u x ↦ v j.1) (0 : ActiveIdx l u x → ℝ) := by
  rw [precondInFaceBlock_mulVec_elim]
  ext (j | k)
  · simp [precondInFace_apply_of_mem_freeSet Mbar v j.2]
  · simp [precondInFace_eq_zero_of_mem_activeSet Mbar v k.2]

/-- Grid index type `Fin n × Fin n × Fin n` for an `n × n × n` 3D cube discretization
(`arXiv:2507.00617`, Section 4). -/
abbrev CubeIdx (n : ℕ) :=
  Fin n × Fin n × Fin n

/-- Contact face `{p ∈ CubeIdx n | p.1.1 = 0}` on one side of the 3D cube (`arXiv:2507.00617`,
Section 4). -/
def cubeContactFace (n : ℕ) : Finset (CubeIdx n) :=
  Finset.univ.filter fun p ↦ p.1.1 = 0

/-- Total number of unknowns on an `n × n × n` 3D cube is `n^3`. -/
theorem card_cubeIdx (n : ℕ) : Fintype.card (CubeIdx n) = n ^ 3 := by
  simp [CubeIdx]
  ring

/-- Number of potentially active contact unknowns on one face of an `n × n × n` cube is `n^2`. -/
theorem card_cubeContactFace (n : ℕ) : (cubeContactFace n).card = n ^ 2 := by
  rcases n with _ | m
  · have hemp : cubeContactFace 0 = ∅ := by
      ext p
      exact Fin.elim0 p.1
    simp [hemp]
  · have hcard : (Finset.univ : Finset (Fin (m + 1) × Fin (m + 1))).card =
        (cubeContactFace (m + 1)).card := by
      refine Finset.card_bij (fun q _ ↦ ((0 : Fin (m + 1)), q.1, q.2)) ?_ ?_ ?_
      · intro q _
        simp [cubeContactFace]
      · intro q₁ _ q₂ _ h
        exact (Prod.mk.inj h).2
      · intro p hp
        simp only [cubeContactFace, Finset.mem_filter, Finset.mem_univ, true_and] at hp
        refine ⟨(p.2.1, p.2.2), Finset.mem_univ _, ?_⟩
        rcases p with ⟨p1, p2, p3⟩
        ext
        · exact hp.symm
        · rfl
        · rfl
    rw [← hcard]
    simp [sq]

/-- Ratio relation `(cubeContactFace n).card * n = Fintype.card (CubeIdx n)` (at most `1/n` of
all unknowns lie on the contact face). -/
theorem card_cubeContactFace_mul (n : ℕ) :
    (cubeContactFace n).card * n = Fintype.card (CubeIdx n) := by
  rw [card_cubeContactFace, card_cubeIdx]
  ring

/-- Number of unconditionally unconstrained unknowns outside the contact face is `(n - 1) * n^2`.
-/
theorem card_cubeInteriorCompl (n : ℕ) :
    (Finset.univ \ cubeContactFace n).card = (n - 1) * n ^ 2 := by
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, card_cubeIdx,
    card_cubeContactFace]
  rcases n with _ | m
  · simp
  · simp only [Nat.add_sub_cancel]
    exact Nat.sub_eq_of_eq_add (by ring)

end PreconditioningInFace

section ApproxPreconditioningInFace

/-- Free-set restriction operator $\text{gradientSplit}_{\text{Free}}(v)$ (`arXiv:2507.00617`,
Section 5): keeps $v_i$ on $\mathcal{F}(x) = \{i \mid l_i < x_i < u_i\}$ and zeroes out all
other entries. -/
noncomputable def gradSplitFree {ι : Type*} (l u x v : ι → ℝ) : ι → ℝ :=
  fun i ↦ if l i < x i ∧ x i < u i then v i else 0

theorem gradSplitFree_def {ι : Type*} (l u x v : ι → ℝ) :
    gradSplitFree l u x v = fun i ↦ if l i < x i ∧ x i < u i then v i else 0 := rfl

@[simp, grind =]
theorem gradSplitFree_apply {ι : Type*} (l u x v : ι → ℝ) (i : ι) :
    gradSplitFree l u x v i = if l i < x i ∧ x i < u i then v i else 0 := rfl

theorem gradSplitFree_eq_freeGrad {ι : Type*} (l u x v : ι → ℝ) :
    gradSplitFree l u x v = freeGrad l u x v := rfl

theorem gradSplitFree_eq_of_mem_freeSet {ι : Type*} {l u x : ι → ℝ} (v : ι → ℝ) {i : ι}
    (hi : i ∈ freeSet l u x) :
    gradSplitFree l u x v i = v i := by
  simp [gradSplitFree_apply, hi.1, hi.2]

theorem gradSplitFree_eq_zero_of_mem_activeSet {ι : Type*} {l u x : ι → ℝ} (v : ι → ℝ) {i : ι}
    (hi : i ∈ activeSet l u x) :
    gradSplitFree l u x v i = 0 :=
  freeGrad_eq_zero_of_mem_activeSet hi

/-- Approximate preconditioning in face (`arXiv:2507.00617`, Section 5):
$\text{gradientSplit}_{\text{Free}}(\overline{M}^{-1} g^f)$. -/
noncomputable def approxPrecondInFace {ι : Type*} [Fintype ι] [DecidableEq ι] (l u x : ι → ℝ)
    (Mbar : Matrix ι ι ℝ) (g : ι → ℝ) : ι → ℝ :=
  gradSplitFree l u x (Mbar⁻¹ *ᵥ freeGrad l u x g)

theorem approxPrecondInFace_def {ι : Type*} [Fintype ι] [DecidableEq ι] (l u x : ι → ℝ)
    (Mbar : Matrix ι ι ℝ) (g : ι → ℝ) :
    approxPrecondInFace l u x Mbar g = gradSplitFree l u x (Mbar⁻¹ *ᵥ freeGrad l u x g) := rfl

@[simp, grind =]
theorem approxPrecondInFace_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (l u x : ι → ℝ)
    (Mbar : Matrix ι ι ℝ) (g : ι → ℝ) (i : ι) :
    approxPrecondInFace l u x Mbar g i =
      if l i < x i ∧ x i < u i then (Mbar⁻¹ *ᵥ freeGrad l u x g) i else 0 := rfl

theorem approxPrecondInFace_eq_zero_of_mem_activeSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {l u x : ι → ℝ} (Mbar : Matrix ι ι ℝ) (g : ι → ℝ) {i : ι} (hi : i ∈ activeSet l u x) :
    approxPrecondInFace l u x Mbar g i = 0 :=
  gradSplitFree_eq_zero_of_mem_activeSet _ hi

/-- Schur complement eliminating the active-set variables (`arXiv:2507.00617`, Section 5):
$S = M_{\mathcal{F}\mathcal{F}} - M_{\mathcal{F}\mathcal{A}}
M_{\mathcal{A}\mathcal{A}}^{-1} M_{\mathcal{A}\mathcal{F}}$. -/
noncomputable def faceSchurComplement {F A : Type*} [Fintype A] [DecidableEq A]
    (M_FF : Matrix F F ℝ) (M_FA : Matrix F A ℝ) (M_AF : Matrix A F ℝ) (M_AA : Matrix A A ℝ) :
    Matrix F F ℝ :=
  M_FF - M_FA * M_AA⁻¹ * M_AF

theorem faceSchurComplement_def {F A : Type*} [Fintype A] [DecidableEq A]
    (M_FF : Matrix F F ℝ) (M_FA : Matrix F A ℝ) (M_AF : Matrix A F ℝ) (M_AA : Matrix A A ℝ) :
    faceSchurComplement M_FF M_FA M_AF M_AA = M_FF - M_FA * M_AA⁻¹ * M_AF := rfl

@[simp, grind =]
theorem faceSchurComplement_apply {F A : Type*} [Fintype A] [DecidableEq A]
    (M_FF : Matrix F F ℝ) (M_FA : Matrix F A ℝ) (M_AF : Matrix A F ℝ) (M_AA : Matrix A A ℝ)
    (i j : F) :
    faceSchurComplement M_FF M_FA M_AF M_AA i j =
      M_FF i j - (M_FA * M_AA⁻¹ * M_AF) i j := rfl

theorem faceSchurComplement_eq_genSchurComplement₂₂ {F A : Type*} [Fintype A] [DecidableEq A]
    (M_FF : Matrix F F ℝ) (M_FA : Matrix F A ℝ) (M_AF : Matrix A F ℝ) (M_AA : Matrix A A ℝ) :
    faceSchurComplement M_FF M_FA M_AF M_AA =
      genSchurComplement₂₂ M_FF M_FA M_AF M_AA⁻¹ := rfl

/-- Dual Schur complement eliminating the free-set variables (`arXiv:2507.00617`, Section 5):
$M_{\mathcal{A}\mathcal{A}} - M_{\mathcal{A}\mathcal{F}}
M_{\mathcal{F}\mathcal{F}}^{-1} M_{\mathcal{F}\mathcal{A}}$. -/
noncomputable def dualFaceSchurComplement {F A : Type*} [Fintype F] [DecidableEq F]
    (M_FF : Matrix F F ℝ) (M_FA : Matrix F A ℝ) (M_AF : Matrix A F ℝ) (M_AA : Matrix A A ℝ) :
    Matrix A A ℝ :=
  M_AA - M_AF * M_FF⁻¹ * M_FA

theorem dualFaceSchurComplement_def {F A : Type*} [Fintype F] [DecidableEq F]
    (M_FF : Matrix F F ℝ) (M_FA : Matrix F A ℝ) (M_AF : Matrix A F ℝ) (M_AA : Matrix A A ℝ) :
    dualFaceSchurComplement M_FF M_FA M_AF M_AA = M_AA - M_AF * M_FF⁻¹ * M_FA := rfl

@[simp, grind =]
theorem dualFaceSchurComplement_apply {F A : Type*} [Fintype F] [DecidableEq F]
    (M_FF : Matrix F F ℝ) (M_FA : Matrix F A ℝ) (M_AF : Matrix A F ℝ) (M_AA : Matrix A A ℝ)
    (i j : A) :
    dualFaceSchurComplement M_FF M_FA M_AF M_AA i j =
      M_AA i j - (M_AF * M_FF⁻¹ * M_FA) i j := rfl

theorem dualFaceSchurComplement_eq_genSchurComplement₁₁ {F A : Type*} [Fintype F] [DecidableEq F]
    (M_FF : Matrix F F ℝ) (M_FA : Matrix F A ℝ) (M_AF : Matrix A F ℝ) (M_AA : Matrix A A ℝ) :
    dualFaceSchurComplement M_FF M_FA M_AF M_AA =
      genSchurComplement₁₁ M_FA M_AF M_AA M_FF⁻¹ := rfl

theorem dualFaceSchurComplement_eq_faceSchurComplement_swap {F A : Type*} [Fintype F]
    [DecidableEq F] (M_FF : Matrix F F ℝ) (M_FA : Matrix F A ℝ) (M_AF : Matrix A F ℝ)
    (M_AA : Matrix A A ℝ) :
    dualFaceSchurComplement M_FF M_FA M_AF M_AA =
      faceSchurComplement M_AA M_AF M_FA M_FF := rfl

/-- Positive definiteness of `faceSchurComplement` when `fromBlocks M_FF M_FA M_AF M_AA` is
positive definite. -/
theorem posDef_faceSchurComplement {F A : Type*} [Fintype A] [DecidableEq A]
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    (faceSchurComplement M_FF M_FA M_AF M_AA).PosDef :=
  hM.schurComplement₂₂_posDef

/-- Positive definiteness of `dualFaceSchurComplement` when `fromBlocks M_FF M_FA M_AF M_AA` is
positive definite. -/
theorem posDef_dualFaceSchurComplement {F A : Type*} [Fintype F] [DecidableEq F]
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ} {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    (dualFaceSchurComplement M_FF M_FA M_AF M_AA).PosDef := by
  have hswap_eq : (fromBlocks M_FF M_FA M_AF M_AA).submatrix (Equiv.sumComm A F)
      (Equiv.sumComm A F) = fromBlocks M_AA M_AF M_FA M_FF := by
    ext (i | i) (j | j) <;> rfl
  have hswap : (fromBlocks M_AA M_AF M_FA M_FF).PosDef :=
    hswap_eq ▸ hM.submatrix (Equiv.sumComm A F).injective
  exact hswap.schurComplement₂₂_posDef

/-- Positive definiteness of the free-space Schur complement of `M` when `M.PosDef` and
`x ∈ boxSet l u`. -/
theorem posDef_faceSchurComplement_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    {l u x : ι → ℝ} (hx : x ∈ boxSet l u) {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (faceSchurComplement (freeFreeBlock l u x M) (freeActiveBlock l u x M)
      (activeFreeBlock l u x M) (activeActiveBlock l u x M)).PosDef :=
  posDef_faceSchurComplement (posDef_fromBlocks_freeActive hx hM)

/-- Positive definiteness of the active-space dual Schur complement of `M` when `M.PosDef` and
`x ∈ boxSet l u`. -/
theorem posDef_dualFaceSchurComplement_blocks {ι : Type*} [Fintype ι] [DecidableEq ι]
    {l u x : ι → ℝ} (hx : x ∈ boxSet l u) {M : Matrix ι ι ℝ} (hM : M.PosDef) :
    (dualFaceSchurComplement (freeFreeBlock l u x M) (freeActiveBlock l u x M)
      (activeFreeBlock l u x M) (activeActiveBlock l u x M)).PosDef :=
  posDef_dualFaceSchurComplement (posDef_fromBlocks_freeActive hx hM)

end ApproxPreconditioningInFace

section SchurAndWoodburyIdentities

private lemma submatrix_inv_of_isUnit {α β R : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] [CommRing R]
    {M : Matrix β β R} (hM : IsUnit M) (e : α ≃ β) :
    (M.submatrix e e)⁻¹ = M⁻¹.submatrix e e := by
  cases hM.nonempty_invertible
  rw [← invOf_eq_nonsing_inv M]
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  simp only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.one_apply]
  change (∑ j_1, (fun k ↦ M (e i) k * ⅟M k (e j)) (e j_1)) = if i = j then 1 else 0
  rw [Equiv.sum_comp e (fun k ↦ M (e i) k * ⅟M k (e j))]
  have hentry := congrFun (congrFun (mul_invOf_self M) (e i)) (e j)
  simpa only [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff] using hentry

private lemma submatrix_mulVec_comp_equiv {α β R : Type*} [Fintype α] [Fintype β]
    [Semiring R] (M : Matrix β β R) (v : β → R) (e : α ≃ β) (i : α) :
    (M.submatrix e e *ᵥ (v ∘ e)) i = (M *ᵥ v) (e i) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, Function.comp_apply]
  exact Equiv.sum_comp e (fun k ↦ M (e i) k * v k)

/-- Block Schur complement reduction (`arXiv:2507.00617`, Section 5): when
`fromBlocks M_FF M_FA M_AF M_AA` is positive definite, the `F`-component of
`(fromBlocks M_FF M_FA M_AF M_AA)⁻¹ *ᵥ Sum.elim gf_F 0` equals
`(faceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ *ᵥ gf_F`. -/
theorem inv_fromBlocks_mulVec_elim_inl {F A : Type*} [Fintype F] [Fintype A]
    [DecidableEq F] [DecidableEq A]
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ}
    {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) (gf_F : F → ℝ) (i : F) :
    ((fromBlocks M_FF M_FA M_AF M_AA)⁻¹ *ᵥ Sum.elim gf_F (0 : A → ℝ)) (Sum.inl i) =
      ((faceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ *ᵥ gf_F) i := by
  have hAA_unit : IsUnit M_AA := hM.toBlocks₂₂.isUnit
  have hS_unit : IsUnit (faceSchurComplement M_FF M_FA M_AF M_AA) :=
    (posDef_faceSchurComplement hM).isUnit
  rw [Matrix.inv_fromBlocks₂₂_eq hAA_unit hS_unit]
  simp [faceSchurComplement, mulVec, dotProduct, Fintype.sum_sum_type]

/-- Vector form of `inv_fromBlocks_mulVec_elim_inl` restricted to `Sum.inl`. -/
theorem inv_fromBlocks_mulVec_elim_comp_inl {F A : Type*} [Fintype F] [Fintype A]
    [DecidableEq F] [DecidableEq A]
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ}
    {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) (gf_F : F → ℝ) :
    ((fromBlocks M_FF M_FA M_AF M_AA)⁻¹ *ᵥ Sum.elim gf_F (0 : A → ℝ)) ∘ Sum.inl =
      (faceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ *ᵥ gf_F :=
  funext (inv_fromBlocks_mulVec_elim_inl hM gf_F)

/-- Original-coordinate Schur complement identity (`arXiv:2507.00617`, Section 5): for `M.PosDef`
and `x ∈ boxSet l u`, `approxPrecondInFace l u x M g` acts on free coordinates as the inverse of
`faceSchurComplement` applied to the free gradient and vanishes on active coordinates. -/
theorem approxPrecondInFace_eq_schurComplement_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {l u x : ι → ℝ} (hx : x ∈ boxSet l u) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (g : ι → ℝ) (i : ι) :
    approxPrecondInFace l u x M g i =
      if hi : i ∈ freeSet l u x then
        ((faceSchurComplement (freeFreeBlock l u x M) (freeActiveBlock l u x M)
          (activeFreeBlock l u x M) (activeActiveBlock l u x M))⁻¹ *ᵥ
          (fun j : FreeIdx l u x ↦ g j.1)) ⟨i, hi⟩
      else 0 := by
  by_cases hi : i ∈ freeSet l u x
  · simp only [approxPrecondInFace_apply, hi.1, hi.2, and_self, ↓reduceIte]
    split_ifs
    let e := freeActiveEquiv hx
    have hcomp : freeGrad l u x g ∘ e =
        Sum.elim (fun j : FreeIdx l u x ↦ g j.1) (0 : ActiveIdx l u x → ℝ) := by
      ext (j | k)
      · simp [e, freeGrad_apply, j.2.1, j.2.2]
      · exact freeGrad_eq_zero_of_mem_activeSet k.2
    have hsub : (M⁻¹ *ᵥ freeGrad l u x g) i =
        ((M.submatrix e e)⁻¹ *ᵥ (freeGrad l u x g ∘ e)) (Sum.inl ⟨i, hi⟩) := by
      rw [submatrix_inv_of_isUnit hM.isUnit e,
        submatrix_mulVec_comp_equiv M⁻¹ (freeGrad l u x g) e (Sum.inl ⟨i, hi⟩)]
      simp [e]
    rw [hsub, hcomp, reorderedMatrix_eq_fromBlocks hx M]
    exact inv_fromBlocks_mulVec_elim_inl (posDef_fromBlocks_freeActive hx hM)
      (fun j : FreeIdx l u x ↦ g j.1) ⟨i, hi⟩
  · have hnot : ¬(l i < x i ∧ x i < u i) := hi
    simp [approxPrecondInFace_apply, hnot, hi]

/-- Reordered block form of `approxPrecondInFace_eq_schurComplement_inv` under
`freeActiveEquiv hx` (`arXiv:2507.00617`, Section 5):
$\text{gradientSplit}_{\text{Free}}(\overline{M}^{-1} g^f) = (S^{-1} g^f_{\mathcal{F}}; 0)$. -/
theorem approxPrecondInFace_comp_freeActiveEquiv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {l u x : ι → ℝ} (hx : x ∈ boxSet l u) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (g : ι → ℝ) :
    approxPrecondInFace l u x M g ∘ freeActiveEquiv hx =
      Sum.elim
        ((faceSchurComplement (freeFreeBlock l u x M) (freeActiveBlock l u x M)
          (activeFreeBlock l u x M) (activeActiveBlock l u x M))⁻¹ *ᵥ
          (fun j : FreeIdx l u x ↦ g j.1))
        (0 : ActiveIdx l u x → ℝ) := by
  ext (j | k)
  · rw [Function.comp_apply, freeActiveEquiv_inl,
      approxPrecondInFace_eq_schurComplement_inv hx hM g j.1]
    simp [j.2]
  · exact approxPrecondInFace_eq_zero_of_mem_activeSet M g k.2

/-- Woodbury additive expansion of the inverse Schur complement (`arXiv:2507.00617`, Section 5):
$(M_{\mathcal{F}\mathcal{F}} - M_{\mathcal{F}\mathcal{A}} M_{\mathcal{A}\mathcal{A}}^{-1}
M_{\mathcal{A}\mathcal{F}})^{-1} = M_{\mathcal{F}\mathcal{F}}^{-1} +
M_{\mathcal{F}\mathcal{F}}^{-1} M_{\mathcal{F}\mathcal{A}} (M_{\mathcal{A}\mathcal{A}} -
M_{\mathcal{A}\mathcal{F}} M_{\mathcal{F}\mathcal{F}}^{-1} M_{\mathcal{F}\mathcal{A}})^{-1}
M_{\mathcal{A}\mathcal{F}} M_{\mathcal{F}\mathcal{F}}^{-1}$. -/
theorem faceSchurComplement_inv_eq_add {F A : Type*} [Fintype F] [Fintype A]
    [DecidableEq F] [DecidableEq A]
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ}
    {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    (faceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ =
      M_FF⁻¹ + M_FF⁻¹ * M_FA * (dualFaceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ *
        M_AF * M_FF⁻¹ := by
  have hFF_unit : IsUnit M_FF := hM.toBlocks₁₁.isUnit
  have hAA_unit : IsUnit M_AA := hM.toBlocks₂₂.isUnit
  have hS_unit : IsUnit (faceSchurComplement M_FF M_FA M_AF M_AA) :=
    (posDef_faceSchurComplement hM).isUnit
  have hD_unit : IsUnit (dualFaceSchurComplement M_FF M_FA M_AF M_AA) :=
    (posDef_dualFaceSchurComplement hM).isUnit
  have h22 := Matrix.inv_fromBlocks₂₂_eq (B := M_FA) (C := M_AF) hAA_unit hS_unit
  have h11 := Matrix.inv_fromBlocks₁₁_eq (B := M_FA) (C := M_AF) hFF_unit hD_unit
  exact congrArg Matrix.toBlocks₁₁ (h22.symm.trans h11)

/-- Right-factored Woodbury identity (`arXiv:2507.00617`, Section 5):
$S^{-1} = (I + M_{\mathcal{F}\mathcal{F}}^{-1} M_{\mathcal{F}\mathcal{A}}
(M_{\mathcal{A}\mathcal{A}} - M_{\mathcal{A}\mathcal{F}} M_{\mathcal{F}\mathcal{F}}^{-1}
M_{\mathcal{F}\mathcal{A}})^{-1} M_{\mathcal{A}\mathcal{F}}) M_{\mathcal{F}\mathcal{F}}^{-1}$.
-/
theorem faceSchurComplement_inv_eq_factor {F A : Type*} [Fintype F] [Fintype A]
    [DecidableEq F] [DecidableEq A]
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ}
    {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    (faceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ =
      (1 + M_FF⁻¹ * M_FA * (dualFaceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ * M_AF) * M_FF⁻¹ := by
  rw [faceSchurComplement_inv_eq_add hM, add_mul, one_mul]

/-- Preconditioned free-space operator identity (`arXiv:2507.00617`, Section 5):
$S^{-1} M_{\mathcal{F}\mathcal{F}} = I + M_{\mathcal{F}\mathcal{F}}^{-1}
M_{\mathcal{F}\mathcal{A}} (M_{\mathcal{A}\mathcal{A}} - M_{\mathcal{A}\mathcal{F}}
M_{\mathcal{F}\mathcal{F}}^{-1} M_{\mathcal{F}\mathcal{A}})^{-1} M_{\mathcal{A}\mathcal{F}}$.
-/
theorem faceSchurComplement_inv_mul_eq {F A : Type*} [Fintype F] [Fintype A]
    [DecidableEq F] [DecidableEq A]
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ}
    {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    (faceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ * M_FF =
      1 + M_FF⁻¹ * M_FA * (dualFaceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ * M_AF := by
  have hFF_unit : IsUnit M_FF := hM.toBlocks₁₁.isUnit
  cases hFF_unit.nonempty_invertible
  rw [faceSchurComplement_inv_eq_factor hM, Matrix.mul_assoc, ← invOf_eq_nonsing_inv,
    invOf_mul_self, Matrix.mul_one]

/-- Vector-applied Woodbury expansion on $g^f_{\mathcal{F}}$ (`arXiv:2507.00617`, Section 5). -/
theorem faceSchurComplement_inv_mulVec_eq_add {F A : Type*} [Fintype F] [Fintype A]
    [DecidableEq F] [DecidableEq A]
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ}
    {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) (gf_F : F → ℝ) :
    (faceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ *ᵥ gf_F =
      (M_FF⁻¹ + M_FF⁻¹ * M_FA * (dualFaceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ *
        M_AF * M_FF⁻¹) *ᵥ gf_F := by
  rw [faceSchurComplement_inv_eq_add hM]

/-- Factored vector-applied Woodbury expansion on $g^f_{\mathcal{F}}$ (`arXiv:2507.00617`,
Section 5). -/
theorem faceSchurComplement_inv_mulVec_eq_factor {F A : Type*} [Fintype F] [Fintype A]
    [DecidableEq F] [DecidableEq A]
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ}
    {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) (gf_F : F → ℝ) :
    (faceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ *ᵥ gf_F =
      ((1 + M_FF⁻¹ * M_FA * (dualFaceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ * M_AF) * M_FF⁻¹) *ᵥ
        gf_F := by
  rw [faceSchurComplement_inv_eq_factor hM]

/-- Exact discrepancy between the preconditioned operator $S^{-1} M_{\mathcal{F}\mathcal{F}}$
and the identity $I$ (`arXiv:2507.00617`, Section 5):
$S^{-1} M_{\mathcal{F}\mathcal{F}} - I = M_{\mathcal{F}\mathcal{F}}^{-1}
M_{\mathcal{F}\mathcal{A}} (M_{\mathcal{A}\mathcal{A}} - M_{\mathcal{A}\mathcal{F}}
M_{\mathcal{F}\mathcal{F}}^{-1} M_{\mathcal{F}\mathcal{A}})^{-1} M_{\mathcal{A}\mathcal{F}}$.
-/
theorem faceSchurComplement_inv_mul_sub_one_eq {F A : Type*} [Fintype F] [Fintype A]
    [DecidableEq F] [DecidableEq A]
    {M_FF : Matrix F F ℝ} {M_FA : Matrix F A ℝ}
    {M_AF : Matrix A F ℝ} {M_AA : Matrix A A ℝ}
    (hM : (fromBlocks M_FF M_FA M_AF M_AA).PosDef) :
    (faceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ * M_FF - 1 =
      M_FF⁻¹ * M_FA * (dualFaceSchurComplement M_FF M_FA M_AF M_AA)⁻¹ * M_AF := by
  rw [faceSchurComplement_inv_mul_eq hM, add_sub_cancel_left]

/-- When the active–free coupling block `activeFreeBlock l u x M` vanishes,
`approxPrecondInFace l u x M g` coincides identically with exact preconditioning in face
`precondInFace l u x M g`. -/
theorem approxPrecondInFace_eq_precondInFace_of_activeFree_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] {l u x : ι → ℝ} (hx : x ∈ boxSet l u) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (hAF : activeFreeBlock l u x M = 0) (g : ι → ℝ) :
    approxPrecondInFace l u x M g = precondInFace l u x M g := by
  ext i
  rw [approxPrecondInFace_eq_schurComplement_inv hx hM g i]
  split_ifs with hi
  · simp only [faceSchurComplement_def, hAF, Matrix.mul_zero, sub_zero]
    rw [precondInFace_apply_of_mem_freeSet M g hi]
  · simp [precondInFace, hi]

end SchurAndWoodburyIdentities

section PreconditioningBridge

private lemma sum_eq_sum_freeIdx_of_eq_zero {ι : Type*} [Fintype ι]
    {l u x : ι → ℝ} {w : ι → ℝ} (hw : ∀ i, i ∉ freeSet l u x → w i = 0) :
    (∑ i : ι, w i) = ∑ i : FreeIdx l u x, w i.1 := by
  classical
  have hne : ∀ i ∈ (Finset.univ : Finset ι), w i ≠ 0 → i ∈ freeSet l u x := by
    intro i _ hwi
    by_contra hi
    exact hwi (hw i hi)
  rw [← Finset.sum_filter_of_ne hne]
  exact Finset.sum_subtype (Finset.univ.filter (fun i ↦ i ∈ freeSet l u x))
    (fun i ↦ by simp) w

/-- Preconditioning in face yields a nonnegative inner product with the gradient
(`arXiv:2507.00617`, Section 4): $g^T \mathrm{precondInFace}(M, g^f) \ge 0$ for positive
definite `Mbar`. -/
theorem dotProduct_precondInFace_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Mbar : Matrix ι ι ℝ} (hM : Mbar.PosDef) (l u x g : ι → ℝ) :
    0 ≤ g ⬝ᵥ precondInFace l u x Mbar (freeGrad l u x g) := by
  let gf_F : FreeIdx l u x → ℝ := fun j ↦ g j.1
  have hgf : (fun j : FreeIdx l u x ↦ freeGrad l u x g j.1) = gf_F := by
    ext j
    simp [gf_F, freeGrad_apply, j.2.1, j.2.2]
  have hdot : g ⬝ᵥ precondInFace l u x Mbar (freeGrad l u x g) =
      gf_F ⬝ᵥ ((freeFreeBlock l u x Mbar)⁻¹ *ᵥ gf_F) := by
    rw [dotProduct, sum_eq_sum_freeIdx_of_eq_zero]
    · rw [dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [precondInFace_apply_of_mem_freeSet Mbar _ i.2, hgf]
    · intro i hi
      simp [precondInFace, hi]
  rw [hdot]
  simpa only [star_trivial] using
    (posDef_freeFreeBlock hM).inv.posSemidef.dotProduct_mulVec_nonneg gf_F

/-- Approximate preconditioning in face yields a nonnegative inner product with the gradient
(`arXiv:2507.00617`, Section 5):
$g^T \mathrm{approxPrecondInFace}(\overline{M}, g) \ge 0$ for positive definite `Mbar`. -/
theorem dotProduct_approxPrecondInFace_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Mbar : Matrix ι ι ℝ} (hM : Mbar.PosDef) (l u x g : ι → ℝ) :
    0 ≤ g ⬝ᵥ approxPrecondInFace l u x Mbar g := by
  have hdot : g ⬝ᵥ approxPrecondInFace l u x Mbar g =
      freeGrad l u x g ⬝ᵥ (Mbar⁻¹ *ᵥ freeGrad l u x g) := by
    simp only [approxPrecondInFace_def, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hf : l i < x i ∧ x i < u i
    · simp [gradSplitFree_apply, freeGrad_apply, hf]
    · simp [gradSplitFree_apply, freeGrad_apply, hf]
  rw [hdot]
  simpa only [star_trivial] using hM.inv.posSemidef.dotProduct_mulVec_nonneg (freeGrad l u x g)

/-- On free coordinates `i ∈ freeSet l u x`,
`Mbar *ᵥ precondInFace l u x Mbar (freeGrad l u x g)` recovers the free gradient
`freeGrad l u x g i` (`arXiv:2507.00617`, Section 4). -/
theorem mulVec_precondInFace_eq_freeGrad {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Mbar : Matrix ι ι ℝ} (hM : Mbar.PosDef) {l u x : ι → ℝ} (g : ι → ℝ) {i : ι}
    (hi : i ∈ freeSet l u x) :
    (Mbar *ᵥ precondInFace l u x Mbar (freeGrad l u x g)) i = freeGrad l u x g i := by
  let gf_F : FreeIdx l u x → ℝ := fun j ↦ freeGrad l u x g j.1
  have hmul : (Mbar *ᵥ precondInFace l u x Mbar (freeGrad l u x g)) i =
      (freeFreeBlock l u x Mbar *ᵥ ((freeFreeBlock l u x Mbar)⁻¹ *ᵥ gf_F)) ⟨i, hi⟩ := by
    rw [mulVec, dotProduct, sum_eq_sum_freeIdx_of_eq_zero]
    · rw [mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [precondInFace_apply_of_mem_freeSet Mbar _ j.2, freeFreeBlock_apply]
    · intro j hj
      simp [precondInFace, hj]
  have hdet : IsUnit (freeFreeBlock l u x Mbar).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_freeFreeBlock hM).isUnit
  rw [hmul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- When `x₀` and a box-QP minimizer `xStar` share the same active set and agree on all active
coordinates, exact preconditioning in face at `x₀` applied to
`freeGrad l u x₀ (qpGrad A b x₀)` yields the exact Newton step `x₀ - xStar`
(`arXiv:2507.00617`, Section 4). -/
theorem precondInFace_eq_sub_of_same_activeSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) {b l u x₀ xStar : ι → ℝ}
    (hx₀ : x₀ ∈ boxSet l u) (hxStar : xStar ∈ boxSet l u)
    (hmin : IsMinOn (qpCost A b) (boxSet l u) xStar)
    (hact : activeSet l u x₀ = activeSet l u xStar)
    (hval : ∀ i ∈ activeSet l u x₀, x₀ i = xStar i) :
    precondInFace l u x₀ A (freeGrad l u x₀ (qpGrad A b x₀)) = x₀ - xStar := by
  have hvar := (isMinOn_qpCost_iff_variational hA.posSemidef b hxStar).mp hmin
  have hgradStar : ∀ i ∈ freeSet l u xStar, qpGrad A b xStar i = 0 := by
    intro i hi
    have hdot : ∀ c : ℝ, qpGrad A b xStar ⬝ᵥ (Function.update xStar i c - xStar) =
        qpGrad A b xStar i * (c - xStar i) := fun c ↦ by
      rw [dotProduct, Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [hji]
      · intro hi_univ
        exact (hi_univ (Finset.mem_univ i)).elim
    have hupd : ∀ c : ℝ, l i ≤ c → c ≤ u i → Function.update xStar i c ∈ boxSet l u :=
      fun c hc1 hc2 ↦ mem_boxSet_iff.mpr fun j ↦ by
        rcases eq_or_ne j i with hji | hji
        · subst hji
          simp [hc1, hc2]
        · simp [hji, (mem_boxSet_iff.mp hxStar j).1, (mem_boxSet_iff.mp hxStar j).2]
    have hle_i : l i ≤ u i := (hi.1.trans hi.2).le
    have hl_var := hdot (l i) ▸
      hvar (Function.update xStar i (l i)) (hupd (l i) le_rfl hle_i)
    have hu_var := hdot (u i) ▸
      hvar (Function.update xStar i (u i)) (hupd (u i) hle_i le_rfl)
    have h1 : qpGrad A b xStar i ≤ 0 := by nlinarith [hi.1]
    have h2 : 0 ≤ qpGrad A b xStar i := by nlinarith [hi.2]
    exact le_antisymm h1 h2
  have hcompl₀ : (freeSet l u x₀)ᶜ = activeSet l u x₀ :=
    activeSet_freeSet_compl (mem_boxSet_iff.mp hx₀)
  have hcomplStar : (freeSet l u xStar)ᶜ = activeSet l u xStar :=
    activeSet_freeSet_compl (mem_boxSet_iff.mp hxStar)
  have hfree : freeSet l u x₀ = freeSet l u xStar :=
    compl_injective (by rw [hcompl₀, hcomplStar, hact])
  have hmul_free : ∀ i ∈ freeSet l u x₀,
      (A *ᵥ (x₀ - xStar)) i = freeGrad l u x₀ (qpGrad A b x₀) i := by
    intro i hi
    have hiStar : i ∈ freeSet l u xStar := hfree ▸ hi
    have hsub : (A *ᵥ (x₀ - xStar)) i = qpGrad A b x₀ i - qpGrad A b xStar i := by
      rw [Matrix.mulVec_sub]
      simp [qpGrad_apply]
    rw [hsub, hgradStar i hiStar, sub_zero]
    simp [freeGrad_apply, hi.1, hi.2]
  let d_F : FreeIdx l u x₀ → ℝ := fun j ↦ (x₀ - xStar) j.1
  let gf_F : FreeIdx l u x₀ → ℝ := fun j ↦ freeGrad l u x₀ (qpGrad A b x₀) j.1
  have hblock : freeFreeBlock l u x₀ A *ᵥ d_F = gf_F := by
    ext i
    have hsum : (freeFreeBlock l u x₀ A *ᵥ d_F) i = (A *ᵥ (x₀ - xStar)) i.1 := by
      rw [mulVec, dotProduct]
      symm
      rw [mulVec, dotProduct, sum_eq_sum_freeIdx_of_eq_zero]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [freeFreeBlock_apply]
      · intro j hj
        have hj_act : j ∈ activeSet l u x₀ := by
          rw [← hcompl₀]
          exact hj
        have hj_eq : (x₀ - xStar) j = 0 := sub_eq_zero.mpr (hval j hj_act)
        simp [hj_eq]
    rw [hsum]
    exact hmul_free i.1 i.2
  have hinv : d_F = (freeFreeBlock l u x₀ A)⁻¹ *ᵥ gf_F := by
    have hdet : IsUnit (freeFreeBlock l u x₀ A).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp (posDef_freeFreeBlock hA).isUnit
    rw [← hblock, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  ext i
  by_cases hi : i ∈ freeSet l u x₀
  · rw [precondInFace_apply_of_mem_freeSet A _ hi]
    exact (congr_fun hinv ⟨i, hi⟩).symm
  · have hi_act : i ∈ activeSet l u x₀ := by
      rw [← hcompl₀]
      exact hi
    rw [precondInFace_eq_zero_of_mem_activeSet A _ hi_act]
    exact (sub_eq_zero.mpr (hval i hi_act)).symm

end PreconditioningBridge

section ApproxPrecondMatrix

/-- Free-index projection block matrix (`arXiv:2507.00617`, Section 5):
$P_{\mathcal{F}} = \begin{pmatrix} I_{\mathcal{F}\mathcal{F}} & 0 \\ 0 & 0 \end{pmatrix}$. -/
def freeProjBlock {F A : Type*} [DecidableEq F] : Matrix (F ⊕ A) (F ⊕ A) ℝ :=
  fromBlocks 1 0 0 0

@[simp, grind =]
theorem freeProjBlock_apply_inl_inl {F A : Type*} [DecidableEq F] (i j : F) :
    (freeProjBlock : Matrix (F ⊕ A) (F ⊕ A) ℝ) (Sum.inl i) (Sum.inl j) =
      if i = j then 1 else 0 := by
  rw [freeProjBlock, fromBlocks_apply₁₁, Matrix.one_apply]

@[simp, grind =]
theorem freeProjBlock_apply_inl_inr {F A : Type*} [DecidableEq F] (i : F) (j : A) :
    (freeProjBlock : Matrix (F ⊕ A) (F ⊕ A) ℝ) (Sum.inl i) (Sum.inr j) = 0 := rfl

@[simp, grind =]
theorem freeProjBlock_apply_inr_inl {F A : Type*} [DecidableEq F] (i : A) (j : F) :
    (freeProjBlock : Matrix (F ⊕ A) (F ⊕ A) ℝ) (Sum.inr i) (Sum.inl j) = 0 := rfl

@[simp, grind =]
theorem freeProjBlock_apply_inr_inr {F A : Type*} [DecidableEq F] (i j : A) :
    (freeProjBlock : Matrix (F ⊕ A) (F ⊕ A) ℝ) (Sum.inr i) (Sum.inr j) = 0 := rfl

@[simp]
theorem freeProjBlock_mul_freeProjBlock {F A : Type*} [Fintype F] [Fintype A]
    [DecidableEq F] :
    (freeProjBlock : Matrix (F ⊕ A) (F ⊕ A) ℝ) * freeProjBlock = freeProjBlock := by
  rw [freeProjBlock, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_zero, Matrix.zero_mul, add_zero]

/-- Applying `freeProjBlock` to a partitioned vector zeros out its active components. -/
theorem freeProjBlock_mulVec {F A : Type*} [Fintype F] [Fintype A] [DecidableEq F]
    (v : F ⊕ A → ℝ) :
    freeProjBlock *ᵥ v = Sum.elim (v ∘ Sum.inl) (0 : A → ℝ) := by
  rw [freeProjBlock, fromBlocks_mulVec]
  simp only [Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]

/-- Applying `freeProjBlock` to `Sum.elim v_F v_A` yields `Sum.elim v_F 0`. -/
theorem freeProjBlock_mulVec_elim {F A : Type*} [Fintype F] [Fintype A] [DecidableEq F]
    (v_F : F → ℝ) (v_A : A → ℝ) :
    freeProjBlock *ᵥ Sum.elim v_F v_A = Sum.elim v_F (0 : A → ℝ) := by
  rw [freeProjBlock_mulVec]
  rfl

/-- Two-sided projection of a `2 × 2` block matrix by `freeProjBlock` extracts the top-left
free–free block. -/
theorem freeProjBlock_mul_fromBlocks_mul_freeProjBlock {F A : Type*} [Fintype F] [Fintype A]
    [DecidableEq F] (B₁₁ : Matrix F F ℝ) (B₁₂ : Matrix F A ℝ) (B₂₁ : Matrix A F ℝ)
    (B₂₂ : Matrix A A ℝ) :
    freeProjBlock * fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ * freeProjBlock =
      fromBlocks B₁₁ 0 0 0 := by
  have hL : (freeProjBlock : Matrix (F ⊕ A) (F ⊕ A) ℝ) * fromBlocks B₁₁ B₁₂ B₂₁ B₂₂ =
      fromBlocks B₁₁ B₁₂ 0 0 := by
    rw [freeProjBlock, fromBlocks_multiply]
    simp only [Matrix.one_mul, Matrix.zero_mul, add_zero]
  rw [hL, freeProjBlock, fromBlocks_multiply]
  simp only [Matrix.mul_one, Matrix.mul_zero, add_zero]

section BlockForm

variable {F A : Type*} [Fintype F] [Fintype A] [DecidableEq F] [DecidableEq A]

/-- Block matrix representation of the approximate preconditioner in face
(`arXiv:2507.00617`, Section 5, Theorem 5.1):
$\begin{pmatrix} S^{-1} & 0 \\ 0 & 0 \end{pmatrix}$ where
$S = A_{\mathcal{F}\mathcal{F}} - A_{\mathcal{F}\mathcal{A}} A_{\mathcal{A}\mathcal{A}}^{-1}
A_{\mathcal{A}\mathcal{F}}$ is `faceSchurComplement`. -/
noncomputable def approxPrecondBlockMat
    (A_FF : Matrix F F ℝ) (A_FA : Matrix F A ℝ) (A_AF : Matrix A F ℝ) (A_AA : Matrix A A ℝ) :
    Matrix (F ⊕ A) (F ⊕ A) ℝ :=
  fromBlocks (faceSchurComplement A_FF A_FA A_AF A_AA)⁻¹ 0 0 0

@[simp, grind =]
theorem approxPrecondBlockMat_apply_inl_inl
    (A_FF : Matrix F F ℝ) (A_FA : Matrix F A ℝ) (A_AF : Matrix A F ℝ) (A_AA : Matrix A A ℝ)
    (i j : F) :
    approxPrecondBlockMat A_FF A_FA A_AF A_AA (Sum.inl i) (Sum.inl j) =
      (faceSchurComplement A_FF A_FA A_AF A_AA)⁻¹ i j := rfl

@[simp, grind =]
theorem approxPrecondBlockMat_apply_inl_inr
    (A_FF : Matrix F F ℝ) (A_FA : Matrix F A ℝ) (A_AF : Matrix A F ℝ) (A_AA : Matrix A A ℝ)
    (i : F) (j : A) :
    approxPrecondBlockMat A_FF A_FA A_AF A_AA (Sum.inl i) (Sum.inr j) = 0 := rfl

@[simp, grind =]
theorem approxPrecondBlockMat_apply_inr_inl
    (A_FF : Matrix F F ℝ) (A_FA : Matrix F A ℝ) (A_AF : Matrix A F ℝ) (A_AA : Matrix A A ℝ)
    (i : A) (j : F) :
    approxPrecondBlockMat A_FF A_FA A_AF A_AA (Sum.inr i) (Sum.inl j) = 0 := rfl

@[simp, grind =]
theorem approxPrecondBlockMat_apply_inr_inr
    (A_FF : Matrix F F ℝ) (A_FA : Matrix F A ℝ) (A_AF : Matrix A F ℝ) (A_AA : Matrix A A ℝ)
    (i j : A) :
    approxPrecondBlockMat A_FF A_FA A_AF A_AA (Sum.inr i) (Sum.inr j) = 0 := rfl

theorem approxPrecondBlockMat_eq_precondInFaceBlock
    (A_FF : Matrix F F ℝ) (A_FA : Matrix F A ℝ) (A_AF : Matrix A F ℝ) (A_AA : Matrix A A ℝ) :
    approxPrecondBlockMat A_FF A_FA A_AF A_AA =
      precondInFaceBlock (faceSchurComplement A_FF A_FA A_AF A_AA) := rfl

theorem approxPrecondBlockMat_mulVec
    (A_FF : Matrix F F ℝ) (A_FA : Matrix F A ℝ) (A_AF : Matrix A F ℝ) (A_AA : Matrix A A ℝ)
    (v : F ⊕ A → ℝ) :
    approxPrecondBlockMat A_FF A_FA A_AF A_AA *ᵥ v =
      Sum.elim ((faceSchurComplement A_FF A_FA A_AF A_AA)⁻¹ *ᵥ (v ∘ Sum.inl))
        (0 : A → ℝ) := by
  rw [approxPrecondBlockMat, fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero]

theorem approxPrecondBlockMat_mulVec_elim
    (A_FF : Matrix F F ℝ) (A_FA : Matrix F A ℝ) (A_AF : Matrix A F ℝ) (A_AA : Matrix A A ℝ)
    (gf_F : F → ℝ) (gf_A : A → ℝ) :
    approxPrecondBlockMat A_FF A_FA A_AF A_AA *ᵥ Sum.elim gf_F gf_A =
      Sum.elim ((faceSchurComplement A_FF A_FA A_AF A_AA)⁻¹ *ᵥ gf_F) (0 : A → ℝ) := by
  rw [approxPrecondBlockMat_mulVec]
  rfl

/-- Block preconditioned operator identity (`arXiv:2507.00617`, Section 5, Theorem 5.1, Eq. 5):
$M_{\mathrm{blk}}^{-1} A_{\mathrm{blk}} =
\begin{pmatrix} S^{-1} A_{\mathcal{F}\mathcal{F}} & S^{-1} A_{\mathcal{F}\mathcal{A}} \\
0 & 0 \end{pmatrix}$. -/
theorem approxPrecondBlockMat_mul_fromBlocks
    (A_FF : Matrix F F ℝ) (A_FA : Matrix F A ℝ) (A_AF : Matrix A F ℝ) (A_AA : Matrix A A ℝ) :
    approxPrecondBlockMat A_FF A_FA A_AF A_AA * fromBlocks A_FF A_FA A_AF A_AA =
      fromBlocks ((faceSchurComplement A_FF A_FA A_AF A_AA)⁻¹ * A_FF)
        ((faceSchurComplement A_FF A_FA A_AF A_AA)⁻¹ * A_FA) 0 0 := by
  rw [approxPrecondBlockMat, fromBlocks_multiply]
  simp only [Matrix.zero_mul, add_zero]

/-- Block projection characterization (`arXiv:2507.00617`, Section 5): when
`fromBlocks A_FF A_FA A_AF A_AA` is positive definite,
$M_{\mathrm{blk}}^{-1} = P_{\mathcal{F}} A_{\mathrm{blk}}^{-1} P_{\mathcal{F}}$. -/
theorem approxPrecondBlockMat_eq_proj_mul_inv_mul_proj
    {A_FF : Matrix F F ℝ} {A_FA : Matrix F A ℝ} {A_AF : Matrix A F ℝ} {A_AA : Matrix A A ℝ}
    (hA : (fromBlocks A_FF A_FA A_AF A_AA).PosDef) :
    approxPrecondBlockMat A_FF A_FA A_AF A_AA =
      freeProjBlock * (fromBlocks A_FF A_FA A_AF A_AA)⁻¹ * freeProjBlock := by
  have hAA_unit : IsUnit A_AA := hA.toBlocks₂₂.isUnit
  have hS_unit : IsUnit (faceSchurComplement A_FF A_FA A_AF A_AA) :=
    (posDef_faceSchurComplement hA).isUnit
  rw [Matrix.inv_fromBlocks₂₂_eq hAA_unit hS_unit, approxPrecondBlockMat, faceSchurComplement]
  exact (freeProjBlock_mul_fromBlocks_mul_freeProjBlock _ _ _ _).symm

/-- Unbundled-block form of `approxPrecondBlockMat_mul_fromBlocks` for an arbitrary
`A_blk : Matrix (F ⊕ A) (F ⊕ A) ℝ` (`arXiv:2507.00617`, Section 5, Theorem 5.1, Eq. 5). -/
theorem approxPrecondBlockMat_toBlocks_mul (A_blk : Matrix (F ⊕ A) (F ⊕ A) ℝ) :
    approxPrecondBlockMat A_blk.toBlocks₁₁ A_blk.toBlocks₁₂ A_blk.toBlocks₂₁ A_blk.toBlocks₂₂ *
        A_blk =
      fromBlocks
        ((faceSchurComplement A_blk.toBlocks₁₁ A_blk.toBlocks₁₂ A_blk.toBlocks₂₁
          A_blk.toBlocks₂₂)⁻¹ * A_blk.toBlocks₁₁)
        ((faceSchurComplement A_blk.toBlocks₁₁ A_blk.toBlocks₁₂ A_blk.toBlocks₂₁
          A_blk.toBlocks₂₂)⁻¹ * A_blk.toBlocks₁₂)
        0 0 := by
  have h := approxPrecondBlockMat_mul_fromBlocks A_blk.toBlocks₁₁ A_blk.toBlocks₁₂
    A_blk.toBlocks₂₁ A_blk.toBlocks₂₂
  rwa [fromBlocks_toBlocks] at h

/-- Unbundled-block form of `approxPrecondBlockMat_eq_proj_mul_inv_mul_proj` for a positive
definite matrix `A_blk : Matrix (F ⊕ A) (F ⊕ A) ℝ` (`arXiv:2507.00617`, Section 5). -/
theorem approxPrecondBlockMat_toBlocks_eq_proj_mul_inv_mul_proj
    {A_blk : Matrix (F ⊕ A) (F ⊕ A) ℝ} (hA : A_blk.PosDef) :
    approxPrecondBlockMat A_blk.toBlocks₁₁ A_blk.toBlocks₁₂ A_blk.toBlocks₂₁ A_blk.toBlocks₂₂ =
      freeProjBlock * A_blk⁻¹ * freeProjBlock := by
  have hpos : (fromBlocks A_blk.toBlocks₁₁ A_blk.toBlocks₁₂ A_blk.toBlocks₂₁
      A_blk.toBlocks₂₂).PosDef := by
    rwa [fromBlocks_toBlocks]
  have h := approxPrecondBlockMat_eq_proj_mul_inv_mul_proj hpos
  rwa [fromBlocks_toBlocks] at h

end BlockForm

section OriginalCoords

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Original-coordinate matrix representation of the approximate preconditioner in face
(`arXiv:2507.00617`, Section 5, Theorem 5.1):
reindexing of `approxPrecondBlockMat` along `freeActiveEquiv hx`. -/
noncomputable def approxPrecondMatrix
    {l u x : ι → ℝ} (hx : x ∈ boxSet l u) (M : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.reindex (freeActiveEquiv hx) (freeActiveEquiv hx)
    (approxPrecondBlockMat (freeFreeBlock l u x M) (freeActiveBlock l u x M)
      (activeFreeBlock l u x M) (activeActiveBlock l u x M))

@[simp]
theorem approxPrecondMatrix_submatrix_freeActiveEquiv
    {l u x : ι → ℝ} (hx : x ∈ boxSet l u) (M : Matrix ι ι ℝ) :
    (approxPrecondMatrix hx M).submatrix (freeActiveEquiv hx) (freeActiveEquiv hx) =
      approxPrecondBlockMat (freeFreeBlock l u x M) (freeActiveBlock l u x M)
        (activeFreeBlock l u x M) (activeActiveBlock l u x M) := by
  rw [approxPrecondMatrix, Matrix.reindex_apply, Matrix.submatrix_submatrix,
    Equiv.symm_comp_self, Matrix.submatrix_id_id]

theorem reindex_symm_approxPrecondMatrix
    {l u x : ι → ℝ} (hx : x ∈ boxSet l u) (M : Matrix ι ι ℝ) :
    Matrix.reindex (freeActiveEquiv hx).symm (freeActiveEquiv hx).symm
        (approxPrecondMatrix hx M) =
      approxPrecondBlockMat (freeFreeBlock l u x M) (freeActiveBlock l u x M)
        (activeFreeBlock l u x M) (activeActiveBlock l u x M) := by
  rw [Matrix.reindex_apply, Equiv.symm_symm, approxPrecondMatrix_submatrix_freeActiveEquiv]

theorem approxPrecondMatrix_apply_of_mem_freeSet
    {l u x : ι → ℝ} (hx : x ∈ boxSet l u) (M : Matrix ι ι ℝ) {i j : ι}
    (hi : i ∈ freeSet l u x) (hj : j ∈ freeSet l u x) :
    approxPrecondMatrix hx M i j =
      (faceSchurComplement (freeFreeBlock l u x M) (freeActiveBlock l u x M)
        (activeFreeBlock l u x M) (activeActiveBlock l u x M))⁻¹ ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [approxPrecondMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    freeActiveEquiv_symm_of_mem_freeSet hx hi,
    freeActiveEquiv_symm_of_mem_freeSet hx hj,
    approxPrecondBlockMat_apply_inl_inl]

theorem approxPrecondMatrix_apply_eq_zero_of_mem_activeSet_left
    {l u x : ι → ℝ} (hx : x ∈ boxSet l u) (M : Matrix ι ι ℝ) {i : ι}
    (hi : i ∈ activeSet l u x) (j : ι) :
    approxPrecondMatrix hx M i j = 0 := by
  rw [approxPrecondMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    freeActiveEquiv_symm_of_mem_activeSet hx hi]
  rcases (freeActiveEquiv hx).symm j with _ | _ <;> rfl

theorem approxPrecondMatrix_apply_eq_zero_of_mem_activeSet_right
    {l u x : ι → ℝ} (hx : x ∈ boxSet l u) (M : Matrix ι ι ℝ) (i : ι)
    {j : ι} (hj : j ∈ activeSet l u x) :
    approxPrecondMatrix hx M i j = 0 := by
  rw [approxPrecondMatrix, Matrix.reindex_apply, Matrix.submatrix_apply,
    freeActiveEquiv_symm_of_mem_activeSet hx hj]
  rcases (freeActiveEquiv hx).symm i with _ | _ <;> rfl

/-- Original-coordinate projection identity (`arXiv:2507.00617`, Section 5):
for `A.PosDef` and `x ∈ boxSet l u`, `approxPrecondMatrix hx A` equals
$P_{\mathcal{F},\mathrm{orig}} A^{-1} P_{\mathcal{F},\mathrm{orig}}$, where
$P_{\mathcal{F},\mathrm{orig}} = \mathrm{reindex}\; e\; e\; \mathrm{freeProjBlock}$. -/
theorem approxPrecondMatrix_eq_proj_mul_inv_mul_proj
    {l u x : ι → ℝ} (hx : x ∈ boxSet l u) {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    approxPrecondMatrix hx A =
      Matrix.reindex (freeActiveEquiv hx) (freeActiveEquiv hx) freeProjBlock *
        A⁻¹ *
        Matrix.reindex (freeActiveEquiv hx) (freeActiveEquiv hx) freeProjBlock := by
  have hA_inv : A⁻¹ =
      (fromBlocks (freeFreeBlock l u x A) (freeActiveBlock l u x A)
        (activeFreeBlock l u x A) (activeActiveBlock l u x A))⁻¹.submatrix
        (freeActiveEquiv hx).symm (freeActiveEquiv hx).symm := by
    rw [← reorderedMatrix_eq_fromBlocks hx A, submatrix_inv_of_isUnit hA.isUnit
      (freeActiveEquiv hx), Matrix.submatrix_submatrix, Equiv.self_comp_symm,
      Matrix.submatrix_id_id]
  rw [approxPrecondMatrix,
    approxPrecondBlockMat_eq_proj_mul_inv_mul_proj (posDef_fromBlocks_freeActive hx hA)]
  symm
  calc Matrix.reindex (freeActiveEquiv hx) (freeActiveEquiv hx) freeProjBlock *
          A⁻¹ *
          Matrix.reindex (freeActiveEquiv hx) (freeActiveEquiv hx) freeProjBlock
      = freeProjBlock.submatrix (freeActiveEquiv hx).symm (freeActiveEquiv hx).symm *
          (fromBlocks (freeFreeBlock l u x A) (freeActiveBlock l u x A)
            (activeFreeBlock l u x A) (activeActiveBlock l u x A))⁻¹.submatrix
            (freeActiveEquiv hx).symm (freeActiveEquiv hx).symm *
          freeProjBlock.submatrix (freeActiveEquiv hx).symm (freeActiveEquiv hx).symm := by
          rw [Matrix.reindex_apply, hA_inv]
    _ = (freeProjBlock *
          (fromBlocks (freeFreeBlock l u x A) (freeActiveBlock l u x A)
            (activeFreeBlock l u x A) (activeActiveBlock l u x A))⁻¹).submatrix
            (freeActiveEquiv hx).symm (freeActiveEquiv hx).symm *
          freeProjBlock.submatrix (freeActiveEquiv hx).symm (freeActiveEquiv hx).symm := by
          rw [Matrix.submatrix_mul_equiv]
    _ = (freeProjBlock *
          (fromBlocks (freeFreeBlock l u x A) (freeActiveBlock l u x A)
            (activeFreeBlock l u x A) (activeActiveBlock l u x A))⁻¹ *
          freeProjBlock).submatrix (freeActiveEquiv hx).symm (freeActiveEquiv hx).symm :=
          Matrix.submatrix_mul_equiv _ _ _ _ _
    _ = Matrix.reindex (freeActiveEquiv hx) (freeActiveEquiv hx)
          (freeProjBlock *
            (fromBlocks (freeFreeBlock l u x A) (freeActiveBlock l u x A)
              (activeFreeBlock l u x A) (activeActiveBlock l u x A))⁻¹ *
            freeProjBlock) := rfl

/-- Original-coordinate preconditioned operator identity (`arXiv:2507.00617`, Section 5,
Theorem 5.1, Eq. 5): $M^{-1} A$ equals the `freeActiveEquiv hx` reindexing of
$\begin{pmatrix} S^{-1} A_{\mathcal{F}\mathcal{F}} & S^{-1} A_{\mathcal{F}\mathcal{A}} \\
0 & 0 \end{pmatrix}$. -/
theorem approxPrecondMatrix_mul_eq_reindex
    {l u x : ι → ℝ} (hx : x ∈ boxSet l u) (A : Matrix ι ι ℝ) :
    approxPrecondMatrix hx A * A =
      Matrix.reindex (freeActiveEquiv hx) (freeActiveEquiv hx)
        (fromBlocks
          ((faceSchurComplement (freeFreeBlock l u x A) (freeActiveBlock l u x A)
            (activeFreeBlock l u x A) (activeActiveBlock l u x A))⁻¹ *
            freeFreeBlock l u x A)
          ((faceSchurComplement (freeFreeBlock l u x A) (freeActiveBlock l u x A)
            (activeFreeBlock l u x A) (activeActiveBlock l u x A))⁻¹ *
            freeActiveBlock l u x A)
          0 0) := by
  calc approxPrecondMatrix hx A * A
      = (approxPrecondBlockMat (freeFreeBlock l u x A) (freeActiveBlock l u x A)
          (activeFreeBlock l u x A) (activeActiveBlock l u x A)).submatrix
          (freeActiveEquiv hx).symm (freeActiveEquiv hx).symm *
          (fromBlocks (freeFreeBlock l u x A) (freeActiveBlock l u x A)
            (activeFreeBlock l u x A) (activeActiveBlock l u x A)).submatrix
            (freeActiveEquiv hx).symm (freeActiveEquiv hx).symm := by
          rw [approxPrecondMatrix, Matrix.reindex_apply,
            fromBlocks_submatrix_freeActiveEquiv_symm hx A]
    _ = (approxPrecondBlockMat (freeFreeBlock l u x A) (freeActiveBlock l u x A)
          (activeFreeBlock l u x A) (activeActiveBlock l u x A) *
          fromBlocks (freeFreeBlock l u x A) (freeActiveBlock l u x A)
            (activeFreeBlock l u x A) (activeActiveBlock l u x A)).submatrix
          (freeActiveEquiv hx).symm (freeActiveEquiv hx).symm :=
          Matrix.submatrix_mul_equiv _ _ _ _ _
    _ = _ := by
          rw [approxPrecondBlockMat_mul_fromBlocks, Matrix.reindex_apply]

/-- Block-reordered form of `approxPrecondMatrix_mul_eq_reindex` (`arXiv:2507.00617`, Section 5,
Theorem 5.1, Eq. 5): reindexing `approxPrecondMatrix hx A * A` by `(freeActiveEquiv hx).symm`
yields
$\begin{pmatrix} S^{-1} A_{\mathcal{F}\mathcal{F}} & S^{-1} A_{\mathcal{F}\mathcal{A}} \\
0 & 0 \end{pmatrix}$. -/
theorem reindex_symm_approxPrecondMatrix_mul
    {l u x : ι → ℝ} (hx : x ∈ boxSet l u) (A : Matrix ι ι ℝ) :
    Matrix.reindex (freeActiveEquiv hx).symm (freeActiveEquiv hx).symm
        (approxPrecondMatrix hx A * A) =
      fromBlocks
        ((faceSchurComplement (freeFreeBlock l u x A) (freeActiveBlock l u x A)
          (activeFreeBlock l u x A) (activeActiveBlock l u x A))⁻¹ *
          freeFreeBlock l u x A)
        ((faceSchurComplement (freeFreeBlock l u x A) (freeActiveBlock l u x A)
          (activeFreeBlock l u x A) (activeActiveBlock l u x A))⁻¹ *
          freeActiveBlock l u x A)
        0 0 := by
  rw [approxPrecondMatrix_mul_eq_reindex, Matrix.reindex_apply, Matrix.reindex_apply,
    Equiv.symm_symm, Matrix.submatrix_submatrix, Equiv.symm_comp_self, Matrix.submatrix_id_id]

/-- Submatrix form of `reindex_symm_approxPrecondMatrix_mul` along `freeActiveEquiv hx`
(`arXiv:2507.00617`, Section 5, Theorem 5.1, Eq. 5). -/
theorem approxPrecondMatrix_mul_submatrix_freeActiveEquiv
    {l u x : ι → ℝ} (hx : x ∈ boxSet l u) (A : Matrix ι ι ℝ) :
    (approxPrecondMatrix hx A * A).submatrix (freeActiveEquiv hx) (freeActiveEquiv hx) =
      fromBlocks
        ((faceSchurComplement (freeFreeBlock l u x A) (freeActiveBlock l u x A)
          (activeFreeBlock l u x A) (activeActiveBlock l u x A))⁻¹ *
          freeFreeBlock l u x A)
        ((faceSchurComplement (freeFreeBlock l u x A) (freeActiveBlock l u x A)
          (activeFreeBlock l u x A) (activeActiveBlock l u x A))⁻¹ *
          freeActiveBlock l u x A)
        0 0 := by
  have h := reindex_symm_approxPrecondMatrix_mul hx A
  rw [Matrix.reindex_apply, Equiv.symm_symm] at h
  exact h

/-- Vector-action agreement (`arXiv:2507.00617`, Section 5, Theorem 5.1):
for `A.PosDef` and `x ∈ boxSet l u`, `approxPrecondMatrix hx A *ᵥ g` coincides identically with
`approxPrecondInFace l u x A g`. -/
theorem approxPrecondMatrix_mulVec_eq
    {l u x : ι → ℝ} (hx : x ∈ boxSet l u) {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (g : ι → ℝ) :
    approxPrecondMatrix hx A *ᵥ g = approxPrecondInFace l u x A g := by
  have hcomp : (approxPrecondMatrix hx A *ᵥ g) ∘ freeActiveEquiv hx =
      approxPrecondInFace l u x A g ∘ freeActiveEquiv hx := by
    rw [approxPrecondInFace_comp_freeActiveEquiv hx hA g, approxPrecondMatrix,
      Matrix.reindex_apply, Matrix.submatrix_mulVec_equiv]
    have hcancel : ∀ v : FreeIdx l u x ⊕ ActiveIdx l u x → ℝ,
        (v ∘ (freeActiveEquiv hx).symm) ∘ freeActiveEquiv hx = v := by
      intro v
      ext k
      exact congrArg v ((freeActiveEquiv hx).symm_apply_apply k)
    rw [hcancel, Equiv.symm_symm, approxPrecondBlockMat_mulVec]
    rfl
  ext i
  have hi := congr_fun hcomp ((freeActiveEquiv hx).symm i)
  dsimp only [Function.comp_apply] at hi
  rw [Equiv.apply_symm_apply] at hi
  exact hi

/-- Applying `approxPrecondMatrix hx A` to the free gradient `freeGrad l u x g` also equals
`approxPrecondInFace l u x A g`. -/
theorem approxPrecondMatrix_mulVec_freeGrad_eq
    {l u x : ι → ℝ} (hx : x ∈ boxSet l u) {A : Matrix ι ι ℝ} (hA : A.PosDef)
    (g : ι → ℝ) :
    approxPrecondMatrix hx A *ᵥ freeGrad l u x g = approxPrecondInFace l u x A g := by
  rw [approxPrecondMatrix_mulVec_eq hx hA (freeGrad l u x g)]
  have hidem : freeGrad l u x (freeGrad l u x g) = freeGrad l u x g := by
    ext j
    by_cases hj : l j < x j ∧ x j < u j <;> simp [freeGrad_apply, hj]
  rw [approxPrecondInFace_def, hidem]
  rfl

end OriginalCoords

end ApproxPrecondMatrix

end Papers.arxiv_2507_00617
