module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junchao Zhang, "Verification Challenges in
   Sparse Matrix Vector Multiplication in High Performance Computing: Part I", arXiv:2510.13427,
   https://arxiv.org/abs/2510.13427v1, DOI: https://doi.org/10.4204/EPTCS.432.11. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_13427.MpiLayout
public import Papers.arxiv_2510_13427.SequentialSpMV

/-!
# Basic MPI Parallel Sparse Matrix-Vector Multiplication (`mpibasic.c`)

Formalization of the local shifted CSR submatrix, `MPI_Allgather` / `MPI_Allgatherv` vector gather
(including the `if (N % size)` dispatch), local sub-SpMV via `MpiMat` and `seqSpMV` (Verification
Condition 2), `MPI_Allreduce` squared-error norm, and rank-0 exit-code verification from Section 4
and Appendix B (`mpibasic.c`) of Junchao Zhang, *Verification Challenges in Sparse Matrix Vector
Multiplication in High Performance Computing: Part I* (`arXiv:2510.13427v1`, EPTCS 432, 2025,
pp. 98–105).

## Main declarations

- **Local shifted CSR submatrix (`MATMPIAIJ`)**:
  `Papers.arxiv_2510_13427.mpiLocalRowPtrRec`,
  `Papers.arxiv_2510_13427.mpiLocalRowPtrRec_eq_sub`,
  `Papers.arxiv_2510_13427.mpiLocalRowPtr`,
  `Papers.arxiv_2510_13427.mpiLocalRowPtr_eq_rec`,
  `Papers.arxiv_2510_13427.mpiLocalNnz`,
  `Papers.arxiv_2510_13427.sum_mpiLocalNnz_eq`,
  `Papers.arxiv_2510_13427.mpiGlobalNnzIdx`,
  `Papers.arxiv_2510_13427.mpiLocalCSR`,
  `Papers.arxiv_2510_13427.mpiLocalCSR_toMatrix_apply`,
  `Papers.arxiv_2510_13427.distributeMat`.
- **Vector gather & dispatch**:
  `Papers.arxiv_2510_13427.mpiAllgatherv`,
  `Papers.arxiv_2510_13427.mpiAllgatherv_distributeVec`,
  `Papers.arxiv_2510_13427.mpiAllgatherEvenOfIsEven`,
  `Papers.arxiv_2510_13427.mpiAllgatherEven`,
  `Papers.arxiv_2510_13427.mpiAllgatherEven_eq_mpiAllgatherv`,
  `Papers.arxiv_2510_13427.mpiAllgatherDispatch`,
  `Papers.arxiv_2510_13427.mpiAllgatherDispatch_eq_mpiAllgatherv`.
- **Sub-SpMV (Verification Condition 2) & `MPI_Allreduce`**:
  `Papers.arxiv_2510_13427.mpiMatSpMV`,
  `Papers.arxiv_2510_13427.mpiLocalSpMV`,
  `Papers.arxiv_2510_13427.mpiLocalSpMV_a_eq_seqSpMVRowLoop`,
  `Papers.arxiv_2510_13427.mpiLocalSpMV_eq_toMatrix_mulVec`,
  `Papers.arxiv_2510_13427.mpiLocalSpMV_eq_global_mulVec`,
  `Papers.arxiv_2510_13427.mpiAllgatherv_mpiLocalSpMV`,
  `Papers.arxiv_2510_13427.mpiLocalSpMVDispatch`,
  `Papers.arxiv_2510_13427.mpiLocalNormSq`,
  `Papers.arxiv_2510_13427.mpiAllreduceNormSq`,
  `Papers.arxiv_2510_13427.mpiAllreduceNormSq_mpiLocalSpMV_eq_zero`,
  `Papers.arxiv_2510_13427.mpiVerifyExitCode`,
  `Papers.arxiv_2510_13427.mpiVerifyExitCode_mpiLocalSpMV_eq_zero`,
  `Papers.arxiv_2510_13427.exists_mpi_spmv_witness_three_ranks`.

## Source correspondence

- `main.tex`:
  - Section 4 (lines 176–180) & Appendix B (`mpibasic.c`, lines 393–398): shifted local row
    pointers `A.i` and shared slices `A.j = Gj + Gi[A.rstart]`, `A.a = Ga + Gi[A.rstart]` →
    `mpiLocalRowPtrRec`, `mpiLocalRowPtr`, `mpiLocalNnz`, `mpiLocalCSR`, `distributeMat`.
  - Section 4 (lines 214–222) & Appendix B (`mpibasic.c`, lines 415–437): `MPI_Allgather` vs
    `MPI_Allgatherv` branch, local sequential SpMV, and Verification Condition 2 →
    `mpiAllgatherv`, `mpiAllgatherEvenOfIsEven`, `mpiAllgatherEven`, `mpiAllgatherDispatch`,
    `mpiMatSpMV`, `mpiLocalSpMV`, `mpiLocalSpMV_eq_toMatrix_mulVec`,
    `mpiLocalSpMV_eq_global_mulVec`, `mpiAllgatherv_mpiLocalSpMV`.
  - Section 4 (lines 221–222) & Appendix B (`mpibasic.c`, lines 439–455): `MPI_Allreduce`
    squared error norm and rank-0 exit code `norm > 1e-6` → `mpiLocalNormSq`,
    `mpiAllreduceNormSq`, `mpiVerifyExitCode`, `mpiVerifyExitCode_mpiLocalSpMV_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_13427

open Matrix

/-! ### 1. Local Shifted CSR Submatrix (`MATMPIAIJ`) -/

/-- Recursive local row-pointer construction modeling the `for`-loop in `mpibasic.c`:
`A.i[0] = 0; for (int i = 0; i < m; i++)`
`A.i[i + 1] = A.i[i] + (Gi[A.rstart + i + 1] - Gi[A.rstart + i]);` -/
def mpiLocalRowPtrRec {size M : ℕ} (Gi : Fin (M + 1) → ℕ) (L_row : MpiLayout size M)
    (r : Fin size) : ℕ → ℕ
  | 0 => 0
  | i + 1 =>
    if h : i < L_row.localSize r then
      have h1 : L_row.exscanOffset r + (i + 1) < M + 1 := by
        have hle := L_row.exscanOffset_add_localSize_le r; omega
      have h0 : L_row.exscanOffset r + i < M + 1 := by omega
      mpiLocalRowPtrRec Gi L_row r i +
        (Gi ⟨L_row.exscanOffset r + (i + 1), h1⟩ - Gi ⟨L_row.exscanOffset r + i, h0⟩)
    else
      mpiLocalRowPtrRec Gi L_row r i

/-- Initial value `A.i[0] = 0` of `mpiLocalRowPtrRec`. -/
@[simp, grind =]
theorem mpiLocalRowPtrRec_zero {size M : ℕ} (Gi : Fin (M + 1) → ℕ) (L_row : MpiLayout size M)
    (r : Fin size) : mpiLocalRowPtrRec Gi L_row r 0 = 0 := rfl

/-- Loop step equation for `mpiLocalRowPtrRec` when `i < L_row.localSize r`. -/
theorem mpiLocalRowPtrRec_succ {size M : ℕ} (Gi : Fin (M + 1) → ℕ) (L_row : MpiLayout size M)
    (r : Fin size) {i : ℕ} (hi : i < L_row.localSize r) :
    mpiLocalRowPtrRec Gi L_row r (i + 1) =
      mpiLocalRowPtrRec Gi L_row r i +
        (Gi ⟨L_row.exscanOffset r + (i + 1), by
          have := L_row.exscanOffset_add_localSize_le r; omega⟩ -
         Gi ⟨L_row.exscanOffset r + i, by
          have := L_row.exscanOffset_add_localSize_le r; omega⟩) := by
  simp [mpiLocalRowPtrRec, hi]

/-- Closed-form telescoping identity for `mpiLocalRowPtrRec`: for any monotone global row pointer
array `Gi : Fin (M + 1) → ℕ` and `i ≤ L_row.localSize r`,
`mpiLocalRowPtrRec Gi L_row r i = Gi[A.rstart + i] - Gi[A.rstart]`. -/
theorem mpiLocalRowPtrRec_eq_sub {size M : ℕ} {Gi : Fin (M + 1) → ℕ} (hGi : Monotone Gi)
    (L_row : MpiLayout size M) (r : Fin size) {i : ℕ} (hi : i ≤ L_row.localSize r) :
    mpiLocalRowPtrRec Gi L_row r i =
      Gi ⟨L_row.exscanOffset r + i, by have := L_row.exscanOffset_add_localSize_le r; omega⟩ -
      Gi ⟨L_row.exscanOffset r, by have := L_row.exscanOffset_add_localSize_le r; omega⟩ := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hilt : i < L_row.localSize r := Nat.lt_of_succ_le hi
    have hle : L_row.exscanOffset r + L_row.localSize r ≤ M := L_row.exscanOffset_add_localSize_le r
    rw [mpiLocalRowPtrRec_succ Gi L_row r hilt, ih (le_of_lt hilt)]
    have hmono₁ : Gi ⟨L_row.exscanOffset r, by omega⟩ ≤ Gi ⟨L_row.exscanOffset r + i, by omega⟩ :=
      hGi (Fin.mk_le_mk.mpr (Nat.le_add_right _ _))
    have hmono₂ : Gi ⟨L_row.exscanOffset r + i, by omega⟩ ≤
        Gi ⟨L_row.exscanOffset r + (i + 1), by omega⟩ :=
      hGi (Fin.mk_le_mk.mpr (Nat.add_le_add_left (Nat.le_succ i) _))
    omega

/-- Bound `L_row.exscanOffset r < M + 1` for indexing `G.rowptr`. -/
theorem exscanOffset_lt_succ {size M : ℕ} (L_row : MpiLayout size M) (r : Fin size) :
    L_row.exscanOffset r < M + 1 := by
  have hle := L_row.exscanOffset_add_localSize_le r; omega

/-- Bound `L_row.exscanOffset r + i.val < M + 1` for `i : Fin (L_row.localSize r + 1)`. -/
theorem exscanOffset_add_val_lt_succ {size M : ℕ} (L_row : MpiLayout size M) (r : Fin size)
    (i : Fin (L_row.localSize r + 1)) : L_row.exscanOffset r + i.val < M + 1 := by
  have hle := L_row.exscanOffset_add_localSize_le r; have hi := i.isLt; omega

/-- Closed-form local CSR row pointer array `A.i` on rank `r : Fin size` for a global CSR matrix
`G : Matrix.CSR M N nnz R` and row layout `L_row : MpiLayout size M`:
`mpiLocalRowPtr G L_row r i = G.rowptr (rstart + i) - G.rowptr rstart`. -/
def mpiLocalRowPtr {size M N nnz : ℕ} {R : Type*} (G : Matrix.CSR M N nnz R)
    (L_row : MpiLayout size M) (r : Fin size) (i : Fin (L_row.localSize r + 1)) : ℕ :=
  G.rowptr ⟨L_row.exscanOffset r + i.val, exscanOffset_add_val_lt_succ L_row r i⟩ -
    G.rowptr ⟨L_row.exscanOffset r, exscanOffset_lt_succ L_row r⟩

/-- Definitional unfolding of `mpiLocalRowPtr`. -/
theorem mpiLocalRowPtr_def {size M N nnz : ℕ} {R : Type*} (G : Matrix.CSR M N nnz R)
    (L_row : MpiLayout size M) (r : Fin size) (i : Fin (L_row.localSize r + 1)) :
    mpiLocalRowPtr G L_row r i =
      G.rowptr ⟨L_row.exscanOffset r + i.val, exscanOffset_add_val_lt_succ L_row r i⟩ -
        G.rowptr ⟨L_row.exscanOffset r, exscanOffset_lt_succ L_row r⟩ := rfl

/-- `mpiLocalRowPtr` agrees identically with the `for`-loop specification `mpiLocalRowPtrRec`. -/
theorem mpiLocalRowPtr_eq_rec {size M N nnz : ℕ} {R : Type*} (G : Matrix.CSR M N nnz R)
    (L_row : MpiLayout size M) (r : Fin size) (i : Fin (L_row.localSize r + 1)) :
    mpiLocalRowPtr G L_row r i = mpiLocalRowPtrRec G.rowptr L_row r i.val :=
  (mpiLocalRowPtrRec_eq_sub G.rowptr_mono L_row r (Nat.le_of_lt_succ i.isLt)).symm

/-- Number of nonzero slots stored in the local submatrix on rank `r : Fin size`. -/
def mpiLocalNnz {size M N nnz : ℕ} {R : Type*} (G : Matrix.CSR M N nnz R)
    (L_row : MpiLayout size M) (r : Fin size) : ℕ :=
  mpiLocalRowPtr G L_row r (Fin.last (L_row.localSize r))

/-- Definitional unfolding of `mpiLocalNnz`. -/
theorem mpiLocalNnz_def {size M N nnz : ℕ} {R : Type*} (G : Matrix.CSR M N nnz R)
    (L_row : MpiLayout size M) (r : Fin size) :
    mpiLocalNnz G L_row r =
      G.rowptr ⟨L_row.exscanOffset r + L_row.localSize r,
        exscanOffset_add_val_lt_succ L_row r (Fin.last (L_row.localSize r))⟩ -
      G.rowptr ⟨L_row.exscanOffset r, exscanOffset_lt_succ L_row r⟩ := rfl

/-- Initial local row pointer vanishes: `mpiLocalRowPtr G L_row r 0 = 0`. -/
@[simp]
theorem mpiLocalRowPtr_zero {size M N nnz : ℕ} {R : Type*} (G : Matrix.CSR M N nnz R)
    (L_row : MpiLayout size M) (r : Fin size) : mpiLocalRowPtr G L_row r 0 = 0 := by
  simp [mpiLocalRowPtr]

/-- Terminal local row pointer equals `mpiLocalNnz G L_row r`. -/
@[simp]
theorem mpiLocalRowPtr_last {size M N nnz : ℕ} {R : Type*} (G : Matrix.CSR M N nnz R)
    (L_row : MpiLayout size M) (r : Fin size) :
    mpiLocalRowPtr G L_row r (Fin.last (L_row.localSize r)) = mpiLocalNnz G L_row r := rfl

/-- Monotonicity of `mpiLocalRowPtr G L_row r`. -/
theorem mpiLocalRowPtr_mono {size M N nnz : ℕ} {R : Type*} (G : Matrix.CSR M N nnz R)
    (L_row : MpiLayout size M) (r : Fin size) : Monotone (mpiLocalRowPtr G L_row r) := by
  intro i j hij
  rw [mpiLocalRowPtr_def, mpiLocalRowPtr_def]
  refine Nat.sub_le_sub_right (G.rowptr_mono ?_) _
  rw [Fin.mk_le_mk]; exact Nat.add_le_add_left hij _

/-- On rank `r`, the local row-pointer difference for local row `i : Fin (L_row.localSize r)`
equals the global row-pointer difference for `L_row.globalIndex r i`. -/
@[simp]
theorem mpiLocalRowPtr_succ_sub_castSucc {size M N nnz : ℕ} {R : Type*}
    (G : Matrix.CSR M N nnz R) (L_row : MpiLayout size M) (r : Fin size)
    (i : Fin (L_row.localSize r)) :
    mpiLocalRowPtr G L_row r i.succ - mpiLocalRowPtr G L_row r i.castSucc =
      G.rowptr (L_row.globalIndex r i).succ - G.rowptr (L_row.globalIndex r i).castSucc := by
  rw [mpiLocalRowPtr_def, mpiLocalRowPtr_def]
  have hmono₁ : G.rowptr ⟨L_row.exscanOffset r, exscanOffset_lt_succ L_row r⟩ ≤
      G.rowptr (L_row.globalIndex r i).castSucc :=
    G.rowptr_mono (Fin.mk_le_mk.mpr (Nat.le_add_right _ _))
  have hmono₂ : G.rowptr (L_row.globalIndex r i).castSucc ≤
      G.rowptr (L_row.globalIndex r i).succ :=
    G.rowptr_mono (Fin.castSucc_le_succ _)
  have hcast : (⟨L_row.exscanOffset r + i.castSucc.val,
      exscanOffset_add_val_lt_succ L_row r i.castSucc⟩ : Fin (M + 1)) =
      (L_row.globalIndex r i).castSucc := rfl
  have hsucc : (⟨L_row.exscanOffset r + i.succ.val,
      exscanOffset_add_val_lt_succ L_row r i.succ⟩ : Fin (M + 1)) =
      (L_row.globalIndex r i).succ := rfl
  rw [hcast, hsucc]; omega

/-- The local nonzero count `mpiLocalNnz G L_row r` equals the sum of global row-slice sizes over
all rows owned by rank `r`. -/
theorem mpiLocalNnz_eq_sum_rowSlice_card {size M N nnz : ℕ} {R : Type*}
    (G : Matrix.CSR M N nnz R) (L_row : MpiLayout size M) (r : Fin size) :
    mpiLocalNnz G L_row r =
      ∑ i : Fin (L_row.localSize r), (G.rowSlice (L_row.globalIndex r i)).card := by
  simp_rw [G.card_rowSlice, ← mpiLocalRowPtr_succ_sub_castSucc]
  have hrec : ∀ k : ℕ, (hk : k ≤ L_row.localSize r) →
      ∑ i ∈ Finset.univ.filter (fun i : Fin (L_row.localSize r) ↦ i.val < k),
        (mpiLocalRowPtr G L_row r i.succ - mpiLocalRowPtr G L_row r i.castSucc) =
      mpiLocalRowPtr G L_row r ⟨k, Nat.lt_succ_of_le hk⟩ := by
    intro k hk
    induction k with
    | zero =>
      have hemp : Finset.univ.filter (fun i : Fin (L_row.localSize r) ↦ i.val < 0) = ∅ := by
        ext i; simp
      rw [hemp, Finset.sum_empty]; exact (mpiLocalRowPtr_zero G L_row r).symm
    | succ k ih =>
      let ik : Fin (L_row.localSize r) := ⟨k, hk⟩
      have hfilt : Finset.univ.filter (fun i : Fin (L_row.localSize r) ↦ i.val < k + 1) =
          insert ik (Finset.univ.filter (fun i : Fin (L_row.localSize r) ↦ i.val < k)) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, ik]; omega
      have hnot : ik ∉ Finset.univ.filter (fun i : Fin (L_row.localSize r) ↦ i.val < k) := by
        simp [ik]
      rw [hfilt, Finset.sum_insert hnot, ih (le_of_lt hk)]
      have hle : mpiLocalRowPtr G L_row r ik.castSucc ≤ mpiLocalRowPtr G L_row r ik.succ :=
        mpiLocalRowPtr_mono G L_row r (Fin.castSucc_le_succ ik)
      change (mpiLocalRowPtr G L_row r ik.succ - mpiLocalRowPtr G L_row r ik.castSucc) +
        mpiLocalRowPtr G L_row r ik.castSucc = mpiLocalRowPtr G L_row r ik.succ
      omega
  have huniv : Finset.univ.filter (fun i : Fin (L_row.localSize r) ↦ i.val < L_row.localSize r) =
      Finset.univ := by ext i; simp
  have htot := hrec (L_row.localSize r) le_rfl
  rw [huniv] at htot; exact htot.symm

/-- **Global Nonzero Conservation Theorem**: the local nonzero counts `mpiLocalNnz G L_row r`
across all MPI ranks `r : Fin size` sum to the global slot count `nnz`. -/
@[simp]
theorem sum_mpiLocalNnz_eq {size M N nnz : ℕ} {R : Type*}
    (G : Matrix.CSR M N nnz R) (L_row : MpiLayout size M) :
    ∑ r : Fin size, mpiLocalNnz G L_row r = nnz := by
  simp_rw [mpiLocalNnz_eq_sum_rowSlice_card]
  have hbij := Equiv.sum_comp L_row.sigmaEquivFin (fun I : Fin M ↦ (G.rowSlice I).card)
  rw [Fintype.sum_sigma] at hbij
  exact hbij.trans G.sum_card_rowSlice

/-- Shifted global slot bound `G.rowptr rstart + k.val < nnz` for
`k : Fin (mpiLocalNnz G L_row r)`. -/
theorem mpiGlobalNnzIdx_lt {size M N nnz : ℕ} {R : Type*} (G : Matrix.CSR M N nnz R)
    (L_row : MpiLayout size M) (r : Fin size) (k : Fin (mpiLocalNnz G L_row r)) :
    G.rowptr ⟨L_row.exscanOffset r, exscanOffset_lt_succ L_row r⟩ + k.val < nnz := by
  have hnnz : G.rowptr ⟨L_row.exscanOffset r + L_row.localSize r,
      exscanOffset_add_val_lt_succ L_row r (Fin.last (L_row.localSize r))⟩ ≤ nnz :=
    G.rowptr_le_nnz _
  have hk : k.val < G.rowptr ⟨L_row.exscanOffset r + L_row.localSize r,
      exscanOffset_add_val_lt_succ L_row r (Fin.last (L_row.localSize r))⟩ -
      G.rowptr ⟨L_row.exscanOffset r, exscanOffset_lt_succ L_row r⟩ := k.isLt
  omega

/-- Shifted global CSR slot index `Gi[A.rstart] + k` corresponding to local slot
`k : Fin (mpiLocalNnz G L_row r)` on rank `r : Fin size`
(`A.j = Gj + Gi[A.rstart]; A.a = Ga + Gi[A.rstart];`). -/
def mpiGlobalNnzIdx {size M N nnz : ℕ} {R : Type*} (G : Matrix.CSR M N nnz R)
    (L_row : MpiLayout size M) (r : Fin size) (k : Fin (mpiLocalNnz G L_row r)) : Fin nnz :=
  ⟨G.rowptr ⟨L_row.exscanOffset r, exscanOffset_lt_succ L_row r⟩ + k.val,
    mpiGlobalNnzIdx_lt G L_row r k⟩

/-- Value of `mpiGlobalNnzIdx`. -/
@[simp, grind =]
theorem mpiGlobalNnzIdx_val {size M N nnz : ℕ} {R : Type*} (G : Matrix.CSR M N nnz R)
    (L_row : MpiLayout size M) (r : Fin size) (k : Fin (mpiLocalNnz G L_row r)) :
    (mpiGlobalNnzIdx G L_row r k).val =
      G.rowptr ⟨L_row.exscanOffset r, exscanOffset_lt_succ L_row r⟩ + k.val := rfl

/-- `mpiGlobalNnzIdx G L_row r` is strictly monotone (and hence injective). -/
theorem mpiGlobalNnzIdx_strictMono {size M N nnz : ℕ} {R : Type*} (G : Matrix.CSR M N nnz R)
    (L_row : MpiLayout size M) (r : Fin size) : StrictMono (mpiGlobalNnzIdx G L_row r) :=
  fun _ _ hab ↦ Fin.mk_lt_mk.mpr (Nat.add_lt_add_left hab _)

/-- Local shifted CSR submatrix `A` on MPI process `r : Fin size`, of shape
`L_row.localSize r × N` with `mpiLocalNnz G L_row r` stored slots, constructed by shifting row
pointers `Gi` by `Gi[A.rstart]` and slicing `Gj + Gi[A.rstart]` and `Ga + Gi[A.rstart]`. -/
def mpiLocalCSR {size M N nnz : ℕ} {R : Type*} (G : Matrix.CSR M N nnz R)
    (L_row : MpiLayout size M) (r : Fin size) :
    Matrix.CSR (L_row.localSize r) N (mpiLocalNnz G L_row r) R where
  rowptr := mpiLocalRowPtr G L_row r
  colids := fun k ↦ G.colids (mpiGlobalNnzIdx G L_row r k)
  values := fun k ↦ G.values (mpiGlobalNnzIdx G L_row r k)
  rowptr_zero := mpiLocalRowPtr_zero G L_row r
  rowptr_last := mpiLocalRowPtr_last G L_row r
  rowptr_mono := mpiLocalRowPtr_mono G L_row r
  colids_nodup_per_row := by
    intro i k₁ k₂ hk₁_lo hk₁_hi hk₂_lo hk₂_hi hcol
    rw [mpiLocalRowPtr_def] at hk₁_lo hk₁_hi hk₂_lo hk₂_hi
    have hmono : G.rowptr ⟨L_row.exscanOffset r, exscanOffset_lt_succ L_row r⟩ ≤
        G.rowptr ⟨L_row.exscanOffset r + i.succ.val,
          exscanOffset_add_val_lt_succ L_row r i.succ⟩ :=
      G.rowptr_mono (Fin.mk_le_mk.mpr (Nat.le_add_right _ _))
    have hg₁_lo : G.rowptr (L_row.globalIndex r i).castSucc ≤
        (mpiGlobalNnzIdx G L_row r k₁).val := by
      rw [mpiGlobalNnzIdx_val]
      change G.rowptr ⟨L_row.exscanOffset r + i.castSucc.val, _⟩ ≤ _; omega
    have hg₁_hi : (mpiGlobalNnzIdx G L_row r k₁).val < G.rowptr (L_row.globalIndex r i).succ := by
      rw [mpiGlobalNnzIdx_val]; change _ < G.rowptr ⟨L_row.exscanOffset r + i.succ.val, _⟩; omega
    have hg₂_lo : G.rowptr (L_row.globalIndex r i).castSucc ≤
        (mpiGlobalNnzIdx G L_row r k₂).val := by
      rw [mpiGlobalNnzIdx_val]
      change G.rowptr ⟨L_row.exscanOffset r + i.castSucc.val, _⟩ ≤ _; omega
    have hg₂_hi : (mpiGlobalNnzIdx G L_row r k₂).val < G.rowptr (L_row.globalIndex r i).succ := by
      rw [mpiGlobalNnzIdx_val]; change _ < G.rowptr ⟨L_row.exscanOffset r + i.succ.val, _⟩; omega
    exact (mpiGlobalNnzIdx_strictMono G L_row r).injective
      (G.colids_nodup_per_row (L_row.globalIndex r i)
        (mpiGlobalNnzIdx G L_row r k₁) (mpiGlobalNnzIdx G L_row r k₂)
        hg₁_lo hg₁_hi hg₂_lo hg₂_hi hcol)

/-- Row pointers of `mpiLocalCSR`. -/
@[simp, grind =]
theorem mpiLocalCSR_rowptr {size M N nnz : ℕ} {R : Type*} (G : Matrix.CSR M N nnz R)
    (L_row : MpiLayout size M) (r : Fin size) :
    (mpiLocalCSR G L_row r).rowptr = mpiLocalRowPtr G L_row r := rfl

/-- Column indices of `mpiLocalCSR`. -/
@[simp, grind =]
theorem mpiLocalCSR_colids {size M N nnz : ℕ} {R : Type*} (G : Matrix.CSR M N nnz R)
    (L_row : MpiLayout size M) (r : Fin size) (k : Fin (mpiLocalNnz G L_row r)) :
    (mpiLocalCSR G L_row r).colids k = G.colids (mpiGlobalNnzIdx G L_row r k) := rfl

/-- Stored values of `mpiLocalCSR`. -/
@[simp, grind =]
theorem mpiLocalCSR_values {size M N nnz : ℕ} {R : Type*} (G : Matrix.CSR M N nnz R)
    (L_row : MpiLayout size M) (r : Fin size) (k : Fin (mpiLocalNnz G L_row r)) :
    (mpiLocalCSR G L_row r).values k = G.values (mpiGlobalNnzIdx G L_row r k) := rfl

/-- If the global CSR matrix `G` is strict (zero-free), every local CSR submatrix is strict. -/
theorem mpiLocalCSR_isStrict {size M N nnz : ℕ} {R : Type*} [Zero R]
    {G : Matrix.CSR M N nnz R} (hG : G.IsStrict) (L_row : MpiLayout size M) (r : Fin size) :
    (mpiLocalCSR G L_row r).IsStrict := fun k ↦ hG (mpiGlobalNnzIdx G L_row r k)

/-- If the global CSR matrix `G` is row-sorted, every local CSR submatrix is row-sorted. -/
theorem mpiLocalCSR_isRowSorted {size M N nnz : ℕ} {R : Type*}
    {G : Matrix.CSR M N nnz R} (hG : G.IsRowSorted) (L_row : MpiLayout size M) (r : Fin size) :
    (mpiLocalCSR G L_row r).IsRowSorted := by
  intro i k₁ k₂ hk₁ hk₁₂ hk₂
  rw [mpiLocalCSR_rowptr, mpiLocalRowPtr_def] at hk₁ hk₂
  have hmono : G.rowptr ⟨L_row.exscanOffset r, exscanOffset_lt_succ L_row r⟩ ≤
      G.rowptr ⟨L_row.exscanOffset r + i.succ.val,
        exscanOffset_add_val_lt_succ L_row r i.succ⟩ :=
    G.rowptr_mono (Fin.mk_le_mk.mpr (Nat.le_add_right _ _))
  refine hG (L_row.globalIndex r i)
    (mpiGlobalNnzIdx G L_row r k₁) (mpiGlobalNnzIdx G L_row r k₂) ?_
    (mpiGlobalNnzIdx_strictMono G L_row r hk₁₂) ?_
  · rw [mpiGlobalNnzIdx_val]
    change G.rowptr ⟨L_row.exscanOffset r + i.castSucc.val, _⟩ ≤ _; omega
  · rw [mpiGlobalNnzIdx_val]
    change _ < G.rowptr ⟨L_row.exscanOffset r + i.succ.val, _⟩; omega

/-- Local slot `k` belongs to `(mpiLocalCSR G L_row r).rowSlice i` if and only if its shifted
global slot `mpiGlobalNnzIdx G L_row r k` belongs to `G.rowSlice (L_row.globalIndex r i)`. -/
theorem mem_rowSlice_mpiLocalCSR_iff {size M N nnz : ℕ} {R : Type*}
    (G : Matrix.CSR M N nnz R) (L_row : MpiLayout size M) (r : Fin size)
    (i : Fin (L_row.localSize r)) (k : Fin (mpiLocalNnz G L_row r)) :
    k ∈ (mpiLocalCSR G L_row r).rowSlice i ↔
      mpiGlobalNnzIdx G L_row r k ∈ G.rowSlice (L_row.globalIndex r i) := by
  rw [Matrix.CSR.mem_rowSlice_iff, Matrix.CSR.mem_rowSlice_iff, mpiLocalCSR_rowptr,
    mpiLocalRowPtr_def, mpiLocalRowPtr_def, mpiGlobalNnzIdx_val]
  have hmono : G.rowptr ⟨L_row.exscanOffset r, exscanOffset_lt_succ L_row r⟩ ≤
      G.rowptr ⟨L_row.exscanOffset r + i.succ.val,
        exscanOffset_add_val_lt_succ L_row r i.succ⟩ :=
    G.rowptr_mono (Fin.mk_le_mk.mpr (Nat.le_add_right _ _))
  change (_ ≤ k.val ∧ k.val < _) ↔
    (G.rowptr ⟨L_row.exscanOffset r + i.castSucc.val, _⟩ ≤ _ ∧
     _ < G.rowptr ⟨L_row.exscanOffset r + i.succ.val, _⟩)
  omega

/-- Reindexing a sum over `(mpiLocalCSR G L_row r).rowSlice i` to a sum over the global row slice
`G.rowSlice (L_row.globalIndex r i)` via `mpiGlobalNnzIdx G L_row r`. -/
theorem sum_rowSlice_mpiLocalCSR {size M N nnz : ℕ} {R α : Type*} [AddCommMonoid α]
    (G : Matrix.CSR M N nnz R) (L_row : MpiLayout size M) (r : Fin size)
    (i : Fin (L_row.localSize r)) (f : Fin nnz → α) :
    ∑ k ∈ (mpiLocalCSR G L_row r).rowSlice i, f (mpiGlobalNnzIdx G L_row r k) =
      ∑ j ∈ G.rowSlice (L_row.globalIndex r i), f j := by
  refine Finset.sum_nbij (mpiGlobalNnzIdx G L_row r) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro k hk; exact (mem_rowSlice_mpiLocalCSR_iff G L_row r i k).mp hk
  · intro k₁ _ k₂ _ heq; exact (mpiGlobalNnzIdx_strictMono G L_row r).injective heq
  · intro j hj
    rw [Finset.mem_coe, Matrix.CSR.mem_rowSlice_iff] at hj
    have hlo : G.rowptr ⟨L_row.exscanOffset r, exscanOffset_lt_succ L_row r⟩ ≤
        G.rowptr (L_row.globalIndex r i).castSucc :=
      G.rowptr_mono (Fin.mk_le_mk.mpr (Nat.le_add_right _ _))
    have hhi : G.rowptr (L_row.globalIndex r i).succ ≤
        G.rowptr ⟨L_row.exscanOffset r + L_row.localSize r,
          exscanOffset_add_val_lt_succ L_row r (Fin.last (L_row.localSize r))⟩ :=
      G.rowptr_mono (Fin.mk_le_mk.mpr (Nat.add_le_add_left (Nat.succ_le_of_lt i.isLt) _))
    let k : Fin (mpiLocalNnz G L_row r) :=
      ⟨j.val - G.rowptr ⟨L_row.exscanOffset r, exscanOffset_lt_succ L_row r⟩, by
        rw [mpiLocalNnz_def]; omega⟩
    have hjk : mpiGlobalNnzIdx G L_row r k = j := Fin.ext (Nat.add_sub_of_le (le_trans hlo hj.1))
    refine ⟨k, Finset.mem_coe.mpr ((mem_rowSlice_mpiLocalCSR_iff G L_row r i k).mpr ?_), hjk⟩
    rw [hjk, Matrix.CSR.mem_rowSlice_iff]; exact hj

/-- **Submatrix Reconstruction Theorem**: the dense matrix `(mpiLocalCSR G L_row r).toMatrix` of
rank `r`'s local shifted CSR representation agrees entrywise with the row slice
`G.toMatrix (L_row.globalIndex r i) c` of the global matrix `G.toMatrix`. -/
@[simp, grind =]
theorem mpiLocalCSR_toMatrix_apply {size M N nnz : ℕ} {R : Type*} [AddCommMonoid R]
    (G : Matrix.CSR M N nnz R) (L_row : MpiLayout size M) (r : Fin size)
    (i : Fin (L_row.localSize r)) (c : Fin N) :
    (mpiLocalCSR G L_row r).toMatrix i c = G.toMatrix (L_row.globalIndex r i) c := by
  rw [Matrix.CSR.toMatrix_apply, Matrix.CSR.toMatrix_apply]
  exact sum_rowSlice_mpiLocalCSR G L_row r i
    (fun j ↦ if G.colids j = c then G.values j else 0)

/-- Matrix-level formulation of `mpiLocalCSR_toMatrix_apply`: `(mpiLocalCSR G L_row r).toMatrix`
is the submatrix of `G.toMatrix` obtained by restricting rows via `L_row.globalIndex r`. -/
theorem mpiLocalCSR_toMatrix_eq_submatrix {size M N nnz : ℕ} {R : Type*} [AddCommMonoid R]
    (G : Matrix.CSR M N nnz R) (L_row : MpiLayout size M) (r : Fin size) :
    (mpiLocalCSR G L_row r).toMatrix = G.toMatrix.submatrix (L_row.globalIndex r) id := by
  ext i c; exact mpiLocalCSR_toMatrix_apply G L_row r i c

/-- Multiplying `mpiLocalCSR G L_row r` by a full vector `X : Fin N → R` evaluates at local row
`i` to the global product `(G.mulVec X) (L_row.globalIndex r i)`. -/
@[simp]
theorem mpiLocalCSR_mulVec_apply {size M N nnz : ℕ} {R : Type*} [Semiring R]
    (G : Matrix.CSR M N nnz R) (L_row : MpiLayout size M) (r : Fin size)
    (X : Fin N → R) (i : Fin (L_row.localSize r)) :
    (mpiLocalCSR G L_row r).mulVec X i = G.mulVec X (L_row.globalIndex r i) := by
  rw [Matrix.CSR.mulVec_apply, Matrix.CSR.mulVec_apply]
  exact sum_rowSlice_mpiLocalCSR G L_row r i (fun j ↦ G.values j * X (G.colids j))

/-- Canonical constructor distributing a global CSR matrix `G : Matrix.CSR M N nnz R` across MPI
processes according to row layout `L_row` and column layout `L_col`, returning a conformable
`MpiMat` (`MATMPIAIJ`). -/
def distributeMat {size M N nnz : ℕ} {R : Type*} (G : Matrix.CSR M N nnz R)
    (L_row : MpiLayout size M) (L_col : MpiLayout size N) (r : Fin size) :
    MpiMat size M N (mpiLocalNnz G L_row r) L_row L_col r R where
  localCSR := mpiLocalCSR G L_row r

@[simp, grind =]
theorem distributeMat_localCSR {size M N nnz : ℕ} {R : Type*} (G : Matrix.CSR M N nnz R)
    (L_row : MpiLayout size M) (L_col : MpiLayout size N) (r : Fin size) :
    (distributeMat G L_row L_col r).localCSR = mpiLocalCSR G L_row r := rfl

@[simp, grind =]
theorem distributeMat_rstart {size M N nnz : ℕ} {R : Type*} (G : Matrix.CSR M N nnz R)
    (L_row : MpiLayout size M) (L_col : MpiLayout size N) (r : Fin size) :
    (distributeMat G L_row L_col r).rstart = L_row.exscanOffset r := rfl

@[simp, grind =]
theorem distributeMat_cstart {size M N nnz : ℕ} {R : Type*} (G : Matrix.CSR M N nnz R)
    (L_row : MpiLayout size M) (L_col : MpiLayout size N) (r : Fin size) :
    (distributeMat G L_row L_col r).cstart = L_col.exscanOffset r := rfl

/-! ### 2. `MPI_Allgather` / `MPI_Allgatherv` Vector Reconstruction and Dispatch -/

/-- `MPI_Allgatherv` vector gather reconstructing a global vector `X : Fin N → R` from
distributed local slices `x : ∀ r : Fin size, MpiVec size L_col r R` with receive counts
`recvcounts[r] = L_col.localSize r` and displacements `disp[r] = L_col.exscanOffset r`. -/
def mpiAllgatherv {size N : ℕ} {R : Type*} (L_col : MpiLayout size N)
    (x : ∀ r : Fin size, MpiVec size L_col r R) : Fin N → R :=
  fun c ↦ (x (L_col.ownerRank c)).a (L_col.localIndex c)

/-- Definitional unfolding of `mpiAllgatherv`. -/
theorem mpiAllgatherv_def {size N : ℕ} {R : Type*} (L_col : MpiLayout size N)
    (x : ∀ r : Fin size, MpiVec size L_col r R) :
    mpiAllgatherv L_col x = fun c ↦ (x (L_col.ownerRank c)).a (L_col.localIndex c) := rfl

/-- Evaluating `mpiAllgatherv L_col x` at `L_col.globalIndex r k` recovers `(x r).a k`. -/
@[simp, grind =]
theorem mpiAllgatherv_globalIndex {size N : ℕ} {R : Type*} (L_col : MpiLayout size N)
    (x : ∀ r : Fin size, MpiVec size L_col r R) (r : Fin size) (k : Fin (L_col.localSize r)) :
    mpiAllgatherv L_col x (L_col.globalIndex r k) = (x r).a k :=
  congrArg (fun p : Σ r' : Fin size, Fin (L_col.localSize r') ↦ (x p.1).a p.2)
    (L_col.sigmaEquivFin.left_inv ⟨r, k⟩)

/-- **`MPI_Allgatherv` Reconstruction Theorem**: gathering the distributed pieces of `Xa` via
`mpiAllgatherv` recovers `Xa` identically. -/
@[simp]
theorem mpiAllgatherv_distributeVec {size N : ℕ} {R : Type*} (L_col : MpiLayout size N)
    (Xa : Fin N → R) : mpiAllgatherv L_col (distributeVec L_col Xa) = Xa := by
  ext c
  change (distributeVec L_col Xa (L_col.ownerRank c)).a (L_col.localIndex c) = Xa c
  rw [distributeVec_a, L_col.globalIndex_ownerRank_localIndex]

/-- Distributing the gathered vector `mpiAllgatherv L_col x` back to rank `r` recovers `x r`. -/
@[simp]
theorem distributeVec_mpiAllgatherv {size N : ℕ} {R : Type*} (L_col : MpiLayout size N)
    (x : ∀ r : Fin size, MpiVec size L_col r R) (r : Fin size) :
    distributeVec L_col (mpiAllgatherv L_col x) r = x r := by
  ext
  · exact (x r).n_eq.symm
  · exact (x r).globalSize_eq.symm
  · exact mpiAllgatherv_globalIndex L_col x r _

/-- Uniform `MPI_Allgather` gather for *any* evenly distributed layout `L : MpiLayout size N`
(`hL : L.IsEven`, `hsize : 0 < size`), modeling Section 4 line 219 ("Otherwise, one has to check
whether all `n`'s on processes are equal"). -/
def mpiAllgatherEvenOfIsEven {size N : ℕ} {R : Type*} {L : MpiLayout size N}
    (hsize : 0 < size) (hL : L.IsEven)
    (x : ∀ r : Fin size, MpiVec size L r R) : Fin N → R :=
  fun c ↦
    have hmod : N % size = 0 := (hL.localSize_eq_div_and_mod_eq_zero ⟨0, hsize⟩).2
    have hmul : size * (N / size) = N := by have h := Nat.div_add_mod N size; omega
    have hpos : 0 < N / size := by
      have hc := c.isLt; by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hmul; omega
    have hr : c.val / (N / size) < size :=
      Nat.div_lt_of_lt_mul (by rw [mul_comm, hmul]; exact c.isLt)
    let r : Fin size := ⟨c.val / (N / size), hr⟩
    have hk : c.val % (N / size) < L.localSize r := by
      rw [(hL.localSize_eq_div_and_mod_eq_zero r).1]
      exact Nat.mod_lt c.val hpos
    (x r).a ⟨c.val % (N / size), hk⟩

/-- For any evenly distributed layout `L.IsEven`, uniform `MPI_Allgather`
(`mpiAllgatherEvenOfIsEven`) agrees identically with `mpiAllgatherv L`. -/
theorem mpiAllgatherEvenOfIsEven_eq_mpiAllgatherv {size N : ℕ} {R : Type*}
    {L : MpiLayout size N} (hsize : 0 < size) (hL : L.IsEven)
    (x : ∀ r : Fin size, MpiVec size L r R) :
    mpiAllgatherEvenOfIsEven hsize hL x = mpiAllgatherv L x := by
  ext c
  have hmod : N % size = 0 := (hL.localSize_eq_div_and_mod_eq_zero ⟨0, hsize⟩).2
  have hmul : size * (N / size) = N := by have h := Nat.div_add_mod N size; omega
  have hpos : 0 < N / size := by
    have hc := c.isLt; by_contra h0; rw [Nat.eq_zero_of_not_pos h0, mul_zero] at hmul; omega
  have hr : c.val / (N / size) < size :=
    Nat.div_lt_of_lt_mul (by rw [mul_comm, hmul]; exact c.isLt)
  let r : Fin size := ⟨c.val / (N / size), hr⟩
  have hk : c.val % (N / size) < L.localSize r := by
    rw [(hL.localSize_eq_div_and_mod_eq_zero r).1]
    exact Nat.mod_lt c.val hpos
  let k : Fin (L.localSize r) := ⟨c.val % (N / size), hk⟩
  have hgi : L.globalIndex r k = c := by
    ext
    rw [MpiLayout.globalIndex_val, hL.exscanOffset_eq r]
    change (c.val / (N / size)) * (N / size) + c.val % (N / size) = c.val
    rw [mul_comm, Nat.div_add_mod]
  change (x r).a k = mpiAllgatherv L x c
  rw [← hgi, mpiAllgatherv_globalIndex]

/-- Uniform `MPI_Allgather` vector gather used in the even-distribution branch when `N % size = 0`
under `petscDefaultLayout` (`mpibasic.c` line 430). -/
def mpiAllgatherEven {size N : ℕ} {R : Type*} (hsize : 0 < size) (hmod : N % size = 0)
    (x : ∀ r : Fin size, MpiVec size (petscDefaultLayout size N hsize) r R) : Fin N → R :=
  mpiAllgatherEvenOfIsEven hsize ((MpiLayout.isEven_petscDefaultLayout_iff size N hsize).mpr hmod) x

/-- In the even-distribution case `N % size = 0`, `mpiAllgatherEven` coincides with
`mpiAllgatherv`. -/
theorem mpiAllgatherEven_eq_mpiAllgatherv {size N : ℕ} {R : Type*}
    (hsize : 0 < size) (hmod : N % size = 0)
    (x : ∀ r : Fin size, MpiVec size (petscDefaultLayout size N hsize) r R) :
    mpiAllgatherEven hsize hmod x =
      mpiAllgatherv (petscDefaultLayout size N hsize) x :=
  mpiAllgatherEvenOfIsEven_eq_mpiAllgatherv hsize _ x

/-- In the even-distribution case `N % size = 0`, `mpiAllgatherEven` reconstructs `Xa`. -/
@[simp]
theorem mpiAllgatherEven_distributeVec {size N : ℕ} {R : Type*}
    (hsize : 0 < size) (hmod : N % size = 0) (Xa : Fin N → R) :
    mpiAllgatherEven hsize hmod
      (distributeVec (petscDefaultLayout size N hsize) Xa) = Xa := by
  rw [mpiAllgatherEven_eq_mpiAllgatherv, mpiAllgatherv_distributeVec]

/-- Exact `if (N % size) { MPI_Allgatherv } else { MPI_Allgather }` dispatch from `mpibasic.c`
lines 417–431 under `petscDefaultLayout`. -/
def mpiAllgatherDispatch {size N : ℕ} {R : Type*} (hsize : 0 < size)
    (x : ∀ r : Fin size, MpiVec size (petscDefaultLayout size N hsize) r R) : Fin N → R :=
  if hmod : N % size = 0 then
    mpiAllgatherEven hsize hmod x
  else
    mpiAllgatherv (petscDefaultLayout size N hsize) x

/-- Regardless of which branch of `if (N % size)` is taken in `mpibasic.c` lines 417–431,
`mpiAllgatherDispatch` coincides identically with `mpiAllgatherv`. -/
@[simp]
theorem mpiAllgatherDispatch_eq_mpiAllgatherv {size N : ℕ} {R : Type*} (hsize : 0 < size)
    (x : ∀ r : Fin size, MpiVec size (petscDefaultLayout size N hsize) r R) :
    mpiAllgatherDispatch hsize x = mpiAllgatherv (petscDefaultLayout size N hsize) x := by
  unfold mpiAllgatherDispatch
  split_ifs with hmod
  · exact mpiAllgatherEven_eq_mpiAllgatherv hsize hmod x
  · rfl

/-- `mpiAllgatherDispatch` reconstructs any distributed global vector `Xa`. -/
theorem mpiAllgatherDispatch_distributeVec {size N : ℕ} {R : Type*} (hsize : 0 < size)
    (Xa : Fin N → R) :
    mpiAllgatherDispatch hsize (distributeVec (petscDefaultLayout size N hsize) Xa) = Xa := by
  rw [mpiAllgatherDispatch_eq_mpiAllgatherv, mpiAllgatherv_distributeVec]

/-! ### 3. Local Sub-SpMV via `MpiMat` & `seqSpMV` (Verification Condition 2) -/

/-- Local SpMV executed on an arbitrary local `MATMPIAIJ` component `A : MpiMat ...`: gathers
the distributed vector `x` to `X = mpiAllgatherv L_col x` and invokes the sequential SpMV kernel
`seqSpMV (SeqMat.ofCSR A.localCSR) ⟨X⟩` (matching Section 4 line 220 and `mpibasic.c`
lines 433–437). -/
def mpiMatSpMV {size M N localNnz : ℕ} {R : Type*} [Semiring R]
    {L_row : MpiLayout size M} {L_col : MpiLayout size N} {r : Fin size}
    (A : MpiMat size M N localNnz L_row L_col r R)
    (x : ∀ r' : Fin size, MpiVec size L_col r' R) : MpiVec size L_row r R where
  a := (seqSpMV (SeqMat.ofCSR A.localCSR) ⟨mpiAllgatherv L_col x⟩).a

/-- Entrywise evaluation of `mpiMatSpMV`. -/
@[simp, grind =]
theorem mpiMatSpMV_a {size M N localNnz : ℕ} {R : Type*} [Semiring R]
    {L_row : MpiLayout size M} {L_col : MpiLayout size N} {r : Fin size}
    (A : MpiMat size M N localNnz L_row L_col r R)
    (x : ∀ r' : Fin size, MpiVec size L_col r' R) (i : Fin (L_row.localSize r)) :
    (mpiMatSpMV A x).a i =
      A.localCSR.mulVec (mpiAllgatherv L_col x) i := by
  change (seqSpMV (SeqMat.ofCSR A.localCSR) ⟨mpiAllgatherv L_col x⟩).a i = _
  rw [seqSpMV_apply_eq_toMatrix_mulVec, SeqMat.ofCSR_toMatrix,
    ← Matrix.CSR.mulVec_eq_toMatrix_mulVec]

/-- On every local row `i`, `mpiMatSpMV A x` coincides with the imperative `List.foldl` loop
`seqSpMVRowLoop` on `SeqMat.ofCSR A.localCSR` and the gathered vector `X`. -/
theorem mpiMatSpMV_a_eq_seqSpMVRowLoop {size M N localNnz : ℕ} {R : Type*} [Semiring R]
    {L_row : MpiLayout size M} {L_col : MpiLayout size N} {r : Fin size}
    (A : MpiMat size M N localNnz L_row L_col r R)
    (x : ∀ r' : Fin size, MpiVec size L_col r' R) (i : Fin (L_row.localSize r)) :
    (mpiMatSpMV A x).a i =
      seqSpMVRowLoop (SeqMat.ofCSR A.localCSR) ⟨mpiAllgatherv L_col x⟩ i := by
  rw [seqSpMVRowLoop_eq_seqSpMVRow]
  rfl

/-- Basic MPI parallel SpMV computation on rank `r : Fin size` for global CSR matrix `G`:
distributes `G` via `distributeMat` and evaluates `mpiMatSpMV`. -/
def mpiLocalSpMV {size M N nnz : ℕ} {R : Type*} [Semiring R] (G : Matrix.CSR M N nnz R)
    (L_row : MpiLayout size M) (L_col : MpiLayout size N)
    (x : ∀ r : Fin size, MpiVec size L_col r R) (r : Fin size) : MpiVec size L_row r R :=
  mpiMatSpMV (distributeMat G L_row L_col r) x

/-- Evaluation of `mpiLocalSpMV` at local row `i : Fin (L_row.localSize r)`. -/
@[simp, grind =]
theorem mpiLocalSpMV_a {size M N nnz : ℕ} {R : Type*} [Semiring R] (G : Matrix.CSR M N nnz R)
    (L_row : MpiLayout size M) (L_col : MpiLayout size N)
    (x : ∀ r : Fin size, MpiVec size L_col r R) (r : Fin size) (i : Fin (L_row.localSize r)) :
    (mpiLocalSpMV G L_row L_col x r).a i =
      (mpiLocalCSR G L_row r).mulVec (mpiAllgatherv L_col x) i :=
  mpiMatSpMV_a (distributeMat G L_row L_col r) x i

/-- `mpiLocalSpMV` executes the imperative sequential SpMV loop `seqSpMVRowLoop` on rank `r`'s
local submatrix and the gathered vector `X` (`mpibasic.c` lines 434–437). -/
theorem mpiLocalSpMV_a_eq_seqSpMVRowLoop {size M N nnz : ℕ} {R : Type*} [Semiring R]
    (G : Matrix.CSR M N nnz R) (L_row : MpiLayout size M) (L_col : MpiLayout size N)
    (x : ∀ r : Fin size, MpiVec size L_col r R) (r : Fin size) (i : Fin (L_row.localSize r)) :
    (mpiLocalSpMV G L_row L_col x r).a i =
      seqSpMVRowLoop (SeqMat.ofCSR (mpiLocalCSR G L_row r)) ⟨mpiAllgatherv L_col x⟩ i :=
  mpiMatSpMV_a_eq_seqSpMVRowLoop (distributeMat G L_row L_col r) x i

/-- **Verification Condition 2 (Part 1 — Local Sub-SpMV Identity)**: on every rank `r : Fin size`,
the local output vector `y` produced by `mpiLocalSpMV` on `distributeVec L_col Xa` equals
`(mpiLocalCSR G L_row r).toMatrix *ᵥ Xa` as if `x` were not distributed. -/
theorem mpiLocalSpMV_eq_toMatrix_mulVec {size M N nnz : ℕ} {R : Type*} [Semiring R]
    (G : Matrix.CSR M N nnz R) (L_row : MpiLayout size M) (L_col : MpiLayout size N)
    (Xa : Fin N → R) (r : Fin size) (i : Fin (L_row.localSize r)) :
    (mpiLocalSpMV G L_row L_col (distributeVec L_col Xa) r).a i =
      ((mpiLocalCSR G L_row r).toMatrix *ᵥ Xa) i := by
  rw [mpiLocalSpMV_a, mpiAllgatherv_distributeVec, Matrix.CSR.mulVec_eq_toMatrix_mulVec]

/-- Vector-level formulation of `mpiLocalSpMV_eq_toMatrix_mulVec`. -/
theorem mpiLocalSpMV_a_eq_toMatrix_mulVec {size M N nnz : ℕ} {R : Type*} [Semiring R]
    (G : Matrix.CSR M N nnz R) (L_row : MpiLayout size M) (L_col : MpiLayout size N)
    (Xa : Fin N → R) (r : Fin size) :
    (mpiLocalSpMV G L_row L_col (distributeVec L_col Xa) r).a =
      (mpiLocalCSR G L_row r).toMatrix *ᵥ Xa := by
  ext i; exact mpiLocalSpMV_eq_toMatrix_mulVec G L_row L_col Xa r i

/-- **Verification Condition 2 (Part 2 — Agreement with Global Sequential CSR SpMV)**: on every
rank `r` and local row `i`, `mpiLocalSpMV` evaluates to `G.mulVec Xa (L_row.globalIndex r i)`. -/
theorem mpiLocalSpMV_eq_global_mulVec {size M N nnz : ℕ} {R : Type*} [Semiring R]
    (G : Matrix.CSR M N nnz R) (L_row : MpiLayout size M) (L_col : MpiLayout size N)
    (Xa : Fin N → R) (r : Fin size) (i : Fin (L_row.localSize r)) :
    (mpiLocalSpMV G L_row L_col (distributeVec L_col Xa) r).a i =
      G.mulVec Xa (L_row.globalIndex r i) := by
  rw [mpiLocalSpMV_a, mpiAllgatherv_distributeVec, mpiLocalCSR_mulVec_apply]

/-- **Verification Condition 2 (Part 3 — Agreement with Global Dense Matrix-Vector Product)**: on
every rank `r` and local row `i`, `mpiLocalSpMV` evaluates to
`(G.toMatrix *ᵥ Xa) (L_row.globalIndex r i)`. -/
theorem mpiLocalSpMV_eq_global_toMatrix_mulVec {size M N nnz : ℕ} {R : Type*} [Semiring R]
    (G : Matrix.CSR M N nnz R) (L_row : MpiLayout size M) (L_col : MpiLayout size N)
    (Xa : Fin N → R) (r : Fin size) (i : Fin (L_row.localSize r)) :
    (mpiLocalSpMV G L_row L_col (distributeVec L_col Xa) r).a i =
      (G.toMatrix *ᵥ Xa) (L_row.globalIndex r i) := by
  rw [mpiLocalSpMV_eq_global_mulVec, Matrix.CSR.mulVec_eq_toMatrix_mulVec]

/-- On every rank `r : Fin size`, `mpiLocalSpMV` equals the `r`-th distributed slice of
`G.toMatrix *ᵥ Xa`. -/
@[simp]
theorem mpiLocalSpMV_distributeVec_eq {size M N nnz : ℕ} {R : Type*} [Semiring R]
    (G : Matrix.CSR M N nnz R) (L_row : MpiLayout size M) (L_col : MpiLayout size N)
    (Xa : Fin N → R) (r : Fin size) :
    mpiLocalSpMV G L_row L_col (distributeVec L_col Xa) r =
      distributeVec L_row (G.toMatrix *ᵥ Xa) r := by
  ext
  · rfl
  · rfl
  · exact mpiLocalSpMV_eq_global_toMatrix_mulVec G L_row L_col Xa r _

/-- **Verification Condition 2 (Part 4 — Global Reconstruction via `MPI_Allgatherv`)**: gathering
the local MPI SpMV results across all ranks recovers `G.toMatrix *ᵥ Xa`. -/
@[simp]
theorem mpiAllgatherv_mpiLocalSpMV {size M N nnz : ℕ} {R : Type*} [Semiring R]
    (G : Matrix.CSR M N nnz R) (L_row : MpiLayout size M) (L_col : MpiLayout size N)
    (Xa : Fin N → R) :
    mpiAllgatherv L_row (mpiLocalSpMV G L_row L_col (distributeVec L_col Xa)) =
      G.toMatrix *ᵥ Xa := by
  have heq : mpiLocalSpMV G L_row L_col (distributeVec L_col Xa) =
      distributeVec L_row (G.toMatrix *ᵥ Xa) :=
    funext (mpiLocalSpMV_distributeVec_eq G L_row L_col Xa)
  rw [heq, mpiAllgatherv_distributeVec]

/-- Full `mpibasic.c` SpMV kernel using `petscDefaultLayout` and the `if (N % size)`
`mpiAllgatherDispatch` branch. -/
def mpiLocalSpMVDispatch {size M N nnz : ℕ} {R : Type*} [Semiring R] (hsize : 0 < size)
    (G : Matrix.CSR M N nnz R)
    (x : ∀ r : Fin size, MpiVec size (petscDefaultLayout size N hsize) r R)
    (r : Fin size) : MpiVec size (petscDefaultLayout size M hsize) r R where
  a := (seqSpMV (SeqMat.ofCSR (mpiLocalCSR G (petscDefaultLayout size M hsize) r))
    ⟨mpiAllgatherDispatch hsize x⟩).a

/-- `mpiLocalSpMVDispatch` coincides identically with `mpiLocalSpMV` on `petscDefaultLayout`. -/
@[simp]
theorem mpiLocalSpMVDispatch_eq_mpiLocalSpMV {size M N nnz : ℕ} {R : Type*} [Semiring R]
    (hsize : 0 < size) (G : Matrix.CSR M N nnz R)
    (x : ∀ r : Fin size, MpiVec size (petscDefaultLayout size N hsize) r R) (r : Fin size) :
    mpiLocalSpMVDispatch hsize G x r =
      mpiLocalSpMV G (petscDefaultLayout size M hsize) (petscDefaultLayout size N hsize) x r := by
  ext
  · rfl
  · rfl
  · simp only [mpiLocalSpMVDispatch, mpiAllgatherDispatch_eq_mpiAllgatherv]
    rfl

/-! ### 4. Distributed Squared-Error Reduction (`MPI_Allreduce`) & Exit Code -/

/-- Partial squared error norm `∑ i, (y_r.a i - z_r.a i) * (y_r.a i - z_r.a i)` computed locally
on MPI rank `r : Fin size`. -/
def mpiLocalNormSq {size M : ℕ} {R : Type*} [Ring R] {L_row : MpiLayout size M} {r : Fin size}
    (y_r z_r : MpiVec size L_row r R) : R :=
  ∑ i : Fin (L_row.localSize r), (y_r.a i - z_r.a i) * (y_r.a i - z_r.a i)

/-- Definitional unfolding of `mpiLocalNormSq`. -/
theorem mpiLocalNormSq_def {size M : ℕ} {R : Type*} [Ring R] {L_row : MpiLayout size M}
    {r : Fin size} (y_r z_r : MpiVec size L_row r R) :
    mpiLocalNormSq y_r z_r =
      ∑ i : Fin (L_row.localSize r), (y_r.a i - z_r.a i) * (y_r.a i - z_r.a i) := rfl

/-- Global `MPI_Allreduce` with `MPI_SUM` of the partial squared error norms across all ranks. -/
def mpiAllreduceNormSq {size M : ℕ} {R : Type*} [Ring R] {L_row : MpiLayout size M}
    (y z : ∀ r : Fin size, MpiVec size L_row r R) : R :=
  ∑ r : Fin size, mpiLocalNormSq (y r) (z r)

/-- Definitional unfolding of `mpiAllreduceNormSq`. -/
theorem mpiAllreduceNormSq_def {size M : ℕ} {R : Type*} [Ring R] {L_row : MpiLayout size M}
    (y z : ∀ r : Fin size, MpiVec size L_row r R) :
    mpiAllreduceNormSq y z = ∑ r : Fin size, mpiLocalNormSq (y r) (z r) := rfl

/-- `mpiAllreduceNormSq y z` equals the global sum of squared differences of the gathered vectors
`mpiAllgatherv L_row y` and `mpiAllgatherv L_row z`. -/
theorem mpiAllreduceNormSq_eq_sum_mpiAllgatherv {size M : ℕ} {R : Type*} [Ring R]
    {L_row : MpiLayout size M} (y z : ∀ r : Fin size, MpiVec size L_row r R) :
    mpiAllreduceNormSq y z =
      ∑ I : Fin M,
        (mpiAllgatherv L_row y I - mpiAllgatherv L_row z I) *
          (mpiAllgatherv L_row y I - mpiAllgatherv L_row z I) := by
  rw [mpiAllreduceNormSq_def]
  simp_rw [mpiLocalNormSq_def, ← mpiAllgatherv_globalIndex]
  have hbij := Equiv.sum_comp L_row.sigmaEquivFin (fun I : Fin M ↦
    (mpiAllgatherv L_row y I - mpiAllgatherv L_row z I) *
      (mpiAllgatherv L_row y I - mpiAllgatherv L_row z I))
  rw [Fintype.sum_sigma] at hbij
  exact hbij

/-- **`MPI_Allreduce` Squared-Error Partition Identity**: the `MPI_Allreduce` sum of local
squared errors equals the global sequential squared error `squaredErrorNorm ⟨Ya⟩ ⟨Za⟩`. -/
@[simp]
theorem mpiAllreduceNormSq_distributeVec {size M : ℕ} {R : Type*} [Ring R]
    (L_row : MpiLayout size M) (Ya Za : Fin M → R) :
    mpiAllreduceNormSq (distributeVec L_row Ya) (distributeVec L_row Za) =
      squaredErrorNorm ⟨Ya⟩ ⟨Za⟩ := by
  rw [mpiAllreduceNormSq_eq_sum_mpiAllgatherv, mpiAllgatherv_distributeVec,
    mpiAllgatherv_distributeVec, squaredErrorNorm_def]

/-- **End-to-End MPI SpMV Verification Theorem**: when `Za = G.toMatrix *ᵥ Xa`, the
`MPI_Allreduce` squared-error norm vanishes identically. -/
@[simp]
theorem mpiAllreduceNormSq_mpiLocalSpMV_eq_zero {size M N nnz : ℕ} {R : Type*} [Ring R]
    (G : Matrix.CSR M N nnz R) (L_row : MpiLayout size M) (L_col : MpiLayout size N)
    (Xa : Fin N → R) (Za : Fin M → R) (hZa : Za = G.toMatrix *ᵥ Xa) :
    mpiAllreduceNormSq
      (mpiLocalSpMV G L_row L_col (distributeVec L_col Xa))
      (distributeVec L_row Za) = 0 := by
  subst hZa
  rw [mpiAllreduceNormSq_eq_sum_mpiAllgatherv, mpiAllgatherv_mpiLocalSpMV,
    mpiAllgatherv_distributeVec]
  simp

/-- Rank-0 verification exit code of `mpibasic.c` (lines 447–455): returns `1` if
`mpiAllreduceNormSq y z > tol` and `0` otherwise. -/
def mpiVerifyExitCode {size M : ℕ} {R : Type*} [Ring R] [LinearOrder R]
    [DecidableRel ((· < ·) : R → R → Prop)] {L_row : MpiLayout size M}
    (tol : R) (y z : ∀ r : Fin size, MpiVec size L_row r R) : ℕ :=
  if tol < mpiAllreduceNormSq y z then 1 else 0

/-- Definitional unfolding of `mpiVerifyExitCode`. -/
theorem mpiVerifyExitCode_def {size M : ℕ} {R : Type*} [Ring R] [LinearOrder R]
    [DecidableRel ((· < ·) : R → R → Prop)] {L_row : MpiLayout size M}
    (tol : R) (y z : ∀ r : Fin size, MpiVec size L_row r R) :
    mpiVerifyExitCode tol y z = if tol < mpiAllreduceNormSq y z then 1 else 0 := rfl

/-- `mpiVerifyExitCode tol y z = 0` if and only if `mpiAllreduceNormSq y z ≤ tol`. -/
@[simp]
theorem mpiVerifyExitCode_eq_zero_iff {size M : ℕ} {R : Type*} [Ring R] [LinearOrder R]
    [DecidableRel ((· < ·) : R → R → Prop)] {L_row : MpiLayout size M}
    (tol : R) (y z : ∀ r : Fin size, MpiVec size L_row r R) :
    mpiVerifyExitCode tol y z = 0 ↔ mpiAllreduceNormSq y z ≤ tol := by
  rw [mpiVerifyExitCode_def]
  split_ifs with h
  · exact ⟨fun h10 ↦ by contradiction, fun hle ↦ (not_le_of_gt h hle).elim⟩
  · exact ⟨fun _ ↦ not_lt.mp h, fun _ ↦ rfl⟩

/-- `mpiVerifyExitCode tol y z = 1` if and only if `tol < mpiAllreduceNormSq y z`. -/
@[simp]
theorem mpiVerifyExitCode_eq_one_iff {size M : ℕ} {R : Type*} [Ring R] [LinearOrder R]
    [DecidableRel ((· < ·) : R → R → Prop)] {L_row : MpiLayout size M}
    (tol : R) (y z : ∀ r : Fin size, MpiVec size L_row r R) :
    mpiVerifyExitCode tol y z = 1 ↔ tol < mpiAllreduceNormSq y z := by
  rw [mpiVerifyExitCode_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h01 ↦ by contradiction, fun hlt ↦ (h hlt).elim⟩

/-- For any nonnegative tolerance `0 ≤ tol` (such as `1e-6` in `mpibasic.c` line 448), when
`Za = G.toMatrix *ᵥ Xa`, `mpiVerifyExitCode` returns exit code `0`. -/
theorem mpiVerifyExitCode_mpiLocalSpMV_eq_zero {size M N nnz : ℕ} {R : Type*} [Ring R]
    [LinearOrder R] [DecidableRel ((· < ·) : R → R → Prop)]
    (G : Matrix.CSR M N nnz R) (L_row : MpiLayout size M) (L_col : MpiLayout size N)
    (Xa : Fin N → R) (Za : Fin M → R) {tol : R} (htol : 0 ≤ tol)
    (hZa : Za = G.toMatrix *ᵥ Xa) :
    mpiVerifyExitCode tol
      (mpiLocalSpMV G L_row L_col (distributeVec L_col Xa))
      (distributeVec L_row Za) = 0 := by
  rw [mpiVerifyExitCode_eq_zero_iff,
    mpiAllreduceNormSq_mpiLocalSpMV_eq_zero G L_row L_col Xa Za hZa]
  exact htol

/-! ### 5. Concrete 3-Rank MPI Distributed CSR SpMV Witness -/

/-- Concrete 3-rank MPI CSR SpMV witness for a `4 × 5` matrix with `5` nonzeros distributed
across `size = 3` MPI processes under PETSc default block layouts (uneven rows `![2, 1, 1]` and
uneven columns `![2, 2, 1]`), verifying local sub-SpMV slices, `mpiAllgatherv` reconstruction,
`mpiAllreduceNormSq = 0`, and `mpiVerifyExitCode 0 = 0`. -/
theorem exists_mpi_spmv_witness_three_ranks :
    ∃ (G : Matrix.CSR 4 5 5 ℤ),
      let L_row := petscDefaultLayout 3 4 (by decide)
      let L_col := petscDefaultLayout 3 5 (by decide)
      let Xa : Fin 5 → ℤ := ![1, 2, 3, 4, 5]
      let Za : Fin 4 → ℤ := ![14, 12, 5, 10]
      G.IsStrict ∧
      G.IsRowSorted ∧
      (∀ r : Fin 3, L_row.localSize r = (![2, 1, 1] : Fin 3 → ℕ) r) ∧
      (∀ r : Fin 3, L_col.localSize r = (![2, 2, 1] : Fin 3 → ℕ) r) ∧
      (∀ r : Fin 3, L_row.exscanOffset r = (![0, 2, 3] : Fin 3 → ℕ) r) ∧
      (∀ r : Fin 3, L_col.exscanOffset r = (![0, 2, 4] : Fin 3 → ℕ) r) ∧
      (∀ r : Fin 3, mpiLocalNnz G L_row r = (![3, 1, 1] : Fin 3 → ℕ) r) ∧
      mpiAllgatherv L_row (mpiLocalSpMV G L_row L_col (distributeVec L_col Xa)) = Za ∧
      mpiAllreduceNormSq
        (mpiLocalSpMV G L_row L_col (distributeVec L_col Xa))
        (distributeVec L_row Za) = 0 ∧
      mpiVerifyExitCode 0
        (mpiLocalSpMV G L_row L_col (distributeVec L_col Xa))
        (distributeVec L_row Za) = 0 := by
  let G : Matrix.CSR 4 5 5 ℤ :=
    { rowptr := ![0, 2, 3, 4, 5]
      colids := ![0, 3, 2, 4, 1]
      values := ![2, 3, 4, 1, 5]
      rowptr_zero := rfl
      rowptr_last := rfl
      rowptr_mono := fun a b hab ↦ by revert a b hab; decide
      colids_nodup_per_row := fun r i j hi₁ hi₂ hj₁ hj₂ hcol ↦ by
        revert r i j hi₁ hi₂ hj₁ hj₂ hcol; decide }
  let L_row := petscDefaultLayout 3 4 (by decide)
  let L_col := petscDefaultLayout 3 5 (by decide)
  let Xa : Fin 5 → ℤ := ![1, 2, 3, 4, 5]
  let Za : Fin 4 → ℤ := ![14, 12, 5, 10]
  have hZa : Za = G.toMatrix *ᵥ Xa := by
    rw [← G.mulVec_eq_toMatrix_mulVec]; ext r; revert r; decide
  refine ⟨G, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> decide
  · intro r i j hi₁ hij hj₂; revert r i j hi₁ hij hj₂; decide
  · intro r; fin_cases r <;> rfl
  · intro r; fin_cases r <;> rfl
  · intro r; fin_cases r <;> decide
  · intro r; fin_cases r <;> decide
  · intro r; fin_cases r <;> decide
  · rw [mpiAllgatherv_mpiLocalSpMV]; exact hZa.symm
  · exact mpiAllreduceNormSq_mpiLocalSpMV_eq_zero G L_row L_col Xa Za hZa
  · exact mpiVerifyExitCode_mpiLocalSpMV_eq_zero G L_row L_col Xa Za le_rfl hZa

end Papers.arxiv_2510_13427
