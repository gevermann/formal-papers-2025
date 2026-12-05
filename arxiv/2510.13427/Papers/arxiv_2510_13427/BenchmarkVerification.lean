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

public import Mathlib.Algebra.Order.Field.Rat
public import Papers.arxiv_2510_13427.BenchmarkData
public import Papers.arxiv_2510_13427.MpiSpMV

/-!
# End-to-End Verification of the `32 × 36` CSR SpMV Benchmark (`seq.c` and `mpibasic.c`)

End-to-end formal verification of both C implementations (`seq.c` in Appendix A and `mpibasic.c`
in Appendix B) on the concrete `32 × 36` CSR dataset (`M = 32`, `N = 36`, `NNZ = 50`,
`Gi[32] = 49`) from Junchao Zhang, *Verification Challenges in Sparse Matrix Vector Multiplication
in High Performance Computing: Part I* (`arXiv:2510.13427v1`, EPTCS 432, 2025, pp. 98–105):

1. **Sequential Verification (`seq.c`, lines 282–322)**:
   - Exact SpMV verification `seqSpMV benchmarkSeqMat benchmarkVecX = benchmarkVecZ`,
     imperative loop verification `seqSpMVRowLoop`, dense product identity
     `benchmarkSeqMat.toMatrix *ᵥ benchmarkXa = benchmarkZa`, ring-polymorphic lifts over any
     ring `R`, squared error norm vanishing, and exit code `0` at `tol = 1e-6` over `ℚ`.
2. **MPI Verification for Arbitrary Communicator Size `size > 0` (`mpibasic.c`, lines 363–456)**:
   - Verification Condition 1 ($\sum_r m_r = 32$, $\sum_r n_r = 36$, $\sum_r \mathrm{nnz}_r = 49$),
     `mpiLocalRowPtr` vs `mpiLocalRowPtrRec`, `mpiDispRec` vs `exscanOffset`,
     `mpiAllgatherDispatch` (`if (N % size)`), Verification Condition 2 over `ℤ` and over any ring
     `R`, `MPI_Allreduce` squared-error norm vanishing, and rank-0 exit code `0` at `tol = 1e-6`
     over `ℚ` (`mpiVerifyExitCode_benchmark_one_e_minus_six`).
3. **Concrete 3-Rank (Even Columns) and 5-Rank (Uneven Columns) Instantiations**:
   - Concrete `size = 3` execution of `mpibasic.c` (illustrating the 3-rank partitioning described
     in Figure 3's caption, with `36 % 3 = 0` taking the `MPI_Allgather` branch; `figs/MPICSR.pdf`
     itself is omitted from the staged arXiv source bundle) and concrete `size = 5` execution
     (`36 % 5 = 1 ≠ 0` taking the `MPI_Allgatherv` branch).

## Main declarations

- **Sequential verification (`seq.c`)**:
  `Papers.arxiv_2510_13427.seqSpMVRowLoop_benchmarkSeqMat_eq_benchmarkZa`,
  `Papers.arxiv_2510_13427.seqSpMV_benchmarkSeqMat_eq_benchmarkVecZ`,
  `Papers.arxiv_2510_13427.benchmarkSeqMat_toMatrix_mulVec_eq_benchmarkZa`,
  `Papers.arxiv_2510_13427.benchmarkSeqMatRing_toMatrix_mulVec_eq_benchmarkZaRing`,
  `Papers.arxiv_2510_13427.squaredErrorNorm_benchmark_eq_zero`,
  `Papers.arxiv_2510_13427.seqVerifyExitCode_benchmarkRing_eq_zero`,
  `Papers.arxiv_2510_13427.seqVerifyExitCode_benchmark_one_e_minus_six`.
- **MPI verification (`mpibasic.c`)**:
  `Papers.arxiv_2510_13427.rowLayout`,
  `Papers.arxiv_2510_13427.colLayout`,
  `Papers.arxiv_2510_13427.sum_rowLayout_localSize`,
  `Papers.arxiv_2510_13427.sum_colLayout_localSize`,
  `Papers.arxiv_2510_13427.sum_benchmarkCSR_mpiLocalNnz`,
  `Papers.arxiv_2510_13427.mpiAllgatherDispatch_benchmarkXa`,
  `Papers.arxiv_2510_13427.mpiLocalSpMV_benchmarkCSR_eq_distributeVec_benchmarkZa`,
  `Papers.arxiv_2510_13427.mpiLocalSpMVDispatch_benchmarkCSR_eq_distributeVec_benchmarkZa`,
  `Papers.arxiv_2510_13427.mpiAllreduceNormSq_benchmarkCSR_eq_zero`,
  `Papers.arxiv_2510_13427.mpiVerifyExitCode_benchmark_one_e_minus_six`,
  `Papers.arxiv_2510_13427.three_rank_benchmark_row_layout`,
  `Papers.arxiv_2510_13427.three_rank_benchmark_col_layout`,
  `Papers.arxiv_2510_13427.three_rank_benchmark_rank0_verification`,
  `Papers.arxiv_2510_13427.three_rank_benchmark_rank1_verification`,
  `Papers.arxiv_2510_13427.three_rank_benchmark_rank2_verification`,
  `Papers.arxiv_2510_13427.five_rank_uneven_mpi_verification`.

## Source correspondence

- `main.tex`:
  - Section 3 & Appendix A (`seq.c`, lines 282–322): `seqSpMV_benchmarkSeqMat_eq_benchmarkVecZ`,
    `seqSpMVRowLoop_benchmarkSeqMat_eq_benchmarkZa`,
    `benchmarkSeqMatRing_toMatrix_mulVec_eq_benchmarkZaRing`,
    `squaredErrorNorm_benchmark_eq_zero`, `seqVerifyExitCode_benchmark_one_e_minus_six`.
  - Section 4 & Appendix B (`mpibasic.c`, lines 363–456): `rowLayout`, `colLayout`,
    `sum_rowLayout_localSize`, `sum_colLayout_localSize`, `mpiAllgatherDispatch_benchmarkXa`,
    `mpiLocalSpMV_benchmarkCSR_eq_distributeVec_benchmarkZa`,
    `mpiAllreduceNormSq_benchmarkCSR_eq_zero`, `mpiVerifyExitCode_benchmark_one_e_minus_six`,
    `three_rank_benchmark_*`, `five_rank_uneven_mpi_verification`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_13427

open Matrix

/-! ### 1. End-to-End Verification of Appendix A (`seq.c` lines 282–322) -/

/-- For every row `r : Fin 32`, the imperative `List.foldl` row loop `seqSpMVRowLoop` on
`benchmarkSeqMat` and `benchmarkVecX` evaluates to `benchmarkZa r`. -/
theorem seqSpMVRowLoop_benchmarkSeqMat_eq_benchmarkZa (r : Fin 32) :
    seqSpMVRowLoop benchmarkSeqMat benchmarkVecX r = benchmarkZa r := by
  revert r; decide

/-- **Appendix A Sequential SpMV Verification (`seq.c` lines 307–310)**: the sequential CSR SpMV
kernel `seqSpMV benchmarkSeqMat benchmarkVecX` computes `benchmarkVecZ` identically. -/
@[simp]
theorem seqSpMV_benchmarkSeqMat_eq_benchmarkVecZ :
    seqSpMV benchmarkSeqMat benchmarkVecX = benchmarkVecZ := by
  ext r
  rw [seqSpMV_apply, ← seqSpMVRowLoop_eq_seqSpMVRow]
  exact seqSpMVRowLoop_benchmarkSeqMat_eq_benchmarkZa r

/-- Dense matrix-vector product verification on the `32 × 36` benchmark:
`benchmarkSeqMat.toMatrix *ᵥ benchmarkXa = benchmarkZa`. -/
@[simp]
theorem benchmarkSeqMat_toMatrix_mulVec_eq_benchmarkZa :
    benchmarkSeqMat.toMatrix *ᵥ benchmarkXa = benchmarkZa := by
  change benchmarkSeqMat.toMatrix *ᵥ benchmarkVecX.a = benchmarkVecZ.a
  rw [← seqSpMV_eq_toMatrix_mulVec, seqSpMV_benchmarkSeqMat_eq_benchmarkVecZ]

/-- `benchmarkCSR.mulVec benchmarkXa` evaluates to `benchmarkZa`. -/
theorem benchmarkCSR_mulVec_eq_benchmarkZa :
    benchmarkCSR.mulVec benchmarkXa = benchmarkZa := by
  change (seqSpMV benchmarkSeqMat benchmarkVecX).a = benchmarkZa
  rw [seqSpMV_benchmarkSeqMat_eq_benchmarkVecZ]
  rfl

/-- `benchmarkCSR.toMatrix *ᵥ benchmarkXa` evaluates to `benchmarkZa`. -/
@[simp]
theorem benchmarkCSR_toMatrix_mulVec_eq_benchmarkZa :
    benchmarkCSR.toMatrix *ᵥ benchmarkXa = benchmarkZa :=
  benchmarkSeqMat_toMatrix_mulVec_eq_benchmarkZa

/-- Over any ring `R`, `seqSpMV` on `benchmarkSeqMatRing R` and `benchmarkVecXRing R` evaluates to
`(benchmarkZa r : R)` on every row `r : Fin 32`. -/
theorem seqSpMVRow_benchmarkSeqMatRing_eq_cast (R : Type*) [Ring R] (r : Fin 32) :
    seqSpMVRow (benchmarkSeqMatRing R) (benchmarkVecXRing R) r = (benchmarkZa r : R) := by
  have hint : seqSpMVRow benchmarkSeqMat benchmarkVecX r = benchmarkZa r :=
    congrFun (congrArg SeqVec.a seqSpMV_benchmarkSeqMat_eq_benchmarkVecZ) r
  rw [← hint, seqSpMVRow_def, seqSpMVRow_def]
  change ∑ p ∈ benchmarkCSR.rowSlice r,
      (benchmarkGa ⟨p.val, lt_of_lt_of_le p.isLt benchmarkSeqMat.i_last⟩ : R) *
        (benchmarkXa (benchmarkGj ⟨p.val, lt_of_lt_of_le p.isLt benchmarkSeqMat.i_last⟩) : R) =
    ((∑ p ∈ benchmarkCSR.rowSlice r,
      benchmarkGa ⟨p.val, lt_of_lt_of_le p.isLt benchmarkSeqMat.i_last⟩ *
        benchmarkXa (benchmarkGj ⟨p.val, lt_of_lt_of_le p.isLt benchmarkSeqMat.i_last⟩) : ℤ) : R)
  push_cast
  rfl

/-- Over any ring `R`, `seqSpMV (benchmarkSeqMatRing R) (benchmarkVecXRing R) =
benchmarkVecZRing R`. -/
@[simp]
theorem seqSpMV_benchmarkSeqMatRing_eq_benchmarkVecZRing (R : Type*) [Ring R] :
    seqSpMV (benchmarkSeqMatRing R) (benchmarkVecXRing R) = benchmarkVecZRing R := by
  ext r
  exact seqSpMVRow_benchmarkSeqMatRing_eq_cast R r

/-- Over any ring `R`, the dense matrix-vector product `(benchmarkSeqMatRing R).toMatrix *ᵥ
(benchmarkXaRing R)` equals `benchmarkZaRing R`. -/
@[simp]
theorem benchmarkSeqMatRing_toMatrix_mulVec_eq_benchmarkZaRing (R : Type*) [Ring R] :
    (benchmarkSeqMatRing R).toMatrix *ᵥ benchmarkXaRing R = benchmarkZaRing R := by
  change (benchmarkSeqMatRing R).toMatrix *ᵥ (benchmarkVecXRing R).a = (benchmarkVecZRing R).a
  rw [← seqSpMV_eq_toMatrix_mulVec, seqSpMV_benchmarkSeqMatRing_eq_benchmarkVecZRing]

/-- Over any ring `R`, `(benchmarkCSRRing R).toMatrix *ᵥ benchmarkXaRing R = benchmarkZaRing R`. -/
@[simp]
theorem benchmarkCSRRing_toMatrix_mulVec_eq_benchmarkZaRing (R : Type*) [Ring R] :
    (benchmarkCSRRing R).toMatrix *ᵥ benchmarkXaRing R = benchmarkZaRing R :=
  benchmarkSeqMatRing_toMatrix_mulVec_eq_benchmarkZaRing R

/-- **Appendix A Squared Error Norm Verification (`seq.c` line 313)**: the squared 2-norm error
vanishes identically. -/
theorem squaredErrorNorm_benchmark_eq_zero :
    squaredErrorNorm (seqSpMV benchmarkSeqMat benchmarkVecX) benchmarkVecZ = 0 := by
  rw [seqSpMV_benchmarkSeqMat_eq_benchmarkVecZ, squaredErrorNorm_self]

/-- Over any ring `R`, the squared 2-norm error on the `32 × 36` benchmark is zero. -/
theorem squaredErrorNorm_benchmarkRing_eq_zero (R : Type*) [Ring R] :
    squaredErrorNorm (seqSpMV (benchmarkSeqMatRing R) (benchmarkVecXRing R))
      (benchmarkVecZRing R) = 0 := by
  rw [seqSpMV_benchmarkSeqMatRing_eq_benchmarkVecZRing, squaredErrorNorm_self]

/-- **Appendix A Exit-Code Verification (`seq.c` lines 315–321)**: over any linearly ordered ring
`R` and tolerance `0 ≤ tol`, `seqVerifyExitCode` returns `0`. -/
theorem seqVerifyExitCode_benchmarkRing_eq_zero (R : Type*) [Ring R] [LinearOrder R]
    [DecidableRel ((· < ·) : R → R → Prop)] {tol : R} (htol : 0 ≤ tol) :
    seqVerifyExitCode tol (seqSpMV (benchmarkSeqMatRing R) (benchmarkVecXRing R))
      (benchmarkVecZRing R) = 0 := by
  rw [seqVerifyExitCode_eq_zero_iff, squaredErrorNorm_benchmarkRing_eq_zero]
  exact htol

/-- Concrete specialization of `seqVerifyExitCode_benchmarkRing_eq_zero` to `tol = 1e-6` over `ℚ`
(`seq.c` line 315: `if (norm > 1e-6)`). -/
theorem seqVerifyExitCode_benchmark_one_e_minus_six :
    seqVerifyExitCode ((1 : ℚ) / 1000000)
      (seqSpMV (benchmarkSeqMatRing ℚ) (benchmarkVecXRing ℚ))
      (benchmarkVecZRing ℚ) = 0 :=
  seqVerifyExitCode_benchmarkRing_eq_zero ℚ (by norm_num)

/-! ### 2. End-to-End Verification of Appendix B (`mpibasic.c`) for Arbitrary Size -/

/-- PETSc default row layout `m = 32 / size + (32 % size > rank ? 1 : 0)` (`mpibasic.c`
line 377). -/
def rowLayout (size : ℕ) (hsize : 0 < size) : MpiLayout size 32 :=
  petscDefaultLayout size 32 hsize

/-- PETSc default column layout `n = 36 / size + (36 % size > rank ? 1 : 0)` (`mpibasic.c`
line 378). -/
def colLayout (size : ℕ) (hsize : 0 < size) : MpiLayout size 36 :=
  petscDefaultLayout size 36 hsize

@[simp]
theorem rowLayout_localSize (size : ℕ) (hsize : 0 < size) (r : Fin size) :
    (rowLayout size hsize).localSize r = petscBlockSize 32 size r.val := rfl

@[simp]
theorem colLayout_localSize (size : ℕ) (hsize : 0 < size) (r : Fin size) :
    (colLayout size hsize).localSize r = petscBlockSize 36 size r.val := rfl

/-- **Verification Condition 1 (Row Layout Conservation on the `32 × 36` Benchmark)**:
`∑ r, m_r = 32` for every communicator size `size > 0`. -/
theorem sum_rowLayout_localSize (size : ℕ) (hsize : 0 < size) :
    ∑ r : Fin size, (rowLayout size hsize).localSize r = 32 :=
  (rowLayout size hsize).sum_localSize

/-- **Verification Condition 1 (Column Layout Conservation on the `32 × 36` Benchmark)**:
`∑ r, n_r = 36` for every communicator size `size > 0`. -/
theorem sum_colLayout_localSize (size : ℕ) (hsize : 0 < size) :
    ∑ r : Fin size, (colLayout size hsize).localSize r = 36 :=
  (colLayout size hsize).sum_localSize

/-- **Global Nonzero Conservation on the `32 × 36` Benchmark**: `∑ r, localNnz_r = 49`. -/
theorem sum_benchmarkCSR_mpiLocalNnz (size : ℕ) (hsize : 0 < size) :
    ∑ r : Fin size, mpiLocalNnz benchmarkCSR (rowLayout size hsize) r = 49 :=
  sum_mpiLocalNnz_eq benchmarkCSR (rowLayout size hsize)

/-- The recursive `for`-loop `mpiLocalRowPtrRec` (`mpibasic.c` lines 394–395) computes
`mpiLocalRowPtr benchmarkCSR` for every `size > 0` and rank `r`. -/
theorem mpiLocalRowPtr_benchmarkCSR_eq_rec (size : ℕ) (hsize : 0 < size) (r : Fin size)
    (i : Fin ((rowLayout size hsize).localSize r + 1)) :
    mpiLocalRowPtr benchmarkCSR (rowLayout size hsize) r i =
      mpiLocalRowPtrRec benchmarkGi (rowLayout size hsize) r i.val :=
  mpiLocalRowPtr_eq_rec benchmarkCSR (rowLayout size hsize) r i

/-- The recursive displacement loop `mpiDispRec` (`mpibasic.c` lines 423–424) computes
`(colLayout size hsize).exscanOffset r` on every rank `r`. -/
theorem mpiDispRec_colLayout_eq_exscanOffset (size : ℕ) (hsize : 0 < size) (r : Fin size) :
    mpiDispRec (colLayout size hsize) r.val = (colLayout size hsize).exscanOffset r :=
  mpiDispRec_eq_exscanOffset (colLayout size hsize) r

/-- The column layout `colLayout size hsize` is evenly distributed iff `36 % size = 0`. -/
@[simp]
theorem isEven_colLayout_iff (size : ℕ) (hsize : 0 < size) :
    (colLayout size hsize).IsEven ↔ 36 % size = 0 :=
  MpiLayout.isEven_petscDefaultLayout_iff size 36 hsize

/-- `MPI_Allgatherv` reconstructs `benchmarkXa` for every `size > 0`. -/
theorem mpiAllgatherv_benchmarkXa (size : ℕ) (hsize : 0 < size) :
    mpiAllgatherv (colLayout size hsize)
      (distributeVec (colLayout size hsize) benchmarkXa) = benchmarkXa :=
  mpiAllgatherv_distributeVec (colLayout size hsize) benchmarkXa

/-- When `36 % size = 0`, `MPI_Allgather` (`mpiAllgatherEven`) reconstructs `benchmarkXa`. -/
@[simp]
theorem mpiAllgatherEven_benchmarkXa (size : ℕ) (hsize : 0 < size) (hmod : 36 % size = 0) :
    mpiAllgatherEven hsize hmod
      (distributeVec (colLayout size hsize) benchmarkXa) = benchmarkXa :=
  mpiAllgatherEven_distributeVec hsize hmod benchmarkXa

/-- The exact `if (N % size)` gather dispatch (`mpibasic.c` lines 417–431) reconstructs
`benchmarkXa` for every `size > 0`. -/
theorem mpiAllgatherDispatch_benchmarkXa (size : ℕ) (hsize : 0 < size) :
    mpiAllgatherDispatch hsize
      (distributeVec (colLayout size hsize) benchmarkXa) = benchmarkXa :=
  mpiAllgatherDispatch_distributeVec hsize benchmarkXa

/-- **Verification Condition 2 on the `32 × 36` Benchmark (Local Submatrix Product Form)**: on
every rank `r`, the local MPI SpMV output equals the local submatrix product with full
`benchmarkXa`. -/
theorem mpiLocalSpMV_benchmarkCSR_a_eq_toMatrix_mulVec (size : ℕ) (hsize : 0 < size)
    (r : Fin size) :
    (mpiLocalSpMV benchmarkCSR (rowLayout size hsize) (colLayout size hsize)
      (distributeVec (colLayout size hsize) benchmarkXa) r).a =
      (mpiLocalCSR benchmarkCSR (rowLayout size hsize) r).toMatrix *ᵥ benchmarkXa :=
  mpiLocalSpMV_a_eq_toMatrix_mulVec benchmarkCSR (rowLayout size hsize) (colLayout size hsize)
    benchmarkXa r

/-- **Verification Condition 2 on the `32 × 36` Benchmark (Exact Slice Agreement with `Za`)**. -/
theorem mpiLocalSpMV_benchmarkCSR_eq_distributeVec_benchmarkZa (size : ℕ) (hsize : 0 < size)
    (r : Fin size) :
    mpiLocalSpMV benchmarkCSR (rowLayout size hsize) (colLayout size hsize)
      (distributeVec (colLayout size hsize) benchmarkXa) r =
      distributeVec (rowLayout size hsize) benchmarkZa r := by
  rw [mpiLocalSpMV_distributeVec_eq, benchmarkCSR_toMatrix_mulVec_eq_benchmarkZa]

/-- Entrywise Verification Condition 2 on the `32 × 36` benchmark. -/
theorem mpiLocalSpMV_benchmarkCSR_apply (size : ℕ) (hsize : 0 < size) (r : Fin size)
    (i : Fin ((rowLayout size hsize).localSize r)) :
    (mpiLocalSpMV benchmarkCSR (rowLayout size hsize) (colLayout size hsize)
      (distributeVec (colLayout size hsize) benchmarkXa) r).a i =
      benchmarkZa ((rowLayout size hsize).globalIndex r i) := by
  rw [mpiLocalSpMV_benchmarkCSR_eq_distributeVec_benchmarkZa, distributeVec_a]

/-- Verification Condition 2 for `mpiLocalSpMVDispatch` (including the `if (N % size)` branch). -/
theorem mpiLocalSpMVDispatch_benchmarkCSR_eq_distributeVec_benchmarkZa (size : ℕ)
    (hsize : 0 < size) (r : Fin size) :
    mpiLocalSpMVDispatch hsize benchmarkCSR
      (distributeVec (colLayout size hsize) benchmarkXa) r =
      distributeVec (rowLayout size hsize) benchmarkZa r :=
  (mpiLocalSpMVDispatch_eq_mpiLocalSpMV hsize benchmarkCSR
      (distributeVec (colLayout size hsize) benchmarkXa) r).trans
    (mpiLocalSpMV_benchmarkCSR_eq_distributeVec_benchmarkZa size hsize r)

/-- Gathering the local MPI SpMV outputs across all ranks recovers `benchmarkZa`. -/
theorem mpiAllgatherv_mpiLocalSpMV_benchmarkCSR (size : ℕ) (hsize : 0 < size) :
    mpiAllgatherv (rowLayout size hsize)
      (mpiLocalSpMV benchmarkCSR (rowLayout size hsize) (colLayout size hsize)
        (distributeVec (colLayout size hsize) benchmarkXa)) = benchmarkZa := by
  rw [mpiAllgatherv_mpiLocalSpMV, benchmarkCSR_toMatrix_mulVec_eq_benchmarkZa]

/-- Over any ring `R` and communicator size `size > 0`, `mpiLocalSpMV` on `benchmarkCSRRing R`
equals the distributed slice of `benchmarkZaRing R`. -/
theorem mpiLocalSpMV_benchmarkCSRRing_eq_distributeVec_benchmarkZaRing (R : Type*) [Ring R]
    (size : ℕ) (hsize : 0 < size) (r : Fin size) :
    mpiLocalSpMV (benchmarkCSRRing R) (rowLayout size hsize) (colLayout size hsize)
      (distributeVec (colLayout size hsize) (benchmarkXaRing R)) r =
      distributeVec (rowLayout size hsize) (benchmarkZaRing R) r := by
  rw [mpiLocalSpMV_distributeVec_eq, benchmarkCSRRing_toMatrix_mulVec_eq_benchmarkZaRing]

/-- **`MPI_Allreduce` Squared-Error Norm Verification on the `32 × 36` Benchmark (`mpibasic.c`
lines 440–441)** over `ℤ`. -/
theorem mpiAllreduceNormSq_benchmarkCSR_eq_zero (size : ℕ) (hsize : 0 < size) :
    mpiAllreduceNormSq
      (mpiLocalSpMV benchmarkCSR (rowLayout size hsize) (colLayout size hsize)
        (distributeVec (colLayout size hsize) benchmarkXa))
      (distributeVec (rowLayout size hsize) benchmarkZa) = 0 :=
  mpiAllreduceNormSq_mpiLocalSpMV_eq_zero benchmarkCSR (rowLayout size hsize)
    (colLayout size hsize) benchmarkXa benchmarkZa
    benchmarkCSR_toMatrix_mulVec_eq_benchmarkZa.symm

/-- Over any ring `R` and communicator size `size > 0`, `mpiAllreduceNormSq` vanishes on the
`32 × 36` benchmark. -/
theorem mpiAllreduceNormSq_benchmarkCSRRing_eq_zero (R : Type*) [Ring R] (size : ℕ)
    (hsize : 0 < size) :
    mpiAllreduceNormSq
      (mpiLocalSpMV (benchmarkCSRRing R) (rowLayout size hsize) (colLayout size hsize)
        (distributeVec (colLayout size hsize) (benchmarkXaRing R)))
      (distributeVec (rowLayout size hsize) (benchmarkZaRing R)) = 0 :=
  mpiAllreduceNormSq_mpiLocalSpMV_eq_zero (benchmarkCSRRing R) (rowLayout size hsize)
    (colLayout size hsize) (benchmarkXaRing R) (benchmarkZaRing R)
    (benchmarkCSRRing_toMatrix_mulVec_eq_benchmarkZaRing R).symm

/-- **Appendix B Rank-0 Exit-Code Verification (`mpibasic.c` lines 447–455)**: over any linearly
ordered ring `R`, communicator size `size > 0`, and tolerance `0 ≤ tol`, `mpiVerifyExitCode`
returns `0`. -/
theorem mpiVerifyExitCode_benchmarkRing_eq_zero (R : Type*) [Ring R] [LinearOrder R]
    [DecidableRel ((· < ·) : R → R → Prop)] (size : ℕ) (hsize : 0 < size) {tol : R}
    (htol : 0 ≤ tol) :
    mpiVerifyExitCode tol
      (mpiLocalSpMV (benchmarkCSRRing R) (rowLayout size hsize) (colLayout size hsize)
        (distributeVec (colLayout size hsize) (benchmarkXaRing R)))
      (distributeVec (rowLayout size hsize) (benchmarkZaRing R)) = 0 :=
  mpiVerifyExitCode_mpiLocalSpMV_eq_zero (benchmarkCSRRing R) (rowLayout size hsize)
    (colLayout size hsize) (benchmarkXaRing R) (benchmarkZaRing R) htol
    (benchmarkCSRRing_toMatrix_mulVec_eq_benchmarkZaRing R).symm

/-- Concrete specialization of `mpiVerifyExitCode_benchmarkRing_eq_zero` to `tol = 1e-6` over `ℚ`
for every communicator size `size > 0` (`mpibasic.c` line 448: `if (norm > 1e-6)`). -/
theorem mpiVerifyExitCode_benchmark_one_e_minus_six (size : ℕ) (hsize : 0 < size) :
    mpiVerifyExitCode ((1 : ℚ) / 1000000)
      (mpiLocalSpMV (benchmarkCSRRing ℚ) (rowLayout size hsize) (colLayout size hsize)
        (distributeVec (colLayout size hsize) (benchmarkXaRing ℚ)))
      (distributeVec (rowLayout size hsize) (benchmarkZaRing ℚ)) = 0 :=
  mpiVerifyExitCode_benchmarkRing_eq_zero ℚ size hsize (by norm_num)

/-! ### 3. Concrete 3-Rank MPI Execution (`size = 3`, Even Columns `36 % 3 = 0`) -/

/-- Exact 3-rank row layout verification for `mpibasic.c`'s `32 × 36` benchmark (`size = 3`,
illustrating the 3-rank partitioning described in Figure 3's caption; `figs/MPICSR.pdf` itself is
omitted from the staged arXiv source bundle). -/
theorem three_rank_benchmark_row_layout :
    let L_row := rowLayout 3 (by decide)
    (∀ r : Fin 3, L_row.localSize r = (![11, 11, 10] : Fin 3 → ℕ) r) ∧
    (∀ r : Fin 3, L_row.exscanOffset r = (![0, 11, 22] : Fin 3 → ℕ) r) ∧
    (∀ r : Fin 3, mpiLocalNnz benchmarkCSR L_row r = (![13, 15, 21] : Fin 3 → ℕ) r) ∧
    ∑ r : Fin 3, mpiLocalNnz benchmarkCSR L_row r = 49 := by
  refine ⟨?_, ?_, ?_, sum_benchmarkCSR_mpiLocalNnz 3 (by decide)⟩
  · intro r; revert r; decide
  · intro r; revert r; decide
  · intro r; revert r; decide

/-- Exact 3-rank column layout verification for `mpibasic.c`'s `32 × 36` benchmark (`size = 3`,
even column distribution `36 % 3 = 0` taking the `MPI_Allgather` branch). -/
theorem three_rank_benchmark_col_layout :
    let L_col := colLayout 3 (by decide)
    36 % 3 = 0 ∧
    L_col.IsEven ∧
    (∀ r : Fin 3, L_col.localSize r = (![12, 12, 12] : Fin 3 → ℕ) r) ∧
    (∀ r : Fin 3, L_col.exscanOffset r = (![0, 12, 24] : Fin 3 → ℕ) r) ∧
    mpiAllgatherEven (by decide) (by decide : 36 % 3 = 0)
      (distributeVec L_col benchmarkXa) = benchmarkXa := by
  refine ⟨rfl, (isEven_colLayout_iff 3 (by decide)).mpr rfl, ?_, ?_,
    mpiAllgatherEven_benchmarkXa 3 (by decide) rfl⟩
  · intro r; revert r; decide
  · intro r; revert r; decide

/-- Exact verification of rank `0` (`rstart = 0`, `m = 11`, `cstart = 0`, `n = 12`,
`localNnz = 13`) on `mpibasic.c`'s `32 × 36` benchmark with `size = 3`. -/
theorem three_rank_benchmark_rank0_verification :
    let L_row := rowLayout 3 (by decide)
    let L_col := colLayout 3 (by decide)
    let r0 : Fin 3 := 0
    let A0 := distributeMat benchmarkCSR L_row L_col r0
    let y0 := mpiLocalSpMV benchmarkCSR L_row L_col (distributeVec L_col benchmarkXa) r0
    A0.m = 11 ∧
    A0.n = 12 ∧
    A0.rstart = 0 ∧
    A0.cstart = 0 ∧
    mpiLocalNnz benchmarkCSR L_row r0 = 13 ∧
    (∀ i : Fin 12,
      A0.localCSR.rowptr i =
        (![0, 1, 1, 2, 6, 9, 10, 10, 11, 11, 13, 13] : Fin 12 → ℕ) i) ∧
    (∀ i : Fin 11,
      y0.a i =
        (![40, 0, 12, 113, 69, 27, 0, 45, 0, 57, 0] : Fin 11 → ℤ) i) ∧
    y0 = distributeVec L_row benchmarkZa r0 := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, ?_, ?_,
    mpiLocalSpMV_benchmarkCSR_eq_distributeVec_benchmarkZa 3 (by decide) 0⟩
  · intro i
    change mpiLocalRowPtr benchmarkCSR (rowLayout 3 (by decide)) 0 ⟨i.val, i.isLt⟩ =
      (![0, 1, 1, 2, 6, 9, 10, 10, 11, 11, 13, 13] : Fin 12 → ℕ) i
    revert i; decide
  · intro i
    exact (mpiLocalSpMV_benchmarkCSR_apply 3 (by decide) 0 ⟨i.val, i.isLt⟩).trans
      (by revert i; decide)

/-- Exact verification of rank `1` (`rstart = 11`, `m = 11`, `cstart = 12`, `n = 12`,
`localNnz = 15`) on `mpibasic.c`'s `32 × 36` benchmark with `size = 3`. -/
theorem three_rank_benchmark_rank1_verification :
    let L_row := rowLayout 3 (by decide)
    let L_col := colLayout 3 (by decide)
    let r1 : Fin 3 := 1
    let A1 := distributeMat benchmarkCSR L_row L_col r1
    let y1 := mpiLocalSpMV benchmarkCSR L_row L_col (distributeVec L_col benchmarkXa) r1
    A1.m = 11 ∧
    A1.n = 12 ∧
    A1.rstart = 11 ∧
    A1.cstart = 12 ∧
    mpiLocalNnz benchmarkCSR L_row r1 = 15 ∧
    (∀ i : Fin 12,
      A1.localCSR.rowptr i =
        (![0, 0, 3, 4, 5, 5, 6, 7, 9, 10, 14, 15] : Fin 12 → ℕ) i) ∧
    (∀ i : Fin 11,
      y1.a i =
        (![0, 73, 36, 20, 0, 14, 77, 61, 36, 95, 4] : Fin 11 → ℤ) i) ∧
    y1 = distributeVec L_row benchmarkZa r1 := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, ?_, ?_,
    mpiLocalSpMV_benchmarkCSR_eq_distributeVec_benchmarkZa 3 (by decide) 1⟩
  · intro i
    change mpiLocalRowPtr benchmarkCSR (rowLayout 3 (by decide)) 1 ⟨i.val, i.isLt⟩ =
      (![0, 0, 3, 4, 5, 5, 6, 7, 9, 10, 14, 15] : Fin 12 → ℕ) i
    revert i; decide
  · intro i
    exact (mpiLocalSpMV_benchmarkCSR_apply 3 (by decide) 1 ⟨i.val, i.isLt⟩).trans
      (by revert i; decide)

/-- Exact verification of rank `2` (`rstart = 22`, `m = 10`, `cstart = 24`, `n = 12`,
`localNnz = 21`) on `mpibasic.c`'s `32 × 36` benchmark with `size = 3`. -/
theorem three_rank_benchmark_rank2_verification :
    let L_row := rowLayout 3 (by decide)
    let L_col := colLayout 3 (by decide)
    let r2 : Fin 3 := 2
    let A2 := distributeMat benchmarkCSR L_row L_col r2
    let y2 := mpiLocalSpMV benchmarkCSR L_row L_col (distributeVec L_col benchmarkXa) r2
    A2.m = 10 ∧
    A2.n = 12 ∧
    A2.rstart = 22 ∧
    A2.cstart = 24 ∧
    mpiLocalNnz benchmarkCSR L_row r2 = 21 ∧
    (∀ i : Fin 11,
      A2.localCSR.rowptr i =
        (![0, 3, 4, 6, 9, 9, 13, 16, 16, 19, 21] : Fin 11 → ℕ) i) ∧
    (∀ i : Fin 10,
      y2.a i =
        (![68, 12, 32, 141, 0, 148, 81, 0, 63, 51] : Fin 10 → ℤ) i) ∧
    y2 = distributeVec L_row benchmarkZa r2 := by
  refine ⟨rfl, rfl, by decide, by decide, by decide, ?_, ?_,
    mpiLocalSpMV_benchmarkCSR_eq_distributeVec_benchmarkZa 3 (by decide) 2⟩
  · intro i
    change mpiLocalRowPtr benchmarkCSR (rowLayout 3 (by decide)) 2 ⟨i.val, i.isLt⟩ =
      (![0, 3, 4, 6, 9, 9, 13, 16, 16, 19, 21] : Fin 11 → ℕ) i
    revert i; decide
  · intro i
    exact (mpiLocalSpMV_benchmarkCSR_apply 3 (by decide) 2 ⟨i.val, i.isLt⟩).trans
      (by revert i; decide)

/-! ### 4. Concrete 5-Rank MPI Execution (`size = 5`, Uneven Columns `36 % 5 = 1`) -/

/-- Exact 5-rank uneven MPI execution verification for `mpibasic.c`'s `32 × 36` benchmark
(`size = 5`, `36 % 5 = 1 ≠ 0` taking the `if (N % size)` `MPI_Allgatherv` branch). -/
theorem five_rank_uneven_mpi_verification :
    let L_row := rowLayout 5 (by decide)
    let L_col := colLayout 5 (by decide)
    36 % 5 = 1 ∧
    ¬ L_col.IsEven ∧
    (∀ r : Fin 5, L_col.localSize r = (![8, 7, 7, 7, 7] : Fin 5 → ℕ) r) ∧
    (∀ r : Fin 5, mpiDispRec L_col r.val = (![0, 8, 15, 22, 29] : Fin 5 → ℕ) r) ∧
    (∀ r : Fin 5, L_row.localSize r = (![7, 7, 6, 6, 6] : Fin 5 → ℕ) r) ∧
    (∀ r : Fin 5, L_row.exscanOffset r = (![0, 7, 14, 20, 26] : Fin 5 → ℕ) r) ∧
    (∀ r : Fin 5, mpiLocalNnz benchmarkCSR L_row r = (![10, 7, 6, 14, 12] : Fin 5 → ℕ) r) ∧
    mpiAllgatherDispatch (by decide : 0 < 5) (distributeVec L_col benchmarkXa) = benchmarkXa ∧
    (∀ r : Fin 5,
      mpiLocalSpMV benchmarkCSR L_row L_col (distributeVec L_col benchmarkXa) r =
        distributeVec L_row benchmarkZa r) ∧
    mpiAllreduceNormSq
      (mpiLocalSpMV benchmarkCSR L_row L_col (distributeVec L_col benchmarkXa))
      (distributeVec L_row benchmarkZa) = 0 ∧
    mpiVerifyExitCode 0
      (mpiLocalSpMV benchmarkCSR L_row L_col (distributeVec L_col benchmarkXa))
      (distributeVec L_row benchmarkZa) = 0 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_, ?_,
    mpiAllgatherDispatch_benchmarkXa 5 (by decide),
    mpiLocalSpMV_benchmarkCSR_eq_distributeVec_benchmarkZa 5 (by decide),
    mpiAllreduceNormSq_benchmarkCSR_eq_zero 5 (by decide),
    mpiVerifyExitCode_mpiLocalSpMV_eq_zero benchmarkCSR (rowLayout 5 (by decide))
      (colLayout 5 (by decide)) benchmarkXa benchmarkZa le_rfl
      benchmarkCSR_toMatrix_mulVec_eq_benchmarkZa.symm⟩
  · rw [isEven_colLayout_iff]; decide
  · intro r; revert r; decide
  · intro r; rw [mpiDispRec_colLayout_eq_exscanOffset]; revert r; decide
  · intro r; revert r; decide
  · intro r; revert r; decide
  · intro r; revert r; decide

end Papers.arxiv_2510_13427
