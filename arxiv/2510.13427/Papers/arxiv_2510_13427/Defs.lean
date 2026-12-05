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

public import PaperLib.NumericalAnalysis.LinearAlgebra.CompressedSparseRow

/-!
# Core PETSc Sequential and MPI CSR Data Structures (`seq.c` and `mpibasic.c`)

Core data-structure definitions for the sequential and basic MPI Compressed Sparse Row (CSR)
Sparse Matrix-Vector Multiplication (SpMV) implementations from Junchao Zhang, *Verification
Challenges in Sparse Matrix Vector Multiplication in High Performance Computing: Part I*
(`arXiv:2510.13427v1`, EPTCS 432, 2025, pp. 98–105):

1. **Sequential Vector & CSR Matrix Carriers (`SeqVec`, `SeqMat`)**:
   - `SeqVec n R`: sequential PETSc vector (`VECSEQ` / `Vec` in `seq.c`), function equivalence
     `SeqVec.equivFun`, pointwise algebraic instances, reindexing `SeqVec.cast`, and shape
     conformability predicates `IsColConformable` and `IsRowConformable`.
   - `SeqMat m n nnz R`: sequential PETSc CSR matrix (`MATSEQAIJ` / `Mat` in `seq.c`) with
     allocated nonzero capacity `nnz` possibly exceeding `activeNnz := i (Fin.last m)` (as in
     `seq.c` where `Gi[32] = 49 ≤ 50 = NNZ`), bridge `toCSR : Matrix.CSR m n A.activeNnz R`,
     exact-capacity equivalence `equivCSROfExact`, and dense reconstruction `toMatrix`.
2. **MPI Block Layout & Distributed Vector/Matrix Carriers (`MpiLayout`, `MpiVec`, `MpiMat`)**:
   - `petscBlockSize total size rank`: PETSc default block formula
     `total / size + (if rank < total % size then 1 else 0)` and layout conservation
     `sum_petscBlockSize_eq` ($\sum_r m_r = M$, $\sum_r n_r = N$).
   - `MpiLayout size total`, `petscDefaultLayout`, even-distribution predicate `MpiLayout.IsEven`,
     and exclusive scan (`MPI_Exscan`) offset `MpiLayout.exscanOffset`.
   - `MpiVec` (`VECMPI`) and `MpiMat` (`MATMPIAIJ`), each carrying verified conformity proof fields
     tying local/global dimensions and `rstart`/`cstart` offsets to the row and column layouts.

## Main declarations

- **Sequential carriers**: `Papers.arxiv_2510_13427.SeqVec`,
  `Papers.arxiv_2510_13427.SeqVec.equivFun`, `Papers.arxiv_2510_13427.SeqVec.cast`,
  `Papers.arxiv_2510_13427.IsColConformable`, `Papers.arxiv_2510_13427.IsRowConformable`,
  `Papers.arxiv_2510_13427.SeqMat`, `Papers.arxiv_2510_13427.SeqMat.activeNnz`,
  `Papers.arxiv_2510_13427.SeqMat.rowNnz`, `Papers.arxiv_2510_13427.SeqMat.toCSR`,
  `Papers.arxiv_2510_13427.SeqMat.ofCSR`, `Papers.arxiv_2510_13427.SeqMat.toCSROfExact`,
  `Papers.arxiv_2510_13427.SeqMat.equivCSROfExact`, `Papers.arxiv_2510_13427.SeqMat.toMatrix`.
- **MPI layouts & distributed carriers**: `Papers.arxiv_2510_13427.petscBlockSize`,
  `Papers.arxiv_2510_13427.sum_petscBlockSize_eq`, `Papers.arxiv_2510_13427.MpiLayout`,
  `Papers.arxiv_2510_13427.petscDefaultLayout`, `Papers.arxiv_2510_13427.MpiLayout.IsEven`,
  `Papers.arxiv_2510_13427.MpiLayout.exscanOffset`, `Papers.arxiv_2510_13427.MpiVec`,
  `Papers.arxiv_2510_13427.MpiMat`.

## Source correspondence

- `main.tex`:
  - Section 1 (lines 61–67), Section 3 (Figure 2, lines 115–125), & Appendix A (`seq.c`,
    lines 269–280): `SeqVec`, `IsColConformable`, `IsRowConformable`, `SeqMat`,
    `SeqMat.activeNnz`, `SeqMat.rowNnz`, `SeqMat.toCSR`, `SeqMat.toMatrix`.
  - Section 4 (lines 159–199, Figure 3) & Appendix B (`mpibasic.c`, lines 347–386):
    `petscBlockSize`, `sum_petscBlockSize_eq`, `MpiLayout`, `petscDefaultLayout`,
    `MpiLayout.IsEven`, `MpiLayout.exscanOffset`, `MpiVec`, `MpiMat`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_13427

open Matrix

/-! ### 1. Sequential PETSc Vector (`VECSEQ`) and Conformability -/

/-- Sequential PETSc vector (`VECSEQ` / `Vec` in `seq.c`) of length `n` with value array
`a : Fin n → R`. -/
@[ext]
structure SeqVec (n : ℕ) (R : Type*) where
  /-- Contiguous array of vector entries indexed by `Fin n`. -/
  a : Fin n → R

namespace SeqVec

variable {n : ℕ} {R : Type*}

/-- Canonical equivalence between `SeqVec n R` and functions `Fin n → R`. -/
def equivFun (n : ℕ) (R : Type*) : SeqVec n R ≃ (Fin n → R) where
  toFun v := v.a
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivFun_apply (v : SeqVec n R) : equivFun n R v = v.a := rfl

@[simp]
theorem equivFun_symm_apply (f : Fin n → R) : (equivFun n R).symm f = ⟨f⟩ := rfl

instance [Zero R] : Zero (SeqVec n R) := ⟨⟨0⟩⟩

@[simp]
theorem zero_a [Zero R] : (0 : SeqVec n R).a = 0 := rfl

@[simp, grind =]
theorem zero_apply [Zero R] (i : Fin n) : (0 : SeqVec n R).a i = 0 := rfl

instance [Add R] : Add (SeqVec n R) := ⟨fun x y ↦ ⟨x.a + y.a⟩⟩

@[simp]
theorem add_a [Add R] (x y : SeqVec n R) : (x + y).a = x.a + y.a := rfl

@[simp, grind =]
theorem add_apply [Add R] (x y : SeqVec n R) (i : Fin n) :
    (x + y).a i = x.a i + y.a i := rfl

instance [Neg R] : Neg (SeqVec n R) := ⟨fun x ↦ ⟨-x.a⟩⟩

@[simp]
theorem neg_a [Neg R] (x : SeqVec n R) : (-x).a = -x.a := rfl

@[simp, grind =]
theorem neg_apply [Neg R] (x : SeqVec n R) (i : Fin n) : (-x).a i = -x.a i := rfl

instance [Sub R] : Sub (SeqVec n R) := ⟨fun x y ↦ ⟨x.a - y.a⟩⟩

@[simp]
theorem sub_a [Sub R] (x y : SeqVec n R) : (x - y).a = x.a - y.a := rfl

@[simp, grind =]
theorem sub_apply [Sub R] (x y : SeqVec n R) (i : Fin n) :
    (x - y).a i = x.a i - y.a i := rfl

instance {α : Type*} [SMul α R] : SMul α (SeqVec n R) := ⟨fun c x ↦ ⟨c • x.a⟩⟩

@[simp]
theorem smul_a {α : Type*} [SMul α R] (c : α) (x : SeqVec n R) :
    (c • x).a = c • x.a := rfl

@[simp, grind =]
theorem smul_apply {α : Type*} [SMul α R] (c : α) (x : SeqVec n R) (i : Fin n) :
    (c • x).a i = c • x.a i := rfl

instance [AddCommMonoid R] : AddCommMonoid (SeqVec n R) :=
  (equivFun n R).injective.addCommMonoid _ zero_a add_a (fun _ _ ↦ rfl)

instance [AddCommGroup R] : AddCommGroup (SeqVec n R) :=
  (equivFun n R).injective.addCommGroup _ zero_a add_a neg_a sub_a
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Reindex a sequential vector along a length equality `h : n' = n`. -/
def cast {n' : ℕ} (h : n' = n) (x : SeqVec n' R) : SeqVec n R :=
  ⟨fun i ↦ x.a (i.cast h.symm)⟩

@[simp, grind =]
theorem cast_apply {n' : ℕ} (h : n' = n) (x : SeqVec n' R) (i : Fin n) :
    (x.cast h).a i = x.a (i.cast h.symm) := rfl

@[simp]
theorem cast_rfl (x : SeqVec n R) : x.cast rfl = x := rfl

end SeqVec

/-- Column-size conformability of an input vector `x : SeqVec n' R` with column dimension `n`:
the vector length `n'` equals the matrix column count `n`. -/
def IsColConformable (n : ℕ) {n' : ℕ} {R : Type*} (_x : SeqVec n' R) : Prop :=
  n' = n

/-- Definitional unfolding of `IsColConformable`. -/
theorem isColConformable_def (n : ℕ) {n' : ℕ} {R : Type*} (x : SeqVec n' R) :
    IsColConformable n x ↔ n' = n := Iff.rfl

/-- Characterization of `IsColConformable`. -/
@[simp, grind =]
theorem isColConformable_iff (n : ℕ) {n' : ℕ} {R : Type*} (x : SeqVec n' R) :
    IsColConformable n x ↔ n' = n := Iff.rfl

/-- Every vector of length `n` is column-conformable with column dimension `n`. -/
theorem isColConformable_refl (n : ℕ) {R : Type*} (x : SeqVec n R) :
    IsColConformable n x := rfl

/-- Row-size conformability of an output vector `y : SeqVec m' R` with row dimension `m`:
the vector length `m'` equals the matrix row count `m`. -/
def IsRowConformable (m : ℕ) {m' : ℕ} {R : Type*} (_y : SeqVec m' R) : Prop :=
  m' = m

/-- Definitional unfolding of `IsRowConformable`. -/
theorem isRowConformable_def (m : ℕ) {m' : ℕ} {R : Type*} (y : SeqVec m' R) :
    IsRowConformable m y ↔ m' = m := Iff.rfl

/-- Characterization of `IsRowConformable`. -/
@[simp, grind =]
theorem isRowConformable_iff (m : ℕ) {m' : ℕ} {R : Type*} (y : SeqVec m' R) :
    IsRowConformable m y ↔ m' = m := Iff.rfl

/-- Every vector of length `m` is row-conformable with row dimension `m`. -/
theorem isRowConformable_refl (m : ℕ) {R : Type*} (y : SeqVec m R) :
    IsRowConformable m y := rfl

/-! ### 2. Sequential PETSc CSR Matrix (`MATSEQAIJ`) -/

/-- Sequential PETSc CSR matrix (`MATSEQAIJ` / `Mat` in `seq.c`) of dimension `m × n` with
allocated nonzero array capacity `nnz`. The row pointer array `i` has length `m + 1` with
`i 0 = 0`, `i` monotone nondecreasing, and `i (Fin.last m) ≤ nnz` (allowing the allocated array
capacity `nnz` to equal or exceed the active nonzero count `i[m]`, as in `seq.c` where
`Gi[32] = 49 ≤ 50 = NNZ`). Within each row `k`, column indices `j p` are distinct. -/
@[ext]
structure SeqMat (m n nnz : ℕ) (R : Type*) where
  /-- Row pointer array `i[0..m]` storing start offsets of each row in `j` and `a`. -/
  i : Fin (m + 1) → ℕ
  /-- Column index array `j[0..nnz-1]` storing the column index of each entry. -/
  j : Fin nnz → Fin n
  /-- Value array `a[0..nnz-1]` storing the matrix values row-wisely. -/
  a : Fin nnz → R
  /-- The first row starts at index `0` (`i[0] = 0`). -/
  i_zero : i 0 = 0
  /-- The terminal row pointer `i[m]` is within the allocated capacity `nnz`. -/
  i_last : i (Fin.last m) ≤ nnz
  /-- Row pointers are monotone nondecreasing (`i[k] ≤ i[k + 1]`). -/
  i_mono : Monotone i
  /-- Column indices within any single row `[i[k], i[k + 1])` are duplicate-free. -/
  j_nodup_per_row :
    ∀ (k : Fin m) (p q : Fin nnz),
      i k.castSucc ≤ p.val → p.val < i k.succ →
      i k.castSucc ≤ q.val → q.val < i k.succ →
      j p = j q → p = q

namespace SeqMat

variable {m n nnz : ℕ} {R : Type*}

/-- Total number of active stored entries `i[m]` in `A : SeqMat m n nnz R`. -/
def activeNnz (A : SeqMat m n nnz R) : ℕ :=
  A.i (Fin.last m)

/-- Definitional unfolding of `SeqMat.activeNnz`. -/
theorem activeNnz_def (A : SeqMat m n nnz R) : A.activeNnz = A.i (Fin.last m) := rfl

/-- The active nonzero count `A.activeNnz` is bounded above by the allocated capacity `nnz`. -/
theorem activeNnz_le_nnz (A : SeqMat m n nnz R) : A.activeNnz ≤ nnz := A.i_last

/-- Every row pointer `A.i r` is bounded above by `A.activeNnz`. -/
theorem i_le_activeNnz (A : SeqMat m n nnz R) (r : Fin (m + 1)) :
    A.i r ≤ A.activeNnz := A.i_mono (Fin.le_last r)

/-- Every row pointer `A.i r` is bounded above by the allocated capacity `nnz`. -/
theorem i_le_nnz (A : SeqMat m n nnz R) (r : Fin (m + 1)) : A.i r ≤ nnz :=
  (A.i_le_activeNnz r).trans A.i_last

/-- Consecutive row pointers satisfy `A.i k.castSucc ≤ A.i k.succ`. -/
theorem i_castSucc_le_succ (A : SeqMat m n nnz R) (k : Fin m) :
    A.i k.castSucc ≤ A.i k.succ := A.i_mono (Fin.castSucc_le_succ k)

/-- Number of stored nonzeros `i[k + 1] - i[k]` in row `k : Fin m`. -/
def rowNnz (A : SeqMat m n nnz R) (k : Fin m) : ℕ :=
  A.i k.succ - A.i k.castSucc

/-- Definitional unfolding of `SeqMat.rowNnz`. -/
theorem rowNnz_def (A : SeqMat m n nnz R) (k : Fin m) :
    A.rowNnz k = A.i k.succ - A.i k.castSucc := rfl

/-- Canonical `Matrix.CSR` structure of slot count `A.activeNnz` associated to a sequential
PETSc CSR matrix `A : SeqMat m n nnz R` by restricting `j` and `a` to `[0, A.activeNnz)`. -/
def toCSR (A : SeqMat m n nnz R) : Matrix.CSR m n A.activeNnz R where
  rowptr := A.i
  colids := fun p ↦ A.j ⟨p.val, lt_of_lt_of_le p.isLt A.i_last⟩
  values := fun p ↦ A.a ⟨p.val, lt_of_lt_of_le p.isLt A.i_last⟩
  rowptr_zero := A.i_zero
  rowptr_last := rfl
  rowptr_mono := A.i_mono
  colids_nodup_per_row := fun k p q hp₁ hp₂ hq₁ hq₂ hcol ↦ by
    have hpq := A.j_nodup_per_row k
      ⟨p.val, lt_of_lt_of_le p.isLt A.i_last⟩
      ⟨q.val, lt_of_lt_of_le q.isLt A.i_last⟩
      hp₁ hp₂ hq₁ hq₂ hcol
    exact Fin.ext (congrArg (Fin.val : Fin nnz → ℕ) hpq)

@[simp]
theorem toCSR_rowptr (A : SeqMat m n nnz R) : A.toCSR.rowptr = A.i := rfl

@[simp, grind =]
theorem toCSR_colids (A : SeqMat m n nnz R) (p : Fin A.activeNnz) :
    A.toCSR.colids p = A.j ⟨p.val, lt_of_lt_of_le p.isLt A.i_last⟩ := rfl

@[simp, grind =]
theorem toCSR_values (A : SeqMat m n nnz R) (p : Fin A.activeNnz) :
    A.toCSR.values p = A.a ⟨p.val, lt_of_lt_of_le p.isLt A.i_last⟩ := rfl

/-- The cardinality of row `k`'s CSR slice equals `A.rowNnz k`. -/
theorem card_toCSR_rowSlice (A : SeqMat m n nnz R) (k : Fin m) :
    (A.toCSR.rowSlice k).card = A.rowNnz k := A.toCSR.card_rowSlice k

/-- The per-row nonzero counts `A.rowNnz k = A.i (k + 1) - A.i k` sum over all rows to
`A.activeNnz = A.i (Fin.last m)`. -/
@[simp]
theorem sum_rowNnz_eq_activeNnz (A : SeqMat m n nnz R) :
    ∑ k : Fin m, A.rowNnz k = A.activeNnz := A.toCSR.sum_rowptr_succ_sub_castSucc

/-- Construct a sequential PETSc CSR matrix `SeqMat m n nnz R` of exact capacity from a
`Matrix.CSR m n nnz R`. -/
def ofCSR (C : Matrix.CSR m n nnz R) : SeqMat m n nnz R where
  i := C.rowptr
  j := C.colids
  a := C.values
  i_zero := C.rowptr_zero
  i_last := C.rowptr_last.le
  i_mono := C.rowptr_mono
  j_nodup_per_row := C.colids_nodup_per_row

@[simp]
theorem ofCSR_i (C : Matrix.CSR m n nnz R) : (ofCSR C).i = C.rowptr := rfl

@[simp]
theorem ofCSR_j (C : Matrix.CSR m n nnz R) : (ofCSR C).j = C.colids := rfl

@[simp]
theorem ofCSR_a (C : Matrix.CSR m n nnz R) : (ofCSR C).a = C.values := rfl

@[simp]
theorem ofCSR_activeNnz (C : Matrix.CSR m n nnz R) : (ofCSR C).activeNnz = nnz := C.rowptr_last

/-- Convert an exact-capacity `SeqMat m n nnz R` (`A.activeNnz = nnz`) into
`Matrix.CSR m n nnz R` without changing the slot count type parameter. -/
def toCSROfExact (A : SeqMat m n nnz R) (h : A.activeNnz = nnz) :
    Matrix.CSR m n nnz R where
  rowptr := A.i
  colids := A.j
  values := A.a
  rowptr_zero := A.i_zero
  rowptr_last := h
  rowptr_mono := A.i_mono
  colids_nodup_per_row := A.j_nodup_per_row

/-- Exact equivalence between exact-capacity `SeqMat m n nnz R` (`A.activeNnz = nnz`) and
`Matrix.CSR m n nnz R`. -/
def equivCSROfExact (m n nnz : ℕ) (R : Type*) :
    {A : SeqMat m n nnz R // A.activeNnz = nnz} ≃ Matrix.CSR m n nnz R where
  toFun A := A.1.toCSROfExact A.2
  invFun C := ⟨ofCSR C, C.rowptr_last⟩
  left_inv _ := Subtype.ext (SeqMat.ext rfl rfl rfl)
  right_inv _ := Matrix.CSR.ext rfl rfl rfl

@[simp]
theorem equivCSROfExact_apply (A : {A : SeqMat m n nnz R // A.activeNnz = nnz}) :
    equivCSROfExact m n nnz R A = A.1.toCSROfExact A.2 := rfl

@[simp]
theorem equivCSROfExact_symm_apply (C : Matrix.CSR m n nnz R) :
    ((equivCSROfExact m n nnz R).symm C).1 = ofCSR C := rfl

/-- Dense `m × n` matrix reconstructed from `A : SeqMat m n nnz R`, setting entries not present
in `A`'s CSR representation to zero. -/
def toMatrix [AddCommMonoid R] (A : SeqMat m n nnz R) : Matrix (Fin m) (Fin n) R :=
  A.toCSR.toMatrix

/-- Definitional unfolding of `SeqMat.toMatrix`. -/
theorem toMatrix_def [AddCommMonoid R] (A : SeqMat m n nnz R) :
    A.toMatrix = A.toCSR.toMatrix := rfl

/-- Entrywise formula for `SeqMat.toMatrix`. -/
theorem toMatrix_apply [AddCommMonoid R] (A : SeqMat m n nnz R) (r : Fin m) (c : Fin n) :
    A.toMatrix r c =
      ∑ p ∈ A.toCSR.rowSlice r,
        if A.j ⟨p.val, lt_of_lt_of_le p.isLt A.i_last⟩ = c then
          A.a ⟨p.val, lt_of_lt_of_le p.isLt A.i_last⟩
        else 0 := rfl

/-- Reconstructing the dense matrix of `ofCSR C` yields `C.toMatrix`. -/
@[simp]
theorem ofCSR_toMatrix [AddCommMonoid R] (C : Matrix.CSR m n nnz R) :
    (ofCSR C).toMatrix = C.toMatrix := by
  ext r c
  rw [toMatrix_apply, Matrix.CSR.toMatrix_apply]
  have hlen : (ofCSR C).activeNnz = nnz := C.rowptr_last
  refine Finset.sum_bij (fun p _ ↦ ⟨p.val, lt_of_lt_of_eq p.isLt hlen⟩) ?_ ?_ ?_ ?_
  · intro p hp; rw [Matrix.CSR.mem_rowSlice_iff] at hp ⊢; exact hp
  · intro p₁ _ p₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin nnz → ℕ) h)
  · intro q hq
    refine ⟨⟨q.val, lt_of_lt_of_eq q.isLt hlen.symm⟩, ?_, Fin.ext rfl⟩
    rw [Matrix.CSR.mem_rowSlice_iff] at hq ⊢; exact hq
  · intro p _; rfl

/-- If slot `p : Fin nnz` belongs to row `r`'s index range `[A.i r.castSucc, A.i r.succ)`, then
`A.toMatrix r (A.j p) = A.a p`. -/
@[simp, grind =]
theorem toMatrix_apply_of_mem_rowRange [AddCommMonoid R] (A : SeqMat m n nnz R)
    {r : Fin m} {p : Fin nnz} (hlo : A.i r.castSucc ≤ p.val) (hhi : p.val < A.i r.succ) :
    A.toMatrix r (A.j p) = A.a p := by
  have hp_act : p.val < A.activeNnz := lt_of_lt_of_le hhi (A.i_le_activeNnz r.succ)
  let p' : Fin A.activeNnz := ⟨p.val, hp_act⟩
  have hmem : p' ∈ A.toCSR.rowSlice r := (A.toCSR.mem_rowSlice_iff r p').mpr ⟨hlo, hhi⟩
  simpa [toMatrix_def, p'] using A.toCSR.toMatrix_apply_colids_of_mem_rowSlice hmem

/-- If slot `p : Fin nnz` lies in row `r`'s pointer range `[A.i r.castSucc, A.i r.succ)` with
column index `A.j p = c`, then `A.toMatrix r c = A.a p`. -/
theorem toMatrix_apply_eq_of_mem_rowRange [AddCommMonoid R] (A : SeqMat m n nnz R)
    {r : Fin m} {c : Fin n} {p : Fin nnz}
    (hlo : A.i r.castSucc ≤ p.val) (hhi : p.val < A.i r.succ) (hcol : A.j p = c) :
    A.toMatrix r c = A.a p := by
  subst hcol; exact A.toMatrix_apply_of_mem_rowRange hlo hhi

/-- Any `(r, c)` entry not appearing in row `r`'s CSR range `[A.i r.castSucc, A.i r.succ)` is
zero in `A.toMatrix`. -/
theorem toMatrix_apply_eq_zero_of_forall_ne [AddCommMonoid R] (A : SeqMat m n nnz R)
    {r : Fin m} {c : Fin n}
    (hc : ∀ p : Fin nnz, A.i r.castSucc ≤ p.val → p.val < A.i r.succ → A.j p ≠ c) :
    A.toMatrix r c = 0 := by
  refine A.toCSR.toMatrix_apply_eq_zero_of_forall_colids_ne fun p hp ↦ ?_
  rw [Matrix.CSR.mem_rowSlice_iff] at hp
  exact hc ⟨p.val, lt_of_lt_of_le p.isLt A.i_last⟩ hp.1 hp.2

/-- The number of nonzero entries of `A.toMatrix` is at most `A.activeNnz`. -/
theorem nnz_toMatrix_le_activeNnz [AddCommMonoid R] (A : SeqMat m n nnz R) :
    A.toMatrix.nnz ≤ A.activeNnz := A.toCSR.nnz_toMatrix_le

/-- The number of nonzero entries of `A.toMatrix` is at most the capacity `nnz`. -/
theorem nnz_toMatrix_le_nnz [AddCommMonoid R] (A : SeqMat m n nnz R) :
    A.toMatrix.nnz ≤ nnz := A.nnz_toMatrix_le_activeNnz.trans A.i_last

end SeqMat

/-! ### 3. PETSc MPI Layouts, `VECMPI`, and `MATMPIAIJ` -/

/-- Default PETSc block distribution formula assigning a local block size to MPI process `rank`
when partitioning `total` global rows or columns across `size` MPI processes:
`total / size + (if rank < total % size then 1 else 0)`. -/
def petscBlockSize (total size rank : ℕ) : ℕ :=
  total / size + if rank < total % size then 1 else 0

/-- Definitional unfolding of `petscBlockSize`. -/
theorem petscBlockSize_def (total size rank : ℕ) :
    petscBlockSize total size rank =
      total / size + if rank < total % size then 1 else 0 := rfl

/-- Prefix sum of `petscBlockSize total size` over the first `k` ranks `0, 1, ..., k - 1`. -/
theorem sum_range_petscBlockSize (total size k : ℕ) :
    ∑ r ∈ Finset.range k, petscBlockSize total size r =
      k * (total / size) + min k (total % size) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, petscBlockSize_def, Nat.succ_mul]
    split_ifs <;> omega

/-- **Verification Condition 1 (Layout Conservation Theorem)**: for `0 < size`, the PETSc default
block sizes `petscBlockSize total size r.val` across all ranks `r : Fin size` sum to `total`.
In particular, `∑ r, m(r) = M` and `∑ r, n(r) = N`. -/
@[simp]
theorem sum_petscBlockSize_eq (total size : ℕ) (hsize : 0 < size) :
    ∑ r : Fin size, petscBlockSize total size r.val = total := by
  rw [Fin.sum_univ_eq_sum_range (fun r ↦ petscBlockSize total size r) size,
    sum_range_petscBlockSize]
  have hmin : min size (total % size) = total % size :=
    Nat.min_eq_right (le_of_lt (Nat.mod_lt total hsize))
  rw [hmin, Nat.div_add_mod]

/-- General PETSc row or column distribution layout across `size` MPI processes for a global
dimension `total`, assigning `localSize r` entries to each rank `r : Fin size` subject to the
conservation law `∑ r : Fin size, localSize r = total`. -/
@[ext]
structure MpiLayout (size total : ℕ) where
  /-- Number of local rows or columns assigned to rank `r : Fin size`. -/
  localSize : Fin size → ℕ
  /-- Layout conservation law: the sum of local sizes across all ranks equals `total`. -/
  sum_localSize : ∑ r : Fin size, localSize r = total

/-- Canonical PETSc default block distribution layout for `total` global elements across `size`
MPI processes (`0 < size`). -/
def petscDefaultLayout (size total : ℕ) (hsize : 0 < size) : MpiLayout size total where
  localSize := fun r ↦ petscBlockSize total size r.val
  sum_localSize := sum_petscBlockSize_eq total size hsize

/-- Evaluation of `petscDefaultLayout.localSize` on rank `r`. -/
@[simp, grind =]
theorem petscDefaultLayout_localSize (size total : ℕ) (hsize : 0 < size) (r : Fin size) :
    (petscDefaultLayout size total hsize).localSize r = petscBlockSize total size r.val := rfl

namespace MpiLayout

variable {size total : ℕ}

/-- An MPI layout is *evenly distributed* if all ranks have the same local size. -/
def IsEven (L : MpiLayout size total) : Prop :=
  ∀ r₁ r₂ : Fin size, L.localSize r₁ = L.localSize r₂

/-- Definitional unfolding of `MpiLayout.IsEven`. -/
theorem isEven_def (L : MpiLayout size total) :
    L.IsEven ↔ ∀ r₁ r₂ : Fin size, L.localSize r₁ = L.localSize r₂ := Iff.rfl

/-- Exclusive scan (`MPI_Exscan` with `MPI_SUM`) offset for rank `r : Fin size`, equal to the sum
of `L.localSize k` over all ranks `k < r`. Models `A.rstart`, `A.cstart`, and `disp[r]`. -/
def exscanOffset (L : MpiLayout size total) (r : Fin size) : ℕ :=
  ∑ k ∈ Finset.univ.filter (fun k : Fin size ↦ k < r), L.localSize k

/-- Definitional unfolding of `MpiLayout.exscanOffset`. -/
theorem exscanOffset_def (L : MpiLayout size total) (r : Fin size) :
    L.exscanOffset r = ∑ k ∈ Finset.univ.filter (fun k : Fin size ↦ k < r), L.localSize k := rfl

end MpiLayout

/-- PETSc `VECMPI` distributed vector component on MPI process `r : Fin size` under layout
`L : MpiLayout size N`, bundling the local size `n = L.localSize r`, global size `N`, and local
value array `a : Fin (L.localSize r) → R`. -/
@[ext]
structure MpiVec (size : ℕ) {N : ℕ} (L : MpiLayout size N) (r : Fin size) (R : Type*) where
  /-- Local vector length on MPI process `r`. -/
  n : ℕ := L.localSize r
  /-- Global vector length `N` across all MPI processes. -/
  globalSize : ℕ := N
  /-- Local array of vector entries on MPI process `r`. -/
  a : Fin (L.localSize r) → R
  /-- Conformity of the local length field `n` with `L.localSize r`. -/
  n_eq : n = L.localSize r := by rfl
  /-- Conformity of the global length field `globalSize` with `N`. -/
  globalSize_eq : globalSize = N := by rfl

/-- PETSc `MATMPIAIJ` distributed matrix component on MPI process `r : Fin size` under row layout
`L_row : MpiLayout size M` and column layout `L_col : MpiLayout size N`, bundling local dimensions
`m`, `n`, global dimensions `M`, `N`, exclusive-scan start offsets `rstart`, `cstart`, their layout
conformity proofs, and the local shifted CSR submatrix `localCSR` of shape
`L_row.localSize r × N` with `localNnz` stored slots (`mpibasic.c` lines 347–355). -/
@[ext]
structure MpiMat (size M N localNnz : ℕ)
    (L_row : MpiLayout size M) (L_col : MpiLayout size N) (r : Fin size) (R : Type*) where
  /-- Local row count `m` on MPI process `r`. -/
  m : ℕ := L_row.localSize r
  /-- Local column count `n` on MPI process `r`. -/
  n : ℕ := L_col.localSize r
  /-- Global row count `M`. -/
  globalRows : ℕ := M
  /-- Global column count `N`. -/
  globalCols : ℕ := N
  /-- Starting global row index `rstart` on MPI process `r`. -/
  rstart : ℕ := L_row.exscanOffset r
  /-- Starting global column index `cstart` on MPI process `r`. -/
  cstart : ℕ := L_col.exscanOffset r
  /-- Local shifted CSR submatrix of shape `L_row.localSize r × N`. -/
  localCSR : Matrix.CSR (L_row.localSize r) N localNnz R
  /-- Conformity of local row count `m` with `L_row.localSize r`. -/
  m_eq : m = L_row.localSize r := by rfl
  /-- Conformity of local column count `n` with `L_col.localSize r`. -/
  n_eq : n = L_col.localSize r := by rfl
  /-- Conformity of `globalRows` with `M`. -/
  globalRows_eq : globalRows = M := by rfl
  /-- Conformity of `globalCols` with `N`. -/
  globalCols_eq : globalCols = N := by rfl
  /-- Conformity of `rstart` with `L_row.exscanOffset r`. -/
  rstart_eq : rstart = L_row.exscanOffset r := by rfl
  /-- Conformity of `cstart` with `L_col.exscanOffset r`. -/
  cstart_eq : cstart = L_col.exscanOffset r := by rfl

end Papers.arxiv_2510_13427
