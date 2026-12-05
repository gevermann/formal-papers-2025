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

public import Papers.arxiv_2510_13427.Defs
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Sequential Sparse Matrix-Vector Multiplication Kernel and Verification Harness (`seq.c`)

Formalization of the sequential CSR Sparse Matrix-Vector Multiplication (SpMV) kernel and squared
Euclidean error norm verification harness from Section 2, Section 3 (Figure 2), and Appendix A
(`seq.c`) of Junchao Zhang, *Verification Challenges in Sparse Matrix Vector Multiplication in High
Performance Computing: Part I* (`arXiv:2510.13427v1`, EPTCS 432, 2025, pp. 98–105):

1. **Sequential SpMV Kernel (`seqSpMVRow`, `seqSpMVRowLoop`, `seqSpMV`, `seqSpMVConformable`)**:
   - Row dot-product kernel `seqSpMVRow`, index-interval representation over
     `Finset.Ico (A.i r.castSucc) (A.i r.succ)`, imperative `List.foldl` accumulator
     `seqSpMVRowLoop` directly modeling `y.a[i] = 0.0; for (j = A.i[i]; j < A.i[i + 1]; j++) ...`,
     full operator `seqSpMV`, conformability-indexed wrapper `seqSpMVConformable`, main
     verification theorem `(seqSpMV A x).a = A.toMatrix *ᵥ x.a`, entrywise sum expansion
     `(seqSpMV A x).a r = ∑ c : Fin n, A.toMatrix r c * x.a c`, and linearity theorems.
2. **Squared Euclidean Error Norm Harness (`squaredErrorNorm`, `seqVerifyExitCode`)**:
   - Squared 2-norm error accumulator `squaredErrorNorm y z = ∑ i, (y.a i - z.a i)^2`,
     vanishing on exact SpMV outputs, nonnegativity and definiteness over strict ordered
     commutative rings, and exit-code check `seqVerifyExitCode` (`norm > tol ? 1 : 0`).
3. **Illustrative `4 × 12` Sequential CSR Non-Vacuity Witnesses (`sample4x12SeqMat`,
   `slack4x12SeqMat`)**:
   - Non-degenerate `4 × 12` CSR matrix witnesses with exact capacity (`nnz = 9`) and slack
     capacity (`activeNnz = 9 < 10 = nnz`). Because `figs/SEQCSR.pdf` (Figure 1) is omitted from
     the staged arXiv source bundle, these witnesses match Figure 1's `4 × 12` caption dimensions
     for non-vacuity verification rather than transcribing the omitted graphic.

## Main declarations

- **Sequential SpMV kernel & verification**: `Papers.arxiv_2510_13427.seqSpMVRow`,
  `Papers.arxiv_2510_13427.seqSpMVRow_eq_sum_attach_Ico`,
  `Papers.arxiv_2510_13427.seqSpMVRowLoop`,
  `Papers.arxiv_2510_13427.seqSpMVRowLoop_eq_seqSpMVRow`,
  `Papers.arxiv_2510_13427.seqSpMV`,
  `Papers.arxiv_2510_13427.seqSpMVConformable`,
  `Papers.arxiv_2510_13427.seqSpMV_eq_toMatrix_mulVec`,
  `Papers.arxiv_2510_13427.seqSpMV_apply_eq_sum`,
  `Papers.arxiv_2510_13427.seqSpMVRowLoop_eq_sum`,
  `Papers.arxiv_2510_13427.seqSpMV_zero`,
  `Papers.arxiv_2510_13427.seqSpMV_add`,
  `Papers.arxiv_2510_13427.seqSpMV_smul`.
- **Verification harness & error norm**: `Papers.arxiv_2510_13427.squaredErrorNorm`,
  `Papers.arxiv_2510_13427.squaredErrorNorm_self`,
  `Papers.arxiv_2510_13427.squaredErrorNorm_seqSpMV_eq_zero`,
  `Papers.arxiv_2510_13427.squaredErrorNorm_nonneg`,
  `Papers.arxiv_2510_13427.squaredErrorNorm_eq_zero_iff`,
  `Papers.arxiv_2510_13427.seqVerifyExitCode`,
  `Papers.arxiv_2510_13427.seqVerifyExitCode_seqSpMV_eq_zero`.
- **Non-vacuity `4 × 12` CSR witnesses**: `Papers.arxiv_2510_13427.sample4x12SeqMat`,
  `Papers.arxiv_2510_13427.slack4x12SeqMat`,
  `Papers.arxiv_2510_13427.exists_sample4x12_seq_csr_witness`.

## Source correspondence

- `main.tex`:
  - Section 1 (lines 76–78), Section 3 (lines 105–148, Figure 2 `\label{fig:seqspmv}`), &
    Appendix A (`seq.c`, lines 306–310): nested SpMV loop and exact dense verification
    $y_i = \sum_{j=0}^{n-1} a_{ij} x_j$ → `seqSpMVRow`, `seqSpMVRowLoop`, `seqSpMV`,
    `seqSpMVConformable`, `seqSpMV_eq_toMatrix_mulVec`, `seqSpMV_apply_eq_sum`,
    `seqSpMVRowLoop_eq_sum`.
  - Section 2 (lines 94–99) & Appendix A (`seq.c`, lines 312–322): squared 2-norm error check
    $\|y - z\|_2^2 = \sum_{i=0}^{m-1} (y_i - z_i)^2$ and exit code `norm > 1e-6` →
    `squaredErrorNorm`, `squaredErrorNorm_seqSpMV_eq_zero`, `squaredErrorNorm_eq_zero_iff`,
    `seqVerifyExitCode`, `seqVerifyExitCode_seqSpMV_eq_zero`.
  - Section 1 (Figure 1 caption, lines 67–74, `4 × 12` sparse matrix shape; `figs/SEQCSR.pdf`
    omitted from source bundle): `sample4x12SeqMat`, `slack4x12SeqMat`,
    `exists_sample4x12_seq_csr_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_13427

open Matrix

/-! ### 1. Sequential SpMV Kernel and Main Verification Theorems -/

section SequentialSpMV

variable {m n nnz : ℕ} {R : Type*}

/-- Inner row loop of the sequential SpMV kernel for row `r : Fin m`:
`∑ j ∈ [A.i[r], A.i[r+1]), A.a[j] * x.a[A.j[j]]`. -/
def seqSpMVRow [Semiring R] (A : SeqMat m n nnz R) (x : SeqVec n R) (r : Fin m) : R :=
  ∑ p ∈ A.toCSR.rowSlice r,
    A.a ⟨p.val, lt_of_lt_of_le p.isLt A.i_last⟩ *
      x.a (A.j ⟨p.val, lt_of_lt_of_le p.isLt A.i_last⟩)

/-- Definitional unfolding of `seqSpMVRow`. -/
theorem seqSpMVRow_def [Semiring R] (A : SeqMat m n nnz R) (x : SeqVec n R) (r : Fin m) :
    seqSpMVRow A x r =
      ∑ p ∈ A.toCSR.rowSlice r,
        A.a ⟨p.val, lt_of_lt_of_le p.isLt A.i_last⟩ *
          x.a (A.j ⟨p.val, lt_of_lt_of_le p.isLt A.i_last⟩) := rfl

/-- `seqSpMVRow A x r` coincides definitionally with `A.toCSR.mulVec x.a r`. -/
@[simp]
theorem seqSpMVRow_eq_csr_mulVec [Semiring R] (A : SeqMat m n nnz R) (x : SeqVec n R)
    (r : Fin m) :
    seqSpMVRow A x r = A.toCSR.mulVec x.a r := rfl

/-- Representation of `seqSpMVRow A x r` as a sum over the attached integer interval
`Finset.Ico (A.i r.castSucc) (A.i r.succ)`, matching the C loop bounds
`for (j = A.i[i]; j < A.i[i + 1]; j++)`. -/
theorem seqSpMVRow_eq_sum_attach_Ico [Semiring R] (A : SeqMat m n nnz R) (x : SeqVec n R)
    (r : Fin m) :
    seqSpMVRow A x r =
      ∑ idx ∈ (Finset.Ico (A.i r.castSucc) (A.i r.succ)).attach,
        A.a ⟨idx.1, lt_of_lt_of_le (Finset.mem_Ico.mp idx.2).2 (A.i_le_nnz r.succ)⟩ *
          x.a (A.j ⟨idx.1, lt_of_lt_of_le (Finset.mem_Ico.mp idx.2).2 (A.i_le_nnz r.succ)⟩) := by
  rw [seqSpMVRow_def]
  have hle : A.i r.succ ≤ A.activeNnz := A.i_le_activeNnz r.succ
  refine Finset.sum_bij
    (fun p hp ↦ ⟨p.val, Finset.mem_Ico.mpr ((A.toCSR.mem_rowSlice_iff r p).mp hp)⟩)
    (fun _ _ ↦ Finset.mem_attach _ _) ?_ ?_ (fun _ _ ↦ rfl)
  · intro p₁ _ p₂ _ h
    exact Fin.ext (congrArg Subtype.val h)
  · intro idx _
    have hmem := Finset.mem_Ico.mp idx.2
    refine ⟨⟨idx.1, lt_of_lt_of_le hmem.2 hle⟩, ?_, Subtype.ext rfl⟩
    exact (A.toCSR.mem_rowSlice_iff r _).mpr hmem

/-- Any index `k` in `List.range' (A.i r.castSucc) (A.rowNnz r)` is strictly less than `nnz`. -/
lemma mem_range'_lt_nnz (A : SeqMat m n nnz R) (r : Fin m) {k : ℕ}
    (hk : k ∈ List.range' (A.i r.castSucc) (A.rowNnz r)) : k < nnz := by
  rw [List.mem_range'_1] at hk
  have hle : A.i r.succ ≤ nnz := A.i_le_nnz r.succ
  have hrow : A.rowNnz r = A.i r.succ - A.i r.castSucc := rfl
  omega

/-- Imperative list-fold accumulation for row `r` starting from initial accumulator `0`,
directly modeling the C loop
`y.a[i] = 0.0; for (j = A.i[i]; j < A.i[i + 1]; j++) y.a[i] += A.a[j] * x.a[A.j[j]];`. -/
def seqSpMVRowLoop [Semiring R] (A : SeqMat m n nnz R) (x : SeqVec n R) (r : Fin m) : R :=
  ((List.range' (A.i r.castSucc) (A.rowNnz r)).pmap
    (fun k hk ↦ A.a ⟨k, hk⟩ * x.a (A.j ⟨k, hk⟩))
    (fun _ hk ↦ mem_range'_lt_nnz A r hk)).foldl (· + ·) 0

/-- Definitional unfolding of `seqSpMVRowLoop`. -/
theorem seqSpMVRowLoop_def [Semiring R] (A : SeqMat m n nnz R) (x : SeqVec n R) (r : Fin m) :
    seqSpMVRowLoop A x r =
      ((List.range' (A.i r.castSucc) (A.rowNnz r)).pmap
        (fun k hk ↦ A.a ⟨k, hk⟩ * x.a (A.j ⟨k, hk⟩))
        (fun _ hk ↦ mem_range'_lt_nnz A r hk)).foldl (· + ·) 0 := rfl

private lemma foldl_add_eq_sum [AddCommMonoid R] :
    ∀ (l : List R) (acc : R), l.foldl (· + ·) acc = acc + l.sum
  | [], acc => by simp
  | a :: l, acc => by
    simp only [List.foldl_cons, List.sum_cons]
    rw [foldl_add_eq_sum l (acc + a), add_assoc]

private lemma sum_map_range'_eq_sum_range [AddCommMonoid R] (f : ℕ → R) (s : ℕ) :
    ∀ d : ℕ, ((List.range' s d).map f).sum = ∑ k ∈ Finset.range d, f (s + k)
  | 0 => by simp
  | d + 1 => by
    rw [List.range'_concat, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, sum_map_range'_eq_sum_range f s d, Finset.sum_range_succ, one_mul]

/-- The imperative `List.foldl` row accumulation `seqSpMVRowLoop A x r` equals
`seqSpMVRow A x r`. -/
theorem seqSpMVRowLoop_eq_seqSpMVRow [Semiring R] (A : SeqMat m n nnz R) (x : SeqVec n R)
    (r : Fin m) :
    seqSpMVRowLoop A x r = seqSpMVRow A x r := by
  rw [seqSpMVRowLoop_def, foldl_add_eq_sum, zero_add, seqSpMVRow_eq_sum_attach_Ico]
  have hrhs :
      ∑ idx ∈ (Finset.Ico (A.i r.castSucc) (A.i r.succ)).attach,
        A.a ⟨idx.1, lt_of_lt_of_le (Finset.mem_Ico.mp idx.2).2 (A.i_le_nnz r.succ)⟩ *
          x.a (A.j ⟨idx.1, lt_of_lt_of_le (Finset.mem_Ico.mp idx.2).2 (A.i_le_nnz r.succ)⟩) =
      ∑ k ∈ Finset.Ico (A.i r.castSucc) (A.i r.succ),
        (if hk : k < nnz then A.a ⟨k, hk⟩ * x.a (A.j ⟨k, hk⟩) else 0) := by
    rw [← Finset.sum_attach (Finset.Ico (A.i r.castSucc) (A.i r.succ))
      (fun k ↦ if hk : k < nnz then A.a ⟨k, hk⟩ * x.a (A.j ⟨k, hk⟩) else 0)]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    have hk : idx.1 < nnz :=
      lt_of_lt_of_le (Finset.mem_Ico.mp idx.2).2 (A.i_le_nnz r.succ)
    simp [hk]
  have hmap :
      (List.range' (A.i r.castSucc) (A.rowNnz r)).pmap
        (fun k hk ↦ A.a ⟨k, hk⟩ * x.a (A.j ⟨k, hk⟩))
        (fun _ hk ↦ mem_range'_lt_nnz A r hk) =
      (List.range' (A.i r.castSucc) (A.rowNnz r)).map
        (fun k ↦ if hk : k < nnz then A.a ⟨k, hk⟩ * x.a (A.j ⟨k, hk⟩) else 0) := by
    rw [List.pmap_eq_map_attach]
    conv_rhs => rw [← List.attach_map_subtype_val (List.range' (A.i r.castSucc) (A.rowNnz r))]
    rw [List.map_map]
    refine List.map_congr_left fun idx _ ↦ ?_
    have hk : idx.1 < nnz := mem_range'_lt_nnz A r idx.2
    simp [hk]
  rw [hrhs, hmap, sum_map_range'_eq_sum_range, Finset.sum_Ico_eq_sum_range]
  rfl

/-- Full sequential SpMV operator computing `y = A * x` row by row. -/
def seqSpMV [Semiring R] (A : SeqMat m n nnz R) (x : SeqVec n R) : SeqVec m R :=
  ⟨seqSpMVRow A x⟩

/-- Definitional unfolding of `seqSpMV`. -/
theorem seqSpMV_def [Semiring R] (A : SeqMat m n nnz R) (x : SeqVec n R) :
    seqSpMV A x = ⟨seqSpMVRow A x⟩ := rfl

@[simp]
theorem seqSpMV_a [Semiring R] (A : SeqMat m n nnz R) (x : SeqVec n R) :
    (seqSpMV A x).a = seqSpMVRow A x := rfl

@[simp, grind =]
theorem seqSpMV_apply [Semiring R] (A : SeqMat m n nnz R) (x : SeqVec n R) (r : Fin m) :
    (seqSpMV A x).a r = seqSpMVRow A x r := rfl

/-- The output of `seqSpMV A x` is row-conformable with `A`. -/
theorem isRowConformable_seqSpMV [Semiring R] (A : SeqMat m n nnz R) (x : SeqVec n R) :
    IsRowConformable m (seqSpMV A x) := rfl

/-- The value array of `seqSpMV A x` equals `A.toCSR.mulVec x.a`. -/
theorem seqSpMV_apply_eq_csr_mulVec [Semiring R] (A : SeqMat m n nnz R) (x : SeqVec n R) :
    (seqSpMV A x).a = A.toCSR.mulVec x.a := rfl

/-- **Main Sequential SpMV Verification Theorem**: the sequential CSR SpMV kernel `seqSpMV A x`
computes the exact dense matrix-vector product `A.toMatrix *ᵥ x.a` over any semiring `R`. -/
theorem seqSpMV_eq_toMatrix_mulVec [Semiring R] (A : SeqMat m n nnz R) (x : SeqVec n R) :
    (seqSpMV A x).a = A.toMatrix *ᵥ x.a :=
  A.toCSR.mulVec_eq_toMatrix_mulVec x.a

/-- Sequential SpMV for any vector `x : SeqVec n' R` equipped with a column-conformability proof
`hx : IsColConformable n x` (`n' = n`). -/
def seqSpMVConformable [Semiring R] {n' : ℕ} (A : SeqMat m n nnz R) (x : SeqVec n' R)
    (hx : IsColConformable n x) : SeqVec m R :=
  seqSpMV A (x.cast hx)

/-- `seqSpMVConformable` computes the exact dense matrix-vector product with `x.cast hx`. -/
theorem seqSpMVConformable_eq_toMatrix_mulVec [Semiring R] {n' : ℕ} (A : SeqMat m n nnz R)
    (x : SeqVec n' R) (hx : IsColConformable n x) :
    (seqSpMVConformable A x hx).a = A.toMatrix *ᵥ (x.cast hx).a :=
  seqSpMV_eq_toMatrix_mulVec A (x.cast hx)

/-- Entrywise form of the sequential SpMV verification theorem: for every row `r : Fin m`,
`(seqSpMV A x).a r = (A.toMatrix *ᵥ x.a) r`. -/
theorem seqSpMV_apply_eq_toMatrix_mulVec [Semiring R] (A : SeqMat m n nnz R) (x : SeqVec n R)
    (r : Fin m) :
    (seqSpMV A x).a r = (A.toMatrix *ᵥ x.a) r :=
  congrFun (seqSpMV_eq_toMatrix_mulVec A x) r

/-- Explicit dense sum expansion for sequential SpMV: assuming entries not stored in `A`'s CSR
representation are zero (`A.toMatrix`), row `r` of `seqSpMV A x` equals
`∑ c : Fin n, A.toMatrix r c * x.a c`. -/
theorem seqSpMV_apply_eq_sum [Semiring R] (A : SeqMat m n nnz R) (x : SeqVec n R)
    (r : Fin m) :
    (seqSpMV A x).a r = ∑ c : Fin n, A.toMatrix r c * x.a c := by
  rw [seqSpMV_apply_eq_toMatrix_mulVec, Matrix.mulVec, dotProduct]

/-- Imperative loop verification theorem: for every row `r : Fin m`, the `List.foldl` accumulator
`seqSpMVRowLoop A x r` computes `∑ c : Fin n, A.toMatrix r c * x.a c`. -/
theorem seqSpMVRowLoop_eq_sum [Semiring R] (A : SeqMat m n nnz R) (x : SeqVec n R)
    (r : Fin m) :
    seqSpMVRowLoop A x r = ∑ c : Fin n, A.toMatrix r c * x.a c := by
  rw [seqSpMVRowLoop_eq_seqSpMVRow, ← seqSpMV_apply, seqSpMV_apply_eq_sum]

/-- `seqSpMV` maps the zero vector to the zero vector. -/
@[simp]
theorem seqSpMV_zero [Semiring R] (A : SeqMat m n nnz R) :
    seqSpMV A (0 : SeqVec n R) = 0 := by
  ext r
  rw [seqSpMV_apply_eq_toMatrix_mulVec, SeqVec.zero_a, Matrix.mulVec_zero, Pi.zero_apply,
    SeqVec.zero_apply]

/-- `seqSpMV` is additive in the input vector `x`. -/
@[simp]
theorem seqSpMV_add [Semiring R] (A : SeqMat m n nnz R) (x₁ x₂ : SeqVec n R) :
    seqSpMV A (x₁ + x₂) = seqSpMV A x₁ + seqSpMV A x₂ := by
  ext r
  rw [SeqVec.add_apply, seqSpMV_apply_eq_toMatrix_mulVec, seqSpMV_apply_eq_toMatrix_mulVec,
    seqSpMV_apply_eq_toMatrix_mulVec, SeqVec.add_a, Matrix.mulVec_add, Pi.add_apply]

/-- `seqSpMV` commutes with scalar multiplication over a commutative semiring. -/
@[simp]
theorem seqSpMV_smul [CommSemiring R] (A : SeqMat m n nnz R) (c : R) (x : SeqVec n R) :
    seqSpMV A (c • x) = c • seqSpMV A x := by
  ext r
  rw [SeqVec.smul_apply, seqSpMV_apply_eq_toMatrix_mulVec, seqSpMV_apply_eq_toMatrix_mulVec,
    SeqVec.smul_a, Matrix.mulVec_smul, Pi.smul_apply]

/-- `seqSpMV` commutes with negation over a ring. -/
@[simp]
theorem seqSpMV_neg [Ring R] (A : SeqMat m n nnz R) (x : SeqVec n R) :
    seqSpMV A (-x) = -seqSpMV A x := by
  ext r
  rw [SeqVec.neg_apply, seqSpMV_apply_eq_toMatrix_mulVec, seqSpMV_apply_eq_toMatrix_mulVec,
    SeqVec.neg_a, Matrix.mulVec_neg, Pi.neg_apply]

/-- `seqSpMV` preserves vector subtraction over a ring. -/
@[simp]
theorem seqSpMV_sub [Ring R] (A : SeqMat m n nnz R) (x₁ x₂ : SeqVec n R) :
    seqSpMV A (x₁ - x₂) = seqSpMV A x₁ - seqSpMV A x₂ := by
  ext r
  rw [SeqVec.sub_apply, seqSpMV_apply_eq_toMatrix_mulVec, seqSpMV_apply_eq_toMatrix_mulVec,
    seqSpMV_apply_eq_toMatrix_mulVec, SeqVec.sub_a, Matrix.mulVec_sub, Pi.sub_apply]

end SequentialSpMV

/-! ### 2. Verification Harness and Squared Euclidean Error Norm -/

section VerificationHarness

variable {m n nnz : ℕ} {R : Type*}

/-- Squared Euclidean error norm `‖y - z‖₂² = ∑ i, (y.a i - z.a i) * (y.a i - z.a i)` computed by
the verification loop in `seq.c`:
`for (int i = 0; i < A.m; i++) norm += (y.a[i] - z.a[i]) * (y.a[i] - z.a[i]);`. -/
def squaredErrorNorm [Ring R] (y z : SeqVec m R) : R :=
  ∑ i : Fin m, (y.a i - z.a i) * (y.a i - z.a i)

/-- Definitional unfolding of `squaredErrorNorm`. -/
theorem squaredErrorNorm_def [Ring R] (y z : SeqVec m R) :
    squaredErrorNorm y z = ∑ i : Fin m, (y.a i - z.a i) * (y.a i - z.a i) := rfl

/-- The squared error norm of any vector with itself vanishes. -/
@[simp]
theorem squaredErrorNorm_self [Ring R] (y : SeqVec m R) :
    squaredErrorNorm y y = 0 := by
  simp [squaredErrorNorm_def]

/-- The squared error norm is symmetric: `squaredErrorNorm y z = squaredErrorNorm z y`. -/
theorem squaredErrorNorm_comm [Ring R] (y z : SeqVec m R) :
    squaredErrorNorm y z = squaredErrorNorm z y := by
  rw [squaredErrorNorm_def, squaredErrorNorm_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hneg : y.a i - z.a i = -(z.a i - y.a i) := (neg_sub (z.a i) (y.a i)).symm
  rw [hneg, neg_mul_neg]

/-- If `y = z`, then `squaredErrorNorm y z = 0`. -/
theorem squaredErrorNorm_eq_zero_of_eq [Ring R] {y z : SeqVec m R} (h : y = z) :
    squaredErrorNorm y z = 0 := by
  subst h; exact squaredErrorNorm_self y

/-- When the reference vector `z` satisfies `z.a = A.toMatrix *ᵥ x.a`, the squared error norm
between the sequential CSR SpMV output `seqSpMV A x` and `z` is identically zero. -/
@[simp]
theorem squaredErrorNorm_seqSpMV_eq_zero [Ring R] (A : SeqMat m n nnz R) (x : SeqVec n R)
    (z : SeqVec m R) (hz : z.a = A.toMatrix *ᵥ x.a) :
    squaredErrorNorm (seqSpMV A x) z = 0 := by
  refine squaredErrorNorm_eq_zero_of_eq ?_
  ext i
  rw [seqSpMV_apply_eq_toMatrix_mulVec, hz]

/-- Over a strict ordered commutative ring, `squaredErrorNorm y z` is always nonnegative. -/
theorem squaredErrorNorm_nonneg [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (y z : SeqVec m R) :
    0 ≤ squaredErrorNorm y z := by
  rw [squaredErrorNorm_def]
  exact Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (y.a i - z.a i)

/-- Over a strict ordered commutative ring, `squaredErrorNorm y z = 0` if and only if `y = z`. -/
@[simp]
theorem squaredErrorNorm_eq_zero_iff [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (y z : SeqVec m R) :
    squaredErrorNorm y z = 0 ↔ y = z := by
  refine ⟨fun h ↦ ?_, squaredErrorNorm_eq_zero_of_eq⟩
  rw [squaredErrorNorm_def] at h
  have hall := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ ↦ mul_self_nonneg (y.a i - z.a i))).mp h
  ext i
  exact sub_eq_zero.mp (mul_self_eq_zero.mp (hall i (Finset.mem_univ i)))

/-- Over a strict ordered commutative ring, `0 < squaredErrorNorm y z` if and only if `y ≠ z`. -/
theorem squaredErrorNorm_pos_iff [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (y z : SeqVec m R) :
    0 < squaredErrorNorm y z ↔ y ≠ z := by
  rw [lt_iff_le_and_ne, and_iff_right (squaredErrorNorm_nonneg y z), ne_comm, Ne,
    squaredErrorNorm_eq_zero_iff]

/-- Verification exit code of `seq.c`: returns `1` (error) if `squaredErrorNorm y z > tol` and
`0` (success) otherwise. -/
def seqVerifyExitCode [Ring R] [LinearOrder R] [DecidableRel ((· < ·) : R → R → Prop)]
    (tol : R) (y z : SeqVec m R) : ℕ :=
  if tol < squaredErrorNorm y z then 1 else 0

/-- Definitional unfolding of `seqVerifyExitCode`. -/
theorem seqVerifyExitCode_def [Ring R] [LinearOrder R] [DecidableRel ((· < ·) : R → R → Prop)]
    (tol : R) (y z : SeqVec m R) :
    seqVerifyExitCode tol y z = if tol < squaredErrorNorm y z then 1 else 0 := rfl

/-- `seqVerifyExitCode tol y z = 0` if and only if `squaredErrorNorm y z ≤ tol`. -/
@[simp]
theorem seqVerifyExitCode_eq_zero_iff [Ring R] [LinearOrder R]
    [DecidableRel ((· < ·) : R → R → Prop)] (tol : R) (y z : SeqVec m R) :
    seqVerifyExitCode tol y z = 0 ↔ squaredErrorNorm y z ≤ tol := by
  rw [seqVerifyExitCode_def]
  split_ifs with h
  · exact ⟨fun h10 ↦ by contradiction, fun hle ↦ (not_le_of_gt h hle).elim⟩
  · exact ⟨fun _ ↦ not_lt.mp h, fun _ ↦ rfl⟩

/-- `seqVerifyExitCode tol y z = 1` if and only if `tol < squaredErrorNorm y z`. -/
@[simp]
theorem seqVerifyExitCode_eq_one_iff [Ring R] [LinearOrder R]
    [DecidableRel ((· < ·) : R → R → Prop)] (tol : R) (y z : SeqVec m R) :
    seqVerifyExitCode tol y z = 1 ↔ tol < squaredErrorNorm y z := by
  rw [seqVerifyExitCode_def]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨fun h01 ↦ by contradiction, fun hlt ↦ (h hlt).elim⟩

/-- For any nonnegative tolerance `0 ≤ tol` (such as `1e-6` in `seq.c`), when `z` stores the true
product `z.a = A.toMatrix *ᵥ x.a`, the verification harness returns exit code `0`. -/
theorem seqVerifyExitCode_seqSpMV_eq_zero [Ring R] [LinearOrder R]
    [DecidableRel ((· < ·) : R → R → Prop)] (A : SeqMat m n nnz R) (x : SeqVec n R)
    (z : SeqVec m R) {tol : R} (htol : 0 ≤ tol) (hz : z.a = A.toMatrix *ᵥ x.a) :
    seqVerifyExitCode tol (seqSpMV A x) z = 0 := by
  rw [seqVerifyExitCode_eq_zero_iff, squaredErrorNorm_seqSpMV_eq_zero A x z hz]
  exact htol

/-- With zero tolerance `tol = 0` over a strict ordered commutative ring, the verification exit
code is `1` whenever the computed vector `y` differs from the reference vector `z`. -/
theorem seqVerifyExitCode_zero_eq_one_of_ne [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    [DecidableRel ((· < ·) : R → R → Prop)] {y z : SeqVec m R} (hne : y ≠ z) :
    seqVerifyExitCode 0 y z = 1 :=
  (seqVerifyExitCode_eq_one_iff 0 y z).mpr ((squaredErrorNorm_pos_iff y z).mpr hne)

end VerificationHarness

/-! ### 3. Illustrative `4 × 12` Sequential CSR Non-Vacuity Witnesses -/

section NonVacuityWitness

/-- Illustrative row pointers `i = [0, 2, 4, 7, 9]` for a `4 × 12` CSR non-vacuity witness
matching the `4 × 12` dimensions described in Figure 1's caption (`figs/SEQCSR.pdf` is omitted
from the staged arXiv source bundle). -/
def sample4x12RowPtr : Fin 5 → ℕ :=
  ![0, 2, 4, 7, 9]

/-- Illustrative column indices `j` for the `9` stored nonzeros of `sample4x12SeqMat`. -/
def sample4x12ColIds : Fin 9 → Fin 12 :=
  ![0, 4, 2, 7, 1, 5, 10, 3, 11]

/-- Illustrative entry values `a` for the `9` stored nonzeros of `sample4x12SeqMat`. -/
def sample4x12Values : Fin 9 → ℤ :=
  ![2, -1, 3, 4, -2, 5, 1, 6, -3]

/-- Non-degenerate `4 × 12` sequential CSR witness (`SeqMat 4 12 9 ℤ`) with exact capacity
`nnz = 9`. -/
def sample4x12SeqMat : SeqMat 4 12 9 ℤ where
  i := sample4x12RowPtr
  j := sample4x12ColIds
  a := sample4x12Values
  i_zero := rfl
  i_last := le_rfl
  i_mono := fun a b hab ↦ by revert a b hab; decide
  j_nodup_per_row := fun k p q hp₁ hp₂ hq₁ hq₂ hcol ↦ by
    revert k p q hp₁ hp₂ hq₁ hq₂ hcol; decide

/-- The active nonzero count of `sample4x12SeqMat` is `9`. -/
@[simp]
theorem sample4x12SeqMat_activeNnz : sample4x12SeqMat.activeNnz = 9 := rfl

/-- Per-row nonzero counts `i[k + 1] - i[k]` for the four rows of `sample4x12SeqMat`. -/
theorem sample4x12SeqMat_rowNnz :
    (sample4x12SeqMat.rowNnz 0, sample4x12SeqMat.rowNnz 1,
      sample4x12SeqMat.rowNnz 2, sample4x12SeqMat.rowNnz 3) = (2, 2, 3, 2) := rfl

/-- `sample4x12SeqMat.toCSR` is strict (all stored values are nonzero) and row-sorted. -/
theorem sample4x12SeqMat_strict_and_sorted :
    sample4x12SeqMat.toCSR.IsStrict ∧ sample4x12SeqMat.toCSR.IsRowSorted := by
  refine ⟨fun p ↦ ?_, fun r p q hp₁ hpq hq₂ ↦ ?_⟩
  · fin_cases p <;> decide
  · revert r p q hp₁ hpq hq₂; decide

/-- The reconstructed `4 × 12` dense matrix `sample4x12SeqMat.toMatrix` has `9` nonzeros. -/
theorem sample4x12SeqMat_nnz_toMatrix : sample4x12SeqMat.toMatrix.nnz = 9 :=
  (sample4x12SeqMat.toCSR.isStrict_iff_nnz_toMatrix_eq).mp sample4x12SeqMat_strict_and_sorted.1

/-- Slack-capacity `4 × 12` sequential CSR witness (`SeqMat 4 12 10 ℤ`) with
`activeNnz = 9 < 10`, modeling a trailing unused capacity slot as in `seq.c`
(`Gi[M] = 49 < 50 = NNZ`). -/
def slack4x12SeqMat : SeqMat 4 12 10 ℤ where
  i := sample4x12RowPtr
  j := ![0, 4, 2, 7, 1, 5, 10, 3, 11, 0]
  a := ![2, -1, 3, 4, -2, 5, 1, 6, -3, 99]
  i_zero := rfl
  i_last := by decide
  i_mono := fun a b hab ↦ by revert a b hab; decide
  j_nodup_per_row := fun k p q hp₁ hp₂ hq₁ hq₂ hcol ↦ by
    revert k p q hp₁ hp₂ hq₁ hq₂ hcol; decide

/-- `slack4x12SeqMat` has `activeNnz = 9` and reconstructs the exact same `4 × 12` matrix as
`sample4x12SeqMat`, ignoring the trailing unreferenced slot at index `9`. -/
theorem slack4x12SeqMat_toMatrix_eq_sample4x12SeqMat :
    slack4x12SeqMat.activeNnz = 9 ∧ slack4x12SeqMat.toMatrix = sample4x12SeqMat.toMatrix := by
  refine ⟨rfl, ?_⟩
  have hcsr : slack4x12SeqMat.toCSR = sample4x12SeqMat.toCSR := by
    refine Matrix.CSR.ext rfl (funext fun p ↦ ?_) (funext fun p ↦ ?_)
    · fin_cases p <;> rfl
    · fin_cases p <;> rfl
  exact congrArg Matrix.CSR.toMatrix hcsr

/-- Illustrative input vector `x : SeqVec 12 ℤ` with entries `x.a c = c.val + 1`. -/
def sample4x12InputVec : SeqVec 12 ℤ :=
  ⟨![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩

/-- Expected output vector `z = A * x : SeqVec 4 ℤ` for `sample4x12SeqMat` and
`sample4x12InputVec`. -/
def sample4x12ExpectedVec : SeqVec 4 ℤ :=
  ⟨![-3, 41, 37, -12]⟩

/-- Non-vacuity witness for sequential CSR SpMV on a `4 × 12` matrix: exact SpMV evaluation,
imperative `List.foldl` agreement, zero squared error norm, and exit code `0`. -/
theorem exists_sample4x12_seq_csr_witness :
    ∃ (A : SeqMat 4 12 9 ℤ) (x : SeqVec 12 ℤ) (z : SeqVec 4 ℤ),
      IsColConformable 12 x ∧
      IsRowConformable 4 z ∧
      A.activeNnz = 9 ∧
      A.toCSR.IsStrict ∧
      A.toCSR.IsRowSorted ∧
      seqSpMV A x = z ∧
      (∀ r : Fin 4, seqSpMVRowLoop A x r = z.a r) ∧
      squaredErrorNorm (seqSpMV A x) z = 0 ∧
      seqVerifyExitCode 0 (seqSpMV A x) z = 0 := by
  refine ⟨sample4x12SeqMat, sample4x12InputVec, sample4x12ExpectedVec, rfl, rfl, rfl,
    sample4x12SeqMat_strict_and_sorted.1, sample4x12SeqMat_strict_and_sorted.2,
    ?_, ?_, ?_, ?_⟩
  · ext r; fin_cases r <;> decide
  · intro r; rw [seqSpMVRowLoop_eq_seqSpMVRow]; fin_cases r <;> decide
  · decide
  · decide

end NonVacuityWitness

end Papers.arxiv_2510_13427
