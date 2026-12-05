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

/-!
# Exact `32 × 36` CSR Benchmark Dataset (`seq.c` and `mpibasic.c`)

Exact transcription and structural verification of the hardcoded `32 × 36` Compressed Sparse Row
(CSR) benchmark dataset (`M = 32`, `N = 36`, allocated capacity `NNZ = 50`, active nonzero count
`Gi[32] = 49`) from Appendix A (`seq.c`, lines 256–266) and Appendix B (`mpibasic.c`,
lines 334–344) of Junchao Zhang, *Verification Challenges in Sparse Matrix Vector Multiplication
in High Performance Computing: Part I* (`arXiv:2510.13427v1`, EPTCS 432, 2025, pp. 98–105):

- Exact global arrays `benchmarkGi`, `benchmarkGj49`, `benchmarkGj`, `benchmarkGa49`,
  `benchmarkGa`, `benchmarkXa`, `benchmarkZa`, and ring-polymorphic lifts `benchmarkGaRing`,
  `benchmarkXaRing`, `benchmarkZaRing`.
- Sequential PETSc matrix `benchmarkSeqMat`, ring-polymorphic `benchmarkSeqMatRing`, active CSR
  matrices `benchmarkCSR` and `benchmarkCSRRing`, strictness (`benchmarkCSR_isStrict`),
  row-sortedness (`benchmarkCSR_isRowSorted`), canonical `benchmarkStrictCSR`, exact nonzero count
  `benchmarkCSR.toMatrix.nnz = 49`, rectangular bandwidth `benchmarkCSR.toMatrix.rectBandwidth =
  32`, and slack-slot invariance (`benchmarkSeqMatWithSlack_toCSR`).

## Main declarations

- **Global benchmark arrays**: `Papers.arxiv_2510_13427.benchmarkM`,
  `Papers.arxiv_2510_13427.benchmarkN`, `Papers.arxiv_2510_13427.benchmarkNNZCap`,
  `Papers.arxiv_2510_13427.benchmarkActiveNNZ`, `Papers.arxiv_2510_13427.benchmarkGi`,
  `Papers.arxiv_2510_13427.benchmarkGj49`, `Papers.arxiv_2510_13427.benchmarkGj`,
  `Papers.arxiv_2510_13427.benchmarkGa49`, `Papers.arxiv_2510_13427.benchmarkGa`,
  `Papers.arxiv_2510_13427.benchmarkGaRing`, `Papers.arxiv_2510_13427.benchmarkXa`,
  `Papers.arxiv_2510_13427.benchmarkXaRing`, `Papers.arxiv_2510_13427.benchmarkZa`,
  `Papers.arxiv_2510_13427.benchmarkZaRing`.
- **CSR & structural verification**: `Papers.arxiv_2510_13427.benchmarkVecX`,
  `Papers.arxiv_2510_13427.benchmarkVecXRing`, `Papers.arxiv_2510_13427.benchmarkVecZ`,
  `Papers.arxiv_2510_13427.benchmarkVecZRing`, `Papers.arxiv_2510_13427.benchmarkSeqMat`,
  `Papers.arxiv_2510_13427.benchmarkSeqMatRing`, `Papers.arxiv_2510_13427.benchmarkCSR`,
  `Papers.arxiv_2510_13427.benchmarkCSRRing`, `Papers.arxiv_2510_13427.benchmarkCSR_isStrict`,
  `Papers.arxiv_2510_13427.benchmarkCSR_isRowSorted`,
  `Papers.arxiv_2510_13427.benchmarkStrictCSR`, `Papers.arxiv_2510_13427.benchmarkRowNnz`,
  `Papers.arxiv_2510_13427.benchmarkCSR_rectBandwidth`,
  `Papers.arxiv_2510_13427.benchmarkSeqMatWithSlack`,
  `Papers.arxiv_2510_13427.benchmarkSeqMatWithSlack_toCSR`.

## Source correspondence

- `main.tex`: Section 2 (lines 93–98), Appendix A (`seq.c`,
  lines 256–266), and Appendix B (`mpibasic.c`, lines 334–344).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2510_13427

open Matrix

/-- Global row count `M = 32` in `seq.c` (line 257) and `mpibasic.c` (line 335). -/
def benchmarkM : ℕ := 32

/-- Global column count `N = 36` in `seq.c` (line 258) and `mpibasic.c` (line 336). -/
def benchmarkN : ℕ := 36

/-- Allocated nonzero array capacity `NNZ = 50` in `seq.c` (line 259) and `mpibasic.c`
(line 337). -/
def benchmarkNNZCap : ℕ := 50

/-- Active nonzero count `Gi[32] = 49` in `seq.c` (line 261) and `mpibasic.c` (line 339). -/
def benchmarkActiveNNZ : ℕ := 49

/-- Global row pointer array `Gi[M + 1]` (`Fin 33 → ℕ`) from `seq.c` line 261 and `mpibasic.c`
line 339. -/
def benchmarkGi : Fin 33 → ℕ :=
  ![0, 1, 1, 2, 6, 9, 10, 10, 11, 11, 13, 13, 13, 16, 17, 18, 18, 19, 20, 22, 23, 27, 28, 31, 32,
    34, 37, 37, 41, 44, 44, 47, 49]

/-- Active 49-entry column index array `Gj[0..48]` (`Fin 49 → Fin 36`) from `seq.c` line 262 and
`mpibasic.c` line 340. -/
def benchmarkGj49 : Fin 49 → Fin 36 :=
  ![25, 13, 1, 5, 7, 35, 18, 19, 31, 32, 21, 32, 33, 0, 8, 27, 16, 25, 3, 24, 17, 27, 13, 3, 28,
    29, 30, 2, 23, 29, 31, 10, 8, 29, 1, 20, 22, 3, 8, 16, 19, 10, 14, 24, 2, 6, 15, 17, 34]

/-- Full 50-slot C array `Gj[NNZ]` (`Fin 50 → Fin 36`) from `seq.c` line 262 and `mpibasic.c`
line 340, with the trailing unreferenced 50th slot (`index 49`) zero-initialized by C static
storage rules. -/
def benchmarkGj : Fin 50 → Fin 36 :=
  ![25, 13, 1, 5, 7, 35, 18, 19, 31, 32, 21, 32, 33, 0, 8, 27, 16, 25, 3, 24, 17, 27, 13, 3, 28,
    29, 30, 2, 23, 29, 31, 10, 8, 29, 1, 20, 22, 3, 8, 16, 19, 10, 14, 24, 2, 6, 15, 17, 34, 0]

/-- Active 49-entry nonzero value array `Ga[0..48]` (`Fin 49 → ℤ`) from `seq.c` line 263 and
`mpibasic.c` line 341. -/
def benchmarkGa49 : Fin 49 → ℤ :=
  ![8, 3, 7, 5, 6, 7, 1, 9, 8, 9, 9, 9, 5, 1, 5, 8, 4, 4, 2, 11, 3, 8, 9, 7, 7, 4, 2, 2, 7, 6,
    9, 3, 4, 2, 2, 9, 7, 4, 7, 8, 1, 8, 6, 1, 3, 3, 6, 6, 1]

/-- Full 50-slot C array `Ga[NNZ]` (`Fin 50 → ℤ`) from `seq.c` line 263 and `mpibasic.c`
line 341, with the trailing unreferenced 50th slot (`index 49`) zero-initialized by C static
storage rules. -/
def benchmarkGa : Fin 50 → ℤ :=
  ![8, 3, 7, 5, 6, 7, 1, 9, 8, 9, 9, 9, 5, 1, 5, 8, 4, 4, 2, 11, 3, 8, 9, 7, 7, 4, 2, 2, 7, 6,
    9, 3, 4, 2, 2, 9, 7, 4, 7, 8, 1, 8, 6, 1, 3, 3, 6, 6, 1, 0]

/-- Ring-polymorphic 50-slot value array `Ga[NNZ]` cast into any ring `R`. -/
def benchmarkGaRing (R : Type*) [Ring R] : Fin 50 → R :=
  fun p ↦ (benchmarkGa p : R)

/-- Global input vector array `Xa[N]` (`Fin 36 → ℤ`) from `seq.c` line 264 and `mpibasic.c`
line 342. -/
def benchmarkXa : Fin 36 → ℤ :=
  ![3, 2, 2, 7, 1, 5, 3, 3, 6, 6, 4, 8, 8, 4, 7, 8, 9, 7, 7, 6, 9, 5, 8, 5, 7, 5, 5, 5, 2, 4, 8,
    1, 3, 6, 9, 8]

/-- Ring-polymorphic global input vector array `Xa[N]` cast into any ring `R`. -/
def benchmarkXaRing (R : Type*) [Ring R] : Fin 36 → R :=
  fun j ↦ (benchmarkXa j : R)

/-- Global reference output vector array `Za[M]` (`Fin 32 → ℤ`) from `seq.c` line 265 and
`mpibasic.c` line 343. -/
def benchmarkZa : Fin 32 → ℤ :=
  ![40, 0, 12, 113, 69, 27, 0, 45, 0, 57, 0, 0, 73, 36, 20, 0, 14, 77, 61, 36, 95, 4, 68, 12, 32,
    141, 0, 148, 81, 0, 63, 51]

/-- Ring-polymorphic global reference output vector array `Za[M]` cast into any ring `R`. -/
def benchmarkZaRing (R : Type*) [Ring R] : Fin 32 → R :=
  fun i ↦ (benchmarkZa i : R)

/-- Sequential input vector `x : SeqVec 36 ℤ` (`x.n = A.n; x.a = Xa;` in `seq.c`
lines 296–297). -/
def benchmarkVecX : SeqVec 36 ℤ := ⟨benchmarkXa⟩

/-- Ring-polymorphic sequential input vector `x : SeqVec 36 R`. -/
def benchmarkVecXRing (R : Type*) [Ring R] : SeqVec 36 R := ⟨benchmarkXaRing R⟩

/-- Sequential reference vector `z : SeqVec 32 ℤ` (`z.n = A.m; z.a = Za;` in `seq.c`
lines 303–304). -/
def benchmarkVecZ : SeqVec 32 ℤ := ⟨benchmarkZa⟩

/-- Ring-polymorphic sequential reference vector `z : SeqVec 32 R`. -/
def benchmarkVecZRing (R : Type*) [Ring R] : SeqVec 32 R := ⟨benchmarkZaRing R⟩

/-- `benchmarkVecX` is column-conformable with the `32 × 36` benchmark matrix. -/
theorem isColConformable_benchmarkVecX : IsColConformable 36 benchmarkVecX := rfl

/-- `benchmarkVecZ` is row-conformable with the `32 × 36` benchmark matrix. -/
theorem isRowConformable_benchmarkVecZ : IsRowConformable 32 benchmarkVecZ := rfl

@[simp]
theorem benchmarkGi_zero : benchmarkGi 0 = 0 := rfl

@[simp]
theorem benchmarkGi_last : benchmarkGi (Fin.last 32) = 49 := rfl

/-- Adjacent row pointers in `benchmarkGi` are nondecreasing (`Gi[r] ≤ Gi[r + 1]`). -/
theorem benchmarkGi_castSucc_le_succ (r : Fin 32) :
    benchmarkGi r.castSucc ≤ benchmarkGi r.succ := by
  revert r; decide

private lemma monotone_fin_of_le_succ {n : ℕ} (f : Fin (n + 1) → ℕ)
    (h : ∀ r : Fin n, f r.castSucc ≤ f r.succ) : Monotone f := by
  intro a b hab
  have haux : ∀ (d k : ℕ) (hk : k + d < n + 1),
      f ⟨k, by omega⟩ ≤ f ⟨k + d, hk⟩ := by
    intro d
    induction d with
    | zero => intro k hk; simp
    | succ d ih =>
      intro k hk
      exact (ih k (by omega)).trans (h ⟨k + d, by omega⟩)
  have hba : a.val + (b.val - a.val) = b.val := Nat.add_sub_of_le hab
  have hle := haux (b.val - a.val) a.val (by omega)
  have hb : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (n + 1)) = b := Fin.ext hba
  rwa [hb] at hle

/-- The global row pointer array `benchmarkGi` is monotone nondecreasing. -/
theorem benchmarkGi_mono : Monotone benchmarkGi :=
  monotone_fin_of_le_succ benchmarkGi benchmarkGi_castSucc_le_succ

/-- Every entry of `benchmarkGi` is bounded above by the active nonzero count `49`. -/
theorem benchmarkGi_le_activeNNZ (r : Fin 33) : benchmarkGi r ≤ 49 :=
  (benchmarkGi_mono (Fin.le_last r)).trans_eq benchmarkGi_last

/-- Exact per-row nonzero counts `Gi[r + 1] - Gi[r]` across the 32 rows of the benchmark
matrix. -/
def benchmarkRowNnz : Fin 32 → ℕ :=
  ![1, 0, 1, 4, 3, 1, 0, 1, 0, 2, 0, 0, 3, 1, 1, 0, 1, 1, 2, 1, 4, 1, 3, 1, 2, 3, 0, 4, 3, 0, 3,
    2]

/-- Every row of the `32 × 36` benchmark matrix has at most `4` nonzeros. -/
theorem benchmarkGi_rowNnz_le_four (r : Fin 32) :
    benchmarkGi r.succ - benchmarkGi r.castSucc ≤ 4 := by
  revert r; decide

/-- On the 49 active slots, `benchmarkGj` agrees with `benchmarkGj49`. -/
@[simp]
theorem benchmarkGj_castSucc (p : Fin 49) : benchmarkGj p.castSucc = benchmarkGj49 p := by
  revert p; decide

/-- The 50th slot of `benchmarkGj` is `0`. -/
@[simp]
theorem benchmarkGj_last : benchmarkGj (Fin.last 49) = 0 := rfl

/-- On the 49 active slots, `benchmarkGa` agrees with `benchmarkGa49`. -/
@[simp]
theorem benchmarkGa_castSucc (p : Fin 49) : benchmarkGa p.castSucc = benchmarkGa49 p := by
  revert p; decide

/-- The 50th slot of `benchmarkGa` is `0`. -/
@[simp]
theorem benchmarkGa_last : benchmarkGa (Fin.last 49) = 0 := rfl

private lemma benchmarkGj49_step_of_offset (r : Fin 32) :
    (∀ _h : benchmarkGi r.castSucc + 1 < benchmarkGi r.succ,
      benchmarkGj49 ⟨benchmarkGi r.castSucc, by
        have := benchmarkGi_le_activeNNZ r.succ; omega⟩ <
      benchmarkGj49 ⟨benchmarkGi r.castSucc + 1, by
        have := benchmarkGi_le_activeNNZ r.succ; omega⟩) ∧
    (∀ _h : benchmarkGi r.castSucc + 2 < benchmarkGi r.succ,
      benchmarkGj49 ⟨benchmarkGi r.castSucc + 1, by
        have := benchmarkGi_le_activeNNZ r.succ; omega⟩ <
      benchmarkGj49 ⟨benchmarkGi r.castSucc + 2, by
        have := benchmarkGi_le_activeNNZ r.succ; omega⟩) ∧
    (∀ _h : benchmarkGi r.castSucc + 3 < benchmarkGi r.succ,
      benchmarkGj49 ⟨benchmarkGi r.castSucc + 2, by
        have := benchmarkGi_le_activeNNZ r.succ; omega⟩ <
      benchmarkGj49 ⟨benchmarkGi r.castSucc + 3, by
        have := benchmarkGi_le_activeNNZ r.succ; omega⟩) := by
  revert r; decide

private lemma benchmarkGj49_adj_lt (r : Fin 32) {k : ℕ}
    (hlo : benchmarkGi r.castSucc ≤ k) (hhi : k + 1 < benchmarkGi r.succ) :
    have hk1 : k + 1 < 49 := lt_of_lt_of_le hhi (benchmarkGi_le_activeNNZ r.succ)
    benchmarkGj49 ⟨k, Nat.lt_of_succ_lt hk1⟩ < benchmarkGj49 ⟨k + 1, hk1⟩ := by
  have hlen := benchmarkGi_rowNnz_le_four r
  rcases benchmarkGj49_step_of_offset r with ⟨hs0, hs1, hs2⟩
  have hcases : k = benchmarkGi r.castSucc ∨
      k = benchmarkGi r.castSucc + 1 ∨
      k = benchmarkGi r.castSucc + 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact hs0 hhi
  · exact hs1 (by omega)
  · exact hs2 (by omega)

private lemma benchmarkGj49_lt_aux (r : Fin 32) :
    ∀ (b : ℕ) (hb : b < benchmarkGi r.succ) (a : ℕ)
      (_ha : benchmarkGi r.castSucc ≤ a) (_hab : a < b),
      have hb49 : b < 49 := lt_of_lt_of_le hb (benchmarkGi_le_activeNNZ r.succ)
      benchmarkGj49 ⟨a, lt_trans _hab hb49⟩ < benchmarkGj49 ⟨b, hb49⟩
  | 0, _, _, _, hab => absurd hab (Nat.not_lt_zero _)
  | b + 1, hb, a, ha, hab => by
    have hstep := benchmarkGj49_adj_lt r (k := b) (by omega) hb
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hab) with hlt | rfl
    · exact lt_trans (benchmarkGj49_lt_aux r b (Nat.lt_of_succ_lt hb) a ha hlt) hstep
    · exact hstep

/-- Within any row `r : Fin 32`, the active column indices `benchmarkGj49` strictly increase. -/
theorem benchmarkGj49_lt_of_lt_in_row (r : Fin 32) (p q : Fin 49)
    (hp : benchmarkGi r.castSucc ≤ p.val) (hpq : p.val < q.val)
    (hq : q.val < benchmarkGi r.succ) :
    benchmarkGj49 p < benchmarkGj49 q :=
  benchmarkGj49_lt_aux r q.val hq p.val hp hpq

/-- Within any row `r : Fin 32`, the 50-slot column indices `benchmarkGj` strictly increase. -/
theorem benchmarkGj_lt_of_lt_in_row (r : Fin 32) (p q : Fin 50)
    (hp : benchmarkGi r.castSucc ≤ p.val) (hpq : p.val < q.val)
    (hq : q.val < benchmarkGi r.succ) :
    benchmarkGj p < benchmarkGj q := by
  have hq49 : q.val < 49 := lt_of_lt_of_le hq (benchmarkGi_le_activeNNZ r.succ)
  have hp49 : p.val < 49 := lt_trans hpq hq49
  let p' : Fin 49 := ⟨p.val, hp49⟩
  let q' : Fin 49 := ⟨q.val, hq49⟩
  have hp_eq : p = p'.castSucc := rfl
  have hq_eq : q = q'.castSucc := rfl
  rw [hp_eq, hq_eq, benchmarkGj_castSucc, benchmarkGj_castSucc]
  exact benchmarkGj49_lt_of_lt_in_row r p' q' hp hpq hq

/-- Column indices in `benchmarkGj` are duplicate-free within every row `r : Fin 32`. -/
theorem benchmarkGj_nodup_per_row (r : Fin 32) (p q : Fin 50)
    (hp₁ : benchmarkGi r.castSucc ≤ p.val) (hp₂ : p.val < benchmarkGi r.succ)
    (hq₁ : benchmarkGi r.castSucc ≤ q.val) (hq₂ : q.val < benchmarkGi r.succ)
    (hcol : benchmarkGj p = benchmarkGj q) : p = q := by
  rcases lt_trichotomy p.val q.val with hlt | heq | hgt
  · exact absurd hcol (ne_of_lt (benchmarkGj_lt_of_lt_in_row r p q hp₁ hlt hq₂))
  · exact Fin.ext heq
  · exact absurd hcol.symm (ne_of_lt (benchmarkGj_lt_of_lt_in_row r q p hq₁ hgt hp₂))

/-- Sequential PETSc CSR matrix `benchmarkSeqMat : SeqMat 32 36 50 ℤ` modeling `Mat A` in `seq.c`
lines 289–293 (`A.m = M; A.n = N; A.i = Gi; A.j = Gj; A.a = Ga;`). -/
def benchmarkSeqMat : SeqMat 32 36 50 ℤ where
  i := benchmarkGi
  j := benchmarkGj
  a := benchmarkGa
  i_zero := rfl
  i_last := by decide
  i_mono := benchmarkGi_mono
  j_nodup_per_row := benchmarkGj_nodup_per_row

/-- Ring-polymorphic sequential PETSc CSR matrix `benchmarkSeqMatRing : SeqMat 32 36 50 R` over
any ring `R`. -/
def benchmarkSeqMatRing (R : Type*) [Ring R] : SeqMat 32 36 50 R where
  i := benchmarkGi
  j := benchmarkGj
  a := benchmarkGaRing R
  i_zero := rfl
  i_last := by decide
  i_mono := benchmarkGi_mono
  j_nodup_per_row := benchmarkGj_nodup_per_row

/-- The active nonzero count `Gi[32]` of `benchmarkSeqMat` is `49`. -/
@[simp]
theorem benchmarkSeqMat_activeNnz : benchmarkSeqMat.activeNnz = 49 := rfl

/-- The active nonzero count `Gi[32]` of `benchmarkSeqMatRing R` is `49`. -/
@[simp]
theorem benchmarkSeqMatRing_activeNnz (R : Type*) [Ring R] :
    (benchmarkSeqMatRing R).activeNnz = 49 := rfl

/-- The per-row nonzero count `benchmarkSeqMat.rowNnz r` equals `benchmarkRowNnz r` for every row
`r : Fin 32`. -/
@[simp]
theorem benchmarkSeqMat_rowNnz_eq (r : Fin 32) :
    benchmarkSeqMat.rowNnz r = benchmarkRowNnz r := by
  revert r; decide

/-- Canonical `49`-nonzero `Matrix.CSR 32 36 49 ℤ` representation of the global benchmark
matrix. -/
def benchmarkCSR : Matrix.CSR 32 36 49 ℤ :=
  benchmarkSeqMat.toCSR

/-- Ring-polymorphic `49`-nonzero `Matrix.CSR 32 36 49 R` representation of the benchmark
matrix. -/
def benchmarkCSRRing (R : Type*) [Ring R] : Matrix.CSR 32 36 49 R :=
  (benchmarkSeqMatRing R).toCSR

@[simp]
theorem benchmarkCSR_rowptr : benchmarkCSR.rowptr = benchmarkGi := rfl

@[simp]
theorem benchmarkCSR_colids (p : Fin 49) : benchmarkCSR.colids p = benchmarkGj49 p :=
  benchmarkGj_castSucc p

@[simp]
theorem benchmarkCSR_values (p : Fin 49) : benchmarkCSR.values p = benchmarkGa49 p :=
  benchmarkGa_castSucc p

@[simp]
theorem benchmarkCSRRing_rowptr (R : Type*) [Ring R] :
    (benchmarkCSRRing R).rowptr = benchmarkGi := rfl

/-- Every stored active entry in `benchmarkCSR` is nonzero (`benchmarkCSR.IsStrict`). -/
theorem benchmarkCSR_isStrict : benchmarkCSR.IsStrict := by
  intro p
  change benchmarkCSR.values p ≠ 0
  rw [benchmarkCSR_values]
  revert p; decide

/-- Column indices in `benchmarkCSR` are strictly increasing within each row
(`benchmarkCSR.IsRowSorted`). -/
theorem benchmarkCSR_isRowSorted : benchmarkCSR.IsRowSorted := by
  intro r p q hp hpq hq
  rw [benchmarkCSR_colids, benchmarkCSR_colids]
  exact benchmarkGj49_lt_of_lt_in_row r p q hp hpq hq

/-- Canonical strict, row-sorted CSR bundle `Matrix.StrictCSR 32 36 ℤ` for the benchmark
matrix. -/
def benchmarkStrictCSR : Matrix.StrictCSR 32 36 ℤ where
  nnz := 49
  csr := benchmarkCSR
  is_strict := benchmarkCSR_isStrict
  is_row_sorted := benchmarkCSR_isRowSorted

/-- The reconstructed dense `32 × 36` benchmark matrix has exactly `49` nonzero entries. -/
@[simp]
theorem benchmarkCSR_nnz_toMatrix : benchmarkCSR.toMatrix.nnz = 49 :=
  (benchmarkCSR.isStrict_iff_nnz_toMatrix_eq).mp benchmarkCSR_isStrict

/-- `benchmarkSeqMat.toMatrix` has exactly `49` nonzero entries. -/
@[simp]
theorem benchmarkSeqMat_nnz_toMatrix : benchmarkSeqMat.toMatrix.nnz = 49 :=
  benchmarkCSR_nnz_toMatrix

/-- The exact rectangular bandwidth of the `32 × 36` benchmark matrix is `32` (attained at entry
`(3, 35)` where `benchmarkCSR.toMatrix 3 35 = 7` and `|35 - 3| = 32`). -/
theorem benchmarkCSR_rectBandwidth : benchmarkCSR.toMatrix.rectBandwidth = 32 := by
  rw [benchmarkCSR_isStrict.rectBandwidth_toMatrix]
  refine le_antisymm ?_ ?_
  · rw [Finset.sup_le_iff]
    intro p _; revert p; decide
  · have h5 := Finset.le_sup
      (f := fun i : Fin 49 ↦
        Int.natAbs ((benchmarkCSR.colids i : ℤ) - (benchmarkCSR.rowOfIdx i : ℤ)))
      (Finset.mem_univ (5 : Fin 49))
    have hval : Int.natAbs
        ((benchmarkCSR.colids (5 : Fin 49) : ℤ) - (benchmarkCSR.rowOfIdx (5 : Fin 49) : ℤ)) =
        32 := by decide
    omega

/-- Family of `50`-capacity `SeqMat 32 36 50 ℤ` matrices differing from `benchmarkSeqMat` only at
the unreferenced 50th slot (`index 49 >= Gi[32] = 49`). -/
def benchmarkSeqMatWithSlack (col49 : Fin 36) (val49 : ℤ) : SeqMat 32 36 50 ℤ where
  i := benchmarkGi
  j := fun p ↦ if h : p.val < 49 then benchmarkGj49 ⟨p.val, h⟩ else col49
  a := fun p ↦ if h : p.val < 49 then benchmarkGa49 ⟨p.val, h⟩ else val49
  i_zero := rfl
  i_last := by decide
  i_mono := benchmarkGi_mono
  j_nodup_per_row := fun r p q hp₁ hp₂ hq₁ hq₂ hcol ↦ by
    have hp49 : p.val < 49 := lt_of_lt_of_le hp₂ (benchmarkGi_le_activeNNZ r.succ)
    have hq49 : q.val < 49 := lt_of_lt_of_le hq₂ (benchmarkGi_le_activeNNZ r.succ)
    simp only [hp49, hq49, ↓reduceDIte] at hcol
    let p' : Fin 49 := ⟨p.val, hp49⟩
    let q' : Fin 49 := ⟨q.val, hq49⟩
    have hcol' : benchmarkGj p'.castSucc = benchmarkGj q'.castSucc := by
      rw [benchmarkGj_castSucc, benchmarkGj_castSucc]; exact hcol
    have hpq := benchmarkGj_nodup_per_row r p'.castSucc q'.castSucc hp₁ hp₂ hq₁ hq₂ hcol'
    exact Fin.ext (congrArg Fin.val hpq)

/-- Modifying the unreferenced 50th slot `(col49, val49)` leaves the active `Matrix.CSR 32 36 49 ℤ`
representation and reconstructed dense matrix completely unchanged. -/
@[simp]
theorem benchmarkSeqMatWithSlack_toCSR (col49 : Fin 36) (val49 : ℤ) :
    (benchmarkSeqMatWithSlack col49 val49).toCSR = benchmarkCSR := by
  refine Matrix.CSR.ext rfl (funext fun (p : Fin 49) ↦ ?_) (funext fun (p : Fin 49) ↦ ?_)
  · change (if h : p.val < 49 then benchmarkGj49 ⟨p.val, h⟩ else col49) = benchmarkCSR.colids p
    simp only [p.isLt, ↓reduceDIte, benchmarkCSR_colids]
  · change (if h : p.val < 49 then benchmarkGa49 ⟨p.val, h⟩ else val49) = benchmarkCSR.values p
    simp only [p.isLt, ↓reduceDIte, benchmarkCSR_values]

end Papers.arxiv_2510_13427
