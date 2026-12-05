module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongwei Zhu, Xuantai Wu, Jingjie Lv,
   Qinshan Zhang, Shu-Tao Xia, "Constructions of block MDS LDPC codes from punctured circulant
   matrices", arXiv:2511.22183 (v1), https://arxiv.org/abs/2511.22183. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2511_22183/README.md.
-/

public import Papers.arxiv_2511_22183.CycleAvoidance
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import TauCeti.FieldTheory.Finite.Four

/-!
# Circulant Moore Determinants, Punctured Moore MDS Array Codes, and Binomial LDPC Codes

This module formalizes the core theory of the second half of Section 4 (lines 645–784) of Hongwei
Zhu, Xuantai Wu, Jingjie Lv, Qinshan Zhang, and Shu-Tao Xia, *"Constructions of block MDS LDPC
codes from punctured circulant matrices"* (`arXiv:2511.22183v1`), under standard Lean axioms:

1. **Circulant Moore determinants over polynomial quotient rings and block matrices**:
   Moore determinants over $F[X]/\langle X^N - 1\rangle$
   (`det_frobeniusMooreMatrix_quot_eq_prod_directionVectors`,
   `det_frobeniusMooreMatrix_quot_eq_prod_sub`) and circulant block Moore determinant product
   formulas (`det_blockMoore_rowCirculant_eq_prod_det_directionVectors`,
   `det_blockMoore_rowCirculant_eq_prod_det_sub`).
2. **$1$-punctured Frobenius Moore MDS array codes and characteristic-$2$ binary-exponent Moore
   codes**:
   the $1$-punctured Frobenius Moore block grid (`puncturedMooreBlock`,
   `puncturedMooreBlock_eq_puncture_rectMooreMatrix`), the Moore determinant product polynomial
   (`mooreProdPoly`, `det_frobeniusMooreMatrix_eq_mooreProdPoly`), the $q$-Frobenius punctured
   Moore MDS theorem over arbitrary finite fields (`mimiLv1_isMDSArrayCode`), the binary-exponent
   ($2^i$) punctured Moore MDS theorem over arbitrary finite fields of characteristic $2$ under
   zero row sum (`mimiLv1_charTwo_zeroRowSum_isMDSArrayCode`), its specializations to even row
   weight over $\mathbb{F}_2$ (`mimiLv1_evenWeight_zmod2_isMDSArrayCode`) and even-cardinality
   indicator circulants over arbitrary finite fields of characteristic $2$
   (`mimiLv1_charTwo_cmOfIndexSet_isMDSArrayCode`), and a counterexample over $\mathbb{F}_4$
   showing that even circulant weight without zero row sum is insufficient over proper extensions
   of $\mathbb{F}_2$ (`charTwo_evenWeight_mimiLv1_not_isMDSArrayCode_of_card_eq_four`,
   `exists_charTwo_evenWeight_mimiLv1_not_isMDSArrayCode`).
3. **$4$-cycle-free block MDS LDPC codes in Moore form and high-rate binary binomial codes**:
   the combined block MDS and $4$-cycle-free / extended-girth $\ge 6$ theorems over arbitrary
   finite fields of characteristic $2$ (`thmsec_isMDSArrayCode_and_isFourCycleFree`,
   `thmsec_six_le_egirth`), and the $r = 2$ binary binomial construction when $2$ is a primitive
   root modulo prime $N > 3$ (`binomial_r2_isMDSArrayCode_and_isFourCycleFree`). Concrete prime
   and composite binomial examples are separated into `Papers.arxiv_2511_22183.BinomialExamples`.

## Main declarations

* `Papers.arxiv-2511.22183.det_frobeniusMooreMatrix_quot_eq_prod_directionVectors`,
  `Papers.arxiv-2511.22183.det_frobeniusMooreMatrix_quot_eq_prod_sub`,
  `Papers.arxiv-2511.22183.det_blockMoore_rowCirculant_eq_prod_det_directionVectors`,
  `Papers.arxiv-2511.22183.det_blockMoore_rowCirculant_eq_prod_det_sub`
* `Papers.arxiv-2511.22183.puncturedMooreBlock`,
  `Papers.arxiv-2511.22183.puncturedMooreBlock_eq_puncture_rectMooreMatrix`,
  `Papers.arxiv-2511.22183.mooreProdPoly`,
  `Papers.arxiv-2511.22183.det_frobeniusMooreMatrix_eq_mooreProdPoly`
* `Papers.arxiv-2511.22183.mimiLv1_isMDSArrayCode`,
  `Papers.arxiv-2511.22183.mimiLv1_charTwo_zeroRowSum_isMDSArrayCode`,
  `Papers.arxiv-2511.22183.mimiLv1_evenWeight_zmod2_isMDSArrayCode`,
  `Papers.arxiv-2511.22183.mimiLv1_charTwo_cmOfIndexSet_isMDSArrayCode`,
  `Papers.arxiv-2511.22183.charTwo_evenWeight_mimiLv1_not_isMDSArrayCode_of_card_eq_four`,
  `Papers.arxiv-2511.22183.exists_charTwo_evenWeight_mimiLv1_not_isMDSArrayCode`
* `Papers.arxiv-2511.22183.thmsec_isMDSArrayCode_and_isFourCycleFree`,
  `Papers.arxiv-2511.22183.thmsec_six_le_egirth`,
  `Papers.arxiv-2511.22183.binomial_r2_isMDSArrayCode_and_isFourCycleFree`

## Source correspondence

* `2025-09-01-Block-MDS-LDPC-cdoes-from-PUCM.tex`, lines 645–784:
  * Lines 648–697: Lemma 14 (`\label{CMsMoo}`, Eqs. `\label{CMsMooredet1}`), Moore determinant
    formula for circulant matrices.
  * Lines 699–766: Theorem 15 (`\label{MimiLv1}`, Eqs. `\label{condition4}`),
    $1$-punctured Moore MDS array codes (even-weight deduction at line 755 for $\{0, 1\}$-valued
    circulants as on line 555).
  * Lines 768–775: Theorem 16, block MDS LDPC codes with girth $> 4$ from
    punctured circulant Moore matrices.
  * Lines 778–784: high-rate binary binomial construction ($q = 2, r = 2$, $2$ primitive root
    modulo prime $N > 3$).

## Formalization Notes

* In Theorem 15 (`\label{MimiLv1}`, lines 699–718; used in Theorem 16 `\label{thmsec}`, lines
  768–775), Section 4 assumes $\mathrm{char}(\mathbb{F}_q) = 2$ (lines 528 and 720) and states the
  hypothesis that each circulant block $A_i$ has even row weight $t$, invoking at line 755 that
  even row weight makes the last column of $A_{i_j}^{2^k}$ a linear combination of the first
  $N - 1$ columns. Over $\mathbb{F}_2$, even weight implies zero row sum
  (`mimiLv1_evenWeight_zmod2_isMDSArrayCode`), as do $\{0, 1\}$-valued indicator circulants
  `cmOfIndexSet F I` of even cardinality $|I|$ over any field $F$ of characteristic $2$
  (`mimiLv1_charTwo_cmOfIndexSet_isMDSArrayCode`, matching line 555). Over a proper extension such
  as $\mathbb{F}_4$, however, a polynomial $a_i(x) \in \mathbb{F}_4[x]/\langle x^N - 1\rangle$ of
  even weight $t = 2$ with general coefficients in $\mathbb{F}_4$ can have nonzero coefficient sum
  $a_i(1) \neq 0$, in which case the $1$-punctured binary-exponent Moore code (Eq. `\label{Punc15}`)
  can fail to be MDS even when Eq. `\label{condition4}` holds (see
  `exists_charTwo_evenWeight_mimiLv1_not_isMDSArrayCode` on $N = 5, r = 2, m = 3, t = 2$).
  Requiring zero row sum $\sum_{k=0}^{N-1} a_{j, k} = 0$ sharpens and proves Theorem 15 over every
  finite field of characteristic $2$ with the exact $2^i$ exponents of Eq. `\label{Punc15}`
  (`mimiLv1_charTwo_zeroRowSum_isMDSArrayCode`), as well as with $|F|^i$ Frobenius exponents over
  arbitrary finite fields (`mimiLv1_isMDSArrayCode`).
-/

public section

open scoped BigOperators Matrix Pointwise Polynomial

namespace Papers.arxiv_2511_22183

/-! ### 1. Circulant Block Moore Determinants -/

section CirculantMooreDeterminant

/-- Over a finite field $F$, the determinant of the $r \times r$ Frobenius Moore matrix of any
tuple $\alpha : \mathrm{Fin}\ r \to F[X]/\langle X^N - 1\rangle$ equals the product of
$\sum_{j=0}^{r-1} c_j \alpha_j$ over all direction vectors $c \in \mathrm{directionVectors}(F,
r)$. -/
theorem det_frobeniusMooreMatrix_quot_eq_prod_directionVectors
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {N r : ℕ}
    (α : Fin r → (F[X] ⧸ Ideal.span ({Polynomial.X ^ N - 1} : Set F[X]))) :
    (Matrix.frobeniusMooreMatrix (Fintype.card F) α).det =
      ∏ c ∈ directionVectors F r, ∑ j : Fin r, c j • α j :=
  det_frobeniusMooreMatrix_eq_prod_directionVectors α

/-- Over a finite field $F$, the determinant of the $r \times r$ Frobenius Moore matrix of any
tuple $\alpha : \mathrm{Fin}\ r \to F[X]/\langle X^N - 1\rangle$ equals the nested hyperplane
product $\prod_{k=0}^{r-1} \prod_{v \in F^k} (\alpha_k - \sum_{j < k} v_j \alpha_j)$. -/
theorem det_frobeniusMooreMatrix_quot_eq_prod_sub {F : Type*} [Field F] [Fintype F] {N r : ℕ}
    (α : Fin r → (F[X] ⧸ Ideal.span ({Polynomial.X ^ N - 1} : Set F[X]))) :
    (Matrix.frobeniusMooreMatrix (Fintype.card F) α).det =
      ∏ k : Fin r, ∏ v : Fin k → F,
        (α k - ∑ j : Fin k, v j • α (Fin.castLT j (j.is_lt.trans k.is_lt))) :=
  det_frobeniusMooreMatrix_eq_prod_sub α

/-- For any $r$-tuple of $N \times N$ row-circulant matrices $A_j = \mathrm{rowCirculant}(a_j)$
over a finite field $F$, the flattened $r N \times r N$ block Moore matrix
$(A_j^{|F|^i})_{i, j \in \mathrm{Fin}\ r}$ has determinant equal to
$\prod_{c \in \mathrm{directionVectors}(F, r)} \det\left(\sum_{j=0}^{r-1} c_j A_j\right)$. -/
theorem det_blockMoore_rowCirculant_eq_prod_det_directionVectors
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] {N r : ℕ} [NeZero N]
    (a : Fin r → Fin N → F) :
    (Matrix.comp (Fin r) (Fin r) (Fin N) (Fin N) F
      (Matrix.of fun i j : Fin r ↦
        (Matrix.rowCirculant (a j)) ^ ((Fintype.card F) ^ (i : ℕ)))).det =
      ∏ c ∈ directionVectors F r, (∑ j : Fin r, c j • Matrix.rowCirculant (a j)).det := by
  let P : Matrix (Fin r) (Fin r) F[X] :=
    Matrix.frobeniusMooreMatrix (Fintype.card F) (fun j ↦ Matrix.circulantPoly (a j))
  have hmap : P.map (Polynomial.aeval (circulantShiftMatrix N F)) =
      Matrix.of fun i j : Fin r ↦
        (Matrix.rowCirculant (a j)) ^ ((Fintype.card F) ^ (i : ℕ)) := by
    ext i j
    simp [P, map_pow, aeval_circulantShiftMatrix_circulantPoly]
  let φ : F[X] →* F :=
    Matrix.detMonoidHom.comp (Polynomial.aeval (circulantShiftMatrix N F)).toRingHom.toMonoidHom
  rw [← hmap, Matrix.det_comp_map_aeval]
  change φ P.det = _
  rw [det_frobeniusMooreMatrix_eq_prod_directionVectors (fun j ↦ Matrix.circulantPoly (a j)),
    map_prod]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  change (Polynomial.aeval (circulantShiftMatrix N F)
    (∑ j : Fin r, c j • Matrix.circulantPoly (a j))).det = _
  rw [map_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, aeval_circulantShiftMatrix_circulantPoly]

/-- For any $r$-tuple of $N \times N$ row-circulant matrices $A_j = \mathrm{rowCirculant}(a_j)$
over a finite field $F$, the flattened $r N \times r N$ block Moore matrix
$(A_j^{|F|^i})_{i, j \in \mathrm{Fin}\ r}$ has determinant equal to
$\prod_{k=0}^{r-1} \prod_{v \in F^k} \det\left(A_k - \sum_{j < k} v_j A_j\right)$. -/
theorem det_blockMoore_rowCirculant_eq_prod_det_sub
    {F : Type*} [Field F] [Fintype F] {N r : ℕ} [NeZero N]
    (a : Fin r → Fin N → F) :
    (Matrix.comp (Fin r) (Fin r) (Fin N) (Fin N) F
      (Matrix.of fun i j : Fin r ↦
        (Matrix.rowCirculant (a j)) ^ ((Fintype.card F) ^ (i : ℕ)))).det =
      ∏ k : Fin r, ∏ v : Fin k → F,
        (Matrix.rowCirculant (a k) -
          ∑ j : Fin k,
            v j • Matrix.rowCirculant (a (Fin.castLT j (j.is_lt.trans k.is_lt)))).det := by
  let P : Matrix (Fin r) (Fin r) F[X] :=
    Matrix.frobeniusMooreMatrix (Fintype.card F) (fun j ↦ Matrix.circulantPoly (a j))
  have hmap : P.map (Polynomial.aeval (circulantShiftMatrix N F)) =
      Matrix.of fun i j : Fin r ↦
        (Matrix.rowCirculant (a j)) ^ ((Fintype.card F) ^ (i : ℕ)) := by
    ext i j
    simp [P, map_pow, aeval_circulantShiftMatrix_circulantPoly]
  let φ : F[X] →* F :=
    Matrix.detMonoidHom.comp (Polynomial.aeval (circulantShiftMatrix N F)).toRingHom.toMonoidHom
  rw [← hmap, Matrix.det_comp_map_aeval]
  change φ P.det = _
  rw [det_frobeniusMooreMatrix_eq_prod_sub (fun j ↦ Matrix.circulantPoly (a j)), map_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [map_prod]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  change (Polynomial.aeval (circulantShiftMatrix N F) _).det = _
  rw [map_sub, map_sum, aeval_circulantShiftMatrix_circulantPoly]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul, aeval_circulantShiftMatrix_circulantPoly]

end CirculantMooreDeterminant

/-! ### 2. Punctured Frobenius Moore MDS Array Codes and Characteristic-$2$ Sharpness -/

section PuncturedMooreMDS

/-- The $r \times m$ grid of $1$-punctured $(N - 1) \times (N - 1)$ Frobenius-power blocks
$H_{i, j} = \mathrm{Pu}(A_j^{q^i}, 1)$. -/
def puncturedMooreBlock (q : ℕ) {m N : ℕ} {R : Type*} [Semiring R]
    (A : Fin m → Matrix (Fin N) (Fin N) R) (r : ℕ) :
    Fin r → Fin m → Matrix (Fin (N - 1)) (Fin (N - 1)) R :=
  fun (i : Fin r) (j : Fin m) ↦ punctureMatrix ((A j) ^ (q ^ (i : ℕ))) 1

/-- Defining equation for `puncturedMooreBlock`. -/
theorem puncturedMooreBlock_def (q : ℕ) {m N : ℕ} {R : Type*} [Semiring R]
    (A : Fin m → Matrix (Fin N) (Fin N) R) (r : ℕ) :
    puncturedMooreBlock q A r =
      fun (i : Fin r) (j : Fin m) ↦ punctureMatrix ((A j) ^ (q ^ (i : ℕ))) 1 := by rfl

/-- Blockwise evaluation of `puncturedMooreBlock`. -/
@[simp, grind =]
theorem puncturedMooreBlock_apply (q : ℕ) {m N : ℕ} {R : Type*} [Semiring R]
    (A : Fin m → Matrix (Fin N) (Fin N) R) (r : ℕ) (i : Fin r) (j : Fin m) :
    puncturedMooreBlock q A r i j = punctureMatrix ((A j) ^ (q ^ (i : ℕ))) 1 := by rfl

/-- Each block of `puncturedMooreBlock q A r` is the `1`-puncturing of the corresponding entry of
the rectangular Frobenius Moore matrix `rectMooreMatrix q A r`. -/
theorem puncturedMooreBlock_eq_puncture_rectMooreMatrix (q : ℕ) {m N : ℕ} {R : Type*}
    [Semiring R] (A : Fin m → Matrix (Fin N) (Fin N) R) (r : ℕ) (i : Fin r) (j : Fin m) :
    puncturedMooreBlock q A r i j = punctureMatrix (rectMooreMatrix q A r i j) 1 := by
  rw [puncturedMooreBlock_apply, rectMooreMatrix_apply]

/-- The Moore determinant product polynomial
$\prod_{k=0}^{r-1} \prod_{v \in F^k} \left(p_k(X) - \sum_{j < k} v_j p_j(X)\right) \in F[X]$ over
a finite field $F$. -/
noncomputable def mooreProdPoly {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (p : Fin r → F[X]) : F[X] :=
  ∏ k : Fin r, ∏ v : Fin k → F,
    (p k - ∑ j : Fin k, Polynomial.C (v j) * p (Fin.castLT j (j.is_lt.trans k.is_lt)))

/-- Defining equation for `mooreProdPoly`. -/
theorem mooreProdPoly_def {F : Type*} [Field F] [Fintype F] {r : ℕ} (p : Fin r → F[X]) :
    mooreProdPoly p =
      ∏ k : Fin r, ∏ v : Fin k → F,
        (p k - ∑ j : Fin k, Polynomial.C (v j) * p (Fin.castLT j (j.is_lt.trans k.is_lt))) := by
  rfl

/-- `mooreProdPoly p` equals the determinant of `Matrix.frobeniusMooreMatrix (Fintype.card F) p`. -/
theorem det_frobeniusMooreMatrix_eq_mooreProdPoly {F : Type*} [Field F] [Fintype F] {r : ℕ}
    (p : Fin r → F[X]) :
    (Matrix.frobeniusMooreMatrix (Fintype.card F) p).det = mooreProdPoly p := by
  rw [det_frobeniusMooreMatrix_eq_prod_sub, mooreProdPoly_def]
  refine Finset.prod_congr rfl fun k _ ↦ Finset.prod_congr rfl fun v _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Algebra.smul_def, Polynomial.algebraMap_eq]

private lemma rowCirculant_mulVec_const_one_eq_zero {N : ℕ} [NeZero N] {R : Type*} [CommRing R]
    {a : Fin N → R} (ha : ∑ k : Fin N, a k = 0) :
    (Matrix.rowCirculant a) *ᵥ (fun _ : Fin N ↦ (1 : R)) = 0 := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.rowCirculant_apply, mul_one, Pi.zero_apply]
  rw [← ha]
  exact Fintype.sum_equiv (Equiv.subRight r) _ _ fun _ ↦ rfl

private lemma pow_mulVec_const_one_eq_zero {N : ℕ} {R : Type*} [CommRing R]
    {A : Matrix (Fin N) (Fin N) R} (hA : A *ᵥ (fun _ : Fin N ↦ (1 : R)) = 0)
    {d : ℕ} (hd : 0 < d) :
    (A ^ d) *ᵥ (fun _ : Fin N ↦ (1 : R)) = 0 := by
  rcases Nat.exists_eq_succ_of_ne_zero hd.ne' with ⟨k, rfl⟩
  rw [pow_succ, ← Matrix.mulVec_mulVec, hA, Matrix.mulVec_zero]

private lemma sum_vecMul_eq_zero_of_mulVec_const_one_eq_zero {N : ℕ} {R : Type*} [CommRing R]
    (x : Fin N → R) {B : Matrix (Fin N) (Fin N) R}
    (hB : B *ᵥ (fun _ : Fin N ↦ (1 : R)) = 0) :
    ∑ c : Fin N, (x ᵥ* B) c = 0 := by
  have hdot : ∑ c : Fin N, (x ᵥ* B) c = (x ᵥ* B) ⬝ᵥ (fun _ : Fin N ↦ (1 : R)) := by
    simp [dotProduct]
  rw [hdot, ← Matrix.dotProduct_mulVec, hB, dotProduct_zero]

private lemma rowCirculant_mul_row_zero {N : ℕ} [NeZero N] {R : Type*} [CommSemiring R]
    (x : Fin N → R) (B : Matrix (Fin N) (Fin N) R) :
    ((Matrix.rowCirculant x) * B) 0 = x ᵥ* B := by
  ext c
  simp [Matrix.mul_apply, Matrix.vecMul, dotProduct]

private lemma puncturedMooreBlock_rowCirculant_isMDSArrayCode_of_gcd
    {F : Type*} [Field F] [DecidableEq F] {q r m N : ℕ} [NeZero N] (hq : 0 < q) (hrm : r ≤ m)
    (a : Fin m → Fin N → F) (hsum : ∀ j : Fin m, ∑ k : Fin N, a j k = 0)
    (hgcd : ∀ t : Fin r ↪ Fin m, r ≠ 0 →
      Associated (EuclideanDomain.gcd
        (Matrix.frobeniusMooreMatrix q (fun k ↦ Matrix.circulantPoly (a (t k)))).det
        (Polynomial.X ^ N - 1)) (Polynomial.X - 1)) :
    TauCeti.IsMDSArrayCode
      (blockArrayCode (puncturedMooreBlock q (fun j ↦ Matrix.rowCirculant (a j)) r)) (m - r) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr0
  · rw [isMDSArrayCode_blockArrayCode_iff_isUnit_det_blockSubmatrix _ hrm]
    intro t; rw [Matrix.det_isEmpty]; exact isUnit_one
  · rw [isMDSArrayCode_blockArrayCode_iff_isUnit_blockSubmatrix _ hrm]
    intro t
    set M_pu := blockSubmatrix (puncturedMooreBlock q (fun j ↦ Matrix.rowCirculant (a j)) r) t
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet0
    obtain ⟨y, hy0, hyM⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hdet0
    apply hy0
    let y' : Fin r → Fin N → F := fun i k ↦ if h : (k : ℕ) < N - 1 then y (i, ⟨k, h⟩) else 0
    let B : Fin r → Fin r → Matrix (Fin N) (Fin N) F := fun i u ↦
      (Matrix.rowCirculant (a (t u))) ^ (q ^ (i : ℕ))
    let w : Fin r → Fin N → F := fun u ↦ ∑ i : Fin r, (y' i) ᵥ* (B i u)
    have hw_first : ∀ (u : Fin r) (c : Fin (N - 1)),
        w u (Fin.castLE (Nat.sub_le N 1) c) = 0 := fun u c ↦ by
      have hyMc := congrFun hyM (u, c)
      simp only [Pi.zero_apply, Matrix.vecMul, dotProduct, M_pu, blockSubmatrix_apply,
        puncturedMooreBlock_apply, punctureMatrix_apply, Fintype.sum_prod_type] at hyMc
      rw [← hyMc]; simp only [w, Finset.sum_apply, Matrix.vecMul, dotProduct]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      let emb : Fin (N - 1) ↪ Fin N := ⟨Fin.castLE (Nat.sub_le N 1), Fin.castLE_injective _⟩
      have hsub : ∑ k : Fin N, y' i k * B i u k (Fin.castLE (Nat.sub_le N 1) c) =
          ∑ k ∈ Finset.univ.map emb, y' i k * B i u k (Fin.castLE (Nat.sub_le N 1) c) := by
        refine (Finset.sum_subset (Finset.subset_univ _) fun k _ hnot ↦ ?_).symm
        have hge : ¬ (k : ℕ) < N - 1 := fun hlt ↦
          hnot (Finset.mem_map.mpr ⟨⟨k, hlt⟩, Finset.mem_univ _, rfl⟩)
        simp [y', hge]
      rw [hsub, Finset.sum_map]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      change y' i (Fin.castLE (Nat.sub_le N 1) l) *
        B i u (Fin.castLE (Nat.sub_le N 1) l) (Fin.castLE (Nat.sub_le N 1) c) = _
      simp [y', l.is_lt, B]
    have hw_sum : ∀ u : Fin r, ∑ c : Fin N, w u c = 0 := fun u ↦ by
      simp only [w, Finset.sum_apply]; rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun i _ ↦ sum_vecMul_eq_zero_of_mulVec_const_one_eq_zero (y' i)
        (pow_mulVec_const_one_eq_zero (rowCirculant_mulVec_const_one_eq_zero (hsum (t u)))
          (Nat.pow_pos hq))
    have hw_zero : ∀ u : Fin r, w u = 0 := fun u ↦ by
      let lastIdx : Fin N := ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩
      have hlast : w u lastIdx = 0 := by
        have hsum_u := hw_sum u
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ lastIdx)] at hsum_u
        have herase : ∑ c ∈ Finset.univ.erase lastIdx, w u c = 0 :=
          Finset.sum_eq_zero fun c hc ↦ by
            have hne : (c : ℕ) ≠ N - 1 := fun h ↦ (Finset.mem_erase.mp hc).1 (Fin.ext h)
            exact hw_first u ⟨c, by have := c.is_lt; omega⟩
        rwa [herase, add_zero] at hsum_u
      ext c
      by_cases hlt : (c : ℕ) < N - 1
      · exact hw_first u ⟨c, hlt⟩
      · have hc_eq : c = lastIdx := Fin.ext (by change (c : ℕ) = N - 1; have := c.is_lt; omega)
        rw [hc_eq, hlast, Pi.zero_apply]
    let f : Fin r → F[X] := fun i ↦ Matrix.circulantPoly (y' i)
    let p : Fin r → F[X] := fun u ↦ Matrix.circulantPoly (a (t u))
    let P : Matrix (Fin r) (Fin r) F[X] := Matrix.frobeniusMooreMatrix q p
    have haeval_fP : ∀ u : Fin r,
        Polynomial.aeval (circulantShiftMatrix N F) ((f ᵥ* P) u) = 0 := fun u ↦ by
      have hrow0 : (Polynomial.aeval (circulantShiftMatrix N F) ((f ᵥ* P) u)) 0 = w u := by
        simp only [Matrix.vecMul, dotProduct, P, Matrix.frobeniusMooreMatrix_apply, map_sum,
          map_mul, map_pow, f, p, aeval_circulantShiftMatrix_circulantPoly, w, B]
        ext c
        simp only [Matrix.sum_apply, Finset.sum_apply]
        exact Finset.sum_congr rfl fun i _ ↦ congrFun (rowCirculant_mul_row_zero (y' i) (B i u)) c
      ext r₁ c₁
      rw [aeval_circulantShiftMatrix_apply_eq_row_zero,
        congrFun (hrow0.trans (hw_zero u)) (c₁ - r₁), Pi.zero_apply, Matrix.zero_apply]
    have hdvd_f : ∀ i : Fin r, (Polynomial.X ^ N - 1 : F[X]) ∣ f i * P.det := fun i ↦ by
      rw [← aeval_circulantShiftMatrix_eq_zero_iff_dvd]
      have hadj : ((f ᵥ* P) ᵥ* P.adjugate) i = f i * P.det := by
        rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one,
          Pi.smul_apply, smul_eq_mul, mul_comm]
      rw [← hadj]
      change Polynomial.aeval (circulantShiftMatrix N F)
        (∑ u : Fin r, (f ᵥ* P) u * P.adjugate u i) = 0
      rw [map_sum]
      exact Finset.sum_eq_zero fun u _ ↦ by rw [map_mul, haeval_fP u, zero_mul]
    set Φ : F[X] := Matrix.circulantPoly (fun _ : Fin N ↦ (1 : F))
    have hΦ_mul : (Polynomial.X - 1 : F[X]) * Φ = Polynomial.X ^ N - 1 :=
      Matrix.X_sub_one_mul_circulantPoly_const_one N
    have hX1_ne : (Polynomial.X - 1 : F[X]) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
    have hΦ_deg : Φ.natDegree = N - 1 := by
      have hlt : Φ.natDegree < N := Matrix.natDegree_circulantPoly_lt (NeZero.pos N) _
      have hle : N - 1 ≤ Φ.natDegree := by
        refine Polynomial.le_natDegree_of_ne_zero ?_
        rw [Matrix.coeff_circulantPoly, dite_eq_left_iff.mpr fun h ↦
          absurd (Nat.sub_lt (NeZero.pos N) Nat.one_pos) h]
        exact one_ne_zero
      omega
    have hgt := hgcd t hr0.ne'
    obtain ⟨Q, hQ⟩ : (Polynomial.X - 1 : F[X]) ∣ P.det :=
      (hgt.symm.dvd).trans (EuclideanDomain.gcd_dvd_left _ _)
    set d := EuclideanDomain.gcd Φ Q
    have hd_unit : IsUnit d := by
      have hd_Φ : (Polynomial.X - 1) * d ∣ Polynomial.X ^ N - 1 := by
        rw [← hΦ_mul]
        exact mul_dvd_mul_left _ (EuclideanDomain.gcd_dvd_left Φ Q)
      have hd_M : (Polynomial.X - 1) * d ∣ P.det := by
        rw [hQ]
        exact mul_dvd_mul_left _ (EuclideanDomain.gcd_dvd_right Φ Q)
      have hd_g : (Polynomial.X - 1) * d ∣ (Polynomial.X - 1) * 1 := by
        rw [mul_one]
        exact (EuclideanDomain.dvd_gcd hd_M hd_Φ).trans hgt.dvd
      exact isUnit_of_dvd_one ((mul_dvd_mul_iff_left hX1_ne).mp hd_g)
    have hf_zero : ∀ i : Fin r, f i = 0 := fun i ↦ by
      have hdvd_i := hdvd_f i
      rw [← hΦ_mul, hQ,
        show f i * ((Polynomial.X - 1) * Q) = (Polynomial.X - 1) * (f i * Q) by ring,
        mul_dvd_mul_iff_left hX1_ne] at hdvd_i
      have hΦ_dvd_fid : Φ ∣ f i * d := by
        change Φ ∣ f i * EuclideanDomain.gcd Φ Q
        rw [EuclideanDomain.gcd_eq_gcd_ab Φ Q]
        have hlin : f i * (Φ * EuclideanDomain.gcdA Φ Q + Q * EuclideanDomain.gcdB Φ Q) =
            Φ * (f i * EuclideanDomain.gcdA Φ Q) + (f i * Q) * EuclideanDomain.gcdB Φ Q := by ring
        rw [hlin]
        exact dvd_add (dvd_mul_right Φ _) (dvd_mul_of_dvd_left hdvd_i _)
      obtain ⟨u, hu⟩ := hd_unit
      have hΦ_dvd_fi : Φ ∣ f i := by
        have h1 : f i = (f i * d) * ↑u⁻¹ := by rw [← hu, mul_assoc, Units.mul_inv, mul_one]
        rw [h1]
        exact dvd_mul_of_dvd_left hΦ_dvd_fid _
      by_contra hfi0
      have hfi_deg : (f i).natDegree < N - 1 := by
        rw [Polynomial.natDegree_lt_iff_degree_lt hfi0, Polynomial.degree_lt_iff_coeff_zero]
        intro m' hm'
        rw [Matrix.coeff_circulantPoly]
        split_ifs with hlt
        · simp [y', not_lt.mpr hm']
        · rfl
      have hle := Polynomial.natDegree_le_of_dvd hΦ_dvd_fi hfi0
      omega
    ext ⟨i, c⟩
    have hy'_zero : y' i = 0 := Matrix.circulantPoly_eq_zero_iff.mp (hf_zero i)
    simpa [y', c.is_lt] using congrFun hy'_zero (Fin.castLE (Nat.sub_le N 1) c)

/-- Over any finite field $F$, if $r < m$, $N \ge 1$, every row-circulant block
$A_j = \mathrm{rowCirculant}(a_j)$ has zero row sum $\sum_{k=0}^{N-1} a_{j, k} = 0$, and for every
embedding $t : \mathrm{Fin}\ r \hookrightarrow \mathrm{Fin}\ m$ the Moore determinant polynomial
`mooreProdPoly (fun k ↦ Matrix.circulantPoly (a (t k)))` has greatest common divisor with $X^N - 1$
associated to $X - 1$, then the linear array code checked by
`puncturedMooreBlock (Fintype.card F) (fun j ↦ Matrix.rowCirculant (a j)) r` is an $(m, m - r)$ MDS
array code with sub-packetization level $N - 1$. -/
theorem mimiLv1_isMDSArrayCode {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {r m N : ℕ} [NeZero N] (hrm : r < m) (a : Fin m → Fin N → F)
    (hsum : ∀ j : Fin m, ∑ k : Fin N, a j k = 0)
    (hgcd : ∀ t : Fin r ↪ Fin m, Associated
      (EuclideanDomain.gcd (mooreProdPoly (fun k ↦ Matrix.circulantPoly (a (t k))))
        (Polynomial.X ^ N - 1)) (Polynomial.X - 1)) :
    TauCeti.IsMDSArrayCode
      (blockArrayCode (puncturedMooreBlock (Fintype.card F) (fun j ↦ Matrix.rowCirculant (a j)) r))
      (m - r) :=
  puncturedMooreBlock_rowCirculant_isMDSArrayCode_of_gcd Fintype.card_pos (le_of_lt hrm) a hsum
    fun t _ ↦ by rw [det_frobeniusMooreMatrix_eq_mooreProdPoly]; exact hgcd t

private lemma map_frobeniusMooreDet {R S : Type*} [CommRing R] [CommRing S]
    {n : ℕ} (φ : R →+* S) (q : ℕ) (x : Fin n → R) :
    φ (Matrix.frobeniusMooreDet q x) = Matrix.frobeniusMooreDet q (fun j ↦ φ (x j)) := by
  rw [Matrix.frobeniusMooreDet_def, Matrix.frobeniusMooreDet_def]
  refine (RingHom.map_det φ (Matrix.frobeniusMooreMatrix q x)).trans ?_
  congr 1; ext i j; simp

private lemma det_frobeniusMooreMatrix_two_eq_prod_sub_of_charTwo
    {F : Type*} [Field F] [CharP F 2] {r : ℕ} (p : Fin r → F[X]) :
    (Matrix.frobeniusMooreMatrix 2 p).det =
      ∏ k : Fin r, ∏ v : Fin k → ZMod 2,
        (p k - ∑ j : Fin k,
          Polynomial.C (ZMod.castHom (dvd_refl 2) F (v j)) *
            p (Fin.castLT j (j.is_lt.trans k.is_lt))) := by
  let ι : ZMod 2 →+* F := ZMod.castHom (dvd_refl 2) F
  let ψ : MvPolynomial (Fin r) (ZMod 2) →+* F[X] :=
    MvPolynomial.eval₂Hom (Polynomial.C.comp ι) p
  have hpoly := congrArg ψ (MvPolynomial.mooreDetPoly_eq_prod (ZMod 2) r)
  have hlhs : ψ (MvPolynomial.mooreDetPoly (ZMod 2) r) =
      (Matrix.frobeniusMooreMatrix 2 p).det := by
    rw [MvPolynomial.mooreDetPoly_def, ZMod.card 2, map_frobeniusMooreDet ψ 2 MvPolynomial.X,
      Matrix.frobeniusMooreDet_def]
    congr 1; ext j; simp [ψ]
  rw [hlhs, map_prod] at hpoly
  refine hpoly.trans (Finset.prod_congr rfl fun k _ ↦ ?_)
  rw [map_prod]
  calc
    ∏ v : Fin k → ZMod 2,
        ψ (MvPolynomial.X k + ∑ j : Fin k,
          v j • MvPolynomial.X (Fin.castLT j (j.is_lt.trans k.is_lt)))
      = ∏ v : Fin k → ZMod 2,
          (p k + ∑ j : Fin k,
            Polynomial.C (ι (v j)) * p (Fin.castLT j (j.is_lt.trans k.is_lt))) :=
      Finset.prod_congr rfl fun v _ ↦ by simp [ψ, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    _ = ∏ v : Fin k → ZMod 2,
          (p k - ∑ j : Fin k,
            Polynomial.C (ι (v j)) * p (Fin.castLT j (j.is_lt.trans k.is_lt))) := by
      have h2 : (1 : F[X]) + 1 = 0 := by
        rw [← Nat.cast_one, ← Nat.cast_add, CharP.cast_eq_zero (F[X]) 2]
      refine Finset.prod_congr rfl fun v _ ↦ ?_
      set S : F[X] := ∑ j : Fin k, Polynomial.C (ι (v j)) * p (Fin.castLT j (j.is_lt.trans k.is_lt))
      calc p k + S = (p k - S) + ((1 : F[X]) + 1) * S := by ring
        _ = p k - S := by rw [h2, zero_mul, add_zero]

private lemma det_frobeniusMooreMatrix_two_dvd_mooreProdPoly
    {F : Type*} [Field F] [Fintype F] [CharP F 2] {r : ℕ} (p : Fin r → F[X]) :
    (Matrix.frobeniusMooreMatrix 2 p).det ∣ mooreProdPoly p := by
  classical
  rw [det_frobeniusMooreMatrix_two_eq_prod_sub_of_charTwo, mooreProdPoly_def]
  let ι : ZMod 2 →+* F := ZMod.castHom (dvd_refl 2) F
  refine Finset.prod_dvd_prod_of_dvd _ _ fun k _ ↦ ?_
  let emb : (Fin k → ZMod 2) ↪ (Fin k → F) :=
    ⟨fun v j ↦ ι (v j), fun v₁ v₂ h ↦ funext fun j ↦ ι.injective (congrFun h j)⟩
  let term : (Fin k → F) → F[X] := fun w ↦
    p k - ∑ j : Fin k, Polynomial.C (w j) * p (Fin.castLT j (j.is_lt.trans k.is_lt))
  have hmap : (∏ v : Fin k → ZMod 2, term (emb v)) = ∏ w ∈ Finset.univ.map emb, term w :=
    (Finset.prod_map Finset.univ emb term).symm
  change (∏ v : Fin k → ZMod 2, term (emb v)) ∣ ∏ w : Fin k → F, term w
  rw [hmap]
  exact Finset.prod_dvd_prod_of_subset (Finset.univ.map emb) Finset.univ term (Finset.subset_univ _)

private lemma head_dvd_det_frobeniusMooreMatrix_two_of_charTwo
    {F : Type*} [Field F] [CharP F 2] {r : ℕ} (hr : r ≠ 0) (p : Fin r → F[X]) :
    p ⟨0, Nat.pos_of_ne_zero hr⟩ ∣ (Matrix.frobeniusMooreMatrix 2 p).det := by
  rw [det_frobeniusMooreMatrix_two_eq_prod_sub_of_charTwo]
  let k₀ : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
  let v₀ : Fin k₀ → ZMod 2 := fun j ↦ (Nat.not_lt_zero j.1 j.2).elim
  have huniv : (Finset.univ : Finset (Fin k₀ → ZMod 2)) = {v₀} :=
    Finset.eq_singleton_iff_unique_mem.mpr
      ⟨Finset.mem_univ _, fun v _ ↦ funext fun j ↦ (Nat.not_lt_zero j.1 j.2).elim⟩
  have hfac :
      (∏ v : Fin k₀ → ZMod 2,
        (p k₀ - ∑ j : Fin k₀,
          Polynomial.C (ZMod.castHom (dvd_refl 2) F (v j)) *
            p (Fin.castLT j (j.is_lt.trans k₀.is_lt)))) = p k₀ := by
    rw [huniv, Finset.prod_singleton]
    have hsum0 : (∑ j : Fin k₀,
        Polynomial.C (ZMod.castHom (dvd_refl 2) F (v₀ j)) *
          p (Fin.castLT j (j.is_lt.trans k₀.is_lt))) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ (Nat.not_lt_zero j.1 j.2).elim
    rw [hsum0, sub_zero]
  rw [← hfac]
  exact Finset.dvd_prod_of_mem _ (Finset.mem_univ k₀)

/-- Over **any** finite field $F$ of characteristic $2$, if $r < m$, $N \ge 1$, every row-circulant
block $A_j = \mathrm{rowCirculant}(a_j)$ has zero row sum $\sum_{k=0}^{N-1} a_{j, k} = 0$, and for
every embedding $t : \mathrm{Fin}\ r \hookrightarrow \mathrm{Fin}\ m$ the Moore determinant
polynomial `mooreProdPoly (fun k ↦ Matrix.circulantPoly (a (t k)))` has greatest common divisor
with $X^N - 1$ associated to $X - 1$, then the linear array code checked by the binary-exponent
grid `puncturedMooreBlock 2 (fun j ↦ Matrix.rowCirculant (a j)) r` is an $(m, m - r)$ MDS array
code with sub-packetization level $N - 1$. -/
theorem mimiLv1_charTwo_zeroRowSum_isMDSArrayCode
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {r m N : ℕ} [NeZero N] (hrm : r < m) (a : Fin m → Fin N → F)
    (hsum : ∀ j : Fin m, ∑ k : Fin N, a j k = 0)
    (hgcd : ∀ t : Fin r ↪ Fin m, Associated
      (EuclideanDomain.gcd (mooreProdPoly (fun k ↦ Matrix.circulantPoly (a (t k))))
        (Polynomial.X ^ N - 1)) (Polynomial.X - 1)) :
    TauCeti.IsMDSArrayCode
      (blockArrayCode (puncturedMooreBlock 2 (fun j ↦ Matrix.rowCirculant (a j)) r)) (m - r) := by
  refine puncturedMooreBlock_rowCirculant_isMDSArrayCode_of_gcd Nat.two_pos (le_of_lt hrm) a hsum
    fun t hr0 ↦ ?_
  set p : Fin r → F[X] := fun k ↦ Matrix.circulantPoly (a (t k))
  let k₀ : Fin r := ⟨0, Nat.pos_of_ne_zero hr0⟩
  have hp0_eval1 : (p k₀).eval 1 = 0 := by rw [Matrix.circulantPoly_eval_one, hsum (t k₀)]
  have hX1_dvd_P2 : (Polynomial.X - 1 : F[X]) ∣ (Matrix.frobeniusMooreMatrix 2 p).det :=
    (Polynomial.dvd_iff_isRoot.mpr hp0_eval1).trans
      (head_dvd_det_frobeniusMooreMatrix_two_of_charTwo hr0 p)
  have hX1_dvd_XN : (Polynomial.X - 1 : F[X]) ∣ (Polynomial.X ^ N - 1 : F[X]) :=
    ⟨Matrix.circulantPoly (fun _ : Fin N ↦ (1 : F)),
      (Matrix.X_sub_one_mul_circulantPoly_const_one N).symm⟩
  apply associated_of_dvd_dvd
  · exact (EuclideanDomain.dvd_gcd
      ((EuclideanDomain.gcd_dvd_left _ _).trans (det_frobeniusMooreMatrix_two_dvd_mooreProdPoly p))
      (EuclideanDomain.gcd_dvd_right _ _)).trans (hgcd t).dvd
  · exact EuclideanDomain.dvd_gcd hX1_dvd_P2 hX1_dvd_XN

/-- Over $\mathbb{F}_2 = \mathrm{ZMod}\ 2$, if $r < m$, $N \ge 1$, every $a_j \in \mathbb{F}_2^N$
has even circulant weight $t$, and every $r$-subset satisfies the Moore polynomial $\gcd$
condition, then `blockArrayCode (puncturedMooreBlock 2 (fun j ↦ Matrix.rowCirculant (a j)) r)` is
an $(m, m - r)$ MDS array code with sub-packetization level $N - 1$. -/
theorem mimiLv1_evenWeight_zmod2_isMDSArrayCode
    {r m N t : ℕ} [NeZero N] (hrm : r < m) (a : Fin m → Fin N → ZMod 2)
    (hw : ∀ j : Fin m, IsCirculantWeight t (a j)) (ht : Even t)
    (hgcd : ∀ tEmb : Fin r ↪ Fin m, Associated
      (EuclideanDomain.gcd (mooreProdPoly (fun k ↦ Matrix.circulantPoly (a (tEmb k))))
        (Polynomial.X ^ N - 1)) (Polynomial.X - 1)) :
    TauCeti.IsMDSArrayCode
      (blockArrayCode (puncturedMooreBlock 2 (fun j ↦ Matrix.rowCirculant (a j)) r)) (m - r) := by
  have hzmod2_eq_one : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by intro x; revert x; decide
  refine mimiLv1_charTwo_zeroRowSum_isMDSArrayCode hrm a (fun j ↦ ?_) hgcd
  have hsub : ∑ k : Fin N, a j k =
      ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ a j k ≠ 0), a j k :=
    (Finset.sum_subset (Finset.subset_univ _) fun k _ hk ↦ by simpa using hk).symm
  have hones : ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ a j k ≠ 0), a j k =
      ∑ _k ∈ Finset.univ.filter (fun k : Fin N ↦ a j k ≠ 0), (1 : ZMod 2) :=
    Finset.sum_congr rfl fun k hk ↦ hzmod2_eq_one _ (Finset.mem_filter.mp hk).2
  obtain ⟨d, hd⟩ := ht
  rw [hsub, hones, Finset.sum_const, (isCirculantWeight_def t (a j)).mp (hw j), hd, nsmul_eq_mul,
    mul_one, ← two_mul, Nat.cast_mul, CharP.cast_eq_zero (ZMod 2) 2, zero_mul]

/-- Over any finite field $F$ of characteristic $2$, if $r < m$, $N \ge 1$, every exponent index
set $I_j \subseteq \mathbb{Z}_N$ has even cardinality, and every $r$-subset satisfies the Moore
polynomial $\gcd$ condition, then the $1$-punctured binary-exponent Moore block matrix of
`cmOfIndexSet F (I j)` checks an $(m, m - r)$ MDS array code with sub-packetization level
$N - 1$. -/
theorem mimiLv1_charTwo_cmOfIndexSet_isMDSArrayCode
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {r m N : ℕ} [NeZero N] (hrm : r < m) (I : Fin m → Finset (ZMod N))
    (heven : ∀ j : Fin m, Even (I j).card)
    (hgcd : ∀ t : Fin r ↪ Fin m, Associated
      (EuclideanDomain.gcd (mooreProdPoly (fun k ↦ Matrix.circulantPoly (indexVec F (I (t k)))))
        (Polynomial.X ^ N - 1)) (Polynomial.X - 1)) :
    TauCeti.IsMDSArrayCode
      (blockArrayCode (puncturedMooreBlock 2 (fun j ↦ cmOfIndexSet F (I j)) r)) (m - r) := by
  simp_rw [cmOfIndexSet_def]
  exact mimiLv1_charTwo_zeroRowSum_isMDSArrayCode hrm (fun j ↦ indexVec F (I j))
    (fun j ↦ sum_indexVec_eq_zero_of_even (heven j)) hgcd

private def twoTermVec {F : Type*} [Zero F] (u v : F) : Fin 5 → F := ![0, 0, 0, u, v]

private lemma isCirculantWeight_twoTermVec {F : Type*} [Zero F] [DecidableEq F]
    {u v : F} (hu : u ≠ 0) (hv : v ≠ 0) :
    IsCirculantWeight 2 (twoTermVec u v) := by
  rw [isCirculantWeight_def]
  have hfilter : (Finset.univ.filter fun k : Fin 5 ↦ twoTermVec u v k ≠ 0) =
      ({3, 4} : Finset (Fin 5)) := by
    ext k
    rw [Finset.mem_filter]
    fin_cases k
    · simp [twoTermVec]
    · simp [twoTermVec]
    · simp [twoTermVec]
    · simp [twoTermVec, hu]
    · simp [twoTermVec, hv]
  rw [hfilter]
  decide

private lemma circulantPoly_twoTermVec {F : Type*} [CommSemiring F] (u v : F) :
    Matrix.circulantPoly (twoTermVec u v) =
      Polynomial.X ^ 3 * (Polynomial.C u + Polynomial.C v * Polynomial.X) := by
  rw [Matrix.circulantPoly_def, Fin.sum_univ_five]
  change Polynomial.C 0 * Polynomial.X ^ 0 + Polynomial.C 0 * Polynomial.X ^ 1 +
      Polynomial.C 0 * Polynomial.X ^ 2 + Polynomial.C u * Polynomial.X ^ 3 +
      Polynomial.C v * Polynomial.X ^ 4 = _
  simp only [map_zero, zero_mul, zero_add]
  ring

private lemma isCoprime_linear_X_pow_five_sub_one {F : Type*} [Field F]
    (hpow5 : ∀ x : F, x ^ 5 = 1 → x = 1) {u v : F} (huv : u + v ≠ 0) :
    IsCoprime (Polynomial.C u + Polynomial.C v * Polynomial.X) (Polynomial.X ^ 5 - 1 : F[X]) := by
  by_cases hv : v = 0
  · subst hv
    have hu : u ≠ 0 := by simpa using huv
    refine ⟨Polynomial.C u⁻¹, 0, ?_⟩
    rw [map_zero, zero_mul, add_zero, zero_mul, add_zero, ← map_mul, inv_mul_cancel₀ hu, map_one]
  · set γ : F := -u / v
    have hγ1 : γ ≠ 1 := fun h1 ↦ by
      have huv1 : -u = 1 * v := (div_eq_iff hv).mp h1
      exact huv (by linear_combination -huv1)
    have hγ5 : γ ^ 5 - 1 ≠ 0 := fun h0 ↦ hγ1 (hpow5 γ (sub_eq_zero.mp h0))
    let q : F[X] :=
      Polynomial.X ^ 4 + Polynomial.C γ * Polynomial.X ^ 3 +
        Polynomial.C (γ ^ 2) * Polynomial.X ^ 2 + Polynomial.C (γ ^ 3) * Polynomial.X +
        Polynomial.C (γ ^ 4)
    have hlin_eq : Polynomial.C u + Polynomial.C v * Polynomial.X =
        Polynomial.C v * (Polynomial.X - Polynomial.C γ) := by
      have hvγ : v * γ = -u := mul_div_cancel₀ (-u) hv
      calc Polynomial.C u + Polynomial.C v * Polynomial.X
          = Polynomial.C v * Polynomial.X - Polynomial.C (-u) := by
            rw [map_neg, sub_neg_eq_add, add_comm]
        _ = Polynomial.C v * Polynomial.X - Polynomial.C (v * γ) := by rw [hvγ]
        _ = Polynomial.C v * (Polynomial.X - Polynomial.C γ) := by rw [map_mul]; ring
    rw [hlin_eq]
    refine ⟨-Polynomial.C (v⁻¹ * (γ ^ 5 - 1)⁻¹) * q, Polynomial.C (γ ^ 5 - 1)⁻¹, ?_⟩
    have hv_inv : v⁻¹ * v = 1 := inv_mul_cancel₀ hv
    have hγ_inv : (γ ^ 5 - 1)⁻¹ * (γ ^ 5 - 1) = 1 := inv_mul_cancel₀ hγ5
    have hdiv : (Polynomial.X ^ 5 - 1 : F[X]) - q * (Polynomial.X - Polynomial.C γ) =
        Polynomial.C (γ ^ 5 - 1) := by
      simp only [q, map_sub, map_pow, map_one]
      ring
    calc (-Polynomial.C (v⁻¹ * (γ ^ 5 - 1)⁻¹) * q) *
            (Polynomial.C v * (Polynomial.X - Polynomial.C γ)) +
          Polynomial.C (γ ^ 5 - 1)⁻¹ * (Polynomial.X ^ 5 - 1)
        = Polynomial.C (γ ^ 5 - 1)⁻¹ *
            ((Polynomial.X ^ 5 - 1) -
              Polynomial.C (v⁻¹ * v) * (q * (Polynomial.X - Polynomial.C γ))) := by
          simp only [map_mul]; ring
      _ = Polynomial.C (γ ^ 5 - 1)⁻¹ * Polynomial.C (γ ^ 5 - 1) := by
          rw [hv_inv, map_one, one_mul, hdiv]
      _ = 1 := by rw [← map_mul, hγ_inv, map_one]

private def SingleRootAtOneFactor (N : ℕ) {F : Type*} [CommRing F] (P : F[X]) : Prop :=
  ∃ Q : F[X], P = Q * (Polynomial.X - 1) ∧ IsCoprime Q (Polynomial.X ^ N - 1)

private lemma singleRootAtOneFactor_mul_left {N : ℕ} {F : Type*} [CommRing F]
    {A B : F[X]} (hA : IsCoprime A (Polynomial.X ^ N - 1)) (hB : SingleRootAtOneFactor N B) :
    SingleRootAtOneFactor N (A * B) := by
  obtain ⟨Q, rfl, hQ⟩ := hB
  exact ⟨A * Q, (mul_assoc A Q _).symm, hA.mul_left hQ⟩

private lemma singleRootAtOneFactor_mul_right {N : ℕ} {F : Type*} [CommRing F]
    {A B : F[X]} (hA : SingleRootAtOneFactor N A) (hB : IsCoprime B (Polynomial.X ^ N - 1)) :
    SingleRootAtOneFactor N (A * B) := by
  obtain ⟨Q, rfl, hQ⟩ := hA
  exact ⟨Q * B, by ring, hQ.mul_left hB⟩

private lemma associated_gcd_of_singleRootAtOneFactor {F : Type*} [Field F] [DecidableEq F]
    {N : ℕ} {P : F[X]} (hP : SingleRootAtOneFactor N P) :
    Associated (EuclideanDomain.gcd P (Polynomial.X ^ N - 1)) (Polynomial.X - 1) := by
  obtain ⟨Q, rfl, A, B, hAB⟩ := hP
  set g := EuclideanDomain.gcd (Q * (Polynomial.X - 1)) (Polynomial.X ^ N - 1)
  have hX1_dvd_XN : (Polynomial.X - 1 : F[X]) ∣ Polynomial.X ^ N - 1 :=
    ⟨Matrix.circulantPoly (fun _ : Fin N ↦ (1 : F)),
      (Matrix.X_sub_one_mul_circulantPoly_const_one N).symm⟩
  apply associated_of_dvd_dvd
  · have hg1 : g ∣ Q * (Polynomial.X - 1) := EuclideanDomain.gcd_dvd_left _ _
    have hg2 : g ∣ Polynomial.X ^ N - 1 := EuclideanDomain.gcd_dvd_right _ _
    have hlin : Polynomial.X - 1 =
        A * (Q * (Polynomial.X - 1)) +
          (B * (Polynomial.X - 1)) * (Polynomial.X ^ N - 1) := by
      linear_combination -(Polynomial.X - 1) * hAB
    exact hlin ▸ dvd_add (dvd_mul_of_dvd_right hg1 _) (dvd_mul_of_dvd_right hg2 _)
  · exact EuclideanDomain.dvd_gcd (dvd_mul_left _ _) hX1_dvd_XN

/-- Over any finite field $F$ of cardinality $4$ (so $\mathrm{char}(F) = 2$ and $\gcd(5, |F|) =
1$), there exist three vectors $a_0, a_1, a_2 \in F^5$ of even circulant weight $t = 2$ satisfying
the $2$-block Moore polynomial $\gcd$ condition for every $2$-element subset while the
$1$-punctured binary-exponent Moore code
`blockArrayCode (puncturedMooreBlock 2 (fun j ↦ Matrix.rowCirculant (a j)) 2)` fails to be a
$(3, 1)$ MDS array code. -/
theorem charTwo_evenWeight_mimiLv1_not_isMDSArrayCode_of_card_eq_four
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : Fintype.card F = 4) :
    CharP F 2 ∧
    Nat.Coprime 5 (Fintype.card F) ∧
    ∃ a : Fin 3 → Fin 5 → F,
      (∀ j : Fin 3, IsCirculantWeight 2 (a j)) ∧
      (∀ emb : Fin 2 ↪ Fin 3,
        Associated
          (EuclideanDomain.gcd
            (mooreProdPoly (fun k ↦ Matrix.circulantPoly (a (emb k))))
            (Polynomial.X ^ 5 - 1))
          (Polynomial.X - 1)) ∧
      ¬ TauCeti.IsMDSArrayCode
          (blockArrayCode (puncturedMooreBlock 2 (fun j ↦ Matrix.rowCirculant (a j)) 2))
          (3 - 2) := by
  have hF_nat : Nat.card F = 4 := by rwa [Nat.card_eq_fintype_card]
  have h2_zero : (2 : F) = 0 := TauCeti.two_eq_zero_of_natCard_eq_four hF_nat
  have hchar : CharP F 2 := ⟨fun n ↦ by
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · refine ⟨fun _ ↦ Nat.dvd_of_mod_eq_zero h0, fun ⟨k, hk⟩ ↦ ?_⟩
      rw [hk, Nat.cast_mul, Nat.cast_two, h2_zero, zero_mul]
    · refine ⟨fun hn ↦ ?_, fun hdvd ↦ absurd (Nat.mod_eq_zero_of_dvd hdvd) (by omega)⟩
      have hdiv := (Nat.div_add_mod n 2).symm
      rw [h1] at hdiv
      have hcast : (n : F) = 1 := by
        rw [hdiv, Nat.cast_add, Nat.cast_mul, Nat.cast_two, h2_zero, zero_mul, zero_add,
          Nat.cast_one]
      exact absurd (hn.symm.trans hcast) zero_ne_one⟩
  have hcop5 : Nat.Coprime 5 (Fintype.card F) := by rw [hF]; decide
  obtain ⟨ω, hω⟩ := TauCeti.exists_sq_add_self_add_one_eq_zero_of_natCard_eq_four hF_nat
  obtain ⟨hω0, hω1⟩ :=
    (TauCeti.sq_add_self_add_one_eq_zero_iff_of_natCard_eq_four hF_nat).mp hω
  have hω_add1_ne0 : ω + 1 ≠ 0 := fun h ↦ hω1 (by linear_combination h - h2_zero)
  have hω_cube : ω ^ 3 = 1 := TauCeti.pow_three_eq_one_of_sq_add_self_add_one_eq_zero hω
  have huniv : (Finset.univ : Finset F) = {0, 1, ω, ω ^ 2} :=
    TauCeti.univ_eq_zero_one_root_sq hF_nat hω
  have hpow5 : ∀ x : F, x ^ 5 = 1 → x = 1 := fun x hx ↦ by
    by_cases hx0 : x = 0
    · exfalso; rw [hx0, zero_pow (by decide : 5 ≠ 0)] at hx; exact zero_ne_one hx
    · have hx3 : x ^ 3 = 1 := by simpa [hF] using FiniteField.pow_card_sub_one_eq_one x hx0
      calc x = x ^ 5 * x := by rw [hx, one_mul]
        _ = (x ^ 3) ^ 2 := by ring
        _ = 1 := by rw [hx3, one_pow]
  let uCoeff : Fin 3 → F := fun j ↦ if j.1 = 0 then 1 else if j.1 = 1 then ω else 1
  let vCoeff : Fin 3 → F := fun j ↦ if j.1 = 0 then 1 else ω + 1
  let a : Fin 3 → Fin 5 → F := fun j ↦ twoTermVec (uCoeff j) (vCoeff j)
  refine ⟨hchar, hcop5, a, ?_, ?_, ?_⟩
  · intro j
    fin_cases j
    · exact isCirculantWeight_twoTermVec one_ne_zero one_ne_zero
    · exact isCirculantWeight_twoTermVec hω0 hω_add1_ne0
    · exact isCirculantWeight_twoTermVec one_ne_zero hω_add1_ne0
  · intro emb
    set i : Fin 3 := emb 0
    set j : Fin 3 := emb 1
    have hij : i ≠ j := emb.injective.ne (by decide)
    have h0_not_mem : (0 : F) ∉ ({1, ω, ω ^ 2} : Finset F) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨zero_ne_one, hω0.symm, fun h ↦ hω0 (sq_eq_zero_iff.mp h.symm)⟩
    have h1_not_mem : (1 : F) ∉ ({ω, ω ^ 2} : Finset F) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hω1.symm, fun h ↦ hω0 (by linear_combination h + hω - h2_zero)⟩
    have hω_not_mem : ω ∉ ({ω ^ 2} : Finset F) := by
      simp only [Finset.mem_singleton]
      exact fun h ↦ hω1 (mul_right_cancel₀ hω0 (by linear_combination -h))
    let lin : F → F → F[X] := fun u v ↦ Polynomial.C u + Polynomial.C v * Polynomial.X
    have hmoore_eq :
        mooreProdPoly (fun k : Fin 2 ↦ Matrix.circulantPoly (a (emb k))) =
          Polynomial.X ^ 15 *
            (lin (uCoeff i) (vCoeff i) *
              (lin (uCoeff j) (vCoeff j) *
                (lin (uCoeff j - uCoeff i) (vCoeff j - vCoeff i) *
                  (lin (uCoeff j - ω * uCoeff i) (vCoeff j - ω * vCoeff i) *
                    lin (uCoeff j - ω ^ 2 * uCoeff i) (vCoeff j - ω ^ 2 * vCoeff i))))) := by
      rw [mooreProdPoly_def, Fin.prod_univ_two]
      have hk0 :
          (∏ v : Fin (0 : Fin 2) → F, (Matrix.circulantPoly (a i) -
            ∑ l : Fin (0 : Fin 2), Polynomial.C (v l) *
              Matrix.circulantPoly (a (emb (Fin.castLT l (l.is_lt.trans (0 : Fin 2).is_lt)))))) =
            Polynomial.X ^ 3 * lin (uCoeff i) (vCoeff i) := by
        have huniv0 : (Finset.univ : Finset (Fin (0 : Fin 2) → F)) = {Fin.elim0} :=
          Finset.eq_singleton_iff_unique_mem.mpr
            ⟨Finset.mem_univ _, fun v _ ↦ funext fun l ↦ l.elim0⟩
        rw [huniv0, Finset.prod_singleton]; simp [a, circulantPoly_twoTermVec, lin]
      have hk1 :
          (∏ v : Fin (1 : Fin 2) → F, (Matrix.circulantPoly (a j) -
            ∑ l : Fin (1 : Fin 2), Polynomial.C (v l) *
              Matrix.circulantPoly (a (emb (Fin.castLT l (l.is_lt.trans (1 : Fin 2).is_lt)))))) =
            ∏ c : F,
              (Polynomial.X ^ 3 * lin (uCoeff j - c * uCoeff i) (vCoeff j - c * vCoeff i)) := by
        refine Fintype.prod_equiv (Equiv.funUnique (Fin 1) F) _ _ fun v ↦ ?_
        change Matrix.circulantPoly (a j) -
          ∑ l : Fin 1, Polynomial.C (v l) * Matrix.circulantPoly (a (emb ⟨l.1, by omega⟩)) =
          Polynomial.X ^ 3 * lin (uCoeff j - v 0 * uCoeff i) (vCoeff j - v 0 * vCoeff i)
        rw [Fin.sum_univ_one]
        change Matrix.circulantPoly (a j) - Polynomial.C (v 0) * Matrix.circulantPoly (a i) = _
        simp only [a, circulantPoly_twoTermVec, lin, map_sub, map_mul]
        ring
      change (∏ v : Fin (0 : Fin 2) → F, _) * (∏ v : Fin (1 : Fin 2) → F, _) = _
      rw [hk0, hk1, huniv, Finset.prod_insert h0_not_mem, Finset.prod_insert h1_not_mem,
        Finset.prod_insert hω_not_mem, Finset.prod_singleton]
      simp only [zero_mul, sub_zero, one_mul]
      ring
    have hX15_cop : IsCoprime (Polynomial.X ^ 15 : F[X]) (Polynomial.X ^ 5 - 1) :=
      (show IsCoprime (Polynomial.X : F[X]) (Polynomial.X ^ 5 - 1) from
        ⟨Polynomial.X ^ 4, -1, by ring⟩).pow_left
    have hcharP : (2 : F[X]) = 0 := by rw [← Polynomial.C_ofNat, h2_zero, map_zero]
    have hsingle_lin : ∀ {u v : F}, u = v → v ≠ 0 → SingleRootAtOneFactor 5 (lin u v) := by
      intro u v huv hv0; subst huv
      refine ⟨Polynomial.C u, ?_, ⟨Polynomial.C u⁻¹, 0, ?_⟩⟩
      · calc Polynomial.C u + Polynomial.C u * Polynomial.X
            = Polynomial.C u * (Polynomial.X - 1) + 2 * Polynomial.C u := by ring
          _ = Polynomial.C u * (Polynomial.X - 1) := by rw [hcharP, zero_mul, add_zero]
      · rw [zero_mul, add_zero, ← map_mul, inv_mul_cancel₀ hv0, map_one]
    have hcop_lin : ∀ {u v : F}, u + v ≠ 0 → IsCoprime (lin u v) (Polynomial.X ^ 5 - 1) :=
      fun huv ↦ isCoprime_linear_X_pow_five_sub_one hpow5 huv
    rw [hmoore_eq]; clear hmoore_eq
    apply associated_gcd_of_singleRootAtOneFactor
    apply singleRootAtOneFactor_mul_left hX15_cop
    revert hij; generalize (i : Fin 3) = i', (j : Fin 3) = j'; intro hij
    fin_cases i' <;> fin_cases j' <;> try exact False.elim (hij rfl)
    · dsimp [uCoeff, vCoeff]
      refine singleRootAtOneFactor_mul_right (hsingle_lin rfl one_ne_zero)
        ((hcop_lin ?_).mul_left ((hcop_lin ?_).mul_left ((hcop_lin ?_).mul_left (hcop_lin ?_))))
      · exact fun h ↦ one_ne_zero (by linear_combination h - ω * h2_zero)
      · exact fun h ↦ one_ne_zero (by linear_combination -h + ω * h2_zero)
      · exact fun h ↦ one_ne_zero (by linear_combination h)
      · exact fun h ↦ one_ne_zero (by linear_combination h + (ω ^ 2 - ω) * h2_zero)
    · dsimp [uCoeff, vCoeff]
      refine singleRootAtOneFactor_mul_right (hsingle_lin rfl one_ne_zero)
        ((hcop_lin ?_).mul_left ((hcop_lin ?_).mul_left ((hcop_lin ?_).mul_left (hcop_lin ?_))))
      · exact fun h ↦ hω0 (by linear_combination h - h2_zero)
      · exact fun h ↦ hω0 (by linear_combination h)
      · exact fun h ↦ hω0 (by linear_combination -h + h2_zero)
      · exact fun h ↦ hω0 (by linear_combination h + (ω ^ 2 - 1) * h2_zero)
    · dsimp [uCoeff, vCoeff]
      refine singleRootAtOneFactor_mul_left (hcop_lin ?_)
        (singleRootAtOneFactor_mul_right (hsingle_lin rfl one_ne_zero)
          ((hcop_lin ?_).mul_left ((hcop_lin ?_).mul_left (hcop_lin ?_))))
      · exact fun h ↦ one_ne_zero (by linear_combination h - ω * h2_zero)
      · exact fun h ↦ one_ne_zero (by linear_combination h + ω * h2_zero)
      · exact fun h ↦ hω0 (by linear_combination -h + (-ω ^ 2 + 1) * h2_zero)
      · exact fun h ↦ hω_add1_ne0 (by linear_combination h + (2 * ω - 1) * hω)
    · dsimp [uCoeff, vCoeff]
      refine singleRootAtOneFactor_mul_left (hcop_lin ?_)
        (singleRootAtOneFactor_mul_left (hcop_lin ?_)
          (singleRootAtOneFactor_mul_left (hcop_lin ?_)
            (singleRootAtOneFactor_mul_right (hsingle_lin (by ring) ?_) (hcop_lin ?_))))
      · exact fun h ↦ one_ne_zero (by linear_combination h - ω * h2_zero)
      · exact fun h ↦ hω0 (by linear_combination h - h2_zero)
      · exact fun h ↦ hω1 (sub_eq_zero.mp (by linear_combination -h))
      · exact fun h ↦ hω0 (by linear_combination h + hω - h2_zero)
      · exact fun h ↦
          one_ne_zero (α := F) (by linear_combination h + (2 * ω - 1) * hω - ω * h2_zero)
    · dsimp [uCoeff, vCoeff]
      refine singleRootAtOneFactor_mul_left (hcop_lin ?_)
        (singleRootAtOneFactor_mul_right (hsingle_lin rfl one_ne_zero)
          ((hcop_lin ?_).mul_left ((hcop_lin ?_).mul_left (hcop_lin ?_))))
      · exact fun h ↦ hω0 (by linear_combination h - h2_zero)
      · exact fun h ↦ hω0 (by linear_combination -h)
      · exact fun h ↦ hω_add1_ne0 (by linear_combination h + hω + (ω - 1) * h2_zero)
      · exact fun h ↦ one_ne_zero (by linear_combination h + (ω + 1) * hω - (ω + 1) * h2_zero)
    · dsimp [uCoeff, vCoeff]
      refine singleRootAtOneFactor_mul_left (hcop_lin ?_)
        (singleRootAtOneFactor_mul_left (hcop_lin ?_)
          (singleRootAtOneFactor_mul_left (hcop_lin ?_)
            (singleRootAtOneFactor_mul_left (hcop_lin ?_)
              (hsingle_lin (by linear_combination hω_cube) ?_))))
      · exact fun h ↦ hω0 (by linear_combination h - h2_zero)
      · exact fun h ↦ one_ne_zero (by linear_combination h - ω * h2_zero)
      · exact fun h ↦ hω1 (sub_eq_zero.mp (by linear_combination h))
      · exact fun h ↦ hω0 (by linear_combination h + hω - h2_zero)
      · exact fun h ↦ one_ne_zero (by linear_combination h + hω_cube + hω - ω * h2_zero)
  · intro hmds
    rw [isMDSArrayCode_blockArrayCode_iff_isUnit_blockSubmatrix _ (by decide : 2 ≤ 3)] at hmds
    let emb01 : Fin 2 ↪ Fin 3 := ⟨![0, 1], by intro x y h; fin_cases x <;> fin_cases y <;> simp_all⟩
    have hunit := hmds emb01
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hunit
    let v : Fin 2 × Fin (5 - 1) → F := fun p ↦
      if p.1 = 0 ∧ p.2 = 2 then 1 else if p.1 = 1 ∧ p.2 = 2 then ω else 0
    have hv0 : v ≠ 0 := fun h ↦ one_ne_zero (α := F) (by simpa [v] using congrFun h (0, 2))
    apply hunit
    refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv0, ?_⟩
    ext ⟨i, r⟩
    have hemb0 : emb01 0 = 0 := rfl; have hemb1 : emb01 1 = 1 := rfl
    have hv_eval :
        puncturedMooreBlock 2 (fun j ↦ Matrix.rowCirculant (a j)) 2 i 0 r 2 * 1 +
        puncturedMooreBlock 2 (fun j ↦ Matrix.rowCirculant (a j)) 2 i 1 r 2 * ω = 0 := by
      simp only [puncturedMooreBlock_apply, punctureMatrix_apply]
      fin_cases i
      · change (Matrix.rowCirculant (a 0) ^ (2 ^ 0)) _ _ * 1 +
          (Matrix.rowCirculant (a 1) ^ (2 ^ 0)) _ _ * ω = 0
        simp only [pow_zero, pow_one, Matrix.rowCirculant_apply]
        fin_cases r <;> dsimp [a, twoTermVec, uCoeff, vCoeff, Fin.castLE] <;>
          (try simp_rw [Fin.val_zero]) <;> (try simp_rw [Fin.val_one]) <;> (try dsimp)
        · ring
        · ring
        · ring
        · linear_combination hω
      · change (Matrix.rowCirculant (a 0) ^ (2 ^ 1)) _ _ * 1 +
          (Matrix.rowCirculant (a 1) ^ (2 ^ 1)) _ _ * ω = 0
        simp only [pow_one, sq, Matrix.mul_apply, Fin.sum_univ_five, Matrix.rowCirculant_apply]
        fin_cases r <;> dsimp [a, twoTermVec, uCoeff, vCoeff, Fin.castLE] <;>
          simp_rw [Fin.val_zero] <;> simp_rw [Fin.val_one] <;> dsimp
        · linear_combination (1 + ω ^ 2 * (ω + 1)) * h2_zero
        · linear_combination hω_cube + h2_zero
        · ring
        · ring
    change (∑ p : Fin 2 × Fin 4,
      (blockSubmatrix (puncturedMooreBlock 2 (fun j ↦ Matrix.rowCirculant (a j)) 2) emb01)
        (i, r) p * v p) = 0
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]; simp only [Fin.sum_univ_four]; dsimp [v]
    simpa only [mul_zero, add_zero, zero_add, blockSubmatrix_apply, hemb0, hemb1] using hv_eval

/-- There exists a finite field $F$ of characteristic $2$ and cardinality $4$ (namely
$\mathbb{F}_4$) together with three circulant blocks of even row weight $2$ and block size $N = 5$
($\gcd(5, |F|) = 1$) satisfying the $2$-block Moore polynomial $\gcd$ condition for every
$2$-subset while the $1$-punctured binary-exponent Moore code fails to be a $(3, 1)$ MDS array
code. -/
theorem exists_charTwo_evenWeight_mimiLv1_not_isMDSArrayCode :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : DecidableEq F) (a : Fin 3 → Fin 5 → F),
      CharP F 2 ∧ Fintype.card F = 4 ∧ Nat.Coprime 5 (Fintype.card F) ∧
      (∀ j : Fin 3, IsCirculantWeight 2 (a j)) ∧
      (∀ emb : Fin 2 ↪ Fin 3,
        Associated
          (EuclideanDomain.gcd
            (mooreProdPoly (fun k ↦ Matrix.circulantPoly (a (emb k))))
            (Polynomial.X ^ 5 - 1))
          (Polynomial.X - 1)) ∧
      ¬ TauCeti.IsMDSArrayCode
          (blockArrayCode (puncturedMooreBlock 2 (fun j ↦ Matrix.rowCirculant (a j)) 2))
          (3 - 2) := by
  classical
  let instFin : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : @Fintype.card (GaloisField 2 2) instFin = 4 := by
    rw [← @Nat.card_eq_fintype_card (GaloisField 2 2) instFin, GaloisField.card 2 2 (by decide)]
    rfl
  obtain ⟨hchar, hcop, a, hw, hgcd, hnot⟩ :=
    @charTwo_evenWeight_mimiLv1_not_isMDSArrayCode_of_card_eq_four
      (GaloisField 2 2) inferInstance instFin inferInstance hcard
  exact ⟨GaloisField 2 2, inferInstance, instFin, inferInstance, a, hchar, hcard, hcop, hw, hgcd,
    hnot⟩

end PuncturedMooreMDS

/-! ### 3. Block MDS LDPC Codes in Moore Form and High-Rate Binary Binomial Constructions -/

section MooreLDPCAndBinomial

/-- Over any finite field $F$ of characteristic $2$, for odd $N$ and $1 < r < m$, if
$I : \mathrm{Fin}\ m \to \mathrm{Finset}(\mathbb{Z}_N)$ consists of even-cardinality exponent index
sets satisfying the $r$-subset Moore polynomial $\gcd$ condition and for every pair of distinct
block rows $i_1 \neq i_2$ and distinct block columns $j_1 \neq j_2$ the $2^{i_a}$-scaled index sets
satisfy `TwoByTwoGolombSumDisjoint`, then the $1$-punctured binary-exponent Moore block code is an
$(m, m - r)$ MDS array code whose block parity-check matrix is free of $4$-cycles. -/
theorem thmsec_isMDSArrayCode_and_isFourCycleFree
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {r m N : ℕ} (hN_odd : Odd N) (hr : 1 < r) (hrm : r < m)
    (I : Fin m → Finset (ZMod N)) (heven : ∀ j : Fin m, Even (I j).card)
    (hgcd : ∀ t : Fin r ↪ Fin m, Associated
      (EuclideanDomain.gcd (mooreProdPoly (fun k ↦ Matrix.circulantPoly (indexVec F (I (t k)))))
        (Polynomial.X ^ N - 1)) (Polynomial.X - 1))
    (h22 : ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
      TwoByTwoGolombSumDisjoint
        ((I j₁).image fun x ↦ (2 ^ (i₁ : ℕ) : ZMod N) * x)
        ((I j₂).image fun x ↦ (2 ^ (i₁ : ℕ) : ZMod N) * x)
        ((I j₁).image fun x ↦ (2 ^ (i₂ : ℕ) : ZMod N) * x)
        ((I j₂).image fun x ↦ (2 ^ (i₂ : ℕ) : ZMod N) * x)) :
    TauCeti.IsMDSArrayCode
      (blockArrayCode (puncturedMooreBlock 2 (fun j ↦ cmOfIndexSet F (I j)) r)) (m - r) ∧
    IsFourCycleFree
      (blockParityCheckMatrix (puncturedMooreBlock 2 (fun j ↦ cmOfIndexSet F (I j)) r)) := by
  have : NeZero N := ⟨hN_odd.pos.ne'⟩
  refine ⟨mimiLv1_charTwo_cmOfIndexSet_isMDSArrayCode hrm I heven hgcd, ?_⟩
  let B : Fin r → Fin m → Finset (ZMod N) := fun i j ↦
    (I j).image fun x ↦ (2 ^ (i : ℕ) : ZMod N) * x
  have hunpunc : IsFourCycleFree (blockParityCheckMatrix (fun i j ↦ cmOfIndexSet F (B i j))) :=
    isFourCycleFree_blockParityCheckMatrix_of_twoByTwo hr (lt_trans hr hrm) B h22
  have hsub : blockParityCheckMatrix (puncturedMooreBlock 2 (fun j ↦ cmOfIndexSet F (I j)) r) =
      (blockParityCheckMatrix (fun i j ↦ cmOfIndexSet F (B i j))).submatrix
        (Prod.map id (Fin.castLE (Nat.sub_le N 1)))
        (Prod.map id (Fin.castLE (Nat.sub_le N 1))) := by
    ext ⟨i, r₁⟩ ⟨j, c₁⟩
    simp only [blockParityCheckMatrix_apply, puncturedMooreBlock_apply,
      cmOfIndexSet_pow_two_pow hN_odd F (I j) (i : ℕ), punctureMatrix_apply,
      Matrix.submatrix_apply, Prod.map_apply, id_eq, B]
  rw [hsub]
  exact hunpunc.submatrix
    (Function.Injective.prodMap Function.injective_id (Fin.castLE_injective _))
    (Function.Injective.prodMap Function.injective_id (Fin.castLE_injective _))

/-- Extended-girth formulation over any finite field $F$ of characteristic $2$: under the
even-cardinality, Moore polynomial $\gcd$, and $2 \times 2$ Golomb/sumset hypotheses on
$I : \mathrm{Fin}\ m \to \mathrm{Finset}(\mathbb{Z}_N)$, the $1$-punctured binary-exponent Moore
block code is an $(m, m - r)$ MDS array code whose Tanner graph has extended girth at least
$6$. -/
theorem thmsec_six_le_egirth
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    {r m N : ℕ} (hN_odd : Odd N) (hr : 1 < r) (hrm : r < m)
    (I : Fin m → Finset (ZMod N)) (heven : ∀ j : Fin m, Even (I j).card)
    (hgcd : ∀ t : Fin r ↪ Fin m, Associated
      (EuclideanDomain.gcd (mooreProdPoly (fun k ↦ Matrix.circulantPoly (indexVec F (I (t k)))))
        (Polynomial.X ^ N - 1)) (Polynomial.X - 1))
    (h22 : ∀ i₁ i₂ : Fin r, i₁ ≠ i₂ → ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ →
      TwoByTwoGolombSumDisjoint
        ((I j₁).image fun x ↦ (2 ^ (i₁ : ℕ) : ZMod N) * x)
        ((I j₂).image fun x ↦ (2 ^ (i₁ : ℕ) : ZMod N) * x)
        ((I j₁).image fun x ↦ (2 ^ (i₂ : ℕ) : ZMod N) * x)
        ((I j₂).image fun x ↦ (2 ^ (i₂ : ℕ) : ZMod N) * x)) :
    TauCeti.IsMDSArrayCode
      (blockArrayCode (puncturedMooreBlock 2 (fun j ↦ cmOfIndexSet F (I j)) r)) (m - r) ∧
    (6 : ℕ∞) ≤ (tannerGraph (blockParityCheckMatrix
      (puncturedMooreBlock 2 (fun j ↦ cmOfIndexSet F (I j)) r))).egirth := by
  obtain ⟨hmds, h4⟩ := thmsec_isMDSArrayCode_and_isFourCycleFree hN_odd hr hrm I heven hgcd h22
  exact ⟨hmds, (six_le_egirth_tannerGraph_iff_isFourCycleFree _).mpr h4⟩

private lemma exists_dvd_of_prime_dvd_prod {α R : Type*} [CommMonoidWithZero R]
    {p : R} (hp : Prime p) {s : Finset α} {f : α → R} (h : p ∣ ∏ x ∈ s, f x) :
    ∃ x ∈ s, p ∣ f x := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (hp.not_dvd_one h)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases hp.dvd_or_dvd h with h1 | h2
    · exact ⟨a, Finset.mem_insert_self a s, h1⟩
    · obtain ⟨x, hx, hpx⟩ := ih h2
      exact ⟨x, Finset.mem_insert_of_mem hx, hpx⟩

private lemma not_cyclotomic_dvd_of_natDegree_lt_of_eval_one_eq_zero {N : ℕ} [NeZero N]
    (hN_odd : Odd N) {q : (ZMod 2)[X]} (hq_deg : q.natDegree < N) (hq0 : q ≠ 0)
    (hq1 : q.eval 1 = 0) :
    ¬ (Matrix.circulantPoly (fun _ : Fin N ↦ (1 : ZMod 2)) ∣ q) := by
  set Φ : (ZMod 2)[X] := Matrix.circulantPoly (fun _ : Fin N ↦ (1 : ZMod 2))
  have hΦ_deg : Φ.natDegree = N - 1 := by
    have hlt : Φ.natDegree < N := Matrix.natDegree_circulantPoly_lt (NeZero.pos N) _
    have hle : N - 1 ≤ Φ.natDegree := by
      refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [Matrix.coeff_circulantPoly, dite_eq_left_iff.mpr fun h ↦
        absurd (Nat.sub_lt (NeZero.pos N) Nat.one_pos) h]
      exact one_ne_zero
    omega
  rintro ⟨c, hc⟩
  have hΦ0 : Φ ≠ 0 := fun h ↦ hq0 (by rw [hc, h, zero_mul])
  have hc0 : c ≠ 0 := fun h ↦ hq0 (by rw [hc, h, mul_zero])
  have hdeg_add : q.natDegree = Φ.natDegree + c.natDegree := by
    rw [hc, Polynomial.natDegree_mul hΦ0 hc0]
  have hc_eq : c = Polynomial.C (c.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero (by omega)
  have hc_coeff : c.coeff 0 = 1 := by
    have hne : c.coeff 0 ≠ 0 := fun h0 ↦ hc0 (by rw [hc_eq, h0, map_zero])
    revert hne; generalize c.coeff 0 = x; decide +revert
  have hq_eq : q = Φ := by rw [hc, hc_eq, hc_coeff, map_one, mul_one]
  have hΦ_eval : Φ.eval 1 = 1 := by
    rw [Matrix.circulantPoly_eval_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    obtain ⟨k, hk⟩ := hN_odd
    rw [hk, Nat.cast_add, Nat.cast_mul, CharP.cast_eq_zero (ZMod 2) 2, zero_mul, zero_add,
      Nat.cast_one]
  rw [hq_eq, hΦ_eval] at hq1
  exact one_ne_zero hq1

/-- Let $N > 3$ be a prime for which $2$ is a primitive root modulo $N$, let $2 < m$, and let
$I : \mathrm{Fin}\ m \to \mathrm{Finset}(\mathbb{Z}_N)$ be an injective family of $2$-element
exponent index sets such that for all $j_1 < j_2$,
$\Delta(I_{j_1}) \cap \Delta(I_{j_2}) = \emptyset$ and
$0 \notin (I_{j_1} + 2 \cdot I_{j_2}) - (I_{j_2} + 2 \cdot I_{j_1})$. Then the $1$-punctured
$2 \times m$ binary Moore block code is an $(m, m - 2)$ MDS array code over $\mathbb{F}_2$ whose
parity-check matrix is free of $4$-cycles. -/
theorem binomial_r2_isMDSArrayCode_and_isFourCycleFree {N m : ℕ}
    [hpN : Fact (Nat.Prime N)] (hN3 : 3 < N) (hcop : Nat.Coprime 2 N)
    (hord : orderOf (ZMod.unitOfCoprime 2 hcop) = N - 1)
    (hm : 2 < m) (I : Fin m → Finset (ZMod N))
    (hcard : ∀ j : Fin m, (I j).card = 2) (hinj : Function.Injective I)
    (hdisj : ∀ j₁ j₂ : Fin m, j₁ < j₂ → Disjoint (modDiffSet (I j₁)) (modDiffSet (I j₂)))
    (hcond3 : ∀ j₁ j₂ : Fin m, j₁ < j₂ →
      (0 : ZMod N) ∉ (I j₁ + (I j₂).image (2 * ·)) - (I j₂ + (I j₁).image (2 * ·))) :
    TauCeti.IsMDSArrayCode
      (blockArrayCode (puncturedMooreBlock 2 (fun j ↦ cmOfIndexSet (ZMod 2) (I j)) 2)) (m - 2) ∧
    IsFourCycleFree
      (blockParityCheckMatrix (puncturedMooreBlock 2 (fun j ↦ cmOfIndexSet (ZMod 2) (I j)) 2)) := by
  have hN_odd : Odd N := hpN.out.odd_of_ne_two (by omega)
  have heven : ∀ j : Fin m, Even (I j).card := fun j ↦ by rw [hcard j]; exact even_two
  refine thmsec_isMDSArrayCode_and_isFourCycleFree hN_odd (by decide : 1 < 2) hm I heven
    (fun t ↦ ?_) (fun _ _ hi _ _ hj ↦
      twoByTwoGolombSumDisjoint_image_two_pow_of_card_two hN3 I hcard hdisj hcond3 hi hj)
  set Φ : (ZMod 2)[X] := Matrix.circulantPoly (fun _ : Fin N ↦ (1 : ZMod 2))
  have hΦ_cyc : Φ = Polynomial.cyclotomic N (ZMod 2) := by
    change Matrix.circulantPoly (fun _ : Fin N ↦ (1 : ZMod 2)) = _
    rw [Matrix.circulantPoly_const_one, Polynomial.cyclotomic_prime (R := ZMod 2) N]
  have h2_not_dvd : ¬ 2 ∣ N :=
    fun hdvd ↦ Nat.not_even_iff_odd.mpr hN_odd (even_iff_two_dvd.mpr hdvd)
  have hΦ_irr : Irreducible Φ := by
    rw [hΦ_cyc]
    refine ZMod.irreducible_of_dvd_cyclotomic_of_natDegree h2_not_dvd dvd_rfl ?_
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hpN.out, hord]
  have hΦ_prime : Prime Φ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hΦ_irr
  let p : Fin 2 → (ZMod 2)[X] := fun k ↦ Matrix.circulantPoly (indexVec (ZMod 2) (I (t k)))
  have hp_eval1 : ∀ k : Fin 2, (p k).eval 1 = 0 := fun k ↦ by
    rw [Matrix.circulantPoly_eval_one]
    exact sum_indexVec_eq_zero_of_even (heven (t k))
  have hp_ne0 : ∀ k : Fin 2, p k ≠ 0 := fun k hk ↦ by
    have hvec0 : indexVec (ZMod 2) (I (t k)) = 0 := Matrix.circulantPoly_eq_zero_iff.mp hk
    have hwt := isCirculantWeight_indexVec (ZMod 2) (I (t k))
    rw [hvec0, isCirculantWeight_def, hcard (t k)] at hwt; simp at hwt
  have hp_sub_ne0 : p 1 - p 0 ≠ 0 := fun hsub ↦ by
    change Matrix.circulantPoly (indexVec (ZMod 2) (I (t 1))) -
      Matrix.circulantPoly (indexVec (ZMod 2) (I (t 0))) = 0 at hsub
    have hdiff0 : indexVec (ZMod 2) (I (t 1)) - indexVec (ZMod 2) (I (t 0)) = 0 :=
      Matrix.circulantPoly_eq_zero_iff.mp ((Matrix.circulantPoly_sub _ _).trans hsub)
    exact (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 0))
      (t.injective (hinj (indexVec_injective (ZMod 2) (sub_eq_zero.mp hdiff0))))
  have hnot_dvd_factor : ∀ (k : Fin 2) (v : Fin k → ZMod 2),
      ¬ (Φ ∣ (p k - ∑ j : Fin k,
        Polynomial.C (v j) * p (Fin.castLT j (j.is_lt.trans k.is_lt)))) := by
    intro k v; fin_cases k
    · simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero]
      exact not_cyclotomic_dvd_of_natDegree_lt_of_eval_one_eq_zero hN_odd
        (Matrix.natDegree_circulantPoly_lt (NeZero.pos N) _) (hp_ne0 0) (hp_eval1 0)
    · rw [Fin.sum_univ_one]
      change ¬ (Φ ∣ (p 1 - Polynomial.C (v 0) * p 0))
      have hv0 : v 0 = 0 ∨ v 0 = 1 := by generalize v 0 = x; decide +revert
      rcases hv0 with h0 | h1
      · rw [h0, map_zero, zero_mul, sub_zero]
        exact not_cyclotomic_dvd_of_natDegree_lt_of_eval_one_eq_zero hN_odd
          (Matrix.natDegree_circulantPoly_lt (NeZero.pos N) _) (hp_ne0 1) (hp_eval1 1)
      · rw [h1, map_one, one_mul]
        have hsub_poly : p 1 - p 0 =
            Matrix.circulantPoly (indexVec (ZMod 2) (I (t 1)) - indexVec (ZMod 2) (I (t 0))) :=
          (Matrix.circulantPoly_sub _ _).symm
        refine not_cyclotomic_dvd_of_natDegree_lt_of_eval_one_eq_zero hN_odd
          (hsub_poly ▸ Matrix.natDegree_circulantPoly_lt (NeZero.pos N) _) hp_sub_ne0 ?_
        rw [Polynomial.eval_sub, hp_eval1 1, hp_eval1 0, sub_self]
  have hnot_dvd_M : ¬ (Φ ∣ mooreProdPoly p) := by
    rw [mooreProdPoly_def]; intro hdvd
    obtain ⟨k, _, hk⟩ := exists_dvd_of_prime_dvd_prod hΦ_prime hdvd
    obtain ⟨v, _, hv⟩ := exists_dvd_of_prime_dvd_prod hΦ_prime hk
    exact hnot_dvd_factor k v hv
  have hM_eval1 : (mooreProdPoly p).eval 1 = 0 := by
    rw [mooreProdPoly_def, Fin.prod_univ_two, Polynomial.eval_mul]
    have h0 : (∏ v : Fin (0 : Fin 2) → ZMod 2,
        (p 0 - ∑ j : Fin (0 : Fin 2),
          Polynomial.C (v j) *
            p (Fin.castLT j (j.is_lt.trans (0 : Fin 2).is_lt)))).eval 1 = 0 := by
      simp [hp_eval1 0]
    rw [h0, zero_mul]
  have hΦ_mul : (Polynomial.X - 1 : (ZMod 2)[X]) * Φ = Polynomial.X ^ N - 1 :=
    Matrix.X_sub_one_mul_circulantPoly_const_one N
  set g := EuclideanDomain.gcd (mooreProdPoly p) (Polynomial.X ^ N - 1)
  obtain ⟨d, hd⟩ : (Polynomial.X - 1 : (ZMod 2)[X]) ∣ g :=
    EuclideanDomain.dvd_gcd (Polynomial.dvd_iff_isRoot.mpr hM_eval1) ⟨Φ, hΦ_mul.symm⟩
  have hd_dvd_Φ : d ∣ Φ := by
    have hg_XN : (Polynomial.X - 1) * d ∣ (Polynomial.X - 1) * Φ := by
      rw [← hd, hΦ_mul]; exact EuclideanDomain.gcd_dvd_right _ _
    exact (mul_dvd_mul_iff_left (Polynomial.X_sub_C_ne_zero 1)).mp hg_XN
  obtain ⟨q, hq⟩ := hd_dvd_Φ
  rcases hΦ_irr.isUnit_or_isUnit hq with hunit_d | hunit_q
  · rw [hd]; exact (associated_mul_unit_right (Polynomial.X - 1) d hunit_d).symm
  · exfalso; apply hnot_dvd_M
    have hΦ_dvd_d : Φ ∣ d := hq ▸ (associated_mul_unit_right d q hunit_q).symm.dvd
    exact hΦ_dvd_d.trans ((dvd_mul_left d (Polynomial.X - 1)).trans
      (hd ▸ EuclideanDomain.gcd_dvd_left _ _))

end MooreLDPCAndBinomial

end Papers.arxiv_2511_22183

end
