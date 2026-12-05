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

public import Papers.arxiv_2511_22183.TannerGirth
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.Tactic.FinCases

/-!
# Block MDS LDPC Codes from Punctured Circulant Permutation Matrices

This module formalizes Section 3.1 of Hongwei Zhu, Xuantai Wu, Jingjie Lv, Qinshan Zhang, and
Shu-Tao Xia, *"Constructions of block MDS LDPC codes from punctured circulant matrices"*
(`arXiv:2511.22183v1`), under standard Lean axioms:

1. **Punctured Vandermonde block parity-check matrices and the gcd criterion**:
   the unpunctured $r \times N$ CPM Vandermonde block matrix
   $V(I_N, P_N, \dots, P_N^{N-1}; r) = (P_N^{i j})_{0 \le i < r,\, 0 \le j < N}$
   (`cpmVandermondeBlock`), the $\tau$-punctured Vandermonde block matrix
   $H' = (\mathrm{Pu}(A_j^i, \tau))_{0 \le i < r,\, 0 \le j < m}$
   (`puncturedVandermondeBlock`, `puncturedVandermondeBlock_zero_row`), preservation of the MDS
   array code property under injective block-column selection
   (`isMDSArrayCode_blockArrayCode_comp_embedding`), and the polynomial-gcd MDS criterion
   (`isMDSArrayCode_puncturedVandermonde_of_gcd_eq`).
2. **$1$-punctured CPM Vandermonde block MDS LDPC codes and rank formula**:
   the $1$-punctured $J \times N$ CPM Vandermonde block matrix (`puncturedCpmVandermondeBlock`),
   $4$-cycle-freeness of the unpunctured and $1$-punctured CPM Vandermonde parity-check matrices
   for prime $N$ (`isFourCycleFree_cpmVandermondeBlock`, `thmfirst_isFourCycleFree`,
   `thmfirst_six_le_egirth`), irreducibility of $\Phi_N(X)$ when $q = |F|$ is a primitive root
   modulo a prime $N$ (`irreducible_cyclotomic_of_orderOf_card_eq`), the general prime-$N$ MDS
   and rank theorems over any field with $(N : F) \ne 0$
   (`isMDSArrayCode_puncturedCpmVandermondeBlock_of_prime`,
   `isMDSArrayCode_puncturedCpmVandermondeBlock_of_irreducible_cyclotomic`,
   `thmfirst_isMDSArrayCode`, `thmfirst_isMDSArrayCode_and_isFourCycleFree`,
   `rank_cpmVandermondeBlock`), concrete witnesses on $F = \mathbb{F}_2$ for $(N, J) = (5, 3)$
   (`thmfirst_zmod2_N5_J3_witness`) and $(N, J) = (67, 3)$ (`example7_zmod2_N67_J3_witness`),
   and a composite-$N$ rank counterexample (`exists_composite_cpmVandermondeBlock_rank_ne`).
3. **Fan's $6$-cycle elimination theorem and girth-$8$ block MDS LDPC codes**:
   extended-girth monotonicity of Tanner graphs under submatrices
   (`egirth_tannerGraph_le_submatrix`), Fan's $6$-cycle elimination condition and direct prime-$N$
   extended-girth $\ge 8$ theorems for unpunctured and punctured CPM column submatrices
   (`NoSixCycleCondition`, `eight_le_egirth_cpmColumnSubmatrix_of_prime`,
   `eight_le_egirth_puncturedCpmColumnSubmatrix_of_prime`), exact girth-$8$ verification on
   $N = 67$, $r = 3$, $F = \mathbb{F}_2$ with $M_2 = \{23, 29, 12, 55, 43, 28, 37, 38, 10, 65, 56,
   41\}$ (`example8_noSixCycleCondition`, `example8_eight_le_egirth`, `example8_girth_eq_eight`),
   and exact girth-$6$ verification for the comparison first-$13$-column codes $\mathcal{C}_7$ and
   $\mathcal{C}_8$ (`example8_first13_girth_eq_six`).

## Main declarations

* `Papers.arxiv-2511.22183.cpmVandermondeBlock`,
  `Papers.arxiv-2511.22183.puncturedVandermondeBlock`,
  `Papers.arxiv-2511.22183.puncturedVandermondeBlock_zero_row`,
  `Papers.arxiv-2511.22183.isMDSArrayCode_blockArrayCode_comp_embedding`,
  `Papers.arxiv-2511.22183.isMDSArrayCode_puncturedVandermonde_of_gcd_eq`
* `Papers.arxiv-2511.22183.puncturedCpmVandermondeBlock`,
  `Papers.arxiv-2511.22183.blockParityCheckMatrix_puncturedCpmVandermondeBlock_eq_submatrix`,
  `Papers.arxiv-2511.22183.isFourCycleFree_cpmVandermondeBlock`,
  `Papers.arxiv-2511.22183.thmfirst_isFourCycleFree`,
  `Papers.arxiv-2511.22183.thmfirst_six_le_egirth`,
  `Papers.arxiv-2511.22183.irreducible_cyclotomic_of_orderOf_card_eq`,
  `Papers.arxiv-2511.22183.isMDSArrayCode_puncturedCpmVandermondeBlock_of_prime`,
  `Papers.arxiv-2511.22183.isMDSArrayCode_puncturedCpmVandermondeBlock_of_irreducible_cyclotomic`,
  `Papers.arxiv-2511.22183.thmfirst_isMDSArrayCode`,
  `Papers.arxiv-2511.22183.thmfirst_isMDSArrayCode_and_isFourCycleFree`
* `Papers.arxiv-2511.22183.rank_cpmVandermondeBlock`,
  `Papers.arxiv-2511.22183.thmfirst_zmod2_N5_J3_witness`,
  `Papers.arxiv-2511.22183.example7_zmod2_N67_J3_witness`,
  `Papers.arxiv-2511.22183.exists_composite_cpmVandermondeBlock_rank_ne`
* `Papers.arxiv-2511.22183.egirth_tannerGraph_le_submatrix`,
  `Papers.arxiv-2511.22183.NoSixCycleCondition`,
  `Papers.arxiv-2511.22183.eight_le_egirth_cpmColumnSubmatrix_of_prime`,
  `Papers.arxiv-2511.22183.eight_le_egirth_puncturedCpmColumnSubmatrix_of_prime`,
  `Papers.arxiv-2511.22183.example8_noSixCycleCondition`,
  `Papers.arxiv-2511.22183.example8_eight_le_egirth`,
  `Papers.arxiv-2511.22183.example8_girth_eq_eight`,
  `Papers.arxiv-2511.22183.example8_first13_girth_eq_six`

## Source correspondence

* `2025-09-01-Block-MDS-LDPC-cdoes-from-PUCM.tex`, lines 414–492:
  * Section 3.1: Eq. `\label{Van1}`, line 428 rank claim, Lemma 5,
    Theorem 6 (`\label{thmfirst}`, Eq. `\label{VVV1}`), Example 7,
    lines 480–481 (Fan's $6$-cycle elimination strategy), and Example 8.

## Formalization Notes

* On line 428 of Section 3.1, the rank claim $\mathrm{rank}(V(I_N, P_N, \dots, P_N^{N-1}; r)) =
  N r - r + 1$ is stated for general $r \le N - 1$ without requiring $N$ to be prime (or
  $\gcd(N, q) = 1$). When $N$ is composite and $r > 2$ exceeds the smallest nontrivial factor of
  $N$, block rows whose row indices differ by $N / d$ share identical blocks modulo $d$ and
  introduce additional linear dependencies: for instance, when $N = 4$, $r = 3$, and
  $F = \mathbb{F}_3$ ($\gcd(4, 3) = 1$), the parity-check matrix $V(I_4, P_4, P_4^2, P_4^3; 3)$ has
  rank $9$ rather than $3 \cdot 4 - 3 + 1 = 10$
  (`exists_composite_cpmVandermondeBlock_rank_ne`). When $N$ is prime and $(N : F) \ne 0$
  (equivalently $\gcd(N, |F|) = 1$), the formula $\mathrm{rank} = r N - r + 1$ holds for every
  $1 \le r < N$ (`rank_cpmVandermondeBlock`).
-/

public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2511_22183

/-! ### 1. Punctured Vandermonde Block Matrices and Polynomial-GCD MDS Criterion -/

section PuncturedVandermondeScheme

/-- The unpunctured $r \times N$ CPM Vandermonde block matrix
$V(I_N, P_N, \dots, P_N^{N-1}; r) = (P_N^{i j})_{i \in \mathrm{Fin}\ r,\, j \in \mathrm{Fin}\ N}$.
-/
def cpmVandermondeBlock (N r : ℕ) [NeZero N] (R : Type*) [Semiring R] :
    Fin r → Fin N → Matrix (Fin N) (Fin N) R :=
  cpmBlockMatrix N R (fun i j ↦ (i : ℕ) * (j : ℕ))

/-- Defining equation for `cpmVandermondeBlock`. -/
theorem cpmVandermondeBlock_def (N r : ℕ) [NeZero N] (R : Type*) [Semiring R] :
    cpmVandermondeBlock N r R = cpmBlockMatrix N R (fun i j ↦ (i : ℕ) * (j : ℕ)) := by rfl

/-- Evaluation of `cpmVandermondeBlock` at block indices `(i, j)`. -/
@[simp, grind =]
theorem cpmVandermondeBlock_apply (N r : ℕ) [NeZero N] (R : Type*) [Semiring R]
    (i : Fin r) (j : Fin N) :
    cpmVandermondeBlock N r R i j = (circulantShiftMatrix N R) ^ ((i : ℕ) * (j : ℕ)) := by
  rw [cpmVandermondeBlock_def, cpmBlockMatrix_apply]

/-- The $\tau$-punctured $r \times m$ Vandermonde block matrix
$H' = (\mathrm{Pu}(A_j^i, \tau))_{i \in \mathrm{Fin}\ r,\, j \in \mathrm{Fin}\ m}$ associated to
an $m$-tuple of $N \times N$ matrices $A_0, \dots, A_{m-1}$. -/
def puncturedVandermondeBlock {m N : ℕ} {R : Type*} [Semiring R]
    (A : Fin m → Matrix (Fin N) (Fin N) R) (r τ : ℕ) :
    Fin r → Fin m → Matrix (Fin (N - τ)) (Fin (N - τ)) R :=
  fun i j ↦ punctureMatrix ((A j) ^ (i : ℕ)) τ

/-- Defining equation for `puncturedVandermondeBlock`. -/
theorem puncturedVandermondeBlock_def {m N : ℕ} {R : Type*} [Semiring R]
    (A : Fin m → Matrix (Fin N) (Fin N) R) (r τ : ℕ) :
    puncturedVandermondeBlock A r τ =
      fun (i : Fin r) (j : Fin m) ↦ punctureMatrix ((A j) ^ (i : ℕ)) τ := by rfl

/-- Evaluation of `puncturedVandermondeBlock` at block indices `(i, j)`. -/
@[simp, grind =]
theorem puncturedVandermondeBlock_apply {m N : ℕ} {R : Type*} [Semiring R]
    (A : Fin m → Matrix (Fin N) (Fin N) R) (r τ : ℕ) (i : Fin r) (j : Fin m) :
    puncturedVandermondeBlock A r τ i j = punctureMatrix ((A j) ^ (i : ℕ)) τ := by rfl

/-- At block row `i` with `(i : ℕ) = 0`, every block of `puncturedVandermondeBlock` is the
$(N - \tau) \times (N - \tau)$ identity matrix $I_{N - \tau}$. -/
theorem puncturedVandermondeBlock_zero_row {m N : ℕ} {R : Type*} [Semiring R]
    (A : Fin m → Matrix (Fin N) (Fin N) R) (r τ : ℕ)
    {i : Fin r} (hi : (i : ℕ) = 0) (j : Fin m) :
    puncturedVandermondeBlock A r τ i j = 1 := by
  rw [puncturedVandermondeBlock_apply, hi, pow_zero, punctureMatrix_one]

/-- Selecting `s` distinct block columns (`r ≤ s`) from the block parity-check matrix of an
`(n, n - r)` MDS array code yields the block parity-check matrix of an `(s, s - r)` MDS array
code. -/
theorem isMDSArrayCode_blockArrayCode_comp_embedding
    {r s n N : ℕ} {F : Type*} [Field F]
    (A : Fin r → Fin n → Matrix (Fin N) (Fin N) F) (hrs : r ≤ s) (hrn : r ≤ n)
    (sel : Fin s ↪ Fin n)
    (hmds : TauCeti.IsMDSArrayCode (blockArrayCode A) (n - r)) :
    TauCeti.IsMDSArrayCode (blockArrayCode (fun i u ↦ A i (sel u))) (s - r) := by
  rw [isMDSArrayCode_blockArrayCode_iff_isUnit_blockSubmatrix _ hrs]
  rw [isMDSArrayCode_blockArrayCode_iff_isUnit_blockSubmatrix _ hrn] at hmds
  intro t
  have heq : blockSubmatrix (fun i u ↦ A i (sel u)) t = blockSubmatrix A (t.trans sel) := by
    ext p q; simp [blockSubmatrix_apply]
  rw [heq]; exact hmds (t.trans sel)

private lemma X_pow_sub_one_dvd_X_pow_sub_X_pow_mod {R : Type*} [CommRing R] (N m : ℕ) :
    (Polynomial.X ^ N - 1 : R[X]) ∣ Polynomial.X ^ m - Polynomial.X ^ (m % N) := by
  have hm : m = N * (m / N) + m % N := (Nat.div_add_mod m N).symm
  obtain ⟨q, hq⟩ : (Polynomial.X ^ N - 1 : R[X]) ∣ (Polynomial.X ^ N) ^ (m / N) - 1 :=
    sub_one_dvd_pow_sub_one (Polynomial.X ^ N : R[X]) (m / N)
  refine ⟨Polynomial.X ^ (m % N) * q, ?_⟩
  calc (Polynomial.X ^ m - Polynomial.X ^ (m % N) : R[X])
      = Polynomial.X ^ (N * (m / N) + m % N) - Polynomial.X ^ (m % N) := by rw [← hm]
    _ = Polynomial.X ^ (m % N) * ((Polynomial.X ^ N) ^ (m / N) - 1) := by
          rw [pow_add, pow_mul]; ring
    _ = (Polynomial.X ^ N - 1) * (Polynomial.X ^ (m % N) * q) := by rw [hq]; ring

private lemma mk_circulantPoly_vecMul_rowCirculant {N : ℕ} [NeZero N] {R : Type*} [CommRing R]
    (u a : Fin N → R) :
    Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ N - 1} : Set R[X]))
      (Matrix.circulantPoly (u ᵥ* Matrix.rowCirculant a)) =
    Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ N - 1} : Set R[X])) (Matrix.circulantPoly u) *
      Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ N - 1} : Set R[X]))
        (Matrix.circulantPoly a) := by
  have hsum : Matrix.circulantPoly (u ᵥ* Matrix.rowCirculant a) =
      ∑ i : Fin N, ∑ k : Fin N,
        Polynomial.C (u i * a k) * Polynomial.X ^ (((i + k : Fin N) : ℕ)) := by
    rw [Matrix.circulantPoly_def]
    simp only [Matrix.vecMul, dotProduct, Matrix.rowCirculant_apply, map_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Fintype.sum_equiv (Equiv.subRight i) _ _ fun _ ↦ by simp
  have hprod : Matrix.circulantPoly u * Matrix.circulantPoly a =
      ∑ i : Fin N, ∑ k : Fin N,
        Polynomial.C (u i * a k) * Polynomial.X ^ ((i : ℕ) + (k : ℕ)) := by
    rw [Matrix.circulantPoly_def, Matrix.circulantPoly_def, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [map_mul, pow_add]; ring
  rw [← map_mul, Ideal.Quotient.eq, Ideal.mem_span_singleton, hsum, hprod, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ ↦ ?_; rw [← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun k _ ↦ ?_; rw [← mul_sub, Fin.val_add]
  have hdvd : (Polynomial.X ^ N - 1 : R[X]) ∣
      Polynomial.X ^ (((i : ℕ) + (k : ℕ)) % N) - Polynomial.X ^ ((i : ℕ) + (k : ℕ)) := by
    rw [show (Polynomial.X ^ (((i : ℕ) + (k : ℕ)) % N) -
        Polynomial.X ^ ((i : ℕ) + (k : ℕ)) : R[X]) =
      -(Polynomial.X ^ ((i : ℕ) + (k : ℕ)) -
        Polynomial.X ^ (((i : ℕ) + (k : ℕ)) % N)) by ring]
    exact dvd_neg.mpr (X_pow_sub_one_dvd_X_pow_sub_X_pow_mod N ((i : ℕ) + (k : ℕ)))
  exact dvd_mul_of_dvd_right hdvd _

private lemma mk_circulantPoly_vecMul_rowCirculant_pow {N : ℕ} [NeZero N] {R : Type*} [CommRing R]
    (u a : Fin N → R) (k : ℕ) :
    Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ N - 1} : Set R[X]))
      (Matrix.circulantPoly (u ᵥ* (Matrix.rowCirculant a) ^ k)) =
    Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ N - 1} : Set R[X])) (Matrix.circulantPoly u) *
      Ideal.Quotient.mk (Ideal.span ({Polynomial.X ^ N - 1} : Set R[X]))
        (Matrix.circulantPoly a) ^ k := by
  induction k with
  | zero => rw [pow_zero, Matrix.vecMul_one, pow_zero, mul_one]
  | succ k ih =>
    rw [pow_succ, ← Matrix.vecMul_vecMul, mk_circulantPoly_vecMul_rowCirculant, ih, pow_succ,
      mul_assoc]

private lemma isCoprime_of_mul_eq_X_pow_sub_one {F : Type*} [Field F] {N : ℕ} [NeZero N]
    (hN : (N : F) ≠ 0) {g h : F[X]} (hmul : g * h = Polynomial.X ^ N - 1) : IsCoprime g h := by
  refine ⟨Polynomial.C (N : F)⁻¹ * Polynomial.X * Polynomial.derivative h - h,
    Polynomial.C (N : F)⁻¹ * Polynomial.X * Polynomial.derivative g, ?_⟩
  have hderiv : Polynomial.derivative g * h + g * Polynomial.derivative h =
      Polynomial.C (N : F) * Polynomial.X ^ (N - 1) := by
    simpa [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X_pow,
      Polynomial.C_eq_natCast] using congrArg Polynomial.derivative hmul
  have hXpow : Polynomial.X * Polynomial.X ^ (N - 1) = (Polynomial.X ^ N : F[X]) := by
    rw [← pow_succ', Nat.sub_add_cancel NeZero.one_le]
  calc (Polynomial.C (N : F)⁻¹ * Polynomial.X * Polynomial.derivative h - h) * g +
        (Polynomial.C (N : F)⁻¹ * Polynomial.X * Polynomial.derivative g) * h
      = Polynomial.C (N : F)⁻¹ * Polynomial.X *
          (Polynomial.derivative g * h + g * Polynomial.derivative h) - g * h := by ring
    _ = Polynomial.C (N : F)⁻¹ * Polynomial.X *
          (Polynomial.C (N : F) * Polynomial.X ^ (N - 1)) - (Polynomial.X ^ N - 1) := by
          rw [hderiv, hmul]
    _ = (Polynomial.C (N : F)⁻¹ * Polynomial.C (N : F)) *
          (Polynomial.X * Polynomial.X ^ (N - 1)) - Polynomial.X ^ N + 1 := by ring
    _ = 1 := by
          rw [← Polynomial.C_mul, inv_mul_cancel₀ hN, map_one, one_mul, hXpow, sub_self, zero_add]

private lemma isCoprime_of_associated_gcd {F : Type*} [Field F] [DecidableEq F]
    {f P g h : F[X]} (hmul : g * h = P) (hcop : IsCoprime g h)
    (hgcd : Associated (EuclideanDomain.gcd f P) g) : IsCoprime f h := by
  rw [← EuclideanDomain.gcd_isUnit_iff]
  set d := EuclideanDomain.gcd f h
  have hd_P : d ∣ P := by
    rw [← hmul]; exact dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_right f h) g
  exact hcop.isUnit_of_dvd' ((EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left f h)
    hd_P).trans hgcd.dvd) (EuclideanDomain.gcd_dvd_right f h)

private lemma isCoprime_X_pow_of_dvd_X_pow_sub_one {R : Type*} [CommRing R] {N : ℕ} [NeZero N]
    {g : R[X]} (hg : g ∣ Polynomial.X ^ N - 1) (m : ℕ) : IsCoprime g (Polynomial.X ^ m) := by
  obtain ⟨h, hh⟩ := hg
  refine IsCoprime.pow_right ⟨-h, Polynomial.X ^ (N - 1), ?_⟩
  have hXpow : Polynomial.X ^ (N - 1) * Polynomial.X = (Polynomial.X ^ N : R[X]) := by
    rw [← pow_succ, Nat.sub_add_cancel NeZero.one_le]
  calc -h * g + Polynomial.X ^ (N - 1) * Polynomial.X
      = -(g * h) + Polynomial.X ^ N := by rw [hXpow]; ring
    _ = -(Polynomial.X ^ N - 1) + Polynomial.X ^ N := by rw [← hh]
    _ = 1 := by ring

private lemma det_sub_first_col_rectVandermonde {R : Type*} [CommRing R] {r' : ℕ}
    (p : Fin (r' + 1) → R) :
    (Matrix.of fun k l : Fin r' ↦ p l.succ ^ (k.succ : ℕ) - p 0 ^ (k.succ : ℕ)).det =
      (rectVandermonde p (r' + 1)).det := by
  set V := rectVandermonde p (r' + 1)
  set B := Matrix.of fun k l : Fin r' ↦ p l.succ ^ (k.succ : ℕ) - p 0 ^ (k.succ : ℕ)
  let E : Matrix (Fin (r' + 1)) (Fin (r' + 1)) R :=
    Matrix.of fun i j ↦ if i = 0 then (if j = 0 then 1 else -1) else if i = j then 1 else 0
  have hE_ut : E.BlockTriangular id := fun i j hij ↦ by
    have hi0 : i ≠ 0 := fun h0 ↦ by subst h0; exact Nat.not_lt_zero j.1 hij
    have hij_ne : i ≠ j := ne_of_gt hij
    simp [E, hi0, hij_ne]
  have hE_det : E.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hE_ut]
    exact Finset.prod_eq_one fun i _ ↦ by by_cases hi : i = 0 <;> simp [E, hi]
  have hVE_row0 : ∀ j : Fin (r' + 1), (V * E) 0 j = if j = 0 then 1 else 0 := fun j ↦ by
    rw [Matrix.mul_apply, Fin.sum_univ_succ]
    by_cases hj : j = 0
    · subst hj; simp [V, E, rectVandermonde_apply]
    · simp only [V, E, rectVandermonde_apply, Fin.val_zero, pow_zero, Matrix.of_apply,
        ↓reduceIte, hj, mul_neg, mul_one, Fin.succ_ne_zero]
      rw [Finset.sum_eq_single (j.pred hj)]
      · simp [Fin.succ_pred]
      · intro k _ hk; simp [show k.succ ≠ j from fun h ↦ hk (by simp [← h])]
      · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  have hVE_sub : (V * E).submatrix Fin.succ Fin.succ = B := by
    ext k l; rw [Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_succ]
    simp only [V, E, B, rectVandermonde_apply, Matrix.of_apply, ↓reduceIte, Fin.succ_ne_zero,
      mul_neg, mul_one]
    rw [Finset.sum_eq_single l]
    · simp [sub_eq_add_neg, add_comm]
    · intro m _ hml; simp [show m.succ ≠ l.succ from fun h ↦ hml (Fin.succ_injective _ h)]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  have hVE_det : (V * E).det = B.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
    have h0 : (V * E) 0 0 = 1 := by simp [hVE_row0]
    have hrest : ∑ l : Fin r', (-1 : R) ^ (l.succ : ℕ) * (V * E) 0 l.succ *
        ((V * E).submatrix Fin.succ l.succ.succAbove).det = 0 :=
      Finset.sum_eq_zero fun l _ ↦ by simp [hVE_row0, Fin.succ_ne_zero]
    rw [h0, hrest, add_zero, Fin.val_zero, pow_zero, one_mul, one_mul, Fin.succAbove_zero, hVE_sub]
  rw [← hVE_det, Matrix.det_mul, hE_det, mul_one]

/-- **Punctured Vandermonde MDS array code theorem**: let $a_0, \dots, a_{m-1} \in F^N$ over a
field $F$ with $(N : F) \neq 0$, $r < m$, and $\tau < N$. If there exists a monic polynomial
$g \in F[X]$ of degree $\tau$ such that $\gcd(a_i(X) - a_j(X), X^N - 1)$ is associated to $g$ for
all $0 \le i < j < m$, then the array code checked by
`puncturedVandermondeBlock (fun j ↦ Matrix.rowCirculant (a j)) r τ` is an $(m, m - r)$ MDS array
code with sub-packetization level $N - \tau$. -/
theorem isMDSArrayCode_puncturedVandermonde_of_gcd_eq
    {F : Type*} [Field F] [DecidableEq F] {r m N τ : ℕ} [NeZero N]
    (hr : r < m) (hτ : τ < N) (hN : (N : F) ≠ 0)
    (a : Fin m → Fin N → F) {g : F[X]} (hg_monic : g.Monic) (hg_deg : g.natDegree = τ)
    (hg_gcd : ∀ i j : Fin m, i < j →
      Associated (EuclideanDomain.gcd (Matrix.circulantPoly (a i) - Matrix.circulantPoly (a j))
        (Polynomial.X ^ N - 1)) g) :
    TauCeti.IsMDSArrayCode
      (blockArrayCode (puncturedVandermondeBlock (fun j ↦ Matrix.rowCirculant (a j)) r τ))
      (m - r) := by
  have : NeZero (N - τ) := ⟨Nat.sub_ne_zero_of_lt hτ⟩
  rw [isMDSArrayCode_blockArrayCode_iff_isUnit_blockSubmatrix_strictMono _ hr.le]
  intro t ht
  set A : Fin m → Matrix (Fin N) (Fin N) F := fun j ↦ Matrix.rowCirculant (a j)
  set M := blockSubmatrix (puncturedVandermondeBlock A r τ) t
  rw [← Matrix.isUnit_transpose, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  obtain ⟨y, hy_ne, hy0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  rw [Matrix.mulVec_transpose] at hy0
  apply hy_ne
  cases r with
  | zero => ext ⟨i, _⟩; exact Fin.elim0 i
  | succ r' =>
    have h01_lt : (⟨0, by omega⟩ : Fin m) < ⟨1, by omega⟩ := by change (0 : ℕ) < 1; omega
    have hg_dvd_P : g ∣ (Polynomial.X ^ N - 1 : F[X]) :=
      (hg_gcd ⟨0, by omega⟩ ⟨1, by omega⟩ h01_lt).symm.dvd.trans
        (EuclideanDomain.gcd_dvd_right _ _)
    obtain ⟨h, hh_mul⟩ := hg_dvd_P
    have hg_dvd_P' : g ∣ (Polynomial.X ^ N - 1 : F[X]) := ⟨h, hh_mul⟩
    have hP_monic : (Polynomial.X ^ N - 1 : F[X]).Monic :=
      Polynomial.monic_X_pow_sub_C 1 (NeZero.ne N)
    have hP_deg : (Polynomial.X ^ N - 1 : F[X]).natDegree = N := by
      simpa [map_one] using Polynomial.natDegree_X_pow_sub_C (n := N) (a := (1 : F))
    have hh_monic : h.Monic := by
      have hmon : (g * h).Monic := hh_mul ▸ hP_monic
      rwa [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, hg_monic.leadingCoeff,
        one_mul] at hmon
    have hh_deg : h.natDegree = N - τ := by
      have hd := congrArg Polynomial.natDegree hh_mul
      rw [hP_deg, Polynomial.natDegree_mul hg_monic.ne_zero hh_monic.ne_zero, hg_deg] at hd
      omega
    have hcop_gh : IsCoprime g h := isCoprime_of_mul_eq_X_pow_sub_one hN hh_mul.symm
    let y' : Fin (r' + 1) → Fin N → F := fun i k ↦
      if hk : (k : ℕ) < N - τ then y (i, ⟨k, hk⟩) else 0
    have hy'_deg : ∀ i : Fin (r' + 1), Matrix.circulantPoly (y' i) ≠ 0 →
        (Matrix.circulantPoly (y' i)).natDegree < N - τ := fun i hne ↦ by
      rw [Polynomial.natDegree_lt_iff_degree_lt hne, Polynomial.degree_lt_iff_coeff_zero]
      intro k hk; rw [Matrix.coeff_circulantPoly]
      split_ifs with hkN
      · simp [y', Nat.not_lt.mpr hk]
      · rfl
    have hy'_vecMul : ∀ (i : Fin (r' + 1)) (B : Matrix (Fin N) (Fin N) F) (c : Fin (N - τ)),
        (y' i ᵥ* B) (Fin.castLE (Nat.sub_le N τ) c) =
          ∑ b : Fin (N - τ), y (i, b) * punctureMatrix B τ b c := fun i B c ↦ by
      simp only [Matrix.vecMul, dotProduct, punctureMatrix_apply, y']
      have hsplit : ∑ k : Fin N, (if hk : (k : ℕ) < N - τ then y (i, ⟨k, hk⟩) else 0) *
            B k (Fin.castLE (Nat.sub_le N τ) c) =
          ∑ k ∈ Finset.univ.filter (fun k : Fin N ↦ (k : ℕ) < N - τ),
            (if hk : (k : ℕ) < N - τ then y (i, ⟨k, hk⟩) else 0) *
              B k (Fin.castLE (Nat.sub_le N τ) c) := by
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk ↦ ?_).symm
        have hnot : ¬ (k : ℕ) < N - τ :=
          fun hlt ↦ hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hlt⟩)
        simp [hnot]
      rw [hsplit]
      refine Finset.sum_bij (fun k hk ↦ (⟨k.1, (Finset.mem_filter.mp hk).2⟩ : Fin (N - τ)))
        (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj_iff.mp h))
        (fun b _ ↦ ⟨Fin.castLE (Nat.sub_le N τ) b,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.is_lt⟩, rfl⟩)
        fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2]
    let w : Fin (r' + 1) → Fin N → F := fun u ↦ ∑ i : Fin (r' + 1), y' i ᵥ* ((A (t u)) ^ (i : ℕ))
    have hw_first : ∀ (u : Fin (r' + 1)) (c : Fin (N - τ)),
        w u (Fin.castLE (Nat.sub_le N τ) c) = 0 := fun u c ↦ by
      have h0 := congrFun hy0 (u, c)
      simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, Pi.zero_apply] at h0
      simpa only [M, blockSubmatrix_apply, puncturedVandermondeBlock_apply, w, Finset.sum_apply,
        hy'_vecMul] using h0
    let p : Fin (r' + 1) → F[X] := fun u ↦ Matrix.circulantPoly (a (t u))
    have hw_mod : ∀ u : Fin (r' + 1), (Polynomial.X ^ N - 1 : F[X]) ∣
        Matrix.circulantPoly (w u - w 0) -
          ∑ i : Fin (r' + 1), Matrix.circulantPoly (y' i) * (p u ^ (i : ℕ) - p 0 ^ (i : ℕ)) := by
      intro u; rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq]
      have hlin : ∀ v : Fin (r' + 1) → Fin N → F,
          Matrix.circulantPoly (∑ i : Fin (r' + 1), v i) =
            ∑ i : Fin (r' + 1), Matrix.circulantPoly (v i) := fun v ↦ by
        ext k; simp only [Matrix.coeff_circulantPoly, Polynomial.finsetSum_coeff, Finset.sum_apply]
        split_ifs <;> simp
      rw [Matrix.circulantPoly_sub, hlin, hlin, map_sub, map_sum, map_sum, map_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [mk_circulantPoly_vecMul_rowCirculant_pow, mk_circulantPoly_vecMul_rowCirculant_pow,
        map_mul, map_sub, map_pow, map_pow, mul_sub]
    have hsum_dvd : ∀ u : Fin (r' + 1), (Polynomial.X ^ N - 1 : F[X]) ∣
        ∑ i : Fin (r' + 1), Matrix.circulantPoly (y' i) * (p u ^ (i : ℕ) - p 0 ^ (i : ℕ)) := by
      intro u
      by_cases hu0 : u = 0
      · subst hu0; simp
      · have h0u : (0 : Fin (r' + 1)) < u := Nat.pos_of_ne_zero (Fin.val_ne_iff.mpr hu0)
        have hg_pu : g ∣ p u - p 0 := by
          have h1 : g ∣ p 0 - p u :=
            (hg_gcd (t 0) (t u) (ht h0u)).symm.dvd.trans (EuclideanDomain.gcd_dvd_left _ _)
          simpa using dvd_neg.mpr h1
        have hg_sum : g ∣ ∑ i : Fin (r' + 1),
            Matrix.circulantPoly (y' i) * (p u ^ (i : ℕ) - p 0 ^ (i : ℕ)) :=
          Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right
            (hg_pu.trans (sub_dvd_pow_sub_pow (p u) (p 0) (i : ℕ))) _
        have hg_w : g ∣ Matrix.circulantPoly (w u - w 0) := by
          have h1 := dvd_add (hg_dvd_P'.trans (hw_mod u)) hg_sum
          rwa [sub_add_cancel] at h1
        have hX_w : (Polynomial.X ^ (N - τ) : F[X]) ∣ Matrix.circulantPoly (w u - w 0) := by
          rw [Polynomial.X_pow_dvd_iff]
          intro k hk
          have hkN : k < N := hk.trans_le (Nat.sub_le N τ)
          simp only [Matrix.coeff_circulantPoly, hkN, ↓reduceDIte]
          change (w u - w 0) (Fin.castLE (Nat.sub_le N τ) ⟨k, hk⟩) = 0
          rw [Pi.sub_apply, hw_first u ⟨k, hk⟩, hw_first 0 ⟨k, hk⟩, sub_self]
        have hmul_dvd : g * Polynomial.X ^ (N - τ) ∣ Matrix.circulantPoly (w u - w 0) :=
          (isCoprime_X_pow_of_dvd_X_pow_sub_one hg_dvd_P' (N - τ)).mul_dvd hg_w hX_w
        have hw_eq0 : Matrix.circulantPoly (w u - w 0) = 0 := by
          by_contra hne
          have hle := Polynomial.natDegree_le_of_dvd hmul_dvd hne
          rw [Polynomial.natDegree_mul hg_monic.ne_zero (Polynomial.monic_X_pow (N - τ)).ne_zero,
            hg_deg, Polynomial.natDegree_X_pow, Nat.add_sub_of_le hτ.le] at hle
          exact not_lt_of_ge hle (Matrix.natDegree_circulantPoly_lt (NeZero.pos N) _)
        have hmod := hw_mod u
        rwa [hw_eq0, zero_sub, dvd_neg] at hmod
    set B : Matrix (Fin r') (Fin r') F[X] :=
      Matrix.of fun k l : Fin r' ↦ p l.succ ^ (k.succ : ℕ) - p 0 ^ (k.succ : ℕ)
    set Y : Fin r' → F[X] := fun k ↦ Matrix.circulantPoly (y' k.succ)
    have hYB_dvd : ∀ l : Fin r', h ∣ (Y ᵥ* B) l := fun l ↦ by
      have hdvd : h ∣ ∑ i : Fin (r' + 1),
          Matrix.circulantPoly (y' i) * (p l.succ ^ (i : ℕ) - p 0 ^ (i : ℕ)) :=
        (hh_mul ▸ dvd_mul_left h g).trans (hsum_dvd l.succ)
      rw [Fin.sum_univ_succ] at hdvd; simpa [Matrix.vecMul, dotProduct, Y, B] using hdvd
    have hcop_Bdet : IsCoprime B.det h := by
      rw [det_sub_first_col_rectVandermonde p, det_rectVandermonde_self]
      refine IsCoprime.prod_left fun u _ ↦ IsCoprime.prod_left fun v hv ↦ ?_
      have huv : u < v := Finset.mem_Ioi.mp hv
      have hneg : p v - p u = -(p u - p v) := by ring
      have hneg' : p u - p v = -(p v - p u) := by ring
      have hassoc_neg : Associated (EuclideanDomain.gcd (p v - p u) (Polynomial.X ^ N - 1))
          (EuclideanDomain.gcd (p u - p v) (Polynomial.X ^ N - 1)) :=
        associated_of_dvd_dvd
          (EuclideanDomain.dvd_gcd
            (by rw [hneg']; exact dvd_neg.mpr (EuclideanDomain.gcd_dvd_left _ _))
            (EuclideanDomain.gcd_dvd_right _ _))
          (EuclideanDomain.dvd_gcd
            (by rw [hneg]; exact dvd_neg.mpr (EuclideanDomain.gcd_dvd_left _ _))
            (EuclideanDomain.gcd_dvd_right _ _))
      exact isCoprime_of_associated_gcd hh_mul.symm hcop_gh
        (hassoc_neg.trans (hg_gcd (t u) (t v) (ht huv)))
    have hY_zero : ∀ k : Fin r', y' k.succ = 0 := fun k ↦ by
      have hdet_mul : B.det * Y k = ((Y ᵥ* B) ᵥ* B.adjugate) k := by
        rw [Matrix.vecMul_vecMul, Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one,
          Pi.smul_apply, smul_eq_mul]
      have hdvd_detY : h ∣ B.det * Y k := by
        rw [hdet_mul]; change h ∣ ∑ l : Fin r', (Y ᵥ* B) l * B.adjugate l k
        exact Finset.dvd_sum fun l _ ↦ dvd_mul_of_dvd_left (hYB_dvd l) _
      have hdvd_Y : h ∣ Y k := hcop_Bdet.symm.dvd_of_dvd_mul_left hdvd_detY
      have hYk0 : Y k = 0 := by
        by_contra hne
        have hle := Polynomial.natDegree_le_of_dvd hdvd_Y hne
        rw [hh_deg] at hle; exact not_lt_of_ge hle (hy'_deg k.succ hne)
      exact Matrix.circulantPoly_eq_zero_iff.mp hYk0
    have hy_succ : ∀ (k : Fin r') (c : Fin (N - τ)), y (k.succ, c) = 0 := fun k c ↦ by
      simpa [y', c.is_lt] using congrFun (hY_zero k) (Fin.castLE (Nat.sub_le N τ) c)
    have hy_zero : ∀ c : Fin (N - τ), y (0, c) = 0 := fun c ↦ by
      have h0 := hw_first 0 c; dsimp only [w] at h0
      rw [Finset.sum_apply, Fin.sum_univ_succ] at h0
      have hrest : ∑ k : Fin r',
          (y' k.succ ᵥ* (A (t 0) ^ (k.succ : ℕ))) (Fin.castLE (Nat.sub_le N τ) c) = 0 :=
        Finset.sum_eq_zero fun k _ ↦ by rw [hY_zero k, Matrix.zero_vecMul, Pi.zero_apply]
      rw [hrest, add_zero, Fin.val_zero, pow_zero, Matrix.vecMul_one] at h0
      simpa [y', c.is_lt] using h0
    ext ⟨i, c⟩; exact Fin.cases (hy_zero c) (fun k ↦ hy_succ k c) i

/-! ### 2. $1$-Punctured CPM Vandermonde Block MDS LDPC Codes and Rank Formula -/

/-- The $1$-punctured $J \times N$ CPM Vandermonde block matrix
$H'' = (\mathrm{Pu}(P_N^{i j}, 1))_{i \in \mathrm{Fin}\ J,\, j \in \mathrm{Fin}\ N}$ of
sub-packetization level $N - 1$. -/
def puncturedCpmVandermondeBlock (N J : ℕ) [NeZero N] (F : Type*) [Semiring F] :
    Fin J → Fin N → Matrix (Fin (N - 1)) (Fin (N - 1)) F :=
  puncturedVandermondeBlock (fun j : Fin N ↦ (circulantShiftMatrix N F) ^ (j : ℕ)) J 1

/-- Defining equation for `puncturedCpmVandermondeBlock`. -/
theorem puncturedCpmVandermondeBlock_def (N J : ℕ) [NeZero N] (F : Type*) [Semiring F] :
    puncturedCpmVandermondeBlock N J F =
      puncturedVandermondeBlock (fun j : Fin N ↦ (circulantShiftMatrix N F) ^ (j : ℕ)) J 1 := by
  rfl

/-- Evaluation of `puncturedCpmVandermondeBlock` at block indices `(i, j)`. -/
@[simp, grind =]
theorem puncturedCpmVandermondeBlock_apply (N J : ℕ) [NeZero N] (F : Type*) [Semiring F]
    (i : Fin J) (j : Fin N) :
    puncturedCpmVandermondeBlock N J F i j =
      punctureMatrix ((circulantShiftMatrix N F) ^ ((i : ℕ) * (j : ℕ))) 1 := by
  rw [puncturedCpmVandermondeBlock_def, puncturedVandermondeBlock_apply, ← pow_mul, mul_comm]

/-- `blockParityCheckMatrix (puncturedCpmVandermondeBlock N J F)` is the punctured submatrix of
`blockParityCheckMatrix (cpmVandermondeBlock N J F)` obtained by retaining the first $N - 1$ rows
and columns in every block. -/
theorem blockParityCheckMatrix_puncturedCpmVandermondeBlock_eq_submatrix
    (N J : ℕ) [NeZero N] (F : Type*) [Semiring F] :
    blockParityCheckMatrix (puncturedCpmVandermondeBlock N J F) =
      (blockParityCheckMatrix (cpmVandermondeBlock N J F)).submatrix
        (Prod.map id (Fin.castLE (Nat.sub_le N 1)))
        (Prod.map id (Fin.castLE (Nat.sub_le N 1))) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp [puncturedCpmVandermondeBlock_apply, punctureMatrix_apply, cpmVandermondeBlock_apply]

private lemma zmod_natCast_ne_of_lt {N : ℕ} {a b : ℕ} (ha : a < N) (hb : b < N) (hab : a ≠ b) :
    (a : ZMod N) ≠ (b : ZMod N) := by
  have : NeZero N := ⟨by omega⟩; intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval; exact hab hval

/-- **Fan's $4$-cycle-freeness theorem for the unpunctured CPM Vandermonde parity-check matrix**:
when $N$ is prime and $J \le N$, the block parity-check matrix
`blockParityCheckMatrix (cpmVandermondeBlock N J F)` over any integral domain $F$ is free of
$4$-cycles. -/
theorem isFourCycleFree_cpmVandermondeBlock {N J : ℕ} [NeZero N] (hN : N.Prime) (hJ : J ≤ N)
    (F : Type*) [CommRing F] [IsDomain F] :
    IsFourCycleFree (blockParityCheckMatrix (cpmVandermondeBlock N J F)) := by
  rw [cpmVandermondeBlock_def, isFourCycleFree_cpmBlockMatrix_iff]
  have : Fact N.Prime := ⟨hN⟩
  intro i₁ i₂ j₁ j₂ hi hj heq
  have hmul : (((i₁ : ℕ) : ZMod N) - ((i₂ : ℕ) : ZMod N)) *
      (((j₁ : ℕ) : ZMod N) - ((j₂ : ℕ) : ZMod N)) = 0 := by push_cast at heq; linear_combination heq
  have hi_ne : ((i₁ : ℕ) : ZMod N) - ((i₂ : ℕ) : ZMod N) ≠ 0 :=
    sub_ne_zero.mpr (zmod_natCast_ne_of_lt (i₁.is_lt.trans_le hJ) (i₂.is_lt.trans_le hJ)
      (Fin.val_ne_iff.mpr hi))
  have hj_ne : ((j₁ : ℕ) : ZMod N) - ((j₂ : ℕ) : ZMod N) ≠ 0 :=
    sub_ne_zero.mpr (zmod_natCast_ne_of_lt j₁.is_lt j₂.is_lt (Fin.val_ne_iff.mpr hj))
  exact mul_ne_zero hi_ne hj_ne hmul

/-- **$4$-cycle-freeness of the punctured CPM Vandermonde parity-check matrix**:
when $N$ is prime and $J \le N$, the block parity-check matrix
`blockParityCheckMatrix (puncturedCpmVandermondeBlock N J F)` over any integral domain $F$ is free
of $4$-cycles. -/
theorem thmfirst_isFourCycleFree {N J : ℕ} [NeZero N] (hN : N.Prime) (hJ : J ≤ N)
    (F : Type*) [CommRing F] [IsDomain F] :
    IsFourCycleFree (blockParityCheckMatrix (puncturedCpmVandermondeBlock N J F)) := by
  rw [blockParityCheckMatrix_puncturedCpmVandermondeBlock_eq_submatrix]
  exact (isFourCycleFree_cpmVandermondeBlock hN hJ F).submatrix
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (Prod.mk.inj h).1 (Fin.castLE_injective _ (Prod.mk.inj h).2))
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (Prod.mk.inj h).1 (Fin.castLE_injective _ (Prod.mk.inj h).2))

/-- **Tanner-graph girth bound for the punctured CPM Vandermonde parity-check matrix**:
when $N$ is prime and $J \le N$, the Tanner graph of
`blockParityCheckMatrix (puncturedCpmVandermondeBlock N J F)` has extended girth at least $6$. -/
theorem thmfirst_six_le_egirth {N J : ℕ} [NeZero N] (hN : N.Prime) (hJ : J ≤ N)
    (F : Type*) [CommRing F] [IsDomain F] :
    (6 : ℕ∞) ≤
      (tannerGraph (blockParityCheckMatrix (puncturedCpmVandermondeBlock N J F))).egirth := by
  rw [six_le_egirth_tannerGraph_iff_isFourCycleFree]; exact thmfirst_isFourCycleFree hN hJ F

/-- **Irreducibility of the $N$-th cyclotomic polynomial when $q = |F|$ is a primitive root modulo
a prime $N$**: if $N$ is prime, $F$ is a finite field with $\gcd(|F|, N) = 1$, and $|F|$ has
multiplicative order $N - 1$ in $(\mathbb{Z}/N\mathbb{Z})^\times$, then the $N$-th cyclotomic
polynomial $\Phi_N(X)$ is irreducible over $F$. -/
theorem irreducible_cyclotomic_of_orderOf_card_eq {N : ℕ} (hN : N.Prime)
    (F : Type*) [Field F] [Fintype F] (hcop : Nat.Coprime (Fintype.card F) N)
    (hord : orderOf (ZMod.unitOfCoprime (Fintype.card F) hcop) = N - 1) :
    Irreducible (Polynomial.cyclotomic N F) := by
  let p := ringChar F
  obtain ⟨f, hp_prime, hf⟩ := FiniteField.card F p
  have : Fact p.Prime := ⟨hp_prime⟩
  have hpn : p.Coprime N := (Nat.coprime_pow_left_iff f.pos p N).mp (hf ▸ hcop)
  have hunit_eq : ZMod.unitOfCoprime (p ^ (f : ℕ)) (hpn.pow_left (f : ℕ)) =
      ZMod.unitOfCoprime (Fintype.card F) hcop := by ext; simp [hf]
  refine Polynomial.irreducible_of_dvd_cyclotomic_of_natDegree hf hpn dvd_rfl ?_
  rw [hunit_eq, hord, Polynomial.natDegree_cyclotomic, Nat.totient_prime hN]

private lemma associated_gcd_X_pow_sub_one {F : Type*} [Field F] [DecidableEq F] (a b : ℕ) :
    Associated (EuclideanDomain.gcd (Polynomial.X ^ a - 1 : F[X]) (Polynomial.X ^ b - 1))
      (Polynomial.X ^ (Nat.gcd a b) - 1) := by
  induction a, b using Nat.gcd.induction with
  | H0 b =>
    rw [pow_zero, sub_self, EuclideanDomain.gcd_zero_left, Nat.gcd_zero_left]
  | H1 a b _ ih =>
    rw [Nat.gcd_rec]
    refine ih.symm.trans ?_ |>.symm
    have hadd : (Polynomial.X ^ b - 1 : F[X]) = (Polynomial.X ^ (b % a) - 1) +
        Polynomial.X ^ (b % a) * ((Polynomial.X ^ a) ^ (b / a) - 1) := by
      calc (Polynomial.X ^ b - 1 : F[X])
          = Polynomial.X ^ (a * (b / a) + b % a) - 1 := by rw [Nat.div_add_mod]
        _ = Polynomial.X ^ (a * (b / a)) * Polynomial.X ^ (b % a) - 1 := by rw [pow_add]
        _ = (Polynomial.X ^ (b % a) - 1) +
              Polynomial.X ^ (b % a) * ((Polynomial.X ^ a) ^ (b / a) - 1) := by
            rw [pow_mul]; ring
    have hdvd_pow : (Polynomial.X ^ a - 1 : F[X]) ∣ (Polynomial.X ^ a) ^ (b / a) - 1 :=
      sub_one_dvd_pow_sub_one (Polynomial.X ^ a : F[X]) (b / a)
    refine associated_of_dvd_dvd (EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_right _ _) ?_)
      (EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.gcd_dvd_left _ _))
    · have h1 := EuclideanDomain.gcd_dvd_left (Polynomial.X ^ (b % a) - 1 : F[X])
        (Polynomial.X ^ a - 1)
      have h2 := (EuclideanDomain.gcd_dvd_right (Polynomial.X ^ (b % a) - 1 : F[X])
        (Polynomial.X ^ a - 1)).trans (dvd_mul_of_dvd_right hdvd_pow (Polynomial.X ^ (b % a)))
      exact hadd ▸ dvd_add h1 h2
    · have h1 := EuclideanDomain.gcd_dvd_right (Polynomial.X ^ a - 1 : F[X])
        (Polynomial.X ^ b - 1)
      have h2 := (EuclideanDomain.gcd_dvd_left (Polynomial.X ^ a - 1 : F[X])
        (Polynomial.X ^ b - 1)).trans (dvd_mul_of_dvd_right hdvd_pow (Polynomial.X ^ (b % a)))
      have hsub_eq : (Polynomial.X ^ b - 1 : F[X]) -
          Polynomial.X ^ (b % a) * ((Polynomial.X ^ a) ^ (b / a) - 1) =
          Polynomial.X ^ (b % a) - 1 := by linear_combination hadd
      exact hsub_eq ▸ dvd_sub h1 h2

private lemma associated_gcd_X_pow_sub_X_pow_X_pow_sub_one_of_prime
    {F : Type*} [Field F] [DecidableEq F] {N : ℕ} (hN : N.Prime) {i j : Fin N} (hij : i < j) :
    Associated (EuclideanDomain.gcd (Polynomial.X ^ (i : ℕ) - Polynomial.X ^ (j : ℕ) : F[X])
      (Polynomial.X ^ N - 1)) (Polynomial.X - 1) := by
  have : NeZero N := ⟨hN.ne_zero⟩
  have hij_lt : 0 < (j : ℕ) - (i : ℕ) ∧ (j : ℕ) - (i : ℕ) < N := by
    have hj_lt := j.is_lt; have hij_nat : (i : ℕ) < (j : ℕ) := hij; omega
  have hgcd_nat : Nat.gcd ((j : ℕ) - (i : ℕ)) N = 1 := by
    rw [Nat.gcd_comm, (hN.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt hij_lt.1 hij_lt.2)).gcd_eq_one]
  have hdiff_eq : (Polynomial.X ^ (i : ℕ) - Polynomial.X ^ (j : ℕ) : F[X]) =
      -(Polynomial.X ^ (i : ℕ) * (Polynomial.X ^ ((j : ℕ) - (i : ℕ)) - 1)) := by
    have hpow : Polynomial.X ^ (i : ℕ) * Polynomial.X ^ ((j : ℕ) - (i : ℕ)) =
        (Polynomial.X ^ (j : ℕ) : F[X]) := by
      rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hij)]
    calc (Polynomial.X ^ (i : ℕ) - Polynomial.X ^ (j : ℕ) : F[X])
        = Polynomial.X ^ (i : ℕ) - Polynomial.X ^ (i : ℕ) * Polynomial.X ^ ((j : ℕ) - (i : ℕ)) :=
            by rw [hpow]
      _ = -(Polynomial.X ^ (i : ℕ) * (Polynomial.X ^ ((j : ℕ) - (i : ℕ)) - 1)) := by ring
  have hcop_X : IsCoprime (Polynomial.X ^ (i : ℕ) : F[X]) (Polynomial.X ^ N - 1) := by
    refine IsCoprime.pow_left ⟨Polynomial.X ^ (N - 1), -1, ?_⟩
    have hXpow : Polynomial.X ^ (N - 1) * Polynomial.X = (Polynomial.X ^ N : F[X]) := by
      rw [← pow_succ, Nat.sub_add_cancel NeZero.one_le]
    calc (Polynomial.X ^ (N - 1) * Polynomial.X + -1 * (Polynomial.X ^ N - 1) : F[X])
        = Polynomial.X ^ N - (Polynomial.X ^ N - 1) := by rw [hXpow]; ring
      _ = 1 := by ring
  have hdvd1 : EuclideanDomain.gcd (Polynomial.X ^ (i : ℕ) - Polynomial.X ^ (j : ℕ) : F[X])
        (Polynomial.X ^ N - 1) ∣
      EuclideanDomain.gcd (Polynomial.X ^ ((j : ℕ) - (i : ℕ)) - 1 : F[X])
        (Polynomial.X ^ N - 1) := by
    refine EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.gcd_dvd_right _ _)
    have hd : EuclideanDomain.gcd (Polynomial.X ^ (i : ℕ) - Polynomial.X ^ (j : ℕ) : F[X])
          (Polynomial.X ^ N - 1) ∣
        Polynomial.X ^ (i : ℕ) * (Polynomial.X ^ ((j : ℕ) - (i : ℕ)) - 1) := by
      rw [← dvd_neg, ← hdiff_eq]; exact EuclideanDomain.gcd_dvd_left _ _
    exact (hcop_X.symm.of_isCoprime_of_dvd_left
      (EuclideanDomain.gcd_dvd_right _ _)).dvd_of_dvd_mul_left hd
  have hdvd2 : EuclideanDomain.gcd (Polynomial.X ^ ((j : ℕ) - (i : ℕ)) - 1 : F[X])
        (Polynomial.X ^ N - 1) ∣
      EuclideanDomain.gcd (Polynomial.X ^ (i : ℕ) - Polynomial.X ^ (j : ℕ) : F[X])
        (Polynomial.X ^ N - 1) := by
    refine EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.gcd_dvd_right _ _)
    rw [hdiff_eq, dvd_neg]
    exact dvd_mul_of_dvd_right (EuclideanDomain.gcd_dvd_left _ _) _
  exact (associated_of_dvd_dvd hdvd1 hdvd2).trans
    (by simpa [hgcd_nat] using associated_gcd_X_pow_sub_one ((j : ℕ) - (i : ℕ)) N (F := F))

private lemma circulantPoly_single_one {R : Type*} [Semiring R] {N : ℕ} (j : Fin N) :
    Matrix.circulantPoly (Pi.single j (1 : R)) = Polynomial.X ^ (j : ℕ) := by
  rw [Matrix.circulantPoly_def, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; rw [Pi.single_eq_of_ne hkj, map_zero, zero_mul]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

private lemma puncturedCpmVandermondeBlock_eq_puncturedVandermonde_rowCirculant
    (N J : ℕ) [NeZero N] (F : Type*) [Semiring F] :
    puncturedCpmVandermondeBlock N J F =
      puncturedVandermondeBlock
        (fun j : Fin N ↦ Matrix.rowCirculant (Pi.single j (1 : F))) J 1 := by
  ext i j a b
  simp only [puncturedCpmVandermondeBlock_def, puncturedVandermondeBlock_apply,
    circulantShiftMatrix_pow]
  rw [(Fin.ext (Nat.mod_eq_of_lt j.is_lt) : Fin.ofNat N (j : ℕ) = j)]

private lemma natCast_ne_zero_of_irreducible_cyclotomic_prime
    {N : ℕ} (hN : N.Prime) (hN2 : 2 < N) {F : Type*} [Field F]
    (hirr : Irreducible (Polynomial.cyclotomic N F)) : (N : F) ≠ 0 := by
  have : Fact N.Prime := ⟨hN⟩
  intro hN0
  have heval : (Polynomial.cyclotomic N F).eval 1 = 0 := by
    rw [Polynomial.cyclotomic_prime, Polynomial.eval_finsetSum]; simp [hN0]
  obtain ⟨q, hq⟩ : (Polynomial.X - Polynomial.C 1 : F[X]) ∣ Polynomial.cyclotomic N F :=
    Polynomial.dvd_iff_isRoot.mpr heval
  have hq_ne : q ≠ 0 := fun h0 ↦ Polynomial.cyclotomic_ne_zero N F (by simp [hq, h0])
  have hq_deg : q.natDegree = N - 2 := by
    have hd := congrArg Polynomial.natDegree hq
    rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hN,
      Polynomial.natDegree_mul (Polynomial.monic_X_sub_C (1 : F)).ne_zero hq_ne,
      Polynomial.natDegree_X_sub_C] at hd
    omega
  exact (hirr.isUnit_or_isUnit hq).elim
    (Polynomial.not_isUnit_of_natDegree_pos _ (by
      rw [Polynomial.natDegree_X_sub_C]; exact Nat.one_pos))
    (Polynomial.not_isUnit_of_natDegree_pos _ (by omega))

/-- **MDS array code property of the $1$-punctured CPM Vandermonde construction for prime $N$**:
when $N$ is prime, $J < N$, and $F$ is any field with $(N : F) \ne 0$,
`blockArrayCode (puncturedCpmVandermondeBlock N J F)` is an $(N, N - J)$ MDS array code with
sub-packetization level $N - 1$. -/
theorem isMDSArrayCode_puncturedCpmVandermondeBlock_of_prime
    {N J : ℕ} [NeZero N] (hN : N.Prime) (hJN : J < N)
    (F : Type*) [Field F] (hN_ne : (N : F) ≠ 0) :
    TauCeti.IsMDSArrayCode (blockArrayCode (puncturedCpmVandermondeBlock N J F)) (N - J) := by
  classical
  rw [puncturedCpmVandermondeBlock_eq_puncturedVandermonde_rowCirculant]
  refine isMDSArrayCode_puncturedVandermonde_of_gcd_eq hJN hN.one_lt hN_ne
    (fun j : Fin N ↦ Pi.single j (1 : F))
    (by simpa using Polynomial.monic_X_sub_C (1 : F))
    (by simpa using Polynomial.natDegree_X_sub_C (1 : F)) fun i j hij ↦ ?_
  rw [circulantPoly_single_one, circulantPoly_single_one]
  exact associated_gcd_X_pow_sub_X_pow_X_pow_sub_one_of_prime hN hij

/-- **MDS array code property of the $1$-punctured CPM Vandermonde construction (cyclotomic
irreducibility form)**: when $N > 2$ is an odd prime, $J < N$, and $\Phi_N(X)$ is irreducible over
the field $F$, `blockArrayCode (puncturedCpmVandermondeBlock N J F)` is an $(N, N - J)$ MDS array
code with sub-packetization level $N - 1$. -/
theorem isMDSArrayCode_puncturedCpmVandermondeBlock_of_irreducible_cyclotomic
    {N J : ℕ} [NeZero N] (hN : N.Prime) (hN2 : 2 < N) (hJN : J < N)
    {F : Type*} [Field F] (hirr : Irreducible (Polynomial.cyclotomic N F)) :
    TauCeti.IsMDSArrayCode (blockArrayCode (puncturedCpmVandermondeBlock N J F)) (N - J) :=
  isMDSArrayCode_puncturedCpmVandermondeBlock_of_prime hN hJN F
    (natCast_ne_zero_of_irreducible_cyclotomic_prime hN hN2 hirr)

/-- **MDS array code property of the $1$-punctured CPM Vandermonde construction**: when $N > 2$ is
an odd prime, $J < N$, and $q = |F|$ is a primitive root modulo $N$, the array code
`blockArrayCode (puncturedCpmVandermondeBlock N J F)` is an $(N, N - J)$ MDS array code over $F$
with sub-packetization level $N - 1$. -/
theorem thmfirst_isMDSArrayCode
    {N J : ℕ} [NeZero N] (hN : N.Prime) (hN2 : 2 < N) (hJN : J < N)
    (F : Type*) [Field F] [Fintype F] (hcop : Nat.Coprime (Fintype.card F) N)
    (hord : orderOf (ZMod.unitOfCoprime (Fintype.card F) hcop) = N - 1) :
    TauCeti.IsMDSArrayCode (blockArrayCode (puncturedCpmVandermondeBlock N J F)) (N - J) :=
  isMDSArrayCode_puncturedCpmVandermondeBlock_of_irreducible_cyclotomic hN hN2 hJN
    (irreducible_cyclotomic_of_orderOf_card_eq hN F hcop hord)

/-- **Combined block MDS and $4$-cycle-free property of the $1$-punctured CPM Vandermonde
construction**: when $N > 2$ is an odd prime, $J < N$, and $q = |F|$ is a primitive root modulo
$N$, `puncturedCpmVandermondeBlock N J F` checks an $(N, N - J)$ MDS array code over $F$ with
sub-packetization level $N - 1$ whose flattened parity-check matrix is free of $4$-cycles. -/
theorem thmfirst_isMDSArrayCode_and_isFourCycleFree
    {N J : ℕ} [NeZero N] (hN : N.Prime) (hN2 : 2 < N) (hJN : J < N)
    (F : Type*) [Field F] [Fintype F] (hcop : Nat.Coprime (Fintype.card F) N)
    (hord : orderOf (ZMod.unitOfCoprime (Fintype.card F) hcop) = N - 1) :
    TauCeti.IsMDSArrayCode (blockArrayCode (puncturedCpmVandermondeBlock N J F)) (N - J) ∧
      IsFourCycleFree (blockParityCheckMatrix (puncturedCpmVandermondeBlock N J F)) :=
  ⟨thmfirst_isMDSArrayCode hN hN2 hJN F hcop hord, thmfirst_isFourCycleFree hN hJN.le F⟩

/-- **Exact rank of the unpunctured CPM Vandermonde parity-check matrix**: when $N$ is prime,
$1 \le r < N$, and $F$ is any field with $(N : F) \ne 0$,
$\mathrm{rank}(V(I_N, P_N, \dots, P_N^{N-1}; r)) = r N - r + 1$. -/
theorem rank_cpmVandermondeBlock
    {N r : ℕ} [NeZero N] (hN : N.Prime) (hr1 : 1 ≤ r) (hrN : r < N)
    (F : Type*) [Field F] (hN_ne : (N : F) ≠ 0) :
    (blockParityCheckMatrix (cpmVandermondeBlock N r F)).rank = r * N - r + 1 := by
  have hle : (blockParityCheckMatrix (cpmVandermondeBlock N r F)).rank ≤ r * N - r + 1 := by
    rw [cpmVandermondeBlock_def]; exact rank_cpmBlockMatrix_le _ hr1
  set H := blockParityCheckMatrix (cpmVandermondeBlock N r F)
  have hmds := isMDSArrayCode_puncturedCpmVandermondeBlock_of_prime hN hrN F hN_ne
  let t : Fin r ↪ Fin N := ⟨Fin.castLE hrN.le, Fin.castLE_injective hrN.le⟩
  have hunit : IsUnit (blockSubmatrix (puncturedCpmVandermondeBlock N r F) t) :=
    (isMDSArrayCode_blockArrayCode_iff_isUnit_blockSubmatrix _ hrN.le).mp hmds t
  set M_pu := blockSubmatrix (puncturedCpmVandermondeBlock N r F) t
  let embedRow : Fin r × Fin (N - 1) → Fin r × Fin N := Prod.map id (Fin.castLE (Nat.sub_le N 1))
  let embedCol : Fin r × Fin (N - 1) → Fin N × Fin N := Prod.map t (Fin.castLE (Nat.sub_le N 1))
  let p₀ : Fin r × Fin N := (⟨0, hr1⟩, ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩)
  let q₀ : Fin N × Fin N := (⟨0, NeZero.pos N⟩, ⟨N - 1, Nat.sub_lt (NeZero.pos N) Nat.one_pos⟩)
  let colMap : (Fin r × Fin (N - 1)) ⊕ Unit → Fin N × Fin N := Sum.elim embedCol (fun _ ↦ q₀)
  have huniv_unit : (Finset.univ : Finset Unit) = {()} := rfl
  have hli : LinearIndependent F (fun s : (Fin r × Fin (N - 1)) ⊕ Unit ↦ H.col (colMap s)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hc_inr : c (Sum.inr ()) = 0 := by
      have hp₀ := congrFun hc p₀
      rw [Finset.sum_apply, Pi.zero_apply, Fintype.sum_sum_type, huniv_unit,
        Finset.sum_singleton] at hp₀
      have hleft :
          ∑ q : Fin r × Fin (N - 1), (c (Sum.inl q) • H.col (colMap (Sum.inl q))) p₀ = 0 := by
        refine Finset.sum_eq_zero fun q _ ↦ ?_
        have h0 : H p₀ (embedCol q) = 0 := by
          simp only [H, blockParityCheckMatrix_apply, cpmVandermondeBlock_apply, p₀, embedCol,
            zero_mul, pow_zero, Matrix.one_apply]
          exact ite_eq_right_iff.mpr fun h ↦ False.elim (Fin.ne_of_val_ne (ne_of_gt q.2.is_lt) h)
        simp [Pi.smul_apply, Matrix.col_apply, colMap, h0]
      have hright : H p₀ q₀ = 1 := by
        simp [H, blockParityCheckMatrix_apply, cpmVandermondeBlock_apply, p₀, q₀]
      rw [hleft, zero_add] at hp₀
      simpa [Pi.smul_apply, Matrix.col_apply, colMap, hright] using hp₀
    have hc_inl : (fun q : Fin r × Fin (N - 1) ↦ c (Sum.inl q)) = 0 := by
      have hM : M_pu *ᵥ (fun q : Fin r × Fin (N - 1) ↦ c (Sum.inl q)) = 0 := by
        ext p; simp only [Pi.zero_apply]
        have hp := congrFun hc (embedRow p)
        rw [Finset.sum_apply, Pi.zero_apply, Fintype.sum_sum_type, huniv_unit,
          Finset.sum_singleton] at hp
        have hright0 : (c (Sum.inr ()) • H.col (colMap (Sum.inr ()))) (embedRow p) = 0 := by
          simp [hc_inr]
        rw [hright0, add_zero] at hp; rw [Matrix.mulVec, dotProduct, ← hp]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [Pi.smul_apply, Matrix.col_apply, colMap, Sum.elim_inl, smul_eq_mul, mul_comm]
        congr 1; simp [M_pu, H, embedRow, embedCol]
      obtain ⟨M_inv, hM_inv⟩ := hunit.exists_left_inv
      calc (fun q : Fin r × Fin (N - 1) ↦ c (Sum.inl q))
          = (M_inv * M_pu) *ᵥ (fun q ↦ c (Sum.inl q)) := by rw [hM_inv, Matrix.one_mulVec]
        _ = M_inv *ᵥ (M_pu *ᵥ (fun q ↦ c (Sum.inl q))) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hM, Matrix.mulVec_zero]
    rintro (q | ⟨⟩)
    · exact congrFun hc_inl q
    · exact hc_inr
  have hge : r * (N - 1) + 1 ≤ H.rank := by
    rw [Matrix.rank_eq_finrank_span_cols]
    let v : (Fin r × Fin (N - 1)) ⊕ Unit → Submodule.span F (Set.range H.col) :=
      fun s ↦ ⟨H.col (colMap s), Submodule.subset_span ⟨colMap s, rfl⟩⟩
    have hv_li : LinearIndependent F v := LinearIndependent.of_comp (Submodule.subtype _) hli
    simpa [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit] using
      hv_li.fintype_card_le_finrank
  have hsub : r * (N - 1) + 1 = r * N - r + 1 := by rw [Nat.mul_sub_left_distrib, mul_one]
  omega

private lemma orderOf_unitOfCoprime_eq {N n : ℕ} (hpos : 0 < n) {a : ℕ}
    (hcop : Nat.Coprime a N) (hpow : (ZMod.unitOfCoprime a hcop) ^ n = 1)
    (hmin : ∀ m : Fin n, 0 < (m : ℕ) → (ZMod.unitOfCoprime a hcop) ^ (m : ℕ) ≠ 1) :
    orderOf (ZMod.unitOfCoprime a hcop) = n := by
  rw [orderOf_eq_iff hpos]; exact ⟨hpow, fun m hlt hm0 ↦ hmin ⟨m, hlt⟩ hm0⟩

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- Concrete intended-domain non-vacuity witness for the punctured CPM Vandermonde construction on
$F = \mathbb{F}_2$, $N = 5$ (an odd prime for which $2$ is a primitive root modulo $5$), and
$J = 3$: `puncturedCpmVandermondeBlock 5 3 (ZMod 2)` checks a $(5, 2)$ MDS array code of
sub-packetization level $4$ whose parity-check matrix is free of $4$-cycles, and the unpunctured
matrix `cpmVandermondeBlock 5 3 (ZMod 2)` has rank $3 \cdot 5 - 3 + 1 = 13$. -/
theorem thmfirst_zmod2_N5_J3_witness :
    TauCeti.IsMDSArrayCode
      (blockArrayCode (puncturedCpmVandermondeBlock 5 3 (ZMod 2))) 2 ∧
    IsFourCycleFree
      (blockParityCheckMatrix (puncturedCpmVandermondeBlock 5 3 (ZMod 2))) ∧
    (blockParityCheckMatrix (cpmVandermondeBlock 5 3 (ZMod 2))).rank = 13 := by
  have hN : Nat.Prime 5 := by decide
  have hJN : 3 < 5 := by decide
  have hord2 : orderOf (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 5)) = 4 :=
    orderOf_unitOfCoprime_eq (by decide) (by decide : Nat.Coprime 2 5) (by decide) (by decide)
  have hcop : Nat.Coprime (Fintype.card (ZMod 2)) 5 := by decide
  have hunit : ZMod.unitOfCoprime (Fintype.card (ZMod 2)) hcop =
      ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 5) := by ext; simp [ZMod.card]
  have hord : orderOf (ZMod.unitOfCoprime (Fintype.card (ZMod 2)) hcop) = 5 - 1 := by
    rw [hunit, hord2]
  exact ⟨(thmfirst_isMDSArrayCode_and_isFourCycleFree hN (by decide) hJN (ZMod 2) hcop hord).1,
    (thmfirst_isMDSArrayCode_and_isFourCycleFree hN (by decide) hJN (ZMod 2) hcop hord).2,
    rank_cpmVandermondeBlock hN (by decide) hJN (ZMod 2) (by decide)⟩

/-- Concrete verification of the binary punctured CPM Vandermonde construction for $N = 67$ and
$J = 3$ over $\mathbb{F}_2$: $67$ is prime, $2$ is a primitive root modulo $67$ (multiplicative
order $66$), `puncturedCpmVandermondeBlock 67 3 (ZMod 2)` checks a $(67, 64)$ MDS array code of
sub-packetization level $66$ whose parity-check matrix is free of $4$-cycles, and the unpunctured
matrix `cpmVandermondeBlock 67 3 (ZMod 2)` has rank $3 \cdot 67 - 3 + 1 = 199$. -/
theorem example7_zmod2_N67_J3_witness :
    Nat.Prime 67 ∧
    (∃ hcop : Nat.Coprime 2 67, orderOf (ZMod.unitOfCoprime 2 hcop) = 66) ∧
    TauCeti.IsMDSArrayCode
      (blockArrayCode (puncturedCpmVandermondeBlock 67 3 (ZMod 2))) 64 ∧
    IsFourCycleFree
      (blockParityCheckMatrix (puncturedCpmVandermondeBlock 67 3 (ZMod 2))) ∧
    (blockParityCheckMatrix (cpmVandermondeBlock 67 3 (ZMod 2))).rank = 199 := by
  have hN : Nat.Prime 67 := by decide
  have hJN : 3 < 67 := by decide
  have hord2 : orderOf (ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 67)) = 66 :=
    orderOf_unitOfCoprime_eq (by decide) (by decide : Nat.Coprime 2 67) (by decide) (by decide)
  have hcop : Nat.Coprime (Fintype.card (ZMod 2)) 67 := by decide
  have hunit : ZMod.unitOfCoprime (Fintype.card (ZMod 2)) hcop =
      ZMod.unitOfCoprime 2 (by decide : Nat.Coprime 2 67) := by ext; simp [ZMod.card]
  have hord : orderOf (ZMod.unitOfCoprime (Fintype.card (ZMod 2)) hcop) = 67 - 1 := by
    rw [hunit, hord2]
  exact ⟨hN, ⟨by decide, hord2⟩,
    (thmfirst_isMDSArrayCode_and_isFourCycleFree hN (by decide) hJN (ZMod 2) hcop hord).1,
    (thmfirst_isMDSArrayCode_and_isFourCycleFree hN (by decide) hJN (ZMod 2) hcop hord).2,
    rank_cpmVandermondeBlock hN (by decide) hJN (ZMod 2) (by decide)⟩

local instance instFactPrimeThree : Fact (Nat.Prime 3) := ⟨by decide⟩

private def compositeCounterRowMap : Fin 9 → Fin 3 × Fin 4 :=
  ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3)]

private def compositeCounterColMap : Fin 9 → Fin 4 × Fin 4 :=
  ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1)]

private def compositeCounterInvRow : Fin 9 → Fin 9 → ZMod 3
  | 0 => ![1, 1, 1, 2, 2, 2, 2, 0, 2] | 1 => ![0, 2, 1, 1, 2, 0, 1, 2, 1]
  | 2 => ![0, 2, 2, 1, 1, 0, 1, 2, 1] | 3 => ![0, 0, 0, 1, 0, 0, 0, 0, 0]
  | 4 => ![0, 1, 1, 2, 2, 0, 2, 2, 2] | 5 => ![0, 0, 0, 2, 0, 0, 0, 0, 1]
  | 6 => ![0, 1, 2, 2, 2, 0, 2, 1, 2] | 7 => ![0, 1, 1, 2, 2, 1, 2, 1, 2]
  | 8 => ![0, 2, 2, 0, 1, 0, 2, 1, 1]

private def compositeCounterVec0 : Fin 3 × Fin 4 → ZMod 3 :=
  fun p ↦ if p.1 = 1 then 1 else if p.1 = 0 then -1 else 0

private def compositeCounterVec1 : Fin 3 × Fin 4 → ZMod 3 :=
  fun p ↦ if p.1 = 2 then 1 else if p.1 = 0 then -1 else 0

private def compositeCounterVec2 : Fin 3 × Fin 4 → ZMod 3 :=
  fun p ↦ if p.2.1 % 2 = 0 then (if p.1 = 2 then 1 else if p.1 = 0 then -1 else 0) else 0

private lemma compositeCounterVec_in_ker :
    let H := blockParityCheckMatrix (cpmVandermondeBlock 4 3 (ZMod 3))
    Hᵀ *ᵥ compositeCounterVec0 = 0 ∧
    Hᵀ *ᵥ compositeCounterVec1 = 0 ∧
    Hᵀ *ᵥ compositeCounterVec2 = 0 := by
  intro H
  have hEntry : ∀ (i : Fin 3) (j : Fin 4) (a b : Fin 4),
      H (i, a) (j, b) = if b - a = Fin.ofNat 4 (i.1 * j.1) then 1 else 0 := fun i j a b ↦ by
    simp [H, cpmVandermondeBlock_apply, circulantShiftMatrix_pow, Matrix.rowCirculant_apply,
      Pi.single_apply]
  refine ⟨?_, ?_, ?_⟩ <;> ext ⟨j, b⟩ <;>
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply,
      Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_four]
  · simp only [compositeCounterVec0, hEntry]; fin_cases j <;> fin_cases b <;> decide
  · simp only [compositeCounterVec1, hEntry]; fin_cases j <;> fin_cases b <;> decide
  · simp only [compositeCounterVec2, hEntry]; fin_cases j <;> fin_cases b <;> decide

private def compositeCounterSubmatrix : Matrix (Fin 9) (Fin 9) (ZMod 3) :=
  (blockParityCheckMatrix (cpmVandermondeBlock 4 3 (ZMod 3))).submatrix
    compositeCounterRowMap compositeCounterColMap

private lemma compositeCounterSubmatrix_mul_inv :
    compositeCounterSubmatrix * Matrix.of compositeCounterInvRow = 1 := by
  have hEntry : ∀ (i : Fin 3) (j : Fin 4) (a b : Fin 4),
      blockParityCheckMatrix (cpmVandermondeBlock 4 3 (ZMod 3)) (i, a) (j, b) =
        if b - a = Fin.ofNat 4 (i.1 * j.1) then 1 else 0 := fun i j a b ↦ by
    simp [cpmVandermondeBlock_apply, circulantShiftMatrix_pow, Matrix.rowCirculant_apply,
      Pi.single_apply]
  have hmul : ∀ i j : Fin 9,
      (∑ k : Fin 9, compositeCounterSubmatrix i k * compositeCounterInvRow k j) =
        if i = j then 1 else 0 := by
    dsimp only [compositeCounterSubmatrix, Matrix.submatrix_apply]
    simp_rw [hEntry]; decide
  ext i j; simpa [Matrix.mul_apply, Matrix.one_apply] using hmul i j

/-- Concrete composite-$N$ counterexample to the unguarded rank formula on $N = 4$, $r = 3$, and
$F = \mathbb{F}_3$ ($\gcd(4, 3) = 1$): `cpmVandermondeBlock 4 3 (ZMod 3)` has rank $9$ rather than
$3 \cdot 4 - 3 + 1 = 10$. -/
theorem exists_composite_cpmVandermondeBlock_rank_ne :
    Nat.Coprime 4 (Fintype.card (ZMod 3)) ∧
    (blockParityCheckMatrix (cpmVandermondeBlock 4 3 (ZMod 3))).rank = 9 ∧
    (blockParityCheckMatrix (cpmVandermondeBlock 4 3 (ZMod 3))).rank ≠ 3 * 4 - 3 + 1 := by
  set H := blockParityCheckMatrix (cpmVandermondeBlock 4 3 (ZMod 3))
  have hker := compositeCounterVec_in_ker
  let v : Fin 3 → LinearMap.ker Hᵀ.mulVecLin := ![
    ⟨compositeCounterVec0, by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hker.1⟩,
    ⟨compositeCounterVec1, by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hker.2.1⟩,
    ⟨compositeCounterVec2, by rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hker.2.2⟩
  ]
  have hv_li : LinearIndependent (ZMod 3) v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h10 := congrFun (congrArg Subtype.val hc) (1, 0)
    have h21 := congrFun (congrArg Subtype.val hc) (2, 1)
    have h20 := congrFun (congrArg Subtype.val hc) (2, 0)
    simp only [Submodule.coe_zero, Fin.sum_univ_three] at h10 h21 h20
    have hc0 : c 0 = 0 := by
      simpa [v, compositeCounterVec0, compositeCounterVec1, compositeCounterVec2] using h10
    have hc1 : c 1 = 0 := by
      simpa [v, compositeCounterVec0, compositeCounterVec1, compositeCounterVec2] using h21
    have hc2 : c 2 = 0 := by
      have hsum : c 1 + c 2 = 0 := by
        simpa [v, compositeCounterVec0, compositeCounterVec1, compositeCounterVec2] using h20
      rw [hc1, zero_add] at hsum; exact hsum
    intro i; fin_cases i <;> assumption
  have hker_le : 3 ≤ Module.finrank (ZMod 3) (LinearMap.ker Hᵀ.mulVecLin) := by
    simpa [Fintype.card_fin] using hv_li.fintype_card_le_finrank
  have hrn := LinearMap.finrank_range_add_finrank_ker Hᵀ.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_fin] at hrn
  have hrank_le : H.rank ≤ 9 := by
    have hrank : H.rank = Module.finrank (ZMod 3) (LinearMap.range Hᵀ.mulVecLin) := by
      rw [← Matrix.rank_transpose]; rfl
    omega
  have hunit_sub : IsUnit compositeCounterSubmatrix :=
    (Matrix.isUnit_iff_isUnit_det _).mpr
      (Matrix.isUnit_det_of_right_inverse compositeCounterSubmatrix_mul_inv)
  have hrank_ge : 9 ≤ H.rank := by
    have hsub_rank : compositeCounterSubmatrix.rank = 9 := by
      simpa [Fintype.card_fin] using Matrix.rank_of_isUnit compositeCounterSubmatrix hunit_sub
    rw [← hsub_rank]
    exact Matrix.rank_submatrix_le H compositeCounterRowMap compositeCounterColMap
  have hrank_eq : H.rank = 9 := le_antisymm hrank_le hrank_ge
  refine ⟨by decide, hrank_eq, ?_⟩; omega

/-! ### 3. Fan's $6$-Cycle Elimination Theorem and Girth-$8$ Block MDS LDPC Codes -/

/-- Taking a submatrix along injective row and column maps cannot decrease the extended girth of
the associated Tanner graph. -/
theorem egirth_tannerGraph_le_submatrix {ρ κ ρ' κ' F : Type*} [Zero F]
    (H : Matrix ρ κ F) {f : ρ' → ρ} {g : κ' → κ}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    (tannerGraph H).egirth ≤ (tannerGraph (H.submatrix f g)).egirth := by
  let φ : tannerGraph (H.submatrix f g) →g tannerGraph H :=
    { toFun := Sum.map f g
      map_rel' := fun {u v} huv ↦ by
        rcases u with i | j <;> rcases v with i' | j'
        · exact False.elim (not_tannerGraph_adj_inl_inl _ i i' huv)
        · rw [tannerGraph_adj_inl_inr, Matrix.submatrix_apply] at huv
          simpa only [Sum.map_inl, Sum.map_inr, tannerGraph_adj_inl_inr] using huv
        · rw [tannerGraph_adj_inr_inl, Matrix.submatrix_apply] at huv
          simpa only [Sum.map_inr, Sum.map_inl, tannerGraph_adj_inr_inl] using huv
        · exact False.elim (not_tannerGraph_adj_inr_inr _ j j' huv) }
  rw [SimpleGraph.le_egirth]
  intro a w hw
  rw [← w.length_map φ]
  exact (hw.map (Sum.map_injective.mpr ⟨hf, hg⟩)).egirth_le_length

/-- **Fan's $6$-cycle elimination condition** for an $r \times s$ submatrix
$V(P_N^{i_0}, P_N^{i_1}, \dots, P_N^{i_{s-1}}; r)$ of the CPM Vandermonde matrix: for every triple
of distinct row indices $k_1, k_2, k_3 \in \mathrm{Fin}\ r$ and every triple of distinct column
selections $u_1, u_2, u_3 \in \mathrm{Fin}\ s$,
$(k_1 - k_3) i_{u_1} + (k_2 - k_1) i_{u_2} + (k_3 - k_2) i_{u_3} \not\equiv 0 \pmod{N}$. -/
def NoSixCycleCondition {r s : ℕ} (N : ℕ) (idx : Fin s → ℕ) : Prop :=
  ∀ k₁ k₂ k₃ : Fin r, ∀ u₁ u₂ u₃ : Fin s,
    k₁ ≠ k₂ → k₂ ≠ k₃ → k₃ ≠ k₁ → u₁ ≠ u₂ → u₂ ≠ u₃ → u₃ ≠ u₁ →
    (((k₁ : ℕ) : ZMod N) - (k₃ : ℕ)) * (idx u₁ : ZMod N) +
      (((k₂ : ℕ) : ZMod N) - (k₁ : ℕ)) * (idx u₂ : ZMod N) +
      (((k₃ : ℕ) : ZMod N) - (k₂ : ℕ)) * (idx u₃ : ZMod N) ≠ 0

/-- Defining equation for `NoSixCycleCondition`. -/
theorem noSixCycleCondition_def {r s : ℕ} (N : ℕ) (idx : Fin s → ℕ) :
    NoSixCycleCondition (r := r) N idx ↔
      ∀ k₁ k₂ k₃ : Fin r, ∀ u₁ u₂ u₃ : Fin s,
        k₁ ≠ k₂ → k₂ ≠ k₃ → k₃ ≠ k₁ → u₁ ≠ u₂ → u₂ ≠ u₃ → u₃ ≠ u₁ →
        (((k₁ : ℕ) : ZMod N) - (k₃ : ℕ)) * (idx u₁ : ZMod N) +
          (((k₂ : ℕ) : ZMod N) - (k₁ : ℕ)) * (idx u₂ : ZMod N) +
          (((k₃ : ℕ) : ZMod N) - (k₂ : ℕ)) * (idx u₃ : ZMod N) ≠ 0 := Iff.rfl

/-- Unfolding `NoSixCycleCondition`. -/
@[simp, grind =]
theorem noSixCycleCondition_iff {r s : ℕ} {N : ℕ} {idx : Fin s → ℕ} :
    NoSixCycleCondition (r := r) N idx ↔
      ∀ k₁ k₂ k₃ : Fin r, ∀ u₁ u₂ u₃ : Fin s,
        k₁ ≠ k₂ → k₂ ≠ k₃ → k₃ ≠ k₁ → u₁ ≠ u₂ → u₂ ≠ u₃ → u₃ ≠ u₁ →
        (((k₁ : ℕ) : ZMod N) - (k₃ : ℕ)) * (idx u₁ : ZMod N) +
          (((k₂ : ℕ) : ZMod N) - (k₁ : ℕ)) * (idx u₂ : ZMod N) +
          (((k₃ : ℕ) : ZMod N) - (k₂ : ℕ)) * (idx u₃ : ZMod N) ≠ 0 := Iff.rfl

private lemma tannerGraph_walk_isLeft_iff_even {ρ κ F : Type*} [Zero F] {H : Matrix ρ κ F}
    {u v : ρ ⊕ κ} (w : (tannerGraph H).Walk u v) : (u.isLeft = v.isLeft) ↔ Even w.length := by
  induction w with
  | nil => simp
  | @cons x y z hxy _ ih =>
    rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ← ih]
    rcases x with i | j <;> rcases y with i' | j'
    · exact False.elim (not_tannerGraph_adj_inl_inl _ i i' hxy)
    · cases z.isLeft <;> simp
    · cases z.isLeft <;> simp
    · exact False.elim (not_tannerGraph_adj_inr_inr _ j j' hxy)

private lemma fin_val_zmod_injective {N : ℕ} {x y : Fin N}
    (h : ((x : ℕ) : ZMod N) = ((y : ℕ) : ZMod N)) : x = y := by
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt x.is_lt, ZMod.val_natCast_of_lt y.is_lt] at hv; exact Fin.ext hv

private lemma cpmBlockMatrix_entry_ne_zero_iff_zmod {r s N : ℕ} [NeZero N] {F : Type*}
    [Semiring F] [Nontrivial F] (f : Fin r → Fin s → ℕ) (k : Fin r) (u : Fin s) (a b : Fin N) :
    blockParityCheckMatrix (cpmBlockMatrix N F f) (k, a) (u, b) ≠ 0 ↔
      ((b : ℕ) : ZMod N) - ((a : ℕ) : ZMod N) = (f k u : ZMod N) := by
  rw [blockParityCheckMatrix_apply, cpmBlockMatrix_apply, circulantShiftMatrix_pow,
    Matrix.rowCirculant_apply, ne_eq, Pi.single_apply, ite_eq_right_iff,
    Classical.not_imp, and_iff_left one_ne_zero]
  have hsub : (((b - a : Fin N) : ℕ) : ZMod N) = ((b : ℕ) : ZMod N) - ((a : ℕ) : ZMod N) := by
    have hadd : ((((b - a) + a : Fin N) : ℕ) : ZMod N) =
        (((b - a : Fin N) : ℕ) : ZMod N) + ((a : ℕ) : ZMod N) := by
      rw [Fin.val_add, ZMod.natCast_mod, Nat.cast_add]
    rw [sub_add_cancel] at hadd; exact eq_sub_of_add_eq hadd.symm
  have hm : (((Fin.ofNat N (f k u) : Fin N) : ℕ) : ZMod N) = (f k u : ZMod N) :=
    ZMod.natCast_mod (f k u) N
  refine ⟨fun h ↦ by rw [← hsub, ← hm, h], fun h ↦ fin_val_zmod_injective ?_⟩
  rw [hsub, hm, h]

private lemma no_six_cycle_config {r s N : ℕ} {idx : Fin s → ℕ}
    (h6 : NoSixCycleCondition (r := r) N idx)
    (p₁ p₂ p₃ : Fin r × Fin N) (q₁ q₂ q₃ : Fin s × Fin N)
    (hp12 : p₁ ≠ p₂) (hp23 : p₂ ≠ p₃) (hp31 : p₃ ≠ p₁)
    (hq12 : q₁ ≠ q₂) (hq23 : q₂ ≠ q₃) (hq31 : q₃ ≠ q₁)
    (e11 : ((q₁.2 : ℕ) : ZMod N) - ((p₁.2 : ℕ) : ZMod N) =
      ((p₁.1 : ℕ) : ZMod N) * (idx q₁.1 : ZMod N))
    (e21 : ((q₁.2 : ℕ) : ZMod N) - ((p₂.2 : ℕ) : ZMod N) =
      ((p₂.1 : ℕ) : ZMod N) * (idx q₁.1 : ZMod N))
    (e22 : ((q₂.2 : ℕ) : ZMod N) - ((p₂.2 : ℕ) : ZMod N) =
      ((p₂.1 : ℕ) : ZMod N) * (idx q₂.1 : ZMod N))
    (e32 : ((q₂.2 : ℕ) : ZMod N) - ((p₃.2 : ℕ) : ZMod N) =
      ((p₃.1 : ℕ) : ZMod N) * (idx q₂.1 : ZMod N))
    (e33 : ((q₃.2 : ℕ) : ZMod N) - ((p₃.2 : ℕ) : ZMod N) =
      ((p₃.1 : ℕ) : ZMod N) * (idx q₃.1 : ZMod N))
    (e13 : ((q₃.2 : ℕ) : ZMod N) - ((p₁.2 : ℕ) : ZMod N) =
      ((p₁.1 : ℕ) : ZMod N) * (idx q₃.1 : ZMod N)) : False := by
  have hk12 : p₁.1 ≠ p₂.1 := fun h ↦ hp12 (Prod.ext h (fin_val_zmod_injective (by
    rw [h] at e11; linear_combination e21 - e11)))
  have hk23 : p₂.1 ≠ p₃.1 := fun h ↦ hp23 (Prod.ext h (fin_val_zmod_injective (by
    rw [h] at e22; linear_combination e32 - e22)))
  have hk31 : p₃.1 ≠ p₁.1 := fun h ↦ hp31 (Prod.ext h (fin_val_zmod_injective (by
    rw [h] at e33; linear_combination e13 - e33)))
  have hu12 : q₁.1 ≠ q₂.1 := fun h ↦ hq12 (Prod.ext h (fin_val_zmod_injective (by
    rw [h] at e21; linear_combination e21 - e22)))
  have hu23 : q₂.1 ≠ q₃.1 := fun h ↦ hq23 (Prod.ext h (fin_val_zmod_injective (by
    rw [h] at e32; linear_combination e32 - e33)))
  have hu31 : q₃.1 ≠ q₁.1 := fun h ↦ hq31 (Prod.ext h (fin_val_zmod_injective (by
    rw [h] at e13; linear_combination e13 - e11)))
  exact h6 p₁.1 p₃.1 p₂.1 q₁.1 q₃.1 q₂.1 hk31.symm hk23.symm hk12.symm
    hu31.symm hu23.symm hu12.symm (by linear_combination -e11 + e21 - e33 + e13 - e22 + e32)

private lemma eight_le_egirth_cpmColumnSubmatrix_of_isFourCycleFree
    {r s N : ℕ} [NeZero N] {F : Type*} [CommRing F] [IsDomain F] (idx : Fin s → ℕ)
    (h4 : IsFourCycleFree
      (blockParityCheckMatrix
        (cpmBlockMatrix N F (fun (k : Fin r) (u : Fin s) ↦ (k : ℕ) * idx u))))
    (h6 : NoSixCycleCondition (r := r) N idx) :
    (8 : ℕ∞) ≤
      (tannerGraph
        (blockParityCheckMatrix
          (cpmBlockMatrix N F (fun (k : Fin r) (u : Fin s) ↦ (k : ℕ) * idx u)))).egirth := by
  set H := blockParityCheckMatrix
    (cpmBlockMatrix N F (fun (k : Fin r) (u : Fin s) ↦ (k : ℕ) * idx u))
  have h6le : (6 : ℕ∞) ≤ (tannerGraph H).egirth :=
    (six_le_egirth_tannerGraph_iff_isFourCycleFree H).mpr h4
  rw [SimpleGraph.le_egirth]
  intro v₀ w hw
  have heven : Even w.length := (tannerGraph_walk_isLeft_iff_even w).mp rfl
  have hge6 : 6 ≤ w.length := by exact_mod_cast (SimpleGraph.le_egirth.mp h6le v₀ w hw)
  by_contra! hlt
  have hlt8 : w.length < 8 := by exact_mod_cast hlt
  obtain ⟨m, hm⟩ := heven
  have hlen6 : w.length = 6 := by omega
  rcases w with _ | @⟨_, v₁, _, ha1, _ | @⟨_, v₂, _, ha2, _ | @⟨_, v₃, _, ha3,
    _ | @⟨_, v₄, _, ha4, _ | @⟨_, v₅, _, ha5, _ | @⟨_, _, _, ha6, _ | _⟩⟩⟩⟩⟩⟩
  · simp at hlen6
  · simp at hlen6
  · simp at hlen6
  · simp at hlen6
  · simp at hlen6
  · simp at hlen6
  · have hsupp := hw.support_nodup
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hsupp
    rcases hsupp with ⟨⟨-, hv₁v₃, -, hv₁v₅, -⟩, ⟨-, hv₂v₄, -, hv₂v₀⟩,
      ⟨-, hv₃v₅, -⟩, ⟨-, hv₄v₀⟩, -⟩
    have hent : ∀ (p : Fin r × Fin N) (q : Fin s × Fin N), H p q ≠ 0 →
        ((q.2 : ℕ) : ZMod N) - ((p.2 : ℕ) : ZMod N) =
          ((p.1 : ℕ) : ZMod N) * (idx q.1 : ZMod N) := fun p q hpq ↦ by
      rw [cpmBlockMatrix_entry_ne_zero_iff_zmod] at hpq; simpa [Nat.cast_mul] using hpq
    rcases v₀ with p₁ | q₁
    · rcases v₁ with i | q₁
      · exact False.elim (not_tannerGraph_adj_inl_inl _ p₁ i ha1)
      · rcases v₂ with p₂ | j
        · rcases v₃ with i' | q₂
          · exact False.elim (not_tannerGraph_adj_inl_inl _ p₂ i' ha3)
          · rcases v₄ with p₃ | j'
            · rcases v₅ with i'' | q₃
              · exact False.elim (not_tannerGraph_adj_inl_inl _ p₃ i'' ha5)
              · exact no_six_cycle_config h6 p₁ p₂ p₃ q₁ q₂ q₃
                  (fun h ↦ hv₂v₀ (by rw [h])) (fun h ↦ hv₂v₄ (by rw [h]))
                  (fun h ↦ hv₄v₀ (by rw [h])) (fun h ↦ hv₁v₃ (by rw [h]))
                  (fun h ↦ hv₃v₅ (by rw [h])) (fun h ↦ hv₁v₅ (by rw [h]))
                  (hent p₁ q₁ (tannerGraph_adj_inl_inr H p₁ q₁ |>.mp ha1))
                  (hent p₂ q₁ (tannerGraph_adj_inr_inl H q₁ p₂ |>.mp ha2))
                  (hent p₂ q₂ (tannerGraph_adj_inl_inr H p₂ q₂ |>.mp ha3))
                  (hent p₃ q₂ (tannerGraph_adj_inr_inl H q₂ p₃ |>.mp ha4))
                  (hent p₃ q₃ (tannerGraph_adj_inl_inr H p₃ q₃ |>.mp ha5))
                  (hent p₁ q₃ (tannerGraph_adj_inr_inl H q₃ p₁ |>.mp ha6))
            · exact False.elim (not_tannerGraph_adj_inr_inr _ q₂ j' ha4)
        · exact False.elim (not_tannerGraph_adj_inr_inr _ q₁ j ha2)
    · rcases v₁ with p₂ | j
      · rcases v₂ with i | q₂
        · exact False.elim (not_tannerGraph_adj_inl_inl _ p₂ i ha2)
        · rcases v₃ with p₃ | j'
          · rcases v₄ with i' | q₃
            · exact False.elim (not_tannerGraph_adj_inl_inl _ p₃ i' ha4)
            · rcases v₅ with p₁ | j''
              · exact no_six_cycle_config h6 p₁ p₂ p₃ q₁ q₂ q₃
                  (fun h ↦ hv₁v₅ (by rw [h])) (fun h ↦ hv₁v₃ (by rw [h]))
                  (fun h ↦ hv₃v₅ (by rw [h])) (fun h ↦ hv₂v₀ (by rw [h]))
                  (fun h ↦ hv₂v₄ (by rw [h])) (fun h ↦ hv₄v₀ (by rw [h]))
                  (hent p₁ q₁ (tannerGraph_adj_inl_inr H p₁ q₁ |>.mp ha6))
                  (hent p₂ q₁ (tannerGraph_adj_inr_inl H q₁ p₂ |>.mp ha1))
                  (hent p₂ q₂ (tannerGraph_adj_inl_inr H p₂ q₂ |>.mp ha2))
                  (hent p₃ q₂ (tannerGraph_adj_inr_inl H q₂ p₃ |>.mp ha3))
                  (hent p₃ q₃ (tannerGraph_adj_inl_inr H p₃ q₃ |>.mp ha4))
                  (hent p₁ q₃ (tannerGraph_adj_inr_inl H q₃ p₁ |>.mp ha5))
              · exact False.elim (not_tannerGraph_adj_inr_inr _ q₃ j'' ha5)
          · exact False.elim (not_tannerGraph_adj_inr_inr _ q₂ j' ha3)
      · exact False.elim (not_tannerGraph_adj_inr_inr _ q₁ j ha1)
  · exfalso; simp only [SimpleGraph.Walk.length_cons] at hlen6; omega

private lemma isFourCycleFree_cpmColumnSubmatrix_of_prime
    {N r s : ℕ} [NeZero N] (hN : N.Prime) (hr : r ≤ N) (F : Type*) [CommRing F] [IsDomain F]
    {idx : Fin s → ℕ} (hidx_lt : ∀ u, idx u < N) (hidx_inj : Function.Injective idx) :
    IsFourCycleFree
      (blockParityCheckMatrix
        (cpmBlockMatrix N F (fun (k : Fin r) (u : Fin s) ↦ (k : ℕ) * idx u))) := by
  let sel : Fin s ↪ Fin N :=
    ⟨fun u ↦ ⟨idx u, hidx_lt u⟩, fun u₁ u₂ h ↦ hidx_inj (Fin.mk.inj_iff.mp h)⟩
  have hsub :
      blockParityCheckMatrix
        (cpmBlockMatrix N F (fun (k : Fin r) (u : Fin s) ↦ (k : ℕ) * idx u)) =
      (blockParityCheckMatrix (cpmVandermondeBlock N r F)).submatrix id (Prod.map sel id) := by
    ext ⟨k, a⟩ ⟨u, b⟩
    simp only [Matrix.submatrix_apply, blockParityCheckMatrix_apply, cpmBlockMatrix_apply,
      cpmVandermondeBlock_apply, id_eq, Prod.map_apply]
    rfl
  rw [hsub]
  exact (isFourCycleFree_cpmVandermondeBlock hN hr F).submatrix Function.injective_id
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (sel.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2)

/-- **Fan's $6$-cycle elimination theorem for CPM Vandermonde column submatrices**: when $N$ is
prime, $r \le N$, $F$ is an integral domain, and an injective column selection `idx : Fin s → ℕ`
with `idx u < N` satisfies `NoSixCycleCondition (r := r) N idx`, the Tanner graph of the
$r \times s$ CPM column submatrix has extended girth at least $8$. -/
theorem eight_le_egirth_cpmColumnSubmatrix_of_prime
    {N r s : ℕ} [NeZero N] (hN : N.Prime) (hr : r ≤ N) (F : Type*) [CommRing F] [IsDomain F]
    {idx : Fin s → ℕ} (hidx_lt : ∀ u, idx u < N) (hidx_inj : Function.Injective idx)
    (h6 : NoSixCycleCondition (r := r) N idx) :
    (8 : ℕ∞) ≤
      (tannerGraph
        (blockParityCheckMatrix
          (cpmBlockMatrix N F (fun (k : Fin r) (u : Fin s) ↦ (k : ℕ) * idx u)))).egirth :=
  eight_le_egirth_cpmColumnSubmatrix_of_isFourCycleFree idx
    (isFourCycleFree_cpmColumnSubmatrix_of_prime hN hr F hidx_lt hidx_inj) h6

private lemma egirth_cpmColumnSubmatrix_le_punctured
    {r s N τ : ℕ} [NeZero N] (F : Type*) [Semiring F] (idx : Fin s → ℕ) :
    (tannerGraph
      (blockParityCheckMatrix
        (cpmBlockMatrix N F (fun (k : Fin r) (u : Fin s) ↦ (k : ℕ) * idx u)))).egirth ≤
    (tannerGraph
      (blockParityCheckMatrix
        (fun (k : Fin r) (u : Fin s) ↦
          punctureMatrix ((circulantShiftMatrix N F) ^ ((k : ℕ) * idx u)) τ))).egirth := by
  have hsub : blockParityCheckMatrix
      (fun (k : Fin r) (u : Fin s) ↦
        punctureMatrix ((circulantShiftMatrix N F) ^ ((k : ℕ) * idx u)) τ) =
      (blockParityCheckMatrix
        (cpmBlockMatrix N F (fun (k : Fin r) (u : Fin s) ↦ (k : ℕ) * idx u))).submatrix
        (Prod.map id (Fin.castLE (Nat.sub_le N τ)))
        (Prod.map id (Fin.castLE (Nat.sub_le N τ))) := by
    ext ⟨k, a⟩ ⟨u, b⟩; simp [punctureMatrix_apply]
  rw [hsub]
  exact egirth_tannerGraph_le_submatrix _
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (Prod.mk.inj h).1 (Fin.castLE_injective _ (Prod.mk.inj h).2))
    (fun ⟨_, _⟩ ⟨_, _⟩ h ↦ Prod.ext (Prod.mk.inj h).1 (Fin.castLE_injective _ (Prod.mk.inj h).2))

/-- **Extended-girth $\ge 8$ corollary for $\tau$-punctured CPM Vandermonde column submatrices**:
under the hypotheses of `eight_le_egirth_cpmColumnSubmatrix_of_prime`, puncturing the last $\tau$
rows and columns in every block preserves extended girth at least $8$. -/
theorem eight_le_egirth_puncturedCpmColumnSubmatrix_of_prime
    {N r s : ℕ} [NeZero N] (hN : N.Prime) (hr : r ≤ N) (F : Type*) [CommRing F] [IsDomain F]
    {idx : Fin s → ℕ} (hidx_lt : ∀ u, idx u < N) (hidx_inj : Function.Injective idx)
    (h6 : NoSixCycleCondition (r := r) N idx) (τ : ℕ) :
    (8 : ℕ∞) ≤
      (tannerGraph
        (blockParityCheckMatrix
          (fun (k : Fin r) (u : Fin s) ↦
            punctureMatrix ((circulantShiftMatrix N F) ^ ((k : ℕ) * idx u)) τ))).egirth :=
  (eight_le_egirth_cpmColumnSubmatrix_of_prime hN hr F hidx_lt hidx_inj h6).trans
    (egirth_cpmColumnSubmatrix_le_punctured F idx)

private lemma fin3_noSixCycleCondition_of_no_midpoint {s N : ℕ} (idx : Fin s → ℕ)
    (hmid : ∀ u₁ u₂ u₃ : Fin s, u₁ ≠ u₂ → u₂ ≠ u₃ → u₃ ≠ u₁ →
      (idx u₁ : ZMod N) + (idx u₂ : ZMod N) ≠ 2 * (idx u₃ : ZMod N)) :
    NoSixCycleCondition (r := 3) N idx := by
  intro k₁ k₂ k₃ u₁ u₂ u₃ hk12 hk23 hk31 hu12 hu23 hu31 h0
  fin_cases k₁ <;> fin_cases k₂ <;> fin_cases k₃ <;> try { contradiction }
  · dsimp at h0; push_cast at h0; exact hmid u₂ u₃ u₁ hu23 hu31 hu12 (by linear_combination h0)
  · dsimp at h0; push_cast at h0
    exact hmid u₁ u₃ u₂ hu31.symm hu23.symm hu12.symm (by linear_combination -h0)
  · dsimp at h0; push_cast at h0; exact hmid u₁ u₂ u₃ hu12 hu23 hu31 (by linear_combination -h0)
  · dsimp at h0; push_cast at h0; exact hmid u₁ u₂ u₃ hu12 hu23 hu31 (by linear_combination h0)
  · dsimp at h0; push_cast at h0; exact hmid u₃ u₁ u₂ hu31 hu12 hu23 (by linear_combination h0)
  · dsimp at h0; push_cast at h0; exact hmid u₂ u₃ u₁ hu23 hu31 hu12 (by linear_combination -h0)

private def inExample8M2 : ℕ → Bool
  | 23 | 29 | 12 | 55 | 43 | 28 | 37 | 38 | 10 | 65 | 56 | 41 => true
  | _ => false

/-- Verification of Fan's $6$-cycle elimination condition on $N = 67$, $r = 3$, and the $12$-column
index tuple $M_2 = (23, 29, 12, 55, 43, 28, 37, 38, 10, 65, 56, 41)$. -/
theorem example8_noSixCycleCondition :
    NoSixCycleCondition (r := 3) 67 ![23, 29, 12, 55, 43, 28, 37, 38, 10, 65, 56, 41] := by
  let idx : Fin 12 → ℕ := ![23, 29, 12, 55, 43, 28, 37, 38, 10, 65, 56, 41]
  have hlt : ∀ u : Fin 12, idx u < 67 := by dsimp [idx]; decide
  have hin : ∀ u : Fin 12, inExample8M2 (idx u) = true := by dsimp [idx]; decide
  have hmid_out : ∀ u₁ u₂ : Fin 12, u₁ ≠ u₂ →
      inExample8M2 (((idx u₁ + idx u₂) * 34) % 67) = false := by dsimp [idx]; decide
  refine fin3_noSixCycleCondition_of_no_midpoint idx fun u₁ u₂ u₃ hu12 _ _ heq ↦ ?_
  have h34 : (((idx u₁ + idx u₂) * 34 : ℕ) : ZMod 67) = (idx u₃ : ZMod 67) := by
    have htwo : ((2 : ZMod 67) * (34 : ZMod 67)) = 1 := by decide
    calc (((idx u₁ + idx u₂) * 34 : ℕ) : ZMod 67)
        = ((idx u₁ : ZMod 67) + (idx u₂ : ZMod 67)) * (34 : ZMod 67) := by push_cast; ring
      _ = (2 * (idx u₃ : ZMod 67)) * (34 : ZMod 67) := by rw [heq]
      _ = ((2 : ZMod 67) * (34 : ZMod 67)) * (idx u₃ : ZMod 67) := by ring
      _ = (idx u₃ : ZMod 67) := by rw [htwo, one_mul]
  have hval : ((idx u₁ + idx u₂) * 34) % 67 = idx u₃ := by
    have hv := congrArg ZMod.val h34
    rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt (hlt u₃)] at hv
  have hf := hmid_out u₁ u₂ hu12; rw [hval, hin u₃] at hf; exact Bool.false_ne_true hf.symm

private lemma isMDSArrayCode_punctured67_sub {s : ℕ} (hrs : 3 ≤ s)
    (idx : Fin s → ℕ) (hlt : ∀ u, idx u < 67) (hinj : Function.Injective idx) :
    TauCeti.IsMDSArrayCode
      (blockArrayCode
        (fun (k : Fin 3) (u : Fin s) ↦
          punctureMatrix ((circulantShiftMatrix 67 (ZMod 2)) ^ ((k : ℕ) * idx u)) 1))
      (s - 3) := by
  let sel : Fin s ↪ Fin 67 :=
    ⟨fun u ↦ ⟨idx u, hlt u⟩, fun u₁ u₂ h ↦ hinj (Fin.mk.inj_iff.mp h)⟩
  have hpunc :
      (fun (k : Fin 3) (u : Fin s) ↦
        punctureMatrix ((circulantShiftMatrix 67 (ZMod 2)) ^ ((k : ℕ) * idx u)) 1) =
      fun (k : Fin 3) (u : Fin s) ↦ puncturedCpmVandermondeBlock 67 3 (ZMod 2) k (sel u) := by
    ext k u a b; rw [puncturedCpmVandermondeBlock_apply]; rfl
  rw [hpunc]
  exact isMDSArrayCode_blockArrayCode_comp_embedding
    (puncturedCpmVandermondeBlock 67 3 (ZMod 2)) hrs (by decide) sel
    example7_zmod2_N67_J3_witness.2.2.1

/-- Concrete verification of the girth-$8$ binary $3 \times 12$ CPM Vandermonde column-selection
construction for $N = 67$ and $M_2 = (23, 29, 12, 55, 43, 28, 37, 38, 10, 65, 56, 41)$ over
$\mathbb{F}_2$: both the unpunctured and $1$-punctured parity-check matrices have Tanner-graph
extended girth at least $8$, and the $1$-punctured matrix checks a $(12, 9)$ MDS array code of
sub-packetization level $66$. -/
theorem example8_eight_le_egirth :
    let idx : Fin 12 → ℕ := ![23, 29, 12, 55, 43, 28, 37, 38, 10, 65, 56, 41]
    (8 : ℕ∞) ≤
      (tannerGraph
        (blockParityCheckMatrix
          (cpmBlockMatrix 67 (ZMod 2) (fun (k : Fin 3) (u : Fin 12) ↦ (k : ℕ) * idx u)))).egirth ∧
    (8 : ℕ∞) ≤
      (tannerGraph
        (blockParityCheckMatrix
          (fun (k : Fin 3) (u : Fin 12) ↦
            punctureMatrix ((circulantShiftMatrix 67 (ZMod 2)) ^ ((k : ℕ) * idx u)) 1))).egirth ∧
    TauCeti.IsMDSArrayCode
      (blockArrayCode
        (fun (k : Fin 3) (u : Fin 12) ↦
          punctureMatrix ((circulantShiftMatrix 67 (ZMod 2)) ^ ((k : ℕ) * idx u)) 1)) 9 := by
  intro idx
  have hlt : ∀ u : Fin 12, idx u < 67 := by dsimp [idx]; decide
  have hinj : Function.Injective idx := by dsimp [idx]; decide
  exact ⟨eight_le_egirth_cpmColumnSubmatrix_of_prime (by decide) (by decide) (ZMod 2) hlt hinj
      example8_noSixCycleCondition,
    eight_le_egirth_puncturedCpmColumnSubmatrix_of_prime (by decide) (by decide) (ZMod 2) hlt hinj
      example8_noSixCycleCondition 1,
    isMDSArrayCode_punctured67_sub (by decide) idx hlt hinj⟩

private lemma punctured67_entry_ne_zero {s : ℕ} (idx : Fin s → ℕ)
    (k : Fin 3) (u : Fin s) (a b : Fin 66)
    (heq : (Fin.castLE (Nat.sub_le 67 1) b) - (Fin.castLE (Nat.sub_le 67 1) a) =
      Fin.ofNat 67 ((k : ℕ) * idx u)) :
    blockParityCheckMatrix
      (fun (k : Fin 3) (u : Fin s) ↦
        punctureMatrix ((circulantShiftMatrix 67 (ZMod 2)) ^ ((k : ℕ) * idx u)) 1)
      (k, a) (u, b) ≠ 0 := by
  simp [punctureMatrix_apply, circulantShiftMatrix_pow, Matrix.rowCirculant_apply, heq]

/-- Exact Tanner-graph girth verification (`egirth = 8` and `girth = 8`) for both the unpunctured
and $1$-punctured $3 \times 12$ binary CPM Vandermonde column-selection matrices on $N = 67$ and
$M_2 = (23, 29, 12, 55, 43, 28, 37, 38, 10, 65, 56, 41)$, together with the $(12, 9)$ MDS array
code property of sub-packetization level $66$. -/
theorem example8_girth_eq_eight :
    let idx : Fin 12 → ℕ := ![23, 29, 12, 55, 43, 28, 37, 38, 10, 65, 56, 41]
    let H₁' := blockParityCheckMatrix
      (cpmBlockMatrix 67 (ZMod 2) (fun (k : Fin 3) (u : Fin 12) ↦ (k : ℕ) * idx u))
    let H₂' := blockParityCheckMatrix
      (fun (k : Fin 3) (u : Fin 12) ↦
        punctureMatrix ((circulantShiftMatrix 67 (ZMod 2)) ^ ((k : ℕ) * idx u)) 1)
    (tannerGraph H₁').egirth = 8 ∧ (tannerGraph H₁').girth = 8 ∧
    (tannerGraph H₂').egirth = 8 ∧ (tannerGraph H₂').girth = 8 ∧
    TauCeti.IsMDSArrayCode
      (blockArrayCode
        (fun (k : Fin 3) (u : Fin 12) ↦
          punctureMatrix ((circulantShiftMatrix 67 (ZMod 2)) ^ ((k : ℕ) * idx u)) 1)) 9 := by
  intro idx H₁' H₂'
  have ⟨hle1, hle2, hmds⟩ := example8_eight_le_egirth
  have hle8_2 : (tannerGraph H₂').egirth ≤ 8 := by
    refine egirth_tannerGraph_le_eight_of_eightCycle H₂'
      (r₁ := (0, 0)) (r₂ := (1, 44)) (r₃ := (0, 6)) (r₄ := (1, 30))
      (c₁ := (0, 0)) (c₂ := (1, 6)) (c₃ := (4, 6)) (c₄ := (6, 0))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (punctured67_entry_ne_zero idx 0 0 0 0 (by decide))
      (punctured67_entry_ne_zero idx 1 0 44 0 (by decide))
      (punctured67_entry_ne_zero idx 1 1 44 6 (by decide))
      (punctured67_entry_ne_zero idx 0 1 6 6 (by decide))
      (punctured67_entry_ne_zero idx 0 4 6 6 (by decide))
      (punctured67_entry_ne_zero idx 1 4 30 6 (by decide))
      (punctured67_entry_ne_zero idx 1 6 30 0 (by decide))
      (punctured67_entry_ne_zero idx 0 6 0 0 (by decide))
  have heg2 : (tannerGraph H₂').egirth = 8 := le_antisymm hle8_2 hle2
  have heg1 : (tannerGraph H₁').egirth = 8 :=
    le_antisymm ((egirth_cpmColumnSubmatrix_le_punctured (ZMod 2) idx).trans heg2.le) hle1
  exact ⟨heg1, tannerGraph_girth_eq_of_egirth_eq_natCast heg1,
    heg2, tannerGraph_girth_eq_of_egirth_eq_natCast heg2, hmds⟩

/-- Exact Tanner-graph girth verification (`egirth = 6` and `girth = 6`) for the comparison
first-$13$-column unpunctured and $1$-punctured $3 \times 13$ binary CPM Vandermonde matrices on
$N = 67$ (`idx u = u`), together with the $(13, 10)$ MDS array code property of sub-packetization
level $66$. -/
theorem example8_first13_girth_eq_six :
    let idx : Fin 13 → ℕ := fun u ↦ (u : ℕ)
    let H₇ := blockParityCheckMatrix
      (cpmBlockMatrix 67 (ZMod 2) (fun (k : Fin 3) (u : Fin 13) ↦ (k : ℕ) * idx u))
    let H₈ := blockParityCheckMatrix
      (fun (k : Fin 3) (u : Fin 13) ↦
        punctureMatrix ((circulantShiftMatrix 67 (ZMod 2)) ^ ((k : ℕ) * idx u)) 1)
    (tannerGraph H₇).egirth = 6 ∧ (tannerGraph H₇).girth = 6 ∧
    (tannerGraph H₈).egirth = 6 ∧ (tannerGraph H₈).girth = 6 ∧
    TauCeti.IsMDSArrayCode
      (blockArrayCode
        (fun (k : Fin 3) (u : Fin 13) ↦
          punctureMatrix ((circulantShiftMatrix 67 (ZMod 2)) ^ ((k : ℕ) * idx u)) 1)) 10 := by
  intro idx H₇ H₈
  have hlt : ∀ u : Fin 13, idx u < 67 := fun u ↦ u.is_lt.trans (by decide)
  have hinj : Function.Injective idx := fun u₁ u₂ h ↦ Fin.ext h
  have hle6_7 : (6 : ℕ∞) ≤ (tannerGraph H₇).egirth :=
    (six_le_egirth_tannerGraph_iff_isFourCycleFree H₇).mpr
      (isFourCycleFree_cpmColumnSubmatrix_of_prime (by decide) (by decide) (ZMod 2) hlt hinj)
  have hle6_8 : (6 : ℕ∞) ≤ (tannerGraph H₈).egirth :=
    hle6_7.trans (egirth_cpmColumnSubmatrix_le_punctured (ZMod 2) idx)
  have hge6_8 : (tannerGraph H₈).egirth ≤ 6 := by
    refine egirth_tannerGraph_le_six_of_sixCycle H₈
      (r₁ := (0, 2)) (r₂ := (1, 0)) (r₃ := (2, 0))
      (c₁ := (2, 2)) (c₂ := (0, 0)) (c₃ := (1, 2))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (punctured67_entry_ne_zero idx 0 2 2 2 (by decide))
      (punctured67_entry_ne_zero idx 1 2 0 2 (by decide))
      (punctured67_entry_ne_zero idx 1 0 0 0 (by decide))
      (punctured67_entry_ne_zero idx 2 0 0 0 (by decide))
      (punctured67_entry_ne_zero idx 2 1 0 2 (by decide))
      (punctured67_entry_ne_zero idx 0 1 2 2 (by decide))
  have heg8 : (tannerGraph H₈).egirth = 6 := le_antisymm hge6_8 hle6_8
  have heg7 : (tannerGraph H₇).egirth = 6 :=
    le_antisymm ((egirth_cpmColumnSubmatrix_le_punctured (ZMod 2) idx).trans heg8.le) hle6_7
  exact ⟨heg7, tannerGraph_girth_eq_of_egirth_eq_natCast heg7,
    heg8, tannerGraph_girth_eq_of_egirth_eq_natCast heg8,
    isMDSArrayCode_punctured67_sub (by decide) idx hlt hinj⟩

end PuncturedVandermondeScheme

end Papers.arxiv_2511_22183

end
