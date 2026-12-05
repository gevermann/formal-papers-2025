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
import Mathlib.Data.Nat.Bitwise
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.RingTheory.AdjoinRoot

/-!
# Block MDS LDPC Codes from Unpunctured Circulant Shift Matrices

This module formalizes Section 3.2 of Hongwei Zhu, Xuantai Wu, Jingjie Lv, Qinshan Zhang, and
Shu-Tao Xia, *"Constructions of block MDS LDPC codes from punctured circulant matrices"*
(`arXiv:2511.22183v1`), under standard Lean axioms:

1. **Unpunctured CSM Vandermonde parity-check matrices and binomial coprimality**:
   the $r \times m$ CSM Vandermonde block matrix
   $V(s_{t_1} P_N^{t_1}, \dots, s_{t_m} P_N^{t_m}; r) = (s_{t_j}^i P_N^{i t_j})$
   (`csmVandermondeBlock`), coprimality of $a X^u - b X^v$ with $X^N - 1$ whenever $a^N \neq b^N$
   (`isCoprime_C_mul_X_pow_sub_of_pow_ne`), the MDS array code theorem and minimum array distance
   $d_A(\mathcal{C}) = r + 1$ for arbitrary $N \ge 1$ (`taurefine_isMDSArrayCode`,
   `taurefine_minArrayDist_eq`), and the automatic MDS corollary over a finite field $F$ whenever
   $\gcd(N, |F| - 1) = 1$ (`taurefine_isMDSArrayCode_of_coprime_card_sub_one`).
2. **$4$-cycle-freeness for prime $N$ and for $r \le 2$, plus composite-$N$ counterexample**:
   $4$-cycle-freeness and extended girth $\ge 6$ when $N$ is prime
   (`taurefine_isFourCycleFree_of_prime`, `taurefine_six_le_egirth_of_prime`), the combined
   prime-$N$ block MDS and $4$-cycle-free theorem
   (`taurefine_isMDSArrayCode_and_isFourCycleFree_of_prime`), unconditional $4$-cycle-freeness for
   $r \le 2$ (`taurefine_isFourCycleFree_of_r_le_two`), a concrete intended-domain witness on
   $F = \mathbb{F}_5$, $N = 3$, $r = 2$, $m = 3$ (`taurefine_zmod5_N3_witness`), and a concrete
   composite-$N$ counterexample on $F = \mathbb{F}_{11}$, $N = 9$, $r = 4$, $m = 5$
   (`exists_composite_taurefine_not_isFourCycleFree`).
3. **Explicit $\mathbb{F}_{128}$ witness on $N = m = 67$, $r = 3$**:
   irreducibility of $X^7 + X + 1$ over $\mathbb{F}_2$ (`example10Poly`,
   `irreducible_example10Poly`), the explicit extension field `Example10Field` of order $128$,
   the binary-representation encoding `example10Elem` with `example10Elem 15 = 1 + α + α² + α³`,
   the $67$-element scalar tuple `example10S2Nat`, and the full verification that the resulting
   $(67, 64)$ array code over $\mathbb{F}_{128}$ is MDS with minimum array distance $4$ and free of
   $4$-cycles (`example10_f128_N67_r3_witness`).

## Main declarations

* `Papers.arxiv-2511.22183.csmVandermondeBlock`,
  `Papers.arxiv-2511.22183.isCoprime_C_mul_X_pow_sub_of_pow_ne`,
  `Papers.arxiv-2511.22183.taurefine_isMDSArrayCode`,
  `Papers.arxiv-2511.22183.taurefine_minArrayDist_eq`,
  `Papers.arxiv-2511.22183.taurefine_isMDSArrayCode_of_coprime_card_sub_one`
* `Papers.arxiv-2511.22183.taurefine_isFourCycleFree_of_prime`,
  `Papers.arxiv-2511.22183.taurefine_six_le_egirth_of_prime`,
  `Papers.arxiv-2511.22183.taurefine_isMDSArrayCode_and_isFourCycleFree_of_prime`,
  `Papers.arxiv-2511.22183.taurefine_isFourCycleFree_of_r_le_two`
* `Papers.arxiv-2511.22183.taurefine_zmod5_N3_witness`,
  `Papers.arxiv-2511.22183.exists_composite_taurefine_not_isFourCycleFree`
* `Papers.arxiv-2511.22183.example10Poly`,
  `Papers.arxiv-2511.22183.irreducible_example10Poly`,
  `Papers.arxiv-2511.22183.Example10Field`,
  `Papers.arxiv-2511.22183.example10FieldEquivFun`,
  `Papers.arxiv-2511.22183.card_example10Field`,
  `Papers.arxiv-2511.22183.example10Alpha`,
  `Papers.arxiv-2511.22183.example10Elem`,
  `Papers.arxiv-2511.22183.example10Elem_15`,
  `Papers.arxiv-2511.22183.example10S2Nat`,
  `Papers.arxiv-2511.22183.example10_f128_N67_r3_witness`

## Source correspondence

* `2025-09-01-Block-MDS-LDPC-cdoes-from-PUCM.tex`, lines 493–526:
  * Section 3.2: Eq. `\label{Van2}`, Theorem 9, line 515 prime-$N$ remark,
    and Example 10.

## Formalization Notes

* In Theorem 9 (`\label{Taurefine}`, lines 508–514), the statement takes $N \ge m > r$ for a
  general positive integer $N$ and asserts that the CSM Vandermonde parity-check matrix
  $V(s_{t_1} P_N^{t_1}, \dots, s_{t_m} P_N^{t_m}; r)$ is both an MDS array code and free of
  $4$-cycles, followed on line 515 by the remark that one may restrict $N$ to be an odd prime for
  which $q$ is a primitive root modulo $N$. While the MDS property (`taurefine_isMDSArrayCode`)
  holds for every $N \ge 1$ under the stated coprimality condition
  $\gcd(s_{t_i} X^{t_i} - s_{t_j} X^{t_j}, X^N - 1) = 1$, the $4$-cycle-free conclusion requires
  $(i_1 - i_2)(t_{j_1} - t_{j_2}) \not\equiv 0 \pmod{N}$ for all $0 \le i_1 < i_2 < r$ and
  $0 \le j_1 < j_2 < m$ by Fossorier's criterion (`isFourCycleFree_csmBlockMatrix_iff`). When $N$
  is composite and $r > 2$ shares a nontrivial divisor with $N$, distinct shift indices
  $t_{j_1} \neq t_{j_2}$ in $\{1, \dots, N - 1\}$ can satisfy
  $(i_1 - i_2)(t_{j_1} - t_{j_2}) \equiv 0 \pmod{N}$ even when all pairwise gcd conditions hold
  (see `exists_composite_taurefine_not_isFourCycleFree` on $N = 9$, $F = \mathbb{F}_{11}$,
  $r = 4$, $m = 5$, $t = (1, 4, 2, 3, 5)$). The $4$-cycle-free property holds whenever $N$ is
  prime (`taurefine_isFourCycleFree_of_prime`,
  `taurefine_isMDSArrayCode_and_isFourCycleFree_of_prime`) or $r \le 2$
  (`taurefine_isFourCycleFree_of_r_le_two`).
-/

public section

open scoped BigOperators Matrix Polynomial

namespace Papers.arxiv_2511_22183

section UnpuncturedCsmVandermondeScheme

/-- The unpunctured $r \times m$ CSM Vandermonde block matrix
$V(s_{t_1} P_N^{t_1}, \dots, s_{t_m} P_N^{t_m}; r) = (s_{t_j}^i P_N^{i t_j})$ for
$i \in \mathrm{Fin}\ r$ and $j \in \mathrm{Fin}\ m$. -/
def csmVandermondeBlock (N r : ℕ) [NeZero N] {m : ℕ} {R : Type*} [Semiring R]
    (s : Fin m → R) (t : Fin m → ℕ) : Fin r → Fin m → Matrix (Fin N) (Fin N) R :=
  csmBlockMatrix N R (fun i j ↦ (s j) ^ (i : ℕ)) (fun i j ↦ (i : ℕ) * t j)

/-- Defining equation for `csmVandermondeBlock`. -/
theorem csmVandermondeBlock_def (N r : ℕ) [NeZero N] {m : ℕ} {R : Type*} [Semiring R]
    (s : Fin m → R) (t : Fin m → ℕ) :
    csmVandermondeBlock N r s t =
      csmBlockMatrix N R (fun i j ↦ (s j) ^ (i : ℕ)) (fun i j ↦ (i : ℕ) * t j) := by rfl

/-- Evaluation of `csmVandermondeBlock` at block indices `(i, j)`. -/
@[simp, grind =]
theorem csmVandermondeBlock_apply (N r : ℕ) [NeZero N] {m : ℕ} {R : Type*} [Semiring R]
    (s : Fin m → R) (t : Fin m → ℕ) (i : Fin r) (j : Fin m) :
    csmVandermondeBlock N r s t i j =
      (s j) ^ (i : ℕ) • (circulantShiftMatrix N R) ^ ((i : ℕ) * t j) := by
  rw [csmVandermondeBlock_def, csmBlockMatrix_apply]

private lemma aeval_circulantShiftMatrix_C_mul_X_pow {N : ℕ} [NeZero N] {R : Type*} [CommRing R]
    (c : R) (k : ℕ) :
    Polynomial.aeval (circulantShiftMatrix N R) (Polynomial.C c * Polynomial.X ^ k) =
      c • (circulantShiftMatrix N R) ^ k := by
  rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X, Algebra.smul_def]

private lemma aeval_circulantShiftMatrix_C_mul_X_pow_of_lt {N : ℕ} [NeZero N] {R : Type*}
    [CommRing R] (c : R) {k : ℕ} (hk : k < N) :
    Polynomial.aeval (circulantShiftMatrix N R) (Polynomial.C c * Polynomial.X ^ k) =
      Matrix.rowCirculant (Pi.single (⟨k, hk⟩ : Fin N) c) := by
  rw [aeval_circulantShiftMatrix_C_mul_X_pow, circulantShiftMatrix_pow, ← Matrix.rowCirculant_smul]
  congr 1; ext j
  have hk_eq : Fin.ofNat N k = ⟨k, hk⟩ := Fin.ext (Nat.mod_eq_of_lt hk)
  rw [hk_eq, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp

private lemma circulantPoly_single {R : Type*} [Semiring R] {N : ℕ} (j : Fin N) (c : R) :
    Matrix.circulantPoly (Pi.single j c) = Polynomial.C c * Polynomial.X ^ (j : ℕ) := by
  rw [Matrix.circulantPoly_def, Finset.sum_eq_single j]
  · simp
  · intro k _ hkj; rw [Pi.single_eq_of_ne hkj, map_zero, zero_mul]
  · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))

/-- **Distinct $N$-th powers imply coprimality of binomials with $X^N - 1$**: over any field $F$,
if $a^N \neq b^N$, then $a X^u - b X^v$ is coprime to $X^N - 1$ for any exponents
$u, v \in \mathbb{N}$. -/
theorem isCoprime_C_mul_X_pow_sub_of_pow_ne {F : Type*} [Field F] {N : ℕ}
    {a b : F} (hab : a ^ N ≠ b ^ N) (u v : ℕ) :
    IsCoprime (Polynomial.C a * Polynomial.X ^ u - Polynomial.C b * Polynomial.X ^ v)
      (Polynomial.X ^ N - 1) := by
  set P : F[X] := Polynomial.C a * Polynomial.X ^ u - Polynomial.C b * Polynomial.X ^ v
  set Q : F[X] := Polynomial.X ^ N - 1
  obtain ⟨A, hA⟩ : P ∣ (Polynomial.C a * Polynomial.X ^ u) ^ N -
      (Polynomial.C b * Polynomial.X ^ v) ^ N := sub_dvd_pow_sub_pow _ _ N
  obtain ⟨Bu, hBu⟩ : Q ∣ (Polynomial.X ^ N) ^ u - 1 :=
    sub_one_dvd_pow_sub_one (Polynomial.X ^ N : F[X]) u
  obtain ⟨Bv, hBv⟩ : Q ∣ (Polynomial.X ^ N) ^ v - 1 :=
    sub_one_dvd_pow_sub_one (Polynomial.X ^ N : F[X]) v
  have hpow_a : (Polynomial.C a * Polynomial.X ^ u) ^ N =
      Polynomial.C (a ^ N) * (Polynomial.X ^ N) ^ u := by
    rw [mul_pow, ← map_pow, ← pow_mul, mul_comm u N, pow_mul]
  have hpow_b : (Polynomial.C b * Polynomial.X ^ v) ^ N =
      Polynomial.C (b ^ N) * (Polynomial.X ^ N) ^ v := by
    rw [mul_pow, ← map_pow, ← pow_mul, mul_comm v N, pow_mul]
  have hcomb : Polynomial.C (a ^ N - b ^ N) =
      P * A - Q * (Polynomial.C (a ^ N) * Bu - Polynomial.C (b ^ N) * Bv) := by
    calc Polynomial.C (a ^ N - b ^ N)
        = (Polynomial.C (a ^ N) * (Polynomial.X ^ N) ^ u -
            Polynomial.C (b ^ N) * (Polynomial.X ^ N) ^ v) -
          Polynomial.C (a ^ N) * ((Polynomial.X ^ N) ^ u - 1) +
          Polynomial.C (b ^ N) * ((Polynomial.X ^ N) ^ v - 1) := by rw [map_sub]; ring
      _ = P * A - Q * (Polynomial.C (a ^ N) * Bu - Polynomial.C (b ^ N) * Bv) := by
          rw [← hpow_a, ← hpow_b, hA, hBu, hBv]; ring
  set c : F := (a ^ N - b ^ N)⁻¹
  have hc : c * (a ^ N - b ^ N) = 1 := inv_mul_cancel₀ (sub_ne_zero.mpr hab)
  refine ⟨Polynomial.C c * A,
    -(Polynomial.C c * (Polynomial.C (a ^ N) * Bu - Polynomial.C (b ^ N) * Bv)), ?_⟩
  calc Polynomial.C c * A * P +
        -(Polynomial.C c * (Polynomial.C (a ^ N) * Bu - Polynomial.C (b ^ N) * Bv)) * Q
      = Polynomial.C c *
          (P * A - Q * (Polynomial.C (a ^ N) * Bu - Polynomial.C (b ^ N) * Bv)) := by ring
    _ = Polynomial.C c * Polynomial.C (a ^ N - b ^ N) := by rw [← hcomb]
    _ = 1 := by rw [← map_mul, hc, map_one]

/-- **Unpunctured CSM Vandermonde MDS array code theorem**: over any field $F$ with $r < m$ and
$N \ge 1$, if $t : \mathrm{Fin}\ m \to \mathbb{N}$ satisfies $t_j < N$ for all $j$ and
$\gcd(s_i X^{t_i} - s_j X^{t_j}, X^N - 1) = 1$ for all $0 \le i < j < m$, then
`blockArrayCode (csmVandermondeBlock N r s t)` is an $(m, m - r)$ MDS array code with
sub-packetization level $N$. -/
theorem taurefine_isMDSArrayCode {F : Type*} [Field F] {N r m : ℕ} [NeZero N]
    (hr : r < m) (s : Fin m → F) (t : Fin m → ℕ) (ht : ∀ j : Fin m, t j < N)
    (hcop : ∀ i j : Fin m, i < j →
      IsCoprime (Polynomial.C (s i) * Polynomial.X ^ (t i) -
        Polynomial.C (s j) * Polynomial.X ^ (t j)) (Polynomial.X ^ N - 1)) :
    TauCeti.IsMDSArrayCode (blockArrayCode (csmVandermondeBlock N r s t)) (m - r) := by
  rw [isMDSArrayCode_blockArrayCode_iff_isUnit_blockSubmatrix_strictMono _ hr.le]
  intro idx hidx
  rw [Matrix.isUnit_iff_isUnit_det]
  let p : Fin r → F[X] := fun u ↦ Polynomial.C (s (idx u)) * Polynomial.X ^ (t (idx u))
  have hsub : blockSubmatrix (csmVandermondeBlock N r s t) idx =
      Matrix.comp (Fin r) (Fin r) (Fin N) (Fin N) F
        ((rectVandermonde p r).map (Polynomial.aeval (circulantShiftMatrix N F))) := by
    ext ⟨i, a⟩ ⟨u, b⟩
    simp only [blockSubmatrix_apply, csmVandermondeBlock_apply, Matrix.comp_apply,
      Matrix.map_apply, rectVandermonde_apply, p]
    rw [map_pow, aeval_circulantShiftMatrix_C_mul_X_pow, smul_pow, ← pow_mul, mul_comm (t (idx u))]
  rw [hsub, Matrix.det_comp_map_aeval, ← Matrix.isUnit_iff_isUnit_det, det_rectVandermonde_self]
  refine Finset.prod_induction _
    (fun q : F[X] ↦ IsUnit (Polynomial.aeval (circulantShiftMatrix N F) q))
    (fun a b ha hb ↦ by rw [map_mul]; exact ha.mul hb)
    (by rw [map_one]; exact isUnit_one) fun u _ ↦ ?_
  refine Finset.prod_induction _
    (fun q : F[X] ↦ IsUnit (Polynomial.aeval (circulantShiftMatrix N F) q))
    (fun a b ha hb ↦ by rw [map_mul]; exact ha.mul hb)
    (by rw [map_one]; exact isUnit_one) fun v hv ↦ ?_
  have huv : u < v := Finset.mem_Ioi.mp hv
  rw [map_sub, aeval_circulantShiftMatrix_C_mul_X_pow_of_lt (s (idx v)) (ht (idx v)),
    aeval_circulantShiftMatrix_C_mul_X_pow_of_lt (s (idx u)) (ht (idx u)),
    ← Matrix.rowCirculant_sub, Matrix.isUnit_rowCirculant_iff_isCoprime,
    Matrix.circulantPoly_sub, circulantPoly_single, circulantPoly_single]
  have hneg : Polynomial.C (s (idx v)) * Polynomial.X ^ t (idx v) -
        Polynomial.C (s (idx u)) * Polynomial.X ^ t (idx u) =
      -(Polynomial.C (s (idx u)) * Polynomial.X ^ t (idx u) -
        Polynomial.C (s (idx v)) * Polynomial.X ^ t (idx v)) := by ring
  rw [hneg]
  exact (hcop (idx u) (idx v) (hidx huv)).neg_left

/-- **Minimum array distance of the unpunctured CSM Vandermonde MDS array code**: under the
hypotheses of `taurefine_isMDSArrayCode`, the array code
`blockArrayCode (csmVandermondeBlock N r s t)` has minimum array distance
$d_A(\mathcal{C}) = r + 1$. -/
theorem taurefine_minArrayDist_eq {F : Type*} [Field F] [DecidableEq F] {N r m : ℕ} [NeZero N]
    (hr : r < m) (s : Fin m → F) (t : Fin m → ℕ) (ht : ∀ j : Fin m, t j < N)
    (hcop : ∀ i j : Fin m, i < j →
      IsCoprime (Polynomial.C (s i) * Polynomial.X ^ (t i) -
        Polynomial.C (s j) * Polynomial.X ^ (t j)) (Polynomial.X ^ N - 1)) :
    minArrayDist
      (blockArrayCode (csmVandermondeBlock N r s t) : Set (Fin m → Fin N → F)) = r + 1 := by
  have hmds := taurefine_isMDSArrayCode hr s t ht hcop
  rw [minArrayDist_def, hmds.hammingMinDist_eq (by omega), Fintype.card_fin]
  omega

/-- **Automatic MDS property of the unpunctured CSM Vandermonde construction when
$\gcd(N, |F| - 1) = 1$**: over a finite field $F$ with $\gcd(N, |F| - 1) = 1$, $x \mapsto x^N$ is
bijective on $F^\times$, so any pairwise distinct nonzero scalars $s_0, \dots, s_{m-1} \in F^\times$
and shift exponents $t_0, \dots, t_{m-1} < N$ ($r < m$) yield an $(m, m - r)$ MDS array code
`blockArrayCode (csmVandermondeBlock N r s t)`. -/
theorem taurefine_isMDSArrayCode_of_coprime_card_sub_one
    {F : Type*} [Field F] [Fintype F] {N r m : ℕ} [NeZero N]
    (hr : r < m) (hcop_ord : Nat.Coprime N (Fintype.card F - 1))
    {s : Fin m → F} (hs : ∀ j : Fin m, s j ≠ 0) (hs_inj : Function.Injective s)
    (t : Fin m → ℕ) (ht : ∀ j : Fin m, t j < N) :
    TauCeti.IsMDSArrayCode (blockArrayCode (csmVandermondeBlock N r s t)) (m - r) := by
  refine taurefine_isMDSArrayCode hr s t ht fun i j hij ↦
    isCoprime_C_mul_X_pow_sub_of_pow_ne (fun hpow ↦ ?_) (t i) (t j)
  let z : F := s i * (s j)⁻¹
  have hz_ne : z ≠ 0 := mul_ne_zero (hs i) (inv_ne_zero (hs j))
  have hz_N : z ^ N = 1 := by
    rw [mul_pow, inv_pow, hpow, mul_inv_cancel₀ (pow_ne_zero N (hs j))]
  have hz_card : z ^ (Fintype.card F - 1) = 1 :=
    FiniteField.pow_card_sub_one_eq_one z hz_ne
  have hdvd : orderOf z ∣ 1 := by
    rw [← hcop_ord.gcd_eq_one]
    exact Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hz_N) (orderOf_dvd_of_pow_eq_one hz_card)
  have hz1 : z = 1 := by simpa using orderOf_dvd_iff_pow_eq_one.mp hdvd
  exact hs_inj.ne (ne_of_lt hij) (mul_inv_eq_one₀ (hs j) |>.mp hz1)

private lemma zmod_natCast_ne_of_lt {N : ℕ} {a b : ℕ} (ha : a < N) (hb : b < N) (hab : a ≠ b) :
    (a : ZMod N) ≠ (b : ZMod N) := by
  have : NeZero N := ⟨by omega⟩
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hval
  exact hab hval

/-- **$4$-cycle-freeness of the unpunctured CSM Vandermonde parity-check matrix when $N$ is prime**:
when $N$ is prime, $r \le N$, $t : \mathrm{Fin}\ m \to \mathbb{N}$ is injective with $t_j < N$ for
all $j$, and every scaling coefficient $s_j$ is nonzero in an integral domain $F$, the block
parity-check matrix `blockParityCheckMatrix (csmVandermondeBlock N r s t)` is free of $4$-cycles. -/
theorem taurefine_isFourCycleFree_of_prime {F : Type*} [CommRing F] [IsDomain F]
    {N r m : ℕ} [NeZero N] (hN : N.Prime) (hr : r ≤ N)
    {s : Fin m → F} (hs : ∀ j : Fin m, s j ≠ 0)
    {t : Fin m → ℕ} (ht_lt : ∀ j : Fin m, t j < N) (ht_inj : Function.Injective t) :
    IsFourCycleFree (blockParityCheckMatrix (csmVandermondeBlock N r s t)) := by
  have : Fact N.Prime := ⟨hN⟩
  rw [csmVandermondeBlock_def,
    isFourCycleFree_csmBlockMatrix_iff (fun i j ↦ pow_ne_zero (i : ℕ) (hs j))]
  intro i₁ i₂ j₁ j₂ hi hj heq
  have hmul : (((i₁ : ℕ) : ZMod N) - ((i₂ : ℕ) : ZMod N)) *
      ((t j₁ : ZMod N) - (t j₂ : ZMod N)) = 0 := by push_cast at heq; linear_combination heq
  have hi_ne : ((i₁ : ℕ) : ZMod N) - ((i₂ : ℕ) : ZMod N) ≠ 0 :=
    sub_ne_zero.mpr (zmod_natCast_ne_of_lt (i₁.is_lt.trans_le hr) (i₂.is_lt.trans_le hr)
      (Fin.val_ne_iff.mpr hi))
  have hj_ne : (t j₁ : ZMod N) - (t j₂ : ZMod N) ≠ 0 :=
    sub_ne_zero.mpr (zmod_natCast_ne_of_lt (ht_lt j₁) (ht_lt j₂) (ht_inj.ne hj))
  exact mul_ne_zero hi_ne hj_ne hmul

/-- **Tanner-graph girth bound for the unpunctured CSM Vandermonde parity-check matrix when $N$ is
prime**: under the hypotheses of `taurefine_isFourCycleFree_of_prime`, the Tanner graph of
`blockParityCheckMatrix (csmVandermondeBlock N r s t)` has extended girth at least $6$. -/
theorem taurefine_six_le_egirth_of_prime {F : Type*} [CommRing F] [IsDomain F]
    {N r m : ℕ} [NeZero N] (hN : N.Prime) (hr : r ≤ N)
    {s : Fin m → F} (hs : ∀ j : Fin m, s j ≠ 0)
    {t : Fin m → ℕ} (ht_lt : ∀ j : Fin m, t j < N) (ht_inj : Function.Injective t) :
    (6 : ℕ∞) ≤
      (tannerGraph (blockParityCheckMatrix (csmVandermondeBlock N r s t))).egirth := by
  rw [six_le_egirth_tannerGraph_iff_isFourCycleFree]
  exact taurefine_isFourCycleFree_of_prime hN hr hs ht_lt ht_inj

/-- **Combined prime-$N$ block MDS and $4$-cycle-free theorem for the unpunctured CSM Vandermonde
construction**: when $N$ is prime with $r < m \le N$, $t : \mathrm{Fin}\ m \to \mathbb{N}$ is
injective with $t_j < N$, $s_j \in F^\times$ for all $j$, and
$\gcd(s_i X^{t_i} - s_j X^{t_j}, X^N - 1) = 1$ for all $0 \le i < j < m$,
`blockArrayCode (csmVandermondeBlock N r s t)` is an $(m, m - r)$ MDS array code of minimum array
distance $r + 1$ whose parity-check matrix is free of $4$-cycles. -/
theorem taurefine_isMDSArrayCode_and_isFourCycleFree_of_prime
    {F : Type*} [Field F] [DecidableEq F] {N r m : ℕ} [NeZero N]
    (hN : N.Prime) (hr : r < m) (hm : m ≤ N)
    {s : Fin m → F} (hs : ∀ j : Fin m, s j ≠ 0)
    {t : Fin m → ℕ} (ht_lt : ∀ j : Fin m, t j < N) (ht_inj : Function.Injective t)
    (hcop : ∀ i j : Fin m, i < j →
      IsCoprime (Polynomial.C (s i) * Polynomial.X ^ (t i) -
        Polynomial.C (s j) * Polynomial.X ^ (t j)) (Polynomial.X ^ N - 1)) :
    TauCeti.IsMDSArrayCode (blockArrayCode (csmVandermondeBlock N r s t)) (m - r) ∧
      minArrayDist
        (blockArrayCode (csmVandermondeBlock N r s t) : Set (Fin m → Fin N → F)) = r + 1 ∧
      IsFourCycleFree (blockParityCheckMatrix (csmVandermondeBlock N r s t)) :=
  ⟨taurefine_isMDSArrayCode hr s t ht_lt hcop,
   taurefine_minArrayDist_eq hr s t ht_lt hcop,
   taurefine_isFourCycleFree_of_prime hN (hr.le.trans hm) hs ht_lt ht_inj⟩

/-- **$4$-cycle-freeness of the unpunctured CSM Vandermonde parity-check matrix for $r \le 2$ and
arbitrary $N \ge 1$**: when $r \le 2$, $t : \mathrm{Fin}\ m \to \mathbb{N}$ is injective with
$t_j < N$ for all $j$, and every scaling coefficient $s_j$ is nonzero in an integral domain $F$,
`blockParityCheckMatrix (csmVandermondeBlock N r s t)` is free of $4$-cycles for every $N \ge 1$
(whether prime or composite). -/
theorem taurefine_isFourCycleFree_of_r_le_two {F : Type*} [CommRing F] [IsDomain F]
    {N r m : ℕ} [NeZero N] (hr : r ≤ 2)
    {s : Fin m → F} (hs : ∀ j : Fin m, s j ≠ 0)
    {t : Fin m → ℕ} (ht_lt : ∀ j : Fin m, t j < N) (ht_inj : Function.Injective t) :
    IsFourCycleFree (blockParityCheckMatrix (csmVandermondeBlock N r s t)) := by
  rw [csmVandermondeBlock_def,
    isFourCycleFree_csmBlockMatrix_iff (fun i j ↦ pow_ne_zero (i : ℕ) (hs j))]
  intro i₁ i₂ j₁ j₂ hi hj heq
  have hi1_lt : (i₁ : ℕ) < 2 := i₁.is_lt.trans_le hr
  have hi2_lt : (i₂ : ℕ) < 2 := i₂.is_lt.trans_le hr
  have hi_ne : (i₁ : ℕ) ≠ (i₂ : ℕ) := Fin.val_ne_iff.mpr hi
  have hj_ne : (t j₁ : ZMod N) ≠ (t j₂ : ZMod N) :=
    zmod_natCast_ne_of_lt (ht_lt j₁) (ht_lt j₂) (ht_inj.ne hj)
  interval_cases h1 : (i₁ : ℕ) <;> interval_cases h2 : (i₂ : ℕ)
  · exact hi_ne rfl
  · simp only [zero_mul, one_mul, Nat.cast_zero, zero_sub, neg_inj] at heq; exact hj_ne heq
  · simp only [one_mul, zero_mul, Nat.cast_zero, sub_zero] at heq; exact hj_ne heq
  · exact hi_ne rfl

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance instFactPrimeEleven : Fact (Nat.Prime 11) := ⟨by decide⟩

/-- Concrete intended-domain non-vacuity witness for the unpunctured CSM Vandermonde construction
on $F = \mathbb{F}_5$, $N = 3$ (an odd prime with $\gcd(3, 5) = 1$ and $\gcd(3, 4) = 1$), $r = 2$,
$m = 3$, $s = (1, 2, 3)$, and $t = (0, 1, 2)$:
`csmVandermondeBlock 3 2 ![1, 2, 3] ![0, 1, 2]` checks a $(3, 1)$ MDS array code of
sub-packetization level $3$ and minimum array distance $3$ whose parity-check matrix is free of
$4$-cycles. -/
theorem taurefine_zmod5_N3_witness :
    TauCeti.IsMDSArrayCode
      (blockArrayCode (csmVandermondeBlock 3 2 (![1, 2, 3] : Fin 3 → ZMod 5) ![0, 1, 2])) 1 ∧
    minArrayDist
      (blockArrayCode (csmVandermondeBlock 3 2 (![1, 2, 3] : Fin 3 → ZMod 5) ![0, 1, 2]) :
        Set (Fin 3 → Fin 3 → ZMod 5)) = 3 ∧
    IsFourCycleFree
      (blockParityCheckMatrix
        (csmVandermondeBlock 3 2 (![1, 2, 3] : Fin 3 → ZMod 5) ![0, 1, 2])) := by
  have hr : 2 < 3 := by decide
  have ht : ∀ j : Fin 3, (![0, 1, 2] : Fin 3 → ℕ) j < 3 := by decide
  have hpow : ∀ i j : Fin 3, i < j →
      ((![1, 2, 3] : Fin 3 → ZMod 5) i) ^ 3 ≠ ((![1, 2, 3] : Fin 3 → ZMod 5) j) ^ 3 := by decide
  have hcop : ∀ i j : Fin 3, i < j →
      IsCoprime (Polynomial.C ((![1, 2, 3] : Fin 3 → ZMod 5) i) *
          Polynomial.X ^ ((![0, 1, 2] : Fin 3 → ℕ) i) -
        Polynomial.C ((![1, 2, 3] : Fin 3 → ZMod 5) j) *
          Polynomial.X ^ ((![0, 1, 2] : Fin 3 → ℕ) j)) (Polynomial.X ^ 3 - 1) :=
    fun i j hij ↦ isCoprime_C_mul_X_pow_sub_of_pow_ne (hpow i j hij) _ _
  exact taurefine_isMDSArrayCode_and_isFourCycleFree_of_prime
    (by decide) hr le_rfl (by decide) ht (by decide) hcop

/-- Concrete composite-$N$ counterexample on $N = 9$, $F = \mathbb{F}_{11}$ ($\gcd(9, 11) = 1$,
$q - 1 = 10 \ge m = 5$), $r = 4$, $m = 5$, $s = (1, 2, 3, 4, 5)$, and $t = (1, 4, 2, 3, 5)$ (with
$1 \le t_j < 9$ for all $j$, simultaneously valid under both $0$-indexed and $1$-indexed
conventions): all hypotheses of the unpunctured CSM Vandermonde construction hold (and the
resulting code is a $(5, 1)$ MDS array code of sub-packetization level $9$), yet the parity-check
matrix is not free of $4$-cycles because $(0 - 3) \cdot (1 - 4) = 9 \equiv 0 \pmod{9}$. -/
theorem exists_composite_taurefine_not_isFourCycleFree :
    ∃ (s : Fin 5 → ZMod 11) (t : Fin 5 → ℕ),
      Nat.Coprime 9 (Fintype.card (ZMod 11)) ∧
      (∀ j : Fin 5, 1 ≤ t j ∧ t j < 9) ∧ Function.Injective t ∧
      (∀ j : Fin 5, s j ≠ 0) ∧ Function.Injective s ∧
      (∀ i j : Fin 5, i < j →
        IsCoprime (Polynomial.C (s i) * Polynomial.X ^ (t i) -
          Polynomial.C (s j) * Polynomial.X ^ (t j)) (Polynomial.X ^ 9 - 1)) ∧
      TauCeti.IsMDSArrayCode (blockArrayCode (csmVandermondeBlock 9 4 s t)) (5 - 4) ∧
      ¬ IsFourCycleFree (blockParityCheckMatrix (csmVandermondeBlock 9 4 s t)) := by
  let s : Fin 5 → ZMod 11 := ![1, 2, 3, 4, 5]
  let t : Fin 5 → ℕ := ![1, 4, 2, 3, 5]
  have ht_bounds : ∀ j : Fin 5, 1 ≤ t j ∧ t j < 9 := by dsimp [t]; decide
  have ht_lt : ∀ j : Fin 5, t j < 9 := fun j ↦ (ht_bounds j).2
  have hpow : ∀ i j : Fin 5, i < j → (s i) ^ 9 ≠ (s j) ^ 9 := by dsimp [s]; decide
  have hcop : ∀ i j : Fin 5, i < j →
      IsCoprime (Polynomial.C (s i) * Polynomial.X ^ (t i) -
        Polynomial.C (s j) * Polynomial.X ^ (t j)) (Polynomial.X ^ 9 - 1) :=
    fun i j hij ↦ isCoprime_C_mul_X_pow_sub_of_pow_ne (hpow i j hij) _ _
  have hs_ne : ∀ j : Fin 5, s j ≠ 0 := by dsimp [s]; decide
  have hs_inj : Function.Injective s := by dsimp [s]; decide
  refine ⟨s, t, by decide, ht_bounds, by dsimp [t]; decide, hs_ne, hs_inj, hcop,
    taurefine_isMDSArrayCode_of_coprime_card_sub_one (by decide : 4 < 5) (by decide) hs_ne hs_inj
      t ht_lt, ?_⟩
  rw [csmVandermondeBlock_def,
    isFourCycleFree_csmBlockMatrix_iff (fun i j ↦ pow_ne_zero (i : ℕ) (hs_ne j))]
  intro h4
  exact h4 0 3 0 1 (by decide) (by decide) (by dsimp [t]; decide)

local instance instFactPrimeTwoU : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- The primitive polynomial $X^7 + X + 1 \in \mathbb{F}_2[X]$ defining $\mathbb{F}_{128}$. -/
noncomputable def example10Poly : (ZMod 2)[X] := Polynomial.X ^ 7 + Polynomial.X + 1

private lemma example10Poly_monic : example10Poly.Monic := by
  dsimp [example10Poly]
  have hdeg : (Polynomial.X + (1 : (ZMod 2)[X])).degree <
      (Polynomial.X ^ 7 : (ZMod 2)[X]).degree := by
    calc (Polynomial.X + (1 : (ZMod 2)[X])).degree
        ≤ max (Polynomial.X : (ZMod 2)[X]).degree (1 : (ZMod 2)[X]).degree :=
          Polynomial.degree_add_le _ _
      _ ≤ 1 := by simp [Polynomial.degree_X, Polynomial.degree_one]
      _ < (7 : WithBot ℕ) := by decide
      _ = (Polynomial.X ^ 7 : (ZMod 2)[X]).degree := by simp
  rw [add_assoc]
  exact (Polynomial.monic_X_pow 7).add_of_left hdeg

private lemma example10Poly_natDegree : example10Poly.natDegree = 7 := by
  dsimp [example10Poly]
  have hdeg : (Polynomial.X + (1 : (ZMod 2)[X])).natDegree <
      (Polynomial.X ^ 7 : (ZMod 2)[X]).natDegree := by
    have h1 : (Polynomial.X + (1 : (ZMod 2)[X])).natDegree ≤
        max (Polynomial.X : (ZMod 2)[X]).natDegree (1 : (ZMod 2)[X]).natDegree :=
      Polynomial.natDegree_add_le _ _
    simp only [Polynomial.natDegree_X, Polynomial.natDegree_one, Polynomial.natDegree_X_pow] at *
    omega
  rw [add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt hdeg, Polynomial.natDegree_X_pow]

/-- Irreducibility of $X^7 + X + 1$ over $\mathbb{F}_2$. -/
theorem irreducible_example10Poly : Irreducible example10Poly := by
  have hmon := example10Poly_monic
  have hdeg7 := example10Poly_natDegree
  have hne1 : example10Poly ≠ 1 := by
    intro h1
    have h := congrArg Polynomial.natDegree h1
    rw [hdeg7, Polynomial.natDegree_one] at h
    omega
  rw [hmon.irreducible_iff_lt_natDegree_lt hne1]
  intro q hq_mon hq_deg hdvd
  rw [hdeg7] at hq_deg
  have hq_pos : 0 < q.natDegree := (Finset.mem_Ioc.mp hq_deg).1
  have hq_le3 : q.natDegree ≤ 3 := (Finset.mem_Ioc.mp hq_deg).2
  have hno_root : ∀ r : ZMod 2, q.eval r ≠ 0 := by
    intro r hr
    have hroot : example10Poly.eval r = 0 := by
      obtain ⟨k, hk⟩ := hdvd
      rw [hk, Polynomial.eval_mul, hr, zero_mul]
    have hev : (Polynomial.X ^ 7 + Polynomial.X + 1 : (ZMod 2)[X]).eval r = r ^ 7 + r + 1 := by
      simp [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    change (Polynomial.X ^ 7 + Polynomial.X + 1 : (ZMod 2)[X]).eval r = 0 at hroot
    rw [hev] at hroot
    have hall : ∀ x : ZMod 2, x ^ 7 + x + 1 ≠ 0 := by decide
    exact hall r hroot
  have hnot_dvd : ∀ q0 : (ZMod 2)[X], q0.Monic → ¬ q0 ∣ example10Poly → q ≠ q0 := by
    intro q0 _ hnd hqeq
    exact hnd (hqeq ▸ hdvd)
  have hq_coeff0 : q.coeff 0 = 1 := by
    have h0 := hno_root 0
    rw [Polynomial.coeff_zero_eq_eval_zero]
    have hq0_cases : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    exact hq0_cases (q.eval 0) h0
  have hmod_ne0 : ∀ q0 : (ZMod 2)[X], q0.Monic →
      example10Poly %ₘ q0 ≠ 0 → ¬ q0 ∣ example10Poly := by
    intro q0 hq0_mon hrem hdvd0
    exact hrem ((Polynomial.modByMonic_eq_zero_iff_dvd hq0_mon).mpr hdvd0)
  have hq_sum : q = ∑ i ∈ Finset.range (q.natDegree + 1),
      Polynomial.C (q.coeff i) * Polynomial.X ^ i := by
    have h := q.as_sum_range' (q.natDegree + 1) (Nat.lt_succ_self _)
    simpa only [Polynomial.C_mul_X_pow_eq_monomial] using h
  have hz2_cases : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    calc (2 : (ZMod 2)[X]) = ((2 : ℕ) : (ZMod 2)[X]) := by norm_cast
      _ = Polynomial.C ((2 : ℕ) : ZMod 2) := (Polynomial.C_eq_natCast 2).symm
      _ = Polynomial.C 0 := by rw [show ((2 : ℕ) : ZMod 2) = 0 by decide]
      _ = 0 := map_zero _
  interval_cases hqd : q.natDegree
  · have hc1 : q.coeff 1 = 1 := by
      have hl : q.leadingCoeff = 1 := hq_mon.leadingCoeff
      rwa [Polynomial.leadingCoeff, hqd] at hl
    have hq_eq : q = Polynomial.X + 1 := by
      rw [hq_sum, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, mul_one, pow_one, hq_coeff0, hc1, map_one]
      ring
    have hev1 := hno_root 1
    rw [hq_eq, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one] at hev1
    exact hev1 (by decide)
  · have hc2 : q.coeff 2 = 1 := by
      have hl : q.leadingCoeff = 1 := hq_mon.leadingCoeff
      rwa [Polynomial.leadingCoeff, hqd] at hl
    have hc1 : q.coeff 1 = 1 := by
      have hev1 := hno_root 1
      rw [hq_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at hev1
      simp only [pow_zero, mul_one, pow_one, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, hq_coeff0, hc2] at hev1
      rcases hz2_cases (q.coeff 1) with hc1_0 | hc1_1
      · rw [hc1_0] at hev1; exact absurd (by decide : (1 : ZMod 2) + 0 * 1 + 1 = 0) hev1
      · exact hc1_1
    have hq_eq : q = Polynomial.X ^ 2 + Polynomial.X + 1 := by
      rw [hq_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp only [pow_zero, mul_one, pow_one, hq_coeff0, hc1, hc2, map_one, one_mul]
      ring
    let q0 : (ZMod 2)[X] := Polynomial.X ^ 2 + Polynomial.X + 1
    let g0 : (ZMod 2)[X] := Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X
    have hq0_mon : q0.Monic := by
      have hq0_eq : q0 = q := hq_eq.symm
      rw [hq0_eq]; exact hq_mon
    have hq0_deg : q0.degree = 2 := by
      rw [Polynomial.degree_eq_natDegree hq0_mon.ne_zero]
      have hq0' : q0.natDegree = 2 := by rw [show q0 = q from hq_eq.symm, hqd]
      rw [hq0']; rfl
    have hdiv : example10Poly = q0 * g0 + 1 := by
      dsimp [example10Poly, q0, g0]
      calc Polynomial.X ^ 7 + Polynomial.X + (1 : (ZMod 2)[X])
          = (Polynomial.X ^ 2 + Polynomial.X + 1) *
              (Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X) + 1 -
            2 * (Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 +
              Polynomial.X ^ 2) := by ring
        _ = q0 * g0 + 1 := by rw [h2, zero_mul, sub_zero]
    have hrem : example10Poly %ₘ q0 = 1 := by
      conv_lhs => rw [hdiv]
      rw [Polynomial.add_modByMonic, Polynomial.self_mul_modByMonic hq0_mon,
        zero_add, Polynomial.modByMonic_eq_self_iff hq0_mon, hq0_deg, Polynomial.degree_one]
      decide
    exact absurd hq_eq (hnot_dvd q0 hq0_mon (hmod_ne0 q0 hq0_mon (by rw [hrem]; exact one_ne_zero)))
  · have hc3 : q.coeff 3 = 1 := by
      have hl : q.leadingCoeff = 1 := hq_mon.leadingCoeff
      rwa [Polynomial.leadingCoeff, hqd] at hl
    have hsum1 : q.coeff 1 + q.coeff 2 = 1 := by
      have hev1 := hno_root 1
      rw [hq_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one] at hev1
      simp only [pow_zero, mul_one, pow_one, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, hq_coeff0, hc3] at hev1
      rcases hz2_cases (q.coeff 1) with c1 | c1 <;> rcases hz2_cases (q.coeff 2) with c2 | c2
      · rw [c1, c2] at hev1; exact absurd (by decide) hev1
      · rw [c1, c2]; decide
      · rw [c1, c2]; decide
      · rw [c1, c2] at hev1; exact absurd (by decide) hev1
    rcases hz2_cases (q.coeff 1) with hc1 | hc1 <;> rcases hz2_cases (q.coeff 2) with hc2 | hc2
    · rw [hc1, hc2] at hsum1; exact absurd hsum1 (by decide)
    · have hq_eq : q = Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1 := by
        rw [hq_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one]
        simp only [pow_zero, mul_one, pow_one, hq_coeff0, hc1, hc2, hc3, map_zero, zero_mul,
          map_one, one_mul]
        ring
      let q0 : (ZMod 2)[X] := Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1
      let g0 : (ZMod 2)[X] := Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1
      have hq0_mon : q0.Monic := by
        have hq0_eq : q0 = q := hq_eq.symm
        rw [hq0_eq]; exact hq_mon
      have hq0_deg : q0.degree = 3 := by
        rw [Polynomial.degree_eq_natDegree hq0_mon.ne_zero]
        have hq0' : q0.natDegree = 3 := by rw [show q0 = q from hq_eq.symm, hqd]
        rw [hq0']; rfl
      have hdiv : example10Poly = q0 * g0 + Polynomial.X := by
        dsimp [example10Poly, q0, g0]
        calc Polynomial.X ^ 7 + Polynomial.X + (1 : (ZMod 2)[X])
            = (Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) *
                (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + 1) + Polynomial.X -
              2 * (Polynomial.X ^ 6 + Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 +
                Polynomial.X ^ 2) := by ring
          _ = q0 * g0 + Polynomial.X := by rw [h2, zero_mul, sub_zero]
      have hrem : example10Poly %ₘ q0 = Polynomial.X := by
        conv_lhs => rw [hdiv]
        rw [Polynomial.add_modByMonic, Polynomial.self_mul_modByMonic hq0_mon,
          zero_add, Polynomial.modByMonic_eq_self_iff hq0_mon, hq0_deg, Polynomial.degree_X]
        decide
      exact absurd hq_eq (hnot_dvd q0 hq0_mon
        (hmod_ne0 q0 hq0_mon (by rw [hrem]; exact Polynomial.X_ne_zero)))
    · have hq_eq : q = Polynomial.X ^ 3 + Polynomial.X + 1 := by
        rw [hq_sum, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one]
        simp only [pow_zero, mul_one, pow_one, hq_coeff0, hc1, hc2, hc3, map_zero, zero_mul,
          map_one, one_mul]
        ring
      let q0 : (ZMod 2)[X] := Polynomial.X ^ 3 + Polynomial.X + 1
      let g0 : (ZMod 2)[X] := Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X + 1
      have hq0_mon : q0.Monic := by
        have hq0_eq : q0 = q := hq_eq.symm
        rw [hq0_eq]; exact hq_mon
      have hq0_deg : q0.degree = 3 := by
        rw [Polynomial.degree_eq_natDegree hq0_mon.ne_zero]
        have hq0' : q0.natDegree = 3 := by rw [show q0 = q from hq_eq.symm, hqd]
        rw [hq0']; rfl
      have hdiv : example10Poly = q0 * g0 + Polynomial.X := by
        dsimp [example10Poly, q0, g0]
        calc Polynomial.X ^ 7 + Polynomial.X + (1 : (ZMod 2)[X])
            = (Polynomial.X ^ 3 + Polynomial.X + 1) *
                (Polynomial.X ^ 4 + Polynomial.X ^ 2 + Polynomial.X + 1) + Polynomial.X -
              2 * (Polynomial.X ^ 5 + Polynomial.X ^ 4 + Polynomial.X ^ 3 +
                Polynomial.X ^ 2 + Polynomial.X) := by ring
          _ = q0 * g0 + Polynomial.X := by rw [h2, zero_mul, sub_zero]
      have hrem : example10Poly %ₘ q0 = Polynomial.X := by
        conv_lhs => rw [hdiv]
        rw [Polynomial.add_modByMonic, Polynomial.self_mul_modByMonic hq0_mon,
          zero_add, Polynomial.modByMonic_eq_self_iff hq0_mon, hq0_deg, Polynomial.degree_X]
        decide
      exact absurd hq_eq (hnot_dvd q0 hq0_mon
        (hmod_ne0 q0 hq0_mon (by rw [hrem]; exact Polynomial.X_ne_zero)))
    · rw [hc1, hc2] at hsum1; exact absurd hsum1 (by decide)

local instance instFactIrredExample10Poly : Fact (Irreducible example10Poly) :=
  ⟨irreducible_example10Poly⟩

/-- Explicit model of $\mathbb{F}_{128} = \mathbb{F}_2[X] / (X^7 + X + 1)$. -/
def Example10Field : Type := AdjoinRoot example10Poly

/-- Field structure on `Example10Field`. -/
noncomputable instance instFieldExample10Field : Field Example10Field :=
  inferInstanceAs (Field (AdjoinRoot example10Poly))

/-- Algebra structure over $\mathbb{F}_2$ on `Example10Field`. -/
noncomputable instance instAlgebraZMod2Example10Field : Algebra (ZMod 2) Example10Field :=
  inferInstanceAs (Algebra (ZMod 2) (AdjoinRoot example10Poly))

/-- Decidable equality on `Example10Field`. -/
noncomputable instance instDecidableEqExample10Field : DecidableEq Example10Field :=
  inferInstanceAs (DecidableEq (AdjoinRoot example10Poly))

private noncomputable def example10PowerBasis : PowerBasis (ZMod 2) Example10Field :=
  AdjoinRoot.powerBasis (irreducible_example10Poly.ne_zero)

private lemma example10PowerBasis_dim : example10PowerBasis.dim = 7 := by
  dsimp [example10PowerBasis, AdjoinRoot.powerBasis]
  exact example10Poly_natDegree

/-- Equivalence between `Example10Field` and `Fin 7 → ZMod 2` induced by the power basis
$1, \alpha, \dots, \alpha^6$. -/
noncomputable def example10FieldEquivFun : Example10Field ≃ (Fin 7 → ZMod 2) :=
  example10PowerBasis.basis.equivFun.toEquiv.trans
    (Equiv.piCongrLeft' (fun _ ↦ ZMod 2) (finCongr example10PowerBasis_dim))

/-- Finite-type structure on `Example10Field` via `example10FieldEquivFun`. -/
noncomputable instance instFintypeExample10Field : Fintype Example10Field :=
  Fintype.ofEquiv (Fin 7 → ZMod 2) example10FieldEquivFun.symm

/-- Cardinality of `Example10Field` is $2^7 = 128$. -/
theorem card_example10Field : Fintype.card Example10Field = 128 := by
  rw [Fintype.card_congr example10FieldEquivFun]
  simp [ZMod.card]

/-- The distinguished primitive element $\alpha \in \mathbb{F}_{128}$ satisfying
$\alpha^7 + \alpha + 1 = 0$. -/
noncomputable def example10Alpha : Example10Field := AdjoinRoot.root example10Poly

/-- Binary-representation encoding of natural numbers into `Example10Field`: maps $a \in \mathbb{N}$
to $\sum_{i=0}^{6} \mathrm{bit}_i(a)\, \alpha^i$. -/
noncomputable def example10Elem (a : ℕ) : Example10Field :=
  ∑ i : Fin 7, (if a.testBit (i : ℕ) then (1 : Example10Field) else 0) * example10Alpha ^ (i : ℕ)

/-- Explicit expansion of `example10Elem 15` matching $15 = 1 + 2 + 2^2 + 2^3$. -/
theorem example10Elem_15 :
    example10Elem 15 = 1 + example10Alpha + example10Alpha ^ 2 + example10Alpha ^ 3 := by
  dsimp [example10Elem]
  rw [Fin.sum_univ_seven]
  have hbits : (15 : ℕ).testBit 0 = true ∧ (15 : ℕ).testBit 1 = true ∧
      (15 : ℕ).testBit 2 = true ∧ (15 : ℕ).testBit 3 = true ∧
      (15 : ℕ).testBit 4 = false ∧ (15 : ℕ).testBit 5 = false ∧
      (15 : ℕ).testBit 6 = false := by decide
  simp [hbits]

private lemma example10Elem_zero : example10Elem 0 = 0 := by
  dsimp [example10Elem]; simp

private lemma example10Elem_injOn :
    Set.InjOn example10Elem {a : ℕ | a < 128} := by
  intro a ha b hb heq
  change a < 128 at ha
  change b < 128 at hb
  have hdim : example10PowerBasis.dim = 7 := example10PowerBasis_dim
  have hrepr : ∀ x : ℕ, ∀ i : Fin 7,
      example10PowerBasis.basis.equivFun (example10Elem x) (finCongr hdim.symm i) =
        if x.testBit (i : ℕ) then (1 : ZMod 2) else 0 := by
    intro x i
    have helem : example10Elem x =
        ∑ j : Fin example10PowerBasis.dim,
          (if x.testBit (j : ℕ) then (1 : ZMod 2) else 0) •
            example10PowerBasis.basis j := by
      dsimp [example10Elem]
      rw [← Equiv.sum_comp (finCongr hdim.symm)
        (fun j : Fin example10PowerBasis.dim ↦
          (if x.testBit (j : ℕ) then (1 : ZMod 2) else 0) • example10PowerBasis.basis j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hgen : example10PowerBasis.basis (finCongr hdim.symm j) =
          example10Alpha ^ (j : ℕ) := by
        calc example10PowerBasis.basis (finCongr hdim.symm j)
            = example10PowerBasis.gen ^
                ((finCongr hdim.symm j : Fin example10PowerBasis.dim) : ℕ) :=
              example10PowerBasis.basis_eq_pow _
          _ = example10Alpha ^ (j : ℕ) := by
              rw [finCongr_apply_coe]; rfl
      rw [hgen]
      by_cases hbit : x.testBit (j : ℕ) = true
      · simp [hbit]
      · simp [hbit]
    rw [helem, map_sum, Finset.sum_apply]
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, Module.Basis.equivFun_self]
    rw [Finset.sum_eq_single (finCongr hdim.symm i)]
    · simp
    · intro k _ hk; simp only [ite_eq_right_iff.mpr (fun h ↦ False.elim (hk h)), mul_zero]
    · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ _))
  refine Nat.eq_of_testBit_eq fun k ↦ ?_
  by_cases hk : k < 7
  · have hi := congrFun (congrArg (example10PowerBasis.basis.equivFun) heq)
      (finCongr hdim.symm ⟨k, hk⟩)
    rw [hrepr a ⟨k, hk⟩, hrepr b ⟨k, hk⟩] at hi
    cases hka : a.testBit k <;> cases hkb : b.testBit k
    · rfl
    · simp [hka, hkb] at hi
    · simp [hka, hkb] at hi
    · rfl
  · have hk_ge : 7 ≤ k := Nat.le_of_not_lt hk
    have ha2 : a < 2 ^ k := lt_of_lt_of_le ha (by
      calc (128 : ℕ) = 2 ^ 7 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk_ge)
    have hb2 : b < 2 ^ k := lt_of_lt_of_le hb (by
      calc (128 : ℕ) = 2 ^ 7 := by decide
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk_ge)
    rw [Nat.testBit_eq_false_of_lt ha2, Nat.testBit_eq_false_of_lt hb2]

private lemma example10Elem_ne_zero_of_pos_lt {a : ℕ} (ha0 : 0 < a) (ha : a < 128) :
    example10Elem a ≠ 0 := by
  intro h0
  have heq : example10Elem a = example10Elem 0 := h0.trans example10Elem_zero.symm
  have hne := example10Elem_injOn ha (by decide : (0 : ℕ) < 128) heq
  omega

/-- The $67$-element tuple $S_2 \subset \mathbb{F}_{128}^*$ encoded as natural numbers in
$\{1, \dots, 127\}$ for the $(67, 64)$ unpunctured CSM Vandermonde code. -/
def example10S2Nat : Fin 67 → ℕ :=
  ![86, 15, 44, 57, 55, 37, 21, 98, 10, 79, 51, 71, 16, 76, 28, 124,
    36, 13, 61, 24, 58, 39, 101, 31, 29, 9, 113, 22, 75, 60, 100, 45,
    116, 46, 26, 68, 5, 84, 53, 59, 110, 92, 97, 3, 94, 105, 33, 65,
    95, 32, 99, 126, 89, 12, 119, 62, 120, 27, 17, 109, 102, 52, 115, 11,
    127, 104, 106]

private def example10S2InvRow : Fin 8 → Fin 16 → Fin 67
  | 0 => ![0, 0, 0, 43, 0, 36, 0, 0, 0, 25, 8, 63, 53, 17, 0, 1]
  | 1 => ![12, 58, 0, 0, 0, 6, 27, 0, 19, 0, 34, 57, 14, 24, 0, 23]
  | 2 => ![49, 46, 0, 0, 16, 5, 0, 21, 0, 0, 0, 0, 2, 31, 33, 0]
  | 3 => ![0, 0, 0, 10, 61, 38, 0, 4, 0, 3, 20, 39, 29, 18, 55, 0]
  | 4 => ![0, 47, 0, 0, 35, 0, 0, 11, 0, 0, 0, 28, 13, 0, 0, 9]
  | 5 => ![0, 0, 0, 0, 37, 0, 0, 0, 0, 52, 0, 0, 41, 0, 44, 48]
  | 6 => ![0, 42, 7, 50, 30, 22, 60, 0, 65, 45, 66, 0, 0, 59, 40, 0]
  | 7 => ![0, 26, 0, 62, 32, 0, 0, 54, 56, 0, 0, 0, 15, 0, 51, 64]

private def example10S2Inv (d : ℕ) : Fin 67 :=
  example10S2InvRow (Fin.ofNat 8 (d / 16)) (Fin.ofNat 16 (d % 16))

private lemma example10S2Nat_bounds :
    ∀ j : Fin 67, 0 < example10S2Nat j ∧ example10S2Nat j < 128 := by
  decide

private lemma example10S2Nat_inj : Function.Injective example10S2Nat := by
  have hinv : ∀ j : Fin 67, example10S2Inv (example10S2Nat j) = j := by decide
  intro j₁ j₂ hj
  have := congrArg example10S2Inv hj
  rwa [hinv j₁, hinv j₂] at this

private lemma orderOf_128_mod_67 :
    orderOf (ZMod.unitOfCoprime 128 (by decide : Nat.Coprime 128 67)) = 66 := by
  have h67 : Fact (Nat.Prime 67) := ⟨by decide⟩
  rw [orderOf_eq_iff (by decide : 0 < 66)]
  refine ⟨by decide, fun m hm hpos ↦ ?_⟩
  have hcheck : ∀ k : Fin 66, 0 < (k : ℕ) →
      (ZMod.unitOfCoprime 128 (by decide : Nat.Coprime 128 67)) ^ (k : ℕ) ≠ 1 := by decide
  exact hcheck ⟨m, hm⟩ hpos

/-- Concrete verification of the unpunctured CSM Vandermonde construction over $\mathbb{F}_{128}$
with $N = m = 67$ and $r = 3$: $|\mathbb{F}_{128}| = 128$, $128$ is a primitive root modulo $67$,
and `csmVandermondeBlock 67 3 (fun j ↦ example10Elem (example10S2Nat j)) (fun j ↦ (j : ℕ))`
checks a $(67, 64)$ MDS array code of minimum array distance $4$ whose parity-check matrix is
free of $4$-cycles. -/
theorem example10_f128_N67_r3_witness :
    let s : Fin 67 → Example10Field := fun j ↦ example10Elem (example10S2Nat j)
    let t : Fin 67 → ℕ := fun j ↦ (j : ℕ)
    Fintype.card Example10Field = 128 ∧
    (∃ hcop : Nat.Coprime 128 67, orderOf (ZMod.unitOfCoprime 128 hcop) = 66) ∧
    TauCeti.IsMDSArrayCode (blockArrayCode (csmVandermondeBlock 67 3 s t)) 64 ∧
    minArrayDist
      (blockArrayCode (csmVandermondeBlock 67 3 s t) :
        Set (Fin 67 → Fin 67 → Example10Field)) = 4 ∧
    IsFourCycleFree (blockParityCheckMatrix (csmVandermondeBlock 67 3 s t)) := by
  intro s t
  have hN : Nat.Prime 67 := by decide
  have hs_ne : ∀ j : Fin 67, s j ≠ 0 := fun j ↦
    example10Elem_ne_zero_of_pos_lt (example10S2Nat_bounds j).1 (example10S2Nat_bounds j).2
  have hs_inj : Function.Injective s := fun j₁ j₂ h ↦
    example10S2Nat_inj (example10Elem_injOn
      (example10S2Nat_bounds j₁).2 (example10S2Nat_bounds j₂).2 h)
  have ht_lt : ∀ j : Fin 67, t j < 67 := fun j ↦ j.is_lt
  have ht_inj : Function.Injective t := fun j₁ j₂ h ↦ Fin.ext h
  have hcop_ord : Nat.Coprime 67 (Fintype.card Example10Field - 1) := by
    rw [card_example10Field]; decide
  have hmds : TauCeti.IsMDSArrayCode (blockArrayCode (csmVandermondeBlock 67 3 s t)) 64 := by
    simpa using taurefine_isMDSArrayCode_of_coprime_card_sub_one
      (by decide : 3 < 67) hcop_ord hs_ne hs_inj t ht_lt
  have hdist : minArrayDist
      (blockArrayCode (csmVandermondeBlock 67 3 s t) :
        Set (Fin 67 → Fin 67 → Example10Field)) = 4 := by
    rw [minArrayDist_def, hmds.hammingMinDist_eq (by decide), Fintype.card_fin]
  have h4 : IsFourCycleFree (blockParityCheckMatrix (csmVandermondeBlock 67 3 s t)) :=
    taurefine_isFourCycleFree_of_prime hN (by decide) hs_ne ht_lt ht_inj
  exact ⟨card_example10Field, ⟨by decide, orderOf_128_mod_67⟩, hmds, hdist, h4⟩

end UnpuncturedCsmVandermondeScheme

end Papers.arxiv_2511_22183

end
