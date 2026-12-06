module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheida Rabeti, Hessam Mahdavifar, "List
   Decoding and New Bicycle Code Constructions for Quantum LDPC Codes", arXiv:2511.02951 (v1),
   https://arxiv.org/abs/2511.02951v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2511_02951.StabilizerCSS
public import Papers.arxiv_2511_02951.TannerSubtree

/-!
# Frobenius Identity, Univariate Bicycle (UB) Codes, Search-Space Reduction, and Table I Codes

Formalizes Section IV (Univariate Bicycle Code: Proposition 3 Frobenius Identity, Hamming Weight
Preservation under Frobenius Powers, Univariate Bicycle Code Dimension Theorem, Algorithm 3
Univariate Bicycle Code Search, Search-Space Complexity Reduction, and Table I Concrete UB Code
Constructions) and Section V.C (Depolarizing vs $X$-Error Model Parameter Relation) of Rabeti and
Mahdavifar, *List Decoding and New Bicycle Code Constructions for Quantum LDPC Codes*
(`arXiv:2511.02951v1`).

## Main declarations

- **Proposition 3: Frobenius Identity** (Section IV, Eq. (8)):
  - `Papers.arxiv_2511_02951.frobenius_sum_pow_prime_pow`,
    `Papers.arxiv_2511_02951.frobenius_fin_sum_pow`: in any field (or commutative semiring) of
    prime characteristic $p$, $(x_1 + \cdots + x_n)^t = x_1^t + \cdots + x_n^t$ for $t = p^k$.
  - `Papers.arxiv_2511_02951.binary_poly_eq_sum_support_X_pow`,
    `Papers.arxiv_2511_02951.frobenius_binary_poly_pow`: over $\mathbb{F}_2[x]$,
    $a(x)^{2^\ell} = \sum_{i \in \mathrm{supp}(a)} x^{i \cdot 2^\ell}$.
- **Hamming Weight Preservation and Modular Check-Regularity** (Section IV, lines 671–675):
  - `Papers.arxiv_2511_02951.polyHammingWeight`,
    `Papers.arxiv_2511_02951.polyHammingWeight_pow_two_pow`:
    $b(x) = a(x)^{2^\ell}$ preserves $w_H$ in unreduced $\mathbb{F}_2[x]$.
  - `Papers.arxiv_2511_02951.isCheckRegular_gbHX_circulant`,
    `Papers.arxiv_2511_02951.isCheckRegular_gbHZ_circulant`: general circulant check-regularity.
  - `Papers.arxiv_2511_02951.polyHammingWeight_ubPolyBMod_of_injOn`,
    `Papers.arxiv_2511_02951.isCheckRegular_ubHX`,
    `Papers.arxiv_2511_02951.isCheckRegular_ubHZ`: conditional modulo-$(x^n - 1)$ bridge showing
    `ubHX n a ℓ` and `ubHZ n a ℓ` are $(2 w_H(a))$-check-regular when $\deg a < n$ and
    $i \mapsto (i \cdot 2^\ell) \bmod n$ is injective on $\mathrm{supp}(a)$, with specializations
    `isCheckRegular_ubHX_of_odd`, `isCheckRegular_ubHZ_of_odd`, `isCheckRegular_ubHX_of_mul_lt`,
    `isCheckRegular_ubHZ_of_mul_lt`, and collision counterexample `ubPolyBMod_counterexample_six`.
- **Univariate Bicycle (UB) Code Construction and Dimension Theorem** (Section IV, lines 671–676,
  Algorithm 3):
  - `Papers.arxiv_2511_02951.ubPolyB`, `Papers.arxiv_2511_02951.ubPolyBMod`,
    `Papers.arxiv_2511_02951.ubMatrixA`, `Papers.arxiv_2511_02951.ubMatrixB`,
    `Papers.arxiv_2511_02951.ubHX`, `Papers.arxiv_2511_02951.ubHZ`,
    `Papers.arxiv_2511_02951.isCSSPair_ubHX_ubHZ`,
    `Papers.arxiv_2511_02951.ubDim_eq_two_mul_natDegree_gcd`,
    `Papers.arxiv_2511_02951.ubDim_indep_of_exponent`,
    `Papers.arxiv_2511_02951.ubDim_of_monic_dvd_X_pow_sub_one`.
  - `Papers.arxiv_2511_02951.ubSearchCandidateCount`,
    `Papers.arxiv_2511_02951.gbSearchCandidateCount`,
    `Papers.arxiv_2511_02951.gbSearchCandidateCount_eq_sq`: quadratic search-space reduction.
- **Table I Concrete UB Codes and Section V.C Noise Model** (Table I, lines 739–805; Section V.C):
  - CSS orthogonality, exact logical dimension $k$, and check-regularity $w$ verified for all
    19 Table I UB codes (`ubDim_table1_*` + `isCheckRegular_table1_*` for Rows 7, 8, 15, 16, 17,
    and `ubCode_table1_*` for Rows 1–6, 9–14, 18–19; Row 19 has actual check weight $w = 6$ vs
    printed $8$, with `not_isCheckRegular_table1_560_8`).
  - `Papers.arxiv_2511_02951.depolarizingToXErrorProb`: $p = 2q/3$.

## Source correspondence

- `MAin_file.tex`:
  - Proposition 3 (lines 661–670): `frobenius_sum_pow_prime_pow`, `frobenius_fin_sum_pow`,
    `frobenius_binary_poly_pow`.
  - Section IV weight/regularity & dimension (lines 671–676): `polyHammingWeight_pow_two_pow`,
    `polyHammingWeight_ubPolyBMod_of_injOn`, `isCheckRegular_ubHX`, `isCheckRegular_ubHZ`,
    `ubPolyBMod_counterexample_six`, `isCSSPair_ubHX_ubHZ`, `ubDim_eq_two_mul_natDegree_gcd`.
  - Algorithm 3 & Complexity Analysis (lines 692–718): `ubPolyBMod`, `ubSearchFilter`,
    `ubSearchFilter_iff_one_lt_natDegree_gcd`, `ubSearchCandidateCount`,
    `gbSearchCandidateCount_eq_sq`.
  - Table I (lines 739–805): all 19 rows (`ubDim_table1_*`, `isCheckRegular_table1_*`,
    `ubCode_table1_*`, `not_isCheckRegular_table1_560_8`).
  - Section V.C (line 882): `depolarizingToXErrorProb`, `depolarizingToXErrorProb_mem_Ioo`.

## Formalization Notes

- Section IV states unconditionally that $w = 2 w_H(a)$; modulo $x^n - 1$, this requires
  $\deg a < n$ and injectivity of $i \mapsto (i \cdot 2^\ell) \bmod n$ on $\mathrm{supp}(a)$ (see
  `ubPolyBMod_counterexample_six` for $n = 6$, $a(x) = 1 + x^3$, $\ell = 1$).
- Table I Row 19 (`[[560, 24, \le 8]]`) lists $a(x) = x^{12} + x^4 + 1$ with printed $w = 8$; since
  $w_H(a) = 3$, its actual check weight is $w = 6$ (`ubCode_table1_560_24`,
  `not_isCheckRegular_table1_560_8`).
-/

public section

noncomputable section

open Matrix Polynomial Finset
open scoped BigOperators Matrix

namespace Papers.arxiv_2511_02951

/-! ### Section IV: Proposition 3 (Frobenius Identity) -/

section FrobeniusIdentity

variable {F ι : Type*}

/-- **Proposition 3: Frobenius Identity** (general finite-sum form,
lines 661–670):
In any commutative semiring $F$ of prime characteristic $p$, raising a finite sum to the power
$t = p^k$ distributes linearly over its terms:
$(\sum_{i \in s} x_i)^{p^k} = \sum_{i \in s} x_i^{p^k}$. -/
theorem frobenius_sum_pow_prime_pow [CommSemiring F] (p : ℕ) [Fact p.Prime] [CharP F p]
    (s : Finset ι) (x : ι → F) (k : ℕ) :
    (∑ i ∈ s, x i) ^ (p ^ k) = ∑ i ∈ s, x i ^ (p ^ k) :=
  sum_pow_char_pow p k s x

/-- **Proposition 3: Frobenius Identity** (Eq. (8), lines 661–670):
Let $p$ be a prime number and $F$ a field of characteristic $p$. For any elements
$x_1, \ldots, x_n \in F$ and $t = p^k$ ($k \ge 1$),
$(x_1 + \cdots + x_n)^t = x_1^t + \cdots + x_n^t$. -/
theorem frobenius_fin_sum_pow [Field F] (p : ℕ) [Fact p.Prime] [CharP F p]
    {n : ℕ} (x : Fin n → F) {k t : ℕ} (_hk : 1 ≤ k) (ht : t = p ^ k) :
    (∑ i : Fin n, x i) ^ t = ∑ i : Fin n, x i ^ t := by
  subst ht
  exact sum_pow_char_pow p k Finset.univ x

private lemma zmod2_eq_one_of_ne_zero' {a : ZMod 2} (h : a ≠ 0) : a = 1 := by
  fin_cases a
  · exact absurd rfl h
  · rfl

/-- Over $\mathbb{F}_2$, every polynomial $a(x) \in (\mathrm{ZMod}\,2)[X]$ is the sum of the
monomials $X^i$ over its support $i \in \mathrm{supp}(a)$. -/
theorem binary_poly_eq_sum_support_X_pow (a : (ZMod 2)[X]) :
    a = ∑ i ∈ a.support, (X : (ZMod 2)[X]) ^ i := by
  conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow a]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have h1 : a.coeff i = 1 := zmod2_eq_one_of_ne_zero' (Polynomial.mem_support_iff.mp hi)
  rw [h1, map_one, one_mul]

/-- By the Frobenius identity (Proposition 3), for any polynomial $a(x) \in (\mathrm{ZMod}\,2)[X]$
and any $\ell \in \mathbb{N}$, raising $a(x)$ to the power $t = 2^\ell$ maps each monomial $X^i$
($i \in \mathrm{supp}(a)$) to $X^{i \cdot 2^\ell}$:
$a(x)^{2^\ell} = \sum_{i \in \mathrm{supp}(a)} X^{i \cdot 2^\ell}$ (Section IV, line 673). -/
theorem frobenius_binary_poly_pow (a : (ZMod 2)[X]) (ℓ : ℕ) :
    a ^ (2 ^ ℓ) = ∑ i ∈ a.support, (X : (ZMod 2)[X]) ^ (i * 2 ^ ℓ) := by
  conv_lhs => rw [binary_poly_eq_sum_support_X_pow a]
  have : ExpChar (ZMod 2)[X] 2 := .prime Nat.prime_two
  rw [sum_pow_char_pow 2 ℓ a.support (fun i ↦ (X : (ZMod 2)[X]) ^ i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← pow_mul]

end FrobeniusIdentity

/-! ### Section IV: Hamming Weight Preservation and Check-Regularity -/

section HammingWeightPreservation

/-- The Hamming weight $w_H(a) = |\mathrm{supp}(a)|$ (number of nonzero coefficients) of a
polynomial $a(x) \in R[X]$ (Section IV, lines 673–674). -/
@[expose]
def polyHammingWeight {R : Type*} [Semiring R] (a : R[X]) : ℕ :=
  a.support.card

/-- Defining equation for `polyHammingWeight`. -/
theorem polyHammingWeight_def {R : Type*} [Semiring R] (a : R[X]) :
    polyHammingWeight a = a.support.card := rfl

/-- The Hamming weight of the zero polynomial is $0$. -/
@[simp]
theorem polyHammingWeight_zero {R : Type*} [Semiring R] :
    polyHammingWeight (0 : R[X]) = 0 := by
  simp [polyHammingWeight]

/-- The support of $a(x)^{2^\ell}$ over $\mathbb{F}_2$ is the image of $\mathrm{supp}(a)$ under
the injective scaling $i \mapsto i \cdot 2^\ell$. -/
theorem support_pow_two_pow_zmod2 (a : (ZMod 2)[X]) (ℓ : ℕ) :
    (a ^ (2 ^ ℓ)).support =
      a.support.map ⟨fun i ↦ i * 2 ^ ℓ, mul_left_injective₀ (by positivity)⟩ := by
  have hinj : Function.Injective (fun i : ℕ ↦ i * 2 ^ ℓ) :=
    mul_left_injective₀ (by positivity)
  ext m
  rw [Polynomial.mem_support_iff, Finset.mem_map, frobenius_binary_poly_pow,
    Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  constructor
  · intro hne
    obtain ⟨i, hi, hmi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    split_ifs at hmi with heq
    · exact ⟨i, hi, heq.symm⟩
    · exact absurd rfl hmi
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : i * 2 ^ ℓ ≠ j * 2 ^ ℓ := fun h ↦ hji (hinj h).symm
      simp [hne]
    · intro hnot
      exact absurd hi hnot

/-- **Hamming Weight Preservation under Frobenius Powers** (Section IV, line 673):
By Proposition 3, for any polynomial $a(x) \in (\mathrm{ZMod}\,2)[X]$ and
any $\ell \in \mathbb{N}$, the polynomial $b(x) = a(x)^{2^\ell}$ has the exact same Hamming weight
as $a(x)$: $w_H(a^{2^\ell}) = w_H(a)$. -/
@[simp]
theorem polyHammingWeight_pow_two_pow (a : (ZMod 2)[X]) (ℓ : ℕ) :
    polyHammingWeight (a ^ (2 ^ ℓ)) = polyHammingWeight a := by
  rw [polyHammingWeight_def, polyHammingWeight_def, support_pow_two_pow_zmod2, Finset.card_map]

/-- Every row of a column-circulant matrix `Matrix.circulant v` has Hamming weight equal to
`hammingNorm v`. -/
@[simp]
theorem hammingNorm_row_circulant {R : Type*} [Zero R] [DecidableEq R] {n : ℕ}
    (v : Fin n → R) (r : Fin n) :
    hammingNorm ((Matrix.circulant v).row r) = hammingNorm v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 r
  have : NeZero n := ⟨hn.ne'⟩
  unfold hammingNorm
  refine Finset.card_bij (fun j _ ↦ r - j) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_) (fun k hk ↦ ?_)
  · rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, hj.2⟩
  · exact sub_right_injective h
  · refine ⟨r - k, ?_, sub_sub_cancel r k⟩
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [Matrix.row_apply, Matrix.circulant_apply, sub_sub_cancel] using hk.2

/-- Every row of a transposed circulant matrix `(Matrix.circulant v)ᵀ` has Hamming weight equal to
`hammingNorm v`. -/
theorem hammingNorm_row_transpose_circulant {R : Type*} [Zero R] [DecidableEq R] {n : ℕ}
    (v : Fin n → R) (r : Fin n) :
    hammingNorm ((Matrix.circulant v)ᵀ.row r) = hammingNorm v := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 r
  have : NeZero n := ⟨hn.ne'⟩
  rw [Matrix.Fin.transpose_circulant, hammingNorm_row_circulant]
  unfold hammingNorm
  refine Finset.card_bij (fun j _ ↦ -j) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ ?_) (fun k hk ↦ ?_)
  · rw [Finset.mem_filter] at hj ⊢
    exact ⟨Finset.mem_univ _, hj.2⟩
  · exact neg_injective h
  · refine ⟨-k, ?_, neg_neg k⟩
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [neg_neg] using hk.2

/-- Every row of `gbHX A B = [A, B]` has Hamming weight equal to the sum of the corresponding row
weights of $A$ and $B$. -/
theorem hammingNorm_row_gbHX {R : Type*} [Zero R] [DecidableEq R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (r : Fin n) :
    hammingNorm ((gbHX A B).row r) = hammingNorm (A.row r) + hammingNorm (B.row r) :=
  TauCeti.hammingNorm_sumElim (A.row r) (B.row r)

/-- Every row of `gbHZ A B = [Bᵀ, Aᵀ]` has Hamming weight equal to the sum of the corresponding row
weights of $B^{\mathsf{T}}$ and $A^{\mathsf{T}}$. -/
theorem hammingNorm_row_gbHZ {R : Type*} [Zero R] [DecidableEq R] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) R) (r : Fin n) :
    hammingNorm ((gbHZ A B).row r) = hammingNorm (Bᵀ.row r) + hammingNorm (Aᵀ.row r) :=
  TauCeti.hammingNorm_sumElim (Bᵀ.row r) (Aᵀ.row r)

/-- For circulant matrices $A = \mathrm{circ}(u)$ and $B = \mathrm{circ}(v)$, the Generalized
Bicycle $X$-check matrix $H_X = [A, B]$ is check-regular of degree
$w = w_H(u) + w_H(v)$ (Section IV, line 674: $w = 2 w_H(a)$ when $w_H(v) = w_H(u)$). -/
theorem isCheckRegular_gbHX_circulant {R : Type*} [Zero R] [DecidableEq R] {n : ℕ}
    (u v : Fin n → R) :
    IsCheckRegular (gbHX (Matrix.circulant u) (Matrix.circulant v))
      (hammingNorm u + hammingNorm v) := by
  intro r
  rw [card_checkNeighbors_eq_hammingNorm_row, hammingNorm_row_gbHX, hammingNorm_row_circulant,
    hammingNorm_row_circulant]

/-- For circulant matrices $A = \mathrm{circ}(u)$ and $B = \mathrm{circ}(v)$, the Generalized
Bicycle $Z$-check matrix $H_Z = [B^{\mathsf{T}}, A^{\mathsf{T}}]$ is check-regular of degree
$w = w_H(u) + w_H(v)$ (Section IV, line 674). -/
theorem isCheckRegular_gbHZ_circulant {R : Type*} [Zero R] [DecidableEq R] {n : ℕ}
    (u v : Fin n → R) :
    IsCheckRegular (gbHZ (Matrix.circulant u) (Matrix.circulant v))
      (hammingNorm u + hammingNorm v) := by
  intro r
  rw [card_checkNeighbors_eq_hammingNorm_row, hammingNorm_row_gbHZ,
    hammingNorm_row_transpose_circulant, hammingNorm_row_transpose_circulant, Nat.add_comm]

end HammingWeightPreservation

/-! ### Section IV: Univariate Bicycle (UB) Code Construction and Dimension Theorem -/

section UnivariateBicycleCode

variable {R K : Type*}

/-- The second polynomial component $b(x) = a(x)^{2^\ell}$ of a Univariate Bicycle (UB) code
(Section IV, line 673). -/
@[expose]
def ubPolyB [Semiring R] (a : R[X]) (ℓ : ℕ) : R[X] :=
  a ^ (2 ^ ℓ)

/-- Defining equation for `ubPolyB`. -/
theorem ubPolyB_def [Semiring R] (a : R[X]) (ℓ : ℕ) :
    ubPolyB a ℓ = a ^ (2 ^ ℓ) := rfl

/-- The reduced second polynomial component $b(x) = a(x)^{2^\ell} \bmod (x^n - 1)$ computed in
**Algorithm 3** (line 701; over $\mathbb{F}_2$, $x^n + 1 = x^n - 1$). -/
def ubPolyBMod [CommRing R] (n : ℕ) (a : R[X]) (ℓ : ℕ) : R[X] :=
  (a ^ (2 ^ ℓ)) %ₘ (X ^ n - 1)

/-- The first $n \times n$ circulant block $A = \mathrm{circ}(a(x))$ of a Univariate Bicycle code
(Section IV, lines 672, 702). -/
def ubMatrixA [CommRing R] (n : ℕ) (a : R[X]) : Matrix (Fin n) (Fin n) R :=
  polyCirculant n a

/-- The second $n \times n$ circulant block $B = \mathrm{circ}(a(x)^{2^\ell})$ of a Univariate
Bicycle code (Section IV, lines 673, 702). -/
def ubMatrixB [CommRing R] (n : ℕ) (a : R[X]) (ℓ : ℕ) : Matrix (Fin n) (Fin n) R :=
  polyCirculant n (ubPolyB a ℓ)

private lemma monic_X_pow_sub_one (R : Type*) [CommRing R]
    (n : ℕ) [NeZero n] :
    (X ^ n - 1 : R[X]).Monic := by
  simpa [map_one] using Polynomial.monic_X_pow_sub_C (1 : R) (NeZero.ne n)

/-- Reducing $a(x)^{2^\ell}$ modulo $x^n - 1$ preserves the circulant coefficient vector
`polyToCirculantVec n` (Algorithm 3, lines 701–702). -/
theorem polyToCirculantVec_ubPolyBMod [CommRing R] [Nontrivial R] (n : ℕ) [NeZero n]
    (a : R[X]) (ℓ : ℕ) :
    polyToCirculantVec n (ubPolyBMod n a ℓ) = polyToCirculantVec n (ubPolyB a ℓ) := by
  have hmon := monic_X_pow_sub_one R n
  have hlt : (ubPolyBMod n a ℓ).degree < (X ^ n - 1 : R[X]).degree :=
    Polynomial.degree_modByMonic_lt (a ^ (2 ^ ℓ)) hmon
  have hmod : (ubPolyBMod n a ℓ) %ₘ (X ^ n - 1) = ubPolyBMod n a ℓ :=
    (Polynomial.modByMonic_eq_self_iff hmon).mpr hlt
  ext i
  rw [polyToCirculantVec_def, polyToCirculantVec_def, hmod, ubPolyBMod, ubPolyB_def]

/-- Reducing $a(x)^{2^\ell}$ modulo $x^n - 1$ before forming the circulant matrix produces the
exact same matrix `ubMatrixB n a ℓ` (Algorithm 3, lines 701–702). -/
@[simp]
theorem polyCirculant_ubPolyBMod [CommRing R] [Nontrivial R] (n : ℕ) [NeZero n]
    (a : R[X]) (ℓ : ℕ) :
    polyCirculant n (ubPolyBMod n a ℓ) = ubMatrixB n a ℓ := by
  rw [ubMatrixB, polyCirculant_def, polyCirculant_def, polyToCirculantVec_ubPolyBMod]

/-- Over a field $K$, `polyCirculant n` preserves powers: $(a^m)(P) = a(P)^m$. -/
theorem polyCirculant_pow [Field K] {n : ℕ} [NeZero n] (a : K[X]) (m : ℕ) :
    polyCirculant n (a ^ m) = (polyCirculant n a) ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero, polyCirculant_def,
      polyToCirculantVec_of_natDegree_lt (by simp [NeZero.pos n] : (1 : K[X]).natDegree < n)]
    ext i j
    simp [Matrix.circulant_apply, Matrix.one_apply, Polynomial.coeff_one, sub_eq_zero]
  | succ m ih =>
    rw [pow_succ, polyCirculant_mul, ih, pow_succ]

/-- The second circulant matrix $B$ of a Univariate Bicycle code equals the $(2^\ell)$-th matrix
power of $A$: $B = A^{2^\ell}$. -/
theorem ubMatrixB_eq_pow [Field K] {n : ℕ} [NeZero n] (a : K[X]) (ℓ : ℕ) :
    ubMatrixB n a ℓ = (ubMatrixA n a) ^ (2 ^ ℓ) :=
  polyCirculant_pow a (2 ^ ℓ)

/-- The Univariate Bicycle $X$-check matrix $H_X = [A, B]$ with $A = \mathrm{circ}(a(x))$ and
$B = \mathrm{circ}(a(x)^{2^\ell})$ (Section IV, lines 671–674 & Algorithm 3 line 703). -/
def ubHX [CommRing R] (n : ℕ) (a : R[X]) (ℓ : ℕ) : Matrix (Fin n) (Fin n ⊕ Fin n) R :=
  gbHX (ubMatrixA n a) (ubMatrixB n a ℓ)

/-- The Univariate Bicycle $Z$-check matrix $H_Z = [B^{\mathsf{T}}, A^{\mathsf{T}}]$ with
$A = \mathrm{circ}(a(x))$ and $B = \mathrm{circ}(a(x)^{2^\ell})$ (Section IV, lines 671–674 &
Algorithm 3 line 703). -/
def ubHZ [CommRing R] (n : ℕ) (a : R[X]) (ℓ : ℕ) : Matrix (Fin n) (Fin n ⊕ Fin n) R :=
  gbHZ (ubMatrixA n a) (ubMatrixB n a ℓ)

/-- In characteristic $2$, the Univariate Bicycle matrices $H_X$ and $H_Z$ form a valid CSS pair:
$H_X H_Z^{\mathsf{T}} = 0$ (Section IV, lines 671–674). -/
theorem isCSSPair_ubHX_ubHZ [CommRing R] [CharP R 2] (n : ℕ) (a : R[X]) (ℓ : ℕ) :
    IsCSSPair (ubHX n a ℓ) (ubHZ n a ℓ) :=
  isCSSPair_polyCirculant_gbHX_gbHZ n a (ubPolyB a ℓ)

section UBCheckWeight

private lemma natDegree_X_pow_sub_one_ring (R : Type*) [CommRing R] [Nontrivial R] (n : ℕ) :
    (X ^ n - 1 : R[X]).natDegree = n := by
  simpa [map_one] using Polynomial.natDegree_X_pow_sub_C (n := n) (a := (1 : R))

private lemma degree_X_pow_sub_one_ring (R : Type*) [CommRing R] [Nontrivial R]
    (n : ℕ) [NeZero n] :
    (X ^ n - 1 : R[X]).degree = (n : WithBot ℕ) := by
  rw [Polynomial.degree_eq_natDegree (monic_X_pow_sub_one R n).ne_zero,
    natDegree_X_pow_sub_one_ring]

private lemma X_pow_modByMonic_X_pow_sub_one (R : Type*) [CommRing R] [Nontrivial R]
    (n : ℕ) [NeZero n] (m : ℕ) :
    (X ^ m : R[X]) %ₘ (X ^ n - 1 : R[X]) = X ^ (m % n) := by
  have hmon := monic_X_pow_sub_one R n
  have hdvd : (X ^ n - 1 : R[X]) ∣ (X ^ m - X ^ (m % n) : R[X]) := by
    have hsub : (X ^ n - 1 : R[X]) ∣ ((X ^ n : R[X]) ^ (m / n) - 1) := by
      simpa only [one_pow] using sub_dvd_pow_sub_pow (X ^ n : R[X]) 1 (m / n)
    have hm : m = n * (m / n) + m % n := (Nat.div_add_mod m n).symm
    have hpow : (X ^ m : R[X]) = (X ^ n : R[X]) ^ (m / n) * X ^ (m % n) := by
      conv_lhs => rw [hm, pow_add, pow_mul]
    have hmul : (X ^ m - X ^ (m % n) : R[X]) =
        ((X ^ n : R[X]) ^ (m / n) - 1) * X ^ (m % n) := by
      rw [hpow]
      ring
    rw [hmul]
    exact hsub.mul_right _
  obtain ⟨q, hq⟩ := hdvd
  have hdeg : (X ^ (m % n) : R[X]).degree < (X ^ n - 1 : R[X]).degree := by
    rw [degree_X_pow_sub_one_ring, Polynomial.degree_X_pow]
    exact WithBot.coe_lt_coe.mpr (Nat.mod_lt m (NeZero.pos n))
  have heq : (X ^ m : R[X]) = X ^ (m % n) + (X ^ n - 1) * q := by
    rw [← hq]; ring
  have hq0 : ((X ^ n - 1 : R[X]) * q) %ₘ (X ^ n - 1) = 0 :=
    (Polynomial.modByMonic_eq_zero_iff_dvd hmon).mpr (dvd_mul_right _ _)
  rw [heq, Polynomial.add_modByMonic, hq0, add_zero,
    (Polynomial.modByMonic_eq_self_iff hmon).mpr hdeg]

private lemma finset_sum_modByMonic {S ι : Type*} [CommRing S] (s : Finset ι)
    (f : ι → S[X]) {p : S[X]} (_hp : p.Monic) :
    (∑ i ∈ s, f i) %ₘ p = ∑ i ∈ s, (f i %ₘ p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Polynomial.zero_modByMonic]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.add_modByMonic, ih]

/-- For a polynomial $a(x)$ with $\deg a < n$, the circulant coefficient vector
`polyToCirculantVec n a` has Hamming norm equal to `polyHammingWeight a`. -/
theorem hammingNorm_polyToCirculantVec_of_natDegree_lt {S : Type*} [CommRing S] [Nontrivial S]
    [DecidableEq S] {n : ℕ} {a : S[X]} (ha : a.natDegree < n) :
    hammingNorm (polyToCirculantVec n a) = polyHammingWeight a := by
  rw [polyToCirculantVec_of_natDegree_lt ha, polyHammingWeight_def]
  unfold hammingNorm
  refine Finset.card_bij (fun i _ ↦ (i : ℕ)) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact Polynomial.mem_support_iff.mpr hi
  · have hkn : k < n := by
      rcases eq_or_ne a 0 with rfl | hne
      · simp at hk
      · exact (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hk)).trans_lt ha
    refine ⟨⟨k, hkn⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Polynomial.mem_support_iff.mp hk

/-- The reduced polynomial `ubPolyBMod n a ℓ` has degree strictly less than $n$. -/
theorem natDegree_ubPolyBMod_lt [CommRing R] [Nontrivial R] (n : ℕ) [NeZero n]
    (a : R[X]) (ℓ : ℕ) :
    (ubPolyBMod n a ℓ).natDegree < n := by
  rcases eq_or_ne (ubPolyBMod n a ℓ) 0 with h0 | hne
  · rw [h0, Polynomial.natDegree_zero]
    exact NeZero.pos n
  · have hlt : (ubPolyBMod n a ℓ).degree < (X ^ n - 1 : R[X]).degree :=
      Polynomial.degree_modByMonic_lt (a ^ (2 ^ ℓ)) (monic_X_pow_sub_one R n)
    rw [degree_X_pow_sub_one_ring, Polynomial.degree_eq_natDegree hne] at hlt
    exact WithBot.coe_lt_coe.mp hlt

/-- Over $\mathbb{F}_2$, reducing $a(x)^{2^\ell}$ modulo $x^n - 1$ sends each monomial $X^i$ in
$\mathrm{supp}(a)$ to $X^{(i \cdot 2^\ell) \bmod n}$ (Section IV, line 673 & Algorithm 3). -/
theorem ubPolyBMod_eq_sum_zmod2 {n : ℕ} [NeZero n] (a : (ZMod 2)[X]) (ℓ : ℕ) :
    ubPolyBMod n a ℓ = ∑ i ∈ a.support, (X : (ZMod 2)[X]) ^ ((i * 2 ^ ℓ) % n) := by
  rw [ubPolyBMod, frobenius_binary_poly_pow,
    finset_sum_modByMonic _ _ (monic_X_pow_sub_one (ZMod 2) n)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact X_pow_modByMonic_X_pow_sub_one (ZMod 2) n (i * 2 ^ ℓ)

/-- When the modular exponent map $i \mapsto (i \cdot 2^\ell) \bmod n$ is injective on
$\mathrm{supp}(a)$, the support of `ubPolyBMod n a ℓ` is the image of $\mathrm{supp}(a)$ under
this map. -/
theorem support_ubPolyBMod_of_injOn {n : ℕ} [NeZero n] {a : (ZMod 2)[X]} {ℓ : ℕ}
    (hinj : Set.InjOn (fun i ↦ (i * 2 ^ ℓ) % n) a.support) :
    (ubPolyBMod n a ℓ).support = a.support.image (fun i ↦ (i * 2 ^ ℓ) % n) := by
  ext m
  rw [ubPolyBMod_eq_sum_zmod2, Polynomial.mem_support_iff, Polynomial.finsetSum_coeff,
    Finset.mem_image]
  simp_rw [Polynomial.coeff_X_pow]
  constructor
  · intro hne
    obtain ⟨i, hi, hmi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    split_ifs at hmi with heq
    · exact ⟨i, hi, heq.symm⟩
    · exact absurd rfl hmi
  · rintro ⟨i, hi, rfl⟩
    rw [Finset.sum_eq_single i]
    · simp
    · intro j hj hji
      have hne : (i * 2 ^ ℓ) % n ≠ (j * 2 ^ ℓ) % n :=
        fun heq ↦ hji (hinj hi hj heq).symm
      simp [hne]
    · intro hnot
      exact absurd hi hnot

/-- **Modular Weight Preservation under Frobenius Powers** (Section IV, line 673):
Over $\mathbb{F}_2$, when $i \mapsto (i \cdot 2^\ell) \bmod n$ is injective on $\mathrm{supp}(a)$
(no collisions modulo $x^n - 1$), `ubPolyBMod n a ℓ` preserves the Hamming weight of $a(x)$. -/
theorem polyHammingWeight_ubPolyBMod_of_injOn {n : ℕ} [NeZero n] {a : (ZMod 2)[X]} {ℓ : ℕ}
    (hinj : Set.InjOn (fun i ↦ (i * 2 ^ ℓ) % n) a.support) :
    polyHammingWeight (ubPolyBMod n a ℓ) = polyHammingWeight a := by
  rw [polyHammingWeight_def, polyHammingWeight_def, support_ubPolyBMod_of_injOn hinj,
    Finset.card_image_of_injOn hinj]

/-- Under the no-collision condition on $\mathrm{supp}(a)$, the circulant vector of
`ubPolyB a ℓ` modulo $x^n - 1$ has Hamming weight equal to `polyHammingWeight a`. -/
theorem hammingNorm_polyToCirculantVec_ubPolyB_of_injOn {n : ℕ} [NeZero n]
    {a : (ZMod 2)[X]} {ℓ : ℕ}
    (hinj : Set.InjOn (fun i ↦ (i * 2 ^ ℓ) % n) a.support) :
    hammingNorm (polyToCirculantVec n (ubPolyB a ℓ)) = polyHammingWeight a := by
  rw [← polyToCirculantVec_ubPolyBMod,
    hammingNorm_polyToCirculantVec_of_natDegree_lt (natDegree_ubPolyBMod_lt n a ℓ),
    polyHammingWeight_ubPolyBMod_of_injOn hinj]

/-- **Univariate Bicycle $X$-Check Regularity Modulo $x^n - 1$** (Section IV, lines 673–674):
If $\deg a < n$ and $i \mapsto (i \cdot 2^\ell) \bmod n$ is injective on $\mathrm{supp}(a)$,
then every row of $H_X = [\mathrm{circ}(a), \mathrm{circ}(a^{2^\ell})]$ has Hamming weight
$w = 2\,w_H(a)$. -/
theorem isCheckRegular_ubHX {n : ℕ} [NeZero n] {a : (ZMod 2)[X]} (ha : a.natDegree < n)
    {ℓ : ℕ} (hinj : Set.InjOn (fun i ↦ (i * 2 ^ ℓ) % n) a.support) :
    IsCheckRegular (ubHX n a ℓ) (2 * polyHammingWeight a) := by
  rw [ubHX, ubMatrixA, ubMatrixB, polyCirculant_def, polyCirculant_def]
  simpa [two_mul, hammingNorm_polyToCirculantVec_of_natDegree_lt ha,
    hammingNorm_polyToCirculantVec_ubPolyB_of_injOn hinj] using
    isCheckRegular_gbHX_circulant (polyToCirculantVec n a) (polyToCirculantVec n (ubPolyB a ℓ))

/-- **Univariate Bicycle $Z$-Check Regularity Modulo $x^n - 1$** (Section IV, lines 673–674):
If $\deg a < n$ and $i \mapsto (i \cdot 2^\ell) \bmod n$ is injective on $\mathrm{supp}(a)$,
then every row of $H_Z = [\mathrm{circ}(a^{2^\ell})^{\mathsf{T}}, \mathrm{circ}(a)^{\mathsf{T}}]$
has Hamming weight $w = 2\,w_H(a)$. -/
theorem isCheckRegular_ubHZ {n : ℕ} [NeZero n] {a : (ZMod 2)[X]} (ha : a.natDegree < n)
    {ℓ : ℕ} (hinj : Set.InjOn (fun i ↦ (i * 2 ^ ℓ) % n) a.support) :
    IsCheckRegular (ubHZ n a ℓ) (2 * polyHammingWeight a) := by
  rw [ubHZ, ubMatrixA, ubMatrixB, polyCirculant_def, polyCirculant_def]
  simpa [two_mul, hammingNorm_polyToCirculantVec_of_natDegree_lt ha,
    hammingNorm_polyToCirculantVec_ubPolyB_of_injOn hinj] using
    isCheckRegular_gbHZ_circulant (polyToCirculantVec n a) (polyToCirculantVec n (ubPolyB a ℓ))

/-- When $n$ is odd and $\deg a < n$, multiplication by $2^\ell$ modulo $n$ is injective on
$\mathrm{supp}(a)$. -/
theorem injOn_mul_two_pow_mod_of_odd {n : ℕ} (hn : Odd n)
    {a : (ZMod 2)[X]} (ha : a.natDegree < n) (ℓ : ℕ) :
    Set.InjOn (fun i ↦ (i * 2 ^ ℓ) % n) a.support := by
  have h2 : Nat.Coprime 2 n :=
    (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hn.not_two_dvd_nat
  have hcop : Nat.Coprime (2 ^ ℓ) n := h2.pow_left ℓ
  intro i hi j hj heq
  have hin : i < n :=
    (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)).trans_lt ha
  have hjn : j < n :=
    (Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)).trans_lt ha
  have hmod : i * 2 ^ ℓ ≡ j * 2 ^ ℓ [MOD n] := heq
  have hmod' : i ≡ j [MOD n] := hmod.cancel_right_of_coprime hcop.symm
  change i % n = j % n at hmod'
  rwa [Nat.mod_eq_of_lt hin, Nat.mod_eq_of_lt hjn] at hmod'

/-- **UB Check-Regularity ($H_X$) for Odd Circulant Size $n$** (Section IV, lines 673–674):
For odd $n$ and $\deg a < n$, `ubHX n a ℓ` is check-regular of degree $2\,w_H(a)$. -/
theorem isCheckRegular_ubHX_of_odd {n : ℕ} [NeZero n] (hn : Odd n)
    {a : (ZMod 2)[X]} (ha : a.natDegree < n) (ℓ : ℕ) :
    IsCheckRegular (ubHX n a ℓ) (2 * polyHammingWeight a) :=
  isCheckRegular_ubHX ha (injOn_mul_two_pow_mod_of_odd hn ha ℓ)

/-- **UB Check-Regularity ($H_Z$) for Odd Circulant Size $n$** (Section IV, lines 673–674):
For odd $n$ and $\deg a < n$, `ubHZ n a ℓ` is check-regular of degree $2\,w_H(a)$. -/
theorem isCheckRegular_ubHZ_of_odd {n : ℕ} [NeZero n] (hn : Odd n)
    {a : (ZMod 2)[X]} (ha : a.natDegree < n) (ℓ : ℕ) :
    IsCheckRegular (ubHZ n a ℓ) (2 * polyHammingWeight a) :=
  isCheckRegular_ubHZ ha (injOn_mul_two_pow_mod_of_odd hn ha ℓ)

/-- When $2^\ell \deg a < n$, no wrap-around occurs modulo $x^n - 1$, so $i \mapsto
(i \cdot 2^\ell) \bmod n$ is injective on $\mathrm{supp}(a)$. -/
theorem injOn_mul_two_pow_mod_of_mul_lt {n : ℕ} {a : (ZMod 2)[X]} {ℓ : ℕ}
    (hmul : a.natDegree * 2 ^ ℓ < n) :
    Set.InjOn (fun i ↦ (i * 2 ^ ℓ) % n) a.support := by
  intro i hi j hj heq
  have hi_le : i ≤ a.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hi)
  have hj_le : j ≤ a.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)
  have hi_lt : i * 2 ^ ℓ < n :=
    (Nat.mul_le_mul_right (2 ^ ℓ) hi_le).trans_lt hmul
  have hj_lt : j * 2 ^ ℓ < n :=
    (Nat.mul_le_mul_right (2 ^ ℓ) hj_le).trans_lt hmul
  have hmul_eq : i * 2 ^ ℓ = j * 2 ^ ℓ := by
    simpa [Nat.mod_eq_of_lt hi_lt, Nat.mod_eq_of_lt hj_lt] using heq
  exact mul_right_cancel₀ (by positivity) hmul_eq

/-- **UB Check-Regularity ($H_X$) Without Wrap-Around** (Section IV, lines 673–674):
When $2^\ell \deg a < n$ (with $n > 0$), `ubHX n a ℓ` is check-regular of degree $2\,w_H(a)$. -/
theorem isCheckRegular_ubHX_of_mul_lt {n : ℕ} [NeZero n] {a : (ZMod 2)[X]} {ℓ : ℕ}
    (hmul : a.natDegree * 2 ^ ℓ < n) :
    IsCheckRegular (ubHX n a ℓ) (2 * polyHammingWeight a) := by
  have ha : a.natDegree < n :=
    (Nat.le_mul_of_pos_right a.natDegree (by positivity : 0 < 2 ^ ℓ)).trans_lt hmul
  exact isCheckRegular_ubHX ha (injOn_mul_two_pow_mod_of_mul_lt hmul)

/-- **UB Check-Regularity ($H_Z$) Without Wrap-Around** (Section IV, lines 673–674):
When $2^\ell \deg a < n$ (with $n > 0$), `ubHZ n a ℓ` is check-regular of degree $2\,w_H(a)$. -/
theorem isCheckRegular_ubHZ_of_mul_lt {n : ℕ} [NeZero n] {a : (ZMod 2)[X]} {ℓ : ℕ}
    (hmul : a.natDegree * 2 ^ ℓ < n) :
    IsCheckRegular (ubHZ n a ℓ) (2 * polyHammingWeight a) := by
  have ha : a.natDegree < n :=
    (Nat.le_mul_of_pos_right a.natDegree (by positivity : 0 < 2 ^ ℓ)).trans_lt hmul
  exact isCheckRegular_ubHZ ha (injOn_mul_two_pow_mod_of_mul_lt hmul)

/-- **Necessity of the No-Collision Condition Modulo $x^n - 1$**:
For even $n = 6$, $a(x) = 1 + x^3 \in \mathbb{F}_2[x]$ has $\deg a = 3 < 6$ and $w_H(a) = 2$,
yet for $\ell = 1$, $a(x)^2 = 1 + x^6 \equiv 0 \pmod{x^6 - 1}$, so `ubPolyBMod 6 a 1 = 0` and
`ubHX 6 a 1` is not check-regular of weight $2 w_H(a) = 4$. -/
theorem ubPolyBMod_counterexample_six :
    let a : (ZMod 2)[X] := 1 + X ^ 3
    ubPolyBMod 6 a 1 = 0 ∧ ¬ IsCheckRegular (ubHX 6 a 1) (2 * polyHammingWeight a) := by
  intro a
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
  have ha_sq : a ^ (2 ^ 1) = X ^ 6 - 1 := by
    have hpow : a ^ (2 ^ 1) = (1 + X ^ 3) ^ 2 := by rfl
    rw [hpow]
    calc ((1 + X ^ 3 : (ZMod 2)[X]) ^ 2)
        = (X ^ 6 - 1) + 2 * (X ^ 3 + 1) := by ring
      _ = X ^ 6 - 1 := by rw [h2, zero_mul, add_zero]
  have hmod : ubPolyBMod 6 a 1 = 0 := by
    rw [ubPolyBMod, ha_sq,
      (Polynomial.modByMonic_eq_zero_iff_dvd (monic_X_pow_sub_one (ZMod 2) 6)).mpr dvd_rfl]
  refine ⟨hmod, fun hreg ↦ ?_⟩
  have ha_deg : a.natDegree < 6 := by
    dsimp [a]
    compute_degree!
  have hwa : polyHammingWeight a = 2 := by
    rw [polyHammingWeight_def]
    have hsupp : a.support = {0, 3} := by
      ext m
      dsimp [a]
      rw [Polynomial.mem_support_iff, Polynomial.coeff_add, Polynomial.coeff_one,
        Polynomial.coeff_X_pow]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · rcases eq_or_ne m 3 with rfl | hm3
        · simp
        · simp [hm0, hm3]
    rw [hsupp]
    decide
  have hrow0 := hreg 0
  rw [card_checkNeighbors_eq_hammingNorm_row, ubHX, hammingNorm_row_gbHX, ubMatrixA, ubMatrixB,
    polyCirculant_def, polyCirculant_def, hammingNorm_row_circulant, hammingNorm_row_circulant,
    ← polyToCirculantVec_ubPolyBMod, hmod,
    hammingNorm_polyToCirculantVec_of_natDegree_lt ha_deg, hwa,
    polyToCirculantVec_of_natDegree_lt (by simp : (0 : (ZMod 2)[X]).natDegree < 6)] at hrow0
  have hzero : hammingNorm (fun i : Fin 6 ↦ (0 : (ZMod 2)[X]).coeff (i : ℕ)) = 0 := by
    simp [hammingNorm]
  rw [hzero] at hrow0
  omega

end UBCheckWeight

section UBDimension

variable [Field K]

/-- For $b(x) = a(x)^{2^\ell}$, since $a(x) \mid a(x)^{2^\ell}$, the three-term greatest common
divisor $h(x) = \gcd(a(x), a(x)^{2^\ell}, x^n - 1)$ has the exact same degree as
$g(x) = \gcd(a(x), x^n - 1)$ (Section IV, line 674). -/
theorem natDegree_gbGcdPoly_ub [DecidableEq K] {n : ℕ} [NeZero n] (a : K[X]) (ℓ : ℕ) :
    (gbGcdPoly n a (ubPolyB a ℓ)).natDegree =
      (EuclideanDomain.gcd a (X ^ n - 1)).natDegree := by
  set P : K[X] := X ^ n - 1
  have hP_monic : P.Monic := by
    simpa [map_one] using Polynomial.monic_X_pow_sub_C (1 : K) (NeZero.ne n)
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  set g₁ := gbGcdPoly n a (ubPolyB a ℓ)
  set g₂ := EuclideanDomain.gcd a P
  have hg₁_ne : g₁ ≠ 0 :=
    fun h0 ↦ hP_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right _ P))
  have hg₂_ne : g₂ ≠ 0 :=
    fun h0 ↦ hP_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right a P))
  have hdvd_ab : a ∣ ubPolyB a ℓ := dvd_pow_self a (by positivity)
  have hdvd₁₂ : g₁ ∣ g₂ := by
    refine EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.gcd_dvd_right _ _)
    exact (EuclideanDomain.gcd_dvd_left _ P).trans (EuclideanDomain.gcd_dvd_left a _)
  have hdvd₂₁ : g₂ ∣ g₁ := by
    refine EuclideanDomain.dvd_gcd ?_ (EuclideanDomain.gcd_dvd_right a P)
    exact EuclideanDomain.dvd_gcd (EuclideanDomain.gcd_dvd_left a P)
      ((EuclideanDomain.gcd_dvd_left a P).trans hdvd_ab)
  exact le_antisymm (Polynomial.natDegree_le_of_dvd hdvd₁₂ hg₂_ne)
    (Polynomial.natDegree_le_of_dvd hdvd₂₁ hg₁_ne)

/-- **Univariate Bicycle (UB) Code Dimension Theorem** (Section IV, line 674):
If $g(x) = \gcd(a(x), x^n - 1)$ has degree $k = \deg g(x)$, then by Proposition 1
the Univariate Bicycle code $\mathrm{UB}(n, a, \ell) = \mathrm{GB}(a, a^{2^\ell})$
has dimension $2k$:
$\dim(\mathrm{CSS}(H_X, H_Z)) = 2 \deg\gcd(a(x), x^n - 1)$. -/
theorem ubDim_eq_two_mul_natDegree_gcd [DecidableEq K] {n : ℕ} [NeZero n] (a : K[X]) (ℓ : ℕ) :
    cssDim (ubHX n a ℓ) (ubHZ n a ℓ) =
      2 * (EuclideanDomain.gcd a (X ^ n - 1)).natDegree := by
  rw [ubHX, ubHZ, ubMatrixA, ubMatrixB, gbDim_eq_two_mul_natDegree_gcd, natDegree_gbGcdPoly_ub]

/-- The dimension of the Univariate Bicycle code $\mathrm{UB}(n, a, \ell)$ is invariant under the
choice of the Frobenius power parameter $\ell \in \mathbb{N}$. -/
theorem ubDim_indep_of_exponent {n : ℕ} [NeZero n] (a : K[X]) (ℓ₁ ℓ₂ : ℕ) :
    cssDim (ubHX n a ℓ₁) (ubHZ n a ℓ₁) = cssDim (ubHX n a ℓ₂) (ubHZ n a ℓ₂) := by
  classical
  rw [ubDim_eq_two_mul_natDegree_gcd, ubDim_eq_two_mul_natDegree_gcd]

/-- When a monic polynomial $a(x) \in K[X]$ divides $x^n - 1$, $\gcd(a(x), x^n - 1)$ has degree
$\deg a(x)$, and therefore the Univariate Bicycle code $\mathrm{UB}(n, a, \ell)$ has dimension
$2 \deg a(x)$. -/
theorem ubDim_of_monic_dvd_X_pow_sub_one {n : ℕ} [NeZero n] {a : K[X]} (ha : a.Monic)
    (hdvd : a ∣ X ^ n - 1) (ℓ : ℕ) :
    cssDim (ubHX n a ℓ) (ubHZ n a ℓ) = 2 * a.natDegree := by
  classical
  rw [ubDim_eq_two_mul_natDegree_gcd]
  congr 1
  set P : K[X] := X ^ n - 1
  have hP_monic : P.Monic := by
    simpa [map_one] using Polynomial.monic_X_pow_sub_C (1 : K) (NeZero.ne n)
  set g := EuclideanDomain.gcd a P
  have hg_ne : g ≠ 0 :=
    fun h0 ↦ hP_monic.ne_zero (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right a P))
  exact le_antisymm
    (Polynomial.natDegree_le_of_dvd (EuclideanDomain.gcd_dvd_left a P) ha.ne_zero)
    (Polynomial.natDegree_le_of_dvd (EuclideanDomain.dvd_gcd dvd_rfl hdvd) hg_ne)

/-- Algorithm 3 dimension filter predicate `\dim(\mathrm{CSS}(H_X, H_Z)) > 2`
(**Algorithm 3**, line 704). -/
def ubSearchFilter (n : ℕ) (a : K[X]) (ℓ : ℕ) : Prop :=
  2 < cssDim (ubHX n a ℓ) (ubHZ n a ℓ)

/-- By the UB Dimension Theorem, a pair $(a(x), a(x)^{2^\ell})$ passes the Algorithm 3 dimension
filter $\dim(\mathrm{CSS}(H_X, H_Z)) > 2$ if and only if
$\deg\gcd(a(x), x^n - 1) > 1$ (i.e. $\deg\gcd(a(x), x^n - 1) \ge 2$). -/
theorem ubSearchFilter_iff_one_lt_natDegree_gcd [DecidableEq K] {n : ℕ} [NeZero n]
    (a : K[X]) (ℓ : ℕ) :
    ubSearchFilter n a ℓ ↔ 1 < (EuclideanDomain.gcd a (X ^ n - 1)).natDegree := by
  rw [ubSearchFilter, ubDim_eq_two_mul_natDegree_gcd]
  omega

end UBDimension

/-! ### Section IV: Search-Space Complexity Reduction (Algorithm 3 Complexity Analysis) -/

/-- The family of binary polynomial support sets of degree $< n$ and Hamming weight $w_a$ scanned
by **Algorithm 3** (line 699). -/
def ubWeightLimitedSupports (n w_a : ℕ) : Finset (Finset (Fin n)) :=
  Finset.powersetCard w_a (Finset.univ : Finset (Fin n))

/-- The number of candidate binary polynomials $a(x) \in \mathbb{F}_2[x]$ with $\deg a < n$ and
Hamming weight $w_a = w / 2$ searched by **Algorithm 3** (Section IV, lines 641, 714). -/
def ubSearchCandidateCount (n w_a : ℕ) : ℕ :=
  (ubWeightLimitedSupports n w_a).card

/-- The number of candidate polynomial pairs $(a(x), b(x)) \in \mathbb{F}_2[x]^2$ with
$\deg a, \deg b < n$ and $w_H(a) = w_H(b) = w_a = w / 2$ in an exhaustive general GB/BB search
(Section IV, lines 641, 716–717). -/
def gbSearchCandidateCount (n w_a : ℕ) : ℕ :=
  ((ubWeightLimitedSupports n w_a) ×ˢ (ubWeightLimitedSupports n w_a)).card

/-- Exact cardinality $\binom{n}{w_a}$ of the UB single-polynomial search space
(`ubSearchCandidateCount n w_a = Nat.choose n w_a`, of order $\mathcal{O}(n^{w/2})$ for
$w_a = w/2$, Section IV, line 714). -/
@[simp]
theorem ubSearchCandidateCount_eq_choose (n w_a : ℕ) :
    ubSearchCandidateCount n w_a = Nat.choose n w_a := by
  simp [ubSearchCandidateCount, ubWeightLimitedSupports]

/-- **Quadratic Search-Space Reduction of UB Codes vs General GB/BB Codes** (Section IV,
lines 641, 713–717):
Exhaustive search over two weight-$w_a$ polynomial components $(a(x), b(x))$ requires
$\binom{n}{w_a}^2 = (\mathrm{ubSearchCandidateCount}\,n\,w_a)^2$ candidates ($\mathcal{O}(n^w)$ for
$w_a = w/2$), whereas the UB search over $a(x)$ alone requires only
$\binom{n}{w_a}$ polynomial candidates ($\mathcal{O}(n^{w/2})$). -/
theorem gbSearchCandidateCount_eq_sq (n w_a : ℕ) :
    gbSearchCandidateCount n w_a = (ubSearchCandidateCount n w_a) ^ 2 := by
  rw [gbSearchCandidateCount, Finset.card_product, sq, ubSearchCandidateCount]

end UnivariateBicycleCode

/-! ### Section IV (Table I) & Section V.C: Concrete UB Codes & Noise -/

section TableICodesAndNoise

/-- Marginal $X$-type physical error probability $p = 2q / 3$ corresponding to a symmetric
depolarizing channel where $X$, $Y$, and $Z$ errors occur with probability $q / 3$ each
(Section V.C, line 882). -/
@[expose]
def depolarizingToXErrorProb (q : ℝ) : ℝ :=
  2 * q / 3

/-- Defining equation for `depolarizingToXErrorProb`. -/
theorem depolarizingToXErrorProb_def (q : ℝ) :
    depolarizingToXErrorProb q = 2 * q / 3 := rfl

/-- When the depolarizing error parameter $q$ lies in $(0, 1)$, the induced $X$-type error
probability $p = 2q/3$ lies strictly in $(0, 2/3) \subset (0, 1)$. -/
theorem depolarizingToXErrorProb_mem_Ioo {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    0 < depolarizingToXErrorProb q ∧ depolarizingToXErrorProb q < 1 := by
  unfold depolarizingToXErrorProb
  constructor <;> linarith

private lemma dvd_X_pow_mul_sub_one_zmod2 (m d : ℕ) :
    (X ^ m - 1 : (ZMod 2)[X]) ∣ (X ^ (m * d) - 1 : (ZMod 2)[X]) := by
  rw [pow_mul]
  simpa only [one_pow] using sub_dvd_pow_sub_pow (X ^ m : (ZMod 2)[X]) 1 d

private lemma monic_of_natDegree_eq_and_coeff_one {a : (ZMod 2)[X]} {d : ℕ}
    (hdeg : a.natDegree ≤ d) (hcoeff : a.coeff d = 1) : a.Monic ∧ a.natDegree = d := by
  have hge : d ≤ a.natDegree :=
    Polynomial.le_natDegree_of_ne_zero (by rw [hcoeff]; exact one_ne_zero)
  have heq : a.natDegree = d := le_antisymm hdeg hge
  refine ⟨?_, heq⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, heq, hcoeff]

private def evalGF2Poly (p : ℕ) : (ZMod 2)[X] :=
  if p = 0 then 0
  else (if p % 2 = 1 then 1 else 0) + X * evalGF2Poly (p / 2)
termination_by p
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero ‹_›) (by decide)

private lemma evalGF2Poly_zero : evalGF2Poly 0 = 0 := by simp [evalGF2Poly]

private lemma evalGF2Poly_one : evalGF2Poly 1 = 1 := by simp [evalGF2Poly]

private lemma evalGF2Poly_eq (p : ℕ) :
    evalGF2Poly p = (if p % 2 = 1 then 1 else 0) + X * evalGF2Poly (p / 2) := by
  by_cases hp : p = 0
  · subst hp; simp [evalGF2Poly_zero]
  · rw [evalGF2Poly]; simp [hp]

private lemma evalGF2Poly_two_mul (p : ℕ) :
    evalGF2Poly (2 * p) = X * evalGF2Poly p := by
  rw [evalGF2Poly_eq]; simp

private lemma evalGF2Poly_two_pow (k : ℕ) :
    evalGF2Poly (2 ^ k) = (X : (ZMod 2)[X]) ^ k := by
  induction k with
  | zero => simp [evalGF2Poly_one]
  | succ k ih =>
    rw [pow_succ', evalGF2Poly_two_mul, ih, pow_succ']

private lemma zmod2_poly_neg_one_eq_one : (-1 : (ZMod 2)[X]) = 1 := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
  calc (-1 : (ZMod 2)[X]) = 2 - 1 := by rw [h2, zero_sub]
    _ = 1 := by ring

private lemma xor_div_two (p q : ℕ) : (p ^^^ q) / 2 = (p / 2) ^^^ (q / 2) := by
  have h1 (n : ℕ) : n / 2 = n >>> 1 := by simp [Nat.shiftRight_eq_div_pow]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [h1, h1, h1, Nat.testBit_shiftRight, Nat.testBit_xor, Nat.testBit_xor,
    Nat.testBit_shiftRight, Nat.testBit_shiftRight]

private lemma evalGF2Poly_xor (p q : ℕ) :
    evalGF2Poly (p ^^^ q) = evalGF2Poly p + evalGF2Poly q := by
  induction pq : p + q using Nat.strongRecOn generalizing p q with
  | ind n ih =>
    subst pq
    by_cases hpq : p = 0 ∧ q = 0
    · rcases hpq with ⟨rfl, rfl⟩; simp [evalGF2Poly_zero]
    have hlt : p / 2 + q / 2 < p + q := by omega
    rw [evalGF2Poly_eq (p ^^^ q), evalGF2Poly_eq p, evalGF2Poly_eq q, xor_div_two,
      ih _ hlt (p / 2) (q / 2) rfl, mul_add]
    have hbit :
        (if (p ^^^ q) % 2 = 1 then (1 : (ZMod 2)[X]) else 0) =
          (if p % 2 = 1 then 1 else 0) + (if q % 2 = 1 then 1 else 0) := by
      rcases Nat.mod_two_eq_zero_or_one p with hp2 | hp2 <;>
        rcases Nat.mod_two_eq_zero_or_one q with hq2 | hq2
      · simp [hp2, hq2, Nat.xor_mod_two_eq_one]
      · simp [hp2, hq2, Nat.xor_mod_two_eq_one]
      · simp [hp2, hq2, Nat.xor_mod_two_eq_one]
      · simp only [hp2, hq2, Nat.xor_mod_two_eq_one, ↓reduceIte]
        have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
        calc (0 : (ZMod 2)[X]) = 2 := h2.symm
          _ = 1 + 1 := by ring
    rw [hbit]
    ring

private def polyOfExps (exps : List ℕ) : (ZMod 2)[X] :=
  (exps.map fun i ↦ (X : (ZMod 2)[X]) ^ i).sum

private def expsMask (exps : List ℕ) : ℕ :=
  exps.foldl (fun acc i ↦ acc ^^^ (2 ^ i)) 0

private def gf2ExpsMul (exps : List ℕ) (q : ℕ) : ℕ :=
  exps.foldl (fun acc i ↦ acc ^^^ (q <<< i)) 0

private lemma evalGF2Poly_shiftLeft (q i : ℕ) :
    evalGF2Poly (q <<< i) = (X : (ZMod 2)[X]) ^ i * evalGF2Poly q := by
  rw [Nat.shiftLeft_eq]
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', ← mul_assoc, mul_comm q 2, mul_assoc, evalGF2Poly_two_mul, ih,
      pow_succ', mul_assoc]

private lemma evalGF2Poly_foldl_xor (init : ℕ) (exps : List ℕ) :
    evalGF2Poly (exps.foldl (fun acc i ↦ acc ^^^ (2 ^ i)) init) =
      evalGF2Poly init + polyOfExps exps := by
  induction exps generalizing init with
  | nil => simp [polyOfExps]
  | cons a t ih =>
    simp only [List.foldl_cons, polyOfExps, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, evalGF2Poly_xor, evalGF2Poly_two_pow, add_assoc]

private lemma evalGF2Poly_expsMask (exps : List ℕ) :
    evalGF2Poly (expsMask exps) = polyOfExps exps := by
  rw [expsMask, evalGF2Poly_foldl_xor, evalGF2Poly_zero, zero_add]

private lemma evalGF2Poly_foldl_shiftLeft (init : ℕ) (exps : List ℕ) (q : ℕ) :
    evalGF2Poly (exps.foldl (fun acc i ↦ acc ^^^ (q <<< i)) init) =
      evalGF2Poly init + polyOfExps exps * evalGF2Poly q := by
  induction exps generalizing init with
  | nil => simp [polyOfExps]
  | cons a t ih =>
    simp only [List.foldl_cons, polyOfExps, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, evalGF2Poly_xor, evalGF2Poly_shiftLeft, add_mul, add_assoc]

private lemma evalGF2Poly_gf2ExpsMul (exps : List ℕ) (q : ℕ) :
    evalGF2Poly (gf2ExpsMul exps q) = polyOfExps exps * evalGF2Poly q := by
  rw [gf2ExpsMul, evalGF2Poly_foldl_shiftLeft, evalGF2Poly_zero, zero_add]

private lemma support_sum_X_pow_zmod2 (s : Finset ℕ) :
    (∑ i ∈ s, (X : (ZMod 2)[X]) ^ i).support = s := by
  ext m
  rw [Polynomial.mem_support_iff, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_X_pow]
  by_cases hm : m ∈ s <;> simp [hm]

private lemma polyOfExps_eq_sum (exps : List ℕ) (hnodup : exps.Nodup) :
    polyOfExps exps = ∑ i ∈ exps.toFinset, (X : (ZMod 2)[X]) ^ i := by
  rw [polyOfExps, ← List.sum_toFinset _ hnodup]

private lemma natDegree_polyOfExps_lt (exps : List ℕ) {d : ℕ} (hd : 0 < d)
    (hlt : ∀ i ∈ exps, i < d) : (polyOfExps exps).natDegree < d := by
  induction exps with
  | nil => simpa [polyOfExps] using hd
  | cons i t ih =>
    simp only [polyOfExps, List.map_cons, List.sum_cons]
    refine (Polynomial.natDegree_add_le _ _).trans_lt ?_
    refine max_lt ?_ (ih fun j hj ↦ hlt j (List.mem_cons_of_mem i hj))
    simpa [Polynomial.natDegree_X_pow] using hlt i (List.mem_cons_self ..)

private lemma monic_and_natDegree_polyOfExps (d : ℕ) (rest : List ℕ) (hd : 0 < d)
    (hlt : ∀ i ∈ rest, i < d) :
    (polyOfExps (d :: rest)).Monic ∧ (polyOfExps (d :: rest)).natDegree = d := by
  have hrest : (polyOfExps rest).natDegree < d := natDegree_polyOfExps_lt rest hd hlt
  have hsplit : polyOfExps (d :: rest) = X ^ d + polyOfExps rest := by
    simp [polyOfExps]
  rw [hsplit]
  refine monic_of_natDegree_eq_and_coeff_one ?_ ?_
  · refine (Polynomial.natDegree_add_le _ _).trans ?_
    simpa [Polynomial.natDegree_X_pow] using hrest.le
  · rw [Polynomial.coeff_add, Polynomial.coeff_X_pow_self,
      Polynomial.coeff_eq_zero_of_natDegree_lt hrest, add_zero]

private lemma ubCode_checkRegular_spec {n : ℕ} [NeZero n] (a : (ZMod 2)[X])
    (exps : List ℕ) (w ℓ : ℕ) (ha_eq : a = polyOfExps exps)
    (hnodup : exps.Nodup) (hlt : ∀ i ∈ exps, i < n)
    (hlen : 2 * exps.length = w)
    (hinj : ∀ i ∈ exps, ∀ j ∈ exps, (i * 2 ^ ℓ) % n = (j * 2 ^ ℓ) % n → i = j) :
    IsCheckRegular (ubHX n a ℓ) w ∧ IsCheckRegular (ubHZ n a ℓ) w := by
  subst ha_eq
  have ha_deg : (polyOfExps exps).natDegree < n :=
    natDegree_polyOfExps_lt exps (NeZero.pos n) hlt
  have hsupp : (polyOfExps exps).support = exps.toFinset := by
    rw [polyOfExps_eq_sum exps hnodup, support_sum_X_pow_zmod2]
  have hw : 2 * polyHammingWeight (polyOfExps exps) = w := by
    rw [polyHammingWeight_def, hsupp, List.toFinset_card_of_nodup hnodup, hlen]
  have hinj' : Set.InjOn (fun i ↦ (i * 2 ^ ℓ) % n) (polyOfExps exps).support := by
    rw [hsupp]
    intro i hi j hj heq
    exact hinj i (List.mem_toFinset.mp hi) j (List.mem_toFinset.mp hj) heq
  rw [← hw]
  exact ⟨isCheckRegular_ubHX ha_deg hinj', isCheckRegular_ubHZ ha_deg hinj'⟩

private lemma ubCode_dvd_full {n : ℕ} [NeZero n] (a : (ZMod 2)[X])
    (d : ℕ) (rest : List ℕ) (m q_m w ℓ : ℕ)
    (ha_eq : a = polyOfExps (d :: rest))
    (hd : 0 < d) (hlt_d : ∀ i ∈ rest, i < d)
    (hdiv_m : gf2ExpsMul (d :: rest) q_m = 2 ^ m ^^^ 1) (hmn : m ∣ n)
    (hnodup : (d :: rest).Nodup) (hlt_n : ∀ i ∈ d :: rest, i < n)
    (hlen : 2 * (d :: rest).length = w)
    (hinj : ∀ i ∈ d :: rest, ∀ j ∈ d :: rest,
      (i * 2 ^ ℓ) % n = (j * 2 ^ ℓ) % n → i = j) :
    IsCSSPair (ubHX n a ℓ) (ubHZ n a ℓ) ∧
      cssDim (ubHX n a ℓ) (ubHZ n a ℓ) = 2 * d ∧
      IsCheckRegular (ubHX n a ℓ) w ∧ IsCheckRegular (ubHZ n a ℓ) w := by
  have hreg := ubCode_checkRegular_spec a (d :: rest) w ℓ ha_eq hnodup hlt_n hlen hinj
  subst ha_eq
  obtain ⟨hmon, hdeg⟩ := monic_and_natDegree_polyOfExps d rest hd hlt_d
  have hdvd_m : polyOfExps (d :: rest) ∣ (X ^ m - 1 : (ZMod 2)[X]) := by
    refine ⟨evalGF2Poly q_m, ?_⟩
    have hev := congrArg evalGF2Poly hdiv_m
    rw [evalGF2Poly_gf2ExpsMul, evalGF2Poly_xor, evalGF2Poly_two_pow, evalGF2Poly_one] at hev
    rw [sub_eq_add_neg, zmod2_poly_neg_one_eq_one, hev]
  obtain ⟨q, hq⟩ := hmn
  have hdvd_n : polyOfExps (d :: rest) ∣ (X ^ n - 1 : (ZMod 2)[X]) := by
    rw [hq]
    exact hdvd_m.trans (dvd_X_pow_mul_sub_one_zmod2 m q)
  refine ⟨isCSSPair_ubHX_ubHZ n (polyOfExps (d :: rest)) ℓ, ?_, hreg.1, hreg.2⟩
  rw [ubDim_of_monic_dvd_X_pow_sub_one hmon hdvd_n ℓ, hdeg]

private lemma ubCode_gcd_full {n : ℕ} [NeZero n] (a : (ZMod 2)[X])
    (exps : List ℕ) (d : ℕ) (g_rest : List ℕ)
    (m qa q_m q_xn1 r_xn1 : ℕ) (u_exps v_exps : List ℕ) (w ℓ : ℕ)
    (ha_eq : a = polyOfExps exps) (hd : 0 < d) (hlt_d : ∀ i ∈ g_rest, i < d)
    (h_dvd_a : gf2ExpsMul (d :: g_rest) qa = expsMask exps)
    (h_dvd_m : gf2ExpsMul (d :: g_rest) q_m = 2 ^ m ^^^ 1) (hmn : m ∣ n)
    (h_rem : (gf2ExpsMul exps q_xn1 ^^^ r_xn1) = (2 ^ n ^^^ 1))
    (h_bez : (gf2ExpsMul u_exps (expsMask exps) ^^^ gf2ExpsMul v_exps r_xn1) =
      expsMask (d :: g_rest))
    (hnodup : exps.Nodup) (hlt_n : ∀ i ∈ exps, i < n)
    (hlen : 2 * exps.length = w)
    (hinj : ∀ i ∈ exps, ∀ j ∈ exps, (i * 2 ^ ℓ) % n = (j * 2 ^ ℓ) % n → i = j) :
    IsCSSPair (ubHX n a ℓ) (ubHZ n a ℓ) ∧
      cssDim (ubHX n a ℓ) (ubHZ n a ℓ) = 2 * d ∧
      IsCheckRegular (ubHX n a ℓ) w ∧ IsCheckRegular (ubHZ n a ℓ) w := by
  have hreg := ubCode_checkRegular_spec a exps w ℓ ha_eq hnodup hlt_n hlen hinj
  subst ha_eq
  set g := polyOfExps (d :: g_rest)
  obtain ⟨hg_mon, hg_deg⟩ := monic_and_natDegree_polyOfExps d g_rest hd hlt_d
  have hgdvd_a : g ∣ polyOfExps exps := by
    refine ⟨evalGF2Poly qa, ?_⟩
    have hev := congrArg evalGF2Poly h_dvd_a
    rw [evalGF2Poly_gf2ExpsMul, evalGF2Poly_expsMask] at hev
    exact hev.symm
  have hgdvd_m : g ∣ (X ^ m - 1 : (ZMod 2)[X]) := by
    refine ⟨evalGF2Poly q_m, ?_⟩
    have hev := congrArg evalGF2Poly h_dvd_m
    rw [evalGF2Poly_gf2ExpsMul, evalGF2Poly_xor, evalGF2Poly_two_pow, evalGF2Poly_one] at hev
    rw [sub_eq_add_neg, zmod2_poly_neg_one_eq_one, hev]
  obtain ⟨q, hq⟩ := hmn
  have hgdvd_n : g ∣ (X ^ n - 1 : (ZMod 2)[X]) := by
    rw [hq]
    exact hgdvd_m.trans (dvd_X_pow_mul_sub_one_zmod2 m q)
  have h_rem_poly :
      polyOfExps exps * evalGF2Poly q_xn1 + evalGF2Poly r_xn1 =
        (X ^ n - 1 : (ZMod 2)[X]) := by
    have hev := congrArg evalGF2Poly h_rem
    rw [evalGF2Poly_xor, evalGF2Poly_gf2ExpsMul, evalGF2Poly_xor, evalGF2Poly_two_pow,
      evalGF2Poly_one] at hev
    rw [sub_eq_add_neg, zmod2_poly_neg_one_eq_one, hev]
  have h_bez_poly :
      polyOfExps u_exps * polyOfExps exps + polyOfExps v_exps * evalGF2Poly r_xn1 = g := by
    have hev := congrArg evalGF2Poly h_bez
    rwa [evalGF2Poly_xor, evalGF2Poly_gf2ExpsMul, evalGF2Poly_gf2ExpsMul, evalGF2Poly_expsMask,
      evalGF2Poly_expsMask] at hev
  set G := EuclideanDomain.gcd (polyOfExps exps) (X ^ n - 1 : (ZMod 2)[X])
  have hP_ne : (X ^ n - 1 : (ZMod 2)[X]) ≠ 0 := (monic_X_pow_sub_one (ZMod 2) n).ne_zero
  have hG_ne : G ≠ 0 :=
    fun h0 ↦ hP_ne (zero_dvd_iff.mp (h0 ▸ EuclideanDomain.gcd_dvd_right _ _))
  have hG_dvd_r : G ∣ evalGF2Poly r_xn1 := by
    have hr_eq :
        evalGF2Poly r_xn1 = (X ^ n - 1 : (ZMod 2)[X]) - polyOfExps exps * evalGF2Poly q_xn1 :=
      eq_sub_of_add_eq' h_rem_poly
    rw [hr_eq]
    exact dvd_sub (EuclideanDomain.gcd_dvd_right _ _)
      ((EuclideanDomain.gcd_dvd_left _ _).mul_right _)
  have hG_dvd_g : G ∣ g := by
    rw [← h_bez_poly]
    exact dvd_add ((EuclideanDomain.gcd_dvd_left _ _).mul_left _) (hG_dvd_r.mul_left _)
  have hg_dvd_G : g ∣ G := EuclideanDomain.dvd_gcd hgdvd_a hgdvd_n
  have hG_deg : G.natDegree = d := by
    rw [← hg_deg]
    exact le_antisymm (Polynomial.natDegree_le_of_dvd hG_dvd_g hg_mon.ne_zero)
      (Polynomial.natDegree_le_of_dvd hg_dvd_G hG_ne)
  refine ⟨isCSSPair_ubHX_ubHZ n (polyOfExps exps) ℓ, ?_, hreg.1, hreg.2⟩
  rw [ubDim_eq_two_mul_natDegree_gcd, hG_deg]

private lemma table1_dvd_of_gf2ExpsMul (a : (ZMod 2)[X]) (exps : List ℕ) (m q_m d n : ℕ)
    (ha_eq : a = polyOfExps exps) (hdiv : gf2ExpsMul exps q_m = 2 ^ m ^^^ 1) (hmn : m * d = n) :
    a ∣ (X ^ n - 1 : (ZMod 2)[X]) := by
  subst ha_eq
  have hdvd_m : polyOfExps exps ∣ (X ^ m - 1 : (ZMod 2)[X]) := by
    refine ⟨evalGF2Poly q_m, ?_⟩
    have hev := congrArg evalGF2Poly hdiv
    rw [evalGF2Poly_gf2ExpsMul, evalGF2Poly_xor, evalGF2Poly_two_pow, evalGF2Poly_one] at hev
    rw [sub_eq_add_neg, zmod2_poly_neg_one_eq_one, hev]
  rw [← hmn]
  exact hdvd_m.trans (dvd_X_pow_mul_sub_one_zmod2 m d)

/-- Table I, Row 7 generator polynomial $a(x) = x^4 + x^3 + x + 1 \in \mathbb{F}_2[x]$ generating
the $[[132, 8, 8]]$ Univariate Bicycle code ($n = 66$, $\ell = 3$, $w = 8$, line 765). -/
def table1Poly132 : (ZMod 2)[X] := X ^ 4 + X ^ 3 + X + 1

/-- `table1Poly132` is monic of degree $4$. -/
theorem monic_and_natDegree_table1Poly132 :
    table1Poly132.Monic ∧ table1Poly132.natDegree = 4 := by
  rw [show table1Poly132 = polyOfExps (4 :: [3, 1, 0]) by
    simp [table1Poly132, polyOfExps, add_assoc]]
  exact monic_and_natDegree_polyOfExps 4 [3, 1, 0] (by decide) (by decide)

/-- `table1Poly132` divides $x^{66} - 1$ over $\mathbb{F}_2$. -/
theorem table1Poly132_dvd_X_pow_66_sub_one :
    table1Poly132 ∣ (X ^ 66 - 1 : (ZMod 2)[X]) :=
  table1_dvd_of_gf2ExpsMul table1Poly132 [4, 3, 1, 0] 6 7 11 66
    (by simp [table1Poly132, polyOfExps, add_assoc]) (by decide) (by decide)

/-- **Table I Row 7 Verification (`[[132, 8, 8]]`, line 765)**:
For $a(x) = x^4 + x^3 + x + 1$, $n = 66$ ($2n = 132$), and $\ell = 3$, the Univariate Bicycle code
matrices form a valid CSS pair on $132$ physical qubits with exact logical dimension $k = 8$. -/
theorem ubDim_table1_132_8 :
    IsCSSPair (ubHX 66 table1Poly132 3) (ubHZ 66 table1Poly132 3) ∧
      cssDim (ubHX 66 table1Poly132 3) (ubHZ 66 table1Poly132 3) = 8 := by
  obtain ⟨hmon, hdeg⟩ := monic_and_natDegree_table1Poly132
  refine ⟨isCSSPair_ubHX_ubHZ 66 table1Poly132 3, ?_⟩
  rw [ubDim_of_monic_dvd_X_pow_sub_one hmon table1Poly132_dvd_X_pow_66_sub_one 3, hdeg]

/-- Table I, Row 8 generator polynomial $a(x) = x^8 + x^7 + x + 1 \in \mathbb{F}_2[x]$ generating
the $[[140, 16, 8]]$ Univariate Bicycle code ($n = 70$, $\ell = 2$, $w = 8$, line 767). -/
def table1Poly140 : (ZMod 2)[X] := X ^ 8 + X ^ 7 + X + 1

/-- `table1Poly140` is monic of degree $8$. -/
theorem monic_and_natDegree_table1Poly140 :
    table1Poly140.Monic ∧ table1Poly140.natDegree = 8 := by
  rw [show table1Poly140 = polyOfExps (8 :: [7, 1, 0]) by
    simp [table1Poly140, polyOfExps, add_assoc]]
  exact monic_and_natDegree_polyOfExps 8 [7, 1, 0] (by decide) (by decide)

/-- `table1Poly140` divides $x^{70} - 1$ over $\mathbb{F}_2$. -/
theorem table1Poly140_dvd_X_pow_70_sub_one :
    table1Poly140 ∣ (X ^ 70 - 1 : (ZMod 2)[X]) :=
  table1_dvd_of_gf2ExpsMul table1Poly140 [8, 7, 1, 0] 14 127 5 70
    (by simp [table1Poly140, polyOfExps, add_assoc]) (by decide) (by decide)

/-- **Table I Row 8 Verification (`[[140, 16, 8]]`, line 767)**:
For $a(x) = x^8 + x^7 + x + 1$, $n = 70$ ($2n = 140$), and $\ell = 2$, the Univariate Bicycle code
matrices form a valid CSS pair on $140$ physical qubits with exact logical dimension $k = 16$. -/
theorem ubDim_table1_140_16 :
    IsCSSPair (ubHX 70 table1Poly140 2) (ubHZ 70 table1Poly140 2) ∧
      cssDim (ubHX 70 table1Poly140 2) (ubHZ 70 table1Poly140 2) = 16 := by
  obtain ⟨hmon, hdeg⟩ := monic_and_natDegree_table1Poly140
  refine ⟨isCSSPair_ubHX_ubHZ 70 table1Poly140 2, ?_⟩
  rw [ubDim_of_monic_dvd_X_pow_sub_one hmon table1Poly140_dvd_X_pow_70_sub_one 2, hdeg]

/-- Table I, Row 15 generator polynomial $a(x) = x^6 + x^5 + x + 1 \in \mathbb{F}_2[x]$ generating
the $[[180, 12, \ge 8]]$ Univariate Bicycle code ($n = 90$, $\ell = 5$, $w = 8$, line 787). -/
def table1Poly180w8k12 : (ZMod 2)[X] := X ^ 6 + X ^ 5 + X + 1

/-- `table1Poly180w8k12` is monic of degree $6$. -/
theorem monic_and_natDegree_table1Poly180w8k12 :
    table1Poly180w8k12.Monic ∧ table1Poly180w8k12.natDegree = 6 := by
  rw [show table1Poly180w8k12 = polyOfExps (6 :: [5, 1, 0]) by
    simp [table1Poly180w8k12, polyOfExps, add_assoc]]
  exact monic_and_natDegree_polyOfExps 6 [5, 1, 0] (by decide) (by decide)

/-- `table1Poly180w8k12` divides $x^{90} - 1$ over $\mathbb{F}_2$. -/
theorem table1Poly180w8k12_dvd_X_pow_90_sub_one :
    table1Poly180w8k12 ∣ (X ^ 90 - 1 : (ZMod 2)[X]) :=
  table1_dvd_of_gf2ExpsMul table1Poly180w8k12 [6, 5, 1, 0] 10 31 9 90
    (by simp [table1Poly180w8k12, polyOfExps, add_assoc]) (by decide) (by decide)

/-- **Table I Row 15 Verification (`[[180, 12, \ge 8]]`, line 787)**:
For $a(x) = x^6 + x^5 + x + 1$, $n = 90$ ($2n = 180$), and $\ell = 5$, the Univariate Bicycle code
matrices form a valid CSS pair on $180$ physical qubits with exact logical dimension $k = 12$. -/
theorem ubDim_table1_180_12 :
    IsCSSPair (ubHX 90 table1Poly180w8k12 5) (ubHZ 90 table1Poly180w8k12 5) ∧
      cssDim (ubHX 90 table1Poly180w8k12 5) (ubHZ 90 table1Poly180w8k12 5) = 12 := by
  obtain ⟨hmon, hdeg⟩ := monic_and_natDegree_table1Poly180w8k12
  refine ⟨isCSSPair_ubHX_ubHZ 90 table1Poly180w8k12 5, ?_⟩
  rw [ubDim_of_monic_dvd_X_pow_sub_one hmon table1Poly180w8k12_dvd_X_pow_90_sub_one 5, hdeg]

/-- Table I, Row 16 generator polynomial $a(x) = x^7 + x^3 + x + 1 \in \mathbb{F}_2[x]$ generating
the $[[180, 14, \ge 8]]$ Univariate Bicycle code ($n = 90$, $\ell = 2$, $w = 8$, line 789). -/
def table1Poly180w8k14 : (ZMod 2)[X] := X ^ 7 + X ^ 3 + X + 1

/-- `table1Poly180w8k14` is monic of degree $7$. -/
theorem monic_and_natDegree_table1Poly180w8k14 :
    table1Poly180w8k14.Monic ∧ table1Poly180w8k14.natDegree = 7 := by
  rw [show table1Poly180w8k14 = polyOfExps (7 :: [3, 1, 0]) by
    simp [table1Poly180w8k14, polyOfExps, add_assoc]]
  exact monic_and_natDegree_polyOfExps 7 [3, 1, 0] (by decide) (by decide)

/-- `table1Poly180w8k14` divides $x^{90} - 1$ over $\mathbb{F}_2$. -/
theorem table1Poly180w8k14_dvd_X_pow_90_sub_one :
    table1Poly180w8k14 ∣ (X ^ 90 - 1 : (ZMod 2)[X]) :=
  table1_dvd_of_gf2ExpsMul table1Poly180w8k14 [7, 3, 1, 0] 15 279 6 90
    (by simp [table1Poly180w8k14, polyOfExps, add_assoc]) (by decide) (by decide)

/-- **Table I Row 16 Verification (`[[180, 14, \ge 8]]`, line 789)**:
For $a(x) = x^7 + x^3 + x + 1$, $n = 90$ ($2n = 180$), and $\ell = 2$, the Univariate Bicycle code
matrices form a valid CSS pair on $180$ physical qubits with exact logical dimension $k = 14$. -/
theorem ubDim_table1_180_14 :
    IsCSSPair (ubHX 90 table1Poly180w8k14 2) (ubHZ 90 table1Poly180w8k14 2) ∧
      cssDim (ubHX 90 table1Poly180w8k14 2) (ubHZ 90 table1Poly180w8k14 2) = 14 := by
  obtain ⟨hmon, hdeg⟩ := monic_and_natDegree_table1Poly180w8k14
  refine ⟨isCSSPair_ubHX_ubHZ 90 table1Poly180w8k14 2, ?_⟩
  rw [ubDim_of_monic_dvd_X_pow_sub_one hmon table1Poly180w8k14_dvd_X_pow_90_sub_one 2, hdeg]

/-- Table I, Row 17 generator polynomial $a(x) = x^8 + x^6 + 1 \in \mathbb{F}_2[x]$ generating
the $[[180, 16, \ge 8]]$ weight-6 Univariate Bicycle code ($n = 90$, $\ell = 9$, $w = 6$,
line 791). -/
def table1Poly180w6k16 : (ZMod 2)[X] := X ^ 8 + X ^ 6 + 1

/-- `table1Poly180w6k16` is monic of degree $8$. -/
theorem monic_and_natDegree_table1Poly180w6k16 :
    table1Poly180w6k16.Monic ∧ table1Poly180w6k16.natDegree = 8 := by
  rw [show table1Poly180w6k16 = polyOfExps (8 :: [6, 0]) by
    simp [table1Poly180w6k16, polyOfExps, add_assoc]]
  exact monic_and_natDegree_polyOfExps 8 [6, 0] (by decide) (by decide)

/-- `table1Poly180w6k16` divides $x^{90} - 1$ over $\mathbb{F}_2$. -/
theorem table1Poly180w6k16_dvd_X_pow_90_sub_one :
    table1Poly180w6k16 ∣ (X ^ 90 - 1 : (ZMod 2)[X]) :=
  table1_dvd_of_gf2ExpsMul table1Poly180w6k16 [8, 6, 0] 30 5574977 3 90
    (by simp [table1Poly180w6k16, polyOfExps, add_assoc]) (by decide) (by decide)

/-- **Table I Row 17 Verification (`[[180, 16, \ge 8]]`, line 791)**:
For $a(x) = x^8 + x^6 + 1$, $n = 90$ ($2n = 180$), and $\ell = 9$, the Univariate Bicycle code
matrices form a valid CSS pair on $180$ physical qubits with exact logical dimension $k = 16$. -/
theorem ubDim_table1_180_16 :
    IsCSSPair (ubHX 90 table1Poly180w6k16 9) (ubHZ 90 table1Poly180w6k16 9) ∧
      cssDim (ubHX 90 table1Poly180w6k16 9) (ubHZ 90 table1Poly180w6k16 9) = 16 := by
  obtain ⟨hmon, hdeg⟩ := monic_and_natDegree_table1Poly180w6k16
  refine ⟨isCSSPair_ubHX_ubHZ 90 table1Poly180w6k16 9, ?_⟩
  rw [ubDim_of_monic_dvd_X_pow_sub_one hmon table1Poly180w6k16_dvd_X_pow_90_sub_one 9, hdeg]

/-- **Table I Row 7 Check-Regularity (`[[132, 8, 8]]`, $w = 8$, line 765)**. -/
theorem isCheckRegular_table1_132_8 :
    IsCheckRegular (ubHX 66 table1Poly132 3) 8 ∧
      IsCheckRegular (ubHZ 66 table1Poly132 3) 8 :=
  ubCode_checkRegular_spec table1Poly132 [4, 3, 1, 0] 8 3
    (by simp [table1Poly132, polyOfExps, add_assoc]) (by decide) (by decide) (by decide) (by decide)

/-- **Table I Row 8 Check-Regularity (`[[140, 16, 8]]`, $w = 8$, line 767)**. -/
theorem isCheckRegular_table1_140_16 :
    IsCheckRegular (ubHX 70 table1Poly140 2) 8 ∧
      IsCheckRegular (ubHZ 70 table1Poly140 2) 8 :=
  ubCode_checkRegular_spec table1Poly140 [8, 7, 1, 0] 8 2
    (by simp [table1Poly140, polyOfExps, add_assoc]) (by decide) (by decide) (by decide) (by decide)

/-- **Table I Row 15 Check-Regularity (`[[180, 12, \ge 8]]`, $w = 8$, line 787)**. -/
theorem isCheckRegular_table1_180_12 :
    IsCheckRegular (ubHX 90 table1Poly180w8k12 5) 8 ∧
      IsCheckRegular (ubHZ 90 table1Poly180w8k12 5) 8 :=
  ubCode_checkRegular_spec table1Poly180w8k12 [6, 5, 1, 0] 8 5
    (by simp [table1Poly180w8k12, polyOfExps, add_assoc])
    (by decide) (by decide) (by decide) (by decide)

/-- **Table I Row 16 Check-Regularity (`[[180, 14, \ge 8]]`, $w = 8$, line 789)**. -/
theorem isCheckRegular_table1_180_14 :
    IsCheckRegular (ubHX 90 table1Poly180w8k14 2) 8 ∧
      IsCheckRegular (ubHZ 90 table1Poly180w8k14 2) 8 :=
  ubCode_checkRegular_spec table1Poly180w8k14 [7, 3, 1, 0] 8 2
    (by simp [table1Poly180w8k14, polyOfExps, add_assoc])
    (by decide) (by decide) (by decide) (by decide)

/-- **Table I Row 17 Check-Regularity (`[[180, 16, \ge 8]]`, $w = 6$, line 791)**. -/
theorem isCheckRegular_table1_180_16 :
    IsCheckRegular (ubHX 90 table1Poly180w6k16 9) 6 ∧
      IsCheckRegular (ubHZ 90 table1Poly180w6k16 9) 6 :=
  ubCode_checkRegular_spec table1Poly180w6k16 [8, 6, 0] 6 9
    (by simp [table1Poly180w6k16, polyOfExps, add_assoc])
    (by decide) (by decide) (by decide) (by decide)

/-- Table I, Row 1 (`[[124, 12, \ge 10]]`, $n = 62$, $\ell = 2$, $w = 8$, line 750). -/
def table1Poly124k12 : (ZMod 2)[X] := X ^ 6 + X ^ 3 + X ^ 2 + 1

/-- **Table I Row 1 Verification (`[[124, 12, \ge 10]]`, line 750)**: CSS, $k = 12$, $w = 8$. -/
theorem ubCode_table1_124_12 :
    IsCSSPair (ubHX 62 table1Poly124k12 2) (ubHZ 62 table1Poly124k12 2) ∧
      cssDim (ubHX 62 table1Poly124k12 2) (ubHZ 62 table1Poly124k12 2) = 12 ∧
      IsCheckRegular (ubHX 62 table1Poly124k12 2) 8 ∧
      IsCheckRegular (ubHZ 62 table1Poly124k12 2) 8 :=
  ubCode_dvd_full table1Poly124k12 6 [3, 2, 0] 31 40094429 8 2
    (by simp [table1Poly124k12, polyOfExps, add_assoc])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Table I, Row 2 (`[[124, 14, \le 10]]`, $n = 62$, $\ell = 3$, $w = 8$, line 753). -/
def table1Poly124k14 : (ZMod 2)[X] := X ^ 7 + X ^ 4 + X + 1

/-- **Table I Row 2 Verification (`[[124, 14, \le 10]]`, line 753)**: CSS, $k = 14$, $w = 8$. -/
theorem ubCode_table1_124_14 :
    IsCSSPair (ubHX 62 table1Poly124k14 3) (ubHZ 62 table1Poly124k14 3) ∧
      cssDim (ubHX 62 table1Poly124k14 3) (ubHZ 62 table1Poly124k14 3) = 14 ∧
      IsCheckRegular (ubHX 62 table1Poly124k14 3) 8 ∧
      IsCheckRegular (ubHZ 62 table1Poly124k14 3) 8 :=
  ubCode_dvd_full table1Poly124k14 7 [4, 1, 0] 62 40900082335048495 8 3
    (by simp [table1Poly124k14, polyOfExps, add_assoc])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Table I, Row 3 (`[[126, 14, \le 10]]`, $n = 63$, $\ell = 3$, $w = 8$, line 755). -/
def table1Poly126w8k14 : (ZMod 2)[X] := X ^ 9 + X ^ 3 + X ^ 2 + 1

/-- **Table I Row 3 Verification (`[[126, 14, \le 10]]`, line 755)**: CSS, $k = 14$, $w = 8$. -/
theorem ubCode_table1_126_14 :
    IsCSSPair (ubHX 63 table1Poly126w8k14 3) (ubHZ 63 table1Poly126w8k14 3) ∧
      cssDim (ubHX 63 table1Poly126w8k14 3) (ubHZ 63 table1Poly126w8k14 3) = 14 ∧
      IsCheckRegular (ubHX 63 table1Poly126w8k14 3) 8 ∧
      IsCheckRegular (ubHZ 63 table1Poly126w8k14 3) 8 :=
  ubCode_gcd_full table1Poly126w8k14 [9, 3, 2, 0] 7 [5, 3, 0] 63 5 92096460200763113
    18477347359114807 338 [0] [1] 8 3 (by simp [table1Poly126w8k14, polyOfExps, add_assoc])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Table I, Row 4 (`[[126, 12, 10]]`, $n = 63$, $\ell = 4$, $w = 8$, line 759). -/
def table1Poly126w8k12l4 : (ZMod 2)[X] := X ^ 6 + X ^ 5 + X ^ 2 + 1

/-- **Table I Row 4 Verification (`[[126, 12, 10]]`, line 759)**: CSS, $k = 12$, $w = 8$. -/
theorem ubCode_table1_126_12_l4 :
    IsCSSPair (ubHX 63 table1Poly126w8k12l4 4) (ubHZ 63 table1Poly126w8k12l4 4) ∧
      cssDim (ubHX 63 table1Poly126w8k12l4 4) (ubHZ 63 table1Poly126w8k12l4 4) = 12 ∧
      IsCheckRegular (ubHX 63 table1Poly126w8k12l4 4) 8 ∧
      IsCheckRegular (ubHZ 63 table1Poly126w8k12l4 4) 8 :=
  ubCode_dvd_full table1Poly126w8k12l4 6 [5, 2, 0] 21 63285 8 4
    (by simp [table1Poly126w8k12l4, polyOfExps, add_assoc])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Table I, Row 5 (`[[126, 12, \le 10]]`, $n = 63$, $\ell = 2$, $w = 8$, line 761). -/
def table1Poly126w8k12l2 : (ZMod 2)[X] := X ^ 16 + X ^ 12 + X + 1

/-- **Table I Row 5 Verification (`[[126, 12, \le 10]]`, line 761)**: CSS, $k = 12$, $w = 8$. -/
theorem ubCode_table1_126_12_l2 :
    IsCSSPair (ubHX 63 table1Poly126w8k12l2 2) (ubHZ 63 table1Poly126w8k12l2 2) ∧
      cssDim (ubHX 63 table1Poly126w8k12l2 2) (ubHZ 63 table1Poly126w8k12l2 2) = 12 ∧
      IsCheckRegular (ubHX 63 table1Poly126w8k12l2 2) 8 ∧
      IsCheckRegular (ubHZ 63 table1Poly126w8k12l2 2) 8 :=
  ubCode_gcd_full table1Poly126w8k12l2 [16, 12, 1, 0] 6 [4, 1, 0] 21 1329 44271
    150122143654156 8981 [6, 5, 4, 2, 1] [9, 8, 7, 5, 3, 2, 0] 8 2
    (by simp [table1Poly126w8k12l2, polyOfExps, add_assoc])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Table I, Row 6 (`[[126, 12, 8]]`, $n = 63$, $\ell = 3$, $w = 6$, line 763). -/
def table1Poly126w6k12 : (ZMod 2)[X] := X ^ 6 + X + 1

/-- **Table I Row 6 Verification (`[[126, 12, 8]]`, line 763)**: CSS, $k = 12$, $w = 6$. -/
theorem ubCode_table1_126_12_w6 :
    IsCSSPair (ubHX 63 table1Poly126w6k12 3) (ubHZ 63 table1Poly126w6k12 3) ∧
      cssDim (ubHX 63 table1Poly126w6k12 3) (ubHZ 63 table1Poly126w6k12 3) = 12 ∧
      IsCheckRegular (ubHX 63 table1Poly126w6k12 3) 6 ∧
      IsCheckRegular (ubHZ 63 table1Poly126w6k12 3) 6 :=
  ubCode_dvd_full table1Poly126w6k12 6 [1, 0] 63 151054908502416063 6 3
    (by simp [table1Poly126w6k12, polyOfExps, add_assoc])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Table I, Row 9 (`[[144, 14, 8]]`, $n = 72$, $\ell = 2$, $w = 8$, line 770). -/
def table1Poly144 : (ZMod 2)[X] := X ^ 7 + X ^ 4 + X ^ 3 + 1

/-- **Table I Row 9 Verification (`[[144, 14, 8]]`, line 770)**: CSS, $k = 14$, $w = 8$. -/
theorem ubCode_table1_144_14 :
    IsCSSPair (ubHX 72 table1Poly144 2) (ubHZ 72 table1Poly144 2) ∧
      cssDim (ubHX 72 table1Poly144 2) (ubHZ 72 table1Poly144 2) = 14 ∧
      IsCheckRegular (ubHX 72 table1Poly144 2) 8 ∧
      IsCheckRegular (ubHZ 72 table1Poly144 2) 8 :=
  ubCode_dvd_full table1Poly144 7 [4, 3, 0] 24 159705 8 2
    (by simp [table1Poly144, polyOfExps, add_assoc])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Table I, Row 10 (`[[146, 20, 8]]`, $n = 73$, $\ell = 4$, $w = 8$, line 772). -/
def table1Poly146a : (ZMod 2)[X] := X ^ 10 + X ^ 9 + X ^ 2 + 1

/-- **Table I Row 10 Verification (`[[146, 20, 8]]`, line 772)**: CSS, $k = 20$, $w = 8$. -/
theorem ubCode_table1_146_20a :
    IsCSSPair (ubHX 73 table1Poly146a 4) (ubHZ 73 table1Poly146a 4) ∧
      cssDim (ubHX 73 table1Poly146a 4) (ubHZ 73 table1Poly146a 4) = 20 ∧
      IsCheckRegular (ubHX 73 table1Poly146a 4) 8 ∧
      IsCheckRegular (ubHZ 73 table1Poly146a 4) 8 :=
  ubCode_dvd_full table1Poly146a 10 [9, 2, 0] 73 18410503479227790165 8 4
    (by simp [table1Poly146a, polyOfExps, add_assoc])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Table I, Row 11 (`[[146, 20, 8]]`, $n = 73$, $\ell = 4$, $w = 8$, line 775). -/
def table1Poly146b : (ZMod 2)[X] := X ^ 10 + X ^ 8 + X + 1

/-- **Table I Row 11 Verification (`[[146, 20, 8]]`, line 775)**: CSS, $k = 20$, $w = 8$. -/
theorem ubCode_table1_146_20b :
    IsCSSPair (ubHX 73 table1Poly146b 4) (ubHZ 73 table1Poly146b 4) ∧
      cssDim (ubHX 73 table1Poly146b 4) (ubHZ 73 table1Poly146b 4) = 20 ∧
      IsCheckRegular (ubHX 73 table1Poly146b 4) 8 ∧
      IsCheckRegular (ubHZ 73 table1Poly146b 4) 8 :=
  ubCode_dvd_full table1Poly146b 10 [8, 1, 0] 73 12307474600467169023 8 4
    (by simp [table1Poly146b, polyOfExps, add_assoc])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Table I, Row 12 (`[[168, 16, \ge 8]]`, $n = 84$, $\ell = 2$, $w = 8$, line 781). -/
def table1Poly168k16 : (ZMod 2)[X] := X ^ 8 + X ^ 7 + X ^ 5 + 1

/-- **Table I Row 12 Verification (`[[168, 16, \ge 8]]`, line 781)**: CSS, $k = 16$, $w = 8$. -/
theorem ubCode_table1_168_16 :
    IsCSSPair (ubHX 84 table1Poly168k16 2) (ubHZ 84 table1Poly168k16 2) ∧
      cssDim (ubHX 84 table1Poly168k16 2) (ubHZ 84 table1Poly168k16 2) = 16 ∧
      IsCheckRegular (ubHX 84 table1Poly168k16 2) 8 ∧
      IsCheckRegular (ubHZ 84 table1Poly168k16 2) 8 :=
  ubCode_dvd_full table1Poly168k16 8 [7, 5, 0] 42 31337727393 8 2
    (by simp [table1Poly168k16, polyOfExps, add_assoc])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Table I, Row 13 (`[[168, 18, \ge 8]]`, $n = 84$, $\ell = 2$, $w = 8$, line 783). -/
def table1Poly168k18 : (ZMod 2)[X] := X ^ 9 + X ^ 4 + X + 1

/-- **Table I Row 13 Verification (`[[168, 18, \ge 8]]`, line 783)**: CSS, $k = 18$, $w = 8$. -/
theorem ubCode_table1_168_18 :
    IsCSSPair (ubHX 84 table1Poly168k18 2) (ubHZ 84 table1Poly168k18 2) ∧
      cssDim (ubHX 84 table1Poly168k18 2) (ubHZ 84 table1Poly168k18 2) = 18 ∧
      IsCheckRegular (ubHX 84 table1Poly168k18 2) 8 ∧
      IsCheckRegular (ubHZ 84 table1Poly168k18 2) 8 :=
  ubCode_dvd_full table1Poly168k18 9 [4, 1, 0] 84 39219641240138414236591 8 2
    (by simp [table1Poly168k18, polyOfExps, add_assoc])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Table I, Row 14 (`[[178, 24, \ge 8]]`, $n = 89$, $\ell = 2$, $w = 8$, line 785). -/
def table1Poly178 : (ZMod 2)[X] := X ^ 12 + X ^ 10 + X ^ 9 + 1

/-- **Table I Row 14 Verification (`[[178, 24, \ge 8]]`, line 785)**: CSS, $k = 24$, $w = 8$. -/
theorem ubCode_table1_178_24 :
    IsCSSPair (ubHX 89 table1Poly178 2) (ubHZ 89 table1Poly178 2) ∧
      cssDim (ubHX 89 table1Poly178 2) (ubHZ 89 table1Poly178 2) = 24 ∧
      IsCheckRegular (ubHX 89 table1Poly178 2) 8 ∧
      IsCheckRegular (ubHZ 89 table1Poly178 2) 8 :=
  ubCode_dvd_full table1Poly178 12 [10, 9, 0] 89 218973468934787600487937 8 2
    (by simp [table1Poly178, polyOfExps, add_assoc])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Table I, Row 18 (`[[312, 14, \le 13]]`, $n = 156$, $\ell = 2$, $w = 8$, line 793). -/
def table1Poly312 : (ZMod 2)[X] := X ^ 19 + X ^ 6 + X + 1

/-- **Table I Row 18 Verification (`[[312, 14, \le 13]]`, line 793)**: CSS, $k = 14$, $w = 8$. -/
theorem ubCode_table1_312_14 :
    IsCSSPair (ubHX 156 table1Poly312 2) (ubHZ 156 table1Poly312 2) ∧
      cssDim (ubHX 156 table1Poly312 2) (ubHZ 156 table1Poly312 2) = 14 ∧
      IsCheckRegular (ubHX 156 table1Poly312 2) 8 ∧
      IsCheckRegular (ubHZ 156 table1Poly312 2) 8 :=
  ubCode_gcd_full table1Poly312 [19, 6, 1, 0] 7 [6, 1, 0] 12 8065 63
    174246839032099658013391114593757697317744 94609
    [8, 7, 6, 5, 4, 2] [11, 10, 8, 7, 5, 3, 2, 1, 0] 8 2
    (by simp [table1Poly312, polyOfExps, add_assoc])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)

/-- Table I, Row 19 (`[[560, 24, \le 8]]`, $n = 280$, $\ell = 2$, actual $w = 6$, line 795). -/
def table1Poly560 : (ZMod 2)[X] := X ^ 12 + X ^ 4 + 1

/-- **Table I Row 19 Verification (`[[560, 24, \le 8]]`, line 795)**: CSS, $k = 24$, actual
check weight $w = 6$ (rather than printed $8$). -/
theorem ubCode_table1_560_24 :
    IsCSSPair (ubHX 280 table1Poly560 2) (ubHZ 280 table1Poly560 2) ∧
      cssDim (ubHX 280 table1Poly560 2) (ubHZ 280 table1Poly560 2) = 24 ∧
      IsCheckRegular (ubHX 280 table1Poly560 2) 6 ∧
      IsCheckRegular (ubHZ 280 table1Poly560 2) 6 :=
  ubCode_dvd_full table1Poly560 12 [4, 0] 28 65809 6 2
    (by simp [table1Poly560, polyOfExps, add_assoc])
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Table I Row 19 (`[[560, 24, \le 8]]`, line 795) is not $8$-check-regular because its actual
check weight is $6$. -/
theorem not_isCheckRegular_table1_560_8 :
    ¬ IsCheckRegular (ubHX 280 table1Poly560 2) 8 := by
  intro h8
  have h6 := ubCode_table1_560_24.2.2.1 0
  have h8' := h8 0
  omega

end TableICodesAndNoise

end Papers.arxiv_2511_02951
