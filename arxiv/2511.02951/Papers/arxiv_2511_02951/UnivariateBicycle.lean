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

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Field.ZMod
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
- **Hamming Weight Preservation and Check-Regularity** (Section IV, lines 671–675):
  - `Papers.arxiv_2511_02951.polyHammingWeight`: polynomial Hamming weight $w_H(a) =
    |\mathrm{supp}(a)|$.
  - `Papers.arxiv_2511_02951.support_pow_two_pow_zmod2`,
    `Papers.arxiv_2511_02951.polyHammingWeight_pow_two_pow`: $b(x) = a(x)^{2^\ell}$ preserves the
    Hamming weight of $a(x)$ in $\mathbb{F}_2[x]$ ($w_H(a^{2^\ell}) = w_H(a)$).
  - `Papers.arxiv_2511_02951.hammingNorm_row_circulant`,
    `Papers.arxiv_2511_02951.hammingNorm_row_transpose_circulant`,
    `Papers.arxiv_2511_02951.hammingNorm_row_gbHX`,
    `Papers.arxiv_2511_02951.hammingNorm_row_gbHZ`,
    `Papers.arxiv_2511_02951.isCheckRegular_gbHX_circulant`,
    `Papers.arxiv_2511_02951.isCheckRegular_gbHZ_circulant`: every row of $H_X = [A, B]$ and
    $H_Z = [B^{\mathsf{T}}, A^{\mathsf{T}}]$ has weight $w = w_H(u) + w_H(v) = 2 w_H(a)$ when
    $w_H(v) = w_H(u)$.
- **Univariate Bicycle (UB) Code Construction and Dimension Theorem** (Section IV, lines 671–676,
  Algorithm 3 `\label{alg:UB-search}`):
  - `Papers.arxiv_2511_02951.ubPolyB`, `Papers.arxiv_2511_02951.ubPolyBMod`,
    `Papers.arxiv_2511_02951.ubMatrixA`, `Papers.arxiv_2511_02951.ubMatrixB`,
    `Papers.arxiv_2511_02951.ubHX`, `Papers.arxiv_2511_02951.ubHZ`: UB code matrices with
    $b(x) = a(x)^{2^\ell}$ and $B = A^{2^\ell}$ (`ubMatrixB_eq_pow`).
  - `Papers.arxiv_2511_02951.isCSSPair_ubHX_ubHZ`: CSS orthogonality of UB codes over
    $\mathbb{F}_2$.
  - `Papers.arxiv_2511_02951.natDegree_gbGcdPoly_ub`,
    `Papers.arxiv_2511_02951.ubDim_eq_two_mul_natDegree_gcd`,
    `Papers.arxiv_2511_02951.ubDim_indep_of_exponent`,
    `Papers.arxiv_2511_02951.ubDim_of_monic_dvd_X_pow_sub_one`: if
    $g(x) = \gcd(a(x), x^n - 1)$ has degree $k$, then $\mathrm{UB}(n, a, \ell)$ has dimension
    $2k$ for every $\ell \in \mathbb{N}$.
  - `Papers.arxiv_2511_02951.ubSearchCandidateCount`,
    `Papers.arxiv_2511_02951.gbSearchCandidateCount`,
    `Papers.arxiv_2511_02951.gbSearchCandidateCount_eq_sq`: search-space reduction from
    $\binom{n}{w/2}^2 = \mathcal{O}(n^w)$ in general GB codes to $\binom{n}{w/2} =
    \mathcal{O}(n^{w/2})$ in UB codes.
- **Table I Concrete UB Code Parameters and Section V.C Noise Model** (Table I
  `\label{tab:poly-params}`, Section V.C):
  - `Papers.arxiv_2511_02951.table1Poly132`, `Papers.arxiv_2511_02951.table1Poly140`,
    `Papers.arxiv_2511_02951.table1Poly180w8k12`, `Papers.arxiv_2511_02951.table1Poly180w8k14`,
    `Papers.arxiv_2511_02951.table1Poly180w6k16` and their exact dimension and CSS theorems
    `ubDim_table1_132_8`, `ubDim_table1_140_16`, `ubDim_table1_180_12`, `ubDim_table1_180_14`,
    `ubDim_table1_180_16`.
  - `Papers.arxiv_2511_02951.depolarizingToXErrorProb`: $p = 2q/3$.

## Source correspondence

- `MAin_file.tex`:
  - Proposition 3 `\label{lem:Frobenius}` (lines 661–670): `frobenius_sum_pow_prime_pow`,
    `frobenius_fin_sum_pow`, `frobenius_binary_poly_pow`.
  - Section IV UB weight and dimension theory (lines 671–676): `polyHammingWeight`,
    `polyHammingWeight_pow_two_pow`, `hammingNorm_row_gbHX`, `hammingNorm_row_gbHZ`,
    `isCheckRegular_gbHX_circulant`, `isCheckRegular_gbHZ_circulant`, `ubHX`, `ubHZ`,
    `isCSSPair_ubHX_ubHZ`, `ubDim_eq_two_mul_natDegree_gcd`, `ubDim_indep_of_exponent`.
  - Algorithm 3 `\label{alg:UB-search}` & Complexity Analysis (lines 692–718):
    `ubPolyBMod`, `ubSearchFilter`, `ubSearchFilter_iff_one_lt_natDegree_gcd`,
    `ubSearchCandidateCount`, `gbSearchCandidateCount`, `gbSearchCandidateCount_eq_sq`.
  - Table I `\label{tab:poly-params}` (lines 739–805): `table1Poly132`, `ubDim_table1_132_8`,
    `table1Poly140`, `ubDim_table1_140_16`, `table1Poly180w8k12`, `ubDim_table1_180_12`,
    `table1Poly180w8k14`, `ubDim_table1_180_14`, `table1Poly180w6k16`, `ubDim_table1_180_16`.
  - Section V.C depolarizing noise relation (line 882): `depolarizingToXErrorProb`,
    `depolarizingToXErrorProb_mem_Ioo`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix Polynomial Finset
open scoped BigOperators Matrix

namespace Papers.arxiv_2511_02951

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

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

/-- **Proposition 3: Frobenius Identity** (`\label{lem:Frobenius}`, Eq. (8), lines 661–670):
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
  rw [sum_pow_char_pow 2 ℓ a.support (fun i ↦ (X : (ZMod 2)[X]) ^ i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← pow_mul]

end FrobeniusIdentity

/-! ### Section IV: Hamming Weight Preservation and Check-Regularity -/

section HammingWeightPreservation

/-- The Hamming weight $w_H(a) = |\mathrm{supp}(a)|$ (number of nonzero coefficients) of a
polynomial $a(x) \in R[X]$ (Section IV, lines 673–674). -/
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
By Proposition 3 (`\ref{lem:Frobenius}`), for any polynomial $a(x) \in (\mathrm{ZMod}\,2)[X]$ and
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
def ubPolyB [Semiring R] (a : R[X]) (ℓ : ℕ) : R[X] :=
  a ^ (2 ^ ℓ)

/-- Defining equation for `ubPolyB`. -/
theorem ubPolyB_def [Semiring R] (a : R[X]) (ℓ : ℕ) :
    ubPolyB a ℓ = a ^ (2 ^ ℓ) := rfl

/-- The reduced second polynomial component $b(x) = a(x)^{2^\ell} \bmod (x^n - 1)$ computed in
**Algorithm 3** (`\label{alg:UB-search}`, line 701; over $\mathbb{F}_2$, $x^n + 1 = x^n - 1$). -/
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

/-- Reducing $a(x)^{2^\ell}$ modulo $x^n - 1$ before forming the circulant matrix produces the
exact same matrix `ubMatrixB n a ℓ` (Algorithm 3, lines 701–702). -/
@[simp]
theorem polyCirculant_ubPolyBMod [CommRing R] [Nontrivial R] (n : ℕ) [NeZero n]
    (a : R[X]) (ℓ : ℕ) :
    polyCirculant n (ubPolyBMod n a ℓ) = ubMatrixB n a ℓ := by
  have hmon : (X ^ n - 1 : R[X]).Monic := by
    simpa [map_one] using Polynomial.monic_X_pow_sub_C (1 : R) (NeZero.ne n)
  have hlt : (ubPolyBMod n a ℓ).degree < (X ^ n - 1 : R[X]).degree :=
    Polynomial.degree_modByMonic_lt (a ^ (2 ^ ℓ)) hmon
  have hmod : (ubPolyBMod n a ℓ) %ₘ (X ^ n - 1) = ubPolyBMod n a ℓ :=
    (Polynomial.modByMonic_eq_self_iff hmon).mpr hlt
  rw [ubMatrixB, ubPolyB_def, polyCirculant_def, polyCirculant_def]
  congr 1
  ext i
  rw [polyToCirculantVec_def, polyToCirculantVec_def, hmod, ubPolyBMod]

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
(`\ref{prop1}`) the Univariate Bicycle code $\mathrm{UB}(n, a, \ell) = \mathrm{GB}(a, a^{2^\ell})$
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
by **Algorithm 3** (`\label{alg:UB-search}`, line 699). -/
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

/-! ### Section IV (Table I `\label{tab:poly-params}`) & Section V.C: Concrete UB Codes & Noise -/

section TableICodesAndNoise

/-- Marginal $X$-type physical error probability $p = 2q / 3$ corresponding to a symmetric
depolarizing channel where $X$, $Y$, and $Z$ errors occur with probability $q / 3$ each
(Section V.C, line 882). -/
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

/-- Table I, Row 7 generator polynomial $a(x) = x^4 + x^3 + x + 1 \in \mathbb{F}_2[x]$ generating
the $[[132, 8, 8]]$ Univariate Bicycle code ($n = 66$, $\ell = 3$, $w = 8$, line 765). -/
def table1Poly132 : (ZMod 2)[X] :=
  X ^ 4 + X ^ 3 + X + 1

/-- `table1Poly132` is monic of degree $4$. -/
theorem monic_and_natDegree_table1Poly132 :
    table1Poly132.Monic ∧ table1Poly132.natDegree = 4 := by
  refine monic_of_natDegree_eq_and_coeff_one ?_ ?_
  · unfold table1Poly132
    compute_degree!
  · unfold table1Poly132
    simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one]
    decide

/-- `table1Poly132` divides $x^{66} - 1$ over $\mathbb{F}_2$. -/
theorem table1Poly132_dvd_X_pow_66_sub_one :
    table1Poly132 ∣ (X ^ 66 - 1 : (ZMod 2)[X]) := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
  have h6 : table1Poly132 ∣ (X ^ 6 - 1 : (ZMod 2)[X]) := by
    refine ⟨X ^ 2 + X + 1, ?_⟩
    unfold table1Poly132
    calc (X ^ 6 - 1 : (ZMod 2)[X])
        = (X ^ 4 + X ^ 3 + X + 1) * (X ^ 2 + X + 1) -
            2 * (X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1) := by ring
      _ = (X ^ 4 + X ^ 3 + X + 1) * (X ^ 2 + X + 1) := by rw [h2, zero_mul, sub_zero]
  exact h6.trans (by simpa using dvd_X_pow_mul_sub_one_zmod2 6 11)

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
def table1Poly140 : (ZMod 2)[X] :=
  X ^ 8 + X ^ 7 + X + 1

/-- `table1Poly140` is monic of degree $8$. -/
theorem monic_and_natDegree_table1Poly140 :
    table1Poly140.Monic ∧ table1Poly140.natDegree = 8 := by
  refine monic_of_natDegree_eq_and_coeff_one ?_ ?_
  · unfold table1Poly140
    compute_degree!
  · unfold table1Poly140
    simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one]
    decide

/-- `table1Poly140` divides $x^{70} - 1$ over $\mathbb{F}_2$. -/
theorem table1Poly140_dvd_X_pow_70_sub_one :
    table1Poly140 ∣ (X ^ 70 - 1 : (ZMod 2)[X]) := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
  have h14 : table1Poly140 ∣ (X ^ 14 - 1 : (ZMod 2)[X]) := by
    refine ⟨X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1, ?_⟩
    unfold table1Poly140
    calc (X ^ 14 - 1 : (ZMod 2)[X])
        = (X ^ 8 + X ^ 7 + X + 1) * (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1) -
            2 * (X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 + X ^ 8 + X ^ 7 +
              X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1) := by ring
      _ = (X ^ 8 + X ^ 7 + X + 1) * (X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1) := by
          rw [h2, zero_mul, sub_zero]
  exact h14.trans (by simpa using dvd_X_pow_mul_sub_one_zmod2 14 5)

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
def table1Poly180w8k12 : (ZMod 2)[X] :=
  X ^ 6 + X ^ 5 + X + 1

/-- `table1Poly180w8k12` is monic of degree $6$. -/
theorem monic_and_natDegree_table1Poly180w8k12 :
    table1Poly180w8k12.Monic ∧ table1Poly180w8k12.natDegree = 6 := by
  refine monic_of_natDegree_eq_and_coeff_one ?_ ?_
  · unfold table1Poly180w8k12
    compute_degree!
  · unfold table1Poly180w8k12
    simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one]
    decide

/-- `table1Poly180w8k12` divides $x^{90} - 1$ over $\mathbb{F}_2$. -/
theorem table1Poly180w8k12_dvd_X_pow_90_sub_one :
    table1Poly180w8k12 ∣ (X ^ 90 - 1 : (ZMod 2)[X]) := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
  have h10 : table1Poly180w8k12 ∣ (X ^ 10 - 1 : (ZMod 2)[X]) := by
    refine ⟨X ^ 4 + X ^ 3 + X ^ 2 + X + 1, ?_⟩
    unfold table1Poly180w8k12
    calc (X ^ 10 - 1 : (ZMod 2)[X])
        = (X ^ 6 + X ^ 5 + X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) -
            2 * (X ^ 9 + X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1) := by ring
      _ = (X ^ 6 + X ^ 5 + X + 1) * (X ^ 4 + X ^ 3 + X ^ 2 + X + 1) := by
          rw [h2, zero_mul, sub_zero]
  exact h10.trans (by simpa using dvd_X_pow_mul_sub_one_zmod2 10 9)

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
def table1Poly180w8k14 : (ZMod 2)[X] :=
  X ^ 7 + X ^ 3 + X + 1

/-- `table1Poly180w8k14` is monic of degree $7$. -/
theorem monic_and_natDegree_table1Poly180w8k14 :
    table1Poly180w8k14.Monic ∧ table1Poly180w8k14.natDegree = 7 := by
  refine monic_of_natDegree_eq_and_coeff_one ?_ ?_
  · unfold table1Poly180w8k14
    compute_degree!
  · unfold table1Poly180w8k14
    simp only [coeff_add, coeff_X_pow, coeff_X, coeff_one]
    decide

/-- `table1Poly180w8k14` divides $x^{90} - 1$ over $\mathbb{F}_2$. -/
theorem table1Poly180w8k14_dvd_X_pow_90_sub_one :
    table1Poly180w8k14 ∣ (X ^ 90 - 1 : (ZMod 2)[X]) := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
  have h15 : table1Poly180w8k14 ∣ (X ^ 15 - 1 : (ZMod 2)[X]) := by
    refine ⟨X ^ 8 + X ^ 4 + X ^ 2 + X + 1, ?_⟩
    unfold table1Poly180w8k14
    calc (X ^ 15 - 1 : (ZMod 2)[X])
        = (X ^ 7 + X ^ 3 + X + 1) * (X ^ 8 + X ^ 4 + X ^ 2 + X + 1) -
            2 * (X ^ 11 + X ^ 9 + X ^ 8 + X ^ 7 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1) := by ring
      _ = (X ^ 7 + X ^ 3 + X + 1) * (X ^ 8 + X ^ 4 + X ^ 2 + X + 1) := by
          rw [h2, zero_mul, sub_zero]
  exact h15.trans (by simpa using dvd_X_pow_mul_sub_one_zmod2 15 6)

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
def table1Poly180w6k16 : (ZMod 2)[X] :=
  X ^ 8 + X ^ 6 + 1

/-- `table1Poly180w6k16` is monic of degree $8$. -/
theorem monic_and_natDegree_table1Poly180w6k16 :
    table1Poly180w6k16.Monic ∧ table1Poly180w6k16.natDegree = 8 := by
  refine monic_of_natDegree_eq_and_coeff_one ?_ ?_
  · unfold table1Poly180w6k16
    compute_degree!
  · unfold table1Poly180w6k16
    simp only [coeff_add, coeff_X_pow, coeff_one]
    decide

/-- `table1Poly180w6k16` divides $x^{90} - 1$ over $\mathbb{F}_2$. -/
theorem table1Poly180w6k16_dvd_X_pow_90_sub_one :
    table1Poly180w6k16 ∣ (X ^ 90 - 1 : (ZMod 2)[X]) := by
  have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
  have h30 : table1Poly180w6k16 ∣ (X ^ 30 - 1 : (ZMod 2)[X]) := by
    refine ⟨X ^ 22 + X ^ 20 + X ^ 18 + X ^ 16 + X ^ 12 + X ^ 8 + X ^ 6 + 1, ?_⟩
    unfold table1Poly180w6k16
    calc (X ^ 30 - 1 : (ZMod 2)[X])
        = (X ^ 8 + X ^ 6 + 1) *
            (X ^ 22 + X ^ 20 + X ^ 18 + X ^ 16 + X ^ 12 + X ^ 8 + X ^ 6 + 1) -
            2 * (X ^ 28 + X ^ 26 + X ^ 24 + X ^ 22 + X ^ 20 + X ^ 18 + X ^ 16 +
              X ^ 14 + X ^ 12 + X ^ 8 + X ^ 6 + 1) := by ring
      _ = (X ^ 8 + X ^ 6 + 1) *
            (X ^ 22 + X ^ 20 + X ^ 18 + X ^ 16 + X ^ 12 + X ^ 8 + X ^ 6 + 1) := by
          rw [h2, zero_mul, sub_zero]
  exact h30.trans (by simpa using dvd_X_pow_mul_sub_one_zmod2 30 3)

/-- **Table I Row 17 Verification (`[[180, 16, \ge 8]]`, line 791)**:
For $a(x) = x^8 + x^6 + 1$, $n = 90$ ($2n = 180$), and $\ell = 9$, the Univariate Bicycle code
matrices form a valid CSS pair on $180$ physical qubits with exact logical dimension $k = 16$. -/
theorem ubDim_table1_180_16 :
    IsCSSPair (ubHX 90 table1Poly180w6k16 9) (ubHZ 90 table1Poly180w6k16 9) ∧
      cssDim (ubHX 90 table1Poly180w6k16 9) (ubHZ 90 table1Poly180w6k16 9) = 16 := by
  obtain ⟨hmon, hdeg⟩ := monic_and_natDegree_table1Poly180w6k16
  refine ⟨isCSSPair_ubHX_ubHZ 90 table1Poly180w6k16 9, ?_⟩
  rw [ubDim_of_monic_dvd_X_pow_sub_one hmon table1Poly180w6k16_dvd_X_pow_90_sub_one 9, hdeg]

end TableICodesAndNoise

end Papers.arxiv_2511_02951
