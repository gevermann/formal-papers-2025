module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oren Dubin, Noam Oz, Noga Ron-Zewi,
   "Efficient Decoding of Double-Circulant and Wozencraft Codes From Square-Root Errors",
   arXiv:2507.13548, https://arxiv.org/abs/2507.13548, DOI:
   https://doi.org/10.1109/tit.2026.3689757. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_13548.Preliminaries

/-!
# From $t$-Circulant Codes to $t$-Weldon and Wozencraft Codes

This module formalizes Section 5.1 of Dubin–Oz–Ron-Zewi,
*Efficient Decoding of Double-circulant and Wozencraft Codes from Square-root Errors*
(`arXiv:2507.13548`), establishing the explicit distance- and decoding-preserving transformation
from $(t, d)$-balanced $t$-circulant codes of prime block parameter $k$ to $t$-Weldon codes of
block parameter $k - 1$ (and from double-circulant codes to Wozencraft codes at $t = 2$):

1. **Explicit circulant-to-Weldon construction (`main.tex` lines 578–591)**:
   for a finite field $F$, a prime $k$ such that $\lvert F \rvert$ is a primitive root modulo $k$,
   and circulant first-column vectors `a : Fin (t - 1) → Fin k → F`, `primeCyclotomicPoly F k`
   ($p_k(X) = \sum_{i=0}^{k-1} X^i$) is monic and irreducible over $F$, equipping
   `AdjoinRoot (primeCyclotomicPoly F k)` with its canonical field extension structure of degree
   $k - 1$. Mapping `a i` to `weldonAlphaOfCirculant a i` modulo $p_k(X)$ along
   `AdjoinRoot.sumRangeXPowCoeffEquiv F hk.one_le` defines `weldonCodeOfTCirculant t hk hprim a`
   (and `wozencraftCodeOfDoubleCirculant hk hprim a` at $t = 2$), with a quantifier-free
   polynomial-remainder membership test `mem_weldonCodeOfTCirculant_iff_modByMonic`.
2. **Polynomial reduction modulo $p_k(X)$ and distance preservation (`main.tex` lines 593–609)**:
   since $(X - 1) p_k(X) = X^k - 1$ and $p_k(X) = X^{k-1} + \sum_{j=0}^{k-2} X^j$, reducing any
   polynomial $g$ of degree $< k$ modulo $p_k(X)$ subtracts $g_{k-1}$ from each lower coefficient
   (`modByMonic_primeCyclotomicPoly_of_degree_lt`). Lifting any Weldon message $m$ to
   `c' = tCirculantGenMatrix a *ᵥ snocZero (φ m)` in `tCirculantCode a` preserves the zeroth-block
   Hamming weight and bounds each nonzero-block Hamming weight below by `balancedWeight`, proving
   `d ≤ ((weldonCodeOfTCirculant t hk hprim a : Set _).hammingMinDist : ℝ)` whenever
   `tCirculantCode a` is $(t, d)$-balanced (`le_hammingMinDist_weldonCodeOfTCirculant`).
3. **Computable lift-decode-project decoder (`\label{fig:weldon_dec}`, `main.tex` lines 612–657)**:
   we define the computable word lift `weldonLiftWord`, word projection `weldonProjectWord`,
   tuple enumerator `piList`, single-iteration step `weldonDecodeStep`, computable list-driven
   decoder `weldonDecodeWithList`, and finite-field decoder `weldonDecode` (plus `wozencraftDecode`
   at $t = 2$), proving bounded-distance decoding up to $d / 2$ and the query-set bound
   `≤ (Fintype.card F) ^ (t - 1)`.
4. **Main transformation theorems (`\label{Tcirc_to_TWozen}`, `main.tex` lines 568–575) and
   concrete intended-domain witness**:
   we prove both the pointwise transformation (`exists_tWeldonCode_of_isTCirculantCode`,
   `exists_wozencraftCode_of_isDoubleCirculantCode`) and the infinite-prime-family transformation
   (`weldonCodeOfTCirculant_family`, `tCirculant_to_tWeldon_family`), and verify all hypotheses
   and conclusions jointly on a concrete $[10, 5, 3]_2 \mapsto [8, 4, 3]_2$ double-circulant to
   Wozencraft transformation over $\mathbb{F}_2$ at $k = 5$ correcting $1$-bit errors.

## Main declarations

* `Papers.arxiv_2507_13548.primeCyclotomicPoly`,
  `Papers.arxiv_2507_13548.monic_primeCyclotomicPoly`,
  `Papers.arxiv_2507_13548.degree_primeCyclotomicPoly`,
  `Papers.arxiv_2507_13548.X_sub_one_mul_primeCyclotomicPoly`,
  `Papers.arxiv_2507_13548.primeCyclotomicPoly_dvd_X_pow_sub_one`,
  `Papers.arxiv_2507_13548.primeCyclotomicPoly_eq_X_pow_add_sum_range`,
  `Papers.arxiv_2507_13548.irreducible_primeCyclotomicPoly`.
* `Papers.arxiv_2507_13548.weldonAlphaOfCirculant`,
  `Papers.arxiv_2507_13548.weldonCodeOfTCirculant`,
  `Papers.arxiv_2507_13548.wozencraftCodeOfDoubleCirculant`,
  `Papers.arxiv_2507_13548.isTWeldonCode_weldonCodeOfTCirculant`,
  `Papers.arxiv_2507_13548.isWozencraftCode_wozencraftCodeOfDoubleCirculant`,
  `Papers.arxiv_2507_13548.mem_weldonCodeOfTCirculant_iff_modByMonic`,
  `Papers.arxiv_2507_13548.mem_wozencraftCodeOfDoubleCirculant_iff_modByMonic`.
* `Papers.arxiv_2507_13548.modByMonic_primeCyclotomicPoly_of_degree_lt`,
  `Papers.arxiv_2507_13548.modByMonic_X_pow_sub_one_modByMonic_primeCyclotomicPoly`,
  `Papers.arxiv_2507_13548.snocZero`, `Papers.arxiv_2507_13548.weldonLiftWord`,
  `Papers.arxiv_2507_13548.weldonProjectWord`,
  `Papers.arxiv_2507_13548.tWeldonLinearMap_eq_weldonProjectWord_tCirculant`,
  `Papers.arxiv_2507_13548.mem_weldonCodeOfTCirculant_iff_eq_weldonProjectWord`,
  `Papers.arxiv_2507_13548.le_hammingNorm_of_mem_weldonCodeOfTCirculant`,
  `Papers.arxiv_2507_13548.le_hammingMinDist_weldonCodeOfTCirculant`,
  `Papers.arxiv_2507_13548.le_hammingMinDist_wozencraftCodeOfDoubleCirculant`.
* `Papers.arxiv_2507_13548.piList`, `Papers.arxiv_2507_13548.weldonDecodeStep`,
  `Papers.arxiv_2507_13548.weldonDecodeWithList`,
  `Papers.arxiv_2507_13548.weldonDecode`, `Papers.arxiv_2507_13548.wozencraftDecode`,
  `Papers.arxiv_2507_13548.weldonQueryFinset`,
  `Papers.arxiv_2507_13548.card_weldonQueryFinset_le`,
  `Papers.arxiv_2507_13548.weldonDecode_congr_on_queries`,
  `Papers.arxiv_2507_13548.isBoundedDistDecoder_weldonDecodeWithList_of_le`,
  `Papers.arxiv_2507_13548.isBoundedDistDecoder_weldonDecodeWithList_rat`,
  `Papers.arxiv_2507_13548.isBoundedDistDecoder_weldonDecode`,
  `Papers.arxiv_2507_13548.weldonDecodeWithList_eq_weldonDecode`,
  `Papers.arxiv_2507_13548.isBoundedDistDecoder_wozencraftDecode`.
* `Papers.arxiv_2507_13548.exists_tWeldonCode_of_isTCirculantCode`,
  `Papers.arxiv_2507_13548.exists_wozencraftCode_of_isDoubleCirculantCode`,
  `Papers.arxiv_2507_13548.weldonCodeOfTCirculant_family`,
  `Papers.arxiv_2507_13548.tCirculant_to_tWeldon_family`,
  `Papers.arxiv_2507_13548.wozencraftTransform_witness_zmod_two_five`.

## Source correspondence

* `main.tex` (`\label{subsec:circ_to_wozen}`, lines 562–657):
  * Explicit construction (lines 578–591): `Papers.arxiv_2507_13548.primeCyclotomicPoly`,
    `Papers.arxiv_2507_13548.weldonAlphaOfCirculant`,
    `Papers.arxiv_2507_13548.weldonCodeOfTCirculant`,
    `Papers.arxiv_2507_13548.wozencraftCodeOfDoubleCirculant`,
    `Papers.arxiv_2507_13548.isTWeldonCode_weldonCodeOfTCirculant`,
    `Papers.arxiv_2507_13548.isWozencraftCode_wozencraftCodeOfDoubleCirculant`,
    `Papers.arxiv_2507_13548.mem_weldonCodeOfTCirculant_iff_modByMonic`.
  * Distance analysis (lines 593–609):
    `Papers.arxiv_2507_13548.modByMonic_primeCyclotomicPoly_of_degree_lt`,
    `Papers.arxiv_2507_13548.tWeldonLinearMap_eq_weldonProjectWord_tCirculant`,
    `Papers.arxiv_2507_13548.le_hammingMinDist_weldonCodeOfTCirculant`,
    `Papers.arxiv_2507_13548.le_hammingMinDist_wozencraftCodeOfDoubleCirculant`.
  * `\label{fig:weldon_dec}` and decoding analysis (lines 612–657):
    `Papers.arxiv_2507_13548.weldonLiftWord`, `Papers.arxiv_2507_13548.weldonProjectWord`,
    `Papers.arxiv_2507_13548.weldonDecodeWithList`,
    `Papers.arxiv_2507_13548.weldonDecode`,
    `Papers.arxiv_2507_13548.isBoundedDistDecoder_weldonDecodeWithList_rat`,
    `Papers.arxiv_2507_13548.isBoundedDistDecoder_weldonDecode`.
  * `\label{Tcirc_to_TWozen}` (lines 568–575):
    `Papers.arxiv_2507_13548.exists_tWeldonCode_of_isTCirculantCode`,
    `Papers.arxiv_2507_13548.exists_wozencraftCode_of_isDoubleCirculantCode`,
    `Papers.arxiv_2507_13548.weldonCodeOfTCirculant_family`,
    `Papers.arxiv_2507_13548.tCirculant_to_tWeldon_family`.

## Formalization Notes

None in Section 5.1.
(In line 607, "denote by $\beta \in \mathbb{F}_q$ the last entry of $c_i$" is a minor
typographical slip for "the last entry of $c'_i$", since $c_i \in \mathbb{F}_q^{k-1}$ has already
had the last entry of $c'_i \in \mathbb{F}_q^k$ removed; the surrounding sentence is completely
unambiguous.)
-/

@[expose] public section

open Finset Matrix Polynomial Submodule TauCeti Coding
open scoped BigOperators

namespace Papers.arxiv_2507_13548

/-! ### 1. Explicit Circulant-to-Weldon Construction -/

section PrimeCyclotomicPoly

/-- The polynomial $p_k(X) = \sum_{i=0}^{k-1} X^i \in R[X]$ used to construct degree-$(k - 1)$
cyclotomic quotient fields from length-$k$ circulant blocks. -/
noncomputable abbrev primeCyclotomicPoly (R : Type*) [Semiring R] (k : ℕ) : R[X] :=
  ∑ i ∈ Finset.range k, (X : R[X]) ^ i

/-- Defining equation for `primeCyclotomicPoly`. -/
theorem primeCyclotomicPoly_def (R : Type*) [Semiring R] (k : ℕ) :
    primeCyclotomicPoly R k = ∑ i ∈ Finset.range k, (X : R[X]) ^ i := rfl

private lemma coeff_primeCyclotomicPoly {R : Type*} [Semiring R] (k n : ℕ) :
    (primeCyclotomicPoly R k).coeff n = if n < k then 1 else 0 := by
  rw [primeCyclotomicPoly_def, ← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_X_pow]
  split_ifs with hn
  · rw [Finset.sum_eq_single n]
    · simp
    · intro i _ hi; simp [Ne.symm hi]
    · intro hmem; exact absurd (Finset.mem_range.mpr hn) hmem
  · exact Finset.sum_eq_zero fun i hi ↦ by
      have hi_lt := Finset.mem_range.mp hi
      simp [show n ≠ i by omega]

/-- Over any nontrivial semiring $R$ and $1 \le k$, `primeCyclotomicPoly R k` is monic. -/
theorem monic_primeCyclotomicPoly {R : Type*} [Semiring R] [Nontrivial R] {k : ℕ} (hk : 1 ≤ k) :
    (primeCyclotomicPoly R k).Monic :=
  Polynomial.monic_sum_range_X_pow hk

/-- Over any nontrivial semiring $R$ and $1 \le k$, `primeCyclotomicPoly R k` has exact degree
$k - 1$. -/
theorem degree_primeCyclotomicPoly {R : Type*} [Semiring R] [Nontrivial R] {k : ℕ} (hk : 1 ≤ k) :
    (primeCyclotomicPoly R k).degree = ((k - 1 : ℕ) : WithBot ℕ) := by
  rw [degree_eq_natDegree (monic_primeCyclotomicPoly (R := R) hk).ne_zero,
    Polynomial.natDegree_sum_range_X_pow]

/-- Over any ring $R$, $(X - 1) \cdot p_k(X) = X^k - 1$. -/
theorem X_sub_one_mul_primeCyclotomicPoly {R : Type*} [Ring R] (k : ℕ) :
    (X - 1 : R[X]) * primeCyclotomicPoly R k = X ^ k - 1 := by
  rw [primeCyclotomicPoly_def, mul_geom_sum]

/-- Over any ring $R$, `primeCyclotomicPoly R k` divides $X^k - 1$. -/
theorem primeCyclotomicPoly_dvd_X_pow_sub_one {R : Type*} [Ring R] (k : ℕ) :
    primeCyclotomicPoly R k ∣ X ^ k - 1 :=
  ⟨X - 1, (geom_sum_mul (X : R[X]) k).symm⟩

/-- Decomposition $p_k(X) = X^{k-1} + \sum_{j=0}^{k-2} X^j$ for $1 \le k$. -/
theorem primeCyclotomicPoly_eq_X_pow_add_sum_range {R : Type*} [Semiring R] {k : ℕ}
    (hk : 1 ≤ k) :
    primeCyclotomicPoly R k =
      (X : R[X]) ^ (k - 1) + ∑ j ∈ Finset.range (k - 1), (X : R[X]) ^ j := by
  rw [primeCyclotomicPoly_def]
  conv_lhs => rw [← Nat.sub_add_cancel hk, Finset.sum_range_succ, add_comm]

/-- When $k$ is prime and $\lvert F \rvert$ is a primitive root modulo $k$,
`primeCyclotomicPoly F k` is irreducible over $F$. -/
theorem irreducible_primeCyclotomicPoly {F : Type*} [Field F] [Fintype F] {k : ℕ}
    (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k) :
    Irreducible (primeCyclotomicPoly F k) :=
  (irreducible_sum_range_X_pow_of_prime_isPrimitiveRootMod hk hprim).2

/-- The multiplier tuple $\alpha_i(X) = a^{(i)}(X) \bmod p_k(X)$ in
`AdjoinRoot (primeCyclotomicPoly R k)` associated to circulant first-column vectors
`a : Fin (t - 1) → Fin k → R`. -/
noncomputable def weldonAlphaOfCirculant {t k : ℕ} {R : Type*} [CommRing R]
    (a : Fin (t - 1) → Fin k → R) (i : Fin (t - 1)) :
    AdjoinRoot (primeCyclotomicPoly R k) :=
  AdjoinRoot.mk (primeCyclotomicPoly R k) (codewordToPoly (a i))

/-- Defining equation for `weldonAlphaOfCirculant`. -/
theorem weldonAlphaOfCirculant_def {t k : ℕ} {R : Type*} [CommRing R]
    (a : Fin (t - 1) → Fin k → R) :
    weldonAlphaOfCirculant a =
      fun i ↦ AdjoinRoot.mk (primeCyclotomicPoly R k) (codewordToPoly (a i)) := rfl

@[simp, grind =] theorem weldonAlphaOfCirculant_apply {t k : ℕ} {R : Type*} [CommRing R]
    (a : Fin (t - 1) → Fin k → R) (i : Fin (t - 1)) :
    weldonAlphaOfCirculant a i =
      AdjoinRoot.mk (primeCyclotomicPoly R k) (codewordToPoly (a i)) := rfl

private lemma coeff_sum_fin_monomial {R : Type*} [Semiring R] {n : ℕ} (v : Fin n → R) (d : ℕ) :
    (∑ j : Fin n, Polynomial.monomial (j : ℕ) (v j)).coeff d =
      if hd : d < n then v ⟨d, hd⟩ else 0 := by
  rw [← lcoeff_apply, map_sum]
  simp only [lcoeff_apply, coeff_monomial]
  split_ifs with hd
  · rw [Finset.sum_eq_single ⟨d, hd⟩]
    · simp
    · intro j _ hj; simp [show (j : ℕ) ≠ d from fun hval ↦ hj (Fin.ext hval)]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · exact Finset.sum_eq_zero fun j _ ↦ by
      have hj := j.isLt
      simp [show (j : ℕ) ≠ d by omega]

private lemma sum_C_mul_X_pow_eq_codewordToPoly {R : Type*} [Semiring R] {n : ℕ}
    (v : Fin n → R) :
    (∑ j : Fin n, C (v j) * (X : R[X]) ^ (j : ℕ)) = codewordToPoly v := by
  simp_rw [C_mul_X_pow_eq_monomial]
  ext d
  rw [coeff_sum_fin_monomial]
  split_ifs with hd
  · exact (coeff_codewordToPoly v ⟨d, hd⟩).symm
  · exact (coeff_codewordToPoly_of_ge v (Nat.not_lt.mp hd)).symm

/-- Evaluating `AdjoinRoot.sumRangeXPowCoeffEquiv` on `AdjoinRoot.mk (primeCyclotomicPoly F k) f`
extracts `polyToCodeword (k - 1) (f %ₘ primeCyclotomicPoly F k)`. -/
theorem sumRangeXPowCoeffEquiv_mk_eq_polyToCodeword (F : Type*) [Field F] {k : ℕ} (hk : 1 ≤ k)
    (f : F[X]) :
    AdjoinRoot.sumRangeXPowCoeffEquiv F hk (AdjoinRoot.mk (primeCyclotomicPoly F k) f) =
      polyToCodeword (k - 1) (f %ₘ primeCyclotomicPoly F k) :=
  funext fun j ↦ AdjoinRoot.sumRangeXPowCoeffEquiv_mk F hk f j

/-- The inverse of `AdjoinRoot.sumRangeXPowCoeffEquiv` sends `v : Fin (k - 1) → F` to the residue
class of `codewordToPoly v` modulo `primeCyclotomicPoly F k`. -/
theorem sumRangeXPowCoeffEquiv_symm_eq_mk_codewordToPoly (F : Type*) [Field F] {k : ℕ} (hk : 1 ≤ k)
    (v : Fin (k - 1) → F) :
    (AdjoinRoot.sumRangeXPowCoeffEquiv F hk).symm v =
      AdjoinRoot.mk (primeCyclotomicPoly F k) (codewordToPoly v) := by
  rw [AdjoinRoot.sumRangeXPowCoeffEquiv_symm_apply, sum_C_mul_X_pow_eq_codewordToPoly]

end PrimeCyclotomicPoly

section WeldonConstruction

/-- The **$t$-Weldon code** in `Fin (t * (k - 1)) → F` constructed from the $t$-circulant code
with first-column vectors `a : Fin (t - 1) → Fin k → F` when $k$ is prime and $\lvert F \rvert$ is
a primitive root modulo $k$. -/
noncomputable def weldonCodeOfTCirculant (t : ℕ) {k : ℕ} {F : Type*} [Field F] [Fintype F]
    (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    (a : Fin (t - 1) → Fin k → F) : LinearCode F (Fin (t * (k - 1))) :=
  have : Fact (Irreducible (primeCyclotomicPoly F k)) :=
    ⟨irreducible_primeCyclotomicPoly hk hprim⟩
  tWeldonCode t (AdjoinRoot.sumRangeXPowCoeffEquiv F hk.one_le) (weldonAlphaOfCirculant a)

/-- Defining equation for `weldonCodeOfTCirculant`. -/
theorem weldonCodeOfTCirculant_def (t : ℕ) {k : ℕ} {F : Type*} [Field F] [Fintype F]
    (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    (a : Fin (t - 1) → Fin k → F) :
    weldonCodeOfTCirculant t hk hprim a =
      have : Fact (Irreducible (primeCyclotomicPoly F k)) :=
        ⟨irreducible_primeCyclotomicPoly hk hprim⟩
      tWeldonCode t (AdjoinRoot.sumRangeXPowCoeffEquiv F hk.one_le)
        (weldonAlphaOfCirculant a) := rfl

/-- Given `[Fact (Irreducible (primeCyclotomicPoly F k))]`, `weldonCodeOfTCirculant t hk hprim a`
equals `tWeldonCode t (AdjoinRoot.sumRangeXPowCoeffEquiv F hk.one_le) (weldonAlphaOfCirculant a)`.
-/
theorem weldonCodeOfTCirculant_eq_tWeldonCode (t : ℕ) {k : ℕ} {F : Type*} [Field F] [Fintype F]
    (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    [Fact (Irreducible (primeCyclotomicPoly F k))] (a : Fin (t - 1) → Fin k → F) :
    weldonCodeOfTCirculant t hk hprim a =
      tWeldonCode t (AdjoinRoot.sumRangeXPowCoeffEquiv F hk.one_le)
        (weldonAlphaOfCirculant a) := rfl

/-- The **Wozencraft code** in `Fin (2 * (k - 1)) → F` constructed from `doubleCirculantCode a`
with first circulant column `a : Fin k → F` when $k$ is prime and $\lvert F \rvert$ is a primitive
root modulo $k$. -/
noncomputable def wozencraftCodeOfDoubleCirculant {k : ℕ} {F : Type*} [Field F] [Fintype F]
    (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    (a : Fin k → F) : LinearCode F (Fin (2 * (k - 1))) :=
  weldonCodeOfTCirculant 2 hk hprim (fun _ ↦ a)

/-- Defining equation for `wozencraftCodeOfDoubleCirculant`. -/
theorem wozencraftCodeOfDoubleCirculant_def {k : ℕ} {F : Type*} [Field F] [Fintype F]
    (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k) (a : Fin k → F) :
    wozencraftCodeOfDoubleCirculant hk hprim a =
      weldonCodeOfTCirculant 2 hk hprim (fun _ ↦ a) := rfl

/-- `wozencraftCodeOfDoubleCirculant` agrees with `wozencraftCode` for the multiplier
`AdjoinRoot.mk (primeCyclotomicPoly F k) (codewordToPoly a)`. -/
theorem wozencraftCodeOfDoubleCirculant_eq_wozencraftCode {k : ℕ} {F : Type*} [Field F]
    [Fintype F] (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    [Fact (Irreducible (primeCyclotomicPoly F k))] (a : Fin k → F) :
    wozencraftCodeOfDoubleCirculant hk hprim a =
      wozencraftCode (AdjoinRoot.sumRangeXPowCoeffEquiv F hk.one_le)
        (AdjoinRoot.mk (primeCyclotomicPoly F k) (codewordToPoly a)) := by
  rw [wozencraftCodeOfDoubleCirculant_def, weldonCodeOfTCirculant_eq_tWeldonCode,
    wozencraftCode_def]
  rfl

/-- For `1 ≤ t`, `weldonCodeOfTCirculant t hk hprim a` is a $t$-Weldon code. -/
theorem isTWeldonCode_weldonCodeOfTCirculant {t k : ℕ} {F : Type*} [Field F] [Fintype F]
    (ht : 1 ≤ t) (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    (a : Fin (t - 1) → Fin k → F) :
    IsTWeldonCode t (weldonCodeOfTCirculant t hk hprim a) := by
  have : Fact (Irreducible (primeCyclotomicPoly F k)) := ⟨irreducible_primeCyclotomicPoly hk hprim⟩
  rw [weldonCodeOfTCirculant_eq_tWeldonCode]
  exact isTWeldonCode_tWeldonCode ht (AdjoinRoot.sumRangeXPowCoeffEquiv F hk.one_le)
    (weldonAlphaOfCirculant a)

/-- `wozencraftCodeOfDoubleCirculant hk hprim a` is a Wozencraft code. -/
theorem isWozencraftCode_wozencraftCodeOfDoubleCirculant {k : ℕ} {F : Type*} [Field F] [Fintype F]
    (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k) (a : Fin k → F) :
    IsWozencraftCode (wozencraftCodeOfDoubleCirculant hk hprim a) :=
  isTWeldonCode_weldonCodeOfTCirculant (by decide) hk hprim (fun _ ↦ a)

@[simp] theorem finrank_weldonCodeOfTCirculant {t k : ℕ} {F : Type*} [Field F] [Fintype F]
    (ht : 1 ≤ t) (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    (a : Fin (t - 1) → Fin k → F) :
    Module.finrank F (weldonCodeOfTCirculant t hk hprim a) = k - 1 := by
  have : Fact (Irreducible (primeCyclotomicPoly F k)) := ⟨irreducible_primeCyclotomicPoly hk hprim⟩
  rw [weldonCodeOfTCirculant_eq_tWeldonCode]
  exact finrank_tWeldonCode ht _ _

@[simp] theorem finrank_wozencraftCodeOfDoubleCirculant {k : ℕ} {F : Type*} [Field F] [Fintype F]
    (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k) (a : Fin k → F) :
    Module.finrank F (wozencraftCodeOfDoubleCirculant hk hprim a) = k - 1 :=
  finrank_weldonCodeOfTCirculant (by decide) hk hprim (fun _ ↦ a)

/-- For `1 ≤ t`, `weldonCodeOfTCirculant t hk hprim a` contains at least two distinct codewords. -/
theorem nontrivial_weldonCodeOfTCirculant {t k : ℕ} {F : Type*} [Field F] [Fintype F]
    (ht : 1 ≤ t) (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    (a : Fin (t - 1) → Fin k → F) :
    (weldonCodeOfTCirculant t hk hprim a : Set (Fin (t * (k - 1)) → F)).Nontrivial := by
  have : Fact (Irreducible (primeCyclotomicPoly F k)) := ⟨irreducible_primeCyclotomicPoly hk hprim⟩
  rw [weldonCodeOfTCirculant_eq_tWeldonCode]
  exact nontrivial_tWeldonCode ht _ _

/-- Quantifier-free polynomial-remainder characterization of membership in
`weldonCodeOfTCirculant t hk hprim a` (`1 ≤ t`): a word `c` belongs to the code iff each parity
block `c_{i+1}` equals the length-`(k - 1)` coefficient vector of
`(a_i(X) * c_0(X)) %ₘ primeCyclotomicPoly F k`. -/
theorem mem_weldonCodeOfTCirculant_iff_modByMonic {t k : ℕ} {F : Type*} [Field F] [Fintype F]
    (ht : 1 ≤ t) (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    {a : Fin (t - 1) → Fin k → F} {c : Fin (t * (k - 1)) → F} :
    c ∈ weldonCodeOfTCirculant t hk hprim a ↔
      ∀ i : Fin (t - 1),
        blockSlice c ⟨(i : ℕ) + 1, by omega⟩ =
          polyToCodeword (k - 1)
            ((codewordToPoly (a i) * codewordToPoly (blockSlice c ⟨0, ht⟩)) %ₘ
              primeCyclotomicPoly F k) := by
  have : Fact (Irreducible (primeCyclotomicPoly F k)) := ⟨irreducible_primeCyclotomicPoly hk hprim⟩
  let φ := AdjoinRoot.sumRangeXPowCoeffEquiv F hk.one_le
  rw [weldonCodeOfTCirculant_eq_tWeldonCode, mem_tWeldonCode_iff]
  refine ⟨fun ⟨m, hm⟩ i ↦ ?_, fun h ↦ ⟨φ.symm (blockSlice c ⟨0, ht⟩), ?_⟩⟩
  · have hm0 : φ m = blockSlice c ⟨0, ht⟩ := by
      rw [← hm, blockSlice_tWeldonLinearMap_zero ht]
    have hm_eq : m = AdjoinRoot.mk (primeCyclotomicPoly F k)
        (codewordToPoly (blockSlice c ⟨0, ht⟩)) := by
      rw [← hm0, ← sumRangeXPowCoeffEquiv_symm_eq_mk_codewordToPoly F hk.one_le]
      exact (φ.symm_apply_apply m).symm
    conv_lhs =>
      rw [← hm, blockSlice_tWeldonLinearMap_succ, hm_eq, weldonAlphaOfCirculant_apply, ← map_mul]
    exact sumRangeXPowCoeffEquiv_mk_eq_polyToCodeword F hk.one_le _
  · refine eq_of_forall_blockSlice_eq fun b ↦ ?_
    by_cases hb0 : (b : ℕ) = 0
    · rw [show b = ⟨0, ht⟩ from Fin.ext hb0, blockSlice_tWeldonLinearMap_zero ht,
        φ.apply_symm_apply]
    · let i : Fin (t - 1) := ⟨(b : ℕ) - 1, by omega⟩
      rw [show b = ⟨(i : ℕ) + 1, by omega⟩ from Fin.ext (by dsimp [i]; omega),
        blockSlice_tWeldonLinearMap_succ, h i]
      dsimp only [φ]
      rw [sumRangeXPowCoeffEquiv_symm_eq_mk_codewordToPoly F hk.one_le,
        weldonAlphaOfCirculant_apply, ← map_mul]
      exact sumRangeXPowCoeffEquiv_mk_eq_polyToCodeword F hk.one_le _

/-- Quantifier-free polynomial-remainder characterization of membership in
`wozencraftCodeOfDoubleCirculant hk hprim a`. -/
theorem mem_wozencraftCodeOfDoubleCirculant_iff_modByMonic {k : ℕ} {F : Type*} [Field F]
    [Fintype F] (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    {a : Fin k → F} {c : Fin (2 * (k - 1)) → F} :
    c ∈ wozencraftCodeOfDoubleCirculant hk hprim a ↔
      sndBlock c =
        polyToCodeword (k - 1)
          ((codewordToPoly a * codewordToPoly (fstBlock c)) %ₘ primeCyclotomicPoly F k) := by
  rw [wozencraftCodeOfDoubleCirculant_def,
    mem_weldonCodeOfTCirculant_iff_modByMonic (by decide) hk hprim, fstBlock_def, sndBlock_def]
  exact ⟨fun h ↦ h 0, fun h i ↦ by have hi0 : i = 0 := Fin.ext (by omega); subst hi0; exact h⟩

end WeldonConstruction

/-! ### 2. Polynomial Reduction Modulo $p_k(X)$, Word Lifting/Projection, and Distance -/

section PolyReductionAndDistance

/-- For any polynomial `g : R[X]` of degree strictly less than `k` (`1 ≤ k`) over a nontrivial
commutative ring `R`, reducing `g` modulo `primeCyclotomicPoly R k` subtracts `g.coeff (k - 1)`
from every lower coefficient `g.coeff j` (`0 ≤ j < k - 1`). -/
theorem modByMonic_primeCyclotomicPoly_of_degree_lt {R : Type*} [CommRing R] [Nontrivial R]
    {k : ℕ} (hk : 1 ≤ k) {g : R[X]} (hg : g.degree < (k : WithBot ℕ)) :
    g %ₘ primeCyclotomicPoly R k =
      ∑ j : Fin (k - 1), Polynomial.monomial (j : ℕ) (g.coeff (j : ℕ) - g.coeff (k - 1)) := by
  let v : Fin (k - 1) → R := fun j ↦ g.coeff (j : ℕ) - g.coeff (k - 1)
  set r : R[X] := ∑ j : Fin (k - 1), Polynomial.monomial (j : ℕ) (v j)
  have hg_decomp : g = C (g.coeff (k - 1)) * primeCyclotomicPoly R k + r := by
    ext n
    rw [coeff_add, coeff_C_mul, coeff_primeCyclotomicPoly, coeff_sum_fin_monomial]
    by_cases hn1 : n < k - 1
    · have hnk : n < k := by omega
      simp [hn1, hnk, v]
    · by_cases hnk : n < k
      · have hne : n = k - 1 := by omega
        subst hne; simp [hnk]
      · simp only [hn1, hnk, ↓reduceDIte, ↓reduceIte, mul_zero, add_zero]
        exact coeff_eq_zero_of_degree_lt (hg.trans_le (WithBot.coe_le_coe.mpr (Nat.not_lt.mp hnk)))
  have hp_monic := monic_primeCyclotomicPoly (R := R) hk
  have hr_deg : r.degree < (primeCyclotomicPoly R k).degree := by
    rw [degree_primeCyclotomicPoly (R := R) hk, degree_lt_iff_coeff_zero]
    intro m hm
    rw [coeff_sum_fin_monomial]
    simp [show ¬ m < k - 1 by omega]
  conv_lhs => rw [hg_decomp]
  rw [add_modByMonic,
    (modByMonic_eq_zero_iff_dvd hp_monic).mpr (dvd_mul_left (primeCyclotomicPoly R k) _),
    zero_add, (modByMonic_eq_self_iff hp_monic).mpr hr_deg]

/-- Coefficient formula for `g %ₘ primeCyclotomicPoly R k` when `g.degree < k` (`1 ≤ k`). -/
theorem coeff_modByMonic_primeCyclotomicPoly_of_degree_lt {R : Type*} [CommRing R] [Nontrivial R]
    {k : ℕ} (hk : 1 ≤ k) {g : R[X]} (hg : g.degree < (k : WithBot ℕ)) (j : Fin (k - 1)) :
    (g %ₘ primeCyclotomicPoly R k).coeff (j : ℕ) = g.coeff (j : ℕ) - g.coeff (k - 1) := by
  rw [modByMonic_primeCyclotomicPoly_of_degree_lt hk hg, coeff_sum_fin_monomial]
  simp [j.isLt]

/-- Because `primeCyclotomicPoly R k ∣ X ^ k - 1`, reducing modulo `X ^ k - 1` before reducing
modulo `primeCyclotomicPoly R k` leaves the remainder unchanged (`1 ≤ k`). -/
theorem modByMonic_X_pow_sub_one_modByMonic_primeCyclotomicPoly {R : Type*} [CommRing R]
    [Nontrivial R] {k : ℕ} (hk : 1 ≤ k) (f : R[X]) :
    (f %ₘ (X ^ k - 1)) %ₘ primeCyclotomicPoly R k = f %ₘ primeCyclotomicPoly R k := by
  have hp_monic := monic_primeCyclotomicPoly (R := R) hk
  have hdvd : primeCyclotomicPoly R k ∣ f %ₘ (X ^ k - 1) - f :=
    (primeCyclotomicPoly_dvd_X_pow_sub_one k).trans (dvd_modByMonic_sub f (X ^ k - 1))
  have hsub : (f %ₘ (X ^ k - 1) - f) %ₘ primeCyclotomicPoly R k = 0 :=
    (modByMonic_eq_zero_iff_dvd hp_monic).mpr hdvd
  rw [sub_modByMonic] at hsub
  exact sub_eq_zero.mp hsub

/-- Appends `0` at the end of `v : Fin (k - 1) → α` to form `v ∘ 0 : Fin k → α`. -/
def snocZero {k : ℕ} {α : Type*} [Zero α] (v : Fin (k - 1) → α) : Fin k → α :=
  fun i ↦ if h : i.1 < k - 1 then v ⟨i.1, h⟩ else 0

/-- Defining equation for `snocZero`. -/
theorem snocZero_def {k : ℕ} {α : Type*} [Zero α] (v : Fin (k - 1) → α) :
    snocZero v = fun i ↦ if h : i.1 < k - 1 then v ⟨i.1, h⟩ else 0 := rfl

/-- When `1 ≤ k`, `snocZero v` coincides with `Fin.snoc v 0` transported along `Fin.cast`. -/
theorem snocZero_eq_snoc {k : ℕ} {α : Type*} [Zero α] (hk : 1 ≤ k) (v : Fin (k - 1) → α) :
    snocZero v = fun i : Fin k ↦
      @Fin.snoc (k - 1) (fun _ ↦ α) v 0 (Fin.cast (Nat.sub_add_cancel hk).symm i) := by
  ext i
  rw [snocZero_def]
  dsimp only
  split_ifs with hi
  · rw [show Fin.cast (Nat.sub_add_cancel hk).symm i =
        (⟨i.1, hi⟩ : Fin (k - 1)).castSucc from Fin.ext rfl, Fin.snoc_castSucc]
  · have hi_eq : Fin.cast (Nat.sub_add_cancel hk).symm i = Fin.last (k - 1) :=
      Fin.ext (by simp; omega)
    rw [hi_eq, Fin.snoc_last]

@[simp, grind =] theorem snocZero_cast_lt {k : ℕ} {α : Type*} [Zero α] (v : Fin (k - 1) → α)
    (j : Fin (k - 1)) (hj : j.1 < k) : snocZero v ⟨j.1, hj⟩ = v j := by
  simp [snocZero_def, j.isLt]

@[simp, grind =] theorem snocZero_last {k : ℕ} {α : Type*} [Zero α] (v : Fin (k - 1) → α)
    (hk : k - 1 < k) : snocZero v ⟨k - 1, hk⟩ = 0 := by
  simp [snocZero_def]

@[simp, grind =] theorem snocZero_zero {k : ℕ} {α : Type*} [Zero α] :
    snocZero (0 : Fin (k - 1) → α) = (0 : Fin k → α) := by
  ext i; simp [snocZero_def]

@[simp, grind =] theorem snocZero_eq_zero_iff {k : ℕ} {α : Type*} [Zero α] (hk : 1 ≤ k)
    {v : Fin (k - 1) → α} : snocZero v = 0 ↔ v = 0 :=
  ⟨fun h ↦ funext fun j ↦ by
    simpa [snocZero_def, j.isLt] using congrFun h ⟨j.1, by omega⟩,
    fun h ↦ by rw [h, snocZero_zero]⟩

@[simp] theorem codewordToPoly_snocZero {k : ℕ} {R : Type*} [Semiring R] (hk : 1 ≤ k)
    (v : Fin (k - 1) → R) : codewordToPoly (snocZero v) = codewordToPoly v := by
  ext n
  by_cases hn1 : n < k - 1
  · rw [coeff_codewordToPoly (snocZero v) ⟨n, by omega⟩, coeff_codewordToPoly v ⟨n, hn1⟩]
    exact snocZero_cast_lt v ⟨n, hn1⟩ (by omega)
  · rw [coeff_codewordToPoly_of_ge v (Nat.not_lt.mp hn1)]
    by_cases hnk : n < k
    · have hne : n = k - 1 := by omega
      subst hne; rw [coeff_codewordToPoly (snocZero v) ⟨k - 1, hnk⟩, snocZero_last]
    · exact coeff_codewordToPoly_of_ge (snocZero v) (Nat.not_lt.mp hnk)

@[simp]
theorem hammingDist_snocZero {k : ℕ} {α : Type*} [Zero α] [DecidableEq α] (hk : 1 ≤ k)
    (u v : Fin (k - 1) → α) :
    hammingDist (snocZero u) (snocZero v) = hammingDist u v := by
  simp only [hammingDist]
  refine Finset.card_bij (fun (i : Fin k) hi ↦ (⟨i.1, ?_⟩ : Fin (k - 1)))
    (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun j hj ↦ ?_)
  · by_contra hge
    have hne := (Finset.mem_filter.mp hi).2
    simp [snocZero_def, hge] at hne
  · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hne := (Finset.mem_filter.mp hi).2
    by_cases hlt : i.1 < k - 1
    · simpa [snocZero_def, hlt] using hne
    · exfalso; simp [snocZero_def, hlt] at hne
  · refine ⟨⟨j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext rfl⟩
    simpa [snocZero_def, j.isLt] using (Finset.mem_filter.mp hj).2

@[simp]
theorem hammingNorm_snocZero {k : ℕ} {α : Type*} [Zero α] [DecidableEq α] (hk : 1 ≤ k)
    (v : Fin (k - 1) → α) :
    hammingNorm (snocZero v) = hammingNorm v := by
  rw [← hammingDist_zero_right, ← snocZero_zero, hammingDist_snocZero hk, hammingDist_zero_right]

/-- Lifts a length-`t * (k - 1)` word `w` and shift tuple `β : Fin (t - 1) → R` to the
length-`t * k` word `w'` with `w'_0 = w_0 ∘ 0` and `w'_{i+1} = w_{i+1} ∘ 0 + β_i • 1_k`. -/
def weldonLiftWord {t k : ℕ} {R : Type*} [AddZeroClass R]
    (w : Fin (t * (k - 1)) → R) (β : Fin (t - 1) → R) : Fin (t * k) → R :=
  ofBlocks fun b : Fin t ↦
    if hb : (b : ℕ) = 0 then
      snocZero (blockSlice w b)
    else
      snocZero (blockSlice w b) + fun _ ↦ β ⟨(b : ℕ) - 1, by omega⟩

/-- Defining equation for `weldonLiftWord`. -/
theorem weldonLiftWord_def {t k : ℕ} {R : Type*} [AddZeroClass R]
    (w : Fin (t * (k - 1)) → R) (β : Fin (t - 1) → R) :
    weldonLiftWord w β =
      ofBlocks fun b : Fin t ↦
        if hb : (b : ℕ) = 0 then
          snocZero (blockSlice w b)
        else
          snocZero (blockSlice w b) + fun _ ↦ β ⟨(b : ℕ) - 1, by omega⟩ := rfl

@[simp, grind =] theorem blockSlice_weldonLiftWord_zero {t k : ℕ} {R : Type*} [AddZeroClass R]
    (ht : 1 ≤ t) (w : Fin (t * (k - 1)) → R) (β : Fin (t - 1) → R) :
    blockSlice (weldonLiftWord w β) ⟨0, ht⟩ = snocZero (blockSlice w ⟨0, ht⟩) := by
  simp [weldonLiftWord_def]

@[simp, grind =] theorem blockSlice_weldonLiftWord_succ {t k : ℕ} {R : Type*} [AddZeroClass R]
    (w : Fin (t * (k - 1)) → R) (β : Fin (t - 1) → R) (i : Fin (t - 1)) :
    blockSlice (weldonLiftWord w β) ⟨(i : ℕ) + 1, by omega⟩ =
      snocZero (blockSlice w ⟨(i : ℕ) + 1, by omega⟩) + fun _ ↦ β i := by
  simp [weldonLiftWord_def]

private lemma hammingDist_add_const {ι G : Type*} [Fintype ι] [AddGroup G] [DecidableEq G]
    (u v c : ι → G) : hammingDist (u + c) (v + c) = hammingDist u v := by
  simp only [hammingDist, Pi.add_apply, ne_eq, add_left_inj]

/-- For any fixed shift tuple `β` (`1 ≤ k`), `weldonLiftWord · β` is a Hamming isometry. -/
@[simp]
theorem hammingDist_weldonLiftWord {t k : ℕ} {G : Type*} [AddGroup G] [DecidableEq G]
    (hk : 1 ≤ k) (u v : Fin (t * (k - 1)) → G) (β : Fin (t - 1) → G) :
    hammingDist (weldonLiftWord u β) (weldonLiftWord v β) = hammingDist u v := by
  rw [weldonLiftWord_def, weldonLiftWord_def, hammingDist_ofBlocks, hammingDist_eq_sum_blockSlice]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  split_ifs with hb
  · exact hammingDist_snocZero hk _ _
  · rw [hammingDist_add_const, hammingDist_snocZero hk]

/-- Projects a length-`t * k` word `c'` (`1 ≤ k`) to a length-`t * (k - 1)` word `c` by dropping
the last entry of block `0` and subtracting the last entry of each remaining block from its first
`k - 1` entries. -/
def weldonProjectWord {t k : ℕ} {G : Type*} [Sub G] (hk : 1 ≤ k)
    (c' : Fin (t * k) → G) : Fin (t * (k - 1)) → G :=
  ofBlocks fun b : Fin t ↦
    if (b : ℕ) = 0 then
      fun j : Fin (k - 1) ↦ blockSlice c' b ⟨j.1, by omega⟩
    else
      fun j : Fin (k - 1) ↦
        blockSlice c' b ⟨j.1, by omega⟩ - blockSlice c' b ⟨k - 1, by omega⟩

/-- Defining equation for `weldonProjectWord`. -/
theorem weldonProjectWord_def {t k : ℕ} {G : Type*} [Sub G] (hk : 1 ≤ k)
    (c' : Fin (t * k) → G) :
    weldonProjectWord hk c' =
      ofBlocks fun b : Fin t ↦
        if (b : ℕ) = 0 then
          fun j : Fin (k - 1) ↦ blockSlice c' b ⟨j.1, by omega⟩
        else
          fun j : Fin (k - 1) ↦
            blockSlice c' b ⟨j.1, by omega⟩ - blockSlice c' b ⟨k - 1, by omega⟩ := rfl

@[simp, grind =] theorem blockSlice_weldonProjectWord_zero {t k : ℕ} {G : Type*} [Sub G]
    (ht : 1 ≤ t) (hk : 1 ≤ k) (c' : Fin (t * k) → G) :
    blockSlice (weldonProjectWord hk c') ⟨0, ht⟩ =
      fun j : Fin (k - 1) ↦ blockSlice c' ⟨0, ht⟩ ⟨j.1, by omega⟩ := by
  simp [weldonProjectWord_def]

@[simp, grind =] theorem blockSlice_weldonProjectWord_succ {t k : ℕ} {G : Type*} [Sub G]
    (hk : 1 ≤ k) (c' : Fin (t * k) → G) (i : Fin (t - 1)) :
    blockSlice (weldonProjectWord hk c') ⟨(i : ℕ) + 1, by omega⟩ =
      fun j : Fin (k - 1) ↦
        blockSlice c' ⟨(i : ℕ) + 1, by omega⟩ ⟨j.1, by omega⟩ -
          blockSlice c' ⟨(i : ℕ) + 1, by omega⟩ ⟨k - 1, by omega⟩ := by
  simp [weldonProjectWord_def]

/-- **Codeword lifting and projection bridge**: for any message
`m : AdjoinRoot (primeCyclotomicPoly F k)` (`1 ≤ t`, `k` prime, `|F|` a primitive root mod `k`),
the $t$-Weldon codeword `c = tWeldonLinearMap t φ (weldonAlphaOfCirculant a) m` and the lifted
$t$-circulant codeword `c' = tCirculantGenMatrix a *ᵥ snocZero (φ m)` satisfy:
1. `c' ∈ tCirculantCode a`,
2. `c ≠ 0 ↔ c' ≠ 0`,
3. `hammingNorm (blockSlice c ⟨0, ht⟩) = hammingNorm (blockSlice c' ⟨0, ht⟩)`,
4. `c = weldonProjectWord hk.one_le c'`,
5. for every nonzero block `b`, `balancedWeight (blockSlice c' b) ≤ hammingNorm (blockSlice c b)`,
6. `c' = weldonLiftWord c (fun i ↦ blockSlice c' ⟨i + 1, _⟩ ⟨k - 1, _⟩)`. -/
theorem tWeldonLinearMap_eq_weldonProjectWord_tCirculant {t k : ℕ} {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] (ht : 1 ≤ t) (hk : k.Prime)
    (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    (a : Fin (t - 1) → Fin k → F) (m : AdjoinRoot (primeCyclotomicPoly F k)) :
    have : Fact (Irreducible (primeCyclotomicPoly F k)) :=
      ⟨irreducible_primeCyclotomicPoly hk hprim⟩
    let φ := AdjoinRoot.sumRangeXPowCoeffEquiv F hk.one_le
    let c := tWeldonLinearMap t φ (weldonAlphaOfCirculant a) m
    let c' := tCirculantGenMatrix a *ᵥ snocZero (φ m)
    c' ∈ tCirculantCode a ∧
      (c ≠ 0 ↔ c' ≠ 0) ∧
      hammingNorm (blockSlice c ⟨0, ht⟩) = hammingNorm (blockSlice c' ⟨0, ht⟩) ∧
      c = weldonProjectWord hk.one_le c' ∧
      (∀ b : Fin t, (b : ℕ) ≠ 0 →
        balancedWeight (blockSlice c' b) ≤ hammingNorm (blockSlice c b)) ∧
      c' = weldonLiftWord c
        (fun i : Fin (t - 1) ↦
          blockSlice c' ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩
            ⟨k - 1, Nat.sub_lt hk.pos Nat.one_pos⟩) := by
  have : Fact (Irreducible (primeCyclotomicPoly F k)) :=
    ⟨irreducible_primeCyclotomicPoly hk hprim⟩
  have : NeZero k := ⟨hk.ne_zero⟩
  have hk1 : 1 ≤ k := hk.one_le
  let φ := AdjoinRoot.sumRangeXPowCoeffEquiv F hk1
  set c := tWeldonLinearMap t φ (weldonAlphaOfCirculant a) m
  set c' := tCirculantGenMatrix a *ᵥ snocZero (φ m)
  have hc'_mem : c' ∈ tCirculantCode a :=
    mem_tCirculantCode_iff_exists.mpr ⟨snocZero (φ m), rfl⟩
  have hc0 : blockSlice c ⟨0, ht⟩ = φ m := blockSlice_tWeldonLinearMap_zero ht _ _ m
  have hc'0 : blockSlice c' ⟨0, ht⟩ = snocZero (φ m) :=
    blockSlice_tCirculantGenMatrix_mulVec_zero ht a _
  have hc_zero_iff : c = 0 ↔ m = 0 :=
    ⟨fun h0 ↦ injective_tWeldonLinearMap ht φ (weldonAlphaOfCirculant a)
      (h0.trans (map_zero _).symm), fun hm0 ↦ by dsimp [c]; rw [hm0, map_zero]⟩
  have hc'_zero_iff : c' = 0 ↔ m = 0 := by
    refine ⟨fun h0 ↦ ?_, fun hm0 ↦ by
      dsimp [c']; rw [hm0, map_zero, snocZero_zero, Matrix.mulVec_zero]⟩
    have hb0 : blockSlice c' ⟨0, ht⟩ = 0 := by rw [h0, blockSlice_zero]
    rw [hc'0, snocZero_eq_zero_iff hk1] at hb0
    exact φ.map_eq_zero_iff.mp hb0
  have hnorm0 : hammingNorm (blockSlice c ⟨0, ht⟩) = hammingNorm (blockSlice c' ⟨0, ht⟩) := by
    rw [hc0, hc'0, hammingNorm_snocZero hk1]
  have hproj : c = weldonProjectWord hk1 c' := by
    refine eq_of_forall_blockSlice_eq fun b ↦ ?_
    by_cases hb0 : (b : ℕ) = 0
    · rw [show b = ⟨0, ht⟩ from Fin.ext hb0, hc0, blockSlice_weldonProjectWord_zero ht hk1, hc'0]
      ext j; exact (snocZero_cast_lt (φ m) j (by omega)).symm
    · let i : Fin (t - 1) := ⟨(b : ℕ) - 1, by omega⟩
      rw [show b = ⟨(i : ℕ) + 1, by omega⟩ from Fin.ext (by dsimp [i]; omega),
        blockSlice_weldonProjectWord_succ]
      have hm_eq : m = AdjoinRoot.mk (primeCyclotomicPoly F k) (codewordToPoly (φ m)) := by
        rw [← sumRangeXPowCoeffEquiv_symm_eq_mk_codewordToPoly F hk1]
        exact (φ.symm_apply_apply m).symm
      have hc_blk : blockSlice c ⟨(i : ℕ) + 1, by omega⟩ =
          polyToCodeword (k - 1)
            ((codewordToPoly (a i) * codewordToPoly (φ m)) %ₘ primeCyclotomicPoly F k) := by
        dsimp [c]
        rw [blockSlice_tWeldonLinearMap_succ, weldonAlphaOfCirculant_apply]
        conv_lhs => rw [hm_eq]
        rw [← map_mul]
        exact sumRangeXPowCoeffEquiv_mk_eq_polyToCodeword F hk1 _
      have hc'_blk : blockSlice c' ⟨(i : ℕ) + 1, by omega⟩ =
          polyToCodeword k ((codewordToPoly (a i) * codewordToPoly (φ m)) %ₘ (X ^ k - 1)) := by
        dsimp [c']
        rw [blockSlice_tCirculantGenMatrix_mulVec_succ,
          Matrix.circulant_mulVec_eq_polyToCodeword_modByMonic, codewordToPoly_snocZero hk1]
      have hdeg_lt :
          ((codewordToPoly (a i) * codewordToPoly (φ m)) %ₘ (X ^ k - 1)).degree <
            (k : WithBot ℕ) := by
        have hd :=
          ((circulant_mulVec_eq_polyToCodeword_of_firstCol (a i)).2 (snocZero (φ m))).2
        rwa [codewordToPoly_snocZero hk1] at hd
      rw [hc_blk, hc'_blk]
      ext j
      rw [polyToCodeword_apply, ← modByMonic_X_pow_sub_one_modByMonic_primeCyclotomicPoly hk1,
        coeff_modByMonic_primeCyclotomicPoly_of_degree_lt hk1 hdeg_lt j,
        polyToCodeword_apply, polyToCodeword_apply]
  have hbal_le : ∀ b : Fin t, (b : ℕ) ≠ 0 →
      balancedWeight (blockSlice c' b) ≤ hammingNorm (blockSlice c b) := fun b hb0 ↦ by
    let i : Fin (t - 1) := ⟨(b : ℕ) - 1, by omega⟩
    rw [hproj, show b = ⟨(i : ℕ) + 1, by omega⟩ from Fin.ext (by dsimp [i]; omega),
      blockSlice_weldonProjectWord_succ]
    exact balancedWeight_le_hammingNorm_init_sub_last hk1 _
  have hlift : c' = weldonLiftWord c
      (fun i : Fin (t - 1) ↦
        blockSlice c' ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩
          ⟨k - 1, Nat.sub_lt hk.pos Nat.one_pos⟩) := by
    refine eq_of_forall_blockSlice_eq fun b ↦ ?_
    by_cases hb0 : (b : ℕ) = 0
    · rw [show b = ⟨0, ht⟩ from Fin.ext hb0, blockSlice_weldonLiftWord_zero ht, hc0, hc'0]
    · let i : Fin (t - 1) := ⟨(b : ℕ) - 1, by omega⟩
      rw [show b = ⟨(i : ℕ) + 1, by omega⟩ from Fin.ext (by dsimp [i]; omega),
        blockSlice_weldonLiftWord_succ, hproj, blockSlice_weldonProjectWord_succ]
      ext r
      rw [Pi.add_apply, snocZero_def]
      dsimp only
      split_ifs with hr
      · exact (sub_add_cancel _ _).symm
      · have hr_eq : r = ⟨k - 1, Nat.sub_lt hk.pos Nat.one_pos⟩ := Fin.ext (by dsimp; omega)
        rw [hr_eq, zero_add]
  exact ⟨hc'_mem, not_congr (hc_zero_iff.trans hc'_zero_iff.symm), hnorm0, hproj, hbal_le, hlift⟩

/-- Computable matrix-and-projection characterization of membership in
`weldonCodeOfTCirculant t hk hprim a` (`1 ≤ t`): `c` belongs to the code iff lifting `c_0` by
`snocZero`, multiplying by `tCirculantGenMatrix a`, and applying `weldonProjectWord` reproduces
`c`. -/
theorem mem_weldonCodeOfTCirculant_iff_eq_weldonProjectWord {t k : ℕ} {F : Type*} [Field F]
    [Fintype F] (ht : 1 ≤ t) (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    {a : Fin (t - 1) → Fin k → F} {c : Fin (t * (k - 1)) → F} :
    c ∈ weldonCodeOfTCirculant t hk hprim a ↔
      c = weldonProjectWord hk.one_le
        (tCirculantGenMatrix a *ᵥ snocZero (blockSlice c ⟨0, ht⟩)) := by
  classical
  have : Fact (Irreducible (primeCyclotomicPoly F k)) := ⟨irreducible_primeCyclotomicPoly hk hprim⟩
  let φ := AdjoinRoot.sumRangeXPowCoeffEquiv F hk.one_le
  rw [weldonCodeOfTCirculant_eq_tWeldonCode, mem_tWeldonCode_iff]
  refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun hproj ↦ ⟨φ.symm (blockSlice c ⟨0, ht⟩), ?_⟩⟩
  · have hm0 : φ m = blockSlice c ⟨0, ht⟩ := by
      rw [← hm, blockSlice_tWeldonLinearMap_zero ht]
    have hbridge := (tWeldonLinearMap_eq_weldonProjectWord_tCirculant ht hk hprim a m).2.2.2.1
    rwa [hm, hm0] at hbridge
  · have hbridge := (tWeldonLinearMap_eq_weldonProjectWord_tCirculant ht hk hprim a
      (φ.symm (blockSlice c ⟨0, ht⟩))).2.2.2.1
    rw [φ.apply_symm_apply] at hbridge
    exact hbridge.trans hproj.symm

/-- Every nonzero codeword of `weldonCodeOfTCirculant t hk hprim a` has Hamming weight at least `d`
whenever `tCirculantCode a` is $(t, d)$-balanced. -/
theorem le_hammingNorm_of_mem_weldonCodeOfTCirculant {t k : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d : ℝ} (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    {a : Fin (t - 1) → Fin k → F}
    (hbal : IsBlockBalancedCode t d (tCirculantCode a : Set (Fin (t * k) → F)))
    {c : Fin (t * (k - 1)) → F} (hc : c ∈ weldonCodeOfTCirculant t hk hprim a) (hc0 : c ≠ 0) :
    d ≤ (hammingNorm c : ℝ) := by
  have : Fact (Irreducible (primeCyclotomicPoly F k)) := ⟨irreducible_primeCyclotomicPoly hk hprim⟩
  have ht : 1 ≤ t := le_trans (by decide : 1 ≤ 2) hbal.1
  rw [weldonCodeOfTCirculant_eq_tWeldonCode, mem_tWeldonCode_iff] at hc
  obtain ⟨m, rfl⟩ := hc
  obtain ⟨hc'_mem, hne_iff, hnorm0, -, hbal_le, -⟩ :=
    tWeldonLinearMap_eq_weldonProjectWord_tCirculant ht hk hprim a m
  refine (hbal.2 _ hc'_mem (hne_iff.mp hc0)).trans ?_
  rw [hammingNorm_eq_sum_blockSlice, Nat.cast_sum]
  refine Finset.sum_le_sum fun b _ ↦ ?_
  by_cases hb0 : (b : ℕ) = 0
  · rw [show b = ⟨0, ht⟩ from Fin.ext hb0]; simp [hk.one_le]
  · simp only [hb0, ↓reduceIte]; exact Nat.cast_le.mpr (hbal_le b hb0)

/-- **Distance preservation of the circulant-to-Weldon transformation**: if `tCirculantCode a` is
$(t, d)$-balanced, then `weldonCodeOfTCirculant t hk hprim a` has minimum Hamming distance at least
`d`. -/
theorem le_hammingMinDist_weldonCodeOfTCirculant {t k : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d : ℝ} (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    {a : Fin (t - 1) → Fin k → F}
    (hbal : IsBlockBalancedCode t d (tCirculantCode a : Set (Fin (t * k) → F))) :
    d ≤ ((weldonCodeOfTCirculant t hk hprim a :
      Set (Fin (t * (k - 1)) → F)).hammingMinDist : ℝ) := by
  have ht : 1 ≤ t := le_trans (by decide : 1 ≤ 2) hbal.1
  set W := weldonCodeOfTCirculant t hk hprim a
  have hW_nt : W.toAddSubgroup ≠ ⊥ := by
    obtain ⟨x, hx, y, hy, hxy⟩ := nontrivial_weldonCodeOfTCirculant ht hk hprim a
    exact fun hbot ↦ hxy ((AddSubgroup.mem_bot.mp (hbot ▸ hx)).trans
      (AddSubgroup.mem_bot.mp (hbot ▸ hy)).symm)
  obtain ⟨c, hc, hc0, hdist⟩ := Set.exists_hammingNorm_eq_hammingMinDist hW_nt
  rw [Submodule.coe_toAddSubgroup] at hdist
  rw [← hdist]
  exact le_hammingNorm_of_mem_weldonCodeOfTCirculant hk hprim hbal hc hc0

/-- **Distance preservation for double-circulant to Wozencraft codes**: if
`doubleCirculantCode a` is $(2, d)$-balanced, then `wozencraftCodeOfDoubleCirculant hk hprim a` has
minimum Hamming distance at least `d`. -/
theorem le_hammingMinDist_wozencraftCodeOfDoubleCirculant {k : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d : ℝ} (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    {a : Fin k → F}
    (hbal : IsBlockBalancedCode 2 d (doubleCirculantCode a : Set (Fin (2 * k) → F))) :
    d ≤ ((wozencraftCodeOfDoubleCirculant hk hprim a :
      Set (Fin (2 * (k - 1)) → F)).hammingMinDist : ℝ) := by
  rw [doubleCirculantCode_eq_tCirculantCode] at hbal
  rw [wozencraftCodeOfDoubleCirculant_def]
  exact le_hammingMinDist_weldonCodeOfTCirculant hk hprim hbal

end PolyReductionAndDistance

/-! ### 3. Computable Lift-Decode-Project Decoder and Bounded-Distance Correctness -/

section WeldonDecoder

/-- Computable enumeration of all tuples `Fin n → α` with entries drawn from `elems : List α`. -/
def piList {α : Type*} (elems : List α) : (n : ℕ) → List (Fin n → α)
  | 0 => [Fin.elim0]
  | n + 1 => elems.flatMap fun x ↦ (piList elems n).map fun f ↦ Fin.cons x f

@[simp]
theorem length_piList {α : Type*} (elems : List α) (n : ℕ) :
    (piList elems n).length = elems.length ^ n := by
  induction n with
  | zero => simp [piList]
  | succ n ih => simp [piList, List.length_flatMap, ih, pow_succ']

/-- If every element of `α` appears in `elems`, then every tuple `β : Fin n → α` appears in
`piList elems n`. -/
theorem mem_piList_of_forall_mem {α : Type*} {elems : List α} (h : ∀ x : α, x ∈ elems) :
    ∀ {n : ℕ} (β : Fin n → α), β ∈ piList elems n
  | 0, β => by
    simp only [piList, List.mem_singleton]; exact funext fun i ↦ Fin.elim0 i
  | n + 1, β => by
    rw [piList, List.mem_flatMap]
    exact ⟨β 0, h (β 0), List.mem_map.mpr ⟨Fin.tail β, mem_piList_of_forall_mem h (Fin.tail β),
      Fin.cons_self_tail β⟩⟩

/-- Single iteration of the Weldon lift-decode-project algorithm for a shift tuple
`β : Fin (t - 1) → F`: lifts `w` to `w' = weldonLiftWord w β`, queries `dec w'`, projects any
output `c'` via `weldonProjectWord hk c'`, and verifies Weldon code membership and strict distance
`< r`. -/
def weldonDecodeStep {t k : ℕ} {F K : Type*} [CommRing F] [DecidableEq F]
    [NatCast K] [LT K] [DecidableLT K]
    (ht : 1 ≤ t) (hk : 1 ≤ k) (a : Fin (t - 1) → Fin k → F) (r : K)
    (dec : (Fin (t * k) → F) → Option (Fin (t * k) → F))
    (w : Fin (t * (k - 1)) → F) (β : Fin (t - 1) → F) :
    Option (Fin (t * (k - 1)) → F) :=
  match dec (weldonLiftWord w β) with
  | none => none
  | some c' =>
    let c := weldonProjectWord hk c'
    if c = weldonProjectWord hk (tCirculantGenMatrix a *ᵥ snocZero (blockSlice c ⟨0, ht⟩)) ∧
        (hammingDist c w : K) < r then
      some c
    else
      none

/-- Defining equation for `weldonDecodeStep`. -/
theorem weldonDecodeStep_def {t k : ℕ} {F K : Type*} [CommRing F] [DecidableEq F]
    [NatCast K] [LT K] [DecidableLT K]
    (ht : 1 ≤ t) (hk : 1 ≤ k) (a : Fin (t - 1) → Fin k → F) (r : K)
    (dec : (Fin (t * k) → F) → Option (Fin (t * k) → F))
    (w : Fin (t * (k - 1)) → F) (β : Fin (t - 1) → F) :
    weldonDecodeStep ht hk a r dec w β =
      match dec (weldonLiftWord w β) with
      | none => none
      | some c' =>
        let c := weldonProjectWord hk c'
        if c = weldonProjectWord hk (tCirculantGenMatrix a *ᵥ snocZero (blockSlice c ⟨0, ht⟩)) ∧
            (hammingDist c w : K) < r then
          some c
        else
          none := rfl

/-- Computable list-driven decoder for `weldonCodeOfTCirculant`: searches `betas` in order via
`List.findSome?`, making at most `betas.length` oracle calls to `dec`. -/
def weldonDecodeWithList {t k : ℕ} {F K : Type*} [CommRing F] [DecidableEq F]
    [NatCast K] [LT K] [DecidableLT K]
    (ht : 1 ≤ t) (hk : 1 ≤ k) (a : Fin (t - 1) → Fin k → F) (r : K)
    (betas : List (Fin (t - 1) → F))
    (dec : (Fin (t * k) → F) → Option (Fin (t * k) → F))
    (w : Fin (t * (k - 1)) → F) : Option (Fin (t * (k - 1)) → F) :=
  betas.findSome? (weldonDecodeStep ht hk a r dec w)

/-- Defining equation for `weldonDecodeWithList`. -/
theorem weldonDecodeWithList_def {t k : ℕ} {F K : Type*} [CommRing F] [DecidableEq F]
    [NatCast K] [LT K] [DecidableLT K]
    (ht : 1 ≤ t) (hk : 1 ≤ k) (a : Fin (t - 1) → Fin k → F) (r : K)
    (betas : List (Fin (t - 1) → F))
    (dec : (Fin (t * k) → F) → Option (Fin (t * k) → F))
    (w : Fin (t * (k - 1)) → F) :
    weldonDecodeWithList ht hk a r betas dec w =
      betas.findSome? (weldonDecodeStep ht hk a r dec w) := rfl

/-- Decoder for `weldonCodeOfTCirculant` over an arbitrary finite field `F` and real decoding
radius `r : ℝ`, searching over `(Finset.univ : Finset (Fin (t - 1) → F)).toList`. -/
noncomputable def weldonDecode {t k : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ht : 1 ≤ t) (hk : 1 ≤ k) (a : Fin (t - 1) → Fin k → F) (r : ℝ)
    (dec : (Fin (t * k) → F) → Option (Fin (t * k) → F))
    (w : Fin (t * (k - 1)) → F) : Option (Fin (t * (k - 1)) → F) :=
  let _ : DecidableLT ℝ := Classical.decRel _
  weldonDecodeWithList ht hk a r (Finset.univ : Finset (Fin (t - 1) → F)).toList dec w

/-- Defining equation for `weldonDecode`. -/
theorem weldonDecode_def {t k : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ht : 1 ≤ t) (hk : 1 ≤ k) (a : Fin (t - 1) → Fin k → F) (r : ℝ)
    (dec : (Fin (t * k) → F) → Option (Fin (t * k) → F))
    (w : Fin (t * (k - 1)) → F) :
    weldonDecode ht hk a r dec w =
      (let _ : DecidableLT ℝ := Classical.decRel _
       weldonDecodeWithList ht hk a r
         (Finset.univ : Finset (Fin (t - 1) → F)).toList dec w) := rfl

/-- Specialization of `weldonDecode` to Wozencraft codes (`t = 2`) obtained from
`doubleCirculantCode a`. -/
noncomputable def wozencraftDecode {k : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hk : 1 ≤ k) (a : Fin k → F) (r : ℝ)
    (dec : (Fin (2 * k) → F) → Option (Fin (2 * k) → F))
    (w : Fin (2 * (k - 1)) → F) : Option (Fin (2 * (k - 1)) → F) :=
  weldonDecode (by decide) hk (fun _ ↦ a) r dec w

/-- Defining equation for `wozencraftDecode`. -/
theorem wozencraftDecode_def {k : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hk : 1 ≤ k) (a : Fin k → F) (r : ℝ)
    (dec : (Fin (2 * k) → F) → Option (Fin (2 * k) → F))
    (w : Fin (2 * (k - 1)) → F) :
    wozencraftDecode hk a r dec w = weldonDecode (by decide) hk (fun _ ↦ a) r dec w := rfl

/-- The finite set of lifted words `weldonLiftWord w β` queried by `weldonDecode` on input `w`. -/
def weldonQueryFinset {t k : ℕ} {F : Type*} [AddZeroClass F] [Fintype F] [DecidableEq F]
    (w : Fin (t * (k - 1)) → F) : Finset (Fin (t * k) → F) :=
  Finset.univ.image (weldonLiftWord w)

/-- Defining equation for `weldonQueryFinset`. -/
theorem weldonQueryFinset_def {t k : ℕ} {F : Type*} [AddZeroClass F] [Fintype F] [DecidableEq F]
    (w : Fin (t * (k - 1)) → F) :
    weldonQueryFinset w = Finset.univ.image (weldonLiftWord w) := rfl

/-- On every input word `w`, `weldonQueryFinset w` has cardinality at most
`Fintype.card F ^ (t - 1)`. -/
theorem card_weldonQueryFinset_le {t k : ℕ} {F : Type*} [AddZeroClass F] [Fintype F] [DecidableEq F]
    (w : Fin (t * (k - 1)) → F) :
    #(weldonQueryFinset w) ≤ Fintype.card F ^ (t - 1) := by
  rw [weldonQueryFinset_def]
  exact Finset.card_image_le.trans_eq (by rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin])

/-- `weldonDecodeWithList` queries `dec` only on `betas.map (weldonLiftWord w)` (at most
`betas.length` words). -/
theorem weldonDecodeWithList_congr_on_queries {t k : ℕ} {F K : Type*} [CommRing F] [DecidableEq F]
    [NatCast K] [LT K] [DecidableLT K]
    (ht : 1 ≤ t) (hk : 1 ≤ k) (a : Fin (t - 1) → Fin k → F) (r : K)
    (betas : List (Fin (t - 1) → F))
    {dec₁ dec₂ : (Fin (t * k) → F) → Option (Fin (t * k) → F)}
    {w : Fin (t * (k - 1)) → F}
    (h_eq : ∀ w' ∈ betas.map (weldonLiftWord w), dec₁ w' = dec₂ w') :
    weldonDecodeWithList ht hk a r betas dec₁ w =
      weldonDecodeWithList ht hk a r betas dec₂ w := by
  induction betas with
  | nil => rfl
  | cons β bs ih =>
    have hhead : dec₁ (weldonLiftWord w β) = dec₂ (weldonLiftWord w β) :=
      h_eq _ List.mem_cons_self
    have hstep : weldonDecodeStep ht hk a r dec₁ w β = weldonDecodeStep ht hk a r dec₂ w β := by
      rw [weldonDecodeStep_def, weldonDecodeStep_def, hhead]
    rw [weldonDecodeWithList_def, weldonDecodeWithList_def, List.findSome?_cons,
      List.findSome?_cons, hstep]
    cases weldonDecodeStep ht hk a r dec₂ w β with
    | none => exact ih fun w' hw' ↦ h_eq w' (List.mem_cons_of_mem _ hw')
    | some _ => rfl

/-- `weldonDecode` queries `dec` only on `weldonQueryFinset w` (at most
`Fintype.card F ^ (t - 1)` words). -/
theorem weldonDecode_congr_on_queries {t k : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ht : 1 ≤ t) (hk : 1 ≤ k) (a : Fin (t - 1) → Fin k → F) (r : ℝ)
    {dec₁ dec₂ : (Fin (t * k) → F) → Option (Fin (t * k) → F)}
    {w : Fin (t * (k - 1)) → F}
    (h_eq : ∀ w' ∈ weldonQueryFinset w, dec₁ w' = dec₂ w') :
    weldonDecode ht hk a r dec₁ w = weldonDecode ht hk a r dec₂ w := by
  rw [weldonDecode_def, weldonDecode_def]
  refine weldonDecodeWithList_congr_on_queries ht hk a r _ fun w' hw' ↦ h_eq w' ?_
  obtain ⟨β, _, rfl⟩ := List.mem_map.mp hw'
  exact Finset.mem_image.mpr ⟨β, Finset.mem_univ β, rfl⟩

/-- **Bounded-distance correctness of `weldonDecodeWithList`**: when `betas` contains every tuple in
`Fin (t - 1) → F`, `tCirculantCode a` is $(t, d)$-balanced, `r ≤ d / 2`, and `dec` is a
bounded-distance decoder of radius `r` for `tCirculantCode a`, `weldonDecodeWithList` is a
bounded-distance decoder of radius `r` for `weldonCodeOfTCirculant t hk hprim a`. -/
theorem isBoundedDistDecoder_weldonDecodeWithList_of_le {t k : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] [DecidableLT ℝ] {d r : ℝ} (ht : 1 ≤ t) (hk : k.Prime)
    (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    {a : Fin (t - 1) → Fin k → F}
    (hbal : IsBlockBalancedCode t d (tCirculantCode a : Set (Fin (t * k) → F))) (hr : r ≤ d / 2)
    {betas : List (Fin (t - 1) → F)} (hbetas : ∀ β : Fin (t - 1) → F, β ∈ betas)
    {dec : (Fin (t * k) → F) → Option (Fin (t * k) → F)}
    (hdec : IsBoundedDistDecoder (tCirculantCode a : Set (Fin (t * k) → F)) r dec) :
    IsBoundedDistDecoder
      (weldonCodeOfTCirculant t hk hprim a : Set (Fin (t * (k - 1)) → F)) r
      (weldonDecodeWithList ht hk.one_le a r betas dec) := by
  have : Fact (Irreducible (primeCyclotomicPoly F k)) := ⟨irreducible_primeCyclotomicPoly hk hprim⟩
  have hsound : ∀ w y, weldonDecodeWithList ht hk.one_le a r betas dec w = some y →
      y ∈ weldonCodeOfTCirculant t hk hprim a ∧ (hammingDist w y : ℝ) < r := fun w y hy ↦ by
    rw [weldonDecodeWithList_def] at hy
    obtain ⟨β, -, hstep⟩ := List.exists_of_findSome?_eq_some hy
    rw [weldonDecodeStep_def] at hstep
    cases h_opt : dec (weldonLiftWord w β) with
    | none => rw [h_opt] at hstep; cases hstep
    | some c' =>
      rw [h_opt] at hstep
      dsimp only at hstep
      split_ifs at hstep with hcond
      injection hstep with hy_eq; subst hy_eq
      exact ⟨(mem_weldonCodeOfTCirculant_iff_eq_weldonProjectWord ht hk hprim).mpr hcond.1,
        by rw [hammingDist_comm]; exact hcond.2⟩
  refine ⟨hsound, fun w c hc hwc ↦ ?_⟩
  change c ∈ weldonCodeOfTCirculant t hk hprim a at hc
  have hc_mem := hc
  rw [weldonCodeOfTCirculant_eq_tWeldonCode, mem_tWeldonCode_iff] at hc
  obtain ⟨m, hm⟩ := hc
  obtain ⟨hc'_mem, -, -, hproj, -, hlift⟩ :=
    tWeldonLinearMap_eq_weldonProjectWord_tCirculant ht hk hprim a m
  rw [hm] at hproj hlift
  let φ := AdjoinRoot.sumRangeXPowCoeffEquiv F hk.one_le
  let β : Fin (t - 1) → F := fun i ↦
    blockSlice (tCirculantGenMatrix a *ᵥ snocZero (φ m))
      ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩ ⟨k - 1, Nat.sub_lt hk.pos Nat.one_pos⟩
  have hdist_lift : (hammingDist (weldonLiftWord w β) (weldonLiftWord c β) : ℝ) < r := by
    rwa [hammingDist_weldonLiftWord hk.one_le]
  have hdec_eq : dec (weldonLiftWord w β) = some (tCirculantGenMatrix a *ᵥ snocZero (φ m)) := by
    rw [hlift]; exact hdec.eq_some_of_dist_lt (hlift ▸ hc'_mem) hdist_lift
  have hstep_c : weldonDecodeStep ht hk.one_le a r dec w β = some c := by
    rw [weldonDecodeStep_def, hdec_eq]
    dsimp only
    rw [← hproj]
    have hc_chk := (mem_weldonCodeOfTCirculant_iff_eq_weldonProjectWord ht hk hprim).mp hc_mem
    have hcw : (hammingDist c w : ℝ) < r := by rwa [hammingDist_comm]
    split_ifs with hP
    · rfl
    · exact absurd ⟨hc_chk, hcw⟩ hP
  have hnot_none : weldonDecodeWithList ht hk.one_le a r betas dec w ≠ none := fun hnone ↦ by
    rw [weldonDecodeWithList_def, List.findSome?_eq_none_iff] at hnone
    exact Option.some_ne_none c (hstep_c.symm.trans (hnone β (hbetas β)))
  obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp hnot_none
  obtain ⟨hy_mem, hwy⟩ := hsound w y hy
  suffices hyc : y = c by rwa [hyc] at hy
  by_contra hne
  have hmin := le_hammingMinDist_weldonCodeOfTCirculant hk hprim hbal
  have hdist_ge : d ≤ (hammingDist y c : ℝ) :=
    hmin.trans (Nat.cast_le.mpr (Set.hammingMinDist_le hy_mem hc_mem hne))
  have htri : (hammingDist y c : ℝ) ≤ (hammingDist y w : ℝ) + (hammingDist w c : ℝ) := by
    exact_mod_cast hammingDist_triangle y w c
  rw [hammingDist_comm y w] at htri
  linarith

/-- **Bounded-distance correctness of computable `weldonDecodeWithList` over rational radii
`r : ℚ`**. -/
theorem isBoundedDistDecoder_weldonDecodeWithList_rat {t k : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d : ℝ} {r : ℚ} (ht : 1 ≤ t) (hk : k.Prime)
    (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    {a : Fin (t - 1) → Fin k → F}
    (hbal : IsBlockBalancedCode t d (tCirculantCode a : Set (Fin (t * k) → F)))
    (hr : (r : ℝ) ≤ d / 2)
    {betas : List (Fin (t - 1) → F)} (hbetas : ∀ β : Fin (t - 1) → F, β ∈ betas)
    {dec : (Fin (t * k) → F) → Option (Fin (t * k) → F)}
    (hdec : IsBoundedDistDecoder (tCirculantCode a : Set (Fin (t * k) → F)) (r : ℝ) dec) :
    IsBoundedDistDecoder
      (weldonCodeOfTCirculant t hk hprim a : Set (Fin (t * (k - 1)) → F)) (r : ℝ)
      (weldonDecodeWithList ht hk.one_le a r betas dec) := by
  let _ : DecidableLT ℝ := Classical.decRel _
  have heq : weldonDecodeWithList ht hk.one_le a r betas dec =
      weldonDecodeWithList ht hk.one_le a (r : ℝ) betas dec := by
    ext w y
    have hstep : weldonDecodeStep ht hk.one_le a r dec w =
        weldonDecodeStep ht hk.one_le a (r : ℝ) dec w := by
      ext β
      rw [weldonDecodeStep_def, weldonDecodeStep_def]
      cases dec (weldonLiftWord w β) with
      | none => rfl
      | some c' =>
        dsimp only
        have hlt_iff :
            ((hammingDist (weldonProjectWord hk.one_le c') w : ℚ) < r) ↔
              ((hammingDist (weldonProjectWord hk.one_le c') w : ℝ) < (r : ℝ)) := by
          exact_mod_cast Iff.rfl
        simp only [hlt_iff]
    rw [weldonDecodeWithList_def, weldonDecodeWithList_def, hstep]
  rw [heq]
  exact isBoundedDistDecoder_weldonDecodeWithList_of_le ht hk hprim hbal hr hbetas hdec

/-- **Bounded-distance correctness of `weldonDecode` for general radius `r ≤ d / 2`**. -/
theorem isBoundedDistDecoder_weldonDecode_of_le {t k : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d r : ℝ} (ht : 1 ≤ t) (hk : k.Prime)
    (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    {a : Fin (t - 1) → Fin k → F}
    (hbal : IsBlockBalancedCode t d (tCirculantCode a : Set (Fin (t * k) → F))) (hr : r ≤ d / 2)
    {dec : (Fin (t * k) → F) → Option (Fin (t * k) → F)}
    (hdec : IsBoundedDistDecoder (tCirculantCode a : Set (Fin (t * k) → F)) r dec) :
    IsBoundedDistDecoder
      (weldonCodeOfTCirculant t hk hprim a : Set (Fin (t * (k - 1)) → F)) r
      (weldonDecode ht hk.one_le a r dec) := by
  have heq := funext (weldonDecode_def ht hk.one_le a r dec)
  rw [heq]
  let _ : DecidableLT ℝ := Classical.decRel _
  exact isBoundedDistDecoder_weldonDecodeWithList_of_le ht hk hprim hbal hr
    (fun β ↦ Finset.mem_toList.mpr (Finset.mem_univ β)) hdec

/-- **Bounded-distance correctness of `weldonDecode` at half the balanced distance `d / 2`**. -/
theorem isBoundedDistDecoder_weldonDecode {t k : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d : ℝ} (ht : 1 ≤ t) (hk : k.Prime)
    (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    {a : Fin (t - 1) → Fin k → F}
    (hbal : IsBlockBalancedCode t d (tCirculantCode a : Set (Fin (t * k) → F)))
    {dec : (Fin (t * k) → F) → Option (Fin (t * k) → F)}
    (hdec : IsBoundedDistDecoder (tCirculantCode a : Set (Fin (t * k) → F)) (d / 2) dec) :
    IsBoundedDistDecoder
      (weldonCodeOfTCirculant t hk hprim a : Set (Fin (t * (k - 1)) → F)) (d / 2)
      (weldonDecode ht hk.one_le a (d / 2) dec) :=
  isBoundedDistDecoder_weldonDecode_of_le ht hk hprim hbal le_rfl hdec

/-- Whenever `∀ β, β ∈ betas`, `(r : ℝ) ≤ d / 2`, `tCirculantCode a` is $(t, d)$-balanced, and
`dec` is a bounded-distance decoder of radius `(r : ℝ)`, the computable decoder
`weldonDecodeWithList` agrees identically with `weldonDecode`. -/
theorem weldonDecodeWithList_eq_weldonDecode {t k : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d : ℝ} {r : ℚ} (ht : 1 ≤ t) (hk : k.Prime)
    (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    {a : Fin (t - 1) → Fin k → F}
    (hbal : IsBlockBalancedCode t d (tCirculantCode a : Set (Fin (t * k) → F)))
    (hr : (r : ℝ) ≤ d / 2)
    {betas : List (Fin (t - 1) → F)} (hbetas : ∀ β : Fin (t - 1) → F, β ∈ betas)
    {dec : (Fin (t * k) → F) → Option (Fin (t * k) → F)}
    (hdec : IsBoundedDistDecoder (tCirculantCode a : Set (Fin (t * k) → F)) (r : ℝ) dec) :
    weldonDecodeWithList ht hk.one_le a r betas dec =
      weldonDecode ht hk.one_le a (r : ℝ) dec :=
  (isBoundedDistDecoder_weldonDecodeWithList_rat ht hk hprim hbal hr hbetas hdec).unique
    (isBoundedDistDecoder_weldonDecode_of_le ht hk hprim hbal hr hdec)

/-- **Bounded-distance correctness of `wozencraftDecode` for double-circulant codes**. -/
theorem isBoundedDistDecoder_wozencraftDecode {k : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d : ℝ} (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    {a : Fin k → F}
    (hbal : IsBlockBalancedCode 2 d (doubleCirculantCode a : Set (Fin (2 * k) → F)))
    {dec : (Fin (2 * k) → F) → Option (Fin (2 * k) → F)}
    (hdec : IsBoundedDistDecoder (doubleCirculantCode a : Set (Fin (2 * k) → F)) (d / 2) dec) :
    IsBoundedDistDecoder
      (wozencraftCodeOfDoubleCirculant hk hprim a : Set (Fin (2 * (k - 1)) → F)) (d / 2)
      (wozencraftDecode hk.one_le a (d / 2) dec) := by
  rw [doubleCirculantCode_eq_tCirculantCode] at hbal hdec
  rw [wozencraftCodeOfDoubleCirculant_def, funext (wozencraftDecode_def hk.one_le a (d / 2) dec)]
  exact isBoundedDistDecoder_weldonDecode (by decide) hk hprim hbal hdec

end WeldonDecoder

/-! ### 4. Main Transformation Theorems and Concrete Intended-Domain Witness -/

section MainTransform

/-- **Pointwise $t$-circulant to $t$-Weldon transformation**: for any finite field `F`, prime `k`
such that `Fintype.card F` is a primitive root modulo `k`, and $(t, d)$-balanced $t$-circulant code
`D : LinearCode F (Fin (t * k))`, there exist a $t$-Weldon code
`W : LinearCode F (Fin (t * (k - 1)))` of minimum distance at least `d` and an oracle-decoder
transformation `decW` making at most `Fintype.card F ^ (t - 1)` oracle queries per input word that
maps any `(d / 2)`-bounded-distance decoder for `D` to a `(d / 2)`-bounded-distance decoder for
`W`. -/
theorem exists_tWeldonCode_of_isTCirculantCode {t k : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d : ℝ} (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    {D : LinearCode F (Fin (t * k))} (hD : IsTCirculantCode t D)
    (hbal : IsBlockBalancedCode t d (D : Set (Fin (t * k) → F))) :
    ∃ (W : LinearCode F (Fin (t * (k - 1))))
      (decW : ((Fin (t * k) → F) → Option (Fin (t * k) → F)) →
        (Fin (t * (k - 1)) → F) → Option (Fin (t * (k - 1)) → F)),
      IsTWeldonCode t W ∧
      d ≤ ((W : Set (Fin (t * (k - 1)) → F)).hammingMinDist : ℝ) ∧
      (∀ dec, IsBoundedDistDecoder (D : Set (Fin (t * k) → F)) (d / 2) dec →
        IsBoundedDistDecoder (W : Set (Fin (t * (k - 1)) → F)) (d / 2) (decW dec)) ∧
      (∀ w : Fin (t * (k - 1)) → F, ∃ Q : Finset (Fin (t * k) → F),
        #Q ≤ Fintype.card F ^ (t - 1) ∧
        ∀ dec₁ dec₂, (∀ w' ∈ Q, dec₁ w' = dec₂ w') → decW dec₁ w = decW dec₂ w) := by
  obtain ⟨ht, a, rfl⟩ := hD
  exact ⟨weldonCodeOfTCirculant t hk hprim a,
    fun dec w ↦ weldonDecode ht hk.one_le a (d / 2) dec w,
    isTWeldonCode_weldonCodeOfTCirculant ht hk hprim a,
    le_hammingMinDist_weldonCodeOfTCirculant hk hprim hbal,
    fun dec hdec ↦ isBoundedDistDecoder_weldonDecode ht hk hprim hbal hdec,
    fun w ↦ ⟨weldonQueryFinset w, card_weldonQueryFinset_le w,
      fun dec₁ dec₂ h_eq ↦ weldonDecode_congr_on_queries ht hk.one_le a (d / 2) h_eq⟩⟩

/-- **Pointwise double-circulant to Wozencraft transformation**: specialization of
`exists_tWeldonCode_of_isTCirculantCode` to `t = 2`, producing a Wozencraft code of distance at
least `d` and an oracle-decoder transformation making at most `Fintype.card F` queries per input
word. -/
theorem exists_wozencraftCode_of_isDoubleCirculantCode {k : ℕ} {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {d : ℝ} (hk : k.Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card F) k)
    {D : LinearCode F (Fin (2 * k))} (hD : IsDoubleCirculantCode D)
    (hbal : IsBlockBalancedCode 2 d (D : Set (Fin (2 * k) → F))) :
    ∃ (W : LinearCode F (Fin (2 * (k - 1))))
      (decW : ((Fin (2 * k) → F) → Option (Fin (2 * k) → F)) →
        (Fin (2 * (k - 1)) → F) → Option (Fin (2 * (k - 1)) → F)),
      IsWozencraftCode W ∧
      d ≤ ((W : Set (Fin (2 * (k - 1)) → F)).hammingMinDist : ℝ) ∧
      (∀ dec, IsBoundedDistDecoder (D : Set (Fin (2 * k) → F)) (d / 2) dec →
        IsBoundedDistDecoder (W : Set (Fin (2 * (k - 1)) → F)) (d / 2) (decW dec)) ∧
      (∀ w : Fin (2 * (k - 1)) → F, ∃ Q : Finset (Fin (2 * k) → F),
        #Q ≤ Fintype.card F ∧
        ∀ dec₁ dec₂, (∀ w' ∈ Q, dec₁ w' = dec₂ w') → decW dec₁ w = decW dec₂ w) := by
  rw [isDoubleCirculantCode_def] at hD
  obtain ⟨W, decW, hW, hdist, hdec, hQ⟩ :=
    exists_tWeldonCode_of_isTCirculantCode hk hprim hD hbal
  refine ⟨W, decW, hW, hdist, hdec, fun w ↦ ?_⟩
  obtain ⟨Q, hcard, hcongr⟩ := hQ w
  exact ⟨Q, by simpa using hcard, hcongr⟩

private lemma infinite_blockLengths_of_infinite {t : ℕ} {I : Set ℕ} (ht : 1 ≤ t)
    (hI_inf : I.Infinite) (hI_one : ∀ k ∈ I, 1 ≤ k) :
    ((fun k ↦ t * (k - 1)) '' I).Infinite := by
  refine hI_inf.image fun k₁ hk₁ k₂ hk₂ heq ↦ ?_
  have hsub : k₁ - 1 = k₂ - 1 := Nat.mul_left_cancel (by omega : 0 < t) heq
  have hk₁_ge := hI_one k₁ hk₁
  have hk₂_ge := hI_one k₂ hk₂
  omega

/-- **Explicit constructive infinite-family circulant-to-Weldon transformation**: given an infinite
set of primes `I` modulo each of which `Fintype.card F` is a primitive root and an explicit family
of circulant first-column tuples `a : ∀ k, Fin (t - 1) → Fin k → F` (`2 ≤ t`) such that
`tCirculantCode (a k)` is `(t, d k)`-balanced for every `k ∈ I`, the explicit family
`weldonCodeOfTCirculant t (hI k hk).1 (hI k hk).2 (a k)` realizes infinitely many block lengths, is
a $t$-Weldon code of distance at least `d k`, and is `(d k / 2)`-decoded by `weldonDecode` using at
most `Fintype.card F ^ (t - 1)` oracle calls to any `(d k / 2)`-decoder for `tCirculantCode (a k)`.
-/
theorem weldonCodeOfTCirculant_family {t : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ht : 2 ≤ t) {I : Set ℕ} (hI_inf : I.Infinite)
    (hI : ∀ k ∈ I, k.Prime ∧ Nat.IsPrimitiveRootMod (Fintype.card F) k)
    {d : ℕ → ℝ} (a : ∀ k : ℕ, Fin (t - 1) → Fin k → F)
    (hbal : ∀ k ∈ I, IsBlockBalancedCode t (d k) (tCirculantCode (a k) : Set (Fin (t * k) → F))) :
    ((fun k ↦ t * (k - 1)) '' I).Infinite ∧
      ∀ (k : ℕ) (hk : k ∈ I),
        let W := weldonCodeOfTCirculant t (hI k hk).1 (hI k hk).2 (a k)
        let decW := weldonDecode (le_trans (by decide : 1 ≤ 2) ht) (hI k hk).1.one_le
          (a k) (d k / 2)
        IsTWeldonCode t W ∧
          d k ≤ ((W : Set (Fin (t * (k - 1)) → F)).hammingMinDist : ℝ) ∧
          (∀ dec, IsBoundedDistDecoder (tCirculantCode (a k) : Set (Fin (t * k) → F))
              (d k / 2) dec →
            IsBoundedDistDecoder (W : Set (Fin (t * (k - 1)) → F)) (d k / 2) (decW dec)) ∧
          (∀ w : Fin (t * (k - 1)) → F,
            #(weldonQueryFinset w) ≤ Fintype.card F ^ (t - 1) ∧
            ∀ dec₁ dec₂,
              (∀ w' ∈ weldonQueryFinset w, dec₁ w' = dec₂ w') → decW dec₁ w = decW dec₂ w) := by
  have ht1 : 1 ≤ t := le_trans (by decide : 1 ≤ 2) ht
  exact ⟨infinite_blockLengths_of_infinite ht1 hI_inf (fun k hk ↦ (hI k hk).1.one_le),
    fun k hk ↦ ⟨isTWeldonCode_weldonCodeOfTCirculant ht1 (hI k hk).1 (hI k hk).2 (a k),
      le_hammingMinDist_weldonCodeOfTCirculant (hI k hk).1 (hI k hk).2 (hbal k hk),
      fun dec hdec ↦
        isBoundedDistDecoder_weldonDecode ht1 (hI k hk).1 (hI k hk).2 (hbal k hk) hdec,
      fun w ↦ ⟨card_weldonQueryFinset_le w, fun dec₁ dec₂ h_eq ↦
        weldonDecode_congr_on_queries ht1 (hI k hk).1.one_le (a k) (d k / 2) h_eq⟩⟩⟩

/-- **From circulant codes to the Weldon ensemble (infinite-prime-sequence family form)**: let `F`
be a finite field, `2 ≤ t`, and `I ⊆ ℕ` an infinite set of primes such that `Fintype.card F` is a
primitive root modulo every `k ∈ I`. Given any family `D : ∀ k, LinearCode F (Fin (t * k))` such
that for every `k ∈ I`, `D k` is a `(t, d k)`-balanced $t$-circulant code, there exist a family
`W : ∀ k, LinearCode F (Fin (t * (k - 1)))` of infinitely many block lengths and an oracle-decoder
transformation `decW` such that for every `k ∈ I`, `W k` is a $t$-Weldon code of distance at least
`d k` and `decW k` turns any `(d k / 2)`-bounded-distance decoder for `D k` into a
`(d k / 2)`-bounded-distance decoder for `W k` using at most `Fintype.card F ^ (t - 1)` oracle
calls per input word. -/
theorem tCirculant_to_tWeldon_family {t : ℕ} {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (ht : 2 ≤ t) {I : Set ℕ} (hI_inf : I.Infinite)
    (hI : ∀ k ∈ I, k.Prime ∧ Nat.IsPrimitiveRootMod (Fintype.card F) k)
    {d : ℕ → ℝ} {D : ∀ k : ℕ, LinearCode F (Fin (t * k))}
    (hD : ∀ k ∈ I, IsTCirculantCode t (D k) ∧
      IsBlockBalancedCode t (d k) (D k : Set (Fin (t * k) → F))) :
    ((fun k ↦ t * (k - 1)) '' I).Infinite ∧
      ∃ (W : ∀ k : ℕ, LinearCode F (Fin (t * (k - 1))))
        (decW : ∀ k : ℕ, ((Fin (t * k) → F) → Option (Fin (t * k) → F)) →
          (Fin (t * (k - 1)) → F) → Option (Fin (t * (k - 1)) → F)),
        ∀ k ∈ I,
          IsTWeldonCode t (W k) ∧
          d k ≤ ((W k : Set (Fin (t * (k - 1)) → F)).hammingMinDist : ℝ) ∧
          (∀ dec, IsBoundedDistDecoder (D k : Set (Fin (t * k) → F)) (d k / 2) dec →
            IsBoundedDistDecoder (W k : Set (Fin (t * (k - 1)) → F)) (d k / 2) (decW k dec)) ∧
          (∀ w : Fin (t * (k - 1)) → F, ∃ Q : Finset (Fin (t * k) → F),
            #Q ≤ Fintype.card F ^ (t - 1) ∧
            ∀ dec₁ dec₂, (∀ w' ∈ Q, dec₁ w' = dec₂ w') → decW k dec₁ w = decW k dec₂ w) := by
  classical
  have ht1 : 1 ≤ t := le_trans (by decide : 1 ≤ 2) ht
  refine ⟨infinite_blockLengths_of_infinite ht1 hI_inf (fun k hk ↦ (hI k hk).1.one_le), ?_⟩
  let W : ∀ k : ℕ, LinearCode F (Fin (t * (k - 1))) := fun k ↦
    if hk : k ∈ I then
      (exists_tWeldonCode_of_isTCirculantCode (hI k hk).1 (hI k hk).2
        (hD k hk).1 (hD k hk).2).choose
    else ⊥
  let decW : ∀ k : ℕ, ((Fin (t * k) → F) → Option (Fin (t * k) → F)) →
      (Fin (t * (k - 1)) → F) → Option (Fin (t * (k - 1)) → F) := fun k ↦
    if hk : k ∈ I then
      (exists_tWeldonCode_of_isTCirculantCode (hI k hk).1 (hI k hk).2
        (hD k hk).1 (hD k hk).2).choose_spec.choose
    else fun _ _ ↦ none
  refine ⟨W, decW, fun k hk ↦ ?_⟩
  dsimp only [W, decW]
  simp only [hk, ↓reduceDIte]
  exact (exists_tWeldonCode_of_isTCirculantCode (hI k hk).1 (hI k hk).2
    (hD k hk).1 (hD k hk).2).choose_spec.choose_spec

/-- **Concrete intended-domain witness at $F = \mathbb{F}_2$, $t = 2$, $k = 5$**:
1. $k = 5$ is prime and $2 = \lvert \mathbb{F}_2 \rvert$ is a primitive root modulo $5$;
2. `D = doubleCirculantCode ![1, 1, 0, 0, 0]` is a $(2, 3)$-balanced double-circulant code in
   `Fin 10 → ZMod 2`;
3. `W = wozencraftCodeOfDoubleCirculant ... ![1, 1, 0, 0, 0]` is a $[8, 4, 3]_2$ Wozencraft code in
   `Fin 8 → ZMod 2`;
4. the computable decoder `weldonDecodeWithList` (with rational radius `3 / 2` and `2 = 2 ^ (2 - 1)`
   candidate shifts `piList [0, 1] 1`) is a bounded-distance decoder of radius `3 / 2` for `W` that
   genuinely corrects a corrupted word `w ∉ W` at Hamming distance `1 < 3 / 2` back to a nonzero
   codeword `c ∈ W`. -/
theorem wozencraftTransform_witness_zmod_two_five :
    ∃ (hk : (5 : ℕ).Prime) (hprim : Nat.IsPrimitiveRootMod (Fintype.card (ZMod 2)) 5),
      let a : Fin 5 → ZMod 2 := ![1, 1, 0, 0, 0]
      let D := doubleCirculantCode a
      let W := wozencraftCodeOfDoubleCirculant hk hprim a
      IsDoubleCirculantCode D ∧
      IsBlockBalancedCode 2 3 (D : Set (Fin (2 * 5) → ZMod 2)) ∧
      IsWozencraftCode W ∧
      Module.finrank (ZMod 2) W = 4 ∧
      (W : Set (Fin (2 * 4) → ZMod 2)).hammingMinDist = 3 ∧
      ∃ (decD : (Fin (2 * 5) → ZMod 2) → Option (Fin (2 * 5) → ZMod 2))
        (betas : List (Fin (2 - 1) → ZMod 2)),
        betas.length = Fintype.card (ZMod 2) ^ (2 - 1) ∧
        IsBoundedDistDecoder (D : Set (Fin (2 * 5) → ZMod 2)) ((3 : ℝ) / 2) decD ∧
        IsBoundedDistDecoder (W : Set (Fin (2 * 4) → ZMod 2)) ((3 : ℝ) / 2)
          (weldonDecodeWithList (by decide) (by decide) (fun _ ↦ a) (3 / 2 : ℚ) betas decD) ∧
        ∃ c ∈ W, c ≠ 0 ∧ ∃ w : Fin (2 * 4) → ZMod 2,
          w ∉ W ∧ hammingDist w c = 1 ∧
          weldonDecodeWithList (by decide) (by decide) (fun _ ↦ a) (3 / 2 : ℚ) betas decD w =
            some c := by
  have hk : (5 : ℕ).Prime := by decide
  have hprim : Nat.IsPrimitiveRootMod (Fintype.card (ZMod 2)) 5 := by rw [ZMod.card]; decide
  refine ⟨hk, hprim, ?_⟩
  let a : Fin 5 → ZMod 2 := ![1, 1, 0, 0, 0]
  let D : LinearCode (ZMod 2) (Fin (2 * 5)) := doubleCirculantCode a
  let W : LinearCode (ZMod 2) (Fin (2 * 4)) := wozencraftCodeOfDoubleCirculant hk hprim a
  have hbal : IsBlockBalancedCode 2 3 (D : Set (Fin (2 * 5) → ZMod 2)) := by
    rw [isBlockBalancedCode_two_iff]
    intro c hc hc0
    have hsnd := mem_doubleCirculantCode_iff.mp hc
    have hfst0 : fstBlock c ≠ 0 := fun h0 ↦ hc0 <|
      eq_of_fstBlock_eq_of_sndBlock_eq h0 (by rw [hsnd, h0, Matrix.mulVec_zero, sndBlock_zero])
    have hcheck : ∀ m : Fin 5 → ZMod 2, m ≠ 0 →
        3 ≤ hammingNorm m +
          balancedWeight (Matrix.circulant (![1, 1, 0, 0, 0] : Fin 5 → ZMod 2) *ᵥ m) := by decide
    rw [hsnd]; exact_mod_cast hcheck (fstBlock c) hfst0
  have hmin_ge : 3 ≤ (W : Set (Fin (2 * 4) → ZMod 2)).hammingMinDist := by
    exact_mod_cast le_hammingMinDist_wozencraftCodeOfDoubleCirculant hk hprim hbal
  let c₀ : Fin (2 * 4) → ZMod 2 := pairBlocks ![1, 0, 0, 0] ![1, 1, 0, 0]
  have hc₀_mem : c₀ ∈ W := by
    change c₀ ∈ wozencraftCodeOfDoubleCirculant hk hprim a
    rw [wozencraftCodeOfDoubleCirculant_def,
      mem_weldonCodeOfTCirculant_iff_eq_weldonProjectWord (by decide) hk hprim,
      Subsingleton.elim hk.one_le (by decide : 1 ≤ 5)]
    dsimp only [c₀, a]; decide
  have hc₀_ne : c₀ ≠ 0 := by rw [ne_eq, pairBlocks_eq_zero_iff]; decide
  have hdist_W : (W : Set (Fin (2 * 4) → ZMod 2)).hammingMinDist = 3 :=
    le_antisymm ((Set.hammingMinDist_le_hammingNorm W.zero_mem hc₀_mem hc₀_ne).trans_eq
      (by rw [hammingNorm_pairBlocks]; decide)) hmin_ge
  let msgs : List (Fin 5 → ZMod 2) := piList [0, 1] 5
  have hmsgs : ∀ m : Fin 5 → ZMod 2, m ∈ msgs :=
    mem_piList_of_forall_mem (by decide : ∀ x : ZMod 2, x ∈ ([0, 1] : List (ZMod 2)))
  let decD : (Fin (2 * 5) → ZMod 2) → Option (Fin (2 * 5) → ZMod 2) := fun w ↦
    (msgs.find? fun m ↦
      hammingDist w (pairBlocks m (Matrix.circulant a *ᵥ m)) < 2).map fun m ↦
        pairBlocks m (Matrix.circulant a *ᵥ m)
  have hlt_iff : ∀ n : ℕ, (n : ℝ) < (3 : ℝ) / 2 ↔ n < 2 := fun n ↦
    ⟨fun h ↦ by
      have h2 : 2 * n < 3 := by
        exact_mod_cast (show ((2 * n : ℕ) : ℝ) < 3 by push_cast; linarith)
      omega,
     fun h ↦ by
      have hr : (n : ℝ) ≤ 1 := by exact_mod_cast (show n ≤ 1 by omega)
      linarith⟩
  have hdecD : IsBoundedDistDecoder (D : Set (Fin (2 * 5) → ZMod 2)) ((3 : ℝ) / 2) decD := by
    have hsoundD : ∀ w y, decD w = some y → y ∈ D ∧ (hammingDist w y : ℝ) < (3 : ℝ) / 2 := by
      intro w y hy
      dsimp only [decD] at hy
      rw [Option.map_eq_some_iff] at hy
      obtain ⟨m, hm, rfl⟩ := hy
      have hlt : hammingDist w (pairBlocks m (Matrix.circulant a *ᵥ m)) < 2 := by
        simpa using (List.find?_eq_some_iff_append.mp hm).1
      exact ⟨mem_doubleCirculantCode_iff.mpr (by simp), (hlt_iff _).mpr hlt⟩
    refine ⟨hsoundD, fun w c hc hwc ↦ ?_⟩
    have hsnd := mem_doubleCirculantCode_iff.mp hc
    have hc_eq : pairBlocks (fstBlock c) (Matrix.circulant a *ᵥ fstBlock c) = c := by
      rw [← hsnd, pairBlocks_fstBlock_sndBlock]
    have hlt_c :
        hammingDist w (pairBlocks (fstBlock c) (Matrix.circulant a *ᵥ fstBlock c)) < 2 := by
      rw [hc_eq]; exact (hlt_iff _).mp hwc
    have hfind_ne : (msgs.find? fun m ↦
        hammingDist w (pairBlocks m (Matrix.circulant a *ᵥ m)) < 2) ≠ none := fun hnone ↦
      List.find?_eq_none.mp hnone (fstBlock c) (hmsgs (fstBlock c)) (decide_eq_true hlt_c)
    obtain ⟨m', hm'⟩ := Option.ne_none_iff_exists'.mp hfind_ne
    have hy_some : decD w = some (pairBlocks m' (Matrix.circulant a *ᵥ m')) := by
      dsimp only [decD]; rw [hm', Option.map_some]
    obtain ⟨hy_mem, hwy⟩ := hsoundD w _ hy_some
    suffices heq : pairBlocks m' (Matrix.circulant a *ᵥ m') = c by rwa [heq] at hy_some
    by_contra hne
    have hdiff_mem : -pairBlocks m' (Matrix.circulant a *ᵥ m') + c ∈ D :=
      D.add_mem (D.neg_mem hy_mem) hc
    have hdiff_ne : -pairBlocks m' (Matrix.circulant a *ᵥ m') + c ≠ 0 :=
      fun h0 ↦ hne (neg_add_eq_zero.mp h0)
    have hge3 : (3 : ℝ) ≤ (hammingDist (pairBlocks m' (Matrix.circulant a *ᵥ m')) c : ℝ) := by
      rw [hammingDist_eq_hammingNorm]
      exact hbal.le_hammingNorm hdiff_mem hdiff_ne
    have htri : (hammingDist (pairBlocks m' (Matrix.circulant a *ᵥ m')) c : ℝ) ≤
        (hammingDist (pairBlocks m' (Matrix.circulant a *ᵥ m')) w : ℝ) +
          (hammingDist w c : ℝ) := by
      exact_mod_cast hammingDist_triangle _ w c
    rw [hammingDist_comm _ w] at htri
    linarith
  let betas : List (Fin (2 - 1) → ZMod 2) := piList [0, 1] (2 - 1)
  have hbetas_len : betas.length = Fintype.card (ZMod 2) ^ (2 - 1) := by simp [betas, ZMod.card]
  have hbetas_mem : ∀ β : Fin (2 - 1) → ZMod 2, β ∈ betas :=
    mem_piList_of_forall_mem (by decide : ∀ x : ZMod 2, x ∈ ([0, 1] : List (ZMod 2)))
  have hbal_t : IsBlockBalancedCode 2 3
      (tCirculantCode (t := 2) (fun _ ↦ a) : Set (Fin (2 * 5) → ZMod 2)) := by
    rwa [← doubleCirculantCode_eq_tCirculantCode]
  have hdecD_t : IsBoundedDistDecoder
      (tCirculantCode (t := 2) (fun _ ↦ a) : Set (Fin (2 * 5) → ZMod 2))
      (((3 / 2 : ℚ) : ℝ)) decD := by
    rw [← doubleCirculantCode_eq_tCirculantCode]
    convert hdecD using 1; norm_num
  have hdecW : IsBoundedDistDecoder (W : Set (Fin (2 * 4) → ZMod 2)) ((3 : ℝ) / 2)
      (weldonDecodeWithList (by decide) (by decide) (fun _ ↦ a) (3 / 2 : ℚ) betas decD) := by
    have hr_eq : (((3 / 2 : ℚ) : ℝ)) = (3 : ℝ) / 2 := by norm_num
    rw [← hr_eq]
    exact isBoundedDistDecoder_weldonDecodeWithList_rat (by decide) hk hprim hbal_t
      (by norm_num) hbetas_mem hdecD_t
  let w₀ : Fin (2 * 4) → ZMod 2 := pairBlocks ![1, 0, 0, 0] ![0, 1, 0, 0]
  have hw₀_not_mem : w₀ ∉ W := by
    change w₀ ∉ wozencraftCodeOfDoubleCirculant hk hprim a
    rw [wozencraftCodeOfDoubleCirculant_def,
      mem_weldonCodeOfTCirculant_iff_eq_weldonProjectWord (by decide) hk hprim,
      Subsingleton.elim hk.one_le (by decide : 1 ≤ 5)]
    dsimp only [w₀, a]; decide
  have hw₀_dist : hammingDist w₀ c₀ = 1 := by rw [hammingDist_pairBlocks]; decide
  have hw₀_dec :
      weldonDecodeWithList (by decide) (by decide) (fun _ ↦ a) (3 / 2 : ℚ) betas decD w₀ =
        some c₀ :=
    hdecW.eq_some_of_dist_lt hc₀_mem (by rw [hw₀_dist]; norm_num)
  exact ⟨isDoubleCirculantCode_doubleCirculantCode a, hbal,
    isWozencraftCode_wozencraftCodeOfDoubleCirculant hk hprim a,
    finrank_wozencraftCodeOfDoubleCirculant hk hprim a, hdist_W,
    decD, betas, hbetas_len, hdecD, hdecW, c₀, hc₀_mem, hc₀_ne, w₀, hw₀_not_mem, hw₀_dist, hw₀_dec⟩

end MainTransform

end Papers.arxiv_2507_13548
