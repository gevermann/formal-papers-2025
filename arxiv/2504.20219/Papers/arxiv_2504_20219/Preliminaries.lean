module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meryem Bouzeraib, Ali Boussayoud, Salah
   Boulaaras, "The new combinatorial identities of symmetric functions", arXiv:2504.20219,
   https://arxiv.org/abs/2504.20219. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Horadam
public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import PaperLib.NumberTheory.Diophantine.BalancingNumber
public import PaperLib.NumberTheory.BernoulliPolynomial.DilcherConvolution
public import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating
public import PaperLib.NumberTheory.BernoulliPolynomial.Genocchi
public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import PaperLib.RingTheory.MvPolynomial.CompleteSymmetric
public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic

/-!
# Preliminaries for Bouzeraib–Boussayoud–Boulaaras (`arXiv:2504.20219v1`)

Foundational symmetric functions, exponential generating series, and bivariate recurrence sequences
for Section 1 of Bouzeraib, Boussayoud, and Boulaaras, *"The new combinatorial identities of
symmetric functions"* (`arXiv:2504.20219v1`).

## Main declarations

* `Papers.arxiv_2504_20219.symmAlphabetDiff`, `symmSA`, `symmS`, `symmPhi`:
  difference-of-alphabets complete symmetric function $S_n(A - E)$ and two-variable complete
  homogeneous and power-sum symmetric functions, bridged to `MvPolynomial.hsymm`,
  `MvPolynomial.psum`, `Multiset.hsymm`, and `TauCeti.hsymmInt`.
* `Papers.arxiv_2504_20219.egfSymmS`, `egfSymmPhi`: formal exponential generating series built on
  `PowerSeries.egf`, convergent complex `HasSum` identities, and Bernoulli/Euler/Genocchi
  exponential generating-series relations.
* `Papers.arxiv_2504_20219.bivFibonacci`, `bivLucas`, `bivBalancing`, `bivLucasBalancing`,
  `balancingPoly`, `lucasBalancingPoly`: bivariate Horadam sequences, univariate polynomial
  carriers in `Polynomial R`, specializations to `Polynomial.fibonacciPoly`, `Polynomial.lucasPoly`,
  `Nat.fib`, `Nat.lucas`, `Nat.balancingNumber`, and `Nat.lucasBalancingNumber`, Binet formulas,
  and universal bivariate polynomial transfer (`bivPolyEval`).

## Source correspondence

- `main.tex` (Section 1):
  - Definition 1: `symmAlphabetDiff`, `prod_one_sub_mul_mk_symmAlphabetDiff`,
    `mk_symmAlphabetDiff_eq_prod_mul_inv`, `symmAlphabetDiff_pair_zero`
  - Definitions 2–3 & Remarks 1–2: `symmSA`, `symmS`, `symmPhi`, `symmSA_eq_div`,
    `symmS_eq_div`, `symmSA_eq_eval_hsymm`, `symmS_eq_eval_hsymmInt`, `symmPhi_eq_eval_psum`
  - Lemma 1: `symmS_sub_mul_symmS_eq_symmPhi`,
    `half_symmPhi_add_sub_mul_symmS`, `half_symmPhi_sub_sub_mul_symmS`
  - Lemma 2: `sub_smul_egfSymmS`, `egfSymmS_eq_of_ne`, `egfSymmPhi_eq`,
    `hasSum_symmS_mul_pow_div_factorial`, `hasSum_symmPhi_mul_pow_div_factorial`
  - Definitions 4–5 and Binet formulas: `bivFibonacci`, `bivLucas`,
    `bivBalancing`, `bivLucasBalancing`, `balancingPoly`, `lucasBalancingPoly`,
    `bivFibonacci_one_right`, `bivLucas_one_right`, `bivFibonacci_one_one`, `bivLucas_one_one`,
    `bivBalancing_one_right`, `bivLucasBalancing_one_right`, `bivBalancing_one_one`,
    `bivLucasBalancing_one_one`, `bivFibonacci_eq_div`, `bivLucas_eq_add`, `bivBalancing_eq_div`,
    `bivLucasBalancing_eq_half_add`, `bivFibonacci_eq_div_real_sqrt`, `bivLucas_eq_add_real_sqrt`,
    `bivBalancing_eq_div_real_sqrt`, `bivLucasBalancing_eq_half_add_real_sqrt`
  - Bernoulli, Euler, and Genocchi EGFs (`main.tex:283–307`): `exp_sub_one_mul_egf_bernoulli`,
    `exp_two_add_one_mul_egf_euler`, `exp_sub_one_mul_egf_bernoulliPoly`,
    `exp_add_one_mul_egf_eulerPoly`, `exp_add_one_mul_egf_genocchi`,
    `exp_add_one_mul_egf_genocchiPoly`

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2504_20219/Errata.lean` (items 1–4) for
the degree-$2$ subscript typos in Remarks 1–2, the $e_1 - e_2$ denominator typo in Lemma 2, and
the repeated-root / sign typos in the Binet formulas following Definitions 4–5.
-/

public section

namespace Papers.arxiv_2504_20219

open Finset Nat PaperLib

/-! ### Difference-of-alphabets and two-variable symmetric functions -/

section SymmetricFunctions

/-- Difference-of-alphabets complete symmetric function $S_n(A - E)$ for finite alphabets
$A, E \subseteq R$, equal to $\sum_{j=0}^n (-1)^j e_j(E) h_{n-j}(A)$ for $n \ge 0$ and $0$ for
$n < 0$. -/
noncomputable def symmAlphabetDiff {R : Type*} [CommRing R] (A E : Multiset R) (n : ℤ) : R :=
  if 0 ≤ n then
    ∑ j ∈ range (n.toNat + 1), (-1 : R) ^ j * E.esymm j * A.hsymm (n.toNat - j)
  else 0

/-- Unfolding lemma for `symmAlphabetDiff`. -/
theorem symmAlphabetDiff_def {R : Type*} [CommRing R] (A E : Multiset R) (n : ℤ) :
    symmAlphabetDiff A E n =
      if 0 ≤ n then
        ∑ j ∈ range (n.toNat + 1), (-1 : R) ^ j * E.esymm j * A.hsymm (n.toNat - j)
      else 0 := by rfl

@[simp, grind =] theorem symmAlphabetDiff_natCast {R : Type*} [CommRing R] (A E : Multiset R)
    (n : ℕ) : symmAlphabetDiff A E (n : ℤ) =
      ∑ j ∈ range (n + 1), (-1 : R) ^ j * E.esymm j * A.hsymm (n - j) := by
  simp [symmAlphabetDiff_def]

@[simp, grind =] theorem symmAlphabetDiff_of_neg {R : Type*} [CommRing R] (A E : Multiset R)
    {n : ℤ} (hn : n < 0) : symmAlphabetDiff A E n = 0 := by
  simp [symmAlphabetDiff_def, not_le.mpr hn]

@[simp, grind =] theorem symmAlphabetDiff_zero {R : Type*} [CommRing R] (A E : Multiset R) :
    symmAlphabetDiff A E 0 = 1 := by
  simpa [Multiset.esymm_zero, Multiset.hsymm_zero_degree] using symmAlphabetDiff_natCast A E 0

/-- Formal power series factorization of $\sum_{n=0}^\infty S_n(A - E) X^n$ into elementary and
complete symmetric generating series. -/
theorem mk_symmAlphabetDiff {R : Type*} [CommRing R] (A E : Multiset R) :
    PowerSeries.mk (fun n : ℕ ↦ symmAlphabetDiff A E (n : ℤ)) =
      PowerSeries.mk (fun j ↦ (-1 : R) ^ j * E.esymm j) * PowerSeries.mk (fun k ↦ A.hsymm k) := by
  ext n
  simp [symmAlphabetDiff_def, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]

/-- Division-free rational generating-series identity
$\bigl(\prod_{a \in A} (1 - a X)\bigr) \sum_{n=0}^\infty S_n(A - E) X^n = \prod_{e \in E} (1 - e X)$
in $R\llbracket X \rrbracket$. -/
theorem prod_one_sub_mul_mk_symmAlphabetDiff {R : Type*} [CommRing R] (A E : Multiset R) :
    (A.map fun a ↦ 1 - PowerSeries.C a * PowerSeries.X).prod *
        PowerSeries.mk (fun n : ℕ ↦ symmAlphabetDiff A E (n : ℤ)) =
      (E.map fun e ↦ 1 - PowerSeries.C e * PowerSeries.X).prod := by
  rw [mk_symmAlphabetDiff, ← Multiset.mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X A,
    ← Multiset.mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X E]
  have hinv := Multiset.mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one A
  linear_combination PowerSeries.mk (fun j ↦ (-1 : R) ^ j * E.esymm j) * hinv

/-- Rational generating-series identity
$\sum_{n=0}^\infty S_n(A - E) X^n = \bigl(\prod_{e \in E} (1 - e X)\bigr)
\bigl(\prod_{a \in A} (1 - a X)\bigr)^{-1}$ in $K\llbracket X \rrbracket$ over any field $K$. -/
theorem mk_symmAlphabetDiff_eq_prod_mul_inv {K : Type*} [Field K] (A E : Multiset K) :
    PowerSeries.mk (fun n : ℕ ↦ symmAlphabetDiff A E (n : ℤ)) =
      (E.map fun e ↦ 1 - PowerSeries.C e * PowerSeries.X).prod *
        ((A.map fun a ↦ 1 - PowerSeries.C a * PowerSeries.X).prod)⁻¹ := by
  have hconst : PowerSeries.constantCoeff
      ((A.map fun a ↦ 1 - PowerSeries.C a * PowerSeries.X).prod) ≠ 0 := by
    rw [← Multiset.mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X A]; simp [Multiset.esymm_zero]
  have hinv := PowerSeries.mul_inv_cancel _ hconst
  have hprod := prod_one_sub_mul_mk_symmAlphabetDiff A E
  linear_combination
    -PowerSeries.mk (fun n : ℕ ↦ symmAlphabetDiff A E (n : ℤ)) * hinv +
      hprod * ((A.map fun a ↦ 1 - PowerSeries.C a * PowerSeries.X).prod)⁻¹

/-- Vanishing second alphabet $E = \emptyset$ reduces $S_n(A - \emptyset)$ to `A.hsymm n`. -/
theorem symmAlphabetDiff_zero_right {R : Type*} [CommRing R] (A : Multiset R) (n : ℕ) :
    symmAlphabetDiff A 0 (n : ℤ) = A.hsymm n := by
  have h1 := prod_one_sub_mul_mk_symmAlphabetDiff A 0
  simp only [Multiset.map_zero, Multiset.prod_zero] at h1
  have hinv : PowerSeries.mk (fun k ↦ A.hsymm k) *
      (A.map fun a ↦ 1 - PowerSeries.C a * PowerSeries.X).prod = 1 := by
    rw [← Multiset.mk_neg_one_pow_mul_esymm_eq_prod_one_sub_X A,
      Multiset.mk_hsymm_mul_mk_neg_one_pow_mul_esymm_eq_one]
  have h2 : PowerSeries.mk (fun m : ℕ ↦ symmAlphabetDiff A 0 (m : ℤ)) =
      PowerSeries.mk (fun k ↦ A.hsymm k) := by
    linear_combination
      -hinv * PowerSeries.mk (fun m : ℕ ↦ symmAlphabetDiff A 0 (m : ℤ)) +
        PowerSeries.mk (fun k ↦ A.hsymm k) * h1
  simpa using congrArg (PowerSeries.coeff n) h2

/-- Two-variable complete homogeneous symmetric polynomial $S_n(x_1 + x_2) =
\sum_{i=0}^n x_1^i x_2^{n-i}$ of nonnegative degree $n \in \mathbb{N}$. -/
def symmSA {R : Type*} [CommSemiring R] (x₁ x₂ : R) (n : ℕ) : R :=
  ∑ i ∈ range (n + 1), x₁ ^ i * x₂ ^ (n - i)

/-- Unfolding lemma for `symmSA`. -/
theorem symmSA_def {R : Type*} [CommSemiring R] (x₁ x₂ : R) (n : ℕ) :
    symmSA x₁ x₂ n = ∑ i ∈ range (n + 1), x₁ ^ i * x₂ ^ (n - i) := by rfl

@[simp, grind =] theorem symmSA_zero {R : Type*} [CommSemiring R] (x₁ x₂ : R) :
    symmSA x₁ x₂ 0 = 1 := by simp [symmSA_def]
@[simp, grind =] theorem symmSA_one {R : Type*} [CommSemiring R] (x₁ x₂ : R) :
    symmSA x₁ x₂ 1 = x₁ + x₂ := by simp [symmSA_def, sum_range_succ, add_comm]

/-- Step recurrence $S_{n+1}(x_1 + x_2) = x_1^{n+1} + x_2 S_n(x_1 + x_2)$. -/
theorem symmSA_succ {R : Type*} [CommSemiring R] (x₁ x₂ : R) (n : ℕ) :
    symmSA x₁ x₂ (n + 1) = x₁ ^ (n + 1) + x₂ * symmSA x₁ x₂ n := by
  rw [symmSA_def, sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm, symmSA_def, mul_sum]
  congr 1; refine sum_congr rfl fun i hi ↦ ?_
  rw [Nat.sub_add_comm (Nat.lt_succ_iff.mp (mem_range.mp hi)), pow_succ]; ring

/-- Dual step recurrence $S_{n+1}(x_1 + x_2) = x_1 S_n(x_1 + x_2) + x_2^{n+1}$. -/
theorem symmSA_succ_comm {R : Type*} [CommSemiring R] (x₁ x₂ : R) (n : ℕ) :
    symmSA x₁ x₂ (n + 1) = x₁ * symmSA x₁ x₂ n + x₂ ^ (n + 1) := by
  rw [symmSA_def, sum_range_succ', Nat.sub_zero, pow_zero, one_mul, symmSA_def, mul_sum]
  congr 1; refine sum_congr rfl fun i _ ↦ ?_
  rw [Nat.add_sub_add_right, pow_succ]; ring

/-- Three-term recurrence $S_{n+2}(x_1 + x_2) = (x₁ + x₂) S_{n+1}(x₁ + x₂) - x₁ x₂ S_n(x₁ + x₂)$. -/
theorem symmSA_add_two {R : Type*} [CommRing R] (x₁ x₂ : R) (n : ℕ) :
    symmSA x₁ x₂ (n + 2) = (x₁ + x₂) * symmSA x₁ x₂ (n + 1) - x₁ * x₂ * symmSA x₁ x₂ n := by
  linear_combination symmSA_succ_comm x₁ x₂ (n + 1) - x₂ * symmSA_succ_comm x₁ x₂ n

/-- Division-free rational identity $(x_1 - x_2) S_n(x_1 + x_2) = x_1^{n+1} - x_2^{n+1}$. -/
theorem sub_mul_symmSA {R : Type*} [CommRing R] (x₁ x₂ : R) (n : ℕ) :
    (x₁ - x₂) * symmSA x₁ x₂ n = x₁ ^ (n + 1) - x₂ ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih => rw [symmSA_succ]; linear_combination x₂ * ih

/-- Closed-form ratio $S_n(x_1 + x_2) = \frac{x_1^{n+1} - x_2^{n+1}}{x_1 - x_2}$ for $x_1 \neq x_2$.
-/
theorem symmSA_eq_div {K : Type*} [Field K] {x₁ x₂ : K} (hne : x₁ ≠ x₂) (n : ℕ) :
    symmSA x₁ x₂ n = (x₁ ^ (n + 1) - x₂ ^ (n + 1)) / (x₁ - x₂) := by
  rw [eq_div_iff (sub_ne_zero.mpr hne), mul_comm, sub_mul_symmSA]

/-- Bridge between `symmSA` and `MvPolynomial.hsymm (Fin 2) R n`. -/
theorem symmSA_eq_eval_hsymm {R : Type*} [CommSemiring R] (x₁ x₂ : R) (n : ℕ) :
    symmSA x₁ x₂ n = MvPolynomial.eval ![x₁, x₂] (MvPolynomial.hsymm (Fin 2) R n) := by
  rw [TauCeti.eval_hsymm_fin_two ![x₁, x₂] n, symmSA_def]; simp

/-- Bridge between `symmSA` and `Multiset.hsymm {x₁, x₂} n`. -/
theorem symmSA_eq_multiset_hsymm {R : Type*} [CommSemiring R] (x₁ x₂ : R) (n : ℕ) :
    symmSA x₁ x₂ n = Multiset.hsymm {x₁, x₂} n := by
  rw [symmSA_def, show ({x₁, x₂} : Multiset R) = {x₁} + {x₂} by
    rw [Multiset.insert_eq_cons, Multiset.singleton_add],
    Multiset.hsymm_add_eq_sum_range]
  simp [Multiset.hsymm_singleton]

/-- Integer-indexed two-variable symmetric function $S_n(x_1 + x_2)$, equal to
`symmSA x₁ x₂ n.toNat` for $n \ge 0$ and $0$ for $n < 0$. -/
def symmS {R : Type*} [CommSemiring R] (x₁ x₂ : R) (n : ℤ) : R :=
  if 0 ≤ n then symmSA x₁ x₂ n.toNat else 0

/-- Unfolding lemma for `symmS`. -/
theorem symmS_def {R : Type*} [CommSemiring R] (x₁ x₂ : R) (n : ℤ) :
    symmS x₁ x₂ n = if 0 ≤ n then symmSA x₁ x₂ n.toNat else 0 := by rfl

@[simp, grind =] theorem symmS_natCast {R : Type*} [CommSemiring R] (x₁ x₂ : R) (n : ℕ) :
    symmS x₁ x₂ (n : ℤ) = symmSA x₁ x₂ n := by simp [symmS_def]
@[simp, grind =] theorem symmS_zero {R : Type*} [CommSemiring R] (x₁ x₂ : R) :
    symmS x₁ x₂ 0 = 1 := by simpa using symmS_natCast x₁ x₂ 0
@[simp, grind =] theorem symmS_one {R : Type*} [CommSemiring R] (x₁ x₂ : R) :
    symmS x₁ x₂ 1 = x₁ + x₂ := by simpa using symmS_natCast x₁ x₂ 1
@[grind =] theorem symmS_neg_one {R : Type*} [CommSemiring R] (x₁ x₂ : R) :
    symmS x₁ x₂ (-1) = 0 := by simp [symmS_def]
@[simp, grind =] theorem symmS_of_neg {R : Type*} [CommSemiring R] (x₁ x₂ : R) {n : ℤ}
    (hn : n < 0) : symmS x₁ x₂ n = 0 := by simp [symmS_def, not_le.mpr hn]

/-- Specialization of `symmAlphabetDiff` at $A = \{x_1, x_2\}$ and $E = \emptyset$ to `symmS`. -/
theorem symmAlphabetDiff_pair_zero {R : Type*} [CommRing R] (x₁ x₂ : R) (n : ℤ) :
    symmAlphabetDiff ({x₁, x₂} : Multiset R) 0 n = symmS x₁ x₂ n := by
  rcases le_or_gt 0 n with hn | hn
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) := ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
    rw [symmAlphabetDiff_zero_right, symmS_natCast, symmSA_eq_multiset_hsymm]
  · rw [symmAlphabetDiff_of_neg _ _ hn, symmS_of_neg _ _ hn]

/-- Shifted index evaluation $S_{n-1}(x_1 + x_2)$ for $n \in \mathbb{N}$. -/
theorem symmS_natCast_sub_one {R : Type*} [CommSemiring R] (x₁ x₂ : R) (n : ℕ) :
    symmS x₁ x₂ ((n : ℤ) - 1) = match n with | 0 => 0 | m + 1 => symmSA x₁ x₂ m := by
  cases n with
  | zero => simp
  | succ m => rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, symmS_natCast]

/-- Division-free rational identity $(x_1 - x_2) S_{n-1}(x_1 + x_2) = x_1^n - x_2^n$. -/
theorem sub_mul_symmS_natCast_sub_one {R : Type*} [CommRing R] (x₁ x₂ : R) (n : ℕ) :
    (x₁ - x₂) * symmS x₁ x₂ ((n : ℤ) - 1) = x₁ ^ n - x₂ ^ n := by
  cases n with
  | zero => simp
  | succ m => rw [symmS_natCast_sub_one]; exact sub_mul_symmSA x₁ x₂ m

/-- Closed-form ratio $S_n(x_1 + x_2) = \frac{x_1^{n+1} - x_2^{n+1}}{x_1 - x_2}$ for $n \ge 0$ and
$x_1 \neq x_2$. -/
theorem symmS_eq_div {K : Type*} [Field K] {x₁ x₂ : K} (hne : x₁ ≠ x₂) {n : ℤ} (hn : 0 ≤ n) :
    symmS x₁ x₂ n = (x₁ ^ (n.toNat + 1) - x₂ ^ (n.toNat + 1)) / (x₁ - x₂) := by
  rw [symmS_def, ite_eq_left hn, symmSA_eq_div hne]

/-- Bridge between `symmS` and `TauCeti.hsymmInt (Fin 2) R n`. -/
theorem symmS_eq_eval_hsymmInt {R : Type*} [CommSemiring R] (x₁ x₂ : R) (n : ℤ) :
    symmS x₁ x₂ n = MvPolynomial.eval ![x₁, x₂] (TauCeti.hsymmInt (Fin 2) R n) := by
  rcases le_or_gt 0 n with hn | hn
  · rw [symmS_def, ite_eq_left hn, TauCeti.hsymmInt_of_nonneg hn, symmSA_eq_eval_hsymm]
  · rw [symmS_of_neg x₁ x₂ hn, TauCeti.hsymmInt_of_neg hn, map_zero]

/-- Two-variable power-sum symmetric polynomial $\phi_n(x_1 + x_2) = x_1^n + x_2^n$. -/
def symmPhi {R : Type*} [Semiring R] (x₁ x₂ : R) (n : ℕ) : R := x₁ ^ n + x₂ ^ n

/-- Unfolding lemma for `symmPhi`. -/
theorem symmPhi_def {R : Type*} [Semiring R] (x₁ x₂ : R) (n : ℕ) :
    symmPhi x₁ x₂ n = x₁ ^ n + x₂ ^ n := by rfl

@[simp, grind =] theorem symmPhi_zero {R : Type*} [Semiring R] (x₁ x₂ : R) :
    symmPhi x₁ x₂ 0 = 2 := by simp [symmPhi_def, one_add_one_eq_two]
@[simp, grind =] theorem symmPhi_one {R : Type*} [Semiring R] (x₁ x₂ : R) :
    symmPhi x₁ x₂ 1 = x₁ + x₂ := by simp [symmPhi_def]

/-- Bridge between `symmPhi` and `MvPolynomial.psum (Fin 2) R n`. -/
theorem symmPhi_eq_eval_psum {R : Type*} [CommSemiring R] (x₁ x₂ : R) (n : ℕ) :
    symmPhi x₁ x₂ n = MvPolynomial.eval ![x₁, x₂] (MvPolynomial.psum (Fin 2) R n) := by
  rw [symmPhi_def, MvPolynomial.psum, map_sum, Fin.sum_univ_two]; simp

/-- Two-step symmetric difference $S_n(x_1 + x_2) - x_1 x_2 S_{n-2}(x_1 + x_2) =
\phi_n(x_1 + x_2)$ for $n \ge 1$. -/
theorem symmS_sub_mul_symmS_eq_symmPhi {R : Type*} [CommRing R] (x₁ x₂ : R) {n : ℕ} (hn : 1 ≤ n) :
    symmS x₁ x₂ (n : ℤ) - x₁ * x₂ * symmS x₁ x₂ ((n : ℤ) - 2) = symmPhi x₁ x₂ n := by
  rcases n with _ | _ | m
  · omega
  · simp [symmPhi_def]
  · rw [show ((m + 1 + 1 : ℕ) : ℤ) - 2 = (m : ℤ) by omega, symmS_natCast, symmS_natCast,
      symmSA_succ, symmSA_succ_comm, symmPhi_def]; ring

/-- Division-free linear combination $\phi_n(x_1 + x_2) + (x_1 - x_2) S_{n-1}(x_1 + x_2) =
2 x_1^n$. -/
theorem symmPhi_add_sub_mul_symmS {R : Type*} [CommRing R] (x₁ x₂ : R) (n : ℕ) :
    symmPhi x₁ x₂ n + (x₁ - x₂) * symmS x₁ x₂ ((n : ℤ) - 1) = 2 * x₁ ^ n := by
  rw [symmPhi_def, sub_mul_symmS_natCast_sub_one]; ring

/-- Division-free linear combination $\phi_n(x_1 + x_2) - (x_1 - x_2) S_{n-1}(x_1 + x_2) =
2 x_2^n$. -/
theorem symmPhi_sub_sub_mul_symmS {R : Type*} [CommRing R] (x₁ x₂ : R) (n : ℕ) :
    symmPhi x₁ x₂ n - (x₁ - x₂) * symmS x₁ x₂ ((n : ℤ) - 1) = 2 * x₂ ^ n := by
  rw [symmPhi_def, sub_mul_symmS_natCast_sub_one]; ring

private lemma half_mul_two_eq_one {R : Type*} [CommRing R] [Algebra ℚ R] :
    algebraMap ℚ R (1 / 2 : ℚ) * (2 : R) = 1 := by
  rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul]; norm_num

/-- Halved linear combination $\frac{1}{2}(\phi_n(x_1 + x_2) + (x_1 - x_2) S_{n-1}(x_1 + x_2)) =
x_1^n$. -/
theorem half_symmPhi_add_sub_mul_symmS {R : Type*} [CommRing R] [Algebra ℚ R]
    (x₁ x₂ : R) (n : ℕ) :
    algebraMap ℚ R (1 / 2 : ℚ) * (symmPhi x₁ x₂ n + (x₁ - x₂) * symmS x₁ x₂ ((n : ℤ) - 1)) =
      x₁ ^ n := by
  rw [symmPhi_add_sub_mul_symmS, ← mul_assoc, half_mul_two_eq_one, one_mul]

/-- Halved linear combination $\frac{1}{2}(\phi_n(x_1 + x_2) - (x_1 - x_2) S_{n-1}(x_1 + x_2)) =
x_2^n$. -/
theorem half_symmPhi_sub_sub_mul_symmS {R : Type*} [CommRing R] [Algebra ℚ R]
    (x₁ x₂ : R) (n : ℕ) :
    algebraMap ℚ R (1 / 2 : ℚ) * (symmPhi x₁ x₂ n - (x₁ - x₂) * symmS x₁ x₂ ((n : ℤ) - 1)) =
      x₂ ^ n := by
  rw [symmPhi_sub_sub_mul_symmS, ← mul_assoc, half_mul_two_eq_one, one_mul]

end SymmetricFunctions

/-! ### Exponential generating power series and convergent EGFs -/

section GeneratingSeries

/-- Injectivity of `PowerSeries.egf` over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem egf_injective {R : Type*} [CommRing R] [Algebra ℚ R] :
    Function.Injective (PowerSeries.egf : (ℕ → R) → PowerSeries R) := by
  intro a b h; ext n
  have hn := congrArg (fun f ↦ algebraMap ℚ R (n.factorial : ℚ) * PowerSeries.coeff n f) h
  rw [PowerSeries.coeff_egf, PowerSeries.coeff_egf] at hn
  have hfac : algebraMap ℚ R (n.factorial : ℚ) * algebraMap ℚ R (1 / (n.factorial : ℚ)) = 1 := by
    rw [← map_mul, mul_one_div_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), map_one]
  simpa only [← mul_assoc, hfac, one_mul] using hn

/-- Rescaling $X \mapsto c X$ in `PowerSeries.egf a` multiplies $a_n$ by $c^n$. -/
theorem rescale_egf {R : Type*} [CommRing R] [Algebra ℚ R] (c : R) (a : ℕ → R) :
    PowerSeries.rescale c (PowerSeries.egf a) = PowerSeries.egf (fun n ↦ c ^ n * a n) := by
  ext n; rw [PowerSeries.coeff_rescale, PowerSeries.coeff_egf, PowerSeries.coeff_egf]; ring

/-- Exponential power series $\exp(x X)$ expressed via `PowerSeries.egf`. -/
theorem rescale_exp_eq_egf {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    PowerSeries.rescale x (PowerSeries.exp R) = PowerSeries.egf (fun n ↦ x ^ n) := by
  simpa using rescale_egf x (fun _ ↦ (1 : R))

/-- Binomial convolution extraction from `PowerSeries.egf a * PowerSeries.egf b =
PowerSeries.egf c`. -/
theorem sum_choose_eq_of_egf_mul_eq {R : Type*} [CommRing R] [Algebra ℚ R]
    {a b c : ℕ → R} (h : PowerSeries.egf a * PowerSeries.egf b = PowerSeries.egf c) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : R) * a k * b (n - k) = c n := by
  rw [PowerSeries.egf_mul] at h
  simpa only [Nat.sum_antidiagonal_eq_sum_range_succ_mk] using congrFun (egf_injective h) n

/-- Exponential generating power series $\sum_{n=0}^\infty S_{n-1}(x_1 + x_2) \frac{X^n}{n!}$. -/
noncomputable def egfSymmS {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) : PowerSeries R :=
  PowerSeries.egf (fun n ↦ symmS x₁ x₂ ((n : ℤ) - 1))

/-- Unfolding lemma for `egfSymmS`. -/
theorem egfSymmS_def {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) :
    egfSymmS x₁ x₂ = PowerSeries.egf (fun n ↦ symmS x₁ x₂ ((n : ℤ) - 1)) := by rfl

/-- Exponential generating power series $\sum_{n=0}^\infty \phi_n(x_1 + x_2) \frac{X^n}{n!}$. -/
noncomputable def egfSymmPhi {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) : PowerSeries R :=
  PowerSeries.egf (symmPhi x₁ x₂)

/-- Unfolding lemma for `egfSymmPhi`. -/
theorem egfSymmPhi_def {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) :
    egfSymmPhi x₁ x₂ = PowerSeries.egf (symmPhi x₁ x₂) := by rfl

/-- Division-free exponential generating-series identity in $R\llbracket X \rrbracket$:
$(x_1 - x_2) \sum_{n=0}^\infty S_{n-1}(x_1 + x_2) \frac{X^n}{n!} = \exp(x_1 X) - \exp(x_2 X)$. -/
theorem sub_smul_egfSymmS {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) :
    (x₁ - x₂) • egfSymmS x₁ x₂ =
      PowerSeries.rescale x₁ (PowerSeries.exp R) - PowerSeries.rescale x₂ (PowerSeries.exp R) := by
  rw [egfSymmS_def, ← PowerSeries.egf_smul, rescale_exp_eq_egf, rescale_exp_eq_egf]; ext n
  rw [map_sub, PowerSeries.coeff_egf, PowerSeries.coeff_egf, PowerSeries.coeff_egf,
    Pi.smul_apply, smul_eq_mul, sub_mul_symmS_natCast_sub_one]; ring

/-- Exponential generating-series identity in $K\llbracket X \rrbracket$ for $x_1 \neq x_2$:
$\sum_{n=0}^\infty S_{n-1}(x_1 + x_2) \frac{X^n}{n!} =
\frac{1}{x_1 - x_2}(\exp(x_1 X) - \exp(x_2 X))$. -/
theorem egfSymmS_eq_of_ne {K : Type*} [Field K] [CharZero K] {x₁ x₂ : K} (hne : x₁ ≠ x₂) :
    egfSymmS x₁ x₂ = (x₁ - x₂)⁻¹ •
      (PowerSeries.rescale x₁ (PowerSeries.exp K) -
        PowerSeries.rescale x₂ (PowerSeries.exp K)) := by
  rw [← sub_smul_egfSymmS, smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]

/-- Exponential generating-series identity in $R\llbracket X \rrbracket$:
$\sum_{n=0}^\infty \phi_n(x_1 + x_2) \frac{X^n}{n!} = \exp(x_1 X) + \exp(x_2 X)$. -/
theorem egfSymmPhi_eq {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) :
    egfSymmPhi x₁ x₂ =
      PowerSeries.rescale x₁ (PowerSeries.exp R) + PowerSeries.rescale x₂ (PowerSeries.exp R) := by
  rw [egfSymmPhi_def, rescale_exp_eq_egf, rescale_exp_eq_egf]; ext n
  rw [map_add, PowerSeries.coeff_egf, PowerSeries.coeff_egf, PowerSeries.coeff_egf, symmPhi_def]
  ring

private lemma complex_hasSum_exp_mul (x z : ℂ) :
    HasSum (fun n : ℕ ↦ x ^ n * (z ^ n / (n.factorial : ℂ))) (Complex.exp (x * z)) := by
  have h := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) (x * z)
  rw [← Complex.exp_eq_exp_ℂ] at h
  convert h using 1; ext n; rw [NormedSpace.expSeries_apply_eq]
  simp only [smul_eq_mul, mul_pow, div_eq_inv_mul]; ring

/-- Convergent complex exponential generating series for $S_{n-1}(x_1 + x_2)$ when $x_1 \neq x_2$.
-/
theorem hasSum_symmS_mul_pow_div_factorial {x₁ x₂ : ℂ} (hne : x₁ ≠ x₂) (z : ℂ) :
    HasSum (fun n : ℕ ↦ symmS x₁ x₂ ((n : ℤ) - 1) * (z ^ n / (n.factorial : ℂ)))
      ((Complex.exp (x₁ * z) - Complex.exp (x₂ * z)) / (x₁ - x₂)) := by
  have hdiv := ((complex_hasSum_exp_mul x₁ z).sub (complex_hasSum_exp_mul x₂ z)).div_const
    (x₁ - x₂)
  convert hdiv using 1; ext n
  have hsub := sub_mul_symmS_natCast_sub_one x₁ x₂ n
  have hne0 : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hne0]; linear_combination (z ^ n / (n.factorial : ℂ)) * hsub

/-- Convergent complex exponential generating series for $\phi_n(x_1 + x_2)$. -/
theorem hasSum_symmPhi_mul_pow_div_factorial (x₁ x₂ z : ℂ) :
    HasSum (fun n : ℕ ↦ symmPhi x₁ x₂ n * (z ^ n / (n.factorial : ℂ)))
      (Complex.exp (x₁ * z) + Complex.exp (x₂ * z)) := by
  convert (complex_hasSum_exp_mul x₁ z).add (complex_hasSum_exp_mul x₂ z) using 1
  ext n; rw [symmPhi_def]; ring

/-- Exponential generating-series defining relation $(\exp(X) - 1) \sum_{n=0}^\infty B_n
\frac{X^n}{n!} = X$ for classical Bernoulli numbers. -/
theorem exp_sub_one_mul_egf_bernoulli (R : Type*) [CommRing R] [Algebra ℚ R] :
    (PowerSeries.exp R - 1) * PowerSeries.egf (fun n ↦ algebraMap ℚ R (_root_.bernoulli n)) =
      PowerSeries.X := by
  have heq : PowerSeries.egf (fun n ↦ algebraMap ℚ R (_root_.bernoulli n)) =
      bernoulliPowerSeries R := by
    ext n; rw [PowerSeries.coeff_egf, bernoulliPowerSeries, PowerSeries.coeff_mk, ← map_mul]
    congr 1; ring
  rw [heq, mul_comm, bernoulliPowerSeries_mul_exp_sub_one]

/-- Exponential generating-series defining relation $(\exp(2 X) + 1) \sum_{n=0}^\infty E_n
\frac{X^n}{n!} = 2 \exp(X)$ for classical Euler numbers. -/
theorem exp_two_add_one_mul_egf_euler (R : Type*) [CommRing R] [Algebra ℚ R] :
    (PowerSeries.rescale (2 : R) (PowerSeries.exp R) + 1) *
        PowerSeries.egf (fun n ↦ algebraMap ℚ R (eulerNumber n)) =
      2 * PowerSeries.exp R := by
  have heq : PowerSeries.egf (fun n ↦ algebraMap ℚ R (eulerNumber n)) = PowerSeries.euler R := by
    ext n; rw [PowerSeries.coeff_egf, PowerSeries.coeff_euler, ← map_mul]; congr 1; ring
  have h2c : (2 : PowerSeries R) * PowerSeries.cosh R =
      PowerSeries.exp R + PowerSeries.rescale (-1 : R) (PowerSeries.exp R) := by
    ext k
    rw [PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_cosh, map_add,
      PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
    rcases Nat.even_or_odd k with hk | hk
    · rw [ite_eq_left hk, hk.neg_one_pow, one_mul]; ring
    · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hk), hk.neg_one_pow]; ring
  have hfull : PowerSeries.exp R * (2 * PowerSeries.cosh R) =
      PowerSeries.rescale (2 : R) (PowerSeries.exp R) + 1 := by
    have h11 := PowerSeries.exp_mul_exp_eq_exp_add (1 : R) 1
    have h1m1 := PowerSeries.exp_mul_exp_eq_exp_add (1 : R) (-1)
    simp only [PowerSeries.rescale_one, RingHom.id_apply, one_add_one_eq_two, add_neg_cancel,
      PowerSeries.rescale_zero, RingHom.comp_apply, PowerSeries.constantCoeff_exp,
      map_one] at h11 h1m1
    rw [h2c, mul_add, h11, h1m1]
  rw [heq, ← hfull]
  calc
    PowerSeries.exp R * (2 * PowerSeries.cosh R) * PowerSeries.euler R
        = 2 * PowerSeries.exp R * (PowerSeries.cosh R * PowerSeries.euler R) := by ring
    _ = 2 * PowerSeries.exp R := by rw [PowerSeries.cosh_mul_euler, mul_one]

/-- Exponential generating-series defining relation $(\exp(X) - 1) \sum_{n=0}^\infty B_n(x)
\frac{X^n}{n!} = X \exp(x X)$ for Bernoulli polynomials. -/
theorem exp_sub_one_mul_egf_bernoulliPoly {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    (PowerSeries.exp R - 1) *
        PowerSeries.egf (fun n ↦ Polynomial.aeval x (Polynomial.bernoulli n)) =
      PowerSeries.X * PowerSeries.rescale x (PowerSeries.exp R) := by
  have heq : PowerSeries.egf (fun n ↦ Polynomial.aeval x (Polynomial.bernoulli n)) =
      PowerSeries.bernoulliPoly x := by
    ext n; rw [PowerSeries.coeff_egf, PowerSeries.coeff_bernoulliPoly]
  rw [heq, PowerSeries.bernoulliPoly_eq_mul_exp, ← mul_assoc,
    mul_comm (PowerSeries.exp R - 1) (bernoulliPowerSeries R), bernoulliPowerSeries_mul_exp_sub_one]

/-- Exponential generating-series defining relation $(\exp(X) + 1) \sum_{n=0}^\infty E_n(x)
\frac{X^n}{n!} = 2 \exp(x X)$ for Euler polynomials. -/
theorem exp_add_one_mul_egf_eulerPoly {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    (PowerSeries.exp R + 1) * PowerSeries.egf (fun n ↦ Polynomial.aeval x (Polynomial.euler n)) =
      2 * PowerSeries.rescale x (PowerSeries.exp R) := by
  have heq : PowerSeries.egf (fun n ↦ Polynomial.aeval x (Polynomial.euler n)) =
      PowerSeries.eulerPoly x := by
    ext n; rw [PowerSeries.coeff_egf, PowerSeries.coeff_eulerPoly, Algebra.smul_def, one_div]
  rw [heq, PowerSeries.exp_add_one_mul_eulerPoly]

/-- Exponential generating-series defining relation $(\exp(X) + 1) \sum_{n=0}^\infty G_n
\frac{X^n}{n!} = 2 X$ for classical Genocchi numbers. -/
theorem exp_add_one_mul_egf_genocchi (R : Type*) [CommRing R] [Algebra ℚ R] :
    (PowerSeries.exp R + 1) * PowerSeries.egf (fun n ↦ algebraMap ℚ R (genocchiNumber n)) =
      2 • PowerSeries.X := by
  have heq : PowerSeries.egf (fun n ↦ algebraMap ℚ R (genocchiNumber n)) =
      PowerSeries.genocchi R := by
    ext n; rw [PowerSeries.coeff_egf, PowerSeries.coeff_genocchi, ← map_mul]; congr 1; ring
  rw [heq, PowerSeries.exp_add_one_mul_genocchi]

/-- Exponential generating-series defining relation $(\exp(X) + 1) \sum_{n=0}^\infty G_n(x)
\frac{X^n}{n!} = 2 X \exp(x X)$ for Genocchi polynomials. -/
theorem exp_add_one_mul_egf_genocchiPoly {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) :
    (PowerSeries.exp R + 1) *
        PowerSeries.egf (fun n ↦ Polynomial.aeval x (Polynomial.genocchi n)) =
      (2 • PowerSeries.X) * PowerSeries.rescale x (PowerSeries.exp R) := by
  have heq : PowerSeries.egf (fun n ↦ Polynomial.aeval x (Polynomial.genocchi n)) =
      PowerSeries.genocchiPoly x := by
    ext n; rw [PowerSeries.coeff_egf, PowerSeries.coeff_genocchiPoly, Algebra.smul_def, one_div]
  rw [heq, PowerSeries.exp_add_one_mul_genocchiPoly]

end GeneratingSeries

/-! ### Bivariate Fibonacci, Lucas, balancing, and Lucas-balancing sequences -/

section BivariateSequences

/-- Bivariate Fibonacci sequence $F_n(y, t)$ satisfying $F_0(y, t) = 0$, $F_1(y, t) = 1$, and
$F_{n+2}(y, t) = y F_{n+1}(y, t) + t F_n(y, t)$. -/
def bivFibonacci {R : Type*} [Semiring R] (y t : R) (n : ℕ) : R :=
  LinearRecurrence.horadam 0 1 y t n

/-- Unfolding lemma for `bivFibonacci`. -/
theorem bivFibonacci_def {R : Type*} [Semiring R] (y t : R) (n : ℕ) :
    bivFibonacci y t n = LinearRecurrence.horadam 0 1 y t n := by rfl

@[simp, grind =] theorem bivFibonacci_zero {R : Type*} [Semiring R] (y t : R) :
    bivFibonacci y t 0 = 0 := by rfl
@[simp, grind =] theorem bivFibonacci_one {R : Type*} [Semiring R] (y t : R) :
    bivFibonacci y t 1 = 1 := by rfl
@[simp, grind =] theorem bivFibonacci_add_two {R : Type*} [Semiring R] (y t : R) (n : ℕ) :
    bivFibonacci y t (n + 2) = y * bivFibonacci y t (n + 1) + t * bivFibonacci y t n := by rfl

/-- Bivariate Lucas sequence $L_n(y, t)$ satisfying $L_0(y, t) = 2$, $L_1(y, t) = y$, and
$L_{n+2}(y, t) = y L_{n+1}(y, t) + t L_n(y, t)$. -/
def bivLucas {R : Type*} [Semiring R] (y t : R) (n : ℕ) : R :=
  LinearRecurrence.horadam 2 y y t n

/-- Unfolding lemma for `bivLucas`. -/
theorem bivLucas_def {R : Type*} [Semiring R] (y t : R) (n : ℕ) :
    bivLucas y t n = LinearRecurrence.horadam 2 y y t n := by rfl

@[simp, grind =] theorem bivLucas_zero {R : Type*} [Semiring R] (y t : R) :
    bivLucas y t 0 = 2 := by rfl
@[simp, grind =] theorem bivLucas_one {R : Type*} [Semiring R] (y t : R) :
    bivLucas y t 1 = y := by rfl
@[simp, grind =] theorem bivLucas_add_two {R : Type*} [Semiring R] (y t : R) (n : ℕ) :
    bivLucas y t (n + 2) = y * bivLucas y t (n + 1) + t * bivLucas y t n := by rfl

/-- Specialization $t = 1$: $F_n(y, 1)$ equals `Polynomial.eval y (Polynomial.fibonacciPoly R n)`.
-/
@[simp, grind =] theorem bivFibonacci_one_right {R : Type*} [CommRing R] (y : R) (n : ℕ) :
    bivFibonacci y 1 n = Polynomial.eval y (Polynomial.fibonacciPoly R n) := by
  rw [bivFibonacci_def, LinearRecurrence.horadam_zero_one_eq_lucasU,
    Polynomial.eval_fibonacciPoly_eq_lucasU]

/-- Specialization $t = 1$: $L_n(y, 1)$ equals `Polynomial.eval y (Polynomial.lucasPoly R n)`. -/
@[simp, grind =] theorem bivLucas_one_right {R : Type*} [CommRing R] (y : R) (n : ℕ) :
    bivLucas y 1 n = Polynomial.eval y (Polynomial.lucasPoly R n) := by
  rw [bivLucas_def, LinearRecurrence.horadam_two_eq_lucasV, Polynomial.eval_lucasPoly_eq_lucasV]

/-- Specialization $y = t = 1$: $F_n(1, 1) = F_n$ (`Nat.fib n`). -/
@[grind =] theorem bivFibonacci_one_one {R : Type*} [CommRing R] (n : ℕ) :
    bivFibonacci (1 : R) 1 n = (Nat.fib n : R) := by
  rw [bivFibonacci_one_right, Polynomial.eval_one_fibonacciPoly]

/-- Specialization $y = t = 1$: $L_n(1, 1) = L_n$ (`Nat.lucas n`). -/
@[grind =] theorem bivLucas_one_one {R : Type*} [CommRing R] (n : ℕ) :
    bivLucas (1 : R) 1 n = (Nat.lucas n : R) := by
  rw [bivLucas_one_right, Polynomial.eval_one_lucasPoly]

/-- Bivariate balancing sequence $B^*_n(y, t)$ satisfying $B^*_0(y, t) = 0$, $B^*_1(y, t) = 1$, and
$B^*_{n+2}(y, t) = 6y B^*_{n+1}(y, t) - t B^*_n(y, t)$. -/
def bivBalancing {R : Type*} [Ring R] (y t : R) (n : ℕ) : R :=
  LinearRecurrence.horadam 0 1 (6 * y) (-t) n

/-- Unfolding lemma for `bivBalancing`. -/
theorem bivBalancing_def {R : Type*} [Ring R] (y t : R) (n : ℕ) :
    bivBalancing y t n = LinearRecurrence.horadam 0 1 (6 * y) (-t) n := by rfl

@[simp, grind =] theorem bivBalancing_zero {R : Type*} [Ring R] (y t : R) :
    bivBalancing y t 0 = 0 := by rfl
@[simp, grind =] theorem bivBalancing_one {R : Type*} [Ring R] (y t : R) :
    bivBalancing y t 1 = 1 := by rfl
@[simp, grind =] theorem bivBalancing_add_two {R : Type*} [Ring R] (y t : R) (n : ℕ) :
    bivBalancing y t (n + 2) = 6 * y * bivBalancing y t (n + 1) - t * bivBalancing y t n := by
  rw [bivBalancing_def, LinearRecurrence.horadam_add_two, neg_mul, sub_eq_add_neg]; rfl

/-- Bivariate Lucas-balancing sequence $C_n(y, t)$ satisfying $C_0(y, t) = 1$, $C_1(y, t) = 3y$,
and $C_{n+2}(y, t) = 6y C_{n+1}(y, t) - t C_n(y, t)$. -/
def bivLucasBalancing {R : Type*} [Ring R] (y t : R) (n : ℕ) : R :=
  LinearRecurrence.horadam 1 (3 * y) (6 * y) (-t) n

/-- Unfolding lemma for `bivLucasBalancing`. -/
theorem bivLucasBalancing_def {R : Type*} [Ring R] (y t : R) (n : ℕ) :
    bivLucasBalancing y t n = LinearRecurrence.horadam 1 (3 * y) (6 * y) (-t) n := by rfl

@[simp, grind =] theorem bivLucasBalancing_zero {R : Type*} [Ring R] (y t : R) :
    bivLucasBalancing y t 0 = 1 := by rfl
@[simp, grind =] theorem bivLucasBalancing_one {R : Type*} [Ring R] (y t : R) :
    bivLucasBalancing y t 1 = 3 * y := by rfl
@[simp, grind =] theorem bivLucasBalancing_add_two {R : Type*} [Ring R] (y t : R) (n : ℕ) :
    bivLucasBalancing y t (n + 2) =
      6 * y * bivLucasBalancing y t (n + 1) - t * bivLucasBalancing y t n := by
  rw [bivLucasBalancing_def, LinearRecurrence.horadam_add_two, neg_mul, sub_eq_add_neg]; rfl

/-- Univariate balancing polynomial $B_n(X) \in R[X]$ satisfying $B_0(X) = 0$, $B_1(X) = 1$, and
$B_{n+2}(X) = 6 X B_{n+1}(X) - B_n(X)$. -/
noncomputable def balancingPoly (R : Type*) [Ring R] (n : ℕ) : Polynomial R :=
  LinearRecurrence.horadam 0 1 (6 * Polynomial.X) (-1) n

/-- Unfolding lemma for `balancingPoly`. -/
theorem balancingPoly_def (R : Type*) [Ring R] (n : ℕ) :
    balancingPoly R n = LinearRecurrence.horadam 0 1 (6 * Polynomial.X) (-1) n := by rfl

@[simp, grind =] theorem balancingPoly_zero (R : Type*) [Ring R] : balancingPoly R 0 = 0 := by rfl
@[simp, grind =] theorem balancingPoly_one (R : Type*) [Ring R] : balancingPoly R 1 = 1 := by rfl
@[simp, grind =] theorem balancingPoly_add_two (R : Type*) [Ring R] (n : ℕ) :
    balancingPoly R (n + 2) = 6 * Polynomial.X * balancingPoly R (n + 1) - balancingPoly R n := by
  rw [balancingPoly_def, LinearRecurrence.horadam_add_two, neg_one_mul, sub_eq_add_neg]; rfl

/-- Univariate Lucas-balancing polynomial $C_n(X) \in R[X]$ satisfying $C_0(X) = 1$,
$C_1(X) = 3 X$, and $C_{n+2}(X) = 6 X C_{n+1}(X) - C_n(X)$. -/
noncomputable def lucasBalancingPoly (R : Type*) [Ring R] (n : ℕ) : Polynomial R :=
  LinearRecurrence.horadam 1 (3 * Polynomial.X) (6 * Polynomial.X) (-1) n

/-- Unfolding lemma for `lucasBalancingPoly`. -/
theorem lucasBalancingPoly_def (R : Type*) [Ring R] (n : ℕ) :
    lucasBalancingPoly R n =
      LinearRecurrence.horadam 1 (3 * Polynomial.X) (6 * Polynomial.X) (-1) n := by rfl

@[simp, grind =] theorem lucasBalancingPoly_zero (R : Type*) [Ring R] :
    lucasBalancingPoly R 0 = 1 := by rfl
@[simp, grind =] theorem lucasBalancingPoly_one (R : Type*) [Ring R] :
    lucasBalancingPoly R 1 = 3 * Polynomial.X := by rfl
@[simp, grind =] theorem lucasBalancingPoly_add_two (R : Type*) [Ring R] (n : ℕ) :
    lucasBalancingPoly R (n + 2) =
      6 * Polynomial.X * lucasBalancingPoly R (n + 1) - lucasBalancingPoly R n := by
  rw [lucasBalancingPoly_def, LinearRecurrence.horadam_add_two, neg_one_mul, sub_eq_add_neg]; rfl

/-- Specialization $t = 1$: $B^*_n(y, 1)$ equals `Polynomial.eval y (balancingPoly R n)`. -/
@[simp, grind =] theorem bivBalancing_one_right {R : Type*} [CommRing R] (y : R) (n : ℕ) :
    bivBalancing y 1 n = Polynomial.eval y (balancingPoly R n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 => simp [ih0, ih1]

/-- Specialization $t = 1$: $C_n(y, 1)$ equals `Polynomial.eval y (lucasBalancingPoly R n)`. -/
@[simp, grind =] theorem bivLucasBalancing_one_right {R : Type*} [CommRing R] (y : R) (n : ℕ) :
    bivLucasBalancing y 1 n = Polynomial.eval y (lucasBalancingPoly R n) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 => simp [ih0, ih1]

/-- Specialization $y = t = 1$: $B^*_n(1, 1) = B_n$ (`Nat.balancingNumber n`). -/
@[grind =] theorem bivBalancing_one_one {R : Type*} [Ring R] (n : ℕ) :
    bivBalancing (1 : R) 1 n = (Nat.balancingNumber n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Nat.balancingNumber_def, Nat.balancingPair_def]
  | one =>
    simp [Nat.balancingNumber_succ, Nat.balancingNumber_def,
      Nat.lucasBalancingNumber_def, Nat.balancingPair_def]
  | more k ih0 ih1 =>
    have hrec := congrArg (Nat.cast (R := R)) (Nat.balancingNumber_add_two_add k)
    push_cast at hrec
    rw [bivBalancing_add_two, ih0, ih1, mul_one, one_mul]
    exact sub_eq_iff_eq_add.mpr hrec.symm

/-- Specialization $y = t = 1$: $C_n(1, 1) = C_n$ (`Nat.lucasBalancingNumber n`). -/
@[grind =] theorem bivLucasBalancing_one_one {R : Type*} [Ring R] (n : ℕ) :
    bivLucasBalancing (1 : R) 1 n = (Nat.lucasBalancingNumber n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp [Nat.lucasBalancingNumber_def, Nat.balancingPair_def]
  | one =>
    simp [Nat.lucasBalancingNumber_succ, Nat.balancingNumber_def,
      Nat.lucasBalancingNumber_def, Nat.balancingPair_def]
  | more k ih0 ih1 =>
    have hrec := congrArg (Nat.cast (R := R)) (Nat.lucasBalancingNumber_add_two_add k)
    push_cast at hrec
    rw [bivLucasBalancing_add_two, ih0, ih1, mul_one, one_mul]
    exact sub_eq_iff_eq_add.mpr hrec.symm

/-- Evaluating `balancingPoly R n` at $1$ yields `Nat.balancingNumber n`. -/
@[simp, grind =] theorem eval_one_balancingPoly {R : Type*} [CommRing R] (n : ℕ) :
    Polynomial.eval (1 : R) (balancingPoly R n) = (Nat.balancingNumber n : R) := by
  rw [← bivBalancing_one_right, bivBalancing_one_one]

/-- Evaluating `lucasBalancingPoly R n` at $1$ yields `Nat.lucasBalancingNumber n`. -/
@[simp, grind =] theorem eval_one_lucasBalancingPoly {R : Type*} [CommRing R] (n : ℕ) :
    Polynomial.eval (1 : R) (lucasBalancingPoly R n) = (Nat.lucasBalancingNumber n : R) := by
  rw [← bivLucasBalancing_one_right, bivLucasBalancing_one_one]

/-! ### Root-symmetric identifications and Binet formulas (even at zero discriminant) -/

/-- Root-symmetric identification for `bivFibonacci`: whenever `x₁ + x₂ = y` and `x₁ * x₂ = -t`
in a commutative ring `R`, `symmS x₁ x₂ ((n : ℤ) - 1) = bivFibonacci y t n` for all `n : ℕ`. -/
theorem symmS_eq_bivFibonacci {R : Type*} [CommRing R] {x₁ x₂ y t : R}
    (hsum : x₁ + x₂ = y) (hprod : x₁ * x₂ = -t) (n : ℕ) :
    symmS x₁ x₂ ((n : ℤ) - 1) = bivFibonacci y t n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [bivFibonacci_add_two, ← ih0, ← ih1,
      show ((k + 1 + 1 : ℕ) : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) by omega,
      show ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) by omega,
      symmS_natCast, symmS_natCast, symmS_natCast_sub_one]
    rcases k with _ | m
    · simp [hsum]
    · rw [symmSA_add_two, hsum, hprod]; ring

/-- Root-symmetric identification for `bivLucas`: whenever `x₁ + x₂ = y` and `x₁ * x₂ = -t`
in a commutative ring `R`, `symmPhi x₁ x₂ n = bivLucas y t n` for all `n : ℕ`. -/
theorem symmPhi_eq_bivLucas {R : Type*} [CommRing R] {x₁ x₂ y t : R}
    (hsum : x₁ + x₂ = y) (hprod : x₁ * x₂ = -t) (n : ℕ) :
    symmPhi x₁ x₂ n = bivLucas y t n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp [hsum]
  | more k ih0 ih1 =>
    rw [bivLucas_add_two, ← ih0, ← ih1, symmPhi_def, symmPhi_def, symmPhi_def]
    have hrec : x₁ ^ (k + 2) + x₂ ^ (k + 2) =
        (x₁ + x₂) * (x₁ ^ (k + 1) + x₂ ^ (k + 1)) - (x₁ * x₂) * (x₁ ^ k + x₂ ^ k) := by ring
    rw [hrec, hsum, hprod]; ring

/-- Explicit root-symmetric specialization `x₁ = (y + δ) / 2`, `x₂ = (y - δ) / 2` with
`δ ^ 2 = y ^ 2 + 4 * t` for `bivFibonacci` and `bivLucas`. -/
theorem symmS_symmPhi_eq_bivFibonacci_bivLucas {R : Type*} [CommRing R] [Algebra ℚ R]
    {y t δ : R} (hδ : δ ^ 2 = y ^ 2 + 4 * t) (n : ℕ) :
    let x₁ := algebraMap ℚ R (1 / 2 : ℚ) * (y + δ)
    let x₂ := algebraMap ℚ R (1 / 2 : ℚ) * (y - δ)
    symmS x₁ x₂ ((n : ℤ) - 1) = bivFibonacci y t n ∧ symmPhi x₁ x₂ n = bivLucas y t n := by
  intro x₁ x₂
  have hquarter : algebraMap ℚ R (1 / 2 : ℚ) * algebraMap ℚ R (1 / 2 : ℚ) * (4 : R) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 4, ← map_mul, ← map_mul]; norm_num
  have hsum : x₁ + x₂ = y := by
    dsimp only [x₁, x₂]; linear_combination y * half_mul_two_eq_one (R := R)
  have hprod : x₁ * x₂ = -t := by
    dsimp only [x₁, x₂]
    linear_combination -algebraMap ℚ R (1 / 2 : ℚ) * algebraMap ℚ R (1 / 2 : ℚ) * hδ - t * hquarter
  exact ⟨symmS_eq_bivFibonacci hsum hprod n, symmPhi_eq_bivLucas hsum hprod n⟩

/-- Binet formula for `bivFibonacci` over a field `K` of characteristic zero. -/
theorem bivFibonacci_eq_div {K : Type*} [Field K] [CharZero K] {y t δ : K}
    (hδ : δ ^ 2 = y ^ 2 + 4 * t) (hne : δ ≠ 0) (n : ℕ) :
    bivFibonacci y t n = (((y + δ) / 2) ^ n - ((y - δ) / 2) ^ n) / δ := by
  have hpair := symmS_symmPhi_eq_bivFibonacci_bivLucas hδ n
  have hx1 : algebraMap ℚ K (1 / 2 : ℚ) * (y + δ) = (y + δ) / 2 := by
    simp only [map_div₀, map_one, map_ofNat]; ring
  have hx2 : algebraMap ℚ K (1 / 2 : ℚ) * (y - δ) = (y - δ) / 2 := by
    simp only [map_div₀, map_one, map_ofNat]; ring
  have hsub := sub_mul_symmS_natCast_sub_one ((y + δ) / 2) ((y - δ) / 2) n
  dsimp only at hpair; rw [hx1, hx2] at hpair
  rw [hpair.1, show (y + δ) / 2 - (y - δ) / 2 = δ by ring] at hsub
  exact (eq_div_iff hne).mpr (by rw [mul_comm, hsub])

/-- Binet formula for `bivLucas` over a field `K` of characteristic zero. -/
theorem bivLucas_eq_add {K : Type*} [Field K] [CharZero K] {y t δ : K}
    (hδ : δ ^ 2 = y ^ 2 + 4 * t) (n : ℕ) :
    bivLucas y t n = ((y + δ) / 2) ^ n + ((y - δ) / 2) ^ n := by
  have hpair := symmS_symmPhi_eq_bivFibonacci_bivLucas hδ n
  have hx1 : algebraMap ℚ K (1 / 2 : ℚ) * (y + δ) = (y + δ) / 2 := by
    simp only [map_div₀, map_one, map_ofNat]; ring
  have hx2 : algebraMap ℚ K (1 / 2 : ℚ) * (y - δ) = (y - δ) / 2 := by
    simp only [map_div₀, map_one, map_ofNat]; ring
  dsimp only at hpair; rw [hx1, hx2, symmPhi_def] at hpair; exact hpair.2.symm

/-- Real `Real.sqrt` Binet formula for `bivFibonacci` when $y^2 + 4t > 0$. -/
theorem bivFibonacci_eq_div_real_sqrt {y t : ℝ} (hpos : 0 < y ^ 2 + 4 * t) (n : ℕ) :
    bivFibonacci y t n =
      (((y + √(y ^ 2 + 4 * t)) / 2) ^ n - ((y - √(y ^ 2 + 4 * t)) / 2) ^ n) /
        √(y ^ 2 + 4 * t) :=
  bivFibonacci_eq_div (Real.sq_sqrt hpos.le) (Real.sqrt_ne_zero'.mpr hpos) n

/-- Real `Real.sqrt` Binet formula for `bivLucas` when $y^2 + 4t \ge 0$. -/
theorem bivLucas_eq_add_real_sqrt {y t : ℝ} (hnonneg : 0 ≤ y ^ 2 + 4 * t) (n : ℕ) :
    bivLucas y t n = ((y + √(y ^ 2 + 4 * t)) / 2) ^ n + ((y - √(y ^ 2 + 4 * t)) / 2) ^ n :=
  bivLucas_eq_add (Real.sq_sqrt hnonneg) n

/-- Root-symmetric identification for `bivBalancing`: whenever `x₁ + x₂ = 6 * y` and `x₁ * x₂ = t`
in a commutative ring `R`, `symmS x₁ x₂ ((n : ℤ) - 1) = bivBalancing y t n` for all `n : ℕ`. -/
theorem symmS_eq_bivBalancing {R : Type*} [CommRing R] {x₁ x₂ y t : R}
    (hsum : x₁ + x₂ = 6 * y) (hprod : x₁ * x₂ = t) (n : ℕ) :
    symmS x₁ x₂ ((n : ℤ) - 1) = bivBalancing y t n := by
  simpa only [bivBalancing_def, bivFibonacci_def] using
    symmS_eq_bivFibonacci hsum (show x₁ * x₂ = -(-t) by rw [neg_neg, hprod]) n

/-- Root-symmetric identification for `bivLucasBalancing`: whenever `x₁ + x₂ = 6 * y` and
`x₁ * x₂ = t` in a commutative ring `R`, `symmPhi x₁ x₂ n = 2 * bivLucasBalancing y t n` for all
`n : ℕ`. -/
theorem symmPhi_eq_two_mul_bivLucasBalancing {R : Type*} [CommRing R] {x₁ x₂ y t : R}
    (hsum : x₁ + x₂ = 6 * y) (hprod : x₁ * x₂ = t) (n : ℕ) :
    symmPhi x₁ x₂ n = 2 * bivLucasBalancing y t n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => rw [symmPhi_one, hsum, bivLucasBalancing_one]; ring
  | more k ih0 ih1 =>
    rw [bivLucasBalancing_add_two, mul_sub, mul_left_comm, ← ih1, mul_left_comm 2 t, ← ih0,
      symmPhi_def, symmPhi_def, symmPhi_def]
    have hrec : x₁ ^ (k + 2) + x₂ ^ (k + 2) =
        (x₁ + x₂) * (x₁ ^ (k + 1) + x₂ ^ (k + 1)) - (x₁ * x₂) * (x₁ ^ k + x₂ ^ k) := by ring
    rw [hrec, hsum, hprod]

/-- Explicit root-symmetric specialization `x₁ = 3 * y + δ`, `x₂ = 3 * y - δ` with
`δ ^ 2 = 9 * y ^ 2 - t` for `bivBalancing` and `bivLucasBalancing`. -/
theorem symmS_symmPhi_eq_bivBalancing_bivLucasBalancing {R : Type*} [CommRing R]
    {y t δ : R} (hδ : δ ^ 2 = 9 * y ^ 2 - t) (n : ℕ) :
    let x₁ := 3 * y + δ
    let x₂ := 3 * y - δ
    symmS x₁ x₂ ((n : ℤ) - 1) = bivBalancing y t n ∧
      symmPhi x₁ x₂ n = 2 * bivLucasBalancing y t n := by
  intro x₁ x₂
  have hsum : x₁ + x₂ = 6 * y := by dsimp only [x₁, x₂]; ring
  have hprod : x₁ * x₂ = t := by dsimp only [x₁, x₂]; linear_combination -hδ
  exact ⟨symmS_eq_bivBalancing hsum hprod n, symmPhi_eq_two_mul_bivLucasBalancing hsum hprod n⟩

/-- Binet formula for `bivBalancing` over a field `K` of characteristic zero. -/
theorem bivBalancing_eq_div {K : Type*} [Field K] [CharZero K] {y t δ : K}
    (hδ : δ ^ 2 = 9 * y ^ 2 - t) (hne : δ ≠ 0) (n : ℕ) :
    bivBalancing y t n = ((3 * y + δ) ^ n - (3 * y - δ) ^ n) / (2 * δ) := by
  have hpair := symmS_symmPhi_eq_bivBalancing_bivLucasBalancing hδ n
  have hsub := sub_mul_symmS_natCast_sub_one (3 * y + δ) (3 * y - δ) n
  dsimp only at hpair
  rw [hpair.1, show (3 * y + δ) - (3 * y - δ) = 2 * δ by ring] at hsub
  exact (eq_div_iff (mul_ne_zero two_ne_zero hne)).mpr (by rw [mul_comm, hsub])

/-- Binet formula for `bivLucasBalancing` over a field `K` of characteristic zero. -/
theorem bivLucasBalancing_eq_half_add {K : Type*} [Field K] [CharZero K] {y t δ : K}
    (hδ : δ ^ 2 = 9 * y ^ 2 - t) (n : ℕ) :
    bivLucasBalancing y t n = ((3 * y + δ) ^ n + (3 * y - δ) ^ n) / 2 := by
  have hpair := symmS_symmPhi_eq_bivBalancing_bivLucasBalancing hδ n
  dsimp only at hpair; rw [symmPhi_def] at hpair
  exact (eq_div_iff (two_ne_zero (α := K))).mpr (by rw [mul_comm, hpair.2])

/-- Real `Real.sqrt` Binet formula for `bivBalancing` when $9y^2 - t > 0$. -/
theorem bivBalancing_eq_div_real_sqrt {y t : ℝ} (hpos : 0 < 9 * y ^ 2 - t) (n : ℕ) :
    bivBalancing y t n =
      ((3 * y + √(9 * y ^ 2 - t)) ^ n - (3 * y - √(9 * y ^ 2 - t)) ^ n) /
        (2 * √(9 * y ^ 2 - t)) :=
  bivBalancing_eq_div (Real.sq_sqrt hpos.le) (Real.sqrt_ne_zero'.mpr hpos) n

/-- Real `Real.sqrt` Binet formula for `bivLucasBalancing` when $9y^2 - t \ge 0$. -/
theorem bivLucasBalancing_eq_half_add_real_sqrt {y t : ℝ} (hnonneg : 0 ≤ 9 * y ^ 2 - t) (n : ℕ) :
    bivLucasBalancing y t n =
      ((3 * y + √(9 * y ^ 2 - t)) ^ n + (3 * y - √(9 * y ^ 2 - t)) ^ n) / 2 :=
  bivLucasBalancing_eq_half_add (Real.sq_sqrt hnonneg) n

end BivariateSequences

/-! ### Universal bivariate polynomial transfer (reducing `(y, t)` to `δ² = y² + 4t` / `9y² - t`) -/

section UniversalBivariateTransfer

/-- Universal bivariate polynomial evaluation `(y, t) ↦ P(y, t)` for
`P : Polynomial (Polynomial ℚ)` into any commutative `ℚ`-algebra `R`. -/
noncomputable def bivPolyEval {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) :
    Polynomial (Polynomial ℚ) →+* R :=
  Polynomial.eval₂RingHom (Polynomial.aeval (R := ℚ) y).toRingHom t

/-- Unfolding lemma for `bivPolyEval`. -/
theorem bivPolyEval_def {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) :
    bivPolyEval y t = Polynomial.eval₂RingHom (Polynomial.aeval (R := ℚ) y).toRingHom t := by rfl

@[simp] theorem bivPolyEval_C_X {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) :
    bivPolyEval y t (Polynomial.C Polynomial.X) = y := by simp [bivPolyEval_def]
@[simp] theorem bivPolyEval_X {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) :
    bivPolyEval y t Polynomial.X = t := by simp [bivPolyEval_def]
@[simp] theorem bivPolyEval_C_C {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) (q : ℚ) :
    bivPolyEval y t (Polynomial.C (Polynomial.C q)) = algebraMap ℚ R q := by simp [bivPolyEval_def]

@[simp] theorem bivPolyEval_bivFibonacci {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R)
    (a b : Polynomial (Polynomial ℚ)) (n : ℕ) :
    bivPolyEval y t (bivFibonacci a b n) =
      bivFibonacci (bivPolyEval y t a) (bivPolyEval y t b) n := by
  rw [bivFibonacci_def, bivFibonacci_def, LinearRecurrence.horadam_map, map_zero, map_one]

@[simp] theorem bivPolyEval_bivLucas {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R)
    (a b : Polynomial (Polynomial ℚ)) (n : ℕ) :
    bivPolyEval y t (bivLucas a b n) = bivLucas (bivPolyEval y t a) (bivPolyEval y t b) n := by
  rw [bivLucas_def, bivLucas_def, LinearRecurrence.horadam_map, map_ofNat]

@[simp] theorem bivPolyEval_bivBalancing {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R)
    (a b : Polynomial (Polynomial ℚ)) (n : ℕ) :
    bivPolyEval y t (bivBalancing a b n) =
      bivBalancing (bivPolyEval y t a) (bivPolyEval y t b) n := by
  rw [bivBalancing_def, bivBalancing_def, LinearRecurrence.horadam_map, map_zero, map_one,
    map_neg, map_mul, map_ofNat]

@[simp] theorem bivPolyEval_bivLucasBalancing {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R)
    (a b : Polynomial (Polynomial ℚ)) (n : ℕ) :
    bivPolyEval y t (bivLucasBalancing a b n) =
      bivLucasBalancing (bivPolyEval y t a) (bivPolyEval y t b) n := by
  rw [bivLucasBalancing_def, bivLucasBalancing_def, LinearRecurrence.horadam_map, map_one,
    map_neg, map_mul, map_mul, map_ofNat, map_ofNat]

private lemma bivPolyEval_C_X_eq_comp (q P : Polynomial (Polynomial ℚ)) :
    bivPolyEval (Polynomial.C Polynomial.X) q P = P.comp q := by
  rw [bivPolyEval_def, Polynomial.coe_eval₂RingHom, Polynomial.comp]
  congr 1; apply Polynomial.ringHom_ext <;> simp

/-- Universal quadratic substitution polynomial $q_1(\delta) = \frac{1}{4}(\delta^2 - Y^2)$ for
bivariate Fibonacci/Lucas identities ($Y^2 + 4 q_1(\delta) = \delta^2$). -/
noncomputable def fibLucasCompPoly : Polynomial (Polynomial ℚ) :=
  Polynomial.C (Polynomial.C (1 / 4 : ℚ)) * Polynomial.X ^ 2 -
    Polynomial.C (Polynomial.C (1 / 4 : ℚ) * Polynomial.X ^ 2)

/-- Unfolding lemma for `fibLucasCompPoly`. -/
theorem fibLucasCompPoly_def :
    fibLucasCompPoly =
      Polynomial.C (Polynomial.C (1 / 4 : ℚ)) * Polynomial.X ^ 2 -
        Polynomial.C (Polynomial.C (1 / 4 : ℚ) * Polynomial.X ^ 2) := by rfl

/-- Degree of `fibLucasCompPoly` in the outer variable is $2$. -/
theorem natDegree_fibLucasCompPoly : fibLucasCompPoly.natDegree = 2 := by
  rw [fibLucasCompPoly_def, Polynomial.natDegree_sub_C]
  exact Polynomial.natDegree_C_mul_X_pow 2 _ (Polynomial.C_ne_zero.mpr (by norm_num))

/-- Discriminant identity $\delta^2 = Y^2 + 4 q_1(\delta)$ for `fibLucasCompPoly`. -/
theorem X_sq_eq_fibLucasCompPoly :
    (Polynomial.X : Polynomial (Polynomial ℚ)) ^ 2 =
      (Polynomial.C Polynomial.X) ^ 2 + 4 * fibLucasCompPoly := by
  rw [fibLucasCompPoly_def]
  have hq : (4 : Polynomial ℚ) * Polynomial.C (1 / 4 : ℚ) = 1 := by
    rw [← map_ofNat Polynomial.C 4, ← map_mul]; norm_num
  have hqC := congrArg Polynomial.C hq
  simp only [map_mul, map_ofNat, map_one] at hqC
  simp only [map_mul, map_pow]
  linear_combination (Polynomial.C Polynomial.X ^ 2 - Polynomial.X ^ 2) * hqC

/-- Universal bivariate polynomial transfer for Fibonacci/Lucas identities. -/
theorem bivPolyEval_eq_of_fibLucasCompPoly {P Q : Polynomial (Polynomial ℚ)}
    (h : bivPolyEval (Polynomial.C Polynomial.X) fibLucasCompPoly P =
      bivPolyEval (Polynomial.C Polynomial.X) fibLucasCompPoly Q)
    {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) :
    bivPolyEval y t P = bivPolyEval y t Q := by
  rw [bivPolyEval_C_X_eq_comp, bivPolyEval_C_X_eq_comp, ← sub_eq_zero, ← Polynomial.sub_comp,
    Polynomial.comp_eq_zero_iff] at h
  have hpq : P = Q := sub_eq_zero.mp (h.resolve_right fun ⟨_, hC⟩ ↦ by
    have hd := congrArg Polynomial.natDegree hC
    rw [natDegree_fibLucasCompPoly, Polynomial.natDegree_C] at hd; norm_num at hd)
  rw [hpq]

/-- Universal quadratic substitution polynomial $q_2(\delta) = 9 Y^2 - \delta^2$ for bivariate
balancing/Lucas-balancing identities ($9 Y^2 - q_2(\delta) = \delta^2$). -/
noncomputable def balLucasCompPoly : Polynomial (Polynomial ℚ) :=
  Polynomial.C (9 * Polynomial.X ^ 2) - Polynomial.X ^ 2

/-- Unfolding lemma for `balLucasCompPoly`. -/
theorem balLucasCompPoly_def :
    balLucasCompPoly = Polynomial.C (9 * Polynomial.X ^ 2) - Polynomial.X ^ 2 := by rfl

/-- Degree of `balLucasCompPoly` in the outer variable is $2$. -/
theorem natDegree_balLucasCompPoly : balLucasCompPoly.natDegree = 2 := by
  have hneg : balLucasCompPoly =
      Polynomial.C (-1 : Polynomial ℚ) * Polynomial.X ^ 2 -
        Polynomial.C (-9 * Polynomial.X ^ 2) := by
    rw [balLucasCompPoly_def]; simp only [map_neg, map_one, map_mul, map_ofNat, map_pow]; ring
  rw [hneg, Polynomial.natDegree_sub_C]
  exact Polynomial.natDegree_C_mul_X_pow 2 _ (by norm_num)

/-- Discriminant identity $\delta^2 = 9 Y^2 - q_2(\delta)$ for `balLucasCompPoly`. -/
theorem X_sq_eq_balLucasCompPoly :
    (Polynomial.X : Polynomial (Polynomial ℚ)) ^ 2 =
      9 * (Polynomial.C Polynomial.X) ^ 2 - balLucasCompPoly := by
  rw [balLucasCompPoly_def]; simp only [map_mul, map_ofNat, map_pow]; ring

/-- Universal bivariate polynomial transfer for balancing/Lucas-balancing identities. -/
theorem bivPolyEval_eq_of_balLucasCompPoly {P Q : Polynomial (Polynomial ℚ)}
    (h : bivPolyEval (Polynomial.C Polynomial.X) balLucasCompPoly P =
      bivPolyEval (Polynomial.C Polynomial.X) balLucasCompPoly Q)
    {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) :
    bivPolyEval y t P = bivPolyEval y t Q := by
  rw [bivPolyEval_C_X_eq_comp, bivPolyEval_C_X_eq_comp, ← sub_eq_zero, ← Polynomial.sub_comp,
    Polynomial.comp_eq_zero_iff] at h
  have hpq : P = Q := sub_eq_zero.mp (h.resolve_right fun ⟨_, hC⟩ ↦ by
    have hd := congrArg Polynomial.natDegree hC
    rw [natDegree_balLucasCompPoly, Polynomial.natDegree_C] at hd; norm_num at hd)
  rw [hpq]

end UniversalBivariateTransfer

end Papers.arxiv_2504_20219

end
