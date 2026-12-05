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

public import Papers.arxiv_2504_20219.Preliminaries

/-!
# Symmetric Function Convolutions and Bivariate Sequence Identities (`arXiv:2504.20219v1`)

This module formalizes Section 2 of Bouzeraib, Boussayoud, and Boulaaras, *"The new combinatorial
identities of symmetric functions"* (`arXiv:2504.20219v1`).

## Main declarations

* `Papers.arxiv_2504_20219.theorem1_part1_divFree`, `Papers.arxiv_2504_20219.theorem1_part1`,
  `Papers.arxiv_2504_20219.theorem1_part2`, `Papers.arxiv_2504_20219.theorem1_part3`: binomial
  convolution identities for `symmS` and `symmPhi` proved via `egfSymmS` and `egfSymmPhi`.
* `Papers.arxiv_2504_20219.theorem2_part1`, `Papers.arxiv_2504_20219.theorem2_part2_divFree`,
  `Papers.arxiv_2504_20219.theorem2_part2`, `Papers.arxiv_2504_20219.theorem2_part3`: ordinary
  (non-binomial) convolution identities for `symmS` and `symmPhi`.
* `Papers.arxiv_2504_20219.corollary1_part1_divFree`–`corollary2_part3`,
  `fibLucasPoly_binomial_and_ordinary_convolutions`,
  `fibLucasNumber_binomial_and_ordinary_convolutions`: bivariate Fibonacci and Lucas binomial and
  ordinary convolutions and their univariate polynomial ($t = 1$) and integer ($y = t = 1$)
  specializations.
* `Papers.arxiv_2504_20219.corollary3_part1_divFree`–`corollary4_part3`,
  `balancingPoly_binomial_and_ordinary_convolutions`,
  `balancingNumber_binomial_and_ordinary_convolutions`: bivariate balancing and Lucas-balancing
  binomial and ordinary convolutions and their univariate polynomial ($t = 1$) and integer
  ($y = t = 1$) specializations.

## Source correspondence

- `main.tex` (Section 2):
  - Theorem 1 (`\label{th3}`, `\eqref{xx}`, `\eqref{a2}`, `\eqref{a3}`):
    `theorem1_part1_divFree`, `theorem1_part1`, `theorem1_part2`, `theorem1_part3`
  - Theorem 2 (`\label{th5}`, `\eqref{nnn}`, `\eqref{bc}`, `\eqref{cvv}`): `theorem2_part1`,
    `theorem2_part2_divFree`, `theorem2_part2`, `theorem2_part3`
  - Case 1, Corollary 1: `corollary1_part1_divFree`,
    `corollary1_part1`, `corollary1_part2`, `corollary1_part3`
  - Case 1, Corollary 2: `corollary2_part1_divFree`, `corollary2_part1`,
    `corollary2_part2`, `corollary2_part3`
  - Case 1 ($t = 1$ and $y = t = 1$): `fibLucasPoly_binomial_and_ordinary_convolutions`,
    `fibLucasNumber_binomial_and_ordinary_convolutions`
  - Case 2, Corollary 3: `corollary3_part1_divFree`,
    `corollary3_part1`, `corollary3_part2`, `corollary3_part3_two_mul`, `corollary3_part3`
  - Case 2, Corollary 4: `corollary4_part1_divFree`, `corollary4_part1`,
    `corollary4_part2`, `corollary4_part3`
  - Case 2 ($t = 1$ and $y = t = 1$): `balancingPoly_binomial_and_ordinary_convolutions`,
    `balancingNumber_binomial_and_ordinary_convolutions`

## Formalization Notes

- **Section 2.1, Theorem 1** (`main.tex:339`, `\eqref{xx}`): `main.tex` prints the summation bound
  $\sum_{n=0}^n$ in place of $\sum_{k=0}^n$ (and $\frac{1}{(x_1 + x_2)^2}$ in the proof display at
  `main.tex:356`).
- **Section 2.2, Case 1, Corollary 1 (second identity)** (`main.tex:400`): `main.tex` prints
  $2^n F_n(y, t) + 2 y^n$ on the right-hand side instead of $2^n L_n(y, t) + 2 y^n$.
- **Section 2.2, Case 2, Corollary 4 (second identity)** (`main.tex:433`):
  `main.tex` prints $B^*_{n+1}(x, y)$ on the right-hand side instead of $B^*_{n+1}(y, t)$.
-/

public section

namespace Papers.arxiv_2504_20219

open Finset PaperLib

/-! ### Ring-homomorphism naturality and symmetry helpers -/

section Helpers

/-- Ring homomorphisms preserve `symmSA`. -/
@[simp]
theorem map_symmSA {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (x₁ x₂ : R) (n : ℕ) : f (symmSA x₁ x₂ n) = symmSA (f x₁) (f x₂) n := by
  simp [symmSA_def, map_sum, map_mul, map_pow]

/-- Ring homomorphisms preserve `symmS`. -/
@[simp]
theorem map_symmS {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (x₁ x₂ : R) (n : ℤ) : f (symmS x₁ x₂ n) = symmS (f x₁) (f x₂) n := by
  rcases le_or_gt 0 n with hn | hn
  · simp [symmS_def, ite_eq_left hn]
  · simp [symmS_of_neg _ _ hn]

/-- Ring homomorphisms preserve `symmPhi`. -/
@[simp]
theorem map_symmPhi {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (x₁ x₂ : R) (n : ℕ) : f (symmPhi x₁ x₂ n) = symmPhi (f x₁) (f x₂) n := by
  simp [symmPhi_def]

/-- Symmetry $S_n(x_1 + x_2) = S_n(x_2 + x_1)$. -/
theorem symmSA_comm {R : Type*} [CommSemiring R] (x₁ x₂ : R) (n : ℕ) :
    symmSA x₁ x₂ n = symmSA x₂ x₁ n := by
  rw [symmSA_def, symmSA_def, ← sum_range_reflect]
  refine sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  rw [show n + 1 - 1 - i = n - i by omega, Nat.sub_sub_self hin, mul_comm]

private lemma egfSymmPhi_sq {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) :
    egfSymmPhi x₁ x₂ * egfSymmPhi x₁ x₂ =
      PowerSeries.egf (fun k ↦ 2 ^ k * symmPhi x₁ x₂ k + 2 * (x₁ + x₂) ^ k) := by
  rw [egfSymmPhi_eq]
  have h11 := PowerSeries.exp_mul_exp_eq_exp_add x₁ x₁
  have h22 := PowerSeries.exp_mul_exp_eq_exp_add x₂ x₂
  have h12 := PowerSeries.exp_mul_exp_eq_exp_add x₁ x₂
  have hsum : (PowerSeries.rescale x₁ (PowerSeries.exp R) +
        PowerSeries.rescale x₂ (PowerSeries.exp R)) *
      (PowerSeries.rescale x₁ (PowerSeries.exp R) +
        PowerSeries.rescale x₂ (PowerSeries.exp R)) =
      PowerSeries.rescale (x₁ + x₁) (PowerSeries.exp R) +
        PowerSeries.rescale (x₂ + x₂) (PowerSeries.exp R) +
        2 * PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) := by
    linear_combination h11 + h22 + 2 * h12
  rw [hsum, rescale_exp_eq_egf, rescale_exp_eq_egf, rescale_exp_eq_egf]
  ext n
  rw [map_add, map_add, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_egf, PowerSeries.coeff_egf,
    PowerSeries.coeff_egf, PowerSeries.coeff_egf, symmPhi_def, ← two_mul x₁, ← two_mul x₂]
  ring

private lemma sub_sq_smul_egfSymmS_sq {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) :
    (x₁ - x₂) ^ 2 • (egfSymmS x₁ x₂ * egfSymmS x₁ x₂) =
      PowerSeries.egf (fun k ↦ 2 ^ k * symmPhi x₁ x₂ k - 2 * (x₁ + x₂) ^ k) := by
  have hmul : (x₁ - x₂) ^ 2 • (egfSymmS x₁ x₂ * egfSymmS x₁ x₂) =
      ((x₁ - x₂) • egfSymmS x₁ x₂) * ((x₁ - x₂) • egfSymmS x₁ x₂) := by
    rw [smul_mul_smul_comm, sq]
  rw [hmul, sub_smul_egfSymmS]
  have h11 := PowerSeries.exp_mul_exp_eq_exp_add x₁ x₁
  have h22 := PowerSeries.exp_mul_exp_eq_exp_add x₂ x₂
  have h12 := PowerSeries.exp_mul_exp_eq_exp_add x₁ x₂
  have hdiff : (PowerSeries.rescale x₁ (PowerSeries.exp R) -
        PowerSeries.rescale x₂ (PowerSeries.exp R)) *
      (PowerSeries.rescale x₁ (PowerSeries.exp R) -
        PowerSeries.rescale x₂ (PowerSeries.exp R)) =
      PowerSeries.rescale (x₁ + x₁) (PowerSeries.exp R) +
        PowerSeries.rescale (x₂ + x₂) (PowerSeries.exp R) -
        2 * PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp R) := by
    linear_combination h11 + h22 - 2 * h12
  rw [hdiff, rescale_exp_eq_egf, rescale_exp_eq_egf, rescale_exp_eq_egf]
  ext n
  rw [map_sub, map_add, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_egf, PowerSeries.coeff_egf,
    PowerSeries.coeff_egf, PowerSeries.coeff_egf, symmPhi_def, ← two_mul x₁, ← two_mul x₂]
  ring

private lemma mvPoly_X_zero_ne_one :
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℚ) ≠ MvPolynomial.X 1 := by
  intro h
  have h1 := congrArg (MvPolynomial.eval ![0, 1]) h
  simp at h1

private lemma mvPoly_int_X_zero_ne_one :
    (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) ℤ) ≠ MvPolynomial.X 1 := by
  intro h
  have h1 := congrArg (MvPolynomial.eval ![0, 1]) h
  simp at h1

end Helpers

/-! ### Section 2.1: Binomial and Ordinary Convolutions of `symmS` and `symmPhi` -/

section Theorems

/-- Division-free binomial self-convolution of `symmS` over any commutative $\mathbb{Q}$-algebra:
$(x_1 - x_2)^2 \sum_{k=0}^n \binom{n}{k} S_{n-k-1}(x_1 + x_2) S_{k-1}(x_1 + x_2) =
2^n \phi_n(x_1 + x_2) - 2(x_1 + x_2)^n$. -/
theorem theorem1_part1_divFree {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) (n : ℕ) :
    (x₁ - x₂) ^ 2 *
        ∑ k ∈ range (n + 1),
          (n.choose k : R) * symmS x₁ x₂ ((n : ℤ) - k - 1) * symmS x₁ x₂ ((k : ℤ) - 1) =
      2 ^ n * symmPhi x₁ x₂ n - 2 * (x₁ + x₂) ^ n := by
  have h := sub_sq_smul_egfSymmS_sq x₁ x₂
  rw [egfSymmS_def, PowerSeries.egf_mul, ← PowerSeries.egf_smul] at h
  have hc := congrFun (egf_injective h) n
  simp only [Pi.smul_apply, smul_eq_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hc
  rw [← hc]
  refine congrArg ((x₁ - x₂) ^ 2 * ·) (sum_congr rfl fun k hk ↦ ?_)
  rw [Nat.cast_sub (mem_range_succ_iff.mp hk)]
  ring

/-- Binomial self-convolution of `symmS` for distinct $x_1 \neq x_2$ over a characteristic-zero
field $K$: $\sum_{k=0}^n \binom{n}{k} S_{n-k-1}(x_1 + x_2) S_{k-1}(x_1 + x_2) =
\frac{1}{(x_1 - x_2)^2}\left(2^n \phi_n(x_1 + x_2) - 2(x_1 + x_2)^n\right)$. -/
theorem theorem1_part1 {K : Type*} [Field K] [CharZero K] {x₁ x₂ : K} (hne : x₁ ≠ x₂) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : K) * symmS x₁ x₂ ((n : ℤ) - k - 1) * symmS x₁ x₂ ((k : ℤ) - 1) =
      (2 ^ n * symmPhi x₁ x₂ n - 2 * (x₁ + x₂) ^ n) / (x₁ - x₂) ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr hne)), mul_comm, theorem1_part1_divFree]

/-- Binomial self-convolution of `symmPhi` over any commutative $\mathbb{Q}$-algebra:
$\sum_{k=0}^n \binom{n}{k} \phi_{n-k}(x_1 + x_2) \phi_k(x_1 + x_2) =
2^n \phi_n(x_1 + x_2) + 2(x_1 + x_2)^n$. -/
theorem theorem1_part2 {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : R) * symmPhi x₁ x₂ (n - k) * symmPhi x₁ x₂ k =
      2 ^ n * symmPhi x₁ x₂ n + 2 * (x₁ + x₂) ^ n := by
  have h := sum_choose_eq_of_egf_mul_eq (by simpa [egfSymmPhi_def] using egfSymmPhi_sq x₁ x₂) n
  have hsum : ∑ k ∈ range (n + 1), (n.choose k : R) * symmPhi x₁ x₂ (n - k) * symmPhi x₁ x₂ k =
      ∑ k ∈ range (n + 1), (n.choose k : R) * symmPhi x₁ x₂ k * symmPhi x₁ x₂ (n - k) :=
    sum_congr rfl fun k _ ↦ by ring
  exact hsum.trans h

private lemma theorem1_part3_generic (n : ℕ) :
    let x₁ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 0
    let x₂ : MvPolynomial (Fin 2) ℚ := MvPolynomial.X 1
    ∑ k ∈ range (n + 1),
        (n.choose k : MvPolynomial (Fin 2) ℚ) *
          symmS x₁ x₂ ((n : ℤ) - k - 1) * symmPhi x₁ x₂ k =
      2 ^ n * symmS x₁ x₂ ((n : ℤ) - 1) := by
  intro x₁ x₂
  have hmul_C : PowerSeries.C (x₁ - x₂) * (egfSymmS x₁ x₂ * egfSymmPhi x₁ x₂) =
      PowerSeries.C (x₁ - x₂) *
        PowerSeries.egf (fun k ↦ 2 ^ k * symmS x₁ x₂ ((k : ℤ) - 1)) := by
    rw [← PowerSeries.smul_eq_C_mul, ← PowerSeries.smul_eq_C_mul, ← smul_mul_assoc,
      sub_smul_egfSymmS, egfSymmPhi_eq]
    have h11 := PowerSeries.exp_mul_exp_eq_exp_add x₁ x₁
    have h22 := PowerSeries.exp_mul_exp_eq_exp_add x₂ x₂
    have h12 := PowerSeries.exp_mul_exp_eq_exp_add x₁ x₂
    have h21 : PowerSeries.rescale x₂ (PowerSeries.exp _) *
          PowerSeries.rescale x₁ (PowerSeries.exp _) =
        PowerSeries.rescale (x₁ + x₂) (PowerSeries.exp _) := by
      rw [add_comm x₁ x₂]
      exact PowerSeries.exp_mul_exp_eq_exp_add x₂ x₁
    have hdiff : (PowerSeries.rescale x₁ (PowerSeries.exp _) -
          PowerSeries.rescale x₂ (PowerSeries.exp _)) *
        (PowerSeries.rescale x₁ (PowerSeries.exp _) +
          PowerSeries.rescale x₂ (PowerSeries.exp _)) =
        PowerSeries.rescale (x₁ + x₁) (PowerSeries.exp _) -
          PowerSeries.rescale (x₂ + x₂) (PowerSeries.exp _) := by
      linear_combination h11 - h22 + h12 - h21
    rw [hdiff, rescale_exp_eq_egf, rescale_exp_eq_egf]
    refine PowerSeries.ext fun k ↦ ?_
    rw [PowerSeries.coeff_smul, map_sub, PowerSeries.coeff_egf, PowerSeries.coeff_egf,
      PowerSeries.coeff_egf, smul_eq_mul, ← two_mul x₁, ← two_mul x₂]
    have hsub := sub_mul_symmS_natCast_sub_one x₁ x₂ k
    calc
      algebraMap ℚ _ (1 / (k.factorial : ℚ)) * (2 * x₁) ^ k -
          algebraMap ℚ _ (1 / (k.factorial : ℚ)) * (2 * x₂) ^ k
          = algebraMap ℚ _ (1 / (k.factorial : ℚ)) * (2 ^ k * (x₁ ^ k - x₂ ^ k)) := by ring
      _ = (x₁ - x₂) * (algebraMap ℚ _ (1 / (k.factorial : ℚ)) *
            (2 ^ k * symmS x₁ x₂ ((k : ℤ) - 1))) := by
          rw [← hsub]
          ring
  have hneC : PowerSeries.C (x₁ - x₂) ≠ 0 := fun h ↦
    sub_ne_zero.mpr mvPoly_X_zero_ne_one
      (PowerSeries.constantCoeff_C (x₁ - x₂) ▸ congrArg PowerSeries.constantCoeff h)
  have hmul : egfSymmS x₁ x₂ * egfSymmPhi x₁ x₂ =
      PowerSeries.egf (fun k ↦ 2 ^ k * symmS x₁ x₂ ((k : ℤ) - 1)) :=
    mul_left_cancel₀ hneC hmul_C
  have hc := sum_choose_eq_of_egf_mul_eq (by simpa [egfSymmS_def, egfSymmPhi_def] using hmul) n
  have hsum : ∑ k ∈ range (n + 1),
      (n.choose k : MvPolynomial (Fin 2) ℚ) *
        symmS x₁ x₂ ((n : ℤ) - k - 1) * symmPhi x₁ x₂ k =
      ∑ k ∈ range (n + 1),
        (n.choose k : MvPolynomial (Fin 2) ℚ) *
          symmS x₁ x₂ ((k : ℤ) - 1) * symmPhi x₁ x₂ (n - k) := by
    rw [← sum_range_reflect (fun k ↦
      (n.choose k : MvPolynomial (Fin 2) ℚ) * symmS x₁ x₂ ((k : ℤ) - 1) * symmPhi x₁ x₂ (n - k))]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [show n + 1 - 1 - k = n - k by omega, ← Nat.choose_symm hkn, Nat.sub_sub_self hkn,
      Nat.cast_sub hkn]
  exact hsum.trans hc

/-- Mixed binomial convolution of `symmS` and `symmPhi` over any commutative $\mathbb{Q}$-algebra:
$\sum_{k=0}^n \binom{n}{k} S_{n-k-1}(x_1 + x_2) \phi_k(x_1 + x_2) =
2^n S_{n-1}(x_1 + x_2)$. -/
theorem theorem1_part3 {R : Type*} [CommRing R] [Algebra ℚ R] (x₁ x₂ : R) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : R) * symmS x₁ x₂ ((n : ℤ) - k - 1) * symmPhi x₁ x₂ k =
      2 ^ n * symmS x₁ x₂ ((n : ℤ) - 1) := by
  let f : MvPolynomial (Fin 2) ℚ →+* R := (MvPolynomial.aeval ![x₁, x₂]).toRingHom
  have h := congrArg f (theorem1_part3_generic n)
  have hx0 : f (MvPolynomial.X 0) = x₁ := by simp [f]
  have hx1 : f (MvPolynomial.X 1) = x₂ := by simp [f]
  simpa only [map_sum, map_mul, map_pow, map_natCast, map_ofNat, map_symmS, map_symmPhi,
    hx0, hx1] using h

/-- Ordinary (non-binomial) self-convolution of `symmPhi` over any commutative ring:
$\sum_{k=0}^n \phi_k(x_1 + x_2) \phi_{n-k}(x_1 + x_2) =
(n + 1)\phi_n(x_1 + x_2) + 2 S_n(x_1 + x_2)$. -/
theorem theorem2_part1 {R : Type*} [CommRing R] (x₁ x₂ : R) (n : ℕ) :
    ∑ k ∈ range (n + 1), symmPhi x₁ x₂ k * symmPhi x₁ x₂ (n - k) =
      (n + 1 : R) * symmPhi x₁ x₂ n + 2 * symmS x₁ x₂ (n : ℤ) := by
  have hexp : ∀ k ∈ range (n + 1),
      symmPhi x₁ x₂ k * symmPhi x₁ x₂ (n - k) =
        symmPhi x₁ x₂ n + (x₁ ^ k * x₂ ^ (n - k) + x₂ ^ k * x₁ ^ (n - k)) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [symmPhi_def, symmPhi_def, symmPhi_def]
    calc
      (x₁ ^ k + x₂ ^ k) * (x₁ ^ (n - k) + x₂ ^ (n - k))
          = x₁ ^ k * x₁ ^ (n - k) + x₂ ^ k * x₂ ^ (n - k) +
              (x₁ ^ k * x₂ ^ (n - k) + x₂ ^ k * x₁ ^ (n - k)) := by ring
      _ = x₁ ^ n + x₂ ^ n + (x₁ ^ k * x₂ ^ (n - k) + x₂ ^ k * x₁ ^ (n - k)) := by
          rw [← pow_add, ← pow_add, Nat.add_sub_cancel' hkn]
  rw [sum_congr rfl hexp, sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, ← symmSA_def, ← symmSA_def, symmSA_comm x₂ x₁ n, symmS_natCast]
  ring

/-- Division-free ordinary self-convolution of `symmS` over any commutative ring:
$(x_1 - x_2)^2 \sum_{k=0}^n S_{k-1}(x_1 + x_2) S_{n-k-1}(x_1 + x_2) =
(n + 1)\phi_n(x_1 + x_2) - 2 S_n(x_1 + x_2)$. -/
theorem theorem2_part2_divFree {R : Type*} [CommRing R] (x₁ x₂ : R) (n : ℕ) :
    (x₁ - x₂) ^ 2 * ∑ k ∈ range (n + 1), symmS x₁ x₂ ((k : ℤ) - 1) * symmS x₁ x₂ ((n : ℤ) - k - 1) =
      (n + 1 : R) * symmPhi x₁ x₂ n - 2 * symmS x₁ x₂ (n : ℤ) := by
  rw [mul_sum]
  have hexp : ∀ k ∈ range (n + 1),
      (x₁ - x₂) ^ 2 * (symmS x₁ x₂ ((k : ℤ) - 1) * symmS x₁ x₂ ((n : ℤ) - k - 1)) =
        symmPhi x₁ x₂ n - (x₁ ^ k * x₂ ^ (n - k) + x₂ ^ k * x₁ ^ (n - k)) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have h1 := sub_mul_symmS_natCast_sub_one x₁ x₂ k
    have h2 := sub_mul_symmS_natCast_sub_one x₁ x₂ (n - k)
    rw [Nat.cast_sub hkn] at h2
    calc
      (x₁ - x₂) ^ 2 * (symmS x₁ x₂ ((k : ℤ) - 1) * symmS x₁ x₂ ((n : ℤ) - k - 1))
          = ((x₁ - x₂) * symmS x₁ x₂ ((k : ℤ) - 1)) *
              ((x₁ - x₂) * symmS x₁ x₂ ((n : ℤ) - k - 1)) := by ring
      _ = (x₁ ^ k - x₂ ^ k) * (x₁ ^ (n - k) - x₂ ^ (n - k)) := by rw [h1, h2]
      _ = (x₁ ^ k * x₁ ^ (n - k) + x₂ ^ k * x₂ ^ (n - k)) -
            (x₁ ^ k * x₂ ^ (n - k) + x₂ ^ k * x₁ ^ (n - k)) := by ring
      _ = symmPhi x₁ x₂ n - (x₁ ^ k * x₂ ^ (n - k) + x₂ ^ k * x₁ ^ (n - k)) := by
          rw [← pow_add, ← pow_add, Nat.add_sub_cancel' hkn, symmPhi_def]
  rw [sum_congr rfl hexp, sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, ← symmSA_def, ← symmSA_def, symmSA_comm x₂ x₁ n, symmS_natCast]
  ring

/-- Ordinary self-convolution of `symmS` for distinct $x_1 \neq x_2$ over any field $K$:
$\sum_{k=0}^n S_{k-1}(x_1 + x_2) S_{n-k-1}(x_1 + x_2) =
\frac{1}{(x_1 - x_2)^2}\left((n + 1)\phi_n(x_1 + x_2) - 2 S_n(x_1 + x_2)\right)$. -/
theorem theorem2_part2 {K : Type*} [Field K] {x₁ x₂ : K} (hne : x₁ ≠ x₂) (n : ℕ) :
    ∑ k ∈ range (n + 1), symmS x₁ x₂ ((k : ℤ) - 1) * symmS x₁ x₂ ((n : ℤ) - k - 1) =
      ((n + 1 : K) * symmPhi x₁ x₂ n - 2 * symmS x₁ x₂ (n : ℤ)) / (x₁ - x₂) ^ 2 := by
  rw [eq_div_iff (pow_ne_zero 2 (sub_ne_zero.mpr hne)), mul_comm, theorem2_part2_divFree]

private lemma theorem2_part3_generic (n : ℕ) :
    let x₁ : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 0
    let x₂ : MvPolynomial (Fin 2) ℤ := MvPolynomial.X 1
    ∑ k ∈ range (n + 1), symmPhi x₁ x₂ k * symmS x₁ x₂ ((n : ℤ) - k - 1) =
      (n + 1 : MvPolynomial (Fin 2) ℤ) * symmS x₁ x₂ ((n : ℤ) - 1) := by
  intro x₁ x₂
  apply mul_left_cancel₀ (sub_ne_zero.mpr mvPoly_int_X_zero_ne_one)
  rw [mul_sum, mul_left_comm, sub_mul_symmS_natCast_sub_one]
  have hexp : ∀ k ∈ range (n + 1),
      (x₁ - x₂) * (symmPhi x₁ x₂ k * symmS x₁ x₂ ((n : ℤ) - k - 1)) =
        (x₁ ^ n - x₂ ^ n) + (x₂ ^ k * x₁ ^ (n - k) - x₁ ^ k * x₂ ^ (n - k)) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have h2 := sub_mul_symmS_natCast_sub_one x₁ x₂ (n - k)
    rw [Nat.cast_sub hkn] at h2
    calc
      (x₁ - x₂) * (symmPhi x₁ x₂ k * symmS x₁ x₂ ((n : ℤ) - k - 1))
          = (x₁ ^ k + x₂ ^ k) * ((x₁ - x₂) * symmS x₁ x₂ ((n : ℤ) - k - 1)) := by
            rw [symmPhi_def]; ring
      _ = (x₁ ^ k + x₂ ^ k) * (x₁ ^ (n - k) - x₂ ^ (n - k)) := by rw [h2]
      _ = (x₁ ^ k * x₁ ^ (n - k) - x₂ ^ k * x₂ ^ (n - k)) +
            (x₂ ^ k * x₁ ^ (n - k) - x₁ ^ k * x₂ ^ (n - k)) := by ring
      _ = (x₁ ^ n - x₂ ^ n) + (x₂ ^ k * x₁ ^ (n - k) - x₁ ^ k * x₂ ^ (n - k)) := by
          rw [← pow_add, ← pow_add, Nat.add_sub_cancel' hkn]
  have hs21 : ∑ k ∈ range (n + 1), x₂ ^ k * x₁ ^ (n - k) = symmSA x₂ x₁ n :=
    (symmSA_def x₂ x₁ n).symm
  have hs12 : ∑ k ∈ range (n + 1), x₁ ^ k * x₂ ^ (n - k) = symmSA x₁ x₂ n :=
    (symmSA_def x₁ x₂ n).symm
  rw [sum_congr rfl hexp, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, sum_sub_distrib, hs21, hs12, symmSA_comm x₂ x₁ n, sub_self,
    add_zero]

/-- Mixed ordinary convolution of `symmPhi` and `symmS` over any commutative ring:
$\sum_{k=0}^n \phi_k(x_1 + x_2) S_{n-k-1}(x_1 + x_2) =
(n + 1) S_{n-1}(x_1 + x_2)$. -/
theorem theorem2_part3 {R : Type*} [CommRing R] (x₁ x₂ : R) (n : ℕ) :
    ∑ k ∈ range (n + 1), symmPhi x₁ x₂ k * symmS x₁ x₂ ((n : ℤ) - k - 1) =
      (n + 1 : R) * symmS x₁ x₂ ((n : ℤ) - 1) := by
  let f : MvPolynomial (Fin 2) ℤ →+* R := (MvPolynomial.aeval ![x₁, x₂]).toRingHom
  have h := congrArg f (theorem2_part3_generic n)
  have hx0 : f (MvPolynomial.X 0) = x₁ := by simp [f]
  have hx1 : f (MvPolynomial.X 1) = x₂ := by simp [f]
  simpa only [map_sum, map_mul, map_add, map_natCast, map_one, map_symmS, map_symmPhi,
    hx0, hx1] using h

end Theorems

/-! ### Section 2.2, Case 1: Bivariate Fibonacci and Lucas Convolutions -/

section Case1FibonacciLucas

private lemma fibLucas_delta_to_general {P Q : Polynomial (Polynomial ℚ)}
    (hδ : ∀ {R : Type} [CommRing R] [IsDomain R] [CharZero R] [Algebra ℚ R] (y t δ : R),
      δ ^ 2 = y ^ 2 + 4 * t → bivPolyEval y t P = bivPolyEval y t Q)
    {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) :
    bivPolyEval y t P = bivPolyEval y t Q :=
  bivPolyEval_eq_of_fibLucasCompPoly
    (hδ (Polynomial.C Polynomial.X) fibLucasCompPoly Polynomial.X X_sq_eq_fibLucasCompPoly) y t

private lemma fibLucas_roots_props {S : Type*} [CommRing S] [Algebra ℚ S] {y t δ : S}
    (hδ : δ ^ 2 = y ^ 2 + 4 * t) :
    let x₁ := algebraMap ℚ S (1 / 2 : ℚ) * (y + δ)
    let x₂ := algebraMap ℚ S (1 / 2 : ℚ) * (y - δ)
    (x₁ + x₂ = y) ∧ ((x₁ - x₂) ^ 2 = y ^ 2 + 4 * t) ∧
      (∀ m : ℕ, symmS x₁ x₂ ((m : ℤ) - 1) = bivFibonacci y t m) ∧
      (∀ m : ℕ, symmPhi x₁ x₂ m = bivLucas y t m) := by
  intro x₁ x₂
  have hhalf : algebraMap ℚ S (1 / 2 : ℚ) * (2 : S) = 1 := by
    rw [← map_ofNat (algebraMap ℚ S) 2, ← map_mul]; norm_num
  have hsum : x₁ + x₂ = y := by
    calc
      x₁ + x₂ = (algebraMap ℚ S (1 / 2 : ℚ) * 2) * y := by dsimp [x₁, x₂]; ring
      _ = y := by rw [hhalf, one_mul]
  have hdiff_sq : (x₁ - x₂) ^ 2 = y ^ 2 + 4 * t := by
    calc
      (x₁ - x₂) ^ 2 = (algebraMap ℚ S (1 / 2 : ℚ) * 2) ^ 2 * δ ^ 2 := by dsimp [x₁, x₂]; ring
      _ = y ^ 2 + 4 * t := by rw [hhalf, one_pow, one_mul, hδ]
  exact ⟨hsum, hdiff_sq, fun m ↦ (symmS_symmPhi_eq_bivFibonacci_bivLucas hδ m).1,
    fun m ↦ (symmS_symmPhi_eq_bivFibonacci_bivLucas hδ m).2⟩

/-- Universal transfer of bivariate polynomial identities via $\delta^2 = y^2 + 4t$ and the root
pair $x_1 = \frac{y + \delta}{2}$, $x_2 = \frac{y - \delta}{2}$. -/
theorem bivPolyEval_eq_of_fibLucas_roots {P Q : Polynomial (Polynomial ℚ)}
    (hδ : ∀ {S : Type} [CommRing S] [IsDomain S] [CharZero S] [Algebra ℚ S] (y t δ : S),
      let x₁ := algebraMap ℚ S (1 / 2 : ℚ) * (y + δ)
      let x₂ := algebraMap ℚ S (1 / 2 : ℚ) * (y - δ)
      δ ^ 2 = y ^ 2 + 4 * t →
        x₁ + x₂ = y →
        (x₁ - x₂) ^ 2 = y ^ 2 + 4 * t →
        (∀ m : ℕ, symmS x₁ x₂ ((m : ℤ) - 1) = bivFibonacci y t m) →
        (∀ m : ℕ, symmPhi x₁ x₂ m = bivLucas y t m) →
        bivPolyEval y t P = bivPolyEval y t Q)
    {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) :
    bivPolyEval y t P = bivPolyEval y t Q := by
  refine fibLucas_delta_to_general (fun {S} _ _ _ _ y' t' δ h ↦ ?_) y t
  obtain ⟨hsum, hdiff, hF, hL⟩ := fibLucas_roots_props h
  exact hδ y' t' δ h hsum hdiff hF hL

/-- Division-free binomial self-convolution of bivariate Fibonacci sequences over any commutative
$\mathbb{Q}$-algebra:
$(y^2 + 4t) \sum_{k=0}^n \binom{n}{k} F_{n-k}(y, t) F_k(y, t) = 2^n L_n(y, t) - 2 y^n$. -/
theorem corollary1_part1_divFree {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) (n : ℕ) :
    (y ^ 2 + 4 * t) *
        ∑ k ∈ range (n + 1), (n.choose k : R) * bivFibonacci y t (n - k) * bivFibonacci y t k =
      2 ^ n * bivLucas y t n - 2 * y ^ n := by
  let Y : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
  let T : Polynomial (Polynomial ℚ) := Polynomial.X
  let P : Polynomial (Polynomial ℚ) :=
    (Y ^ 2 + 4 * T) *
      ∑ k ∈ range (n + 1),
        Polynomial.C (Polynomial.C (n.choose k : ℚ)) * bivFibonacci Y T (n - k) * bivFibonacci Y T k
  let Q : Polynomial (Polynomial ℚ) :=
    Polynomial.C (Polynomial.C (2 ^ n : ℚ)) * bivLucas Y T n - 2 * Y ^ n
  suffices hgen : bivPolyEval y t P = bivPolyEval y t Q by
    simpa only [P, Q, map_sub, map_mul, map_add, map_pow, map_sum, map_ofNat, map_natCast,
      bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivFibonacci, bivPolyEval_bivLucas,
      Y, T] using hgen
  refine bivPolyEval_eq_of_fibLucas_roots (fun y' t' δ _ hsum hdiff hF hL ↦ ?_) y t
  have hthm := theorem1_part1_divFree
    (algebraMap ℚ _ (1 / 2 : ℚ) * (y' + δ)) (algebraMap ℚ _ (1 / 2 : ℚ) * (y' - δ)) n
  rw [hsum, hdiff, hL n] at hthm
  simp only [P, Q, map_sub, map_mul, map_add, map_pow, map_sum, map_ofNat, map_natCast,
    bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivFibonacci, bivPolyEval_bivLucas, Y, T]
  rw [← hthm]
  congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  rw [← hF (n - k), ← hF k, Nat.cast_sub (mem_range_succ_iff.mp hk)]

/-- Binomial self-convolution of bivariate Fibonacci sequences for $y^2 + 4t \neq 0$ over a
characteristic-zero field $K$:
$\sum_{k=0}^n \binom{n}{k} F_{n-k}(y, t) F_k(y, t) =
\frac{1}{y^2 + 4t}\left(2^n L_n(y, t) - 2 y^n\right)$. -/
theorem corollary1_part1 {K : Type*} [Field K] [CharZero K] {y t : K}
    (hd : y ^ 2 + 4 * t ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : K) * bivFibonacci y t (n - k) * bivFibonacci y t k =
      (2 ^ n * bivLucas y t n - 2 * y ^ n) / (y ^ 2 + 4 * t) := by
  rw [eq_div_iff hd, mul_comm, corollary1_part1_divFree]

/-- Binomial self-convolution of bivariate Lucas sequences over any commutative
$\mathbb{Q}$-algebra: $\sum_{k=0}^n \binom{n}{k} L_{n-k}(y, t) L_k(y, t) =
2^n L_n(y, t) + 2 y^n$. -/
theorem corollary1_part2 {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : R) * bivLucas y t (n - k) * bivLucas y t k =
      2 ^ n * bivLucas y t n + 2 * y ^ n := by
  let Y : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
  let T : Polynomial (Polynomial ℚ) := Polynomial.X
  let P : Polynomial (Polynomial ℚ) :=
    ∑ k ∈ range (n + 1),
      Polynomial.C (Polynomial.C (n.choose k : ℚ)) * bivLucas Y T (n - k) * bivLucas Y T k
  let Q : Polynomial (Polynomial ℚ) :=
    Polynomial.C (Polynomial.C (2 ^ n : ℚ)) * bivLucas Y T n + 2 * Y ^ n
  suffices hgen : bivPolyEval y t P = bivPolyEval y t Q by
    simpa only [P, Q, map_add, map_mul, map_pow, map_sum, map_ofNat, map_natCast,
      bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivLucas, Y, T] using hgen
  refine bivPolyEval_eq_of_fibLucas_roots (fun y' t' δ _ hsum _ _ hL ↦ ?_) y t
  have hthm := theorem1_part2
    (algebraMap ℚ _ (1 / 2 : ℚ) * (y' + δ)) (algebraMap ℚ _ (1 / 2 : ℚ) * (y' - δ)) n
  rw [hsum] at hthm
  simp only [P, Q, map_add, map_mul, map_pow, map_sum, map_ofNat, map_natCast,
    bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivLucas, Y, T]
  simp_rw [← hL]
  exact hthm

/-- Mixed binomial convolution of bivariate Fibonacci and Lucas sequences over any commutative
$\mathbb{Q}$-algebra: $\sum_{k=0}^n \binom{n}{k} F_{n-k}(y, t) L_k(y, t) = 2^n F_n(y, t)$. -/
theorem corollary1_part3 {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : R) * bivFibonacci y t (n - k) * bivLucas y t k =
      2 ^ n * bivFibonacci y t n := by
  let Y : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
  let T : Polynomial (Polynomial ℚ) := Polynomial.X
  let P : Polynomial (Polynomial ℚ) :=
    ∑ k ∈ range (n + 1),
      Polynomial.C (Polynomial.C (n.choose k : ℚ)) * bivFibonacci Y T (n - k) * bivLucas Y T k
  let Q : Polynomial (Polynomial ℚ) :=
    Polynomial.C (Polynomial.C (2 ^ n : ℚ)) * bivFibonacci Y T n
  suffices hgen : bivPolyEval y t P = bivPolyEval y t Q by
    simpa only [P, Q, map_mul, map_pow, map_sum, map_ofNat, map_natCast,
      bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivFibonacci, bivPolyEval_bivLucas,
      Y, T] using hgen
  refine bivPolyEval_eq_of_fibLucas_roots (fun y' t' δ _ _ _ hF hL ↦ ?_) y t
  have hthm := theorem1_part3
    (algebraMap ℚ _ (1 / 2 : ℚ) * (y' + δ)) (algebraMap ℚ _ (1 / 2 : ℚ) * (y' - δ)) n
  rw [hF n] at hthm
  simp only [P, Q, map_mul, map_pow, map_sum, map_ofNat, map_natCast,
    bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivFibonacci, bivPolyEval_bivLucas, Y, T]
  rw [← hthm]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [← hF (n - k), ← hL k, Nat.cast_sub (mem_range_succ_iff.mp hk)]

/-- Division-free ordinary self-convolution of bivariate Fibonacci sequences over any commutative
$\mathbb{Q}$-algebra:
$(y^2 + 4t) \sum_{k=0}^n F_{n-k}(y, t) F_k(y, t) = (n + 1) L_n(y, t) - 2 F_{n+1}(y, t)$. -/
theorem corollary2_part1_divFree {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) (n : ℕ) :
    (y ^ 2 + 4 * t) * ∑ k ∈ range (n + 1), bivFibonacci y t (n - k) * bivFibonacci y t k =
      (n + 1 : R) * bivLucas y t n - 2 * bivFibonacci y t (n + 1) := by
  let Y : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
  let T : Polynomial (Polynomial ℚ) := Polynomial.X
  let P : Polynomial (Polynomial ℚ) :=
    (Y ^ 2 + 4 * T) * ∑ k ∈ range (n + 1), bivFibonacci Y T (n - k) * bivFibonacci Y T k
  let Q : Polynomial (Polynomial ℚ) :=
    (Polynomial.C (Polynomial.C (n : ℚ)) + 1) * bivLucas Y T n - 2 * bivFibonacci Y T (n + 1)
  suffices hgen : bivPolyEval y t P = bivPolyEval y t Q by
    simpa only [P, Q, map_sub, map_mul, map_add, map_pow, map_sum, map_one, map_ofNat, map_natCast,
      bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivFibonacci, bivPolyEval_bivLucas,
      Y, T] using hgen
  refine bivPolyEval_eq_of_fibLucas_roots (fun y' t' δ _ _ hdiff hF hL ↦ ?_) y t
  have hthm := theorem2_part2_divFree
    (algebraMap ℚ _ (1 / 2 : ℚ) * (y' + δ)) (algebraMap ℚ _ (1 / 2 : ℚ) * (y' - δ)) n
  have hFn1 : symmS (algebraMap ℚ _ (1 / 2 : ℚ) * (y' + δ))
      (algebraMap ℚ _ (1 / 2 : ℚ) * (y' - δ)) (n : ℤ) = bivFibonacci y' t' (n + 1) := by
    simpa [Nat.cast_add_one] using hF (n + 1)
  rw [hdiff, hL n, hFn1] at hthm
  simp only [P, Q, map_sub, map_mul, map_add, map_pow, map_sum, map_one, map_ofNat, map_natCast,
    bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivFibonacci, bivPolyEval_bivLucas, Y, T]
  rw [← hthm]
  congr 1
  refine sum_congr rfl fun k hk ↦ ?_
  rw [← hF (n - k), ← hF k, Nat.cast_sub (mem_range_succ_iff.mp hk), mul_comm]

/-- Ordinary self-convolution of bivariate Fibonacci sequences for $y^2 + 4t \neq 0$ over a
characteristic-zero field $K$:
$\sum_{k=0}^n F_{n-k}(y, t) F_k(y, t) =
\frac{1}{y^2 + 4t}\left((n + 1) L_n(y, t) - 2 F_{n+1}(y, t)\right)$. -/
theorem corollary2_part1 {K : Type*} [Field K] [CharZero K] {y t : K}
    (hd : y ^ 2 + 4 * t ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1), bivFibonacci y t (n - k) * bivFibonacci y t k =
      ((n + 1 : K) * bivLucas y t n - 2 * bivFibonacci y t (n + 1)) / (y ^ 2 + 4 * t) := by
  rw [eq_div_iff hd, mul_comm, corollary2_part1_divFree]

/-- Ordinary self-convolution of bivariate Lucas sequences over any commutative
$\mathbb{Q}$-algebra:
$\sum_{k=0}^n L_{n-k}(y, t) L_k(y, t) = (n + 1) L_n(y, t) + 2 F_{n+1}(y, t)$. -/
theorem corollary2_part2 {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) (n : ℕ) :
    ∑ k ∈ range (n + 1), bivLucas y t (n - k) * bivLucas y t k =
      (n + 1 : R) * bivLucas y t n + 2 * bivFibonacci y t (n + 1) := by
  let Y : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
  let T : Polynomial (Polynomial ℚ) := Polynomial.X
  let P : Polynomial (Polynomial ℚ) :=
    ∑ k ∈ range (n + 1), bivLucas Y T (n - k) * bivLucas Y T k
  let Q : Polynomial (Polynomial ℚ) :=
    (Polynomial.C (Polynomial.C (n : ℚ)) + 1) * bivLucas Y T n + 2 * bivFibonacci Y T (n + 1)
  suffices hgen : bivPolyEval y t P = bivPolyEval y t Q by
    simpa only [P, Q, map_add, map_mul, map_sum, map_one, map_ofNat, map_natCast,
      bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivFibonacci, bivPolyEval_bivLucas,
      Y, T] using hgen
  refine bivPolyEval_eq_of_fibLucas_roots (fun y' t' δ _ _ _ hF hL ↦ ?_) y t
  have hthm := theorem2_part1
    (algebraMap ℚ _ (1 / 2 : ℚ) * (y' + δ)) (algebraMap ℚ _ (1 / 2 : ℚ) * (y' - δ)) n
  have hFn1 : symmS (algebraMap ℚ _ (1 / 2 : ℚ) * (y' + δ))
      (algebraMap ℚ _ (1 / 2 : ℚ) * (y' - δ)) (n : ℤ) = bivFibonacci y' t' (n + 1) := by
    simpa [Nat.cast_add_one] using hF (n + 1)
  rw [hL n, hFn1] at hthm
  simp only [P, Q, map_add, map_mul, map_sum, map_one, map_ofNat, map_natCast,
    bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivFibonacci, bivPolyEval_bivLucas, Y, T]
  rw [← hthm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← hL (n - k), ← hL k, mul_comm]

/-- Mixed ordinary convolution of bivariate Fibonacci and Lucas sequences over any commutative
$\mathbb{Q}$-algebra: $\sum_{k=0}^n F_{n-k}(y, t) L_k(y, t) = (n + 1) F_n(y, t)$. -/
theorem corollary2_part3 {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) (n : ℕ) :
    ∑ k ∈ range (n + 1), bivFibonacci y t (n - k) * bivLucas y t k =
      (n + 1 : R) * bivFibonacci y t n := by
  let Y : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
  let T : Polynomial (Polynomial ℚ) := Polynomial.X
  let P : Polynomial (Polynomial ℚ) :=
    ∑ k ∈ range (n + 1), bivFibonacci Y T (n - k) * bivLucas Y T k
  let Q : Polynomial (Polynomial ℚ) :=
    (Polynomial.C (Polynomial.C (n : ℚ)) + 1) * bivFibonacci Y T n
  suffices hgen : bivPolyEval y t P = bivPolyEval y t Q by
    simpa only [P, Q, map_mul, map_add, map_sum, map_one, map_ofNat, map_natCast,
      bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivFibonacci, bivPolyEval_bivLucas,
      Y, T] using hgen
  refine bivPolyEval_eq_of_fibLucas_roots (fun y' t' δ _ _ _ hF hL ↦ ?_) y t
  have hthm := theorem2_part3
    (algebraMap ℚ _ (1 / 2 : ℚ) * (y' + δ)) (algebraMap ℚ _ (1 / 2 : ℚ) * (y' - δ)) n
  rw [hF n] at hthm
  simp only [P, Q, map_mul, map_add, map_sum, map_one, map_natCast,
    bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivFibonacci, bivPolyEval_bivLucas, Y, T]
  rw [← hthm]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [← hF (n - k), ← hL k, Nat.cast_sub (mem_range_succ_iff.mp hk), mul_comm]

/-- Univariate specialization ($t = 1$) of all six binomial and ordinary convolution identities to
Fibonacci polynomials `Polynomial.fibonacciPoly` and Lucas polynomials `Polynomial.lucasPoly` over
any commutative $\mathbb{Q}$-algebra. -/
theorem fibLucasPoly_binomial_and_ordinary_convolutions {R : Type*} [CommRing R] [Algebra ℚ R]
    (y : R) (n : ℕ) :
    ((y ^ 2 + 4) * ∑ k ∈ range (n + 1), (n.choose k : R) *
        Polynomial.eval y (Polynomial.fibonacciPoly R (n - k)) *
        Polynomial.eval y (Polynomial.fibonacciPoly R k) =
      2 ^ n * Polynomial.eval y (Polynomial.lucasPoly R n) - 2 * y ^ n) ∧
    (∑ k ∈ range (n + 1), (n.choose k : R) *
        Polynomial.eval y (Polynomial.lucasPoly R (n - k)) *
        Polynomial.eval y (Polynomial.lucasPoly R k) =
      2 ^ n * Polynomial.eval y (Polynomial.lucasPoly R n) + 2 * y ^ n) ∧
    (∑ k ∈ range (n + 1), (n.choose k : R) *
        Polynomial.eval y (Polynomial.fibonacciPoly R (n - k)) *
        Polynomial.eval y (Polynomial.lucasPoly R k) =
      2 ^ n * Polynomial.eval y (Polynomial.fibonacciPoly R n)) ∧
    ((y ^ 2 + 4) * ∑ k ∈ range (n + 1),
        Polynomial.eval y (Polynomial.fibonacciPoly R (n - k)) *
        Polynomial.eval y (Polynomial.fibonacciPoly R k) =
      (n + 1 : R) * Polynomial.eval y (Polynomial.lucasPoly R n) -
        2 * Polynomial.eval y (Polynomial.fibonacciPoly R (n + 1))) ∧
    (∑ k ∈ range (n + 1),
        Polynomial.eval y (Polynomial.lucasPoly R (n - k)) *
        Polynomial.eval y (Polynomial.lucasPoly R k) =
      (n + 1 : R) * Polynomial.eval y (Polynomial.lucasPoly R n) +
        2 * Polynomial.eval y (Polynomial.fibonacciPoly R (n + 1))) ∧
    (∑ k ∈ range (n + 1),
        Polynomial.eval y (Polynomial.fibonacciPoly R (n - k)) *
        Polynomial.eval y (Polynomial.lucasPoly R k) =
      (n + 1 : R) * Polynomial.eval y (Polynomial.fibonacciPoly R n)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using corollary1_part1_divFree y 1 n
  · simpa using corollary1_part2 y 1 n
  · simpa using corollary1_part3 y 1 n
  · simpa using corollary2_part1_divFree y 1 n
  · simpa using corollary2_part2 y 1 n
  · simpa using corollary2_part3 y 1 n

/-- Integer specialization ($y = t = 1$) of all six binomial and ordinary convolution identities to
classical Fibonacci numbers `Nat.fib` and Lucas numbers `Nat.lucas`. -/
theorem fibLucasNumber_binomial_and_ordinary_convolutions (n : ℕ) :
    (5 * ∑ k ∈ range (n + 1), (n.choose k : ℚ) * (Nat.fib (n - k) : ℚ) * (Nat.fib k : ℚ) =
      2 ^ n * (Nat.lucas n : ℚ) - 2) ∧
    (∑ k ∈ range (n + 1), (n.choose k : ℚ) * (Nat.lucas (n - k) : ℚ) * (Nat.lucas k : ℚ) =
      2 ^ n * (Nat.lucas n : ℚ) + 2) ∧
    (∑ k ∈ range (n + 1), (n.choose k : ℚ) * (Nat.fib (n - k) : ℚ) * (Nat.lucas k : ℚ) =
      2 ^ n * (Nat.fib n : ℚ)) ∧
    (5 * ∑ k ∈ range (n + 1), (Nat.fib (n - k) : ℚ) * (Nat.fib k : ℚ) =
      ((n + 1 : ℕ) : ℚ) * (Nat.lucas n : ℚ) - 2 * (Nat.fib (n + 1) : ℚ)) ∧
    (∑ k ∈ range (n + 1), (Nat.lucas (n - k) : ℚ) * (Nat.lucas k : ℚ) =
      ((n + 1 : ℕ) : ℚ) * (Nat.lucas n : ℚ) + 2 * (Nat.fib (n + 1) : ℚ)) ∧
    (∑ k ∈ range (n + 1), (Nat.fib (n - k) : ℚ) * (Nat.lucas k : ℚ) =
      ((n + 1 : ℕ) : ℚ) * (Nat.fib n : ℚ)) := by
  have h1 := corollary1_part1_divFree (1 : ℚ) 1 n
  have h2 := corollary1_part2 (1 : ℚ) 1 n
  have h3 := corollary1_part3 (1 : ℚ) 1 n
  have h4 := corollary2_part1_divFree (1 : ℚ) 1 n
  have h5 := corollary2_part2 (1 : ℚ) 1 n
  have h6 := corollary2_part3 (1 : ℚ) 1 n
  norm_num [bivFibonacci_one_one, bivLucas_one_one] at h1 h2 h3 h4 h5 h6
  rw [← Nat.cast_add_one] at h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end Case1FibonacciLucas

/-! ### Section 2.2, Case 2: Bivariate Balancing & Lucas-Balancing Convolutions -/

section Case2Balancing

private lemma balLucas_delta_to_general {P Q : Polynomial (Polynomial ℚ)}
    (hδ : ∀ {R : Type} [CommRing R] [IsDomain R] [CharZero R] [Algebra ℚ R] (y t δ : R),
      δ ^ 2 = 9 * y ^ 2 - t → bivPolyEval y t P = bivPolyEval y t Q)
    {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) :
    bivPolyEval y t P = bivPolyEval y t Q :=
  bivPolyEval_eq_of_balLucasCompPoly
    (hδ (Polynomial.C Polynomial.X) balLucasCompPoly Polynomial.X X_sq_eq_balLucasCompPoly) y t

private lemma balLucas_roots_props {S : Type*} [CommRing S] {y t δ : S}
    (hδ : δ ^ 2 = 9 * y ^ 2 - t) :
    let x₁ := 3 * y + δ
    let x₂ := 3 * y - δ
    (x₁ + x₂ = 6 * y) ∧ ((x₁ - x₂) ^ 2 = 4 * (9 * y ^ 2 - t)) ∧
      (∀ m : ℕ, symmS x₁ x₂ ((m : ℤ) - 1) = bivBalancing y t m) ∧
      (∀ m : ℕ, symmPhi x₁ x₂ m = 2 * bivLucasBalancing y t m) := by
  intro x₁ x₂
  have hsum : x₁ + x₂ = 6 * y := by dsimp [x₁, x₂]; ring
  have hdiff_sq : (x₁ - x₂) ^ 2 = 4 * (9 * y ^ 2 - t) := by
    calc
      (x₁ - x₂) ^ 2 = 4 * δ ^ 2 := by dsimp [x₁, x₂]; ring
      _ = 4 * (9 * y ^ 2 - t) := by rw [hδ]
  exact ⟨hsum, hdiff_sq, fun m ↦ (symmS_symmPhi_eq_bivBalancing_bivLucasBalancing hδ m).1,
    fun m ↦ (symmS_symmPhi_eq_bivBalancing_bivLucasBalancing hδ m).2⟩

/-- Universal transfer of bivariate polynomial identities via $\delta^2 = 9y^2 - t$ and the root
pair $x_1 = 3y + \delta$, $x_2 = 3y - \delta$. -/
theorem bivPolyEval_eq_of_balLucas_roots {P Q : Polynomial (Polynomial ℚ)}
    (hδ : ∀ {S : Type} [CommRing S] [IsDomain S] [CharZero S] [Algebra ℚ S] (y t δ : S),
      let x₁ := 3 * y + δ
      let x₂ := 3 * y - δ
      δ ^ 2 = 9 * y ^ 2 - t →
        x₁ + x₂ = 6 * y →
        (x₁ - x₂) ^ 2 = 4 * (9 * y ^ 2 - t) →
        (∀ m : ℕ, symmS x₁ x₂ ((m : ℤ) - 1) = bivBalancing y t m) →
        (∀ m : ℕ, symmPhi x₁ x₂ m = 2 * bivLucasBalancing y t m) →
        bivPolyEval y t P = bivPolyEval y t Q)
    {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) :
    bivPolyEval y t P = bivPolyEval y t Q := by
  refine balLucas_delta_to_general (fun {S} _ _ _ _ y' t' δ h ↦ ?_) y t
  obtain ⟨hsum, hdiff, hB, hC⟩ := balLucas_roots_props h
  exact hδ y' t' δ h hsum hdiff hB hC

/-- Division-free binomial self-convolution of bivariate balancing sequences over any commutative
$\mathbb{Q}$-algebra:
$2(9y^2 - t) \sum_{k=0}^n \binom{n}{k} B^*_{n-k}(y, t) B^*_k(y, t) =
2^n C_n(y, t) - (6y)^n$. -/
theorem corollary3_part1_divFree {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) (n : ℕ) :
    2 * (9 * y ^ 2 - t) *
        ∑ k ∈ range (n + 1), (n.choose k : R) * bivBalancing y t (n - k) * bivBalancing y t k =
      2 ^ n * bivLucasBalancing y t n - (6 * y) ^ n := by
  let Y : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
  let T : Polynomial (Polynomial ℚ) := Polynomial.X
  let P : Polynomial (Polynomial ℚ) :=
    2 * (9 * Y ^ 2 - T) *
      ∑ k ∈ range (n + 1),
        Polynomial.C (Polynomial.C (n.choose k : ℚ)) *
          bivBalancing Y T (n - k) * bivBalancing Y T k
  let Q : Polynomial (Polynomial ℚ) :=
    Polynomial.C (Polynomial.C (2 ^ n : ℚ)) * bivLucasBalancing Y T n - (6 * Y) ^ n
  suffices hgen : bivPolyEval y t P = bivPolyEval y t Q by
    simpa only [P, Q, map_sub, map_mul, map_pow, map_sum, map_ofNat, map_natCast,
      bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivBalancing, bivPolyEval_bivLucasBalancing,
      Y, T] using hgen
  refine bivPolyEval_eq_of_balLucas_roots (fun y' t' δ _ hsum hdiff hB hC ↦ ?_) y t
  have hthm := theorem1_part1_divFree (3 * y' + δ) (3 * y' - δ) n
  rw [hdiff, hsum, hC n] at hthm
  simp only [P, Q, map_sub, map_mul, map_pow, map_sum, map_ofNat, map_natCast,
    bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivBalancing, bivPolyEval_bivLucasBalancing, Y, T]
  have hsum_eq : ∑ k ∈ range (n + 1),
      (n.choose k : _) * bivBalancing y' t' (n - k) * bivBalancing y' t' k =
      ∑ k ∈ range (n + 1),
        (n.choose k : _) * symmS (3 * y' + δ) (3 * y' - δ) ((n : ℤ) - k - 1) *
          symmS (3 * y' + δ) (3 * y' - δ) ((k : ℤ) - 1) := by
    refine sum_congr rfl fun k hk ↦ ?_
    rw [← hB (n - k), ← hB k, Nat.cast_sub (mem_range_succ_iff.mp hk)]
  rw [hsum_eq]
  exact mul_left_cancel₀ two_ne_zero (by linear_combination hthm)

/-- Binomial self-convolution of bivariate balancing sequences for $9y^2 - t \neq 0$ over a
characteristic-zero field $K$:
$\sum_{k=0}^n \binom{n}{k} B^*_{n-k}(y, t) B^*_k(y, t) =
\frac{1}{2(9y^2 - t)}\left(2^n C_n(y, t) - (6y)^n\right)$. -/
theorem corollary3_part1 {K : Type*} [Field K] [CharZero K] {y t : K}
    (hd : 9 * y ^ 2 - t ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : K) * bivBalancing y t (n - k) * bivBalancing y t k =
      (2 ^ n * bivLucasBalancing y t n - (6 * y) ^ n) / (2 * (9 * y ^ 2 - t)) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero hd), mul_comm, corollary3_part1_divFree]

/-- Binomial self-convolution of bivariate Lucas-balancing sequences over any commutative
$\mathbb{Q}$-algebra:
$\sum_{k=0}^n \binom{n}{k} 2 C_{n-k}(y, t) C_k(y, t) = 2^n C_n(y, t) + (6y)^n$. -/
theorem corollary3_part2 {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : R) * (2 * bivLucasBalancing y t (n - k)) * bivLucasBalancing y t k =
      2 ^ n * bivLucasBalancing y t n + (6 * y) ^ n := by
  let Y : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
  let T : Polynomial (Polynomial ℚ) := Polynomial.X
  let P : Polynomial (Polynomial ℚ) :=
    ∑ k ∈ range (n + 1),
      Polynomial.C (Polynomial.C (n.choose k : ℚ)) *
        (2 * bivLucasBalancing Y T (n - k)) * bivLucasBalancing Y T k
  let Q : Polynomial (Polynomial ℚ) :=
    Polynomial.C (Polynomial.C (2 ^ n : ℚ)) * bivLucasBalancing Y T n + (6 * Y) ^ n
  suffices hgen : bivPolyEval y t P = bivPolyEval y t Q by
    simpa only [P, Q, map_add, map_mul, map_pow, map_sum, map_ofNat, map_natCast,
      bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivLucasBalancing, Y, T] using hgen
  refine bivPolyEval_eq_of_balLucas_roots (fun y' t' δ _ hsum _ _ hC ↦ ?_) y t
  have hthm := theorem1_part2 (3 * y' + δ) (3 * y' - δ) n
  rw [hsum, hC n] at hthm
  simp only [P, Q, map_add, map_mul, map_pow, map_sum, map_ofNat, map_natCast,
    bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivLucasBalancing, Y, T]
  apply mul_left_cancel₀ two_ne_zero
  rw [mul_sum]
  have hterm : ∑ k ∈ range (n + 1),
      2 * ((n.choose k : _) * (2 * bivLucasBalancing y' t' (n - k)) * bivLucasBalancing y' t' k) =
      ∑ k ∈ range (n + 1),
        (n.choose k : _) * symmPhi (3 * y' + δ) (3 * y' - δ) (n - k) *
          symmPhi (3 * y' + δ) (3 * y' - δ) k := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hC (n - k), hC k]; ring
  rw [hterm]
  linear_combination hthm

/-- Cleared-denominator mixed binomial convolution of bivariate balancing and Lucas-balancing
sequences over any commutative $\mathbb{Q}$-algebra:
$2 \sum_{k=0}^n \binom{n}{k} B^*_{n-k}(y, t) C_k(y, t) = 2^n B^*_n(y, t)$. -/
theorem corollary3_part3_two_mul {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) (n : ℕ) :
    2 * ∑ k ∈ range (n + 1), (n.choose k : R) * bivBalancing y t (n - k) * bivLucasBalancing y t k =
      2 ^ n * bivBalancing y t n := by
  let Y : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
  let T : Polynomial (Polynomial ℚ) := Polynomial.X
  let P : Polynomial (Polynomial ℚ) :=
    2 * ∑ k ∈ range (n + 1),
      Polynomial.C (Polynomial.C (n.choose k : ℚ)) * bivBalancing Y T (n - k) *
        bivLucasBalancing Y T k
  let Q : Polynomial (Polynomial ℚ) :=
    Polynomial.C (Polynomial.C (2 ^ n : ℚ)) * bivBalancing Y T n
  suffices hgen : bivPolyEval y t P = bivPolyEval y t Q by
    simpa only [P, Q, map_mul, map_pow, map_sum, map_ofNat, map_natCast,
      bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivBalancing, bivPolyEval_bivLucasBalancing,
      Y, T] using hgen
  refine bivPolyEval_eq_of_balLucas_roots (fun y' t' δ _ _ _ hB hC ↦ ?_) y t
  have hthm := theorem1_part3 (3 * y' + δ) (3 * y' - δ) n
  rw [hB n] at hthm
  simp only [P, Q, map_mul, map_pow, map_sum, map_ofNat, map_natCast,
    bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivBalancing, bivPolyEval_bivLucasBalancing, Y, T]
  rw [mul_sum, ← hthm]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [← hB (n - k), hC k, Nat.cast_sub (mem_range_succ_iff.mp hk)]
  ring

/-- Mixed binomial convolution of bivariate balancing and Lucas-balancing sequences over any
characteristic-zero field $K$:
$\sum_{k=0}^n \binom{n}{k} B^*_{n-k}(y, t) C_k(y, t) = 2^{n-1} B^*_n(y, t)$. -/
theorem corollary3_part3 {K : Type*} [Field K] [CharZero K] (y t : K) (n : ℕ) :
    ∑ k ∈ range (n + 1), (n.choose k : K) * bivBalancing y t (n - k) * bivLucasBalancing y t k =
      (2 : K) ^ ((n : ℤ) - 1) * bivBalancing y t n := by
  have h := corollary3_part3_two_mul y t n
  rcases n with _ | m
  · simp
  · rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, zpow_natCast]
    apply mul_left_cancel₀ (two_ne_zero (α := K))
    rw [h, ← mul_assoc, mul_comm (2 : K) (2 ^ m), ← pow_succ]

/-- Division-free ordinary self-convolution of bivariate balancing sequences over any commutative
$\mathbb{Q}$-algebra:
$2(9y^2 - t) \sum_{k=0}^n B^*_{n-k}(y, t) B^*_k(y, t) =
(n + 1) C_n(y, t) - B^*_{n+1}(y, t)$. -/
theorem corollary4_part1_divFree {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) (n : ℕ) :
    2 * (9 * y ^ 2 - t) * ∑ k ∈ range (n + 1), bivBalancing y t (n - k) * bivBalancing y t k =
      (n + 1 : R) * bivLucasBalancing y t n - bivBalancing y t (n + 1) := by
  let Y : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
  let T : Polynomial (Polynomial ℚ) := Polynomial.X
  let P : Polynomial (Polynomial ℚ) :=
    2 * (9 * Y ^ 2 - T) * ∑ k ∈ range (n + 1), bivBalancing Y T (n - k) * bivBalancing Y T k
  let Q : Polynomial (Polynomial ℚ) :=
    (Polynomial.C (Polynomial.C (n : ℚ)) + 1) * bivLucasBalancing Y T n -
      bivBalancing Y T (n + 1)
  suffices hgen : bivPolyEval y t P = bivPolyEval y t Q by
    simpa only [P, Q, map_sub, map_mul, map_add, map_pow, map_sum, map_one, map_ofNat, map_natCast,
      bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivBalancing, bivPolyEval_bivLucasBalancing,
      Y, T] using hgen
  refine bivPolyEval_eq_of_balLucas_roots (fun y' t' δ _ _ hdiff hB hC ↦ ?_) y t
  have hthm := theorem2_part2_divFree (3 * y' + δ) (3 * y' - δ) n
  have hBn1 : symmS (3 * y' + δ) (3 * y' - δ) (n : ℤ) = bivBalancing y' t' (n + 1) := by
    simpa [Nat.cast_add_one] using hB (n + 1)
  rw [hdiff, hC n, hBn1] at hthm
  simp only [P, Q, map_sub, map_mul, map_add, map_pow, map_sum, map_one, map_ofNat, map_natCast,
    bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivBalancing, bivPolyEval_bivLucasBalancing, Y, T]
  have hsum_eq : ∑ k ∈ range (n + 1), bivBalancing y' t' (n - k) * bivBalancing y' t' k =
      ∑ k ∈ range (n + 1),
        symmS (3 * y' + δ) (3 * y' - δ) ((k : ℤ) - 1) *
          symmS (3 * y' + δ) (3 * y' - δ) ((n : ℤ) - k - 1) := by
    refine sum_congr rfl fun k hk ↦ ?_
    rw [← hB (n - k), ← hB k, Nat.cast_sub (mem_range_succ_iff.mp hk), mul_comm]
  rw [hsum_eq]
  exact mul_left_cancel₀ two_ne_zero (by linear_combination hthm)

/-- Ordinary self-convolution of bivariate balancing sequences for $9y^2 - t \neq 0$ over a
characteristic-zero field $K$:
$\sum_{k=0}^n B^*_{n-k}(y, t) B^*_k(y, t) =
\frac{1}{2(9y^2 - t)}\left((n + 1) C_n(y, t) - B^*_{n+1}(y, t)\right)$. -/
theorem corollary4_part1 {K : Type*} [Field K] [CharZero K] {y t : K}
    (hd : 9 * y ^ 2 - t ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1), bivBalancing y t (n - k) * bivBalancing y t k =
      ((n + 1 : K) * bivLucasBalancing y t n - bivBalancing y t (n + 1)) /
        (2 * (9 * y ^ 2 - t)) := by
  rw [eq_div_iff (mul_ne_zero two_ne_zero hd), mul_comm, corollary4_part1_divFree]

/-- Ordinary self-convolution of bivariate Lucas-balancing sequences over any commutative
$\mathbb{Q}$-algebra:
$\sum_{k=0}^n 2 C_{n-k}(y, t) C_k(y, t) = (n + 1) C_n(y, t) + B^*_{n+1}(y, t)$. -/
theorem corollary4_part2 {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) (n : ℕ) :
    ∑ k ∈ range (n + 1), 2 * bivLucasBalancing y t (n - k) * bivLucasBalancing y t k =
      (n + 1 : R) * bivLucasBalancing y t n + bivBalancing y t (n + 1) := by
  let Y : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
  let T : Polynomial (Polynomial ℚ) := Polynomial.X
  let P : Polynomial (Polynomial ℚ) :=
    ∑ k ∈ range (n + 1), 2 * bivLucasBalancing Y T (n - k) * bivLucasBalancing Y T k
  let Q : Polynomial (Polynomial ℚ) :=
    (Polynomial.C (Polynomial.C (n : ℚ)) + 1) * bivLucasBalancing Y T n +
      bivBalancing Y T (n + 1)
  suffices hgen : bivPolyEval y t P = bivPolyEval y t Q by
    simpa only [P, Q, map_add, map_mul, map_sum, map_one, map_ofNat, map_natCast,
      bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivBalancing, bivPolyEval_bivLucasBalancing,
      Y, T] using hgen
  refine bivPolyEval_eq_of_balLucas_roots (fun y' t' δ _ _ _ hB hC ↦ ?_) y t
  have hthm := theorem2_part1 (3 * y' + δ) (3 * y' - δ) n
  have hBn1 : symmS (3 * y' + δ) (3 * y' - δ) (n : ℤ) = bivBalancing y' t' (n + 1) := by
    simpa [Nat.cast_add_one] using hB (n + 1)
  rw [hC n, hBn1] at hthm
  simp only [P, Q, map_add, map_mul, map_sum, map_one, map_ofNat, map_natCast,
    bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivBalancing, bivPolyEval_bivLucasBalancing, Y, T]
  apply mul_left_cancel₀ two_ne_zero
  rw [mul_sum]
  have hterm : ∑ k ∈ range (n + 1),
      2 * (2 * bivLucasBalancing y' t' (n - k) * bivLucasBalancing y' t' k) =
      ∑ k ∈ range (n + 1),
        symmPhi (3 * y' + δ) (3 * y' - δ) k * symmPhi (3 * y' + δ) (3 * y' - δ) (n - k) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [hC (n - k), hC k]; ring
  rw [hterm]
  linear_combination hthm

/-- Mixed ordinary convolution of bivariate balancing and Lucas-balancing sequences over any
commutative $\mathbb{Q}$-algebra:
$\sum_{k=0}^n 2 B^*_{n-k}(y, t) C_k(y, t) = (n + 1) B^*_n(y, t)$. -/
theorem corollary4_part3 {R : Type*} [CommRing R] [Algebra ℚ R] (y t : R) (n : ℕ) :
    ∑ k ∈ range (n + 1), 2 * bivBalancing y t (n - k) * bivLucasBalancing y t k =
      (n + 1 : R) * bivBalancing y t n := by
  let Y : Polynomial (Polynomial ℚ) := Polynomial.C Polynomial.X
  let T : Polynomial (Polynomial ℚ) := Polynomial.X
  let P : Polynomial (Polynomial ℚ) :=
    ∑ k ∈ range (n + 1), 2 * bivBalancing Y T (n - k) * bivLucasBalancing Y T k
  let Q : Polynomial (Polynomial ℚ) :=
    (Polynomial.C (Polynomial.C (n : ℚ)) + 1) * bivBalancing Y T n
  suffices hgen : bivPolyEval y t P = bivPolyEval y t Q by
    simpa only [P, Q, map_mul, map_add, map_sum, map_one, map_ofNat, map_natCast,
      bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivBalancing, bivPolyEval_bivLucasBalancing,
      Y, T] using hgen
  refine bivPolyEval_eq_of_balLucas_roots (fun y' t' δ _ _ _ hB hC ↦ ?_) y t
  have hthm := theorem2_part3 (3 * y' + δ) (3 * y' - δ) n
  rw [hB n] at hthm
  simp only [P, Q, map_mul, map_add, map_sum, map_one, map_ofNat, map_natCast,
    bivPolyEval_C_X, bivPolyEval_X, bivPolyEval_bivBalancing, bivPolyEval_bivLucasBalancing, Y, T]
  rw [← hthm]
  refine sum_congr rfl fun k hk ↦ ?_
  rw [← hB (n - k), hC k, Nat.cast_sub (mem_range_succ_iff.mp hk)]
  ring

/-- Univariate specialization ($t = 1$) of all six binomial and ordinary convolution identities to
balancing polynomials `balancingPoly` and Lucas-balancing polynomials `lucasBalancingPoly` over any
commutative $\mathbb{Q}$-algebra. -/
theorem balancingPoly_binomial_and_ordinary_convolutions {R : Type*} [CommRing R] [Algebra ℚ R]
    (y : R) (n : ℕ) :
    (2 * (9 * y ^ 2 - 1) * ∑ k ∈ range (n + 1), (n.choose k : R) *
        Polynomial.eval y (balancingPoly R (n - k)) *
        Polynomial.eval y (balancingPoly R k) =
      2 ^ n * Polynomial.eval y (lucasBalancingPoly R n) - (6 * y) ^ n) ∧
    (∑ k ∈ range (n + 1), (n.choose k : R) *
        (2 * Polynomial.eval y (lucasBalancingPoly R (n - k))) *
        Polynomial.eval y (lucasBalancingPoly R k) =
      2 ^ n * Polynomial.eval y (lucasBalancingPoly R n) + (6 * y) ^ n) ∧
    (2 * ∑ k ∈ range (n + 1), (n.choose k : R) *
        Polynomial.eval y (balancingPoly R (n - k)) *
        Polynomial.eval y (lucasBalancingPoly R k) =
      2 ^ n * Polynomial.eval y (balancingPoly R n)) ∧
    (2 * (9 * y ^ 2 - 1) * ∑ k ∈ range (n + 1),
        Polynomial.eval y (balancingPoly R (n - k)) *
        Polynomial.eval y (balancingPoly R k) =
      (n + 1 : R) * Polynomial.eval y (lucasBalancingPoly R n) -
        Polynomial.eval y (balancingPoly R (n + 1))) ∧
    (∑ k ∈ range (n + 1),
        2 * Polynomial.eval y (lucasBalancingPoly R (n - k)) *
        Polynomial.eval y (lucasBalancingPoly R k) =
      (n + 1 : R) * Polynomial.eval y (lucasBalancingPoly R n) +
        Polynomial.eval y (balancingPoly R (n + 1))) ∧
    (∑ k ∈ range (n + 1),
        2 * Polynomial.eval y (balancingPoly R (n - k)) *
        Polynomial.eval y (lucasBalancingPoly R k) =
      (n + 1 : R) * Polynomial.eval y (balancingPoly R n)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using corollary3_part1_divFree y 1 n
  · simpa using corollary3_part2 y 1 n
  · simpa using corollary3_part3_two_mul y 1 n
  · simpa using corollary4_part1_divFree y 1 n
  · simpa using corollary4_part2 y 1 n
  · simpa using corollary4_part3 y 1 n

/-- Integer specialization ($y = t = 1$) of all six binomial and ordinary convolution identities to
classical balancing numbers `Nat.balancingNumber` and Lucas-balancing numbers
`Nat.lucasBalancingNumber`. -/
theorem balancingNumber_binomial_and_ordinary_convolutions (n : ℕ) :
    (16 * ∑ k ∈ range (n + 1), (n.choose k : ℚ) *
        (Nat.balancingNumber (n - k) : ℚ) * (Nat.balancingNumber k : ℚ) =
      2 ^ n * (Nat.lucasBalancingNumber n : ℚ) - 6 ^ n) ∧
    (∑ k ∈ range (n + 1), (n.choose k : ℚ) *
        (2 * (Nat.lucasBalancingNumber (n - k) : ℚ)) * (Nat.lucasBalancingNumber k : ℚ) =
      2 ^ n * (Nat.lucasBalancingNumber n : ℚ) + 6 ^ n) ∧
    (∑ k ∈ range (n + 1), (n.choose k : ℚ) *
        (Nat.balancingNumber (n - k) : ℚ) * (Nat.lucasBalancingNumber k : ℚ) =
      (2 : ℚ) ^ ((n : ℤ) - 1) * (Nat.balancingNumber n : ℚ)) ∧
    (16 * ∑ k ∈ range (n + 1),
        (Nat.balancingNumber (n - k) : ℚ) * (Nat.balancingNumber k : ℚ) =
      ((n + 1 : ℕ) : ℚ) * (Nat.lucasBalancingNumber n : ℚ) -
        (Nat.balancingNumber (n + 1) : ℚ)) ∧
    (∑ k ∈ range (n + 1),
        2 * (Nat.lucasBalancingNumber (n - k) : ℚ) * (Nat.lucasBalancingNumber k : ℚ) =
      ((n + 1 : ℕ) : ℚ) * (Nat.lucasBalancingNumber n : ℚ) +
        (Nat.balancingNumber (n + 1) : ℚ)) ∧
    (∑ k ∈ range (n + 1),
        2 * (Nat.balancingNumber (n - k) : ℚ) * (Nat.lucasBalancingNumber k : ℚ) =
      ((n + 1 : ℕ) : ℚ) * (Nat.balancingNumber n : ℚ)) := by
  have h1 := corollary3_part1_divFree (1 : ℚ) 1 n
  have h2 := corollary3_part2 (1 : ℚ) 1 n
  have h3 := corollary3_part3 (1 : ℚ) 1 n
  have h4 := corollary4_part1_divFree (1 : ℚ) 1 n
  have h5 := corollary4_part2 (1 : ℚ) 1 n
  have h6 := corollary4_part3 (1 : ℚ) 1 n
  norm_num [bivBalancing_one_one, bivLucasBalancing_one_one] at h1 h2 h3 h4 h5 h6
  rw [← Nat.cast_add_one] at h4 h5 h6
  exact ⟨h1, h2, h3, h4, h5, h6⟩

end Case2Balancing

end Papers.arxiv_2504_20219

end
