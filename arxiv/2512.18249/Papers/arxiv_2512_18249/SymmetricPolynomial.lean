module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuradha Mahasinghe, Kaushika De Silva,
   Xavier Cadet, Peter Chin, Frederic Cadet, Jingbo Wang, "Hermitian Matrix Function Synthesis
   without Block-Encoding", arXiv:2512.18249, https://arxiv.org/abs/2512.18249. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Papers.arxiv_2512_18249.UnitaryDecomposition

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FinCases

/-!
# Symmetric Polynomial Expansion of Hermitian Powers and Matrix Polynomials

This module formalizes the main algebraic lemma of `arXiv:2512.18249`
(`main.tex`, Section 3.1, Lemma "Symmetric Polynomial Expansion of
Hermitian Powers", lines 236–423) and its extension to arbitrary complex matrix polynomials
(Eqs. (6)–(7), lines 427–440).

## Main definitions

* `Papers.arxiv_2512_18249.symmetricPowerPoly`: the degree-`n` polynomial $R_n(x)$ satisfying
  $A^n = R_n(U) + R_n(U^\dagger)$ (with the corrected even-case constant term
  $\frac{1}{2^{n+1}} \binom{n}{n/2}$, matching `main.tex:364-366`).
* `Papers.arxiv_2512_18249.symmetricLift`: for any complex polynomial
  $P(x) = \sum_{n=0}^d c_n x^n$, the lifted polynomial $\widetilde{P}(x) = \sum_{n=0}^d c_n R_n(x)$
  (`main.tex:471`).
* `Papers.arxiv_2512_18249.literalSymmetricPowerPoly`: the literal formula printed at
  `main.tex:246-253` (missing the factor $1/2^n$ on the even-case constant term).

## Main results

* `Papers.arxiv_2512_18249.symmetricPowerPoly_natDegree`: `R_n` has exact degree `n`.
* `Papers.arxiv_2512_18249.symmetric_polynomial_expansion_hermitian_powers`: for every Hermitian
  contraction `A` (`‖A‖ ≤ 1`), $U = A + i\sqrt{I - A^2}$, and `n : ℕ`,
  $A^n = R_n(U) + R_n(U^\dagger)$.
* `Papers.arxiv_2512_18249.aeval_symmetricLift_add_conjTranspose`: Eq. (7),
  $P(A) = \widetilde{P}(U) + \widetilde{P}(U^\dagger)$ for arbitrary $P \in \mathbb{C}[X]$.
* `Papers.arxiv_2512_18249.literalSymmetricPowerPoly_ne_pow` and
  `Papers.arxiv_2512_18249.literalSymmetricPowerPoly_counterexample_two`: public counterexample
  showing the literal even-case formula at `main.tex:250` fails for every even `n ≥ 2`.
-/

public section

namespace Papers.arxiv_2512_18249

open Matrix Polynomial
open scoped Matrix.Norms.L2Operator

section SymmetricPowerPoly

/-- The degree-`n` symmetric expansion polynomial $R_n(x) \in \mathbb{C}[X]$ (`main.tex`,
Section 3.1, Lemma, with the corrected even-case constant term $\frac{1}{2^{n+1}} \binom{n}{n/2}$
from `main.tex:364-366`). -/
noncomputable def symmetricPowerPoly (n : ℕ) : ℂ[X] :=
  if n % 2 = 1 then
    C ((2 : ℂ)⁻¹ ^ n) *
      ∑ k ∈ Finset.range ((n + 1) / 2), C (Nat.choose n k : ℂ) * X ^ (n - 2 * k)
  else
    C ((2 : ℂ)⁻¹ ^ n) *
      ∑ k ∈ Finset.range (n / 2), C (Nat.choose n k : ℂ) * X ^ (n - 2 * k) +
      C ((2 : ℂ)⁻¹ ^ (n + 1) * (Nat.choose n (n / 2) : ℂ))

/-- The literal formula for $R_n(x)$ printed in the Lemma statement at `main.tex:246-253`, which
omits the factor $1/2^n$ on the even-case constant term. -/
noncomputable def literalSymmetricPowerPoly (n : ℕ) : ℂ[X] :=
  if n % 2 = 1 then
    C ((2 : ℂ)⁻¹ ^ n) *
      ∑ k ∈ Finset.range ((n + 1) / 2), C (Nat.choose n k : ℂ) * X ^ (n - 2 * k)
  else
    C ((2 : ℂ)⁻¹ ^ n) *
      ∑ k ∈ Finset.range (n / 2), C (Nat.choose n k : ℂ) * X ^ (n - 2 * k) +
      C ((2 : ℂ)⁻¹ * (Nat.choose n (n / 2) : ℂ))

/-- Base case $n = 0$: $R_0(x) = \frac{1}{2}$ (`main.tex:275`). -/
theorem symmetricPowerPoly_zero : symmetricPowerPoly 0 = C (2⁻¹ : ℂ) := by
  simp [symmetricPowerPoly]

/-- Base case $n = 1$: $R_1(x) = \frac{1}{2} x$ (`main.tex:284`). -/
theorem symmetricPowerPoly_one : symmetricPowerPoly 1 = C (2⁻¹ : ℂ) * X := by
  simp [symmetricPowerPoly]

/-- Quadratic case $n = 2$: $R_2(x) = \frac{1}{4} x^2 + \frac{1}{4}$. -/
theorem symmetricPowerPoly_two :
    symmetricPowerPoly 2 = C ((4 : ℂ)⁻¹) * X ^ 2 + C ((4 : ℂ)⁻¹) := by
  simp only [symmetricPowerPoly]
  norm_num [Finset.sum_range_one]

private lemma coeff_finset_sum {α : Type*} (s : Finset α) (f : α → ℂ[X]) (d : ℕ) :
    (∑ k ∈ s, f k).coeff d = ∑ k ∈ s, (f k).coeff d := by
  exact map_sum (Polynomial.lcoeff ℂ d) f s

/-- All coefficients of `symmetricPowerPoly n` above degree `n` vanish. -/
theorem symmetricPowerPoly_coeff_of_gt {n d : ℕ} (hd : n < d) :
    (symmetricPowerPoly n).coeff d = 0 := by
  have hsum : ∀ m : ℕ, (∑ k ∈ Finset.range m,
      C (Nat.choose n k : ℂ) * X ^ (n - 2 * k)).coeff d = 0 := by
    intro m
    rw [coeff_finset_sum]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [coeff_C_mul, coeff_X_pow]
    have hne : d ≠ n - 2 * k := by omega
    simp [hne]
  unfold symmetricPowerPoly
  split_ifs
  · rw [coeff_C_mul, hsum, mul_zero]
  · rw [coeff_add, coeff_C_mul, hsum, mul_zero, zero_add, coeff_C]
    have hd0 : d ≠ 0 := by omega
    simp [hd0]

/-- The degree-`n` coefficient of `symmetricPowerPoly n` is `2⁻¹` for `n = 0` and `(2⁻¹)^n`
for `n ≥ 1`. -/
theorem symmetricPowerPoly_coeff_self (n : ℕ) :
    (symmetricPowerPoly n).coeff n = if n = 0 then (2 : ℂ)⁻¹ else (2 : ℂ)⁻¹ ^ n := by
  by_cases hn0 : n = 0
  · subst hn0
    simp [symmetricPowerPoly_zero]
  · simp only [hn0, ↓reduceIte]
    have hsum : ∀ m : ℕ, 0 < m →
        (∑ k ∈ Finset.range m, C (Nat.choose n k : ℂ) * X ^ (n - 2 * k)).coeff n = 1 := by
      intro m hm
      rw [coeff_finset_sum, Finset.sum_eq_single 0]
      · simp
      · intro k _ hk
        rw [coeff_C_mul, coeff_X_pow]
        have hne : n ≠ n - 2 * k := by omega
        simp [hne]
      · intro h0
        exact False.elim (h0 (Finset.mem_range.mpr hm))
    unfold symmetricPowerPoly
    split_ifs with hodd
    · rw [coeff_C_mul, hsum ((n + 1) / 2) (by omega), mul_one]
    · rw [coeff_add, coeff_C_mul, hsum (n / 2) (by omega), mul_one, coeff_C]
      simp [hn0]

/-- `symmetricPowerPoly n` has exact degree `n` for every `n : ℕ`. -/
theorem symmetricPowerPoly_natDegree (n : ℕ) : (symmetricPowerPoly n).natDegree = n := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    exact fun d hd ↦ symmetricPowerPoly_coeff_of_gt hd
  · rw [symmetricPowerPoly_coeff_self]
    split_ifs
    · norm_num
    · exact pow_ne_zero n (by norm_num)

/-- `symmetricPowerPoly n` is nonzero for every `n : ℕ`. -/
theorem symmetricPowerPoly_ne_zero (n : ℕ) : symmetricPowerPoly n ≠ 0 := by
  intro h
  have hcoeff := symmetricPowerPoly_coeff_self n
  rw [h, coeff_zero] at hcoeff
  split_ifs at hcoeff
  · norm_num at hcoeff
  · exact pow_ne_zero n (by norm_num : (2 : ℂ)⁻¹ ≠ 0) hcoeff.symm

private lemma unitary_pow_mul_conjTranspose_pow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (a b : ℕ) :
    U ^ a * Uᴴ ^ b = if b ≤ a then U ^ (a - b) else Uᴴ ^ (b - a) := by
  have hmul : U * Uᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hmul' : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hcomm : Commute U Uᴴ := by
    rw [Commute, SemiconjBy, hmul, hmul']
  split_ifs with hba
  · have ha : a = (a - b) + b := by omega
    conv_lhs => rw [ha]
    rw [pow_add, Matrix.mul_assoc, ← hcomm.mul_pow, hmul, one_pow, Matrix.mul_one]
  · have hb : b = a + (b - a) := by omega
    conv_lhs => rw [hb]
    rw [pow_add, ← Matrix.mul_assoc, ← hcomm.mul_pow, hmul, one_pow, Matrix.one_mul]

/-- Algebraic core of the Lemma: for ANY unitary matrix `U ∈ U(ι)`,
`R_n(U) + R_n(Uᴴ) = ((1 / 2) • (U + Uᴴ)) ^ n`. -/
theorem aeval_symmetricPowerPoly_add_conjTranspose_of_unitary {ι : Type*} [Fintype ι]
    [DecidableEq ι] {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ) (n : ℕ) :
    aeval U (symmetricPowerPoly n) + aeval Uᴴ (symmetricPowerPoly n) =
      ((1 / 2 : ℂ) • (U + Uᴴ)) ^ n := by
  have hmul : U * Uᴴ = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hmul' : Uᴴ * U = 1 := by
    simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  have hcomm : Commute U Uᴴ := by
    rw [Commute, SemiconjBy, hmul, hmul']
  have hpow : ((1 / 2 : ℂ) • (U + Uᴴ)) ^ n =
      ((2 : ℂ)⁻¹ ^ n) • ∑ k ∈ Finset.range (n + 1),
        (Nat.choose n k : ℂ) • (U ^ (n - k) * Uᴴ ^ k) := by
    rw [smul_pow, one_div]
    congr 1
    rw [add_comm, hcomm.symm.add_pow]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← (hcomm.pow_pow (n - k) k).eq, (Nat.cast_commute (Nat.choose n k) _).symm.eq,
      ← nsmul_eq_mul, Nat.cast_smul_eq_nsmul ℂ]
  rw [hpow]
  by_cases hodd : n % 2 = 1
  · set m := (n + 1) / 2
    have hn : n + 1 = 2 * m := by omega
    have hsplit :
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) • (U ^ (n - k) * Uᴴ ^ k) =
        ∑ k ∈ Finset.range m, (Nat.choose n k : ℂ) • U ^ (n - 2 * k) +
        ∑ k ∈ Finset.range m, (Nat.choose n k : ℂ) • Uᴴ ^ (n - 2 * k) := by
      have hrange : Finset.range (n + 1) = Finset.range m ∪ Finset.Ico m (n + 1) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hdisj : Disjoint (Finset.range m) (Finset.Ico m (n + 1)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
        omega
      rw [hrange, Finset.sum_union hdisj]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k < m := Finset.mem_range.mp hk
        rw [unitary_pow_mul_conjTranspose_pow hU, show (if k ≤ n - k then U ^ (n - k - k)
          else Uᴴ ^ (k - (n - k))) = U ^ (n - 2 * k) by
            split_ifs with h
            · congr 1; omega
            · omega]
      · refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
          omega
        · intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.mem_Ico] at hk₁ hk₂
          omega
        · intro j hj
          have hj' : j < m := Finset.mem_range.mp hj
          refine ⟨n - j, ?_, by omega⟩
          simp only [Finset.mem_Ico]
          omega
        · intro k hk
          simp only [Finset.mem_Ico] at hk
          rw [unitary_pow_mul_conjTranspose_pow hU, show (if k ≤ n - k then U ^ (n - k - k)
            else Uᴴ ^ (k - (n - k))) = Uᴴ ^ (n - 2 * (n - k)) by
              split_ifs with h
              · omega
              · congr 1; omega,
            Nat.choose_symm (by omega : k ≤ n)]
    rw [hsplit, smul_add]
    simp only [symmetricPowerPoly, hodd, ↓reduceIte, map_mul, map_sum, aeval_C, aeval_X_pow,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Finset.smul_sum, smul_smul]
    rfl
  · set m := n / 2
    have hn : n = 2 * m := by omega
    have hsplit :
        ∑ k ∈ Finset.range (n + 1), (Nat.choose n k : ℂ) • (U ^ (n - k) * Uᴴ ^ k) =
        ∑ k ∈ Finset.range m, (Nat.choose n k : ℂ) • U ^ (n - 2 * k) +
        (Nat.choose n m : ℂ) • (1 : Matrix ι ι ℂ) +
        ∑ k ∈ Finset.range m, (Nat.choose n k : ℂ) • Uᴴ ^ (n - 2 * k) := by
      have h1 : Finset.range (n + 1) = Finset.range (m + 1) ∪ Finset.Ico (m + 1) (n + 1) := by
        ext k
        simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
        omega
      have hd1 : Disjoint (Finset.range (m + 1)) (Finset.Ico (m + 1) (n + 1)) := by
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2
        omega
      rw [h1, Finset.sum_union hd1, Finset.sum_range_succ]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun k hk ↦ ?_
          have hkm : k < m := Finset.mem_range.mp hk
          rw [unitary_pow_mul_conjTranspose_pow hU, show (if k ≤ n - k then U ^ (n - k - k)
            else Uᴴ ^ (k - (n - k))) = U ^ (n - 2 * k) by
              split_ifs with h
              · congr 1; omega
              · omega]
        · rw [unitary_pow_mul_conjTranspose_pow hU, show (if m ≤ n - m then U ^ (n - m - m)
            else Uᴴ ^ (m - (n - m))) = 1 by
              have : m ≤ n - m := by omega
              have h0 : n - m - m = 0 := by omega
              simp [this, h0]]
      · refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
        · intro k hk
          simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
          omega
        · intro k₁ hk₁ k₂ hk₂ heq
          simp only [Finset.mem_Ico] at hk₁ hk₂
          omega
        · intro j hj
          have hj' : j < m := Finset.mem_range.mp hj
          refine ⟨n - j, ?_, by omega⟩
          simp only [Finset.mem_Ico]
          omega
        · intro k hk
          simp only [Finset.mem_Ico] at hk
          rw [unitary_pow_mul_conjTranspose_pow hU, show (if k ≤ n - k then U ^ (n - k - k)
            else Uᴴ ^ (k - (n - k))) = Uᴴ ^ (n - 2 * (n - k)) by
              split_ifs with h
              · omega
              · congr 1; omega,
            Nat.choose_symm (by omega : k ≤ n)]
    rw [hsplit]
    simp only [symmetricPowerPoly, hodd, ↓reduceIte, map_add, map_mul, map_sum, aeval_C,
      aeval_X_pow, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
      Finset.smul_sum, smul_add, smul_smul]
    have hmid : ((2 : ℂ)⁻¹ ^ (n + 1) * (Nat.choose n m : ℂ)) • (1 : Matrix ι ι ℂ) +
        ((2 : ℂ)⁻¹ ^ (n + 1) * (Nat.choose n m : ℂ)) • (1 : Matrix ι ι ℂ) =
        ((2 : ℂ)⁻¹ ^ n * (Nat.choose n m : ℂ)) • (1 : Matrix ι ι ℂ) := by
      rw [← add_smul]
      congr 1
      rw [pow_succ]
      ring
    calc
      (∑ x ∈ Finset.range m,
          ((2 : ℂ)⁻¹ ^ n * (Nat.choose n x : ℂ)) • U ^ (n - 2 * x) +
          ((2 : ℂ)⁻¹ ^ (n + 1) * (Nat.choose n m : ℂ)) • (1 : Matrix ι ι ℂ)) +
        (∑ x ∈ Finset.range m,
          ((2 : ℂ)⁻¹ ^ n * (Nat.choose n x : ℂ)) • Uᴴ ^ (n - 2 * x) +
          ((2 : ℂ)⁻¹ ^ (n + 1) * (Nat.choose n m : ℂ)) • (1 : Matrix ι ι ℂ))
          = ∑ x ∈ Finset.range m,
              ((2 : ℂ)⁻¹ ^ n * (Nat.choose n x : ℂ)) • U ^ (n - 2 * x) +
            (((2 : ℂ)⁻¹ ^ (n + 1) * (Nat.choose n m : ℂ)) • (1 : Matrix ι ι ℂ) +
              ((2 : ℂ)⁻¹ ^ (n + 1) * (Nat.choose n m : ℂ)) • (1 : Matrix ι ι ℂ)) +
            ∑ x ∈ Finset.range m,
              ((2 : ℂ)⁻¹ ^ n * (Nat.choose n x : ℂ)) • Uᴴ ^ (n - 2 * x) := by
          abel
      _ = _ := by
          rw [hmid]

/-- **Lemma (Symmetric Polynomial Expansion of Hermitian Powers)** (`main.tex`, Section 3.1,
lines 236–254, repaired even-case constant term matching `main.tex:364-366`):
for any Hermitian matrix `A` with spectral norm `‖A‖ ≤ 1`, letting $U = A + i\sqrt{I - A^2}$,
every power $A^n$ ($n \ge 0$) satisfies $A^n = R_n(U) + R_n(U^\dagger)$ where `R_n` has
degree `n`. -/
theorem symmetric_polynomial_expansion_hermitian_powers {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hnorm : ‖A‖ ≤ 1) (n : ℕ) :
    (symmetricPowerPoly n).natDegree = n ∧
      aeval (hermitianUnitary A) (symmetricPowerPoly n) +
        aeval (hermitianUnitary A)ᴴ (symmetricPowerPoly n) = A ^ n := by
  refine ⟨symmetricPowerPoly_natDegree n, ?_⟩
  rw [aeval_symmetricPowerPoly_add_conjTranspose_of_unitary
      (hermitianUnitary_mem_unitaryGroup hA hnorm) n,
    hermitianUnitary_add_conjTranspose hA]

/-- The lifted polynomial $\widetilde{P}(x) = \sum_{n=0}^d c_n R_n(x)$ associated to any complex
target polynomial $P(x) = \sum_{n=0}^d c_n x^n$ (`main.tex`, Section 3.1–3.2, lines 437 & 471). -/
noncomputable def symmetricLift (P : ℂ[X]) : ℂ[X] :=
  P.sum fun n c ↦ C c * symmetricPowerPoly n

/-- Explicit finite-sum representation of `symmetricLift P` up to any degree bound `d ≥ deg P`. -/
theorem symmetricLift_eq_sum {P : ℂ[X]} {d : ℕ} (hd : P.natDegree ≤ d) :
    symmetricLift P = ∑ n ∈ Finset.range (d + 1), C (P.coeff n) * symmetricPowerPoly n := by
  rw [symmetricLift, Polynomial.sum_def]
  refine Finset.sum_subset ?_ ?_
  · intro n hn
    rw [Finset.mem_range]
    have hle := Polynomial.le_natDegree_of_mem_supp n hn
    omega
  · intro n _ hn
    simp [Polynomial.notMem_support_iff.mp hn]

/-- `symmetricLift` preserves degree: `(symmetricLift P).natDegree = P.natDegree`. -/
theorem symmetricLift_natDegree (P : ℂ[X]) : (symmetricLift P).natDegree = P.natDegree := by
  by_cases hP : P = 0
  · subst hP
    simp [symmetricLift]
  · refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro d hd
      rw [symmetricLift_eq_sum le_rfl, coeff_finset_sum]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      rw [coeff_C_mul, symmetricPowerPoly_coeff_of_gt (by
        have := Finset.mem_range.mp hn; omega), mul_zero]
    · rw [symmetricLift_eq_sum le_rfl, coeff_finset_sum, Finset.sum_eq_single P.natDegree]
      · rw [coeff_C_mul, symmetricPowerPoly_coeff_self]
        have hlc : P.coeff P.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP
        split_ifs
        · exact mul_ne_zero hlc (by norm_num)
        · exact mul_ne_zero hlc (pow_ne_zero _ (by norm_num))
      · intro n hn hne
        have hlt : n < P.natDegree := by
          have := Finset.mem_range.mp hn; omega
        rw [coeff_C_mul, symmetricPowerPoly_coeff_of_gt hlt, mul_zero]
      · intro hmem
        exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_self _)))

/-- **Symmetric Polynomial Expansion of Arbitrary Complex Matrix Polynomials** (`main.tex`,
Section 3.1, Eq. (7), line 437): for any Hermitian contraction `A` (`‖A‖ ≤ 1`),
$U = A + i\sqrt{I - A^2}$, and arbitrary complex polynomial $P \in \mathbb{C}[X]$,
$P(A) = \widetilde{P}(U) + \widetilde{P}(U^\dagger)$. -/
theorem aeval_symmetricLift_add_conjTranspose {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hnorm : ‖A‖ ≤ 1) (P : ℂ[X]) :
    aeval (hermitianUnitary A) (symmetricLift P) +
      aeval (hermitianUnitary A)ᴴ (symmetricLift P) = aeval A P := by
  rw [symmetricLift, Polynomial.sum_def, map_sum, map_sum, ← Finset.sum_add_distrib]
  conv_rhs => rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp only [map_mul, aeval_C, Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul,
    ← smul_add]
  rw [(symmetric_polynomial_expansion_hermitian_powers hA hnorm n).2]

/-- Explicit form of Eq. (7) (`main.tex:437`):
$P(A) = \sum_{n=0}^d c_n (R_n(U) + R_n(U^\dagger))$ for `P.natDegree ≤ d`. -/
theorem aeval_eq_sum_symmetricPowerPoly {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hnorm : ‖A‖ ≤ 1) {P : ℂ[X]} {d : ℕ}
    (hd : P.natDegree ≤ d) :
    aeval A P = ∑ n ∈ Finset.range (d + 1),
      (P.coeff n) • (aeval (hermitianUnitary A) (symmetricPowerPoly n) +
        aeval (hermitianUnitary A)ᴴ (symmetricPowerPoly n)) := by
  rw [← aeval_symmetricLift_add_conjTranspose hA hnorm P, symmetricLift_eq_sum hd,
    map_sum, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  simp [Algebra.algebraMap_eq_smul_one, smul_add]

/-! ### Counterexample to the literal even-case constant term at `main.tex:250` -/

/-- For every even `n : ℕ`, the literal polynomial `literalSymmetricPowerPoly n` from
`main.tex:250` differs from the repaired `symmetricPowerPoly n` by a constant offset
`(1/2) * (1 - 2⁻¹^n) * choose n (n/2)`. -/
theorem literalSymmetricPowerPoly_sub_symmetricPowerPoly {n : ℕ} (heven : Even n) :
    literalSymmetricPowerPoly n - symmetricPowerPoly n =
      C ((2 : ℂ)⁻¹ * (1 - (2 : ℂ)⁻¹ ^ n) * (Nat.choose n (n / 2) : ℂ)) := by
  have hmod : n % 2 ≠ 1 := by
    obtain ⟨k, rfl⟩ := heven; omega
  simp only [literalSymmetricPowerPoly, symmetricPowerPoly, hmod, ↓reduceIte]
  rw [add_sub_add_left_eq_sub, ← map_sub]
  congr 1
  rw [pow_succ']
  ring

/-- For every even `n : ℕ` and every Hermitian contraction `A`, evaluating the literal formula
from `main.tex:250` at `U` and `Uᴴ` adds a spurious scalar-matrix error term
`(1 - 2⁻¹^n) * choose n (n/2) • I` to `A ^ n`. -/
theorem literalSymmetricPowerPoly_discrepancy {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hnorm : ‖A‖ ≤ 1) {n : ℕ} (heven : Even n) :
    aeval (hermitianUnitary A) (literalSymmetricPowerPoly n) +
      aeval (hermitianUnitary A)ᴴ (literalSymmetricPowerPoly n) =
      A ^ n +
        ((1 - (2 : ℂ)⁻¹ ^ n) * (Nat.choose n (n / 2) : ℂ)) • (1 : Matrix ι ι ℂ) := by
  have hdiff := literalSymmetricPowerPoly_sub_symmetricPowerPoly heven
  have hlit : literalSymmetricPowerPoly n =
      symmetricPowerPoly n +
        C ((2 : ℂ)⁻¹ * (1 - (2 : ℂ)⁻¹ ^ n) * (Nat.choose n (n / 2) : ℂ)) := by
    rw [← hdiff, add_sub_cancel]
  rw [hlit, map_add, map_add, aeval_C, aeval_C, Algebra.algebraMap_eq_smul_one]
  set c : ℂ := (2 : ℂ)⁻¹ * (1 - (2 : ℂ)⁻¹ ^ n) * (Nat.choose n (n / 2) : ℂ)
  calc
    (aeval (hermitianUnitary A) (symmetricPowerPoly n) + c • (1 : Matrix ι ι ℂ)) +
      (aeval (hermitianUnitary A)ᴴ (symmetricPowerPoly n) + c • (1 : Matrix ι ι ℂ))
        = (aeval (hermitianUnitary A) (symmetricPowerPoly n) +
            aeval (hermitianUnitary A)ᴴ (symmetricPowerPoly n)) +
          (c + c) • (1 : Matrix ι ι ℂ) := by
          rw [add_smul]; abel
    _ = A ^ n +
        ((1 - (2 : ℂ)⁻¹ ^ n) * (Nat.choose n (n / 2) : ℂ)) • (1 : Matrix ι ι ℂ) := by
          rw [(symmetric_polynomial_expansion_hermitian_powers hA hnorm n).2]
          congr 2
          simp only [c]
          ring

/-- For every even `n ≥ 2` and every Hermitian contraction `A` on a nonempty index type `ι`, the
literal formula printed in `main.tex:250` fails to satisfy `R_n(U) + R_n(Uᴴ) = A ^ n`. -/
theorem literalSymmetricPowerPoly_ne_pow {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (hnorm : ‖A‖ ≤ 1) {n : ℕ}
    (heven : Even n) (hn : 2 ≤ n) :
    aeval (hermitianUnitary A) (literalSymmetricPowerPoly n) +
      aeval (hermitianUnitary A)ᴴ (literalSymmetricPowerPoly n) ≠ A ^ n := by
  rw [literalSymmetricPowerPoly_discrepancy hA hnorm heven]
  intro heq
  have hzero :
      ((1 - (2 : ℂ)⁻¹ ^ n) * (Nat.choose n (n / 2) : ℂ)) • (1 : Matrix ι ι ℂ) = 0 := by
    have := congrArg (fun M ↦ M - A ^ n) heq
    simpa using this
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hi := congrFun (congrFun hzero i) i
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply] at hi
  rcases mul_eq_zero.mp hi with h1 | h2
  · have hpow : (2 : ℝ)⁻¹ ^ n < 1 := by
      have : (2 : ℝ)⁻¹ ^ n ≤ (2 : ℝ)⁻¹ ^ 2 := by
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
      linarith [show (2 : ℝ)⁻¹ ^ 2 = 1 / 4 by norm_num]
    have hre := congrArg Complex.re h1
    simp only [Complex.sub_re, Complex.one_re, Complex.zero_re] at hre
    have hcast : ((2 : ℂ)⁻¹ ^ n).re = (2 : ℝ)⁻¹ ^ n := by
      rw [show (2 : ℂ)⁻¹ ^ n = (((2 : ℝ)⁻¹ ^ n : ℝ) : ℂ) by push_cast; rfl,
        Complex.ofReal_re]
    linarith
  · have hpos : 0 < Nat.choose n (n / 2) := Nat.choose_pos (Nat.div_le_self n 2)
    exact (Nat.cast_ne_zero.mpr hpos.ne') h2

/-- Concrete non-degenerate $2 \times 2$ counterexample to the literal even-case formula at
`main.tex:250`: for $A = \frac{1}{2}\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$ (Hermitian,
non-diagonal, $\|A\| \le 1$) and $n = 2$, the literal formula disagrees with $A^2$. -/
theorem literalSymmetricPowerPoly_counterexample_two :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      A.IsHermitian ∧ ‖A‖ ≤ 1 ∧ A ≠ 0 ∧ A ≠ 1 ∧
      aeval (hermitianUnitary A) (literalSymmetricPowerPoly 2) +
        aeval (hermitianUnitary A)ᴴ (literalSymmetricPowerPoly 2) ≠ A ^ 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j ↦
    if i = 1 ∧ j = 1 then -(2 : ℂ)⁻¹ else (2 : ℂ)⁻¹
  have hA : A.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, conjTranspose_apply]
  have hsq : Aᴴ * A = (2⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hA.eq]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hnorm : ‖A‖ ≤ 1 := by
    have hcs : ‖A‖ * ‖A‖ = ‖Aᴴ * A‖ :=
      (Matrix.l2_opNorm_conjTranspose_mul_self A).symm
    rw [hsq, norm_smul, show ‖(2⁻¹ : ℂ)‖ = (2 : ℝ)⁻¹ by norm_num] at hcs
    have hone : ‖(1 : Matrix (Fin 2) (Fin 2) ℂ)‖ ≤ 1 := by
      rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
      exact (pi_norm_le_iff_of_nonneg zero_le_one).2 (fun _ ↦ by simp)
    have hsq_le : ‖A‖ ^ 2 ≤ 1 := by
      rw [sq, hcs]
      nlinarith [norm_nonneg (1 : Matrix (Fin 2) (Fin 2) ℂ)]
    nlinarith [norm_nonneg A]
  have hne0 : A ≠ 0 := by
    intro h
    have := congrFun (congrFun h 0) 0
    simp [A] at this
  have hne1 : A ≠ 1 := by
    intro h
    have := congrFun (congrFun h 0) 1
    simp [A] at this
  exact ⟨A, hA, hnorm, hne0, hne1,
    literalSymmetricPowerPoly_ne_pow hA hnorm ⟨1, rfl⟩ le_rfl⟩

end SymmetricPowerPoly

end Papers.arxiv_2512_18249
