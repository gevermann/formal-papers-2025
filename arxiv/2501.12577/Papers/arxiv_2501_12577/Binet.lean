module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achariya Nilsrakoo, Weerayuth Nilsrakoo,
   "On the Integral Representations of the $k$-Pell and $k$-Pell-Lucas Numbers",
   arXiv:2501.12577, https://arxiv.org/abs/2501.12577. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Definitions, Binet Formulas, and Identities for $k$-Pell and $k$-Pell-Lucas Numbers

This module formalizes Section 2 (Preliminaries) of Achariya Nilsrakoo and Weerayuth Nilsrakoo,
*On the Integral Representations of the $k$-Pell and $k$-Pell-Lucas Numbers* (`arXiv:2501.12577`,
Thai Journal of Mathematics 23 No. 1 (2025) 9-19).

We define the $k$-Pell numbers `kPell k n` ($P_{k,n}$) and $k$-Pell-Lucas numbers
`kPellLucas k n` ($Q_{k,n}$), connect them to the canonical Lucas sequences
`LinearRecurrence.lucasU` and `LinearRecurrence.lucasV` as well as the classical Pell,
Pell-Lucas, Fibonacci (`Nat.fib`), and Lucas sequences, establish Binet's formulas, and prove the
characteristic and addition identities of Lemmas 2.1 and 2.2.

## Main declarations

* `Papers.arxiv_2501_12577.kPell`, `Papers.arxiv_2501_12577.kPellLucas`: the $k$-Pell and
  $k$-Pell-Lucas sequences $P_{k,n}$ and $Q_{k,n}$.
* `Papers.arxiv_2501_12577.pell`, `Papers.arxiv_2501_12577.pellLucas`,
  `Papers.arxiv_2501_12577.lucas`: the classical Pell, Pell-Lucas, and Lucas sequences.
* `Papers.arxiv_2501_12577.phiK`, `Papers.arxiv_2501_12577.deltaK`: the dominant
  characteristic root $\varphi_k = 1 + \sqrt{1 + k}$ and discriminant factor
  $\Delta_k = 2\sqrt{1 + k}$.
* `Papers.arxiv_2501_12577.kPell_binet`, `Papers.arxiv_2501_12577.kPellLucas_binet`:
  Binet's formulas for $P_{k,n}$ and $Q_{k,n}$.
* `Papers.arxiv_2501_12577.kPellLucas_add_two_mul_sqrt_mul_kPell`,
  `Papers.arxiv_2501_12577.kPellLucas_sub_two_mul_sqrt_mul_kPell`,
  `Papers.arxiv_2501_12577.kPellLucas_sq_sub_four_mul_kPell_sq`: Lemma 2.1.
* `Papers.arxiv_2501_12577.two_mul_kPell_add`,
  `Papers.arxiv_2501_12577.two_mul_kPellLucas_add`: Lemma 2.2.

## Source correspondence

* `main.tex` (`arXiv:2501.12577`):
  * `\label{Preliminaries}` (Section 2, lines 112-186): `kPell`, `kPellLucas`, `pell`,
    `pellLucas`, `lucas`, `phiK`, `deltaK`, `kPell_four_eq_two_pow_mul_fib`,
    `kPellLucas_four_eq_two_pow_mul_lucas`, `kPell_binet`, `kPellLucas_binet`.
  * `\label{table-cpkn}`, `\label{table-cqkn}` (Tables 1 and 2, lines 124-167): verified on
    initial values for $1 \le k \le 6$ and $0 \le n \le 10$.
  * `\label{lemma2.1}` (Lemma 2.1, lines 189-195):
    `kPellLucas_add_two_mul_sqrt_mul_kPell`, `kPellLucas_sub_two_mul_sqrt_mul_kPell`,
    `kPellLucas_sq_sub_four_mul_kPell_sq`.
  * `\label{lemma2.2}` (Lemma 2.2, lines 217-222): `two_mul_kPell_add`,
    `two_mul_kPellLucas_add`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2501_12577

/-! ### Recursive definitions and bridges to Lucas sequences -/

/-- The $k$-Pell sequence $P_{k,n}$, defined by $P_{k,0} = 0$, $P_{k,1} = 1$, and
$P_{k,n+2} = 2 P_{k,n+1} + k P_{k,n}$. -/
def kPell (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => 2 * kPell k (n + 1) + k * kPell k n

/-- Recursive unfolding equation for `kPell`. -/
theorem kPell_def (k n : ℕ) :
    kPell k n = match n with
      | 0 => 0
      | 1 => 1
      | n + 2 => 2 * kPell k (n + 1) + k * kPell k n := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

@[simp, grind =]
theorem kPell_zero (k : ℕ) : kPell k 0 = 0 :=
  rfl

@[simp, grind =]
theorem kPell_one (k : ℕ) : kPell k 1 = 1 :=
  rfl

@[simp, grind =]
theorem kPell_add_two (k n : ℕ) :
    kPell k (n + 2) = 2 * kPell k (n + 1) + k * kPell k n :=
  rfl

/-- The $k$-Pell-Lucas sequence $Q_{k,n}$, defined by $Q_{k,0} = 2$, $Q_{k,1} = 2$, and
$Q_{k,n+2} = 2 Q_{k,n+1} + k Q_{k,n}$. -/
def kPellLucas (k : ℕ) : ℕ → ℕ
  | 0 => 2
  | 1 => 2
  | n + 2 => 2 * kPellLucas k (n + 1) + k * kPellLucas k n

/-- Recursive unfolding equation for `kPellLucas`. -/
theorem kPellLucas_def (k n : ℕ) :
    kPellLucas k n = match n with
      | 0 => 2
      | 1 => 2
      | n + 2 => 2 * kPellLucas k (n + 1) + k * kPellLucas k n := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

@[simp, grind =]
theorem kPellLucas_zero (k : ℕ) : kPellLucas k 0 = 2 :=
  rfl

@[simp, grind =]
theorem kPellLucas_one (k : ℕ) : kPellLucas k 1 = 2 :=
  rfl

@[simp, grind =]
theorem kPellLucas_add_two (k n : ℕ) :
    kPellLucas k (n + 2) = 2 * kPellLucas k (n + 1) + k * kPellLucas k n :=
  rfl

/-- Cast bridge identifying `kPell k n` with the canonical Lucas sequence of the first kind
`LinearRecurrence.lucasU (2 : R) (-(k : R)) n` over any commutative ring `R`. -/
theorem cast_kPell_eq_lucasU {R : Type*} [CommRing R] (k n : ℕ) :
    (kPell k n : R) = LinearRecurrence.lucasU (2 : R) (-(k : R)) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [kPell_add_two, LinearRecurrence.lucasU_add_two]
    push_cast
    rw [ih0, ih1]
    ring

/-- Cast bridge identifying `kPellLucas k n` with the canonical Lucas sequence of the second kind
`LinearRecurrence.lucasV (2 : R) (-(k : R)) n` over any commutative ring `R`. -/
theorem cast_kPellLucas_eq_lucasV {R : Type*} [CommRing R] (k n : ℕ) :
    (kPellLucas k n : R) = LinearRecurrence.lucasV (2 : R) (-(k : R)) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [kPellLucas_add_two, LinearRecurrence.lucasV_add_two]
    push_cast
    rw [ih0, ih1]
    ring

/-- Positivity of `kPell k n` for `k ≠ 0` and `n ≠ 0`. -/
theorem kPell_pos {k n : ℕ} (hk : k ≠ 0) (hn : n ≠ 0) : 0 < kPell k n := by
  cases n with
  | zero => exact absurd rfl hn
  | succ m =>
    cases m with
    | zero => simp
    | succ m =>
      rw [kPell_add_two]
      have h1 : 0 < kPell k (m + 1) := kPell_pos hk (Nat.succ_ne_zero m)
      omega

/-- Positivity of `kPellLucas k n` for all `k, n : ℕ`. -/
theorem kPellLucas_pos (k n : ℕ) : 0 < kPellLucas k n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n _ ih1 =>
    rw [kPellLucas_add_two]
    omega

/-! ### Classical Pell, Pell-Lucas, Fibonacci, and Lucas sequences -/

/-- The classical Pell sequence $P_n = P_{1,n}$, with $P_0 = 0$, $P_1 = 1$, and
$P_{n+2} = 2 P_{n+1} + P_n$. -/
def pell (n : ℕ) : ℕ :=
  kPell 1 n

/-- Definitional unfolding of `pell`. -/
theorem pell_def (n : ℕ) : pell n = kPell 1 n :=
  rfl

@[simp, grind =]
theorem pell_zero : pell 0 = 0 :=
  rfl

@[simp, grind =]
theorem pell_one : pell 1 = 1 :=
  rfl

@[simp, grind =]
theorem pell_add_two (n : ℕ) : pell (n + 2) = 2 * pell (n + 1) + pell n := by
  simp [pell_def]

/-- Cast bridge identifying `pell n` with `LinearRecurrence.lucasU (2 : R) (-1) n`. -/
theorem cast_pell_eq_lucasU {R : Type*} [CommRing R] (n : ℕ) :
    (pell n : R) = LinearRecurrence.lucasU (2 : R) (-1) n := by
  simpa [pell_def] using cast_kPell_eq_lucasU (R := R) 1 n

/-- The classical Pell-Lucas sequence $Q_n = Q_{1,n}$, with $Q_0 = 2$, $Q_1 = 2$, and
$Q_{n+2} = 2 Q_{n+1} + Q_n$. -/
def pellLucas (n : ℕ) : ℕ :=
  kPellLucas 1 n

/-- Definitional unfolding of `pellLucas`. -/
theorem pellLucas_def (n : ℕ) : pellLucas n = kPellLucas 1 n :=
  rfl

@[simp, grind =]
theorem pellLucas_zero : pellLucas 0 = 2 :=
  rfl

@[simp, grind =]
theorem pellLucas_one : pellLucas 1 = 2 :=
  rfl

@[simp, grind =]
theorem pellLucas_add_two (n : ℕ) :
    pellLucas (n + 2) = 2 * pellLucas (n + 1) + pellLucas n := by
  simp [pellLucas_def]

/-- Cast bridge identifying `pellLucas n` with `LinearRecurrence.lucasV (2 : R) (-1) n`. -/
theorem cast_pellLucas_eq_lucasV {R : Type*} [CommRing R] (n : ℕ) :
    (pellLucas n : R) = LinearRecurrence.lucasV (2 : R) (-1) n := by
  simpa [pellLucas_def] using cast_kPellLucas_eq_lucasV (R := R) 1 n

/-- The classical Lucas sequence $L_n$, defined by $L_0 = 2$, $L_1 = 1$, and
$L_{n+2} = L_{n+1} + L_n$. -/
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

/-- Recursive unfolding equation for `lucas`. -/
theorem lucas_def (n : ℕ) :
    lucas n = match n with
      | 0 => 2
      | 1 => 1
      | n + 2 => lucas (n + 1) + lucas n := by
  cases n with
  | zero => rfl
  | succ n => cases n <;> rfl

@[simp, grind =]
theorem lucas_zero : lucas 0 = 2 :=
  rfl

@[simp, grind =]
theorem lucas_one : lucas 1 = 1 :=
  rfl

@[simp, grind =]
theorem lucas_add_two (n : ℕ) : lucas (n + 2) = lucas (n + 1) + lucas n :=
  rfl

/-- Cast bridge identifying `lucas n` with `LinearRecurrence.lucasV (1 : R) (-1) n`. -/
theorem cast_lucas_eq_lucasV {R : Type*} [CommRing R] (n : ℕ) :
    (lucas n : R) = LinearRecurrence.lucasV (1 : R) (-1) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [lucas_add_two, LinearRecurrence.lucasV_add_two]
    push_cast
    rw [ih0, ih1]
    ring

/-- Relation between $4$-Pell numbers and Fibonacci numbers: $P_{4,n} = 2^{n-1} F_n$ for all
`n : ℕ`. -/
theorem kPell_four_eq_two_pow_mul_fib (n : ℕ) :
    kPell 4 n = 2 ^ (n - 1) * Nat.fib n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [kPell_add_two, Nat.fib_add_two, ih0, ih1]
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hsub : m + 1 + 2 - 1 = m + 2 := by omega
      rw [hsub]
      ring

/-- Real-valued version of $F_n = \frac{1}{2^{n-1}} P_{4,n}$ for all `n : ℕ`. -/
theorem fib_eq_kPell_four_div (n : ℕ) :
    (Nat.fib n : ℝ) = (kPell 4 n : ℝ) / (2 : ℝ) ^ (n - 1) := by
  have h : (kPell 4 n : ℝ) = (2 : ℝ) ^ (n - 1) * (Nat.fib n : ℝ) := by
    exact_mod_cast kPell_four_eq_two_pow_mul_fib n
  rw [h, mul_div_cancel_left₀ _ (pow_ne_zero _ two_ne_zero)]

/-- Relation between $4$-Pell-Lucas numbers and Lucas numbers: $Q_{4,n} = 2^n L_n$ for all
`n : ℕ`. -/
theorem kPellLucas_four_eq_two_pow_mul_lucas (n : ℕ) :
    kPellLucas 4 n = 2 ^ n * lucas n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [kPellLucas_add_two, lucas_add_two, ih0, ih1]
    ring

/-- Real-valued version of $L_n = \frac{1}{2^n} Q_{4,n}$ for all `n : ℕ`. -/
theorem lucas_eq_kPellLucas_four_div (n : ℕ) :
    (lucas n : ℝ) = (kPellLucas 4 n : ℝ) / (2 : ℝ) ^ n := by
  have h : (kPellLucas 4 n : ℝ) = (2 : ℝ) ^ n * (lucas n : ℝ) := by
    exact_mod_cast kPellLucas_four_eq_two_pow_mul_lucas n
  rw [h, mul_div_cancel_left₀ _ (pow_ne_zero _ two_ne_zero)]

/-! ### Characteristic roots and Binet's formulas -/

/-- The dominant characteristic root $\varphi_k = 1 + \sqrt{1 + k}$ of $r^2 - 2r - k = 0$. -/
noncomputable def phiK (k : ℕ) : ℝ :=
  1 + Real.sqrt (1 + (k : ℝ))

/-- Definitional formula for `phiK`. -/
theorem phiK_def (k : ℕ) : phiK k = 1 + Real.sqrt (1 + (k : ℝ)) :=
  rfl

/-- The discriminant factor $\Delta_k = 2\sqrt{1 + k}$ associated with $r^2 - 2r - k = 0$. -/
noncomputable def deltaK (k : ℕ) : ℝ :=
  2 * Real.sqrt (1 + (k : ℝ))

/-- Definitional formula for `deltaK`. -/
theorem deltaK_def (k : ℕ) : deltaK k = 2 * Real.sqrt (1 + (k : ℝ)) :=
  rfl

/-- Squaring identity $\Delta_k^2 = 4(1 + k)$. -/
theorem deltaK_sq (k : ℕ) : deltaK k ^ 2 = 4 * (1 + (k : ℝ)) := by
  rw [deltaK_def, mul_pow, Real.sq_sqrt (by positivity)]
  ring

private lemma sqrt_one_add_pos (k : ℕ) : 0 < Real.sqrt (1 + (k : ℝ)) :=
  Real.sqrt_pos.mpr (by positivity)

private lemma sqrt_one_add_ne_zero (k : ℕ) : Real.sqrt (1 + (k : ℝ)) ≠ 0 :=
  (sqrt_one_add_pos k).ne'

/-- Positivity of $\Delta_k = 2\sqrt{1 + k}$ for all `k : ℕ`. -/
theorem deltaK_pos (k : ℕ) : 0 < deltaK k := by
  rw [deltaK_def]
  positivity

/-- Non-vanishing of $\Delta_k$ for all `k : ℕ`. -/
theorem deltaK_ne_zero (k : ℕ) : deltaK k ≠ 0 :=
  (deltaK_pos k).ne'

/-- Lower bound $\varphi_k \ge 2 > 0$ for all `k : ℕ`. -/
theorem two_le_phiK (k : ℕ) : 2 ≤ phiK k := by
  have h1 : (1 : ℝ) ≤ 1 + (k : ℝ) := by
    have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    linarith
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (1 + (k : ℝ)) := by
    simp [h1]
  rw [phiK_def]
  linarith

/-- Positivity of $\varphi_k$ for all `k : ℕ`. -/
theorem phiK_pos (k : ℕ) : 0 < phiK k :=
  lt_of_lt_of_le (by norm_num) (two_le_phiK k)

/-- Non-vanishing of $\varphi_k$ for all `k : ℕ`. -/
theorem phiK_ne_zero (k : ℕ) : phiK k ≠ 0 :=
  (phiK_pos k).ne'

/-- The second characteristic root $r_2 = 1 - \sqrt{1 + k}$ equals $-k / \varphi_k$. -/
theorem one_sub_sqrt_eq_neg_div_phiK (k : ℕ) :
    1 - Real.sqrt (1 + (k : ℝ)) = -(k : ℝ) / phiK k := by
  have hphi : phiK k ≠ 0 := phiK_ne_zero k
  rw [eq_div_iff hphi, phiK_def]
  have hsq : Real.sqrt (1 + (k : ℝ)) ^ 2 = 1 + (k : ℝ) := Real.sq_sqrt (by positivity)
  nlinarith

/-- Sum of the two characteristic roots $\varphi_k + (-k / \varphi_k) = 2$. -/
theorem phiK_add_neg_div_phiK (k : ℕ) :
    phiK k + -(k : ℝ) / phiK k = 2 := by
  rw [← one_sub_sqrt_eq_neg_div_phiK, phiK_def]
  ring

/-- Product of the two characteristic roots $\varphi_k \cdot (-k / \varphi_k) = -k$. -/
theorem phiK_mul_neg_div_phiK (k : ℕ) :
    phiK k * (-(k : ℝ) / phiK k) = -(k : ℝ) :=
  mul_div_cancel₀ _ (phiK_ne_zero k)

/-- Difference of the two characteristic roots $\varphi_k - (-k / \varphi_k) = 2\sqrt{1 + k}$. -/
theorem phiK_sub_neg_div_phiK (k : ℕ) :
    phiK k - -(k : ℝ) / phiK k = 2 * Real.sqrt (1 + (k : ℝ)) := by
  rw [← one_sub_sqrt_eq_neg_div_phiK, phiK_def]
  ring

/-- **Binet's formula for $k$-Pell numbers** (`\eqref{k-Pell-Binet-eq}`):
$$P_{k,n} = \frac{1}{2\sqrt{1+k}}\left(\varphi_k^n - \frac{(-k)^n}{\varphi_k^n}\right).$$ -/
theorem kPell_binet (k n : ℕ) :
    (kPell k n : ℝ) =
      (1 / (2 * Real.sqrt (1 + (k : ℝ)))) *
        (phiK k ^ n - (-(k : ℝ)) ^ n / phiK k ^ n) := by
  rw [cast_kPell_eq_lucasU]
  have hsum : (2 : ℝ) = phiK k + -(k : ℝ) / phiK k := (phiK_add_neg_div_phiK k).symm
  have hprod : -(k : ℝ) = phiK k * (-(k : ℝ) / phiK k) := (phiK_mul_neg_div_phiK k).symm
  have hsub := LinearRecurrence.sub_mul_lucasU_eq_sub_pow (phiK k) (-(k : ℝ) / phiK k) n
  rw [← hsum, ← hprod, phiK_sub_neg_div_phiK k] at hsub
  have hden : 2 * Real.sqrt (1 + (k : ℝ)) ≠ 0 := by
    have := sqrt_one_add_ne_zero k
    positivity
  rw [div_pow] at hsub
  apply mul_left_cancel₀ hden
  calc
    2 * Real.sqrt (1 + (k : ℝ)) * LinearRecurrence.lucasU (2 : ℝ) (-(k : ℝ)) n
      = phiK k ^ n - (-(k : ℝ)) ^ n / phiK k ^ n := hsub
    _ = 2 * Real.sqrt (1 + (k : ℝ)) *
          ((1 / (2 * Real.sqrt (1 + (k : ℝ)))) *
            (phiK k ^ n - (-(k : ℝ)) ^ n / phiK k ^ n)) := by
        field_simp [hden]

/-- **Binet's formula for $k$-Pell-Lucas numbers** (`\eqref{k-Pell-Lucas-Binet-eq}`):
$$Q_{k,n} = \varphi_k^n + \frac{(-k)^n}{\varphi_k^n}.$$ -/
theorem kPellLucas_binet (k n : ℕ) :
    (kPellLucas k n : ℝ) = phiK k ^ n + (-(k : ℝ)) ^ n / phiK k ^ n := by
  rw [cast_kPellLucas_eq_lucasV]
  have hsum : (2 : ℝ) = phiK k + -(k : ℝ) / phiK k := (phiK_add_neg_div_phiK k).symm
  have hprod : -(k : ℝ) = phiK k * (-(k : ℝ) / phiK k) := (phiK_mul_neg_div_phiK k).symm
  have hadd := LinearRecurrence.lucasV_eq_add_pow (phiK k) (-(k : ℝ) / phiK k) n
  rw [← hsum, ← hprod, div_pow] at hadd
  exact hadd

/-- Binet's formula for classical Pell numbers ($k = 1$). -/
theorem pell_binet (n : ℕ) :
    (pell n : ℝ) = (1 / (2 * Real.sqrt 2)) * (phiK 1 ^ n - (-1 : ℝ) ^ n / phiK 1 ^ n) := by
  rw [pell_def, kPell_binet]
  norm_num

/-- Binet's formula for classical Pell-Lucas numbers ($k = 1$). -/
theorem pellLucas_binet (n : ℕ) :
    (pellLucas n : ℝ) = phiK 1 ^ n + (-1 : ℝ) ^ n / phiK 1 ^ n := by
  simpa [pellLucas_def] using kPellLucas_binet 1 n

/-! ### Lemma 2.1 and Lemma 2.2 -/

/-- **Lemma 2.1 (i)**:
$Q_{k,n} + 2\sqrt{1+k}\, P_{k,n} = 2\varphi_k^n$. -/
theorem kPellLucas_add_two_mul_sqrt_mul_kPell (k n : ℕ) :
    (kPellLucas k n : ℝ) + 2 * Real.sqrt (1 + (k : ℝ)) * (kPell k n : ℝ) =
      2 * phiK k ^ n := by
  have hden : 2 * Real.sqrt (1 + (k : ℝ)) ≠ 0 := by
    have := sqrt_one_add_ne_zero k
    positivity
  rw [kPellLucas_binet, kPell_binet]
  have hcancel :
      2 * Real.sqrt (1 + (k : ℝ)) *
        ((1 / (2 * Real.sqrt (1 + (k : ℝ)))) *
          (phiK k ^ n - (-(k : ℝ)) ^ n / phiK k ^ n)) =
        phiK k ^ n - (-(k : ℝ)) ^ n / phiK k ^ n := by
    field_simp [hden]
  rw [hcancel]
  ring

/-- **Lemma 2.1 (ii)**:
$Q_{k,n} - 2\sqrt{1+k}\, P_{k,n} = 2\frac{(-k)^n}{\varphi_k^n}$. -/
theorem kPellLucas_sub_two_mul_sqrt_mul_kPell (k n : ℕ) :
    (kPellLucas k n : ℝ) - 2 * Real.sqrt (1 + (k : ℝ)) * (kPell k n : ℝ) =
      2 * ((-(k : ℝ)) ^ n / phiK k ^ n) := by
  have hden : 2 * Real.sqrt (1 + (k : ℝ)) ≠ 0 := by
    have := sqrt_one_add_ne_zero k
    positivity
  rw [kPellLucas_binet, kPell_binet]
  have hcancel :
      2 * Real.sqrt (1 + (k : ℝ)) *
        ((1 / (2 * Real.sqrt (1 + (k : ℝ)))) *
          (phiK k ^ n - (-(k : ℝ)) ^ n / phiK k ^ n)) =
        phiK k ^ n - (-(k : ℝ)) ^ n / phiK k ^ n := by
    field_simp [hden]
  rw [hcancel]
  ring

/-- **Lemma 2.1 (iii)**:
$Q_{k,n}^2 - 4(1+k) P_{k,n}^2 = 4(-k)^n$. -/
theorem kPellLucas_sq_sub_four_mul_kPell_sq (k n : ℕ) :
    (kPellLucas k n : ℝ) ^ 2 - 4 * (1 + (k : ℝ)) * (kPell k n : ℝ) ^ 2 =
      4 * (-(k : ℝ)) ^ n := by
  have h1 := kPellLucas_add_two_mul_sqrt_mul_kPell k n
  have h2 := kPellLucas_sub_two_mul_sqrt_mul_kPell k n
  have hsq : Real.sqrt (1 + (k : ℝ)) ^ 2 = 1 + (k : ℝ) := Real.sq_sqrt (by positivity)
  have hphi : phiK k ^ n ≠ 0 := pow_ne_zero n (phiK_ne_zero k)
  calc
    (kPellLucas k n : ℝ) ^ 2 - 4 * (1 + (k : ℝ)) * (kPell k n : ℝ) ^ 2
      = ((kPellLucas k n : ℝ) + 2 * Real.sqrt (1 + (k : ℝ)) * (kPell k n : ℝ)) *
          ((kPellLucas k n : ℝ) - 2 * Real.sqrt (1 + (k : ℝ)) * (kPell k n : ℝ)) := by
        nlinarith
    _ = (2 * phiK k ^ n) * (2 * ((-(k : ℝ)) ^ n / phiK k ^ n)) := by rw [h1, h2]
    _ = 4 * (-(k : ℝ)) ^ n := by
        field_simp [hphi]
        ring

/-- **Lemma 2.2 (i)**:
$2 P_{k,m+n} = P_{k,m} Q_{k,n} + P_{k,n} Q_{k,m}$. -/
theorem two_mul_kPell_add (k m n : ℕ) :
    2 * (kPell k (m + n) : ℝ) =
      (kPell k m : ℝ) * (kPellLucas k n : ℝ) + (kPell k n : ℝ) * (kPellLucas k m : ℝ) := by
  have hphi_m : phiK k ^ m ≠ 0 := pow_ne_zero m (phiK_ne_zero k)
  have hphi_n : phiK k ^ n ≠ 0 := pow_ne_zero n (phiK_ne_zero k)
  rw [kPell_binet k (m + n), kPell_binet k m, kPell_binet k n,
    kPellLucas_binet k m, kPellLucas_binet k n, pow_add, pow_add]
  field_simp [hphi_m, hphi_n]
  ring

/-- **Lemma 2.2 (ii)**:
$2 Q_{k,m+n} = Q_{k,m} Q_{k,n} + 4(1+k) P_{k,m} P_{k,n}$. -/
theorem two_mul_kPellLucas_add (k m n : ℕ) :
    2 * (kPellLucas k (m + n) : ℝ) =
      (kPellLucas k m : ℝ) * (kPellLucas k n : ℝ) +
        4 * (1 + (k : ℝ)) * (kPell k m : ℝ) * (kPell k n : ℝ) := by
  have hden : 2 * Real.sqrt (1 + (k : ℝ)) ≠ 0 := by
    have := sqrt_one_add_ne_zero k
    positivity
  have hsq : Real.sqrt (1 + (k : ℝ)) ^ 2 = 1 + (k : ℝ) := Real.sq_sqrt (by positivity)
  have hphi_m : phiK k ^ m ≠ 0 := pow_ne_zero m (phiK_ne_zero k)
  have hphi_n : phiK k ^ n ≠ 0 := pow_ne_zero n (phiK_ne_zero k)
  rw [kPellLucas_binet k (m + n), kPellLucas_binet k m, kPellLucas_binet k n,
    kPell_binet k m, kPell_binet k n, pow_add, pow_add]
  field_simp [hden, hphi_m, hphi_n]
  rw [hsq]
  ring

/-! ### Initial-value checks (Tables 1 and 2) -/

/-- Verification of sample entries from Table 1 and Table 2. -/
example :
    kPell 1 10 = 2378 ∧ kPell 4 10 = 28160 ∧ kPell 6 10 = 78368 ∧
    kPellLucas 1 10 = 6726 ∧ kPellLucas 4 10 = 125952 ∧ kPellLucas 6 10 = 414976 := by
  decide

end Papers.arxiv_2501_12577
