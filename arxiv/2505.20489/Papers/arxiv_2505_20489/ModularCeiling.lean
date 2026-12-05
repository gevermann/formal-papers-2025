module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luke D. Edholm, Vikram T. Mathew,
   "Arithmetic properties and zeros of the Bergman kernel on a class of quotient domains",
   arXiv:2505.20489, https://arxiv.org/abs/2505.20489, DOI:
   https://doi.org/10.1007/s00209-026-04059-8. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Rat.Floor

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.Positivity

/-!
# Modular Arithmetic and Ceiling Identities for Rational Hartogs Triangles

This module formalizes the discrete modular and ceiling arithmetic from Sections 1.3 and 3 of
Luke D. Edholm and Vikram T. Mathew, *Arithmetic properties and zeros of the Bergman kernel on a
class of quotient domains* (`main.tex`, `arXiv:2505.20489`),
providing the algebraic backbone for the effective numerator polynomial $P_{m,n}(s,t)$, its
diagonal specialization $Q_{m,n}(s)$, and the exact $4m - 3$ nonzero-coefficient support count.

## Main declarations

* `Papers.arxiv_2505_20489.coeffD`, `coeffD_def`, `coeffD_nonneg`, `coeffD_ne_zero_iff`,
  `coeffD_symm`, `coeffD_peak`, `sum_range_sq_eq_sum_coeffD`: tent coefficient function
  $D_m(\beta)$, its piece/boundary API, symmetry, and polynomial generating function
  $(\sum_{k < m} X^k)^2 = \sum_{\beta < 2m - 1} D_m(\beta) X^\beta$.
* `kappaPair`, `coeffC`, `coeffC_nonneg`, `coeffC_ne_zero_iff`, `coeffC_ne_zero_bounds`: paired
  exponent $\kappa(\beta_1, \beta_2)$ and numerator coefficient $C(\beta_1, \beta_2)$.
* `ceilL`, `ceilL_eq_ediv`, `kappaIdx`, `tildeKappaIdx`, `expE`: ceiling index $L(j)$, modular
  indices $\kappa(j)$ and $\tilde{\kappa}(j)$, and diagonal exponent $E(j) = j - L(j) + 1$.
* `ceilL_add_self`, `kappaIdx_add_self`, `ceilL_add_symm`, `kappaIdx_add_symm`, `ceilL_zero`,
  `ceilL_mono`, `expE_mono`, `expE_zero`, `expE_nonneg`: periodicity, reflection symmetry, and
  monotonicity properties of $L$, $\kappa$, and $E$.
* `coeffC_peak_left_ne_zero_iff`, `eq_peak_of_kappaPair_eq`,
  `existsUnique_kappaPair_mem_Icc_left_of_left`, `existsUnique_kappaPair_mem_Icc_right_of_left`,
  `existsUnique_kappaPair_mem_Icc_left_of_right`, `existsUnique_kappaPair_mem_Icc_right_of_right`,
  `image_sub_ceilL_left_eq_Icc`, `image_add_one_sub_ceilL_left_eq_Icc`,
  `image_sub_ceilL_right_eq_Icc`, `image_add_one_sub_ceilL_right_eq_Icc`, `bijOn_kappaIdx_left`,
  `bijOn_tildeKappaIdx_left`, `bijOn_kappaIdx_right`, `bijOn_tildeKappaIdx_right`,
  `filter_coeffC_ne_zero_eq`, `card_filter_coeffC_ne_zero`: complete Diophantine classification of
  nonzero coefficients $C(\beta_1, \beta_2)$ and exact $4m - 3$ support cardinality.

## Source correspondence

Anchored to `main.tex` (`arXiv:2505.20489`):

* `\label{E:Dbasic_def}` (`main.tex:407-419`): `coeffD` and generating function
  `sum_range_sq_eq_sum_coeffD`.
* `\label{E:def-of-kappa(b1,b2)}`, `\label{E:def-of-C(b1,b2)}` (`main.tex:650-653`): `kappaPair`,
  `coeffC`.
* `\label{E:def-of-mn-ceiling-func}`,
  `\label{E:def-of-E(j)}` (`main.tex:295-296, 678, 830-831, 1023`): `ceilL`, `kappaIdx`,
  `tildeKappaIdx`, `expE`.
* `\label{L:props-of-L-and-kappa}` (`main.tex:837-845`): `ceilL_add_self`, `kappaIdx_add_self`,
  `ceilL_add_symm`, `kappaIdx_add_symm`.
* `\label{P:Finding-effective-coefficients}` (`main.tex:659-822`): parts `(0)`, `(1a)`, `(1b)`,
  `(2a)`, `(2b)`, `(3a)`, `(3b)`.
* `\label{E:two-ineqs}`, `\label{T:Bergman-kernel-formula}`
  (`main.tex:305, 431, 437`): `coeffC_ne_zero_bounds`, `filter_coeffC_ne_zero_eq`,
  `card_filter_coeffC_ne_zero`.

## Formalization notes

Minor typographical display slips in `main.tex` (`main.tex:418,
646, 797, 798, 892, 929`) are documented in `Papers/arxiv_2505_20489/README.md`.
-/

@[expose] public section

namespace Papers.arxiv_2505_20489

/-! ### 1. Tent Coefficient Function `coeffD` and Generating Function -/

section CoeffD

/-- Tent coefficient function $D_m(\beta)$ on $\mathbb{Z}$, equal to
$\beta + 1$ for $0 \le \beta \le m - 1$, $2m - 1 - \beta$ for $m \le \beta \le 2m - 2$, and $0$
otherwise. -/
def coeffD (m : ℕ) (β : ℤ) : ℤ :=
  if 0 ≤ β ∧ β ≤ (m : ℤ) - 1 then β + 1
  else if (m : ℤ) ≤ β ∧ β ≤ 2 * (m : ℤ) - 2 then 2 * (m : ℤ) - 1 - β
  else 0

/-- Definitional unfolding lemma for `coeffD`. -/
theorem coeffD_def (m : ℕ) (β : ℤ) :
    coeffD m β =
      if 0 ≤ β ∧ β ≤ (m : ℤ) - 1 then β + 1
      else if (m : ℤ) ≤ β ∧ β ≤ 2 * (m : ℤ) - 2 then 2 * (m : ℤ) - 1 - β
      else 0 := rfl

/-- Base case $D_0(\beta) = 0$ for all $\beta \in \mathbb{Z}$. -/
@[simp, grind =]
theorem coeffD_zero_left (β : ℤ) : coeffD 0 β = 0 := by
  rw [coeffD_def]
  split_ifs with h1 h2 <;> omega

/-- Vanishing of $D_m(\beta)$ for negative $\beta$. -/
@[simp, grind =]
theorem coeffD_of_lt_zero {m : ℕ} {β : ℤ} (h : β < 0) : coeffD m β = 0 := by
  rw [coeffD_def]
  split_ifs with h1 h2 <;> omega

/-- Vanishing of $D_m(\beta)$ above $2m - 2$. -/
@[simp, grind =]
theorem coeffD_of_two_mul_sub_two_lt {m : ℕ} {β : ℤ} (h : 2 * (m : ℤ) - 2 < β) :
    coeffD m β = 0 := by
  rw [coeffD_def]
  split_ifs with h1 h2 <;> omega

/-- Rising-piece formula $D_m(\beta) = \beta + 1$ for $0 \le \beta \le m - 1$. -/
@[simp, grind =]
theorem coeffD_of_mem_left {m : ℕ} {β : ℤ} (h0 : 0 ≤ β) (hm : β ≤ (m : ℤ) - 1) :
    coeffD m β = β + 1 := by
  rw [coeffD_def]
  split_ifs <;> omega

/-- Falling-piece formula $D_m(\beta) = 2m - 1 - \beta$ for $m \le \beta \le 2m - 2$. -/
@[simp, grind =]
theorem coeffD_of_mem_right {m : ℕ} {β : ℤ} (hm : (m : ℤ) ≤ β) (h2 : β ≤ 2 * (m : ℤ) - 2) :
    coeffD m β = 2 * (m : ℤ) - 1 - β := by
  rw [coeffD_def]
  split_ifs <;> omega

/-- Peak value $D_m(m - 1) = m$ for all $m \in \mathbb{N}$ (including $m = 0$, where
$D_0(-1) = 0$). -/
@[simp, grind =]
theorem coeffD_peak (m : ℕ) : coeffD m ((m : ℤ) - 1) = m := by
  cases m with
  | zero => simp
  | succ k => rw [coeffD_of_mem_left] <;> omega

/-- Left endpoint value $D_m(0) = 1$ for $1 \le m$. -/
@[grind =]
theorem coeffD_zero_right {m : ℕ} (hm : 1 ≤ m) : coeffD m 0 = 1 := by
  rw [coeffD_of_mem_left (le_refl 0) (by omega), zero_add]

/-- Right endpoint value $D_m(2m - 2) = 1$ for $1 \le m$. -/
@[simp, grind =]
theorem coeffD_two_mul_sub_two {m : ℕ} (hm : 1 ≤ m) :
    coeffD m (2 * (m : ℤ) - 2) = 1 := by
  rcases eq_or_lt_of_le hm with rfl | h2
  · simp
  · rw [coeffD_of_mem_right (by omega) (le_refl _)]
    omega

/-- Right-piece shift formula $D_m(j + m) = m - 1 - j$ for $0 \le j \le m - 2$. -/
theorem coeffD_add_self {m : ℕ} {j : ℤ} (hj0 : 0 ≤ j) (hjm : j ≤ (m : ℤ) - 2) :
    coeffD m (j + m) = (m : ℤ) - 1 - j := by
  rw [coeffD_of_mem_right (by omega) (by omega)]
  ring

/-- Nonnegativity of `coeffD` everywhere on $\mathbb{N} \times \mathbb{Z}$. -/
theorem coeffD_nonneg (m : ℕ) (β : ℤ) : 0 ≤ coeffD m β := by
  rw [coeffD_def]
  split_ifs with h1 h2 <;> omega

/-- Upper bound $D_m(\beta) \le m$ for all $m \in \mathbb{N}$ and $\beta \in \mathbb{Z}$. -/
theorem coeffD_le (m : ℕ) (β : ℤ) : coeffD m β ≤ m := by
  rw [coeffD_def]
  split_ifs with h1 h2 <;> omega

/-- Exact support characterization: $D_m(\beta) \neq 0 \iff 0 \le \beta \le 2m - 2$. -/
theorem coeffD_ne_zero_iff (m : ℕ) (β : ℤ) :
    coeffD m β ≠ 0 ↔ 0 ≤ β ∧ β ≤ 2 * (m : ℤ) - 2 := by
  rw [coeffD_def]
  split_ifs with h1 h2 <;> omega

/-- Strict positivity characterization: $0 < D_m(\beta) \iff 0 \le \beta \le 2m - 2$. -/
theorem coeffD_pos_iff (m : ℕ) (β : ℤ) :
    0 < coeffD m β ↔ 0 ≤ β ∧ β ≤ 2 * (m : ℤ) - 2 := by
  have hnn := coeffD_nonneg m β
  have hne := coeffD_ne_zero_iff m β
  omega

/-- Unique peak characterization for $1 \le m$: $D_m(\beta) = m \iff \beta = m - 1$. -/
theorem coeffD_eq_self_iff {m : ℕ} (hm : 1 ≤ m) (β : ℤ) :
    coeffD m β = m ↔ β = (m : ℤ) - 1 := by
  rw [coeffD_def]
  split_ifs with h1 h2 <;> omega

/-- Palindromic reflection symmetry $D_m(2m - 2 - \beta) = D_m(\beta)$ for all $m \in \mathbb{N}$
and $\beta \in \mathbb{Z}$. -/
theorem coeffD_symm (m : ℕ) (β : ℤ) : coeffD m (2 * (m : ℤ) - 2 - β) = coeffD m β := by
  rw [coeffD_def, coeffD_def]
  split_ifs <;> omega

private lemma coeff_sum_range_X_pow {R : Type*} [Ring R] (m i : ℕ) :
    (∑ k ∈ Finset.range m, (Polynomial.X : Polynomial R) ^ k).coeff i =
      if i < m then 1 else 0 := by
  rw [Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_X_pow]
  split_ifs with hi
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      simp [hki.symm]
    · intro hi'
      exact absurd (Finset.mem_range.mpr hi) hi'
  · exact Finset.sum_eq_zero fun k hk ↦
      ite_eq_right_iff.mpr fun h ↦ False.elim (hi (h ▸ Finset.mem_range.mp hk))

private lemma card_filter_antidiagonal_lt (m β : ℕ) :
    (((Finset.antidiagonal β).filter fun x ↦ x.1 < m ∧ x.2 < m).card : ℤ) = coeffD m β := by
  have hcard :
      ((Finset.antidiagonal β).filter fun x ↦ x.1 < m ∧ x.2 < m).card =
        ((Finset.range (β + 1)).filter fun i ↦ i < m ∧ β - i < m).card := by
    refine Finset.card_nbij (·.1) (fun x hx ↦ ?_) (fun x hx y hy hxy ↦ ?_) (fun i hi ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal,
        Finset.mem_range] at hx ⊢
      exact ⟨by omega, hx.2.1, by omega⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_antidiagonal] at hx hy
      dsimp only at hxy
      exact Prod.ext hxy (by omega)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi
      exact ⟨(i, β - i), Finset.mem_coe.mpr (Finset.mem_filter.mpr
        ⟨Finset.mem_antidiagonal.mpr (by omega), hi.2.1, hi.2.2⟩), rfl⟩
  rw [hcard]
  cases m with
  | zero => simp
  | succ k =>
    by_cases h1 : β ≤ k
    · have hflt : (Finset.range (β + 1)).filter (fun i ↦ i < k + 1 ∧ β - i < k + 1) =
          Finset.range (β + 1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        omega
      rw [hflt, Finset.card_range, coeffD_of_mem_left (by omega) (by omega)]
      omega
    · by_cases h2 : β ≤ 2 * k
      · have hflt : (Finset.range (β + 1)).filter (fun i ↦ i < k + 1 ∧ β - i < k + 1) =
            Finset.Icc (β - k) k := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
          omega
        rw [hflt, Nat.card_Icc, coeffD_of_mem_right (by omega) (by omega)]
        omega
      · have hflt : (Finset.range (β + 1)).filter (fun i ↦ i < k + 1 ∧ β - i < k + 1) = ∅ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
          omega
        rw [hflt, Finset.card_empty, coeffD_of_two_mul_sub_two_lt (by omega)]
        rfl

/-- Generating-function identity $(\sum_{k=0}^{m-1} X^k)^2 =
\sum_{\beta=0}^{2m-2} D_m(\beta) X^\beta$ over any ring $R$. -/
theorem sum_range_sq_eq_sum_coeffD {R : Type*} [Ring R] (m : ℕ) :
    (∑ k ∈ Finset.range m, (Polynomial.X : Polynomial R) ^ k) ^ 2 =
      ∑ β ∈ Finset.range (2 * m - 1), Polynomial.C (coeffD m β : R) * Polynomial.X ^ β := by
  ext β
  rw [sq, Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  have hlhs :
      ∑ x ∈ Finset.antidiagonal β,
        (∑ k ∈ Finset.range m, (Polynomial.X : Polynomial R) ^ k).coeff x.1 *
          (∑ k ∈ Finset.range m, (Polynomial.X : Polynomial R) ^ k).coeff x.2 =
        (((Finset.antidiagonal β).filter fun x ↦ x.1 < m ∧ x.2 < m).card : R) := by
    simp_rw [coeff_sum_range_X_pow]
    have hite : ∀ x : ℕ × ℕ,
        (if x.1 < m then (1 : R) else 0) * (if x.2 < m then (1 : R) else 0) =
          if x.1 < m ∧ x.2 < m then 1 else 0 := by
      intro x
      by_cases h1 : x.1 < m <;> by_cases h2 : x.2 < m <;> simp [h1, h2]
    simp_rw [hite, Finset.sum_boole]
  have hrhs :
      ∑ j ∈ Finset.range (2 * m - 1),
        (Polynomial.C (coeffD m j : R) * Polynomial.X ^ j).coeff β =
        (coeffD m β : R) := by
    simp only [Polynomial.coeff_C_mul_X_pow]
    by_cases hβ : β < 2 * m - 1
    · rw [Finset.sum_eq_single β]
      · simp
      · intro j _ hjβ
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hjβ h.symm)
      · intro hβ'
        exact absurd (Finset.mem_range.mpr hβ) hβ'
    · rw [Finset.sum_eq_zero]
      · cases m with
        | zero => simp
        | succ k =>
          rw [coeffD_of_two_mul_sub_two_lt (by omega), Int.cast_zero]
      · intro j hj
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hβ (h ▸ Finset.mem_range.mp hj))
  rw [hlhs, hrhs]
  have hcast := congrArg (Int.cast : ℤ → R) (card_filter_antidiagonal_lt m β)
  simpa using hcast

end CoeffD

/-! ### 2. Paired Exponent `kappaPair` and Coefficient `coeffC` -/

section KappaPairAndCoeffC

/-- Paired exponent $\kappa(\beta_1, \beta_2) = m\beta_2 + n\beta_1 + m + n - 1 - 2mn$. -/
def kappaPair (m n : ℕ) (β₁ β₂ : ℤ) : ℤ :=
  (m : ℤ) * β₂ + n * β₁ + m + n - 1 - 2 * m * n

/-- Definitional unfolding lemma for `kappaPair`. -/
theorem kappaPair_def (m n : ℕ) (β₁ β₂ : ℤ) :
    kappaPair m n β₁ β₂ = (m : ℤ) * β₂ + n * β₁ + m + n - 1 - 2 * m * n := rfl

/-- Peak identity $\kappa(m - 1, n) = m - 1$ for all $m, n \in \mathbb{N}$. -/
@[simp, grind =]
theorem kappaPair_peak (m n : ℕ) : kappaPair m n ((m : ℤ) - 1) n = (m : ℤ) - 1 := by
  rw [kappaPair_def]
  ring

/-- Translation invariance $\kappa(\beta_1 + m, \beta_2 - n) = \kappa(\beta_1, \beta_2)$. -/
theorem kappaPair_add_self_sub (m n : ℕ) (β₁ β₂ : ℤ) :
    kappaPair m n (β₁ + m) (β₂ - n) = kappaPair m n β₁ β₂ := by
  rw [kappaPair_def, kappaPair_def]
  ring

/-- Reflection symmetry $\kappa(2m - 2 - \beta_1, 2n - \beta_2) =
2m - 2 - \kappa(\beta_1, \beta_2)$. -/
theorem kappaPair_symm (m n : ℕ) (β₁ β₂ : ℤ) :
    kappaPair m n (2 * (m : ℤ) - 2 - β₁) (2 * (n : ℤ) - β₂) =
      2 * (m : ℤ) - 2 - kappaPair m n β₁ β₂ := by
  rw [kappaPair_def, kappaPair_def]
  ring

/-- Numerator coefficient $C(\beta_1, \beta_2) = D_m(\beta_1) D_m(\kappa(\beta_1, \beta_2))$. -/
def coeffC (m n : ℕ) (β₁ β₂ : ℤ) : ℤ :=
  coeffD m β₁ * coeffD m (kappaPair m n β₁ β₂)

/-- Definitional unfolding lemma for `coeffC`. -/
theorem coeffC_def (m n : ℕ) (β₁ β₂ : ℤ) :
    coeffC m n β₁ β₂ = coeffD m β₁ * coeffD m (kappaPair m n β₁ β₂) := rfl

/-- Base case $C(0, \dots) = 0$ when $m = 0$. -/
@[simp, grind =]
theorem coeffC_zero_left (n : ℕ) (β₁ β₂ : ℤ) : coeffC 0 n β₁ β₂ = 0 := by
  simp [coeffC_def]

/-- Vanishing of $C(\beta_1, \beta_2)$ for negative $\beta_1$. -/
@[simp, grind =]
theorem coeffC_of_lt_zero_left {m n : ℕ} {β₁ β₂ : ℤ} (h : β₁ < 0) : coeffC m n β₁ β₂ = 0 := by
  simp [coeffC_def, h]

/-- Vanishing of $C(\beta_1, \beta_2)$ for $\beta_1 > 2m - 2$. -/
@[simp, grind =]
theorem coeffC_of_two_mul_sub_two_lt_left {m n : ℕ} {β₁ β₂ : ℤ} (h : 2 * (m : ℤ) - 2 < β₁) :
    coeffC m n β₁ β₂ = 0 := by
  simp [coeffC_def, h]

/-- Peak coefficient value $C(m - 1, n) = m^2$ for all $m, n \in \mathbb{N}$. -/
@[simp, grind =]
theorem coeffC_peak (m n : ℕ) : coeffC m n ((m : ℤ) - 1) n = (m : ℤ) ^ 2 := by
  simp [coeffC_def, sq]

/-- Nonnegativity of `coeffC` everywhere. -/
theorem coeffC_nonneg (m n : ℕ) (β₁ β₂ : ℤ) : 0 ≤ coeffC m n β₁ β₂ := by
  rw [coeffC_def]
  exact mul_nonneg (coeffD_nonneg m β₁) (coeffD_nonneg m (kappaPair m n β₁ β₂))

/-- Characterization of nonzero paired coefficients: $C(\beta_1, \beta_2) \neq 0$
if and only if $0 \le \beta_1 \le 2m - 2$ and $0 \le \kappa(\beta_1, \beta_2) \le 2m - 2$. -/
theorem coeffC_ne_zero_iff (m n : ℕ) (β₁ β₂ : ℤ) :
    coeffC m n β₁ β₂ ≠ 0 ↔
      (0 ≤ β₁ ∧ β₁ ≤ 2 * (m : ℤ) - 2) ∧
        (0 ≤ kappaPair m n β₁ β₂ ∧ kappaPair m n β₁ β₂ ≤ 2 * (m : ℤ) - 2) := by
  rw [coeffC_def, mul_ne_zero_iff, coeffD_ne_zero_iff, coeffD_ne_zero_iff]

/-- Strict positivity characterization of `coeffC`. -/
theorem coeffC_pos_iff (m n : ℕ) (β₁ β₂ : ℤ) :
    0 < coeffC m n β₁ β₂ ↔
      (0 ≤ β₁ ∧ β₁ ≤ 2 * (m : ℤ) - 2) ∧
        (0 ≤ kappaPair m n β₁ β₂ ∧ kappaPair m n β₁ β₂ ≤ 2 * (m : ℤ) - 2) := by
  have hnn := coeffC_nonneg m n β₁ β₂
  have hne := coeffC_ne_zero_iff m n β₁ β₂
  omega

/-- Coefficient reflection symmetry $C(2m - 2 - \beta_1, 2n - \beta_2) = C(\beta_1, \beta_2)$. -/
theorem coeffC_symm (m n : ℕ) (β₁ β₂ : ℤ) :
    coeffC m n (2 * (m : ℤ) - 2 - β₁) (2 * (n : ℤ) - β₂) = coeffC m n β₁ β₂ := by
  rw [coeffC_def, coeffC_def, coeffD_symm, kappaPair_symm, coeffD_symm]

/-- Rectangular support bound: if $C(\beta_1, \beta_2) \neq 0$, then
$0 \le \beta_1 \le 2m - 2$ and $0 \le \beta_2 \le 2n$. -/
theorem coeffC_ne_zero_bounds {m n : ℕ} {β₁ β₂ : ℤ} (h : coeffC m n β₁ β₂ ≠ 0) :
    0 ≤ β₁ ∧ β₁ ≤ 2 * (m : ℤ) - 2 ∧ 0 ≤ β₂ ∧ β₂ ≤ 2 * (n : ℤ) := by
  rcases (coeffC_ne_zero_iff m n β₁ β₂).mp h with ⟨⟨hβ10, hβ1m⟩, ⟨hk0, hkm⟩⟩
  have hm_pos : (0 : ℤ) < m := by omega
  have hk_eq : (m : ℤ) * β₂ = kappaPair m n β₁ β₂ - n * β₁ - m - n + 1 + 2 * m * n := by
    rw [kappaPair_def]
    ring
  have hlow : -(m : ℤ) < (m : ℤ) * β₂ := by
    have hmul : (n : ℤ) * β₁ ≤ (n : ℤ) * (2 * (m : ℤ) - 2) :=
      Int.mul_le_mul_of_nonneg_left hβ1m (by positivity)
    linarith
  have hhigh : (m : ℤ) * β₂ < (m : ℤ) * (2 * (n : ℤ) + 1) := by
    have hmul : 0 ≤ (n : ℤ) * β₁ := Int.mul_nonneg (by positivity) hβ10
    linarith
  have hβ2_low : -1 < β₂ := by nlinarith
  have hβ2_high : β₂ < 2 * (n : ℤ) + 1 := by nlinarith
  omega

end KappaPairAndCoeffC

/-! ### 3. Ceiling Function `ceilL`, Indices `kappaIdx`, `tildeKappaIdx`, and Exponent `expE` -/

section CeilingAndIndices

/-- Modular ceiling index $L(j) = \lceil (1 + n(j + 1)) / m \rceil$. -/
def ceilL (m n : ℕ) (j : ℤ) : ℤ :=
  Int.ceil ((1 + (n : ℚ) * (j + 1)) / (m : ℚ))

/-- Definitional unfolding lemma for `ceilL`. -/
theorem ceilL_def (m n : ℕ) (j : ℤ) :
    ceilL m n j = Int.ceil ((1 + (n : ℚ) * (j + 1)) / (m : ℚ)) := rfl

/-- Galois characterization of `ceilL m n j ≤ k` for `0 < m`. -/
theorem ceilL_le_iff {m : ℕ} (hm : 0 < m) (n : ℕ) (j k : ℤ) :
    ceilL m n j ≤ k ↔ 1 + (n : ℤ) * (j + 1) ≤ (m : ℤ) * k := by
  have hmQ : (0 : ℚ) < m := Nat.cast_pos.mpr hm
  rw [ceilL_def, Int.ceil_le, div_le_iff₀ hmQ]
  norm_cast
  simp only [mul_comm]

/-- Strict lower-bound characterization `k < ceilL m n j` for `0 < m`. -/
theorem lt_ceilL_iff {m : ℕ} (hm : 0 < m) (n : ℕ) (j k : ℤ) :
    k < ceilL m n j ↔ (m : ℤ) * k < 1 + (n : ℤ) * (j + 1) := by
  rw [← not_le, ← not_le, ceilL_le_iff hm]

/-- Fundamental upper inequality $1 + n(j + 1) \le m L(j)$ for `0 < m`. -/
theorem le_mul_ceilL {m : ℕ} (hm : 0 < m) (n : ℕ) (j : ℤ) :
    1 + (n : ℤ) * (j + 1) ≤ (m : ℤ) * ceilL m n j :=
  (ceilL_le_iff hm n j (ceilL m n j)).mp le_rfl

/-- Fundamental strict lower inequality $m (L(j) - 1) < 1 + n(j + 1)$ for `0 < m`. -/
theorem mul_ceilL_sub_one_lt {m : ℕ} (hm : 0 < m) (n : ℕ) (j : ℤ) :
    (m : ℤ) * (ceilL m n j - 1) < 1 + (n : ℤ) * (j + 1) :=
  (lt_ceilL_iff hm n j (ceilL m n j - 1)).mp (sub_one_lt _)

/-- Exact Euclidean division formula $L(j) = (1 + n(j + 1) + m - 1) / m$ for `0 < m`, valid for
all $j \in \mathbb{Z}$. -/
theorem ceilL_eq_ediv {m : ℕ} (hm : 0 < m) (n : ℕ) (j : ℤ) :
    ceilL m n j = (1 + (n : ℤ) * (j + 1) + m - 1) / (m : ℤ) := by
  have hmZ : (0 : ℤ) < m := Int.natCast_pos.mpr hm
  refine eq_of_forall_ge_iff fun k ↦ ?_
  rw [ceilL_le_iff hm]
  constructor
  · intro h
    by_contra hlt
    have hk1 : k + 1 ≤ (1 + (n : ℤ) * (j + 1) + m - 1) / (m : ℤ) := by omega
    rw [Int.le_ediv_iff_mul_le hmZ] at hk1
    nlinarith
  · intro h
    have hlt : ¬ (k + 1 ≤ (1 + (n : ℤ) * (j + 1) + m - 1) / (m : ℤ)) := by omega
    rw [Int.le_ediv_iff_mul_le hmZ] at hlt
    nlinarith

/-- Modular index $\kappa(j) = m + n - 1 + nj - m L(j)$. -/
def kappaIdx (m n : ℕ) (j : ℤ) : ℤ :=
  (m : ℤ) + n - 1 + n * j - m * ceilL m n j

/-- Definitional unfolding lemma for `kappaIdx`. -/
theorem kappaIdx_def (m n : ℕ) (j : ℤ) :
    kappaIdx m n j = (m : ℤ) + n - 1 + n * j - m * ceilL m n j := rfl

/-- Shifted modular index $\tilde{\kappa}(j) = 2m + n - 1 + nj - m L(j)$. -/
def tildeKappaIdx (m n : ℕ) (j : ℤ) : ℤ :=
  2 * (m : ℤ) + n - 1 + n * j - m * ceilL m n j

/-- Definitional unfolding lemma for `tildeKappaIdx`. -/
theorem tildeKappaIdx_def (m n : ℕ) (j : ℤ) :
    tildeKappaIdx m n j = 2 * (m : ℤ) + n - 1 + n * j - m * ceilL m n j := rfl

/-- Relation $\tilde{\kappa}(j) = \kappa(j) + m$. -/
theorem tildeKappaIdx_eq_kappaIdx_add (m n : ℕ) (j : ℤ) :
    tildeKappaIdx m n j = kappaIdx m n j + m := by
  rw [tildeKappaIdx_def, kappaIdx_def]
  ring

/-- Diagonal polynomial exponent $E(j) = j - L(j) + 1$. -/
def expE (m n : ℕ) (j : ℤ) : ℤ :=
  j - ceilL m n j + 1

/-- Definitional unfolding lemma for `expE`. -/
theorem expE_def (m n : ℕ) (j : ℤ) : expE m n j = j - ceilL m n j + 1 := rfl

/-- Evaluation $\kappa(j, 2n - L(j)) = \kappa(j)$. -/
theorem kappaPair_sub_ceilL (m n : ℕ) (j : ℤ) :
    kappaPair m n j (2 * (n : ℤ) - ceilL m n j) = kappaIdx m n j := by
  rw [kappaPair_def, kappaIdx_def]
  ring

/-- Evaluation $\kappa(j, 2n + 1 - L(j)) = \tilde{\kappa}(j)$. -/
theorem kappaPair_add_one_sub_ceilL (m n : ℕ) (j : ℤ) :
    kappaPair m n j (2 * (n : ℤ) + 1 - ceilL m n j) = tildeKappaIdx m n j := by
  rw [kappaPair_def, tildeKappaIdx_def]
  ring

/-- Periodicity of $L$: $L(j + m) = L(j) + n$ for `0 < m`. -/
theorem ceilL_add_self {m : ℕ} (hm : 0 < m) (n : ℕ) (j : ℤ) :
    ceilL m n (j + m) = ceilL m n j + n := by
  refine eq_of_forall_ge_iff fun k ↦ ?_
  rw [ceilL_le_iff hm, show (ceilL m n j + ↑n ≤ k) ↔ ceilL m n j ≤ k - ↑n from by omega,
    ceilL_le_iff hm]
  have hn_mul : (n : ℤ) * (j + m + 1) = (n : ℤ) * (j + 1) + (n : ℤ) * m := by ring
  have hm_mul : (m : ℤ) * (k - n) = (m : ℤ) * k - (n : ℤ) * m := by ring
  omega

/-- Periodicity of $\kappa$: $\kappa(j + m) = \kappa(j)$ for `0 < m`. -/
theorem kappaIdx_add_self {m : ℕ} (hm : 0 < m) (n : ℕ) (j : ℤ) :
    kappaIdx m n (j + m) = kappaIdx m n j := by
  rw [kappaIdx_def, kappaIdx_def, ceilL_add_self hm]
  ring

/-- Periodicity of $\tilde{\kappa}$: $\tilde{\kappa}(j + m) = \tilde{\kappa}(j)$ for `0 < m`. -/
theorem tildeKappaIdx_add_self {m : ℕ} (hm : 0 < m) (n : ℕ) (j : ℤ) :
    tildeKappaIdx m n (j + m) = tildeKappaIdx m n j := by
  rw [tildeKappaIdx_eq_kappaIdx_add, tildeKappaIdx_eq_kappaIdx_add, kappaIdx_add_self hm]

private lemma not_dvd_succ_of_mem_Icc_left {m : ℕ} {j : ℤ}
    (hj0 : 0 ≤ j) (hjm : j ≤ (m : ℤ) - 2) : ¬ ((m : ℤ) ∣ j + 1) := by
  intro hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hk_pos : 0 < k := by nlinarith
  have hk_lt : k < 1 := by nlinarith
  omega

private lemma not_dvd_succ_of_mem_Icc_right {m : ℕ} {j : ℤ}
    (hjm : (m : ℤ) ≤ j) (hj2 : j ≤ 2 * (m : ℤ) - 2) : ¬ ((m : ℤ) ∣ j + 1) := by
  intro hdvd
  obtain ⟨k, hk⟩ := hdvd
  have hk_gt : 1 < k := by nlinarith
  have hk_lt : k < 2 := by nlinarith
  omega

private lemma dvd_of_coprime_dvd_mul {m n : ℕ} (hcop : Nat.Coprime m n) {x : ℤ}
    (hdvd : (m : ℤ) ∣ (n : ℤ) * x) : (m : ℤ) ∣ x := by
  have hgcd : Int.gcd (m : ℤ) (n : ℤ) = 1 := by
    rw [Int.gcd_def, Int.natAbs_natCast, Int.natAbs_natCast]
    exact hcop
  exact Int.dvd_of_dvd_mul_right_of_gcd_one hdvd hgcd

private lemma not_dvd_mul_succ {m n : ℕ} (hcop : Nat.Coprime m n) {j : ℤ}
    (hnd : ¬ ((m : ℤ) ∣ j + 1)) : ¬ ((m : ℤ) ∣ (n : ℤ) * (j + 1)) :=
  fun hdvd ↦ hnd (dvd_of_coprime_dvd_mul hcop hdvd)

/-- Reflection identity for $L$: for coprime $m, n$ with $0 < m$ and $0 \le j \le m - 2$,
$L(j) + L(m - 2 - j) = n + 1$. -/
theorem ceilL_add_symm {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n)
    {j : ℤ} (hj0 : 0 ≤ j) (hjm : j ≤ (m : ℤ) - 2) :
    ceilL m n j + ceilL m n ((m : ℤ) - 2 - j) = n + 1 := by
  have hshift : (m : ℤ) - 2 - j = (-2 - j) + m := by ring
  rw [hshift, ceilL_add_self hm]
  suffices hsum : ceilL m n j + ceilL m n (-2 - j) = 1 by omega
  have ha := le_mul_ceilL hm n j
  have hb := le_mul_ceilL hm n (-2 - j)
  have ha_lt := mul_ceilL_sub_one_lt hm n j
  have hb_lt := mul_ceilL_sub_one_lt hm n (-2 - j)
  have hnd : ¬ ((m : ℤ) ∣ (n : ℤ) * (j + 1)) :=
    not_dvd_mul_succ hcop (not_dvd_succ_of_mem_Icc_left hj0 hjm)
  have ha_ne : (m : ℤ) * (ceilL m n j - 1) ≠ (n : ℤ) * (j + 1) := by
    intro heq
    exact hnd ⟨ceilL m n j - 1, heq.symm⟩
  have hlow : 1 ≤ ceilL m n j + ceilL m n (-2 - j) := by
    have hmul : 2 ≤ (m : ℤ) * (ceilL m n j + ceilL m n (-2 - j)) := by linarith
    nlinarith
  have hhigh : ceilL m n j + ceilL m n (-2 - j) ≤ 1 := by
    have ha_strict : (m : ℤ) * (ceilL m n j - 1) < (n : ℤ) * (j + 1) := by omega
    have hmul : (m : ℤ) * (ceilL m n j + ceilL m n (-2 - j) - 2) < 0 := by linarith
    nlinarith
  omega

/-- Reflection identity for $\kappa$: for coprime $m, n$ with $0 < m$ and $0 \le j \le m - 2$,
$\kappa(j) + \kappa(m - 2 - j) = m - 2$. -/
theorem kappaIdx_add_symm {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n)
    {j : ℤ} (hj0 : 0 ≤ j) (hjm : j ≤ (m : ℤ) - 2) :
    kappaIdx m n j + kappaIdx m n ((m : ℤ) - 2 - j) = (m : ℤ) - 2 := by
  have hL := ceilL_add_symm hm hcop hj0 hjm
  rw [kappaIdx_def, kappaIdx_def]
  have hmul : (m : ℤ) * ceilL m n j + (m : ℤ) * ceilL m n ((m : ℤ) - 2 - j) =
      (m : ℤ) * (n + 1) := by
    calc
      (m : ℤ) * ceilL m n j + (m : ℤ) * ceilL m n ((m : ℤ) - 2 - j)
          = (m : ℤ) * (ceilL m n j + ceilL m n ((m : ℤ) - 2 - j)) := by ring
      _ = (m : ℤ) * (n + 1) := by rw [hL]
  linarith

/-- Initial value $L(0) = 1$ whenever $n < m$. -/
theorem ceilL_zero {m n : ℕ} (hmn : n < m) : ceilL m n 0 = 1 := by
  have hm : 0 < m := (Nat.zero_le n).trans_lt hmn
  refine le_antisymm ?_ ?_
  · rw [ceilL_le_iff hm]
    omega
  · by_contra hlt
    have hle : ceilL m n 0 ≤ 0 := by omega
    rw [ceilL_le_iff hm] at hle
    omega

/-- Endpoint value $L(m - 2) = n$ whenever $0 < n < m$. -/
theorem ceilL_sub_two {m n : ℕ} (hn : 0 < n) (hmn : n < m) :
    ceilL m n ((m : ℤ) - 2) = n := by
  have hm : 0 < m := hn.trans hmn
  refine le_antisymm ?_ ?_
  · rw [ceilL_le_iff hm]
    nlinarith
  · by_contra hlt
    have hle : ceilL m n ((m : ℤ) - 2) ≤ n - 1 := by omega
    rw [ceilL_le_iff hm] at hle
    nlinarith

/-- Monotonicity of $L(j)$ in $j \in \mathbb{Z}$. -/
theorem ceilL_mono (m n : ℕ) : Monotone (ceilL m n) := by
  intro j₁ j₂ hj
  rw [ceilL_def, ceilL_def]
  refine Int.ceil_mono ?_
  gcongr

/-- Unit-step increment bound $L(j + 1) \le L(j) + 1$ for $0 < m$ and $n \le m$. -/
theorem ceilL_add_one_le {m n : ℕ} (hm : 0 < m) (hnm : n ≤ m) (j : ℤ) :
    ceilL m n (j + 1) ≤ ceilL m n j + 1 := by
  rw [ceilL_le_iff hm]
  have h := le_mul_ceilL hm n j
  have hnmZ : (n : ℤ) ≤ m := Int.ofNat_le.mpr hnm
  linarith

/-- One-step monotonicity $E(j) \le E(j + 1)$ for $0 < m$ and $n \le m$. -/
theorem expE_mono {m n : ℕ} (hm : 0 < m) (hnm : n ≤ m) (j : ℤ) :
    expE m n j ≤ expE m n (j + 1) := by
  rw [expE_def, expE_def]
  have hstep := ceilL_add_one_le hm hnm j
  omega

/-- Global monotonicity of $E(j)$ on $\mathbb{Z}$ for $0 < m$ and $n \le m$. -/
theorem expE_monotone {m n : ℕ} (hm : 0 < m) (hnm : n ≤ m) : Monotone (expE m n) := by
  intro a b hab
  have ⟨k, hk⟩ : ∃ k : ℕ, b = a + k := ⟨(b - a).toNat, by omega⟩
  rw [hk]
  clear hab hk b
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := expE_mono hm hnm (a + k)
    have hadd : a + ↑(k + 1) = a + ↑k + 1 := by omega
    rw [hadd]
    exact ih.trans hstep

/-- Initial exponent value $E(0) = 0$ whenever $n < m$. -/
theorem expE_zero {m n : ℕ} (hmn : n < m) : expE m n 0 = 0 := by
  rw [expE_def, ceilL_zero hmn]
  omega

/-- Nonnegativity $0 \le E(j)$ for $n < m$ and $0 \le j$. -/
theorem expE_nonneg {m n : ℕ} (hmn : n < m) {j : ℤ} (hj : 0 ≤ j) : 0 ≤ expE m n j := by
  have hm : 0 < m := (Nat.zero_le n).trans_lt hmn
  calc
    0 = expE m n 0 := (expE_zero hmn).symm
    _ ≤ expE m n j := expE_monotone hm hmn.le hj

/-- Upper bound $E(j) \le m - n - 1$ for $0 < n < m$ and $j \le m - 2$. -/
theorem expE_le_of_le {m n : ℕ} (hn : 0 < n) (hmn : n < m) {j : ℤ} (hj : j ≤ (m : ℤ) - 2) :
    expE m n j ≤ (m : ℤ) - n - 1 := by
  have hm : 0 < m := hn.trans hmn
  calc
    expE m n j ≤ expE m n ((m : ℤ) - 2) := expE_monotone hm hmn.le hj
    _ = (m : ℤ) - n - 1 := by
      rw [expE_def, ceilL_sub_two hn hmn]
      ring

/-- Reflection identity $E(m - 2 - j) = m - n - 1 - E(j)$ for coprime $m, n$ with $0 < m$ and
$0 \le j \le m - 2$. -/
theorem expE_add_symm {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n)
    {j : ℤ} (hj0 : 0 ≤ j) (hjm : j ≤ (m : ℤ) - 2) :
    expE m n j + expE m n ((m : ℤ) - 2 - j) = (m : ℤ) - n - 1 := by
  rw [expE_def, expE_def]
  have hL := ceilL_add_symm hm hcop hj0 hjm
  omega

end CeilingAndIndices

/-! ### 4. Effective Coefficient Classification and `4m - 3` Support Count -/

section EffectiveCoefficients

/-- Peak left-coordinate implication: if $C(m - 1, \beta_2) \neq 0$, then $\beta_2 = n$. -/
theorem eq_of_coeffC_peak_left {m n : ℕ} {β₂ : ℤ}
    (h : coeffC m n ((m : ℤ) - 1) β₂ ≠ 0) : β₂ = n := by
  rcases (coeffC_ne_zero_iff m n ((m : ℤ) - 1) β₂).mp h with ⟨⟨hm1, _⟩, ⟨hk0, hkm⟩⟩
  have hm_pos : (0 : ℤ) < m := by omega
  have hk : kappaPair m n ((m : ℤ) - 1) β₂ = (m : ℤ) * (β₂ - n) + ((m : ℤ) - 1) := by
    rw [kappaPair_def]
    ring
  rw [hk] at hk0 hkm
  have hlow : -1 < β₂ - n := by nlinarith
  have hhigh : β₂ - n < 1 := by nlinarith
  omega

/-- Peak left-coordinate equivalence for `1 ≤ m`: $C(m - 1, \beta_2) \neq 0 \iff \beta_2 = n$. -/
theorem coeffC_peak_left_ne_zero_iff {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (β₂ : ℤ) :
    coeffC m n ((m : ℤ) - 1) β₂ ≠ 0 ↔ β₂ = n := by
  refine ⟨eq_of_coeffC_peak_left, ?_⟩
  rintro rfl
  rw [coeffC_peak]
  positivity

/-- Peak paired-value implication: if $C(\beta_1, \beta_2) \neq 0$ and
$\kappa(\beta_1, \beta_2) = m - 1$ for coprime $m, n$, then $\beta_1 = m - 1$ and $\beta_2 = n$. -/
theorem eq_peak_of_kappaPair_eq {m n : ℕ} (hcop : Nat.Coprime m n) {β₁ β₂ : ℤ}
    (hc : coeffC m n β₁ β₂ ≠ 0) (hk : kappaPair m n β₁ β₂ = (m : ℤ) - 1) :
    β₁ = (m : ℤ) - 1 ∧ β₂ = n := by
  rcases (coeffC_ne_zero_iff m n β₁ β₂).mp hc with ⟨⟨hβ10, hβ1m⟩, _⟩
  have hm_pos : (0 : ℤ) < m := by omega
  have hid : (m : ℤ) * (2 * (n : ℤ) - β₂) = (n : ℤ) * (β₁ + 1) := by
    rw [kappaPair_def] at hk
    linarith
  have hdvd : (m : ℤ) ∣ (n : ℤ) * (β₁ + 1) := ⟨2 * (n : ℤ) - β₂, hid.symm⟩
  obtain ⟨k, hk1⟩ := dvd_of_coprime_dvd_mul hcop hdvd
  have hk_pos : 0 < k := by nlinarith
  have hk_lt : k < 2 := by nlinarith
  have hk_eq : k = 1 := by omega
  subst hk_eq
  have hβ1 : β₁ = (m : ℤ) - 1 := by omega
  subst hβ1
  exact ⟨rfl, eq_of_coeffC_peak_left hc⟩

/-- Peak paired-value equivalence for `1 ≤ m` and coprime `m, n`. -/
theorem coeffC_ne_zero_and_kappaPair_eq_peak_iff {m n : ℕ} (hm : 1 ≤ m)
    (hcop : Nat.Coprime m n) (β₁ β₂ : ℤ) :
    coeffC m n β₁ β₂ ≠ 0 ∧ kappaPair m n β₁ β₂ = (m : ℤ) - 1 ↔
      β₁ = (m : ℤ) - 1 ∧ β₂ = n := by
  refine ⟨fun ⟨hc, hk⟩ ↦ eq_peak_of_kappaPair_eq hcop hc hk, ?_⟩
  rintro ⟨rfl, rfl⟩
  refine ⟨?_, kappaPair_peak m n⟩
  rw [coeffC_peak]
  positivity

private lemma kappaIdx_mem_Icc_of_not_dvd {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n)
    {j : ℤ} (hnd : ¬ ((m : ℤ) ∣ j + 1)) :
    kappaIdx m n j ∈ Set.Icc 0 ((m : ℤ) - 2) := by
  have ha := le_mul_ceilL hm n j
  have ha_lt := mul_ceilL_sub_one_lt hm n j
  have hndmul : ¬ ((m : ℤ) ∣ (n : ℤ) * (j + 1)) := not_dvd_mul_succ hcop hnd
  have hne : (m : ℤ) * (ceilL m n j - 1) ≠ (n : ℤ) * (j + 1) := fun heq ↦
    hndmul ⟨ceilL m n j - 1, heq.symm⟩
  have hstrict : (m : ℤ) * (ceilL m n j - 1) < (n : ℤ) * (j + 1) := by omega
  rw [Set.mem_Icc, kappaIdx_def]
  constructor <;> linarith

private lemma kappaPair_mem_Icc_left_iff_of_not_dvd {m n : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime m n) {j : ℤ} (hnd : ¬ ((m : ℤ) ∣ j + 1)) (β₂ : ℤ) :
    kappaPair m n j β₂ ∈ Set.Icc 0 ((m : ℤ) - 2) ↔ β₂ = 2 * (n : ℤ) - ceilL m n j := by
  have hκ := kappaIdx_mem_Icc_of_not_dvd hm hcop hnd
  rw [Set.mem_Icc] at hκ ⊢
  have hid : kappaPair m n j β₂ =
      kappaIdx m n j + (m : ℤ) * (β₂ - (2 * (n : ℤ) - ceilL m n j)) := by
    rw [kappaPair_def, kappaIdx_def]
    ring
  rw [hid]
  constructor
  · intro ⟨h0, h2⟩
    have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm
    have hlow : -(m : ℤ) < (m : ℤ) * (β₂ - (2 * (n : ℤ) - ceilL m n j)) := by linarith
    have hhigh : (m : ℤ) * (β₂ - (2 * (n : ℤ) - ceilL m n j)) < m := by linarith
    have hd1 : -1 < β₂ - (2 * (n : ℤ) - ceilL m n j) := by nlinarith
    have hd2 : β₂ - (2 * (n : ℤ) - ceilL m n j) < 1 := by nlinarith
    omega
  · rintro rfl
    simpa using hκ

private lemma kappaPair_mem_Icc_right_iff_of_not_dvd {m n : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime m n) {j : ℤ} (hnd : ¬ ((m : ℤ) ∣ j + 1)) (β₂ : ℤ) :
    kappaPair m n j β₂ ∈ Set.Icc (m : ℤ) (2 * (m : ℤ) - 2) ↔
      β₂ = 2 * (n : ℤ) + 1 - ceilL m n j := by
  have hκ := kappaIdx_mem_Icc_of_not_dvd hm hcop hnd
  rw [Set.mem_Icc] at hκ ⊢
  have hid : kappaPair m n j β₂ =
      (kappaIdx m n j + m) + (m : ℤ) * (β₂ - (2 * (n : ℤ) + 1 - ceilL m n j)) := by
    rw [kappaPair_def, kappaIdx_def]
    ring
  rw [hid]
  constructor
  · intro ⟨h0, h2⟩
    have hm_pos : (0 : ℤ) < m := Int.natCast_pos.mpr hm
    have hlow : -(m : ℤ) < (m : ℤ) * (β₂ - (2 * (n : ℤ) + 1 - ceilL m n j)) := by linarith
    have hhigh : (m : ℤ) * (β₂ - (2 * (n : ℤ) + 1 - ceilL m n j)) < m := by linarith
    have hd1 : -1 < β₂ - (2 * (n : ℤ) + 1 - ceilL m n j) := by nlinarith
    have hd2 : β₂ - (2 * (n : ℤ) + 1 - ceilL m n j) < 1 := by nlinarith
    omega
  · rintro rfl
    simp only [sub_self, mul_zero, add_zero]
    omega

/-- Range membership $\kappa(j) \in [0, m - 2]$ for $j \in [0, m - 2]$. -/
theorem kappaIdx_mem_Icc_of_mem_left {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n)
    {j : ℤ} (hj : j ∈ Set.Icc 0 ((m : ℤ) - 2)) :
    kappaIdx m n j ∈ Set.Icc 0 ((m : ℤ) - 2) :=
  kappaIdx_mem_Icc_of_not_dvd hm hcop (not_dvd_succ_of_mem_Icc_left hj.1 hj.2)

/-- Range membership $\kappa(j) \in [0, m - 2]$ for $j \in [m, 2m - 2]$. -/
theorem kappaIdx_mem_Icc_of_mem_right {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n)
    {j : ℤ} (hj : j ∈ Set.Icc (m : ℤ) (2 * (m : ℤ) - 2)) :
    kappaIdx m n j ∈ Set.Icc 0 ((m : ℤ) - 2) :=
  kappaIdx_mem_Icc_of_not_dvd hm hcop (not_dvd_succ_of_mem_Icc_right hj.1 hj.2)

/-- Range membership $\tilde{\kappa}(j) \in [m, 2m - 2]$ for $j \in [0, m - 2]$. -/
theorem tildeKappaIdx_mem_Icc_of_mem_left {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n)
    {j : ℤ} (hj : j ∈ Set.Icc 0 ((m : ℤ) - 2)) :
    tildeKappaIdx m n j ∈ Set.Icc (m : ℤ) (2 * (m : ℤ) - 2) := by
  have hκ := kappaIdx_mem_Icc_of_mem_left hm hcop hj
  rw [tildeKappaIdx_eq_kappaIdx_add, Set.mem_Icc]
  rw [Set.mem_Icc] at hκ
  omega

/-- Range membership $\tilde{\kappa}(j) \in [m, 2m - 2]$ for $j \in [m, 2m - 2]$. -/
theorem tildeKappaIdx_mem_Icc_of_mem_right {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n)
    {j : ℤ} (hj : j ∈ Set.Icc (m : ℤ) (2 * (m : ℤ) - 2)) :
    tildeKappaIdx m n j ∈ Set.Icc (m : ℤ) (2 * (m : ℤ) - 2) := by
  have hκ := kappaIdx_mem_Icc_of_mem_right hm hcop hj
  rw [tildeKappaIdx_eq_kappaIdx_add, Set.mem_Icc]
  rw [Set.mem_Icc] at hκ
  omega

/-- Characterization on the lower interval: for $j \in [0, m - 2]$,
$\kappa(j, \beta_2) \in [0, m - 2]$ if and only if $\beta_2 = 2n - L(j)$. -/
theorem kappaPair_mem_Icc_left_iff_of_left {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n)
    {j : ℤ} (hj : j ∈ Set.Icc 0 ((m : ℤ) - 2)) (β₂ : ℤ) :
    kappaPair m n j β₂ ∈ Set.Icc 0 ((m : ℤ) - 2) ↔ β₂ = 2 * (n : ℤ) - ceilL m n j :=
  kappaPair_mem_Icc_left_iff_of_not_dvd hm hcop (not_dvd_succ_of_mem_Icc_left hj.1 hj.2) β₂

/-- Unique existence on the lower interval: for $j \in [0, m - 2]$, there exists a unique
$\beta_2 \in \mathbb{Z}$ with $\kappa(j, \beta_2) \in [0, m - 2]$. -/
theorem existsUnique_kappaPair_mem_Icc_left_of_left {m n : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime m n) {j : ℤ} (hj : j ∈ Set.Icc 0 ((m : ℤ) - 2)) :
    ∃! β₂ : ℤ, kappaPair m n j β₂ ∈ Set.Icc 0 ((m : ℤ) - 2) := by
  refine ⟨2 * (n : ℤ) - ceilL m n j, ?_, ?_⟩
  · exact (kappaPair_mem_Icc_left_iff_of_left hm hcop hj _).mpr rfl
  · intro β₂ hβ₂
    exact (kappaPair_mem_Icc_left_iff_of_left hm hcop hj β₂).mp hβ₂

/-- Shifted characterization on the lower interval: for $j \in [0, m - 2]$,
$\kappa(j, \beta_2) \in [m, 2m - 2]$ if and only if $\beta_2 = 2n + 1 - L(j)$. -/
theorem kappaPair_mem_Icc_right_iff_of_left {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n)
    {j : ℤ} (hj : j ∈ Set.Icc 0 ((m : ℤ) - 2)) (β₂ : ℤ) :
    kappaPair m n j β₂ ∈ Set.Icc (m : ℤ) (2 * (m : ℤ) - 2) ↔
      β₂ = 2 * (n : ℤ) + 1 - ceilL m n j :=
  kappaPair_mem_Icc_right_iff_of_not_dvd hm hcop (not_dvd_succ_of_mem_Icc_left hj.1 hj.2) β₂

/-- Shifted unique existence on the lower interval: for $j \in [0, m - 2]$, there exists a unique
$\beta_2 \in \mathbb{Z}$ with $\kappa(j, \beta_2) \in [m, 2m - 2]$. -/
theorem existsUnique_kappaPair_mem_Icc_right_of_left {m n : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime m n) {j : ℤ} (hj : j ∈ Set.Icc 0 ((m : ℤ) - 2)) :
    ∃! β₂ : ℤ, kappaPair m n j β₂ ∈ Set.Icc (m : ℤ) (2 * (m : ℤ) - 2) := by
  refine ⟨2 * (n : ℤ) + 1 - ceilL m n j, ?_, ?_⟩
  · exact (kappaPair_mem_Icc_right_iff_of_left hm hcop hj _).mpr rfl
  · intro β₂ hβ₂
    exact (kappaPair_mem_Icc_right_iff_of_left hm hcop hj β₂).mp hβ₂

/-- Characterization on the upper interval: for $j \in [m, 2m - 2]$,
$\kappa(j, \beta_2) \in [0, m - 2]$ if and only if $\beta_2 = 2n - L(j)$. -/
theorem kappaPair_mem_Icc_left_iff_of_right {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n)
    {j : ℤ} (hj : j ∈ Set.Icc (m : ℤ) (2 * (m : ℤ) - 2)) (β₂ : ℤ) :
    kappaPair m n j β₂ ∈ Set.Icc 0 ((m : ℤ) - 2) ↔ β₂ = 2 * (n : ℤ) - ceilL m n j :=
  kappaPair_mem_Icc_left_iff_of_not_dvd hm hcop (not_dvd_succ_of_mem_Icc_right hj.1 hj.2) β₂

/-- Unique existence on the upper interval: for $j \in [m, 2m - 2]$, there exists a unique
$\beta_2 \in \mathbb{Z}$ with $\kappa(j, \beta_2) \in [0, m - 2]$. -/
theorem existsUnique_kappaPair_mem_Icc_left_of_right {m n : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime m n) {j : ℤ} (hj : j ∈ Set.Icc (m : ℤ) (2 * (m : ℤ) - 2)) :
    ∃! β₂ : ℤ, kappaPair m n j β₂ ∈ Set.Icc 0 ((m : ℤ) - 2) := by
  refine ⟨2 * (n : ℤ) - ceilL m n j, ?_, ?_⟩
  · exact (kappaPair_mem_Icc_left_iff_of_right hm hcop hj _).mpr rfl
  · intro β₂ hβ₂
    exact (kappaPair_mem_Icc_left_iff_of_right hm hcop hj β₂).mp hβ₂

/-- Shifted characterization on the upper interval: for $j \in [m, 2m - 2]$,
$\kappa(j, \beta_2) \in [m, 2m - 2]$ if and only if $\beta_2 = 2n + 1 - L(j)$. -/
theorem kappaPair_mem_Icc_right_iff_of_right {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n)
    {j : ℤ} (hj : j ∈ Set.Icc (m : ℤ) (2 * (m : ℤ) - 2)) (β₂ : ℤ) :
    kappaPair m n j β₂ ∈ Set.Icc (m : ℤ) (2 * (m : ℤ) - 2) ↔
      β₂ = 2 * (n : ℤ) + 1 - ceilL m n j :=
  kappaPair_mem_Icc_right_iff_of_not_dvd hm hcop (not_dvd_succ_of_mem_Icc_right hj.1 hj.2) β₂

/-- Shifted unique existence on the upper interval: for $j \in [m, 2m - 2]$, there exists a unique
$\beta_2 \in \mathbb{Z}$ with $\kappa(j, \beta_2) \in [m, 2m - 2]$. -/
theorem existsUnique_kappaPair_mem_Icc_right_of_right {m n : ℕ} (hm : 0 < m)
    (hcop : Nat.Coprime m n) {j : ℤ} (hj : j ∈ Set.Icc (m : ℤ) (2 * (m : ℤ) - 2)) :
    ∃! β₂ : ℤ, kappaPair m n j β₂ ∈ Set.Icc (m : ℤ) (2 * (m : ℤ) - 2) := by
  refine ⟨2 * (n : ℤ) + 1 - ceilL m n j, ?_, ?_⟩
  · exact (kappaPair_mem_Icc_right_iff_of_right hm hcop hj _).mpr rfl
  · intro β₂ hβ₂
    exact (kappaPair_mem_Icc_right_iff_of_right hm hcop hj β₂).mp hβ₂

/-- Explicit coefficient evaluation on the lower unshifted branch:
$C(j, 2n - L(j)) = (j + 1)(\kappa(j) + 1)$ for $j \in [0, m - 2]$. -/
theorem coeffC_sub_ceilL_of_mem_left {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n)
    {j : ℤ} (hj : j ∈ Set.Icc 0 ((m : ℤ) - 2)) :
    coeffC m n j (2 * (n : ℤ) - ceilL m n j) = (j + 1) * (kappaIdx m n j + 1) := by
  have hκ := kappaIdx_mem_Icc_of_mem_left hm hcop hj
  rw [Set.mem_Icc] at hj hκ
  rw [coeffC_def, kappaPair_sub_ceilL,
    coeffD_of_mem_left hj.1 (by omega), coeffD_of_mem_left hκ.1 (by omega)]

/-- Explicit coefficient evaluation on the lower shifted branch:
$C(j, 2n + 1 - L(j)) = (j + 1)(m - \kappa(j) - 1)$ for $j \in [0, m - 2]$. -/
theorem coeffC_add_one_sub_ceilL_of_mem_left {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n)
    {j : ℤ} (hj : j ∈ Set.Icc 0 ((m : ℤ) - 2)) :
    coeffC m n j (2 * (n : ℤ) + 1 - ceilL m n j) =
      (j + 1) * ((m : ℤ) - kappaIdx m n j - 1) := by
  have hκ := kappaIdx_mem_Icc_of_mem_left hm hcop hj
  rw [Set.mem_Icc] at hj hκ
  rw [coeffC_def, kappaPair_add_one_sub_ceilL, tildeKappaIdx_eq_kappaIdx_add,
    coeffD_of_mem_left hj.1 (by omega), coeffD_of_mem_right (by omega) (by omega)]
  ring

/-- Explicit coefficient evaluation on the upper unshifted branch:
$C(j, 2n - L(j)) = (2m - 1 - j)(\kappa(j) + 1)$ for $j \in [m, 2m - 2]$. -/
theorem coeffC_sub_ceilL_of_mem_right {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n)
    {j : ℤ} (hj : j ∈ Set.Icc (m : ℤ) (2 * (m : ℤ) - 2)) :
    coeffC m n j (2 * (n : ℤ) - ceilL m n j) =
      (2 * (m : ℤ) - 1 - j) * (kappaIdx m n j + 1) := by
  have hκ := kappaIdx_mem_Icc_of_mem_right hm hcop hj
  rw [Set.mem_Icc] at hj hκ
  rw [coeffC_def, kappaPair_sub_ceilL,
    coeffD_of_mem_right hj.1 hj.2, coeffD_of_mem_left hκ.1 (by omega)]

/-- Explicit coefficient evaluation on the upper shifted branch:
$C(j, 2n + 1 - L(j)) = (2m - 1 - j)(m - \kappa(j) - 1)$ for $j \in [m, 2m - 2]$. -/
theorem coeffC_add_one_sub_ceilL_of_mem_right {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n)
    {j : ℤ} (hj : j ∈ Set.Icc (m : ℤ) (2 * (m : ℤ) - 2)) :
    coeffC m n j (2 * (n : ℤ) + 1 - ceilL m n j) =
      (2 * (m : ℤ) - 1 - j) * ((m : ℤ) - kappaIdx m n j - 1) := by
  have hκ := kappaIdx_mem_Icc_of_mem_right hm hcop hj
  rw [Set.mem_Icc] at hj hκ
  rw [coeffC_def, kappaPair_add_one_sub_ceilL, tildeKappaIdx_eq_kappaIdx_add,
    coeffD_of_mem_right hj.1 hj.2, coeffD_of_mem_right (by omega) (by omega)]
  ring

private lemma exists_eq_of_step_le_one {f : ℤ → ℤ} {a b y : ℤ}
    (hab : a ≤ b) (hstep : ∀ k, a ≤ k → k < b → f (k + 1) ≤ f k + 1)
    (hya : f a ≤ y) (hyb : y ≤ f b) :
    ∃ k ∈ Finset.Icc a b, f k = y := by
  let S := (Finset.Icc a b).filter fun k ↦ f k ≤ y
  have haS : a ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hab⟩, hya⟩
  have hne : S.Nonempty := ⟨a, haS⟩
  let k := S.max' hne
  have hkS : k ∈ S := Finset.max'_mem S hne
  have hkIcc : k ∈ Finset.Icc a b := (Finset.mem_filter.mp hkS).1
  have hk_bounds := Finset.mem_Icc.mp hkIcc
  have hfk_le : f k ≤ y := (Finset.mem_filter.mp hkS).2
  rcases eq_or_lt_of_le hk_bounds.2 with hkb | hkb
  · exact ⟨k, hkIcc, le_antisymm hfk_le (hkb ▸ hyb)⟩
  · have hk1Icc : k + 1 ∈ Finset.Icc a b :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hk1_nmem : k + 1 ∉ S := fun hmem ↦ by
      have hle := Finset.le_max' S (k + 1) hmem
      omega
    have hy_lt : y < f (k + 1) := by
      by_contra hle
      exact hk1_nmem (Finset.mem_filter.mpr ⟨hk1Icc, not_lt.mp hle⟩)
    have hfk1 := hstep k hk_bounds.1 hkb
    exact ⟨k, hkIcc, by omega⟩

private lemma image_ceilL_left_eq_Icc {m n : ℕ} (hn : 0 < n) (hmn : n < m) :
    (Finset.Icc 0 ((m : ℤ) - 2)).image (ceilL m n) = Finset.Icc 1 (n : ℤ) := by
  have hm : 0 < m := hn.trans hmn
  ext y
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨j, ⟨hj0, hjm⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [← ceilL_zero hmn]
      exact ceilL_mono m n hj0
    · rw [← ceilL_sub_two hn hmn]
      exact ceilL_mono m n hjm
  · intro ⟨hy1, hyn⟩
    have hya : ceilL m n 0 ≤ y := by rwa [ceilL_zero hmn]
    have hyb : y ≤ ceilL m n ((m : ℤ) - 2) := by rwa [ceilL_sub_two hn hmn]
    obtain ⟨k, hk, hfk⟩ := exists_eq_of_step_le_one (a := 0) (b := (m : ℤ) - 2) (by omega)
      (fun k _ _ ↦ ceilL_add_one_le hm hmn.le k) hya hyb
    exact ⟨k, Finset.mem_Icc.mp hk, hfk⟩

/-- Exact range of $\beta_2(j) = 2n - L(j)$ for $j \in [0, m - 2]$:
$\beta_2([0, m - 2]) = [n, 2n - 1]$ when $0 < n < m$. -/
theorem image_sub_ceilL_left_eq_Icc {m n : ℕ} (hn : 0 < n) (hmn : n < m) :
    (Finset.Icc 0 ((m : ℤ) - 2)).image (fun j ↦ 2 * (n : ℤ) - ceilL m n j) =
      Finset.Icc (n : ℤ) (2 * (n : ℤ) - 1) := by
  have himg := image_ceilL_left_eq_Icc hn hmn
  ext y
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hL : ceilL m n j ∈ Finset.Icc 1 (n : ℤ) := by
      rw [← himg]
      exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr hj)
    rw [Finset.mem_Icc] at hL
    omega
  · intro hy
    have hyL : 2 * (n : ℤ) - y ∈ Finset.Icc 1 (n : ℤ) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← himg, Finset.mem_image] at hyL
    rcases hyL with ⟨j, hj, hjeq⟩
    exact ⟨j, Finset.mem_Icc.mp hj, by omega⟩

/-- Exact range of $\tilde{\beta}_2(j) = 2n + 1 - L(j)$ for $j \in [0, m - 2]$:
$\tilde{\beta}_2([0, m - 2]) = [n + 1, 2n]$ when $0 < n < m$. -/
theorem image_add_one_sub_ceilL_left_eq_Icc {m n : ℕ} (hn : 0 < n) (hmn : n < m) :
    (Finset.Icc 0 ((m : ℤ) - 2)).image (fun j ↦ 2 * (n : ℤ) + 1 - ceilL m n j) =
      Finset.Icc ((n : ℤ) + 1) (2 * (n : ℤ)) := by
  have himg := image_sub_ceilL_left_eq_Icc hn hmn
  ext y
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hmem : 2 * (n : ℤ) - ceilL m n j ∈ Finset.Icc (n : ℤ) (2 * (n : ℤ) - 1) := by
      rw [← himg]
      exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr hj)
    rw [Finset.mem_Icc] at hmem
    omega
  · intro hy
    have hmem : y - 1 ∈ Finset.Icc (n : ℤ) (2 * (n : ℤ) - 1) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← himg, Finset.mem_image] at hmem
    rcases hmem with ⟨j, hj, hjeq⟩
    exact ⟨j, Finset.mem_Icc.mp hj, by omega⟩

/-- Exact range of $\beta_2(j) = 2n - L(j)$ for $j \in [m, 2m - 2]$:
$\beta_2([m, 2m - 2]) = [0, n - 1]$ when $0 < n < m$. -/
theorem image_sub_ceilL_right_eq_Icc {m n : ℕ} (hn : 0 < n) (hmn : n < m) :
    (Finset.Icc (m : ℤ) (2 * (m : ℤ) - 2)).image (fun j ↦ 2 * (n : ℤ) - ceilL m n j) =
      Finset.Icc 0 ((n : ℤ) - 1) := by
  have hm : 0 < m := hn.trans hmn
  have himg := image_sub_ceilL_left_eq_Icc hn hmn
  ext y
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hj' : j - m ∈ Finset.Icc 0 ((m : ℤ) - 2) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hmem : 2 * (n : ℤ) - ceilL m n (j - m) ∈ Finset.Icc (n : ℤ) (2 * (n : ℤ) - 1) := by
      rw [← himg]
      exact Finset.mem_image_of_mem _ hj'
    rw [Finset.mem_Icc] at hmem
    have hL : ceilL m n j = ceilL m n (j - m) + n := by
      simpa using ceilL_add_self hm n (j - m)
    omega
  · intro hy
    have hmem : y + n ∈ Finset.Icc (n : ℤ) (2 * (n : ℤ) - 1) :=
      Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← himg, Finset.mem_image] at hmem
    rcases hmem with ⟨i, hi, hieq⟩
    rw [Finset.mem_Icc] at hi
    refine ⟨i + m, ⟨by omega, by omega⟩, ?_⟩
    rw [ceilL_add_self hm]
    omega

/-- Exact range of $\tilde{\beta}_2(j) = 2n + 1 - L(j)$ for $j \in [m, 2m - 2]$:
$\tilde{\beta}_2([m, 2m - 2]) = [1, n]$ when $0 < n < m$. -/
theorem image_add_one_sub_ceilL_right_eq_Icc {m n : ℕ} (hn : 0 < n) (hmn : n < m) :
    (Finset.Icc (m : ℤ) (2 * (m : ℤ) - 2)).image (fun j ↦ 2 * (n : ℤ) + 1 - ceilL m n j) =
      Finset.Icc 1 (n : ℤ) := by
  have himg := image_sub_ceilL_right_eq_Icc hn hmn
  ext y
  simp only [Finset.mem_image, Finset.mem_Icc]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hmem : 2 * (n : ℤ) - ceilL m n j ∈ Finset.Icc 0 ((n : ℤ) - 1) := by
      rw [← himg]
      exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr hj)
    rw [Finset.mem_Icc] at hmem
    omega
  · intro hy
    have hmem : y - 1 ∈ Finset.Icc 0 ((n : ℤ) - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    rw [← himg, Finset.mem_image] at hmem
    rcases hmem with ⟨j, hj, hjeq⟩
    exact ⟨j, Finset.mem_Icc.mp hj, by omega⟩

/-- Range membership $2n - L(j) \in [n, 2n - 1]$ for $j \in [0, m - 2]$ when $0 < n < m$. -/
theorem sub_ceilL_mem_Icc_of_mem_left {m n : ℕ} (hn : 0 < n) (hmn : n < m)
    {j : ℤ} (hj : j ∈ Set.Icc 0 ((m : ℤ) - 2)) :
    2 * (n : ℤ) - ceilL m n j ∈ Set.Icc (n : ℤ) (2 * (n : ℤ) - 1) := by
  have hm : 2 * (n : ℤ) - ceilL m n j ∈ Finset.Icc (n : ℤ) (2 * (n : ℤ) - 1) := by
    rw [← image_sub_ceilL_left_eq_Icc hn hmn]
    exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr hj)
  exact Finset.mem_Icc.mp hm

/-- Range membership $2n + 1 - L(j) \in [n + 1, 2n]$ for $j \in [0, m - 2]$ when $0 < n < m$. -/
theorem add_one_sub_ceilL_mem_Icc_of_mem_left {m n : ℕ} (hn : 0 < n) (hmn : n < m)
    {j : ℤ} (hj : j ∈ Set.Icc 0 ((m : ℤ) - 2)) :
    2 * (n : ℤ) + 1 - ceilL m n j ∈ Set.Icc ((n : ℤ) + 1) (2 * (n : ℤ)) := by
  have hm : 2 * (n : ℤ) + 1 - ceilL m n j ∈ Finset.Icc ((n : ℤ) + 1) (2 * (n : ℤ)) := by
    rw [← image_add_one_sub_ceilL_left_eq_Icc hn hmn]
    exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr hj)
  exact Finset.mem_Icc.mp hm

/-- Range membership $2n - L(j) \in [0, n - 1]$ for $j \in [m, 2m - 2]$ when $0 < n < m$. -/
theorem sub_ceilL_mem_Icc_of_mem_right {m n : ℕ} (hn : 0 < n) (hmn : n < m)
    {j : ℤ} (hj : j ∈ Set.Icc (m : ℤ) (2 * (m : ℤ) - 2)) :
    2 * (n : ℤ) - ceilL m n j ∈ Set.Icc 0 ((n : ℤ) - 1) := by
  have hm : 2 * (n : ℤ) - ceilL m n j ∈ Finset.Icc 0 ((n : ℤ) - 1) := by
    rw [← image_sub_ceilL_right_eq_Icc hn hmn]
    exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr hj)
  exact Finset.mem_Icc.mp hm

/-- Range membership $2n + 1 - L(j) \in [1, n]$ for $j \in [m, 2m - 2]$ when $0 < n < m$. -/
theorem add_one_sub_ceilL_mem_Icc_of_mem_right {m n : ℕ} (hn : 0 < n) (hmn : n < m)
    {j : ℤ} (hj : j ∈ Set.Icc (m : ℤ) (2 * (m : ℤ) - 2)) :
    2 * (n : ℤ) + 1 - ceilL m n j ∈ Set.Icc 1 (n : ℤ) := by
  have hm : 2 * (n : ℤ) + 1 - ceilL m n j ∈ Finset.Icc 1 (n : ℤ) := by
    rw [← image_add_one_sub_ceilL_right_eq_Icc hn hmn]
    exact Finset.mem_image_of_mem _ (Finset.mem_Icc.mpr hj)
  exact Finset.mem_Icc.mp hm

/-- Surjection on the lower unshifted branch: $j \mapsto 2n - L(j)$ maps $[0, m - 2]$ onto
$[n, 2n - 1]$. -/
theorem surjOn_sub_ceilL_left {m n : ℕ} (hn : 0 < n) (hmn : n < m) :
    Set.SurjOn (fun j ↦ 2 * (n : ℤ) - ceilL m n j)
      (Set.Icc 0 ((m : ℤ) - 2)) (Set.Icc (n : ℤ) (2 * (n : ℤ) - 1)) := by
  intro y hy
  have hy' : y ∈ Finset.Icc (n : ℤ) (2 * (n : ℤ) - 1) := Finset.mem_Icc.mpr hy
  rw [← image_sub_ceilL_left_eq_Icc hn hmn, Finset.mem_image] at hy'
  rcases hy' with ⟨j, hj, hjeq⟩
  exact ⟨j, Finset.mem_Icc.mp hj, hjeq⟩

/-- Surjection on the lower shifted branch: $j \mapsto 2n + 1 - L(j)$ maps $[0, m - 2]$ onto
$[n + 1, 2n]$. -/
theorem surjOn_add_one_sub_ceilL_left {m n : ℕ} (hn : 0 < n) (hmn : n < m) :
    Set.SurjOn (fun j ↦ 2 * (n : ℤ) + 1 - ceilL m n j)
      (Set.Icc 0 ((m : ℤ) - 2)) (Set.Icc ((n : ℤ) + 1) (2 * (n : ℤ))) := by
  intro y hy
  have hy' : y ∈ Finset.Icc ((n : ℤ) + 1) (2 * (n : ℤ)) := Finset.mem_Icc.mpr hy
  rw [← image_add_one_sub_ceilL_left_eq_Icc hn hmn, Finset.mem_image] at hy'
  rcases hy' with ⟨j, hj, hjeq⟩
  exact ⟨j, Finset.mem_Icc.mp hj, hjeq⟩

/-- Surjection on the upper unshifted branch: $j \mapsto 2n - L(j)$ maps $[m, 2m - 2]$ onto
$[0, n - 1]$. -/
theorem surjOn_sub_ceilL_right {m n : ℕ} (hn : 0 < n) (hmn : n < m) :
    Set.SurjOn (fun j ↦ 2 * (n : ℤ) - ceilL m n j)
      (Set.Icc (m : ℤ) (2 * (m : ℤ) - 2)) (Set.Icc 0 ((n : ℤ) - 1)) := by
  intro y hy
  have hy' : y ∈ Finset.Icc 0 ((n : ℤ) - 1) := Finset.mem_Icc.mpr hy
  rw [← image_sub_ceilL_right_eq_Icc hn hmn, Finset.mem_image] at hy'
  rcases hy' with ⟨j, hj, hjeq⟩
  exact ⟨j, Finset.mem_Icc.mp hj, hjeq⟩

/-- Surjection on the upper shifted branch: $j \mapsto 2n + 1 - L(j)$ maps $[m, 2m - 2]$ onto
$[1, n]$. -/
theorem surjOn_add_one_sub_ceilL_right {m n : ℕ} (hn : 0 < n) (hmn : n < m) :
    Set.SurjOn (fun j ↦ 2 * (n : ℤ) + 1 - ceilL m n j)
      (Set.Icc (m : ℤ) (2 * (m : ℤ) - 2)) (Set.Icc 1 (n : ℤ)) := by
  intro y hy
  have hy' : y ∈ Finset.Icc 1 (n : ℤ) := Finset.mem_Icc.mpr hy
  rw [← image_add_one_sub_ceilL_right_eq_Icc hn hmn, Finset.mem_image] at hy'
  rcases hy' with ⟨j, hj, hjeq⟩
  exact ⟨j, Finset.mem_Icc.mp hj, hjeq⟩

private lemma injOn_kappaIdx_of_width {m n : ℕ} (hcop : Nat.Coprime m n) (a : ℤ) :
    Set.InjOn (kappaIdx m n) (Set.Icc a (a + (m : ℤ) - 2)) := by
  intro j₁ hj₁ j₂ hj₂ heq
  rw [kappaIdx_def, kappaIdx_def] at heq
  have hid : (n : ℤ) * (j₁ - j₂) = (m : ℤ) * (ceilL m n j₁ - ceilL m n j₂) := by linarith
  have hdvd : (m : ℤ) ∣ (n : ℤ) * (j₁ - j₂) := ⟨ceilL m n j₁ - ceilL m n j₂, hid⟩
  obtain ⟨k, hk⟩ := dvd_of_coprime_dvd_mul hcop hdvd
  rw [Set.mem_Icc] at hj₁ hj₂
  have hm_pos : (0 : ℤ) < m := by omega
  have hlow : -(m : ℤ) < j₁ - j₂ := by omega
  have hhigh : j₁ - j₂ < m := by omega
  have hk_low : -1 < k := by nlinarith
  have hk_high : k < 1 := by nlinarith
  have hk0 : k = 0 := by omega
  subst hk0
  omega

private lemma bijOn_Icc_of_mapsTo_injOn {f : ℤ → ℤ} {a b c d : ℤ}
    (hmaps : Set.MapsTo f (Set.Icc a b) (Set.Icc c d))
    (hinj : Set.InjOn f (Set.Icc a b))
    (hcard : (Finset.Icc c d).card ≤ (Finset.Icc a b).card) :
    Set.BijOn f (Set.Icc a b) (Set.Icc c d) := by
  have hsub : (Finset.Icc a b).image f ⊆ Finset.Icc c d := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
    exact Finset.mem_Icc.mpr (hmaps (Finset.mem_Icc.mp hx))
  have himg_card : ((Finset.Icc a b).image f).card = (Finset.Icc a b).card :=
    Finset.card_image_of_injOn (fun x hx y hy hxy ↦
      hinj (Finset.mem_Icc.mp hx) (Finset.mem_Icc.mp hy) hxy)
  have heq : (Finset.Icc a b).image f = Finset.Icc c d :=
    Finset.eq_of_subset_of_card_le hsub (hcard.trans himg_card.symm.le)
  refine ⟨hmaps, hinj, ?_⟩
  intro y hy
  have hy' : y ∈ Finset.Icc c d := Finset.mem_Icc.mpr hy
  rw [← heq, Finset.mem_image] at hy'
  rcases hy' with ⟨x, hx, hxeq⟩
  exact ⟨x, Finset.mem_Icc.mp hx, hxeq⟩

/-- Bijection of $\kappa(j)$ from $[0, m - 2]$ onto $[0, m - 2]$ for `0 < m` and coprime
`m, n`. -/
theorem bijOn_kappaIdx_left {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n) :
    Set.BijOn (kappaIdx m n) (Set.Icc 0 ((m : ℤ) - 2)) (Set.Icc 0 ((m : ℤ) - 2)) :=
  bijOn_Icc_of_mapsTo_injOn
    (fun _ hj ↦ kappaIdx_mem_Icc_of_mem_left hm hcop hj)
    (by simpa using injOn_kappaIdx_of_width hcop 0)
    le_rfl

/-- Bijection of $\tilde{\kappa}(j)$ from $[0, m - 2]$ onto $[m, 2m - 2]$ for `0 < m` and
coprime `m, n`. -/
theorem bijOn_tildeKappaIdx_left {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n) :
    Set.BijOn (tildeKappaIdx m n) (Set.Icc 0 ((m : ℤ) - 2)) (Set.Icc (m : ℤ) (2 * (m : ℤ) - 2)) :=
  bijOn_Icc_of_mapsTo_injOn
    (fun _ hj ↦ tildeKappaIdx_mem_Icc_of_mem_left hm hcop hj)
    (fun j₁ hj₁ j₂ hj₂ heq ↦ by
      rw [tildeKappaIdx_eq_kappaIdx_add, tildeKappaIdx_eq_kappaIdx_add] at heq
      exact (bijOn_kappaIdx_left hm hcop).injOn hj₁ hj₂ (by omega))
    (by simp only [Int.card_Icc]; omega)

/-- Bijection of $\kappa(j)$ from $[m, 2m - 2]$ onto $[0, m - 2]$ for `0 < m` and coprime
`m, n`. -/
theorem bijOn_kappaIdx_right {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n) :
    Set.BijOn (kappaIdx m n) (Set.Icc (m : ℤ) (2 * (m : ℤ) - 2)) (Set.Icc 0 ((m : ℤ) - 2)) :=
  bijOn_Icc_of_mapsTo_injOn
    (fun _ hj ↦ kappaIdx_mem_Icc_of_mem_right hm hcop hj)
    (by simpa [two_mul, add_sub_assoc] using injOn_kappaIdx_of_width hcop m)
    (by simp only [Int.card_Icc]; omega)

/-- Bijection of $\tilde{\kappa}(j)$ from $[m, 2m - 2]$ onto $[m, 2m - 2]$ for `0 < m` and
coprime `m, n`. -/
theorem bijOn_tildeKappaIdx_right {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n) :
    Set.BijOn (tildeKappaIdx m n)
      (Set.Icc (m : ℤ) (2 * (m : ℤ) - 2)) (Set.Icc (m : ℤ) (2 * (m : ℤ) - 2)) :=
  bijOn_Icc_of_mapsTo_injOn
    (fun _ hj ↦ tildeKappaIdx_mem_Icc_of_mem_right hm hcop hj)
    (fun j₁ hj₁ j₂ hj₂ heq ↦ by
      rw [tildeKappaIdx_eq_kappaIdx_add, tildeKappaIdx_eq_kappaIdx_add] at heq
      exact (bijOn_kappaIdx_right hm hcop).injOn hj₁ hj₂ (by omega))
    le_rfl

/-- Exact 5-piece finite-set classification of the nonzero support of $C(\beta_1, \beta_2)$ inside
$[0, 2m - 2] \times [0, 2n]$ for `0 < m` and coprime `m, n`. -/
theorem filter_coeffC_ne_zero_eq {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n) :
    (Finset.Icc 0 (2 * (m : ℤ) - 2) ×ˢ Finset.Icc 0 (2 * (n : ℤ))).filter
      (fun p ↦ coeffC m n p.1 p.2 ≠ 0) =
    {((m : ℤ) - 1, (n : ℤ))} ∪
      ((Finset.Icc 0 ((m : ℤ) - 2)).image (fun j ↦ (j, 2 * (n : ℤ) - ceilL m n j)) ∪
      ((Finset.Icc 0 ((m : ℤ) - 2)).image (fun j ↦ (j, 2 * (n : ℤ) + 1 - ceilL m n j)) ∪
      ((Finset.Icc (m : ℤ) (2 * (m : ℤ) - 2)).image (fun j ↦ (j, 2 * (n : ℤ) - ceilL m n j)) ∪
      (Finset.Icc (m : ℤ) (2 * (m : ℤ) - 2)).image
        (fun j ↦ (j, 2 * (n : ℤ) + 1 - ceilL m n j))))) := by
  ext ⟨β₁, β₂⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_union,
    Finset.mem_singleton, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨_, hnz⟩
    rcases (coeffC_ne_zero_iff m n β₁ β₂).mp hnz with ⟨⟨h0, h2m⟩, ⟨hk0, hk2m⟩⟩
    rcases lt_trichotomy β₁ ((m : ℤ) - 1) with hlt | heq | hgt
    · have hj : β₁ ∈ Set.Icc 0 ((m : ℤ) - 2) := ⟨h0, by omega⟩
      by_cases hkm : kappaPair m n β₁ β₂ ≤ (m : ℤ) - 2
      · right; left
        exact ⟨β₁, hj, rfl, ((kappaPair_mem_Icc_left_iff_of_left hm hcop hj β₂).mp ⟨hk0, hkm⟩).symm⟩
      · have hne_peak : kappaPair m n β₁ β₂ ≠ (m : ℤ) - 1 := fun heq ↦ by
          have hp := (eq_peak_of_kappaPair_eq hcop hnz heq).1
          omega
        right; right; left
        exact ⟨β₁, hj, rfl,
          ((kappaPair_mem_Icc_right_iff_of_left hm hcop hj β₂).mp ⟨by omega, hk2m⟩).symm⟩
    · left
      exact ⟨heq, eq_of_coeffC_peak_left (heq ▸ hnz)⟩
    · have hj : β₁ ∈ Set.Icc (m : ℤ) (2 * (m : ℤ) - 2) := ⟨by omega, h2m⟩
      by_cases hkm : kappaPair m n β₁ β₂ ≤ (m : ℤ) - 2
      · right; right; right; left
        exact ⟨β₁, hj, rfl,
          ((kappaPair_mem_Icc_left_iff_of_right hm hcop hj β₂).mp ⟨hk0, hkm⟩).symm⟩
      · have hne_peak : kappaPair m n β₁ β₂ ≠ (m : ℤ) - 1 := fun heq ↦ by
          have hp := (eq_peak_of_kappaPair_eq hcop hnz heq).1
          omega
        right; right; right; right
        exact ⟨β₁, hj, rfl,
          ((kappaPair_mem_Icc_right_iff_of_right hm hcop hj β₂).mp ⟨by omega, hk2m⟩).symm⟩
  · have hmem_coeffC : ∀ a b : ℤ, coeffC m n a b ≠ 0 →
        ((0 ≤ a ∧ a ≤ 2 * (m : ℤ) - 2) ∧ (0 ≤ b ∧ b ≤ 2 * (n : ℤ))) ∧
          coeffC m n a b ≠ 0 := by
      intro a b hp
      have hb := coeffC_ne_zero_bounds hp
      exact ⟨⟨⟨hb.1, hb.2.1⟩, ⟨hb.2.2.1, hb.2.2.2⟩⟩, hp⟩
    rintro (⟨rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩ | ⟨j, hj, rfl, rfl⟩ |
        ⟨j, hj, rfl, rfl⟩)
    · refine hmem_coeffC _ _ ?_
      rw [coeffC_peak]
      positivity
    · refine hmem_coeffC _ _ ?_
      rw [coeffC_sub_ceilL_of_mem_left hm hcop hj]
      have hκ := kappaIdx_mem_Icc_of_mem_left hm hcop hj
      rw [Set.mem_Icc] at hκ
      nlinarith
    · refine hmem_coeffC _ _ ?_
      rw [coeffC_add_one_sub_ceilL_of_mem_left hm hcop hj]
      have hκ := kappaIdx_mem_Icc_of_mem_left hm hcop hj
      rw [Set.mem_Icc] at hκ
      nlinarith
    · refine hmem_coeffC _ _ ?_
      rw [coeffC_sub_ceilL_of_mem_right hm hcop hj]
      have hκ := kappaIdx_mem_Icc_of_mem_right hm hcop hj
      rw [Set.mem_Icc] at hκ
      nlinarith
    · refine hmem_coeffC _ _ ?_
      rw [coeffC_add_one_sub_ceilL_of_mem_right hm hcop hj]
      have hκ := kappaIdx_mem_Icc_of_mem_right hm hcop hj
      rw [Set.mem_Icc] at hκ
      nlinarith

/-- Exact nonzero-coefficient support cardinality: among the $(2m - 1)(2n + 1)$ pairs in
$[0, 2m - 2] \times [0, 2n]$, exactly $4m - 3$ satisfy $C(\beta_1, \beta_2) \neq 0$ whenever
$0 < m$ and $\gcd(m, n) = 1$. -/
theorem card_filter_coeffC_ne_zero {m n : ℕ} (hm : 0 < m) (hcop : Nat.Coprime m n) :
    ((Finset.Icc 0 (2 * (m : ℤ) - 2) ×ˢ Finset.Icc 0 (2 * (n : ℤ))).filter
      fun p ↦ coeffC m n p.1 p.2 ≠ 0).card = 4 * m - 3 := by
  rw [filter_coeffC_ne_zero_eq hm hcop]
  let s0 : Finset (ℤ × ℤ) := {((m : ℤ) - 1, (n : ℤ))}
  let s1 := (Finset.Icc 0 ((m : ℤ) - 2)).image (fun j ↦ (j, 2 * (n : ℤ) - ceilL m n j))
  let s2 := (Finset.Icc 0 ((m : ℤ) - 2)).image (fun j ↦ (j, 2 * (n : ℤ) + 1 - ceilL m n j))
  let s3 := (Finset.Icc (m : ℤ) (2 * (m : ℤ) - 2)).image
    (fun j ↦ (j, 2 * (n : ℤ) - ceilL m n j))
  let s4 := (Finset.Icc (m : ℤ) (2 * (m : ℤ) - 2)).image
    (fun j ↦ (j, 2 * (n : ℤ) + 1 - ceilL m n j))
  have hd34 : Disjoint s3 s4 := by
    rw [Finset.disjoint_left]
    intro p hp3 hp4
    rcases Finset.mem_image.mp hp3 with ⟨j1, _, rfl⟩
    rcases Finset.mem_image.mp hp4 with ⟨j2, _, heq⟩
    simp only [Prod.mk.injEq] at heq
    obtain ⟨rfl, h2⟩ := heq
    omega
  have hd234 : Disjoint s2 (s3 ∪ s4) := by
    rw [Finset.disjoint_left]
    intro p hp2 hp34
    rcases Finset.mem_image.mp hp2 with ⟨j1, hj1, rfl⟩
    rw [Finset.mem_Icc] at hj1
    rcases Finset.mem_union.mp hp34 with hp3 | hp4
    · rcases Finset.mem_image.mp hp3 with ⟨j2, hj2, heq⟩
      rw [Finset.mem_Icc] at hj2
      simp only [Prod.mk.injEq] at heq
      omega
    · rcases Finset.mem_image.mp hp4 with ⟨j2, hj2, heq⟩
      rw [Finset.mem_Icc] at hj2
      simp only [Prod.mk.injEq] at heq
      omega
  have hd1234 : Disjoint s1 (s2 ∪ (s3 ∪ s4)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp234
    rcases Finset.mem_image.mp hp1 with ⟨j1, hj1, rfl⟩
    rw [Finset.mem_Icc] at hj1
    rcases Finset.mem_union.mp hp234 with hp2 | hp34
    · rcases Finset.mem_image.mp hp2 with ⟨j2, _, heq⟩
      simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, h2⟩ := heq
      omega
    · rcases Finset.mem_union.mp hp34 with hp3 | hp4
      · rcases Finset.mem_image.mp hp3 with ⟨j2, hj2, heq⟩
        rw [Finset.mem_Icc] at hj2
        simp only [Prod.mk.injEq] at heq
        omega
      · rcases Finset.mem_image.mp hp4 with ⟨j2, hj2, heq⟩
        rw [Finset.mem_Icc] at hj2
        simp only [Prod.mk.injEq] at heq
        omega
  have hd01234 : Disjoint s0 (s1 ∪ (s2 ∪ (s3 ∪ s4))) := by
    rw [Finset.disjoint_left]
    intro p hp0 hp1234
    rw [Finset.mem_singleton] at hp0
    subst hp0
    rcases Finset.mem_union.mp hp1234 with hp1 | hp234
    · rcases Finset.mem_image.mp hp1 with ⟨j, hj, heq⟩
      rw [Finset.mem_Icc] at hj
      simp only [Prod.mk.injEq] at heq
      omega
    · rcases Finset.mem_union.mp hp234 with hp2 | hp34
      · rcases Finset.mem_image.mp hp2 with ⟨j, hj, heq⟩
        rw [Finset.mem_Icc] at hj
        simp only [Prod.mk.injEq] at heq
        omega
      · rcases Finset.mem_union.mp hp34 with hp3 | hp4
        · rcases Finset.mem_image.mp hp3 with ⟨j, hj, heq⟩
          rw [Finset.mem_Icc] at hj
          simp only [Prod.mk.injEq] at heq
          omega
        · rcases Finset.mem_image.mp hp4 with ⟨j, hj, heq⟩
          rw [Finset.mem_Icc] at hj
          simp only [Prod.mk.injEq] at heq
          omega
  change (s0 ∪ (s1 ∪ (s2 ∪ (s3 ∪ s4)))).card = 4 * m - 3
  rw [Finset.card_union_of_disjoint hd01234,
    Finset.card_union_of_disjoint hd1234,
    Finset.card_union_of_disjoint hd234,
    Finset.card_union_of_disjoint hd34]
  have hc0 : s0.card = 1 := Finset.card_singleton _
  have hc1 : s1.card = m - 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1), Int.card_Icc]
    omega
  have hc2 : s2.card = m - 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1), Int.card_Icc]
    omega
  have hc3 : s3.card = m - 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1), Int.card_Icc]
    omega
  have hc4 : s4.card = m - 1 := by
    rw [Finset.card_image_of_injective _ (fun a b h ↦ (Prod.mk.inj h).1), Int.card_Icc]
    omega
  rw [hc0, hc1, hc2, hc3, hc4]
  omega

end EffectiveCoefficients

/-! ### 5. Concrete Non-Vacuity Witnesses (`(m, n) = (3, 2)`) -/

section Witnesses

/-- Concrete non-vacuity witness for `(m, n) = (3, 2)`: nonzero coefficient at the peak
`(2, 2)`, zero coefficient off-support at `(0, 0)`, and exact support count `4 * 3 - 3 = 9`. -/
theorem witness_three_two :
    0 < (2 : ℕ) ∧ (2 : ℕ) < 3 ∧ Nat.Coprime 3 2 ∧
      coeffC 3 2 2 2 = 9 ∧ coeffC 3 2 0 0 = 0 ∧
      ceilL 3 2 0 = 1 ∧ kappaIdx 3 2 0 = 1 ∧ expE 3 2 0 = 0 ∧
      ((Finset.Icc 0 (2 * (3 : ℤ) - 2) ×ˢ Finset.Icc 0 (2 * (2 : ℤ))).filter
        fun p ↦ coeffC 3 2 p.1 p.2 ≠ 0).card = 9 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · exact ceilL_zero (by decide)
  · rw [kappaIdx_def, ceilL_zero (by decide)]
    decide
  · exact expE_zero (by decide)
  · simpa using card_filter_coeffC_ne_zero (m := 3) (n := 2) (by decide) (by decide)

end Witnesses

end Papers.arxiv_2505_20489
