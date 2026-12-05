module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Foivos Chnaras, Noah Kupinsky, "The
   Structure and Degrees of Polynomials Computing Square Roots $\mod p$", arXiv:2511.22881,
   https://arxiv.org/abs/2511.22881. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Nat.Choose.Central
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Polynomials Whose Square Has Four Sparse Monomials

This module proves that any polynomial over $\mathbb{F}_p$ whose square is supported in degrees
$\{0, 1, 2n - 1, 2n\}$ for $2 < n < p / 2$ is a single monomial, following Chnaras and Kupinsky
(`arXiv:2511.22881v1`), proved under standard Lean axioms.

## Main declarations

- `catalan_natCast_ne_zero_mod_prime`: for a prime $p$ and $2n < p$, the $n$-th Catalan number
  $C_n = \frac{1}{n + 1}\binom{2n}{n}$ is nonzero in `ZMod p`.
- `catalan_coeff_of_normalized_sparse_sq`: the inductive Catalan-number formula
  $a_k = C_{k - 1} a_1^k$ ($1 \le k \le n$) when $f(0) = -2^{-1}$, $\deg f \le n$, and all nonzero
  coefficients of $f(X)^2$ occur in degrees $\{0, 1, 2n - 1, 2n\}$.
- `exists_monomial_of_sq_eq_four_monomials`: if $f(X) \in \mathbb{F}_p[X]$ satisfies
  $f(X)^2 = b_0 + b_1 X + b_{2n - 1} X^{2n - 1} + b_{2n} X^{2n}$ for some $2 < n < \frac{p}{2}$
  (equivalently $2 < n$ and $2n < p$), then $f$ is a monomial $c X^m$.

## Source correspondence

- `main.tex:56–59` (`th: f is monomial`)
- `main.tex:141–254` (Section 2 proof via minimal nonzero exponent, constant-term scaling to
  $-\frac{1}{2}$, Catalan recurrence, and degree-$(n + 1)$ contradiction)

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_22881

open Polynomial Finset

/-- If $p$ is prime and $2n < p$, then the $n$-th Catalan number $C_n$ is nonzero modulo $p$. -/
theorem catalan_natCast_ne_zero_mod_prime {p n : ℕ} [Fact p.Prime] (h2n : 2 * n < p) :
    (catalan n : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  have hrel := congrArg (Nat.cast (R := ZMod p)) (succ_mul_catalan_eq_centralBinom n)
  push_cast at hrel
  intro hcat
  rw [hcat, mul_zero] at hrel
  have hcbinom_zero : (n.centralBinom : ZMod p) = 0 := hrel.symm
  rw [ZMod.natCast_eq_zero_iff, Nat.centralBinom_eq_two_mul_choose] at hcbinom_zero
  have hdvd_choose_fac : (2 * n).choose n ∣ (2 * n).factorial :=
    ⟨n.factorial * (2 * n - n).factorial, by
      rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial (by omega)]⟩
  have hdvd_fac : p ∣ (2 * n).factorial := dvd_trans hcbinom_zero hdvd_choose_fac
  have hle : p ≤ 2 * n := by
    have haux : ∀ m : ℕ, p ∣ m.factorial → p ≤ m := by
      intro m
      induction m with
      | zero =>
        intro hd
        have := Nat.le_of_dvd Nat.one_pos hd
        have := hp.two_le
        omega
      | succ k ih =>
        rw [Nat.factorial_succ, hp.dvd_mul]
        rintro (h1 | h2)
        · exact Nat.le_of_dvd (Nat.succ_pos k) h1
        · exact le_trans (ih h2) (Nat.le_succ k)
    exact haux (2 * n) hdvd_fac
  omega

/-- Auxiliary sparsity predicate: all nonzero coefficients of $g \in R[X]$ lie in degrees
$\{0, 1, 2n - 1, 2n\}$. -/
private def IsFourTermSparse {R : Type*} [Semiring R] (n : ℕ) (g : R[X]) : Prop :=
  ∀ k : ℕ, k ≠ 0 → k ≠ 1 → k ≠ 2 * n - 1 → k ≠ 2 * n → g.coeff k = 0

private theorem isFourTermSparse_of_eq {R : Type*} [Semiring R] {n : ℕ} {g : R[X]}
    {b₀ b₁ b₂ b₃ : R}
    (hg : g = C b₀ + C b₁ * X + C b₂ * X ^ (2 * n - 1) + C b₃ * X ^ (2 * n)) :
    IsFourTermSparse n g := by
  intro k hk0 hk1 hk2 hk3
  subst hg
  simp [coeff_C, coeff_X, coeff_C_mul, coeff_X_pow, hk0, hk1.symm, hk2, hk3]

private theorem isFourTermSparse_C_mul {R : Type*} [Semiring R] {n : ℕ} {g : R[X]} (c : R)
    (hg : IsFourTermSparse n g) : IsFourTermSparse n (C c * g) := by
  intro k hk0 hk1 hk2 hk3
  rw [coeff_C_mul, hg k hk0 hk1 hk2 hk3, mul_zero]

private theorem sum_Icc_catalan_eq (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, catalan (i - 1) * catalan (m - i) =
      if m = 0 then 0 else catalan m := by
  rcases m with _ | k
  · simp
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [catalan_succ k]
    refine Finset.sum_bij (fun i _ ↦ ⟨i - 1, ?_⟩) ?_ ?_ ?_ ?_
    · simp only [Finset.mem_Icc] at *
      omega
    · intro i _
      exact Finset.mem_univ _
    · intro i₁ hi₁ i₂ hi₂ heq
      simp only [Finset.mem_Icc] at hi₁ hi₂
      have hval := congrArg Fin.val heq
      dsimp at hval
      omega
    · intro j _
      refine ⟨(j : ℕ) + 1, ?_, ?_⟩
      · simp only [Finset.mem_Icc]
        have := j.isLt
        omega
      · ext
        simp
    · intro i hi
      simp only [Finset.mem_Icc] at hi
      have hsub : k - (i - 1) = k + 1 - i := by omega
      rw [hsub]

private theorem two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by
  have hp_prime : p.Prime := Fact.out
  have hp_ge : 2 ≤ p := hp_prime.two_le
  have hcast : ((2 : ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have hle : p ≤ 2 := Nat.le_of_dvd (by omega) h
    omega
  exact_mod_cast hcast

/-- If $f \in \mathbb{F}_p[X]$ ($p \ne 2$) satisfies $2 < n$, $f(0) = -2^{-1}$, and all nonzero
coefficients of $f^2$ occur in $\{0, 1, 2n - 1, 2n\}$, then
$f.\mathrm{coeff}\;k = C_{k - 1} (f.\mathrm{coeff}\;1)^k$ for all $1 \le k \le n$. -/
theorem catalan_coeff_of_normalized_sparse_sq {p n : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (hn : 2 < n) {f : (ZMod p)[X]} (hf0 : f.coeff 0 = -(2 : ZMod p)⁻¹)
    (hsparse : ∀ k : ℕ, k ≠ 0 → k ≠ 1 → k ≠ 2 * n - 1 → k ≠ 2 * n → (f ^ 2).coeff k = 0) :
    ∀ k : ℕ, 1 ≤ k → k ≤ n → f.coeff k = (catalan (k - 1) : ZMod p) * (f.coeff 1) ^ k := by
  have h2_ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp
  intro k hk1 hkn
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rcases eq_or_lt_of_le hk1 with rfl | hk2
    · simp [catalan_zero]
    · have hsq_zero : (f ^ 2).coeff k = 0 :=
        hsparse k (by omega) (by omega) (by omega) (by omega)
      rw [sq, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ f.coeff i * f.coeff j)]
        at hsq_zero
      have hsplit :
          ∑ i ∈ Finset.range (k + 1), f.coeff i * f.coeff (k - i) =
            f.coeff 0 * f.coeff k + f.coeff k * f.coeff 0 +
              ∑ i ∈ Finset.Icc 1 (k - 1), f.coeff i * f.coeff (k - i) := by
        rw [Finset.sum_range_succ]
        have hrange : Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) := by
          ext x
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          omega
        rw [hrange, Finset.sum_insert (by simp)]
        simp only [Nat.sub_zero, Nat.sub_self]
        ring
      rw [hsplit, hf0] at hsq_zero
      have htwo : -(2 : ZMod p)⁻¹ * f.coeff k + f.coeff k * -(2 : ZMod p)⁻¹ = -f.coeff k := by
        calc -(2 : ZMod p)⁻¹ * f.coeff k + f.coeff k * -(2 : ZMod p)⁻¹
            = -((2 : ZMod p) * (2 : ZMod p)⁻¹ * f.coeff k) := by ring
          _ = -f.coeff k := by rw [mul_inv_cancel₀ h2_ne, one_mul]
      rw [htwo] at hsq_zero
      have hfk : f.coeff k = ∑ i ∈ Finset.Icc 1 (k - 1), f.coeff i * f.coeff (k - i) := by
        linear_combination -hsq_zero
      rw [hfk]
      have hsum :
          ∑ i ∈ Finset.Icc 1 (k - 1), f.coeff i * f.coeff (k - i) =
            ∑ i ∈ Finset.Icc 1 (k - 1),
              ((catalan (i - 1) : ZMod p) * (catalan (k - 1 - i) : ZMod p)) *
                (f.coeff 1) ^ k := by
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        simp only [Finset.mem_Icc] at hi
        have hi1 := ih i (by omega) (by omega) (by omega)
        have hi2 := ih (k - i) (by omega) (by omega) (by omega)
        have hsub : k - i - 1 = k - 1 - i := by omega
        have hpow : (f.coeff 1) ^ i * (f.coeff 1) ^ (k - i) = (f.coeff 1) ^ k := by
          rw [← pow_add]
          congr 1
          omega
        rw [hi1, hi2, hsub]
        calc ((catalan (i - 1) : ZMod p) * f.coeff 1 ^ i) *
              ((catalan (k - 1 - i) : ZMod p) * f.coeff 1 ^ (k - i))
            = ((catalan (i - 1) : ZMod p) * (catalan (k - 1 - i) : ZMod p)) *
                (f.coeff 1 ^ i * f.coeff 1 ^ (k - i)) := by ring
          _ = ((catalan (i - 1) : ZMod p) * (catalan (k - 1 - i) : ZMod p)) *
                f.coeff 1 ^ k := by rw [hpow]
      rw [hsum, ← Finset.sum_mul]
      congr 1
      have hcat := sum_Icc_catalan_eq (k - 1)
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)] at hcat
      have hcat_cast := congrArg (Nat.cast (R := ZMod p)) hcat
      push_cast at hcat_cast
      exact hcat_cast

/-- For a prime $p$ and $2 < n$ with $2n < p$, if $f \in \mathbb{F}_p[X]$ satisfies
$f(X)^2 = b_0 + b_1 X + b_{2n - 1} X^{2n - 1} + b_{2n} X^{2n}$, then $f$ is a monomial
$C c \cdot X^m$. -/
theorem exists_monomial_of_sq_eq_four_monomials {p n : ℕ} [Fact p.Prime] (hn : 2 < n)
    (h2n : 2 * n < p) {f : (ZMod p)[X]} {b₀ b₁ b₂ b₃ : ZMod p}
    (hf_sq : f ^ 2 = C b₀ + C b₁ * X + C b₂ * X ^ (2 * n - 1) + C b₃ * X ^ (2 * n)) :
    ∃ (c : ZMod p) (m : ℕ), f = C c * X ^ m := by
  have hp2 : p ≠ 2 := by omega
  have h2_ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp2
  by_cases hf_zero : f = 0
  · exact ⟨0, 0, by simp [hf_zero]⟩
  have hsparse : IsFourTermSparse n (f ^ 2) := isFourTermSparse_of_eq hf_sq
  have hsq_deg : (f ^ 2).natDegree ≤ 2 * n := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
    exact hsparse k (by omega) (by omega) (by omega) (by omega)
  have hf_deg : f.natDegree ≤ n := by
    have h2deg : (f ^ 2).natDegree = 2 * f.natDegree := by
      rw [sq, natDegree_mul hf_zero hf_zero]
      omega
    omega
  have hex_m : ∃ i : ℕ, f.coeff i ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hf_zero (by ext i; simp [hall i])
  let m := Nat.find hex_m
  have hm_ne : f.coeff m ≠ 0 := Nat.find_spec hex_m
  have hm_min : ∀ i < m, f.coeff i = 0 := fun i hi ↦ not_not.mp (Nat.find_min hex_m hi)
  have hcoeff_2m : (f ^ 2).coeff (2 * m) = (f.coeff m) ^ 2 := by
    rw [sq, coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ f.coeff i * f.coeff j)]
    rw [Finset.sum_eq_single m]
    · have hsub : 2 * m - m = m := by omega
      rw [hsub, sq]
    · intro i hi hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [hm_min i hlt, zero_mul]
      · simp only [Finset.mem_range] at hi
        have hlt' : 2 * m - i < m := by omega
        rw [hm_min (2 * m - i) hlt', mul_zero]
    · intro hm_mem
      exact False.elim (hm_mem (Finset.mem_range.mpr (by omega)))
  have h2m_ne : (f ^ 2).coeff (2 * m) ≠ 0 := by
    rw [hcoeff_2m]
    exact pow_ne_zero 2 hm_ne
  have hm_zero_or_n : m = 0 ∨ m = n := by
    by_contra hnot
    push Not at hnot
    exact h2m_ne (hsparse (2 * m) (by omega) (by omega) (by omega) (by omega))
  rcases hm_zero_or_n with hm0 | rfl
  · have ha0 : f.coeff 0 ≠ 0 := hm0 ▸ hm_ne
    by_cases hconst : ∀ i : ℕ, 1 ≤ i → f.coeff i = 0
    · refine ⟨f.coeff 0, 0, ?_⟩
      ext k
      rcases k with _ | k
      · simp
      · simp [hconst (k + 1) (by omega)]
    · exfalso
      push Not at hconst
      let scale : ZMod p := -(2 * f.coeff 0)⁻¹
      have hscale_ne : scale ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (mul_ne_zero h2_ne ha0))
      let g : (ZMod p)[X] := C scale * f
      have hg0 : g.coeff 0 = -(2 : ZMod p)⁻¹ := by
        rw [coeff_C_mul]
        dsimp [scale]
        field_simp [h2_ne, ha0]
      have hg_deg : g.natDegree ≤ n := le_trans (natDegree_C_mul_le _ _) hf_deg
      have hg_sparse : IsFourTermSparse n (g ^ 2) := by
        have hgsq : g ^ 2 = C (scale ^ 2) * (f ^ 2) := by
          dsimp [g]
          rw [mul_pow, ← C_pow]
        rw [hgsq]
        exact isFourTermSparse_C_mul (scale ^ 2) hsparse
      have hex_l : ∃ i : ℕ, 1 ≤ i ∧ g.coeff i ≠ 0 := by
        obtain ⟨i, hi1, hfi⟩ := hconst
        exact ⟨i, hi1, by rw [coeff_C_mul]; exact mul_ne_zero hscale_ne hfi⟩
      let l := Nat.find hex_l
      have hl_spec : 1 ≤ l ∧ g.coeff l ≠ 0 := Nat.find_spec hex_l
      have hl_le : l ≤ n := le_trans (le_natDegree_of_ne_zero hl_spec.2) hg_deg
      have hl_min : ∀ i : ℕ, 1 ≤ i → i < l → g.coeff i = 0 :=
        fun i hi1 hil ↦ not_not.mp fun hni ↦ Nat.find_min hex_l hil ⟨hi1, hni⟩
      have hcoeff_l : (g ^ 2).coeff l = -g.coeff l := by
        rw [sq, coeff_mul,
          Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ g.coeff i * g.coeff j)]
        have hsplit :
            ∑ i ∈ Finset.range (l + 1), g.coeff i * g.coeff (l - i) =
              g.coeff 0 * g.coeff l + g.coeff l * g.coeff 0 +
                ∑ i ∈ Finset.Icc 1 (l - 1), g.coeff i * g.coeff (l - i) := by
          rw [Finset.sum_range_succ]
          have hrange : Finset.range l = insert 0 (Finset.Icc 1 (l - 1)) := by
            ext x
            simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
            have := hl_spec.1
            omega
          rw [hrange, Finset.sum_insert (by simp)]
          simp only [Nat.sub_zero, Nat.sub_self]
          ring
        rw [hsplit, hg0]
        have hvan : ∑ i ∈ Finset.Icc 1 (l - 1), g.coeff i * g.coeff (l - i) = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          simp only [Finset.mem_Icc] at hi
          rw [hl_min i hi.1 (by omega), zero_mul]
        rw [hvan, add_zero]
        calc -(2 : ZMod p)⁻¹ * g.coeff l + g.coeff l * -(2 : ZMod p)⁻¹
            = -((2 : ZMod p) * (2 : ZMod p)⁻¹ * g.coeff l) := by ring
          _ = -g.coeff l := by rw [mul_inv_cancel₀ h2_ne, one_mul]
      have hl_eq_one : l = 1 := by
        by_contra hl1
        have hsq_l_zero : (g ^ 2).coeff l = 0 := by
          have := hl_spec.1
          exact hg_sparse l (by omega) hl1 (by omega) (by omega)
        rw [hcoeff_l, neg_eq_zero] at hsq_l_zero
        exact hl_spec.2 hsq_l_zero
      have hg1_ne : g.coeff 1 ≠ 0 := hl_eq_one ▸ hl_spec.2
      have hcat_g := catalan_coeff_of_normalized_sparse_sq hp2 hn hg0 hg_sparse
      have hnp1_zero : (g ^ 2).coeff (n + 1) = 0 :=
        hg_sparse (n + 1) (by omega) (by omega) (by omega) (by omega)
      rw [sq, coeff_mul,
        Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦ g.coeff i * g.coeff j)] at hnp1_zero
      have hg_above : ∀ j > n, g.coeff j = 0 := fun j hj ↦
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hg_deg hj)
      have hsplit_n :
          ∑ i ∈ Finset.range (n + 2), g.coeff i * g.coeff (n + 1 - i) =
            ∑ i ∈ Finset.Icc 1 n, g.coeff i * g.coeff (n + 1 - i) := by
        rw [Finset.sum_range_succ, hg_above (n + 1) (by omega), zero_mul, add_zero]
        have hrange : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
          ext x
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
          omega
        rw [hrange, Finset.sum_insert (by simp), Nat.sub_zero, hg_above (n + 1) (by omega),
          mul_zero, zero_add]
      rw [hsplit_n] at hnp1_zero
      have hsum_cat :
          ∑ i ∈ Finset.Icc 1 n, g.coeff i * g.coeff (n + 1 - i) =
            (catalan n : ZMod p) * (g.coeff 1) ^ (n + 1) := by
        have hterms :
            ∑ i ∈ Finset.Icc 1 n, g.coeff i * g.coeff (n + 1 - i) =
              ∑ i ∈ Finset.Icc 1 n,
                ((catalan (i - 1) : ZMod p) * (catalan (n - i) : ZMod p)) *
                  (g.coeff 1) ^ (n + 1) := by
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          simp only [Finset.mem_Icc] at hi
          have hi1 := hcat_g i hi.1 hi.2
          have hi2 := hcat_g (n + 1 - i) (by omega) (by omega)
          have hsub : n + 1 - i - 1 = n - i := by omega
          have hpow : g.coeff 1 ^ i * g.coeff 1 ^ (n + 1 - i) = g.coeff 1 ^ (n + 1) := by
            rw [← pow_add]
            congr 1
            omega
          rw [hi1, hi2, hsub]
          calc ((catalan (i - 1) : ZMod p) * g.coeff 1 ^ i) *
                ((catalan (n - i) : ZMod p) * g.coeff 1 ^ (n + 1 - i))
              = ((catalan (i - 1) : ZMod p) * (catalan (n - i) : ZMod p)) *
                  (g.coeff 1 ^ i * g.coeff 1 ^ (n + 1 - i)) := by ring
            _ = ((catalan (i - 1) : ZMod p) * (catalan (n - i) : ZMod p)) *
                  g.coeff 1 ^ (n + 1) := by rw [hpow]
        rw [hterms, ← Finset.sum_mul]
        congr 1
        have hcat := sum_Icc_catalan_eq n
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)] at hcat
        have hcat_cast := congrArg (Nat.cast (R := ZMod p)) hcat
        push_cast at hcat_cast
        exact hcat_cast
      rw [hsum_cat] at hnp1_zero
      exact mul_ne_zero (catalan_natCast_ne_zero_mod_prime h2n) (pow_ne_zero (n + 1) hg1_ne)
        hnp1_zero
  · refine ⟨f.coeff m, m, ?_⟩
    ext k
    simp only [coeff_C_mul, coeff_X_pow]
    rcases lt_trichotomy k m with hlt | rfl | hgt
    · rw [hm_min k hlt, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), mul_zero]
    · simp
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hf_deg hgt),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), mul_zero]

end Papers.arxiv_2511_22881
