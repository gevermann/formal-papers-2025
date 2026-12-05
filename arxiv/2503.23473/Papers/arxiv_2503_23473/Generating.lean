module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Heterogeneous
   Stirling numbers and heterogeneous Bell polynomials", arXiv:2503.23473 (v1),
   https://arxiv.org/abs/2503.23473v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23473.Stirling
public import PaperLib.Combinatorics.Enumerative.DegenerateBell
public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.Combinatorics.Enumerative.StirlingGenerating

import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Exponential Generating Functions for Heterogeneous Stirling Numbers

Formal power-series and convergent real-analytic exponential generating functions for the
heterogeneous Stirling numbers of the second kind $H_\lambda(n, k)$ and of the first kind
$G_\lambda(n, k)$.

## Main declarations

- `hetStirlingSecondPow`, `degExp_neg_one_rescale_neg_one_eq_degExp_neg_one`,
  `degExp_neg_one_rescale_neg_one_sub_one_pow`, `hetStirlingSecondPow_eq_inv_factorial_smul`,
  `hasSum_heterogeneousStirlingSecond_div_factorial`,
  `tsum_heterogeneousStirlingSecond_add_div_factorial`: formal and real exponential generating
  series $\frac{1}{k!}(e_\lambda^{-1}(-t) - 1)^k = \sum_{n=k}^\infty H_\lambda(n, k)\frac{t^n}{n!}$.
- `kimDegLog`, `C_mul_kimDegLog`, `derivative_kimDegLog`, `one_add_X_mul_derivative_kimDegLog_neg`,
  `hetStirlingFirstPow`, `one_add_X_mul_derivative_hetStirlingFirstPow_succ`,
  `kimDegLog_neg_pow_eq_factorial_smul_hetStirlingFirstPow`,
  `hetStirlingFirstPow_eq_inv_factorial_smul_kimDegLog_neg_pow`, `realKimDegLog`,
  `hasSum_heterogeneousStirlingFirst_div_factorial`,
  `tsum_heterogeneousStirlingFirst_add_div_factorial`: degenerate logarithm $\log_\lambda(1 + t)$
  and formal and real exponential generating series
  $\frac{1}{k!}(\log_{-\lambda}(1 + t))^k = \sum_{n=k}^\infty G_\lambda(n, k)\frac{t^n}{n!}$.

## Source correspondence

Source file: `main.tex` (`arXiv:2503.23473v1`, Sections 1 and 2):

- Eq. `\eqref{15}`, `\eqref{16}`, Theorem 2.1:
  `hetStirlingSecondPow`, `degExp_neg_one_rescale_neg_one_sub_one_pow`,
  `hetStirlingSecondPow_eq_inv_factorial_smul`,
  `hasSum_heterogeneousStirlingSecond_div_factorial`,
  `tsum_heterogeneousStirlingSecond_add_div_factorial`.
- Section 1 (`\log_\lambda(1 + t)`), Eq. `\eqref{21}`, `\eqref{22}`, Theorem 2.4:
  `kimDegLog`, `C_mul_kimDegLog`, `hetStirlingFirstPow`,
  `kimDegLog_neg_pow_eq_factorial_smul_hetStirlingFirstPow`,
  `hetStirlingFirstPow_eq_inv_factorial_smul_kimDegLog_neg_pow`, `realKimDegLog`,
  `hasSum_heterogeneousStirlingFirst_div_factorial`,
  `tsum_heterogeneousStirlingFirst_add_div_factorial`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_23473

open Finset PowerSeries
open scoped PowerSeries

/-! ### Formal EGF for heterogeneous Stirling numbers of the second kind (Theorem 2.1) -/

section HetStirlingSecondSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The $k$-th formal exponential generating series
$\sum_{n=0}^{\infty} \frac{H_\lambda(n, k)}{n!} X^n \in R\llbracket X \rrbracket$
of the heterogeneous Stirling numbers of the second kind over a commutative $\mathbb{Q}$-algebra
$R$. -/
def hetStirlingSecondPow (lam : R) (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R (1 / (n.factorial : ℚ)) * heterogeneousStirlingSecond lam n k

variable {R}

/-- Unfolding identity for `hetStirlingSecondPow`. -/
theorem hetStirlingSecondPow_def (lam : R) (k : ℕ) :
    hetStirlingSecondPow R lam k =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * heterogeneousStirlingSecond lam n k := rfl

/-- Coefficient of $X^n$ in `hetStirlingSecondPow R lam k`. -/
@[simp, grind =] theorem coeff_hetStirlingSecondPow (lam : R) (k n : ℕ) :
    PowerSeries.coeff n (hetStirlingSecondPow R lam k) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * heterogeneousStirlingSecond lam n k :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `hetStirlingSecondPow R lam k`. -/
@[simp] theorem constantCoeff_hetStirlingSecondPow (lam : R) (k : ℕ) :
    PowerSeries.constantCoeff (hetStirlingSecondPow R lam k) = if k = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_hetStirlingSecondPow]
  cases k <;> simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `hetStirlingSecondPow`. -/
@[simp] theorem map_hetStirlingSecondPow {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) (k : ℕ) :
    PowerSeries.map f (hetStirlingSecondPow R lam k) = hetStirlingSecondPow S (f lam) k := by
  ext n; simp [RingHom.map_rat_algebraMap, map_heterogeneousStirlingSecond]

/-- Base case `hetStirlingSecondPow R lam 0 = 1`. -/
@[simp] theorem hetStirlingSecondPow_zero (lam : R) :
    hetStirlingSecondPow R lam 0 = 1 := by
  ext n; cases n <;> simp

/-- Bridge identifying `hetStirlingSecondPow R lam k` with `degStirlingSecondPow R (-lam) k`. -/
theorem hetStirlingSecondPow_eq_degStirlingSecondPow_neg (lam : R) (k : ℕ) :
    hetStirlingSecondPow R lam k = PowerSeries.degStirlingSecondPow R (-lam) k := by
  ext n; simp [heterogeneousStirlingSecond_def]

/-- Specialization at $\lambda = 0$: `hetStirlingSecondPow R 0 k = stirlingSecondPow R k`. -/
@[simp] theorem hetStirlingSecondPow_zero_left (k : ℕ) :
    hetStirlingSecondPow R 0 k = PowerSeries.stirlingSecondPow R k := by
  rw [hetStirlingSecondPow_eq_degStirlingSecondPow_neg, neg_zero,
    PowerSeries.degStirlingSecondPow_zero_left]

/-- Formal series identity $e_\lambda^{-1}(-X) = e_{-\lambda}^1(X)$
in $R\llbracket X \rrbracket$. -/
theorem degExp_neg_one_rescale_neg_one_eq_degExp_neg_one (lam : R) :
    (PowerSeries.degExp lam (-1)).rescale (-1) = PowerSeries.degExp (-lam) 1 := by
  ext n
  have h2n : (-1 : R) ^ (n * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_degExp, Algebra.smul_def,
    degenerateDescFactorial_neg_arg,
    degenerateAscFactorial_eq_degenerateDescFactorial_neg]
  calc
    (-1 : R) ^ n * (algebraMap ℚ R (n.factorial : ℚ)⁻¹ *
        ((-1 : R) ^ n * degenerateDescFactorial (-lam) 1 n))
        = (algebraMap ℚ R (n.factorial : ℚ)⁻¹ * degenerateDescFactorial (-lam) 1 n) *
            ((-1 : R) ^ (n * 2)) := by rw [mul_two, pow_add]; ring
    _ = algebraMap ℚ R (n.factorial : ℚ)⁻¹ * degenerateDescFactorial (-lam) 1 n := by
          rw [h2n, mul_one]

/-- Formal exponential generating identity
$(e_\lambda^{-1}(-X) - 1)^k = k!\, \sum_{n=0}^{\infty} \frac{H_\lambda(n, k)}{n!} X^n$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem degExp_neg_one_rescale_neg_one_sub_one_pow (lam : R) (k : ℕ) :
    ((PowerSeries.degExp lam (-1)).rescale (-1) - 1) ^ k =
      (k.factorial : R) • hetStirlingSecondPow R lam k := by
  rw [degExp_neg_one_rescale_neg_one_eq_degExp_neg_one,
    hetStirlingSecondPow_eq_degStirlingSecondPow_neg]
  exact PowerSeries.degExp_one_sub_one_pow (-lam) k

/-- Divided formal exponential generating identity
$\sum_{n=0}^{\infty} \frac{H_\lambda(n, k)}{n!} X^n = \frac{1}{k!} (e_\lambda^{-1}(-X) - 1)^k$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem hetStirlingSecondPow_eq_inv_factorial_smul (lam : R) (k : ℕ) :
    hetStirlingSecondPow R lam k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) •
        ((PowerSeries.degExp lam (-1)).rescale (-1) - 1) ^ k := by
  rw [degExp_neg_one_rescale_neg_one_sub_one_pow, smul_smul, ← map_natCast (algebraMap ℚ R),
    ← map_mul, one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one,
    one_smul]

end HetStirlingSecondSeries

/-! ### Convergent real EGF for heterogeneous Stirling numbers of the second kind -/

section RealHetStirlingSecondSeries

/-- Reflection identity $e_\lambda^{-1}(-t) = e_{-\lambda}^1(t)$ on $\mathbb{R}$. -/
theorem degenerateExp_neg_one_neg_eq (lam t : ℝ) :
    Real.degenerateExp lam (-1) (-t) = Real.degenerateExp (-lam) 1 t := by
  by_cases hlam : lam = 0
  · subst hlam; simp
  · have hneg : -lam ≠ 0 := neg_ne_zero.mpr hlam
    simp only [Real.degenerateExp_of_ne_zero hlam, Real.degenerateExp_of_ne_zero hneg]
    congr 1 <;> ring

/-- Convergent real exponential generating series
$\sum_{n=0}^{\infty} H_\lambda(n, k) \frac{t^n}{n!} = \frac{1}{k!} (e_\lambda^{-1}(-t) - 1)^k$
for all $\lambda, t \in \mathbb{R}$ with $|\lambda t| < 1$. -/
theorem hasSum_heterogeneousStirlingSecond_div_factorial (lam : ℝ) (k : ℕ) {t : ℝ}
    (ht : |lam * t| < 1) :
    HasSum (fun n : ℕ ↦ heterogeneousStirlingSecond lam n k * (t ^ n / (n.factorial : ℝ)))
      ((Real.degenerateExp lam (-1) (-t) - 1) ^ k / (k.factorial : ℝ)) := by
  have hneg : |(-lam) * t| < 1 := by simpa [neg_mul, abs_neg] using ht
  have hpos : 0 < 1 + (-lam) * t := by linarith [(abs_lt.mp hneg).1]
  have hdegpow : ∀ j : ℕ, (Real.degenerateExp (-lam) 1 t) ^ j =
      Real.degenerateExp (-lam) (j : ℝ) t := fun j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, ih, ← Real.degenerateExp_add _ _ _ hpos, Nat.cast_succ]
  have hbin : (Real.degenerateExp lam (-1) (-t) - 1) ^ k =
      ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) * Real.degenerateExp (-lam) (j : ℝ) t := by
    rw [degenerateExp_neg_one_neg_eq, sub_eq_add_neg, add_pow]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hdegpow]; ring
  have hsum : HasSum (fun n : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) *
          (degenerateDescFactorial (-lam) (j : ℝ) n * (t ^ n / (n.factorial : ℝ))))
      ((Real.degenerateExp lam (-1) (-t) - 1) ^ k) := by
    rw [hbin]; exact hasSum_sum fun j _ ↦ (Real.hasSum_degenerateExp hneg).mul_left _
  have hterm : (fun n : ℕ ↦ ∑ j ∈ Finset.range (k + 1),
        ((k.choose j : ℝ) * (-1 : ℝ) ^ (k - j)) *
          (degenerateDescFactorial (-lam) (j : ℝ) n * (t ^ n / (n.factorial : ℝ)))) =
      fun n : ℕ ↦ (k.factorial : ℝ) *
        (heterogeneousStirlingSecond lam n k * (t ^ n / (n.factorial : ℝ))) := by
    funext n; simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, ← factorial_mul_degenerateStirlingSecond_eq_sum (-lam) n k]
    simp [heterogeneousStirlingSecond_def, mul_assoc]
  rw [hterm] at hsum
  have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  simpa [mul_div_cancel_left₀ _ hk0] using hsum.div_const (k.factorial : ℝ)

/-- `tsum` form starting at $n = k$:
$\frac{1}{k!} (e_\lambda^{-1}(-t) - 1)^k =
\sum_{n=0}^{\infty} H_\lambda(n + k, k) \frac{t^{n + k}}{(n + k)!}$
for all $\lambda, t \in \mathbb{R}$ with $|\lambda t| < 1$. -/
theorem tsum_heterogeneousStirlingSecond_add_div_factorial (lam : ℝ) (k : ℕ) {t : ℝ}
    (ht : |lam * t| < 1) :
    (Real.degenerateExp lam (-1) (-t) - 1) ^ k / (k.factorial : ℝ) =
      ∑' n : ℕ, heterogeneousStirlingSecond lam (n + k) k *
        (t ^ (n + k) / ((n + k).factorial : ℝ)) := by
  have h := hasSum_heterogeneousStirlingSecond_div_factorial lam k ht
  rw [← hasSum_nat_add_iff' k] at h
  have hlow : ∑ i ∈ Finset.range k,
      heterogeneousStirlingSecond lam i k * (t ^ i / (i.factorial : ℝ)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [heterogeneousStirlingSecond_eq_zero_of_lt lam (Finset.mem_range.mp hi), zero_mul]
  rw [hlow, sub_zero] at h
  exact h.tsum_eq.symm

end RealHetStirlingSecondSeries

/-! ### Degenerate logarithm and EGF for heterogeneous Stirling numbers of the first kind -/

section KimDegLogAndFirstSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The formal degenerate logarithm series
$\log_\lambda(1 + X) = \sum_{n=1}^{\infty} \left(\prod_{j=1}^{n-1} (\lambda - j)\right)
\frac{X^n}{n!} \in R\llbracket X \rrbracket$,
the compositional inverse of $e_\lambda(X) - 1$ over any commutative $\mathbb{Q}$-algebra $R$. -/
def kimDegLog (lam : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 0
    else algebraMap ℚ R (1 / (n.factorial : ℚ)) * (∏ j ∈ Finset.Ico 1 n, (lam - (j : R)))

/-- The $k$-th formal exponential generating series
$\sum_{n=0}^{\infty} \frac{G_\lambda(n, k)}{n!} X^n \in R\llbracket X \rrbracket$
of the heterogeneous Stirling numbers of the first kind over a commutative $\mathbb{Q}$-algebra
$R$. -/
def hetStirlingFirstPow (lam : R) (k : ℕ) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦
    algebraMap ℚ R (1 / (n.factorial : ℚ)) * heterogeneousStirlingFirst lam n k

variable {R}

/-- Unfolding identity for `kimDegLog`. -/
theorem kimDegLog_def (lam : R) :
    kimDegLog R lam =
      PowerSeries.mk fun n ↦
        if n = 0 then 0
        else algebraMap ℚ R (1 / (n.factorial : ℚ)) * (∏ j ∈ Finset.Ico 1 n, (lam - (j : R))) :=
  rfl

/-- Constant coefficient of `kimDegLog R lam` is zero. -/
@[simp, grind =] theorem coeff_kimDegLog_zero (lam : R) :
    PowerSeries.coeff 0 (kimDegLog R lam) = 0 := by
  simp [kimDegLog_def]

/-- Positive coefficient of $X^{n + 1}$ in `kimDegLog R lam`. -/
@[simp, grind =] theorem coeff_kimDegLog_succ (lam : R) (n : ℕ) :
    PowerSeries.coeff (n + 1) (kimDegLog R lam) =
      algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) *
        (∏ j ∈ Finset.Ico 1 (n + 1), (lam - (j : R))) := by
  simp [kimDegLog_def]

/-- Constant term of `kimDegLog R lam`. -/
@[simp] theorem constantCoeff_kimDegLog (lam : R) :
    PowerSeries.constantCoeff (kimDegLog R lam) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_kimDegLog_zero]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `kimDegLog`. -/
@[simp] theorem map_kimDegLog {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) :
    PowerSeries.map f (kimDegLog R lam) = kimDegLog S (f lam) := by
  ext n
  cases n with
  | zero => simp
  | succ n => simp [RingHom.map_rat_algebraMap, map_prod]

/-- Specialization at $\lambda = 0$: $\log_0(1 + X) = \log(1 + X)$. -/
@[simp] theorem kimDegLog_zero : kimDegLog R 0 = PowerSeries.log R := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [coeff_kimDegLog_succ, zero_sub, PowerSeries.coeff_log, Nat.add_eq_zero_iff,
      one_ne_zero, and_false, ↓reduceIte]
    have hprod : (∏ j ∈ Finset.Ico 1 (n + 1), -(j : R)) =
        (-1 : R) ^ n * (n.factorial : R) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ n + 1), ih, Nat.factorial_succ]
        push_cast
        rw [pow_succ']
        ring
    rw [hprod, ← map_natCast (algebraMap ℚ R), ← mul_assoc, mul_comm (algebraMap ℚ R _),
      mul_assoc, ← map_mul, Nat.factorial_succ]
    push_cast
    have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hq : ((-1 : ℚ) ^ (n + 1 + 1) / ((n : ℚ) + 1)) =
        (-1 : ℚ) ^ n * ((1 / (((n : ℚ) + 1) * (n.factorial : ℚ))) * (n.factorial : ℚ)) := by
      rw [add_assoc, pow_add]
      norm_num
      field_simp
    rw [hq, map_mul, map_mul, map_pow, map_neg, map_one, map_natCast]

/-- Specialization at $\lambda = 1$: $\log_1(1 + X) = X$. -/
@[simp] theorem kimDegLog_one : kimDegLog R 1 = PowerSeries.X := by
  ext n
  rcases n with _ | (_ | n)
  · simp
  · simp [PowerSeries.coeff_X]
  · simp only [coeff_kimDegLog_succ, PowerSeries.coeff_X]
    have hmem : 1 ∈ Finset.Ico 1 (n + 1 + 1) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
    rw [Finset.prod_eq_zero hmem (by simp), mul_zero]
    split_ifs with h
    · omega
    · rfl

/-- Algebraic identity $\lambda \log_\lambda(1 + X) = e_1^\lambda(X) - 1$ in
$R\llbracket X \rrbracket$. -/
theorem C_mul_kimDegLog (lam : R) :
    PowerSeries.C lam * kimDegLog R lam = PowerSeries.degExp 1 lam - 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    simp only [PowerSeries.coeff_C_mul, coeff_kimDegLog_succ, map_sub, PowerSeries.coeff_degExp,
      PowerSeries.coeff_one, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero,
      Algebra.smul_def]
    have hprod : lam * (∏ j ∈ Finset.Ico 1 (n + 1), (lam - (j : R))) =
        degenerateDescFactorial (1 : R) lam (n + 1) := by
      rw [degenerateDescFactorial_def, Finset.prod_range_succ']
      simp only [Nat.cast_zero, sub_zero, mul_one]
      have hbij : (∏ j ∈ Finset.Ico 1 (n + 1), (lam - (j : R))) =
          ∏ x ∈ Finset.range n, (lam - ((x + 1 : ℕ) : R) * 1) := by
        refine Finset.prod_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ico] at hj; exact Finset.mem_range.mpr (by omega)
        · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Ico] at hj₁ hj₂; omega
        · intro m hm; rw [Finset.mem_range] at hm
          exact ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; rw [Finset.mem_Ico] at hj
          rw [Nat.sub_add_cancel hj.1, mul_one]
      rw [hbij]
      simp only [mul_one]
      ring
    calc
      lam * (algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) *
          ∏ j ∈ Finset.Ico 1 (n + 1), (lam - (j : R)))
          = algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) *
              (lam * ∏ j ∈ Finset.Ico 1 (n + 1), (lam - (j : R))) := by ring
      _ = algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ *
            degenerateDescFactorial (1 : R) lam (n + 1) := by
          rw [hprod, one_div]

/-- Formal derivative identity $\frac{\mathrm{d}}{\mathrm{d}X} \log_\lambda(1 + X) =
e_1^{\lambda - 1}(X)$ in $R\llbracket X \rrbracket$. -/
theorem derivative_kimDegLog (lam : R) :
    PowerSeries.derivative (kimDegLog R lam) = PowerSeries.degExp 1 (lam - 1) := by
  ext n
  simp only [PowerSeries.coeff_derivative, coeff_kimDegLog_succ, PowerSeries.coeff_degExp,
    Algebra.smul_def]
  have hprod : (∏ j ∈ Finset.Ico 1 (n + 1), (lam - (j : R))) =
      degenerateDescFactorial (1 : R) (lam - 1) n := by
    rw [degenerateDescFactorial_def]
    refine Finset.prod_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Ico] at hj; exact Finset.mem_range.mpr (by omega)
    · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Ico] at hj₁ hj₂; omega
    · intro m hm; rw [Finset.mem_range] at hm
      exact ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj; rw [Finset.mem_Ico] at hj
      rw [mul_one, Nat.cast_sub hj.1, Nat.cast_one]
      ring
  rw [hprod, ← map_natCast (algebraMap ℚ R), Nat.factorial_succ]
  push_cast
  have hn : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  calc
    algebraMap ℚ R (1 / (((n : ℚ) + 1) * (n.factorial : ℚ))) *
        degenerateDescFactorial (1 : R) (lam - 1) n * ((n : R) + 1)
        = (algebraMap ℚ R (1 / (((n : ℚ) + 1) * (n.factorial : ℚ))) *
            algebraMap ℚ R ((n : ℚ) + 1)) * degenerateDescFactorial (1 : R) (lam - 1) n := by
          simp only [map_add, map_natCast, map_one]; ring
    _ = algebraMap ℚ R (n.factorial : ℚ)⁻¹ * degenerateDescFactorial (1 : R) (lam - 1) n := by
          rw [← map_mul]; congr 2; field_simp

private lemma degExp_one_one : PowerSeries.degExp (1 : R) 1 = 1 + PowerSeries.X := by
  ext n
  rcases n with _ | (_ | n)
  · simp
  · simp [PowerSeries.coeff_X]
  · simp only [PowerSeries.coeff_degExp, map_add, PowerSeries.coeff_one, PowerSeries.coeff_X,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Algebra.smul_def]
    have hzero : degenerateDescFactorial (1 : R) 1 (n + 1 + 1) = 0 := by
      rw [degenerateDescFactorial_def]
      refine Finset.prod_eq_zero (Finset.mem_range.mpr (by omega : 1 < n + 1 + 1)) ?_
      simp
    rw [hzero, mul_zero]
    simp

/-- First-order linear ODE
$(1 + X)\frac{\mathrm{d}}{\mathrm{d}X}\log_{-\lambda}(1 + X) = -\lambda \log_{-\lambda}(1 + X) + 1$
satisfied by $\log_{-\lambda}(1 + X)$ in $R\llbracket X \rrbracket$. -/
theorem one_add_X_mul_derivative_kimDegLog_neg (lam : R) :
    (1 + PowerSeries.X) * PowerSeries.derivative (kimDegLog R (-lam)) =
      PowerSeries.C (-lam) * kimDegLog R (-lam) + 1 := by
  rw [derivative_kimDegLog, ← degExp_one_one, ← PowerSeries.degExp_add, add_sub_cancel,
    C_mul_kimDegLog, sub_add_cancel]

/-- Unfolding identity for `hetStirlingFirstPow`. -/
theorem hetStirlingFirstPow_def (lam : R) (k : ℕ) :
    hetStirlingFirstPow R lam k =
      PowerSeries.mk fun n ↦
        algebraMap ℚ R (1 / (n.factorial : ℚ)) * heterogeneousStirlingFirst lam n k := rfl

/-- Coefficient of $X^n$ in `hetStirlingFirstPow R lam k`. -/
@[simp, grind =] theorem coeff_hetStirlingFirstPow (lam : R) (k n : ℕ) :
    PowerSeries.coeff n (hetStirlingFirstPow R lam k) =
      algebraMap ℚ R (1 / (n.factorial : ℚ)) * heterogeneousStirlingFirst lam n k :=
  PowerSeries.coeff_mk _ _

/-- Constant term of `hetStirlingFirstPow R lam k`. -/
@[simp] theorem constantCoeff_hetStirlingFirstPow (lam : R) (k : ℕ) :
    PowerSeries.constantCoeff (hetStirlingFirstPow R lam k) = if k = 0 then 1 else 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_hetStirlingFirstPow]
  cases k <;> simp

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `hetStirlingFirstPow`. -/
@[simp] theorem map_hetStirlingFirstPow {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) (k : ℕ) :
    PowerSeries.map f (hetStirlingFirstPow R lam k) = hetStirlingFirstPow S (f lam) k := by
  ext n; simp [RingHom.map_rat_algebraMap, map_heterogeneousStirlingFirst]

/-- Base case `hetStirlingFirstPow R lam 0 = 1`. -/
@[simp] theorem hetStirlingFirstPow_zero (lam : R) :
    hetStirlingFirstPow R lam 0 = 1 := by
  ext n; cases n <;> simp

/-- Specialization at $\lambda = 0$: `hetStirlingFirstPow R 0 k = stirlingFirstPow R k`. -/
@[simp] theorem hetStirlingFirstPow_zero_left (k : ℕ) :
    hetStirlingFirstPow R 0 k = PowerSeries.stirlingFirstPow R k := by
  ext n
  simp only [coeff_hetStirlingFirstPow, heterogeneousStirlingFirst_zero_left,
    PowerSeries.coeff_stirlingFirstPow]
  rw [← map_intCast (algebraMap ℚ R), ← map_mul]; congr 1; ring

/-- Differential recurrence
$(1 + X)\frac{\mathrm{d}}{\mathrm{d}X} G_{k + 1} = G_k - (k + 1)\lambda\, G_{k + 1}$
for `hetStirlingFirstPow` in $R\llbracket X \rrbracket$. -/
theorem one_add_X_mul_derivative_hetStirlingFirstPow_succ (lam : R) (k : ℕ) :
    (1 + PowerSeries.X) * PowerSeries.derivative (hetStirlingFirstPow R lam (k + 1)) =
      hetStirlingFirstPow R lam k -
        ((k + 1 : R) * lam) • hetStirlingFirstPow R lam (k + 1) := by
  ext n
  cases n with
  | zero =>
    simp only [add_mul, one_mul, map_add, PowerSeries.coeff_zero_X_mul, add_zero,
      PowerSeries.coeff_derivative, coeff_hetStirlingFirstPow, zero_add, Nat.factorial_one,
      Nat.cast_one, ne_eq, one_ne_zero, not_false_eq_true, div_self, map_one, one_mul,
      map_sub, PowerSeries.coeff_smul, smul_eq_mul]
    cases k with
    | zero => simp
    | succ k =>
      simp [heterogeneousStirlingFirst_eq_zero_of_lt lam (by omega : 1 < k + 2)]
  | succ n =>
    simp only [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_derivative, coeff_hetStirlingFirstPow, map_sub,
      PowerSeries.coeff_smul, smul_eq_mul]
    have hfac :
        algebraMap ℚ R (1 / ((n + 1 + 1).factorial : ℚ)) * ((n + 1 + 1 : ℕ) : R) =
          algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul]
      congr 1
      rw [Nat.factorial_succ (n + 1)]
      push_cast
      have hn : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp
    have hterm1 :
        algebraMap ℚ R (1 / ((n + 1 + 1).factorial : ℚ)) *
            heterogeneousStirlingFirst lam (n + 1 + 1) (k + 1) * ((n + 1 + 1 : ℕ) : R) =
          algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) *
            heterogeneousStirlingFirst lam (n + 1 + 1) (k + 1) := by
      calc
        algebraMap ℚ R (1 / ((n + 1 + 1).factorial : ℚ)) *
            heterogeneousStirlingFirst lam (n + 1 + 1) (k + 1) * ((n + 1 + 1 : ℕ) : R)
            = (algebraMap ℚ R (1 / ((n + 1 + 1).factorial : ℚ)) * ((n + 1 + 1 : ℕ) : R)) *
                heterogeneousStirlingFirst lam (n + 1 + 1) (k + 1) := by ring
        _ = algebraMap ℚ R (1 / ((n + 1).factorial : ℚ)) *
              heterogeneousStirlingFirst lam (n + 1 + 1) (k + 1) := by rw [hfac]
    push_cast at hterm1 ⊢
    rw [hterm1, heterogeneousStirlingFirst_succ_succ]
    push_cast
    ring

private lemma eq_zero_of_one_add_X_mul_derivative_eq_mul_of_constantCoeff_zero
    {h : R⟦X⟧} (c : R)
    (hd : (1 + PowerSeries.X) * PowerSeries.derivative h = c • h)
    (hc : PowerSeries.constantCoeff h = 0) :
    h = 0 := by
  have : HasUniqueDiv R := .of_module_rat R
  ext n
  induction n with
  | zero => simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hc
  | succ n ih =>
    apply nsmul_right_injective (Nat.succ_ne_zero n)
    dsimp only
    rw [map_zero, nsmul_zero, ← Nat.cast_smul_eq_nsmul R, smul_eq_mul, Nat.cast_succ, mul_comm]
    have hcoeff := congrArg (PowerSeries.coeff n) hd
    cases n with
    | zero =>
      simp only [add_mul, one_mul, map_add, PowerSeries.coeff_zero_X_mul, add_zero,
        PowerSeries.coeff_derivative, zero_add, one_mul,
        PowerSeries.coeff_smul, smul_eq_mul, ih] at hcoeff
      simpa using hcoeff
    | succ n =>
      simp only [add_mul, one_mul, map_add, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative, PowerSeries.coeff_smul, smul_eq_mul, ih] at hcoeff
      simpa [Nat.cast_add, Nat.cast_one, mul_comm] using hcoeff

/-- Formal exponential generating identity
$(\log_{-\lambda}(1 + X))^k = k!\, \sum_{n=0}^{\infty} \frac{G_\lambda(n, k)}{n!} X^n$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem kimDegLog_neg_pow_eq_factorial_smul_hetStirlingFirstPow (lam : R) (k : ℕ) :
    (kimDegLog R (-lam)) ^ k = (k.factorial : R) • hetStirlingFirstPow R lam k := by
  induction k with
  | zero => simp
  | succ k ih =>
    set f : R⟦X⟧ := (kimDegLog R (-lam)) ^ (k + 1)
    set g : R⟦X⟧ := ((k + 1).factorial : R) • hetStirlingFirstPow R lam (k + 1)
    have hf_deriv : (1 + PowerSeries.X) * PowerSeries.derivative f =
        ((k + 1 : R) * (k.factorial : R)) • hetStirlingFirstPow R lam k -
          ((k + 1 : R) * lam) • f := by
      calc
        (1 + PowerSeries.X) * PowerSeries.derivative f
            = ((k + 1 : ℕ) : R⟦X⟧) * (kimDegLog R (-lam)) ^ k *
                ((1 + PowerSeries.X) * PowerSeries.derivative (kimDegLog R (-lam))) := by
              rw [PowerSeries.derivative_pow, Nat.add_sub_cancel]; ring
        _ = PowerSeries.C ((k + 1 : ℕ) : R) * ((k.factorial : R) • hetStirlingFirstPow R lam k) *
              (PowerSeries.C (-lam) * kimDegLog R (-lam) + 1) := by
              rw [ih, one_add_X_mul_derivative_kimDegLog_neg,
                ← map_natCast (PowerSeries.C (R := R))]
        _ = ((k + 1 : R) * (k.factorial : R)) • hetStirlingFirstPow R lam k -
              ((k + 1 : R) * lam) • f := by
              rw [mul_add, mul_one, smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, map_mul]
              have hf_eq : f = (kimDegLog R (-lam)) ^ k * kimDegLog R (-lam) := pow_succ _ k
              rw [hf_eq, ih, smul_eq_C_mul, map_neg]
              push_cast
              simp only [map_add, map_mul]
              ring
    have hg_deriv : (1 + PowerSeries.X) * PowerSeries.derivative g =
        ((k + 1 : R) * (k.factorial : R)) • hetStirlingFirstPow R lam k -
          ((k + 1 : R) * lam) • g := by
      dsimp only [g]
      rw [Derivation.map_smul, mul_smul_comm,
        one_add_X_mul_derivative_hetStirlingFirstPow_succ, smul_sub, smul_smul, smul_smul,
        Nat.factorial_succ]
      congr 1 <;> congr 1 <;> push_cast <;> ring
    have hdiff : (1 + PowerSeries.X) * PowerSeries.derivative (f - g) =
        (-((k + 1 : R) * lam)) • (f - g) := by
      rw [map_sub, mul_sub, hf_deriv, hg_deriv, neg_smul, smul_sub]
      abel
    have hc : PowerSeries.constantCoeff (f - g) = 0 := by simp [f, g]
    exact sub_eq_zero.mp
      (eq_zero_of_one_add_X_mul_derivative_eq_mul_of_constantCoeff_zero _ hdiff hc)

/-- Divided formal exponential generating identity
$\sum_{n=0}^{\infty} \frac{G_\lambda(n, k)}{n!} X^n = \frac{1}{k!} (\log_{-\lambda}(1 + X))^k$
over any commutative $\mathbb{Q}$-algebra $R$. -/
theorem hetStirlingFirstPow_eq_inv_factorial_smul_kimDegLog_neg_pow (lam : R) (k : ℕ) :
    hetStirlingFirstPow R lam k =
      algebraMap ℚ R (1 / (k.factorial : ℚ)) • (kimDegLog R (-lam)) ^ k := by
  rw [kimDegLog_neg_pow_eq_factorial_smul_hetStirlingFirstPow, smul_smul,
    ← map_natCast (algebraMap ℚ R), ← map_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one, one_smul]

end KimDegLogAndFirstSeries

/-! ### Convergent real EGF for heterogeneous Stirling numbers of the first kind -/

section RealHetStirlingFirstSeries

/-- The real degenerate logarithm $\log_\lambda(1 + t) = \frac{(1 + t)^\lambda - 1}{\lambda}$ for
$\lambda \neq 0$, extended continuously at $\lambda = 0$ by $\log_0(1 + t) = \log(1 + t)$. -/
noncomputable def realKimDegLog (lam t : ℝ) : ℝ :=
  if lam = 0 then Real.log (1 + t) else ((1 + t) ^ lam - 1) / lam

/-- Unfolding identity for `realKimDegLog`. -/
theorem realKimDegLog_def (lam t : ℝ) :
    realKimDegLog lam t =
      if lam = 0 then Real.log (1 + t) else ((1 + t) ^ lam - 1) / lam := rfl

/-- Specialization at $\lambda = 0$: $\log_0(1 + t) = \log(1 + t)$. -/
@[simp, grind =] theorem realKimDegLog_zero_left (t : ℝ) :
    realKimDegLog 0 t = Real.log (1 + t) := by simp [realKimDegLog_def]

/-- Evaluation formula $\log_\lambda(1 + t) = \frac{(1 + t)^\lambda - 1}{\lambda}$ for
$\lambda \neq 0$. -/
theorem realKimDegLog_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (t : ℝ) :
    realKimDegLog lam t = ((1 + t) ^ lam - 1) / lam := by simp [realKimDegLog_def, hlam]

/-- Taylor expansion of `realKimDegLog lam t` for $|t| < 1$. -/
theorem hasSum_realKimDegLog (lam : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ PowerSeries.coeff n (kimDegLog ℝ lam) * t ^ n) (realKimDegLog lam t) := by
  by_cases hlam : lam = 0
  · subst hlam
    simp only [kimDegLog_zero, realKimDegLog_zero_left]
    have hneg : |-t| < 1 := by simpa [abs_neg] using ht
    have hlog' := Real.hasSum_pow_div_log_of_abs_lt_one hneg
    have hsub : 1 - (-t) = 1 + t := sub_neg_eq_add 1 t
    rw [hsub] at hlog'
    rw [← hasSum_nat_add_iff' 1]
    simp only [Finset.sum_range_one, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.constantCoeff_log, zero_mul, sub_zero]
    have hlog'' : HasSum (fun n : ℕ ↦ -((-t) ^ (n + 1) / ((n : ℝ) + 1))) (Real.log (1 + t)) := by
      simpa using hlog'.neg
    refine hlog''.congr_fun fun n ↦ ?_
    simp only [PowerSeries.coeff_log, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      eq_ratCast, Rat.cast_div, Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_add,
      Rat.cast_natCast, Nat.cast_add]
    rw [neg_pow t (n + 1)]
    have hpow : (-1 : ℝ) ^ (n + 1 + 1) = -((-1 : ℝ) ^ (n + 1)) := by rw [pow_succ]; ring
    rw [hpow]
    ring
  · rw [realKimDegLog_of_ne_zero hlam]
    have hbin : HasSum (fun n : ℕ ↦ Ring.choose lam n * t ^ n) ((1 + t) ^ lam) := by
      simpa [one_mul] using Real.hasSum_choose_mul_pow lam ht
    have hsub : HasSum (fun n : ℕ ↦ Ring.choose lam n * t ^ n - if n = 0 then 1 else 0)
        ((1 + t) ^ lam - 1) := by
      refine hbin.sub ?_
      simpa using hasSum_ite_eq (0 : ℕ) (1 : ℝ)
    have hdiv := hsub.div_const lam
    refine hdiv.congr_fun fun n ↦ ?_
    cases n with
    | zero => simp
    | succ n =>
      simp only [coeff_kimDegLog_succ, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
        Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero]
      have hch : ((n + 1).factorial : ℝ) * Ring.choose lam (n + 1) =
          (descPochhammer ℝ (n + 1)).eval lam := by
        rw [← nsmul_eq_mul, ← Ring.descPochhammer_eq_factorial_smul_choose]
        induction (n + 1) with
        | zero => simp
        | succ m ih =>
          rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.smeval_mul,
            Polynomial.eval_mul, ih, Polynomial.smeval_sub, Polynomial.smeval_X,
            Polynomial.smeval_natCast]; simp
      have heval_prod : ∀ m : ℕ, (descPochhammer ℝ m).eval lam =
          ∏ i ∈ Finset.range m, (lam - (i : ℝ)) := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [descPochhammer_succ_right, Polynomial.eval_mul, ih, Polynomial.eval_sub,
            Polynomial.eval_X, Polynomial.eval_natCast, Finset.prod_range_succ]
      have hprod : (descPochhammer ℝ (n + 1)).eval lam =
          lam * ∏ j ∈ Finset.Ico 1 (n + 1), (lam - (j : ℝ)) := by
        rw [heval_prod, Finset.prod_range_succ']
        simp only [Nat.cast_zero, sub_zero]
        have hbij : (∏ j ∈ Finset.Ico 1 (n + 1), (lam - (j : ℝ))) =
            ∏ x ∈ Finset.range n, (lam - ((x + 1 : ℕ) : ℝ)) := by
          refine Finset.prod_bij (fun j _ ↦ j - 1) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_Ico] at hj; exact Finset.mem_range.mpr (by omega)
          · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_Ico] at hj₁ hj₂; omega
          · intro m hm; rw [Finset.mem_range] at hm
            exact ⟨m + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro j hj; rw [Finset.mem_Ico] at hj
            rw [Nat.sub_add_cancel hj.1]
        rw [hbij]
        ring
      have hn0 : ((n + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hch' : Ring.choose lam (n + 1) =
          (1 / ((n + 1).factorial : ℝ)) *
            (lam * ∏ j ∈ Finset.Ico 1 (n + 1), (lam - (j : ℝ))) := by
        rw [← hprod, ← hch]; field_simp [hn0]
      rw [hch']
      field_simp [hlam]

private lemma hasSum_antidiagonal_mul {f g : ℕ → ℝ} {a b : ℝ}
    (hf : HasSum f a) (hg : HasSum g b)
    (hfn : Summable (fun n ↦ ‖f n‖)) (hgn : Summable (fun n ↦ ‖g n‖)) :
    HasSum (fun n ↦ ∑ ab ∈ Finset.antidiagonal n, f ab.1 * g ab.2) (a * b) := by
  have hprod_norm : Summable (fun x : ℕ × ℕ ↦ ‖f x.1‖ * ‖g x.2‖) :=
    hfn.mul_of_nonneg hgn (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hprod : Summable (fun x : ℕ × ℕ ↦ f x.1 * g x.2) :=
    Summable.of_norm (by simpa only [norm_mul] using hprod_norm)
  have hsum : Summable (fun n ↦ ∑ ab ∈ Finset.antidiagonal n, f ab.1 * g ab.2) :=
    summable_sum_mul_antidiagonal_of_summable_mul hprod
  have hts := hf.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hg.summable hprod
  rw [hf.tsum_eq, hg.tsum_eq] at hts
  rw [hts]
  exact hsum.hasSum

/-- Convergent real exponential generating series
$\sum_{n=0}^{\infty} G_\lambda(n, k) \frac{t^n}{n!} = \frac{1}{k!} (\log_{-\lambda}(1 + t))^k$
for all $\lambda, t \in \mathbb{R}$ with $|t| < 1$. -/
theorem hasSum_heterogeneousStirlingFirst_div_factorial (lam : ℝ) (k : ℕ) {t : ℝ}
    (ht : |t| < 1) :
    HasSum (fun n : ℕ ↦ heterogeneousStirlingFirst lam n k * (t ^ n / (n.factorial : ℝ)))
      ((realKimDegLog (-lam) t) ^ k / (k.factorial : ℝ)) := by
  have hprod_le : ∀ n : ℕ, (∏ j ∈ Finset.Ico 1 (n + 1), |-lam - (j : ℝ)|) ≤
      ∏ j ∈ Finset.Ico 1 (n + 1), (|lam| + (j : ℝ)) := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ihm =>
      rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1),
        Finset.prod_Ico_succ_top (by omega : 1 ≤ m + 1)]
      refine mul_le_mul ihm ?_ (abs_nonneg _) (by positivity)
      calc
        |-lam - ((m + 1 : ℕ) : ℝ)| = |-(lam + ((m + 1 : ℕ) : ℝ))| := by congr 1; ring
        _ = |lam + ((m + 1 : ℕ) : ℝ)| := abs_neg _
        _ ≤ |lam| + |((m + 1 : ℕ) : ℝ)| := abs_add_le _ _
        _ = |lam| + ((m + 1 : ℕ) : ℝ) := by rw [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (m + 1))]
  let g : ℕ → ℝ := fun n ↦ PowerSeries.coeff n (kimDegLog ℝ (-lam)) * t ^ n
  have hlog_abs : Summable (fun n : ℕ ↦ ‖g n‖) := by
    have hneg : |-(|t|)| < 1 := by simpa [abs_neg, abs_abs] using ht
    have hmaj := hasSum_realKimDegLog (-|lam|) hneg
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hmaj.neg.summable
    dsimp only [g]
    cases n with
    | zero => simp
    | succ n =>
      rw [Real.norm_eq_abs, abs_mul, abs_pow, coeff_kimDegLog_succ, coeff_kimDegLog_succ]
      simp only [eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
      have hfac_pos : 0 < (1 / ((n + 1).factorial : ℝ)) := by positivity
      rw [abs_mul, abs_of_pos hfac_pos, Finset.abs_prod]
      have hp : -(1 / ((n + 1).factorial : ℝ) *
            (∏ j ∈ Finset.Ico 1 (n + 1), (-|lam| - (j : ℝ))) * (-|t|) ^ (n + 1)) =
          (1 / ((n + 1).factorial : ℝ)) *
            (∏ j ∈ Finset.Ico 1 (n + 1), (|lam| + (j : ℝ))) * |t| ^ (n + 1) := by
        have h1 : ∏ j ∈ Finset.Ico 1 (n + 1), (-|lam| - (j : ℝ)) =
            (-1 : ℝ) ^ n * ∏ j ∈ Finset.Ico 1 (n + 1), (|lam| + (j : ℝ)) := by
          have h2 : (-1 : ℝ) ^ n = ∏ _j ∈ Finset.Ico 1 (n + 1), (-1 : ℝ) := by simp
          rw [h2, ← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl fun _ _ ↦ by ring
        have h2n : (-1 : ℝ) ^ (n * 2) = 1 := by rw [mul_comm, pow_mul]; norm_num
        have hneg_pow : (-|t|) ^ (n + 1) = (-1 : ℝ) ^ (n + 1) * |t| ^ (n + 1) := neg_pow _ _
        rw [h1, hneg_pow, pow_succ (-1 : ℝ) n]
        calc
          -(1 / ((n + 1).factorial : ℝ) *
              ((-1 : ℝ) ^ n * ∏ j ∈ Finset.Ico 1 (n + 1), (|lam| + (j : ℝ))) *
              ((-1 : ℝ) ^ n * (-1 : ℝ) * |t| ^ (n + 1)))
              = (1 / ((n + 1).factorial : ℝ)) *
                  (∏ j ∈ Finset.Ico 1 (n + 1), (|lam| + (j : ℝ))) * |t| ^ (n + 1) *
                  ((-1 : ℝ) ^ (n * 2)) := by rw [mul_two, pow_add]; ring
          _ = (1 / ((n + 1).factorial : ℝ)) *
                (∏ j ∈ Finset.Ico 1 (n + 1), (|lam| + (j : ℝ))) * |t| ^ (n + 1) := by
              rw [h2n, mul_one]
      rw [hp]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hprod_le n) hfac_pos.le)
        (pow_nonneg (abs_nonneg t) _)
  have hmain : ∀ k : ℕ,
      HasSum (fun n : ℕ ↦ heterogeneousStirlingFirst lam n k * (t ^ n / (n.factorial : ℝ)))
        ((realKimDegLog (-lam) t) ^ k / (k.factorial : ℝ)) ∧
      Summable (fun n : ℕ ↦
        ‖heterogeneousStirlingFirst lam n k * (t ^ n / (n.factorial : ℝ))‖) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      have h0 : HasSum
          (fun n : ℕ ↦ heterogeneousStirlingFirst lam n 0 * (t ^ n / (n.factorial : ℝ))) 1 := by
        refine (hasSum_ite_eq (0 : ℕ) (1 : ℝ)).congr_fun fun n ↦ ?_
        cases n <;> simp
      exact ⟨h0, h0.summable.norm⟩
    | succ k ih =>
      obtain ⟨ih_sum, ih_norm⟩ := ih
      let f : ℕ → ℝ := fun n ↦ heterogeneousStirlingFirst lam n k * (t ^ n / (n.factorial : ℝ))
      have hcauchy_hasSum : HasSum
          (fun n : ℕ ↦ ∑ ab ∈ Finset.antidiagonal n, f ab.1 * g ab.2)
          (((realKimDegLog (-lam) t) ^ k / (k.factorial : ℝ)) * realKimDegLog (-lam) t) :=
        hasSum_antidiagonal_mul ih_sum (hasSum_realKimDegLog (-lam) ht) ih_norm hlog_abs
      have hconv : ∀ n : ℕ,
          (∑ ab ∈ Finset.antidiagonal n, f ab.1 * g ab.2) =
          (k + 1 : ℝ) *
            (heterogeneousStirlingFirst lam n (k + 1) * (t ^ n / (n.factorial : ℝ))) := by
        intro n
        dsimp only [f, g]
        have hpow_eq := congrArg (PowerSeries.coeff n)
          (kimDegLog_neg_pow_eq_factorial_smul_hetStirlingFirstPow lam (k + 1))
        rw [pow_succ, PowerSeries.coeff_mul,
          kimDegLog_neg_pow_eq_factorial_smul_hetStirlingFirstPow lam k] at hpow_eq
        simp only [PowerSeries.coeff_smul, coeff_hetStirlingFirstPow, smul_eq_mul, eq_ratCast,
          Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Nat.factorial_succ, Nat.cast_mul,
          Nat.cast_add, Nat.cast_one] at hpow_eq
        have hsum_eq :
            (∑ ab ∈ Finset.antidiagonal n,
              (heterogeneousStirlingFirst lam ab.1 k * (t ^ ab.1 / (ab.1.factorial : ℝ))) *
                (PowerSeries.coeff ab.2 (kimDegLog ℝ (-lam)) * t ^ ab.2)) =
            (∑ ab ∈ Finset.antidiagonal n,
              (1 / (ab.1.factorial : ℝ) * heterogeneousStirlingFirst lam ab.1 k) *
                PowerSeries.coeff ab.2 (kimDegLog ℝ (-lam))) * t ^ n := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun ab hab ↦ ?_
          rw [← (Finset.mem_antidiagonal.mp hab), pow_add]
          ring
        rw [hsum_eq]
        have hk0 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
        have hanti :
            (∑ ab ∈ Finset.antidiagonal n,
              (1 / (ab.1.factorial : ℝ) * heterogeneousStirlingFirst lam ab.1 k) *
                PowerSeries.coeff ab.2 (kimDegLog ℝ (-lam))) =
            (k + 1 : ℝ) * (1 / (n.factorial : ℝ) * heterogeneousStirlingFirst lam n (k + 1)) := by
          apply mul_left_cancel₀ hk0
          calc
            (k.factorial : ℝ) * ∑ ab ∈ Finset.antidiagonal n,
                (1 / (ab.1.factorial : ℝ) * heterogeneousStirlingFirst lam ab.1 k) *
                  PowerSeries.coeff ab.2 (kimDegLog ℝ (-lam))
                = ∑ ab ∈ Finset.antidiagonal n,
                    ((k.factorial : ℝ) *
                      (1 / (ab.1.factorial : ℝ) * heterogeneousStirlingFirst lam ab.1 k)) *
                      PowerSeries.coeff ab.2 (kimDegLog ℝ (-lam)) := by
                  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
            _ = ((k + 1 : ℝ) * (k.factorial : ℝ)) *
                  (1 / (n.factorial : ℝ) * heterogeneousStirlingFirst lam n (k + 1)) := hpow_eq
            _ = (k.factorial : ℝ) *
                  ((k + 1 : ℝ) *
                    (1 / (n.factorial : ℝ) * heterogeneousStirlingFirst lam n (k + 1))) := by ring
        rw [hanti]
        ring
      have hdiv := hcauchy_hasSum.div_const (k + 1 : ℝ)
      have hk1 : (k + 1 : ℝ) ≠ 0 := Nat.cast_add_one_ne_zero k
      have hsum_succ :
          HasSum
            (fun n : ℕ ↦ heterogeneousStirlingFirst lam n (k + 1) * (t ^ n / (n.factorial : ℝ)))
            ((realKimDegLog (-lam) t) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
        have hdiv' := hdiv.congr_fun fun n ↦ by rw [hconv n, mul_div_cancel_left₀ _ hk1]
        have hrhs_eq :
            (((realKimDegLog (-lam) t) ^ k / (k.factorial : ℝ)) * realKimDegLog (-lam) t) /
              (k + 1 : ℝ) =
            (realKimDegLog (-lam) t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
          rw [pow_succ, Nat.factorial_succ]
          push_cast
          field_simp [hk1]
        rwa [hrhs_eq] at hdiv'
      exact ⟨hsum_succ, hsum_succ.summable.norm⟩
  exact (hmain k).1

/-- `tsum` form starting at $n = k$:
$\frac{1}{k!} (\log_{-\lambda}(1 + t))^k =
\sum_{n=0}^{\infty} G_\lambda(n + k, k) \frac{t^{n + k}}{(n + k)!}$
for all $\lambda, t \in \mathbb{R}$ with $|t| < 1$. -/
theorem tsum_heterogeneousStirlingFirst_add_div_factorial (lam : ℝ) (k : ℕ) {t : ℝ}
    (ht : |t| < 1) :
    (realKimDegLog (-lam) t) ^ k / (k.factorial : ℝ) =
      ∑' n : ℕ, heterogeneousStirlingFirst lam (n + k) k *
        (t ^ (n + k) / ((n + k).factorial : ℝ)) := by
  have h := hasSum_heterogeneousStirlingFirst_div_factorial lam k ht
  rw [← hasSum_nat_add_iff' k] at h
  have hlow : ∑ i ∈ Finset.range k,
      heterogeneousStirlingFirst lam i k * (t ^ i / (i.factorial : ℝ)) = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      rw [heterogeneousStirlingFirst_eq_zero_of_lt lam (Finset.mem_range.mp hi), zero_mul]
  rw [hlow, sub_zero] at h
  exact h.tsum_eq.symm

end RealHetStirlingFirstSeries

end Papers.arxiv_2503_23473
