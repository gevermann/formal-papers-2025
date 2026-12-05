module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ismail Khalfaoui-Hassani, Stefan
   Kesselheim, "Polynomial, trigonometric, and tropical activations", arXiv:2502.01247 (v3),
   https://arxiv.org/abs/2502.01247v3. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.Polynomial.Hermite.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2502_01247.Basic
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import TauCeti.Analysis.SpecialFunctions.Hermite.Orthogonality
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# Probabilist's Hermite Polynomials and Hermite Activation Functions

This module formalizes Section 3.2, Section 3.5 (`eq:hermite_explicit`, `hermite_rec`), and
Appendix C of *Polynomial, trigonometric, and tropical activations* (`arXiv:2502.01247v3`).

## Main definitions

* `Papers.arxiv_2502_01247.hermiteActivation`: the degree-`n` Hermite activation
  `F(x) = ∑ k ∈ range (n + 1), (a k / k!) * He_k(x)`.
* `Papers.arxiv_2502_01247.hermiteInitCoeff`: the variance-preserving initialization
  `a_k = 1` (`1 ≤ k ≤ n`) and `a_0 = √(1 - 1 / n!)`.
* `Papers.arxiv_2502_01247.hermiteNormCoeff`: the `1 / √e`-normalized initialization
  achieving unitary asymptotic forward and backward gains.

## Main results

* `Papers.arxiv_2502_01247.hermite_eq_rodrigues`, `hermite_eval_zero`, `hermite_eval_one`,
  `hermite_eval_two`, `hermite_eval_three`: Rodrigues form and concrete evaluations of `He_n`.
* `Papers.arxiv_2502_01247.hermite_three_term_recurrence` and
  `Papers.arxiv_2502_01247.hermite_div_factorial_eq_sum`: Section 3.5 recurrence and series.
* `Papers.arxiv_2502_01247.hermite_orthogonality_gaussianWeight` and
  `Papers.arxiv_2502_01247.hermite_orthogonality_gaussianReal`: `L²` orthogonality.
* `Papers.arxiv_2502_01247.hermiteActivation_sq_integral` and
  `Papers.arxiv_2502_01247.deriv_hermiteActivation_sq_integral`: forward and backward moments.
* `Papers.arxiv_2502_01247.tendsto_deriv_hermiteActivation_atTop_of_pos`,
  `Papers.arxiv_2502_01247.tendsto_abs_deriv_hermiteActivation_atTop`,
  `Papers.arxiv_2502_01247.not_lipschitz_hermiteActivation`, and
  `Papers.arxiv_2502_01247.hermite_lip_remark_counterexample`: repaired Lipschitz remark
  (`remark:hermite_lip`) and explicit `n = 3` counterexamples (`a = 0` and `a_3 = -1`).
* `Papers.arxiv_2502_01247.hermite_variance_preserving`,
  `Papers.arxiv_2502_01247.hermite_norm_gains`,
  `Papers.arxiv_2502_01247.tendsto_hermiteNormCoeff_gains`, and
  `Papers.arxiv_2502_01247.tendsto_hermiteAllOnesNorm_gains`: variance-preserving Hermite
  theorem (`thm:hermite`), normalized asymptotic limit (`coro:hermite`), and all-ones limit.
-/

public section

namespace Papers.arxiv_2502_01247

open Filter MeasureTheory Polynomial ProbabilityTheory Real
open scoped Nat NNReal ProbabilityTheory Topology

/-! ### 1. Probabilist's Hermite Polynomials (Sections 3.2 and 3.5) -/

private lemma iteratedDeriv_exp_neg_half_sq (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) x =
      (-1 : ℝ) ^ n * aeval x (hermite n) * Real.exp (-(x ^ 2 / 2)) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv n (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) =
        fun t : ℝ => (-1 : ℝ) ^ n * aeval t (hermite n) * Real.exp (-(t ^ 2 / 2)) :=
      funext ih
    rw [hfun]
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have harg : HasDerivAt (fun t : ℝ => -(t ^ 2 / 2)) (-x) x := by
      convert (hsq.div_const 2).neg using 1
      ring
    have hexp : HasDerivAt (fun t : ℝ => Real.exp (-(t ^ 2 / 2)))
        (Real.exp (-(x ^ 2 / 2)) * (-x)) x := harg.exp
    have hpoly : HasDerivAt (fun t : ℝ => (-1 : ℝ) ^ n * aeval t (hermite n))
        ((-1 : ℝ) ^ n * aeval x (derivative (hermite n))) x :=
      ((hermite n).hasDerivAt_aeval x).const_mul _
    have hmul : (fun t : ℝ => (-1 : ℝ) ^ n * aeval t (hermite n) * Real.exp (-(t ^ 2 / 2))) =
        (fun t : ℝ => (-1 : ℝ) ^ n * aeval t (hermite n)) *
          (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) := rfl
    rw [hmul, (hpoly.mul hexp).deriv, hermite_succ]
    simp only [map_sub, map_mul, aeval_X, pow_succ]
    ring

/-- Rodrigues representation of the probabilist's Hermite polynomials:
`He_n(x) = (-1)^n e^{x^2 / 2} (d^n / dx^n) e^{-x^2 / 2}` (`eq:hermite_def`). -/
theorem hermite_eq_rodrigues (n : ℕ) (x : ℝ) :
    aeval x (hermite n) =
      (-1 : ℝ) ^ n * Real.exp (x ^ 2 / 2) *
        iteratedDeriv n (fun t : ℝ => Real.exp (-(t ^ 2 / 2))) x := by
  rw [iteratedDeriv_exp_neg_half_sq]
  have h1 : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
  have h2 : Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2)) = 1 := by
    rw [← Real.exp_add]; simp
  calc
    aeval x (hermite n)
      = 1 * 1 * aeval x (hermite n) := by ring
    _ = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * (Real.exp (x ^ 2 / 2) * Real.exp (-(x ^ 2 / 2))) *
          aeval x (hermite n) := by rw [h1, h2]
    _ = (-1 : ℝ) ^ n * Real.exp (x ^ 2 / 2) *
          ((-1 : ℝ) ^ n * aeval x (hermite n) * Real.exp (-(x ^ 2 / 2))) := by ring

/-- Concrete evaluation `He_0(x) = 1` (Section 3.2). -/
theorem hermite_eval_zero (x : ℝ) : aeval x (hermite 0) = 1 := by simp

/-- Concrete evaluation `He_1(x) = x` (Section 3.2). -/
theorem hermite_eval_one (x : ℝ) : aeval x (hermite 1) = x := by simp

/-- Concrete evaluation `He_2(x) = x^2 - 1` (Section 3.2). -/
theorem hermite_eval_two (x : ℝ) : aeval x (hermite 2) = x ^ 2 - 1 := by
  rw [hermite_add_two 0]
  simp only [zero_add, one_smul, map_sub, map_mul, aeval_X, hermite_one, hermite_zero, map_one]
  ring

/-- Concrete evaluation `He_3(x) = x^3 - 3x` (Section 3.2). -/
theorem hermite_eval_three (x : ℝ) : aeval x (hermite 3) = x ^ 3 - 3 * x := by
  rw [show (3 : ℕ) = 1 + 2 from rfl, hermite_add_two 1, show (1 + 1 : ℕ) = 2 from rfl,
    map_sub, map_mul, aeval_X, map_nsmul, nsmul_eq_mul, hermite_eval_one, hermite_eval_two]
  norm_num
  ring

/-- Three-term recurrence `He_{n+1}(x) = x * He_n(x) - n * He_{n-1}(x)` for `n ≥ 1`
(`hermite_rec`, Section 3.5). -/
theorem hermite_three_term_recurrence (n : ℕ) (hn : 1 ≤ n) (x : ℝ) :
    aeval x (hermite (n + 1)) =
      x * aeval x (hermite n) - (n : ℝ) * aeval x (hermite (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [hermite_add_two, map_sub, map_mul, aeval_X, map_nsmul, nsmul_eq_mul]
  simp

private lemma hermite_eq_sum_range (n : ℕ) :
    hermite n =
      ∑ m ∈ Finset.range (n / 2 + 1),
        C ((-1 : ℤ) ^ m * (2 * m - 1)‼ * n.choose (2 * m)) * X ^ (n - 2 * m) := by
  ext k
  rw [finsetSum_coeff]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hkn : k ≤ n
  · rcases Nat.even_or_odd (n + k) with hev | hodd
    · have hmk : (n - k) / 2 ∈ Finset.range (n / 2 + 1) := by
        rw [Finset.mem_range]; omega
      have huniq : ∀ m ∈ Finset.range (n / 2 + 1), m ≠ (n - k) / 2 →
          (if k = n - 2 * m then (-1 : ℤ) ^ m * (2 * m - 1)‼ * n.choose (2 * m) else 0) =
            0 := by
        intro m hm hne
        rw [Finset.mem_range] at hm
        exact ite_eq_right_iff.mpr fun hk => absurd (by omega) hne
      rw [Finset.sum_eq_single ((n - k) / 2) huniq (fun h => absurd hmk h)]
      have h2m : 2 * ((n - k) / 2) = n - k := by
        obtain ⟨t, ht⟩ := (Nat.even_sub hkn).mpr (Nat.even_add.mp hev)
        omega
      have hk_eq : k = n - 2 * ((n - k) / 2) := by omega
      rw [ite_eq_left_iff.mpr (fun hk => absurd hk_eq hk), coeff_hermite_of_even_add hev,
        h2m, ← Nat.choose_symm hkn]
    · rw [coeff_hermite_of_odd_add hodd, Finset.sum_eq_zero]
      intro m hm
      rw [Finset.mem_range] at hm
      exact ite_eq_right_iff.mpr fun hk =>
        absurd ⟨n - m, by omega⟩ (Nat.not_even_iff_odd.mpr hodd)
  · rw [coeff_hermite_of_lt (Nat.lt_of_not_ge hkn), Finset.sum_eq_zero]
    exact fun m _ => ite_eq_right_iff.mpr fun hk => absurd hk (by omega)

private lemma doubleFactorial_mul_choose_mul_factorial {n m : ℕ} (hm : 2 * m ≤ n) :
    (2 * m - 1)‼ * n.choose (2 * m) * 2 ^ m * m ! * (n - 2 * m)! = n ! := by
  have h2mf : (2 * m)! = (2 * m)‼ * (2 * m - 1)‼ := by
    cases m with
    | zero => simp
    | succ k =>
      simpa [Nat.mul_add] using Nat.factorial_eq_mul_doubleFactorial (2 * k + 1)
  have hchoose := Nat.choose_mul_factorial_mul_factorial hm
  calc
    (2 * m - 1)‼ * n.choose (2 * m) * 2 ^ m * m ! * (n - 2 * m)!
      = n.choose (2 * m) * ((2 ^ m * m !) * (2 * m - 1)‼) * (n - 2 * m)! := by ring
    _ = n.choose (2 * m) * (2 * m)! * (n - 2 * m)! := by
          rw [← Nat.doubleFactorial_two_mul, ← h2mf]
    _ = n ! := hchoose

/-- Explicit series expansion for `He_n(x) / n!` (`eq:hermite_explicit`, Section 3.5). -/
theorem hermite_div_factorial_eq_sum (n : ℕ) (x : ℝ) :
    aeval x (hermite n) / (n ! : ℝ) =
      ∑ m ∈ Finset.range (n / 2 + 1),
        ((-1 : ℝ) ^ m / ((m ! : ℝ) * ((n - 2 * m)! : ℝ))) * (x ^ (n - 2 * m) / (2 : ℝ) ^ m) := by
  rw [hermite_eq_sum_range n, map_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [Finset.mem_range] at hm
  rw [map_mul, aeval_C, map_pow, aeval_X]
  simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_natCast]
  have hn0 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hm0 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hnm0 : ((n - 2 * m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (n - 2 * m).factorial_ne_zero
  have h2m0 : (2 : ℝ) ^ m ≠ 0 := pow_ne_zero m two_ne_zero
  have hnat := congrArg (Nat.cast (R := ℝ))
    (doubleFactorial_mul_choose_mul_factorial (by omega : 2 * m ≤ n))
  push_cast at hnat
  rw [div_mul_div_comm, div_eq_div_iff hn0 (mul_ne_zero (mul_ne_zero hm0 hnm0) h2m0)]
  linear_combination ((-1 : ℝ) ^ m * x ^ (n - 2 * m)) * hnat

/-! ### 2. Gaussian Orthogonality (`property:orthonormal_main` and `property:orthonormal`) -/

/-- Gaussian-weight orthogonality of Hermite polynomials (`property:orthonormal_main` /
`property:orthonormal`). -/
theorem hermite_orthogonality_gaussianWeight (m n : ℕ) :
    (∫ x : ℝ, aeval x (hermite m) * aeval x (hermite n) * Real.exp (-(x ^ 2 / 2))) =
      if m = n then Real.sqrt (2 * π) * (n ! : ℝ) else 0 := by
  rw [TauCeti.integral_hermite_mul_hermite_mul_gaussian]
  split_ifs with h
  · ring
  · rfl

/-- Standard normal orthogonality of Hermite polynomials under `gaussianReal 0 1`. -/
theorem hermite_orthogonality_gaussianReal (m n : ℕ) :
    (∫ x : ℝ, aeval x (hermite m) * aeval x (hermite n) ∂(gaussianReal 0 1)) =
      if m = n then (n ! : ℝ) else 0 :=
  TauCeti.integral_hermite_mul_hermite_gaussianReal m n

/-- Normalized diagonal identity under the standard normal density (`eq:hermite_ortho1`). -/
theorem hermite_norm_sq_gaussianWeight (n : ℕ) :
    (∫ x : ℝ, (aeval x (hermite n)) ^ 2 / (n ! : ℝ) *
        (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * π))) = 1 := by
  have hpi : Real.sqrt (2 * π) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)).ne'
  have hn0 : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hrew : (fun x : ℝ => (aeval x (hermite n)) ^ 2 / (n ! : ℝ) *
      (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * π))) =
      fun x : ℝ => (Real.sqrt (2 * π) * (n ! : ℝ))⁻¹ *
        (aeval x (hermite n) * aeval x (hermite n) * Real.exp (-(x ^ 2 / 2))) := by
    ext x
    rw [sq, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  rw [hrew, integral_const_mul, hermite_orthogonality_gaussianWeight]
  simp only [↓reduceIte]
  exact inv_mul_cancel₀ (mul_ne_zero hpi hn0)

/-- Off-diagonal orthogonality under the standard normal density (`eq:hermite_ortho2`). -/
theorem hermite_orthogonal_gaussianWeight {m n : ℕ} (hmn : m ≠ n) :
    (∫ x : ℝ, aeval x (hermite m) * aeval x (hermite n) *
        (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * π))) = 0 := by
  have hrew : (fun x : ℝ => aeval x (hermite m) * aeval x (hermite n) *
      (Real.exp (-(x ^ 2 / 2)) / Real.sqrt (2 * π))) =
      fun x : ℝ => (Real.sqrt (2 * π))⁻¹ *
        (aeval x (hermite m) * aeval x (hermite n) * Real.exp (-(x ^ 2 / 2))) := by
    ext x
    ring
  rw [hrew, integral_const_mul, hermite_orthogonality_gaussianWeight]
  simp [hmn]

/-! ### 3. Hermite Activation and Forward Second Moment -/

/-- The degree-`n` Hermite activation `F(x) = ∑_{k=0}^n (a_k / k!) He_k(x)`
(`def:hermite_main`, `def:hermite`). -/
noncomputable def hermiteActivation (n : ℕ) (a : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (a k / (k ! : ℝ)) * aeval x (hermite k)

/-- Definitional equality for `hermiteActivation`. -/
theorem hermiteActivation_def (n : ℕ) (a : ℕ → ℝ) :
    hermiteActivation n a = fun x : ℝ =>
      ∑ k ∈ Finset.range (n + 1), (a k / (k ! : ℝ)) * aeval x (hermite k) := by
  rfl

/-- Pointwise evaluation equality for `hermiteActivation`. -/
@[simp]
theorem hermiteActivation_apply (n : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    hermiteActivation n a x =
      ∑ k ∈ Finset.range (n + 1), (a k / (k ! : ℝ)) * aeval x (hermite k) := by
  rfl

private lemma hasDerivAt_hermiteActivation (n : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    HasDerivAt (hermiteActivation n a)
      (∑ k ∈ Finset.range (n + 1), (a k / (k ! : ℝ)) * aeval x (derivative (hermite k))) x := by
  rw [hermiteActivation_def]
  exact HasDerivAt.fun_sum fun k _ => ((hermite k).hasDerivAt_aeval x).const_mul _

/-- `hermiteActivation n a` is differentiable everywhere on `ℝ`. -/
@[fun_prop]
theorem differentiable_hermiteActivation (n : ℕ) (a : ℕ → ℝ) :
    Differentiable ℝ (hermiteActivation n a) := fun x =>
  (hasDerivAt_hermiteActivation n a x).differentiableAt

/-- `hermiteActivation n a` is continuous everywhere on `ℝ`. -/
@[fun_prop]
theorem continuous_hermiteActivation (n : ℕ) (a : ℕ → ℝ) :
    Continuous (hermiteActivation n a) :=
  (differentiable_hermiteActivation n a).continuous

private lemma integrable_aeval_mul_hermite_gaussianReal (p q : ℕ) :
    Integrable (fun x : ℝ => aeval x (hermite p) * aeval x (hermite q)) (gaussianReal 0 1) := by
  let P : ℝ[X] := (hermite p * hermite q).map (Int.castRingHom ℝ)
  have hmem := (TauCeti.memLp_two_eval_gaussianReal 0 1 P).integrable one_le_two
  refine hmem.congr (ae_of_all _ fun x => ?_)
  simp [P, eval_map, aeval_def]

private lemma integral_sq_sum_hermite_gaussianReal (s : Finset ℕ) (c : ℕ → ℝ) (f : ℕ → ℕ)
    (hf : Set.InjOn f s) :
    ∫ x, (∑ k ∈ s, c k * aeval x (hermite (f k))) ^ 2 ∂(gaussianReal 0 1) =
      ∑ k ∈ s, (c k) ^ 2 * ((f k)! : ℝ) := by
  have hsq : ∀ x : ℝ, (∑ k ∈ s, c k * aeval x (hermite (f k))) ^ 2 =
      ∑ k ∈ s, ∑ j ∈ s, (c k * c j) * (aeval x (hermite (f k)) * aeval x (hermite (f j))) := by
    intro x
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [hsq]
  rw [integral_finsetSum _ fun k hk => integrable_finsetSum _ fun j hj =>
    (integrable_aeval_mul_hermite_gaussianReal (f k) (f j)).const_mul _]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [integral_finsetSum _ fun j hj =>
    (integrable_aeval_mul_hermite_gaussianReal (f k) (f j)).const_mul _]
  have hinner : ∀ j ∈ s,
      (∫ x, (c k * c j) * (aeval x (hermite (f k)) * aeval x (hermite (f j)))
          ∂(gaussianReal 0 1)) =
        if j = k then (c k) ^ 2 * ((f k)! : ℝ) else 0 := by
    intro j hj
    rw [integral_const_mul, hermite_orthogonality_gaussianReal]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceIte]; ring
    · have hne : f k ≠ f j := fun h => hjk (hf hk hj h).symm
      simp [hne, hjk]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']
  simp [hk]

/-- Forward second moment of the Hermite activation under `N(0, 1)`:
`𝔼[F(x)^2] = ∑_{k=0}^n a_k^2 / k!` (`prop:hermite_forward_gain`). -/
theorem hermiteActivation_sq_integral (n : ℕ) (a : ℕ → ℝ) :
    ∫ x, (hermiteActivation n a x) ^ 2 ∂(gaussianReal 0 1) =
      ∑ k ∈ Finset.range (n + 1), (a k) ^ 2 / (k ! : ℝ) := by
  simp_rw [hermiteActivation_apply]
  change ∫ x, (∑ k ∈ Finset.range (n + 1), (a k / (k ! : ℝ)) * aeval x (hermite (id k))) ^ 2
      ∂(gaussianReal 0 1) = _
  rw [integral_sq_sum_hermite_gaussianReal (Finset.range (n + 1)) (fun k => a k / (k ! : ℝ))
    id (fun _ _ _ _ h => h)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk0 : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  simp only [id_eq]
  field_simp [hk0]

/-! ### 4. Derivatives, Lipschitz Remark, and Backward Second Moment -/

/-- Recurrence form of the derivative of `He_k`: `He'_k(x) = x * He_k(x) - He_{k+1}(x)`
(`prop:hermite_deriv`). -/
theorem deriv_hermite_rec (k : ℕ) (x : ℝ) :
    deriv (fun t : ℝ => aeval t (hermite k)) x =
      x * aeval x (hermite k) - aeval x (hermite (k + 1)) := by
  rw [((hermite k).hasDerivAt_aeval x).deriv, hermite_succ]
  simp only [map_sub, map_mul, aeval_X]
  ring

/-- Lowering form of the derivative of `He_k`: `He'_k(x) = k * He_{k-1}(x)` for `k ≥ 1`
(`prop:hermite_deriv2`). -/
theorem deriv_hermite_eq (k : ℕ) (hk : 1 ≤ k) (x : ℝ) :
    deriv (fun t : ℝ => aeval t (hermite k)) x = (k : ℝ) * aeval x (hermite (k - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [((hermite (m + 1)).hasDerivAt_aeval x).deriv, derivative_hermite_succ,
    map_nsmul, nsmul_eq_mul]
  simp

/-- Derivative of the Hermite activation:
`F'(x) = ∑_{k=1}^n (a_k / (k - 1)!) * He_{k-1}(x)`
(Proposition at iclr2026_conference.tex:826-831). -/
theorem deriv_hermiteActivation (n : ℕ) (a : ℕ → ℝ) (x : ℝ) :
    deriv (hermiteActivation n a) x =
      ∑ k ∈ Finset.Icc 1 n, (a k / ((k - 1)! : ℝ)) * aeval x (hermite (k - 1)) := by
  have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by ext k; simp
  rw [(hasDerivAt_hermiteActivation n a x).deriv, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
  simp only [hermite_zero, derivative_C, map_zero, mul_zero, zero_add, hIco]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk.1
  rw [derivative_hermite_succ, map_nsmul, nsmul_eq_mul]
  have hm0 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hm0, hm1]

private lemma deriv_hermiteActivation_eq_eval_poly {n k₀ : ℕ} (hk₀ : k₀ ≤ n)
    {a : ℕ → ℝ} (htop : ∀ k ∈ Finset.Ioc k₀ n, a k = 0) (x : ℝ) :
    deriv (hermiteActivation n a) x =
      (∑ k ∈ Finset.Icc 1 k₀,
        C (a k / ((k - 1)! : ℝ)) * (hermite (k - 1)).map (Int.castRingHom ℝ)).eval x := by
  rw [deriv_hermiteActivation]
  have hsplit : Finset.Icc 1 n = Finset.Icc 1 k₀ ∪ Finset.Ioc k₀ n := by
    ext k
    simp only [Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 k₀) (Finset.Ioc k₀ n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    rw [Finset.mem_Icc] at hk1
    rw [Finset.mem_Ioc] at hk2
    omega
  have hzero : ∑ k ∈ Finset.Ioc k₀ n,
      (a k / ((k - 1)! : ℝ)) * aeval x (hermite (k - 1)) = 0 :=
    Finset.sum_eq_zero fun k hk => by simp [htop k hk]
  rw [hsplit, Finset.sum_union hdisj, hzero, add_zero, ← coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp [coe_evalRingHom, eval_map, aeval_def]

private lemma degree_derivPoly_and_leadingCoeff {k₀ : ℕ} (hk₀ : 2 ≤ k₀) {a : ℕ → ℝ}
    (ha : a k₀ ≠ 0) :
    let P : ℝ[X] := ∑ k ∈ Finset.Icc 1 k₀,
      C (a k / ((k - 1)! : ℝ)) * (hermite (k - 1)).map (Int.castRingHom ℝ)
    0 < P.degree ∧ P.leadingCoeff = a k₀ / ((k₀ - 1)! : ℝ) := by
  intro P
  let term : ℕ → ℝ[X] := fun k =>
    C (a k / ((k - 1)! : ℝ)) * (hermite (k - 1)).map (Int.castRingHom ℝ)
  have hIcc : Finset.Icc 1 k₀ = insert k₀ (Finset.Ico 1 k₀) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
    omega
  have hnot : k₀ ∉ Finset.Ico 1 k₀ := by simp
  have hP : P = term k₀ + ∑ k ∈ Finset.Ico 1 k₀, term k := by
    dsimp [P]
    rw [hIcc, Finset.sum_insert hnot]
  have hmon : ∀ m : ℕ, ((hermite m).map (Int.castRingHom ℝ)).Monic := fun m =>
    (hermite_monic m).map (Int.castRingHom ℝ)
  have hdeg_map : ∀ m : ℕ, ((hermite m).map (Int.castRingHom ℝ)).degree = m := fun m => by
    rw [degree_map_eq_of_leadingCoeff_ne_zero (Int.castRingHom ℝ) (by simp), degree_hermite]
  have hc₀ : a k₀ / ((k₀ - 1)! : ℝ) ≠ 0 :=
    div_ne_zero ha (Nat.cast_ne_zero.mpr (k₀ - 1).factorial_ne_zero)
  have hdeg_top : (term k₀).degree = ((k₀ - 1 : ℕ) : WithBot ℕ) := by
    dsimp [term]
    rw [degree_C_mul hc₀, hdeg_map]
  have hlc_top : (term k₀).leadingCoeff = a k₀ / ((k₀ - 1)! : ℝ) := by
    dsimp [term]
    rw [leadingCoeff_mul, leadingCoeff_C, (hmon (k₀ - 1)).leadingCoeff, mul_one]
  have hdeg_rest : (∑ k ∈ Finset.Ico 1 k₀, term k).degree < ((k₀ - 1 : ℕ) : WithBot ℕ) := by
    refine (degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro k hk
    rw [Finset.mem_Ico] at hk
    calc
      (term k).degree
        ≤ (C (a k / ((k - 1)! : ℝ))).degree +
            ((hermite (k - 1)).map (Int.castRingHom ℝ)).degree := degree_mul_le _ _
      _ ≤ 0 + ((k - 1 : ℕ) : WithBot ℕ) :=
            add_le_add degree_C_le (le_of_eq (hdeg_map (k - 1)))
      _ < ((k₀ - 1 : ℕ) : WithBot ℕ) := by
            rw [zero_add, Nat.cast_lt]
            omega
  have hlt : (∑ k ∈ Finset.Ico 1 k₀, term k).degree < (term k₀).degree := by
    rw [hdeg_top]
    exact hdeg_rest
  refine ⟨?_, ?_⟩
  · rw [hP, degree_add_eq_left_of_degree_lt hlt, hdeg_top, Nat.cast_pos]
    omega
  · rw [hP, add_comm, leadingCoeff_add_of_degree_lt hlt, hlc_top]

private lemma tendsto_deriv_hermiteActivation_of_top {n k₀ : ℕ} (hk₀ : 2 ≤ k₀) (hk₀n : k₀ ≤ n)
    {a : ℕ → ℝ} (ha : a k₀ ≠ 0) (htop : ∀ k ∈ Finset.Ioc k₀ n, a k = 0) :
    (0 < a k₀ → Tendsto (deriv (hermiteActivation n a)) atTop atTop) ∧
      (a k₀ < 0 → Tendsto (deriv (hermiteActivation n a)) atTop atBot) := by
  let P : ℝ[X] := ∑ k ∈ Finset.Icc 1 k₀,
    C (a k / ((k - 1)! : ℝ)) * (hermite (k - 1)).map (Int.castRingHom ℝ)
  have hfun : deriv (hermiteActivation n a) = fun x : ℝ => P.eval x :=
    funext (deriv_hermiteActivation_eq_eval_poly hk₀n htop)
  obtain ⟨hdeg, hlc⟩ := degree_derivPoly_and_leadingCoeff hk₀ ha
  rw [hfun]
  refine ⟨fun hpos => ?_, fun hneg => ?_⟩
  · refine Polynomial.tendsto_atTop_of_leadingCoeff_nonneg hdeg ?_
    rw [hlc]
    exact div_nonneg hpos.le (Nat.cast_nonneg _)
  · refine Polynomial.tendsto_atBot_of_leadingCoeff_nonpos hdeg ?_
    rw [hlc]
    exact div_nonpos_of_nonpos_of_nonneg hneg.le (Nat.cast_nonneg _)

/-- Repaired Remark `remark:hermite_lip` (limit case): if `2 < n` and `a n > 0`, then
`deriv (hermiteActivation n a) x → +∞` as `x → +∞`. -/
theorem tendsto_deriv_hermiteActivation_atTop_of_pos {n : ℕ} (hn : 2 < n) {a : ℕ → ℝ}
    (ha : 0 < a n) :
    Tendsto (deriv (hermiteActivation n a)) atTop atTop :=
  (tendsto_deriv_hermiteActivation_of_top (by omega : 2 ≤ n) le_rfl ha.ne'
    (fun k hk => by rw [Finset.mem_Ioc] at hk; omega)).1 ha

/-- Repaired Remark `remark:hermite_lip` (unboundedness): whenever at least one higher-order
coefficient `a k` (`2 ≤ k ≤ n`) is nonzero, `|F'(x)| → +∞` as `x → +∞`. -/
theorem tendsto_abs_deriv_hermiteActivation_atTop {n : ℕ} {a : ℕ → ℝ}
    (ha : ∃ k ∈ Finset.Icc 2 n, a k ≠ 0) :
    Tendsto (fun x : ℝ => |deriv (hermiteActivation n a) x|) atTop atTop := by
  let S := (Finset.Icc 2 n).filter (fun k => a k ≠ 0)
  have hS : S.Nonempty := by
    obtain ⟨k, hk, hne⟩ := ha
    exact ⟨k, Finset.mem_filter.mpr ⟨hk, hne⟩⟩
  let k₀ := S.max' hS
  have hk₀_mem : k₀ ∈ Finset.Icc 2 n := (Finset.mem_filter.mp (Finset.max'_mem S hS)).1
  have hk₀_ne : a k₀ ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem S hS)).2
  have hk₀_bounds := Finset.mem_Icc.mp hk₀_mem
  have htop : ∀ k ∈ Finset.Ioc k₀ n, a k = 0 := by
    intro k hk
    rw [Finset.mem_Ioc] at hk
    by_contra hne
    have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hk.2⟩, hne⟩
    have hle := Finset.le_max' S k hkS
    omega
  have hlim := tendsto_deriv_hermiteActivation_of_top hk₀_bounds.1 hk₀_bounds.2 hk₀_ne htop
  rcases hk₀_ne.lt_or_gt with hneg | hpos
  · exact tendsto_atTop_mono (fun x => neg_le_abs _) (tendsto_neg_atTop_iff.mpr (hlim.2 hneg))
  · exact tendsto_atTop_mono (fun x => le_abs_self _) (hlim.1 hpos)

/-- Repaired Remark `remark:hermite_lip` (non-Lipschitzness): whenever at least one higher-order
coefficient `a k` (`2 ≤ k ≤ n`) is nonzero, `F = hermiteActivation n a` is not Lipschitz
continuous. -/
theorem not_lipschitz_hermiteActivation {n : ℕ} {a : ℕ → ℝ}
    (ha : ∃ k ∈ Finset.Icc 2 n, a k ≠ 0) :
    ¬ ∃ L : ℝ≥0, LipschitzWith L (hermiteActivation n a) := by
  rintro ⟨L, hL⟩
  have hbound : ∀ x : ℝ, |deriv (hermiteActivation n a) x| ≤ (L : ℝ) := fun x => by
    have hslope := (hasDerivAt_hermiteActivation n a x).tendsto_slope_zero_right
    have h_eq := (hasDerivAt_hermiteActivation n a x).deriv
    rw [← h_eq] at hslope
    refine le_of_tendsto hslope.abs (eventually_nhdsWithin_of_forall fun t ht => ?_)
    rw [Set.mem_Ioi] at ht
    have hdist := hL.dist_le_mul (x + t) x
    rw [Real.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_pos ht] at hdist
    rw [smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr ht), inv_mul_le_iff₀ ht]
    linarith
  obtain ⟨x, hx⟩ := ((tendsto_abs_deriv_hermiteActivation_atTop ha).eventually_ge_atTop
    ((L : ℝ) + 1)).exists
  linarith [hbound x]

/-- Explicit `n = 3` counterexamples refuting the unquantified claim in Remark `remark:hermite_lip`
(`iclr2026_conference.tex:832-835`: `∀ n > 2: lim_{x → ∞} F'(x) = +∞` and non-Lipschitzness
without coefficient assumptions):
(1) `a = 0` yields `F' = 0` everywhere and `0`-Lipschitzness;
(2) `a = (0, 0, 0, -1)` yields `F'(x) = -(x^2 - 1) / 2 → -∞` as `x → +∞`. -/
theorem hermite_lip_remark_counterexample :
    (2 < 3 ∧
      let a₀ : ℕ → ℝ := fun _ => 0
      LipschitzWith 0 (hermiteActivation 3 a₀) ∧
        (∀ x : ℝ, deriv (hermiteActivation 3 a₀) x = 0) ∧
        ¬ Tendsto (deriv (hermiteActivation 3 a₀)) atTop atTop) ∧
    (2 < 3 ∧
      let a₁ : ℕ → ℝ := fun k => if k = 3 then (-1 : ℝ) else 0
      Tendsto (deriv (hermiteActivation 3 a₁)) atTop atBot ∧
        ¬ Tendsto (deriv (hermiteActivation 3 a₁)) atTop atTop) := by
  refine ⟨⟨by norm_num, ?_⟩, ⟨by norm_num, ?_⟩⟩
  · dsimp only
    have hLip : LipschitzWith 0 (hermiteActivation 3 (fun _ => 0)) := by
      intro x y
      simp
    have hderiv0 : ∀ x : ℝ, deriv (hermiteActivation 3 (fun _ => 0)) x = 0 := fun x => by
      simp [deriv_hermiteActivation]
    refine ⟨hLip, hderiv0, fun htop => ?_⟩
    obtain ⟨x, hx⟩ := (htop.eventually_ge_atTop (1 : ℝ)).exists
    rw [hderiv0 x] at hx
    linarith
  · dsimp only
    let a₁ : ℕ → ℝ := fun k => if k = 3 then (-1 : ℝ) else 0
    have ha₁ : a₁ 3 ≠ 0 := by simp [a₁]
    have hbot : Tendsto (deriv (hermiteActivation 3 a₁)) atTop atBot :=
      (tendsto_deriv_hermiteActivation_of_top (by norm_num : 2 ≤ 3) le_rfl ha₁
        (fun k hk => by rw [Finset.mem_Ioc] at hk; omega)).2 (by simp [a₁])
    refine ⟨hbot, fun htop => ?_⟩
    obtain ⟨x, hx⟩ := ((hbot.eventually_le_atBot (-1 : ℝ)).and
      (htop.eventually_ge_atTop (1 : ℝ))).exists
    linarith

/-- Backward second moment of the Hermite activation under `N(0, 1)`:
`𝔼[(F'(x))^2] = ∑_{k=1}^n a_k^2 / (k - 1)!` (`prop:hermite_backward_gain`). -/
theorem deriv_hermiteActivation_sq_integral (n : ℕ) (a : ℕ → ℝ) :
    ∫ x, (deriv (hermiteActivation n a) x) ^ 2 ∂(gaussianReal 0 1) =
      ∑ k ∈ Finset.Icc 1 n, (a k) ^ 2 / ((k - 1)! : ℝ) := by
  simp_rw [deriv_hermiteActivation]
  have hinj : Set.InjOn (fun k : ℕ => k - 1) (Finset.Icc 1 n) := by
    intro i hi j hj hij
    rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
    dsimp only at hij
    omega
  rw [integral_sq_sum_hermite_gaussianReal (Finset.Icc 1 n)
    (fun k => a k / ((k - 1)! : ℝ)) (fun k => k - 1) hinj]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk0 : ((k - 1)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k - 1).factorial_ne_zero
  field_simp [hk0]

/-! ### 5. Gain Equality and Variance-Preserving Initializations -/

private lemma sum_Icc_sub_inv_factorial_eq (n : ℕ) (a : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 n, (((k - 1)! : ℝ)⁻¹ - (k ! : ℝ)⁻¹) * (a k) ^ 2 =
      ∑ k ∈ Finset.Icc 1 n, (((k : ℝ) - 1) / (k ! : ℝ)) * (a k) ^ 2 := by
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk.1
  have hm0 : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  simp only [Nat.add_sub_cancel, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  field_simp [hm0, hm1]

/-- Equality between forward and backward second moments holds iff
`a_0^2 = ∑_{k=1}^n ((1 / (k - 1)!) - (1 / k!)) a_k^2` (`prop:hermite_equality`, form 2). -/
theorem hermite_moments_eq_inv_iff (n : ℕ) (a : ℕ → ℝ) :
    (∫ x, (hermiteActivation n a x) ^ 2 ∂(gaussianReal 0 1) =
        ∫ x, (deriv (hermiteActivation n a) x) ^ 2 ∂(gaussianReal 0 1)) ↔
      (a 0) ^ 2 = ∑ k ∈ Finset.Icc 1 n, (((k - 1)! : ℝ)⁻¹ - (k ! : ℝ)⁻¹) * (a k) ^ 2 := by
  have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by ext k; simp
  rw [hermiteActivation_sq_integral, deriv_hermiteActivation_sq_integral,
    Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
  simp only [Nat.succ_eq_add_one, hIco, Nat.factorial_zero, Nat.cast_one, div_one]
  have hsub : (∑ k ∈ Finset.Icc 1 n, (a k) ^ 2 / ((k - 1)! : ℝ)) -
      (∑ k ∈ Finset.Icc 1 n, (a k) ^ 2 / (k ! : ℝ)) =
      ∑ k ∈ Finset.Icc 1 n, (((k - 1)! : ℝ)⁻¹ - (k ! : ℝ)⁻¹) * (a k) ^ 2 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  constructor
  · intro h
    linarith [hsub]
  · intro h
    linarith [hsub]

/-- Equality between forward and backward second moments holds iff
`a_0^2 = ∑_{k=1}^n ((k - 1) / k!) a_k^2` (`prop:hermite_equality`, form 1). -/
theorem hermite_moments_eq_iff (n : ℕ) (a : ℕ → ℝ) :
    (∫ x, (hermiteActivation n a x) ^ 2 ∂(gaussianReal 0 1) =
        ∫ x, (deriv (hermiteActivation n a) x) ^ 2 ∂(gaussianReal 0 1)) ↔
      (a 0) ^ 2 = ∑ k ∈ Finset.Icc 1 n, (((k : ℝ) - 1) / (k ! : ℝ)) * (a k) ^ 2 := by
  rw [hermite_moments_eq_inv_iff, sum_Icc_sub_inv_factorial_eq]

/-- Variance-preserving coefficient initialization (`thm:hermite`):
`a_k = 1` for `k ≥ 1` and `a_0 = √(1 - 1 / n!)`. -/
noncomputable def hermiteInitCoeff (n k : ℕ) : ℝ :=
  if k = 0 then Real.sqrt (1 - 1 / (n ! : ℝ)) else 1

/-- Definitional equality for `hermiteInitCoeff`. -/
theorem hermiteInitCoeff_def (n : ℕ) :
    hermiteInitCoeff n = fun k : ℕ => if k = 0 then Real.sqrt (1 - 1 / (n ! : ℝ)) else 1 := by
  rfl

/-- Pointwise evaluation equality for `hermiteInitCoeff`. -/
@[simp]
theorem hermiteInitCoeff_apply (n k : ℕ) :
    hermiteInitCoeff n k = if k = 0 then Real.sqrt (1 - 1 / (n ! : ℝ)) else 1 := by
  rfl

private lemma sum_Icc_one_sub_inv_factorial (n : ℕ) (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (((k - 1)! : ℝ)⁻¹ - (k ! : ℝ)⁻¹) = 1 - 1 / (n ! : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hsplit : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : k + 1 ∉ Finset.Icc 1 k := by simp
    rw [hsplit, Finset.sum_insert hnot, ih]
    simp only [Nat.add_sub_cancel, one_div]
    ring

private lemma sum_Icc_one_inv_factorial_pred (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ((k - 1)! : ℝ)⁻¹ = ∑ j ∈ Finset.range n, (j ! : ℝ)⁻¹ := by
  have hIco : Finset.Icc 1 n = Finset.Ico 1 (n + 1) := by ext k; simp
  rw [hIco, Finset.sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Nat.add_comm 1 j]

private lemma hermiteInitCoeff_moments {n : ℕ} (hn : 1 ≤ n) :
    ∫ x, (hermiteActivation n (hermiteInitCoeff n) x) ^ 2 ∂(gaussianReal 0 1) =
        ∑ k ∈ Finset.range n, (k ! : ℝ)⁻¹ ∧
      ∫ x, (deriv (hermiteActivation n (hermiteInitCoeff n)) x) ^ 2 ∂(gaussianReal 0 1) =
        ∑ k ∈ Finset.range n, (k ! : ℝ)⁻¹ := by
  have hbwd : ∫ x, (deriv (hermiteActivation n (hermiteInitCoeff n)) x) ^ 2
      ∂(gaussianReal 0 1) = ∑ k ∈ Finset.range n, (k ! : ℝ)⁻¹ := by
    rw [deriv_hermiteActivation_sq_integral]
    have hterm : ∑ k ∈ Finset.Icc 1 n,
        (hermiteInitCoeff n k) ^ 2 / ((k - 1)! : ℝ) =
        ∑ k ∈ Finset.Icc 1 n, ((k - 1)! : ℝ)⁻¹ := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      rw [hermiteInitCoeff_apply, ite_eq_right_iff.mpr (fun h => by omega), one_pow, one_div]
    rw [hterm, sum_Icc_one_inv_factorial_pred]
  have heq : ∫ x, (hermiteActivation n (hermiteInitCoeff n) x) ^ 2 ∂(gaussianReal 0 1) =
      ∫ x, (deriv (hermiteActivation n (hermiteInitCoeff n)) x) ^ 2 ∂(gaussianReal 0 1) := by
    rw [hermite_moments_eq_inv_iff, hermiteInitCoeff_apply]
    simp only [↓reduceIte]
    have hnonneg : 0 ≤ 1 - 1 / (n ! : ℝ) := by
      have h1 : (1 : ℝ) ≤ (n ! : ℝ) := by exact_mod_cast Nat.succ_le_of_lt n.factorial_pos
      rw [sub_nonneg, div_le_one (by linarith)]
      exact h1
    rw [Real.sq_sqrt hnonneg]
    have hsum : ∑ k ∈ Finset.Icc 1 n,
        (((k - 1)! : ℝ)⁻¹ - (k ! : ℝ)⁻¹) * (hermiteInitCoeff n k) ^ 2 =
        ∑ k ∈ Finset.Icc 1 n, (((k - 1)! : ℝ)⁻¹ - (k ! : ℝ)⁻¹) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Icc] at hk
      rw [hermiteInitCoeff_apply, ite_eq_right_iff.mpr (fun h => by omega), one_pow, mul_one]
    rw [hsum, sum_Icc_one_sub_inv_factorial n hn]
  exact ⟨heq.trans hbwd, hbwd⟩

/-- Variance-preserving Hermite initialization (`thm:hermite`): under `hermiteInitCoeff n`
(`n ≥ 1`), both forward and backward gains equal `(∑_{k=0}^{n-1} 1 / k!)⁻¹`. -/
theorem hermite_variance_preserving {n : ℕ} (hn : 1 ≤ n) :
    forwardGain (gaussianReal 0 1) (hermiteActivation n (hermiteInitCoeff n)) =
        (∑ k ∈ Finset.range n, (k ! : ℝ)⁻¹)⁻¹ ∧
      backwardGain (gaussianReal 0 1) (hermiteActivation n (hermiteInitCoeff n)) =
        (∑ k ∈ Finset.range n, (k ! : ℝ)⁻¹)⁻¹ := by
  obtain ⟨hfwd, hbwd⟩ := hermiteInitCoeff_moments hn
  rw [forwardGain_def, backwardGain_def, variance_id_gaussianReal, NNReal.coe_one, one_mul,
    one_mul, hfwd, hbwd]
  exact ⟨rfl, rfl⟩

/-- Normalized variance-preserving coefficient initialization (`coro:hermite`):
`hermiteInitCoeff n k / √e`. -/
noncomputable def hermiteNormCoeff (n k : ℕ) : ℝ :=
  hermiteInitCoeff n k / Real.sqrt (Real.exp 1)

/-- Definitional equality for `hermiteNormCoeff`. -/
theorem hermiteNormCoeff_def (n : ℕ) :
    hermiteNormCoeff n = fun k : ℕ => hermiteInitCoeff n k / Real.sqrt (Real.exp 1) := by
  rfl

/-- Pointwise evaluation equality for `hermiteNormCoeff`. -/
@[simp]
theorem hermiteNormCoeff_apply (n k : ℕ) :
    hermiteNormCoeff n k = hermiteInitCoeff n k / Real.sqrt (Real.exp 1) := by
  rfl

private lemma hermiteActivation_normCoeff_eq (n : ℕ) (x : ℝ) :
    hermiteActivation n (hermiteNormCoeff n) x =
      (Real.sqrt (Real.exp 1))⁻¹ * hermiteActivation n (hermiteInitCoeff n) x := by
  simp only [hermiteActivation_apply, hermiteNormCoeff_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

private lemma deriv_hermiteActivation_normCoeff_eq (n : ℕ) (x : ℝ) :
    deriv (hermiteActivation n (hermiteNormCoeff n)) x =
      (Real.sqrt (Real.exp 1))⁻¹ * deriv (hermiteActivation n (hermiteInitCoeff n)) x := by
  have hfun : hermiteActivation n (hermiteNormCoeff n) =
      fun t : ℝ => (Real.sqrt (Real.exp 1))⁻¹ * hermiteActivation n (hermiteInitCoeff n) t :=
    funext (hermiteActivation_normCoeff_eq n)
  rw [hfun, deriv_const_mul _ ((differentiable_hermiteActivation n (hermiteInitCoeff n)) x)]

/-- Finite-`n` forward and backward gains under `hermiteNormCoeff n` (`n ≥ 1`, `coro:hermite`). -/
theorem hermite_norm_gains {n : ℕ} (hn : 1 ≤ n) :
    forwardGain (gaussianReal 0 1) (hermiteActivation n (hermiteNormCoeff n)) =
        Real.exp 1 * (∑ k ∈ Finset.range n, (k ! : ℝ)⁻¹)⁻¹ ∧
      backwardGain (gaussianReal 0 1) (hermiteActivation n (hermiteNormCoeff n)) =
        Real.exp 1 * (∑ k ∈ Finset.range n, (k ! : ℝ)⁻¹)⁻¹ := by
  obtain ⟨hfwd, hbwd⟩ := hermiteInitCoeff_moments hn
  have hsq_e : ((Real.sqrt (Real.exp 1))⁻¹) ^ 2 = (Real.exp 1)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (Real.exp_pos 1).le]
  have hf_int : ∫ x, (hermiteActivation n (hermiteNormCoeff n) x) ^ 2 ∂(gaussianReal 0 1) =
      (Real.exp 1)⁻¹ * ∑ k ∈ Finset.range n, (k ! : ℝ)⁻¹ := by
    simp_rw [hermiteActivation_normCoeff_eq, mul_pow, hsq_e]
    rw [integral_const_mul, hfwd]
  have hb_int : ∫ x, (deriv (hermiteActivation n (hermiteNormCoeff n)) x) ^ 2
      ∂(gaussianReal 0 1) = (Real.exp 1)⁻¹ * ∑ k ∈ Finset.range n, (k ! : ℝ)⁻¹ := by
    simp_rw [deriv_hermiteActivation_normCoeff_eq, mul_pow, hsq_e]
    rw [integral_const_mul, hbwd]
  rw [forwardGain_def, backwardGain_def, variance_id_gaussianReal, NNReal.coe_one, one_mul,
    one_mul, hf_int, hb_int, mul_inv, inv_inv]
  exact ⟨rfl, rfl⟩

/-- Asymptotic Hermite limit (`coro:hermite`): under `hermiteNormCoeff n`, both the forward gain
and the backward gain converge to `1` as `n → +∞`. -/
theorem tendsto_hermiteNormCoeff_gains :
    Tendsto
        (fun n => forwardGain (gaussianReal 0 1) (hermiteActivation n (hermiteNormCoeff n)))
        atTop (𝓝 1) ∧
      Tendsto
        (fun n => backwardGain (gaussianReal 0 1) (hermiteActivation n (hermiteNormCoeff n)))
        atTop (𝓝 1) := by
  have hsum : HasSum (fun k : ℕ => (k ! : ℝ)⁻¹) (Real.exp 1) := by
    have h0 := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (1 : ℝ)
    simp_rw [NormedSpace.expSeries_apply_eq_div, ← Real.exp_eq_exp_ℝ, one_pow, one_div] at h0
    exact h0
  have hS : Tendsto (fun n => ∑ k ∈ Finset.range n, (k ! : ℝ)⁻¹) atTop (𝓝 (Real.exp 1)) :=
    hsum.tendsto_sum_nat
  have hlim : Tendsto (fun n => Real.exp 1 * (∑ k ∈ Finset.range n, (k ! : ℝ)⁻¹)⁻¹)
      atTop (𝓝 1) := by
    have hinv : Tendsto (fun n => (∑ k ∈ Finset.range n, (k ! : ℝ)⁻¹)⁻¹)
        atTop (𝓝 (Real.exp 1)⁻¹) :=
      hS.inv₀ (Real.exp_pos 1).ne'
    simpa [mul_inv_cancel₀ (Real.exp_pos 1).ne'] using hinv.const_mul (Real.exp 1)
  refine ⟨hlim.congr' (eventually_atTop.mpr ⟨1, fun n hn => (hermite_norm_gains hn).1.symm⟩),
    hlim.congr' (eventually_atTop.mpr ⟨1, fun n hn => (hermite_norm_gains hn).2.symm⟩)⟩

/-- Asymptotic all-ones Hermite limit (Appendix C, `iclr2026_conference.tex:880-882`, normalized
by `√e` as in `coro:hermite`): initializing every coefficient `a k = (√e)⁻¹` (including `a_0`),
both the forward gain and the backward gain converge to `1` as `n → +∞`. -/
theorem tendsto_hermiteAllOnesNorm_gains :
    let a : ℕ → ℝ := fun _ => (Real.sqrt (Real.exp 1))⁻¹
    Tendsto (fun n => forwardGain (gaussianReal 0 1) (hermiteActivation n a)) atTop (𝓝 1) ∧
      Tendsto (fun n => backwardGain (gaussianReal 0 1) (hermiteActivation n a))
        atTop (𝓝 1) := by
  intro a
  have hsq_e : ((Real.sqrt (Real.exp 1))⁻¹) ^ 2 = (Real.exp 1)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (Real.exp_pos 1).le]
  have hfwd_eq : ∀ n : ℕ, forwardGain (gaussianReal 0 1) (hermiteActivation n a) =
      ((Real.exp 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), (k ! : ℝ)⁻¹)⁻¹ := by
    intro n
    rw [forwardGain_def, variance_id_gaussianReal, NNReal.coe_one, one_mul,
      hermiteActivation_sq_integral]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [a]
    rw [hsq_e, div_eq_mul_inv]
  have hbwd_eq : ∀ n : ℕ, backwardGain (gaussianReal 0 1) (hermiteActivation n a) =
      ((Real.exp 1)⁻¹ * ∑ j ∈ Finset.range n, (j ! : ℝ)⁻¹)⁻¹ := by
    intro n
    rw [backwardGain_def, variance_id_gaussianReal, NNReal.coe_one, one_mul,
      deriv_hermiteActivation_sq_integral]
    congr 1
    rw [← sum_Icc_one_inv_factorial_pred, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp [a]
    rw [hsq_e, div_eq_mul_inv]
  have hsum : HasSum (fun k : ℕ => (k ! : ℝ)⁻¹) (Real.exp 1) := by
    have h0 := NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (1 : ℝ)
    simp_rw [NormedSpace.expSeries_apply_eq_div, ← Real.exp_eq_exp_ℝ, one_pow, one_div] at h0
    exact h0
  have hS : Tendsto (fun n => ∑ k ∈ Finset.range n, (k ! : ℝ)⁻¹) atTop (𝓝 (Real.exp 1)) :=
    hsum.tendsto_sum_nat
  have hS1 : Tendsto (fun n => ∑ k ∈ Finset.range (n + 1), (k ! : ℝ)⁻¹)
      atTop (𝓝 (Real.exp 1)) :=
    hS.comp (tendsto_add_atTop_nat 1)
  have hmom_fwd : Tendsto (fun n => (Real.exp 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), (k ! : ℝ)⁻¹)
      atTop (𝓝 1) := by
    have h := hS1.const_mul (Real.exp 1)⁻¹
    rwa [inv_mul_cancel₀ (Real.exp_pos 1).ne'] at h
  have hmom_bwd : Tendsto (fun n => (Real.exp 1)⁻¹ * ∑ j ∈ Finset.range n, (j ! : ℝ)⁻¹)
      atTop (𝓝 1) := by
    have h := hS.const_mul (Real.exp 1)⁻¹
    rwa [inv_mul_cancel₀ (Real.exp_pos 1).ne'] at h
  have hfwd_lim : Tendsto
      (fun n => ((Real.exp 1)⁻¹ * ∑ k ∈ Finset.range (n + 1), (k ! : ℝ)⁻¹)⁻¹) atTop (𝓝 1) := by
    have h := hmom_fwd.inv₀ one_ne_zero
    rwa [inv_one] at h
  have hbwd_lim : Tendsto
      (fun n => ((Real.exp 1)⁻¹ * ∑ j ∈ Finset.range n, (j ! : ℝ)⁻¹)⁻¹) atTop (𝓝 1) := by
    have h := hmom_bwd.inv₀ one_ne_zero
    rwa [inv_one] at h
  exact ⟨hfwd_lim.congr fun n => (hfwd_eq n).symm, hbwd_lim.congr fun n => (hbwd_eq n).symm⟩

end Papers.arxiv_2502_01247
