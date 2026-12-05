module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao-Min Huang, Yu Lin, Xiang-Sheng Wang,
   R. Wong, "Error bounds for the asymptotic expansions of the Jacobi polynomials",
   arXiv:2508.04520, https://arxiv.org/abs/2508.04520. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2508.04520/README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic Expansion Coefficients and Lauwerier Polynomials for Jacobi Polynomials

This module formalizes the local amplitude coefficients $a_k(t)$, the logarithmic phase
coefficients $b_m(t)$, the recursively defined Lauwerier polynomials $Q_m(\tau)$, the asymptotic
expansion coefficients $\mathcal{A}_j(t)$ (via Gamma-weighted polynomial coefficients and via
Laplace integrals on $(0, \infty)$), and the rational representation
$\mathcal{A}_p(t) = S_p(t) / T_p(t)$ with $T_p(t) = (t^2 - 1)^p$ under standard Lean axioms.

## Formalization notes

* In Section 4 (line 1723 of `Jacobi-polynomials-leading-term.tex`, `arXiv:2508.04520v1`), the
  displayed formula for $a_1(e^\gamma)$ omits a factor of $e^\gamma$ on $(\alpha - \beta)$ in the
  numerator; evaluating the defining sum at $k = 1$ gives
  $((2 - \alpha - \beta) t^2 - (\alpha - \beta) t) / (t^2 - 1)$ (`coeffA_one`, `coeffAReal_one`).
* In Section 4 (line 1751 of `Jacobi-polynomials-leading-term.tex`, `arXiv:2508.04520v1`), the
  displayed formula for $b_4(e^\gamma)$ omits a factor of $2$ in the denominator; evaluating the
  defining formula at $m = 4$ gives $t^4 (7 t^2 + 1) / (2 (t^2 - 1)^3)$ (`coeffB_four`).
-/

public section

namespace Papers.arxiv_2508_04520

open Polynomial MeasureTheory

/-! ### Amplitude expansion coefficients $a_k(t)$ -/

/-- Complex amplitude expansion coefficient $a_k(t)$ around the saddle point. -/
noncomputable def coeffA (α β : ℝ) (k : ℕ) (t : ℂ) : ℂ :=
  ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
    (2 : ℂ) ^ (k - i - j) * (ascPochhammer ℂ i).eval (-(α : ℂ)) *
      (ascPochhammer ℂ j).eval (-(β : ℂ)) * t ^ (2 * k - i - j) /
      ((i.factorial : ℂ) * (j.factorial : ℂ) * (t - 1) ^ i * (t + 1) ^ j *
        (t ^ 2 - 1) ^ (k - i - j))

/-- Real amplitude expansion coefficient $a_k(t)$ for real parameter $t$. -/
noncomputable def coeffAReal (α β : ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
    (2 : ℝ) ^ (k - i - j) * (ascPochhammer ℝ i).eval (-α) *
      (ascPochhammer ℝ j).eval (-β) * t ^ (2 * k - i - j) /
      ((i.factorial : ℝ) * (j.factorial : ℝ) * (t - 1) ^ i * (t + 1) ^ j *
        (t ^ 2 - 1) ^ (k - i - j))

theorem coeffA_def (α β : ℝ) (k : ℕ) (t : ℂ) :
    coeffA α β k t = ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
      (2 : ℂ) ^ (k - i - j) * (ascPochhammer ℂ i).eval (-(α : ℂ)) *
        (ascPochhammer ℂ j).eval (-(β : ℂ)) * t ^ (2 * k - i - j) /
        ((i.factorial : ℂ) * (j.factorial : ℂ) * (t - 1) ^ i * (t + 1) ^ j *
          (t ^ 2 - 1) ^ (k - i - j)) := by rfl
theorem coeffAReal_def (α β : ℝ) (k : ℕ) (t : ℝ) :
    coeffAReal α β k t = ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
      (2 : ℝ) ^ (k - i - j) * (ascPochhammer ℝ i).eval (-α) *
        (ascPochhammer ℝ j).eval (-β) * t ^ (2 * k - i - j) /
        ((i.factorial : ℝ) * (j.factorial : ℝ) * (t - 1) ^ i * (t + 1) ^ j *
          (t ^ 2 - 1) ^ (k - i - j)) := by rfl

private lemma ascPochhammer_eval_ofReal : ∀ (n : ℕ) (x : ℝ),
    (((ascPochhammer ℝ n).eval x : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (x : ℂ)
  | 0, _ => by simp
  | n + 1, x => by simp [ascPochhammer_succ_eval, ascPochhammer_eval_ofReal n x]

private lemma aeval_ofReal_poly (P : ℝ[X]) (t : ℝ) :
    aeval (t : ℂ) P = ((P.eval t : ℝ) : ℂ) := by
  rw [aeval_def, eval₂_eq_sum_range, eval_eq_sum_range, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [Algebra.algebraMap_eq_smul_one, Complex.real_smul]

@[simp] theorem coeffA_ofReal (α β : ℝ) (k : ℕ) (t : ℝ) :
    coeffA α β k (t : ℂ) = (coeffAReal α β k t : ℂ) := by
  rw [coeffA, coeffAReal, Complex.ofReal_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  have ha := ascPochhammer_eval_ofReal i (-α); have hb := ascPochhammer_eval_ofReal j (-β)
  push_cast at ha hb ⊢; rw [ha, hb]

@[simp] theorem coeffA_zero (α β : ℝ) (t : ℂ) : coeffA α β 0 t = 1 := by simp [coeffA]
@[simp] theorem coeffAReal_zero (α β : ℝ) (t : ℝ) : coeffAReal α β 0 t = 1 :=
  Complex.ofReal_injective (by simp [← coeffA_ofReal])

private lemma sq_sub_one_ne_zero {t : ℂ} (ht1 : t ≠ 1) (ht2 : t ≠ -1) : t ^ 2 - 1 ≠ 0 := by
  rw [show t ^ 2 - 1 = (t - 1) * (t + 1) by ring]
  exact mul_ne_zero (sub_ne_zero.mpr ht1) (by grind)

/-- Closed-form evaluation $a_1(t) = ((2 - \alpha - \beta) t^2 - (\alpha - \beta) t) / (t^2 - 1)$
for $t \neq \pm 1$. -/
theorem coeffA_one (α β : ℝ) {t : ℂ} (ht1 : t ≠ 1) (ht2 : t ≠ -1) :
    coeffA α β 1 t = ((2 - α - β : ℂ) * t ^ 2 - (α - β : ℂ) * t) / (t ^ 2 - 1) := by
  have h2 : t + 1 ≠ 0 := by grind
  simp only [coeffA, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    Nat.sub_self, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
    ascPochhammer_zero, eval_one, ascPochhammer_one, eval_X, one_mul, mul_one]
  field_simp [sub_ne_zero.mpr ht1, h2, sq_sub_one_ne_zero ht1 ht2]; ring
theorem coeffAReal_one (α β : ℝ) {t : ℝ} (ht1 : t ≠ 1) (ht2 : t ≠ -1) :
    coeffAReal α β 1 t = ((2 - α - β) * t ^ 2 - (α - β) * t) / (t ^ 2 - 1) :=
  Complex.ofReal_injective <| by
    rw [← coeffA_ofReal, coeffA_one α β (by exact_mod_cast ht1) (by exact_mod_cast ht2)]
    push_cast; rfl

/-- Closed-form evaluation of the second amplitude coefficient $a_2(t)$ for $t \neq \pm 1$. -/
theorem coeffA_two (α β : ℝ) {t : ℂ} (ht1 : t ≠ 1) (ht2 : t ≠ -1) :
    coeffA α β 2 t = 4 * t ^ 4 / (t ^ 2 - 1) ^ 2 -
      (2 * α * t ^ 3 / ((t - 1) * (t ^ 2 - 1)) + 2 * β * t ^ 3 / ((t + 1) * (t ^ 2 - 1))) +
      (α * (α - 1) * t ^ 2 / (2 * (t - 1) ^ 2) + β * (β - 1) * t ^ 2 / (2 * (t + 1) ^ 2)) +
      α * β * t ^ 2 / (t ^ 2 - 1) := by
  have h2 : t + 1 ≠ 0 := by grind
  have hp2 (z : ℂ) : (ascPochhammer ℂ 2).eval z = z * (z + 1) := by
    simpa using ascPochhammer_succ_eval 1 z
  simp only [coeffA, Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton,
    Nat.reduceSub, Nat.reduceMul, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
    Nat.cast_one, Nat.cast_ofNat, ascPochhammer_zero, eval_one, ascPochhammer_one, eval_X, hp2,
    pow_zero, pow_one]
  field_simp [sub_ne_zero.mpr ht1, h2, sq_sub_one_ne_zero ht1 ht2]; ring
theorem coeffAReal_two (α β : ℝ) {t : ℝ} (ht1 : t ≠ 1) (ht2 : t ≠ -1) :
    coeffAReal α β 2 t = 4 * t ^ 4 / (t ^ 2 - 1) ^ 2 -
      (2 * α * t ^ 3 / ((t - 1) * (t ^ 2 - 1)) + 2 * β * t ^ 3 / ((t + 1) * (t ^ 2 - 1))) +
      (α * (α - 1) * t ^ 2 / (2 * (t - 1) ^ 2) + β * (β - 1) * t ^ 2 / (2 * (t + 1) ^ 2)) +
      α * β * t ^ 2 / (t ^ 2 - 1) :=
  Complex.ofReal_injective <| by
    rw [← coeffA_ofReal, coeffA_two α β (by exact_mod_cast ht1) (by exact_mod_cast ht2)]
    push_cast; rfl

/-! ### Phase expansion coefficients $b_m(t)$ -/

/-- Complex logarithmic phase coefficient $b_m(t)$ around the saddle point. -/
noncomputable def coeffB (m : ℕ) (t : ℂ) : ℂ :=
  t ^ m / (m : ℂ) * ((2 : ℂ) ^ m * t ^ m - ((t - 1) ^ m + (t + 1) ^ m)) / (t ^ 2 - 1) ^ m
/-- Real logarithmic phase coefficient $b_m(t)$ for real parameter $t$. -/
noncomputable def coeffBReal (m : ℕ) (t : ℝ) : ℝ :=
  t ^ m / (m : ℝ) * ((2 : ℝ) ^ m * t ^ m - ((t - 1) ^ m + (t + 1) ^ m)) / (t ^ 2 - 1) ^ m

theorem coeffB_def (m : ℕ) (t : ℂ) : coeffB m t =
    t ^ m / (m : ℂ) * ((2 : ℂ) ^ m * t ^ m - ((t - 1) ^ m + (t + 1) ^ m)) / (t ^ 2 - 1) ^ m := by
  rfl
theorem coeffBReal_def (m : ℕ) (t : ℝ) : coeffBReal m t =
    t ^ m / (m : ℝ) * ((2 : ℝ) ^ m * t ^ m - ((t - 1) ^ m + (t + 1) ^ m)) / (t ^ 2 - 1) ^ m := by
  rfl
@[simp] theorem coeffB_ofReal (m : ℕ) (t : ℝ) : coeffB m (t : ℂ) = (coeffBReal m t : ℂ) := by
  simp [coeffB, coeffBReal]

/-- Closed-form evaluation $b_3(t) = 2 t^4 / (t^2 - 1)^2$ for $t \neq \pm 1$. -/
theorem coeffB_three {t : ℂ} (ht1 : t ≠ 1) (ht2 : t ≠ -1) :
    coeffB 3 t = 2 * t ^ 4 / (t ^ 2 - 1) ^ 2 := by
  rw [coeffB]; field_simp [sq_sub_one_ne_zero ht1 ht2]; ring
theorem coeffBReal_three {t : ℝ} (ht1 : t ≠ 1) (ht2 : t ≠ -1) :
    coeffBReal 3 t = 2 * t ^ 4 / (t ^ 2 - 1) ^ 2 :=
  Complex.ofReal_injective <| by
    rw [← coeffB_ofReal, coeffB_three (by exact_mod_cast ht1) (by exact_mod_cast ht2)]
    push_cast; rfl

/-- Closed-form evaluation $b_4(t) = t^4 (7 t^2 + 1) / (2 (t^2 - 1)^3)$ for $t \neq \pm 1$. -/
theorem coeffB_four {t : ℂ} (ht1 : t ≠ 1) (ht2 : t ≠ -1) :
    coeffB 4 t = t ^ 4 * (7 * t ^ 2 + 1) / (2 * (t ^ 2 - 1) ^ 3) := by
  rw [coeffB]; field_simp [sq_sub_one_ne_zero ht1 ht2]; ring
theorem coeffBReal_four {t : ℝ} (ht1 : t ≠ 1) (ht2 : t ≠ -1) :
    coeffBReal 4 t = t ^ 4 * (7 * t ^ 2 + 1) / (2 * (t ^ 2 - 1) ^ 3) :=
  Complex.ofReal_injective <| by
    rw [← coeffB_ofReal, coeffB_four (by exact_mod_cast ht1) (by exact_mod_cast ht2)]
    push_cast; rfl

/-! ### Formal polynomial antiderivative and Lauwerier polynomials $Q_m(\tau)$ -/

private lemma coeff_finset_sum {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X]) (n : ℕ) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := map_sum (lcoeff R n) f s
private lemma eval_finset_sum_eq {R ι : Type*} [CommSemiring R] (s : Finset ι) (f : ι → R[X])
    (x : R) : (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := map_sum (evalRingHom x) f s

/-- Formal antiderivative of a polynomial over a field, normalized to vanish at $0$. -/
noncomputable def polyAntideriv {R : Type*} [Field R] (P : Polynomial R) : Polynomial R :=
  ∑ r ∈ Finset.range (P.natDegree + 1), C (P.coeff r / (r + 1 : R)) * X ^ (r + 1)

theorem polyAntideriv_def {R : Type*} [Field R] (P : Polynomial R) : polyAntideriv P =
    ∑ r ∈ Finset.range (P.natDegree + 1), C (P.coeff r / (r + 1 : R)) * X ^ (r + 1) := by rfl

@[simp] theorem coeff_polyAntideriv_zero {R : Type*} [Field R] (P : Polynomial R) :
    (polyAntideriv P).coeff 0 = 0 := by simp [polyAntideriv]

@[simp] theorem coeff_polyAntideriv_succ {R : Type*} [Field R] (P : Polynomial R) (r : ℕ) :
    (polyAntideriv P).coeff (r + 1) = P.coeff r / (r + 1 : R) := by
  rw [polyAntideriv, coeff_finset_sum]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero, Nat.add_right_cancel_iff]
  by_cases hr : r < P.natDegree + 1
  · simp [hr]
  · simp [hr, coeff_eq_zero_of_natDegree_lt (p := P) (n := r) (by omega)]

theorem map_polyAntideriv {R S : Type*} [Field R] [Field S] (f : R →+* S) (P : Polynomial R) :
    (polyAntideriv P).map f = polyAntideriv (P.map f) := by ext (_ | r) <;> simp

theorem natDegree_polyAntideriv_le {R : Type*} [Field R] {P : Polynomial R} {d : ℕ}
    (hP : P.natDegree ≤ d) : (polyAntideriv P).natDegree ≤ d + 1 := by
  rw [natDegree_le_iff_coeff_eq_zero]; rintro (_ | r) hn; · omega
  rw [coeff_polyAntideriv_succ, coeff_eq_zero_of_natDegree_lt (by omega), zero_div]

private lemma intervalIntegral_pow_zero (r : ℕ) (τ : ℝ) :
    (∫ s in (0 : ℝ)..τ, s ^ r) = τ ^ (r + 1) / (r + 1 : ℝ) := by
  have hr0 : (r + 1 : ℝ) ≠ 0 := by positivity
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) τ,
      HasDerivAt (fun x : ℝ ↦ x ^ (r + 1) / (r + 1 : ℝ)) (s ^ r) s := fun s _ ↦ by
    have h := (hasDerivAt_pow (r + 1) s).div_const (r + 1 : ℝ)
    push_cast at h; simpa [Nat.add_sub_cancel, mul_div_cancel_left₀ _ hr0] using h
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((continuous_pow r).intervalIntegrable 0 τ)]; simp

private lemma integral_eval_eq_polyAntideriv_complex (P : ℂ[X]) (τ : ℝ) :
    (∫ s in (0 : ℝ)..τ, P.eval (s : ℂ)) = (polyAntideriv P).eval (τ : ℂ) := by
  have heq : (fun s : ℝ ↦ P.eval (s : ℂ)) =
      fun s : ℝ ↦ ∑ r ∈ Finset.range (P.natDegree + 1), P.coeff r * ((s ^ r : ℝ) : ℂ) := by
    ext s; rw [eval_eq_sum_range]; simp
  rw [heq, intervalIntegral.integral_finsetSum (f := fun r s ↦ P.coeff r * ((s ^ r : ℝ) : ℂ))
    (fun r _ ↦ ((Complex.continuous_ofReal.comp (continuous_pow r)).const_mul _).intervalIntegrable
      0 τ), eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_polyAntideriv_le (P := P) le_rfl))]
  nth_rw 2 [Finset.sum_range_succ']; rw [coeff_polyAntideriv_zero, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
    intervalIntegral_pow_zero, coeff_polyAntideriv_succ]; push_cast; ring

/-- Recursive Lauwerier polynomials $Q_m(\tau) \in \mathbb{C}[X]$ for parameter $t \in \mathbb{C}$.
-/
noncomputable def lauwerierPoly (α β : ℝ) (t : ℂ) : ℕ → Polynomial ℂ
  | 0 => 1
  | m + 1 => C (coeffA α β (m + 1) t) - ∑ k ∈ (Finset.Icc 1 (m + 1)).attach,
      C (coeffB (k.1 + 2) t) * polyAntideriv (lauwerierPoly α β t (m + 1 - k.1))
termination_by m => m
decreasing_by have := (Finset.mem_Icc.mp k.2).1; omega
/-- Recursive Lauwerier polynomials $Q_m(\tau) \in \mathbb{R}[X]$ for real parameter $t$. -/
noncomputable def lauwerierPolyReal (α β : ℝ) (t : ℝ) : ℕ → Polynomial ℝ
  | 0 => 1
  | m + 1 => C (coeffAReal α β (m + 1) t) - ∑ k ∈ (Finset.Icc 1 (m + 1)).attach,
      C (coeffBReal (k.1 + 2) t) * polyAntideriv (lauwerierPolyReal α β t (m + 1 - k.1))
termination_by m => m
decreasing_by have := (Finset.mem_Icc.mp k.2).1; omega

@[simp] theorem lauwerierPoly_zero (α β : ℝ) (t : ℂ) : lauwerierPoly α β t 0 = 1 := by
  simp [lauwerierPoly]
@[simp] theorem lauwerierPolyReal_zero (α β : ℝ) (t : ℝ) : lauwerierPolyReal α β t 0 = 1 := by
  simp [lauwerierPolyReal]

theorem lauwerierPoly_succ (α β : ℝ) (t : ℂ) (m : ℕ) :
    lauwerierPoly α β t (m + 1) = C (coeffA α β (m + 1) t) - ∑ k ∈ Finset.Icc 1 (m + 1),
      C (coeffB (k + 2) t) * polyAntideriv (lauwerierPoly α β t (m + 1 - k)) := by
  rw [lauwerierPoly]; congr 1
  exact Finset.sum_attach _ fun k ↦
    C (coeffB (k + 2) t) * polyAntideriv (lauwerierPoly α β t (m + 1 - k))
theorem lauwerierPolyReal_succ (α β : ℝ) (t : ℝ) (m : ℕ) :
    lauwerierPolyReal α β t (m + 1) = C (coeffAReal α β (m + 1) t) - ∑ k ∈ Finset.Icc 1 (m + 1),
      C (coeffBReal (k + 2) t) * polyAntideriv (lauwerierPolyReal α β t (m + 1 - k)) := by
  rw [lauwerierPolyReal]; congr 1
  exact Finset.sum_attach _ fun k ↦
    C (coeffBReal (k + 2) t) * polyAntideriv (lauwerierPolyReal α β t (m + 1 - k))

@[simp] theorem map_lauwerierPolyReal (α β : ℝ) (t : ℝ) (m : ℕ) :
    Polynomial.map (algebraMap ℝ ℂ) (lauwerierPolyReal α β t m) =
      lauwerierPoly α β (t : ℂ) m := by
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m; · simp
    rw [lauwerierPolyReal_succ, lauwerierPoly_succ, Polynomial.map_sub, map_C, Polynomial.map_sum]
    congr 1; · simp
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [Polynomial.map_mul, map_C, map_polyAntideriv, ih _ (by omega)]; simp

/-- The $m$-th Lauwerier polynomial has degree at most $m$. -/
theorem natDegree_lauwerierPoly_le (α β : ℝ) (t : ℂ) (m : ℕ) :
    (lauwerierPoly α β t m).natDegree ≤ m := by
  induction m using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m; · simp
    rw [lauwerierPoly_succ]
    refine (natDegree_sub_le _ _).trans (max_le (by simp)
      (natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_))
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hdeg := natDegree_polyAntideriv_le (ih (m + 1 - k) (by omega))
    exact (natDegree_C_mul_le _ _).trans (by omega)
theorem natDegree_lauwerierPolyReal_le (α β : ℝ) (t : ℝ) (m : ℕ) :
    (lauwerierPolyReal α β t m).natDegree ≤ m := by
  have h := natDegree_lauwerierPoly_le α β (t : ℂ) m
  rwa [← map_lauwerierPolyReal, natDegree_map_eq_of_injective (algebraMap ℝ ℂ).injective] at h

@[simp] theorem coeff_lauwerierPoly_zero (α β : ℝ) (t : ℂ) (m : ℕ) :
    (lauwerierPoly α β t m).coeff 0 = coeffA α β m t := by
  rcases m with _ | m <;> simp [lauwerierPoly_succ]
@[simp] theorem coeff_lauwerierPolyReal_zero (α β : ℝ) (t : ℝ) (m : ℕ) :
    (lauwerierPolyReal α β t m).coeff 0 = coeffAReal α β m t := by
  rcases m with _ | m <;> simp [lauwerierPolyReal_succ]

theorem coeff_lauwerierPoly_succ (α β : ℝ) (t : ℂ) (m r : ℕ) :
    (lauwerierPoly α β t (m + 1)).coeff (r + 1) = -((r + 1 : ℂ)⁻¹ *
      ∑ k ∈ Finset.Icc 1 (m + 1),
        coeffB (k + 2) t * (lauwerierPoly α β t (m + 1 - k)).coeff r) := by
  rw [lauwerierPoly_succ, coeff_sub, coeff_C_succ, zero_sub, coeff_finset_sum, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_C_mul, coeff_polyAntideriv_succ]; ring
theorem coeff_lauwerierPolyReal_succ (α β : ℝ) (t : ℝ) (m r : ℕ) :
    (lauwerierPolyReal α β t (m + 1)).coeff (r + 1) = -((r + 1 : ℝ)⁻¹ *
      ∑ k ∈ Finset.Icc 1 (m + 1),
        coeffBReal (k + 2) t * (lauwerierPolyReal α β t (m + 1 - k)).coeff r) :=
  Complex.ofReal_injective <| by
    simpa [← map_lauwerierPolyReal, coeff_map] using coeff_lauwerierPoly_succ α β (t : ℂ) m r

/-- Integral recurrence $Q_{m+1}(\tau) = a_{m+1}(t) - \sum_{k=1}^{m+1} b_{k+2}(t)
\int_0^\tau Q_{m+1-k}(s)\,ds$ for the Lauwerier polynomials. -/
theorem lauwerierPoly_eval_succ (α β : ℝ) (t : ℂ) (m : ℕ) (τ : ℝ) :
    (lauwerierPoly α β t (m + 1)).eval (τ : ℂ) = coeffA α β (m + 1) t -
      ∑ k ∈ Finset.Icc 1 (m + 1),
        coeffB (k + 2) t * ∫ s in (0 : ℝ)..τ, (lauwerierPoly α β t (m + 1 - k)).eval (s : ℂ) := by
  rw [lauwerierPoly_succ, eval_sub, eval_C, eval_finset_sum_eq]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C, integral_eval_eq_polyAntideriv_complex]
theorem lauwerierPolyReal_eval_succ (α β : ℝ) (t : ℝ) (m : ℕ) (τ : ℝ) :
    (lauwerierPolyReal α β t (m + 1)).eval τ = coeffAReal α β (m + 1) t -
      ∑ k ∈ Finset.Icc 1 (m + 1),
        coeffBReal (k + 2) t *
          ∫ s in (0 : ℝ)..τ, (lauwerierPolyReal α β t (m + 1 - k)).eval s := by
  have hev (k : ℕ) (x : ℝ) : (lauwerierPoly α β (t : ℂ) k).eval (x : ℂ) =
      (((lauwerierPolyReal α β t k).eval x : ℝ) : ℂ) := by
    rw [← map_lauwerierPolyReal, eval_map_algebraMap, aeval_ofReal_poly]
  exact Complex.ofReal_injective <| by
    simpa [hev, intervalIntegral.integral_ofReal] using lauwerierPoly_eval_succ α β (t : ℂ) m τ

theorem lauwerierPoly_eval_one (α β : ℝ) (t τ : ℂ) :
    (lauwerierPoly α β t 1).eval τ = coeffA α β 1 t - coeffB 3 t * τ := by
  have hp1 : polyAntideriv (1 : ℂ[X]) = X := by simp [polyAntideriv]
  simp [lauwerierPoly_succ, hp1]
theorem lauwerierPolyReal_eval_one (α β : ℝ) (t τ : ℝ) :
    (lauwerierPolyReal α β t 1).eval τ = coeffAReal α β 1 t - coeffBReal 3 t * τ := by
  have hp1 : polyAntideriv (1 : ℝ[X]) = X := by simp [polyAntideriv]
  simp [lauwerierPolyReal_succ, hp1]

private lemma coeff_one_lauwerierPoly_two (α β : ℝ) (t : ℂ) :
    (lauwerierPoly α β t 2).coeff 1 = -(coeffA α β 1 t * coeffB 3 t + coeffB 4 t) := by
  rw [coeff_lauwerierPoly_succ α β t 1 0, show Finset.Icc 1 2 = {1, 2} from rfl,
    Finset.sum_pair (by decide)]
  simp only [Nat.reduceAdd, Nat.reduceSub, coeff_lauwerierPoly_zero, coeffA_zero]; ring
private lemma coeff_two_lauwerierPoly_two (α β : ℝ) (t : ℂ) :
    (lauwerierPoly α β t 2).coeff 2 = coeffB 3 t ^ 2 / 2 := by
  have h11 : (lauwerierPoly α β t 1).coeff 1 = -coeffB 3 t := by
    simpa using coeff_lauwerierPoly_succ α β t 0 0
  have h01 : (lauwerierPoly α β t 0).coeff 1 = 0 := by simp [coeff_one]
  rw [coeff_lauwerierPoly_succ α β t 1 1, show Finset.Icc 1 2 = {1, 2} from rfl,
    Finset.sum_pair (by decide)]
  simp only [Nat.reduceAdd, Nat.reduceSub, h11, h01]; ring

theorem lauwerierPoly_eval_two (α β : ℝ) (t τ : ℂ) :
    (lauwerierPoly α β t 2).eval τ = coeffA α β 2 t -
      (coeffA α β 1 t * coeffB 3 t + coeffB 4 t) * τ + coeffB 3 t ^ 2 / 2 * τ ^ 2 := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le (natDegree_lauwerierPoly_le α β t 2)),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [coeff_lauwerierPoly_zero, coeff_one_lauwerierPoly_two, coeff_two_lauwerierPoly_two,
    pow_zero, pow_one]; ring
theorem lauwerierPolyReal_eval_two (α β : ℝ) (t τ : ℝ) :
    (lauwerierPolyReal α β t 2).eval τ = coeffAReal α β 2 t -
      (coeffAReal α β 1 t * coeffBReal 3 t + coeffBReal 4 t) * τ +
      coeffBReal 3 t ^ 2 / 2 * τ ^ 2 :=
  Complex.ofReal_injective <| by
    rw [← aeval_ofReal_poly, ← eval_map_algebraMap, map_lauwerierPolyReal, lauwerierPoly_eval_two]
    simp

/-! ### Asymptotic expansion coefficients $\mathcal{A}_j(t)$ and Laplace representation -/

/-- Complex asymptotic expansion coefficient $\mathcal{A}_j(t)$ for the Jacobi polynomials. -/
noncomputable def asymptoticCoeff (α β : ℝ) (j : ℕ) (t : ℂ) : ℂ :=
  ((-1 : ℂ) ^ j / (Real.sqrt Real.pi : ℂ)) * ((t ^ 2 - 1) / t ^ 2) ^ j *
    ∑ r ∈ Finset.range (2 * j + 1),
      (lauwerierPoly α β t (2 * j)).coeff r * ((t ^ 2 - 1) / t ^ 2) ^ r *
        (Real.Gamma ((j : ℝ) + (r : ℝ) + 1 / 2) : ℂ)
/-- Real asymptotic expansion coefficient $\mathcal{A}_j(t)$ for real parameter $t$. -/
noncomputable def asymptoticCoeffReal (α β : ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  ((-1 : ℝ) ^ j / Real.sqrt Real.pi) * ((t ^ 2 - 1) / t ^ 2) ^ j *
    ∑ r ∈ Finset.range (2 * j + 1),
      (lauwerierPolyReal α β t (2 * j)).coeff r * ((t ^ 2 - 1) / t ^ 2) ^ r *
        Real.Gamma ((j : ℝ) + (r : ℝ) + 1 / 2)

theorem asymptoticCoeff_def (α β : ℝ) (j : ℕ) (t : ℂ) :
    asymptoticCoeff α β j t = ((-1 : ℂ) ^ j / (Real.sqrt Real.pi : ℂ)) *
      ((t ^ 2 - 1) / t ^ 2) ^ j * ∑ r ∈ Finset.range (2 * j + 1),
        (lauwerierPoly α β t (2 * j)).coeff r * ((t ^ 2 - 1) / t ^ 2) ^ r *
          (Real.Gamma ((j : ℝ) + (r : ℝ) + 1 / 2) : ℂ) := by rfl
theorem asymptoticCoeffReal_def (α β : ℝ) (j : ℕ) (t : ℝ) :
    asymptoticCoeffReal α β j t = ((-1 : ℝ) ^ j / Real.sqrt Real.pi) *
      ((t ^ 2 - 1) / t ^ 2) ^ j * ∑ r ∈ Finset.range (2 * j + 1),
        (lauwerierPolyReal α β t (2 * j)).coeff r * ((t ^ 2 - 1) / t ^ 2) ^ r *
          Real.Gamma ((j : ℝ) + (r : ℝ) + 1 / 2) := by rfl
@[simp] theorem asymptoticCoeff_ofReal (α β : ℝ) (j : ℕ) (t : ℝ) :
    asymptoticCoeff α β j (t : ℂ) = (asymptoticCoeffReal α β j t : ℂ) := by
  have hcoeff (r : ℕ) : (lauwerierPoly α β (t : ℂ) (2 * j)).coeff r =
      ((lauwerierPolyReal α β t (2 * j)).coeff r : ℂ) := by
    rw [← map_lauwerierPolyReal, coeff_map]; simp
  simp [asymptoticCoeff, asymptoticCoeffReal, hcoeff]

/-- Equivalence of $\mathcal{A}_j(t)$ with the Laplace integral over $(0, \infty)$ of
$e^{-s} s^{j - 1/2} Q_{2j}(((t^2 - 1)/t^2)\,s)$. -/
theorem asymptoticCoeff_eq_laplaceIntegral (α β : ℝ) (j : ℕ) (t : ℂ) :
    asymptoticCoeff α β j t = ((-1 : ℂ) ^ j / (Real.sqrt Real.pi : ℂ)) *
      ((t ^ 2 - 1) / t ^ 2) ^ j * ∫ s in Set.Ioi (0 : ℝ),
        ((Real.exp (-s) * s ^ ((j : ℝ) - 1 / 2) : ℝ) : ℂ) *
          (lauwerierPoly α β t (2 * j)).eval (((t ^ 2 - 1) / t ^ 2) * (s : ℂ)) := by
  rw [asymptoticCoeff]; congr 1
  have hdeg := Nat.lt_succ_of_le (natDegree_lauwerierPoly_le α β t (2 * j))
  have hcongr : Set.EqOn
      (fun s : ℝ ↦ ((Real.exp (-s) * s ^ ((j : ℝ) - 1 / 2) : ℝ) : ℂ) *
        (lauwerierPoly α β t (2 * j)).eval (((t ^ 2 - 1) / t ^ 2) * (s : ℂ)))
      (fun s : ℝ ↦ ∑ r ∈ Finset.range (2 * j + 1),
        ((lauwerierPoly α β t (2 * j)).coeff r * ((t ^ 2 - 1) / t ^ 2) ^ r) *
          ((Real.exp (-s) * s ^ (((j : ℝ) + (r : ℝ) + 1 / 2) - 1) : ℝ) : ℂ))
      (Set.Ioi 0) := fun s hs ↦ by
    dsimp only; rw [eval_eq_sum_range' hdeg, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hrpow : s ^ ((j : ℝ) - 1 / 2) * s ^ r = s ^ (((j : ℝ) + (r : ℝ) + 1 / 2) - 1) := by
      rw [← Real.rpow_natCast s r, ← Real.rpow_add hs]; congr 1; ring
    rw [mul_pow, ← Complex.ofReal_pow, ← hrpow]; push_cast; ring
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr,
    integral_finsetSum (Finset.range (2 * j + 1)) fun r _ ↦
      (Real.GammaIntegral_convergent (by positivity)).ofReal.const_mul _]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [integral_const_mul]; congr 1
  rw [Real.Gamma_eq_integral (by positivity)]; exact integral_ofReal.symm
theorem asymptoticCoeffReal_eq_laplaceIntegral (α β : ℝ) (j : ℕ) (t : ℝ) :
    asymptoticCoeffReal α β j t = ((-1 : ℝ) ^ j / Real.sqrt Real.pi) *
      ((t ^ 2 - 1) / t ^ 2) ^ j * ∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * s ^ ((j : ℝ) - 1 / 2) *
        (lauwerierPolyReal α β t (2 * j)).eval (((t ^ 2 - 1) / t ^ 2) * s) := by
  have hInt : (∫ s in Set.Ioi (0 : ℝ), ((Real.exp (-s) * s ^ ((j : ℝ) - 1 / 2) : ℝ) : ℂ) *
      (lauwerierPoly α β (t : ℂ) (2 * j)).eval (((t : ℂ) ^ 2 - 1) / (t : ℂ) ^ 2 * (s : ℂ))) =
      ((∫ s in Set.Ioi (0 : ℝ), Real.exp (-s) * s ^ ((j : ℝ) - 1 / 2) *
        (lauwerierPolyReal α β t (2 * j)).eval (((t ^ 2 - 1) / t ^ 2) * s) : ℝ) : ℂ) := by
    refine (setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_).trans integral_ofReal
    rw [show ((t : ℂ) ^ 2 - 1) / (t : ℂ) ^ 2 * (s : ℂ) =
      ((((t ^ 2 - 1) / t ^ 2 * s) : ℝ) : ℂ) by push_cast; rfl,
      ← map_lauwerierPolyReal, eval_map_algebraMap, aeval_ofReal_poly, ← Complex.ofReal_mul]
    rfl
  exact Complex.ofReal_injective <| by
    rw [← asymptoticCoeff_ofReal, asymptoticCoeff_eq_laplaceIntegral, hInt]; push_cast; rfl

@[simp] theorem asymptoticCoeff_zero (α β : ℝ) (t : ℂ) : asymptoticCoeff α β 0 t = 1 := by
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  rw [asymptoticCoeff, show 2 * 0 + 1 = 1 from rfl, Finset.sum_range_one]
  simp only [pow_zero, mul_one, Nat.cast_zero, zero_add, show 2 * 0 = 0 from rfl,
    lauwerierPoly_zero, AddMonoidAlgebra.coeff_one_zero, Real.Gamma_one_half_eq]
  rw [one_mul, div_mul_cancel₀ 1 hpi]
@[simp] theorem asymptoticCoeffReal_zero (α β : ℝ) (t : ℝ) : asymptoticCoeffReal α β 0 t = 1 :=
  Complex.ofReal_injective (by simp [← asymptoticCoeff_ofReal])

/-- Explicit formula for $\mathcal{A}_1(t)$ in terms of $a_1(t), a_2(t), b_3(t), b_4(t)$. -/
theorem asymptoticCoeff_one (α β : ℝ) (t : ℂ) :
    asymptoticCoeff α β 1 t = -(15 * coeffB 3 t ^ 2 / 16) * ((t ^ 2 - 1) / t ^ 2) ^ 3 +
      (3 * (coeffA α β 1 t * coeffB 3 t + coeffB 4 t) / 4) * ((t ^ 2 - 1) / t ^ 2) ^ 2 -
      (coeffA α β 2 t / 2) * ((t ^ 2 - 1) / t ^ 2) := by
  have hpi : (Real.sqrt Real.pi : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr Real.pi_pos)
  have hg0 : Real.Gamma (3 / 2 : ℝ) = 1 / 2 * Real.sqrt Real.pi := by
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
  have hg1 : Real.Gamma (5 / 2 : ℝ) = 3 / 4 * Real.sqrt Real.pi := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num), hg0]; ring
  have hg2 : Real.Gamma (7 / 2 : ℝ) = 15 / 8 * Real.sqrt Real.pi := by
    rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num), hg1]; ring
  set w : ℂ := (t ^ 2 - 1) / t ^ 2; set p : ℂ := (Real.sqrt Real.pi : ℂ)
  rw [asymptoticCoeff, show 2 * 1 + 1 = 3 from rfl, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, show 2 * 1 = 2 from rfl,
    coeff_lauwerierPoly_zero, coeff_one_lauwerierPoly_two, coeff_two_lauwerierPoly_two, pow_zero,
    pow_one, show (1 : ℝ) + 0 + 1 / 2 = 3 / 2 by ring, show (1 : ℝ) + 1 + 1 / 2 = 5 / 2 by ring,
    show (1 : ℝ) + 2 + 1 / 2 = 7 / 2 by ring, hg0, hg1, hg2, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_one]
  linear_combination (coeffA α β 2 t / 2 * w -
    3 * (coeffA α β 1 t * coeffB 3 t + coeffB 4 t) / 4 * w ^ 2 +
    15 * coeffB 3 t ^ 2 / 16 * w ^ 3) * div_mul_cancel₀ (-1 : ℂ) hpi
theorem asymptoticCoeffReal_one (α β : ℝ) (t : ℝ) :
    asymptoticCoeffReal α β 1 t = -(15 * coeffBReal 3 t ^ 2 / 16) * ((t ^ 2 - 1) / t ^ 2) ^ 3 +
      (3 * (coeffAReal α β 1 t * coeffBReal 3 t + coeffBReal 4 t) / 4) * ((t ^ 2 - 1) / t ^ 2) ^ 2 -
      (coeffAReal α β 2 t / 2) * ((t ^ 2 - 1) / t ^ 2) := by
  apply Complex.ofReal_injective; rw [← asymptoticCoeff_ofReal, asymptoticCoeff_one]; simp

theorem asymptoticCoeff_one_zero_zero {t : ℂ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (ht2 : t ≠ -1) :
    asymptoticCoeff 0 0 1 t = (-t ^ 2 + 3) / (8 * (t ^ 2 - 1)) := by
  have h2 : t + 1 ≠ 0 := by grind
  rw [asymptoticCoeff_one, coeffA_one 0 0 ht1 ht2, coeffA_two 0 0 ht1 ht2,
    coeffB_three ht1 ht2, coeffB_four ht1 ht2]
  simp only [Complex.ofReal_zero]
  field_simp [ht0, sub_ne_zero.mpr ht1, h2, sq_sub_one_ne_zero ht1 ht2]; ring
theorem asymptoticCoeffReal_one_zero_zero {t : ℝ} (ht0 : t ≠ 0) (ht1 : t ≠ 1) (ht2 : t ≠ -1) :
    asymptoticCoeffReal 0 0 1 t = (-t ^ 2 + 3) / (8 * (t ^ 2 - 1)) :=
  Complex.ofReal_injective <| by
    rw [← asymptoticCoeff_ofReal, asymptoticCoeff_one_zero_zero
      (by exact_mod_cast ht0) (by exact_mod_cast ht1) (by exact_mod_cast ht2)]; push_cast; rfl

/-! ### Rational function representation $\mathcal{A}_p(t) = S_p(t) / T_p(t)$ -/

/-- Denominator polynomial $T_p(X) = (X^2 - 1)^p \in \mathbb{R}[X]$ for $\mathcal{A}_p$. -/
noncomputable def asymptoticDenPoly (p : ℕ) : Polynomial ℝ := (X ^ 2 - 1) ^ p
theorem asymptoticDenPoly_def (p : ℕ) : asymptoticDenPoly p = (X ^ 2 - 1) ^ p := by rfl

private noncomputable def clearedAPoly (α β : ℝ) (k : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range (k + 1), ∑ j ∈ Finset.range (k - i + 1),
    C ((2 : ℝ) ^ (k - i - j) * (ascPochhammer ℝ i).eval (-α) *
      (ascPochhammer ℝ j).eval (-β) / ((i.factorial : ℝ) * (j.factorial : ℝ))) *
      X ^ (k - i - j) * (X + 1) ^ i * (X - 1) ^ j
private noncomputable def clearedBPoly (k : ℕ) : ℝ[X] :=
  C (1 / (k + 2 : ℝ)) * ((C ((2 : ℝ) ^ (k + 2)) * X ^ (k + 2) -
    ((X - 1) ^ (k + 2) + (X + 1) ^ (k + 2))) /ₘ (X ^ 2 - 1))
private noncomputable def clearedQPoly (α β : ℝ) : ℕ → ℕ → ℝ[X]
  | m, 0 => clearedAPoly α β m
  | 0, _ + 1 => 0
  | m + 1, r + 1 => -C ((r + 1 : ℝ)⁻¹) *
      ∑ k ∈ Finset.Icc 1 (m + 1), clearedBPoly k * clearedQPoly α β (m + 1 - k) r

/-- Numerator polynomial $S_p(X) \in \mathbb{R}[X]$ clearing denominators in $\mathcal{A}_p(t)$ so
that $\mathcal{A}_p(t) = S_p(t) / (t^2 - 1)^p$ for $t \notin \{0, 1, -1\}$. -/
noncomputable def asymptoticNumPoly (α β : ℝ) (p : ℕ) : Polynomial ℝ :=
  ∑ r ∈ Finset.range (2 * p + 1),
    C ((-1 : ℝ) ^ p * Real.Gamma ((p : ℝ) + (r : ℝ) + 1 / 2) / Real.sqrt Real.pi) *
      clearedQPoly α β (2 * p) r

private lemma monic_X_sq_sub_one : (X ^ 2 - 1 : ℝ[X]).Monic := monic_X_pow_sub_C 1 (by decide)
private lemma natDegree_X_sq_sub_one : (X ^ 2 - 1 : ℝ[X]).natDegree = 2 := by
  simpa using natDegree_X_pow_sub_C (R := ℝ) (n := 2) (a := 1)

theorem monic_asymptoticDenPoly (p : ℕ) : (asymptoticDenPoly p).Monic := monic_X_sq_sub_one.pow p
theorem natDegree_asymptoticDenPoly (p : ℕ) : (asymptoticDenPoly p).natDegree = 2 * p := by
  rw [asymptoticDenPoly, monic_X_sq_sub_one.natDegree_pow, natDegree_X_sq_sub_one, mul_comm]

private lemma natDegree_X_add_one_pow_le (n : ℕ) : ((X + 1 : ℝ[X]) ^ n).natDegree ≤ n :=
  natDegree_pow_le.trans (by rw [show (1 : ℝ[X]) = C 1 from rfl, natDegree_X_add_C, mul_one])
private lemma natDegree_X_sub_one_pow_le (n : ℕ) : ((X - 1 : ℝ[X]) ^ n).natDegree ≤ n :=
  natDegree_pow_le.trans (by rw [show (1 : ℝ[X]) = C 1 from rfl, natDegree_X_sub_C, mul_one])

private lemma natDegree_clearedAPoly_le (α β : ℝ) (k : ℕ) : (clearedAPoly α β k).natDegree ≤ k := by
  refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦
    natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hj' : j ≤ k - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  refine (natDegree_mul_le.trans (add_le_add (natDegree_mul_le.trans (add_le_add
    ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _))
    (natDegree_X_add_one_pow_le i))) (natDegree_X_sub_one_pow_le j))).trans (by omega)

private lemma natDegree_clearedBPoly_le (k : ℕ) : (clearedBPoly k).natDegree ≤ k := by
  rw [clearedBPoly]; refine (natDegree_C_mul_le _ _).trans ?_
  rw [natDegree_divByMonic _ monic_X_sq_sub_one, natDegree_X_sq_sub_one]
  suffices h : (C ((2 : ℝ) ^ (k + 2)) * X ^ (k + 2) -
      ((X - 1 : ℝ[X]) ^ (k + 2) + (X + 1) ^ (k + 2))).natDegree ≤ k + 2 by omega
  exact (natDegree_sub_le _ _).trans (max_le ((natDegree_C_mul_le _ _).trans (natDegree_X_pow_le _))
    ((natDegree_add_le _ _).trans
      (max_le (natDegree_X_sub_one_pow_le _) (natDegree_X_add_one_pow_le _))))

private lemma natDegree_clearedQPoly_le (α β : ℝ) :
    ∀ r m : ℕ, (clearedQPoly α β m r).natDegree ≤ m
  | 0, m => natDegree_clearedAPoly_le α β m
  | _ + 1, 0 => by simp [clearedQPoly]
  | r + 1, m + 1 => by
      rw [clearedQPoly, neg_mul, natDegree_neg]
      refine (natDegree_C_mul_le _ _).trans (natDegree_sum_le_of_forall_le _ _ fun k hk ↦ ?_)
      have hle : k ≤ m + 1 := (Finset.mem_Icc.mp hk).2
      exact (natDegree_mul_le.trans (add_le_add (natDegree_clearedBPoly_le k)
        (natDegree_clearedQPoly_le α β r (m + 1 - k)))).trans (by omega)

theorem natDegree_asymptoticNumPoly_le (α β : ℝ) (p : ℕ) :
    (asymptoticNumPoly α β p).natDegree ≤ 2 * p :=
  natDegree_sum_le_of_forall_le _ _ fun r _ ↦
    (natDegree_C_mul_le _ _).trans (natDegree_clearedQPoly_le α β r (2 * p))

private lemma modByMonic_polyB_eq_zero (m : ℕ) (hm : 1 ≤ m) :
    ((C ((2 : ℝ) ^ m) * X ^ m - ((X - 1 : ℝ[X]) ^ m + (X + 1) ^ m)) %ₘ (X ^ 2 - 1)) = 0 := by
  set P : ℝ[X] := C ((2 : ℝ) ^ m) * X ^ m - ((X - 1) ^ m + (X + 1) ^ m)
  set R : ℝ[X] := P %ₘ (X ^ 2 - 1)
  have hdiv := modByMonic_add_div P (X ^ 2 - 1)
  have hm0 : m ≠ 0 := by omega
  have hP1 : P.eval 1 = 0 := by simp [P, zero_pow hm0, show (1 + 1 : ℝ) = 2 by ring]
  have hPm1 : P.eval (-1) = 0 := by
    simp only [P, eval_sub, eval_mul, eval_C, eval_pow, eval_X, eval_add, eval_one]
    rw [show (-1 - 1 : ℝ) = 2 * (-1) by ring, mul_pow, show (-1 + 1 : ℝ) = 0 by ring,
      zero_pow hm0, add_zero, sub_self]
  have hR1 : R.eval 1 = 0 := by simpa [R, hP1] using congrArg (eval 1) hdiv
  have hRm1 : R.eval (-1) = 0 := by simpa [R, hPm1] using congrArg (eval (-1)) hdiv
  have hdeg : R.natDegree < 2 := by
    refine (natDegree_modByMonic_lt P monic_X_sq_sub_one fun h ↦ ?_).trans_eq natDegree_X_sq_sub_one
    have hd := congrArg natDegree h; rw [natDegree_X_sq_sub_one, natDegree_one] at hd; omega
  rw [eval_eq_sum_range' hdeg, Finset.sum_range_succ, Finset.sum_range_one] at hR1 hRm1
  simp only [pow_zero, pow_one, mul_one] at hR1 hRm1
  ext (_ | _ | n) <;> simp only [coeff_zero]
  · linarith
  · linarith
  · exact coeff_eq_zero_of_natDegree_lt (by omega)

private lemma aeval_C_real (t : ℂ) (c : ℝ) : aeval t (C c) = (c : ℂ) := by
  simp [Algebra.algebraMap_eq_smul_one, Complex.real_smul]

private lemma aeval_clearedQPoly (α β : ℝ) {t : ℂ} (ht1 : t ≠ 1) (ht2 : t ≠ -1) :
    ∀ r m : ℕ, (lauwerierPoly α β t m).coeff r =
      t ^ (m + 2 * r) * aeval t (clearedQPoly α β m r) / (t ^ 2 - 1) ^ (m + r) := by
  have h1 : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
  have h2 : t + 1 ≠ 0 := by grind
  have h12 : t ^ 2 - 1 ≠ 0 := sq_sub_one_ne_zero ht1 ht2
  have hevA (k : ℕ) : coeffA α β k t =
      t ^ k * aeval t (clearedAPoly α β k) / (t ^ 2 - 1) ^ k := by
    rw [coeffA, clearedAPoly, map_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [map_sum, Finset.mul_sum, Finset.sum_div]; refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hj' : j ≤ k - i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hdenk : (t ^ 2 - 1) ^ k = ((t - 1) ^ i * (t + 1) ^ j * (t ^ 2 - 1) ^ (k - i - j)) *
        ((t + 1) ^ i * (t - 1) ^ j) := by
      nth_rw 1 [show k = i + j + (k - i - j) by omega]
      rw [pow_add, pow_add, show t ^ 2 - 1 = (t - 1) * (t + 1) by ring, mul_pow, mul_pow]; ring
    have hnz : (t + 1) ^ i * (t - 1) ^ j ≠ 0 := mul_ne_zero (pow_ne_zero i h2) (pow_ne_zero j h1)
    have ha := ascPochhammer_eval_ofReal i (-α); have hb := ascPochhammer_eval_ofReal j (-β)
    push_cast at ha hb; simp only [map_mul, aeval_C_real, map_pow, aeval_X, map_add, map_sub,
      map_one]; push_cast
    rw [ha, hb, hdenk, show 2 * k - i - j = k + (k - i - j) by omega, pow_add,
      ← mul_div_mul_right _ _ hnz]; ring
  have hevB (k : ℕ) : coeffB (k + 2) t =
      t ^ (k + 2) * aeval t (clearedBPoly k) / (t ^ 2 - 1) ^ (k + 1) := by
    set P : ℝ[X] := C ((2 : ℝ) ^ (k + 2)) * X ^ (k + 2) - ((X - 1) ^ (k + 2) + (X + 1) ^ (k + 2))
    have hP : P = (X ^ 2 - 1) * (P /ₘ (X ^ 2 - 1)) := by
      have h := modByMonic_add_div P (X ^ 2 - 1)
      rw [modByMonic_polyB_eq_zero (k + 2) (by omega), zero_add] at h; exact h.symm
    have hevP : aeval t P = (t ^ 2 - 1) * aeval t (P /ₘ (X ^ 2 - 1)) := by
      simpa using congrArg (aeval t) hP
    rw [coeffB, show (2 : ℂ) ^ (k + 2) * t ^ (k + 2) - ((t - 1) ^ (k + 2) + (t + 1) ^ (k + 2)) =
      aeval t P by simp [P], hevP, clearedBPoly, map_mul, aeval_C_real]
    push_cast; rw [pow_succ' (t ^ 2 - 1) (k + 1)]; field_simp [h12]; dsimp only [P]
  intro r; induction r with
  | zero => intro m; simp [clearedQPoly, hevA m]
  | succ r ih =>
    rintro (_ | m); · simp [clearedQPoly, coeff_one]
    rw [coeff_lauwerierPoly_succ, clearedQPoly, neg_mul, map_neg, map_mul, aeval_C_real, map_sum]
    push_cast; rw [mul_neg, neg_div, neg_inj, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
      Finset.sum_div]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hle : k ≤ m + 1 := (Finset.mem_Icc.mp hk).2
    rw [hevB k, ih (m + 1 - k), div_mul_div_comm, ← pow_add, map_mul,
      show (k + 1) + (m + 1 - k + r) = m + 1 + (r + 1) by omega,
      ← show t ^ (k + 2) * t ^ (m + 1 - k + 2 * r) = t ^ (m + 1 + 2 * (r + 1)) by
        rw [← pow_add]; congr 1; omega]
    ring

/-- Complex rational function identity $\mathcal{A}_p(t) = S_p(t) / T_p(t)$ for
$t \notin \{0, 1, -1\}$. -/
theorem asymptoticCoeff_eq_num_div_den (α β : ℝ) (p : ℕ) {t : ℂ}
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (ht2 : t ≠ -1) :
    asymptoticCoeff α β p t =
      aeval t (asymptoticNumPoly α β p) / aeval t (asymptoticDenPoly p) := by
  have h12 : t ^ 2 - 1 ≠ 0 := sq_sub_one_ne_zero ht1 ht2
  rw [asymptoticCoeff, asymptoticNumPoly, show aeval t (asymptoticDenPoly p) = (t ^ 2 - 1) ^ p by
    simp [asymptoticDenPoly], map_sum, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [aeval_clearedQPoly α β ht1 ht2 r (2 * p), map_mul, aeval_C_real]; push_cast
  rw [div_pow, div_pow, show (t ^ 2 - 1) ^ (2 * p + r) =
    (t ^ 2 - 1) ^ p * ((t ^ 2 - 1) ^ p * (t ^ 2 - 1) ^ r) by
      rw [← pow_add, ← pow_add]; congr 1; ring]
  field_simp [ht0, h12]
  rw [← show (t ^ 2) ^ p * (t ^ 2) ^ r = t ^ (2 * p + 2 * r) by
    rw [← pow_mul, ← pow_mul, ← pow_add]]; ring
theorem asymptoticCoeffReal_eq_num_div_den (α β : ℝ) (p : ℕ) {t : ℝ}
    (ht0 : t ≠ 0) (ht1 : t ≠ 1) (ht2 : t ≠ -1) :
    asymptoticCoeffReal α β p t =
      (asymptoticNumPoly α β p).eval t / (asymptoticDenPoly p).eval t :=
  Complex.ofReal_injective <| by
    rw [← asymptoticCoeff_ofReal, asymptoticCoeff_eq_num_div_den α β p
      (by exact_mod_cast ht0) (by exact_mod_cast ht1) (by exact_mod_cast ht2),
      aeval_ofReal_poly, aeval_ofReal_poly, Complex.ofReal_div]

theorem natDegree_asymptoticNumPoly_eq_iff (α β : ℝ) {p : ℕ} (hp : 1 ≤ p) :
    (asymptoticNumPoly α β p).natDegree = (asymptoticDenPoly p).natDegree ↔
      (asymptoticNumPoly α β p).coeff (2 * p) ≠ 0 := by
  rw [natDegree_asymptoticDenPoly]
  refine ⟨fun hdeg ↦ ?_, natDegree_eq_of_le_of_coeff_ne_zero (natDegree_asymptoticNumPoly_le α β p)⟩
  exact hdeg ▸ leadingCoeff_ne_zero.mpr fun h0 ↦
    (by omega : 2 * p ≠ 0) (by simpa [h0] using hdeg.symm)

theorem coeff_two_asymptoticNumPoly_one (α β : ℝ) :
    (asymptoticNumPoly α β 1).coeff 2 = -(2 * (α + β) ^ 2 + 2 * (α + β) + 1) / 8 := by
  set N : ℝ[X] := asymptoticNumPoly α β 1
  have hdeg : N.natDegree < 3 := Nat.lt_succ_of_le (natDegree_asymptoticNumPoly_le α β 1)
  have hev (x : ℝ) : N.eval x = N.coeff 0 + N.coeff 1 * x + N.coeff 2 * x ^ 2 := by
    rw [eval_eq_sum_range' hdeg, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, pow_one]; ring
  have hval {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ 1) (hx2 : x ≠ -1) (hx12 : x ^ 2 - 1 ≠ 0) :
      N.eval x = (x ^ 2 - 1) * asymptoticCoeffReal α β 1 x := by
    have hrat := asymptoticCoeffReal_eq_num_div_den α β 1 hx0 hx1 hx2
    rw [asymptoticDenPoly, pow_one, eval_sub, eval_pow, eval_X, eval_one] at hrat
    exact (mul_div_cancel₀ _ hx12).symm.trans (congrArg _ hrat.symm)
  rw [show N.coeff 2 = ((N.eval 3 + N.eval (-3)) - (N.eval 2 + N.eval (-2))) / 10 by
    rw [hev 3, hev (-3), hev 2, hev (-2)]; ring]
  simp (discharger := norm_num) only [hval, asymptoticCoeffReal_one, coeffAReal_one, coeffAReal_two,
    coeffBReal_three, coeffBReal_four]; ring

theorem natDegree_asymptoticNumPoly_one (α β : ℝ) :
    (asymptoticNumPoly α β 1).natDegree = (asymptoticDenPoly 1).natDegree := by
  rw [natDegree_asymptoticNumPoly_eq_iff α β le_rfl, show 2 * 1 = 2 from rfl,
    coeff_two_asymptoticNumPoly_one]
  nlinarith [sq_nonneg (α + β), sq_nonneg (α + β + 1)]

end Papers.arxiv_2508_04520
