module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Villa-Morales, Manuel Ramírez-Aranda,
   "An Application of Fractional Calculus to Column Theory", arXiv:2507.00021 (v1),
   https://arxiv.org/abs/2507.00021. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_00021.CaputoDeriv
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Buckling Parameters, Gamma-Ratio Power Series, and Deflection Profile

Formalizes the physical buckling parameters, Gamma-ratio power series coefficients, polynomial
truncations, and series deflection profile from Section 1
and Section 3 (`\label{SecAEx}`, Theorem `\label{Th1}`) of José Villa-Morales and Manuel
Ramírez-Aranda, *An Application of Fractional Calculus to Column Theory* (`arXiv:2507.00021v1`):

1. **Physical buckling parameters and symmetrized deflection**: defines `bucklingParam`
   ($\lambda = \frac{P}{EI\,\Gamma(2-\alpha)}$), `criticalBucklingForce`
   ($P = EI\,\Gamma(2-\alpha)\frac{s_0}{l^2}$), and `symmetrizedDeflection`
   ($w(x) = \frac{y(x) + y(l - x)}{2}$), establishing the critical load equivalence
   `bucklingParam_mul_sq_eq_iff`, the classical $\alpha = 1$ specialization
   `criticalBucklingForce_one`, and the symmetry identities `symmetrizedDeflection_sub` and
   `symmetrizedDeflection_zero_eq`.
2. **Gamma-ratio power series and local uniform convergence**: defines the recursive coefficients
   `seriesCoeff` ($a_k$), the factorial bound $a_k \le \frac{1}{k!}$, the truncation polynomials
   `approxPoly` ($p_n$), the entire limit series `limitSeries` ($p_\infty$), and the candidate
   deflection profile `bucklingSol` ($y(x) = b_1 x\,p_\infty(\lambda x^2)$), proving absolute
   summability, the zero characterization `bucklingSol_eq_zero_iff`, uniform convergence of $p_n$
   to $p_\infty$ on compact intervals, and continuity of $p_\infty$ on $\mathbb{R}$.

## Main declarations

- `Papers.arxiv_2507_00021.bucklingParam`,
  `Papers.arxiv_2507_00021.criticalBucklingForce`,
  `Papers.arxiv_2507_00021.symmetrizedDeflection`: column buckling physical parameters and
  symmetrized deflection profile.
- `Papers.arxiv_2507_00021.symmetrizedDeflection_sub`,
  `Papers.arxiv_2507_00021.symmetrizedDeflection_zero_eq`: symmetry of $w(x)$ about $l / 2$
  and equality of endpoint values $w(0) = w(l)$.
- `Papers.arxiv_2507_00021.seriesCoeff`, `Papers.arxiv_2507_00021.approxPoly`,
  `Papers.arxiv_2507_00021.limitSeries`, `Papers.arxiv_2507_00021.bucklingSol`: power series
  coefficients, partial-sum polynomials $p_n$, entire limit series $p_\infty$, and deflection
  profile $y(x)$.
- `Papers.arxiv_2507_00021.bucklingSol_eq_mul_limitSeries`,
  `Papers.arxiv_2507_00021.bucklingSol_eq_zero_iff`,
  `Papers.arxiv_2507_00021.tendstoUniformlyOn_approxPoly`,
  `Papers.arxiv_2507_00021.continuous_limitSeries`: product factorization, boundary-zero
  trichotomy, compact uniform convergence, and continuity of $p_\infty$.

## Source correspondence

- `Vigas2_v2.tex` Section 1 (eqs. `\label{Cde}`, symmetrized profile $w$):
  `bucklingParam`, `criticalBucklingForce`, `bucklingParam_mul_sq_eq_iff`,
  `criticalBucklingForce_one`, `symmetrizedDeflection`, `symmetrizedDeflection_sub`,
  `symmetrizedDeflection_zero_eq`.
- `Vigas2_v2.tex` Section 3 (`\label{SecAEx}`, Theorem `\label{Th1}`, boundary equation
  $y(l) = 0$): `seriesCoeff`, `seriesCoeff_le_inv_factorial`, `approxPoly`, `limitSeries`,
  `bucklingSol`, `bucklingSol_eq_mul_limitSeries`, `bucklingSol_eq_zero_iff`,
  `tendstoUniformlyOn_approxPoly`, `continuous_limitSeries`.

-/

@[expose] public section

namespace Papers.arxiv_2507_00021

open Filter Set

/-! ### Physical Parameters, Series Coefficients, and Polynomial Truncations -/

/-- Dimensionless buckling load parameter $\lambda = \frac{P}{EI\,\Gamma(2 - \alpha)}$. -/
noncomputable def bucklingParam (E I P α : ℝ) : ℝ :=
  P / (E * I * Real.Gamma (2 - α))

/-- Definitional expansion of `bucklingParam`. -/
theorem bucklingParam_def (E I P α : ℝ) :
    bucklingParam E I P α = P / (E * I * Real.Gamma (2 - α)) :=
  rfl

/-- Critical buckling force $P = EI\,\Gamma(2 - \alpha) \frac{s_0}{l^2}$ associated with the
smallest positive root $s_0$ of $p_\infty$ and beam length $l$. -/
noncomputable def criticalBucklingForce (E I l α s₀ : ℝ) : ℝ :=
  E * I * Real.Gamma (2 - α) * (s₀ / l ^ 2)

/-- Definitional expansion of `criticalBucklingForce`. -/
theorem criticalBucklingForce_def (E I l α s₀ : ℝ) :
    criticalBucklingForce E I l α s₀ = E * I * Real.Gamma (2 - α) * (s₀ / l ^ 2) :=
  rfl

/-- Symmetrized deflection profile $w(x) = \frac{y(x) + y(l - x)}{2}$ on $[0, l]$. -/
noncomputable def symmetrizedDeflection (y : ℝ → ℝ) (l x : ℝ) : ℝ :=
  (y x + y (l - x)) / 2

/-- Symmetry of `symmetrizedDeflection` about the midpoint $l / 2$:
$w(l - x) = w(x)$ for all $x \in \mathbb{R}$. -/
theorem symmetrizedDeflection_sub (y : ℝ → ℝ) (l x : ℝ) :
    symmetrizedDeflection y l (l - x) = symmetrizedDeflection y l x := by
  unfold symmetrizedDeflection
  rw [sub_sub_cancel, add_comm]

/-- Endpoint symmetry of `symmetrizedDeflection`: $w(0) = w(l)$. -/
theorem symmetrizedDeflection_zero_eq (y : ℝ → ℝ) (l : ℝ) :
    symmetrizedDeflection y l 0 = symmetrizedDeflection y l l := by
  unfold symmetrizedDeflection
  rw [sub_zero, sub_self, add_comm]

/-- Equivalence between the eigenvalue equation $\lambda l^2 = s_0$ and the critical load formula
$P = EI\,\Gamma(2 - \alpha) \frac{s_0}{l^2}$ for $E > 0$, $I > 0$, $l \ne 0$, and $\alpha < 2$. -/
theorem bucklingParam_mul_sq_eq_iff {E I P l α s₀ : ℝ}
    (hE : 0 < E) (hI : 0 < I) (hl : l ≠ 0) (hα : α < 2) :
    bucklingParam E I P α * l ^ 2 = s₀ ↔ P = criticalBucklingForce E I l α s₀ := by
  have hG : Real.Gamma (2 - α) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hEI : E * I * Real.Gamma (2 - α) ≠ 0 := by positivity
  have hl2 : l ^ 2 ≠ 0 := pow_ne_zero 2 hl
  unfold bucklingParam criticalBucklingForce
  constructor
  · intro h
    calc P = (P / (E * I * Real.Gamma (2 - α)) * l ^ 2) *
          (E * I * Real.Gamma (2 - α) / l ^ 2) := by field_simp [hEI, hl2]
      _ = s₀ * (E * I * Real.Gamma (2 - α) / l ^ 2) := by rw [h]
      _ = E * I * Real.Gamma (2 - α) * (s₀ / l ^ 2) := by ring
  · intro h
    rw [h]
    field_simp [hEI, hl2]

/-- Specialization of `criticalBucklingForce` at $\alpha = 1$ and $s_0 = \pi^2$ to Euler's
classical critical load formula $P = \frac{EI\,\pi^2}{l^2}$. -/
theorem criticalBucklingForce_one (E I l : ℝ) :
    criticalBucklingForce E I l 1 (Real.pi ^ 2) = E * I * Real.pi ^ 2 / l ^ 2 := by
  unfold criticalBucklingForce
  norm_num [Real.Gamma_one]
  ring

/-- Power series coefficients $a_0 := 1$ and
$a_k := \prod_{i=1}^k \frac{\Gamma(2i + 1 - \alpha)}{\Gamma(2i + 2)}$ for $k \ge 1$. -/
noncomputable def seriesCoeff (α : ℝ) (k : ℕ) : ℝ :=
  ∏ i ∈ Finset.Icc 1 k, Real.Gamma (2 * (i : ℝ) + 1 - α) / Real.Gamma (2 * (i : ℝ) + 2)

/-- Zero-th coefficient $a_0 = 1$. -/
@[simp] theorem seriesCoeff_zero (α : ℝ) : seriesCoeff α 0 = 1 := by
  simp [seriesCoeff]

/-- Step recurrence $a_{k+1} = a_k \frac{\Gamma(2k + 3 - \alpha)}{\Gamma(2k + 4)}$. -/
theorem seriesCoeff_succ (α : ℝ) (k : ℕ) :
    seriesCoeff α (k + 1) =
      seriesCoeff α k * (Real.Gamma (2 * (k : ℝ) + 3 - α) / Real.Gamma (2 * (k : ℝ) + 4)) := by
  unfold seriesCoeff
  rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ k + 1)]
  congr 1
  push_cast
  ring_nf

/-- Positivity of $a_k$ for all $k \in \mathbb{N}$ whenever $\alpha < 3$. -/
theorem seriesCoeff_pos {α : ℝ} (hα : α < 3) (k : ℕ) : 0 < seriesCoeff α k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [seriesCoeff_succ]
    have h1 : 0 < Real.Gamma (2 * (k : ℝ) + 3 - α) :=
      Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have h2 : 0 < Real.Gamma (2 * (k : ℝ) + 4) :=
      Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
    exact mul_pos ih (div_pos h1 h2)

/-- Inverse ratio identity $a_{k+1} \frac{\Gamma(2k + 4)}{\Gamma(2k + 3 - \alpha)} = a_k$
for $\alpha < 3$. -/
theorem seriesCoeff_succ_mul_gamma_ratio {α : ℝ} (hα : α < 3) (k : ℕ) :
    seriesCoeff α (k + 1) *
        (Real.Gamma (2 * (k : ℝ) + 4) / Real.Gamma (2 * (k : ℝ) + 3 - α)) =
      seriesCoeff α k := by
  rw [seriesCoeff_succ]
  have h1 : Real.Gamma (2 * (k : ℝ) + 3 - α) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
  have h2 : Real.Gamma (2 * (k : ℝ) + 4) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).ne'
  field_simp [h1, h2]

/-- Factorial upper bound $a_k \le \frac{1}{k!}$ for all $\alpha \in (0, 1]$ and
$k \in \mathbb{N}$. -/
theorem seriesCoeff_le_inv_factorial {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (k : ℕ) :
    seriesCoeff α k ≤ (k.factorial : ℝ)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [seriesCoeff_succ]
    have hnum_le : Real.Gamma (2 * (k : ℝ) + 3 - α) ≤ Real.Gamma (2 * (k : ℝ) + 3) :=
      (Real.Gamma_strictMonoOn_Ici
        (by linarith [Nat.cast_nonneg (α := ℝ) k] : (2 : ℝ) ≤ 2 * (k : ℝ) + 3 - α)
        (by linarith [Nat.cast_nonneg (α := ℝ) k] : (2 : ℝ) ≤ 2 * (k : ℝ) + 3)
        (by linarith)).le
    have hden_eq : Real.Gamma (2 * (k : ℝ) + 4) =
        (2 * (k : ℝ) + 3) * Real.Gamma (2 * (k : ℝ) + 3) := by
      rw [show 2 * (k : ℝ) + 4 = (2 * (k : ℝ) + 3) + 1 by ring,
        Real.Gamma_add_one (show 2 * (k : ℝ) + 3 ≠ 0 by
          linarith [Nat.cast_nonneg (α := ℝ) k])]
    have hG3 : 0 < Real.Gamma (2 * (k : ℝ) + 3) :=
      Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hratio_le : Real.Gamma (2 * (k : ℝ) + 3 - α) / Real.Gamma (2 * (k : ℝ) + 4) ≤
        ((k + 1 : ℕ) : ℝ)⁻¹ := by
      rw [hden_eq]
      calc Real.Gamma (2 * (k : ℝ) + 3 - α) / ((2 * (k : ℝ) + 3) * Real.Gamma (2 * (k : ℝ) + 3))
          ≤ Real.Gamma (2 * (k : ℝ) + 3) / ((2 * (k : ℝ) + 3) * Real.Gamma (2 * (k : ℝ) + 3)) := by
            gcongr
        _ = (2 * (k : ℝ) + 3)⁻¹ := by field_simp [hG3.ne']
        _ ≤ ((k + 1 : ℕ) : ℝ)⁻¹ := by
            rw [inv_le_inv₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)]
            push_cast
            linarith [Nat.cast_nonneg (α := ℝ) k]
    have ha_nn : 0 ≤ seriesCoeff α k := (seriesCoeff_pos (by linarith) k).le
    have hr_nn : 0 ≤ Real.Gamma (2 * (k : ℝ) + 3 - α) / Real.Gamma (2 * (k : ℝ) + 4) :=
      div_nonneg (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).le
        (Real.Gamma_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])).le
    calc seriesCoeff α k * (Real.Gamma (2 * (k : ℝ) + 3 - α) / Real.Gamma (2 * (k : ℝ) + 4))
        ≤ (k.factorial : ℝ)⁻¹ * ((k + 1 : ℕ) : ℝ)⁻¹ := mul_le_mul ih hratio_le hr_nn (by positivity)
      _ = ((k + 1).factorial : ℝ)⁻¹ := by
          rw [Nat.factorial_succ, Nat.cast_mul, mul_inv, mul_comm]

/-- Degree-$n$ truncation polynomial $p_n(x) = \sum_{k=0}^n (-1)^k a_k x^k$. -/
noncomputable def approxPoly (α : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * seriesCoeff α k * x ^ k

/-- Definitional expansion of `approxPoly`. -/
theorem approxPoly_def (α : ℝ) (n : ℕ) (x : ℝ) :
    approxPoly α n x = ∑ k ∈ Finset.range (n + 1), (-1 : ℝ) ^ k * seriesCoeff α k * x ^ k :=
  rfl

/-- Entire limit series $p_\infty(x) = \sum_{k=0}^\infty (-1)^k a_k x^k$. -/
noncomputable def limitSeries (α : ℝ) (x : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * seriesCoeff α k * x ^ k

/-- Definitional expansion of `limitSeries`. -/
theorem limitSeries_def (α x : ℝ) :
    limitSeries α x = ∑' k : ℕ, (-1 : ℝ) ^ k * seriesCoeff α k * x ^ k :=
  rfl

/-- Candidate series solution $y(x) = b_1 \left(x + \sum_{k=1}^\infty (-1)^k a_k \lambda^k
x^{2k+1}\right)$ of the Caputo fractional buckling initial value problem. -/
noncomputable def bucklingSol (α lam b₁ x : ℝ) : ℝ :=
  b₁ * (x + ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * seriesCoeff α (k + 1) * lam ^ (k + 1) *
    x ^ (2 * (k + 1) + 1))

/-- Definitional expansion of `bucklingSol`. -/
theorem bucklingSol_def (α lam b₁ x : ℝ) :
    bucklingSol α lam b₁ x =
      b₁ * (x + ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * seriesCoeff α (k + 1) * lam ^ (k + 1) *
        x ^ (2 * (k + 1) + 1)) :=
  rfl

/-- Evaluation of `approxPoly` at $x = 0$: $p_n(0) = 1$. -/
@[simp] theorem approxPoly_zero (α : ℝ) (n : ℕ) : approxPoly α n 0 = 1 := by
  unfold approxPoly
  rw [Finset.sum_range_succ']
  simp

/-- Step difference $p_{n+1}(x) - p_n(x) = (-1)^{n+1} a_{n+1} x^{n+1}$. -/
theorem approxPoly_succ (α : ℝ) (n : ℕ) (x : ℝ) :
    approxPoly α (n + 1) x = approxPoly α n x + (-1 : ℝ) ^ (n + 1) * seriesCoeff α (n + 1) *
      x ^ (n + 1) := by
  unfold approxPoly
  rw [Finset.sum_range_succ]

/-- Continuity of `approxPoly α n`. -/
theorem continuous_approxPoly (α : ℝ) (n : ℕ) : Continuous (approxPoly α n) := by
  unfold approxPoly
  fun_prop

/-- Absolute summability of the series defining `limitSeries α x` for all $\alpha \in (0, 1]$ and
$x \in \mathbb{R}$. -/
theorem summable_norm_limitSeries_term {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (x : ℝ) :
    Summable fun k : ℕ ↦ ‖(-1 : ℝ) ^ k * seriesCoeff α k * x ^ k‖ := by
  refine (Real.summable_pow_div_factorial |x|).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun k ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg (1 : ℝ), abs_one, one_pow, one_mul,
    abs_of_pos (seriesCoeff_pos (by linarith) k), abs_pow, div_eq_mul_inv, mul_comm (|x| ^ k)]
  exact mul_le_mul_of_nonneg_right (seriesCoeff_le_inv_factorial hα0 hα1 k)
    (pow_nonneg (abs_nonneg x) k)

/-- Summability of the series defining `limitSeries α x`. -/
theorem summable_limitSeries_term {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (x : ℝ) :
    Summable fun k : ℕ ↦ (-1 : ℝ) ^ k * seriesCoeff α k * x ^ k :=
  (summable_norm_limitSeries_term hα0 hα1 x).of_norm

/-- Evaluation of `limitSeries` at $x = 0$: $p_\infty(0) = 1$. -/
@[simp] theorem limitSeries_zero (α : ℝ) : limitSeries α 0 = 1 := by
  unfold limitSeries
  rw [Summable.tsum_eq_zero_add]
  · simp
  · refine ⟨1, ?_⟩
    convert hasSum_single 0 (fun b hb ↦ ?_)
    · simp
    · simp [hb]

/-- Tail representation $p_\infty(x) - p_n(x) = \sum_{k=0}^\infty (-1)^{n+1+k} a_{n+1+k} x^{n+1+k}$
for $\alpha \in (0, 1]$. -/
theorem limitSeries_sub_approxPoly {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (n : ℕ) (x : ℝ) :
    limitSeries α x - approxPoly α n x =
      ∑' k : ℕ, (-1 : ℝ) ^ (n + 1 + k) * seriesCoeff α (n + 1 + k) * x ^ (n + 1 + k) := by
  have hs := summable_limitSeries_term hα0 hα1 x
  unfold limitSeries approxPoly
  rw [← hs.sum_add_tsum_nat_add (n + 1), add_sub_cancel_left]
  congr 1
  ext k
  rw [Nat.add_comm k (n + 1)]

/-- Factorization $y(x) = b_1 x\,p_\infty(\lambda x^2)$ for $\alpha \in (0, 1]$. -/
theorem bucklingSol_eq_mul_limitSeries {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (lam b₁ x : ℝ) :
    bucklingSol α lam b₁ x = b₁ * x * limitSeries α (lam * x ^ 2) := by
  have hs := summable_limitSeries_term hα0 hα1 (lam * x ^ 2)
  unfold bucklingSol limitSeries
  rw [← hs.sum_add_tsum_nat_add 1, Finset.sum_range_one]
  simp only [pow_zero, seriesCoeff_zero, mul_one]
  have hterm : (∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * seriesCoeff α (k + 1) * lam ^ (k + 1) *
        x ^ (2 * (k + 1) + 1)) =
      x * ∑' k : ℕ, (-1 : ℝ) ^ (k + 1) * seriesCoeff α (k + 1) * (lam * x ^ 2) ^ (k + 1) := by
    rw [← tsum_mul_left]
    congr 1
    ext k
    rw [mul_pow, ← pow_mul, pow_add _ (2 * (k + 1)) 1, pow_one]
    ring
  rw [hterm]
  ring

/-- Zero characterization for the series deflection profile: for $\alpha \in (0, 1]$,
$y(x) = 0$ if and only if $b_1 = 0$, $x = 0$, or $p_\infty(\lambda x^2) = 0$. In particular, at
$x = l$, $y(l) = 0$ means either the trivial undeflected state $b_1 = 0$, $l = 0$, or the
buckling eigenvalue equation $p_\infty(\lambda l^2) = 0$. -/
theorem bucklingSol_eq_zero_iff {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (lam b₁ x : ℝ) :
    bucklingSol α lam b₁ x = 0 ↔ b₁ = 0 ∨ x = 0 ∨ limitSeries α (lam * x ^ 2) = 0 := by
  rw [bucklingSol_eq_mul_limitSeries hα0 hα1 lam b₁ x, mul_eq_zero, mul_eq_zero, or_assoc]

/-- Uniform convergence of `approxPoly α n` to `limitSeries α` on every closed interval $[a, b]$
for $\alpha \in (0, 1]$, and consequent continuity of `limitSeries α`. -/
theorem tendstoUniformlyOn_approxPoly {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (a b : ℝ) :
    TendstoUniformlyOn (approxPoly α) (limitSeries α) atTop (Icc a b) := by
  set R : ℝ := max |a| |b|
  have hR_nn : 0 ≤ R := le_trans (abs_nonneg a) (le_max_left _ _)
  have hu : Summable fun k : ℕ ↦ R ^ k / (k.factorial : ℝ) :=
    Real.summable_pow_div_factorial R
  have hbound : ∀ (k : ℕ) (x : ℝ), x ∈ Icc a b →
      ‖(-1 : ℝ) ^ k * seriesCoeff α k * x ^ k‖ ≤ R ^ k / (k.factorial : ℝ) := by
    intro k x hx
    have hxR : |x| ≤ R := abs_le.mpr ⟨by linarith [neg_abs_le a, le_max_left |a| |b|, hx.1],
      by linarith [le_abs_self b, le_max_right |a| |b|, hx.2]⟩
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_pow, abs_neg (1 : ℝ), abs_one, one_pow, one_mul,
      abs_of_pos (seriesCoeff_pos (by linarith) k), abs_pow, div_eq_mul_inv]
    calc seriesCoeff α k * |x| ^ k
        ≤ (k.factorial : ℝ)⁻¹ * R ^ k :=
          mul_le_mul (seriesCoeff_le_inv_factorial hα0 hα1 k)
            (pow_le_pow_left₀ (abs_nonneg x) hxR k) (by positivity) (by positivity)
      _ = R ^ k * (k.factorial : ℝ)⁻¹ := mul_comm _ _
  have hseq := tendstoUniformlyOn_tsum_nat hu hbound
  intro u hu_mem
  exact (tendsto_add_atTop_nat 1).eventually (hseq u hu_mem)

/-- Continuity of `limitSeries α` on $\mathbb{R}$ for $\alpha \in (0, 1]$. -/
theorem continuous_limitSeries {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    Continuous (limitSeries α) := by
  rw [continuous_iff_continuousAt]
  intro x
  have hfreq : ∃ᶠ n : ℕ in atTop, ContinuousOn (approxPoly α n) (Icc (x - 1) (x + 1)) :=
    (Filter.Eventually.of_forall fun n ↦ (continuous_approxPoly α n).continuousOn).frequently
  have hcontOn : ContinuousOn (limitSeries α) (Icc (x - 1) (x + 1)) :=
    (tendstoUniformlyOn_approxPoly hα0 hα1 (x - 1) (x + 1)).continuousOn hfreq
  exact hcontOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

end Papers.arxiv_2507_00021
