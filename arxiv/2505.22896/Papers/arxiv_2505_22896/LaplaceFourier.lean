module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. D. George, C. Vignat, "Exploring
   Integration by Differentiation", arXiv:2505.22896, https://arxiv.org/abs/2505.22896. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.OneDimDistribution
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Papers.arxiv_2505_22896.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Laplace Limits, Proposition 1, and Fourier–Dirac Pairing

Formalizes the remainder of Section 1 of R. D. George and C. Vignat, "Exploring Integration by
Differentiation" (`arXiv:2505.22896`, `paper2.tex`):

1. **Laplace limit rule & sign repair** (`\label{Laplace limit}`, `paper2.tex:99-120`):
   counterexample showing `f(+∂_x)(1/x)` yields `-1 ≠ 1` for `f(y) = exp(-y)`, together with the
   repaired rule `f(-∂_x)(1/x)` on exponential-polynomial monomials `y^k exp(-b y)` (`b > 0`).
2. **Proposition 1** (`\label{prop1}`, `paper2.tex:126-134`): iterated factorization
   `∫_I e^{-xy} f(y) g(y) dy = f(-∂_x) g(-∂_x) ∫_I e^{-xy} dy`.
3. **Schwartz/tempered Fourier–Dirac pairing** (`paper2.tex:87-90`, `\label{Fourier limit}`):
   pairing polynomials against Fourier transforms via iterated derivatives of `δ₀`, the
   `L87, 89` normalization/sign counterexamples (`not_fourier_dirac_pairing_paper_eq`), and the
   dominated-convergence justification of the `x → 0` Fourier limit.

## Main declarations

* `Papers.«arxiv-2505.22896».pseudoDiffOp_exp_neg_inv`
* `Papers.«arxiv-2505.22896».not_integral_Ioi_eq_tendsto_pseudoDiffOpPos`
* `Papers.«arxiv-2505.22896».expPolyCoeff`,
  `Papers.«arxiv-2505.22896».hasSum_expPolyCoeff`,
  `Papers.«arxiv-2505.22896».pseudoDiffOp_pow_mul_exp_neg_inv`
* `Papers.«arxiv-2505.22896».prop1_laplace_factorization`
* `Papers.«arxiv-2505.22896».schwartz_fourier_dirac_pairing_pow`,
  `Papers.«arxiv-2505.22896».schwartz_fourier_dirac_pairing`,
  `Papers.«arxiv-2505.22896».tendsto_fourier_integral_nhds_zero`,
  `Papers.«arxiv-2505.22896».not_fourier_dirac_pairing_paper_eq`

## Source correspondence

* `paper2.tex` Section 1 (`L87-135`), `\label{Laplace limit}` (`L99`), `\label{Fourier limit}`
  (`L106`), `\label{prop1}` (`L127`).

## Formalization notes

* `\eqref{Laplace limit}` (`paper2.tex:103`) writes `f(\partial_x)(1/x)` without the minus sign;
  for `f(y) = exp(-y)` this yields `(x - 1)⁻¹ → -1 ≠ 1` (see
  `not_integral_Ioi_eq_tendsto_pseudoDiffOpPos`). The repaired identity uses `f(-∂_x)(1/x)`.
* `paper2.tex:89` defines `\delta(x) = \int_{-\infty}^\infty e^{-ixy} dy`, omitting the `1/(2π)`
  normalization required by `\eqref{Fourier limit}` and Fourier inversion.
* `paper2.tex:87` writes `\int_{-\infty}^\infty f(y) e^{-ixy} dy = 2\pi f(-i \partial_x) \delta(x)`:
  the `e^{-ixy}` kernel pairs with `f(+i ∂_x) δ`, whereas `f(-i ∂_x) δ` pairs with `e^{+ixy}` (as
  used in Section 2.2); at `x = 0` (`\eqref{Fourier limit}`), both agree on the full-line integral.
-/

public section

namespace Papers.arxiv_2505_22896

open Filter MeasureTheory Set Topology
open scoped BigOperators ContDiff ENNReal FourierTransform LineDeriv Nat SchwartzMap

/-! ### Laplace limits, sign-repaired limit rule, and Proposition 1 -/

section LaplaceLimitsAndProp1

private lemma iteratedDeriv_inv_eq (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    iteratedDeriv n (fun u : ℝ ↦ u⁻¹) x = (-1 : ℝ) ^ n * (n ! : ℝ) / x ^ (n + 1) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ]
    have hcongr : iteratedDeriv n (fun u : ℝ ↦ u⁻¹) =ᶠ[𝓝 x]
        fun u : ℝ ↦ (-1 : ℝ) ^ n * (n ! : ℝ) / u ^ (n + 1) := by
      filter_upwards [eventually_ne_nhds hx] with u hu
      exact ih hu
    rw [hcongr.deriv_eq]
    have hd_pow : HasDerivAt (fun u : ℝ ↦ u ^ (n + 1)) (((n + 1 : ℕ) : ℝ) * x ^ n) x := by
      simpa using hasDerivAt_pow (n + 1) x
    have hd_inv : HasDerivAt (fun u : ℝ ↦ (u ^ (n + 1))⁻¹)
        (-(((n + 1 : ℕ) : ℝ) * x ^ n) / (x ^ (n + 1)) ^ 2) x :=
      hd_pow.inv (pow_ne_zero (n + 1) hx)
    have hd := hd_inv.const_mul ((-1 : ℝ) ^ n * (n ! : ℝ))
    have heq : (fun u : ℝ ↦ (-1 : ℝ) ^ n * (n ! : ℝ) / u ^ (n + 1)) =
        fun u : ℝ ↦ (-1 : ℝ) ^ n * (n ! : ℝ) * (u ^ (n + 1))⁻¹ := by
      ext u; rw [div_eq_mul_inv]
    rw [heq, hd.deriv, Nat.factorial_succ, Nat.cast_mul, pow_succ' (-1 : ℝ) n]
    field_simp [hx]
    ring

/-- Exact closed form of `f(-∂_x)(1/x)` for `f(y) = e^{-b y}` (`b > 0`) on `x > b`:
`pseudoDiffOp (fun n ↦ (-b)^n / n!) (u ↦ u⁻¹) x = (x + b)⁻¹`, which extends continuously as
`x → 0⁺` to `b⁻¹ = ∫_0^∞ e^{-b y} dy` (repairing `\eqref{Laplace limit}` at `paper2.tex:103`). -/
theorem pseudoDiffOp_exp_neg_inv {b x : ℝ} (hb : 0 < b) (hbx : b < x) :
    pseudoDiffOp (fun n : ℕ ↦ (-b) ^ n / (n ! : ℝ)) (fun u : ℝ ↦ u⁻¹) x = (x + b)⁻¹ := by
  have hx : 0 < x := lt_trans hb hbx
  have habs : Summable fun n : ℕ ↦ |(-b) ^ n / (n ! : ℝ)| * (n ! : ℝ) / x ^ (n + 1) := by
    have hgeom : Summable fun n : ℕ ↦ (1 / x) * (b / x) ^ n :=
      (summable_geometric_of_lt_one (div_nonneg hb.le hx.le)
        ((div_lt_one hx).mpr hbx)).mul_left (1 / x)
    refine hgeom.congr fun n ↦ ?_
    rw [abs_div, abs_pow, abs_neg, abs_of_pos hb, abs_of_pos (by positivity : (0 : ℝ) < n !)]
    rw [div_mul_cancel₀ _ (by positivity : (n ! : ℝ) ≠ 0), pow_succ, div_pow]
    ring
  have h1 := (pseudoDiffOp_laplace_Ioi hx habs).symm
  have h2 : ∫ y in Ioi (0 : ℝ), (∑' n : ℕ, (-b) ^ n / (n ! : ℝ) * y ^ n) * Real.exp (-(x * y)) =
      (x + b)⁻¹ := by
    have heq : (fun y : ℝ ↦ (∑' n : ℕ, (-b) ^ n / (n ! : ℝ) * y ^ n) * Real.exp (-(x * y))) =
        fun y : ℝ ↦ Real.exp (-((x + b) * y)) := by
      ext y
      have hexp : (∑' n : ℕ, (-b) ^ n / (n ! : ℝ) * y ^ n) = Real.exp (-(b * y)) := by
        rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
        refine tsum_congr fun n ↦ ?_
        rw [← neg_mul b y, mul_pow]
        ring
      rw [hexp, ← Real.exp_add]
      congr 1; ring
    rw [heq]
    simpa [pow_zero, one_mul, pow_one] using
      TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 (add_pos hx hb)
  exact h1.trans h2

/-- Erratum counterexample for `\eqref{Laplace limit}` (`paper2.tex:103`):
with `f(y) = exp(-y)` (from the paper's own exponential-polynomial validity class),
`∫_0^∞ exp(-y) dy = 1`, whereas the unnegated operator `f(+∂_x)(1/x)` evaluates to `(x - 1)⁻¹`
for `1 < x` (and has analytic continuation limit `-1 ≠ 1` as `x → 0`). -/
theorem not_integral_Ioi_eq_tendsto_pseudoDiffOpPos :
    (∫ y in Ioi (0 : ℝ), Real.exp (-y)) = 1 ∧
      (∀ x : ℝ, 1 < x →
        pseudoDiffOpPos (fun n : ℕ ↦ (-1 : ℝ) ^ n / (n ! : ℝ)) (fun u : ℝ ↦ u⁻¹) x =
          (x - 1)⁻¹) ∧
      Tendsto (fun x : ℝ ↦ (x - 1)⁻¹) (𝓝 0) (𝓝 (-1 : ℝ)) ∧ (-1 : ℝ) ≠ 1 := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · simpa [pow_zero, one_mul, pow_one] using TauCeti.integral_pow_mul_exp_neg_mul_Ioi 0 one_pos
  · intro x hx
    have hx0 : x ≠ 0 := by linarith
    rw [pseudoDiffOpPos_apply]
    have hgeom : HasSum (fun n : ℕ ↦ (1 / x) * (1 / x) ^ n) ((1 / x) * (1 - 1 / x)⁻¹) :=
      (hasSum_geometric_of_lt_one (by positivity) ((div_lt_one (by linarith)).mpr hx)).mul_left
        (1 / x)
    have hval : (1 / x) * (1 - 1 / x)⁻¹ = (x - 1)⁻¹ := by
      have hx1 : x - 1 ≠ 0 := by linarith
      field_simp [hx0, hx1]
    rw [hval] at hgeom
    refine (hgeom.congr_fun fun n ↦ ?_).tsum_eq
    rw [iteratedDeriv_inv_eq n hx0, smul_eq_mul]
    have h1sq : (-1 : ℝ) ^ n * (-1 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
    have hn : (n ! : ℝ) ≠ 0 := by positivity
    calc (-1 : ℝ) ^ n / (n ! : ℝ) * ((-1 : ℝ) ^ n * (n ! : ℝ) / x ^ (n + 1))
        = ((-1 : ℝ) ^ n * (-1 : ℝ) ^ n) * ((n ! : ℝ) / (n ! : ℝ)) / x ^ (n + 1) := by ring
      _ = 1 * 1 / x ^ (n + 1) := by rw [h1sq, div_self hn]
      _ = 1 / x * (1 / x) ^ n := by rw [pow_succ', one_div, inv_pow]; ring
  · have hc : ContinuousAt (fun x : ℝ ↦ (x - 1)⁻¹) 0 :=
      (continuousAt_id.sub continuousAt_const).inv₀ (by norm_num)
    simpa using hc.tendsto

/-- Taylor coefficients at `0` of the exponential-polynomial monomial `y ↦ y ^ k * exp (-(b * y))`
(`paper2.tex:118`). -/
noncomputable def expPolyCoeff (k : ℕ) (b : ℝ) (n : ℕ) : ℝ :=
  if n < k then 0 else (-b) ^ (n - k) / ((n - k)! : ℝ)

theorem expPolyCoeff_def (k : ℕ) (b : ℝ) :
    expPolyCoeff k b = fun n : ℕ ↦ if n < k then 0 else (-b) ^ (n - k) / ((n - k)! : ℝ) := by
  rfl

@[simp]
theorem expPolyCoeff_apply (k : ℕ) (b : ℝ) (n : ℕ) :
    expPolyCoeff k b n = if n < k then 0 else (-b) ^ (n - k) / ((n - k)! : ℝ) := by
  rfl

/-- The Maclaurin series of `expPolyCoeff k b` converges everywhere to `y ^ k * exp (-(b * y))`. -/
theorem hasSum_expPolyCoeff (k : ℕ) (b y : ℝ) :
    HasSum (fun n : ℕ ↦ expPolyCoeff k b n * y ^ n) (y ^ k * Real.exp (-(b * y))) := by
  rw [← hasSum_nat_add_iff' k]
  have hzero : ∑ i ∈ Finset.range k, expPolyCoeff k b i * y ^ i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      simp [expPolyCoeff_apply, Finset.mem_range.mp hi]
  rw [hzero, sub_zero]
  have hexp : HasSum (fun m : ℕ ↦ (-b * y) ^ m / (m ! : ℝ)) (Real.exp (-(b * y))) := by
    rw [Real.exp_eq_exp_ℝ]
    refine (NormedSpace.expSeries_div_hasSum_exp (-(b * y))).congr_fun fun m ↦ ?_
    rw [← neg_mul b y]
  refine (hexp.mul_left (y ^ k)).congr_fun fun m ↦ ?_
  have hnot : ¬ (m + k < k) := by omega
  simp only [expPolyCoeff_apply, ite_eq_right hnot, Nat.add_sub_cancel]
  rw [pow_add y m k, mul_pow (-b) y m]
  ring

private lemma descFactorial_le_pow (m k : ℕ) :
    ((m + k)! : ℝ) / (m ! : ℝ) ≤ ((m + k : ℝ) ^ k) := by
  have hm : (m ! : ℝ) ≠ 0 := by positivity
  rw [div_le_iff₀ (by positivity)]
  have hnat : (m + k)! ≤ m ! * (m + k) ^ k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, Nat.factorial_succ, pow_succ]
      calc (m + k + 1) * (m + k)!
          ≤ (m + k + 1) * (m ! * (m + k) ^ k) := Nat.mul_le_mul_left _ ih
        _ = m ! * ((m + k) ^ k * (m + k + 1)) := by ring
        _ ≤ m ! * ((m + k + 1) ^ k * (m + k + 1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) k))
  rw [mul_comm] at hnat
  exact_mod_cast hnat

/-- Repaired `\eqref{Laplace limit}` (`paper2.tex:103, 118`) for exponential-polynomial
monomials `y ^ k * exp (-(b * y))` (`b > 0`): for `x > b`, `f(-∂_x)(1/x)` equals
`k! / (x+b)^(k+1)`, whose analytic continuation to `x > -b` tends as `x → 0` to
`∫_0^∞ y^k exp (-b y) dy = k! / b^(k+1)`. -/
theorem pseudoDiffOp_pow_mul_exp_neg_inv {k : ℕ} {b : ℝ} (hb : 0 < b) :
    (∀ x : ℝ, b < x →
      pseudoDiffOp (expPolyCoeff k b) (fun u : ℝ ↦ u⁻¹) x = (k ! : ℝ) / (x + b) ^ (k + 1)) ∧
    Tendsto (fun x : ℝ ↦ (k ! : ℝ) / (x + b) ^ (k + 1)) (𝓝 0)
      (𝓝 (∫ y in Ioi (0 : ℝ), y ^ k * Real.exp (-(b * y)))) := by
  refine ⟨?_, ?_⟩
  · intro x hbx
    have hx : 0 < x := lt_trans hb hbx
    have hr : ‖b / x‖ < 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hb.le hx.le), div_lt_one hx]
      exact hbx
    have hpoly_sum : Summable fun m : ℕ ↦ (m : ℝ) ^ k * (b / x) ^ m := by
      simpa using summable_pow_mul_geometric_of_norm_lt_one k hr
    have hconst_sum : Summable fun m : ℕ ↦ (b / x) ^ m :=
      summable_geometric_of_lt_one (div_nonneg hb.le hx.le) ((div_lt_one hx).mpr hbx)
    have hpow_sum : Summable fun m : ℕ ↦ ((m + k : ℝ) ^ k) * (b / x) ^ m := by
      have hdom : Summable fun m : ℕ ↦ (2 : ℝ) ^ k * ((m : ℝ) ^ k * (b / x) ^ m +
          (k : ℝ) ^ k * (b / x) ^ m) :=
        ((hpoly_sum.add (hconst_sum.mul_left ((k : ℝ) ^ k))).mul_left ((2 : ℝ) ^ k))
      refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) hdom
      have hle : (m + k : ℝ) ^ k ≤ (2 : ℝ) ^ k * ((m : ℝ) ^ k + (k : ℝ) ^ k) := by
        have h1 : (m + k : ℝ) ≤ 2 * max (m : ℝ) (k : ℝ) := by
          linarith [le_max_left (m : ℝ) (k : ℝ), le_max_right (m : ℝ) (k : ℝ)]
        calc (m + k : ℝ) ^ k
            ≤ (2 * max (m : ℝ) (k : ℝ)) ^ k := pow_le_pow_left₀ (by positivity) h1 k
          _ = (2 : ℝ) ^ k * (max (m : ℝ) (k : ℝ)) ^ k := by rw [mul_pow]
          _ ≤ (2 : ℝ) ^ k * ((m : ℝ) ^ k + (k : ℝ) ^ k) := by
              gcongr
              rcases le_total (m : ℝ) (k : ℝ) with hmk | hkm
              · rw [max_eq_right hmk]; linarith [pow_nonneg (Nat.cast_nonneg m : (0 : ℝ) ≤ m) k]
              · rw [max_eq_left hkm]; linarith [pow_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) k]
      calc (m + k : ℝ) ^ k * (b / x) ^ m
          ≤ (2 : ℝ) ^ k * ((m : ℝ) ^ k + (k : ℝ) ^ k) * (b / x) ^ m :=
            mul_le_mul_of_nonneg_right hle (by positivity)
        _ = (2 : ℝ) ^ k * ((m : ℝ) ^ k * (b / x) ^ m + (k : ℝ) ^ k * (b / x) ^ m) := by ring
    have habs : Summable fun n : ℕ ↦ |expPolyCoeff k b n| * (n ! : ℝ) / x ^ (n + 1) := by
      rw [← summable_nat_add_iff k]
      refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_)
        (hpow_sum.mul_left (1 / x ^ (k + 1)))
      have hnot : ¬ (m + k < k) := by omega
      simp only [expPolyCoeff_apply, ite_eq_right hnot, Nat.add_sub_cancel]
      rw [abs_div, abs_pow, abs_neg, abs_of_pos hb, abs_of_pos (by positivity : (0 : ℝ) < m !)]
      have hpowx : x ^ (m + k + 1) = x ^ (k + 1) * x ^ m := by
        rw [← pow_add]; congr 1; ring
      have hdiv : b ^ m / (m ! : ℝ) * ((m + k)! : ℝ) / x ^ (m + k + 1) =
          (1 / x ^ (k + 1)) * (((m + k)! : ℝ) / (m ! : ℝ)) * (b / x) ^ m := by
        rw [div_pow, hpowx]; ring
      rw [hdiv]
      calc (1 / x ^ (k + 1)) * (((m + k)! : ℝ) / (m ! : ℝ)) * (b / x) ^ m
          ≤ (1 / x ^ (k + 1)) * ((m + k : ℝ) ^ k) * (b / x) ^ m := by
            gcongr; exact descFactorial_le_pow m k
        _ = (1 / x ^ (k + 1)) * ((m + k : ℝ) ^ k * (b / x) ^ m) := by ring
    have h1 := (pseudoDiffOp_laplace_Ioi hx habs).symm
    have hcongr : ∫ y in Ioi (0 : ℝ), (∑' n : ℕ, expPolyCoeff k b n * y ^ n) * Real.exp (-(x * y)) =
        ∫ y in Ioi (0 : ℝ), y ^ k * Real.exp (-((x + b) * y)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ ↦ ?_
      rw [(hasSum_expPolyCoeff k b y).tsum_eq, mul_assoc, ← Real.exp_add]
      congr 2; ring
    rw [hcongr, TauCeti.integral_pow_mul_exp_neg_mul_Ioi k (add_pos hx hb)] at h1
    exact h1
  · rw [TauCeti.integral_pow_mul_exp_neg_mul_Ioi k hb]
    have hc : ContinuousAt (fun x : ℝ ↦ (k ! : ℝ) / (x + b) ^ (k + 1)) 0 :=
      continuousAt_const.div ((continuousAt_id.add continuousAt_const).pow (k + 1))
        (by simpa using pow_ne_zero (k + 1) hb.ne')
    simpa using hc.tendsto

/-- Proposition 1 (`\label{prop1}`, `paper2.tex:126-134`):
double extraction of pseudo-differential operators `f(-∂_x) g(-∂_x)` from `∫_I e^{-xy} f(y) g(y) dy`
under local dominated Laplace integrability. -/
theorem prop1_laplace_factorization {I : Set ℝ} (hI : MeasurableSet I) {c d : ℕ → ℝ} {x : ℝ}
    {ε : ℝ} (hε : 0 < ε)
    (hderiv0 : ∀ u ∈ Metric.ball x ε, ∀ m : ℕ,
      iteratedDeriv m (fun w : ℝ ↦ ∫ y in I, Real.exp (-(w * y))) u =
        ∫ y in I, (-y) ^ m * Real.exp (-(u * y)))
    (hint_d : ∀ u ∈ Metric.ball x ε, ∀ m : ℕ,
      IntegrableOn (fun y : ℝ ↦ d m * y ^ m * Real.exp (-(u * y))) I)
    (hsumnorm_d : ∀ u ∈ Metric.ball x ε,
      Summable fun m : ℕ ↦ ∫ y in I, ‖d m * y ^ m * Real.exp (-(u * y))‖)
    (hint_cg : ∀ n : ℕ, IntegrableOn
      (fun y : ℝ ↦ c n * y ^ n * Real.exp (-(x * y)) * (∑' m : ℕ, d m * y ^ m)) I)
    (hsumnorm_cg : Summable fun n : ℕ ↦
      ∫ y in I, ‖c n * y ^ n * Real.exp (-(x * y)) * (∑' m : ℕ, d m * y ^ m)‖)
    (hderiv_g : ∀ n : ℕ,
      iteratedDeriv n (fun u : ℝ ↦ ∫ y in I, Real.exp (-(u * y)) * (∑' m : ℕ, d m * y ^ m)) x =
        ∫ y in I, (-y) ^ n * Real.exp (-(x * y)) * (∑' m : ℕ, d m * y ^ m))
    (hint_df : ∀ m : ℕ, IntegrableOn
      (fun y : ℝ ↦ d m * y ^ m * Real.exp (-(x * y)) * (∑' n : ℕ, c n * y ^ n)) I)
    (hsumnorm_df : Summable fun m : ℕ ↦
      ∫ y in I, ‖d m * y ^ m * Real.exp (-(x * y)) * (∑' n : ℕ, c n * y ^ n)‖)
    (hderiv_f : ∀ m : ℕ,
      iteratedDeriv m (fun u : ℝ ↦ ∫ y in I, Real.exp (-(u * y)) * (∑' n : ℕ, c n * y ^ n)) x =
        ∫ y in I, (-y) ^ m * Real.exp (-(x * y)) * (∑' n : ℕ, c n * y ^ n)) :
    (∫ y in I, Real.exp (-(x * y)) * (∑' n : ℕ, c n * y ^ n) * (∑' m : ℕ, d m * y ^ m) =
      pseudoDiffOp c (fun u ↦ ∫ y in I, Real.exp (-(u * y)) * (∑' m : ℕ, d m * y ^ m)) x) ∧
    (pseudoDiffOp c (fun u ↦ ∫ y in I, Real.exp (-(u * y)) * (∑' m : ℕ, d m * y ^ m)) x =
      pseudoDiffOp d (fun u ↦ ∫ y in I, Real.exp (-(u * y)) * (∑' n : ℕ, c n * y ^ n)) x) ∧
    (pseudoDiffOp c (fun u ↦ ∫ y in I, Real.exp (-(u * y)) * (∑' m : ℕ, d m * y ^ m)) x =
      pseudoDiffOp c (fun u ↦ pseudoDiffOp d (fun w ↦ ∫ y in I, Real.exp (-(w * y))) u) x) := by
  have hfg : ∫ y in I, Real.exp (-(x * y)) * (∑' n : ℕ, c n * y ^ n) *
      (∑' m : ℕ, d m * y ^ m) =
      ∫ y in I, (∑' n : ℕ, c n * y ^ n) * Real.exp (-(x * y)) * (∑' m : ℕ, d m * y ^ m) := by
    refine setIntegral_congr_fun hI fun y _ ↦ by ring
  have h1 : ∫ y in I, Real.exp (-(x * y)) * (∑' n : ℕ, c n * y ^ n) *
      (∑' m : ℕ, d m * y ^ m) =
      pseudoDiffOp c (fun u ↦ ∫ y in I, Real.exp (-(u * y)) * (∑' m : ℕ, d m * y ^ m)) x := by
    rw [hfg]
    exact pseudoDiffOp_laplace_set hI hint_cg hsumnorm_cg hderiv_g
  have hgf : ∫ y in I, Real.exp (-(x * y)) * (∑' n : ℕ, c n * y ^ n) *
      (∑' m : ℕ, d m * y ^ m) =
      ∫ y in I, (∑' m : ℕ, d m * y ^ m) * Real.exp (-(x * y)) * (∑' n : ℕ, c n * y ^ n) := by
    refine setIntegral_congr_fun hI fun y _ ↦ by ring
  have h2 : ∫ y in I, Real.exp (-(x * y)) * (∑' n : ℕ, c n * y ^ n) *
      (∑' m : ℕ, d m * y ^ m) =
      pseudoDiffOp d (fun u ↦ ∫ y in I, Real.exp (-(u * y)) * (∑' n : ℕ, c n * y ^ n)) x := by
    rw [hgf]
    exact pseudoDiffOp_laplace_set hI hint_df hsumnorm_df hderiv_f
  have hev : (fun u : ℝ ↦ ∫ y in I, Real.exp (-(u * y)) * (∑' m : ℕ, d m * y ^ m)) =ᶠ[𝓝 x]
      fun u : ℝ ↦ pseudoDiffOp d (fun w : ℝ ↦ ∫ y in I, Real.exp (-(w * y))) u := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)] with u hu
    have hcongr_lhs : (fun y : ℝ ↦ Real.exp (-(u * y)) * (∑' m : ℕ, d m * y ^ m)) =
        fun y ↦ (∑' m : ℕ, d m * y ^ m) * Real.exp (-(u * y)) * 1 := by
      ext y; ring
    have hcongr_rhs : (fun w : ℝ ↦ ∫ y in I, Real.exp (-(w * y))) =
        fun w : ℝ ↦ ∫ y in I, Real.exp (-(w * y)) * 1 := by
      ext w; simp only [mul_one]
    rw [setIntegral_congr_fun hI (fun y _ ↦ congrFun hcongr_lhs y), hcongr_rhs]
    exact pseudoDiffOp_laplace_set hI
      (fun m ↦ by simpa only [mul_one] using hint_d u hu m)
      (by simpa only [mul_one] using hsumnorm_d u hu)
      (fun m ↦ by simpa only [mul_one] using hderiv0 u hu m)
  exact ⟨h1, h1.symm.trans h2, pseudoDiffOp_congr_eventuallyEq hev⟩

end LaplaceLimitsAndProp1

/-! ### Schwartz/tempered Fourier–Dirac delta pairing -/

section FourierDiracPairing

open Complex LineDeriv

private lemma schwartz_iterate_lineDerivOp (n : ℕ) (ψ : 𝓢(ℝ, ℂ)) (t : ℝ) :
    ((LineDeriv.lineDerivOp (1 : ℝ))^[n] ψ) t = iteratedDeriv n (ψ : ℝ → ℂ) t := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', SchwartzMap.lineDerivOp_apply_eq_fderiv,
      fderiv_apply_one_eq_deriv, iteratedDeriv_succ]
    have hfun : (⇑((LineDeriv.lineDerivOp (1 : ℝ))^[n] ψ) : ℝ → ℂ) =
        iteratedDeriv n (ψ : ℝ → ℂ) := funext ih
    rw [hfun]

private lemma schwartz_iterate_lineDerivOp_neg (n : ℕ) (ψ : 𝓢(ℝ, ℂ)) :
    (LineDeriv.lineDerivOp (1 : ℝ))^[n] (-ψ) = -((LineDeriv.lineDerivOp (1 : ℝ))^[n] ψ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, LineDeriv.lineDerivOp_neg]

private lemma tempered_iterate_smul_lineDerivOp_apply (c : ℂ) (k : ℕ) (T : 𝓢'(ℝ, ℂ))
    (ψ : 𝓢(ℝ, ℂ)) :
    (((fun S : 𝓢'(ℝ, ℂ) ↦ c • LineDeriv.lineDerivOp (1 : ℝ) S)^[k] T) ψ) =
      c ^ k * (-1 : ℂ) ^ k * T ((LineDeriv.lineDerivOp (1 : ℝ))^[k] ψ) := by
  induction k generalizing ψ with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', smul_apply, smul_eq_mul,
      TemperedDistribution.lineDerivOp_apply_apply, ih (-LineDeriv.lineDerivOp (1 : ℝ) ψ),
      schwartz_iterate_lineDerivOp_neg, map_neg, pow_succ', pow_succ',
      Function.iterate_succ_apply]
    ring

private lemma integrable_sum_range {N : ℕ} {f : ℕ → ℝ → ℂ}
    (hf : ∀ k < N, Integrable (f k)) :
    Integrable (fun y : ℝ ↦ ∑ k ∈ Finset.range N, f k y) := by
  induction N with
  | zero => simp
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    exact (ih fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)).add (hf N (Nat.lt_succ_self N))

private lemma integral_sum_range_eq {N : ℕ} {f : ℕ → ℝ → ℂ}
    (hf : ∀ k < N, Integrable (f k)) :
    ∫ y : ℝ, ∑ k ∈ Finset.range N, f k y = ∑ k ∈ Finset.range N, ∫ y : ℝ, f k y := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hfN : ∀ k < N, Integrable (f k) := fun k hk ↦ hf k (Nat.lt_succ_of_lt hk)
    simp only [Finset.sum_range_succ]
    rw [integral_add (integrable_sum_range hfN) (hf N (Nat.lt_succ_self N)), ih hfN]

/-- Schwartz Fourier / Dirac-delta monomial pairing (`paper2.tex:87-90, 243, 256-263`):
for every `ψ : 𝓢(ℝ, ℂ)` and `k : ℕ`,
`∫ y, y^k * ∫ x, exp (-(I * x * y)) * ψ x = 2 * π * ((I • ∂_1)^[k] δ₀) ψ`,
and with `+I * x * y`:
`∫ y, y^k * ∫ x, exp (I * x * y) * ψ x = 2 * π * ((-I • ∂_1)^[k] δ₀) ψ`. -/
theorem schwartz_fourier_dirac_pairing_pow (k : ℕ) (ψ : 𝓢(ℝ, ℂ)) :
    (∫ y : ℝ, (y : ℂ) ^ k * ∫ x : ℝ, Complex.exp (-(Complex.I * x * y)) * ψ x =
      (2 * Real.pi : ℂ) *
        ((fun S : 𝓢'(ℝ, ℂ) ↦ (Complex.I : ℂ) • LineDeriv.lineDerivOp (1 : ℝ) S)^[k]
          (TemperedDistribution.delta (0 : ℝ)) ψ)) ∧
    (∫ y : ℝ, (y : ℂ) ^ k * ∫ x : ℝ, Complex.exp (Complex.I * x * y) * ψ x =
      (2 * Real.pi : ℂ) *
        ((fun S : 𝓢'(ℝ, ℂ) ↦ (-Complex.I : ℂ) • LineDeriv.lineDerivOp (1 : ℝ) S)^[k]
          (TemperedDistribution.delta (0 : ℝ)) ψ)) := by
  have hpi2 : 0 < 2 * Real.pi := by positivity
  have hinner_neg (y : ℝ) : (∫ x : ℝ, Complex.exp (-(Complex.I * x * y)) * ψ x) =
      𝓕 (ψ : ℝ → ℂ) (y / (2 * Real.pi)) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul]
    congr 2
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi2.ne'
    push_cast
    field_simp [hpi]
  have hinner_pos (y : ℝ) : (∫ x : ℝ, Complex.exp (Complex.I * x * y) * ψ x) =
      𝓕 (ψ : ℝ → ℂ) ((-y) / (2 * Real.pi)) := by
    rw [← hinner_neg (-y)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [Complex.ofReal_neg, mul_neg, neg_neg]
  have hiter_deriv : iteratedDeriv k (ψ : ℝ → ℂ) 0 =
      ∫ ξ : ℝ, (2 * Real.pi * Complex.I * ξ) ^ k * 𝓕 (ψ : ℝ → ℂ) ξ := by
    have hf : ContDiff ℝ (⊤ : ℕ∞) (ψ : ℝ → ℂ) := ψ.smooth (⊤ : ℕ∞)
    have h'f : ∀ n : ℕ, (n : ℕ∞) ≤ ⊤ → Integrable (iteratedDeriv n (ψ : ℝ → ℂ)) := fun n _ ↦ by
      have heq : (⇑((LineDeriv.lineDerivOp (1 : ℝ))^[n] ψ) : ℝ → ℂ) =
          iteratedDeriv n (ψ : ℝ → ℂ) := funext (schwartz_iterate_lineDerivOp n ψ)
      rw [← heq]
      exact ((LineDeriv.lineDerivOp (1 : ℝ))^[n] ψ).integrable
    have hFour := Real.fourier_iteratedDeriv hf h'f (le_top : (k : ℕ∞) ≤ ⊤)
    have hF_int : Integrable (𝓕 (iteratedDeriv k (ψ : ℝ → ℂ))) := by
      rw [hFour]
      have hsch : Integrable (fun ξ : ℝ ↦ (ξ : ℂ) ^ k * (𝓕 ψ) ξ) := by
        refine ((𝓕 ψ).integrable_pow_mul volume k).mono' (by fun_prop) (.of_forall fun ξ ↦ ?_)
        simp [norm_pow]
      have hce : (fun ξ : ℝ ↦ (2 * Real.pi * Complex.I * ξ) ^ k • 𝓕 (ψ : ℝ → ℂ) ξ) =
          fun ξ : ℝ ↦ (2 * Real.pi * Complex.I) ^ k * ((ξ : ℂ) ^ k * (𝓕 ψ) ξ) := by
        ext ξ
        rw [smul_eq_mul, SchwartzMap.fourier_coe]
        ring
      rw [hce]
      exact hsch.const_mul _
    have hinv := ((LineDeriv.lineDerivOp (1 : ℝ))^[k] ψ).continuous.congr
      (fun t ↦ schwartz_iterate_lineDerivOp k ψ t) |>.fourierInv_fourier_eq (h'f k le_top) hF_int
    have h0 := congrArg (fun g : ℝ → ℂ ↦ g 0) hinv
    have hinv0 : 𝓕⁻ (𝓕 (iteratedDeriv k (ψ : ℝ → ℂ))) 0 =
        ∫ ξ : ℝ, (2 * Real.pi * Complex.I * ξ) ^ k * 𝓕 (ψ : ℝ → ℂ) ξ := by
      rw [Real.fourierInv_eq', hFour]
      refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
      simp [RCLike.inner_apply]
    rw [← h0, hinv0]
  have hcov : ∫ y : ℝ, (y : ℂ) ^ k * 𝓕 (ψ : ℝ → ℂ) (y / (2 * Real.pi)) =
      (2 * Real.pi : ℂ) * (-Complex.I) ^ k * iteratedDeriv k (ψ : ℝ → ℂ) 0 := by
    have hsub := MeasureTheory.Measure.integral_comp_mul_left
      (fun ξ : ℝ ↦ (2 * Real.pi * ξ : ℂ) ^ k * 𝓕 (ψ : ℝ → ℂ) ξ) (2 * Real.pi)⁻¹
    have heq_sub : ∫ y : ℝ, (y : ℂ) ^ k * 𝓕 (ψ : ℝ → ℂ) (y / (2 * Real.pi)) =
        ∫ x : ℝ, (2 * Real.pi * ↑((2 * Real.pi)⁻¹ * x) : ℂ) ^ k *
          𝓕 (ψ : ℝ → ℂ) ((2 * Real.pi)⁻¹ * x) := by
      refine integral_congr_ae (.of_forall fun y ↦ ?_)
      dsimp only
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi2.ne'
      push_cast
      rw [← mul_assoc (2 * (Real.pi : ℂ)), mul_inv_cancel₀ hpi, one_mul, div_eq_inv_mul]
    rw [heq_sub, hsub, inv_inv, abs_of_pos hpi2, Complex.real_smul]
    rw [hiter_deriv, ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun ξ ↦ ?_)
    dsimp only
    push_cast
    have h1 : (-Complex.I : ℂ) ^ k * Complex.I ^ k = 1 := by
      rw [← mul_pow]; simp
    calc (2 * (Real.pi : ℂ)) * ((2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ k * 𝓕 (ψ : ℝ → ℂ) ξ)
        = (2 * (Real.pi : ℂ)) * ((-Complex.I : ℂ) ^ k * Complex.I ^ k) *
            (2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ k * 𝓕 (ψ : ℝ → ℂ) ξ := by rw [h1, mul_one]; ring
      _ = (2 * (Real.pi : ℂ)) * (-Complex.I : ℂ) ^ k *
            ((2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ k * 𝓕 (ψ : ℝ → ℂ) ξ) := by
          rw [show (2 * (Real.pi : ℂ) * Complex.I * (ξ : ℂ)) ^ k =
              Complex.I ^ k * (2 * (Real.pi : ℂ) * (ξ : ℂ)) ^ k by rw [← mul_pow]; ring]
          ring
  refine ⟨?_, ?_⟩
  · have hrhs : (((fun S : 𝓢'(ℝ, ℂ) ↦ (Complex.I : ℂ) • LineDeriv.lineDerivOp (1 : ℝ) S)^[k]
          (TemperedDistribution.delta (0 : ℝ))) ψ) =
        (-Complex.I) ^ k * iteratedDeriv k (ψ : ℝ → ℂ) 0 := by
      rw [tempered_iterate_smul_lineDerivOp_apply, TemperedDistribution.delta_apply,
        schwartz_iterate_lineDerivOp, ← mul_pow, mul_neg_one]
    rw [hrhs, ← mul_assoc, ← hcov]
    exact integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hinner_neg y])
  · have hrhs : (((fun S : 𝓢'(ℝ, ℂ) ↦ (-Complex.I : ℂ) • LineDeriv.lineDerivOp (1 : ℝ) S)^[k]
          (TemperedDistribution.delta (0 : ℝ))) ψ) =
        Complex.I ^ k * iteratedDeriv k (ψ : ℝ → ℂ) 0 := by
      rw [tempered_iterate_smul_lineDerivOp_apply, TemperedDistribution.delta_apply,
        schwartz_iterate_lineDerivOp, ← mul_pow, mul_neg_one, neg_neg]
    rw [hrhs]
    have hflip : ∫ y : ℝ, (y : ℂ) ^ k * 𝓕 (ψ : ℝ → ℂ) ((-y) / (2 * Real.pi)) =
        (-1 : ℂ) ^ k * ∫ y : ℝ, (y : ℂ) ^ k * 𝓕 (ψ : ℝ → ℂ) (y / (2 * Real.pi)) := by
      have hneg := integral_neg_eq_self (μ := volume)
        (fun y : ℝ ↦ (y : ℂ) ^ k * 𝓕 (ψ : ℝ → ℂ) ((-y) / (2 * Real.pi)))
      rw [← integral_const_mul]
      calc ∫ y : ℝ, (y : ℂ) ^ k * 𝓕 (ψ : ℝ → ℂ) ((-y) / (2 * Real.pi))
          = ∫ y : ℝ, ((-y : ℝ) : ℂ) ^ k * 𝓕 (ψ : ℝ → ℂ) ((-(-y)) / (2 * Real.pi)) := by
            simpa using hneg.symm
        _ = ∫ y : ℝ, (-1 : ℂ) ^ k *
              ((y : ℂ) ^ k * 𝓕 (ψ : ℝ → ℂ) (y / (2 * Real.pi))) := by
            refine integral_congr_ae (.of_forall fun y ↦ ?_)
            dsimp only
            rw [Complex.ofReal_neg, neg_neg, show (-(y : ℂ)) ^ k = (-1 : ℂ) ^ k * (y : ℂ) ^ k by
              rw [← mul_pow]; ring]
            ring
    calc ∫ y : ℝ, (y : ℂ) ^ k * ∫ x : ℝ, Complex.exp (Complex.I * x * y) * ψ x
        = ∫ y : ℝ, (y : ℂ) ^ k * 𝓕 (ψ : ℝ → ℂ) ((-y) / (2 * Real.pi)) :=
          integral_congr_ae (.of_forall fun y ↦ by dsimp only; rw [hinner_pos y])
      _ = (-1 : ℂ) ^ k * ∫ y : ℝ, (y : ℂ) ^ k * 𝓕 (ψ : ℝ → ℂ) (y / (2 * Real.pi)) := hflip
      _ = (-1 : ℂ) ^ k * ((2 * Real.pi : ℂ) * (-Complex.I) ^ k * iteratedDeriv k (ψ : ℝ → ℂ) 0) :=
          by rw [hcov]
      _ = (2 * Real.pi : ℂ) * (((-1 : ℂ) * (-Complex.I)) ^ k * iteratedDeriv k (ψ : ℝ → ℂ) 0) := by
          rw [mul_pow]; ring
      _ = (2 * Real.pi : ℂ) * (Complex.I ^ k * iteratedDeriv k (ψ : ℝ → ℂ) 0) := by
          simp

/-- Polynomial Schwartz Fourier / Dirac-delta pairing (`paper2.tex:87-90, 243, 256-263`). -/
theorem schwartz_fourier_dirac_pairing (N : ℕ) (c : ℕ → ℂ) (ψ : 𝓢(ℝ, ℂ)) :
    (∫ y : ℝ, (∑ k ∈ Finset.range N, c k * (y : ℂ) ^ k) *
        ∫ x : ℝ, Complex.exp (-(Complex.I * x * y)) * ψ x =
      (2 * Real.pi : ℂ) * ∑ k ∈ Finset.range N, c k *
        ((fun S : 𝓢'(ℝ, ℂ) ↦ (Complex.I : ℂ) • LineDeriv.lineDerivOp (1 : ℝ) S)^[k]
          (TemperedDistribution.delta (0 : ℝ)) ψ)) ∧
    (∫ y : ℝ, (∑ k ∈ Finset.range N, c k * (y : ℂ) ^ k) *
        ∫ x : ℝ, Complex.exp (Complex.I * x * y) * ψ x =
      (2 * Real.pi : ℂ) * ∑ k ∈ Finset.range N, c k *
        ((fun S : 𝓢'(ℝ, ℂ) ↦ (-Complex.I : ℂ) • LineDeriv.lineDerivOp (1 : ℝ) S)^[k]
          (TemperedDistribution.delta (0 : ℝ)) ψ)) := by
  have hint (k : ℕ) : Integrable (fun y : ℝ ↦ (y : ℂ) ^ k * 𝓕 (ψ : ℝ → ℂ) (y / (2 * Real.pi))) := by
    have hcomp := (MeasureTheory.integrable_comp_mul_left_iff
      (g := fun ξ : ℝ ↦ (2 * Real.pi * ξ : ℂ) ^ k * 𝓕 (ψ : ℝ → ℂ) ξ)
      (show (2 * Real.pi)⁻¹ ≠ 0 by positivity)).mpr ?_
    · refine hcomp.congr (.of_forall fun y ↦ ?_)
      dsimp only
      have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
      push_cast
      rw [← mul_assoc (2 * (Real.pi : ℂ)), mul_inv_cancel₀ hpi, one_mul, div_eq_inv_mul]
    · have hsch : Integrable (fun ξ : ℝ ↦ (ξ : ℂ) ^ k * (𝓕 ψ) ξ) := by
        refine ((𝓕 ψ).integrable_pow_mul volume k).mono' (by fun_prop) (.of_forall fun ξ ↦ ?_)
        simp [norm_pow]
      have heq : (fun ξ : ℝ ↦ (2 * Real.pi * ξ : ℂ) ^ k * 𝓕 (ψ : ℝ → ℂ) ξ) =
          fun ξ : ℝ ↦ (2 * Real.pi : ℂ) ^ k * ((ξ : ℂ) ^ k * (𝓕 ψ) ξ) := by
        ext ξ; rw [SchwartzMap.fourier_coe]; ring
      rw [heq]
      exact hsch.const_mul _
  have hpi2 : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hinner_neg (y : ℝ) : (∫ x : ℝ, Complex.exp (-(Complex.I * x * y)) * ψ x) =
      𝓕 (ψ : ℝ → ℂ) (y / (2 * Real.pi)) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul]
    congr 2
    have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast hpi2
    push_cast; field_simp [hpi]
  have hinner_pos (y : ℝ) : (∫ x : ℝ, Complex.exp (Complex.I * x * y) * ψ x) =
      𝓕 (ψ : ℝ → ℂ) ((-y) / (2 * Real.pi)) := by
    rw [← hinner_neg (-y)]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    simp only [Complex.ofReal_neg, mul_neg, neg_neg]
  have hint_neg (k : ℕ) : Integrable (fun y : ℝ ↦ (y : ℂ) ^ k *
      ∫ x : ℝ, Complex.exp (-(Complex.I * x * y)) * ψ x) :=
    (hint k).congr (.of_forall fun y ↦ by dsimp only; rw [hinner_neg y])
  have hint_pos (k : ℕ) : Integrable (fun y : ℝ ↦ (y : ℂ) ^ k *
      ∫ x : ℝ, Complex.exp (Complex.I * x * y) * ψ x) := by
    have hneg := ((hint k).comp_neg).const_mul ((-1 : ℂ) ^ k)
    refine hneg.congr (.of_forall fun y ↦ ?_)
    have hpow : (-1 : ℂ) ^ k * ((-y : ℝ) : ℂ) ^ k = (y : ℂ) ^ k := by
      rw [Complex.ofReal_neg, ← mul_pow]; simp
    dsimp only [Function.comp_apply]
    rw [← mul_assoc, hpow, hinner_pos y]
  refine ⟨?_, ?_⟩
  · have hcongr : (fun y : ℝ ↦ (∑ k ∈ Finset.range N, c k * (y : ℂ) ^ k) *
        ∫ x : ℝ, Complex.exp (-(Complex.I * x * y)) * ψ x) =
        fun y : ℝ ↦ ∑ k ∈ Finset.range N, c k * ((y : ℂ) ^ k *
          ∫ x : ℝ, Complex.exp (-(Complex.I * x * y)) * ψ x) := by
      ext y
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hcongr, integral_sum_range_eq (fun k _ ↦ (hint_neg k).const_mul (c k)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, (schwartz_fourier_dirac_pairing_pow k ψ).1]
    ring
  · have hcongr : (fun y : ℝ ↦ (∑ k ∈ Finset.range N, c k * (y : ℂ) ^ k) *
        ∫ x : ℝ, Complex.exp (Complex.I * x * y) * ψ x) =
        fun y : ℝ ↦ ∑ k ∈ Finset.range N, c k * ((y : ℂ) ^ k *
          ∫ x : ℝ, Complex.exp (Complex.I * x * y) * ψ x) := by
      ext y
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hcongr, integral_sum_range_eq (fun k _ ↦ (hint_pos k).const_mul (c k)), Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul, (schwartz_fourier_dirac_pairing_pow k ψ).2]
    ring

/-- Justification of the Fourier-limit exchange (`\eqref{Fourier limit}`, `paper2.tex:106-110`):
for any integrable `f : ℝ → ℂ`,
`lim_{x → 0} ∫_ℝ f(y) e^{-i x y} dy = ∫_ℝ f(y) dy`. -/
theorem tendsto_fourier_integral_nhds_zero {f : ℝ → ℂ} (hf : Integrable f) :
    Tendsto (fun x : ℝ ↦ ∫ y : ℝ, f y * Complex.exp (-(Complex.I * x * y))) (𝓝 0)
      (𝓝 (∫ y : ℝ, f y)) := by
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun y ↦ ‖f y‖)
    ?_ ?_ hf.norm ?_
  · filter_upwards with x
    exact hf.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (by fun_prop))
  · filter_upwards with x
    filter_upwards with y
    rw [norm_mul, show -(Complex.I * x * y) = ((-(x * y) : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, mul_one]
  · filter_upwards with y
    simpa using (tendsto_const_nhds (x := f y)).mul
      ((Continuous.cexp (show Continuous fun x : ℝ ↦ -(Complex.I * x * y) by fun_prop)).tendsto 0)

/-- Counterexamples for `paper2.tex:87, 89`:
1. `L89` writes `δ(x) = ∫ e^{-ixy} dy` without `(2π)⁻¹`, so pairing against `ψ₀(x) = e^{-x^2}`
   gives `∫_ℝ (∫_ℝ e^{-ixy} ψ₀(x) dx) dy = 2π δ₀(ψ₀) ≠ δ₀(ψ₀)`.
2. `L87` writes `2π f(-i ∂_x) δ(x)` for the `e^{-ixy}` kernel (the sign for `e^{+ixy}`), so for
   `f(y) = y` and `ψ₁(x) = e^{-(x-1)^2}` we have
   `∫_ℝ y (∫_ℝ e^{-ixy} ψ₁(x) dx) dy ≠ 2π ((-i ∂_x) δ₀)(ψ₁)`. -/
theorem not_fourier_dirac_pairing_paper_eq :
    ∃ ψ₀ ψ₁ : 𝓢(ℝ, ℂ),
      (∫ y : ℝ, ∫ x : ℝ, Complex.exp (-(Complex.I * x * y)) * ψ₀ x) ≠
          TemperedDistribution.delta (0 : ℝ) ψ₀ ∧
      (∫ y : ℝ, (y : ℂ) * ∫ x : ℝ, Complex.exp (-(Complex.I * x * y)) * ψ₁ x) ≠
        (2 * Real.pi : ℂ) *
          ((-Complex.I : ℂ) • LineDeriv.lineDerivOp (1 : ℝ)
            (TemperedDistribution.delta (0 : ℝ))) ψ₁ := by
  let ψ₀ : 𝓢(ℝ, ℂ) := SchwartzMap.gaussian (V := ℝ) (b := (1 : ℂ)) (by norm_num)
  let ψ₁ : 𝓢(ℝ, ℂ) := ψ₀.compSubConstCLM ℂ (1 : ℝ)
  refine ⟨ψ₀, ψ₁, ?_, ?_⟩
  · have hpair := (schwartz_fourier_dirac_pairing_pow 0 ψ₀).1
    simp only [pow_zero, one_mul, Function.iterate_zero, id_eq,
      TemperedDistribution.delta_apply] at hpair
    have hψ₀ : ψ₀ 0 = 1 := by simp [ψ₀, SchwartzMap.gaussian_apply]
    rw [hpair, TemperedDistribution.delta_apply, hψ₀, mul_one]
    intro hpi
    have h2pi : (2 * Real.pi : ℝ) = 1 := by exact_mod_cast hpi
    linarith [Real.two_le_pi]
  · have hpair := (schwartz_fourier_dirac_pairing_pow 1 ψ₁).1
    simp only [pow_one, Function.iterate_one] at hpair
    rw [hpair, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      TemperedDistribution.lineDerivOp_apply_apply, map_neg,
      TemperedDistribution.delta_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv,
      fderiv_apply_one_eq_deriv]
    have hd : HasDerivAt (ψ₁ : ℝ → ℂ) (2 * Complex.exp (-1)) 0 := by
      have hsq : HasDerivAt (fun t : ℝ ↦ -(1 : ℂ) * ((t - 1 : ℝ) : ℂ) ^ 2) 2 0 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ ((t - 1 : ℝ) : ℂ)) 1 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).sub_const 1).ofReal_comp
        convert (hlin.pow 2).const_mul (-(1 : ℂ)) using 1
        simp
      have hexp := hsq.cexp
      convert hexp using 1
      · ext t
        simp only [ψ₁, ψ₀, SchwartzMap.compSubConstCLM_apply, SchwartzMap.gaussian_apply,
          Real.norm_eq_abs, neg_mul, one_mul]
        rw [← Complex.ofReal_pow, sq_abs]
        push_cast; ring
      · norm_num; ring
    rw [hd.deriv]
    intro heq
    have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
    have hcancel := mul_left_cancel₀ h2pi heq
    have hdiff : Complex.I * -(2 * Complex.exp (-1)) - -Complex.I * -(2 * Complex.exp (-1)) = 0 :=
      sub_eq_zero.mpr hcancel
    have hprod : (-4 : ℂ) * Complex.I * Complex.exp (-1) = 0 := by
      linear_combination hdiff
    have hne : (-4 : ℂ) * Complex.I * Complex.exp (-1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero) (Complex.exp_ne_zero _)
    exact hne hprod

end FourierDiracPairing

end Papers.arxiv_2505_22896
