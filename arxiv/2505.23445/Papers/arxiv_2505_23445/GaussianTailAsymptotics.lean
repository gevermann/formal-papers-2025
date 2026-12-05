module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrien Majka, El-Mahdi El-Mhamdi, "The
   Strong, Weak and Benign Goodhart's law. An independence-free and paradigm-agnostic
   formalisation", arXiv:2505.23445 (v2), https://arxiv.org/abs/2505.23445v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Nat.DoubleFactorial
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Gaussian Tail Asymptotics and Reciprocal Mills' Ratio Expansions

This module formalizes the univariate Gaussian tail asymptotic expansions (`results.tex:150`,
`appendix.tex:8-15`) and reciprocal Mills' ratio expansions used in Section 4.3 and
Appendix 6.1–6.3 of Majka and El-Mhamdi, *The Strong, Weak and Benign Goodhart's law. An
independence-free and paradigm-agnostic formalisation* (`arXiv:2505.23445v2`).

## Main declarations

* `Papers.arxiv_2505_23445.millsRatioPoly` and
  `Papers.arxiv_2505_23445.erfcScaledPoly`: finite $N$-term asymptotic polynomials for
  `ProbabilityTheory.millsRatio` and $\int_x^\infty e^{-u^2}\,\mathrm{d}u$.
* `Papers.arxiv_2505_23445.millsRatio_eq_millsRatioPoly_add_rem`,
  `Papers.arxiv_2505_23445.abs_millsRatio_sub_millsRatioPoly_le`,
  `Papers.arxiv_2505_23445.millsRatio_sub_millsRatioPoly_isBigO`, and
  `Papers.arxiv_2505_23445.integral_Ioi_exp_neg_sq_asymptotic`: exact $N$-fold integration by
  parts, alternating-envelope remainder bound, and $O(x^{-2N-1} e^{-x^2})$ asymptotic expansion.
* `Papers.arxiv_2505_23445.lemma_NN_1` and
  `Papers.arxiv_2505_23445.not_lemma_NN_1_paper`: sharp three-term expansion for
  $\int_m^\infty e^{-x^2}\,\mathrm{d}x$ (, Lemma 6.1) and refutation of the
  unscaled coefficients printed in `appendix.tex:9`.
* `Papers.arxiv_2505_23445.inv_millsRatio_asymptotic`,
  `Papers.arxiv_2505_23445.inv_mul_millsRatio_asymptotic_three`, and
  `Papers.arxiv_2505_23445.inv_millsRatio_asymptotic_three`: reciprocal Mills' ratio asymptotic
  expansions up to $o(z^{-5})$ and $o(z^{-4})$.

## Source correspondence

* `results.tex:150` and `appendix.tex:13`:
  `erfcScaledPoly`, `integral_Ioi_exp_neg_sq_asymptotic`.
* `appendix.tex:8-15` (, Lemma 6.1):
  `lemma_NN_1`, `not_lemma_NN_1_paper`.

## Formalization notes

* `appendix.tex:8-10` (, Lemma 6.1): the displayed bracket
  $1 - \frac{1}{m^2} + \frac{1}{2m^4}$ omits the $2^{-n}$ factors and double-factorial numerator
  $3!! = 3$ from the general formula on line 13 (at $N = 3$); the sharp expansion has bracket
  $1 - \frac{1}{2m^2} + \frac{3}{4m^4}$ (`lemma_NN_1`), and `not_lemma_NN_1_paper` refutes the
  printed coefficients.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Asymptotics Set
open scoped Topology

namespace Papers.arxiv_2505_23445

/-! ### General $N$-term Gaussian tail and Mills' ratio asymptotic expansion -/

/-- Finite $N$-term asymptotic polynomial approximation to Mills' ratio:
$\sum_{n=0}^{N-1} (-1)^n (2n-1)!! / z^{2n+1}$. -/
def millsRatioPoly (N : ℕ) (z : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N,
    (-1 : ℝ) ^ n * (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ) / z ^ (2 * n + 1)

/-- Unfolding formula for `millsRatioPoly`. -/
theorem millsRatioPoly_def (N : ℕ) (z : ℝ) :
    millsRatioPoly N z =
      ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ) / z ^ (2 * n + 1) := by
  rfl

@[simp]
theorem millsRatioPoly_zero (z : ℝ) : millsRatioPoly 0 z = 0 := by
  simp [millsRatioPoly_def]

theorem millsRatioPoly_succ (N : ℕ) (z : ℝ) :
    millsRatioPoly (N + 1) z =
      millsRatioPoly N z +
        (-1 : ℝ) ^ N * (Int.doubleFactorial (2 * (N : ℤ) - 1) : ℝ) / z ^ (2 * N + 1) := by
  simp [millsRatioPoly_def, Finset.sum_range_succ]

private lemma integrable_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Integrable (fun x : ℝ ↦ x ^ k * Real.exp (-b * x ^ 2)) := by
  simpa only [Real.rpow_natCast] using
    integrable_rpow_mul_exp_neg_mul_sq hb (s := (k : ℝ))
      (by linarith [Nat.cast_nonneg (α := ℝ) k])

private lemma tendsto_pow_mul_exp_neg_mul_sq_atTop {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Tendsto (fun x : ℝ ↦ x ^ k * Real.exp (-b * x ^ 2)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun u : ℝ ↦ u ^ k * Real.exp (-u)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k
  have h2 : Tendsto (fun x : ℝ ↦ (b * x) ^ k * Real.exp (-(b * x))) atTop (𝓝 0) :=
    h1.comp (Tendsto.const_mul_atTop hb tendsto_id)
  have h3 : Tendsto (fun x : ℝ ↦ b ^ (- (k : ℤ)) * ((b * x) ^ k * Real.exp (-(b * x))))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_const_nhds.mul h2
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hle : b * x ≤ b * x ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith : x ≤ x ^ 2) hb.le
  have hexp : Real.exp (-b * x ^ 2) ≤ Real.exp (-(b * x)) :=
    Real.exp_le_exp.mpr (by rw [neg_mul]; linarith [hle])
  have hcanc : (b ^ k)⁻¹ * ((b * x) ^ k * Real.exp (-(b * x))) =
      x ^ k * Real.exp (-(b * x)) := by
    rw [mul_pow]
    field_simp [hb.ne']
  rw [Real.norm_of_nonneg (by positivity), zpow_neg, zpow_natCast, hcanc]
  exact mul_le_mul_of_nonneg_left hexp (by positivity)

private lemma integrable_exp_neg_sq_div_two :
    Integrable (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) := by
  refine (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr ?_
  exact Eventually.of_forall fun u ↦ by dsimp only; congr 1; ring

private lemma integrableOn_inv_pow_mul_exp {z : ℝ} (hz : 0 < z) (k : ℕ) :
    IntegrableOn (fun u : ℝ ↦ 1 / u ^ k * Real.exp (-u ^ 2 / 2)) (Set.Ioi z) := by
  refine (integrable_exp_neg_sq_div_two.const_mul (1 / z ^ k)).integrableOn.mono' ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    fun_prop (disch := intro u hu; exact pow_ne_zero k (hz.trans hu).ne')
  · refine (ae_restrict_mem measurableSet_Ioi).mono fun u hu ↦ ?_
    have hu_pos : 0 < u := hz.trans hu
    rw [Real.norm_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact one_div_le_one_div_of_le (pow_pos hz k) (pow_le_pow_left₀ hz.le hu.le k)

private lemma millsRatio_ibp_step (N : ℕ) {z : ℝ} (hz : 0 < z) :
    (∫ u in Set.Ioi z, 1 / u ^ (2 * N) * Real.exp (-u ^ 2 / 2)) =
      1 / z ^ (2 * N + 1) * Real.exp (-z ^ 2 / 2) -
        (2 * (N : ℝ) + 1) * ∫ u in Set.Ioi z, 1 / u ^ (2 * N + 2) * Real.exp (-u ^ 2 / 2) := by
  let g : ℝ → ℝ := fun u ↦ -(u ^ (2 * N + 1))⁻¹ * Real.exp (-u ^ 2 / 2)
  let g' : ℝ → ℝ := fun u ↦
    1 / u ^ (2 * N) * Real.exp (-u ^ 2 / 2) +
      (2 * (N : ℝ) + 1) * (1 / u ^ (2 * N + 2) * Real.exp (-u ^ 2 / 2))
  have hderiv : ∀ u ∈ Set.Ici z, HasDerivAt g (g' u) u := by
    intro u hu
    have hu_pos : 0 < u := hz.trans_le hu
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (2 * N + 1))
        (((2 * N + 1 : ℕ) : ℝ) * u ^ (2 * N)) u := by
      simpa using hasDerivAt_pow (2 * N + 1) u
    have hinv : HasDerivAt (fun t : ℝ ↦ -(t ^ (2 * N + 1))⁻¹)
        (((2 * N + 1 : ℕ) : ℝ) * u ^ (2 * N) / (u ^ (2 * N + 1)) ^ 2) u := by
      simpa [neg_div] using (hpow.fun_inv (pow_ne_zero _ hu_pos.ne')).fun_neg
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2))
        (-u * Real.exp (-u ^ 2 / 2)) u := by
      have hq : HasDerivAt (fun t : ℝ ↦ -t ^ 2 / 2) (-u) u := by
        simpa [neg_div] using
          ((hasDerivAt_pow 2 u).fun_neg.div_const (2 : ℝ)).congr_deriv (by ring)
      simpa [mul_comm] using hq.exp
    refine (hinv.fun_mul hexp).congr_deriv ?_
    dsimp only [g']
    push_cast
    field_simp [hu_pos.ne']
    ring
  have hg'pos : ∀ u ∈ Set.Ioi z, 0 ≤ g' u := by
    intro u hu
    have hu_pos : 0 < u := hz.trans hu
    dsimp only [g']
    positivity
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun u : ℝ ↦ u ^ 0 * Real.exp (-(1 / 2 : ℝ) * u ^ 2)) atTop (𝓝 0) :=
      tendsto_pow_mul_exp_neg_mul_sq_atTop (by norm_num) 0
    refine squeeze_zero_norm' ?_ hexp0
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with u hu
    dsimp only [g]
    have hu_pos : 0 < u := zero_lt_one.trans_le hu
    have hpow_ge : (1 : ℝ) ≤ u ^ (2 * N + 1) := one_le_pow₀ hu
    have hinv_le : (u ^ (2 * N + 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow_ge
    rw [norm_mul, norm_neg, Real.norm_of_nonneg (by positivity),
      Real.norm_of_nonneg (Real.exp_pos _).le, pow_zero, one_mul,
      show -(1 / 2 : ℝ) * u ^ 2 = -u ^ 2 / 2 by ring]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hinv_le (Real.exp_pos _).le
  have hibp := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hg'pos hlim
  have hi1 := integrableOn_inv_pow_mul_exp hz (2 * N)
  have hi2 := integrableOn_inv_pow_mul_exp hz (2 * N + 2)
  rw [show g' = fun u ↦ 1 / u ^ (2 * N) * Real.exp (-u ^ 2 / 2) +
      (2 * (N : ℝ) + 1) * (1 / u ^ (2 * N + 2) * Real.exp (-u ^ 2 / 2)) from rfl,
    integral_add hi1 (hi2.const_mul _), integral_const_mul] at hibp
  dsimp only [g] at hibp
  have hgz : 0 - -(z ^ (2 * N + 1))⁻¹ * Real.exp (-z ^ 2 / 2) =
      1 / z ^ (2 * N + 1) * Real.exp (-z ^ 2 / 2) := by ring
  linarith

/-- Exact $N$-fold integration-by-parts decomposition of Mills' ratio for $z > 0$. -/
theorem millsRatio_eq_millsRatioPoly_add_rem (N : ℕ) {z : ℝ} (hz : 0 < z) :
    millsRatio z =
      millsRatioPoly N z +
        (-1 : ℝ) ^ N * (Int.doubleFactorial (2 * (N : ℤ) - 1) : ℝ) *
          Real.exp (z ^ 2 / 2) * ∫ u in Set.Ioi z, 1 / u ^ (2 * N) * Real.exp (-u ^ 2 / 2) := by
  induction N with
  | zero =>
    simp [millsRatio_eq_exp_mul_integral]
  | succ N ih =>
    have hexp_cancel : Real.exp (z ^ 2 / 2) * Real.exp (-z ^ 2 / 2) = 1 := by
      rw [← Real.exp_add, show z ^ 2 / 2 + -z ^ 2 / 2 = 0 by ring, Real.exp_zero]
    have hdf : (Int.doubleFactorial (2 * ((N + 1 : ℕ) : ℤ) - 1) : ℝ) =
        (2 * (N : ℝ) + 1) * (Int.doubleFactorial (2 * (N : ℤ) - 1) : ℝ) := by
      have hidx : 2 * ((N + 1 : ℕ) : ℤ) - 1 = (2 * (N : ℤ) - 1) + 2 := by push_cast; ring
      rw [hidx, Int.cast_doubleFactorial_add_two (by omega)]
      push_cast; ring
    rw [ih, millsRatio_ibp_step N hz, millsRatioPoly_succ, hdf, pow_succ (-1 : ℝ),
      show 2 * (N + 1) = 2 * N + 2 by omega]
    linear_combination
      (-1 : ℝ) ^ N * (Int.doubleFactorial (2 * (N : ℤ) - 1) : ℝ) *
        (1 / z ^ (2 * N + 1)) * hexp_cancel

/-- Explicit alternating-envelope remainder bound for the $N$-term Mills' ratio expansion on
$(0, \infty)$. -/
theorem abs_millsRatio_sub_millsRatioPoly_le (N : ℕ) {z : ℝ} (hz : 0 < z) :
    |millsRatio z - millsRatioPoly N z| ≤
      (Int.doubleFactorial (2 * (N : ℤ) - 1) : ℝ) / z ^ (2 * N + 1) := by
  rw [millsRatio_eq_millsRatioPoly_add_rem N hz, add_sub_cancel_left]
  set J : ℝ := ∫ u in Set.Ioi z, 1 / u ^ (2 * N) * Real.exp (-u ^ 2 / 2)
  have hJ_nonneg : 0 ≤ J :=
    setIntegral_nonneg measurableSet_Ioi fun u hu ↦ by
      have hu_pos : 0 < u := hz.trans hu
      positivity
  have hJ_le : J ≤ 1 / z ^ (2 * N) * ∫ u in Set.Ioi z, Real.exp (-u ^ 2 / 2) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (integrableOn_inv_pow_mul_exp hz (2 * N))
      (integrable_exp_neg_sq_div_two.const_mul (1 / z ^ (2 * N))).integrableOn measurableSet_Ioi
      fun u hu ↦ ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    exact one_div_le_one_div_of_le (pow_pos hz _) (pow_le_pow_left₀ hz.le hu.le _)
  have hdf_nonneg : 0 ≤ (Int.doubleFactorial (2 * (N : ℤ) - 1) : ℝ) := by positivity
  rw [abs_mul, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg hdf_nonneg, abs_of_pos (Real.exp_pos _), abs_of_nonneg hJ_nonneg]
  have hrem_le : Real.exp (z ^ 2 / 2) * J ≤ 1 / z ^ (2 * N + 1) := by
    calc
      Real.exp (z ^ 2 / 2) * J
        ≤ Real.exp (z ^ 2 / 2) *
            (1 / z ^ (2 * N) * ∫ u in Set.Ioi z, Real.exp (-u ^ 2 / 2)) :=
          mul_le_mul_of_nonneg_left hJ_le (Real.exp_pos _).le
      _ = 1 / z ^ (2 * N) * millsRatio z := by
          rw [millsRatio_eq_exp_mul_integral]; ring
      _ ≤ 1 / z ^ (2 * N) * z⁻¹ :=
          mul_le_mul_of_nonneg_left (millsRatio_lt_inv hz).le (by positivity)
      _ = 1 / z ^ (2 * N + 1) := by
          rw [pow_succ]; field_simp [hz.ne']
  calc
    (Int.doubleFactorial (2 * (N : ℤ) - 1) : ℝ) * Real.exp (z ^ 2 / 2) * J
      = (Int.doubleFactorial (2 * (N : ℤ) - 1) : ℝ) * (Real.exp (z ^ 2 / 2) * J) := by ring
    _ ≤ (Int.doubleFactorial (2 * (N : ℤ) - 1) : ℝ) * (1 / z ^ (2 * N + 1)) :=
        mul_le_mul_of_nonneg_left hrem_le hdf_nonneg
    _ = (Int.doubleFactorial (2 * (N : ℤ) - 1) : ℝ) / z ^ (2 * N + 1) := by ring

/-- Big-$O$ remainder estimate for the $N$-term asymptotic expansion of Mills' ratio as
$z \to +\infty$. -/
theorem millsRatio_sub_millsRatioPoly_isBigO (N : ℕ) :
    (fun z ↦ millsRatio z - millsRatioPoly N z) =O[atTop]
      (fun z ↦ z ^ (-(2 * (N : ℤ) + 1 : ℤ))) := by
  rw [isBigO_iff]
  refine ⟨(Int.doubleFactorial (2 * (N : ℤ) - 1) : ℝ), ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (zpow_nonneg hz.le _),
    show (-(2 * (N : ℤ) + 1 : ℤ)) = -((2 * N + 1 : ℕ) : ℤ) by push_cast; ring,
    zpow_neg, zpow_natCast, ← div_eq_mul_inv]
  exact abs_millsRatio_sub_millsRatioPoly_le N hz

/-- Finite $N$-term scaled polynomial for the Gaussian tail $\int_x^\infty e^{-u^2}\,du$:
$\sum_{n=0}^{N-1} (-1)^n (2n-1)!! / (2^n x^{2n})$. -/
def erfcScaledPoly (N : ℕ) (x : ℝ) : ℝ :=
  ∑ n ∈ Finset.range N,
    (-1 : ℝ) ^ n * (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ) / (2 ^ n * x ^ (2 * n))

/-- Unfolding formula for `erfcScaledPoly`. -/
theorem erfcScaledPoly_def (N : ℕ) (x : ℝ) :
    erfcScaledPoly N x =
      ∑ n ∈ Finset.range N,
        (-1 : ℝ) ^ n * (Int.doubleFactorial (2 * (n : ℤ) - 1) : ℝ) / (2 ^ n * x ^ (2 * n)) := by
  rfl

@[simp]
theorem erfcScaledPoly_zero (x : ℝ) : erfcScaledPoly 0 x = 0 := by
  simp [erfcScaledPoly_def]

theorem erfcScaledPoly_succ (N : ℕ) (x : ℝ) :
    erfcScaledPoly (N + 1) x =
      erfcScaledPoly N x +
        (-1 : ℝ) ^ N * (Int.doubleFactorial (2 * (N : ℤ) - 1) : ℝ) /
          (2 ^ N * x ^ (2 * N)) := by
  simp [erfcScaledPoly_def, Finset.sum_range_succ]

/-- Change-of-variables identity relating $\int_x^\infty e^{-u^2}\,du$ to `millsRatio (√2 * x)`. -/
theorem integral_Ioi_exp_neg_sq_eq_millsRatio (x : ℝ) :
    ∫ u in Set.Ioi x, Real.exp (-u ^ 2) =
      (Real.sqrt 2)⁻¹ * Real.exp (-x ^ 2) * millsRatio (Real.sqrt 2 * x) := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hcomp := integral_comp_mul_left_Ioi (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) x hs2
  have hlhs : (fun u : ℝ ↦ Real.exp (-(Real.sqrt 2 * u) ^ 2 / 2)) =
      fun u : ℝ ↦ Real.exp (-u ^ 2) := by
    ext u
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    ring_nf
  rw [hlhs, smul_eq_mul] at hcomp
  have hexp : Real.exp (-x ^ 2) * Real.exp ((Real.sqrt 2 * x) ^ 2 / 2) = 1 := by
    rw [mul_pow, Real.sq_sqrt zero_le_two, ← Real.exp_add,
      show -x ^ 2 + 2 * x ^ 2 / 2 = 0 by ring, Real.exp_zero]
  rw [hcomp, millsRatio_eq_exp_mul_integral]
  linear_combination
    (Real.sqrt 2)⁻¹ * (∫ t in Set.Ioi (Real.sqrt 2 * x), Real.exp (-t ^ 2 / 2)) * hexp.symm

private lemma millsRatioPoly_sqrt_two_mul (N : ℕ) {x : ℝ} (hx : x ≠ 0) :
    (Real.sqrt 2)⁻¹ * millsRatioPoly N (Real.sqrt 2 * x) =
      1 / (2 * x) * erfcScaledPoly N x := by
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  rw [millsRatioPoly_def, erfcScaledPoly_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hpow : (Real.sqrt 2 * x) ^ (2 * n + 1) = Real.sqrt 2 * x * (2 ^ n * x ^ (2 * n)) := by
    rw [pow_succ, mul_pow, pow_mul, Real.sq_sqrt zero_le_two]
    ring
  rw [hpow]
  field_simp [hs2, hx]
  rw [Real.sq_sqrt zero_le_two]
  ring

/-- General $N$-term asymptotic expansion for the Gaussian tail integral
$\int_x^\infty e^{-u^2}\,du$ (`results.tex:150`, `appendix.tex:13`). -/
theorem integral_Ioi_exp_neg_sq_asymptotic (N : ℕ) :
    (fun x ↦ (∫ u in Set.Ioi x, Real.exp (-u ^ 2)) -
        Real.exp (-x ^ 2) / (2 * x) * erfcScaledPoly N x) =O[atTop]
      (fun x ↦ x ^ (-(2 * (N : ℤ) + 1 : ℤ)) * Real.exp (-x ^ 2)) := by
  rw [isBigO_iff]
  refine ⟨(Int.doubleFactorial (2 * (N : ℤ) - 1) : ℝ) / 2 ^ (N + 1), ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
  have hzx : 0 < Real.sqrt 2 * x := mul_pos hs2 hx
  have hdiff : (∫ u in Set.Ioi x, Real.exp (-u ^ 2)) -
      Real.exp (-x ^ 2) / (2 * x) * erfcScaledPoly N x =
      (Real.sqrt 2)⁻¹ * Real.exp (-x ^ 2) *
        (millsRatio (Real.sqrt 2 * x) - millsRatioPoly N (Real.sqrt 2 * x)) := by
    rw [integral_Ioi_exp_neg_sq_eq_millsRatio,
      show Real.exp (-x ^ 2) / (2 * x) * erfcScaledPoly N x =
        Real.exp (-x ^ 2) * (1 / (2 * x) * erfcScaledPoly N x) by ring,
      ← millsRatioPoly_sqrt_two_mul N hx.ne']
    ring
  rw [hdiff, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (inv_pos.mpr hs2), abs_of_pos (Real.exp_pos _),
    Real.norm_of_nonneg (mul_nonneg (zpow_nonneg hx.le _) (Real.exp_pos _).le)]
  have hb := abs_millsRatio_sub_millsRatioPoly_le N hzx
  have hden : Real.sqrt 2 * (Real.sqrt 2 * x) ^ (2 * N + 1) =
      2 ^ (N + 1) * x ^ (2 * N + 1) := by
    have h1 : Real.sqrt 2 * (Real.sqrt 2) ^ (2 * N + 1) = (Real.sqrt 2 ^ 2) ^ (N + 1) := by
      rw [← pow_mul]
      ring
    rw [mul_pow, ← mul_assoc, h1, Real.sq_sqrt zero_le_two]
  have hzp : x ^ (-(2 * (N : ℤ) + 1 : ℤ)) = 1 / x ^ (2 * N + 1) := by
    rw [show (-(2 * (N : ℤ) + 1 : ℤ)) = -((2 * N + 1 : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, one_div]
  rw [hzp]
  calc
    (Real.sqrt 2)⁻¹ * Real.exp (-x ^ 2) *
        |millsRatio (Real.sqrt 2 * x) - millsRatioPoly N (Real.sqrt 2 * x)|
      ≤ (Real.sqrt 2)⁻¹ * Real.exp (-x ^ 2) *
          ((Int.doubleFactorial (2 * (N : ℤ) - 1) : ℝ) / (Real.sqrt 2 * x) ^ (2 * N + 1)) :=
        mul_le_mul_of_nonneg_left hb (by positivity)
    _ = (Int.doubleFactorial (2 * (N : ℤ) - 1) : ℝ) * Real.exp (-x ^ 2) /
          (Real.sqrt 2 * (Real.sqrt 2 * x) ^ (2 * N + 1)) := by ring
    _ = (Int.doubleFactorial (2 * (N : ℤ) - 1) : ℝ) / 2 ^ (N + 1) *
          (1 / x ^ (2 * N + 1) * Real.exp (-x ^ 2)) := by
        rw [hden]; ring

/-! ### Three- and four-term expansions, Lemma 6.1, and reciprocal Mills' ratio -/

private lemma millsRatioPoly_three (z : ℝ) :
    millsRatioPoly 3 z = 1 / z - 1 / z ^ 3 + 3 / z ^ 5 := by
  rw [millsRatioPoly_succ, millsRatioPoly_succ, millsRatioPoly_succ, millsRatioPoly_zero]
  have h2 : Int.doubleFactorial (2 * ((2 : ℕ) : ℤ) - 1) = 3 := rfl
  have h1 : Int.doubleFactorial (2 * ((1 : ℕ) : ℤ) - 1) = 1 := rfl
  have h0 : Int.doubleFactorial (2 * ((0 : ℕ) : ℤ) - 1) = 1 := rfl
  rw [h0, h1, h2]
  push_cast
  ring

private lemma millsRatioPoly_four (z : ℝ) :
    millsRatioPoly 4 z = 1 / z - 1 / z ^ 3 + 3 / z ^ 5 - 15 / z ^ 7 := by
  rw [millsRatioPoly_succ, millsRatioPoly_three]
  have h3 : Int.doubleFactorial (2 * ((3 : ℕ) : ℤ) - 1) = 15 := rfl
  rw [h3]
  push_cast
  ring

private lemma erfcScaledPoly_three {m : ℝ} (hm : m ≠ 0) :
    erfcScaledPoly 3 m = 1 - 1 / (2 * m ^ 2) + 3 / (4 * m ^ 4) := by
  rw [erfcScaledPoly_succ, erfcScaledPoly_succ, erfcScaledPoly_succ, erfcScaledPoly_zero]
  have h2 : Int.doubleFactorial (2 * ((2 : ℕ) : ℤ) - 1) = 3 := rfl
  have h1 : Int.doubleFactorial (2 * ((1 : ℕ) : ℤ) - 1) = 1 := rfl
  have h0 : Int.doubleFactorial (2 * ((0 : ℕ) : ℤ) - 1) = 1 := rfl
  rw [h0, h1, h2]
  push_cast
  field_simp [hm]
  ring

/-- Three-term asymptotic expansion of Mills' ratio with error $o(z^{-6})$ as $z \to +\infty$. -/
theorem millsRatio_asymptotic_three :
    (fun z ↦ millsRatio z - (1 / z - 1 / z ^ 3 + 3 / z ^ 5)) =o[atTop]
      (fun z ↦ 1 / z ^ 6) := by
  refine (isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz h0
    exact absurd h0 (by positivity)
  · have hzpow : Tendsto (fun z : ℝ ↦ z ^ (-1 : ℤ)) atTop (𝓝 0) :=
      tendsto_zpow_atTop_zero (by omega : (-1 : ℤ) < 0)
    have hmaj : Tendsto (fun z : ℝ ↦ 15 * z ^ (-1 : ℤ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hzpow
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    have hb := abs_millsRatio_sub_millsRatioPoly_le 3 hz
    have hdf : Int.doubleFactorial (2 * ((3 : ℕ) : ℤ) - 1) = 15 := rfl
    rw [millsRatioPoly_three, hdf] at hb
    push_cast at hb
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 / z ^ 6),
      div_le_iff₀ (by positivity : (0 : ℝ) < 1 / z ^ 6)]
    refine hb.trans_eq ?_
    rw [zpow_neg_one]
    field_simp [hz.ne']

/-- Four-term asymptotic expansion of Mills' ratio with error $o(z^{-8})$ as $z \to +\infty$. -/
theorem millsRatio_asymptotic_four :
    (fun z ↦ millsRatio z - (1 / z - 1 / z ^ 3 + 3 / z ^ 5 - 15 / z ^ 7)) =o[atTop]
      (fun z ↦ 1 / z ^ 8) := by
  refine (isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz h0
    exact absurd h0 (by positivity)
  · have hzpow : Tendsto (fun z : ℝ ↦ z ^ (-1 : ℤ)) atTop (𝓝 0) :=
      tendsto_zpow_atTop_zero (by omega : (-1 : ℤ) < 0)
    have hmaj : Tendsto (fun z : ℝ ↦ 105 * z ^ (-1 : ℤ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hzpow
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    have hb := abs_millsRatio_sub_millsRatioPoly_le 4 hz
    have hdf : Int.doubleFactorial (2 * ((4 : ℕ) : ℤ) - 1) = 105 := rfl
    rw [millsRatioPoly_four, hdf] at hb
    push_cast at hb
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 1 / z ^ 8),
      div_le_iff₀ (by positivity : (0 : ℝ) < 1 / z ^ 8)]
    refine hb.trans_eq ?_
    rw [zpow_neg_one]
    field_simp [hz.ne']

/-- Three-term asymptotic expansion of the standard Gaussian upper tail `gaussianQ` as
$z \to +\infty$. -/
theorem gaussianQ_asymptotic_three :
    (fun z ↦ gaussianQ z -
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-z ^ 2 / 2) / z *
          (1 - 1 / z ^ 2 + 3 / z ^ 4)) =o[atTop]
      (fun z ↦ Real.exp (-z ^ 2 / 2) / z ^ 6) := by
  refine (isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz h0
    exact absurd h0 (div_pos (Real.exp_pos _) (pow_pos hz 6)).ne'
  · have h3 := (isLittleO_iff_tendsto' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz h0
      exact absurd h0 (by positivity))).mp millsRatio_asymptotic_three
    have hc : Tendsto
        (fun z ↦ (Real.sqrt (2 * Real.pi))⁻¹ *
          ((millsRatio z - (1 / z - 1 / z ^ 3 + 3 / z ^ 5)) / (1 / z ^ 6)))
        atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul h3
    refine hc.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    have hexp_ne : Real.exp (-z ^ 2 / 2) ≠ 0 := (Real.exp_pos _).ne'
    rw [gaussianQ_eq_millsRatio_mul_gaussianPDFReal,
      TauCeti.Probability.gaussianPDFReal_zero_one,
      show -(z ^ 2 / 2) = -z ^ 2 / 2 by ring]
    field_simp [hz.ne', hexp_ne]

/-- Sharp three-term asymptotic expansion for $\int_m^\infty e^{-x^2}\,dx$ as $m \to +\infty$
(corrected coefficients $1 - \frac{1}{2m^2} + \frac{3}{4m^4}$ for ,
`appendix.tex:8-15`, obtained from `integral_Ioi_exp_neg_sq_asymptotic` at $N = 3$). -/
theorem lemma_NN_1 :
    (fun m ↦ (∫ x in Set.Ioi m, Real.exp (-x ^ 2)) -
        Real.exp (-m ^ 2) / (2 * m) * (1 - 1 / (2 * m ^ 2) + 3 / (4 * m ^ 4))) =o[atTop]
      (fun m ↦ Real.exp (-m ^ 2) / (2 * m) * m ^ (-5 : ℤ)) := by
  have hO := integral_Ioi_exp_neg_sq_asymptotic 3
  rw [isBigO_iff] at hO
  rcases hO with ⟨C, hC⟩
  refine (isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with m hm h0
    have hpos : 0 < Real.exp (-m ^ 2) / (2 * m) * m ^ (-5 : ℤ) :=
      mul_pos (div_pos (Real.exp_pos _) (by positivity)) (zpow_pos hm _)
    exact absurd h0 hpos.ne'
  · have hzpow : Tendsto (fun m : ℝ ↦ m ^ (-1 : ℤ)) atTop (𝓝 0) :=
      tendsto_zpow_atTop_zero (by omega : (-1 : ℤ) < 0)
    have hmaj : Tendsto (fun m : ℝ ↦ (2 * |C|) * m ^ (-1 : ℤ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hzpow
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_gt_atTop (0 : ℝ), hC] with m hm hCm
    rw [← erfcScaledPoly_three hm.ne']
    have hrhs_pos : 0 < Real.exp (-m ^ 2) / (2 * m) * m ^ (-5 : ℤ) :=
      mul_pos (div_pos (Real.exp_pos _) (by positivity)) (zpow_pos hm _)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hrhs_pos, div_le_iff₀ hrhs_pos]
    rw [Real.norm_eq_abs,
      Real.norm_of_nonneg (mul_nonneg (zpow_nonneg hm.le _) (Real.exp_pos _).le)] at hCm
    have hC_le : C ≤ |C| := le_abs_self C
    have hzp7 : m ^ (-(2 * ((3 : ℕ) : ℤ) + 1 : ℤ)) = 1 / m ^ 7 := by
      rw [show (-(2 * ((3 : ℕ) : ℤ) + 1 : ℤ)) = -((7 : ℕ) : ℤ) by norm_num,
        zpow_neg, zpow_natCast, one_div]
    have hzp5 : m ^ (-5 : ℤ) = 1 / m ^ 5 := by
      rw [show (-5 : ℤ) = -((5 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, one_div]
    rw [hzp7] at hCm
    rw [hzp5, zpow_neg_one]
    have hident : 2 * |C| * m⁻¹ * (Real.exp (-m ^ 2) / (2 * m) * (1 / m ^ 5)) =
        |C| * (1 / m ^ 7 * Real.exp (-m ^ 2)) := by
      field_simp [hm.ne']
    rw [hident]
    exact hCm.trans (mul_le_mul_of_nonneg_right hC_le (by positivity))

/-- Refutation of the unscaled coefficients $1 - \frac{1}{m^2} + \frac{1}{2m^4}$ printed in
 (`appendix.tex:9`). -/
theorem not_lemma_NN_1_paper :
    ¬ ((fun m ↦ (∫ x in Set.Ioi m, Real.exp (-x ^ 2)) -
          Real.exp (-m ^ 2) / (2 * m) * (1 - 1 / m ^ 2 + 1 / (2 * m ^ 4))) =o[atTop]
        (fun m ↦ Real.exp (-m ^ 2) / (2 * m) * m ^ (-5 : ℤ))) := by
  intro hpaper
  have hdiff := hpaper.sub lemma_NN_1
  have hev := hdiff.eventuallyLE
  rw [eventually_atTop] at hev
  rcases hev with ⟨M, hM⟩
  set m : ℝ := max M 2
  have hmM : M ≤ m := le_max_left M 2
  have hm2 : (2 : ℝ) ≤ m := le_max_right M 2
  have hm_pos : 0 < m := by linarith
  have hbound := hM m hmM
  have hsub_eq :
      ((∫ x in Set.Ioi m, Real.exp (-x ^ 2)) -
          Real.exp (-m ^ 2) / (2 * m) * (1 - 1 / m ^ 2 + 1 / (2 * m ^ 4))) -
        ((∫ x in Set.Ioi m, Real.exp (-x ^ 2)) -
          Real.exp (-m ^ 2) / (2 * m) * (1 - 1 / (2 * m ^ 2) + 3 / (4 * m ^ 4))) =
        Real.exp (-m ^ 2) / (2 * m) * ((2 * m ^ 2 + 1) / (4 * m ^ 4)) := by
    field_simp [hm_pos.ne']
    ring
  rw [hsub_eq, Real.norm_of_nonneg (by positivity),
    Real.norm_of_nonneg (mul_nonneg (by positivity) (zpow_nonneg hm_pos.le _)),
    show (-5 : ℤ) = -((5 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast] at hbound
  have hfac_pos : 0 < Real.exp (-m ^ 2) / (2 * m) := div_pos (Real.exp_pos _) (by positivity)
  have hrat_le : (2 * m ^ 2 + 1) / (4 * m ^ 4) ≤ (m ^ 5)⁻¹ :=
    le_of_mul_le_mul_left hbound hfac_pos
  have hmul : (2 * m ^ 2 + 1) * m ≤ 4 := by
    have h4m5 : 0 < 4 * m ^ 5 := by positivity
    have h := mul_le_mul_of_nonneg_right hrat_le h4m5.le
    have hl : (2 * m ^ 2 + 1) / (4 * m ^ 4) * (4 * m ^ 5) = (2 * m ^ 2 + 1) * m := by
      field_simp [hm_pos.ne']
    have hr : (m ^ 5)⁻¹ * (4 * m ^ 5) = 4 := by
      field_simp [hm_pos.ne']
    linarith
  nlinarith [sq_nonneg m]

/-- Four-term asymptotic expansion for the reciprocal of Mills' ratio as $z \to +\infty$, with
error $o(z^{-5})$. -/
theorem inv_millsRatio_asymptotic :
    (fun z ↦ (millsRatio z)⁻¹ - z * (1 + 1 / z ^ 2 - 2 / z ^ 4 + 10 / z ^ 6)) =o[atTop]
      (fun z ↦ z ^ (-5 : ℤ)) := by
  refine (isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz h0
    exact absurd h0 (zpow_pos hz _).ne'
  · have hzpow : Tendsto (fun z : ℝ ↦ z ^ (-2 : ℤ)) atTop (𝓝 0) :=
      tendsto_zpow_atTop_zero (by omega : (-2 : ℤ) < 0)
    have hmaj : Tendsto (fun z : ℝ ↦ 3384 * z ^ (-2 : ℤ)) atTop (𝓝 0) := by
      simpa only [mul_zero] using tendsto_const_nhds.mul hzpow
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with z hz1
    have hz : 0 < z := zero_lt_one.trans_le hz1
    set M : ℝ := z * millsRatio z
    set P : ℝ := 1 - 1 / z ^ 2 + 3 / z ^ 4 - 15 / z ^ 6
    set Q : ℝ := 1 + 1 / z ^ 2 - 2 / z ^ 4 + 10 / z ^ 6
    set r : ℝ := M - P
    have hM_gt : 1 / 2 ≤ M := by
      have hg := mul_le_mul_of_nonneg_left (div_add_one_lt_millsRatio z).le hz.le
      have h12 : 1 / 2 ≤ z * (z / (z ^ 2 + 1)) := by
        rw [div_le_iff₀ two_pos]
        have hpos : 0 < z ^ 2 + 1 := by positivity
        rw [show z * (z / (z ^ 2 + 1)) * 2 = 2 * z ^ 2 / (z ^ 2 + 1) by ring,
          le_div_iff₀ hpos]
        nlinarith
      exact h12.trans hg
    have hM_pos : 0 < M := by linarith
    have hr_bound : |r| ≤ 105 / z ^ 8 := by
      have hb := abs_millsRatio_sub_millsRatioPoly_le 4 hz
      have hdf : Int.doubleFactorial (2 * ((4 : ℕ) : ℤ) - 1) = 105 := rfl
      rw [millsRatioPoly_four, hdf, show (2 * 4 + 1 : ℕ) = 9 from rfl] at hb
      push_cast at hb
      have hr_eq : r = z * (millsRatio z - (1 / z - 1 / z ^ 3 + 3 / z ^ 5 - 15 / z ^ 7)) := by
        dsimp only [r, M, P]
        field_simp [hz.ne']
      rw [hr_eq, abs_mul, abs_of_pos hz]
      calc
        z * |millsRatio z - (1 / z - 1 / z ^ 3 + 3 / z ^ 5 - 15 / z ^ 7)|
          ≤ z * (105 / z ^ 9) := mul_le_mul_of_nonneg_left hb hz.le
        _ = 105 / z ^ 8 := by field_simp [hz.ne']
    have hQ_bound : |Q| ≤ 14 := by
      dsimp only [Q]
      have hz2 : 1 ≤ z ^ 2 := one_le_pow₀ hz1
      have hz4 : 1 ≤ z ^ 4 := one_le_pow₀ hz1
      have hz6 : 1 ≤ z ^ 6 := one_le_pow₀ hz1
      have h1z2 : 1 / z ^ 2 ≤ 1 := div_le_one_of_le₀ hz2 (by positivity)
      have h2z4 : 2 / z ^ 4 ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have h10z6 : 10 / z ^ 6 ≤ 10 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      rw [abs_le]
      constructor <;> linarith [div_nonneg zero_le_one (sq_nonneg z),
        div_nonneg zero_le_two (pow_nonneg hz.le 4),
        div_nonneg (by norm_num : (0 : ℝ) ≤ 10) (pow_nonneg hz.le 6)]
    have hPQ_bound : |1 - P * Q| ≤ 221 / z ^ 8 := by
      have hPQ_eq : 1 - P * Q = (31 * z ^ 4 - 60 * z ^ 2 + 150) / z ^ 12 := by
        dsimp only [P, Q]
        field_simp [hz.ne']
        ring
      rw [hPQ_eq, abs_div, abs_of_pos (pow_pos hz 12),
        div_le_div_iff₀ (pow_pos hz 12) (pow_pos hz 8)]
      have hz2 : 1 ≤ z ^ 2 := one_le_pow₀ hz1
      have hz4 : 1 ≤ z ^ 4 := one_le_pow₀ hz1
      have hnum_pos : 0 ≤ 31 * z ^ 4 - 60 * z ^ 2 + 150 := by
        nlinarith [sq_nonneg (z ^ 2 - 1)]
      rw [abs_of_nonneg hnum_pos]
      have hle : (31 * z ^ 4 - 60 * z ^ 2 + 150) * z ^ 8 ≤ 221 * z ^ 12 := by
        have h1 : 31 * z ^ 4 - 60 * z ^ 2 + 150 ≤ 221 * z ^ 4 := by nlinarith
        calc
          (31 * z ^ 4 - 60 * z ^ 2 + 150) * z ^ 8 ≤ 221 * z ^ 4 * z ^ 8 :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 221 * z ^ 12 := by ring
      exact hle
    have hmain_eq : (millsRatio z)⁻¹ - z * Q = z * ((1 - P * Q) - r * Q) / M := by
      have hmr : millsRatio z = M / z := by dsimp only [M]; field_simp [hz.ne']
      have hrP : M = P + r := by dsimp only [r]; ring
      rw [hmr, inv_div]
      field_simp [hz.ne', hM_pos.ne']
      rw [hrP]
      ring
    have hnum_bound : |(1 - P * Q) - r * Q| ≤ 1691 / z ^ 8 := by
      calc
        |(1 - P * Q) - r * Q| ≤ |1 - P * Q| + |r| * |Q| := by
          rw [← abs_mul]; exact abs_sub _ _
        _ ≤ 221 / z ^ 8 + (105 / z ^ 8) * 14 :=
          add_le_add hPQ_bound (mul_le_mul hr_bound hQ_bound (abs_nonneg _) (by positivity))
        _ = 1691 / z ^ 8 := by ring
    have hquot_bound : |(millsRatio z)⁻¹ - z * Q| ≤ 3382 / z ^ 7 := by
      rw [hmain_eq, abs_div, abs_mul, abs_of_pos hz, abs_of_pos hM_pos, div_le_iff₀ hM_pos]
      calc
        z * |(1 - P * Q) - r * Q| ≤ z * (1691 / z ^ 8) :=
          mul_le_mul_of_nonneg_left hnum_bound hz.le
        _ = (3382 / z ^ 7) * (1 / 2) := by field_simp [hz.ne']; ring
        _ ≤ (3382 / z ^ 7) * M := mul_le_mul_of_nonneg_left hM_gt (by positivity)
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (zpow_pos hz _), div_le_iff₀ (zpow_pos hz _)]
    have hrhs_eq : 3384 * z ^ (-2 : ℤ) * z ^ (-5 : ℤ) = 3384 / z ^ 7 := by
      rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by norm_num,
        show (-5 : ℤ) = -((5 : ℕ) : ℤ) by norm_num,
        zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      field_simp [hz.ne']
    rw [hrhs_eq]
    exact hquot_bound.trans (by gcongr; norm_num)

/-- Normalized three-term asymptotic expansion for $(z\,R(z))^{-1}$ with error $o(z^{-5})$ as
$z \to +\infty$, matching the bracketed factor in `appendix.tex:162-163`. -/
theorem inv_mul_millsRatio_asymptotic_three :
    (fun z ↦ (z * millsRatio z)⁻¹ - (1 + 1 / z ^ 2 - 2 / z ^ 4)) =o[atTop]
      (fun z ↦ z ^ (-5 : ℤ)) := by
  have h4 := inv_millsRatio_asymptotic
  have hdiv : (fun z ↦ ((millsRatio z)⁻¹ - z * (1 + 1 / z ^ 2 - 2 / z ^ 4 + 10 / z ^ 6)) / z)
      =o[atTop] (fun z ↦ z ^ (-6 : ℤ)) := by
    refine (isLittleO_iff_tendsto' ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz h0
      exact absurd h0 (zpow_pos hz _).ne'
    · have ht := (isLittleO_iff_tendsto' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz h0
        exact absurd h0 (zpow_pos hz _).ne')).mp h4
      refine ht.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) by norm_num,
        show (-5 : ℤ) = -((5 : ℕ) : ℤ) by norm_num,
        zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
      field_simp [hz.ne']
  have h6_to_5 : (fun z : ℝ ↦ z ^ (-6 : ℤ)) =o[atTop] (fun z : ℝ ↦ z ^ (-5 : ℤ)) := by
    refine (isLittleO_iff_tendsto' ?_).mpr ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz h0
      exact absurd h0 (zpow_pos hz _).ne'
    · have hzpow : Tendsto (fun z : ℝ ↦ z ^ (-1 : ℤ)) atTop (𝓝 0) :=
        tendsto_zpow_atTop_zero (by omega : (-1 : ℤ) < 0)
      refine hzpow.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
      rw [← zpow_sub₀ hz.ne']
      norm_num
  have hterm : (fun z : ℝ ↦ 10 / z ^ 6) =o[atTop] (fun z : ℝ ↦ z ^ (-5 : ℤ)) := by
    have hcongr : (fun z : ℝ ↦ 10 * z ^ (-6 : ℤ)) =ᶠ[atTop] (fun z : ℝ ↦ 10 / z ^ 6) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z _
      rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
      ring
    exact (h6_to_5.const_mul_left 10).congr' hcongr EventuallyEq.rfl
  refine ((hdiv.trans h6_to_5).add hterm).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  rw [mul_inv]
  field_simp [hz.ne', (millsRatio_pos z).ne']
  ring

/-- Three-term asymptotic expansion for `(millsRatio z)⁻¹` with error $o(z^{-4})$ as
$z \to +\infty$. -/
theorem inv_millsRatio_asymptotic_three :
    (fun z ↦ (millsRatio z)⁻¹ - z * (1 + 1 / z ^ 2 - 2 / z ^ 4)) =o[atTop]
      (fun z ↦ z ^ (-4 : ℤ)) := by
  refine (isLittleO_iff_tendsto' ?_).mpr ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz h0
    exact absurd h0 (zpow_pos hz _).ne'
  · have ht := (isLittleO_iff_tendsto' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz h0
      exact absurd h0 (zpow_pos hz _).ne')).mp inv_mul_millsRatio_asymptotic_three
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    rw [show (-4 : ℤ) = -((4 : ℕ) : ℤ) by norm_num,
      show (-5 : ℤ) = -((5 : ℕ) : ℤ) by norm_num,
      zpow_neg, zpow_neg, zpow_natCast, zpow_natCast, mul_inv]
    field_simp [hz.ne', (millsRatio_pos z).ne']

end Papers.arxiv_2505_23445
