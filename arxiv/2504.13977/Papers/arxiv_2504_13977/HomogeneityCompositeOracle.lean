module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Kania, Larry Wasserman, Sivaraman
   Balakrishnan, "Testing Random Effects for Binomial Data", arXiv:2504.13977,
   https://arxiv.org/abs/2504.13977. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.Bennett
public import Papers.arxiv_2504_13977.HomogeneitySimpleUpper
public import Papers.arxiv_2504_13977.Kravchuk
public import Papers.arxiv_2504_13977.Model
public import Papers.arxiv_2504_13977.MultinomialL1
public import Papers.arxiv_2504_13977.TestingFramework
public import Papers.arxiv_2504_13977.WassersteinTransport

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Data.Fintype.Perm
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Basic
import TauCeti.MeasureTheory.Measure.Tail
import TauCeti.Probability.Distributions.Binomial.Basic

/-!
# Conservative Variance U-Statistic Oracle Test and Denominator Bounds

Formalization of the variance U-statistic $\hat{V}$, conservative composite oracle test
$\psi_{\hat{V}}$ and its separation upper bound, the denominator estimator $\hat{\mu}$, its
exponential Bernstein tail via Hoeffding permutation averaging and Bennett's MGF inequality, and
truncated moment bounds $\hat{\eta}$ for Lucas Kania, Larry Wasserman, and Sivaraman Balakrishnan,
*Testing Random Effects for Binomial Data* (`arXiv:2504.13977`, Sections 5.1–5.2, Appendix H.1).

## Main declarations and source correspondence

* Section 5.1 (`\label{sec:conservative_test}`, eqs. `(543)`–`(546)`): `varUStatKernel`,
  `varUStatKernel_reflect`, `hatV`, `hatV_reflect`, `hatV_expectation`, `oracleTestThreshold`,
  `oracleTest`, `oracleTest_valid`.
* Appendix H.1.1 (`\label{sec:proof_oracle_test}`, `\label{lemma:variance_ustat}`,
  `\label{lemma:rates_oracle_test_ub}`): `variance_hatV_dirac`, `variance_hatV_le`,
  `variance_hatV_le_reflect`, `variance_hatV_le_one`, `rates_oracle_test_ub`.
* Section 5.2 & Appendix H.1.2 (`\label{sec:not_conservative_test}`, `\label{lemma:eta_bounds}`):
  `muUStatKernel`, `hatMu`, `hatMu_nonneg`, `hatMu_le_half`, `hatMu_reflect`, `hatMu_expectation`,
  `hatMu_variance_le`, `hatMu_bernstein_tail`, `etaVal`, `hatEta`, `eta_bounds`.

## Mathematical notes

* `\label{lemma:variance_ustat}` (eq. `(1607)`): `variance_hatV_le` holds across all `2 ≤ t` and
  all `π : MixingDist` (without restricting to `3 ≤ t` or `m₁(π) ≤ 1 / 2`).
* `\label{lemma:eta_bounds}` (eqs. `(1711)`–`(1713)` and `(1808)`): setting `C₀ := C_lin ^ 2`
  with `C_lin = 2 + 2 * exp (-2)` ensures all three bounds hold simultaneously under a single `C₀`.
-/

@[expose] public section

namespace Papers.arxiv_2504_13977

open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal NNReal Topology BigOperators

noncomputable section

/-! ### Variance U-Statistic and Conservative Oracle Test -/

section OracleVarianceUStat

private lemma choose_two_cast (n : ℕ) : (n.choose 2 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
  have hnat : ∀ k : ℕ, 2 * k.choose 2 = k * (k - 1) := fun k ↦ by
    induction k with | zero => simp | succ k ih => cases k with | zero => simp | succ k =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
      simp only [Nat.add_sub_cancel]; ring
  have hr : (2 : ℝ) * (n.choose 2 : ℝ) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast hnat n
  cases n with | zero => simp | succ n =>
    simp only [Nat.succ_sub_succ_eq_sub, tsub_zero, Nat.cast_add, Nat.cast_one] at hr ⊢; linarith

private lemma sum_erase_const {n : ℕ} (hn : 2 ≤ n) (c : ℝ) :
    ∑ a : Fin n, ∑ _ ∈ Finset.univ.erase a, c = (n : ℝ) * ((n : ℝ) - 1) * c := by
  have h1 (a : Fin n) : ∑ _ ∈ Finset.univ.erase a, c = ((n : ℝ) - 1) * c := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

private lemma refl_div_t {t a : ℕ} (ht0 : (t : ℝ) ≠ 0) (ha : a ≤ t) :
    ((t - a : ℕ) : ℝ) / (t : ℝ) = 1 - (a : ℝ) / (t : ℝ) := by
  rw [Nat.cast_sub ha]; field_simp [ht0]

private lemma integral_krawtchouk1_self_eq_zero {t : ℕ} (ht : 1 ≤ t) (π : MixingDist) :
    ∫ x, normKrawtchouk 1 x (unitMoment π 1) t ∂(marginalMeasure t π) = 0 := by
  rw [kravchuk1_expectation_marginal ht π (unitMoment π 1), centeredMoment_def]
  simp_rw [pow_one]
  rw [integral_sub (integrable_continuous_mixing π continuous_subtype_val) (integrable_const _),
    integral_const, probReal_univ, one_smul, unitMoment_def]; simp_rw [pow_one, sub_self]

/-- Symmetric order-2 U-statistic kernel `h(x, y) / 2` estimating `V(π)` (eq. `(543)`). -/
def varUStatKernel (t x y : ℕ) : ℝ :=
  ((x.choose 2 : ℝ) / (t.choose 2 : ℝ) + (y.choose 2 : ℝ) / (t.choose 2 : ℝ) -
    2 * ((x : ℝ) / (t : ℝ)) * ((y : ℝ) / (t : ℝ))) / 2

/-- Unfolding lemma for `varUStatKernel`. -/
theorem varUStatKernel_def (t x y : ℕ) : varUStatKernel t x y = ((x.choose 2 : ℝ) /
    (t.choose 2 : ℝ) + (y.choose 2 : ℝ) / (t.choose 2 : ℝ) -
      2 * ((x : ℝ) / (t : ℝ)) * ((y : ℝ) / (t : ℝ))) / 2 := rfl

/-- Symmetry of `varUStatKernel`. -/
theorem varUStatKernel_symm (t x y : ℕ) : varUStatKernel t x y = varUStatKernel t y x := by
  rw [varUStatKernel_def, varUStatKernel_def]; ring

private lemma choose_two_sub_div {t x : ℕ} (ht : 2 ≤ t) (hx : x ≤ t) :
    ((t - x).choose 2 : ℝ) / (t.choose 2 : ℝ) =
      1 - 2 * ((x : ℝ) / (t : ℝ)) + (x.choose 2 : ℝ) / (t.choose 2 : ℝ) := by
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  rw [choose_two_cast (t - x), choose_two_cast x, choose_two_cast t, Nat.cast_sub hx]
  field_simp [(by linarith : (t : ℝ) ≠ 0), (by linarith : (t : ℝ) - 1 ≠ 0)]; ring

/-- Reflection invariance of `varUStatKernel` for `2 ≤ t` and `x, y ≤ t`. -/
theorem varUStatKernel_reflect {t x y : ℕ} (ht : 2 ≤ t) (hx : x ≤ t) (hy : y ≤ t) :
    varUStatKernel t (t - x) (t - y) = varUStatKernel t x y := by
  have ht0 : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < t).ne'
  rw [varUStatKernel_def, varUStatKernel_def, choose_two_sub_div ht hx, choose_two_sub_div ht hy,
    refl_div_t ht0 hx, refl_div_t ht0 hy]; ring

/-- Kravchuk decomposition of `varUStatKernel` for `2 ≤ t`, `x, y ≤ t`, and `p₀ : ℝ`:
`2 * varUStatKernel t x y = K̃₂(x) + K̃₂(y) - 2 * K̃₁(x) * K̃₁(y)`. -/
theorem two_mul_varUStatKernel_eq_normKrawtchouk {t x y : ℕ} (ht : 2 ≤ t) (hx : x ≤ t)
    (hy : y ≤ t) (p₀ : ℝ) : 2 * varUStatKernel t x y = normKrawtchouk 2 x p₀ t +
      normKrawtchouk 2 y p₀ t - 2 * normKrawtchouk 1 x p₀ t * normKrawtchouk 1 y p₀ t := by
  have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  rw [varUStatKernel_def, normKrawtchouk_two ht hx p₀, normKrawtchouk_two ht hy p₀,
    normKrawtchouk_one (by omega) hx p₀, normKrawtchouk_one (by omega) hy p₀, choose_two_cast x,
    choose_two_cast y, choose_two_cast t]
  field_simp [(by linarith : (t : ℝ) ≠ 0), (by linarith : (t : ℝ) - 1 ≠ 0)]; ring

/-- Unbiased variance U-statistic `hatV` (eq. `(543)`). -/
def hatV (n t : ℕ) (x : Fin n → ℕ) : ℝ :=
  ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, varUStatKernel t (x a) (x b)

/-- Unfolding lemma for `hatV`. -/
theorem hatV_def (n t : ℕ) (x : Fin n → ℕ) : hatV n t x = ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
    ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, varUStatKernel t (x a) (x b) := rfl

/-- Reflection invariance of `hatV` for `2 ≤ t` when `∀ i, x i ≤ t`. -/
theorem hatV_reflect (n : ℕ) {t : ℕ} (ht : 2 ≤ t) {x : Fin n → ℕ} (hx : ∀ i, x i ≤ t) :
    hatV n t (fun i ↦ t - x i) = hatV n t x := by
  rw [hatV_def, hatV_def]; congr 1
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦
    varUStatKernel_reflect ht (hx a) (hx b)

private lemma integral_varUStatKernel_marginal {t : ℕ} (ht : 2 ≤ t) (π : MixingDist) :
    ∫ u, ∫ v, varUStatKernel t u v ∂(marginalMeasure t π) ∂(marginalMeasure t π) = mixingVar π := by
  let ν := marginalMeasure t π; let m₁ := unitMoment π 1
  have hi := fun f : ℕ → ℝ ↦ integrable_marginalMeasure t π f
  have hk2 := (kravchuk2_expectation_marginal ht π m₁).trans (mixingVar_eq_centeredMoment π).symm
  have hk1 := integral_krawtchouk1_self_eq_zero (Nat.le_of_succ_le ht) π
  have hinner (u : ℕ) (hu : u ≤ t) :
      ∫ v, varUStatKernel t u v ∂ν = (normKrawtchouk 2 u m₁ t + mixingVar π) / 2 := by
    have hae : (fun v ↦ varUStatKernel t u v) =ᵐ[ν] fun v ↦ (normKrawtchouk 2 u m₁ t +
        normKrawtchouk 2 v m₁ t - 2 * normKrawtchouk 1 u m₁ t * normKrawtchouk 1 v m₁ t) / 2 := by
      filter_upwards [ae_le_marginalMeasure t π] with v hv
      linarith [two_mul_varUStatKernel_eq_normKrawtchouk ht hu hv m₁]
    rw [integral_congr_ae hae, integral_div, integral_sub (hi _) (hi _), integral_add (hi _) (hi _),
      integral_const, probReal_univ, one_smul, integral_const_mul, hk2, hk1, mul_zero, sub_zero]
  rw [integral_congr_ae ((ae_le_marginalMeasure t π).mono hinner), integral_div,
    integral_add (hi _) (hi _), integral_const, probReal_univ, one_smul, hk2]; ring

/-- `hatV` is an unbiased estimator of `mixingVar π` for `2 ≤ n` and `2 ≤ t`. -/
theorem hatV_expectation {n t : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t) (π : MixingDist) :
    ∫ x, hatV n t x ∂(iidMarginalMeasure n t π) = mixingVar π := by
  simp_rw [hatV_def]; rw [uStat_expectation t hn π (varUStatKernel t),
    integral_varUStatKernel_marginal ht π]

/-- Conservative oracle threshold `sup_{π₀ ∈ pointMassSet} q_α(P_{π₀}^n, hatV)` (eq. `(545)`). -/
def oracleTestThreshold (n t : ℕ) (α : ℝ) : ℝ :=
  sSup {q : ℝ | ∃ π₀ ∈ pointMassSet, q = quantile (iidMarginalMeasure n t π₀) (hatV n t) α}

/-- Unfolding lemma for `oracleTestThreshold`. -/
theorem oracleTestThreshold_def (n t : ℕ) (α : ℝ) : oracleTestThreshold n t α =
    sSup {q : ℝ | ∃ π₀ ∈ pointMassSet, q = quantile (iidMarginalMeasure n t π₀) (hatV n t) α} :=
  rfl

/-- Conservative oracle test `I(hatV(X) > oracleTestThreshold)` (eq. `(545)`). -/
def oracleTest (n t : ℕ) (α : ℝ) : (Fin n → ℕ) → Bool := fun x ↦
  decide (hatV n t x > oracleTestThreshold n t α)

/-- Unfolding lemma for `oracleTest`. -/
theorem oracleTest_def (n t : ℕ) (α : ℝ) (x : Fin n → ℕ) :
    oracleTest n t α x = decide (hatV n t x > oracleTestThreshold n t α) := rfl

private lemma abs_varUStatKernel_le_one {t x y : ℕ} (hx : x ≤ t) (hy : y ≤ t) :
    |varUStatKernel t x y| ≤ 1 := by
  have hle1 (a : ℕ) (ha : a ≤ t) : (a : ℝ) / (t : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast ha) (Nat.cast_nonneg t)
  have hch (a : ℕ) (ha : a ≤ t) : (a.choose 2 : ℝ) / (t.choose 2 : ℝ) ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast Nat.choose_le_choose 2 ha) (Nat.cast_nonneg _)
  have hprod1 := (mul_le_of_le_one_left (by positivity : 0 ≤ (y : ℝ) / t) (hle1 x hx)).trans
    (hle1 y hy)
  have h1 : 0 ≤ (x.choose 2 : ℝ) / (t.choose 2 : ℝ) := by positivity
  have h2 : 0 ≤ (y.choose 2 : ℝ) / (t.choose 2 : ℝ) := by positivity
  have h3 : 0 ≤ ((x : ℝ) / (t : ℝ)) * ((y : ℝ) / (t : ℝ)) := by positivity
  rw [varUStatKernel_def]; exact abs_le.mpr ⟨by linarith, by linarith [hch x hx, hch y hy]⟩

private lemma abs_hatV_ae_le_one {n t : ℕ} (hn : 2 ≤ n) (π : MixingDist) :
    ∀ᵐ x ∂(iidMarginalMeasure n t π), |hatV n t x| ≤ 1 := by
  filter_upwards [ae_all_iff.mpr (ae_le_iidMarginalMeasure n t π)] with x hx
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  rw [hatV_def, abs_mul, abs_of_nonneg (inv_nonneg.mpr hden.le)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun b _ ↦ abs_varUStatKernel_le_one (hx a) (hx b))))
    (inv_nonneg.mpr hden.le)).trans_eq ?_
  rw [sum_erase_const hn 1, mul_one, inv_mul_cancel₀ hden.ne']

/-- `oracleTest` controls Type I error over `pointMassSet` at any level `0 < α`. -/
theorem oracleTest_valid {n t : ℕ} (hn : 2 ≤ n) {α : ℝ} (hα : 0 < α) :
    ValidTest n t pointMassSet α (oracleTest n t α) := by
  by_cases hα₁ : 1 ≤ α
  · intro π₀ _; exact measureReal_le_one.trans hα₁
  · push Not at hα₁
    have hbdd : BddAbove {q : ℝ | ∃ π₀ ∈ pointMassSet,
        q = quantile (iidMarginalMeasure n t π₀) (hatV n t) α} := by
      refine ⟨1, ?_⟩; rintro q ⟨π₀, _, rfl⟩
      refine csInf_le (quantile_set_nonempty_bddBelow (P := iidMarginalMeasure n t π₀)
        (T := hatV n t) Measurable.of_discrete hα hα₁).2 ?_
      have hsub : {x : Fin n → ℕ | hatV n t x > 1} ⊆ {x | ¬ |hatV n t x| ≤ 1} :=
        fun x hx hle ↦ not_lt.mpr ((le_abs_self _).trans hle) hx
      have hnull : iidMarginalMeasure n t π₀ {x | hatV n t x > 1} = 0 :=
        measure_mono_null hsub (ae_iff.mp (abs_hatV_ae_le_one hn π₀))
      change (iidMarginalMeasure n t π₀).real {x | hatV n t x > 1} ≤ α
      rw [measureReal_def, hnull, ENNReal.toReal_zero]; exact hα.le
    rw [show oracleTest n t α = fun x ↦ decide (hatV n t x > oracleTestThreshold n t α) from rfl,
      oracleTestThreshold_def]; exact quantile_test_valid hα hbdd

end OracleVarianceUStat

/-! ### Exact and Upper Variance Bounds for `hatV` and Minimax Rate of `oracleTest` -/

section OracleVarianceAndRates

private lemma uStat_variance_le_six_div_n {n t : ℕ} (hn : 2 ≤ n) (π : MixingDist)
    (K : ℕ → ℕ → ℝ) (hK : ∀ u v, K u v = K v u) (μ : ℝ)
    (hμ : ∫ u, ∫ v, K u v ∂(marginalMeasure t π) ∂(marginalMeasure t π) = μ) :
    variance (fun x : Fin n → ℕ ↦ ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
        ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, K (x a) (x b)) (iidMarginalMeasure n t π) ≤
      (6 / (n : ℝ)) * ∫ u, ∫ v, (K u v - μ) ^ 2
        ∂(marginalMeasure t π) ∂(marginalMeasure t π) := by
  have hvar := uStat_variance_le t hn π K hK; simp only at hvar; rw [hμ] at hvar
  have hs1 : ∫ u, (∫ v, (K u v - μ) ∂(marginalMeasure t π)) ^ 2 ∂(marginalMeasure t π) ≤
      ∫ u, ∫ v, (K u v - μ) ^ 2 ∂(marginalMeasure t π) ∂(marginalMeasure t π) :=
    integral_mono (integrable_marginalMeasure t π _) (integrable_marginalMeasure t π _)
      fun _ ↦ sq_integral_le_integral_sq (memLp_marginalMeasure t π _ 2)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hcoeff : 2 / ((n : ℝ) * ((n : ℝ) - 1)) ≤ 2 / (n : ℝ) :=
    (div_le_div_iff₀ (by nlinarith) (by linarith)).mpr (by nlinarith)
  exact hvar.trans ((add_le_add (mul_le_mul_of_nonneg_left hs1 (by positivity))
    (mul_le_mul_of_nonneg_right hcoeff
      (integral_nonneg fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _))).trans_eq (by ring))

private lemma integral_varUStatKernel_sub_sq_eq {t : ℕ} (ht : 2 ≤ t) (π : MixingDist) :
    let ν := marginalMeasure t π; let μ := mixingVar π; let m₁ := unitMoment π 1
    ∫ u, ∫ v, (varUStatKernel t u v - μ) ^ 2 ∂ν ∂ν =
      (1 / 2 : ℝ) * variance (fun u ↦ normKrawtchouk 2 u m₁ t) ν +
        (∫ u, normKrawtchouk 1 u m₁ t ^ 2 ∂ν) ^ 2 := by
  intro ν μ m₁; have hi := fun f : ℕ → ℝ ↦ integrable_marginalMeasure t π f
  let A : ℕ → ℝ := fun u ↦ normKrawtchouk 2 u m₁ t - μ
  let K₁ : ℕ → ℝ := fun u ↦ normKrawtchouk 1 u m₁ t
  have hEA : ∫ u, A u ∂ν = 0 := by
    simp only [A]; rw [integral_sub (hi _) (hi _), kravchuk2_expectation_marginal ht π m₁,
      integral_const, probReal_univ, one_smul]; dsimp only [μ]; rw [mixingVar_eq_centeredMoment,
      sub_self]
  have hEK₁ := integral_krawtchouk1_self_eq_zero (Nat.le_of_succ_le ht) π
  have hA2 : ∫ u, A u ^ 2 ∂ν = variance (fun u ↦ normKrawtchouk 2 u m₁ t) ν := by
    rw [variance_eq_integral Measurable.of_discrete.aemeasurable]
    exact integral_congr_ae (ae_of_all _ fun u ↦ by
      dsimp only [A, μ]; rw [kravchuk2_expectation_marginal ht π m₁, mixingVar_eq_centeredMoment])
  let cCross : ℝ := ∫ v, A v * K₁ v ∂ν
  have hinner (u : ℕ) (hu : u ≤ t) : ∫ v, (varUStatKernel t u v - μ) ^ 2 ∂ν = (1 / 4 : ℝ) *
      (A u ^ 2 + ∫ v, A v ^ 2 ∂ν + 4 * K₁ u ^ 2 * ∫ v, K₁ v ^ 2 ∂ν - 4 * cCross * K₁ u) := by
    have hae : (fun v ↦ (varUStatKernel t u v - μ) ^ 2) =ᵐ[ν] fun v ↦
        (1 / 4 : ℝ) * (A u ^ 2 + A v ^ 2 + 4 * K₁ u ^ 2 * K₁ v ^ 2 +
          2 * A u * A v - 4 * K₁ u * A u * K₁ v - 4 * K₁ u * (A v * K₁ v)) := by
      filter_upwards [ae_le_marginalMeasure t π] with v hv
      rw [show varUStatKernel t u v - μ = (A u + A v - 2 * K₁ u * K₁ v) / 2 by
        dsimp only [A, K₁]; linarith [two_mul_varUStatKernel_eq_normKrawtchouk ht hu hv m₁]]; ring
    rw [integral_congr_ae hae, integral_const_mul, integral_sub (hi _) (hi _),
      integral_sub (hi _) (hi _), integral_add (hi _) (hi _), integral_add (hi _) (hi _),
      integral_add (hi _) (hi _), integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul, hEA, hEK₁]
    dsimp only [cCross]; ring
  rw [integral_congr_ae ((ae_le_marginalMeasure t π).mono hinner), integral_const_mul,
    integral_sub (hi _) (hi _), integral_add (hi _) (hi _), integral_add (hi _) (hi _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_mul_const,
    integral_const_mul, hEK₁, hA2]; ring

/-- Exact Hoeffding variance formula for `hatV` under a point-mass null `diracMixing p₀`
(`2 ≤ n`, `2 ≤ t`, eq. `(1603)` of `\label{lemma:variance_ustat}`). -/
theorem variance_hatV_dirac {n t : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t) (p₀ : unitInterval) :
    variance (hatV n t) (iidMarginalMeasure n t (diracMixing p₀)) =
      (muVal (p₀ : ℝ) ^ 2 / ((t : ℝ) * ((t : ℝ) - 1))) *
        (((n : ℝ) - 1 / (t : ℝ)) / (n.choose 2 : ℝ)) := by
  let π := diracMixing p₀; let ν := marginalMeasure t π
  have hi := fun f : ℕ → ℝ ↦ integrable_marginalMeasure t π f
  have hν_bin : ν = ProbabilityTheory.binomial t p₀ := marginalMeasure_dirac t p₀
  have hμ : mixingVar π = 0 := mixingVar_dirac p₀
  have hμ_int : ∫ u, ∫ v, varUStatKernel t u v ∂ν ∂ν = 0 :=
    (integral_varUStatKernel_marginal ht π).trans hμ
  have ht1 : 1 ≤ t := Nat.le_of_succ_le ht
  have ⟨hn2, ht2⟩ : (2 : ℝ) ≤ n ∧ (2 : ℝ) ≤ t := ⟨by exact_mod_cast hn, by exact_mod_cast ht⟩
  have ⟨hn0, hn1, ht0, ht1r⟩ : (n : ℝ) ≠ 0 ∧ (n : ℝ) - 1 ≠ 0 ∧ (t : ℝ) ≠ 0 ∧ (t : ℝ) - 1 ≠ 0 :=
    ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hk2_int : ∫ v, normKrawtchouk 2 v (p₀ : ℝ) t ∂ν = 0 := by
    rw [kravchuk2_expectation_marginal ht π (p₀ : ℝ), centeredMoment_dirac_self p₀ (by omega)]
  have hk1_int : ∫ v, normKrawtchouk 1 v (p₀ : ℝ) t ∂ν = 0 := by
    rw [kravchuk1_expectation_marginal ht1 π (p₀ : ℝ), centeredMoment_dirac_self p₀ zero_lt_one]
  have hg1 (u : ℕ) (hu : u ≤ t) :
      ∫ v, (varUStatKernel t u v - 0) ∂ν = normKrawtchouk 2 u (p₀ : ℝ) t / 2 := by
    have hae : (fun v ↦ varUStatKernel t u v - 0) =ᵐ[ν] fun v ↦ (normKrawtchouk 2 u (p₀ : ℝ) t +
        normKrawtchouk 2 v (p₀ : ℝ) t - 2 * normKrawtchouk 1 u (p₀ : ℝ) t *
          normKrawtchouk 1 v (p₀ : ℝ) t) / 2 := by
      filter_upwards [ae_le_marginalMeasure t π] with v hv
      linarith [two_mul_varUStatKernel_eq_normKrawtchouk ht hu hv (p₀ : ℝ)]
    rw [integral_congr_ae hae, integral_div, integral_sub (hi _) (hi _), integral_add (hi _) (hi _),
      integral_const, probReal_univ, one_smul, integral_const_mul, hk2_int, hk1_int]; ring
  have hs1 : ∫ u, (∫ v, (varUStatKernel t u v - 0) ∂ν) ^ 2 ∂ν =
      muVal (p₀ : ℝ) ^ 2 / (2 * (t : ℝ) * ((t : ℝ) - 1)) := by
    have hvar2 : ∫ u, normKrawtchouk 2 u (p₀ : ℝ) t ^ 2 ∂ν =
        2 * muVal (p₀ : ℝ) ^ 2 / (((t : ℝ) - 1) * (t : ℝ)) := by
      have hv :=
        variance_eq_sub (memLp_marginalMeasure t π (fun u ↦ normKrawtchouk 2 u (p₀ : ℝ) t) 2)
      change variance (fun u ↦ normKrawtchouk 2 u (p₀ : ℝ) t) ν =
        ∫ x, normKrawtchouk 2 x (p₀ : ℝ) t ^ 2 ∂ν - (∫ u, normKrawtchouk 2 u (p₀ : ℝ) t ∂ν) ^ 2
        at hv
      rw [hk2_int, zero_pow two_ne_zero, sub_zero, hν_bin,
        kravchuk2_variance_binomial_self ht p₀] at hv
      rw [hν_bin]; field_simp [ht0, ht1r] at hv ⊢; linarith
    have hae : (fun u ↦ (∫ v, (varUStatKernel t u v - 0) ∂ν) ^ 2) =ᵐ[ν]
        fun u ↦ (1 / 4 : ℝ) * normKrawtchouk 2 u (p₀ : ℝ) t ^ 2 := by
      filter_upwards [ae_le_marginalMeasure t π] with u hu; rw [hg1 u hu]; ring
    rw [integral_congr_ae hae, integral_const_mul, hvar2]; field_simp [ht0, ht1r]; ring
  have hs2 : ∫ u, ∫ v, (varUStatKernel t u v - 0) ^ 2 ∂ν ∂ν =
      muVal (p₀ : ℝ) ^ 2 / ((t : ℝ) * ((t : ℝ) - 1)) + muVal (p₀ : ℝ) ^ 2 / (t : ℝ) ^ 2 := by
    have hs := integral_varUStatKernel_sub_sq_eq ht π; dsimp only at hs
    rw [show (0 : ℝ) = mixingVar π from hμ.symm, hs, show unitMoment π 1 = (p₀ : ℝ) by simp [π],
      marginalMeasure_dirac t p₀, kravchuk2_variance_binomial_self ht p₀,
      kravchuk1_sq_expectation_binomial ht1 p₀ (p₀ : ℝ)]; field_simp [ht0, ht1r]; ring
  have hvar := uStat_variance_eq t hn π (varUStatKernel t) (varUStatKernel_symm t)
  simp only at hvar
  rw [show hatV n t = fun x ↦ ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * ∑ a : Fin n,
      ∑ b ∈ Finset.univ.erase a, varUStatKernel t (x a) (x b) from rfl, hvar, hμ_int, hs1, hs2,
    choose_two_cast n]; field_simp [hn0, hn1, ht0, ht1r]; ring

/-- Uniform point-mass null variance bound `Var(hatV) ≤ 1 / (2 * t^2 * n)` (eq. `(1581)`). -/
theorem variance_hatV_dirac_le {n t : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t) (p₀ : unitInterval) :
    variance (hatV n t) (iidMarginalMeasure n t (diracMixing p₀)) ≤
      1 / (2 * (t : ℝ) ^ 2 * (n : ℝ)) := by
  rw [variance_hatV_dirac hn ht p₀]
  have ⟨hn2, ht2⟩ : (2 : ℝ) ≤ n ∧ (2 : ℝ) ≤ t := ⟨by exact_mod_cast hn, by exact_mod_cast ht⟩
  have ⟨ht0, hn0⟩ : (0 : ℝ) < t ∧ (0 : ℝ) < n := ⟨by linarith, by linarith⟩
  have hmu2 : muVal (p₀ : ℝ) ^ 2 ≤ 1 / 16 := by
    nlinarith [muVal_unit_nonneg p₀, muVal_le_quarter (p₀ : ℝ)]
  have hleft : muVal (p₀ : ℝ) ^ 2 / ((t : ℝ) * ((t : ℝ) - 1)) ≤ 1 / (8 * (t : ℝ) ^ 2) := by
    rw [div_le_div_iff₀ (mul_pos ht0 (by linarith)) (by positivity)]; nlinarith
  have hright_nn : 0 ≤ ((n : ℝ) - 1 / (t : ℝ)) / (n.choose 2 : ℝ) := by
    have : 1 / (t : ℝ) ≤ 1 := (div_le_one ht0).mpr (by linarith)
    rw [choose_two_cast n]; exact div_nonneg (by linarith) (by nlinarith)
  have hright : ((n : ℝ) - 1 / (t : ℝ)) / (n.choose 2 : ℝ) ≤ 4 / (n : ℝ) := by
    rw [choose_two_cast n, div_le_div_iff₀ (by nlinarith) hn0]
    nlinarith [show (0 : ℝ) ≤ 1 / (t : ℝ) by positivity]
  exact (mul_le_mul hleft hright hright_nn (by positivity)).trans_eq (by ring)

private lemma kravchuk2_variance_marginal_le_simple {t : ℕ} (ht : 2 ≤ t) (π : MixingDist) :
    let m₁ := unitMoment π 1
    variance (fun u ↦ normKrawtchouk 2 u m₁ t) (marginalMeasure t π) ≤
      8 * m₁ ^ 2 / (t : ℝ) ^ 2 + (7 / 2 : ℝ) * mixingVar π := by
  intro m₁; have ht2 : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have ⟨ht0, ht1⟩ : (0 : ℝ) < t ∧ 0 < (t : ℝ) - 1 := ⟨by linarith, by linarith⟩
  have hinv_t : 2 / ((t : ℝ) * ((t : ℝ) - 1)) ≤ 4 / (t : ℝ) ^ 2 := by
    rw [div_le_div_iff₀ (mul_pos ht0 ht1) (sq_pos_of_pos ht0)]; nlinarith
  have hbin (q : unitInterval) :
      variance (fun u ↦ normKrawtchouk 2 u m₁ t) (ProbabilityTheory.binomial t q) ≤
        8 * m₁ ^ 2 / (t : ℝ) ^ 2 + (5 / 2 : ℝ) * ((q : ℝ) - m₁) ^ 2 := by
    have hcore : variance (fun u ↦ normKrawtchouk 2 u m₁ t) (ProbabilityTheory.binomial t q) =
        4 * ((q : ℝ) - m₁) ^ 2 * muVal (q : ℝ) / (t : ℝ) +
          2 * muVal (q : ℝ) ^ 2 / ((t : ℝ) * ((t : ℝ) - 1)) := by
      rw [(kravchuk2_variance_binomial_eq ht q m₁).1]
      simp only [muVal_apply]; field_simp [ht0.ne', ht1.ne']; ring
    have hq_sq_le : muVal (q : ℝ) ^ 2 ≤ 2 * m₁ ^ 2 + 2 * ((q : ℝ) - m₁) ^ 2 := by
      have hq_le : muVal (q : ℝ) ≤ (q : ℝ) := by rw [muVal_apply]; nlinarith [q.2.1, q.2.2]
      nlinarith [pow_le_pow_left₀ (muVal_unit_nonneg q) hq_le 2, sq_nonneg (m₁ - ((q : ℝ) - m₁))]
    have hterm1 : 4 * ((q : ℝ) - m₁) ^ 2 * muVal (q : ℝ) / (t : ℝ) ≤ ((q : ℝ) - m₁) ^ 2 / 2 := by
      rw [div_le_div_iff₀ ht0 (by norm_num)]
      nlinarith [muVal_le_quarter (q : ℝ), sq_nonneg ((q : ℝ) - m₁)]
    have h1 : 2 * muVal (q : ℝ) ^ 2 / ((t : ℝ) * ((t : ℝ) - 1)) ≤
        8 * m₁ ^ 2 / (t : ℝ) ^ 2 + 8 * ((q : ℝ) - m₁) ^ 2 / (t : ℝ) ^ 2 :=
      ((mul_le_mul hinv_t hq_sq_le (sq_nonneg _) (by positivity)).trans_eq' (by ring)).trans_eq
        (by ring)
    have h2 : 8 * ((q : ℝ) - m₁) ^ 2 / (t : ℝ) ^ 2 ≤ 2 * ((q : ℝ) - m₁) ^ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos ht0)]
      nlinarith [show 4 ≤ (t : ℝ) ^ 2 by nlinarith, sq_nonneg ((q : ℝ) - m₁)]
    linarith
  have hd4_le : centeredMoment π m₁ 4 ≤ mixingVar π := by
    rw [mixingVar_eq_centeredMoment, centeredMoment_def, centeredMoment_def]
    exact integral_mono (integrable_continuous_mixing π (by fun_prop))
      (integrable_continuous_mixing π (by fun_prop)) fun q ↦ by
        have hm0 := unitMoment_nonneg π 1; have hm1 := unitMoment_le_one π 1
        have hq1 : ((q : ℝ) - m₁) ^ 2 ≤ 1 := by nlinarith [q.2.1, q.2.2]
        nlinarith [sq_nonneg ((q : ℝ) - m₁)]
  have hint_var : Integrable (fun q : unitInterval ↦
      variance (fun u ↦ normKrawtchouk 2 u m₁ t) (ProbabilityTheory.binomial t q))
      (π : Measure unitInterval) :=
    (integrable_congr (ae_of_all _ fun q ↦ (kravchuk2_variance_binomial_eq ht q m₁).1)).mpr
      (by simp_rw [muVal_apply]; exact integrable_continuous_mixing π (by fun_prop))
  have hint_sq : Integrable (fun q : unitInterval ↦ ((q : ℝ) - m₁) ^ 2)
      (π : Measure unitInterval) := integrable_continuous_mixing π (by fun_prop)
  have hmono := integral_mono hint_var (integrable_continuous_mixing π (by fun_prop) :
    Integrable (fun q : unitInterval ↦ 8 * m₁ ^ 2 / (t : ℝ) ^ 2 +
      (5 / 2 : ℝ) * ((q : ℝ) - m₁) ^ 2) _) hbin
  rw [integral_add (integrable_const _) (hint_sq.const_mul _), integral_const, probReal_univ,
    one_smul, integral_const_mul, ← centeredMoment_def, ← mixingVar_eq_centeredMoment] at hmono
  linarith [kravchuk2_variance_marginal_eq ht π m₁, sq_nonneg (centeredMoment π m₁ 2)]

/-- Upper bound on the variance of `hatV` for all `2 ≤ n`, `2 ≤ t`, and any `π : MixingDist`
(generalization of eq. `(1607)` of `\label{lemma:variance_ustat}`). -/
theorem variance_hatV_le {n t : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t) (π : MixingDist) :
    variance (hatV n t) (iidMarginalMeasure n t π) ≤
      36 / (n : ℝ) * ((unitMoment π 1) ^ 2 / (t : ℝ) ^ 2 + mixingVar π ^ 2 + mixingVar π) := by
  have hk1_sq : ∫ u, normKrawtchouk 1 u (unitMoment π 1) t ^ 2 ∂(marginalMeasure t π) ≤
      unitMoment π 1 / (t : ℝ) + mixingVar π := by
    have hint_mu : Integrable (fun q : unitInterval ↦ muVal (q : ℝ)) (π : Measure unitInterval) :=
      by simp_rw [muVal_apply]; exact integrable_continuous_mixing π (by fun_prop)
    have hmu_int : ∫ q : unitInterval, muVal (q : ℝ) ∂(π : Measure unitInterval) ≤
        unitMoment π 1 := by
      rw [unitMoment_def]; simp_rw [pow_one]
      exact integral_mono hint_mu (integrable_continuous_mixing π continuous_subtype_val) fun q ↦ by
        rw [muVal_apply]; nlinarith [q.2.1, q.2.2]
    rw [kravchuk1_sq_expectation_marginal (Nat.le_of_succ_le ht) π (unitMoment π 1),
      ← mixingVar_eq_centeredMoment]
    linarith [div_le_div_of_nonneg_right hmu_int (Nat.cast_nonneg t)]
  have hk1_sq2 : (∫ u, normKrawtchouk 1 u (unitMoment π 1) t ^ 2 ∂(marginalMeasure t π)) ^ 2 ≤
      2 * ((unitMoment π 1) ^ 2 / (t : ℝ) ^ 2) + 2 * mixingVar π ^ 2 := by
    have hsq := pow_le_pow_left₀ (integral_nonneg fun _ ↦ sq_nonneg _) hk1_sq 2
    rw [← div_pow]; nlinarith [sq_nonneg (unitMoment π 1 / (t : ℝ) - mixingVar π)]
  have hs2 : ∫ u, ∫ v, (varUStatKernel t u v - mixingVar π) ^ 2
      ∂(marginalMeasure t π) ∂(marginalMeasure t π) ≤
      6 * ((unitMoment π 1) ^ 2 / (t : ℝ) ^ 2 + mixingVar π ^ 2 + mixingVar π) := by
    have heq := integral_varUStatKernel_sub_sq_eq ht π
    have hk2 := kravchuk2_variance_marginal_le_simple ht π
    dsimp only at heq hk2; rw [mul_div_assoc] at hk2
    linarith [mixingVar_nonneg π, sq_nonneg (mixingVar π)]
  exact (uStat_variance_le_six_div_n hn π (varUStatKernel t) (varUStatKernel_symm t)
    (mixingVar π) (integral_varUStatKernel_marginal ht π)).trans
    ((mul_le_mul_of_nonneg_left hs2 (by positivity)).trans_eq (by ring))

/-- Reflected variance bound for `hatV` replacing `m_1(π)` with `min (m_1(π)) (1 - m_1(π))`. -/
theorem variance_hatV_le_reflect {n t : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t) (π : MixingDist) :
    variance (hatV n t) (iidMarginalMeasure n t π) ≤
      36 / (n : ℝ) * ((min (unitMoment π 1) (1 - unitMoment π 1)) ^ 2 / (t : ℝ) ^ 2 +
        mixingVar π ^ 2 + mixingVar π) := by
  by_cases hm : unitMoment π 1 ≤ 1 - unitMoment π 1
  · rw [min_eq_left hm]; exact variance_hatV_le hn ht π
  · push Not at hm; rw [min_eq_right hm.le]
    have hvar_eq : variance (hatV n t) (iidMarginalMeasure n t (reflectMixing π)) =
        variance (hatV n t) (iidMarginalMeasure n t π) := by
      rw [iidMarginalMeasure_reflectMixing n t π,
        variance_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
      refine variance_congr ?_
      filter_upwards [ae_all_iff.mpr (ae_le_iidMarginalMeasure n t π)] with x hx
      exact hatV_reflect n ht hx
    have hm1_ref : unitMoment (reflectMixing π) 1 = 1 - unitMoment π 1 := by
      rw [unitMoment_def, reflectMixing_coe, integral_map measurable_reflectUnit.aemeasurable
        (by fun_prop : Continuous fun p : unitInterval ↦ (p : ℝ) ^ 1).aestronglyMeasurable]
      simp only [pow_one, reflectUnit_coe]
      rw [integral_sub (integrable_const _) (integrable_continuous_mixing π continuous_subtype_val),
        integral_const, probReal_univ, one_smul, unitMoment_def]; simp_rw [pow_one]
    have hV_ref : mixingVar (reflectMixing π) = mixingVar π := by
      rw [mixingVar_def, reflectMixing_coe, variance_map continuous_subtype_val.aemeasurable
        measurable_reflectUnit.aemeasurable]
      change variance (fun p : unitInterval ↦ (reflectUnit p : ℝ)) (π : Measure unitInterval) =
        mixingVar π
      rw [show (fun p : unitInterval ↦ (reflectUnit p : ℝ)) = fun p : unitInterval ↦ 1 - (p : ℝ)
        from funext reflectUnit_coe, variance_const_sub, mixingVar_def]
      exact continuous_subtype_val.aestronglyMeasurable
    rw [← hvar_eq, ← hm1_ref, ← hV_ref]; exact variance_hatV_le hn ht (reflectMixing π)

/-- Uniform variance bound for `hatV` across all `π : MixingDist` (`2 ≤ n`, `2 ≤ t`). -/
theorem variance_hatV_le_one {n t : ℕ} (hn : 2 ≤ n) (ht : 2 ≤ t) (π : MixingDist) :
    variance (hatV n t) (iidMarginalMeasure n t π) ≤
      36 / (n : ℝ) * (1 / (t : ℝ) ^ 2 + mixingVar π ^ 2 + mixingVar π) := by
  have hm1 : unitMoment π 1 ^ 2 ≤ 1 := by nlinarith [unitMoment_nonneg π 1, unitMoment_le_one π 1]
  exact (variance_hatV_le hn ht π).trans (mul_le_mul_of_nonneg_left
    (by linarith [div_le_div_of_nonneg_right hm1 (sq_nonneg (t : ℝ))]) (by positivity))

/-- Minimax separation upper bound for the conservative oracle test `oracleTest`
(`\label{lemma:rates_oracle_test_ub}`, eq. `(1568)`). -/
theorem rates_oracle_test_ub {α β : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1) (hβ : 0 < β) :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n → ∀ t : ℕ, 2 ≤ t →
      ∀ ε ≥ C * max (1 / Real.sqrt n) (1 / (Real.sqrt t * (n : ℝ) ^ ((1 : ℝ) / 4))),
        ValidTest n t pointMassSet α (oracleTest n t α) ∧
          compositeRisk n t (oracleTest n t α) pointMassSet ε ≤ β := by
  let C : ℝ := max 1 (max (Real.sqrt (4 / Real.sqrt (2 * α))) (Real.sqrt (432 / β)))
  have hC1 : 1 ≤ C := le_max_left _ _; have hC_pos : 0 < C := by linarith
  have hCa : 4 / Real.sqrt (2 * α) ≤ C ^ 2 := (Real.sq_sqrt (by positivity)).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_left _ _).trans (le_max_right _ _)) 2)
  have hCb : 432 / β ≤ C ^ 2 := (Real.sq_sqrt (by positivity)).symm.trans_le
    (pow_le_pow_left₀ (Real.sqrt_nonneg _) ((le_max_right _ _).trans (le_max_right _ _)) 2)
  refine ⟨C, hC_pos, fun n hn t ht ε hε ↦ ⟨oracleTest_valid hn hα₀, ?_⟩⟩
  by_cases hD₁ : {π : MixingDist | ε ≤ w1DistToSet π pointMassSet}.Nonempty
  · have ⟨hn_pos, ht_pos⟩ : (0 : ℝ) < n ∧ (0 : ℝ) < t := ⟨by norm_cast; omega, by norm_cast; omega⟩
    have hε_pos : 0 < ε := lt_of_lt_of_le (by positivity)
      (hε.trans' (mul_le_mul_of_nonneg_left (le_max_left _ _) hC_pos.le))
    have hnt_sq : C ^ 2 / ((t : ℝ) * Real.sqrt n) ≤ ε ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity)
        ((mul_le_mul_of_nonneg_left (le_max_right _ _) hC_pos.le).trans hε) 2
      have hn4 : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt n := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hn_pos.le, Real.sqrt_eq_rpow]; norm_num
      rwa [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt ht_pos.le, hn4, mul_one_div] at hsq
    have hn_sq : C ^ 2 / (n : ℝ) ≤ ε ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity)
        ((mul_le_mul_of_nonneg_left (le_max_left _ _) hC_pos.le).trans hε) 2
      rwa [mul_pow, div_pow, one_pow, Real.sq_sqrt hn_pos.le, mul_one_div] at hsq
    let D₀m := iidMarginalMeasure n t '' pointMassSet
    let D₁m := iidMarginalMeasure n t '' {π : MixingDist | ε ≤ w1DistToSet π pointMassSet}
    have hD₀m : D₀m.Nonempty := ⟨_, ⟨diracMixing 0, mem_pointMassSet_dirac 0, rfl⟩⟩
    let B₀ : ℝ := 1 / (Real.sqrt (2 * α) * (t : ℝ) * Real.sqrt n)
    have hnull_pt : ∀ P ∈ D₀m,
        ∫ x, hatV n t x ∂P + Real.sqrt (variance (hatV n t) P / α) ≤ B₀ := by
      rintro P ⟨_, ⟨p₀, rfl⟩, rfl⟩
      rw [hatV_expectation hn ht (diracMixing p₀), mixingVar_dirac, zero_add]
      refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (by positivity))
      rw [show B₀ ^ 2 = 1 / (2 * α * (t : ℝ) ^ 2 * (n : ℝ)) by dsimp only [B₀]; rw [div_pow,
        one_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hn_pos.le]]
      exact (div_le_div_of_nonneg_right (variance_hatV_dirac_le hn ht p₀) hα₀.le).trans_eq (by ring)
    have hB₀_le : B₀ ≤ ε ^ 2 / 4 := by
      have h3 : (1 / Real.sqrt (2 * α)) / C ^ 2 ≤ 1 / 4 := by
        rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [(div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))).mp hCa]
      have hB₀_eq : B₀ = (1 / Real.sqrt (2 * α)) / C ^ 2 * (C ^ 2 / ((t : ℝ) * Real.sqrt n)) := by
        dsimp only [B₀]; rw [div_mul_div_cancel₀ (pow_ne_zero 2 hC_pos.ne'), div_div, mul_assoc]
      exact (hB₀_eq.trans_le (mul_le_mul_of_nonneg_left hnt_sq (by positivity))).trans
        ((mul_le_mul_of_nonneg_right h3 (sq_nonneg _)).trans_eq (by ring))
    have halt_pt : ∀ P ∈ D₁m,
        ε ^ 2 / 2 ≤ ∫ x, hatV n t x ∂P - Real.sqrt (variance (hatV n t) P / β) := by
      rintro P ⟨π, hπ, rfl⟩
      have hV_ge := sq_le_mixingVar_of_le_w1DistToSet_pointMassSet hε_pos.le hπ
      have hV_le1 : mixingVar π ≤ 1 := mixingVar_eq_centeredMoment π ▸ (le_abs_self _).trans
        (abs_centeredMoment_le_one π (unitMoment_nonneg π 1) (unitMoment_le_one π 1) 2)
      have hV_sq : mixingVar π ^ 2 ≤ mixingVar π := by nlinarith [mixingVar_nonneg π]
      have hC2 : 1 ≤ C ^ 2 := one_le_pow₀ hC1
      have hnt_V : C ^ 2 / ((t : ℝ) ^ 2 * (n : ℝ)) ≤ mixingVar π ^ 2 := by
        have hsq := pow_le_pow_left₀ (by positivity) (hnt_sq.trans hV_ge) 2
        rw [div_pow, mul_pow, Real.sq_sqrt hn_pos.le, sq (C ^ 2)] at hsq
        exact (div_le_div_of_nonneg_right (by nlinarith) (by positivity)).trans hsq
      have ht1 : 36 / (n : ℝ) * (1 / (t : ℝ) ^ 2) ≤ (36 / C ^ 2) * mixingVar π ^ 2 :=
        (mul_le_mul_of_nonneg_left hnt_V (by positivity : 0 ≤ 36 / C ^ 2)).trans_eq'
          (by field_simp [hC_pos.ne'])
      have ht2 : 36 / (n : ℝ) * (2 * mixingVar π) ≤ (72 / C ^ 2) * mixingVar π ^ 2 := by
        have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hn_sq.trans hV_ge)
          (mixingVar_nonneg π)) (by positivity : 0 ≤ 72 / C ^ 2)
        rw [show (72 / C ^ 2) * (C ^ 2 / (n : ℝ) * mixingVar π) =
            36 / (n : ℝ) * (2 * mixingVar π) by
            rw [← mul_assoc, div_mul_div_cancel₀ (pow_ne_zero 2 hC_pos.ne')]; ring,
          ← sq] at h; exact h
      have hvar_V : variance (hatV n t) (iidMarginalMeasure n t π) ≤
          (108 / C ^ 2) * mixingVar π ^ 2 :=
        ((variance_hatV_le_one hn ht π).trans (mul_le_mul_of_nonneg_left
          (by linarith : 1 / (t : ℝ) ^ 2 + mixingVar π ^ 2 + mixingVar π ≤
            1 / (t : ℝ) ^ 2 + 2 * mixingVar π) (by positivity))).trans
          (((add_le_add ht1 ht2).trans_eq' (by ring)).trans_eq (by ring))
      have hcoef : (108 / C ^ 2) / β ≤ 1 / 4 := by
        rw [div_div, div_le_div_iff₀ (mul_pos (sq_pos_of_pos hC_pos) hβ) (by norm_num)]
        linarith [(div_le_iff₀ hβ).mp hCb]
      have hvar_beta : variance (hatV n t) (iidMarginalMeasure n t π) / β ≤
          (mixingVar π / 2) ^ 2 :=
        (div_le_div_of_nonneg_right hvar_V hβ.le).trans (((mul_le_mul_of_nonneg_right hcoef
          (sq_nonneg (mixingVar π))).trans_eq' (by ring)).trans_eq (by ring))
      rw [hatV_expectation hn ht π]
      linarith [(Real.sqrt_le_sqrt hvar_beta).trans_eq
        (Real.sqrt_sq (by linarith [mixingVar_nonneg π]))]
    let S₀ := {u | ∃ P ∈ D₀m, u = ∫ x, hatV n t x ∂P + Real.sqrt (variance (hatV n t) P / α)}
    let S₁ := {r | ∃ P ∈ D₁m, r = ∫ x, hatV n t x ∂P - Real.sqrt (variance (hatV n t) P / β)}
    have hsep : sSup S₀ < sInf S₁ := by
      obtain ⟨P₀, hP₀⟩ := hD₀m; obtain ⟨π₁, hπ₁⟩ := hD₁
      have hs₀ := (csSup_le (⟨_, P₀, hP₀, rfl⟩ : S₀.Nonempty)
        fun _ ⟨P, hP, hr⟩ ↦ hr ▸ hnull_pt P hP).trans hB₀_le
      have hs₁ := le_csInf (⟨_, iidMarginalMeasure n t π₁, ⟨π₁, hπ₁, rfl⟩, rfl⟩ : S₁.Nonempty)
        fun _ ⟨P, hP, hr⟩ ↦ hr ▸ halt_pt P hP
      linarith [sq_pos_of_pos hε_pos]
    have hmd := mean_difference_dominates_std hD₀m (by rintro P ⟨_, _, rfl⟩; infer_instance)
      (by rintro P ⟨_, _, rfl⟩; infer_instance) (Measurable.of_discrete : Measurable (hatV n t))
      (by rintro P ⟨π₀, _, rfl⟩; exact memLp_iidMarginalMeasure n t π₀ _ 2)
      (by rintro P ⟨π, _, rfl⟩; exact memLp_iidMarginalMeasure n t π _ 2)
      hα₀ hα₁ hβ ⟨B₀, by rintro _ ⟨P, hP, rfl⟩; exact hnull_pt P hP⟩
      ⟨ε ^ 2 / 2, by rintro _ ⟨P, hP, rfl⟩; exact halt_pt P hP⟩ hsep
    have hcrit : sSup {q : ℝ | ∃ P ∈ D₀m, q = quantile P (hatV n t) α} =
        oracleTestThreshold n t α := by rw [oracleTestThreshold_def]; congr 1; ext q; simp [D₀m]
    exact compositeRisk_le_of_forall hβ.le fun π hπ ↦ by
      simpa only [oracleTest_def, ← hcrit] using hmd.2 (iidMarginalMeasure n t π) ⟨π, hπ, rfl⟩
  · exact compositeRisk_le_of_forall hβ.le fun π hπ ↦ absurd ⟨π, hπ⟩ hD₁

end OracleVarianceAndRates

/-! ### Denominator Estimator `hatMu`, Permutation Bennett Tail, and `eta_bounds` -/

section DenominatorEstimatorAndEta

/-- Symmetric order-2 U-statistic kernel `h̃(x, y) / 2` estimating `μ_{m_1(π)}` (eq. `(560)`). -/
def muUStatKernel (t x y : ℕ) : ℝ :=
  ((x : ℝ) / (t : ℝ) + (y : ℝ) / (t : ℝ) - 2 * ((x : ℝ) / (t : ℝ)) * ((y : ℝ) / (t : ℝ))) / 2

/-- Unfolding lemma for `muUStatKernel`. -/
theorem muUStatKernel_def (t x y : ℕ) : muUStatKernel t x y =
    ((x : ℝ) / (t : ℝ) + (y : ℝ) / (t : ℝ) - 2 * ((x : ℝ) / (t : ℝ)) * ((y : ℝ) / (t : ℝ))) / 2 :=
  rfl

/-- Symmetry of `muUStatKernel`. -/
theorem muUStatKernel_symm (t x y : ℕ) : muUStatKernel t x y = muUStatKernel t y x := by
  rw [muUStatKernel_def, muUStatKernel_def]; ring

/-- Bounds `0 ≤ muUStatKernel t x y ≤ 1 / 2` whenever `x, y ≤ t`. -/
theorem muUStatKernel_nonneg_le_half {t x y : ℕ} (hx : x ≤ t) (hy : y ≤ t) :
    0 ≤ muUStatKernel t x y ∧ muUStatKernel t x y ≤ 1 / 2 := by
  have ⟨hx0, hy0⟩ : 0 ≤ (x : ℝ) / t ∧ 0 ≤ (y : ℝ) / t := ⟨by positivity, by positivity⟩
  have hx1 : (x : ℝ) / t ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hx) (Nat.cast_nonneg t)
  have hy1 : (y : ℝ) / t ≤ 1 := div_le_one_of_le₀ (by exact_mod_cast hy) (Nat.cast_nonneg t)
  rw [muUStatKernel_def]; exact ⟨by nlinarith,
    by nlinarith [mul_nonneg hx0 hy0, mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy1)]⟩

/-- Reflection invariance of `muUStatKernel` for `1 ≤ t` and `x, y ≤ t`. -/
theorem muUStatKernel_reflect {t x y : ℕ} (ht : 1 ≤ t) (hx : x ≤ t) (hy : y ≤ t) :
    muUStatKernel t (t - x) (t - y) = muUStatKernel t x y := by
  have ht0 : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < t).ne'
  rw [muUStatKernel_def, muUStatKernel_def, refl_div_t ht0 hx, refl_div_t ht0 hy]; ring

/-- Unbiased denominator U-statistic `hatMu` estimating `muVal (unitMoment π 1)` (eq. `(560)`). -/
def hatMu (n t : ℕ) (x : Fin n → ℕ) : ℝ :=
  ((n : ℝ) * ((n : ℝ) - 1))⁻¹ * ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, muUStatKernel t (x a) (x b)

/-- Unfolding lemma for `hatMu`. -/
theorem hatMu_def (n t : ℕ) (x : Fin n → ℕ) : hatMu n t x = ((n : ℝ) * ((n : ℝ) - 1))⁻¹ *
    ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, muUStatKernel t (x a) (x b) := rfl

/-- Nonnegativity of `hatMu` when `2 ≤ n` and `∀ i, x i ≤ t`. -/
theorem hatMu_nonneg {n t : ℕ} (hn : 2 ≤ n) {x : Fin n → ℕ} (hx : ∀ i, x i ≤ t) :
    0 ≤ hatMu n t x := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  rw [hatMu_def]; exact mul_nonneg (inv_nonneg.mpr (by nlinarith)) (Finset.sum_nonneg fun a _ ↦
    Finset.sum_nonneg fun b _ ↦ (muUStatKernel_nonneg_le_half (hx a) (hx b)).1)

/-- Uniform upper bound `hatMu n t x ≤ 1 / 2` when `2 ≤ n` and `∀ i, x i ≤ t`. -/
theorem hatMu_le_half {n t : ℕ} (hn : 2 ≤ n) {x : Fin n → ℕ} (hx : ∀ i, x i ≤ t) :
    hatMu n t x ≤ 1 / 2 := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hden : 0 < (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
  rw [hatMu_def]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦
    (muUStatKernel_nonneg_le_half (hx a) (hx b)).2) (inv_nonneg.mpr hden.le)).trans_eq ?_
  rw [sum_erase_const hn (1 / 2), ← mul_assoc, inv_mul_cancel₀ hden.ne', one_mul]

/-- Reflection invariance of `hatMu` for `1 ≤ t` when `∀ i, x i ≤ t`. -/
theorem hatMu_reflect (n : ℕ) {t : ℕ} (ht : 1 ≤ t) {x : Fin n → ℕ} (hx : ∀ i, x i ≤ t) :
    hatMu n t (fun i ↦ t - x i) = hatMu n t x := by
  rw [hatMu_def, hatMu_def]; exact congrArg _ (Finset.sum_congr rfl fun a _ ↦
    Finset.sum_congr rfl fun b _ ↦ muUStatKernel_reflect ht (hx a) (hx b))

private lemma integral_muUStatKernel_marginal {t : ℕ} (ht : 1 ≤ t) (π : MixingDist) :
    ∫ u, ∫ v, muUStatKernel t u v ∂(marginalMeasure t π) ∂(marginalMeasure t π) =
      muVal (unitMoment π 1) := by
  let ν := marginalMeasure t π; let m₁ := unitMoment π 1
  have hi := fun f : ℕ → ℝ ↦ integrable_marginalMeasure t π f
  have hk0 : ∫ x, normKrawtchouk 1 x 0 t ∂ν = m₁ := by
    dsimp only [m₁]; rw [kravchuk1_expectation_marginal ht π 0, centeredMoment_def, unitMoment_def]
    simp_rw [sub_zero]
  have hinner (u : ℕ) (hu : u ≤ t) : ∫ v, muUStatKernel t u v ∂ν =
      (normKrawtchouk 1 u 0 t + m₁ - 2 * normKrawtchouk 1 u 0 t * m₁) / 2 := by
    have hae : (fun v ↦ muUStatKernel t u v) =ᵐ[ν] fun v ↦ (normKrawtchouk 1 u 0 t +
        normKrawtchouk 1 v 0 t - 2 * normKrawtchouk 1 u 0 t * normKrawtchouk 1 v 0 t) / 2 := by
      filter_upwards [ae_le_marginalMeasure t π] with v hv
      rw [muUStatKernel_def, normKrawtchouk_one ht hu 0, normKrawtchouk_one ht hv 0]; ring
    rw [integral_congr_ae hae, integral_div, integral_sub (hi _) (hi _), integral_add (hi _) (hi _),
      integral_const, probReal_univ, one_smul, integral_const_mul, hk0]
  rw [integral_congr_ae ((ae_le_marginalMeasure t π).mono hinner), integral_div,
    integral_sub (hi _) (hi _), integral_add (hi _) (hi _), integral_const, probReal_univ,
    one_smul, integral_mul_const, integral_const_mul, hk0, muVal_apply]; ring

/-- `hatMu` is an unbiased estimator of `muVal (unitMoment π 1)` for `2 ≤ n` and `1 ≤ t`. -/
theorem hatMu_expectation {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) (π : MixingDist) :
    ∫ x, hatMu n t x ∂(iidMarginalMeasure n t π) = muVal (unitMoment π 1) := by
  simp_rw [hatMu_def]
  rw [uStat_expectation t hn π (muUStatKernel t), integral_muUStatKernel_marginal ht π]

private lemma integral_muUStatKernel_sub_sq_le {t : ℕ} (ht : 1 ≤ t) (π : MixingDist) :
    let ν := marginalMeasure t π; let μ := muVal (unitMoment π 1)
    ∫ u, ∫ v, (muUStatKernel t u v - μ) ^ 2 ∂ν ∂ν ≤ (1 / 2 : ℝ) * μ := by
  intro ν μ; have hi := fun f : ℕ → ℝ ↦ integrable_marginalMeasure t π f
  have hlin (f : ℕ → ℝ) : ∫ x, (1 / 2 : ℝ) * f x - 2 * μ * f x + μ ^ 2 ∂ν =
      (1 / 2 - 2 * μ) * ∫ x, f x ∂ν + μ ^ 2 := by
    rw [integral_add (hi _) (hi _), integral_sub (hi _) (hi _), integral_const_mul,
      integral_const_mul, integral_const, probReal_univ, one_smul]; ring
  have hinner (u : ℕ) (hu : u ≤ t) : ∫ v, (muUStatKernel t u v - μ) ^ 2 ∂ν ≤
      (1 / 2 - 2 * μ) * ∫ v, muUStatKernel t u v ∂ν + μ ^ 2 := by
    have hae : (fun v ↦ (muUStatKernel t u v - μ) ^ 2) ≤ᵐ[ν] fun v ↦
        (1 / 2 : ℝ) * muUStatKernel t u v - 2 * μ * muUStatKernel t u v + μ ^ 2 := by
      filter_upwards [ae_le_marginalMeasure t π] with v hv
      have hb := muUStatKernel_nonneg_le_half hu hv; nlinarith [hb.1, hb.2]
    exact (integral_mono_ae (hi _) (hi _) hae).trans_eq (hlin _)
  refine (integral_mono_ae (hi _) (hi _) ((ae_le_marginalMeasure t π).mono hinner)).trans ?_
  rw [integral_add (hi _) (hi _), integral_const_mul, integral_const, probReal_univ, one_smul,
    integral_muUStatKernel_marginal ht π]; nlinarith [sq_nonneg μ]

/-- Variance bound `Var(hatMu) ≤ 3 * muVal (unitMoment π 1) / n` for `2 ≤ n`, `1 ≤ t`. -/
theorem hatMu_variance_le {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) (π : MixingDist) :
    variance (hatMu n t) (iidMarginalMeasure n t π) ≤ 3 * muVal (unitMoment π 1) / (n : ℝ) :=
  (uStat_variance_le_six_div_n hn π (muUStatKernel t) (muUStatKernel_symm t)
    (muVal (unitMoment π 1)) (integral_muUStatKernel_marginal ht π)).trans
    ((mul_le_mul_of_nonneg_left (integral_muUStatKernel_sub_sq_le ht π) (by positivity)).trans_eq
      (by ring))

private def pairFst {n : ℕ} (r : Fin (n / 2)) : Fin n := ⟨2 * r.1, by have := r.2; omega⟩
private def pairSnd {n : ℕ} (r : Fin (n / 2)) : Fin n := ⟨2 * r.1 + 1, by have := r.2; omega⟩

private lemma pairFst_ne_pairSnd {n : ℕ} (r : Fin (n / 2)) : pairFst r ≠ pairSnd r := fun h ↦ by
  have := congrArg Fin.val h; simp [pairFst, pairSnd] at this

private lemma sum_perm_pair {n : ℕ} (hn : 2 ≤ n) {i₁ i₂ : Fin n} (hi : i₁ ≠ i₂)
    (f : Fin n → Fin n → ℝ) : ∑ p : Equiv.Perm (Fin n), f (p i₁) (p i₂) =
      ((n.factorial : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, f a b := by
  let S (a b : Fin n) : Finset (Equiv.Perm (Fin n)) :=
    Finset.univ.filter fun p ↦ p i₁ = a ∧ p i₂ = b
  have hcard_eq : ∀ a b a' b' : Fin n, a ≠ b → a' ≠ b' → (S a b).card = (S a' b').card := by
    intro a b a' b' hab ha'b'
    let r₁ := Equiv.swap a a'; let r := Equiv.swap (r₁ b) b' * r₁
    have hne1 : r₁ b ≠ a' := fun h ↦
      hab (r₁.injective (h.trans (Equiv.swap_apply_left a a').symm)).symm
    have hra : r a = a' := by
      dsimp only [r]; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
      exact Equiv.swap_apply_of_ne_of_ne hne1.symm ha'b'
    have hrb : r b = b' := by dsimp only [r]; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    refine Finset.card_bij (fun p _ ↦ r * p) (fun p hp ↦ ?_)
      (fun _ _ _ _ h ↦ mul_right_injective r h) (fun p' hp' ↦ ?_)
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨by rw [Equiv.Perm.mul_apply, hp.1, hra], by rw [Equiv.Perm.mul_apply, hp.2, hrb]⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hp'
      exact ⟨r⁻¹ * p', Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by simp [hp'.1, ← hra], by simp [hp'.2, ← hrb]⟩, mul_inv_cancel_left r p'⟩
  have hdecomp (g : Fin n → Fin n → ℝ) : ∑ p : Equiv.Perm (Fin n), g (p i₁) (p i₂) =
      ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, ((S a b).card : ℝ) * g a b := by
    have hid (p : Equiv.Perm (Fin n)) : g (p i₁) (p i₂) =
        ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, if p i₁ = a ∧ p i₂ = b then g a b else 0 := by
      rw [Finset.sum_eq_single (p i₁) (fun _ _ ha ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [ha.symm])
        (fun hm ↦ absurd (Finset.mem_univ _) hm), Finset.sum_eq_single (p i₂)
        (fun _ _ hb ↦ by simp [hb.symm]) (fun hm ↦ absurd
          (Finset.mem_erase.mpr ⟨p.injective.ne hi.symm, Finset.mem_univ _⟩) hm)]; simp
    simp_rw [hid]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  let a₀ : Fin n := ⟨0, by omega⟩; let b₀ : Fin n := ⟨1, by omega⟩
  have hconst (a : Fin n) {b : Fin n} (hb : b ∈ Finset.univ.erase a) :
      ((S a b).card : ℝ) = ((S a₀ b₀).card : ℝ) := by
    exact_mod_cast hcard_eq a b a₀ b₀ (Finset.mem_erase.mp hb).1.symm (by simp [a₀, b₀])
  have hval : ((S a₀ b₀).card : ℝ) * ((n : ℝ) * ((n : ℝ) - 1)) = (n.factorial : ℝ) := by
    rw [← (sum_erase_const hn 1).trans (mul_one _), Finset.mul_sum]
    have heq : ∑ a : Fin n, ((S a₀ b₀).card : ℝ) * ∑ _ ∈ Finset.univ.erase a, (1 : ℝ) =
        ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, ((S a b).card : ℝ) * 1 :=
      Finset.sum_congr rfl fun a _ ↦ by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b hb ↦ by rw [hconst a hb]
    rw [heq, ← hdecomp (fun _ _ ↦ 1), Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hS : ((S a₀ b₀).card : ℝ) = (n.factorial : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) :=
    eq_div_of_mul_eq (by nlinarith) hval
  rw [hdecomp f, Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b hb ↦ by
    rw [hconst a hb, hS]]; simp_rw [← Finset.mul_sum]

private lemma hatMu_sub_eq_perm_avg {n t : ℕ} (hn : 2 ≤ n) (c : ℝ) (x : Fin n → ℕ) :
    let k := n / 2
    hatMu n t x - c = (n.factorial : ℝ)⁻¹ * ∑ p : Equiv.Perm (Fin n), (k : ℝ)⁻¹ *
      ∑ r : Fin k, (muUStatKernel t (x (p (pairFst r))) (x (p (pairSnd r))) - c) := by
  intro k; have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have ⟨hn0, hn1⟩ : (n : ℝ) ≠ 0 ∧ (n : ℝ) - 1 ≠ 0 := ⟨by linarith, by linarith⟩
  have hterm (r : Fin k) : ∑ p : Equiv.Perm (Fin n),
        (muUStatKernel t (x (p (pairFst r))) (x (p (pairSnd r))) - c) =
      ((n.factorial : ℝ) / ((n : ℝ) * ((n : ℝ) - 1))) *
        ∑ a : Fin n, ∑ b ∈ Finset.univ.erase a, (muUStatKernel t (x a) (x b) - c) :=
    sum_perm_pair hn (pairFst_ne_pairSnd r) fun a b ↦ muUStatKernel t (x a) (x b) - c
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_sub_distrib, sum_erase_const hn c, hatMu_def]
  field_simp [hk_pos.ne', hfac_pos.ne', hn0, hn1]

private lemma iIndepFun_disjoint_pairs {n t : ℕ} (π : MixingDist) (p : Equiv.Perm (Fin n)) :
    let k := n / 2; let P := iidMarginalMeasure n t π
    let Z : Fin k → (Fin n → ℕ) → ℕ × ℕ := fun r x ↦ (x (p (pairFst r)), x (p (pairSnd r)))
    iIndepFun Z P ∧
      ∀ r : Fin k, P.map (Z r) = (marginalMeasure t π).prod (marginalMeasure t π) := by
  intro k P Z; let ν := marginalMeasure t π; let μp : Measure (ℕ × ℕ) := ν.prod ν
  let i1 (r : Fin k) : Fin n := p (pairFst r); let i2 (r : Fin k) : Fin n := p (pairSnd r)
  have hi1_inj : Function.Injective i1 := fun _ _ h ↦ Fin.ext <| by
    have := p.injective h; simp only [pairFst, Fin.ext_iff] at this; omega
  have hi2_inj : Function.Injective i2 := fun _ _ h ↦ Fin.ext <| by
    have := p.injective h; simp only [pairSnd, Fin.ext_iff] at this; omega
  have hdisj : ∀ r₁ r₂ : Fin k, i1 r₁ ≠ i2 r₂ := fun _ _ h ↦ by
    have := p.injective h; simp only [pairFst, pairSnd, Fin.ext_iff] at this; omega
  have hmap_all : P.map (fun x r ↦ Z r x) = Measure.pi (fun _ : Fin k ↦ μp) := by
    refine Measure.ext_of_singleton fun w ↦ ?_
    let A : Fin n → Set ℕ := fun i ↦ ⋂ r : Fin k,
      (if i1 r = i then {(w r).1} else Set.univ) ∩ (if i2 r = i then {(w r).2} else Set.univ)
    have hpre : (fun x r ↦ Z r x) ⁻¹' {w} = Set.univ.pi A := by
      ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ_pi, A,
        Set.mem_iInter, Set.mem_inter_iff]
      refine ⟨fun hx i r ↦ ⟨?_, ?_⟩, fun hx ↦ funext fun r ↦ ?_⟩
      · split_ifs with h; exacts [Set.mem_singleton_iff.mpr (h ▸ congrArg Prod.fst (congrFun hx r)),
          trivial]
      · split_ifs with h; exacts [Set.mem_singleton_iff.mpr (h ▸ congrArg Prod.snd (congrFun hx r)),
          trivial]
      · have h1 := (hx (i1 r) r).1; have h2 := (hx (i2 r) r).2
        simp only [↓reduceIte, Set.mem_singleton_iff] at h1 h2; exact Prod.ext h1 h2
    rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton w), hpre,
      show P = Measure.pi (fun _ : Fin n ↦ ν) from iidMarginalMeasure_def n t π,
      Measure.pi_pi, Measure.pi_singleton]
    have hdisj_im : Disjoint (Finset.univ.image i1) (Finset.univ.image i2) :=
      Finset.disjoint_left.mpr fun i h1 h2 ↦ by
        obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp h1
        obtain ⟨r₂, _, hr₂⟩ := Finset.mem_image.mp h2; exact hdisj r₁ r₂ hr₂.symm
    have hA1 (r : Fin k) : A (i1 r) = {(w r).1} := by
      ext y; simp only [A, Set.mem_iInter, Set.mem_inter_iff, Set.mem_singleton_iff]
      refine ⟨fun hy ↦ by simpa using (hy r).1, fun h r' ↦ ⟨?_, ?_⟩⟩
      · split_ifs with hi; exacts [by simp [hi1_inj hi, h], trivial]
      · split_ifs with hi; exacts [absurd hi.symm (hdisj r r'), trivial]
    have hA2 (r : Fin k) : A (i2 r) = {(w r).2} := by
      ext y; simp only [A, Set.mem_iInter, Set.mem_inter_iff, Set.mem_singleton_iff]
      refine ⟨fun hy ↦ by simpa using (hy r).2, fun h r' ↦ ⟨?_, ?_⟩⟩
      · split_ifs with hi; exacts [absurd hi (hdisj r' r), trivial]
      · split_ifs with hi; exacts [by simp [hi2_inj hi, h], trivial]
    have hpc : ∏ i ∈ (Finset.univ.image i1 ∪ Finset.univ.image i2)ᶜ, ν (A i) = 1 :=
      Finset.prod_eq_one fun i hi ↦ by
        rw [Finset.mem_compl, Finset.mem_union, not_or] at hi
        have h1 (r : Fin k) : i1 r ≠ i := fun h ↦ hi.1 (Finset.mem_image.mpr ⟨r, mem_univ r, h⟩)
        have h2 (r : Fin k) : i2 r ≠ i := fun h ↦ hi.2 (Finset.mem_image.mpr ⟨r, mem_univ r, h⟩)
        rw [show A i = Set.univ from by simp [A, h1, h2], measure_univ]
    rw [← Finset.prod_mul_prod_compl (Finset.univ.image i1 ∪ Finset.univ.image i2),
      Finset.prod_union hdisj_im, Finset.prod_image (fun _ _ _ _ h ↦ hi1_inj h),
      Finset.prod_image (fun _ _ _ _ h ↦ hi2_inj h)]
    simp_rw [hA1, hA2]; rw [hpc, mul_one, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun r _ ↦ by
      rw [show ({w r} : Set (ℕ × ℕ)) = {(w r).1} ×ˢ {(w r).2} by ext q; simp [Prod.ext_iff],
        Measure.prod_prod]
  have hZ_law (r : Fin k) : P.map (Z r) = μp := by
    rw [show Z r = Function.eval r ∘ (fun x s ↦ Z s x) from rfl,
      ← Measure.map_map (measurable_pi_apply r) Measurable.of_discrete, hmap_all,
      (measurePreserving_eval (fun _ : Fin k ↦ μp) r).map_eq]
  exact ⟨(iIndepFun_iff_map_fun_eq_pi_map (fun _ ↦ Measurable.of_discrete.aemeasurable)).mpr
    (hmap_all.trans (by congr 1; funext r; exact (hZ_law r).symm)), hZ_law⟩

private lemma integrable_prod_marginal (t : ℕ) (π : MixingDist) (f : ℕ → ℕ → ℝ) :
    Integrable (fun q : ℕ × ℕ ↦ f q.1 q.2) ((marginalMeasure t π).prod (marginalMeasure t π)) := by
  let ν := marginalMeasure t π
  refine Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
    (∑ q ∈ (Finset.Iic t) ×ˢ (Finset.Iic t), |f q.1 q.2|) ?_
  have ha := ae_iff.mp (ae_le_marginalMeasure t π)
  have hprod : ∀ᵐ q : ℕ × ℕ ∂(ν.prod ν), q.1 ≤ t ∧ q.2 ≤ t := by
    rw [ae_iff, show {q : ℕ × ℕ | ¬ (q.1 ≤ t ∧ q.2 ≤ t)} =
      ({m | ¬ m ≤ t} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {m | ¬ m ≤ t}) by
        ext q; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_univ,
          and_true, true_and, not_and]; tauto]
    exact measure_union_null (by rw [Measure.prod_prod, ha, zero_mul])
      (by rw [Measure.prod_prod, ha, mul_zero])
  filter_upwards [hprod] with q ⟨hq1, hq2⟩
  exact (Real.norm_eq_abs _).le.trans (Finset.single_le_sum (f := fun r : ℕ × ℕ ↦ |f r.1 r.2|)
    (fun _ _ ↦ abs_nonneg _) (Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr hq1,
      Finset.mem_Iic.mpr hq2⟩))

private lemma hatMu_one_sided_tail {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) (π : MixingDist)
    {δ sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) (hμ_pos : 0 < muVal (unitMoment π 1)) (hδ : 0 ≤ δ) :
    (iidMarginalMeasure n t π).real {x | δ ≤ sgn * (hatMu n t x - muVal (unitMoment π 1))} ≤
      Real.exp (-(1 / 3 : ℝ) * (n : ℝ) * δ ^ 2 / (muVal (unitMoment π 1) + δ)) := by
  let P := iidMarginalMeasure n t π; let ν := marginalMeasure t π
  let μ₀ := muVal (unitMoment π 1); let k := n / 2
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn_le_3k : (n : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * k)
  let g : ℕ → ℕ → ℝ := fun u v ↦ sgn * (muUStatKernel t u v - μ₀)
  have hi := fun f : ℕ → ℝ ↦ integrable_marginalMeasure t π f
  have hint (h : (Fin n → ℕ) → ℝ) := (memLp_iidMarginalMeasure n t π h 1).integrable le_rfl
  have hg_int : ∫ u, ∫ v, g u v ∂ν ∂ν = 0 := by
    simp_rw [show ∀ u, ∫ v, g u v ∂ν = sgn * ((∫ v, muUStatKernel t u v ∂ν) - μ₀) from fun u ↦ by
      dsimp only [g]; rw [integral_const_mul, integral_sub (hi _) (hi _), integral_const,
        probReal_univ, one_smul]]
    rw [integral_const_mul, integral_sub (hi _) (hi _), integral_const, probReal_univ, one_smul,
      integral_muUStatKernel_marginal ht π, sub_self, mul_zero]
  have hg_sq : ∫ u, ∫ v, g u v ^ 2 ∂ν ∂ν ≤ (1 / 2 : ℝ) * μ₀ := by
    have hsgn2 : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
    simp_rw [show ∀ u v, g u v ^ 2 = (muUStatKernel t u v - μ₀) ^ 2 from fun u v ↦ by
      simp [g, mul_pow, hsgn2]]
    exact integral_muUStatKernel_sub_sq_le ht π
  let v₀ : ℝ := (k : ℝ) * ((1 / 2 : ℝ) * μ₀); let b : ℝ := 1 / 2
  let u : ℝ := b * ((k : ℝ) * δ) / v₀; let τ : ℝ := (k : ℝ) * (Real.log (1 + u) / b)
  have ⟨hv₀_pos, hb_pos, hu_nn⟩ : 0 < v₀ ∧ 0 < b ∧ 0 ≤ u :=
    ⟨by positivity, by positivity, by positivity⟩
  have hτ_nn : 0 ≤ τ := mul_nonneg hk_pos.le (div_nonneg (Real.log_nonneg (by linarith)) hb_pos.le)
  let Z : (Fin n → ℕ) → ℝ := fun x ↦ sgn * (hatMu n t x - μ₀)
  let W : Equiv.Perm (Fin n) → (Fin n → ℕ) → ℝ :=
    fun p x ↦ (k : ℝ)⁻¹ * ∑ r : Fin k, g (x (p (pairFst r))) (x (p (pairSnd r)))
  have hW_mgf (p : Equiv.Perm (Fin n)) :
      mgf (W p) P τ ≤ Real.exp ((v₀ / b ^ 2) * bennettPhi ((τ / (k : ℝ)) * b)) := by
    let Y : Fin k → (Fin n → ℕ) → ℝ := fun r x ↦ g (x (p (pairFst r))) (x (p (pairSnd r)))
    have hpair := iIndepFun_disjoint_pairs (t := t) π p
    have hm (f : ℕ → ℕ → ℝ) (r : Fin k) : ∫ x, f (x (p (pairFst r))) (x (p (pairSnd r))) ∂P =
        ∫ q : ℕ × ℕ, f q.1 q.2 ∂(ν.prod ν) := by
      rw [← hpair.2 r, integral_map Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aestronglyMeasurable]
    have hY_mean (r : Fin k) (_ : r ∈ Finset.univ) : P[Y r] = 0 := by
      change ∫ x, Y r x ∂P = 0
      rw [hm g r, integral_prod _ (integrable_prod_marginal t π g), hg_int]
    have hY_bd (r : Fin k) (_ : r ∈ Finset.univ) : ∀ᵐ x ∂P, Y r x ≤ b := by
      filter_upwards [ae_all_iff.mpr (ae_le_iidMarginalMeasure n t π)] with x hx
      have hker := muUStatKernel_nonneg_le_half (hx (p (pairFst r))) (hx (p (pairSnd r)))
      have h1 : |sgn| = 1 := by rcases hsgn with rfl | rfl <;> norm_num
      have h2 : |muUStatKernel t (x (p (pairFst r))) (x (p (pairSnd r))) - μ₀| ≤ 1 / 2 :=
        abs_le.mpr ⟨by linarith [hker.1, muVal_le_quarter (unitMoment π 1)], by
          linarith [hker.2, hμ_pos]⟩
      exact (le_abs_self _).trans (by
        rw [show Y r x = sgn * (muUStatKernel t (x (p (pairFst r))) (x (p (pairSnd r))) - μ₀) from
          rfl, abs_mul, h1, one_mul]; exact h2)
    have hY_sq (r : Fin k) : ∫ x, Y r x ^ 2 ∂P ≤ (1 / 2 : ℝ) * μ₀ := by
      dsimp only [Y]; rw [hm (fun u v ↦ g u v ^ 2) r,
        integral_prod _ (integrable_prod_marginal t π fun u v ↦ g u v ^ 2)]; exact hg_sq
    have hY_indep := hpair.1.comp (fun _ q ↦ g q.1 q.2) (fun _ ↦ Measurable.of_discrete)
    rw [show mgf (W p) P τ = mgf (fun x ↦ ∑ r : Fin k, Y r x) P (τ / (k : ℝ)) by
      simp only [mgf, W, Y]; congr 1; ext x; congr 1; field_simp [hk_pos.ne']]
    exact (hY_indep.mgf_sum_le_exp_bennettPhi (fun r _ ↦ memLp_iidMarginalMeasure n t π (Y r) 2)
      hY_mean hY_bd hb_pos (div_nonneg hτ_nn hk_pos.le)).trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        ((Finset.sum_le_sum fun r _ ↦ hY_sq r).trans_eq (by simp [v₀])) (sq_nonneg b))
        (bennettPhi_nonneg _)))
  have hZ_mgf : mgf Z P τ ≤ Real.exp ((v₀ / b ^ 2) * bennettPhi ((τ / (k : ℝ)) * b)) := by
    have hfac_ne : (n.factorial : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.factorial_pos n)).ne'
    have hpt (x : Fin n → ℕ) : Real.exp (τ * Z x) ≤
        (n.factorial : ℝ)⁻¹ * ∑ p : Equiv.Perm (Fin n), Real.exp (τ * W p x) := by
      have hj := convexOn_exp.map_sum_le (fun _ _ ↦ by positivity) (by simp [Fintype.card_perm,
        mul_inv_cancel₀ hfac_ne] : ∑ _ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
          (n.factorial : ℝ)⁻¹ = 1) (fun p _ ↦ Set.mem_univ (τ * W p x))
      have hZ_perm : Z x = (n.factorial : ℝ)⁻¹ * ∑ p : Equiv.Perm (Fin n), W p x := by
        dsimp only [Z, W, g]; rw [hatMu_sub_eq_perm_avg hn μ₀ x, mul_left_comm, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun p _ ↦ by rw [mul_left_comm, Finset.mul_sum]
      simp only [smul_eq_mul, ← Finset.mul_sum] at hj
      rwa [show (n.factorial : ℝ)⁻¹ * (τ * ∑ p : Equiv.Perm (Fin n), W p x) = τ * Z x by
        rw [hZ_perm]; ring] at hj
    calc mgf Z P τ
        ≤ ∫ x, ((n.factorial : ℝ)⁻¹ * ∑ p : Equiv.Perm (Fin n), Real.exp (τ * W p x)) ∂P :=
          integral_mono (hint _) (hint _) hpt
      _ = (n.factorial : ℝ)⁻¹ * ∑ p : Equiv.Perm (Fin n), mgf (W p) P τ := by
          rw [integral_const_mul, integral_finsetSum Finset.univ fun _ _ ↦ hint _]; rfl
      _ ≤ (n.factorial : ℝ)⁻¹ * ∑ _p : Equiv.Perm (Fin n),
            Real.exp ((v₀ / b ^ 2) * bennettPhi ((τ / (k : ℝ)) * b)) := by
          gcongr with p _; exact hW_mgf p
      _ = Real.exp ((v₀ / b ^ 2) * bennettPhi ((τ / (k : ℝ)) * b)) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
          rw [← mul_assoc, inv_mul_cancel₀ hfac_ne, one_mul]
  have hrate_eq : -τ * δ + (v₀ / b ^ 2) * bennettPhi ((τ / (k : ℝ)) * b) =
      -(v₀ / b ^ 2) * bennettRate u := by
    have htb : (τ / (k : ℝ)) * b = Real.log (1 + u) := by
      dsimp only [τ]; field_simp [hk_pos.ne', hb_pos.ne']
    have htd : τ * δ = (v₀ / b ^ 2) * (Real.log (1 + u) * u) := by
      dsimp only [τ, u]; field_simp [hb_pos.ne', hv₀_pos.ne']
    rw [htb, neg_mul, htd, ← mul_sub_bennettPhi_log_one_add (u := u) (by linarith)]; ring
  have hfin : Real.exp (-((k : ℝ) * δ) ^ 2 / (2 * (v₀ + b * ((k : ℝ) * δ) / 3))) ≤
      Real.exp (-(1 / 3 : ℝ) * (n : ℝ) * δ ^ 2 / (μ₀ + δ)) := by
    refine Real.exp_le_exp.mpr ?_
    have hsub1 : (k : ℝ) * (μ₀ + δ / 3) = 2 * (v₀ + b * ((k : ℝ) * δ) / 3) := by
      dsimp only [v₀, b]; ring
    rw [neg_div, show -(1 / 3 : ℝ) * (n : ℝ) * δ ^ 2 / (μ₀ + δ) =
        -((1 / 3 : ℝ) * (n : ℝ) * δ ^ 2 / (μ₀ + δ)) by ring,
      neg_le_neg_iff, ← hsub1, div_le_div_iff₀ (by positivity) (by positivity)]
    have h23 : (1 / 3 : ℝ) * (n : ℝ) * δ ^ 2 * ((k : ℝ) * (μ₀ + δ / 3)) ≤
        (k : ℝ) * δ ^ 2 * ((k : ℝ) * (μ₀ + δ)) :=
      mul_le_mul (by gcongr; linarith) (by gcongr; linarith) (by positivity) (by positivity)
    nlinarith [show ((k : ℝ) * δ) ^ 2 * (μ₀ + δ) = (k : ℝ) * δ ^ 2 * ((k : ℝ) * (μ₀ + δ)) by ring]
  calc P.real {x | δ ≤ Z x}
      ≤ Real.exp (-τ * δ) * mgf Z P τ := measure_ge_le_exp_mul_mgf δ hτ_nn (hint _)
    _ ≤ Real.exp (-τ * δ) * Real.exp ((v₀ / b ^ 2) * bennettPhi ((τ / (k : ℝ)) * b)) := by gcongr
    _ = Real.exp (-(v₀ / b ^ 2) * bennettRate u) := by rw [← Real.exp_add, hrate_eq]
    _ ≤ Real.exp (-((k : ℝ) * δ) ^ 2 / (2 * (v₀ + b * ((k : ℝ) * δ) / 3))) :=
        exp_neg_bennettRate_le_exp_neg_bernstein hb_pos hv₀_pos (by positivity)
    _ ≤ Real.exp (-(1 / 3 : ℝ) * (n : ℝ) * δ ^ 2 / (μ₀ + δ)) := hfin

/-- Two-sided Bernstein tail bound for `hatMu` via Hoeffding permutation averaging and
`PaperLib`'s Bennett MGF inequality (eq. `(1744)` of `\label{lemma:eta_bounds}`). -/
theorem hatMu_bernstein_tail {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) (π : MixingDist)
    {δ : ℝ} (hδ : 0 < δ) :
    (iidMarginalMeasure n t π).real {x | δ ≤ |hatMu n t x - muVal (unitMoment π 1)|} ≤
      2 * Real.exp (-(1 / 3 : ℝ) * (n : ℝ) * δ ^ 2 / (muVal (unitMoment π 1) + δ)) := by
  let P := iidMarginalMeasure n t π; let μ₀ := muVal (unitMoment π 1)
  rcases (muVal_nonneg (unitMoment_nonneg π 1) (unitMoment_le_one π 1)).eq_or_lt with hμ0 | hμ_pos
  · have hμ0' : μ₀ = 0 := hμ0.symm
    have hae0 : hatMu n t =ᵐ[P] 0 := (integral_eq_zero_iff_of_nonneg_ae
      (by filter_upwards [ae_all_iff.mpr (ae_le_iidMarginalMeasure n t π)] with x hx
          exact hatMu_nonneg hn hx) ((memLp_iidMarginalMeasure n t π _ 1).integrable le_rfl)).mp
      ((hatMu_expectation hn ht π).trans hμ0')
    have hsub : {x : Fin n → ℕ | δ ≤ |hatMu n t x - μ₀|} ⊆ {x | hatMu n t x ≠ 0} :=
      fun x hx h0 ↦ by simp only [Set.mem_ofPred_eq, h0, hμ0', sub_zero, abs_zero] at hx; linarith
    rw [measureReal_def, measure_mono_null hsub (ae_iff.mp hae0), ENNReal.toReal_zero]; positivity
  · have hup := hatMu_one_sided_tail hn ht π (Or.inl rfl) hμ_pos hδ.le
    have hlow := hatMu_one_sided_tail hn ht π (Or.inr rfl) hμ_pos hδ.le
    simp only [one_mul, neg_one_mul] at hup hlow
    exact ((TauCeti.measureReal_le_abs_le_add (μ := P) (f := fun x ↦ hatMu n t x - μ₀)
      (ε := δ)).trans (add_le_add hup hlow)).trans_eq (by ring)

/-- Truncated variance factor `η(π) = max (muVal (unitMoment π 1)) γ` (eq. `(1709)`). -/
def etaVal (γ : ℝ) (π : MixingDist) : ℝ := max (muVal (unitMoment π 1)) γ

/-- Unfolding lemma for `etaVal`. -/
theorem etaVal_def (γ : ℝ) (π : MixingDist) : etaVal γ π = max (muVal (unitMoment π 1)) γ := rfl

/-- Empirical truncated variance factor `η̂(Y) = max (hatMu n t Y) γ` (eq. `(558)`, `(1709)`). -/
def hatEta (n t : ℕ) (γ : ℝ) (y : Fin n → ℕ) : ℝ := max (hatMu n t y) γ

/-- Unfolding lemma for `hatEta`. -/
theorem hatEta_def (n t : ℕ) (γ : ℝ) (y : Fin n → ℕ) :
    hatEta n t γ y = max (hatMu n t y) γ := rfl

private lemma prob_hatEta_lt_div_le {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) {γ b : ℝ}
    (hγ : 18 / (n : ℝ) ≤ γ) (hb : 2 ≤ b) (π : MixingDist) :
    (iidMarginalMeasure n t π).real {y | hatEta n t γ y < etaVal γ π / b} ≤ 2 * Real.exp (-b) := by
  let η := etaVal γ π; let μ₀ := muVal (unitMoment π 1)
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ
  have hη_pos : 0 < η := hγ_pos.trans_le (le_max_right _ _)
  by_cases hcmp : η / b ≤ γ
  · rw [show {y : Fin n → ℕ | hatEta n t γ y < η / b} = ∅ from Set.ext fun y ↦ by
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hatEta_def]
      exact hcmp.trans (le_max_right _ _), measureReal_empty]; positivity
  · push Not at hcmp
    have hη_eq : η = μ₀ := max_eq_left <| not_lt.mp fun hlt ↦ by
      have := hcmp.trans (div_lt_self hη_pos (by linarith))
      simp only [η, etaVal_def, max_eq_right hlt.le] at this; exact lt_irrefl _ this
    have hbγ_lt : b * γ < μ₀ := by rw [← hη_eq]; exact (lt_div_iff₀' (by linarith)).mp hcmp
    have hμ₀_pos : 0 < μ₀ := (mul_pos (by linarith) hγ_pos).trans hbγ_lt
    have hsub : {y : Fin n → ℕ | hatEta n t γ y < η / b} ⊆
        {y : Fin n → ℕ | μ₀ / 2 ≤ |hatMu n t y - μ₀|} := fun y hy ↦ by
      simp only [Set.mem_ofPred_eq, hatEta_def, hη_eq] at hy ⊢
      have h1 := (le_max_left _ γ).trans_lt hy
      have h2 := div_le_div_of_nonneg_left hμ₀_pos.le (by norm_num : (0 : ℝ) < 2) hb
      exact (neg_le_abs _).trans' (by linarith)
    have hexp : -(1 / 3 : ℝ) * (n : ℝ) * (μ₀ / 2) ^ 2 / (μ₀ + μ₀ / 2) ≤ -b := by
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hbnμ : 18 * b ≤ (n : ℝ) * μ₀ := ((mul_le_mul_of_nonneg_right
        ((div_le_iff₀' hn_pos).mp hγ) (by linarith)).trans_eq (by ring)).trans
        (mul_le_mul_of_nonneg_left hbγ_lt.le hn_pos.le)
      rw [show -(1 / 3 : ℝ) * n * (μ₀ / 2) ^ 2 / (μ₀ + μ₀ / 2) = -(1 / 18 : ℝ) * (n * μ₀) by
        field_simp [hμ₀_pos.ne']; ring]; linarith
    exact (measureReal_mono hsub).trans ((hatMu_bernstein_tail hn ht π (half_pos hμ₀_pos)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)))

private lemma prob_hatEta_gt_mul_le {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t) {γ b : ℝ}
    (hγ : 18 / (n : ℝ) ≤ γ) (hb : 2 ≤ b) (π : MixingDist) :
    (iidMarginalMeasure n t π).real {y | b * etaVal γ π < hatEta n t γ y} ≤ 2 * Real.exp (-b) := by
  let η := etaVal γ π; let μ₀ := muVal (unitMoment π 1)
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ
  have hγ_le_η : γ ≤ η := le_max_right _ _; have hμ₀_le_η : μ₀ ≤ η := le_max_left _ _
  have hη_pos : 0 < η := hγ_pos.trans_le hγ_le_η
  let δ : ℝ := b * η - μ₀
  have hδ_ge : (b / 2) * η ≤ δ := by
    have := mul_le_mul_of_nonneg_right (by linarith : b / 2 ≤ b - 1) hη_pos.le
    dsimp only [δ]; linarith
  have hδ_pos : 0 < δ := (mul_pos (by linarith) hη_pos).trans_le hδ_ge
  have hsub : {y : Fin n → ℕ | b * η < hatEta n t γ y} ⊆
      {y : Fin n → ℕ | δ ≤ |hatMu n t y - μ₀|} := fun y hy ↦ by
    simp only [Set.mem_ofPred_eq, hatEta_def] at hy ⊢
    rcases max_cases (hatMu n t y) γ with ⟨h, _⟩ | ⟨h, _⟩
    · exact (le_abs_self _).trans' (by dsimp only [δ]; linarith [h ▸ hy])
    · exact absurd (h ▸ hy) (not_lt.mpr (by nlinarith))
  have hexp : -(1 / 3 : ℝ) * (n : ℝ) * δ ^ 2 / (μ₀ + δ) ≤ -b := by
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hratio : (b / 4) * η ≤ δ ^ 2 / (μ₀ + δ) := by
      rw [show μ₀ + δ = b * η by dsimp only [δ]; ring]
      exact (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hδ_ge 2)
        (by positivity)).trans_eq' (by field_simp [(by linarith : 0 < b).ne', hη_pos.ne']; ring)
    have h1 := mul_le_mul_of_nonneg_left hratio (by positivity : 0 ≤ (1 / 3 : ℝ) * (n : ℝ))
    have h2 : 12 ≤ (n : ℝ) * η := (by linarith : (12 : ℝ) ≤ 18).trans
      (((div_le_iff₀' hn_pos).mp hγ).trans (by gcongr))
    nlinarith [show -(1 / 3 : ℝ) * n * δ ^ 2 / (μ₀ + δ) = -(1 / 3 * n * (δ ^ 2 / (μ₀ + δ))) by ring,
      show (1 / 3 : ℝ) * n * ((b / 4) * η) = (1 / 12 : ℝ) * n * b * η by ring]
  exact (measureReal_mono hsub).trans ((hatMu_bernstein_tail hn ht π hδ_pos).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)))

private lemma layercake_Ioi_split (g : ℝ → ℝ≥0∞) :
    ∫⁻ b in Set.Ioi (0 : ℝ), g b = (∫⁻ b in Set.Ioc 0 2, g b) + ∫⁻ b in Set.Ioi 2, g b := by
  have hu : Set.Ioi (0 : ℝ) = Set.Ioc 0 2 ∪ Set.Ioi 2 := Set.ext fun x ↦ by
    simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    exact ⟨fun h ↦ by by_cases hx : x ≤ 2 <;> [exact Or.inl ⟨h, hx⟩; exact Or.inr (not_le.mp hx)],
      by rintro (⟨h, _⟩ | h) <;> linarith⟩
  rw [hu, lintegral_union measurableSet_Ioi (Set.disjoint_iff.mpr fun x ⟨h1, h2⟩ ↦ by
    simp only [Set.mem_Ioc, Set.mem_Ioi] at h1 h2; linarith)]

private lemma lintegral_Ioi_two_le_exp {g : ℝ → ℝ≥0∞} {a c : ℝ} (ha : 0 < a) (hc : 0 ≤ c)
    (hpt : ∀ b ∈ Set.Ioi (2 : ℝ), g b ≤ ENNReal.ofReal (c * Real.exp (-a * b))) :
    ∫⁻ b in Set.Ioi (2 : ℝ), g b ≤ ENNReal.ofReal (c * (Real.exp (-a * 2) / a)) := by
  have hi := (integrableOn_exp_mul_Ioi (a := -a) (by linarith) 2).const_mul c
  refine (setLIntegral_mono_ae' measurableSet_Ioi (ae_of_all _ hpt)).trans_eq ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ by positivity),
    integral_const_mul, integral_exp_mul_Ioi (a := -a) (by linarith) 2]; ring_nf

private lemma layercake_lin_bound {n : ℕ} {P : Measure (Fin n → ℕ)} [IsProbabilityMeasure P]
    {f : (Fin n → ℕ) → ℝ} (hf_nn : ∀ y, 0 ≤ f y) (hf_int : Integrable f P)
    (htail : ∀ b : ℝ, 2 ≤ b → P.real {y | b < f y} ≤ 2 * Real.exp (-b)) :
    ∫ y, f y ∂P ≤ 2 + 2 * Real.exp (-2) := by
  have hpart1 : ∫⁻ b in Set.Ioc (0 : ℝ) 2, P {y | b < f y} ≤ ENNReal.ofReal 2 :=
    (lintegral_mono fun _ ↦ prob_le_one).trans_eq (by simp [Real.volume_Ioc])
  have hpart2 : ∫⁻ b in Set.Ioi (2 : ℝ), P {y | b < f y} ≤ ENNReal.ofReal (2 * Real.exp (-2)) :=
    (lintegral_Ioi_two_le_exp (a := 1) (c := 2) zero_lt_one (by norm_num) fun b hb ↦ by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def, neg_one_mul]
      exact ENNReal.ofReal_le_ofReal (htail b (Set.mem_Ioi.mp hb).le)).trans_eq (by ring_nf)
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
  rw [ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn),
    lintegral_eq_lintegral_meas_lt P (ae_of_all _ hf_nn) Measurable.of_discrete.aemeasurable,
    layercake_Ioi_split, ENNReal.ofReal_add (by norm_num) (by positivity)]
  exact add_le_add hpart1 hpart2

private lemma layercake_sq_bound {n : ℕ} {P : Measure (Fin n → ℕ)} [IsProbabilityMeasure P]
    {f : (Fin n → ℕ) → ℝ} (hf_nn : ∀ y, 0 ≤ f y) (hf_int2 : Integrable (fun y ↦ f y ^ 2) P)
    (htail : ∀ b : ℝ, 2 ≤ b → P.real {y | b < f y} ≤ 2 * Real.exp (-b)) :
    ∫ y, f y ^ 2 ∂P ≤ 8 + 16 * Real.exp (-1) := by
  have hof : ENNReal.ofReal (∫ y, f y ^ 2 ∂P) = ∫⁻ y, ENNReal.ofReal (f y ^ (2 : ℝ)) ∂P := by
    simp_rw [Real.rpow_two]
    exact ofReal_integral_eq_lintegral_ofReal hf_int2 (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hpart1 : ∫⁻ b in Set.Ioc (0 : ℝ) 2, P {y | b < f y} * ENNReal.ofReal b ≤ ENNReal.ofReal 4 :=
    (setLIntegral_mono_ae' measurableSet_Ioc (ae_of_all _ fun _ hb ↦
      (mul_le_of_le_one_left' prob_le_one).trans (ENNReal.ofReal_le_ofReal hb.2))).trans_eq
      (by rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ← ENNReal.ofReal_mul (by norm_num)]
          norm_num)
  have hpart2 : ∫⁻ b in Set.Ioi (2 : ℝ), P {y | b < f y} * ENNReal.ofReal b ≤
      ENNReal.ofReal (8 * Real.exp (-1)) := by
    refine (lintegral_Ioi_two_le_exp (a := 1 / 2) (c := 4) (by norm_num) (by norm_num)
      fun b hb ↦ ?_).trans_eq (by ring_nf)
    have hpr : P {y | b < f y} ≤ ENNReal.ofReal (2 * Real.exp (-b)) := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal (htail b (Set.mem_Ioi.mp hb).le)
    have hmul_exp : 2 * Real.exp (-b) * b ≤ 4 * Real.exp (-(1 / 2 : ℝ) * b) :=
      (mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (b / 2)] :
        b ≤ 2 * Real.exp (b / 2)) (by positivity)).trans_eq
        (by rw [show 2 * Real.exp (-b) * (2 * Real.exp (b / 2)) =
          4 * (Real.exp (-b) * Real.exp (b / 2)) by ring, ← Real.exp_add]; ring_nf)
    exact (mul_le_mul_of_nonneg_right hpr (by positivity)).trans
      ((ENNReal.ofReal_mul (by positivity)).symm.le.trans (ENNReal.ofReal_le_ofReal hmul_exp))
  refine (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp ?_
  rw [hof, lintegral_rpow_eq_lintegral_meas_lt_mul P (ae_of_all _ hf_nn)
    Measurable.of_discrete.aemeasurable (by norm_num : (0 : ℝ) < 2),
    show (fun b : ℝ ↦ P {y | b < f y} * ENNReal.ofReal (b ^ ((2 : ℝ) - 1))) =
      fun b : ℝ ↦ P {y | b < f y} * ENNReal.ofReal b from by
        ext b; simp [show (2 : ℝ) - 1 = 1 by norm_num],
    layercake_Ioi_split, show (8 + 16 * Real.exp (-1) : ℝ) = 2 * (4 + 8 * Real.exp (-1)) by ring,
    ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by norm_num) (by positivity)]
  exact mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) (by positivity)

/-- Expectation bounds for `hatEta`, `hatEta⁻¹`, and `hatEta⁻²` under `γ ≥ c₀ / n`
(`\label{lemma:eta_bounds}`, eqs. `(1711)`–`(1713)` with explicit `C₀ := C_lin^2`). -/
theorem eta_bounds :
    ∃ c₀ C₀ C₁ C₂ : ℝ, 0 < c₀ ∧ 0 < C₀ ∧ 0 < C₁ ∧ 0 < C₂ ∧
      ∀ n : ℕ, 2 ≤ n → ∀ t : ℕ, 1 ≤ t → ∀ γ : ℝ, c₀ / (n : ℝ) ≤ γ → ∀ π : MixingDist,
        (∫ y, hatEta n t γ y ∂(iidMarginalMeasure n t π) ≤ C₀ * etaVal γ π) ∧
        (C₀⁻¹ * (etaVal γ π)⁻¹ ≤ ∫ y, (hatEta n t γ y)⁻¹ ∂(iidMarginalMeasure n t π) ∧
          ∫ y, (hatEta n t γ y)⁻¹ ∂(iidMarginalMeasure n t π) ≤ C₁ * (etaVal γ π)⁻¹) ∧
        (C₀⁻¹ * (etaVal γ π ^ 2)⁻¹ ≤
            ∫ y, (hatEta n t γ y ^ 2)⁻¹ ∂(iidMarginalMeasure n t π) ∧
          ∫ y, (hatEta n t γ y ^ 2)⁻¹ ∂(iidMarginalMeasure n t π) ≤
            C₂ * (etaVal γ π ^ 2)⁻¹) := by
  let C_lin : ℝ := 2 + 2 * Real.exp (-2); let C₀ : ℝ := C_lin ^ 2
  let C₁ : ℝ := C_lin; let C₂ : ℝ := 8 + 16 * Real.exp (-1)
  have hC_lin_ge : 2 ≤ C_lin := by linarith [Real.exp_pos (-2)]
  have hC_lin_pos : 0 < C_lin := by linarith
  refine ⟨18, C₀, C₁, C₂, by norm_num, sq_pos_of_pos hC_lin_pos, hC_lin_pos, by positivity,
    fun n hn t ht γ hγ π ↦ ?_⟩
  let P := iidMarginalMeasure n t π; let η := etaVal γ π
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ
  have ⟨hη_pos, hY_pos⟩ : 0 < η ∧ ∀ y, 0 < hatEta n t γ y :=
    ⟨hγ_pos.trans_le (le_max_right _ _), fun _ ↦ hγ_pos.trans_le (le_max_right _ _)⟩
  have hint (g : (Fin n → ℕ) → ℝ) := (memLp_iidMarginalMeasure n t π g 1).integrable le_rfl
  have h1 : ∫ y, hatEta n t γ y ∂P ≤ C_lin * η := by
    have hlc := layercake_lin_bound (P := P) (f := fun y ↦ hatEta n t γ y / η)
      (fun y ↦ div_nonneg (hY_pos y).le hη_pos.le) (hint _) fun b hb ↦ by
      rw [show {y : Fin n → ℕ | b < hatEta n t γ y / η} = {y | b * η < hatEta n t γ y} from
        Set.ext fun y ↦ by simp only [Set.mem_ofPred_eq, lt_div_iff₀ hη_pos]]
      exact prob_hatEta_gt_mul_le hn ht hγ hb π
    rwa [integral_div, div_le_iff₀ hη_pos] at hlc
  have h1_C₀ : ∫ y, hatEta n t γ y ∂P ≤ C₀ * η :=
    h1.trans (mul_le_mul_of_nonneg_right (by dsimp only [C₀]; nlinarith) hη_pos.le)
  have hlt_eq (b : ℝ) (hb : 0 < b) :
      {y : Fin n → ℕ | b < η / hatEta n t γ y} = {y | hatEta n t γ y < η / b} := Set.ext fun y ↦ by
    simp only [Set.mem_ofPred_eq]; rw [lt_div_iff₀ (hY_pos y), lt_div_iff₀' hb, mul_comm]
  have hinv_ub : ∫ y, (hatEta n t γ y)⁻¹ ∂P ≤ C₁ * η⁻¹ := by
    have hlc := layercake_lin_bound (P := P) (f := fun y ↦ η / hatEta n t γ y)
      (fun y ↦ div_nonneg hη_pos.le (hY_pos y).le) (hint _) fun b hb ↦ by
      rw [hlt_eq b (by linarith)]; exact prob_hatEta_lt_div_le hn ht hγ hb π
    simp_rw [div_eq_mul_inv, integral_const_mul] at hlc
    exact div_eq_mul_inv C₁ η ▸ (le_div_iff₀' hη_pos).mpr hlc
  have hinv_lb_lin : C_lin⁻¹ * η⁻¹ ≤ ∫ y, (hatEta n t γ y)⁻¹ ∂P := by
    set m : ℝ := ∫ y, hatEta n t γ y ∂P
    have hm_pos : 0 < m := hγ_pos.trans_le <| by
      have hle := integral_mono (integrable_const γ) (hint _) fun y ↦ le_max_right (hatMu n t y) γ
      rw [integral_const, probReal_univ, one_smul] at hle; exact hle
    have hpt (y : Fin n → ℕ) : m⁻¹ - (m ^ 2)⁻¹ * (hatEta n t γ y - m) ≤ (hatEta n t γ y)⁻¹ := by
      have hy := hY_pos y; have hnn : 0 ≤ (hatEta n t γ y - m) ^ 2 / (hatEta n t γ y * m ^ 2) := by
        positivity
      linarith [show (hatEta n t γ y)⁻¹ - (m⁻¹ - (m ^ 2)⁻¹ * (hatEta n t γ y - m)) =
        (hatEta n t γ y - m) ^ 2 / (hatEta n t γ y * m ^ 2) by
          field_simp [hy.ne', hm_pos.ne']; ring]
    have hc : Integrable (fun y ↦ hatEta n t γ y - m) P := (hint _).sub (integrable_const m)
    have hj := integral_mono (f := fun y ↦ m⁻¹ - (m ^ 2)⁻¹ * (hatEta n t γ y - m))
      ((integrable_const _).sub (hc.const_mul _)) (hint _) hpt
    rw [integral_sub (integrable_const _) (hc.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul, integral_sub (hint _) (integrable_const m), integral_const,
      probReal_univ, one_smul, show ∫ y, hatEta n t γ y ∂P = m from rfl, sub_self, mul_zero,
      sub_zero] at hj
    exact ((mul_inv C_lin η).symm.trans_le (inv_anti₀ hm_pos h1)).trans hj
  have hinv_lb : C₀⁻¹ * η⁻¹ ≤ ∫ y, (hatEta n t γ y)⁻¹ ∂P := (mul_le_mul_of_nonneg_right
    (inv_anti₀ hC_lin_pos (by dsimp only [C₀]; nlinarith)) (inv_nonneg.mpr hη_pos.le)).trans
    hinv_lb_lin
  have hinv2_lb : C₀⁻¹ * (η ^ 2)⁻¹ ≤ ∫ y, (hatEta n t γ y ^ 2)⁻¹ ∂P := by
    have hcs := sq_integral_le_integral_sq
      (memLp_iidMarginalMeasure n t π (fun y ↦ (hatEta n t γ y)⁻¹) 2)
    simp_rw [inv_pow] at hcs
    have hsq := pow_le_pow_left₀ (by positivity) hinv_lb_lin 2
    rw [mul_pow, inv_pow, inv_pow] at hsq; exact hsq.trans hcs
  have hinv2_ub : ∫ y, (hatEta n t γ y ^ 2)⁻¹ ∂P ≤ C₂ * (η ^ 2)⁻¹ := by
    have hlc := layercake_sq_bound (P := P) (f := fun y ↦ η / hatEta n t γ y)
      (fun y ↦ div_nonneg hη_pos.le (hY_pos y).le) (hint _) fun b hb ↦ by
      rw [hlt_eq b (by linarith)]; exact prob_hatEta_lt_div_le hn ht hγ hb π
    simp_rw [div_pow, div_eq_mul_inv, integral_const_mul] at hlc
    exact div_eq_mul_inv C₂ (η ^ 2) ▸ (le_div_iff₀' (sq_pos_of_pos hη_pos)).mpr hlc
  exact ⟨h1_C₀, ⟨hinv_lb, hinv_ub⟩, ⟨hinv2_lb, hinv2_ub⟩⟩

end DenominatorEstimatorAndEta

end

end Papers.arxiv_2504_13977
