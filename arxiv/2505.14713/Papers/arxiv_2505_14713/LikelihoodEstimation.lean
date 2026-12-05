module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dionissios T. Hristopulos, Anastassia
   Baxevani, Giorgio Kaniadakis, "Stochastic Processes with Modified Lognormal Distribution
   Featuring Flexible Upper Tail", arXiv:2505.14713 (v1), https://arxiv.org/abs/2505.14713.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_14713.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Papers.arxiv_2505_14713.DeformedFunctions

/-!
# Maximum Likelihood Estimation, Joint NLL, and Marginal NLL Hessian

Formalization of Section 5 and Appendix D of
`arXiv:2505.14713v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. Marginal NLL (Eq. 51) vs. average negative log-PDF, `κ`-parity, `κ = 0` reduction, exact first
   partials Eqs. (53a–c), `κ → 0` limit, and stationary point `(μ_0, σ_0, 0)` (L1324–1366).
2. Joint NLL via `mvnNegLogLik`, scaled/isotropic reductions, `2 × 2` correlated witness, and
   refutation of literal Eq. (54) (`\label{eq:nll-joint-klogn}`, L1369–1390; helper names
   retain `eq47` from earlier draft numbering).
3. Appendix D `3 × 3` Hessian Eqs. (88–89), symmetry, and refutations of literal L2231
   `H_{1,1} = 1 / (N σ^2)` and literal L2244 Eq. (89) line 3 (L2215–2246; helper names retain
   `eq80` from earlier draft numbering).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped InnerProductSpace Matrix Topology

namespace Papers.arxiv_2505_14713

/-! ### 1. Marginal NLL, First Partial Derivatives, and Stationary Point (Section 5.1) -/

/-- Relation between `kappaLogNormalMarginalNLL` and `- (1 / N) ∑ log (kappaLogNormalPDFReal)`. -/
theorem kappaLogNormalMarginalNLL_eq_neg_avg_log_pdf {N : ℕ} (hN : N ≠ 0) {x : Fin N → ℝ}
    (hx : ∀ i, 0 < x i) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ : ℝ) :
    kappaLogNormalMarginalNLL x μ σ κ =
      -(1 / (N : ℝ)) * ∑ i : Fin N, Real.log (kappaLogNormalPDFReal μ σ κ (x i)) := by
  have hc : 0 < 1 / (2 * √(2 * Real.pi) * σ) := by positivity
  have hpt : ∀ i : Fin N, Real.log (kappaLogNormalPDFReal μ σ κ (x i)) =
      -Real.log (2 * √(2 * Real.pi) * σ) - (Real.kappaLog κ (x i) - μ) ^ 2 / (2 * σ ^ 2) +
        Real.log (x i ^ (κ - 1) + x i ^ (-κ - 1)) := fun i ↦ by
    have hpow : 0 < x i ^ (κ - 1) + x i ^ (-κ - 1) := by have := hx i; positivity
    have hexp : 0 < Real.exp (-((Real.kappaLog κ (x i) - μ) ^ 2) / (2 * σ ^ 2)) := Real.exp_pos _
    rw [kappaLogNormalPDFReal_of_pos μ σ κ (hx i), Real.log_mul (mul_pos hc hexp).ne' hpow.ne',
      Real.log_mul hc.ne' hexp.ne', Real.log_exp, one_div, Real.log_inv]; ring
  rw [kappaLogNormalMarginalNLL_def]
  simp only [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul, ← Finset.sum_div]
  field_simp [Nat.cast_ne_zero.mpr hN]; ring

/-- `kappaLogNormalMarginalNLL` is invariant under `κ ↦ -κ`. -/
theorem kappaLogNormalMarginalNLL_neg_param {N : ℕ} (x : Fin N → ℝ) (μ σ κ : ℝ) :
    kappaLogNormalMarginalNLL x μ σ (-κ) = kappaLogNormalMarginalNLL x μ σ κ := by
  simp only [kappaLogNormalMarginalNLL_def, Real.kappaLog_neg_param, neg_neg]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ by rw [add_comm (x i ^ (κ - 1))]

/-- At `κ = 0`, `kappaLogNormalMarginalNLL` reduces to the lognormal negative log-likelihood. -/
theorem kappaLogNormalMarginalNLL_zero {N : ℕ} (hN : N ≠ 0) {x : Fin N → ℝ} (hx : ∀ i, 0 < x i)
    (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) :
    kappaLogNormalMarginalNLL x μ σ 0 = Real.log (√(2 * Real.pi) * σ) +
      (1 / (2 * (N : ℝ) * σ ^ 2)) * ∑ i : Fin N, (Real.log (x i) - μ) ^ 2 +
      (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (x i) := by
  have hlog2 : Real.log (2 * √(2 * Real.pi) * σ) = Real.log 2 + Real.log (√(2 * Real.pi) * σ) := by
    rw [mul_assoc, Real.log_mul two_ne_zero (mul_ne_zero (by positivity) hσ)]
  have hpt : ∀ i : Fin N,
      Real.log (x i ^ ((0 : ℝ) - 1) + x i ^ (-(0 : ℝ) - 1)) = Real.log 2 - Real.log (x i) :=
    fun i ↦ by
      rw [zero_sub, neg_zero, zero_sub, Real.rpow_neg_one, ← two_mul,
        Real.log_mul two_ne_zero (inv_ne_zero (hx i).ne'), Real.log_inv]; ring
  rw [kappaLogNormalMarginalNLL_def, hlog2]
  simp only [Real.kappaLog_zero_left, hpt, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_fin, nsmul_eq_mul]; field_simp [Nat.cast_ne_zero.mpr hN]; ring

private lemma hasDerivAt_inv_pow (k : ℕ) {σ : ℝ} (hσ : σ ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ (s ^ k)⁻¹) (-(k : ℝ) / σ ^ (k + 1)) σ := by
  refine ((hasDerivAt_pow k σ).inv (pow_ne_zero k hσ)).congr_deriv ?_
  rcases k with _ | m
  · simp
  · rw [show m + 1 - 1 = m from rfl]; push_cast; field_simp [hσ]; ring

private lemma hasDerivAt_const_sub_sq (a μ : ℝ) :
    HasDerivAt (fun m : ℝ ↦ (a - m) ^ 2) (-(2 * (a - μ))) μ :=
  (((hasDerivAt_const μ a).fun_sub (hasDerivAt_id' μ)).fun_pow 2).congr_deriv (by simp)

/-- First partial derivative of `kappaLogNormalMarginalNLL` with respect to `μ` (Eq. 53a). -/
theorem hasDerivAt_kappaLogNormalMarginalNLL_mu {N : ℕ} (x : Fin N → ℝ) (μ σ κ : ℝ) :
    HasDerivAt (fun m : ℝ ↦ kappaLogNormalMarginalNLL x m σ κ)
      (-(1 / ((N : ℝ) * σ ^ 2)) * ∑ i : Fin N, (Real.kappaLog κ (x i) - μ)) μ := by
  simp only [kappaLogNormalMarginalNLL_def]
  refine (((hasDerivAt_const μ _).fun_add ((HasDerivAt.fun_sum fun i _ ↦
    hasDerivAt_const_sub_sq (Real.kappaLog κ (x i)) μ).const_mul _)).sub_const _).congr_deriv ?_
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring

/-- Value of `deriv` of `kappaLogNormalMarginalNLL` with respect to `μ` (Eq. 53a). -/
theorem deriv_kappaLogNormalMarginalNLL_mu {N : ℕ} (x : Fin N → ℝ) (μ σ κ : ℝ) :
    deriv (fun m : ℝ ↦ kappaLogNormalMarginalNLL x m σ κ) μ =
      -(1 / ((N : ℝ) * σ ^ 2)) * ∑ i : Fin N, (Real.kappaLog κ (x i) - μ) :=
  (hasDerivAt_kappaLogNormalMarginalNLL_mu x μ σ κ).deriv

/-- First partial derivative of `kappaLogNormalMarginalNLL` wrt `σ` for `σ ≠ 0` (Eq. 53b). -/
theorem hasDerivAt_kappaLogNormalMarginalNLL_sigma {N : ℕ} (x : Fin N → ℝ) (μ : ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) (κ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ kappaLogNormalMarginalNLL x μ s κ)
      (1 / σ - (1 / ((N : ℝ) * σ ^ 3)) * ∑ i : Fin N, (Real.kappaLog κ (x i) - μ) ^ 2) σ := by
  rw [show (fun s : ℝ ↦ kappaLogNormalMarginalNLL x μ s κ) =
      fun s ↦ Real.log (2 * √(2 * Real.pi) * s) +
        ((1 / (2 * (N : ℝ))) * ∑ i : Fin N, (Real.kappaLog κ (x i) - μ) ^ 2) * (s ^ 2)⁻¹ -
        (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (x i ^ (κ - 1) + x i ^ (-κ - 1))
    from funext fun s ↦ by rw [kappaLogNormalMarginalNLL_def]; ring]
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (2 * √(2 * Real.pi) * s)) (1 / σ) σ :=
    (((hasDerivAt_id' σ).const_mul (2 * √(2 * Real.pi))).log (mul_ne_zero (by positivity)
      hσ)).congr_deriv (by simp only [mul_one]; field_simp [hσ])
  exact ((hlog.fun_add ((hasDerivAt_inv_pow 2 hσ).const_mul _)).sub_const _).congr_deriv (by ring)

/-- Value of `deriv` of `kappaLogNormalMarginalNLL` wrt `σ` for `σ ≠ 0` (Eq. 53b). -/
theorem deriv_kappaLogNormalMarginalNLL_sigma {N : ℕ} (x : Fin N → ℝ) (μ : ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) (κ : ℝ) :
    deriv (fun s : ℝ ↦ kappaLogNormalMarginalNLL x μ s κ) σ =
      1 / σ - (1 / ((N : ℝ) * σ ^ 3)) * ∑ i : Fin N, (Real.kappaLog κ (x i) - μ) ^ 2 :=
  (hasDerivAt_kappaLogNormalMarginalNLL_sigma x μ hσ κ).deriv

private lemma abs_sinh_sub_self_le {u : ℝ} (hu : |u| ≤ 1) :
    |Real.sinh u - u| ≤ (2 / 9 : ℝ) * |u| ^ 3 := by
  have hb := Real.exp_bound hu (by decide : 0 < 3)
  have hbn := Real.exp_bound (show |-u| ≤ 1 by simpa [abs_neg] using hu) (by decide : 0 < 3)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one, abs_neg] at hb hbn
  rw [show Real.sinh u - u =
      ((Real.exp u - (1 + u + u ^ 2 / 2)) - (Real.exp (-u) - (1 + -u + u ^ 2 / 2))) / 2
    from by rw [Real.sinh_eq]; ring, abs_div, show |(2 : ℝ)| = 2 by norm_num]
  have htri := abs_sub (Real.exp u - (1 + u + u ^ 2 / 2)) (Real.exp (-u) - (1 + -u + u ^ 2 / 2))
  norm_num [Nat.factorial] at hb hbn; linarith

/-- Derivative of `κ ↦ Real.kappaLog κ x` at `κ = 0` vanishes for every `0 < x`. -/
theorem hasDerivAt_kappaLog_param_zero {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.kappaLog t x) 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero, tendsto_zero_iff_norm_tendsto_zero]
  set L : ℝ := |Real.log x|
  have hc : Continuous fun t : ℝ ↦ (2 / 9 : ℝ) * L ^ 3 * |t| := by fun_prop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ))))
    (by filter_upwards [self_mem_nhdsWithin] with t _; exact norm_nonneg _) ?_
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / (L + 1) by positivity)]
    with t ht ht0
  have ht_ne : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht0
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht
  have hut : |t * Real.log x| ≤ 1 := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_right ht.le (abs_nonneg _)).trans
      (by rw [one_div_mul_eq_div]; exact div_le_one_of_le₀ (by linarith) (by positivity))
  rw [zero_add, Real.kappaLog_zero_left, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
    inv_mul_eq_div, Real.kappaLog_eq_sinh_log_div ht_ne hx,
    show Real.sinh (t * Real.log x) / t - Real.log x =
      (Real.sinh (t * Real.log x) - t * Real.log x) / t by field_simp [ht_ne],
    abs_div, div_div, ← sq]
  calc |Real.sinh (t * Real.log x) - t * Real.log x| / |t| ^ 2
      ≤ ((2 / 9 : ℝ) * |t * Real.log x| ^ 3) / |t| ^ 2 :=
        div_le_div_of_nonneg_right (abs_sinh_sub_self_le hut) (sq_nonneg _)
    _ = (2 / 9 : ℝ) * L ^ 3 * |t| := by
        rw [abs_mul, mul_pow]; have hta : |t| ≠ 0 := abs_ne_zero.mpr ht_ne
        field_simp [hta]; dsimp only [L]

private lemma hasDerivAt_log_rpow_sum_param {x : ℝ} (hx : 0 < x) (κ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (x ^ (t - 1) + x ^ (-t - 1)))
      (Real.log x * (x ^ (κ - 1) - x ^ (-κ - 1)) / (x ^ (κ - 1) + x ^ (-κ - 1))) κ := by
  have hsum : HasDerivAt (fun t : ℝ ↦ x ^ (t - 1) + x ^ (-t - 1))
      (Real.log x * (x ^ (κ - 1) - x ^ (-κ - 1))) κ :=
    ((HasDerivAt.const_rpow hx ((hasDerivAt_id' κ).sub_const 1)).fun_add
      (HasDerivAt.const_rpow hx ((hasDerivAt_neg κ).sub_const 1))).congr_deriv (by ring)
  exact (hsum.log (by positivity)).congr_deriv (by ring)

private lemma hasDerivAt_kappaLogNormalMarginalNLL_kappa_of {N : ℕ} {x : Fin N → ℝ}
    (hx : ∀ i, 0 < x i) (μ σ κ : ℝ) {d : Fin N → ℝ}
    (hd : ∀ i, HasDerivAt (fun t : ℝ ↦ Real.kappaLog t (x i)) (d i) κ) :
    HasDerivAt (fun t : ℝ ↦ kappaLogNormalMarginalNLL x μ σ t)
      ((1 / ((N : ℝ) * σ ^ 2)) * ∑ i : Fin N, (Real.kappaLog κ (x i) - μ) * d i -
        (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (x i) *
          (x i ^ (κ - 1) - x i ^ (-κ - 1)) / (x i ^ (κ - 1) + x i ^ (-κ - 1))) κ := by
  simp only [kappaLogNormalMarginalNLL_def]
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt (fun t ↦ (Real.kappaLog t (x i) - μ) ^ 2)
        (2 * (Real.kappaLog κ (x i) - μ) * d i) κ := fun i _ ↦
    (((hd i).sub_const μ).fun_pow 2).congr_deriv (by simp only [Nat.cast_ofNat]; ring)
  refine (((hasDerivAt_const κ _).fun_add ((HasDerivAt.fun_sum h1).const_mul _)).fun_sub
    ((HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_log_rpow_sum_param (hx i) κ).const_mul
      _)).congr_deriv ?_
  rw [zero_add]; congr 1; rw [Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- First partial derivative of `kappaLogNormalMarginalNLL` wrt `κ` for `κ ≠ 0` (Eq. 53c). -/
theorem hasDerivAt_kappaLogNormalMarginalNLL_kappa {N : ℕ} {x : Fin N → ℝ} (hx : ∀ i, 0 < x i)
    (μ σ : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ kappaLogNormalMarginalNLL x μ σ t)
      ((1 / ((N : ℝ) * σ ^ 2)) * ∑ i : Fin N, (Real.kappaLog κ (x i) - μ) *
          (Real.log (x i) * (x i ^ κ + x i ^ (-κ)) / (2 * κ) - Real.kappaLog κ (x i) / κ) -
      (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (x i) * (x i ^ (κ - 1) - x i ^ (-κ - 1)) /
          (x i ^ (κ - 1) + x i ^ (-κ - 1))) κ :=
  hasDerivAt_kappaLogNormalMarginalNLL_kappa_of hx μ σ κ fun i ↦ hasDerivAt_kappaLog_param hκ (hx i)

/-- Value of `deriv` of `kappaLogNormalMarginalNLL` wrt `κ` for `κ ≠ 0` (Eq. 53c). -/
theorem deriv_kappaLogNormalMarginalNLL_kappa {N : ℕ} {x : Fin N → ℝ} (hx : ∀ i, 0 < x i)
    (μ σ : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    deriv (fun t : ℝ ↦ kappaLogNormalMarginalNLL x μ σ t) κ =
      (1 / ((N : ℝ) * σ ^ 2)) * ∑ i : Fin N, (Real.kappaLog κ (x i) - μ) *
          (Real.log (x i) * (x i ^ κ + x i ^ (-κ)) / (2 * κ) - Real.kappaLog κ (x i) / κ) -
      (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (x i) * (x i ^ (κ - 1) - x i ^ (-κ - 1)) /
          (x i ^ (κ - 1) + x i ^ (-κ - 1)) :=
  (hasDerivAt_kappaLogNormalMarginalNLL_kappa hx μ σ hκ).deriv

/-- Derivative of `kappaLogNormalMarginalNLL` with respect to `κ` at `κ = 0` vanishes. -/
theorem hasDerivAt_kappaLogNormalMarginalNLL_kappa_zero {N : ℕ} {x : Fin N → ℝ}
    (hx : ∀ i, 0 < x i) (μ σ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ kappaLogNormalMarginalNLL x μ σ t) 0 0 := by
  simpa using hasDerivAt_kappaLogNormalMarginalNLL_kappa_of hx μ σ 0 fun i ↦
    hasDerivAt_kappaLog_param_zero (hx i)

/-- Value of `deriv` of `kappaLogNormalMarginalNLL` with respect to `κ` at `κ = 0`. -/
theorem deriv_kappaLogNormalMarginalNLL_kappa_zero {N : ℕ} {x : Fin N → ℝ}
    (hx : ∀ i, 0 < x i) (μ σ : ℝ) :
    deriv (fun t : ℝ ↦ kappaLogNormalMarginalNLL x μ σ t) 0 = 0 :=
  (hasDerivAt_kappaLogNormalMarginalNLL_kappa_zero hx μ σ).deriv

/-- Limit of the `∂ ln_κ(x) / ∂ κ` factor in Eq. (53c) as `κ → 0` (Remark L1365). -/
theorem tendsto_kappaLog_param_deriv_zero {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun κ : ℝ ↦ Real.log x * (x ^ κ + x ^ (-κ)) / (2 * κ) - Real.kappaLog κ x / κ)
      (𝓝[≠] 0) (𝓝 0) := by
  have h1 : Tendsto (fun κ : ℝ ↦ (Real.cosh (κ * Real.log x) - 1) / κ) (𝓝[≠] 0) (𝓝 0) := by
    simpa [smul_eq_mul, div_eq_inv_mul] using hasDerivAt_iff_tendsto_slope_zero.mp
      (by simpa using ((hasDerivAt_id' (0 : ℝ)).mul_const (Real.log x)).cosh :
        HasDerivAt (fun t ↦ Real.cosh (t * Real.log x)) 0 0)
  have h2 : Tendsto (fun κ : ℝ ↦ (Real.kappaLog κ x - Real.log x) / κ) (𝓝[≠] 0) (𝓝 0) := by
    simpa [Real.kappaLog_zero_left, smul_eq_mul, div_eq_inv_mul] using
      hasDerivAt_iff_tendsto_slope_zero.mp (hasDerivAt_kappaLog_param_zero hx)
  have hsub : Tendsto (fun κ : ℝ ↦ Real.log x * ((Real.cosh (κ * Real.log x) - 1) / κ) -
      (Real.kappaLog κ x - Real.log x) / κ) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (h1.const_mul (Real.log x)).sub h2
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with κ (hκ : κ ≠ 0)
  have hcosh : Real.cosh (κ * Real.log x) = (x ^ κ + x ^ (-κ)) / 2 := by
    rw [Real.cosh_eq, Real.rpow_def_of_pos hx, Real.rpow_def_of_pos hx]
    simp only [mul_comm (Real.log x), neg_mul]
  rw [hcosh]; field_simp [hκ]; ring

private lemma tendsto_fin_sum_zero {α : Type*} (F : Filter α) :
    ∀ (N : ℕ) (f : Fin N → α → ℝ), (∀ i, Tendsto (f i) F (𝓝 0)) →
      Tendsto (fun t ↦ ∑ i : Fin N, f i t) F (𝓝 0)
  | 0, _, _ => by simp [tendsto_const_nhds]
  | n + 1, f, hf => by
    simp only [Fin.sum_univ_castSucc]
    simpa using (tendsto_fin_sum_zero F n (fun i ↦ f i.castSucc) fun i ↦ hf i.castSucc).add
      (hf (Fin.last n))

/-- The partial derivative `∂ NLL / ∂ κ` is continuous at `κ = 0` with limit `0`. -/
theorem tendsto_deriv_kappaLogNormalMarginalNLL_kappa_zero {N : ℕ} {x : Fin N → ℝ}
    (hx : ∀ i, 0 < x i) (μ σ : ℝ) :
    Tendsto (fun κ : ℝ ↦ deriv (fun t : ℝ ↦ kappaLogNormalMarginalNLL x μ σ t) κ) (𝓝 0) (𝓝 0) := by
  have hev : (fun κ : ℝ ↦ deriv (fun t : ℝ ↦ kappaLogNormalMarginalNLL x μ σ t) κ) =ᶠ[𝓝[≠] 0]
      fun κ : ℝ ↦ (1 / ((N : ℝ) * σ ^ 2)) * ∑ i : Fin N, (Real.kappaLog κ (x i) - μ) *
          (Real.log (x i) * (x i ^ κ + x i ^ (-κ)) / (2 * κ) - Real.kappaLog κ (x i) / κ) -
        (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (x i) * (x i ^ (κ - 1) - x i ^ (-κ - 1)) /
          (x i ^ (κ - 1) + x i ^ (-κ - 1)) := by
    filter_upwards [self_mem_nhdsWithin] with κ hκ
    exact deriv_kappaLogNormalMarginalNLL_kappa hx μ σ hκ
  have hsum1 : Tendsto (fun κ : ℝ ↦ ∑ i : Fin N, (Real.kappaLog κ (x i) - μ) *
      (Real.log (x i) * (x i ^ κ + x i ^ (-κ)) / (2 * κ) - Real.kappaLog κ (x i) / κ))
      (𝓝[≠] 0) (𝓝 0) := tendsto_fin_sum_zero _ N _ fun i ↦ by
    simpa using (((Real.tendsto_kappaLog_param_zero (hx i)).sub_const μ).mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))).mul (tendsto_kappaLog_param_deriv_zero (hx i))
  have hsum2 : Tendsto (fun κ : ℝ ↦ ∑ i : Fin N, Real.log (x i) *
      (x i ^ (κ - 1) - x i ^ (-κ - 1)) / (x i ^ (κ - 1) + x i ^ (-κ - 1)))
      (𝓝[≠] 0) (𝓝 0) := tendsto_fin_sum_zero _ N _ fun i ↦ by
    have hp : ∀ s : ℝ → ℝ, Continuous s → Continuous fun κ : ℝ ↦ x i ^ s κ :=
      fun s hs ↦ continuous_const.rpow hs fun _ ↦ Or.inl (hx i).ne'
    have hc : Continuous (fun κ : ℝ ↦ Real.log (x i) * (x i ^ (κ - 1) - x i ^ (-κ - 1)) /
        (x i ^ (κ - 1) + x i ^ (-κ - 1))) :=
      (continuous_const.mul ((hp _ (by fun_prop)).sub (hp _ (by fun_prop)))).div
        ((hp _ (by fun_prop)).add (hp _ (by fun_prop))) fun κ ↦
          (add_pos (Real.rpow_pos_of_pos (hx i) _) (Real.rpow_pos_of_pos (hx i) _)).ne'
    simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
  have hlim := (hsum1.const_mul (1 / ((N : ℝ) * σ ^ 2))).sub (hsum2.const_mul (1 / (N : ℝ)))
  simp only [mul_zero, sub_zero] at hlim
  rw [tendsto_def]; intro s hs
  filter_upwards [eventually_nhdsWithin_iff.mp ((Tendsto.congr' hev.symm hlim) hs)] with κ hκ
  rcases eq_or_ne κ 0 with rfl | h0
  · simpa [deriv_kappaLogNormalMarginalNLL_kappa_zero hx μ σ] using mem_of_mem_nhds hs
  · exact hκ h0

/-- **Remark (L1364–1366)**: the sample-mean/std-dev initialization `(μ_0, σ_0, 0)` with
`0 < σ_0` is a stationary point of `kappaLogNormalMarginalNLL`. -/
theorem kappaLogNormalMarginalNLL_stationary_at_zero {N : ℕ} (hN : N ≠ 0) {x : Fin N → ℝ}
    (hx : ∀ i, 0 < x i) {μ₀ σ₀ : ℝ}
    (hμ : μ₀ = (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (x i))
    (hσ_sq : σ₀ ^ 2 = (1 / (N : ℝ)) * ∑ i : Fin N, (Real.log (x i) - μ₀) ^ 2)
    (hσ : 0 < σ₀) :
    HasDerivAt (fun m : ℝ ↦ kappaLogNormalMarginalNLL x m σ₀ 0) 0 μ₀ ∧
      HasDerivAt (fun s : ℝ ↦ kappaLogNormalMarginalNLL x μ₀ s 0) 0 σ₀ ∧
      HasDerivAt (fun t : ℝ ↦ kappaLogNormalMarginalNLL x μ₀ σ₀ t) 0 0 := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hsm : ∑ i : Fin N, (Real.kappaLog 0 (x i) - μ₀) = 0 := by
    simp only [Real.kappaLog_zero_left, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, hμ]; field_simp [hN0]; ring
  have hss : ∑ i : Fin N, (Real.kappaLog 0 (x i) - μ₀) ^ 2 = (N : ℝ) * σ₀ ^ 2 := by
    simp only [Real.kappaLog_zero_left]; rw [hσ_sq]; field_simp [hN0]
  exact ⟨(hasDerivAt_kappaLogNormalMarginalNLL_mu x μ₀ σ₀ 0).congr_deriv (by rw [hsm, mul_zero]),
    (hasDerivAt_kappaLogNormalMarginalNLL_sigma x μ₀ hσ.ne' 0).congr_deriv
      (by rw [hss]; field_simp [hN0, hσ.ne']; ring),
    hasDerivAt_kappaLogNormalMarginalNLL_kappa_zero hx μ₀ σ₀⟩

/-- Non-vacuity witness for Remark L1364–1366 at `N = 2`, `x = ![1, exp 2]`, `μ₀ = 1, σ₀ = 1`. -/
theorem stationary_at_zero_nonvacuity :
    let N : ℕ := 2; let x : Fin N → ℝ := ![1, Real.exp 2]; let μ₀ : ℝ := 1; let σ₀ : ℝ := 1
    N ≠ 0 ∧ (∀ i, 0 < x i) ∧
      μ₀ = (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (x i) ∧
      σ₀ ^ 2 = (1 / (N : ℝ)) * ∑ i : Fin N, (Real.log (x i) - μ₀) ^ 2 ∧ 0 < σ₀ ∧
      deriv (fun m : ℝ ↦ kappaLogNormalMarginalNLL x m σ₀ 0) μ₀ = 0 ∧
      deriv (fun s : ℝ ↦ kappaLogNormalMarginalNLL x μ₀ s 0) σ₀ = 0 ∧
      deriv (fun t : ℝ ↦ kappaLogNormalMarginalNLL x μ₀ σ₀ t) 0 = 0 := by
  intro N x μ₀ σ₀
  have hx : ∀ i : Fin N, 0 < x i := fun i ↦ by fin_cases i <;> simp [x, Real.exp_pos]
  have hμ : μ₀ = (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (x i) := by simp [N, x, μ₀, Fin.sum_univ_two]
  have hσ_sq : σ₀ ^ 2 = (1 / (N : ℝ)) * ∑ i : Fin N, (Real.log (x i) - μ₀) ^ 2 := by
    simp [N, x, μ₀, σ₀, Fin.sum_univ_two]; norm_num
  have hs := kappaLogNormalMarginalNLL_stationary_at_zero (by omega : N ≠ 0) hx hμ hσ_sq one_pos
  exact ⟨by omega, hx, hμ, hσ_sq, one_pos, hs.1.deriv, hs.2.1.deriv, hs.2.2.deriv⟩

/-! ### 2. Joint Negative Log-Likelihood and Refutation of Literal Eq. (54) (Section 5.2) -/

/-- Multivariate `κ`-lognormal negative log-likelihood matching `-Real.log ∘ jointPDFReal`. -/
def kappaLogNormalJointNLL {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (C_Y : Matrix ι ι ℝ) (κ : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  (Fintype.card ι : ℝ) * Real.log 2 +
    mvnNegLogLik m C_Y (WithLp.toLp 2 fun i ↦ Real.kappaLog κ (x i)) -
    ∑ i : ι, Real.log (x i ^ (κ - 1) + x i ^ (-κ - 1))

/-- Definitional unfolding of `kappaLogNormalJointNLL`. -/
theorem kappaLogNormalJointNLL_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (C_Y : Matrix ι ι ℝ) (κ : ℝ) (x : EuclideanSpace ℝ ι) :
    kappaLogNormalJointNLL m C_Y κ x =
      (Fintype.card ι : ℝ) * Real.log 2 +
        mvnNegLogLik m C_Y (WithLp.toLp 2 fun i ↦ Real.kappaLog κ (x i)) -
        ∑ i : ι, Real.log (x i ^ (κ - 1) + x i ^ (-κ - 1)) := by rfl

/-- `kappaLogNormalJointNLL m C_Y κ x = -Real.log (kappaLogNormalJointPDFReal m C_Y κ x)`. -/
theorem kappaLogNormalJointNLL_eq_neg_log_jointPDFReal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) {C_Y : Matrix ι ι ℝ} (hC : C_Y.PosDef) (κ : ℝ)
    {x : EuclideanSpace ℝ ι} (hx : ∀ i, 0 < x i) :
    kappaLogNormalJointNLL m C_Y κ x = -Real.log (kappaLogNormalJointPDFReal m C_Y κ x) := by
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ Real.kappaLog κ (x i)
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (-(Fintype.card ι : ℝ)) := by positivity
  have hpdf : 0 < TauCeti.Probability.multivariateGaussianPDFReal m C_Y y := by
    rw [multivariateGaussianPDFReal_eq_exp_neg_mvnNegLogLik m hC y]; exact Real.exp_pos _
  have hjac : 0 < ∏ i : ι, (x i ^ (κ - 1) + x i ^ (-κ - 1)) :=
    Finset.prod_pos fun i _ ↦ by have := hx i; positivity
  rw [kappaLogNormalJointPDFReal_of_pos m C_Y κ hx,
    Real.log_mul (mul_pos h2 hpdf).ne' hjac.ne', Real.log_mul h2.ne' hpdf.ne',
    Real.log_rpow two_pos, log_multivariateGaussianPDFReal_eq_neg_mvnNegLogLik m hC y,
    Real.log_prod fun i _ ↦ by have := hx i; positivity, kappaLogNormalJointNLL_def]; ring

private lemma inv_smul_real {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {c : ℝ} (hc : c ≠ 0) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hdet : IsUnit A.det
  · refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul A hdet]
  · have hA0 : A.det = 0 := by simpa [isUnit_iff_ne_zero] using hdet
    have hcA : ¬ IsUnit (c • A).det := by rw [Matrix.det_smul, hA0, mul_zero]; exact not_isUnit_zero
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hcA, Matrix.nonsing_inv_apply_not_isUnit _ hdet,
      smul_zero]

/-- Specialization of `kappaLogNormalJointNLL` to constant mean `μ` and `C_Y = σ ^ 2 • ρ`. -/
theorem kappaLogNormalJointNLL_corrMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (ρ : Matrix ι ι ℝ) (κ : ℝ) (x : EuclideanSpace ℝ ι) :
    kappaLogNormalJointNLL (WithLp.toLp 2 fun _ ↦ μ) (σ ^ 2 • ρ) κ x =
      (1 / 2) * Real.log (σ ^ (2 * Fintype.card ι) * ρ.det) +
        (1 / (2 * σ ^ 2)) *
          ⟪(WithLp.toLp 2 fun i ↦ Real.kappaLog κ (x i)) - WithLp.toLp 2 (fun _ ↦ μ),
            ρ⁻¹.toEuclideanLin
              ((WithLp.toLp 2 fun i ↦ Real.kappaLog κ (x i)) -
                WithLp.toLp 2 (fun _ ↦ μ))⟫_ℝ +
        ((Fintype.card ι : ℝ) / 2) * Real.log (2 * Real.pi) + (Fintype.card ι : ℝ) * Real.log 2 -
        ∑ i : ι, Real.log (x i ^ (κ - 1) + x i ^ (-κ - 1)) := by
  let m : EuclideanSpace ℝ ι := WithLp.toLp 2 fun _ ↦ μ
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 fun i ↦ Real.kappaLog κ (x i)
  have hquad : ⟪y - m, (σ ^ 2 • ρ)⁻¹.toEuclideanLin (y - m)⟫_ℝ =
      (1 / σ ^ 2) * ⟪y - m, ρ⁻¹.toEuclideanLin (y - m)⟫_ℝ := by
    rw [inv_smul_real ρ (pow_ne_zero 2 hσ.ne'), map_smul, LinearMap.smul_apply,
      real_inner_smul_right, one_div]
  rw [kappaLogNormalJointNLL_def, mvnNegLogLik_def, Matrix.det_smul, ← pow_mul, hquad]; ring

/-- Isotropic reduction (`ρ = 1`): `kappaLogNormalJointNLL` equals `N * marginalNLL`. -/
theorem kappaLogNormalJointNLL_smul_one_eq_card_mul_marginalNLL {N : ℕ} (hN : N ≠ 0)
    (x : Fin N → ℝ) (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) (κ : ℝ) :
    kappaLogNormalJointNLL (WithLp.toLp 2 fun _ ↦ μ)
        (σ ^ 2 • (1 : Matrix (Fin N) (Fin N) ℝ)) κ (WithLp.toLp 2 x) =
      (N : ℝ) * kappaLogNormalMarginalNLL x μ σ κ := by
  rw [kappaLogNormalJointNLL_def, mvnNegLogLik_smul_one_eq_sum _ hσ.ne',
    kappaLogNormalMarginalNLL_def, Fintype.card_fin]
  have hlog : Real.log (2 * √(2 * Real.pi) * σ) =
      Real.log 2 + (Real.log (2 * Real.pi) + Real.log (σ ^ 2)) / 2 := by
    rw [mul_assoc, Real.log_mul two_ne_zero (by positivity),
      Real.log_mul (by positivity) hσ.ne', Real.log_sqrt (by positivity), Real.log_pow]; ring
  rw [Real.log_mul (by positivity) (pow_ne_zero 2 hσ.ne'), hlog]
  field_simp [Nat.cast_ne_zero.mpr hN]; ring

/-- **Disproof of literal Eq. (54) (L1375)**: at `N = 2, σ = 2, κ = 1, ρ = 1, x = ![1, 1]`,
both the `μ = 1` value and the `μ = 1` vs `μ = 0` difference refute Eq. (54). -/
theorem jointNLL_eq47_counterexample :
    let N : ℕ := 2; let σ : ℝ := 2; let κ : ℝ := 1; let ρ : Matrix (Fin N) (Fin N) ℝ := 1
    let x : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 ![1, 1]
    let eq47 := fun μ : ℝ ↦
      let m := WithLp.toLp 2 fun _ : Fin N ↦ μ
      let y := WithLp.toLp 2 fun i ↦ Real.kappaLog κ (x i)
      (1 / 2) * Real.log (σ ^ (2 * N) * ρ.det) +
        (1 / (2 * σ ^ (2 * N))) * ⟪y - m, ρ⁻¹.toEuclideanLin (y - m)⟫_ℝ +
        ((N : ℝ) / 2) * Real.log (2 * Real.pi) -
        ∑ i : Fin N, Real.log (x i ^ (κ - 1) + x i ^ (-κ - 1))
    let trueNLL := fun μ : ℝ ↦
      -Real.log (kappaLogNormalJointPDFReal (WithLp.toLp 2 fun _ ↦ μ) (σ ^ 2 • ρ) κ x)
    0 < N ∧ 0 < σ ∧ 0 < κ ∧ ρ.PosDef ∧ (∀ i, ρ i i = 1) ∧ (∀ i, 0 < x i) ∧
      eq47 1 ≠ trueNLL 1 ∧ (eq47 1 - eq47 0 = 1 / 16) ∧ (trueNLL 1 - trueNLL 0 = 1 / 4) ∧
      eq47 1 - eq47 0 ≠ trueNLL 1 - trueNLL 0 := by
  intro N σ κ ρ x eq47 trueNLL
  have hx : ∀ i, 0 < x i := fun i ↦ by fin_cases i <;> simp [x]
  have hρ : ρ.PosDef := Matrix.PosDef.one
  let y : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun i ↦ Real.kappaLog κ (x i)
  let m (μ : ℝ) : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 fun _ ↦ μ
  have htrue (μ : ℝ) : trueNLL μ = (1 / 2) * Real.log (σ ^ (2 * N) * ρ.det) +
      (1 / (2 * σ ^ 2)) * ⟪y - m μ, ρ⁻¹.toEuclideanLin (y - m μ)⟫_ℝ +
      ((N : ℝ) / 2) * Real.log (2 * Real.pi) + (N : ℝ) * Real.log 2 -
      ∑ i : Fin N, Real.log (x i ^ (κ - 1) + x i ^ (-κ - 1)) := by
    dsimp only [trueNLL, y, m]
    rw [← kappaLogNormalJointNLL_eq_neg_log_jointPDFReal _ (hρ.smul (by norm_num [σ])) κ hx,
      kappaLogNormalJointNLL_corrMatrix μ (by norm_num [σ]) ρ κ x, Fintype.card_fin]
  have hquad (μ : ℝ) : ⟪y - m μ, ρ⁻¹.toEuclideanLin (y - m μ)⟫_ℝ = 2 * μ ^ 2 := by
    have h1 : (1 : Matrix (Fin N) (Fin N) ℝ)⁻¹.toEuclideanLin (y - m μ) = y - m μ := by
      ext i; simp [Matrix.toEuclideanLin]
    simp only [ρ, h1, PiLp.inner_apply, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
    dsimp only [y, m, N, x, κ]; rw [Fin.sum_univ_two]; simp; ring
  have hdiff1 : trueNLL 1 - eq47 1 = 2 * Real.log 2 + 3 / 16 := by
    rw [htrue 1]; dsimp only [eq47]; rw [hquad 1]; norm_num [N, σ, κ]; ring
  have heq47_diff : eq47 1 - eq47 0 = 1 / 16 := by
    dsimp only [eq47]; rw [hquad 1, hquad 0]; norm_num [N, σ, κ]
  have htrue_diff : trueNLL 1 - trueNLL 0 = 1 / 4 := by
    rw [htrue 1, htrue 0, hquad 1, hquad 0]; norm_num [N, σ, κ]
  exact ⟨by omega, by norm_num [σ], by norm_num [κ], hρ, fun i ↦ by simp [ρ], hx,
    by linarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)], heq47_diff, htrue_diff, by linarith⟩

/-- Universal refutation of literal Eq. (54), even up to a `μ`-independent constant. -/
theorem not_jointNLL_eq47_universal :
    ¬ (∀ (N : ℕ) (σ κ : ℝ) (ρ : Matrix (Fin N) (Fin N) ℝ) (x : EuclideanSpace ℝ (Fin N)),
        0 < N → 0 < σ → 0 < κ → ρ.PosDef → (∀ i, ρ i i = 1) → (∀ i, 0 < x i) →
        ∃ C : ℝ, ∀ μ : ℝ,
          let m := WithLp.toLp 2 fun _ : Fin N ↦ μ
          let y := WithLp.toLp 2 fun i ↦ Real.kappaLog κ (x i)
          (1 / 2) * Real.log (σ ^ (2 * N) * ρ.det) +
            (1 / (2 * σ ^ (2 * N))) * ⟪y - m, ρ⁻¹.toEuclideanLin (y - m)⟫_ℝ +
            ((N : ℝ) / 2) * Real.log (2 * Real.pi) -
            ∑ i : Fin N, Real.log (x i ^ (κ - 1) + x i ^ (-κ - 1)) =
            -Real.log (kappaLogNormalJointPDFReal m (σ ^ 2 • ρ) κ x) + C) := by
  intro h; have hcw := jointNLL_eq47_counterexample
  rcases h 2 2 1 1 (WithLp.toLp 2 ![1, 1]) hcw.1 hcw.2.1 hcw.2.2.1 hcw.2.2.2.1 hcw.2.2.2.2.1
    hcw.2.2.2.2.2.1 with ⟨C, hC⟩
  have hsub := congrArg₂ (· - ·) (hC 1) (hC 0); dsimp only at hsub
  have heq : (1 / 16 : ℝ) = 1 / 4 := by linarith [hcw.2.2.2.2.2.2.2.1, hcw.2.2.2.2.2.2.2.2.1]
  norm_num at heq

/-- Non-vacuity witness for Section 5.2 on correlated `ρ = [[1, 1/2], [1/2, 1]]` and `![1, 2]`. -/
theorem jointNLL_nonvacuity :
    let N : ℕ := 2; let σ : ℝ := 2; let κ : ℝ := 1
    let ρ : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun i j ↦ if i = j then 1 else 1 / 2
    let x : EuclideanSpace ℝ (Fin N) := WithLp.toLp 2 ![1, 2]
    0 < N ∧ 0 < σ ∧ 0 < κ ∧ ρ.IsSymm ∧ ρ.PosDef ∧ (∀ i, ρ i i = 1) ∧ (∀ i, 0 < x i) ∧
      kappaLogNormalJointNLL (WithLp.toLp 2 fun _ ↦ 0) (σ ^ 2 • ρ) κ x =
        -Real.log (kappaLogNormalJointPDFReal (WithLp.toLp 2 fun _ ↦ 0) (σ ^ 2 • ρ) κ x) := by
  intro N σ κ ρ x
  have hones : (Matrix.of fun _ _ : Fin N ↦ (1 : ℝ)).PosSemidef :=
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.IsHermitian.ext fun _ _ ↦ rfl) fun v ↦ by
      have hsq : star v ⬝ᵥ ((Matrix.of fun _ _ : Fin N ↦ (1 : ℝ)) *ᵥ v) = (v 0 + v 1) ^ 2 := by
        dsimp only [N] at v ⊢
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, star_trivial, Matrix.of_apply]; ring
      rw [hsq]; exact sq_nonneg _
  have hρ : ρ.PosDef := by
    rw [show ρ = (1 / 2 : ℝ) • 1 + (1 / 2 : ℝ) • Matrix.of fun _ _ ↦ (1 : ℝ) by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [ρ]]
    exact (Matrix.PosDef.one.smul (by norm_num)).add_posSemidef (hones.smul (by norm_num))
  have hx : ∀ i, 0 < x i := fun i ↦ by fin_cases i <;> norm_num [x]
  exact ⟨by omega, by norm_num [σ], by norm_num [κ],
    by ext i j; fin_cases i <;> fin_cases j <;> simp [ρ], hρ, fun i ↦ by simp [ρ], hx,
    kappaLogNormalJointNLL_eq_neg_log_jointPDFReal _ (hρ.smul (by norm_num [σ])) κ hx⟩

/-! ### 3. Appendix D Hessian Matrix and Refutations (Eqs. 88–89) -/

/-- Auxiliary symmetric factor `s_{i;k} = (x ^ κ + x ^ (-κ)) / (2 * κ)` (L2236). -/
def kappaLogSymmFactor (κ x : ℝ) : ℝ := (x ^ κ + x ^ (-κ)) / (2 * κ)

/-- Definitional unfolding of `kappaLogSymmFactor`. -/
theorem kappaLogSymmFactor_def (κ x : ℝ) :
    kappaLogSymmFactor κ x = (x ^ κ + x ^ (-κ)) / (2 * κ) := by rfl

/-- Repaired Eq. (89) `(3, 3)` Hessian entry `∂²NLL / ∂κ²` (fixing the L2244 sign flip). -/
def kappaLogNormalNLLHessianKK {N : ℕ} (x : Fin N → ℝ) (μ σ κ : ℝ) : ℝ :=
  (1 / ((N : ℝ) * σ ^ 2)) *
    ∑ i : Fin N, (kappaLogSymmFactor κ (x i) * Real.log (x i) - Real.kappaLog κ (x i) / κ) ^ 2 +
  (1 / ((N : ℝ) * σ ^ 2)) *
    ∑ i : Fin N, (Real.kappaLog κ (x i) - μ) * (Real.log (x i) ^ 2 * Real.kappaLog κ (x i) -
      2 * Real.log (x i) / κ * kappaLogSymmFactor κ (x i) + 2 * Real.kappaLog κ (x i) / κ ^ 2) -
  (1 / (N : ℝ)) * ∑ i : Fin N, (Real.log (x i) ^ 2 -
    Real.log (x i) ^ 2 * (Real.kappaLog κ (x i)) ^ 2 / (kappaLogSymmFactor κ (x i)) ^ 2)

/-- Definitional unfolding of `kappaLogNormalNLLHessianKK`. -/
theorem kappaLogNormalNLLHessianKK_def {N : ℕ} (x : Fin N → ℝ) (μ σ κ : ℝ) :
    kappaLogNormalNLLHessianKK x μ σ κ =
      (1 / ((N : ℝ) * σ ^ 2)) * ∑ i : Fin N,
        (kappaLogSymmFactor κ (x i) * Real.log (x i) - Real.kappaLog κ (x i) / κ) ^ 2 +
      (1 / ((N : ℝ) * σ ^ 2)) * ∑ i : Fin N, (Real.kappaLog κ (x i) - μ) *
        (Real.log (x i) ^ 2 * Real.kappaLog κ (x i) - 2 * Real.log (x i) / κ *
          kappaLogSymmFactor κ (x i) + 2 * Real.kappaLog κ (x i) / κ ^ 2) -
      (1 / (N : ℝ)) * ∑ i : Fin N, (Real.log (x i) ^ 2 -
        Real.log (x i) ^ 2 * (Real.kappaLog κ (x i)) ^ 2 / (kappaLogSymmFactor κ (x i)) ^ 2) := by
  rfl

/-- Repaired Appendix D `3 × 3` symmetric Hessian matrix (Eqs. 88–89). -/
def kappaLogNormalNLLHessian {N : ℕ} (x : Fin N → ℝ) (μ σ κ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 / σ ^ 2
    | 0, 1 | 1, 0 => (2 * ∑ k : Fin N, (Real.kappaLog κ (x k) - μ)) / ((N : ℝ) * σ ^ 3)
    | 0, 2 | 2, 0 => (∑ k : Fin N, (-Real.log (x k) * kappaLogSymmFactor κ (x k) +
        Real.kappaLog κ (x k) / κ)) / ((N : ℝ) * σ ^ 2)
    | 1, 1 => (3 * ∑ k : Fin N, (Real.kappaLog κ (x k) - μ) ^ 2 - (N : ℝ) * σ ^ 2) /
        ((N : ℝ) * σ ^ 4)
    | 1, 2 | 2, 1 => (-2 * ∑ k : Fin N, (Real.kappaLog κ (x k) - μ) *
        (Real.log (x k) * kappaLogSymmFactor κ (x k) - Real.kappaLog κ (x k) / κ)) /
        ((N : ℝ) * σ ^ 3)
    | 2, 2 => kappaLogNormalNLLHessianKK x μ σ κ

/-- Definitional unfolding of `kappaLogNormalNLLHessian`. -/
theorem kappaLogNormalNLLHessian_def {N : ℕ} (x : Fin N → ℝ) (μ σ κ : ℝ) :
    kappaLogNormalNLLHessian x μ σ κ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 / σ ^ 2
      | 0, 1 | 1, 0 => (2 * ∑ k : Fin N, (Real.kappaLog κ (x k) - μ)) / ((N : ℝ) * σ ^ 3)
      | 0, 2 | 2, 0 => (∑ k : Fin N, (-Real.log (x k) * kappaLogSymmFactor κ (x k) +
          Real.kappaLog κ (x k) / κ)) / ((N : ℝ) * σ ^ 2)
      | 1, 1 => (3 * ∑ k : Fin N, (Real.kappaLog κ (x k) - μ) ^ 2 - (N : ℝ) * σ ^ 2) /
          ((N : ℝ) * σ ^ 4)
      | 1, 2 | 2, 1 => (-2 * ∑ k : Fin N, (Real.kappaLog κ (x k) - μ) *
          (Real.log (x k) * kappaLogSymmFactor κ (x k) - Real.kappaLog κ (x k) / κ)) /
          ((N : ℝ) * σ ^ 3)
      | 2, 2 => kappaLogNormalNLLHessianKK x μ σ κ := by rfl

/-- Symmetry `Hᵀ = H` of `kappaLogNormalNLLHessian`. -/
theorem kappaLogNormalNLLHessian_isSymm {N : ℕ} (x : Fin N → ℝ) (μ σ κ : ℝ) :
    (kappaLogNormalNLLHessian x μ σ κ).IsSymm := by
  ext i j; rw [Matrix.transpose_apply, kappaLogNormalNLLHessian_def]
  fin_cases i <;> fin_cases j <;> rfl

private lemma hasDerivAt_kappaLog_sub_mu {κ : ℝ} (hκ : κ ≠ 0) {x : ℝ} (hx : 0 < x) (μ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.kappaLog t x - μ)
      (Real.log x * kappaLogSymmFactor κ x - Real.kappaLog κ x / κ) κ :=
  ((hasDerivAt_kappaLog_param hκ hx).sub_const μ).congr_deriv (by rw [kappaLogSymmFactor_def]; ring)

private lemma hasDerivAt_kappaLogSymmFactor {κ : ℝ} (hκ : κ ≠ 0) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ kappaLogSymmFactor t x)
      (Real.log x * Real.kappaLog κ x - kappaLogSymmFactor κ x / κ) κ := by
  change HasDerivAt (fun t : ℝ ↦ (x ^ t + x ^ (-t)) / (2 * t)) _ κ
  have hnum := (HasDerivAt.const_rpow hx (hasDerivAt_id' κ)).fun_add
    (HasDerivAt.const_rpow hx (hasDerivAt_neg κ))
  refine (hnum.fun_div (by simpa using (hasDerivAt_id' κ).const_mul 2 :
    HasDerivAt (fun t ↦ 2 * t) 2 κ) (mul_ne_zero two_ne_zero hκ)).congr_deriv ?_
  rw [Real.kappaLog_of_ne_zero hκ, kappaLogSymmFactor_def]; field_simp [hκ]; ring

private lemma hasDerivAt_kappaLog_param_deriv {κ : ℝ} (hκ : κ ≠ 0) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.log x * kappaLogSymmFactor t x - Real.kappaLog t x / t)
      (Real.log x ^ 2 * Real.kappaLog κ x -
        2 * Real.log x / κ * kappaLogSymmFactor κ x + 2 * Real.kappaLog κ x / κ ^ 2) κ := by
  refine (((hasDerivAt_kappaLogSymmFactor hκ hx).const_mul (Real.log x)).fun_sub
    ((hasDerivAt_kappaLog_param hκ hx).fun_div (hasDerivAt_id' κ) hκ)).congr_deriv ?_
  rw [kappaLogSymmFactor_def, Real.kappaLog_of_ne_zero hκ]; field_simp [hκ]; ring

private lemma hasDerivAt_log_rpow_sum_param_deriv {κ : ℝ} (hκ : κ ≠ 0) {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun t : ℝ ↦ Real.log x * (x ^ (t - 1) - x ^ (-t - 1)) / (x ^ (t - 1) + x ^ (-t - 1)))
      (Real.log x ^ 2 -
        Real.log x ^ 2 * (Real.kappaLog κ x) ^ 2 / (kappaLogSymmFactor κ x) ^ 2) κ := by
  rw [show (fun t : ℝ ↦ Real.log x * (x ^ (t - 1) - x ^ (-t - 1)) / (x ^ (t - 1) + x ^ (-t - 1))) =
      fun t : ℝ ↦ Real.log x * ((x ^ t - x ^ (-t)) / (x ^ t + x ^ (-t))) from funext fun t ↦ by
    rw [Real.rpow_sub hx, Real.rpow_sub hx, Real.rpow_one]; field_simp [hx.ne']]
  have h1 := HasDerivAt.const_rpow hx (hasDerivAt_id' κ)
  have h2 := HasDerivAt.const_rpow hx (hasDerivAt_neg κ)
  have hpos : x ^ κ + x ^ (-κ) ≠ 0 := by positivity
  have hs0 : kappaLogSymmFactor κ x ≠ 0 := by
    rw [kappaLogSymmFactor_def]; exact div_ne_zero (by positivity) (mul_ne_zero two_ne_zero hκ)
  refine ((((h1.fun_sub h2).congr_deriv (by ring : _ = Real.log x * (x ^ κ + x ^ (-κ)))).fun_div
    ((h1.fun_add h2).congr_deriv (by ring : _ = Real.log x * (x ^ κ - x ^ (-κ))))
    hpos).const_mul (Real.log x)).congr_deriv ?_
  rw [kappaLogSymmFactor_def, Real.kappaLog_of_ne_zero hκ]; field_simp [hκ, hpos, hs0]

/-- Exact `(1, 1)` Hessian entry `∂²NLL / ∂μ² = 1 / σ^2` for `N ≠ 0` (repaired L2231). -/
theorem hasDerivAt_deriv_kappaLogNormalMarginalNLL_mu_mu {N : ℕ} (hN : N ≠ 0) (x : Fin N → ℝ)
    (μ σ κ : ℝ) :
    HasDerivAt (fun m : ℝ ↦ deriv (fun m' : ℝ ↦ kappaLogNormalMarginalNLL x m' σ κ) m)
      (1 / σ ^ 2) μ := by
  simp only [deriv_kappaLogNormalMarginalNLL_mu]
  have ht : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt (fun m ↦ Real.kappaLog κ (x i) - m) (-1) μ := fun i _ ↦ by
    simpa using (hasDerivAt_const μ (Real.kappaLog κ (x i))).fun_sub (hasDerivAt_id' μ)
  refine ((HasDerivAt.fun_sum ht).const_mul (-(1 / ((N : ℝ) * σ ^ 2)))).congr_deriv ?_
  simp only [Finset.sum_neg_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
  field_simp [Nat.cast_ne_zero.mpr hN]

/-- Exact `(1, 2)` Hessian entry `∂²NLL / ∂σ∂μ` for `σ ≠ 0` (L2231). -/
theorem hasDerivAt_deriv_kappaLogNormalMarginalNLL_mu_sigma {N : ℕ} (x : Fin N → ℝ) (μ : ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) (κ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ deriv (fun m : ℝ ↦ kappaLogNormalMarginalNLL x m s κ) μ)
      ((2 * ∑ i : Fin N, (Real.kappaLog κ (x i) - μ)) / ((N : ℝ) * σ ^ 3)) σ := by
  rw [show (fun s : ℝ ↦ deriv (fun m : ℝ ↦ kappaLogNormalMarginalNLL x m s κ) μ) =
      fun s ↦ (-(1 / (N : ℝ)) * ∑ i : Fin N, (Real.kappaLog κ (x i) - μ)) * (s ^ 2)⁻¹
    from funext fun s ↦ by rw [deriv_kappaLogNormalMarginalNLL_mu]; ring]
  exact ((hasDerivAt_inv_pow 2 hσ).const_mul _).congr_deriv (by ring)

/-- Exact `(2, 1)` Hessian entry `∂²NLL / ∂μ∂σ` for `σ ≠ 0` (L2231–2232). -/
theorem hasDerivAt_deriv_kappaLogNormalMarginalNLL_sigma_mu {N : ℕ} (x : Fin N → ℝ) (μ : ℝ)
    {σ : ℝ} (hσ : σ ≠ 0) (κ : ℝ) :
    HasDerivAt (fun m : ℝ ↦ deriv (fun s : ℝ ↦ kappaLogNormalMarginalNLL x m s κ) σ)
      ((2 * ∑ i : Fin N, (Real.kappaLog κ (x i) - μ)) / ((N : ℝ) * σ ^ 3)) μ := by
  simp only [deriv_kappaLogNormalMarginalNLL_sigma x _ hσ κ]
  refine ((hasDerivAt_const μ (1 / σ)).fun_sub ((HasDerivAt.fun_sum fun i _ ↦
    hasDerivAt_const_sub_sq (Real.kappaLog κ (x i)) μ).const_mul _)).congr_deriv ?_
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum]; ring

/-- Exact `(1, 3)` Hessian entry `∂²NLL / ∂κ∂μ` for `κ ≠ 0` and `0 < x i` (L2231). -/
theorem hasDerivAt_deriv_kappaLogNormalMarginalNLL_mu_kappa {N : ℕ} {x : Fin N → ℝ}
    (hx : ∀ i, 0 < x i) (μ σ : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ deriv (fun m : ℝ ↦ kappaLogNormalMarginalNLL x m σ t) μ)
      ((∑ i : Fin N, (-Real.log (x i) * kappaLogSymmFactor κ (x i) +
        Real.kappaLog κ (x i) / κ)) / ((N : ℝ) * σ ^ 2)) κ := by
  simp only [deriv_kappaLogNormalMarginalNLL_mu]
  refine ((HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_kappaLog_sub_mu hκ (hx i) μ).const_mul
    (-(1 / ((N : ℝ) * σ ^ 2)))).congr_deriv ?_
  rw [neg_mul, Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact `(3, 1)` Hessian entry `∂²NLL / ∂μ∂κ` for `κ ≠ 0` and `0 < x i` (L2231–2232). -/
theorem hasDerivAt_deriv_kappaLogNormalMarginalNLL_kappa_mu {N : ℕ} {x : Fin N → ℝ}
    (hx : ∀ i, 0 < x i) (μ σ : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    HasDerivAt (fun m : ℝ ↦ deriv (fun t : ℝ ↦ kappaLogNormalMarginalNLL x m σ t) κ)
      ((∑ i : Fin N, (-Real.log (x i) * kappaLogSymmFactor κ (x i) +
        Real.kappaLog κ (x i) / κ)) / ((N : ℝ) * σ ^ 2)) μ := by
  simp only [deriv_kappaLogNormalMarginalNLL_kappa hx _ σ hκ]
  have ht : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt (fun m ↦ (Real.kappaLog κ (x i) - m) *
        (Real.log (x i) * (x i ^ κ + x i ^ (-κ)) / (2 * κ) - Real.kappaLog κ (x i) / κ))
        (-Real.log (x i) * kappaLogSymmFactor κ (x i) + Real.kappaLog κ (x i) / κ) μ :=
    fun i _ ↦ ((((hasDerivAt_const μ (Real.kappaLog κ (x i))).fun_sub
      (hasDerivAt_id' μ)).mul_const _).congr_deriv
      (by rw [kappaLogSymmFactor_def]; ring))
  exact (((HasDerivAt.fun_sum ht).const_mul (1 / ((N : ℝ) * σ ^ 2))).sub_const
    _).congr_deriv (by ring)

/-- Exact `(2, 2)` Hessian entry `∂²NLL / ∂σ²` for `N ≠ 0` and `σ ≠ 0` (L2232). -/
theorem hasDerivAt_deriv_kappaLogNormalMarginalNLL_sigma_sigma {N : ℕ} (hN : N ≠ 0)
    (x : Fin N → ℝ) (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) (κ : ℝ) :
    HasDerivAt (fun s : ℝ ↦ deriv (fun s' : ℝ ↦ kappaLogNormalMarginalNLL x μ s' κ) s)
      ((3 * ∑ i : Fin N, (Real.kappaLog κ (x i) - μ) ^ 2 - (N : ℝ) * σ ^ 2) /
        ((N : ℝ) * σ ^ 4)) σ := by
  have hev : (fun s ↦ deriv (fun s' ↦ kappaLogNormalMarginalNLL x μ s' κ) s) =ᶠ[𝓝 σ]
      fun s ↦ 1 / s - (1 / (N : ℝ) * ∑ i : Fin N, (Real.kappaLog κ (x i) - μ) ^ 2) *
        (s ^ 3)⁻¹ := by
    filter_upwards [isOpen_ne.mem_nhds hσ] with s hs
    rw [deriv_kappaLogNormalMarginalNLL_sigma x μ hs κ]; ring
  have hfull := (by simpa [one_div] using hasDerivAt_inv hσ :
      HasDerivAt (fun s : ℝ ↦ (1 : ℝ) / s) _ σ).fun_sub
    ((hasDerivAt_inv_pow 3 hσ).const_mul
      (1 / (N : ℝ) * ∑ i : Fin N, (Real.kappaLog κ (x i) - μ) ^ 2))
  refine (hfull.congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [Nat.cast_ne_zero.mpr hN, hσ]; ring

/-- Exact `(2, 3)` Hessian entry `∂²NLL / ∂κ∂σ` for `σ ≠ 0`, `κ ≠ 0`, `0 < x i` (L2232). -/
theorem hasDerivAt_deriv_kappaLogNormalMarginalNLL_sigma_kappa {N : ℕ} {x : Fin N → ℝ}
    (hx : ∀ i, 0 < x i) (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) {κ : ℝ} (hκ : κ ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ deriv (fun s : ℝ ↦ kappaLogNormalMarginalNLL x μ s t) σ)
      ((-2 * ∑ i : Fin N, (Real.kappaLog κ (x i) - μ) *
        (Real.log (x i) * kappaLogSymmFactor κ (x i) - Real.kappaLog κ (x i) / κ)) /
          ((N : ℝ) * σ ^ 3)) κ := by
  simp only [deriv_kappaLogNormalMarginalNLL_sigma x μ hσ]
  have ht : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt (fun t ↦ (Real.kappaLog t (x i) - μ) ^ 2)
        (2 * ((Real.kappaLog κ (x i) - μ) *
          (Real.log (x i) * kappaLogSymmFactor κ (x i) - Real.kappaLog κ (x i) / κ))) κ :=
    fun i _ ↦ ((hasDerivAt_kappaLog_sub_mu hκ (hx i) μ).fun_pow 2).congr_deriv
      (by simp only [Nat.cast_ofNat]; ring)
  refine ((hasDerivAt_const κ (1 / σ)).fun_sub
    ((HasDerivAt.fun_sum ht).const_mul (1 / ((N : ℝ) * σ ^ 3)))).congr_deriv ?_
  rw [← Finset.mul_sum]; ring

/-- Exact `(3, 2)` Hessian entry `∂²NLL / ∂σ∂κ` for `σ ≠ 0`, `κ ≠ 0`, `0 < x i` (L2232). -/
theorem hasDerivAt_deriv_kappaLogNormalMarginalNLL_kappa_sigma {N : ℕ} {x : Fin N → ℝ}
    (hx : ∀ i, 0 < x i) (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) {κ : ℝ} (hκ : κ ≠ 0) :
    HasDerivAt (fun s : ℝ ↦ deriv (fun t : ℝ ↦ kappaLogNormalMarginalNLL x μ s t) κ)
      ((-2 * ∑ i : Fin N, (Real.kappaLog κ (x i) - μ) *
        (Real.log (x i) * kappaLogSymmFactor κ (x i) - Real.kappaLog κ (x i) / κ)) /
          ((N : ℝ) * σ ^ 3)) σ := by
  let c₁ : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N, (Real.kappaLog κ (x i) - μ) *
    (Real.log (x i) * kappaLogSymmFactor κ (x i) - Real.kappaLog κ (x i) / κ)
  let c₂ : ℝ := (1 / (N : ℝ)) * ∑ i : Fin N,
    Real.log (x i) * (x i ^ (κ - 1) - x i ^ (-κ - 1)) / (x i ^ (κ - 1) + x i ^ (-κ - 1))
  rw [show (fun s : ℝ ↦ deriv (fun t : ℝ ↦ kappaLogNormalMarginalNLL x μ s t) κ) =
      fun s ↦ c₁ * (s ^ 2)⁻¹ - c₂ from funext fun s ↦ by
    rw [deriv_kappaLogNormalMarginalNLL_kappa hx μ s hκ]
    simp only [c₁, c₂, kappaLogSymmFactor_def, mul_div_assoc]; ring]
  exact (((hasDerivAt_inv_pow 2 hσ).const_mul c₁).sub_const c₂).congr_deriv (by
    dsimp only [c₁]; norm_num; ring)

/-- Exact `(3, 3)` Hessian entry `∂²NLL / ∂κ²` for `κ ≠ 0` and `0 < x i` (repaired Eq. 89). -/
theorem hasDerivAt_deriv_kappaLogNormalMarginalNLL_kappa_kappa {N : ℕ} {x : Fin N → ℝ}
    (hx : ∀ i, 0 < x i) (μ σ : ℝ) {κ : ℝ} (hκ : κ ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ deriv (fun t' : ℝ ↦ kappaLogNormalMarginalNLL x μ σ t') t)
      (kappaLogNormalNLLHessianKK x μ σ κ) κ := by
  have hev : (fun t ↦ deriv (fun t' ↦ kappaLogNormalMarginalNLL x μ σ t') t) =ᶠ[𝓝 κ] fun t ↦
      (1 / ((N : ℝ) * σ ^ 2)) * ∑ i : Fin N, (Real.kappaLog t (x i) - μ) *
        (Real.log (x i) * kappaLogSymmFactor t (x i) - Real.kappaLog t (x i) / t) -
      (1 / (N : ℝ)) * ∑ i : Fin N, Real.log (x i) * (x i ^ (t - 1) - x i ^ (-t - 1)) /
        (x i ^ (t - 1) + x i ^ (-t - 1)) := by
    filter_upwards [isOpen_ne.mem_nhds hκ] with t ht
    rw [deriv_kappaLogNormalMarginalNLL_kappa hx μ σ ht]
    simp only [kappaLogSymmFactor_def, mul_div_assoc]
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      HasDerivAt (fun t ↦ (Real.kappaLog t (x i) - μ) *
        (Real.log (x i) * kappaLogSymmFactor t (x i) - Real.kappaLog t (x i) / t))
        ((kappaLogSymmFactor κ (x i) * Real.log (x i) - Real.kappaLog κ (x i) / κ) ^ 2 +
          (Real.kappaLog κ (x i) - μ) * (Real.log (x i) ^ 2 * Real.kappaLog κ (x i) -
            2 * Real.log (x i) / κ * kappaLogSymmFactor κ (x i) +
            2 * Real.kappaLog κ (x i) / κ ^ 2)) κ := fun i _ ↦
    ((hasDerivAt_kappaLog_sub_mu hκ (hx i) μ).fun_mul
      (hasDerivAt_kappaLog_param_deriv hκ (hx i))).congr_deriv (by ring)
  refine ((((HasDerivAt.fun_sum h1).const_mul (1 / ((N : ℝ) * σ ^ 2))).fun_sub
    ((HasDerivAt.fun_sum fun i _ ↦ hasDerivAt_log_rpow_sum_param_deriv hκ (hx i)).const_mul
      (1 / (N : ℝ)))).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [kappaLogNormalNLLHessianKK_def, Finset.sum_add_distrib, mul_add]

/-- Every `(i, j)` entry of `kappaLogNormalNLLHessian` equals the iterated partial derivative of
`kappaLogNormalMarginalNLL` when `N ≠ 0`, `σ ≠ 0`, `κ ≠ 0`, and `0 < x k`. -/
theorem kappaLogNormalNLLHessian_eq_second_derivs {N : ℕ} (hN : N ≠ 0) {x : Fin N → ℝ}
    (hx : ∀ i, 0 < x i) (μ : ℝ) {σ : ℝ} (hσ : σ ≠ 0) {κ : ℝ} (hκ : κ ≠ 0) :
    let H := kappaLogNormalNLLHessian x μ σ κ
    H 0 0 = deriv (fun m ↦ deriv (fun m' ↦ kappaLogNormalMarginalNLL x m' σ κ) m) μ ∧
      H 0 1 = deriv (fun s ↦ deriv (fun m ↦ kappaLogNormalMarginalNLL x m s κ) μ) σ ∧
      H 1 0 = deriv (fun m ↦ deriv (fun s ↦ kappaLogNormalMarginalNLL x m s κ) σ) μ ∧
      H 0 2 = deriv (fun t ↦ deriv (fun m ↦ kappaLogNormalMarginalNLL x m σ t) μ) κ ∧
      H 2 0 = deriv (fun m ↦ deriv (fun t ↦ kappaLogNormalMarginalNLL x m σ t) κ) μ ∧
      H 1 1 = deriv (fun s ↦ deriv (fun s' ↦ kappaLogNormalMarginalNLL x μ s' κ) s) σ ∧
      H 1 2 = deriv (fun t ↦ deriv (fun s ↦ kappaLogNormalMarginalNLL x μ s t) σ) κ ∧
      H 2 1 = deriv (fun s ↦ deriv (fun t ↦ kappaLogNormalMarginalNLL x μ s t) κ) σ ∧
      H 2 2 = deriv (fun t ↦ deriv (fun t' ↦ kappaLogNormalMarginalNLL x μ σ t') t) κ :=
  ⟨(hasDerivAt_deriv_kappaLogNormalMarginalNLL_mu_mu hN x μ σ κ).deriv.symm,
   (hasDerivAt_deriv_kappaLogNormalMarginalNLL_mu_sigma x μ hσ κ).deriv.symm,
   (hasDerivAt_deriv_kappaLogNormalMarginalNLL_sigma_mu x μ hσ κ).deriv.symm,
   (hasDerivAt_deriv_kappaLogNormalMarginalNLL_mu_kappa hx μ σ hκ).deriv.symm,
   (hasDerivAt_deriv_kappaLogNormalMarginalNLL_kappa_mu hx μ σ hκ).deriv.symm,
   (hasDerivAt_deriv_kappaLogNormalMarginalNLL_sigma_sigma hN x μ hσ κ).deriv.symm,
   (hasDerivAt_deriv_kappaLogNormalMarginalNLL_sigma_kappa hx μ hσ hκ).deriv.symm,
   (hasDerivAt_deriv_kappaLogNormalMarginalNLL_kappa_sigma hx μ hσ hκ).deriv.symm,
   (hasDerivAt_deriv_kappaLogNormalMarginalNLL_kappa_kappa hx μ σ hκ).deriv.symm⟩

/-- **Disproof of literal Eq. (88) L2231 `H_{1,1} = 1 / (N * σ ^ 2)`**
at `N = 2, x = ![1, 2]`. -/
theorem hessian_H11_counterexample :
    let N : ℕ := 2; let x : Fin N → ℝ := ![1, 2]; let μ : ℝ := 0; let σ : ℝ := 1; let κ : ℝ := 1
    0 < N ∧ (∀ i, 0 < x i) ∧ 0 < σ ∧ 0 < κ ∧
      deriv (fun m : ℝ ↦ deriv (fun m' : ℝ ↦ kappaLogNormalMarginalNLL x m' σ κ) m) μ = 1 ∧
      1 / ((N : ℝ) * σ ^ 2) = 1 / 2 ∧
      deriv (fun m : ℝ ↦ deriv (fun m' : ℝ ↦ kappaLogNormalMarginalNLL x m' σ κ) m) μ ≠
        1 / ((N : ℝ) * σ ^ 2) := by
  intro N x μ σ κ
  have hx : ∀ i : Fin N, 0 < x i := fun i ↦ by fin_cases i <;> norm_num [x]
  have h11 : deriv (fun m : ℝ ↦ deriv (fun m' : ℝ ↦ kappaLogNormalMarginalNLL x m' σ κ) m) μ = 1 :=
    by rw [(hasDerivAt_deriv_kappaLogNormalMarginalNLL_mu_mu (by omega : N ≠ 0) x μ σ κ).deriv]
       norm_num [σ]
  have hlit : 1 / ((N : ℝ) * σ ^ 2) = 1 / 2 := by norm_num [N, σ]
  exact ⟨by omega, hx, one_pos, one_pos, h11, hlit, by rw [h11, hlit]; norm_num⟩

/-- Universal refutation of literal Eq. (88) L2231 `H_{1,1} = 1 / (N * σ ^ 2)`. -/
theorem not_hessian_H11_eq_literal :
    ¬ (∀ (N : ℕ) (x : Fin N → ℝ) (μ σ κ : ℝ),
        0 < N → (∀ i, 0 < x i) → 0 < σ → 0 < κ →
        deriv (fun m : ℝ ↦ deriv (fun m' : ℝ ↦ kappaLogNormalMarginalNLL x m' σ κ) m) μ =
          1 / ((N : ℝ) * σ ^ 2)) := by
  intro h; have hc := hessian_H11_counterexample
  exact hc.2.2.2.2.2.2 (h 2 ![1, 2] 0 1 1 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1)

/-- **Disproof of literal L2244 Eq. (89) line 3 sign flip** at `N = 1, x = ![2]`. -/
theorem hessian_eq80_counterexample :
    let N : ℕ := 1; let x : Fin N → ℝ := ![2]; let μ : ℝ := 0; let σ : ℝ := 1; let κ : ℝ := 1
    let literalEq80 : ℝ :=
      (1 / ((N : ℝ) * σ ^ 2)) * ∑ i : Fin N,
        (kappaLogSymmFactor κ (x i) * Real.log (x i) - Real.kappaLog κ (x i) / κ) ^ 2 +
      (1 / ((N : ℝ) * σ ^ 2)) * ∑ i : Fin N, (Real.kappaLog κ (x i) - μ) *
        (Real.log (x i) ^ 2 * Real.kappaLog κ (x i) - 2 * Real.log (x i) / κ *
          kappaLogSymmFactor κ (x i) + 2 * Real.kappaLog κ (x i) / κ ^ 2) -
      (1 / (N : ℝ)) * ∑ i : Fin N, (-(Real.log (x i) ^ 2) +
        Real.log (x i) ^ 2 * (Real.kappaLog κ (x i)) ^ 2 / (kappaLogSymmFactor κ (x i)) ^ 2)
    0 < N ∧ (∀ i, 0 < x i) ∧ 0 < σ ∧ 0 < κ ∧
      literalEq80 -
          deriv (fun t : ℝ ↦ deriv (fun t' : ℝ ↦ kappaLogNormalMarginalNLL x μ σ t') t) κ =
        (32 / 25 : ℝ) * Real.log 2 ^ 2 ∧
      deriv (fun t : ℝ ↦ deriv (fun t' : ℝ ↦ kappaLogNormalMarginalNLL x μ σ t') t) κ ≠
        literalEq80 := by
  intro N x μ σ κ literalEq80
  have hx : ∀ i : Fin N, 0 < x i := fun i ↦ by fin_cases i; norm_num [x]
  have h33 := (hasDerivAt_deriv_kappaLogNormalMarginalNLL_kappa_kappa hx μ σ one_ne_zero).deriv
  have hs : kappaLogSymmFactor 1 2 = 5 / 4 := by rw [kappaLogSymmFactor_def]; norm_num
  have hdiff : literalEq80 -
      deriv (fun t : ℝ ↦ deriv (fun t' : ℝ ↦ kappaLogNormalMarginalNLL x μ σ t') t) κ =
      (32 / 25 : ℝ) * Real.log 2 ^ 2 := by
    rw [h33, kappaLogNormalNLLHessianKK_def]; dsimp only [literalEq80, N, x, μ, σ, κ]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, Real.kappaLog_one_two, hs]; ring
  have hpos : 0 < (32 / 25 : ℝ) * Real.log 2 ^ 2 := by
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity
  exact ⟨by omega, hx, one_pos, one_pos, hdiff, by linarith⟩

/-- Universal refutation of literal L2244 Eq. (89) line 3. -/
theorem not_hessian_eq80_eq_literal :
    ¬ (∀ (N : ℕ) (x : Fin N → ℝ) (μ σ κ : ℝ),
        0 < N → (∀ i, 0 < x i) → 0 < σ → 0 < κ →
        deriv (fun t : ℝ ↦ deriv (fun t' : ℝ ↦ kappaLogNormalMarginalNLL x μ σ t') t) κ =
          (1 / ((N : ℝ) * σ ^ 2)) * ∑ i : Fin N,
            (kappaLogSymmFactor κ (x i) * Real.log (x i) - Real.kappaLog κ (x i) / κ) ^ 2 +
          (1 / ((N : ℝ) * σ ^ 2)) * ∑ i : Fin N, (Real.kappaLog κ (x i) - μ) *
            (Real.log (x i) ^ 2 * Real.kappaLog κ (x i) - 2 * Real.log (x i) / κ *
              kappaLogSymmFactor κ (x i) + 2 * Real.kappaLog κ (x i) / κ ^ 2) -
          (1 / (N : ℝ)) * ∑ i : Fin N, (-(Real.log (x i) ^ 2) +
            Real.log (x i) ^ 2 * (Real.kappaLog κ (x i)) ^ 2 /
              (kappaLogSymmFactor κ (x i)) ^ 2)) := by
  intro h; have hc := hessian_eq80_counterexample
  exact hc.2.2.2.2.2 (h 1 ![2] 0 1 1 hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1)

/-- Non-vacuity witness for Appendix D matching `kappaLogNormalNLLHessian`. -/
theorem appendixD_nonvacuity :
    ∃ (N : ℕ) (x : Fin N → ℝ) (μ σ κ : ℝ),
      0 < N ∧ (∀ i, 0 < x i) ∧ 0 < σ ∧ 0 < κ ∧
        (kappaLogNormalNLLHessian x μ σ κ) 0 0 =
          deriv (fun m ↦ deriv (fun m' ↦ kappaLogNormalMarginalNLL x m' σ κ) m) μ ∧
        (kappaLogNormalNLLHessian x μ σ κ) 2 2 =
          deriv (fun t ↦ deriv (fun t' ↦ kappaLogNormalMarginalNLL x μ σ t') t) κ := by
  have hx : ∀ i : Fin 2, 0 < (![1, 2] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  have hH := kappaLogNormalNLLHessian_eq_second_derivs (by omega : (2 : ℕ) ≠ 0) hx 0 one_ne_zero
    one_ne_zero
  exact ⟨2, ![1, 2], 0, 1, 1, by omega, hx, one_pos, one_pos, hH.1, hH.2.2.2.2.2.2.2.2⟩

end Papers.arxiv_2505_14713
