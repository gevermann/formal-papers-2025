module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, Krishna
   Jagannathan, "Learning to Transmit Over Unknown Erasure Channels with Empirical Erasure Rate
   Feedback", arXiv:2507.08599 (v3), https://arxiv.org/abs/2507.08599v3. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08599.EttStepError

import PaperLib.Probability.CentralLimitTheorem.BinomialLocal
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Estimate-then-Transmit Normalized Throughput, Binomial Telescoping, and Gaussian Integral

Formalization of the step-function normalized throughput analysis in Section 3.1 and Appendix B
of *Learning to Transmit Over Unknown Erasure Channels with Empirical Erasure Rate Feedback*
(`arXiv:2507.08599v3`):

1. **Normalized throughput $F_s$ and exact binomial telescoping**: factorization
   `stepSuccessBits = (T - Te) * normThroughputFs`, filtered-sum representation, and exact
   single-step and interval binomial telescoping identities (`sub_mean_mul_binomialPMF_eq`,
   `sum_sub_mean_mul_binomialPMF`, `sum_rate_mul_binomialPMF_eq`).
2. **Continuous Gaussian throughput integral (Appendix B)**: closed-form evaluation of
   `gaussianThroughputIntegral`, its global lower bound by `leadingThroughputFs` (Lemma B.0.1), and
   its $O((T - T_e) / T_e^{3/2})$ tail remainder bound against `leadingSuccessBitsOfBackoff`.
3. **Non-asymptotic $O((T - T_e) / \sqrt{T_e})$ bound and $\Theta(T_e^{-1/2})$ lower bound**:
   explicit $O(1 / \sqrt{T_e})$ error bound for `normThroughputFs` and `stepSuccessBits` using the
   Petrov local limit theorem (`abs_binomialPMF_sub_gaussian_le`), and exact evaluation at
   $\delta = 1 / 2$, $b = 0$, $T_e = 2m$ ($m \ge 1$) showing a $\Theta(T_e^{-1/2})$ gap between the
   discrete sum and the Gaussian plug-in leading formula.

## Main declarations

- `Papers.arxiv_2507_08599.stepSuccessBits_eq_mul_normThroughputFs`,
  `Papers.arxiv_2507_08599.normThroughputFs_eq_sum_filter`,
  `Papers.arxiv_2507_08599.sub_mean_mul_binomialPMF_eq`,
  `Papers.arxiv_2507_08599.sum_sub_mean_mul_binomialPMF`,
  `Papers.arxiv_2507_08599.sum_rate_mul_binomialPMF_eq`,
  `Papers.arxiv_2507_08599.gaussianThroughputIntegral`,
  `Papers.arxiv_2507_08599.gaussianThroughputIntegral_def`,
  `Papers.arxiv_2507_08599.gaussianThroughputIntegral_eq`,
  `Papers.arxiv_2507_08599.leadingThroughputFs_le_gaussianThroughputIntegral`,
  `Papers.arxiv_2507_08599.abs_mul_gaussianThroughputIntegral_sub_leadingSuccessBitsOfBackoff_le`,
  `Papers.arxiv_2507_08599.leadingSuccessBits_gaussianEffectiveErrProb_eq`,
  `Papers.arxiv_2507_08599.abs_binomialPMF_sub_gaussian_le`,
  `Papers.arxiv_2507_08599.abs_normThroughputFs_sub_leadingThroughputFs_le`,
  `Papers.arxiv_2507_08599.abs_stepSuccessBits_sub_leadingSuccessBitsOfBackoff_le`,
  `Papers.arxiv_2507_08599.normThroughputFs_half_even_zero`,
  `Papers.arxiv_2507_08599.leadingThroughputFs_half_even_zero`,
  `not_exists_normThroughputFs_sub_leadingThroughputFs_le_inv_rpow_three_halves`,
  `Papers.arxiv_2507_08599.not_exists_eventually_stepSuccessBits_sub_inv_rpow_three_halves`

## Source correspondence

- `3.1_exploration_exploitation.tex`:
  `\label{thm:exp_exploration}`, `\label{eqn:NNN_expression}`.
- `appendix_proof_of_theorems.tex`:
  `\label{appendix:appendix_2}`, `\label{eqn:F_s_expression}`.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology unitInterval

namespace Papers.arxiv_2507_08599

/-! ### Normalized Throughput $F_s$, Binomial Telescoping, and Gaussian Integral -/

/-- Under the step function approximation, `stepSuccessBits` factors as
$(T - T_e) \cdot F_s(b, \delta, T_e)$. -/
theorem stepSuccessBits_eq_mul_normThroughputFs (δ : unitInterval) (T Te : ℕ) (b : ℝ) :
    stepSuccessBits δ T Te b = ((T - Te : ℕ) : ℝ) * normThroughputFs δ Te b := by
  rw [stepSuccessBits_def, expectedSuccessBits_def, normThroughputFs_def]
  congr 1

/-- For $\delta < 1$ and $T_e > 0$, `normThroughputFs` equals the sum of
$(1 - k / T_e - b) f_K(k)$ over $T_e(\delta - b) \le k \le T_e(1 - b)$. -/
theorem normThroughputFs_eq_sum_filter {δ : unitInterval} (hδ1 : (δ : ℝ) < 1) {Te : ℕ}
    (hTe : 0 < Te) (b : ℝ) :
    normThroughputFs δ Te b =
      ∑ k ∈ (Finset.range (Te + 1)).filter
        (fun k : ℕ ↦ (Te : ℝ) * ((δ : ℝ) - b) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (Te : ℝ) * (1 - b)),
        (1 - (k : ℝ) / (Te : ℝ) - b) * binomialPMF Te δ k := by
  have hTe_pos : (0 : ℝ) < (Te : ℝ) := Nat.cast_pos.mpr hTe
  rw [normThroughputFs_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  split_ifs with h
  · rcases h with ⟨h1, h2⟩
    have hstep0 : stepErrProb δ 0 (empiricalRate Te k b) = 0 :=
      (stepErrProb_empiricalRate_eq_zero_iff hδ1 hTe 0 k b).mpr h1
    have hrate_nn : 0 ≤ 1 - (k : ℝ) / (Te : ℝ) - b := by
      have : (k : ℝ) / (Te : ℝ) ≤ 1 - b := (div_le_iff₀ hTe_pos).mpr (by linarith)
      linarith
    rw [hstep0, sub_zero, mul_one, empiricalRate_def, max_eq_right hrate_nn, mul_comm]
  · by_cases h1 : (Te : ℝ) * ((δ : ℝ) - b) ≤ (k : ℝ)
    · have h2 : ¬ (k : ℝ) ≤ (Te : ℝ) * (1 - b) := fun h2 ↦ h ⟨h1, h2⟩
      have hrate_neg : 1 - (k : ℝ) / (Te : ℝ) - b ≤ 0 := by
        have : 1 - b < (k : ℝ) / (Te : ℝ) := (lt_div_iff₀ hTe_pos).mpr (by linarith)
        linarith
      rw [empiricalRate_def, max_eq_left hrate_neg, mul_zero]
    · have hstep1 : stepErrProb δ 0 (empiricalRate Te k b) = 1 :=
        (stepErrProb_empiricalRate_eq_one_iff hδ1 hTe 0 k b).mpr (not_le.mp h1)
      rw [hstep1, sub_self, mul_zero, zero_mul]

/-- Single-step binomial telescoping identity:
$(k - T_e \delta) f_K(k) = k(1 - \delta) f_K(k) - (k + 1)(1 - \delta) f_K(k + 1)$. -/
theorem sub_mean_mul_binomialPMF_eq (Te : ℕ) (δ : unitInterval) (k : ℕ) :
    ((k : ℝ) - (Te : ℝ) * (δ : ℝ)) * binomialPMF Te δ k =
      (k : ℝ) * (1 - (δ : ℝ)) * binomialPMF Te δ k -
        ((k + 1 : ℕ) : ℝ) * (1 - (δ : ℝ)) * binomialPMF Te δ (k + 1) := by
  have hstep : ((Te : ℝ) - (k : ℝ)) * (δ : ℝ) * binomialPMF Te δ k =
      ((k + 1 : ℕ) : ℝ) * (1 - (δ : ℝ)) * binomialPMF Te δ (k + 1) := by
    rw [binomialPMF_def, binomialPMF_def]
    rcases lt_trichotomy k Te with hlt | rfl | hgt
    · have hchoose : (Te.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) =
          (Te.choose k : ℝ) * ((Te : ℝ) - (k : ℝ)) := by
        have hnat := Nat.choose_succ_right_eq Te k
        have hcast : ((Te.choose (k + 1) * (k + 1) : ℕ) : ℝ) =
            ((Te.choose k * (Te - k) : ℕ) : ℝ) := by exact_mod_cast hnat
        simpa [Nat.cast_sub hlt.le] using hcast
      have hsub : Te - k = (Te - (k + 1)) + 1 := by omega
      rw [hsub, pow_succ, pow_succ]
      linear_combination
        -(δ : ℝ) ^ k * (δ : ℝ) * (1 - (δ : ℝ)) ^ (Te - (k + 1)) * (1 - (δ : ℝ)) * hchoose
    · simp
    · simp [Nat.choose_eq_zero_of_lt hgt,
        Nat.choose_eq_zero_of_lt (hgt.trans (lt_add_one k))]
  linarith

/-- Telescoping sum of $(k - T_e \delta) f_K(k)$ over `Finset.Ico k₁ (k₂ + 1)`. -/
theorem sum_sub_mean_mul_binomialPMF (Te : ℕ) (δ : unitInterval) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂ + 1) :
    (∑ k ∈ Finset.Ico k₁ (k₂ + 1), ((k : ℝ) - (Te : ℝ) * (δ : ℝ)) * binomialPMF Te δ k) =
      (k₁ : ℝ) * (1 - (δ : ℝ)) * binomialPMF Te δ k₁ -
        ((k₂ + 1 : ℕ) : ℝ) * (1 - (δ : ℝ)) * binomialPMF Te δ (k₂ + 1) := by
  let f : ℕ → ℝ := fun k ↦ (k : ℝ) * (1 - (δ : ℝ)) * binomialPMF Te δ k
  have hcongr : (∑ k ∈ Finset.Ico k₁ (k₂ + 1),
      ((k : ℝ) - (Te : ℝ) * (δ : ℝ)) * binomialPMF Te δ k) =
      ∑ k ∈ Finset.Ico k₁ (k₂ + 1), (f k - f (k + 1)) :=
    Finset.sum_congr rfl fun k _ ↦ sub_mean_mul_binomialPMF_eq Te δ k
  rw [hcongr, Finset.sum_Ico_eq_sum_range]
  have htel := Finset.sum_range_sub' (fun i ↦ f (k₁ + i)) (k₂ + 1 - k₁)
  simpa only [f, add_assoc, add_zero, Nat.add_sub_of_le hk] using htel

/-- Exact closed-form identity for $\sum_{k = k_1}^{k_2} (1 - k / T_e - b) f_K(k)$ via binomial
telescoping. -/
theorem sum_rate_mul_binomialPMF_eq {Te : ℕ} (hTe : 0 < Te) (δ : unitInterval) (b : ℝ)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂ + 1) :
    (∑ k ∈ Finset.Ico k₁ (k₂ + 1), (1 - (k : ℝ) / (Te : ℝ) - b) * binomialPMF Te δ k) =
      (1 - (δ : ℝ) - b) * (∑ k ∈ Finset.Ico k₁ (k₂ + 1), binomialPMF Te δ k) -
        ((k₁ : ℝ) / (Te : ℝ)) * (1 - (δ : ℝ)) * binomialPMF Te δ k₁ +
        (((k₂ + 1 : ℕ) : ℝ) / (Te : ℝ)) * (1 - (δ : ℝ)) * binomialPMF Te δ (k₂ + 1) := by
  have hTe_ne : (Te : ℝ) ≠ 0 := (Nat.cast_pos.mpr hTe).ne'
  have hsplit : (∑ k ∈ Finset.Ico k₁ (k₂ + 1),
      (1 - (k : ℝ) / (Te : ℝ) - b) * binomialPMF Te δ k) =
      (1 - (δ : ℝ) - b) * (∑ k ∈ Finset.Ico k₁ (k₂ + 1), binomialPMF Te δ k) -
        (Te : ℝ)⁻¹ * ∑ k ∈ Finset.Ico k₁ (k₂ + 1),
          ((k : ℝ) - (Te : ℝ) * (δ : ℝ)) * binomialPMF Te δ k := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    field_simp [hTe_ne]; ring
  rw [hsplit, sum_sub_mean_mul_binomialPMF Te δ hk]
  field_simp [hTe_ne]; ring

/-- Continuous Gaussian integral approximation to the normalized throughput $F_s$:
$\int_{-b\sqrt{T_e / (\delta(1 - \delta))}}^{(1 - \delta - b)\sqrt{T_e / (\delta(1 - \delta))}}
\left(-\sqrt{\frac{\delta(1 - \delta)}{T_e}} u + (1 - \delta - b)\right)
\frac{e^{-u^2 / 2}}{\sqrt{2\pi}}\,\mathrm{d}u$. -/
@[expose]
def gaussianThroughputIntegral (δ : unitInterval) (Te : ℝ) (b : ℝ) : ℝ :=
  ∫ u in (-b * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ)))))..
    ((1 - (δ : ℝ) - b) * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ))))),
    (-Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te) * u + (1 - (δ : ℝ) - b)) *
      (Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * Real.pi))

/-- Definitional unfolding of `gaussianThroughputIntegral`. -/
theorem gaussianThroughputIntegral_def (δ : unitInterval) (Te : ℝ) (b : ℝ) :
    gaussianThroughputIntegral δ Te b =
      ∫ u in (-b * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ)))))..
        ((1 - (δ : ℝ) - b) * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ))))),
        (-Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te) * u + (1 - (δ : ℝ) - b)) *
          (Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * Real.pi)) := rfl

/-- Exact closed form of `gaussianThroughputIntegral` for $\delta \in (0, 1)$ and $T_e > 0$. -/
theorem gaussianThroughputIntegral_eq {δ : unitInterval} (hδ0 : 0 < (δ : ℝ))
    (hδ1 : (δ : ℝ) < 1) {Te : ℝ} (hTe : 0 < Te) (b : ℝ) :
    gaussianThroughputIntegral δ Te b =
      Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te)) *
        (Real.exp (-((1 - (δ : ℝ) - b) ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ))))) -
          Real.exp (-(b ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ)))))) +
      (1 - (δ : ℝ) - b) *
        ((1 - gaussianQ (b * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ)))))) -
          gaussianQ ((1 - (δ : ℝ) - b) * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ)))))) := by
  have hσ_pos : 0 < (δ : ℝ) * (1 - (δ : ℝ)) := mul_pos hδ0 (sub_pos.mpr hδ1)
  let c₁ : ℝ := Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te)
  let c₂ : ℝ := 1 - (δ : ℝ) - b
  let u₁ : ℝ := -b * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ))))
  let u₂ : ℝ := (1 - (δ : ℝ) - b) * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ))))
  let F : ℝ → ℝ := fun u ↦ (c₁ / Real.sqrt (2 * Real.pi)) * Real.exp (-u ^ 2 / 2) -
    c₂ * gaussianQ u
  have hd : ∀ u ∈ Set.uIcc u₁ u₂,
      HasDerivAt F ((-c₁ * u + c₂) * (Real.exp (-u ^ 2 / 2) / Real.sqrt (2 * Real.pi))) u := by
    intro u _
    have h1 : HasDerivAt (fun s : ℝ ↦ -s ^ 2 / 2) (-u) u := by
      convert ((hasDerivAt_pow 2 u).neg.div_const 2) using 1; ring
    have h2 : HasDerivAt (fun s : ℝ ↦ (c₁ / Real.sqrt (2 * Real.pi)) * Real.exp (-s ^ 2 / 2))
        ((c₁ / Real.sqrt (2 * Real.pi)) * (Real.exp (-u ^ 2 / 2) * (-u))) u :=
      (h1.exp).const_mul (c₁ / Real.sqrt (2 * Real.pi))
    have h3 : HasDerivAt (fun s : ℝ ↦ c₂ * gaussianQ s)
        (c₂ * (-gaussianPDFReal 0 1 u)) u :=
      (hasDerivAt_gaussianQ u).const_mul c₂
    refine (h2.sub h3).congr_deriv ?_
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    simp only [neg_div]
    ring
  rw [gaussianThroughputIntegral_def,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous _).intervalIntegrable u₁ u₂)]
  dsimp only [F, c₁, c₂, u₁, u₂]
  have hsqrt_div : Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te) / Real.sqrt (2 * Real.pi) =
      Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te)) := by
    rw [← Real.sqrt_div (by positivity), div_div, mul_comm Te (2 * Real.pi)]
  have hu₂_sq : -((1 - (δ : ℝ) - b) * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ))))) ^ 2 / 2 =
      -((1 - (δ : ℝ) - b) ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ)))) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hσ_pos.ne']
  have hu₁_sq : -(-b * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ))))) ^ 2 / 2 =
      -(b ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ)))) := by
    rw [mul_pow, neg_sq, Real.sq_sqrt (by positivity)]
    field_simp [hσ_pos.ne']
  have hQ₁ : gaussianQ (-b * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ))))) =
      1 - gaussianQ (b * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ))))) := by
    rw [show -b * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ)))) =
      -(b * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ))))) by ring, gaussianQ_neg]
  rw [hsqrt_div, hu₂_sq, hu₁_sq, hQ₁]
  ring

/-- Global lower bound on the continuous Gaussian throughput integral: for all $\delta \in (0, 1)$,
$T_e > 0$, and $b \in \mathbb{R}$, the leading-order throughput formula `leadingThroughputFs`
evaluated at $Q(b\sqrt{T_e / (\delta(1 - \delta))})$ is bounded above by
`gaussianThroughputIntegral δ Te b`. -/
theorem leadingThroughputFs_le_gaussianThroughputIntegral {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {Te : ℝ} (hTe : 0 < Te) (b : ℝ) :
    leadingThroughputFs δ Te b
      (gaussianQ (b * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ)))))) ≤
      gaussianThroughputIntegral δ Te b := by
  have hσ_pos : 0 < (δ : ℝ) * (1 - (δ : ℝ)) := mul_pos hδ0 (sub_pos.mpr hδ1)
  let x : ℝ := (1 - (δ : ℝ) - b) * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ))))
  have hφx : Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te)) *
      Real.exp (-((1 - (δ : ℝ) - b) ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ))))) =
      Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te) * gaussianPDFReal 0 1 x := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    have hsq : -(x ^ 2 / 2) =
        -((1 - (δ : ℝ) - b) ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ)))) := by
      dsimp only [x]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hσ_pos.ne']
    have hrad : Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te)) =
        Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te) * (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
      congr 1; ring
    rw [hsq, hrad]; ring
  have hcb_x : 1 - (δ : ℝ) - b = Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te) * x := by
    dsimp only [x]
    rw [mul_left_comm, ← Real.sqrt_mul (by positivity),
      div_mul_div_cancel₀ hTe.ne', div_self hσ_pos.ne', Real.sqrt_one, mul_one]
  have hb_sq : -(b * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ))))) ^ 2 / 2 =
      -(b ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ)))) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp [hσ_pos.ne']
  have hdiff : gaussianThroughputIntegral δ Te b -
      leadingThroughputFs δ Te b
        (gaussianQ (b * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ)))))) =
      Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te) *
        (gaussianPDFReal 0 1 x - x * gaussianQ x) := by
    rw [gaussianThroughputIntegral_eq hδ0 hδ1 hTe b, leadingThroughputFs_def,
      gaussianQInv_gaussianQ, hb_sq]
    have h1 : Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te)) *
        Real.exp (-((1 - (δ : ℝ) - b) ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ))))) -
        (1 - (δ : ℝ) - b) * gaussianQ x =
        Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te) *
          (gaussianPDFReal 0 1 x - x * gaussianQ x) := by
      rw [hφx, hcb_x]; ring
    dsimp only [x] at h1
    linear_combination h1
  have hnn : 0 ≤ gaussianThroughputIntegral δ Te b -
      leadingThroughputFs δ Te b
        (gaussianQ (b * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ)))))) := by
    rw [hdiff]
    exact mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (mul_gaussianQ_lt_gaussianPDFReal x).le)
  linarith

/-- For $b < 1 - \delta$ and $0 < T_e \le T$, the continuous Gaussian throughput integral multiplied
by $T - T_e$ approximates `leadingSuccessBitsOfBackoff` with error at most
$C (T - T_e) / T_e^{3/2}$. -/
theorem abs_mul_gaussianThroughputIntegral_sub_leadingSuccessBitsOfBackoff_le
    {δ : unitInterval} (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {T Te : ℝ}
    (hTe : 0 < Te) (hT : Te ≤ T) {b : ℝ} (hb : b < 1 - (δ : ℝ)) :
    |(T - Te) * gaussianThroughputIntegral δ Te b -
        leadingSuccessBitsOfBackoff δ T Te b| ≤
      (((δ : ℝ) * (1 - (δ : ℝ))) * Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) /
        (Real.sqrt (2 * Real.pi) * (1 - (δ : ℝ) - b) ^ 2)) *
        (T - Te) / Te ^ (3 / 2 : ℝ) := by
  have hσ_pos : 0 < (δ : ℝ) * (1 - (δ : ℝ)) := mul_pos hδ0 (sub_pos.mpr hδ1)
  have hcb_pos : 0 < 1 - (δ : ℝ) - b := sub_pos.mpr hb
  let x : ℝ := (1 - (δ : ℝ) - b) * Real.sqrt (Te / ((δ : ℝ) * (1 - (δ : ℝ))))
  have hx_pos : 0 < x := mul_pos hcb_pos (Real.sqrt_pos.mpr (div_pos hTe hσ_pos))
  have hφx : Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te)) *
      Real.exp (-((1 - (δ : ℝ) - b) ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ))))) =
      Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te) * gaussianPDFReal 0 1 x := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    have hsq : -(x ^ 2 / 2) =
        -((1 - (δ : ℝ) - b) ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ)))) := by
      dsimp only [x]
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hσ_pos.ne']
    have hrad : Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te)) =
        Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te) * (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
      congr 1; ring
    rw [hsq, hrad]; ring
  have hcb_x : 1 - (δ : ℝ) - b = Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te) * x := by
    dsimp only [x]
    rw [mul_left_comm, ← Real.sqrt_mul (by positivity),
      div_mul_div_cancel₀ hTe.ne', div_self hσ_pos.ne', Real.sqrt_one, mul_one]
  have hdiff_eq : (T - Te) * gaussianThroughputIntegral δ Te b -
      leadingSuccessBitsOfBackoff δ T Te b =
      (T - Te) * Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te) *
        (gaussianPDFReal 0 1 x - x * gaussianQ x) := by
    rw [gaussianThroughputIntegral_eq hδ0 hδ1 hTe b, leadingSuccessBitsOfBackoff_def]
    have h1 : Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * Te)) *
        Real.exp (-((1 - (δ : ℝ) - b) ^ 2 * Te) / (2 * ((δ : ℝ) * (1 - (δ : ℝ))))) -
        (1 - (δ : ℝ) - b) * gaussianQ x =
        Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / Te) *
          (gaussianPDFReal 0 1 x - x * gaussianQ x) := by
      rw [hφx, hcb_x]; ring
    dsimp only [x] at h1
    linear_combination (T - Te) * h1
  have hgordon_nn : 0 ≤ gaussianPDFReal 0 1 x - x * gaussianQ x :=
    sub_nonneg.mpr (mul_gaussianQ_lt_gaussianPDFReal x).le
  have hgordon_le : gaussianPDFReal 0 1 x - x * gaussianQ x ≤
      (Real.sqrt (2 * Real.pi))⁻¹ / x ^ 2 := by
    have hφ_pos : 0 < gaussianPDFReal 0 1 x := gaussianPDFReal_pos 0 1 x one_ne_zero
    have hm := (div_add_one_lt_millsRatio x).le
    rw [millsRatio_def, div_le_div_iff₀ (by positivity) hφ_pos] at hm
    have hstep1 : gaussianPDFReal 0 1 x - x * gaussianQ x ≤
        gaussianPDFReal 0 1 x / (x ^ 2 + 1) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith [hm, hx_pos]
    have hstep2 : gaussianPDFReal 0 1 x / (x ^ 2 + 1) ≤ gaussianPDFReal 0 1 x / x ^ 2 :=
      div_le_div_of_nonneg_left hφ_pos.le (sq_pos_of_pos hx_pos) (by linarith)
    have hφ_le : gaussianPDFReal 0 1 x ≤ (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      exact mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
    exact (hstep1.trans hstep2).trans (div_le_div_of_nonneg_right hφ_le (sq_nonneg x))
  rw [hdiff_eq, abs_of_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hT) (Real.sqrt_nonneg _))
    hgordon_nn)]
  refine (mul_le_mul_of_nonneg_left hgordon_le
    (mul_nonneg (sub_nonneg.mpr hT) (Real.sqrt_nonneg _))).trans_eq ?_
  have hx_sq : x ^ 2 = (1 - (δ : ℝ) - b) ^ 2 * (Te / ((δ : ℝ) * (1 - (δ : ℝ)))) := by
    dsimp only [x]; rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hrpow : Te ^ (3 / 2 : ℝ) = Te * Real.sqrt Te := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hTe, Real.rpow_one,
      Real.sqrt_eq_rpow]
  rw [hx_sq, hrpow, Real.sqrt_div hσ_pos.le, inv_eq_one_div]
  have hsTe : Real.sqrt Te ≠ 0 := (Real.sqrt_pos.mpr hTe).ne'
  have hs2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hTe.ne', hsTe, hσ_pos.ne', hcb_pos.ne', hs2pi]

/-- Bridge identity connecting `leadingThroughputFs` evaluated at `gaussianEffectiveErrProb` to the
explicit backoff expression in `leadingSuccessBitsOfBackoff`. -/
theorem leadingSuccessBits_gaussianEffectiveErrProb_eq {δ : unitInterval} (hδ0 : 0 < (δ : ℝ))
    (hδ1 : (δ : ℝ) < 1) (T : ℝ) (Te : ℕ) (b : ℝ) :
    leadingSuccessBits δ T (Te : ℝ) b (gaussianEffectiveErrProb δ Te b) =
      leadingSuccessBitsOfBackoff δ T (Te : ℝ) b := by
  have hσ_pos : 0 < (δ : ℝ) * (1 - (δ : ℝ)) := mul_pos hδ0 (sub_pos.mpr hδ1)
  rw [leadingSuccessBits_def, leadingThroughputFs_def, leadingSuccessBitsOfBackoff_def,
    gaussianEffectiveErrProb_def, gaussianQInv_gaussianQ]
  congr 4
  rw [mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg Te) hσ_pos.le)]
  field_simp [hσ_pos.ne']

/-- Petrov local limit bound for `binomialPMF`: for $n \ge 1$, $\delta \in (0, 1)$, and
$k \in \mathbb{N}$, `binomialPMF n δ k` approximates the Gaussian density up to
$10000 / (n \delta(1 - \delta))$. -/
theorem abs_binomialPMF_sub_gaussian_le {n : ℕ} (hn : 1 ≤ n) {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) (k : ℕ) :
    |binomialPMF n δ k -
        (1 / Real.sqrt (2 * Real.pi * ((n : ℝ) * (δ : ℝ) * (1 - (δ : ℝ))))) *
          Real.exp (-((k : ℝ) - (n : ℝ) * (δ : ℝ)) ^ 2 /
            (2 * ((n : ℝ) * (δ : ℝ) * (1 - (δ : ℝ)))))| ≤
      10000 / ((n : ℝ) * (δ : ℝ) * (1 - (δ : ℝ))) := by
  rw [← binomial_real_singleton_eq_binomialPMF]
  exact abs_binomial_real_singleton_sub_gaussian_le hn hδ0 hδ1 k

private lemma binomialPMF_le_div_sqrt {n : ℕ} (hn : 1 ≤ n) {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) (k : ℕ) :
    binomialPMF n δ k ≤ 10001 / Real.sqrt ((n : ℝ) * (δ : ℝ) * (1 - (δ : ℝ))) := by
  let var : ℝ := (n : ℝ) * (δ : ℝ) * (1 - (δ : ℝ))
  let sd : ℝ := Real.sqrt var
  have hvar_pos : 0 < var := mul_pos (mul_pos (Nat.cast_pos.mpr hn) hδ0) (sub_pos.mpr hδ1)
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr hvar_pos
  rcases le_or_gt sd 1 with hsd_le | hsd_gt
  · have hpmf_le1 : binomialPMF n δ k ≤ 1 := by
      rw [← binomial_real_singleton_eq_binomialPMF]
      exact measureReal_le_one
    have h1_le : 1 ≤ 10001 / sd :=
      (le_div_iff₀ hsd_pos).mpr (by linarith)
    exact hpmf_le1.trans h1_le
  · have hllt := (abs_le.mp (abs_binomialPMF_sub_gaussian_le hn hδ0 hδ1 k)).2
    have hG_le : (1 / Real.sqrt (2 * Real.pi * var)) *
        Real.exp (-((k : ℝ) - (n : ℝ) * (δ : ℝ)) ^ 2 / (2 * var)) ≤ 1 / sd := by
      have hexp1 : Real.exp (-((k : ℝ) - (n : ℝ) * (δ : ℝ)) ^ 2 / (2 * var)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _))
          (by positivity))
      have hsqrt_le : sd ≤ Real.sqrt (2 * Real.pi * var) :=
        Real.sqrt_le_sqrt (le_mul_of_one_le_left hvar_pos.le (by linarith [Real.two_le_pi]))
      exact (mul_le_of_le_one_right (by positivity) hexp1).trans
        (one_div_le_one_div_of_le hsd_pos hsqrt_le)
    have hvar_ge_sd : sd ≤ var := by
      have hsq : sd ^ 2 = var := Real.sq_sqrt hvar_pos.le
      nlinarith
    have herr_le : 10000 / var ≤ 10000 / sd :=
      div_le_div_of_nonneg_left (by norm_num) hsd_pos hvar_ge_sd
    have h10001 : 1 / sd + 10000 / sd = 10001 / sd := by ring
    dsimp only [var, sd] at hG_le herr_le h10001 ⊢
    linarith

private lemma div_mul_binomialPMF_le {Te : ℕ} (hTe : 1 ≤ Te) {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) (m : ℕ) :
    ((m : ℝ) / (Te : ℝ)) * (1 - (δ : ℝ)) * binomialPMF Te δ m ≤
      10001 / Real.sqrt ((Te : ℝ) * (δ : ℝ) * (1 - (δ : ℝ))) := by
  rcases le_or_gt m Te with hle | hgt
  · have hTe_pos : (0 : ℝ) < (Te : ℝ) := Nat.cast_pos.mpr hTe
    have hdiv_le : (m : ℝ) / (Te : ℝ) ≤ 1 := (div_le_one hTe_pos).mpr (Nat.cast_le.mpr hle)
    have hcoeff_le : ((m : ℝ) / (Te : ℝ)) * (1 - (δ : ℝ)) ≤ 1 :=
      (mul_le_of_le_one_right (by positivity) (by linarith)).trans hdiv_le
    exact (mul_le_of_le_one_left (binomialPMF_nonneg Te δ m) hcoeff_le).trans
      (binomialPMF_le_div_sqrt hTe hδ0 hδ1 m)
  · rw [binomialPMF_def, Nat.choose_eq_zero_of_lt hgt]
    simp only [Nat.cast_zero, zero_mul, mul_zero]
    positivity

/-- Non-asymptotic $O(1 / \sqrt{T_e})$ bound between the discrete normalized step-function
throughput `normThroughputFs` and the Gaussian plug-in leading formula `leadingThroughputFs` for
$0 \le b \le 1 - \delta$. -/
theorem abs_normThroughputFs_sub_leadingThroughputFs_le {δ : unitInterval} (hδ0 : 0 < (δ : ℝ))
    (hδ1 : (δ : ℝ) < 1) {Te : ℕ} (hTe : 1 ≤ Te) {b : ℝ} (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1 - (δ : ℝ)) :
    |normThroughputFs δ Te b -
        leadingThroughputFs δ (Te : ℝ) b (gaussianEffectiveErrProb δ Te b)| ≤
      20058 / Real.sqrt ((Te : ℝ) * (δ : ℝ) * (1 - (δ : ℝ))) := by
  have hTe_pos : (0 : ℝ) < (Te : ℝ) := Nat.cast_pos.mpr hTe
  have hσ_pos : 0 < (δ : ℝ) * (1 - (δ : ℝ)) := mul_pos hδ0 (sub_pos.mpr hδ1)
  have hcb_nn : 0 ≤ 1 - (δ : ℝ) - b := sub_nonneg.mpr hb1
  have h1b_nn : 0 ≤ 1 - b := by linarith
  let sd : ℝ := Real.sqrt ((Te : ℝ) * (δ : ℝ) * (1 - (δ : ℝ)))
  have hsd_pos : 0 < sd := Real.sqrt_pos.mpr (mul_pos (mul_pos hTe_pos hδ0) (sub_pos.mpr hδ1))
  let k₁ : ℕ := ⌈(Te : ℝ) * ((δ : ℝ) - b)⌉₊
  let k₂ : ℕ := ⌊(Te : ℝ) * (1 - b)⌋₊
  have hk₁₂ : k₁ ≤ k₂ + 1 := by
    rcases le_or_gt ((Te : ℝ) * ((δ : ℝ) - b)) 0 with hnp | hpos
    · rw [show k₁ = 0 from Nat.ceil_eq_zero.mpr hnp]; exact Nat.zero_le _
    · have hlt1 : (k₁ : ℝ) < (Te : ℝ) * ((δ : ℝ) - b) + 1 := Nat.ceil_lt_add_one hpos.le
      have hle2 : (Te : ℝ) * ((δ : ℝ) - b) ≤ (Te : ℝ) * (1 - b) :=
        mul_le_mul_of_nonneg_left (by linarith) hTe_pos.le
      have hlt2 : (Te : ℝ) * (1 - b) < (k₂ : ℝ) + 1 := Nat.lt_floor_add_one _
      have hcast : (k₁ : ℝ) < ((k₂ + 1 + 1 : ℕ) : ℝ) := by push_cast; linarith
      exact Nat.le_of_lt_succ (Nat.cast_lt.mp hcast)
  have hfilter_eq : (Finset.range (Te + 1)).filter
      (fun k : ℕ ↦ (Te : ℝ) * ((δ : ℝ) - b) ≤ (k : ℝ) ∧ (k : ℝ) ≤ (Te : ℝ) * (1 - b)) =
      Finset.Ico k₁ (k₂ + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    refine ⟨fun ⟨_, h1, h2⟩ ↦ ⟨Nat.ceil_le.mpr h1,
      Nat.lt_succ_of_le ((Nat.le_floor_iff (mul_nonneg hTe_pos.le h1b_nn)).mpr h2)⟩,
      fun ⟨h1, h2⟩ ↦ ?_⟩
    have hk_le : (k : ℝ) ≤ (Te : ℝ) * (1 - b) :=
      (Nat.le_floor_iff (mul_nonneg hTe_pos.le h1b_nn)).mp (Nat.le_of_lt_succ h2)
    have hk_le_Te : (k : ℝ) ≤ (Te : ℝ) :=
      hk_le.trans (mul_le_of_le_one_right hTe_pos.le (by linarith))
    exact ⟨Nat.lt_succ_of_le (Nat.cast_le.mp hk_le_Te),
      (Nat.le_ceil _).trans (Nat.cast_le.mpr h1), hk_le⟩
  have hsum_Ico : (∑ k ∈ Finset.Ico k₁ (k₂ + 1), binomialPMF Te δ k) =
      cdfEffectiveErrProb δ Te (b + (δ : ℝ) - 1) - stepEffectiveErrProb δ 0 Te b := by
    rw [cdfEffectiveErrProb_def, stepEffectiveErrProb_eq_sum_lt hδ1 0 hTe b, ← hfilter_eq,
      Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [show (δ : ℝ) - (b + (δ : ℝ) - 1) = 1 - b by ring]
    have hlt_le : (Te : ℝ) * ((δ : ℝ) - b) ≤ (Te : ℝ) * (1 - b) :=
      mul_le_mul_of_nonneg_left (by linarith) hTe_pos.le
    rcases lt_or_ge (k : ℝ) ((Te : ℝ) * ((δ : ℝ) - b)) with h1 | h1
    · have h2 : (k : ℝ) ≤ (Te : ℝ) * (1 - b) := h1.le.trans hlt_le
      have h1' : ¬ (Te : ℝ) * ((δ : ℝ) - b) ≤ (k : ℝ) := not_le.mpr h1
      simp [h1, h1', h2]
    · rcases le_or_gt (k : ℝ) ((Te : ℝ) * (1 - b)) with h2 | h2
      · have h1' : ¬ (k : ℝ) < (Te : ℝ) * ((δ : ℝ) - b) := not_lt.mpr h1
        simp [h1, h1', h2]
      · have h1' : ¬ (k : ℝ) < (Te : ℝ) * ((δ : ℝ) - b) := not_lt.mpr h1
        have h2' : ¬ (k : ℝ) ≤ (Te : ℝ) * (1 - b) := not_le.mpr h2
        simp [h1', h2']
  have hFs_eq : normThroughputFs δ Te b =
      (1 - (δ : ℝ) - b) *
        (cdfEffectiveErrProb δ Te (b + (δ : ℝ) - 1) - stepEffectiveErrProb δ 0 Te b) -
        ((k₁ : ℝ) / (Te : ℝ)) * (1 - (δ : ℝ)) * binomialPMF Te δ k₁ +
        (((k₂ + 1 : ℕ) : ℝ) / (Te : ℝ)) * (1 - (δ : ℝ)) * binomialPMF Te δ (k₂ + 1) := by
    rw [normThroughputFs_eq_sum_filter hδ1 hTe b, hfilter_eq,
      sum_rate_mul_binomialPMF_eq hTe δ b hk₁₂, hsum_Ico]
  have hQ_shift : gaussianEffectiveErrProb δ Te (b + (δ : ℝ) - 1) =
      1 - gaussianQ ((1 - (δ : ℝ) - b) * Real.sqrt ((Te : ℝ) / ((δ : ℝ) * (1 - (δ : ℝ))))) := by
    rw [gaussianEffectiveErrProb_def,
      show (b + (δ : ℝ) - 1) * Real.sqrt ((Te : ℝ) / ((δ : ℝ) * (1 - (δ : ℝ)))) =
        -((1 - (δ : ℝ) - b) * Real.sqrt ((Te : ℝ) / ((δ : ℝ) * (1 - (δ : ℝ))))) by ring,
      gaussianQ_neg]
  have hbe1 := abs_cdfEffectiveErrProb_sub_gaussianEffectiveErrProb_le hδ0 hδ1 hTe
    (b + (δ : ℝ) - 1)
  have hbe2 := abs_stepEffectiveErrProb_sub_gaussianEffectiveErrProb_le hδ0 hδ1 0 hTe b
  have hsq_le1 : (δ : ℝ) ^ 2 + (1 - (δ : ℝ)) ^ 2 ≤ 1 := by
    nlinarith [hδ0.le, hδ1.le]
  have hcb_le1 : 1 - (δ : ℝ) - b ≤ 1 := by linarith
  have hσ_le1 : (δ : ℝ) * (1 - (δ : ℝ)) ≤ 1 := by nlinarith [hδ0.le, hδ1.le]
  have hsd_eq : sd = Real.sqrt (Te : ℝ) * Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) := by
    change Real.sqrt ((Te : ℝ) * (δ : ℝ) * (1 - (δ : ℝ))) =
      Real.sqrt (Te : ℝ) * Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)))
    rw [show (Te : ℝ) * (δ : ℝ) * (1 - (δ : ℝ)) =
      (Te : ℝ) * ((δ : ℝ) * (1 - (δ : ℝ))) by ring, Real.sqrt_mul (Nat.cast_nonneg Te)]
  have hrad_eq : Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) / Real.sqrt (Te : ℝ) =
      ((δ : ℝ) * (1 - (δ : ℝ))) / sd := by
    have hs1 : Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) ≠ 0 := (Real.sqrt_pos.mpr hσ_pos).ne'
    have hs2 : Real.sqrt (Te : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hTe_pos).ne'
    rw [hsd_eq]
    field_simp [hs1, hs2]
    exact Real.sq_sqrt hσ_pos.le
  have hrad_le : Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) / Real.sqrt (Te : ℝ) ≤ 1 / sd := by
    rw [hrad_eq]
    exact div_le_div_of_nonneg_right hσ_le1 hsd_pos.le
  have hQ_tail : (1 - (δ : ℝ) - b) *
      gaussianQ ((1 - (δ : ℝ) - b) * Real.sqrt ((Te : ℝ) / ((δ : ℝ) * (1 - (δ : ℝ))))) ≤
      1 / sd := by
    let y : ℝ := (1 - (δ : ℝ) - b) * Real.sqrt ((Te : ℝ) / ((δ : ℝ) * (1 - (δ : ℝ))))
    have hcb_y : 1 - (δ : ℝ) - b =
        (Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) / Real.sqrt (Te : ℝ)) * y := by
      dsimp only [y]
      rw [Real.sqrt_div (Nat.cast_nonneg Te)]
      have hs1 : Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) ≠ 0 := (Real.sqrt_pos.mpr hσ_pos).ne'
      have hs2 : Real.sqrt (Te : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hTe_pos).ne'
      field_simp [hs1, hs2]
    have hyQ : y * gaussianQ y ≤ 1 :=
      (mul_gaussianQ_lt_gaussianPDFReal y).le.trans
        (by
          rw [TauCeti.Probability.gaussianPDFReal_zero_one]
          exact (mul_le_of_le_one_right (by positivity)
            (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y]))).trans
            (inv_le_one_of_one_le₀ (Real.le_sqrt_of_sq_le (by linarith [Real.two_le_pi]))))
    calc (1 - (δ : ℝ) - b) * gaussianQ y
        = (Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) / Real.sqrt (Te : ℝ)) * (y * gaussianQ y) := by
          rw [hcb_y, mul_assoc]
      _ ≤ (1 / sd) * 1 :=
          mul_le_mul hrad_le hyQ (mul_nonneg (by positivity) (gaussianQ_nonneg y)) (by positivity)
      _ = 1 / sd := mul_one _
  have hQ_tail_nn : 0 ≤ (1 - (δ : ℝ) - b) *
      gaussianQ ((1 - (δ : ℝ) - b) * Real.sqrt ((Te : ℝ) / ((δ : ℝ) * (1 - (δ : ℝ))))) :=
    mul_nonneg hcb_nn (gaussianQ_nonneg _)
  have hdens_le : Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * (Te : ℝ))) *
      Real.exp (-(gaussianQInv (gaussianEffectiveErrProb δ Te b)) ^ 2 / 2) ≤ 1 / sd := by
    have hsq_nn := sq_nonneg (gaussianQInv (gaussianEffectiveErrProb δ Te b))
    have hexp_le1 : Real.exp (-(gaussianQInv (gaussianEffectiveErrProb δ Te b)) ^ 2 / 2) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    have h1 : Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * (Te : ℝ))) ≤
        Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ))) / Real.sqrt (Te : ℝ) := by
      rw [← Real.sqrt_div hσ_pos.le]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hσ_pos.le hTe_pos
        (le_mul_of_one_le_left hTe_pos.le (by linarith [Real.two_le_pi])))
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg _) hexp_le1).trans (h1.trans hrad_le)
  have hdens_nn : 0 ≤ Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * (Te : ℝ))) *
      Real.exp (-(gaussianQInv (gaussianEffectiveErrProb δ Te b)) ^ 2 / 2) := by positivity
  have hbe1' : |cdfEffectiveErrProb δ Te (b + (δ : ℝ) - 1) -
      gaussianEffectiveErrProb δ Te (b + (δ : ℝ) - 1)| ≤ 27 / sd :=
    hbe1.trans (div_le_div_of_nonneg_right (by linarith) hsd_pos.le)
  have hbe2' : |stepEffectiveErrProb δ 0 Te b - gaussianEffectiveErrProb δ Te b| ≤ 27 / sd :=
    hbe2.trans (div_le_div_of_nonneg_right (by linarith) hsd_pos.le)
  have h55 : 27 / sd + 27 / sd + 1 / sd = 55 / sd := by ring
  have hterm1 : |(1 - (δ : ℝ) - b) *
      (cdfEffectiveErrProb δ Te (b + (δ : ℝ) - 1) - stepEffectiveErrProb δ 0 Te b) -
      (1 - (δ : ℝ) - b) * (1 - gaussianEffectiveErrProb δ Te b)| ≤ 55 / sd := by
    have hdecomp : (1 - (δ : ℝ) - b) *
        (cdfEffectiveErrProb δ Te (b + (δ : ℝ) - 1) - stepEffectiveErrProb δ 0 Te b) -
        (1 - (δ : ℝ) - b) * (1 - gaussianEffectiveErrProb δ Te b) =
        (1 - (δ : ℝ) - b) * (cdfEffectiveErrProb δ Te (b + (δ : ℝ) - 1) -
          gaussianEffectiveErrProb δ Te (b + (δ : ℝ) - 1)) -
        (1 - (δ : ℝ) - b) * (stepEffectiveErrProb δ 0 Te b - gaussianEffectiveErrProb δ Te b) -
        (1 - (δ : ℝ) - b) *
          gaussianQ ((1 - (δ : ℝ) - b) * Real.sqrt ((Te : ℝ) / ((δ : ℝ) * (1 - (δ : ℝ))))) := by
      rw [hQ_shift]; ring
    rw [hdecomp]
    have ha1 : |(1 - (δ : ℝ) - b) * (cdfEffectiveErrProb δ Te (b + (δ : ℝ) - 1) -
        gaussianEffectiveErrProb δ Te (b + (δ : ℝ) - 1))| ≤ 27 / sd := by
      rw [abs_mul, abs_of_nonneg hcb_nn]
      exact (mul_le_of_le_one_left (abs_nonneg _) hcb_le1).trans hbe1'
    have ha2 : |(1 - (δ : ℝ) - b) *
        (stepEffectiveErrProb δ 0 Te b - gaussianEffectiveErrProb δ Te b)| ≤ 27 / sd := by
      rw [abs_mul, abs_of_nonneg hcb_nn]
      exact (mul_le_of_le_one_left (abs_nonneg _) hcb_le1).trans hbe2'
    obtain ⟨ha1_l, ha1_r⟩ := abs_le.mp ha1
    obtain ⟨ha2_l, ha2_r⟩ := abs_le.mp ha2
    rw [abs_le]
    constructor <;> linarith
  have hpmf1 : ((k₁ : ℝ) / (Te : ℝ)) * (1 - (δ : ℝ)) * binomialPMF Te δ k₁ ≤ 10001 / sd :=
    div_mul_binomialPMF_le hTe hδ0 hδ1 k₁
  have hpmf1_nn : 0 ≤ ((k₁ : ℝ) / (Te : ℝ)) * (1 - (δ : ℝ)) * binomialPMF Te δ k₁ :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hδ1.le)) (binomialPMF_nonneg Te δ k₁)
  have hpmf2 : (((k₂ + 1 : ℕ) : ℝ) / (Te : ℝ)) * (1 - (δ : ℝ)) *
      binomialPMF Te δ (k₂ + 1) ≤ 10001 / sd :=
    div_mul_binomialPMF_le hTe hδ0 hδ1 (k₂ + 1)
  have hpmf2_nn : 0 ≤ (((k₂ + 1 : ℕ) : ℝ) / (Te : ℝ)) * (1 - (δ : ℝ)) *
      binomialPMF Te δ (k₂ + 1) :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hδ1.le))
      (binomialPMF_nonneg Te δ (k₂ + 1))
  obtain ⟨hterm1_l, hterm1_r⟩ := abs_le.mp hterm1
  have h20058 : 55 / sd + 10001 / sd + 10001 / sd + 1 / sd = 20058 / sd := by ring
  rw [hFs_eq, leadingThroughputFs_def]
  change |((1 - (δ : ℝ) - b) *
      (cdfEffectiveErrProb δ Te (b + (δ : ℝ) - 1) - stepEffectiveErrProb δ 0 Te b) -
      ((k₁ : ℝ) / (Te : ℝ)) * (1 - (δ : ℝ)) * binomialPMF Te δ k₁ +
      (((k₂ + 1 : ℕ) : ℝ) / (Te : ℝ)) * (1 - (δ : ℝ)) * binomialPMF Te δ (k₂ + 1)) -
      ((1 - (δ : ℝ) - b) * (1 - gaussianEffectiveErrProb δ Te b) -
        Real.sqrt ((δ : ℝ) * (1 - (δ : ℝ)) / (2 * Real.pi * (Te : ℝ))) *
          Real.exp (-(gaussianQInv (gaussianEffectiveErrProb δ Te b)) ^ 2 / 2))| ≤
    20058 / sd
  rw [abs_le]
  constructor <;> linarith

/-- Non-asymptotic $O((T - T_e) / \sqrt{T_e})$ bound between the discrete step-function throughput
`stepSuccessBits` and the Gaussian plug-in leading formula `leadingSuccessBitsOfBackoff` for
$0 \le b \le 1 - \delta$ and $1 \le T_e \le T$. -/
theorem abs_stepSuccessBits_sub_leadingSuccessBitsOfBackoff_le {δ : unitInterval}
    (hδ0 : 0 < (δ : ℝ)) (hδ1 : (δ : ℝ) < 1) {T Te : ℕ} (hTe : 1 ≤ Te) (hT : Te ≤ T)
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1 - (δ : ℝ)) :
    |stepSuccessBits δ T Te b - leadingSuccessBitsOfBackoff δ (T : ℝ) (Te : ℝ) b| ≤
      20058 * ((T - Te : ℕ) : ℝ) /
        Real.sqrt ((Te : ℝ) * (δ : ℝ) * (1 - (δ : ℝ))) := by
  rw [stepSuccessBits_eq_mul_normThroughputFs,
    ← leadingSuccessBits_gaussianEffectiveErrProb_eq hδ0 hδ1 (T : ℝ) Te b,
    leadingSuccessBits_def, ← Nat.cast_sub hT, ← mul_sub, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg (T - Te)), mul_comm (20058 : ℝ), mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (abs_normThroughputFs_sub_leadingThroughputFs_le hδ0 hδ1 hTe hb0 hb1)
    (Nat.cast_nonneg (T - Te))

private lemma binomialPMF_half_sub (n : ℕ) {k : ℕ} (hk : k ≤ n) :
    binomialPMF n ⟨1 / 2, by norm_num, by norm_num⟩ (n - k) =
      binomialPMF n ⟨1 / 2, by norm_num, by norm_num⟩ k := by
  let δ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  change binomialPMF n δ (n - k) = binomialPMF n δ k
  have hδ : (δ : ℝ) = 1 / 2 := rfl
  have h1δ : 1 - (δ : ℝ) = 1 / 2 := by rw [hδ]; norm_num
  rw [binomialPMF_def, binomialPMF_def, hδ, h1δ, Nat.choose_symm hk,
    mul_assoc ((n.choose k : ℝ)), mul_assoc ((n.choose k : ℝ)),
    ← pow_add (1 / 2 : ℝ), ← pow_add (1 / 2 : ℝ)]
  congr 2
  omega

private lemma sum_binomialPMF (n : ℕ) (δ : unitInterval) :
    (∑ k ∈ Finset.range (n + 1), binomialPMF n δ k) = 1 := by
  have h := (add_pow (δ : ℝ) (1 - (δ : ℝ)) n).symm
  rw [add_sub_cancel, one_pow] at h
  rw [← h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [binomialPMF_def]
  ring

/-- At the symmetric benchmark $\delta = 1 / 2$, $b = 0$, and even estimation length $T_e = 2m$
($m \ge 1$), the discrete normalized throughput `normThroughputFs` equals $1 / 4$ identically. -/
theorem normThroughputFs_half_even_zero (m : ℕ) (hm : 1 ≤ m) :
    normThroughputFs ⟨1 / 2, by norm_num, by norm_num⟩ (2 * m) 0 = 1 / 4 := by
  let δ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  change normThroughputFs δ (2 * m) 0 = 1 / 4
  have hδ : (δ : ℝ) = 1 / 2 := rfl
  have hδ1 : (δ : ℝ) < 1 := by rw [hδ]; norm_num
  have hTe : 0 < 2 * m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hfilter : (Finset.range (2 * m + 1)).filter
      (fun k : ℕ ↦ ((2 * m : ℕ) : ℝ) * ((δ : ℝ) - 0) ≤ (k : ℝ) ∧
        (k : ℝ) ≤ ((2 * m : ℕ) : ℝ) * (1 - 0)) =
      Finset.Ico m (2 * m + 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, hδ, sub_zero, mul_one,
      Nat.cast_mul, Nat.cast_ofNat]
    have hmul : (2 : ℝ) * (m : ℝ) * (1 / 2 : ℝ) = (m : ℝ) := by ring
    rw [hmul]
    refine ⟨fun ⟨hk1, hk2, _⟩ ↦ ⟨Nat.cast_le.mp hk2, hk1⟩, fun ⟨hk1, hk2⟩ ↦ ⟨hk2, ?_, ?_⟩⟩
    · exact Nat.cast_le.mpr hk1
    · exact_mod_cast Nat.le_of_lt_succ hk2
  have hsymm_sum : (∑ k ∈ Finset.Ico (m + 1) (2 * m + 1), binomialPMF (2 * m) δ k) =
      ∑ j ∈ Finset.range m, binomialPMF (2 * m) δ j := by
    refine Finset.sum_bij (fun k _ ↦ 2 * m - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Ico, Finset.mem_range] at hk ⊢
      omega
    · intro k₁ hk₁ k₂ hk₂ h
      simp only [Finset.mem_Ico] at hk₁ hk₂
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      refine ⟨2 * m - j, ?_, ?_⟩
      · simp only [Finset.mem_Ico]; omega
      · omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      exact (binomialPMF_half_sub (2 * m) (by omega : k ≤ 2 * m)).symm
  have hhalf_sum : (∑ k ∈ Finset.Ico m (2 * m + 1), binomialPMF (2 * m) δ k) =
      1 / 2 + (1 / 2 : ℝ) * binomialPMF (2 * m) δ m := by
    have htot := sum_binomialPMF (2 * m) δ
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : m ≤ 2 * m + 1)] at htot
    have hsplit_Ico : (∑ k ∈ Finset.Ico m (2 * m + 1), binomialPMF (2 * m) δ k) =
        binomialPMF (2 * m) δ m +
          ∑ k ∈ Finset.Ico (m + 1) (2 * m + 1), binomialPMF (2 * m) δ k := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : m < 2 * m + 1)]
    linarith [hsymm_sum]
  have hpmf_top : binomialPMF (2 * m) δ (2 * m + 1) = 0 := by
    rw [binomialPMF_def, Nat.choose_eq_zero_of_lt (lt_add_one (2 * m))]
    simp
  rw [normThroughputFs_eq_sum_filter hδ1 hTe 0, hfilter,
    sum_rate_mul_binomialPMF_eq hTe δ 0 (by omega : m ≤ 2 * m + 1),
    hhalf_sum, hpmf_top, hδ]
  have hdiv : (m : ℝ) / ((2 * m : ℕ) : ℝ) = 1 / 2 := by
    push_cast
    field_simp [hm_pos.ne']
  rw [hdiv]
  ring

/-- At the symmetric benchmark $\delta = 1 / 2$, $b = 0$, $\epsilon_{\mathrm{eff}} = 1 / 2$, and
$T_e = 2m$ ($m \ge 1$), the Gaussian plug-in leading formula `leadingThroughputFs` equals
$1 / 4 - 1 / (2\sqrt{2\pi(2m)})$. -/
theorem leadingThroughputFs_half_even_zero (m : ℕ) (hm : 1 ≤ m) :
    leadingThroughputFs ⟨1 / 2, by norm_num, by norm_num⟩ ((2 * m : ℕ) : ℝ) 0 (1 / 2) =
      1 / 4 - 1 / (2 * Real.sqrt (2 * Real.pi * ((2 * m : ℕ) : ℝ))) := by
  let δ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  change leadingThroughputFs δ ((2 * m : ℕ) : ℝ) 0 (1 / 2) =
    1 / 4 - 1 / (2 * Real.sqrt (2 * Real.pi * ((2 * m : ℕ) : ℝ)))
  have hδ : (δ : ℝ) = 1 / 2 := rfl
  have hTe_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden : Real.sqrt (2 * Real.pi * ((2 * m : ℕ) : ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [leadingThroughputFs_def, hδ, gaussianQInv_half]
  simp only [sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
    Real.exp_zero, mul_one]
  have hnum : (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 := by norm_num
  rw [hnum, Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
  field_simp [hden]
  ring

/-- The discrete normalized throughput `normThroughputFs` and the Gaussian plug-in leading formula
`leadingThroughputFs` differ at $\delta = 1 / 2$, $b = 0$, $T_e = 2m$ ($m \ge 1$) by
$1 / (2\sqrt{2\pi(2m)}) = \Theta(T_e^{-1/2})$, so no uniform $O(T_e^{-3/2})$ bound can hold between
them. -/
theorem not_exists_normThroughputFs_sub_leadingThroughputFs_le_inv_rpow_three_halves :
    ¬ ∃ C : ℝ, ∀ m : ℕ, 1 ≤ m →
      |normThroughputFs ⟨1 / 2, by norm_num, by norm_num⟩ (2 * m) 0 -
          leadingThroughputFs ⟨1 / 2, by norm_num, by norm_num⟩ ((2 * m : ℕ) : ℝ) 0
            (gaussianEffectiveErrProb ⟨1 / 2, by norm_num, by norm_num⟩ (2 * m) 0)| ≤
        C / (((2 * m : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
  let δ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  rintro ⟨C, hC⟩
  have hQ0 : ∀ m : ℕ, gaussianEffectiveErrProb δ (2 * m) 0 = 1 / 2 := fun m ↦ by
    rw [gaussianEffectiveErrProb_def, zero_mul, gaussianQ_zero]
  have hm_bound : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ≤ C * Real.sqrt (2 * Real.pi) := by
    intro m hm
    have hTe_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
    have hspec := hC m hm
    change |normThroughputFs δ (2 * m) 0 -
        leadingThroughputFs δ ((2 * m : ℕ) : ℝ) 0
          (gaussianEffectiveErrProb δ (2 * m) 0)| ≤
      C / (((2 * m : ℕ) : ℝ) ^ (3 / 2 : ℝ)) at hspec
    rw [hQ0 m, normThroughputFs_half_even_zero m hm, leadingThroughputFs_half_even_zero m hm,
      sub_sub_cancel] at hspec
    have hpos : 0 < 1 / (2 * Real.sqrt (2 * Real.pi * ((2 * m : ℕ) : ℝ))) := by positivity
    rw [abs_of_pos hpos,
      show ((2 * m : ℕ) : ℝ) ^ (3 / 2 : ℝ) =
        ((2 * m : ℕ) : ℝ) * Real.sqrt ((2 * m : ℕ) : ℝ) by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hTe_pos, Real.rpow_one,
          Real.sqrt_eq_rpow],
      Real.sqrt_mul (by positivity)] at hspec
    have hs1 : (0 : ℝ) < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hs2 : (0 : ℝ) < Real.sqrt ((2 * m : ℕ) : ℝ) := Real.sqrt_pos.mpr hTe_pos
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hspec
    have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    rw [hcast] at hspec hs2
    nlinarith [hspec, hs2]
  let m₀ : ℕ := max 1 (⌈C * Real.sqrt (2 * Real.pi)⌉₊ + 1)
  have hm₀1 : 1 ≤ m₀ := le_max_left 1 _
  have hm₀_gt : C * Real.sqrt (2 * Real.pi) < (m₀ : ℝ) := by
    have h1 : C * Real.sqrt (2 * Real.pi) ≤ (⌈C * Real.sqrt (2 * Real.pi)⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : (⌈C * Real.sqrt (2 * Real.pi)⌉₊ + 1 : ℕ) ≤ m₀ := le_max_right 1 _
    have h3 : ((⌈C * Real.sqrt (2 * Real.pi)⌉₊ + 1 : ℕ) : ℝ) ≤ (m₀ : ℝ) := Nat.cast_le.mpr h2
    push_cast at h3
    linarith
  linarith [hm_bound m₀ hm₀1]

/-- Even asymptotically for arbitrarily large $T_e = 2m$ and $T > T_e$, no uniform
$O((T - T_e) / T_e^{3/2})$ error bound can hold between the discrete throughput
`stepSuccessBits` and the Gaussian plug-in leading formula `leadingSuccessBitsOfBackoff`. -/
theorem not_exists_eventually_stepSuccessBits_sub_inv_rpow_three_halves :
    ¬ ∃ C : ℝ, ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → ∀ T : ℕ, 2 * m < T →
      |stepSuccessBits ⟨1 / 2, by norm_num, by norm_num⟩ T (2 * m) 0 -
          leadingSuccessBitsOfBackoff ⟨1 / 2, by norm_num, by norm_num⟩
            (T : ℝ) ((2 * m : ℕ) : ℝ) 0| ≤
        C * ((T - 2 * m : ℕ) : ℝ) / (((2 * m : ℕ) : ℝ) ^ (3 / 2 : ℝ)) := by
  let δ : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  have hδ : (δ : ℝ) = 1 / 2 := rfl
  have hδ0 : 0 < (δ : ℝ) := by rw [hδ]; norm_num
  have hδ1 : (δ : ℝ) < 1 := by rw [hδ]; norm_num
  rintro ⟨C, m₀, hC⟩
  have hQ0 : ∀ m : ℕ, gaussianEffectiveErrProb δ (2 * m) 0 = 1 / 2 := fun m ↦ by
    rw [gaussianEffectiveErrProb_def, zero_mul, gaussianQ_zero]
  have hm_bound : ∀ m : ℕ, max 1 m₀ ≤ m → (m : ℝ) ≤ C * Real.sqrt (2 * Real.pi) := by
    intro m hm
    have hm1 : 1 ≤ m := le_trans (le_max_left 1 m₀) hm
    have hm0 : m₀ ≤ m := le_trans (le_max_right 1 m₀) hm
    have hTe_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub_nat : 2 * m + 1 - 2 * m = 1 := by omega
    have hsub_real : ((2 * m + 1 : ℕ) : ℝ) - ((2 * m : ℕ) : ℝ) = 1 := by push_cast; ring
    have hspec := hC m hm0 (2 * m + 1) (Nat.lt_succ_self (2 * m))
    change |stepSuccessBits δ (2 * m + 1) (2 * m) 0 -
        leadingSuccessBitsOfBackoff δ ((2 * m + 1 : ℕ) : ℝ) ((2 * m : ℕ) : ℝ) 0| ≤
      C * ((2 * m + 1 - 2 * m : ℕ) : ℝ) / (((2 * m : ℕ) : ℝ) ^ (3 / 2 : ℝ)) at hspec
    rw [stepSuccessBits_eq_mul_normThroughputFs,
      ← leadingSuccessBits_gaussianEffectiveErrProb_eq hδ0 hδ1 ((2 * m + 1 : ℕ) : ℝ) (2 * m) 0,
      leadingSuccessBits_def, hsub_nat, Nat.cast_one, hsub_real, one_mul, one_mul, mul_one,
      hQ0 m, normThroughputFs_half_even_zero m hm1, leadingThroughputFs_half_even_zero m hm1,
      sub_sub_cancel] at hspec
    have hpos : 0 < 1 / (2 * Real.sqrt (2 * Real.pi * ((2 * m : ℕ) : ℝ))) := by positivity
    rw [abs_of_pos hpos,
      show ((2 * m : ℕ) : ℝ) ^ (3 / 2 : ℝ) =
        ((2 * m : ℕ) : ℝ) * Real.sqrt ((2 * m : ℕ) : ℝ) by
        rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hTe_pos, Real.rpow_one,
          Real.sqrt_eq_rpow],
      Real.sqrt_mul (by positivity)] at hspec
    have hs1 : (0 : ℝ) < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hs2 : (0 : ℝ) < Real.sqrt ((2 * m : ℕ) : ℝ) := Real.sqrt_pos.mpr hTe_pos
    rw [div_le_div_iff₀ (by positivity) (by positivity)] at hspec
    have hcast : ((2 * m : ℕ) : ℝ) = 2 * (m : ℝ) := by push_cast; ring
    rw [hcast] at hspec hs2
    nlinarith [hspec, hs2]
  let m : ℕ := max (max 1 m₀) (⌈C * Real.sqrt (2 * Real.pi)⌉₊ + 1)
  have hm_ge : max 1 m₀ ≤ m := le_max_left (max 1 m₀) _
  have hm_gt : C * Real.sqrt (2 * Real.pi) < (m : ℝ) := by
    have h1 : C * Real.sqrt (2 * Real.pi) ≤ (⌈C * Real.sqrt (2 * Real.pi)⌉₊ : ℝ) :=
      Nat.le_ceil _
    have h2 : (⌈C * Real.sqrt (2 * Real.pi)⌉₊ + 1 : ℕ) ≤ m := le_max_right (max 1 m₀) _
    have h3 : ((⌈C * Real.sqrt (2 * Real.pi)⌉₊ + 1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr h2
    push_cast at h3
    linarith
  linarith [hm_bound m hm_ge]

end Papers.arxiv_2507_08599

end
