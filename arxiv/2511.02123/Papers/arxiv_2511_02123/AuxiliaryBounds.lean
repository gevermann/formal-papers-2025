module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xuheng Li, Quanquan Gu, "Variance-Aware
   Feel-Good Thompson Sampling for Contextual Bandits", arXiv:2511.02123 (v1),
   https://arxiv.org/abs/2511.02123. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ExponentialWeights
public import Mathlib.Probability.Moments.SubGaussian

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable

/-!
# Variance-Regularized Parameters, Sub-Gaussian Noise, Martingale CGF, and Donsker–Varadhan Duality

Formalization of the variance-regularized step sizes and cumulative variance schedules
(Section 4, Eq. (4.2)), conditional sub-Gaussian noise bounds (Section 3.1, Assumption 3.1),
Donsker–Varadhan variational duality (Section 6.2, Lemma 6.1), the exponential martingale cumulant
identity (Appendix D, Lemma D.1), and the cumulative variance telescoping inequality
(Appendix D, Lemma D.2) from Xuheng Li and Quanquan Gu,
*Variance-Aware Feel-Good Thompson Sampling for Contextual Bandits* (`arXiv:2511.02123v1`).

## Main declarations

* `Papers.arxiv_2511_02123.regStd`, `Papers.arxiv_2511_02123.cumRegVar`,
  `Papers.arxiv_2511_02123.invVarWeight`, `Papers.arxiv_2511_02123.feelGoodCoeff`:
  regularized noise scale $\bar\sigma_t = \max\{\sigma_t, \alpha\}$, cumulative regularized variance
  $\Lambda_t = \sum_{s < t} \bar\sigma_s^2$, likelihood inverse-variance weight
  $\eta_s = \bar\sigma_s^{-2}$, and feel-good exploration coefficient
  $\lambda_t = c \sqrt{\Lambda_{t+1}} / \bar\sigma_t^2$ (Section 4, Eq. (4.2)).
* `sum_regVar_div_sqrt_cumRegVar_le`: Lemma D.2, proving $\sum_{t < T} \bar\sigma_t^2 /
  \sqrt{\Lambda_{t+1}}
  \le 2 \sqrt{\Lambda_T}$.
* `Papers.arxiv_2511_02123.IsCondSubgaussianNoise`: conditional sub-Gaussian noise assumption
  (Assumption 3.1), together with bridge from Mathlib's
  `ProbabilityTheory.HasCondSubgaussianMGF` and second/first absolute moment bounds
  $\mathbb{E}[\epsilon^2] \le \sigma^2 / 4$ and $\mathbb{E}[|\epsilon|] \le \sigma / 2$.
* `Papers.arxiv_2511_02123.centeredLogMGF`,
  `integral_exp_sum_centeredLogMGF_eq_one`: Lemma D.1, proving $\mathbb{E}[\exp(\sum_{s < t}
  \xi_s)] = 1$ for
  $\xi_s = -F_s - \log \mathbb{E}[\exp(-F_s) \mid \mathcal{G}_s]$.
* `Papers.arxiv_2511_02123.donsker_varadhan_lower_bound`,
  `Papers.arxiv_2511_02123.donsker_varadhan_attained`: Lemma 6.1,
  Donsker–Varadhan variational duality and exact attainment by the Boltzmann–Gibbs update.

## Source correspondence

* `camera_ready.tex`:
  * Section 3.1, Assumption 3.1 (`\label{assumption:subgaussian_noise}`, lines 249–258):
    `IsCondSubgaussianNoise`, `isCondSubgaussianNoise_of_hasCondSubgaussianMGF`,
    `integral_sq_le_of_isCondSubgaussianNoise`, `integral_abs_le_of_isCondSubgaussianNoise`.
  * Section 4, Eq. (4.2) (`\label{eq:parameters}`, lines 317–319):
    `regStd`, `cumRegVar`, `invVarWeight`, `feelGoodCoeff`.
  * Section 6.2, Lemma 6.1 (`\label{lemma:KL_reg}`, lines 454–460):
    `donsker_varadhan_lower_bound`, `donsker_varadhan_attained`.
  * Appendix D, Lemma D.1 (`\label{lemma:Exp_exp=1}`, lines 742–766):
    `centeredLogMGF`, `integral_exp_sum_centeredLogMGF_eq_one`.
  * Appendix D, Lemma D.2 (`\label{lemma:sum_1/gamma_t}`, lines 768–780):
    `sum_regVar_div_sqrt_cumRegVar_le`.
-/

@[expose] public section

namespace Papers.arxiv_2511_02123

open InformationTheory MeasureTheory ProbabilityTheory Real
open scoped ENNReal

/-! ### Variance-Regularized Parameters and Cumulative Variance Telescoping -/

section VarianceParameters

/-- Regularized noise standard deviation $\bar\sigma_t = \max\{\sigma_t, \alpha\}$. -/
def regStd (alpha : ℝ) (sigma : ℕ → ℝ) (t : ℕ) : ℝ :=
  max (sigma t) alpha

/-- `alpha ≤ regStd alpha sigma t`. -/
theorem le_regStd (alpha : ℝ) (sigma : ℕ → ℝ) (t : ℕ) :
    alpha ≤ regStd alpha sigma t :=
  le_max_right _ _

/-- `sigma t ≤ regStd alpha sigma t`. -/
theorem sigma_le_regStd (alpha : ℝ) (sigma : ℕ → ℝ) (t : ℕ) :
    sigma t ≤ regStd alpha sigma t :=
  le_max_left _ _

/-- Positivity of `regStd alpha sigma t` when `0 < alpha`. -/
theorem regStd_pos {alpha : ℝ} (halpha : 0 < alpha) (sigma : ℕ → ℝ) (t : ℕ) :
    0 < regStd alpha sigma t :=
  lt_of_lt_of_le halpha (le_regStd alpha sigma t)

/-- Cumulative regularized variance $\Lambda_k = \sum_{s < k} \bar\sigma_s^2$ (0-indexed so
`cumRegVar alpha sigma 0 = 0` and `cumRegVar alpha sigma (t + 1)` corresponds to
$\Lambda_{t+1}$). -/
def cumRegVar (alpha : ℝ) (sigma : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ s ∈ Finset.range k, (regStd alpha sigma s) ^ 2

/-- At `k = 0`, `cumRegVar` vanishes. -/
@[simp, grind =]
theorem cumRegVar_zero (alpha : ℝ) (sigma : ℕ → ℝ) :
    cumRegVar alpha sigma 0 = 0 := by
  simp [cumRegVar]

/-- One-step recurrence $\Lambda_{k+1} = \Lambda_k + \bar\sigma_k^2$. -/
theorem cumRegVar_succ (alpha : ℝ) (sigma : ℕ → ℝ) (k : ℕ) :
    cumRegVar alpha sigma (k + 1) = cumRegVar alpha sigma k + (regStd alpha sigma k) ^ 2 := by
  simp [cumRegVar, Finset.sum_range_succ]

/-- Nonnegativity of `cumRegVar`. -/
theorem cumRegVar_nonneg (alpha : ℝ) (sigma : ℕ → ℝ) (k : ℕ) :
    0 ≤ cumRegVar alpha sigma k :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Monotonicity of `cumRegVar` in the step index. -/
theorem cumRegVar_mono (alpha : ℝ) (sigma : ℕ → ℝ) {j k : ℕ} (hjk : j ≤ k) :
    cumRegVar alpha sigma j ≤ cumRegVar alpha sigma k :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hjk) fun _ _ _ ↦ sq_nonneg _

/-- Positivity of `cumRegVar alpha sigma (t + 1)` when `0 < alpha`. -/
theorem cumRegVar_succ_pos {alpha : ℝ} (halpha : 0 < alpha) (sigma : ℕ → ℝ) (t : ℕ) :
    0 < cumRegVar alpha sigma (t + 1) := by
  rw [cumRegVar_succ]
  have h1 := cumRegVar_nonneg alpha sigma t
  have h2 := sq_pos_of_pos (regStd_pos halpha sigma t)
  linarith

/-- Upper bound `cumRegVar alpha sigma T ≤ alpha ^ 2 * T + ∑ t ∈ range T, (sigma t) ^ 2`
for arbitrary `alpha : ℝ` and `sigma : ℕ → ℝ`. -/
theorem cumRegVar_le_alpha_sq_mul_add_sum (alpha : ℝ) (sigma : ℕ → ℝ) (T : ℕ) :
    cumRegVar alpha sigma T ≤ alpha ^ 2 * (T : ℝ) + ∑ t ∈ Finset.range T, (sigma t) ^ 2 := by
  have hterm : ∀ t : ℕ, (regStd alpha sigma t) ^ 2 ≤ alpha ^ 2 + (sigma t) ^ 2 := by
    intro t
    simp only [regStd]
    rcases le_total (sigma t) alpha with h | h
    · rw [max_eq_right h]
      have : 0 ≤ (sigma t) ^ 2 := sq_nonneg _
      linarith
    · rw [max_eq_left h]
      have : 0 ≤ alpha ^ 2 := sq_nonneg _
      linarith
  calc cumRegVar alpha sigma T
      ≤ ∑ t ∈ Finset.range T, (alpha ^ 2 + (sigma t) ^ 2) :=
        Finset.sum_le_sum fun t _ ↦ hterm t
    _ = alpha ^ 2 * (T : ℝ) + ∑ t ∈ Finset.range T, (sigma t) ^ 2 := by
        simp [Finset.sum_add_distrib, mul_comm]

/-- Likelihood precision weight $\eta_s = \bar\sigma_s^{-2}$. -/
noncomputable def invVarWeight (alpha : ℝ) (sigma : ℕ → ℝ) (s : ℕ) : ℝ :=
  ((regStd alpha sigma s) ^ 2)⁻¹

/-- Feel-good exploration coefficient $\lambda_t = c \sqrt{\Lambda_{t+1}} / \bar\sigma_t^2$. -/
noncomputable def feelGoodCoeff (c alpha : ℝ) (sigma : ℕ → ℝ) (t : ℕ) : ℝ :=
  c * Real.sqrt (cumRegVar alpha sigma (t + 1)) / (regStd alpha sigma t) ^ 2

/-- Cumulative variance telescoping bound: for any `alpha > 0` and any noise schedule
`sigma : ℕ → ℝ`,
$\sum_{t=0}^{T-1} \frac{\bar\sigma_t^2}{\sqrt{\Lambda_{t+1}}} \le 2 \sqrt{\Lambda_T}$. -/
theorem sum_regVar_div_sqrt_cumRegVar_le {alpha : ℝ} (halpha : 0 < alpha) (sigma : ℕ → ℝ)
    (T : ℕ) :
    ∑ t ∈ Finset.range T,
      (regStd alpha sigma t) ^ 2 / Real.sqrt (cumRegVar alpha sigma (t + 1)) ≤
      2 * Real.sqrt (cumRegVar alpha sigma T) := by
  have hstep : ∀ t : ℕ,
      (regStd alpha sigma t) ^ 2 / Real.sqrt (cumRegVar alpha sigma (t + 1)) ≤
        2 * (Real.sqrt (cumRegVar alpha sigma (t + 1)) - Real.sqrt (cumRegVar alpha sigma t)) := by
    intro t
    set a := cumRegVar alpha sigma t
    set b := cumRegVar alpha sigma (t + 1)
    have ha : 0 ≤ a := cumRegVar_nonneg alpha sigma t
    have hb : 0 < b := cumRegVar_succ_pos halpha sigma t
    have hab : a ≤ b := cumRegVar_mono alpha sigma (Nat.le_succ t)
    have hdiff : b - a = (regStd alpha sigma t) ^ 2 := by
      simp only [a, b, cumRegVar_succ]; ring
    have hsqrt_le : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
    have hsqrt_b_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
    have hsum_pos : 0 < Real.sqrt b + Real.sqrt a := by linarith [Real.sqrt_nonneg a]
    have hprod : (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) =
        (regStd alpha sigma t) ^ 2 := by
      have hsq : Real.sqrt b ^ 2 - Real.sqrt a ^ 2 = b - a := by
        rw [Real.sq_sqrt hb.le, Real.sq_sqrt ha]
      nlinarith
    have hdiv_le : (regStd alpha sigma t) ^ 2 / (2 * Real.sqrt b) ≤
        (regStd alpha sigma t) ^ 2 / (Real.sqrt b + Real.sqrt a) :=
      div_le_div_of_nonneg_left (sq_nonneg _) hsum_pos (by linarith)
    have hquot : (regStd alpha sigma t) ^ 2 / (Real.sqrt b + Real.sqrt a) =
        Real.sqrt b - Real.sqrt a := by
      rw [← hprod, mul_div_cancel_right₀ _ hsum_pos.ne']
    rw [div_le_iff₀ hsqrt_b_pos]
    have hmul : (regStd alpha sigma t) ^ 2 / (2 * Real.sqrt b) * (2 * Real.sqrt b) =
        (regStd alpha sigma t) ^ 2 := div_mul_cancel₀ _ (by positivity)
    linarith [mul_le_mul_of_nonneg_right (hdiv_le.trans_eq hquot)
      (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt b)]
  calc ∑ t ∈ Finset.range T,
        (regStd alpha sigma t) ^ 2 / Real.sqrt (cumRegVar alpha sigma (t + 1))
      ≤ ∑ t ∈ Finset.range T,
          2 * (Real.sqrt (cumRegVar alpha sigma (t + 1)) - Real.sqrt (cumRegVar alpha sigma t)) :=
        Finset.sum_le_sum fun t _ ↦ hstep t
    _ = 2 * ∑ t ∈ Finset.range T,
          (Real.sqrt (cumRegVar alpha sigma (t + 1)) - Real.sqrt (cumRegVar alpha sigma t)) := by
        rw [← Finset.mul_sum]
    _ = 2 * (Real.sqrt (cumRegVar alpha sigma T) - Real.sqrt (cumRegVar alpha sigma 0)) := by
        rw [Finset.sum_range_sub (fun k ↦ Real.sqrt (cumRegVar alpha sigma k)) T]
    _ = 2 * Real.sqrt (cumRegVar alpha sigma T) := by
        simp

end VarianceParameters

/-! ### Conditional Sub-Gaussian Noise (Assumption 3.1) -/

section SubgaussianNoise

/-- Conditional on a sub-`σ`-algebra `G ≤ mΩ`, the noise variable `eps : Ω → ℝ` has
`sigmaSq`-subgaussian conditional MGF
$\mathbb{E}[\exp(\lambda \epsilon) \mid G] \le \exp(\sigma^2 \lambda^2 / 8)$ `P`-a.e. for all
`lam : ℝ`, with `exp (lam * eps)` integrable. -/
def IsCondSubgaussianNoise {Ω : Type*} (G : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (eps : Ω → ℝ) (sigmaSq : ℝ) (P : @Measure Ω mΩ) : Prop :=
  ∀ lam : ℝ,
    Integrable (fun ω ↦ Real.exp (lam * eps ω)) P ∧
      ∀ᵐ ω ∂P, (P[fun ω' ↦ Real.exp (lam * eps ω') | G]) ω ≤ Real.exp (sigmaSq * lam ^ 2 / 8)

/-- Bridge from Mathlib's `ProbabilityTheory.HasCondSubgaussianMGF` with parameter `sigmaSq / 4`
to `IsCondSubgaussianNoise` with parameter `sigmaSq`. -/
theorem isCondSubgaussianNoise_of_hasCondSubgaussianMGF {Ω : Type*} {G : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] [StandardBorelSpace Ω] (hG : G ≤ mΩ) {eps : Ω → ℝ} {sigmaSq : ℝ}
    (hsigma : 0 ≤ sigmaSq) {P : Measure Ω} [IsFiniteMeasure P]
    (h : HasCondSubgaussianMGF G hG eps ⟨sigmaSq / 4, by positivity⟩ P) :
    IsCondSubgaussianNoise G eps sigmaSq P := by
  intro lam
  refine ⟨h.integrable_exp_mul lam, ?_⟩
  filter_upwards [h.ae_condExp_le lam] with ω hω
  convert hω using 2
  change sigmaSq * lam ^ 2 / 8 = (sigmaSq / 4) * lam ^ 2 / 2
  ring

/-- Unconditional MGF bound deduced from `IsCondSubgaussianNoise` by taking total expectation:
`∫ ω, exp (lam * eps ω) ∂P ≤ exp (sigmaSq * lam ^ 2 / 8)` when `P` is a probability measure. -/
theorem integral_exp_mul_le_of_isCondSubgaussianNoise {Ω : Type*} (G : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {eps : Ω → ℝ} {sigmaSq : ℝ} {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    (hsub : IsCondSubgaussianNoise G eps sigmaSq P) (lam : ℝ) :
    ∫ ω, Real.exp (lam * eps ω) ∂P ≤ Real.exp (sigmaSq * lam ^ 2 / 8) := by
  calc ∫ ω, Real.exp (lam * eps ω) ∂P
      = ∫ ω, (P[fun ω' ↦ Real.exp (lam * eps ω') | G]) ω ∂P :=
        (integral_condExp hG).symm
    _ ≤ ∫ _ω, Real.exp (sigmaSq * lam ^ 2 / 8) ∂P :=
        integral_mono_ae integrable_condExp (integrable_const _) (hsub lam).2
    _ = Real.exp (sigmaSq * lam ^ 2 / 8) := by simp

/-- Elementary hyperbolic cosine quadratic lower bound: `u ^ 2 ≤ Real.exp u + Real.exp (-u) - 2`
for all `u : ℝ`. -/
private lemma sq_le_exp_add_exp_neg_sub_two (u : ℝ) :
    u ^ 2 ≤ Real.exp u + Real.exp (-u) - 2 := by
  suffices h : ∀ x : ℝ, 0 ≤ x → x ^ 2 ≤ Real.exp x + Real.exp (-x) - 2 by
    rcases le_total 0 u with hu | hu
    · exact h u hu
    · have := h (-u) (neg_nonneg.mpr hu)
      simp only [neg_sq, neg_neg] at this
      linarith
  intro x hx
  let g₁ : ℝ → ℝ := fun y ↦ Real.exp y - Real.exp (-y) - 2 * y
  have hg₁_deriv : ∀ s : ℝ, HasDerivAt g₁ (Real.exp s + Real.exp (-s) - 2) s := by
    intro s
    have hd1 : HasDerivAt (fun y : ℝ ↦ Real.exp y) (Real.exp s) s := Real.hasDerivAt_exp s
    have hd2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-s) * -1) s :=
      (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
    have hd3 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 s := by
      simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
    exact ((hd1.sub hd2).sub hd3).congr_deriv (by ring)
  have h1 : ∀ t : ℝ, 0 ≤ t → 0 ≤ g₁ t := by
    intro t ht
    have hmono := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 t)
      (fun s _ ↦ (hg₁_deriv s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hg₁_deriv s).hasDerivWithinAt)
      (fun s _ ↦ by
        have hmul : Real.exp s * Real.exp (-s) = 1 := by
          rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
        nlinarith [sq_nonneg (Real.exp s - 1), Real.exp_pos s, Real.exp_pos (-s)])
    have h0 := hmono (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht) ht
    have hg0 : g₁ 0 = 0 := by simp [g₁]
    linarith
  let g₂ : ℝ → ℝ := fun y ↦ Real.exp y + Real.exp (-y) - 2 - y ^ 2
  have hg₂_deriv : ∀ s : ℝ, HasDerivAt g₂ (g₁ s) s := by
    intro s
    have hd1 : HasDerivAt (fun y : ℝ ↦ Real.exp y) (Real.exp s) s := Real.hasDerivAt_exp s
    have hd2 : HasDerivAt (fun y : ℝ ↦ Real.exp (-y)) (Real.exp (-s) * -1) s :=
      (Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)
    have hd3 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * s) s := by
      simpa using hasDerivAt_pow 2 s
    refine (((hd1.add hd2).sub_const 2).sub hd3).congr_deriv ?_
    dsimp only [g₁]
    ring
  have hmono2 := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x)
    (fun s _ ↦ (hg₂_deriv s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hg₂_deriv s).hasDerivWithinAt)
    (fun s hs ↦ by
      rw [interior_Icc] at hs
      exact h1 s hs.1.le)
  have h02 := hmono2 (Set.left_mem_Icc.mpr hx) (Set.right_mem_Icc.mpr hx) hx
  have hg20 : g₂ 0 = 0 := by
    dsimp only [g₂]
    norm_num
  dsimp only [g₂] at h02
  linarith

/-- Second-moment bound deduced from conditional sub-Gaussianity:
$\mathbb{E}[\epsilon^2] \le \sigma^2 / 4$. -/
theorem integral_sq_le_of_isCondSubgaussianNoise {Ω : Type*} (G : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {eps : Ω → ℝ} (heps_meas : AEStronglyMeasurable eps P) {sigmaSq : ℝ}
    (hsub : IsCondSubgaussianNoise G eps sigmaSq P) :
    Integrable (fun ω ↦ eps ω ^ 2) P ∧ ∫ ω, eps ω ^ 2 ∂P ≤ sigmaSq / 4 := by
  have hint_sq : Integrable (fun ω ↦ eps ω ^ 2) P := by
    refine Integrable.mono' ((hsub 1).1.add ((hsub (-1)).1.sub (integrable_const 2)))
      (heps_meas.pow 2) (ae_of_all P fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h := sq_le_exp_add_exp_neg_sub_two (eps ω)
    simp only [Pi.add_apply, Pi.sub_apply, one_mul, neg_one_mul] at h ⊢
    linarith
  refine ⟨hint_sq, ?_⟩
  have hlam_bound : ∀ lam : ℝ, 0 < lam →
      ∫ ω, eps ω ^ 2 ∂P ≤ 2 * ((Real.exp (sigmaSq * lam ^ 2 / 8) - 1) / lam ^ 2) := by
    intro lam hlam
    have hpoint : ∀ ω : Ω, lam ^ 2 * eps ω ^ 2 ≤
        Real.exp (lam * eps ω) + Real.exp ((-lam) * eps ω) - 2 := by
      intro ω
      have h := sq_le_exp_add_exp_neg_sub_two (lam * eps ω)
      have hsq : (lam * eps ω) ^ 2 = lam ^ 2 * eps ω ^ 2 := by ring
      have hneg : -(lam * eps ω) = (-lam) * eps ω := by ring
      rw [hsq, hneg] at h
      exact h
    have hint_rhs : Integrable
        (fun ω ↦ Real.exp (lam * eps ω) + Real.exp ((-lam) * eps ω) - 2) P := by
      convert (hsub lam).1.add ((hsub (-lam)).1.sub (integrable_const 2)) using 1
      ext ω
      simp [sub_eq_add_neg, add_assoc]
    have hint_mul : ∫ ω, lam ^ 2 * eps ω ^ 2 ∂P ≤
        ∫ ω, (Real.exp (lam * eps ω) + Real.exp ((-lam) * eps ω) - 2) ∂P :=
      integral_mono (hint_sq.const_mul (lam ^ 2)) hint_rhs hpoint
    have hrhs_eq : ∫ ω, (Real.exp (lam * eps ω) + Real.exp ((-lam) * eps ω) - 2) ∂P =
        (∫ ω, Real.exp (lam * eps ω) ∂P) + (∫ ω, Real.exp ((-lam) * eps ω) ∂P) - 2 := by
      have hfn : (fun ω ↦ Real.exp (lam * eps ω) + Real.exp ((-lam) * eps ω) - 2) =
          (fun ω ↦ Real.exp (lam * eps ω) + (Real.exp ((-lam) * eps ω) - 2)) := by
        ext ω
        ring
      have hadd := integral_add (hsub lam).1 ((hsub (-lam)).1.sub (integrable_const 2))
      have hsub2 := integral_sub (hsub (-lam)).1 (integrable_const (2 : ℝ))
      simp only [Pi.sub_apply] at hadd
      rw [hfn, hadd, hsub2]
      simp only [integral_const, smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one,
        one_mul]
      ring
    rw [integral_const_mul, hrhs_eq] at hint_mul
    have h1 := integral_exp_mul_le_of_isCondSubgaussianNoise G hG hsub lam
    have h2 := integral_exp_mul_le_of_isCondSubgaussianNoise G hG hsub (-lam)
    simp only [neg_sq] at h2
    have hlam2 : 0 < lam ^ 2 := sq_pos_of_pos hlam
    have hdiv : ∫ ω, eps ω ^ 2 ∂P ≤
        (Real.exp (sigmaSq * lam ^ 2 / 8) + Real.exp (sigmaSq * lam ^ 2 / 8) - 2) / lam ^ 2 := by
      rw [le_div_iff₀ hlam2]
      linarith
    refine hdiv.trans_eq ?_
    ring
  have htend : Filter.Tendsto
      (fun lam : ℝ ↦ 2 * ((Real.exp (sigmaSq * lam ^ 2 / 8) - 1) / lam ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (sigmaSq / 4)) := by
    have hderiv0 : HasDerivAt (fun u : ℝ ↦ Real.exp (sigmaSq / 8 * u)) (sigmaSq / 8) 0 := by
      have hcomp := (Real.hasDerivAt_exp (sigmaSq / 8 * 0)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_mul (sigmaSq / 8))
      refine hcomp.congr_deriv ?_
      simp
    have hslope := hderiv0.tendsto_slope_zero
    simp only [mul_zero, Real.exp_zero, smul_eq_mul] at hslope
    have hcomp : Filter.Tendsto (fun lam : ℝ ↦ lam ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · have hcont : Continuous (fun lam : ℝ ↦ lam ^ 2) := by fun_prop
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
        exact pow_ne_zero 2 hlam.ne'
    have hlim := hslope.comp hcomp
    have hmul := (hlim.const_mul (2 : ℝ)).congr' (Filter.Eventually.of_forall fun lam ↦ by
      simp only [Function.comp_def, zero_add]
      change 2 * ((lam ^ 2)⁻¹ * (Real.exp (sigmaSq / 8 * lam ^ 2) - 1)) =
        2 * ((Real.exp (sigmaSq * lam ^ 2 / 8) - 1) / lam ^ 2)
      field_simp)
    have hquarter : 2 * (sigmaSq / 8) = sigmaSq / 4 := by ring
    rwa [hquarter] at hmul
  refine le_of_tendsto_of_tendsto tendsto_const_nhds htend ?_
  filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
  exact hlam_bound lam hlam

/-- First absolute moment bound deduced from conditional sub-Gaussianity:
$\mathbb{E}[|\epsilon|] \le \sigma / 2$ for `0 ≤ sigma`. -/
theorem integral_abs_le_of_isCondSubgaussianNoise {Ω : Type*} (G : MeasurableSpace Ω)
    {mΩ : MeasurableSpace Ω} (hG : G ≤ mΩ)
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    {eps : Ω → ℝ} (heps_meas : AEStronglyMeasurable eps P) {sigma : ℝ} (hsigma : 0 ≤ sigma)
    (hsub : IsCondSubgaussianNoise G eps (sigma ^ 2) P) :
    ∫ ω, |eps ω| ∂P ≤ sigma / 2 := by
  obtain ⟨hint_sq, hsq_le⟩ := integral_sq_le_of_isCondSubgaussianNoise G hG heps_meas hsub
  have hint1 : Integrable (fun ω ↦ |eps ω|) P := by
    have hbd : ∀ ω, ‖|eps ω|‖ ≤ eps ω ^ 2 + 1 := fun ω ↦ by
      rw [Real.norm_of_nonneg (abs_nonneg _)]
      nlinarith [sq_nonneg (|eps ω| - 1), sq_abs (eps ω)]
    have habs_meas : AEStronglyMeasurable (fun ω ↦ |eps ω|) P := by
      simpa only [Real.norm_eq_abs] using heps_meas.norm
    exact (hint_sq.add (integrable_const 1)).mono' habs_meas (ae_of_all P hbd)
  have hcs : (∫ ω, |eps ω| ∂P) ^ 2 ≤ ∫ ω, eps ω ^ 2 ∂P := by
    set m := ∫ ω, |eps ω| ∂P
    have hnonneg : 0 ≤ ∫ ω, (|eps ω| - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ ω, (|eps ω| - m) ^ 2 ∂P = (∫ ω, eps ω ^ 2 ∂P) - m ^ 2 := by
      have heq : (fun ω ↦ (|eps ω| - m) ^ 2) =
          fun ω ↦ (eps ω ^ 2 - 2 * m * |eps ω|) + m ^ 2 := by
        ext ω; rw [sub_sq, sq_abs]; ring
      have hadd := integral_add (hint_sq.sub (hint1.const_mul (2 * m))) (integrable_const (m ^ 2))
      have hsub2 := integral_sub hint_sq (hint1.const_mul (2 * m))
      simp only [Pi.sub_apply] at hadd
      rw [heq, hadd, hsub2]
      simp [integral_const_mul, m]
      ring
    linarith
  have hnonneg_int : 0 ≤ ∫ ω, |eps ω| ∂P := integral_nonneg fun _ ↦ abs_nonneg _
  rw [← Real.sqrt_sq hnonneg_int]
  calc Real.sqrt ((∫ ω, |eps ω| ∂P) ^ 2)
      ≤ Real.sqrt (sigma ^ 2 / 4) := Real.sqrt_le_sqrt (hcs.trans hsq_le)
    _ = sigma / 2 := by
        have heq : sigma ^ 2 / 4 = (sigma / 2) ^ 2 := by ring
        rw [heq, Real.sqrt_sq (by positivity)]

end SubgaussianNoise

/-! ### Exponential Martingale CGF Identity (Lemma D.1) and Donsker–Varadhan Duality (Lemma 6.1) -/

section MartingaleAndDuality

/-- Centered log-MGF process
$\xi_t(\omega) = -F_t(\omega) - \log \mathbb{E}[\exp(-F_t) \mid \mathcal{G}_t](\omega)$. -/
noncomputable def centeredLogMGF {Ω : Type*} (G : MeasurableSpace Ω) {mΩ : MeasurableSpace Ω}
    (F : Ω → ℝ) (P : @Measure Ω mΩ) (ω : Ω) : ℝ :=
  -F ω - Real.log ((P[fun ω' ↦ Real.exp (-F ω') | G]) ω)

/-- **Exponential martingale CGF identity**: if `(G t)` is a nondecreasing filtration
(`G t ≤ mΩ`), `F s` is `G t`-measurable for `s < t`, `exp (-F t)` is `P`-integrable, and the
conditional MGF `P[fun ω' ↦ exp (-F t ω') | G t]` is `P`-a.e. strictly positive, then for all
`T : ℕ`, $\mathbb{E}[\exp(\sum_{s < T} \xi_s)] = 1$. -/
theorem integral_exp_sum_centeredLogMGF_eq_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {G : ℕ → MeasurableSpace Ω} (hG_le : ∀ t, G t ≤ mΩ)
    {F : ℕ → Ω → ℝ}
    (hF_prev : ∀ s t, s < t → StronglyMeasurable[G t] (F s))
    (hG_mono : ∀ s t, s ≤ t → G s ≤ G t)
    {P : @Measure Ω mΩ} [IsProbabilityMeasure P]
    (hint_exp : ∀ t, Integrable (fun ω ↦ Real.exp (-F t ω)) P)
    (hmgf_pos : ∀ t, ∀ᵐ ω ∂P, 0 < (P[fun ω' ↦ Real.exp (-F t ω') | G t]) ω)
    (hprod_int : ∀ T : ℕ,
      Integrable (fun ω ↦ Real.exp (∑ s ∈ Finset.range T, centeredLogMGF (G s) (F s) P ω)) P) :
    ∀ T : ℕ,
      ∫ ω, Real.exp (∑ s ∈ Finset.range T, centeredLogMGF (G s) (F s) P ω) ∂P = 1 := by
  intro T
  induction T with
  | zero => simp
  | succ t ih =>
    have hsplit : (fun ω ↦ Real.exp (∑ s ∈ Finset.range (t + 1),
          centeredLogMGF (G s) (F s) P ω)) =
        fun ω ↦ Real.exp (∑ s ∈ Finset.range t, centeredLogMGF (G s) (F s) P ω) *
          Real.exp (centeredLogMGF (G t) (F t) P ω) := by
      ext ω
      rw [Finset.sum_range_succ, Real.exp_add]
    rw [hsplit]
    set prefixExp : Ω → ℝ :=
      fun ω ↦ Real.exp (∑ s ∈ Finset.range t, centeredLogMGF (G s) (F s) P ω)
    set denom : Ω → ℝ := fun ω ↦ (P[fun ω' ↦ Real.exp (-F t ω') | G t]) ω
    have hprefix_meas : StronglyMeasurable[G t] prefixExp := by
      refine Real.continuous_exp.comp_stronglyMeasurable ?_
      refine Finset.stronglyMeasurable_fun_sum (Finset.range t) fun s hs ↦ ?_
      simp only [Finset.mem_range] at hs
      have hFs : StronglyMeasurable[G t] (F s) := hF_prev s t hs
      have hlog : StronglyMeasurable[G t]
          (fun ω ↦ Real.log ((P[fun ω' ↦ Real.exp (-F s ω') | G s]) ω)) :=
        ((Real.measurable_log.comp stronglyMeasurable_condExp.measurable).stronglyMeasurable).mono
          (hG_mono s t hs.le)
      exact hFs.neg.sub hlog
    have hdenom_meas : StronglyMeasurable[G t] denom := stronglyMeasurable_condExp
    have hratio_meas : StronglyMeasurable[G t] (fun ω ↦ prefixExp ω / denom ω) :=
      hprefix_meas.div hdenom_meas
    have hae_eq :
        (fun ω ↦ prefixExp ω * Real.exp (centeredLogMGF (G t) (F t) P ω)) =ᵐ[P]
          fun ω ↦ (prefixExp ω / denom ω) * Real.exp (-F t ω) := by
      filter_upwards [hmgf_pos t] with ω hpos
      have hexp_sub : Real.exp (centeredLogMGF (G t) (F t) P ω) =
          Real.exp (-F t ω) / denom ω := by
        simp only [centeredLogMGF, denom, Real.exp_sub, Real.exp_log hpos]
      rw [hexp_sub]
      ring
    have hint_prod : Integrable (fun ω ↦ (prefixExp ω / denom ω) * Real.exp (-F t ω)) P := by
      refine (hprod_int (t + 1)).congr ?_
      rw [hsplit]
      exact hae_eq
    have hcond_mul := condExp_mul_of_stronglyMeasurable_left (m := G t)
      hratio_meas hint_prod (hint_exp t)
    have hae_cancel :
        (fun ω ↦ (prefixExp ω / denom ω) * (P[fun ω' ↦ Real.exp (-F t ω') | G t]) ω) =ᵐ[P]
          prefixExp := by
      filter_upwards [hmgf_pos t] with ω hpos
      simp only [denom]
      exact div_mul_cancel₀ _ hpos.ne'
    calc ∫ ω, prefixExp ω * Real.exp (centeredLogMGF (G t) (F t) P ω) ∂P
        = ∫ ω, (prefixExp ω / denom ω) * Real.exp (-F t ω) ∂P := integral_congr_ae hae_eq
      _ = ∫ ω, (P[fun ω' ↦ (prefixExp ω' / denom ω') * Real.exp (-F t ω') | G t]) ω ∂P :=
          (integral_condExp (hG_le t)).symm
      _ = ∫ ω, (prefixExp ω / denom ω) *
            (P[fun ω' ↦ Real.exp (-F t ω') | G t]) ω ∂P := integral_congr_ae hcond_mul
      _ = ∫ ω, prefixExp ω ∂P := integral_congr_ae hae_cancel
      _ = 1 := ih

/-- **Donsker–Varadhan variational inequality**:
for probability measures `P₀` and `P` on a measurable space `α` with `klDiv P P₀ ≠ ∞` and a
`P₀`-a.e. bounded measurable potential `U : α → ℝ`,
$-\log \mathbb{E}_{x \sim P_0}[\exp(-U(x))] \le \mathbb{E}_{x \sim P}[U(x)] +
D_{\mathrm{KL}}(P \,\|\, P_0)$. -/
theorem donsker_varadhan_lower_bound {α : Type*} [MeasurableSpace α]
    {P₀ P : Measure α} [IsProbabilityMeasure P₀] [IsProbabilityMeasure P]
    {U : α → ℝ} (hU : AEMeasurable U P₀) {M : ℝ} (hM : ∀ᵐ x ∂P₀, |U x| ≤ M)
    (hkl : klDiv P P₀ ≠ ∞) :
    -Real.log (∫ x, Real.exp (-U x) ∂P₀) ≤ ∫ x, U x ∂P + (klDiv P P₀).toReal := by
  simpa only [neg_one_mul, one_mul] using
    InformationTheory.neg_log_integral_exp_le_mirror_descent_obj hU hM hkl 1

/-- **Donsker–Varadhan variational attainment**:
the exponential-weights / Boltzmann–Gibbs posterior `expWeightsUpdate P₀ 1 U` attains the
Donsker–Varadhan variational infimum:
$\mathbb{E}_{x \sim P^*}[U(x)] + D_{\mathrm{KL}}(P^* \,\|\, P_0) =
-\log \mathbb{E}_{x \sim P_0}[\exp(-U(x))]$. -/
theorem donsker_varadhan_attained {α : Type*} [MeasurableSpace α]
    {P₀ : Measure α} [IsProbabilityMeasure P₀]
    {U : α → ℝ} (hU : AEMeasurable U P₀) {M : ℝ} (hM : ∀ᵐ x ∂P₀, |U x| ≤ M) :
    ∫ x, U x ∂(expWeightsUpdate P₀ 1 U) + (klDiv (expWeightsUpdate P₀ 1 U) P₀).toReal =
      -Real.log (∫ x, Real.exp (-U x) ∂P₀) := by
  simpa only [neg_one_mul, one_mul] using
    InformationTheory.mirror_descent_obj_expWeightsUpdate hU hM 1

end MartingaleAndDuality

end Papers.arxiv_2511_02123
